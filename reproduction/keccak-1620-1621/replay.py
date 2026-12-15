#!/usr/bin/env python3
# SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
"""Rebuild the optimized Keccak proof and optionally replay its export locally."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
PIN = "b74fe5c1454dfd63050b40d5a04358626f3e1f57"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
CHECKERS = [
    ["leanchecker", "--silent", "--from-export"],
    ["leanchecker-paranoid", "--silent", "--from-export"],
    ["lean4lean", "--import"],
    ["nanoda_bin"],
    ["con-leche", "--jobs=2"],
    ["con-ron", "--jobs=2"],
]


def require(test, message):
    if not test:
        raise SystemExit(message)


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def write_json(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n")


def run(args, dest=None):
    start = time.monotonic()
    print("Running", *args[:3], flush=True)
    if dest is None:
        subprocess.run(args, check=True)
    else:
        part = dest.with_suffix(".partial")
        with part.open("wb") as out:
            subprocess.run(args, stdout=out, check=True)
        part.replace(dest)
    seconds = round(time.monotonic() - start, 3)
    print(f"{args[0]} finished in {seconds}s", flush=True)
    return seconds


STATEMENTS = {
    "1620": "9401826434b6aaaed9566785bb96a3dd93b76a93d5332000a728dcbd1f0153de",
    "1621": "c84700c9a1ce8ae8e338daf53915652ef51dc869059a9a792951bd7bc859708a",
}
BUNDLES = {
    "1620": "7d4966f8c20dce896f924957b4b8db82f15254e208fa1051c599af5222358827",
    "1620-punctured": "9774fd87be00b9018524bd10cf54f8db3b3b507b986560b689669fc9ac650b7a",
    "1621": "2b0dc66b18349e6cb2ef7f83b05b6b6930574be222e17942af03b2832e39e0ad",
}


def prepare(pnp, variant):
    case = ROOT / variant
    actual = subprocess.check_output(["git", "-C", pnp, "rev-parse", "HEAD"], text=True).strip()
    require(actual == PIN, "Use a clean pnp.fun checkout at " + PIN)
    subprocess.run(["git", "-C", pnp, "diff", "--exit-code", "HEAD", "--", "scripts", "lean"],
                   check=True, stdout=subprocess.DEVNULL)
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(pnp / "scripts"))
    import verify_full_lean as vf
    from full_lean.bundle import parse_bundle
    from problem_check import stable_json
    raw = (case / "artifact.json").read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    require(sha == BUNDLES[variant], "Bundle digest mismatch")
    data = parse_bundle(raw, policy_version=7, ethlib_lint=True)
    require(data["version"] == 2 and not data["dependencies"], "Expected standalone v2")
    item = dict(bundle=data, bundle_hash=sha, bytes=raw)
    source, imports = vf.assemble([item], policy_version=7)
    require(source == (case / "Candidate.lean").read_bytes(), "Assembled source mismatch")
    name = vf.theorem(item)
    bound = variant[:4]
    require(name == f"B_{sha}.keccakF_xor_and_circuit_ge_{bound}", "Unexpected theorem")
    want = json.loads((case / "report.json").read_bytes())
    key = hashlib.sha256(stable_json(want["canonical_semantics"]).encode()).hexdigest()
    require(key == want["statement_hash"] == STATEMENTS[bound], "Statement digest mismatch")
    require(not want["canonical_semantics"]["definitions"], "Local definitions in statement")
    require(set(want["axioms"]) == set(AXIOMS) and not want["proof_body_uses"],
            "Unexpected reference axioms or dependencies")
    measured = json.loads((case / "timings.json").read_bytes())
    require(measured["bundle_sha256"] == sha, "Timing record for different bundle")
    require(digest(case / "witness.bin") == measured["matrix_sha256"], "Matrix digest mismatch")
    print("Checked archived inputs, assembly and target", sha, flush=True)
    return sha, name, source, imports, want


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variant", choices=BUNDLES)
    parser.add_argument("--pnp", type=Path, required=True, help="clean, pinned pnp.fun checkout")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--prepare-only", action="store_true", help="check archived inputs only")
    group.add_argument("--first", action="store_true", help="also export, replay leanchecker and audit")
    group.add_argument("--full", action="store_true", help="also export, replay all six checkers and audit")
    parser.add_argument("--work", type=Path, help="new output directory, defaults to build-VARIANT")
    opt = parser.parse_args()
    pnp = opt.pnp.resolve()
    case = ROOT / opt.variant
    count = 6 if opt.full else 1
    sha, name, src, imports, want = prepare(pnp, opt.variant)
    if opt.prepare_only:
        return
    path = (opt.work or ROOT / ("build-" + opt.variant)).resolve()
    path.mkdir(parents=True, exist_ok=False)
    # Resolve paths supplied by lake before changing directory.
    search = [str(path)] + [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    os.environ["LEAN_PATH"] = os.pathsep.join(search)
    os.environ["LEAN_NUM_THREADS"] = "2"
    os.chdir(path)
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("version 4.36.0," in version and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version,
            "Use the Lean 4.36.0 release")
    Path("Candidate.lean").write_bytes(src)
    shutil.copyfile(case / "CheckTarget.lean", "CheckTarget.lean")
    times = {}
    times["compile"] = run(["lean", "--trust=0", "-j2", "-DmaxHeartbeats=2000000",
                            "-o", "Candidate.olean", "Candidate.lean"])
    times["typecheck"] = run(["lean", "--trust=0", "-j1", "CheckTarget.lean"])
    times["dump"] = run(["lean", "--run", str(case / "dump.lean"), "witness.bin"])
    require(digest(path / "witness.bin") == digest(case / "witness.bin"),
            "The computed coefficient matrix differs from the archived witness")
    write_json(path / "timings.json", times)
    if not (opt.full or opt.first):
        print("Lean, exact target and matrix checks passed.")
        return
    import verify_full_lean as vf
    from full_lean import audit_driver
    from full_lean.export import V7_MAX_EXPORT
    export = path / "candidate.ndjson"
    times["export"] = run(["leanexport", "Candidate", "--", name, *vf.PRIMITIVES,
                           *vf.ALLOWED_AXIOMS], export)
    require(0 < export.stat().st_size <= V7_MAX_EXPORT, "Export outside v7 size bounds")
    key = digest(export)
    print("Local export SHA256", key, flush=True)
    require(set(vf.ALLOWED_AXIOMS) == set(AXIOMS), "Axiom policy differs")
    write_json(path / "nanoda.json", dict(use_stdin=False, export_file_path=str(export),
               permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True,
               num_threads=2, nat_extension=True, string_extension=True))
    for cmd in CHECKERS[:count]:
        require(digest(export) == key, "Export changed before replay")
        arg = path / "nanoda.json" if cmd[0] == "nanoda_bin" else export
        times[cmd[0]] = run(cmd + [str(arg)])
        write_json(path / "timings.json", times)
    require(digest(export) == key, "Export changed during replay")
    spec = path / "baseline.json"
    write_json(spec, {"policy_version": 7, "imports": imports, "exports": [str(export)]})
    times["baseline"] = run(["lean", "--run", str(pnp / "lean/full_lean/ExportBaseline.lean"),
                             str(spec)], path / "baseline.ndjson")
    start = time.monotonic()
    plan = dict(policy_version=7, bundle_hash=sha, no_self_defs_in_statement=True,
                theorem=name, primitives=vf.PRIMITIVES, dependencies=[], direct=[])
    report = audit_driver.run(plan, base=path)
    times["audit"] = round(time.monotonic() - start, 3)
    write_json(path / "report.json", report)
    write_json(path / "timings.json", times)
    require(digest(export) == key, "Export changed during audit")
    require(report["statement_hash"] == want["statement_hash"], "Canonical statement hash mismatch")
    require(report["canonical_semantics"] == want["canonical_semantics"],
            "Unexpected local definitions or statement type")
    require(report["formal_statement"] == want["formal_statement"],
            "Unexpected canonical statement")
    require(not report["proof_body_uses"] and set(report["axioms"]) == set(AXIOMS),
            "Unexpected dependencies or axioms")
    print("Local semantic audit passed for", want["statement_hash"])
    print("Passed replays", ", ".join(c[0] for c in CHECKERS[:count]))


if __name__ == "__main__":
    main()
