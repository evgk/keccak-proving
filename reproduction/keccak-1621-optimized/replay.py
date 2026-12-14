#!/usr/bin/env python3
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
PIN = "4990e5ece1aba32062c71b1264b27c75ac70ccbf"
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


REFERENCE = CASE = ROOT
def prepare(pnp):
    require(pnp is not None, "Use --pnp")
    want = json.loads((REFERENCE / "target.json").read_bytes())
    raw = (CASE / 'artifact.json').read_bytes()
    data = json.loads(raw)
    sha = hashlib.sha256(raw).hexdigest()
    require(sha == "2f56a8e05b707be46157aacfd492e19bf0b0f9621e385576ce130e2f411a9263", "Bundle digest mismatch")
    require(digest(ROOT / "witness.bin") == "33ebce0869c44508f62723f99cfbec2ab65fd85afb120e76c60142a36932c205", "Witness digest mismatch")
    ns = "B_" + sha
    name = ns + "." + data["theorem"]
    require(data["version"] == 2 and not data["dependencies"], "Expected standalone v2")
    require(data["theorem"] == want["theorem"], "Unexpected theorem")
    imports = ["Init"] + sorted(set(data["imports"]))
    source = "".join("import " + mod + "\n" for mod in imports)
    source += f"\nnamespace {ns}\n" + data["source"] + f"\nend {ns}\n"
    require(source.encode() == (CASE / "Candidate.lean").read_bytes(),
            "Assembled source differs from the archived proof")
    require(name == (CASE / "target").read_text().strip(), "Unexpected entry point")
    if pnp:
        actual = subprocess.check_output(["git", "-C", pnp, "rev-parse", "HEAD"], text=True).strip()
        require(actual in {PIN, "e204198e7189fc48569d4cdd5b3ca55501d00057"},
                "Use a clean pnp.fun checkout at " + PIN)
        subprocess.run(["git", "-C", pnp, "diff", "--exit-code", "HEAD", "--", "scripts", "lean"],
                       check=True, stdout=subprocess.DEVNULL)
        sys.dont_write_bytecode = True
        sys.path.insert(0, str(pnp / "scripts"))
        import verify_full_lean as vf
        from full_lean.bundle import parse_bundle
        checked = parse_bundle(raw, policy_version=7, ethlib_lint=True)
        item = dict(bundle=checked, bundle_hash=sha, bytes=raw)
        require(vf.assemble([item], policy_version=7) == (source.encode(), imports),
                "Pinned assembler mismatch")
        require(vf.theorem(item) == name, "Pinned target mismatch")
    print("Checked standalone source and target", sha, flush=True)
    return sha, name, source, imports, want


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pnp", type=Path, help="clean, pinned pnp.fun checkout")
    parser.add_argument("--prepare-only", action="store_true", help="check hashes and assembly only")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--first", action="store_true", help="run leanchecker and the audit")
    group.add_argument("--two", action="store_true", help="run leanchecker, leanchecker-paranoid and the audit")
    group.add_argument("--full", action="store_true", help="export, replay six kernels and audit")
    parser.add_argument("--work", type=Path, default=CASE / "build",
                        help="fresh output directory, created by the script")
    opt = parser.parse_args()
    pnp = opt.pnp.resolve() if opt.pnp else None
    count = 1 if opt.first else 2 if opt.two else 6
    if opt.first or opt.two:
        opt.full = True
    if opt.full and not pnp:
        parser.error("--full requires --pnp")
    sha, name, src, imports, want = prepare(pnp)
    if opt.prepare_only:
        return
    path = opt.work.resolve()
    path.mkdir(parents=True, exist_ok=False)
    # Resolve paths supplied by lake before changing directory.
    search = [str(path)] + [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    os.environ["LEAN_PATH"] = os.pathsep.join(search)
    os.environ["LEAN_NUM_THREADS"] = "2"
    os.chdir(path)
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("version 4.36.0," in version, "Use Lean 4.36.0")
    Path("Candidate.lean").write_bytes(src.encode())
    shutil.copyfile(CASE / "CheckTarget.lean", "CheckTarget.lean")
    times = {}
    times["compile"] = run(["lean", "--trust=0", "-j2", "-DmaxHeartbeats=2000000",
                            "-o", "Candidate.olean", "Candidate.lean"])
    times["typecheck"] = run(["lean", "--trust=0", "-j1", "CheckTarget.lean"])
    times["dump"] = run(["lean", "--run", str(CASE / "dump.lean"), "witness.bin"])
    require(digest(path / "witness.bin") == digest(REFERENCE / "witness.bin"),
            "The computed coefficient matrix differs from the archived witness")
    write_json(path / "timings.json", times)
    if not opt.full:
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
    require(report["statement_hash"] == want["statement_hash"], "Enrolled statement hash mismatch")
    require(report["canonical_semantics"] == want["canonical_semantics"],
            "Unexpected local definitions or statement type")
    require(report["formal_statement"].encode() == (REFERENCE / "measurements/statement.txt").read_bytes(),
            "Unexpected canonical statement")
    require(not report["proof_body_uses"] and set(report["axioms"]) <= set(AXIOMS),
            "Unexpected dependencies or axioms")
    print("Local semantic audit passed for", want["statement_hash"])
    print("Passed replays", ", ".join(c[0] for c in CHECKERS[:count]))


if __name__ == "__main__":
    main()
