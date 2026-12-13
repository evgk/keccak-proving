#!/usr/bin/env python3
"""Compile the sectioned proof or its version reusing the data in PR 934.

This is a local experiment. Run in a trusted, isolated environment. This script
does not contact a worker, fetch research, or use precompiled proof objects.
"""
import argparse
import gc
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))
import replay

PILOT = "e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe"
PILOT_SOURCE = "74a54e7a5b085c883922ccde638324b0524b6e15253b1945a5390e5bf8fcb907"
# Internal expression digest of the standalone conclusion, distinct from
# the public statement_hash. Names of local helper declarations are absent.
RESULT_TYPE = "0546374f9e252bdb49589663a24528c413dd0ad911af8b04a2d4317e0eed2707"
PARTS = [f"Checkpoint{i:02}" for i in range(16)]
require = replay.require


def pilot_source():
    raw = (HERE / "pilot" / "artifact.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == PILOT, "Unexpected 1,616 bundle")
    b = json.loads(raw)
    require(b["version"] == 2 and not b["dependencies"], "Unexpected proof dependency")
    require(b["theorem"] == "keccakF_xor_and_circuit_ge_1616", "Wrong 1,616 entry")
    imports = ["Init"] + sorted(set(b["imports"]))
    src = "".join("import " + name + "\n" for name in imports)
    src += f"\nnamespace B_{PILOT}\n" + b["source"] + f"\nend B_{PILOT}\n"
    raw_src = src.encode()
    require(hashlib.sha256(raw_src).hexdigest() == PILOT_SOURCE, "Unexpected 1,616 source")
    return raw_src


def plan(reuse, section):
    steps = ["CheckpointBase"]
    if section is not None:
        if section == 0 and reuse:
            return steps + ["Candidate", "Start", "Reused"]
        return steps + [PARTS[section]]
    if reuse:
        return steps + ["Candidate", "Start", "Reused"] + PARTS[1:] + ["Recombined", "Test"]
    return steps + PARTS + ["CheckpointFinish", "CheckpointType"]


def check_interface(exports, expected, dest):
    """Compare declaration bodies shared across exports and all 16 premise types."""
    from full_lean.export import (
        Export, V7_MAX_EXPORT, V7_MAX_NODES, qualified, digest, serialize_declaration,
    )

    shared = {}
    arguments = []
    report = {}
    for tag, target, path, key in exports:
        require(replay.digest(path) == key, "Export changed during verification")
        e = Export.read(path, V7_MAX_EXPORT, V7_MAX_NODES)
        c = e.constants[qualified(target)]
        require(c["kind"] == "thm" and not c["levelParams"], "Invalid theorem header")
        for name, decl in e.constants.items():
            stamp = digest(serialize_declaration(decl))
            require(shared.setdefault(name, stamp) == stamp, "Conflicting declaration " + str(name))
        typ = c["type"]
        report[tag] = dict(sha256=key, type=typ, declarations=len(e.constants))
        if tag == "conditional":
            require(len(arguments) == 16, "Missing sections")
            for i, arg in enumerate(arguments):
                node = e.nodes[typ]
                require(node[0] == "forallE" and node[1] == arg, f"Section {i} type mismatch")
                typ = node[2]
            require(typ == expected, "Conclusion differs from standalone proof")
            report[tag]["conclusion_digest"] = typ
        else:
            arguments.append(typ)
        del c, e
        gc.collect()
    replay.write_json(dest, report)


def verify(module, target, work, protocol):
    tag = target.split(".")[-1]
    base = work / tag
    base.mkdir()
    out = base / "out.ndjson"
    times = {}
    times["export"] = replay.run(
        ["leanexport", module, "--", target, *protocol.PRIMITIVES, *protocol.ALLOWED_AXIOMS], out)
    key = replay.digest(out)
    config = base / "nanoda.json"
    replay.write_json(config, dict(
        use_stdin=False, export_file_path=str(out), permitted_axioms=replay.AXIOMS,
        unpermitted_axiom_hard_error=True, num_threads=2, nat_extension=True, string_extension=True))
    for cmd in replay.CHECKERS:
        require(replay.digest(out) == key, "Export changed before replay")
        arg = config if cmd[0] == "nanoda_bin" else out
        times[cmd[0]] = replay.run(cmd + [str(arg)])
    require(replay.digest(out) == key, "Export changed during replay")
    replay.write_json(base / "verified.json", dict(target=target, sha256=key, seconds=times))
    return tag, target, out, key


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, default=HERE / "build", help="new output directory")
    parser.add_argument("--reuse-1616", action="store_true", help="replace the first section using PR 934")
    parser.add_argument("--section", type=int, choices=range(16), help="compile just one section")
    parser.add_argument("--prepare-only", action="store_true", help="check sources and print the build plan")
    parser.add_argument("--pnp", type=Path, help="checkout of pnp.fun pinned by the parent README")
    parser.add_argument("--kernels", action="store_true", help="also replay all six kernels for each section")
    opt = parser.parse_args()
    if opt.kernels and not opt.pnp:
        parser.error("--kernels requires --pnp")
    if opt.section not in (None, 0) and opt.reuse_1616:
        parser.error("Only section 0 uses PR 934")
    pnp = opt.pnp.resolve() if opt.pnp else None
    sha, name, _, _, _ = replay.prepare(pnp)
    prefix = "B_" + sha + ".SplitStudy."
    steps = plan(opt.reuse_1616, opt.section)
    sources = {m: pilot_source() if m == "Candidate" else (HERE / (m + ".lean")).read_bytes()
               for m in steps}
    if opt.reuse_1616:
        require("Checkpoint00" not in sources and "Candidate" in sources, "Wrong first section")
    require(name.endswith(".keccakF_xor_and_circuit_ge_1621"), "Wrong enrolled theorem")
    print("Modules in compilation order", *steps, flush=True)
    if opt.prepare_only:
        return

    work = opt.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    paths = [str(work)] + [str(Path(s).resolve()) for s in os.getenv("LEAN_PATH", "").split(os.pathsep) if s]
    os.environ["LEAN_PATH"] = os.pathsep.join(paths)
    os.environ["LEAN_NUM_THREADS"] = "2"
    os.chdir(work)
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("version 4.36.0," in version, "Use Lean 4.36.0")
    exports = []
    timings = {}
    for module in steps:
        source = module + ".lean"
        (work / source).write_bytes(sources[module])
        print("Building", module, flush=True)
        timings[module] = replay.run(["lean", "--trust=0", "-j2", "-DmaxHeartbeats=2000000",
                                      "-o", module + ".olean", source])
        replay.write_json(work / "compilation.json", timings)
        if opt.kernels:
            import verify_full_lean as vf
            require(set(vf.ALLOWED_AXIOMS) == set(replay.AXIOMS), "Different axiom policy")
            if module in PARTS or module == "Reused":
                index = PARTS.index(module) if module in PARTS else 0
                exports.append(verify(module, prefix + "part" + str(index), work, vf))
            elif module in ("CheckpointFinish", "Recombined"):
                exports.append(verify(module, prefix + "conditional", work, vf))
    if opt.kernels:
        check_interface(exports, RESULT_TYPE, work / "interface.json")
    if opt.section is not None:
        print("Completed section", opt.section, "only. This does not prove the final theorem by itself.")
    else:
        print("Lean checked the combined theorem against the enrolled target.")
        if opt.kernels:
            print("All 16 premises and the conditional theorem passed six local replays and interface checks.")


if __name__ == "__main__":
    main()
