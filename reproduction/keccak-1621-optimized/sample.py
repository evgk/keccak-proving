#!/usr/bin/env python3
"""Reproduce the isolated kernel timings after replay.py --first."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from replay import prepare, require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pnp", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True, help="completed replay directory")
    parser.add_argument("--sample", choices=["1", "8", "32", "128", "cert0", "checked0"], default="8")
    options = parser.parse_args()
    work = options.work.resolve()
    bundle_hash, _, source, _, _ = prepare(options.pnp.resolve())
    require((work / "Candidate.lean").read_bytes() == source.encode(), "Source does not match this variant")
    require((work / "Candidate.olean").is_file(), "Run replay.py --first before sampling")
    import verify_full_lean as verifier

    sample = options.sample
    declarations = (["tile" + str(i) for i in range(int(sample))]
                    if sample.isdigit() else [sample])
    targets = ["B_" + bundle_hash + ".Dense." + name for name in declarations]
    search = [work] + [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)), LEAN_NUM_THREADS="2")
    with tempfile.TemporaryDirectory() as tmp:
        export = Path(tmp) / "sample.ndjson"
        config = Path(tmp) / "nanoda.json"
        with export.open("wb") as output:
            subprocess.run(["leanexport", "Candidate", "--", *targets, *verifier.PRIMITIVES,
                            *verifier.ALLOWED_AXIOMS], cwd=work, stdout=output, env=env, check=True)
        config.write_text(json.dumps(dict(use_stdin=False, export_file_path=str(export),
                                          permitted_axioms=verifier.ALLOWED_AXIOMS,
                                          unpermitted_axiom_hard_error=True, num_threads=2,
                                          nat_extension=True, string_extension=True)))
        with export.open("rb") as handle:
            checksum = hashlib.file_digest(handle, "sha256").hexdigest()
        print("Sample", sample, "SHA-256", checksum, flush=True)
        for command in [["leanchecker", "--silent", "--from-export", str(export)],
                        ["nanoda_bin", str(config)]]:
            start = time.monotonic()
            subprocess.run(command, cwd=work, env=env, check=True)
            print(command[0], "accepted sample in", round(time.monotonic() - start, 3), "seconds", flush=True)


if __name__ == "__main__":
    main()
