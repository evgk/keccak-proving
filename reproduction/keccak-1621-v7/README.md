# Keccak-f[1600] needs at least 1,621 AND gates

This directory contains a standalone Lean proof of the [enrolled milestone](https://github.com/MuncleUscles/keccak-proving/blob/f30f0160b0598009076105a4e2c3b06ec4a482a7/README.md#L96-L125). It concerns all 1,600 outputs of the full 24-round permutation. Constants, affine maps and arbitrary reuse of earlier gates are free. Only binary AND gates count.

The two files in `research` form one submission. The bundle contains its own Lean source with no research dependencies. `Candidate.lean` is exactly the byte sequence assembled from the bundle by the pinned verifier, including its namespace. The archive also includes the separate target declaration, an independent type and axiom check, and the available local evidence. The check in `measurements/static.json` is syntax-only. The local results below provide reproducible evidence. Only the hosted verifier and ledger can award the [milestone](https://github.com/MuncleUscles/keccak-proving/blob/f30f0160b0598009076105a4e2c3b06ec4a482a7/README.md#L27-L37). The current [shared verification deadline](https://github.com/MuncleUscles/pnp.fun/blob/4990e5ece1aba32062c71b1264b27c75ac70ccbf/scripts/verify_full_lean.py#L456-L461) is 40 minutes. The local Lean compilation alone took 56 minutes 39 seconds. See [the time-limit discussion](https://github.com/MuncleUscles/pnp.fun/issues/321).

## Proof outline

1. If a circuit has at most 1,620 AND gates, cancel its suffix of at most 1,599 gates using a nonzero combination of the 1,600 outputs. This works even with arbitrary nonlinear reuse before the output layer. The remaining component, computed from at most 21 gates, has degree at most 22. See `Window.hard`.
2. Restrict lane zero to its low 26 bits, set lane one to 2 and clear all other lanes. `Official.perm` connects the bit-vector implementation to the full EthLib permutation.
3. Compute 8,192 groups of 8,192 states using natural numbers whose adjacent 64-bit fields are independent lanes. After the rounds, apply the first 13 axes of the Boolean coefficient transform and retain 16 fields per output bit. Combine 128 groups over seven additional axes, then combine the resulting 64 blocks over the last six axes. `Window.complete` ties the computed data to this restriction.
4. Identify 1,600 coefficients of degree at least 23. `Trial.invertible` proves the matrix has full rank over the two-element field. `Window.separation` shows the output combination from step 1 must be zero, a contradiction. The local elaborators propose data and proof terms. The kernel rechecks the data through equalities.

[The submission record](research/submissions/keccak-f1600-24r-rank-bound-1621.json) details attribution and limitations. [PR 257](https://github.com/MuncleUscles/keccak-proving/pull/257) reported the numerical bound. Other contributors proposed formal proofs in [475](https://github.com/MuncleUscles/keccak-proving/pull/475), [593](https://github.com/MuncleUscles/keccak-proving/pull/593), [660](https://github.com/MuncleUscles/keccak-proving/pull/660) and [721](https://github.com/MuncleUscles/keccak-proving/pull/721). See also the staged approach in [794](https://github.com/MuncleUscles/keccak-proving/pull/794) and [845](https://github.com/MuncleUscles/keccak-proving/pull/845). Priority for the numerical bound and earlier methods remains with their authors.

## Quick numerical cross-check

On little-endian Linux with GCC and OpenMP, run the following commands from the directory containing this README.

```bash
sha256sum --check SHA256SUMS
g++ -std=c++20 -fopenmp -O3 -Wall -Wextra recheck.cpp -o recheck
OMP_NUM_THREADS=2 ./recheck 26 witness.bin
```

The independent program regenerates the round constants and rotation offsets, evaluates all 67,108,864 input states, and takes subset sums on the complemented cube in groups of 15 and 11 axes. It checks every bit against 1,600 rows exported from the compiled proof with [dump.lean](dump.lean), then computes binary rank by elimination. The local run took 31.4 seconds with two threads. This calculation checks the matrix. The Lean proof also justifies the degree argument, circuit model, packing and correspondence with EthLib.

Each record of `witness.bin` consists of a four-byte unsigned mask followed by the 200-byte coefficient vector in little-endian order. Bit zero is the low bit of the first lane. The masks have weights 23, 24 and 25 with respective counts 1,326, 249 and 25. The file has SHA-256 `33ebce0869c44508f62723f99cfbec2ab65fd85afb120e76c60142a36932c205`. The formal proof is independent of this file and the C++ program.

## Reproduction

Use Python 3.12 and Linux. From the extracted directory, the quick check validates file hashes and assembly only.

```bash
python3 replay.py --prepare-only
```

Use the installed Lean toolchain manager and the exact EthLib commit pinned in [the track policy](https://github.com/MuncleUscles/keccak-proving/blob/f30f0160b0598009076105a4e2c3b06ec4a482a7/.open-math/open-policy.json). The manifest pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Build in a clean directory with several GiB free for the imported libraries and proof.

```bash
proof_dir="$PWD"
git clone https://github.com/ethereum/EthLib.git EthLib
git -C EthLib checkout --detach 212d502f4cdecf59985e427a7c31e5a623be5416
cd EthLib
lake exe cache get
lake build EthLib.Cryptography.Proofs.Hash.Keccak.Permutation \
  EthLib.Cryptography.Proofs.Hash.Keccak.Rounds \
  EthLib.Cryptography.Proofs.Hash.Keccak.State
lake env python3 "$proof_dir/replay.py" --work "$proof_dir/lean-only"
```

The last command compiles `Candidate.lean` with Lean 4.36.0 at trust level zero, runs `CheckTarget.lean`, reports axioms and compares an independently extracted matrix against `witness.bin`. For the **full local replay**, use the next block in place of the last command, from the EthLib directory. Ensure the v7 builds of `leanexport`, `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche` and `con-ron` are on the executable path. Lean must also be able to import `LeanExport.Basic` and `LeanExport.Parse` from the matching Lean 4.36.0 toolchain to construct the library baseline. Their builds are specified by [the v7 image](https://github.com/MuncleUscles/pnp.fun/blob/4990e5ece1aba32062c71b1264b27c75ac70ccbf/github/FullLeanV7.Dockerfile).

```bash
git clone https://github.com/MuncleUscles/pnp.fun.git "$proof_dir/pnp"
git -C "$proof_dir/pnp" checkout --detach 4990e5ece1aba32062c71b1264b27c75ac70ccbf
lake env python3 "$proof_dir/replay.py" --pnp "$proof_dir/pnp" --full
```

The full command compiles once, exports the theorem, runs all six checkers serially on the same export, builds the library baseline and audits the canonical statement. It requires a fresh working directory and can take hours. `--prepare-only --pnp PATH` also compares the source against the pinned assembler without running Lean. Run the proof only in a trusted or isolated environment. This local reproduction uses host executables and has no worker timeout. Production uses separate containers and a shared job deadline.

## Split proof

The [sectioned proof](staged/README.md) shows how to build the same theorem in 16 parts. One variant reuses the checked table from [PR #934](https://github.com/MuncleUscles/keccak-proving/pull/934) for the first 4,194,304 inputs. It includes its own source and instructions. Both builds pass the Lean target and axiom checks. The main submission has zero dependencies. The sectioned builds are optional experiments.

## Verification evidence

This local run pins [pnp.fun at 4990e5e](https://github.com/MuncleUscles/pnp.fun/commit/4990e5ece1aba32062c71b1264b27c75ac70ccbf). During the run [PR #932](https://github.com/MuncleUscles/keccak-proving/pull/932) moved the track to [d374e72](https://github.com/MuncleUscles/pnp.fun/commit/d374e7292a86d8d4471c043cd6450e8e20d4896a). The [changes](https://github.com/MuncleUscles/pnp.fun/compare/4990e5ece1aba32062c71b1264b27c75ac70ccbf...d374e7292a86d8d4471c043cd6450e8e20d4896a) concern queue handling and tests. [PR #936](https://github.com/MuncleUscles/keccak-proving/pull/936) subsequently moved the track to [e204198](https://github.com/MuncleUscles/pnp.fun/commit/e204198e7189fc48569d4cdd5b3ca55501d00057). The Lean assembler, kernel checks, audit scripts and policy hash are identical across these revisions.

See `measurements` for the local logs and semantic report. The expected statement hash is `c84700c9a1ce8ae8e338daf53915652ef51dc869059a9a792951bd7bc859708a` with 7,329 canonical bytes and zero local definitions. The 215,568,719-byte export and compiled files are omitted and rebuilt by the full command. [The timing report](measurements/timings.json) lists the completed replays and their elapsed times under concurrent local load. All six accepted the same export locally. The sum includes overlapping intervals and excludes the export step. Actual end-to-end time on a single worker may differ. The current full proof has one Lean linter warning about an unused `Nonempty` instance in an auxiliary lemma. The separately written target check has an unused binder warning. Neither warning adds an assumption to the enrolled theorem.
