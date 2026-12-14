# A faster Lean proof of the 1,621-AND bound for Keccak-f[1600]

The [Lean theorem](Candidate.lean#L4752) says that every chronological XOR-AND circuit computing the full 24-round EthLib permutation on every input uses at least 1,621 binary AND gates. This revision of [PR #950](https://github.com/MuncleUscles/keccak-proving/pull/950) keeps the exact statement and the same rank certificate.

**Local result on 14 December 2026.** Compilation took 13m 44s and the first independent replay took 13m 11s. The first two checkers accepted the same export. Their times, together with compilation and export, already exceed the shared [2,400-second deadline](https://github.com/MuncleUscles/pnp.fun/blob/e204198e7189fc48569d4cdd5b3ca55501d00057/scripts/verify_full_lean.py#L43). Four more checkers and a semantic audit belong to a full hosted run. This package records a local result only.

## Timing

Times are in seconds on an i9-13900HX under WSL. Other work ran on the machine during some measurements. The second checker ran separately on the same export. Its time overlapped the end of the first replay and the audit. The [worker runs the checkers in sequence](https://github.com/MuncleUscles/pnp.fun/blob/e204198e7189fc48569d4cdd5b3ca55501d00057/scripts/verify_full_lean.py#L236-L258), so the sum of individual durations helps estimate its workload. Actual hosted performance is unknown.

| Phase | [Original version](https://github.com/evgk/keccak-proving/blob/8f6422d788bb0869af42ad9e31af1fa233f93d7f/reproduction/keccak-1621-v7/measurements/timings.json) | Optimized |
| --- | ---: | ---: |
| Lean compilation with trust level zero | 3398.766 | 823.958 |
| Export | Unrecorded | 68.711 |
| leanchecker | 2777.824 | 791.460 |
| leanchecker-paranoid | 3562.235 | 840.037 |
| Baseline and semantic audit | 124.926 | 102.877 |

Compilation and the first replay together fell from 6,176.590 to 1,615.418 seconds, a 73.8% reduction. Compilation, export and the first two checks total 2,524.166 seconds (42m 04s). The [full measurement record](measurements/timings.json) also lists the separate local target check and matrix dump. The original artifact passed all six replays. We did not run the last four on this revision. See the [optimization history and 13 further experiments](measurements/experiments.md).

## How to review the proof

1. [Cancel the last gates](Candidate.lean#L4128). If the circuit uses at most 1,620 AND gates, a nonzero linear combination of its 1,600 outputs cancels every gate after the first 21. There are at most 1,599 such gates. The remaining function has degree at most 22.
2. [Restrict the input](Candidate.lean#L679). Vary the low 26 bits of the first lane, put 2 in the second lane and zero the other lanes. The proof [connects these inputs and the bit-vector implementation to the full permutation in EthLib](Candidate.lean#L4288-L4316).
3. [Compute the coefficients](Candidate.lean#L4744). Evaluate all 67,108,864 inputs in 8,192 batches. After 13 axes of the Boolean transform, keep 16 coefficients per output bit and batch. Join 128 batches over seven further axes and retain 457 coefficients per output bit and group. The last six axes combine the 64 groups.
4. [Check the rank](Candidate.lean#L3988). The 1,600 chosen coefficients of degree at least 23 form an invertible matrix over the two-element field. [Separation](Candidate.lean#L4105) forces the output mask from step 1 to vanish, a contradiction.

## What changed

- Each lane holds 64 blocks of 8,192 bits. A block gives the same bit position for every input in the batch. Rotations move whole blocks. A [width invariant](Candidate.lean#L2548) bounds each lane by 524,288 bits, eliminating one mask from each nonzero rotation. The zero rotation simply returns its input. [Fixed lane complements](Candidate.lean#L2304) simplify χ.
- [Direct calls](Candidate.lean#L2615) pass 25 lane values to the next round. [Flow.chain_eq and Flow.exactness](Candidate.lean#L2866) check the order of all 24 round constants and the equality with the original evaluation. Only the 13 varying high bits of the first lane need broadcasting.
- [Scatter.linear](Candidate.lean#L1723) justifies packing the selected coefficients at 19-bit intervals. The proof checks each of the 1,024 selected positions and the support mask, then uses preservation of bitwise OR. The [column reader](Candidate.lean#L3163) uses seven fixed levels to join 256-bit slices.
- [The row generator](Candidate.lean#L2889) prepares one batch ahead while Lean checks the current one. Each proposed table has a separate equality proof verified by kernel reduction. The proof is independent of the C++ calculation and the saved binary matrix.

## Verification and reproduction

The [audit](measurements/report.json) matches the [enrolled statement](https://github.com/MuncleUscles/keccak-proving/blob/1ecb067d6eddaf4a6dd43646b992f0e92009467b/.open-math/open-policy.json#L50-L56) exactly. It found 7,329 canonical bytes, no local definitions in the statement, and only `propext`, `Classical.choice` and `Quot.sound` as axioms. See [the canonical text](measurements/statement.txt) and [the original run log](measurements/replay.log).

The procedure below uses Python 3.12, Lean 4.36.0, the [track's EthLib pin](https://github.com/MuncleUscles/keccak-proving/blob/1ecb067d6eddaf4a6dd43646b992f0e92009467b/.open-math/open-policy.json#L19-L24) and the [pinned tools](https://github.com/MuncleUscles/pnp.fun/blob/e204198e7189fc48569d4cdd5b3ca55501d00057/github/FullLeanV7.Dockerfile). The measurement used pnp.fun commit `4990e5ece1aba32062c71b1264b27c75ac70ccbf`. The script also accepts the current track pin `e204198e7189fc48569d4cdd5b3ca55501d00057`. The `lean` and `scripts` trees are identical at those commits. Both assembled the same bytes. The verifier image uses a newer EthLib revision (`7e6e4b91`). We compared the imported EthLib modules at both revisions. Their sources and local build outputs matched.

Use an isolated build environment with `leanexport`, `leanchecker` and `leanchecker-paranoid` on PATH. The source includes Lean elaborators. Start in this directory.

```bash
sha256sum --check SHA256SUMS
proof_dir="$PWD"
git clone https://github.com/MuncleUscles/pnp.fun.git pnp
git -C pnp checkout --detach e204198e7189fc48569d4cdd5b3ca55501d00057
python3 replay.py --pnp "$proof_dir/pnp" --prepare-only
git clone https://github.com/ethereum/EthLib.git EthLib
git -C EthLib checkout --detach 212d502f4cdecf59985e427a7c31e5a623be5416
cd EthLib
lake exe cache get
lake build EthLib.Cryptography.Proofs.Hash.Keccak.Permutation \
  EthLib.Cryptography.Proofs.Hash.Keccak.Rounds \
  EthLib.Cryptography.Proofs.Hash.Keccak.State
lake env python3 "$proof_dir/replay.py" --pnp "$proof_dir/pnp" --two
```

Use a fresh `--work` directory for each build. The script checks assembly, compiles with `--trust=0 -j2`, checks the target and compares the matrix bytes. With `--two` it replays the first two checkers sequentially and runs the audit. Use `--first` for a single replay or `--full` for all six. The remaining tools for a full run are `lean4lean`, `nanoda_bin`, `con-leche` and `con-ron`. The measured export is 217,368,071 bytes. Each local run regenerates its own export. Lean may warn about simplification of large powers or an unused proposition binder in the target check.

### Independent numerical check

From the directory containing [recheck.cpp](recheck.cpp), run

```bash
g++ -std=c++20 -fopenmp -O3 -Wall -Wextra recheck.cpp -o recheck
OMP_NUM_THREADS=2 ./recheck 26 witness.bin
```

The scalar path regenerates the round constants and rotations. It transforms the complemented cube using 15 and 11 axes and eliminates the rows by pivot bit. The [independent run](measurements/independent.log) reproduced every row and obtained rank 1,600. Each of the 1,600 records in `witness.bin` contains a four-byte support mask followed by a 200-byte coefficient vector in little-endian order. The masks of weights 23, 24 and 25 occur 1,326, 249 and 25 times respectively.

## Attribution

[PR #257](https://github.com/MuncleUscles/keccak-proving/pull/257) reported the numerical bound. Earlier formal attempts include [#475](https://github.com/MuncleUscles/keccak-proving/pull/475), [#593](https://github.com/MuncleUscles/keccak-proving/pull/593), [#660](https://github.com/MuncleUscles/keccak-proving/pull/660) and [#721](https://github.com/MuncleUscles/keccak-proving/pull/721). See also [#794](https://github.com/MuncleUscles/keccak-proving/pull/794) and [#845](https://github.com/MuncleUscles/keccak-proving/pull/845). The source retains the earlier Lean attributions, including #10, #404, #476, #511, #519, #826 and #855. The [1,616 proof](https://github.com/MuncleUscles/keccak-proving/pull/934) uses a different restriction. This optimization continues [the 1,621 proof](https://github.com/evgk/keccak-proving/tree/8f6422d788bb0869af42ad9e31af1fa233f93d7f/reproduction/keccak-1621-v7). See [the discussion of the time limit](https://github.com/MuncleUscles/pnp.fun/issues/321).
