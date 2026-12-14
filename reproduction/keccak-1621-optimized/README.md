# A Lean proof of the 1,621-AND bound for Keccak-f[1600]

The [Lean theorem](Candidate.lean#L4675) states that every chronological XOR-AND circuit computing all 1,600 bits of the 24-round EthLib permutation on every input needs at least 1,621 binary AND gates. This revision of [PR #950](https://github.com/MuncleUscles/keccak-proving/pull/950) uses the same statement and rank certificate. The numerical bound is due to [PR #257](https://github.com/MuncleUscles/keccak-proving/pull/257).

**Local result on 14 December 2026.** Compilation took **7m 22s** and the first replay took **6m 47s**, for **14m 09s combined**. That is 19.6% less time than the first ARM run in the table below. CPU placement and machine load varied between runs. The first checker and the semantic audit passed. Five checkers remain unmeasured for the full export. This is a research artifact without hosted verification or a milestone claim.

## Timing

Elapsed seconds on a shared ARM64 Cortex-X925 machine, with each run limited to two CPUs. The separate target check and matrix dump are local sanity checks. The subtotal includes only the four timing columns from compile through baseline and audit.

| Version | Compile | Export | First replay | Baseline + audit | Compile + first | Subtotal |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Shared rounds and selective transforms | 552.726 | 67.467 | 504.442 | 90.467 | 1057.168 | 1215.102 |
| Expand reads, projections and bit permutations | 510.743 | 67.154 | 473.520 | 90.239 | 984.263 | 1141.656 |
| Fold parities, streamline row declarations and simplify the input | 446.918 | 66.655 | 424.127 | 89.011 | 871.045 | 1026.711 |
| Count masks directly and specialize column reads | 452.771 | 65.911 | 420.094 | 60.015 | 872.865 | 998.791 |
| Join 64 columns and transpose once per group | 497.108 | 65.335 | 448.024 | 58.562 | 945.132 | 1069.029 |
| Keep the join and read short fragments directly | 421.860 | 66.064 | 429.194 | 58.252 | 851.054 | 975.370 |
| Share the final lookup over each set of 16 outputs | 446.921 | 66.076 | 386.281 | 58.565 | 833.202 | 957.843 |
| Encode the output words in four pieces (CPUs 6 and 7) | 508.391 | 31.807 | 410.085 | 53.341 | 918.476 | 1003.624 |
| Repeat the shared lookup on CPUs 18 and 19 | 398.380 | 65.266 | 368.076 | 58.457 | 766.456 | 890.179 |
| Repeat the four-piece version on CPUs 18 and 19 (alternate) | 417.238 | 31.175 | 358.944 | 52.523 | 776.182 | 859.880 |
| Transform upward and read 16 separate fields | 461.899 | 31.593 | 420.378 | 52.672 | 882.277 | 966.542 |
| Mask before shifting and group the last three fields (PR) | 442.435 | 31.070 | 407.006 | 51.735 | 849.441 | 932.246 |

Compilation, export, the first checker, baseline generation and audit took **932.246 seconds (15m 32s)** in total. That leaves 1,467.754 seconds for five more checkers plus container overhead under the [shared 2,400-second limit](https://github.com/MuncleUscles/pnp.fun/blob/90a21d18db29f5316850f09b639d300b5b8bf1c6/scripts/verify_full_lean.py#L43-L45). The five remaining checkers would need to average under 293.6 seconds at these speeds. The [v7 verifier](https://github.com/MuncleUscles/pnp.fun/blob/90a21d18db29f5316850f09b639d300b5b8bf1c6/scripts/verify_full_lean.py#L578) [runs all six in sequence](https://github.com/MuncleUscles/pnp.fun/blob/90a21d18db29f5316850f09b639d300b5b8bf1c6/scripts/verify_full_lean.py#L355-L375). Each starts in a [fresh container](https://github.com/MuncleUscles/pnp.fun/blob/90a21d18db29f5316850f09b639d300b5b8bf1c6/scripts/verify_full_lean.py#L137-L156) with the same proof data. No checker inherits the reductions performed by another.

The alternate proof has the lowest measured subtotal, **859.880 seconds (14m 20s)**. It folds selected parities downward. Some of its right shifts produce very large quotients. On the first 32 numerical batches, Nanoda took 16.95 seconds with those folds and 3.95 seconds with the masked reads in this PR. The first checker took 1.44 and 1.61 seconds respectively. These samples exclude the column joins and the rank argument. In the primary proof the coefficient reads bound the quotient to 64 or 192 bits. Large shifts remain in the later column transforms. Nanoda has passed small samples only.

[Alternate proof and timings](alternate/README.md) · [Checker comparison](measurements/comparison.md) · [Full measurement record](measurements/timings.json) · [Experiment log](measurements/experiments.md) · [Run log](measurements/replay.log)

The first row uses the same proof as the 1,828.498-second compile and first replay on the i9 under WSL. The [current configuration](https://github.com/MuncleUscles/keccak-proving/blob/6cbf0a75247ad2292728b58f814d8e15d5d3abdd/.open-math/open.json#L7-L11) advances the protocol since measurement. The policy and Dockerfile are byte-identical across the two pins. The updated verifier accepted the submission format. Its [audit code](https://github.com/MuncleUscles/pnp.fun/blob/90a21d18db29f5316850f09b639d300b5b8bf1c6/lean/full_lean/audit_driver.py) gave [identical reports](measurements/audit-recheck.txt) on both archived exports and their original baselines. The instructions below pin the measured version. The [compiler retained for diagnostics](https://github.com/MuncleUscles/pnp.fun/blob/90a21d18db29f5316850f09b639d300b5b8bf1c6/scripts/verify_full_lean.py#L228-L231) cannot share reductions with the kernel containers. The [module schedule](https://github.com/MuncleUscles/pnp.fun/blob/90a21d18db29f5316850f09b639d300b5b8bf1c6/scripts/verify_full_lean.py#L613-L631) compiles accepted dependencies once per job and [exports their targets with the root](https://github.com/MuncleUscles/pnp.fun/blob/90a21d18db29f5316850f09b639d300b5b8bf1c6/scripts/verify_full_lean.py#L500-L517). This proof is standalone.

## How to review the proof

1. [Cancel a suffix of the circuit](Candidate.lean#L4077). If the circuit uses at most 1,620 AND gates, there are at most 1,599 after the first 21. Some nonzero linear combination of the 1,600 outputs cancels all these later gates. The remaining function has degree at most 22. The [mask-counting argument](Candidate.lean#L161) makes this step explicit.
2. [Restrict the input](Candidate.lean#L564). Vary the low 26 bits of the first lane, put 2 in the second lane and zero the other lanes. Check the [connection to the EthLib permutation](Candidate.lean#L4232).
3. [Compute the coefficients](Candidate.lean#L4667). All 67,108,864 inputs are evaluated. The proof identifies the retained bits with the Boolean coefficients on the restriction.
4. [Check the rank](Candidate.lean#L3945). The 1,600 selected coefficients of degree at least 23 form an invertible matrix over the two-element field. [Separation](Candidate.lean#L4055) forces the output mask from step 1 to vanish, a contradiction.

## Implementation

Each packed natural number stores one lane from 8,192 states in adjacent 64-bit cells. A width invariant lets us rotate the cells with a mask, multiplication, addition and a right shift of at most 63 bits. The 24 rounds use fixed masks and pass their lanes directly. Lean checks the expanded expression against the reference by reflexivity. A closed formula generates the initial labels. The kernel checks each of the 8,192 batches separately, so the generator can skip compiling their constants individually.

An upward Boolean transform processes all 13 axes. The reader masks each desired interval before shifting it down. Thirteen intervals hold one 64-bit field apiece. One interval holds the last three adjacent fields. Lean proves this is equivalent to the original sixteen reads. The join handles all 64 output coordinates of one lane at a time. It postpones their permutation until after the seven-axis transform over 128 batches. A separate equality lets the final comparison read one 16-output fragment directly, without reconstructing the other three. The last stage shares a single lookup across all sixteen outputs stored in that fragment. Each saved natural number is an expression joining four chunks of at most 3,328 bits. Shorter literals reduce the cost of decimal conversion during export and parsing. Lean checks the assembled words against the computation. The result combines 64 groups of 457 bits per output. The proof counts output masks and suffix masks directly and uses the Boolean degree bound on the remaining prefix.

[Rotation formula](Candidate.lean#L2432) · [Width proof](Candidate.lean#L2437) · [Round correctness](Candidate.lean#L2791) · [Round expansion](Candidate.lean#L2805) · [Selection proof](Candidate.lean#L1486) · [Table generator](Candidate.lean#L3447) · [Column reader](Candidate.lean#L3041) · [Final row comparison](Candidate.lean#L4552)

## Verification and reproduction

The [semantic audit](measurements/report.json) matches the [enrolled statement](https://github.com/MuncleUscles/keccak-proving/blob/72cbae1d1ccc59723c18fb28628fa96125480f65/.open-math/open-policy.json#L50-L56). It found 7,329 canonical bytes, zero local definitions and exactly three axioms, `propext`, `Classical.choice` and `Quot.sound`. See [the canonical text](measurements/statement.txt). The proof contains 242,464 UTF-8 source bytes and occupies 247,800 bytes.

Use Python 3.12, Lean 4.36.0, the [track's EthLib pin](https://github.com/MuncleUscles/keccak-proving/blob/72cbae1d1ccc59723c18fb28628fa96125480f65/.open-math/open-policy.json#L19-L24) and the [pinned tools](https://github.com/MuncleUscles/pnp.fun/blob/05a99f553d7919ce0cb8f4b60ce76d6614269d97/github/FullLeanV7.Dockerfile). Start in this directory in an isolated build environment with `leanexport` and `leanchecker` on PATH. The proof includes Lean elaborators. The script verifies the bundle digest and reassembles its source with the [pinned verifier](https://github.com/MuncleUscles/keccak-proving/blob/72cbae1d1ccc59723c18fb28628fa96125480f65/.open-math/open.json#L7-L10).

```bash
sha256sum --check SHA256SUMS
proof_dir="$PWD"
git clone https://github.com/MuncleUscles/pnp.fun.git pnp
git -C pnp checkout --detach 05a99f553d7919ce0cb8f4b60ce76d6614269d97
python3 replay.py --pnp "$proof_dir/pnp" --prepare-only
git clone https://github.com/ethereum/EthLib.git EthLib
git -C EthLib checkout --detach 212d502f4cdecf59985e427a7c31e5a623be5416
cd EthLib
lake exe cache get
lake build EthLib.Cryptography.Proofs.Hash.Keccak.Permutation \
  EthLib.Cryptography.Proofs.Hash.Keccak.Rounds \
  EthLib.Cryptography.Proofs.Hash.Keccak.State
lake env python3 "$proof_dir/replay.py" --pnp "$proof_dir/pnp" --first
```

Use a fresh `--work` directory for each build. The script checks assembly, compiles with `--trust=0 -j2`, checks the target and compares the matrix bytes. With `--first` it replays `leanchecker` and runs the audit. `--full` additionally requires `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche` and `con-ron`. The measured export is 168,907,685 bytes. Each run regenerates its own export. Lean may warn about simplification of a large power or an unused proposition binder.

### Independent numerical check

From the directory containing [recheck.cpp](recheck.cpp), run

```bash
g++ -std=c++20 -fopenmp -O3 -Wall -Wextra recheck.cpp -o recheck
OMP_NUM_THREADS=2 ./recheck 26 witness.bin
```

The scalar path regenerates the round constants and rotations. It transforms the complemented cube using 15 and 11 axes and eliminates the rows by pivot bit. The [independent run](measurements/independent.log) reproduced every row and obtained rank 1,600. Each of the 1,600 records in `witness.bin` contains a four-byte support mask followed by a 200-byte coefficient vector in little-endian order. The masks of weights 23, 24 and 25 occur 1,326, 249 and 25 times respectively.

## Attribution

[PR #257](https://github.com/MuncleUscles/keccak-proving/pull/257) reported the numerical bound. Earlier formal attempts include [#475](https://github.com/MuncleUscles/keccak-proving/pull/475), [#593](https://github.com/MuncleUscles/keccak-proving/pull/593), [#660](https://github.com/MuncleUscles/keccak-proving/pull/660) and [#721](https://github.com/MuncleUscles/keccak-proving/pull/721). See also [#794](https://github.com/MuncleUscles/keccak-proving/pull/794) and [#845](https://github.com/MuncleUscles/keccak-proving/pull/845). The source retains the earlier Lean attributions, including #10, #404, #476, #511, #519, #826 and #855. The [1,616 proof](https://github.com/MuncleUscles/keccak-proving/pull/934) uses a different restriction. This optimization continues [the 1,621 proof](https://github.com/evgk/keccak-proving/tree/8f6422d788bb0869af42ad9e31af1fa233f93d7f/reproduction/keccak-1621-v7). See [the discussion of the time limit](https://github.com/MuncleUscles/pnp.fun/issues/321).
