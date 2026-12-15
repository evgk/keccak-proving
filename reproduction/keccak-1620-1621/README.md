# Full-round Keccak-f[1600] circuit lower bounds

This directory contains three standalone Lean proofs. They address circuits with arbitrary affine preprocessing, chronological binary AND gates, free affine combinations of earlier wires and all 1,600 output bits. Each final theorem quantifies over every input state. The proofs use the EthLib permutation for all 24 rounds.

| Proof | Inputs evaluated | Rows | Local replay status |
| --- | ---: | ---: | --- |
| [1,620 ANDs, full cube](1620/Candidate.lean#L5702) | 33,554,432 | 1,920 | Lean, exact target, `leanchecker` and audit |
| [1,620 ANDs, one face omitted](1620-punctured/Candidate.lean#L5667) | 32,505,856 | 3,040 | Lean, exact target, all six checkers and audit |
| [1,621 ANDs, full cube](1621/Candidate.lean#L4965) | 67,108,864 | 1,600 | Lean, exact target, `leanchecker` and audit |

These are local results. None of these three bundles has a hosted verification receipt. The 1,621 proof has the [milestone statement hash](https://github.com/MuncleUscles/keccak-proving/blob/ce36af01b34e1e23a8f1b48b7eddfc0924c3840d/.open-math/open-policy.json#L50-L56). That match establishes the identity of the target. It confers no milestone credit.

## What changes at 1,620

Suppose 1,619 ANDs suffice. A nonzero linear combination of the 1,600 output coordinates cancels the contributions of at most 1,599 final gates. The resulting Boolean function `f` can be computed using at most 20 gates. Its degree is at most 21. On the 24-variable restriction of [#1821](https://github.com/MuncleUscles/keccak-proving/pull/1821), even the full set of coefficients above degree 21 gives just 301 equations. In coordinates aligned with any one nonzero multiplier, the product argument adds at most 253 more. This leaves far too few equations to exclude all nonzero output masks.

Here we use 25 directions. In each of the first three χ steps, the two operands of each nonlinear term together depend on at most one free parameter. Both operands can vary with that same parameter. Every Boolean function of one bit is affine, so these products stay affine on the chosen family. The [disjointness test](1620/Candidate.lean#L811-L818) checks this condition across distinct directions. The [chart proof](1620/Candidate.lean#L1024) handles these steps once. Internally it uses 26 parameters and ignores the final parameter for this bound. The packed calculation continues from the input to the fourth χ step. The [permutation correspondence](1620/Candidate.lean#L5371) connects the bit calculation to EthLib.

1. The [leading-degree argument](1620/Candidate.lean#L259) expresses `f` modulo degree 20 as either zero or a product of 21 affine forms. In the nonzero case the factors are independent modulo constants. Their span together with the constant has codimension at most four in the 26-dimensional space of affine functions on 25 variables. The [multiplier lemma](1620/Candidate.lean#L361) gives a nonzero linear form `L` on the last five coordinates for which `L f` also has degree at most 21.
2. For support `S` of size 22, the coefficient of `xᵢ f` at `S` vanishes if `i` is outside `S`. Otherwise it is the sum of the coefficients of `f` at `S` and `S ∖ {i}`. The former is already zero by degree. The [product equations](1620/Candidate.lean#L5075) therefore use only degree-21 rows obtained by erasing a selector coordinate.
3. We keep 16 patterns on the low 13 coordinates. There are 1,352 ordinary rows of degree at least 22. In terms of omitted coordinates, the erasures use all 5 quartets containing four selectors, all 200 containing three, and 360 containing two. The last group uses the same 36 outside pairs with each of the ten selector pairs. Three alignment rows bring the total to 1,920.
4. The [common elimination](1620/Candidate.lean#L5199) supplies 1,344 pivots. For each of 31 possible multipliers we use 19 packets of 16 positions from a pool of 390 supports. The [index table](1620/Candidate.lean#L4950) fits in 475 bits. The [remaining checks](1620/Candidate.lean#L5205) supply 256 more pivots in every case. The only possible output mask is zero, a contradiction.

The [independent packet check](1620/verify_packets.py) regenerates all 95 packet indices. It scores the last packet on its six genuine positions and adds ten repeated positions only after selection. It uses the extracted coefficient vectors. The [scalar check](1620/recheck.cpp) independently recomputes the vectors from round one and checks rank with the full support pool. Neither program is imported by Lean.

### A storage bound for this layout

[`CoefficientStorage.storage_bound`](1620/Storage.lean#L190) is a separate Mathlib theorem. Let `p` count ordinary rows and `e` count degree-21 erasures. Suppose the ordinary rows use at most 16 different restrictions to a set of 13 low coordinates. Splitting by the number of omitted high coordinates gives `p ≤ 16·13 + 14·66 + 220 = 1,352`. Each of the five single-coordinate tests must span 1,600 dimensions, even when allowed every ordinary row and every erasure incident to that coordinate. Counting incidences gives

```text
5 · (1,600 − p) ≤ 2e + 200 + 2 · 5
p + e ≥ 1,867
```

Any allocation in 64-row blocks must therefore contain at least **1,920 slots**. This proves optimality of the block count within these hypotheses. It imposes no run-time lower bound and leaves other representations open. The main theorem verifies its own ranks and uses no assumption from the storage theorem.

### Why the smaller sample took longer

The [alternate proof](1620-punctured/Candidate.lean#L5049) omits all inputs for which the last five parameters are one. A support containing those five may have unobserved subsets. Every erasure used in its product equation removes one of the five, so its coefficient is computable. For this construction the saving of 1,048,576 evaluations comes with a larger rank certificate. There are 895 ordinary rows, 2,145 erasures and 880 common pivots. Each multiplier then needs 720 further pivots. The proof tests 48 packets of 16 positions per multiplier.

### Transfer to 1,621

The [26-variable proof](1621/Candidate.lean#L836) leaves 21 ANDs after cancellation. The masked output has degree at most 22. An invertible 1,600-row matrix of ordinary coefficients suffices, with 1,326 rows of degree 23, 249 of degree 24 and 25 of degree 25. The multiplier tests are unnecessary here.

The two full-cube proofs share the following implementation choices.

- Represent each lane across 8,192 assignments as a natural number with 64-bit cells. The [rotation identity](1620/Candidate.lean#L2506) moves the low bits of each cell up by one cell using a mask, multiplication and addition. The [round implementation](1620/Candidate.lean#L3276) accounts for the resulting offset during the calculation.
- Specialize the affine calculation and prove its equivalence to the bit-vector version. Incorporate the high-coordinate offset in a 4,096-bit seed before the last seven doublings.
- Read the 25 lanes in groups of 9, 8 and 8. [Generate ordinary declarations](1620/Candidate.lean#L4066) for the computed words. Split large literals into smaller chunks for export. The kernel proves their values by definitional equality.
- Check the [final comparison](1620/Candidate.lean#L5658) once per 64 output bits. The exported argument avoids intermediate output tables used by the producer.

## Timing measurements

[Phase data, digests and export sizes](comparison.json) were collected on a shared ARM64 Cortex-X925 host, with each job restricted to two CPUs. Each line is a single run. Small differences can reflect host load. Seconds are elapsed time within the measured phases. The subtotal includes just the first checker, `leanchecker`. It omits five replays, the extra local signature and matrix checks, and job setup.

| Version | Compile | Export | First checker | Baseline + audit | Subtotal |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1,619 reference | 168.320 | 12.312 | 126.558 | 37.632 | 344.822 |
| 1,620, one face omitted | 251.110 | 22.560 | 200.169 | 43.987 | 517.826 |
| 1,620, full cube | 243.440 | 18.038 | 191.949 | 42.147 | 495.574 |
| Simpler affine checks | 238.170 | 18.049 | 189.037 | 42.304 | 487.560 |
| Fused readout | 236.710 | 14.264 | 187.275 | 40.605 | 478.854 |
| Earlier input corrections | 238.100 | 14.243 | 184.945 | 40.585 | 477.873 |
| 9 + 8 + 8 lanes | 234.980 | 14.294 | 184.937 | 40.567 | 474.778 |
| [1,620, 19 packets per multiplier](1620/timings.json) | 233.720 | 14.227 | 185.115 | 40.598 | **473.660** |
| [1,621, full cube](1621/timings.json) | 402.120 | 23.982 | 335.885 | 48.615 | **810.602** |

The full-cube 1,620 subtotal is 8.53% below the first 1,620 construction. The [earlier 1,621 proof](https://github.com/evgk/keccak-proving/blob/7f8ffed0db278333a9782a887e962682f3bdd192/reproduction/keccak-1621-optimized/measurements/timings.json) took 932.246 s for these phases on the same machine, with a different CPU assignment and verifier revision. The 1,621 subtotal fell 13.0%. A separate [x86-64 reproduction](1620/x86-timings.json) of the full-cube 1,620 proof produced the same export, witness and semantic report. Its subtotal was 701.529 s.

### How to interpret the hosted time limit

The two complete local reference runs used the same checker set. All six checkers accepted each of the two exports. Each replay read the same bytes within its run.

| Seconds | [1,619](https://github.com/MuncleUscles/keccak-proving/pull/1821) | [1,620, one face omitted](1620-punctured/timings.json) |
| --- | ---: | ---: |
| Compile and export | 180.632 | 273.670 |
| leanchecker | 126.558 | 200.169 |
| leanchecker-paranoid | 140.167 | 217.726 |
| lean4lean | 149.327 | 229.767 |
| nanoda | 160.906 | 295.497 |
| con-leche | 110.839 | 194.963 |
| con-ron | 265.082 | 507.880 |
| Baseline and audit | 37.632 | 43.987 |
| **Measured phase sum** | **1,171.143** | **1,963.659** |

The [1,619 hosted job](https://github.com/MuncleUscles/keccak-proving/actions/runs/49471852768/job/152293906380) took 2,063 s for isolated verification, from 05:40:14 to 06:14:37 UTC on 15 December 2026. The export digest matched the local run. Queueing, funding checks and image setup are outside this interval. Policy v7 applies a [single 2,400 s deadline](https://github.com/MuncleUscles/pnp.fun/blob/b74fe5c1454dfd63050b40d5a04358626f3e1f57/scripts/verify_full_lean.py#L578) on [two AMD64 CPUs](https://github.com/MuncleUscles/pnp.fun/blob/b74fe5c1454dfd63050b40d5a04358626f3e1f57/scripts/verify_full_lean.py#L145-L147).

For a rough projection take the five other local replay times divided by the first replay in either reference run. This gives factors of 6.529 and 7.223. Using `(473.660 + 185.115 × factor) × 2063 / 1171.143` gives **49.4 to 53.2 minutes** for the full-cube 1,620 proof on the host. This is a sensitivity calculation from two local references and one hosted observation. Different arithmetic costs, memory pressure and setup times can change the result. There is no hosted measurement for this proof.

## Reproduction

Start in this directory. The [manifest](SHA256SUMS) covers the inputs, outputs and scripts. The quick checks require Python 3.12, a little-endian machine, a C++20 compiler and OpenMP. Keep assertions enabled.

```bash
sha256sum --check SHA256SUMS
python3 -I -B 1620/verify_packets.py 1620
for variant in 1620 1620-punctured 1621
do
  g++ -std=c++20 -fopenmp -O3 -Wall -Wextra "$variant/recheck.cpp" -o "$variant/recheck"
  OMP_NUM_THREADS=2 "$variant/recheck" "$variant/witness.bin"
done
```

Each [binary witness](1620/witness.bin) has records in ascending support order. Each record consists of a four-byte support mask followed by a 200-byte output coefficient, both little-endian. The scalar programs read the affine offset and directions embedded in their C++ sources. They recompute all 24 rounds with independently generated rotations and constants, then use a Boolean transform on the complemented cube. The recorded scalar logs use eight OpenMP threads on x86-64. They are separate from the proof timings.

### Lean and the policy audit

Use Lean 4.36.0, the [track's pinned libraries](https://github.com/MuncleUscles/keccak-proving/blob/ce36af01b34e1e23a8f1b48b7eddfc0924c3840d/.open-math/open-policy.json#L14-L25) and the [checker builds](https://github.com/MuncleUscles/pnp.fun/blob/b74fe5c1454dfd63050b40d5a04358626f3e1f57/github/FullLeanV7.Dockerfile). Run in an isolated build environment. The Lean proofs include elaborators. Put `leanexport` and `leanchecker` on PATH for the first replay.

```bash
proof_dir="$PWD"
git clone https://github.com/MuncleUscles/pnp.fun.git pnp
git -C pnp checkout --detach b74fe5c1454dfd63050b40d5a04358626f3e1f57
for variant in 1620 1620-punctured 1621
do
  python3 -I -B replay.py "$variant" --pnp pnp --prepare-only
done
git clone https://github.com/ethereum/EthLib.git EthLib
git -C EthLib checkout --detach 212d502f4cdecf59985e427a7c31e5a623be5416
cd EthLib
lake exe cache get
lake build EthLib.Cryptography.Proofs.Hash.Keccak.Permutation \
  EthLib.Cryptography.Proofs.Hash.Keccak.Rounds \
  EthLib.Cryptography.Proofs.Hash.Keccak.State
lake env lean --trust=0 -j1 "$proof_dir/1620/Storage.lean"
lake env python3 -I -B "$proof_dir/replay.py" 1620 --pnp "$proof_dir/pnp" --first
```

Replace `1620` on the last line with `1620-punctured` or `1621` to run the other proofs. The [replay script](replay.py) creates a fresh output directory for each variant. Supply `--work PATH` to choose a different new directory for a repeat. With neither replay flag it compiles the proof, checks its exact target and compares the extracted witness. With `--first` it additionally exports the proof, replays the first checker and runs the baseline and semantics audit. With `--full` it runs all six checkers, requiring `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche` and `con-ron` as well. The local script does not emulate the hosted time limit.

Each [audit](1620/report.json) records the canonical type, zero local definitions, no direct proof dependencies and only `propext`, `Classical.choice` and `Quot.sound`. The statement hash uses the stable JSON of `canonical_semantics`. The SHA-256 of the 7,329-byte rendered statement appears separately in each timing record. Warnings about the simplifier's exponent threshold are expected.

## Sources and scope

[PR #248](https://github.com/MuncleUscles/keccak-proving/pull/248) and [#268](https://github.com/MuncleUscles/keccak-proving/pull/268) reported numerical 1,620 bounds. [#257](https://github.com/MuncleUscles/keccak-proving/pull/257) reported 1,621 numerically. The formal arguments build on the [circuit model](https://github.com/MuncleUscles/keccak-proving/pull/10), [lane correspondence](https://github.com/MuncleUscles/keccak-proving/pull/404), [coefficient method](https://github.com/MuncleUscles/keccak-proving/pull/476) and [leading-degree product argument](https://github.com/MuncleUscles/keccak-proving/pull/511). See also [#519](https://github.com/MuncleUscles/keccak-proving/pull/519), [#826](https://github.com/MuncleUscles/keccak-proving/pull/826), [#855](https://github.com/MuncleUscles/keccak-proving/pull/855) and [#934](https://github.com/MuncleUscles/keccak-proving/pull/934).

The 1,621 work continues [#950](https://github.com/MuncleUscles/keccak-proving/pull/950) and [#1086](https://github.com/MuncleUscles/keccak-proving/pull/1086). An [earlier hosted attempt](https://github.com/MuncleUscles/keccak-proving/blob/8a4b74ed3de3f3d09c63b657e4a429835a9dead2/reports/pr-950-51d3214b7995-1a969a3eaf64.json) timed out. See the [verification time discussion](https://github.com/MuncleUscles/pnp.fun/issues/321) for context.

Prepared by evgk with Codex. Original contributions are available under [CC0-1.0 OR MIT OR Apache-2.0](LICENSE).
