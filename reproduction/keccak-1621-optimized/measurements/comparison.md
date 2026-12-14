# Comparing the coefficient readers and cache strategies

The two proofs give the same 1,600 by 1,600 binary matrix after evaluating 67,108,864 inputs. Lean checks the arithmetic in 8,192 batches. The [primary proof](../Candidate.lean#L1440) runs the transform upward, masks each requested field and shifts it down. The [alternate proof](../alternate/Candidate.lean#L1920) computes fewer transform steps by folding parities downward. Its intermediate quotients are much wider. That saves time on the first checker and costs time on Nanoda.

## Isolating the numerical equalities

Each row reports wall time in seconds on two ARM64 CPUs. The export contains the first `n` numerical equalities and their dependencies. The two checkers read the same file independently. Timings include checker startup and exclude export. The 8-batch row gives the median of four runs per proof in alternating order. Other rows give one observation. A dash marks a test we did not run.

| Batches | First checker, alternate | First checker, primary | Nanoda, alternate | Nanoda, primary |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0.30 | 0.27 | 1.21 | 0.38 |
| 8 | 0.525 | 0.610 | 4.405 | 1.205 |
| 32 | 1.44 | 1.61 | 16.95 | 3.95 |
| 128 | — | 5.85 | — | 15.15 |

For the primary proof we also exported the first group certificate, `Dense.cert0`, and the first column check, `Dense.checked0`, separately. The certificate took 6.81 seconds on the first checker and 15.74 on Nanoda. The column check took 1.90 and 0.95 seconds. The certificate already includes the 128 numerical equalities. Adding the 128-batch row would double count them.

These observations motivated the selection of the primary proof. They exclude the final matrix comparison, the rank argument and other parts of the full theorem. Multiplying the sample by 64 does not yield a verified time for the full proof. In particular, timing the same export on a different processor can change the comparison.

### x86-64 cross-check

We transferred the exact same two 32-batch exports to an i9-13900HX under WSL and verified their SHA-256 digests. With Lean 4.36.0 and affinity to CPUs 2 and 4, both checkers accepted both files. A single wall-time observation per checker and proof gave the following results, in seconds.

| Checker | Alternate | Primary |
| --- | ---: | ---: |
| leanchecker | 2.388 | 2.782 |
| Nanoda | 15.324 | 3.633 |

The first checker favored the downward folds on both machines. Nanoda favored the masked reads on both machines. The hosted environment uses x86-64, but its speed and total run time are unknown.

### Reproduce the isolated samples

Build each variant with `--first` using the [primary instructions](../README.md#verification-and-reproduction) and [alternate instructions](../alternate/README.md#reproduction). Use the same Lean 4.36.0 distribution with `leanexport`, `leanchecker` and `nanoda_bin` on PATH. From the EthLib directory run

```bash
for sample in 1 8 32 128 cert0 checked0
do
    lake env python3 "$proof_dir/sample.py" --work "$proof_dir/build" \
        --pnp "$proof_dir/pnp" --sample "$sample"
done
for sample in 1 8 32
do
    lake env python3 "$proof_dir/alternate/sample.py" --work "$proof_dir/alternate/build" \
        --pnp "$proof_dir/pnp" --sample "$sample"
done
```

Each helper verifies the assembled source and creates a fresh partial export. Compare the SHA-256 with [the measured digests](comparison.json). A partial export is useful for profiling only. The primary proof's full export is 168,907,685 bytes.

## What can be shared

- **Compiling the table.** Lean prepares the next numerical row while checking the previous one. In two runs over 256 batches with column checks, this took 12.63 and 12.67 seconds. Synchronous evaluation took 19.64 and 19.57. Preparing 2, 4, 8 or 16 at a time did not beat the best one-row result. Keeping separate tasks for each row at queue depths of 1, 2, 4 and 8 also made little difference. Eight 256-batch runs took between 12.55 and 12.71 seconds.
- **Within one declaration.** The [Lean kernel caches reductions](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp#L720-L736). Grouping 1, 2, 3 or 4 ordinary batches into one equality gave median first-checker times of 4.620, 4.525, 4.695 and 4.725 seconds over 96 batches. Pairing increased peak memory from about 533,000 to 948,000 KiB. In this test compilation rose from 10.70 to 10.96 seconds, more than the replay saving.
- **Across checkers.** The [v7 verifier](https://github.com/MuncleUscles/pnp.fun/blob/90a21d18db29f5316850f09b639d300b5b8bf1c6/scripts/verify_full_lean.py#L355-L375) gives each kernel an independent copy of the proof data through a read-only mount. No reduction cache goes from one checker to the next. The [optional compiler probe](https://github.com/MuncleUscles/pnp.fun/blob/90a21d18db29f5316850f09b639d300b5b8bf1c6/scripts/verify_full_lean.py#L228-L231) runs after mandatory checks. The [preverification cache](https://github.com/MuncleUscles/pnp.fun/blob/90a21d18db29f5316850f09b639d300b5b8bf1c6/github/preverify-cache.mjs#L92-L104) checks a signed result for a specific candidate. It cannot supply a partial proof of a revised submission.

### Additional tests

- Joining two batches in one wider number changed median replay from 5.17 to 5.04 seconds for 96 batches, while peak memory rose from approximately 533,000 to 990,000 KiB. This is a different test from placing two ordinary batches in one declaration.
- Rotating every lane by an extra common offset and adjusting the round constants gave 5.080, 4.995 and 5.070 seconds at offsets of 0, 32 and 40 bits in 96-batch samples. Smaller differences can reflect load.
- In an arithmetic-only checksum test, a width of 8,192 took 3.24 and 3.16 seconds for 80 batches. A width of 8,188 took 5.44 seconds. This test excludes the extraction of coefficients and the rank argument.
- Packing sparse coefficients with a Mersenne remainder took 4.83 to 4.98 seconds on 80 batches, against about 3.78 for masked reads. Replacing several high transform axes with prefix sums did not yield consistent savings.

### The first round and final complements

An arithmetic test on 64 batches suggested a 5.6% gain from specializing the first round and omitting the final complement on selected lanes. Median time over six runs per variant fell from 3.140 to 2.965 seconds. The test compared both words of every batch to a numerical reference. It used the earlier output permutation and excluded the column join.

We proved that a constant complement has no effect on any retained coefficient. The Boolean transform is linear under XOR, and the transform of the all-ones mask vanishes on every selected field. [Complement.lean](../Complement.lean) proves this for the primary proof. To check the lemma after the primary build, run the following from the EthLib directory.

```bash
lake env sh -c 'export LEAN_PATH="$1/build:$LEAN_PATH"
    lean --trust=0 -j2 "$1/Complement.lean"' sh "$proof_dir"
```

On the first 128-batch group including its column check, the first round change alone went from 8.120 to 8.055 seconds. Including the complement lemma and removing the final complements went from 7.955 to 8.080 seconds. Each comparison used four runs per version. The [main measurements](experiments.md) include both series. Neither change is in the main proof.

Replacing left shifts with multiplication by precomputed powers of two also failed to save time. It took over 6.6 seconds for 64 batches on the first checker, compared with about 3.15 seconds for the shifts. The screening log labels this experiment `sharedPow` and the six repeated first-round measurements `powerRepeat`.

[Raw data](comparison.json) lists each isolated export and timing. In the screening logs, `pumpJobs` uses 0 for synchronous and 1 for lookahead, with `only` indicating no column checks. `rowPump` records prefetch depth and `ringRows` records the bounded queue depth. `checkContext` records the number of ordinary batches per equality. The numeric rows for these compiler tests give elapsed, user and system seconds, then maximum RSS in KiB and minor faults where present. The other screening rows report either phase and exit status with wall time, or variant, elapsed time, user time and peak RSS. These small tests are separate from the [full runs](experiments.md).
