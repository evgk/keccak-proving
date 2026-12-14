# Alternate proof using downward parity folds

This is the standalone variant with the shortest measured time through the first checker and semantic audit in the [full series](../measurements/experiments.md). The primary [PR proof](../README.md) uses the same statement and matrix. It is preferable for the six-checker protocol because it avoids the largest quotients in the coefficient reads.

## Measured phases

The following times are from one local ARM64 run restricted to two CPUs. The subtotal excludes the additional target check and witness dump.

| Phase | Seconds |
| --- | ---: |
| Compile | 417.238 |
| Export | 31.175 |
| First replay | 358.944 |
| Baseline | 37.306 |
| Audit | 15.217 |
| **Subtotal** | **859.880** |

Compilation and the first checker together took 776.182 seconds. The [full log](measurements/replay.log), [phase data](measurements/timings.json) and [audit](measurements/report.json) refer to this export only. The five remaining full replays are unmeasured. This proof has no hosted verification.

## What differs

The [coefficient selector](Candidate.lean#L1920) computes the first three coefficients from parities on subsets of the lower half. It folds upper axes for two more coefficients. A shared transform of length 1,024 supplies the remaining eleven. The [selection theorem](Candidate.lean#L1576) identifies all sixteen with the required 13-axis transform.

These folds need wide right shifts. On the first 32 batches the local Nanoda binary took 16.95 seconds, against 3.95 for the [masked version](../Candidate.lean#L1477). See the [sample data and commands](../measurements/comparison.md) for the tradeoff between the first and fourth checkers.

## Reproduction

Check out the entire parent directory so the script can read the shared [target](../target.json), [statement](../measurements/statement.txt) and [matrix](../witness.bin). Follow the [parent setup](../README.md#verification-and-reproduction) through the EthLib build. From the EthLib directory with `proof_dir` still set to the parent directory, run

```bash
python3 "$proof_dir/alternate/replay.py" --pnp "$proof_dir/pnp" --prepare-only
lake env python3 "$proof_dir/alternate/replay.py" --pnp "$proof_dir/pnp" --first
```

For a new build use a fresh `--work` directory. The [attribution and source history](../README.md#attribution) apply to both proofs.
