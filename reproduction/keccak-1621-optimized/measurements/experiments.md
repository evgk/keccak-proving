# Timing the 1,621-AND Lean proof

## Full inputs

All entries below cover the 26-variable restriction. Each row gives the Lean compilation time and first kernel replay time in seconds. The original measurements are preserved in [the first version](https://github.com/evgk/keccak-proving/blob/8f6422d788bb0869af42ad9e31af1fa233f93d7f/reproduction/keccak-1621-v7/measurements/timings.json). Timings are from an i9-13900HX under WSL. The machine also ran other work, so small differences are uncertain. Some changes build on earlier ones.

| Version | Compile | leanchecker |
| --- | ---: | ---: |
| [Original PR #950](https://github.com/MuncleUscles/keccak-proving/pull/950) | 3398.766 | 2777.824 |
| Specialized round evaluation | 2638.201 | 1537.244 |
| Repeated masks and lane complements | 1774.673 | 1409.590 |
| Group the bits of each lane by position | 1639.891 | 1103.873 |
| Use the lane width invariant in rotations | 1471.276 | 1033.196 |
| Select coefficients before merging lane bits | 1231.653 | 943.566 |
| Pass the 25 lanes directly and simplify input generation | 1237.598 | 950.262 |
| Prepare the next batch while checking the current one | 947.928 | 886.979 |
| **Explicit rounds and fixed column joins** | **823.958** | **791.460** |

The last row corresponds to [this Lean file](../Candidate.lean). The PR includes the complete artifact for that row. The faster column reader and explicit round chain passed the full proof and the matrix check. The final proof keeps the previous direct lane passing step because it also makes the explicit chain possible. Only the first two columns of timings are comparable across the entire series.

## Further experiments

Each comparison used the 80 batch indices `(8109 + 37*i) % 8192` for `0 ≤ i < 80`. Each batch contains 8,192 inputs. Lean checked the two packed outputs of every batch for equality with the original evaluator. The entry point for these small tests was the numerical evaluator. The full rank proof, column joins and audit were outside the timed comparison. Experimental transformations that passed this check have not been established as identities for arbitrary inputs.

| Change | Compile test | Replay test | Mean of four extra replays |
| --- | ---: | ---: | ---: |
| Baseline using direct calls between rounds | 7.309 | 6.436 | 6.694 |
| Pass the starting lanes directly | 7.160 | 6.449 | — |
| Pack the final lanes directly | 7.087 | 6.451 | — |
| Skip final lane complements before extraction | 7.081 | 6.439 | — |
| Balance output packing and use direct inputs with no final complements | 7.165 | 6.256 | 6.554 |
| Substitute the starting state in round one | 7.170 | 6.404 | — |
| Simplify constant expressions in round one | 7.095 | 6.417 | — |
| Inline the simplified first round | 7.142 | 6.468 | — |
| Give the rotation masks separate names | 7.293 | 6.489 | — |
| Inline the five column parities | 7.204 | 6.380 | 6.659 |
| Inline the five corrections in the mixing step | 7.102 | 6.398 | — |
| Specialize the return type of the round function | 7.235 | 6.336 | 6.641 |
| Combine two rounds per function call | 7.466 | 6.622 | — |
| Expand the input bits with fixed shifts | 7.479 | 7.151 | — |

For the repeats, the order alternated between forward and reverse. The best average moved from 6.694 to 6.554 seconds, or about 2.1%. This small difference in one part of the computation does not justify extrapolating a large full-run improvement. The publication retains the fastest version verified against the complete theorem.

The [JSON data](experiments.json) includes the separate runs. The [timing record](timings.json) reports only full phases of the optimized version. The [scalar check](independent.log) is separate from Lean and from the verifier's deadline.
