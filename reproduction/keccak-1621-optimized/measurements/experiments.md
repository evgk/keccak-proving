# Measuring the proof of the 1,621-AND bound

## What the measurements cover

We checked the same statement and matrix on two machines. Each full run covers 8,192 batches of 8,192 inputs. The subtotal adds export, baseline generation and semantic audit to compilation and the first replay. It omits the five additional checkers, process startup inside the hosted runner and two local sanity checks. All times are in seconds. The CPU also ran unrelated work during some tests, so small changes can reflect system load.

## Full runs on ARM64

These runs used a shared Cortex-X925 machine with affinity to two CPUs. The first row and the last WSL row below use the same proof file and exported proof digest. They show how much absolute times can change across hosts.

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

## Repeated checks on ARM64

Each test replays the first group of 128 batches including its column checks and any setup required by those declarations. The final comparison of all 64 groups and the rank argument are outside these samples. We alternate the order, keep all measurements, and use the median elapsed time of each variant. A negative change means a faster replay. Each row compares variants tested in the same session.

| Change | Replays per variant | Before | After | Change in time |
| --- | ---: | ---: | ---: | ---: |
| Compute only the selected transform branches | 4 | 10.840 | 10.070 | -7.1% |
| Expand the output selector | 6 | 10.115 | 9.480 | -6.3% |
| Fold the first three fields as parities | 4 | 9.520 | 9.185 | -3.5% |
| Fold parities and skip individual row compilation | 6 | 9.365 | 9.145 | -2.3% |
| Include the closed-form input and change multiplication order | 6 | 9.400 | 8.720 | -7.2% |
| Read each saved row directly and use two groups of 50 | 4 | 8.810 | 8.705 | -1.2% |
| Use explicit reflexivity proof terms | 4 | 8.675 | 8.600 | -0.9% |
| Read 64 columns at once | 4 | 8.445 | 8.330 | -1.4% |
| Delay the bit permutation until after the join | 6 | 8.435 | 8.175 | -3.1% |
| Combine mask counting and 64-column joins with the delayed permutation | 6 | 8.810 | 8.150 | -7.5% |
| Split each saved word into four shorter numbers | 6 | 7.435 | 7.250 | -2.5% |
| Try five equal words per batch | 4 | 8.135 | 8.260 | +1.5% |
| Use 13 upward steps to avoid wide quotients | 4 | 8.105 | 9.240 | +14.0% |
| Use exact masks and extract three adjacent fields together | 4 | 9.100 | 8.760 | -3.7% |
| Use a recursive table reader | 4 | 8.940 | 8.920 | -0.2% |
| Specialize constants in the first round | 4 | 8.120 | 8.055 | -0.8% |
| Specialize the first round and omit the final lane complements | 4 | 7.955 | 8.080 | +1.6% |

The table above explains the test that guided each choice. It is possible to improve the first group and still increase total time. For example, a 64-column join initially reconstructed all four pieces of each word on every access. Replaying the final comparison on its own took 80.77 seconds, compared with 22.65 seconds with a 16-column read. A proof that the narrow read agrees with the wider join brought the isolated comparison to 26.05 seconds. Sharing one lookup for each set of sixteen positions reduced it to 8.53 seconds.

## Earlier full runs on the i9-13900HX under WSL

| Layout or change | Compile | First replay | Compile + first | Subtotal |
| --- | ---: | ---: | ---: | ---: |
| Adjacent 64-bit cells | 1166.257 | 1398.733 | 2564.990 | 2737.985 |
| Arithmetic rotation and masked extraction | 1215.102 | 1217.887 | 2432.989 | 2605.594 |
| Fixed operands for each rotation | 1095.510 | 1136.189 | 2231.699 | 2403.478 |
| Share the last few coefficient reads | 1023.198 | 1022.206 | 2045.404 | 2221.398 |
| Isolate individual outputs before moving them | 1009.136 | 1024.233 | 2033.369 | 2205.575 |
| Specialize column joins and access the final rows directly | 974.304 | 864.871 | 1839.175 | 2002.092 |
| Share round expressions and evaluate smaller transforms | 849.810 | 978.688 | 1828.498 | 2002.914 |

The [original artifact](https://github.com/evgk/keccak-proving/blob/8f6422d788bb0869af42ad9e31af1fa233f93d7f/reproduction/keccak-1621-v7/measurements/timings.json) passed all six local replays. Our [previous optimization](https://github.com/evgk/keccak-proving/tree/faac7dae6396b9358a0717a6f6c03ce8e2be9cc2/reproduction/keccak-1621-optimized) packed 64 blocks of 8,192 bits. It took 823.958 seconds to compile, 791.460 for the first checker and 840.037 for the second. The [earlier second-checker log](second.json) belongs to **that previous export only**. We changed the representation because the original large rotations were very expensive for Nanoda.

## Why change the representation?

On a local eight-batch comparison, Nanoda took 26.018 seconds on the bit-plane implementation and 1.336 on the implementation with adjacent cells. The other checkers varied in both directions. Times for compilation and the six checks added up to 33.310 and 11.670 seconds respectively, excluding export. These small tests measure the round evaluator. They do not include the whole theorem or act as a six-checker prediction. A separate Nanoda test on an earlier symbolic lemma reached its local memory guard. The first adjacent-cell version in the WSL table completed a full fourth replay in 1,356.313 seconds. For later rows we timed the full export only through the first checker and audit.

## Changes within the new representation

- A rotation keeps the low part of each 64-bit word, multiplies it by `2^64 - 1`, adds the original lane and shifts by at most 63 bits. The proof establishes that no carry leaks into a neighboring word. Each round uses fixed masks and a fixed shift count.
- Extracting a word with a mask before moving it limits the length of the quotient. The column reader directly selects one of two saved words and joins 128 slices in seven steps. The final comparison reads 64 groups directly.
- Compacting the round expression and doing only the transform branches needed for the selected coefficients saved time on the first checker. Four paired, alternating replays of the first complete group, including setup and column joins, averaged 14.5930 seconds before and 13.4102 after. That comparison used the first version of the smaller transforms. A separate proof of the same selection then removed a duplicate mask calculation.
- In an exploratory test with 96 batches we tried evaluating the 24 rounds on two halves separately. It avoided one large shift but the two observations on the first checker averaged 8.996 seconds versus 8.965. Splitting into four was slower still. The test checked both output words against independently computed values.

The [alternate proof](../alternate/README.md) folds selected parities with broad right shifts after the permutation. The primary proof works upward and masks the selected fields before shifting. See the [timing comparison](comparison.md). A checker that implements right shifts as [division by a power of two](https://github.com/ammkrn/nanoda_lib/blob/ab1e9c4e536ff5d9412bc7307008fc66a6023622/src/util.rs#L164-L166) may spend much longer on this step. No current six-checker timing is implied. The [runner](https://github.com/MuncleUscles/pnp.fun/blob/90a21d18db29f5316850f09b639d300b5b8bf1c6/scripts/verify_full_lean.py#L355-L375) replays the same export in a new container for each checker. It carries no reduction cache between them.

See the [repeated checker and cache tests](comparison.md), [full phase data and individual samples](experiments.json), [the previous experiment series](https://github.com/evgk/keccak-proving/blob/faac7dae6396b9358a0717a6f6c03ce8e2be9cc2/reproduction/keccak-1621-optimized/measurements/experiments.md) and [the current local timing record](timings.json).
