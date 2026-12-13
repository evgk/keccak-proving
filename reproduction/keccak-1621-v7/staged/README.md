# A split replay of the 1,621 proof

This directory gives two ways of building the full theorem from separate Lean source modules. They prove the same target as the [standalone submission](../Candidate.lean). The second route uses the actual 1,616 certificate in [PR #934](https://github.com/MuncleUscles/keccak-proving/pull/934).

The number 1,616 alone is insufficient to deduce 1,621. What carries over is a checked table of permutation coefficients. [Start.lean](Start.lean) proves that the 457 entries required per output in each large-proof block are a projection of the 551 entries already checked in the smaller proof. [Reused.lean](Reused.lean) constructs the first four blocks this way. It verifies every projected entry against the table and exposes the same correctness interface as [Checkpoint00.lean](Checkpoint00.lean). It imports the smaller proof, so checking the smaller proof is still part of the cost.

## What gets checked

1. [CheckpointBase.lean](CheckpointBase.lean) supplies the shared definitions, packed evaluation, coefficient extraction and their correctness lemmas.
2. Each numbered source file proves a fact of the form `Good offset 4 data` for four blocks of 1,048,576 states each. The 16 sections cover exactly 67,108,864 states. They can be compiled independently after the base. In the reuse route, replace `Checkpoint00` with the 1,616 proof, `Start` and `Reused`.
3. [CheckpointFinish.lean](CheckpointFinish.lean) and [Recombined.lean](Recombined.lean) each prove a conditional theorem with 16 premises. The premises concern the exact data being combined. Each file then applies the theorem to 16 Lean proofs and obtains `SplitStudy.combined` with no section assumptions.
4. [CheckpointType.lean](CheckpointType.lean) and [Test.lean](Test.lean) independently compare the elaborated type of the final theorem with the target and check its axioms. Both constructions passed these Lean checks at trust level zero.

See [local Lean measurements](measurements/compilation.json) for the two builds and [the 1,616 measurements](measurements/pilot.json) for the smaller submission. Sections are local verification units. They are not individual research submissions. The single [hosted budget](https://github.com/MuncleUscles/pnp.fun/blob/d374e7292a86d8d4471c043cd6450e8e20d4896a/scripts/verify_full_lean.py#L450-L465) still covers the whole job. The standalone submission is independent of these modules.

The [hosted report for #934](https://github.com/MuncleUscles/keccak-proving/blob/3c7e106748049e87f1e8493b5fa34c0be0efc313/reports/pr-934-8d022558adfe-3a3c438e09de.json) confirms that the smaller proof passed all six checkers and was credited. Its export SHA-256 matches the one in [pilot.json](measurements/pilot.json). In a fresh build of the reuse route, [the first section](measurements/reused-section-0.json) passed all six local checkers, including the projection from the smaller proof. I also ran all six on the [standard conditional theorem](measurements/conditional.json). These two measurements refer to different builds. Each build needs its own first section and matching conditional theorem.

## Reproduce

Use the [parent instructions](../README.md#reproduction) for the dependencies. Set `proof_dir` to the absolute path of the directory containing `replay.py`. From its EthLib checkout, run one or both commands. The working directories must be new.

```bash
lake env python3 "$proof_dir/staged/verify_parts.py" --work "$proof_dir/plain"
lake env python3 "$proof_dir/staged/verify_parts.py" --reuse-1616 --work "$proof_dir/reused"
```

The second route builds a file called `Candidate.lean` only in the fresh working directory. The program assembles it from the [exact smaller submission](pilot/artifact.json), checking the hashes of both the bundle and the resulting Lean source. The main proof in the parent directory is untouched. The smaller [record](pilot/submission.json) gives full attribution.

To compile a single section, add `--section 0` through `--section 15`. With `--reuse-1616` the only individually selectable section is 0. For example, the following command independently verifies the first section of the standard route with six local checkers.

```bash
lake env python3 "$proof_dir/staged/verify_parts.py" --work "$proof_dir/part0" \
  --pnp "$proof_dir/pnp" --kernels --section 0
```

Remove `--section 0` and choose a new work directory to replay all sections and the conditional theorem. As in the parent instructions, a clean pinned pnp.fun checkout and the v7 executables are needed for `--kernels`. All local replays run serially. The script checks the 16 argument types against the conditional theorem, compares all shared declarations and compares the resulting conclusion against the internal expression digest of the original proof. This digest differs from the public policy statement hash. The separate source-level Lean check verifies the actual application of the theorem. A single section on its own supplies one premise.

The [parent replay](../replay.py) performs the full standalone semantic audit. Splitting changes module names and can also change private declaration names in the exports. Keep the logs for the standalone and sectioned proofs separate. A local run does not issue any ETHPQ attestation or settle research credit.
