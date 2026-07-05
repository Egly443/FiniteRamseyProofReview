# Reviewer Guide

This repository is designed for independent Lean and mathematical review of the
small exact Ramsey suite, including the `R(3,6)=18` formalization.

## Suggested Review Path

1. Build the repository with `lake build`.
2. Check the public theorem table in `src/FiniteRamsey/SmallExact.lean`.
3. Check the final `R(3,6)` and `R(4,4)` declarations in `src/FiniteRamsey/Ramsey36/Exact.lean`.
4. Inspect the upper-bound handoff in `src/FiniteRamsey/Ramsey36/GlobalNeighborhoods.lean`.
5. Inspect the local obstruction proof in `src/FiniteRamsey/Ramsey36/LocalBitmaskCoverage.lean`.
6. Inspect the certificate infrastructure in `src/FiniteRamsey/Certificate.lean` and generated certificates in `src/FiniteRamsey/GeneratedCertificates.lean`.
7. Run the smoke tests listed in `README.md`.
8. Confirm there are no placeholder proof terms in `src` or `tests`.

## Trusted Boundary

The trusted proof object is the Lean source accepted by the Lean kernel through
Lake. The generated certificate data is included as Lean source and checked by
the certificate lemmas.

The following are intentionally outside the proof-review boundary and are not
included:

- tactic-search logs;
- proof-session service code;
- benchmark automation;
- private commercial documentation;
- AI interaction transcripts.

## Main Statements

```lean
#check FiniteRamsey.SmallExact.first_five_suite
#check FiniteRamsey.ramseyProperty_eighteen_three_six
#check FiniteRamsey.ramseyNumber_three_six
#check FiniteRamsey.Ramsey36.number_three_six
```

## Review Notes

If a reviewer wants a narrower audit target, prioritize the chain from:

```lean
FiniteRamsey.SmallExact.first_five_suite
FiniteRamsey.Ramsey36.number_three_six
FiniteRamsey.ramseyNumber_three_six
FiniteRamsey.ramseyProperty_eighteen_three_six
FiniteRamsey.exists_globalBlueMap_labels_fin_eighteen
FiniteRamsey.ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph
```

The lower-bound side should be reviewed through:

```lean
FiniteRamsey.generatedRamseyThreeSixSeventeenLowerCertificate
FiniteRamsey.not_ramseyProperty_seventeen_three_six
FiniteRamsey.ramseyNumber_three_six_ge_eighteen
```
