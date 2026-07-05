# FiniteRamsey Proof Review

Lean 4 proof-review artifact for a small exact finite Ramsey suite, including
the theorem `R(3,6)=18`.

This repository is a clean proof-only subset. It is intended to let a human
mathematician or Lean reviewer inspect and build the formal proof without access
to private AI-workbench code, proof-session logs, benchmark automation, or
commercial planning material.

## Main Theorems

The public small-suite declarations are:

```lean
FiniteRamsey.SmallExact.number_three_three :
  FiniteRamsey.ramseyNumber 3 3 = 6

FiniteRamsey.SmallExact.number_three_four :
  FiniteRamsey.ramseyNumber 3 4 = 9

FiniteRamsey.SmallExact.number_three_five :
  FiniteRamsey.ramseyNumber 3 5 = 14

FiniteRamsey.SmallExact.number_three_six :
  FiniteRamsey.ramseyNumber 3 6 = 18

FiniteRamsey.SmallExact.number_four_four :
  FiniteRamsey.ramseyNumber 4 4 = 18
```

The grouped declaration is:

```lean
FiniteRamsey.SmallExact.first_five_suite :
  FiniteRamsey.ramseyNumber 3 3 = 6 ∧
    FiniteRamsey.ramseyNumber 3 4 = 9 ∧
      FiniteRamsey.ramseyNumber 3 5 = 14 ∧
        FiniteRamsey.ramseyNumber 3 6 = 18 ∧
          FiniteRamsey.ramseyNumber 4 4 = 18
```

The headline `R(3,6)=18` declarations are:

```lean
FiniteRamsey.ramseyProperty_eighteen_three_six :
  FiniteRamsey.RamseyProperty 18 3 6

FiniteRamsey.ramseyNumber_three_six :
  FiniteRamsey.ramseyNumber 3 6 = 18

FiniteRamsey.Ramsey36.number_three_six :
  FiniteRamsey.ramseyNumber 3 6 = 18
```

The first theorem is the upper bound: every two-coloring of the complete graph
on 18 vertices contains a red triangle or a blue 6-clique. The exact Ramsey
number theorem combines this upper bound with a 17-vertex lower-bound
certificate.

`R(3,6)=18` is a known classical result. The contribution here is a
reproducible Lean formalization and certificate-checked proof artifact.

## Support

To support this work, use:
https://www.paypal.com/paypalme/VbirdAI/150GBP

## Verification

The project is pinned for reproducibility:

- Lean: `leanprover/lean4:v4.31.0`
- mathlib: `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`

Run:

```bash
lake build
lake env lean tests/Smoke.lean
lake env lean test_matrix.txt
lake env lean tests/RamseyDefinitions.lean
lake env lean src/FiniteRamsey/SmallExact.lean

for file in $(find tests/Ramsey36Imports -type f -name '*.lean' | sort); do
  lake env lean "$file"
done

if grep -R --include='*.lean' -InE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe)([^[:alnum:]_]|$)' src tests; then
  exit 1
fi
```

GitHub Actions runs the same proof-review checks.

## Repository Scope

Included:

- Lean source under `src/FiniteRamsey`;
- generated Ramsey lower-bound certificates required by the proof;
- smoke tests and direct `Ramsey36.*` import tests;
- pinned Lean/Lake metadata;
- reviewer-facing documentation.

Excluded:

- Lean REPL bridge and proof-session service code;
- benchmark runner and AI tactic-search harnesses;
- proof logs, failed attempts, and experiment traces;
- commercial positioning, roadmap, and private operational docs.

## Proof Map

The proof is organized as follows:

- `src/FiniteRamsey/Core.lean`: Ramsey predicates, colorings, cliques, and core graph lemmas.
- `src/FiniteRamsey/Bounds.lean`: recursive finite Ramsey upper bounds.
- `src/FiniteRamsey/Certificate.lean`: lower-bound certificate infrastructure.
- `src/FiniteRamsey/GeneratedCertificates.lean`: generated finite graph certificates.
- `src/FiniteRamsey/SmallExamples.lean`: small exact Ramsey examples.
- `src/FiniteRamsey/SmallExact.lean`: public theorem table for the five-result
  small exact Ramsey suite.
- `src/FiniteRamsey/Ramsey36/*.lean`: modular `R(3,6)=18` proof layers.
- `src/FiniteRamsey/Ramsey36/Exact.lean`: final exact-number declarations.

See `REVIEW_GUIDE.md` for a suggested review path.

## Attribution

See `AUTHORS.md` and `CITATION.cff`.

The mathematical result is classical. This repository attributes the formal
proof artifact and distinguishes Lean-checked source from any development
assistance or private experimentation.
