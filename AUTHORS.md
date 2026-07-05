# Authors and Attribution

## Proof Artifact

- Egly443: project owner, formalization direction, Lean proof development, and
  proof-review repository preparation.

## Tool Assistance

- OpenAI Codex was used interactively as proof-engineering assistance during
  development. The trusted artifact is the Lean source compiled by `lake build`;
  AI interaction logs and failed proof-search traces are not included here and
  are not proof obligations.

## Mathematical Provenance

The exact Ramsey number `R(3,6)=18` is a classical known result in finite Ramsey
theory. This repository should be cited as a Lean formalization/proof artifact,
not as a claim of discovering the mathematical theorem.

When a proof step follows a specific external paper, book, or dataset, add that
source either in the relevant module docstring or in this file before public
release.
