import Lake
open Lake DSL

package FiniteRamsey where
  -- Dependency commits are pinned to the Lean v4.31.0-compatible manifest.

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fabf563a7c95a166b8d7b6efca11c8b4dc9d911f"

@[default_target]
lean_lib FiniteRamsey where
  srcDir := "src"
