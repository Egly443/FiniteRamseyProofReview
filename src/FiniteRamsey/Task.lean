import FiniteRamsey.Core

/-!
# Finite Ramsey benchmark task metadata

Small project-level task records used by smoke tests and benchmark scaffolding.
-/

namespace FiniteRamsey

structure RamseyTask where
  vertices : Nat
  redClique : Nat
  blueClique : Nat
deriving DecidableEq, Repr

def firstBenchmark : RamseyTask where
  vertices := 6
  redClique := 3
  blueClique := 3

@[simp]
theorem firstBenchmark_vertices : firstBenchmark.vertices = 6 := rfl

@[simp]
theorem firstBenchmark_redClique : firstBenchmark.redClique = 3 := rfl

@[simp]
theorem firstBenchmark_blueClique : firstBenchmark.blueClique = 3 := rfl

example : SimpleGraph.completeGraph (Fin 3) = (⊤ : SimpleGraph (Fin 3)) := by
  rw [SimpleGraph.completeGraph_eq_top]

end FiniteRamsey
