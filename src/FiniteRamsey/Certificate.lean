import FiniteRamsey.Core

/-!
# Finite Ramsey lower-bound certificates

Reusable graph certificates for lower bounds on finite Ramsey properties.
-/

namespace FiniteRamsey

open SimpleGraph

def edgeListAdj (n : Nat) (edges : List (Nat × Nat)) (x y : Fin n) : Prop :=
  x ≠ y ∧ ((x.val, y.val) ∈ edges ∨ (y.val, x.val) ∈ edges)

def edgeListGraph (n : Nat) (edges : List (Nat × Nat)) : SimpleGraph (Fin n) where
  Adj := edgeListAdj n edges
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, Or.symm h.2⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

instance edgeListGraph_decidableRel (n : Nat) (edges : List (Nat × Nat)) :
    DecidableRel (edgeListGraph n edges).Adj := by
  intro x y
  unfold edgeListGraph edgeListAdj
  infer_instance

@[simp]
theorem edgeListGraph_adj_iff {n : Nat} {edges : List (Nat × Nat)} {x y : Fin n} :
    (edgeListGraph n edges).Adj x y ↔
      x ≠ y ∧ ((x.val, y.val) ∈ edges ∨ (y.val, x.val) ∈ edges) :=
  Iff.rfl

theorem not_ramseyProperty_of_cliqueFree_graph {n redSize blueSize : Nat}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hred : G.CliqueFree redSize) (hblue : Gᶜ.CliqueFree blueSize) :
    ¬ RamseyProperty n redSize blueSize := by
  intro h
  rcases h (graphTwoColoring G) with hRedClique | hBlueClique
  · rcases hRedClique with ⟨t, ht⟩
    have htG : G.IsNClique redSize t := by
      unfold MonochromaticClique at ht
      rwa [colorGraph_graphTwoColoring_red G] at ht
    exact hred t htG
  · rcases hBlueClique with ⟨t, ht⟩
    have htG : Gᶜ.IsNClique blueSize t := by
      unfold MonochromaticClique at ht
      rwa [colorGraph_graphTwoColoring_blue G] at ht
    exact hblue t htG

structure RamseyLowerCertificate (n redSize blueSize : Nat) where
  graph : SimpleGraph (Fin n)
  decidableAdj : DecidableRel graph.Adj
  redCliqueFree : graph.CliqueFree redSize
  blueCliqueFree : graphᶜ.CliqueFree blueSize

structure RamseyEdgeListCertificate (n redSize blueSize : Nat) where
  edges : List (Nat × Nat)
  redCliqueFree : (edgeListGraph n edges).CliqueFree redSize
  blueCliqueFree : (edgeListGraph n edges)ᶜ.CliqueFree blueSize

def RamseyEdgeListCertificate.toLowerCertificate {n redSize blueSize : Nat}
    (cert : RamseyEdgeListCertificate n redSize blueSize) :
    RamseyLowerCertificate n redSize blueSize where
  graph := edgeListGraph n cert.edges
  decidableAdj := edgeListGraph_decidableRel n cert.edges
  redCliqueFree := cert.redCliqueFree
  blueCliqueFree := cert.blueCliqueFree

theorem RamseyLowerCertificate.not_ramseyProperty {n redSize blueSize : Nat}
    (cert : RamseyLowerCertificate n redSize blueSize) :
    ¬ RamseyProperty n redSize blueSize := by
  letI := cert.decidableAdj
  exact not_ramseyProperty_of_cliqueFree_graph cert.graph
    cert.redCliqueFree cert.blueCliqueFree

theorem not_ramseyProperty_of_lowerCertificate {n redSize blueSize : Nat}
    (cert : RamseyLowerCertificate n redSize blueSize) :
    ¬ RamseyProperty n redSize blueSize :=
  cert.not_ramseyProperty

theorem RamseyEdgeListCertificate.not_ramseyProperty {n redSize blueSize : Nat}
    (cert : RamseyEdgeListCertificate n redSize blueSize) :
    ¬ RamseyProperty n redSize blueSize :=
  cert.toLowerCertificate.not_ramseyProperty

theorem not_ramseyProperty_of_edgeListCertificate {n redSize blueSize : Nat}
    (cert : RamseyEdgeListCertificate n redSize blueSize) :
    ¬ RamseyProperty n redSize blueSize :=
  cert.not_ramseyProperty

end FiniteRamsey
