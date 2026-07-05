import FiniteRamsey.SmallExamples

/-!
# Ramsey R(3,6): initial degree bounds

Reusable first-layer degree and neighbor-count reductions used by the
certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

theorem hasBlueClique_five_of_five_redNeighbors_of_no_red_triangle
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V)
    (hlarge : 5 ≤ (redNeighborFinset C v).card)
    (hnoRed : ¬ HasRedClique C 3) :
    HasBlueClique C 5 := by
  rcases ramseyProperty_of_large_redNeighbor C v hlarge (ramseyProperty_two_left 5) with
    hred | hblue
  · exact False.elim (hnoRed hred)
  · exact hblue

theorem hasBlueClique_five_of_at_most_three_redNeighbors_card_thirteen
    {V : Type u} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 13)
    (C : TwoColoring V) (v : V)
    (hsmall : (redNeighborFinset C v).card ≤ 3)
    (hnoRed : ¬ HasRedClique C 3) :
    HasBlueClique C 5 := by
  have hsum :
      (redNeighborFinset C v).card + (blueNeighborFinset C v).card = 12 := by
    have hsumRaw := card_red_add_blue_neighborFinset C v
    rw [hcard] at hsumRaw
    omega
  have hlargeBlue : 9 ≤ (blueNeighborFinset C v).card := by
    omega
  rcases ramseyProperty_of_large_blueNeighbor C v hlargeBlue
      ramseyProperty_nine_three_four with hred | hblue
  · exact False.elim (hnoRed hred)
  · exact hblue

theorem redNeighborFinset_card_eq_four_of_card_thirteen_no_red_triangle_no_blue_five
    {V : Type u} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 13)
    (C : TwoColoring V)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 5)
    (v : V) :
    (redNeighborFinset C v).card = 4 := by
  have hnotLarge : ¬ 5 ≤ (redNeighborFinset C v).card := by
    intro hlarge
    exact hnoBlue (hasBlueClique_five_of_five_redNeighbors_of_no_red_triangle
      C v hlarge hnoRed)
  have hnotSmall : ¬ (redNeighborFinset C v).card ≤ 3 := by
    intro hsmall
    exact hnoBlue
      (hasBlueClique_five_of_at_most_three_redNeighbors_card_thirteen
        hcard C v hsmall hnoRed)
  omega

theorem red_edgeFinset_card_eq_twenty_six_of_card_thirteen_no_red_triangle_no_blue_five
    {V : Type u} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 13)
    (C : TwoColoring V)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 5) :
    (colorGraph C TwoColor.red).edgeFinset.card = 26 := by
  have hdeg : ∀ v : V, (colorGraph C TwoColor.red).degree v = 4 := by
    intro v
    exact (redNeighborFinset_card_eq_degree C v).symm.trans
      (redNeighborFinset_card_eq_four_of_card_thirteen_no_red_triangle_no_blue_five
        hcard C hnoRed hnoBlue v)
  have hsumdeg : ∑ v : V, (colorGraph C TwoColor.red).degree v = 52 := by
    rw [show 52 = Fintype.card V * 4 by omega]
    simp [hdeg]
  have hhand := (colorGraph C TwoColor.red).sum_degrees_eq_twice_card_edges
  rw [hsumdeg] at hhand
  omega

theorem hasBlueClique_six_of_six_redNeighbors_of_no_red_triangle
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V)
    (hlarge : 6 ≤ (redNeighborFinset C v).card)
    (hnoRed : ¬ HasRedClique C 3) :
    HasBlueClique C 6 := by
  rcases ramseyProperty_of_large_redNeighbor C v hlarge (ramseyProperty_two_left 6) with
    hred | hblue
  · exact False.elim (hnoRed hred)
  · exact hblue

theorem hasBlueClique_six_of_at_most_three_redNeighbors_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hsmall : (redNeighborFinset C v).card ≤ 3)
    (hnoRed : ¬ HasRedClique C 3) :
    HasBlueClique C 6 := by
  have hsum :
      (redNeighborFinset C v).card + (blueNeighborFinset C v).card = 17 := by
    simpa using card_red_add_blue_neighborFinset C v
  have hlargeBlue : 14 ≤ (blueNeighborFinset C v).card := by
    omega
  rcases ramseyProperty_of_large_blueNeighbor C v hlargeBlue
      ramseyProperty_fourteen_three_five with hred | hblue
  · exact False.elim (hnoRed hred)
  · exact hblue

theorem redNeighborFinset_card_eq_four_or_five_of_no_red_triangle_no_blue_six
    (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (v : Fin 18) :
    (redNeighborFinset C v).card = 4 ∨ (redNeighborFinset C v).card = 5 := by
  have hnotLarge : ¬ 6 ≤ (redNeighborFinset C v).card := by
    intro hlarge
    exact hnoBlue (hasBlueClique_six_of_six_redNeighbors_of_no_red_triangle
      C v hlarge hnoRed)
  have hnotSmall : ¬ (redNeighborFinset C v).card ≤ 3 := by
    intro hsmall
    exact hnoBlue
      (hasBlueClique_six_of_at_most_three_redNeighbors_fin_eighteen
        C v hsmall hnoRed)
  omega

end FiniteRamsey
