import FiniteRamsey.Ramsey36.BlueMap
import FiniteRamsey.GeneratedCertificates

/-!
# Ramsey R(3,6): exact theorem

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

theorem hasBlueClique_six_of_localAdmissibleGlobalBlueMap
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i)
    (hlocal :
      ramseyThreeSixLocalAdmissible
        (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap)) :
    HasBlueClique C 6 :=
  hasBlueClique_six_of_localMixedBlueObstruction
    C v redMap blueMap
    (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap)
    hnoRed hRedRange hBlueRange hlabel
    (by intro i j; rfl)
    (ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap) hlocal)

theorem pullback_blueNeighbor_redNeighborFinset_card_eq_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    {f : Fin 13 ↪ Fin 18}
    (hrange : Set.range f ⊆ (blueNeighborFinset C v : Set (Fin 18)))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (u : Fin 13) :
    (redNeighborFinset (C.pullback f) u).card = 4 := by
  exact redNeighborFinset_card_eq_four_of_card_thirteen_no_red_triangle_no_blue_five
    (by simp) (C.pullback f)
    (not_hasRedClique_pullback_of_not_hasRedClique C f hnoRed)
    (not_hasBlueClique_succ_pullback_of_range_subset_blueNeighbor_of_not_hasBlueClique
      C f v hrange hnoBlue)
    u

theorem pullback_blueNeighbor_red_edgeFinset_card_eq_twenty_six_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    {f : Fin 13 ↪ Fin 18}
    (hrange : Set.range f ⊆ (blueNeighborFinset C v : Set (Fin 18)))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (colorGraph (C.pullback f) TwoColor.red).edgeFinset.card = 26 := by
  exact red_edgeFinset_card_eq_twenty_six_of_card_thirteen_no_red_triangle_no_blue_five
    (by simp) (C.pullback f)
    (not_hasRedClique_pullback_of_not_hasRedClique C f hnoRed)
    (not_hasBlueClique_succ_pullback_of_range_subset_blueNeighbor_of_not_hasBlueClique
      C f v hrange hnoBlue)

theorem exists_embedding_fin_thirteen_blueNeighbor_of_four_redNeighbors_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4) :
    ∃ f : Fin 13 ↪ Fin 18,
      Set.range f ⊆ (blueNeighborFinset C v : Set (Fin 18)) := by
  have hsum :
      (redNeighborFinset C v).card + (blueNeighborFinset C v).card = 17 := by
    simpa using card_red_add_blue_neighborFinset C v
  have hblue : (blueNeighborFinset C v).card = 13 := by
    omega
  have hle : Fintype.card (Fin 13) ≤ (blueNeighborFinset C v).card := by
    simp [hblue]
  rcases Function.Embedding.exists_of_card_le_finset
      (α := Fin 13) (s := blueNeighborFinset C v) hle with
    ⟨f, hf⟩
  exact ⟨f, hf⟩

theorem exists_fin_thirteen_blueNeighbor_pullback_red_degrees_four
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ f : Fin 13 ↪ Fin 18,
      Set.range f ⊆ (blueNeighborFinset C v : Set (Fin 18)) ∧
        ∀ u : Fin 13,
          (redNeighborFinset (C.pullback f) u).card = 4 := by
  rcases exists_embedding_fin_thirteen_blueNeighbor_of_four_redNeighbors_fin_eighteen
      C v hred4 with ⟨f, hf⟩
  refine ⟨f, hf, ?_⟩
  intro u
  exact pullback_blueNeighbor_redNeighborFinset_card_eq_four_fin_eighteen
    C v hf hnoRed hnoBlue u

theorem exists_fin_thirteen_blueNeighbor_pullback_critical
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ f : Fin 13 ↪ Fin 18,
      Set.range f ⊆ (blueNeighborFinset C v : Set (Fin 18)) ∧
        (∀ u : Fin 13,
          (redNeighborFinset (C.pullback f) u).card = 4) ∧
        (colorGraph (C.pullback f) TwoColor.red).edgeFinset.card = 26 := by
  rcases exists_embedding_fin_thirteen_blueNeighbor_of_four_redNeighbors_fin_eighteen
      C v hred4 with ⟨f, hf⟩
  refine ⟨f, hf, ?_, ?_⟩
  · intro u
    exact pullback_blueNeighbor_redNeighborFinset_card_eq_four_fin_eighteen
      C v hf hnoRed hnoBlue u
  · exact pullback_blueNeighbor_red_edgeFinset_card_eq_twenty_six_fin_eighteen
      C v hf hnoRed hnoBlue

theorem ramseyNumber_three_six_le_nineteen : ramseyNumber 3 6 ≤ 19 := by
  have h := ramseyNumber_three_succ_le_of_even 4
    (by decide : Even (4 + 2))
    (by
      rw [show 4 + 1 = 5 by omega]
      rw [ramseyNumber_three_five]
      decide)
  simpa [ramseyNumber_three_five] using h

theorem ramseyProperty_nineteen_three_six : RamseyProperty 19 3 6 :=
  ramseyProperty_iff_ramseyNumber_le.mpr ramseyNumber_three_six_le_nineteen

theorem ramseyNumber_three_six_le_eighteen : ramseyNumber 3 6 ≤ 18 := by
  exact ramseyNumber_le_of_ramseyProperty ramseyProperty_eighteen_three_six

def ramseyThreeSixSeventeenEdgeListLowerCertificate : RamseyEdgeListCertificate 17 3 6 :=
  generatedRamseyThreeSixSeventeenLowerCertificate

theorem not_ramseyProperty_seventeen_three_six : ¬ RamseyProperty 17 3 6 :=
  ramseyThreeSixSeventeenEdgeListLowerCertificate.not_ramseyProperty

theorem not_ramseyProperty_lt_eighteen_three_six {n : Nat} (hn : n < 18) :
    ¬ RamseyProperty n 3 6 :=
  not_ramseyProperty_of_le_vertices (by omega : n ≤ 17) not_ramseyProperty_seventeen_three_six

theorem ramseyNumber_three_six_ge_eighteen : 18 ≤ ramseyNumber 3 6 := by
  simpa using ramseyThreeSixSeventeenEdgeListLowerCertificate.succ_le_ramseyNumber

theorem ramseyNumber_three_six : ramseyNumber 3 6 = 18 :=
  le_antisymm ramseyNumber_three_six_le_eighteen
    ramseyNumber_three_six_ge_eighteen

theorem ramseyNumber_three_six_bounds :
    18 ≤ ramseyNumber 3 6 ∧ ramseyNumber 3 6 ≤ 19 :=
  ramseyThreeSixSeventeenEdgeListLowerCertificate.ramseyNumber_bounds
    ramseyProperty_nineteen_three_six

theorem ramseyProperty_eighteen_four_four : RamseyProperty 18 4 4 := by
  have hblue : RamseyProperty 9 4 3 :=
    (ramseyProperty_comm 9 3 4).mp ramseyProperty_nine_three_four
  have h := ramseyProperty_recursive 9 9 3 3 (by decide)
    ramseyProperty_nine_three_four hblue
  simpa using h

theorem ramseyNumber_four_four_le_eighteen : ramseyNumber 4 4 ≤ 18 := by
  exact ramseyNumber_le_of_ramseyProperty ramseyProperty_eighteen_four_four

def paleySeventeenAdj (x y : Fin 17) : Prop :=
  (x.val + 1) % 17 = y.val ∨ (y.val + 1) % 17 = x.val ∨
    (x.val + 2) % 17 = y.val ∨ (y.val + 2) % 17 = x.val ∨
    (x.val + 4) % 17 = y.val ∨ (y.val + 4) % 17 = x.val ∨
    (x.val + 8) % 17 = y.val ∨ (y.val + 8) % 17 = x.val

instance paleySeventeenAdj_decidable (x y : Fin 17) :
    Decidable (paleySeventeenAdj x y) := by
  unfold paleySeventeenAdj
  infer_instance

theorem paleySeventeenAdj_symm (x y : Fin 17) :
    paleySeventeenAdj y x ↔ paleySeventeenAdj x y := by
  unfold paleySeventeenAdj
  tauto

theorem paleySeventeenAdj_irrefl_all :
    ∀ x : Fin 17, ¬ paleySeventeenAdj x x := by
  native_decide

theorem paleySeventeenAdj_irrefl (x : Fin 17) :
    ¬ paleySeventeenAdj x x :=
  paleySeventeenAdj_irrefl_all x

def paleySeventeenGraph : SimpleGraph (Fin 17) where
  Adj := paleySeventeenAdj
  symm := ⟨by
    intro x y h
    exact (paleySeventeenAdj_symm x y).2 h⟩
  loopless := ⟨by
    intro x
    exact paleySeventeenAdj_irrefl x⟩

instance paleySeventeenGraph_decidableRel : DecidableRel paleySeventeenGraph.Adj := by
  intro x y
  change Decidable (paleySeventeenAdj x y)
  infer_instance

theorem generatedPaleySeventeenGraph_eq_paleySeventeenGraph :
    generatedPaleySeventeenGraph = paleySeventeenGraph := by
  ext x y
  native_decide +revert

def paleySeventeenColoring : TwoColoring (Fin 17) :=
  graphTwoColoring paleySeventeenGraph

theorem paleySeventeenGraph_cliqueFinset_four_empty :
    paleySeventeenGraph.cliqueFinset 4 = ∅ := by
  native_decide

theorem paleySeventeenGraph_compl_cliqueFinset_four_empty :
    paleySeventeenGraphᶜ.cliqueFinset 4 = ∅ := by
  native_decide

theorem paleySeventeenGraph_cliqueFree_four :
    paleySeventeenGraph.CliqueFree 4 :=
  SimpleGraph.cliqueFinset_eq_empty_iff.mp paleySeventeenGraph_cliqueFinset_four_empty

theorem paleySeventeenGraph_compl_cliqueFree_four :
    paleySeventeenGraphᶜ.CliqueFree 4 :=
  SimpleGraph.cliqueFinset_eq_empty_iff.mp paleySeventeenGraph_compl_cliqueFinset_four_empty

def paleySeventeenLowerCertificate : RamseyLowerCertificate 17 4 4 where
  graph := paleySeventeenGraph
  decidableAdj := paleySeventeenGraph_decidableRel
  redCliqueFree := paleySeventeenGraph_cliqueFree_four
  blueCliqueFree := paleySeventeenGraph_compl_cliqueFree_four

def paleySeventeenEdgeListLowerCertificate : RamseyEdgeListCertificate 17 4 4 :=
  generatedPaleySeventeenLowerCertificate

theorem red_paleySeventeen_cliqueFinset_four_empty :
    (colorGraph paleySeventeenColoring TwoColor.red).cliqueFinset 4 = ∅ := by
  simpa [paleySeventeenColoring, colorGraph_graphTwoColoring_red paleySeventeenGraph]
    using paleySeventeenGraph_cliqueFinset_four_empty

theorem blue_paleySeventeen_cliqueFinset_four_empty :
    (colorGraph paleySeventeenColoring TwoColor.blue).cliqueFinset 4 = ∅ := by
  simpa [paleySeventeenColoring, colorGraph_graphTwoColoring_blue paleySeventeenGraph]
    using paleySeventeenGraph_compl_cliqueFinset_four_empty

theorem no_red_four_paleySeventeenColoring :
    ¬ HasRedClique paleySeventeenColoring 4 := by
  intro h
  rcases h with ⟨s, hs⟩
  exact
    (SimpleGraph.cliqueFinset_eq_empty_iff.mp
      red_paleySeventeen_cliqueFinset_four_empty) s hs

theorem no_blue_four_paleySeventeenColoring :
    ¬ HasBlueClique paleySeventeenColoring 4 := by
  intro h
  rcases h with ⟨s, hs⟩
  exact
    (SimpleGraph.cliqueFinset_eq_empty_iff.mp
      blue_paleySeventeen_cliqueFinset_four_empty) s hs

theorem not_ramseyProperty_seventeen_four_four : ¬ RamseyProperty 17 4 4 :=
  paleySeventeenEdgeListLowerCertificate.not_ramseyProperty

theorem not_ramseyProperty_lt_eighteen_four_four {n : Nat} (hn : n < 18) :
    ¬ RamseyProperty n 4 4 :=
  not_ramseyProperty_of_le_vertices (by omega : n ≤ 17) not_ramseyProperty_seventeen_four_four

theorem ramseyNumber_four_four_ge_eighteen : 18 ≤ ramseyNumber 4 4 := by
  simpa using paleySeventeenEdgeListLowerCertificate.succ_le_ramseyNumber

theorem ramseyNumber_four_four : ramseyNumber 4 4 = 18 := by
  exact
    paleySeventeenEdgeListLowerCertificate.ramseyNumber_eq_succ
      ramseyProperty_eighteen_four_four

namespace Ramsey36

theorem property_eighteen_three_six : RamseyProperty 18 3 6 :=
  ramseyProperty_eighteen_three_six

theorem number_three_six_le_eighteen : ramseyNumber 3 6 ≤ 18 :=
  ramseyNumber_three_six_le_eighteen

theorem number_three_six_ge_eighteen : 18 ≤ ramseyNumber 3 6 :=
  ramseyNumber_three_six_ge_eighteen

theorem number_three_six : ramseyNumber 3 6 = 18 :=
  ramseyNumber_three_six

end Ramsey36

end FiniteRamsey
