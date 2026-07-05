import FiniteRamsey.Bounds
import FiniteRamsey.GeneratedCertificates

/-!
# Small exact finite Ramsey examples

Concrete graph certificates and exact small Ramsey numbers used by the larger
finite Ramsey development.
-/

namespace FiniteRamsey

open SimpleGraph

def cycleFiveAdj (x y : Fin 5) : Prop :=
  (x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val

instance cycleFiveAdj_decidable (x y : Fin 5) : Decidable (cycleFiveAdj x y) := by
  unfold cycleFiveAdj
  infer_instance

theorem cycleFiveAdj_symm (x y : Fin 5) : cycleFiveAdj y x ↔ cycleFiveAdj x y := by
  unfold cycleFiveAdj
  tauto

theorem cycleFiveAdj_irrefl_all : ∀ x : Fin 5, ¬ cycleFiveAdj x x := by
  native_decide

theorem cycleFiveAdj_irrefl (x : Fin 5) : ¬ cycleFiveAdj x x :=
  cycleFiveAdj_irrefl_all x

def cycleFiveGraph : SimpleGraph (Fin 5) where
  Adj := cycleFiveAdj
  symm := ⟨by
    intro x y h
    exact (cycleFiveAdj_symm x y).2 h⟩
  loopless := ⟨by
    intro x
    exact cycleFiveAdj_irrefl x⟩

instance cycleFiveGraph_decidableRel : DecidableRel cycleFiveGraph.Adj := by
  intro x y
  change Decidable (cycleFiveAdj x y)
  infer_instance

def cycleFiveEdges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

def cycleFiveEdgeListGraph : SimpleGraph (Fin 5) :=
  edgeListGraph 5 cycleFiveEdges

instance cycleFiveEdgeListGraph_decidableRel :
    DecidableRel cycleFiveEdgeListGraph.Adj := by
  unfold cycleFiveEdgeListGraph
  infer_instance

theorem cycleFiveEdgeListGraph_eq_cycleFiveGraph :
    cycleFiveEdgeListGraph = cycleFiveGraph := by
  ext x y
  native_decide +revert

theorem generatedCycleFiveGraph_eq_cycleFiveGraph :
    generatedCycleFiveGraph = cycleFiveGraph := by
  ext x y
  native_decide +revert

theorem cycleFiveEdgeListGraph_cliqueFinset_empty :
    cycleFiveEdgeListGraph.cliqueFinset 3 = ∅ := by
  native_decide

theorem cycleFiveEdgeListGraph_compl_cliqueFinset_empty :
    cycleFiveEdgeListGraphᶜ.cliqueFinset 3 = ∅ := by
  native_decide

theorem cycleFiveEdgeListGraph_cliqueFree_three :
    cycleFiveEdgeListGraph.CliqueFree 3 :=
  SimpleGraph.cliqueFinset_eq_empty_iff.mp cycleFiveEdgeListGraph_cliqueFinset_empty

theorem cycleFiveEdgeListGraph_compl_cliqueFree_three :
    cycleFiveEdgeListGraphᶜ.CliqueFree 3 :=
  SimpleGraph.cliqueFinset_eq_empty_iff.mp cycleFiveEdgeListGraph_compl_cliqueFinset_empty

def cycleFiveEdgeListLowerCertificate : RamseyEdgeListCertificate 5 3 3 :=
  generatedCycleFiveLowerCertificate

def cycleFiveColoring : TwoColoring (Fin 5) :=
  graphTwoColoring cycleFiveGraph

theorem cycleFiveGraph_cliqueFinset_empty : cycleFiveGraph.cliqueFinset 3 = ∅ := by
  native_decide

theorem cycleFiveGraph_compl_cliqueFinset_empty : cycleFiveGraphᶜ.cliqueFinset 3 = ∅ := by
  native_decide

theorem cycleFiveGraph_cliqueFree_three : cycleFiveGraph.CliqueFree 3 :=
  SimpleGraph.cliqueFinset_eq_empty_iff.mp cycleFiveGraph_cliqueFinset_empty

theorem cycleFiveGraph_compl_cliqueFree_three : cycleFiveGraphᶜ.CliqueFree 3 :=
  SimpleGraph.cliqueFinset_eq_empty_iff.mp cycleFiveGraph_compl_cliqueFinset_empty

theorem red_cycleFive_cliqueFinset_empty :
    (colorGraph cycleFiveColoring TwoColor.red).cliqueFinset 3 = ∅ := by
  simpa [cycleFiveColoring, colorGraph_graphTwoColoring_red cycleFiveGraph] using
    cycleFiveGraph_cliqueFinset_empty

theorem blue_cycleFive_cliqueFinset_empty :
    (colorGraph cycleFiveColoring TwoColor.blue).cliqueFinset 3 = ∅ := by
  simpa [cycleFiveColoring, colorGraph_graphTwoColoring_blue cycleFiveGraph] using
    cycleFiveGraph_compl_cliqueFinset_empty

theorem red_cycleFive_cliqueFree_three :
    (colorGraph cycleFiveColoring TwoColor.red).CliqueFree 3 :=
  SimpleGraph.cliqueFinset_eq_empty_iff.mp red_cycleFive_cliqueFinset_empty

theorem blue_cycleFive_cliqueFree_three :
    (colorGraph cycleFiveColoring TwoColor.blue).CliqueFree 3 :=
  SimpleGraph.cliqueFinset_eq_empty_iff.mp blue_cycleFive_cliqueFinset_empty

def cycleFiveLowerCertificate : RamseyLowerCertificate 5 3 3 where
  graph := cycleFiveGraph
  decidableAdj := cycleFiveGraph_decidableRel
  redCliqueFree := cycleFiveGraph_cliqueFree_three
  blueCliqueFree := cycleFiveGraph_compl_cliqueFree_three

theorem no_red_triangle_cycleFiveColoring : ¬ HasRedClique cycleFiveColoring 3 := by
  intro h
  rcases h with ⟨s, hs⟩
  exact red_cycleFive_cliqueFree_three s hs

theorem no_blue_triangle_cycleFiveColoring : ¬ HasBlueClique cycleFiveColoring 3 := by
  intro h
  rcases h with ⟨s, hs⟩
  exact blue_cycleFive_cliqueFree_three s hs

theorem not_ramseyProperty_five_three_three : ¬ RamseyProperty 5 3 3 := by
  exact cycleFiveEdgeListLowerCertificate.not_ramseyProperty

theorem ramseyProperty_six_three_three : RamseyProperty 6 3 3 := by
  have hbound : ramseyBinomialBound 3 3 = 6 := by
    native_decide
  simpa [hbound] using ramsey_upper_bound 3 3

theorem ramseyProperty_nine_three_four : RamseyProperty 9 3 4 := by
  intro C
  classical
  by_cases hredLarge : ∃ v : Fin 9, 4 ≤ (redNeighborFinset C v).card
  · rcases hredLarge with ⟨v, hv⟩
    exact ramseyProperty_of_large_redNeighbor C v hv (ramseyProperty_two_left 4)
  · have hredLe : ∀ v : Fin 9, (redNeighborFinset C v).card ≤ 3 := by
      intro v
      have hv : ¬ 4 ≤ (redNeighborFinset C v).card := by
        intro hv
        exact hredLarge ⟨v, hv⟩
      omega
    by_cases hblueLarge : ∃ v : Fin 9, 6 ≤ (blueNeighborFinset C v).card
    · rcases hblueLarge with ⟨v, hv⟩
      exact ramseyProperty_of_large_blueNeighbor C v hv ramseyProperty_six_three_three
    · have hblueLe : ∀ v : Fin 9, (blueNeighborFinset C v).card ≤ 5 := by
        intro v
        have hv : ¬ 6 ≤ (blueNeighborFinset C v).card := by
          intro hv
          exact hblueLarge ⟨v, hv⟩
        omega
      have hredEq : ∀ v : Fin 9, (redNeighborFinset C v).card = 3 := by
        intro v
        have hsum :
            (redNeighborFinset C v).card + (blueNeighborFinset C v).card = 8 := by
          simpa using card_red_add_blue_neighborFinset C v
        have hrle := hredLe v
        have hble := hblueLe v
        omega
      have hdeg : ∀ v : Fin 9, (colorGraph C TwoColor.red).degree v = 3 := by
        intro v
        exact (redNeighborFinset_card_eq_degree C v).symm.trans (hredEq v)
      have hsumdeg : ∑ v : Fin 9, (colorGraph C TwoColor.red).degree v = 27 := by
        simp [hdeg]
      have hhand := (colorGraph C TwoColor.red).sum_degrees_eq_twice_card_edges
      rw [hsumdeg] at hhand
      omega

theorem ramseyNumber_three_four_le_nine : ramseyNumber 3 4 ≤ 9 := by
  classical
  exact Nat.find_min' (exists_ramseyProperty 3 4) ramseyProperty_nine_three_four

theorem ramseyNumber_four_three_le_nine : ramseyNumber 4 3 ≤ 9 := by
  rw [ramseyNumber_comm 4 3]
  exact ramseyNumber_three_four_le_nine

theorem not_ramseyProperty_lt_six_three_three {n : Nat} (hn : n < 6) :
    ¬ RamseyProperty n 3 3 :=
  not_ramseyProperty_of_le_vertices (by omega : n ≤ 5) not_ramseyProperty_five_three_three

theorem ramseyNumber_three_three_le_six : ramseyNumber 3 3 ≤ 6 := by
  exact ramseyNumber_le_of_ramseyProperty ramseyProperty_six_three_three

theorem ramseyNumber_three_three_ge_six : 6 ≤ ramseyNumber 3 3 := by
  simpa using cycleFiveEdgeListLowerCertificate.succ_le_ramseyNumber

theorem ramseyNumber_three_three : ramseyNumber 3 3 = 6 := by
  exact cycleFiveEdgeListLowerCertificate.ramseyNumber_eq_succ ramseyProperty_six_three_three

def mobiusLadderEightAdj (x y : Fin 8) : Prop :=
  (x.val + 1) % 8 = y.val ∨ (y.val + 1) % 8 = x.val ∨
    (x.val + 4) % 8 = y.val ∨ (y.val + 4) % 8 = x.val

instance mobiusLadderEightAdj_decidable (x y : Fin 8) :
    Decidable (mobiusLadderEightAdj x y) := by
  unfold mobiusLadderEightAdj
  infer_instance

theorem mobiusLadderEightAdj_symm (x y : Fin 8) :
    mobiusLadderEightAdj y x ↔ mobiusLadderEightAdj x y := by
  unfold mobiusLadderEightAdj
  tauto

theorem mobiusLadderEightAdj_irrefl_all :
    ∀ x : Fin 8, ¬ mobiusLadderEightAdj x x := by
  native_decide

theorem mobiusLadderEightAdj_irrefl (x : Fin 8) :
    ¬ mobiusLadderEightAdj x x :=
  mobiusLadderEightAdj_irrefl_all x

def mobiusLadderEightGraph : SimpleGraph (Fin 8) where
  Adj := mobiusLadderEightAdj
  symm := ⟨by
    intro x y h
    exact (mobiusLadderEightAdj_symm x y).2 h⟩
  loopless := ⟨by
    intro x
    exact mobiusLadderEightAdj_irrefl x⟩

instance mobiusLadderEightGraph_decidableRel : DecidableRel mobiusLadderEightGraph.Adj := by
  intro x y
  change Decidable (mobiusLadderEightAdj x y)
  infer_instance

theorem generatedMobiusLadderEightGraph_eq_mobiusLadderEightGraph :
    generatedMobiusLadderEightGraph = mobiusLadderEightGraph := by
  ext x y
  native_decide +revert

def mobiusLadderEightColoring : TwoColoring (Fin 8) :=
  graphTwoColoring mobiusLadderEightGraph

theorem mobiusLadderEightGraph_cliqueFinset_three_empty :
    mobiusLadderEightGraph.cliqueFinset 3 = ∅ := by
  native_decide

theorem mobiusLadderEightGraph_compl_cliqueFinset_four_empty :
    mobiusLadderEightGraphᶜ.cliqueFinset 4 = ∅ := by
  native_decide

theorem mobiusLadderEightGraph_cliqueFree_three :
    mobiusLadderEightGraph.CliqueFree 3 :=
  SimpleGraph.cliqueFinset_eq_empty_iff.mp mobiusLadderEightGraph_cliqueFinset_three_empty

theorem mobiusLadderEightGraph_compl_cliqueFree_four :
    mobiusLadderEightGraphᶜ.CliqueFree 4 :=
  SimpleGraph.cliqueFinset_eq_empty_iff.mp mobiusLadderEightGraph_compl_cliqueFinset_four_empty

def mobiusLadderEightLowerCertificate : RamseyLowerCertificate 8 3 4 where
  graph := mobiusLadderEightGraph
  decidableAdj := mobiusLadderEightGraph_decidableRel
  redCliqueFree := mobiusLadderEightGraph_cliqueFree_three
  blueCliqueFree := mobiusLadderEightGraph_compl_cliqueFree_four

def mobiusLadderEightEdgeListLowerCertificate : RamseyEdgeListCertificate 8 3 4 :=
  generatedMobiusLadderEightLowerCertificate

theorem red_mobiusLadderEight_cliqueFinset_three_empty :
    (colorGraph mobiusLadderEightColoring TwoColor.red).cliqueFinset 3 = ∅ := by
  simpa [mobiusLadderEightColoring, colorGraph_graphTwoColoring_red mobiusLadderEightGraph]
    using mobiusLadderEightGraph_cliqueFinset_three_empty

theorem blue_mobiusLadderEight_cliqueFinset_four_empty :
    (colorGraph mobiusLadderEightColoring TwoColor.blue).cliqueFinset 4 = ∅ := by
  simpa [mobiusLadderEightColoring, colorGraph_graphTwoColoring_blue mobiusLadderEightGraph]
    using mobiusLadderEightGraph_compl_cliqueFinset_four_empty

theorem no_red_triangle_mobiusLadderEightColoring :
    ¬ HasRedClique mobiusLadderEightColoring 3 := by
  intro h
  rcases h with ⟨s, hs⟩
  exact
    (SimpleGraph.cliqueFinset_eq_empty_iff.mp
      red_mobiusLadderEight_cliqueFinset_three_empty) s hs

theorem no_blue_four_mobiusLadderEightColoring :
    ¬ HasBlueClique mobiusLadderEightColoring 4 := by
  intro h
  rcases h with ⟨s, hs⟩
  exact
    (SimpleGraph.cliqueFinset_eq_empty_iff.mp
      blue_mobiusLadderEight_cliqueFinset_four_empty) s hs

theorem not_ramseyProperty_eight_three_four : ¬ RamseyProperty 8 3 4 :=
  mobiusLadderEightEdgeListLowerCertificate.not_ramseyProperty

theorem not_ramseyProperty_lt_nine_three_four {n : Nat} (hn : n < 9) :
    ¬ RamseyProperty n 3 4 :=
  not_ramseyProperty_of_le_vertices (by omega : n ≤ 8) not_ramseyProperty_eight_three_four

theorem ramseyNumber_three_four_ge_nine : 9 ≤ ramseyNumber 3 4 := by
  simpa using mobiusLadderEightEdgeListLowerCertificate.succ_le_ramseyNumber

theorem ramseyNumber_three_four : ramseyNumber 3 4 = 9 := by
  exact
    mobiusLadderEightEdgeListLowerCertificate.ramseyNumber_eq_succ
      ramseyProperty_nine_three_four

theorem ramseyNumber_four_three : ramseyNumber 4 3 = 9 := by
  rw [ramseyNumber_comm 4 3]
  exact ramseyNumber_three_four

theorem ramseyProperty_fourteen_three_five : RamseyProperty 14 3 5 := by
  have h := ramseyProperty_recursive 5 9 2 4 (by decide)
    (ramseyProperty_two_left 5) ramseyProperty_nine_three_four
  simpa using h

theorem ramseyNumber_three_five_le_fourteen : ramseyNumber 3 5 ≤ 14 := by
  exact ramseyNumber_le_of_ramseyProperty ramseyProperty_fourteen_three_five

theorem ramseyNumber_five_three_le_fourteen : ramseyNumber 5 3 ≤ 14 := by
  rw [ramseyNumber_comm 5 3]
  exact ramseyNumber_three_five_le_fourteen

def circulantThirteenAdj (x y : Fin 13) : Prop :=
  (x.val + 1) % 13 = y.val ∨ (y.val + 1) % 13 = x.val ∨
    (x.val + 5) % 13 = y.val ∨ (y.val + 5) % 13 = x.val

instance circulantThirteenAdj_decidable (x y : Fin 13) :
    Decidable (circulantThirteenAdj x y) := by
  unfold circulantThirteenAdj
  infer_instance

theorem circulantThirteenAdj_symm (x y : Fin 13) :
    circulantThirteenAdj y x ↔ circulantThirteenAdj x y := by
  unfold circulantThirteenAdj
  tauto

theorem circulantThirteenAdj_irrefl_all :
    ∀ x : Fin 13, ¬ circulantThirteenAdj x x := by
  native_decide

theorem circulantThirteenAdj_irrefl (x : Fin 13) :
    ¬ circulantThirteenAdj x x :=
  circulantThirteenAdj_irrefl_all x

def circulantThirteenGraph : SimpleGraph (Fin 13) where
  Adj := circulantThirteenAdj
  symm := ⟨by
    intro x y h
    exact (circulantThirteenAdj_symm x y).2 h⟩
  loopless := ⟨by
    intro x
    exact circulantThirteenAdj_irrefl x⟩

instance circulantThirteenGraph_decidableRel : DecidableRel circulantThirteenGraph.Adj := by
  intro x y
  change Decidable (circulantThirteenAdj x y)
  infer_instance

theorem generatedCirculantThirteenGraph_eq_circulantThirteenGraph :
    generatedCirculantThirteenGraph = circulantThirteenGraph := by
  ext x y
  native_decide +revert

def circulantThirteenColoring : TwoColoring (Fin 13) :=
  graphTwoColoring circulantThirteenGraph

theorem circulantThirteenGraph_cliqueFinset_three_empty :
    circulantThirteenGraph.cliqueFinset 3 = ∅ := by
  native_decide

theorem circulantThirteenGraph_compl_cliqueFinset_five_empty :
    circulantThirteenGraphᶜ.cliqueFinset 5 = ∅ := by
  native_decide

theorem circulantThirteenGraph_cliqueFree_three :
    circulantThirteenGraph.CliqueFree 3 :=
  SimpleGraph.cliqueFinset_eq_empty_iff.mp circulantThirteenGraph_cliqueFinset_three_empty

theorem circulantThirteenGraph_compl_cliqueFree_five :
    circulantThirteenGraphᶜ.CliqueFree 5 :=
  SimpleGraph.cliqueFinset_eq_empty_iff.mp circulantThirteenGraph_compl_cliqueFinset_five_empty

def circulantThirteenLowerCertificate : RamseyLowerCertificate 13 3 5 where
  graph := circulantThirteenGraph
  decidableAdj := circulantThirteenGraph_decidableRel
  redCliqueFree := circulantThirteenGraph_cliqueFree_three
  blueCliqueFree := circulantThirteenGraph_compl_cliqueFree_five

def circulantThirteenEdgeListLowerCertificate : RamseyEdgeListCertificate 13 3 5 :=
  generatedCirculantThirteenLowerCertificate

theorem red_circulantThirteen_cliqueFinset_three_empty :
    (colorGraph circulantThirteenColoring TwoColor.red).cliqueFinset 3 = ∅ := by
  simpa [circulantThirteenColoring, colorGraph_graphTwoColoring_red circulantThirteenGraph]
    using circulantThirteenGraph_cliqueFinset_three_empty

theorem blue_circulantThirteen_cliqueFinset_five_empty :
    (colorGraph circulantThirteenColoring TwoColor.blue).cliqueFinset 5 = ∅ := by
  simpa [circulantThirteenColoring, colorGraph_graphTwoColoring_blue circulantThirteenGraph]
    using circulantThirteenGraph_compl_cliqueFinset_five_empty

theorem no_red_triangle_circulantThirteenColoring :
    ¬ HasRedClique circulantThirteenColoring 3 := by
  intro h
  rcases h with ⟨s, hs⟩
  exact
    (SimpleGraph.cliqueFinset_eq_empty_iff.mp
      red_circulantThirteen_cliqueFinset_three_empty) s hs

theorem no_blue_five_circulantThirteenColoring :
    ¬ HasBlueClique circulantThirteenColoring 5 := by
  intro h
  rcases h with ⟨s, hs⟩
  exact
    (SimpleGraph.cliqueFinset_eq_empty_iff.mp
      blue_circulantThirteen_cliqueFinset_five_empty) s hs

theorem not_ramseyProperty_thirteen_three_five : ¬ RamseyProperty 13 3 5 :=
  circulantThirteenEdgeListLowerCertificate.not_ramseyProperty

theorem not_ramseyProperty_lt_fourteen_three_five {n : Nat} (hn : n < 14) :
    ¬ RamseyProperty n 3 5 :=
  not_ramseyProperty_of_le_vertices (by omega : n ≤ 13) not_ramseyProperty_thirteen_three_five

theorem ramseyNumber_three_five_ge_fourteen : 14 ≤ ramseyNumber 3 5 := by
  simpa using circulantThirteenEdgeListLowerCertificate.succ_le_ramseyNumber

theorem ramseyNumber_three_five : ramseyNumber 3 5 = 14 := by
  exact
    circulantThirteenEdgeListLowerCertificate.ramseyNumber_eq_succ
      ramseyProperty_fourteen_three_five

theorem ramseyNumber_five_three : ramseyNumber 5 3 = 14 := by
  rw [ramseyNumber_comm 5 3]
  exact ramseyNumber_three_five

end FiniteRamsey
