import FiniteRamsey.Ramsey36.LocalBitmaskCoverage

/-!
# Ramsey R(3,6): global neighborhood interface

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

def ramseyThreeSixLocalGraphFromGlobalBlueMap
    (C : TwoColoring (Fin 18)) (blueMap : Fin 12 ↪ Fin 18) :
    SimpleGraph (Fin 12) where
  Adj i j := (colorGraph C TwoColor.red).Adj (blueMap i) (blueMap j)
  symm := ⟨by
    intro i j h
    exact h.symm⟩
  loopless := ⟨by
    intro i h
    exact (colorGraph C TwoColor.red).loopless.irrefl (blueMap i) h⟩

instance ramseyThreeSixLocalGraphFromGlobalBlueMap_decidableRel
    (C : TwoColoring (Fin 18)) (blueMap : Fin 12 ↪ Fin 18) :
    DecidableRel (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).Adj := by
  intro i j
  unfold ramseyThreeSixLocalGraphFromGlobalBlueMap
  infer_instance

theorem ramseyThreeSixLocalGraphFromGlobalBlueMap_eq_colorGraph_pullback
    (C : TwoColoring (Fin 18)) (blueMap : Fin 12 ↪ Fin 18) :
    ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap =
      colorGraph (C.pullback blueMap) TwoColor.red := by
  ext i j
  rw [colorGraph, SimpleGraph.TopEdgeLabeling.labelGraph_adj]
  constructor
  · intro hij
    have hijRed : (colorGraph C TwoColor.red).Adj (blueMap i) (blueMap j) := by
      simpa [ramseyThreeSixLocalGraphFromGlobalBlueMap] using hij
    rw [colorGraph, SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hijRed
    rcases hijRed with ⟨hmapNe, hcolor⟩
    have hijNe : i ≠ j := by
      intro h
      exact hmapNe (by subst j; rfl)
    refine ⟨hijNe, ?_⟩
    change (SimpleGraph.EdgeLabeling.pullback C
      (⟨blueMap, by simp⟩ :
        (⊤ : SimpleGraph (Fin 12)) ↪g (⊤ : SimpleGraph (Fin 18)))).get
        i j ((SimpleGraph.top_adj i j).2 hijNe) = TwoColor.red
    rw [SimpleGraph.EdgeLabeling.get_pullback]
    convert hcolor <;> rfl
  · rintro ⟨hijNe, hcolor⟩
    have hmapNe : blueMap i ≠ blueMap j := by
      intro h
      exact hijNe (blueMap.injective h)
    change (colorGraph C TwoColor.red).Adj (blueMap i) (blueMap j)
    rw [colorGraph, SimpleGraph.TopEdgeLabeling.labelGraph_adj]
    refine ⟨hmapNe, ?_⟩
    change (SimpleGraph.EdgeLabeling.pullback C
      (⟨blueMap, by simp⟩ :
        (⊤ : SimpleGraph (Fin 12)) ↪g (⊤ : SimpleGraph (Fin 18)))).get
        i j ((SimpleGraph.top_adj i j).2 hijNe) = TwoColor.red at hcolor
    rw [SimpleGraph.EdgeLabeling.get_pullback] at hcolor
    convert hcolor <;> rfl

theorem ramseyThreeSixLocalGraphFromGlobalBlueMap_edgeAllowed_of_labels
    (C : TwoColoring (Fin 18))
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i) :
    ∀ i j : Fin 12,
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).Adj i j →
        ramseyThreeSixLocalEdgeAllowed i j := by
  intro i j hij
  rw [ramseyThreeSixLocalEdgeAllowed, Finset.disjoint_left]
  intro a hai haj
  have hriMem : redMap a ∈ redNeighborFinset C (blueMap i) :=
    (hlabel i a).2 hai
  have hrjMem : redMap a ∈ redNeighborFinset C (blueMap j) :=
    (hlabel j a).2 haj
  have hijRed : (colorGraph C TwoColor.red).Adj (blueMap i) (blueMap j) := by
    simpa [ramseyThreeSixLocalGraphFromGlobalBlueMap] using hij
  have hriRed : (colorGraph C TwoColor.red).Adj (blueMap i) (redMap a) := by
    simpa using (mem_redNeighborFinset.mp hriMem)
  have hrjRed : (colorGraph C TwoColor.red).Adj (blueMap j) (redMap a) := by
    simpa using (mem_redNeighborFinset.mp hrjMem)
  have htri : (colorGraph C TwoColor.red).IsNClique 3
      ({blueMap i, blueMap j, redMap a} : Finset (Fin 18)) := by
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨hijRed, hriRed, hrjRed⟩
  exact hnoRed ⟨{blueMap i, blueMap j, redMap a}, htri⟩

theorem ramseyThreeSixLocalGraphFromGlobalBlueMap_cliqueFree_three_of_noRed
    (C : TwoColoring (Fin 18)) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3) :
    (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).CliqueFree 3 := by
  rw [ramseyThreeSixLocalGraphFromGlobalBlueMap_eq_colorGraph_pullback]
  intro s hs
  exact (not_hasRedClique_pullback_of_not_hasRedClique C blueMap hnoRed) ⟨s, hs⟩

theorem ramseyThreeSixLocalGraphFromGlobalBlueMap_complCliqueFree_five_of_noBlue
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (blueMap : Fin 12 ↪ Fin 18)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap)ᶜ.CliqueFree 5 := by
  rw [ramseyThreeSixLocalGraphFromGlobalBlueMap_eq_colorGraph_pullback]
  intro s hs
  have hrange : Set.range blueMap ⊆ (blueNeighborFinset C v : Set (Fin 18)) := by
    rintro x ⟨i, rfl⟩
    exact hBlueRange i
  have hnoBluePullback : ¬ HasBlueClique (C.pullback blueMap) 5 :=
    not_hasBlueClique_succ_pullback_of_range_subset_blueNeighbor_of_not_hasBlueClique
      C blueMap v hrange hnoBlue
  apply hnoBluePullback
  refine ⟨s, ?_⟩
  refine ⟨?_, hs.2⟩
  intro i hi j hj hij
  have hcompl : ((colorGraph (C.pullback blueMap) TwoColor.red)ᶜ).Adj i j :=
    hs.1 hi hj hij
  rw [SimpleGraph.compl_adj] at hcompl
  rcases top_twoColoring_mem_red_or_blue_neighborSet (C.pullback blueMap) hij with hred | hblue
  · exact False.elim (hcompl.2 (by simpa using hred))
  · simpa using hblue

theorem ramseyThreeSixLocalGraphFromGlobalBlueMap_degree_eq_internal_red_card
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (i : Fin 12) :
    (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).degree i =
      (redNeighborFinset C (blueMap i) ∩ blueNeighborFinset C v).card := by
  classical
  let G := ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap
  let B := blueNeighborFinset C v
  have hBcard : B.card = 12 := by
    simpa [B] using
      blueNeighborFinset_card_eq_twelve_of_no_red_triangle_no_blue_six
        C hnoRed hnoBlue v
  have hmapSubset : Finset.univ.map blueMap ⊆ B := by
    intro x hx
    rw [Finset.mem_map] at hx
    rcases hx with ⟨j, _hj, rfl⟩
    exact hBlueRange j
  have hmapCard : (Finset.univ.map blueMap).card = 12 := by
    rw [Finset.card_map]
    simp
  have hmapEqB : Finset.univ.map blueMap = B :=
    Finset.eq_of_subset_of_card_le hmapSubset (by rw [hBcard, hmapCard])
  have hneighborMap :
      (G.neighborFinset i).map blueMap =
        redNeighborFinset C (blueMap i) ∩ B := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_map] at hx
      rcases hx with ⟨j, hj, rfl⟩
      have hGij : G.Adj i j := by
        simpa [SimpleGraph.mem_neighborFinset] using hj
      have hred : blueMap j ∈ redNeighborFinset C (blueMap i) := by
        exact mem_redNeighborFinset.mpr
          (by simpa [G, ramseyThreeSixLocalGraphFromGlobalBlueMap] using hGij)
      exact Finset.mem_inter.mpr ⟨hred, hBlueRange j⟩
    · intro hx
      rcases Finset.mem_inter.mp hx with ⟨hred, hB⟩
      have hxMap : x ∈ Finset.univ.map blueMap := by
        simpa [hmapEqB] using hB
      rw [Finset.mem_map] at hxMap
      rcases hxMap with ⟨j, _hj, rfl⟩
      refine Finset.mem_map.mpr ⟨j, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      have hAdj : (colorGraph C TwoColor.red).Adj (blueMap i) (blueMap j) := by
        simpa using (mem_redNeighborFinset.mp hred)
      simpa [G, ramseyThreeSixLocalGraphFromGlobalBlueMap] using hAdj
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← hneighborMap]
  rw [Finset.card_map]

theorem ramseyThreeSixLocalLabel_card_eq_red_cross_card_of_redMap
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i)
    (i : Fin 12) :
    (ramseyThreeSixLocalLabel i).card =
      (redNeighborFinset C (blueMap i) ∩ redNeighborFinset C v).card := by
  classical
  let R := redNeighborFinset C v
  have hRcard : R.card = 5 := by
    simpa [R] using
      redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
        C hnoRed hnoBlue v
  have hmapSubset : Finset.univ.map redMap ⊆ R := by
    intro x hx
    rw [Finset.mem_map] at hx
    rcases hx with ⟨a, _ha, rfl⟩
    exact hRedRange a
  have hmapCard : (Finset.univ.map redMap).card = 5 := by
    rw [Finset.card_map]
    simp
  have hmapEqR : Finset.univ.map redMap = R :=
    Finset.eq_of_subset_of_card_le hmapSubset (by rw [hRcard, hmapCard])
  have hlabelMap :
      (ramseyThreeSixLocalLabel i).map redMap =
        redNeighborFinset C (blueMap i) ∩ R := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_map] at hx
      rcases hx with ⟨a, ha, rfl⟩
      exact Finset.mem_inter.mpr ⟨(hlabel i a).2 ha, hRedRange a⟩
    · intro hx
      rcases Finset.mem_inter.mp hx with ⟨hxRed, hxR⟩
      have hxMap : x ∈ Finset.univ.map redMap := by
        simpa [hmapEqR] using hxR
      rw [Finset.mem_map] at hxMap
      rcases hxMap with ⟨a, _ha, rfl⟩
      refine Finset.mem_map.mpr ⟨a, ?_, rfl⟩
      exact (hlabel i a).1 hxRed
  rw [← hlabelMap]
  rw [Finset.card_map]

theorem ramseyThreeSixLocalGraphFromGlobalBlueMap_degree_eq_target_of_labels
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i) :
    ∀ i : Fin 12,
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).degree i =
        ramseyThreeSixLocalTargetDegree i := by
  intro i
  calc
    (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).degree i =
        (redNeighborFinset C (blueMap i) ∩ blueNeighborFinset C v).card := by
          exact ramseyThreeSixLocalGraphFromGlobalBlueMap_degree_eq_internal_red_card
            C v blueMap hnoRed hnoBlue hBlueRange i
    _ = 5 - (redNeighborFinset C (blueMap i) ∩ redNeighborFinset C v).card := by
          exact blueNeighbor_internal_red_card_eq_five_sub_cross_card_fin_eighteen
            C v (blueMap i) hnoRed hnoBlue (hBlueRange i)
    _ = 5 - (ramseyThreeSixLocalLabel i).card := by
          rw [← ramseyThreeSixLocalLabel_card_eq_red_cross_card_of_redMap
            C v redMap blueMap hnoRed hnoBlue hRedRange hlabel i]
    _ = ramseyThreeSixLocalTargetDegree i := by
          rw [← ramseyThreeSixLocalTargetDegree_eq_five_sub_label_card i]

theorem ramseyThreeSixLocalGraphFromGlobalBlueMap_admissible_of_labels_and_degree
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i)
    (hdegree : ∀ i : Fin 12,
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).degree i =
        ramseyThreeSixLocalTargetDegree i) :
    ramseyThreeSixLocalAdmissible
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap) := by
  exact ⟨
    ramseyThreeSixLocalGraphFromGlobalBlueMap_edgeAllowed_of_labels
      C redMap blueMap hnoRed hlabel,
    hdegree,
    ramseyThreeSixLocalGraphFromGlobalBlueMap_cliqueFree_three_of_noRed
      C blueMap hnoRed,
    ramseyThreeSixLocalGraphFromGlobalBlueMap_complCliqueFree_five_of_noBlue
      C v blueMap hBlueRange hnoBlue⟩

theorem ramseyThreeSixLocalGraphFromGlobalBlueMap_admissible_of_labels
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i) :
    ramseyThreeSixLocalAdmissible
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap) :=
  ramseyThreeSixLocalGraphFromGlobalBlueMap_admissible_of_labels_and_degree
    C v redMap blueMap hnoRed hnoBlue hBlueRange hlabel
    (ramseyThreeSixLocalGraphFromGlobalBlueMap_degree_eq_target_of_labels
      C v redMap blueMap hnoRed hnoBlue hRedRange hBlueRange hlabel)

theorem hasBlueClique_six_of_globalBlueMap_labels_and_degree
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i)
    (hdegree : ∀ i : Fin 12,
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).degree i =
        ramseyThreeSixLocalTargetDegree i) :
    HasBlueClique C 6 :=
  hasBlueClique_six_of_localMixedBlueObstruction
    C v redMap blueMap
    (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap)
    hnoRed hRedRange hBlueRange hlabel
    (by intro i j; rfl)
    (ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap)
      (ramseyThreeSixLocalGraphFromGlobalBlueMap_admissible_of_labels_and_degree
        C v redMap blueMap hnoRed hnoBlue hBlueRange hlabel hdegree))

theorem hasBlueClique_six_of_globalBlueMap_labels
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i) :
    HasBlueClique C 6 :=
  hasBlueClique_six_of_globalBlueMap_labels_and_degree
    C v redMap blueMap hnoRed hnoBlue hRedRange hBlueRange hlabel
    (ramseyThreeSixLocalGraphFromGlobalBlueMap_degree_eq_target_of_labels
      C v redMap blueMap hnoRed hnoBlue hRedRange hBlueRange hlabel)

theorem false_of_exists_globalBlueMap_labels
    (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hexists :
      ∃ v : Fin 18, ∃ redMap : Fin 5 ↪ Fin 18, ∃ blueMap : Fin 12 ↪ Fin 18,
        (∀ a : Fin 5, redMap a ∈ redNeighborFinset C v) ∧
        (∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v) ∧
        (∀ i : Fin 12, ∀ a : Fin 5,
          redMap a ∈ redNeighborFinset C (blueMap i) ↔
            a ∈ ramseyThreeSixLocalLabel i)) :
    False := by
  rcases hexists with
    ⟨v, redMap, blueMap, hRedRange, hBlueRange, hlabel⟩
  exact hnoBlue
    (hasBlueClique_six_of_globalBlueMap_labels
      C v redMap blueMap hnoRed hnoBlue hRedRange hBlueRange hlabel)

theorem exists_globalBlueMap_labels_fin_eighteen
    (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ v : Fin 18, ∃ redMap : Fin 5 ↪ Fin 18, ∃ blueMap : Fin 12 ↪ Fin 18,
      (∀ a : Fin 5, redMap a ∈ redNeighborFinset C v) ∧
      (∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v) ∧
      (∀ i : Fin 12, ∀ a : Fin 5,
        redMap a ∈ redNeighborFinset C (blueMap i) ↔
          a ∈ ramseyThreeSixLocalLabel i) := by
  let v : Fin 18 := 0
  rcases exists_redMap_normalizing_missingCrossTwoPairLabelFinset_fin_eighteen
      C v hnoRed hnoBlue with
    ⟨redMap, hRedRange, _hmissingLeft, _hmissingRight, hmissing, _houtside⟩
  rcases exists_blueMap_labels_of_redMap_normalizes_fin_eighteen
      C v redMap hnoRed hnoBlue hRedRange hmissing with
    ⟨blueMap, hBlueRange, hlabel⟩
  exact ⟨v, redMap, blueMap, hRedRange, hBlueRange, hlabel⟩

theorem ramseyProperty_eighteen_three_six_of_globalBlueMap_labels_exists
    (hnormalize :
      ∀ C : TwoColoring (Fin 18),
        ¬ HasRedClique C 3 →
        ¬ HasBlueClique C 6 →
        ∃ v : Fin 18, ∃ redMap : Fin 5 ↪ Fin 18, ∃ blueMap : Fin 12 ↪ Fin 18,
          (∀ a : Fin 5, redMap a ∈ redNeighborFinset C v) ∧
          (∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v) ∧
          (∀ i : Fin 12, ∀ a : Fin 5,
            redMap a ∈ redNeighborFinset C (blueMap i) ↔
              a ∈ ramseyThreeSixLocalLabel i)) :
    RamseyProperty 18 3 6 := by
  intro C
  by_cases hred : HasRedClique C 3
  · exact Or.inl hred
  · right
    by_contra hnoBlue
    exact false_of_exists_globalBlueMap_labels
      C hred hnoBlue (hnormalize C hred hnoBlue)

theorem ramseyProperty_eighteen_three_six : RamseyProperty 18 3 6 :=
  ramseyProperty_eighteen_three_six_of_globalBlueMap_labels_exists
    exists_globalBlueMap_labels_fin_eighteen

namespace Ramsey36

abbrev graphFromBlueMap
    (C : TwoColoring (Fin 18)) (blueMap : Fin 12 ↪ Fin 18) :
    SimpleGraph (Fin 12) :=
  ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap

theorem graphFromBlueMap_admissible_of_labels
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i) :
    ramseyThreeSixLocalAdmissible (graphFromBlueMap C blueMap) :=
  ramseyThreeSixLocalGraphFromGlobalBlueMap_admissible_of_labels
    C v redMap blueMap hnoRed hnoBlue hRedRange hBlueRange hlabel

theorem hasBlueClique_six_of_globalLabels
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i) :
    HasBlueClique C 6 :=
  hasBlueClique_six_of_globalBlueMap_labels
    C v redMap blueMap hnoRed hnoBlue hRedRange hBlueRange hlabel

end Ramsey36

end FiniteRamsey
