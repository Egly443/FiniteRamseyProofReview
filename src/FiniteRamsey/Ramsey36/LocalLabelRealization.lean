import FiniteRamsey.Ramsey36.MissingPairNormalization
import FiniteRamsey.Ramsey36.LocalLabels

/-!
# Ramsey R(3,6): local label realization

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

theorem ramseyThreeSixLocalLabel_map_subset_redNeighbor_of_redMap
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (i : Fin 12) :
    (ramseyThreeSixLocalLabel i).map redMap ⊆ redNeighborFinset C v := by
  intro x hx
  rw [Finset.mem_map] at hx
  rcases hx with ⟨a, _ha, rfl⟩
  exact hRedRange a

theorem ramseyThreeSixLocalLabel_singleton_map_subset_missingBiUnion_of_redMap_normalizes
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hmissing :
      missingCrossTwoPairLabelFinset C v =
        {{redMap 0, redMap 1}, {redMap 2, redMap 3}})
    (i : Fin 12)
    (hone : (ramseyThreeSixLocalLabel i).card = 1) :
    (ramseyThreeSixLocalLabel i).map redMap ⊆
      (missingCrossTwoPairLabelFinset C v).biUnion id := by
  rw [hmissing]
  fin_cases i <;> simp [ramseyThreeSixLocalLabel] at hone ⊢

theorem ramseyThreeSixLocalLabel_pair_map_not_mem_missing_of_redMap_normalizes
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hmissing :
      missingCrossTwoPairLabelFinset C v =
        {{redMap 0, redMap 1}, {redMap 2, redMap 3}})
    (i : Fin 12)
    (hpair : (ramseyThreeSixLocalLabel i).card = 2) :
    (ramseyThreeSixLocalLabel i).map redMap ∉
      missingCrossTwoPairLabelFinset C v := by
  rw [hmissing]
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hEq | hEq
  · have hMapped :
        (ramseyThreeSixLocalLabel i).map redMap =
          ({0, 1} : Finset (Fin 5)).map redMap := by
      simpa using hEq
    have hLabel :
        ramseyThreeSixLocalLabel i = ({0, 1} : Finset (Fin 5)) :=
      (Finset.map_inj (f := redMap)).1 hMapped
    have hForbidden :=
      (exists_ramseyThreeSixLocalLabel_eq_pair_iff
        ({0, 1} : Finset (Fin 5))).1 ⟨i, hpair, hLabel⟩
    exact hForbidden.2.1 rfl
  · have hMapped :
        (ramseyThreeSixLocalLabel i).map redMap =
          ({2, 3} : Finset (Fin 5)).map redMap := by
      simpa using hEq
    have hLabel :
        ramseyThreeSixLocalLabel i = ({2, 3} : Finset (Fin 5)) :=
      (Finset.map_inj (f := redMap)).1 hMapped
    have hForbidden :=
      (exists_ramseyThreeSixLocalLabel_eq_pair_iff
        ({2, 3} : Finset (Fin 5))).1 ⟨i, hpair, hLabel⟩
    exact hForbidden.2.2 rfl

theorem exists_unique_blueNeighbor_for_pair_localLabel_of_redMap_normalizes
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hmissing :
      missingCrossTwoPairLabelFinset C v =
        {{redMap 0, redMap 1}, {redMap 2, redMap 3}})
    (i : Fin 12)
    (hpair : (ramseyThreeSixLocalLabel i).card = 2) :
    ∃! x : Fin 18,
      x ∈ blueNeighborFinset C v ∧
        redNeighborFinset C x ∩ redNeighborFinset C v =
          (ramseyThreeSixLocalLabel i).map redMap := by
  have hsubset :
      (ramseyThreeSixLocalLabel i).map redMap ⊆ redNeighborFinset C v :=
    ramseyThreeSixLocalLabel_map_subset_redNeighbor_of_redMap
      C v redMap hRedRange i
  have hcard :
      ((ramseyThreeSixLocalLabel i).map redMap).card = 2 := by
    rw [Finset.card_map]
    exact hpair
  have hnotMissing :
      (ramseyThreeSixLocalLabel i).map redMap ∉
        missingCrossTwoPairLabelFinset C v :=
    ramseyThreeSixLocalLabel_pair_map_not_mem_missing_of_redMap_normalizes
      C v redMap hmissing i hpair
  exact
    exists_unique_blueNeighbor_pair_redNeighbor_inter_of_pair_not_missing_fin_eighteen
      C v hnoRed hnoBlue hsubset hcard hnotMissing

theorem exists_unique_blueNeighbor_for_singleton_localLabel_of_redMap_normalizes
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hmissing :
      missingCrossTwoPairLabelFinset C v =
        {{redMap 0, redMap 1}, {redMap 2, redMap 3}})
    (i : Fin 12)
    (hone : (ramseyThreeSixLocalLabel i).card = 1) :
    ∃! x : Fin 18,
      x ∈ blueNeighborFinset C v ∧
        redNeighborFinset C x ∩ redNeighborFinset C v =
          (ramseyThreeSixLocalLabel i).map redMap := by
  classical
  have hcard :
      ((ramseyThreeSixLocalLabel i).map redMap).card = 1 := by
    rw [Finset.card_map]
    exact hone
  rcases Finset.card_eq_one.mp hcard with ⟨y, hyEq⟩
  have hsubsetMissing :
      (ramseyThreeSixLocalLabel i).map redMap ⊆
        (missingCrossTwoPairLabelFinset C v).biUnion id :=
    ramseyThreeSixLocalLabel_singleton_map_subset_missingBiUnion_of_redMap_normalizes
      C v redMap hmissing i hone
  have hyMissing : y ∈ (missingCrossTwoPairLabelFinset C v).biUnion id := by
    have hyMemMap : y ∈ (ramseyThreeSixLocalLabel i).map redMap := by
      rw [hyEq]
      simp
    exact hsubsetMissing hyMemMap
  simpa [hyEq] using
    exists_unique_blueNeighbor_singleton_redNeighbor_inter_of_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
      C v y hnoRed hnoBlue hyMissing

theorem exists_unique_blueNeighbor_for_localLabel_of_redMap_normalizes
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hmissing :
      missingCrossTwoPairLabelFinset C v =
        {{redMap 0, redMap 1}, {redMap 2, redMap 3}})
    (i : Fin 12) :
    ∃! x : Fin 18,
      x ∈ blueNeighborFinset C v ∧
        redNeighborFinset C x ∩ redNeighborFinset C v =
          (ramseyThreeSixLocalLabel i).map redMap := by
  rcases ramseyThreeSixLocalLabel_card_eq_one_or_two i with hone | hpair
  · exact
      exists_unique_blueNeighbor_for_singleton_localLabel_of_redMap_normalizes
        C v redMap hnoRed hnoBlue hmissing i hone
  · exact
      exists_unique_blueNeighbor_for_pair_localLabel_of_redMap_normalizes
        C v redMap hnoRed hnoBlue hRedRange hmissing i hpair

theorem exists_blueMap_labels_of_redMap_normalizes_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hmissing :
      missingCrossTwoPairLabelFinset C v =
        {{redMap 0, redMap 1}, {redMap 2, redMap 3}}) :
    ∃ blueMap : Fin 12 ↪ Fin 18,
      (∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v) ∧
        ∀ i : Fin 12, ∀ a : Fin 5,
          redMap a ∈ redNeighborFinset C (blueMap i) ↔
            a ∈ ramseyThreeSixLocalLabel i := by
  classical
  let hUnique : ∀ i : Fin 12, ∃! x : Fin 18,
      x ∈ blueNeighborFinset C v ∧
        redNeighborFinset C x ∩ redNeighborFinset C v =
          (ramseyThreeSixLocalLabel i).map redMap := fun i =>
    exists_unique_blueNeighbor_for_localLabel_of_redMap_normalizes
      C v redMap hnoRed hnoBlue hRedRange hmissing i
  let f : Fin 12 → Fin 18 := fun i => (hUnique i).choose
  have hfSpec : ∀ i : Fin 12,
      f i ∈ blueNeighborFinset C v ∧
        redNeighborFinset C (f i) ∩ redNeighborFinset C v =
          (ramseyThreeSixLocalLabel i).map redMap := by
    intro i
    exact (hUnique i).choose_spec.1
  have hInjective : Function.Injective f := by
    intro i j hij
    have hInter :
        (ramseyThreeSixLocalLabel i).map redMap =
          (ramseyThreeSixLocalLabel j).map redMap := by
      calc
        (ramseyThreeSixLocalLabel i).map redMap =
            redNeighborFinset C (f i) ∩ redNeighborFinset C v := (hfSpec i).2.symm
        _ = redNeighborFinset C (f j) ∩ redNeighborFinset C v := by rw [hij]
        _ = (ramseyThreeSixLocalLabel j).map redMap := (hfSpec j).2
    exact
      ramseyThreeSixLocalLabel_injective
        ((Finset.map_inj (f := redMap)).1 hInter)
  let blueMap : Fin 12 ↪ Fin 18 := ⟨f, hInjective⟩
  refine ⟨blueMap, ?_, ?_⟩
  · intro i
    exact (hfSpec i).1
  · intro i a
    constructor
    · intro hred
      have hmemMap :
          redMap a ∈ (ramseyThreeSixLocalLabel i).map redMap := by
        rw [← (hfSpec i).2]
        exact Finset.mem_inter.mpr ⟨hred, hRedRange a⟩
      rw [Finset.mem_map] at hmemMap
      rcases hmemMap with ⟨b, hb, hba⟩
      have hba' : b = a := redMap.injective hba
      simpa [hba'] using hb
    · intro ha
      have hmemInter :
          redMap a ∈ redNeighborFinset C (blueMap i) ∩ redNeighborFinset C v := by
        change redMap a ∈ redNeighborFinset C (f i) ∩ redNeighborFinset C v
        rw [(hfSpec i).2]
        exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
      exact (Finset.mem_inter.mp hmemInter).1

end FiniteRamsey
