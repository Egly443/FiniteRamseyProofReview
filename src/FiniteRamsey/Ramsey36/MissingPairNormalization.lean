import FiniteRamsey.Ramsey36.MissingPairDegrees

/-!
# Ramsey R(3,6): missing-pair normalization

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

theorem exists_missingCrossTwoPairLabelFinset_normalizationFrame_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ y0 y1 y2 y3 y4 : Fin 18,
      y0 ≠ y1 ∧
        y2 ≠ y3 ∧
          ({y0, y1} : Finset (Fin 18)) ∈ missingCrossTwoPairLabelFinset C v ∧
            ({y2, y3} : Finset (Fin 18)) ∈ missingCrossTwoPairLabelFinset C v ∧
              ({y0, y1} : Finset (Fin 18)) ≠ ({y2, y3} : Finset (Fin 18)) ∧
                Disjoint ({y0, y1} : Finset (Fin 18)) ({y2, y3} : Finset (Fin 18)) ∧
                  missingCrossTwoPairLabelFinset C v =
                    {{y0, y1}, {y2, y3}} ∧
                    y4 ∈ redNeighborFinset C v ∧
                      y4 ∉ ({y0, y1} : Finset (Fin 18)) ∪ {y2, y3} := by
  classical
  rcases exists_missingCrossTwoPairLabelFinset_pair_eq_pairwise_disjoint_fin_eighteen
      C v hnoRed hnoBlue with
    ⟨p, q, hp, hq, hpq, hdisjoint, hset⟩
  have hpCard : p.card = 2 :=
    ((mem_missingCrossTwoPairLabelFinset_iff_fin_eighteen C v).1 hp).2.1
  have hqCard : q.card = 2 :=
    ((mem_missingCrossTwoPairLabelFinset_iff_fin_eighteen C v).1 hq).2.1
  rcases Finset.card_eq_two.mp hpCard with ⟨y0, y1, hy01, hpEq⟩
  rcases Finset.card_eq_two.mp hqCard with ⟨y2, y3, hy23, hqEq⟩
  rcases exists_redNeighbor_not_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
      C v hnoRed hnoBlue with
    ⟨y4, hy4Red, hy4Missing⟩
  subst p
  subst q
  refine ⟨y0, y1, y2, y3, y4, hy01, hy23, hp, hq, hpq, hdisjoint,
    hset, hy4Red, ?_⟩
  have hy4Missing' := hy4Missing
  rw [hset] at hy4Missing'
  simpa using hy4Missing'

theorem exists_redMap_normalizing_missingCrossTwoPairLabelFinset_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ redMap : Fin 5 ↪ Fin 18,
      (∀ a : Fin 5, redMap a ∈ redNeighborFinset C v) ∧
        ({redMap 0, redMap 1} : Finset (Fin 18)) ∈
          missingCrossTwoPairLabelFinset C v ∧
          ({redMap 2, redMap 3} : Finset (Fin 18)) ∈
            missingCrossTwoPairLabelFinset C v ∧
            missingCrossTwoPairLabelFinset C v =
              {{redMap 0, redMap 1}, {redMap 2, redMap 3}} ∧
              redMap 4 ∉
                ({redMap 0, redMap 1} : Finset (Fin 18)) ∪
                  {redMap 2, redMap 3} := by
  classical
  rcases exists_missingCrossTwoPairLabelFinset_normalizationFrame_fin_eighteen
      C v hnoRed hnoBlue with
    ⟨y0, y1, y2, y3, y4, hy01, hy23, hp, hq, _hpq, hdisj,
      hset, hy4Red, hy4NotPairs⟩
  have hsubset01 :
      ({y0, y1} : Finset (Fin 18)) ⊆ redNeighborFinset C v :=
    ((mem_missingCrossTwoPairLabelFinset_iff_fin_eighteen C v).1 hp).1
  have hsubset23 :
      ({y2, y3} : Finset (Fin 18)) ⊆ redNeighborFinset C v :=
    ((mem_missingCrossTwoPairLabelFinset_iff_fin_eighteen C v).1 hq).1
  have hy0Red : y0 ∈ redNeighborFinset C v := hsubset01 (by simp)
  have hy1Red : y1 ∈ redNeighborFinset C v := hsubset01 (by simp)
  have hy2Red : y2 ∈ redNeighborFinset C v := hsubset23 (by simp)
  have hy3Red : y3 ∈ redNeighborFinset C v := hsubset23 (by simp)
  have hy02 : y0 ≠ y2 := by
    intro h
    have hy0Left : y0 ∈ ({y0, y1} : Finset (Fin 18)) := by simp
    exact (Finset.disjoint_left.mp hdisj) hy0Left (by simp [h])
  have hy03 : y0 ≠ y3 := by
    intro h
    have hy0Left : y0 ∈ ({y0, y1} : Finset (Fin 18)) := by simp
    exact (Finset.disjoint_left.mp hdisj) hy0Left (by simp [h])
  have hy12 : y1 ≠ y2 := by
    intro h
    have hy1Left : y1 ∈ ({y0, y1} : Finset (Fin 18)) := by simp
    exact (Finset.disjoint_left.mp hdisj) hy1Left (by simp [h])
  have hy13 : y1 ≠ y3 := by
    intro h
    have hy1Left : y1 ∈ ({y0, y1} : Finset (Fin 18)) := by simp
    exact (Finset.disjoint_left.mp hdisj) hy1Left (by simp [h])
  have hy04 : y0 ≠ y4 := by
    intro h
    exact hy4NotPairs (by rw [← h]; simp)
  have hy14 : y1 ≠ y4 := by
    intro h
    exact hy4NotPairs (by rw [← h]; simp)
  have hy24 : y2 ≠ y4 := by
    intro h
    exact hy4NotPairs (by rw [← h]; simp)
  have hy34 : y3 ≠ y4 := by
    intro h
    exact hy4NotPairs (by rw [← h]; simp)
  have hy10 : y1 ≠ y0 := hy01.symm
  have hy20 : y2 ≠ y0 := hy02.symm
  have hy30 : y3 ≠ y0 := hy03.symm
  have hy21 : y2 ≠ y1 := hy12.symm
  have hy31 : y3 ≠ y1 := hy13.symm
  have hy32 : y3 ≠ y2 := hy23.symm
  have hy40 : y4 ≠ y0 := hy04.symm
  have hy41 : y4 ≠ y1 := hy14.symm
  have hy42 : y4 ≠ y2 := hy24.symm
  have hy43 : y4 ≠ y3 := hy34.symm
  let redMap : Fin 5 ↪ Fin 18 :=
    { toFun := fun a =>
        match a.val with
        | 0 => y0
        | 1 => y1
        | 2 => y2
        | 3 => y3
        | _ => y4
      inj' := by
        intro a b hab
        fin_cases a <;> fin_cases b <;>
          simp [hy01, hy23, hy02, hy03, hy12, hy13, hy04, hy14, hy24, hy34,
            hy10, hy20, hy30, hy21, hy31, hy32, hy40, hy41, hy42, hy43] at hab ⊢ }
  refine ⟨redMap, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    fin_cases a <;> simp [redMap, hy0Red, hy1Red, hy2Red, hy3Red, hy4Red]
  · simpa [redMap] using hp
  · simpa [redMap] using hq
  · simpa [redMap] using hset
  · simpa [redMap] using hy4NotPairs

theorem missingCrossTwoPairLabelFinset_biUnion_eq_cross_one_count_one_filter_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (missingCrossTwoPairLabelFinset C v).biUnion id =
      (redNeighborFinset C v).filter fun y =>
        ((blueNeighborFinset C v).filter fun x =>
          (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
            y ∈ redNeighborFinset C x).card = 1 := by
  rw [
    missingCrossTwoPairLabelFinset_biUnion_eq_crossTwoPairLabel_degree_three_filter_fin_eighteen
      C v hnoRed hnoBlue]
  exact
    redNeighbor_crossTwoPairLabelFinset_degree_three_filter_eq_cross_one_count_one_filter_fin_eighteen
      C v hnoRed hnoBlue

theorem exists_unique_blueNeighbor_singleton_redNeighbor_inter_of_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyMissing : y ∈ (missingCrossTwoPairLabelFinset C v).biUnion id) :
    ∃! s : Fin 18,
      s ∈ blueNeighborFinset C v ∧
        redNeighborFinset C s ∩ redNeighborFinset C v = {y} := by
  classical
  have hfilter :=
    missingCrossTwoPairLabelFinset_biUnion_eq_cross_one_count_one_filter_fin_eighteen
      C v hnoRed hnoBlue
  have hyFilter :
      y ∈ (redNeighborFinset C v).filter fun y =>
        ((blueNeighborFinset C v).filter fun x =>
          (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
            y ∈ redNeighborFinset C x).card = 1 := by
    rw [← hfilter]
    exact hyMissing
  rw [Finset.mem_filter] at hyFilter
  rcases exists_blueNeighbor_singleton_redNeighbor_inter_of_cross_one_label_count_eq_one_fin_eighteen
      C v y hyFilter.1 hyFilter.2 with
    ⟨s, hsBlue, hsSingleton⟩
  refine ⟨s, ⟨hsBlue, hsSingleton⟩, ?_⟩
  intro t ht
  rcases ht with ⟨htBlue, htSingleton⟩
  have hle :=
    blueNeighbor_cross_one_count_at_redNeighbor_le_one_fin_eighteen
      C v y hnoRed hnoBlue hyFilter.1
  have hsFilter :
      s ∈ (blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x := by
    rw [Finset.mem_filter]
    constructor
    · exact hsBlue
    · constructor
      · rw [hsSingleton]
        simp
      · have hyInter : y ∈ redNeighborFinset C s ∩ redNeighborFinset C v := by
          rw [hsSingleton]
          simp
        exact (Finset.mem_inter.mp hyInter).1
  have htFilter :
      t ∈ (blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x := by
    rw [Finset.mem_filter]
    constructor
    · exact htBlue
    · constructor
      · rw [htSingleton]
        simp
      · have hyInter : y ∈ redNeighborFinset C t ∩ redNeighborFinset C v := by
          rw [htSingleton]
          simp
        exact (Finset.mem_inter.mp hyInter).1
  exact (Finset.card_le_one_iff.mp hle) htFilter hsFilter

theorem exists_unique_blueNeighbor_singleton_redNeighbor_inter_of_mem_missingCrossTwoPairLabelFinset_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {p : Finset (Fin 18)} {y : Fin 18}
    (hp : p ∈ missingCrossTwoPairLabelFinset C v)
    (hy : y ∈ p) :
    ∃! s : Fin 18,
      s ∈ blueNeighborFinset C v ∧
        redNeighborFinset C s ∩ redNeighborFinset C v = {y} := by
  exact
    exists_unique_blueNeighbor_singleton_redNeighbor_inter_of_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
      C v y hnoRed hnoBlue
      (Finset.mem_biUnion.mpr ⟨p, hp, hy⟩)

end FiniteRamsey
