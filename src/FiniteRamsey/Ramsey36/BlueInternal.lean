import FiniteRamsey.Ramsey36.DegreeFive

/-!
# Ramsey R(3,6): blue-neighborhood internal counts

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

theorem blueNeighborFinset_erase_eq_red_internal_union_blue_internal
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (_hxBlue : x ∈ blueNeighborFinset C v) :
    (blueNeighborFinset C v).erase x =
      (redNeighborFinset C x ∩ blueNeighborFinset C v) ∪
        (blueNeighborFinset C x ∩ blueNeighborFinset C v) := by
  classical
  ext y
  constructor
  · intro hy
    rw [Finset.mem_erase] at hy
    rcases hy with ⟨hyne, hyB⟩
    rcases top_twoColoring_mem_red_or_blue_neighborSet C hyne.symm with hyRed | hyBlue
    · exact Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨mem_redNeighborFinset.mpr hyRed, hyB⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨mem_blueNeighborFinset.mpr hyBlue, hyB⟩)
  · intro hy
    rw [Finset.mem_erase]
    rcases Finset.mem_union.mp hy with hyRed | hyBlue
    · rcases Finset.mem_inter.mp hyRed with ⟨hyRedX, hyB⟩
      have hyAdj : (colorGraph C TwoColor.red).Adj x y := by
        simpa using (mem_redNeighborFinset.mp hyRedX)
      exact ⟨hyAdj.ne.symm, hyB⟩
    · rcases Finset.mem_inter.mp hyBlue with ⟨hyBlueX, hyB⟩
      have hyAdj : (colorGraph C TwoColor.blue).Adj x y := by
        simpa using (mem_blueNeighborFinset.mp hyBlueX)
      exact ⟨hyAdj.ne.symm, hyB⟩

theorem common_blueNeighborFinset_card_add_internal_red_card_eq_blueNeighbor_card_sub_one
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (blueNeighborFinset C x ∩ blueNeighborFinset C v).card +
      (redNeighborFinset C x ∩ blueNeighborFinset C v).card =
        (blueNeighborFinset C v).card - 1 := by
  classical
  let R := redNeighborFinset C x ∩ blueNeighborFinset C v
  let U := blueNeighborFinset C x ∩ blueNeighborFinset C v
  have hdisj : Disjoint R U := by
    rw [Finset.disjoint_left]
    intro y hyR hyU
    exact (Finset.disjoint_left.mp
      (redNeighborFinset_disjoint_blueNeighborFinset C x))
      (by exact (Finset.mem_inter.mp hyR).1)
      (by exact (Finset.mem_inter.mp hyU).1)
  have hunion :
      (blueNeighborFinset C v).erase x = R ∪ U := by
    simpa [R, U] using
      blueNeighborFinset_erase_eq_red_internal_union_blue_internal C v x hxBlue
  have herase :
      ((blueNeighborFinset C v).erase x).card =
        (blueNeighborFinset C v).card - 1 :=
    Finset.card_erase_of_mem hxBlue
  have hsum :
      (blueNeighborFinset C v).card - 1 = R.card + U.card := by
    rw [← herase, hunion]
    exact Finset.card_union_of_disjoint hdisj
  simpa [R, U, Nat.add_comm] using hsum.symm

theorem hasBlueClique_six_of_blueNeighbor_internal_red_card_le_two_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hInternal : (redNeighborFinset C x ∩ blueNeighborFinset C v).card ≤ 2) :
    HasBlueClique C 6 := by
  classical
  let U := blueNeighborFinset C x ∩ blueNeighborFinset C v
  have hBcard := blueNeighborFinset_card_eq_twelve_of_no_red_triangle_no_blue_six
    C hnoRed hnoBlue v
  have hUadd :
      U.card + (redNeighborFinset C x ∩ blueNeighborFinset C v).card =
        (blueNeighborFinset C v).card - 1 := by
    simpa [U] using
      common_blueNeighborFinset_card_add_internal_red_card_eq_blueNeighbor_card_sub_one
        C v x hxBlue
  have hUlarge : 9 ≤ U.card := by
    rw [hBcard] at hUadd
    omega
  rcases Function.Embedding.exists_of_card_le_finset
      (α := Fin 9) (s := U) (by simpa using hUlarge) with
    ⟨f, hf⟩
  have hnoRedSub : ¬ HasRedClique (C.pullback f) 3 :=
    not_hasRedClique_pullback_of_not_hasRedClique C f hnoRed
  rcases ramseyProperty_nine_three_four (C.pullback f) with hred | hblue
  · exact False.elim (hnoRedSub hred)
  · rcases hblue with ⟨s, hs⟩
    have hsMapped : BlueClique C 4 (s.map f) :=
      monochromaticClique_map_pullback C f TwoColor.blue hs
    have hmap_subset_U : (s.map f : Set (Fin 18)) ⊆ (U : Set (Fin 18)) := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_map] at hy
      rcases hy with ⟨z, _hzs, rfl⟩
      exact hf ⟨z, rfl⟩
    have hmap_subset_blue_x :
        (s.map f : Set (Fin 18)) ⊆ colorNeighborSet C TwoColor.blue x := by
      intro y hy
      have hyU := hmap_subset_U hy
      exact mem_blueNeighborFinset.mp (Finset.mem_inter.mp hyU).1
    have hmap_subset_blue_v :
        (s.map f : Set (Fin 18)) ⊆ colorNeighborSet C TwoColor.blue v := by
      intro y hy
      have hyU := hmap_subset_U hy
      exact mem_blueNeighborFinset.mp (Finset.mem_inter.mp hyU).2
    have hblue5 : BlueClique C 5 (insert x (s.map f)) := by
      simpa using
        monochromaticClique_insert_of_subset_colorNeighbor
          hsMapped hmap_subset_blue_x
    have hinsert_subset_blue_v :
        ↑(insert x (s.map f)) ⊆ colorNeighborSet C TwoColor.blue v := by
      intro y hy
      change y ∈ (insert x (s.map f) : Finset (Fin 18)) at hy
      rw [Finset.mem_insert] at hy
      rcases hy with hyx | hys
      · subst y
        exact mem_blueNeighborFinset.mp hxBlue
      · exact hmap_subset_blue_v (by simpa using hys)
    exact ⟨insert v (insert x (s.map f)), by
      simpa using
        monochromaticClique_insert_of_subset_colorNeighbor
          hblue5 hinsert_subset_blue_v⟩

theorem three_le_redNeighborFinset_inter_blueNeighborFinset_card_of_blueNeighbor_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    3 ≤ (redNeighborFinset C x ∩ blueNeighborFinset C v).card := by
  by_contra hnot
  have hInternal : (redNeighborFinset C x ∩ blueNeighborFinset C v).card ≤ 2 := by
    omega
  exact hnoBlue
    (hasBlueClique_six_of_blueNeighbor_internal_red_card_le_two_fin_eighteen
      C v x hnoRed hnoBlue hxBlue hInternal)

theorem redNeighborFinset_inter_redNeighborFinset_card_le_two_of_blueNeighbor_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ redNeighborFinset C v).card ≤ 2 := by
  have hdeg := redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
    C hnoRed hnoBlue x
  have hpartition :=
    redNeighborFinset_card_eq_cross_add_internal_of_blueNeighbor C v x hxBlue
  have hinternal :=
    three_le_redNeighborFinset_inter_blueNeighborFinset_card_of_blueNeighbor_fin_eighteen
      C v x hnoRed hnoBlue hxBlue
  omega

theorem redNeighborFinset_inter_redNeighborFinset_card_eq_one_or_two_of_blueNeighbor_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∨
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 := by
  have hcard := redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
    C hnoRed hnoBlue v
  have hpos :=
    redNeighborFinset_inter_redNeighborFinset_card_pos_of_blueNeighbor_of_redNeighborFinset_card_five
      C v hcard hnoRed hnoBlue hxBlue
  have hle :=
    redNeighborFinset_inter_redNeighborFinset_card_le_two_of_blueNeighbor_fin_eighteen
      C v x hnoRed hnoBlue hxBlue
  omega

theorem blueNeighbor_internal_red_card_eq_five_sub_cross_card_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card =
      5 - (redNeighborFinset C x ∩ redNeighborFinset C v).card := by
  have hpartition :=
    redNeighborFinset_card_eq_cross_add_internal_of_blueNeighbor C v x hxBlue
  have hdegree := redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
    C hnoRed hnoBlue x
  omega

theorem blueNeighbor_internal_red_card_eq_four_of_cross_one_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hcross : (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 4 := by
  have h :=
    blueNeighbor_internal_red_card_eq_five_sub_cross_card_fin_eighteen
      C v x hnoRed hnoBlue hxBlue
  omega

theorem blueNeighbor_internal_red_card_eq_three_of_cross_two_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hcross : (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 3 := by
  have h :=
    blueNeighbor_internal_red_card_eq_five_sub_cross_card_fin_eighteen
      C v x hnoRed hnoBlue hxBlue
  omega

theorem blueNeighbor_internal_red_card_eq_four_iff_cross_one_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 4 ↔
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 := by
  constructor
  · intro hinternal
    have hpartition :=
      redNeighborFinset_card_eq_cross_add_internal_of_blueNeighbor C v x hxBlue
    have hdegree := redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
      C hnoRed hnoBlue x
    omega
  · intro hcross
    exact blueNeighbor_internal_red_card_eq_four_of_cross_one_fin_eighteen
      C v x hnoRed hnoBlue hxBlue hcross

theorem blueNeighbor_internal_red_card_eq_three_iff_cross_two_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 3 ↔
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 := by
  constructor
  · intro hinternal
    have hpartition :=
      redNeighborFinset_card_eq_cross_add_internal_of_blueNeighbor C v x hxBlue
    have hdegree := redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
      C hnoRed hnoBlue x
    omega
  · intro hcross
    exact blueNeighbor_internal_red_card_eq_three_of_cross_two_fin_eighteen
      C v x hnoRed hnoBlue hxBlue hcross

theorem blueNeighbor_internal_red_card_eq_three_or_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 3 ∨
      (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 4 := by
  rcases redNeighborFinset_inter_redNeighborFinset_card_eq_one_or_two_of_blueNeighbor_fin_eighteen
      C v x hnoRed hnoBlue hxBlue with hcross | hcross
  · right
    exact blueNeighbor_internal_red_card_eq_four_of_cross_one_fin_eighteen
      C v x hnoRed hnoBlue hxBlue hcross
  · left
    exact blueNeighbor_internal_red_card_eq_three_of_cross_two_fin_eighteen
      C v x hnoRed hnoBlue hxBlue hcross

theorem sum_red_cross_neighbors_eq_twenty_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card) = 20 := by
  have hcard := redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
    C hnoRed hnoBlue v
  have hsum :=
    sum_red_cross_neighbors_eq_fifteen_add_degree_five_count_fin_eighteen
      C v hcard hnoRed hnoBlue
  have hfilter :
      ((redNeighborFinset C v).filter fun y =>
        (redNeighborFinset C y).card = 5).card = 5 := by
    have hfilter_eq :
        ((redNeighborFinset C v).filter fun y =>
          (redNeighborFinset C y).card = 5) = redNeighborFinset C v := by
      ext y
      constructor
      · intro hy
        exact (Finset.mem_filter.mp hy).1
      · intro hy
        exact Finset.mem_filter.mpr
          ⟨hy, redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
            C hnoRed hnoBlue y⟩
    rw [hfilter_eq, hcard]
  rw [hfilter] at hsum
  exact hsum

theorem sum_blueNeighbor_internal_red_neighbors_eq_forty_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ blueNeighborFinset C v).card) = 40 := by
  classical
  let B := blueNeighborFinset C v
  let cross : Fin 18 → Nat := fun x =>
    (redNeighborFinset C x ∩ redNeighborFinset C v).card
  let internal : Fin 18 → Nat := fun x =>
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card
  have hBcard : B.card = 12 := by
    simpa [B] using
      blueNeighborFinset_card_eq_twelve_of_no_red_triangle_no_blue_six
        C hnoRed hnoBlue v
  have hsumDegree :
      (∑ x ∈ B, (redNeighborFinset C x).card) = 60 := by
    calc
      (∑ x ∈ B, (redNeighborFinset C x).card)
          = ∑ x ∈ B, (5 : Nat) := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            exact redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
              C hnoRed hnoBlue x
      _ = 60 := by
        simp [Finset.sum_const, hBcard]
  have hsplit :
      (∑ x ∈ B, (redNeighborFinset C x).card) =
        (∑ x ∈ B, cross x) + (∑ x ∈ B, internal x) := by
    calc
      (∑ x ∈ B, (redNeighborFinset C x).card)
          = ∑ x ∈ B, (cross x + internal x) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            exact redNeighborFinset_card_eq_cross_add_internal_of_blueNeighbor
              C v x (by simpa [B] using hx)
      _ = (∑ x ∈ B, cross x) + (∑ x ∈ B, internal x) := by
        rw [Finset.sum_add_distrib]
  have hcrossSum : (∑ x ∈ B, cross x) = 20 := by
    simpa [B, cross] using
      sum_red_cross_neighbors_eq_twenty_fin_eighteen C v hnoRed hnoBlue
  have hmain : 60 = 20 + (∑ x ∈ B, internal x) := by
    rw [hsumDegree, hcrossSum] at hsplit
    exact hsplit
  have hgoal : (∑ x ∈ B, internal x) = 40 := by
    omega
  simpa [B, internal] using hgoal

theorem blueNeighbor_cross_one_count_eq_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1).card = 4 := by
  classical
  let B := blueNeighborFinset C v
  let cross : Fin 18 → Nat := fun x =>
    (redNeighborFinset C x ∩ redNeighborFinset C v).card
  let isOne : Fin 18 → Prop := fun x => cross x = 1
  have hterm : ∀ x ∈ B, cross x = if isOne x then 1 else 2 := by
    intro x hxB
    have hxOneOrTwo :=
      redNeighborFinset_inter_redNeighborFinset_card_eq_one_or_two_of_blueNeighbor_fin_eighteen
        C v x hnoRed hnoBlue (by simpa [B] using hxB)
    by_cases hxOne : isOne x
    · simp [isOne, hxOne]
    · rcases hxOneOrTwo with h1 | h2
      · exact False.elim (hxOne (by simpa [cross, isOne] using h1))
      · simp [cross, isOne, hxOne, h2]
  have hsumSplit :
      (∑ x ∈ B, cross x) =
        (B.filter isOne).card + 2 * (B.filter fun x => ¬ isOne x).card :=
    sum_eq_card_filter_add_two_mul_filter_not_of_eq_if_one_two B cross isOne hterm
  have hsum :
      (∑ x ∈ B, cross x) = 20 := by
    simpa [B, cross] using
      sum_red_cross_neighbors_eq_twenty_fin_eighteen C v hnoRed hnoBlue
  have hBcard : B.card = 12 := by
    simpa [B] using
      blueNeighborFinset_card_eq_twelve_of_no_red_triangle_no_blue_six
        C hnoRed hnoBlue v
  have hpart :
      B.card = (B.filter isOne).card + (B.filter fun x => ¬ isOne x).card := by
    simpa using (Finset.card_filter_add_card_filter_not (s := B) isOne).symm
  have hgoal : (B.filter isOne).card = 4 := by
    omega
  simpa [B, cross, isOne] using hgoal

theorem blueNeighbor_cross_two_count_eq_eight_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2).card = 8 := by
  classical
  let B := blueNeighborFinset C v
  let cross : Fin 18 → Nat := fun x =>
    (redNeighborFinset C x ∩ redNeighborFinset C v).card
  let isOne : Fin 18 → Prop := fun x => cross x = 1
  let isTwo : Fin 18 → Prop := fun x => cross x = 2
  have hOne : (B.filter isOne).card = 4 := by
    simpa [B, cross, isOne] using
      blueNeighbor_cross_one_count_eq_four_fin_eighteen C v hnoRed hnoBlue
  have hBcard : B.card = 12 := by
    simpa [B] using
      blueNeighborFinset_card_eq_twelve_of_no_red_triangle_no_blue_six
        C hnoRed hnoBlue v
  have hpart :
      B.card = (B.filter isOne).card + (B.filter fun x => ¬ isOne x).card := by
    simpa using (Finset.card_filter_add_card_filter_not (s := B) isOne).symm
  have hnotOne : (B.filter fun x => ¬ isOne x).card = 8 := by
    omega
  have hfilter :
      (B.filter fun x => ¬ isOne x) = B.filter isTwo := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx ⊢
      rcases hx with ⟨hxB, hxNotOne⟩
      have hxOneOrTwo :=
        redNeighborFinset_inter_redNeighborFinset_card_eq_one_or_two_of_blueNeighbor_fin_eighteen
          C v x hnoRed hnoBlue (by simpa [B] using hxB)
      refine ⟨hxB, ?_⟩
      rcases hxOneOrTwo with h1 | h2
      · exact False.elim (hxNotOne (by simpa [cross, isOne] using h1))
      · simpa [cross, isTwo] using h2
    · intro hx
      rw [Finset.mem_filter] at hx ⊢
      rcases hx with ⟨hxB, hxTwo⟩
      refine ⟨hxB, ?_⟩
      intro hxOne
      have hcontra : (1 : Nat) = 2 := by
        calc
          (1 : Nat) = cross x := hxOne.symm
          _ = 2 := by simpa [cross, isTwo] using hxTwo
      omega
  have hTwo : (B.filter isTwo).card = 8 := by
    rw [← hfilter]
    exact hnotOne
  simpa [B, cross, isTwo] using hTwo

end FiniteRamsey
