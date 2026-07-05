import FiniteRamsey.Ramsey36.SharedClique

/-!
# Ramsey R(3,6): red-neighbor label counts

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

theorem blueNeighbor_cross_one_count_at_redNeighbor_le_one_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
        y ∈ redNeighborFinset C x).card ≤ 1 := by
  classical
  rw [Finset.card_le_one_iff]
  intro x z hx hz
  rw [Finset.mem_filter] at hx hz
  rcases hx with ⟨hxBlue, hxCross, hyx⟩
  rcases hz with ⟨hzBlue, hzCross, hyz⟩
  by_contra hxz
  exact hnoBlue
    (hasBlueClique_six_of_cross_one_blueNeighbors_share_redNeighbor_fin_eighteen
      C v x z y hnoRed hnoBlue hxBlue hzBlue hxCross hzCross hyv hyx hyz hxz)

theorem exists_blueNeighbor_singleton_redNeighbor_inter_of_cross_one_label_count_eq_one_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hyv : y ∈ redNeighborFinset C v)
    (hcount :
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x).card = 1) :
    ∃ s ∈ blueNeighborFinset C v,
      redNeighborFinset C s ∩ redNeighborFinset C v = {y} := by
  classical
  let F := (blueNeighborFinset C v).filter fun x =>
    (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
      y ∈ redNeighborFinset C x
  have hFcard : F.card = 1 := by
    simpa [F] using hcount
  have hFpos : 0 < F.card := by
    omega
  rcases Finset.card_pos.mp hFpos with ⟨s, hsF⟩
  rw [Finset.mem_filter] at hsF
  rcases hsF with ⟨hsBlue, hsCross, hys⟩
  have hyCross : y ∈ redNeighborFinset C s ∩ redNeighborFinset C v :=
    Finset.mem_inter.mpr ⟨hys, hyv⟩
  refine ⟨s, hsBlue, ?_⟩
  ext a
  constructor
  · intro ha
    have hle : (redNeighborFinset C s ∩ redNeighborFinset C v).card ≤ 1 := by
      rw [hsCross]
    have hay : a = y :=
      (Finset.card_le_one_iff.mp hle) ha hyCross
    simp [hay]
  · intro ha
    rw [Finset.mem_singleton] at ha
    subst a
    exact hyCross

theorem sum_cross_one_redNeighbor_label_counts_eq_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ y ∈ redNeighborFinset C v,
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x).card) = 4 := by
  classical
  let A := redNeighborFinset C v
  let B1 := (blueNeighborFinset C v).filter fun x =>
    (redNeighborFinset C x ∩ A).card = 1
  have hB1card : B1.card = 4 := by
    simpa [A, B1] using
      blueNeighbor_cross_one_count_eq_four_fin_eighteen C v hnoRed hnoBlue
  have hswap :
      (∑ x ∈ B1, (A ∩ redNeighborFinset C x).card) =
        ∑ y ∈ A, (B1.filter fun x => y ∈ redNeighborFinset C x).card := by
    exact sum_card_inter_eq_sum_filter_card_indexed
      A B1 (fun x => redNeighborFinset C x)
  have hleft :
      (∑ x ∈ B1, (A ∩ redNeighborFinset C x).card) = B1.card := by
    calc
      (∑ x ∈ B1, (A ∩ redNeighborFinset C x).card)
          = ∑ x ∈ B1, (1 : Nat) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hxCross : (redNeighborFinset C x ∩ A).card = 1 := by
              exact (Finset.mem_filter.mp hx).2
            simpa [Finset.inter_comm] using hxCross
      _ = B1.card := by
        simp
  have hright :
      (∑ y ∈ A, (B1.filter fun x => y ∈ redNeighborFinset C x).card) =
        ∑ y ∈ A,
          ((blueNeighborFinset C v).filter fun x =>
            (redNeighborFinset C x ∩ A).card = 1 ∧
              y ∈ redNeighborFinset C x).card := by
    refine Finset.sum_congr rfl ?_
    intro y _hy
    congr 1
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx ⊢
      rcases hx with ⟨hxB1, hyx⟩
      rw [Finset.mem_filter] at hxB1
      rcases hxB1 with ⟨hxBlue, hxCross⟩
      exact ⟨hxBlue, hxCross, hyx⟩
    · intro hx
      rw [Finset.mem_filter] at hx ⊢
      rcases hx with ⟨hxBlue, hxCross, hyx⟩
      exact ⟨Finset.mem_filter.mpr ⟨hxBlue, hxCross⟩, hyx⟩
  calc
    (∑ y ∈ redNeighborFinset C v,
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x).card)
        = ∑ y ∈ A,
          ((blueNeighborFinset C v).filter fun x =>
            (redNeighborFinset C x ∩ A).card = 1 ∧
              y ∈ redNeighborFinset C x).card := by
          simp [A]
    _ = ∑ y ∈ A, (B1.filter fun x => y ∈ redNeighborFinset C x).card := by
      exact hright.symm
    _ = (∑ x ∈ B1, (A ∩ redNeighborFinset C x).card) := by
      exact hswap.symm
    _ = B1.card := hleft
    _ = 4 := hB1card

theorem redNeighbor_label_count_eq_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      y ∈ redNeighborFinset C x).card = 4 := by
  have hcount :=
    red_cross_neighbors_card_eq_redNeighborFinset_card_sub_one_of_no_red_triangle
      C v hnoRed hyv
  have hyDegree :=
    redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
      C hnoRed hnoBlue y
  rw [hyDegree] at hcount
  exact hcount

theorem blueNeighbor_cross_one_count_add_cross_two_count_at_redNeighbor_eq_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
        y ∈ redNeighborFinset C x).card +
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card = 4 := by
  classical
  let B := blueNeighborFinset C v
  let cross : Fin 18 → Nat := fun x =>
    (redNeighborFinset C x ∩ redNeighborFinset C v).card
  let isOne : Fin 18 → Prop := fun x => cross x = 1
  let isTwo : Fin 18 → Prop := fun x => cross x = 2
  let label : Fin 18 → Prop := fun x => y ∈ redNeighborFinset C x
  have htotal : (B.filter label).card = 4 := by
    simpa [B, label] using
      redNeighbor_label_count_eq_four_fin_eighteen
        C v y hnoRed hnoBlue hyv
  have hleft :
      (B.filter label).filter isOne = B.filter fun x => isOne x ∧ label x := by
    ext x
    simp [label, isOne, and_left_comm, and_comm]
  have hright :
      (B.filter label).filter (fun x => ¬ isOne x) =
        B.filter fun x => isTwo x ∧ label x := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx ⊢
      rcases hx with ⟨hxBL, hxNotOne⟩
      rw [Finset.mem_filter] at hxBL
      rcases hxBL with ⟨hxB, hyx⟩
      have hxOneOrTwo :=
        redNeighborFinset_inter_redNeighborFinset_card_eq_one_or_two_of_blueNeighbor_fin_eighteen
          C v x hnoRed hnoBlue (by simpa [B] using hxB)
      refine ⟨hxB, ?_⟩
      rcases hxOneOrTwo with h1 | h2
      · exact False.elim (hxNotOne (by simpa [cross, isOne] using h1))
      · exact ⟨by simpa [cross, isTwo] using h2, hyx⟩
    · intro hx
      rw [Finset.mem_filter] at hx ⊢
      rcases hx with ⟨hxB, hxTwo, hyx⟩
      refine ⟨Finset.mem_filter.mpr ⟨hxB, hyx⟩, ?_⟩
      intro hxOne
      have hcontra : (1 : Nat) = 2 := by
        calc
          (1 : Nat) = cross x := hxOne.symm
          _ = 2 := by simpa [cross, isTwo] using hxTwo
      omega
  calc
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
        y ∈ redNeighborFinset C x).card +
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card
        = (B.filter fun x => isOne x ∧ label x).card +
            (B.filter fun x => isTwo x ∧ label x).card := by
          simp [B, cross, isOne, isTwo, label]
    _ = ((B.filter label).filter isOne).card +
        ((B.filter label).filter fun x => ¬ isOne x).card := by
      rw [hleft, hright]
    _ = (B.filter label).card := by
      exact Finset.card_filter_add_card_filter_not (s := B.filter label) isOne
    _ = 4 := htotal

theorem three_le_blueNeighbor_cross_two_count_at_redNeighbor_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    3 ≤ ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
        y ∈ redNeighborFinset C x).card := by
  have hsum :=
    blueNeighbor_cross_one_count_add_cross_two_count_at_redNeighbor_eq_four_fin_eighteen
      C v y hnoRed hnoBlue hyv
  have hOneLe :=
    blueNeighbor_cross_one_count_at_redNeighbor_le_one_fin_eighteen
      C v y hnoRed hnoBlue hyv
  omega

theorem blueNeighbor_cross_two_count_at_redNeighbor_eq_three_or_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
        y ∈ redNeighborFinset C x).card = 3 ∨
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card = 4 := by
  have hsum :=
    blueNeighbor_cross_one_count_add_cross_two_count_at_redNeighbor_eq_four_fin_eighteen
      C v y hnoRed hnoBlue hyv
  have hOneLe :=
    blueNeighbor_cross_one_count_at_redNeighbor_le_one_fin_eighteen
      C v y hnoRed hnoBlue hyv
  omega

theorem sum_cross_two_redNeighbor_label_counts_eq_sixteen_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ y ∈ redNeighborFinset C v,
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card) = 16 := by
  classical
  let A := redNeighborFinset C v
  let B2 := (blueNeighborFinset C v).filter fun x =>
    (redNeighborFinset C x ∩ A).card = 2
  have hB2card : B2.card = 8 := by
    simpa [A, B2] using
      blueNeighbor_cross_two_count_eq_eight_fin_eighteen C v hnoRed hnoBlue
  have hswap :
      (∑ x ∈ B2, (A ∩ redNeighborFinset C x).card) =
        ∑ y ∈ A, (B2.filter fun x => y ∈ redNeighborFinset C x).card := by
    exact sum_card_inter_eq_sum_filter_card_indexed
      A B2 (fun x => redNeighborFinset C x)
  have hleft :
      (∑ x ∈ B2, (A ∩ redNeighborFinset C x).card) = 2 * B2.card := by
    calc
      (∑ x ∈ B2, (A ∩ redNeighborFinset C x).card)
          = ∑ x ∈ B2, (2 : Nat) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hxCross : (redNeighborFinset C x ∩ A).card = 2 := by
              exact (Finset.mem_filter.mp hx).2
            simpa [Finset.inter_comm] using hxCross
      _ = 2 * B2.card := by
        simp [Finset.sum_const, mul_comm]
  have hright :
      (∑ y ∈ A, (B2.filter fun x => y ∈ redNeighborFinset C x).card) =
        ∑ y ∈ A,
          ((blueNeighborFinset C v).filter fun x =>
            (redNeighborFinset C x ∩ A).card = 2 ∧
              y ∈ redNeighborFinset C x).card := by
    refine Finset.sum_congr rfl ?_
    intro y _hy
    congr 1
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx ⊢
      rcases hx with ⟨hxB2, hyx⟩
      rw [Finset.mem_filter] at hxB2
      rcases hxB2 with ⟨hxBlue, hxCross⟩
      exact ⟨hxBlue, hxCross, hyx⟩
    · intro hx
      rw [Finset.mem_filter] at hx ⊢
      rcases hx with ⟨hxBlue, hxCross, hyx⟩
      exact ⟨Finset.mem_filter.mpr ⟨hxBlue, hxCross⟩, hyx⟩
  calc
    (∑ y ∈ redNeighborFinset C v,
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card)
        = ∑ y ∈ A,
          ((blueNeighborFinset C v).filter fun x =>
            (redNeighborFinset C x ∩ A).card = 2 ∧
              y ∈ redNeighborFinset C x).card := by
          simp [A]
    _ = ∑ y ∈ A, (B2.filter fun x => y ∈ redNeighborFinset C x).card := by
      exact hright.symm
    _ = (∑ x ∈ B2, (A ∩ redNeighborFinset C x).card) := by
      exact hswap.symm
    _ = 2 * B2.card := hleft
    _ = 16 := by
      rw [hB2card]

theorem redNeighbor_cross_two_count_four_count_eq_one_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun y =>
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card = 4).card = 1 := by
  classical
  let A := redNeighborFinset C v
  let countTwo : Fin 18 → Nat := fun y =>
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ A).card = 2 ∧
        y ∈ redNeighborFinset C x).card
  let high : Fin 18 → Prop := fun y => countTwo y = 4
  have hAcard : A.card = 5 := by
    simpa [A] using
      redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
        C hnoRed hnoBlue v
  have hsum : (∑ y ∈ A, countTwo y) = 16 := by
    simpa [A, countTwo] using
      sum_cross_two_redNeighbor_label_counts_eq_sixteen_fin_eighteen
        C v hnoRed hnoBlue
  have hterm : ∀ y ∈ A,
      countTwo y = 3 + (if high y then 1 else 0 : Nat) := by
    intro y hyA
    have hcases :
        countTwo y = 3 ∨ countTwo y = 4 := by
      simpa [A, countTwo] using
        blueNeighbor_cross_two_count_at_redNeighbor_eq_three_or_four_fin_eighteen
          C v y hnoRed hnoBlue (by simpa [A] using hyA)
    by_cases hyHigh : high y
    · simp [high, hyHigh]
    · rcases hcases with h3 | h4
      · simp [high, hyHigh, h3]
      · exact False.elim (hyHigh (by simpa [high] using h4))
  have hsumTerm :
      (∑ y ∈ A, countTwo y) =
        ∑ y ∈ A, (3 + (if high y then 1 else 0 : Nat)) := by
    refine Finset.sum_congr rfl ?_
    intro y hyA
    exact hterm y hyA
  have hsplit :
      (∑ y ∈ A, (3 + (if high y then 1 else 0 : Nat))) =
        A.card * 3 + (A.filter high).card := by
    rw [Finset.sum_add_distrib]
    have hconst : (∑ _ ∈ A, (3 : Nat)) = A.card * 3 := by
      simp [Finset.sum_const]
    have hindicator :
        (∑ y ∈ A, (if high y then 1 else 0 : Nat)) =
          (A.filter high).card := by
      rw [Finset.card_eq_sum_ones]
      simp_rw [Finset.sum_filter]
    rw [hconst, hindicator]
  have hhigh : (A.filter high).card = 1 := by
    rw [hsumTerm, hsplit, hAcard] at hsum
    omega
  simpa [A, countTwo, high] using hhigh

theorem redNeighbor_cross_one_count_one_count_eq_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun y =>
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x).card = 1).card = 4 := by
  classical
  let A := redNeighborFinset C v
  let countOne : Fin 18 → Nat := fun y =>
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ A).card = 1 ∧
        y ∈ redNeighborFinset C x).card
  let used : Fin 18 → Prop := fun y => countOne y = 1
  have hsum : (∑ y ∈ A, countOne y) = 4 := by
    simpa [A, countOne] using
      sum_cross_one_redNeighbor_label_counts_eq_four_fin_eighteen
        C v hnoRed hnoBlue
  have hle : ∀ y ∈ A, countOne y ≤ 1 := by
    intro y hyA
    simpa [A, countOne] using
      blueNeighbor_cross_one_count_at_redNeighbor_le_one_fin_eighteen
        C v y hnoRed hnoBlue (by simpa [A] using hyA)
  have hterm : ∀ y ∈ A, countOne y = if used y then 1 else 0 := by
    intro y hyA
    by_cases hyUsed : used y
    · simp [used, hyUsed]
    · have hyZero : countOne y = 0 := by
        have hleY := hle y hyA
        omega
      simp [used, hyUsed, hyZero]
  have hsumUsed :
      (∑ y ∈ A, countOne y) = (A.filter used).card := by
    calc
      (∑ y ∈ A, countOne y)
          = ∑ y ∈ A, (if used y then 1 else 0 : Nat) := by
            refine Finset.sum_congr rfl ?_
            intro y hyA
            exact hterm y hyA
      _ = (A.filter used).card := by
        rw [Finset.card_eq_sum_ones]
        simp_rw [Finset.sum_filter]
  have hused : (A.filter used).card = 4 := by
    rw [hsumUsed] at hsum
    exact hsum
  simpa [A, countOne, used] using hused

theorem redNeighbor_cross_one_count_zero_count_eq_one_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun y =>
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x).card = 0).card = 1 := by
  classical
  let A := redNeighborFinset C v
  let countOne : Fin 18 → Nat := fun y =>
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ A).card = 1 ∧
        y ∈ redNeighborFinset C x).card
  let used : Fin 18 → Prop := fun y => countOne y = 1
  let unused : Fin 18 → Prop := fun y => countOne y = 0
  have hAcard : A.card = 5 := by
    simpa [A] using
      redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
        C hnoRed hnoBlue v
  have hused : (A.filter used).card = 4 := by
    simpa [A, countOne, used] using
      redNeighbor_cross_one_count_one_count_eq_four_fin_eighteen
        C v hnoRed hnoBlue
  have hle : ∀ y ∈ A, countOne y ≤ 1 := by
    intro y hyA
    simpa [A, countOne] using
      blueNeighbor_cross_one_count_at_redNeighbor_le_one_fin_eighteen
        C v y hnoRed hnoBlue (by simpa [A] using hyA)
  have hunused :
      A.filter (fun y => ¬ used y) = A.filter unused := by
    ext y
    constructor
    · intro hy
      rw [Finset.mem_filter] at hy ⊢
      rcases hy with ⟨hyA, hyNotUsed⟩
      have hyZero : countOne y = 0 := by
        have hleY := hle y hyA
        omega
      exact ⟨hyA, hyZero⟩
    · intro hy
      rw [Finset.mem_filter] at hy ⊢
      rcases hy with ⟨hyA, hyZero⟩
      refine ⟨hyA, ?_⟩
      intro hyUsed
      omega
  have hpart :
      A.card = (A.filter used).card + (A.filter fun y => ¬ used y).card := by
    simpa using (Finset.card_filter_add_card_filter_not (s := A) used).symm
  have hnotUsed : (A.filter fun y => ¬ used y).card = 1 := by
    omega
  have hzero : (A.filter unused).card = 1 := by
    rw [← hunused]
    exact hnotUsed
  simpa [A, countOne, unused] using hzero

end FiniteRamsey
