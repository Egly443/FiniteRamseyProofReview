import FiniteRamsey.Ramsey36.CrossNeighbors

/-!
# Ramsey R(3,6): four-red-neighbor degree consequences

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

theorem redNeighborFinset_inter_blueNeighborFinset_card_eq_four_of_redNeighborFinset_card_four
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 4 := by
  classical
  let B := blueNeighborFinset C v
  let f := Function.Embedding.subtype fun z : Fin 18 => z ∈ B
  let y : {z // z ∈ B} := ⟨x, by simpa [B] using hxBlue⟩
  have hsum :
      (redNeighborFinset C v).card + B.card = 17 := by
    simpa [B] using card_red_add_blue_neighborFinset C v
  have hBcard : B.card = 13 := by
    omega
  have hcardSub : Fintype.card {z // z ∈ B} = 13 := by
    simp [hBcard]
  have hrange : Set.range f ⊆ (blueNeighborFinset C v : Set (Fin 18)) := by
    intro z hz
    rcases hz with ⟨u, rfl⟩
    change (u : Fin 18) ∈ B
    exact u.property
  have hnoRedSub : ¬ HasRedClique (C.pullback f) 3 :=
    not_hasRedClique_pullback_of_not_hasRedClique C f hnoRed
  have hnoBlueSub : ¬ HasBlueClique (C.pullback f) 5 :=
    not_hasBlueClique_succ_pullback_of_range_subset_blueNeighbor_of_not_hasBlueClique
      C f v hrange hnoBlue
  have hycard : (redNeighborFinset (C.pullback f) y).card = 4 :=
    redNeighborFinset_card_eq_four_of_card_thirteen_no_red_triangle_no_blue_five
      hcardSub (C.pullback f) hnoRedSub hnoBlueSub y
  have htransfer := redNeighborFinset_pullback_subtype_card_eq C B y
  rw [htransfer] at hycard
  simpa [B, y] using hycard

theorem red_cross_neighbors_card_eq_if_degree_five_of_blueNeighbor_of_redNeighborFinset_card_four
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ redNeighborFinset C v).card =
      (if (redNeighborFinset C x).card = 5 then 1 else 0 : Nat) := by
  have hpartition :=
    redNeighborFinset_card_eq_cross_add_internal_of_blueNeighbor C v x hxBlue
  have hinternal :=
    redNeighborFinset_inter_blueNeighborFinset_card_eq_four_of_redNeighborFinset_card_four
      C v x hred4 hnoRed hnoBlue hxBlue
  have hdeg :=
    redNeighborFinset_card_eq_four_or_five_of_no_red_triangle_no_blue_six
      C hnoRed hnoBlue x
  by_cases h5 : (redNeighborFinset C x).card = 5
  · rw [h5] at hpartition
    rw [hinternal] at hpartition
    have hcross : (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 := by
      have hcancel :
          (redNeighborFinset C x ∩ redNeighborFinset C v).card + 4 =
            1 + 4 := by
        omega
      exact Nat.add_right_cancel hcancel
    simpa [h5] using hcross
  · have h4x : (redNeighborFinset C x).card = 4 := by
      rcases hdeg with h4 | h5x
      · exact h4
      · exact False.elim (h5 h5x)
    rw [h4x] at hpartition
    rw [hinternal] at hpartition
    have hcross : (redNeighborFinset C x ∩ redNeighborFinset C v).card = 0 := by
      have hcancel :
          (redNeighborFinset C x ∩ redNeighborFinset C v).card + 4 =
            0 + 4 := by
        omega
      exact Nat.add_right_cancel hcancel
    simpa [h5] using hcross

theorem sum_red_cross_neighbors_eq_blueNeighbor_degree_five_count_of_redNeighborFinset_card_four
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card) =
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x).card = 5).card := by
  classical
  have hterm : ∀ x ∈ blueNeighborFinset C v,
      (redNeighborFinset C x ∩ redNeighborFinset C v).card =
        (if (redNeighborFinset C x).card = 5 then 1 else 0 : Nat) := by
    intro x hxBlue
    exact red_cross_neighbors_card_eq_if_degree_five_of_blueNeighbor_of_redNeighborFinset_card_four
      C v x hred4 hnoRed hnoBlue hxBlue
  calc
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card)
        = ∑ x ∈ blueNeighborFinset C v,
            (if (redNeighborFinset C x).card = 5 then 1 else 0 : Nat) := by
          exact Finset.sum_congr rfl hterm
    _ = ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x).card = 5).card := by
      exact (Finset.card_filter
        (fun x => (redNeighborFinset C x).card = 5)
        (blueNeighborFinset C v)).symm

theorem blueNeighbor_degree_five_count_eq_twelve_add_redNeighbor_degree_five_count_of_redNeighborFinset_card_four
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x).card = 5).card =
      12 + ((redNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x).card = 5).card := by
  have hblue :=
    sum_red_cross_neighbors_eq_blueNeighbor_degree_five_count_of_redNeighborFinset_card_four
      C v hred4 hnoRed hnoBlue
  have hred :=
    sum_red_cross_neighbors_eq_twelve_add_degree_five_count_fin_eighteen
      C v hred4 hnoRed hnoBlue
  exact hblue.symm.trans hred

theorem twelve_le_blueNeighbor_degree_five_count_of_redNeighborFinset_card_four
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    12 ≤ ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x).card = 5).card := by
  have h :=
    blueNeighbor_degree_five_count_eq_twelve_add_redNeighbor_degree_five_count_of_redNeighborFinset_card_four
      C v hred4 hnoRed hnoBlue
  omega

theorem redNeighbor_degree_five_count_le_one_of_redNeighborFinset_card_four
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x).card = 5).card ≤ 1 := by
  have h :=
    blueNeighbor_degree_five_count_eq_twelve_add_redNeighbor_degree_five_count_of_redNeighborFinset_card_four
      C v hred4 hnoRed hnoBlue
  have hsum :
      (redNeighborFinset C v).card + (blueNeighborFinset C v).card = 17 := by
    simpa using card_red_add_blue_neighborFinset C v
  have hblueCard : (blueNeighborFinset C v).card = 13 := by
    omega
  have hfilter_le :
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x).card = 5).card ≤ 13 := by
    have hle := Finset.card_le_card
      (Finset.filter_subset
        (fun x => (redNeighborFinset C x).card = 5)
        (blueNeighborFinset C v))
    omega
  omega

theorem degree_five_count_eq_twelve_add_two_mul_redNeighbor_degree_five_count_of_redNeighborFinset_card_four
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((Finset.univ.filter fun x : Fin 18 =>
      (redNeighborFinset C x).card = 5).card) =
      12 + 2 * ((redNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x).card = 5).card := by
  classical
  let deg5 : Fin 18 → Prop := fun x => (redNeighborFinset C x).card = 5
  have hvNot : ¬ deg5 v := by
    simp [deg5, hred4]
  have hsplit :
      (Finset.univ.filter deg5).card =
        ((redNeighborFinset C v).filter deg5).card +
        ((blueNeighborFinset C v).filter deg5).card :=
    filter_univ_card_eq_filter_red_add_filter_blue_of_not C v deg5 hvNot
  have hblue :
      ((blueNeighborFinset C v).filter deg5).card =
        12 + ((redNeighborFinset C v).filter deg5).card := by
    simpa [deg5] using
      blueNeighbor_degree_five_count_eq_twelve_add_redNeighbor_degree_five_count_of_redNeighborFinset_card_four
        C v hred4 hnoRed hnoBlue
  calc
    ((Finset.univ.filter fun x : Fin 18 =>
      (redNeighborFinset C x).card = 5).card)
        = (Finset.univ.filter deg5).card := by
          rfl
    _ = ((redNeighborFinset C v).filter deg5).card +
        ((blueNeighborFinset C v).filter deg5).card := hsplit
    _ = 12 + 2 * ((redNeighborFinset C v).filter deg5).card := by
      rw [hblue]
      omega
    _ = 12 + 2 * ((redNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x).card = 5).card := by
      rfl

theorem degree_five_count_eq_twelve_or_fourteen_of_redNeighborFinset_card_four
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((Finset.univ.filter fun x : Fin 18 =>
      (redNeighborFinset C x).card = 5).card) = 12 ∨
      ((Finset.univ.filter fun x : Fin 18 =>
        (redNeighborFinset C x).card = 5).card) = 14 := by
  let k := ((redNeighborFinset C v).filter fun x =>
    (redNeighborFinset C x).card = 5).card
  have hk : k ≤ 1 := by
    simpa [k] using
      redNeighbor_degree_five_count_le_one_of_redNeighborFinset_card_four
        C v hred4 hnoRed hnoBlue
  have hcount :
      ((Finset.univ.filter fun x : Fin 18 =>
        (redNeighborFinset C x).card = 5).card) = 12 + 2 * k := by
    simpa [k] using
      degree_five_count_eq_twelve_add_two_mul_redNeighbor_degree_five_count_of_redNeighborFinset_card_four
        C v hred4 hnoRed hnoBlue
  have hkCases : k = 0 ∨ k = 1 := by
    omega
  rcases hkCases with hk0 | hk1
  · left
    omega
  · right
    omega

theorem degree_four_count_eq_four_or_six_of_redNeighborFinset_card_four
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((Finset.univ.filter fun x : Fin 18 =>
      (redNeighborFinset C x).card = 4).card) = 4 ∨
      ((Finset.univ.filter fun x : Fin 18 =>
        (redNeighborFinset C x).card = 4).card) = 6 := by
  have hpartition :=
    degree_four_count_add_degree_five_count_eq_eighteen_fin_eighteen
      C hnoRed hnoBlue
  have hcount5 :=
    degree_five_count_eq_twelve_or_fourteen_of_redNeighborFinset_card_four
      C v hred4 hnoRed hnoBlue
  rcases hcount5 with h12 | h14
  · right
    omega
  · left
    omega

theorem filter_red_degree_four_add_filter_red_degree_five_card_eq_fin_eighteen
    (C : TwoColoring (Fin 18)) (s : Finset (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((s.filter fun v : Fin 18 => (redNeighborFinset C v).card = 4).card) +
      ((s.filter fun v : Fin 18 => (redNeighborFinset C v).card = 5).card) =
        s.card := by
  classical
  let deg4 : Fin 18 → Prop := fun v => (redNeighborFinset C v).card = 4
  let deg5 : Fin 18 → Prop := fun v => (redNeighborFinset C v).card = 5
  have hnot :
      (s.filter fun v : Fin 18 => ¬ deg4 v) = s.filter deg5 := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_filter] at hv
      rw [Finset.mem_filter]
      rcases hv with ⟨hvs, hvnot4⟩
      refine ⟨hvs, ?_⟩
      rcases redNeighborFinset_card_eq_four_or_five_of_no_red_triangle_no_blue_six
          C hnoRed hnoBlue v with h4 | h5
      · exact False.elim (hvnot4 (by simpa [deg4] using h4))
      · simpa [deg5] using h5
    · intro hv
      rw [Finset.mem_filter] at hv
      rw [Finset.mem_filter]
      rcases hv with ⟨hvs, hv5⟩
      refine ⟨hvs, ?_⟩
      intro hv4
      have h4 : (redNeighborFinset C v).card = 4 := by
        simpa [deg4] using hv4
      have h5 : (redNeighborFinset C v).card = 5 := by
        simpa [deg5] using hv5
      omega
  have h :=
    Finset.card_filter_add_card_filter_not
      (s := s) deg4
  rw [hnot] at h
  simpa [deg4, deg5] using h

theorem three_le_redNeighbor_degree_four_count_of_redNeighborFinset_card_four
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    3 ≤ ((redNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x).card = 4).card := by
  have hpartition :=
    filter_red_degree_four_add_filter_red_degree_five_card_eq_fin_eighteen
      C (redNeighborFinset C v) hnoRed hnoBlue
  have hfive :=
    redNeighbor_degree_five_count_le_one_of_redNeighborFinset_card_four
      C v hred4 hnoRed hnoBlue
  omega

theorem blueNeighbor_degree_four_count_le_one_of_redNeighborFinset_card_four
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x).card = 4).card ≤ 1 := by
  have hpartition :=
    filter_red_degree_four_add_filter_red_degree_five_card_eq_fin_eighteen
      C (blueNeighborFinset C v) hnoRed hnoBlue
  have hfive :=
    twelve_le_blueNeighbor_degree_five_count_of_redNeighborFinset_card_four
      C v hred4 hnoRed hnoBlue
  have hsum :
      (redNeighborFinset C v).card + (blueNeighborFinset C v).card = 17 := by
    simpa using card_red_add_blue_neighborFinset C v
  have hblueCard : (blueNeighborFinset C v).card = 13 := by
    omega
  omega

theorem redNeighbor_degree_four_count_le_two_of_mem_redNeighborFinset_card_four
    (C : TwoColoring (Fin 18)) (v u : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (huRed : u ∈ redNeighborFinset C v) :
    ((redNeighborFinset C u).filter fun x =>
      (redNeighborFinset C x).card = 4).card ≤ 2 := by
  classical
  let deg4 : Fin 18 → Prop := fun x => (redNeighborFinset C x).card = 4
  let S := (redNeighborFinset C u).filter deg4
  let T := insert v ((blueNeighborFinset C v).filter deg4)
  have hsubset : S ⊆ T := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rcases hy with ⟨hyRedU, hyDeg4⟩
    by_cases hyv : y = v
    · subst y
      simp [T]
    · have huneY : u ≠ y := by
        have hyAdj : (colorGraph C TwoColor.red).Adj u y := by
          simpa using (mem_redNeighborFinset.mp hyRedU)
        exact hyAdj.ne
      have hyNotRedV : y ∉ redNeighborFinset C v := by
        intro hyRedV
        have hblueClique := redNeighborFinset_blueClique_of_no_red_triangle C hnoRed v
        have hyBlueAdj : (colorGraph C TwoColor.blue).Adj u y := by
          exact hblueClique.isClique huRed hyRedV huneY
        have hyBlueU : y ∈ blueNeighborFinset C u := by
          rw [mem_blueNeighborFinset]
          simpa using hyBlueAdj
        exact (Finset.disjoint_left.mp
          (redNeighborFinset_disjoint_blueNeighborFinset C u))
          hyRedU hyBlueU
      have hvne : v ≠ y := by
        intro hvy
        exact hyv hvy.symm
      rcases top_twoColoring_mem_red_or_blue_neighborSet C hvne with hyRedV | hyBlueV
      · exact False.elim (hyNotRedV (mem_redNeighborFinset.mpr hyRedV))
      · rw [Finset.mem_insert]
        right
        exact Finset.mem_filter.mpr ⟨mem_blueNeighborFinset.mpr hyBlueV, hyDeg4⟩
  have hSleT : S.card ≤ T.card := Finset.card_le_card hsubset
  have hblue4 :
      ((blueNeighborFinset C v).filter deg4).card ≤ 1 := by
    simpa [deg4] using
      blueNeighbor_degree_four_count_le_one_of_redNeighborFinset_card_four
        C v hred4 hnoRed hnoBlue
  have hTle : T.card ≤ ((blueNeighborFinset C v).filter deg4).card + 1 := by
    exact Finset.card_insert_le v ((blueNeighborFinset C v).filter deg4)
  have hS :
      ((redNeighborFinset C u).filter fun x =>
        (redNeighborFinset C x).card = 4).card = S.card := by
    rfl
  omega

theorem not_exists_redNeighborFinset_card_four_fin_eighteen
    (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ¬ ∃ v : Fin 18, (redNeighborFinset C v).card = 4 := by
  rintro ⟨v, hred4⟩
  let deg4 : Fin 18 → Prop := fun x => (redNeighborFinset C x).card = 4
  have hvLower :
      3 ≤ ((redNeighborFinset C v).filter deg4).card := by
    simpa [deg4] using
      three_le_redNeighbor_degree_four_count_of_redNeighborFinset_card_four
        C v hred4 hnoRed hnoBlue
  have hvNonempty : ((redNeighborFinset C v).filter deg4).Nonempty := by
    exact Finset.card_pos.mp (by omega)
  rcases hvNonempty with ⟨u, hu⟩
  rw [Finset.mem_filter] at hu
  rcases hu with ⟨huRed, huDeg4⟩
  have huLower :
      3 ≤ ((redNeighborFinset C u).filter fun x =>
        (redNeighborFinset C x).card = 4).card := by
    exact three_le_redNeighbor_degree_four_count_of_redNeighborFinset_card_four
      C u (by simpa [deg4] using huDeg4) hnoRed hnoBlue
  have huUpper :
      ((redNeighborFinset C u).filter fun x =>
        (redNeighborFinset C x).card = 4).card ≤ 2 :=
    redNeighbor_degree_four_count_le_two_of_mem_redNeighborFinset_card_four
      C v u hred4 hnoRed hnoBlue huRed
  omega

theorem redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
    (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (v : Fin 18) :
    (redNeighborFinset C v).card = 5 := by
  rcases redNeighborFinset_card_eq_four_or_five_of_no_red_triangle_no_blue_six
      C hnoRed hnoBlue v with h4 | h5
  · exact False.elim
      (not_exists_redNeighborFinset_card_four_fin_eighteen
        C hnoRed hnoBlue ⟨v, h4⟩)
  · exact h5

theorem blueNeighborFinset_card_eq_twelve_of_no_red_triangle_no_blue_six
    (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (v : Fin 18) :
    (blueNeighborFinset C v).card = 12 := by
  have hred := redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
    C hnoRed hnoBlue v
  have hsum :
      (redNeighborFinset C v).card + (blueNeighborFinset C v).card = 17 := by
    simpa using card_red_add_blue_neighborFinset C v
  omega

end FiniteRamsey
