import FiniteRamsey.Ramsey36.DegreeBounds

/-!
# Ramsey R(3,6): cross-neighbor counting

Reusable cross-neighbor counts and derived degree-count parity facts used by
the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

theorem exists_redNeighbor_in_redNeighborFinset_of_blueNeighbor_of_redNeighborFinset_card_five
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {x : V} (hxBlue : x ∈ blueNeighborFinset C v) :
    ∃ y ∈ redNeighborFinset C v, y ∈ redNeighborFinset C x := by
  by_contra hnone
  have hnotRed : x ∉ redNeighborFinset C v := by
    intro hxRed
    exact (Finset.disjoint_left.mp
      (redNeighborFinset_disjoint_blueNeighborFinset C v)) hxRed hxBlue
  have hneighbor :
      (redNeighborFinset C v : Set V) ⊆ colorNeighborSet C TwoColor.blue x := by
    intro y hy
    have hxy : x ≠ y := by
      intro hxy
      exact hnotRed (by simpa [hxy] using hy)
    rcases top_twoColoring_mem_red_or_blue_neighborSet C hxy with hred | hblue
    · have hyRedX : y ∈ redNeighborFinset C x := by
        simpa using hred
      exact False.elim (hnone ⟨y, by simpa using hy, hyRedX⟩)
    · exact hblue
  have hblueClique :
      BlueClique C ((redNeighborFinset C v).card + 1)
        (insert x (redNeighborFinset C v)) :=
    monochromaticClique_insert_of_subset_colorNeighbor
      (redNeighborFinset_blueClique_of_no_red_triangle C hnoRed v)
      hneighbor
  exact hnoBlue ⟨insert x (redNeighborFinset C v), by
    simpa [hcard] using hblueClique⟩

theorem redNeighborFinset_inter_redNeighborFinset_card_pos_of_blueNeighbor_of_redNeighborFinset_card_five
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {x : V} (hxBlue : x ∈ blueNeighborFinset C v) :
    0 < (redNeighborFinset C x ∩ redNeighborFinset C v).card := by
  rcases exists_redNeighbor_in_redNeighborFinset_of_blueNeighbor_of_redNeighborFinset_card_five
      C v hcard hnoRed hnoBlue hxBlue with ⟨y, hyv, hyx⟩
  exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hyx, hyv⟩⟩

theorem blueNeighborFinset_card_le_sum_red_cross_neighbors_of_redNeighborFinset_card_five
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (blueNeighborFinset C v).card ≤
      ∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun x hx =>
    redNeighborFinset_inter_redNeighborFinset_card_pos_of_blueNeighbor_of_redNeighborFinset_card_five
      C v hcard hnoRed hnoBlue hx

theorem twelve_le_sum_red_cross_neighbors_fin_eighteen_of_redNeighborFinset_card_five
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    12 ≤ ∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card := by
  have hsum :
      (redNeighborFinset C v).card + (blueNeighborFinset C v).card = 17 := by
    simpa using card_red_add_blue_neighborFinset C v
  have hblueCard : (blueNeighborFinset C v).card = 12 := by
    omega
  have hle :=
    blueNeighborFinset_card_le_sum_red_cross_neighbors_of_redNeighborFinset_card_five
      C v hcard hnoRed hnoBlue
  omega

theorem red_cross_neighbors_filter_eq_erase_of_no_red_triangle
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V)
    (hnoRed : ¬ HasRedClique C 3)
    {y : V} (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
        y ∈ redNeighborFinset C x) =
      (redNeighborFinset C y).erase v := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hxBlue, hyx⟩
    have hxyRed : (colorGraph C TwoColor.red).Adj x y := by
      simpa using (mem_redNeighborFinset.mp hyx)
    have hxIn : x ∈ redNeighborFinset C y :=
      mem_redNeighborFinset.mpr (by simpa using hxyRed.symm)
    have hxne : x ≠ v := by
      have hxBlueAdj : (colorGraph C TwoColor.blue).Adj v x := by
        simpa using (mem_blueNeighborFinset.mp hxBlue)
      exact hxBlueAdj.ne.symm
    exact Finset.mem_erase.mpr ⟨hxne, hxIn⟩
  · intro hx
    rw [Finset.mem_erase] at hx
    rcases hx with ⟨hxne, hxyRedMem⟩
    have hxyRed : (colorGraph C TwoColor.red).Adj y x := by
      simpa using (mem_redNeighborFinset.mp hxyRedMem)
    have hyxMem : y ∈ redNeighborFinset C x :=
      mem_redNeighborFinset.mpr (by simpa using hxyRed.symm)
    have hyRedV : y ∈ colorNeighborSet C TwoColor.red v := by
      simpa using (mem_redNeighborFinset.mp hyv)
    have hxBlue : x ∈ blueNeighborFinset C v := by
      rcases top_twoColoring_mem_red_or_blue_neighborSet C hxne.symm with hred | hblue
      · have hxRedV : (colorGraph C TwoColor.red).Adj v x := by
          simpa using hred
        have htri : (colorGraph C TwoColor.red).IsNClique 3 {v, y, x} := by
          rw [SimpleGraph.is3Clique_triple_iff]
          exact ⟨by simpa using hyRedV, hxRedV, hxyRed⟩
        exact False.elim (hnoRed ⟨{v, y, x}, htri⟩)
      · exact mem_blueNeighborFinset.mpr hblue
    exact Finset.mem_filter.mpr ⟨hxBlue, hyxMem⟩

theorem red_cross_neighbors_card_eq_redNeighborFinset_card_sub_one_of_no_red_triangle
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V)
    (hnoRed : ¬ HasRedClique C 3)
    {y : V} (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
        y ∈ redNeighborFinset C x).card =
      (redNeighborFinset C y).card - 1 := by
  rw [red_cross_neighbors_filter_eq_erase_of_no_red_triangle C v hnoRed hyv]
  have hyRedV : y ∈ colorNeighborSet C TwoColor.red v := by
    simpa using (mem_redNeighborFinset.mp hyv)
  have hvIn : v ∈ redNeighborFinset C y := by
    have hadj : (colorGraph C TwoColor.red).Adj v y := by
      simpa using hyRedV
    exact mem_redNeighborFinset.mpr (by simpa using hadj.symm)
  exact Finset.card_erase_of_mem hvIn

theorem sum_red_cross_neighbors_le_twenty_fin_eighteen_of_redNeighborFinset_card_five
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card) ≤ 20 := by
  have hcap : ∀ y ∈ redNeighborFinset C v,
      ((blueNeighborFinset C v).filter fun x =>
        y ∈ redNeighborFinset C x).card ≤ 4 := by
    intro y hyv
    have hyDegOr :=
      redNeighborFinset_card_eq_four_or_five_of_no_red_triangle_no_blue_six
        C hnoRed hnoBlue y
    have hyLe : (redNeighborFinset C y).card ≤ 5 := by
      rcases hyDegOr with h4 | h5 <;> omega
    have hyRedV : y ∈ colorNeighborSet C TwoColor.red v := by
      simpa using (mem_redNeighborFinset.mp hyv)
    have hvIn : v ∈ redNeighborFinset C y := by
      have hadj : (colorGraph C TwoColor.red).Adj v y := by
        simpa using hyRedV
      exact mem_redNeighborFinset.mpr (by simpa using hadj.symm)
    have hsubset :
        ((blueNeighborFinset C v).filter fun x =>
          y ∈ redNeighborFinset C x) ⊆
          (redNeighborFinset C y).erase v := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨hxBlue, hyx⟩
      have hxyRed : (colorGraph C TwoColor.red).Adj x y := by
        simpa using (mem_redNeighborFinset.mp hyx)
      have hxIn : x ∈ redNeighborFinset C y :=
        mem_redNeighborFinset.mpr (by simpa using hxyRed.symm)
      have hxne : x ≠ v := by
        have hxBlueAdj : (colorGraph C TwoColor.blue).Adj v x := by
          simpa using (mem_blueNeighborFinset.mp hxBlue)
        exact hxBlueAdj.ne.symm
      exact Finset.mem_erase.mpr ⟨hxne, hxIn⟩
    have hfilterLe :
        ((blueNeighborFinset C v).filter fun x =>
          y ∈ redNeighborFinset C x).card ≤
          ((redNeighborFinset C y).erase v).card :=
      Finset.card_le_card hsubset
    have herase :
        ((redNeighborFinset C y).erase v).card =
          (redNeighborFinset C y).card - 1 := by
      exact Finset.card_erase_of_mem hvIn
    omega
  have hle := sum_card_inter_le_indexed
    (redNeighborFinset C v)
    (blueNeighborFinset C v)
    (fun x => redNeighborFinset C x) 4 hcap
  rw [hcard] at hle
  simpa [Finset.inter_comm] using hle

theorem three_le_red_cross_neighbors_from_red_neighbor_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {y : Fin 18} (hyv : y ∈ redNeighborFinset C v) :
    3 ≤ ((blueNeighborFinset C v).filter fun x =>
        y ∈ redNeighborFinset C x).card := by
  have hyDegOr :=
    redNeighborFinset_card_eq_four_or_five_of_no_red_triangle_no_blue_six
      C hnoRed hnoBlue y
  have hyGe : 4 ≤ (redNeighborFinset C y).card := by
    rcases hyDegOr with h4 | h5 <;> omega
  have hyRedV : y ∈ colorNeighborSet C TwoColor.red v := by
    simpa using (mem_redNeighborFinset.mp hyv)
  have hvIn : v ∈ redNeighborFinset C y := by
    have hadj : (colorGraph C TwoColor.red).Adj v y := by
      simpa using hyRedV
    exact mem_redNeighborFinset.mpr (by simpa using hadj.symm)
  have hsubset :
      (redNeighborFinset C y).erase v ⊆
        ((blueNeighborFinset C v).filter fun x =>
          y ∈ redNeighborFinset C x) := by
    intro x hx
    rw [Finset.mem_erase] at hx
    rcases hx with ⟨hxne, hxyRedMem⟩
    have hxyRed : (colorGraph C TwoColor.red).Adj y x := by
      simpa using (mem_redNeighborFinset.mp hxyRedMem)
    have hyxMem : y ∈ redNeighborFinset C x :=
      mem_redNeighborFinset.mpr (by simpa using hxyRed.symm)
    have hxBlue : x ∈ blueNeighborFinset C v := by
      rcases top_twoColoring_mem_red_or_blue_neighborSet C hxne.symm with hred | hblue
      · have hxRedV : (colorGraph C TwoColor.red).Adj v x := by
          simpa using hred
        have htri : (colorGraph C TwoColor.red).IsNClique 3 {v, y, x} := by
          rw [SimpleGraph.is3Clique_triple_iff]
          exact ⟨by simpa using hyRedV, hxRedV, hxyRed⟩
        exact False.elim (hnoRed ⟨{v, y, x}, htri⟩)
      · exact mem_blueNeighborFinset.mpr hblue
    exact Finset.mem_filter.mpr ⟨hxBlue, hyxMem⟩
  have herase :
      ((redNeighborFinset C y).erase v).card =
        (redNeighborFinset C y).card - 1 := by
    exact Finset.card_erase_of_mem hvIn
  have hle := Finset.card_le_card hsubset
  omega

theorem fifteen_le_sum_red_cross_neighbors_fin_eighteen_of_redNeighborFinset_card_five
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    15 ≤ ∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card := by
  have hlower : ∀ y ∈ redNeighborFinset C v,
      3 ≤ ((blueNeighborFinset C v).filter fun x =>
        y ∈ redNeighborFinset C x).card := by
    intro y hyv
    exact three_le_red_cross_neighbors_from_red_neighbor_fin_eighteen
      C v hnoRed hnoBlue hyv
  have hle := le_sum_card_inter_indexed
    (redNeighborFinset C v)
    (blueNeighborFinset C v)
    (fun x => redNeighborFinset C x) 3 hlower
  rw [hcard] at hle
  simpa [Finset.inter_comm] using hle

theorem sum_red_cross_neighbors_eq_three_mul_redNeighbor_card_add_degree_five_count_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card) =
      (redNeighborFinset C v).card * 3 +
        ((redNeighborFinset C v).filter fun y =>
          (redNeighborFinset C y).card = 5).card := by
  classical
  let A := redNeighborFinset C v
  let B := blueNeighborFinset C v
  let deg5 : Fin 18 → Prop := fun y => (redNeighborFinset C y).card = 5
  have hswap :
      (∑ x ∈ B, (redNeighborFinset C x ∩ A).card) =
        ∑ y ∈ A, (B.filter fun x => y ∈ redNeighborFinset C x).card := by
    have h := sum_card_inter_eq_sum_filter_card_indexed
      A B (fun x => redNeighborFinset C x)
    simpa [Finset.inter_comm] using h
  have hterm : ∀ y ∈ A,
      (B.filter fun x => y ∈ redNeighborFinset C x).card =
        3 + (if deg5 y then 1 else 0 : Nat) := by
    intro y hyv
    have hcross :=
      red_cross_neighbors_card_eq_redNeighborFinset_card_sub_one_of_no_red_triangle
        C v hnoRed (by simpa [A] using hyv)
    have hyDegOr :=
      redNeighborFinset_card_eq_four_or_five_of_no_red_triangle_no_blue_six
        C hnoRed hnoBlue y
    by_cases h5 : deg5 y
    · rw [hcross]
      simp [deg5, h5]
    · rw [hcross]
      have h4 : (redNeighborFinset C y).card = 4 := by
        rcases hyDegOr with h4 | h5card
        · exact h4
        · exact False.elim (h5 h5card)
      simp [deg5, h5, h4]
  have hsumTerm :
      (∑ y ∈ A, (B.filter fun x => y ∈ redNeighborFinset C x).card) =
        ∑ y ∈ A, (3 + (if deg5 y then 1 else 0 : Nat)) := by
    refine Finset.sum_congr rfl ?_
    intro y hyv
    exact hterm y hyv
  have hsplit :
      (∑ y ∈ A, (3 + (if deg5 y then 1 else 0 : Nat))) =
        A.card * 3 + (A.filter deg5).card := by
    rw [Finset.sum_add_distrib]
    have hconst : (∑ _ ∈ A, (3 : Nat)) = A.card * 3 := by
      simp [Finset.sum_const]
    have hindicator :
        (∑ y ∈ A, (if deg5 y then 1 else 0 : Nat)) = (A.filter deg5).card := by
      rw [Finset.card_eq_sum_ones]
      simp_rw [Finset.sum_filter]
    rw [hconst, hindicator]
  calc
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card)
        = ∑ y ∈ A, (B.filter fun x => y ∈ redNeighborFinset C x).card := by
          simpa [A, B] using hswap
    _ = ∑ y ∈ A, (3 + (if deg5 y then 1 else 0 : Nat)) := hsumTerm
    _ = A.card * 3 + (A.filter deg5).card := hsplit
    _ = (redNeighborFinset C v).card * 3 +
        ((redNeighborFinset C v).filter fun y =>
          (redNeighborFinset C y).card = 5).card := by
      simp [A, deg5]

theorem sum_red_cross_neighbors_eq_twelve_add_degree_five_count_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hcard : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card) =
      12 + ((redNeighborFinset C v).filter fun y =>
        (redNeighborFinset C y).card = 5).card := by
  have h :=
    sum_red_cross_neighbors_eq_three_mul_redNeighbor_card_add_degree_five_count_fin_eighteen
      C v hnoRed hnoBlue
  rw [hcard] at h
  simpa using h

theorem sum_red_cross_neighbors_eq_fifteen_add_degree_five_count_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card) =
      15 + ((redNeighborFinset C v).filter fun y =>
        (redNeighborFinset C y).card = 5).card := by
  have h :=
    sum_red_cross_neighbors_eq_three_mul_redNeighbor_card_add_degree_five_count_fin_eighteen
      C v hnoRed hnoBlue
  rw [hcard] at h
  simpa using h

theorem sum_red_degrees_eq_ninety_sub_degree_four_count_fin_eighteen
    (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ v : Fin 18, (colorGraph C TwoColor.red).degree v) =
      90 - ((Finset.univ.filter fun v : Fin 18 =>
        (redNeighborFinset C v).card = 4).card) := by
  classical
  let deg4 : Fin 18 → Prop := fun v => (redNeighborFinset C v).card = 4
  have hterm : ∀ v : Fin 18,
      (colorGraph C TwoColor.red).degree v =
        (4 + if deg4 v then 0 else 1 : Nat) := by
    intro v
    have hv := redNeighborFinset_card_eq_four_or_five_of_no_red_triangle_no_blue_six
      C hnoRed hnoBlue v
    have hdeg := redNeighborFinset_card_eq_degree C v
    by_cases h4 : deg4 v
    · have hcard : (redNeighborFinset C v).card = 4 := h4
      simpa [deg4, h4] using (hdeg.symm.trans hcard)
    · have hcard : (redNeighborFinset C v).card = 5 := by
        rcases hv with hv4 | hv5
        · exact False.elim (h4 hv4)
        · exact hv5
      simpa [deg4, h4] using (hdeg.symm.trans hcard)
  calc
    (∑ v : Fin 18, (colorGraph C TwoColor.red).degree v)
        = ∑ v : Fin 18, (4 + if deg4 v then 0 else 1 : Nat) := by
          simp [hterm]
    _ = 90 - ((Finset.univ.filter fun v : Fin 18 =>
        (redNeighborFinset C v).card = 4).card) := by
      rw [Finset.sum_add_distrib]
      have hnot :
          (∑ v : Fin 18, (if deg4 v then 0 else 1 : Nat)) =
            (Finset.univ.filter fun v : Fin 18 => ¬ deg4 v).card := by
        rw [Finset.card_filter]
        simp
      have hpart :=
        Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 18))) deg4
      have hconst : (∑ _ : Fin 18, (4 : Nat)) = 72 := by
        simp
      rw [hnot, hconst]
      simp [deg4] at hpart ⊢
      omega

theorem twice_red_edgeFinset_card_eq_ninety_sub_degree_four_count_fin_eighteen
    (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    2 * (colorGraph C TwoColor.red).edgeFinset.card =
      90 - ((Finset.univ.filter fun v : Fin 18 =>
        (redNeighborFinset C v).card = 4).card) := by
  have hsum := sum_red_degrees_eq_ninety_sub_degree_four_count_fin_eighteen
    C hnoRed hnoBlue
  have hhand := (colorGraph C TwoColor.red).sum_degrees_eq_twice_card_edges
  rw [hsum] at hhand
  exact hhand.symm

theorem degree_four_count_even_fin_eighteen_of_no_red_triangle_no_blue_six
    (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    Even ((Finset.univ.filter fun v : Fin 18 =>
      (redNeighborFinset C v).card = 4).card) := by
  rw [even_iff_exists_two_mul]
  let count4 := (Finset.univ.filter fun v : Fin 18 =>
    (redNeighborFinset C v).card = 4).card
  let edgeCount := (colorGraph C TwoColor.red).edgeFinset.card
  have htwice :
      2 * edgeCount = 90 - count4 := by
    simpa [count4, edgeCount] using
      twice_red_edgeFinset_card_eq_ninety_sub_degree_four_count_fin_eighteen
        C hnoRed hnoBlue
  have hcount4_le : count4 ≤ 18 := by
    have h := Finset.card_le_univ
      (Finset.univ.filter fun v : Fin 18 => (redNeighborFinset C v).card = 4)
    simpa [count4] using h
  refine ⟨45 - edgeCount, ?_⟩
  omega

theorem degree_four_count_add_degree_five_count_eq_eighteen_fin_eighteen
    (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((Finset.univ.filter fun v : Fin 18 =>
      (redNeighborFinset C v).card = 4).card) +
    ((Finset.univ.filter fun v : Fin 18 =>
      (redNeighborFinset C v).card = 5).card) = 18 := by
  classical
  let deg4 : Fin 18 → Prop := fun v => (redNeighborFinset C v).card = 4
  let deg5 : Fin 18 → Prop := fun v => (redNeighborFinset C v).card = 5
  have hnot_eq :
      (Finset.univ.filter fun v : Fin 18 => ¬ deg4 v) =
        (Finset.univ.filter deg5) := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_filter] at hv
      rcases hv with ⟨huniv, hvnot4⟩
      rw [Finset.mem_filter]
      have hdeg :=
        redNeighborFinset_card_eq_four_or_five_of_no_red_triangle_no_blue_six
          C hnoRed hnoBlue v
      rcases hdeg with h4 | h5
      · exact False.elim (hvnot4 (by simpa [deg4] using h4))
      · exact ⟨huniv, by simpa [deg5] using h5⟩
    · intro hv
      rw [Finset.mem_filter] at hv
      rcases hv with ⟨huniv, hv5⟩
      rw [Finset.mem_filter]
      refine ⟨huniv, ?_⟩
      intro hv4
      have h4 : (redNeighborFinset C v).card = 4 := by
        simpa [deg4] using hv4
      have h5 : (redNeighborFinset C v).card = 5 := by
        simpa [deg5] using hv5
      omega
  have hpart :=
    Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 18))) deg4
  rw [hnot_eq] at hpart
  simpa [deg4, deg5] using hpart

theorem degree_five_count_even_fin_eighteen_of_no_red_triangle_no_blue_six
    (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    Even ((Finset.univ.filter fun v : Fin 18 =>
      (redNeighborFinset C v).card = 5).card) := by
  rw [even_iff_exists_two_mul]
  let count4 := (Finset.univ.filter fun v : Fin 18 =>
    (redNeighborFinset C v).card = 4).card
  let count5 := (Finset.univ.filter fun v : Fin 18 =>
    (redNeighborFinset C v).card = 5).card
  have hpartition : count4 + count5 = 18 := by
    simpa [count4, count5] using
      degree_four_count_add_degree_five_count_eq_eighteen_fin_eighteen
        C hnoRed hnoBlue
  have hcount4Even : Even count4 := by
    simpa [count4] using
      degree_four_count_even_fin_eighteen_of_no_red_triangle_no_blue_six
        C hnoRed hnoBlue
  rw [even_iff_exists_two_mul] at hcount4Even
  rcases hcount4Even with ⟨k, hk⟩
  refine ⟨9 - k, ?_⟩
  omega

end FiniteRamsey
