import FiniteRamsey.Ramsey36.PairLabels

/-!
# Ramsey R(3,6): missing-pair degree structure

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

theorem missingCrossTwoPairLabelFinset_not_mem_of_crossTwoPairLabel_degree_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v)
    (hdegree :
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4)
    {p : Finset (Fin 18)}
    (hp : p ∈ missingCrossTwoPairLabelFinset C v) :
    y ∉ p := by
  classical
  intro hyp
  have hcrossSubset :
      (crossTwoPairLabelFinset C v).filter (fun p => y ∈ p) ⊆
        (redNeighborPairLabelFinset C v).filter (fun p => y ∈ p) := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨crossTwoPairLabelFinset_subset_redNeighborPairLabelFinset_fin_eighteen
      C v hq.1, hq.2⟩
  have hpairDegree :
      ((redNeighborPairLabelFinset C v).filter fun p => y ∈ p).card = 4 := by
    exact redNeighborPairLabelFinset_degree_eq_four_fin_eighteen
      C v y hnoRed hnoBlue hyv
  have hfilters :
      (crossTwoPairLabelFinset C v).filter (fun p => y ∈ p) =
        (redNeighborPairLabelFinset C v).filter (fun p => y ∈ p) := by
    exact Finset.eq_of_subset_of_card_le hcrossSubset (by
      rw [hdegree, hpairDegree])
  have hpInfo :=
    (mem_missingCrossTwoPairLabelFinset_iff_fin_eighteen C v).1 hp
  have hpPair : p ∈ redNeighborPairLabelFinset C v := by
    rw [redNeighborPairLabelFinset, Finset.mem_powersetCard]
    exact ⟨hpInfo.1, hpInfo.2.1⟩
  have hpPairFilter :
      p ∈ (redNeighborPairLabelFinset C v).filter fun p => y ∈ p :=
    Finset.mem_filter.mpr ⟨hpPair, hyp⟩
  have hpCrossFilter :
      p ∈ (crossTwoPairLabelFinset C v).filter fun p => y ∈ p := by
    rwa [hfilters]
  exact hpInfo.2.2 (Finset.mem_filter.mp hpCrossFilter).1

theorem missingCrossTwoPairLabelFinset_degree_eq_zero_of_crossTwoPairLabel_degree_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v)
    (hdegree :
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4) :
    ((missingCrossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 0 := by
  classical
  rw [Finset.card_eq_zero]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [Finset.mem_filter] at hp
  exact
    missingCrossTwoPairLabelFinset_not_mem_of_crossTwoPairLabel_degree_four_fin_eighteen
      C v y hnoRed hnoBlue hyv hdegree hp.1 hp.2

theorem missingCrossTwoPairLabelFinset_degree_eq_one_of_crossTwoPairLabel_degree_three_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v)
    (hdegree :
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3) :
    ((missingCrossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 1 := by
  classical
  let R := redNeighborPairLabelFinset C v
  let X := crossTwoPairLabelFinset C v
  have hfilterSubset : X.filter (fun p => y ∈ p) ⊆ R.filter (fun p => y ∈ p) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨crossTwoPairLabelFinset_subset_redNeighborPairLabelFinset_fin_eighteen
      C v hp.1, hp.2⟩
  have hmissingFilter :
      (missingCrossTwoPairLabelFinset C v).filter (fun p => y ∈ p) =
        R.filter (fun p => y ∈ p) \ X.filter (fun p => y ∈ p) := by
    ext p
    constructor
    · intro hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_sdiff]
      constructor
      · rw [Finset.mem_filter]
        rw [missingCrossTwoPairLabelFinset, Finset.mem_sdiff] at hp
        exact ⟨by simpa [R] using hp.1.1, hp.2⟩
      · intro hpX
        rw [Finset.mem_filter] at hpX
        rw [missingCrossTwoPairLabelFinset, Finset.mem_sdiff] at hp
        exact hp.1.2 (by simpa [X] using hpX.1)
    · intro hp
      rw [Finset.mem_sdiff] at hp
      rw [Finset.mem_filter]
      rw [Finset.mem_filter] at hp
      rcases hp with ⟨⟨hpR, hyp⟩, hpNotX⟩
      constructor
      · rw [missingCrossTwoPairLabelFinset, Finset.mem_sdiff]
        constructor
        · simpa [R] using hpR
        · intro hpX
          exact hpNotX (Finset.mem_filter.mpr ⟨by simpa [X] using hpX, hyp⟩)
      · exact hyp
  have hpairDegree :
      (R.filter fun p => y ∈ p).card = 4 := by
    simpa [R] using
      redNeighborPairLabelFinset_degree_eq_four_fin_eighteen
        C v y hnoRed hnoBlue hyv
  have hmissingCard :
      ((missingCrossTwoPairLabelFinset C v).filter fun p => y ∈ p).card =
        (R.filter (fun p => y ∈ p)).card -
          (X.filter (fun p => y ∈ p)).card := by
    rw [hmissingFilter]
    exact Finset.card_sdiff_of_subset hfilterSubset
  have hXdegree :
      (X.filter fun p => y ∈ p).card = 3 := by
    simpa [X] using hdegree
  rw [hmissingCard, hpairDegree]
  omega

theorem crossTwoPairLabelFinset_degree_eq_blueNeighbor_cross_two_count_at_redNeighbor_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card =
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card := by
  classical
  let A := redNeighborFinset C v
  let B2 := (blueNeighborFinset C v).filter fun x =>
    (redNeighborFinset C x ∩ A).card = 2
  let f : Fin 18 → Finset (Fin 18) := fun x => redNeighborFinset C x ∩ A
  have hinj :
      Set.InjOn f (B2 : Set (Fin 18)) := by
    intro x hx z hz hsame
    have hxB2 : x ∈ B2 := by
      simpa using hx
    have hzB2 : z ∈ B2 := by
      simpa using hz
    rw [Finset.mem_filter] at hxB2 hzB2
    exact
      blueNeighbor_cross_two_redNeighbor_pair_injective_fin_eighteen
        C v x z hnoRed hnoBlue hxB2.1 hzB2.1 (by simpa [A] using hxB2.2)
        (by simpa [f, A] using hsame)
  have hinjFilter :
      Set.InjOn f ((B2.filter fun x => y ∈ f x) : Set (Fin 18)) := by
    intro x hx z hz hsame
    have hxFilter : x ∈ B2.filter fun x => y ∈ f x := by
      simpa using hx
    have hzFilter : z ∈ B2.filter fun x => y ∈ f x := by
      simpa using hz
    exact hinj
      (by simpa using (Finset.mem_filter.mp hxFilter).1)
      (by simpa using (Finset.mem_filter.mp hzFilter).1)
      hsame
  have hdomain :
      B2.filter (fun x => y ∈ f x) =
        (blueNeighborFinset C v).filter fun x =>
          (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
            y ∈ redNeighborFinset C x := by
    ext x
    simp [B2, f, A, hyv, and_left_comm, and_assoc]
  calc
    ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card
        = ((B2.image f).filter fun p => y ∈ p).card := by
          simp [crossTwoPairLabelFinset, B2, f, A]
    _ = ((B2.filter fun x => y ∈ f x).image f).card := by
      rw [Finset.filter_image]
    _ = (B2.filter fun x => y ∈ f x).card := by
      exact Finset.card_image_of_injOn hinjFilter
    _ = ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card := by
      rw [hdomain]

theorem crossTwoPairLabelFinset_degree_eq_three_or_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3 ∨
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4 := by
  have hdegree :=
    crossTwoPairLabelFinset_degree_eq_blueNeighbor_cross_two_count_at_redNeighbor_fin_eighteen
      C v y hnoRed hnoBlue hyv
  have hcases :=
    blueNeighbor_cross_two_count_at_redNeighbor_eq_three_or_four_fin_eighteen
      C v y hnoRed hnoBlue hyv
  omega

theorem mem_missingCrossTwoPairLabelFinset_crossTwoPairLabel_degree_eq_three_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {p : Finset (Fin 18)} (hp : p ∈ missingCrossTwoPairLabelFinset C v)
    {y : Fin 18} (hy : y ∈ p) :
    ((crossTwoPairLabelFinset C v).filter fun q => y ∈ q).card = 3 := by
  classical
  have hpInfo :=
    (mem_missingCrossTwoPairLabelFinset_iff_fin_eighteen C v).1 hp
  have hyv : y ∈ redNeighborFinset C v := hpInfo.1 hy
  rcases
      crossTwoPairLabelFinset_degree_eq_three_or_four_fin_eighteen
        C v y hnoRed hnoBlue hyv with
    hthree | hfour
  · exact hthree
  · exact False.elim
      ((missingCrossTwoPairLabelFinset_not_mem_of_crossTwoPairLabel_degree_four_fin_eighteen
        C v y hnoRed hnoBlue hyv hfour hp) hy)

theorem mem_missingCrossTwoPairLabelFinset_subset_crossTwoPairLabel_degree_three_filter_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {p : Finset (Fin 18)}
    (hp : p ∈ missingCrossTwoPairLabelFinset C v) :
    p ⊆ (redNeighborFinset C v).filter fun y =>
      ((crossTwoPairLabelFinset C v).filter fun q => y ∈ q).card = 3 := by
  classical
  intro y hy
  have hpInfo :=
    (mem_missingCrossTwoPairLabelFinset_iff_fin_eighteen C v).1 hp
  rw [Finset.mem_filter]
  exact ⟨hpInfo.1 hy,
    mem_missingCrossTwoPairLabelFinset_crossTwoPairLabel_degree_eq_three_fin_eighteen
      C v hnoRed hnoBlue hp hy⟩

theorem redNeighbor_crossTwoPairLabelFinset_degree_four_count_eq_one_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun y =>
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4).card = 1 := by
  classical
  have hfilter :
      (redNeighborFinset C v).filter (fun y =>
        ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4) =
        (redNeighborFinset C v).filter fun y =>
          ((blueNeighborFinset C v).filter fun x =>
            (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
              y ∈ redNeighborFinset C x).card = 4 := by
    ext y
    constructor
    · intro hy
      rw [Finset.mem_filter] at hy ⊢
      rcases hy with ⟨hyv, hdeg⟩
      have hdegree :=
        crossTwoPairLabelFinset_degree_eq_blueNeighbor_cross_two_count_at_redNeighbor_fin_eighteen
          C v y hnoRed hnoBlue hyv
      exact ⟨hyv, by omega⟩
    · intro hy
      rw [Finset.mem_filter] at hy ⊢
      rcases hy with ⟨hyv, hcount⟩
      have hdegree :=
        crossTwoPairLabelFinset_degree_eq_blueNeighbor_cross_two_count_at_redNeighbor_fin_eighteen
          C v y hnoRed hnoBlue hyv
      exact ⟨hyv, by omega⟩
  rw [hfilter]
  exact redNeighbor_cross_two_count_four_count_eq_one_fin_eighteen
    C v hnoRed hnoBlue

theorem blueNeighbor_cross_two_count_four_iff_cross_one_count_zero_at_redNeighbor_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
        y ∈ redNeighborFinset C x).card = 4 ↔
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x).card = 0 := by
  constructor
  · intro htwo
    have hsplit :=
      blueNeighbor_cross_one_count_add_cross_two_count_at_redNeighbor_eq_four_fin_eighteen
        C v y hnoRed hnoBlue hyv
    omega
  · intro hone
    have hsplit :=
      blueNeighbor_cross_one_count_add_cross_two_count_at_redNeighbor_eq_four_fin_eighteen
        C v y hnoRed hnoBlue hyv
    omega

theorem blueNeighbor_cross_two_count_three_iff_cross_one_count_one_at_redNeighbor_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
        y ∈ redNeighborFinset C x).card = 3 ↔
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x).card = 1 := by
  constructor
  · intro htwo
    have hsplit :=
      blueNeighbor_cross_one_count_add_cross_two_count_at_redNeighbor_eq_four_fin_eighteen
        C v y hnoRed hnoBlue hyv
    omega
  · intro hone
    have hsplit :=
      blueNeighbor_cross_one_count_add_cross_two_count_at_redNeighbor_eq_four_fin_eighteen
        C v y hnoRed hnoBlue hyv
    omega

theorem redNeighbor_cross_two_count_four_filter_eq_cross_one_count_zero_filter_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (redNeighborFinset C v).filter (fun y =>
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card = 4) =
      (redNeighborFinset C v).filter (fun y =>
        ((blueNeighborFinset C v).filter fun x =>
          (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
            y ∈ redNeighborFinset C x).card = 0) := by
  ext y
  constructor
  · intro hy
    rw [Finset.mem_filter] at hy ⊢
    rcases hy with ⟨hyv, htwo⟩
    exact ⟨hyv,
      (blueNeighbor_cross_two_count_four_iff_cross_one_count_zero_at_redNeighbor_fin_eighteen
        C v y hnoRed hnoBlue hyv).1 htwo⟩
  · intro hy
    rw [Finset.mem_filter] at hy ⊢
    rcases hy with ⟨hyv, hone⟩
    exact ⟨hyv,
      (blueNeighbor_cross_two_count_four_iff_cross_one_count_zero_at_redNeighbor_fin_eighteen
        C v y hnoRed hnoBlue hyv).2 hone⟩

theorem redNeighbor_cross_two_count_three_filter_eq_cross_one_count_one_filter_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (redNeighborFinset C v).filter (fun y =>
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card = 3) =
      (redNeighborFinset C v).filter (fun y =>
        ((blueNeighborFinset C v).filter fun x =>
          (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
            y ∈ redNeighborFinset C x).card = 1) := by
  ext y
  constructor
  · intro hy
    rw [Finset.mem_filter] at hy ⊢
    rcases hy with ⟨hyv, htwo⟩
    exact ⟨hyv,
      (blueNeighbor_cross_two_count_three_iff_cross_one_count_one_at_redNeighbor_fin_eighteen
        C v y hnoRed hnoBlue hyv).1 htwo⟩
  · intro hy
    rw [Finset.mem_filter] at hy ⊢
    rcases hy with ⟨hyv, hone⟩
    exact ⟨hyv,
      (blueNeighbor_cross_two_count_three_iff_cross_one_count_one_at_redNeighbor_fin_eighteen
        C v y hnoRed hnoBlue hyv).2 hone⟩

theorem redNeighbor_crossTwoPairLabelFinset_degree_four_filter_eq_cross_one_count_zero_filter_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (redNeighborFinset C v).filter (fun y =>
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4) =
      (redNeighborFinset C v).filter (fun y =>
        ((blueNeighborFinset C v).filter fun x =>
          (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
            y ∈ redNeighborFinset C x).card = 0) := by
  classical
  trans (redNeighborFinset C v).filter (fun y =>
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card = 4)
  · ext y
    constructor
    · intro hy
      rw [Finset.mem_filter] at hy ⊢
      rcases hy with ⟨hyv, hdeg⟩
      have hdegree :=
        crossTwoPairLabelFinset_degree_eq_blueNeighbor_cross_two_count_at_redNeighbor_fin_eighteen
          C v y hnoRed hnoBlue hyv
      exact ⟨hyv, by omega⟩
    · intro hy
      rw [Finset.mem_filter] at hy ⊢
      rcases hy with ⟨hyv, hcount⟩
      have hdegree :=
        crossTwoPairLabelFinset_degree_eq_blueNeighbor_cross_two_count_at_redNeighbor_fin_eighteen
          C v y hnoRed hnoBlue hyv
      exact ⟨hyv, by omega⟩
  · exact
      redNeighbor_cross_two_count_four_filter_eq_cross_one_count_zero_filter_fin_eighteen
        C v hnoRed hnoBlue

theorem redNeighbor_crossTwoPairLabelFinset_degree_three_filter_eq_cross_one_count_one_filter_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (redNeighborFinset C v).filter (fun y =>
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3) =
      (redNeighborFinset C v).filter (fun y =>
        ((blueNeighborFinset C v).filter fun x =>
          (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
            y ∈ redNeighborFinset C x).card = 1) := by
  classical
  trans (redNeighborFinset C v).filter (fun y =>
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card = 3)
  · ext y
    constructor
    · intro hy
      rw [Finset.mem_filter] at hy ⊢
      rcases hy with ⟨hyv, hdeg⟩
      have hdegree :=
        crossTwoPairLabelFinset_degree_eq_blueNeighbor_cross_two_count_at_redNeighbor_fin_eighteen
          C v y hnoRed hnoBlue hyv
      exact ⟨hyv, by omega⟩
    · intro hy
      rw [Finset.mem_filter] at hy ⊢
      rcases hy with ⟨hyv, hcount⟩
      have hdegree :=
        crossTwoPairLabelFinset_degree_eq_blueNeighbor_cross_two_count_at_redNeighbor_fin_eighteen
          C v y hnoRed hnoBlue hyv
      exact ⟨hyv, by omega⟩
  · exact
      redNeighbor_cross_two_count_three_filter_eq_cross_one_count_one_filter_fin_eighteen
        C v hnoRed hnoBlue

theorem redNeighbor_crossTwoPairLabelFinset_degree_three_count_eq_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun y =>
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3).card = 4 := by
  rw [
    redNeighbor_crossTwoPairLabelFinset_degree_three_filter_eq_cross_one_count_one_filter_fin_eighteen
      C v hnoRed hnoBlue]
  exact redNeighbor_cross_one_count_one_count_eq_four_fin_eighteen
    C v hnoRed hnoBlue

theorem redNeighbor_crossTwoPairLabelFinset_degree_three_filter_eq_missingCrossTwoPairLabel_degree_one_filter_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (redNeighborFinset C v).filter (fun y =>
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3) =
      (redNeighborFinset C v).filter (fun y =>
        ((missingCrossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 1) := by
  classical
  ext y
  constructor
  · intro hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1,
      missingCrossTwoPairLabelFinset_degree_eq_one_of_crossTwoPairLabel_degree_three_fin_eighteen
        C v y hnoRed hnoBlue hy.1 hy.2⟩
  · intro hy
    rw [Finset.mem_filter] at hy ⊢
    rcases hy with ⟨hyv, hmissing⟩
    rcases crossTwoPairLabelFinset_degree_eq_three_or_four_fin_eighteen
        C v y hnoRed hnoBlue hyv with
      hthree | hfour
    · exact ⟨hyv, hthree⟩
    · have hzero :=
        missingCrossTwoPairLabelFinset_degree_eq_zero_of_crossTwoPairLabel_degree_four_fin_eighteen
          C v y hnoRed hnoBlue hyv hfour
      exact False.elim (by omega)

theorem redNeighbor_missingCrossTwoPairLabelFinset_degree_one_count_eq_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun y =>
      ((missingCrossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 1).card = 4 := by
  rw [
    ← redNeighbor_crossTwoPairLabelFinset_degree_three_filter_eq_missingCrossTwoPairLabel_degree_one_filter_fin_eighteen
      C v hnoRed hnoBlue]
  exact redNeighbor_crossTwoPairLabelFinset_degree_three_count_eq_four_fin_eighteen
    C v hnoRed hnoBlue

theorem exists_missingCrossTwoPairLabelFinset_mem_of_crossTwoPairLabel_degree_three_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v)
    (hdegree :
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3) :
    ∃ p ∈ missingCrossTwoPairLabelFinset C v, y ∈ p := by
  classical
  have hmissing :=
    missingCrossTwoPairLabelFinset_degree_eq_one_of_crossTwoPairLabel_degree_three_fin_eighteen
      C v y hnoRed hnoBlue hyv hdegree
  have hpos :
      0 < ((missingCrossTwoPairLabelFinset C v).filter fun p => y ∈ p).card := by
    omega
  rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
  rw [Finset.mem_filter] at hp
  exact ⟨p, hp.1, hp.2⟩

theorem missingCrossTwoPairLabelFinset_unique_at_crossTwoPairLabel_degree_three_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v)
    (hdegree :
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3)
    {p q : Finset (Fin 18)}
    (hp : p ∈ missingCrossTwoPairLabelFinset C v)
    (hq : q ∈ missingCrossTwoPairLabelFinset C v)
    (hyp : y ∈ p)
    (hyq : y ∈ q) :
    p = q := by
  classical
  have hmissing :=
    missingCrossTwoPairLabelFinset_degree_eq_one_of_crossTwoPairLabel_degree_three_fin_eighteen
      C v y hnoRed hnoBlue hyv hdegree
  have hpFilter :
      p ∈ (missingCrossTwoPairLabelFinset C v).filter fun p => y ∈ p :=
    Finset.mem_filter.mpr ⟨hp, hyp⟩
  have hqFilter :
      q ∈ (missingCrossTwoPairLabelFinset C v).filter fun p => y ∈ p :=
    Finset.mem_filter.mpr ⟨hq, hyq⟩
  have hle : ((missingCrossTwoPairLabelFinset C v).filter fun p => y ∈ p).card ≤ 1 := by
    omega
  exact (Finset.card_le_one_iff.mp hle) hpFilter hqFilter

theorem missingCrossTwoPairLabelFinset_pairwise_disjoint_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {p q : Finset (Fin 18)}
    (hp : p ∈ missingCrossTwoPairLabelFinset C v)
    (hq : q ∈ missingCrossTwoPairLabelFinset C v)
    (hpq : p ≠ q) :
    Disjoint p q := by
  classical
  rw [Finset.disjoint_left]
  intro y hyp hyq
  have hpInfo := (mem_missingCrossTwoPairLabelFinset_iff_fin_eighteen C v).1 hp
  have hyv : y ∈ redNeighborFinset C v := hpInfo.1 hyp
  have hdegree :=
    mem_missingCrossTwoPairLabelFinset_crossTwoPairLabel_degree_eq_three_fin_eighteen
      C v hnoRed hnoBlue hp hyp
  have heq :=
    missingCrossTwoPairLabelFinset_unique_at_crossTwoPairLabel_degree_three_fin_eighteen
      C v y hnoRed hnoBlue hyv hdegree hp hq hyp hyq
  exact hpq heq

theorem exists_missingCrossTwoPairLabelFinset_pair_eq_pairwise_disjoint_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ p q : Finset (Fin 18),
      p ∈ missingCrossTwoPairLabelFinset C v ∧
        q ∈ missingCrossTwoPairLabelFinset C v ∧
          p ≠ q ∧
            Disjoint p q ∧
              missingCrossTwoPairLabelFinset C v = {p, q} := by
  classical
  have hcard :=
    missingCrossTwoPairLabelFinset_card_eq_two_fin_eighteen
      C v hnoRed hnoBlue
  rcases Finset.card_eq_two.mp hcard with ⟨p, q, hpq, hset⟩
  have hp : p ∈ missingCrossTwoPairLabelFinset C v := by
    rw [hset]
    simp
  have hq : q ∈ missingCrossTwoPairLabelFinset C v := by
    rw [hset]
    simp
  have hdisjoint :
      Disjoint p q :=
    missingCrossTwoPairLabelFinset_pairwise_disjoint_fin_eighteen
      C v hnoRed hnoBlue hp hq hpq
  exact ⟨p, q, hp, hq, hpq, hdisjoint, hset⟩

theorem exists_missingCrossTwoPairLabelFinset_pair_union_card_eq_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ p q : Finset (Fin 18),
      p ∈ missingCrossTwoPairLabelFinset C v ∧
        q ∈ missingCrossTwoPairLabelFinset C v ∧
          p ≠ q ∧
            Disjoint p q ∧
              missingCrossTwoPairLabelFinset C v = {p, q} ∧
                (p ∪ q).card = 4 := by
  classical
  rcases exists_missingCrossTwoPairLabelFinset_pair_eq_pairwise_disjoint_fin_eighteen
      C v hnoRed hnoBlue with
    ⟨p, q, hp, hq, hpq, hdisjoint, hset⟩
  have hpCard : p.card = 2 :=
    ((mem_missingCrossTwoPairLabelFinset_iff_fin_eighteen C v).1 hp).2.1
  have hqCard : q.card = 2 :=
    ((mem_missingCrossTwoPairLabelFinset_iff_fin_eighteen C v).1 hq).2.1
  have hUnion : (p ∪ q).card = p.card + q.card :=
    Finset.card_union_of_disjoint hdisjoint
  refine ⟨p, q, hp, hq, hpq, hdisjoint, hset, ?_⟩
  rw [hUnion, hpCard, hqCard]

theorem missingCrossTwoPairLabelFinset_biUnion_card_eq_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((missingCrossTwoPairLabelFinset C v).biUnion id).card = 4 := by
  classical
  rcases exists_missingCrossTwoPairLabelFinset_pair_union_card_eq_four_fin_eighteen
      C v hnoRed hnoBlue with
    ⟨p, q, _hp, _hq, _hpq, _hdisjoint, hset, hUnionCard⟩
  rw [hset]
  simpa using hUnionCard

theorem missingCrossTwoPairLabelFinset_biUnion_eq_crossTwoPairLabel_degree_three_filter_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (missingCrossTwoPairLabelFinset C v).biUnion id =
      (redNeighborFinset C v).filter fun y =>
        ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3 := by
  classical
  let M := missingCrossTwoPairLabelFinset C v
  let D := (redNeighborFinset C v).filter fun y =>
    ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3
  have hsubset : M.biUnion id ⊆ D := by
    intro y hy
    rw [Finset.mem_biUnion] at hy
    rcases hy with ⟨p, hp, hyp⟩
    exact
      mem_missingCrossTwoPairLabelFinset_subset_crossTwoPairLabel_degree_three_filter_fin_eighteen
        C v hnoRed hnoBlue hp hyp
  have hMcard : (M.biUnion id).card = 4 := by
    rcases exists_missingCrossTwoPairLabelFinset_pair_union_card_eq_four_fin_eighteen
        C v hnoRed hnoBlue with
      ⟨p, q, _hp, _hq, _hpq, _hdisjoint, hset, hUnionCard⟩
    rw [show M = {p, q} by simpa [M] using hset]
    simpa using hUnionCard
  have hDcard : D.card = 4 := by
    simpa [D] using
      redNeighbor_crossTwoPairLabelFinset_degree_three_count_eq_four_fin_eighteen
        C v hnoRed hnoBlue
  exact Finset.eq_of_subset_of_card_le hsubset (by rw [hMcard, hDcard])

theorem mem_missingCrossTwoPairLabelFinset_biUnion_iff_crossTwoPairLabel_degree_three_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    y ∈ (missingCrossTwoPairLabelFinset C v).biUnion id ↔
      y ∈ redNeighborFinset C v ∧
        ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3 := by
  rw [
    missingCrossTwoPairLabelFinset_biUnion_eq_crossTwoPairLabel_degree_three_filter_fin_eighteen
      C v hnoRed hnoBlue]
  exact Finset.mem_filter

theorem redNeighbor_crossTwoPairLabel_degree_four_iff_not_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4 ↔
      y ∉ (missingCrossTwoPairLabelFinset C v).biUnion id := by
  constructor
  · intro hfour hyMissing
    have hthree :=
      (mem_missingCrossTwoPairLabelFinset_biUnion_iff_crossTwoPairLabel_degree_three_fin_eighteen
        C v y hnoRed hnoBlue).1 hyMissing
    omega
  · intro hnotMissing
    rcases crossTwoPairLabelFinset_degree_eq_three_or_four_fin_eighteen
        C v y hnoRed hnoBlue hyv with
      hthree | hfour
    · have hyMissing :=
        (mem_missingCrossTwoPairLabelFinset_biUnion_iff_crossTwoPairLabel_degree_three_fin_eighteen
          C v y hnoRed hnoBlue).2 ⟨hyv, hthree⟩
      exact False.elim (hnotMissing hyMissing)
    · exact hfour

theorem exists_unique_redNeighbor_crossTwoPairLabel_degree_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃! y : Fin 18,
      y ∈ redNeighborFinset C v ∧
        ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4 := by
  classical
  let S := (redNeighborFinset C v).filter fun y =>
    ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4
  have hcard : S.card = 1 := by
    simpa [S] using
      redNeighbor_crossTwoPairLabelFinset_degree_four_count_eq_one_fin_eighteen
        C v hnoRed hnoBlue
  rcases Finset.card_eq_one.mp hcard with ⟨y, hS⟩
  have hy : y ∈ redNeighborFinset C v ∧
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4 := by
    have hyS : y ∈ S := by
      rw [hS]
      simp
    simpa [S] using hyS
  refine ⟨y, hy, ?_⟩
  intro z hz
  have hzS : z ∈ S := by
    simpa [S] using hz
  rw [hS] at hzS
  simpa using hzS

theorem exists_unique_redNeighbor_not_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃! y : Fin 18,
      y ∈ redNeighborFinset C v ∧
        y ∉ (missingCrossTwoPairLabelFinset C v).biUnion id := by
  classical
  rcases exists_unique_redNeighbor_crossTwoPairLabel_degree_four_fin_eighteen
      C v hnoRed hnoBlue with
    ⟨y, hy, hyUnique⟩
  refine ⟨y, ⟨hy.1, ?_⟩, ?_⟩
  · exact
      (redNeighbor_crossTwoPairLabel_degree_four_iff_not_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
        C v y hnoRed hnoBlue hy.1).1 hy.2
  · intro z hz
    exact hyUnique z
      ⟨hz.1,
        (redNeighbor_crossTwoPairLabel_degree_four_iff_not_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
          C v z hnoRed hnoBlue hz.1).2 hz.2⟩

theorem exists_redNeighbor_not_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ y : Fin 18,
      y ∈ redNeighborFinset C v ∧
        y ∉ (missingCrossTwoPairLabelFinset C v).biUnion id := by
  rcases exists_unique_redNeighbor_not_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
      C v hnoRed hnoBlue with
    ⟨y, hy, _hyUnique⟩
  exact ⟨y, hy⟩

end FiniteRamsey
