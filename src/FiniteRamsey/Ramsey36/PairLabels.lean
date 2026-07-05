import FiniteRamsey.Ramsey36.RedLabelCounts

/-!
# Ramsey R(3,6): cross-two pair labels

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

theorem hasBlueClique_six_of_cross_two_blueNeighbors_share_pair_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x z y w : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hzBlue : z ∈ blueNeighborFinset C v)
    (hyw : y ≠ w)
    (hxz : x ≠ z)
    (hyv : y ∈ redNeighborFinset C v)
    (hwv : w ∈ redNeighborFinset C v)
    (hxPair :
      redNeighborFinset C x ∩ redNeighborFinset C v = {y, w})
    (hzPair :
      redNeighborFinset C z ∩ redNeighborFinset C v = {y, w}) :
    HasBlueClique C 6 := by
  classical
  let A := redNeighborFinset C v
  let countOne : Fin 18 → Nat := fun t =>
    ((blueNeighborFinset C v).filter fun u =>
      (redNeighborFinset C u ∩ A).card = 1 ∧
        t ∈ redNeighborFinset C u).card
  have hyLe : countOne y ≤ 1 := by
    simpa [A, countOne] using
      blueNeighbor_cross_one_count_at_redNeighbor_le_one_fin_eighteen
        C v y hnoRed hnoBlue hyv
  have hwLe : countOne w ≤ 1 := by
    simpa [A, countOne] using
      blueNeighbor_cross_one_count_at_redNeighbor_le_one_fin_eighteen
        C v w hnoRed hnoBlue hwv
  by_cases hyOne : countOne y = 1
  · have hyCount :
        ((blueNeighborFinset C v).filter fun u =>
          (redNeighborFinset C u ∩ redNeighborFinset C v).card = 1 ∧
            y ∈ redNeighborFinset C u).card = 1 := by
      simpa [A, countOne] using hyOne
    rcases
      exists_blueNeighbor_singleton_redNeighbor_inter_of_cross_one_label_count_eq_one_fin_eighteen
        C v y hyv hyCount with
      ⟨s, hsBlue, hsSingleton⟩
    exact
      hasBlueClique_six_of_cross_two_blueNeighbors_share_pair_and_cross_one_endpoint_fin_eighteen
        C v x z s y w hnoRed hnoBlue hxBlue hzBlue hsBlue hyw hxz
        hyv hwv hxPair hzPair hsSingleton
  · have hyZero : countOne y = 0 := by
      omega
    have hwOne : countOne w = 1 := by
      by_contra hwNotOne
      have hwZero : countOne w = 0 := by
        omega
      have hzeroCount : (A.filter fun t => countOne t = 0).card = 1 := by
        simpa [A, countOne] using
          redNeighbor_cross_one_count_zero_count_eq_one_fin_eighteen
            C v hnoRed hnoBlue
      have hpairSubset :
          ({y, w} : Finset (Fin 18)) ⊆ A.filter fun t => countOne t = 0 := by
        intro a ha
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with hay | haw
        · subst a
          exact Finset.mem_filter.mpr ⟨by simpa [A] using hyv, hyZero⟩
        · subst a
          exact Finset.mem_filter.mpr ⟨by simpa [A] using hwv, hwZero⟩
      have hpairCard : ({y, w} : Finset (Fin 18)).card = 2 := by
        simp [hyw]
      have hle := Finset.card_le_card hpairSubset
      omega
    have hwCount :
        ((blueNeighborFinset C v).filter fun u =>
          (redNeighborFinset C u ∩ redNeighborFinset C v).card = 1 ∧
            w ∈ redNeighborFinset C u).card = 1 := by
      simpa [A, countOne] using hwOne
    rcases
      exists_blueNeighbor_singleton_redNeighbor_inter_of_cross_one_label_count_eq_one_fin_eighteen
        C v w hwv hwCount with
      ⟨s, hsBlue, hsSingleton⟩
    have hxPairSwap :
        redNeighborFinset C x ∩ redNeighborFinset C v = {w, y} := by
      rw [hxPair]
      ext a
      simp [or_comm]
    have hzPairSwap :
        redNeighborFinset C z ∩ redNeighborFinset C v = {w, y} := by
      rw [hzPair]
      ext a
      simp [or_comm]
    exact
      hasBlueClique_six_of_cross_two_blueNeighbors_share_pair_and_cross_one_endpoint_fin_eighteen
        C v x z s w y hnoRed hnoBlue hxBlue hzBlue hsBlue hyw.symm hxz
        hwv hyv hxPairSwap hzPairSwap hsSingleton

theorem blueNeighbor_cross_two_pair_label_count_at_most_one_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y w : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyw : y ≠ w)
    (hyv : y ∈ redNeighborFinset C v)
    (hwv : w ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      redNeighborFinset C x ∩ redNeighborFinset C v = {y, w}).card ≤ 1 := by
  classical
  rw [Finset.card_le_one_iff]
  intro x z hx hz
  rw [Finset.mem_filter] at hx hz
  rcases hx with ⟨hxBlue, hxPair⟩
  rcases hz with ⟨hzBlue, hzPair⟩
  by_contra hxz
  exact hnoBlue
    (hasBlueClique_six_of_cross_two_blueNeighbors_share_pair_fin_eighteen
      C v x z y w hnoRed hnoBlue hxBlue hzBlue hyw hxz hyv hwv hxPair hzPair)

theorem blueNeighbor_cross_two_pair_label_count_eq_one_of_blueNeighbor_pair_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x y w : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hyw : y ≠ w)
    (hyv : y ∈ redNeighborFinset C v)
    (hwv : w ∈ redNeighborFinset C v)
    (hxPair :
      redNeighborFinset C x ∩ redNeighborFinset C v = {y, w}) :
    ((blueNeighborFinset C v).filter fun z =>
      redNeighborFinset C z ∩ redNeighborFinset C v = {y, w}).card = 1 := by
  classical
  have hle :=
    blueNeighbor_cross_two_pair_label_count_at_most_one_fin_eighteen
      C v y w hnoRed hnoBlue hyw hyv hwv
  have hxMem :
      x ∈ (blueNeighborFinset C v).filter fun z =>
        redNeighborFinset C z ∩ redNeighborFinset C v = {y, w} :=
    Finset.mem_filter.mpr ⟨hxBlue, hxPair⟩
  have hpos :
      0 < ((blueNeighborFinset C v).filter fun z =>
        redNeighborFinset C z ∩ redNeighborFinset C v = {y, w}).card :=
    Finset.card_pos.mpr ⟨x, hxMem⟩
  omega

theorem exists_redNeighbor_pair_of_cross_two_blueNeighbor_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hxCross :
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2) :
    ∃ y w,
      y ≠ w ∧
      y ∈ redNeighborFinset C v ∧
      w ∈ redNeighborFinset C v ∧
      redNeighborFinset C x ∩ redNeighborFinset C v = {y, w} := by
  classical
  rcases Finset.card_eq_two.mp hxCross with ⟨y, w, hyw, hpair⟩
  have hyCross : y ∈ redNeighborFinset C x ∩ redNeighborFinset C v := by
    rw [hpair]
    simp
  have hwCross : w ∈ redNeighborFinset C x ∩ redNeighborFinset C v := by
    rw [hpair]
    simp
  exact ⟨y, w, hyw, (Finset.mem_inter.mp hyCross).2,
    (Finset.mem_inter.mp hwCross).2, hpair⟩

theorem blueNeighbor_cross_two_redNeighbor_pair_injective_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x z : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hzBlue : z ∈ blueNeighborFinset C v)
    (hxCross :
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2)
    (hsame :
      redNeighborFinset C x ∩ redNeighborFinset C v =
        redNeighborFinset C z ∩ redNeighborFinset C v) :
    x = z := by
  classical
  rcases exists_redNeighbor_pair_of_cross_two_blueNeighbor_fin_eighteen
      C v x hxCross with
    ⟨y, w, hyw, hyv, hwv, hxPair⟩
  have hzPair :
      redNeighborFinset C z ∩ redNeighborFinset C v = {y, w} := by
    calc
      redNeighborFinset C z ∩ redNeighborFinset C v
          = redNeighborFinset C x ∩ redNeighborFinset C v := hsame.symm
      _ = {y, w} := hxPair
  have hle :=
    blueNeighbor_cross_two_pair_label_count_at_most_one_fin_eighteen
      C v y w hnoRed hnoBlue hyw hyv hwv
  have hxMem :
      x ∈ (blueNeighborFinset C v).filter fun u =>
        redNeighborFinset C u ∩ redNeighborFinset C v = {y, w} :=
    Finset.mem_filter.mpr ⟨hxBlue, hxPair⟩
  have hzMem :
      z ∈ (blueNeighborFinset C v).filter fun u =>
        redNeighborFinset C u ∩ redNeighborFinset C v = {y, w} :=
    Finset.mem_filter.mpr ⟨hzBlue, hzPair⟩
  exact (Finset.card_le_one_iff.mp hle) hxMem hzMem

noncomputable def crossTwoPairLabelFinset (C : TwoColoring (Fin 18)) (v : Fin 18) :
    Finset (Finset (Fin 18)) :=
  ((blueNeighborFinset C v).filter fun x =>
    (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2).image
      fun x => redNeighborFinset C x ∩ redNeighborFinset C v

theorem blueNeighbor_cross_two_pair_label_image_card_eq_eight_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2).image
        fun x => redNeighborFinset C x ∩ redNeighborFinset C v).card = 8 := by
  classical
  let B2 := (blueNeighborFinset C v).filter fun x =>
    (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2
  have hinj :
      Set.InjOn (fun x => redNeighborFinset C x ∩ redNeighborFinset C v)
        (B2 : Set (Fin 18)) := by
    intro x hx z hz hsame
    have hxB2 : x ∈ B2 := by
      simpa using hx
    have hzB2 : z ∈ B2 := by
      simpa using hz
    rw [Finset.mem_filter] at hxB2 hzB2
    exact
      blueNeighbor_cross_two_redNeighbor_pair_injective_fin_eighteen
        C v x z hnoRed hnoBlue hxB2.1 hzB2.1 hxB2.2 hsame
  calc
    (B2.image fun x => redNeighborFinset C x ∩ redNeighborFinset C v).card
        = B2.card := by
          exact Finset.card_image_of_injOn hinj
    _ = 8 := by
      simpa [B2] using
        blueNeighbor_cross_two_count_eq_eight_fin_eighteen C v hnoRed hnoBlue

theorem crossTwoPairLabelFinset_card_eq_eight_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (crossTwoPairLabelFinset C v).card = 8 := by
  simpa [crossTwoPairLabelFinset] using
    blueNeighbor_cross_two_pair_label_image_card_eq_eight_fin_eighteen
      C v hnoRed hnoBlue

theorem mem_crossTwoPairLabelFinset_card_eq_two_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    {p : Finset (Fin 18)}
    (hp : p ∈ crossTwoPairLabelFinset C v) :
    p.card = 2 := by
  classical
  rw [crossTwoPairLabelFinset, Finset.mem_image] at hp
  rcases hp with ⟨x, hx, rfl⟩
  exact (Finset.mem_filter.mp hx).2

theorem mem_crossTwoPairLabelFinset_subset_redNeighbor_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    {p : Finset (Fin 18)}
    (hp : p ∈ crossTwoPairLabelFinset C v) :
    p ⊆ redNeighborFinset C v := by
  classical
  rw [crossTwoPairLabelFinset, Finset.mem_image] at hp
  rcases hp with ⟨x, hx, rfl⟩
  intro y hy
  exact (Finset.mem_inter.mp hy).2

theorem redNeighbor_inter_mem_crossTwoPairLabelFinset_of_blueNeighbor_cross_two_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hxCross :
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2) :
    redNeighborFinset C x ∩ redNeighborFinset C v ∈
      crossTwoPairLabelFinset C v := by
  classical
  rw [crossTwoPairLabelFinset, Finset.mem_image]
  exact ⟨x, Finset.mem_filter.mpr ⟨hxBlue, hxCross⟩, rfl⟩

theorem exists_unique_blueNeighbor_pair_redNeighbor_inter_of_mem_crossTwoPairLabelFinset_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {p : Finset (Fin 18)}
    (hp : p ∈ crossTwoPairLabelFinset C v) :
    ∃! x : Fin 18,
      x ∈ blueNeighborFinset C v ∧
        redNeighborFinset C x ∩ redNeighborFinset C v = p := by
  classical
  rw [crossTwoPairLabelFinset, Finset.mem_image] at hp
  rcases hp with ⟨x, hx, rfl⟩
  rw [Finset.mem_filter] at hx
  refine ⟨x, ⟨hx.1, rfl⟩, ?_⟩
  intro z hz
  exact (
    blueNeighbor_cross_two_redNeighbor_pair_injective_fin_eighteen
      C v x z hnoRed hnoBlue hx.1 hz.1 hx.2 hz.2.symm
    ).symm

noncomputable def redNeighborPairLabelFinset (C : TwoColoring (Fin 18)) (v : Fin 18) :
    Finset (Finset (Fin 18)) :=
  (redNeighborFinset C v).powersetCard 2

noncomputable def missingCrossTwoPairLabelFinset
    (C : TwoColoring (Fin 18)) (v : Fin 18) :
    Finset (Finset (Fin 18)) :=
  redNeighborPairLabelFinset C v \ crossTwoPairLabelFinset C v

theorem crossTwoPairLabelFinset_subset_redNeighborPairLabelFinset_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18) :
    crossTwoPairLabelFinset C v ⊆ redNeighborPairLabelFinset C v := by
  classical
  intro p hp
  rw [redNeighborPairLabelFinset, Finset.mem_powersetCard]
  exact ⟨mem_crossTwoPairLabelFinset_subset_redNeighbor_fin_eighteen C v hp,
    mem_crossTwoPairLabelFinset_card_eq_two_fin_eighteen C v hp⟩

theorem redNeighborPairLabelFinset_card_eq_ten_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (redNeighborPairLabelFinset C v).card = 10 := by
  have hAcard :
      (redNeighborFinset C v).card = 5 := by
    exact redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
      C hnoRed hnoBlue v
  rw [redNeighborPairLabelFinset, Finset.card_powersetCard, hAcard]
  native_decide

theorem missingCrossTwoPairLabelFinset_card_eq_two_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (missingCrossTwoPairLabelFinset C v).card = 2 := by
  classical
  have hsubset :=
    crossTwoPairLabelFinset_subset_redNeighborPairLabelFinset_fin_eighteen C v
  have hpair :=
    redNeighborPairLabelFinset_card_eq_ten_fin_eighteen C v hnoRed hnoBlue
  have hcross :=
    crossTwoPairLabelFinset_card_eq_eight_fin_eighteen C v hnoRed hnoBlue
  calc
    (missingCrossTwoPairLabelFinset C v).card
        = (redNeighborPairLabelFinset C v).card -
            (crossTwoPairLabelFinset C v).card := by
          simpa [missingCrossTwoPairLabelFinset] using
            Finset.card_sdiff_of_subset hsubset
    _ = 2 := by
      omega

theorem mem_missingCrossTwoPairLabelFinset_iff_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    {p : Finset (Fin 18)} :
    p ∈ missingCrossTwoPairLabelFinset C v ↔
      p ⊆ redNeighborFinset C v ∧ p.card = 2 ∧
        p ∉ crossTwoPairLabelFinset C v := by
  classical
  rw [missingCrossTwoPairLabelFinset, redNeighborPairLabelFinset]
  constructor
  · intro hp
    rw [Finset.mem_sdiff, Finset.mem_powersetCard] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  · intro hp
    rw [Finset.mem_sdiff, Finset.mem_powersetCard]
    exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩

theorem mem_crossTwoPairLabelFinset_of_pair_not_missing_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    {p : Finset (Fin 18)}
    (hpSubset : p ⊆ redNeighborFinset C v)
    (hpCard : p.card = 2)
    (hpNotMissing : p ∉ missingCrossTwoPairLabelFinset C v) :
    p ∈ crossTwoPairLabelFinset C v := by
  by_contra hpCross
  exact hpNotMissing
    ((mem_missingCrossTwoPairLabelFinset_iff_fin_eighteen C v).2
      ⟨hpSubset, hpCard, hpCross⟩)

theorem exists_unique_blueNeighbor_pair_redNeighbor_inter_of_pair_not_missing_fin_eighteen
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {p : Finset (Fin 18)}
    (hpSubset : p ⊆ redNeighborFinset C v)
    (hpCard : p.card = 2)
    (hpNotMissing : p ∉ missingCrossTwoPairLabelFinset C v) :
    ∃! x : Fin 18,
      x ∈ blueNeighborFinset C v ∧
        redNeighborFinset C x ∩ redNeighborFinset C v = p :=
  exists_unique_blueNeighbor_pair_redNeighbor_inter_of_mem_crossTwoPairLabelFinset_fin_eighteen
    C v hnoRed hnoBlue
    (mem_crossTwoPairLabelFinset_of_pair_not_missing_fin_eighteen
      C v hpSubset hpCard hpNotMissing)

theorem redNeighborPairLabelFinset_degree_eq_four_fin_eighteen
    (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((redNeighborPairLabelFinset C v).filter fun p => y ∈ p).card = 4 := by
  classical
  have hsingletonSubset :
      ({y} : Finset (Fin 18)) ⊆ redNeighborFinset C v := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst z
    exact hyv
  have hsingletonCard :
      ({y} : Finset (Fin 18)).card ≤ 2 := by
    simp
  have hfilter :=
    Finset.card_filter_powersetCard_subset
      (s := ({y} : Finset (Fin 18)))
      (t := redNeighborFinset C v)
      (n := 2)
      hsingletonSubset hsingletonCard
  have hAcard :
      (redNeighborFinset C v).card = 5 := by
    exact redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
      C hnoRed hnoBlue v
  simpa [redNeighborPairLabelFinset, hAcard] using hfilter

end FiniteRamsey
