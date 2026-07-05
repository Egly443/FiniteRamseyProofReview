import FiniteRamsey.Ramsey36.BlueInternal

/-!
# Ramsey R(3,6): shared-neighbor clique extensions

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

theorem hasBlueClique_six_of_cross_one_blueNeighbors_share_redNeighbor_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x z y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hzBlue : z ∈ blueNeighborFinset C v)
    (hxCross : (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1)
    (hzCross : (redNeighborFinset C z ∩ redNeighborFinset C v).card = 1)
    (hyv : y ∈ redNeighborFinset C v)
    (hyx : y ∈ redNeighborFinset C x)
    (hyz : y ∈ redNeighborFinset C z)
    (hxz : x ≠ z) :
    HasBlueClique C 6 := by
  classical
  let A := redNeighborFinset C v
  let S := A.erase y
  have hAcard : A.card = 5 := by
    simpa [A] using
      redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
        C hnoRed hnoBlue v
  have hScard : S.card = 4 := by
    have h := Finset.card_erase_of_mem (s := A) (by simpa [A] using hyv)
    rw [hAcard] at h
    simpa [S] using h
  have hSblue : BlueClique C 4 S := by
    have hAblue := redNeighborFinset_blueClique_of_no_red_triangle C hnoRed v
    constructor
    · intro a ha b hb hab
      have haA : a ∈ A := (Finset.mem_erase.mp ha).2
      have hbA : b ∈ A := (Finset.mem_erase.mp hb).2
      exact (monochromaticClique_isClique hAblue) haA hbA hab
    · exact hScard
  have hSsubsetBlueX : (S : Set (Fin 18)) ⊆ colorNeighborSet C TwoColor.blue x := by
    intro a ha
    change a ∈ S at ha
    have haneY : a ≠ y := (Finset.mem_erase.mp ha).1
    have haA : a ∈ A := (Finset.mem_erase.mp ha).2
    have hxneA : x ≠ a := by
      intro hxa
      subst a
      exact (Finset.disjoint_left.mp
        (redNeighborFinset_disjoint_blueNeighborFinset C v))
        (by simpa [A] using haA) hxBlue
    rcases top_twoColoring_mem_red_or_blue_neighborSet C hxneA with hred | hblue
    · have haRedX : a ∈ redNeighborFinset C x := mem_redNeighborFinset.mpr hred
      have haCross : a ∈ redNeighborFinset C x ∩ A :=
        Finset.mem_inter.mpr ⟨haRedX, haA⟩
      have hyCross : y ∈ redNeighborFinset C x ∩ A :=
        Finset.mem_inter.mpr ⟨hyx, by simpa [A] using hyv⟩
      have hay : a = y := by
        have hle : (redNeighborFinset C x ∩ A).card ≤ 1 := by
          have hcard : (redNeighborFinset C x ∩ A).card = 1 := by
            simpa [A] using hxCross
          omega
        exact (Finset.card_le_one_iff.mp hle) haCross hyCross
      exact False.elim (haneY hay)
    · exact hblue
  have hSsubsetBlueZ : (S : Set (Fin 18)) ⊆ colorNeighborSet C TwoColor.blue z := by
    intro a ha
    change a ∈ S at ha
    have haneY : a ≠ y := (Finset.mem_erase.mp ha).1
    have haA : a ∈ A := (Finset.mem_erase.mp ha).2
    have hzneA : z ≠ a := by
      intro hza
      subst a
      exact (Finset.disjoint_left.mp
        (redNeighborFinset_disjoint_blueNeighborFinset C v))
        (by simpa [A] using haA) hzBlue
    rcases top_twoColoring_mem_red_or_blue_neighborSet C hzneA with hred | hblue
    · have haRedZ : a ∈ redNeighborFinset C z := mem_redNeighborFinset.mpr hred
      have haCross : a ∈ redNeighborFinset C z ∩ A :=
        Finset.mem_inter.mpr ⟨haRedZ, haA⟩
      have hyCross : y ∈ redNeighborFinset C z ∩ A :=
        Finset.mem_inter.mpr ⟨hyz, by simpa [A] using hyv⟩
      have hay : a = y := by
        have hle : (redNeighborFinset C z ∩ A).card ≤ 1 := by
          have hcard : (redNeighborFinset C z ∩ A).card = 1 := by
            simpa [A] using hzCross
          omega
        exact (Finset.card_le_one_iff.mp hle) haCross hyCross
      exact False.elim (haneY hay)
    · exact hblue
  have hblue5 : BlueClique C 5 (insert x S) := by
    simpa using
      monochromaticClique_insert_of_subset_colorNeighbor
        hSblue hSsubsetBlueX
  have hxRedY : x ∈ redNeighborFinset C y := by
    exact mem_redNeighborFinset.mpr
      (by simpa using (mem_redNeighborFinset.mp hyx).symm)
  have hzRedY : z ∈ redNeighborFinset C y := by
    exact mem_redNeighborFinset.mpr
      (by simpa using (mem_redNeighborFinset.mp hyz).symm)
  have hxBlueZ : x ∈ colorNeighborSet C TwoColor.blue z := by
    have hYblue := redNeighborFinset_blueClique_of_no_red_triangle C hnoRed y
    exact (monochromaticClique_isClique hYblue) hzRedY hxRedY hxz.symm
  have hinsert_subset_blue_z :
      ((insert x S : Finset (Fin 18)) : Set (Fin 18)) ⊆
        colorNeighborSet C TwoColor.blue z := by
    intro a ha
    change a ∈ insert x S at ha
    rw [Finset.mem_insert] at ha
    rcases ha with hax | haS
    · subst a
      exact hxBlueZ
    · exact hSsubsetBlueZ (by simpa using haS)
  exact ⟨insert z (insert x S), by
    simpa using
      monochromaticClique_insert_of_subset_colorNeighbor
        hblue5 hinsert_subset_blue_z⟩

theorem hasBlueClique_six_of_cross_two_blueNeighbors_share_pair_and_cross_one_endpoint_fin_eighteen
    (C : TwoColoring (Fin 18)) (v x z s y w : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hzBlue : z ∈ blueNeighborFinset C v)
    (hsBlue : s ∈ blueNeighborFinset C v)
    (hyw : y ≠ w)
    (hxz : x ≠ z)
    (hyv : y ∈ redNeighborFinset C v)
    (hwv : w ∈ redNeighborFinset C v)
    (hxPair :
      redNeighborFinset C x ∩ redNeighborFinset C v = {y, w})
    (hzPair :
      redNeighborFinset C z ∩ redNeighborFinset C v = {y, w})
    (hsSingleton :
      redNeighborFinset C s ∩ redNeighborFinset C v = {y}) :
    HasBlueClique C 6 := by
  classical
  let A := redNeighborFinset C v
  let S := (A.erase y).erase w
  have hAcard : A.card = 5 := by
    simpa [A] using
      redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
        C hnoRed hnoBlue v
  have hScard : S.card = 3 := by
    have hEraseY : (A.erase y).card = 4 := by
      have h := Finset.card_erase_of_mem (s := A) (by simpa [A] using hyv)
      rw [hAcard] at h
      omega
    have hwEraseY : w ∈ A.erase y := by
      exact Finset.mem_erase.mpr ⟨hyw.symm, by simpa [A] using hwv⟩
    have h := Finset.card_erase_of_mem (s := A.erase y) hwEraseY
    rw [hEraseY] at h
    simpa [S] using h
  have hSblue : BlueClique C 3 S := by
    have hAblue := redNeighborFinset_blueClique_of_no_red_triangle C hnoRed v
    constructor
    · intro a ha b hb hab
      have haA : a ∈ A := by
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2
      have hbA : b ∈ A := by
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2
      exact (monochromaticClique_isClique hAblue) haA hbA hab
    · exact hScard
  have hyCrossX : y ∈ redNeighborFinset C x ∩ A := by
    simp [A, hxPair]
  have hyCrossZ : y ∈ redNeighborFinset C z ∩ A := by
    simp [A, hzPair]
  have hyCrossS : y ∈ redNeighborFinset C s ∩ A := by
    simp [A, hsSingleton]
  have hyx : y ∈ redNeighborFinset C x := (Finset.mem_inter.mp hyCrossX).1
  have hyz : y ∈ redNeighborFinset C z := (Finset.mem_inter.mp hyCrossZ).1
  have hys : y ∈ redNeighborFinset C s := (Finset.mem_inter.mp hyCrossS).1
  have hxRedY : x ∈ redNeighborFinset C y := by
    exact mem_redNeighborFinset.mpr
      (by simpa using (mem_redNeighborFinset.mp hyx).symm)
  have hzRedY : z ∈ redNeighborFinset C y := by
    exact mem_redNeighborFinset.mpr
      (by simpa using (mem_redNeighborFinset.mp hyz).symm)
  have hsRedY : s ∈ redNeighborFinset C y := by
    exact mem_redNeighborFinset.mpr
      (by simpa using (mem_redNeighborFinset.mp hys).symm)
  have hxPairCard : (redNeighborFinset C x ∩ A).card = 2 := by
    simp [A, hxPair, hyw]
  have hzPairCard : (redNeighborFinset C z ∩ A).card = 2 := by
    simp [A, hzPair, hyw]
  have hsSingletonCard : (redNeighborFinset C s ∩ A).card = 1 := by
    simp [A, hsSingleton]
  have hsx : s ≠ x := by
    intro h
    subst s
    omega
  have hsz : s ≠ z := by
    intro h
    subst s
    omega
  have hSsubsetBlueX : (S : Set (Fin 18)) ⊆ colorNeighborSet C TwoColor.blue x := by
    intro a ha
    change a ∈ S at ha
    have haNotW : a ≠ w := (Finset.mem_erase.mp ha).1
    have haEraseY : a ∈ A.erase y := (Finset.mem_erase.mp ha).2
    have haNotY : a ≠ y := (Finset.mem_erase.mp haEraseY).1
    have haA : a ∈ A := (Finset.mem_erase.mp haEraseY).2
    have hxa : x ≠ a := by
      intro h
      subst a
      exact (Finset.disjoint_left.mp
        (redNeighborFinset_disjoint_blueNeighborFinset C v))
        (by simpa [A] using haA) hxBlue
    rcases top_twoColoring_mem_red_or_blue_neighborSet C hxa with hred | hblue
    · have haRedX : a ∈ redNeighborFinset C x := mem_redNeighborFinset.mpr hred
      have haCross : a ∈ redNeighborFinset C x ∩ A :=
        Finset.mem_inter.mpr ⟨haRedX, haA⟩
      have haPair : a ∈ ({y, w} : Finset (Fin 18)) := by
        simpa [A, hxPair] using haCross
      rw [Finset.mem_insert, Finset.mem_singleton] at haPair
      rcases haPair with hay | haw
      · exact False.elim (haNotY hay)
      · exact False.elim (haNotW haw)
    · exact hblue
  have hSsubsetBlueZ : (S : Set (Fin 18)) ⊆ colorNeighborSet C TwoColor.blue z := by
    intro a ha
    change a ∈ S at ha
    have haNotW : a ≠ w := (Finset.mem_erase.mp ha).1
    have haEraseY : a ∈ A.erase y := (Finset.mem_erase.mp ha).2
    have haNotY : a ≠ y := (Finset.mem_erase.mp haEraseY).1
    have haA : a ∈ A := (Finset.mem_erase.mp haEraseY).2
    have hza : z ≠ a := by
      intro h
      subst a
      exact (Finset.disjoint_left.mp
        (redNeighborFinset_disjoint_blueNeighborFinset C v))
        (by simpa [A] using haA) hzBlue
    rcases top_twoColoring_mem_red_or_blue_neighborSet C hza with hred | hblue
    · have haRedZ : a ∈ redNeighborFinset C z := mem_redNeighborFinset.mpr hred
      have haCross : a ∈ redNeighborFinset C z ∩ A :=
        Finset.mem_inter.mpr ⟨haRedZ, haA⟩
      have haPair : a ∈ ({y, w} : Finset (Fin 18)) := by
        simpa [A, hzPair] using haCross
      rw [Finset.mem_insert, Finset.mem_singleton] at haPair
      rcases haPair with hay | haw
      · exact False.elim (haNotY hay)
      · exact False.elim (haNotW haw)
    · exact hblue
  have hSsubsetBlueS : (S : Set (Fin 18)) ⊆ colorNeighborSet C TwoColor.blue s := by
    intro a ha
    change a ∈ S at ha
    have haEraseY : a ∈ A.erase y := (Finset.mem_erase.mp ha).2
    have haNotY : a ≠ y := (Finset.mem_erase.mp haEraseY).1
    have haA : a ∈ A := (Finset.mem_erase.mp haEraseY).2
    have hsa : s ≠ a := by
      intro h
      subst a
      exact (Finset.disjoint_left.mp
        (redNeighborFinset_disjoint_blueNeighborFinset C v))
        (by simpa [A] using haA) hsBlue
    rcases top_twoColoring_mem_red_or_blue_neighborSet C hsa with hred | hblue
    · have haRedS : a ∈ redNeighborFinset C s := mem_redNeighborFinset.mpr hred
      have haCross : a ∈ redNeighborFinset C s ∩ A :=
        Finset.mem_inter.mpr ⟨haRedS, haA⟩
      have haSingleton : a ∈ ({y} : Finset (Fin 18)) := by
        simpa [A, hsSingleton] using haCross
      rw [Finset.mem_singleton] at haSingleton
      exact False.elim (haNotY haSingleton)
    · exact hblue
  have hxBlueZ : x ∈ colorNeighborSet C TwoColor.blue z := by
    have hYblue := redNeighborFinset_blueClique_of_no_red_triangle C hnoRed y
    exact (monochromaticClique_isClique hYblue) hzRedY hxRedY hxz.symm
  have hxBlueS : x ∈ colorNeighborSet C TwoColor.blue s := by
    have hYblue := redNeighborFinset_blueClique_of_no_red_triangle C hnoRed y
    exact (monochromaticClique_isClique hYblue) hsRedY hxRedY hsx
  have hzBlueS : z ∈ colorNeighborSet C TwoColor.blue s := by
    have hYblue := redNeighborFinset_blueClique_of_no_red_triangle C hnoRed y
    exact (monochromaticClique_isClique hYblue) hsRedY hzRedY hsz
  have hblue4 : BlueClique C 4 (insert x S) := by
    simpa using
      monochromaticClique_insert_of_subset_colorNeighbor
        hSblue hSsubsetBlueX
  have hinsertX_subset_blue_z :
      ((insert x S : Finset (Fin 18)) : Set (Fin 18)) ⊆
        colorNeighborSet C TwoColor.blue z := by
    intro a ha
    change a ∈ insert x S at ha
    rw [Finset.mem_insert] at ha
    rcases ha with hax | haS
    · subst a
      exact hxBlueZ
    · exact hSsubsetBlueZ (by simpa using haS)
  have hblue5 : BlueClique C 5 (insert z (insert x S)) := by
    simpa using
      monochromaticClique_insert_of_subset_colorNeighbor
        hblue4 hinsertX_subset_blue_z
  have hinsertZX_subset_blue_s :
      ((insert z (insert x S) : Finset (Fin 18)) : Set (Fin 18)) ⊆
        colorNeighborSet C TwoColor.blue s := by
    intro a ha
    change a ∈ insert z (insert x S) at ha
    rw [Finset.mem_insert] at ha
    rcases ha with haz | haInsert
    · subst a
      exact hzBlueS
    · rw [Finset.mem_insert] at haInsert
      rcases haInsert with hax | haS
      · subst a
        exact hxBlueS
      · exact hSsubsetBlueS (by simpa using haS)
  exact ⟨insert s (insert z (insert x S)), by
    simpa using
      monochromaticClique_insert_of_subset_colorNeighbor
        hblue5 hinsertZX_subset_blue_s⟩

end FiniteRamsey
