import FiniteRamsey.Certificate

/-!
# Finite Ramsey upper bounds and Ramsey numbers

The standard finite Ramsey upper bound, least Ramsey numbers, recursive number
bounds, parity refinement, and exact base families.
-/

namespace FiniteRamsey

open SimpleGraph

theorem ramseyProperty_red_zero (n s : Nat) : RamseyProperty n 0 s := by
  intro C
  left
  exact ⟨∅, by simp [MonochromaticClique]⟩

theorem ramseyProperty_blue_zero (n r : Nat) : RamseyProperty n r 0 := by
  intro C
  right
  exact ⟨∅, by simp [MonochromaticClique]⟩

theorem ramseyProperty_one_red (s : Nat) : RamseyProperty 1 1 s := by
  intro C
  left
  exact ⟨{0}, by simp [MonochromaticClique]⟩

theorem ramseyProperty_one_blue (r : Nat) : RamseyProperty 1 r 1 := by
  intro C
  right
  exact ⟨{0}, by simp [MonochromaticClique]⟩

def ramseyBinomialBound (redSize blueSize : Nat) : Nat :=
  (redSize + blueSize - 2).choose (redSize - 1)

theorem ramseyProperty_bound_one_red (s : Nat) :
    RamseyProperty (ramseyBinomialBound 1 (s + 1)) 1 (s + 1) := by
  simpa [ramseyBinomialBound] using ramseyProperty_one_red (s + 1)

theorem ramseyProperty_bound_one_blue (r : Nat) :
    RamseyProperty (ramseyBinomialBound (r + 1) 1) (r + 1) 1 := by
  simpa [ramseyBinomialBound] using ramseyProperty_one_blue (r + 1)

theorem ramseyBinomialBound_succ_succ (r s : Nat) :
    ramseyBinomialBound (r + 2) (s + 2) =
      ramseyBinomialBound (r + 1) (s + 2) + ramseyBinomialBound (r + 2) (s + 1) := by
  rw [ramseyBinomialBound, ramseyBinomialBound, ramseyBinomialBound]
  rw [show r + 2 + (s + 2) - 2 = (r + s + 1) + 1 by omega]
  rw [show r + 1 + (s + 2) - 2 = r + s + 1 by omega]
  rw [show r + 2 + (s + 1) - 2 = r + s + 1 by omega]
  rw [show r + 2 - 1 = r + 1 by omega]
  rw [show r + 1 - 1 = r by omega]
  rw [show (r + s + 1).choose r + (r + s + 1).choose (r + 1) =
      (r + s + 1).choose r + (r + s + 1).choose (r + 1) by rfl]
  rw [Nat.choose_succ_succ]

theorem ramseyProperty_bound_succ_succ_step (r s : Nat)
    (hred : RamseyProperty (ramseyBinomialBound (r + 1) (s + 2)) (r + 1) (s + 2))
    (hblue : RamseyProperty (ramseyBinomialBound (r + 2) (s + 1)) (r + 2) (s + 1)) :
    RamseyProperty (ramseyBinomialBound (r + 2) (s + 2)) (r + 2) (s + 2) := by
  have hpos :
      0 < ramseyBinomialBound (r + 1) (s + 2) +
        ramseyBinomialBound (r + 2) (s + 1) := by
    have hm : 0 < ramseyBinomialBound (r + 1) (s + 2) := by
      rw [ramseyBinomialBound]
      exact Nat.choose_pos (by omega)
    omega
  have h := ramseyProperty_recursive
    (ramseyBinomialBound (r + 1) (s + 2))
    (ramseyBinomialBound (r + 2) (s + 1))
    (r + 1) (s + 1) hpos hred hblue
  simpa [ramseyBinomialBound_succ_succ r s, Nat.add_assoc] using h

theorem ramsey_upper_bound (r s : Nat) :
    RamseyProperty (ramseyBinomialBound r s) r s := by
  revert s
  induction r with
  | zero =>
      intro s
      exact ramseyProperty_red_zero (ramseyBinomialBound 0 s) s
  | succ r hr =>
      intro s
      cases r with
      | zero =>
          cases s with
          | zero =>
              exact ramseyProperty_blue_zero (ramseyBinomialBound 1 0) 1
          | succ s =>
              exact ramseyProperty_bound_one_red s
      | succ r =>
          induction s with
          | zero =>
              exact ramseyProperty_blue_zero (ramseyBinomialBound (r + 2) 0) (r + 2)
          | succ s ih =>
              cases s with
              | zero =>
                  exact ramseyProperty_bound_one_blue (r + 1)
              | succ s =>
                  exact ramseyProperty_bound_succ_succ_step r s (hr (s + 2)) ih

theorem exists_ramseyProperty (r s : Nat) : ∃ n, RamseyProperty n r s :=
  ⟨ramseyBinomialBound r s, ramsey_upper_bound r s⟩

noncomputable def ramseyNumber (r s : Nat) : Nat := by
  classical
  exact Nat.find (exists_ramseyProperty r s)

theorem ramseyNumber_spec (r s : Nat) : RamseyProperty (ramseyNumber r s) r s := by
  classical
  unfold ramseyNumber
  exact Nat.find_spec (exists_ramseyProperty r s)

theorem ramseyNumber_le_of_ramseyProperty {n r s : Nat} (h : RamseyProperty n r s) :
    ramseyNumber r s ≤ n := by
  classical
  unfold ramseyNumber
  exact Nat.find_min' (exists_ramseyProperty r s) h

theorem ramseyProperty_iff_ramseyNumber_le {n r s : Nat} :
    RamseyProperty n r s ↔ ramseyNumber r s ≤ n := by
  constructor
  · exact ramseyNumber_le_of_ramseyProperty
  · intro hle
    exact ramseyProperty_mono_vertices hle (ramseyNumber_spec r s)

theorem ramseyNumber_comm (r s : Nat) : ramseyNumber r s = ramseyNumber s r := by
  classical
  apply le_antisymm
  · change Nat.find (exists_ramseyProperty r s) ≤ ramseyNumber s r
    exact Nat.find_min' (exists_ramseyProperty r s)
      (ramseyProperty_swap (ramseyNumber s r) s r (ramseyNumber_spec s r))
  · change Nat.find (exists_ramseyProperty s r) ≤ ramseyNumber r s
    exact Nat.find_min' (exists_ramseyProperty s r)
      (ramseyProperty_swap (ramseyNumber r s) r s (ramseyNumber_spec r s))

theorem ramseyNumber_pos {r s : Nat} (hr : 0 < r) (hs : 0 < s) :
    0 < ramseyNumber r s := by
  classical
  by_contra h
  have hz : ramseyNumber r s = 0 := Nat.eq_zero_of_not_pos h
  have hRamsey : RamseyProperty 0 r s := by
    simpa [hz] using ramseyNumber_spec r s
  exact not_ramseyProperty_zero_of_pos hr hs hRamsey

theorem ramseyNumber_recursive_bound (r s : Nat) :
    ramseyNumber (r + 2) (s + 2) ≤
      ramseyNumber (r + 1) (s + 2) + ramseyNumber (r + 2) (s + 1) := by
  classical
  apply Nat.find_min' (exists_ramseyProperty (r + 2) (s + 2))
  refine ramseyProperty_recursive
    (ramseyNumber (r + 1) (s + 2))
    (ramseyNumber (r + 2) (s + 1))
    (r + 1) (s + 1) ?_ (ramseyNumber_spec (r + 1) (s + 2))
    (ramseyNumber_spec (r + 2) (s + 1))
  have hleft : 0 < ramseyNumber (r + 1) (s + 2) :=
    ramseyNumber_pos (by omega) (by omega)
  omega

theorem ramseyNumber_recursive_bound_even (r s : Nat)
    (hleftEven : Even (ramseyNumber (r + 1) (s + 2)))
    (hrightEven : Even (ramseyNumber (r + 2) (s + 1))) :
    ramseyNumber (r + 2) (s + 2) ≤
      ramseyNumber (r + 1) (s + 2) + ramseyNumber (r + 2) (s + 1) - 1 := by
  classical
  apply Nat.find_min' (exists_ramseyProperty (r + 2) (s + 2))
  refine ramseyProperty_recursive_even
    (ramseyNumber (r + 1) (s + 2))
    (ramseyNumber (r + 2) (s + 1))
    (r + 1) (s + 1) ?_ ?_ hleftEven hrightEven
    (ramseyNumber_spec (r + 1) (s + 2))
    (ramseyNumber_spec (r + 2) (s + 1))
  · exact ramseyNumber_pos (by omega) (by omega)
  · exact ramseyNumber_pos (by omega) (by omega)

theorem not_ramseyProperty_of_lt_ramseyNumber {n r s : Nat} (h : n < ramseyNumber r s) :
    ¬ RamseyProperty n r s := by
  classical
  unfold ramseyNumber at h
  exact Nat.find_min (exists_ramseyProperty r s) h

theorem lt_ramseyNumber_of_not_ramseyProperty {n r s : Nat}
    (hnot : ¬ RamseyProperty n r s) :
    n < ramseyNumber r s := by
  classical
  by_contra h
  have hle : ramseyNumber r s ≤ n := Nat.le_of_not_gt h
  exact hnot (ramseyProperty_mono_vertices hle (ramseyNumber_spec r s))

theorem not_ramseyProperty_iff_lt_ramseyNumber {n r s : Nat} :
    ¬ RamseyProperty n r s ↔ n < ramseyNumber r s := by
  constructor
  · exact lt_ramseyNumber_of_not_ramseyProperty
  · exact not_ramseyProperty_of_lt_ramseyNumber

theorem succ_le_ramseyNumber_of_not_ramseyProperty {n r s : Nat}
    (hnot : ¬ RamseyProperty n r s) :
    n + 1 ≤ ramseyNumber r s := by
  have hlt := lt_ramseyNumber_of_not_ramseyProperty hnot
  omega

theorem RamseyLowerCertificate.lt_ramseyNumber {n r s : Nat}
    (cert : RamseyLowerCertificate n r s) :
    n < ramseyNumber r s :=
  lt_ramseyNumber_of_not_ramseyProperty cert.not_ramseyProperty

theorem RamseyLowerCertificate.succ_le_ramseyNumber {n r s : Nat}
    (cert : RamseyLowerCertificate n r s) :
    n + 1 ≤ ramseyNumber r s :=
  succ_le_ramseyNumber_of_not_ramseyProperty cert.not_ramseyProperty

theorem RamseyLowerCertificate.not_ramseyProperty_of_le {m n r s : Nat}
    (cert : RamseyLowerCertificate n r s) (hmn : m ≤ n) :
    ¬ RamseyProperty m r s :=
  not_ramseyProperty_of_le_vertices hmn cert.not_ramseyProperty

theorem RamseyLowerCertificate.lt_ramseyNumber_of_le {m n r s : Nat}
    (cert : RamseyLowerCertificate n r s) (hmn : m ≤ n) :
    m < ramseyNumber r s :=
  lt_ramseyNumber_of_not_ramseyProperty (cert.not_ramseyProperty_of_le hmn)

theorem RamseyLowerCertificate.succ_le_ramseyNumber_of_le {m n r s : Nat}
    (cert : RamseyLowerCertificate n r s) (hmn : m ≤ n) :
    m + 1 ≤ ramseyNumber r s :=
  succ_le_ramseyNumber_of_not_ramseyProperty (cert.not_ramseyProperty_of_le hmn)

theorem RamseyEdgeListCertificate.lt_ramseyNumber {n r s : Nat}
    (cert : RamseyEdgeListCertificate n r s) :
    n < ramseyNumber r s :=
  lt_ramseyNumber_of_not_ramseyProperty cert.not_ramseyProperty

theorem RamseyEdgeListCertificate.succ_le_ramseyNumber {n r s : Nat}
    (cert : RamseyEdgeListCertificate n r s) :
    n + 1 ≤ ramseyNumber r s :=
  succ_le_ramseyNumber_of_not_ramseyProperty cert.not_ramseyProperty

theorem RamseyEdgeListCertificate.not_ramseyProperty_of_le {m n r s : Nat}
    (cert : RamseyEdgeListCertificate n r s) (hmn : m ≤ n) :
    ¬ RamseyProperty m r s :=
  not_ramseyProperty_of_le_vertices hmn cert.not_ramseyProperty

theorem RamseyEdgeListCertificate.lt_ramseyNumber_of_le {m n r s : Nat}
    (cert : RamseyEdgeListCertificate n r s) (hmn : m ≤ n) :
    m < ramseyNumber r s :=
  lt_ramseyNumber_of_not_ramseyProperty (cert.not_ramseyProperty_of_le hmn)

theorem RamseyEdgeListCertificate.succ_le_ramseyNumber_of_le {m n r s : Nat}
    (cert : RamseyEdgeListCertificate n r s) (hmn : m ≤ n) :
    m + 1 ≤ ramseyNumber r s :=
  succ_le_ramseyNumber_of_not_ramseyProperty (cert.not_ramseyProperty_of_le hmn)

theorem lt_ramseyNumber_of_lowerCertificate {n r s : Nat}
    (cert : RamseyLowerCertificate n r s) :
    n < ramseyNumber r s :=
  cert.lt_ramseyNumber

theorem succ_le_ramseyNumber_of_lowerCertificate {n r s : Nat}
    (cert : RamseyLowerCertificate n r s) :
    n + 1 ≤ ramseyNumber r s :=
  cert.succ_le_ramseyNumber

theorem not_ramseyProperty_of_le_of_lowerCertificate {m n r s : Nat}
    (cert : RamseyLowerCertificate n r s) (hmn : m ≤ n) :
    ¬ RamseyProperty m r s :=
  cert.not_ramseyProperty_of_le hmn

theorem lt_ramseyNumber_of_le_of_lowerCertificate {m n r s : Nat}
    (cert : RamseyLowerCertificate n r s) (hmn : m ≤ n) :
    m < ramseyNumber r s :=
  cert.lt_ramseyNumber_of_le hmn

theorem succ_le_ramseyNumber_of_le_of_lowerCertificate {m n r s : Nat}
    (cert : RamseyLowerCertificate n r s) (hmn : m ≤ n) :
    m + 1 ≤ ramseyNumber r s :=
  cert.succ_le_ramseyNumber_of_le hmn

theorem lt_ramseyNumber_of_edgeListCertificate {n r s : Nat}
    (cert : RamseyEdgeListCertificate n r s) :
    n < ramseyNumber r s :=
  cert.lt_ramseyNumber

theorem succ_le_ramseyNumber_of_edgeListCertificate {n r s : Nat}
    (cert : RamseyEdgeListCertificate n r s) :
    n + 1 ≤ ramseyNumber r s :=
  cert.succ_le_ramseyNumber

theorem not_ramseyProperty_of_le_of_edgeListCertificate {m n r s : Nat}
    (cert : RamseyEdgeListCertificate n r s) (hmn : m ≤ n) :
    ¬ RamseyProperty m r s :=
  cert.not_ramseyProperty_of_le hmn

theorem lt_ramseyNumber_of_le_of_edgeListCertificate {m n r s : Nat}
    (cert : RamseyEdgeListCertificate n r s) (hmn : m ≤ n) :
    m < ramseyNumber r s :=
  cert.lt_ramseyNumber_of_le hmn

theorem succ_le_ramseyNumber_of_le_of_edgeListCertificate {m n r s : Nat}
    (cert : RamseyEdgeListCertificate n r s) (hmn : m ≤ n) :
    m + 1 ≤ ramseyNumber r s :=
  cert.succ_le_ramseyNumber_of_le hmn

theorem ramseyNumber_eq_succ_of_not_ramseyProperty_of_ramseyProperty {n r s : Nat}
    (hnot : ¬ RamseyProperty n r s) (hprop : RamseyProperty (n + 1) r s) :
    ramseyNumber r s = n + 1 :=
  le_antisymm (ramseyNumber_le_of_ramseyProperty hprop)
    (succ_le_ramseyNumber_of_not_ramseyProperty hnot)

theorem ramseyNumber_eq_of_lowerBound_of_ramseyProperty {n r s : Nat}
    (hlower : n ≤ ramseyNumber r s) (hprop : RamseyProperty n r s) :
    ramseyNumber r s = n :=
  le_antisymm (ramseyNumber_le_of_ramseyProperty hprop) hlower

theorem ramseyNumber_eq_of_not_ramseyProperty_of_ramseyProperty_of_le_succ
    {lower upper r s : Nat}
    (hnot : ¬ RamseyProperty lower r s) (hprop : RamseyProperty upper r s)
    (hupper : upper ≤ lower + 1) :
    ramseyNumber r s = upper :=
  ramseyNumber_eq_of_lowerBound_of_ramseyProperty
    (le_trans hupper (succ_le_ramseyNumber_of_not_ramseyProperty hnot)) hprop

theorem ramseyNumber_bounds_of_not_ramseyProperty_of_ramseyProperty
    {lower upper r s : Nat}
    (hnot : ¬ RamseyProperty lower r s) (hprop : RamseyProperty upper r s) :
    lower + 1 ≤ ramseyNumber r s ∧ ramseyNumber r s ≤ upper :=
  ⟨succ_le_ramseyNumber_of_not_ramseyProperty hnot,
    ramseyNumber_le_of_ramseyProperty hprop⟩

theorem RamseyLowerCertificate.ramseyNumber_eq_succ {n r s : Nat}
    (cert : RamseyLowerCertificate n r s) (hprop : RamseyProperty (n + 1) r s) :
    ramseyNumber r s = n + 1 :=
  ramseyNumber_eq_succ_of_not_ramseyProperty_of_ramseyProperty cert.not_ramseyProperty hprop

theorem RamseyLowerCertificate.ramseyNumber_bounds {lower upper r s : Nat}
    (cert : RamseyLowerCertificate lower r s) (hprop : RamseyProperty upper r s) :
    lower + 1 ≤ ramseyNumber r s ∧ ramseyNumber r s ≤ upper :=
  ramseyNumber_bounds_of_not_ramseyProperty_of_ramseyProperty
    cert.not_ramseyProperty hprop

theorem RamseyLowerCertificate.ramseyNumber_eq_of_ramseyProperty_of_le_succ
    {lower upper r s : Nat}
    (cert : RamseyLowerCertificate lower r s) (hprop : RamseyProperty upper r s)
    (hupper : upper ≤ lower + 1) :
    ramseyNumber r s = upper :=
  ramseyNumber_eq_of_not_ramseyProperty_of_ramseyProperty_of_le_succ
    cert.not_ramseyProperty hprop hupper

theorem RamseyEdgeListCertificate.ramseyNumber_eq_succ {n r s : Nat}
    (cert : RamseyEdgeListCertificate n r s) (hprop : RamseyProperty (n + 1) r s) :
    ramseyNumber r s = n + 1 :=
  ramseyNumber_eq_succ_of_not_ramseyProperty_of_ramseyProperty cert.not_ramseyProperty hprop

theorem RamseyEdgeListCertificate.ramseyNumber_bounds {lower upper r s : Nat}
    (cert : RamseyEdgeListCertificate lower r s) (hprop : RamseyProperty upper r s) :
    lower + 1 ≤ ramseyNumber r s ∧ ramseyNumber r s ≤ upper :=
  ramseyNumber_bounds_of_not_ramseyProperty_of_ramseyProperty
    cert.not_ramseyProperty hprop

theorem RamseyEdgeListCertificate.ramseyNumber_eq_of_ramseyProperty_of_le_succ
    {lower upper r s : Nat}
    (cert : RamseyEdgeListCertificate lower r s) (hprop : RamseyProperty upper r s)
    (hupper : upper ≤ lower + 1) :
    ramseyNumber r s = upper :=
  ramseyNumber_eq_of_not_ramseyProperty_of_ramseyProperty_of_le_succ
    cert.not_ramseyProperty hprop hupper

theorem ramseyNumber_eq_succ_of_lowerCertificate {n r s : Nat}
    (cert : RamseyLowerCertificate n r s) (hprop : RamseyProperty (n + 1) r s) :
    ramseyNumber r s = n + 1 :=
  cert.ramseyNumber_eq_succ hprop

theorem ramseyNumber_bounds_of_lowerCertificate {lower upper r s : Nat}
    (cert : RamseyLowerCertificate lower r s) (hprop : RamseyProperty upper r s) :
    lower + 1 ≤ ramseyNumber r s ∧ ramseyNumber r s ≤ upper :=
  cert.ramseyNumber_bounds hprop

theorem ramseyNumber_eq_of_ramseyProperty_of_le_succ_of_lowerCertificate
    {lower upper r s : Nat}
    (cert : RamseyLowerCertificate lower r s) (hprop : RamseyProperty upper r s)
    (hupper : upper ≤ lower + 1) :
    ramseyNumber r s = upper :=
  cert.ramseyNumber_eq_of_ramseyProperty_of_le_succ hprop hupper

theorem ramseyNumber_eq_succ_of_edgeListCertificate {n r s : Nat}
    (cert : RamseyEdgeListCertificate n r s) (hprop : RamseyProperty (n + 1) r s) :
    ramseyNumber r s = n + 1 :=
  cert.ramseyNumber_eq_succ hprop

theorem ramseyNumber_bounds_of_edgeListCertificate {lower upper r s : Nat}
    (cert : RamseyEdgeListCertificate lower r s) (hprop : RamseyProperty upper r s) :
    lower + 1 ≤ ramseyNumber r s ∧ ramseyNumber r s ≤ upper :=
  cert.ramseyNumber_bounds hprop

theorem ramseyNumber_eq_of_ramseyProperty_of_le_succ_of_edgeListCertificate
    {lower upper r s : Nat}
    (cert : RamseyEdgeListCertificate lower r s) (hprop : RamseyProperty upper r s)
    (hupper : upper ≤ lower + 1) :
    ramseyNumber r s = upper :=
  cert.ramseyNumber_eq_of_ramseyProperty_of_le_succ hprop hupper

theorem ramseyNumber_mono_cliqueSizes {redSmall redLarge blueSmall blueLarge : Nat}
    (hred : redSmall ≤ redLarge) (hblue : blueSmall ≤ blueLarge) :
    ramseyNumber redSmall blueSmall ≤ ramseyNumber redLarge blueLarge :=
  ramseyNumber_le_of_ramseyProperty
    (ramseyProperty_mono_cliqueSizes hred hblue
      (ramseyNumber_spec redLarge blueLarge))

theorem ramseyNumber_mono_left {redSmall redLarge blueSize : Nat}
    (hred : redSmall ≤ redLarge) :
    ramseyNumber redSmall blueSize ≤ ramseyNumber redLarge blueSize :=
  ramseyNumber_mono_cliqueSizes hred le_rfl

theorem ramseyNumber_mono_right {redSize blueSmall blueLarge : Nat}
    (hblue : blueSmall ≤ blueLarge) :
    ramseyNumber redSize blueSmall ≤ ramseyNumber redSize blueLarge :=
  ramseyNumber_mono_cliqueSizes le_rfl hblue

theorem ramseyNumber_le_binomialBound (r s : Nat) :
    ramseyNumber r s ≤ ramseyBinomialBound r s := by
  classical
  exact ramseyNumber_le_of_ramseyProperty (ramsey_upper_bound r s)

theorem ramseyProperty_two_left (s : Nat) : RamseyProperty s 2 s := by
  intro C
  classical
  by_cases hfree : (colorGraph C TwoColor.red).CliqueFree 2
  · right
    have hbot : colorGraph C TwoColor.red = ⊥ := SimpleGraph.cliqueFree_two.mp hfree
    refine ⟨Finset.univ, ?_⟩
    constructor
    · intro v _ w _ hvw
      rcases top_twoColoring_mem_red_or_blue_neighborSet C hvw with hred | hblue
      · rw [mem_colorNeighborSet_iff] at hred
        rw [hbot] at hred
        simp at hred
      · simpa using hblue
    · simp
  · left
    rw [SimpleGraph.CliqueFree] at hfree
    push Not at hfree
    rcases hfree with ⟨t, ht⟩
    exact ⟨t, ht⟩

theorem not_ramseyProperty_lt_two_left {n s : Nat} (hn : n < s) :
    ¬ RamseyProperty n 2 s := by
  have hred : (⊥ : SimpleGraph (Fin n)).CliqueFree 2 :=
    SimpleGraph.cliqueFree_bot le_rfl
  have hblue : (⊥ : SimpleGraph (Fin n))ᶜ.CliqueFree s := by
    exact SimpleGraph.cliqueFree_of_card_lt (G := (⊥ : SimpleGraph (Fin n))ᶜ)
      (by simpa using hn)
  exact not_ramseyProperty_of_cliqueFree_graph (⊥ : SimpleGraph (Fin n)) hred hblue

theorem ramseyNumber_two_left (s : Nat) : ramseyNumber 2 s = s := by
  classical
  rw [ramseyNumber, Nat.find_eq_iff (exists_ramseyProperty 2 s)]
  exact ⟨ramseyProperty_two_left s, by
    intro n hn
    exact not_ramseyProperty_lt_two_left hn⟩

theorem ramseyProperty_two_right (r : Nat) : RamseyProperty r r 2 := by
  intro C
  classical
  by_cases hfree : (colorGraph C TwoColor.blue).CliqueFree 2
  · left
    have hbot : colorGraph C TwoColor.blue = ⊥ := SimpleGraph.cliqueFree_two.mp hfree
    refine ⟨Finset.univ, ?_⟩
    constructor
    · intro v _ w _ hvw
      rcases top_twoColoring_mem_red_or_blue_neighborSet C hvw with hred | hblue
      · simpa using hred
      · rw [mem_colorNeighborSet_iff] at hblue
        rw [hbot] at hblue
        simp at hblue
    · simp
  · right
    rw [SimpleGraph.CliqueFree] at hfree
    push Not at hfree
    rcases hfree with ⟨t, ht⟩
    exact ⟨t, ht⟩

theorem not_ramseyProperty_lt_two_right {n r : Nat} (hn : n < r) :
    ¬ RamseyProperty n r 2 := by
  have hred : (⊤ : SimpleGraph (Fin n)).CliqueFree r := by
    exact SimpleGraph.cliqueFree_of_card_lt (G := (⊤ : SimpleGraph (Fin n))) (by simpa using hn)
  have hblue : (⊤ : SimpleGraph (Fin n))ᶜ.CliqueFree 2 := by
    simp
  exact not_ramseyProperty_of_cliqueFree_graph (⊤ : SimpleGraph (Fin n)) hred hblue

theorem ramseyNumber_two_right (r : Nat) : ramseyNumber r 2 = r := by
  classical
  rw [ramseyNumber, Nat.find_eq_iff (exists_ramseyProperty r 2)]
  exact ⟨ramseyProperty_two_right r, by
    intro n hn
    exact not_ramseyProperty_lt_two_right hn⟩

theorem ramseyNumber_three_succ_le (s : Nat) :
    ramseyNumber 3 (s + 2) ≤ ramseyNumber 3 (s + 1) + (s + 2) := by
  have h := ramseyNumber_recursive_bound 1 s
  simpa [ramseyNumber_two_left, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

theorem ramseyNumber_three_succ_le_of_even (s : Nat)
    (hsEven : Even (s + 2)) (hprevEven : Even (ramseyNumber 3 (s + 1))) :
    ramseyNumber 3 (s + 2) ≤ ramseyNumber 3 (s + 1) + (s + 2) - 1 := by
  have h := ramseyNumber_recursive_bound_even 1 s
    (by simpa [ramseyNumber_two_left] using hsEven) hprevEven
  simpa [ramseyNumber_two_left, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

end FiniteRamsey
