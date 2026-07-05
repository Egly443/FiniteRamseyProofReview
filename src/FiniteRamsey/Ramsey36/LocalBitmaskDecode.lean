import FiniteRamsey.Ramsey36.LocalBitmaskCore

/-!
# Ramsey R(3,6): local obstruction bitmask decoding

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

theorem ramseyThreeSixLocalBitEdges_to_allowedEdgeList :
    ramseyThreeSixLocalBitEdges.map ramseyThreeSixLocalBitEdgeToEdge =
      ramseyThreeSixLocalAllowedEdgeList := by
  native_decide

theorem ramseyThreeSixLocalBit_eq_two_pow (i : Nat) :
    ramseyThreeSixLocalBit i = 2 ^ i := by
  simp [ramseyThreeSixLocalBit, Nat.shiftLeft_eq]

theorem ramseyThreeSixLocalBit_testBit (i j : Nat) :
    (ramseyThreeSixLocalBit i).testBit j = decide (i = j) := by
  by_cases hij : i = j
  · subst j
    simp [ramseyThreeSixLocalBit_eq_two_pow]
  · simp [ramseyThreeSixLocalBit_eq_two_pow,
      Nat.testBit_two_pow_of_ne hij, hij]

theorem ramseyThreeSixLocalBitmaskContainsAll_bit_iff_testBit
    (m i : Nat) :
    ramseyThreeSixLocalBitmaskContainsAll m
        (ramseyThreeSixLocalBit i) = true ↔
      m.testBit i = true := by
  simp [ramseyThreeSixLocalBitmaskContainsAll,
    ramseyThreeSixLocalBit_eq_two_pow, Nat.and_two_pow]

def ramseyThreeSixLocalBitmaskSubmask (m target : Nat) : Prop :=
  ∀ i : Nat, m.testBit i = true → target.testBit i = true

theorem ramseyThreeSixLocalBitmaskSubmask_zero (target : Nat) :
    ramseyThreeSixLocalBitmaskSubmask 0 target := by
  intro i h
  simp at h

theorem ramseyThreeSixLocalBitmaskContainsAll_of_submask
    {m target t : Nat}
    (hsub : ramseyThreeSixLocalBitmaskSubmask m target)
    (hcontains : ramseyThreeSixLocalBitmaskContainsAll m t = true) :
    ramseyThreeSixLocalBitmaskContainsAll target t = true := by
  rw [ramseyThreeSixLocalBitmaskContainsAll, beq_iff_eq] at hcontains ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  change (target &&& t).testBit i = t.testBit i
  rw [Nat.testBit_land]
  by_cases ht : t.testBit i = true
  · have hm : m.testBit i = true := by
      have hbit : (m &&& t).testBit i = true := by
        change (Nat.land m t).testBit i = true
        rw [hcontains]
        exact ht
      rw [Nat.testBit_land, ht] at hbit
      simpa using hbit
    rw [hsub i hm, ht]
    simp
  · have htFalse : t.testBit i = false := Bool.eq_false_iff.mpr ht
    rw [htFalse]
    simp

theorem ramseyThreeSixLocalBitmaskSubmask_lor_bit
    {m target k : Nat}
    (hsub : ramseyThreeSixLocalBitmaskSubmask m target)
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit k) = true) :
    ramseyThreeSixLocalBitmaskSubmask
      (Nat.lor m (ramseyThreeSixLocalBit k)) target := by
  intro i hi
  change (m ||| ramseyThreeSixLocalBit k).testBit i = true at hi
  rw [Nat.testBit_lor] at hi
  by_cases hm : m.testBit i = true
  · exact hsub i hm
  · have hmFalse : m.testBit i = false := Bool.eq_false_iff.mpr hm
    rw [hmFalse] at hi
    have hbit : (ramseyThreeSixLocalBit k).testBit i = true := by
      simpa using hi
    have hki : k = i := by
      rw [ramseyThreeSixLocalBit_testBit] at hbit
      exact of_decide_eq_true hbit
    have htarget :
        target.testBit k = true :=
      (ramseyThreeSixLocalBitmaskContainsAll_bit_iff_testBit target k).mp
        htake
    simpa [hki] using htarget

theorem ramseyThreeSixLocalBitmaskSubmask_of_containsAll
    {small big : Nat}
    (hcontains : ramseyThreeSixLocalBitmaskContainsAll big small = true) :
    ramseyThreeSixLocalBitmaskSubmask small big := by
  rw [ramseyThreeSixLocalBitmaskContainsAll, beq_iff_eq] at hcontains
  intro i hsmall
  have hbit : (big &&& small).testBit i = true := by
    change (Nat.land big small).testBit i = true
    rw [hcontains]
    exact hsmall
  rw [Nat.testBit_land, hsmall] at hbit
  simpa using hbit

theorem ramseyThreeSixLocalEdgeListFromBitmask_subset_of_submask
    {small big : Nat}
    (hsub : ramseyThreeSixLocalBitmaskSubmask small big) :
    ∀ p ∈ ramseyThreeSixLocalEdgeListFromBitmask small,
      p ∈ ramseyThreeSixLocalEdgeListFromBitmask big := by
  intro p hp
  unfold ramseyThreeSixLocalEdgeListFromBitmask at hp ⊢
  rw [List.mem_map] at hp ⊢
  rcases hp with ⟨b, hbfilter, hbp⟩
  rw [List.mem_filter] at hbfilter
  rcases hbfilter with ⟨hbEdges, hsmall⟩
  refine ⟨b, ?_, hbp⟩
  rw [List.mem_filter]
  exact ⟨hbEdges,
    ramseyThreeSixLocalBitmaskContainsAll_of_submask hsub hsmall⟩

theorem ramseyThreeSixLocalAdjFromEdgeListFromBitmask_mono
    {small big : Nat}
    (hsub : ramseyThreeSixLocalBitmaskSubmask small big)
    {i j : Fin 12}
    (hadj :
      ramseyThreeSixLocalAdjFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask small) i j = true) :
    ramseyThreeSixLocalAdjFromEdgeList
      (ramseyThreeSixLocalEdgeListFromBitmask big) i j = true := by
  unfold ramseyThreeSixLocalAdjFromEdgeList at hadj ⊢
  by_cases hij : i = j
  · simp [hij] at hadj
  · by_cases hlt : i.val < j.val
    · simp [hij, hlt] at hadj ⊢
      exact ramseyThreeSixLocalEdgeListFromBitmask_subset_of_submask
        hsub (i, j) hadj
    · simp [hij, hlt] at hadj ⊢
      exact ramseyThreeSixLocalEdgeListFromBitmask_subset_of_submask
        hsub (j, i) hadj

theorem ramseyThreeSixLocalBitmaskHasRedTriangle_false_of_submask
    {triangles : List Nat} {m target : Nat}
    (hsub : ramseyThreeSixLocalBitmaskSubmask m target)
    (htarget :
      ramseyThreeSixLocalBitmaskHasRedTriangle triangles target = false) :
    ramseyThreeSixLocalBitmaskHasRedTriangle triangles m = false := by
  unfold ramseyThreeSixLocalBitmaskHasRedTriangle at htarget ⊢
  rw [List.any_eq_false] at htarget ⊢
  intro t ht hcontains
  have htargetContains :=
    ramseyThreeSixLocalBitmaskContainsAll_of_submask hsub hcontains
  have htargetFalse := htarget t ht
  rw [htargetContains] at htargetFalse
  simp at htargetFalse

def ramseyThreeSixLocalBitmaskTriangleMaskWitnessCheck : Bool :=
  ramseyThreeSixLocalBitmaskTriangleMasks.all fun t =>
    decide <| ∃ a b c : Fin 12,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ramseyThreeSixLocalAdjFromEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask t) a b = true ∧
        ramseyThreeSixLocalAdjFromEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask t) a c = true ∧
        ramseyThreeSixLocalAdjFromEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask t) b c = true

theorem ramseyThreeSixLocalBitmaskTriangleMaskWitnessCheck_true :
    ramseyThreeSixLocalBitmaskTriangleMaskWitnessCheck = true := by
  native_decide

theorem ramseyThreeSixLocalBitmaskTriangleMaskWitness_of_mem
    {t : Nat} (ht : t ∈ ramseyThreeSixLocalBitmaskTriangleMasks) :
    ∃ a b c : Fin 12,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ramseyThreeSixLocalAdjFromEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask t) a b = true ∧
        ramseyThreeSixLocalAdjFromEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask t) a c = true ∧
        ramseyThreeSixLocalAdjFromEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask t) b c = true := by
  have hcheck := ramseyThreeSixLocalBitmaskTriangleMaskWitnessCheck_true
  unfold ramseyThreeSixLocalBitmaskTriangleMaskWitnessCheck at hcheck
  rw [List.all_eq_true] at hcheck
  exact of_decide_eq_true (hcheck t ht)

theorem ramseyThreeSixLocalBitmaskHasRedTriangle_forcedTriangleFromEdgeList
    {m : Nat}
    (hred :
      ramseyThreeSixLocalBitmaskHasRedTriangle
        ramseyThreeSixLocalBitmaskTriangleMasks m = true) :
    ramseyThreeSixLocalHasTriangleFromEdgeList
      (ramseyThreeSixLocalEdgeListFromBitmask m) = true := by
  unfold ramseyThreeSixLocalBitmaskHasRedTriangle at hred
  rw [List.any_eq_true] at hred
  rcases hred with ⟨t, ht, hcontains⟩
  have hsub : ramseyThreeSixLocalBitmaskSubmask t m :=
    ramseyThreeSixLocalBitmaskSubmask_of_containsAll hcontains
  rcases ramseyThreeSixLocalBitmaskTriangleMaskWitness_of_mem ht with
    ⟨a, b, c, hab, hac, hbc, habt, hact, hbct⟩
  unfold ramseyThreeSixLocalHasTriangleFromEdgeList
  rw [decide_eq_true_eq]
  exact ⟨a, b, c, hab, hac, hbc,
    ramseyThreeSixLocalAdjFromEdgeListFromBitmask_mono hsub habt,
    ramseyThreeSixLocalAdjFromEdgeListFromBitmask_mono hsub hact,
    ramseyThreeSixLocalAdjFromEdgeListFromBitmask_mono hsub hbct⟩

theorem ramseyThreeSixLocalBitmaskHasRedTriangle_false_of_edgeList_triangle_false
    {m : Nat}
    (htri :
      ramseyThreeSixLocalHasTriangleFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask m) = false) :
    ramseyThreeSixLocalBitmaskHasRedTriangle
      ramseyThreeSixLocalBitmaskTriangleMasks m = false := by
  apply Bool.eq_false_iff.mpr
  intro hred
  have htriTrue :=
    ramseyThreeSixLocalBitmaskHasRedTriangle_forcedTriangleFromEdgeList hred
  rw [htri] at htriTrue
  simp at htriTrue

theorem ramseyThreeSixLocalBitmaskDisjoint_bit_false
    {m t k : Nat}
    (hdisj : ramseyThreeSixLocalBitmaskDisjoint m t = true)
    (ht : ramseyThreeSixLocalBitmaskContainsAll t
        (ramseyThreeSixLocalBit k) = true) :
    ramseyThreeSixLocalBitmaskContainsAll m
        (ramseyThreeSixLocalBit k) = false := by
  rw [ramseyThreeSixLocalBitmaskContainsAll_bit_iff_testBit] at ht
  rw [ramseyThreeSixLocalBitmaskDisjoint, beq_iff_eq] at hdisj
  have hmfalse : m.testBit k = false := by
    by_cases hm : m.testBit k = true
    · have hlandBit : (Nat.land m t).testBit k = true := by
        change (m &&& t).testBit k = true
        rw [Nat.testBit_land, hm, ht]
        simp
      rw [hdisj] at hlandBit
      simp at hlandBit
    · exact Bool.eq_false_iff.mpr hm
  apply Bool.eq_false_iff.mpr
  intro hcontains
  have hmtrue :=
    (ramseyThreeSixLocalBitmaskContainsAll_bit_iff_testBit m k).mp
      hcontains
  rw [hmfalse] at hmtrue
  simp at hmtrue

def ramseyThreeSixLocalBitmaskFiveMaskWitnessCheck : Bool :=
  ramseyThreeSixLocalBitmaskFiveMasks.all fun t =>
    decide <| ∃ S ∈ (Finset.univ : Finset (Fin 12)).powersetCard 5,
      ∀ b ∈ ramseyThreeSixLocalBitEdges,
        (ramseyThreeSixLocalBitEdgeToEdge b).1 ∈ S →
        (ramseyThreeSixLocalBitEdgeToEdge b).2 ∈ S →
        ramseyThreeSixLocalBitmaskContainsAll t
          (ramseyThreeSixLocalBit
            (ramseyThreeSixLocalBitEdgeIndex b)) = true

theorem ramseyThreeSixLocalBitmaskFiveMaskWitnessCheck_true :
    ramseyThreeSixLocalBitmaskFiveMaskWitnessCheck = true := by
  native_decide

theorem ramseyThreeSixLocalBitmaskFiveMaskWitness_of_mem
    {t : Nat} (ht : t ∈ ramseyThreeSixLocalBitmaskFiveMasks) :
    ∃ S ∈ (Finset.univ : Finset (Fin 12)).powersetCard 5,
      ∀ b ∈ ramseyThreeSixLocalBitEdges,
        (ramseyThreeSixLocalBitEdgeToEdge b).1 ∈ S →
        (ramseyThreeSixLocalBitEdgeToEdge b).2 ∈ S →
        ramseyThreeSixLocalBitmaskContainsAll t
          (ramseyThreeSixLocalBit
            (ramseyThreeSixLocalBitEdgeIndex b)) = true := by
  have hcheck := ramseyThreeSixLocalBitmaskFiveMaskWitnessCheck_true
  unfold ramseyThreeSixLocalBitmaskFiveMaskWitnessCheck at hcheck
  rw [List.all_eq_true] at hcheck
  exact of_decide_eq_true (hcheck t ht)

theorem ramseyThreeSixLocalBitmaskHasBlueFive_forcedBlueFiveFromEdgeList
    {m : Nat}
    (hblue :
      ramseyThreeSixLocalBitmaskHasBlueFive
        ramseyThreeSixLocalBitmaskFiveMasks m = true) :
    ramseyThreeSixLocalForcedBlueFiveFromEdgeList
      (ramseyThreeSixLocalEdgeListFromBitmask m) [] = true := by
  unfold ramseyThreeSixLocalBitmaskHasBlueFive at hblue
  rw [List.any_eq_true] at hblue
  rcases hblue with ⟨t, ht, hdisj⟩
  rcases ramseyThreeSixLocalBitmaskFiveMaskWitness_of_mem ht with
    ⟨S, hS, hcover⟩
  unfold ramseyThreeSixLocalForcedBlueFiveFromEdgeList
  rw [decide_eq_true_eq]
  refine ⟨S, hS, ?_⟩
  intro i hi j hj hij
  constructor
  · unfold ramseyThreeSixLocalAdjFromEdgeList
    by_cases hlt : i.val < j.val
    · simp [hij, hlt]
      intro hmem
      unfold ramseyThreeSixLocalEdgeListFromBitmask at hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b, hbfilter, hbpair⟩
      rw [List.mem_filter] at hbfilter
      rcases hbfilter with ⟨hb, hmb⟩
      have htbit :
          ramseyThreeSixLocalBitmaskContainsAll t
            (ramseyThreeSixLocalBit
              (ramseyThreeSixLocalBitEdgeIndex b)) = true :=
        hcover b hb (by simpa [hbpair] using hi)
          (by simpa [hbpair] using hj)
      have hmbFalse :=
        ramseyThreeSixLocalBitmaskDisjoint_bit_false hdisj htbit
      rw [hmb] at hmbFalse
      simp at hmbFalse
    · simp [hij, hlt]
      intro hmem
      unfold ramseyThreeSixLocalEdgeListFromBitmask at hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b, hbfilter, hbpair⟩
      rw [List.mem_filter] at hbfilter
      rcases hbfilter with ⟨hb, hmb⟩
      have htbit :
          ramseyThreeSixLocalBitmaskContainsAll t
            (ramseyThreeSixLocalBit
              (ramseyThreeSixLocalBitEdgeIndex b)) = true :=
        hcover b hb (by simpa [hbpair] using hj)
          (by simpa [hbpair] using hi)
      have hmbFalse :=
        ramseyThreeSixLocalBitmaskDisjoint_bit_false hdisj htbit
      rw [hmb] at hmbFalse
      simp at hmbFalse
  · simp [ramseyThreeSixLocalAdjFromEdgeList, hij]

theorem ramseyThreeSixLocalBitmaskHasBlueFive_false_of_forcedBlueFiveFromEdgeList_false
    {m : Nat}
    (hforced :
      ramseyThreeSixLocalForcedBlueFiveFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask m) [] = false) :
    ramseyThreeSixLocalBitmaskHasBlueFive
      ramseyThreeSixLocalBitmaskFiveMasks m = false := by
  apply Bool.eq_false_iff.mpr
  intro hblue
  have hforcedTrue :=
    ramseyThreeSixLocalBitmaskHasBlueFive_forcedBlueFiveFromEdgeList hblue
  rw [hforced] at hforcedTrue
  simp at hforcedTrue

def ramseyThreeSixLocalEdgeMaskBitEdgeCheck : Bool :=
  ramseyThreeSixLocalAllowedEdgeList.all fun p =>
    ramseyThreeSixLocalBitEdges.all fun b =>
      decide <|
        (ramseyThreeSixLocalBitmaskEdgeMask p).testBit
            (ramseyThreeSixLocalBitEdgeIndex b) =
          decide (p = ramseyThreeSixLocalBitEdgeToEdge b)

theorem ramseyThreeSixLocalEdgeMaskBitEdgeCheck_true :
    ramseyThreeSixLocalEdgeMaskBitEdgeCheck = true := by
  native_decide

theorem ramseyThreeSixLocalEdgeMask_testBit_bitEdge_of_mem
    {p : RamseyThreeSixLocalEdge} {b : RamseyThreeSixLocalBitEdge}
    (hp : p ∈ ramseyThreeSixLocalAllowedEdgeList)
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskEdgeMask p).testBit
        (ramseyThreeSixLocalBitEdgeIndex b) =
      decide (p = ramseyThreeSixLocalBitEdgeToEdge b) := by
  have hcheck := ramseyThreeSixLocalEdgeMaskBitEdgeCheck_true
  unfold ramseyThreeSixLocalEdgeMaskBitEdgeCheck at hcheck
  rw [List.all_eq_true] at hcheck
  have hpcheck := hcheck p hp
  rw [List.all_eq_true] at hpcheck
  exact of_decide_eq_true (hpcheck b hb)

theorem ramseyThreeSixLocalEdgeMask_testBit_bitEdge_eq_true_iff
    {p : RamseyThreeSixLocalEdge} {b : RamseyThreeSixLocalBitEdge}
    (hp : p ∈ ramseyThreeSixLocalAllowedEdgeList)
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskEdgeMask p).testBit
        (ramseyThreeSixLocalBitEdgeIndex b) = true ↔
      p = ramseyThreeSixLocalBitEdgeToEdge b := by
  rw [ramseyThreeSixLocalEdgeMask_testBit_bitEdge_of_mem hp hb]
  simp

theorem ramseyThreeSixLocalBitmaskOfEdgeList_foldl_testBit
    (E : List RamseyThreeSixLocalEdge) (m i : Nat) :
    (E.foldl
        (fun m e => Nat.lor m (ramseyThreeSixLocalBitmaskEdgeMask e))
        m).testBit i =
      (m.testBit i ||
        E.any fun e => (ramseyThreeSixLocalBitmaskEdgeMask e).testBit i) := by
  induction E generalizing m with
  | nil =>
      simp
  | cons e es ih =>
      rw [List.foldl]
      rw [ih]
      change (((m ||| ramseyThreeSixLocalBitmaskEdgeMask e).testBit i) ||
          es.any fun e => (ramseyThreeSixLocalBitmaskEdgeMask e).testBit i) =
        (m.testBit i ||
          (e :: es).any fun e => (ramseyThreeSixLocalBitmaskEdgeMask e).testBit i)
      rw [Nat.testBit_lor]
      simp [Bool.or_assoc]

theorem ramseyThreeSixLocalBitmaskOfEdgeList_testBit
    (E : List RamseyThreeSixLocalEdge) (i : Nat) :
    (ramseyThreeSixLocalBitmaskOfEdgeList E).testBit i =
      (E.any fun e => (ramseyThreeSixLocalBitmaskEdgeMask e).testBit i) := by
  unfold ramseyThreeSixLocalBitmaskOfEdgeList
  simpa using ramseyThreeSixLocalBitmaskOfEdgeList_foldl_testBit E 0 i

theorem ramseyThreeSixLocalBitmaskOfEdgeList_testBit_bitEdge
    (E : List RamseyThreeSixLocalEdge)
    (hE : ∀ p ∈ E, p ∈ ramseyThreeSixLocalAllowedEdgeList)
    {b : RamseyThreeSixLocalBitEdge}
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskOfEdgeList E).testBit
        (ramseyThreeSixLocalBitEdgeIndex b) =
      decide (ramseyThreeSixLocalBitEdgeToEdge b ∈ E) := by
  rw [ramseyThreeSixLocalBitmaskOfEdgeList_testBit]
  induction E with
  | nil =>
      simp
  | cons p ps ih =>
      have hp : p ∈ ramseyThreeSixLocalAllowedEdgeList := hE p (by simp)
      have hps : ∀ q ∈ ps, q ∈ ramseyThreeSixLocalAllowedEdgeList := by
        intro q hq
        exact hE q (by simp [hq])
      have hpbit :=
        ramseyThreeSixLocalEdgeMask_testBit_bitEdge_of_mem
          (p := p) (b := b) hp hb
      have ih' := ih hps
      simp [hpbit, ih', List.mem_cons, eq_comm]

theorem ramseyThreeSixLocalBitmaskOfEdgeList_contains_bitEdge
    (E : List RamseyThreeSixLocalEdge)
    (hE : ∀ p ∈ E, p ∈ ramseyThreeSixLocalAllowedEdgeList)
    {b : RamseyThreeSixLocalBitEdge}
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    ramseyThreeSixLocalBitmaskContainsAll
        (ramseyThreeSixLocalBitmaskOfEdgeList E)
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex b)) = true ↔
      ramseyThreeSixLocalBitEdgeToEdge b ∈ E := by
  rw [ramseyThreeSixLocalBitmaskContainsAll_bit_iff_testBit]
  rw [ramseyThreeSixLocalBitmaskOfEdgeList_testBit_bitEdge E hE hb]
  simp

theorem ramseyThreeSixLocalBitmaskOfEdgeList_contains_bitEdge_eq_decide
    (E : List RamseyThreeSixLocalEdge)
    (hE : ∀ p ∈ E, p ∈ ramseyThreeSixLocalAllowedEdgeList)
    {b : RamseyThreeSixLocalBitEdge}
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    ramseyThreeSixLocalBitmaskContainsAll
        (ramseyThreeSixLocalBitmaskOfEdgeList E)
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex b)) =
      decide (ramseyThreeSixLocalBitEdgeToEdge b ∈ E) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact ramseyThreeSixLocalBitmaskOfEdgeList_contains_bitEdge E hE hb

theorem ramseyThreeSixLocalBitmaskSelectedIncidentCount_eq_remainingFromGraph
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (i : Fin 12) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G))
        ramseyThreeSixLocalBitEdgeOrder i.val =
      ramseyThreeSixLocalRemainingIncidentCountFromEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G) i := by
  let E := ramseyThreeSixLocalEdgeListFromGraph G
  have hE : ∀ p ∈ E, p ∈ ramseyThreeSixLocalAllowedEdgeList := by
    intro p hp
    exact ramseyThreeSixLocalEdgeListFromGraph_mem_allowed G p hp
  change
    ramseyThreeSixLocalBitmaskSelectedIncidentCount
        (ramseyThreeSixLocalBitmaskOfEdgeList E)
        ramseyThreeSixLocalBitEdgeOrder i.val =
      ramseyThreeSixLocalRemainingIncidentCountFromEdgeList E i
  let Q : RamseyThreeSixLocalEdge → Bool := fun p =>
    decide (p ∈ E) &&
      (decide (p.1.val = i.val) || decide (p.2.val = i.val))
  have hfilter :
      ramseyThreeSixLocalBitmaskSelectedIncidentCount
          (ramseyThreeSixLocalBitmaskOfEdgeList E)
          ramseyThreeSixLocalBitEdgeOrder i.val =
        (ramseyThreeSixLocalBitEdgeOrder.filter fun e =>
          Q (ramseyThreeSixLocalBitEdgeToEdge e)).length := by
    unfold ramseyThreeSixLocalBitmaskSelectedIncidentCount
    congr 1
    apply List.filter_congr
    intro e he
    have hb : e ∈ ramseyThreeSixLocalBitEdges :=
      ramseyThreeSixLocalBitEdgeOrder_mem_bitEdges e he
    have hleftlt :
        ramseyThreeSixLocalBitEdgeLeft e < 12 :=
      ramseyThreeSixLocalBitEdge_left_lt_twelve e hb
    have hrightlt :
        ramseyThreeSixLocalBitEdgeRight e < 12 :=
      ramseyThreeSixLocalBitEdge_right_lt_twelve e hb
    rw [ramseyThreeSixLocalBitmaskOfEdgeList_contains_bitEdge_eq_decide
      E hE hb]
    simp [Q, ramseyThreeSixLocalBitEdgeToEdge,
      ramseyThreeSixLocalFin12OfNat,
      Nat.mod_eq_of_lt hleftlt, Nat.mod_eq_of_lt hrightlt]
  rw [hfilter]
  rw [ramseyThreeSixLocalBitEdgeOrder_filter_length_eq_allowedEdgeList_filter Q]
  unfold ramseyThreeSixLocalRemainingIncidentCountFromEdgeList
  dsimp [E, Q]
  unfold ramseyThreeSixLocalEdgeListFromGraph
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro p hp
  simp [hp, ramseyThreeSixLocalDecideFin12ValEq, Bool.and_comm]

theorem ramseyThreeSixLocalBitmaskSelectedIncidentCount_eq_localTargetDegree_of_admissible
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G)
    (i : Fin 12) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G))
        ramseyThreeSixLocalBitEdgeOrder i.val =
      ramseyThreeSixLocalTargetDegree i := by
  rw [ramseyThreeSixLocalBitmaskSelectedIncidentCount_eq_remainingFromGraph G i]
  rw [ramseyThreeSixLocalRemainingIncidentCountFromGraph_eq_degree G hG.1 i]
  exact hG.2.1 i

theorem ramseyThreeSixLocalBitmaskSelectedIncidentCount_eq_targetDegree_of_admissible
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ∀ v ∈ List.range 12,
      ramseyThreeSixLocalBitmaskSelectedIncidentCount
          (ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromGraph G))
          ramseyThreeSixLocalBitEdgeOrder v =
        ramseyThreeSixLocalBitmaskTargetDegree v := by
  intro v hv
  have hvlt : v < 12 := by
    simpa [List.mem_range] using hv
  let i : Fin 12 := ⟨v, hvlt⟩
  have hlocal :=
    ramseyThreeSixLocalBitmaskSelectedIncidentCount_eq_localTargetDegree_of_admissible
      G hG i
  have htarget := ramseyThreeSixLocalBitmaskTargetDegree_eq_localTargetDegree i
  simpa [i, htarget] using hlocal

theorem ramseyThreeSixLocalEdgeListFromBitmask_bitmaskOfEdgeList_eq_filter
    (E : List RamseyThreeSixLocalEdge)
    (hE : ∀ p ∈ E, p ∈ ramseyThreeSixLocalAllowedEdgeList) :
    ramseyThreeSixLocalEdgeListFromBitmask
        (ramseyThreeSixLocalBitmaskOfEdgeList E) =
      ramseyThreeSixLocalAllowedEdgeList.filter fun p => decide (p ∈ E) := by
  unfold ramseyThreeSixLocalEdgeListFromBitmask
  rw [← ramseyThreeSixLocalBitEdges_to_allowedEdgeList]
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro b hb
  apply Bool.eq_iff_iff.mpr
  simpa using ramseyThreeSixLocalBitmaskOfEdgeList_contains_bitEdge E hE hb

theorem ramseyThreeSixLocalGraphFromEdgeList_allowedFilter_eq
    (E : List RamseyThreeSixLocalEdge)
    (hE : ∀ p ∈ E, p ∈ ramseyThreeSixLocalAllowedEdgeList) :
    ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalAllowedEdgeList.filter fun p => decide (p ∈ E)) =
      ramseyThreeSixLocalGraphFromEdgeList E := by
  ext i j
  rw [ramseyThreeSixLocalGraphFromEdgeList_adj_iff,
    ramseyThreeSixLocalGraphFromEdgeList_adj_iff]
  unfold ramseyThreeSixLocalAdjFromEdgeList
  by_cases hij : i = j
  · subst j
    simp
  · by_cases hlt : i.val < j.val
    · simp [hij, hlt]
      exact fun h => hE (i, j) h
    · simp [hij, hlt]
      exact fun h => hE (j, i) h

theorem ramseyThreeSixLocalGraphFromEdgeList_decode_bitmaskOfEdgeList_eq
    (E : List RamseyThreeSixLocalEdge)
    (hE : ∀ p ∈ E, p ∈ ramseyThreeSixLocalAllowedEdgeList) :
    ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask
          (ramseyThreeSixLocalBitmaskOfEdgeList E)) =
      ramseyThreeSixLocalGraphFromEdgeList E := by
  rw [ramseyThreeSixLocalEdgeListFromBitmask_bitmaskOfEdgeList_eq_filter E hE]
  exact ramseyThreeSixLocalGraphFromEdgeList_allowedFilter_eq E hE

theorem ramseyThreeSixLocalDecodedGraph_eq_graphFromEdgeListFromGraph
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] :
    ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask
          (ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromGraph G))) =
      ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G) := by
  exact ramseyThreeSixLocalGraphFromEdgeList_decode_bitmaskOfEdgeList_eq
    (ramseyThreeSixLocalEdgeListFromGraph G)
    (ramseyThreeSixLocalEdgeListFromGraph_mem_allowed G)

theorem ramseyThreeSixLocalBitmaskHasRedTriangle_target_false_of_admissible
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalBitmaskHasRedTriangle
      ramseyThreeSixLocalBitmaskTriangleMasks
      (ramseyThreeSixLocalBitmaskOfEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G)) = false := by
  apply ramseyThreeSixLocalBitmaskHasRedTriangle_false_of_edgeList_triangle_false
  apply ramseyThreeSixLocalHasTriangleFromEdgeList_false_of_graphCliqueFree
  rw [ramseyThreeSixLocalDecodedGraph_eq_graphFromEdgeListFromGraph]
  rw [ramseyThreeSixLocalGraphFromEdgeListFromGraph_eq_of_admissible G hG]
  exact hG.2.2.1

theorem ramseyThreeSixLocalBitmaskCandidateMasks_decode_eq :
    ramseyThreeSixLocalBitmaskCandidateMasks.map
        ramseyThreeSixLocalEdgeListFromBitmask =
      ramseyThreeSixLocalCandidateEdgeLists := by
  native_decide

theorem ramseyThreeSixLocalBitmaskCandidateMasks_decodeWitness :
    ∀ m ∈ ramseyThreeSixLocalBitmaskCandidateMasks,
      ramseyThreeSixLocalEdgeListFromBitmask m ∈
          ramseyThreeSixLocalCandidateEdgeLists ∧
        ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromBitmask m) = m ∧
          ramseyThreeSixLocalMixedBlueObstructionFromEdgeList
            (ramseyThreeSixLocalEdgeListFromBitmask m) := by
  intro m hm
  have hbool :
      ∀ m ∈ ramseyThreeSixLocalBitmaskCandidateMasks,
        ramseyThreeSixLocalEdgeListFromBitmask m ∈
            ramseyThreeSixLocalCandidateEdgeLists ∧
          ramseyThreeSixLocalBitmaskOfEdgeList
              (ramseyThreeSixLocalEdgeListFromBitmask m) = m ∧
            ramseyThreeSixLocalMixedBlueObstructionFromEdgeListBool
              (ramseyThreeSixLocalEdgeListFromBitmask m) = true := by
    native_decide
  rcases hbool m hm with ⟨hmem, hmask, hobs⟩
  exact ⟨hmem, hmask,
    ramseyThreeSixLocalMixedBlueObstructionFromEdgeList_of_bool hobs⟩

theorem ramseyThreeSixLocalBitmaskCandidateMasks_decodeWitness_of_bool
    {m : Nat} (hm : ramseyThreeSixLocalBitmaskIsCandidate m = true) :
    ramseyThreeSixLocalEdgeListFromBitmask m ∈
        ramseyThreeSixLocalCandidateEdgeLists ∧
      ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask m) = m ∧
        ramseyThreeSixLocalMixedBlueObstructionFromEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask m) :=
  ramseyThreeSixLocalBitmaskCandidateMasks_decodeWitness m
    (ramseyThreeSixLocalBitmaskIsCandidate_iff_mem.mp hm)

theorem ramseyThreeSixLocalBitmaskCandidateMasks_decodeGraphWitness
    (m : Nat) (hm : m ∈ ramseyThreeSixLocalBitmaskCandidateMasks) :
    ramseyThreeSixLocalEdgeListFromBitmask m ∈
        ramseyThreeSixLocalCandidateEdgeLists ∧
      ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask m) = m ∧
        ramseyThreeSixLocalMixedBlueObstruction
          (ramseyThreeSixLocalGraphFromEdgeList
            (ramseyThreeSixLocalEdgeListFromBitmask m)) := by
  rcases ramseyThreeSixLocalBitmaskCandidateMasks_decodeWitness m hm with
    ⟨hmem, hmask, hobs⟩
  exact ⟨hmem, hmask,
    ramseyThreeSixLocalMixedBlueObstruction_graph_of_edgeList hobs⟩

theorem ramseyThreeSixLocalBitmaskCandidateMasks_decodeGraphWitness_of_bool
    {m : Nat} (hm : ramseyThreeSixLocalBitmaskIsCandidate m = true) :
    ramseyThreeSixLocalEdgeListFromBitmask m ∈
        ramseyThreeSixLocalCandidateEdgeLists ∧
      ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask m) = m ∧
        ramseyThreeSixLocalMixedBlueObstruction
          (ramseyThreeSixLocalGraphFromEdgeList
            (ramseyThreeSixLocalEdgeListFromBitmask m)) :=
  ramseyThreeSixLocalBitmaskCandidateMasks_decodeGraphWitness m
    (ramseyThreeSixLocalBitmaskIsCandidate_iff_mem.mp hm)

theorem ramseyThreeSixLocalBitmaskCandidateMasks_decodeWitness_of_edgeListBool
    (E : List RamseyThreeSixLocalEdge)
    (hm : ramseyThreeSixLocalBitmaskIsCandidate
        (ramseyThreeSixLocalBitmaskOfEdgeList E) = true) :
    ramseyThreeSixLocalEdgeListFromBitmask
        (ramseyThreeSixLocalBitmaskOfEdgeList E) ∈
          ramseyThreeSixLocalCandidateEdgeLists ∧
      ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask
            (ramseyThreeSixLocalBitmaskOfEdgeList E)) =
            ramseyThreeSixLocalBitmaskOfEdgeList E ∧
        ramseyThreeSixLocalMixedBlueObstructionFromEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask
            (ramseyThreeSixLocalBitmaskOfEdgeList E)) :=
  ramseyThreeSixLocalBitmaskCandidateMasks_decodeWitness_of_bool hm

theorem ramseyThreeSixLocalBitmaskCandidateMasks_decodeGraphWitness_of_edgeListBool
    (E : List RamseyThreeSixLocalEdge)
    (hm : ramseyThreeSixLocalBitmaskIsCandidate
        (ramseyThreeSixLocalBitmaskOfEdgeList E) = true) :
    ramseyThreeSixLocalEdgeListFromBitmask
        (ramseyThreeSixLocalBitmaskOfEdgeList E) ∈
          ramseyThreeSixLocalCandidateEdgeLists ∧
      ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask
            (ramseyThreeSixLocalBitmaskOfEdgeList E)) =
            ramseyThreeSixLocalBitmaskOfEdgeList E ∧
        ramseyThreeSixLocalMixedBlueObstruction
          (ramseyThreeSixLocalGraphFromEdgeList
            (ramseyThreeSixLocalEdgeListFromBitmask
              (ramseyThreeSixLocalBitmaskOfEdgeList E))) :=
  ramseyThreeSixLocalBitmaskCandidateMasks_decodeGraphWitness_of_bool hm

theorem ramseyThreeSixLocalDecodedCandidateGraphObstruction_of_edgeListBool
    (E : List RamseyThreeSixLocalEdge)
    (hm : ramseyThreeSixLocalBitmaskIsCandidate
        (ramseyThreeSixLocalBitmaskOfEdgeList E) = true) :
    ramseyThreeSixLocalMixedBlueObstruction
      (ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask
          (ramseyThreeSixLocalBitmaskOfEdgeList E))) :=
  (ramseyThreeSixLocalBitmaskCandidateMasks_decodeGraphWitness_of_edgeListBool
    E hm).2.2

theorem ramseyThreeSixLocalDecodedCandidateGraphObstruction_of_graphEdgeListBool
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hm : ramseyThreeSixLocalBitmaskIsCandidate
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G)) = true) :
    ramseyThreeSixLocalMixedBlueObstruction
      (ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask
          (ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromGraph G)))) :=
  ramseyThreeSixLocalDecodedCandidateGraphObstruction_of_edgeListBool
    (ramseyThreeSixLocalEdgeListFromGraph G) hm

theorem ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_candidateBitmask_of_decodeGraph_eq
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G)
    (hm : ramseyThreeSixLocalBitmaskIsCandidate
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G)) = true)
    (hdecode :
      ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask
          (ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromGraph G))) =
        ramseyThreeSixLocalGraphFromEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G)) :
    ramseyThreeSixLocalMixedBlueObstruction G := by
  have hobs :=
    ramseyThreeSixLocalDecodedCandidateGraphObstruction_of_graphEdgeListBool
      G hm
  rw [hdecode] at hobs
  simpa [ramseyThreeSixLocalGraphFromEdgeListFromGraph_eq_of_admissible G hG]
    using hobs

theorem ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_candidateBitmask
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G)
    (hm : ramseyThreeSixLocalBitmaskIsCandidate
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G)) = true) :
    ramseyThreeSixLocalMixedBlueObstruction G :=
  ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_candidateBitmask_of_decodeGraph_eq
    G hG hm (ramseyThreeSixLocalDecodedGraph_eq_graphFromEdgeListFromGraph G)

end FiniteRamsey
