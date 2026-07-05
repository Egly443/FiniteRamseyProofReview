import FiniteRamsey.Ramsey36.LocalBitmaskDecode

/-!
# Ramsey R(3,6): local obstruction bitmask coverage

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

theorem ramseyThreeSixLocalBitmaskCoverageAux_nil_terminal
    (triangles fives : List Nat) (m : Nat) (d r : List Nat)
    (hbranch :
      ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false)
    (hcov :
      ramseyThreeSixLocalBitmaskCoverageAux triangles fives m d r [] = true) :
    ramseyThreeSixLocalBitmaskHasBlueFive fives m ||
      ramseyThreeSixLocalBitmaskIsCandidate m = true := by
  simpa [ramseyThreeSixLocalBitmaskCoverageAux, hbranch] using hcov

theorem ramseyThreeSixLocalBitmaskCoverageAux_cons_include
    (triangles fives : List Nat) (m : Nat) (d r : List Nat)
    (e : RamseyThreeSixLocalBitEdge) (es : List RamseyThreeSixLocalBitEdge)
    (hbranch :
      ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false)
    (hcov :
      ramseyThreeSixLocalBitmaskCoverageAux triangles fives m d r (e :: es) =
        true) :
    ramseyThreeSixLocalBitmaskCoverageAux triangles fives
        (Nat.lor m (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex e)))
        (ramseyThreeSixLocalBitmaskIncEdgeDegrees d e)
        (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e)
        es = true := by
  unfold ramseyThreeSixLocalBitmaskCoverageAux at hcov
  rw [hbranch] at hcov
  exact (Bool.and_eq_true_iff.mp hcov).1

theorem ramseyThreeSixLocalBitmaskCoverageAux_cons_exclude
    (triangles fives : List Nat) (m : Nat) (d r : List Nat)
    (e : RamseyThreeSixLocalBitEdge) (es : List RamseyThreeSixLocalBitEdge)
    (hbranch :
      ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false)
    (hcov :
      ramseyThreeSixLocalBitmaskCoverageAux triangles fives m d r (e :: es) =
        true) :
    ramseyThreeSixLocalBitmaskCoverageAux triangles fives m d
        (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e) es = true := by
  unfold ramseyThreeSixLocalBitmaskCoverageAux at hcov
  rw [hbranch] at hcov
  exact (Bool.and_eq_true_iff.mp hcov).2

def ramseyThreeSixLocalBitmaskCoveragePathAux
    (target : Nat) (triangles fives : List Nat) :
    Nat → List Nat → List Nat → List RamseyThreeSixLocalBitEdge → Bool
  | m, d, r, [] =>
      if ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r then
        true
      else
        ramseyThreeSixLocalBitmaskHasBlueFive fives m ||
          ramseyThreeSixLocalBitmaskIsCandidate m
  | m, d, r, e :: es =>
      if ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r then
        true
      else
        let r' := ramseyThreeSixLocalBitmaskDecEdgeRemaining r e
        if ramseyThreeSixLocalBitmaskContainsAll target
            (ramseyThreeSixLocalBit (ramseyThreeSixLocalBitEdgeIndex e)) then
          let d' := ramseyThreeSixLocalBitmaskIncEdgeDegrees d e
          ramseyThreeSixLocalBitmaskCoveragePathAux target triangles fives
            (Nat.lor m (ramseyThreeSixLocalBit
              (ramseyThreeSixLocalBitEdgeIndex e)))
            d' r' es
        else
          ramseyThreeSixLocalBitmaskCoveragePathAux target triangles fives
            m d r' es

theorem ramseyThreeSixLocalBitmaskCoveragePathAux_of_coverageAux
    (target : Nat) (triangles fives : List Nat)
    (m : Nat) (d r : List Nat) (es : List RamseyThreeSixLocalBitEdge)
    (hcov :
      ramseyThreeSixLocalBitmaskCoverageAux triangles fives m d r es =
        true) :
    ramseyThreeSixLocalBitmaskCoveragePathAux target triangles fives
      m d r es = true := by
  induction es generalizing m d r with
  | nil =>
      unfold ramseyThreeSixLocalBitmaskCoveragePathAux
      by_cases hbranch :
          ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = true
      · simp [hbranch]
      · have hbranchFalse :
            ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false :=
          Bool.eq_false_iff.mpr hbranch
        have hterminal :=
          ramseyThreeSixLocalBitmaskCoverageAux_nil_terminal
            triangles fives m d r hbranchFalse hcov
        simpa [hbranchFalse] using hterminal
  | cons e es ih =>
      unfold ramseyThreeSixLocalBitmaskCoveragePathAux
      by_cases hbranch :
          ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = true
      · simp [hbranch]
      · have hbranchFalse :
            ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false :=
          Bool.eq_false_iff.mpr hbranch
        have hinclude :=
          ramseyThreeSixLocalBitmaskCoverageAux_cons_include
            triangles fives m d r e es hbranchFalse hcov
        have hexclude :=
          ramseyThreeSixLocalBitmaskCoverageAux_cons_exclude
            triangles fives m d r e es hbranchFalse hcov
        by_cases htake :
            ramseyThreeSixLocalBitmaskContainsAll target
              (ramseyThreeSixLocalBit
                (ramseyThreeSixLocalBitEdgeIndex e)) = true
        · have hchild :=
            ih
              (Nat.lor m (ramseyThreeSixLocalBit
                (ramseyThreeSixLocalBitEdgeIndex e)))
              (ramseyThreeSixLocalBitmaskIncEdgeDegrees d e)
              (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e)
              hinclude
          simpa [hbranchFalse, htake] using hchild
        · have htakeFalse :
              ramseyThreeSixLocalBitmaskContainsAll target
                (ramseyThreeSixLocalBit
                  (ramseyThreeSixLocalBitEdgeIndex e)) = false :=
            Bool.eq_false_iff.mpr htake
          have hchild :=
            ih m d
              (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e)
              hexclude
          simp [hbranchFalse, htakeFalse, hchild]

theorem ramseyThreeSixLocalBitmaskCoveragePathAux_cons_include
    (target : Nat) (triangles fives : List Nat)
    (m : Nat) (d r : List Nat)
    (e : RamseyThreeSixLocalBitEdge) (es : List RamseyThreeSixLocalBitEdge)
    (hbranch :
      ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false)
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex e)) = true)
    (hpath :
      ramseyThreeSixLocalBitmaskCoveragePathAux target triangles fives
        m d r (e :: es) = true) :
    ramseyThreeSixLocalBitmaskCoveragePathAux target triangles fives
      (Nat.lor m (ramseyThreeSixLocalBit
        (ramseyThreeSixLocalBitEdgeIndex e)))
      (ramseyThreeSixLocalBitmaskIncEdgeDegrees d e)
      (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e)
      es = true := by
  unfold ramseyThreeSixLocalBitmaskCoveragePathAux at hpath
  simpa [hbranch, htake] using hpath

theorem ramseyThreeSixLocalBitmaskCoveragePathAux_cons_exclude
    (target : Nat) (triangles fives : List Nat)
    (m : Nat) (d r : List Nat)
    (e : RamseyThreeSixLocalBitEdge) (es : List RamseyThreeSixLocalBitEdge)
    (hbranch :
      ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false)
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex e)) = false)
    (hpath :
      ramseyThreeSixLocalBitmaskCoveragePathAux target triangles fives
        m d r (e :: es) = true) :
    ramseyThreeSixLocalBitmaskCoveragePathAux target triangles fives
      m d
      (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e)
      es = true := by
  unfold ramseyThreeSixLocalBitmaskCoveragePathAux at hpath
  simpa [hbranch, htake] using hpath

theorem ramseyThreeSixLocalBitmaskCoveragePathAux_nil_candidate
    (target : Nat) (triangles fives : List Nat)
    (m : Nat) (d r : List Nat)
    (hbranch :
      ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false)
    (hblue :
      ramseyThreeSixLocalBitmaskHasBlueFive fives m = false)
    (hpath :
      ramseyThreeSixLocalBitmaskCoveragePathAux target triangles fives
        m d r [] = true) :
    ramseyThreeSixLocalBitmaskIsCandidate m = true := by
  unfold ramseyThreeSixLocalBitmaskCoveragePathAux at hpath
  simpa [hbranch, hblue] using hpath

theorem ramseyThreeSixLocalBitEdgeOrder_any_index_contains_eq
    (target : Nat) {b : RamseyThreeSixLocalBitEdge}
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitEdgeOrder.any fun e =>
      ramseyThreeSixLocalBitmaskContainsAll target
          (ramseyThreeSixLocalBit
            (ramseyThreeSixLocalBitEdgeIndex e)) &&
        decide (ramseyThreeSixLocalBitEdgeIndex e =
          ramseyThreeSixLocalBitEdgeIndex b)) =
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex b)) := by
  by_cases htarget :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex b)) = true
  · rw [htarget]
    rw [List.any_eq_true]
    rcases ramseyThreeSixLocalExists_order_index_eq_of_mem_bitEdges hb with
      ⟨e, he, hidx⟩
    refine ⟨e, he, ?_⟩
    simp [hidx, htarget]
  · have htargetFalse :
        ramseyThreeSixLocalBitmaskContainsAll target
          (ramseyThreeSixLocalBit
            (ramseyThreeSixLocalBitEdgeIndex b)) = false :=
      Bool.eq_false_iff.mpr htarget
    rw [htargetFalse]
    rw [List.any_eq_false]
    intro e _he
    by_cases hidx :
        ramseyThreeSixLocalBitEdgeIndex e =
          ramseyThreeSixLocalBitEdgeIndex b
    · simp [hidx, htargetFalse]
    · simp [hidx]

def ramseyThreeSixLocalBitmaskCoveragePathStateAux
    (target : Nat) :
    Nat → List Nat → List Nat → List RamseyThreeSixLocalBitEdge →
      Nat × List Nat × List Nat
  | m, d, r, [] => (m, d, r)
  | m, d, r, e :: es =>
      let r' := ramseyThreeSixLocalBitmaskDecEdgeRemaining r e
      if ramseyThreeSixLocalBitmaskContainsAll target
          (ramseyThreeSixLocalBit (ramseyThreeSixLocalBitEdgeIndex e)) then
        let d' := ramseyThreeSixLocalBitmaskIncEdgeDegrees d e
        ramseyThreeSixLocalBitmaskCoveragePathStateAux target
          (Nat.lor m (ramseyThreeSixLocalBit
            (ramseyThreeSixLocalBitEdgeIndex e)))
          d' r' es
      else
        ramseyThreeSixLocalBitmaskCoveragePathStateAux target m d r' es

theorem ramseyThreeSixLocalBitmaskCoveragePathStateAux_fst_testBit
    (target m : Nat) (d r : List Nat)
    (es : List RamseyThreeSixLocalBitEdge) (i : Nat) :
    (ramseyThreeSixLocalBitmaskCoveragePathStateAux target
        m d r es).1.testBit i =
      (m.testBit i ||
        es.any fun e =>
          ramseyThreeSixLocalBitmaskContainsAll target
              (ramseyThreeSixLocalBit
                (ramseyThreeSixLocalBitEdgeIndex e)) &&
            decide (ramseyThreeSixLocalBitEdgeIndex e = i)) := by
  induction es generalizing m d r with
  | nil =>
      simp [ramseyThreeSixLocalBitmaskCoveragePathStateAux]
  | cons e es ih =>
      unfold ramseyThreeSixLocalBitmaskCoveragePathStateAux
      by_cases htake :
          ramseyThreeSixLocalBitmaskContainsAll target
            (ramseyThreeSixLocalBit
              (ramseyThreeSixLocalBitEdgeIndex e)) = true
      · rw [htake]
        simp [htake, ih, ramseyThreeSixLocalBit_testBit, Bool.or_assoc]
      · have htakeFalse :
            ramseyThreeSixLocalBitmaskContainsAll target
              (ramseyThreeSixLocalBit
                (ramseyThreeSixLocalBitEdgeIndex e)) = false :=
          Bool.eq_false_iff.mpr htake
        simp [htakeFalse, ih]

def ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux
    (target : Nat) (triangles : List Nat) :
    Nat → List Nat → List Nat → List RamseyThreeSixLocalBitEdge → Bool
  | m, d, r, [] =>
      !ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r
  | m, d, r, e :: es =>
      if ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r then
        false
      else
        let r' := ramseyThreeSixLocalBitmaskDecEdgeRemaining r e
        if ramseyThreeSixLocalBitmaskContainsAll target
            (ramseyThreeSixLocalBit (ramseyThreeSixLocalBitEdgeIndex e)) then
          let d' := ramseyThreeSixLocalBitmaskIncEdgeDegrees d e
          ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux target triangles
            (Nat.lor m (ramseyThreeSixLocalBit
              (ramseyThreeSixLocalBitEdgeIndex e)))
            d' r' es
        else
          ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux target triangles
            m d r' es

theorem ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux_of_invariants
    (target : Nat) (triangles : List Nat)
    (htriTarget :
      ramseyThreeSixLocalBitmaskHasRedTriangle triangles target = false)
    (m : Nat) (d r : List Nat) (es : List RamseyThreeSixLocalBitEdge)
    (hsub : ramseyThreeSixLocalBitmaskSubmask m target)
    (hdlen : d.length = 12)
    (hrlen : r.length = 12)
    (hes : ∀ e ∈ es, e ∈ ramseyThreeSixLocalBitEdges)
    (hd :
      ∀ v ∈ List.range 12,
        d.getD v 0 +
            ramseyThreeSixLocalBitmaskSelectedIncidentCount target es v =
          ramseyThreeSixLocalBitmaskTargetDegree v)
    (hr :
      ∀ v ∈ List.range 12,
        r.getD v 0 =
          ramseyThreeSixLocalBitmaskIncidentCount es v) :
    ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux
      target triangles m d r es = true := by
  induction es generalizing m d r with
  | nil =>
      have hover :
          ramseyThreeSixLocalBitmaskOverDegree d = false := by
        apply ramseyThreeSixLocalBitmaskOverDegree_false_of_le
        intro v hv
        have hsum := hd v hv
        omega
      have hunder :
          ramseyThreeSixLocalBitmaskUnderDegree d r = false := by
        apply ramseyThreeSixLocalBitmaskUnderDegree_false_of_le
        intro v hv
        have hsum := hd v hv
        have hrange := hr v hv
        have hle :=
          ramseyThreeSixLocalBitmaskSelectedIncidentCount_le_incidentCount
            target [] v
        omega
      have htri :
          ramseyThreeSixLocalBitmaskHasRedTriangle triangles m = false :=
        ramseyThreeSixLocalBitmaskHasRedTriangle_false_of_submask
          hsub htriTarget
      have hbranch :
          ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false :=
        ramseyThreeSixLocalBitmaskBranchImpossible_false_of_parts
          triangles m d r hover hunder htri
      simp [ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux, hbranch]
  | cons e es ih =>
      have he : e ∈ ramseyThreeSixLocalBitEdges := hes e (by simp)
      have hesTail : ∀ e' ∈ es, e' ∈ ramseyThreeSixLocalBitEdges := by
        intro e' he'
        exact hes e' (by simp [he'])
      have hover :
          ramseyThreeSixLocalBitmaskOverDegree d = false := by
        apply ramseyThreeSixLocalBitmaskOverDegree_false_of_le
        intro v hv
        have hsum := hd v hv
        omega
      have hunder :
          ramseyThreeSixLocalBitmaskUnderDegree d r = false := by
        apply ramseyThreeSixLocalBitmaskUnderDegree_false_of_le
        intro v hv
        have hsum := hd v hv
        have hrange := hr v hv
        have hle :=
          ramseyThreeSixLocalBitmaskSelectedIncidentCount_le_incidentCount
            target (e :: es) v
        omega
      have htri :
          ramseyThreeSixLocalBitmaskHasRedTriangle triangles m = false :=
        ramseyThreeSixLocalBitmaskHasRedTriangle_false_of_submask
          hsub htriTarget
      have hbranch :
          ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false :=
        ramseyThreeSixLocalBitmaskBranchImpossible_false_of_parts
          triangles m d r hover hunder htri
      unfold ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux
      rw [hbranch]
      by_cases htake :
          ramseyThreeSixLocalBitmaskContainsAll target
            (ramseyThreeSixLocalBit
              (ramseyThreeSixLocalBitEdgeIndex e)) = true
      · rw [htake]
        apply ih
        · exact ramseyThreeSixLocalBitmaskSubmask_lor_bit hsub htake
        · rw [ramseyThreeSixLocalBitmaskIncEdgeDegrees_length, hdlen]
        · rw [ramseyThreeSixLocalBitmaskDecEdgeRemaining_length, hrlen]
        · exact hesTail
        · intro v hv
          have hvlt : v < 12 := by
            simpa [List.mem_range] using hv
          exact
            ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_add_selectedIncidentCount_tail_eq_of_cons
              d hdlen he target es htake hvlt (hd v hv)
        · intro v hv
          have hvlt : v < 12 := by
            simpa [List.mem_range] using hv
          exact ramseyThreeSixLocalBitmaskDecEdgeRemaining_getD_incidentCount_cons
            r hrlen he es hvlt (hr v hv)
      · have htakeFalse :
            ramseyThreeSixLocalBitmaskContainsAll target
              (ramseyThreeSixLocalBit
                (ramseyThreeSixLocalBitEdgeIndex e)) = false :=
          Bool.eq_false_iff.mpr htake
        rw [htakeFalse]
        apply ih
        · exact hsub
        · exact hdlen
        · rw [ramseyThreeSixLocalBitmaskDecEdgeRemaining_length, hrlen]
        · exact hesTail
        · intro v hv
          have hsum := hd v hv
          rw [ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_of_false
            target e es htakeFalse] at hsum
          exact hsum
        · intro v hv
          have hvlt : v < 12 := by
            simpa [List.mem_range] using hv
          exact ramseyThreeSixLocalBitmaskDecEdgeRemaining_getD_incidentCount_cons
            r hrlen he es hvlt (hr v hv)

theorem ramseyThreeSixLocalBitmaskCoveragePathAux_candidate_of_noPrune_noBlueTerminal
    (target : Nat) (triangles fives : List Nat)
    (m : Nat) (d r : List Nat) (es : List RamseyThreeSixLocalBitEdge)
    (hnoprune :
      ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux target triangles
        m d r es = true)
    (hblue :
      ramseyThreeSixLocalBitmaskHasBlueFive fives
        (ramseyThreeSixLocalBitmaskCoveragePathStateAux target
          m d r es).1 = false)
    (hpath :
      ramseyThreeSixLocalBitmaskCoveragePathAux target triangles fives
        m d r es = true) :
    ramseyThreeSixLocalBitmaskIsCandidate
      (ramseyThreeSixLocalBitmaskCoveragePathStateAux target
        m d r es).1 = true := by
  induction es generalizing m d r with
  | nil =>
      unfold ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux at hnoprune
      unfold ramseyThreeSixLocalBitmaskCoveragePathStateAux at hblue ⊢
      by_cases hbranch :
          ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = true
      · simp [hbranch] at hnoprune
      · have hbranchFalse :
            ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false :=
          Bool.eq_false_iff.mpr hbranch
        exact ramseyThreeSixLocalBitmaskCoveragePathAux_nil_candidate
          target triangles fives m d r hbranchFalse hblue hpath
  | cons e es ih =>
      unfold ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux at hnoprune
      unfold ramseyThreeSixLocalBitmaskCoveragePathStateAux at hblue ⊢
      by_cases hbranch :
          ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = true
      · simp [hbranch] at hnoprune
      · have hbranchFalse :
            ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false :=
          Bool.eq_false_iff.mpr hbranch
        by_cases htake :
            ramseyThreeSixLocalBitmaskContainsAll target
              (ramseyThreeSixLocalBit
                (ramseyThreeSixLocalBitEdgeIndex e)) = true
        · have hpathChild :=
            ramseyThreeSixLocalBitmaskCoveragePathAux_cons_include
              target triangles fives m d r e es
              hbranchFalse htake hpath
          have hnopruneChild :
              ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux
                target triangles
                (Nat.lor m (ramseyThreeSixLocalBit
                  (ramseyThreeSixLocalBitEdgeIndex e)))
                (ramseyThreeSixLocalBitmaskIncEdgeDegrees d e)
                (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e)
                es = true := by
            simpa [hbranchFalse, htake] using hnoprune
          have hblueChild :
              ramseyThreeSixLocalBitmaskHasBlueFive fives
                (ramseyThreeSixLocalBitmaskCoveragePathStateAux target
                  (Nat.lor m (ramseyThreeSixLocalBit
                    (ramseyThreeSixLocalBitEdgeIndex e)))
                  (ramseyThreeSixLocalBitmaskIncEdgeDegrees d e)
                  (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e)
                  es).1 = false := by
            simpa [htake] using hblue
          have hchild :=
            ih
              (Nat.lor m (ramseyThreeSixLocalBit
                (ramseyThreeSixLocalBitEdgeIndex e)))
              (ramseyThreeSixLocalBitmaskIncEdgeDegrees d e)
              (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e)
              hnopruneChild hblueChild hpathChild
          simpa [htake] using hchild
        · have htakeFalse :
              ramseyThreeSixLocalBitmaskContainsAll target
                (ramseyThreeSixLocalBit
                  (ramseyThreeSixLocalBitEdgeIndex e)) = false :=
            Bool.eq_false_iff.mpr htake
          have hpathChild :=
            ramseyThreeSixLocalBitmaskCoveragePathAux_cons_exclude
              target triangles fives m d r e es
              hbranchFalse htakeFalse hpath
          have hnopruneChild :
              ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux
                target triangles m d
                (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e)
                es = true := by
            simpa [hbranchFalse, htakeFalse] using hnoprune
          have hblueChild :
              ramseyThreeSixLocalBitmaskHasBlueFive fives
                (ramseyThreeSixLocalBitmaskCoveragePathStateAux target
                  m d
                  (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e)
                  es).1 = false := by
            simpa [htakeFalse] using hblue
          have hchild :=
            ih m d
              (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e)
              hnopruneChild hblueChild hpathChild
          simpa [htakeFalse] using hchild

theorem ramseyThreeSixLocalBitmaskCoverageSearch_eq_true :
    ramseyThreeSixLocalBitmaskCoverageSearch = true := by
  native_decide

def ramseyThreeSixLocalBitmaskCoveragePath (target : Nat) : Bool :=
  ramseyThreeSixLocalBitmaskCoveragePathAux target
    ramseyThreeSixLocalBitmaskTriangleMasks
    ramseyThreeSixLocalBitmaskFiveMasks
    0
    ramseyThreeSixLocalBitmaskStartDegrees
    ramseyThreeSixLocalBitmaskStartRemainingDegrees
    ramseyThreeSixLocalBitEdgeOrder

theorem ramseyThreeSixLocalBitmaskCoveragePath_eq_true (target : Nat) :
    ramseyThreeSixLocalBitmaskCoveragePath target = true := by
  unfold ramseyThreeSixLocalBitmaskCoveragePath
  apply ramseyThreeSixLocalBitmaskCoveragePathAux_of_coverageAux
  simpa [ramseyThreeSixLocalBitmaskCoverageSearch] using
    ramseyThreeSixLocalBitmaskCoverageSearch_eq_true

def ramseyThreeSixLocalBitmaskCoveragePathState
    (target : Nat) : Nat × List Nat × List Nat :=
  ramseyThreeSixLocalBitmaskCoveragePathStateAux target
    0
    ramseyThreeSixLocalBitmaskStartDegrees
    ramseyThreeSixLocalBitmaskStartRemainingDegrees
    ramseyThreeSixLocalBitEdgeOrder

theorem ramseyThreeSixLocalBitmaskCoveragePath_edgeListFromBitmask_eq
    (target : Nat) :
    ramseyThreeSixLocalEdgeListFromBitmask
        (ramseyThreeSixLocalBitmaskCoveragePathState target).1 =
      ramseyThreeSixLocalEdgeListFromBitmask target := by
  unfold ramseyThreeSixLocalEdgeListFromBitmask
  congr 1
  apply List.filter_congr
  intro b hb
  apply Bool.eq_iff_iff.mpr
  let state := (ramseyThreeSixLocalBitmaskCoveragePathState target).1
  let bit := ramseyThreeSixLocalBit (ramseyThreeSixLocalBitEdgeIndex b)
  have hstateBit :
      state.testBit (ramseyThreeSixLocalBitEdgeIndex b) =
        ramseyThreeSixLocalBitmaskContainsAll target bit := by
    unfold state bit ramseyThreeSixLocalBitmaskCoveragePathState
    rw [ramseyThreeSixLocalBitmaskCoveragePathStateAux_fst_testBit]
    simp [ramseyThreeSixLocalBitEdgeOrder_any_index_contains_eq target hb]
  constructor
  · intro h
    have hbit :=
      (ramseyThreeSixLocalBitmaskContainsAll_bit_iff_testBit
        state (ramseyThreeSixLocalBitEdgeIndex b)).mp h
    rw [hstateBit] at hbit
    exact hbit
  · intro h
    apply (ramseyThreeSixLocalBitmaskContainsAll_bit_iff_testBit
      state (ramseyThreeSixLocalBitEdgeIndex b)).mpr
    rw [hstateBit]
    exact h

theorem ramseyThreeSixLocalBitmaskCoveragePath_decodedGraph_eq
    (target : Nat) :
    ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask
          (ramseyThreeSixLocalBitmaskCoveragePathState target).1) =
      ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask target) := by
  rw [ramseyThreeSixLocalBitmaskCoveragePath_edgeListFromBitmask_eq]

theorem ramseyThreeSixLocalForcedBlueFiveFromEdgeList_pathState_false_of_admissible
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalForcedBlueFiveFromEdgeList
      (ramseyThreeSixLocalEdgeListFromBitmask
        (ramseyThreeSixLocalBitmaskCoveragePathState
          (ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromGraph G))).1)
      [] = false := by
  apply ramseyThreeSixLocalForcedBlueFiveFromEdgeList_nil_false_of_graphComplCliqueFree
  rw [ramseyThreeSixLocalBitmaskCoveragePath_decodedGraph_eq]
  rw [ramseyThreeSixLocalDecodedGraph_eq_graphFromEdgeListFromGraph]
  rw [ramseyThreeSixLocalGraphFromEdgeListFromGraph_eq_of_admissible G hG]
  exact hG.2.2.2

theorem ramseyThreeSixLocalBitmaskCoveragePath_noBlueTerminal_of_admissible
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalBitmaskHasBlueFive
      ramseyThreeSixLocalBitmaskFiveMasks
      (ramseyThreeSixLocalBitmaskCoveragePathState
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G))).1 = false :=
  ramseyThreeSixLocalBitmaskHasBlueFive_false_of_forcedBlueFiveFromEdgeList_false
    (ramseyThreeSixLocalForcedBlueFiveFromEdgeList_pathState_false_of_admissible
      G hG)

def ramseyThreeSixLocalBitmaskCoveragePathNoPrune (target : Nat) : Bool :=
  ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux target
    ramseyThreeSixLocalBitmaskTriangleMasks
    0
    ramseyThreeSixLocalBitmaskStartDegrees
    ramseyThreeSixLocalBitmaskStartRemainingDegrees
    ramseyThreeSixLocalBitEdgeOrder

theorem ramseyThreeSixLocalBitmaskCoveragePathNoPrune_of_admissible
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalBitmaskCoveragePathNoPrune
      (ramseyThreeSixLocalBitmaskOfEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G)) = true := by
  unfold ramseyThreeSixLocalBitmaskCoveragePathNoPrune
  apply ramseyThreeSixLocalBitmaskCoveragePathNoPruneAux_of_invariants
  · exact ramseyThreeSixLocalBitmaskHasRedTriangle_target_false_of_admissible G hG
  · exact ramseyThreeSixLocalBitmaskSubmask_zero _
  · exact ramseyThreeSixLocalBitmaskStartDegrees_length
  · exact ramseyThreeSixLocalBitmaskStartRemainingDegrees_length
  · exact ramseyThreeSixLocalBitEdgeOrder_mem_bitEdges
  · intro v hv
    rw [ramseyThreeSixLocalBitmaskStartDegrees_eq_zero v hv]
    simp
    exact
      ramseyThreeSixLocalBitmaskSelectedIncidentCount_eq_targetDegree_of_admissible
        G hG v hv
  · exact ramseyThreeSixLocalBitmaskStartRemainingDegrees_eq_incidentCount_order

theorem ramseyThreeSixLocalBitmaskCoveragePath_candidate_of_noPrune_noBlueTerminal
    (target : Nat)
    (hnoprune :
      ramseyThreeSixLocalBitmaskCoveragePathNoPrune target = true)
    (hblue :
      ramseyThreeSixLocalBitmaskHasBlueFive
        ramseyThreeSixLocalBitmaskFiveMasks
        (ramseyThreeSixLocalBitmaskCoveragePathState target).1 = false) :
    ramseyThreeSixLocalBitmaskIsCandidate
      (ramseyThreeSixLocalBitmaskCoveragePathState target).1 = true := by
  unfold ramseyThreeSixLocalBitmaskCoveragePathNoPrune at hnoprune
  unfold ramseyThreeSixLocalBitmaskCoveragePathState at hblue ⊢
  exact
    ramseyThreeSixLocalBitmaskCoveragePathAux_candidate_of_noPrune_noBlueTerminal
      target
      ramseyThreeSixLocalBitmaskTriangleMasks
      ramseyThreeSixLocalBitmaskFiveMasks
      0
      ramseyThreeSixLocalBitmaskStartDegrees
      ramseyThreeSixLocalBitmaskStartRemainingDegrees
      ramseyThreeSixLocalBitEdgeOrder
      hnoprune
      hblue
      (by
        simpa [ramseyThreeSixLocalBitmaskCoveragePath] using
          ramseyThreeSixLocalBitmaskCoveragePath_eq_true target)

theorem ramseyThreeSixLocalDecodedPathCandidateGraphObstruction
    (target : Nat)
    (hm :
      ramseyThreeSixLocalBitmaskIsCandidate
        (ramseyThreeSixLocalBitmaskCoveragePathState target).1 = true) :
    ramseyThreeSixLocalMixedBlueObstruction
      (ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask target)) := by
  have hobs :=
    (ramseyThreeSixLocalBitmaskCandidateMasks_decodeGraphWitness_of_bool
      hm).2.2
  rw [ramseyThreeSixLocalBitmaskCoveragePath_decodedGraph_eq target] at hobs
  exact hobs

theorem ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_pathCandidate
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G)
    (hm :
      ramseyThreeSixLocalBitmaskIsCandidate
        (ramseyThreeSixLocalBitmaskCoveragePathState
          (ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromGraph G))).1 = true) :
    ramseyThreeSixLocalMixedBlueObstruction G := by
  have hobs :=
    ramseyThreeSixLocalDecodedPathCandidateGraphObstruction
      (ramseyThreeSixLocalBitmaskOfEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G))
      hm
  rw [ramseyThreeSixLocalDecodedGraph_eq_graphFromEdgeListFromGraph G] at hobs
  simpa [ramseyThreeSixLocalGraphFromEdgeListFromGraph_eq_of_admissible G hG]
    using hobs

theorem ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_noPrune_noBlueTerminal
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G)
    (hnoprune :
      ramseyThreeSixLocalBitmaskCoveragePathNoPrune
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G)) = true)
    (hblue :
      ramseyThreeSixLocalBitmaskHasBlueFive
        ramseyThreeSixLocalBitmaskFiveMasks
        (ramseyThreeSixLocalBitmaskCoveragePathState
          (ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromGraph G))).1 = false) :
    ramseyThreeSixLocalMixedBlueObstruction G := by
  have hm :=
    ramseyThreeSixLocalBitmaskCoveragePath_candidate_of_noPrune_noBlueTerminal
      (ramseyThreeSixLocalBitmaskOfEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G))
      hnoprune
      hblue
  exact ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_pathCandidate
    G hG hm

theorem ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_noPrune
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G)
    (hnoprune :
      ramseyThreeSixLocalBitmaskCoveragePathNoPrune
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G)) = true) :
    ramseyThreeSixLocalMixedBlueObstruction G :=
  ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_noPrune_noBlueTerminal
    G hG hnoprune
    (ramseyThreeSixLocalBitmaskCoveragePath_noBlueTerminal_of_admissible G hG)

theorem ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalMixedBlueObstruction G :=
  ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_noPrune
    G hG
    (ramseyThreeSixLocalBitmaskCoveragePathNoPrune_of_admissible G hG)

theorem hasBlueClique_six_of_localMixedBlueObstruction
    (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (G : SimpleGraph (Fin 12))
    (hnoRed : ¬ HasRedClique C 3)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i)
    (hGred : ∀ i j : Fin 12,
      G.Adj i j ↔ (colorGraph C TwoColor.red).Adj (blueMap i) (blueMap j))
    (hobs : ramseyThreeSixLocalMixedBlueObstruction G) :
    HasBlueClique C 6 := by
  classical
  rcases hobs with ⟨A, B, hAB⟩
  rcases hAB with ⟨hcard, hdisjLabels, hlocalBlue⟩
  let A' : Finset (Fin 18) := A.map redMap
  let B' : Finset (Fin 18) := B.map blueMap
  have hA' : A' ⊆ redNeighborFinset C v := by
    intro x hx
    rw [Finset.mem_map] at hx
    rcases hx with ⟨a, _ha, rfl⟩
    exact hRedRange a
  have hB' : B' ⊆ blueNeighborFinset C v := by
    intro x hx
    rw [Finset.mem_map] at hx
    rcases hx with ⟨i, _hi, rfl⟩
    exact hBlueRange i
  have hcard' : A'.card + B'.card = 6 := by
    simpa [A', B'] using hcard
  have hcross : ∀ a ∈ A', ∀ b ∈ B', a ∈ blueNeighborFinset C b := by
    intro x hx y hy
    rw [Finset.mem_map] at hx hy
    rcases hx with ⟨a, haA, rfl⟩
    rcases hy with ⟨i, hiB, rfl⟩
    have haNotLabel : a ∉ ramseyThreeSixLocalLabel i := by
      intro haLabel
      exact (Finset.disjoint_left.mp (hdisjLabels i hiB)) haA haLabel
    have hne : blueMap i ≠ redMap a := by
      intro hsame
      have hredBlue : blueMap i ∈ redNeighborFinset C v := by
        simpa [hsame] using hRedRange a
      exact (Finset.disjoint_left.mp
        (redNeighborFinset_disjoint_blueNeighborFinset C v))
        hredBlue (hBlueRange i)
    rcases top_twoColoring_mem_red_or_blue_neighborSet C hne with hred | hblue
    · have hredMem : redMap a ∈ redNeighborFinset C (blueMap i) :=
        mem_redNeighborFinset.mpr hred
      exact False.elim (haNotLabel ((hlabel i a).1 hredMem))
    · exact mem_blueNeighborFinset.mpr hblue
  have hBblue : ∀ x ∈ B', ∀ y ∈ B', x ≠ y → x ∈ blueNeighborFinset C y := by
    intro x hx y hy hxy
    rw [Finset.mem_map] at hx hy
    rcases hx with ⟨i, hiB, rfl⟩
    rcases hy with ⟨j, hjB, rfl⟩
    have hji : j ≠ i := by
      intro hji
      apply hxy
      subst j
      simp
    rcases top_twoColoring_mem_red_or_blue_neighborSet C hxy.symm with hred | hblue
    · have hredAdj : (colorGraph C TwoColor.red).Adj (blueMap j) (blueMap i) := by
        simpa using hred
      have hGji : G.Adj j i := (hGred j i).2 hredAdj
      exact False.elim (hlocalBlue j hjB i hiB hji hGji)
    · exact mem_blueNeighborFinset.mpr hblue
  exact hasBlueClique_of_red_blue_mixed_witness
    C v hnoRed hA' hB' hcard' hcross hBblue

end FiniteRamsey
