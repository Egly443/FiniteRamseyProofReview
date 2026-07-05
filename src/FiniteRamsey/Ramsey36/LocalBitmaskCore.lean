import FiniteRamsey.Ramsey36.LocalSearch
import Mathlib.Data.Nat.Bitwise

/-!
# Ramsey R(3,6): local obstruction bitmask core

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

abbrev RamseyThreeSixLocalBitEdge := Nat × Nat × Nat

def ramseyThreeSixLocalBitEdgeIndex (e : RamseyThreeSixLocalBitEdge) : Nat :=
  e.1

def ramseyThreeSixLocalBitEdgeLeft (e : RamseyThreeSixLocalBitEdge) : Nat :=
  e.2.1

def ramseyThreeSixLocalBitEdgeRight (e : RamseyThreeSixLocalBitEdge) : Nat :=
  e.2.2

def ramseyThreeSixLocalBit (i : Nat) : Nat :=
  (1 : Nat).shiftLeft i

def ramseyThreeSixLocalBitmaskContainsAll (m sub : Nat) : Bool :=
  Nat.land m sub == sub

def ramseyThreeSixLocalBitmaskDisjoint (m sub : Nat) : Bool :=
  Nat.land m sub == 0

def ramseyThreeSixLocalBitmaskCountAux : Nat → Nat → Nat
  | 0, _ => 0
  | width + 1, m =>
      ramseyThreeSixLocalBitmaskCountAux width m +
        if m.testBit width then 1 else 0

def ramseyThreeSixLocalBitmaskCount (m : Nat) : Nat :=
  ramseyThreeSixLocalBitmaskCountAux 36 m

def ramseyThreeSixLocalChooseNat : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
      (ramseyThreeSixLocalChooseNat k xs).map (fun ys => x :: ys) ++
        ramseyThreeSixLocalChooseNat (k + 1) xs

def ramseyThreeSixLocalBitEdges : List RamseyThreeSixLocalBitEdge :=
  [
    (0, 0, 1), (1, 0, 2), (2, 0, 3), (3, 0, 7),
    (4, 0, 8), (5, 0, 9), (6, 0, 10), (7, 0, 11),
    (8, 1, 2), (9, 1, 3), (10, 1, 4), (11, 1, 5),
    (12, 1, 6), (13, 1, 10), (14, 1, 11), (15, 2, 3),
    (16, 2, 5), (17, 2, 6), (18, 2, 8), (19, 2, 9),
    (20, 2, 11), (21, 3, 4), (22, 3, 6), (23, 3, 7),
    (24, 3, 9), (25, 3, 10), (26, 4, 8), (27, 4, 9),
    (28, 4, 11), (29, 5, 7), (30, 5, 9), (31, 5, 10),
    (32, 6, 7), (33, 6, 8), (34, 7, 11), (35, 8, 10)
  ]

def ramseyThreeSixLocalBitEdgeOrder : List RamseyThreeSixLocalBitEdge :=
  [
    (26, 4, 8), (27, 4, 9), (28, 4, 11), (29, 5, 7),
    (30, 5, 9), (31, 5, 10), (32, 6, 7), (33, 6, 8),
    (34, 7, 11), (35, 8, 10), (3, 0, 7), (4, 0, 8),
    (5, 0, 9), (6, 0, 10), (7, 0, 11), (10, 1, 4),
    (11, 1, 5), (12, 1, 6), (13, 1, 10), (14, 1, 11),
    (16, 2, 5), (17, 2, 6), (18, 2, 8), (19, 2, 9),
    (20, 2, 11), (21, 3, 4), (22, 3, 6), (23, 3, 7),
    (24, 3, 9), (25, 3, 10), (0, 0, 1), (1, 0, 2),
    (2, 0, 3), (8, 1, 2), (9, 1, 3), (15, 2, 3)
  ]

def ramseyThreeSixLocalBitmaskVertexSet (S : List Nat) : Nat :=
  ramseyThreeSixLocalBitEdges.foldl
    (fun m e =>
      if ramseyThreeSixLocalBitEdgeLeft e ∈ S ∧
          ramseyThreeSixLocalBitEdgeRight e ∈ S then
        Nat.lor m (ramseyThreeSixLocalBit (ramseyThreeSixLocalBitEdgeIndex e))
      else
        m)
    0

def ramseyThreeSixLocalBitmaskTriangleMasks : List Nat :=
  (ramseyThreeSixLocalChooseNat 3 (List.range 12)).map
      ramseyThreeSixLocalBitmaskVertexSet |>.filter
    (fun m => ramseyThreeSixLocalBitmaskCount m = 3)

def ramseyThreeSixLocalBitmaskFiveMasks : List Nat :=
  (ramseyThreeSixLocalChooseNat 5 (List.range 12)).map
    ramseyThreeSixLocalBitmaskVertexSet

def ramseyThreeSixLocalBitmaskTargetDegree (v : Nat) : Nat :=
  if v < 4 then 4 else 3

def ramseyThreeSixLocalBitmaskStartDegrees : List Nat :=
  List.replicate 12 0

def ramseyThreeSixLocalBitmaskStartRemainingDegrees : List Nat :=
  [8, 8, 8, 8, 5, 5, 5, 5, 5, 5, 5, 5]

def ramseyThreeSixLocalBitmaskIncAt (xs : List Nat) (i : Nat) : List Nat :=
  xs.set i (xs.getD i 0 + 1)

def ramseyThreeSixLocalBitmaskDecAt (xs : List Nat) (i : Nat) : List Nat :=
  xs.set i (xs.getD i 0 - 1)

def ramseyThreeSixLocalBitmaskIncEdgeDegrees
    (xs : List Nat) (e : RamseyThreeSixLocalBitEdge) : List Nat :=
  ramseyThreeSixLocalBitmaskIncAt
    (ramseyThreeSixLocalBitmaskIncAt xs (ramseyThreeSixLocalBitEdgeLeft e))
    (ramseyThreeSixLocalBitEdgeRight e)

def ramseyThreeSixLocalBitmaskDecEdgeRemaining
    (xs : List Nat) (e : RamseyThreeSixLocalBitEdge) : List Nat :=
  ramseyThreeSixLocalBitmaskDecAt
    (ramseyThreeSixLocalBitmaskDecAt xs (ramseyThreeSixLocalBitEdgeLeft e))
    (ramseyThreeSixLocalBitEdgeRight e)

def ramseyThreeSixLocalBitmaskOverDegree (d : List Nat) : Bool :=
  (List.range 12).any fun v =>
    ramseyThreeSixLocalBitmaskTargetDegree v < d.getD v 0

def ramseyThreeSixLocalBitmaskUnderDegree (d r : List Nat) : Bool :=
  (List.range 12).any fun v =>
    d.getD v 0 + r.getD v 0 < ramseyThreeSixLocalBitmaskTargetDegree v

def ramseyThreeSixLocalBitmaskHasRedTriangle
    (triangles : List Nat) (m : Nat) : Bool :=
  triangles.any fun t => ramseyThreeSixLocalBitmaskContainsAll m t

def ramseyThreeSixLocalBitmaskHasBlueFive
    (fives : List Nat) (m : Nat) : Bool :=
  fives.any fun t => ramseyThreeSixLocalBitmaskDisjoint m t

def ramseyThreeSixLocalBitmaskCandidateMasks : List Nat :=
  [68085357358, 68055485262, 68091451190, 68073760662]

def ramseyThreeSixLocalBitmaskEdgeMask (p : RamseyThreeSixLocalEdge) : Nat :=
  ramseyThreeSixLocalBitEdges.foldl
    (fun m e =>
      if ramseyThreeSixLocalBitEdgeLeft e = p.1.val ∧
          ramseyThreeSixLocalBitEdgeRight e = p.2.val then
        ramseyThreeSixLocalBit (ramseyThreeSixLocalBitEdgeIndex e)
      else
        m)
    0

def ramseyThreeSixLocalBitmaskOfEdgeList
    (E : List RamseyThreeSixLocalEdge) : Nat :=
  E.foldl (fun m e => Nat.lor m (ramseyThreeSixLocalBitmaskEdgeMask e)) 0

def ramseyThreeSixLocalFin12OfNat (n : Nat) : Fin 12 :=
  ⟨n % 12, Nat.mod_lt n (by decide)⟩

def ramseyThreeSixLocalBitEdgeToEdge
    (e : RamseyThreeSixLocalBitEdge) : RamseyThreeSixLocalEdge :=
  (ramseyThreeSixLocalFin12OfNat (ramseyThreeSixLocalBitEdgeLeft e),
    ramseyThreeSixLocalFin12OfNat (ramseyThreeSixLocalBitEdgeRight e))

def ramseyThreeSixLocalEdgeListFromBitmask
    (m : Nat) : List RamseyThreeSixLocalEdge :=
  (ramseyThreeSixLocalBitEdges.filter fun e =>
    ramseyThreeSixLocalBitmaskContainsAll m
      (ramseyThreeSixLocalBit (ramseyThreeSixLocalBitEdgeIndex e))).map
    ramseyThreeSixLocalBitEdgeToEdge

def ramseyThreeSixLocalBitmaskIsCandidate (m : Nat) : Bool :=
  ramseyThreeSixLocalBitmaskCandidateMasks.any fun c => c == m

def ramseyThreeSixLocalBitmaskBranchImpossible
    (triangles : List Nat) (m : Nat) (d r : List Nat) : Bool :=
  ramseyThreeSixLocalBitmaskOverDegree d ||
    ramseyThreeSixLocalBitmaskUnderDegree d r ||
      ramseyThreeSixLocalBitmaskHasRedTriangle triangles m

theorem ramseyThreeSixLocalBitmaskOverDegree_false_of_le
    (d : List Nat)
    (h : ∀ v ∈ List.range 12,
      d.getD v 0 ≤ ramseyThreeSixLocalBitmaskTargetDegree v) :
    ramseyThreeSixLocalBitmaskOverDegree d = false := by
  unfold ramseyThreeSixLocalBitmaskOverDegree
  rw [List.any_eq_false]
  intro v hv htrue
  have hlt :
      ramseyThreeSixLocalBitmaskTargetDegree v < d.getD v 0 :=
    of_decide_eq_true htrue
  exact Nat.not_lt_of_ge (h v hv) hlt

theorem ramseyThreeSixLocalBitmaskUnderDegree_false_of_le
    (d r : List Nat)
    (h : ∀ v ∈ List.range 12,
      ramseyThreeSixLocalBitmaskTargetDegree v ≤
        d.getD v 0 + r.getD v 0) :
    ramseyThreeSixLocalBitmaskUnderDegree d r = false := by
  unfold ramseyThreeSixLocalBitmaskUnderDegree
  rw [List.any_eq_false]
  intro v hv htrue
  have hlt :
      d.getD v 0 + r.getD v 0 <
        ramseyThreeSixLocalBitmaskTargetDegree v :=
    of_decide_eq_true htrue
  exact Nat.not_lt_of_ge (h v hv) hlt

theorem ramseyThreeSixLocalBitmaskBranchImpossible_false_of_parts
    (triangles : List Nat) (m : Nat) (d r : List Nat)
    (hover : ramseyThreeSixLocalBitmaskOverDegree d = false)
    (hunder : ramseyThreeSixLocalBitmaskUnderDegree d r = false)
    (htri : ramseyThreeSixLocalBitmaskHasRedTriangle triangles m = false) :
    ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false := by
  simp [ramseyThreeSixLocalBitmaskBranchImpossible, hover, hunder, htri]

def ramseyThreeSixLocalBitmaskCoverageAux (triangles fives : List Nat) :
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
        let d' := ramseyThreeSixLocalBitmaskIncEdgeDegrees d e
        ramseyThreeSixLocalBitmaskCoverageAux triangles fives
            (Nat.lor m (ramseyThreeSixLocalBit
              (ramseyThreeSixLocalBitEdgeIndex e)))
            d' r' es &&
          ramseyThreeSixLocalBitmaskCoverageAux triangles fives m d r' es

def ramseyThreeSixLocalBitmaskCoverageSearch : Bool :=
  ramseyThreeSixLocalBitmaskCoverageAux
    ramseyThreeSixLocalBitmaskTriangleMasks
    ramseyThreeSixLocalBitmaskFiveMasks
    0
    ramseyThreeSixLocalBitmaskStartDegrees
    ramseyThreeSixLocalBitmaskStartRemainingDegrees
    ramseyThreeSixLocalBitEdgeOrder

theorem ramseyThreeSixLocalBitEdges_length :
    ramseyThreeSixLocalBitEdges.length = 36 := by
  native_decide

theorem ramseyThreeSixLocalBitEdgeOrder_length :
    ramseyThreeSixLocalBitEdgeOrder.length = 36 := by
  native_decide

theorem ramseyThreeSixLocalBitEdgeOrder_perm_bitEdges :
    ramseyThreeSixLocalBitEdgeOrder.Perm ramseyThreeSixLocalBitEdges := by
  native_decide

theorem ramseyThreeSixLocalBitEdgeOrder_map_perm_allowedEdgeList :
    (ramseyThreeSixLocalBitEdgeOrder.map ramseyThreeSixLocalBitEdgeToEdge).Perm
      ramseyThreeSixLocalAllowedEdgeList := by
  native_decide

theorem ramseyThreeSixLocalBitEdgeOrder_filter_length_eq_allowedEdgeList_filter
    (Q : RamseyThreeSixLocalEdge → Bool) :
    (ramseyThreeSixLocalBitEdgeOrder.filter fun e =>
        Q (ramseyThreeSixLocalBitEdgeToEdge e)).length =
      (ramseyThreeSixLocalAllowedEdgeList.filter Q).length := by
  have hmap :
      (ramseyThreeSixLocalBitEdgeOrder.filter fun e =>
          Q (ramseyThreeSixLocalBitEdgeToEdge e)).map
          ramseyThreeSixLocalBitEdgeToEdge =
        (ramseyThreeSixLocalBitEdgeOrder.map
          ramseyThreeSixLocalBitEdgeToEdge).filter Q := by
    have hmapAll :
        ∀ l : List RamseyThreeSixLocalBitEdge,
          (l.filter fun e => Q (ramseyThreeSixLocalBitEdgeToEdge e)).map
              ramseyThreeSixLocalBitEdgeToEdge =
            (l.map ramseyThreeSixLocalBitEdgeToEdge).filter Q := by
      intro l
      induction l with
      | nil => simp
      | cons e es ih =>
          by_cases hq :
              Q (ramseyThreeSixLocalBitEdgeToEdge e) = true
          · simp [hq, ih]
          · have hqFalse :
                Q (ramseyThreeSixLocalBitEdgeToEdge e) = false :=
              Bool.eq_false_iff.mpr hq
            simp [hqFalse, ih]
    exact hmapAll ramseyThreeSixLocalBitEdgeOrder
  have hperm :=
    (ramseyThreeSixLocalBitEdgeOrder_map_perm_allowedEdgeList.filter Q).length_eq
  calc
    (ramseyThreeSixLocalBitEdgeOrder.filter fun e =>
        Q (ramseyThreeSixLocalBitEdgeToEdge e)).length =
        ((ramseyThreeSixLocalBitEdgeOrder.filter fun e =>
          Q (ramseyThreeSixLocalBitEdgeToEdge e)).map
            ramseyThreeSixLocalBitEdgeToEdge).length := by
          simp
    _ = ((ramseyThreeSixLocalBitEdgeOrder.map
          ramseyThreeSixLocalBitEdgeToEdge).filter Q).length := by
          rw [hmap]
    _ = (ramseyThreeSixLocalAllowedEdgeList.filter Q).length := hperm

theorem ramseyThreeSixLocalDecideFin12ValEq (x y : Fin 12) :
    decide (x.val = y.val) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro h
    exact Fin.ext h
  · intro h
    exact congrArg Fin.val h

theorem ramseyThreeSixLocalBitEdge_left_lt_twelve :
    ∀ e ∈ ramseyThreeSixLocalBitEdges,
      ramseyThreeSixLocalBitEdgeLeft e < 12 := by
  native_decide

theorem ramseyThreeSixLocalBitEdge_right_lt_twelve :
    ∀ e ∈ ramseyThreeSixLocalBitEdges,
      ramseyThreeSixLocalBitEdgeRight e < 12 := by
  native_decide

theorem ramseyThreeSixLocalBitEdge_left_ne_right :
    ∀ e ∈ ramseyThreeSixLocalBitEdges,
      ramseyThreeSixLocalBitEdgeLeft e ≠
        ramseyThreeSixLocalBitEdgeRight e := by
  native_decide

theorem ramseyThreeSixLocalBitEdgeOrder_mem_bitEdges :
    ∀ e ∈ ramseyThreeSixLocalBitEdgeOrder,
      e ∈ ramseyThreeSixLocalBitEdges := by
  intro e he
  exact ramseyThreeSixLocalBitEdgeOrder_perm_bitEdges.subset he

theorem ramseyThreeSixLocalBitmaskIncAt_getD_same_of_lt
    (xs : List Nat) {i : Nat} (hi : i < xs.length) :
    (ramseyThreeSixLocalBitmaskIncAt xs i).getD i 0 =
      xs.getD i 0 + 1 := by
  unfold ramseyThreeSixLocalBitmaskIncAt
  have hiset : i < (xs.set i (xs.getD i 0 + 1)).length := by
    simpa using hi
  rw [List.getD_eq_getElem (l := xs.set i (xs.getD i 0 + 1))
      (n := i) (d := 0) hiset]
  simp

theorem ramseyThreeSixLocalBitmaskIncAt_getD_ne_of_lt
    (xs : List Nat) {i v : Nat} (hv : v < xs.length) (hiv : v ≠ i) :
    (ramseyThreeSixLocalBitmaskIncAt xs i).getD v 0 =
      xs.getD v 0 := by
  unfold ramseyThreeSixLocalBitmaskIncAt
  have hvset : v < (xs.set i (xs.getD i 0 + 1)).length := by
    simpa using hv
  rw [List.getD_eq_getElem (l := xs.set i (xs.getD i 0 + 1))
      (n := v) (d := 0) hvset]
  rw [List.getD_eq_getElem (l := xs) (n := v) (d := 0) hv]
  exact List.getElem_set_of_ne (l := xs) (i := i) (j := v)
    (by exact Ne.symm hiv) (xs.getD i 0 + 1) hvset

theorem ramseyThreeSixLocalBitmaskIncAt_length (xs : List Nat) (i : Nat) :
    (ramseyThreeSixLocalBitmaskIncAt xs i).length = xs.length := by
  simp [ramseyThreeSixLocalBitmaskIncAt]

theorem ramseyThreeSixLocalBitmaskDecAt_getD_same_of_lt
    (xs : List Nat) {i : Nat} (hi : i < xs.length) :
    (ramseyThreeSixLocalBitmaskDecAt xs i).getD i 0 =
      xs.getD i 0 - 1 := by
  unfold ramseyThreeSixLocalBitmaskDecAt
  have hiset : i < (xs.set i (xs.getD i 0 - 1)).length := by
    simpa using hi
  rw [List.getD_eq_getElem (l := xs.set i (xs.getD i 0 - 1))
      (n := i) (d := 0) hiset]
  simp

theorem ramseyThreeSixLocalBitmaskDecAt_getD_ne_of_lt
    (xs : List Nat) {i v : Nat} (hv : v < xs.length) (hiv : v ≠ i) :
    (ramseyThreeSixLocalBitmaskDecAt xs i).getD v 0 =
      xs.getD v 0 := by
  unfold ramseyThreeSixLocalBitmaskDecAt
  have hvset : v < (xs.set i (xs.getD i 0 - 1)).length := by
    simpa using hv
  rw [List.getD_eq_getElem (l := xs.set i (xs.getD i 0 - 1))
      (n := v) (d := 0) hvset]
  rw [List.getD_eq_getElem (l := xs) (n := v) (d := 0) hv]
  exact List.getElem_set_of_ne (l := xs) (i := i) (j := v)
    (by exact Ne.symm hiv) (xs.getD i 0 - 1) hvset

theorem ramseyThreeSixLocalBitmaskDecAt_length (xs : List Nat) (i : Nat) :
    (ramseyThreeSixLocalBitmaskDecAt xs i).length = xs.length := by
  simp [ramseyThreeSixLocalBitmaskDecAt]

theorem ramseyThreeSixLocalBitmaskIncEdgeDegrees_length
    (xs : List Nat) (e : RamseyThreeSixLocalBitEdge) :
    (ramseyThreeSixLocalBitmaskIncEdgeDegrees xs e).length = xs.length := by
  simp [ramseyThreeSixLocalBitmaskIncEdgeDegrees,
    ramseyThreeSixLocalBitmaskIncAt]

theorem ramseyThreeSixLocalBitmaskDecEdgeRemaining_length
    (xs : List Nat) (e : RamseyThreeSixLocalBitEdge) :
    (ramseyThreeSixLocalBitmaskDecEdgeRemaining xs e).length = xs.length := by
  simp [ramseyThreeSixLocalBitmaskDecEdgeRemaining,
    ramseyThreeSixLocalBitmaskDecAt]

theorem ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_left
    (xs : List Nat) (hxs : xs.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    (he : e ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskIncEdgeDegrees xs e).getD
        (ramseyThreeSixLocalBitEdgeLeft e) 0 =
      xs.getD (ramseyThreeSixLocalBitEdgeLeft e) 0 + 1 := by
  unfold ramseyThreeSixLocalBitmaskIncEdgeDegrees
  have hleft :
      ramseyThreeSixLocalBitEdgeLeft e <
        (ramseyThreeSixLocalBitmaskIncAt xs
          (ramseyThreeSixLocalBitEdgeLeft e)).length := by
    rw [ramseyThreeSixLocalBitmaskIncAt_length, hxs]
    exact ramseyThreeSixLocalBitEdge_left_lt_twelve e he
  have hne :
      ramseyThreeSixLocalBitEdgeLeft e ≠
        ramseyThreeSixLocalBitEdgeRight e :=
    ramseyThreeSixLocalBitEdge_left_ne_right e he
  rw [ramseyThreeSixLocalBitmaskIncAt_getD_ne_of_lt _ hleft hne]
  have hleft0 : ramseyThreeSixLocalBitEdgeLeft e < xs.length := by
    rw [hxs]
    exact ramseyThreeSixLocalBitEdge_left_lt_twelve e he
  exact ramseyThreeSixLocalBitmaskIncAt_getD_same_of_lt xs hleft0

theorem ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_right
    (xs : List Nat) (hxs : xs.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    (he : e ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskIncEdgeDegrees xs e).getD
        (ramseyThreeSixLocalBitEdgeRight e) 0 =
      xs.getD (ramseyThreeSixLocalBitEdgeRight e) 0 + 1 := by
  unfold ramseyThreeSixLocalBitmaskIncEdgeDegrees
  have hright :
      ramseyThreeSixLocalBitEdgeRight e <
        (ramseyThreeSixLocalBitmaskIncAt xs
          (ramseyThreeSixLocalBitEdgeLeft e)).length := by
    rw [ramseyThreeSixLocalBitmaskIncAt_length, hxs]
    exact ramseyThreeSixLocalBitEdge_right_lt_twelve e he
  rw [ramseyThreeSixLocalBitmaskIncAt_getD_same_of_lt _ hright]
  have hright0 : ramseyThreeSixLocalBitEdgeRight e < xs.length := by
    rw [hxs]
    exact ramseyThreeSixLocalBitEdge_right_lt_twelve e he
  have hne :
      ramseyThreeSixLocalBitEdgeRight e ≠
      ramseyThreeSixLocalBitEdgeLeft e :=
    (ramseyThreeSixLocalBitEdge_left_ne_right e he).symm
  rw [ramseyThreeSixLocalBitmaskIncAt_getD_ne_of_lt xs hright0 hne]

theorem ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_other
    (xs : List Nat) (hxs : xs.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    {v : Nat} (hv : v < 12)
    (hleft : v ≠ ramseyThreeSixLocalBitEdgeLeft e)
    (hright : v ≠ ramseyThreeSixLocalBitEdgeRight e) :
    (ramseyThreeSixLocalBitmaskIncEdgeDegrees xs e).getD v 0 =
      xs.getD v 0 := by
  unfold ramseyThreeSixLocalBitmaskIncEdgeDegrees
  have hvFirst :
      v <
        (ramseyThreeSixLocalBitmaskIncAt xs
          (ramseyThreeSixLocalBitEdgeLeft e)).length := by
    rw [ramseyThreeSixLocalBitmaskIncAt_length, hxs]
    exact hv
  rw [ramseyThreeSixLocalBitmaskIncAt_getD_ne_of_lt _ hvFirst hright]
  have hvXs : v < xs.length := by
    rw [hxs]
    exact hv
  rw [ramseyThreeSixLocalBitmaskIncAt_getD_ne_of_lt xs hvXs hleft]

theorem ramseyThreeSixLocalBitmaskDecEdgeRemaining_getD_left
    (xs : List Nat) (hxs : xs.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    (he : e ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskDecEdgeRemaining xs e).getD
        (ramseyThreeSixLocalBitEdgeLeft e) 0 =
      xs.getD (ramseyThreeSixLocalBitEdgeLeft e) 0 - 1 := by
  unfold ramseyThreeSixLocalBitmaskDecEdgeRemaining
  have hleft :
      ramseyThreeSixLocalBitEdgeLeft e <
        (ramseyThreeSixLocalBitmaskDecAt xs
          (ramseyThreeSixLocalBitEdgeLeft e)).length := by
    rw [ramseyThreeSixLocalBitmaskDecAt_length, hxs]
    exact ramseyThreeSixLocalBitEdge_left_lt_twelve e he
  have hne :
      ramseyThreeSixLocalBitEdgeLeft e ≠
        ramseyThreeSixLocalBitEdgeRight e :=
    ramseyThreeSixLocalBitEdge_left_ne_right e he
  rw [ramseyThreeSixLocalBitmaskDecAt_getD_ne_of_lt _ hleft hne]
  have hleft0 : ramseyThreeSixLocalBitEdgeLeft e < xs.length := by
    rw [hxs]
    exact ramseyThreeSixLocalBitEdge_left_lt_twelve e he
  exact ramseyThreeSixLocalBitmaskDecAt_getD_same_of_lt xs hleft0

theorem ramseyThreeSixLocalBitmaskDecEdgeRemaining_getD_right
    (xs : List Nat) (hxs : xs.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    (he : e ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskDecEdgeRemaining xs e).getD
        (ramseyThreeSixLocalBitEdgeRight e) 0 =
      xs.getD (ramseyThreeSixLocalBitEdgeRight e) 0 - 1 := by
  unfold ramseyThreeSixLocalBitmaskDecEdgeRemaining
  have hright :
      ramseyThreeSixLocalBitEdgeRight e <
        (ramseyThreeSixLocalBitmaskDecAt xs
          (ramseyThreeSixLocalBitEdgeLeft e)).length := by
    rw [ramseyThreeSixLocalBitmaskDecAt_length, hxs]
    exact ramseyThreeSixLocalBitEdge_right_lt_twelve e he
  rw [ramseyThreeSixLocalBitmaskDecAt_getD_same_of_lt _ hright]
  have hright0 : ramseyThreeSixLocalBitEdgeRight e < xs.length := by
    rw [hxs]
    exact ramseyThreeSixLocalBitEdge_right_lt_twelve e he
  have hne :
      ramseyThreeSixLocalBitEdgeRight e ≠
      ramseyThreeSixLocalBitEdgeLeft e :=
    (ramseyThreeSixLocalBitEdge_left_ne_right e he).symm
  rw [ramseyThreeSixLocalBitmaskDecAt_getD_ne_of_lt xs hright0 hne]

theorem ramseyThreeSixLocalBitmaskDecEdgeRemaining_getD_other
    (xs : List Nat) (hxs : xs.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    {v : Nat} (hv : v < 12)
    (hleft : v ≠ ramseyThreeSixLocalBitEdgeLeft e)
    (hright : v ≠ ramseyThreeSixLocalBitEdgeRight e) :
    (ramseyThreeSixLocalBitmaskDecEdgeRemaining xs e).getD v 0 =
      xs.getD v 0 := by
  unfold ramseyThreeSixLocalBitmaskDecEdgeRemaining
  have hvFirst :
      v <
        (ramseyThreeSixLocalBitmaskDecAt xs
          (ramseyThreeSixLocalBitEdgeLeft e)).length := by
    rw [ramseyThreeSixLocalBitmaskDecAt_length, hxs]
    exact hv
  rw [ramseyThreeSixLocalBitmaskDecAt_getD_ne_of_lt _ hvFirst hright]
  have hvXs : v < xs.length := by
    rw [hxs]
    exact hv
  rw [ramseyThreeSixLocalBitmaskDecAt_getD_ne_of_lt xs hvXs hleft]

def ramseyThreeSixLocalBitEdgeOrderIndexCoversCheck : Bool :=
  ramseyThreeSixLocalBitEdges.all fun b =>
    ramseyThreeSixLocalBitEdgeOrder.any fun e =>
      decide (ramseyThreeSixLocalBitEdgeIndex e =
        ramseyThreeSixLocalBitEdgeIndex b)

theorem ramseyThreeSixLocalBitEdgeOrderIndexCoversCheck_true :
    ramseyThreeSixLocalBitEdgeOrderIndexCoversCheck = true := by
  native_decide

theorem ramseyThreeSixLocalExists_order_index_eq_of_mem_bitEdges
    {b : RamseyThreeSixLocalBitEdge}
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    ∃ e ∈ ramseyThreeSixLocalBitEdgeOrder,
      ramseyThreeSixLocalBitEdgeIndex e =
        ramseyThreeSixLocalBitEdgeIndex b := by
  have hcheck := ramseyThreeSixLocalBitEdgeOrderIndexCoversCheck_true
  unfold ramseyThreeSixLocalBitEdgeOrderIndexCoversCheck at hcheck
  rw [List.all_eq_true] at hcheck
  have hbcheck := hcheck b hb
  rw [List.any_eq_true] at hbcheck
  rcases hbcheck with ⟨e, he, hidx⟩
  exact ⟨e, he, of_decide_eq_true hidx⟩

def ramseyThreeSixLocalBitmaskIncidentCount
    (es : List RamseyThreeSixLocalBitEdge) (v : Nat) : Nat :=
  (es.filter fun e =>
    decide (ramseyThreeSixLocalBitEdgeLeft e = v ∨
      ramseyThreeSixLocalBitEdgeRight e = v)).length

theorem ramseyThreeSixLocalBitmaskIncidentCount_cons_left
    (e : RamseyThreeSixLocalBitEdge) (es : List RamseyThreeSixLocalBitEdge) :
    ramseyThreeSixLocalBitmaskIncidentCount (e :: es)
        (ramseyThreeSixLocalBitEdgeLeft e) =
      ramseyThreeSixLocalBitmaskIncidentCount es
        (ramseyThreeSixLocalBitEdgeLeft e) + 1 := by
  simp [ramseyThreeSixLocalBitmaskIncidentCount]

theorem ramseyThreeSixLocalBitmaskIncidentCount_cons_right
    (e : RamseyThreeSixLocalBitEdge) (es : List RamseyThreeSixLocalBitEdge) :
    ramseyThreeSixLocalBitmaskIncidentCount (e :: es)
        (ramseyThreeSixLocalBitEdgeRight e) =
      ramseyThreeSixLocalBitmaskIncidentCount es
        (ramseyThreeSixLocalBitEdgeRight e) + 1 := by
  simp [ramseyThreeSixLocalBitmaskIncidentCount]

theorem ramseyThreeSixLocalBitmaskIncidentCount_cons_other
    (e : RamseyThreeSixLocalBitEdge) (es : List RamseyThreeSixLocalBitEdge)
    {v : Nat}
    (hleft : ramseyThreeSixLocalBitEdgeLeft e ≠ v)
    (hright : ramseyThreeSixLocalBitEdgeRight e ≠ v) :
    ramseyThreeSixLocalBitmaskIncidentCount (e :: es) v =
      ramseyThreeSixLocalBitmaskIncidentCount es v := by
  simp [ramseyThreeSixLocalBitmaskIncidentCount, hleft, hright]

theorem ramseyThreeSixLocalBitmaskDecEdgeRemaining_getD_incidentCount_cons
    (r : List Nat) (hrlen : r.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    (he : e ∈ ramseyThreeSixLocalBitEdges)
    (es : List RamseyThreeSixLocalBitEdge)
    {v : Nat} (hv : v < 12)
    (hr :
      r.getD v 0 =
        ramseyThreeSixLocalBitmaskIncidentCount (e :: es) v) :
    (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e).getD v 0 =
      ramseyThreeSixLocalBitmaskIncidentCount es v := by
  by_cases hleft : v = ramseyThreeSixLocalBitEdgeLeft e
  · subst v
    rw [ramseyThreeSixLocalBitmaskDecEdgeRemaining_getD_left r hrlen he]
    rw [hr]
    rw [ramseyThreeSixLocalBitmaskIncidentCount_cons_left]
    simp
  · by_cases hright : v = ramseyThreeSixLocalBitEdgeRight e
    · subst v
      rw [ramseyThreeSixLocalBitmaskDecEdgeRemaining_getD_right r hrlen he]
      rw [hr]
      rw [ramseyThreeSixLocalBitmaskIncidentCount_cons_right]
      simp
    · rw [ramseyThreeSixLocalBitmaskDecEdgeRemaining_getD_other
        r hrlen hv hleft hright]
      rw [hr]
      exact ramseyThreeSixLocalBitmaskIncidentCount_cons_other
        e es (fun h => hleft h.symm) (fun h => hright h.symm)

def ramseyThreeSixLocalBitmaskSelectedIncidentCount
    (target : Nat) (es : List RamseyThreeSixLocalBitEdge) (v : Nat) : Nat :=
  (es.filter fun e =>
    ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit (ramseyThreeSixLocalBitEdgeIndex e)) &&
      decide (ramseyThreeSixLocalBitEdgeLeft e = v ∨
        ramseyThreeSixLocalBitEdgeRight e = v)).length

theorem ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_left_of_true
    (target : Nat) (e : RamseyThreeSixLocalBitEdge)
    (es : List RamseyThreeSixLocalBitEdge)
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit (ramseyThreeSixLocalBitEdgeIndex e)) = true) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount target (e :: es)
        (ramseyThreeSixLocalBitEdgeLeft e) =
      ramseyThreeSixLocalBitmaskSelectedIncidentCount target es
        (ramseyThreeSixLocalBitEdgeLeft e) + 1 := by
  simp [ramseyThreeSixLocalBitmaskSelectedIncidentCount, htake]

theorem ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_right_of_true
    (target : Nat) (e : RamseyThreeSixLocalBitEdge)
    (es : List RamseyThreeSixLocalBitEdge)
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit (ramseyThreeSixLocalBitEdgeIndex e)) = true) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount target (e :: es)
        (ramseyThreeSixLocalBitEdgeRight e) =
      ramseyThreeSixLocalBitmaskSelectedIncidentCount target es
        (ramseyThreeSixLocalBitEdgeRight e) + 1 := by
  simp [ramseyThreeSixLocalBitmaskSelectedIncidentCount, htake]

theorem ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_other
    (target : Nat) (e : RamseyThreeSixLocalBitEdge)
    (es : List RamseyThreeSixLocalBitEdge)
    {v : Nat}
    (hleft : ramseyThreeSixLocalBitEdgeLeft e ≠ v)
    (hright : ramseyThreeSixLocalBitEdgeRight e ≠ v) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount target (e :: es) v =
      ramseyThreeSixLocalBitmaskSelectedIncidentCount target es v := by
  simp [ramseyThreeSixLocalBitmaskSelectedIncidentCount, hleft, hright]

theorem ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_of_false
    (target : Nat) (e : RamseyThreeSixLocalBitEdge)
    (es : List RamseyThreeSixLocalBitEdge)
    {v : Nat}
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit (ramseyThreeSixLocalBitEdgeIndex e)) = false) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount target (e :: es) v =
      ramseyThreeSixLocalBitmaskSelectedIncidentCount target es v := by
  simp [ramseyThreeSixLocalBitmaskSelectedIncidentCount, htake]

theorem ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_selectedIncidentCount_cons_of_true
    (d : List Nat) (hdlen : d.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    (he : e ∈ ramseyThreeSixLocalBitEdges)
    (target : Nat) (es : List RamseyThreeSixLocalBitEdge)
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit (ramseyThreeSixLocalBitEdgeIndex e)) = true)
    {v : Nat} (hv : v < 12)
    (hd :
      d.getD v 0 =
        ramseyThreeSixLocalBitmaskSelectedIncidentCount target es v) :
    (ramseyThreeSixLocalBitmaskIncEdgeDegrees d e).getD v 0 =
      ramseyThreeSixLocalBitmaskSelectedIncidentCount target (e :: es) v := by
  by_cases hleft : v = ramseyThreeSixLocalBitEdgeLeft e
  · subst v
    rw [ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_left d hdlen he]
    rw [hd]
    rw [ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_left_of_true
      target e es htake]
  · by_cases hright : v = ramseyThreeSixLocalBitEdgeRight e
    · subst v
      rw [ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_right d hdlen he]
      rw [hd]
      rw [ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_right_of_true
        target e es htake]
    · rw [ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_other
        d hdlen hv hleft hright]
      rw [hd]
      exact
        (ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_other
          target e es (fun h => hleft h.symm)
          (fun h => hright h.symm)).symm

theorem ramseyThreeSixLocalBitmask_getD_selectedIncidentCount_cons_of_false
    (d : List Nat)
    (target : Nat) (e : RamseyThreeSixLocalBitEdge)
    (es : List RamseyThreeSixLocalBitEdge)
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit (ramseyThreeSixLocalBitEdgeIndex e)) = false)
    {v : Nat}
    (hd :
      d.getD v 0 =
        ramseyThreeSixLocalBitmaskSelectedIncidentCount target es v) :
    d.getD v 0 =
      ramseyThreeSixLocalBitmaskSelectedIncidentCount target (e :: es) v := by
  rw [ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_of_false
    target e es htake]
  exact hd

theorem ramseyThreeSixLocalBitmaskSelectedIncidentCount_le_incidentCount
    (target : Nat) (es : List RamseyThreeSixLocalBitEdge) (v : Nat) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount target es v ≤
      ramseyThreeSixLocalBitmaskIncidentCount es v := by
  induction es with
  | nil =>
      simp [ramseyThreeSixLocalBitmaskSelectedIncidentCount,
        ramseyThreeSixLocalBitmaskIncidentCount]
  | cons e es ih =>
      unfold ramseyThreeSixLocalBitmaskSelectedIncidentCount
      unfold ramseyThreeSixLocalBitmaskIncidentCount
      simp only [List.filter_cons]
      by_cases hinc :
          decide (ramseyThreeSixLocalBitEdgeLeft e = v ∨
            ramseyThreeSixLocalBitEdgeRight e = v) = true
      · by_cases htake :
            ramseyThreeSixLocalBitmaskContainsAll target
              (ramseyThreeSixLocalBit
                (ramseyThreeSixLocalBitEdgeIndex e)) = true
        · simp [hinc, htake]
          simpa [ramseyThreeSixLocalBitmaskSelectedIncidentCount,
            ramseyThreeSixLocalBitmaskIncidentCount] using ih
        · have htakeFalse :
              ramseyThreeSixLocalBitmaskContainsAll target
                (ramseyThreeSixLocalBit
                  (ramseyThreeSixLocalBitEdgeIndex e)) = false :=
            Bool.eq_false_iff.mpr htake
          simp [hinc, htakeFalse]
          exact Nat.le_succ_of_le (by
            simpa [ramseyThreeSixLocalBitmaskSelectedIncidentCount,
              ramseyThreeSixLocalBitmaskIncidentCount] using ih)
      · have hincFalse :
            decide (ramseyThreeSixLocalBitEdgeLeft e = v ∨
              ramseyThreeSixLocalBitEdgeRight e = v) = false :=
          Bool.eq_false_iff.mpr hinc
        simp [hincFalse]
        simpa [ramseyThreeSixLocalBitmaskSelectedIncidentCount,
          ramseyThreeSixLocalBitmaskIncidentCount] using ih

theorem ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_add_selectedIncidentCount_tail_eq_of_cons
    (d : List Nat) (hdlen : d.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    (he : e ∈ ramseyThreeSixLocalBitEdges)
    (target : Nat) (es : List RamseyThreeSixLocalBitEdge)
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex e)) = true)
    {v t : Nat} (hv : v < 12)
    (hd :
      d.getD v 0 +
          ramseyThreeSixLocalBitmaskSelectedIncidentCount
            target (e :: es) v = t) :
    (ramseyThreeSixLocalBitmaskIncEdgeDegrees d e).getD v 0 +
        ramseyThreeSixLocalBitmaskSelectedIncidentCount target es v = t := by
  by_cases hleft : v = ramseyThreeSixLocalBitEdgeLeft e
  · subst v
    rw [ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_left d hdlen he]
    rw [ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_left_of_true
      target e es htake] at hd
    omega
  · by_cases hright : v = ramseyThreeSixLocalBitEdgeRight e
    · subst v
      rw [ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_right d hdlen he]
      rw [ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_right_of_true
        target e es htake] at hd
      omega
    · rw [ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_other
        d hdlen hv hleft hright]
      rw [ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_other
        target e es (fun h => hleft h.symm) (fun h => hright h.symm)] at hd
      exact hd

theorem ramseyThreeSixLocalBitmaskStartDegrees_length :
    ramseyThreeSixLocalBitmaskStartDegrees.length = 12 := by
  native_decide

theorem ramseyThreeSixLocalBitmaskStartRemainingDegrees_length :
    ramseyThreeSixLocalBitmaskStartRemainingDegrees.length = 12 := by
  native_decide

theorem ramseyThreeSixLocalBitmaskStartDegrees_eq_zero :
    ∀ v ∈ List.range 12,
      ramseyThreeSixLocalBitmaskStartDegrees.getD v 0 = 0 := by
  native_decide

theorem ramseyThreeSixLocalBitmaskStartRemainingDegrees_eq_incidentCount_order :
    ∀ v ∈ List.range 12,
      ramseyThreeSixLocalBitmaskStartRemainingDegrees.getD v 0 =
        ramseyThreeSixLocalBitmaskIncidentCount
          ramseyThreeSixLocalBitEdgeOrder v := by
  native_decide

theorem ramseyThreeSixLocalBitmaskTargetDegree_eq_localTargetDegree
    (i : Fin 12) :
    ramseyThreeSixLocalBitmaskTargetDegree i.val =
      ramseyThreeSixLocalTargetDegree i := by
  native_decide +revert

theorem ramseyThreeSixLocalBitmaskTriangleMasks_length :
    ramseyThreeSixLocalBitmaskTriangleMasks.length = 28 := by
  native_decide

theorem ramseyThreeSixLocalBitmaskFiveMasks_length :
    ramseyThreeSixLocalBitmaskFiveMasks.length = 792 := by
  native_decide

theorem ramseyThreeSixLocalBitmaskCandidateMasks_length :
    ramseyThreeSixLocalBitmaskCandidateMasks.length = 4 := by
  native_decide

theorem ramseyThreeSixLocalCandidateEdgeLists_bitmask_eq :
    ramseyThreeSixLocalCandidateEdgeLists.map
        ramseyThreeSixLocalBitmaskOfEdgeList =
      ramseyThreeSixLocalBitmaskCandidateMasks := by
  native_decide

theorem ramseyThreeSixLocalBitmaskCandidateMasks_edgeListWitnessBool :
    ∀ m ∈ ramseyThreeSixLocalBitmaskCandidateMasks,
      ∃ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
        ramseyThreeSixLocalBitmaskOfEdgeList E = m ∧
          ramseyThreeSixLocalMixedBlueObstructionFromEdgeListBool E = true := by
  native_decide

theorem ramseyThreeSixLocalBitmaskCandidateMasks_edgeListWitness :
    ∀ m ∈ ramseyThreeSixLocalBitmaskCandidateMasks,
      ∃ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
        ramseyThreeSixLocalBitmaskOfEdgeList E = m ∧
          ramseyThreeSixLocalMixedBlueObstructionFromEdgeList E := by
  intro m hm
  rcases ramseyThreeSixLocalBitmaskCandidateMasks_edgeListWitnessBool m hm with
    ⟨E, hE, hmask, hobs⟩
  exact ⟨E, hE, hmask,
    ramseyThreeSixLocalMixedBlueObstructionFromEdgeList_of_bool hobs⟩

theorem ramseyThreeSixLocalBitmaskCandidateMasks_graphWitness :
    ∀ m ∈ ramseyThreeSixLocalBitmaskCandidateMasks,
      ∃ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
        ramseyThreeSixLocalBitmaskOfEdgeList E = m ∧
          ramseyThreeSixLocalMixedBlueObstruction
            (ramseyThreeSixLocalGraphFromEdgeList E) := by
  intro m hm
  rcases ramseyThreeSixLocalBitmaskCandidateMasks_edgeListWitness m hm with
    ⟨E, hE, hmask, hobs⟩
  exact ⟨E, hE, hmask,
    ramseyThreeSixLocalMixedBlueObstruction_graph_of_edgeList hobs⟩

theorem ramseyThreeSixLocalBitmaskIsCandidate_iff_mem {m : Nat} :
    ramseyThreeSixLocalBitmaskIsCandidate m = true ↔
      m ∈ ramseyThreeSixLocalBitmaskCandidateMasks := by
  constructor
  · intro hm
    unfold ramseyThreeSixLocalBitmaskIsCandidate at hm
    rw [List.any_eq_true] at hm
    rcases hm with ⟨c, hc, hcm⟩
    rw [beq_iff_eq] at hcm
    simpa [hcm] using hc
  · intro hm
    unfold ramseyThreeSixLocalBitmaskIsCandidate
    rw [List.any_eq_true]
    exact ⟨m, hm, by simp⟩

theorem ramseyThreeSixLocalBitmaskCandidateMasks_edgeListWitness_of_bool
    {m : Nat} (hm : ramseyThreeSixLocalBitmaskIsCandidate m = true) :
    ∃ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      ramseyThreeSixLocalBitmaskOfEdgeList E = m ∧
        ramseyThreeSixLocalMixedBlueObstructionFromEdgeList E :=
  ramseyThreeSixLocalBitmaskCandidateMasks_edgeListWitness
    m (ramseyThreeSixLocalBitmaskIsCandidate_iff_mem.mp hm)

theorem ramseyThreeSixLocalBitmaskCandidateMasks_graphWitness_of_bool
    {m : Nat} (hm : ramseyThreeSixLocalBitmaskIsCandidate m = true) :
    ∃ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      ramseyThreeSixLocalBitmaskOfEdgeList E = m ∧
        ramseyThreeSixLocalMixedBlueObstruction
          (ramseyThreeSixLocalGraphFromEdgeList E) :=
  ramseyThreeSixLocalBitmaskCandidateMasks_graphWitness
    m (ramseyThreeSixLocalBitmaskIsCandidate_iff_mem.mp hm)

end FiniteRamsey
