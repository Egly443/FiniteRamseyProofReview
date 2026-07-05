import FiniteRamsey.Ramsey36.LocalLabelRealization

/-!
# Ramsey R(3,6): local obstruction list search

Extracted dependency layer for the certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

open SimpleGraph

def ramseyThreeSixLocalEdgeAllowed (i j : Fin 12) : Prop :=
  Disjoint (ramseyThreeSixLocalLabel i) (ramseyThreeSixLocalLabel j)

def ramseyThreeSixLocalMixedBlueWitness
    (G : SimpleGraph (Fin 12)) (A : Finset (Fin 5)) (B : Finset (Fin 12)) : Prop :=
  A.card + B.card = 6 ∧
    (∀ i ∈ B, Disjoint A (ramseyThreeSixLocalLabel i)) ∧
    ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ¬ G.Adj i j

def ramseyThreeSixLocalAdmissible (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] : Prop :=
  (∀ i j : Fin 12, G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j) ∧
    (∀ i : Fin 12, G.degree i = ramseyThreeSixLocalTargetDegree i) ∧
    G.CliqueFree 3 ∧
    Gᶜ.CliqueFree 5

def ramseyThreeSixLocalMixedBlueObstruction (G : SimpleGraph (Fin 12)) : Prop :=
  ∃ A : Finset (Fin 5), ∃ B : Finset (Fin 12),
    ramseyThreeSixLocalMixedBlueWitness G A B

abbrev RamseyThreeSixLocalEdge := Fin 12 × Fin 12

def ramseyThreeSixLocalAllowedEdgeList : List RamseyThreeSixLocalEdge :=
  [
    ((0 : Fin 12), (1 : Fin 12)),
    ((0 : Fin 12), (2 : Fin 12)),
    ((0 : Fin 12), (3 : Fin 12)),
    ((0 : Fin 12), (7 : Fin 12)),
    ((0 : Fin 12), (8 : Fin 12)),
    ((0 : Fin 12), (9 : Fin 12)),
    ((0 : Fin 12), (10 : Fin 12)),
    ((0 : Fin 12), (11 : Fin 12)),
    ((1 : Fin 12), (2 : Fin 12)),
    ((1 : Fin 12), (3 : Fin 12)),
    ((1 : Fin 12), (4 : Fin 12)),
    ((1 : Fin 12), (5 : Fin 12)),
    ((1 : Fin 12), (6 : Fin 12)),
    ((1 : Fin 12), (10 : Fin 12)),
    ((1 : Fin 12), (11 : Fin 12)),
    ((2 : Fin 12), (3 : Fin 12)),
    ((2 : Fin 12), (5 : Fin 12)),
    ((2 : Fin 12), (6 : Fin 12)),
    ((2 : Fin 12), (8 : Fin 12)),
    ((2 : Fin 12), (9 : Fin 12)),
    ((2 : Fin 12), (11 : Fin 12)),
    ((3 : Fin 12), (4 : Fin 12)),
    ((3 : Fin 12), (6 : Fin 12)),
    ((3 : Fin 12), (7 : Fin 12)),
    ((3 : Fin 12), (9 : Fin 12)),
    ((3 : Fin 12), (10 : Fin 12)),
    ((4 : Fin 12), (8 : Fin 12)),
    ((4 : Fin 12), (9 : Fin 12)),
    ((4 : Fin 12), (11 : Fin 12)),
    ((5 : Fin 12), (7 : Fin 12)),
    ((5 : Fin 12), (9 : Fin 12)),
    ((5 : Fin 12), (10 : Fin 12)),
    ((6 : Fin 12), (7 : Fin 12)),
    ((6 : Fin 12), (8 : Fin 12)),
    ((7 : Fin 12), (11 : Fin 12)),
    ((8 : Fin 12), (10 : Fin 12))
  ]

def ramseyThreeSixLocalAdjFromEdgeList
    (E : List RamseyThreeSixLocalEdge) (i j : Fin 12) : Bool :=
  if i = j then
    false
  else if i.val < j.val then
    decide ((i, j) ∈ E)
  else
    decide ((j, i) ∈ E)

def ramseyThreeSixLocalDegreeFromEdgeList
    (E : List RamseyThreeSixLocalEdge) (i : Fin 12) : Nat :=
  ((Finset.univ : Finset (Fin 12)).filter fun j =>
    ramseyThreeSixLocalAdjFromEdgeList E i j = true).card

def ramseyThreeSixLocalRemainingIncidentCountFromEdgeList
    (U : List RamseyThreeSixLocalEdge) (i : Fin 12) : Nat :=
  (U.filter fun e => decide (e.1 = i ∨ e.2 = i)).length

def ramseyThreeSixLocalHasTriangleFromEdgeList
    (E : List RamseyThreeSixLocalEdge) : Bool :=
  decide <| ∃ a b c : Fin 12,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ramseyThreeSixLocalAdjFromEdgeList E a b = true ∧
      ramseyThreeSixLocalAdjFromEdgeList E a c = true ∧
      ramseyThreeSixLocalAdjFromEdgeList E b c = true

def ramseyThreeSixLocalForcedBlueFiveFromEdgeList
    (E U : List RamseyThreeSixLocalEdge) : Bool :=
  decide <| ∃ S ∈ (Finset.univ : Finset (Fin 12)).powersetCard 5,
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ramseyThreeSixLocalAdjFromEdgeList E i j = false ∧
        ramseyThreeSixLocalAdjFromEdgeList U i j = false

def ramseyThreeSixLocalMixedBlueWitnessFromEdgeList
    (E : List RamseyThreeSixLocalEdge) (A : Finset (Fin 5)) (B : Finset (Fin 12)) :
    Prop :=
  A.card + B.card = 6 ∧
    (∀ i ∈ B, Disjoint A (ramseyThreeSixLocalLabel i)) ∧
    ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
      ramseyThreeSixLocalAdjFromEdgeList E i j = false

def ramseyThreeSixLocalMixedBlueObstructionFromEdgeList
    (E : List RamseyThreeSixLocalEdge) : Prop :=
  ∃ A : Finset (Fin 5), ∃ B : Finset (Fin 12),
    ramseyThreeSixLocalMixedBlueWitnessFromEdgeList E A B

def ramseyThreeSixLocalMixedBlueWitnessFromEdgeListBool
    (E : List RamseyThreeSixLocalEdge) (A : Finset (Fin 5)) (B : Finset (Fin 12)) :
    Bool :=
  decide <|
    A.card + B.card = 6 ∧
      (∀ i ∈ B, (A ∩ ramseyThreeSixLocalLabel i).card = 0) ∧
      ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
        ramseyThreeSixLocalAdjFromEdgeList E i j = false

def ramseyThreeSixLocalMixedBlueObstructionFromEdgeListBool
    (E : List RamseyThreeSixLocalEdge) : Bool :=
  decide <| 0 <
    (((Finset.univ : Finset (Fin 5)).powerset.product
      (Finset.univ : Finset (Fin 12)).powerset).filter fun p =>
        ramseyThreeSixLocalMixedBlueWitnessFromEdgeListBool E p.1 p.2 = true).card

def ramseyThreeSixLocalSearchBranchImpossibleFromEdgeList
    (E U : List RamseyThreeSixLocalEdge) : Bool :=
  decide (∃ i : Fin 12,
    ramseyThreeSixLocalTargetDegree i < ramseyThreeSixLocalDegreeFromEdgeList E i) ||
  decide (∃ i : Fin 12,
    ramseyThreeSixLocalDegreeFromEdgeList E i +
        ramseyThreeSixLocalRemainingIncidentCountFromEdgeList U i <
      ramseyThreeSixLocalTargetDegree i) ||
  ramseyThreeSixLocalHasTriangleFromEdgeList E ||
  ramseyThreeSixLocalForcedBlueFiveFromEdgeList E U

def ramseyThreeSixLocalEdgeScore
    (E : List RamseyThreeSixLocalEdge) (e : RamseyThreeSixLocalEdge) : Nat :=
  Nat.min
    (ramseyThreeSixLocalTargetDegree e.1 - ramseyThreeSixLocalDegreeFromEdgeList E e.1)
    (ramseyThreeSixLocalTargetDegree e.2 - ramseyThreeSixLocalDegreeFromEdgeList E e.2)

def ramseyThreeSixLocalChooseEdge
    (E U : List RamseyThreeSixLocalEdge) : Option RamseyThreeSixLocalEdge :=
  U.foldl
    (fun best e =>
      match best with
      | none => some e
      | some b =>
          if ramseyThreeSixLocalEdgeScore E e < ramseyThreeSixLocalEdgeScore E b then
            some e
          else
            some b)
    none

def ramseyThreeSixLocalObstructionSearchAux :
    Nat → List RamseyThreeSixLocalEdge → List RamseyThreeSixLocalEdge → Bool
  | 0, E, U =>
      if ramseyThreeSixLocalSearchBranchImpossibleFromEdgeList E U then
        true
      else
        ramseyThreeSixLocalMixedBlueObstructionFromEdgeListBool E
  | fuel + 1, E, U =>
      if ramseyThreeSixLocalSearchBranchImpossibleFromEdgeList E U then
        true
      else
        match ramseyThreeSixLocalChooseEdge E U with
        | none => ramseyThreeSixLocalMixedBlueObstructionFromEdgeListBool E
        | some e =>
            let U' := U.erase e
            ramseyThreeSixLocalObstructionSearchAux fuel (e :: E) U' &&
              ramseyThreeSixLocalObstructionSearchAux fuel E U'

def ramseyThreeSixLocalObstructionSearch : Bool :=
  ramseyThreeSixLocalObstructionSearchAux 36 [] ramseyThreeSixLocalAllowedEdgeList

theorem ramseyThreeSixLocalAllowedEdgeList_length :
    ramseyThreeSixLocalAllowedEdgeList.length = 36 := by
  native_decide

def ramseyThreeSixLocalCanonicalEdges : List RamseyThreeSixLocalEdge :=
  [
    ((0 : Fin 12), (2 : Fin 12)),
    ((0 : Fin 12), (3 : Fin 12)),
    ((0 : Fin 12), (7 : Fin 12)),
    ((0 : Fin 12), (9 : Fin 12)),
    ((1 : Fin 12), (2 : Fin 12)),
    ((1 : Fin 12), (3 : Fin 12)),
    ((1 : Fin 12), (5 : Fin 12)),
    ((1 : Fin 12), (6 : Fin 12)),
    ((2 : Fin 12), (8 : Fin 12)),
    ((2 : Fin 12), (11 : Fin 12)),
    ((3 : Fin 12), (4 : Fin 12)),
    ((3 : Fin 12), (10 : Fin 12)),
    ((4 : Fin 12), (9 : Fin 12)),
    ((4 : Fin 12), (11 : Fin 12)),
    ((5 : Fin 12), (9 : Fin 12)),
    ((5 : Fin 12), (10 : Fin 12)),
    ((6 : Fin 12), (7 : Fin 12)),
    ((6 : Fin 12), (8 : Fin 12)),
    ((7 : Fin 12), (11 : Fin 12)),
    ((8 : Fin 12), (10 : Fin 12))
  ]

theorem ramseyThreeSixLocalCanonicalEdges_length :
    ramseyThreeSixLocalCanonicalEdges.length = 20 := by
  native_decide

theorem ramseyThreeSixLocalCanonicalBranchPossible :
    ramseyThreeSixLocalSearchBranchImpossibleFromEdgeList
      ramseyThreeSixLocalCanonicalEdges [] = false := by
  native_decide

theorem ramseyThreeSixLocalCanonicalMixedBlueWitness :
    ramseyThreeSixLocalMixedBlueWitnessFromEdgeListBool
      ramseyThreeSixLocalCanonicalEdges
      ({(1 : Fin 5), (3 : Fin 5)} : Finset (Fin 5))
      ({(0 : Fin 12), (4 : Fin 12), (6 : Fin 12), (10 : Fin 12)} :
        Finset (Fin 12)) = true := by
  native_decide

theorem ramseyThreeSixLocalCanonicalMixedBlueObstruction :
    ramseyThreeSixLocalMixedBlueObstructionFromEdgeListBool
      ramseyThreeSixLocalCanonicalEdges = true := by
  native_decide

theorem ramseyThreeSixLocalMixedBlueWitnessFromEdgeList_of_bool
    {E : List RamseyThreeSixLocalEdge} {A : Finset (Fin 5)} {B : Finset (Fin 12)}
    (h : ramseyThreeSixLocalMixedBlueWitnessFromEdgeListBool E A B = true) :
    ramseyThreeSixLocalMixedBlueWitnessFromEdgeList E A B := by
  rw [ramseyThreeSixLocalMixedBlueWitnessFromEdgeListBool,
    decide_eq_true_eq] at h
  rcases h with ⟨hcard, hdisjCard, hblue⟩
  refine ⟨hcard, ?_, hblue⟩
  intro i hi
  rw [Finset.disjoint_left]
  intro x hxA hxLabel
  have hxInter : x ∈ A ∩ ramseyThreeSixLocalLabel i := by
    exact Finset.mem_inter.mpr ⟨hxA, hxLabel⟩
  have hpos : 0 < (A ∩ ramseyThreeSixLocalLabel i).card :=
    Finset.card_pos.mpr ⟨x, hxInter⟩
  have hzero := hdisjCard i hi
  omega

theorem ramseyThreeSixLocalMixedBlueObstructionFromEdgeList_of_bool
    {E : List RamseyThreeSixLocalEdge}
    (h : ramseyThreeSixLocalMixedBlueObstructionFromEdgeListBool E = true) :
    ramseyThreeSixLocalMixedBlueObstructionFromEdgeList E := by
  rw [ramseyThreeSixLocalMixedBlueObstructionFromEdgeListBool,
    decide_eq_true_eq] at h
  rcases Finset.card_pos.mp h with ⟨p, hp⟩
  rw [Finset.mem_filter] at hp
  refine ⟨p.1, p.2, ?_⟩
  exact ramseyThreeSixLocalMixedBlueWitnessFromEdgeList_of_bool hp.2

theorem ramseyThreeSixLocalAdjFromEdgeList_comm
    (E : List RamseyThreeSixLocalEdge) (i j : Fin 12) :
    ramseyThreeSixLocalAdjFromEdgeList E i j =
      ramseyThreeSixLocalAdjFromEdgeList E j i := by
  unfold ramseyThreeSixLocalAdjFromEdgeList
  by_cases hij : i = j
  · subst j
    simp
  · have hji : j ≠ i := fun h => hij h.symm
    by_cases hlt : i.val < j.val
    · have hnlt : ¬ j.val < i.val := by omega
      simp [hij, hji, hlt, hnlt]
    · have hneval : i.val ≠ j.val := by
        intro hval
        exact hij (Fin.ext hval)
      have hgt : j.val < i.val := by omega
      simp [hij, hji, hlt, hgt]

def ramseyThreeSixLocalGraphFromEdgeList
    (E : List RamseyThreeSixLocalEdge) : SimpleGraph (Fin 12) where
  Adj i j := ramseyThreeSixLocalAdjFromEdgeList E i j = true
  symm := ⟨by
    intro i j h
    rw [← ramseyThreeSixLocalAdjFromEdgeList_comm E i j]
    exact h⟩
  loopless := ⟨by
    intro i h
    simp [ramseyThreeSixLocalAdjFromEdgeList] at h⟩

instance ramseyThreeSixLocalGraphFromEdgeList_decidableRel
    (E : List RamseyThreeSixLocalEdge) :
    DecidableRel (ramseyThreeSixLocalGraphFromEdgeList E).Adj := by
  intro i j
  unfold ramseyThreeSixLocalGraphFromEdgeList
  infer_instance

@[simp]
theorem ramseyThreeSixLocalGraphFromEdgeList_adj_iff
    {E : List RamseyThreeSixLocalEdge} {i j : Fin 12} :
    (ramseyThreeSixLocalGraphFromEdgeList E).Adj i j ↔
      ramseyThreeSixLocalAdjFromEdgeList E i j = true :=
  Iff.rfl

theorem ramseyThreeSixLocalMixedBlueWitness_graph_of_edgeList
    {E : List RamseyThreeSixLocalEdge} {A : Finset (Fin 5)}
    {B : Finset (Fin 12)}
    (h : ramseyThreeSixLocalMixedBlueWitnessFromEdgeList E A B) :
    ramseyThreeSixLocalMixedBlueWitness
      (ramseyThreeSixLocalGraphFromEdgeList E) A B := by
  rcases h with ⟨hcard, hdisj, hblue⟩
  refine ⟨hcard, hdisj, ?_⟩
  intro i hi j hj hij
  rw [ramseyThreeSixLocalGraphFromEdgeList_adj_iff]
  exact Bool.eq_false_iff.mp (hblue i hi j hj hij)

theorem ramseyThreeSixLocalMixedBlueObstruction_graph_of_edgeList
    {E : List RamseyThreeSixLocalEdge}
    (h : ramseyThreeSixLocalMixedBlueObstructionFromEdgeList E) :
    ramseyThreeSixLocalMixedBlueObstruction
      (ramseyThreeSixLocalGraphFromEdgeList E) := by
  rcases h with ⟨A, B, hAB⟩
  exact ⟨A, B, ramseyThreeSixLocalMixedBlueWitness_graph_of_edgeList hAB⟩

theorem ramseyThreeSixLocalHasTriangleFromEdgeList_false_of_graphCliqueFree
    (E : List RamseyThreeSixLocalEdge)
    (hfree : (ramseyThreeSixLocalGraphFromEdgeList E).CliqueFree 3) :
    ramseyThreeSixLocalHasTriangleFromEdgeList E = false := by
  unfold ramseyThreeSixLocalHasTriangleFromEdgeList
  rw [decide_eq_false_iff_not]
  intro h
  rcases h with ⟨a, b, c, _hab, _hac, _hbc, habE, hacE, hbcE⟩
  have htri :
      (ramseyThreeSixLocalGraphFromEdgeList E).IsNClique 3
        ({a, b, c} : Finset (Fin 12)) := by
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨habE, hacE, hbcE⟩
  exact hfree ({a, b, c} : Finset (Fin 12)) htri

theorem ramseyThreeSixLocalForcedBlueFiveFromEdgeList_nil_false_of_graphComplCliqueFree
    (E : List RamseyThreeSixLocalEdge)
    (hfree : (ramseyThreeSixLocalGraphFromEdgeList E)ᶜ.CliqueFree 5) :
    ramseyThreeSixLocalForcedBlueFiveFromEdgeList E [] = false := by
  unfold ramseyThreeSixLocalForcedBlueFiveFromEdgeList
  rw [decide_eq_false_iff_not]
  intro h
  rcases h with ⟨S, hS, hblue⟩
  rw [Finset.mem_powersetCard] at hS
  rcases hS with ⟨_hsubset, hcard⟩
  have hclique :
      ((ramseyThreeSixLocalGraphFromEdgeList E)ᶜ).IsNClique 5 S := by
    refine ⟨?_, hcard⟩
    intro i hi j hj hij
    have hfalse := (hblue i hi j hj hij).1
    rw [SimpleGraph.compl_adj]
    exact ⟨hij, by
      simpa [ramseyThreeSixLocalGraphFromEdgeList_adj_iff] using
        Bool.eq_false_iff.mp hfalse⟩
  exact hfree S hclique

def ramseyThreeSixLocalEdgeAllowedBool (i j : Fin 12) : Bool :=
  (ramseyThreeSixLocalLabel i ∩ ramseyThreeSixLocalLabel j).card == 0

theorem ramseyThreeSixLocalEdgeAllowedBool_iff {i j : Fin 12} :
    ramseyThreeSixLocalEdgeAllowedBool i j = true ↔
      ramseyThreeSixLocalEdgeAllowed i j := by
  rw [ramseyThreeSixLocalEdgeAllowedBool, beq_iff_eq]
  constructor
  · intro h
    rw [ramseyThreeSixLocalEdgeAllowed, Finset.disjoint_iff_inter_eq_empty]
    exact Finset.card_eq_zero.mp h
  · intro h
    rw [ramseyThreeSixLocalEdgeAllowed, Finset.disjoint_iff_inter_eq_empty] at h
    exact Finset.card_eq_zero.mpr h

def ramseyThreeSixLocalAllowedPairPresent (i j : Fin 12) : Bool :=
  if i.val < j.val then
    decide ((i, j) ∈ ramseyThreeSixLocalAllowedEdgeList)
  else
    decide ((j, i) ∈ ramseyThreeSixLocalAllowedEdgeList)

theorem ramseyThreeSixLocalAllowedPairPresent_complete_bool :
    ∀ i j : Fin 12,
      (decide (i ≠ j) : Bool) = true →
      ramseyThreeSixLocalEdgeAllowedBool i j = true →
      ramseyThreeSixLocalAllowedPairPresent i j = true := by
  native_decide

theorem ramseyThreeSixLocalAllowedEdgeList_complete (i j : Fin 12)
    (hij : i ≠ j) (hallowed : ramseyThreeSixLocalEdgeAllowed i j) :
    if i.val < j.val then
      (i, j) ∈ ramseyThreeSixLocalAllowedEdgeList
    else
      (j, i) ∈ ramseyThreeSixLocalAllowedEdgeList := by
  have hbool :
      ramseyThreeSixLocalAllowedPairPresent i j = true :=
    ramseyThreeSixLocalAllowedPairPresent_complete_bool i j
      (by simpa using (show (decide (i ≠ j) : Bool) = true from decide_eq_true hij))
      (ramseyThreeSixLocalEdgeAllowedBool_iff.mpr hallowed)
  unfold ramseyThreeSixLocalAllowedPairPresent at hbool
  by_cases hlt : i.val < j.val
  · simpa [hlt] using hbool
  · simpa [hlt] using hbool

def ramseyThreeSixLocalEdgeListFromGraph
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] :
    List RamseyThreeSixLocalEdge :=
  ramseyThreeSixLocalAllowedEdgeList.filter fun e => G.Adj e.1 e.2

theorem ramseyThreeSixLocalGraphFromEdgeListFromGraph_adj_iff
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12, G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (i j : Fin 12) :
    (ramseyThreeSixLocalGraphFromEdgeList
      (ramseyThreeSixLocalEdgeListFromGraph G)).Adj i j ↔ G.Adj i j := by
  rw [ramseyThreeSixLocalGraphFromEdgeList_adj_iff]
  unfold ramseyThreeSixLocalAdjFromEdgeList
  by_cases hij : i = j
  · subst j
    simp
  · by_cases hlt : i.val < j.val
    · simp [hij, hlt, ramseyThreeSixLocalEdgeListFromGraph]
      intro h
      simpa [hlt] using
        ramseyThreeSixLocalAllowedEdgeList_complete i j hij (hallowed i j h)
    · have hji : j ≠ i := fun h => hij h.symm
      have hgt : j.val < i.val := by
        have hneval : i.val ≠ j.val := by
          intro hval
          exact hij (Fin.ext hval)
        omega
      simp [hij, hlt, ramseyThreeSixLocalEdgeListFromGraph]
      constructor
      · intro h
        exact h.2.symm
      · intro h
        exact ⟨by
          simpa [hgt] using
            ramseyThreeSixLocalAllowedEdgeList_complete j i hji
              (hallowed j i h.symm),
          h.symm⟩

theorem ramseyThreeSixLocalGraphFromEdgeListFromGraph_eq
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12, G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j) :
    ramseyThreeSixLocalGraphFromEdgeList
      (ramseyThreeSixLocalEdgeListFromGraph G) = G := by
  ext i j
  exact ramseyThreeSixLocalGraphFromEdgeListFromGraph_adj_iff G hallowed i j

theorem ramseyThreeSixLocalHasTriangleFromEdgeListFromGraph_false_of_graphCliqueFree
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12, G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (hfree : G.CliqueFree 3) :
    ramseyThreeSixLocalHasTriangleFromEdgeList
      (ramseyThreeSixLocalEdgeListFromGraph G) = false := by
  exact ramseyThreeSixLocalHasTriangleFromEdgeList_false_of_graphCliqueFree
    (ramseyThreeSixLocalEdgeListFromGraph G) (by
      rw [ramseyThreeSixLocalGraphFromEdgeListFromGraph_eq G hallowed]
      exact hfree)

theorem ramseyThreeSixLocalForcedBlueFiveFromEdgeListFromGraph_nil_false_of_graphComplCliqueFree
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12, G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (hfree : Gᶜ.CliqueFree 5) :
    ramseyThreeSixLocalForcedBlueFiveFromEdgeList
      (ramseyThreeSixLocalEdgeListFromGraph G) [] = false := by
  exact ramseyThreeSixLocalForcedBlueFiveFromEdgeList_nil_false_of_graphComplCliqueFree
    (ramseyThreeSixLocalEdgeListFromGraph G) (by
      rw [ramseyThreeSixLocalGraphFromEdgeListFromGraph_eq G hallowed]
      exact hfree)

theorem ramseyThreeSixLocalDegreeFromEdgeList_eq_graph_degree
    (E : List RamseyThreeSixLocalEdge) (i : Fin 12) :
    ramseyThreeSixLocalDegreeFromEdgeList E i =
      (ramseyThreeSixLocalGraphFromEdgeList E).degree i := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  unfold ramseyThreeSixLocalDegreeFromEdgeList
  congr

theorem ramseyThreeSixLocalDegreeFromEdgeListFromGraph_eq
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12, G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (i : Fin 12) :
    ramseyThreeSixLocalDegreeFromEdgeList
      (ramseyThreeSixLocalEdgeListFromGraph G) i = G.degree i := by
  rw [ramseyThreeSixLocalDegreeFromEdgeList_eq_graph_degree]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [SimpleGraph.neighborFinset_eq_filter]
  congr
  ext j
  simpa [SimpleGraph.mem_neighborFinset] using
    ramseyThreeSixLocalGraphFromEdgeListFromGraph_adj_iff G hallowed i j

theorem ramseyThreeSixLocalAllowedEdgeList_nodup :
    ramseyThreeSixLocalAllowedEdgeList.Nodup := by
  native_decide

theorem ramseyThreeSixLocalAllowedEdgeList_left_lt_right :
    ∀ e ∈ ramseyThreeSixLocalAllowedEdgeList, e.1.val < e.2.val := by
  native_decide

theorem ramseyThreeSixLocalEdgeListFromGraph_nodup
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] :
    (ramseyThreeSixLocalEdgeListFromGraph G).Nodup := by
  unfold ramseyThreeSixLocalEdgeListFromGraph
  exact List.Nodup.filter _ ramseyThreeSixLocalAllowedEdgeList_nodup

theorem ramseyThreeSixLocalEdgeListFromGraph_mem_allowed
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] :
    ∀ e ∈ ramseyThreeSixLocalEdgeListFromGraph G,
      e ∈ ramseyThreeSixLocalAllowedEdgeList := by
  intro e he
  unfold ramseyThreeSixLocalEdgeListFromGraph at he
  exact List.mem_of_mem_filter he

theorem ramseyThreeSixLocalEdgeListFromGraph_targetDegrees
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12, G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (hdegree : ∀ i : Fin 12, G.degree i = ramseyThreeSixLocalTargetDegree i) :
    ∀ i : Fin 12,
      ramseyThreeSixLocalDegreeFromEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G) i =
          ramseyThreeSixLocalTargetDegree i := by
  intro i
  rw [ramseyThreeSixLocalDegreeFromEdgeListFromGraph_eq G hallowed i]
  exact hdegree i

theorem ramseyThreeSixLocalRemainingIncidentCountFromGraph_eq_degree
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed :
      ∀ i j : Fin 12, G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (i : Fin 12) :
    ramseyThreeSixLocalRemainingIncidentCountFromEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G) i =
      G.degree i := by
  unfold ramseyThreeSixLocalRemainingIncidentCountFromEdgeList
  have hnodup :
      ((ramseyThreeSixLocalEdgeListFromGraph G).filter fun e =>
          decide (e.1 = i ∨ e.2 = i)).Nodup := by
    exact List.Nodup.filter _ (ramseyThreeSixLocalEdgeListFromGraph_nodup G)
  rw [← List.toFinset_card_of_nodup hnodup]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let s : Finset RamseyThreeSixLocalEdge :=
    ((ramseyThreeSixLocalEdgeListFromGraph G).filter fun e =>
      decide (e.1 = i ∨ e.2 = i)).toFinset
  change s.card = (G.neighborFinset i).card
  refine Finset.card_bij
    (fun e _ => if e.1 = i then e.2 else e.1) ?mem ?inj ?surj
  · intro e he
    dsimp [s] at he
    have helist :
        e ∈ (ramseyThreeSixLocalEdgeListFromGraph G).filter fun e =>
          decide (e.1 = i ∨ e.2 = i) := by
      simpa using (List.mem_toFinset.mp he)
    have heG : e ∈ ramseyThreeSixLocalEdgeListFromGraph G :=
      (List.mem_filter.mp helist).1
    have hinc : e.1 = i ∨ e.2 = i :=
      of_decide_eq_true (List.mem_filter.mp helist).2
    have hadj : G.Adj e.1 e.2 := by
      unfold ramseyThreeSixLocalEdgeListFromGraph at heG
      exact of_decide_eq_true (List.mem_filter.mp heG).2
    rw [SimpleGraph.mem_neighborFinset]
    by_cases hleft : e.1 = i
    · simp [hleft]
      simpa [hleft] using hadj
    · have hright : e.2 = i := hinc.resolve_left hleft
      simp [hleft]
      simpa [hright] using hadj.symm
  · intro e₁ he₁ e₂ he₂ hmap
    dsimp [s] at he₁ he₂
    have he₁list :
        e₁ ∈ (ramseyThreeSixLocalEdgeListFromGraph G).filter fun e =>
          decide (e.1 = i ∨ e.2 = i) := by
      simpa using (List.mem_toFinset.mp he₁)
    have he₂list :
        e₂ ∈ (ramseyThreeSixLocalEdgeListFromGraph G).filter fun e =>
          decide (e.1 = i ∨ e.2 = i) := by
      simpa using (List.mem_toFinset.mp he₂)
    have he₁G : e₁ ∈ ramseyThreeSixLocalEdgeListFromGraph G :=
      (List.mem_filter.mp he₁list).1
    have he₂G : e₂ ∈ ramseyThreeSixLocalEdgeListFromGraph G :=
      (List.mem_filter.mp he₂list).1
    have hinc₁ : e₁.1 = i ∨ e₁.2 = i :=
      of_decide_eq_true (List.mem_filter.mp he₁list).2
    have hinc₂ : e₂.1 = i ∨ e₂.2 = i :=
      of_decide_eq_true (List.mem_filter.mp he₂list).2
    have hall₁ : e₁ ∈ ramseyThreeSixLocalAllowedEdgeList :=
      ramseyThreeSixLocalEdgeListFromGraph_mem_allowed G e₁ he₁G
    have hall₂ : e₂ ∈ ramseyThreeSixLocalAllowedEdgeList :=
      ramseyThreeSixLocalEdgeListFromGraph_mem_allowed G e₂ he₂G
    have hlt₁ := ramseyThreeSixLocalAllowedEdgeList_left_lt_right e₁ hall₁
    have hlt₂ := ramseyThreeSixLocalAllowedEdgeList_left_lt_right e₂ hall₂
    by_cases h₁left : e₁.1 = i
    · by_cases h₂left : e₂.1 = i
      · have hright : e₁.2 = e₂.2 := by
          simpa [h₁left, h₂left] using hmap
        exact Prod.ext (h₁left.trans h₂left.symm) hright
      · have h₂right : e₂.2 = i := hinc₂.resolve_left h₂left
        have hright : e₁.2 = e₂.1 := by
          simpa [h₁left, h₂left] using hmap
        have hi_lt : i.val < e₂.1.val := by
          simpa [h₁left, hright] using hlt₁
        have hlt_i : e₂.1.val < i.val := by
          simpa [h₂right] using hlt₂
        omega
    · have h₁right : e₁.2 = i := hinc₁.resolve_left h₁left
      by_cases h₂left : e₂.1 = i
      · have hleft : e₁.1 = e₂.2 := by
          simpa [h₁left, h₂left] using hmap
        have hlt_i : e₂.2.val < i.val := by
          simpa [h₁right, hleft] using hlt₁
        have hi_lt : i.val < e₂.2.val := by
          simpa [h₂left] using hlt₂
        omega
      · have h₂right : e₂.2 = i := hinc₂.resolve_left h₂left
        have hleft : e₁.1 = e₂.1 := by
          simpa [h₁left, h₂left] using hmap
        exact Prod.ext hleft (h₁right.trans h₂right.symm)
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset] at hj
    have hji : j ≠ i := hj.ne.symm
    by_cases hlt : i.val < j.val
    · let e : RamseyThreeSixLocalEdge := (i, j)
      have heAllowed : e ∈ ramseyThreeSixLocalAllowedEdgeList := by
        simpa [e, hlt] using
          ramseyThreeSixLocalAllowedEdgeList_complete i j hj.ne
            (hallowed i j hj)
      have heGraph : e ∈ ramseyThreeSixLocalEdgeListFromGraph G := by
        unfold ramseyThreeSixLocalEdgeListFromGraph
        simp [e, heAllowed, hj]
      refine ⟨e, ?_, ?_⟩
      · dsimp [s]
        apply List.mem_toFinset.mpr
        simp [e, heGraph]
      · simp [e]
    · have hgt : j.val < i.val := by
        have hneval : i.val ≠ j.val := by
          intro hval
          exact hji (Fin.ext hval.symm)
        omega
      let e : RamseyThreeSixLocalEdge := (j, i)
      have heAllowed : e ∈ ramseyThreeSixLocalAllowedEdgeList := by
        simpa [e, hgt] using
          ramseyThreeSixLocalAllowedEdgeList_complete j i hji
            (hallowed j i hj.symm)
      have heGraph : e ∈ ramseyThreeSixLocalEdgeListFromGraph G := by
        unfold ramseyThreeSixLocalEdgeListFromGraph
        simp [e, heAllowed, hj.symm]
      refine ⟨e, ?_, ?_⟩
      · dsimp [s]
        apply List.mem_toFinset.mpr
        simp [e, heGraph]
      · simp [e, hji]

theorem ramseyThreeSixLocalEdgeListFromGraph_coreAdmissibleBool
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12, G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (hdegree : ∀ i : Fin 12, G.degree i = ramseyThreeSixLocalTargetDegree i) :
    ((decide (ramseyThreeSixLocalEdgeListFromGraph G).Nodup) &&
      (decide (∀ e ∈ ramseyThreeSixLocalEdgeListFromGraph G,
        e ∈ ramseyThreeSixLocalAllowedEdgeList)) &&
      (decide (∀ i : Fin 12,
        ramseyThreeSixLocalDegreeFromEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G) i =
            ramseyThreeSixLocalTargetDegree i))) = true := by
  have hnodup : (ramseyThreeSixLocalEdgeListFromGraph G).Nodup :=
    ramseyThreeSixLocalEdgeListFromGraph_nodup G
  have hmem :
      ∀ e ∈ ramseyThreeSixLocalEdgeListFromGraph G,
        e ∈ ramseyThreeSixLocalAllowedEdgeList :=
    ramseyThreeSixLocalEdgeListFromGraph_mem_allowed G
  have hdeg :
      ∀ i : Fin 12,
        ramseyThreeSixLocalDegreeFromEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G) i =
            ramseyThreeSixLocalTargetDegree i :=
    ramseyThreeSixLocalEdgeListFromGraph_targetDegrees G hallowed hdegree
  simp [hnodup, hdeg]
  intro a b h
  exact hmem (a, b) h

def ramseyThreeSixLocalCandidateEdgeLists : List (List RamseyThreeSixLocalEdge) :=
  [
    ramseyThreeSixLocalCanonicalEdges,
    [
      ((0 : Fin 12), (2 : Fin 12)),
      ((0 : Fin 12), (3 : Fin 12)),
      ((0 : Fin 12), (7 : Fin 12)),
      ((0 : Fin 12), (10 : Fin 12)),
      ((1 : Fin 12), (2 : Fin 12)),
      ((1 : Fin 12), (3 : Fin 12)),
      ((1 : Fin 12), (5 : Fin 12)),
      ((1 : Fin 12), (11 : Fin 12)),
      ((2 : Fin 12), (8 : Fin 12)),
      ((2 : Fin 12), (9 : Fin 12)),
      ((3 : Fin 12), (4 : Fin 12)),
      ((3 : Fin 12), (6 : Fin 12)),
      ((4 : Fin 12), (9 : Fin 12)),
      ((4 : Fin 12), (11 : Fin 12)),
      ((5 : Fin 12), (9 : Fin 12)),
      ((5 : Fin 12), (10 : Fin 12)),
      ((6 : Fin 12), (7 : Fin 12)),
      ((6 : Fin 12), (8 : Fin 12)),
      ((7 : Fin 12), (11 : Fin 12)),
      ((8 : Fin 12), (10 : Fin 12))
    ],
    [
      ((0 : Fin 12), (2 : Fin 12)),
      ((0 : Fin 12), (3 : Fin 12)),
      ((0 : Fin 12), (8 : Fin 12)),
      ((0 : Fin 12), (9 : Fin 12)),
      ((1 : Fin 12), (2 : Fin 12)),
      ((1 : Fin 12), (3 : Fin 12)),
      ((1 : Fin 12), (4 : Fin 12)),
      ((1 : Fin 12), (6 : Fin 12)),
      ((2 : Fin 12), (5 : Fin 12)),
      ((2 : Fin 12), (11 : Fin 12)),
      ((3 : Fin 12), (7 : Fin 12)),
      ((3 : Fin 12), (10 : Fin 12)),
      ((4 : Fin 12), (9 : Fin 12)),
      ((4 : Fin 12), (11 : Fin 12)),
      ((5 : Fin 12), (9 : Fin 12)),
      ((5 : Fin 12), (10 : Fin 12)),
      ((6 : Fin 12), (7 : Fin 12)),
      ((6 : Fin 12), (8 : Fin 12)),
      ((7 : Fin 12), (11 : Fin 12)),
      ((8 : Fin 12), (10 : Fin 12))
    ],
    [
      ((0 : Fin 12), (2 : Fin 12)),
      ((0 : Fin 12), (3 : Fin 12)),
      ((0 : Fin 12), (8 : Fin 12)),
      ((0 : Fin 12), (11 : Fin 12)),
      ((1 : Fin 12), (2 : Fin 12)),
      ((1 : Fin 12), (3 : Fin 12)),
      ((1 : Fin 12), (4 : Fin 12)),
      ((1 : Fin 12), (10 : Fin 12)),
      ((2 : Fin 12), (5 : Fin 12)),
      ((2 : Fin 12), (6 : Fin 12)),
      ((3 : Fin 12), (7 : Fin 12)),
      ((3 : Fin 12), (9 : Fin 12)),
      ((4 : Fin 12), (9 : Fin 12)),
      ((4 : Fin 12), (11 : Fin 12)),
      ((5 : Fin 12), (9 : Fin 12)),
      ((5 : Fin 12), (10 : Fin 12)),
      ((6 : Fin 12), (7 : Fin 12)),
      ((6 : Fin 12), (8 : Fin 12)),
      ((7 : Fin 12), (11 : Fin 12)),
      ((8 : Fin 12), (10 : Fin 12))
    ]
  ]

def ramseyThreeSixLocalAdmissibleFromEdgeListBool
    (E : List RamseyThreeSixLocalEdge) : Bool :=
  decide (E.Nodup) &&
  decide (∀ e ∈ E, e ∈ ramseyThreeSixLocalAllowedEdgeList) &&
  decide (∀ i : Fin 12,
    ramseyThreeSixLocalDegreeFromEdgeList E i =
      ramseyThreeSixLocalTargetDegree i) &&
  !ramseyThreeSixLocalHasTriangleFromEdgeList E &&
  !ramseyThreeSixLocalForcedBlueFiveFromEdgeList E []

theorem ramseyThreeSixLocalEdgeListFromGraph_admissibleBool_of_checks
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12, G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (hdegree : ∀ i : Fin 12, G.degree i = ramseyThreeSixLocalTargetDegree i)
    (htriangle :
      ramseyThreeSixLocalHasTriangleFromEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G) = false)
    (hblueFive :
      ramseyThreeSixLocalForcedBlueFiveFromEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G) [] = false) :
    ramseyThreeSixLocalAdmissibleFromEdgeListBool
      (ramseyThreeSixLocalEdgeListFromGraph G) = true := by
  unfold ramseyThreeSixLocalAdmissibleFromEdgeListBool
  rw [htriangle, hblueFive]
  simp
  constructor
  · constructor
    · exact ramseyThreeSixLocalEdgeListFromGraph_nodup G
    · intro a b h
      exact ramseyThreeSixLocalEdgeListFromGraph_mem_allowed G (a, b) h
  · exact ramseyThreeSixLocalEdgeListFromGraph_targetDegrees G hallowed hdegree

theorem ramseyThreeSixLocalEdgeListFromGraph_admissibleBool
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12, G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (hdegree : ∀ i : Fin 12, G.degree i = ramseyThreeSixLocalTargetDegree i)
    (hred : G.CliqueFree 3)
    (hblue : Gᶜ.CliqueFree 5) :
    ramseyThreeSixLocalAdmissibleFromEdgeListBool
      (ramseyThreeSixLocalEdgeListFromGraph G) = true :=
  ramseyThreeSixLocalEdgeListFromGraph_admissibleBool_of_checks
    G hallowed hdegree
    (ramseyThreeSixLocalHasTriangleFromEdgeListFromGraph_false_of_graphCliqueFree
      G hallowed hred)
    (ramseyThreeSixLocalForcedBlueFiveFromEdgeListFromGraph_nil_false_of_graphComplCliqueFree
      G hallowed hblue)

theorem ramseyThreeSixLocalGraphFromEdgeListFromGraph_eq_of_admissible
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalGraphFromEdgeList
      (ramseyThreeSixLocalEdgeListFromGraph G) = G :=
  ramseyThreeSixLocalGraphFromEdgeListFromGraph_eq G hG.1

theorem ramseyThreeSixLocalEdgeListFromGraph_admissibleBool_of_admissible
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalAdmissibleFromEdgeListBool
      (ramseyThreeSixLocalEdgeListFromGraph G) = true :=
  ramseyThreeSixLocalEdgeListFromGraph_admissibleBool
    G hG.1 hG.2.1 hG.2.2.1 hG.2.2.2

theorem ramseyThreeSixLocalCandidateEdgeLists_length :
    ramseyThreeSixLocalCandidateEdgeLists.length = 4 := by
  native_decide

theorem ramseyThreeSixLocalCandidateEdgeLists_all_length_twenty :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists, E.length = 20 := by
  native_decide

theorem ramseyThreeSixLocalCandidateEdgeLists_admissible :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      ramseyThreeSixLocalAdmissibleFromEdgeListBool E = true := by
  native_decide

theorem ramseyThreeSixLocalCandidateEdgeLists_mixedBlueObstruction :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      ramseyThreeSixLocalMixedBlueObstructionFromEdgeListBool E = true := by
  native_decide

theorem ramseyThreeSixLocalCandidateEdgeLists_mixedBlueObstructionProp :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      ramseyThreeSixLocalMixedBlueObstructionFromEdgeList E := by
  intro E hE
  exact ramseyThreeSixLocalMixedBlueObstructionFromEdgeList_of_bool
    (ramseyThreeSixLocalCandidateEdgeLists_mixedBlueObstruction E hE)

theorem ramseyThreeSixLocalCandidateEdgeLists_graphMixedBlueObstruction :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      ramseyThreeSixLocalMixedBlueObstruction
        (ramseyThreeSixLocalGraphFromEdgeList E) := by
  intro E hE
  exact ramseyThreeSixLocalMixedBlueObstruction_graph_of_edgeList
    (ramseyThreeSixLocalCandidateEdgeLists_mixedBlueObstructionProp E hE)

theorem ramseyThreeSixLocalCandidateEdgeLists_graphRedCliqueFinset_empty :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      (ramseyThreeSixLocalGraphFromEdgeList E).cliqueFinset 3 = ∅ := by
  native_decide

theorem ramseyThreeSixLocalCandidateEdgeLists_graphBlueCliqueFinset_empty :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      (ramseyThreeSixLocalGraphFromEdgeList E)ᶜ.cliqueFinset 5 = ∅ := by
  native_decide

theorem ramseyThreeSixLocalCandidateEdgeLists_graphRedCliqueFree :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      (ramseyThreeSixLocalGraphFromEdgeList E).CliqueFree 3 := by
  intro E hE
  exact SimpleGraph.cliqueFinset_eq_empty_iff.mp
    (ramseyThreeSixLocalCandidateEdgeLists_graphRedCliqueFinset_empty E hE)

theorem ramseyThreeSixLocalCandidateEdgeLists_graphBlueCliqueFree :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      (ramseyThreeSixLocalGraphFromEdgeList E)ᶜ.CliqueFree 5 := by
  intro E hE
  exact SimpleGraph.cliqueFinset_eq_empty_iff.mp
    (ramseyThreeSixLocalCandidateEdgeLists_graphBlueCliqueFinset_empty E hE)

end FiniteRamsey
