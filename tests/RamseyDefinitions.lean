import FiniteRamsey

open FiniteRamsey

def constantRedColoring (V : Type u) : TwoColoring V :=
  fun _ => TwoColor.red

example : ramseyBinomialBound 3 3 = 6 := by
  native_decide

example : HasRedClique (constantRedColoring (Fin 3)) 3 := by
  refine ⟨Finset.univ, ?_⟩
  constructor
  · intro v _ w _ hvw
    change ((constantRedColoring (Fin 3)).labelGraph TwoColor.red).Adj v w
    rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
    exact ⟨(SimpleGraph.top_adj v w).2 hvw, rfl⟩
  · simp

example (C : TwoColoring (Fin 2)) :
    (1 : Fin 2) ∈ colorNeighborSet C TwoColor.red 0 ∨
      (1 : Fin 2) ∈ colorNeighborSet C TwoColor.blue 0 :=
  top_twoColoring_mem_red_or_blue_neighborSet C (by decide)

example : RamseyProperty 1 1 1 := by
  intro C
  left
  refine ⟨Finset.univ, ?_⟩
  constructor
  · simp
  · simp

example (n s : Nat) : RamseyProperty n 0 s :=
  ramseyProperty_red_zero n s

example (n r : Nat) : RamseyProperty n r 0 :=
  ramseyProperty_blue_zero n r

example (s : Nat) : RamseyProperty 1 1 s :=
  ramseyProperty_one_red s

example (r : Nat) : RamseyProperty 1 r 1 :=
  ramseyProperty_one_blue r

example (s : Nat) : RamseyProperty (ramseyBinomialBound 1 (s + 1)) 1 (s + 1) :=
  ramseyProperty_bound_one_red s

example (r : Nat) : RamseyProperty (ramseyBinomialBound (r + 1) 1) (r + 1) 1 :=
  ramseyProperty_bound_one_blue r

example (h : RamseyProperty 1 1 3) : RamseyProperty 4 1 3 :=
  ramseyProperty_mono_vertices (by decide : 1 ≤ 4) h

example (C : TwoColoring (Fin 4)) :
    HasRedClique (C.pullback (Fin.castLEEmb (by decide : 1 ≤ 4))) 1 →
      HasRedClique C 1 := by
  intro h
  rcases h with ⟨s, hs⟩
  exact ⟨s.map (Fin.castLEEmb (by decide : 1 ≤ 4)),
    monochromaticClique_map_pullback C (Fin.castLEEmb (by decide : 1 ≤ 4)) TwoColor.red hs⟩

example (C : TwoColoring (Fin 5)) (v : Fin 5) :
    (redNeighborFinset C v).card + (blueNeighborFinset C v).card = 4 := by
  simpa using card_red_add_blue_neighborFinset C v

example (C : TwoColoring (Fin 5)) (v : Fin 5) :
    (redNeighborFinset C v).card = (colorGraph C TwoColor.red).degree v :=
  redNeighborFinset_card_eq_degree C v

example (C : TwoColoring (Fin 5)) (v : Fin 5) :
    (blueNeighborFinset C v).card = (colorGraph C TwoColor.blue).degree v :=
  blueNeighborFinset_card_eq_degree C v

example {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (S T : Finset V)
    (hS : BlueClique C S.card S)
    (hT : BlueClique C T.card T)
    (hdisj : Disjoint S T)
    (hcross : ∀ a ∈ S, ∀ b ∈ T, a ∈ blueNeighborFinset C b) :
    BlueClique C (S.card + T.card) (S ∪ T) :=
  blueClique_union_of_cross_blue hS hT hdisj hcross

example {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V)
    (hnoRed : ¬ HasRedClique C 3)
    {x z : V}
    (hxz : x ∈ redNeighborFinset C z) :
    Disjoint (redNeighborFinset C x) (redNeighborFinset C z) :=
  redNeighborFinset_disjoint_of_red_adj_of_no_red_triangle C hnoRed hxz

example {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V)
    (hnoRed : ¬ HasRedClique C 3)
    {x z : V}
    (hxz : x ∈ redNeighborFinset C z)
    (A : Finset V) :
    Disjoint (redNeighborFinset C x ∩ A) (redNeighborFinset C z ∩ A) :=
  redNeighborFinset_inter_disjoint_of_red_adj_of_no_red_triangle C hnoRed hxz A

example {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (S : Finset V)
    (hblue : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ∈ blueNeighborFinset C y) :
    BlueClique C S.card S :=
  blueClique_of_pairwise_blueNeighborFinset hblue

example {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V) (A B : Finset V)
    (hnoRed : ¬ HasRedClique C 3)
    (hA : A ⊆ redNeighborFinset C v)
    (hB : B ⊆ blueNeighborFinset C v)
    (hcard : A.card + B.card = 6)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, a ∈ blueNeighborFinset C b)
    (hBblue : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ∈ blueNeighborFinset C y) :
    HasBlueClique C 6 :=
  hasBlueClique_of_red_blue_mixed_witness
    C v hnoRed hA hB hcard hcross hBblue

example (C : TwoColoring (Fin 5)) (v : Fin 5) :
    2 ≤ (redNeighborFinset C v).card ∨ 3 ≤ (blueNeighborFinset C v).card :=
  red_or_blue_neighborFinset_large C v 2 3 (by simp)

example (C : TwoColoring (Fin 5)) :
    HasRedClique C 4 → HasRedClique C 3 :=
  hasRedClique_mono_size (by decide : 3 ≤ 4)

example (h : RamseyProperty 6 4 4) : RamseyProperty 6 3 3 :=
  ramseyProperty_mono_cliqueSizes (by decide : 3 ≤ 4) (by decide : 3 ≤ 4) h

example (m n r s : Nat) (hpos : 0 < m + n)
    (hred : RamseyProperty m r (s + 1))
    (hblue : RamseyProperty n (r + 1) s) :
    RamseyProperty (m + n) (r + 1) (s + 1) :=
  ramseyProperty_recursive m n r s hpos hred hblue

example (m n r s : Nat) (hmpos : 0 < m) (hnpos : 0 < n)
    (hmEven : Even m) (hnEven : Even n)
    (hred : RamseyProperty m r (s + 1))
    (hblue : RamseyProperty n (r + 1) s) :
    RamseyProperty (m + n - 1) (r + 1) (s + 1) :=
  ramseyProperty_recursive_even m n r s hmpos hnpos hmEven hnEven hred hblue

example (r s : Nat)
    (hred : RamseyProperty (ramseyBinomialBound (r + 1) (s + 2)) (r + 1) (s + 2))
    (hblue : RamseyProperty (ramseyBinomialBound (r + 2) (s + 1)) (r + 2) (s + 1)) :
    RamseyProperty (ramseyBinomialBound (r + 2) (s + 2)) (r + 2) (s + 2) :=
  ramseyProperty_bound_succ_succ_step r s hred hblue

example (r s : Nat) : RamseyProperty (ramseyBinomialBound r s) r s :=
  ramsey_upper_bound r s

example : RamseyProperty 6 3 3 := by
  have hbound : ramseyBinomialBound 3 3 = 6 := by
    native_decide
  simpa [hbound] using ramsey_upper_bound 3 3

example (h : RamseyProperty 6 3 3) : ramseyNumber 3 3 ≤ 6 :=
  ramseyNumber_le_of_ramseyProperty h

example (n r s : Nat) : RamseyProperty n r s ↔ ramseyNumber r s ≤ n :=
  ramseyProperty_iff_ramseyNumber_le

example (n r s : Nat) : ¬ RamseyProperty n r s ↔ n < ramseyNumber r s :=
  not_ramseyProperty_iff_lt_ramseyNumber

example : ¬ RamseyProperty 5 3 3 :=
  not_ramseyProperty_five_three_three

example : ¬ RamseyProperty 4 3 3 :=
  not_ramseyProperty_of_le_vertices (by decide : 4 ≤ 5) not_ramseyProperty_five_three_three

example : RamseyLowerCertificate 5 3 3 :=
  cycleFiveLowerCertificate

example : RamseyEdgeListCertificate 5 3 3 :=
  cycleFiveEdgeListLowerCertificate

example : ¬ RamseyProperty 4 3 3 :=
  cycleFiveLowerCertificate.not_ramseyProperty_of_le (by decide : 4 ≤ 5)

example : ¬ RamseyProperty 4 3 3 :=
  cycleFiveEdgeListLowerCertificate.not_ramseyProperty_of_le (by decide : 4 ≤ 5)

example : 4 < ramseyNumber 3 3 :=
  cycleFiveEdgeListLowerCertificate.lt_ramseyNumber_of_le (by decide : 4 ≤ 5)

example : 5 ≤ ramseyNumber 3 3 :=
  cycleFiveEdgeListLowerCertificate.succ_le_ramseyNumber_of_le (by decide : 4 ≤ 5)

example : ¬ RamseyProperty 4 3 3 :=
  not_ramseyProperty_of_le_of_edgeListCertificate cycleFiveEdgeListLowerCertificate
    (by decide : 4 ≤ 5)

example : cycleFiveEdgeListGraph = cycleFiveGraph :=
  cycleFiveEdgeListGraph_eq_cycleFiveGraph

example : generatedCycleFiveGraph = cycleFiveGraph :=
  generatedCycleFiveGraph_eq_cycleFiveGraph

example : ¬ RamseyProperty 5 3 3 :=
  not_ramseyProperty_of_edgeListCertificate cycleFiveEdgeListLowerCertificate

example : 5 < ramseyNumber 3 3 :=
  lt_ramseyNumber_of_edgeListCertificate cycleFiveEdgeListLowerCertificate

example : 6 ≤ ramseyNumber 3 3 :=
  ramseyNumber_three_three_ge_six

example : ramseyNumber 3 3 = 6 :=
  ramseyNumber_eq_succ_of_edgeListCertificate cycleFiveEdgeListLowerCertificate
    ramseyProperty_six_three_three

example : ramseyNumber 3 3 = 6 :=
  ramseyNumber_eq_of_lowerBound_of_ramseyProperty
    ramseyNumber_three_three_ge_six ramseyProperty_six_three_three

example : ramseyNumber 3 3 = 6 :=
  ramseyNumber_eq_of_not_ramseyProperty_of_ramseyProperty_of_le_succ
    not_ramseyProperty_five_three_three ramseyProperty_six_three_three
    (by decide : 6 ≤ 5 + 1)

example : ramseyNumber 3 3 = 6 :=
  cycleFiveEdgeListLowerCertificate.ramseyNumber_eq_of_ramseyProperty_of_le_succ
    ramseyProperty_six_three_three (by decide : 6 ≤ 5 + 1)

example : ramseyNumber 3 3 = 6 :=
  ramseyNumber_eq_of_ramseyProperty_of_le_succ_of_edgeListCertificate
    cycleFiveEdgeListLowerCertificate ramseyProperty_six_three_three
    (by decide : 6 ≤ 5 + 1)

example : ¬ RamseyProperty 5 3 3 :=
  not_ramseyProperty_of_lowerCertificate cycleFiveLowerCertificate

example : colorGraph cycleFiveColoring TwoColor.red = cycleFiveGraph :=
  colorGraph_graphTwoColoring_red cycleFiveGraph

example : colorGraph cycleFiveColoring TwoColor.blue = cycleFiveGraphᶜ :=
  colorGraph_graphTwoColoring_blue cycleFiveGraph

example (C : TwoColoring (Fin 4)) :
    colorGraph (swapColoring C) TwoColor.red = colorGraph C TwoColor.blue :=
  colorGraph_swapColoring_red C

example (n r s : Nat) : RamseyProperty n r s ↔ RamseyProperty n s r :=
  ramseyProperty_comm n r s

example (r s : Nat) : ramseyNumber r s = ramseyNumber s r :=
  ramseyNumber_comm r s

example {r s : Nat} (hr : 0 < r) (hs : 0 < s) : 0 < ramseyNumber r s :=
  ramseyNumber_pos hr hs

example (r s : Nat) :
    ramseyNumber (r + 2) (s + 2) ≤
      ramseyNumber (r + 1) (s + 2) + ramseyNumber (r + 2) (s + 1) :=
  ramseyNumber_recursive_bound r s

example (r s : Nat)
    (hleftEven : Even (ramseyNumber (r + 1) (s + 2)))
    (hrightEven : Even (ramseyNumber (r + 2) (s + 1))) :
    ramseyNumber (r + 2) (s + 2) ≤
      ramseyNumber (r + 1) (s + 2) + ramseyNumber (r + 2) (s + 1) - 1 :=
  ramseyNumber_recursive_bound_even r s hleftEven hrightEven

example (s : Nat) :
    ramseyNumber 3 (s + 2) ≤ ramseyNumber 3 (s + 1) + (s + 2) :=
  ramseyNumber_three_succ_le s

example (s : Nat) (hsEven : Even (s + 2))
    (hprevEven : Even (ramseyNumber 3 (s + 1))) :
    ramseyNumber 3 (s + 2) ≤ ramseyNumber 3 (s + 1) + (s + 2) - 1 :=
  ramseyNumber_three_succ_le_of_even s hsEven hprevEven

example : ramseyNumber 3 4 ≤ 9 := by
  have h := ramseyNumber_recursive_bound_even 1 2
    (by rw [ramseyNumber_two_left]; decide)
    (by rw [ramseyNumber_three_three]; decide)
  simpa [ramseyNumber_two_left, ramseyNumber_three_three] using h

example : ¬ RamseyProperty 5 3 3 :=
  not_ramseyProperty_of_cliqueFree_graph cycleFiveGraph
    cycleFiveGraph_cliqueFree_three cycleFiveGraph_compl_cliqueFree_three

example : RamseyProperty 6 3 3 :=
  ramseyProperty_six_three_three

example : RamseyProperty 9 3 4 :=
  ramseyProperty_nine_three_four

example : ramseyNumber 3 4 ≤ 9 :=
  ramseyNumber_three_four_le_nine

example : ramseyNumber 4 3 ≤ 9 :=
  ramseyNumber_four_three_le_nine

example : ramseyNumber 3 3 = 6 :=
  ramseyNumber_three_three

example : ¬ RamseyProperty 8 3 4 :=
  not_ramseyProperty_eight_three_four

example : RamseyLowerCertificate 8 3 4 :=
  mobiusLadderEightLowerCertificate

example : RamseyEdgeListCertificate 8 3 4 :=
  mobiusLadderEightEdgeListLowerCertificate

example : generatedMobiusLadderEightGraph = mobiusLadderEightGraph :=
  generatedMobiusLadderEightGraph_eq_mobiusLadderEightGraph

example : ¬ RamseyProperty 8 3 4 :=
  not_ramseyProperty_of_edgeListCertificate mobiusLadderEightEdgeListLowerCertificate

example : 9 ≤ ramseyNumber 3 4 :=
  ramseyNumber_three_four_ge_nine

example : ramseyNumber 3 4 = 9 :=
  ramseyNumber_eq_succ_of_edgeListCertificate mobiusLadderEightEdgeListLowerCertificate
    ramseyProperty_nine_three_four

example : colorGraph mobiusLadderEightColoring TwoColor.red = mobiusLadderEightGraph :=
  colorGraph_graphTwoColoring_red mobiusLadderEightGraph

example : colorGraph mobiusLadderEightColoring TwoColor.blue = mobiusLadderEightGraphᶜ :=
  colorGraph_graphTwoColoring_blue mobiusLadderEightGraph

example : ¬ HasRedClique mobiusLadderEightColoring 3 :=
  no_red_triangle_mobiusLadderEightColoring

example : ¬ HasBlueClique mobiusLadderEightColoring 4 :=
  no_blue_four_mobiusLadderEightColoring

example : ramseyNumber 3 4 = 9 :=
  ramseyNumber_three_four

example : ramseyNumber 4 3 = 9 :=
  ramseyNumber_four_three

example : RamseyProperty 14 3 5 :=
  ramseyProperty_fourteen_three_five

example : ramseyNumber 3 5 ≤ 14 :=
  ramseyNumber_three_five_le_fourteen

example : ramseyNumber 5 3 ≤ 14 :=
  ramseyNumber_five_three_le_fourteen

example : ¬ RamseyProperty 13 3 5 :=
  not_ramseyProperty_thirteen_three_five

example : RamseyLowerCertificate 13 3 5 :=
  circulantThirteenLowerCertificate

example : RamseyEdgeListCertificate 13 3 5 :=
  circulantThirteenEdgeListLowerCertificate

example : generatedCirculantThirteenGraph = circulantThirteenGraph :=
  generatedCirculantThirteenGraph_eq_circulantThirteenGraph

example : ¬ RamseyProperty 13 3 5 :=
  not_ramseyProperty_of_edgeListCertificate circulantThirteenEdgeListLowerCertificate

example : 14 ≤ ramseyNumber 3 5 :=
  ramseyNumber_three_five_ge_fourteen

example : ramseyNumber 3 5 = 14 :=
  ramseyNumber_eq_succ_of_edgeListCertificate circulantThirteenEdgeListLowerCertificate
    ramseyProperty_fourteen_three_five

example : colorGraph circulantThirteenColoring TwoColor.red = circulantThirteenGraph :=
  colorGraph_graphTwoColoring_red circulantThirteenGraph

example : colorGraph circulantThirteenColoring TwoColor.blue = circulantThirteenGraphᶜ :=
  colorGraph_graphTwoColoring_blue circulantThirteenGraph

example : ¬ HasRedClique circulantThirteenColoring 3 :=
  no_red_triangle_circulantThirteenColoring

example : ¬ HasBlueClique circulantThirteenColoring 5 :=
  no_blue_five_circulantThirteenColoring

example : ramseyNumber 3 5 = 14 :=
  ramseyNumber_three_five

example : ramseyNumber 5 3 = 14 :=
  ramseyNumber_five_three

example : ramseyNumber 3 6 ≤ 19 :=
  ramseyNumber_three_six_le_nineteen

example : RamseyProperty 19 3 6 :=
  ramseyProperty_nineteen_three_six

example : RamseyProperty 18 3 6 :=
  ramseyProperty_eighteen_three_six

example : ramseyNumber 3 6 ≤ 18 :=
  ramseyNumber_three_six_le_eighteen

example : ramseyNumber 3 6 = 18 :=
  ramseyNumber_three_six

example : RamseyProperty 18 3 6 :=
  Ramsey36.property_eighteen_three_six

example : ramseyNumber 3 6 = 18 :=
  Ramsey36.number_three_six

example : RamseyEdgeListCertificate 17 3 6 :=
  ramseyThreeSixSeventeenEdgeListLowerCertificate

example : ¬ RamseyProperty 17 3 6 :=
  not_ramseyProperty_seventeen_three_six

example : ¬ RamseyProperty 16 3 6 :=
  not_ramseyProperty_lt_eighteen_three_six (by decide : 16 < 18)

example : 18 ≤ ramseyNumber 3 6 :=
  ramseyNumber_three_six_ge_eighteen

example : 18 ≤ ramseyNumber 3 6 ∧ ramseyNumber 3 6 ≤ 19 :=
  ramseyNumber_three_six_bounds

example : 18 ≤ ramseyNumber 3 6 ∧ ramseyNumber 3 6 ≤ 19 :=
  ramseyNumber_bounds_of_not_ramseyProperty_of_ramseyProperty
    not_ramseyProperty_seventeen_three_six ramseyProperty_nineteen_three_six

example : 18 ≤ ramseyNumber 3 6 ∧ ramseyNumber 3 6 ≤ 19 :=
  ramseyThreeSixSeventeenEdgeListLowerCertificate.ramseyNumber_bounds
    ramseyProperty_nineteen_three_six

example : 18 ≤ ramseyNumber 3 6 ∧ ramseyNumber 3 6 ≤ 19 :=
  ramseyNumber_bounds_of_edgeListCertificate
    ramseyThreeSixSeventeenEdgeListLowerCertificate ramseyProperty_nineteen_three_six

example {V W : Type} (C : TwoColoring W) (f : V ↪ W)
    (hnoRed : ¬ HasRedClique C 3) :
    ¬ HasRedClique (C.pullback f) 3 :=
  not_hasRedClique_pullback_of_not_hasRedClique C f hnoRed

example {V : Type} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 13)
    (C : TwoColoring V)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 5)
    (v : V) :
    (redNeighborFinset C v).card = 4 :=
  redNeighborFinset_card_eq_four_of_card_thirteen_no_red_triangle_no_blue_five
    hcard C hnoRed hnoBlue v

example {V : Type} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 13)
    (C : TwoColoring V)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 5) :
    (colorGraph C TwoColor.red).edgeFinset.card = 26 :=
  red_edgeFinset_card_eq_twenty_six_of_card_thirteen_no_red_triangle_no_blue_five
    hcard C hnoRed hnoBlue

example {V : Type} [Fintype V] [DecidableEq V]
    (C : TwoColoring V)
    (hnoRed : ¬ HasRedClique C 3)
    (v : V) :
    BlueClique C (redNeighborFinset C v).card (redNeighborFinset C v) :=
  redNeighborFinset_blueClique_of_no_red_triangle C hnoRed v

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hlarge : 6 ≤ (redNeighborFinset C v).card)
    (hnoRed : ¬ HasRedClique C 3) :
    HasBlueClique C 6 :=
  hasBlueClique_six_of_six_redNeighbors_of_no_red_triangle C v hlarge hnoRed

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hsmall : (redNeighborFinset C v).card ≤ 3)
    (hnoRed : ¬ HasRedClique C 3) :
    HasBlueClique C 6 :=
  hasBlueClique_six_of_at_most_three_redNeighbors_fin_eighteen C v hsmall hnoRed

example (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (v : Fin 18) :
    (redNeighborFinset C v).card = 4 ∨ (redNeighborFinset C v).card = 5 :=
  redNeighborFinset_card_eq_four_or_five_of_no_red_triangle_no_blue_six
    C hnoRed hnoBlue v

example {V : Type} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {x : V} (hxBlue : x ∈ blueNeighborFinset C v) :
    ∃ y ∈ redNeighborFinset C v, y ∈ redNeighborFinset C x :=
  exists_redNeighbor_in_redNeighborFinset_of_blueNeighbor_of_redNeighborFinset_card_five
    C v hcard hnoRed hnoBlue hxBlue

example {V : Type} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {x : V} (hxBlue : x ∈ blueNeighborFinset C v) :
    0 < (redNeighborFinset C x ∩ redNeighborFinset C v).card :=
  redNeighborFinset_inter_redNeighborFinset_card_pos_of_blueNeighbor_of_redNeighborFinset_card_five
    C v hcard hnoRed hnoBlue hxBlue

example {V : Type} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (blueNeighborFinset C v).card ≤
      ∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card :=
  blueNeighborFinset_card_le_sum_red_cross_neighbors_of_redNeighborFinset_card_five
    C v hcard hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    12 ≤ ∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card :=
  twelve_le_sum_red_cross_neighbors_fin_eighteen_of_redNeighborFinset_card_five
    C v hcard hnoRed hnoBlue

example {α : Type} {ι : Type} [DecidableEq α]
    (s : Finset α) (I : Finset ι) (F : ι → Finset α) (n : Nat)
    (h : ∀ a ∈ s, (I.filter fun i => a ∈ F i).card ≤ n) :
    (∑ i ∈ I, (s ∩ F i).card) ≤ s.card * n :=
  sum_card_inter_le_indexed s I F n h

example {α : Type} {ι : Type} [DecidableEq α]
    (s : Finset α) (I : Finset ι) (F : ι → Finset α) :
    (∑ i ∈ I, (s ∩ F i).card) =
      ∑ a ∈ s, (I.filter fun i => a ∈ F i).card :=
  sum_card_inter_eq_sum_filter_card_indexed s I F

example {V : Type} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (s : Finset V)
    (y : {x // x ∈ s}) :
    (redNeighborFinset
      (C.pullback (Function.Embedding.subtype fun x => x ∈ s)) y).card =
      (redNeighborFinset C y.1 ∩ s).card :=
  redNeighborFinset_pullback_subtype_card_eq C s y

example {V : Type} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v x : V)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x).card =
      (redNeighborFinset C x ∩ redNeighborFinset C v).card +
      (redNeighborFinset C x ∩ blueNeighborFinset C v).card :=
  redNeighborFinset_card_eq_cross_add_internal_of_blueNeighbor
    C v x hxBlue

example {α : Type} {ι : Type} [DecidableEq α]
    (s : Finset α) (I : Finset ι) (F : ι → Finset α) (n : Nat)
    (h : ∀ a ∈ s, n ≤ (I.filter fun i => a ∈ F i).card) :
    s.card * n ≤ ∑ i ∈ I, (s ∩ F i).card :=
  le_sum_card_inter_indexed s I F n h

example {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → Nat) (P : α → Prop) [DecidablePred P]
    (h : ∀ x ∈ s, f x = if P x then 1 else 2) :
    (∑ x ∈ s, f x) =
      (s.filter P).card + 2 * (s.filter fun x => ¬ P x).card :=
  sum_eq_card_filter_add_two_mul_filter_not_of_eq_if_one_two s f P h

example {V : Type} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V) (P : V → Prop) [DecidablePred P]
    (hvP : ¬ P v) :
    (Finset.univ.filter P).card =
      ((redNeighborFinset C v).filter P).card +
      ((blueNeighborFinset C v).filter P).card :=
  filter_univ_card_eq_filter_red_add_filter_blue_of_not C v P hvP

example {V : Type} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V)
    (hnoRed : ¬ HasRedClique C 3)
    {y : V} (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
        y ∈ redNeighborFinset C x) =
      (redNeighborFinset C y).erase v :=
  red_cross_neighbors_filter_eq_erase_of_no_red_triangle
    C v hnoRed hyv

example {V : Type} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V)
    (hnoRed : ¬ HasRedClique C 3)
    {y : V} (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
        y ∈ redNeighborFinset C x).card =
      (redNeighborFinset C y).card - 1 :=
  red_cross_neighbors_card_eq_redNeighborFinset_card_sub_one_of_no_red_triangle
    C v hnoRed hyv

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card) ≤ 20 :=
  sum_red_cross_neighbors_le_twenty_fin_eighteen_of_redNeighborFinset_card_five
    C v hcard hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {y : Fin 18} (hyv : y ∈ redNeighborFinset C v) :
    3 ≤ ((blueNeighborFinset C v).filter fun x =>
        y ∈ redNeighborFinset C x).card :=
  three_le_red_cross_neighbors_from_red_neighbor_fin_eighteen
    C v hnoRed hnoBlue hyv

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    15 ≤ ∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card :=
  fifteen_le_sum_red_cross_neighbors_fin_eighteen_of_redNeighborFinset_card_five
    C v hcard hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card) =
      (redNeighborFinset C v).card * 3 +
        ((redNeighborFinset C v).filter fun y =>
          (redNeighborFinset C y).card = 5).card :=
  sum_red_cross_neighbors_eq_three_mul_redNeighbor_card_add_degree_five_count_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hcard : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card) =
      12 + ((redNeighborFinset C v).filter fun y =>
        (redNeighborFinset C y).card = 5).card :=
  sum_red_cross_neighbors_eq_twelve_add_degree_five_count_fin_eighteen
    C v hcard hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hcard : (redNeighborFinset C v).card = 5)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card) =
      15 + ((redNeighborFinset C v).filter fun y =>
        (redNeighborFinset C y).card = 5).card :=
  sum_red_cross_neighbors_eq_fifteen_add_degree_five_count_fin_eighteen
    C v hcard hnoRed hnoBlue

example (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ v : Fin 18, (colorGraph C TwoColor.red).degree v) =
      90 - ((Finset.univ.filter fun v : Fin 18 =>
        (redNeighborFinset C v).card = 4).card) :=
  sum_red_degrees_eq_ninety_sub_degree_four_count_fin_eighteen
    C hnoRed hnoBlue

example (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    2 * (colorGraph C TwoColor.red).edgeFinset.card =
      90 - ((Finset.univ.filter fun v : Fin 18 =>
        (redNeighborFinset C v).card = 4).card) :=
  twice_red_edgeFinset_card_eq_ninety_sub_degree_four_count_fin_eighteen
    C hnoRed hnoBlue

example (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    Even ((Finset.univ.filter fun v : Fin 18 =>
      (redNeighborFinset C v).card = 4).card) :=
  degree_four_count_even_fin_eighteen_of_no_red_triangle_no_blue_six
    C hnoRed hnoBlue

example (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((Finset.univ.filter fun v : Fin 18 =>
      (redNeighborFinset C v).card = 4).card) +
    ((Finset.univ.filter fun v : Fin 18 =>
      (redNeighborFinset C v).card = 5).card) = 18 :=
  degree_four_count_add_degree_five_count_eq_eighteen_fin_eighteen
    C hnoRed hnoBlue

example (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    Even ((Finset.univ.filter fun v : Fin 18 =>
      (redNeighborFinset C v).card = 5).card) :=
  degree_five_count_even_fin_eighteen_of_no_red_triangle_no_blue_six
    C hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 4 :=
  redNeighborFinset_inter_blueNeighborFinset_card_eq_four_of_redNeighborFinset_card_four
    C v x hred4 hnoRed hnoBlue hxBlue

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ redNeighborFinset C v).card =
      (if (redNeighborFinset C x).card = 5 then 1 else 0 : Nat) :=
  red_cross_neighbors_card_eq_if_degree_five_of_blueNeighbor_of_redNeighborFinset_card_four
    C v x hred4 hnoRed hnoBlue hxBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card) =
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x).card = 5).card :=
  sum_red_cross_neighbors_eq_blueNeighbor_degree_five_count_of_redNeighborFinset_card_four
    C v hred4 hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x).card = 5).card =
      12 + ((redNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x).card = 5).card :=
  blueNeighbor_degree_five_count_eq_twelve_add_redNeighbor_degree_five_count_of_redNeighborFinset_card_four
    C v hred4 hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    12 ≤ ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x).card = 5).card :=
  twelve_le_blueNeighbor_degree_five_count_of_redNeighborFinset_card_four
    C v hred4 hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x).card = 5).card ≤ 1 :=
  redNeighbor_degree_five_count_le_one_of_redNeighborFinset_card_four
    C v hred4 hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((Finset.univ.filter fun x : Fin 18 =>
      (redNeighborFinset C x).card = 5).card) =
      12 + 2 * ((redNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x).card = 5).card :=
  degree_five_count_eq_twelve_add_two_mul_redNeighbor_degree_five_count_of_redNeighborFinset_card_four
    C v hred4 hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((Finset.univ.filter fun x : Fin 18 =>
      (redNeighborFinset C x).card = 5).card) = 12 ∨
      ((Finset.univ.filter fun x : Fin 18 =>
        (redNeighborFinset C x).card = 5).card) = 14 :=
  degree_five_count_eq_twelve_or_fourteen_of_redNeighborFinset_card_four
    C v hred4 hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((Finset.univ.filter fun x : Fin 18 =>
      (redNeighborFinset C x).card = 4).card) = 4 ∨
      ((Finset.univ.filter fun x : Fin 18 =>
        (redNeighborFinset C x).card = 4).card) = 6 :=
  degree_four_count_eq_four_or_six_of_redNeighborFinset_card_four
    C v hred4 hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (s : Finset (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((s.filter fun v : Fin 18 => (redNeighborFinset C v).card = 4).card) +
      ((s.filter fun v : Fin 18 => (redNeighborFinset C v).card = 5).card) =
        s.card :=
  filter_red_degree_four_add_filter_red_degree_five_card_eq_fin_eighteen
    C s hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    3 ≤ ((redNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x).card = 4).card :=
  three_le_redNeighbor_degree_four_count_of_redNeighborFinset_card_four
    C v hred4 hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x).card = 4).card ≤ 1 :=
  blueNeighbor_degree_four_count_le_one_of_redNeighborFinset_card_four
    C v hred4 hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v u : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (huRed : u ∈ redNeighborFinset C v) :
    ((redNeighborFinset C u).filter fun x =>
      (redNeighborFinset C x).card = 4).card ≤ 2 :=
  redNeighbor_degree_four_count_le_two_of_mem_redNeighborFinset_card_four
    C v u hred4 hnoRed hnoBlue huRed

example (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ¬ ∃ v : Fin 18, (redNeighborFinset C v).card = 4 :=
  not_exists_redNeighborFinset_card_four_fin_eighteen
    C hnoRed hnoBlue

example (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (v : Fin 18) :
    (redNeighborFinset C v).card = 5 :=
  redNeighborFinset_card_eq_five_of_no_red_triangle_no_blue_six
    C hnoRed hnoBlue v

example (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (v : Fin 18) :
    (blueNeighborFinset C v).card = 12 :=
  blueNeighborFinset_card_eq_twelve_of_no_red_triangle_no_blue_six
    C hnoRed hnoBlue v

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (blueNeighborFinset C v).erase x =
      (redNeighborFinset C x ∩ blueNeighborFinset C v) ∪
        (blueNeighborFinset C x ∩ blueNeighborFinset C v) :=
  blueNeighborFinset_erase_eq_red_internal_union_blue_internal
    C v x hxBlue

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (blueNeighborFinset C x ∩ blueNeighborFinset C v).card +
      (redNeighborFinset C x ∩ blueNeighborFinset C v).card =
        (blueNeighborFinset C v).card - 1 :=
  common_blueNeighborFinset_card_add_internal_red_card_eq_blueNeighbor_card_sub_one
    C v x hxBlue

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hInternal : (redNeighborFinset C x ∩ blueNeighborFinset C v).card ≤ 2) :
    HasBlueClique C 6 :=
  hasBlueClique_six_of_blueNeighbor_internal_red_card_le_two_fin_eighteen
    C v x hnoRed hnoBlue hxBlue hInternal

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    3 ≤ (redNeighborFinset C x ∩ blueNeighborFinset C v).card :=
  three_le_redNeighborFinset_inter_blueNeighborFinset_card_of_blueNeighbor_fin_eighteen
    C v x hnoRed hnoBlue hxBlue

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ redNeighborFinset C v).card ≤ 2 :=
  redNeighborFinset_inter_redNeighborFinset_card_le_two_of_blueNeighbor_fin_eighteen
    C v x hnoRed hnoBlue hxBlue

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∨
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 :=
  redNeighborFinset_inter_redNeighborFinset_card_eq_one_or_two_of_blueNeighbor_fin_eighteen
    C v x hnoRed hnoBlue hxBlue

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card =
      5 - (redNeighborFinset C x ∩ redNeighborFinset C v).card :=
  blueNeighbor_internal_red_card_eq_five_sub_cross_card_fin_eighteen
    C v x hnoRed hnoBlue hxBlue

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hcross : (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 4 :=
  blueNeighbor_internal_red_card_eq_four_of_cross_one_fin_eighteen
    C v x hnoRed hnoBlue hxBlue hcross

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hcross : (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 3 :=
  blueNeighbor_internal_red_card_eq_three_of_cross_two_fin_eighteen
    C v x hnoRed hnoBlue hxBlue hcross

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 4 ↔
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 :=
  blueNeighbor_internal_red_card_eq_four_iff_cross_one_fin_eighteen
    C v x hnoRed hnoBlue hxBlue

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 3 ↔
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 :=
  blueNeighbor_internal_red_card_eq_three_iff_cross_two_fin_eighteen
    C v x hnoRed hnoBlue hxBlue

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 3 ∨
      (redNeighborFinset C x ∩ blueNeighborFinset C v).card = 4 :=
  blueNeighbor_internal_red_card_eq_three_or_four_fin_eighteen
    C v x hnoRed hnoBlue hxBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ redNeighborFinset C v).card) = 20 :=
  sum_red_cross_neighbors_eq_twenty_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ x ∈ blueNeighborFinset C v,
        (redNeighborFinset C x ∩ blueNeighborFinset C v).card) = 40 :=
  sum_blueNeighbor_internal_red_neighbors_eq_forty_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1).card = 4 :=
  blueNeighbor_cross_one_count_eq_four_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2).card = 8 :=
  blueNeighbor_cross_two_count_eq_eight_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v x z y : Fin 18)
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
    HasBlueClique C 6 :=
  hasBlueClique_six_of_cross_one_blueNeighbors_share_redNeighbor_fin_eighteen
    C v x z y hnoRed hnoBlue hxBlue hzBlue hxCross hzCross hyv hyx hyz hxz

example (C : TwoColoring (Fin 18)) (v x z s y w : Fin 18)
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
    HasBlueClique C 6 :=
  hasBlueClique_six_of_cross_two_blueNeighbors_share_pair_and_cross_one_endpoint_fin_eighteen
    C v x z s y w hnoRed hnoBlue hxBlue hzBlue hsBlue hyw hxz
    hyv hwv hxPair hzPair hsSingleton

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
        y ∈ redNeighborFinset C x).card ≤ 1 :=
  blueNeighbor_cross_one_count_at_redNeighbor_le_one_fin_eighteen
    C v y hnoRed hnoBlue hyv

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hyv : y ∈ redNeighborFinset C v)
    (hcount :
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x).card = 1) :
    ∃ s ∈ blueNeighborFinset C v,
      redNeighborFinset C s ∩ redNeighborFinset C v = {y} :=
  exists_blueNeighbor_singleton_redNeighbor_inter_of_cross_one_label_count_eq_one_fin_eighteen
    C v y hyv hcount

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ y ∈ redNeighborFinset C v,
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x).card) = 4 :=
  sum_cross_one_redNeighbor_label_counts_eq_four_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      y ∈ redNeighborFinset C x).card = 4 :=
  redNeighbor_label_count_eq_four_fin_eighteen
    C v y hnoRed hnoBlue hyv

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
        y ∈ redNeighborFinset C x).card +
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card = 4 :=
  blueNeighbor_cross_one_count_add_cross_two_count_at_redNeighbor_eq_four_fin_eighteen
    C v y hnoRed hnoBlue hyv

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    3 ≤ ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
        y ∈ redNeighborFinset C x).card :=
  three_le_blueNeighbor_cross_two_count_at_redNeighbor_fin_eighteen
    C v y hnoRed hnoBlue hyv

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
        y ∈ redNeighborFinset C x).card = 3 ∨
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card = 4 :=
  blueNeighbor_cross_two_count_at_redNeighbor_eq_three_or_four_fin_eighteen
    C v y hnoRed hnoBlue hyv

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (∑ y ∈ redNeighborFinset C v,
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card) = 16 :=
  sum_cross_two_redNeighbor_label_counts_eq_sixteen_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun y =>
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card = 4).card = 1 :=
  redNeighbor_cross_two_count_four_count_eq_one_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun y =>
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x).card = 1).card = 4 :=
  redNeighbor_cross_one_count_one_count_eq_four_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun y =>
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x).card = 0).card = 1 :=
  redNeighbor_cross_one_count_zero_count_eq_one_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v x z y w : Fin 18)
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
    HasBlueClique C 6 :=
  hasBlueClique_six_of_cross_two_blueNeighbors_share_pair_fin_eighteen
    C v x z y w hnoRed hnoBlue hxBlue hzBlue hyw hxz
    hyv hwv hxPair hzPair

example (C : TwoColoring (Fin 18)) (v y w : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyw : y ≠ w)
    (hyv : y ∈ redNeighborFinset C v)
    (hwv : w ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      redNeighborFinset C x ∩ redNeighborFinset C v = {y, w}).card ≤ 1 :=
  blueNeighbor_cross_two_pair_label_count_at_most_one_fin_eighteen
    C v y w hnoRed hnoBlue hyw hyv hwv

example (C : TwoColoring (Fin 18)) (v x y w : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hyw : y ≠ w)
    (hyv : y ∈ redNeighborFinset C v)
    (hwv : w ∈ redNeighborFinset C v)
    (hxPair :
      redNeighborFinset C x ∩ redNeighborFinset C v = {y, w}) :
    ((blueNeighborFinset C v).filter fun z =>
      redNeighborFinset C z ∩ redNeighborFinset C v = {y, w}).card = 1 :=
  blueNeighbor_cross_two_pair_label_count_eq_one_of_blueNeighbor_pair_fin_eighteen
    C v x y w hnoRed hnoBlue hxBlue hyw hyv hwv hxPair

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hxCross :
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2) :
    ∃ y w,
      y ≠ w ∧
      y ∈ redNeighborFinset C v ∧
      w ∈ redNeighborFinset C v ∧
      redNeighborFinset C x ∩ redNeighborFinset C v = {y, w} :=
  exists_redNeighbor_pair_of_cross_two_blueNeighbor_fin_eighteen
    C v x hxCross

example (C : TwoColoring (Fin 18)) (v x z : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hzBlue : z ∈ blueNeighborFinset C v)
    (hxCross :
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2)
    (hsame :
      redNeighborFinset C x ∩ redNeighborFinset C v =
        redNeighborFinset C z ∩ redNeighborFinset C v) :
    x = z :=
  blueNeighbor_cross_two_redNeighbor_pair_injective_fin_eighteen
    C v x z hnoRed hnoBlue hxBlue hzBlue hxCross hsame

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2).image
        fun x => redNeighborFinset C x ∩ redNeighborFinset C v).card = 8 :=
  blueNeighbor_cross_two_pair_label_image_card_eq_eight_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (crossTwoPairLabelFinset C v).card = 8 :=
  crossTwoPairLabelFinset_card_eq_eight_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    {p : Finset (Fin 18)}
    (hp : p ∈ crossTwoPairLabelFinset C v) :
    p.card = 2 :=
  mem_crossTwoPairLabelFinset_card_eq_two_fin_eighteen
    C v hp

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    {p : Finset (Fin 18)}
    (hp : p ∈ crossTwoPairLabelFinset C v) :
    p ⊆ redNeighborFinset C v :=
  mem_crossTwoPairLabelFinset_subset_redNeighbor_fin_eighteen
    C v hp

example (C : TwoColoring (Fin 18)) (v x : Fin 18)
    (hxBlue : x ∈ blueNeighborFinset C v)
    (hxCross :
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2) :
    redNeighborFinset C x ∩ redNeighborFinset C v ∈
      crossTwoPairLabelFinset C v :=
  redNeighbor_inter_mem_crossTwoPairLabelFinset_of_blueNeighbor_cross_two_fin_eighteen
    C v x hxBlue hxCross

example (C : TwoColoring (Fin 18)) (v : Fin 18) :
    crossTwoPairLabelFinset C v ⊆ redNeighborPairLabelFinset C v :=
  crossTwoPairLabelFinset_subset_redNeighborPairLabelFinset_fin_eighteen
    C v

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (redNeighborPairLabelFinset C v).card = 10 :=
  redNeighborPairLabelFinset_card_eq_ten_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (missingCrossTwoPairLabelFinset C v).card = 2 :=
  missingCrossTwoPairLabelFinset_card_eq_two_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    {p : Finset (Fin 18)} :
    p ∈ missingCrossTwoPairLabelFinset C v ↔
      p ⊆ redNeighborFinset C v ∧ p.card = 2 ∧
        p ∉ crossTwoPairLabelFinset C v :=
  mem_missingCrossTwoPairLabelFinset_iff_fin_eighteen
    C v

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((redNeighborPairLabelFinset C v).filter fun p => y ∈ p).card = 4 :=
  redNeighborPairLabelFinset_degree_eq_four_fin_eighteen
    C v y hnoRed hnoBlue hyv

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v)
    (hdegree :
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4)
    {p : Finset (Fin 18)}
    (hp : p ∈ missingCrossTwoPairLabelFinset C v) :
    y ∉ p :=
  missingCrossTwoPairLabelFinset_not_mem_of_crossTwoPairLabel_degree_four_fin_eighteen
    C v y hnoRed hnoBlue hyv hdegree hp

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v)
    (hdegree :
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4) :
    ((missingCrossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 0 :=
  missingCrossTwoPairLabelFinset_degree_eq_zero_of_crossTwoPairLabel_degree_four_fin_eighteen
    C v y hnoRed hnoBlue hyv hdegree

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v)
    (hdegree :
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3) :
    ((missingCrossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 1 :=
  missingCrossTwoPairLabelFinset_degree_eq_one_of_crossTwoPairLabel_degree_three_fin_eighteen
    C v y hnoRed hnoBlue hyv hdegree

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card =
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card :=
  crossTwoPairLabelFinset_degree_eq_blueNeighbor_cross_two_count_at_redNeighbor_fin_eighteen
    C v y hnoRed hnoBlue hyv

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3 ∨
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4 :=
  crossTwoPairLabelFinset_degree_eq_three_or_four_fin_eighteen
    C v y hnoRed hnoBlue hyv

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {p : Finset (Fin 18)}
    (hp : p ∈ missingCrossTwoPairLabelFinset C v)
    {y : Fin 18}
    (hy : y ∈ p) :
    ((crossTwoPairLabelFinset C v).filter fun q => y ∈ q).card = 3 :=
  mem_missingCrossTwoPairLabelFinset_crossTwoPairLabel_degree_eq_three_fin_eighteen
    C v hnoRed hnoBlue hp hy

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {p : Finset (Fin 18)}
    (hp : p ∈ missingCrossTwoPairLabelFinset C v) :
    p ⊆ (redNeighborFinset C v).filter fun y =>
      ((crossTwoPairLabelFinset C v).filter fun q => y ∈ q).card = 3 :=
  mem_missingCrossTwoPairLabelFinset_subset_crossTwoPairLabel_degree_three_filter_fin_eighteen
    C v hnoRed hnoBlue hp

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun y =>
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4).card = 1 :=
  redNeighbor_crossTwoPairLabelFinset_degree_four_count_eq_one_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
        y ∈ redNeighborFinset C x).card = 4 ↔
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x).card = 0 :=
  blueNeighbor_cross_two_count_four_iff_cross_one_count_zero_at_redNeighbor_fin_eighteen
    C v y hnoRed hnoBlue hyv

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((blueNeighborFinset C v).filter fun x =>
      (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
        y ∈ redNeighborFinset C x).card = 3 ↔
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
          y ∈ redNeighborFinset C x).card = 1 :=
  blueNeighbor_cross_two_count_three_iff_cross_one_count_one_at_redNeighbor_fin_eighteen
    C v y hnoRed hnoBlue hyv

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (redNeighborFinset C v).filter (fun y =>
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card = 4) =
      (redNeighborFinset C v).filter (fun y =>
        ((blueNeighborFinset C v).filter fun x =>
          (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
            y ∈ redNeighborFinset C x).card = 0) :=
  redNeighbor_cross_two_count_four_filter_eq_cross_one_count_zero_filter_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (redNeighborFinset C v).filter (fun y =>
      ((blueNeighborFinset C v).filter fun x =>
        (redNeighborFinset C x ∩ redNeighborFinset C v).card = 2 ∧
          y ∈ redNeighborFinset C x).card = 3) =
      (redNeighborFinset C v).filter (fun y =>
        ((blueNeighborFinset C v).filter fun x =>
          (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
            y ∈ redNeighborFinset C x).card = 1) :=
  redNeighbor_cross_two_count_three_filter_eq_cross_one_count_one_filter_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (redNeighborFinset C v).filter (fun y =>
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4) =
      (redNeighborFinset C v).filter (fun y =>
        ((blueNeighborFinset C v).filter fun x =>
          (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
            y ∈ redNeighborFinset C x).card = 0) :=
  redNeighbor_crossTwoPairLabelFinset_degree_four_filter_eq_cross_one_count_zero_filter_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (redNeighborFinset C v).filter (fun y =>
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3) =
      (redNeighborFinset C v).filter (fun y =>
        ((blueNeighborFinset C v).filter fun x =>
          (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
            y ∈ redNeighborFinset C x).card = 1) :=
  redNeighbor_crossTwoPairLabelFinset_degree_three_filter_eq_cross_one_count_one_filter_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun y =>
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3).card = 4 :=
  redNeighbor_crossTwoPairLabelFinset_degree_three_count_eq_four_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (redNeighborFinset C v).filter (fun y =>
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3) =
      (redNeighborFinset C v).filter (fun y =>
        ((missingCrossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 1) :=
  redNeighbor_crossTwoPairLabelFinset_degree_three_filter_eq_missingCrossTwoPairLabel_degree_one_filter_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((redNeighborFinset C v).filter fun y =>
      ((missingCrossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 1).card = 4 :=
  redNeighbor_missingCrossTwoPairLabelFinset_degree_one_count_eq_four_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v)
    (hdegree :
      ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3) :
    ∃ p ∈ missingCrossTwoPairLabelFinset C v, y ∈ p :=
  exists_missingCrossTwoPairLabelFinset_mem_of_crossTwoPairLabel_degree_three_fin_eighteen
    C v y hnoRed hnoBlue hyv hdegree

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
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
    p = q :=
  missingCrossTwoPairLabelFinset_unique_at_crossTwoPairLabel_degree_three_fin_eighteen
    C v y hnoRed hnoBlue hyv hdegree hp hq hyp hyq

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {p q : Finset (Fin 18)}
    (hp : p ∈ missingCrossTwoPairLabelFinset C v)
    (hq : q ∈ missingCrossTwoPairLabelFinset C v)
    (hpq : p ≠ q) :
    Disjoint p q :=
  missingCrossTwoPairLabelFinset_pairwise_disjoint_fin_eighteen
    C v hnoRed hnoBlue hp hq hpq

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ p q : Finset (Fin 18),
      p ∈ missingCrossTwoPairLabelFinset C v ∧
        q ∈ missingCrossTwoPairLabelFinset C v ∧
          p ≠ q ∧
            Disjoint p q ∧
              missingCrossTwoPairLabelFinset C v = {p, q} :=
  exists_missingCrossTwoPairLabelFinset_pair_eq_pairwise_disjoint_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ p q : Finset (Fin 18),
      p ∈ missingCrossTwoPairLabelFinset C v ∧
        q ∈ missingCrossTwoPairLabelFinset C v ∧
          p ≠ q ∧
            Disjoint p q ∧
              missingCrossTwoPairLabelFinset C v = {p, q} ∧
                (p ∪ q).card = 4 :=
  exists_missingCrossTwoPairLabelFinset_pair_union_card_eq_four_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ((missingCrossTwoPairLabelFinset C v).biUnion id).card = 4 :=
  missingCrossTwoPairLabelFinset_biUnion_card_eq_four_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (missingCrossTwoPairLabelFinset C v).biUnion id =
      (redNeighborFinset C v).filter fun y =>
        ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3 :=
  missingCrossTwoPairLabelFinset_biUnion_eq_crossTwoPairLabel_degree_three_filter_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    y ∈ (missingCrossTwoPairLabelFinset C v).biUnion id ↔
      y ∈ redNeighborFinset C v ∧
        ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 3 :=
  mem_missingCrossTwoPairLabelFinset_biUnion_iff_crossTwoPairLabel_degree_three_fin_eighteen
    C v y hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyv : y ∈ redNeighborFinset C v) :
    ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4 ↔
      y ∉ (missingCrossTwoPairLabelFinset C v).biUnion id :=
  redNeighbor_crossTwoPairLabel_degree_four_iff_not_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
    C v y hnoRed hnoBlue hyv

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃! y : Fin 18,
      y ∈ redNeighborFinset C v ∧
        ((crossTwoPairLabelFinset C v).filter fun p => y ∈ p).card = 4 :=
  exists_unique_redNeighbor_crossTwoPairLabel_degree_four_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃! y : Fin 18,
      y ∈ redNeighborFinset C v ∧
        y ∉ (missingCrossTwoPairLabelFinset C v).biUnion id :=
  exists_unique_redNeighbor_not_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ y : Fin 18,
      y ∈ redNeighborFinset C v ∧
        y ∉ (missingCrossTwoPairLabelFinset C v).biUnion id :=
  exists_redNeighbor_not_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ y0 y1 y2 y3 y4 : Fin 18,
      y0 ≠ y1 ∧
        y2 ≠ y3 ∧
          ({y0, y1} : Finset (Fin 18)) ∈ missingCrossTwoPairLabelFinset C v ∧
            ({y2, y3} : Finset (Fin 18)) ∈ missingCrossTwoPairLabelFinset C v ∧
              ({y0, y1} : Finset (Fin 18)) ≠ ({y2, y3} : Finset (Fin 18)) ∧
                Disjoint ({y0, y1} : Finset (Fin 18)) ({y2, y3} : Finset (Fin 18)) ∧
                  missingCrossTwoPairLabelFinset C v =
                    {{y0, y1}, {y2, y3}} ∧
                    y4 ∈ redNeighborFinset C v ∧
                      y4 ∉ ({y0, y1} : Finset (Fin 18)) ∪ {y2, y3} :=
  exists_missingCrossTwoPairLabelFinset_normalizationFrame_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ redMap : Fin 5 ↪ Fin 18,
      (∀ a : Fin 5, redMap a ∈ redNeighborFinset C v) ∧
        ({redMap 0, redMap 1} : Finset (Fin 18)) ∈
          missingCrossTwoPairLabelFinset C v ∧
          ({redMap 2, redMap 3} : Finset (Fin 18)) ∈
            missingCrossTwoPairLabelFinset C v ∧
            missingCrossTwoPairLabelFinset C v =
              {{redMap 0, redMap 1}, {redMap 2, redMap 3}} ∧
              redMap 4 ∉
                ({redMap 0, redMap 1} : Finset (Fin 18)) ∪
                  {redMap 2, redMap 3} :=
  exists_redMap_normalizing_missingCrossTwoPairLabelFinset_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (i : Fin 12) :
    (ramseyThreeSixLocalLabel i).map redMap ⊆ redNeighborFinset C v :=
  ramseyThreeSixLocalLabel_map_subset_redNeighbor_of_redMap
    C v redMap hRedRange i

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hmissing :
      missingCrossTwoPairLabelFinset C v =
        {{redMap 0, redMap 1}, {redMap 2, redMap 3}})
    (i : Fin 12)
    (hone : (ramseyThreeSixLocalLabel i).card = 1) :
    (ramseyThreeSixLocalLabel i).map redMap ⊆
      (missingCrossTwoPairLabelFinset C v).biUnion id :=
  ramseyThreeSixLocalLabel_singleton_map_subset_missingBiUnion_of_redMap_normalizes
    C v redMap hmissing i hone

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hmissing :
      missingCrossTwoPairLabelFinset C v =
        {{redMap 0, redMap 1}, {redMap 2, redMap 3}})
    (i : Fin 12)
    (hpair : (ramseyThreeSixLocalLabel i).card = 2) :
    (ramseyThreeSixLocalLabel i).map redMap ∉
      missingCrossTwoPairLabelFinset C v :=
  ramseyThreeSixLocalLabel_pair_map_not_mem_missing_of_redMap_normalizes
    C v redMap hmissing i hpair

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hmissing :
      missingCrossTwoPairLabelFinset C v =
        {{redMap 0, redMap 1}, {redMap 2, redMap 3}})
    (i : Fin 12)
    (hpair : (ramseyThreeSixLocalLabel i).card = 2) :
    ∃! x : Fin 18,
      x ∈ blueNeighborFinset C v ∧
        redNeighborFinset C x ∩ redNeighborFinset C v =
          (ramseyThreeSixLocalLabel i).map redMap :=
  exists_unique_blueNeighbor_for_pair_localLabel_of_redMap_normalizes
    C v redMap hnoRed hnoBlue hRedRange hmissing i hpair

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hmissing :
      missingCrossTwoPairLabelFinset C v =
        {{redMap 0, redMap 1}, {redMap 2, redMap 3}})
    (i : Fin 12)
    (hone : (ramseyThreeSixLocalLabel i).card = 1) :
    ∃! x : Fin 18,
      x ∈ blueNeighborFinset C v ∧
        redNeighborFinset C x ∩ redNeighborFinset C v =
          (ramseyThreeSixLocalLabel i).map redMap :=
  exists_unique_blueNeighbor_for_singleton_localLabel_of_redMap_normalizes
    C v redMap hnoRed hnoBlue hmissing i hone

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hmissing :
      missingCrossTwoPairLabelFinset C v =
        {{redMap 0, redMap 1}, {redMap 2, redMap 3}})
    (i : Fin 12) :
    ∃! x : Fin 18,
      x ∈ blueNeighborFinset C v ∧
        redNeighborFinset C x ∩ redNeighborFinset C v =
          (ramseyThreeSixLocalLabel i).map redMap :=
  exists_unique_blueNeighbor_for_localLabel_of_redMap_normalizes
    C v redMap hnoRed hnoBlue hRedRange hmissing i

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hmissing :
      missingCrossTwoPairLabelFinset C v =
        {{redMap 0, redMap 1}, {redMap 2, redMap 3}}) :
    ∃ blueMap : Fin 12 ↪ Fin 18,
      (∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v) ∧
        ∀ i : Fin 12, ∀ a : Fin 5,
          redMap a ∈ redNeighborFinset C (blueMap i) ↔
            a ∈ ramseyThreeSixLocalLabel i :=
  exists_blueMap_labels_of_redMap_normalizes_fin_eighteen
    C v redMap hnoRed hnoBlue hRedRange hmissing

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (missingCrossTwoPairLabelFinset C v).biUnion id =
      (redNeighborFinset C v).filter fun y =>
        ((blueNeighborFinset C v).filter fun x =>
          (redNeighborFinset C x ∩ redNeighborFinset C v).card = 1 ∧
            y ∈ redNeighborFinset C x).card = 1 :=
  missingCrossTwoPairLabelFinset_biUnion_eq_cross_one_count_one_filter_fin_eighteen
    C v hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v y : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hyMissing : y ∈ (missingCrossTwoPairLabelFinset C v).biUnion id) :
    ∃! s : Fin 18,
      s ∈ blueNeighborFinset C v ∧
        redNeighborFinset C s ∩ redNeighborFinset C v = {y} :=
  exists_unique_blueNeighbor_singleton_redNeighbor_inter_of_mem_missingCrossTwoPairLabelFinset_biUnion_fin_eighteen
    C v y hnoRed hnoBlue hyMissing

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {p : Finset (Fin 18)}
    (hp : p ∈ crossTwoPairLabelFinset C v) :
    ∃! x : Fin 18,
      x ∈ blueNeighborFinset C v ∧
        redNeighborFinset C x ∩ redNeighborFinset C v = p :=
  exists_unique_blueNeighbor_pair_redNeighbor_inter_of_mem_crossTwoPairLabelFinset_fin_eighteen
    C v hnoRed hnoBlue hp

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    {p : Finset (Fin 18)}
    (hpSubset : p ⊆ redNeighborFinset C v)
    (hpCard : p.card = 2)
    (hpNotMissing : p ∉ missingCrossTwoPairLabelFinset C v) :
    p ∈ crossTwoPairLabelFinset C v :=
  mem_crossTwoPairLabelFinset_of_pair_not_missing_fin_eighteen
    C v hpSubset hpCard hpNotMissing

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {p : Finset (Fin 18)}
    (hpSubset : p ⊆ redNeighborFinset C v)
    (hpCard : p.card = 2)
    (hpNotMissing : p ∉ missingCrossTwoPairLabelFinset C v) :
    ∃! x : Fin 18,
      x ∈ blueNeighborFinset C v ∧
        redNeighborFinset C x ∩ redNeighborFinset C v = p :=
  exists_unique_blueNeighbor_pair_redNeighbor_inter_of_pair_not_missing_fin_eighteen
    C v hnoRed hnoBlue hpSubset hpCard hpNotMissing

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    {p : Finset (Fin 18)} {y : Fin 18}
    (hp : p ∈ missingCrossTwoPairLabelFinset C v)
    (hy : y ∈ p) :
    ∃! s : Fin 18,
      s ∈ blueNeighborFinset C v ∧
        redNeighborFinset C s ∩ redNeighborFinset C v = {y} :=
  exists_unique_blueNeighbor_singleton_redNeighbor_inter_of_mem_missingCrossTwoPairLabelFinset_fin_eighteen
    C v hnoRed hnoBlue hp hy

example : ramseyThreeSixLocalLabel (0 : Fin 12) = ({(0 : Fin 5)} : Finset (Fin 5)) :=
  rfl

example : ramseyThreeSixLocalLabel (4 : Fin 12) =
    ({(0 : Fin 5), (2 : Fin 5)} : Finset (Fin 5)) :=
  rfl

example : ramseyThreeSixLocalTargetDegree (0 : Fin 12) = 4 :=
  rfl

example : ramseyThreeSixLocalTargetDegree (4 : Fin 12) = 3 :=
  rfl

example : ramseyThreeSixLocalAllowedEdgeList.length = 36 :=
  ramseyThreeSixLocalAllowedEdgeList_length

example : ramseyThreeSixLocalCanonicalEdges.length = 20 :=
  ramseyThreeSixLocalCanonicalEdges_length

example :
    ramseyThreeSixLocalSearchBranchImpossibleFromEdgeList
      ramseyThreeSixLocalCanonicalEdges [] = false :=
  ramseyThreeSixLocalCanonicalBranchPossible

example :
    ramseyThreeSixLocalMixedBlueWitnessFromEdgeListBool
      ramseyThreeSixLocalCanonicalEdges
      ({(1 : Fin 5), (3 : Fin 5)} : Finset (Fin 5))
      ({(0 : Fin 12), (4 : Fin 12), (6 : Fin 12), (10 : Fin 12)} :
        Finset (Fin 12)) = true :=
  ramseyThreeSixLocalCanonicalMixedBlueWitness

example :
    ramseyThreeSixLocalMixedBlueObstructionFromEdgeListBool
      ramseyThreeSixLocalCanonicalEdges = true :=
  ramseyThreeSixLocalCanonicalMixedBlueObstruction

example :
    ramseyThreeSixLocalMixedBlueWitnessFromEdgeList
      ramseyThreeSixLocalCanonicalEdges
      ({(1 : Fin 5), (3 : Fin 5)} : Finset (Fin 5))
      ({(0 : Fin 12), (4 : Fin 12), (6 : Fin 12), (10 : Fin 12)} :
        Finset (Fin 12)) :=
  ramseyThreeSixLocalMixedBlueWitnessFromEdgeList_of_bool
    ramseyThreeSixLocalCanonicalMixedBlueWitness

example :
    ramseyThreeSixLocalMixedBlueObstructionFromEdgeList
      ramseyThreeSixLocalCanonicalEdges :=
  ramseyThreeSixLocalMixedBlueObstructionFromEdgeList_of_bool
    ramseyThreeSixLocalCanonicalMixedBlueObstruction

example (E : List RamseyThreeSixLocalEdge) (i j : Fin 12) :
    ramseyThreeSixLocalAdjFromEdgeList E i j =
      ramseyThreeSixLocalAdjFromEdgeList E j i :=
  ramseyThreeSixLocalAdjFromEdgeList_comm E i j

example (E : List RamseyThreeSixLocalEdge) (i j : Fin 12) :
    (ramseyThreeSixLocalGraphFromEdgeList E).Adj i j ↔
      ramseyThreeSixLocalAdjFromEdgeList E i j = true :=
  ramseyThreeSixLocalGraphFromEdgeList_adj_iff

example :
    ramseyThreeSixLocalMixedBlueObstruction
      (ramseyThreeSixLocalGraphFromEdgeList
        ramseyThreeSixLocalCanonicalEdges) :=
  ramseyThreeSixLocalMixedBlueObstruction_graph_of_edgeList
    (ramseyThreeSixLocalMixedBlueObstructionFromEdgeList_of_bool
      ramseyThreeSixLocalCanonicalMixedBlueObstruction)

example (E : List RamseyThreeSixLocalEdge)
    (hfree : (ramseyThreeSixLocalGraphFromEdgeList E).CliqueFree 3) :
    ramseyThreeSixLocalHasTriangleFromEdgeList E = false :=
  ramseyThreeSixLocalHasTriangleFromEdgeList_false_of_graphCliqueFree E hfree

example (E : List RamseyThreeSixLocalEdge)
    (hfree : (ramseyThreeSixLocalGraphFromEdgeList E)ᶜ.CliqueFree 5) :
    ramseyThreeSixLocalForcedBlueFiveFromEdgeList E [] = false :=
  ramseyThreeSixLocalForcedBlueFiveFromEdgeList_nil_false_of_graphComplCliqueFree
    E hfree

example (i j : Fin 12) :
    ramseyThreeSixLocalEdgeAllowedBool i j = true ↔
      ramseyThreeSixLocalEdgeAllowed i j :=
  ramseyThreeSixLocalEdgeAllowedBool_iff

example (i j : Fin 12) (hij : i ≠ j)
    (hallowed : ramseyThreeSixLocalEdgeAllowed i j) :
    if i.val < j.val then
      (i, j) ∈ ramseyThreeSixLocalAllowedEdgeList
    else
      (j, i) ∈ ramseyThreeSixLocalAllowedEdgeList :=
  ramseyThreeSixLocalAllowedEdgeList_complete i j hij hallowed

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12,
      G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (i j : Fin 12) :
    (ramseyThreeSixLocalGraphFromEdgeList
      (ramseyThreeSixLocalEdgeListFromGraph G)).Adj i j ↔ G.Adj i j :=
  ramseyThreeSixLocalGraphFromEdgeListFromGraph_adj_iff G hallowed i j

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12,
      G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j) :
    ramseyThreeSixLocalGraphFromEdgeList
      (ramseyThreeSixLocalEdgeListFromGraph G) = G :=
  ramseyThreeSixLocalGraphFromEdgeListFromGraph_eq G hallowed

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12,
      G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (hfree : G.CliqueFree 3) :
    ramseyThreeSixLocalHasTriangleFromEdgeList
      (ramseyThreeSixLocalEdgeListFromGraph G) = false :=
  ramseyThreeSixLocalHasTriangleFromEdgeListFromGraph_false_of_graphCliqueFree
    G hallowed hfree

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12,
      G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (hfree : Gᶜ.CliqueFree 5) :
    ramseyThreeSixLocalForcedBlueFiveFromEdgeList
      (ramseyThreeSixLocalEdgeListFromGraph G) [] = false :=
  ramseyThreeSixLocalForcedBlueFiveFromEdgeListFromGraph_nil_false_of_graphComplCliqueFree
    G hallowed hfree

example (E : List RamseyThreeSixLocalEdge) (i : Fin 12) :
    ramseyThreeSixLocalDegreeFromEdgeList E i =
      (ramseyThreeSixLocalGraphFromEdgeList E).degree i :=
  ramseyThreeSixLocalDegreeFromEdgeList_eq_graph_degree E i

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12,
      G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (i : Fin 12) :
    ramseyThreeSixLocalDegreeFromEdgeList
      (ramseyThreeSixLocalEdgeListFromGraph G) i = G.degree i :=
  ramseyThreeSixLocalDegreeFromEdgeListFromGraph_eq G hallowed i

example : ramseyThreeSixLocalAllowedEdgeList.Nodup :=
  ramseyThreeSixLocalAllowedEdgeList_nodup

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] :
    (ramseyThreeSixLocalEdgeListFromGraph G).Nodup :=
  ramseyThreeSixLocalEdgeListFromGraph_nodup G

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] :
    ∀ e ∈ ramseyThreeSixLocalEdgeListFromGraph G,
      e ∈ ramseyThreeSixLocalAllowedEdgeList :=
  ramseyThreeSixLocalEdgeListFromGraph_mem_allowed G

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12,
      G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (hdegree : ∀ i : Fin 12, G.degree i = ramseyThreeSixLocalTargetDegree i) :
    ∀ i : Fin 12,
      ramseyThreeSixLocalDegreeFromEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G) i =
          ramseyThreeSixLocalTargetDegree i :=
  ramseyThreeSixLocalEdgeListFromGraph_targetDegrees G hallowed hdegree

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12,
      G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (hdegree : ∀ i : Fin 12, G.degree i = ramseyThreeSixLocalTargetDegree i) :
    ((decide (ramseyThreeSixLocalEdgeListFromGraph G).Nodup) &&
      (decide (∀ e ∈ ramseyThreeSixLocalEdgeListFromGraph G,
        e ∈ ramseyThreeSixLocalAllowedEdgeList)) &&
      (decide (∀ i : Fin 12,
        ramseyThreeSixLocalDegreeFromEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G) i =
            ramseyThreeSixLocalTargetDegree i))) = true :=
  ramseyThreeSixLocalEdgeListFromGraph_coreAdmissibleBool G hallowed hdegree

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12,
      G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (hdegree : ∀ i : Fin 12, G.degree i = ramseyThreeSixLocalTargetDegree i)
    (htriangle :
      ramseyThreeSixLocalHasTriangleFromEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G) = false)
    (hblueFive :
      ramseyThreeSixLocalForcedBlueFiveFromEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G) [] = false) :
    ramseyThreeSixLocalAdmissibleFromEdgeListBool
      (ramseyThreeSixLocalEdgeListFromGraph G) = true :=
  ramseyThreeSixLocalEdgeListFromGraph_admissibleBool_of_checks
    G hallowed hdegree htriangle hblueFive

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed : ∀ i j : Fin 12,
      G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (hdegree : ∀ i : Fin 12, G.degree i = ramseyThreeSixLocalTargetDegree i)
    (hred : G.CliqueFree 3)
    (hblue : Gᶜ.CliqueFree 5) :
    ramseyThreeSixLocalAdmissibleFromEdgeListBool
      (ramseyThreeSixLocalEdgeListFromGraph G) = true :=
  ramseyThreeSixLocalEdgeListFromGraph_admissibleBool
    G hallowed hdegree hred hblue

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalGraphFromEdgeList
      (ramseyThreeSixLocalEdgeListFromGraph G) = G :=
  ramseyThreeSixLocalGraphFromEdgeListFromGraph_eq_of_admissible G hG

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalAdmissibleFromEdgeListBool
      (ramseyThreeSixLocalEdgeListFromGraph G) = true :=
  ramseyThreeSixLocalEdgeListFromGraph_admissibleBool_of_admissible G hG

example : ramseyThreeSixLocalCandidateEdgeLists.length = 4 :=
  ramseyThreeSixLocalCandidateEdgeLists_length

example :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists, E.length = 20 :=
  ramseyThreeSixLocalCandidateEdgeLists_all_length_twenty

example :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      ramseyThreeSixLocalAdmissibleFromEdgeListBool E = true :=
  ramseyThreeSixLocalCandidateEdgeLists_admissible

example :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      ramseyThreeSixLocalMixedBlueObstructionFromEdgeListBool E = true :=
  ramseyThreeSixLocalCandidateEdgeLists_mixedBlueObstruction

example :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      ramseyThreeSixLocalMixedBlueObstructionFromEdgeList E :=
  ramseyThreeSixLocalCandidateEdgeLists_mixedBlueObstructionProp

example :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      ramseyThreeSixLocalMixedBlueObstruction
        (ramseyThreeSixLocalGraphFromEdgeList E) :=
  ramseyThreeSixLocalCandidateEdgeLists_graphMixedBlueObstruction

example :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      (ramseyThreeSixLocalGraphFromEdgeList E).cliqueFinset 3 = ∅ :=
  ramseyThreeSixLocalCandidateEdgeLists_graphRedCliqueFinset_empty

example :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      (ramseyThreeSixLocalGraphFromEdgeList E)ᶜ.cliqueFinset 5 = ∅ :=
  ramseyThreeSixLocalCandidateEdgeLists_graphBlueCliqueFinset_empty

example :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      (ramseyThreeSixLocalGraphFromEdgeList E).CliqueFree 3 :=
  ramseyThreeSixLocalCandidateEdgeLists_graphRedCliqueFree

example :
    ∀ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      (ramseyThreeSixLocalGraphFromEdgeList E)ᶜ.CliqueFree 5 :=
  ramseyThreeSixLocalCandidateEdgeLists_graphBlueCliqueFree

example : ramseyThreeSixLocalBitEdges.length = 36 :=
  ramseyThreeSixLocalBitEdges_length

example : ramseyThreeSixLocalBitEdgeOrder.length = 36 :=
  ramseyThreeSixLocalBitEdgeOrder_length

example : ramseyThreeSixLocalBitEdgeOrder.Perm
    ramseyThreeSixLocalBitEdges :=
  ramseyThreeSixLocalBitEdgeOrder_perm_bitEdges

example :
    (ramseyThreeSixLocalBitEdgeOrder.map ramseyThreeSixLocalBitEdgeToEdge).Perm
      ramseyThreeSixLocalAllowedEdgeList :=
  ramseyThreeSixLocalBitEdgeOrder_map_perm_allowedEdgeList

example :
    ∀ e ∈ ramseyThreeSixLocalBitEdges,
      ramseyThreeSixLocalBitEdgeLeft e < 12 :=
  ramseyThreeSixLocalBitEdge_left_lt_twelve

example :
    ∀ e ∈ ramseyThreeSixLocalBitEdges,
      ramseyThreeSixLocalBitEdgeRight e < 12 :=
  ramseyThreeSixLocalBitEdge_right_lt_twelve

example :
    ∀ e ∈ ramseyThreeSixLocalBitEdges,
      ramseyThreeSixLocalBitEdgeLeft e ≠
        ramseyThreeSixLocalBitEdgeRight e :=
  ramseyThreeSixLocalBitEdge_left_ne_right

example :
    ∀ e ∈ ramseyThreeSixLocalBitEdgeOrder,
      e ∈ ramseyThreeSixLocalBitEdges :=
  ramseyThreeSixLocalBitEdgeOrder_mem_bitEdges

example (xs : List Nat) {i : Nat} (hi : i < xs.length) :
    (ramseyThreeSixLocalBitmaskIncAt xs i).getD i 0 =
      xs.getD i 0 + 1 :=
  ramseyThreeSixLocalBitmaskIncAt_getD_same_of_lt xs hi

example (xs : List Nat) {i v : Nat}
    (hv : v < xs.length) (hiv : v ≠ i) :
    (ramseyThreeSixLocalBitmaskIncAt xs i).getD v 0 =
      xs.getD v 0 :=
  ramseyThreeSixLocalBitmaskIncAt_getD_ne_of_lt xs hv hiv

example (xs : List Nat) (i : Nat) :
    (ramseyThreeSixLocalBitmaskIncAt xs i).length = xs.length :=
  ramseyThreeSixLocalBitmaskIncAt_length xs i

example (xs : List Nat) {i : Nat} (hi : i < xs.length) :
    (ramseyThreeSixLocalBitmaskDecAt xs i).getD i 0 =
      xs.getD i 0 - 1 :=
  ramseyThreeSixLocalBitmaskDecAt_getD_same_of_lt xs hi

example (xs : List Nat) {i v : Nat}
    (hv : v < xs.length) (hiv : v ≠ i) :
    (ramseyThreeSixLocalBitmaskDecAt xs i).getD v 0 =
      xs.getD v 0 :=
  ramseyThreeSixLocalBitmaskDecAt_getD_ne_of_lt xs hv hiv

example (xs : List Nat) (i : Nat) :
    (ramseyThreeSixLocalBitmaskDecAt xs i).length = xs.length :=
  ramseyThreeSixLocalBitmaskDecAt_length xs i

example (xs : List Nat) (e : RamseyThreeSixLocalBitEdge) :
    (ramseyThreeSixLocalBitmaskIncEdgeDegrees xs e).length = xs.length :=
  ramseyThreeSixLocalBitmaskIncEdgeDegrees_length xs e

example (xs : List Nat) (e : RamseyThreeSixLocalBitEdge) :
    (ramseyThreeSixLocalBitmaskDecEdgeRemaining xs e).length = xs.length :=
  ramseyThreeSixLocalBitmaskDecEdgeRemaining_length xs e

example (xs : List Nat) (hxs : xs.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    (he : e ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskIncEdgeDegrees xs e).getD
        (ramseyThreeSixLocalBitEdgeLeft e) 0 =
      xs.getD (ramseyThreeSixLocalBitEdgeLeft e) 0 + 1 :=
  ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_left xs hxs he

example (xs : List Nat) (hxs : xs.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    (he : e ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskIncEdgeDegrees xs e).getD
        (ramseyThreeSixLocalBitEdgeRight e) 0 =
      xs.getD (ramseyThreeSixLocalBitEdgeRight e) 0 + 1 :=
  ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_right xs hxs he

example (xs : List Nat) (hxs : xs.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    {v : Nat} (hv : v < 12)
    (hleft : v ≠ ramseyThreeSixLocalBitEdgeLeft e)
    (hright : v ≠ ramseyThreeSixLocalBitEdgeRight e) :
    (ramseyThreeSixLocalBitmaskIncEdgeDegrees xs e).getD v 0 =
      xs.getD v 0 :=
  ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_other
    xs hxs hv hleft hright

example (xs : List Nat) (hxs : xs.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    (he : e ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskDecEdgeRemaining xs e).getD
        (ramseyThreeSixLocalBitEdgeLeft e) 0 =
      xs.getD (ramseyThreeSixLocalBitEdgeLeft e) 0 - 1 :=
  ramseyThreeSixLocalBitmaskDecEdgeRemaining_getD_left xs hxs he

example (xs : List Nat) (hxs : xs.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    (he : e ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskDecEdgeRemaining xs e).getD
        (ramseyThreeSixLocalBitEdgeRight e) 0 =
      xs.getD (ramseyThreeSixLocalBitEdgeRight e) 0 - 1 :=
  ramseyThreeSixLocalBitmaskDecEdgeRemaining_getD_right xs hxs he

example (xs : List Nat) (hxs : xs.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    {v : Nat} (hv : v < 12)
    (hleft : v ≠ ramseyThreeSixLocalBitEdgeLeft e)
    (hright : v ≠ ramseyThreeSixLocalBitEdgeRight e) :
    (ramseyThreeSixLocalBitmaskDecEdgeRemaining xs e).getD v 0 =
      xs.getD v 0 :=
  ramseyThreeSixLocalBitmaskDecEdgeRemaining_getD_other
    xs hxs hv hleft hright

example (d : List Nat)
    (h : ∀ v ∈ List.range 12,
      d.getD v 0 ≤ ramseyThreeSixLocalBitmaskTargetDegree v) :
    ramseyThreeSixLocalBitmaskOverDegree d = false :=
  ramseyThreeSixLocalBitmaskOverDegree_false_of_le d h

example (d r : List Nat)
    (h : ∀ v ∈ List.range 12,
      ramseyThreeSixLocalBitmaskTargetDegree v ≤
        d.getD v 0 + r.getD v 0) :
    ramseyThreeSixLocalBitmaskUnderDegree d r = false :=
  ramseyThreeSixLocalBitmaskUnderDegree_false_of_le d r h

example (triangles : List Nat) (m : Nat) (d r : List Nat)
    (hover : ramseyThreeSixLocalBitmaskOverDegree d = false)
    (hunder : ramseyThreeSixLocalBitmaskUnderDegree d r = false)
    (htri : ramseyThreeSixLocalBitmaskHasRedTriangle triangles m = false) :
    ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false :=
  ramseyThreeSixLocalBitmaskBranchImpossible_false_of_parts
    triangles m d r hover hunder htri

example : ramseyThreeSixLocalBitEdgeOrderIndexCoversCheck = true :=
  ramseyThreeSixLocalBitEdgeOrderIndexCoversCheck_true

example {b : RamseyThreeSixLocalBitEdge}
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    ∃ e ∈ ramseyThreeSixLocalBitEdgeOrder,
      ramseyThreeSixLocalBitEdgeIndex e =
        ramseyThreeSixLocalBitEdgeIndex b :=
  ramseyThreeSixLocalExists_order_index_eq_of_mem_bitEdges hb

example (e : RamseyThreeSixLocalBitEdge)
    (es : List RamseyThreeSixLocalBitEdge) :
    ramseyThreeSixLocalBitmaskIncidentCount (e :: es)
        (ramseyThreeSixLocalBitEdgeLeft e) =
      ramseyThreeSixLocalBitmaskIncidentCount es
        (ramseyThreeSixLocalBitEdgeLeft e) + 1 :=
  ramseyThreeSixLocalBitmaskIncidentCount_cons_left e es

example (e : RamseyThreeSixLocalBitEdge)
    (es : List RamseyThreeSixLocalBitEdge) :
    ramseyThreeSixLocalBitmaskIncidentCount (e :: es)
        (ramseyThreeSixLocalBitEdgeRight e) =
      ramseyThreeSixLocalBitmaskIncidentCount es
        (ramseyThreeSixLocalBitEdgeRight e) + 1 :=
  ramseyThreeSixLocalBitmaskIncidentCount_cons_right e es

example (e : RamseyThreeSixLocalBitEdge)
    (es : List RamseyThreeSixLocalBitEdge)
    {v : Nat}
    (hleft : ramseyThreeSixLocalBitEdgeLeft e ≠ v)
    (hright : ramseyThreeSixLocalBitEdgeRight e ≠ v) :
    ramseyThreeSixLocalBitmaskIncidentCount (e :: es) v =
      ramseyThreeSixLocalBitmaskIncidentCount es v :=
  ramseyThreeSixLocalBitmaskIncidentCount_cons_other
    e es hleft hright

example (r : List Nat) (hrlen : r.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    (he : e ∈ ramseyThreeSixLocalBitEdges)
    (es : List RamseyThreeSixLocalBitEdge)
    {v : Nat} (hv : v < 12)
    (hr :
      r.getD v 0 =
        ramseyThreeSixLocalBitmaskIncidentCount (e :: es) v) :
    (ramseyThreeSixLocalBitmaskDecEdgeRemaining r e).getD v 0 =
      ramseyThreeSixLocalBitmaskIncidentCount es v :=
  ramseyThreeSixLocalBitmaskDecEdgeRemaining_getD_incidentCount_cons
    r hrlen he es hv hr

example (target : Nat) (e : RamseyThreeSixLocalBitEdge)
    (es : List RamseyThreeSixLocalBitEdge)
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex e)) = true) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount target (e :: es)
        (ramseyThreeSixLocalBitEdgeLeft e) =
      ramseyThreeSixLocalBitmaskSelectedIncidentCount target es
        (ramseyThreeSixLocalBitEdgeLeft e) + 1 :=
  ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_left_of_true
    target e es htake

example (target : Nat) (e : RamseyThreeSixLocalBitEdge)
    (es : List RamseyThreeSixLocalBitEdge)
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex e)) = true) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount target (e :: es)
        (ramseyThreeSixLocalBitEdgeRight e) =
      ramseyThreeSixLocalBitmaskSelectedIncidentCount target es
        (ramseyThreeSixLocalBitEdgeRight e) + 1 :=
  ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_right_of_true
    target e es htake

example (target : Nat) (e : RamseyThreeSixLocalBitEdge)
    (es : List RamseyThreeSixLocalBitEdge)
    {v : Nat}
    (hleft : ramseyThreeSixLocalBitEdgeLeft e ≠ v)
    (hright : ramseyThreeSixLocalBitEdgeRight e ≠ v) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount target (e :: es) v =
      ramseyThreeSixLocalBitmaskSelectedIncidentCount target es v :=
  ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_other
    target e es hleft hright

example (target : Nat) (e : RamseyThreeSixLocalBitEdge)
    (es : List RamseyThreeSixLocalBitEdge)
    {v : Nat}
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex e)) = false) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount target (e :: es) v =
      ramseyThreeSixLocalBitmaskSelectedIncidentCount target es v :=
  ramseyThreeSixLocalBitmaskSelectedIncidentCount_cons_of_false
    target e es htake

example (d : List Nat) (hdlen : d.length = 12)
    {e : RamseyThreeSixLocalBitEdge}
    (he : e ∈ ramseyThreeSixLocalBitEdges)
    (target : Nat) (es : List RamseyThreeSixLocalBitEdge)
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex e)) = true)
    {v : Nat} (hv : v < 12)
    (hd :
      d.getD v 0 =
        ramseyThreeSixLocalBitmaskSelectedIncidentCount target es v) :
    (ramseyThreeSixLocalBitmaskIncEdgeDegrees d e).getD v 0 =
      ramseyThreeSixLocalBitmaskSelectedIncidentCount target (e :: es) v :=
  ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_selectedIncidentCount_cons_of_true
    d hdlen he target es htake hv hd

example (d : List Nat)
    (target : Nat) (e : RamseyThreeSixLocalBitEdge)
    (es : List RamseyThreeSixLocalBitEdge)
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex e)) = false)
    {v : Nat}
    (hd :
      d.getD v 0 =
        ramseyThreeSixLocalBitmaskSelectedIncidentCount target es v) :
    d.getD v 0 =
      ramseyThreeSixLocalBitmaskSelectedIncidentCount target (e :: es) v :=
  ramseyThreeSixLocalBitmask_getD_selectedIncidentCount_cons_of_false
    d target e es htake hd

example (target : Nat) (es : List RamseyThreeSixLocalBitEdge) (v : Nat) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount target es v ≤
      ramseyThreeSixLocalBitmaskIncidentCount es v :=
  ramseyThreeSixLocalBitmaskSelectedIncidentCount_le_incidentCount
    target es v

example (d : List Nat) (hdlen : d.length = 12)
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
        ramseyThreeSixLocalBitmaskSelectedIncidentCount target es v = t :=
  ramseyThreeSixLocalBitmaskIncEdgeDegrees_getD_add_selectedIncidentCount_tail_eq_of_cons
    d hdlen he target es htake hv hd

example : ramseyThreeSixLocalBitmaskStartDegrees.length = 12 :=
  ramseyThreeSixLocalBitmaskStartDegrees_length

example : ramseyThreeSixLocalBitmaskStartRemainingDegrees.length = 12 :=
  ramseyThreeSixLocalBitmaskStartRemainingDegrees_length

example :
    ∀ v ∈ List.range 12,
      ramseyThreeSixLocalBitmaskStartDegrees.getD v 0 = 0 :=
  ramseyThreeSixLocalBitmaskStartDegrees_eq_zero

example :
    ∀ v ∈ List.range 12,
      ramseyThreeSixLocalBitmaskStartRemainingDegrees.getD v 0 =
        ramseyThreeSixLocalBitmaskIncidentCount
          ramseyThreeSixLocalBitEdgeOrder v :=
  ramseyThreeSixLocalBitmaskStartRemainingDegrees_eq_incidentCount_order

example (i : Fin 12) :
    ramseyThreeSixLocalBitmaskTargetDegree i.val =
      ramseyThreeSixLocalTargetDegree i :=
  ramseyThreeSixLocalBitmaskTargetDegree_eq_localTargetDegree i

example : ramseyThreeSixLocalBitmaskTriangleMasks.length = 28 :=
  ramseyThreeSixLocalBitmaskTriangleMasks_length

example : ramseyThreeSixLocalBitmaskFiveMasks.length = 792 :=
  ramseyThreeSixLocalBitmaskFiveMasks_length

example : ramseyThreeSixLocalBitmaskCandidateMasks.length = 4 :=
  ramseyThreeSixLocalBitmaskCandidateMasks_length

example :
    ramseyThreeSixLocalCandidateEdgeLists.map
        ramseyThreeSixLocalBitmaskOfEdgeList =
      ramseyThreeSixLocalBitmaskCandidateMasks :=
  ramseyThreeSixLocalCandidateEdgeLists_bitmask_eq

example :
    ramseyThreeSixLocalBitEdges.map ramseyThreeSixLocalBitEdgeToEdge =
      ramseyThreeSixLocalAllowedEdgeList :=
  ramseyThreeSixLocalBitEdges_to_allowedEdgeList

example (i : Nat) : ramseyThreeSixLocalBit i = 2 ^ i :=
  ramseyThreeSixLocalBit_eq_two_pow i

example (i j : Nat) :
    (ramseyThreeSixLocalBit i).testBit j = decide (i = j) :=
  ramseyThreeSixLocalBit_testBit i j

example (m i : Nat) :
    ramseyThreeSixLocalBitmaskContainsAll m
        (ramseyThreeSixLocalBit i) = true ↔
      m.testBit i = true :=
  ramseyThreeSixLocalBitmaskContainsAll_bit_iff_testBit m i

example (target : Nat) :
    ramseyThreeSixLocalBitmaskSubmask 0 target :=
  ramseyThreeSixLocalBitmaskSubmask_zero target

example {m target t : Nat}
    (hsub : ramseyThreeSixLocalBitmaskSubmask m target)
    (hcontains : ramseyThreeSixLocalBitmaskContainsAll m t = true) :
    ramseyThreeSixLocalBitmaskContainsAll target t = true :=
  ramseyThreeSixLocalBitmaskContainsAll_of_submask hsub hcontains

example {m target k : Nat}
    (hsub : ramseyThreeSixLocalBitmaskSubmask m target)
    (htake :
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit k) = true) :
    ramseyThreeSixLocalBitmaskSubmask
      (Nat.lor m (ramseyThreeSixLocalBit k)) target :=
  ramseyThreeSixLocalBitmaskSubmask_lor_bit hsub htake

example {small big : Nat}
    (hcontains : ramseyThreeSixLocalBitmaskContainsAll big small = true) :
    ramseyThreeSixLocalBitmaskSubmask small big :=
  ramseyThreeSixLocalBitmaskSubmask_of_containsAll hcontains

example {small big : Nat}
    (hsub : ramseyThreeSixLocalBitmaskSubmask small big) :
    ∀ p ∈ ramseyThreeSixLocalEdgeListFromBitmask small,
      p ∈ ramseyThreeSixLocalEdgeListFromBitmask big :=
  ramseyThreeSixLocalEdgeListFromBitmask_subset_of_submask hsub

example {small big : Nat}
    (hsub : ramseyThreeSixLocalBitmaskSubmask small big)
    {i j : Fin 12}
    (hadj :
      ramseyThreeSixLocalAdjFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask small) i j = true) :
    ramseyThreeSixLocalAdjFromEdgeList
      (ramseyThreeSixLocalEdgeListFromBitmask big) i j = true :=
  ramseyThreeSixLocalAdjFromEdgeListFromBitmask_mono hsub hadj

example {triangles : List Nat} {m target : Nat}
    (hsub : ramseyThreeSixLocalBitmaskSubmask m target)
    (htarget :
      ramseyThreeSixLocalBitmaskHasRedTriangle triangles target = false) :
    ramseyThreeSixLocalBitmaskHasRedTriangle triangles m = false :=
  ramseyThreeSixLocalBitmaskHasRedTriangle_false_of_submask hsub htarget

example : ramseyThreeSixLocalBitmaskTriangleMaskWitnessCheck = true :=
  ramseyThreeSixLocalBitmaskTriangleMaskWitnessCheck_true

example {t : Nat} (ht : t ∈ ramseyThreeSixLocalBitmaskTriangleMasks) :
    ∃ a b c : Fin 12,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ramseyThreeSixLocalAdjFromEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask t) a b = true ∧
        ramseyThreeSixLocalAdjFromEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask t) a c = true ∧
        ramseyThreeSixLocalAdjFromEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask t) b c = true :=
  ramseyThreeSixLocalBitmaskTriangleMaskWitness_of_mem ht

example {m : Nat}
    (hred :
      ramseyThreeSixLocalBitmaskHasRedTriangle
        ramseyThreeSixLocalBitmaskTriangleMasks m = true) :
    ramseyThreeSixLocalHasTriangleFromEdgeList
      (ramseyThreeSixLocalEdgeListFromBitmask m) = true :=
  ramseyThreeSixLocalBitmaskHasRedTriangle_forcedTriangleFromEdgeList hred

example {m : Nat}
    (htri :
      ramseyThreeSixLocalHasTriangleFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask m) = false) :
    ramseyThreeSixLocalBitmaskHasRedTriangle
      ramseyThreeSixLocalBitmaskTriangleMasks m = false :=
  ramseyThreeSixLocalBitmaskHasRedTriangle_false_of_edgeList_triangle_false
    htri

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalBitmaskHasRedTriangle
      ramseyThreeSixLocalBitmaskTriangleMasks
      (ramseyThreeSixLocalBitmaskOfEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G)) = false :=
  ramseyThreeSixLocalBitmaskHasRedTriangle_target_false_of_admissible G hG

example {m t k : Nat}
    (hdisj : ramseyThreeSixLocalBitmaskDisjoint m t = true)
    (ht : ramseyThreeSixLocalBitmaskContainsAll t
        (ramseyThreeSixLocalBit k) = true) :
    ramseyThreeSixLocalBitmaskContainsAll m
        (ramseyThreeSixLocalBit k) = false :=
  ramseyThreeSixLocalBitmaskDisjoint_bit_false hdisj ht

example : ramseyThreeSixLocalBitmaskFiveMaskWitnessCheck = true :=
  ramseyThreeSixLocalBitmaskFiveMaskWitnessCheck_true

example {t : Nat} (ht : t ∈ ramseyThreeSixLocalBitmaskFiveMasks) :
    ∃ S ∈ (Finset.univ : Finset (Fin 12)).powersetCard 5,
      ∀ b ∈ ramseyThreeSixLocalBitEdges,
        (ramseyThreeSixLocalBitEdgeToEdge b).1 ∈ S →
        (ramseyThreeSixLocalBitEdgeToEdge b).2 ∈ S →
        ramseyThreeSixLocalBitmaskContainsAll t
          (ramseyThreeSixLocalBit
            (ramseyThreeSixLocalBitEdgeIndex b)) = true :=
  ramseyThreeSixLocalBitmaskFiveMaskWitness_of_mem ht

example {m : Nat}
    (hblue :
      ramseyThreeSixLocalBitmaskHasBlueFive
        ramseyThreeSixLocalBitmaskFiveMasks m = true) :
    ramseyThreeSixLocalForcedBlueFiveFromEdgeList
      (ramseyThreeSixLocalEdgeListFromBitmask m) [] = true :=
  ramseyThreeSixLocalBitmaskHasBlueFive_forcedBlueFiveFromEdgeList hblue

example {m : Nat}
    (hforced :
      ramseyThreeSixLocalForcedBlueFiveFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask m) [] = false) :
    ramseyThreeSixLocalBitmaskHasBlueFive
      ramseyThreeSixLocalBitmaskFiveMasks m = false :=
  ramseyThreeSixLocalBitmaskHasBlueFive_false_of_forcedBlueFiveFromEdgeList_false
    hforced

example (target : Nat) {b : RamseyThreeSixLocalBitEdge}
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitEdgeOrder.any fun e =>
      ramseyThreeSixLocalBitmaskContainsAll target
          (ramseyThreeSixLocalBit
            (ramseyThreeSixLocalBitEdgeIndex e)) &&
        decide (ramseyThreeSixLocalBitEdgeIndex e =
          ramseyThreeSixLocalBitEdgeIndex b)) =
      ramseyThreeSixLocalBitmaskContainsAll target
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex b)) :=
  ramseyThreeSixLocalBitEdgeOrder_any_index_contains_eq target hb

example : ramseyThreeSixLocalEdgeMaskBitEdgeCheck = true :=
  ramseyThreeSixLocalEdgeMaskBitEdgeCheck_true

example {p : RamseyThreeSixLocalEdge} {b : RamseyThreeSixLocalBitEdge}
    (hp : p ∈ ramseyThreeSixLocalAllowedEdgeList)
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskEdgeMask p).testBit
        (ramseyThreeSixLocalBitEdgeIndex b) =
      decide (p = ramseyThreeSixLocalBitEdgeToEdge b) :=
  ramseyThreeSixLocalEdgeMask_testBit_bitEdge_of_mem hp hb

example {p : RamseyThreeSixLocalEdge} {b : RamseyThreeSixLocalBitEdge}
    (hp : p ∈ ramseyThreeSixLocalAllowedEdgeList)
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskEdgeMask p).testBit
        (ramseyThreeSixLocalBitEdgeIndex b) = true ↔
      p = ramseyThreeSixLocalBitEdgeToEdge b :=
  ramseyThreeSixLocalEdgeMask_testBit_bitEdge_eq_true_iff hp hb

example (E : List RamseyThreeSixLocalEdge) (m i : Nat) :
    (E.foldl
        (fun m e => Nat.lor m (ramseyThreeSixLocalBitmaskEdgeMask e))
        m).testBit i =
      (m.testBit i ||
        E.any fun e => (ramseyThreeSixLocalBitmaskEdgeMask e).testBit i) :=
  ramseyThreeSixLocalBitmaskOfEdgeList_foldl_testBit E m i

example (E : List RamseyThreeSixLocalEdge) (i : Nat) :
    (ramseyThreeSixLocalBitmaskOfEdgeList E).testBit i =
      (E.any fun e => (ramseyThreeSixLocalBitmaskEdgeMask e).testBit i) :=
  ramseyThreeSixLocalBitmaskOfEdgeList_testBit E i

example (E : List RamseyThreeSixLocalEdge)
    (hE : ∀ p ∈ E, p ∈ ramseyThreeSixLocalAllowedEdgeList)
    {b : RamseyThreeSixLocalBitEdge}
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    (ramseyThreeSixLocalBitmaskOfEdgeList E).testBit
        (ramseyThreeSixLocalBitEdgeIndex b) =
      decide (ramseyThreeSixLocalBitEdgeToEdge b ∈ E) :=
  ramseyThreeSixLocalBitmaskOfEdgeList_testBit_bitEdge E hE hb

example (E : List RamseyThreeSixLocalEdge)
    (hE : ∀ p ∈ E, p ∈ ramseyThreeSixLocalAllowedEdgeList)
    {b : RamseyThreeSixLocalBitEdge}
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    ramseyThreeSixLocalBitmaskContainsAll
        (ramseyThreeSixLocalBitmaskOfEdgeList E)
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex b)) = true ↔
      ramseyThreeSixLocalBitEdgeToEdge b ∈ E :=
  ramseyThreeSixLocalBitmaskOfEdgeList_contains_bitEdge E hE hb

example (E : List RamseyThreeSixLocalEdge)
    (hE : ∀ p ∈ E, p ∈ ramseyThreeSixLocalAllowedEdgeList)
    {b : RamseyThreeSixLocalBitEdge}
    (hb : b ∈ ramseyThreeSixLocalBitEdges) :
    ramseyThreeSixLocalBitmaskContainsAll
        (ramseyThreeSixLocalBitmaskOfEdgeList E)
        (ramseyThreeSixLocalBit
          (ramseyThreeSixLocalBitEdgeIndex b)) =
      decide (ramseyThreeSixLocalBitEdgeToEdge b ∈ E) :=
  ramseyThreeSixLocalBitmaskOfEdgeList_contains_bitEdge_eq_decide E hE hb

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hallowed :
      ∀ i j : Fin 12, G.Adj i j → ramseyThreeSixLocalEdgeAllowed i j)
    (i : Fin 12) :
    ramseyThreeSixLocalRemainingIncidentCountFromEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G) i =
      G.degree i :=
  ramseyThreeSixLocalRemainingIncidentCountFromGraph_eq_degree
    G hallowed i

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (i : Fin 12) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G))
        ramseyThreeSixLocalBitEdgeOrder i.val =
      ramseyThreeSixLocalRemainingIncidentCountFromEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G) i :=
  ramseyThreeSixLocalBitmaskSelectedIncidentCount_eq_remainingFromGraph G i

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G)
    (i : Fin 12) :
    ramseyThreeSixLocalBitmaskSelectedIncidentCount
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G))
        ramseyThreeSixLocalBitEdgeOrder i.val =
      ramseyThreeSixLocalTargetDegree i :=
  ramseyThreeSixLocalBitmaskSelectedIncidentCount_eq_localTargetDegree_of_admissible
    G hG i

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ∀ v ∈ List.range 12,
      ramseyThreeSixLocalBitmaskSelectedIncidentCount
          (ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromGraph G))
          ramseyThreeSixLocalBitEdgeOrder v =
        ramseyThreeSixLocalBitmaskTargetDegree v :=
  ramseyThreeSixLocalBitmaskSelectedIncidentCount_eq_targetDegree_of_admissible
    G hG

example (E : List RamseyThreeSixLocalEdge)
    (hE : ∀ p ∈ E, p ∈ ramseyThreeSixLocalAllowedEdgeList) :
    ramseyThreeSixLocalEdgeListFromBitmask
        (ramseyThreeSixLocalBitmaskOfEdgeList E) =
      ramseyThreeSixLocalAllowedEdgeList.filter fun p => decide (p ∈ E) :=
  ramseyThreeSixLocalEdgeListFromBitmask_bitmaskOfEdgeList_eq_filter E hE

example (E : List RamseyThreeSixLocalEdge)
    (hE : ∀ p ∈ E, p ∈ ramseyThreeSixLocalAllowedEdgeList) :
    ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalAllowedEdgeList.filter fun p => decide (p ∈ E)) =
      ramseyThreeSixLocalGraphFromEdgeList E :=
  ramseyThreeSixLocalGraphFromEdgeList_allowedFilter_eq E hE

example (E : List RamseyThreeSixLocalEdge)
    (hE : ∀ p ∈ E, p ∈ ramseyThreeSixLocalAllowedEdgeList) :
    ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask
          (ramseyThreeSixLocalBitmaskOfEdgeList E)) =
      ramseyThreeSixLocalGraphFromEdgeList E :=
  ramseyThreeSixLocalGraphFromEdgeList_decode_bitmaskOfEdgeList_eq E hE

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] :
    ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask
          (ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromGraph G))) =
      ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G) :=
  ramseyThreeSixLocalDecodedGraph_eq_graphFromEdgeListFromGraph G

example :
    ramseyThreeSixLocalBitmaskCandidateMasks.map
        ramseyThreeSixLocalEdgeListFromBitmask =
      ramseyThreeSixLocalCandidateEdgeLists :=
  ramseyThreeSixLocalBitmaskCandidateMasks_decode_eq

example :
    ∀ m ∈ ramseyThreeSixLocalBitmaskCandidateMasks,
      ∃ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
        ramseyThreeSixLocalBitmaskOfEdgeList E = m ∧
          ramseyThreeSixLocalMixedBlueObstructionFromEdgeListBool E = true :=
  ramseyThreeSixLocalBitmaskCandidateMasks_edgeListWitnessBool

example :
    ∀ m ∈ ramseyThreeSixLocalBitmaskCandidateMasks,
      ∃ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
        ramseyThreeSixLocalBitmaskOfEdgeList E = m ∧
          ramseyThreeSixLocalMixedBlueObstructionFromEdgeList E :=
  ramseyThreeSixLocalBitmaskCandidateMasks_edgeListWitness

example :
    ∀ m ∈ ramseyThreeSixLocalBitmaskCandidateMasks,
      ∃ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
        ramseyThreeSixLocalBitmaskOfEdgeList E = m ∧
          ramseyThreeSixLocalMixedBlueObstruction
            (ramseyThreeSixLocalGraphFromEdgeList E) :=
  ramseyThreeSixLocalBitmaskCandidateMasks_graphWitness

example {m : Nat} :
    ramseyThreeSixLocalBitmaskIsCandidate m = true ↔
      m ∈ ramseyThreeSixLocalBitmaskCandidateMasks :=
  ramseyThreeSixLocalBitmaskIsCandidate_iff_mem

example {m : Nat} (hm : ramseyThreeSixLocalBitmaskIsCandidate m = true) :
    ∃ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      ramseyThreeSixLocalBitmaskOfEdgeList E = m ∧
        ramseyThreeSixLocalMixedBlueObstructionFromEdgeList E :=
  ramseyThreeSixLocalBitmaskCandidateMasks_edgeListWitness_of_bool hm

example {m : Nat} (hm : ramseyThreeSixLocalBitmaskIsCandidate m = true) :
    ∃ E ∈ ramseyThreeSixLocalCandidateEdgeLists,
      ramseyThreeSixLocalBitmaskOfEdgeList E = m ∧
        ramseyThreeSixLocalMixedBlueObstruction
          (ramseyThreeSixLocalGraphFromEdgeList E) :=
  ramseyThreeSixLocalBitmaskCandidateMasks_graphWitness_of_bool hm

example :
    ∀ m ∈ ramseyThreeSixLocalBitmaskCandidateMasks,
      ramseyThreeSixLocalEdgeListFromBitmask m ∈
          ramseyThreeSixLocalCandidateEdgeLists ∧
        ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromBitmask m) = m ∧
          ramseyThreeSixLocalMixedBlueObstructionFromEdgeList
            (ramseyThreeSixLocalEdgeListFromBitmask m) :=
  ramseyThreeSixLocalBitmaskCandidateMasks_decodeWitness

example {m : Nat} (hm : ramseyThreeSixLocalBitmaskIsCandidate m = true) :
    ramseyThreeSixLocalEdgeListFromBitmask m ∈
        ramseyThreeSixLocalCandidateEdgeLists ∧
      ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask m) = m ∧
        ramseyThreeSixLocalMixedBlueObstructionFromEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask m) :=
  ramseyThreeSixLocalBitmaskCandidateMasks_decodeWitness_of_bool hm

example (m : Nat) (hm : m ∈ ramseyThreeSixLocalBitmaskCandidateMasks) :
    ramseyThreeSixLocalEdgeListFromBitmask m ∈
        ramseyThreeSixLocalCandidateEdgeLists ∧
      ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask m) = m ∧
        ramseyThreeSixLocalMixedBlueObstruction
          (ramseyThreeSixLocalGraphFromEdgeList
            (ramseyThreeSixLocalEdgeListFromBitmask m)) :=
  ramseyThreeSixLocalBitmaskCandidateMasks_decodeGraphWitness m hm

example {m : Nat} (hm : ramseyThreeSixLocalBitmaskIsCandidate m = true) :
    ramseyThreeSixLocalEdgeListFromBitmask m ∈
        ramseyThreeSixLocalCandidateEdgeLists ∧
      ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromBitmask m) = m ∧
        ramseyThreeSixLocalMixedBlueObstruction
          (ramseyThreeSixLocalGraphFromEdgeList
            (ramseyThreeSixLocalEdgeListFromBitmask m)) :=
  ramseyThreeSixLocalBitmaskCandidateMasks_decodeGraphWitness_of_bool hm

example (E : List RamseyThreeSixLocalEdge)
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
  ramseyThreeSixLocalBitmaskCandidateMasks_decodeWitness_of_edgeListBool E hm

example (E : List RamseyThreeSixLocalEdge)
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
  ramseyThreeSixLocalBitmaskCandidateMasks_decodeGraphWitness_of_edgeListBool E hm

example (E : List RamseyThreeSixLocalEdge)
    (hm : ramseyThreeSixLocalBitmaskIsCandidate
        (ramseyThreeSixLocalBitmaskOfEdgeList E) = true) :
    ramseyThreeSixLocalMixedBlueObstruction
      (ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask
          (ramseyThreeSixLocalBitmaskOfEdgeList E))) :=
  ramseyThreeSixLocalDecodedCandidateGraphObstruction_of_edgeListBool E hm

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hm : ramseyThreeSixLocalBitmaskIsCandidate
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G)) = true) :
    ramseyThreeSixLocalMixedBlueObstruction
      (ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask
          (ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromGraph G)))) :=
  ramseyThreeSixLocalDecodedCandidateGraphObstruction_of_graphEdgeListBool G hm

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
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
    ramseyThreeSixLocalMixedBlueObstruction G :=
  ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_candidateBitmask_of_decodeGraph_eq
    G hG hm hdecode

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G)
    (hm : ramseyThreeSixLocalBitmaskIsCandidate
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G)) = true) :
    ramseyThreeSixLocalMixedBlueObstruction G :=
  ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_candidateBitmask
    G hG hm

example : ramseyThreeSixLocalBitmaskCoverageSearch = true :=
  ramseyThreeSixLocalBitmaskCoverageSearch_eq_true

example (target : Nat) :
    ramseyThreeSixLocalBitmaskCoveragePath target = true :=
  ramseyThreeSixLocalBitmaskCoveragePath_eq_true target

example (target : Nat) (triangles fives : List Nat)
    (m : Nat) (d r : List Nat) (es : List RamseyThreeSixLocalBitEdge)
    (hcov :
      ramseyThreeSixLocalBitmaskCoverageAux triangles fives m d r es =
        true) :
    ramseyThreeSixLocalBitmaskCoveragePathAux target triangles fives
      m d r es = true :=
  ramseyThreeSixLocalBitmaskCoveragePathAux_of_coverageAux
    target triangles fives m d r es hcov

example (target : Nat) (triangles fives : List Nat)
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
      es = true :=
  ramseyThreeSixLocalBitmaskCoveragePathAux_cons_include
    target triangles fives m d r e es hbranch htake hpath

example (target : Nat) (triangles fives : List Nat)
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
      es = true :=
  ramseyThreeSixLocalBitmaskCoveragePathAux_cons_exclude
    target triangles fives m d r e es hbranch htake hpath

example (target : Nat) (triangles fives : List Nat)
    (m : Nat) (d r : List Nat)
    (hbranch :
      ramseyThreeSixLocalBitmaskBranchImpossible triangles m d r = false)
    (hblue :
      ramseyThreeSixLocalBitmaskHasBlueFive fives m = false)
    (hpath :
      ramseyThreeSixLocalBitmaskCoveragePathAux target triangles fives
        m d r [] = true) :
    ramseyThreeSixLocalBitmaskIsCandidate m = true :=
  ramseyThreeSixLocalBitmaskCoveragePathAux_nil_candidate
    target triangles fives m d r hbranch hblue hpath

example (target : Nat) (triangles fives : List Nat)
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
        m d r es).1 = true :=
  ramseyThreeSixLocalBitmaskCoveragePathAux_candidate_of_noPrune_noBlueTerminal
    target triangles fives m d r es hnoprune hblue hpath

example (target m : Nat) (d r : List Nat)
    (es : List RamseyThreeSixLocalBitEdge) (i : Nat) :
    (ramseyThreeSixLocalBitmaskCoveragePathStateAux target
        m d r es).1.testBit i =
      (m.testBit i ||
        es.any fun e =>
          ramseyThreeSixLocalBitmaskContainsAll target
              (ramseyThreeSixLocalBit
                (ramseyThreeSixLocalBitEdgeIndex e)) &&
            decide (ramseyThreeSixLocalBitEdgeIndex e = i)) :=
  ramseyThreeSixLocalBitmaskCoveragePathStateAux_fst_testBit
    target m d r es i

example (target : Nat)
    (hnoprune :
      ramseyThreeSixLocalBitmaskCoveragePathNoPrune target = true)
    (hblue :
      ramseyThreeSixLocalBitmaskHasBlueFive
        ramseyThreeSixLocalBitmaskFiveMasks
        (ramseyThreeSixLocalBitmaskCoveragePathState target).1 = false) :
    ramseyThreeSixLocalBitmaskIsCandidate
      (ramseyThreeSixLocalBitmaskCoveragePathState target).1 = true :=
  ramseyThreeSixLocalBitmaskCoveragePath_candidate_of_noPrune_noBlueTerminal
    target hnoprune hblue

example (target : Nat) :
    ramseyThreeSixLocalEdgeListFromBitmask
        (ramseyThreeSixLocalBitmaskCoveragePathState target).1 =
      ramseyThreeSixLocalEdgeListFromBitmask target :=
  ramseyThreeSixLocalBitmaskCoveragePath_edgeListFromBitmask_eq target

example (target : Nat) :
    ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask
          (ramseyThreeSixLocalBitmaskCoveragePathState target).1) =
      ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask target) :=
  ramseyThreeSixLocalBitmaskCoveragePath_decodedGraph_eq target

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalForcedBlueFiveFromEdgeList
      (ramseyThreeSixLocalEdgeListFromBitmask
        (ramseyThreeSixLocalBitmaskCoveragePathState
          (ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromGraph G))).1)
      [] = false :=
  ramseyThreeSixLocalForcedBlueFiveFromEdgeList_pathState_false_of_admissible
    G hG

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalBitmaskHasBlueFive
      ramseyThreeSixLocalBitmaskFiveMasks
      (ramseyThreeSixLocalBitmaskCoveragePathState
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G))).1 = false :=
  ramseyThreeSixLocalBitmaskCoveragePath_noBlueTerminal_of_admissible G hG

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalBitmaskCoveragePathNoPrune
      (ramseyThreeSixLocalBitmaskOfEdgeList
        (ramseyThreeSixLocalEdgeListFromGraph G)) = true :=
  ramseyThreeSixLocalBitmaskCoveragePathNoPrune_of_admissible G hG

example (target : Nat)
    (hm :
      ramseyThreeSixLocalBitmaskIsCandidate
        (ramseyThreeSixLocalBitmaskCoveragePathState target).1 = true) :
    ramseyThreeSixLocalMixedBlueObstruction
      (ramseyThreeSixLocalGraphFromEdgeList
        (ramseyThreeSixLocalEdgeListFromBitmask target)) :=
  ramseyThreeSixLocalDecodedPathCandidateGraphObstruction target hm

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G)
    (hm :
      ramseyThreeSixLocalBitmaskIsCandidate
        (ramseyThreeSixLocalBitmaskCoveragePathState
          (ramseyThreeSixLocalBitmaskOfEdgeList
            (ramseyThreeSixLocalEdgeListFromGraph G))).1 = true) :
    ramseyThreeSixLocalMixedBlueObstruction G :=
  ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_pathCandidate
    G hG hm

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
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
    ramseyThreeSixLocalMixedBlueObstruction G :=
  ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_noPrune_noBlueTerminal
    G hG hnoprune hblue

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G)
    (hnoprune :
      ramseyThreeSixLocalBitmaskCoveragePathNoPrune
        (ramseyThreeSixLocalBitmaskOfEdgeList
          (ramseyThreeSixLocalEdgeListFromGraph G)) = true) :
    ramseyThreeSixLocalMixedBlueObstruction G :=
  ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph_noPrune
    G hG hnoprune

example (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hG : ramseyThreeSixLocalAdmissible G) :
    ramseyThreeSixLocalMixedBlueObstruction G :=
  ramseyThreeSixLocalMixedBlueObstruction_of_admissibleGraph G hG

example (C : TwoColoring (Fin 18)) (blueMap : Fin 12 ↪ Fin 18) :
    SimpleGraph (Fin 12) :=
  ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap

example (C : TwoColoring (Fin 18)) (blueMap : Fin 12 ↪ Fin 18) :
    ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap =
      colorGraph (C.pullback blueMap) TwoColor.red :=
  ramseyThreeSixLocalGraphFromGlobalBlueMap_eq_colorGraph_pullback C blueMap

example (C : TwoColoring (Fin 18))
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i) :
    ∀ i j : Fin 12,
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).Adj i j →
        ramseyThreeSixLocalEdgeAllowed i j :=
  ramseyThreeSixLocalGraphFromGlobalBlueMap_edgeAllowed_of_labels
    C redMap blueMap hnoRed hlabel

example (C : TwoColoring (Fin 18)) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3) :
    (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).CliqueFree 3 :=
  ramseyThreeSixLocalGraphFromGlobalBlueMap_cliqueFree_three_of_noRed
    C blueMap hnoRed

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (blueMap : Fin 12 ↪ Fin 18)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hnoBlue : ¬ HasBlueClique C 6) :
    (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap)ᶜ.CliqueFree 5 :=
  ramseyThreeSixLocalGraphFromGlobalBlueMap_complCliqueFree_five_of_noBlue
    C v blueMap hBlueRange hnoBlue

example (i : Fin 12) :
    ramseyThreeSixLocalTargetDegree i =
      5 - (ramseyThreeSixLocalLabel i).card :=
  ramseyThreeSixLocalTargetDegree_eq_five_sub_label_card i

example (i j : Fin 12) :
    ramseyThreeSixLocalLabel i = ramseyThreeSixLocalLabel j ↔ i = j :=
  ramseyThreeSixLocalLabel_eq_iff i j

example : Function.Injective ramseyThreeSixLocalLabel :=
  ramseyThreeSixLocalLabel_injective

example (i : Fin 12) :
    (ramseyThreeSixLocalLabel i).card = 1 ↔ i.val < 4 :=
  ramseyThreeSixLocalLabel_card_eq_one_iff i

example (i : Fin 12) :
    (ramseyThreeSixLocalLabel i).card = 2 ↔ 4 ≤ i.val :=
  ramseyThreeSixLocalLabel_card_eq_two_iff i

example (i : Fin 12) :
    (ramseyThreeSixLocalLabel i).card = 1 ∨
      (ramseyThreeSixLocalLabel i).card = 2 :=
  ramseyThreeSixLocalLabel_card_eq_one_or_two i

example (p : Finset (Fin 5)) :
    (∃ i : Fin 12,
      (ramseyThreeSixLocalLabel i).card = 1 ∧
        ramseyThreeSixLocalLabel i = p) ↔
      p.card = 1 ∧ p ≠ ({4} : Finset (Fin 5)) :=
  exists_ramseyThreeSixLocalLabel_eq_singleton_iff p

example (p : Finset (Fin 5)) :
    (∃ i : Fin 12,
      (ramseyThreeSixLocalLabel i).card = 2 ∧
        ramseyThreeSixLocalLabel i = p) ↔
      p.card = 2 ∧
        p ≠ ({0, 1} : Finset (Fin 5)) ∧
          p ≠ ({2, 3} : Finset (Fin 5)) :=
  exists_ramseyThreeSixLocalLabel_eq_pair_iff p

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (i : Fin 12) :
    (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).degree i =
      (redNeighborFinset C (blueMap i) ∩ blueNeighborFinset C v).card :=
  ramseyThreeSixLocalGraphFromGlobalBlueMap_degree_eq_internal_red_card
    C v blueMap hnoRed hnoBlue hBlueRange i

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i)
    (i : Fin 12) :
    (ramseyThreeSixLocalLabel i).card =
      (redNeighborFinset C (blueMap i) ∩ redNeighborFinset C v).card :=
  ramseyThreeSixLocalLabel_card_eq_red_cross_card_of_redMap
    C v redMap blueMap hnoRed hnoBlue hRedRange hlabel i

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i) :
    ∀ i : Fin 12,
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).degree i =
        ramseyThreeSixLocalTargetDegree i :=
  ramseyThreeSixLocalGraphFromGlobalBlueMap_degree_eq_target_of_labels
    C v redMap blueMap hnoRed hnoBlue hRedRange hBlueRange hlabel

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i)
    (hdegree : ∀ i : Fin 12,
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).degree i =
        ramseyThreeSixLocalTargetDegree i) :
    ramseyThreeSixLocalAdmissible
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap) :=
  ramseyThreeSixLocalGraphFromGlobalBlueMap_admissible_of_labels_and_degree
    C v redMap blueMap hnoRed hnoBlue hBlueRange hlabel hdegree

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i) :
    ramseyThreeSixLocalAdmissible
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap) :=
  ramseyThreeSixLocalGraphFromGlobalBlueMap_admissible_of_labels
    C v redMap blueMap hnoRed hnoBlue hRedRange hBlueRange hlabel

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i)
    (hdegree : ∀ i : Fin 12,
      (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap).degree i =
        ramseyThreeSixLocalTargetDegree i) :
    HasBlueClique C 6 :=
  hasBlueClique_six_of_globalBlueMap_labels_and_degree
    C v redMap blueMap hnoRed hnoBlue hRedRange hBlueRange hlabel hdegree

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i) :
    HasBlueClique C 6 :=
  hasBlueClique_six_of_globalBlueMap_labels
    C v redMap blueMap hnoRed hnoBlue hRedRange hBlueRange hlabel

example (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6)
    (hexists :
      ∃ v : Fin 18, ∃ redMap : Fin 5 ↪ Fin 18, ∃ blueMap : Fin 12 ↪ Fin 18,
        (∀ a : Fin 5, redMap a ∈ redNeighborFinset C v) ∧
        (∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v) ∧
        (∀ i : Fin 12, ∀ a : Fin 5,
          redMap a ∈ redNeighborFinset C (blueMap i) ↔
            a ∈ ramseyThreeSixLocalLabel i)) :
    False :=
  false_of_exists_globalBlueMap_labels C hnoRed hnoBlue hexists

example (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ v : Fin 18, ∃ redMap : Fin 5 ↪ Fin 18, ∃ blueMap : Fin 12 ↪ Fin 18,
      (∀ a : Fin 5, redMap a ∈ redNeighborFinset C v) ∧
      (∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v) ∧
      (∀ i : Fin 12, ∀ a : Fin 5,
        redMap a ∈ redNeighborFinset C (blueMap i) ↔
          a ∈ ramseyThreeSixLocalLabel i) :=
  exists_globalBlueMap_labels_fin_eighteen C hnoRed hnoBlue

example
    (hnormalize :
      ∀ C : TwoColoring (Fin 18),
        ¬ HasRedClique C 3 →
        ¬ HasBlueClique C 6 →
        ∃ v : Fin 18, ∃ redMap : Fin 5 ↪ Fin 18, ∃ blueMap : Fin 12 ↪ Fin 18,
          (∀ a : Fin 5, redMap a ∈ redNeighborFinset C v) ∧
          (∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v) ∧
          (∀ i : Fin 12, ∀ a : Fin 5,
            redMap a ∈ redNeighborFinset C (blueMap i) ↔
              a ∈ ramseyThreeSixLocalLabel i)) :
    RamseyProperty 18 3 6 :=
  ramseyProperty_eighteen_three_six_of_globalBlueMap_labels_exists hnormalize

example (C : TwoColoring (Fin 18)) (v : Fin 18)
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
    HasBlueClique C 6 :=
  hasBlueClique_six_of_localMixedBlueObstruction
    C v redMap blueMap G hnoRed hRedRange hBlueRange hlabel hGred hobs

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (redMap : Fin 5 ↪ Fin 18) (blueMap : Fin 12 ↪ Fin 18)
    (hnoRed : ¬ HasRedClique C 3)
    (hRedRange : ∀ a : Fin 5, redMap a ∈ redNeighborFinset C v)
    (hBlueRange : ∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v)
    (hlabel : ∀ i : Fin 12, ∀ a : Fin 5,
      redMap a ∈ redNeighborFinset C (blueMap i) ↔
        a ∈ ramseyThreeSixLocalLabel i)
    (hlocal :
      ramseyThreeSixLocalAdmissible
        (ramseyThreeSixLocalGraphFromGlobalBlueMap C blueMap)) :
    HasBlueClique C 6 :=
  hasBlueClique_six_of_localAdmissibleGlobalBlueMap
    C v redMap blueMap hnoRed hRedRange hBlueRange hlabel hlocal

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ f : Fin 13 ↪ Fin 18,
      Set.range f ⊆ (blueNeighborFinset C v : Set (Fin 18)) ∧
        ∀ u : Fin 13,
          (redNeighborFinset (C.pullback f) u).card = 4 :=
  exists_fin_thirteen_blueNeighbor_pullback_red_degrees_four
    C v hred4 hnoRed hnoBlue

example (C : TwoColoring (Fin 18)) (v : Fin 18)
    (hred4 : (redNeighborFinset C v).card = 4)
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ f : Fin 13 ↪ Fin 18,
      Set.range f ⊆ (blueNeighborFinset C v : Set (Fin 18)) ∧
        (∀ u : Fin 13,
          (redNeighborFinset (C.pullback f) u).card = 4) ∧
        (colorGraph (C.pullback f) TwoColor.red).edgeFinset.card = 26 :=
  exists_fin_thirteen_blueNeighbor_pullback_critical
    C v hred4 hnoRed hnoBlue

example : RamseyProperty 18 4 4 :=
  ramseyProperty_eighteen_four_four

example : ramseyNumber 4 4 ≤ 18 :=
  ramseyNumber_four_four_le_eighteen

example : ¬ RamseyProperty 17 4 4 :=
  not_ramseyProperty_seventeen_four_four

example : RamseyLowerCertificate 17 4 4 :=
  paleySeventeenLowerCertificate

example : RamseyEdgeListCertificate 17 4 4 :=
  paleySeventeenEdgeListLowerCertificate

example : generatedPaleySeventeenGraph = paleySeventeenGraph :=
  generatedPaleySeventeenGraph_eq_paleySeventeenGraph

example : ¬ RamseyProperty 17 4 4 :=
  not_ramseyProperty_of_edgeListCertificate paleySeventeenEdgeListLowerCertificate

example : 18 ≤ ramseyNumber 4 4 :=
  ramseyNumber_four_four_ge_eighteen

example : ramseyNumber 4 4 = 18 :=
  ramseyNumber_eq_succ_of_edgeListCertificate paleySeventeenEdgeListLowerCertificate
    ramseyProperty_eighteen_four_four

example : colorGraph paleySeventeenColoring TwoColor.red = paleySeventeenGraph :=
  colorGraph_graphTwoColoring_red paleySeventeenGraph

example : colorGraph paleySeventeenColoring TwoColor.blue = paleySeventeenGraphᶜ :=
  colorGraph_graphTwoColoring_blue paleySeventeenGraph

example : ¬ HasRedClique paleySeventeenColoring 4 :=
  no_red_four_paleySeventeenColoring

example : ¬ HasBlueClique paleySeventeenColoring 4 :=
  no_blue_four_paleySeventeenColoring

example : ramseyNumber 4 4 = 18 :=
  ramseyNumber_four_four

example : ramseyNumber 3 3 = 6 :=
  SmallExact.number_three_three

example : ramseyNumber 3 4 = 9 :=
  SmallExact.number_three_four

example : ramseyNumber 3 5 = 14 :=
  SmallExact.number_three_five

example : ramseyNumber 3 6 = 18 :=
  SmallExact.number_three_six

example : ramseyNumber 4 4 = 18 :=
  SmallExact.number_four_four

example :
    ramseyNumber 3 3 = 6 ∧
      ramseyNumber 3 4 = 9 ∧
        ramseyNumber 3 5 = 14 ∧
          ramseyNumber 3 6 = 18 :=
  SmallExact.triangle_row_through_six

example :
    ramseyNumber 3 3 = 6 ∧
      ramseyNumber 3 4 = 9 ∧
        ramseyNumber 3 5 = 14 ∧
          ramseyNumber 3 6 = 18 ∧
            ramseyNumber 4 4 = 18 :=
  SmallExact.first_five_suite

example (s : Nat) : RamseyProperty s 2 s :=
  ramseyProperty_two_left s

example (r : Nat) : RamseyProperty r r 2 :=
  ramseyProperty_two_right r

example (s : Nat) : ramseyNumber 2 s = s :=
  ramseyNumber_two_left s

example (r : Nat) : ramseyNumber r 2 = r :=
  ramseyNumber_two_right r

example (r s : Nat) : ramseyNumber r s ≤ ramseyBinomialBound r s :=
  ramseyNumber_le_binomialBound r s

example : ramseyNumber 3 3 ≤ ramseyNumber 4 4 :=
  ramseyNumber_mono_cliqueSizes (by decide : 3 ≤ 4) (by decide : 3 ≤ 4)

example : ramseyNumber 3 4 ≤ ramseyNumber 3 5 :=
  ramseyNumber_mono_right (by decide : 4 ≤ 5)

example : ramseyNumber 3 4 ≤ ramseyNumber 4 4 :=
  ramseyNumber_mono_left (by decide : 3 ≤ 4)

example : ¬ HasRedClique cycleFiveColoring 3 :=
  no_red_triangle_cycleFiveColoring

example : ¬ HasBlueClique cycleFiveColoring 3 :=
  no_blue_triangle_cycleFiveColoring
