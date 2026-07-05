import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic

/-!
# Finite Ramsey foundations

This file contains the first project-level vocabulary for finite graph Ramsey
proofs. It intentionally builds on mathlib's `SimpleGraph.EdgeLabeling` and
`SimpleGraph.IsNClique` API rather than duplicating graph theory definitions.
-/

namespace FiniteRamsey

open SimpleGraph

inductive TwoColor where
  | red
  | blue
deriving DecidableEq, Repr

namespace TwoColor

def swap : TwoColor → TwoColor
  | red => blue
  | blue => red

@[simp]
theorem swap_red : swap red = blue := rfl

@[simp]
theorem swap_blue : swap blue = red := rfl

theorem eq_red_or_eq_blue (c : TwoColor) : c = red ∨ c = blue := by
  cases c <;> simp

end TwoColor

abbrev CompleteGraph (V : Type u) : SimpleGraph V :=
  ⊤

abbrev CompleteEdge (V : Type u) : Type u :=
  (CompleteGraph V).edgeSet

abbrev EdgeColoring {V : Type u} (G : SimpleGraph V) (Color : Type v) : Type (max u v) :=
  SimpleGraph.EdgeLabeling G Color

abbrev CompleteEdgeColoring (V : Type u) (Color : Type v) : Type (max u v) :=
  SimpleGraph.TopEdgeLabeling V Color

abbrev TwoColoring (V : Type u) : Type u :=
  CompleteEdgeColoring V TwoColor

def colorGraph {V : Type u} {G : SimpleGraph V} {Color : Type v}
    (C : EdgeColoring G Color) (color : Color) : SimpleGraph V :=
  C.labelGraph color

instance colorGraph_decidableRel {V : Type u} {G : SimpleGraph V} {Color : Type v}
    [DecidableRel G.Adj] [DecidableEq Color] (C : EdgeColoring G Color) (color : Color) :
    DecidableRel (colorGraph C color).Adj := by
  unfold colorGraph
  infer_instance

def graphTwoColoring {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj] : TwoColoring V :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ => if G.Adj x y then TwoColor.red else TwoColor.blue)
    (by
      intro x y _h
      by_cases hxy : G.Adj x y
      · have hyx : G.Adj y x := (G.adj_comm x y).1 hxy
        simp [hxy, hyx]
      · have hyx : ¬ G.Adj y x := by
          intro hyx
          exact hxy ((G.adj_comm x y).2 hyx)
        simp [hxy, hyx])

theorem colorGraph_graphTwoColoring_red {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj] :
    colorGraph (graphTwoColoring G) TwoColor.red = G := by
  ext x y
  rw [colorGraph, SimpleGraph.EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨hxy, hcolor⟩
    change (graphTwoColoring G).get x y hxy = TwoColor.red at hcolor
    rw [graphTwoColoring, SimpleGraph.EdgeLabeling.get_mk] at hcolor
    by_cases hG : G.Adj x y
    · exact hG
    · simp [hG] at hcolor
  · intro hG
    refine ⟨(SimpleGraph.top_adj x y).2 hG.ne, ?_⟩
    change (graphTwoColoring G).get x y ((SimpleGraph.top_adj x y).2 hG.ne) =
      TwoColor.red
    rw [graphTwoColoring, SimpleGraph.EdgeLabeling.get_mk]
    simp [hG]

theorem colorGraph_graphTwoColoring_blue {V : Type u} (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    colorGraph (graphTwoColoring G) TwoColor.blue = Gᶜ := by
  ext x y
  rw [colorGraph, SimpleGraph.EdgeLabeling.labelGraph_adj, SimpleGraph.compl_adj]
  constructor
  · rintro ⟨hxy, hcolor⟩
    change (graphTwoColoring G).get x y hxy = TwoColor.blue at hcolor
    rw [graphTwoColoring, SimpleGraph.EdgeLabeling.get_mk] at hcolor
    by_cases hG : G.Adj x y
    · simp [hG] at hcolor
    · exact ⟨hxy.ne, hG⟩
  · rintro ⟨hne, hG⟩
    refine ⟨(SimpleGraph.top_adj x y).2 hne, ?_⟩
    change (graphTwoColoring G).get x y ((SimpleGraph.top_adj x y).2 hne) =
      TwoColor.blue
    rw [graphTwoColoring, SimpleGraph.EdgeLabeling.get_mk]
    simp [hG]

def swapColoring {V : Type u} (C : TwoColoring V) : TwoColoring V :=
  C.compRight TwoColor.swap

theorem colorGraph_swapColoring_red {V : Type u} (C : TwoColoring V) :
    colorGraph (swapColoring C) TwoColor.red = colorGraph C TwoColor.blue := by
  ext x y
  rw [colorGraph, colorGraph, SimpleGraph.EdgeLabeling.labelGraph_adj,
    SimpleGraph.EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨hxy, hcolor⟩
    refine ⟨hxy, ?_⟩
    change (swapColoring C).get x y hxy = TwoColor.red at hcolor
    change C.get x y hxy = TwoColor.blue
    rw [swapColoring, SimpleGraph.EdgeLabeling.compRight_get] at hcolor
    cases hC : C.get x y hxy <;> simp [hC] at hcolor ⊢
  · rintro ⟨hxy, hcolor⟩
    refine ⟨hxy, ?_⟩
    change C.get x y hxy = TwoColor.blue at hcolor
    change (swapColoring C).get x y hxy = TwoColor.red
    rw [swapColoring, SimpleGraph.EdgeLabeling.compRight_get]
    simp [hcolor]

theorem colorGraph_swapColoring_blue {V : Type u} (C : TwoColoring V) :
    colorGraph (swapColoring C) TwoColor.blue = colorGraph C TwoColor.red := by
  ext x y
  rw [colorGraph, colorGraph, SimpleGraph.EdgeLabeling.labelGraph_adj,
    SimpleGraph.EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨hxy, hcolor⟩
    refine ⟨hxy, ?_⟩
    change (swapColoring C).get x y hxy = TwoColor.blue at hcolor
    change C.get x y hxy = TwoColor.red
    rw [swapColoring, SimpleGraph.EdgeLabeling.compRight_get] at hcolor
    cases hC : C.get x y hxy <;> simp [hC] at hcolor ⊢
  · rintro ⟨hxy, hcolor⟩
    refine ⟨hxy, ?_⟩
    change C.get x y hxy = TwoColor.red at hcolor
    change (swapColoring C).get x y hxy = TwoColor.blue
    rw [swapColoring, SimpleGraph.EdgeLabeling.compRight_get]
    simp [hcolor]

def colorNeighborSet {V : Type u} {G : SimpleGraph V} {Color : Type v}
    (C : EdgeColoring G Color) (color : Color) (v : V) : Set V :=
  (colorGraph C color).neighborSet v

@[simp]
theorem mem_colorNeighborSet_iff {V : Type u} {G : SimpleGraph V} {Color : Type v}
    {C : EdgeColoring G Color} {color : Color} {v w : V} :
    w ∈ colorNeighborSet C color v ↔ (colorGraph C color).Adj v w :=
  Iff.rfl

theorem colorGraph_le {V : Type u} {G : SimpleGraph V} {Color : Type v}
    (C : EdgeColoring G Color) (color : Color) : colorGraph C color ≤ G :=
  SimpleGraph.EdgeLabeling.labelGraph_le C

def MonochromaticClique {V : Type u} {G : SimpleGraph V} {Color : Type v}
    (C : EdgeColoring G Color) (color : Color) (n : Nat) (s : Finset V) : Prop :=
  (colorGraph C color).IsNClique n s

def HasMonochromaticClique {V : Type u} {G : SimpleGraph V} {Color : Type v}
    (C : EdgeColoring G Color) (color : Color) (n : Nat) : Prop :=
  ∃ s : Finset V, MonochromaticClique C color n s

abbrev RedClique {V : Type u} (C : TwoColoring V) (n : Nat) (s : Finset V) : Prop :=
  MonochromaticClique C TwoColor.red n s

abbrev BlueClique {V : Type u} (C : TwoColoring V) (n : Nat) (s : Finset V) : Prop :=
  MonochromaticClique C TwoColor.blue n s

abbrev HasRedClique {V : Type u} (C : TwoColoring V) (n : Nat) : Prop :=
  HasMonochromaticClique C TwoColor.red n

abbrev HasBlueClique {V : Type u} (C : TwoColoring V) (n : Nat) : Prop :=
  HasMonochromaticClique C TwoColor.blue n

theorem hasRedClique_swapColoring_iff {V : Type u} (C : TwoColoring V) (n : Nat) :
    HasRedClique (swapColoring C) n ↔ HasBlueClique C n := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    unfold MonochromaticClique at ht ⊢
    rwa [colorGraph_swapColoring_red C] at ht
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    unfold MonochromaticClique at ht ⊢
    rwa [colorGraph_swapColoring_red C]

theorem hasBlueClique_swapColoring_iff {V : Type u} (C : TwoColoring V) (n : Nat) :
    HasBlueClique (swapColoring C) n ↔ HasRedClique C n := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    unfold MonochromaticClique at ht ⊢
    rwa [colorGraph_swapColoring_blue C] at ht
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    unfold MonochromaticClique at ht ⊢
    rwa [colorGraph_swapColoring_blue C]

theorem hasMonochromaticClique_mono_size {V : Type u} {G : SimpleGraph V} {Color : Type v}
    {C : EdgeColoring G Color} {color : Color} {m n : Nat}
    (hmn : m ≤ n) :
    HasMonochromaticClique C color n → HasMonochromaticClique C color m := by
  intro h
  by_contra hnone
  have hfreeM : (colorGraph C color).CliqueFree m := by
    intro t ht
    exact hnone ⟨t, ht⟩
  have hfreeN : (colorGraph C color).CliqueFree n := hfreeM.mono hmn
  rcases h with ⟨t, ht⟩
  exact hfreeN t ht

theorem hasRedClique_mono_size {V : Type u} {C : TwoColoring V} {m n : Nat}
    (hmn : m ≤ n) :
    HasRedClique C n → HasRedClique C m :=
  hasMonochromaticClique_mono_size (C := C) (color := TwoColor.red) hmn

theorem hasBlueClique_mono_size {V : Type u} {C : TwoColoring V} {m n : Nat}
    (hmn : m ≤ n) :
    HasBlueClique C n → HasBlueClique C m :=
  hasMonochromaticClique_mono_size (C := C) (color := TwoColor.blue) hmn

theorem monochromaticClique_isClique {V : Type u} {G : SimpleGraph V} {Color : Type v}
    {C : EdgeColoring G Color} {color : Color} {n : Nat} {s : Finset V}
    (h : MonochromaticClique C color n s) : (colorGraph C color).IsClique s :=
  SimpleGraph.IsNClique.isClique h

theorem monochromaticClique_card_eq {V : Type u} {G : SimpleGraph V} {Color : Type v}
    {C : EdgeColoring G Color} {color : Color} {n : Nat} {s : Finset V}
    (h : MonochromaticClique C color n s) : s.card = n :=
  SimpleGraph.IsNClique.card_eq h

theorem not_hasMonochromaticClique_fin_zero_of_pos {Color : Type u}
    (C : EdgeColoring (⊤ : SimpleGraph (Fin 0)) Color) (color : Color) {n : Nat}
    (hn : 0 < n) :
    ¬ HasMonochromaticClique C color n := by
  rintro ⟨s, hs⟩
  have hcard : s.card = n := monochromaticClique_card_eq hs
  have hempty : s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x _hx
    exact Fin.elim0 x
  have hzero : s.card = 0 := by simp [hempty]
  omega

theorem monochromaticClique_mono_top {V : Type u} {G : SimpleGraph V} {Color : Type v}
    {C : EdgeColoring G Color} {color : Color} {n : Nat} {s : Finset V}
    (h : MonochromaticClique C color n s) :
    (⊤ : SimpleGraph V).IsNClique n s :=
  SimpleGraph.IsNClique.mono (G := colorGraph C color) (H := ⊤) (OrderTop.le_top _) h

theorem monochromaticClique_insert_of_subset_colorNeighbor {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {Color : Type v} {C : EdgeColoring G Color} {color : Color}
    {n : Nat} {s : Finset V} {v : V}
    (hclique : MonochromaticClique C color n s)
    (hneighbor : (s : Set V) ⊆ colorNeighborSet C color v) :
    MonochromaticClique C color (n + 1) (insert v s) :=
  hclique.insert fun _ hw => hneighbor hw

theorem top_twoColoring_edge_red_or_blue {V : Type u} (C : TwoColoring V) {v w : V}
    (hvw : (⊤ : SimpleGraph V).Adj v w) :
    C.get v w hvw = TwoColor.red ∨ C.get v w hvw = TwoColor.blue :=
  TwoColor.eq_red_or_eq_blue _

theorem top_twoColoring_mem_red_or_blue_neighborSet {V : Type u} (C : TwoColoring V)
    {v w : V} (hvw : v ≠ w) :
    w ∈ colorNeighborSet C TwoColor.red v ∨
      w ∈ colorNeighborSet C TwoColor.blue v := by
  classical
  have hadj : (⊤ : SimpleGraph V).Adj v w := (SimpleGraph.top_adj v w).2 hvw
  rcases top_twoColoring_edge_red_or_blue C hadj with hred | hblue
  · left
    change (C.labelGraph TwoColor.red).Adj v w
    rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
    exact ⟨hadj, hred⟩
  · right
    change (C.labelGraph TwoColor.blue).Adj v w
    rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
    exact ⟨hadj, hblue⟩

noncomputable def redNeighborFinset {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V) : Finset V :=
  by
    classical
    exact Finset.univ.filter fun w => w ∈ colorNeighborSet C TwoColor.red v

noncomputable def blueNeighborFinset {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V) : Finset V :=
  by
    classical
    exact Finset.univ.filter fun w => w ∈ colorNeighborSet C TwoColor.blue v

@[simp]
theorem mem_redNeighborFinset {V : Type u} [Fintype V] [DecidableEq V]
    {C : TwoColoring V} {v w : V} :
    w ∈ redNeighborFinset C v ↔ w ∈ colorNeighborSet C TwoColor.red v := by
  classical
  simp [redNeighborFinset]

@[simp]
theorem mem_blueNeighborFinset {V : Type u} [Fintype V] [DecidableEq V]
    {C : TwoColoring V} {v w : V} :
    w ∈ blueNeighborFinset C v ↔ w ∈ colorNeighborSet C TwoColor.blue v := by
  classical
  simp [blueNeighborFinset]

theorem blueClique_union_of_cross_blue {V : Type u} [Fintype V] [DecidableEq V]
    {C : TwoColoring V} {S T : Finset V}
    (hS : BlueClique C S.card S)
    (hT : BlueClique C T.card T)
    (hdisj : Disjoint S T)
    (hcross : ∀ a ∈ S, ∀ b ∈ T, a ∈ blueNeighborFinset C b) :
    BlueClique C (S.card + T.card) (S ∪ T) := by
  constructor
  · intro x hx y hy hxy
    change x ∈ S ∪ T at hx
    change y ∈ S ∪ T at hy
    rw [Finset.mem_union] at hx hy
    rcases hx with hxS | hxT
    · rcases hy with hyS | hyT
      · exact (monochromaticClique_isClique hS) hxS hyS hxy
      · exact (mem_blueNeighborFinset.mp (hcross x hxS y hyT)).symm
    · rcases hy with hyS | hyT
      · exact mem_blueNeighborFinset.mp (hcross y hyS x hxT)
      · exact (monochromaticClique_isClique hT) hxT hyT hxy
  · exact Finset.card_union_of_disjoint hdisj

theorem redNeighborFinset_disjoint_blueNeighborFinset {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V) :
    Disjoint (redNeighborFinset C v) (blueNeighborFinset C v) := by
  classical
  rw [Finset.disjoint_left]
  intro w hred hblue
  rw [mem_redNeighborFinset, mem_colorNeighborSet_iff, colorGraph,
    SimpleGraph.EdgeLabeling.labelGraph_adj] at hred
  rw [mem_blueNeighborFinset, mem_colorNeighborSet_iff, colorGraph,
    SimpleGraph.EdgeLabeling.labelGraph_adj] at hblue
  rcases hred with ⟨hredAdj, hredColor⟩
  rcases hblue with ⟨hblueAdj, hblueColor⟩
  have hedge :
      (⟨s(v, w), hredAdj⟩ : (⊤ : SimpleGraph V).edgeSet) =
        ⟨s(v, w), hblueAdj⟩ := Subtype.ext rfl
  rw [hedge] at hredColor
  exact TwoColor.noConfusion (hredColor.symm.trans hblueColor)

theorem red_blue_neighborFinset_union_eq_erase {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V) :
    redNeighborFinset C v ∪ blueNeighborFinset C v = Finset.univ.erase v := by
  classical
  ext w
  constructor
  · intro hw
    rcases Finset.mem_union.mp hw with hred | hblue
    · rw [mem_redNeighborFinset] at hred
      exact Finset.mem_erase.mpr ⟨(mem_colorNeighborSet_iff.mp hred).ne.symm, Finset.mem_univ w⟩
    · rw [mem_blueNeighborFinset] at hblue
      exact Finset.mem_erase.mpr ⟨(mem_colorNeighborSet_iff.mp hblue).ne.symm, Finset.mem_univ w⟩
  · intro hw
    have hwne : v ≠ w := by
      exact (Finset.mem_erase.mp hw).1.symm
    rcases top_twoColoring_mem_red_or_blue_neighborSet C hwne with hred | hblue
    · exact Finset.mem_union_left _ (mem_redNeighborFinset.mpr hred)
    · exact Finset.mem_union_right _ (mem_blueNeighborFinset.mpr hblue)

theorem card_red_add_blue_neighborFinset {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V) :
    (redNeighborFinset C v).card + (blueNeighborFinset C v).card = Fintype.card V - 1 := by
  classical
  have hdisj := redNeighborFinset_disjoint_blueNeighborFinset C v
  have hunion := red_blue_neighborFinset_union_eq_erase C v
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  simp

theorem filter_univ_card_eq_filter_red_add_filter_blue_of_not
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V) (P : V → Prop) [DecidablePred P]
    (hvP : ¬ P v) :
    (Finset.univ.filter P).card =
      ((redNeighborFinset C v).filter P).card +
      ((blueNeighborFinset C v).filter P).card := by
  classical
  let A := redNeighborFinset C v
  let B := blueNeighborFinset C v
  have hdisj : Disjoint (A.filter P) (B.filter P) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.disjoint_left.mp
      (redNeighborFinset_disjoint_blueNeighborFinset C v))
      (by exact (Finset.mem_filter.mp hxA).1)
      (by exact (Finset.mem_filter.mp hxB).1)
  have hfilterErase : (Finset.univ.erase v).filter P = Finset.univ.filter P := by
    ext x
    by_cases hxv : x = v
    · subst x
      simp [hvP]
    · simp [hxv]
  have hfiltered :
      Finset.univ.filter P = (A.filter P) ∪ (B.filter P) := by
    calc
      Finset.univ.filter P = (Finset.univ.erase v).filter P := hfilterErase.symm
      _ = (A ∪ B).filter P := by
        simpa [A, B] using congrArg (fun s : Finset V => s.filter P)
          (red_blue_neighborFinset_union_eq_erase C v).symm
      _ = A.filter P ∪ B.filter P := by
        rw [Finset.filter_union]
  calc
    (Finset.univ.filter P).card = ((A.filter P) ∪ (B.filter P)).card := by
      rw [hfiltered]
    _ = (A.filter P).card + (B.filter P).card := by
      exact Finset.card_union_of_disjoint hdisj
    _ = ((redNeighborFinset C v).filter P).card +
        ((blueNeighborFinset C v).filter P).card := by
      simp [A, B]

theorem redNeighborFinset_card_eq_degree {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V) :
    (redNeighborFinset C v).card = (colorGraph C TwoColor.red).degree v := by
  have hset : redNeighborFinset C v = (colorGraph C TwoColor.red).neighborFinset v := by
    ext w
    simp [redNeighborFinset, colorNeighborSet]
  rw [hset]
  exact SimpleGraph.card_neighborFinset_eq_degree (colorGraph C TwoColor.red) v

theorem blueNeighborFinset_card_eq_degree {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V) :
    (blueNeighborFinset C v).card = (colorGraph C TwoColor.blue).degree v := by
  have hset : blueNeighborFinset C v = (colorGraph C TwoColor.blue).neighborFinset v := by
    ext w
    simp [blueNeighborFinset, colorNeighborSet]
  rw [hset]
  exact SimpleGraph.card_neighborFinset_eq_degree (colorGraph C TwoColor.blue) v

theorem redNeighborFinset_pullback_subtype_card_eq
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (s : Finset V)
    (y : {x // x ∈ s}) :
    (redNeighborFinset
      (C.pullback (Function.Embedding.subtype fun x => x ∈ s)) y).card =
      (redNeighborFinset C y.1 ∩ s).card := by
  classical
  let f := Function.Embedding.subtype fun x : V => x ∈ s
  have hadj_iff : ∀ z : {x // x ∈ s},
      (colorGraph (C.pullback f) TwoColor.red).Adj y z ↔
        (colorGraph C TwoColor.red).Adj y.1 z.1 := by
    intro z
    rw [colorGraph, colorGraph]
    rw [SimpleGraph.EdgeLabeling.labelGraph_adj, SimpleGraph.EdgeLabeling.labelGraph_adj]
    simp [f, SimpleGraph.TopEdgeLabeling.pullback, SimpleGraph.EdgeLabeling.pullback,
      SimpleGraph.Hom.mapEdgeSet]
  have hmap :
      Finset.map f (redNeighborFinset (C.pullback f) y) =
        redNeighborFinset C y.1 ∩ s := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_map] at hx
      rcases hx with ⟨z, hz, rfl⟩
      have hadjSub := mem_colorNeighborSet_iff.mp
        (mem_redNeighborFinset.mp hz)
      have hadjOrig := (hadj_iff z).mp hadjSub
      exact Finset.mem_inter.mpr ⟨
        mem_redNeighborFinset.mpr
          (mem_colorNeighborSet_iff.mpr hadjOrig), z.property⟩
    · intro hx
      rcases Finset.mem_inter.mp hx with ⟨hxred, hxs⟩
      rw [Finset.mem_map]
      refine ⟨⟨x, hxs⟩, ?_, rfl⟩
      have hadjOrig := mem_colorNeighborSet_iff.mp
        (mem_redNeighborFinset.mp hxred)
      have hadjSub := (hadj_iff ⟨x, hxs⟩).mpr hadjOrig
      exact mem_redNeighborFinset.mpr
        (mem_colorNeighborSet_iff.mpr hadjSub)
  rw [← Finset.card_map f]
  rw [hmap]

theorem redNeighborFinset_card_eq_cross_add_internal_of_blueNeighbor
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v x : V)
    (hxBlue : x ∈ blueNeighborFinset C v) :
    (redNeighborFinset C x).card =
      (redNeighborFinset C x ∩ redNeighborFinset C v).card +
      (redNeighborFinset C x ∩ blueNeighborFinset C v).card := by
  classical
  let Rx := redNeighborFinset C x
  let A := redNeighborFinset C v
  let B := blueNeighborFinset C v
  have hcover : Rx = (Rx ∩ A) ∪ (Rx ∩ B) := by
    ext y
    constructor
    · intro hyx
      have hyvne : y ≠ v := by
        intro hyv
        have hvRedX : v ∈ redNeighborFinset C x := by
          simpa [Rx, hyv] using hyx
        have hredAdj : (colorGraph C TwoColor.red).Adj x v := by
          simpa using (mem_redNeighborFinset.mp hvRedX)
        have hxRedV : x ∈ redNeighborFinset C v :=
          mem_redNeighborFinset.mpr (by simpa using hredAdj.symm)
        exact (Finset.disjoint_left.mp
          (redNeighborFinset_disjoint_blueNeighborFinset C v)) hxRedV hxBlue
      rcases top_twoColoring_mem_red_or_blue_neighborSet C hyvne.symm with hyRedV | hyBlueV
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨hyx, by simpa [A] using (mem_redNeighborFinset.mpr hyRedV)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨hyx, by simpa [B] using (mem_blueNeighborFinset.mpr hyBlueV)⟩)
    · intro hy
      rcases Finset.mem_union.mp hy with hyA | hyB
      · exact (Finset.mem_inter.mp hyA).1
      · exact (Finset.mem_inter.mp hyB).1
  have hdisj : Disjoint (Rx ∩ A) (Rx ∩ B) := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    have hyRed : y ∈ A := (Finset.mem_inter.mp hyA).2
    have hyBlue : y ∈ B := (Finset.mem_inter.mp hyB).2
    exact (Finset.disjoint_left.mp
      (redNeighborFinset_disjoint_blueNeighborFinset C v))
      (by simpa [A] using hyRed) (by simpa [B] using hyBlue)
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [← hcover] at hcard
  simpa [Rx, A, B] using hcard

theorem sum_card_inter_eq_sum_filter_card_indexed
    {α : Type u} {ι : Type v} [DecidableEq α]
    (s : Finset α) (I : Finset ι) (F : ι → Finset α) :
    (∑ i ∈ I, (s ∩ F i).card) =
      ∑ a ∈ s, (I.filter fun i => a ∈ F i).card := by
  simp_rw [← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

theorem sum_card_inter_le_indexed
    {α : Type u} {ι : Type v} [DecidableEq α]
    (s : Finset α) (I : Finset ι) (F : ι → Finset α) (n : Nat)
    (h : ∀ a ∈ s, (I.filter fun i => a ∈ F i).card ≤ n) :
    (∑ i ∈ I, (s ∩ F i).card) ≤ s.card * n := by
  refine le_trans ?_ (s.sum_le_card_nsmul _ _ h)
  simp_rw [← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm.le

theorem le_sum_card_inter_indexed
    {α : Type u} {ι : Type v} [DecidableEq α]
    (s : Finset α) (I : Finset ι) (F : ι → Finset α) (n : Nat)
    (h : ∀ a ∈ s, n ≤ (I.filter fun i => a ∈ F i).card) :
    s.card * n ≤ (∑ i ∈ I, (s ∩ F i).card) := by
  apply (s.card_nsmul_le_sum _ _ h).trans
  simp_rw [← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm.le

theorem sum_eq_card_filter_add_two_mul_filter_not_of_eq_if_one_two
    {α : Type u} [DecidableEq α]
    (s : Finset α) (f : α → Nat) (P : α → Prop) [DecidablePred P]
    (h : ∀ x ∈ s, f x = if P x then 1 else 2) :
    (∑ x ∈ s, f x) =
      (s.filter P).card + 2 * (s.filter fun x => ¬ P x).card := by
  calc
    (∑ x ∈ s, f x) = ∑ x ∈ s, (if P x then 1 else 2) := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      exact h x hx
    _ = ∑ x ∈ s, ((if P x then 1 else 0 : Nat) +
        (if P x then 0 else 2 : Nat)) := by
      refine Finset.sum_congr rfl ?_
      intro x _hx
      by_cases hxP : P x <;> simp [hxP]
    _ = (s.filter P).card + 2 * (s.filter fun x => ¬ P x).card := by
      rw [Finset.sum_add_distrib]
      have hleft :
          (∑ x ∈ s, (if P x then 1 else 0 : Nat)) =
            (s.filter P).card := by
        rw [Finset.card_eq_sum_ones]
        simp_rw [Finset.sum_filter]
      have hright :
          (∑ x ∈ s, (if P x then 0 else 2 : Nat)) =
            2 * (s.filter fun x => ¬ P x).card := by
        rw [Finset.card_eq_sum_ones]
        simp_rw [Finset.sum_filter]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro x _hx
        by_cases hxP : P x <;> simp [hxP]
      rw [hleft, hright]

theorem redNeighborFinset_blueClique_of_no_red_triangle
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V)
    (hnoRed : ¬ HasRedClique C 3)
    (v : V) :
    BlueClique C (redNeighborFinset C v).card (redNeighborFinset C v) := by
  constructor
  · intro x hx y hy hxy
    have hxred : (colorGraph C TwoColor.red).Adj v x := by
      simpa using (mem_redNeighborFinset.mp hx)
    have hyred : (colorGraph C TwoColor.red).Adj v y := by
      simpa using (mem_redNeighborFinset.mp hy)
    rcases top_twoColoring_mem_red_or_blue_neighborSet C hxy with hred | hblue
    · have hredxy : (colorGraph C TwoColor.red).Adj x y := by
        simpa using hred
      have htri : (colorGraph C TwoColor.red).IsNClique 3 {v, x, y} := by
        rw [SimpleGraph.is3Clique_triple_iff]
        exact ⟨hxred, hyred, hredxy⟩
      exact False.elim (hnoRed ⟨{v, x, y}, htri⟩)
    · simpa using hblue
  · rfl

theorem blueClique_of_pairwise_blueNeighborFinset
    {V : Type u} [Fintype V] [DecidableEq V]
    {C : TwoColoring V} {S : Finset V}
    (hblue : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ∈ blueNeighborFinset C y) :
    BlueClique C S.card S := by
  constructor
  · intro x hx y hy hxy
    exact (mem_blueNeighborFinset.mp (hblue x hx y hy hxy)).symm
  · rfl

theorem hasBlueClique_of_red_blue_mixed_witness
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V)
    {A B : Finset V}
    (hnoRed : ¬ HasRedClique C 3)
    (hA : A ⊆ redNeighborFinset C v)
    (hB : B ⊆ blueNeighborFinset C v)
    (hcard : A.card + B.card = 6)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, a ∈ blueNeighborFinset C b)
    (hBblue : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ∈ blueNeighborFinset C y) :
    HasBlueClique C 6 := by
  have hAclique : BlueClique C A.card A := by
    constructor
    · intro x hx y hy hxy
      exact (monochromaticClique_isClique
        (redNeighborFinset_blueClique_of_no_red_triangle C hnoRed v))
        (hA hx) (hA hy) hxy
    · rfl
  have hBclique : BlueClique C B.card B :=
    blueClique_of_pairwise_blueNeighborFinset hBblue
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.disjoint_left.mp
      (redNeighborFinset_disjoint_blueNeighborFinset C v))
      (hA hxA) (hB hxB)
  refine ⟨A ∪ B, ?_⟩
  simpa [hcard] using
    blueClique_union_of_cross_blue hAclique hBclique hdisj hcross

theorem redNeighborFinset_disjoint_of_red_adj_of_no_red_triangle
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V)
    (hnoRed : ¬ HasRedClique C 3)
    {x z : V}
    (hxz : x ∈ redNeighborFinset C z) :
    Disjoint (redNeighborFinset C x) (redNeighborFinset C z) := by
  rw [Finset.disjoint_left]
  intro y hyx hyz
  have hzx : (colorGraph C TwoColor.red).Adj z x := by
    simpa using (mem_redNeighborFinset.mp hxz)
  have hzy : (colorGraph C TwoColor.red).Adj z y := by
    simpa using (mem_redNeighborFinset.mp hyz)
  have hxy : (colorGraph C TwoColor.red).Adj x y := by
    simpa using (mem_redNeighborFinset.mp hyx)
  have htri : (colorGraph C TwoColor.red).IsNClique 3 {z, x, y} := by
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨hzx, hzy, hxy⟩
  exact hnoRed ⟨{z, x, y}, htri⟩

theorem redNeighborFinset_inter_disjoint_of_red_adj_of_no_red_triangle
    {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V)
    (hnoRed : ¬ HasRedClique C 3)
    {x z : V}
    (hxz : x ∈ redNeighborFinset C z)
    (A : Finset V) :
    Disjoint (redNeighborFinset C x ∩ A) (redNeighborFinset C z ∩ A) := by
  exact (redNeighborFinset_disjoint_of_red_adj_of_no_red_triangle
    C hnoRed hxz).mono
      (by intro y hy; exact (Finset.mem_inter.mp hy).1)
      (by intro y hy; exact (Finset.mem_inter.mp hy).1)

theorem red_or_blue_neighborFinset_large {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V) (m n : Nat) (hcard : Fintype.card V = m + n) :
    m ≤ (redNeighborFinset C v).card ∨ n ≤ (blueNeighborFinset C v).card := by
  classical
  have hsum := card_red_add_blue_neighborFinset C v
  rw [hcard] at hsum
  by_cases hm : m ≤ (redNeighborFinset C v).card
  · exact Or.inl hm
  · right
    have hlt : (redNeighborFinset C v).card < m := Nat.lt_of_not_ge hm
    omega

theorem colorGraph_pullback_map_le {V : Type u} {W : Type v} {Color : Type w}
    (C : CompleteEdgeColoring W Color) (f : V ↪ W) (color : Color) :
    (colorGraph (C.pullback f) color).map f ≤ colorGraph C color := by
  intro x y hxy
  rw [SimpleGraph.map_adj] at hxy
  rcases hxy with ⟨u, v, huv, rfl, rfl⟩
  rw [colorGraph, SimpleGraph.EdgeLabeling.labelGraph_adj] at huv ⊢
  rcases huv with ⟨huv, hcolor⟩
  refine ⟨(SimpleGraph.top_adj (f u) (f v)).2 ?_, ?_⟩
  · exact fun h => huv.ne (f.injective h)
  · convert hcolor
    rfl

theorem monochromaticClique_map_pullback {V : Type u} {W : Type v} {Color : Type w}
    (C : CompleteEdgeColoring W Color) (f : V ↪ W) (color : Color)
    {n : Nat} {s : Finset V}
    (h : MonochromaticClique (C.pullback f) color n s) :
    MonochromaticClique C color n (s.map f) :=
  (SimpleGraph.IsNClique.map h (f := f)).mono (colorGraph_pullback_map_le C f color)

theorem hasMonochromaticClique_map_pullback {V : Type u} {W : Type v} {Color : Type w}
    (C : CompleteEdgeColoring W Color) (f : V ↪ W) (color : Color) {n : Nat}
    (h : HasMonochromaticClique (C.pullback f) color n) :
    HasMonochromaticClique C color n := by
  rcases h with ⟨s, hs⟩
  exact ⟨s.map f, monochromaticClique_map_pullback C f color hs⟩

theorem not_hasMonochromaticClique_pullback_of_not_hasMonochromaticClique
    {V : Type u} {W : Type v} {Color : Type w}
    (C : CompleteEdgeColoring W Color) (f : V ↪ W) (color : Color) {n : Nat}
    (hno : ¬ HasMonochromaticClique C color n) :
    ¬ HasMonochromaticClique (C.pullback f) color n := by
  intro h
  exact hno (hasMonochromaticClique_map_pullback C f color h)

theorem not_hasRedClique_pullback_of_not_hasRedClique
    {V : Type u} {W : Type v} (C : TwoColoring W) (f : V ↪ W) {n : Nat}
    (hnoRed : ¬ HasRedClique C n) :
    ¬ HasRedClique (C.pullback f) n :=
  not_hasMonochromaticClique_pullback_of_not_hasMonochromaticClique
    C f TwoColor.red hnoRed

theorem not_hasBlueClique_pullback_of_not_hasBlueClique
    {V : Type u} {W : Type v} (C : TwoColoring W) (f : V ↪ W) {n : Nat}
    (hnoBlue : ¬ HasBlueClique C n) :
    ¬ HasBlueClique (C.pullback f) n :=
  not_hasMonochromaticClique_pullback_of_not_hasMonochromaticClique
    C f TwoColor.blue hnoBlue

theorem hasRedClique_succ_of_pullback_redClique_of_range_subset_redNeighbor
    {V : Type u} {W : Type v} [Fintype W] [DecidableEq W]
    (C : TwoColoring W) (f : V ↪ W) (v : W) {n : Nat}
    (hrange : Set.range f ⊆ (redNeighborFinset C v : Set W))
    (h : HasRedClique (C.pullback f) n) :
    HasRedClique C (n + 1) := by
  rcases h with ⟨s, hs⟩
  refine ⟨insert v (s.map f), ?_⟩
  refine monochromaticClique_insert_of_subset_colorNeighbor
    (monochromaticClique_map_pullback C f TwoColor.red hs) ?_
  intro w hw
  rw [Finset.mem_coe, Finset.mem_map] at hw
  rcases hw with ⟨x, _hx, rfl⟩
  have hx : f x ∈ redNeighborFinset C v := hrange ⟨x, rfl⟩
  simpa using hx

theorem hasBlueClique_succ_of_pullback_blueClique_of_range_subset_blueNeighbor
    {V : Type u} {W : Type v} [Fintype W] [DecidableEq W]
    (C : TwoColoring W) (f : V ↪ W) (v : W) {n : Nat}
    (hrange : Set.range f ⊆ (blueNeighborFinset C v : Set W))
    (h : HasBlueClique (C.pullback f) n) :
    HasBlueClique C (n + 1) := by
  rcases h with ⟨s, hs⟩
  refine ⟨insert v (s.map f), ?_⟩
  refine monochromaticClique_insert_of_subset_colorNeighbor
    (monochromaticClique_map_pullback C f TwoColor.blue hs) ?_
  intro w hw
  rw [Finset.mem_coe, Finset.mem_map] at hw
  rcases hw with ⟨x, _hx, rfl⟩
  have hx : f x ∈ blueNeighborFinset C v := hrange ⟨x, rfl⟩
  simpa using hx

theorem not_hasBlueClique_succ_pullback_of_range_subset_blueNeighbor_of_not_hasBlueClique
    {V : Type u} {W : Type v} [Fintype W] [DecidableEq W]
    (C : TwoColoring W) (f : V ↪ W) (v : W) {n : Nat}
    (hrange : Set.range f ⊆ (blueNeighborFinset C v : Set W))
    (hnoBlue : ¬ HasBlueClique C (n + 1)) :
    ¬ HasBlueClique (C.pullback f) n := by
  intro h
  exact hnoBlue
    (hasBlueClique_succ_of_pullback_blueClique_of_range_subset_blueNeighbor
      C f v hrange h)

def RamseyProperty (n redSize blueSize : Nat) : Prop :=
  ∀ C : TwoColoring (Fin n), HasRedClique C redSize ∨ HasBlueClique C blueSize

theorem ramseyProperty_swap (n r s : Nat) :
    RamseyProperty n r s → RamseyProperty n s r := by
  intro h C
  rcases h (swapColoring C) with hred | hblue
  · right
    exact (hasRedClique_swapColoring_iff C r).mp hred
  · left
    exact (hasBlueClique_swapColoring_iff C s).mp hblue

theorem ramseyProperty_comm (n r s : Nat) :
    RamseyProperty n r s ↔ RamseyProperty n s r :=
  ⟨ramseyProperty_swap n r s, ramseyProperty_swap n s r⟩

theorem ramseyProperty_mono_cliqueSizes {n redSmall redLarge blueSmall blueLarge : Nat}
    (hred : redSmall ≤ redLarge) (hblue : blueSmall ≤ blueLarge)
    (h : RamseyProperty n redLarge blueLarge) :
    RamseyProperty n redSmall blueSmall := by
  intro C
  rcases h C with hRed | hBlue
  · exact Or.inl (hasRedClique_mono_size hred hRed)
  · exact Or.inr (hasBlueClique_mono_size hblue hBlue)

theorem not_ramseyProperty_zero_of_pos {r s : Nat} (hr : 0 < r) (hs : 0 < s) :
    ¬ RamseyProperty 0 r s := by
  intro h
  let C : TwoColoring (Fin 0) := fun _ => TwoColor.red
  rcases h C with hred | hblue
  · exact not_hasMonochromaticClique_fin_zero_of_pos C TwoColor.red hr hred
  · exact not_hasMonochromaticClique_fin_zero_of_pos C TwoColor.blue hs hblue

theorem ramseyProperty_of_large_redNeighbor {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V) {m r s : Nat}
    (hlarge : m ≤ (redNeighborFinset C v).card)
    (hRamsey : RamseyProperty m r s) :
    HasRedClique C (r + 1) ∨ HasBlueClique C s := by
  classical
  rcases Function.Embedding.exists_of_card_le_finset
      (α := Fin m) (s := redNeighborFinset C v) (by simpa using hlarge) with
    ⟨f, hf⟩
  rcases hRamsey (C.pullback f) with hred | hblue
  · exact Or.inl
      (hasRedClique_succ_of_pullback_redClique_of_range_subset_redNeighbor C f v hf hred)
  · exact Or.inr (hasMonochromaticClique_map_pullback C f TwoColor.blue hblue)

theorem ramseyProperty_of_large_blueNeighbor {V : Type u} [Fintype V] [DecidableEq V]
    (C : TwoColoring V) (v : V) {m r s : Nat}
    (hlarge : m ≤ (blueNeighborFinset C v).card)
    (hRamsey : RamseyProperty m r s) :
    HasRedClique C r ∨ HasBlueClique C (s + 1) := by
  classical
  rcases Function.Embedding.exists_of_card_le_finset
      (α := Fin m) (s := blueNeighborFinset C v) (by simpa using hlarge) with
    ⟨f, hf⟩
  rcases hRamsey (C.pullback f) with hred | hblue
  · exact Or.inl (hasMonochromaticClique_map_pullback C f TwoColor.red hred)
  · exact Or.inr
      (hasBlueClique_succ_of_pullback_blueClique_of_range_subset_blueNeighbor C f v hf hblue)

theorem ramseyProperty_recursive (m n r s : Nat)
    (hpos : 0 < m + n)
    (hred : RamseyProperty m r (s + 1))
    (hblue : RamseyProperty n (r + 1) s) :
    RamseyProperty (m + n) (r + 1) (s + 1) := by
  intro C
  let v : Fin (m + n) := ⟨0, hpos⟩
  rcases red_or_blue_neighborFinset_large C v m n (by simp) with hlargeRed | hlargeBlue
  · exact ramseyProperty_of_large_redNeighbor C v hlargeRed hred
  · exact ramseyProperty_of_large_blueNeighbor C v hlargeBlue hblue

theorem ramseyProperty_recursive_even (m n r s : Nat)
    (hmpos : 0 < m) (hnpos : 0 < n)
    (hmEven : Even m) (hnEven : Even n)
    (hred : RamseyProperty m r (s + 1))
    (hblue : RamseyProperty n (r + 1) s) :
    RamseyProperty (m + n - 1) (r + 1) (s + 1) := by
  intro C
  classical
  by_cases hredLarge : ∃ v : Fin (m + n - 1), m ≤ (redNeighborFinset C v).card
  · rcases hredLarge with ⟨v, hv⟩
    exact ramseyProperty_of_large_redNeighbor C v hv hred
  · have hredLe : ∀ v : Fin (m + n - 1), (redNeighborFinset C v).card ≤ m - 1 := by
      intro v
      have hv : ¬ m ≤ (redNeighborFinset C v).card := by
        intro hv
        exact hredLarge ⟨v, hv⟩
      omega
    by_cases hblueLarge : ∃ v : Fin (m + n - 1), n ≤ (blueNeighborFinset C v).card
    · rcases hblueLarge with ⟨v, hv⟩
      exact ramseyProperty_of_large_blueNeighbor C v hv hblue
    · have hblueLe : ∀ v : Fin (m + n - 1), (blueNeighborFinset C v).card ≤ n - 1 := by
        intro v
        have hv : ¬ n ≤ (blueNeighborFinset C v).card := by
          intro hv
          exact hblueLarge ⟨v, hv⟩
        omega
      have hredEq : ∀ v : Fin (m + n - 1), (redNeighborFinset C v).card = m - 1 := by
        intro v
        have hsumRaw :
            (redNeighborFinset C v).card + (blueNeighborFinset C v).card =
              m + n - 1 - 1 := by
          simpa using card_red_add_blue_neighborFinset C v
        have hsum :
            (redNeighborFinset C v).card + (blueNeighborFinset C v).card =
              m + n - 2 := by
          omega
        have hrle := hredLe v
        have hble := hblueLe v
        omega
      have hdeg : ∀ v : Fin (m + n - 1), (colorGraph C TwoColor.red).degree v = m - 1 := by
        intro v
        exact (redNeighborFinset_card_eq_degree C v).symm.trans (hredEq v)
      have hsumdeg : ∑ v : Fin (m + n - 1), (colorGraph C TwoColor.red).degree v =
          (m + n - 1) * (m - 1) := by
        simp [hdeg]
      have hhand := (colorGraph C TwoColor.red).sum_degrees_eq_twice_card_edges
      rw [hsumdeg] at hhand
      have hmOdd : Odd (m - 1) := by
        rw [Nat.odd_sub' (by omega : 1 ≤ m)]
        exact ⟨fun _ => hmEven, fun _ => by decide⟩
      have hmnEven : Even (m + n) := hmEven.add hnEven
      have hmnOdd : Odd (m + n - 1) := by
        rw [Nat.odd_sub' (by omega : 1 ≤ m + n)]
        exact ⟨fun _ => hmnEven, fun _ => by decide⟩
      have hOdd : Odd ((m + n - 1) * (m - 1)) := Odd.mul hmnOdd hmOdd
      have hEven : Even ((m + n - 1) * (m - 1)) := by
        rw [hhand]
        exact even_two_mul (colorGraph C TwoColor.red).edgeFinset.card
      exact False.elim (Nat.not_even_iff_odd.2 hOdd hEven)

theorem ramseyProperty_mono_vertices {n m redSize blueSize : Nat} (hmn : n ≤ m)
    (h : RamseyProperty n redSize blueSize) : RamseyProperty m redSize blueSize := by
  intro C
  let f : Fin n ↪ Fin m := Fin.castLEEmb hmn
  rcases h (C.pullback f) with hred | hblue
  · left
    rcases hred with ⟨s, hs⟩
    exact ⟨s.map f, monochromaticClique_map_pullback C f TwoColor.red hs⟩
  · right
    rcases hblue with ⟨s, hs⟩
    exact ⟨s.map f, monochromaticClique_map_pullback C f TwoColor.blue hs⟩

theorem not_ramseyProperty_of_le_vertices {n m redSize blueSize : Nat} (hmn : m ≤ n)
    (hnot : ¬ RamseyProperty n redSize blueSize) :
    ¬ RamseyProperty m redSize blueSize := by
  intro h
  exact hnot (ramseyProperty_mono_vertices hmn h)

end FiniteRamsey
