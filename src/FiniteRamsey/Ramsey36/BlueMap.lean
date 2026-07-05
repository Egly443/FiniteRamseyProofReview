import FiniteRamsey.Ramsey36.Normalization

/-!
# Ramsey R(3,6): blue-map construction

API aliases for choosing the twelve blue-neighborhood vertices realizing the
canonical local labels.
-/

namespace FiniteRamsey
namespace Ramsey36

theorem existsBlueMapOfRedMapNormalizes
    (C : TwoColoring (Fin 18)) (v : Fin 18)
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
            a ∈ localLabel i :=
  exists_blueMap_labels_of_redMap_normalizes_fin_eighteen
    C v redMap hnoRed hnoBlue hRedRange hmissing

theorem existsGlobalBlueMapLabels
    (C : TwoColoring (Fin 18))
    (hnoRed : ¬ HasRedClique C 3)
    (hnoBlue : ¬ HasBlueClique C 6) :
    ∃ v : Fin 18, ∃ redMap : Fin 5 ↪ Fin 18, ∃ blueMap : Fin 12 ↪ Fin 18,
      (∀ a : Fin 5, redMap a ∈ redNeighborFinset C v) ∧
      (∀ i : Fin 12, blueMap i ∈ blueNeighborFinset C v) ∧
      (∀ i : Fin 12, ∀ a : Fin 5,
        redMap a ∈ redNeighborFinset C (blueMap i) ↔
          a ∈ localLabel i) :=
  exists_globalBlueMap_labels_fin_eighteen C hnoRed hnoBlue

end Ramsey36
end FiniteRamsey
