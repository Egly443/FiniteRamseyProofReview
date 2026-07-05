import FiniteRamsey.Ramsey36.GlobalNeighborhoods

/-!
# Ramsey R(3,6): normalization

API aliases for the red-neighborhood normalization used before constructing the
blue label embedding.
-/

namespace FiniteRamsey
namespace Ramsey36

theorem existsRedMapNormalizingMissingPairs
    (C : TwoColoring (Fin 18)) (v : Fin 18)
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

end Ramsey36
end FiniteRamsey
