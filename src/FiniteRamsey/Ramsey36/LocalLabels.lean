import FiniteRamsey.Bounds

/-!
# Ramsey R(3,6): local labels

Canonical local label data for the normalized local model used in the
certified `R(3,6)=18` proof.
-/

namespace FiniteRamsey

/-!
The red neighborhood of the chosen center has labels `0,1,2,3,4`; the missing
pair matching is normalized to `{0,1}` and `{2,3}`. The first four
blue-neighborhood vertices are the cross-one singleton vertices at `0,1,2,3`;
the remaining eight are the realized cross-two pair labels.
-/

def ramseyThreeSixLocalLabel (i : Fin 12) : Finset (Fin 5) :=
  match i.val with
  | 0 => {0}
  | 1 => {1}
  | 2 => {2}
  | 3 => {3}
  | 4 => {0, 2}
  | 5 => {0, 3}
  | 6 => {0, 4}
  | 7 => {1, 2}
  | 8 => {1, 3}
  | 9 => {1, 4}
  | 10 => {2, 4}
  | _ => {3, 4}

def ramseyThreeSixLocalTargetDegree (i : Fin 12) : Nat :=
  if i.val < 4 then 4 else 3

theorem ramseyThreeSixLocalTargetDegree_eq_five_sub_label_card
    (i : Fin 12) :
    ramseyThreeSixLocalTargetDegree i =
      5 - (ramseyThreeSixLocalLabel i).card := by
  native_decide +revert

theorem ramseyThreeSixLocalLabel_eq_iff (i j : Fin 12) :
    ramseyThreeSixLocalLabel i = ramseyThreeSixLocalLabel j ↔ i = j := by
  native_decide +revert

theorem ramseyThreeSixLocalLabel_injective :
    Function.Injective ramseyThreeSixLocalLabel := by
  intro i j hij
  exact (ramseyThreeSixLocalLabel_eq_iff i j).1 hij

theorem ramseyThreeSixLocalLabel_card_eq_one_iff (i : Fin 12) :
    (ramseyThreeSixLocalLabel i).card = 1 ↔ i.val < 4 := by
  native_decide +revert

theorem ramseyThreeSixLocalLabel_card_eq_two_iff (i : Fin 12) :
    (ramseyThreeSixLocalLabel i).card = 2 ↔ 4 ≤ i.val := by
  native_decide +revert

theorem ramseyThreeSixLocalLabel_card_eq_one_or_two (i : Fin 12) :
    (ramseyThreeSixLocalLabel i).card = 1 ∨
      (ramseyThreeSixLocalLabel i).card = 2 := by
  native_decide +revert

theorem exists_ramseyThreeSixLocalLabel_eq_singleton_iff
    (p : Finset (Fin 5)) :
    (∃ i : Fin 12,
      (ramseyThreeSixLocalLabel i).card = 1 ∧
        ramseyThreeSixLocalLabel i = p) ↔
      p.card = 1 ∧ p ≠ ({4} : Finset (Fin 5)) := by
  native_decide +revert

theorem exists_ramseyThreeSixLocalLabel_eq_pair_iff
    (p : Finset (Fin 5)) :
    (∃ i : Fin 12,
      (ramseyThreeSixLocalLabel i).card = 2 ∧
        ramseyThreeSixLocalLabel i = p) ↔
      p.card = 2 ∧
        p ≠ ({0, 1} : Finset (Fin 5)) ∧
          p ≠ ({2, 3} : Finset (Fin 5)) := by
  native_decide +revert

namespace Ramsey36

abbrev localLabel : Fin 12 → Finset (Fin 5) :=
  ramseyThreeSixLocalLabel

abbrev localTargetDegree : Fin 12 → Nat :=
  ramseyThreeSixLocalTargetDegree

theorem localLabel_injective :
    Function.Injective localLabel :=
  ramseyThreeSixLocalLabel_injective

theorem localLabel_eq_iff (i j : Fin 12) :
    localLabel i = localLabel j ↔ i = j :=
  ramseyThreeSixLocalLabel_eq_iff i j

theorem localLabel_card_eq_one_or_two (i : Fin 12) :
    (localLabel i).card = 1 ∨ (localLabel i).card = 2 :=
  ramseyThreeSixLocalLabel_card_eq_one_or_two i

theorem localLabel_card_eq_one_iff (i : Fin 12) :
    (localLabel i).card = 1 ↔ i.val < 4 :=
  ramseyThreeSixLocalLabel_card_eq_one_iff i

theorem localLabel_card_eq_two_iff (i : Fin 12) :
    (localLabel i).card = 2 ↔ 4 ≤ i.val :=
  ramseyThreeSixLocalLabel_card_eq_two_iff i

theorem localTargetDegree_eq_five_sub_label_card (i : Fin 12) :
    localTargetDegree i = 5 - (localLabel i).card :=
  ramseyThreeSixLocalTargetDegree_eq_five_sub_label_card i

end Ramsey36
end FiniteRamsey
