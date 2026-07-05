import FiniteRamsey.SmallExamples
import FiniteRamsey.Ramsey36.Exact

/-!
# Small exact Ramsey numbers

Public theorem surface for the first exact finite Ramsey numbers in this
project: the triangle row through `R(3,6)` together with `R(4,4)`.
-/

namespace FiniteRamsey

namespace SmallExact

theorem number_three_three : ramseyNumber 3 3 = 6 :=
  ramseyNumber_three_three

theorem number_three_four : ramseyNumber 3 4 = 9 :=
  ramseyNumber_three_four

theorem number_three_five : ramseyNumber 3 5 = 14 :=
  ramseyNumber_three_five

theorem number_three_six : ramseyNumber 3 6 = 18 :=
  ramseyNumber_three_six

theorem number_four_four : ramseyNumber 4 4 = 18 :=
  ramseyNumber_four_four

theorem triangle_row_through_six :
    ramseyNumber 3 3 = 6 ∧
      ramseyNumber 3 4 = 9 ∧
        ramseyNumber 3 5 = 14 ∧
          ramseyNumber 3 6 = 18 := by
  exact ⟨number_three_three, number_three_four, number_three_five, number_three_six⟩

theorem first_five_suite :
    ramseyNumber 3 3 = 6 ∧
      ramseyNumber 3 4 = 9 ∧
        ramseyNumber 3 5 = 14 ∧
          ramseyNumber 3 6 = 18 ∧
            ramseyNumber 4 4 = 18 := by
  exact
    ⟨number_three_three, number_three_four, number_three_five, number_three_six,
      number_four_four⟩

end SmallExact

end FiniteRamsey
