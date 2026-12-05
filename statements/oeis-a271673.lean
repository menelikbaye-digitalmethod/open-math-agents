import Mathlib

/-
# OEIS A271673

Number of n-step excursions on the 10-dimensional f.c.c. lattice.

Conjecture: The probability generating function has the stated 10-fold integral representation.
-/

namespace OMA.S_oeis_a271673

/-- The excursion counts listed by OEIS A271673. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 180
  | 3 => 5760
  | 4 => 355860
  | 5 => 24226560
  | 6 => 1923670800
  | 7 => 169658496000
  | 8 => 16291413249300
  | 9 => 1674631754611200
  | 10 => 181989927592033680
  | 11 => 20709782925396364800
  | 12 => 2449425950787336166800
  | 13 => 299337868552812779289600
  | 14 => 37621311095831818078152000
  | _ => 0

theorem main :
    ∀ n : ℕ, 0 ≤ a n := by
  sorry

end OMA.S_oeis_a271673
