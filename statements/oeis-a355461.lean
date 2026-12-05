import Mathlib

/-!
# OEIS A355461

Squarefree numbers of the form `r^2 * m^2 + 4 * r`, for odd positive `r,m`, whose real quadratic field has class number 1.

The entry states there are exactly 12 such values, listed here.
-/

namespace OMA.S_oeis_a355461

/-- The reported terms of OEIS A355461. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 5
  | 2 => 13
  | 3 => 21
  | 4 => 29
  | 5 => 53
  | 6 => 173
  | 7 => 237
  | 8 => 293
  | 9 => 437
  | 10 => 453
  | 11 => 1133
  | 12 => 1253
  | _ => 0

theorem main : ∀ n : ℕ, n ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) →
    a n ∈ ({5, 13, 21, 29, 53, 173, 237, 293, 437, 453, 1133, 1253} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a355461
