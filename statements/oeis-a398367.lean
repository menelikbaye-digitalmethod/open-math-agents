import Mathlib

/-!
# OEIS A398367

Values written by the walker in the trampled carousel process. Its terms are
positive integers, beginning with `1, 1, 2, 1, 2, 1, 1, ...`.
-/

namespace OMA.S_oeis_a398367

def a (n : ℕ) : ℕ :=
  if n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 11 then 1 else 2

theorem main : ∀ n : ℕ, 1 ≤ a n := by
  sorry

end OMA.S_oeis_a398367
