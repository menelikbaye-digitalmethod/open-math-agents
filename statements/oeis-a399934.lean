import Mathlib

/-!
# OEIS A399934: Six times the maximum area of the convex hull of a polyhex with n cells.

Source: https://oeis.org/A399934

Conjecture (S. Kurz, 2008): the maximum area is at most floor(n^2 + 14*n/3 + 1)/6,
i.e. a(n) <= floor(n^2 + 14*n/3 + 1).
-/

namespace OMA.S_oeis_a399934

def a (n : ℕ) : ℕ := (3 * n ^ 2 + 14 * n + 3) / 3 - (if n % 3 = 0 then 1 else 0)

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≤ (3 * n ^ 2 + 14 * n + 3) / 3 := by
  sorry

end OMA.S_oeis_a399934
