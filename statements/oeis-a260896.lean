import Mathlib

/-!
# A260896: m with m*k^2 and 2*m*h^2 both strictly between 2n^2 and 2(n+1)^2

Source: https://oeis.org/A260896
-- Credit: @julianibarz

Statement:
a(n) gives the number of integers m such that there exist k and h with
2n^2 < m*k^2 < 2(n+1)^2 and 2n^2 < 2*m*h^2 < 2(n+1)^2.
Conjecture: a(n) > 0 for all n > 14.

Conventions:
- Offset 0 (OEIS %O 0,7); a(0) = 0, a(14) = 0.
- Since 2n^2 is nonnegative and both products must exceed it, m*k^2 > 0, so m
  is a positive integer and k, h may be taken nonnegative (only k^2, h^2 matter).
  Hence we count natural numbers m, k, h.
- The search ranges are exact consequences of the inequalities, not restrictions:
  m*k^2 < 2(n+1)^2 with k at least 1 forces m < 2(n+1)^2; with m at least 1,
  k^2 < 2(n+1)^2 < (2(n+1))^2 forces k < 2(n+1); and 2*m*h^2 < 2(n+1)^2 forces
  h^2 < (n+1)^2, i.e. h < n+2 holds. Values m = 0, k = 0 or h = 0 never satisfy
  the strict lower bound, so including 0 in the ranges is harmless.
-/

namespace OMA.S_oeis_a260896

/-- A260896(n): the number of m such that some k gives 2n^2 < m k^2 < 2(n+1)^2
and some h gives 2n^2 < 2 m h^2 < 2(n+1)^2. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (2 * (n + 1) ^ 2)).filter fun m =>
    (∃ k ∈ Finset.range (2 * (n + 1)), 2 * n ^ 2 < m * k ^ 2 ∧ m * k ^ 2 < 2 * (n + 1) ^ 2) ∧
    (∃ h ∈ Finset.range (n + 2), 2 * n ^ 2 < 2 * m * h ^ 2 ∧ 2 * m * h ^ 2 < 2 * (n + 1) ^ 2)).card

theorem main : ∀ n : ℕ, 14 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a260896
