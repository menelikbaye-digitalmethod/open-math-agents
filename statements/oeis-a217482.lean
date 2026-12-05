import Mathlib

/-!
# OEIS A217482: No tetrahedral number T > 84 has (3/2) T + 2 a power of 2

Source: https://oeis.org/A217482
Credit: Sudharsan Rajendiran

A217482 (quarter-square tetrahedrals) is `a(n) = k(k-1)(k-2)/6` with `k = A002620(n)`; the entry
observes that `(3/2) a(n) + 2` is a power of 2 up to `n = 6` (giving 2, 2, 2, 2, 8, 32, 128) and
states the conjecture: there are no other tetrahedral numbers (`Tetra_n = A000292`) `> 84` such
that `(3/2) Tetra_n + 2` is a power of 2 (checked to at least `1.41 * 10^1505` by Charles R
Greathouse IV, Nov 2010).

Conventions: the tetrahedral numbers are `Tetra_n = n(n+1)(n+2)/6` (A000292), an exact division
in `ℕ`; `(3/2) Tetra_n + 2` is computed in `ℚ`, and a power of 2 means `2^j` with `j : ℕ`.
-/

namespace OMA.S_oeis_a217482

/-- The tetrahedral number `n(n+1)(n+2)/6` (A000292). -/
def tetra (n : ℕ) : ℕ := n * (n + 1) * (n + 2) / 6

theorem main : ∀ n : ℕ, 84 < tetra n → ∀ j : ℕ, (3 / 2 : ℚ) * tetra n + 2 ≠ 2 ^ j := by
  sorry

end OMA.S_oeis_a217482
