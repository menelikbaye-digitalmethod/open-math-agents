import Mathlib

/-!
# A254595: representations as x(x+1) + y(3y+1)/2 + z(3z-1)/2

Source: https://oeis.org/A254595
Credit: @jarrettbranch

A254595 is the least positive integer `m` such that `m` can be written as
`x*(x+1) + y*(3*y+1)/2 + z*(3*z-1)/2` in exactly `n` ways, where `x, y, z` are nonnegative
integers: `1, 2, 9, 7, 14, 37, 64, ...` (offset 1). The entry records Zhi-Wei Sun's conjecture:
*(i) a(n) exists for any n > 0. Moreover, n^2 is the main term of a(n) as n tends to the
infinity.*

Conventions:
* A way of writing `m` is a triple `(x, y, z)` of natural numbers with
  `x(x+1) + y(3y+1)/2 + z(3z-1)/2 = m`. The divisions are exact.
* `main` states the existence claim of part (i). The second sentence ("`n^2` is the main term") is
  an imprecise asymptotic remark and is not stated.
-/

namespace OMA.S_oeis_a254595

/-- The number of ways of writing `m` as `x(x+1) + y(3y+1)/2 + z(3z-1)/2` with `x, y, z ≥ 0`. -/
noncomputable def ways (m : ℕ) : ℕ :=
  {t : ℕ × ℕ × ℕ | t.1 * (t.1 + 1) + t.2.1 * (3 * t.2.1 + 1) / 2 + t.2.2 * (3 * t.2.2 - 1) / 2 = m}.ncard

/-- Sun's conjecture (i) (OEIS A254595): for every `n > 0` some positive integer has exactly `n`
such representations. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ ways m = n := by
  sorry

end OMA.S_oeis_a254595
