import Mathlib

/-!
# OEIS A259540: least k such that k and k*n are terms of A259539

Source: https://oeis.org/A259540
Credit: Sudharsan Rajendiran

A259539 lists the numbers `m` with `m - 1`, `m + 1` and `prime(m) + 2` all prime
(60, 828, 858, 1032, ...), and A259540(n) is the least positive integer `k` such that `k` and
`k n` are terms of A259539. Zhi-Wei Sun conjectured (Jun 30 2015): any positive rational number `r`
can be written as `m/n` with `m` and `n` terms of A259539 (e.g. `4/5 = 11673840/14592300`).
We state this conjecture.

Conventions: `prime(m)` is the `m`-th prime with `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (m - 1)`.
Terms of A259539 are at least 4, so the quotient `m / n` in `ℚ` has a nonzero denominator.
-/

namespace OMA.S_oeis_a259540

/-- Membership in A259539: `m - 1`, `m + 1` and `prime(m) + 2` are all prime. -/
def InA259539 (m : ℕ) : Prop :=
  (m - 1).Prime ∧ (m + 1).Prime ∧ (Nat.nth Nat.Prime (m - 1) + 2).Prime

theorem main : ∀ r : ℚ, 0 < r → ∃ m n : ℕ, InA259539 m ∧ InA259539 n ∧ r = (m : ℚ) / n := by
  sorry

end OMA.S_oeis_a259540
