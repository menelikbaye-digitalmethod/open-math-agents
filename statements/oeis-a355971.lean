import Mathlib

/-!
# OEIS A355971: numerator of the cross-ratio of four consecutive primes

Source: https://oeis.org/A355971
Credit: Sudharsan Rajendiran

A355971 (offset 1): `a(n)` is the numerator of the cross-ratio
`((p_n - p_(n+2)) / (p_n - p_(n+3))) * ((p_(n+1) - p_(n+3)) / (p_(n+1) - p_(n+2)))`,
where `p_n = prime(n)` is the n-th prime. The OEIS entry conjectures that every integer `≥ 2`
occurs at least once in the sequence.

Conventions: `p n = Nat.nth Nat.Prime (n - 1)` is the n-th prime for `n ≥ 1` (so `p 1 = 2`); the
cross-ratio is computed in `ℚ` and `a n` is its numerator (`Rat.num`, an integer, in lowest terms).
The conjecture is `∀ m : ℤ, 2 ≤ m → ∃ n ≥ 1, a n = m`.
-/

namespace OMA.S_oeis_a355971

/-- The n-th prime for `n ≥ 1` (`p 1 = 2`). -/
noncomputable def p (n : ℕ) : ℚ :=
  (Nat.nth Nat.Prime (n - 1) : ℚ)

/-- The cross-ratio of the primes `p n, p (n+1), p (n+2), p (n+3)`. -/
noncomputable def cr (n : ℕ) : ℚ :=
  ((p n - p (n + 2)) / (p n - p (n + 3))) * ((p (n + 1) - p (n + 3)) / (p (n + 1) - p (n + 2)))

/-- A355971(n): the numerator of the cross-ratio, for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℤ :=
  (cr n).num

theorem main : ∀ m : ℤ, 2 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a355971
