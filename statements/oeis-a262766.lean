import Mathlib

/-!
# A262766: positivity of a(n)

Source: https://oeis.org/A262766

Credit: @max-otc

The claim: a(n) > 0 for all n > 0, where a(n) is the number of positive integers z such that
n - phi(z^2) = x^2 + y^2 for some integers x, y with x*y*z even, and phi(k^2) < n for all 0 < k < z.
Offset is 1, and the theorem ranges over n ≥ 1.
The comment says this follows from the conjecture in A262747; the stated claim is its consequence a(n) > 0.
-/

namespace OMA.S_oeis_a262766

/-- a n counts positive integers z with phi(k^2) < n for all 0 < k < z, and integers x, y
with x*y*z even and n - phi(z^2) = x^2 + y^2. -/
noncomputable def a (n : ℕ) : ℕ :=
  {z : ℕ | 0 < z ∧ (∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n) ∧
    ∃ x y : ℤ, (n : ℤ) - (Nat.totient (z ^ 2) : ℤ) = x ^ 2 + y ^ 2 ∧ Even (x * y * (z : ℤ))}.ncard

theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a262766
