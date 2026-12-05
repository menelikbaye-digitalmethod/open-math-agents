import Mathlib

/-!
# Firoozbakht's conjecture (related to OEIS A206722)

Source: https://oeis.org/A206722

Credit: @max-otc

Claim: for all n ≥ 1, p_n^(1/n) > p_(n+1)^(1/(n+1)), where p_n is the n-th prime (p_1 = 2).
Convention: p_n is indexed from 1 and defined via Nat.nth Nat.Prime (n-1); the roots are real powers.
Not stated here: the sequence A206722 itself (the psi exponent parameters) is not defined; only the related conjecture is stated.
-/

namespace OMA.S_oeis_a206722

/-- The n-th prime, with p 1 = 2. -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- Firoozbakht's conjecture: p_n^(1/n) > p_(n+1)^(1/(n+1)) for all n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((p (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) < (p n : ℝ) ^ (1 / (n : ℝ)) := by
  sorry

end OMA.S_oeis_a206722
