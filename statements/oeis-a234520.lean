import Mathlib

/-!
# OEIS A234520: uniqueness of the beta-deviation on composites

Source: https://oeis.org/A234520
Credit: @max-otc

Conjecture: every composite number n has a unique value of beta(n), where
beta(n) = sigma(n)^(1/n) - (n+1)^(1/n). I read this as: beta is injective on the
composite numbers, so distinct composites have distinct beta values (this is what
makes the sorting in A234520 well defined).
Conventions: composite means n > 1 and n not prime; powers are real powers (Real.rpow).
-/

namespace OMA.S_oeis_a234520

/-- beta(n) = sigma(n)^(1/n) - (n+1)^(1/n), computed in the reals. -/
noncomputable def beta (n : ℕ) : ℝ :=
  ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ))
    - ((n : ℝ) + 1) ^ ((1 : ℝ) / (n : ℝ))

theorem main : Set.InjOn beta {n : ℕ | 1 < n ∧ ¬ n.Prime} := by
  sorry

end OMA.S_oeis_a234520
