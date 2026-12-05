import OMAStatements.S_mo_85023
import Mathlib

/-!
# MO 85023: the bound fails at x = 0 (the claim is false)

Statement. For a natural number n > 0, let kummerNeg(n, b, x) be the terminating series
1F1(-n; b; x) = Sum_{k=0..n} (-n)_k / (b)_k * x^k / k!. The claim is that for every n > 0, every
b > 0 and every real x, kummerNeg(n, b, x) <= Gamma(b) (1 + |x|)^n.

The claim is false. Counterexample: n = 1, b = 3/2, x = 0.

1. The series for n = 1 has terms k = 0 and k = 1. The k = 0 term is 1, and the k = 1 term carries
   the factor x = 0. So kummerNeg(1, b, 0) = 1.
2. Gamma(3/2) = (1/2) Gamma(1/2) = sqrt(pi) / 2, using Gamma(s + 1) = s Gamma(s) and
   Gamma(1/2) = sqrt(pi).
3. At x = 0 the bound reads 1 <= Gamma(3/2) (1 + 0)^1 = sqrt(pi) / 2. This means sqrt(pi) >= 2,
   which means pi >= 4.
4. But pi < 4. So the bound fails for n = 1, b = 3/2, x = 0.
-/

namespace OMA.S_mo_85023

/-- Step 1: for n = 1 and x = 0 the Kummer series equals 1 for every b. Only the k = 0 term survives,
since the k = 1 term is multiplied by x = 0. -/
lemma kummerNeg_one_zero (b : ℝ) : kummerNeg 1 b 0 = 1 := by
  norm_num [kummerNeg, Finset.sum_range_succ]

/-- Step 2: Gamma(3/2) = sqrt(pi) / 2, from Gamma(1/2 + 1) = (1/2) Gamma(1/2) and Gamma(1/2) = sqrt(pi). -/
lemma gamma_three_halves : Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi / 2 := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

end OMA.S_mo_85023

open OMA.S_mo_85023 in
/-- Steps 3 and 4: the bound at x = 0 would force sqrt(pi) >= 2, contradicting pi < 4. -/
theorem OMA.solution : type_of% @OMA.S_mo_85023.main := by
  intro h
  -- Apply the claim with n = 1 (0 < 1), b = 3/2 = 1/2 + 1 (0 < b) and x = 0.
  have bad := h 1 (1/2+1) 0 (by decide) (by norm_num)
  -- Replace the series by 1 (step 1) and Gamma(3/2) by sqrt(pi)/2 (step 2).
  rw [kummerNeg_one_zero, gamma_three_halves] at bad
  -- Simplify the bound to 1 <= sqrt(pi)/2.
  norm_num at bad
  -- Squaring gives pi >= 4, which contradicts pi < 4.
  nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.pi_lt_four]
