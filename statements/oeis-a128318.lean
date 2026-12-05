import Mathlib

/-!
# OEIS A128318: g.f. 1+x*(1+2x*(1+3x*(...)^2)^2)^2

Source: https://oeis.org/A128318

Credit: @max-otc

Claim: a(n) ~ n! * (8/3)^n / sqrt(n) (Kotesovec's conjecture, Mar 2016).
Conventions: offset 0. The g.f. is A = B 0 with B k = 1 + (k+1) x (B (k+1))^2. The coefficient of x^n only depends on the first n+1 levels, so it is computed from the truncation at depth n+1 (bottom level replaced by 1).
-/

namespace OMA.S_oeis_a128318

open PowerSeries

/-- Truncated nested series: `trunc 0 k = 1`, `trunc (m+1) k = 1 + (k+1) * X * (trunc m (k+1))^2`. -/
noncomputable def trunc : ℕ → ℕ → PowerSeries ℕ
  | 0, _ => 1
  | m + 1, k => 1 + C (k + 1) * X * (trunc m (k + 1)) ^ 2

/-- A128318 with offset 0: the coefficient of x^n in the nested series, truncated at depth n+1. -/
noncomputable def a (n : ℕ) : ℕ := coeff n (trunc (n + 1) 0)

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => (n.factorial : ℝ) * (8 / 3 : ℝ) ^ n / Real.sqrt n) := by
  sorry

end OMA.S_oeis_a128318
