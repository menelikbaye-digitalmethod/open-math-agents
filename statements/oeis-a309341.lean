import Mathlib

/-!
# OEIS A309341: a(n) = Sum_{j=1..n*(n-1)} (n*j mod (n+j))

Source: https://oeis.org/A309341

Credit: @max-otc

Claim: a(n) ~ c*n^4 where c = 0.32246....
Conventions: offset 1; the sum is over j from 1 to n*(n-1) (empty for n = 1, giving 0). The decimal expansion 0.32246... is read as truncated, so c lies in [0.32246, 0.32247).
-/

namespace OMA.S_oeis_a309341

/-- a(n) = sum over j = 1..n*(n-1) of (n*j mod (n+j)). -/
def a (n : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 (n * (n - 1)), (n * j) % (n + j)

theorem main : ∃ c : ℝ, 0.32246 ≤ c ∧ c < 0.32247 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ 4) := by
  sorry

end OMA.S_oeis_a309341
