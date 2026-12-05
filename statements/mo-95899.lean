import Mathlib

/-!
# Sums over primes with fractional parts

Source: https://mathoverflow.net/questions/95899
Credit: @marcusbuffett

The question asks whether the single and double sums stay bounded as N grows. We use the
suggested truncation to primes below N and write the fractional part of N/d as (N % d)/d.
Each summand is nonnegative, so unboundedness of these truncations also implies unboundedness
for the sums over all primes whenever those sums are taken as convergent series.
-/

namespace OMA.S_mo_95899

open scoped BigOperators

/-- The summand (1/d) times the fractional part of N/d. -/
noncomputable def term (N d : ℕ) : ℝ := (N % d : ℕ) / (d : ℝ)^2

theorem main : ∀ (B : ℝ) (M : ℕ), ∃ N > M,
    B < ∑ p ∈ N.primesBelow, term N p ∧
    B < ∑ p ∈ N.primesBelow, ∑ q ∈ N.primesBelow, term N (p * q) := by
  sorry

end OMA.S_mo_95899
