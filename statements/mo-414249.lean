import Mathlib

/-! Source: https://mathoverflow.net/questions/414249 -/

namespace OMA.S_mo_414249

open scoped BigOperators

noncomputable def gaussian (x : ℝ) : ℝ := Real.exp (-(x ^ 2))

/-- Integer translates of the Gaussian have dense real span for uniform convergence on compact subsets of the real line. -/
theorem main : ∀ (f : C(ℝ, ℝ)) (K : Set ℝ), IsCompact K → ∀ ε > 0,
    ∃ (N : ℕ) (c : ℕ → ℝ), ∀ x ∈ K,
      |(∑ n ∈ Finset.range N, c n * gaussian (x - n)) - f x| < ε := by sorry

end OMA.S_mo_414249
