import Mathlib

/-!
# Comparison between two infinite sums

Source: https://mathoverflow.net/questions/487221
Credit: @jarrettbranch

The question: *Can we prove that for all x > 2, there exists y > 0 such that
A(x,y) > B(x,y) + 1/2, where A(x,y) = Σ_{i=1}^∞ e^{-y (i-0.5)^x} and B(x,y) = Σ_{i=1}^∞ e^{-y i^x}?*
It notes that the statement fails for `x = 2` (by Fourier analysis) and seems true numerically for
every `x > 2`.

Conventions:
* The sums run over `i ≥ 1`, written as `tsum` over `i : ℕ` with `i + 1` in place of `i`. They
  converge for `x > 0` and `y > 0`. Real powers are `Real.rpow`.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_487221

/-- `A(x,y) = Σ_{i≥1} e^{-y (i - 1/2)^x}`. -/
noncomputable def A (x y : ℝ) : ℝ := ∑' i : ℕ, Real.exp (-y * ((i : ℝ) + 1 / 2) ^ x)

/-- `B(x,y) = Σ_{i≥1} e^{-y i^x}`. -/
noncomputable def B (x y : ℝ) : ℝ := ∑' i : ℕ, Real.exp (-y * ((i : ℝ) + 1) ^ x)

/-- The question of mo-487221, in the affirmative: for every `x > 2` some `y > 0` has
`A(x,y) > B(x,y) + 1/2`. -/
theorem main : ∀ x : ℝ, 2 < x → ∃ y : ℝ, 0 < y ∧ B x y + 1 / 2 < A x y := by
  sorry

end OMA.S_mo_487221
