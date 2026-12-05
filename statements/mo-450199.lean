import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Confusion about proof of $C^0$ bounds for Floer curves on cotangent bundles

Source: https://mathoverflow.net/questions/450199
Credit: @yhay81

The question quotes the proof of Theorem 5.4 in Cieliebak's article on pseudo-holomorphic
curves on cotangent bundles: with `δ = (s₂ - s₁)/2` and
`v(s, t) = ½ μ (1 + ν) (δ² - (s - s₁ - δ)²) + ν`, "by an easy calculation"
`(-Δ - μ) v ≥ μ` for `s ∈ [s₁, s₂]`. The asker computes the opposite inequality.

Stated here: the quoted inequality, for constants `μ > 0`, `ν ≥ 0` and `s₁ < s₂`. Since `v`
does not depend on `t`, `Δ v = ∂²v/∂s²`, so `v` is written as a function of `s` alone and
`Δ v` is its second derivative `deriv (deriv v)`. The asker is right and the claim is false,
so the intended answer is the disproof. (With the opposite sign convention for `Δ` the claim
fails too.)

Not stated here: anything about Cieliebak's theorem itself, or about the question where the
assumption `μ ε ≤ κ` is used.
-/

namespace OMA.S_mo_450199

/-- The comparison function `v(s) = ½ μ (1 + ν) (δ² - (s - s₁ - δ)²) + ν`, `δ = (s₂ - s₁)/2`. -/
noncomputable def v (μ ν s₁ s₂ : ℝ) (s : ℝ) : ℝ :=
  1 / 2 * μ * (1 + ν) * (((s₂ - s₁) / 2) ^ 2 - (s - s₁ - (s₂ - s₁) / 2) ^ 2) + ν

/-- The quoted claim: `(-Δ - μ) v ≥ μ` on `[s₁, s₂]`. -/
theorem main :
    ∀ μ ν s₁ s₂ : ℝ, 0 < μ → 0 ≤ ν → s₁ < s₂ → ∀ s ∈ Set.Icc s₁ s₂,
      μ ≤ -deriv (deriv (v μ ν s₁ s₂)) s - μ * v μ ν s₁ s₂ s := by
  sorry

end OMA.S_mo_450199
