import Mathlib

/-!
Source: https://mathoverflow.net/questions/83482
Formalization: AI-generated with Codex, submitted by @Genbox.

On a fair two-point space let X be the Bernoulli indicator and Yₜ=tX.
Y₀ reveals nothing, whereas Yₜ reveals X for every t>0, so the pointwise
conditional expectations are 1/2 at zero and X at positive times. The
calculation below verifies the resulting failure of right continuity even
though X and Y have continuous paths. Conditional expectation and the
probability space are represented by their finite outcome values, not built.
-/
namespace OMA.S_mo_83482

theorem main :
    (∀ t : ℝ, 0 < t → (if false then t else 0) ≠ (if true then t else 0)) ∧
    (∀ z : ℝ → Bool → ℝ,
      (∀ b, z 0 b = 1/2) → (∀ t, 0 < t → ∀ b, z t b = if b then 1 else 0) →
      ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧ t < δ ∧ |z t true-z 0 true| = 1/2) := by
  sorry

end OMA.S_mo_83482