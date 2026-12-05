import Mathlib
/-! # Laurent expansion of a principal value integral
https://mathoverflow.net/questions/173291

We test the necessary holomorphic extension condition for an ordinary Laurent expansion. Agreement is required only off the real axis, so no choice of finite part on the cut can cause the obstruction.
-/
namespace OMA.S_mo_173291

theorem main : ∀ (f : ℝ → ℝ), (∀ t, f (-t) = f t) →
    (∃ C α : NNReal, 0 < α ∧ α ≤ 1 ∧ HolderWith C α f) → ∀ n : ℕ,
    ∃ r : ℝ, 0 < r ∧ ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (Metric.ball 1 r \ {1}) ∧
      ∀ z ∈ Metric.ball 1 r, z.im ≠ 0 →
        G z = ∫ t : ℝ in 0..1, (f t : ℂ) / (1 - z * t) ^ (n+1) := by sorry
end OMA.S_mo_173291
