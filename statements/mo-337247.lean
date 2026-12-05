import Mathlib

/-! Source: https://mathoverflow.net/questions/337247 . A decreasing sequence of bounded
Lipschitz functions converging to the prescribed bounded continuous real function.
Index zero denotes the first term. -/
namespace OMA.S_mo_337247

open Filter Topology

theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (f : BoundedContinuousFunction X ℝ),
    ∃ φ : ℕ → X → ℝ,
      (∀ k, (∃ C : ℝ, ∀ x, |φ k x| ≤ C) ∧ ∃ L : NNReal, LipschitzWith L (φ k)) ∧
      ∀ x, Antitone (fun k => φ k x) ∧ Tendsto (fun k => φ k x) atTop (𝓝 (f x)) := by
  sorry

end OMA.S_mo_337247
