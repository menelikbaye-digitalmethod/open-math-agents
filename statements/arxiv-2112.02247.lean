import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

namespace OMA.S_arxiv_2112_02247

/-- Section I. Nonintersecting continuous geodesics indexed by their terminal
points give monotone backward position maps on the entire time interval. -/
theorem main : ∀ (a b : ℝ) (γ : ℝ → ℝ → ℝ),
    a ≤ b → (∀ x, ContinuousOn (γ x) (Set.Icc a b)) →
    (∀ x, γ x b = x) →
    (∀ x y, x ≠ y → ∀ t ∈ Set.Ioo a b, γ x t ≠ γ y t) →
    ∀ t ∈ Set.Icc a b, Monotone (fun x => γ x t) := by
  sorry

end OMA.S_arxiv_2112_02247
