import Mathlib

namespace OMA.S_mo_203155
open scoped NNReal

/-- MO 203155. A sufficient condition for equicontinuity of the successive paired
compositions is a uniform bound on the products of their Lipschitz constants.
The first pair uses indices one and two. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] (f : ℕ → X ≃ₜ X)
      (L : ℕ → ℝ≥0) (K : ℝ≥0), (∀ j, LipschitzWith (L j) (f j)) →
      (∀ n, L (2*n + 2) * L (2*n + 1) ≤ K) →
      UniformEquicontinuous (fun (n : ℕ) (x : X) => f (2*n + 2) (f (2*n + 1) x)) := by sorry

end OMA.S_mo_203155
