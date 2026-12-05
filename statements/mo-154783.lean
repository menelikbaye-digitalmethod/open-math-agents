import Mathlib

namespace OMA.S_mo_154783

/-- With fewer than k distinct real zeros, can a two-sided product estimate
still hold by choosing factor centers among zeros of derivatives of order
less than k? The estimate for |g| is equivalent to the reciprocal estimate
away from the factor centers and zeros. -/
theorem main :
    ∀ (k : ℕ) (g : ℝ → ℝ) (ε : ℝ), 2 ≤ k → 0 < ε → ContDiff ℝ k g →
      (∀ x, ε < |iteratedDeriv k g x| ∧ |iteratedDeriv k g x| < ε⁻¹) →
      Set.ncard {x | g x = 0} < k →
      ∃ (centers : List ℝ) (C : ℝ), 0 < C ∧
        (∀ z ∈ centers, ∃ j < k, iteratedDeriv j g z = 0) ∧
        ∀ x ∉ centers,
          C * (centers.map (fun z => |x - z|)).prod ≤ |g x| ∧
          |g x| ≤ C⁻¹ * (centers.map (fun z => |x - z|)).prod := by
  sorry

end OMA.S_mo_154783
