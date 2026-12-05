import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_1910_08260

/-- Lemma 2.2 in a regular differentiable parametrization.
The tangent-line intercepts are computed from the oriented area derivative. -/
theorem main :
    ∀ (x y dx dy : ℝ → ℝ) (t₀ t₁ a b : ℝ)
    (ht : t₀ < t₁) (ha : 0 < a) (hb : 0 < b)
    (hx₀ : x t₀ = a) (hy₀ : y t₀ = 0) (hx₁ : x t₁ = 0) (hy₁ : y t₁ = b)
    (hx : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x (dx t) t)
    (hy : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt y (dy t) t)
    (hxneg : ∀ t ∈ Set.Icc t₀ t₁, dx t < 0)
    (hypos : ∀ t ∈ Set.Icc t₀ t₁, 0 < dy t),
    let Δ := fun t => x t * dy t - dx t * y t
    let α := fun t => Δ t / dy t
    let β := fun t => -Δ t / dx t
    (∫ t in t₀..t₁, (α t + β t) / (α t * β t) * Δ t) = a + b := by
  sorry

end OMA.S_arxiv_1910_08260
