import Mathlib

/-! Source: https://mathoverflow.net/questions/458927 -/

namespace OMA.S_mo_458927

def Solves (b : ℝ → ℝ → Set ℝ) (Y₀ : Set ℝ) (Y : ℝ → ℝ) : Prop :=
  Y 0 ∈ Y₀ ∧ ∀ t ≥ 0, DifferentiableAt ℝ Y t ∧ deriv Y t ∈ b (Y t) t

-- Interpret control as a modulus that vanishes when all its distance inputs vanish.

/-- There is no stability modulus vanishing at zero for the distance between arbitrary solutions of the two differential inclusions. -/
theorem main : ¬ ∃ bound : ℝ → ℝ → ℝ → ℝ → ℝ,
    (∀ t ≥ 0, bound t 0 0 0 = 0) ∧
    ∀ (b₁ b₂ : ℝ → ℝ → Set ℝ) (Y₀₁ Y₀₂ : Set ℝ) (Y₁ Y₂ : ℝ → ℝ),
      Solves b₁ Y₀₁ Y₁ → Solves b₂ Y₀₂ Y₂ →
      ∀ (t δ : ℝ), 0 ≤ t → 0 ≤ δ →
        (∀ x s, Metric.hausdorffDist (b₁ x s) (b₂ x s) ≤ δ) →
        dist (Y₁ t) (Y₂ t) ≤
          bound t δ (Metric.hausdorffDist Y₀₁ Y₀₂) (dist (Y₁ 0) (Y₂ 0)) := by sorry

end OMA.S_mo_458927
