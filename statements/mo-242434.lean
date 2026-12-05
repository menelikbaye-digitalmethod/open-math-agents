import Mathlib

/-!
# A coefficient with positive-measure support

Source: https://mathoverflow.net/questions/242434
Credit: @marcusbuffett

Use the usual almost-everywhere convention for L⁰ on a measurable set A.
Linear combinations use measurable scalar coefficients vanishing off A
almost everywhere. Interpret the lambda tuple in the question as the
coefficients of a representation of one of the X_i by the Y_j. The
statement gives such a tuple and a positive-measure coefficient for each i.
-/

namespace OMA.S_mo_242434

open MeasureTheory Finset

def Supported {Ω : Type} [MeasurableSpace Ω] {k : ℕ} (μ : Measure Ω)
    (A : Set Ω) (a : Fin k → Ω → ℝ) : Prop :=
  (∀ j, Measurable (a j)) ∧ ∀ᵐ x ∂μ, x ∉ A → ∀ j, a j x = 0

def combination {Ω : Type} {k d : ℕ} (a : Fin k → Ω → ℝ)
    (X : Fin k → Ω → Fin d → ℝ) (x : Ω) : Fin d → ℝ :=
  ∑ j, a j x • X j x

def IndependentOn {Ω : Type} [MeasurableSpace Ω] {k d : ℕ}
    (μ : Measure Ω) (A : Set Ω) (X : Fin k → Ω → Fin d → ℝ) : Prop :=
  ∀ a, Supported μ A a →
    (∀ᵐ x ∂μ, x ∈ A → combination a X x = 0) →
    ∀ᵐ x ∂μ, ∀ j, a j x = 0

def SpanIncluded {Ω : Type} [MeasurableSpace Ω] {k l d : ℕ}
    (μ : Measure Ω) (A : Set Ω)
    (X : Fin k → Ω → Fin d → ℝ) (Y : Fin l → Ω → Fin d → ℝ) : Prop :=
  ∀ a, Supported μ A a → ∃ b, Supported μ A b ∧
    ∀ᵐ x ∂μ, x ∈ A → combination a X x = combination b Y x

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Set Ω) (k l d : ℕ) (X : Fin k → Ω → Fin d → ℝ) (Y : Fin l → Ω → Fin d → ℝ),
    MeasurableSet A → 0 < μ A →
    (∀ i, Measurable (X i)) → (∀ j, Measurable (Y j)) →
    IndependentOn μ A X → SpanIncluded μ A X Y →
    ∀ i, ∃ b : Fin l → Ω → ℝ, Supported μ A b ∧
      (∀ᵐ x ∂μ, x ∈ A → X i x = combination b Y x) ∧
      ∃ j, 0 < μ {x | x ∈ A ∧ b j x ≠ 0} := by
  sorry

end OMA.S_mo_242434
