import Mathlib

/-!
# Identifying a point mass from integral identities

Source: https://mathoverflow.net/questions/96121 (Appliqué, CC BY-SA 4.0)

The first part gives a sufficient condition: countably many tests separate
the specified point, and the square of each such test is also available.
The second part classifies the measures in the question's minimum example.
On the closed nonnegative orthant, every test equals one on its boundary.
-/

open MeasureTheory
open scoped NNReal

namespace OMA.S_mo_96121

def Agrees {X : Type} [MeasurableSpace X]
    (f : X → X → ℝ) (μ : Measure X) (y₀ : X) : Prop :=
  ∀ x, (∫ y, f x y ∂μ) = f x y₀

abbrev Orthant (n : ℕ) := Fin (n + 1) → ℝ≥0

def minProduct {n : ℕ} (x y : Orthant n) : ℝ≥0 :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => x i * y i)

noncomputable def minTest {n : ℕ} (x y : Orthant n) : ℝ :=
  Real.exp (-(minProduct x y : ℝ))

theorem main :
    (∀ (X ι : Type) [MeasurableSpace X] [Countable ι] (μ : Measure X)
      [IsProbabilityMeasure μ] (f : X → X → ℝ) (y₀ : X) (C : ℝ) (u v : ι → X),
      (∀ x, Measurable (f x)) → (∀ x y, ‖f x y‖ ≤ C) →
      (∀ i y, f (v i) y = f (u i) y ^ 2) →
      (∀ y, (∀ i, f (u i) y = f (u i) y₀) → y = y₀) →
      Agrees f μ y₀ → μ = Measure.dirac y₀) ∧
    (∀ (n : ℕ) (μ : Measure (Orthant n)) [IsProbabilityMeasure μ] (y₀ : Orthant n),
      ((∀ i, 0 < y₀ i) → (Agrees minTest μ y₀ ↔ μ = Measure.dirac y₀)) ∧
      ((∃ i, y₀ i = 0) →
        (Agrees minTest μ y₀ ↔ ∀ᵐ y ∂μ, ∃ i, y i = 0))) := by
  sorry

end OMA.S_mo_96121
