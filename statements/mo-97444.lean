import Mathlib

/-!
# Concentration of bilinear forms in Haar unitary matrices

Source: https://mathoverflow.net/questions/97444
Credit: @romechenko

The sum uses the entrywise coefficients in the question. Its
absolute value is bounded by the product of the Frobenius norms of
the coefficient matrices. The Gaussian concentration estimates
cover independent Haar draws and the case with the same draw twice.
-/

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_97444

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable local instance matrixMeasurable (n : ℕ) : MeasurableSpace (Square n) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin n → ℂ))

def IsUnitary {n : ℕ} (U : Square n) : Prop :=
  U.conjTranspose * U = 1

def IsHaar {n : ℕ} (μ : Measure (Square n)) : Prop :=
  (∀ᵐ U ∂μ, IsUnitary U) ∧
  ∀ W : Square n, IsUnitary W → μ.map (fun U => W * U) = μ

noncomputable def couple {n : ℕ} (μ ν : Measure (Square n)) (same : Bool) :
    Measure (Square n × Square n) :=
  if same then μ.map (fun U => (U, U)) else μ.prod ν

noncomputable def frobenius {n : ℕ} (X : Square n) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2)

def bilinear {n : ℕ} (X Y U V : Square n) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, U i j * V k l * X i k * Y j l

theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (μ ν : Measure (Square n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        0 < n → IsHaar μ → IsHaar ν →
        ∀ (X Y : Square n) (same : Bool),
          let A := frobenius X * frobenius Y
          let law := couple μ ν same
          let F := fun U : Square n × Square n => bilinear X Y U.1 U.2
          (∀ U V : Square n, IsUnitary U → IsUnitary V → ‖bilinear X Y U V‖ ≤ A) ∧
          (0 < A → ∀ t : ℝ, 0 < t →
            (law {U | t < ‖F U - ∫ W, F W ∂law‖}).toReal ≤
              4 * Real.exp (-c * (n : ℝ) * t ^ 2 / A ^ 2) ∧
            (law {U | t < |‖F U‖ ^ 2 - ∫ W, ‖F W‖ ^ 2 ∂law|}).toReal ≤
              2 * Real.exp (-c * (n : ℝ) * t ^ 2 / A ^ 4)) := by
  sorry

end OMA.S_mo_97444
