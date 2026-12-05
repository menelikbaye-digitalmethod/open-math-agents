import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# For a given Gaussian vector, which rectangular parallelepiped with unit volume has the largest probability?

Source: https://mathoverflow.net/questions/259501

We use the law of the vector on `Fin n → ℝ`. A law is centered Gaussian
when every real linear combination of the coordinates has the law of a
nonnegative multiple of a standard normal variable. This includes zero
multiples, so singular covariance matrices are allowed. The standard normal
is defined by normalizing the density proportional to `exp (-x² / 2)`.
For a centered Gaussian law, the covariance diagonal is all ones exactly when
each coordinate has this standard normal law.

A vector of positive half-lengths `a` specifies the closed box with
coordinate intervals `[-a i, a i]`. Its volume is the product of the
side lengths `2 * a i`. The conclusion asks for a unit-volume box whose
probability is at least that of every unit-volume box of the stated form.
-/

namespace OMA.S_mo_259501

open MeasureTheory
open scoped BigOperators ENNReal

/-- The real standard normal law, given by its normalized density. -/
noncomputable def standardNormal : Measure ℝ :=
  let kernel : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2))
  (∫⁻ x, kernel x ∂volume)⁻¹ • volume.withDensity kernel

/-- Every real linear combination of coordinates is centered Gaussian,
with a zero scale allowed. -/
def IsCenteredGaussian {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  ∀ c : Fin n → ℝ, ∃ σ : ℝ, 0 ≤ σ ∧
    μ.map (fun x => ∑ i, c i * x i) = standardNormal.map (fun t => σ * t)

/-- The closed centered coordinate box with half-lengths `a`. -/
def box {n : ℕ} (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, |x i| ≤ a i}

/-- The half-lengths of a centered coordinate box of volume one. -/
def UnitVolume {n : ℕ} (a : Fin n → ℝ) : Prop :=
  (∀ i, 0 < a i) ∧ ∏ i, (2 * a i) = 1

theorem main :
    ∀ (n : ℕ) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ],
      IsCenteredGaussian μ →
      (∀ i : Fin n, μ.map (fun x => x i) = standardNormal) →
      ∃ a : Fin n → ℝ, UnitVolume a ∧
        ∀ b : Fin n → ℝ, UnitVolume b → μ (box b) ≤ μ (box a) := by sorry

end OMA.S_mo_259501
