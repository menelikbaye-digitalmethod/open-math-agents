import Mathlib

/-!
# Mutual information in the Gaussian observation of a square

Source: https://mathoverflow.net/questions/393508

For positive noise variance, the output density is a one-dimensional
Gaussian convolution. Integrating its logarithm against the output law
gives the differential entropy, and subtracting the Gaussian noise
entropy gives the mutual information. The squared input has the same
mutual information as the original input. For zero noise the mutual
information is infinite.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_393508

noncomputable section

abbrev standard : Measure ℝ := gaussianReal 0 1

def channelJoint (μ : Measure ℝ) (g : ℝ → ℝ) (v : ℝ≥0) : Measure (ℝ × ℝ) :=
  (μ.prod (gaussianReal 0 v)).map (fun p => (p.1, g p.1 + p.2))

def outputLaw (μ : Measure ℝ) (g : ℝ → ℝ) (v : ℝ≥0) : Measure ℝ :=
  (channelJoint μ g v).map Prod.snd

def channelDensity (μ : Measure ℝ) (g : ℝ → ℝ) (v : ℝ≥0) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, gaussianPDF (g x) v y ∂μ

def outputDensity (v : ℝ≥0) (y : ℝ) : ℝ :=
  (channelDensity standard (fun x => x ^ 2) v y).toReal

def information (μ : Measure ℝ) (g : ℝ → ℝ) (v : ℝ≥0) : ℝ≥0∞ :=
  klDiv (channelJoint μ g v) (μ.prod (outputLaw μ g v))

theorem main :
    (∀ v : ℝ≥0, v ≠ 0 →
      outputLaw standard (fun x => x ^ 2) v =
        (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (outputDensity v y)) ∧
      (∀ y : ℝ, 0 < outputDensity v y ∧ outputDensity v y =
        ∫ x : ℝ, gaussianPDFReal 0 1 x * gaussianPDFReal (x ^ 2) v y) ∧
      Integrable (fun y => outputDensity v y * Real.log (outputDensity v y)) volume ∧
      information standard (fun x => x ^ 2) v ≠ ∞ ∧
      (information standard (fun x => x ^ 2) v).toReal =
        -(∫ y, outputDensity v y * Real.log (outputDensity v y)) -
          (Real.log (2 * Real.pi * (v : ℝ)) + 1) / 2 ∧
      information standard (fun x => x ^ 2) v =
        information (standard.map (fun x => x ^ 2)) id v) ∧
    information standard (fun x => x ^ 2) 0 = ∞ := by
  sorry

end
end OMA.S_mo_393508
