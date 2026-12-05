import Mathlib

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Complex

namespace OMA.S_mo_462932

abbrev Vec (n : ℕ) := ZMod n → ℝ

noncomputable abbrev standard (n : ℕ) [NeZero n] : Measure (Vec n) :=
  Measure.pi (fun _ : ZMod n ↦ gaussianReal 0 1)

noncomputable def cyclicConvolution {n : ℕ} [NeZero n] (x y : Vec n) (k : ZMod n) : ℝ :=
  (∑ i, x i * y (k-i))/Real.sqrt n

noncomputable def dc {n : ℕ} [NeZero n] (x : Vec n) : ℝ :=
  (∑ i, x i)/Real.sqrt n

noncomputable def radialVariance {n : ℕ} [NeZero n] (x : Vec n) : ℝ :=
  (∑ i, (x i)^2)/n

noncomputable def coordinateLaw (n : ℕ) [NeZero n] (k : ZMod n) : Measure ℝ :=
  ((standard n).prod (standard n)).map (fun z ↦ cyclicConvolution z.1 z.2 k)

noncomputable def dcLaw (n : ℕ) [NeZero n] : Measure ℝ :=
  ((standard n).prod (standard n)).map (fun z ↦ dc (cyclicConvolution z.1 z.2))

noncomputable def productNormal : Measure ℝ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun z ↦ z.1*z.2)

noncomputable def gapConstant : ℝ := ((Real.sqrt 5)⁻¹ - 1/4)/5

theorem main :
    (∃ K : ℝ, 0<K ∧ ∀ (n : ℕ) [NeZero n] (k : ZMod n) (A : Set ℝ), MeasurableSet A →
      |(coordinateLaw n k).real A - (gaussianReal 0 1).real A| ≤ K/n) ∧
    (∀ (n : ℕ) [NeZero n], dcLaw n = productNormal) ∧
    (∀ t : ℝ, charFun productNormal t = ((Real.sqrt (1+t^2))⁻¹ : ℝ)) ∧
    (0 < gapConstant ∧ ∀ (m : ℝ) (v : ℝ≥0),
      gapConstant ≤ max ‖charFun productNormal 1 - charFun (gaussianReal m v) 1‖
        ‖charFun productNormal 2 - charFun (gaussianReal m v) 2‖) := by
  sorry

end OMA.S_mo_462932

