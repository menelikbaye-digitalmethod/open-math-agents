import Mathlib
/-! # Random averages over a Point process - Campbell's Theorem
https://mathoverflow.net/questions/301540

Use the finite Poisson process representation: the count has Poisson(1) law,
and given count n the unordered points are sampled from the n-fold product of
the intensity probability measure. The statistic is symmetric in these labels.
-/
namespace OMA.S_mo_301540
open MeasureTheory
open scoped ENNReal
noncomputable def intensity (d : ℝ → ℝ≥0∞) : Measure ℝ :=
  (volume.restrict (Set.Ici 0)).withDensity d
noncomputable def avg (f : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, f (x i)) / (n + 1 : ℝ)
noncomputable def moment (μ : Measure ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, Real.exp (-1) / n.factorial * ∫ x, (avg f n x)^k ∂Measure.pi (fun _ : Fin n => μ)
theorem main : ∀ (d : ℝ → ℝ≥0∞), Measurable d → IsProbabilityMeasure (intensity d) →
  ∀ f : ℝ → ℝ, Measurable f → Integrable f (intensity d) → Integrable (fun x => f x ^ 2) (intensity d) →
  let μ := intensity d
  let a := ∫ x, f x ∂μ
  let b := ∫ x, f x ^ 2 ∂μ
  moment μ f 1 = Real.exp (-1) * a ∧
  moment μ f 2 = ∑' n : ℕ, Real.exp (-1) / n.factorial *
    ((n : ℝ) * b + n * (n - 1 : ℝ) * a^2) / (n + 1 : ℝ)^2 := by sorry
end OMA.S_mo_301540
