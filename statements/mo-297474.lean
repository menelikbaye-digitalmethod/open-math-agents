import Mathlib

/-!
# Logarithm of $L^p$ space

Source: https://mathoverflow.net/questions/297474
Credit: @marcusbuffett
-/

namespace OMA.S_mo_297474

open scoped BigOperators

open MeasureTheory Set
open scoped ENNReal

noncomputable def momentSeries (μ : Measure ℝ) (g : ℝ → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (g x ^ k / k.factorial) ∂μ

/-- The one-sided moment series characterizes each space for finite positive
(p). The intersection is characterized by absolute moments and is
independent of the choice of finite positive (p). -/
theorem main : ∀ (a b : ℝ) (f : ℝ → ℝ),
    let μ : Measure ℝ := volume.restrict (Ioo a b)
    AEMeasurable f μ →
    (∀ p : ℝ, 0 < p →
      (∀ m : ℝ, 0 < m →
        (MemLp (fun x => m ^ f x) (ENNReal.ofReal p) μ ↔
          momentSeries μ (fun x => max 0 (p * Real.log m * f x)) < ⊤)) ∧
      ((∀ m : ℝ, 0 < m → MemLp (fun x => m ^ f x) (ENNReal.ofReal p) μ) ↔
        ∀ c : ℝ, 0 < c → momentSeries μ (fun x => c * |f x|) < ⊤)) ∧
    (∀ m : ℝ, 0 < m → (MemLp (fun x => m ^ f x) ⊤ μ ↔
      ∃ C : ℝ, ∀ᵐ x ∂μ, Real.log m * f x ≤ C)) ∧
    ((∀ m : ℝ, 0 < m → MemLp (fun x => m ^ f x) ⊤ μ) ↔
      MemLp f ⊤ μ) := by
  sorry

end OMA.S_mo_297474
