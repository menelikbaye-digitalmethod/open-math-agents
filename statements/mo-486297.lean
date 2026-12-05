import Mathlib

/-!
# Bounded Fourier weights do not dominate an i.i.d. gamma diagonal

Source: https://mathoverflow.net/questions/486297

The Fourier matrix is normalized to be unitary, as in the diagonal bound in
the question. The quadratic-form event asserts strict dominance of the random
diagonal by 2I plus the weighted Fourier quadratic form. For any uniformly
bounded spectrum of weights, including bounded increasing sequences, the
probability of dominance decays geometrically to zero.
-/

namespace OMA.S_mo_486297

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix BigOperators ENNReal Topology

noncomputable def fourierMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ *
    Complex.exp (((2 * Real.pi * (i.val : ℝ) * (j.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)

def dominates {Ω : Type*} (n : ℕ) (μ : ℝ) (σ : ℕ → ℝ)
    (w : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∀ x : Fin n → ℂ, x ≠ 0 →
    (∑ i : Fin n, w i.val ω * ‖x i‖ ^ 2) <
      2 * (∑ i : Fin n, ‖x i‖ ^ 2) +
        μ * ∑ i : Fin n, (σ i.val) ^ 2 * ‖(fourierMatrix n *ᵥ x) i‖ ^ 2}

theorem main :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (α μ S : ℝ) (σ : ℕ → ℝ) (w : ℕ → Ω → ℝ),
      0 < α → 0 < μ → 0 ≤ S → (∀ i, |σ i| ≤ S) →
      (∀ i, Measurable (w i)) → iIndepFun w ν →
      (∀ i, Measure.map (w i) ν = gammaMeasure α α) →
      ∃ q : ℝ≥0∞, q < 1 ∧
        (∀ n, ν (dominates n μ σ w) ≤ q ^ n) ∧
        Tendsto (fun n => ν (dominates n μ σ w)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_486297
