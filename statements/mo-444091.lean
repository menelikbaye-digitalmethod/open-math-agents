import Mathlib

/-!
# Almost-sure and mean-square behavior of Gaussian rank-one matrix products

Source: https://mathoverflow.net/questions/444091
Credit: @strickvl

The product multiplies each new independent update on the left. The first
assertion gives a necessary condition for convergence in probability. The
second gives an interval of scales with opposite almost-sure and mean-square
behavior. Eigenvalues are expressed in an orthonormal eigenbasis and scaled
to the exact second-moment boundary.
-/
namespace OMA.S_mo_444091

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology Matrix.Norms.Elementwise

noncomputable def product {Ω : Type*} {d : ℕ} (s : ℝ) (Z : ℕ → Ω → Fin d → ℝ) :
    ℕ → Ω → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | n+1, ω => (1 - s • Matrix.vecMulVec (Z n ω) (Z n ω)) * product s Z n ω

def multiplier {d : ℕ} (s : ℝ) (x : Fin d → ℝ) : ℝ := 1-s*∑ i, x i^2

theorem main : (∀ (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (Fin d → ℝ)) (s : ℝ) (Z : ℕ → Ω → Fin d → ℝ),
    (∀ n, Measurable (Z n)) → iIndepFun Z μ → (∀ n, μ.map (Z n) = ν) →
    TendstoInMeasure μ (product s Z) atTop (fun _ => 0) →
    (∀ u : Fin d → ℝ, (∀ᵐ x ∂ν, dotProduct x u = 0) → u = 0) ∧
    (Integrable (fun x => Real.log |multiplier s x|) ν →
      (∀ᵐ x ∂ν, multiplier s x ≠ 0) → (∫ x, Real.log |multiplier s x| ∂ν) ≤ 0)) ∧
    (∀ (d : ℕ) (h : Fin d → ℝ≥0), (∀ i, 0 < h i) → (∀ i, (h i : ℝ) < 1) →
      (∑ i, (h i : ℝ)/(1-h i)) = 2 → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 1 < s → s < 1+δ →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Z : ℕ → Ω → Fin d → ℝ), (∀ n, Measurable (Z n)) → iIndepFun Z μ →
        (∀ n, μ.map (Z n) = Measure.pi (fun i => gaussianReal 0 (h i))) →
        (∀ᵐ ω ∂μ, Tendsto (fun n => product s Z n ω) atTop (𝓝 0)) ∧
        ∀ u : Fin d → ℝ, u ≠ 0 → Tendsto
          (fun n => ∫ ω, ∑ i, ((product s Z n ω).mulVec u i)^2 ∂μ) atTop atTop) := by
  sorry

end OMA.S_mo_444091
