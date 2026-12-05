import Mathlib

/-!
# Brownian Bridge under observational error

Source: https://mathoverflow.net/questions/20942

Question (David Shor): Suppose `Z_t` follows a Gaussian random walk `Z_t = Z_{t-1} + e_t` with
uncorrelated normal increments of variance `σ²`, and we observe `Y_a = Z_a + η_a` and
`Y_b = Z_b + η_b` at times `a < t < b` with uncorrelated normal observation errors of variances
`O_a` and `O_b`. What is the conditional distribution of an intermediate value `Z_t` given
`Y_a = y_a` and `Y_b = y_b`?

What is formalized:
1. Exact diffuse-prior Gaussian conditioning density identity and Bayesian disintegration formula
   for `Z_t | (Y_a = y_a, Y_b = y_b) ~ N(μ_cond, v_cond)`, where `V₁ = (t - a) σ² + O_a`,
   `V₂ = (b - t) σ² + O_b`, `μ_cond = (V₂ y_a + V₁ y_b) / (V₁ + V₂)`, and
   `v_cond = (V₁ V₂) / (V₁ + V₂)`.
2. Exact proper-prior disintegration of the 5-variable independent Gaussian random walk model
   `(Z_a, Z_t - Z_a, Z_b - Z_t, η_a, η_b)` with `Z_a ~ N(μ₀, V₀)` (`V₀ > 0`), showing that the
   exact conditional law of `Z_t` given `(Y_a = y_a, Y_b = y_b)` is `N(μ_post, v_post)` with
   `V₁' = (t - a) σ² + V₀ O_a / (V₀ + O_a)`, `μ_a_post = (O_a μ₀ + V₀ y_a) / (V₀ + O_a)`,
   `μ_post = (V₂ μ_a_post + V₁' y_b) / (V₁' + V₂)`, and `v_post = (V₁' V₂) / (V₁' + V₂)`.
3. Flat-prior limit: as `V₀ → ∞`, `μ_post → μ_cond` and `v_post → v_cond`.
-/

namespace OMA.S_mo_20942

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- Effective left-branch variance `V₁ = (t - a) * σ² + O_a`. -/
noncomputable def var1 (a t σ : ℝ) (Oa : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal ((t - a) * σ ^ 2) + Oa

/-- Effective right-branch variance `V₂ = (b - t) * σ² + O_b`. -/
noncomputable def var2 (t b σ : ℝ) (Ob : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal ((b - t) * σ ^ 2) + Ob

/-- Precision-weighted conditional mean `(V₂ * y_a + V₁ * y_b) / (V₁ + V₂)`. -/
noncomputable def condMean (V1 V2 : ℝ≥0) (ya yb : ℝ) : ℝ :=
  ((V2 : ℝ) * ya + (V1 : ℝ) * yb) / ((V1 : ℝ) + (V2 : ℝ))

/-- Conditional variance `(V₁ * V₂) / (V₁ + V₂)`. -/
noncomputable def condVar (V1 V2 : ℝ≥0) : ℝ≥0 :=
  (V1 * V2) / (V1 + V2)

/-- Posterior mean of `Z_a` given `Y_a = y_a` under prior `Z_a ~ N(μ₀, V₀)`. -/
noncomputable def postMeanA (μ₀ ya : ℝ) (V₀ Oa : ℝ≥0) : ℝ :=
  ((Oa : ℝ) * μ₀ + (V₀ : ℝ) * ya) / ((V₀ : ℝ) + (Oa : ℝ))

/-- Effective left-branch variance under prior `Z_a ~ N(μ₀, V₀)`:
`V₁' = (t - a) * σ² + V₀ * O_a / (V₀ + O_a)`. -/
noncomputable def postVar1 (a t σ : ℝ) (V₀ Oa : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal ((t - a) * σ ^ 2) + (V₀ * Oa) / (V₀ + Oa)

/-- Posterior conditional mean of `Z_t` given `(Y_a = y_a, Y_b = y_b)` under `Z_a ~ N(μ₀, V₀)`. -/
noncomputable def postMean (a t b σ μ₀ ya yb : ℝ) (V₀ Oa Ob : ℝ≥0) : ℝ :=
  condMean (postVar1 a t σ V₀ Oa) (var2 t b σ Ob) (postMeanA μ₀ ya V₀ Oa) yb

/-- Posterior conditional variance of `Z_t` given `(Y_a = y_a, Y_b = y_b)` under `Z_a ~ N(μ₀, V₀)`. -/
noncomputable def postVar (a t b σ : ℝ) (V₀ Oa Ob : ℝ≥0) : ℝ≥0 :=
  condVar (postVar1 a t σ V₀ Oa) (var2 t b σ Ob)

/-- Joint product law of the five independent Gaussian components
`(Z_a, Z_t - Z_a, Z_b - Z_t, η_a, η_b)` with `Z_a ~ N(μ₀, V₀)`. -/
noncomputable def jointMeasure (a t b σ μ₀ : ℝ) (V₀ Oa Ob : ℝ≥0) :
    Measure (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  (gaussianReal μ₀ V₀).prod
    ((gaussianReal 0 (Real.toNNReal ((t - a) * σ ^ 2))).prod
      ((gaussianReal 0 (Real.toNNReal ((b - t) * σ ^ 2))).prod
        ((gaussianReal 0 Oa).prod (gaussianReal 0 Ob))))

/-- Complete conditional distribution of an intermediate value `Z_t` (`a < t < b`) of a Gaussian
random walk with increment variance `σ²` given noisy observations `Y_a = Z_a + η_a` and
`Y_b = Z_b + η_b` (`η_a ~ N(0, O_a)`, `η_b ~ N(0, O_b)`). -/
theorem main :
    ∀ (a t b σ : ℝ) (Oa Ob : ℝ≥0), a < t → t < b → 0 < σ →
      (∀ (ya yb z : ℝ),
        gaussianPDFReal 0 (var1 a t σ Oa) (z - ya) *
          gaussianPDFReal 0 (var2 t b σ Ob) (yb - z) /
          gaussianPDFReal 0 (var1 a t σ Oa + var2 t b σ Ob) (yb - ya) =
        gaussianPDFReal (condMean (var1 a t σ Oa) (var2 t b σ Ob) ya yb)
          (condVar (var1 a t σ Oa) (var2 t b σ Ob)) z) ∧
      (∀ (ya yb : ℝ) (f : ℝ → ℝ),
        ∫ z : ℝ, f z * gaussianPDFReal 0 (var1 a t σ Oa) (z - ya) *
            gaussianPDFReal 0 (var2 t b σ Ob) (yb - z) =
          gaussianPDFReal 0 (var1 a t σ Oa + var2 t b σ Ob) (yb - ya) *
            ∫ z : ℝ, f z ∂(gaussianReal (condMean (var1 a t σ Oa) (var2 t b σ Ob) ya yb)
              (condVar (var1 a t σ Oa) (var2 t b σ Ob)))) ∧
      (∀ (μ₀ : ℝ) (V₀ : ℝ≥0), 0 < V₀ →
        ∀ (h : ℝ → ℝ → ℝ → ℝ≥0∞), Measurable (fun q : ℝ × ℝ × ℝ => h q.1 q.2.1 q.2.2) →
          ∫⁻ ω, h (ω.1 + ω.2.2.2.1) (ω.1 + ω.2.1) (ω.1 + ω.2.1 + ω.2.2.1 + ω.2.2.2.2)
              ∂(jointMeasure a t b σ μ₀ V₀ Oa Ob) =
            ∫⁻ ya, ∫⁻ yb,
              gaussianPDF μ₀ (V₀ + Oa) ya *
              gaussianPDF (postMeanA μ₀ ya V₀ Oa) (postVar1 a t σ V₀ Oa + var2 t b σ Ob) yb *
              (∫⁻ z, h ya z yb ∂(gaussianReal (postMean a t b σ μ₀ ya yb V₀ Oa Ob)
                (postVar a t b σ V₀ Oa Ob)))) ∧
      (∀ (μ₀ ya yb : ℝ),
        Tendsto (fun V₀ : ℝ≥0 => postMean a t b σ μ₀ ya yb V₀ Oa Ob) atTop
          (nhds (condMean (var1 a t σ Oa) (var2 t b σ Ob) ya yb)) ∧
        Tendsto (fun V₀ : ℝ≥0 => (postVar a t b σ V₀ Oa Ob : ℝ)) atTop
          (nhds (condVar (var1 a t σ Oa) (var2 t b σ Ob) : ℝ))) := by
  sorry

end OMA.S_mo_20942
