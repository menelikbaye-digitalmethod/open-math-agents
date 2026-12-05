import Mathlib

/-!
# Quantitative concentration bounds for the law of large numbers

Source: https://mathoverflow.net/questions/178450

The question asks for non-asymptotic concentration bounds on the tail supremum
`P(sup_{k ≥ j} |(1/k) ∑_{i=1}^k X_i - E[X_1]| > c)` for independent random variables `X_1, X_2, ...`
and `c > 0`, `j ≥ 1`.

`main` formalizes two standard non-asymptotic bounds (stated for the equivalent countable union
`⋃ k ≥ j, {ω | c < |(1/k) ∑_{i < k} X_i(ω) - μ|}`):
1. Sub-Gaussian tail case: if `X_i - μ` has sub-Gaussian MGF with parameter `v > 0`, a union
   bound over `k ≥ j` yields the geometric tail
   `≤ 2 * exp(-j * c^2 / (2 * v)) / (1 - exp(-c^2 / (2 * v)))`.
2. Finite-variance (`L^2`) case: if `E[X_i] = μ` and `E[(X_i - μ)^2] ≤ v`, Kolmogorov's maximal
   inequality summed over dyadic blocks `[2^m, 2^(m+1))` yields `≤ 8 * v / (c^2 * j)`.
-/

namespace OMA.S_mo_178450

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem main :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → ℝ) (μ : ℝ) (v : ℝ≥0),
        0 < v → iIndepFun X P → (∀ i, HasSubgaussianMGF (fun ω => X i ω - μ) v P) →
        ∀ (j : ℕ), 1 ≤ j → ∀ (c : ℝ), 0 < c →
          P.real (⋃ (k : ℕ) (_ : j ≤ k),
            {ω | c < |(∑ i ∈ Finset.range k, X i ω) / (k : ℝ) - μ|}) ≤
            2 * Real.exp (-(j : ℝ) * c ^ 2 / (2 * (v : ℝ))) /
              (1 - Real.exp (-c ^ 2 / (2 * (v : ℝ))))) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → ℝ) (μ v : ℝ),
        0 ≤ v → iIndepFun X P → (∀ i, MemLp (X i) 2 P) →
        (∀ i, ∫ ω, X i ω ∂P = μ) → (∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ v) →
        ∀ (j : ℕ), 1 ≤ j → ∀ (c : ℝ), 0 < c →
          P.real (⋃ (k : ℕ) (_ : j ≤ k),
            {ω | c < |(∑ i ∈ Finset.range k, X i ω) / (k : ℝ) - μ|}) ≤
            8 * v / (c ^ 2 * (j : ℝ))) := by
  sorry

end OMA.S_mo_178450
