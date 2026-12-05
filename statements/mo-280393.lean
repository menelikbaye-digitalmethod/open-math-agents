import Mathlib

/-!
# Pisier's property `(α)` for `L^p` spaces

Source: https://mathoverflow.net/questions/280393

Let `(Ω, P)` be a probability space and `(ε_i)_{i < n}` be i.i.d. symmetric Bernoulli random
variables taking values in `{-1, 1}` with probability `1/2` each. Define `(ε_i ⊗ ε_j)(ω, ω') =
ε_i(ω) * ε_j(ω')` on `Ω × Ω`. The question asks how to prove that `L^p(μ)` (`1 ≤ p < ∞`)
satisfies Pisier's property `(α)`:
  `∫_{Ω × Ω} ‖∑_{i, j} ε_i(ω) ε_j(ω') f_{i,j}‖_{L^p(μ)}^2 d(P × P)`
is comparable up to multiplicative constants depending only on `p` to
  `‖(∑_{i, j} |f_{i,j}|^2)^{1/2}‖_{L^p(μ)}^2`.
-/

namespace OMA.S_mo_280393

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem main :
    ∀ (p : ℝ), 1 ≤ p →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (X Ω : Type) [MeasurableSpace X] [MeasurableSpace Ω]
          (μ : Measure X) (P : Measure Ω) [IsProbabilityMeasure P]
          (n : ℕ) (ε : Fin n → Ω → ℝ),
          (∀ i, Measurable (ε i)) →
          iIndepFun ε P →
          (∀ i ω, ε i ω = 1 ∨ ε i ω = -1) →
          (∀ i, P {ω | ε i ω = 1} = 1 / 2 ∧ P {ω | ε i ω = -1} = 1 / 2) →
          ∀ (f : Fin n → Fin n → X → ℝ),
            (∀ i j, MemLp (f i j) (ENNReal.ofReal p) μ) →
            let S : Ω × Ω → X → ℝ := fun q x =>
              ∑ i : Fin n, ∑ j : Fin n, ε i q.1 * ε j q.2 * f i j x
            let sqSum : X → ℝ := fun x =>
              Real.sqrt (∑ i : Fin n, ∑ j : Fin n, f i j x ^ 2)
            c * (eLpNorm sqSum (ENNReal.ofReal p) μ).toReal ^ 2 ≤
              ∫ q : Ω × Ω, (eLpNorm (S q) (ENNReal.ofReal p) μ).toReal ^ 2 ∂(P.prod P) ∧
            ∫ q : Ω × Ω, (eLpNorm (S q) (ENNReal.ofReal p) μ).toReal ^ 2 ∂(P.prod P) ≤
              C * (eLpNorm sqSum (ENNReal.ofReal p) μ).toReal ^ 2 := by
  sorry

end OMA.S_mo_280393
