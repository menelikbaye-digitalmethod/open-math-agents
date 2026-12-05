import Mathlib

/-!
# Chernoff-Hoeffding bound for complex-valued random variables

Source: https://mathoverflow.net/questions/124422

The question asks for a Chernoff-Hoeffding bound for independent complex-valued random variables
`X_1, ..., X_K` satisfying `‖X_i‖ ≤ b` with arbitrary expectation `μ` (without assuming `μ = 0`),
improving upon the naive real-and-imaginary-part split `4 * exp (-K * ε^2 / (4 * b^2))`.

For every integer `m ≥ 2`, covering the unit circle by the `2 * m` directions
`θ_j = π * j / m` (`j : Fin (2 * m)`) gives the family of bounds
`P(‖(1/K) ∑ X_i - μ‖ > ε) ≤ (2 * m) * exp (-K * ε^2 * cos(π / (2 * m))^2 / (2 * b^2))`
without assuming `μ = 0`. At `m = 2` this recovers `4 * exp (-K * ε^2 / (4 * b^2))`, at `m = 3`
it already improves the exponent to `3 / 8 > 1 / 4` (`6 * exp (-3 * K * ε^2 / (8 * b^2))`), and
as `m → ∞` the exponent approaches the optimal real Hoeffding exponent `1 / 2`.
-/

namespace OMA.S_mo_124422

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (K : ℕ), 0 < K →
      ∀ (X : Fin K → Ω → ℂ),
        (∀ i, AEMeasurable (X i) P) →
        iIndepFun X P →
        ∀ (b ε : ℝ), 0 < b → 0 < ε →
          (∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ b) →
          ∀ (m : ℕ), 2 ≤ m →
            P.real {ω | ε < ‖(∑ i : Fin K, X i ω) / (K : ℂ) -
              (∑ i : Fin K, ∫ ω', X i ω' ∂P) / (K : ℂ)‖} ≤
              (2 * (m : ℝ)) *
                Real.exp (-(K : ℝ) * ε ^ 2 *
                  (Real.cos (Real.pi / (2 * (m : ℝ)))) ^ 2 / (2 * b ^ 2)) := by
  sorry

end OMA.S_mo_124422
