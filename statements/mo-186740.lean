import Mathlib

/-!
# Best possible concentration inequality in high dimensions

Source: https://mathoverflow.net/questions/186740 (TOM, 10 November 2014).

Let `X₁, ..., Xₙ` be independent random variables in `ℝ^d` with `E[Xᵢ] = 0` and `‖Xᵢ‖₂ ≤ 1`.
The question asks whether Hoeffding's exponential upper bound `C_d exp(-x² / (2n))` holds for
`P(‖X₁ + ... + Xₙ‖₂ > x)`.

`main` states the affirmative answer (Pinelis's Hilbert-space Hoeffding inequality with the
universal constant `C_d = 2` for every dimension `d`): for all `d`, `n ≥ 1`, any probability
space `(Ω, P)`, independent `ℝ^d`-valued random variables `X : Fin n → Ω → EuclideanSpace ℝ (Fin d)`
with `‖X i ω‖ ≤ 1` and `∫ ω, X i ω ∂P = 0`, and every `x ≥ 0`,
`(P {ω | x < ‖∑ i : Fin n, X i ω‖}).toReal ≤ 2 * Real.exp (-x ^ 2 / (2 * (n : ℝ)))`.

Formalisation choices:
* `ℝ^d` with the Euclidean `ℓ²`-norm is `EuclideanSpace ℝ (Fin d)`.
* Independence is `ProbabilityTheory.iIndepFun X P`, with `Measurable (X i)` for each `i`.
* Zero expectation is `∀ i, ∫ ω, X i ω ∂P = 0`.
-/

namespace OMA.S_mo_186740

/-- Pinelis's Hilbert-space Hoeffding inequality: for independent mean-zero random vectors
`X₁, ..., Xₙ` in `ℝ^d` with `‖Xᵢ‖₂ ≤ 1` and `n ≥ 1`, `P(‖∑ Xᵢ‖₂ > x) ≤ 2 exp(-x² / (2n))`
for all `x ≥ 0`. -/
theorem main :
    ∀ (d n : ℕ), 1 ≤ n →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure P]
        (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)),
        (∀ i, Measurable (X i)) →
        ProbabilityTheory.iIndepFun X P →
        (∀ i ω, ‖X i ω‖ ≤ 1) →
        (∀ i, ∫ ω, X i ω ∂P = 0) →
        ∀ x : ℝ, 0 ≤ x →
          (P {ω | x < ‖∑ i : Fin n, X i ω‖}).toReal ≤
            2 * Real.exp (-x ^ 2 / (2 * (n : ℝ))) := by
  sorry

end OMA.S_mo_186740
