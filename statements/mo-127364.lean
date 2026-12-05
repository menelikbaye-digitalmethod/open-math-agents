import Mathlib

/-!
# Chernoff bound in the not-quite-sub-exponential case

Source: https://mathoverflow.net/questions/127364
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

The source refers to Exercise 7 of T. Tao's notes "254A, Notes 1: Concentration of measure"
(2010). In those notes, Proposition 6 with Exercise 6 says: if `X₁, …, Xₙ` are i.i.d. copies of
a random variable `X` with `P(|X| ≥ t) ≤ C exp(-c t²)` for all `t > 0`, then for every `A > 0`
there are `C_A, c_A > 0`, not depending on `n`, such that
`P(|Sₙ - n E X| ≥ A n) ≤ C_A exp(-c_A n)`, where `Sₙ = X₁ + ⋯ + Xₙ`. Exercise 7 replaces the
hypothesis by the tail bound `P(|X| ≥ t) ≤ C exp(-c tᵖ)`. For `0 < p ≤ 1` it obtains the same
conclusion except that `exp(-c_A n)` becomes `exp(-c_A n^(p - ε))` for some `ε > 0`. The source
asks (1) for a reference for the case `0 < p ≤ 1`, and (2) whether this `ε` loss is necessary.

`main` states question (2) in its affirmative form, "the `ε` loss can be removed": for all
`0 < p ≤ 1`, `C > 0`, `c > 0` and `A > 0` there are `C_A > 0` and `c_A > 0` such that for every
probability space, every `n` and all independent real random variables `X₁, …, Xₙ` with
`P(|Xᵢ| ≥ t) ≤ C exp(-c tᵖ)` for every `t > 0`,
`P(|∑ᵢ (Xᵢ - E Xᵢ)| ≥ A n) ≤ C_A exp(-c_A nᵖ)`.
Question (1) asks for a reference and is not stated.

Conventions.
* The constants `C_A` and `c_A` are chosen from `p`, `C`, `c` and `A` alone, before the
  probability space, `n` and the variables, as in the notes (where they depend on `A` and on the
  tail constants).
* The notes take i.i.d. copies of one variable `X`. `main` assumes only that `X₁, …, Xₙ` are
  independent (`iIndepFun`) and that each satisfies the tail bound with the same `p`, `C`, `c`.
  This widens the hypotheses, so the i.i.d. case of the notes is included; there
  `∑ᵢ E Xᵢ = n E X`, so the event is the notes' `|Sₙ - n E X| ≥ A n`.
* `E Xᵢ` is the Bochner integral `∫ ω, Xᵢ ω ∂μ`. The tail bound makes every `Xᵢ` integrable,
  so this is the usual expectation.
* Probabilities are `μ.real` of events, and the tail bound is assumed for all `t > 0`.
* Random variables are measurable functions on a probability space `(Ω, μ)` with `Ω : Type`.
* `n = 0` is allowed. Then the event `0 ≤ |0|` has probability `1`.
-/

namespace OMA.S_mo_127364

open MeasureTheory ProbabilityTheory

/-- The `ε` loss can be removed: sums of independent random variables with tails
`P(|Xᵢ| ≥ t) ≤ C exp(-c tᵖ)`, `0 < p ≤ 1`, satisfy `P(|∑ᵢ (Xᵢ - E Xᵢ)| ≥ A n) ≤ C_A exp(-c_A nᵖ)`
with `C_A, c_A > 0` depending only on `p`, `C`, `c` and `A`. -/
theorem main : ∀ p C c A : ℝ, 0 < p → p ≤ 1 → 0 < C → 0 < c → 0 < A →
    ∃ CA cA : ℝ, 0 < CA ∧ 0 < cA ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : ℕ) (X : Fin n → Ω → ℝ),
        (∀ i, Measurable (X i)) → iIndepFun X μ →
        (∀ i, ∀ t : ℝ, 0 < t → μ.real {ω | t ≤ |X i ω|} ≤ C * Real.exp (-c * t ^ p)) →
        μ.real {ω | A * n ≤ |∑ i, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
          CA * Real.exp (-cA * (n : ℝ) ^ p) := by
  sorry

end OMA.S_mo_127364
