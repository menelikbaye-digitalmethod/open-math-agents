import Mathlib

/-!
# An analogue of Kolmogorov's law of the iterated logarithm

Source: https://mathoverflow.net/questions/460604
Credit: @green1052

Let `X₁, X₂, …` be independent random variables with mean zero and finite variance, `Sₙ = X₁ + ⋯ + Xₙ`
and `sₙ² = E Sₙ²`. Kolmogorov's law of the iterated logarithm says that
`limsup Sₙ / √(2 sₙ² log log sₙ²) = 1` almost surely; the question recalls that Kolmogorov proved this
under `sₙ → ∞` and `|Xₙ| ≤ Mₙ` with `Mₙ = sₙ / √(log log sₙ²)`. The question asks whether, with the same
conditions, the analogous limit holds when the deterministic `sₙ²` in the denominator is replaced by the
random sum `Vₙ = ∑_{k ≤ n} Xₖ²`, that is, whether `limsup Sₙ / √(2 Vₙ log log Vₙ) = 1` almost surely.
This file states exactly that question.

Conventions (the source leaves them implicit; they are the standard ones):
* `X k` is `X_{k+1}`. Independence is `iIndepFun`, mean zero is `E Xₙ = 0`, and finite variance is
  integrability of `Xₙ²`.
* `sₙ²` is the expectation `E Sₙ²` (`s2`), `sₙ = √(sₙ²)` (`s`) and `Mₙ = sₙ / √(log log sₙ²)` (`M`).
* The bound `|Xₙ| ≤ Mₙ` only makes sense once `log log sₙ² > 0`; as in the classical statement it is
  required for all large `n`, almost surely.
* In Lean `Real.log x = log |x|` and `log 0 = 0`, so `Rₙ` is defined for every `n` and `ω`. Since the
  limsup ignores finitely many indices, the values at small `Vₙ` do not change the statement.
-/

namespace OMA.S_mo_460604

open MeasureTheory ProbabilityTheory

/-- The partial sum `Sₙ = X₁ + ⋯ + Xₙ` (`X k` is `X_{k+1}`). -/
noncomputable def S {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => ∑ k ∈ Finset.range n, X k ω

/-- The sum of squares `Vₙ = ∑_{k ≤ n} Xₖ²`. -/
noncomputable def V {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => ∑ k ∈ Finset.range n, (X k ω) ^ 2

/-- `sₙ² = E Sₙ²`. -/
noncomputable def s2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, (S X n ω) ^ 2 ∂μ

/-- `sₙ = √(sₙ²)`. -/
noncomputable def s {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (s2 μ X n)

/-- Kolmogorov's bound `Mₙ = sₙ / √(log log sₙ²)`. -/
noncomputable def M {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  s μ X n / Real.sqrt (Real.log (Real.log (s2 μ X n)))

/-- The self-normalised ratio `Sₙ / √(2 Vₙ log log Vₙ)`. -/
noncomputable def R {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => S X n ω / Real.sqrt (2 * V X n ω * Real.log (Real.log (V X n ω)))

/-- Is the law of the iterated logarithm still true, under Kolmogorov's conditions, when `sₙ²` is
replaced by `∑_{k ≤ n} Xₖ²` in the denominator? -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ),
      (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i, Integrable (X i) μ ∧ ∫ ω, X i ω ∂μ = 0) →
      (∀ i, Integrable (fun ω => (X i ω) ^ 2) μ) →
      Filter.Tendsto (fun n => s μ X n) Filter.atTop Filter.atTop →
      (∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, |X n ω| ≤ M μ X n) →
      ∀ᵐ ω ∂μ, Filter.limsup (fun n => R X n ω) Filter.atTop = 1 := by
  sorry

end OMA.S_mo_460604
