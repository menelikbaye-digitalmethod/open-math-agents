import Mathlib

/-!
# A slight generalization of Skorokhod's representation theorem

Source: https://mathoverflow.net/questions/392601
Credit: @Andyi955

Let `p, q ≥ 1`, let `f : ℝ^p → ℝ^q` be continuous, and let `(X_n)` be a sequence of `ℝ^p`-valued
random variables and `Y` an `ℝ^q`-valued random variable such that `f(X_n)` converges in law to
`Y`. The question asks whether there exist a probability space `(Ω, P)` and random variables
`X_n' : Ω → ℝ^p` and `Y' : Ω → ℝ^q` on it such that `X_n'` has the same distribution as `X_n`
for every `n`, `Y'` has the same distribution as `Y`, and `f(X_n') → Y'` almost surely.

Because convergence in law and equality of distributions depend only on the laws of `X_n` and `Y`,
the input distributions are stated directly as `μ : ℕ → ProbabilityMeasure (Fin p → ℝ)` and
`ν : ProbabilityMeasure (Fin q → ℝ)`, with convergence in law expressed via the weak convergence
topology on `ProbabilityMeasure (Fin q → ℝ)`. Indexing the sequence by `ℕ` (starting at `0`) is
equivalent to indexing by `n ≥ 1`.
-/

namespace OMA.S_mo_392601

open MeasureTheory Filter
open scoped MeasureTheory Topology

/-- If `f : ℝ^p → ℝ^q` (`p, q ≥ 1`) is continuous and the pushforward laws `f_* μ_n` converge
weakly to `ν`, then there exist a probability space `(Ω, P)` and measurable maps `X' n : Ω → ℝ^p`,
`Y' : Ω → ℝ^q` with laws `μ n` and `ν` such that `f (X' n ω) → Y' ω` for `P`-almost every `ω`. -/
theorem main :
    ∀ (p q : ℕ), 1 ≤ p → 1 ≤ q →
      ∀ (f : (Fin p → ℝ) → (Fin q → ℝ)) (hf : Continuous f),
      ∀ (μ : ℕ → ProbabilityMeasure (Fin p → ℝ)) (ν : ProbabilityMeasure (Fin q → ℝ)),
        Tendsto (fun n => (μ n).map hf.measurable.aemeasurable) atTop (𝓝 ν) →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (X' : ℕ → Ω → Fin p → ℝ) (Y' : Ω → Fin q → ℝ),
          (∀ n, Measurable (X' n)) ∧
          Measurable Y' ∧
          (∀ n, P.map (X' n) = (μ n : Measure (Fin p → ℝ))) ∧
          P.map Y' = (ν : Measure (Fin q → ℝ)) ∧
          ∀ᵐ ω ∂P, Tendsto (fun n => f (X' n ω)) atTop (𝓝 (Y' ω)) := by
  sorry

end OMA.S_mo_392601
