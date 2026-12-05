import Mathlib

/-!
# Can the fluctuations of an ergodic average be one-sided and large?

Source: https://mathoverflow.net/questions/495109 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: suppose `(X_n)`, `n` an integer, follows a stationary ergodic distribution, where
`X_0` takes values in `{-1, 1}` and has mean 0. We know that `S_n / n -> 0` where
`S_n = X_1 + ... + X_n`. Can we rule out the possibility that `P(S_n > sqrt n)` tends to 1? The
question has no answer on the source page.

`main` states the affirmative answer (the possibility is ruled out): for every such process,
`P(S_n > sqrt n)` does not tend to 1. A disproof would exhibit a process for which it does.

Formalization notes.
* A stationary ergodic process is modelled in the standard way: a probability space `(Ω, μ)`, a
  map `T` that is measure-preserving and ergodic for `μ` (Mathlib's `Ergodic T μ`), and a
  measurable `f : Ω → ℝ` with `X_n = f ∘ T^n`. Every stationary ergodic sequence arises this way
  (on its path space with the shift).
* Only the variables `X_1, X_2, ...` enter the statement, so the one-sided process is used; the
  law of `(X_n)` for `n >= 1` of a two-sided stationary process is a one-sided stationary process
  of this form.
* `X_0` takes the values `-1` and `1` almost surely and has integral 0.
-/

namespace OMA.S_mo_495109

open MeasureTheory

/-- For a stationary ergodic `±1`-valued sequence of mean zero, `P(S_n > √n)` does not tend to 1. -/
theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (f : Ω → ℝ), Ergodic T μ → Measurable f →
    (∀ᵐ ω ∂μ, f ω = 1 ∨ f ω = -1) → ∫ ω, f ω ∂μ = 0 →
    ¬ Filter.Tendsto
      (fun n : ℕ => μ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)})
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_495109
