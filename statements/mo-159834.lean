import Mathlib

/-!
# Epi-convergence to indicator function

Source: https://mathoverflow.net/questions/159834
Credit: @Aryan-Poonacha

The question asks ‘How do I show that $${\textrm{e-lim}}_{\nu \to \infty} I_{\nu}(x) = I(x)$$ i.e., $I_{\nu}(x)$ epi-converges to $I(x)$?’
The displayed epi-convergence claim is the first decidable ask. The index runs over a sequence, and the limit definition uses the sequential liminf and recovery conditions. The follow-up about lower semicontinuity and changing the indicator is omitted.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/
namespace OMA.S_mo_159834

/-- The step function from the question: 1 on x ≥ 0, 0 on x < 0. -/
noncomputable def I (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

/-- Epi-convergence of a sequence of real functions, sequential characterization. -/
def EpiConverges (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x : ℝ,
    (∀ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop (nhds x) →
      ((g x : ℝ) : EReal) ≤ Filter.liminf (fun n => ((f n (u n) : ℝ) : EReal)) Filter.atTop) ∧
    (∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop (nhds x) ∧
      Filter.limsup (fun n => ((f n (u n) : ℝ) : EReal)) Filter.atTop ≤ ((g x : ℝ) : EReal))

theorem main : ¬ ∀ f : ℕ → ℝ → ℝ,
    (∀ n, Continuous (f n)) →
    (∀ n x, f n x ∈ Set.Icc (0 : ℝ) 1) →
    (∀ x, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (I x))) →
    (∀ n, Filter.Tendsto (f n) Filter.atBot (nhds 0)) →
    (∀ n, Filter.Tendsto (f n) Filter.atTop (nhds 1)) →
    EpiConverges f I := by
  sorry

end OMA.S_mo_159834
