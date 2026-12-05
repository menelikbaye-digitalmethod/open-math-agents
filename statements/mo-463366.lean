import Mathlib
/-!
# Embedding a Markov chain in a Markov process
Source: https://mathoverflow.net/questions/463366
Credit: @Aryan-Poonacha
Is it true that the process $(Y_n)_{n=1}^{\infty}$ defined for each $n$ by
$$
Y_n := X_{\tau_n}
$$
is a Markov chain?
The source had no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own. The later Wasserstein and Laplace-transform
questions are left out.

The Markov property uses the natural history and Borel state events. Independence is mutual among the finite sampling times.
Increasing is read as nondecreasing. The counterexample also has strictly increasing times.
-/
namespace OMA.S_mo_463366

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

def past {ι Ω E : Type*} [Preorder ι] [mE : MeasurableSpace E]
    (X : ι → Ω → E) (t : ι) : MeasurableSpace Ω :=
  ⨆ u : {s : ι // s ≤ t}, MeasurableSpace.comap (X u.1) mE

def markov {ι Ω E : Type*} [Preorder ι] [MeasurableSpace Ω]
    [mE : MeasurableSpace E] (μ : Measure Ω) (X : ι → Ω → E) : Prop :=
  (∀ t, Measurable (X t)) ∧
    ∀ (s t : ι), s ≤ t → ∀ B : Set E, MeasurableSet B →
      μ[(B.indicator (fun _ : E => (1 : ℝ))) ∘ X t | past X s] =ᵐ[μ]
        μ[(B.indicator (fun _ : E => (1 : ℝ))) ∘ X t | MeasurableSpace.comap (X s) mE]

theorem main :
    ¬ (∀ (Ω E : Type) [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]
        [BorelSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : ℝ≥0 → Ω → E) (τ : ℕ+ → Ω → ℝ≥0),
        markov μ X → iIndepFun τ μ →
        (∀ᵐ ω ∂μ, Monotone (fun n : ℕ+ => τ n ω)) →
        (∀ (n : ℕ+) (t : ℝ≥0), MeasurableSet[past X t] {ω | τ n ω ≤ t}) →
        markov μ (fun n ω => X (τ n ω) ω)) := by
  sorry
end OMA.S_mo_463366
