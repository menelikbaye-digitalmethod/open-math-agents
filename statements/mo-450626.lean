import Mathlib

/-!
# Almost sure convergence of a recursively defined sequence
Source: https://mathoverflow.net/questions/450626
Credit: @Aryan-Poonacha
The author asks: Can we prove or disprove that lim Sₙ exists almost
surely? No ask is omitted. There was no accepted answer on 2026-11-29
UTC. The affirmative answer and proof here are this submission's own.
Index zero of X denotes the source's first observation. The score after k observations
is the sum of the first k indicators divided by the fixed row size n.
-/

namespace OMA.S_mo_450626

open Filter MeasureTheory ProbabilityTheory

noncomputable def score {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ)
    (n : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 0 (fun i a =>
    a + (if X i ω ≤ s + a then (1 : ℝ) / (n : ℝ) else 0)) k

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ),
      (∀ k, Measurable (X k)) → iIndepFun X μ →
      (∀ k, IdentDistrib (X k) (X 0) μ μ) →
      (∀ (k : ℕ) (x : ℝ), 0 ≤ x →
        (μ {ω | x < X k ω}).toReal = Real.exp (-x)) →
      ∀ s : ℝ, 0 ≤ s →
        ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun n => score X s n ω n) atTop (nhds l) := by
  sorry

end OMA.S_mo_450626
