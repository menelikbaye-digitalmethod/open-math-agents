import Mathlib
/-! # Better Sobolev inequality under doubling and Poincaré?
https://mathoverflow.net/questions/185363

Compact obstruction, taking the allowed subset Y = X. We retain only the consequences of regularity, the Dirichlet contraction property and strong locality needed in the proof. Continuous form-domain functions are uniformly dense, their unit contractions belong to the domain, and the form vanishes on a constant tested against itself. The constant need not be assumed to belong to the domain.
-/
namespace OMA.S_mo_185363
open MeasureTheory
noncomputable def lhs {X : Type*} [MeasurableSpace X] (μ : Measure X) (N : ℝ) (u : X → ℝ) := (∫ x, |u x| ^ (2*N/(N-2)) ∂μ) ^ ((N-2)/N)
noncomputable def factor {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) (N : ℝ) := Metric.diam (Set.univ : Set X) ^ 2 / (μ.real Set.univ) ^ (2/N)
theorem main : ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ] (N : ℝ), 2 < N → ∀ (V : Submodule ℝ (X → ℝ)) (E : (X → ℝ) → ℝ),
 (∀ f : C(X, ℝ), ∀ ε : ℝ, 0 < ε → ∃ g : C(X, ℝ), (g : X → ℝ) ∈ V ∧ ∀ x, |g x - f x| < ε) →
 (∀ u ∈ V, (fun x => min 1 (max 0 (u x))) ∈ V) →
 (∀ c : ℝ, (fun _ : X => c) ∈ V → E (fun _ : X => c) = 0) →
 (¬ ∃ C : ℝ, ∀ u ∈ V, HasCompactSupport u → lhs μ N u ≤ C * factor μ N * E u) ∧
 (¬ ∃ C : ℝ, ∀ u ∈ V, ∀ k : ℝ, lhs μ N (fun x => max (u x-k) 0) ≤ C * factor μ N * E (fun x => max (u x-k) 0)) := by sorry
end OMA.S_mo_185363
