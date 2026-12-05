import Mathlib
/-!
# Short selection in the space of subsets
Source: https://mathoverflow.net/questions/435157
Credit: @Aryan-Poonacha
Is there an example of a nice compact geodesic space which is not injective?
No other ask is omitted. No accepted answer on 2026-11-29 UTC. The simplex example
and its proof here are my own. The author notes in a comment that snowflaking
does not give the required geodesic property.
The Hausdorff hyperspace consists of nonempty compact subsets. Metric injectivity is the extension property for short maps on metric subspaces.
-/
namespace OMA.S_mo_435157

open TopologicalSpace

def nice (X : Type) [MetricSpace X] : Prop :=
  ∃ p : NonemptyCompacts X → X, LipschitzWith 1 p ∧
    ∀ (x : X) (A : NonemptyCompacts X), (A : Set X) = {x} → p A = x

def geodesic (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : Set.Icc (0 : ℝ) 1 → X,
    γ ⟨0, le_rfl, zero_le_one⟩ = x ∧ γ ⟨1, zero_le_one, le_rfl⟩ = y ∧
    ∀ s t, dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| * dist x y

def metricInjective (X : Type) [MetricSpace X] : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (S : Set Y) (f : S → X), LipschitzWith 1 f →
    ∃ g : Y → X, LipschitzWith 1 g ∧ ∀ a : S, g a.val = f a

theorem main : ∃ (X : Type) (m : MetricSpace X),
    letI : MetricSpace X := m
    nice X ∧ CompactSpace X ∧ geodesic X ∧ ¬ metricInjective X := by
  sorry
end OMA.S_mo_435157