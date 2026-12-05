import Mathlib
/-! # A quantitative version of Pełczyński's property (V*) — Question 2
https://mathoverflow.net/questions/230832 -/
namespace OMA.S_mo_230832
open Filter Set Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
abbrev D (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := StrongDual ℝ E
noncomputable def J (x : X) : WeakDual ℝ (D X) := (WeakDual.toStrongDual.symm) (NormedSpace.inclusionInDoubleDual ℝ X x)
noncomputable def wk (T : Y →L[ℝ] X) : ENNReal := ⨆ z ∈ closure (J '' (T '' Metric.closedBall 0 1)), ⨅ x : X, edist (WeakDual.toStrongDual z) (NormedSpace.inclusionInDoubleDual ℝ X x)
noncomputable def ucAdj (T : Y →L[ℝ] X) : ENNReal := ⨆ (f : ℕ → D X) (_ : ∀ n, ‖f n‖ ≤ 1) (_ : ∀ g : D (D X), Summable fun n => ‖g (f n)‖), limsup (fun n => ‖(f n).comp T‖ₑ) atTop
noncomputable def ca (x : ℕ → X) : ENNReal := ⨅ n : ℕ, ⨆ k ≥ n, ⨆ l ≥ n, edist (x k) (x l)
noncomputable def delta (x : ℕ → X) : ENNReal := EMetric.diam (WeakDual.toStrongDual '' {z | MapClusterPt z atTop (J ∘ x)})
theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X], (∃ C : NNReal, 0 < C ∧ ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : Y →L[ℝ] X), wk T ≤ C * ucAdj T) → ∃ C : NNReal, 0 < C ∧ ∀ x : ℕ → X, Bornology.IsBounded (range x) → ca x ≤ C * delta x := by sorry
end OMA.S_mo_230832
