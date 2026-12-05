import Mathlib
/-! # Reachability for Markov process, continuous time
https://mathoverflow.net/questions/72370 -/
namespace OMA.S_mo_72370
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
abbrev E (n : ℕ) := Fin n → ℝ
noncomputable def step (m : ℕ) : ℝ := (1/2 : ℝ)^m
noncomputable def bell {n : ℕ} (K : Kernel (E n) (E n)) (A : Set (E n)) [DecidablePred (· ∈ A)] : ℕ → E n → ℝ≥0∞
| 0, x => if x ∈ A then 1 else 0
| k+1, x => if x ∈ A then 1 else ∫⁻ y, bell K A k y ∂(K x)
/-- The deterministic-time Markov property is expressed on measurable future skeleton events. -/
theorem main : ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : E n → Measure Ω) [∀ x, IsProbabilityMeasure (P x)] (X : ℝ → Ω → E n) (K : ℝ → Kernel (E n) (E n)) (A : Set (E n)) [DecidablePred (· ∈ A)], IsOpen A → (∀ t, Measurable (X t)) → (∀ x, ∀ᵐ w ∂P x, X 0 w = x) → (∀ w t, 0 ≤ t → ContinuousWithinAt (fun s => X s w) (Ici t) t) → (∀ (h : ℝ), 0 < h → ∀ x (B : Set (ℕ → E n)), MeasurableSet B → P x {w | (fun i : ℕ => X (((i:ℝ)+1)*h) w) ∈ B} = ∫⁻ y, P y {w | (fun i : ℕ => X ((i:ℝ)*h) w) ∈ B} ∂(K h x)) → ∀ x, P x {w | ∃ t : ℝ, 0 ≤ t ∧ X t w ∈ A} = ⨆ m : ℕ, ⨆ k : ℕ, bell (K (step m)) A k x := by sorry
end OMA.S_mo_72370
