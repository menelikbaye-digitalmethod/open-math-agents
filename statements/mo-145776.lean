import Mathlib
/-! # When is it possible to split a non-linear operator into a composition of a linear and local one?
https://mathoverflow.net/questions/145776 -/
namespace OMA.S_mo_145776
open MeasureTheory
noncomputable abbrev H (n : ℕ) := Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
def agree {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) (u v : H n) : Prop := ∀ᵐ x ∂volume, x ∈ s → u x = v x
def Local {n k : ℕ} (C : (Fin k → H n) → H n) : Prop := ∀ u v s, MeasurableSet s → (∀ i, agree s (u i) (v i)) → agree s (C u) (C v)
def Fits {n k : ℕ} (A : H n → H n) (B : H n →ₗ[ℝ] (Fin k → H n)) (u : Fin k → H n) (y : H n) : Prop := ∀ f s, MeasurableSet s → (∀ i, agree s (u i) (B f i)) → agree s y (A f)
theorem main : ∀ (n k : ℕ), 0 < n → 0 < k → ∀ (A : H n → H n) (B : H n →ₗ[ℝ] (Fin k → H n)),
 (∃ C : (Fin k → H n) → H n, Local C ∧ ∀ f, C (B f) = A f) ↔ ∀ u, ∃ y, Fits A B u y := by sorry
end OMA.S_mo_145776
