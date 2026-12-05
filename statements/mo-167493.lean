import Mathlib
/-! # Which functions can be approximated by piecewise constant functions?
https://mathoverflow.net/questions/167493

The proposed BV characterization, specialized to the bounded connected domain (0,1).
We use representatives modulo equality almost everywhere. -/
namespace OMA.S_mo_167493
open MeasureTheory Set
abbrev D : Set ℝ := Ioo 0 1
def Nice (f : ℝ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (a : Fin n → ℝ) (U : Fin n → Set ℝ), (∀ i, IsOpen (U i) ∧ IsConnected (U i) ∧ U i ⊆ D) ∧ ∀ᵐ x ∂volume.restrict D, |f x - ∑ i, (U i).indicator (fun _ => a i) x| ≤ ε
theorem main : ∀ f : ℝ → ℝ, MemLp f ⊤ (volume.restrict D) → (Nice f ↔ ∃ g : ℝ → ℝ, f =ᵐ[volume.restrict D] g ∧ BoundedVariationOn g D) := by sorry
end OMA.S_mo_167493
