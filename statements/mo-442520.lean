import Mathlib

/-! # Nonidentity local analytic involutions commuting with the exponential
https://mathoverflow.net/questions/442520
-/
namespace OMA.S_mo_442520

theorem main : ¬ ∃ (D : Set ℂ) (f : ℂ → ℂ),
    IsOpen D ∧ Bornology.IsBounded D ∧ IsConnected D ∧
    Nonempty (Circle ≃ₜ ↥(frontier D)) ∧ AnalyticOnNhd ℂ f D ∧
    (∃ z ∈ D, f z ≠ z) ∧ Set.MapsTo f D D ∧ Set.MapsTo Complex.exp D D ∧
    (∀ z ∈ D, f (f z) = z ∧ f (Complex.exp z) = Complex.exp (f z)) := by sorry
end OMA.S_mo_442520
