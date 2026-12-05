import Mathlib
/-! # Tchebychev coordinates on hyperbolic space
https://mathoverflow.net/questions/288040 -/
namespace OMA.S_mo_288040
open MeasureTheory Set
open scoped ENNReal
abbrev E (m : ℕ) := ℝ × (Fin (m+1) → ℝ)
noncomputable def axis (m : ℕ) : Option (Fin (m+1)) → E m
| none => (1,0)
| some i => (0,Pi.single i 1)
noncomputable def hyperVol {m : ℕ} (U : Set (E m)) := ∫⁻ y : ℝ, ENNReal.ofReal (1 / y^(m+2)) * volume {x : Fin (m+1) → ℝ | (y,x) ∈ U}
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ D U : Set (E m), IsOpen D ∧ IsOpen U ∧ (∀ p ∈ U, 0 < p.1) ∧ hyperVol U = ∞ ∧ ∃ F G : E m → E m, ContDiffOn ℝ (⊤ : ℕ∞) F D ∧ ContDiffOn ℝ (⊤ : ℕ∞) G U ∧ MapsTo F D U ∧ MapsTo G U D ∧ LeftInvOn G F D ∧ LeftInvOn F G U ∧ ∀ p ∈ D, ∀ i, let v := deriv (fun s : ℝ => F (p + s • axis m i)) 0; v.1^2 + (∑ j, (v.2 j)^2) = (F p).1^2 := by sorry
end OMA.S_mo_288040
