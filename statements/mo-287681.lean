import Mathlib
/-! # What do we necessarily need for the image of a domain of holomorphy to be a domain of holomorphy?
https://mathoverflow.net/questions/287681
-/
namespace OMA.S_mo_287681
open Set
/-- The relative hull, expressed using all real upper bounds (also covering the empty compact). -/
def hull (D : Set ℂ) (F : Set (ℂ → ℂ)) (K : Set ℂ) : Set ℂ :=
 {z | z ∈ D ∧ ∀ g ∈ F, ∀ r : ℝ, (∀ w ∈ K, ‖g w‖ ≤ r) → ‖g z‖ ≤ r}
def convexFor (D : Set ℂ) (F : Set (ℂ → ℂ)) : Prop :=
 ∀ K ⊆ D, IsCompact K → IsCompact (hull D F K)
def holDomain (D : Set ℂ) : Prop := IsOpen D ∧ IsConnected D ∧ convexFor D {g | DifferentiableOn ℂ g D}
/-- Biholomorphicity is not necessary. More generally a homeomorphic change of variables transporting the test classes preserves relative convexity. -/
theorem main : (∃ (D : Set ℂ) (f : ℂ → ℂ), holDomain D ∧ DifferentiableOn ℂ f D ∧ holDomain (f '' D) ∧ ¬ InjOn f D) ∧
 (∀ (D : Set ℂ) (F G : Set (ℂ → ℂ)) (e : ℂ ≃ₜ ℂ), F = (fun g => g ∘ e) '' G → convexFor D F → convexFor (e '' D) G) := by sorry
end OMA.S_mo_287681
