import Mathlib
/-! # A continuous functional calculus on/positive elements in a Fréchet algebra?
https://mathoverflow.net/questions/236384

Test sufficiency of the stated assumptions already for complex Banach algebras (hence Fréchet algebras). The isometric involution is supplied explicitly. A C*-style real-spectrum calculus for every self-adjoint element must admit a continuous complex algebra homomorphism taking the coordinate to that element.
-/
namespace OMA.S_mo_236384
 theorem main : ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (s : A → A),
 (∀ x, s (s x) = x) → (∀ x y, s (x+y) = s x + s y) → (∀ x y, s (x*y) = s y * s x) → (∀ (c : ℂ) x, s (c • x) = star c • s x) → (∀ x, ‖s x‖ = ‖x‖) → ∀ a, s a = a →
 ∃ φ : C(spectrum ℝ a, ℂ) →ₐ[ℂ] A, Continuous φ ∧ φ ⟨fun t => (t.val : ℂ), by fun_prop⟩ = a := by sorry
end OMA.S_mo_236384
