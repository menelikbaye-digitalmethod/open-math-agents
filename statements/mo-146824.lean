import Mathlib
/-! # Positivity of a complex polarization
Source: https://mathoverflow.net/questions/146824

Pointwise contraction criterion in coordinates adapted to a compatible complex
structure. E and F are the positive and negative summands; the diagonal of the
Hermitian form is ‖x‖² - ‖y‖². N is the subspace by which the form descends
(in the application, the intersection with the conjugate polarization).
-/
namespace OMA.S_mo_146824
theorem main : ∀
 (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
 [NormedAddCommGroup F] [InnerProductSpace ℂ F]
 [FiniteDimensional ℂ E] [FiniteDimensional ℂ F],
 (P : Submodule ℂ (E × F)) →
 (hdim : Module.finrank ℂ P = Module.finrank ℂ E) →
 (N : Submodule ℂ P) → (hbar : (P ⧸ N) → ℝ) →
 (hdesc : ∀ p : P, hbar (N.mkQ p) = ‖(p : E × F).1‖ ^ 2 - ‖(p : E × F).2‖ ^ 2) →
 ((∀ z, 0 ≤ hbar z) ↔
 ∃ A : E →ₗ[ℂ] F, (∀ x, ‖A x‖ ≤ ‖x‖) ∧
   ∀ x y, (x, y) ∈ P ↔ y = A x) := by sorry
end OMA.S_mo_146824
