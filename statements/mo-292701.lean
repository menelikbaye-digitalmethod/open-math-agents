import Mathlib

/-!
Phil. Z asks for a polynomial over the rationals and at least three nonempty
classes. Distinct input colors must force the single color missing from the inputs.
Source: https://mathoverflow.net/q/292701
-/

namespace OMA.S_mo_292701

theorem main : ∃ (k : ℕ) (_ : 2 ≤ k) (f : MvPolynomial (Fin k) ℚ) (color : ℚ → Fin (k+1)),
    Function.Surjective color ∧ ∀ a : Fin k → ℚ, Function.Injective (color ∘ a) →
    ∀ i, color (MvPolynomial.eval a f) ≠ color (a i) := by sorry

end OMA.S_mo_292701
