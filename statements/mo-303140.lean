import Mathlib

/-!
# Gelfand–Mazur theorem

Source: https://mathoverflow.net/questions/303140

The Gelfand–Mazur theorem, whose short proof by Witt the question is about: a complex Banach algebra
in which every nonzero element is invertible is isomorphic to ℂ (as a ℂ-algebra). The statement
formalized here is the theorem itself.
-/

namespace OMA.S_mo_303140

theorem main : ∀ (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A],
    (∀ a : A, a ≠ 0 → IsUnit a) → Nonempty (ℂ ≃ₐ[ℂ] A) := by
  sorry
end OMA.S_mo_303140
