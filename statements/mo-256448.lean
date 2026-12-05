import Mathlib

/-!
# Distance measures between Boolean algebra homomorphisms

Source: https://mathoverflow.net/questions/256448
Credit: @marcusbuffett

The pointwise symmetric differences measure the change between Boolean
algebra homomorphisms. Compare changes by their common upper bounds in
the target algebra, so that no completeness assumption is needed.
To impose the constraint that the image of x lies below the image of y,
the least achievable common upper bound is the original image of x \ y.
The constraint is feasible exactly when x \ y is not the top element,
for a nontrivial target algebra.
-/

namespace OMA.S_mo_256448

theorem main :
    ∀ (A B : Type) [BooleanAlgebra A] [BooleanAlgebra B] [Nontrivial B]
      (h : BoundedLatticeHom A B) (x y : A) (b : B),
      (∃ g : BoundedLatticeHom A B, g x ≤ g y ∧ ∀ z, symmDiff (h z) (g z) ≤ b) ↔
        x \ y ≠ ⊤ ∧ h (x \ y) ≤ b := by
  sorry

end OMA.S_mo_256448
