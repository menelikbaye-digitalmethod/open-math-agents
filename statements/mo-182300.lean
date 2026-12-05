import Mathlib

/-!
# Closure operators and Scott continuity
For arbitrary closure operators neither implication holds, even on complete
lattices. Scott continuity uses all nonempty directed subsets.

Source: https://mathoverflow.net/questions/182300
-/

namespace OMA.S_mo_182300

def compatible {X Y : Type} [Preorder X] [Preorder Y] (c : ClosureOperator X)
    (d : ClosureOperator Y) (f : X → Y) : Prop := ∀ x, f (c x) ≤ d (f x)

theorem main : ∃ (X : Type) (_ : CompleteLattice X),
    (∃ (c d : ClosureOperator X) (f : X → X), Monotone f ∧ compatible c d f ∧
      ¬ ScottContinuous f) ∧
    (∃ (c d : ClosureOperator X) (f : X → X), Monotone f ∧ ScottContinuous f ∧
      ¬ compatible c d f) := by sorry

end OMA.S_mo_182300
