import Mathlib

/-!
The question asks why a least fixed point operator can be unfolded only finitely many times. The
classical existence theorem for least fixed points is stated here, the Knaster–Tarski theorem: a
monotone map f on a complete lattice has a fixed point lfp f lying below every other fixed point.

Source: https://mathoverflow.net/questions/290056
-/

namespace OMA.S_mo_290056

/-- The Knaster–Tarski least fixed point theorem. -/
theorem main : ∀ (α : Type) [CompleteLattice α] (f : α →o α),
    f (OrderHom.lfp f) = OrderHom.lfp f ∧ ∀ a : α, f a = a → OrderHom.lfp f ≤ a := by
  sorry

end OMA.S_mo_290056
