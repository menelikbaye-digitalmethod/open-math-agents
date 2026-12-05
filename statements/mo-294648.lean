import Mathlib
/-! # Representing meet-semilattices with vector spaces of specified dimensions
https://mathoverflow.net/questions/294648

Negative answer to the sufficiency question, even for the Boolean lattice on four generators (hence a modular Arguesian lattice), over every field.
-/
namespace OMA.S_mo_294648
abbrev L := Finset (Fin 4)
theorem main : ∀ K : Type*, [Field K] → ∃ n : L → ℕ, Monotone n ∧
    (∀ a b, n a + n b ≤ n (a ⊔ b) + n (a ⊓ b)) ∧
    ∀ (E : Type*) [AddCommGroup E] [Module K E], ¬ ∃ V : L → Submodule K E,
      (∀ a, FiniteDimensional K (V a)) ∧ (∀ a, Module.finrank K (V a) = n a) ∧
      (∀ a b, V (a ⊓ b) = V a ⊓ V b) := by sorry
end OMA.S_mo_294648
