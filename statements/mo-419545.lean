import Mathlib

namespace OMA.S_mo_419545

/--
Title: First Chern form of line subbundle

Source: https://mathoverflow.net/questions/419545

The asserted prerequisite for the Chern-form comparison is false on the whole
of the total space over any nonempty base. A point of `Sigma V` is a pair
`(z,v)` with `v` in the fiber `V z`, and the fiber of the pullback there is
`V z`. Any proposed holomorphic line subbundle would, in particular, give the
indicated family of one-dimensional subspaces, without needing its regularity
or any Hermitian metric for this obstruction.
-/
theorem main :
    ∀ (X : Type*) (V : X → Type*) [Nonempty X]
      [∀ z, AddCommGroup (V z)] [∀ z, Module ℂ (V z)],
      ¬ ∃ L : (p : Sigma V) → Submodule ℂ (V p.1),
        (∀ p : Sigma V, L p = Submodule.span ℂ ({p.2} : Set (V p.1))) ∧
        (∀ p : Sigma V, Module.finrank ℂ (L p) = 1) := by
  sorry

end OMA.S_mo_419545
