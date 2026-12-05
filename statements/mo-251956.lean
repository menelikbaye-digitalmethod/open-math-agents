import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Complex.Basic

/-!
# When a complex representation which is free on the complement of the origin does exist?

Source: https://mathoverflow.net/questions/251956.
Credit: @yhay81

The question asks for which finite groups there is a complex representation that is free on the
complement of the origin, i.e. which finite matrix groups `G ⊂ GLₙ(ℂ)` have `A - I` invertible for
every `A ≠ I` in `G`. It states: "For Abelian groups only cyclic groups satisfy this property."

Stated here: that claim, in the direction that needs proof. If `G` is a finite commutative
subgroup of `GLₙ(ℂ)`, `n ≥ 1`, such that `A - I` is invertible for every `A ≠ I` in `G`, then `G`
is cyclic. (Conversely every finite cyclic group has such a representation, e.g. `n = 1` by a
primitive root of unity; that direction is not stated here.)

Not stated here: the actual question for nonabelian groups (the comments identify these groups as
the Frobenius complements).
-/

namespace OMA.S_mo_251956

/-- A finite commutative fixed-point-free subgroup of `GLₙ(ℂ)` is cyclic. -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)), Finite G →
      (∀ a ∈ G, ∀ b ∈ G, a * b = b * a) →
      (∀ A ∈ G, A ≠ 1 → IsUnit ((A : Matrix (Fin n) (Fin n) ℂ) - 1)) →
      IsCyclic G := by
  sorry

end OMA.S_mo_251956
