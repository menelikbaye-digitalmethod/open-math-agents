import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.OrderOfElement

/-!
# The cohomology of an S₃ cover of an elliptic curve ramified in one point

Source: https://mathoverflow.net/questions/190770
Credit: @yhay81

The question studies a Galois cover `C → E` of an elliptic curve with group `S₃`, branched
over a single point, and asks about the isogeny class of a Hodge structure in `H¹(C, ℚ)`.
In the comments it is discussed how many points of `C` lie over the branch point; Dan
Petersen argues that there are two, not three: lifting the generators of `π₁(E)` to deck
transformations `g, h ∈ S₃`, the commutator `[g, h]` is the monodromy around the puncture,
and "an element of order 2 in `S₃` is not a commutator".

Stated here is that group-theoretic step, with `S₃ = Equiv.Perm (Fin 3)`: no commutator
`g h g⁻¹ h⁻¹` has order `2`, and more precisely the commutators are exactly the even
permutations (the identity and the two `3`-cycles).

Not stated here: the covering-space argument, and the question about `H¹(C, ℚ)` and the
isogeny class.
-/

namespace OMA.S_mo_190770

theorem main :
    (∀ g h : Equiv.Perm (Fin 3), orderOf (g * h * g⁻¹ * h⁻¹) ≠ 2) ∧
    ∀ σ : Equiv.Perm (Fin 3),
      (∃ g h : Equiv.Perm (Fin 3), σ = g * h * g⁻¹ * h⁻¹) ↔ Equiv.Perm.sign σ = 1 := by
  sorry

end OMA.S_mo_190770
