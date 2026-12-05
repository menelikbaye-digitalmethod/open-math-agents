import Mathlib

/-!
# $\mathrm{Out}(F_{2})=\mathrm{GL}_{2}(\mathbb{Z})$, but $F_{2}=\Gamma(2)$

Source: https://mathoverflow.net/questions/398568
Credit: @yhay81

The question starts from two facts it takes as known. The first one is that the free group
`F₂` on two generators is isomorphic to the principal congruence subgroup `Γ(2) ≤ SL₂(ℤ)`
(the matrices congruent to the identity modulo `2`). That claim is stated here, with `Γ(2)`
as the subgroup `CongruenceSubgroup.Gamma 2` of `SL(2, ℤ)`, exactly as the question writes it.

Not stated here: the second fact (`Out(F₂) ≅ GL₂(ℤ)`, which is classical) and the actual
request of the question, a direct description of the outer action of `GL₂(ℤ)` on `F₂`, which
is not a precise mathematical claim.
-/

namespace OMA.S_mo_398568

theorem main : Nonempty (FreeGroup (Fin 2) ≃* CongruenceSubgroup.Gamma 2) := by
  sorry

end OMA.S_mo_398568
