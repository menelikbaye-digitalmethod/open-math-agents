import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Are the symmetric groups integrable as Hopf algebras?

Source: https://mathoverflow.net/questions/362768
Credit: @yhay81

The source calls a group `H` an integral of a group `G` when the commutator subgroup `H'` is
isomorphic to `G`, calls `G` non-integrable when it has no integral, and states as known
background (attributed to B. H. Neumann, 1956) that the smallest non-integrable finite group is
the symmetric group `S_3`. The part stated here is that `S_3` is non-integrable: no group `H`
has a commutator subgroup isomorphic to `S_3`. The quantifier runs over all groups `H`, finite
or not. Mathlib's commutator `p * q * p⁻¹ * q⁻¹` differs from the source's `g⁻¹ h⁻¹ g h`, but
both generate the same subgroup `H'`.

Not stated here: that `S_3` is the smallest non-integrable finite group, that `S_n` is
non-integrable for every `n ≥ 3`, and the source's actual question about integrability of the
Hopf algebras `ℂ S_n`.
-/

namespace OMA.S_mo_362768

/-- `S_3` is non-integrable: no group has a commutator subgroup isomorphic to `S_3`. -/
theorem main : ∀ (H : Type) [Group H], IsEmpty (commutator H ≃* Equiv.Perm (Fin 3)) := by
  sorry

end OMA.S_mo_362768
