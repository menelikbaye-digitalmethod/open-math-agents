import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Centralizer of each element of a subgroup contained in the normalizer of the subgroup

Source: https://mathoverflow.net/questions/439386 (asked in January 2023).
Credit: @yhay81

The question asks for all pairs `(G, H)`, with `G` almost simple and `H ≤ G` core-free, such
that `C_G(x) ≤ N_G(H)` for every `x ∈ H` with `x ≠ 1`. The comment on the question remarks
that this set of pairs includes every pair where `H` is a TI-subgroup of `G`, that is, every
conjugate `g H g⁻¹` either equals `H` or meets `H` trivially.

Stated here: that remark, for an arbitrary group `G` (no finiteness, almost simplicity or
core-freeness is needed): if `H` is a TI-subgroup of `G`, then the centralizer of every
nontrivial `x ∈ H` is contained in the normalizer of `H`.

Not stated here: the classification the question asks for.
-/

namespace OMA.S_mo_439386

/-- The conjugate subgroup `g H g⁻¹`. -/
def conjSub {G : Type*} [Group G] (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

/-- `H` is a TI-subgroup (trivial intersection subgroup) of `G`: each conjugate of `H`
either meets `H` trivially or equals `H`. -/
def IsTI {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ g : G, H ⊓ conjSub g H = ⊥ ∨ conjSub g H = H

/-- If `H` is a TI-subgroup, then `C_G(x) ≤ N_G(H)` for every `x ∈ H`, `x ≠ 1`. -/
theorem main :
    ∀ (G : Type) [Group G] (H : Subgroup G), IsTI H →
      ∀ x ∈ H, x ≠ 1 → Subgroup.centralizer {x} ≤ Subgroup.normalizer (H : Set G) := by
  sorry

end OMA.S_mo_439386
