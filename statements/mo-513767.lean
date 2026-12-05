import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Residually finite just non-virtually-nilpotent quotients

Source: https://mathoverflow.net/questions/513767/just-non-virtually-nilpotent-quotients-in-residually-finite-groups
Credit: @OriRune

Does every finitely generated, residually finite group that is not virtually nilpotent
have a residually finite quotient that is just non-virtually nilpotent?
-/

namespace OMA.S_mo_513767

universe u

/-- A virtually nilpotent group has a nilpotent subgroup of finite index. -/
def VirtuallyNilpotent (G : Type u) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- Proper quotient maps are the quotients by nontrivial normal subgroups. -/
def JustNonVirtuallyNilpotent (G : Type u) [Group G] : Prop :=
  ¬ VirtuallyNilpotent G ∧
    ∀ (N : Subgroup G) (_ : N.Normal), N ≠ ⊥ → VirtuallyNilpotent (G ⧸ N)

theorem main :
    ∀ (G : Type u) [Group G], Group.FG G → Group.ResiduallyFinite G →
      ¬ VirtuallyNilpotent G → ∃ (N : Subgroup G) (_ : N.Normal),
        Group.ResiduallyFinite (G ⧸ N) ∧ JustNonVirtuallyNilpotent (G ⧸ N) := by
  sorry

end OMA.S_mo_513767
