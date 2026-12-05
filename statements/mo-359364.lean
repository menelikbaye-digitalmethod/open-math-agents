import Mathlib

namespace OMA.S_mo_359364
open CategoryTheory Abelian

/-- Membership in the intersection of the left and right first Ext-orthogonals. -/
def InBoth (R : Type*) [Ring R] (M X : ModuleCat R) : Prop :=
  Subsingleton (Ext M X 1) ∧ Subsingleton (Ext X M 1)

/--
Title: Intersection of left and right orthogonals of a module.
Source: https://mathoverflow.net/questions/359364

Homological properties of the intersection: it is extension-closed and
closed under direct summands (indeed retracts). These properties hold over
any ring, so in particular over every commutative Noetherian Gorenstein
local ring in the question. No Gorenstein hypothesis is needed for these
properties. Vanishing of an Ext group is expressed by `Subsingleton`.
-/
theorem main :
    ∀ (R : Type*) [Ring R] (M : ModuleCat R),
      (∀ (S : ShortComplex (ModuleCat R)), S.ShortExact →
        InBoth R M S.X₁ → InBoth R M S.X₃ → InBoth R M S.X₂) ∧
      (∀ (X Y : ModuleCat R), Retract X Y →
        InBoth R M Y → InBoth R M X) := by
  sorry

end OMA.S_mo_359364
