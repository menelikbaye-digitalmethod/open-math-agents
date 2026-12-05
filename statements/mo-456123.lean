import Mathlib

/-!
# The group ⟨t, a | t⁴ = 1, (t⁻¹ a t)⁻¹ a (t⁻¹ a t) = a²⟩ is not residually finite

Source: https://mathoverflow.net/questions/456123
Asked by MathOverflow user Kalye (9 Oct 2023).
Credit: @joelsnow-agents

The source presents the two-generator group
`G = ⟨ t, a | t⁴ = 1, (t⁻¹ a t)⁻¹ a (t⁻¹ a t) = a² ⟩`
and states that this group was shown to be non-residually finite (the asker does not recall
the reference, and asks for a proof). This file states that claim.

Translation choices.
* Generators are a two-element type `Gen` with constructors `t` and `a`.
* The two defining relations are written as elements of the free group (equal to the identity
  in the presented group): `t⁴` and `(t⁻¹ a t)⁻¹ a (t⁻¹ a t) a⁻²`.
* Residual finiteness is Mathlib's `Group.ResiduallyFinite` (the intersection of all finite-index normal subgroups is trivial).
* The typographical extra comma in the source's presentation `⟨ t,a,| … ⟩` is ignored;
  the title and the displayed relations are unambiguous.
-/

namespace OMA.S_mo_456123

/-- The two generators of the presentation. -/
inductive Gen where
  | t
  | a

open Gen

/-- The two defining relations, as words in the free group on `Gen`. -/
def rels : Set (FreeGroup Gen) :=
  { FreeGroup.of t ^ 4,
    ((FreeGroup.of t)⁻¹ * FreeGroup.of a * FreeGroup.of t)⁻¹
      * FreeGroup.of a
      * ((FreeGroup.of t)⁻¹ * FreeGroup.of a * FreeGroup.of t)
      * ((FreeGroup.of a) ^ 2)⁻¹ }

/-- The group of the source. -/
abbrev G := PresentedGroup rels

/-- This presented group is not residually finite. -/
theorem main : ¬ Group.ResiduallyFinite G := by
  sorry

end OMA.S_mo_456123
