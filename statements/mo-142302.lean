import Mathlib.Data.Finset.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Proving amenability of an extension by using paradoxical decompositions

Source: https://mathoverflow.net/questions/142302

A paradoxical decomposition identifies two labelled copies of a group with the group itself
by finitely many piecewise left translations. The pieces on each copy are indexed by the
translation used. Their images partition the group, and the inverse translations send the
pieces from each label back to a full copy of the group. The equivalent convention allowing
unused points in the group uses an injection in place of the bijection. The equivalence follows
by applying Schröder–Bernstein with the inclusion into the first copy as the reverse map and
adding the identity to the allowed translations.

The question asks whether a paradoxical decomposition of an arbitrary group forces one in
its quotient by a normal subgroup or in the normal subgroup itself.
-/

namespace OMA.S_mo_142302

/-- Two copies of `G` can be put in bijection with `G` by finitely many left translations. -/
def Paradoxical (G : Type*) [Group G] : Prop :=
  ∃ (translations : Finset G) (f : Bool × G ≃ G),
    ∀ p : Bool × G, ∃ g ∈ translations, g * p.2 = f p

/-- A paradoxical group has a paradoxical quotient or a paradoxical normal subgroup. -/
theorem main : ∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
    Paradoxical G → Paradoxical (G ⧸ N) ∨ Paradoxical N := by
  sorry

end OMA.S_mo_142302
