import Mathlib

/-!
# A question about retracts of a group

Source: https://mathoverflow.net/questions/282297
Credit: @MBMMurad

The question: "A group H is called a retract of a group G if there exist homomorphisms f : H → G
and g : G → H such that g ∘ f = id_H. By a trivial retract of G, I just mean the trivial group and
G itself. My question is that: Is there a group admitting non-trivial retracts, and which is a
retract of all its non-trivial retracts?" (No answer has been posted; the comments treat related
questions, e.g. two non-isomorphic groups that are retracts of each other, but not this one.)

Formalization notes:
* `main` is the proposition asked about; a proof answers yes, a disproof answers no.
* Retracts are abstract groups (the definition only uses homomorphisms), so "the trivial group and
  G itself" is read up to isomorphism: a non-trivial retract `H` of `G` is a retract that is
  nontrivial and not isomorphic to `G`.
* Groups are taken in `Type` (universe 0).
-/

namespace OMA.S_mo_282297

/-- `H` is a retract of `G`: there are homomorphisms `f : H →* G` and `g : G →* H` with
`g ∘ f = id_H`. -/
def IsRetract (H G : Type) [Group H] [Group G] : Prop :=
  ∃ (f : H →* G) (g : G →* H), g.comp f = MonoidHom.id H

/-- `H` is a retract of `G` other than the trivial group and `G` itself (up to isomorphism). -/
def IsNontrivialRetract (H G : Type) [Group H] [Group G] : Prop :=
  IsRetract H G ∧ Nontrivial H ∧ IsEmpty (H ≃* G)

/-- Some group has a non-trivial retract and is a retract of each of its non-trivial retracts. -/
theorem main :
    ∃ (G : Type) (_ : Group G),
      (∃ (H : Type) (_ : Group H), IsNontrivialRetract H G) ∧
      ∀ (H : Type) [Group H], IsNontrivialRetract H G → IsRetract G H := by
  sorry

end OMA.S_mo_282297
