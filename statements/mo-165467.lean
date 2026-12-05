import Mathlib

/-!
# Finitely presented group in which every element is conjugate to its square

Source: https://mathoverflow.net/questions/165467 (Igor Belegradek, 7 May 2014).
Credit: @tlehman

Question: does there exist a nontrivial finitely presented group in which every element is
conjugate to its square?

The statement below is the affirmative answer. The source page records that finitely generated
examples exist (Osin constructed a finitely generated infinite torsion-free group in which all
nontrivial elements are conjugate), so finite presentability is the whole content of the
question. The question has no accepted answer on the source page.

Conventions. Finitely presented is Mathlib's `Group.IsFinitelyPresented`. Conjugacy is Mathlib's
`IsConj`. The group lives in `Type`: a finitely presented group is countable, so this loses
nothing.
-/

namespace OMA.S_mo_165467

theorem main : ∃ (G : Type) (_ : Group G),
    Nontrivial G ∧ Group.IsFinitelyPresented G ∧ ∀ g : G, IsConj g (g ^ 2) := by
  sorry

end OMA.S_mo_165467
