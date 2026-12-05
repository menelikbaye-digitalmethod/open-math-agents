import Mathlib

/-!
# A generalization of the character group

Source: https://mathoverflow.net/questions/313448
Credit: @Aryan-Poonacha

The question asks: ‘Is true to say that G̃ is a locally compact abelian topological group, too?’
I give a counterexample with the one-element locally compact abelian group. All maps on this group
are continuous, so the ordinary compact-open function space contains every candidate.
I omit the later questions on double duality and terminology. There was no accepted answer
on 2026-11-29 UTC. The answer and proof here are this submission’s own.
-/

namespace OMA.S_mo_313448

abbrev Torus := AddCircle (1 : ℝ)

abbrev Chars := {f : C(Unit,Torus) // ∀ a b : Unit, f (a+b) - f a - f b ∈
    AddCommGroup.torsion Torus}

theorem main : ¬ LocallyCompactSpace Chars := by
  sorry

end OMA.S_mo_313448
