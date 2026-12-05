import Mathlib

/-!
# The Frobenius quotient of a profinite group splits

Source: https://mathoverflow.net/questions/458265

This is the equivalent profinite formulation in the edited question.
For the absolute Galois group of a p-adic field, the quotient by inertia
is the profinite completion of the infinite cyclic group. Any lift of
its canonical generator gives a section, by the universal property of
profinite completion and the density of the infinite cyclic subgroup.
-/

namespace OMA.S_mo_458265

open CategoryTheory ProfiniteGrp

abbrev InfiniteCyclic : GrpCat := GrpCat.of (Multiplicative ℤ)
noncomputable abbrev CompletedCyclic : ProfiniteGrp :=
  ProfiniteCompletion.completion InfiniteCyclic

noncomputable def generator : CompletedCyclic :=
  ProfiniteCompletion.etaFn InfiniteCyclic (Multiplicative.ofAdd (1 : ℤ))

theorem main :
    ∀ (G : ProfiniteGrp) (q : G ⟶ CompletedCyclic) (g : G), q g = generator →
      ∃ s : CompletedCyclic ⟶ G, s ≫ q = 𝟙 CompletedCyclic ∧ s generator = g := by
  sorry

end OMA.S_mo_458265
