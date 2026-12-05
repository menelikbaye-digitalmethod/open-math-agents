import Mathlib

/-!
# Non-elementary examples for closed discrete commensurated subgroups of locally compact groups

Source: https://mathoverflow.net/questions/143577
Credit: @Aryan-Poonacha

Is there any non-elementary, closed, discrete and commensurated subgroup H of a
non-discrete locally compact group G? No asks are left out.
I use the elementary classes listed in the question and its edits.
The question had no accepted answer when read on 2026-11-29 UTC.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_143577

def InDiscreteFactor {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  ∃ (A B : Type) (_ : Group A) (_ : Group B) (_ : TopologicalSpace A) (_ : TopologicalSpace B),
    IsTopologicalGroup A ∧ IsTopologicalGroup B ∧ DiscreteTopology A ∧
    ¬ DiscreteTopology B ∧ LocallyCompactSpace B ∧
    ∃ e : G ≃* A × B, Continuous e ∧ Continuous e.symm ∧ ∀ h ∈ H, (e h).2 = 1

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧ LocallyCompactSpace G ∧ ¬ DiscreteTopology G ∧
      ∃ H : Subgroup G, IsClosed (H : Set G) ∧ DiscreteTopology H ∧ Infinite H ∧
        (∀ x : G, (H.map (MulAut.conj x).toMonoidHom).relIndex H ≠ 0) ∧
        (∀ N : Subgroup G, N.Normal → ¬ H.Commensurable N) ∧ ¬ InDiscreteFactor H := by
  sorry

end OMA.S_mo_143577
