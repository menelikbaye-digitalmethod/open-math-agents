import Mathlib.GroupTheory.Solvable
import Mathlib.Order.Atoms

/-!
# Infinite groups containing maximal subgroups that are abelian

Source: https://mathoverflow.net/questions/165316

Does the stated finite-group conclusion extend to every infinite group with an
abelian maximal proper subgroup? Maximality is taken in the lattice of all
subgroups. The derived series starts with the whole group at index zero, so
its third term is the second derived subgroup.
-/

namespace OMA.S_mo_165316

universe u

theorem main :
    ∀ (G : Type u) [Group G] [Infinite G],
      (∃ M : Subgroup G, IsCoatom M ∧ IsMulCommutative M) →
        Group.IsSolvable G ∧ derivedSeries G 2 = ⊥ := by sorry

end OMA.S_mo_165316
