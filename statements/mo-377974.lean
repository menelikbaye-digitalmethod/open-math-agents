import Mathlib

/-!
# MathOverflow 377974: Complete topological groups in which all subgroups are closed

Source: https://mathoverflow.net/questions/377974
Credit: @YevhenDiachenko0

The post asks four existence questions: is there a complete, nondiscrete (a) topological group,
(b) topological vector space, (c) topological abelian group with linear topology, (d) topological
vector space with linear topology, in which all subgroups (resp. vector subspaces) are closed?
Linear topology (as defined in the post): the open subgroups (resp. open vector subspaces) form a
base of neighbourhoods of zero; for vector spaces the ground field is discrete.
One statement settles all four: there is a single object `A`, an abelian group that is a vector
space over the discrete field `ZMod 2` (scalar multiplications continuous), which is a topological
group, complete for its group uniformity (`IsTopologicalAddGroup.rightUniformSpace`; left, right
and two-sided uniformities agree for abelian groups), Hausdorff, not discrete, has a base of
neighbourhoods of zero made of open subgroups and of open subspaces, and has all subgroups and all
vector subspaces closed.
-/

namespace OMA.S_mo_377974

open Topology

theorem main :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module (ZMod 2) A) (_ : TopologicalSpace A)
      (_ : IsTopologicalAddGroup A),
      @CompleteSpace A (IsTopologicalAddGroup.rightUniformSpace A) ∧ T2Space A ∧
      ¬ DiscreteTopology A ∧
      (∀ c : ZMod 2, Continuous fun x : A => c • x) ∧
      (∀ s ∈ 𝓝 (0 : A), ∃ H : AddSubgroup A, IsOpen (H : Set A) ∧ (H : Set A) ⊆ s) ∧
      (∀ H : AddSubgroup A, IsClosed (H : Set A)) ∧
      (∀ s ∈ 𝓝 (0 : A), ∃ W : Submodule (ZMod 2) A, IsOpen (W : Set A) ∧ (W : Set A) ⊆ s) ∧
      (∀ W : Submodule (ZMod 2) A, IsClosed (W : Set A)) := by
  sorry

end OMA.S_mo_377974
