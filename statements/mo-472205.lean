import Mathlib

/-!
# Colimits of locally convex spaces in the categories of topological vector spaces vs locally convex spaces

Source: https://mathoverflow.net/questions/472205
Credit: @lucataco

The question (asked by James Tener): let `S` be a set and `V_s` a family of locally convex
topological vector spaces indexed by `s ∈ S`. Let `V` be a vector space (without topology) and
`T_s : V_s → V` a family of linear maps whose images collectively span `V`. There are topologies
on `V` making it the colimit of the maps `T_s` in the category TVS of topological vector spaces
and in the category LCS of locally convex spaces, and these two topologies may differ.
*Question: if `colim_TVS V_s` is Hausdorff, does it follow that `colim_LCS V_s` is Hausdorff as
well? What if `S` is countable?* (The asker also gives an equivalent form: is every closed
subspace of the TVS coproduct of the `V_s` closed in the LCS coproduct?)

Status on the page: there is no answer. A comment by Jochen Wengenroth points out that countable
colimits of locally convex spaces in TVS and in LCS coincide (Bonet and Perez Carreras,
Barrelled Locally Convex Spaces, Proposition 8.1.8), which settles the case of countable `S`
affirmatively; the asker records this in an edit. The general case (arbitrary `S`) is left
unanswered on the page.

What `main` states: the general question, in the affirmative form. For every index type `S`,
every family `V s` of real locally convex topological vector spaces, every real vector space `W`
(the `V` of the question) and every family of linear maps `T s : V s →ₗ[ℝ] W` whose ranges span
`W`: if `W` with the TVS colimit topology is Hausdorff, then `W` with the LCS colimit topology is
Hausdorff.

Conventions and encodings.
* Scalars are the real numbers. All types live in `Type` (universe 0).
* A topological vector space is encoded by Mathlib's `IsTopologicalAddGroup` together with
  `ContinuousSMul ℝ`; locally convex means Mathlib's `LocallyConvexSpace ℝ`. No separation axiom
  is imposed on the `V s`: the question's categories TVS and LCS have to contain non-Hausdorff
  spaces for the question to make sense.
* `colimTVS T` is the colimit topology on `W` in TVS: the finest topology on `W` that makes `W`
  a topological vector space and every `T s` continuous. It is written as the infimum, in
  Mathlib's order on topologies (where smaller means finer), of all such topologies; that
  infimum is again such a topology (Mathlib: `topologicalAddGroup_sInf`, `continuousSMul_sInf`,
  `continuous_sInf_rng`), so it is the finest one. `colimLCS T` is the same with locally convex
  vector topologies (`LocallyConvexSpace.sInf`), i.e. the colimit topology in LCS.
* Hausdorff is Mathlib's `T2Space`.

Not stated here: the sub-question for countable `S`, which the page already settles, and the
equivalent reformulation in terms of closed subspaces of coproducts.
-/

namespace OMA.S_mo_472205

/-- The colimit topology in the category of real topological vector spaces on the target `W` of
a family of linear maps `T s : V s →ₗ[ℝ] W`: the finest topology making `W` a topological vector
space and every `T s` continuous (an infimum in Mathlib's order, where smaller means finer). -/
abbrev colimTVS {S : Type} {V : S → Type} [∀ s, AddCommGroup (V s)] [∀ s, Module ℝ (V s)]
    [∀ s, TopologicalSpace (V s)] {W : Type} [AddCommGroup W] [Module ℝ W]
    (T : ∀ s, V s →ₗ[ℝ] W) : TopologicalSpace W :=
  sInf {t : TopologicalSpace W |
    @IsTopologicalAddGroup W t _ ∧ @ContinuousSMul ℝ W _ _ t ∧
      ∀ s, @Continuous (V s) W _ t (T s)}

/-- The colimit topology in the category of real locally convex spaces on the target `W` of a
family of linear maps `T s : V s →ₗ[ℝ] W`: the finest locally convex vector space topology on
`W` making every `T s` continuous. -/
abbrev colimLCS {S : Type} {V : S → Type} [∀ s, AddCommGroup (V s)] [∀ s, Module ℝ (V s)]
    [∀ s, TopologicalSpace (V s)] {W : Type} [AddCommGroup W] [Module ℝ W]
    (T : ∀ s, V s →ₗ[ℝ] W) : TopologicalSpace W :=
  sInf {t : TopologicalSpace W |
    @IsTopologicalAddGroup W t _ ∧ @ContinuousSMul ℝ W _ _ t ∧
      @LocallyConvexSpace ℝ W _ _ _ _ t ∧
      ∀ s, @Continuous (V s) W _ t (T s)}

theorem main :
    ∀ (S : Type) (V : S → Type) [∀ s, AddCommGroup (V s)] [∀ s, Module ℝ (V s)]
      [∀ s, TopologicalSpace (V s)] [∀ s, IsTopologicalAddGroup (V s)]
      [∀ s, ContinuousSMul ℝ (V s)] [∀ s, LocallyConvexSpace ℝ (V s)]
      (W : Type) [AddCommGroup W] [Module ℝ W] (T : ∀ s, V s →ₗ[ℝ] W),
      (⨆ s, LinearMap.range (T s)) = ⊤ →
      @T2Space W (colimTVS T) → @T2Space W (colimLCS T) := by
  sorry

end OMA.S_mo_472205
