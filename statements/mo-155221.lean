import Mathlib

/-!
# MathOverflow 155221

Source: https://mathoverflow.net/questions/155221

Let `i : Z → X` be a closed immersion of schemes. Is the pushforward
`i_* : Ab((Sch/Z)_{fppf}) → Ab((Sch/X)_{fppf})` an exact functor?

The answer is yes in the étale and syntomic topologies. The post
suggests the fppf case is likely no, but no counterexample is given,
and the comments (including a proposed Frobenius example) do not
settle it. The algebraic reformulation in the post is a sufficient
condition for a counterexample, not a restatement, so the formalized
claim is exactness of `i_*` itself.

Here `i_*` is precomposition with `(Over.pullback i).op`: a sheaf `F`
on the big fppf site of `Z` is sent to the sheaf
`(T → X) ↦ F(T ×_X Z → Z)`.
-/

open CategoryTheory AlgebraicGeometry Limits

namespace OMA.S_mo_155221

universe u

/-- Pushforward of abelian sheaves on the big fppf site along a
morphism of schemes `i : Z ⟶ X`. -/
noncomputable def fppfAbPushforward {X Z : Scheme.{u}} (i : Z ⟶ X) :
    Sheaf (Scheme.fppfTopology.{u}.over Z) AddCommGrpCat.{u} ⥤
      Sheaf (Scheme.fppfTopology.{u}.over X) AddCommGrpCat.{u} :=
  (Over.pullback i).sheafPushforwardContinuous _ _ _

/-- Is `i_*` exact for a closed immersion of schemes, in the fppf
topology? -/
theorem main :
    ∀ {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i],
      exactFunctor _ _ (fppfAbPushforward i) := by
  sorry

end OMA.S_mo_155221
