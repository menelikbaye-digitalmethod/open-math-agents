import Mathlib

/-!
# Uniqueness of dimension for topological vector spaces

Source: https://mathoverflow.net/questions/36147 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: let `V` be a complete Hausdorff locally convex topological vector space over `𝕂`.
Call a subset `B` of `V` a basis when
* (linearly independent) for every coefficient function `f : B → 𝕂`, if the sum of `f b • b`
  over `b ∈ B` is `0` then `f` is identically zero, and
* (spanning) for every `v` in `V` there is `f : B → 𝕂` whose sum of `f b • b` over `b ∈ B` is `v`.
If `B` and `C` are two such bases of `V`, does it follow that `|B| = |C|`?

`main` states the affirmative answer; a disproof would give a space with two such bases of
different cardinalities.

Formalization notes.
* `𝕂` is the real or complex field (`RCLike 𝕂`). Local convexity is expressed over the reals,
  as usual in Mathlib, through the compatible real scalar action.
* Complete means complete for the uniformity of the topological additive group.
* A sum over the unordered set `B` is read as an unconditional sum, `HasSum` over the subtype;
  so the hypothesis of linear independence is that the family is summable with sum `0`.
* Cardinalities are compared as cardinal numbers.
-/

universe u v

namespace OMA.S_mo_36147

/-- `B` is a basis of `V` in the sense of the question: unconditionally convergent expansions
exist for every vector and the zero vector has only the trivial expansion. -/
def IsSumBasis (𝕂 : Type u) {V : Type v} [RCLike 𝕂] [AddCommGroup V] [Module 𝕂 V]
    [TopologicalSpace V] (B : Set V) : Prop :=
  (∀ f : B → 𝕂, HasSum (fun b : B => f b • (b : V)) 0 → ∀ b, f b = 0) ∧
    ∀ v : V, ∃ f : B → 𝕂, HasSum (fun b : B => f b • (b : V)) v

theorem main : ∀ (𝕂 : Type u) (V : Type v) [RCLike 𝕂] [AddCommGroup V] [Module 𝕂 V]
    [Module ℝ V] [IsScalarTower ℝ 𝕂 V] [UniformSpace V] [IsUniformAddGroup V]
    [ContinuousSMul 𝕂 V] [T2Space V] [CompleteSpace V] [LocallyConvexSpace ℝ V]
    (B C : Set V), IsSumBasis 𝕂 B → IsSumBasis 𝕂 C → Cardinal.mk B = Cardinal.mk C := by
  sorry

end OMA.S_mo_36147
