import Mathlib

/-!
# MathOverflow 470722: Larger possible chain of closed subspaces in the dual of a Banach space

Source: https://mathoverflow.net/questions/470722
Credit: @YevhenDiachenko0

The question singled out in the post: if `X` is an infinite dimensional Banach space and
`dens(X) = α` (the smallest cardinality of a dense subset of `X`), is there a chain `L`
(ordered by inclusion) with `α` closed subspaces of the dual `X'` endowed with the weak-*
topology?

Conventions. The scalar field is `ℝ` or `ℂ` (any `RCLike` field), the dual with its weak-*
topology is Mathlib's `WeakDual 𝕜 X`, a chain is a set of subspaces totally ordered by
inclusion, and `dens` is the infimum of the cardinalities of the dense subsets. The post's
further questions (how many members of the chain lie above or below a given one, and the
analogue for general topological vector spaces) are not part of this statement.
-/

namespace OMA.S_mo_470722

/-- The density character: the smallest cardinality of a dense subset. -/
noncomputable def dens (X : Type) [TopologicalSpace X] : Cardinal :=
  sInf {κ | ∃ S : Set X, Dense S ∧ Cardinal.mk S = κ}

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X], ¬ FiniteDimensional 𝕜 X →
    ∃ L : Set (Submodule 𝕜 (WeakDual 𝕜 X)), IsChain (· ≤ ·) L ∧
      (∀ S ∈ L, IsClosed (S : Set (WeakDual 𝕜 X))) ∧ Cardinal.mk L = dens X := by
  sorry

end OMA.S_mo_470722
