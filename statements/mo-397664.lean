import Mathlib

/-!
# A large separable space of countable tightness

Source: https://mathoverflow.net/questions/397664
Credit: @0jz

The question asks: is there a ZFC example of a Tychonoff space `X` such that:

* `X` is separable;
* `X` has countable tightness — in the question's spelling, a subset is closed if and
  only if it contains the closure of each of its countable subsets, equivalently every
  point of the closure of a set `A` lies in the closure of some countable subset of `A`;
* `X` has cardinality larger than the continuum?

The surrounding discussion (consistency of such spaces via Fedorchuk's compact
`S`-space, PFA obstructions for hereditarily separable or compact examples) is context
and is not stated.

Formalization notes:
* Tychonoff = completely regular and Hausdorff (T3½); Mathlib has `CompletelyRegularSpace`
  and `T2Space`.
* Separability is Mathlib's `SeparableSpace`; countable tightness is spelled out with
  closures as in the question.
* Larger than the continuum: `Cardinal.mk X > 2 ^ ℵ₀` (the cardinality of `P(ℕ)`).
* A ZFC example: the ambient set-theoretic foundation of Lean/Mathlib is a choice-based
  one, so the plain existence statement is the faithful reading of the question.

Formalization: AI-generated (OpenCode, model GLM-5.3), submitted by @0jz.
-/

namespace OMA.S_mo_397664

/-- Countable tightness, spelled with closures as in the question: every point of the
closure of a set `A` lies in the closure of some countable subset of `A`. -/
def CountablyTight (X : Type) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, ∀ x ∈ closure A, ∃ B : Set X, B.Countable ∧ B ⊆ A ∧ x ∈ closure B

/-- The QUESTION of MathOverflow 397664: is there a Tychonoff space that is separable,
has countable tightness, and has cardinality larger than the continuum? -/
theorem main :
    ∃ (X : Type) (t : TopologicalSpace X),
      @T2Space X t ∧ @CompletelyRegularSpace X t ∧
        @TopologicalSpace.SeparableSpace X t ∧ @CountablyTight X t ∧
          Cardinal.mk X > (2 : Cardinal) ^ Cardinal.aleph0 := by
  sorry

end OMA.S_mo_397664
