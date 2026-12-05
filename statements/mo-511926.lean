import Mathlib

/-!
# Condition for nowhere locally connected image of a 1-1 curve in the plane

Source: https://mathoverflow.net/questions/511926 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: let `f : R -> R^2` be continuous, injective, and `X := f(R)` dense. Is `X`
necessarily nowhere locally connected (NLC) in the subspace topology? (The asker notes that `X` is
not locally connected, by a theorem of Jones, and asks whether the hypotheses force `X` to be
locally connected at no point. The question has no answer on the source page.)

`main` states the affirmative answer; a disproof would give such a curve whose image is locally
connected at some point.

Formalization notes.
* `R^2` is `ℝ × ℝ` with the product topology, and `X` is the range of `f` with the subspace
  topology.
* `X` is locally connected at a point `x` when the connected open subsets of `X` containing `x` form
  a neighbourhood base at `x`: every neighbourhood of `x` in `X` contains an open connected set
  containing `x`. This is the pointwise form of Mathlib's `LocallyConnectedSpace`. Nowhere locally
  connected means that this fails at every point of `X`.
-/

namespace OMA.S_mo_511926

open Topology

/-- The space `X` is locally connected at the point `x`. -/
def LocallyConnectedAt {X : Type} [TopologicalSpace X] (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsConnected V ∧ V ⊆ U

/-- The image of a continuous injective map `ℝ → ℝ²` with dense image is locally connected at none
of its points. -/
theorem main : ∀ f : ℝ → ℝ × ℝ, Continuous f → Function.Injective f → Dense (Set.range f) →
    ∀ x : Set.range f, ¬ LocallyConnectedAt x := by
  sorry

end OMA.S_mo_511926
