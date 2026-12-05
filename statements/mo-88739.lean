import Mathlib

/-!
# Rank of a C^1 map

Source: https://mathoverflow.net/questions/88739 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question recalls a three-star problem from Hirsch's Differential Topology: if we have open
sets `U ⊂ R^3`, `V ⊂ R^2` and `f : U -> V` is `C^1` and onto, prove there is at least one point in
`U` where `f` has full rank. The asker wants to know whether this problem is still open. The
question has no answer on the source page.

`main` states the claim of the problem.

Formalization notes.
* `R^3` and `R^2` are Euclidean spaces; `f` is defined on the whole space and only its restriction
  to `U` matters: it is `C^1` on `U` (`ContDiffOn ℝ 1 f U`) and maps `U` onto `V` (`f '' U = V`).
* `U` is assumed nonempty (equivalently `V` is nonempty); otherwise there is no point at all.
* Full rank at `x` means that the derivative of `f` at `x`, a linear map from `R^3` to `R^2`, has
  rank 2, that is, is surjective.
-/

namespace OMA.S_mo_88739

/-- A `C¹` map from a nonempty open subset of `ℝ³` onto an open subset of `ℝ²` has surjective
derivative at some point. -/
theorem main : ∀ (U : Set (EuclideanSpace ℝ (Fin 3))) (V : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
    IsOpen U → IsOpen V → U.Nonempty → ContDiffOn ℝ 1 f U → f '' U = V →
    ∃ x ∈ U, Function.Surjective (fderiv ℝ f x) := by
  sorry

end OMA.S_mo_88739
