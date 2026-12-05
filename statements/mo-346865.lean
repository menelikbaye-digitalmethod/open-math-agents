import Mathlib

/-!
# Does any real function have a Lipschitzian restriction on $D$?

Source: https://mathoverflow.net/questions/346865
Credit: @faddat

The question reads, in full: Does any real function have a Lipschitzian restriction on `D`,
where `D` is an infinite subset of `ℝ` with an accumulation point?

Interpretation.  A real function is an arbitrary function `f : ℝ → ℝ` (no regularity is assumed).
The claim is that for every such `f` there is an infinite set `D ⊆ ℝ` having an accumulation point
such that the restriction of `f` to `D` is Lipschitz, i.e. there is a constant `K` with
`|f x - f y| ≤ K * |x - y|` for all `x, y ∈ D` (`LipschitzOnWith K f D`).  The first comments under
the question reformulate it as: find a point `a` and a sequence `a_n → a`, `a_n ≠ a`, such that `f`
is Lipschitz on `{a_n} ∪ {a}`; so we ask for the accumulation point `a` to belong to `D`, which is
the stronger of the two possible readings (it implies the version where the accumulation point is
only required to exist in `ℝ`).  `AccPt a (Filter.principal D)` is Mathlib's notion of `a` being an
accumulation point of the set `D`: every neighbourhood of `a` contains a point of `D` other than `a`.
-/

namespace OMA.S_mo_346865

/-- Every function `ℝ → ℝ` is Lipschitz on some infinite set containing one of its accumulation
points. -/
theorem main : ∀ f : ℝ → ℝ, ∃ D : Set ℝ, D.Infinite ∧
    (∃ a ∈ D, AccPt a (Filter.principal D)) ∧ ∃ K : NNReal, LipschitzOnWith K f D := by
  sorry

end OMA.S_mo_346865
