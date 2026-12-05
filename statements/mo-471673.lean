import Mathlib

/-!
# Least number of circles required to cover a continuous function

Source: https://mathoverflow.net/questions/471673
Credit: @yhay81

For a continuous function `f : [a, b] → ℝ` the question asks for the least number of closed
circles (closed discs) of a fixed radius `r` needed to cover the graph of `f`, and remarks that it
is easy to prove, by the extreme value theorem, that finitely many such circles suffice.

That remark is stated here: for `a ≤ b`, `f` continuous on `[a, b]` and `r > 0`, there is a
finite set of centres in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` such that every point
`(x, f x)` with `x ∈ [a, b]` lies at distance at most `r` from one of them.

Not stated here: the least number of circles, for which the source expects no closed form.
-/

namespace OMA.S_mo_471673

theorem main :
    ∀ (a b r : ℝ) (f : ℝ → ℝ), a ≤ b → ContinuousOn f (Set.Icc a b) → 0 < r →
      ∃ s : Finset (EuclideanSpace ℝ (Fin 2)),
        ∀ x ∈ Set.Icc a b, ∃ c ∈ s, dist !₂[x, f x] c ≤ r := by
  sorry

end OMA.S_mo_471673
