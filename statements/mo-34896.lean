import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

/-!
# Minimizing variance of distances between points when mean distance is fixed

Source: https://mathoverflow.net/questions/34896

Credit: @yhay81

The question takes `n` points in `ℝ^d` whose mean pairwise distance is `1` and asks how to
minimize the variance of the distances, equivalently their mean square (the mean being fixed).
The answer settles the case `d = 1`: the minimum is attained by an arithmetic progression.

This file states that answer for `d = 1` and every `n ≥ 2`. Points are `x : Fin n → ℝ`. Sums run
over all ordered pairs `(i, j)`, which changes the means over distinct pairs only by the fixed factor
`n * (n - 1)` and so does not affect the comparison. The arithmetic progression with step `t` is
`fun i => t * i`; since the condition is scale free, choosing `t` to match the mean distance of `x`
covers the normalization `mean distance = 1`. The claim is that whenever `x` has the same sum of
distances as such a progression, its sum of squared distances is at least that of the progression.
-/

namespace OMA.S_mo_34896

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ (x : Fin n → ℝ) (t : ℝ),
      (∑ i, ∑ j, |x i - x j|) = (∑ i : Fin n, ∑ j : Fin n, |t * (i : ℝ) - t * (j : ℝ)|) →
      (∑ i : Fin n, ∑ j : Fin n, (t * (i : ℝ) - t * (j : ℝ)) ^ 2) ≤ ∑ i, ∑ j, (x i - x j) ^ 2 := by
  sorry

end OMA.S_mo_34896
