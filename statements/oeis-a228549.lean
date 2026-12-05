import Mathlib

/-!
# OEIS A228549: determinants of the squarefree indicator of i + j

Source: https://oeis.org/A228549
Credit: Sudharsan Rajendiran

A228549(n), for `n ≥ 1`, is the determinant of the `n X n` matrix with `(i,j)`-entry equal to `1`
or `0` according as `i + j` is squarefree or not (`i, j = 1..n`). Zhi-Wei Sun conjectured
(Aug 2013) that `a(n)` is always nonzero and, moreover, that `|a(n)|^(1/n)` tends to infinity. We
state both, as a conjunction.

Conventions: indices are `i, j : Fin n` (0-based), so the entry tests `Squarefree (i + j + 2)`; the
limit is `Filter.Tendsto ... Filter.atTop Filter.atTop` for the real numbers `|a(n)|^(1/n)` (real
power).
-/

namespace OMA.S_oeis_a228549

/-- A228549(n): the determinant of `(if i + j is squarefree then 1 else 0)_{1 ≤ i, j ≤ n}`. -/
def a (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n => if Squarefree ((i : ℕ) + (j : ℕ) + 2) then (1 : ℤ) else 0).det

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n ≠ 0) ∧
      Filter.Tendsto (fun n : ℕ => |(a n : ℝ)| ^ (1 / (n : ℝ))) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a228549
