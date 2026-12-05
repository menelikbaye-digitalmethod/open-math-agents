import Mathlib

/-!
# Do `n choose 2` pairs of equi-distances among `n` points imply a regular `n`-gon?

Source: https://mathoverflow.net/questions/501784 (asked by Haoran Chen)

There are `n` points in the plane such that for any two of the points `A, B` there is a unique
point `C` (among the `n` points) lying on the perpendicular bisector of `AB`, i.e. `CA = CB`.
Prove or disprove: `n` is odd, and the `n` points are the vertices of a regular `n`-gon.

Formalization notes:
* The plane is `ℂ` with its usual (Euclidean) distance; the `n` points form a finite set `S`.
* We assume `n = S.card ≥ 3` (for `n ≤ 2` the statement is degenerate).
* The condition that the points are the vertices of a regular `n`-gon is expressed as: there are a centre `c`,
  a radius `r > 0` and an angle `θ` with
  `S = { c + r * exp (i (θ + 2πk/n)) : 0 ≤ k < n }`.
* `main` is the claimed statement (the prove alternative).
-/

namespace OMA.S_mo_501784

/-- If every pair of points of `S` has exactly one point of `S` on its perpendicular bisector,
then `|S|` is odd and `S` is the vertex set of a regular `|S|`-gon. -/
theorem main : ∀ S : Finset ℂ, 3 ≤ S.card →
    (∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∃! C, C ∈ S ∧ dist C A = dist C B) →
    Odd S.card ∧ ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ ∃ θ : ℝ,
      S = (Finset.range S.card).image (fun k : ℕ =>
        c + (r : ℂ) * Complex.exp (((θ + 2 * Real.pi * k / S.card : ℝ) : ℂ) * Complex.I)) := by
  sorry

end OMA.S_mo_501784
