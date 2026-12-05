import Mathlib

/-!
# OEIS A401948: number of distinct sets of line sizes determined by n points in the plane

Source: https://oeis.org/A401948
Credit: Sudharsan Rajendiran

A401948(n) is the number of distinct sets of line sizes determined by n points in the real plane
(this is F(n) in Erdős Problem 607): for a set P of points, the set of line sizes consists of the
numbers of points of P on the lines containing at least two points of P. Vaclav Kotesovec (Nov 13 2026)
found numerically that `a(n) ~ c d^sqrt(n) / n^(1/4)` with `d = 7.85963813...`, `c = 0.0425352...`,
and conjectured `d = exp(sqrt(π^2/3 + 2 log(2)^2))`. We state: there is a constant `c > 0` with
`a(n) ~ c d^sqrt(n) / n^(1/4)` for this exact `d` (the numerical value of `c` is not part of the
statement).

Conventions: a point set is a `Finset (ℝ × ℝ)` of cardinality n; for distinct `p, q ∈ P` the line
through them contains exactly the `r` with `(q.1 - p.1) (r.2 - p.2) = (q.2 - p.2) (r.1 - p.1)`, and its
size is the number of such `r ∈ P`. The set of line sizes is a `Set ℕ` (empty for n ≤ 1), and `a n` is
the `Set.ncard` of the family of all sets of line sizes of n-point sets.
-/

namespace OMA.S_oeis_a401948

open Classical in
/-- The set of line sizes of a finite point set `P` in the plane. -/
noncomputable def lineSizes (P : Finset (ℝ × ℝ)) : Set ℕ :=
  {k | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
    k = (P.filter fun r => (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)).card}

/-- A401948(n): the number of distinct sets of line sizes determined by n points in the plane. -/
noncomputable def a (n : ℕ) : ℕ :=
  {S : Set ℕ | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ lineSizes P = S}.ncard

theorem main : ∃ c : ℝ, 0 < c ∧ Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => c * Real.exp (Real.sqrt (Real.pi ^ 2 / 3 + 2 * Real.log 2 ^ 2)) ^ Real.sqrt n /
      (n : ℝ) ^ ((1 : ℝ) / 4)) := by sorry

end OMA.S_oeis_a401948
