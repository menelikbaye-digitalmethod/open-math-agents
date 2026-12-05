import Mathlib

/-!
# OEIS A122537: Increasing multiples of n avoiding pairwise sums of earlier terms

Source: https://oeis.org/A122537
Credit: Sudharsan Rajendiran

A122537 (offset 1; data 1, 4, 6, 16, 25, 30, 35, 40, 45, 100, ...): `a(1) = 1`; for `n > 1`, `a(n)`
is the smallest number greater than `a(n-1)`, divisible by `n` and not equal to any `a(i) + a(j)`
with `i` and `j ≤ n - 1`. Jonathan Vos Post asked (Sep 19 2006) whether 1, 2, 4 and 5 are the only
values of `n` for which `n^2` divides `a(n)`; J. Lowell remarked (Oct 02 2006) that `n = 1, 2, 4, 5`
and `10` have this property and conjectured that there are no other values. We state Lowell's
conjecture: for `n ≥ 1`, `n^2 ∣ a(n)` if and only if `n ∈ {1, 2, 4, 5, 10}`.

Conventions: `i = j` is allowed in `a(i) + a(j)` (this is forced by the data: `a(2) = 4`, since
`2 = a(1) + a(1)`). `terms k` lists `a(1), ..., a(k+1)` newest first; the next term is the `sInf` of
the admissible numbers (nonempty: large multiples of `n` exceed all earlier sums).
-/

namespace OMA.S_oeis_a122537

/-- The candidate for `a(n)` given the earlier terms `l` (newest first). -/
noncomputable def next (n : ℕ) (l : List ℕ) : ℕ :=
  sInf {m : ℕ | l.headD 0 < m ∧ n ∣ m ∧ ∀ x ∈ l, ∀ y ∈ l, m ≠ x + y}

/-- `terms k` = `[a(k+1), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (k + 2) (terms k) :: terms k

/-- A122537(n) for `n ≥ 1` (`a 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : ∀ n : ℕ, 1 ≤ n → (n ^ 2 ∣ a n ↔ n ∈ ({1, 2, 4, 5, 10} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a122537
