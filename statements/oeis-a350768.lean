import Mathlib

/-!
# OEIS A350768: next term counts the terms that have appeared as often as the current one

Source: https://oeis.org/A350768
Credit: Sudharsan Rajendiran

A350768: `a(1) = 1`. Thereafter, if `a(n)` is a term that has appeared exactly `k` times prior to
and including itself, then `a(n+1)` is the number of terms prior to and including `a(n)` which have
appeared exactly `k` times. The OEIS entry conjectures that every positive integer appears finitely
many times.

Conventions: terms are counted with multiplicity, as in the examples and the PARI program (so
`a(n+1)` is `k` times the number of distinct values occurring exactly `k` times among
`a(1), ..., a(n)`). `terms k` is the list `a(k+1), ..., a(1)`, newest first, and `a n` (offset 1)
reads term `n` from it. The definitions reproduce the listed data (checked numerically for 60
terms).
-/

namespace OMA.S_oeis_a350768

/-- The next term after the terms `L` (newest first). -/
def next (L : List ℕ) : ℕ :=
  let k := L.count (L.getD 0 0)
  (L.filter fun x => L.count x = k).length

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A350768(n) (offset 1). -/
def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : ∀ v : ℕ, 0 < v → Set.Finite {n : ℕ | 1 ≤ n ∧ a n = v} := by
  sorry

end OMA.S_oeis_a350768
