import Mathlib

/-!
# OEIS A354727: Least unused number sharing a factor with the previous term, with a new signed difference

Source: https://oeis.org/A354727
Credit: Sudharsan Rajendiran

A354727: `a(1) = 1`; for `n > 1`, `a(n)` is the smallest positive number that has not yet appeared,
shares a factor with `a(n-1)`, and such that the difference `a(n) - a(n-1)` is distinct from all
previous differences; offset 1, data `1, 2, 4, 8, 6, 3, 9, 12, 20, 5, ...`. Scott R. Shannon (Jun 2022)
conjectured that the sequence is a permutation of the positive integers, and found that in the first
`100000` terms the fixed points are `1, 2, 15, 32, 100, 115, 300, 720`, adding that it is plausible no
more exist. Both claims are stated, as a conjunction.

Conventions: as in the data, `a(2) = 2` (no number shares a factor with `a(1) = 1`, so the rule
applies from `n = 3` on). The earlier terms are kept as a list, newest first; differences are signed
integers `a(k) - a(k-1)` in `ℤ`, read off consecutive list entries; shares a factor means `1 < gcd`.
`next` is the `sInf` of the admissible candidates (nonempty: large unused multiples of `a(n-1)` give
new differences). The permutation property is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a354727

/-- The signed differences `a(k) - a(k-1)` of the terms in `l` (listed newest first). -/
def diffs (l : List ℕ) : List ℤ :=
  (l.zip l.tail).map fun p => (p.1 : ℤ) - p.2

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧
    (m : ℤ) - (l.headD 0 : ℤ) ∉ diffs l}

/-- The first `k + 2` terms of A354727, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A354727(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    ∀ n : ℕ, 1 ≤ n → a n = n →
      n ∈ ({1, 2, 15, 32, 100, 115, 300, 720} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a354727
