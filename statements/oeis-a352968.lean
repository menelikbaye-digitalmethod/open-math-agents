import Mathlib

/-!
# OEIS A352968: Smallest unused number sharing a factor with min(a(n-2), a(n-1))

Source: https://oeis.org/A352968
Credit: Sudharsan Rajendiran

A352968 (offset 1; data 1, 2, 3, 4, 6, 8, 9, 10, 12, 5, 15, ...): `a(1) = 1`, `a(2) = 2`; for `n > 2`,
`a(n)` is the smallest positive number that has not appeared that shares a factor with
`min(a(n-2), a(n-1))`. The OEIS entry states that the sequence is conjectured to be a permutation of
the positive integers.

Conventions: for `n = 3` we have `min(a(1), a(2)) = 1`, which shares no factor with any number, so the
rule cannot produce `a(3)`; the data and the Mathematica program of the entry take `a(3) = 3` as an
initial term, and we do the same (the rule is applied for `n ≥ 4`). Sharing a factor is
`1 < Nat.gcd k m`. `terms j` lists the first `j + 3` terms, newest first, and the next term is the
`sInf` of the admissible numbers (always nonempty: multiples of the minimum are admissible). A
permutation of the positive integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a352968

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (min (l.getD 1 0) (l.getD 0 0))}

/-- The first `j + 3` terms of A352968, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | j + 1 => next (terms j) :: terms j

/-- A352968(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a352968
