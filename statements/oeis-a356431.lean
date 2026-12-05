import Mathlib

/-!
# OEIS A356431: smallest unused number sharing a factor with a(n-1) and with d(a(n-1))

Source: https://oeis.org/A356431
Credit: Sudharsan Rajendiran

A356431 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number not
occurring earlier that shares a factor with both `a(n-1)` and the number of divisors of `a(n-1)`.
The entry conjectures that the sequence is a permutation of the positive integers, and says that
the only fixed points (in the first 100000 terms) are the first two terms and that it is likely
that no more exist. We state both claims as a conjunction.

Conventions: the number of divisors is `(Nat.divisors x).card`; sharing a factor with `x` is
`1 < Nat.gcd k x`. The next term is the `sInf` of the admissible `k`. `terms k` lists the first
`k + 2` terms, newest first. A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`; the fixed-point claim says that the set of `n ≥ 1` with
`a n = n` is exactly `{1, 2}`.
-/

namespace OMA.S_oeis_a356431

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.headD 0) ∧
    1 < Nat.gcd k (Nat.divisors (l.headD 0)).card}

/-- The first `k + 2` terms of A356431, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A356431(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
      {n : ℕ | 1 ≤ n ∧ a n = n} = (({1, 2} : Finset ℕ) : Set ℕ) := by
  sorry

end OMA.S_oeis_a356431
