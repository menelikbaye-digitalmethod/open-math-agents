import Mathlib

/-!
# OEIS A358082: Least unused number sharing a factor with Sum_{k<n} sigma(a(k))

Source: https://oeis.org/A358082
Credit: Sudharsan Rajendiran

A358082: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number not occurring
earlier that shares a factor with `Sum_{k=1..n-1} sigma(a(k))`; offset 1, data
`1, 2, 4, 11, 23, 47, 5, 101, 7, 211, 3, ...`. Scott R. Shannon (Nov 2022) conjectured that the
sequence is a permutation of the positive integers.

Conventions: `sigma` is `ArithmeticFunction.sigma 1`; shares a factor with `s` means `1 < gcd(m, s)`;
the earlier terms are kept as a list, newest first, and `next` is the `sInf` of the admissible
candidates (nonempty: the sum is at least `4`, so its multiples not yet used qualify). The
permutation property is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a358082

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.map fun x => ArithmeticFunction.sigma 1 x).sum}

/-- The first `k + 2` terms of A358082, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A358082(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a358082
