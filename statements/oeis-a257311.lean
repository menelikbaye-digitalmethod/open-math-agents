import Mathlib

/-!
# OEIS A257311: EKG-like sequence on the numbers of the form prime + 2

Source: https://oeis.org/A257311
Credit: Sudharsan Rajendiran

A257311 (offset 1): `a(1) = 4`, `a(2) = 5`; for `n > 2`, `a(n)` is the smallest number of the form
prime + 2 not already used which shares a factor with `a(n-1)`. Vladimir Shevelev (Apr 2015)
conjectured that `{a(n) - 2}` is a permutation of the primes. (He also conjectured the analogous
statement for the generalizations `A_k` with `2^k` in place of 2, which are separate OEIS entries;
here we state the case `k = 1` of this entry.)

Conventions: shares a factor means `gcd > 1`. `terms k` lists the first `k + 2` terms, newest first,
and the next term is the `sInf` of the admissible numbers (the set is nonempty by Dirichlet's theorem,
since the previous term is greater than 1). The permutation claim is stated as
`Set.BijOn (fun n => a n - 2) {n | 1 ≤ n} {p | p.Prime}`; every term is at least 4, so the
subtraction is exact.
-/

namespace OMA.S_oeis_a257311

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 2 ≤ m ∧ (m - 2).Prime ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0)}

/-- The first `k + 2` terms of A257311, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [5, 4]
  | k + 1 => next (terms k) :: terms k

/-- A257311(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn (fun n => a n - 2) {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime} := by
  sorry

end OMA.S_oeis_a257311
