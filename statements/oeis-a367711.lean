import Mathlib

/-!
# OEIS A367711: Least unused number sharing a factor with sopfr of the previous term

Source: https://oeis.org/A367711
Credit: Sudharsan Rajendiran

A367711: `a(1) = 2`; for `n > 1`, `a(n)` is the smallest positive number that has not yet appeared
and has a common factor `k > 1` with `A001414(a(n-1))`, the sum of the primes dividing `a(n-1)` with
repetition; offset 1, data `2, 4, 6, 5, 10, 7, 14, 3, 9, 8, 12, ...`. Scott R. Shannon (Nov 2023)
conjectured that the sequence is a permutation of the integers `>= 2`, and found that in the first
`100000` terms the only fixed point is `9`, adding that it is likely no more exist. Both claims are
stated, as a conjunction.

Conventions: `A001414(x)` is `(Nat.primeFactorsList x).sum` (prime factors with multiplicity); the
earlier terms are kept as a list, newest first; common factor means `1 < gcd`. `next` is the `sInf`
of the admissible candidates (nonempty, since `A001414(x) >= 2` for `x >= 2` and its unused multiples
qualify). The permutation property is `Set.BijOn a {n | 1 ≤ n} {m | 2 ≤ m}`.
-/

namespace OMA.S_oeis_a367711

/-- A001414: the sum of the prime factors of `x`, with multiplicity. -/
def sopfr (x : ℕ) : ℕ := (Nat.primeFactorsList x).sum

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (sopfr (l.headD 0))}

/-- The first `k + 1` terms of A367711, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next (terms k) :: terms k

/-- A367711(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} ∧
    ∀ n : ℕ, 1 ≤ n → a n = n → n = 9 := by
  sorry

end OMA.S_oeis_a367711
