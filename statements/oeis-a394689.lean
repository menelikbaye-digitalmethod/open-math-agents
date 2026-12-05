import Mathlib

/-!
# OEIS A394689: consecutive terms share a factor, with changing sets of shared primes

Source: https://oeis.org/A394689
Credit: Sudharsan Rajendiran

A394689 (offset 1) is the lexicographically earliest infinite sequence of distinct positive numbers
such that, for `n > 2`, `a(n)` shares a factor with `a(n-1)` while the set of distinct prime factors
shared between `a(n)` and `a(n-1)` differs from that shared between `a(n-1)` and `a(n-2)`. It starts
`1, 2, 6, 12, 10, 15, 18, 14, ...`. The entry conjectures that the sequence contains all numbers other
than the prime powers. We state: every positive integer that is not a prime power occurs.

Conventions: the set of primes shared by `x` and `y` is `(Nat.gcd x y).primeFactors`. As explained
in the entry, no term beyond `a(2)` can be a prime power `p^e`: the next term would have to share a
prime with it, so the shared set would be `{p}` twice in a row. Conversely, after a term with at
least two distinct prime factors there is always an admissible non-prime-power continuation (a
large multiple of a single suitable prime factor, or of all of them). Hence the lexicographically
earliest infinite sequence is the greedy one: `a(1) = 1`, `a(2) = 2`, and for `n > 2`, `a(n)` is the
least unused positive integer that is not a prime power, shares a factor with `a(n-1)`, and whose
shared prime set with `a(n-1)` differs from that of `a(n-1)` and `a(n-2)`. This reproduces the first
3000 terms of the b-file. `terms k` lists `a(1), ..., a(k+2)`, newest first; `a 0 = 0` is a
placeholder outside the offset. Note `1` is not a prime power (`IsPrimePow 1` is false), and
`1 = a(1)`.
-/

namespace OMA.S_oeis_a394689

/-- The set of distinct primes shared by `x` and `y`. -/
def shared (x y : ℕ) : Finset ℕ := (Nat.gcd x y).primeFactors

/-- The term following the earlier terms `l` (newest first, at least two of them). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ ¬ IsPrimePow k ∧ 1 < Nat.gcd k (l.getD 0 0) ∧
    shared k (l.getD 0 0) ≠ shared (l.getD 0 0) (l.getD 1 0)}

/-- `terms k` lists `a(1), ..., a(k+2)`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A394689(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 1 else (terms (n - 2)).headD 0

/-- Conjecture: every positive integer that is not a prime power is a term. -/
theorem main : ∀ m : ℕ, 0 < m → ¬ IsPrimePow m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a394689
