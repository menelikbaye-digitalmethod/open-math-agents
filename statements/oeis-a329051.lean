import Mathlib

/-!
# OEIS A329051: Positions of records in A329040

Source: https://oeis.org/A329051
Credit: Sudharsan Rajendiran

A329040(n) (offset 1) is the number of distinct primorials in the greedy sum of primorials adding to
A108951(n), i.e. the number of nonzero digits of A108951(n) written in the primorial base, where
A108951 is the primorial inflation: the completely multiplicative function with
`A108951(p) = p#` (the product of all primes `≤ p`) for primes `p`. A329051 lists the positions of
records in A329040. Antti Karttunen conjectures that A329051(m) is also the position of the first
occurrence of `m` in A329040.

Since `A329040(1) = 1`, this is equivalent to: for every `m ≥ 1`, the value `m` occurs in A329040,
and at its first occurrence all earlier terms are `< m` (then the record values are exactly
`1, 2, 3, ...` in order, and the `m`-th record is the first occurrence of `m`). We state it in this
form: for every `m ≥ 1` there is `n ≥ 1` with `A329040(n) = m` and `A329040(k) < m` for all
`1 ≤ k < n`.

Conventions: `infl n = ∏ p^e ∥ n, (primorial p)^e`, using Mathlib's `primorial p` (product of the
primes `≤ p`). `pr i` is the product of the first `i` primes, and the `i`-th primorial-base digit of
`N` is `(N / pr i) % prime(i+1)` with `prime(i+1) = Nat.nth Nat.Prime i`; digits with `i > N` are
`0` because `pr i ≥ 2^i`, so counting over `i ≤ N` counts all nonzero digits.
-/

namespace OMA.S_oeis_a329051

/-- A108951(n), the primorial inflation of `n`. -/
def infl (n : ℕ) : ℕ := n.factorization.prod fun p e => primorial p ^ e

/-- `pr i`, the product of the first `i` primes. -/
noncomputable def pr : ℕ → ℕ
  | 0 => 1
  | i + 1 => pr i * Nat.nth Nat.Prime i

/-- The number of nonzero digits of `N` in the primorial base. -/
noncomputable def nz (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun i => (N / pr i) % Nat.nth Nat.Prime i ≠ 0).card

/-- A329040(n). -/
noncomputable def a (n : ℕ) : ℕ := nz (infl n)

theorem main : ∀ m : ℕ, 1 ≤ m →
    ∃ n : ℕ, 1 ≤ n ∧ a n = m ∧ ∀ k : ℕ, 1 ≤ k → k < n → a k < m := by
  sorry

end OMA.S_oeis_a329051
