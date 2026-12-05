import Mathlib

/-!
# A088606: smallest k such that the concatenation of k and prime(n) is prime

Source: https://oeis.org/A088606

The OEIS sequence (offset 1): `a(n)` is the smallest number `k` such that the decimal
concatenation of `k` and `prime(n)` is a prime, or `0` if no such number exists
(this happens exactly for `prime(1) = 2` and `prime(3) = 5`, so `a(1) = a(3) = 0`).

The entry's conjecture concerns two families of subsidiary sequences, one for each value
`k = 1, 2, 3, ...`:

* set (1), value `k`: the `n`-th term is the index of the start of the first occurrence in
  `a` of a string of `n` consecutive terms equal to `k`;
* set (2), value `k`: the `n`-th term is the smallest prime `q` such that concatenating `k`
  with each of the `n` successive primes starting from `q` gives a prime in each case.

Conjecture: the subsidiary sequences are infinite, i.e. every one of these sequences is
defined for every `n >= 1`. This is formalized as the conjunction of
(1) for every `k >= 1` and every `n >= 1` there is an index `i >= 1` with
    `a(i) = a(i+1) = ... = a(i+n-1) = k`, and
(2) for every `k >= 1` and every `n >= 1` there are `n` successive primes `q` with
    `concat k q` prime for each of them.

Reading choices / conventions:
* offset 1: `prime(n) = Nat.nth Nat.Prime (n - 1)`, so `prime(1) = 2`; `a` is only used at
  indices `>= 1` (the run start `i` is required to satisfy `1 <= i`);
* the concatenation of a positive integer `k` and `m` in base 10 is
  `k * 10 ^ (number of decimal digits of m) + m`; the number `k` ranges over positive
  integers (the value `0` of the sequence is the no-solution marker);
* the values `k` in the subsidiary sequences range over all positive integers
  (the text says 1, 2, 3, etc.); runs have length `n >= 1`;
* `a` takes values in `ℕ`.
The definition of `a` was checked (by an independent Python translation) against all the
listed terms `a(1), ..., a(104)`.
-/

namespace OMA.S_oeis_a088606

/-- Decimal concatenation of `k` and `m`: `k * 10 ^ (number of digits of m) + m`. -/
def concat (k m : ℕ) : ℕ :=
  k * 10 ^ (Nat.digits 10 m).length + m

/-- `prime n` is the `n`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

open Classical in
/-- A088606 (offset 1): the smallest positive `k` such that `concat k (prime n)` is prime,
or `0` if no such `k` exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ k : ℕ, 0 < k ∧ (concat k (prime n)).Prime then Nat.find h else 0

/-- The subsidiary sequences of both sets are infinite: for every value `k >= 1` and every
length `n >= 1`, (1) `a` contains a run of `n` consecutive terms equal to `k`, and
(2) there are `n` successive primes whose concatenation with `k` is prime in each case. -/
theorem main :
    (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 1 ≤ n →
      ∃ i : ℕ, 1 ≤ i ∧ ∀ j : ℕ, j < n → a (i + j) = k) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 1 ≤ n →
      ∃ i : ℕ, 1 ≤ i ∧ ∀ j : ℕ, j < n → (concat k (prime (i + j))).Prime) := by
  sorry

end OMA.S_oeis_a088606