import Mathlib

/-!
# A378018: Primes of the form A060735(k) +- next prime not dividing A060735(k)

Source: https://oeis.org/A378018
-- Credit: @julianibarz

Statement:
A378018 is the sequence of primes p which can be written as
p = A060735(k) +- next largest prime factor not in A060735(k) for some k >= 1.
Conjectured to be infinite.

Conventions:
- OEIS A060735 has offset 1 (1, 2, 4, 6, 12, 18, 24, 30, 60, ...). By its definition
  (a(1) = 1, a(2) = 2, and a(k+1) is the smallest unused positive integer divisible by every
  prime factor of a(k)), it satisfies the exact recurrence a(1) = 1 and
  a(k+1) = a(k) + rad(a(k)) for all k >= 1 (also used in the PARI program in A378018),
  where rad(n) is the product of distinct prime factors of n (with rad(1) = 1).
- For every k >= 1, the prime factors of A060735(k) form an initial segment of the primes
  (empty for k = 1), so the next largest prime factor not in A060735(k) is the least prime
  strictly greater than all prime factors of A060735(k) (equal to 2 for k = 1, matching the
  PARI program and producing the first term 3 = 1 + 2).
- The +- condition is written as p + q = a \/ p = a + q in Nat to avoid natural-number
  subtraction truncation when a < q (which occurs at k = 1 and k = 2).
- Infinitude of the sequence (offset 1, strictly increasing primes) is stated as
  Set.Infinite for the set of primes satisfying the defining condition.
-/

namespace OMA.S_oeis_a378018

/-- Radical of `n`: the product of its distinct prime factors (with `rad 1 = 1`). -/
def rad (n : ℕ) : ℕ :=
  n.primeFactors.prod id

/-- OEIS A060735 (1-indexed: `A060735 1 = 1`, `A060735 2 = 2`, `A060735 3 = 4`, ...),
defined by `A060735 (k + 1) = A060735 k + rad (A060735 k)` for `k ≥ 1`. -/
def A060735 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => A060735 (k + 1) + rad (A060735 (k + 1))

/-- The least prime strictly greater than `n`. -/
def nextPrime (n : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (n + 1))

/-- The least prime strictly greater than every prime factor of `n` (equals `2` for `n = 1`). -/
def nextPrimeFactor (n : ℕ) : ℕ :=
  nextPrime (n.primeFactors.sup id)

/-- Membership in OEIS A378018: primes `p` expressible as `A060735 k ± q` for some `k ≥ 1`,
where `q = nextPrimeFactor (A060735 k)`. -/
def InA378018 (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k ≥ 1,
    let a := A060735 k
    let q := nextPrimeFactor a
    p + q = a ∨ p = a + q

theorem main : Set.Infinite {p : ℕ | InA378018 p} := by
  sorry

end OMA.S_oeis_a378018
