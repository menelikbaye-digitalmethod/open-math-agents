import Mathlib

/-!
# OEIS A361469: a(n) = bigomega(A249670(A003961(n)))

Source: https://oeis.org/A361469
Credit: Sudharsan Rajendiran

A361469(n) (offset 1) is `bigomega(A249670(A003961(n)))`, where A003961 is the prime shift
(replace every prime `p` in the factorization of `n` by the next prime) and A249670(m) is the
numerator of `sigma(m)/m` times its denominator. The entry (Antti Karttunen) conjectures that
there are no 1's in this sequence. We state: for every `n ≥ 1`, `a n ≠ 1`.

Conventions: `nextPrime p` is the least prime `> p` (via `Nat.find`); `shift n` is
`∏ nextPrime(p)^e` over the factorization `n = ∏ p^e` (so `shift 1 = 1`); `A249670 m` is
`(σ m / g) * (m / g)` with `g = gcd(σ m, m)`, i.e. numerator times denominator of the reduced
fraction `σ(m)/m`; bigomega is the length of `Nat.primeFactorsList` (prime factors counted with
multiplicity).
-/

namespace OMA.S_oeis_a361469

/-- The least prime strictly greater than `m`. -/
def nextPrime (m : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (m + 1))

/-- A003961: the prime shift, replacing each prime `p` of `n` by `nextPrime p`. -/
def shift (n : ℕ) : ℕ := n.factorization.prod fun p e => nextPrime p ^ e

/-- A249670(m): numerator times denominator of `sigma(m)/m` in lowest terms. -/
def A249670 (m : ℕ) : ℕ :=
  let s := ∑ d ∈ m.divisors, d
  let g := Nat.gcd s m
  (s / g) * (m / g)

/-- A361469(n) = bigomega(A249670(A003961(n))). -/
def a (n : ℕ) : ℕ := (Nat.primeFactorsList (A249670 (shift n))).length

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 1 := by
  sorry

end OMA.S_oeis_a361469
