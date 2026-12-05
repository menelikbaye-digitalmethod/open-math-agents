import Mathlib

/-!
# A340539: a(n) is the least prime that is the concatenation of two n-digit primes, and such that the concatenation of the same primes in the other order is also prime or 0 if no such prime exists.

Source: https://oeis.org/A340539
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A340539 (J. M. Bergot and Robert Israel, Jan 10 2021),
Chai Wah Wu, Jan 13 2021: Conjecture: a(n) > 0 and for n > 1 the first n digits of a(n) =
A003617(n).

Conventions:
* The sequence has offset 1 (data 37, 1123, 101107, 10091789, 1000710709, 100003100363,
  10000031000303, 1000001910002521, 100000007100010321, 10000000071000000349,
  1000000001910000000799, 100000000003100000009939, ...).
* An n-digit prime is a prime p with 10^(n-1) <= p < 10^n; the concatenation of two n-digit
  numbers p, q is p*10^n + q. A003617(n) is the smallest n-digit prime (`IsLeast`).
* a(n) is the least prime p*10^n + q, with p and q n-digit primes, such that q*10^n + p is also
  prime. a(n) > 0 says that such p, q exist (first conjunct, for all n >= 1). For n > 1 the first
  n digits of a(n) form the smallest n-digit prime P exactly when some n-digit prime q makes
  P*10^n + q and q*10^n + P both prime (second conjunct).
-/

namespace OMA.S_oeis_a340539

/-- p and q are n-digit primes whose two concatenations are both prime. -/
def Good (n p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ 10 ^ (n - 1) ≤ p ∧ p < 10 ^ n ∧ 10 ^ (n - 1) ≤ q ∧ q < 10 ^ n ∧
    (p * 10 ^ n + q).Prime ∧ (q * 10 ^ n + p).Prime

/-- The conjecture recorded in A340539. -/
theorem main : (∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, Good n p q) ∧
    ∀ n P : ℕ, 1 < n → IsLeast {p : ℕ | p.Prime ∧ 10 ^ (n - 1) ≤ p} P → ∃ q : ℕ, Good n P q := by
  sorry

end OMA.S_oeis_a340539
