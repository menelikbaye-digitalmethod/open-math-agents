import Mathlib

/-!
# A340487: a(n) is the least prime that is the concatenation of two n-digit primes, or 0 if there are none.

Source: https://oeis.org/A340487
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A340487 (J. M. Bergot and Robert Israel, Jan 10 2021),
Chai Wah Wu, Jan 13 2021: Conjecture: a(n) > 0 and the first n digits of a(n) = A003617(n).

Conventions:
* The sequence has offset 1 (data 23, 1117, 101107, 10091021, 1000710181, 100003100129,
  10000031000171, 1000001910000349, 100000007100000541, 10000000071000000349,
  1000000001910000000319, 100000000003100000000063, ...).
* An n-digit prime is a prime p with 10^(n-1) <= p < 10^n; the concatenation of two n-digit
  numbers p, q is p*10^n + q. A003617(n) is the smallest n-digit prime (`IsLeast`).
* a(n) is the least prime that is a concatenation of two n-digit primes. It is positive and its
  first n digits form the smallest n-digit prime P exactly when P*10^n + q is prime for some
  n-digit prime q (the least concatenated prime then starts with P). This is stated for all n >=
  1.
-/

namespace OMA.S_oeis_a340487

/-- The conjecture recorded in A340487. -/
theorem main : ∀ n P : ℕ, 1 ≤ n → IsLeast {p : ℕ | p.Prime ∧ 10 ^ (n - 1) ≤ p} P →
    ∃ q : ℕ, q.Prime ∧ 10 ^ (n - 1) ≤ q ∧ q < 10 ^ n ∧ (P * 10 ^ n + q).Prime := by
  sorry

end OMA.S_oeis_a340487
