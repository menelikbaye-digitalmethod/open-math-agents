import Mathlib

/-!
# A309130: Smallest prime factor of A077586(n)

Source: https://oeis.org/A309130
Credit: @trnorga

A077586(n) = 2^(2^prime(n) - 1) - 1 is the double Mersenne number MM(prime(n)).
The first four values are prime (7, 127, 2147483647,
170141183460469231731687303715884105727), and A077586(n) is known to be composite
for 5 <= n <= 17; the case A077586(18) = 2^(2^61 - 1) - 1 is far beyond current
factorisations.

The conjecture, verbatim from the OEIS entry (Jeppe Stig Nielsen):

  It is conjectured that A077586(n) is composite for all n >= 5.

Equivalently (this is what `main` states): for every n >= 5 the number A077586(n)
is not a prime.  Since A077586(n) > 1 for every n, `¬ Nat.Prime` is the same as
being composite, so this is the entry's claim and not a weakening of it.

Conventions:
- prime(n) is 1-indexed as in the OEIS, i.e. prime(n) = Nat.nth Nat.Prime (n - 1);
  thus A077586(1) = 2^(2^2 - 1) - 1 = 7 and A077586(3) = 2^31 - 1 = 2147483647.
- The sequence A309130 itself is a(n) = smallest prime factor of A077586(n), which
  is A077586(n) exactly when A077586(n) is prime; `a` below is that smallest prime
  factor.  The conjecture is about the numbers A077586(n), not about `a`, and it is
  the sharp form of the observation that `a n = A077586 n` only for n <= 4.

Related remark not stated here: the entry also records the conjecture that all
terms of A309130 lie in A122094.
-/

namespace OMA.S_oeis_a309130

/-- A077586(n) = 2^(2^prime(n) - 1) - 1, where prime(n) = Nat.nth Nat.Prime (n - 1). -/
noncomputable def A077586 (n : ℕ) : ℕ := 2 ^ (2 ^ Nat.nth Nat.Prime (n - 1) - 1) - 1

/-- A309130(n): the smallest prime factor of A077586(n) (Nat.minFac). -/
noncomputable def a (n : ℕ) : ℕ := (A077586 n).minFac

/-- Conjecture (OEIS A309130, Jeppe Stig Nielsen): A077586(n) is composite for all n >= 5. -/
theorem main : ∀ n : ℕ, 5 ≤ n → ¬ (A077586 n).Prime := by
  sorry

end OMA.S_oeis_a309130
