import Mathlib

/-!
# A262439: Number of primes not exceeding 1+n*(n+1)/2.

Source: https://oeis.org/A262439
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A262439 (Zhi-Wei Sun, Sep 22 2015), part (i):
Conjecture: (i) The sequence is strictly increasing, and also a(n)^(1/n) > a(n+1)^(1/(n+1)) for
all n = 3,4,....

Conventions:
* The sequence has offset 1 (data 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 19, 22, ...).
* pi(x) is `Nat.primeCounting x`, the number of primes not exceeding x. a(n) = pi(1 + n(n+1)/2)
  (helper `a`; n(n+1)/2 is exact). Strictly increasing is stated as a(n) < a(n+1) for all n >= 1
  (the offset); the roots are real powers (`Real.rpow`). Only part (i) is formalized.
-/

namespace OMA.S_oeis_a262439

/-- a(n) = pi(1 + n(n+1)/2). -/
def a (n : ℕ) : ℕ := Nat.primeCounting (1 + n * (n + 1) / 2)

/-- The conjecture recorded in A262439. -/
theorem main : (∀ n : ℕ, 1 ≤ n → a n < a (n + 1)) ∧
    ∀ n : ℕ, 3 ≤ n → ((a (n + 1) : ℝ) ^ ((1 : ℝ) / (n + 1))) < (a n : ℝ) ^ ((1 : ℝ) / n) := by
  sorry

end OMA.S_oeis_a262439
