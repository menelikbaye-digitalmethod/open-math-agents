import Mathlib

/-!
# A132794: Numbers n such that sigma(phi(n)) -phi(n) -1 = phi(sigma(n) -n -1).

Source: https://oeis.org/A132794
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A132794 (Paolo P. Lava and Giorgio Balzarotti, Aug 31
2007), Jon Maiga, Dec 14 2018: Conjecture: a(n)=2^(A000043(n)+1)

Conventions:
* The sequence has offset 1 (data 8, 16, 64, 256, 16384, 262144, 1048576, 4294967296, ...).
* sigma(m) is the sum of the divisors of m and phi is `Nat.totient`. The argument sigma(n) - n - 1
  of phi must be a positive integer (phi(0) is not defined; the primes, for which it is 0, are not
  terms), and the equation sigma(phi(n)) - phi(n) - 1 = phi(sigma(n) - n - 1) is written without
  the outer subtraction (predicate `T`).
* A000043 is the sequence of Mersenne exponents, the numbers p with 2^p - 1 prime. Both sequences
  are increasing, so a(n) = 2^(A000043(n)+1) for all n says that the terms are exactly the numbers
  2^(p+1) with 2^p - 1 prime; this equality of sets is stated.
-/

namespace OMA.S_oeis_a132794

/-- sigma(m), the sum of the divisors of m. -/
def sig (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

/-- n is a term of A132794. -/
def T (n : ℕ) : Prop :=
  n + 1 < sig n ∧ sig (Nat.totient n) = Nat.totient n + 1 + Nat.totient (sig n - n - 1)

/-- The conjecture recorded in A132794. -/
theorem main : {n : ℕ | T n} = {n : ℕ | ∃ p : ℕ, (2 ^ p - 1).Prime ∧ n = 2 ^ (p + 1)} := by
  sorry

end OMA.S_oeis_a132794
