import Mathlib

/-!
# A236485: Primes p such that gpf(lpf(m)-1) = gpf(gpf(m)-1), where m = 2^p-1 is Mersenne composite.

Source: https://oeis.org/A236485
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236485 (Thomas Ordowski, Jan 27 2014): Conjecture:
finitely many such p and gpf(lpf(m)-1) = gpf(gpf(m)-1) = p.

Conventions:
* The sequence has offset 1 (data 11, 29, 53, ...).
* lpf(m) is the least prime factor `Nat.minFac m`; gpf(x) is the greatest prime factor, the
  maximum of `Nat.primeFactors x` (helper `gpf`, with gpf 1 = 0, never used for the relevant
  arguments). The terms are the primes p with m = 2^p - 1 composite (not prime) and gpf(lpf(m) -
  1) = gpf(gpf(m) - 1). The conjecture says that there are finitely many terms and that for each
  term this common value equals p.
-/

namespace OMA.S_oeis_a236485

/-- The greatest prime factor of x (0 for x <= 1). -/
def gpf (x : ℕ) : ℕ := x.primeFactors.sup id

/-- p is a term of A236485. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ ¬ (2 ^ p - 1).Prime ∧ gpf ((2 ^ p - 1).minFac - 1) = gpf (gpf (2 ^ p - 1) - 1)

/-- The conjecture recorded in A236485. -/
theorem main : Set.Finite {p : ℕ | T p} ∧
    ∀ p : ℕ, T p → gpf ((2 ^ p - 1).minFac - 1) = p := by
  sorry

end OMA.S_oeis_a236485
