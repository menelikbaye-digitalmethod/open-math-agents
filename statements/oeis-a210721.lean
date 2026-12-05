import Mathlib

/-!
# OEIS A210721: smallest trial division companion of the n-th prime

Source: https://oeis.org/A210721
Credit: @max-otc

Claim: for every n ≥ 1, a(n) < prime(n)^2 * (π^(-2π) + log((prime(n)+1)/prime(n))).
Conventions: offset 1, so prime(n) is `Nat.nth Nat.Prime (n-1)`. A positive m is a companion of a prime p if every prime q with q^2 ≤ p
divides |p^2 - d^2| for some divisor d of m. Here `primeFactors` of 0 is empty, so a divisor d = p contributes nothing.
a(n) is the least such m. The real power uses `Real.rpow`.
-/

namespace OMA.S_oeis_a210721

/-- m is a trial division companion of p. -/
def IsCompanion (p m : ℕ) : Prop :=
  0 < m ∧ ∀ q : ℕ, q.Prime → q * q ≤ p →
    ∃ d ∈ m.divisors, q ∈ (Int.natAbs ((p : ℤ) ^ 2 - (d : ℤ) ^ 2)).primeFactors

/-- a n is the smallest trial division companion of the n-th prime (offset 1). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | IsCompanion (Nat.nth Nat.Prime (n - 1)) m}

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℝ) < ((Nat.nth Nat.Prime (n - 1) : ℕ) : ℝ) ^ 2 *
      (Real.pi ^ (-(2 * Real.pi)) +
        Real.log ((((Nat.nth Nat.Prime (n - 1) : ℕ) : ℝ) + 1) /
          ((Nat.nth Nat.Prime (n - 1) : ℕ) : ℝ))) := by
  sorry

end OMA.S_oeis_a210721
