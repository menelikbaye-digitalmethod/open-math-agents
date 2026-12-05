import Mathlib

/-!
# A294472: Squarefree products with consecutive prime factors above a threshold

Source: https://oeis.org/A294472
Credit: @strickvl

The entry indexes primes starting with prime(1) = 2. Its example 70 = 2 * 5 * 7
illustrates the threshold prime(2) = 3: the odd factors 5 and 7 are consecutive,
even though 3 itself is absent.
-/

namespace OMA.S_oeis_a294472

/-- Every prime between two prime factors at or above the cutoff is also a factor. -/
def NoPrimeGapsFrom (m cutoff : ℕ) : Prop :=
  ∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, cutoff ≤ p →
    ∀ r : ℕ, r.Prime → p < r → r < q → r ∣ m

/-- The positive prime indices for which some choice of k gives the required product. -/
def admissibleIndices (n : ℕ) : Set ℕ :=
  {y | 1 ≤ y ∧ ∃ k : ℕ, 0 < k ∧ k < n ∧
    Squarefree (n * k - k ^ 2) ∧
    NoPrimeGapsFrom (n * k - k ^ 2) (Nat.nth Nat.Prime (y - 1))}

/-- The minimum z(n) exists and is at least 1 for every n > 1. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ z : ℕ, IsLeast (admissibleIndices n) z ∧ 1 ≤ z := by
  sorry

end OMA.S_oeis_a294472
