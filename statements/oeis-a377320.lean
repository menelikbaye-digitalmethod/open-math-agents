import Mathlib

/-!
OEIS A377320 asks for the least positive distance from n at which the two
endpoints have equally many prime factors, counted with multiplicity. A082467
uses the same minimum but requires both endpoints to be prime. The bound in
A377320 is conditional on the distinct-primes version of strong Goldbach.
Sources: https://oeis.org/A377320 and https://oeis.org/A082467.
-/

namespace OMA.S_oeis_a377320

def primeGaps (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime}

def equalFactorGaps (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ k < n ∧ (n - k).primeFactorsList.length = (n + k).primeFactorsList.length}

theorem main :
    (∀ m : ℕ, 8 ≤ m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = m) →
    ∀ n : ℕ, 4 ≤ n →
      (primeGaps n).Nonempty ∧ (equalFactorGaps n).Nonempty ∧
        1 ≤ sInf (equalFactorGaps n) ∧ sInf (equalFactorGaps n) ≤ sInf (primeGaps n) := by
  sorry

end OMA.S_oeis_a377320
