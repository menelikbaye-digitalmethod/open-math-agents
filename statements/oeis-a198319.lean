import Mathlib

namespace OMA.S_oeis_a198319

/-- The primes are indexed from zero. Count those strictly between
`n` times the `i`-th prime and `n` times the next prime. -/
private noncomputable def scaledGapCount (n i : ℕ) : ℕ :=
  ((Finset.Ioo (n * Nat.nth Nat.Prime i) (n * Nat.nth Nat.Prime (i + 1))).filter
    Nat.Prime).card

/-- Shevelev and Moses, OEIS A198319 (https://oeis.org/A198319).
Assuming infinitely many twin primes, each term from the twelfth
onward is either 2 or the smaller prime in a twin pair. The entry
starts at index 2, so the twelfth term has index 13. A term is
specified by a least witness to the six-prime interval condition. -/
theorem main :
    Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime} →
      ∀ (n i : ℕ), 13 ≤ n → IsLeast {j : ℕ | scaledGapCount n j = 6} i →
        let p := Nat.nth Nat.Prime i
        p = 2 ∨ (p.Prime ∧ (p + 2).Prime) := by
  sorry

end OMA.S_oeis_a198319
