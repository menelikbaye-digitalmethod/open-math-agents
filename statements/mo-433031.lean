import Mathlib

/-!
# Least positive integer with distinct residues at the first n primes

Source: https://mathoverflow.net/questions/433031

For any increasing nonempty finite list of primes, the least positive integer
with pairwise distinct residues is smaller than their product. It is at least the
second largest prime when there are two or more primes, and its value plus one
is at least the length of the list. Applying this to the initial prime segment
gives bounds for the sequence in the question.
-/

namespace OMA.S_mo_433031

theorem main : ∀ (n : ℕ) (p : Fin n → ℕ), 0 < n → StrictMono p → (∀ i, (p i).Prime) →
    ∃ a : ℕ, IsLeast {b : ℕ | 0 < b ∧ Function.Injective (fun i => b % p i)} a ∧
      n ≤ a + 1 ∧ a < ∏ i, p i ∧ ∀ i j, i < j → p i ≤ a := by
  sorry

end OMA.S_mo_433031
