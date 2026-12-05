import Mathlib

/-!
The question asks for the asymptotics of p(n, k), the number of partitions of n into k parts that
are all odd primes. This file states the parity constraint on such partitions: a multiset of k odd
primes has sum ≡ k (mod 2), so p(n, k) = 0 whenever n and k have different parity.

Source: https://mathoverflow.net/questions/58408
-/

namespace OMA.S_mo_58408

/-- The sum of a multiset of odd primes has the parity of its number of elements. -/
theorem main : ∀ s : Multiset ℕ, (∀ q ∈ s, q.Prime ∧ Odd q) → s.sum % 2 = Multiset.card s % 2 := by
  sorry

end OMA.S_mo_58408
