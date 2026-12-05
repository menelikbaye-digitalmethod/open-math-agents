import Mathlib

/-!
# A088254: Primes p with property that if p = prime(k), if the product of all composite numbers between prime(k) and prime(k+1) is one less than a prime.

Source: https://oeis.org/A088254
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A088254 (Amarnath Murthy, Sep 27 2003): Conjecture: the
sequence is infinite.

Conventions:
* The sequence has offset 1 (data 2, 3, 5, 11, 13, 17, 19, 29, 37, 41, 43, 53, ...).
* For a prime p, the next prime q is the prime q > p with no prime strictly between p and q; the
  composite numbers between p and q are then all the integers of the open interval (p, q)
  (`Finset.Ioo p q`), and their product (1 if there is none, as for p = 2) must be one less than a
  prime.
-/

namespace OMA.S_oeis_a088254

/-- The conjecture recorded in A088254. -/
theorem main : Set.Infinite {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ (∀ m : ℕ, p < m → m < q → ¬ m.Prime) ∧
    ((∏ c ∈ Finset.Ioo p q, c) + 1).Prime} := by
  sorry

end OMA.S_oeis_a088254
