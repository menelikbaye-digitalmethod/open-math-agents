import Mathlib

/-!
# About semiprimal representations of 1: Conjecture A_1

Source: https://mathoverflow.net/questions/355009 (user153451, March 2020).
Credit: @ivillar

Status: open conjecture (user153451, MathOverflow, March 2020), Conjecture A_1 of the question.

The question: Conjecture A_1: For every m in ℕ \ {1} there exist mutually different primes
p_{r_1}, ..., p_{r_m} and mutually different primes b_{w_1}, ..., b_{w_m} and numbers
i_1, ..., i_m in {1, 2} such that Sum_{k=1..m} (-1)^{i_k} b_{w_k} p_{r_k} = 1.
Is this known to be true? If not known to be true, I conjecture it is true.

Formalization notes:
* m ranges over the integers m >= 2 (ℕ \ {1} with ℕ = {1, 2, 3, ...}; for the empty sum, m = 0,
  the claim is void).
* The m primes p_{r_k} are given as an injective family `p : Fin m → ℕ` of primes, and likewise
  `b`; the exponents are `i : Fin m → ℕ` with values 1 or 2; the sum is computed in ℤ.
* Only Conjecture A_1 is stated here; the further Conjecture B (infinitely many representations)
  and the strengthening A_2 (a single plus sign) of the question are not part of `main`.
-/

namespace OMA.S_mo_355009

/-- Conjecture A_1: for every m >= 2, 1 is a signed sum of m products b_k p_k, with the p_k
mutually different primes and the b_k mutually different primes. -/
theorem main : ∀ m : ℕ, 2 ≤ m →
    ∃ p b i : Fin m → ℕ, (∀ k, (p k).Prime) ∧ Function.Injective p ∧
      (∀ k, (b k).Prime) ∧ Function.Injective b ∧ (∀ k, i k = 1 ∨ i k = 2) ∧
      ∑ k, (-1 : ℤ) ^ (i k) * (b k : ℤ) * (p k : ℤ) = 1 := by
  sorry

end OMA.S_mo_355009
