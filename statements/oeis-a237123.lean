import Mathlib

/-!
# A237123: Number of ways to write n = i + j + k with 0 < i < j < k such that phi(i), phi(j) and phi(k) are all cubes, where phi(.) is Euler's totient function.

Source: https://oeis.org/A237123
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A237123 (Zhi-Wei Sun, Feb 03 2014), first sentence:
Conjecture: For each k = 2, 3, ... there is a positive integer s(k) such that any integer n >=
s(k) can be written as i_1 + i_2 + ... + i_k with 0 < i_1 < i_2 < ... < i_k such that all those
phi(i_1), phi(i_2), ..., phi(i_k) are k-th powers.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ...).
* The integers i_1, ..., i_k are the values of a function x on `Fin k`; a k-th power is t^k for a
  natural number t; phi is `Nat.totient`.
* 0 < i_1 < ... < i_k says that x is strictly increasing (`StrictMono`) with positive values. Only
  the first sentence is formalized (the particular values of s(k) are a separate claim). The terms
  of the sequence count the representations for k = 3.
-/

namespace OMA.S_oeis_a237123

/-- The conjecture recorded in A237123. -/
theorem main : ∀ k : ℕ, 2 ≤ k → ∃ s : ℕ, 0 < s ∧ ∀ n : ℕ, s ≤ n → ∃ x : Fin k → ℕ, StrictMono x ∧
    (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧ ∀ i, ∃ t : ℕ, Nat.totient (x i) = t ^ k := by
  sorry

end OMA.S_oeis_a237123
