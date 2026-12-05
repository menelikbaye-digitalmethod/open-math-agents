import Mathlib

/-!
# A210531: Number of nonnegative integers k<n with n+k^3 practical.

Source: https://oeis.org/A210531
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A210531 (Zhi-Wei Sun, Jan 28 2013), first sentence:
Conjecture: a(n)>0 for all n>0.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 2, 2, 1, 2, 4, 2, 2, 2, 3, ...).
* A positive integer m is practical (A005153) if every natural number k <= sigma(m) is a sum of
  distinct divisors of m; this is the helper `Practical`, where sigma(m) is the sum over
  `Nat.divisors m` and a sum of distinct divisors is the sum over a subset of `Nat.divisors m`. 0
  is not practical.
* a(n) > 0 says that a number k with the property in the OEIS name exists; this existence
  statement is what is formalized.
* Only the first sentence of the conjecture is formalized.
-/

namespace OMA.S_oeis_a210531

/-- m is a practical number (A005153): m > 0 and every k <= sigma(m) is a sum of distinct
divisors of m. -/
def Practical (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

/-- The conjecture recorded in A210531. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  sorry

end OMA.S_oeis_a210531
