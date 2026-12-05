import Mathlib

/-!
# A389523: Number of ways to write n as 2*x^2 + 2*y^2 + z^2 + w^2 with x <= y and z <= w, where x,y,z,w are elements of the set {m >= 0: 2*m is zero or practical}.

Source: https://oeis.org/A389523
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A389523 (Zhi-Wei Sun, Nov 16 2025), Conjecture 1:
Conjecture 1: a(n) > 0 for each natural number n.

Conventions:
* The sequence has offset 0 (data 1, 1, 2, 1, 3, 2, 2, 1, 3, 3, 4, 2, ...).
* The set {m >= 0: 2*m is zero or practical} is the predicate `Good`. A positive integer m is
  practical (A005153) if every natural number k <= sigma(m) is a sum of distinct divisors of m;
  this is the helper `Practical`, where sigma(m) is the sum over `Nat.divisors m` and a sum of
  distinct divisors is the sum over a subset of `Nat.divisors m`. 0 is not practical.
* a(n) > 0 says that n = 2*x^2 + 2*y^2 + z^2 + w^2 for some x, y, z, w in that set with x <= y and
  z <= w.
-/

namespace OMA.S_oeis_a389523

/-- m is a practical number (A005153): m > 0 and every k <= sigma(m) is a sum of distinct
divisors of m. -/
def Practical (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

/-- m >= 0 such that 2*m is zero or practical. -/
def Good (m : ℕ) : Prop := 2 * m = 0 ∨ Practical (2 * m)

/-- The conjecture recorded in A389523. -/
theorem main : ∀ n : ℕ, ∃ x y z w : ℕ, Good x ∧ Good y ∧ Good z ∧ Good w ∧ x ≤ y ∧ z ≤ w ∧
    n = 2 * x ^ 2 + 2 * y ^ 2 + z ^ 2 + w ^ 2 := by
  sorry

end OMA.S_oeis_a389523
