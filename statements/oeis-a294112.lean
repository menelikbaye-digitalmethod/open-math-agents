import Mathlib

/-!
# A294112: Practical numbers z such that z^2 = x^2 + y^2 for some practical numbers x and y with gcd(x,y,z) = 4.

Source: https://oeis.org/A294112
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A294112 (Zhi-Wei Sun, Oct 22 2017), first sentence:
Conjecture: The sequence has infinitely many terms.

Conventions:
* The sequence has offset 1 (data 20, 100, 260, 340, 500, 740, 820, 1700, 2900, 3380, 4100, 5300,
  ...).
* A positive integer m is practical (A005153) if every natural number k <= sigma(m) is a sum of
  distinct divisors of m; this is the helper `Practical`, where sigma(m) is the sum over
  `Nat.divisors m` and a sum of distinct divisors is the sum over a subset of `Nat.divisors m`. 0
  is not practical.
* gcd(x,y,z) is `Nat.gcd (Nat.gcd x y) z`.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a294112

/-- m is a practical number (A005153): m > 0 and every k <= sigma(m) is a sum of distinct
divisors of m. -/
def Practical (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

/-- z is a term of A294112. -/
def T (z : ℕ) : Prop :=
  Practical z ∧ ∃ x y : ℕ, Practical x ∧ Practical y ∧ z ^ 2 = x ^ 2 + y ^ 2 ∧
    Nat.gcd (Nat.gcd x y) z = 4

/-- The conjecture recorded in A294112. -/
theorem main : Set.Infinite {z : ℕ | T z} := by
  sorry

end OMA.S_oeis_a294112
