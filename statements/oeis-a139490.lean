import Mathlib

/-!
# OEIS A139490: n such that x^2 + n*x*y + y^2 represents exactly the same primes as x^2 + m*y^2 for some m

Source: https://oeis.org/A139490

Credit: @max-otc

Conjecture: the sequence is finite and complete, i.e. the n ≥ 1 with this property are exactly
1,4,6,7,8,10,14,16,18,22,26,38,58,82,86.
Conventions: offset 1, n ≥ 1, m a positive natural number, x and y range over ℤ.
m = 0 is excluded: x^2 would represent no primes, which would wrongly match n = 2.
Not stated here: the remark that the corresponding m are idoneal numbers (A139491).
-/

namespace OMA.S_oeis_a139490

/-- The form x^2 + n*x*y + y^2 represents the prime p over the integers. -/
def repA (n p : ℕ) : Prop :=
  ∃ x y : ℤ, x ^ 2 + (n : ℤ) * x * y + y ^ 2 = (p : ℤ)

/-- The form x^2 + m*y^2 represents the prime p over the integers. -/
def repB (m p : ℕ) : Prop :=
  ∃ x y : ℤ, x ^ 2 + (m : ℤ) * y ^ 2 = (p : ℤ)

/-- n has the property: some positive m gives a form representing exactly the same primes. -/
def P (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → (repA n p ↔ repB m p)

theorem main : ∀ n : ℕ, 1 ≤ n → (P n ↔ n ∈ ({1,4,6,7,8,10,14,16,18,22,26,38,58,82,86} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a139490
