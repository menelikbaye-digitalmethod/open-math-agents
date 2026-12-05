import Mathlib

/-!
# OEIS A338121: positive integers not divisible by 6 that are not x^2+y^2+z^2+w^2 with x+y=4^k

Source: https://oeis.org/A338121
Credit: @max-otc

Claim: the sequence has exactly the 23 listed terms, i.e. a positive n with 6 ∤ n is
not representable as x^2+y^2+z^2+w^2 (x,y,z,w ≥ 0, x+y = 4^k, k ≥ 1) iff n is in the list.
Conventions: offset 1. The existential search is bounded by n (x,y,z,w ≤ n and k ≤ n), which is
harmless since x^2 ≤ n and 4^k = x+y ≤ 2n, so this is equivalent to the unbounded statement.
-/

namespace OMA.S_oeis_a338121

/-- n is positive, not divisible by 6, and has no representation
n = x^2+y^2+z^2+w^2 with x+y = 4^k, k ≥ 1 (search bounded by n, which is equivalent). -/
abbrev P (n : ℕ) : Prop :=
  0 < n ∧ ¬ (6 ∣ n) ∧
    ¬ ∃ k ∈ Finset.range (n + 1), 1 ≤ k ∧ ∃ x ∈ Finset.range (n + 1), ∃ y ∈ Finset.range (n + 1),
      ∃ z ∈ Finset.range (n + 1), ∃ w ∈ Finset.range (n + 1),
        x + y = 4 ^ k ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

theorem main : ∀ n : ℕ, P n ↔ n ∈ ({1,2,3,4,5,7,31,43,67,79,85,87,103,115,475,643,1015,1399,1495,1723,1819,1939,1987} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a338121
