import Mathlib

/-!
# A332886: partition numbers dividing the n-th partition number

Source: https://oeis.org/A332886
Credit: @jarrettbranch

A332886: `a(n)` is the number of partition numbers that divide the `n`-th partition number
(counted without multiplicity): `1, 1, 2, 2, 2, 2, 2, 4, ...` (offset 0). For example
`p(7) = 15` is divisible by the partition numbers `1, 3, 5, 15`, so `a(7) = 4`. The entry records:
*Conjecture: every positive integer occurs infinitely many times.*

Conventions:
* The partition number `p(n)` is `Fintype.card (Nat.Partition n)`.
* "Counted without multiplicity" means distinct values: `a(n)` is the number of distinct values
  `p(k)` that divide `p(n)`. They are all at most `p(n)`, so the set is finite and `Set.ncard` is its
  size.
-/

namespace OMA.S_oeis_a332886

/-- The partition number `p(n)`. -/
def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- `a(n)`: the number of distinct partition numbers dividing `p(n)`. -/
noncomputable def a (n : ℕ) : ℕ := {v : ℕ | (∃ k : ℕ, v = p k) ∧ v ∣ p n}.ncard

/-- OEIS A332886 conjecture: every positive integer occurs infinitely many times. -/
theorem main : ∀ m : ℕ, 1 ≤ m → {n : ℕ | a n = m}.Infinite := by
  sorry

end OMA.S_oeis_a332886
