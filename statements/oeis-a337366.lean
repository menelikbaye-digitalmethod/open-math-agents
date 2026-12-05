import Mathlib

/-!
# A337366: Number of representations of A036691(n) as a sum of 3 nonnegative cubes.

Source: https://oeis.org/A337366
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A337366 (Altug Alkan, Aug 25 2020), Conjecture I:
Conjecture I: a(n) = 0 only for n = 1. That is, any product of first n > 1 composite numbers is a
sum of at most 3 positive cubes.

Conventions:
* The sequence has offset 0 (data 1, 0, 1, 1, 2, 1, 1, 2, 1, 4, 6, 3, ...).
* The composite numbers are the m > 1 that are not prime; `Nat.nth` of this predicate is the
  (i+1)-st composite (0-indexed: 4, 6, 8, ...). A036691(n) is the product of the first n of them
  (the empty product 1 for n = 0). a(n) counts representations as a sum of 3 nonnegative cubes, so
  a(n) > 0 says that the product is x^3 + y^3 + z^3 for some natural x, y, z. The conjecture says
  this holds for every n != 1 (n >= 0, the offset); that a(1) = 0 (4 is not such a sum) is a
  finite check, not part of the statement.
-/

namespace OMA.S_oeis_a337366

/-- The product of the first n composite numbers (A036691). -/
noncomputable def cp (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) i

/-- The conjecture recorded in A337366. -/
theorem main : ∀ n : ℕ, n ≠ 1 → ∃ x y z : ℕ, cp n = x ^ 3 + y ^ 3 + z ^ 3 := by
  sorry

end OMA.S_oeis_a337366
