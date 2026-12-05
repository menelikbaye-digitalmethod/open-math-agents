import Mathlib

/-!
# OEIS A329343

[Source](https://oeis.org/A329343). Primorial inflation is
[OEIS A108951](https://oeis.org/A108951).

Replace each prime factor of `n` with its primorial, preserving multiplicities.
Then expand the resulting integer in primorial base. The sequence is the
difference between the highest and lowest indices of its nonzero digits.
The conjecture says the record positions are the positions where each consecutive
nonnegative value first occurs, beginning with value 0 at position 1.
-/

namespace OMA.S_oeis_a329343

/-- Replace each prime by the product of all primes at most that prime. -/
def inflate (n : ℕ) : ℕ := n.factorization.prod fun p e => primorial p ^ e

/-- The product of the first `i` primes, the place value of primorial digit `i`. -/
noncomputable def placeValue (i : ℕ) : ℕ :=
  (Finset.range i).prod (Nat.nth Nat.Prime)

/-- The indices of the nonzero primorial-base digits. Each place value is
at least `2^i`, hence indices above the base-2 logarithm have zero digit. -/
noncomputable def support (m : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 m + 1)).filter fun i =>
    (m / placeValue i) % Nat.nth Nat.Prime i ≠ 0

/-- The difference of the greatest and least indices, expressed as the
largest difference of two elements of the support. -/
noncomputable def spread (n : ℕ) : ℕ :=
  let indices := support (inflate n)
  (indices.product indices).sup fun p => p.1 - p.2

theorem main :
    ∀ m : ℕ, ∃ n : ℕ, 0 < n ∧ spread n = m ∧
      ∀ k : ℕ, 0 < k → k < n → spread k < m := by
  sorry

end OMA.S_oeis_a329343
