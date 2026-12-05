import Mathlib

/-!
# OEIS A342172: the most common prime signature among n-bit numbers is unique

Source: https://oeis.org/A342172
Credit: Sudharsan Rajendiran

A342172(n) is the smallest `n`-bit number having the most common prime signature among the `n`-bit
numbers `I_n = [2^(n-1), 2^n - 1]` (data 1, 2, 5, 10, 17, 33, 65, ...). The entry (checked for
`n ≤ 34`) conjectures that for all `n ≥ 1` only one prime signature occurs in `I_n` with the maximum
frequency. We state: for every `n ≥ 1` there is a signature `S` whose count in `I_n` is strictly
larger than the count of every other signature `T`.

Conventions: the prime signature of `m` is the multiset of the exponents in its prime factorization,
`sig m = m.primeFactors.val.map m.factorization` (so `sig 1 = 0`, the empty multiset). The count of
`S` in `I_n` is the number of `m ∈ [2^(n-1), 2^n - 1]` with `sig m = S`; signatures not occurring have
count 0, so quantifying over all multisets `T ≠ S` is the same as over the occurring ones.
-/

namespace OMA.S_oeis_a342172

/-- The prime signature of `m`: the multiset of exponents of its prime factorization. -/
noncomputable def sig (m : ℕ) : Multiset ℕ :=
  m.primeFactors.val.map fun p => m.factorization p

/-- The number of `n`-bit numbers with prime signature `S`. -/
noncomputable def count (n : ℕ) (S : Multiset ℕ) : ℕ :=
  ((Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter fun m => sig m = S).card

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ S : Multiset ℕ, ∀ T : Multiset ℕ, T ≠ S → count n T < count n S := by
  sorry

end OMA.S_oeis_a342172
