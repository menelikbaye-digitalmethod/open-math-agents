import Mathlib

/-!
# A338869: shortest most frequent distance among the first n primes

Source: https://oeis.org/A338869
Credit: @jarrettbranch

A338869 is the shortest most frequent distance among the first `n` primes:
`1, 1, 2, 2, 2, 2, 2, 6, 6, ...` (offset 2). The entry records: *Conjecture: Shortest most frequent
distance among first n primes is a primorial number (A002110) for n>1.*

Conventions:
* The distances are all differences `p_j - p_i` between two of the first `n` primes (`i < j`), not
  only consecutive gaps. This is what the data require: among `2, 3, ..., 23` (`n = 9`) the distance
  `6` occurs 5 times while `2` and `4` occur 4 times each, and `a(9) = 6`.
* `freq n d` is the number of pairs `i < j < n` with `prime(j) - prime(i) = d`. The shortest most
  frequent distance is the least `d ≥ 1` whose frequency is maximal (every frequency is at most
  `n^2`).
* The primorials (A002110) are `∏_{i<k} Nat.nth Nat.Prime i` for `k ≥ 0`: `1, 2, 6, 30, ...`.
-/

namespace OMA.S_oeis_a338869

/-- The number of pairs `i < j < n` with `prime(j+1) - prime(i+1) = d`. -/
noncomputable def freq (n d : ℕ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter
    (fun ij => ij.1 < ij.2 ∧ Nat.nth Nat.Prime ij.2 - Nat.nth Nat.Prime ij.1 = d)).card

/-- The shortest most frequent distance among the first `n` primes. -/
noncomputable def champion (n : ℕ) : ℕ := sInf {d | 1 ≤ d ∧ ∀ e : ℕ, 1 ≤ e → freq n e ≤ freq n d}

/-- OEIS A338869 conjecture: for `n > 1` the shortest most frequent distance among the first `n`
primes is a primorial. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ k : ℕ, champion n = ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i := by
  sorry

end OMA.S_oeis_a338869
