import Mathlib

/-!
# A379652: new prime factors of 2c+1

Source: https://oeis.org/A379652
Credit: @jarrettbranch

A379652 is `a(1) = 2`. For `n > 1`, `a(n)` = the smallest prime factor of `c = 2*a(n-1)+1` that is
not in `{a(1), ..., a(n-1)}`; if all prime factors of `c` are in `{a(1), ..., a(n-1)}`, then we try
the next value of `c`, which is `2*c+1`; and so on: `2, 5, 11, 23, 47, 19, 3, 7, 31, ...`. The entry
records: *Conjecture: this sequence is a permutation of the primes.*

Conventions:
* Starting from `x = a(n-1)`, the successive values of `c` are `c_0 = 2x + 1` and
  `c_(j+1) = 2 c_j + 1`, i.e. `c_j = 2^(j+1) (x + 1) - 1`. The procedure takes the least `j` for
  which `c_j` has a prime factor outside the list, then the least such prime factor.
* `terms n` is the list `[a(1), ..., a(n+1)]`. The terms are primes and pairwise distinct by
  construction, so the conjecture says that every prime occurs. `main` states this.
-/

namespace OMA.S_oeis_a379652

/-- `c x j = 2^(j+1) (x + 1) - 1`, the `j`-th candidate value of `c` after the term `x`. -/
def c (x j : ℕ) : ℕ := 2 ^ (j + 1) * (x + 1) - 1

/-- The term following `x`, given the list `L` of terms so far. -/
noncomputable def next (L : List ℕ) (x : ℕ) : ℕ :=
  let j := sInf {j | ∃ p : ℕ, p.Prime ∧ p ∣ c x j ∧ p ∉ L}
  sInf {p | p.Prime ∧ p ∣ c x j ∧ p ∉ L}

/-- `terms n = [a(1), ..., a(n+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | n + 1 =>
    let L := terms n
    L ++ [next L (L.getLast?.getD 2)]

/-- OEIS A379652 conjecture: the sequence is a permutation of the primes, i.e. every prime
occurs. -/
theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, p ∈ terms n := by
  sorry

end OMA.S_oeis_a379652
