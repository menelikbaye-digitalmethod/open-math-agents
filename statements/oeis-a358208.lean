import Mathlib

/-!
# A358208: sharing a factor with the running sum of aliquot sums

Source: https://oeis.org/A358208
Credit: @jarrettbranch

A358208 is `a(1) = 1, a(2) = 2, a(3) = 3`; for `n > 3`, `a(n)` is the smallest positive number not
occurring earlier that shares a factor with `Sum_{k=1..n-1} A001065(k)`, where `A001065(k)` is the
sum of the proper divisors of `k`: `1, 2, 3, 4, 5, 6, 8, 13, 10, ...`. The entry records:
*Conjecture: the sequence is a permutation of the positive integers.*

Conventions:
* `A001065(k)` is `∑ d ∈ Nat.properDivisors k, d`. The sum is over the indices `k = 1..n-1` (not
  over the terms), as in the entry's example: `a(7) = 8` because
  `∑_{k=1}^{6} A001065(k) = 12`.
* "Shares a factor" is `gcd > 1`. `terms n` is `[a(1), ..., a(n+3)]`, so the next term has index
  `N = n + 4` and uses the sum over `k = 1..n+3`. A multiple of that sum always qualifies (the sum
  is at least 2 from `N = 4` on), so `sInf` is the actual minimum.
* The sequence is injective by construction, so being a permutation means every positive integer
  occurs. `main` states this.
-/

namespace OMA.S_oeis_a358208

/-- `∑_{k=1}^{m} A001065(k)`, the sum of the aliquot sums of `1, ..., m`. -/
def aliquotTotal (m : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 m, ∑ d ∈ Nat.properDivisors k, d

/-- `terms n = [a(1), ..., a(n+3)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | n + 1 =>
    let L := terms n
    L ++ [sInf {m | 1 ≤ m ∧ m ∉ L ∧ 1 < Nat.gcd m (aliquotTotal (n + 3))}]

/-- OEIS A358208 conjecture: the sequence is a permutation of the positive integers, i.e. every
positive integer occurs. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, m ∈ terms n := by
  sorry

end OMA.S_oeis_a358208
