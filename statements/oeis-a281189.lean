import Mathlib

/-!
# A281189: composites with the same base-2n digits as their prime factors

Source: https://oeis.org/A281189
Credit: @jarrettbranch

A281189: `a(n)` is the first composite number having the same base-`(2n)` digits as its prime
factors (with multiplicity), excluding zero digits: `15, 85, 57, 85, 1111, ...`. (For example,
`15 = 1111_2` and `15 = 3 * 5 = 11_2 * 101_2`, whose nonzero digits are again four `1`s.) The entry
records: *Conjecture: a(n) always exceeds 0.*

Conventions:
* For `b ≥ 2`, `nz b m` is the multiset of nonzero base-`b` digits of `m`. A composite `m`
  qualifies in base `b` when `nz b m` equals the sum of `nz b q` over the prime factors `q` of `m`
  with multiplicity (`Nat.primeFactorsList m`).
* "`a(n)` exceeds 0" means that such a composite exists in base `2n`, for every `n ≥ 1`.
-/

namespace OMA.S_oeis_a281189

/-- The multiset of nonzero base-`b` digits of `m`. -/
def nz (b m : ℕ) : Multiset ℕ := ((Nat.digits b m).filter (· ≠ 0) : Multiset ℕ)

/-- `m` has the same nonzero base-`b` digits as its prime factors, counted with multiplicity. -/
def SameDigits (b m : ℕ) : Prop := nz b m = ((Nat.primeFactorsList m).map (nz b)).sum

/-- OEIS A281189 conjecture: for every `n ≥ 1` there is a composite number with the same nonzero
base-`2n` digits as its prime factors. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 < m ∧ ¬ m.Prime ∧ SameDigits (2 * n) m := by
  sorry

end OMA.S_oeis_a281189
