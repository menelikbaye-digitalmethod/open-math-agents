import Mathlib

/-!
# OEIS A397260: indices of records in A093811

Source: https://oeis.org/A397260
Credit: Sudharsan Rajendiran

A093811(n) is the sum of the digital products (A007954) of the divisors of `n`. A397260 lists the
indices of records in A093811, i.e. the `n ≥ 1` with `A093811(m) < A093811(n)` for all `1 ≤ m < n`.
The OEIS entry conjectures that the following numbers are always in this sequence:
`8*10^k - 2` and `16*10^k - 4` for all `k ≥ 0`; `10^k - 4` and `6*10^k - 12` for all `k ≥ 1`;
and `10^k - 2` for all `k > 4`. We state these five families as a conjunction. (The entry also gives
a longer, informally described list of digit patterns; we do not include it.)

Conventions: the digital product of `m` is the product of its decimal digits
(`(Nat.digits 10 m).prod`); a record index is strict (`A093811(m) < A093811(n)` for all smaller
positive `m`).
-/

namespace OMA.S_oeis_a397260

/-- A007954: the product of the decimal digits of `m`. -/
def digProd (m : ℕ) : ℕ := (Nat.digits 10 m).prod

/-- A093811(n): the sum of the digital products of the divisors of `n`. -/
def A (n : ℕ) : ℕ := ∑ d ∈ n.divisors, digProd d

/-- `n` is a term of A397260: an index of a record in A093811. -/
def IsRecord (n : ℕ) : Prop := 0 < n ∧ ∀ m : ℕ, 0 < m → m < n → A m < A n

theorem main :
    (∀ k : ℕ, IsRecord (8 * 10 ^ k - 2)) ∧
    (∀ k : ℕ, IsRecord (16 * 10 ^ k - 4)) ∧
    (∀ k : ℕ, 1 ≤ k → IsRecord (10 ^ k - 4)) ∧
    (∀ k : ℕ, 1 ≤ k → IsRecord (6 * 10 ^ k - 12)) ∧
    (∀ k : ℕ, 4 < k → IsRecord (10 ^ k - 2)) := by
  sorry

end OMA.S_oeis_a397260
