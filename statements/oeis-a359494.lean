import Mathlib

/-!
# OEIS A359494: zeroless numbers that are products of powers of their own digits

Source: https://oeis.org/A359494
Credit: Sudharsan Rajendiran

A359494 lists the zeroless numbers k which can be written as a product of powers whose bases are
digits of k and whose exponents are nonnegative integers: 1, 2, ..., 9, 25, 32, 36, 64, 125, 128,
135, 175, 216, ... (e.g. 672 = 6^2 * 7^1 * 2^4).

David A. Corneth (Jan 28 2023) conjectures that the sequence is finite (it is a subsequence of
A238985, conjectured finite), and Felix Huber (Apr 11 2024) observes that it seems to contain
exactly 11055 terms. We state both, as a conjunction.

Conventions: digits are Nat.digits 10 k; zeroless means 0 is not a digit; since a digit may occur
several times, using one exponent per distinct digit (e d for digit d) is equivalent to one
exponent per digit position.
-/

namespace OMA.S_oeis_a359494

/-- k is zeroless and is a product of nonnegative powers of its own decimal digits. -/
def IsTerm (k : ℕ) : Prop :=
  0 < k ∧ 0 ∉ Nat.digits 10 k ∧
    ∃ e : ℕ → ℕ, k = ∏ d ∈ (Nat.digits 10 k).toFinset, d ^ e d

/-- Corneth's and Huber's conjectures: A359494 is finite, with exactly 11055 terms. -/
theorem main : {k : ℕ | IsTerm k}.Finite ∧ {k : ℕ | IsTerm k}.ncard = 11055 := by
  sorry

end OMA.S_oeis_a359494
