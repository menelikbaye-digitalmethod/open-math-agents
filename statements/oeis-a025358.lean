import Mathlib

/-!
# A025358: the even members of the four-nonzero-squares sequence

Source: https://oeis.org/A025358
Credit: @trnorga

A025358 lists the numbers that are a sum of four nonzero squares in exactly two ways;
the entry identifies it with the set of n such that A025428(n) = 2. The count of ways
used here is the one of the entry's Maple program (Robert Israel): unordered quadruples
1 <= a <= b <= c <= d of positive integers with a^2 + b^2 + c^2 + d^2 = n.

Robert Israel's conjecture (Nov 03 2017) reads: the even members of this sequence are all
numbers of the form k*4^m for k in [9, 17, 29], m >= 1, or k*4^m for k in
[34, 50, 54, 74, 86, 94], m >= 0. Only that direction is stated; the converse (that every
number of the listed form occurs, and occurs only twice) is not claimed by the entry and is
not claimed here.
-/

namespace OMA.S_oeis_a025358

/-- The number of ways to write `n` as an unordered sum of four nonzero squares,
i.e. the number of quadruples `1 <= a <= b <= c <= d` with `a^2 + b^2 + c^2 + d^2 = n`. -/
def ways4 (n : ℕ) : ℕ :=
  (Finset.filter
    (fun t : (ℕ × ℕ) × (ℕ × ℕ) =>
      t.1.1 ≤ t.1.2 ∧ t.1.2 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
        t.1.1 ^ 2 + t.1.2 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n)
    (((Finset.Icc 1 (Nat.sqrt n)).product (Finset.Icc 1 (Nat.sqrt n))).product
      ((Finset.Icc 1 (Nat.sqrt n)).product (Finset.Icc 1 (Nat.sqrt n))))).card

theorem main : ∀ n : ℕ,
    ways4 n = 2 → Even n →
      (∃ m : ℕ, 1 ≤ m ∧ (n = 9 * 4 ^ m ∨ n = 17 * 4 ^ m ∨ n = 29 * 4 ^ m)) ∨
      (∃ m : ℕ, n = 34 * 4 ^ m ∨ n = 50 * 4 ^ m ∨ n = 54 * 4 ^ m ∨
        n = 74 * 4 ^ m ∨ n = 86 * 4 ^ m ∨ n = 94 * 4 ^ m) := by
  sorry

end OMA.S_oeis_a025358
