import Mathlib

/-!
# A386992: Irregular triangle read by rows: T(n,k) is the number of nonprimes in the k-th 2-dense sublist of divisors of n, with n >= 1, k >= 1.

Source: https://oeis.org/A386992
Credit: @sobrien032

Omar E. Pol's triangle uses the positive divisors of `n` in increasing order. Its 2-dense
sublists are the maximal nonempty contiguous blocks in which each adjacent pair `x, y`
satisfies `y ≤ 2 * x`. This is the adjacent-pair split in the entry's Mathematica program.
Row `n` lists the count of nonprimes in each block in order. The divisor 1 counts as a
nonprime, and a block with no nonprimes contributes an entry of 0.

Rows start at `n = 1` and columns start at `k = 1`. `T(n,k)` is the entry at list index
`k - 1` for `1 ≤ k ≤ (row n).length`. The OEIS offset `1,5` means the flattened list starts
at index 1 and its first term greater than 1 is at position 5.

A237271 (https://oeis.org/A237271, offset `1,3`) counts the parts in the symmetric
representation of the divisor sum. We use the arithmetic characterization implemented by
the programs in its entry: one plus the number of consecutive divisor pairs `x, y` with
`y` odd and `2 * x ≤ y`. The term at `n = 1` is 1, and the first term greater than 1 is at
`n = 3`.

The conjecture is: "It is conjectured that row lengths are given by A237271."
The entry also records the separate formula `T(n,k) = A384222(n,k) - A387030(n,k)` and the
row-sum cross-reference to A033273.
-/

namespace OMA.S_oeis_a386992

/-- The increasing list of positive divisors of `n ≥ 1`. -/
def sortedDivisors (n : ℕ) : List ℕ := n.divisors.sort (· ≤ ·)

/-- The maximal contiguous 2-dense blocks, in increasing order. -/
def denseBlocks (n : ℕ) : List (List ℕ) :=
  (sortedDivisors n).splitBy fun x y => decide (y ≤ 2 * x)

/-- Row `n` of A386992, with one nonprime count per block. -/
def row (n : ℕ) : List ℕ :=
  (denseBlocks n).map fun block => block.countP fun d => decide (¬ Nat.Prime d)

/-- A237271 at its original input `n ≥ 1`. -/
def a237271 (n : ℕ) : ℕ :=
  1 + (sortedDivisors n).consecutivePairs.countP
    fun p => decide (Odd p.2 ∧ 2 * p.1 ≤ p.2)

/-- For every positive `n`, row `n` of A386992 has length A237271(n). -/
theorem main : ∀ n : ℕ, 1 ≤ n → (row n).length = a237271 n := by
  sorry

end OMA.S_oeis_a386992
