import Mathlib

/-!
# A394054: Irregular triangle read by rows: T(n,k) is the number of positive integers <= n with exactly k 2-dense sublists of divisors.

Source: https://oeis.org/A394054
Credit: @sobrien032

"Conjecture: T(n,k) is the number of positive integers m <= n whose symmetric representation of sigma(m) has k parts."

For a positive integer m, list its positive divisors in increasing order.
A384222 (https://oeis.org/A384222) defines the 2-dense sublists as the maximal
nonempty contiguous blocks in which every consecutive pair (a, b) has
b ≤ 2 * a. A pair at ratio exactly 2 stays in the same block. A singleton
is allowed, so m = 1 contributes one block.

Here sigma(m) is the sum of the positive divisors of m. The parts are the
regions of its symmetric representation, whose sizes are listed in row m
of A237270 (https://oeis.org/A237270). The number of parts is A237271(m)
(https://oeis.org/A237271). We use Amiram Eldar's alternative formula in
that entry: start with one and count consecutive pairs (a, b) of divisors
for which b is odd and 2 * a ≤ b. In particular this gives one part at m = 1.

Both row n and column k start at 1. T(n,k) counts integers in the inclusive
interval [1,n]. The displayed irregular row ends at its last nonzero column,
the largest number of blocks attained in [1,n]. The statement ranges over
those row cells. The offset 1,2 means that the flattened sequence starts at
index 1 and its first term greater than 1 is at index 2.

The entry also records the separate observation that the row numbers where
the triangle widens match A239663 through row 10000. The board conjecture
quoted above concerns the cell counts.
-/

namespace OMA.S_oeis_a394054

/-- The positive divisors of m in increasing order. -/
def sortedDivisors (m : ℕ) : List ℕ :=
  m.divisors.sort (· ≤ ·)

/-- The maximal contiguous blocks of divisors with adjacent ratios at most two. -/
def denseBlocks (m : ℕ) : List (List ℕ) :=
  (sortedDivisors m).splitBy fun a b => decide (b ≤ 2 * a)

/-- The number of parts in the symmetric representation of sigma(m), by A237271. -/
def symmetricPartCount (m : ℕ) : ℕ :=
  let ds := sortedDivisors m
  1 + (ds.zip ds.tail).countP (fun (a, b) => decide (Odd b ∧ 2 * a ≤ b))

/-- The number of positive integers at most n with k maximal 2-dense divisor blocks. -/
def T (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun m => (denseBlocks m).length = k).card

/-- The last occupied column of a positive row. -/
def rowWidth (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sup fun m => (denseBlocks m).length

theorem main : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ rowWidth n →
    T n k = ((Finset.Icc 1 n).filter fun m => symmetricPartCount m = k).card := by
  sorry

end OMA.S_oeis_a394054
