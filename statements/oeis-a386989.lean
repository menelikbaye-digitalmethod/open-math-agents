import Mathlib

/-!
# A386989: Irregular triangle read by rows: T(n,k) is the product of terms in the k-th 2-dense sublist of divisors of n, with n >= 1, k >= 1.

Source: https://oeis.org/A386989
Credit: @sobrien032

Definition (Omar E. Pol, 2025; OEIS offset 1,2). For each positive integer `n`,
list its positive divisors in strictly increasing order. A 2-dense sublist is a
maximal nonempty contiguous block of this list in which each consecutive pair
`(x, y)` satisfies `y ≤ 2 * x`. Thus we split at every `y > 2 * x`. Singletons
are allowed, and a pair at exactly ratio 2 stays in the same block.

Rows and columns start at 1. The k-th entry of row n is the product of the
divisors in the k-th block from the beginning, so Lean list index `k - 1`
represents column k for `1 ≤ k ≤ (row n).length`. The flattened sequence starts
at index 1 and has its first value greater than 1 at index 2, as recorded by
the offset 1,2. Equal products from different blocks occupy separate entries.

"It is conjectured that row lengths are given by A237271."

A237271 (https://oeis.org/A237271, offset 1,3) counts parts in the symmetric
representation of the divisor sum. We use its published alternative formula
(Amiram Eldar, 2024, also given in Python by Peter Luschny, 2025). Its n-th term
is 1 plus the number of consecutive pairs `(x, y)` of positive divisors of n
with y odd and `2 * x ≤ y`. The first term is 1 and the first value greater
than 1 occurs at n = 3. At n = 1 the sole divisor gives a singleton block and
the pair count is zero. The conjecture ranges over all n ≥ 1.
-/

namespace OMA.S_oeis_a386989

/-- The positive divisors in increasing order. -/
def sortedDivisors (n : ℕ) : List ℕ := n.divisors.sort (· ≤ ·)

/-- Split at each strict gap, processing the divisor list from right to left. -/
def denseBlocks : List ℕ → List (List ℕ)
  | [] => []
  | [x] => [[x]]
  | x :: y :: rest =>
      if y ≤ 2 * x then (denseBlocks (y :: rest)).modifyHead (List.cons x)
      else [x] :: denseBlocks (y :: rest)

/-- Row n of A386989, with one product per block, in divisor order. -/
def row (n : ℕ) : List ℕ := (denseBlocks (sortedDivisors n)).map List.prod

/-- A237271(n), by the odd-upper-divisor formula. -/
def a237271 (n : ℕ) : ℕ :=
  let ds := sortedDivisors n
  1 + (ds.zip ds.tail).countP (fun (x, y) => decide (Odd y ∧ 2 * x ≤ y))

theorem main : ∀ n : ℕ, 1 ≤ n → (row n).length = a237271 n := by
  sorry

end OMA.S_oeis_a386989
