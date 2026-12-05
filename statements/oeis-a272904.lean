import Mathlib

/-!
# OEIS A272904: positions of n in the Fibonacci-products fractal sequence (column 1)

Source: https://oeis.org/A272904
Credit: Sudharsan Rajendiran

A272904 is the rectangular array whose row `n` lists the positions of `n` in the
Fibonacci-products fractal sequence A272900. The entry records the conjecture that column 1 of
this array is A267682, the sequence with `b(n) = 2 b(n-1) - 2 b(n-3) + b(n-4)` for `n > 3` and
initial terms `1, 1, 4, 8` (offset 0). Matching the data (column 1 of A272904 is
`1, 4, 8, 15, 23, ...` for rows `n = 1, 2, 3, ...`), we state: for every `n ≥ 1`, the first
position of `n` in A272900 equals A267682(n).

Conventions: A272900 is defined in the entry as follows. Let `s` be the sequence of all products
`F(i) F(j)` with `2 ≤ i ≤ j` (Fibonacci numbers, `Nat.fib`) in increasing order; A272900(k) is
`i - 1`, where `F(i)` is the first factor of the `k`-th term of `s` (positions counted from 1).
We take the position in `s` of the product of the pair `(i, j)` to be the number of pairs
`(i', j')` with `2 ≤ i' ≤ j'` and `F(i') F(j') ≤ F(i) F(j)`; this is the position in the sorted
list because the products are pairwise distinct (as the entry's listing of `s` presupposes).
The first position of `n` in A272900 is the least `k ≥ 1` such that the pair at position `k`
has first index `i = n + 1`.
-/

namespace OMA.S_oeis_a272904

/-- The pairs `(i, j)` with `2 ≤ i ≤ j` and `F(i) F(j) ≤ N` (all such pairs have `j ≤ N + 1`). -/
def pairsLE (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 (N + 1) ×ˢ Finset.Icc 2 (N + 1)).filter fun p =>
    p.1 ≤ p.2 ∧ Nat.fib p.1 * Nat.fib p.2 ≤ N

/-- The position (from 1) of the product `F(i) F(j)` in the sorted sequence `s` of products. -/
def pos (i j : ℕ) : ℕ := (pairsLE (Nat.fib i * Nat.fib j)).card

/-- The first position of `n` in A272900: the least `k ≥ 1` such that the term of `s` at
position `k` is `F(i) F(j)` with first index `i = n + 1`. This is column 1 of A272904. -/
noncomputable def col1 (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∃ i j : ℕ, 2 ≤ i ∧ i ≤ j ∧ pos i j = k ∧ i = n + 1}

/-- A267682: `b(0) = 1, b(1) = 1, b(2) = 4, b(3) = 8`, and
`b(n) = 2 b(n-1) - 2 b(n-3) + b(n-4)` for `n > 3`. -/
def b : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 4
  | 3 => 8
  | n + 4 => 2 * b (n + 3) - 2 * b (n + 1) + b n

theorem main : ∀ n : ℕ, 1 ≤ n → (col1 n : ℤ) = b n := by
  sorry

end OMA.S_oeis_a272904
