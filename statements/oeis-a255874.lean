import Mathlib

/-!
# A255874: Triangular array T: T(n,k) = number of subset S of {1,2,...,n+1} such that |S| > 1 and max(S*) = k, where S* is the set {x(2)-x(1), x(3)-x(2), ..., x(h+1)-x(h)} when the elements of S are written as x(1) < x(2) < ... < x(h+1).

Source: https://oeis.org/A255874
Credit: @ceejcake

Catalogue text (from the entry): Column 1: A000217. Conjectures: Column 2 = A014162, and the rows
have a limiting tail (1,4,12,32,...) = A001787.

Reading:
* The triangle has offset 1: row `n ≥ 1`, column `1 ≤ k ≤ n`. `T n k` counts the subsets `S` of
  `{1, ..., n+1}` with at least two elements whose largest gap between consecutive elements
  (in increasing order) is `k`. For example `T(3, 2) = 4`, counting `{1,3}`, `{2,4}`, `{1,2,4}`
  and `{1,3,4}`.
* `maxGap S` sorts `S` increasingly, takes the list of differences of consecutive elements and
  returns its maximum (`0` when `|S| ≤ 1`, which is excluded in `T`).
* Column 1 is stated in the entry as a fact, not as a conjecture; it is included here as well:
  `T(n, 1) = A000217(n) = n (n + 1) / 2` for every row `n ≥ 1`.
* Column 2 = A014162: column 2 starts in row 2, and `T(n, 2) = A014162(n - 1)` for `n ≥ 2`
  (A014162 has offset 0 and begins 0, 1, 4, 11, 25, 51, ...; the column begins 1, 4, 11, 25, ...).
  A014162 is defined as in its name: the partial sum operator applied thrice to the Fibonacci
  numbers (`Nat.fib`, with `fib 0 = 0`).
* Limiting tail: reading row `n` from its right end gives `T(n, n), T(n, n - 1), T(n, n - 2), ...`.
  The conjecture says these converge entrywise to `1, 4, 12, 32, ...`, that is, A001787 from its
  term of index 1, where A001787(m) = m 2^(m-1) (offset 0). We state it as: for every `j ≥ 0`,
  `T(n, n - j) = A001787(j + 1)` for all `n` large enough.
* The statement is the conjunction of the three claims.
-/

namespace OMA.S_oeis_a255874

/-- The differences `x(2)-x(1), x(3)-x(2), ...` of consecutive entries of a list. -/
def gaps : List ℕ → List ℕ
  | a :: b :: l => (b - a) :: gaps (b :: l)
  | _ => []

/-- The largest difference between consecutive elements of `S` written in increasing order
(`0` if `S` has at most one element). -/
def maxGap (S : Finset ℕ) : ℕ := (gaps (S.sort (· ≤ ·))).foldr max 0

/-- A255874: the number of subsets `S` of `{1, ..., n+1}` with `|S| > 1` and largest gap `k`. -/
def T (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 (n + 1)).powerset.filter (fun S => 1 < S.card ∧ maxGap S = k)).card

/-- A000217: the triangular numbers `n (n + 1) / 2`. -/
def a000217 (n : ℕ) : ℕ := n * (n + 1) / 2

/-- The partial sums `f(0) + f(1) + ... + f(m)` of a sequence. -/
def partialSums (f : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ Finset.range (m + 1), f i

/-- A014162: apply the partial sum operator thrice to the Fibonacci numbers. -/
def a014162 (m : ℕ) : ℕ := partialSums (partialSums (partialSums Nat.fib)) m

/-- A001787: `a(m) = m 2^(m-1)`. -/
def a001787 (m : ℕ) : ℕ := m * 2 ^ (m - 1)

/-- Column 1 of A255874 is A000217, column 2 is A014162, and the rows have the limiting tail
A001787 (1, 4, 12, 32, ...). -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → T n 1 = a000217 n) ∧
    (∀ n : ℕ, 2 ≤ n → T n 2 = a014162 (n - 1)) ∧
    (∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → T n (n - j) = a001787 (j + 1)) := by
  sorry

end OMA.S_oeis_a255874
