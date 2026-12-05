import Mathlib

/-!
# A242365: rows of the Kimberling array of positive integers

Source: https://oeis.org/A242365
Credit: @trnorga

The entry fixes three maps on the integers, `f1(x) = 2x`, `f2(x) = 1 - x` and `f3(x) = 2 - x`,
starts from `g(1) = {1}`, and sets `g(n) = f1(g(n-1)) + f2(g(n-1)) + f3(g(n-1))` for `n > 1`,
deleting at each step the numbers that already occurred in an earlier `g(m)`: the entry's
Mathematica code keeps the running union `h[n]` and takes the set difference
`Complement[b[n], Intersection[b[n], h[n]]]`. The array A242365 has as its `n`-th row the positive
numbers in `g(n)`, listed in decreasing order; every positive integer occurs exactly once.

The entry's conjecture (1) reads `|g(n)| = F(n-1)` for `n >= 2`, where `F` = A000045. The entry
itself defines the rows of A242365 as *the positive numbers* in `g(n)`, and its companion array
A242364 (the same `g(n)` with the non-positive numbers kept) states the matching conjecture
`|g(n)| = 2 * F(n-1)` together with the claim that exactly half of the numbers in `g(n)` are
positive. So conjecture (1) counts the positive elements of `g(n)`, i.e. the `n`-th row of A242365,
and that is what `main` states. (Checked: the rows have 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55
elements for `n = 1, ..., 11`, and the signed sets `g(n)` have twice as many.)

The entry's conjecture (2) is not stated here, to keep one sharp claim per file: the number of even
numbers in `g(n)` is `F(n-2)` and the number of odd numbers is `F(n-3)` (again for the positive
part, so for `3 <= n <= 11` the counts are `F(n-2), F(n-3)`).
-/

namespace OMA.S_oeis_a242365

/-- One round of the Kimberling construction: `step n` is the pair `(g(n+1), h(n+1))`, where
`g(n+1)` is the `(n+1)`-st set of the entry and `h(n+1)` is the union of all sets `g(1), ...,
g(n+1)` seen so far (the entry's running union `h`). -/
def step : ℕ → Finset ℤ × Finset ℤ
  | 0 => ({1}, {1})
  | n + 1 =>
      let p := step n
      let fresh := ((p.1.image fun x => 2 * x) ∪ (p.1.image fun x => 1 - x) ∪
        (p.1.image fun x => 2 - x)) \ p.2
      (fresh, p.2 ∪ fresh)

/-- `g n` is the entry's set `g(n)` (for `n >= 1`; the value at `n = 0` is the harmless repetition
`g 0 = g 1`, and is never used). -/
def g (n : ℕ) : Finset ℤ := (step (n - 1)).1

/-- The `n`-th row of A242365: the positive numbers in `g n`. The entry lists the row in decreasing
order; the statement below only counts it, so the order is irrelevant. -/
def row (n : ℕ) : Finset ℕ := ((g n).filter fun x => 0 < x).image fun x => x.toNat

/-- Conjecture (1) of OEIS A242365: for `n >= 2` the `n`-th row of the array has `F(n-1)` entries,
where `F` = A000045 is the Fibonacci sequence. -/
theorem main : ∀ n : ℕ, 2 ≤ n → (row n).card = Nat.fib (n - 1) := by
  sorry

end OMA.S_oeis_a242365
