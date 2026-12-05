import Mathlib

/-!
# OEIS A341262: numbers not in the Wythoff ceiling array

Source: https://oeis.org/A341262
Credit: Sudharsan Rajendiran

A341262 lists, in increasing order, the positive integers not in the Wythoff ceiling array
A341260, whose entries are `W*(n, k) = F(k+1) * ceiling(n r) + (n - 1) * F(k)` for `n, k ≥ 1`,
where `F` is the Fibonacci sequence A000045 and `r` is the golden ratio. The entry conjectures
that the difference sequence `(2, 5, 3, 10, 3, 5, ...)` has only 5 distinct terms: `2, 3, 5, 10,
13`. We state: the set of values `a(i+1) - a(i)` is exactly `{2, 3, 5, 10, 13}`.

Conventions: `F = Nat.fib` (`F(1) = F(2) = 1`); `ceiling(n r)` is `⌈n * goldenRatio⌉₊`. The
terms are listed with `Nat.nth` (0-indexed here: `Nat.nth NotInArray i = a(i + 1)`); the
sequence is infinite, as an OEIS sequence without the keyword fini, and the statement compares
consecutive terms, so it also implicitly asserts infinitude (for a finite set `Nat.nth` returns
the junk value `0`, which would add a nonpositive difference).
-/

namespace OMA.S_oeis_a341262

/-- The Wythoff ceiling array A341260: `W*(n, k) = F(k+1) * ceiling(n r) + (n - 1) * F(k)`. -/
noncomputable def W (n k : ℕ) : ℕ :=
  Nat.fib (k + 1) * ⌈(n : ℝ) * Real.goldenRatio⌉₊ + (n - 1) * Nat.fib k

/-- `m` is a positive integer that is not an entry `W*(n, k)` with `n, k ≥ 1`. -/
def NotInArray (m : ℕ) : Prop := 1 ≤ m ∧ ∀ n k, 1 ≤ n → 1 ≤ k → W n k ≠ m

theorem main :
    Set.range (fun i : ℕ => (Nat.nth NotInArray (i + 1) : ℤ) - Nat.nth NotInArray i) =
      {2, 3, 5, 10, 13} := by
  sorry

end OMA.S_oeis_a341262
