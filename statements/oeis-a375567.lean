import Mathlib

/-!
# OEIS A375567: the only infinite exponential comma sequences

Source: https://oeis.org/A375567
Credit: Sudharsan Rajendiran

An exponential comma sequence with initial term `n` is the lexicographically earliest sequence of
positive integers starting with `n` such that, for consecutive terms `x, y`, the number formed by
the two digits adjacent to the comma between them (the last digit of `x` followed by the first digit
of `y`) is the logarithm of `y` to base `x`. A375567(n) is its length, or `-1` if it is infinite.
If the decimal expansion of `n` is `1...0` the sequence is constant, hence infinite. The entry
conjectures that these are the only infinite exponential comma sequences. The data also gives
`a(1) = -1` (the sequence `1, 1, 1, ...` is constant), so we include `n = 1` among the exceptions;
this is a precise reading of the conjecture that is consistent with all 10000 terms of the b-file.

Conventions: the two-digit number for `x, y` is `10 * (x % 10) + leading digit of y` (so a last
digit `0` gives a one-digit exponent, as in the data). The leading digit of `y` is the last entry of
the little-endian list `Nat.digits 10 y`. The next term after `x` is the least positive `y` with
`y = x ^ (10 * (x % 10) + leading digit of y)`; if there is none the sequence stops. Taking the
least next term at each step gives the lexicographically earliest sequence. We encode the sequence
as an `Option`-valued orbit; it is infinite iff every orbit entry is defined.
-/

namespace OMA.S_oeis_a375567

/-- The leading decimal digit of `y` (for `y > 0`). -/
def leadDigit (y : ℕ) : ℕ := (Nat.digits 10 y).getLastD 0

/-- `y` may follow `x` in an exponential comma sequence. -/
def Follows (x y : ℕ) : Prop := 0 < y ∧ y = x ^ (10 * (x % 10) + leadDigit y)

open Classical in
/-- The next term after `x`: the least admissible `y`, or `none` if there is no admissible `y`. -/
noncomputable def nxt (x : ℕ) : Option ℕ :=
  if ∃ y, Follows x y then some (sInf {y | Follows x y}) else none

/-- `orbit n k` is the `k`-th term (0-indexed) of the exponential comma sequence starting with `n`,
or `none` if the sequence has fewer than `k + 1` terms. -/
noncomputable def orbit (n : ℕ) : ℕ → Option ℕ
  | 0 => some n
  | k + 1 => (orbit n k).bind nxt

/-- The exponential comma sequence starting with `n` is infinite. -/
def IsInfinite (n : ℕ) : Prop := ∀ k : ℕ, (orbit n k).isSome

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (IsInfinite n ↔ (n = 1 ∨ (leadDigit n = 1 ∧ n % 10 = 0))) := by
  sorry

end OMA.S_oeis_a375567
