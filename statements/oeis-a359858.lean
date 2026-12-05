import Mathlib

/-!
# OEIS A359858: ones' complement of the binary string of a(n-1)+a(n) avoids the concatenation

Source: https://oeis.org/A359858
Credit: Sudharsan Rajendiran

A359858: `a(0) = 0`; for `n > 0`, `a(n)` is the smallest positive number not occurring earlier such
that the ones' complement of the binary string of `a(n-1) + a(n)` does not appear in the binary
string concatenation of `a(0)..a(n-1)`. The OEIS entry states the conjecture that the sequence is a
permutation of the positive integers; we state that `a` maps `{n | 1 ≤ n}` bijectively onto
`{m | 1 ≤ m}` (`Set.BijOn`).

Conventions (matching the OEIS example): the binary string of `x` is its binary digit list, most
significant first, with `0` written as the single digit 0. The ones' complement of `x` is the number
`2^L - 1 - x` where `L` is the number of binary digits of `x`, written again as a binary string
without leading zeros (so the complement of `7 = 111_2` is `0_2`, and of `11 = 1011_2` is `100_2`).
A string appears in the concatenation when it is a contiguous sublist (`List.IsInfix`).
`terms k = [a(k), ..., a(0)]` (newest first), `terms 0 = [0]`; `next l` is the least such `m ≥ 1`
not in `l`, taken as `sInf`. `a n = (terms n).reverse.getD n 0` (offset 0).
-/

namespace OMA.S_oeis_a359858

/-- The binary string of `x`, most significant digit first (`0` gives `[0]`). -/
def binStr (x : ℕ) : List ℕ := if x = 0 then [0] else (Nat.digits 2 x).reverse

/-- The ones' complement of `x` as a number: `2^L - 1 - x`, `L` the number of binary digits of `x`. -/
def onesComp (x : ℕ) : ℕ := 2 ^ (Nat.digits 2 x).length - 1 - x

/-- The binary string concatenation of the terms `l` (given newest first). -/
def concatStr (l : List ℕ) : List ℕ := l.reverse.flatMap binStr

/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ ¬ binStr (onesComp (l.headD 0 + m)) <:+: concatStr l}

/-- `terms k = [a(k), ..., a(0)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A359858(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD n 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a359858
