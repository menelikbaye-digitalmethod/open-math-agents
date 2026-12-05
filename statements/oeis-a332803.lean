import Mathlib

/-!
# OEIS A332803: digits of the sequence equal digits of its partial sums

Source: https://oeis.org/A332803
Credit: Sudharsan Rajendiran

A332803 is the lexicographically earliest sequence of distinct terms `> 0` such that the
cumulative sums of the terms and the sequence itself have the same digit succession: writing the
terms one after another in decimal and writing the partial sums one after another in decimal gives
the same infinite string of digits (S = 10, 1, 12, 3, 2, 6, ... and Q = 10, 11, 23, 26, 28, 34, ...).
It is conjectured that this sequence is a permutation of the integers `> 0`; `main` states this.

Conventions: a candidate sequence is `f : ℕ → ℕ` indexed from `0` (so `f i` plays the role of
`a(i+1)`). `dstr m` is the decimal digit list of `m`, most significant digit first. The two digit
strings agree as infinite strings exactly when, for every `n`, the digits of the first `n` terms
and the digits of the first `n` partial sums are prefix-comparable (both strings grow without
bound since every term is positive). `Good f` says `f` is an infinite sequence of distinct positive
integers with this property. Lexicographically earliest is read as the earliest such INFINITE
sequence: each term is the least value that some good sequence extending the earlier terms takes
there (a plain greedy choice without look-ahead would start with `1` and get stuck; the data start
with `10`). `a n` for `n ≥ 1` is A332803(n); the value at `0` is junk and excluded.
-/

namespace OMA.S_oeis_a332803

/-- The decimal digits of `m`, most significant first. -/
def dstr (m : ℕ) : List ℕ := (Nat.digits 10 m).reverse

/-- The digits of the first `n` terms of `f`, written one after another. -/
def termDigits (f : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i => dstr (f i)

/-- The digits of the first `n` partial sums of `f`, written one after another. -/
def sumDigits (f : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i => dstr (∑ j ∈ Finset.range (i + 1), f j)

/-- `f` is an infinite sequence of distinct positive integers whose digit succession equals the
digit succession of its partial sums. -/
def Good (f : ℕ → ℕ) : Prop :=
  (∀ i, 0 < f i) ∧ Function.Injective f ∧
    ∀ n, List.IsPrefix (termDigits f n) (sumDigits f n) ∨
      List.IsPrefix (sumDigits f n) (termDigits f n)

/-- `terms k = [a(1), ..., a(k)]`, built by the lexicographically earliest choice. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++
      [sInf {v | ∃ f, Good f ∧ (∀ i < k, f i = (terms k).getD i 0) ∧ f k = v}]

/-- A332803(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- A332803 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a332803
