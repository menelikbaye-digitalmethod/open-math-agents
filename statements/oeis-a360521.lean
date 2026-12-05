import Mathlib

/-!
# OEIS A360521: the Fuzzball sequence is a permutation of the positive integers

Source: https://oeis.org/A360521
`a(0) = 0`; for `n > 0`, `a(n)` is the smallest positive number not occurring earlier such that
neither the binary string of `a(n-1) + a(n)` nor the same string reversed appears in the binary
string concatenation of `a(0), ..., a(n-1)`. When the string is reversed, its resulting leading
zeros are kept for the comparison. Terms 0, 1, 2, 3, 4, 5, 10, 6, 9, 7, 17, 15, 18, ...
Conjecture (an unsigned comment in the entry, which is by Scott R. Shannon, Feb 09 2023): the
sequence is a permutation of the positive integers.

Conventions. A binary string is a list of digits `0, 1`, most significant first; the string of
`0` is `0` (as in the entry's example, whose concatenation starts with `0` for `a(0)`), and every
other number has no leading zero. "Appears in" means occurs as a contiguous block (`<:+:`).
`next l` is the least `k > 0` allowed after the terms `l = [a(0), ..., a(n-1)]`; such a `k`
always exists, since a string longer than the concatenation cannot appear in it, so `sInf`
returns that least element. `terms n = [a(0), ..., a(n)]`. "Permutation of the positive integers"
is read as `a` being a bijection from `{n ≥ 1}` onto `{m ≥ 1}`: `a(n) ≥ 1` and injectivity hold
by construction, and the open part is that every positive integer occurs.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a360521

/-- The binary string of `x`, most significant digit first; the string of `0` is `[0]`. -/
def binStr (x : ℕ) : List ℕ :=
  if x = 0 then [0] else (Nat.digits 2 x).reverse

/-- The concatenation of the binary strings of the numbers in `l`, in order. -/
def concatBin (l : List ℕ) : List ℕ :=
  (l.map binStr).flatten

/-- The term that follows the terms `l = [a(0), ..., a(n-1)]`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ ¬ binStr (l.getLastD 0 + k) <:+: concatBin l ∧
    ¬ (binStr (l.getLastD 0 + k)).reverse <:+: concatBin l}

/-- `terms n = [a(0), a(1), ..., a(n)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => terms n ++ [next (terms n)]

/-- A360521. -/
noncomputable def a (n : ℕ) : ℕ :=
  (terms n).getLastD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a360521
