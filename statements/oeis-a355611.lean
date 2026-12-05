import Mathlib

/-!
# OEIS A355611: binary-string-avoiding differences sequence

Source: https://oeis.org/A355611
Credit: Sudharsan Rajendiran

A355611: `a(0) = 0`; for `n > 0`, `a(n)` is the smallest positive number not occurring earlier such
that the binary string of `|a(n) - a(n-1)|` does not appear in the binary string concatenation of
`a(0), ..., a(n-1)`. The OEIS entry conjectures that the sequence is a permutation of the positive
integers (i.e. its terms with index `n ≥ 1` are exactly the positive integers, each once). The entry
also reports that in the first 200000 terms the only fixed points are 1199 and 14767; this is a
computational observation, not part of the conjecture, and is not stated.

Conventions: the binary string of `m` is the list of its binary digits, most significant first,
with the string of `0` being `[0]` (as in the worked example, where the concatenation of
`a(0), ..., a(4) = 0, 1, 3, 5, 9` is `01111011001`). `terms k` is the list `a(k), ..., a(0)`, newest
first; the concatenation is in the order `a(0), ..., a(n-1)`, and appearing means being a contiguous
sublist (`List.IsInfix`). The definitions reproduce the 72 listed terms (checked numerically).
-/

namespace OMA.S_oeis_a355611

/-- The binary string of `m`, most significant digit first; the string of `0` is `[0]`. -/
def bin (m : ℕ) : List ℕ := if m = 0 then [0] else (Nat.digits 2 m).reverse

/-- The concatenation of the binary strings of the terms in `L` (given newest first), taken in
chronological order (oldest first). -/
def concatBin (L : List ℕ) : List ℕ := (L.reverse.map bin).flatten

/-- The next term after the terms `L` (newest first). -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧
    ¬ (bin (Int.natAbs ((m : ℤ) - (L.getD 0 0 : ℤ)))).IsInfix (concatBin L)}

/-- `terms k` is the list `a(k), ..., a(1), a(0)`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A355611(n) (offset 0). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD 0 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a355611
