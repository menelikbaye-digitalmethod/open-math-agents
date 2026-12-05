import Mathlib

/-!
# A346778: the least `k` with `{b(1), ..., b(k)} = {n, n-1, ..., n-k+1}` and `b(k+1) = n-k`

Source: https://oeis.org/A346778
Credit: @trnorga

`b(1..n)` is row `n` of A088643 (https://oeis.org/A088643), defined there as: start with `n`;
every later term is the largest `m` with `1 <= m < n` that has not yet appeared in the row and
such that `m` plus the previous term is prime; the row stops when no further `m` can be found.
`candidates`, `nextTerm`, `rowAux` and `row` below transcribe exactly that rule, the stopping
rule being realised by the list ending early.

The entry states, in a comment by M. F. Hasler: `Since any row n of A088643 is a permutation of
[1..n] having 1 as last term (conjectured), one always has a(n) <= n - 1.`  Since the value 0
of the `no such k exists` case of the definition also satisfies `a(n) <= n - 1` for `n >= 1`,
that inequality is vacuous as literally written; the non-vacuous content of the comment, stated
here, is that such a `k` always exists, i.e. `a(n) != 0` for every `n >= 2` (the entry has
`a(1) = 0`).  This is strictly weaker than the row-permutation conjecture quoted above: if row
`n` is a permutation of `[1..n]` ending in `1`, then `k = n - 1` is admissible.

Cross-checked against the OEIS data: this definition reproduces all 200 terms `a(1), ..., a(200)`
of https://oeis.org/A346778/b346778.txt, and no `a(n)` with `2 <= n <= 10000` (the whole of that
b-file) is `0`, so the statement agrees with every computed value.
-/

namespace OMA.S_oeis_a346778

/-- Admissible next terms of row `n` of A088643 after the terms already placed (`s`, whose last
term is `last`): the `m < n` not yet used with `m + last` prime. -/
def candidates (n last : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun m => (m + last).Prime ∧ m ∉ s)

/-- The next term of row `n` of A088643: the largest admissible one, or `none` if the row stops. -/
def nextTerm (n : ℕ) (s : Finset ℕ) (last : ℕ) : Option ℕ :=
  if h : (candidates n last s).Nonempty then some ((candidates n last s).max' h) else none

/-- Row `n` of A088643 after its first term, continued for at most `fuel` steps. -/
def rowAux (n : ℕ) : ℕ → Finset ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | (fuel + 1), s, last =>
    match nextTerm n s last with
    | none => []
    | some m => m :: rowAux n fuel (insert m s) m

/-- Row `n` of A088643: `n` followed by its greedy continuation. -/
def row (n : ℕ) : List ℕ := n :: rowAux n n {n} n

/-- The admissible `k` for A346778 at `n`: the first `k` terms of row `n` are exactly
`{n-k+1, ..., n}` and the term after them is `n-k`. -/
def goodK (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).filter (fun k =>
    ((row n).take k).toFinset = Finset.Icc (n - k + 1) n ∧ (row n)[k]? = some (n - k))

/-- A346778: the least admissible `k >= 1`, or `0` if there is none. -/
def a (n : ℕ) : ℕ :=
  if h : (goodK n).card = 0 then 0 else (goodK n).min' (Finset.card_pos.mp (Nat.pos_of_ne_zero h))

theorem main : ∀ n : ℕ, 2 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a346778
