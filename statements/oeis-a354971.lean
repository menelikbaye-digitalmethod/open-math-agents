import Mathlib

/-!
# A354971: a(1) = 1, a(2) = 0; for n > 2, a(n) is the number of times a(n - 1 - a(n-1)) has appeared in the sequence

Source: https://oeis.org/A354971
Credit: @trnorga

The entry records two conjectures:

1. every positive integer eventually appears in the sequence;
2. the longest run of equal consecutive terms `a(n) = a(n+1) = ... ` has length `4`.

`main` states conjecture 1, the sharpest of the two; conjecture 2 is recorded here only as a
remark, not as part of the theorem.

Reading of the recurrence, as implemented by the programs in the entry (R. Sigrist's PARI
program keeps a counter `nb` of the number of occurrences of each value among the terms printed
so far, and looks it up at position `1 + a(n-1-a(n-1))`):

`a 1 = 1`, `a 2 = 0`, and for `n >= 3`

`a n` = the number of `k` with `1 <= k <= n - 1` and `a k = a (n - 1 - a (n - 1))`,

i.e. the number of earlier appearances of the term sitting at index `n - 1 - a (n - 1)`. The
index is `>= 2` for all `3 <= n <= 10000` (checked against the b-file), so the term at index `0`
is never read; `a 0 = 0` below is a dummy value that the recurrence does not use.

The definition is given in prefix-list form so that it is structurally recursive and computable:
`pre n` is the list `[a 1, a 2, ..., a n]`, each step appending the occurrence count computed on
the previous prefix, and `a n` is the last entry of `pre n`.
-/

namespace OMA.S_oeis_a354971

/-- `pre n` is the list of the first `n` terms, `[a 1, a 2, ..., a n]`, of A354971. -/
def pre : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [1, 0]
  | (n + 3) =>
      let l := pre (n + 2)
      -- the term at index `n - 1 - a (n - 1)` is the entry of `l` (of length `n - 1`)
      -- at zero-based position `l.length - a (n - 1) - 1`
      let v := l.getD (l.length - l.getLastD 0 - 1) 0
      l ++ [(l.filter (fun x => x = v)).length]

/-- A354971: `a 1 = 1`, `a 2 = 0`, and for `n >= 3`, `a n` is the number of times
`a (n - 1 - a (n - 1))` has appeared in `a 1, ..., a (n - 1)`. -/
def a (n : ℕ) : ℕ := (pre n).getLastD 0

/-- Conjecture of OEIS A354971: every positive integer eventually appears in the sequence. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a354971
