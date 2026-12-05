import Mathlib

/-!
# OEIS A356677: the lexicographically earliest infinite squarefree sequence starting with 1

Source: https://oeis.org/A356677
Credit: Sudharsan Rajendiran

A356677 is the lexicographically earliest infinite squarefree sequence of nonnegative integers that
starts with `1` (a sequence is squarefree if it contains no factor of the form `uu` with `u`
nonempty). The entry states the conjecture: for any integer `k > 2`, prepending a `k` at the
beginning of this sequence gives the corresponding least word beginning `k, 1`, i.e. the
lexicographically earliest infinite squarefree sequence starting with `k, 1` is `k` followed by
A356677. We state: for every `k > 2` and every position `i`, the term at position `i + 1` of the
earliest squarefree sequence starting with `k, 1` equals the term at position `i` of A356677.

Conventions: positions are counted from `0`. Over the infinite alphabet of nonnegative integers,
every finite squarefree word extends to an infinite one (appending a letter that does not occur
in it never creates a square), so the lexicographically earliest infinite squarefree sequence with
a given squarefree prefix is produced greedily: each new letter is the least `m` such that
appending `m` creates no square ending at the last letter, as in the Python program of the entry.
`EndsSq w` says that some suffix of `w` is a square `uu` with `u` of length `l ≥ 1`.
`word init n` is the prefix of length `init.length + n`, and `s init i` is the letter at
position `i`.
-/

namespace OMA.S_oeis_a356677

/-- The word `w` ends with a square `uu`, `u` nonempty. -/
def EndsSq (w : List ℕ) : Prop :=
  ∃ l : ℕ, 1 ≤ l ∧ 2 * l ≤ w.length ∧
    w.drop (w.length - l) = (w.drop (w.length - 2 * l)).take l

/-- The greedy next letter: the least `m` such that `w ++ [m]` does not end with a square. -/
noncomputable def next (w : List ℕ) : ℕ := sInf {m : ℕ | ¬ EndsSq (w ++ [m])}

/-- The greedy squarefree word with prefix `init`, extended by `n` letters. -/
noncomputable def word (init : List ℕ) : ℕ → List ℕ
  | 0 => init
  | n + 1 => word init n ++ [next (word init n)]

/-- The letter at position `i` of the earliest infinite squarefree sequence starting with
`init`. -/
noncomputable def s (init : List ℕ) (i : ℕ) : ℕ := (word init i).getD i 0

/-- Conjecture: for `k > 2`, the earliest squarefree sequence starting with `k, 1` is `k`
followed by A356677 (the earliest one starting with `1`). -/
theorem main : ∀ k : ℕ, 2 < k → ∀ i : ℕ, s [k, 1] (i + 1) = s [1] i := by
  sorry

end OMA.S_oeis_a356677
