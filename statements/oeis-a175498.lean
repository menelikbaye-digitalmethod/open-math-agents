import Mathlib

/-!
# OEIS A175498: lexicographically earliest permutations with distinct differences

Source: https://oeis.org/A175498
`a(1) = 1`; `a(n)` is the smallest positive integer not occurring earlier such that
`a(n) - a(n-1)` does not equal `a(k) - a(k-1)` for any `k` with `2 ≤ k ≤ n - 1`.
Terms 1, 2, 4, 3, 6, 10, 5, 11, 7, 12, 9, 16, 8, ...
Conjecture (Joerg Arndt, May 27 2012): the lexicographically earliest permutation of
`{1, 2, ..., n}` for which the differences of adjacent numbers are all distinct (cf. A131529)
has, for `n → ∞`, this sequence as its prefix.

Conventions. Differences are signed, `x_{i+1} - x_i` in `ℤ`, both in the definition of `a` and
in the permutation condition: A131529 counts 1, 2, 4, 12, 44, ... such permutations, which is the
signed count (absolute differences give 1, 2, 4, 4, 8, ...), and with absolute differences no
permutation could start 1, 2, 4, 3. A permutation of `{1, ..., n}` is a list that is a
rearrangement of `[1, ..., n]`; lexicographic order is `List.Lex (· < ·)`, and the earliest
such permutation is the one below every other one. It exists for every `n` (for example
`1, n, 2, n - 1, ...` has distinct differences), so `∀ P` below is not vacuous. "Has, for
`n → ∞`, this sequence as its prefix" is read as: every finite prefix `a(1), ..., a(m)` is a
prefix of the earliest permutation for all sufficiently large `n`. `next l` is the least
allowed term after the terms `l = [a(1), ..., a(n-1)]` (one always exists, since only finitely
many values are excluded). `terms m = [a(1), ..., a(m+1)]`; the value `a 0` is not used.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a175498

/-- The term that follows the terms `l = [a(1), ..., a(n-1)]`: the least positive `k` not in
`l` whose difference with the last term differs from every earlier difference
`l[i+1] - l[i]`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ ∀ i : ℕ, i + 1 < l.length →
    (k : ℤ) - (l.getLastD 0 : ℤ) ≠ (l.getD (i + 1) 0 : ℤ) - (l.getD i 0 : ℤ)}

/-- `terms m = [a(1), ..., a(m+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => terms m ++ [next (terms m)]

/-- A175498, offset 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  (terms (n - 1)).getLastD 0

/-- The signed differences of adjacent entries of a list. -/
def diffs (P : List ℕ) : List ℤ :=
  List.zipWith (fun x y => (y : ℤ) - (x : ℤ)) P P.tail

/-- `P` is a permutation of `{1, ..., n}` whose adjacent differences are all distinct. -/
def IsDistinctDiffPerm (n : ℕ) (P : List ℕ) : Prop :=
  P.Perm (List.range' 1 n) ∧ (diffs P).Nodup

/-- `P` is the lexicographically earliest such permutation of `{1, ..., n}`. -/
def IsLexEarliest (n : ℕ) (P : List ℕ) : Prop :=
  IsDistinctDiffPerm n P ∧ ∀ Q : List ℕ, IsDistinctDiffPerm n Q → Q ≠ P → List.Lex (· < ·) P Q

theorem main :
    ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ P : List ℕ, IsLexEarliest n P →
      ∀ i : ℕ, i < m → P[i]? = some (a (i + 1)) := by
  sorry

end OMA.S_oeis_a175498
