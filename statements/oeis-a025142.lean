import Mathlib

/-!
# A025142: Fixed point of the square runlength transform, with a(1) = 1 (the runlength transform of a binary sequence is the sequence of the lengths of its runs).

Source: https://oeis.org/A025142
Credit: @jsnider3

Formalizes the conjecture of Jean-Christophe Hervé (Oct 21 2014) recorded in OEIS A025142:
`Conjecture: as for the Kolakoski sequence A000002, which is a fixed point of RL, it remains to be
shown that the limiting frequency of 1's and 2's in this sequence is 0.5.`

Conventions:
* The sequence A025142 has offset 1 (data: 1, 1, 2, 1, 1, 2, 2, 1, 2, 2, 1, 2, ...). It is the
  unique sequence `a` of 1s and 2s with `a(1) = 1` and `RL(RL(a)) = a != RL(a)`, where `RL(s)` is
  the sequence of lengths of maximal constant runs of `s`. Its companion sequence `b = RL(a)` is
  A025143 (offset 1: 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, ...), which satisfies `b(1) = 2` and `RL(b) = a`.
* `expand sym lens` reconstructs the alternating sequence of 1s and 2s starting with `sym` whose
  consecutive run lengths are given by `lens` (the right inverse of `RL`).
* Starting from the forced two-term prefix `[1, 1]` of A025142, each application of
  `xs => (expand 1 (expand 2 xs)).take bound` extends any prefix of A025142 of length `L >= 2` to a
  prefix of length at least `min bound (L + 1)`, because `expand 2 xs` starts with `2` and has
  length at least `L`. Hence `aPrefix n n` is the exact length-`n` prefix of A025142 for every
  `n >= 1`.
* `a n` is 1-indexed to match the OEIS offset (`a 1 = 1`, `a 2 = 1`, `a 3 = 2`, ...; `a 0 = 0` is
  a dummy value unused in the conjecture).
* The limiting frequencies of 1s and 2s are stated over `Finset.Icc 1 n` in real arithmetic,
  tending to `1 / 2` as `n -> infinity` along `Filter.atTop`.
-/

namespace OMA.S_oeis_a025142

/-- Expand a list of run lengths into an alternating sequence of 1s and 2s starting with `sym`. -/
def expand (sym : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => List.replicate r sym ++ expand (3 - sym) rs

/-- Iteratively compute a prefix of A025142, truncated to length `bound`. -/
def aPrefix (bound : ℕ) : ℕ → List ℕ
  | 0 => [1, 1]
  | k + 1 => (expand 1 (expand 2 (aPrefix bound k))).take bound

/-- The n-th term of A025142 (1-indexed: `a 1 = 1`, `a 2 = 1`, `a 3 = 2`, ...; `a 0 = 0`). -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (aPrefix n n).getD (n - 1) 0

/-- The conjecture of Jean-Christophe Hervé (Oct 21 2014) recorded in A025142:
the limiting frequency of 1s and 2s in A025142 is 1/2. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => (((Finset.Icc 1 n).filter (fun k => a k = 1)).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 2)) ∧
    Filter.Tendsto
      (fun n : ℕ => (((Finset.Icc 1 n).filter (fun k => a k = 2)).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
  sorry

end OMA.S_oeis_a025142
