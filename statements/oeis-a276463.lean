import Mathlib

/-!
# OEIS A276463: position at which n first appears in A276457

Source: https://oeis.org/A276463
Credit: Sudharsan Rajendiran

A276457 is defined by `a(0) = 0` and, for `n ≥ 1`, `a(n)` is the number of times that the decimal
representation of `a(n-1)` appears in the concatenation of the decimal representations of
`a(0), ..., a(n-2)`. A276463(n) is the position at which `n` first appears in A276457 (with
`a(0) = 0`). The entry conjectures that every number appears in A276457, so that A276463 is
infinite (well defined for every `n`); this is the question raised in A276457. We state: every
natural number `m` occurs as some term of A276457.

Conventions: the decimal representation of `0` is the digit list `[0]`; occurrences are counted
without overlaps (scanning left to right, after each match continuing just past it), matching the
Mathematica `SequenceCount` program of A276457 and its b-file (an overlapping count already
differs at index 164).
-/

namespace OMA.S_oeis_a276463

/-- The decimal digit list of `n`, most significant digit first, with `0` written as `[0]`. -/
def dig (n : ℕ) : List ℕ := if n = 0 then [0] else (Nat.digits 10 n).reverse

/-- The number of non-overlapping occurrences of the pattern `p` in the list `l`, scanning left to
right and restarting just after each match. -/
def cnt (p : List ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: t => if p.isPrefixOf (x :: t) then 1 + cnt p (t.drop (p.length - 1)) else cnt p t
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals
    have := List.length_drop_le (p.length - 1) t
    omega

/-- The list `[A276457(0), ..., A276457(n)]`. -/
def terms : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let l := terms n
    l ++ [cnt (dig (l.getD n 0)) (l.dropLast.flatMap dig)]

/-- A276457(n). -/
def A276457 (n : ℕ) : ℕ := (terms n).getD n 0

/-- Conjecture: every natural number appears in A276457, i.e. A276463(m) exists for every `m`. -/
theorem main : ∀ m : ℕ, ∃ n : ℕ, A276457 n = m := by
  sorry

end OMA.S_oeis_a276463
