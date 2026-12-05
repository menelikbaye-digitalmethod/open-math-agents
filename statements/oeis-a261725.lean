import Mathlib

/-!
# OEIS A261725: successive terms differ by a power of 10 without carry

Source: https://oeis.org/A261725
Credit: Sudharsan Rajendiran

A261725 is the lexicographically earliest sequence of distinct terms such that the absolute
difference of two successive terms is a power of 10 and can be computed without carry: in base 10
two successive terms have the same representation except for one position, where the digits differ
by exactly one unit (the difference can occur on a leading zero). It is conjectured in the entry
(Eric Angelini) that the sequence is a permutation of the nonnegative integers.

Conventions: offset 0, `a(0) = 0`. `Adj x y` says `y = x + 10^k` or `x = y + 10^k` for some `k`,
where digit `k` (from the right, `0`-based) of the smaller number is not 9, so that the addition
has no carry. The lexicographically earliest sequence is the greedy one, since a next term always
exists (`x + 10^k` is unused for `k` large); `terms k` is `[a(k), ..., a(0)]`, newest first.
The conjecture is stated as `Set.BijOn a Set.univ Set.univ` (injectivity holds by construction).
-/

namespace OMA.S_oeis_a261725

/-- `x` and `y` differ by a power of 10 with no carry. -/
def Adj (x y : ℕ) : Prop :=
  ∃ k : ℕ, (y = x + 10 ^ k ∧ (x / 10 ^ k) % 10 ≠ 9) ∨ (x = y + 10 ^ k ∧ (y / 10 ^ k) % 10 ≠ 9)

/-- The least unused number adjacent to the newest term of `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {y : ℕ | y ∉ L ∧ Adj (L.headD 0) y}

/-- `terms k = [a(k), ..., a(0)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A261725(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).headD 0

/-- Conjecture: the sequence is a permutation of the nonnegative integers. -/
theorem main : Set.BijOn a Set.univ Set.univ := by
  sorry

end OMA.S_oeis_a261725
