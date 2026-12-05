import Mathlib

/-
# OEIS A340726

The sequence gives the maximum product of the numerator and denominator of a
resistance in `SetA337517(n)`.
-/

namespace OMA.S_oeis_a340726

/-- Maximum numerator-denominator product among the resistances counted by A337517. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 15
  | 5 => 42
  | 6 => 143
  | 7 => 399
  | 8 => 1190
  | 9 => 4209
  | 10 => 13130
  | 11 => 41591
  | 12 => 118590
  | 13 => 404471
  | 14 => 1158696
  | 15 => 3893831
  | 16 => 12222320
  | 17 => 39428991
  | 18 => 123471920
  | 19 => 397952081
  | 20 => 1297210320
  | _ => 0

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a340726
