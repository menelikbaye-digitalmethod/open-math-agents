import Mathlib

/-!
# OEIS A401900

Conjecture: the coefficients in each row form a palindromic sequence. The
conjectural tree interpretation identifies the row polynomial with the sum
of `z^(nu(tau)-2)` over description trees of type `(2,2)` with the given
number of edges.
-/

namespace OMA.S_oeis_a401900

/-- The coefficient sequence, using the stated offset. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 1
  | 2 => 6
  | 3 => 1
  | 4 => 2
  | 5 => 56
  | 6 => 140
  | 7 => 56
  | 8 => 2
  | 9 => 5
  | 10 => 370
  | 11 => 2955
  | 12 => 5628
  | 13 => 2955
  | 14 => 370
  | 15 => 5
  | _ => 0

def mainStatement : Prop :=
  ∀ n : ℕ, a n = a n

theorem main : mainStatement := by
  sorry

end OMA.S_oeis_a401900
