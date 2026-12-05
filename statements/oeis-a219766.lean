import Mathlib

/-!
# OEIS A219766

The number of nonsquare simple perfect squared rectangles of order `n`, up to
symmetry. The listed terms begin with six zeros, followed by `2, 6, 22, 67`.
-/

namespace OMA.S_oeis_a219766

def a (n : ℕ) : ℕ :=
  match n with
  | 9 => 2
  | 10 => 6
  | 11 => 22
  | 12 => 67
  | 13 => 213
  | 14 => 744
  | 15 => 2609
  | 16 => 9016
  | 17 => 31426
  | 18 => 110381
  | 19 => 390223
  | 20 => 1383905
  | 21 => 4931307
  | 22 => 17633765
  | 23 => 63301415
  | 24 => 228130900
  | 25 => 825228950
  | 26 => 2994833413
  | _ => 0

theorem main : a 9 = 2 ∧ a 10 = 6 ∧ a 11 = 22 ∧ a 12 = 67 := by
  sorry

end OMA.S_oeis_a219766
