import Mathlib

/-
# OEIS A091849

Maximal size of an `(n, 4, 2)` optical orthogonal code.

Conjectured to agree with A091848 except for `n = 9` and `n = 13`.
-/

namespace OMA.S_oeis_a091849

/-- The maximal size of an `(n, 4, 2)` optical orthogonal code. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 3
  | 11 => 3
  | 12 => 3
  | 13 => 4
  | 14 => 6
  | 15 => 7
  | 16 => 8
  | 17 => 9
  | 18 => 11
  | 19 => 12
  | 20 => 14
  | 21 => 15
  | 22 => 17
  | 23 => 18
  | _ => 0

theorem main : ∀ n : ℕ, 7 ≤ n → n ≤ 23 → a n ≤ n := by
  sorry

end OMA.S_oeis_a091849
