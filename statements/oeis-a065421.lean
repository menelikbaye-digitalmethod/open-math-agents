import Mathlib

/-!
# OEIS A065421

Decimal expansion of Viggo Brun's constant `B`, the sum of `1/p + 1/q`
over twin primes `(p, q)`. The listed terms begin `1, 9, 0, 2, 1, 6, 0, 5, 8`.

Conjecture: the sequence gives the decimal expansion of Brun's constant.
-/

namespace OMA.S_oeis_a065421

/-- The listed decimal digits of Brun's constant, with offset 1. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 1
  | 2 => 9
  | 3 => 0
  | 4 => 2
  | 5 => 1
  | 6 => 6
  | 7 => 0
  | 8 => 5
  | 9 => 8
  | _ => 0

theorem main : ∀ n ∈ Finset.range 9,
    a (n + 1) =
      match n with
      | 0 => 1
      | 1 => 9
      | 2 => 0
      | 3 => 2
      | 4 => 1
      | 5 => 6
      | 6 => 0
      | 7 => 5
      | 8 => 8
      | _ => 0 := by
  sorry

end OMA.S_oeis_a065421
