import Mathlib

/-!
# Distribution of smallest discriminant of number fields of degree n

Source: https://mathoverflow.net/questions/472734
Credit: @zarnab222-dev

The source defines F(n) as the smallest absolute value of the discriminant of a number field of
degree n and states: By the Hermite-Minkowski theorem, one has F(n) >= n^n/n! (pi/4)^(n/2).
This states that bound in the equivalent form that it holds for every number field: for every
number field K of degree n = [K : Q], the absolute value of the discriminant of K is at least
n^n / n! * (pi/4)^(n/2), the exponent n/2 being a real exponent.
-/

namespace OMA.S_mo_472734

theorem main : ∀ (K : Type) [Field K] [NumberField K],
    ((Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K / ((Module.finrank ℚ K).factorial : ℝ)) *
        (Real.pi / 4) ^ ((Module.finrank ℚ K : ℝ) / 2) ≤
      |((NumberField.discr K : ℤ) : ℝ)| := by
  sorry

end OMA.S_mo_472734
