import Mathlib

/-! # A093525: Decimal expansion of 13/720 - Pi^2/15015

Source: https://oeis.org/A093525

Using the exact average volume given by the entry, Klee's proposed value
1/60 is too small, but the proposed closest integer-reciprocal is correct.
-/
namespace OMA.S_oeis_a093525

theorem main : let v : ℝ := 13 / 720 - Real.pi ^ 2 / 15015
               1 / 60 < v ∧ ∀ n : ℤ, n ≠ 0 → n ≠ 57 →
                 |v - 1 / 57| < |v - 1 / (n : ℝ)| := by sorry

end OMA.S_oeis_a093525
