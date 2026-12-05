import OMAStatements.S_oeis_a230549
import Mathlib

/-! A230549 g.f.: expand the product with `ring_nf`, compare coefficients; the 13 small cases are computed and the rest follows from the step-6 recurrence `h` for `a` plus `omega`. -/

open OMA.S_oeis_a230549 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a230549.main := by
  have h n : a (n + 6) = a n + 12 * n + 12 - 8 * (n / 2 : ℕ) - 12 * (n / 3 : ℕ) := by
    simp [a, patterns, show (n + 6) / 2 = n / 2 + 3 ∧ (n + 6) / 3 = n / 3 + 2 ∧
      (n + 6) % 2 = n % 2 ∧ (n + 6) % 3 = n % 3 by omega]
    ring
  ring_nf
  ext n
  simp [← map_ofNat C, -eq_intCast, coeff_mul_X_pow']
  iterate 13 obtain _ | n := n; simp [a, patterns]
  simp [h]
  omega
