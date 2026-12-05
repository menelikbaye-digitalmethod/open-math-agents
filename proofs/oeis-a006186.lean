import OMAStatements.S_oeis_a006186
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- First solve: @Volkopat, PR #83243.
-- Shortening: @momiji555; batch coefficient constraints over a finite range.
open OMA.S_oeis_a006186 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a006186.main) := by
  intro h
  let F : PowerSeries ℤ := mk (fun n => (a006186 (n + 4) : ℤ))
  have e : X ^ 3 * F - C 2 * (X ^ 2 * F) + F =
      1 + C 5 * X + C 6 * X ^ 2 + X ^ 3 := by
    simp only [map_ofNat]
    convert h using 1
    ring
  have E : ∀ n ∈ Finset.range 17, _ := fun n _ => congrArg (coeff n) e
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul',
    coeff_one, coeff_X, coeff_X_pow] at E
  norm_num [Finset.range_add_one, F, coeff_mk] at E
  clear h e F
  linarith [Int.natCast_nonneg (a006186 20)]
