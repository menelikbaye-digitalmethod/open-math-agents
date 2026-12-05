import OMAStatements.S_mo_443051
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_443051.main := by
  intro X _ μ a b c p q r f hd hf
  apply integral_congr_ae
  filter_upwards [] with x
  have hdet : (f x * a x) * (f x * c x) - (f x * b x) ^ 2 =
      f x ^ 2 * (a x * c x - b x ^ 2) := by ring
  rw [hdet, Real.sqrt_mul (sq_nonneg (f x)), Real.sqrt_sq (hf x).le]
  field_simp [ne_of_gt (hf x), ne_of_gt (hd x)] <;> ring
