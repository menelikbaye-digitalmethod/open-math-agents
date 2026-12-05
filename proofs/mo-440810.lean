import OMAStatements.S_mo_440810
import Mathlib
open OMA.S_mo_440810
open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_440810.main := by
  let x : A := X
  let i := algebraMap A B
  have hu : IsUnit (i x) := IsLocalization.Away.algebraMap_isUnit x
  obtain ⟨u, hu⟩ := hu
  refine ⟨PowerSeries.mk (fun k => (↑(u⁻¹) : B) ^ k), ?_⟩
  intro n f h
  have e := congrArg (PowerSeries.coeff (n+1)) h
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, res, PowerSeries.coeff_map] at e
  rw [map_pow] at e
  change i x ^ n * (↑(u⁻¹) : B) ^ (n+1) = i _ at e
  rw [← hu] at e
  have he : i (x * PowerSeries.coeff (n+1) f) = i 1 := by
    rw [map_mul, ← e, ← hu, map_one, pow_succ]
    calc
      _ = ((↑u : B) * ↑(u⁻¹)) ^ n * ((↑u : B) * ↑(u⁻¹)) := by rw [mul_pow]; ring
      _ = 1 := by simp
  have hinj : Function.Injective i := IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors (show x ≠ 0 from X_ne_zero))
  have bad := congrArg (Polynomial.eval 0) (hinj he)
  simpa [x] using bad
