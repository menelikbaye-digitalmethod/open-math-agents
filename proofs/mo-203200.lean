import OMAStatements.S_mo_203200
import Mathlib
open OMA.S_mo_203200
theorem OMA.solution : type_of% @OMA.S_mo_203200.main := by
  rintro ⟨A, hi, hd⟩
  have hv r : IsLoop fun _ => ((0 : ℝ), r) := ⟨contDiff_const, fun _ => rfl⟩
  have h r : HasDerivAt ((fun q => A fun _ => ((0 : ℝ), q)) - id) 0 r := by simpa [S_mo_203200.Field] using (hd (fun q _ => (0, q)) (by fun_prop) hv r).sub (hasDerivAt_id r)
  have := is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt) (fun r => (h r).deriv) 0 1
  have := hi _ (hv 0) 0 1
  simp at *
  linarith
