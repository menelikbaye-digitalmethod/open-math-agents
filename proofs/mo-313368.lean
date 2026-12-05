import OMAStatements.S_mo_313368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro G _
  refine ⟨?_, ?_, ?_⟩
  · simp
  · rw [MonoidAlgebra.one_def, ← MonoidAlgebra.single_add, MonoidAlgebra.single_mul_single]
    norm_num
  · have h : HasSum (fun n : ℕ => (-(1/2) : ℂ) ^ n) (1 - (-(1/2) : ℂ))⁻¹ :=
      hasSum_geometric_of_norm_lt_one (by norm_num)
    convert h using 1
    · funext n; rw [← mul_pow]; norm_num
    · norm_num
