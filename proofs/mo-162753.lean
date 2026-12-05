import OMAStatements.S_mo_162753

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_162753 Real

private noncomputable def torusTensor : Tensor :=
  fun i j p => if i = 0 ∧ j = 0 then cos (2 * π * p.2) else 0

private theorem tangent : FlatUnitVolumeTangent torusTensor := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    change ContDiff ℝ _ (fun p : ℝ × ℝ => if i = 0 ∧ j = 0 then cos (2 * π * p.2) else 0)
    by_cases h : i = 0 ∧ j = 0
    · simp only [if_pos h]; fun_prop
    · simp only [if_neg h]; exact contDiff_const
  · intro i j x y
    by_cases h : i = 0 ∧ j = 0 <;> simp [torusTensor, h, mul_add, cos_add_two_pi]
  · intro i j p
    simp only [torusTensor, and_comm]
  · intro j x y
    by_cases h : j = 0 <;> simp [torusTensor, h]
  · simp [torusTensor]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162753.main) := by
  intro h
  have hs := (h torusTensor tangent).2.2.1 (0 : Fin 2) 1 (0, 0)
  norm_num [starFirst, torusTensor] at hs
