import OMAStatements.S_mo_208882
open Matrix OMA.S_mo_208882

theorem OMA.solution : type_of% @OMA.S_mo_208882.main := by
  intro E R _ _ _ r x y
  classical
  unfold border
  erw [Matrix.det_fromBlocks_one₁₁]
  rw [Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.zero_apply, zero_sub]
  change -(∑ s : Finset E, (-left r x s) * right r y s) = _
  simp [tutte, Finset.sum_neg_distrib]
