import OMAStatements.S_mse_4934709

open OMA.S_mse_4934709

private theorem twelfth_grid : ∀ x y z : Fin 3, ∃ i : Fin 13, ∃ t : Fin 13,
    pointOn i ((t.val : ℚ) / 12) = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ)) := by
  unfold pointOn vertex
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mse_4934709.main := by
  intro x y z
  obtain ⟨i,t,ht⟩ := twelfth_grid x y z
  refine ⟨i, (t.val : ℚ) / 12, by positivity, ?_, ht⟩
  exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show t.val ≤ 1*12 by omega))