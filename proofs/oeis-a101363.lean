import OMAStatements.S_oeis_a101363
open OMA.S_oeis_a101363 Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101363.main) := by
  intro h
  have := (Set.ncard_le_ncard (s := Set.range fun i : Fin 8 => ((⟨i, by omega⟩ : Fin 30), (⟨i + 15, by omega⟩ : Fin 30))) ?_ (Set.toFinite _)).trans ((h 1 le_rfl).1 0)
  · rw [Set.ncard_range_of_injective] at this
    · simp at this
    · intro i j h; simp_all [Fin.ext_iff]
  · rintro _ ⟨i, rfl⟩
    refine ⟨by simp [IsDiagonal], 1/2, by norm_num, by norm_num, ?_⟩
    simp [vertex, add_div, mul_add]
    rw [show 2 * (Real.pi:ℂ) * I * 15 / 30 = Real.pi * I by ring, exp_add, exp_pi_mul_I]
    ring
