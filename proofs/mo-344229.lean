import OMAStatements.S_mo_344229

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344229.main) := by
  intro hmain
  let v : Fin 3 → Fin 2 → ℝ := fun i k =>
    match i.val, k.val with
    | 0, 0 => 5
    | 0, 1 => 0
    | 1, 0 => 4
    | 1, 1 => 3
    | _, 0 => 3
    | _, _ => 4
  have hv_ne : ∀ i : Fin 3, v i ≠ 0 := by
    intro i h
    have h0 := congr_fun h 0
    fin_cases i <;> norm_num [v, Pi.zero_apply] at h0
  have hv_nonneg : ∀ (i : Fin 3) (k : Fin 2), 0 ≤ v i k := by
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num [v]
  have hv_indep : ∀ i j : Fin 3, i ≠ j → LinearIndependent ℝ ![v i, v j] := by
    intro i j hij
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp only [v, Fin.val_zero, Fin.val_one] at h0 h1
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      intro k; fin_cases k <;> first | exact hc0 | exact hc1
    · simp only [v, Fin.val_zero, Fin.val_one] at h0 h1
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      intro k; fin_cases k <;> first | exact hc0 | exact hc1
    · simp only [v, Fin.val_zero, Fin.val_one] at h0 h1
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      intro k; fin_cases k <;> first | exact hc0 | exact hc1
    · exact (hij rfl).elim
    · simp only [v, Fin.val_zero, Fin.val_one] at h0 h1
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      intro k; fin_cases k <;> first | exact hc0 | exact hc1
    · simp only [v, Fin.val_zero, Fin.val_one] at h0 h1
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      intro k; fin_cases k <;> first | exact hc0 | exact hc1
    · simp only [v, Fin.val_zero, Fin.val_one] at h0 h1
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      intro k; fin_cases k <;> first | exact hc0 | exact hc1
    · exact (hij rfl).elim
  obtain ⟨_, φ, hφ⟩ := hmain 2 3 v hv_ne hv_nonneg hv_indep
  have htri : ‖φ 0 - φ 2‖ ≤ ‖φ 0 - φ 1‖ + ‖φ 1 - φ 2‖ := by
    calc ‖φ 0 - φ 2‖ = ‖(φ 0 - φ 1) + (φ 1 - φ 2)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖φ 0 - φ 1‖ + ‖φ 1 - φ 2‖ := norm_add_le _ _
  rw [hφ 0 2, hφ 0 1, hφ 1 2] at htri
  simp only [OMA.S_mo_344229.d, OMA.S_mo_344229.ip, Fin.sum_univ_two, v] at htri
  norm_num at htri
