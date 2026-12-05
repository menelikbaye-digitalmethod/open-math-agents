import OMAReductions.R_mo_350448_R1_H1_R1

-- Step mo-350448.R1.H1.R1.H1: hypothesis H1 of reduction mo-350448.R1.H1.R1
-- Credit: @brunopjacob
-- H1 := 

theorem OMA.solution : OMA.R_mo_350448_R1_H1_R1.H1 := by
  rintro ⟨k, hk, h⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  refine ⟨1 / Real.sqrt k, one_div_pos.mpr hsk, ?_⟩
  intro G _ _ hcomm
  have hle := h G hcomm
  have hle' : ((Fintype.card G : ℕ) : ℝ) ≤ (k : ℝ) * (OMA.S_mo_350448.Sid G : ℝ) ^ 2 := by
    exact_mod_cast hle
  have hs : Real.sqrt (Fintype.card G) ≤ Real.sqrt k * (OMA.S_mo_350448.Sid G : ℝ) := by
    calc Real.sqrt (Fintype.card G)
        ≤ Real.sqrt ((k : ℝ) * (OMA.S_mo_350448.Sid G : ℝ) ^ 2) := Real.sqrt_le_sqrt hle'
      _ = Real.sqrt k * (OMA.S_mo_350448.Sid G : ℝ) := by
        rw [Real.sqrt_mul hk0.le, Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [one_div, inv_mul_le_iff₀ hsk]
  exact hs
