import OMAStatements.S_mo_360988

open OMA.S_mo_360988

theorem OMA.solution : type_of% @OMA.S_mo_360988.main := by
  intro n A B _ hB
  have hn : (B.det : ℚ) ≠ 0 := by exact_mod_cast hB
  have formula : overRat A * (overRat B)⁻¹ =
      (B.det : ℚ)⁻¹ • overRat (A * B.adjugate) := by
    rw [Matrix.inv_def, Matrix.mul_smul, ← RingHom.map_det, ← RingHom.map_adjugate,
      Ring.inverse_eq_inv]
    congr 1
    exact ((Int.castRingHom ℚ).mapMatrix.map_mul A B.adjugate).symm
  rw [formula]
  constructor
  · rintro ⟨C, h⟩ i j
    refine ⟨C i j, ?_⟩
    have hc := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) h
    change (C i j : ℚ) = (B.det : ℚ)⁻¹ * ((A * B.adjugate) i j : ℚ) at hc
    field_simp [hn] at hc
    exact_mod_cast (by linarith [hc] : ((A * B.adjugate) i j : ℚ) = B.det * C i j)
  · intro h
    choose C hC using h
    refine ⟨C, ?_⟩
    ext i j
    change (C i j : ℚ) = (B.det : ℚ)⁻¹ * ((A * B.adjugate) i j : ℚ)
    rw [hC i j, Int.cast_mul]
    field_simp
