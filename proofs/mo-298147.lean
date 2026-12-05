import OMAStatements.S_mo_298147

open OMA.S_mo_298147

theorem OMA.solution : type_of% @OMA.S_mo_298147.main := by
  intro n A k b _
  let C := fixedPart A k
  let R := rowPart A k
  have hd : A = C + R := by
    ext i j
    by_cases h : i = k ∧ j ≠ k <;> simp [C, R, fixedPart, rowPart, h]
  have rr : R * R = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l = k <;> simp [R, rowPart, hl]
  have rcr (i : Fin n) : (R * C * R) i i = 0 := by
    by_cases hi : i = k
    · subst i
      simp [Matrix.mul_apply, R, rowPart]
    · simp [Matrix.mul_apply, R, rowPart, hi]
  have hc : A ^ 3 = C ^ 3 + C^2 * R + C * R * C + R * C^2 + R * C * R := by
    rw [hd]
    noncomm_ring [rr]
  change (A ^ 3).diag = b ↔ ∀ i, (C ^ 3 + C^2 * R + C * R * C + R * C^2) i i = b i
  rw [hc, funext_iff]
  simp [Matrix.diag, rcr]
