import OMAStatements.S_mo_510485

open OMA.S_mo_510485 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_510485.main := by
  intro h
  let p : MvPolynomial (Fin 4) ℤ := X 0 ^ 2
  let q : MvPolynomial (Fin 5) ℤ := C (-6804) * X 0 ^ 2 + C 162 * X 0
  have hq : q.totalDegree ≤ 2 := by
    dsimp [q]
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X_pow, zero_add, le_refl])
    · exact (totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X, zero_add]; decide)
  have hs (z : ℤ) : newVariable 1 2 z = 81 * (z : ℝ) := by
    norm_num [newVariable, coefficient]
  obtain ⟨A, B, C₀, hzero⟩ := h 1 2 0 0 0 (by decide)
    (by norm_num [hs]) p q (by simp [p, totalDegree_X_pow]) hq
  have hp (z : ℤ) : lhs 1 2 0 0 0 p q z = 81 * (z : ℝ) * (z - 1) * (z - 2) := by
    simp [lhs, hs, coefficient, p, q]
    push_cast
    ring
  have h0 := (hzero 0).mp (by norm_num [hp])
  have h1 := (hzero 1).mp (by norm_num [hp])
  have h2 := (hzero 2).mp (by norm_num [hp])
  norm_num [hs] at h0 h1 h2
  have hA : A = 0 := by linarith
  have hB : B = 0 := by linarith
  have h3 := (hzero 3).mpr (by simp [hA, hB, h0])
  norm_num [hp] at h3
