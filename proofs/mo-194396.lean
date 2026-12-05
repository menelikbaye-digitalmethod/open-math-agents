import OMAStatements.S_mo_194396

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194396.main) := by
  intro h
  let α : Fin 3 → ℝ := ![2, 2, -1]
  let β : Fin 3 → ℝ := ![1, -2, 1]
  let γ : Fin 3 → ℝ := ![1, 1, -2]
  obtain ⟨T, -, hT, hn⟩ := h 0 α β γ (fun i => by fin_cases i <;> norm_num [α, β, γ])
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    if i = j then α i else if j = i + 1 then β i else if i = j + 1 then γ j else 0
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun _ => γ
  have hM : M * M = 0 := by ext i j; rw [mul_apply, Fin.sum_univ_three]; simp [M, γ]; ring
  let E := T⁻¹ * M * T
  have hsh : T⁻¹ * A * T = 1 + E := by
    rw [show A = 1 + M by ext i j; rw [Matrix.add_apply, one_apply]; fin_cases i <;> fin_cases j <;> norm_num [A, M, α, β, γ, Fin.ext_iff, Fin.val_add],
      mul_add, add_mul, mul_one, nonsing_inv_mul T hT]
  change (T⁻¹ * A * T) * (T⁻¹ * A * T)ᵀ = (T⁻¹ * A * T)ᵀ * (T⁻¹ * A * T) at hn
  rw [hsh, transpose_add, transpose_one] at hn
  have hc : E * Eᵀ = Eᵀ * E := by
    calc E * Eᵀ = (1 + E) * (1 + Eᵀ) - (1 + E + Eᵀ) := by noncomm_ring
      _ = (1 + Eᵀ) * (1 + E) - (1 + E + Eᵀ) := by rw [hn]
      _ = Eᵀ * E := by noncomm_ring
  have hE2 : E * E = 0 := by
    calc E * E = T⁻¹ * M * (T * T⁻¹) * M * T := by dsimp [E]; noncomm_ring
      _ = 0 := by rw [mul_nonsing_inv T hT, mul_one, Matrix.mul_assoc T⁻¹ M M, hM, mul_zero, zero_mul]
  have hR : (Eᵀ * E)ᵀ * (Eᵀ * E) = 0 := by
    rw [transpose_mul, transpose_transpose]
    calc Eᵀ * E * (Eᵀ * E) = Eᵀ * (E * Eᵀ) * E := by noncomm_ring
      _ = (Eᵀ * Eᵀ) * (E * E) := by rw [hc]; noncomm_ring
      _ = 0 := by rw [hE2, mul_zero]
  have hE0 : E = 0 := conjTranspose_mul_self_eq_zero.1 <| conjTranspose_mul_self_eq_zero.1 <| by
    simpa [conjTranspose_eq_transpose_of_trivial] using hR
  have hM0 : M = 0 := by
    calc M = (T * T⁻¹) * M * (T * T⁻¹) := by rw [mul_nonsing_inv T hT, one_mul, mul_one]
      _ = T * E * T⁻¹ := by dsimp [E]; noncomm_ring
      _ = 0 := by rw [hE0, mul_zero, zero_mul]
  simpa [M, γ] using congrArg (fun U : Matrix (Fin 3) (Fin 3) ℝ => U 0 0) hM0
