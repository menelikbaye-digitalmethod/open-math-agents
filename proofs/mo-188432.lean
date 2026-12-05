import OMAStatements.S_mo_188432

open OMA.S_mo_188432

namespace MO188432Proof

open scoped Matrix.Norms.Frobenius

private noncomputable def uVec : Fin 2 → ℝ := ![1, 0]
private noncomputable def vVec : Fin 2 → ℝ := ![0, 1]

private noncomputable def U0_sub : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {uVec}
private noncomputable def V0_sub : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {vVec}

private lemma uVec_ne_zero : uVec ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [uVec] at this

private lemma vVec_ne_zero : vVec ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [vVec] at this

private noncomputable def U0 : SubspaceK 2 1 :=
  ⟨U0_sub, finrank_span_singleton uVec_ne_zero⟩

private noncomputable def V0 : SubspaceK 2 1 :=
  ⟨V0_sub, finrank_span_singleton vVec_ne_zero⟩

private lemma U0_ne_V0 : U0 ≠ V0 := by
  intro h
  have hsub : U0_sub = V0_sub := congrArg Subtype.val h
  have hu : uVec ∈ U0_sub := Submodule.subset_span (Set.mem_singleton uVec)
  rw [hsub] at hu
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, hc⟩
  have h0 := congrFun hc 0
  simp [uVec, vVec] at h0

private noncomputable def matA (η : ℝ) : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  { val := !![1, η; 0, 1]
    inv := !![1, -η; 0, 1]
    val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }

private noncomputable def matB (η : ℝ) : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  { val := !![1, 0; η, 1]
    inv := !![1, 0; -η, 1]
    val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }

private lemma matA_inv (η : ℝ) : IsInvariant (matA η : Matrix (Fin 2) (Fin 2) ℝ) U0.1 := by
  intro v hv
  rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
  refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
  ext i
  fin_cases i <;> simp [matA, Matrix.mulVec, dotProduct, uVec]

private lemma matB_inv (η : ℝ) : IsInvariant (matB η : Matrix (Fin 2) (Fin 2) ℝ) V0.1 := by
  intro v hv
  rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
  refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
  ext i
  fin_cases i <;> simp [matB, Matrix.mulVec, dotProduct, vVec]

private lemma mat_dist_lt {δ : ℝ} (hδ : 0 < δ) :
    dist (matA (δ / 4) : Matrix (Fin 2) (Fin 2) ℝ)
      (matB (δ / 4) : Matrix (Fin 2) (Fin 2) ℝ) < δ := by
  rw [dist_eq_norm, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sqrt_lt' hδ]
  simp only [Fin.sum_univ_two, Matrix.sub_apply, matA, matB, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs]
  norm_num
  nlinarith

theorem main_disproof : ¬ (type_of% @OMA.S_mo_188432.main) := by
  intro h
  obtain ⟨inst, hcont⟩ := h 2 1 zero_lt_one one_lt_two
  let d : ℝ := @dist (SubspaceK 2 1) inst.toDist U0 V0
  have hd_pos : 0 < d := @dist_pos (SubspaceK 2 1) inst U0 V0 |>.mpr U0_ne_V0
  obtain ⟨δ, hδ, hclose⟩ := hcont d hd_pos
  have hlt := hclose (matA (δ / 4)) (matB (δ / 4)) U0 V0
    (mat_dist_lt hδ) (matA_inv (δ / 4)) (matB_inv (δ / 4))
  exact lt_irrefl d hlt

end MO188432Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188432.main) := MO188432Proof.main_disproof
