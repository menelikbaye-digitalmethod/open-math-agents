import OMAStatements.S_mo_416877

open OMA.S_mo_416877
open scoped Matrix

private theorem topEmbedding (e : Fin 2 ↪o Fin 2) : e = (OrderIso.refl (Fin 2)).toOrderEmbedding := by
  have h : e 0 < e 1 := e.strictMono (by decide)
  ext i
  fin_cases i
  · change (e 0).val = 0
    omega
  · change (e 1).val = 1
    omega

private theorem topCompound (A : Matrix (Fin 2) (Fin 2) ℚ) (e f : Fin 2 ↪o Fin 2) :
    compound 2 A e f = A.det := by
  rw [topEmbedding e, topEmbedding f]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_416877.main := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![(1 : ℚ), 4]
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![(2 : ℚ), 2]
  have ha : A.det = 4 := by norm_num [A, Matrix.det_diagonal, Fin.prod_univ_two]
  have hb : B.det = 4 := by norm_num [B, Matrix.det_diagonal, Fin.prod_univ_two]
  have hc : compound 2 A = compound 2 B := by
    ext e f
    rw [topCompound, topCompound, ha, hb]
  have hd : compoundDet 2 A ≠ 0 := by
    classical
    let : Unique (Fin 2 ↪o Fin 2) :=
      ⟨⟨(OrderIso.refl _).toOrderEmbedding⟩, topEmbedding⟩
    unfold compoundDet
    rw [Matrix.det_unique, topCompound, ha]
    norm_num
  have he := h ℚ 2 2 (by decide) (by decide) A B hd hc
  have hmem : 1 ∈ poweredEigenvalues 2 A := by
    refine ⟨1, ?_, by simp⟩
    change A.charpoly.eval₂ _ 1 = 0
    simp [A, Matrix.charpoly_diagonal, Fin.prod_univ_two]
  rw [he] at hmem
  obtain ⟨z, hz, hzpow⟩ := hmem
  change B.charpoly.eval₂ _ z = 0 at hz
  have hz' : (z - 2) * (z - 2) = 0 := by
    simpa [B, Matrix.charpoly_diagonal, Fin.prod_univ_two] using hz
  have hz2 : z = 2 := sub_eq_zero.mp ((mul_eq_zero.mp hz').elim id id)
  rw [hz2] at hzpow
  norm_num at hzpow
