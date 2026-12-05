import OMAStatements.S_mo_514771

open Matrix OMA.S_mo_514771

theorem OMA.solution : type_of% @OMA.S_mo_514771.main := by
  have rk {β : Type} [Fintype β] (w : Fin 2 → ℂ) (v : β → ℂ) (i : Fin 2) (j : β)
      (hw : w i ≠ 0) (hv : v j ≠ 0) : (vecMulVec w v).rank = 1 :=
    le_antisymm (rank_vecMulVec_le w v) <| by
      have hd : ((vecMulVec w v).submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
        simpa [det_fin_one, vecMulVec_apply] using mul_ne_zero hw hv
      simpa [rank_of_det_ne_zero hd] using (vecMulVec w v).rank_submatrix_le (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  let e : Fin 2 → ℂ := ![1, 0]
  let A : Family :=
    { toFun := fun p => vecMulVec e p
      map_add' := fun p q => by ext i j; simp [vecMulVec_apply, mul_add]
      map_smul' := fun c p => by ext i j; simp [vecMulVec_apply, mul_left_comm] }
  let B : Family :=
    { toFun := fun p => vecMulVec p e
      map_add' := fun p q => by ext i j; simp [vecMulVec_apply, add_mul]
      map_smul' := fun c p => by ext i j; simp [vecMulVec_apply, mul_assoc] }
  refine ⟨A, B, ⟨fun i j => if i = 0 then some j else none, fun p i j => by change vecMulVec e p i j = _; fin_cases i <;> fin_cases j <;> simp [e, vecMulVec_apply], by decide, by decide⟩,
    ⟨fun i j => if j = 0 then some i else none, fun p i j => by change vecMulVec p e i j = _; fin_cases i <;> fin_cases j <;> simp [e, vecMulVec_apply], by decide, by decide⟩,
    fun p hp => ?_, fun p q hpq => ?_⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hp
    exact ⟨rk e p 0 k one_ne_zero hk, rk p e k 0 hk one_ne_zero⟩
  · obtain ⟨k, hk⟩ : ∃ k, p k ≠ 0 := Function.ne_iff.1 fun h : p = 0 => hpq (by simp [h])
    refine ⟨?_, ?_⟩
    · rw [show fromCols (A p) (A q) = vecMulVec e (Sum.elim p q) by ext i (j | j) <;> rfl]
      exact rk e (Sum.elim p q) 0 (.inl k) one_ne_zero hk
    · let M := fromCols (B p) (B q)
      let C := M.submatrix id ![.inl 0, .inr 0]
      have hd : C.det ≠ 0 := by
        rw [det_fin_two]
        change vecMulVec p e 0 0 * vecMulVec q e 1 0 - vecMulVec q e 0 0 * vecMulVec p e 1 0 ≠ 0
        simp only [e, vecMulVec_apply, Matrix.cons_val_zero]; exact fun h0 => hpq (by linear_combination h0)
      exact le_antisymm (by simpa using M.rank_le_card_height)
        ((by simpa using rank_of_det_ne_zero hd : C.rank = 2).symm.trans_le (M.rank_submatrix_le _ _))
