import OMAStatements.S_mo_195478

namespace OMA.P195478

open Matrix

lemma radd {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add A B]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (-A).rank = A.rank := by
  unfold Matrix.rank
  have h : (-A).mulVecLin = -A.mulVecLin := by
    ext v : 1
    simp
  rw [h, LinearMap.range_neg]

lemma rsub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : (A - B).rank ≤ A.rank + B.rank := by
  simpa only [sub_eq_add_neg, rneg] using radd A (-B)

lemma J_eq : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = vecMulVec ![1, 1] ![1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec]

lemma E2_eq : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = vecMulVec ![0, 1] ![0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec]

lemma J_le : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 := by
  rw [J_eq]; exact rank_vecMulVec_le _ _

lemma E2_le : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 := by
  rw [E2_eq]; exact rank_vecMulVec_le _ _

lemma A_rank : (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
  rw [rank_of_det_ne_zero] <;> simp [det_fin_two]

end OMA.P195478

open OMA.S_mo_195478 OMA.P195478 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_195478.main := by
  have up : ∃ (n : ℕ) (M W : Matrix (Fin n) (Fin n) ℝ),
      IsZeroOne M ∧ IsZeroOne W ∧ W.rank = 1 ∧ IsZeroOne (M + W) ∧
        (M + W).rank = M.rank + 1 := by
    refine ⟨1, 0, 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j; simp
    · intro i j; fin_cases i; fin_cases j; simp
    · simp [rank_one]
    · intro i j; fin_cases i; fin_cases j; simp
    · simp [rank_one]
  have down : ∃ (n : ℕ) (M W : Matrix (Fin n) (Fin n) ℝ),
      IsZeroOne M ∧ IsZeroOne W ∧ W.rank = 1 ∧ IsZeroOne (M + W) ∧
        (M + W).rank + 1 = M.rank := by
    have hsum : (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) + !![0, 0; 0, 1] = !![1, 1; 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have h1 := rsub (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![0, 0; 0, 1]
    have h2 : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) - !![0, 0; 0, 1] = !![1, 1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h2, A_rank] at h1
    have h3 := J_le
    have h4 := E2_le
    refine ⟨2, !![1, 1; 1, 0], !![0, 0; 0, 1], ?_, ?_, ?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · omega
    · rw [hsum]; intro i j; fin_cases i <;> fin_cases j <;> simp
    · rw [hsum, A_rank]; omega
  refine ⟨?_, up, down, ?_, ?_⟩
  · intro n M W _ _ hW
    refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
    · have h := rsub (M + W) W
      rw [add_sub_cancel_right] at h
      omega
    · have h := radd M W
      omega
    · have h := radd (M - W) W
      rw [sub_add_cancel] at h
      omega
    · have h := rsub M W
      omega
  -- Reversing an addition witness gives the corresponding subtraction witness.
  · rcases down with ⟨n, M, W, hM, hW, hr, hMW, he⟩
    refine ⟨n, M + W, W, hMW, hW, hr, ?_, ?_⟩
    · simpa only [add_sub_cancel_right] using hM
    · simpa only [add_sub_cancel_right] using he.symm
  · rcases up with ⟨n, M, W, hM, hW, hr, hMW, he⟩
    refine ⟨n, M + W, W, hMW, hW, hr, ?_, ?_⟩
    · simpa only [add_sub_cancel_right] using hM
    · simpa only [add_sub_cancel_right] using he.symm
