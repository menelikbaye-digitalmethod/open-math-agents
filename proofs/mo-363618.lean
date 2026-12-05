import OMAStatements.S_mo_363618

open OMA.S_mo_363618

private def firstM : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0,1,1,1,-3; -1,0,1,1,-1; -1,-1,0,3,-1; -1,-1,-3,0,5; 3,1,1,-5,0]

private def secondM : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0,1,1,1,-3; -1,0,1,1,-3; -1,-1,0,3,-3; -1,-1,-3,0,3; 3,3,3,-3,0]

private abbrev Reach := Relation.ReflTransGen (fun s t => 0 < firstM s t)

private theorem connectedM (i j : Fin 5) : Reach i j := by
  have e (s t : Fin 5) (h : 0 < firstM s t) : Reach s t := .single h
  have h34 := e 3 4 (by change (0 : ℝ) < 5; norm_num)
  have h40 := e 4 0 (by change (0 : ℝ) < 3; norm_num)
  have h03 := e 0 3 (by change (0 : ℝ) < 1; norm_num)
  have h30 := h34.trans h40
  have hi : Reach i 0 := by
    fin_cases i
    · exact .refl
    · exact (e 1 3 (by change (0 : ℝ) < 1; norm_num)).trans h30
    · exact (e 2 3 (by change (0 : ℝ) < 3; norm_num)).trans h30
    · exact h30
    · exact h40
  apply hi.trans
  fin_cases j
  · exact .refl
  · exact e 0 1 (by change (0 : ℝ) < 1; norm_num)
  · exact e 0 2 (by change (0 : ℝ) < 1; norm_num)
  · exact h03
  · exact h03.trans h34

private theorem sameRank : firstM.rank = secondM.rank := by
  let P := Matrix.transvection (0 : Fin 5) 4 (2 : ℝ)
  let Q := Matrix.transvection (4 : Fin 5) 0 (2 : ℝ)
  have hP : P.det ≠ 0 := by dsimp only [P, Q]; rw [Matrix.det_transvection_of_ne _ _ (by decide : (0 : Fin 5) ≠ 4)]; norm_num
  have hQ : Q.det ≠ 0 := by dsimp only [P, Q]; rw [Matrix.det_transvection_of_ne _ _ (by decide : (4 : Fin 5) ≠ 0)]; norm_num
  let A : Matrix (Fin 5) (Fin 5) ℤ := !![0,1,1,1,-3; -1,0,1,1,-1; -1,-1,0,3,-1; -1,-1,-3,0,5; 3,1,1,-5,0]
  let B : Matrix (Fin 5) (Fin 5) ℤ := !![0,1,1,1,-3; -1,0,1,1,-3; -1,-1,0,3,-3; -1,-1,-3,0,3; 3,3,3,-3,0]
  let F : Matrix (Fin 5) (Fin 5) ℤ →+* Matrix (Fin 5) (Fin 5) ℝ := (Int.castRingHom ℝ).mapMatrix
  have hA : F A = firstM := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [F, A, firstM, RingHom.mapMatrix_apply]
  have hB : F B = secondM := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [F, B, secondM, RingHom.mapMatrix_apply]
  have hT (i j : Fin 5) :
      F (Matrix.transvection i j (2 : ℤ)) = Matrix.transvection i j (2 : ℝ) := by
    simp only [Matrix.transvection, map_add, map_one]
    congr 1
    ext k l
    by_cases h : i = k ∧ j = l <;> simp [F, Matrix.single, h, RingHom.mapMatrix_apply]
  have eqZ : Matrix.transvection (4 : Fin 5) 0 (2 : ℤ) *
      (A * Matrix.transvection (0 : Fin 5) 4 (2 : ℤ)) = B := by
    dsimp only [A, B]
    decide +kernel
  have he := congrArg F eqZ
  rw [map_mul, map_mul, hT, hT, hA, hB] at he
  change Q * (firstM * P) = secondM at he
  rw [← he, Matrix.rank_mul_eq_right_of_det_ne_zero Q _ hQ,
    Matrix.rank_mul_eq_left_of_det_ne_zero P _ hP]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363618.main) := by
  intro h
  have ha : firstM.transpose = -firstM := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [firstM, Matrix.transpose_apply]
  have hb : secondM.transpose = -secondM := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [secondM, Matrix.transpose_apply]
  have hs (i j : Fin 5) : 0 < firstM i j ↔ 0 < secondM i j := by
    fin_cases i <;> fin_cases j <;> norm_num [firstM, secondM]
  have hp : positiveKernel firstM := by
    refine ⟨fun _ => 1, fun _ => by norm_num, ?_⟩
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, firstM]
  obtain ⟨x, hx, hz⟩ := (h 5 (by decide) firstM secondM ha hb connectedM hs sameRank).mp hp
  have sum5 (f : Fin 5 → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    rfl
  have row (i : Fin 5) := congrFun hz i
  simp only [Matrix.mulVec, dotProduct, sum5, Pi.zero_apply] at row
  have row0 : (0) * x 0 + ((1) * x 1 + ((1) * x 2 + ((1) * x 3 + ((-3) * x 4 + (0))))) = 0 := by
    exact row 0
  have row1 : (-1) * x 0 + ((0) * x 1 + ((1) * x 2 + ((1) * x 3 + ((-3) * x 4 + (0))))) = 0 := by
    exact row 1
  have row2 : (-1) * x 0 + ((-1) * x 1 + ((0) * x 2 + ((3) * x 3 + ((-3) * x 4 + (0))))) = 0 := by
    exact row 2
  have row3 : (-1) * x 0 + ((-1) * x 1 + ((-3) * x 2 + ((0) * x 3 + ((3) * x 4 + (0))))) = 0 := by
    exact row 3
  linarith only [row0, row1, row2, row3, hx 0, hx 4]
