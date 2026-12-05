import OMAStatements.S_mo_471371

namespace OMA.S_mo_471371

private theorem eval_minor {n k : ℕ} (x : Point n) (rows : Fin k → Fin n × Fin 3)
    (cols : Fin k → Fin 6) :
    MvPolynomial.eval x ((stack (MvPolynomial.X (R := ℂ))).submatrix rows cols).det =
      ((stack x).submatrix rows cols).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.map_apply, Matrix.submatrix_apply]
  generalize rows i = row
  generalize cols j = c
  obtain ⟨b, r⟩ := row
  fin_cases r <;> fin_cases c <;>
    simp [stack]

private theorem mem_K_iff {n : ℕ} {x : Point n} :
    x ∈ K n ↔ ∀ rows : Fin 6 ↪ Fin n × Fin 3, ((stack x).submatrix rows id).det = 0 := by
  rw [K, MvPolynomial.zeroLocus_span]
  simp [MvPolynomial.aeval_eq_eval, eval_minor]

private def selectedRows : Fin 6 → Fin 3 × Fin 3 :=
  ![(0, 2), (0, 0), (0, 1), (1, 0), (2, 0), (1, 1)]

private def sixRows : Fin 6 ↪ Fin 3 × Fin 3 :=
  ⟨selectedRows, by decide⟩

private def fiveRows (i : Fin 5) : Fin 3 × Fin 3 := selectedRows i.succ

private def fiveCols : Fin 5 → Fin 6 := (2 : Fin 6).succAbove

private noncomputable def fiveMinor (x : Point 3) : ℂ :=
  ((stack x).submatrix fiveRows fiveCols).det

private theorem selected_minor (x : Point 3) :
    ((stack x).submatrix sixRows id).det = (x (0, 0) + x (0, 3)) * fiveMinor x := by
  rw [Matrix.det_succ_column _ (2 : Fin 6), Fin.sum_univ_succ]
  have hzero (i : Fin 5) : ((stack x).submatrix sixRows id) i.succ 2 = 0 := by
    fin_cases i <;> rfl
  simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  change (-1 : ℂ) ^ (0 + 2 : ℕ) * (x (0, 0) + x (0, 3)) * fiveMinor x = _
  norm_num

private def pointA : Point 3 := fun (i, j) =>
  (!![(1 : ℂ), 0, 0, -1, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 1, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 0]) i j

private def pointB : Point 3 := fun (i, j) =>
  (!![(0 : ℂ), 1, 0, 1, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0]) i j

private theorem mem_K_of_zero_column (x : Point 3) (j : Fin 6)
    (hzero : ∀ i, stack x i j = 0) : x ∈ K 3 := by
  apply mem_K_iff.mpr
  intro rows
  exact Matrix.det_eq_zero_of_column_eq_zero j fun i => hzero (rows i)

private theorem pointA_mem : pointA ∈ K 3 := by
  apply mem_K_of_zero_column pointA 2
  rintro ⟨b, r⟩
  fin_cases b <;> fin_cases r <;>
    first
    | rfl
    | change (1 : ℂ) + (-1) = 0
      simp
    | change (0 : ℂ) + 0 = 0
      simp

private theorem pointB_mem : pointB ∈ K 3 := by
  apply mem_K_of_zero_column pointB 0
  rintro ⟨b, r⟩
  fin_cases b <;> fin_cases r <;> rfl

private theorem pointA_minor : fiveMinor pointA ≠ 0 := by
  have hdiag :
      (stack pointA).submatrix fiveRows fiveCols = Matrix.diagonal ![1, -1, 1, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix_apply, fiveRows, fiveCols, selectedRows, stack, pointA,
        Matrix.diagonal, Fin.succAbove]
  rw [fiveMinor, hdiag, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

private theorem pointB_sum : pointB (0, 0) + pointB (0, 3) ≠ 0 := by
  change (0 : ℂ) + 1 ≠ 0
  simp

private theorem reducible_three : ¬ @IsIrreducible (Point 3) (zariski 3) (K 3) := by
  intro h
  let U : Set (Point 3) := {x | fiveMinor x ≠ 0}
  let V : Set (Point 3) := {x | x (0, 0) + x (0, 3) ≠ 0}
  have hU : @IsOpen (Point 3) (zariski 3) U := by
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    refine ⟨((stack (MvPolynomial.X (R := ℂ))).submatrix fiveRows fiveCols).det, ?_⟩
    ext x
    simp only [U, Set.mem_ofPred_eq, eval_minor, fiveMinor]
  have hV : @IsOpen (Point 3) (zariski 3) V := by
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    refine ⟨MvPolynomial.X (0, 0) + MvPolynomial.X (0, 3), ?_⟩
    ext x
    simp [V]
  obtain ⟨x, hx, hxU, hxV⟩ :=
    h.2 U V hU hV ⟨pointA, pointA_mem, pointA_minor⟩ ⟨pointB, pointB_mem, pointB_sum⟩
  have hdet := mem_K_iff.mp hx sixRows
  rw [selected_minor] at hdet
  exact mul_ne_zero hxV hxU hdet

end OMA.S_mo_471371

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471371.main) := by
  intro h
  exact OMA.S_mo_471371.reducible_three (h 3 (by decide))
