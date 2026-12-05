import OMAStatements.S_mo_412509

open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace DualNumberSpectralCounterexample

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

private def A : Mat := !![1, 0; 0, -1]

private def B : Mat := !![0, 1; 1, 0]

private noncomputable def family (t : ℝ) : Mat :=
  expNegInvGlue (-t) • A + expNegInvGlue t • B

private theorem left_family {t : ℝ} (ht : t < 0) :
    family t = expNegInvGlue (-t) • A := by
  simp [family, expNegInvGlue.zero_of_nonpos ht.le]

private theorem right_family {t : ℝ} (ht : 0 < t) :
    family t = expNegInvGlue t • B := by
  simp [family, expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr ht.le)]

private theorem smooth_family : ContDiff ℝ ∞ family := by
  have hg : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  exact ((hg.comp contDiff_id.neg).smul_const A).add (hg.smul_const B)

private theorem symmetric_family (t : ℝ) : (family t).IsSymm := by
  have hA : A.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  exact (hA.smul _).add (hB.smul _)

private theorem rotated_isDiag {c : ℝ} {X Q D : Mat}
    (hc : c ≠ 0) (hQ : Qᵀ * Q = 1) (hD : D.IsDiag)
    (h : c • X = Q * D * Qᵀ) : (Qᵀ * X * Q).IsDiag := by
  have hrotate : c • (Qᵀ * X * Q) = D := by
    calc
      c • (Qᵀ * X * Q) = Qᵀ * (c • X) * Q := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (Qᵀ * Q) * D * (Qᵀ * Q) := by rw [h]; simp only [mul_assoc]
      _ = D := by simp [hQ]
  intro i j hij
  have hentry := congrArg (fun E : Mat => E i j) hrotate
  change c * (Qᵀ * X * Q) i j = D i j at hentry
  rw [hD hij] at hentry
  exact (mul_eq_zero.mp hentry).resolve_left hc

private theorem rotated_isDiag_at_zero {U : ℝ → Mat} {s : Set ℝ} {X : Mat}
    (hU : ContinuousAt U 0) (hs : 0 ∈ closure s)
    (h : ∀ t ∈ s, ((U t)ᵀ * X * U t).IsDiag) : ((U 0)ᵀ * X * U 0).IsDiag := by
  intro i j hij
  have hcontinuous : Continuous (fun Q : Mat => (Qᵀ * X * Q) i j) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).matrix_elem i j
  exact (hcontinuous.continuousAt.comp hU).continuousWithinAt.eq_const_of_mem_closure
    hs (fun t ht => h t ht hij)

private theorem commute_of_rotated_isDiag {Q X Y : Mat} (hQ : Q * Qᵀ = 1)
    (hX : (Qᵀ * X * Q).IsDiag) (hY : (Qᵀ * Y * Q).IsDiag) : X * Y = Y * X := by
  have hcomm : Commute (Qᵀ * X * Q) (Qᵀ * Y * Q) := by
    simpa only [hX.diagonal_diag, hY.diagonal_diag] using
      Matrix.commute_diagonal (Qᵀ * X * Q).diag (Qᵀ * Y * Q).diag
  have restore (P R : Mat) :
      Q * ((Qᵀ * P * Q) * (Qᵀ * R * Q)) * Qᵀ = P * R := by
    calc
      _ = (Q * Qᵀ) * P * (Q * Qᵀ) * R * (Q * Qᵀ) := by simp only [mul_assoc]
      _ = _ := by simp [hQ]
  calc
    X * Y = Q * ((Qᵀ * X * Q) * (Qᵀ * Y * Q)) * Qᵀ := (restore X Y).symm
    _ = Q * ((Qᵀ * Y * Q) * (Qᵀ * X * Q)) * Qᵀ := by rw [hcomm.eq]
    _ = Y * X := restore Y X

private theorem matrices_do_not_commute : A * B ≠ B * A := by
  intro h
  have hentry := congrArg (fun E : Mat => E 0 1) h
  norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two] at hentry

end DualNumberSpectralCounterexample

open DualNumberSpectralCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412509.main) := by
  intro claim
  obtain ⟨U, S, hU, hS, hM, hUdiff, _⟩ := claim 2 family smooth_family symmetric_family
  have hUtU (t : ℝ) : (U t)ᵀ * U t = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp (hU t)
  have hUUt : U 0 * (U 0)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp (hU 0)
  have hA : ((U 0)ᵀ * A * U 0).IsDiag := by
    apply rotated_isDiag_at_zero hUdiff.continuousAt (s := Set.Iio 0)
    · rw [closure_Iio]
      exact Set.self_mem_Iic
    · intro t ht
      exact rotated_isDiag (expNegInvGlue.pos_of_pos (neg_pos.mpr ht)).ne'
        (hUtU t) (hS t) ((left_family ht).symm.trans (hM t))
  have hB : ((U 0)ᵀ * B * U 0).IsDiag := by
    apply rotated_isDiag_at_zero hUdiff.continuousAt (s := Set.Ioi 0)
    · rw [closure_Ioi]
      exact Set.self_mem_Ici
    · intro t ht
      exact rotated_isDiag (expNegInvGlue.pos_of_pos ht).ne'
        (hUtU t) (hS t) ((right_family ht).symm.trans (hM t))
  exact matrices_do_not_commute (commute_of_rotated_isDiag hUUt hA hB)
