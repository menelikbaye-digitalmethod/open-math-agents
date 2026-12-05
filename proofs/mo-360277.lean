import OMAStatements.S_mo_360277


namespace Mo360277Proof

open Matrix Set
open OMA.S_mo_360277
open scoped BigOperators

theorem trace_bound {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ orthogonalGroup (Fin n) ℝ) (hd : B.det < 0) :
    B.trace ≤ (n : ℝ) - 2 := by
  have ho := (mem_orthogonalGroup_iff _ _).mp hB
  have he : B.det = -1 := by
    have h := congrArg Matrix.det ho
    rw [det_mul, det_transpose, det_one] at h
    have hz : (B.det + 1) * (B.det - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with h | h <;> linarith
  have hsing : (B + 1).det = 0 := by
    have hmat : B * (Bᵀ + 1) = B + 1 := by rw [mul_add, ho, mul_one, add_comm]
    have ht : (Bᵀ + 1).det = (B + 1).det := by
      rw [← show (B + 1)ᵀ = Bᵀ + 1 by simp, det_transpose]
    have h := congrArg Matrix.det hmat
    rw [det_mul, ht, he] at h
    linarith
  obtain ⟨v, hv, hker⟩ := exists_mulVec_eq_zero_iff.mpr hsing
  let D := 1 - B
  have hD (i : Fin n) : ∑ j, D i j * v j = 2 * v i := by
    have hk := congrFun hker i
    rw [add_mulVec, one_mulVec] at hk
    change (B *ᵥ v) i + v i = 0 at hk
    change (D *ᵥ v) i = 2 * v i
    rw [show D = 1 - B from rfl, sub_mulVec, one_mulVec]
    change v i - (B *ᵥ v) i = 2 * v i
    linarith
  have hnorm : 0 < ∑ j, (v j) ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    exact (Finset.sum_pos_iff_of_nonneg (fun _ _ => sq_nonneg _)).2
      ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  have hcs (i : Fin n) :
      4 * (v i ^ 2) ≤ (∑ j, D i j ^ 2) * ∑ j, v j ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (D i) v
    rw [hD i] at h
    nlinarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcs i)
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hs
  have hfour : 4 ≤ ∑ i, ∑ j, D i j ^ 2 :=
    le_of_mul_le_mul_right hs hnorm
  have hrow (i : Fin n) : ∑ j, D i j ^ 2 = 2 * (1 - B i i) := by
    have hdi : ∑ j, B i j ^ 2 = 1 := by
      have h := congrFun (congrFun ho i) i
      simpa [Matrix.mul_apply, pow_two] using h
    have hprod (j : Fin n) :
        D i j ^ 2 = B i j ^ 2 + if j = i then 1 - 2 * B i i else 0 := by
      by_cases hji : j = i
      · subst j
        simp [D]
        ring
      · have hij : i ≠ j := Ne.symm hji
        simp [D, hji, hij]
    simp_rw [hprod]
    rw [Finset.sum_add_distrib, hdi, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
    ring
  simp_rw [hrow] at hfour
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hfour
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hfour
  change (∑ i, B i i) ≤ _
  linarith

noncomputable def A : Matrix (Fin 5) (Fin 5) ℝ :=
  1 + vecMulVec (fun _ => -(2 / 5)) (fun _ => 1)

theorem a_diag (i : Fin 5) : A i i = 3 / 5 := by
  norm_num [A, vecMulVec_apply]

theorem offdiag {i j : Fin 5} (h : i ≠ j) : A i j = -(2 / 5) := by
  norm_num [A, vecMulVec_apply, Matrix.one_apply, h]

theorem a_orth : A ∈ orthogonalGroup (Fin 5) ℝ := by
  let P : Matrix (Fin 5) (Fin 5) ℝ := vecMulVec (fun _ => -(2 / 5)) (fun _ => 1)
  have hsymm : Pᵀ = P := by
    ext i j
    simp [P, vecMulVec_apply]
  have hsq : P * P = -(P + P) := by
    ext i j
    norm_num [P, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_succ]
  apply (mem_orthogonalGroup_iff _ _).mpr
  change (1 + P) * (1 + P)ᵀ = 1
  rw [transpose_add, transpose_one, hsymm, add_mul, Matrix.one_mul,
    mul_add, Matrix.mul_one, hsq]
  abel

theorem a_det : A.det = -1 := by
  unfold A
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
  norm_num [dotProduct, Fin.sum_univ_succ]

theorem a_max (i : Fin 5) : RowMax (by decide) A i = 3 / 5 := by
  unfold RowMax
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    by_cases hij : i = j
    · subst j
      rw [a_diag]
      norm_num
    · rw [offdiag hij]
      norm_num
  · have h := Finset.le_sup' (fun j => |A i j|) (Finset.mem_univ i)
    rw [a_diag, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)] at h
    exact h

end Mo360277Proof

open Matrix Set OMA.S_mo_360277 Mo360277Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360277.main) := by
  intro h
  have hcl := h 5 (by decide) A a_orth (fun i => by rw [a_max]; norm_num)
  let U : Set (Matrix (Fin 5) (Fin 5) ℝ) :=
    {B | B.det < 0} ∩ ⋂ i : Fin 5, ⋂ j : Fin 5, {B | |B i j - A i j| < 1 / 10}
  have hU : IsOpen U := by
    apply IsOpen.inter (isOpen_lt continuous_id.matrix_det continuous_const)
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have hentry : Continuous (fun B : Matrix (Fin 5) (Fin 5) ℝ => B i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact isOpen_lt (hentry.sub continuous_const).abs continuous_const
  have hAU : A ∈ U := by
    norm_num [U, a_det]
  obtain ⟨B, hBU, hB, hg⟩ := mem_closure_iff.mp hcl U hU hAU
  have hd : B.det < 0 := hBU.1
  have hentry (i j : Fin 5) : |B i j - A i j| < 1 / 10 :=
    mem_iInter.mp (mem_iInter.mp hBU.2 i) j
  have hdiag (i : Fin 5) : 3 / 5 < B i i := by
    have hi := hg i
    rw [a_max] at hi
    have hpos : 0 < B i i := by
      have h := hentry i i
      rw [a_diag, abs_lt] at h
      linarith [h.1]
    by_contra! hle
    apply (not_lt_of_ge _ hi)
    unfold RowMax
    apply Finset.sup'_le
    intro j _
    by_cases hij : i = j
    · subst j
      simpa [abs_of_pos hpos] using hle
    · have h := hentry i j
      rw [offdiag hij, abs_lt] at h
      rw [abs_le]
      constructor <;> linarith [h.1, h.2]
  have hsum : (∑ _ : Fin 5, (3 / 5 : ℝ)) < ∑ i, B i i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hdiag i)
  have hb := trace_bound hB hd
  change (∑ i, B i i) ≤ _ at hb
  norm_num [Finset.sum_const] at hsum hb
  linarith
