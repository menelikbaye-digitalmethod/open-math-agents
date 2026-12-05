import OMAStatements.S_mo_191964

open Matrix
open scoped Matrix

private lemma laplacian_det_root {n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (he₀ : ∀ i, 0 ≤ e i) (he₁ : ∀ i, e i ≤ 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (diagonal (fun i => ∑ j, A i j) - A + diagonal e -
        t • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0 := by
  classical
  let B (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    diagonal (fun i => ∑ j, A i j) - A + diagonal e - t • 1
  change ∃ t ∈ Set.Icc (0 : ℝ) 1, (B t).det = 0
  by_contra! hdet
  let x (t : ℝ) : Fin n → ℝ := (B t)⁻¹ *ᵥ fun _ => 1
  have hx (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      B t *ᵥ x t = (fun _ => 1) := by
    dsimp [x]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t ht)), one_mulVec]
  have hB : Continuous B :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hInv : ContinuousOn (fun t => (B t)⁻¹) (Set.Icc (0 : ℝ) 1) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hB.matrix_det.continuousOn.inv₀ hdet).smul hB.matrix_adjugate.continuousOn
  have hX : ContinuousOn x (Set.Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun t => (B t)⁻¹ *ᵥ (fun _ => 1)) _
    refine continuousOn_pi.mpr fun i => ?_
    change ContinuousOn (fun t => ∑ j : Fin n, (B t)⁻¹ i j * 1) _
    simp only [mul_one]
    exact continuousOn_finsetSum _ fun j _ => continuousOn_pi.mp
      (continuousOn_pi.mp hInv i) j
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  let m (t : ℝ) : ℝ := Finset.univ.inf' hne (x t)
  have hm : ContinuousOn m (Set.Icc (0 : ℝ) 1) :=
    ContinuousOn.finset_inf'_apply hne fun i _ => continuousOn_pi.mp hX i
  have hminimum (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∃ i, x t i = m t ∧ 1 ≤ (e i - t) * m t := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne (x t)
    have hle (j : Fin n) : x t i ≤ x t j := hi ▸
      Finset.inf'_le (x t) (Finset.mem_univ j)
    have hsum : (∑ j, A i j) * x t i ≤ ∑ j, A i j * x t j := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (hA i j)
    have hval := congrFun (hx t ht) i
    simp only [B, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal] at hval
    change (∑ j, A i j) * x t i - (∑ j, A i j * x t j) +
      e i * x t i - t * x t i = 1 at hval
    refine ⟨i, hi.symm, ?_⟩
    change 1 ≤ (e i - t) * Finset.univ.inf' hne (x t)
    rw [hi]
    linarith
  have hzero : 0 < m 0 := by
    obtain ⟨i, _, hi⟩ := hminimum 0 (by simp)
    by_contra! hn
    rw [sub_zero] at hi
    have := mul_nonpos_of_nonneg_of_nonpos (he₀ i) hn
    linarith
  have hone : m 1 ≤ 0 := by
    obtain ⟨i, _, hi⟩ := hminimum 1 (by simp)
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he₁ i)) hn.le
    linarith
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    hm (show (0 : ℝ) ∈ Set.Icc (m 1) (m 0) from ⟨hone, hzero.le⟩)
  obtain ⟨i, _, hi⟩ := hminimum t ht
  rw [hz, mul_zero] at hi
  norm_num at hi

theorem OMA.solution : type_of% @OMA.S_mo_191964.main := by
  intro n A hA e he hne M hM _hdet
  have : Nonempty (Fin n) := by
    by_contra! h
    apply hne
    funext i
    exact (h.false i).elim
  have hA₀ (i j : Fin n) : 0 ≤ A i j := by
    rcases hA i j with h | h <;> norm_num [h]
  have he₀ (i : Fin n) : 0 ≤ e i := by
    rcases he i with h | h <;> norm_num [h]
  have he₁ (i : Fin n) : e i ≤ 1 := by
    rcases he i with h | h <;> norm_num [h]
  have hroot : ∃ t ∈ Set.Icc (0 : ℝ) 1, (M - t • 1).det = 0 := by
    rcases hM with h | h
    · rw [h]
      exact laplacian_det_root A e hA₀ he₀ he₁
    · rw [h]
      obtain ⟨t, ht, hroot⟩ := laplacian_det_root Aᵀ e
        (fun i j => hA₀ j i) he₀ he₁
      refine ⟨t, ht, ?_⟩
      rw [← Matrix.det_transpose]
      simpa only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.diagonal_transpose,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_apply] using hroot
  obtain ⟨t, ht, hr⟩ := hroot
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
  exact ⟨t, ht.1, ht.2, v, hv, by
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
      using hz⟩
