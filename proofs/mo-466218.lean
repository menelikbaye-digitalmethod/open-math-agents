import OMAStatements.S_mo_466218

open Matrix Finset in
theorem OMA.solution : type_of% @OMA.S_mo_466218.main := fun n A hoff hrow t ht i => by
  unfold OMA.S_mo_466218.resolvent
  by_cases hdet : IsUnit (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det
  swap; · rw [nonsing_inv_apply_not_isUnit _ hdet]; simp [sq]
  set B := t • (1 : Matrix (Fin n) (Fin n) ℝ) - A with hB
  set R := t • B⁻¹ with hR
  have hBR : B * R = t • 1 := by rw [hR, Matrix.mul_smul, mul_nonsing_inv _ hdet]
  have hRB : R * B = t • 1 := by rw [hR, Matrix.smul_mul, nonsing_inv_mul _ hdet]
  have hE (j k) : t * R j k = t * (if j = k then 1 else 0) + ∑ l, A j l * (R l k - R j k) := by
    have h := congrFun (congrFun hBR j) k
    simp only [mul_apply, hB, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at h
    rw [show ∑ l, (t * (if j = l then 1 else 0) - A j l) * R l k = t * R j k - ∑ l, A j l * R l k by simp [sub_mul, sum_sub_distrib]] at h
    rw [show ∑ l, A j l * (R l k - R j k) = ∑ l, A j l * R l k by simp [mul_sub, sum_sub_distrib, ← sum_mul, hrow]]
    linarith
  have hnn (k j) : 0 ≤ R j k := by
    obtain ⟨m, -, hm⟩ := exists_min_image univ (fun j => R j k) ⟨j, mem_univ j⟩
    have hs : 0 ≤ ∑ l, A m l * (R l k - R m k) := sum_nonneg fun l _ => by
      by_cases hl : m = l
      · subst hl; simp
      · exact mul_nonneg (hoff m l hl).le (sub_nonneg.2 (hm l (mem_univ l)))
    have h1 := hE m k; have : 0 ≤ t * (if m = k then (1 : ℝ) else 0) := by split_ifs <;> simp [ht.le]
    have h6 : 0 ≤ R m k := by by_contra hc; linarith [mul_neg_of_pos_of_neg ht (not_le.1 hc)]
    exact h6.trans (hm j (mem_univ j))
  have hmax (k j) : R j k ≤ R k k := by
    obtain ⟨m, -, hm⟩ := exists_max_image univ (fun j => R j k) ⟨j, mem_univ j⟩
    by_cases hmk : m = k; · subst hmk; exact hm j (mem_univ j)
    have hs : ∑ l, A m l * (R l k - R m k) ≤ 0 := sum_nonpos fun l _ => by
      by_cases hl : m = l
      · subst hl; simp
      · exact mul_nonpos_of_nonneg_of_nonpos (hoff m l hl).le (sub_nonpos.2 (hm l (mem_univ l)))
    have h1 := hE m k; rw [if_neg hmk] at h1
    have h6 : R m k ≤ 0 := by by_contra hc; linarith [mul_pos ht (not_le.1 hc)]
    exact (hm j (mem_univ j)).trans (h6.trans (hnn k k))
  have hsum : ∑ j, R i j = 1 := by
    have h7 : ∑ k, ∑ j, R i j * B j k = t := by
      rw [sum_congr rfl fun k _ => by simpa [mul_apply, one_apply] using congrFun (congrFun hRB i) k]; simp
    rw [sum_comm, show ∑ j, ∑ k, R i j * B j k = t * ∑ j, R i j by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by
        rw [← mul_sum, show ∑ k, B j k = t by simp [hB, Matrix.sub_apply, one_apply, sum_sub_distrib, hrow], mul_comm]] at h7
    rcases mul_eq_zero.1 (show t * (∑ j, R i j - 1) = 0 by linarith) with h | h <;> linarith
  have hfin : (R ^ 2) i i ≤ R i i := by
    rw [sq, mul_apply]
    calc _ ≤ ∑ j, R i j * R i i := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmax i j) (hnn j i)
      _ = R i i := by rw [← sum_mul, hsum, one_mul]
  rw [Matrix.sub_apply]; linarith
