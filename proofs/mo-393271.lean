import OMAStatements.S_mo_393271

open Matrix
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_393271.main := by
  intro n G h i
  let e := h.isHermitian.eigenvalues
  have ep (j) : 0 < e j := h.eigenvalues_pos j
  have htrace : G.trace = ∑ j, e j := by simpa [e] using h.isHermitian.trace_eq_sum_eigenvalues
  have hdet : G.det = ∏ j, e j := by simpa [e] using h.isHermitian.det_eq_prod_eigenvalues
  let s := Finset.univ.erase i
  have hcard : s.card = n := by simp [s]
  have hsum : (∑ j ∈ s, e j) + e i = G.trace := by
    rw [htrace]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hprod : e i * (∏ j ∈ s, e j) = G.det := by
    rw [hdet]
    exact Finset.mul_prod_erase _ _ (Finset.mem_univ _)
  have hrest : 0 ≤ ∑ j ∈ s, e j := Finset.sum_nonneg fun j _ => (ep j).le
  have hupper : e i ≤ G.trace := by linarith
  have ht : 0 < G.trace := (ep i).trans_le hupper
  have hden : 0 < (G.trace / (n : ℝ)) ^ n := by
    by_cases hn : n = 0
    · simp [hn]
    · exact pow_pos (div_pos ht (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) _
  refine ⟨div_pos h.det_pos hden, ?_, hupper⟩
  · by_cases hn : n = 0
    · have hs : s = ∅ := Finset.card_eq_zero.mp (hcard.trans hn)
      simpa [hn, hs] using hprod.symm.le
    · have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hmean :=
        Real.geom_mean_le_arith_mean s (fun _ => (1 : ℝ)) e (by simp)
          (by simpa [hcard] using hnR) (fun j _ => (ep j).le)
      have hroot : (∏ j ∈ s, e j) ^ ((n : ℝ)⁻¹) ≤ G.trace / n := by
        simp only [Real.rpow_one, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, hcard] at hmean
        exact hmean.trans (div_le_div_of_nonneg_right (by linarith [ep i]) hnR.le)
      have hnonneg : 0 ≤ ∏ j ∈ s, e j := Finset.prod_nonneg fun j _ => (ep j).le
      have hp := pow_le_pow_left₀ (Real.rpow_nonneg hnonneg _) hroot n
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg, inv_mul_cancel₀ hnR.ne', Real.rpow_one] at hp
      apply (div_le_iff₀ (pow_pos (div_pos ht hnR) n)).mpr
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left hp (ep i).le
