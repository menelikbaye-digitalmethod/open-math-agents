import OMAStatements.S_mo_175866
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_175866.main := by
  intro d n P
  have hcov : ∀ i j, OMA.S_mo_175866.covariance P i j = ∑ k, P i k * P j k := by
    intro i j; rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨l, hl⟩
    have key : ∀ i j k, l j * P i k = l i * P j k := by
      intro i j
      have hsum : ∑ k, (l j * P i k - l i * P j k) ^ 2 = 0 := by
        have e : ∑ k, (l j * P i k - l i * P j k) ^ 2
            = l j ^ 2 * (∑ k, P i k * P i k) - 2 * (l i * l j) * (∑ k, P i k * P j k)
              + l i ^ 2 * (∑ k, P j k * P j k) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _; ring
        rw [e, ← hcov, ← hcov, ← hcov, hl, hl, hl]; ring
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg
        (l j * P i k - l i * P j k))).mp hsum
      intro k
      have := h0 k (Finset.mem_univ k)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    by_cases hex : ∃ j, l j ≠ 0
    · obtain ⟨j, hj⟩ := hex
      refine ⟨l, fun k => P j k / l j, ?_⟩
      intro i k
      have := key i j k
      field_simp
      linarith
    · push_neg at hex
      refine ⟨0, 0, ?_⟩
      intro i k
      have hii := hl i i
      rw [hcov, hex i] at hii
      simp only [mul_zero] at hii
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (P i k))).mp hii
      have := h0 k (Finset.mem_univ k)
      simp only [Pi.zero_apply, mul_zero]
      exact mul_self_eq_zero.mp this
  · rintro ⟨a, u, h⟩
    refine ⟨fun i => a i * Real.sqrt (∑ k, u k * u k), ?_⟩
    intro i j
    rw [hcov]
    have hS : 0 ≤ ∑ k, u k * u k := Finset.sum_nonneg (fun k _ => mul_self_nonneg (u k))
    have e : (a i * Real.sqrt (∑ k, u k * u k)) * (a j * Real.sqrt (∑ k, u k * u k))
        = a i * a j * (Real.sqrt (∑ k, u k * u k) * Real.sqrt (∑ k, u k * u k)) := by ring
    rw [e, Real.mul_self_sqrt hS, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; rw [h, h]; ring
  · rintro j hj ⟨l, hl⟩ i k
    rw [hl i k, hl i j, hl k j, hl j j]
    have hjj := hl j j
    rw [hjj] at hj
    rw [Real.sqrt_mul_self_eq_abs]
    have hl0 : l j ≠ 0 := by intro h; rw [h] at hj; simp at hj
    have habs : |l j| * |l j| = l j * l j := abs_mul_abs_self (l j)
    have hne : |l j| ≠ 0 := abs_ne_zero.mpr hl0
    field_simp
    rw [show |l j| ^ 2 = |l j| * |l j| by ring, habs]
    ring

