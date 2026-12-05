import OMAStatements.S_mo_302997

open scoped Matrix.Norms.Frobenius

private theorem stochastic_norm_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (h : A ∈ Matrix.rowStochastic ℝ (Fin d)) : ‖A‖ ≤ Real.sqrt d := by
  have hs (i : Fin d) : ∑ j, A i j = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun h.2 i
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ i : Fin d, ∑ j, A i j := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hn := h.1 i j
      have hu : A i j ≤ 1 := by
        rw [← hs i]
        exact Finset.single_le_sum (fun k _ => h.1 i k) (Finset.mem_univ j)
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
      simpa [pow_two] using mul_le_mul_of_nonneg_left hu hn
    _ = _ := by simp [hs]

theorem OMA.solution : type_of% @OMA.S_mo_302997.main := by
  intro d n P D hp hq
  let Q := P + D
  have hb (m : ℕ) : ‖P ^ m‖ ≤ Real.sqrt d :=
    stochastic_norm_le ((Matrix.rowStochastic ℝ (Fin d)).pow_mem hp m)
  have hc (m : ℕ) : ‖Q ^ m‖ ≤ Real.sqrt d :=
    stochastic_norm_le ((Matrix.rowStochastic ℝ (Fin d)).pow_mem hq m)
  have ht (m k : ℕ) : ‖Q ^ m * D * P ^ k‖ ≤ d * ‖D‖ := by
    calc
      _ ≤ ‖Q ^ m * D‖ * ‖P ^ k‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (Real.sqrt d * ‖D‖) * Real.sqrt d := by
        gcongr
        exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right (hc m) (norm_nonneg _))
        exact hb k
      _ = _ := by rw [mul_right_comm, Real.mul_self_sqrt (by positivity)]
  have hh (m k : ℕ) : ‖Q ^ m * P ^ k - P ^ m * P ^ k‖ ≤ (m : ℝ) * d * ‖D‖ := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      have he : Q ^ (m+1) * P ^ k - P ^ (m+1) * P ^ k =
          Q ^ m * D * P ^ k + (Q ^ m * P ^ (k+1) - P ^ m * P ^ (k+1)) := by
        rw [pow_succ Q, pow_succ P m, pow_succ' P k]
        dsimp [Q]
        noncomm_ring
      rw [he]
      exact (norm_add_le _ _).trans ((add_le_add (ht m k) (ih (k+1))).trans_eq (by push_cast; ring))
  apply le_min
  · simpa [Q] using hh n 0
  · exact (norm_sub_le _ _).trans ((add_le_add (hc n) (hb n)).trans_eq (by ring))
