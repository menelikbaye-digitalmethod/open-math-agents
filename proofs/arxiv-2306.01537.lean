import OMAStatements.S_arxiv_2306_01537

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_01537.main := by
  intro n p α hp0 hp1 hpα hα1
  have hq : 0 < 1 - p := by linarith
  have hα0 : 0 < α := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hden : 0 < (1 - α) * p := mul_pos h1α hp0
  have hnum : 0 < α * (1 - p) := mul_pos hα0 hq
  set L : ℝ := α * (1 - p) / ((1 - α) * p) with hL
  have hLpos : 0 < L := div_pos hnum hden
  have hL1 : 1 ≤ L := by
    rw [hL, le_div_iff₀ hden]
    nlinarith
  have hinv : (1 - α) * p / (α * (1 - p)) = L⁻¹ := by
    rw [hL, inv_div]
  rw [hinv, Real.inv_rpow hLpos.le, ← Real.rpow_neg hLpos.le, add_comm (1 - p) (p * L),
    add_pow, Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun k : ℕ => α * (n : ℝ) < (k : ℝ)) (Finset.range (n + 1))) ?_)
  · refine Finset.sum_le_sum ?_
    intro k hk
    have hk' : α * (n : ℝ) < (k : ℝ) := (Finset.mem_filter.mp hk).2
    have hc : (0 : ℝ) ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by positivity
    have hpow : (1 : ℝ) ≤ L ^ (-(α * (n : ℝ))) * L ^ k := by
      rw [← Real.rpow_natCast L k, ← Real.rpow_add hLpos]
      exact Real.one_le_rpow hL1 (by linarith)
    have e : L ^ (-(α * (n : ℝ))) * ((p * L) ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ)) =
        (L ^ (-(α * (n : ℝ))) * L ^ k) * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
      rw [mul_pow]; ring
    rw [e]
    exact le_mul_of_one_le_left hc hpow
  · intro k _ _
    have : 0 < L ^ (-(α * (n : ℝ))) := Real.rpow_pos_of_pos hLpos _
    positivity
