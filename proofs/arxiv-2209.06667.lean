import OMAStatements.S_arxiv_2209_06667

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06667.main := by
  intro V κ K s q hV hκ hK hs hq hVk h
  by_contra hc
  rw [not_le] at hc
  have h1 : s / (K + s) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h2 : (s / (K + s)) / V ≤ 1 / V := div_le_div_of_nonneg_right h1 hV.le
  have h3 : 1 / V ≤ (1 + 2 * κ) / 4 := by
    rw [div_le_iff₀ (by linarith)] at hVk
    rw [div_le_div_iff₀ hV (by norm_num)]
    linarith
  have h4 : 1 / 3 < q / (1 + q) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have h5 : 1 / 4 < q ^ 2 := by nlinarith
  have h6 : κ * (1 / 4) ≤ κ * q ^ 2 := mul_le_mul_of_nonneg_left h5.le hκ
  linarith
