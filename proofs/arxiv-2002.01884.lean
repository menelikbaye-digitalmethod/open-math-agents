import OMAStatements.S_arxiv_2002_01884

open OMA.S_arxiv_2002_01884 MeasureTheory ProbabilityTheory Set

private theorem exponential_rectangle :
    1 / 2 ≤ ((expMeasure 1).prod (expMeasure 1)).real
      (Iic (10 : ℝ) ×ˢ Iic (7 / 10 : ℝ)) := by
  letI := isProbabilityMeasure_expMeasure (r := 1) (by norm_num)
  rw [measureReal_prod_prod, ← cdf_eq_real, ← cdf_eq_real]
  rw [cdf_expMeasure_eq (by norm_num), cdf_expMeasure_eq (by norm_num)]
  norm_num only [one_mul, if_pos (by norm_num : (0:ℝ) ≤ 10),
    if_pos (by norm_num : (0:ℝ) ≤ 7/10), Real.exp_neg]
  simp only [if_true]
  have h10 := Real.sum_le_exp_of_nonneg (x := 10) (by norm_num) 7
  have h7 := Real.sum_le_exp_of_nonneg (x := 7/10) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h10 h7
  have ha : (Real.exp 10)⁻¹ ≤ 1/1000 := by
    apply inv_le_of_inv_le₀ (by positivity)
    norm_num
    linarith
  have hb : (Real.exp (7/10))⁻¹ ≤ 100/201 := by
    apply inv_le_of_inv_le₀ (by positivity)
    norm_num
    linarith
  calc
    (1 / 2 : ℝ) ≤ (1 - 1/1000) * (1 - 100/201) := by norm_num
    _ ≤ _ := by gcongr <;> linarith

private theorem mcKay_upper : mcKayMedian (1/2) 1 (1000/999) ≤ 141/100 := by
  let μ := (expMeasure 1).prod (expMeasure 1)
  let f := fun p : ℝ × ℝ => 1 / 1000 * p.1 + 1999 / 1000 * p.2
  have hM : mcKayMedian (1/2) 1 (1000/999) = median (μ.map f) := by
    norm_num [mcKayMedian, linearGamma, μ, f, expMeasure]
  rw [hM]
  letI := isProbabilityMeasure_expMeasure (r := 1) (by norm_num)
  have hsub : Iic (10 : ℝ) ×ˢ Iic (7/10 : ℝ) ⊆ f ⁻¹' Iic (141/100 : ℝ) := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := hp
    change 1/1000 * p.1 + 1999/1000 * p.2 ≤ 141/100
    change p.1 ≤ 10 at h₁
    change p.2 ≤ 7/10 at h₂
    linarith
  have hprob : 1 / 2 ≤ (μ.map f).real (Iic (141/100 : ℝ)) := by
    rw [map_measureReal_apply (by dsimp [f]; fun_prop) measurableSet_Iic]
    exact exponential_rectangle.trans (measureReal_mono (μ := μ) hsub)
  unfold median
  by_cases h : BddBelow {x : ℝ | 1/2 ≤ (μ.map f).real (Iic x)}
  · exact csInf_le h hprob
  · rw [Real.sInf_of_not_bddBelow h]
    norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2002_01884.main) := by
  intro h
  have hl := ((h.2 (1/2) 1 (by norm_num) (by norm_num)).2 (1000/999) (by norm_num)).2.2.2.1
  norm_num only [show (2:ℝ) * (1/2) + 1 = 2 by norm_num, mul_one] at hl
  have hs : Real.exp (-Real.log 2 / 2) ^ 2 = 1/2 := by
    rw [pow_two, ← Real.exp_add]
    rw [show -Real.log 2 / 2 + -Real.log 2 / 2 = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  have ht := Real.exp_pos (-Real.log 2 / 2)
  have hle := hl.le.trans mcKay_upper
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 2 * Real.exp (-Real.log 2 / 2)) hle
  nlinarith
