import OMAStatements.S_mo_65973

open OMA.S_mo_65973 MeasureTheory Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65973.main) := by
  intro h
  have hcov : nominalConfidence 3 ≤ wilsonCCCoverage 1 3 (39 / 40) :=
    h 1 (by norm_num) 3 (by norm_num) (39 / 40) (by norm_num) (by norm_num)
  have hsqrt10_lt : Real.sqrt 10 < 19 / 6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h0 : ¬ (wilsonCCLower 1 0 3 ≤ 39 / 40 ∧ 39 / 40 ≤ wilsonCCUpper 1 0 3) := by
    intro ⟨_, hu⟩
    have hupper : wilsonCCUpper 1 0 3 < 39 / 40 := by
      unfold wilsonCCUpper
      simp only [zero_ne_one, ↓reduceIte, Nat.cast_zero, Nat.cast_one, zero_div]
      refine lt_of_le_of_lt (min_le_right _ _) ?_
      have harg : (3 : ℝ) ^ 2 + 2 - 1 / 1 + 4 * 0 * (1 * (1 - 0) - 1) = 10 := by norm_num
      rw [harg]
      linarith
    linarith
  have h1 : wilsonCCLower 1 1 3 ≤ 39 / 40 ∧ 39 / 40 ≤ wilsonCCUpper 1 1 3 := by
    constructor
    · unfold wilsonCCLower
      simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, div_one]
      refine max_le (by norm_num) ?_
      have hsq : 0 ≤ Real.sqrt ((3 : ℝ) ^ 2 - 2 - 1 / 1 + 4 * 1 * (1 * (1 - 1) + 1)) :=
        Real.sqrt_nonneg _
      linarith
    · unfold wilsonCCUpper
      simp only [↓reduceIte]
      norm_num
  have hwilson : wilsonCCCoverage 1 3 (39 / 40) = 39 / 40 := by
    unfold wilsonCCCoverage
    rw [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [h0, h1, ↓reduceIte, zero_add]
    norm_num
  -- Lower bound nominalConfidence 3 > 39 / 40
  let f : ℝ → ℝ := fun t => Real.exp (-(t ^ 2) / 2)
  have hf_int : Integrable f := by
    have h12 : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    exact h12.congr (ae_of_all _ fun x => by dsimp [f]; ring_nf)
  have hgauss : ∫ t : ℝ, f t = Real.sqrt (2 * Real.pi) := by
    have h12 := integral_gaussian (1 / 2 : ℝ)
    have heq : (fun t : ℝ => f t) = (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
      ext t; dsimp [f]; ring_nf
    rw [heq, h12]
    congr 1
    ring
  have hsplit1 :
      ∫ t : ℝ, f t = (∫ t in Set.Iic (3 : ℝ), f t) + (∫ t in Set.Ioi (3 : ℝ), f t) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (3 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf_int.integrableOn hf_int.integrableOn]
  have hsplit2 :
      ∫ t in Set.Iic (3 : ℝ), f t =
        (∫ t in Set.Iic (-3 : ℝ), f t) + (∫ t in Set.Ioc (-3 : ℝ) 3, f t) := by
    have hunion : Set.Iic (-3 : ℝ) ∪ Set.Ioc (-3 : ℝ) 3 = Set.Iic (3 : ℝ) :=
      Set.Iic_union_Ioc_eq_Iic (by norm_num)
    rw [← hunion, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hf_int.integrableOn hf_int.integrableOn]
  have hsymm : ∫ t in Set.Iic (-3 : ℝ), f t = ∫ t in Set.Ioi (3 : ℝ), f t := by
    simpa [f] using integral_comp_neg_Iic (-3 : ℝ) f
  let F : ℝ → ℝ := fun t => -(1 / 3 : ℝ) * Real.exp (-(t ^ 2) / 2)
  let g : ℝ → ℝ := fun t => (t / 3) * Real.exp (-(t ^ 2) / 2)
  have hF_cont : Continuous F := by fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt F (g t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
      have h0 := ((hasDerivAt_pow 2 t).fun_neg).div_const 2
      have hval : -(↑(2 : ℕ) * t ^ (2 - 1)) / (2 : ℝ) = -t := by simp; ring
      rwa [hval] at h0
    have h2 : HasDerivAt F (-(1 / 3 : ℝ) * (Real.exp (-(t ^ 2) / 2) * (-t))) t :=
      (h1.exp).const_mul (-(1 / 3 : ℝ))
    convert h2 using 1
    dsimp [g]
    ring
  have htend : Tendsto F atTop (nhds 0) := by
    have hsq : Tendsto (fun t : ℝ => -(t ^ 2) / 2) atTop atBot := by
      have hp : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hd : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
        hp.atTop_div_const (by norm_num)
      have hfn : (fun t : ℝ => -(t ^ 2) / 2) = fun t => -(t ^ 2 / 2) := by
        ext t; ring
      rw [hfn]
      exact tendsto_neg_atTop_atBot.comp hd
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hsq
    simpa [F] using hexp.const_mul (-(1 / 3 : ℝ))
  have hg_nonneg : ∀ t ∈ Set.Ioi (3 : ℝ), 0 ≤ g t := by
    intro t ht
    dsimp [g]
    have ht' : (0 : ℝ) ≤ t / 3 := by linarith [Set.mem_Ioi.mp ht]
    exact mul_nonneg ht' (Real.exp_nonneg _)
  have hg_int : IntegrableOn g (Set.Ioi 3) :=
    integrableOn_Ioi_deriv_of_nonneg hF_cont.continuousWithinAt
      (fun t _ => hderiv t) hg_nonneg htend
  have hg_eval : ∫ t in Set.Ioi (3 : ℝ), g t = (1 / 3 : ℝ) * Real.exp (-9 / 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hF_cont.continuousWithinAt
      (fun t _ => hderiv t) hg_nonneg htend]
    dsimp [F]
    ring_nf
  have htail : ∫ t in Set.Ioi (3 : ℝ), f t ≤ (1 / 3 : ℝ) * Real.exp (-9 / 2) := by
    rw [← hg_eval]
    refine setIntegral_mono_on hf_int.integrableOn hg_int measurableSet_Ioi fun t ht => ?_
    dsimp [f, g]
    have ht1 : (1 : ℝ) ≤ t / 3 := by linarith [Set.mem_Ioi.mp ht]
    nlinarith [Real.exp_pos (-(t ^ 2) / 2)]
  have hexp_bound : Real.exp (-9 / 2) < 3 / 40 := by
    have h1 : (17 / 8 : ℝ) ≤ Real.exp (9 / 8) := by
      linarith [Real.add_one_le_exp (9 / 8 : ℝ)]
    have h4 : (17 / 8 : ℝ) ^ 4 ≤ Real.exp (9 / 2) := by
      calc (17 / 8 : ℝ) ^ 4 ≤ (Real.exp (9 / 8)) ^ 4 := by gcongr
        _ = Real.exp ((4 : ℕ) * (9 / 8)) := (Real.exp_nat_mul (9 / 8) 4).symm
        _ = Real.exp (9 / 2) := by norm_num
    have hgt : (40 / 3 : ℝ) < Real.exp (9 / 2) := by linarith [show (40 / 3 : ℝ) < (17 / 8) ^ 4 by norm_num]
    rw [show (-9 / 2 : ℝ) = -(9 / 2) by ring, Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hsqrt_gt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]
  have hnom : 39 / 40 < nominalConfidence 3 := by
    have hdef : nominalConfidence 3 =
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Set.Ioc (-3 : ℝ) 3, f t := by
      unfold nominalConfidence
      rw [intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3),
        integral_const_mul]
    rw [hdef]
    have hmid : ∫ t in Set.Ioc (-3 : ℝ) 3, f t =
        Real.sqrt (2 * Real.pi) - 2 * ∫ t in Set.Ioi (3 : ℝ), f t := by
      linarith [hgauss, hsplit1, hsplit2, hsymm]
    rw [hmid, mul_sub, inv_mul_cancel₀ (by linarith)]
    have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith
    have htail_nonneg : 0 ≤ ∫ t in Set.Ioi (3 : ℝ), f t :=
      setIntegral_nonneg measurableSet_Ioi fun t _ => Real.exp_nonneg _
    have hprod : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * ∫ t in Set.Ioi (3 : ℝ), f t) < 1 / 40 := by
      calc (Real.sqrt (2 * Real.pi))⁻¹ * (2 * ∫ t in Set.Ioi (3 : ℝ), f t)
          ≤ (1 / 2 : ℝ) * (2 * ∫ t in Set.Ioi (3 : ℝ), f t) := by
            gcongr
        _ = ∫ t in Set.Ioi (3 : ℝ), f t := by ring
        _ ≤ (1 / 3 : ℝ) * Real.exp (-9 / 2) := htail
        _ < (1 / 3 : ℝ) * (3 / 40) := by gcongr
        _ = 1 / 40 := by norm_num
    linarith
  linarith
