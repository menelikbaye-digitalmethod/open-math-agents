import OMAStatements.S_mo_364225

open Real Filter Polynomial Set Function
open scoped Topology ContDiff

/-! ### Part 1: Question 1 (`√f` is twice differentiable everywhere when `f` is flat at zeroes) -/

private lemma taylor_flat_bound {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {x₀ : ℝ} (hflat : ∀ k : ℕ, iteratedDeriv k f x₀ = 0) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Icc (x₀ - 1) (x₀ + 1), |f z| ≤ M * |z - x₀| ^ (n + 1) := by
  have hc : ContinuousOn (iteratedDeriv (n + 1) f) (Icc (x₀ - 1) (x₀ + 1)) :=
    (hf.continuous_iteratedDeriv (n + 1) (by exact_mod_cast le_top)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  rcases eq_or_ne z x₀ with rfl | hzx
  · have h0 : f z = 0 := by simpa [iteratedDeriv_zero] using hflat 0
    simp [h0]
  · have hsub : uIcc x₀ z ⊆ Icc (x₀ - 1) (x₀ + 1) :=
      uIcc_subset_Icc ⟨by linarith, by linarith⟩ hz
    have hf_on : ContDiffOn ℝ (n + 1) f (uIcc x₀ z) :=
      (hf.of_le (by exact_mod_cast le_top)).contDiffOn
    obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hzx.symm hf_on
    have hT : taylorWithinEval f n (uIcc x₀ z) x₀ z = 0 := by
      rw [taylor_within_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have huniq : UniqueDiffOn ℝ (uIcc x₀ z) := uniqueDiffOn_uIcc hzx.symm
      have hid : iteratedDerivWithin k f (uIcc x₀ z) x₀ = iteratedDeriv k f x₀ :=
        iteratedDerivWithin_eq_iteratedDeriv huniq (hf.contDiffAt.of_le (by exact_mod_cast le_top))
          left_mem_uIcc
      rw [hid, hflat k, smul_zero]
    rw [hT, sub_zero] at hc_eq
    have hc_Icc : c ∈ Icc (x₀ - 1) (x₀ + 1) := hsub (Ioo_subset_Icc_self hc_mem)
    have hMc : |iteratedDeriv (n + 1) f c| ≤ max M 0 :=
      (Real.norm_eq_abs _ ▸ hM c hc_Icc).trans (le_max_left _ _)
    have hfac : (1 : ℝ) ≤ (Nat.factorial (n + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n + 1)
    rw [hc_eq, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    calc |iteratedDeriv (n + 1) f c| * |z - x₀| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)
        ≤ |iteratedDeriv (n + 1) f c| * |z - x₀| ^ (n + 1) :=
          div_le_self (by positivity) hfac
      _ ≤ max M 0 * |z - x₀| ^ (n + 1) := by gcongr

private lemma sqrt_hasDerivAt_of_flat {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hflat : ∀ x, f x = 0 → ∀ k : ℕ, iteratedDeriv k f x = 0)
    (x : ℝ) :
    HasDerivAt (fun t => √(f t))
      (if f x = 0 then 0 else deriv f x / (2 * √(f x))) x := by
  by_cases hx : f x = 0
  · simp only [hx, ↓reduceIte]
    obtain ⟨M, hM, hbd⟩ := taylor_flat_bound hf (hflat x hx) 3
    rw [hasDerivAt_iff_tendsto_slope]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun y : ℝ => √M * |y - x|) (𝓝[≠] x) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ => √M * |y - x|) := by fun_prop
      convert (hc.continuousAt (x := x)).tendsto.mono_left nhdsWithin_le_nhds
      simp
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (by linarith : x - 1 < x)
      (by linarith : x < x + 1)), self_mem_nhdsWithin] with y hy hy_ne
    have hy_sub : y - x ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hy_ne)
    have hfy : √(f y) ≤ √M * |y - x| ^ 2 := by
      have h1 : f y ≤ M * (|y - x| ^ 2) ^ 2 := by
        have hbd' := (le_abs_self (f y)).trans (hbd y hy)
        refine hbd'.trans_eq ?_
        ring
      calc √(f y) ≤ √(M * (|y - x| ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
        _ = √M * |y - x| ^ 2 := by rw [Real.sqrt_mul hM, Real.sqrt_sq (sq_nonneg _)]
    simp only [slope_def_field, hx, Real.sqrt_zero, sub_zero, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (abs_pos.mpr hy_sub)]
    calc √(f y) ≤ √M * |y - x| ^ 2 := hfy
      _ = √M * |y - x| * |y - x| := by ring
  · simp only [hx, ↓reduceIte]
    have hd : HasDerivAt f (deriv f x) x := (hf.differentiable (by simp) x).hasDerivAt
    exact hd.sqrt hx

private lemma part1_twice_diff {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf0 : ∀ x, 0 ≤ f x) (hflat : ∀ x, f x = 0 → ∀ k : ℕ, iteratedDeriv k f x = 0) :
    Differentiable ℝ (fun x => √(f x)) ∧
      ∀ x, DifferentiableAt ℝ (deriv (fun t => √(f t))) x := by
  have hdiff : Differentiable ℝ (fun x => √(f x)) := fun x =>
    (sqrt_hasDerivAt_of_flat hf hflat x).differentiableAt
  refine ⟨hdiff, fun x => ?_⟩
  have hderiv_eq : ∀ t, deriv (fun s => √(f s)) t =
      if f t = 0 then 0 else deriv f t / (2 * √(f t)) := fun t =>
    (sqrt_hasDerivAt_of_flat hf hflat t).deriv
  by_cases hx : f x = 0
  · refine HasDerivAt.differentiableAt (f' := 0) ?_
    rw [hasDerivAt_iff_tendsto_slope]
    obtain ⟨M1, hM1, hbd1⟩ := taylor_flat_bound hf (hflat x hx) 4
    have hf2 : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 f) := by
      refine contDiff_of_differentiable_iteratedDeriv fun m _ => ?_
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
        ← iteratedDeriv_eq_iterate]
      exact hf.differentiable_iteratedDeriv (m + 2)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (m + 2)))
    have hflat2 : ∀ k : ℕ, iteratedDeriv k (iteratedDeriv 2 f) x = 0 := fun k => by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
        ← iteratedDeriv_eq_iterate]
      exact hflat x hx (k + 2)
    obtain ⟨M2, hM2, hbd2⟩ := taylor_flat_bound hf2 hflat2 2
    have hlim : Tendsto (fun y : ℝ => (2 * √M2 + √M1) * √|y - x|) (𝓝[≠] x) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ => (2 * √M2 + √M1) * √|y - x|) := by fun_prop
      convert (hc.continuousAt (x := x)).tendsto.mono_left nhdsWithin_le_nhds
      simp
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
    filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (by linarith : x - 1 / 2 < x)
      (by linarith : x < x + 1 / 2)), self_mem_nhdsWithin] with y hy hy_ne
    have hy_sub : y - x ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hy_ne)
    simp only [slope_def_field, hderiv_eq x, if_pos hx, sub_zero, Real.norm_eq_abs, abs_div,
      div_le_iff₀ (abs_pos.mpr hy_sub), hderiv_eq y]
    by_cases hy0 : f y = 0
    · simp only [hy0, ↓reduceIte, abs_zero]
      positivity
    · simp only [hy0, ↓reduceIte]
      have hfy_pos : 0 < f y := lt_of_le_of_ne (hf0 y) (Ne.symm hy0)
      set r : ℝ := |y - x|
      have hr_pos : 0 < r := abs_pos.mpr hy_sub
      have hr_half : r ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      set K : ℝ := 8 * M2 * r ^ 3
      have hK_nonneg : 0 ≤ K := by positivity
      have hquad : ∀ s : ℝ, |s| ≤ r → 0 ≤ f y + deriv f y * s + K * s ^ 2 / 2 := by
        intro s hs
        rcases eq_or_ne s 0 with rfl | hs0
        · simp [hf0 y]
        · have hne : y ≠ y + s := fun h => hs0 (by linarith)
          have hf_on : ContDiffOn ℝ 2 f (uIcc y (y + s)) :=
            (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffOn
          obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hf_on
          have hT : taylorWithinEval f 1 (uIcc y (y + s)) y (y + s) = f y + deriv f y * s := by
            rw [taylorWithinEval_succ, taylor_within_zero_eval]
            have huniq : UniqueDiffOn ℝ (uIcc y (y + s)) := uniqueDiffOn_uIcc hne
            have hid : iteratedDerivWithin 1 f (uIcc y (y + s)) y = deriv f y := by
              rw [iteratedDerivWithin_one]
              exact (hf.differentiable (by simp) y).derivWithin (huniq y left_mem_uIcc)
            rw [hid]
            ring
          rw [hT] at hc_eq
          have hcu : c ∈ uIcc y (y + s) := Ioo_subset_Icc_self hc_mem
          have hc_dist : |c - y| ≤ r := by
            rcases Set.mem_uIcc.mp hcu with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;>
              exact abs_le.mpr ⟨by linarith [abs_le.mp hs], by linarith [abs_le.mp hs]⟩
          have hcx : |c - x| ≤ 2 * r := (abs_sub_le c y x).trans (by linarith)
          have hc_Icc : c ∈ Icc (x - 1) (x + 1) := by
            obtain ⟨h1, h2⟩ := abs_le.mp (hcx.trans (by linarith [hr_half] : 2 * r ≤ 1))
            exact ⟨by linarith, by linarith⟩
          have hc_bd : |iteratedDeriv 2 f c| ≤ K := by
            calc |iteratedDeriv 2 f c| ≤ M2 * |c - x| ^ 3 := hbd2 c hc_Icc
              _ ≤ M2 * (2 * r) ^ 3 := by gcongr
              _ = K := by ring
          have hrem : |iteratedDeriv 2 f c * s ^ 2 / 2| ≤ K * s ^ 2 / 2 := by
            rw [abs_div, abs_mul, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            gcongr
          have hupp := (abs_le.mp hrem).2
          have hrem_eq : f (y + s) - (f y + deriv f y * s) = iteratedDeriv 2 f c * s ^ 2 / 2 := by
            rw [hc_eq]
            norm_num [Nat.factorial]
          linarith [hf0 (y + s)]
      have hdh_bd : |deriv f y / (2 * √(f y))| ≤ (2 * √M2 + √M1) * r * √r := by
        by_cases hcase : |deriv f y| ≤ r * K
        · by_cases hK0 : K = 0
          · have hd0 : deriv f y = 0 := abs_nonpos_iff.mp (by simpa [hK0] using hcase)
            simp only [hd0, zero_div, abs_zero]
            positivity
          · have hK_pos : 0 < K := lt_of_le_of_ne hK_nonneg (Ne.symm hK0)
            have hs_le : |-deriv f y / K| ≤ r := by
              rw [abs_div, abs_neg, abs_of_pos hK_pos, div_le_iff₀ hK_pos]
              exact hcase
            have hq := hquad (-deriv f y / K) hs_le
            have hq2 : (deriv f y) ^ 2 / (2 * K) ≤ f y := by
              have : f y + deriv f y * (-deriv f y / K) + K * (-deriv f y / K) ^ 2 / 2 =
                  f y - (deriv f y) ^ 2 / (2 * K) := by
                field_simp [hK_pos.ne']
                ring
              linarith
            have hsq_le : (deriv f y / (2 * √(f y))) ^ 2 ≤ (2 * √M2 * r * √r) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt hfy_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
              have hdiv_le : (deriv f y) ^ 2 / (4 * f y) ≤ K / 2 := by
                rw [div_le_div_iff₀ (by positivity) two_pos]
                have := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 2 * K by positivity)
                have h2K : (deriv f y) ^ 2 / (2 * K) * (2 * K) = (deriv f y) ^ 2 :=
                  div_mul_cancel₀ _ (by positivity)
                nlinarith
              refine hdiv_le.trans_eq ?_
              simp only [K, mul_pow, Real.sq_sqrt hM2, Real.sq_sqrt hr_pos.le]
              ring
            have habs_le : |deriv f y / (2 * √(f y))| ≤ 2 * √M2 * r * √r :=
              abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))
            have h1_nonneg : 0 ≤ √M1 * r * √r := by positivity
            linarith
        · push Not at hcase
          let s : ℝ := if 0 ≤ deriv f y then -r else r
          have hs_abs : |s| ≤ r := by
            dsimp only [s]
            split_ifs <;> simp [abs_of_pos hr_pos]
          have hs_prod : deriv f y * s = -r * |deriv f y| := by
            dsimp only [s]
            split_ifs with h
            · rw [abs_of_nonneg h]; ring
            · rw [abs_of_neg (not_le.mp h)]; ring
          have hq := hquad s hs_abs
          have hs_sq : s ^ 2 = r ^ 2 := by
            dsimp only [s]
            split_ifs <;> ring
          rw [hs_prod, hs_sq] at hq
          have hdy_le : |deriv f y| ≤ 2 * f y / r := by
            rw [le_div_iff₀ hr_pos]
            nlinarith [hcase]
          have hy_Icc : y ∈ Icc (x - 1) (x + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hfy_bd : f y ≤ M1 * r ^ 5 := (le_abs_self (f y)).trans (hbd1 y hy_Icc)
          have hsqrt_bd : √(f y) ≤ √M1 * r ^ 2 * √r := by
            have h1 : f y ≤ (√M1 * r ^ 2 * √r) ^ 2 := by
              refine hfy_bd.trans_eq ?_
              rw [mul_pow, mul_pow, Real.sq_sqrt hM1, Real.sq_sqrt hr_pos.le]
              ring
            exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
          have hdh_le : |deriv f y / (2 * √(f y))| ≤ √M1 * r * √r := by
            rw [abs_div, abs_of_pos (by positivity : 0 < 2 * √(f y)),
              div_le_iff₀ (by positivity : 0 < 2 * √(f y))]
            calc |deriv f y| ≤ 2 * f y / r := hdy_le
              _ = 2 * √(f y) * (√(f y) / r) := by
                  rw [mul_div_assoc', mul_assoc 2, Real.mul_self_sqrt hfy_pos.le]
              _ ≤ 2 * √(f y) * (√M1 * r * √r) := by
                  gcongr
                  rw [div_le_iff₀ hr_pos]
                  nlinarith [hsqrt_bd]
              _ = √M1 * r * √r * (2 * √(f y)) := by ring
          have h2_nonneg : 0 ≤ 2 * √M2 * r * √r := by positivity
          linarith
      calc |deriv f y / (2 * √(f y))| ≤ (2 * √M2 + √M1) * r * √r := hdh_bd
        _ = (2 * √M2 + √M1) * √r * r := by ring
  · have hcont : Continuous f := hf.continuous
    have hev : ∀ᶠ t in 𝓝 x, f t ≠ 0 := hcont.continuousAt.eventually_ne hx
    have heq : (fun t => deriv (fun s => √(f s)) t) =ᶠ[𝓝 x]
        fun t => deriv f t / (2 * √(f t)) := by
      filter_upwards [hev] with t ht
      rw [hderiv_eq t, if_neg ht]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    have hpos : 0 < f x := lt_of_le_of_ne (hf0 x) (Ne.symm hx)
    have hd1 : DifferentiableAt ℝ (deriv f) x := by
      rw [← iteratedDeriv_one]
      exact (hf.differentiable_iteratedDeriv 1 (by simp)) x
    have hd2 : DifferentiableAt ℝ (fun t => 2 * √(f t)) x :=
      ((hf.differentiable (by simp) x).sqrt hx).const_mul 2
    exact hd1.div hd2 (by positivity)

/-! ### Part 2: Question 2 (No `C^2` real square root for `sin(1/t)^2 * exp(-1/t) + exp(-2/t)`) -/

private noncomputable def phi (p q : ℝ[X]) (x : ℝ) : ℝ :=
  (p.eval x⁻¹ * Real.sin x⁻¹ + q.eval x⁻¹ * Real.cos x⁻¹) * expNegInvGlue (2 * x)

private lemma phi_zero_of_nonpos (p q : ℝ[X]) {x : ℝ} (hx : x ≤ 0) : phi p q x = 0 := by
  simp [phi, expNegInvGlue.zero_of_nonpos (by linarith : 2 * x ≤ 0)]

private lemma tendsto_poly_inv_mul_glue2 (r : ℝ[X]) :
    Tendsto (fun x : ℝ => r.eval x⁻¹ * expNegInvGlue (2 * x)) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => (r.comp (2 * X)).eval y⁻¹ * expNegInvGlue y) (𝓝 0) (𝓝 0) :=
    expNegInvGlue.tendsto_polynomial_inv_mul_zero (r.comp (2 * X))
  have h2 : Tendsto (fun x : ℝ => 2 * x) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => 2 * x) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  refine (h1.comp h2).congr fun x => ?_
  simp only [Function.comp_apply, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [expNegInvGlue.zero]
  · congr 2
    field_simp [hx]

private lemma tendsto_phi_zero (p q : ℝ[X]) : Tendsto (phi p q) (𝓝 0) (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ =>
      |p.eval x⁻¹ * expNegInvGlue (2 * x)| +
        |q.eval x⁻¹ * expNegInvGlue (2 * x)|) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_poly_inv_mul_glue2 p).abs.add (tendsto_poly_inv_mul_glue2 q).abs
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun x => ?_) hlim)
  rw [Real.norm_eq_abs, sub_zero]
  have hg := expNegInvGlue.nonneg (2 * x)
  calc |phi p q x|
      = |p.eval x⁻¹ * Real.sin x⁻¹ * expNegInvGlue (2 * x) +
          q.eval x⁻¹ * Real.cos x⁻¹ * expNegInvGlue (2 * x)| := by
          simp only [phi]; ring_nf
    _ ≤ |p.eval x⁻¹ * Real.sin x⁻¹ * expNegInvGlue (2 * x)| +
          |q.eval x⁻¹ * Real.cos x⁻¹ * expNegInvGlue (2 * x)| := abs_add_le _ _
    _ = |p.eval x⁻¹ * expNegInvGlue (2 * x)| * |Real.sin x⁻¹| +
          |q.eval x⁻¹ * expNegInvGlue (2 * x)| * |Real.cos x⁻¹| := by
          simp only [abs_mul]; ring
    _ ≤ |p.eval x⁻¹ * expNegInvGlue (2 * x)| * 1 +
          |q.eval x⁻¹ * expNegInvGlue (2 * x)| * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
    _ = _ := by ring

private lemma hasDerivAt_phi (p q : ℝ[X]) (x : ℝ) :
    HasDerivAt (phi p q)
      (phi (X ^ 2 * (C (1 / 2) * p - derivative p + q))
           (X ^ 2 * (C (1 / 2) * q - derivative q - p)) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [phi_zero_of_nonpos _ _ hx.le]
    refine (hasDerivAt_const x 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    exact phi_zero_of_nonpos _ _ hy.le
  · rw [phi_zero_of_nonpos _ _ le_rfl, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_phi_zero (X * p) (X * q)).mono_left inf_le_left).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := Set.mem_compl_singleton_iff.mp hy
    simp only [slope_def_field, sub_zero, phi, Polynomial.eval_mul, Polynomial.eval_X,
      mul_zero, expNegInvGlue.zero]
    field_simp [hy0]
  · have hp : HasDerivAt (fun y => p.eval y⁻¹) (-(x ^ 2)⁻¹ * (derivative p).eval x⁻¹) x :=
      ((p.hasDerivAt x⁻¹).comp x (hasDerivAt_inv hx.ne')).congr_deriv (by ring)
    have hsin : HasDerivAt (fun y => Real.sin y⁻¹) (-(x ^ 2)⁻¹ * Real.cos x⁻¹) x :=
      ((Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx.ne')).congr_deriv (by ring)
    have hcos : HasDerivAt (fun y => Real.cos y⁻¹) ((x ^ 2)⁻¹ * Real.sin x⁻¹) x :=
      ((Real.hasDerivAt_cos x⁻¹).comp x (hasDerivAt_inv hx.ne')).congr_deriv (by ring)
    have hq : HasDerivAt (fun y => q.eval y⁻¹) (-(x ^ 2)⁻¹ * (derivative q).eval x⁻¹) x :=
      ((q.hasDerivAt x⁻¹).comp x (hasDerivAt_inv hx.ne')).congr_deriv (by ring)
    have hexp : HasDerivAt (fun y => Real.exp (-(2 * y)⁻¹))
        ((2 * x ^ 2)⁻¹ * Real.exp (-(2 * x)⁻¹)) x := by
      have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have hd_inv : HasDerivAt (fun y => -(2 * y)⁻¹) (2 * x ^ 2)⁻¹ x :=
        (((hasDerivAt_inv (by positivity : 2 * x ≠ 0)).comp x h2).neg).congr_deriv
          (by field_simp [hx.ne'])
      exact ((Real.hasDerivAt_exp _).comp x hd_inv).congr_deriv (by ring)
    have hcomb := (((hp.fun_mul hsin).add (hq.fun_mul hcos)).fun_mul hexp)
    refine (hcomb.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hx] with y hy
      have hy2 : ¬ 2 * y ≤ 0 := by linarith
      simp [phi, expNegInvGlue, hy2]
    · have hx2 : ¬ 2 * x ≤ 0 := by linarith
      simp only [phi, expNegInvGlue, hx2, ↓reduceIte, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_C, Pi.add_apply]
      field_simp [hx.ne']
      ring

private lemma contDiff_phi (p q : ℝ[X]) : ContDiff ℝ (⊤ : ℕ∞) (phi p q) := by
  refine contDiff_infty.2 fun m => ?_
  induction m generalizing p q with
  | zero =>
    exact contDiff_zero.2 <| continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_phi p q x).continuousAt
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (hasDerivAt_phi p q x).differentiableAt,
      by simp, ?_⟩
    have hd : deriv (phi p q) =
        phi (X ^ 2 * (C (1 / 2) * p - derivative p + q))
            (X ^ 2 * (C (1 / 2) * q - derivative q - p)) := by
      ext x
      exact (hasDerivAt_phi p q x).deriv
    rw [hd]
    exact ihm _ _

private lemma part2_no_c2_root :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x = 0 → ∀ k : ℕ, iteratedDeriv k f x = 0) ∧
      ¬ ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ ∀ x, f x = g x ^ 2 := by
  let u : ℝ → ℝ := phi 1 0
  let v : ℝ → ℝ := fun x => expNegInvGlue (x / 2)
  let f : ℝ → ℝ := fun x => u x ^ 2 + v x
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_phi 1 0
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v :=
    expNegInvGlue.contDiff.comp (contDiff_id.div_const 2)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := (hu_cd.pow 2).add hv_cd
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => add_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
  have hf_flat : ∀ x, f x = 0 → ∀ k : ℕ, iteratedDeriv k f x = 0 := by
    intro x hx k
    have hv0 : v x = 0 := le_antisymm (by linarith [sq_nonneg (u x)]) (expNegInvGlue.nonneg _)
    have hx_le : x ≤ 0 := by
      have : x / 2 ≤ 0 := expNegInvGlue.zero_iff_nonpos.mp hv0
      linarith
    have hzero_on : ∀ y < 0, iteratedDeriv k f y = 0 := by
      intro y hy
      have hev : f =ᶠ[𝓝 y] 0 := by
        filter_upwards [gt_mem_nhds hy] with z hz
        have hz2 : z / 2 ≤ 0 := by linarith
        simp [f, u, phi_zero_of_nonpos _ _ hz.le, v, expNegInvGlue.zero_of_nonpos hz2]
      rw [hev.iteratedDeriv_eq]
      simp
    rcases lt_or_eq_of_le hx_le with hlt | rfl
    · exact hzero_on x hlt
    · have hc : Continuous (iteratedDeriv k f) :=
        hf_cd.continuous_iteratedDeriv k (by exact_mod_cast le_top)
      have hlim1 : Tendsto (iteratedDeriv k f) (𝓝[<] 0) (𝓝 (iteratedDeriv k f 0)) :=
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto (iteratedDeriv k f) (𝓝[<] 0) (𝓝 0) :=
        tendsto_const_nhds.congr'
          (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hzero_on y hy).symm)
      exact tendsto_nhds_unique hlim1 hlim2
  refine ⟨f, hf_cd, hf_nonneg, hf_flat, ?_⟩
  rintro ⟨g, hg_cd, hg2⟩
  have hcont_g2 : ContinuousOn (iteratedDeriv 2 g) (Icc 0 1) :=
    (hg_cd.continuous_iteratedDeriv 2 (by norm_num)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_g2
  obtain ⟨k, hk⟩ := exists_nat_gt (|M| + 1)
  let t : ℝ := ((k + 1 : ℝ) * Real.pi)⁻¹
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have ht_pos : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    nlinarith [show (1 : ℝ) ≤ (k + 1 : ℝ) by norm_cast; omega]
  have ht_inv_gt : 3 < t⁻¹ := by
    rw [inv_inv]
    nlinarith [show (1 : ℝ) ≤ (k + 1 : ℝ) by norm_cast; omega]
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_le1⟩
  have hg2_bd : |iteratedDeriv 2 g t| ≤ |M| := by
    have := hM t ht_Icc
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self M)
  have hg_d1 : Differentiable ℝ g := hg_cd.differentiable (by norm_num)
  have hg_d2 : Differentiable ℝ (deriv g) := by
    rw [← iteratedDeriv_one]
    exact hg_cd.differentiable_iteratedDeriv 1 (by norm_num)
  have hf_eq_g2 : f = fun x => g x ^ 2 := funext hg2
  have hderiv_fg : ∀ x, deriv f x = 2 * g x * deriv g x := fun x => by
    rw [hf_eq_g2]
    have hd := (hg_d1 x).hasDerivAt.fun_pow 2
    simpa [mul_assoc] using hd.deriv
  have hderiv2_fg : ∀ x, iteratedDeriv 2 f x =
      2 * (deriv g x) ^ 2 + 2 * g x * iteratedDeriv 2 g x := fun x => by
    have heq : deriv f = fun y => 2 * g y * deriv g y := funext hderiv_fg
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq]
    have hd1 : HasDerivAt (fun y => 2 * g y) (2 * deriv g x) x :=
      ((hg_d1 x).hasDerivAt.const_mul 2)
    have hd2 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hg_d2 x).hasDerivAt
    have hprod := hd1.fun_mul hd2
    convert hprod.deriv using 1
    ring
  have hu_d1 : Differentiable ℝ u := hu_cd.differentiable (by simp)
  have hu_d2 : Differentiable ℝ (deriv u) := by
    rw [← iteratedDeriv_one]
    exact hu_cd.differentiable_iteratedDeriv 1 (by simp)
  have hv_d1 : Differentiable ℝ v := hv_cd.differentiable (by simp)
  have hv_d2 : Differentiable ℝ (deriv v) := by
    rw [← iteratedDeriv_one]
    exact hv_cd.differentiable_iteratedDeriv 1 (by simp)
  have hderiv_f_uv : ∀ x, deriv f x = 2 * u x * deriv u x + deriv v x := fun x => by
    have hd := ((hu_d1 x).hasDerivAt.fun_pow 2).fun_add (hv_d1 x).hasDerivAt
    simpa [f, mul_assoc] using hd.deriv
  have hderiv2_f_uv : ∀ x, iteratedDeriv 2 f x =
      2 * (deriv u x) ^ 2 + 2 * u x * iteratedDeriv 2 u x + iteratedDeriv 2 v x := fun x => by
    have heq : deriv f = fun y => 2 * u y * deriv u y + deriv v y := funext hderiv_f_uv
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq]
    have hd1 := ((hu_d1 x).hasDerivAt.const_mul 2).fun_mul (by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hu_d2 x).hasDerivAt :
      HasDerivAt (deriv u) (iteratedDeriv 2 u x) x)
    have hd2 : HasDerivAt (deriv v) (iteratedDeriv 2 v x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hv_d2 x).hasDerivAt
    convert (hd1.fun_add hd2).deriv using 1
    ring
  have hsin_t : Real.sin t⁻¹ = 0 := by
    rw [inv_inv]
    exact_mod_cast Real.sin_nat_mul_pi (k + 1)
  have hcos_t_sq : (Real.cos t⁻¹) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq t⁻¹
    rw [hsin_t] at this
    linarith
  have hut : u t = 0 := by simp [u, phi, hsin_t]
  have h2t_nle : ¬ 2 * t ≤ 0 := by linarith
  have hvt : v t = Real.exp (-2 * t⁻¹) := by
    have ht2_nle : ¬ t / 2 ≤ 0 := by linarith
    simp only [v, expNegInvGlue, ht2_nle, ↓reduceIte]
    rw [inv_div]
    congr 1; ring
  have hudt : deriv u t = -(t⁻¹ ^ 2) * Real.cos t⁻¹ * Real.exp (-(2 * t)⁻¹) := by
    have hdu := (hasDerivAt_phi 1 0 t).deriv
    rw [hdu]
    simp only [phi, expNegInvGlue, h2t_nle, ↓reduceIte, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero, derivative_one,
      derivative_zero, hsin_t]
    ring
  have hudt_sq : 2 * (deriv u t) ^ 2 = 2 * t⁻¹ ^ 4 * Real.exp (-t⁻¹) := by
    rw [hudt, mul_pow, mul_pow, hcos_t_sq, mul_one]
    have hexp_sq : (Real.exp (-(2 * t)⁻¹)) ^ 2 = Real.exp (-t⁻¹) := by
      rw [sq, ← Real.exp_add]
      congr 1; field_simp [ht_pos.ne']; ring
    rw [hexp_sq]
    ring
  have hv_d1_ev : deriv v =ᶠ[𝓝 t] fun y => 2 * y⁻¹ ^ 2 * Real.exp (-2 * y⁻¹) := by
    filter_upwards [lt_mem_nhds ht_pos] with y hy
    have hd : HasDerivAt (fun z => Real.exp (-2 * z⁻¹)) (2 * y⁻¹ ^ 2 * Real.exp (-2 * y⁻¹)) y := by
      have harg : HasDerivAt (fun z => -2 * z⁻¹) (2 * y⁻¹ ^ 2) y :=
        ((hasDerivAt_inv hy.ne').const_mul (-2)).congr_deriv (by rw [← inv_pow]; ring)
      exact (Real.hasDerivAt_exp _).comp y harg |>.congr_deriv (by ring)
    have hev_y : v =ᶠ[𝓝 y] fun z => Real.exp (-2 * z⁻¹) := by
      filter_upwards [lt_mem_nhds hy] with z hz
      have hz2 : ¬ z / 2 ≤ 0 := by linarith
      simp only [v, expNegInvGlue, hz2, ↓reduceIte]
      rw [inv_div]
      congr 1; ring
    exact (hd.congr_of_eventuallyEq hev_y).deriv
  have hvdt : deriv v t = 2 * t⁻¹ ^ 2 * Real.exp (-2 * t⁻¹) :=
    hv_d1_ev.eq_of_nhds
  have hvddt : iteratedDeriv 2 v t = (4 * t⁻¹ ^ 4 - 4 * t⁻¹ ^ 3) * Real.exp (-2 * t⁻¹) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : HasDerivAt (fun y => 2 * y⁻¹ ^ 2 * Real.exp (-2 * y⁻¹))
        ((4 * t⁻¹ ^ 4 - 4 * t⁻¹ ^ 3) * Real.exp (-2 * t⁻¹)) t := by
      have h1 : HasDerivAt (fun y => 2 * y⁻¹ ^ 2) (-4 * t⁻¹ ^ 3) t := by
        have hinv := (hasDerivAt_inv ht_pos.ne').fun_pow 2
        exact (hinv.const_mul 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y => Real.exp (-2 * y⁻¹)) (2 * t⁻¹ ^ 2 * Real.exp (-2 * t⁻¹)) t := by
        have harg : HasDerivAt (fun z => -2 * z⁻¹) (2 * t⁻¹ ^ 2) t :=
          ((hasDerivAt_inv ht_pos.ne').const_mul (-2)).congr_deriv (by rw [← inv_pow]; ring)
        exact ((Real.hasDerivAt_exp _).comp t harg).congr_deriv (by ring)
      exact (h1.fun_mul h2).congr_deriv (by ring)
    exact (hd.congr_of_eventuallyEq hv_d1_ev).deriv
  have hgt_sq : g t ^ 2 = Real.exp (-2 * t⁻¹) := by
    rw [← hg2 t]
    simp only [f, hut, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, hvt]
  have hgt_abs : |g t| = Real.exp (-t⁻¹) := by
    have hsq : g t ^ 2 = (Real.exp (-t⁻¹)) ^ 2 := by
      rw [hgt_sq, sq, ← Real.exp_add]
      congr 1; ring
    have := congr_arg Real.sqrt hsq
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.exp_pos _).le] using this
  have hgt_ne : g t ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hgt_abs
    exact (Real.exp_pos _).ne hgt_abs
  have hgdt_sq : 2 * (deriv g t) ^ 2 = 2 * t⁻¹ ^ 4 * Real.exp (-2 * t⁻¹) := by
    have h1 := hderiv_fg t
    rw [hderiv_f_uv t, hut, mul_zero, zero_mul, zero_add, hvdt] at h1
    have hsq : (2 * g t * deriv g t) ^ 2 = (2 * t⁻¹ ^ 2 * Real.exp (-2 * t⁻¹)) ^ 2 := by rw [h1]
    have hgt_sq_pos : 0 < g t ^ 2 := sq_pos_of_ne_zero hgt_ne
    nlinarith [hgt_sq]
  have hcomb : 2 * g t * iteratedDeriv 2 g t =
      2 * t⁻¹ ^ 4 * Real.exp (-t⁻¹) + (2 * t⁻¹ ^ 4 - 4 * t⁻¹ ^ 3) * Real.exp (-2 * t⁻¹) := by
    have h1 := hderiv2_fg t
    rw [hderiv2_f_uv t, hut, mul_zero, zero_mul, add_zero, hudt_sq, hvddt] at h1
    linarith [hgdt_sq]
  have hextra_pos : 0 < (2 * t⁻¹ ^ 4 - 4 * t⁻¹ ^ 3) * Real.exp (-2 * t⁻¹) := by
    have hpoly : 0 < 2 * t⁻¹ ^ 4 - 4 * t⁻¹ ^ 3 := by
      rw [show 2 * t⁻¹ ^ 4 - 4 * t⁻¹ ^ 3 = 2 * t⁻¹ ^ 3 * (t⁻¹ - 2) by ring]
      exact mul_pos (by positivity) (by linarith [ht_inv_gt])
    exact mul_pos hpoly (Real.exp_pos _)
  have h_lower : t⁻¹ ^ 4 ≤ |iteratedDeriv 2 g t| := by
    have h2 : 2 * t⁻¹ ^ 4 * Real.exp (-t⁻¹) ≤ |2 * g t * iteratedDeriv 2 g t| := by
      have hlt : 2 * t⁻¹ ^ 4 * Real.exp (-t⁻¹) < 2 * g t * iteratedDeriv 2 g t := by linarith
      exact hlt.le.trans (le_abs_self _)
    rw [abs_mul, abs_mul, abs_of_pos two_pos, hgt_abs] at h2
    have hepos : 0 < 2 * Real.exp (-t⁻¹) := by positivity
    have h2' : (2 * Real.exp (-t⁻¹)) * t⁻¹ ^ 4 ≤ (2 * Real.exp (-t⁻¹)) * |iteratedDeriv 2 g t| := by
      linarith [show (2 * Real.exp (-t⁻¹)) * t⁻¹ ^ 4 = 2 * t⁻¹ ^ 4 * Real.exp (-t⁻¹) by ring,
        show (2 * Real.exp (-t⁻¹)) * |iteratedDeriv 2 g t| = 2 * Real.exp (-t⁻¹) * |iteratedDeriv 2 g t| by ring]
    exact (mul_le_mul_iff_right₀ hepos).mp h2'
  have h_tinv : ((k + 1 : ℝ) * Real.pi) ^ 4 ≤ |iteratedDeriv 2 g t| := by
    simpa [t] using h_lower
  have h_big : |M| + 1 < ((k + 1 : ℝ) * Real.pi) ^ 4 := by
    have hk1 : (k : ℝ) ≤ (k + 1 : ℝ) := by linarith
    have hp1 : (1 : ℝ) ≤ Real.pi := by linarith [hpi3]
    have h2 : (k : ℝ) ≤ (k + 1 : ℝ) * Real.pi := by
      simpa using mul_le_mul hk1 hp1 (by norm_num) (by positivity)
    have hp : (1 : ℝ) ≤ (k + 1 : ℝ) * Real.pi := by
      have hk_pos : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
      simpa using mul_le_mul hk_pos hp1 (by norm_num) (by positivity)
    have hp4 : (k + 1 : ℝ) * Real.pi ≤ ((k + 1 : ℝ) * Real.pi) ^ 4 :=
      le_self_pow₀ hp (by norm_num : 4 ≠ 0)
    exact (hk.trans_le h2).trans_le hp4
  linarith [h_big, h_tinv, hg2_bd]

theorem OMA.solution : type_of% @OMA.S_mo_364225.main :=
  ⟨fun _ hf hf0 hflat => part1_twice_diff hf hf0 hflat, part2_no_c2_root⟩
