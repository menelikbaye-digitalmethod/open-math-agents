import OMAStatements.S_mo_408196

open MeasureTheory ProbabilityTheory OMA.S_mo_408196

private noncomputable def rankOne {d : ℕ} (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => u i * u j

private lemma rankOne_sq {d : ℕ} (u : Fin d → ℝ) :
    rankOne u ^ 2 = (∑ k, u k ^ 2) • rankOne u := by
  ext i j
  simp only [sq, rankOne, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    ∑ k, u i * u k * (u k * u j)
      = ∑ k, u k * u k * (u i * u j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = (∑ k, u k * u k) * (u i * u j) := (Finset.sum_mul _ _ _).symm

private lemma rankOne_pow_succ {d : ℕ} (u : Fin d → ℝ) (n : ℕ) :
    rankOne u ^ (n + 1) = (∑ k, u k ^ 2) ^ n • rankOne u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, ← sq, rankOne_sq, smul_smul, ← pow_succ]

private lemma exp_rankOne {d : ℕ} (t : ℝ) (u : Fin d → ℝ) :
    NormedSpace.exp (t • rankOne u) =
      1 + ((Real.exp (t * ∑ k, u k ^ 2) - 1) / (∑ k, u k ^ 2)) • rankOne u := by
  set r : ℝ := ∑ k, u k ^ 2
  by_cases hr : r = 0
  · have hu : ∀ k, u k = 0 := by
      have hsq : ∀ k ∈ Finset.univ, u k ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (u k)).mp hr
      intro k
      exact sq_eq_zero_iff.mp (hsq k (Finset.mem_univ k))
    have hM : rankOne u = 0 := by
      ext i j
      simp [rankOne, hu i]
    simp [hM]
  · let f : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n => ((n.factorial : ℝ)⁻¹) • (t • rankOne u) ^ n
    have hsucc : ∀ k : ℕ,
        f (k + 1) = (((t * r) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (1 / r)) • rankOne u := by
      intro k
      have hpow_r : rankOne u ^ (k + 1) = r ^ k • rankOne u := rankOne_pow_succ u k
      simp only [f, smul_pow, hpow_r, smul_smul]
      congr 1
      rw [mul_pow]
      field_simp [hr]
      ring
    have hs_exp : Summable (fun n : ℕ => (t * r) ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial (t * r)
    have h_exp_tsum :
        ∑' k : ℕ, (t * r) ^ (k + 1) / ((k + 1).factorial : ℝ) = Real.exp (t * r) - 1 := by
      have h1 : Real.exp (t * r) = ∑' n : ℕ, (t * r) ^ n / (n.factorial : ℝ) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
        simp [div_eq_inv_mul]
      rw [h1, hs_exp.tsum_eq_zero_add]
      simp
    have hsum_entry : ∀ i j : Fin d, Summable (fun n : ℕ => f n i j) := by
      intro i j
      rw [← summable_nat_add_iff 1]
      have hfun : (fun k : ℕ => f (k + 1) i j) =
          fun k : ℕ => ((t * r) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (u i * u j / r) := by
        ext k
        rw [hsucc k]
        simp only [Matrix.smul_apply, smul_eq_mul, rankOne, Matrix.of_apply]
        ring
      rw [hfun]
      exact ((summable_nat_add_iff 1).2 hs_exp).mul_right (u i * u j / r)
    let f' : ℕ → Fin d → Fin d → ℝ := fun n i j => f n i j
    have hs' : Summable f' := Pi.summable.2 fun i => Pi.summable.2 fun j => hsum_entry i j
    rw [NormedSpace.exp_eq_tsum ℝ]
    change (∑' n : ℕ, f' n) = _
    ext i j
    have h1 := tsum_apply hs' (x := i)
    have h2 := tsum_apply (Pi.summable.2 fun j => hsum_entry i j) (x := j)
    have hsum_ij : (∑' n : ℕ, f' n) i j = ∑' n : ℕ, f n i j := by
      rw [h1]
      exact h2
    rw [hsum_ij, (hsum_entry i j).tsum_eq_zero_add]
    have hf0 : f 0 i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by simp [f]
    have htail : (∑' k : ℕ, f (k + 1) i j) =
        ((Real.exp (t * r) - 1) / r) * (u i * u j) := by
      have hfun : (fun k : ℕ => f (k + 1) i j) =
          fun k : ℕ => ((t * r) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (u i * u j / r) := by
        ext k
        rw [hsucc k]
        simp only [Matrix.smul_apply, smul_eq_mul, rankOne, Matrix.of_apply]
        ring
      rw [hfun, tsum_mul_right, h_exp_tsum]
      ring
    rw [hf0, htail]
    simp [rankOne, r]

private lemma exp_smul_one {d : ℕ} (a : ℝ) :
    NormedSpace.exp (a • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      Real.exp a • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h1 : a • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun _ => a) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [h1, Matrix.exp_diagonal]
  have hs : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (fun _ : Fin d => a) ^ n) :=
    Pi.summable.2 fun _ => by simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial a
  have h2 : NormedSpace.exp (fun _ : Fin d => a) = fun _ => Real.exp a := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
    ext i
    dsimp only
    rw [tsum_apply hs]
    simp
  rw [h2]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply]

private lemma gaussian_exp_sq_integrable_and_integral
    {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : t < 1 / (2 * σ ^ 2)) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ∧
    ∫ x : ℝ, Real.exp (t * x ^ 2) ∂(gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
      (1 - 2 * σ ^ 2 * t) ^ (-(1 : ℝ) / 2) := by
  set v₀ : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith [sq_pos_of_pos hσ]
  have h1_pos : 0 < 1 - 2 * σ ^ 2 * t := by
    have h2σ : 0 < 2 * σ ^ 2 := by positivity
    have := (lt_div_iff₀ h2σ).1 ht
    linarith
  set b : ℝ := (1 - 2 * σ ^ 2 * t) / (2 * σ ^ 2)
  have hb : 0 < b := by positivity
  have h_eq : (fun x : ℝ => Real.exp (t * x ^ 2) * gaussianPDFReal 0 v₀ x) =
      fun x : ℝ => (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-b * x ^ 2) := by
    ext x
    simp only [gaussianPDFReal, sub_zero]
    have hv₀_val : (v₀ : ℝ) = σ ^ 2 := rfl
    rw [hv₀_val, mul_comm (Real.exp (t * x ^ 2)), mul_assoc, ← Real.exp_add]
    congr 2
    simp only [b]
    field_simp
    ring
  have hint_vol : Integrable (fun x : ℝ => Real.exp (t * x ^ 2) * gaussianPDFReal 0 v₀ x) := by
    rw [h_eq]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  have hint : Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal 0 v₀) := by
    rw [gaussianReal_of_var_ne_zero 0 hv₀,
      integrable_withDensity_iff (measurable_gaussianPDF 0 v₀)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simpa [toReal_gaussianPDF] using hint_vol
  refine ⟨hint, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul hv₀]
  simp_rw [smul_eq_mul, mul_comm (gaussianPDFReal 0 v₀ _)]
  rw [h_eq, integral_const_mul, integral_gaussian b]
  have hsqrt : (√(2 * Real.pi * σ ^ 2))⁻¹ * √(Real.pi / b) = (√(1 - 2 * σ ^ 2 * t))⁻¹ := by
    have hb_eq : Real.pi / b = (2 * Real.pi * σ ^ 2) / (1 - 2 * σ ^ 2 * t) := by
      simp only [b]
      field_simp
    rw [hb_eq, Real.sqrt_div (by positivity), ← mul_div_assoc,
      inv_mul_cancel₀ (by positivity), one_div]
  rw [hsqrt, Real.sqrt_eq_rpow, ← Real.rpow_neg h1_pos.le]
  ring_nf

private lemma bound_rankOne_exp_entry {d : ℕ} (t : ℝ) (u : Fin d → ℝ) (i j : Fin d) :
    ‖((Real.exp (t * ∑ k, u k ^ 2) - 1) / (∑ k, u k ^ 2)) * (u i * u j)‖ ≤
      Real.exp (max t 0 * ∑ k, u k ^ 2) + 1 := by
  set r : ℝ := ∑ k, u k ^ 2
  have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun k _ => sq_nonneg (u k)
  by_cases hr : r = 0
  · have hu : ∀ k, u k = 0 := by
      have hsq : ∀ k ∈ Finset.univ, u k ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (u k)).mp hr
      intro k
      exact sq_eq_zero_iff.mp (hsq k (Finset.mem_univ k))
    simp [r, hr, hu i]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr)
    have hui : u i ^ 2 ≤ r := Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i)
    have huj : u j ^ 2 ≤ r := Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ j)
    have huv : |u i * u j| ≤ r := by
      have h2 : (u i * u j) ^ 2 ≤ r ^ 2 := by
        calc (u i * u j) ^ 2 = u i ^ 2 * u j ^ 2 := by ring
          _ ≤ r * r := mul_le_mul hui huj (sq_nonneg _) hr_nonneg
          _ = r ^ 2 := by ring
      have := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_nonneg] at this
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hr_pos]
    calc
      |Real.exp (t * r) - 1| / r * |u i * u j|
        ≤ |Real.exp (t * r) - 1| / r * r :=
          mul_le_mul_of_nonneg_left huv (div_nonneg (abs_nonneg _) hr_pos.le)
      _ = |Real.exp (t * r) - 1| := div_mul_cancel₀ _ hr
      _ ≤ |Real.exp (t * r)| + |(1 : ℝ)| := abs_sub _ _
      _ = Real.exp (t * r) + 1 := by rw [abs_of_pos (Real.exp_pos _), abs_one]
      _ ≤ Real.exp (max t 0 * r) + 1 := by
          gcongr
          exact le_max_left t 0

private lemma measurePreserving_flip {d : ℕ} (v₀ : NNReal) (i : Fin d) :
    MeasurePreserving (fun x : Fin d → ℝ => Function.update x i (-x i))
      (Measure.pi fun _ => gaussianReal 0 v₀)
      (Measure.pi fun _ => gaussianReal 0 v₀) := by
  refine ⟨?_, ?_⟩
  · refine measurable_pi_lambda _ fun k => ?_
    by_cases hk : k = i
    · subst hk; simp [Function.update_self]; fun_prop
    · simp [Function.update_of_ne hk]; fun_prop
  · refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply]
    · set s' : Fin d → Set ℝ := Function.update s i ((- ·) ⁻¹' s i)
      have hpre : (fun x : Fin d → ℝ => Function.update x i (-x i)) ⁻¹' Set.univ.pi s =
          Set.univ.pi s' := by
        ext x
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, s']
        constructor
        · intro hx k
          by_cases hk : k = i
          · subst hk; simpa [Function.update_self] using hx k
          · simpa [Function.update_of_ne hk] using hx k
        · intro hx k
          by_cases hk : k = i
          · subst hk; simpa [Function.update_self] using hx k
          · simpa [Function.update_of_ne hk] using hx k
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · subst hk
        simp only [s', Function.update_self]
        have hneg : (gaussianReal 0 v₀).map (- ·) = gaussianReal 0 v₀ := by
          simpa using gaussianReal_map_neg (μ := 0) (v := v₀)
        conv_rhs => rw [← hneg]
        rw [Measure.map_apply measurable_neg (hs k)]
      · simp [s', Function.update_of_ne hk]
    · refine measurable_pi_lambda _ fun k => ?_
      by_cases hk : k = i
      · subst hk; simp [Function.update_self]; fun_prop
      · simp [Function.update_of_ne hk]; fun_prop
    · exact MeasurableSet.univ_pi hs

private def flipMeasEquiv {d : ℕ} (i : Fin d) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) where
  toFun x := Function.update x i (-x i)
  invFun x := Function.update x i (-x i)
  left_inv x := by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  right_inv x := by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  measurable_toFun := (measurePreserving_flip 0 i).measurable
  measurable_invFun := (measurePreserving_flip 0 i).measurable

theorem OMA.solution : type_of% @OMA.S_mo_408196.main := by
  intro d hd σ hσ Ω mΩ P hP v hv_ind hv_law t ht
  dsimp only
  let v₀ : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ => gaussianReal 0 v₀
  have : ∀ _ : Fin d, SigmaFinite (gaussianReal 0 v₀) := fun _ => inferInstance
  have hpi : HasLaw (fun ω i => v i ω) μ P :=
    iIndepFun.hasLaw_pi hv_law hv_ind
  let g : (Fin d → ℝ) → ℝ :=
    fun x => (Real.exp (t * ∑ k, x k ^ 2) - 1) / (∑ k, x k ^ 2)
  have hg_meas : Measurable g := by fun_prop
  have hmax_lt : max t 0 < 1 / (2 * σ ^ 2) := by
    refine max_lt ht ?_
    positivity
  have h_1d_max := gaussian_exp_sq_integrable_and_integral hσ hmax_lt
  have h_1d_t := gaussian_exp_sq_integrable_and_integral hσ ht
  have hint_exp_max : Integrable (fun x : Fin d → ℝ => Real.exp (max t 0 * ∑ k, x k ^ 2)) μ := by
    have hprod : (fun x : Fin d → ℝ => Real.exp (max t 0 * ∑ k, x k ^ 2)) =
        fun x : Fin d → ℝ => ∏ k : Fin d, Real.exp (max t 0 * x k ^ 2) := by
      ext x
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hprod]
    exact Integrable.fintype_prod (μ := fun _ : Fin d => gaussianReal 0 v₀) fun _ => h_1d_max.1
  have hint_g_entry : ∀ i j : Fin d,
      Integrable (fun x : Fin d → ℝ => g x * (x i * x j)) μ := by
    intro i j
    refine Integrable.mono' (hint_exp_max.add (integrable_const 1)) ?_ ?_
    · exact (hg_meas.mul ((measurable_pi_apply i).mul (measurable_pi_apply j))).aestronglyMeasurable
    · exact ae_of_all _ fun x => bound_rankOne_exp_entry t x i j
  have hW_eq : ∀ (ω : Ω) (i j : Fin d),
      NormedSpace.exp (t • wishartMatrix v ω) i j =
        (if i = j then (1 : ℝ) else 0) + g (fun k => v k ω) * (v i ω * v j ω) := by
    intro ω i j
    have hw : wishartMatrix v ω = rankOne (fun k => v k ω) := rfl
    rw [hw, exp_rankOne]
    simp [g, rankOne, Matrix.one_apply]
  have hint_W : ∀ i j : Fin d,
      Integrable (fun ω => NormedSpace.exp (t • wishartMatrix v ω) i j) P := by
    intro i j
    have hfun : (fun ω => NormedSpace.exp (t • wishartMatrix v ω) i j) =
        (fun x : Fin d → ℝ => (if i = j then (1 : ℝ) else 0) + g x * (x i * x j)) ∘
          (fun ω k => v k ω) := by
      ext ω
      exact hW_eq ω i j
    rw [hfun]
    have h_mu : Integrable (fun x : Fin d → ℝ =>
        (if i = j then (1 : ℝ) else 0) + g x * (x i * x j)) μ :=
      (integrable_const _).add (hint_g_entry i j)
    exact (hpi.map_eq ▸ h_mu).comp_aemeasurable hpi.aemeasurable
  have hint_exp_t : Integrable (fun x : Fin d → ℝ => Real.exp (t * ∑ k, x k ^ 2)) μ := by
    have hprod : (fun x : Fin d → ℝ => Real.exp (t * ∑ k, x k ^ 2)) =
        fun x : Fin d → ℝ => ∏ k : Fin d, Real.exp (t * x k ^ 2) := by
      ext x
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hprod]
    exact Integrable.fintype_prod (μ := fun _ : Fin d => gaussianReal 0 v₀) fun _ => h_1d_t.1
  have hsum_int : ∫ x : Fin d → ℝ, (Real.exp (t * ∑ k, x k ^ 2) - 1) ∂μ =
      (1 - 2 * σ ^ 2 * t) ^ (-(d : ℝ) / 2) - 1 := by
    rw [integral_sub hint_exp_t (integrable_const 1)]
    have hprod_int : ∫ x : Fin d → ℝ, Real.exp (t * ∑ k, x k ^ 2) ∂μ =
        (1 - 2 * σ ^ 2 * t) ^ (-(d : ℝ) / 2) := by
      have hprod : (fun x : Fin d → ℝ => Real.exp (t * ∑ k, x k ^ 2)) =
          fun x : Fin d → ℝ => ∏ k : Fin d, Real.exp (t * x k ^ 2) := by
        ext x
        rw [Finset.mul_sum, Real.exp_sum]
      dsimp only [μ]
      rw [hprod, integral_fintype_prod_eq_pow (fun y : ℝ => Real.exp (t * y ^ 2))
        (μ := gaussianReal 0 v₀), Fintype.card_fin, h_1d_t.2]
      have h1_nonneg : 0 ≤ 1 - 2 * σ ^ 2 * t := by
        have h2σ : 0 < 2 * σ ^ 2 := by positivity
        have := (lt_div_iff₀ h2σ).1 ht
        linarith
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1_nonneg]
      congr 1
      ring
    have hconst_int : ∫ _ : Fin d → ℝ, (1 : ℝ) ∂μ = 1 := by
      simp
    rw [hprod_int, hconst_int]
  have h_offdiag : ∀ i j : Fin d, i ≠ j →
      ∫ x : Fin d → ℝ, g x * (x i * x j) ∂μ = 0 := by
    intro i j hij
    have hmp : MeasurePreserving (flipMeasEquiv i) μ μ := measurePreserving_flip v₀ i
    have hcomp := hmp.integral_comp' (fun x : Fin d → ℝ => g x * (x i * x j))
    have hneg : (fun x : Fin d → ℝ =>
        g (flipMeasEquiv i x) * (flipMeasEquiv i x i * flipMeasEquiv i x j)) =
        fun x : Fin d → ℝ => -(g x * (x i * x j)) := by
      ext x
      have hsum : ∑ k, (flipMeasEquiv i x k) ^ 2 = ∑ k, x k ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i
        · subst hk; simp [flipMeasEquiv]
        · simp [flipMeasEquiv, hk]
      have hg' : g (flipMeasEquiv i x) = g x := by simp [g, hsum]
      have hxi : flipMeasEquiv i x i = -x i := by simp [flipMeasEquiv]
      have hxj : flipMeasEquiv i x j = x j := by simp [flipMeasEquiv, hij.symm]
      rw [hg', hxi, hxj]
      ring
    rw [hneg, integral_neg] at hcomp
    linarith
  have h_diag_eq : ∀ i j : Fin d,
      ∫ x : Fin d → ℝ, g x * (x i * x i) ∂μ =
      ∫ x : Fin d → ℝ, g x * (x j * x j) ∂μ := by
    intro i j
    set e : Equiv.Perm (Fin d) := Equiv.swap i j
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) μ μ :=
      measurePreserving_piCongrLeft (fun _ => gaussianReal 0 v₀) e
    have hcomp := hmp.integral_comp' (fun x : Fin d → ℝ => g x * (x i * x i))
    have hsub : (fun x : Fin d → ℝ =>
        g (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) *
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x i *
            MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x i)) =
        fun x : Fin d → ℝ => g x * (x j * x j) := by
      ext x
      have hsum : ∑ k, (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x k) ^ 2 = ∑ k, x k ^ 2 := by
        rw [← Fintype.sum_equiv e _
          (fun k => (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x k) ^ 2) (fun _ => rfl)]
        simp [MeasurableEquiv.coe_piCongrLeft]
      have hg' : g (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) = g x := by simp [g, hsum]
      have hxi : MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x i = x j := by
        have hij_e : i = e j := by simp [e]
        rw [hij_e, MeasurableEquiv.coe_piCongrLeft]
        simp
      rw [hg', hxi]
    rw [hsub] at hcomp
    exact hcomp.symm
  have h_diag_val : ∀ i : Fin d,
      ∫ x : Fin d → ℝ, g x * (x i * x i) ∂μ =
        ((1 - 2 * σ ^ 2 * t) ^ (-(d : ℝ) / 2) - 1) / (d : ℝ) := by
    intro i
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hsum_diag : (d : ℝ) * ∫ x : Fin d → ℝ, g x * (x i * x i) ∂μ =
        ∑ k : Fin d, ∫ x : Fin d → ℝ, g x * (x k * x k) ∂μ := by
      calc (d : ℝ) * ∫ x : Fin d → ℝ, g x * (x i * x i) ∂μ
        = ∑ _k : Fin d, ∫ x : Fin d → ℝ, g x * (x i * x i) ∂μ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = ∑ k : Fin d, ∫ x : Fin d → ℝ, g x * (x k * x k) ∂μ :=
            Finset.sum_congr rfl fun k _ => h_diag_eq i k
    rw [← integral_finsetSum _ fun k _ => hint_g_entry k k] at hsum_diag
    have hpt : (fun x : Fin d → ℝ => ∑ k : Fin d, g x * (x k * x k)) =
        fun x : Fin d → ℝ => Real.exp (t * ∑ k, x k ^ 2) - 1 := by
      ext x
      rw [← Finset.mul_sum]
      simp_rw [← sq]
      by_cases hx : ∑ k, x k ^ 2 = 0
      · simp [g, hx]
      · simp [g, div_mul_cancel₀ _ hx]
    rw [hpt, hsum_int] at hsum_diag
    exact (eq_div_iff hd_pos.ne').2 (by linarith)
  have h1_pos : 0 < 1 - 2 * σ ^ 2 * t := by
    have h2σ : 0 < 2 * σ ^ 2 := by positivity
    have := (lt_div_iff₀ h2σ).1 ht
    linarith
  have hc_pos : 0 < 1 + ((1 - 2 * σ ^ 2 * t) ^ (-(d : ℝ) / 2) - 1) / (d : ℝ) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hrpow_pos : 0 < (1 - 2 * σ ^ 2 * t) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos h1_pos _
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hnum : 0 < (d : ℝ) - 1 + (1 - 2 * σ ^ 2 * t) ^ (-(d : ℝ) / 2) := by linarith
    calc 0 < ((d : ℝ) - 1 + (1 - 2 * σ ^ 2 * t) ^ (-(d : ℝ) / 2)) / (d : ℝ) :=
          div_pos hnum hd_pos
      _ = 1 + ((1 - 2 * σ ^ 2 * t) ^ (-(d : ℝ) / 2) - 1) / (d : ℝ) := by
          field_simp
          ring
  have hE_eq : (Matrix.of fun i j : Fin d =>
      ∫ ω, NormedSpace.exp (t • wishartMatrix v ω) i j ∂P) =
      (1 + ((1 - 2 * σ ^ 2 * t) ^ (-(d : ℝ) / 2) - 1) / (d : ℝ)) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have h_comp_int : ∫ ω, NormedSpace.exp (t • wishartMatrix v ω) i j ∂P =
        ∫ x : Fin d → ℝ, ((if i = j then (1 : ℝ) else 0) + g x * (x i * x j)) ∂μ := by
      have hfun : (fun ω => NormedSpace.exp (t • wishartMatrix v ω) i j) =
          (fun x : Fin d → ℝ => (if i = j then (1 : ℝ) else 0) + g x * (x i * x j)) ∘
            (fun ω k => v k ω) := by
        ext ω
        exact hW_eq ω i j
      rw [hfun]
      exact hpi.integral_comp
        ((measurable_const.add (hg_meas.mul ((measurable_pi_apply i).mul
          (measurable_pi_apply j)))).aestronglyMeasurable)
    rw [h_comp_int, integral_add (integrable_const _) (hint_g_entry i j), integral_const]
    have hmu1 : μ.real Set.univ = 1 := by simp [μ]
    rw [hmu1, one_smul]
    by_cases hij : i = j
    · subst hij
      simp [h_diag_val i]
    · simp [hij, h_offdiag i j hij]
  refine ⟨hint_W, hc_pos, hE_eq, ?_⟩
  rw [hE_eq, exp_smul_one, Real.exp_log hc_pos]
