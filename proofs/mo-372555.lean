import OMAStatements.S_mo_372555

namespace OMA.P_mo_372555

open MeasureTheory Filter Topology OMA.S_mo_372555

private lemma norm_sq_eq_integral (φ : H) :
    ‖φ‖ ^ 2 = ∫ x : ℝ, ‖φ x‖ ^ 2 ∂volume := by
  have h1 : ‖φ‖ ^ 2 = (inner ℂ φ φ).re := by
    simpa [RCLike.re_eq_complex_re] using norm_sq_eq_re_inner (𝕜 := ℂ) φ
  rw [h1, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner φ φ)]
  congr 1
  funext x
  have h2 : ‖φ x‖ ^ 2 = (inner ℂ (φ x) (φ x)).re := by
    simpa [RCLike.re_eq_complex_re] using norm_sq_eq_re_inner (𝕜 := ℂ) (φ x)
  exact h2.symm

private lemma integrable_norm_sq (φ : H) :
    Integrable (fun x : ℝ => ‖φ x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ)).mp (Lp.memLp φ)

private lemma memLp_mul_of_bdd {m : ℝ → ℂ} (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ x, ‖m x‖ ≤ C) (φ : H) :
    MemLp (fun x => m x * φ x) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x => m x * φ x) volume :=
    hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ((integrable_norm_sq φ).const_mul (C ^ 2)).mono'
    (hmeas.norm.pow 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
  have hsq : ‖m x‖ ^ 2 ≤ C ^ 2 := by nlinarith [hbdd x, norm_nonneg (m x)]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

private lemma norm_mul_toLp_le {m : ℝ → ℂ} (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ x, ‖m x‖ ≤ C) (φ : H) :
    ‖(memLp_mul_of_bdd hm hC hbdd φ).toLp (fun x => m x * φ x)‖ ≤ C * ‖φ‖ := by
  set ψ := (memLp_mul_of_bdd hm hC hbdd φ).toLp (fun x => m x * φ x)
  have hsq : ‖ψ‖ ^ 2 ≤ (C * ‖φ‖) ^ 2 := by
    rw [norm_sq_eq_integral ψ, mul_pow, norm_sq_eq_integral φ, ← integral_const_mul]
    have hcongr : (fun x : ℝ => ‖ψ x‖ ^ 2) =ᵐ[volume] fun x : ℝ => ‖m x * φ x‖ ^ 2 := by
      filter_upwards [(memLp_mul_of_bdd hm hC hbdd φ).coeFn_toLp] with x hx
      rw [hx]
    rw [integral_congr_ae hcongr]
    refine integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ))).mp
        (memLp_mul_of_bdd hm hC hbdd φ))
      ((integrable_norm_sq φ).const_mul (C ^ 2))
      (ae_of_all _ fun x => ?_)
    dsimp only
    rw [norm_mul, mul_pow]
    have hmsq : ‖m x‖ ^ 2 ≤ C ^ 2 := by nlinarith [hbdd x, norm_nonneg (m x)]
    exact mul_le_mul_of_nonneg_right hmsq (sq_nonneg _)
  have hnonneg : 0 ≤ C * ‖φ‖ := mul_nonneg hC (norm_nonneg φ)
  nlinarith [norm_nonneg ψ]

private noncomputable def mulCLM (m : ℝ → ℂ) (hm : Measurable m) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ x, ‖m x‖ ≤ C) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun φ => (memLp_mul_of_bdd hm hC hbdd φ).toLp (fun x => m x * φ x)
      map_add' := fun φ ψ => by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_mul_of_bdd hm hC hbdd (φ + ψ)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_of_bdd hm hC hbdd φ).toLp _)
            ((memLp_mul_of_bdd hm hC hbdd ψ).toLp _),
          (memLp_mul_of_bdd hm hC hbdd φ).coeFn_toLp,
          (memLp_mul_of_bdd hm hC hbdd ψ).coeFn_toLp,
          Lp.coeFn_add φ ψ] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c φ => by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_mul_of_bdd hm hC hbdd (c • φ)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_of_bdd hm hC hbdd φ).toLp _),
          (memLp_mul_of_bdd hm hC hbdd φ).coeFn_toLp,
          Lp.coeFn_smul c φ] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    C (norm_mul_toLp_le hm hC hbdd)

private lemma mulCLM_coeFn {m : ℝ → ℂ} (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ x, ‖m x‖ ≤ C) (φ : H) :
    ((mulCLM m hm C hC hbdd φ : H) : ℝ → ℂ) =ᵐ[volume] fun x => m x * φ x :=
  (memLp_mul_of_bdd hm hC hbdd φ).coeFn_toLp

private lemma tendsto_mulCLM_zero {m : ℕ → ℝ → ℂ} (hm : ∀ N, Measurable (m N))
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ N x, ‖m N x‖ ≤ C)
    (hpt : ∀ x, Tendsto (fun N => m N x) atTop (nhds 0)) (φ : H) :
    Tendsto (fun N => mulCLM (m N) (hm N) C hC (hbdd N) φ) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun N => ‖mulCLM (m N) (hm N) C hC (hbdd N) φ‖ ^ 2) atTop (nhds 0) := by
    have heq : (fun N => ‖mulCLM (m N) (hm N) C hC (hbdd N) φ‖ ^ 2) =
        fun N => ∫ x : ℝ, ‖m N x * φ x‖ ^ 2 ∂volume := by
      funext N
      rw [norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [mulCLM_coeFn (hm N) hC (hbdd N) φ] with x hx
      rw [hx]
    rw [heq]
    have hzero : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂volume := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun x => C ^ 2 * ‖φ x‖ ^ 2)
      (fun N => ((hm N).aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ)).norm.pow 2)
      ((integrable_norm_sq φ).const_mul (C ^ 2))
      (fun N => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have hmsq : ‖m N x‖ ^ 2 ≤ C ^ 2 := by nlinarith [hbdd N x, norm_nonneg (m N x)]
      exact mul_le_mul_of_nonneg_right hmsq (sq_nonneg _)
    · have h1 : Tendsto (fun N => m N x * φ x) atTop (nhds (0 * φ x)) :=
        (hpt x).mul_const (φ x)
      simpa using (h1.norm.pow 2)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

private def V (x : ℝ) : ℝ := x ^ 2 + 1

private lemma V_pos (x : ℝ) : 0 < V x := by unfold V; positivity

private lemma V_continuous : Continuous V := by unfold V; fun_prop

private lemma V_tendsto_cocompact : Tendsto V (cocompact ℝ) atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (max M 1))] with x hx
  have h1 : 1 ≤ max M 1 := le_max_right M 1
  have h2 : M ≤ max M 1 := le_max_left M 1
  have h3 : max M 1 ≤ ‖x‖ := hx
  have hsq : ‖x‖ ^ 2 = x ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
  unfold V
  nlinarith

private noncomputable def f (N : ℕ) (x : ℝ) : ℝ :=
  if |x| ≤ (N : ℝ) then 0 else if |x| ≤ (N : ℝ) + 1 then -V x else V x

private lemma f_measurable (N : ℕ) : Measurable (f N) := by
  unfold f
  have hm1 : MeasurableSet {x : ℝ | |x| ≤ (N : ℝ)} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hm2 : MeasurableSet {x : ℝ | |x| ≤ (N : ℝ) + 1} :=
    measurableSet_le continuous_abs.measurable measurable_const
  exact Measurable.ite hm1 measurable_const
    (Measurable.ite hm2 V_continuous.measurable.neg V_continuous.measurable)

private lemma abs_f_le_V (N : ℕ) (x : ℝ) : |f N x| ≤ V x := by
  unfold f
  split_ifs
  · simp [(V_pos x).le]
  · simp [abs_of_pos (V_pos x)]
  · simp [abs_of_pos (V_pos x)]

private lemma norm_ofReal_sub_I_ge_one (r : ℝ) : 1 ≤ ‖(r : ℂ) - Complex.I‖ := by
  have h := Complex.abs_im_le_norm ((r : ℂ) - Complex.I)
  simpa using h

private lemma norm_ofReal_add_I_ge_one (r : ℝ) : 1 ≤ ‖(r : ℂ) + Complex.I‖ := by
  have h := Complex.abs_im_le_norm ((r : ℂ) + Complex.I)
  simpa using h

private lemma norm_ofReal_sub_I_ge_abs (r : ℝ) : |r| ≤ ‖(r : ℂ) - Complex.I‖ := by
  have h := Complex.abs_re_le_norm ((r : ℂ) - Complex.I)
  simpa using h

private lemma norm_ofReal_add_I_ge_abs (r : ℝ) : |r| ≤ ‖(r : ℂ) + Complex.I‖ := by
  have h := Complex.abs_re_le_norm ((r : ℂ) + Complex.I)
  simpa using h

private noncomputable def D : Submodule ℂ H where
  carrier := {φ : H | MemLp (fun x => (V x : ℂ) * φ x) 2 volume}
  add_mem' {φ ψ} hφ hψ := by
    refine (hφ.add hψ).ae_eq ?_
    filter_upwards [Lp.coeFn_add φ ψ] with x hx
    simp only [Pi.add_apply]
    rw [hx, Pi.add_apply, mul_add]
  zero_mem' := by
    refine (MemLp.zero (p := 2) (μ := volume)).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x hx
    simp only [Pi.zero_apply]
    rw [hx, Pi.zero_apply, mul_zero]
  smul_mem' c {φ} hφ := by
    refine (hφ.const_smul c).ae_eq ?_
    filter_upwards [Lp.coeFn_smul c φ] with x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private lemma memLp_f_of_mem_D (N : ℕ) {φ : H} (hφ : φ ∈ D) :
    MemLp (fun x => (f N x : ℂ) * φ x) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x => (f N x : ℂ) * φ x) volume :=
    (Complex.continuous_ofReal.measurable.comp (f_measurable N)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable φ)
  have hV : Integrable (fun x => ‖(V x : ℂ) * φ x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      ((Complex.continuous_ofReal.measurable.comp V_continuous.measurable).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable φ))).mp hφ
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine hV.mono' (hmeas.norm.pow 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (V_pos x)]
  have hfV : |f N x| ≤ V x := abs_f_le_V N x
  have hmul : |f N x| * ‖φ x‖ ≤ V x * ‖φ x‖ :=
    mul_le_mul_of_nonneg_right hfV (norm_nonneg _)
  have hnn1 : 0 ≤ |f N x| * ‖φ x‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hnn2 : 0 ≤ V x * ‖φ x‖ := mul_nonneg (V_pos x).le (norm_nonneg _)
  nlinarith

private noncomputable def M_V : D →ₗ[ℂ] H where
  toFun φ := φ.2.toLp (fun x => (V x : ℂ) * (φ : H) x)
  map_add' φ ψ := by
    rw [Lp.ext_iff]
    filter_upwards [(φ + ψ).2.coeFn_toLp,
      Lp.coeFn_add (φ.2.toLp _) (ψ.2.toLp _),
      φ.2.coeFn_toLp, ψ.2.coeFn_toLp, Lp.coeFn_add (φ : H) (ψ : H)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    change (V x : ℂ) * ((φ : H) + (ψ : H)) x = (V x : ℂ) * (φ : H) x + (V x : ℂ) * (ψ : H) x
    rw [h5, Pi.add_apply, mul_add]
  map_smul' c φ := by
    rw [Lp.ext_iff]
    filter_upwards [(c • φ).2.coeFn_toLp,
      Lp.coeFn_smul c (φ.2.toLp _),
      φ.2.coeFn_toLp, Lp.coeFn_smul c (φ : H)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h2, Pi.smul_apply, h3]
    change (V x : ℂ) * (c • (φ : H)) x = c • ((V x : ℂ) * (φ : H) x)
    rw [h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

private lemma M_V_coeFn (φ : D) :
    ((M_V φ : H) : ℝ → ℂ) =ᵐ[volume] fun x => (V x : ℂ) * (φ : H) x :=
  φ.2.coeFn_toLp

private noncomputable def Δ (N : ℕ) : D →ₗ[ℂ] H where
  toFun φ := (memLp_f_of_mem_D N φ.2).toLp (fun x => (f N x : ℂ) * (φ : H) x)
  map_add' φ ψ := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_f_of_mem_D N (φ + ψ).2).coeFn_toLp,
      Lp.coeFn_add ((memLp_f_of_mem_D N φ.2).toLp _) ((memLp_f_of_mem_D N ψ.2).toLp _),
      (memLp_f_of_mem_D N φ.2).coeFn_toLp, (memLp_f_of_mem_D N ψ.2).coeFn_toLp,
      Lp.coeFn_add (φ : H) (ψ : H)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    change (f N x : ℂ) * ((φ : H) + (ψ : H)) x = (f N x : ℂ) * (φ : H) x + (f N x : ℂ) * (ψ : H) x
    rw [h5, Pi.add_apply, mul_add]
  map_smul' c φ := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_f_of_mem_D N (c • φ).2).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_f_of_mem_D N φ.2).toLp _),
      (memLp_f_of_mem_D N φ.2).coeFn_toLp, Lp.coeFn_smul c (φ : H)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h2, Pi.smul_apply, h3]
    change (f N x : ℂ) * (c • (φ : H)) x = c • ((f N x : ℂ) * (φ : H) x)
    rw [h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

private lemma Δ_coeFn (N : ℕ) (φ : D) :
    ((Δ N φ : H) : ℝ → ℂ) =ᵐ[volume] fun x => (f N x : ℂ) * (φ : H) x :=
  (memLp_f_of_mem_D N φ.2).coeFn_toLp

private lemma dense_D : Dense (D : Set H) := by
  rw [Metric.dense_iff]
  intro φ ε hε
  let cut : ℕ → ℝ → ℂ := fun n x => if |x| ≤ (n : ℝ) then 1 else 0
  have hcut_m : ∀ n, Measurable (cut n) := fun n =>
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const
  have hcut_bdd : ∀ n x, ‖cut n x‖ ≤ 1 := fun n x => by
    unfold cut; split_ifs <;> simp
  let err : ℕ → ℝ → ℂ := fun n x => cut n x - 1
  have herr_m : ∀ n, Measurable (err n) := fun n => (hcut_m n).sub measurable_const
  have herr_bdd : ∀ n x, ‖err n x‖ ≤ 1 := fun n x => by
    unfold err cut; split_ifs <;> simp
  have herr_pt : ∀ x, Tendsto (fun n => err n x) atTop (nhds 0) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (⌈|x|⌉₊)] with n hn
    have hle : |x| ≤ (n : ℝ) := le_trans (Nat.le_ceil |x|) (by exact_mod_cast hn)
    simp [err, cut, hle]
  have htend := tendsto_mulCLM_zero herr_m zero_le_one herr_bdd herr_pt φ
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp htend ε hε)
  let ψ : H := mulCLM (cut n) (hcut_m n) 1 zero_le_one (hcut_bdd n) φ
  have hψD : ψ ∈ D := by
    have hVm : Measurable (fun x : ℝ => (V x : ℂ) * cut n x) :=
      (Complex.continuous_ofReal.measurable.comp V_continuous.measurable).mul (hcut_m n)
    have hVbdd : ∀ x, ‖(V x : ℂ) * cut n x‖ ≤ (n : ℝ) ^ 2 + 1 := by
      intro x
      unfold cut
      split_ifs with hx
      · rw [mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (V_pos x)]
        unfold V
        have : x ^ 2 ≤ (n : ℝ) ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg x]) hx
        linarith
      · simp; positivity
    have hmem := memLp_mul_of_bdd hVm (by positivity) hVbdd φ
    refine hmem.ae_eq ?_
    filter_upwards [mulCLM_coeFn (hcut_m n) zero_le_one (hcut_bdd n) φ] with x hx
    simp [ψ, hx, mul_assoc]
  have hsub : ψ - φ = mulCLM (err n) (herr_m n) 1 zero_le_one (herr_bdd n) φ := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_sub ψ φ,
      mulCLM_coeFn (hcut_m n) zero_le_one (hcut_bdd n) φ,
      mulCLM_coeFn (herr_m n) zero_le_one (herr_bdd n) φ] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h3]
    change (mulCLM (cut n) (hcut_m n) 1 zero_le_one (hcut_bdd n) φ) x - φ x = err n x * φ x
    rw [h2]
    simp [err, sub_mul]
  refine ⟨ψ, ?_, hψD⟩
  rw [Metric.mem_ball, dist_eq_norm, hsub]
  simpa [dist_zero_right] using hn n le_rfl

private noncomputable def mR (N : ℕ) (x : ℝ) : ℂ := ((f N x : ℂ) - Complex.I)⁻¹

private noncomputable def mRneg (N : ℕ) (x : ℝ) : ℂ := ((f N x : ℂ) + Complex.I)⁻¹

private lemma mR_meas (N : ℕ) : Measurable (mR N) :=
  ((Complex.continuous_ofReal.measurable.comp (f_measurable N)).sub measurable_const).inv

private lemma mRneg_meas (N : ℕ) : Measurable (mRneg N) :=
  ((Complex.continuous_ofReal.measurable.comp (f_measurable N)).add measurable_const).inv

private lemma mR_bdd (N : ℕ) (x : ℝ) : ‖mR N x‖ ≤ 1 := by
  unfold mR
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (norm_ofReal_sub_I_ge_one (f N x))

private lemma mRneg_bdd (N : ℕ) (x : ℝ) : ‖mRneg N x‖ ≤ 1 := by
  unfold mRneg
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (norm_ofReal_add_I_ge_one (f N x))

private noncomputable def R (N : ℕ) : H →L[ℂ] H :=
  mulCLM (mR N) (mR_meas N) 1 zero_le_one (mR_bdd N)

private lemma R_coeFn (N : ℕ) (φ : H) :
    ((R N φ : H) : ℝ → ℂ) =ᵐ[volume] fun x => mR N x * φ x :=
  mulCLM_coeFn (mR_meas N) zero_le_one (mR_bdd N) φ

private noncomputable def R_neg (N : ℕ) : H →L[ℂ] H :=
  mulCLM (mRneg N) (mRneg_meas N) 1 zero_le_one (mRneg_bdd N)

private lemma R_neg_coeFn (N : ℕ) (φ : H) :
    ((R_neg N φ : H) : ℝ → ℂ) =ᵐ[volume] fun x => mRneg N x * φ x :=
  mulCLM_coeFn (mRneg_meas N) zero_le_one (mRneg_bdd N) φ

private lemma R_mem_D (N : ℕ) (φ : H) : R N φ ∈ D := by
  have hm : Measurable (fun x : ℝ => (V x : ℂ) * mR N x) :=
    (Complex.continuous_ofReal.measurable.comp V_continuous.measurable).mul (mR_meas N)
  have hbdd : ∀ x, ‖(V x : ℂ) * mR N x‖ ≤ (N : ℝ) ^ 2 + 1 := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (V_pos x)]
    by_cases hx : |x| ≤ (N : ℝ)
    · have h1 : V x ≤ (N : ℝ) ^ 2 + 1 := by
        unfold V
        have : x ^ 2 ≤ (N : ℝ) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx
        linarith
      calc V x * ‖mR N x‖ ≤ V x * 1 := mul_le_mul_of_nonneg_left (mR_bdd N x) (V_pos x).le
        _ = V x := mul_one _
        _ ≤ (N : ℝ) ^ 2 + 1 := h1
    · have hf : |f N x| = V x := by
        unfold f
        rw [if_neg hx]
        split_ifs <;> simp [abs_of_pos (V_pos x)]
      have hden : V x ≤ ‖(f N x : ℂ) - Complex.I‖ := by
        rw [← hf]; exact norm_ofReal_sub_I_ge_abs (f N x)
      unfold mR
      rw [norm_inv, ← div_eq_mul_inv]
      have hle1 : V x / ‖(f N x : ℂ) - Complex.I‖ ≤ 1 :=
        (div_le_one (lt_of_lt_of_le (V_pos x) hden)).mpr hden
      nlinarith
  refine (memLp_mul_of_bdd hm (by positivity) hbdd φ).ae_eq ?_
  filter_upwards [R_coeFn N φ] with x hx
  simp [hx, mul_assoc]

private lemma R_neg_mem_D (N : ℕ) (φ : H) : R_neg N φ ∈ D := by
  have hm : Measurable (fun x : ℝ => (V x : ℂ) * mRneg N x) :=
    (Complex.continuous_ofReal.measurable.comp V_continuous.measurable).mul (mRneg_meas N)
  have hbdd : ∀ x, ‖(V x : ℂ) * mRneg N x‖ ≤ (N : ℝ) ^ 2 + 1 := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (V_pos x)]
    by_cases hx : |x| ≤ (N : ℝ)
    · have h1 : V x ≤ (N : ℝ) ^ 2 + 1 := by
        unfold V
        have : x ^ 2 ≤ (N : ℝ) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx
        linarith
      calc V x * ‖mRneg N x‖ ≤ V x * 1 :=
            mul_le_mul_of_nonneg_left (mRneg_bdd N x) (V_pos x).le
        _ = V x := mul_one _
        _ ≤ (N : ℝ) ^ 2 + 1 := h1
    · have hf : |f N x| = V x := by
        unfold f
        rw [if_neg hx]
        split_ifs <;> simp [abs_of_pos (V_pos x)]
      have hden : V x ≤ ‖(f N x : ℂ) + Complex.I‖ := by
        rw [← hf]; exact norm_ofReal_add_I_ge_abs (f N x)
      unfold mRneg
      rw [norm_inv, ← div_eq_mul_inv]
      have hle1 : V x / ‖(f N x : ℂ) + Complex.I‖ ≤ 1 :=
        (div_le_one (lt_of_lt_of_le (V_pos x) hden)).mpr hden
      nlinarith
  refine (memLp_mul_of_bdd hm (by positivity) hbdd φ).ae_eq ?_
  filter_upwards [R_neg_coeFn N φ] with x hx
  simp [hx, mul_assoc]

private noncomputable def mT (N : ℕ) (x : ℝ) : ℂ :=
  ((f N x : ℂ) - Complex.I) / ((f N x : ℂ) + (V x : ℂ) - Complex.I)

private lemma mT_meas (N : ℕ) : Measurable (mT N) :=
  ((Complex.continuous_ofReal.measurable.comp (f_measurable N)).sub measurable_const).div
    (((Complex.continuous_ofReal.measurable.comp (f_measurable N)).add
      (Complex.continuous_ofReal.measurable.comp V_continuous.measurable)).sub measurable_const)

private lemma mT_den_ge_one (N : ℕ) (x : ℝ) :
    1 ≤ ‖(f N x : ℂ) + (V x : ℂ) - Complex.I‖ := by
  have h : (f N x : ℂ) + (V x : ℂ) - Complex.I = ((f N x + V x : ℝ) : ℂ) - Complex.I := by
    push_cast; rfl
  rw [h]
  exact norm_ofReal_sub_I_ge_one (f N x + V x)

private lemma mT_bdd (N : ℕ) (x : ℝ) :
    ‖mT N x‖ ≤ ((N : ℝ) + 1) ^ 2 + 2 := by
  unfold mT
  rw [norm_div]
  by_cases h1 : |x| ≤ (N : ℝ)
  · have hf : f N x = 0 := by unfold f; rw [if_pos h1]
    rw [hf]
    have hnum : ‖((0 : ℝ) : ℂ) - Complex.I‖ = 1 := by simp
    have hden : 1 ≤ ‖((0 : ℝ) : ℂ) + (V x : ℂ) - Complex.I‖ := by
      simpa [hf] using mT_den_ge_one N x
    rw [hnum]
    have hle1 : 1 / ‖((0 : ℝ) : ℂ) + (V x : ℂ) - Complex.I‖ ≤ 1 :=
      (div_le_one (by linarith)).mpr hden
    nlinarith
  · by_cases h2 : |x| ≤ (N : ℝ) + 1
    · have hf : f N x = -V x := by unfold f; rw [if_neg h1, if_pos h2]
      rw [hf]
      have hden : ‖((-V x : ℝ) : ℂ) + (V x : ℂ) - Complex.I‖ = 1 := by
        have : ((-V x : ℝ) : ℂ) + (V x : ℂ) - Complex.I = -Complex.I := by push_cast; ring
        rw [this, norm_neg, Complex.norm_I]
      rw [hden, div_one]
      have htri : ‖((-V x : ℝ) : ℂ) - Complex.I‖ ≤ V x + 1 := by
        calc ‖((-V x : ℝ) : ℂ) - Complex.I‖
            ≤ ‖((-V x : ℝ) : ℂ)‖ + ‖Complex.I‖ := norm_sub_le _ _
          _ = V x + 1 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (V_pos x),
                Complex.norm_I]
      have hVle : V x ≤ ((N : ℝ) + 1) ^ 2 + 1 := by
        unfold V
        have : x ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) h2
        linarith
      linarith
    · have hf : f N x = V x := by unfold f; rw [if_neg h1, if_neg h2]
      rw [hf]
      have hle_sq : ‖(V x : ℂ) - Complex.I‖ ^ 2 ≤ ‖(V x : ℂ) + (V x : ℂ) - Complex.I‖ ^ 2 := by
        have ha : ‖(V x : ℂ) - Complex.I‖ ^ 2 = (V x) ^ 2 + 1 := by
          rw [← Complex.normSq_eq_norm_sq]
          simp [Complex.normSq_apply]
          ring
        have hb : ‖(V x : ℂ) + (V x : ℂ) - Complex.I‖ ^ 2 = 4 * (V x) ^ 2 + 1 := by
          rw [← Complex.normSq_eq_norm_sq]
          simp [Complex.normSq_apply]
          ring
        rw [ha, hb]
        nlinarith [sq_nonneg (V x)]
      have hle : ‖(V x : ℂ) - Complex.I‖ ≤ ‖(V x : ℂ) + (V x : ℂ) - Complex.I‖ := by
        nlinarith [norm_nonneg ((V x : ℂ) - Complex.I),
          norm_nonneg ((V x : ℂ) + (V x : ℂ) - Complex.I)]
      have hden_pos : 0 < ‖(V x : ℂ) + (V x : ℂ) - Complex.I‖ := by
        have := mT_den_ge_one N x; rw [hf] at this; linarith
      have hle1 : ‖(V x : ℂ) - Complex.I‖ / ‖(V x : ℂ) + (V x : ℂ) - Complex.I‖ ≤ 1 :=
        (div_le_one hden_pos).mpr hle
      nlinarith

private noncomputable def T (N : ℕ) : H →L[ℂ] H :=
  mulCLM (mT N) (mT_meas N) (((N : ℝ) + 1) ^ 2 + 2) (by positivity) (mT_bdd N)

private lemma T_coeFn (N : ℕ) (φ : H) :
    ((T N φ : H) : ℝ → ℂ) =ᵐ[volume] fun x => mT N x * φ x :=
  mulCLM_coeFn (mT_meas N) (by positivity) (mT_bdd N) φ

private noncomputable def mLim (x : ℝ) : ℂ := (Complex.I * ((V x : ℂ) - Complex.I))⁻¹

private lemma mLim_meas : Measurable mLim :=
  (measurable_const.mul
    ((Complex.continuous_ofReal.measurable.comp V_continuous.measurable).sub measurable_const)).inv

private lemma mLim_bdd (x : ℝ) : ‖mLim x‖ ≤ 1 := by
  unfold mLim
  rw [norm_inv, norm_mul, Complex.norm_I, one_mul]
  exact inv_le_one_of_one_le₀ (norm_ofReal_sub_I_ge_one (V x))

private noncomputable def T_lim : H →L[ℂ] H :=
  mulCLM mLim mLim_meas 1 zero_le_one mLim_bdd

private noncomputable def ψ_fn (x : ℝ) : ℂ := ((Real.sqrt (V x))⁻¹ : ℝ)

private lemma ψ_memLp : MemLp ψ_fn 2 volume := by
  have hmeas : AEStronglyMeasurable ψ_fn volume := by
    unfold ψ_fn V
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have heq : (fun x : ℝ => ‖ψ_fn x‖ ^ 2) = fun x : ℝ => (1 + x ^ 2)⁻¹ := by
    funext x
    unfold ψ_fn
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr (V_pos x)),
      inv_pow, Real.sq_sqrt (V_pos x).le]
    unfold V
    ring_nf
  rw [heq]
  exact integrable_inv_one_add_sq

private noncomputable def ψ : H := ψ_memLp.toLp ψ_fn

private lemma ψ_coeFn : ((ψ : H) : ℝ → ℂ) =ᵐ[volume] ψ_fn :=
  ψ_memLp.coeFn_toLp

private lemma norm_T_ψ_ge (N : ℕ) : (N : ℝ) ≤ ‖T N ψ‖ := by
  let s : Set ℝ := Set.Ioc (N : ℝ) ((N : ℝ) + 1)
  have hsq : (N : ℝ) ^ 2 ≤ ‖T N ψ‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    have hcongr : (fun x : ℝ => ‖(T N ψ) x‖ ^ 2) =ᵐ[volume] fun x : ℝ => ‖mT N x * ψ_fn x‖ ^ 2 := by
      filter_upwards [T_coeFn N ψ, ψ_coeFn] with x h1 h2
      rw [h1, h2]
    rw [integral_congr_ae hcongr]
    have hint : Integrable (fun x : ℝ => ‖mT N x * ψ_fn x‖ ^ 2) volume :=
      (integrable_norm_sq (T N ψ)).congr hcongr
    have h1 : ∫ x in s, (N : ℝ) ^ 2 ∂volume ≤ ∫ x in s, ‖mT N x * ψ_fn x‖ ^ 2 ∂volume := by
      refine setIntegral_mono_on (integrableOn_const (by simp [s, Real.volume_Ioc]))
        hint.integrableOn measurableSet_Ioc fun x hx => ?_
      have hx1 : (N : ℝ) < x := hx.1
      have hx2 : x ≤ (N : ℝ) + 1 := hx.2
      have habs : |x| = x := abs_of_pos (lt_of_le_of_lt (Nat.cast_nonneg N) hx1)
      have hf : f N x = -V x := by
        unfold f
        rw [if_neg (by linarith), if_pos (by linarith)]
      have hmT_val : mT N x = 1 - Complex.I * (V x : ℂ) := by
        unfold mT
        rw [hf]
        have hden : ((-V x : ℝ) : ℂ) + (V x : ℂ) - Complex.I = -Complex.I := by push_cast; ring
        rw [hden]
        have hI : (-Complex.I : ℂ) ≠ 0 := by simp
        field_simp [hI]
        push_cast
        ring_nf
        simp [Complex.I_sq]
      have hmT_sq : (V x) ^ 2 ≤ ‖mT N x‖ ^ 2 := by
        rw [hmT_val, ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        nlinarith
      have hψ_sq : ‖ψ_fn x‖ ^ 2 = (V x)⁻¹ := by
        unfold ψ_fn
        rw [Complex.norm_real, Real.norm_eq_abs, abs_inv,
          abs_of_pos (Real.sqrt_pos.mpr (V_pos x)), inv_pow, Real.sq_sqrt (V_pos x).le]
      rw [norm_mul, mul_pow, hψ_sq]
      have hVx_ge : (N : ℝ) ^ 2 ≤ V x := by
        unfold V
        have : (N : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
        linarith
      calc (N : ℝ) ^ 2 ≤ V x := hVx_ge
        _ = (V x) ^ 2 * (V x)⁻¹ := by field_simp [(V_pos x).ne']
        _ ≤ ‖mT N x‖ ^ 2 * (V x)⁻¹ :=
            mul_le_mul_of_nonneg_right hmT_sq (inv_nonneg.mpr (V_pos x).le)
    have h2 : ∫ x in s, ‖mT N x * ψ_fn x‖ ^ 2 ∂volume ≤ ∫ x : ℝ, ‖mT N x * ψ_fn x‖ ^ 2 ∂volume :=
      setIntegral_le_integral hint (ae_of_all _ fun _ => sq_nonneg _)
    have h3 : ∫ x in s, (N : ℝ) ^ 2 ∂volume = (N : ℝ) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul]
      have hvol : volume.real s = 1 := by
        simp [s, Measure.real, Real.volume_Ioc]
      rw [hvol, one_mul]
    linarith
  nlinarith [norm_nonneg (T N ψ), Nat.cast_nonneg (α := ℝ) N]

end OMA.P_mo_372555

open MeasureTheory Filter Topology OMA.S_mo_372555 OMA.P_mo_372555 in
theorem OMA.solution : type_of% @OMA.S_mo_372555.main := by
  refine ⟨V, D, M_V, Δ, R, R_neg, T, T_lim, V_continuous, V_pos, V_tendsto_cocompact,
    (V_continuous.pow 2).locallyIntegrable, dense_D, fun _ h => h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro φ
    exact M_V_coeFn φ
  · intro φ
    exact mulCLM_coeFn mLim_meas zero_le_one mLim_bdd φ
  · intro N C
    let M : ℝ := max (|C| + 1) ((N : ℝ) + 2)
    have hM1 : |C| + 1 ≤ M := le_max_left _ _
    have hM2 : (N : ℝ) + 2 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := by linarith [abs_nonneg C]
    let s : Set ℝ := Set.Ioc M (M + 1)
    have hs_fin : volume s ≠ ⊤ := by simp [s, Real.volume_Ioc]
    let φ : H := indicatorConstLp 2 measurableSet_Ioc hs_fin (1 : ℂ)
    have hφ_ae : (φ : ℝ → ℂ) =ᵐ[volume] s.indicator (fun _ => (1 : ℂ)) :=
      indicatorConstLp_coeFn
    have hφ_D : φ ∈ D := by
      have hm : Measurable (fun x : ℝ => (V x : ℂ) * s.indicator (fun _ => (1 : ℂ)) x) :=
        (Complex.continuous_ofReal.measurable.comp V_continuous.measurable).mul
          (measurable_const.indicator measurableSet_Ioc)
      have hbdd : ∀ x, ‖(V x : ℂ) * s.indicator (fun _ => (1 : ℂ)) x‖ ≤ (M + 1) ^ 2 + 1 := by
        intro x
        by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (V_pos x)]
          unfold V
          have hx1 : M < x := hx.1
          have hx2 : x ≤ M + 1 := hx.2
          nlinarith
        · rw [Set.indicator_of_notMem hx, mul_zero, norm_zero]
          positivity
      have hmem : MemLp (fun x => (V x : ℂ) * s.indicator (fun _ => (1 : ℂ)) x) 2 volume := by
        rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
        have hint : Integrable (fun x : ℝ => s.indicator (fun _ => ((M + 1) ^ 2 + 1) ^ 2) x) volume :=
          (integrableOn_const (by simp [s, Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
        refine hint.mono' (hm.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hx : x ∈ s
        · have h1 := hbdd x
          rw [Set.indicator_of_mem hx] at h1 ⊢
          rw [Set.indicator_of_mem hx]
          nlinarith [norm_nonneg ((V x : ℂ) * 1)]
        · simp [Set.indicator_of_notMem hx]
      refine hmem.ae_eq ?_
      filter_upwards [hφ_ae] with x hx
      rw [hx]
    have hφ_norm : ‖φ‖ = 1 := by
      have hsq : ‖φ‖ ^ 2 = 1 := by
        rw [norm_sq_eq_integral]
        have hc : (fun x : ℝ => ‖φ x‖ ^ 2) =ᵐ[volume] s.indicator (fun _ => (1 : ℝ)) := by
          filter_upwards [hφ_ae] with x hx
          by_cases hxs : x ∈ s <;> simp [hx, hxs]
        rw [integral_congr_ae hc, integral_indicator measurableSet_Ioc, setIntegral_const,
          smul_eq_mul]
        simp [Measure.real, Real.volume_Ioc]
      nlinarith [norm_nonneg φ]
    have hΔ_ge : |C| + 1 ≤ ‖Δ N ⟨φ, hφ_D⟩‖ := by
      have hsq : (|C| + 1) ^ 2 ≤ ‖Δ N ⟨φ, hφ_D⟩‖ ^ 2 := by
        rw [norm_sq_eq_integral]
        have hc : (fun x : ℝ => ‖(Δ N ⟨φ, hφ_D⟩) x‖ ^ 2) =ᵐ[volume]
            fun x : ℝ => ‖(f N x : ℂ) * s.indicator (fun _ => (1 : ℂ)) x‖ ^ 2 := by
          filter_upwards [Δ_coeFn N ⟨φ, hφ_D⟩, hφ_ae] with x h1 h2
          rw [h1, h2]
        rw [integral_congr_ae hc]
        have hint : Integrable
            (fun x : ℝ => ‖(f N x : ℂ) * s.indicator (fun _ => (1 : ℂ)) x‖ ^ 2) volume :=
          (integrable_norm_sq (Δ N ⟨φ, hφ_D⟩)).congr hc
        have h1 : ∫ x in s, (|C| + 1) ^ 2 ∂volume ≤
            ∫ x in s, ‖(f N x : ℂ) * s.indicator (fun _ => (1 : ℂ)) x‖ ^ 2 ∂volume := by
          refine setIntegral_mono_on (integrableOn_const (by simp [s, Real.volume_Ioc]))
            hint.integrableOn measurableSet_Ioc fun x hx => ?_
          rw [Set.indicator_of_mem hx, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hx1 : M < x := hx.1
          have habs : |x| = x := abs_of_pos (lt_trans hM_pos hx1)
          have hf : f N x = V x := by
            unfold f
            rw [if_neg (by linarith), if_neg (by linarith)]
          rw [hf, abs_of_pos (V_pos x)]
          have hVge : |C| + 1 ≤ V x := by
            unfold V
            nlinarith [abs_nonneg C]
          nlinarith [abs_nonneg C]
        have h2 : ∫ x in s, ‖(f N x : ℂ) * s.indicator (fun _ => (1 : ℂ)) x‖ ^ 2 ∂volume ≤
            ∫ x : ℝ, ‖(f N x : ℂ) * s.indicator (fun _ => (1 : ℂ)) x‖ ^ 2 ∂volume :=
          setIntegral_le_integral hint (ae_of_all _ fun _ => sq_nonneg _)
        have h3 : ∫ x in s, (|C| + 1) ^ 2 ∂volume = (|C| + 1) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]
          simp [s, Measure.real, Real.volume_Ioc]
        linarith
      nlinarith [norm_nonneg (Δ N ⟨φ, hφ_D⟩), abs_nonneg C]
    refine ⟨⟨φ, hφ_D⟩, ?_⟩
    rw [hφ_norm, mul_one]
    linarith [le_abs_self C]
  · intro N φ ψ
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Δ_coeFn N φ, Δ_coeFn N ψ] with x h1 h2
    rw [h1, h2, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
  · intro N φ
    refine ⟨R_mem_D N φ, ?_⟩
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_sub (Δ N ⟨R N φ, R_mem_D N φ⟩) (Complex.I • R N φ),
      Δ_coeFn N ⟨R N φ, R_mem_D N φ⟩,
      Lp.coeFn_smul Complex.I (R N φ),
      R_coeFn N φ] with x h1 h2 h3 h4
    have hne : (f N x : ℂ) - Complex.I ≠ 0 := by
      intro h0
      have := norm_ofReal_sub_I_ge_one (f N x)
      rw [h0, norm_zero] at this
      linarith
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
    unfold mR
    calc (f N x : ℂ) * (((f N x : ℂ) - Complex.I)⁻¹ * φ x) -
          Complex.I * (((f N x : ℂ) - Complex.I)⁻¹ * φ x)
        = (((f N x : ℂ) - Complex.I) * ((f N x : ℂ) - Complex.I)⁻¹) * φ x := by ring
      _ = φ x := by rw [mul_inv_cancel₀ hne, one_mul]
  · intro N φ
    rw [Lp.ext_iff]
    filter_upwards [R_coeFn N (Δ N φ - Complex.I • (φ : H)),
      Lp.coeFn_sub (Δ N φ) (Complex.I • (φ : H)),
      Δ_coeFn N φ,
      Lp.coeFn_smul Complex.I (φ : H)] with x h1 h2 h3 h4
    have hne : (f N x : ℂ) - Complex.I ≠ 0 := by
      intro h0
      have := norm_ofReal_sub_I_ge_one (f N x)
      rw [h0, norm_zero] at this
      linarith
    rw [h1, h2, Pi.sub_apply, h3, h4, Pi.smul_apply, smul_eq_mul]
    unfold mR
    calc ((f N x : ℂ) - Complex.I)⁻¹ * ((f N x : ℂ) * (φ : H) x - Complex.I * (φ : H) x)
        = (((f N x : ℂ) - Complex.I)⁻¹ * ((f N x : ℂ) - Complex.I)) * (φ : H) x := by ring
      _ = (φ : H) x := by rw [inv_mul_cancel₀ hne, one_mul]
  · intro N φ
    refine ⟨R_neg_mem_D N φ, ?_⟩
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_add (Δ N ⟨R_neg N φ, R_neg_mem_D N φ⟩) (Complex.I • R_neg N φ),
      Δ_coeFn N ⟨R_neg N φ, R_neg_mem_D N φ⟩,
      Lp.coeFn_smul Complex.I (R_neg N φ),
      R_neg_coeFn N φ] with x h1 h2 h3 h4
    have hne : (f N x : ℂ) + Complex.I ≠ 0 := by
      intro h0
      have := norm_ofReal_add_I_ge_one (f N x)
      rw [h0, norm_zero] at this
      linarith
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
    unfold mRneg
    calc (f N x : ℂ) * (((f N x : ℂ) + Complex.I)⁻¹ * φ x) +
          Complex.I * (((f N x : ℂ) + Complex.I)⁻¹ * φ x)
        = (((f N x : ℂ) + Complex.I) * ((f N x : ℂ) + Complex.I)⁻¹) * φ x := by ring
      _ = φ x := by rw [mul_inv_cancel₀ hne, one_mul]
  · intro N φ
    rw [Lp.ext_iff]
    filter_upwards [R_neg_coeFn N (Δ N φ + Complex.I • (φ : H)),
      Lp.coeFn_add (Δ N φ) (Complex.I • (φ : H)),
      Δ_coeFn N φ,
      Lp.coeFn_smul Complex.I (φ : H)] with x h1 h2 h3 h4
    have hne : (f N x : ℂ) + Complex.I ≠ 0 := by
      intro h0
      have := norm_ofReal_add_I_ge_one (f N x)
      rw [h0, norm_zero] at this
      linarith
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, smul_eq_mul]
    unfold mRneg
    calc ((f N x : ℂ) + Complex.I)⁻¹ * ((f N x : ℂ) * (φ : H) x + Complex.I * (φ : H) x)
        = (((f N x : ℂ) + Complex.I)⁻¹ * ((f N x : ℂ) + Complex.I)) * (φ : H) x := by ring
      _ = (φ : H) x := by rw [inv_mul_cancel₀ hne, one_mul]
  · intro φ
    let diff : ℕ → ℝ → ℂ := fun N x => mR N x - Complex.I
    have hdm : ∀ N, Measurable (diff N) := fun N => (mR_meas N).sub measurable_const
    have hdbdd : ∀ N x, ‖diff N x‖ ≤ 2 := fun N x => by
      calc ‖mR N x - Complex.I‖ ≤ ‖mR N x‖ + ‖Complex.I‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (mR_bdd N x) (by simp)
        _ = 2 := by norm_num
    have hdpt : ∀ x, Tendsto (fun N => diff N x) atTop (nhds 0) := by
      intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (⌈|x|⌉₊)] with N hN
      have hle : |x| ≤ (N : ℝ) := le_trans (Nat.le_ceil |x|) (by exact_mod_cast hN)
      have hf : f N x = 0 := by unfold f; rw [if_pos hle]
      simp [diff, mR, hf]
    have h0 := tendsto_mulCLM_zero hdm (by norm_num : (0 : ℝ) ≤ 2) hdbdd hdpt φ
    have heq : (fun N => R N φ - Complex.I • φ) =
        fun N => mulCLM (diff N) (hdm N) 2 (by norm_num) (hdbdd N) φ := by
      funext N
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_sub (R N φ) (Complex.I • φ),
        R_coeFn N φ,
        Lp.coeFn_smul Complex.I φ,
        mulCLM_coeFn (hdm N) (by norm_num) (hdbdd N) φ] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
      simp [diff, sub_mul]
    rw [← tendsto_sub_nhds_zero_iff, heq]
    exact h0
  · intro N φ
    refine ⟨R_mem_D N (T N φ), ?_⟩
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_add (T N φ) (M_V ⟨R N (T N φ), R_mem_D N (T N φ)⟩),
      M_V_coeFn ⟨R N (T N φ), R_mem_D N (T N φ)⟩,
      R_coeFn N (T N φ),
      T_coeFn N φ] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, h4]
    have hne1 : (f N x : ℂ) - Complex.I ≠ 0 := by
      intro h0
      have := norm_ofReal_sub_I_ge_one (f N x)
      rw [h0, norm_zero] at this
      linarith
    have hne2 : (f N x : ℂ) + (V x : ℂ) - Complex.I ≠ 0 := by
      intro h0
      have := mT_den_ge_one N x
      rw [h0, norm_zero] at this
      linarith
    unfold mT mR
    field_simp [hne1, hne2]
    ring
  · intro N φ
    refine ⟨R_mem_D N φ, ?_⟩
    rw [Lp.ext_iff]
    filter_upwards [T_coeFn N (φ + M_V ⟨R N φ, R_mem_D N φ⟩),
      Lp.coeFn_add φ (M_V ⟨R N φ, R_mem_D N φ⟩),
      M_V_coeFn ⟨R N φ, R_mem_D N φ⟩,
      R_coeFn N φ] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    have hne1 : (f N x : ℂ) - Complex.I ≠ 0 := by
      intro h0
      have := norm_ofReal_sub_I_ge_one (f N x)
      rw [h0, norm_zero] at this
      linarith
    have hne2 : (f N x : ℂ) + (V x : ℂ) - Complex.I ≠ 0 := by
      intro h0
      have := mT_den_ge_one N x
      rw [h0, norm_zero] at this
      linarith
    unfold mT mR
    field_simp [hne1, hne2]
    ring
  · refine ⟨ψ, fun htend => ?_⟩
    have hnorm : Tendsto (fun N : ℕ => ‖T N ψ‖) atTop (nhds ‖T_lim ψ‖) := htend.norm
    have hev : ∀ᶠ N : ℕ in atTop, ‖T N ψ‖ < ‖T_lim ψ‖ + 1 :=
      hnorm.eventually (gt_mem_nhds (by linarith))
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
    let N : ℕ := max N0 (⌈‖T_lim ψ‖ + 1⌉₊ + 1)
    have hlt := hN0 N (le_max_left _ _)
    have hge := norm_T_ψ_ge N
    have hN_gt : ‖T_lim ψ‖ + 1 < (N : ℝ) := by
      have h1 : ‖T_lim ψ‖ + 1 ≤ (⌈‖T_lim ψ‖ + 1⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈‖T_lim ψ‖ + 1⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast le_max_right N0 (⌈‖T_lim ψ‖ + 1⌉₊ + 1)
      linarith
    linarith
