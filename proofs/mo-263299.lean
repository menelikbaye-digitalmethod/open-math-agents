import OMAStatements.S_mo_263299

open Set Filter MeasureTheory FourierTransform Real Convolution Asymptotics
open scoped Topology SchwartzMap FourierTransform ContDiff

private theorem fourier_unique {f : ℝ → ℂ} (hf : Integrable f) (h : 𝓕 f = 0) :
    f =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hgc
  have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := hgc'.toSchwartzMap hg'
  let ψ := 𝓕⁻ φ
  have flip : ∫ x, 𝓕 (ψ : ℝ → ℂ) x * f x = ∫ x, ψ x * 𝓕 f x := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) Real.continuous_fourierChar
      continuous_inner ψ.integrable hf
  have he : 𝓕 (ψ : ℝ → ℂ) = (φ : ℝ → ℂ) := by
    rw [← SchwartzMap.fourier_coe, show 𝓕 ψ = φ from fourier_fourierInv_eq _]
  rw [he,h] at flip
  simpa [φ, Complex.real_smul] using flip

private theorem exp_subst {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    (∫ u, Real.exp u • f (Real.exp u)) = ∫ x in Ioi 0, f x := by
  simpa [Set.image_univ,Real.range_exp,abs_of_pos (Real.exp_pos _)] using
    (integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn f).symm

private theorem exp_integrable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    Integrable (fun u => Real.exp u • f (Real.exp u)) ↔ IntegrableOn f (Ioi 0) := by
  simpa [Set.image_univ,Real.range_exp,abs_of_pos (Real.exp_pos _)] using
    (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn f).symm

-- Dilation of K on the half-line becomes translation of L on the real line.
private theorem scale_unique {K h : ℝ → ℂ} (hh : IntegrableOn h (Ioi 0))
    (hK : Continuous K) (hconv : MellinConvergent K 0)
    (ha : AnalyticOnNhd ℂ (mellin K) {s : ℂ | -1 < s.re})
    (hne : ∃ t : ℝ, 0 < t ∧ K t ≠ 0)
    (hz : ∀ a : ℝ, 0 < a → (∫ x in Ioi 0, h x * K (a*x)) = 0) :
    h =ᵐ[volume.restrict (Ioi 0)] 0 := by
  let H := fun t => Real.exp t • h (Real.exp t)
  let L := fun t => K (Real.exp (-t))
  have hH : Integrable H := (exp_integrable _).2 hh
  have hL : Integrable L := by
    have hi := (exp_integrable _).2 hconv
    have he : Integrable (fun t => K (Real.exp t)) := by
      convert hi using 1
      funext t
      simp [Complex.real_smul, smul_eq_mul, Complex.cpow_neg_one, Complex.exp_ne_zero]
    exact he.comp_neg
  have zeroConv : H ⋆[ContinuousLinearMap.mul ℂ ℂ] L = 0 := by
    funext s
    rw [convolution_mul]
    calc
      _ = ∫ u, Real.exp u • (h (Real.exp u) * K (Real.exp (-s) * Real.exp u)) := by
        apply integral_congr_ae
        filter_upwards with u
        simp [H,L,sub_eq_add_neg,Real.exp_add,Complex.real_smul]
        ring
      _ = 0 := (exp_subst (fun x => h x * K (Real.exp (-s)*x))).trans (hz _ (Real.exp_pos _))
  have prodzero (t : ℝ) : 𝓕 H t * 𝓕 L t = 0 := by
    rw [← Real.fourier_mul_convolution_eq hH hL,zeroConv]
    simp [Real.fourier_eq]
  let axis (t : ℝ) : ℂ := ⟨0, 2*Real.pi*t⟩
  have ax (t : ℝ) : mellin K (axis t) = 𝓕 L t := by
    rw [mellin_eq_fourier]
    simp [axis,L,Real.pi_ne_zero]
  have ax_inj : Function.Injective axis := by
    intro x y e
    have i := congrArg Complex.im e
    change 2*Real.pi*x = 2*Real.pi*y at i
    exact mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0) i
  have axcont : Continuous axis := by
    have e : axis = fun t => ((2*Real.pi*t : ℝ) : ℂ) * Complex.I := by funext t; apply Complex.ext <;> simp [axis]
    rw [e]; fun_prop
  have hpre : IsPreconnected {s : ℂ | -1 < s.re} :=
    (convex_halfSpace_gt Complex.reLm.isLinear _).isPreconnected
  have hcF : Continuous (𝓕 H) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hH
  have hF : 𝓕 H = 0 := by
    funext t
    by_contra ht
    have he : ∀ᶠ u in 𝓝 t, 𝓕 H u ≠ 0 := hcF.continuousAt.eventually_ne ht
    have hlim : Tendsto axis (𝓝[≠] t) (𝓝[≠] (axis t)) :=
      axcont.continuousWithinAt.tendsto_nhdsWithin (fun _ hu => ax_inj.ne hu)
    have hzero : ∃ᶠ z in 𝓝[≠] (axis t), mellin K z = 0 := by
      apply hlim.frequently
      apply Filter.Eventually.frequently
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with u hu
      exact (ax u).trans ((mul_eq_zero.mp (prodzero u)).resolve_left hu)
    have entire := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre
      (by change (-1:ℝ) < 0; norm_num : axis t ∈ {s : ℂ | -1 < s.re}) hzero
    have zeroL : 𝓕 L = 0 := by
      funext v
      rw [← ax]
      exact entire (by change (-1:ℝ) < 0; norm_num)
    have heq : L = 0 := MeasureTheory.Measure.eq_of_ae_eq (fourier_unique hL zeroL)
      (hK.comp (Real.continuous_exp.comp continuous_neg)) continuous_const
    obtain ⟨r,hr,hn⟩ := hne
    exact hn (by simpa [L,Real.exp_log hr] using congrFun heq (-Real.log r))
  have hHz := fourier_unique hH hF
  have hint : ∫ x in Ioi 0, ‖h x‖ = 0 := by
    rw [← exp_subst]
    apply integral_eq_zero_of_ae
    filter_upwards [hHz] with u hu
    simpa [H, norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos u)] using congrArg norm hu
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg (h x)) hh.norm).mp hint
  filter_upwards [hae] with x hx
  exact norm_eq_zero.mp hx
private noncomputable def bell (x : ℝ) := Real.exp (-(x-1)^2/2)
private noncomputable def parityBell (b t : ℝ) := bell t + b * bell (-t)
private noncomputable def diffBell (b t : ℝ) : ℂ := (parityBell b t - parityBell b (2*t) : ℝ)

private theorem diffBell_cont (b : ℝ) : Continuous (diffBell b) := by
  unfold diffBell parityBell bell
  fun_prop

private theorem diffBell_bounds (b : ℝ) (hb : b = 1 ∨ b = -1) :
    (diffBell b =O[atTop] fun t => Real.exp (-1*t)) ∧
    (diffBell b =O[𝓝[>] 0] fun t : ℝ => t ^ (-(-1 : ℝ))) := by
  constructor
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨4, ?_⟩
    filter_upwards [eventually_ge_atTop (6:ℝ)] with t ht
    have bounds (v : ℝ) (hv : 2*t ≤ (v-1)^2) :
        0 ≤ bell v ∧ bell v ≤ Real.exp (-t) := by
      refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
      linarith
    have sq : 6*t ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0 ≤ t)]
    have h1 := bounds t (by nlinarith)
    have h2 := bounds (-t) (by nlinarith)
    have h3 := bounds (2*t) (by nlinarith)
    have h4 := bounds (-(2*t)) (by nlinarith)
    change ‖diffBell b t‖ ≤ _
    rw [diffBell,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),neg_one_mul, abs_le]
    rcases hb with rfl | rfl <;> simp only [parityBell,one_mul,neg_one_mul] <;> constructor <;> linarith
  · have hd : DifferentiableAt ℝ (diffBell b) 0 := by unfold diffBell parityBell bell; fun_prop
    have hz : diffBell b 0 = 0 := by simp [diffBell]
    simpa [hz] using hd.hasDerivAt.isBigO_sub.mono (nhdsWithin_le_nhds (s := Ioi 0))

private theorem diffBell_ne (b : ℝ) (hb : b = 1 ∨ b = -1) : diffBell b 4 ≠ 0 := by
  have h1 : 2*bell (-4) < bell 4 := calc
    _ < Real.exp 8 * bell (-4) := mul_lt_mul_of_pos_right (by linarith [Real.add_one_le_exp 8]) (Real.exp_pos _)
    _ = bell 4 := by rw [bell,bell,← Real.exp_add]; norm_num
  have h2 : bell 8 < bell (-4) := Real.exp_lt_exp.mpr (by norm_num)
  have h3 : bell (-8) < bell (-4) := Real.exp_lt_exp.mpr (by norm_num)
  have hp := Real.exp_pos (-((-8:ℝ)-1)^2/2)
  change 0 < bell (-8) at hp
  rcases hb with rfl | rfl <;> simp only [diffBell,parityBell,one_mul,neg_one_mul,
    show (2:ℝ)*4 = 8 by norm_num, Complex.ofReal_ne_zero] <;> linarith

private theorem diffBell_analytic (b : ℝ) (hb : b = 1 ∨ b = -1) :
    MellinConvergent (diffBell b) 0 ∧
      AnalyticOnNhd ℂ (mellin (diffBell b)) {z | -1 < z.re} := by
  obtain ⟨topBound,botBound⟩ := diffBell_bounds b hb
  have hl : LocallyIntegrableOn (diffBell b) (Ioi 0) volume := (diffBell_cont b).locallyIntegrable.locallyIntegrableOn (s := Ioi (0:ℝ))
  constructor
  · exact mellinConvergent_of_isBigO_rpow_exp zero_lt_one hl topBound botBound (by norm_num)
  · apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    exact fun z hz => (mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one hl topBound botBound hz).differentiableWithinAt

private theorem split_half {q : ℝ → ℝ} (hq : Integrable q) :
    (∫ x in Ioi 0, q x + q (-x)) = ∫ x, q x := by
  rw [integral_add hq.integrableOn hq.comp_neg.integrableOn, integral_comp_neg_Ioi, neg_zero]
  simpa using integral_add_compl (s := Ioi 0) measurableSet_Ioi hq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263299.main) := by
  rintro ⟨f,hf,hne,vanish⟩
  let q (a x : ℝ) := bell (a*x)*f x
  let P (a x : ℝ) := q a x + q a (-x)
  have iq (a : ℝ) : Integrable (q a) := by
    apply hf.bdd_mul (c := 1)
    · exact (show Continuous (fun x : ℝ => bell (a*x)) by unfold bell; fun_prop).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, bell, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (a*x-1)])
  have iP (a : ℝ) : Integrable (P a) := (iq a).add (iq a).comp_neg
  have zP (a : ℝ) : ∫ x in Ioi 0, P a x = 0 := (split_half (iq a)).trans (vanish a)
  have part (b : ℝ) (hb : b = 1 ∨ b = -1) :
      ∀ᵐ x ∂volume.restrict (Ioi 0), f x + b*f (-x) = 0 := by
    let g (x : ℝ) := f x + b*f (-x)
    have ig : Integrable g := hf.add (hf.comp_neg.const_mul b)
    have eqn (a x : ℝ) : g x * parityBell b (a*x) = P a x + b * P (-a) x := by
      rcases hb with rfl | rfl <;> simp [g,P,q,parityBell] <;> ring
    have igp (a : ℝ) : Integrable (fun x => g x * parityBell b (a*x)) := by
      simp_rw [eqn]
      exact (iP a).add ((iP (-a)).const_mul b)
    have zp (a : ℝ) : (∫ x in Ioi 0, g x * parityBell b (a*x)) = 0 := by
      simp_rw [eqn]
      rw [integral_add (iP a).integrableOn ((iP (-a)).const_mul b).integrableOn,integral_const_mul,zP,zP]
      simp
    obtain ⟨cv,an⟩ := diffBell_analytic b hb
    have zero := scale_unique (h := fun x => (g x : ℂ)) (ig.ofReal.integrableOn)
      (diffBell_cont b) cv an ⟨4, by norm_num, diffBell_ne b hb⟩ (by
        intro a _
        have he (x : ℝ) : (g x : ℂ) * diffBell b (a*x) =
            ((g x * parityBell b (a*x) - g x * parityBell b ((2*a)*x) : ℝ) : ℂ) := by
          simp [diffBell,mul_sub,mul_assoc]
        simp_rw [he]
        rw [integral_complex_ofReal,integral_sub (igp a).integrableOn (igp (2*a)).integrableOn,zp,zp]
        simp)
    filter_upwards [zero] with x hx
    exact Complex.ofReal_eq_zero.mp hx
  have hnorm : (∫ x, ‖f x‖) = 0 := by
    rw [← split_half hf.norm]
    apply integral_eq_zero_of_ae
    filter_upwards [part 1 (Or.inl rfl), part (-1) (Or.inr rfl)] with x hp hm
    have h1 : f x = 0 := by linarith
    have h2 : f (-x) = 0 := by linarith
    simp [h1,h2]
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg (f x)) hf.norm).mp hnorm
  apply hne
  rw [← ae_iff]
  filter_upwards [hae] with x hx
  simpa using norm_eq_zero.mp hx
