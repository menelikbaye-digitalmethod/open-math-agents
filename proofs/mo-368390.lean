import OMAStatements.S_mo_368390

open MeasureTheory Set Filter
open scoped ENNReal Topology

open OMA.S_mo_368390

private noncomputable abbrev positiveVolume : Measure ℝ := volume.restrict (Ioi (0:ℝ))

private noncomputable def density (u : ℝ) : ℝ := u^2*Real.exp (-u)

private noncomputable def decay (v : ℝ) : ℝ := (1+v)*Real.exp (-v)

private noncomputable def survival (x : ℝ) : ℝ := ∫ u in Ioi (0:ℝ), density u*decay (x/u)

private noncomputable def survivalC (x : ℝ) : ℂ := (survival x:ℂ)

private theorem gamma_re_positive {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  intro h; rw [h,Complex.zero_re] at hs; exact lt_irrefl _ hs

private theorem gammaMoment {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    let f := fun u : ℝ => ((u^m*Real.exp (-u):ℝ):ℂ)
    MellinConvergent f s ∧ mellin f s = Complex.Gamma (s+(m:ℂ)) := by
  dsimp only
  have hz : 0 < (s+(m:ℂ)).re := by simp; positivity
  have E : EqOn (fun u : ℝ => (u:ℂ)^(s-1) • ((u^m*Real.exp (-u):ℝ):ℂ))
      (fun u : ℝ => (Real.exp (-u):ℂ)*(u:ℂ)^(s+(m:ℂ)-1)) (Ioi 0) := by
    intro u hu
    have hu' : 0 < u := hu
    simp only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow]
    rw [← Complex.cpow_natCast, ← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu'.ne')]
    rw [show s-1+(m:ℂ)=s+(m:ℂ)-1 by ring,mul_comm]
  constructor
  · exact (Complex.GammaIntegral_convergent hz).congr_fun (fun _ hu => (E hu).symm) measurableSet_Ioi
  · rw [mellin,setIntegral_congr_fun measurableSet_Ioi E,Complex.Gamma_eq_integral hz]
    rfl

private theorem density_integrable : IntegrableOn density (Ioi (0:ℝ)) := by
  have H := Real.GammaIntegral_convergent (show (0:ℝ) < 3 by norm_num)
  refine H.congr_fun (fun u hu => ?_) measurableSet_Ioi
  norm_num [density,Real.rpow_natCast,mul_comm]

private theorem decay_continuous : Continuous decay := by unfold decay; fun_prop

private theorem density_continuous : Continuous density := by unfold density; fun_prop

private theorem decay_range {v : ℝ} (hv : 0 ≤ v) : 0 ≤ decay v ∧ decay v ≤ 1 := by
  refine ⟨by unfold decay; positivity,?_⟩
  unfold decay
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).2 (by simpa only [add_comm] using Real.add_one_le_exp v)

private theorem survival_continuousOn : ContinuousOn survival (Ioi (0:ℝ)) := by
  apply MeasureTheory.continuousOn_of_dominated (bound:=density)
  · intro x hx
    apply ((density_continuous.measurable).mul (decay_continuous.measurable.comp (measurable_const.div measurable_id))).aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
    have hd : 0 ≤ density u := by unfold density; positivity
    have h := decay_range (div_nonneg (le_of_lt (show 0 < x from hx)) (le_of_lt (show 0 < u from hu)))
    rw [Real.norm_of_nonneg (mul_nonneg hd h.1)]
    exact mul_le_of_le_one_right hd h.2
  · exact density_integrable
  · apply Eventually.of_forall
    intro u
    exact (continuous_const.mul (decay_continuous.comp (continuous_id.div_const u))).continuousOn

private theorem decayMellin {s : ℂ} (hs : 0 < s.re) :
    let f := fun v : ℝ => (decay v:ℂ)
    MellinConvergent f s ∧ mellin f s = Complex.Gamma (s+2)/s := by
  dsimp only
  obtain ⟨h0,hv0⟩ := gammaMoment hs 0
  obtain ⟨h1,hv1⟩ := gammaMoment hs 1
  let E (v : ℝ) := (v:ℂ)^(s-1) • ((v^0*Real.exp (-v):ℝ):ℂ)
  let F (v : ℝ) := (v:ℂ)^(s-1) • ((v^1*Real.exp (-v):ℝ):ℂ)
  have he (v : ℝ) : (v:ℂ)^(s-1) • (decay v:ℂ) = E v+F v := by
    simp only [E,F,decay,smul_eq_mul,pow_zero,pow_one,one_mul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one]
    ring
  refine ⟨?_,?_⟩
  · exact (h0.add h1).congr_fun (fun v _ => (he v).symm) measurableSet_Ioi
  · change (∫ v in Ioi (0:ℝ), (v:ℂ)^(s-1) • (decay v:ℂ)) = _
    rw [setIntegral_congr_fun measurableSet_Ioi (fun v _ => he v),integral_add h0 h1]
    change mellin _ s + mellin _ s = _
    rw [hv0,hv1]
    simp only [Nat.cast_zero,add_zero,Nat.cast_one]
    rw [show s+2=s+1+1 by ring,Complex.Gamma_add_one (s+1) (gamma_re_positive (by simp; positivity)),
      Complex.Gamma_add_one s (gamma_re_positive hs)]
    field_simp [gamma_re_positive hs]
    ring

private theorem scaled_decay {s : ℂ} (hs : 0 < s.re) {u : ℝ} (hu : 0 < u) :
    let f := fun x : ℝ => (decay (x/u):ℂ)
    MellinConvergent f s ∧ mellin f s = (u:ℂ)^s*(Complex.Gamma (s+2)/s) := by
  dsimp only
  obtain ⟨hV,hE⟩ := decayMellin hs
  have E : (fun x : ℝ => (decay (x/u):ℂ)) = fun x => (decay (u⁻¹*x):ℂ) := by
    funext x
    rw [div_eq_inv_mul]
  rw [E]
  constructor
  · exact (MellinConvergent.comp_mul_left (inv_pos.mpr hu)).2 hV
  · have H := mellin_comp_mul_left (fun v : ℝ => (decay v:ℂ)) s (inv_pos.mpr hu)
    rw [hE,smul_eq_mul,Complex.ofReal_inv,Complex.inv_cpow_ofReal_nonneg hu.le,
      Complex.cpow_neg,inv_inv] at H
    exact H

private noncomputable def pairKernel (s : ℂ) (p : ℝ × ℝ) : ℂ :=
  (density p.1:ℂ) * ((p.2:ℂ)^(s-1) * (decay (p.2/p.1):ℂ))

private theorem pair_measurable (s : ℂ) : Measurable (pairKernel s) := by
  unfold pairKernel density decay
  fun_prop

private theorem rowIntegral {s : ℂ} (hs : 0 < s.re) {u : ℝ} (hu : 0 < u) :
    Integrable (fun x => pairKernel s (u,x)) positiveVolume ∧
    (∫ x, pairKernel s (u,x) ∂positiveVolume) = ((u:ℂ)^(s+2)*(Real.exp (-u):ℂ))*(Complex.Gamma (s+2)/s) := by
  obtain ⟨hi,hb⟩ := scaled_decay hs hu
  constructor
  · have h : Integrable (fun x : ℝ => (density u:ℂ)*((x:ℂ)^(s-1) • (decay (x/u):ℂ))) positiveVolume :=
      hi.const_mul (density u:ℂ)
    simpa only [smul_eq_mul,pairKernel] using h
  · change (∫ x, (density u:ℂ) * ((x:ℂ)^(s-1) * (decay (x/u):ℂ)) ∂positiveVolume) = _
    rw [integral_const_mul,show (∫ x, (x:ℂ)^(s-1) * (decay (x/u):ℂ) ∂positiveVolume) =
      mellin (fun x => (decay (x/u):ℂ)) s by rfl,hb]
    have H : (density u:ℂ)*(u:ℂ)^s = (u:ℂ)^(s+2)*(Real.exp (-u):ℂ) := by
      rw [density,Complex.ofReal_mul,Complex.ofReal_pow]
      calc
        _ = ((u:ℂ)^s*(u:ℂ)^(2:ℕ))*(Real.exp (-u):ℂ) := by ring
        _ = _ := by
          rw [← Complex.cpow_natCast, Nat.cast_ofNat, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
    rw [← mul_assoc,H]

private theorem pair_integrable {s : ℂ} (hs : 0 < s.re) :
    Integrable (pairKernel s) (positiveVolume.prod positiveVolume) := by
  have hu : ∀ᵐ u ∂positiveVolume, u ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  refine (integrable_prod_iff (pair_measurable s).aestronglyMeasurable).2 ⟨?_,?_⟩
  · filter_upwards [hu] with u hu
    exact (rowIntegral hs hu).1
  · let c := s.re
    have hc : 0 < (c:ℂ).re := hs
    let A : ℂ := Complex.Gamma ((c:ℂ)+2)/(c:ℂ)
    let row (u : ℝ) := (u:ℂ)^((c:ℂ)+2)*(Real.exp (-u):ℂ)*A
    have hrow : Integrable row positiveVolume := by
      have H : Integrable (fun u : ℝ => (Real.exp (-u):ℂ)*(u:ℂ)^((c:ℂ)+3-1)*A) positiveVolume :=
        (Complex.GammaIntegral_convergent (s:=(c:ℂ)+3) (by simp; positivity)).mul_const A
      apply H.congr
      exact Eventually.of_forall fun u => by
        dsimp [row]
        rw [show (c:ℂ)+3-1=(c:ℂ)+2 by ring,mul_comm (Real.exp (-u):ℂ)]
    apply hrow.re.congr
    filter_upwards [hu] with u hu'
    have hp : 0 < u := hu'
    have hrc := (rowIntegral hc hp).1
    have H (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : ‖pairKernel s (u,x)‖ = (pairKernel (c:ℂ) (u,x)).re := by
      have hx' : 0 < x := hx
      have hu₀ : 0 ≤ density u := by unfold density; positivity
      have hv₀ := (decay_range (div_nonneg hx'.le hp.le)).1
      simp only [pairKernel,norm_mul,Complex.norm_of_nonneg hu₀,Complex.norm_of_nonneg hv₀,
        Complex.norm_cpow_eq_rpow_re_of_pos hx',Complex.sub_re,Complex.one_re]
      have hr : (x:ℂ)^((c:ℂ)-1) = ((x^(c-1):ℝ):ℂ) := by
        rw [Complex.ofReal_cpow hx'.le,Complex.ofReal_sub,Complex.ofReal_one]
      rw [hr]
      simp only [← Complex.ofReal_mul,Complex.ofReal_re]
      rfl
    change (row u).re = ∫ x, ‖pairKernel s (u,x)‖ ∂positiveVolume
    rw [show (∫ x, ‖pairKernel s (u,x)‖ ∂positiveVolume) = ∫ x, (pairKernel (c:ℂ) (u,x)).re ∂positiveVolume from
      setIntegral_congr_fun measurableSet_Ioi H]
    have hr := integral_re (𝕜:=ℂ) hrc
    change (∫ x, (pairKernel (c:ℂ) (u,x)).re ∂positiveVolume) =
      (∫ x, pairKernel (c:ℂ) (u,x) ∂positiveVolume).re at hr
    rw [hr,(rowIntegral hc hp).2]

private theorem survival_mellin {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent survivalC s ∧ mellin survivalC s = gammaQuotient s := by
  have hi := pair_integrable hs
  have hu : ∀ᵐ u ∂positiveVolume, u ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  have hleft (x : ℝ) : (∫ u, pairKernel s (u,x) ∂positiveVolume) = (x:ℂ)^(s-1) • survivalC x := by
    change (∫ u, (density u:ℂ)*((x:ℂ)^(s-1)*(decay (x/u):ℂ)) ∂positiveVolume) = _
    calc
      _ = ∫ u, (x:ℂ)^(s-1)*((density u*decay (x/u):ℝ):ℂ) ∂positiveVolume := by
        apply integral_congr_ae
        exact Eventually.of_forall fun u => by dsimp only; rw [Complex.ofReal_mul]; ring
      _ = _ := by
        rw [integral_const_mul, integral_complex_ofReal (μ:=positiveVolume)
          (f:=fun u => density u*decay (x/u))]
        rfl
  refine ⟨hi.swap.integral_prod_left.congr (Eventually.of_forall hleft),?_⟩
  change (∫ x, (x:ℂ)^(s-1) • survivalC x ∂positiveVolume) = _
  simp_rw [← hleft]
  calc
    _ = ∫ u, ∫ x, pairKernel s (u,x) ∂positiveVolume ∂positiveVolume :=
      (integral_integral_swap (f:=fun u x => pairKernel s (u,x)) hi).symm
    _ = ∫ u, ((u:ℂ)^(s+2)*(Real.exp (-u):ℂ))*(Complex.Gamma (s+2)/s) ∂positiveVolume := by
      exact integral_congr_ae (by filter_upwards [hu] with u hu' using (rowIntegral hs hu').2)
    _ = _ := by
      rw [MeasureTheory.integral_mul_const, gammaQuotient, mul_div_assoc]
      congr 1
      rw [Complex.Gamma_eq_integral (show 0 < (s+3).re by simp; positivity), Complex.GammaIntegral]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show s+3-1=s+2 by ring,mul_comm]


private theorem gamma_norm {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs,Complex.GammaIntegral,Real.Gamma_eq_integral hs]
  calc
    ‖∫ u in Ioi (0:ℝ), (Real.exp (-u):ℂ)*(u:ℂ)^(s-1)‖ ≤
        ∫ u in Ioi (0:ℝ), ‖(Real.exp (-u):ℂ)*(u:ℂ)^(s-1)‖ := norm_integral_le_integral_norm _
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu' : 0 < u := hu
      rw [norm_mul,Complex.norm_of_nonneg (Real.exp_nonneg _),Complex.norm_cpow_eq_rpow_re_of_pos hu']
      simp

private theorem vertical_re (c y : ℝ) : (vertical c y).re = c := by simp [vertical,Complex.mul_re]

private theorem vertical_im (c y : ℝ) : (vertical c y).im = y := by simp [vertical,Complex.mul_im]

private theorem gamma_vertical_continuous {c : ℝ} (hc : 0 < c) : Continuous (fun y => gammaQuotient (vertical c y)) := by
  have hz : Continuous (vertical c) := by unfold vertical; fun_prop
  have H (k : ℂ) (hk : 0 ≤ k.re) : Continuous (fun y => Complex.Gamma (vertical c y+k)) := by
    apply continuous_iff_continuousAt.2
    intro y
    apply (Complex.continuousAt_Gamma _ ?_).comp ((hz.add continuous_const).continuousAt)
    intro n E
    have H := congrArg Complex.re E
    change (vertical c y+k).re = (-(n:ℂ)).re at H
    simp only [Complex.add_re, vertical_re, Complex.neg_re, Complex.natCast_re] at H
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  apply (H 3 (by norm_num)).mul (H 2 (by norm_num)) |>.div hz
  intro y
  exact gamma_re_positive (by simpa only [vertical_re] using hc)

private theorem gamma_vertical_bound {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ‖gammaQuotient (vertical c y)‖ ≤ (Real.Gamma (c+3))^2*(c^2+y^2)⁻¹ := by
  let z := vertical c y
  have h₀ : 0 < z.re := by simpa only [z,vertical_re] using hc
  have h₂ : 0 < (z+2).re := by simp; linarith
  have h₃ : 0 < (z+3).re := by simp; linarith
  have hm := gamma_norm h₃
  rw [Complex.add_re,show z.re = c from vertical_re c y,show (3:ℂ).re = 3 by norm_num] at hm
  have hg := Complex.Gamma_add_one (z+2) (gamma_re_positive h₂)
  rw [show z+2+1 = z+3 by ring] at hg
  have E : gammaQuotient z = (Complex.Gamma (z+3))^2/(z*(z+2)) := by
    unfold gammaQuotient
    field_simp [gamma_re_positive h₀,gamma_re_positive h₂]
    rw [hg]
    ring
  have hz : ‖z‖^2 = c^2+y^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,show z.re = c from vertical_re c y,
      show z.im = y from vertical_im c y]
    ring
  have h2 : ‖z+2‖^2 = (c+2)^2+y^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      show z.re = c from vertical_re c y,show z.im = y from vertical_im c y]
    norm_num
    ring
  have hmono : ‖z‖ ≤ ‖z+2‖ := by
    by_contra ht
    have H := pow_lt_pow_left₀ (lt_of_not_ge ht) (norm_nonneg _) (show (2:ℕ) ≠ 0 by decide)
    rw [hz,h2] at H
    nlinarith
  change ‖gammaQuotient z‖ ≤ _
  rw [E,norm_div,norm_pow,norm_mul, ← div_eq_mul_inv]
  have hxy : 0 < c^2+y^2 := by positivity
  have hcomp : c^2+y^2 ≤ ‖z‖*‖z+2‖ := by
    rw [← hz,pow_two]
    exact mul_le_mul_of_nonneg_left hmono (norm_nonneg _)
  calc
    _ ≤ (Real.Gamma (c+3))^2/(‖z‖*‖z+2‖) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm 2) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hxy hcomp

private theorem gamma_vertical {c : ℝ} (hc : 0 < c) : Complex.VerticalIntegrable gammaQuotient c := by
  have h := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  have hi : Integrable (fun y : ℝ => (c^2+y^2)⁻¹) := by
    apply (h.const_mul (c^2)⁻¹).congr
    apply Eventually.of_forall
    intro y
    have hxy : 0 < c^2+y^2 := by positivity
    have hq : 0 < 1+(c⁻¹*y)^2 := by positivity
    field_simp [hc.ne',hxy.ne',hq.ne']
  apply (hi.const_mul ((Real.Gamma (c+3))^2)).mono' (gamma_vertical_continuous hc).aestronglyMeasurable
  exact Eventually.of_forall (gamma_vertical_bound hc)

private theorem survival_inverse {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    mellinInv c gammaQuotient x = survivalC x := by
  have hs : 0 < (c:ℂ).re := by simpa using hc
  have hEq (y : ℝ) : mellin survivalC (vertical c y) = gammaQuotient (vertical c y) :=
    (survival_mellin (by simpa only [vertical_re] using hc)).2
  have hi : Complex.VerticalIntegrable (mellin survivalC) c :=
    (gamma_vertical hc).congr (Eventually.of_forall fun y => (hEq y).symm)
  have hCon : ContinuousAt survivalC x := Complex.continuous_ofReal.continuousAt.comp
    (survival_continuousOn.continuousAt (Ioi_mem_nhds hx))
  rw [← mellinInv_mellin_eq c survivalC hx (survival_mellin hs).1 hi hCon]
  unfold mellinInv
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change (x:ℂ)^(-vertical c y) • gammaQuotient (vertical c y) =
      (x:ℂ)^(-vertical c y) • mellin survivalC (vertical c y)
    rw [hEq y]

private noncomputable def baseDensity (u : ℝ) : ℝ := u*Real.exp (-u)

private theorem baseDensity_integrable : IntegrableOn baseDensity (Ioi (0:ℝ)) := by
  have H := Real.GammaIntegral_convergent (show (0:ℝ) < 2 by norm_num)
  refine H.congr_fun (fun u hu => ?_) measurableSet_Ioi
  norm_num [baseDensity,Real.rpow_natCast,mul_comm]

private theorem decay_tail {v : ℝ} (hv : 0 ≤ v) : (∫ w in Ioi v, baseDensity w) = decay v := by
  have hd (w : ℝ) : HasDerivAt (fun w : ℝ => -decay w) (baseDensity w) w := by
    have h₁ : HasDerivAt (fun x : ℝ => 1+x) 1 w := by
      exact (hasDerivAt_id' w).const_add (1:ℝ)
    have h₂ : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-(Real.exp (-w))) w := by
      simpa only [Function.comp_def,mul_neg_one] using (Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)
    have H := (h₁.mul h₂).neg
    have E : -(1*Real.exp (-w)+(1+w)*(-(Real.exp (-w)))) = baseDensity w := by
      unfold baseDensity
      ring
    change HasDerivAt (fun x : ℝ => -decay x) (-(1*Real.exp (-w)+(1+w)*(-(Real.exp (-w))))) w at H
    rwa [E] at H
  have ht : Tendsto (fun w : ℝ => -decay w) atTop (𝓝 0) := by
    have h₁ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h₀ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have H := (h₀.add h₁).neg
    convert H using 1
    · funext w
      simp [decay,add_mul]
    · simp
  have hi := baseDensity_integrable.mono_set (Ioi_subset_Ioi_iff.mpr hv)
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' (fun w _ => hd w) hi ht
  simpa using H

private noncomputable def productDensity (p : ℝ × ℝ) : ℝ :=
  p.2*Real.exp (-p.1-p.2/p.1)

private theorem productDensity_measurable : Measurable productDensity := by unfold productDensity; fun_prop

private theorem density_scale {u : ℝ} (hu : 0 < u) (x : ℝ) (hx : 0 ≤ x) :
    IntegrableOn (fun w => productDensity (u,w)) (Ioi x) ∧
      (∫ w in Ioi x, productDensity (u,w)) = density u*decay (x/u) := by
  let F (w : ℝ) := baseDensity (u⁻¹*w)
  have he (w : ℝ) : productDensity (u,w) = (u*Real.exp (-u))*F w := by
    simp only [productDensity,F,baseDensity,sub_eq_add_neg, Real.exp_add,div_eq_inv_mul]
    field_simp [hu.ne']
  have hi : IntegrableOn F (Ioi x) := by
    apply (integrableOn_Ioi_comp_mul_left_iff _ _ (inv_pos.mpr hu)).2
    exact baseDensity_integrable.mono_set (Ioi_subset_Ioi_iff.mpr (mul_nonneg (inv_nonneg.mpr hu.le) hx))
  have hh : IntegrableOn (fun w => (u*Real.exp (-u))*F w) (Ioi x) := hi.const_mul _
  refine ⟨hh.congr_fun (fun w _ => (he w).symm) measurableSet_Ioi,?_⟩
  simp_rw [he,integral_const_mul]
  rw [show (∫ w in Ioi x, F w) = (u⁻¹)⁻¹ • ∫ v in Ioi (u⁻¹*x), baseDensity v from
    integral_comp_mul_left_Ioi baseDensity x (inv_pos.mpr hu),inv_inv,smul_eq_mul, decay_tail (mul_nonneg (inv_nonneg.mpr hu.le) hx)]
  rw [show u⁻¹*x = x/u by rw [div_eq_inv_mul],density]
  ring

private theorem density_product_integrable : Integrable productDensity (positiveVolume.prod positiveVolume) := by
  have hu : ∀ᵐ u ∂positiveVolume, u ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  refine (integrable_prod_iff productDensity_measurable.aestronglyMeasurable).2 ⟨?_,?_⟩
  · filter_upwards [hu] with u hu'
    exact (density_scale hu' 0 le_rfl).1
  · apply density_integrable.congr
    filter_upwards [hu] with u hu'
    rw [show (∫ w in Ioi (0:ℝ), ‖productDensity (u,w)‖) = ∫ w in Ioi (0:ℝ), productDensity (u,w) from
        setIntegral_congr_fun measurableSet_Ioi fun w hw =>
          Real.norm_of_nonneg (mul_nonneg (le_of_lt (show 0 < w from hw)) (Real.exp_nonneg _)),
        (density_scale hu' 0 le_rfl).2]
    simp [decay]

private noncomputable def schwingerMass (w : ℝ) : ℝ :=
  ∫ u in Ioi (0:ℝ), Real.exp (-u-w/u)

private theorem scaled_bessel_kernel {t : ℝ} (ht : 0 < t) :
    ((2:ℝ)*t^(2-1:ℝ)) • ((t^((2:ℝ)))*schwingerMass (t^((2:ℝ)))) =
      (1/4)*((2*t)^4*besselKOne (2*t)) := by
  have hbase : besselKOne (2*t) = (2*t)⁻¹ * schwingerMass (t^2) := by
    unfold besselKOne schwingerMass
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    congr 1
    have hu' : 0 < u := hu
    field_simp [hu'.ne']
    ring
  rw [hbase,smul_eq_mul]
  norm_num [Real.rpow_natCast]
  field_simp [ht.ne']
  ring

private theorem survival_bessel {x : ℝ} (hx : 0 < x) :
    survival x = besselTail (2*Real.sqrt x)/8 := by
  let ν := (volume : Measure ℝ).restrict (Ioi x)
  have hν : ν ≤ positiveVolume := Measure.restrict_mono (Ioi_subset_Ioi_iff.mpr hx.le) le_rfl
  have hi : Integrable productDensity (positiveVolume.prod ν) :=
    density_product_integrable.mono_measure (Measure.prod_mono le_rfl hν)
  have h₀ : survival x = ∫ u, ∫ w, productDensity (u,w) ∂ν ∂positiveVolume := by
    unfold survival
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
    exact (density_scale hu x hx.le).2.symm
  rw [h₀,integral_integral_swap (f:=fun u w => productDensity (u,w)) hi]
  have h₁ (w : ℝ) : (∫ u, productDensity (u,w) ∂positiveVolume) = w*schwingerMass w := by
    change (∫ u, w*Real.exp (-u-w/u) ∂positiveVolume) = _
    rw [integral_const_mul]
    rfl
  simp_rw [h₁]
  have hs : x ^ ((2:ℝ)⁻¹) = Real.sqrt x := by rw [Real.sqrt_eq_rpow]; congr 1; norm_num
  have hpow := integral_comp_rpow_Ioi_of_pos' (g:=fun w => w*schwingerMass w) (p:=2) (by norm_num) hx.le
  rw [hs] at hpow
  change (∫ w in Ioi x, w*schwingerMass w) = _
  rw [← hpow]
  have hmul := integral_comp_mul_left_Ioi (fun y => y^4*besselKOne y) (Real.sqrt x) (b:=2) (by norm_num)
  change _ = (∫ y in Ioi (2*Real.sqrt x), y^4*besselKOne y)/8
  have hEq : (fun t : ℝ => ((2:ℝ)*t^(2-1:ℝ)) • (t^((2:ℝ))*schwingerMass (t^((2:ℝ))))) =ᵐ[volume.restrict (Ioi (Real.sqrt x))]
      (fun t => (1/4) * ((2*t)^4*besselKOne (2*t))) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=Real.sqrt x))] with t ht
    exact scaled_bessel_kernel ((Real.sqrt_pos.mpr hx).trans ht)
  have hR : (∫ t in Ioi (Real.sqrt x), (1/4:ℝ) * ((2*t)^4*besselKOne (2*t))) =
      (∫ y in Ioi (2*Real.sqrt x), y^4*besselKOne y)/8 := by
    rw [integral_const_mul,hmul,smul_eq_mul]
    ring
  change (∫ t in Ioi (Real.sqrt x), (2*t^(2-1:ℝ)) • (t^((2:ℝ))*schwingerMass (t^((2:ℝ))))) = _
  rw [integral_congr_ae hEq, hR]


private theorem contour_integrable {c q : ℝ} (hc : 0 < c) (hq : 0 < q) : Integrable (contour c q) := by
  have h₀ : Integrable (fun y => ‖gammaQuotient (vertical c y)‖ * q^c) := (gamma_vertical hc).norm.mul_const _
  have hz : Continuous (vertical c) := by unfold vertical; fun_prop
  have hQ : Continuous (fun y : ℝ => (q:ℂ)^(vertical c y)) := by
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne')]
    exact (continuous_const.mul hz).cexp
  apply h₀.mono' ((gamma_vertical_continuous hc).mul hQ).aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  change ‖gammaQuotient (vertical c y)*(q:ℂ)^(vertical c y)‖ ≤ ‖gammaQuotient (vertical c y)‖*q^c
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq, vertical_re]

private theorem bessel_family {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    ((1/(2*Real.pi):ℝ):ℂ) * (∫ y : ℝ, contour c x⁻¹ y) = (besselTail (2*Real.sqrt x):ℂ)/8 := by
  have H := survival_inverse hc hx
  unfold mellinInv at H
  have he (y : ℝ) : contour c x⁻¹ y = (x:ℂ)^(-vertical c y) • gammaQuotient (vertical c y) := by
    rw [contour,Complex.ofReal_inv,Complex.inv_cpow_ofReal_nonneg hx.le,Complex.cpow_neg,smul_eq_mul,mul_comm]
  simp_rw [he]
  change ((1/(2*Real.pi):ℝ):ℂ) * (∫ y : ℝ, (x:ℂ)^(-vertical c y) • gammaQuotient (vertical c y)) = _
  rw [← Complex.real_smul]
  change mellinInv c gammaQuotient x = _
  rw [survival_inverse hc hx,survivalC,survival_bessel hx,Complex.ofReal_div,Complex.ofReal_ofNat]

private theorem exact_formula {c N n A : ℝ} (hc : 0 < c) (hN : 0 < N) (hn : 0 < n) (hA : 0 < A) :
    Integrable (contour c (N/(4*Real.pi^2*n*A))) ∧
      ((1/(2*Real.pi):ℝ):ℂ) * (∫ y : ℝ, contour c (N/(4*Real.pi^2*n*A)) y) =
        (besselTail (4*Real.pi*Real.sqrt (n*A/N)):ℂ)/8 := by
  let x := 4*Real.pi^2*n*A/N
  have hx : 0 < x := by dsimp [x]; positivity [Real.pi_pos]
  have hq : x⁻¹ = N/(4*Real.pi^2*n*A) := by dsimp [x]; rw [inv_div]
  have hs : 2*Real.sqrt x = 4*Real.pi*Real.sqrt (n*A/N) := by
    rw [show x = (2*Real.pi)^2*(n*A/N) by dsimp [x]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity [Real.pi_pos])]
    ring
  refine ⟨contour_integrable hc (by positivity [Real.pi_pos]),?_⟩
  simpa only [hq,hs] using bessel_family hc hx


private theorem bessel_weight_integrable : IntegrableOn (fun y : ℝ => y^4*besselKOne y) (Ioi (0:ℝ)) := by
  have h₀ : IntegrableOn (fun w : ℝ => w*schwingerMass w) (Ioi (0:ℝ)) := by
    apply density_product_integrable.integral_prod_right.congr
    apply Eventually.of_forall
    intro w
    change (∫ u in Ioi (0:ℝ), w*Real.exp (-u-w/u)) = w*schwingerMass w
    rw [integral_const_mul]
    rfl
  have hPow := (integrableOn_Ioi_comp_rpow_iff (fun w : ℝ => w*schwingerMass w) (p:=2) (by norm_num)).2 h₀
  have hComp : IntegrableOn (fun t : ℝ => (2*t)^4*besselKOne (2*t)) (Ioi (0:ℝ)) := by
    have H : IntegrableOn (fun t : ℝ => (4:ℝ) * ((|(2:ℝ)| * t^(2-1:ℝ)) •
        (t^((2:ℝ))*schwingerMass (t^((2:ℝ)))))) (Ioi (0:ℝ)) := hPow.const_mul _
    refine H.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    rw [scaled_bessel_kernel (show 0 < t from ht)]
    ring
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ => y^4*besselKOne y) 0 (show (0:ℝ) < 2 by norm_num)).1 hComp
  simpa only [mul_zero] using h


theorem OMA.solution : type_of% @OMA.S_mo_368390.main := by
  refine ⟨bessel_weight_integrable, ?_⟩
  intro C N n A hC hN hn hA
  exact exact_formula hC hN hn hA
