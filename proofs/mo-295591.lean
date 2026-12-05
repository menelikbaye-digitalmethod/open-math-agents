import OMAStatements.S_mo_295591

open OMA.S_mo_295591 MeasureTheory Filter Set
open scoped ENNReal Topology

namespace InteriorControl

private theorem accumulation_deriv (X : ℝ → ℝ) (hX : Continuous X) (t : ℝ) :
    HasDerivAt (accumulation X) ((X t)^2) t := by
  have hcont : Continuous (fun s => (X s)^2) := hX.pow 2
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

private theorem continuousY (X : ℝ → ℝ) (hX : Continuous X) : Continuous (stateY X) :=
  continuous_iff_continuousAt.2 (fun t =>
    (((hasDerivAt_id t).neg.add (accumulation_deriv X hX t)).exp).continuousAt)

private theorem accumulation_bound (X : ℝ → ℝ) (hX : Continuous X) (r t : ℝ) (ht : 0 ≤ t)
    (hr : ∀ s ∈ Icc 0 t, |X s| ≤ r) :
    accumulation X t ≤ r^2*t := by
  unfold accumulation
  calc
    (∫ s in (0:ℝ)..t, (X s)^2) ≤ ∫ _ in (0:ℝ)..t, r^2 := by
      apply intervalIntegral.integral_mono_on ht ((hX.pow 2).intervalIntegrable _ _)
        (intervalIntegrable_const)
      intro s hs
      have h := pow_le_pow_left₀ (abs_nonneg (X s)) (hr s hs) 2
      rwa [sq_abs] at h
    _ = _ := by simp [mul_comm]

private theorem state_equation (X : ℝ → ℝ) (hX : Continuous X) :
    stateY X 0 = 1 ∧
    (∀ t, 0 < stateY X t ∧ HasDerivAt (stateY X) (-(1-(X t)^2)*stateY X t) t) ∧
    ∀ t, 0 ≤ t → (∀ s ∈ Icc 0 t, |X s| ≤ 1) → stateY X t ≤ 1 := by
  refine ⟨by simp [stateY,accumulation], ?_, ?_⟩
  · intro t
    refine ⟨Real.exp_pos _, ?_⟩
    have h := ((hasDerivAt_id t).neg.add (accumulation_deriv X hX t)).exp
    convert h using 1
    · rfl
    · change -(1-(X t)^2)*Real.exp (-t+accumulation X t) =
        Real.exp (-t+accumulation X t)*(-1+(X t)^2)
      ring
  · intro t ht hr
    have ha := accumulation_bound X hX 1 t ht hr
    unfold stateY
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    norm_num at ha
    linarith

private theorem lintegral_exponential (k : ℝ) (hk : 0 < k) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-k*t))) = ENNReal.ofReal (1/k) := by
  have hi := integrableOn_exp_mul_Ioi (a := -k) (neg_lt_zero.mpr hk) 0
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun t => (Real.exp_pos _).le))]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hk)]
  simp

private theorem baseline_integral :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t))) = (1 : ℝ≥0∞) := by
  simpa using lintegral_exponential 1 (by norm_num)

private theorem baseline_le (X : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t) ≤ stateY X t := by
  have hA : 0 ≤ accumulation X t :=
    intervalIntegral.integral_nonneg_of_forall ht (fun s => sq_nonneg (X s))
  exact Real.exp_le_exp.mpr (le_add_of_nonneg_right hA)

private theorem performance_exact (X : ℝ → ℝ) (hX : Continuous X) :
    (1 : ℝ≥0∞) ≤ performance X ∧
      (performance X = 1 ↔ ∀ t, 0 ≤ t → X t = 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-t))
  let g (t : ℝ) := ENNReal.ofReal (stateY X t)
  have hf : Measurable f := (Real.continuous_exp.comp continuous_id.neg).measurable.ennreal_ofReal
  have hg : Measurable g := (continuousY X hX).measurable.ennreal_ofReal
  have hF : (∫⁻ t, f t ∂μ) = 1 := baseline_integral
  have hG : (∫⁻ t, g t ∂μ) = performance X := rfl
  have hle : f ≤ᵐ[μ] g := by
    have hmem : ∀ᵐ t ∂μ, t ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
    exact hmem.mono (fun t ht => ENNReal.ofReal_le_ofReal (baseline_le X t ht.le))
  refine ⟨by simpa only [hF,hG] using lintegral_mono_ae hle, ?_⟩
  constructor
  · intro hperf
    have hsub : (∫⁻ t, g t-f t ∂μ) = 0 := by
      rw [lintegral_sub hf (by rw [hF]; simp) hle, hF,hG,hperf]
      simp
    have heq₀ := (lintegral_eq_zero_iff (hg.sub hf)).mp hsub
    have heq : (fun t => stateY X t) =ᵐ[μ] (fun t => Real.exp (-t)) := by
      filter_upwards [hle,heq₀] with t hl hz
      have he : g t=f t := le_antisymm (tsub_eq_zero_iff_le.mp hz) hl
      have h := congrArg ENNReal.toReal he
      have hy : 0 ≤ stateY X t := (Real.exp_pos _).le
      simpa only [g,f,ENNReal.toReal_ofReal hy,ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
    have hp : EqOn (stateY X) (fun t => Real.exp (-t)) (Ioi (0:ℝ)) :=
      Measure.eqOn_open_of_ae_eq heq isOpen_Ioi (continuousY X hX).continuousOn
        (Real.continuous_exp.comp continuous_id.neg).continuousOn
    intro s hs
    by_contra hn
    let t := s+1
    have ht : 0 < t := by dsimp [t]; linarith
    have hA : 0 < accumulation X t := by
      apply intervalIntegral.integral_pos ht (hX.pow 2).continuousOn (fun z _ => sq_nonneg (X z))
      exact ⟨s,⟨hs, by dsimp [t]; linarith⟩, sq_pos_of_ne_zero hn⟩
    have hlt : Real.exp (-t) < stateY X t :=
      Real.exp_lt_exp.mpr (lt_add_of_pos_right _ hA)
    exact hlt.ne ((hp ht).symm)
  · intro hz
    have he (t : ℝ) (ht : 0 < t) : stateY X t = Real.exp (-t) := by
      have hA : accumulation X t = 0 := by
        unfold accumulation
        rw [intervalIntegral.integral_of_le ht.le]
        rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0)
          (fun s hs => by simp [hz s hs.1.le])]
        simp
      simp [stateY,hA]
    have hmem : ∀ᵐ t ∂μ, t ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
    have hae : g =ᵐ[μ] f := hmem.mono (fun t ht => congrArg ENNReal.ofReal (he t ht))
    rw [← hG, lintegral_congr_ae hae, hF]

private theorem trajectory_exact (X u : ℝ → ℝ) (h : trajectory X u) :
    (performance X = 1 → ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), u t = 1/2) ∧
    (bangBang u → (1 : ℝ≥0∞) < performance X) := by
  obtain ⟨hX,_,_,hu⟩ := h
  obtain ⟨hcost,heq⟩ := performance_exact X hX
  have huniq (hperf : performance X = 1) :
      ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), u t = 1/2 := by
    have hz := heq.mp hperf
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi, hu]
      with t (ht : 0 < t) hderiv
    have hmem : ∀ᶠ s in 𝓝 t, s ∈ Ioi (0:ℝ) := Ioi_mem_nhds ht
    have hf : X =ᶠ[𝓝 t] fun _ => 0 := hmem.mono (fun s hs => hz s hs.le)
    have h0 : HasDerivAt X 0 t := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hf
    linarith [hderiv.2.unique h0]
  refine ⟨huniq, ?_⟩
  intro hb
  apply lt_of_le_of_ne hcost
  intro hcon
  have hf : ∀ᵐ _ : ℝ ∂volume.restrict (Ioi (0:ℝ)), False := by
    filter_upwards [huniq hcon.symm, hb] with t h₁ h₂
    rcases h₂ with h₂|h₂ <;> linarith
  have hz := ae_restrict_eq_bot.mp (eventually_false_iff_eq_bot.mp hf)
  simp only [Real.volume_Ioi, ENNReal.top_ne_zero] at hz

private theorem constant_optimum :
    trajectory (fun _ => 0) (fun _ => 1/2) ∧ performance (fun _ => 0) = 1 := by
  refine ⟨⟨continuous_const,rfl,fun t ht => by norm_num, ?_⟩, ?_⟩
  · exact Eventually.of_forall (fun t => ⟨by norm_num, by simpa using hasDerivAt_const t (0:ℝ)⟩)
  · exact (performance_exact _ continuous_const).2.mpr (fun _ _ => rfl)

private theorem amplitude_bound (X : ℝ → ℝ) (r : ℝ) (hX : Continuous X)
    (hr : 0 ≤ r) (hr' : r < 1) (hx : ∀ t, 0 ≤ t → |X t| ≤ r) :
    performance X ≤ ENNReal.ofReal (1/(1-r^2)) := by
  have hrate : 0 < 1-r^2 := by
    have h := mul_pos (sub_pos.mpr hr') (by linarith : 0 < 1+r)
    nlinarith only [h]
  rw [← lintegral_exponential _ hrate]
  apply lintegral_mono_ae
  have hmem : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), t ∈ Ioi (0:ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  filter_upwards [hmem] with t ht
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have ha := accumulation_bound X hX r t ht.le (fun s hs => hx s hs.1)
  change -t+accumulation X t ≤ -(1-r^2)*t
  nlinarith only [ha]

private theorem oscillation_derivative (r t : ℝ) (hr : 0 < r)
    (hs : Real.sin (frequency r*t) ≠ 0) :
    HasDerivAt (oscillatingState r) (oscillatingControl r t-1/2) t := by
  let k := frequency r
  have hminus : Real.cos (k*t) ≠ -1 := fun h =>
    hs (Real.sin_eq_zero_iff_cos_eq.2 (Or.inr h))
  have hplus : Real.cos (k*t) ≠ 1 := fun h =>
    hs (Real.sin_eq_zero_iff_cos_eq.2 (Or.inl h))
  have hcos : HasDerivAt (fun s => Real.cos (k*s)) (-Real.sin (k*t)*k) t :=
    (hasDerivAt_const_mul k).cos
  have harc := (Real.hasDerivAt_arccos hminus hplus).comp t hcos
  have hraw := harc.const_mul (r/Real.pi)
  have he :
      (r/Real.pi)*(-(1/Real.sqrt (1-(Real.cos (k*t))^2)))*(-Real.sin (k*t)*k) =
        oscillatingControl r t-1/2 := by
    rw [← Real.abs_sin_eq_sqrt_one_sub_cos_sq]
    let s := Real.sin (k*t)
    have hs' : s ≠ 0 := hs
    have hk : (r/Real.pi)*k = (1/2:ℝ) := by
      dsimp [k,frequency]
      field_simp [Real.pi_pos.ne',hr.ne']
    change (r/Real.pi)*(-(1/|s|))*(-s*k) = (if 0 < s then 1 else 0)-1/2
    have hfactor : (r/Real.pi)*(-(1/|s|))*(-s*k) = ((r/Real.pi)*k)*(s/|s|) := by
      ring
    rw [hfactor,hk]
    rcases lt_or_gt_of_ne hs' with hneg | hpos
    · rw [if_neg (not_lt_of_ge hneg.le), abs_of_neg hneg]
      field_simp [hs']; norm_num
    · rw [if_pos hpos, abs_of_pos hpos, div_self hs']
      norm_num
  change HasDerivAt (fun t => (r/Real.pi)*Real.arccos (Real.cos (k*t))) _ t
  rw [← he]
  simpa only [Function.comp_apply, mul_assoc] using hraw

private theorem oscillations (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    trajectory (oscillatingState r) (oscillatingControl r) ∧
    bangBang (oscillatingControl r) ∧
    (1 : ℝ≥0∞) < performance (oscillatingState r) ∧
    performance (oscillatingState r) ≤ ENNReal.ofReal (1/(1-r^2)) := by
  have hcont : Continuous (oscillatingState r) := by
    unfold oscillatingState
    exact continuous_const.mul
      (Real.continuous_arccos.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hX (t : ℝ) : oscillatingState r t ∈ Icc 0 r := by
    unfold oscillatingState
    have hrπ := div_nonneg hr.le Real.pi_pos.le
    refine ⟨mul_nonneg hrπ (Real.arccos_nonneg _), ?_⟩
    calc
      _ ≤ (r/Real.pi)*Real.pi := mul_le_mul_of_nonneg_left (Real.arccos_le_pi _) hrπ
      _ = _ := div_mul_cancel₀ _ Real.pi_pos.ne'
  have hnonzero : frequency r ≠ 0 := (div_pos Real.pi_pos (by positivity)).ne'
  have hnull : {t : ℝ | Real.sin (frequency r*t) = 0}.Countable := by
    apply (Set.countable_range (fun n : ℤ => ((n : ℝ)*Real.pi)/frequency r)).mono
    intro t ht
    obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.1 ht
    refine ⟨n, (div_eq_iff hnonzero).2 ?_⟩
    simpa [mul_comm] using hn
  have hcontrol (t : ℝ) : oscillatingControl r t=0 ∨ oscillatingControl r t=1 := by
    unfold oscillatingControl
    split <;> simp
  have hb : bangBang (oscillatingControl r) := Eventually.of_forall hcontrol
  have htraj : trajectory (oscillatingState r) (oscillatingControl r) := by
    refine ⟨hcont,by simp [oscillatingState],fun t _ => ⟨(hX t).1,(hX t).2.trans hr'.le⟩,?_⟩
    filter_upwards [hnull.ae_notMem (volume.restrict (Ioi (0:ℝ)))] with t ht
    refine ⟨?_,oscillation_derivative r t hr ht⟩
    rcases hcontrol t with h | h <;> norm_num [h]
  refine ⟨htraj,hb,(trajectory_exact _ _ htraj).2 hb,amplitude_bound _ _ hcont hr.le hr' ?_⟩
  intro t _
  rw [abs_of_nonneg (hX t).1]
  exact (hX t).2

private theorem approximate_bang (ε : ℝ) (hε : 0 < ε) :
    ∃ X u : ℝ → ℝ, trajectory X u ∧ bangBang u ∧
      (1 : ℝ≥0∞) < performance X ∧ performance X ≤ ENNReal.ofReal (1+ε) := by
  let r := ε/(2*(1+ε))
  have h₁ : 0 < 1+ε := by linarith
  have hd : 0 < 2*(1+ε) := by positivity
  have hr : 0 < r := div_pos hε hd
  have hr' : r < 1 := (div_lt_iff₀ hd).2 (by linarith)
  have hrE : r*(1+ε)=ε/2 := by
    dsimp [r]
    field_simp [h₁.ne']
  have hrsq : r^2 ≤ r := by
    have h := mul_nonneg hr.le (sub_nonneg.mpr hr'.le)
    nlinarith only [h]
  have hrate : 0 < 1-r^2 := by linarith
  have hrel := mul_le_mul_of_nonneg_right hrsq h₁.le
  have hbound : 1/(1-r^2) ≤ 1+ε :=
    (div_le_iff₀ hrate).2 (by nlinarith only [hrel,hrE,hε])
  obtain ⟨ht,hb,hlo,hhi⟩ := oscillations r hr hr'
  exact ⟨_,_,ht,hb,hlo,hhi.trans (ENNReal.ofReal_le_ofReal hbound)⟩

end InteriorControl

theorem OMA.solution : type_of% @OMA.S_mo_295591.main :=
  ⟨InteriorControl.state_equation, InteriorControl.performance_exact,
    InteriorControl.trajectory_exact, InteriorControl.constant_optimum,
    InteriorControl.amplitude_bound, InteriorControl.oscillations, InteriorControl.approximate_bang⟩
