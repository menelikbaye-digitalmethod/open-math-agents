import OMAStatements.S_mo_132076
open MeasureTheory Filter Set Topology
namespace Heat132

noncomputable def avg (z : ℝ) := ∫ s in (0:ℝ)..1, Real.exp (- |z / s|)
noncomputable def prim (q : ℝ) := ∫ s in (0:ℝ)..q, expNegInvGlue s
noncomputable def scale (x t : ℝ) := x*t/(2*(1-x))
noncomputable def sol (x t : ℝ) := x + x*t*avg (2*(1-x)/(x*t))

lemma avg_cont : Continuous avg := by
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => 1)
  · intro z
    exact (by fun_prop : Measurable (fun s : ℝ => Real.exp (- |z / s|))).aestronglyMeasurable
  · intro z
    exact .of_forall fun s _ => by simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · exact intervalIntegrable_const
  · exact .of_forall fun s _ => by fun_prop

lemma avg_bounds (z : ℝ) : 0 ≤ avg z ∧ avg z ≤ 1 := by
  constructor
  · exact intervalIntegral.integral_nonneg (by norm_num) (fun s _ => (Real.exp_pos _).le)
  · have hi : IntegrableOn (fun s : ℝ => Real.exp (- |z / s|)) (Ioc 0 1) := by
      apply Integrable.mono' (g := fun _ => (1:ℝ)) (integrableOn_const (by simp))
      · exact (by fun_prop : Measurable (fun s : ℝ => Real.exp (- |z / s|))).aestronglyMeasurable
      · exact .of_forall fun s => by simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hm := intervalIntegral.integral_mono_on (a := (0:ℝ)) (b := 1) (by norm_num)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hi)
      (intervalIntegrable_const (c := (1:ℝ)))
      (fun s _ => (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (z/s)))))
    simpa [avg] using hm

lemma sol_cont : Continuous (fun p : ℝ × ℝ => sol p.1 p.2) := by
  apply Continuous.add continuous_fst
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.1*p.2 = 0
  · change Tendsto _ _ (𝓝 (p.1*p.2*_))
    rw [hp, zero_mul]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun q : ℝ × ℝ => -|q.1*q.2|) (h := fun q : ℝ × ℝ => |q.1*q.2|)
    · have h : Tendsto (fun q : ℝ × ℝ => -|q.1*q.2|) (𝓝 p) (𝓝 (-|p.1*p.2|)) :=
        (show Continuous (fun q : ℝ × ℝ => -|q.1*q.2|) by fun_prop).continuousAt
      simpa only [hp, abs_zero, neg_zero] using h
    · simpa only [Pi.neg_apply, Pi.mul_apply, Function.comp_apply, hp, abs_zero, neg_zero] using ((continuous_fst.mul continuous_snd).abs.continuousAt (x := p)).tendsto
    all_goals
      apply Filter.Eventually.of_forall
      intro q
      have hb := avg_bounds (2*(1-q.1)/(q.1*q.2))
      have hle : |q.1*q.2*avg (2*(1-q.1)/(q.1*q.2))| ≤ |q.1*q.2| := by
        rw [abs_mul, abs_of_nonneg hb.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hb.2
      first | exact (abs_le.mp hle).1 | exact (abs_le.mp hle).2
  · exact ((continuous_fst.mul continuous_snd).continuousAt).mul
      (avg_cont.continuousAt.comp (by fun_prop))

lemma prim_der (q : ℝ) : HasDerivAt prim (expNegInvGlue q) q := by
  have hc := (expNegInvGlue.contDiff (n := 1)).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma prim_pos {q : ℝ} (hq : 0 < q) : 0 < prim q :=
  intervalIntegral.integral_pos hq (expNegInvGlue.contDiff (n:=1)).continuous.continuousOn
    (fun s _ => expNegInvGlue.nonneg s) ⟨q, ⟨hq.le, le_rfl⟩, expNegInvGlue.pos_of_pos hq⟩

lemma eval_sol {x t : ℝ} (hx : x ∈ Ioo 0 1) (ht : 0 < t) :
    sol x t = x+2*(1-x)*prim (scale x t) := by
  have hB : 0 < 1-x := sub_pos.mpr hx.2
  have hx0 := hx.1
  have hq : 0 < scale x t := div_pos (mul_pos hx0 ht) (by positivity)
  have he : avg (2*(1-x)/(x*t)) = ∫ s in (0:ℝ)..1, expNegInvGlue (s * scale x t) := by
    apply intervalIntegral.integral_congr_uIoo
    intro s hs
    rw [uIoo_of_le (by norm_num)] at hs
    have hs0 := hs.1
    have hz : 0 ≤ 2*(1-x)/(x*t)/s := by positivity
    simp only [abs_of_nonneg hz, expNegInvGlue, if_neg (not_le.mpr (mul_pos hs0 hq))]
    congr 1
    dsimp [scale]
    field_simp
    <;> ring
  rw [sol, he, intervalIntegral.integral_comp_mul_right _ hq.ne']
  simp only [zero_mul,one_mul,smul_eq_mul]
  unfold prim scale
  field_simp
  <;> ring

end Heat132
namespace Heat132

noncomputable def dx (x t : ℝ) := 1-2*prim (scale x t) + t/(1-x)*expNegInvGlue (scale x t)
noncomputable def dxx (x t : ℝ) := 2*expNegInvGlue (scale x t)/(x^2*(1-x))
noncomputable def dt (x t : ℝ) := x*expNegInvGlue (scale x t)

lemma scala_x {x : ℝ} (hx : x < 1) (t : ℝ) :
    HasDerivAt (fun z => scale z t) (t/(2*(1-x)^2)) x := by
  have hb : 1-x ≠ 0 := (sub_pos.mpr hx).ne'
  have h := ((hasDerivAt_id x).mul_const t).div (((hasDerivAt_id x).const_sub 1).const_mul 2)
    (by change 2*(1-x) ≠ 0; positivity)
  convert! h using 1 <;> dsimp <;> field_simp <;> ring

lemma scala_t {x : ℝ} (t : ℝ) :
    HasDerivAt (scale x) (x/(2*(1-x))) t := by
  change HasDerivAt (fun z : ℝ => x*z/(2*(1-x))) _ t
  simpa using (((hasDerivAt_id t).const_mul x).div_const (2*(1-x)))

lemma der_x {x t : ℝ} (hx : x ∈ Ioo 0 1) (ht : 0 < t) :
    HasDerivAt (fun z => sol z t) (dx x t) x := by
  have hb := (sub_pos.mpr hx.2).ne'
  have h := (hasDerivAt_id x).add <| (((hasDerivAt_id x).const_sub 1).const_mul 2).mul
    ((prim_der _).comp x (scala_x hx.2 t))
  apply HasDerivAt.congr_of_eventuallyEq (f := fun z => z+2*(1-z)*prim (scale z t)) _ ?_
  · convert! h using 1 <;> dsimp [dx] <;> field_simp <;> ring
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz using eval_sol hz ht

lemma der_t {x t : ℝ} (hx : x ∈ Ioo 0 1) (ht : 0 < t) :
    HasDerivAt (sol x) (dt x t) t := by
  have hb := (sub_pos.mpr hx.2).ne'
  have h := (((prim_der _).comp t (scala_t (x:=x) t)).const_mul (2*(1-x))).const_add x
  apply HasDerivAt.congr_of_eventuallyEq (f := fun z => x+2*(1-x)*prim (scale x z)) _ ?_
  · convert! h using 1 <;> dsimp [dt] <;> field_simp <;> ring
  · filter_upwards [lt_mem_nhds ht] with z hz using eval_sol hx hz

lemma der_xx {x t : ℝ} (hx : x ∈ Ioo 0 1) (ht : 0 < t) :
    HasDerivAt (fun z => dx z t) (dxx x t) x := by
  have hb := (sub_pos.mpr hx.2).ne'
  have hx0 := hx.1.ne'
  have hs := scala_x hx.2 t
  have he (q : ℝ) : HasDerivAt expNegInvGlue ((q⁻¹)^2 * expNegInvGlue q) q := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 q
  have h := ((((prim_der _).comp x hs).const_mul 2).const_sub 1).add <|
    ((hasDerivAt_const x t).div ((hasDerivAt_id x).const_sub 1) hb).mul ((he _).comp x hs)
  convert! h using 1 <;> dsimp [dxx, scale] <;> field_simp <;> ring

end Heat132

open Heat132 in
theorem OMA.solution : type_of% @OMA.S_mo_132076.main := by
  let Ω := (Set.Ioo (0:ℝ) 1).prod (Set.Ioo (0:ℝ) 1)
  have hsc : ContinuousOn (fun p : ℝ × ℝ => scale p.1 p.2) Ω := by
    unfold scale
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro p hp
    have h := (sub_pos.mpr hp.1.2).ne'
    positivity
  have hpr := (fun q => (prim_der q).continuousAt)
  have hpc : Continuous prim := continuous_iff_continuousAt.mpr hpr
  have hec := (expNegInvGlue.contDiff (n:=1)).continuous
  have hE := hec.comp_continuousOn hsc
  have hF := hpc.comp_continuousOn hsc
  have hx : ∀ p ∈ Ω, (1:ℝ)-p.1 ≠ 0 := fun _ hp => (sub_pos.mpr hp.1.2).ne'
  refine ⟨fun p => sol p.1 p.2, fun p => dx p.1 p.2, fun p => dxx p.1 p.2,
    fun p => dt p.1 p.2, sol_cont.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuousOn_const.sub (continuousOn_const.mul hF)).add
      ((continuous_snd.continuousOn.div (continuousOn_const.sub continuous_fst.continuousOn) hx).mul hE))
  · apply (continuousOn_const.mul hE).div (by fun_prop)
    intro p hp
    exact mul_ne_zero (pow_ne_zero _ hp.1.1.ne') (hx p hp)
  · exact continuous_fst.continuousOn.mul hE
  · intro p hp
    refine ⟨der_x hp.1 hp.2.1, der_xx hp.1 hp.2.1, der_t hp.1 hp.2.1, ?_⟩
    have h := hx p hp
    have h' := hp.1.1.ne'
    dsimp [dt, dxx]
    field_simp
    <;> ring
  · intro x _; simp [sol]
  · intro t _; simp [sol]
  · let m : ℝ := 1/2
    have hm : m ∈ Ioo 0 1 := by norm_num [m]
    refine ⟨(m,m), ⟨hm, hm⟩, ?_⟩
    change sol m m ≠ m
    rw [eval_sol hm hm.1]
    have hq : 0 < scale m m := by norm_num [scale, m]
    have hp := prim_pos hq
    have hb := sub_pos.mpr hm.2
    linarith [mul_pos (show 0 < 2*(1-m) by linarith) hp]
