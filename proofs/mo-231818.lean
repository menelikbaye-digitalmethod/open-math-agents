import OMAStatements.S_mo_231818
import Mathlib

open MeasureTheory Set Filter Topology

namespace MO231818

open OMA.S_mo_231818

/-- The derivative of `K a z` in the variance `a`. -/
noncomputable def Ka (a z : ℝ) : ℝ := K a z * (z ^ 2 / (2 * a ^ 2) - 1 / (2 * a))

lemma K_continuous (a : ℝ) : Continuous (fun z => K a z) := by
  unfold K
  fun_prop

lemma Ka_continuous (a : ℝ) : Continuous (fun z => Ka a z) := by
  unfold Ka
  have := K_continuous a
  fun_prop

lemma K_hasDerivAt_a {a : ℝ} (ha : 0 < a) (z : ℝ) :
    HasDerivAt (fun a => K a z) (Ka a z) a := by
  have hs : 0 < Real.sqrt (2 * Real.pi * a) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (2 * Real.pi * a) ^ 2 = 2 * Real.pi * a := Real.sq_sqrt (by positivity)
  have h1 : HasDerivAt (fun a : ℝ => -(z ^ 2) / (2 * a)) (z ^ 2 / (2 * a ^ 2)) a := by
    have h := ((hasDerivAt_id a).const_mul (2 : ℝ)).inv (by simpa using ha.ne')
    have h' := h.const_mul (-(z ^ 2))
    refine (h'.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun b => ?_)
    · simp only [id]
      field_simp
    · simp [div_eq_mul_inv]
  have h2 : HasDerivAt (fun a : ℝ => Real.sqrt (2 * Real.pi * a))
      (2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * a))) a := by
    have h := ((hasDerivAt_id a).const_mul (2 * Real.pi)).sqrt (by simpa using (by positivity))
    simpa using h
  have h3 := (h1.exp.div h2 hs.ne')
  unfold Ka K
  refine h3.congr_deriv ?_
  generalize Real.sqrt (2 * Real.pi * a) = s at hs hsq
  have hpi : Real.pi = s ^ 2 / (2 * a) := by
    field_simp
    linarith
  rw [hpi]
  field_simp

lemma K_hasDerivAt_y (a x y : ℝ) :
    HasDerivAt (fun y => K a (x - y)) (K a (x - y) * ((x - y) / a)) y := by
  unfold K
  have h0 : HasDerivAt (fun y : ℝ => x - y) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub x
  have h1 : HasDerivAt (fun y : ℝ => -((x - y) ^ 2) / (2 * a)) ((x - y) / a) y := by
    have h := ((h0.pow 2).neg).div_const (2 * a)
    refine h.congr_deriv ?_
    by_cases ha : a = 0
    · simp [ha]
    · field_simp
      ring
  have h2 := (h1.exp).div_const (Real.sqrt (2 * Real.pi * a))
  refine h2.congr_deriv ?_
  ring

lemma K_hasDerivAt_yy {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    HasDerivAt (fun y => K a (x - y) * ((x - y) / a)) (2 * Ka a (x - y)) y := by
  have h0 : HasDerivAt (fun y : ℝ => (x - y) / a) (-1 / a) y := by
    have : HasDerivAt (fun y : ℝ => x - y) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub x
    exact this.div_const a
  have h := (K_hasDerivAt_y a x y).mul h0
  refine h.congr_deriv ?_
  unfold Ka
  field_simp
  ring

/-- Two integrations by parts in the space variable. -/
lemma ibp {h h' h'' : ℝ → ℝ} (hc : Continuous h) (hc' : Continuous h') (hc'' : Continuous h'')
    (hs : HasCompactSupport h) (hs' : HasCompactSupport h') (hs'' : HasCompactSupport h'')
    (hd : ∀ y, HasDerivAt h (h' y) y) (hd' : ∀ y, HasDerivAt h' (h'' y) y)
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ y, h'' y * K a (x - y) = 2 * ∫ y, h y * Ka a (x - y) := by
  have ck : Continuous (fun y => K a (x - y)) :=
    (K_continuous a).comp (continuous_const.sub continuous_id)
  have ck' : Continuous (fun y => K a (x - y) * ((x - y) / a)) := by fun_prop
  have cka : Continuous (fun y => Ka a (x - y)) :=
    (Ka_continuous a).comp (continuous_const.sub continuous_id)
  have e1 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun y => K a (x - y)) (v := h') (v' := h'')
    (u' := fun y => K a (x - y) * ((x - y) / a))
    (fun y _ => K_hasDerivAt_y a x y) (fun y _ => hd' y)
    ((ck.mul hc'').integrable_of_hasCompactSupport (HasCompactSupport.mul_left hs''))
    ((ck'.mul hc').integrable_of_hasCompactSupport (HasCompactSupport.mul_left hs'))
    ((ck.mul hc').integrable_of_hasCompactSupport (HasCompactSupport.mul_left hs'))
  have e2 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun y => K a (x - y) * ((x - y) / a)) (v := h) (v' := h')
    (u' := fun y => 2 * Ka a (x - y))
    (fun y _ => K_hasDerivAt_yy ha x y) (fun y _ => hd y)
    ((ck'.mul hc').integrable_of_hasCompactSupport (HasCompactSupport.mul_left hs'))
    (((continuous_const.mul cka).mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hs))
    ((ck'.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hs))
  calc ∫ y, h'' y * K a (x - y) = ∫ y, K a (x - y) * h'' y := by
        congr 1; ext y; ring
    _ = ∫ y, 2 * Ka a (x - y) * h y := by rw [e1, e2, neg_neg]
    _ = ∫ y, 2 * (h y * Ka a (x - y)) := by congr 1; ext y; ring
    _ = 2 * ∫ y, h y * Ka a (x - y) := integral_const_mul _ _

lemma K_le {δ a : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (z : ℝ) :
    |K a z| ≤ 1 / Real.sqrt (2 * Real.pi * δ) := by
  unfold K
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs : 0 < Real.sqrt (2 * Real.pi * δ) := Real.sqrt_pos.mpr (by positivity)
  have hs' : Real.sqrt (2 * Real.pi * δ) ≤ Real.sqrt (2 * Real.pi * a) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have ha0 : 0 < a := lt_of_lt_of_le hδ ha
  rw [abs_of_nonneg (by positivity)]
  have he : Real.exp (-(z ^ 2) / (2 * a)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ z ^ 2 / (2 * a) := by positivity
    rw [neg_div]; linarith
  calc Real.exp (-(z ^ 2) / (2 * a)) / Real.sqrt (2 * Real.pi * a)
      ≤ 1 / Real.sqrt (2 * Real.pi * a) :=
        div_le_div_of_nonneg_right he (Real.sqrt_nonneg _)
    _ ≤ 1 / Real.sqrt (2 * Real.pi * δ) := one_div_le_one_div_of_le hs hs'

lemma Ka_le {δ a : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (z : ℝ) :
    |Ka a z| ≤ 1 / Real.sqrt (2 * Real.pi * δ) * (z ^ 2 / (2 * δ ^ 2) + 1 / (2 * δ)) := by
  unfold Ka
  have ha0 : 0 < a := lt_of_lt_of_le hδ ha
  rw [abs_mul]
  have h1 : z ^ 2 / (2 * a ^ 2) ≤ z ^ 2 / (2 * δ ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have h2 : 1 / (2 * a) ≤ 1 / (2 * δ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 : 0 ≤ z ^ 2 / (2 * a ^ 2) := by positivity
  have h4 : 0 ≤ 1 / (2 * a) := by positivity
  have h5 : |z ^ 2 / (2 * a ^ 2) - 1 / (2 * a)| ≤ z ^ 2 / (2 * δ ^ 2) + 1 / (2 * δ) := by
    rw [abs_le]; constructor <;> linarith
  exact mul_le_mul (K_le hδ ha z) h5 (abs_nonneg _) (by positivity)

/-- Differentiation under the integral sign in the time variable. -/
lemma hasDerivAt_conv {h : ℝ → ℝ} (hc : Continuous h) (hs : HasCompactSupport h)
    {T t : ℝ} (ht : t < T) (x : ℝ) :
    HasDerivAt (fun s => ∫ y, h y * K (T - s) (x - y))
      (∫ y, h y * (-Ka (T - t) (x - y))) t := by
  set δ : ℝ := (T - t) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have ck : ∀ a, Continuous (fun y => K a (x - y)) := fun a =>
    (K_continuous a).comp (continuous_const.sub continuous_id)
  have cka : ∀ a, Continuous (fun y => Ka a (x - y)) := fun a =>
    (Ka_continuous a).comp (continuous_const.sub continuous_id)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s y => h y * K (T - s) (x - y))
    (F' := fun s y => h y * (-Ka (T - s) (x - y)))
    (bound := fun y => |h y| * (1 / Real.sqrt (2 * Real.pi * δ) *
      ((x - y) ^ 2 / (2 * δ ^ 2) + 1 / (2 * δ))))
    (x₀ := t) (s := Metric.ball t δ) (Metric.ball_mem_nhds t hδ)
    (Eventually.of_forall fun s => (hc.mul (ck _)).aestronglyMeasurable)
    ((hc.mul (ck _)).integrable_of_hasCompactSupport (HasCompactSupport.mul_right hs))
    ((hc.mul (cka _).neg).aestronglyMeasurable)
    (Eventually.of_forall fun y s hsb => ?_)
    ?_
    (Eventually.of_forall fun y s hsb => ?_)
  · exact key.2
  · have hsa : δ ≤ T - s := by
      have := abs_lt.mp (Real.dist_eq s t ▸ Metric.mem_ball.mp hsb)
      rw [hδdef] at this ⊢
      linarith [this.1, this.2]
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (Ka_le hδ hsa _) (abs_nonneg _)
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact HasCompactSupport.mul_right hs.abs
  · have hsa : 0 < T - s := by
      have := abs_lt.mp (Real.dist_eq s t ▸ Metric.mem_ball.mp hsb)
      rw [hδdef] at this
      linarith [this.1, this.2]
    have h1 : HasDerivAt (fun s : ℝ => T - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub T
    have h2 : HasDerivAt (fun s : ℝ => K (T - s) (x - y)) (Ka (T - s) (x - y) * (-1)) s :=
      (K_hasDerivAt_a hsa (x - y)).comp s h1
    have h3 := h2.const_mul (h y)
    refine h3.congr_deriv ?_
    ring

lemma deriv_eventuallyEq_zero {g : ℝ → ℝ} {c x : ℝ} (hg : g =ᶠ[𝓝 x] fun _ => c) :
    deriv g =ᶠ[𝓝 x] fun _ => 0 := by
  have := hg.deriv
  simpa using this

/-- The space profile. -/
noncomputable def φb : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The time profile. -/
noncomputable def ψb : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- The counterexample `g_t - g_xx / 2` with `g (y, t) = φ y * ψ t`. -/
noncomputable def ρ (y t : ℝ) : ℝ :=
  φb y * deriv ψb t - 1 / 2 * deriv (deriv φb) y * ψb t

lemma φ_smooth : ContDiff ℝ (⊤ : ℕ∞) (φb : ℝ → ℝ) := φb.contDiff
lemma ψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (ψb : ℝ → ℝ) := ψb.contDiff
lemma φ'_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv φb) := (contDiff_infty_iff_deriv.mp φ_smooth).2
lemma φ''_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv φb)) :=
  (contDiff_infty_iff_deriv.mp φ'_smooth).2
lemma ψ'_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv ψb) := (contDiff_infty_iff_deriv.mp ψ_smooth).2

lemma φ_zero {y : ℝ} (hy : y ∉ Icc (-1 : ℝ) 1) :
    φb y = 0 ∧ deriv (deriv φb) y = 0 := by
  have hy' : y ∉ tsupport (φb : ℝ → ℝ) := by
    rw [φb.tsupport_eq]
    intro hmem
    apply hy
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have h2 : |y| ≤ 1 / 2 := hmem
    have := abs_le.mp h2
    constructor <;> linarith [this.1, this.2]
  have h0 : (φb : ℝ → ℝ) =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hy'
  have h1 := deriv_eventuallyEq_zero h0
  have h2 := deriv_eventuallyEq_zero h1
  exact ⟨h0.self_of_nhds, h2.self_of_nhds⟩

lemma ψ_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) : ψb t = 0 ∧ deriv ψb t = 0 := by
  have ht' : t ∉ tsupport (ψb : ℝ → ℝ) := by
    rw [ψb.tsupport_eq]
    intro hmem
    apply ht
    rw [Metric.mem_closedBall, Real.dist_eq] at hmem
    have h2 : |t - 1 / 2| ≤ 1 / 4 := hmem
    have := abs_le.mp h2
    constructor <;> linarith [this.1, this.2]
  have h0 : (ψb : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp ht'
  have h1 := deriv_eventuallyEq_zero h0
  exact ⟨h0.self_of_nhds, h1.self_of_nhds⟩

lemma ρ_admissible : Admissible ρ := by
  refine ⟨?_, fun y t hne => ?_⟩
  · unfold ρ
    have h1 := φ_smooth
    have h2 := ψ_smooth
    have h3 := φ''_smooth
    have h4 := ψ'_smooth
    fun_prop
  · by_contra hcon
    apply hne
    unfold ρ
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · have ht : t ∉ Icc (0 : ℝ) 1 := fun ht => hcon ⟨hy, ht⟩
      rw [(ψ_zero ht).1, (ψ_zero ht).2]
      ring
    · rw [(φ_zero hy).1, (φ_zero hy).2]
      ring

lemma ρ_ne_zero : ρ ≠ fun _ _ => 0 := by
  intro h
  have hφ0 : φb (0 : ℝ) = 1 := φb.one_of_mem_closedBall (Metric.mem_closedBall_self φb.rIn_pos.le)
  have hφ'' : deriv (deriv φb) (0 : ℝ) = 0 := by
    have h0 : (φb : ℝ → ℝ) =ᶠ[𝓝 0] fun _ => 1 := φb.eventuallyEq_one
    exact (deriv_eventuallyEq_zero (deriv_eventuallyEq_zero h0)).self_of_nhds
  have hd : ∀ t, deriv ψb t = 0 := by
    intro t
    have := congrFun (congrFun h 0) t
    unfold ρ at this
    rw [hφ0, hφ''] at this
    simpa using this
  have hconst := is_const_of_deriv_eq_zero (ψ_smooth.differentiable (by simp)) hd (1 / 2) 0
  have e1 : ψb (1 / 2 : ℝ) = 1 :=
    ψb.one_of_mem_closedBall (Metric.mem_closedBall_self ψb.rIn_pos.le)
  have e2 : ψb (0 : ℝ) = 0 := by
    apply ψb.zero_of_le_dist
    rw [Real.dist_eq]
    show (1 / 4 : ℝ) ≤ |0 - 1 / 2|
    rw [abs_of_nonpos (by norm_num)]
    norm_num
  rw [e1, e2] at hconst
  exact one_ne_zero hconst

lemma f_ρ {T : ℝ} (hT : 1 < T) (x : ℝ) : f ρ T x = 0 := by
  have hφc : Continuous (φb : ℝ → ℝ) := φb.continuous
  have hφ'c : Continuous (deriv φb) := φ'_smooth.continuous
  have hφ''c : Continuous (deriv (deriv φb)) := φ''_smooth.continuous
  have hφs : HasCompactSupport (φb : ℝ → ℝ) := φb.hasCompactSupport
  have hφ's : HasCompactSupport (deriv φb) := hφs.deriv
  have hφ''s : HasCompactSupport (deriv (deriv φb)) := hφ's.deriv
  have hφd : ∀ y, HasDerivAt (φb : ℝ → ℝ) (deriv φb y) y := fun y =>
    (φ_smooth.differentiable (by simp) y).hasDerivAt
  have hφ'd : ∀ y, HasDerivAt (deriv φb) (deriv (deriv φb) y) y := fun y =>
    (φ'_smooth.differentiable (by simp) y).hasDerivAt
  have hψd : ∀ t, HasDerivAt (ψb : ℝ → ℝ) (deriv ψb t) t := fun t =>
    (ψ_smooth.differentiable (by simp) t).hasDerivAt
  have ck : ∀ a, Continuous (fun y => K a (x - y)) := fun a =>
    (K_continuous a).comp (continuous_const.sub continuous_id)
  set A : ℝ → ℝ := fun s => ∫ y, φb y * K (T - s) (x - y) with hA
  set A' : ℝ → ℝ := fun s => ∫ y, φb y * (-Ka (T - s) (x - y)) with hA'
  have hAd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt A (A' t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_conv hφc hφs (lt_of_le_of_lt ht.2 hT) x
  have hinner : ∀ t ∈ uIcc (0 : ℝ) 1,
      (∫ y, ρ y t * K (T - t) (x - y)) = deriv ψb t * A t + ψb t * A' t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hTt : 0 < T - t := by linarith [ht.2]
    have i1 : Integrable (fun y => φb y * K (T - t) (x - y)) :=
      (hφc.mul (ck _)).integrable_of_hasCompactSupport (HasCompactSupport.mul_right hφs)
    have i2 : Integrable (fun y => deriv (deriv φb) y * K (T - t) (x - y)) :=
      (hφ''c.mul (ck _)).integrable_of_hasCompactSupport (HasCompactSupport.mul_right hφ''s)
    have e : ∀ y, ρ y t * K (T - t) (x - y)
        = deriv ψb t * (φb y * K (T - t) (x - y))
          - 1 / 2 * ψb t * (deriv (deriv φb) y * K (T - t) (x - y)) := by
      intro y; unfold ρ; ring
    simp_rw [e]
    rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      ibp hφc hφ'c hφ''c hφs hφ's hφ''s hφd hφ'd hTt x]
    simp only [hA, hA']
    simp_rw [mul_neg]
    rw [integral_neg]
    ring
  unfold f
  rw [intervalIntegral.integral_congr hinner]
  by_cases hint : IntervalIntegrable (fun t => deriv ψb t * A t + ψb t * A' t) volume 0 1
  · have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => ψb t * A t) (deriv ψb t * A t + ψb t * A' t) t :=
      fun t ht => (hψd t).mul (hAd t ht)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have e1 : ψb (1 : ℝ) = 0 := by
      apply ψb.zero_of_le_dist
      rw [Real.dist_eq]
      show (1 / 4 : ℝ) ≤ |1 - 1 / 2|
      rw [abs_of_nonneg (by norm_num)]
      norm_num
    have e2 : ψb (0 : ℝ) = 0 := by
      apply ψb.zero_of_le_dist
      rw [Real.dist_eq]
      show (1 / 4 : ℝ) ≤ |0 - 1 / 2|
      rw [abs_of_nonpos (by norm_num)]
      norm_num
    rw [e1, e2]
    ring
  · exact intervalIntegral.integral_undef hint

end MO231818

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231818.main) := by
  rintro ⟨T, hT, h⟩
  have h0 : OMA.S_mo_231818.Admissible (fun _ _ => (0 : ℝ)) :=
    ⟨contDiff_const, fun y t hne => absurd rfl hne⟩
  refine MO231818.ρ_ne_zero (h _ _ MO231818.ρ_admissible h0 fun x => ?_)
  rw [MO231818.f_ρ hT x]
  simp [OMA.S_mo_231818.f]
