import OMAStatements.S_mo_483826

namespace HalfPlane

open OMA.S_mo_483826 MeasureTheory Set Filter
open scoped ENNReal Topology

/-- A point at fraction t of the distance from the boundary to p along a line
of slope s. The x-coordinate scales by t, while the y-coordinate translates. -/
private def ray (s : ℝ) (p : Plane) (t : ℝ) : Plane :=
  (t*p.1, p.2 + (t-1)*s*p.1)

private noncomputable def average (s : ℝ) (g : Plane → ℝ≥0∞) (p : Plane) :=
  ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal t * g (ray s p t)

private lemma average_measurable (s : ℝ) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    Measurable (average s g) := by
  have h : Measurable (fun z : Plane × ℝ => ENNReal.ofReal z.2 * g (ray s z.1 z.2)) := by
    unfold ray
    fun_prop
  exact h.lintegral_prod_right'

private lemma integral_average (s : ℝ) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, average s g p = ∫⁻ p, g p := by
  have h : Measurable (fun z : Plane × ℝ => ENNReal.ofReal z.2 * g (ray s z.1 z.2)) := by
    unfold ray
    fun_prop
  unfold average
  rw [lintegral_lintegral_swap h.aemeasurable]
  have slice (t : ℝ) (ht : 0 < t) :
      ∫⁻ p, ENNReal.ofReal t * g (ray s p t) = ∫⁻ p, g p := by
    have rg : Measurable (fun p : Plane => g (ray s p t)) := by unfold ray; fun_prop
    rw [lintegral_const_mul _ rg, show (volume : Measure Plane) = volume.prod volume from rfl,
      lintegral_prod _ rg.aemeasurable, lintegral_prod _ hg.aemeasurable]
    let G (x : ℝ) := ∫⁻ y, g (x,y)
    have hG : Measurable G := hg.lintegral_prod_right'
    have shift (x : ℝ) : ∫⁻ y, g (ray s (x,y) t) = G (t*x) := by
      exact lintegral_add_right_eq_self (fun y => g (t*x,y)) ((t-1)*s*x)
    simp_rw [shift]
    change ENNReal.ofReal t * (∫⁻ x, G (t*x)) = ∫⁻ x, G x
    rw [← lintegral_map hG (by fun_prop : Measurable (fun x : ℝ => t*x))]
    change ENNReal.ofReal t • (∫⁻ u, G u ∂Measure.map (t * ·) volume) = _
    have hm := Real.smul_map_volume_mul_left ht.ne'
    rw [abs_of_pos ht] at hm
    rw [← lintegral_smul_measure, hm]
  calc
    _ = ∫⁻ _t in Ioc (0:ℝ) 1, ∫⁻ p, g p := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact slice t ht.1
    _ = _ := by simp


private def direction (s : ℝ) : Plane := (1,s)

private lemma size_nonneg (f : Plane → ℝ) (p : Plane) : 0 ≤ size f p := by
  unfold size
  positivity

private lemma second_measurable (f : Plane → ℝ) (a b : Plane) :
    Measurable (fun p => second f p a b) :=
  (ContinuousLinearMap.measurable_apply b).comp (measurable_fderiv_apply_const ℝ _ a)

private lemma size_measurable (f : Plane → ℝ) : Measurable (size f) :=
  ((second_measurable f ex ex).abs.add (second_measurable f ex ey).abs).add
    (second_measurable f ey ey).abs

private lemma diag_bound {f : Plane → ℝ} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (fderiv ℝ f)) (p : Plane) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    |second f p (direction s) (direction s)| ≤ 2 * size f p := by
  have symm : second f p ey ex = second f p ex ey :=
    second_derivative_symmetric_of_eventually_of_real
      (Eventually.of_forall fun y => (hf y).hasFDerivAt) (hd p).hasFDerivAt ey ex
  let A := second f p ex ex
  let B := second f p ex ey
  let C := second f p ey ey
  change _ ≤ 2 * (|A|+|B|+|C|)
  have hp : direction 1 = ex + ey := by ext <;> norm_num [direction, ex, ey]
  have hm : direction (-1) = ex - ey := by ext <;> norm_num [direction, ex, ey]
  have plus : second f p (ex+ey) (ex+ey) = A + 2*B + C := by
    simp only [A,B,C, second, map_add, add_apply] at *
    linarith
  have minus : second f p (ex-ey) (ex-ey) = A - 2*B + C := by
    simp only [A,B,C, second, map_sub, sub_apply] at *
    linarith
  rcases hs with rfl | rfl
  · rw [hp,plus,abs_le]
    constructor <;> linarith [le_abs_self A, neg_abs_le A, le_abs_self B, neg_abs_le B,
      le_abs_self C, neg_abs_le C, abs_nonneg A, abs_nonneg C]
  · rw [hm,minus,abs_le]
    constructor <;> linarith [le_abs_self A, neg_abs_le A, le_abs_self B, neg_abs_le B,
      le_abs_self C, neg_abs_le C, abs_nonneg A, abs_nonneg C]

private lemma ray_derivative (s : ℝ) (p : Plane) (t : ℝ) :
    HasDerivAt (ray s p) (p.1 • direction s) t := by
  have h := ((hasDerivAt_id t).mul_const p.1).prodMk
    ((((hasDerivAt_id t).sub_const 1).mul_const s).mul_const p.1 |>.const_add p.2)
  apply h.congr_deriv
  ext <;> simp [direction, Prod.smul_mk, smul_eq_mul, mul_comm]

private noncomputable def remValue (f : Plane → ℝ) (s : ℝ) (p : Plane) (t : ℝ) :=
  t*p.1 * fderiv ℝ f (ray s p t) (direction s) - f (ray s p t)

private lemma rem_deriv {f : Plane → ℝ} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (fderiv ℝ f)) (s : ℝ) (p : Plane) (t : ℝ) :
    HasDerivAt (remValue f s p) (p.1^2 * (t * second f (ray s p t) (direction s) (direction s))) t := by
  have h := ray_derivative s p t
  have a := (hf _).hasFDerivAt.comp_hasDerivAt t h
  have b := (hd _).hasFDerivAt.comp_hasDerivAt t h
  have c := (ContinuousLinearMap.apply ℝ ℝ (direction s)).hasFDerivAt.comp_hasDerivAt t b
  apply ((((hasDerivAt_id t).mul_const p.1).mul c).sub a).congr_deriv
  simp [second, Function.comp_def, smul_eq_mul]
  ring


private lemma line_bound {f : Plane → ℝ} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (fderiv ℝ f)) (hz : ∀ p : Plane, p.1 ≤ 0 → f p = 0)
    (p : Plane) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hfin : average s (fun q => ENNReal.ofReal (size f q)) p ≠ ⊤) :
    |p.1 * fderiv ℝ f p (direction s) - f p| ≤
      p.1^2 * (2 * (average s (fun q => ENNReal.ofReal (size f q)) p).toReal) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let W (t : ℝ) := t * size f (ray s p t)
  let H (t : ℝ) := t * second f (ray s p t) (direction s) (direction s)
  have hm : Measurable (ray s p) := by unfold ray; fun_prop
  have mw : Measurable W := measurable_id.mul ((size_measurable f).comp hm)
  have mh : Measurable H := measurable_id.mul ((second_measurable f _ _).comp hm)
  have htn : ∀ᵐ t ∂μ, 0 ≤ t := (ae_restrict_mem measurableSet_Ioc).mono (fun t h => h.1.le)
  have hw0 : ∀ᵐ t ∂μ, 0 ≤ W t := htn.mono (fun t ht => mul_nonneg ht (size_nonneg _ _))
  have heq : (∫⁻ t, ‖W t‖ₑ ∂μ) = average s (fun q => ENNReal.ofReal (size f q)) p := by
    apply lintegral_congr_ae
    filter_upwards [htn,hw0] with t ht hw
    rw [Real.enorm_eq_ofReal hw]
    exact ENNReal.ofReal_mul ht
  have iw : Integrable W μ := ⟨mw.aestronglyMeasurable, heq.trans_lt hfin.lt_top⟩
  have hi (t : ℝ) (ht : 0 ≤ t) : |H t| ≤ 2 * W t := by
    dsimp [H,W]
    rw [abs_mul, abs_of_nonneg ht]
    linarith [mul_le_mul_of_nonneg_left (diag_bound hf hd (ray s p t) s hs) ht]
  have ih : Integrable H μ := (iw.const_mul 2).mono' mh.aestronglyMeasurable
    (htn.mono fun t ht => by simpa only [Real.norm_eq_abs] using hi t ht)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => rem_deriv hf hd s p t)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (ih.const_mul (p.1^2)))
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  change (∫ t, p.1^2 * H t ∂μ) = remValue f s p 1 - remValue f s p 0 at he
  rw [integral_const_mul] at he
  have hzero : f (ray s p 0) = 0 := hz _ (by simp [ray])
  have hone : ray s p 1 = p := by ext <;> simp [ray]
  simp [remValue, hone, hzero] at he
  have hr : (average s (fun q => ENNReal.ofReal (size f q)) p).toReal = ∫ t, W t ∂μ := by
    rw [← heq, integral_eq_lintegral_of_nonneg_ae hw0 mw.aestronglyMeasurable]
    congr 1
    apply lintegral_congr_ae
    exact hw0.mono fun t ht => Real.enorm_eq_ofReal ht
  rw [← he, abs_mul, abs_of_nonneg (sq_nonneg _), hr]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    |∫ t, H t ∂μ| ≤ ∫ t, |H t| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ t, 2 * W t ∂μ := integral_mono_ae ih.abs (iw.const_mul 2) (htn.mono hi)
    _ = _ := integral_const_mul _ _


private lemma point_bound {f : Plane → ℝ} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (fderiv ℝ f)) (hz : ∀ p : Plane, p.1 ≤ 0 → f p = 0)
    (p : Plane) (hx : 0 < p.1) :
    ENNReal.ofReal (|fderiv ℝ f p ey| / p.1) ≤
      average 1 (fun q => ENNReal.ofReal (size f q)) p +
      average (-1) (fun q => ENNReal.ofReal (size f q)) p := by
  let g (q : Plane) := ENNReal.ofReal (size f q)
  by_cases hp : average 1 g p = ⊤
  · change _ ≤ average 1 g p + _
    simp [hp]
  by_cases hm : average (-1) g p = ⊤
  · change _ ≤ _ + average (-1) g p
    simp [hm]
  let A := (average 1 g p).toReal
  let B := (average (-1) g p).toReal
  have h1 := abs_le.mp (line_bound hf hd hz p 1 (Or.inl rfl) hp)
  have h2 := abs_le.mp (line_bound hf hd hz p (-1) (Or.inr rfl) hm)
  have dp : direction 1 = ex + ey := by ext <;> norm_num [direction, ex, ey]
  have dm : direction (-1) = ex - ey := by ext <;> norm_num [direction, ex, ey]
  rw [dp, map_add] at h1
  rw [dm, map_sub] at h2
  change -(p.1^2 * (2*A)) ≤ _ ∧ _ ≤ p.1^2 * (2*A) at h1
  change -(p.1^2 * (2*B)) ≤ _ ∧ _ ≤ p.1^2 * (2*B) at h2
  have bound : |fderiv ℝ f p ey| / p.1 ≤ A+B := by
    rw [div_le_iff₀ hx, abs_le]
    constructor <;> apply (mul_le_mul_iff_right₀ hx).mp <;> nlinarith [h1.1,h1.2,h2.1,h2.2]
  calc
    _ ≤ ENNReal.ofReal (A+B) := ENNReal.ofReal_le_ofReal bound
    _ = _ := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hp, ENNReal.ofReal_toReal hm]

end HalfPlane

open HalfPlane OMA.S_mo_483826 MeasureTheory Set
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_483826.main := by
  refine ⟨2, by norm_num, ?_⟩
  intro f hf hd hz
  let g (p : Plane) := ENNReal.ofReal (size f p)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (size_measurable f)
  calc
    _ ≤ ∫⁻ p in {q : Plane | 0 < q.1}, (average 1 g p + average (-1) g p) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet {q : Plane | 0 < q.1} from (isOpen_lt continuous_const continuous_fst).measurableSet)] with p hp
      exact point_bound hf hd hz p hp
    _ ≤ ∫⁻ p, (average 1 g p + average (-1) g p) := setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [lintegral_add_left (average_measurable 1 hg), integral_average _ hg, integral_average _ hg]
      simp only [ENNReal.coe_ofNat, two_mul, g]

