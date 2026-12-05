import OMAStatements.S_mo_453292

open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff NNReal

namespace OMA.S_mo_453292_Proof

open OMA.S_mo_453292

/-! ### Elementary exponential bounds -/

private lemma exp_ge_poly4 {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  norm_num [Nat.factorial] at h
  linarith

private lemma mono_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    f 0 ≤ f t := by
  have hmono : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact (Differentiable.continuous (fun x => (hd x).differentiableAt)).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      rw [interior_Icc] at hx
      exact hpos x (le_of_lt hx.1)
  exact hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

private lemma exp_neg_ge_poly5 {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 ≤ Real.exp (-y) := by
  have hexp : ∀ x : ℝ, HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-x)) x := by
    intro x
    have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h1 : (Real.exp ∘ fun u : ℝ => -u) = fun u : ℝ => Real.exp (-u) := rfl
    rw [h1] at h
    simpa [mul_neg_one] using h
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.exp (-t) := fun t _ => by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    have h := mono_of_hasDerivAt_nonneg ht (f := fun u => (1 - u + u ^ 2 / 2) - Real.exp (-u))
      (f' := fun x => Real.exp (-x) - (1 - x))
      (fun x => by
        have hp : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2) (-1 + x) x := by
          have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
            ((hasDerivAt_pow 2 x).div_const 2)
          exact this.congr_deriv (by push_cast; ring)
        exact (hp.sub (hexp x)).congr_deriv (by ring))
      (fun x hx => by linarith [h1 x hx])
    norm_num at h; linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
    intro t ht
    have h := mono_of_hasDerivAt_nonneg ht
      (f := fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6))
      (f' := fun x => (1 - x + x ^ 2 / 2) - Real.exp (-x))
      (fun x => by
        have hp : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2 - u ^ 3 / 6) (-1 + x - x ^ 2 / 2) x := by
          have := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
            ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)
          exact this.congr_deriv (by push_cast; ring)
        exact ((hexp x).sub hp).congr_deriv (by ring))
      (fun x hx => by linarith [h2 x hx])
    norm_num at h; linarith
  have h4 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := by
    intro t ht
    have h := mono_of_hasDerivAt_nonneg ht
      (f := fun u => (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24) - Real.exp (-u))
      (f' := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
      (fun x => by
        have hp : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24)
            (-1 + x - x ^ 2 / 2 + x ^ 3 / 6) x := by
          have := ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
            ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
            ((hasDerivAt_pow 4 x).div_const 24)
          exact this.congr_deriv (by push_cast; ring)
        exact (hp.sub (hexp x)).congr_deriv (by ring))
      (fun x hx => by linarith [h3 x hx])
    norm_num at h; linarith
  have h := mono_of_hasDerivAt_nonneg hy
    (f := fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120))
    (f' := fun x => (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) - Real.exp (-x))
    (fun x => by
      have hp : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120)
          (-1 + x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 / 24) x := by
        have := (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 5 x).div_const 120)
        exact this.congr_deriv (by push_cast; ring)
      exact ((hexp x).sub hp).congr_deriv (by ring))
    (fun x hx => by linarith [h4 x hx])
  norm_num at h; linarith

private lemma exp_le_inv_poly5 {y : ℝ} (hy0 : 0 ≤ y)
    (hpos : 0 < 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120) :
    Real.exp y ≤ (1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120)⁻¹ := by
  have h := exp_neg_ge_poly5 hy0
  rw [Real.exp_neg] at h
  exact (le_inv_comm₀ hpos (Real.exp_pos y)).mp h

private lemma exp_lb_div4 {x : ℝ} (hx : 0 ≤ x) :
    (1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24) ^ 4 ≤ Real.exp x := by
  have h1 := exp_ge_poly4 (by linarith : 0 ≤ x / 4)
  have h0 : 0 ≤ 1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 := by
    positivity
  have hpow := pow_le_pow_left₀ h0 h1 4
  have hx4 : ((4 : ℕ) : ℝ) * (x / 4) = x := by push_cast; ring
  rwa [← Real.exp_nat_mul, hx4] at hpow

private lemma exp_ub_div4 {x : ℝ} (hx : 0 ≤ x)
    (hpos : 0 < 1 - (x / 4) + (x / 4) ^ 2 / 2 - (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 - (x / 4) ^ 5 / 120) :
    Real.exp x ≤ ((1 - (x / 4) + (x / 4) ^ 2 / 2 - (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 - (x / 4) ^ 5 / 120)⁻¹) ^ 4 := by
  have h1 := exp_le_inv_poly5 (by linarith : 0 ≤ x / 4) hpos
  have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos (x / 4))) h1 4
  have hx4 : ((4 : ℕ) : ℝ) * (x / 4) = x := by push_cast; ring
  rwa [← Real.exp_nat_mul, hx4] at hpow

/-! ### Gaussian density, CDF, and derivatives -/

private noncomputable def gpdf (μ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  gaussianPDFReal μ v x

private noncomputable def gcdf (μ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, gaussianPDFReal μ v t

private noncomputable def gpdf' (μ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  -((x - μ) / (v : ℝ)) * gaussianPDFReal μ v x

private noncomputable def gpdf'' (μ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  (((x - μ) ^ 2 / (v : ℝ) - 1) / (v : ℝ)) * gaussianPDFReal μ v x

private lemma hasDerivAt_gpdf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gpdf μ v) (gpdf' μ v x) x := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  unfold gpdf gpdf' gaussianPDFReal
  have hinner : HasDerivAt (fun u : ℝ => -(u - μ) ^ 2 / (2 * (v : ℝ))) (-(x - μ) / (v : ℝ)) x := by
    have h1 : HasDerivAt (fun u : ℝ => u - μ) 1 x := (hasDerivAt_id' x).sub_const μ
    have h2 : HasDerivAt (fun u : ℝ => (u - μ) ^ 2) (2 * (x - μ)) x := by
      have h := (hasDerivAt_pow 2 (x - μ)).comp x h1
      have hf : ((fun u : ℝ => u ^ 2) ∘ fun u : ℝ => u - μ) = fun u : ℝ => (u - μ) ^ 2 := rfl
      rw [hf] at h
      exact h.congr_deriv (by push_cast; ring)
    have h3 : HasDerivAt (fun u : ℝ => -(u - μ) ^ 2 / (2 * (v : ℝ)))
        (-(2 * (x - μ)) / (2 * (v : ℝ))) x := (h2.neg).div_const (2 * (v : ℝ))
    exact h3.congr_deriv (by field_simp)
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-(u - μ) ^ 2 / (2 * (v : ℝ))))
      (Real.exp (-(x - μ) ^ 2 / (2 * (v : ℝ))) * (-(x - μ) / (v : ℝ))) x :=
    (Real.hasDerivAt_exp _).comp x hinner
  exact (hexp.const_mul (√(2 * π * (v : ℝ)))⁻¹).congr_deriv (by ring)

private lemma hasDerivAt_gpdf' (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gpdf' μ v) (gpdf'' μ v x) x := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h1 : HasDerivAt (fun u : ℝ => -((u - μ) / (v : ℝ))) (-(1 / (v : ℝ))) x := by
    exact ((((hasDerivAt_id' x).sub_const μ).div_const (v : ℝ)).neg).congr_deriv (by ring)
  have h2 := hasDerivAt_gpdf μ hv x
  have hprod := h1.mul h2
  exact hprod.congr_deriv (by unfold gpdf gpdf' gpdf''; field_simp; ring)

private lemma contDiff_gpdf (μ : ℝ) (v : ℝ≥0) : ContDiff ℝ ∞ (gpdf μ v) := by
  unfold gpdf gaussianPDFReal
  fun_prop

private lemma continuous_gpdf (μ : ℝ) (v : ℝ≥0) : Continuous (gpdf μ v) :=
  (contDiff_gpdf μ v).continuous

private lemma continuous_gpdf' (μ : ℝ) (v : ℝ≥0) : Continuous (gpdf' μ v) := by
  unfold gpdf'
  exact (by fun_prop : Continuous (fun x : ℝ => -((x - μ) / (v : ℝ)))).mul (continuous_gpdf μ v)

private lemma continuous_gpdf'' (μ : ℝ) (v : ℝ≥0) : Continuous (gpdf'' μ v) := by
  unfold gpdf''
  exact (by fun_prop : Continuous (fun x : ℝ => ((x - μ) ^ 2 / (v : ℝ) - 1) / (v : ℝ))).mul
    (continuous_gpdf μ v)

private lemma gcdf_sub_of_le (μ : ℝ) (v : ℝ≥0) {a b : ℝ} (hab : a ≤ b) :
    gcdf μ v b - gcdf μ v a = ∫ t in a..b, gaussianPDFReal μ v t := by
  unfold gcdf
  have hi := integrable_gaussianPDFReal μ v
  have hunion : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab).symm
  have hdisj : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hi.integrableOn hi.integrableOn,
    intervalIntegral.integral_of_le hab]
  ring

private lemma gcdf_sub (μ : ℝ) (v : ℝ≥0) (a b : ℝ) :
    gcdf μ v b - gcdf μ v a = ∫ t in a..b, gaussianPDFReal μ v t := by
  rcases le_total a b with hab | hba
  · exact gcdf_sub_of_le μ v hab
  · rw [intervalIntegral.integral_symm, ← gcdf_sub_of_le μ v hba]
    ring

private lemma hasDerivAt_gcdf (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gcdf μ v) (gpdf μ v x) x := by
  have heq : gcdf μ v = fun u => gcdf μ v 0 + ∫ t in (0 : ℝ)..u, gaussianPDFReal μ v t := by
    ext u
    linarith [gcdf_sub μ v 0 u]
  rw [heq]
  have hi : IntervalIntegrable (gaussianPDFReal μ v) volume 0 x :=
    (integrable_gaussianPDFReal μ v).intervalIntegrable
  have hc : ContinuousAt (gaussianPDFReal μ v) x := (continuous_gpdf μ v).continuousAt
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    ((continuous_gpdf μ v).stronglyMeasurableAtFilter volume (nhds x)) hc
  simpa [gpdf] using hd.const_add (gcdf μ v 0)

private lemma contDiff_gcdf (μ : ℝ) (v : ℝ≥0) : ContDiff ℝ ∞ (gcdf μ v) := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous (fun x => (hasDerivAt_gcdf μ v x).differentiableAt)
  | succ n =>
    simp only [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_gcdf μ v x).differentiableAt, fun h => by simp at h, ?_⟩
    have hderiv : deriv (gcdf μ v) = gpdf μ v := by
      ext x; exact (hasDerivAt_gcdf μ v x).deriv
    rw [hderiv]
    exact (contDiff_gpdf μ v).of_le (WithTop.coe_le_coe.mpr le_top)

private lemma gcdf_bounds (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 ≤ gcdf μ v x ∧ gcdf μ v x ≤ 1 := by
  unfold gcdf
  constructor
  · exact setIntegral_nonneg measurableSet_Iic (fun t _ => gaussianPDFReal_nonneg μ v t)
  · calc ∫ t in Iic x, gaussianPDFReal μ v t
      _ ≤ ∫ t, gaussianPDFReal μ v t :=
          setIntegral_le_integral (integrable_gaussianPDFReal μ v)
            (ae_of_all _ (gaussianPDFReal_nonneg μ v))
      _ = 1 := integral_gaussianPDFReal_eq_one μ hv

private lemma gcdf_at_mean (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gcdf μ v μ = 1 / 2 := by
  have hi := integrable_gaussianPDFReal μ v
  have hsym : ∫ t in Iic μ, gaussianPDFReal μ v t = ∫ t in Ici μ, gaussianPDFReal μ v t := by
    have hsub : ∫ t in Ici μ, gaussianPDFReal μ v t =
        ∫ u in Iic μ, gaussianPDFReal μ v (2 * μ - u) := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic]
      rw [← integral_sub_left_eq_self (fun t => (Ici μ).indicator (gaussianPDFReal μ v) t) volume (2 * μ)]
      congr 1; ext u
      by_cases hu : u ≤ μ
      · have h2 : μ ≤ 2 * μ - u := by linarith
        simp [hu, h2]
      · have h2 : ¬ (μ ≤ 2 * μ - u) := by linarith
        simp [hu, h2]
    rw [hsub]
    refine setIntegral_congr_fun measurableSet_Iic fun u _ => ?_
    unfold gaussianPDFReal
    congr 2; ring
  have hsum : (∫ t in Iic μ, gaussianPDFReal μ v t) + (∫ t in Ioi μ, gaussianPDFReal μ v t) = 1 := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn,
      Iic_union_Ioi, setIntegral_univ, integral_gaussianPDFReal_eq_one μ hv]
  have hioi : ∫ t in Ioi μ, gaussianPDFReal μ v t = ∫ t in Ici μ, gaussianPDFReal μ v t :=
    setIntegral_congr_set Ioi_ae_eq_Ici
  unfold gcdf
  linarith

private lemma gcdf_scaling (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gcdf μ v x = gcdf 0 1 ((x - μ) / √(v : ℝ)) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hspos : (0 : ℝ) < √(v : ℝ) := Real.sqrt_pos.mpr hvpos
  let F : ℝ → ℝ := fun u => gcdf μ v u - gcdf 0 1 ((u - μ) / √(v : ℝ))
  have hderiv : ∀ u : ℝ, HasDerivAt F 0 u := by
    intro u
    have h1 := hasDerivAt_gcdf μ v u
    have hlin : HasDerivAt (fun t : ℝ => (t - μ) / √(v : ℝ)) (1 / √(v : ℝ)) u :=
      (((hasDerivAt_id' u).sub_const μ).div_const (√(v : ℝ))).congr_deriv (by ring)
    have h2 := (hasDerivAt_gcdf 0 1 ((u - μ) / √(v : ℝ))).comp u hlin
    change HasDerivAt (fun t : ℝ => gcdf 0 1 ((t - μ) / √(v : ℝ))) _ u at h2
    exact (h1.sub h2).congr_deriv (by
      unfold gpdf gaussianPDFReal
      have hsq : √(2 * π * (v : ℝ)) = √(2 * π * (1 : ℝ≥0)) * √(v : ℝ) := by
        simp only [NNReal.coe_one, mul_one]
        rw [Real.sqrt_mul (by positivity)]
      have hsq2 : -((u - μ) / √(v : ℝ) - 0) ^ 2 / (2 * (1 : ℝ≥0)) = -(u - μ) ^ 2 / (2 * (v : ℝ)) := by
        simp only [sub_zero, NNReal.coe_one, mul_one, div_pow, Real.sq_sqrt (le_of_lt hvpos)]
        ring
      rw [hsq, hsq2]
      field_simp
      ring)
  have hconst : F x = F μ := is_const_of_deriv_eq_zero
    (fun u => (hderiv u).differentiableAt) (fun u => (hderiv u).deriv) x μ
  have hFμ : F μ = 0 := by
    simp only [F, sub_self, zero_div]
    rw [gcdf_at_mean μ hv, gcdf_at_mean 0 one_ne_zero, sub_self]
  simp only [F] at hconst
  linarith

private lemma gcdf_strictMono (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) : StrictMono (gcdf μ v) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_gcdf μ v x).deriv]
  exact gaussianPDFReal_pos μ v x hv

/-! ### Gaussian convolution identities -/

private lemma gaussianPDFReal_mul_eq (t v : ℝ≥0) (ht : t ≠ 0) (hv : v ≠ 0) (μ x y : ℝ) :
    gaussianPDFReal 0 t (x - y) * gaussianPDFReal μ v y =
      gaussianPDFReal μ (t + v) x *
        gaussianPDFReal (((v : ℝ) * x + (t : ℝ) * μ) / ((t : ℝ) + (v : ℝ)))
          (t * v / (t + v)) y := by
  have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have htvpos : (0 : ℝ) < (t : ℝ) + (v : ℝ) := by linarith
  have hwpos : (0 : ℝ) < (t : ℝ) * (v : ℝ) / ((t : ℝ) + (v : ℝ)) := by positivity
  unfold gaussianPDFReal
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_mul_mul_comm, ← Real.exp_add]
  congr 1
  · rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul]
    field_simp
  · congr 1
    simp only [sub_zero, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul]
    field_simp
    ring

private lemma integrable_sub_mul_gaussianPDFReal (μ m : ℝ) {w : ℝ≥0} (hw : w ≠ 0) :
    Integrable (fun y : ℝ => (y - μ) * gaussianPDFReal m w y) := by
  have hwpos : (0 : ℝ) < (w : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hw)
  have h1 : Integrable (fun u : ℝ => u * Real.exp (-(2 * (w : ℝ))⁻¹ * u ^ 2)) :=
    integrable_mul_exp_neg_mul_sq (by positivity)
  have h2 : Integrable (fun u : ℝ => Real.exp (-(2 * (w : ℝ))⁻¹ * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hcomb : Integrable (fun u : ℝ =>
      (√(2 * π * (w : ℝ)))⁻¹ * (u * Real.exp (-(2 * (w : ℝ))⁻¹ * u ^ 2) +
        (m - μ) * Real.exp (-(2 * (w : ℝ))⁻¹ * u ^ 2))) :=
    (h1.add (h2.const_mul (m - μ))).const_mul _
  have hshift := hcomb.comp_sub_right m
  refine hshift.congr (ae_of_all _ fun y => ?_)
  dsimp only
  unfold gaussianPDFReal
  have hexp : -(2 * (w : ℝ))⁻¹ * (y - m) ^ 2 = -(y - m) ^ 2 / (2 * (w : ℝ)) := by ring
  rw [hexp]
  ring

private lemma integral_sub_mul_gaussianPDFReal (μ m : ℝ) {w : ℝ≥0} (hw : w ≠ 0) :
    ∫ y : ℝ, (y - μ) * gaussianPDFReal m w y = m - μ := by
  have hsplit : ∀ y : ℝ, (y - μ) * gaussianPDFReal m w y =
      (y - m) * gaussianPDFReal m w y + (m - μ) * gaussianPDFReal m w y := fun y => by ring
  simp_rw [hsplit]
  have hi1 : Integrable (fun y : ℝ => (y - m) * gaussianPDFReal m w y) :=
    integrable_sub_mul_gaussianPDFReal m m hw
  have hi2 : Integrable (fun y : ℝ => (m - μ) * gaussianPDFReal m w y) :=
    (integrable_gaussianPDFReal m w).const_mul (m - μ)
  rw [integral_add hi1 hi2, integral_const_mul, integral_gaussianPDFReal_eq_one m hw, mul_one]
  have hodd : ∫ y : ℝ, (y - m) * gaussianPDFReal m w y = 0 := by
    have hshift : ∫ y : ℝ, (y - m) * gaussianPDFReal m w y =
        ∫ u : ℝ, u * gaussianPDFReal 0 w u := by
      have := integral_sub_right_eq_self (μ := volume) (fun u : ℝ => u * gaussianPDFReal 0 w u) m
      rw [← this]
      congr 1; ext y
      unfold gaussianPDFReal; simp only [sub_zero]
    rw [hshift]
    have hneg : ∫ u : ℝ, u * gaussianPDFReal 0 w u = ∫ u : ℝ, (-u) * gaussianPDFReal 0 w (-u) :=
      (integral_neg_eq_self (fun u : ℝ => u * gaussianPDFReal 0 w u) volume).symm
    have hneg2 : ∀ u : ℝ, (-u) * gaussianPDFReal 0 w (-u) = -(u * gaussianPDFReal 0 w u) := by
      intro u; unfold gaussianPDFReal; simp only [sub_zero, neg_sq]; ring
    simp_rw [hneg2, integral_neg] at hneg
    linarith
  linarith

private lemma convolvable_gpdf' {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    convolvable σ (gpdf' μ v) := by
  intro x
  set t : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have ht : t ≠ 0 := by
    simp only [t, ne_eq, Real.toNNReal_eq_zero, not_le]
    positivity
  have htv : t + v ≠ 0 := add_ne_zero.mpr (Or.inl ht)
  have hw : t * v / (t + v) ≠ 0 := div_ne_zero (mul_ne_zero ht hv) htv
  have heq : (fun y : ℝ => kernel σ x y * gpdf' μ v y) =
      fun y : ℝ => (-(gaussianPDFReal μ (t + v) x / (v : ℝ))) *
        ((y - μ) * gaussianPDFReal (((v : ℝ) * x + (t : ℝ) * μ) / ((t : ℝ) + (v : ℝ)))
          (t * v / (t + v)) y) := by
    ext y
    unfold kernel gpdf'
    have hmul := gaussianPDFReal_mul_eq t v ht hv μ x y
    calc gaussianPDFReal 0 t (x - y) * (-((y - μ) / (v : ℝ)) * gaussianPDFReal μ v y)
      _ = -((y - μ) / (v : ℝ)) * (gaussianPDFReal 0 t (x - y) * gaussianPDFReal μ v y) := by ring
      _ = -((y - μ) / (v : ℝ)) * (gaussianPDFReal μ (t + v) x *
            gaussianPDFReal (((v : ℝ) * x + (t : ℝ) * μ) / ((t : ℝ) + (v : ℝ)))
              (t * v / (t + v)) y) := by rw [hmul]
      _ = _ := by ring
  rw [heq]
  exact (integrable_sub_mul_gaussianPDFReal μ _ hw).const_mul _

private lemma smooth_gpdf' {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    smooth σ (gpdf' μ v) x = gpdf' μ (v + Real.toNNReal (σ ^ 2)) x := by
  set t : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have ht : t ≠ 0 := by
    simp only [t, ne_eq, Real.toNNReal_eq_zero, not_le]
    positivity
  have htv : t + v ≠ 0 := add_ne_zero.mpr (Or.inl ht)
  have hw : t * v / (t + v) ≠ 0 := div_ne_zero (mul_ne_zero ht hv) htv
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  unfold smooth
  have heq : (fun y : ℝ => kernel σ x y * gpdf' μ v y) =
      fun y : ℝ => (-(gaussianPDFReal μ (t + v) x / (v : ℝ))) *
        ((y - μ) * gaussianPDFReal (((v : ℝ) * x + (t : ℝ) * μ) / ((t : ℝ) + (v : ℝ)))
          (t * v / (t + v)) y) := by
    ext y
    unfold kernel gpdf'
    have hmul := gaussianPDFReal_mul_eq t v ht hv μ x y
    calc gaussianPDFReal 0 t (x - y) * (-((y - μ) / (v : ℝ)) * gaussianPDFReal μ v y)
      _ = -((y - μ) / (v : ℝ)) * (gaussianPDFReal 0 t (x - y) * gaussianPDFReal μ v y) := by ring
      _ = -((y - μ) / (v : ℝ)) * (gaussianPDFReal μ (t + v) x *
            gaussianPDFReal (((v : ℝ) * x + (t : ℝ) * μ) / ((t : ℝ) + (v : ℝ)))
              (t * v / (t + v)) y) := by rw [hmul]
      _ = _ := by ring
  rw [heq, integral_const_mul, integral_sub_mul_gaussianPDFReal μ _ hw]
  unfold gpdf'
  rw [add_comm v t]
  simp only [NNReal.coe_add]
  field_simp
  ring

private lemma convolvable_gcdf {σ : ℝ} (_hσ : 0 < σ) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    convolvable σ (gcdf μ v) := by
  intro x
  set t : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hker : Integrable (fun y : ℝ => kernel σ x y) := by
    unfold kernel
    have h1 : Integrable (fun u : ℝ => gaussianPDFReal 0 t u) := integrable_gaussianPDFReal 0 t
    exact h1.comp_sub_left x
  refine hker.mono' ?_ (ae_of_all _ fun y => ?_)
  · exact ((continuous_gpdf 0 t).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (contDiff_gcdf μ v).continuous.aestronglyMeasurable
  · have hb := gcdf_bounds μ hv y
    have hk : 0 ≤ kernel σ x y := gaussianPDFReal_nonneg 0 t (x - y)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk hb.1)]
    exact mul_le_of_le_one_right hk hb.2

private lemma smooth_gcdf {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    smooth σ (gcdf μ v) x = gcdf μ (v + Real.toNNReal (σ ^ 2)) x := by
  set t : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have ht : t ≠ 0 := by
    simp only [t, ne_eq, Real.toNNReal_eq_zero, not_le]
    positivity
  have htv : t + v ≠ 0 := add_ne_zero.mpr (Or.inl ht)
  have hw : t * v / (t + v) ≠ 0 := div_ne_zero (mul_ne_zero ht hv) htv
  -- Use ENNReal.ofReal and Tonelli (lintegral_lintegral_swap)
  have hlhs_nn : 0 ≤ smooth σ (gcdf μ v) x := by
    unfold smooth
    exact integral_nonneg fun y => mul_nonneg (gaussianPDFReal_nonneg 0 t (x - y))
      (gcdf_bounds μ hv y).1
  have hrhs_nn : 0 ≤ gcdf μ (v + t) x := (gcdf_bounds μ (add_ne_zero.mpr (Or.inl hv)) x).1
  rw [← ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn]
  unfold smooth
  rw [ofReal_integral_eq_lintegral_ofReal (convolvable_gcdf hσ μ hv x)
    (ae_of_all _ fun y => mul_nonneg (gaussianPDFReal_nonneg 0 t (x - y)) (gcdf_bounds μ hv y).1)]
  unfold gcdf
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal μ (v + t)).integrableOn
    (ae_of_all _ fun z => gaussianPDFReal_nonneg μ (v + t) z)]
  -- Rewrite inner gcdf as lintegral over Ici 0 via u = y - z
  have hinner : ∀ y : ℝ, ENNReal.ofReal (kernel σ x y * ∫ z in Iic y, gaussianPDFReal μ v z) =
      ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 t (x - y) * gaussianPDFReal μ v (y - u)) := by
    intro y
    unfold kernel
    rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 t (x - y))]
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal μ v).integrableOn
      (ae_of_all _ fun z => gaussianPDFReal_nonneg μ v z)]
    rw [← lintegral_const_mul _ (by fun_prop)]
    simp_rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 t (x - y))]
    -- Substitute z = y - u: z ∈ Iic y ↔ u ∈ Ici 0
    have hcomp := lintegral_sub_left_eq_self (μ := volume)
      (fun z => (Iic y).indicator (fun z => ENNReal.ofReal (gaussianPDFReal 0 t (x - y) * gaussianPDFReal μ v z)) z) y
    rw [← lintegral_indicator measurableSet_Iic, ← hcomp]
    rw [← lintegral_indicator measurableSet_Ici]
    congr 1; ext u
    by_cases hu : 0 ≤ u
    · have hyu : y - u ≤ y := by linarith
      simp [hu, hyu]
    · have hyu : ¬ (y - u ≤ y) := by linarith
      simp [hu, hyu]
  simp_rw [hinner]
  -- Swap integrals via Tonelli
  have hmeas : AEMeasurable (Function.uncurry fun y u : ℝ =>
      ENNReal.ofReal (gaussianPDFReal 0 t (x - y) * gaussianPDFReal μ v (y - u)))
      (volume.prod (volume.restrict (Ici 0))) := by
    refine Measurable.aemeasurable ?_
    unfold Function.uncurry gaussianPDFReal
    fun_prop
  rw [lintegral_lintegral_swap hmeas]
  -- Evaluate inner integral over y using completing the square
  have hinner_y : ∀ u : ℝ,
      ∫⁻ y : ℝ, ENNReal.ofReal (gaussianPDFReal 0 t (x - y) * gaussianPDFReal μ v (y - u)) =
      ENNReal.ofReal (gaussianPDFReal μ (v + t) (x - u)) := by
    intro u
    have hshift : ∀ y : ℝ, gaussianPDFReal μ v (y - u) = gaussianPDFReal (μ + u) v y := by
      intro y; unfold gaussianPDFReal; congr 2; ring
    simp_rw [hshift, gaussianPDFReal_mul_eq t v ht hv (μ + u) x]
    simp_rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg (μ + u) (t + v) x)]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_gaussianPDFReal_eq_one _ hw, mul_one]
    congr 1
    rw [add_comm v t]
    unfold gaussianPDFReal; congr 2; ring
  simp_rw [hinner_y]
  -- Substitute w = x - u: u ∈ Ici 0 ↔ w ∈ Iic x
  rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Iic]
  have hcomp2 := lintegral_sub_left_eq_self (μ := volume)
    (fun w => (Iic x).indicator (fun w => ENNReal.ofReal (gaussianPDFReal μ (v + t) w)) w) x
  rw [← hcomp2]
  congr 1; ext u
  by_cases hu : 0 ≤ u
  · have hxu : x - u ≤ x := by linarith
    simp [hu, hxu]
  · have hxu : ¬ (x - u ≤ x) := by linarith
    simp [hu, hxu]

/-! ### FTC integral bounds for Gaussian tails -/

private lemma integral_exp_neg_half_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, Real.exp (-u ^ 2 / 2) ≤
      (1 / a) * (Real.exp (-a ^ 2 / 2) - Real.exp (-b ^ 2 / 2)) := by
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (u * Real.exp (-u ^ 2 / 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-u) u :=
      (((hasDerivAt_pow 2 u).neg).div_const 2).congr_deriv (by push_cast; ring)
    exact (((Real.hasDerivAt_exp _).comp u h1).neg).congr_deriv (by ring)
  have hftc : ∫ u in a..b, u * Real.exp (-u ^ 2 / 2) =
      Real.exp (-a ^ 2 / 2) - Real.exp (-b ^ 2 / 2) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun u : ℝ => u * Real.exp (-u ^ 2 / 2))).intervalIntegrable _ _)
    linarith
  have hle : ∫ u in a..b, Real.exp (-u ^ 2 / 2) ≤
      ∫ u in a..b, (1 / a) * (u * Real.exp (-u ^ 2 / 2)) := by
    apply intervalIntegral.integral_mono_on hab
      ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-u ^ 2 / 2))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun u : ℝ => (1 / a) * (u * Real.exp (-u ^ 2 / 2)))).intervalIntegrable _ _)
    intro u hu
    have h1 : 1 ≤ (1 / a) * u := by
      rw [one_div_mul_eq_div, le_div_iff₀ ha]; linarith [hu.1]
    nlinarith [Real.exp_pos (-u ^ 2 / 2)]
  rw [intervalIntegral.integral_const_mul, hftc] at hle
  exact hle

private lemma integral_exp_neg_half_sq_ge {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (1 / b) * (Real.exp (-a ^ 2 / 2) - Real.exp (-b ^ 2 / 2)) ≤
      ∫ u in a..b, Real.exp (-u ^ 2 / 2) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (u * Real.exp (-u ^ 2 / 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-u) u :=
      (((hasDerivAt_pow 2 u).neg).div_const 2).congr_deriv (by push_cast; ring)
    exact (((Real.hasDerivAt_exp _).comp u h1).neg).congr_deriv (by ring)
  have hftc : ∫ u in a..b, u * Real.exp (-u ^ 2 / 2) =
      Real.exp (-a ^ 2 / 2) - Real.exp (-b ^ 2 / 2) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun u : ℝ => u * Real.exp (-u ^ 2 / 2))).intervalIntegrable _ _)
    linarith
  have hge : ∫ u in a..b, (1 / b) * (u * Real.exp (-u ^ 2 / 2)) ≤
      ∫ u in a..b, Real.exp (-u ^ 2 / 2) := by
    apply intervalIntegral.integral_mono_on hab
      ((by fun_prop : Continuous (fun u : ℝ => (1 / b) * (u * Real.exp (-u ^ 2 / 2)))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-u ^ 2 / 2))).intervalIntegrable _ _)
    intro u hu
    have h1 : (1 / b) * u ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one hb]; exact hu.2
    nlinarith [Real.exp_pos (-u ^ 2 / 2)]
  rw [intervalIntegral.integral_const_mul, hftc] at hge
  exact hge

/-! ### The two numerical inequalities at x = 0 -/

private lemma num_ineq_1 :
    (25 : ℝ) * (13 / 169 : ℝ) * ((13 : ℝ)⁻¹ * Real.exp (-1 / 2)) <
      (1225 : ℝ) * (91 / 1369 : ℝ) * ((37 : ℝ)⁻¹ * Real.exp (-8281 / 2738)) := by
  -- Equivalent to exp(3456/1369) < (91/37)^3
  have h_ub : Real.exp (3456 / 1369 : ℝ) < (91 / 37 : ℝ) ^ 3 := by
    have h1 := exp_ub_div4 (x := 3456 / 1369) (by norm_num) (by norm_num)
    have h2 : ((1 - (3456 / 1369 / 4 : ℝ) + (3456 / 1369 / 4) ^ 2 / 2 -
        (3456 / 1369 / 4) ^ 3 / 6 + (3456 / 1369 / 4) ^ 4 / 24 -
        (3456 / 1369 / 4) ^ 5 / 120)⁻¹) ^ 4 < (91 / 37 : ℝ) ^ 3 := by norm_num
    linarith
  have hexp_eq : Real.exp (-1 / 2 : ℝ) = Real.exp (-8281 / 2738 : ℝ) * Real.exp (3456 / 1369 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hexp_eq]
  have hpos : 0 < Real.exp (-8281 / 2738 : ℝ) := Real.exp_pos _
  nlinarith

private lemma num_ineq_2 :
    (1225 : ℝ) * ((37 / 91 : ℝ) * (Real.exp (-8281 / 2738) - Real.exp (-169 / 50))) <
      (25 : ℝ) * ((2 / 3 : ℝ) * (Real.exp (-1 / 2) - Real.exp (-9 / 8)) +
        (5 / 13 : ℝ) * (Real.exp (-9 / 8) - Real.exp (-169 / 50))) := by
  have hub1 : Real.exp (12168 / 34225 : ℝ) ≤
      ((1 - (12168 / 34225 / 4 : ℝ) + (12168 / 34225 / 4) ^ 2 / 2 -
        (12168 / 34225 / 4) ^ 3 / 6 + (12168 / 34225 / 4) ^ 4 / 24 -
        (12168 / 34225 / 4) ^ 5 / 120)⁻¹) ^ 4 :=
    exp_ub_div4 (by norm_num) (by norm_num)
  have hub2 : Real.exp (451 / 200 : ℝ) ≤
      ((1 - (451 / 200 / 4 : ℝ) + (451 / 200 / 4) ^ 2 / 2 -
        (451 / 200 / 4) ^ 3 / 6 + (451 / 200 / 4) ^ 4 / 24 -
        (451 / 200 / 4) ^ 5 / 120)⁻¹) ^ 4 :=
    exp_ub_div4 (by norm_num) (by norm_num)
  have hlb3 : (1 + (72 / 25 / 4 : ℝ) + (72 / 25 / 4) ^ 2 / 2 +
      (72 / 25 / 4) ^ 3 / 6 + (72 / 25 / 4) ^ 4 / 24) ^ 4 ≤ Real.exp (72 / 25 : ℝ) :=
    exp_lb_div4 (by norm_num)
  have hnum : (259 / 13 : ℝ) * (Real.exp (12168 / 34225) - 1) +
      (11 / 39 : ℝ) * Real.exp (451 / 200) + 5 / 13 < (2 / 3 : ℝ) * Real.exp (72 / 25) := by
    have hcalc : (259 / 13 : ℝ) * (((1 - (12168 / 34225 / 4 : ℝ) + (12168 / 34225 / 4) ^ 2 / 2 -
          (12168 / 34225 / 4) ^ 3 / 6 + (12168 / 34225 / 4) ^ 4 / 24 -
          (12168 / 34225 / 4) ^ 5 / 120)⁻¹) ^ 4 - 1) +
        (11 / 39 : ℝ) * ((1 - (451 / 200 / 4 : ℝ) + (451 / 200 / 4) ^ 2 / 2 -
          (451 / 200 / 4) ^ 3 / 6 + (451 / 200 / 4) ^ 4 / 24 -
          (451 / 200 / 4) ^ 5 / 120)⁻¹) ^ 4 + 5 / 13 <
        (2 / 3 : ℝ) * (1 + (72 / 25 / 4 : ℝ) + (72 / 25 / 4) ^ 2 / 2 +
          (72 / 25 / 4) ^ 3 / 6 + (72 / 25 / 4) ^ 4 / 24) ^ 4 := by norm_num
    linarith
  have he1 : Real.exp (-8281 / 2738 : ℝ) = Real.exp (-169 / 50 : ℝ) * Real.exp (12168 / 34225 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have he2 : Real.exp (-9 / 8 : ℝ) = Real.exp (-169 / 50 : ℝ) * Real.exp (451 / 200 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have he3 : Real.exp (-1 / 2 : ℝ) = Real.exp (-169 / 50 : ℝ) * Real.exp (72 / 25 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [he1, he2, he3]
  have hpos : 0 < Real.exp (-169 / 50 : ℝ) := Real.exp_pos _
  nlinarith

/-! ### Helper for soleZero from monotonicity on [a, b] and outside signs -/

private lemma exists_soleZero_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : Continuous g)
    (hpos_left : ∀ x < a, 0 < g x)
    (hneg_right : ∀ x > b, g x < 0)
    (hanti : StrictAntiOn g (Icc a b)) :
    ∃ x₀ ∈ Icc a b, soleZero g x₀ := by
  have ha_ge : 0 ≤ g a := by
    have htend : Filter.Tendsto g (nhdsWithin a (Iio a)) (nhds (g a)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have : (nhdsWithin a (Iio a)).NeBot := nhdsWithin_Iio_neBot le_rfl
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun x hx => le_of_lt (hpos_left x hx))
  have hb_le : g b ≤ 0 := by
    have htend : Filter.Tendsto g (nhdsWithin b (Ioi b)) (nhds (g b)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have : (nhdsWithin b (Ioi b)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun x hx => le_of_lt (hneg_right x hx))
  have hmem : (0 : ℝ) ∈ Icc (g b) (g a) := ⟨hb_le, ha_ge⟩
  obtain ⟨x₀, hx₀, hgx₀⟩ := intermediate_value_Icc' hab hcont.continuousOn hmem
  refine ⟨x₀, hx₀, fun x => ⟨fun hgx => ?_, fun hx => hx ▸ hgx₀⟩⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hxa : x < a
    · linarith [hpos_left x hxa]
    · push Not at hxa
      have hx_in : x ∈ Icc a b := ⟨hxa, le_trans (le_of_lt hlt) hx₀.2⟩
      have := hanti hx_in hx₀ hlt
      linarith
  · by_cases hxb : b < x
    · linarith [hneg_right x hxb]
    · push Not at hxb
      have hx_in : x ∈ Icc a b := ⟨le_trans hx₀.1 (le_of_lt hgt), hxb⟩
      have := hanti hx₀ hx_in hgt
      linarith

private lemma neg_gpdf''_pos_on (v : ℝ≥0) (hv : (8281 : ℝ) < (v : ℝ)) :
    ∀ x ∈ Icc (-13 : ℝ) 91, 0 < -gpdf'' 0 v x := by
  intro x hx
  have hvpos : (0 : ℝ) < (v : ℝ) := by linarith
  have hvne : v ≠ 0 := NNReal.coe_ne_zero.mp (ne_of_gt hvpos)
  unfold gpdf''
  have hx2 : x ^ 2 ≤ 8281 := by
    have h1 : -13 ≤ x := hx.1
    have h2 : x ≤ 91 := hx.2
    nlinarith
  have hcoef : 0 < -(((x - 0) ^ 2 / (v : ℝ) - 1) / (v : ℝ)) := by
    rw [sub_zero]
    have hlt : x ^ 2 / (v : ℝ) < 1 := by
      rw [div_lt_one hvpos]; linarith
    have : (1 - x ^ 2 / (v : ℝ)) / (v : ℝ) > 0 := div_pos (by linarith) hvpos
    have heq : -((x ^ 2 / (v : ℝ) - 1) / (v : ℝ)) = (1 - x ^ 2 / (v : ℝ)) / (v : ℝ) := by ring
    linarith
  have hp := gaussianPDFReal_pos 0 v x hvne
  nlinarith

private lemma gpdf_diff_pos_on :
    ∀ x ∈ Icc (-13 : ℝ) 91,
      0 < gpdf 0 (10000 : ℝ≥0) x - gpdf 0 (10144 : ℝ≥0) x := by
  intro x hx
  unfold gpdf gaussianPDFReal
  simp only [sub_zero, NNReal.coe_ofNat]
  have hx2 : x ^ 2 ≤ 8281 := by
    have h1 : -13 ≤ x := hx.1
    have h2 : x ≤ 91 := hx.2
    nlinarith
  -- Show (√(2π * 10144))⁻¹ * exp(-x²/20288) < (√(2π * 10000))⁻¹ * exp(-x²/20000)
  -- Equivalent to exp(x² * 144 / (10000 * 20288)) < √(10144 / 10000)
  -- Equivalent to exp(x² * 288 / (10000 * 20288)) < 10144 / 10000
  have hexp_lt : Real.exp (x ^ 2 * 288 / (10000 * 20288)) < 10144 / 10000 := by
    have hu : x ^ 2 * 288 / (10000 * 20288) ≤ 8281 * 288 / (10000 * 20288) := by
      gcongr
    have h1 : Real.exp (x ^ 2 * 288 / (10000 * 20288)) ≤ Real.exp (8281 * 288 / (10000 * 20288)) :=
      Real.exp_le_exp.mpr hu
    have h2 : Real.exp (8281 * 288 / (10000 * 20288) : ℝ) ≤
        (1 - 8281 * 288 / (10000 * 20288 : ℝ))⁻¹ := by
      have ha := Real.add_one_le_exp (-(8281 * 288 / (10000 * 20288 : ℝ)))
      rw [Real.exp_neg] at ha
      have hpos : (0 : ℝ) < 1 - 8281 * 288 / (10000 * 20288) := by norm_num
      exact (le_inv_comm₀ hpos (Real.exp_pos _)).mp (by linarith)
    have h3 : (1 - 8281 * 288 / (10000 * 20288 : ℝ))⁻¹ < 10144 / 10000 := by norm_num
    linarith
  have hsqrt_lt : Real.exp (x ^ 2 * 144 / (10000 * 20288)) < √(10144 / 10000) := by
    rw [Real.lt_sqrt (le_of_lt (Real.exp_pos _))]
    have h2 : ((2 : ℕ) : ℝ) * (x ^ 2 * 144 / (10000 * 20288)) = x ^ 2 * 288 / (10000 * 20288) := by
      push_cast; ring
    rwa [← Real.exp_nat_mul, h2]
  have hratio : √(2 * π * 10144) / √(2 * π * 10000) = √(10144 / 10000) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1; field_simp
  have hmul : Real.exp (-(x ^ 2) / (2 * 10144)) =
      Real.exp (-(x ^ 2) / (2 * 10000)) * Real.exp (x ^ 2 * 144 / (10000 * 20288)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hmul]
  rw [← hratio] at hsqrt_lt
  have hs1 : 0 < √(2 * π * 10000) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < √(2 * π * 10144) := Real.sqrt_pos.mpr (by positivity)
  have he : 0 < Real.exp (-(x ^ 2) / (2 * 10000)) := Real.exp_pos _
  rw [lt_div_iff₀ hs1] at hsqrt_lt
  have h4 : Real.exp (-(x ^ 2) / (2 * 10000)) *
      (Real.exp (x ^ 2 * 144 / (10000 * 20288)) * √(2 * π * 10000)) <
      Real.exp (-(x ^ 2) / (2 * 10000)) * √(2 * π * 10144) :=
    mul_lt_mul_of_pos_left hsqrt_lt he
  have h5 : (√(2 * π * 10144))⁻¹ * (Real.exp (-(x ^ 2) / (2 * 10000)) *
      Real.exp (x ^ 2 * 144 / (10000 * 20288))) <
      (√(2 * π * 10000))⁻¹ * Real.exp (-(x ^ 2) / (2 * 10000)) := by
    rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ hs2 hs1]
    linarith
  linarith

private lemma exists_large_w0 :
    ∃ w0 : ℝ, 0 < w0 ∧
      (∀ x ∈ Icc (-13 : ℝ) 91,
        w0 * gpdf'' 0 10000 x + 25 * gpdf'' (-13) 25 x + 1225 * gpdf'' 91 1225 x < 0) ∧
      (∀ x ∈ Icc (-13 : ℝ) 91,
        w0 * gpdf'' 0 10144 x + 25 * gpdf'' (-13) 169 x + 1225 * gpdf'' 91 1369 x < 0) ∧
      (∀ x ∈ Icc (-13 : ℝ) 91,
        w0 * (gpdf 0 10144 x - gpdf 0 10000 x) +
          25 * (gpdf (-13) 169 x - gpdf (-13) 25 x) +
          1225 * (gpdf 91 1369 x - gpdf 91 1225 x) < 0) := by
  have hK : IsCompact (Icc (-13 : ℝ) 91) := isCompact_Icc
  have hne : (Icc (-13 : ℝ) 91).Nonempty := ⟨0, by norm_num⟩
  -- Positive lower bounds on the three w0 coefficients (negated)
  have hc1 : ContinuousOn (fun x => -gpdf'' 0 10000 x) (Icc (-13 : ℝ) 91) :=
    (continuous_gpdf'' 0 10000).neg.continuousOn
  obtain ⟨a1, ha1, hm1⟩ := hK.exists_isMinOn hne hc1
  have hm1_pos : 0 < -gpdf'' 0 10000 a1 := neg_gpdf''_pos_on 10000 (by norm_num) a1 ha1
  have hc2 : ContinuousOn (fun x => -gpdf'' 0 10144 x) (Icc (-13 : ℝ) 91) :=
    (continuous_gpdf'' 0 10144).neg.continuousOn
  obtain ⟨a2, ha2, hm2⟩ := hK.exists_isMinOn hne hc2
  have hm2_pos : 0 < -gpdf'' 0 10144 a2 := neg_gpdf''_pos_on 10144 (by norm_num) a2 ha2
  have hc3 : ContinuousOn (fun x => gpdf 0 10000 x - gpdf 0 10144 x) (Icc (-13 : ℝ) 91) :=
    ((continuous_gpdf 0 10000).sub (continuous_gpdf 0 10144)).continuousOn
  obtain ⟨a3, ha3, hm3⟩ := hK.exists_isMinOn hne hc3
  have hm3_pos : 0 < gpdf 0 10000 a3 - gpdf 0 10144 a3 := gpdf_diff_pos_on a3 ha3
  -- Upper bounds on the three remainder functions
  have hr1 : ContinuousOn (fun x => 25 * gpdf'' (-13) 25 x + 1225 * gpdf'' 91 1225 x) (Icc (-13 : ℝ) 91) :=
    (((continuous_gpdf'' (-13) 25).const_mul 25).add ((continuous_gpdf'' 91 1225).const_mul 1225)).continuousOn
  obtain ⟨b1, hb1, hM1⟩ := hK.exists_isMaxOn hne hr1
  have hr2 : ContinuousOn (fun x => 25 * gpdf'' (-13) 169 x + 1225 * gpdf'' 91 1369 x) (Icc (-13 : ℝ) 91) :=
    (((continuous_gpdf'' (-13) 169).const_mul 25).add ((continuous_gpdf'' 91 1369).const_mul 1225)).continuousOn
  obtain ⟨b2, hb2, hM2⟩ := hK.exists_isMaxOn hne hr2
  have hr3 : ContinuousOn (fun x => 25 * (gpdf (-13) 169 x - gpdf (-13) 25 x) +
      1225 * (gpdf 91 1369 x - gpdf 91 1225 x)) (Icc (-13 : ℝ) 91) :=
    ((((continuous_gpdf (-13) 169).sub (continuous_gpdf (-13) 25)).const_mul 25).add
      (((continuous_gpdf 91 1369).sub (continuous_gpdf 91 1225)).const_mul 1225)).continuousOn
  obtain ⟨b3, hb3, hM3⟩ := hK.exists_isMaxOn hne hr3
  set m1 := -gpdf'' 0 10000 a1
  set m2 := -gpdf'' 0 10144 a2
  set m3 := gpdf 0 10000 a3 - gpdf 0 10144 a3
  set M1 := 25 * gpdf'' (-13) 25 b1 + 1225 * gpdf'' 91 1225 b1
  set M2 := 25 * gpdf'' (-13) 169 b2 + 1225 * gpdf'' 91 1369 b2
  set M3 := 25 * (gpdf (-13) 169 b3 - gpdf (-13) 25 b3) + 1225 * (gpdf 91 1369 b3 - gpdf 91 1225 b3)
  set w0 := max 1 (max (M1 / m1 + 1) (max (M2 / m2 + 1) (M3 / m3 + 1)))
  have hw0_pos : 0 < w0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hw1 : M1 / m1 < w0 := by
    have : M1 / m1 + 1 ≤ w0 := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hw2 : M2 / m2 < w0 := by
    have : M2 / m2 + 1 ≤ w0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    linarith
  have hw3 : M3 / m3 < w0 := by
    have : M3 / m3 + 1 ≤ w0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    linarith
  refine ⟨w0, hw0_pos, ?_, ?_, ?_⟩
  · intro x hx
    have hmin : m1 ≤ -gpdf'' 0 10000 x := hm1 hx
    have hmax : 25 * gpdf'' (-13) 25 x + 1225 * gpdf'' 91 1225 x ≤ M1 := hM1 hx
    have hlt : M1 < w0 * m1 := (div_lt_iff₀ hm1_pos).mp hw1
    nlinarith
  · intro x hx
    have hmin : m2 ≤ -gpdf'' 0 10144 x := hm2 hx
    have hmax : 25 * gpdf'' (-13) 169 x + 1225 * gpdf'' 91 1369 x ≤ M2 := hM2 hx
    have hlt : M2 < w0 * m2 := (div_lt_iff₀ hm2_pos).mp hw2
    nlinarith
  · intro x hx
    have hmin : m3 ≤ gpdf 0 10000 x - gpdf 0 10144 x := hm3 hx
    have hmax : 25 * (gpdf (-13) 169 x - gpdf (-13) 25 x) +
        1225 * (gpdf 91 1369 x - gpdf 91 1225 x) ≤ M3 := hM3 hx
    have hlt : M3 < w0 * m3 := (div_lt_iff₀ hm3_pos).mp hw3
    nlinarith

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_453292.main) := by
  intro hmain
  obtain ⟨w0, hw0_pos, hf3_neg, hsf3_neg, hD1_neg⟩ := exists_large_w0
  let f : ℝ → ℝ := fun x => w0 * gcdf 0 10000 x + 25 * gcdf (-13) 25 x + 1225 * gcdf 91 1225 x
  let f1 : ℝ → ℝ := fun x => w0 * gpdf 0 10000 x + 25 * gpdf (-13) 25 x + 1225 * gpdf 91 1225 x
  let f2 : ℝ → ℝ := fun x => w0 * gpdf' 0 10000 x + 25 * gpdf' (-13) 25 x + 1225 * gpdf' 91 1225 x
  let f3 : ℝ → ℝ := fun x => w0 * gpdf'' 0 10000 x + 25 * gpdf'' (-13) 25 x + 1225 * gpdf'' 91 1225 x
  have hσ : (0 : ℝ) < 12 := by norm_num
  have ht_eq : Real.toNNReal ((12 : ℝ) ^ 2) = (144 : ℝ≥0) := by
    apply NNReal.eq; norm_num
  -- Derivatives of f
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f1 x) x := fun x =>
    (((hasDerivAt_gcdf 0 10000 x).const_mul w0).add
      ((hasDerivAt_gcdf (-13) 25 x).const_mul 25)).add
      ((hasDerivAt_gcdf 91 1225 x).const_mul 1225)
  have hf1_eq : deriv f = f1 := funext fun x => (hf_deriv x).deriv
  have hf1_deriv : ∀ x : ℝ, HasDerivAt f1 (f2 x) x := fun x =>
    (((hasDerivAt_gpdf 0 (by norm_num) x).const_mul w0).add
      ((hasDerivAt_gpdf (-13) (by norm_num) x).const_mul 25)).add
      ((hasDerivAt_gpdf 91 (by norm_num) x).const_mul 1225)
  have hf2_eq : deriv (deriv f) = f2 := by
    rw [hf1_eq]; exact funext fun x => (hf1_deriv x).deriv
  have hf2_deriv : ∀ x : ℝ, HasDerivAt f2 (f3 x) x := fun x =>
    (((hasDerivAt_gpdf' 0 (by norm_num) x).const_mul w0).add
      ((hasDerivAt_gpdf' (-13) (by norm_num) x).const_mul 25)).add
      ((hasDerivAt_gpdf' 91 (by norm_num) x).const_mul 1225)
  -- ContDiff
  have hf_smooth : ContDiff ℝ ∞ f :=
    ((contDiff_const.mul (contDiff_gcdf 0 10000)).add
      (contDiff_const.mul (contDiff_gcdf (-13) 25))).add
      (contDiff_const.mul (contDiff_gcdf 91 1225))
  -- Monotone
  have hf_mono : Monotone f := by
    apply monotone_of_deriv_nonneg (fun x => (hf_deriv x).differentiableAt)
    intro x
    rw [hf1_eq]
    have h0 := gaussianPDFReal_pos 0 10000 x (by norm_num)
    have h1 := gaussianPDFReal_pos (-13) 25 x (by norm_num)
    have h2 := gaussianPDFReal_pos 91 1225 x (by norm_num)
    unfold f1 gpdf
    positivity
  -- f2(0) = 0
  have hf2_zero : f2 0 = 0 := by
    unfold f2 gpdf' gaussianPDFReal
    simp only [sub_zero, zero_div, neg_zero, zero_mul, mul_zero, zero_add, sub_neg_eq_add,
      NNReal.coe_ofNat]
    have hsq1 : √(2 * π * 25) = 5 * √(2 * π) := by
      have : (2 * π * 25 : ℝ) = 25 * (2 * π) := by ring
      rw [this, Real.sqrt_mul (by norm_num)]
      have h25 : √(25 : ℝ) = 5 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h25]
    have hsq2 : √(2 * π * 1225) = 35 * √(2 * π) := by
      have : (2 * π * 1225 : ℝ) = 1225 * (2 * π) := by ring
      rw [this, Real.sqrt_mul (by norm_num)]
      have h1225 : √(1225 : ℝ) = 35 := by rw [show (1225 : ℝ) = 35 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h1225]
    have hexp : -(0 - (91 : ℝ)) ^ 2 / (2 * 1225) = -(13 : ℝ) ^ 2 / (2 * 25) := by norm_num
    rw [hsq1, hsq2, hexp]
    ring
  -- f2 is strictly decreasing on [-13, 91]
  have hf2_anti : StrictAntiOn f2 (Icc (-13 : ℝ) 91) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (-13) 91)
    · exact (((continuous_gpdf' 0 10000).const_mul w0).add
        ((continuous_gpdf' (-13) 25).const_mul 25)).add
        ((continuous_gpdf' 91 1225).const_mul 1225) |>.continuousOn
    · intro x hx
      rw [(hf2_deriv x).deriv]
      exact hf3_neg x (interior_subset hx)
  -- Sign of f2 on ℝ
  have hf2_pos : ∀ x < 0, 0 < f2 x := by
    intro x hx
    by_cases hxm : x < -13
    · unfold f2 gpdf'
      have h0 := gaussianPDFReal_pos 0 10000 x (by norm_num)
      have h1 := gaussianPDFReal_pos (-13) 25 x (by norm_num)
      have h2 := gaussianPDFReal_pos 91 1225 x (by norm_num)
      simp only [NNReal.coe_ofNat]
      have t0 : 0 < w0 * (-((x - 0) / 10000) * gaussianPDFReal 0 10000 x) :=
        mul_pos hw0_pos (mul_pos (by linarith) h0)
      have t1 : 0 < 25 * (-((x - -13) / 25) * gaussianPDFReal (-13) 25 x) :=
        mul_pos (by norm_num) (mul_pos (by linarith) h1)
      have t2 : 0 < 1225 * (-((x - 91) / 1225) * gaussianPDFReal 91 1225 x) :=
        mul_pos (by norm_num) (mul_pos (by linarith) h2)
      linarith
    · push Not at hxm
      have hx_in : x ∈ Icc (-13 : ℝ) 91 := ⟨hxm, by linarith⟩
      have h0_in : (0 : ℝ) ∈ Icc (-13 : ℝ) 91 := by norm_num
      have := hf2_anti hx_in h0_in hx
      linarith
  have hf2_neg : ∀ x > 0, f2 x < 0 := by
    intro x hx
    by_cases hxp : 91 < x
    · unfold f2 gpdf'
      have h0 := gaussianPDFReal_pos 0 10000 x (by norm_num)
      have h1 := gaussianPDFReal_pos (-13) 25 x (by norm_num)
      have h2 := gaussianPDFReal_pos 91 1225 x (by norm_num)
      simp only [NNReal.coe_ofNat]
      have t0 : w0 * (-((x - 0) / 10000) * gaussianPDFReal 0 10000 x) < 0 :=
        mul_neg_of_pos_of_neg hw0_pos (mul_neg_of_neg_of_pos (by linarith) h0)
      have t1 : 25 * (-((x - -13) / 25) * gaussianPDFReal (-13) 25 x) < 0 :=
        mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos (by linarith) h1)
      have t2 : 1225 * (-((x - 91) / 1225) * gaussianPDFReal 91 1225 x) < 0 :=
        mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos (by linarith) h2)
      linarith
    · push Not at hxp
      have hx_in : x ∈ Icc (-13 : ℝ) 91 := ⟨by linarith, hxp⟩
      have h0_in : (0 : ℝ) ∈ Icc (-13 : ℝ) 91 := by norm_num
      have := hf2_anti h0_in hx_in hx
      linarith
  -- soleZero (deriv (deriv f)) 0
  have hsole0 : soleZero (deriv (deriv f)) 0 := by
    rw [hf2_eq]
    intro x
    constructor
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hf2_pos x hlt]
      · linarith [hf2_neg x hgt]
    · intro h; rw [h]; exact hf2_zero
  -- StrictConvexOn (Iio 0) f and StrictConcaveOn (Ioi 0) f
  have hconv : StrictConvexOn ℝ (Iio 0) f := by
    apply strictConvexOn_of_deriv2_pos (convex_Iio 0) hf_smooth.continuous.continuousOn
    intro x hx
    rw [interior_Iio] at hx
    change 0 < deriv (deriv f) x
    rw [hf2_eq]
    exact hf2_pos x hx
  have hconc : StrictConcaveOn ℝ (Ioi 0) f := by
    apply strictConcaveOn_of_deriv2_neg (convex_Ioi 0) hf_smooth.continuous.continuousOn
    intro x hx
    rw [interior_Ioi] at hx
    change deriv (deriv f) x < 0
    rw [hf2_eq]
    exact hf2_neg x hx
  -- Convolvability of f and f''
  have hconv_f : convolvable 12 f := by
    intro x
    have hi0 := (convolvable_gcdf hσ 0 (v := 10000) (by norm_num) x).const_mul w0
    have hi1 := (convolvable_gcdf hσ (-13) (v := 25) (by norm_num) x).const_mul 25
    have hi2 := (convolvable_gcdf hσ 91 (v := 1225) (by norm_num) x).const_mul 1225
    refine ((hi0.add hi1).add hi2).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply]; dsimp only [f]; ring
  have hconv_f2 : convolvable 12 (deriv (deriv f)) := by
    rw [hf2_eq]
    intro x
    have hi0 := (convolvable_gpdf' hσ 0 (v := 10000) (by norm_num) x).const_mul w0
    have hi1 := (convolvable_gpdf' hσ (-13) (v := 25) (by norm_num) x).const_mul 25
    have hi2 := (convolvable_gpdf' hσ 91 (v := 1225) (by norm_num) x).const_mul 1225
    refine ((hi0.add hi1).add hi2).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply]; dsimp only [f2]; ring
  -- Closed form of smooth 12 (deriv (deriv f))
  let sf2 : ℝ → ℝ := fun x => w0 * gpdf' 0 10144 x + 25 * gpdf' (-13) 169 x + 1225 * gpdf' 91 1369 x
  have hsf2_eq : smooth 12 (deriv (deriv f)) = sf2 := by
    rw [hf2_eq]
    ext x
    unfold smooth
    have hi0 := (convolvable_gpdf' hσ 0 (v := 10000) (by norm_num) x).const_mul w0
    have hi1 := (convolvable_gpdf' hσ (-13) (v := 25) (by norm_num) x).const_mul 25
    have hi2 := (convolvable_gpdf' hσ 91 (v := 1225) (by norm_num) x).const_mul 1225
    have hsplit : (fun y : ℝ => kernel 12 x y * f2 y) =
        fun y : ℝ => (w0 * (kernel 12 x y * gpdf' 0 10000 y) +
          25 * (kernel 12 x y * gpdf' (-13) 25 y)) +
          1225 * (kernel 12 x y * gpdf' 91 1225 y) := by
      ext y; dsimp only [f2]; ring
    have hi01 : Integrable (fun y : ℝ => w0 * (kernel 12 x y * gpdf' 0 10000 y) +
        25 * (kernel 12 x y * gpdf' (-13) 25 y)) := hi0.add hi1
    rw [hsplit, integral_add hi01 hi2, integral_add hi0 hi1,
      integral_const_mul, integral_const_mul, integral_const_mul]
    change w0 * smooth 12 (gpdf' 0 10000) x + 25 * smooth 12 (gpdf' (-13) 25) x +
      1225 * smooth 12 (gpdf' 91 1225) x = sf2 x
    rw [smooth_gpdf' hσ 0 (by norm_num), smooth_gpdf' hσ (-13) (by norm_num),
      smooth_gpdf' hσ 91 (by norm_num), ht_eq]
    norm_num [sf2]
  -- Closed form of smooth 12 f x - f x
  let D : ℝ → ℝ := fun x =>
    w0 * (gcdf 0 10144 x - gcdf 0 10000 x) +
    25 * (gcdf (-13) 169 x - gcdf (-13) 25 x) +
    1225 * (gcdf 91 1369 x - gcdf 91 1225 x)
  have hD_eq : (fun x => smooth 12 f x - f x) = D := by
    ext x
    unfold smooth
    have hi0 := (convolvable_gcdf hσ 0 (v := 10000) (by norm_num) x).const_mul w0
    have hi1 := (convolvable_gcdf hσ (-13) (v := 25) (by norm_num) x).const_mul 25
    have hi2 := (convolvable_gcdf hσ 91 (v := 1225) (by norm_num) x).const_mul 1225
    have hsplit : (fun y : ℝ => kernel 12 x y * f y) =
        fun y : ℝ => (w0 * (kernel 12 x y * gcdf 0 10000 y) +
          25 * (kernel 12 x y * gcdf (-13) 25 y)) +
          1225 * (kernel 12 x y * gcdf 91 1225 y) := by
      ext y; dsimp only [f]; ring
    have hi01 : Integrable (fun y : ℝ => w0 * (kernel 12 x y * gcdf 0 10000 y) +
        25 * (kernel 12 x y * gcdf (-13) 25 y)) := hi0.add hi1
    rw [hsplit, integral_add hi01 hi2, integral_add hi0 hi1,
      integral_const_mul, integral_const_mul, integral_const_mul]
    change (w0 * smooth 12 (gcdf 0 10000) x + 25 * smooth 12 (gcdf (-13) 25) x +
      1225 * smooth 12 (gcdf 91 1225) x) - f x = D x
    rw [smooth_gcdf hσ 0 (by norm_num), smooth_gcdf hσ (-13) (by norm_num),
      smooth_gcdf hσ 91 (by norm_num), ht_eq]
    have h1 : (10000 : ℝ≥0) + 144 = 10144 := by norm_num
    have h2 : (25 : ℝ≥0) + 144 = 169 := by norm_num
    have h3 : (1225 : ℝ≥0) + 144 = 1369 := by norm_num
    rw [h1, h2, h3]
    dsimp only [f, D]; ring
  -- Existence and sign of x₁
  have hsf2_anti : StrictAntiOn sf2 (Icc (-13 : ℝ) 91) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (-13) 91)
    · exact ((((continuous_gpdf' 0 10144).const_mul w0).add
        ((continuous_gpdf' (-13) 169).const_mul 25)).add
        ((continuous_gpdf' 91 1369).const_mul 1225)).continuousOn
    · intro x hx
      have hd : HasDerivAt sf2 (w0 * gpdf'' 0 10144 x + 25 * gpdf'' (-13) 169 x +
          1225 * gpdf'' 91 1369 x) x :=
        (((hasDerivAt_gpdf' 0 (by norm_num) x).const_mul w0).add
          ((hasDerivAt_gpdf' (-13) (by norm_num) x).const_mul 25)).add
          ((hasDerivAt_gpdf' 91 (by norm_num) x).const_mul 1225)
      rw [hd.deriv]
      exact hsf3_neg x (interior_subset hx)
  obtain ⟨x₁, hx₁_in, hx₁_sole⟩ := exists_soleZero_Icc (g := sf2) (a := -13) (b := 91)
    (by norm_num)
    ((((continuous_gpdf' 0 10144).const_mul w0).add
      ((continuous_gpdf' (-13) 169).const_mul 25)).add
      ((continuous_gpdf' 91 1369).const_mul 1225))
    (fun x hx => by
      unfold sf2 gpdf'
      have h0 := gaussianPDFReal_pos 0 10144 x (by norm_num)
      have h1 := gaussianPDFReal_pos (-13) 169 x (by norm_num)
      have h2 := gaussianPDFReal_pos 91 1369 x (by norm_num)
      simp only [NNReal.coe_ofNat]
      have t0 : 0 < w0 * (-((x - 0) / 10144) * gaussianPDFReal 0 10144 x) :=
        mul_pos hw0_pos (mul_pos (by linarith) h0)
      have t1 : 0 < 25 * (-((x - -13) / 169) * gaussianPDFReal (-13) 169 x) :=
        mul_pos (by norm_num) (mul_pos (by linarith) h1)
      have t2 : 0 < 1225 * (-((x - 91) / 1369) * gaussianPDFReal 91 1369 x) :=
        mul_pos (by norm_num) (mul_pos (by linarith) h2)
      linarith)
    (fun x hx => by
      unfold sf2 gpdf'
      have h0 := gaussianPDFReal_pos 0 10144 x (by norm_num)
      have h1 := gaussianPDFReal_pos (-13) 169 x (by norm_num)
      have h2 := gaussianPDFReal_pos 91 1369 x (by norm_num)
      simp only [NNReal.coe_ofNat]
      have t0 : w0 * (-((x - 0) / 10144) * gaussianPDFReal 0 10144 x) < 0 :=
        mul_neg_of_pos_of_neg hw0_pos (mul_neg_of_neg_of_pos (by linarith) h0)
      have t1 : 25 * (-((x - -13) / 169) * gaussianPDFReal (-13) 169 x) < 0 :=
        mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos (by linarith) h1)
      have t2 : 1225 * (-((x - 91) / 1369) * gaussianPDFReal 91 1369 x) < 0 :=
        mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos (by linarith) h2)
      linarith)
    hsf2_anti
  -- Show sf2 0 > 0, hence x₁ > 0
  have hsf2_0_pos : 0 < sf2 0 := by
    unfold sf2 gpdf' gaussianPDFReal
    simp only [sub_zero, zero_div, neg_zero, zero_mul, mul_zero, zero_add, sub_neg_eq_add,
      NNReal.coe_ofNat]
    have hsq1 : √(2 * π * 169) = 13 * √(2 * π) := by
      have : (2 * π * 169 : ℝ) = 169 * (2 * π) := by ring
      rw [this, Real.sqrt_mul (by norm_num)]
      have h169 : √(169 : ℝ) = 13 := by rw [show (169 : ℝ) = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h169]
    have hsq2 : √(2 * π * 1369) = 37 * √(2 * π) := by
      have : (2 * π * 1369 : ℝ) = 1369 * (2 * π) := by ring
      rw [this, Real.sqrt_mul (by norm_num)]
      have h1369 : √(1369 : ℝ) = 37 := by rw [show (1369 : ℝ) = 37 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h1369]
    have he1 : -(13 : ℝ) ^ 2 / (2 * 169) = -1 / 2 := by norm_num
    have he2 : -(0 - (91 : ℝ)) ^ 2 / (2 * 1369) = -8281 / 2738 := by norm_num
    rw [hsq1, hsq2, he1, he2]
    have hsqrt_pos : 0 < (√(2 * π))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hkey := num_ineq_1
    have hrew : (25 : ℝ) * (-(13 / 169) * ((13 * √(2 * π))⁻¹ * Real.exp (-1 / 2))) +
        1225 * (-((0 - 91) / 1369) * ((37 * √(2 * π))⁻¹ * Real.exp (-8281 / 2738))) =
        (√(2 * π))⁻¹ * (1225 * (91 / 1369) * ((37 : ℝ)⁻¹ * Real.exp (-8281 / 2738)) -
          25 * (13 / 169) * ((13 : ℝ)⁻¹ * Real.exp (-1 / 2))) := by
      rw [mul_inv, mul_inv]; ring
    rw [hrew]
    exact mul_pos hsqrt_pos (by linarith)
  have hx₁_pos : 0 < x₁ := by
    by_contra h
    push Not at h
    have h0_in : (0 : ℝ) ∈ Icc (-13 : ℝ) 91 := by norm_num
    have hzero : sf2 x₁ = 0 := (hx₁_sole x₁).mpr rfl
    rcases eq_or_lt_of_le h with rfl | hlt
    · linarith
    · have := hsf2_anti hx₁_in h0_in hlt
      linarith
  -- Existence and sign of x₂
  have hD_anti : StrictAntiOn D (Icc (-13 : ℝ) 91) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (-13) 91)
    · exact (((((contDiff_gcdf 0 10144).continuous.sub (contDiff_gcdf 0 10000).continuous).const_mul w0).add
        (((contDiff_gcdf (-13) 169).continuous.sub (contDiff_gcdf (-13) 25).continuous).const_mul 25)).add
        (((contDiff_gcdf 91 1369).continuous.sub (contDiff_gcdf 91 1225).continuous).const_mul 1225)).continuousOn
    · intro x hx
      have hd : HasDerivAt D (w0 * (gpdf 0 10144 x - gpdf 0 10000 x) +
          25 * (gpdf (-13) 169 x - gpdf (-13) 25 x) +
          1225 * (gpdf 91 1369 x - gpdf 91 1225 x)) x :=
        ((((hasDerivAt_gcdf 0 10144 x).sub (hasDerivAt_gcdf 0 10000 x)).const_mul w0).add
          (((hasDerivAt_gcdf (-13) 169 x).sub (hasDerivAt_gcdf (-13) 25 x)).const_mul 25)).add
          (((hasDerivAt_gcdf 91 1369 x).sub (hasDerivAt_gcdf 91 1225 x)).const_mul 1225)
      rw [hd.deriv]
      exact hD1_neg x (interior_subset hx)
  -- Helper for gcdf difference sign outside [a, b]
  have hgcdf_lt : ∀ (μ : ℝ) (v₁ v₂ : ℝ≥0), v₁ ≠ 0 → (v₁ : ℝ) < (v₂ : ℝ) →
      ∀ x, μ < x → gcdf μ v₂ x < gcdf μ v₁ x := by
    intro μ v₁ v₂ hv₁ hlt x hx
    have hv₂ : v₂ ≠ 0 := NNReal.coe_ne_zero.mp (ne_of_gt (lt_trans (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)) hlt))
    rw [gcdf_scaling μ hv₂ x, gcdf_scaling μ hv₁ x]
    apply gcdf_strictMono 0 one_ne_zero
    have hs1 : 0 < √(v₁ : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁))
    have hs12 : √(v₁ : ℝ) < √(v₂ : ℝ) := Real.sqrt_lt_sqrt (NNReal.coe_nonneg _) hlt
    exact div_lt_div_of_pos_left (by linarith) hs1 hs12
  have hgcdf_gt : ∀ (μ : ℝ) (v₁ v₂ : ℝ≥0), v₁ ≠ 0 → (v₁ : ℝ) < (v₂ : ℝ) →
      ∀ x, x < μ → gcdf μ v₁ x < gcdf μ v₂ x := by
    intro μ v₁ v₂ hv₁ hlt x hx
    have hv₂ : v₂ ≠ 0 := NNReal.coe_ne_zero.mp (ne_of_gt (lt_trans (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)) hlt))
    rw [gcdf_scaling μ hv₂ x, gcdf_scaling μ hv₁ x]
    apply gcdf_strictMono 0 one_ne_zero
    have hs1 : 0 < √(v₁ : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁))
    have hs12 : √(v₁ : ℝ) < √(v₂ : ℝ) := Real.sqrt_lt_sqrt (NNReal.coe_nonneg _) hlt
    have hpos : (μ - x) / √(v₂ : ℝ) < (μ - x) / √(v₁ : ℝ) :=
      div_lt_div_of_pos_left (by linarith) hs1 hs12
    have h1 : (x - μ) / √(v₁ : ℝ) = -((μ - x) / √(v₁ : ℝ)) := by ring
    have h2 : (x - μ) / √(v₂ : ℝ) = -((μ - x) / √(v₂ : ℝ)) := by ring
    linarith
  obtain ⟨x₂, hx₂_in, hx₂_sole⟩ := exists_soleZero_Icc (g := D) (a := -13) (b := 91)
    (by norm_num)
    (((((contDiff_gcdf 0 10144).continuous.sub (contDiff_gcdf 0 10000).continuous).const_mul w0).add
      (((contDiff_gcdf (-13) 169).continuous.sub (contDiff_gcdf (-13) 25).continuous).const_mul 25)).add
      (((contDiff_gcdf 91 1369).continuous.sub (contDiff_gcdf 91 1225).continuous).const_mul 1225))
    (fun x hx => by
      dsimp only [D]
      have h0 := hgcdf_gt 0 10000 10144 (by norm_num) (by norm_num) x (by linarith)
      have h1 := hgcdf_gt (-13) 25 169 (by norm_num) (by norm_num) x hx
      have h2 := hgcdf_gt 91 1225 1369 (by norm_num) (by norm_num) x (by linarith)
      nlinarith)
    (fun x hx => by
      dsimp only [D]
      have h0 := hgcdf_lt 0 10000 10144 (by norm_num) (by norm_num) x (by linarith)
      have h1 := hgcdf_lt (-13) 25 169 (by norm_num) (by norm_num) x (by linarith)
      have h2 := hgcdf_lt 91 1225 1369 (by norm_num) (by norm_num) x hx
      nlinarith)
    hD_anti
  -- Show D 0 < 0, hence x₂ < 0
  have hD_0_neg : D 0 < 0 := by
    dsimp only [D]
    rw [gcdf_at_mean 0 (by norm_num), gcdf_at_mean 0 (by norm_num), sub_self, mul_zero, zero_add]
    rw [gcdf_scaling (-13) (by norm_num) 0, gcdf_scaling (-13) (by norm_num) 0,
      gcdf_scaling 91 (by norm_num) 0, gcdf_scaling 91 (by norm_num) 0]
    have hs169 : √((169 : ℝ≥0) : ℝ) = 13 := by
      simp only [NNReal.coe_ofNat]
      rw [show (169 : ℝ) = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs25 : √((25 : ℝ≥0) : ℝ) = 5 := by
      simp only [NNReal.coe_ofNat]
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs1369 : √((1369 : ℝ≥0) : ℝ) = 37 := by
      simp only [NNReal.coe_ofNat]
      rw [show (1369 : ℝ) = 37 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs1225 : √((1225 : ℝ≥0) : ℝ) = 35 := by
      simp only [NNReal.coe_ofNat]
      rw [show (1225 : ℝ) = 35 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs169, hs25, hs1369, hs1225]
    have hnorm1 : (0 - (-13 : ℝ)) / 13 = 1 := by norm_num
    have hnorm2 : (0 - (-13 : ℝ)) / 5 = 13 / 5 := by norm_num
    have hnorm3 : (0 - (91 : ℝ)) / 37 = -(91 / 37) := by norm_num
    have hnorm4 : (0 - (91 : ℝ)) / 35 = -(13 / 5) := by norm_num
    rw [hnorm1, hnorm2, hnorm3, hnorm4]
    rw [gcdf_sub 0 1 (13 / 5) 1, intervalIntegral.integral_symm 1 (13 / 5)]
    rw [gcdf_sub 0 1 (-(13 / 5)) (-(91 / 37))]
    -- Symmetry of standard normal density: ∫_{-b}^{-a} g = ∫_a^b g
    have hsym_int : ∫ t in (-(13 / 5 : ℝ))..(-(91 / 37 : ℝ)), gaussianPDFReal 0 1 t =
        ∫ t in (91 / 37 : ℝ)..(13 / 5 : ℝ), gaussianPDFReal 0 1 t := by
      have h := intervalIntegral.integral_comp_neg (f := gaussianPDFReal 0 1) (a := -(13 / 5 : ℝ)) (b := -(91 / 37 : ℝ))
      simp only [neg_neg] at h
      rw [← h]
      apply intervalIntegral.integral_congr
      intro t _
      unfold gaussianPDFReal; simp only [sub_zero, neg_sq]
    rw [hsym_int]
    -- Factor out (√(2π))⁻¹ from both integrals
    have hg01 : ∀ t : ℝ, gaussianPDFReal 0 1 t = (√(2 * π))⁻¹ * Real.exp (-t ^ 2 / 2) := by
      intro t; unfold gaussianPDFReal; simp only [sub_zero, NNReal.coe_one, mul_one]
    simp_rw [hg01, intervalIntegral.integral_const_mul]
    have hc_pos : 0 < (√(2 * π))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    -- Upper bound on ∫_{91/37}^{13/5} exp(-u²/2) du
    have hub : ∫ u in (91 / 37 : ℝ)..(13 / 5 : ℝ), Real.exp (-u ^ 2 / 2) ≤
        (37 / 91 : ℝ) * (Real.exp (-8281 / 2738) - Real.exp (-169 / 50)) := by
      have h := integral_exp_neg_half_sq_le (a := 91 / 37) (b := 13 / 5) (by norm_num) (by norm_num)
      convert h using 1; norm_num
    -- Lower bound on ∫_1^{13/5} exp(-u²/2) du split at 3/2
    have hlb : (2 / 3 : ℝ) * (Real.exp (-1 / 2) - Real.exp (-9 / 8)) +
        (5 / 13 : ℝ) * (Real.exp (-9 / 8) - Real.exp (-169 / 50)) ≤
        ∫ u in (1 : ℝ)..(13 / 5 : ℝ), Real.exp (-u ^ 2 / 2) := by
      have hsplit : (∫ u in (1 : ℝ)..(3 / 2 : ℝ), Real.exp (-u ^ 2 / 2)) +
          (∫ u in (3 / 2 : ℝ)..(13 / 5 : ℝ), Real.exp (-u ^ 2 / 2)) =
          ∫ u in (1 : ℝ)..(13 / 5 : ℝ), Real.exp (-u ^ 2 / 2) :=
        intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-u ^ 2 / 2))).intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-u ^ 2 / 2))).intervalIntegrable _ _)
      have h1 := integral_exp_neg_half_sq_ge (a := 1) (b := 3 / 2) (by norm_num) (by norm_num)
      have h2 := integral_exp_neg_half_sq_ge (a := 3 / 2) (b := 13 / 5) (by norm_num) (by norm_num)
      have h1' : (2 / 3 : ℝ) * (Real.exp (-1 / 2) - Real.exp (-9 / 8)) ≤
          ∫ u in (1 : ℝ)..(3 / 2 : ℝ), Real.exp (-u ^ 2 / 2) := by
        convert h1 using 1; norm_num
      have h2' : (5 / 13 : ℝ) * (Real.exp (-9 / 8) - Real.exp (-169 / 50)) ≤
          ∫ u in (3 / 2 : ℝ)..(13 / 5 : ℝ), Real.exp (-u ^ 2 / 2) := by
        convert h2 using 1; norm_num
      linarith
    have hkey := num_ineq_2
    nlinarith
  have hx₂_neg : x₂ < 0 := by
    by_contra h
    push Not at h
    have h0_in : (0 : ℝ) ∈ Icc (-13 : ℝ) 91 := by norm_num
    have hzero : D x₂ = 0 := (hx₂_sole x₂).mpr rfl
    rcases eq_or_lt_of_le h with rfl | hlt
    · linarith
    · have := hD_anti h0_in hx₂_in hlt
      linarith
  -- Apply hmain to obtain a contradiction
  have hres := hmain f 12 x₁ x₂ hσ hf_smooth hf_mono hconv hconc hconv_f hconv_f2 hsole0
    (by rw [hsf2_eq]; exact hx₁_sole) (by rw [hD_eq]; exact hx₂_sole)
  have hmin : min 0 x₁ = 0 := min_eq_left (le_of_lt hx₁_pos)
  linarith [hres.1]

end OMA.S_mo_453292_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453292.main) :=
  OMA.S_mo_453292_Proof.disproof_aux
