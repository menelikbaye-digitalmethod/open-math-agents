import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Dense cofactor cells from harmonic witness mass

The prime-bin estimates give a lower bound for the number of squarefree cofactors.
Harmonic averaging retains cofactors that support many witnesses. Grouping by
multiplicative interval and two residue classes costs a factor bounded by `Z`.
-/

-- The prime number theorem and prime-bin estimates below are from @carterleffen's
-- proof of Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.
section kitPNT

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace H3PrimeEstimates

noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))

theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring

theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp

  exact hm.comp z differentiableAt_id.neg

end analytic

noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith

section core

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith

  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)

  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring

  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring

  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith

end core

section newmanthm

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]

theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

section tauberian

theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this

  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith

  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith

end tauberian

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _

theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring


end pnt
end H3PrimeEstimates
end kitPNT
namespace H3Cofactors
open Filter Finset Real Topology
open scoped Classical

noncomputable def primeBin (R xi : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊(1+xi)*R⌋₊ \ Nat.primesLE ⌊R⌋₊

theorem mem_primeBin {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) (p : ℕ) :
    p ∈ primeBin R xi ↔ p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ (1+xi)*R := by
  have hb : 0 ≤ (1+xi)*R := by positivity
  constructor
  · intro hp
    obtain ⟨hpB,hpR⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hup,hprime⟩ := Nat.mem_primesLE.mp hpB
    refine ⟨hprime,?_,(Nat.le_floor_iff hb).mp hup⟩
    by_contra! hlow
    exact hpR (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hR).mpr hlow,hprime⟩)
  · rintro ⟨hprime,hlo,hhi⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hb).mpr hhi,hprime⟩,?_⟩
    intro hpR
    exact (not_le_of_gt hlo) ((Nat.le_floor_iff hR).mp (Nat.mem_primesLE.mp hpR).1)

theorem primeBin_log_sum {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) :
    (∑ p ∈ primeBin R xi,Real.log p) = Chebyshev.theta ((1+xi)*R)-Chebyshev.theta R := by
  have hsub : Nat.primesLE ⌊R⌋₊ ⊆ Nat.primesLE ⌊(1+xi)*R⌋₊ := by
    intro p hp
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by nlinarith)),hprime⟩
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
  simpa only [primeBin] using (Finset.sum_sdiff_eq_sub (f := fun p : ℕ => Real.log p) hsub)

theorem primeBin_log_sum_upper {R xi : ℝ} (hR : 2 ≤ R) (hxi : 0 ≤ xi) (hxi1 : xi ≤ 1) :
    (∑ p ∈ primeBin R xi,Real.log p) ≤ (primeBin R xi).card*(2*Real.log R) := by
  have hR0 : 0 < R := by linarith
  have hupper : (1+xi)*R ≤ R^2 := by nlinarith
  have hb0 : 0 < (1+xi)*R := by positivity
  have hlog : Real.log ((1+xi)*R) ≤ 2*Real.log R := by
    have h := Real.log_le_log hb0 hupper
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  calc
    _ ≤ ∑ _p ∈ primeBin R xi,2*Real.log R := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime,_,hhi⟩ := (mem_primeBin hR0.le hxi p).mp hp
      exact (Real.log_le_log (by exact_mod_cast hprime.pos) hhi).trans hlog
    _ = _ := by simp

noncomputable def binCount (w z xi : ℝ) : ℕ := ⌈Real.log (z/w)/Real.log (1+xi)⌉₊

noncomputable def logWidth (w z xi : ℝ) : ℝ := Real.log (z/w)/(binCount w z xi:ℝ)

noncomputable def effectiveWidth (w z xi : ℝ) : ℝ := Real.exp (logWidth w z xi)-1

theorem span_log_pos {w z : ℝ} (hw : 0 < w) (hwz : w < z) : 0 < Real.log (z/w) := by
  apply Real.log_pos
  exact (lt_div_iff₀ hw).mpr (by simpa only [one_mul] using hwz)

theorem binCount_pos {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi) :
    0 < binCount w z xi :=
  Nat.ceil_pos.mpr (div_pos (span_log_pos hw hwz) (Real.log_pos (by linarith)))

theorem logWidth_pos {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi) :
    0 < logWidth w z xi :=
  div_pos (span_log_pos hw hwz) (by exact_mod_cast binCount_pos hw hwz hxi)

theorem logWidth_le {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi) :
    logWidth w z xi ≤ Real.log (1+xi) := by
  have hlog : 0 < Real.log (1+xi) := Real.log_pos (by linarith)
  have hc := Nat.le_ceil (Real.log (z/w)/Real.log (1+xi))
  have hm := (div_le_iff₀ hlog).mp hc
  change Real.log (z/w) ≤ (binCount w z xi:ℝ)*Real.log (1+xi) at hm
  apply (div_le_iff₀ (by exact_mod_cast binCount_pos hw hwz hxi : (0:ℝ) < binCount w z xi)).mpr
  exact (by nlinarith : Real.log (z/w) ≤ Real.log (1+xi)*(binCount w z xi:ℝ))

theorem logWidth_ge_half {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi)
    (hspan : Real.log (1+xi) ≤ Real.log (z/w)) :
    Real.log (1+xi)/2 ≤ logWidth w z xi := by
  have hlog : 0 < Real.log (1+xi) := Real.log_pos (by linarith)
  have hc := Nat.ceil_lt_add_one (div_pos (span_log_pos hw hwz) hlog).le
  have hm := mul_lt_mul_of_pos_right hc hlog
  have he : (Real.log (z/w)/Real.log (1+xi)+1)*Real.log (1+xi) =
      Real.log (z/w)+Real.log (1+xi) := by field_simp [hlog.ne']
  rw [he] at hm
  apply (le_div_iff₀ (by exact_mod_cast binCount_pos hw hwz hxi : (0:ℝ) < binCount w z xi)).mpr
  change _ ≤ Real.log (z/w)
  change (binCount w z xi:ℝ)*Real.log (1+xi) < _ at hm
  nlinarith

theorem effectiveWidth_le {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi) :
    effectiveWidth w z xi ≤ xi := by
  have he := Real.exp_le_exp.mpr (logWidth_le hw hwz hxi)
  rw [Real.exp_log (by linarith : 0 < 1+xi)] at he
  exact sub_le_iff_le_add.mpr (by linarith)

theorem effectiveWidth_ge_quarter {w z xi : ℝ} (hw : 0 < w) (hwz : w < z)
    (hxi : 0 < xi) (hxi1 : xi ≤ 1) (hspan : Real.log (1+xi) ≤ Real.log (z/w)) :
    xi/4 ≤ effectiveWidth w z xi := by
  have hpos : 0 < 1+xi := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hpos
  have he : 1-(1+xi)⁻¹ = xi/(1+xi) := by field_simp [hpos.ne']; ring
  rw [he] at hl
  have hf : xi/2 ≤ xi/(1+xi) := div_le_div_of_nonneg_left hxi.le hpos (by linarith)
  have hwide := logWidth_ge_half hw hwz hxi hspan
  have hexp := Real.add_one_le_exp (logWidth w z xi)
  unfold effectiveWidth
  linarith

theorem uniform_bin_theta_error {η : ℝ} (hη : 0<η) :
    ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ ∀ t : ℝ,η ≤ t → t ≤ 1 →
      |Chebyshev.theta ((1+t)*R)-Chebyshev.theta R-t*R| ≤ t*R/2 := by
  have hl := (Metric.tendsto_atTop.mp H3PrimeEstimates.tendsto_theta_div) (η/8) (by positivity)
  obtain ⟨M,hM⟩ := hl
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (2:ℝ)] with R hm hR
  refine ⟨hR,?_⟩
  intro t ht ht1
  have hr : 0 < R := by linarith
  have ht0 := hη.le.trans ht
  have hge : R≤(1+t)*R := by nlinarith
  have hle : (1+t)*R≤2*R := by nlinarith
  have hbound (y : ℝ) (hy : R≤y) : |Chebyshev.theta y-y| ≤ η/8*y := by
    have h := (hM y (hm.trans hy)).le
    rw [Real.dist_eq] at h
    have hy0 := hr.trans_le hy
    rw [show Chebyshev.theta y/y-1=(Chebyshev.theta y-y)/y by field_simp] at h
    rw [abs_div,abs_of_pos hy0] at h
    simpa only [one_mul] using (div_le_iff₀ hy0).mp h
  have h := abs_sub (Chebyshev.theta ((1+t)*R) - (1+t)*R) (Chebyshev.theta R-R)
  rw [show Chebyshev.theta ((1+t)*R)-Chebyshev.theta R-t*R =
      (Chebyshev.theta ((1+t)*R)-(1+t)*R)-(Chebyshev.theta R-R) by ring]
  have hb := (hbound _ hge).trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have hlow := hbound _ le_rfl
  have hηR := mul_le_mul_of_nonneg_right ht hr.le
  linarith

theorem uniform_prime_bin_lower {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ ∀ θ : ℝ, η ≤ θ → θ ≤ 1 →
      θ * R / (4 * log R) ≤ (primeBin R θ).card := by
  filter_upwards [uniform_bin_theta_error hη] with R hR
  refine ⟨hR.1, ?_⟩
  intro θ hθ hθ1
  have hθ0 := hη.le.trans hθ
  have hR0 : 0 < R := by linarith only [hR.1]
  have hlog : 0 < log R := log_pos (by linarith only [hR.1])
  have he := hR.2 θ hθ hθ1
  rw [← primeBin_log_sum hR0.le hθ0] at he
  have hlow := (abs_le.mp he).1
  have hcount := primeBin_log_sum_upper hR.1 hθ0 hθ1
  apply (div_le_iff₀ (show 0 < 4 * log R by positivity)).mpr
  nlinarith only [hlow, hcount]

private noncomputable def cofactorSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ι → Finset ℕ) (m : ι → ℕ) : Finset ℕ :=
  (Fintype.piFinset fun b => (J b).powersetCard (m b)).image fun f => ∏ b, ∏ p ∈ f b, p

private lemma cofactor_geometry {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ι → Finset ℕ) (m : ι → ℕ)
    (lo hi : ι → ℝ) (hlo : ∀ b, 0 ≤ lo b) (hdisj : Pairwise fun b c => Disjoint (J b) (J c))
    (hmem : ∀ b p, p ∈ J b → p.Prime ∧ lo b ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi b) :
    (cofactorSet J m).card = ∏ b, (J b).card.choose (m b) ∧
      ∀ q ∈ cofactorSet J m, 0 < q ∧ Squarefree q ∧
        (∏ b, (lo b) ^ (m b)) ≤ (q : ℝ) ∧ (q : ℝ) ≤ ∏ b, (hi b) ^ (m b) := by
  let F := Fintype.piFinset fun b => (J b).powersetCard (m b)
  let U := fun f : ι → Finset ℕ => univ.biUnion f
  let g := fun f : ι → Finset ℕ => ∏ b, ∏ p ∈ f b, p
  have hfinfo {f} (hf : f ∈ F) (b : ι) : f b ⊆ J b ∧ (f b).card = m b :=
    mem_powersetCard.mp (Fintype.mem_piFinset.mp hf b)
  have hprime {f} (hf : f ∈ F) (p : ℕ) (hp : p ∈ U f) : p.Prime := by
    obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
    exact (hmem b p ((hfinfo hf b).1 hpb)).1
  have hprod {f} (hf : f ∈ F) : ∏ p ∈ U f, p = g f := by
    apply Finset.prod_biUnion
    intro b _ c _ hbc
    exact (hdisj hbc).mono (hfinfo hf b).1 (hfinfo hf c).1
  have hrecover {f} (hf : f ∈ F) (b : ι) : (g f).primeFactors ∩ J b = f b := by
    rw [← hprod hf, Nat.primeFactors_prod (hprime hf)]
    ext p
    constructor
    · intro hp
      obtain ⟨hu, hj⟩ := mem_inter.mp hp
      obtain ⟨c, _, hc⟩ := mem_biUnion.mp hu
      have hcb : c = b := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) ((hfinfo hf c).1 hc) hj
      simpa only [hcb] using hc
    · intro hp
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨b, mem_univ _, hp⟩, (hfinfo hf b).1 hp⟩
  have hinj : Set.InjOn g (F : Set (ι → Finset ℕ)) := by
    intro f hf f' hf' hff'
    funext b
    rw [← hrecover (mem_coe.mp hf) b, ← hrecover (mem_coe.mp hf') b, hff']
  constructor
  · change (F.image g).card = _
    rw [Finset.card_image_of_injOn hinj, Fintype.card_piFinset]
    simp only [Finset.card_powersetCard]
  · intro q hq
    obtain ⟨f, hf, rfl⟩ := (show q ∈ F.image g from hq) |> Finset.mem_image.mp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hprod hf]
      exact Finset.prod_pos fun p hp => (hprime hf p hp).pos
    · rw [← hprod hf]
      apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro p hp r hr hne
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime hf p hp) (hprime hf r hr)).mpr hne)
      · exact fun p hp => (hprime hf p hp).prime.squarefree
    · dsimp only [g]
      push_cast
      refine Finset.prod_le_prod (fun b _ => pow_nonneg (hlo b) _) fun b _ => ?_
      rw [← (hfinfo hf b).2, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hlo b) fun p hp => (hmem b p ((hfinfo hf b).1 hp)).2.1
    · dsimp only [g]
      push_cast
      refine Finset.prod_le_prod (fun b _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) fun b _ => ?_
      rw [← (hfinfo hf b).2, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => (hmem b p ((hfinfo hf b).1 hp)).2.2

private lemma exists_hit_function (a : ℕ → ℕ) :
    ∃ hit : ℕ → ℕ, ∀ q, Squarefree q →
      1 ≤ hit q ∧ hit q ≤ q ∧ ∀ p ∈ q.primeFactors, hit q ≡ a p [MOD p] := by
  have h (q : ℕ) (hq : Squarefree q) : ∃ t,
      1 ≤ t ∧ t ≤ q ∧ ∀ p ∈ q.primeFactors, t ≡ a p [MOD p] := by
    have hne (p : ℕ) (hp : p ∈ q.primeFactors) : id p ≠ 0 :=
      (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hcop : Set.Pairwise (q.primeFactors : Set ℕ) (fun p r => (id p).Coprime (id r)) := by
      intro p hp r hr hpr
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hr)).mpr hpr
    let t := Nat.chineseRemainderOfFinset a id q.primeFactors hne hcop
    have ht : (t : ℕ) < q := by
      simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hq] using
        Nat.chineseRemainderOfFinset_lt_prod a id hne hcop
    by_cases ht0 : (t : ℕ) = 0
    · refine ⟨q, Nat.pos_of_ne_zero hq.ne_zero, le_rfl, ?_⟩
      intro p hp
      have hz := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
      exact hz.trans (ht0 ▸ t.prop p hp)
    · exact ⟨t, Nat.pos_of_ne_zero ht0, ht.le, t.prop⟩
  choose get hget using h
  refine ⟨fun q => if hq : Squarefree q then get q hq else 1, ?_⟩
  intro q hq
  simpa only [dif_pos hq] using hget q hq

private lemma choose_bound {n k : ℕ} (h : 2 * k ≤ n) {A t : ℝ}
    (ht : 0 ≤ t) (hn : t ≤ (n : ℝ) / 2) (hk : (k : ℝ) ≤ A) :
    (t / A) ^ k ≤ (n.choose k : ℝ) := by
  have hn' : (n : ℝ) / 2 ≤ ((n + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one]
    have h' : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith
  have hkf : (k.factorial : ℝ) ≤ A ^ k := by
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
      _ ≤ A ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hk _
  calc (t / A) ^ k = t ^ k / A ^ k := div_pow _ _ _
    _ ≤ t ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_left (pow_nonneg ht _) (by exact_mod_cast Nat.factorial_pos k) hkf
    _ ≤ ((n + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := by
      gcongr
      exact hn.trans hn'
    _ ≤ (n.choose k : ℝ) := Nat.pow_le_choose k n

private lemma exists_geometric_slice {G r q : ℝ} (hG : 0 < G) (hr : 1 ≤ r)
    (hq : G ≤ q) {k : ℕ} (hq' : q ≤ G * r ^ k) :
    ∃ j : Fin (k + 1), q ≤ G * r ^ (j : ℕ) ∧ G * r ^ (j : ℕ) ≤ r * q := by
  induction k with
  | zero =>
    refine ⟨0, hq', ?_⟩
    simp only [Fin.val_zero, pow_zero, mul_one]
    exact hq.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (hG.le.trans hq))
  | succ k ih =>
    by_cases h : q ≤ G * r ^ k
    · obtain ⟨j, hj⟩ := ih h
      exact ⟨j.castSucc, hj⟩
    · refine ⟨Fin.last (k + 1), hq', ?_⟩
      change G * r ^ (k + 1) ≤ r * q
      rw [pow_succ, ← mul_assoc, mul_comm _ r]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (zero_le_one.trans hr)

private noncomputable def witnessRow (P U : Finset ℕ) (W : (ℕ × ℕ) → ℕ → Prop) (q : ℕ) :
    Finset (ℕ × ℕ) := (P ×ˢ U).filter fun v => W (v.1, q) v.2

private noncomputable def witnessTriples (P Q U : Finset ℕ) (W : (ℕ × ℕ) → ℕ → Prop) :
    Finset ((ℕ × ℕ) × ℕ) := ((P ×ˢ Q) ×ˢ U).filter fun t => W t.1 t.2

private lemma sum_witness_rows (P Q U : Finset ℕ) (W : (ℕ × ℕ) → ℕ → Prop)
    (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ t ∈ witnessTriples P Q U W, f t.1.1 t.1.2 t.2 =
      ∑ q ∈ Q, ∑ v ∈ witnessRow P U W q, f v.1 q v.2 := by
  simp only [witnessTriples, witnessRow]
  simp_rw [Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_comm

private lemma card_le_mul_reciprocal_sum (A : Finset ℕ) (D : ℝ)
    (h : ∀ a ∈ A, 0 < (a : ℝ) ∧ (a : ℝ) ≤ D) :
    (A.card : ℝ) ≤ D * ∑ a ∈ A, (a : ℝ)⁻¹ := by
  rw [Finset.mul_sum]
  calc (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun a ha => by
      rw [← div_eq_mul_inv, le_div_iff₀ (h a ha).1, one_mul]
      exact (h a ha).2

private lemma rich_cofactors {P Q U : Finset ℕ} {W : (ℕ × ℕ) → ℕ → Prop}
    {R V G S ratio σ : ℝ} (hR : 0 < R) (hV : 0 < V) (hG : 0 < G) (hS : 0 < S) (hσ : 0 < σ)
    (hP : ∀ p ∈ P, R ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * R)
    (hU : ∀ u ∈ U, V ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * V)
    (hQ : ∀ q ∈ Q, G ≤ (q : ℝ) ∧ (q : ℝ) ≤ S) (hratio : S ≤ ratio * G)
    (hP0 : 0 < P.card) (hU0 : 0 < U.card)
    (hW : σ * (∑ p ∈ P, (p : ℝ)⁻¹) * (∑ q ∈ Q, (q : ℝ)⁻¹) * (∑ u ∈ U, (u : ℝ)⁻¹) <
      ∑ t ∈ witnessTriples P Q U W, ((t.1.1 : ℝ) * t.1.2 * t.2)⁻¹) :
    let A := Q.filter fun q => (σ / 8) * ((P.card : ℝ) * (U.card : ℝ)) ≤
      ((witnessRow P U W q).card : ℝ)
    (σ / 8) * (Q.card : ℝ) < ratio * (A.card : ℝ) := by
  let N := (P.card : ℝ) * (U.card : ℝ)
  let d := σ / 8
  let sumQ := ∑ q ∈ Q, (q : ℝ)⁻¹
  let sumP := ∑ p ∈ P, (p : ℝ)⁻¹
  let sumU := ∑ u ∈ U, (u : ℝ)⁻¹
  let rich := fun q => d * N ≤ ((witnessRow P U W q).card : ℝ)
  let A := Q.filter rich
  change d * (Q.card : ℝ) < ratio * (A.card : ℝ)
  have hN : 0 < N := by
    dsimp only [N]
    exact mul_pos (by exact_mod_cast hP0) (by exact_mod_cast hU0)
  have hd : 0 < d := by dsimp [d]; positivity
  have hQsum : 0 ≤ sumQ := Finset.sum_nonneg fun q _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hPsum : 0 ≤ sumP := Finset.sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hUsum : 0 ≤ sumU := Finset.sum_nonneg fun u _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hPcount : (P.card : ℝ) ≤ (2 * R) * sumP :=
    card_le_mul_reciprocal_sum P _ fun p hp => ⟨hR.trans_le (hP p hp).1, (hP p hp).2⟩
  have hUcount : (U.card : ℝ) ≤ (2 * V) * sumU :=
    card_le_mul_reciprocal_sum U _ fun u hu => ⟨hV.trans_le (hU u hu).1, (hU u hu).2⟩
  have hQcount : (Q.card : ℝ) ≤ S * sumQ :=
    card_le_mul_reciprocal_sum Q _ fun q hq => ⟨hG.trans_le (hQ q hq).1, (hQ q hq).2⟩
  have hmass : (2 * d) * N * sumQ <
      ∑ q ∈ Q, ((witnessRow P U W q).card : ℝ) * (q : ℝ)⁻¹ := by
    calc (2 * d) * N * sumQ ≤ (2 * d) * (((2 * R) * sumP) * ((2 * V) * sumU)) * sumQ := by
          dsimp only [N]
          gcongr
      _ = (R * V) * (σ * sumP * sumQ * sumU) := by dsimp only [d]; ring
      _ < (R * V) * ∑ t ∈ witnessTriples P Q U W, ((t.1.1 : ℝ) * t.1.2 * t.2)⁻¹ :=
          mul_lt_mul_of_pos_left hW (mul_pos hR hV)
      _ = ∑ q ∈ Q, ∑ v ∈ witnessRow P U W q, (R * V) * ((v.1 : ℝ) * q * v.2)⁻¹ := by
          rw [sum_witness_rows P Q U W (fun p q u => ((p : ℝ) * q * u)⁻¹)]
          simp only [Finset.mul_sum]
      _ ≤ ∑ q ∈ Q, ∑ _v ∈ witnessRow P U W q, (q : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hp, hu⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hv).1
          have hpR := hP _ hp
          have huV := hU _ hu
          have hp0 := hR.trans_le hpR.1
          have hu0 := hV.trans_le huV.1
          have hq0 := hG.trans_le (hQ _ hq).1
          rw [← div_eq_mul_inv, div_le_iff₀ (mul_pos (mul_pos hp0 hq0) hu0)]
          have he : (q : ℝ)⁻¹ * ((v.1 : ℝ) * q * v.2) = (v.1 : ℝ) * (v.2 : ℝ) := by
            field_simp [hq0.ne']
          rw [he]
          exact mul_le_mul hpR.1 huV.1 hV.le hp0.le
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hsplit : (∑ q ∈ Q, ((witnessRow P U W q).card : ℝ) * (q : ℝ)⁻¹) ≤
      (d * N) * sumQ + N * ∑ q ∈ A, (q : ℝ)⁻¹ := by
    calc _ ≤ ∑ q ∈ Q, ((d * N) * (q : ℝ)⁻¹ + if rich q then N * (q : ℝ)⁻¹ else 0) := by
          refine Finset.sum_le_sum fun q _ => ?_
          have hq0 : 0 ≤ (q : ℝ)⁻¹ := by positivity
          by_cases hq : rich q
          · have hrow : ((witnessRow P U W q).card : ℝ) ≤ N := by
              dsimp only [N]
              rw [← Nat.cast_mul, ← Finset.card_product]
              exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
            simp only [hq, if_true]
            exact (mul_le_mul_of_nonneg_right hrow hq0).trans (le_add_of_nonneg_left (by positivity))
          · simp only [hq, if_false, add_zero]
            exact mul_le_mul_of_nonneg_right (le_of_not_ge hq) hq0
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.mul_sum]
  have hrich_mass : d * sumQ < ∑ q ∈ A, (q : ℝ)⁻¹ := by
    apply (mul_lt_mul_iff_right₀ hN).mp
    calc N * (d * sumQ) = (2 * d) * N * sumQ - (d * N) * sumQ := by ring
      _ < N * (∑ q ∈ A, (q : ℝ)⁻¹) := by linarith only [hmass, hsplit]
  have hAcount : G * (∑ q ∈ A, (q : ℝ)⁻¹) ≤ (A.card : ℝ) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _q ∈ A, (1 : ℝ) := Finset.sum_le_sum fun q hq => by
          have hq' := (hQ q (Finset.mem_of_mem_filter q hq)).1
          rw [← div_eq_mul_inv, div_le_iff₀ (hG.trans_le hq'), one_mul]
          exact hq'
      _ = _ := by simp
  have hratio0 : 0 ≤ ratio := nonneg_of_mul_nonneg_left (hS.le.trans hratio) hG
  calc d * (Q.card : ℝ) ≤ d * (S * sumQ) := mul_le_mul_of_nonneg_left hQcount hd.le
    _ = S * (d * sumQ) := by ring
    _ < S * (∑ q ∈ A, (q : ℝ)⁻¹) := mul_lt_mul_of_pos_left hrich_mass hS
    _ ≤ (ratio * G) * (∑ q ∈ A, (q : ℝ)⁻¹) := by gcongr
    _ = ratio * (G * (∑ q ∈ A, (q : ℝ)⁻¹)) := by ring
    _ ≤ ratio * (A.card : ℝ) := mul_le_mul_of_nonneg_left hAcount hratio0

private lemma largest_fiber {β : Type*} [Fintype β] [DecidableEq β] (hβ : Nonempty β)
    (A : Finset ℕ) (f : ℕ → β) :
    ∃ b : β, A.card ≤ Fintype.card β * (A.filter fun q => f q = b).card := by
  obtain ⟨b0⟩ := hβ
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image (univ : Finset β)
    (fun b => (A.filter fun q => f q = b).card) ⟨b0, mem_univ _⟩
  refine ⟨b, ?_⟩
  calc A.card = ∑ t : β, (A.filter fun q => f q = t).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    _ ≤ ∑ _t : β, (A.filter fun q => f q = b).card := Finset.sum_le_sum hb
    _ = _ := by simp

private lemma eventually_log_four (K : ℝ) (hK : 0 < K) :
    ∀ᶠ L : ℝ in atTop, K * (log L) ^ 4 ≤ L := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (s := 1) one_pos).bound
    (inv_pos.mpr hK)
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with L h hL
  have hl := log_nonneg hL.le
  have h' : (log L) ^ 4 ≤ K⁻¹ * L := by
    simpa only [Real.rpow_ofNat, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl 4), abs_of_pos (zero_lt_one.trans hL)] using h
  calc K * (log L) ^ 4 ≤ K * (K⁻¹ * L) := mul_le_mul_of_nonneg_left h' hK.le
    _ = L := by rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]

private lemma primorial_bound {w : ℝ} (hw : 0 ≤ w) :
    let M0 := ∏ p ∈ Nat.primesLE ⌊w⌋₊, p
    0 < M0 ∧ (M0 : ℝ) ≤ exp (2 * w) := by
  intro M0
  have hp (p : ℕ) (hp : p ∈ Nat.primesLE ⌊w⌋₊) : 0 < p := (Nat.mem_primesLE.mp hp).2.pos
  refine ⟨Finset.prod_pos hp, ?_⟩
  have he : exp (Chebyshev.theta w) = (M0 : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE, exp_sum]
    dsimp only [M0]
    push_cast
    exact Finset.prod_congr rfl fun p h => exp_log (by exact_mod_cast hp p h)
  rw [← he]
  apply exp_le_exp.mpr
  refine (Chebyshev.theta_le_log4_mul_x hw).trans (mul_le_mul_of_nonneg_right ?_ hw)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hl ⊢
  linarith only [hl]

private lemma card_from_prime_count {c R n : ℝ} (hc : 0 < c) (hR : 1 < R)
    (hn : c * R / log R ≤ n) : c / 2 * √R ≤ n := by
  have hR0 := zero_lt_one.trans hR
  have hlog : log R ≤ 2 * √R := by
    have hl := log_le_rpow_div hR0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at hl
    linarith only [hl]
  refine le_trans ?_ hn
  rw [le_div_iff₀ (log_pos hR)]
  calc (c / 2 * √R) * log R ≤ (c / 2 * √R) * (2 * √R) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = c * R := by rw [show c / 2 * √R * (2 * √R) = c * (√R * √R) by ring, mul_self_sqrt hR0.le]

private lemma count_add_one_le {C L : ℝ} {k : ℕ} (hC : 0 ≤ C) (hℓ : 1 ≤ log L)
    (hpoly : (8 * C + 4) * (log L) ^ 4 ≤ L) (hk : (k : ℝ) ≤ C * log L) :
    ((k + 1 : ℕ) : ℝ) ≤ L := by
  calc ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    _ ≤ C * log L + log L := add_le_add hk hℓ
    _ = (C + 1) * log L := by ring
    _ ≤ (8 * C + 4) * (log L) ^ 4 := by
      apply mul_le_mul (by linarith only [hC]) _ (by linarith only [hℓ]) (by positivity)
      simpa only [pow_one] using pow_le_pow_right₀ hℓ (by norm_num : (1 : ℕ) ≤ 4)
    _ ≤ L := hpoly

private lemma cell_budget {C σ L w : ℝ} {M0 k : ℕ} (hC : 0 ≤ C) (hL : 2 ≤ L)
    (hℓ : 8 ≤ log L) (hpoly : (8 * C + 4) * (log L) ^ 4 ≤ L) (hσL : 8 / σ ≤ L)
    (hk : (k : ℝ) ≤ C * log L) (hw : w = L / (log L) ^ 2) (hM0 : (M0 : ℝ) ≤ exp (2 * w)) :
    (8 / σ) * L ^ (3 * k) * (2 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (M0 : ℝ) ^ 2 ≤ exp (L / log L) := by
  let ℓ := log L
  have hL0 : 0 < L := by linarith only [hL]
  have hℓ1 : 1 ≤ ℓ := by dsimp only [ℓ]; linarith only [hℓ]
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ1
  have hk1 := count_add_one_le hC hℓ1 hpoly hk
  have hpoly' : (4 * (k : ℝ) + 2) * ℓ ≤ L / (2 * ℓ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc (4 * (k : ℝ) + 2) * ℓ * (2 * ℓ) = (8 * (k : ℝ) + 4) * ℓ ^ 2 := by ring
      _ ≤ (8 * (C * ℓ) + 4 * ℓ) * ℓ ^ 2 := by
        gcongr
        linarith only [hℓ1]
      _ = (8 * C + 4) * ℓ ^ 3 := by ring
      _ ≤ (8 * C + 4) * ℓ ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hℓ1 (by norm_num)) (by positivity)
      _ ≤ L := hpoly
  have hpoly_exp : L ^ (4 * k + 2) ≤ exp (L / (2 * ℓ)) := by
    calc L ^ (4 * k + 2) = exp (((4 * k + 2 : ℕ) : ℝ) * ℓ) := by rw [exp_nat_mul, exp_log hL0]
      _ ≤ _ := exp_le_exp.mpr (by push_cast; exact hpoly')
  have hprim_exp : (M0 : ℝ) ^ 2 ≤ exp (L / (2 * ℓ)) := by
    calc (M0 : ℝ) ^ 2 ≤ exp (2 * w) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM0 _
      _ = exp (4 * w) := by rw [← exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := by
        apply exp_le_exp.mpr
        rw [hw, show 4 * (L / (log L) ^ 2) = L / (ℓ ^ 2 / 4) by dsimp only [ℓ]; ring]
        apply div_le_div_of_nonneg_left hL0.le (by positivity)
        nlinarith only [mul_nonneg hℓ0.le (sub_nonneg.mpr hℓ : 0 ≤ ℓ - 8)]
  have hpow : L * L ^ (3 * k) * L ^ k * L = L ^ (4 * k + 2) := by
    calc L * L ^ (3 * k) * L ^ k * L = L ^ (3 * k) * L ^ k * L ^ 2 := by ring
      _ = L ^ (3 * k + k + 2) := by rw [pow_add, pow_add]
      _ = _ := by congr 1; omega
  calc (8 / σ) * L ^ (3 * k) * (2 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (M0 : ℝ) ^ 2
      ≤ L * L ^ (3 * k) * L ^ k * L * (M0 : ℝ) ^ 2 := by gcongr
    _ = L ^ (4 * k + 2) * (M0 : ℝ) ^ 2 := by rw [hpow]
    _ ≤ exp (L / (2 * ℓ)) * exp (L / (2 * ℓ)) := by gcongr
    _ = exp (L / log L) := by rw [← exp_add]; congr 1; dsimp only [ℓ]; ring

end H3Cofactors

open H3Cofactors Filter Finset Real
open scoped Classical

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro C1 σ α x hC1 hσ _hα hx hx1
  let c : ℝ := x / 16
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (uniform_prime_bin_lower (η := x / 4) (by positivity))
  let K := max 4 T + (4 * C1 / c) ^ 2 + (8 * C1 + 4)
  have hK0 : 0 < K := by
    dsimp only [K]
    linarith only [le_max_left (4 : ℝ) T, sq_nonneg (4 * C1 / c), hC1]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 8,
    tendsto_log_atTop.eventually (eventually_log_four K hK0),
    tendsto_log_atTop.eventually_ge_atTop (max 2 (8 / σ)),
    (tendsto_log_atTop.const_mul_atTop hc).eventually_ge_atTop 4] with z hz hℓ8 hKscale hLlarge hcL
  dsimp only
  set L := log z
  set ℓ := log L
  change 8 ≤ ℓ at hℓ8
  set w := L / ℓ ^ 2
  set B := L / log w
  set Z := exp (L / ℓ)
  set M0 := ∏ p ∈ Nat.primesLE ⌊w⌋₊, p
  set M := ⌈log (z / w) / log (1 + x)⌉₊
  set δl := log (z / w) / (M : ℝ)
  set J := fun b : Fin M => (Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊) \
    (Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊)
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hLlarge
  have hσL : 8 / σ ≤ L := (le_max_right _ _).trans hLlarge
  have hL0 : 0 < L := by linarith only [hL2]
  have hℓ1 : 1 ≤ ℓ := by linarith only [hℓ8]
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ1
  have hℓsq : 1 ≤ ℓ ^ 2 := by nlinarith only [hℓ1]
  have hscale : K * ℓ ^ 2 ≤ w := by
    apply (le_div_iff₀ (sq_pos_of_pos hℓ0)).mpr
    calc (K * ℓ ^ 2) * ℓ ^ 2 = K * ℓ ^ 4 := by ring
      _ ≤ L := hKscale
  have hwlarge : max 4 T ≤ w := by
    have hK : max 4 T ≤ K := by
      dsimp only [K]
      linarith only [sq_nonneg (4 * C1 / c), hC1]
    exact hK.trans ((le_mul_of_one_le_right hK0.le hℓsq).trans hscale)
  have hw4 : 4 ≤ w := (le_max_left _ _).trans hwlarge
  have hw0 : 0 < w := by linarith only [hw4]
  have hwL : w ≤ L := div_le_self hL0.le hℓsq
  have hpoly : (8 * C1 + 4) * ℓ ^ 4 ≤ L := by
    have hle : 8 * C1 + 4 ≤ K := by
      dsimp only [K]
      linarith only [le_max_left (4 : ℝ) T, sq_nonneg (4 * C1 / c)]
    exact (mul_le_mul_of_nonneg_right hle (pow_nonneg hℓ0.le 4)).trans hKscale
  have hsqrt : (4 * C1 / c) * ℓ ≤ √w := by
    have hle : (4 * C1 / c) ^ 2 ≤ K := by
      dsimp only [K]
      linarith only [le_max_left (4 : ℝ) T, hC1]
    have hsq : ((4 * C1 / c) * ℓ) ^ 2 ≤ w := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ℓ)).trans hscale
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ (4 * C1 / c) * ℓ)] using sqrt_le_sqrt hsq
  have hLz : L ≤ z / 2 := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < z / 2)
    rw [log_div hz0.ne' (by norm_num)] at h
    have h2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h, h2]
  have hspan_mul : (1 + x) * w ≤ z := by
    calc (1 + x) * w ≤ 2 * w := mul_le_mul_of_nonneg_right (by linarith only [hx1]) hw0.le
      _ ≤ 2 * L := by gcongr
      _ ≤ z := by linarith only [hLz]
  have hwz : w < z := by
    have hm := mul_pos hx hw0
    exact (by nlinarith only [hm] : w < (1 + x) * w).trans_le hspan_mul
  have hspan : log (1 + x) ≤ log (z / w) :=
    log_le_log (by linarith only [hx]) ((le_div_iff₀ hw0).mpr hspan_mul)
  have hM : 0 < M := binCount_pos hw0 hwz hx
  have hδl : 0 < δl := logWidth_pos hw0 hwz hx
  let θ := exp δl - 1
  have hθ0 : x / 4 ≤ θ := effectiveWidth_ge_quarter hw0 hwz hx hx1 hspan
  have hθx : θ ≤ x := effectiveWidth_le hw0 hwz hx
  have hθnn : 0 ≤ θ := (by positivity : 0 ≤ x / 4).trans hθ0
  have hexp : exp δl ≤ 1 + x := by dsimp only [θ] at hθx; linarith only [hθx]
  have hlogw1 : 1 ≤ log w := by
    have he : exp 1 ≤ w := by linarith only [hw4, exp_one_lt_d9]
    simpa only [log_exp] using log_le_log (exp_pos 1) he
  have hlogB : log B ≤ ℓ :=
    log_le_log (div_pos hL0 (zero_lt_one.trans_le hlogw1)) (div_le_self hL0.le hlogw1)
  obtain ⟨hM0, hM0_bound⟩ := primorial_bound hw0.le
  let edge := fun n : ℕ => w * exp ((n : ℝ) * δl)
  let lo := fun b : Fin M => edge b.1
  let hi := fun b : Fin M => edge (b.1 + 1)
  have hmono : Monotone edge := by
    intro n n' hnn'
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hnn') hδl.le)) hw0.le
  have hwlo (b : Fin M) : w ≤ lo b := by
    simpa only [edge, Nat.cast_zero, zero_mul, exp_zero, mul_one] using hmono (Nat.zero_le b.1)
  have hlo0 (b : Fin M) : 0 < lo b := hw0.trans_le (hwlo b)
  have hlohi (b : Fin M) : lo b ≤ hi b := hmono (Nat.le_succ b.1)
  have hhi0 (b : Fin M) : 0 < hi b := (hlo0 b).trans_le (hlohi b)
  have hHiLo (b : Fin M) : hi b = exp δl * lo b := by
    dsimp only [hi, lo, edge]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, exp_add]
    ring
  have hhi2 (b : Fin M) : hi b ≤ 2 * lo b := by
    rw [hHiLo]
    exact mul_le_mul_of_nonneg_right (by linarith only [hexp, hx1]) (hlo0 b).le
  have hhiZ (b : Fin M) : hi b ≤ z := by
    have hMreal : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have he : (M : ℝ) * δl = log (z / w) := by dsimp only [δl]; field_simp [hMreal]
    calc hi b ≤ edge M := hmono b.2
      _ = z := by
        dsimp only [edge]
        rw [he, exp_log (div_pos hz0 hw0)]
        field_simp [hw0.ne']
  have hupper (b : Fin M) : (1 + θ) * lo b = hi b := by
    rw [hHiLo]
    dsimp only [θ]
    ring
  have hJ (b : Fin M) : J b = primeBin (lo b) θ := by rw [primeBin, hupper]
  have hJmem (b : Fin M) (p : ℕ) (hp : p ∈ J b) :
      p.Prime ∧ lo b < (p : ℝ) ∧ (p : ℝ) ≤ hi b := by
    rw [hJ] at hp
    obtain ⟨hp', hlo, hhi⟩ := (mem_primeBin (hlo0 b).le hθnn p).mp hp
    exact ⟨hp', hlo, hhi.trans_eq (hupper b)⟩
  have hJdisj : Pairwise fun b b' : Fin M => Disjoint (J b) (J b') := by
    intro b b' hbb'
    rw [Finset.disjoint_left]
    intro p hp hp'
    have hb := hJmem b p hp
    have hb' := hJmem b' p hp'
    rcases lt_or_gt_of_ne (show b.1 ≠ b'.1 from fun he => hbb' (Fin.ext he)) with h | h
    · exact (not_lt_of_ge (hb.2.2.trans (hmono h))) hb'.2.1
    · exact (not_lt_of_ge (hb'.2.2.trans (hmono h))) hb.2.1
  have hbin (b : Fin M) : c * lo b / log (lo b) ≤ ((J b).card : ℝ) := by
    have h := (hT (lo b) ((le_max_right _ _).trans (hwlarge.trans (hwlo b)))).2 θ
      hθ0 (hθx.trans hx1)
    rw [← hJ] at h
    have hl : 0 < log (lo b) := log_pos (by linarith only [hw4, hwlo b])
    calc c * lo b / log (lo b) = (x / 4) * lo b / (4 * log (lo b)) := by dsimp only [c]; ring
      _ ≤ θ * lo b / (4 * log (lo b)) := by gcongr
      _ ≤ _ := h
  have hbin_pos (b : Fin M) : 0 < (J b).card := by
    have h : 0 < c * lo b / log (lo b) :=
      div_pos (mul_pos hc (hlo0 b)) (log_pos (by linarith only [hw4, hwlo b]))
    exact_mod_cast h.trans_le (hbin b)
  have hbin_rel (b : Fin M) : hi b / L ^ 2 ≤ ((J b).card : ℝ) / 2 := by
    have hcoef : 2 / L ≤ c / 2 := (div_le_iff₀ hL0).mpr (by nlinarith only [hcL])
    have hl : 0 < log (lo b) := log_pos (by linarith only [hw4, hwlo b])
    have hlL : log (lo b) ≤ L := log_le_log (hlo0 b) ((hlohi b).trans (hhiZ b))
    calc hi b / L ^ 2 ≤ (2 * lo b) / L ^ 2 := by gcongr; exact hhi2 b
      _ = (2 / L) * (lo b / L) := by ring
      _ ≤ (c / 2) * (lo b / L) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (c * lo b / L) / 2 := by ring
      _ ≤ (c * lo b / log (lo b)) / 2 := by gcongr
      _ ≤ _ := by gcongr; exact hbin b
  intro m i j a W hm _hR hW
  let Q := cofactorSet J m
  set S := ∏ b : Fin M, (hi b) ^ (m b)
  let G := ∏ b : Fin M, (lo b) ^ (m b)
  let k := ∑ b, m b
  have hk : (k : ℝ) ≤ C1 * ℓ := hm.trans (mul_le_mul_of_nonneg_left hlogB hC1)
  have hmb (b : Fin M) : (m b : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.single_le_sum (f := m) (fun b _ => Nat.zero_le (m b)) (mem_univ b))
  have hkL : (k : ℝ) ≤ L := by
    have h := count_add_one_le hC1 hℓ1 hpoly hk
    push_cast at h
    linarith only [h]
  have hcap (b : Fin M) : 2 * m b ≤ (J b).card := by
    have hroot : (4 * C1 / c) * ℓ ≤ √(lo b) := hsqrt.trans (sqrt_le_sqrt (hwlo b))
    have hcroot := mul_le_mul_of_nonneg_left hroot (show 0 ≤ c / 2 by positivity)
    have he : (c / 2) * (4 * C1 / c * ℓ) = 2 * C1 * ℓ := by field_simp [hc.ne']; ring
    rw [he] at hcroot
    have hb := card_from_prime_count hc (by linarith only [hw4, hwlo b]) (hbin b)
    have h : (2 : ℝ) * (m b : ℝ) ≤ ((J b).card : ℝ) := calc
      _ ≤ 2 * (C1 * ℓ) := mul_le_mul_of_nonneg_left ((hmb b).trans hk) (by norm_num)
      _ ≤ _ := by rw [← mul_assoc]; exact hcroot.trans hb
    exact_mod_cast h
  have hG : 0 < G := Finset.prod_pos fun b _ => pow_pos (hlo0 b) _
  have hS : 0 < S := Finset.prod_pos fun b _ => pow_pos (hhi0 b) _
  obtain ⟨hQcard, hqinfo⟩ := cofactor_geometry J m lo hi (fun b => (hlo0 b).le) hJdisj
    (fun b p hp => let h := hJmem b p hp; ⟨h.1, h.2.1.le, h.2.2⟩)
  have hSe : S = (exp δl) ^ k * G := by
    change (∏ b : Fin M, (hi b) ^ (m b)) = _
    simp only [hHiLo, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, k, G]
  have hSr : S ≤ G * (1 + x) ^ k := by
    rw [hSe, mul_comm G]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le hexp _) hG.le
  have hS2 : S ≤ (2 : ℝ) ^ k * G := by
    rw [hSe]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exp_pos _).le (by linarith only [hexp, hx1]) _) hG.le
  have hQlarge : S ≤ (Q.card : ℝ) * L ^ (3 * k) := by
    apply (div_le_iff₀ (pow_pos hL0 _)).mp
    have he : (∏ b : Fin M, (hi b / L ^ 3) ^ (m b)) = S / L ^ (3 * k) := by
      simp_rw [div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul]
    rw [← he, hQcard, Nat.cast_prod]
    refine Finset.prod_le_prod (fun b _ => by positivity) fun b _ => ?_
    calc (hi b / L ^ 3) ^ (m b) = ((hi b / L ^ 2) / L) ^ (m b) := by
          rw [div_div, ← pow_succ]
      _ ≤ _ := choose_bound (hcap b) (by positivity) (hbin_rel b) ((hmb b).trans hkL)
  let A := Q.filter fun q => (σ / 8) * (((J i).card : ℝ) * ((J j).card : ℝ)) ≤
    ((witnessRow (J i) (J j) W q).card : ℝ)
  have hA : (σ / 8) * (Q.card : ℝ) < (2 : ℝ) ^ k * (A.card : ℝ) :=
    rich_cofactors (P := J i) (Q := Q) (U := J j) (W := W) (hlo0 i) (hlo0 j) hG hS hσ
      (fun p hp => let h := hJmem i p hp; ⟨h.2.1.le, h.2.2.trans (hhi2 i)⟩)
      (fun u hu => let h := hJmem j u hu; ⟨h.2.1.le, h.2.2.trans (hhi2 j)⟩)
      (fun q hq => (hqinfo q hq).2.2) hS2 (hbin_pos i) (hbin_pos j) hW
  have hQA : (Q.card : ℝ) ≤ (8 / σ) * (2 : ℝ) ^ k * (A.card : ℝ) := by
    calc (Q.card : ℝ) ≤ ((2 : ℝ) ^ k * (A.card : ℝ)) / (σ / 8) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith only [hA])
      _ = _ := by field_simp [hσ.ne']
  obtain ⟨hit, hhit⟩ := exists_hit_function a
  have hslice (q : ℕ) (hq : q ∈ Q) : ∃ t : Fin (k + 1),
      (q : ℝ) ≤ G * (1 + x) ^ (t : ℕ) ∧ G * (1 + x) ^ (t : ℕ) ≤ (1 + x) * (q : ℝ) :=
    exists_geometric_slice hG (by linarith only [hx]) (hqinfo q hq).2.2.1
      ((hqinfo q hq).2.2.2.trans hSr)
  choose slice hslice using hslice
  let cellKey (q : ℕ) : Fin (k + 1) × Fin M0 × Fin M0 :=
    (if hq : q ∈ Q then slice q hq else 0,
      ⟨q % M0, Nat.mod_lt _ hM0⟩, ⟨hit q % M0, Nat.mod_lt _ hM0⟩)
  have hkeys : Nonempty (Fin (k + 1) × Fin M0 × Fin M0) := ⟨(0, ⟨0, hM0⟩, ⟨0, hM0⟩)⟩
  obtain ⟨key, hfiber⟩ := largest_fiber hkeys A cellKey
  let C := A.filter fun q => cellKey q = key
  have hcard_keys : Fintype.card (Fin (k + 1) × Fin M0 × Fin M0) = (k + 1) * M0 ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, pow_two]
  have hAC : (A.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (M0 : ℝ) ^ 2 * (C.card : ℝ) := by
    rw [hcard_keys] at hfiber
    exact_mod_cast hfiber
  have hcost : (8 / σ) * L ^ (3 * k) * (2 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (M0 : ℝ) ^ 2 ≤ Z :=
    cell_budget hC1 hL2 hℓ8 hpoly hσL hk rfl hM0_bound
  have hCS : S ≤ Z * (C.card : ℝ) := by
    calc S ≤ (Q.card : ℝ) * L ^ (3 * k) := hQlarge
      _ ≤ ((8 / σ) * (2 : ℝ) ^ k * (A.card : ℝ)) * L ^ (3 * k) := by gcongr
      _ ≤ ((8 / σ) * (2 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * (M0 : ℝ) ^ 2 * (C.card : ℝ))) *
          L ^ (3 * k) := by gcongr
      _ = ((8 / σ) * L ^ (3 * k) * (2 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (M0 : ℝ) ^ 2) *
          (C.card : ℝ) := by ring
      _ ≤ _ := by gcongr
  have hCcard : S / Z ≤ (C.card : ℝ) :=
    (div_le_iff₀ (exp_pos _)).mpr (by simpa only [mul_comm] using hCS)
  have hCpos : 0 < (C.card : ℝ) := (div_pos hS (exp_pos _)).trans_le hCcard
  obtain ⟨q0, hq0⟩ := Finset.card_pos.mp (show 0 < C.card by exact_mod_cast hCpos)
  have hCA : C ⊆ A := Finset.filter_subset _ _
  have hCQ : C ⊆ Q := hCA.trans (Finset.filter_subset _ _)
  let Qplus := G * (1 + x) ^ (key.1 : ℕ)
  refine ⟨C, q0, Qplus, hit, hCQ, hq0, hCcard, ?_, ?_⟩
  · change _ ≤ ((witnessTriples (J i) C (J j) W).card : ℝ)
    have hswap : ((witnessTriples (J i) C (J j) W).card : ℝ) =
        ∑ q ∈ C, ((witnessRow (J i) (J j) W q).card : ℝ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
        sum_witness_rows (J i) C (J j) W (fun _ _ _ => (1 : ℝ))
    rw [hswap, Finset.card_product, Nat.cast_mul]
    calc (σ / 16) * ((((J i).card : ℝ) * (C.card : ℝ)) * ((J j).card : ℝ)) =
        ∑ _q ∈ C, (σ / 16) * (((J i).card : ℝ) * ((J j).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hrow := (Finset.mem_filter.mp (hCA hq)).2
        exact (mul_le_mul_of_nonneg_right (by linarith only [hσ]) (by positivity)).trans hrow
  · intro q hq
    have hqQ := hCQ hq
    obtain ⟨hpos, hsq, _, _⟩ := hqinfo q hqQ
    obtain ⟨hhit1, hhitq, hmod⟩ := hhit q hsq
    have hkey (n : ℕ) (hn : n ∈ C) : cellKey n = key := (Finset.mem_filter.mp hn).2
    have hsame : cellKey q = cellKey q0 := (hkey q hq).trans (hkey q0 hq0).symm
    have hslice_eq : slice q hqQ = key.1 := by
      simpa only [cellKey, dif_pos hqQ] using congrArg Prod.fst (hkey q hq)
    have hq_slice := hslice q hqQ
    rw [hslice_eq] at hq_slice
    refine ⟨hpos, hsq, hq_slice.1, hq_slice.2, hhit1, hhitq, hmod, ?_, ?_⟩
    · exact congrArg (fun t => (t.2.1 : ℕ)) hsame
    · exact congrArg (fun t => (t.2.2 : ℕ)) hsame
