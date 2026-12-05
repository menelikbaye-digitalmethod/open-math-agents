import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Fixed-width prime bins, rational reconstruction, and polynomial interpolation.

The prime number theorem, fixed-width prime-bin estimates, and rational cross-determinant
identities are reused from
`Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1`,
credited to @carterleffen.
-/

section PrimeNumberTheorem

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace Erdos687PrimeBinPNT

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
end Erdos687PrimeBinPNT
end PrimeNumberTheorem

namespace Erdos687PrimeBin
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

theorem primeBin_log_sum_lower {R xi : ℝ} (hR : 0 < R) (hxi : 0 ≤ xi) :
    (primeBin R xi).card*Real.log R ≤ ∑ p ∈ primeBin R xi,Real.log p := by
  calc
    _ = ∑ _p ∈ primeBin R xi,Real.log R := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.log_le_log hR ((mem_primeBin hR.le hxi p).mp hp).2.1.le

theorem uniform_bin_theta_error {η : ℝ} (hη : 0<η) :
    ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ ∀ t : ℝ,η ≤ t → t ≤ 1 →
      |Chebyshev.theta ((1+t)*R)-Chebyshev.theta R-t*R| ≤ t*R/2 := by
  have hl := (Metric.tendsto_atTop.mp Erdos687PrimeBinPNT.tendsto_theta_div) (η/8) (by positivity)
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

theorem uniform_prime_bin_count {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ R : ℝ in atTop,2 ≤ R ∧ ∀ xi : ℝ,eta ≤ xi → xi ≤ 1 →
      xi*R/(4*Real.log R) ≤ (primeBin R xi).card ∧
      (primeBin R xi).card ≤ 2*xi*R/Real.log R := by
  filter_upwards [uniform_bin_theta_error heta] with R hR
  refine ⟨hR.1,?_⟩
  intro xi hxi hxi1
  have hxi0 := heta.le.trans hxi
  have hR0 : 0 < R := by linarith [hR.1]
  have hlog : 0 < Real.log R := Real.log_pos (by linarith [hR.1])
  have he := hR.2 xi hxi hxi1
  rw [← primeBin_log_sum hR0.le hxi0] at he
  have hlow := (abs_le.mp he).1
  have hhigh := (abs_le.mp he).2
  have hcountupper := primeBin_log_sum_upper hR.1 hxi0 hxi1
  have hcountlower := primeBin_log_sum_lower hR0 hxi0
  constructor
  · apply (div_le_iff₀ (show 0 < 4*Real.log R by positivity)).mpr
    nlinarith only [hlow,hcountupper]
  · apply (le_div_iff₀ hlog).mpr
    have hprod := mul_nonneg hxi0 hR0.le
    nlinarith only [hhigh,hcountlower,hprod]


private lemma prime_divisor_count {z α C : ℝ} (hz : 1 < z) (hα : 0 < α)
    (P : Finset ℕ) {n : ℕ} (hn : 0 < n)
    (hP : ∀ p ∈ P, p.Prime ∧ z ^ α ≤ (p : ℝ) ∧ p ∣ n)
    (hheight : (n : ℝ) ≤ z ^ C) : (P.card : ℝ) ≤ C / α := by
  have hdvd : (∏ p ∈ P, p) ∣ n :=
    Finset.prod_primes_dvd n (fun p hp => (hP p hp).1.prime) (fun p hp => (hP p hp).2.2)
  have he : z ^ (α * (P.card : ℝ)) ≤ z ^ C := calc
    _ = ∏ _p ∈ P, z ^ α := by rw [Finset.prod_const, Real.rpow_mul_natCast (by positivity)]
    _ ≤ ∏ p ∈ P, (p : ℝ) :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => (hP p hp).2.1)
    _ = ((∏ p ∈ P, p : ℕ) : ℝ) := by simp
    _ ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd hn hdvd
    _ ≤ _ := hheight
  exact (le_div_iff₀ hα).mpr (by simpa only [mul_comm] using (Real.rpow_le_rpow_left_iff hz).mp he)

/-- The second moment of the incidence counts is bounded by the diagonal and pair overlaps. -/
private lemma incidence_sq_le {ι ν : Type*} (I : Finset ι) (V : Finset ν)
    (hits : ι → ν → Prop) [∀ i v, Decidable (hits i v)] {A B : ℝ} (hB : 0 ≤ B)
    (hdiag : ∀ v ∈ V, ((I.filter (fun i => hits i v)).card : ℝ) ≤ A)
    (hoff : ∀ v ∈ V, ∀ w ∈ V, v ≠ w →
      ((I.filter fun i => hits i v ∧ hits i w).card : ℝ) ≤ B) :
    (∑ i ∈ I, ((V.filter (hits i)).card : ℝ)) ^ 2 ≤
      (I.card : ℝ) * ((V.card : ℝ) * A + (V.card : ℝ) ^ 2 * B) := by
  let E (i : ι) (vw : ν × ν) := hits i vw.1 ∧ hits i vw.2
  have hpair (i : ι) : (V ×ˢ V).filter (E i) = (V.filter (hits i)) ×ˢ (V.filter (hits i)) := by
    ext ⟨v, w⟩
    simp only [mem_filter, mem_product, E]
    tauto
  have hswap : (∑ i ∈ I, ((V.filter (hits i)).card : ℝ) ^ 2) =
      ∑ vw ∈ V ×ˢ V, ((I.filter fun i => E i vw).card : ℝ) := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow E (s := I) (t := V ×ˢ V)
    exact_mod_cast (by simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow, hpair, card_product, pow_two] using h :
      (∑ i ∈ I, (V.filter (hits i)).card ^ 2) =
        ∑ vw ∈ V ×ˢ V, (I.filter fun i => E i vw).card)
  have hsum : (∑ i ∈ I, ((V.filter (hits i)).card : ℝ) ^ 2) ≤
      (V.card : ℝ) * A + (V.card : ℝ) ^ 2 * B := by
    rw [hswap, Finset.sum_product]
    calc
      _ ≤ ∑ v ∈ V, ∑ w ∈ V, ((if v = w then A else 0) + B) := by
        refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => ?_
        by_cases he : v = w
        · subst w
          simpa only [E, and_self, if_true] using (hdiag v hv).trans (le_add_of_nonneg_right hB)
        · simpa only [E, if_neg he, zero_add] using hoff v hv w hw he
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, pow_two]
        ring
  exact (sq_sum_le_card_mul_sum_sq (s := I) (f := fun i => ((V.filter (hits i)).card : ℝ))).trans
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

private abbrev aligns (a : ℕ → ℤ) (r : ℚ) (p : ℕ) : Prop :=
  (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)

private def determinant (q r : ℚ) : ℤ := q.num * (r.den : ℤ) - r.num * (q.den : ℤ)

private lemma determinant_ne_zero {q r : ℚ} (hqr : q ≠ r) : determinant q r ≠ 0 := by
  intro h
  exact hqr (Rat.eq_iff_mul_eq_mul.mpr (sub_eq_zero.mp h))

private lemma common_alignment_dvd (a : ℕ → ℤ) (q r : ℚ) (p : ℕ)
    (hq : aligns a q p) (hr : aligns a r p) : (p : ℤ) ∣ determinant q r := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [determinant, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  change _ = _ at hq hr
  rw [← hq, ← hr]
  ring

private lemma rational_collision {z α : ℝ} (hz : 2 ≤ z) (hα : 0 < α)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ z ^ α ≤ (p : ℝ)) (a : ℕ → ℤ)
    {q r : ℚ} (hqr : q ≠ r)
    (hq : |(q.num : ℝ)| ≤ z ^ 4 ∧ (q.den : ℝ) ≤ z)
    (hr : |(r.num : ℝ)| ≤ z ^ 4 ∧ (r.den : ℝ) ≤ z) :
    ((P.filter fun p => aligns a q p ∧ aligns a r p).card : ℝ) ≤ 6 / α := by
  apply prime_divisor_count (by linarith : 1 < z) hα _
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (determinant_ne_zero hqr)))
  · intro p hp
    obtain ⟨hp, hqp, hrp⟩ := mem_filter.mp hp
    exact ⟨(hP p hp).1, (hP p hp).2, Int.natCast_dvd.mp (common_alignment_dvd a q r p hqp hrp)⟩
  · rw [Nat.cast_natAbs, Int.cast_abs, determinant, Int.cast_sub, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast, show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      _ ≤ |(q.num : ℝ) * (r.den : ℝ)| + |(r.num : ℝ) * (q.den : ℝ)| := abs_sub _ _
      _ ≤ z ^ 4 * z + z ^ 4 * z := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (r.den : ℝ) from Nat.cast_nonneg _),
          abs_of_nonneg (show (0 : ℝ) ≤ (q.den : ℝ) from Nat.cast_nonneg _)]
        exact add_le_add (mul_le_mul hq.1 hr.2 (Nat.cast_nonneg _) (by positivity))
          (mul_le_mul hr.1 hq.2 (Nat.cast_nonneg _) (by positivity))
      _ ≤ z ^ 6 := by nlinarith only [mul_le_mul_of_nonneg_right hz (show 0 ≤ z ^ 5 by positivity)]

private lemma rational_list {z α c A D : ℝ} (hz : 2 ≤ z) (hα : 0 < α) (hc : 0 < c)
    (P : Finset ℕ) (hPpos : 0 < (P.card : ℝ))
    (hP : ∀ p ∈ P, p.Prime ∧ z ^ α ≤ (p : ℝ)) (a : ℕ → ℤ)
    (hA : A ≤ z ^ 4) (hD : D ≤ z) (hsmall : 6 / α ≤ c ^ 2 * (P.card : ℝ) / 2) :
    ∃ V : Finset ℚ, V.card ≤ ⌈2 / c ^ 2⌉₊ ∧
      ∀ r : ℚ, r ∈ V ↔ |(r.num : ℝ)| ≤ A ∧ (r.den : ℝ) ≤ D ∧
        c * (P.card : ℝ) ≤ ((P.filter (aligns a r)).card : ℝ) := by
  let U := ((Finset.Icc (-⌊A⌋) ⌊A⌋) ×ˢ Finset.Icc 0 ⌊D⌋₊).image
    (fun x : ℤ × ℕ => (x.1 : ℚ) / (x.2 : ℚ))
  let eligible (r : ℚ) := |(r.num : ℝ)| ≤ A ∧ (r.den : ℝ) ≤ D ∧
    c * (P.card : ℝ) ≤ ((P.filter (aligns a r)).card : ℝ)
  let V := U.filter eligible
  have hV (r : ℚ) : r ∈ V ↔ eligible r := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
    refine mem_image.mpr ⟨(r.num, r.den), mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩,
      mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩⟩, Rat.num_div_den r⟩
    · rw [neg_le]
      exact Int.le_floor.mpr (by push_cast; exact (neg_le_abs _).trans h.1)
    · exact Int.le_floor.mpr ((le_abs_self _).trans h.1)
    · exact (Nat.le_floor_iff ((Nat.cast_nonneg r.den).trans h.2.1)).mpr h.2.1
  refine ⟨V, ?_, hV⟩
  have hswap : (∑ v ∈ V, ((P.filter (aligns a v)).card : ℝ)) =
      ∑ p ∈ P, ((V.filter fun v => aligns a v p).card : ℝ) := by
    exact_mod_cast (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (aligns a) (s := V) (t := P))
  have htotal : c * (P.card : ℝ) * (V.card : ℝ) ≤
      ∑ p ∈ P, ((V.filter fun v => aligns a v p).card : ℝ) := by
    rw [← hswap]
    calc
      _ = ∑ _v ∈ V, c * (P.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun v hv => ((hV v).mp hv).2.2
  have hsq := incidence_sq_le P V (fun p v => aligns a v p) (A := (P.card : ℝ)) (B := 6 / α)
    (by positivity) (fun v _ => Nat.cast_le.mpr (Finset.card_filter_le ..))
    (fun v hv w hw hn => rational_collision hz hα P hP a hn
      ⟨((hV v).mp hv).1.trans hA, ((hV v).mp hv).2.1.trans hD⟩
      ⟨((hV w).mp hw).1.trans hA, ((hV w).mp hw).2.1.trans hD⟩)
  have hbound : (V.card : ℝ) ≤ 2 / c ^ 2 := by
    by_cases h0 : V.card = 0
    · simp [h0, div_nonneg zero_le_two (sq_nonneg c)]
    have hVpos : 0 < (V.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have he := (pow_le_pow_left₀ (by positivity) htotal 2).trans hsq
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall (sq_nonneg (V.card : ℝ))) hPpos.le
    have hcancel : (c ^ 2 * (V.card : ℝ) - 2) * ((P.card : ℝ) ^ 2 * (V.card : ℝ)) ≤ 0 := by
      linarith only [he, hh]
    exact (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by
      have := nonpos_of_mul_nonpos_left hcancel (by positivity : 0 < (P.card : ℝ) ^ 2 * (V.card : ℝ))
      linarith only [this])
  exact_mod_cast hbound.trans (Nat.le_ceil _)

private noncomputable def boxExponent {k : ℕ} (ij : Fin k × Fin k) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 ij.1.val + Finsupp.single 1 ij.2.val

private lemma boxExponent_zero {k : ℕ} (ij : Fin k × Fin k) : boxExponent ij 0 = ij.1.val := by
  simp [boxExponent]

private lemma boxExponent_one {k : ℕ} (ij : Fin k × Fin k) : boxExponent ij 1 = ij.2.val := by
  simp [boxExponent]

private lemma boxExponent_injective (k : ℕ) : Function.Injective (@boxExponent k) := by
  intro i j h
  exact Prod.ext (Fin.ext (by simpa only [boxExponent_zero] using congrFun (congrArg DFunLike.coe h) 0))
    (Fin.ext (by simpa only [boxExponent_one] using congrFun (congrArg DFunLike.coe h) 1))

private noncomputable def boxPolynomial {k : ℕ} (u : Fin k × Fin k → ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ ij, MvPolynomial.monomial (boxExponent ij) (u ij)

private lemma boxPolynomial_coeff {k : ℕ} (u : Fin k × Fin k → ℤ) (ij : Fin k × Fin k) :
    (boxPolynomial u).coeff (boxExponent ij) = u ij := by
  have he (ab : Fin k × Fin k) : boxExponent ab = boxExponent ij ↔ ab = ij :=
    (boxExponent_injective k).eq_iff
  simp [boxPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he]

private lemma boxPolynomial_degree {n : ℕ} (u : Fin (n + 1) × Fin (n + 1) → ℤ) :
    (boxPolynomial u).totalDegree ≤ 2 * n := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro ij _
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, boxExponent_zero, boxExponent_one]
  simp only [id_eq]
  have := ij.1.isLt
  have := ij.2.isLt
  omega

private lemma boxPolynomial_eval {k : ℕ} (u : Fin k × Fin k → ℤ) (x y : ℤ) :
    MvPolynomial.eval ![x, y] (boxPolynomial u) = ∑ ij, u ij * x ^ ij.1.val * y ^ ij.2.val := by
  simp only [boxPolynomial, map_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, boxExponent_zero, boxExponent_one]
  simp [mul_assoc]

private lemma boxPolynomial_eval_bound {n : ℕ} (u : Fin (n + 1) × Fin (n + 1) → ℤ) {B M : ℝ}
    (hB : 0 ≤ B) (hM : 1 ≤ M) (hu : ∀ i, |(u i : ℝ)| ≤ B) (x y : ℤ)
    (hx : 0 ≤ (x : ℝ)) (hxx : (x : ℝ) ≤ M) (hy : 0 ≤ (y : ℝ)) (hyy : (y : ℝ) ≤ M) :
    |(MvPolynomial.eval ![x, y] (boxPolynomial u) : ℝ)| ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * B * M ^ (2 * n) := by
  rw [boxPolynomial_eval]
  push_cast
  calc
    _ ≤ ∑ ij, |(u ij : ℝ) * (x : ℝ) ^ ij.1.val * (y : ℝ) ^ ij.2.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ij : Fin (n + 1) × Fin (n + 1), B * M ^ (2 * n) := by
      refine Finset.sum_le_sum fun ij _ => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx _), abs_of_nonneg (pow_nonneg hy _)]
      calc
        _ ≤ B * M ^ ij.1.val * M ^ ij.2.val := by gcongr; exact hu ij
        _ = B * M ^ (ij.1.val + ij.2.val) := by rw [pow_add, mul_assoc]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM ?_) hB
          have := ij.1.isLt
          have := ij.2.isLt
          omega
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, pow_two]; ring

/-- Pigeonholing bounded coefficient vectors gives a polynomial vanishing on all prescribed
finite-field lines. The product of the incident primes then forces integer vanishing. -/
private lemma auxiliary_polynomial {z R S c : ℝ} (hz : 3 ≤ z) (hL : 1 ≤ log z)
    (hR : 2 ≤ R) (hRz : R ≤ z) (hscale : 2 ≤ R / (log z) ^ 2) (hS : S ≤ z ^ 3)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ 2 * R)
    (hPcard : (P.card : ℝ) ≤ 2 * R)
    (hbudget : 140 * R / log z < c * (P.card : ℝ) * log R)
    (a : ℕ → ℤ) (T : ℕ → Finset ℤ)
    (hT : (∑ p ∈ P, ((T p).card : ℝ)) ≤ (P.card : ℝ) * R / (log z) ^ 6) :
    ∃ Q : MvPolynomial (Fin 2) ℤ, Q ≠ 0 ∧ Q.totalDegree ≤ ⌊R / (log z) ^ 2⌋₊ ∧
      ∀ x y : ℤ, 0 ≤ (x : ℝ) → (x : ℝ) ≤ S → 0 ≤ (y : ℝ) → (y : ℝ) ≤ S →
        c * (P.card : ℝ) ≤ ((P.filter fun p => ∃ s ∈ T p,
          (y : ZMod p) = (a p : ZMod p) - (s : ZMod p) * (x : ZMod p)).card : ℝ) →
        MvPolynomial.eval ![x, y] Q = 0 := by
  let L := log z
  have hL0 : 0 < L := by linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hR0 : 0 < R := by linarith
  let n := ⌊R / (2 * L ^ 2)⌋₊
  let k := n + 1
  let H := 64 * k
  let B := ⌊2 * R⌋₊ + 1
  have hkpos : 0 < (k : ℝ) := by dsimp [k]; positivity
  have hfloor (x : ℝ) (hx : 0 ≤ x) : x - 1 < (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x :=
    ⟨by linarith only [Nat.lt_floor_add_one x], Nat.floor_le hx⟩
  have hn := hfloor (R / (2 * L ^ 2)) (by positivity)
  have hklo : R / L ^ 2 ≤ 2 * (k : ℝ) := by
    dsimp only [k, n]
    push_cast
    linarith only [hn.1, show R / (2 * L ^ 2) = R / L ^ 2 / 2 by ring]
  have hkhi : (k : ℝ) ≤ R / L ^ 2 := by
    dsimp only [k, n]
    push_cast
    linarith only [hn.2, hscale, show R / (2 * L ^ 2) = R / L ^ 2 / 2 by ring]
  have hdegree : 2 * n ≤ ⌊R / L ^ 2⌋₊ := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ R / L ^ 2)).mpr
    push_cast
    linarith only [hn.2, show R / (2 * L ^ 2) = R / L ^ 2 / 2 by ring]
  have hB (p : ℕ) (hp : p ∈ P) : p < B := by
    exact Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr (hP p hp).2.2)
  have hBgt : 1 < B := by
    dsimp [B]
    have hb : (2 : ℕ) ≤ ⌊2 * R⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
    omega
  let I := P.sigma (fun p => T p ×ˢ Finset.range p)
  have hI : (I.card : ℝ) ≤ 4 * (R / L ^ 2) ^ 3 := by
    simp only [I, Finset.card_sigma, Finset.card_product, Finset.card_range, Nat.cast_sum, Nat.cast_mul]
    calc
      _ ≤ ∑ p ∈ P, ((T p).card : ℝ) * (2 * R) := Finset.sum_le_sum fun p hp => by gcongr; exact (hP p hp).2.2
      _ = (∑ p ∈ P, ((T p).card : ℝ)) * (2 * R) := by rw [Finset.sum_mul]
      _ ≤ ((P.card : ℝ) * R / L ^ 6) * (2 * R) := by gcongr
      _ ≤ ((2 * R) * R / L ^ 6) * (2 * R) := by gcongr
      _ = _ := by ring
  have hcards : I.card < H * (k * k) := by
    have hh := hI.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hklo 3) (by norm_num : (0 : ℝ) ≤ 4))
    have hc : (I.card : ℝ) < (H : ℝ) * ((k : ℝ) * k) := calc
      _ ≤ 4 * (2 * (k : ℝ)) ^ 3 := hh
      _ < 64 * (k : ℝ) ^ 3 := by nlinarith only [pow_pos hkpos 3]
      _ = _ := by dsimp only [H]; push_cast; ring
    exact_mod_cast hc
  let Coeff := (Fin k × Fin k) → Fin (B ^ H)
  let value (u : Coeff) (p : ℕ) (s : ℤ) (x : ZMod p) : ZMod p :=
    ∑ ij, ((u ij).val : ZMod p) * x ^ ij.1.val *
      ((a p : ZMod p) - (s : ZMod p) * x) ^ ij.2.val
  let output (u : Coeff) (t : I) : Fin B := by
    have hp : t.1.1 ∈ P := (mem_sigma.mp t.2).1
    letI : NeZero t.1.1 := ⟨(hP _ hp).1.ne_zero⟩
    exact ⟨(value u t.1.1 t.1.2.1 (t.1.2.2 : ZMod t.1.1)).val,
      (ZMod.val_lt _).trans (hB _ hp)⟩
  have hpigeon : Fintype.card (I → Fin B) < Fintype.card Coeff := by
    simp only [Coeff, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_prod, ← pow_mul]
    exact pow_lt_pow_right₀ hBgt hcards
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt output hpigeon
  let coeff (ij : Fin k × Fin k) : ℤ := ((u ij).val : ℤ) - ((v ij).val : ℤ)
  let Q := boxPolynomial coeff
  have hQ : Q ≠ 0 := by
    intro h
    apply huv
    funext ij
    apply Fin.ext
    have hcq := congrArg (MvPolynomial.coeff (boxExponent ij)) h
    change (boxPolynomial coeff).coeff (boxExponent ij) = (0 : MvPolynomial (Fin 2) ℤ).coeff _ at hcq
    rw [boxPolynomial_coeff, MvPolynomial.coeff_zero] at hcq
    exact_mod_cast sub_eq_zero.mp hcq
  refine ⟨Q, hQ, (boxPolynomial_degree coeff).trans hdegree, ?_⟩
  intro x y hx hxx hy hyy hhit
  let W := P.filter (fun p => ∃ s ∈ T p,
    (y : ZMod p) = (a p : ZMod p) - (s : ZMod p) * (x : ZMod p))
  let e := MvPolynomial.eval ![x, y] Q
  have hmod (p : ℕ) (hp : p ∈ W) : p ∣ e.natAbs := by
    obtain ⟨hpP, s, hs, hys⟩ := mem_filter.mp hp
    let : NeZero p := ⟨(hP p hpP).1.ne_zero⟩
    let t : I := ⟨⟨p, (s, (x : ZMod p).val)⟩,
      mem_sigma.mpr ⟨hpP, mem_product.mpr ⟨hs, mem_range.mpr (ZMod.val_lt _)⟩⟩⟩
    have he := congrArg (fun f : I → Fin B => (f t).val) heq
    have he' : value u p s (x : ZMod p) = value v p s (x : ZMod p) := by
      apply ZMod.val_injective p
      simpa only [output, t, ZMod.natCast_zmod_val] using he
    apply Int.natCast_dvd.mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [e, Q, coeff, boxPolynomial_eval, Int.cast_sum, Int.cast_mul, Int.cast_pow,
      Int.cast_sub, Int.cast_natCast, hys, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he'
  by_contra he0
  have hdvd : (∏ p ∈ W, p) ∣ e.natAbs := Finset.prod_primes_dvd _
    (fun p hp => (hP p (mem_filter.mp hp).1).1.prime) hmod
  have hpowe : R ^ W.card ≤ |(e : ℝ)| := calc
    _ = ∏ _p ∈ W, R := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ W, (p : ℝ) := Finset.prod_le_prod (fun _ _ => hR0.le)
      (fun p hp => (hP p (mem_filter.mp hp).1).2.1.le)
    _ = ((∏ p ∈ W, p : ℕ) : ℝ) := by simp
    _ ≤ (e.natAbs : ℝ) := by exact_mod_cast Nat.le_of_dvd (by simpa using he0) hdvd
    _ = _ := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hloglo := Real.log_le_log (pow_pos hR0 _) hpowe
  rw [Real.log_pow] at hloglo
  have hrloge : c * (P.card : ℝ) * log R ≤ log |(e : ℝ)| :=
    (mul_le_mul_of_nonneg_right hhit (Real.log_nonneg (by linarith))).trans hloglo
  have hcoef (ij : Fin k × Fin k) : |(coeff ij : ℝ)| ≤ (B : ℝ) ^ H := by
    have hu0 : ((u ij).val : ℝ) < (B : ℝ) ^ H := by exact_mod_cast (u ij).isLt
    have hv0 : ((v ij).val : ℝ) < (B : ℝ) ^ H := by exact_mod_cast (v ij).isLt
    simp only [coeff, Int.cast_sub, Int.cast_natCast]
    exact abs_le.mpr ⟨by linarith only [hv0, Nat.cast_nonneg (α := ℝ) (u ij).val],
      by linarith only [hu0, Nat.cast_nonneg (α := ℝ) (v ij).val]⟩
  have hz0 : 0 < z := by linarith
  have hB0 : 0 < (B : ℝ) := by dsimp [B]; positivity
  have hlogB : log (B : ℝ) ≤ 2 * L := by
    have hBz : (B : ℝ) ≤ z ^ 2 := by
      have hb := (hfloor (2 * R) (by positivity)).2
      dsimp only [B]
      push_cast
      nlinarith only [hb, hRz, hz, mul_nonneg hz0.le (sub_nonneg.mpr hz)]
    simpa only [L, Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hB0 hBz
  have heval := boxPolynomial_eval_bound coeff (B := (B : ℝ) ^ H) (M := z ^ 3)
    (by positivity) (one_le_pow₀ (by linarith)) hcoef x y hx (hxx.trans hS) hy (hyy.trans hS)
  change |(e : ℝ)| ≤ (k : ℝ) ^ 2 * (B : ℝ) ^ H * (z ^ 3) ^ (2 * n) at heval
  have hloghi := Real.log_le_log (lt_of_lt_of_le (pow_pos hR0 _) hpowe) heval
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hloghi
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hloghi
  have hkL : (k : ℝ) * L ≤ R / L := calc
    _ ≤ (R / L ^ 2) * L := mul_le_mul_of_nonneg_right hkhi hL0.le
    _ = _ := by field_simp
  have hnL : (n : ℝ) * L ≤ R / L := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hL0.le).trans hkL
  have hkRL : (k : ℝ) ≤ R / L := by
    exact (by simpa using mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg k) :
      (k : ℝ) ≤ (k : ℝ) * L).trans hkL
  have hlogk := Real.log_le_sub_one_of_pos hkpos
  have hHB := mul_le_mul_of_nonneg_left hlogB (Nat.cast_nonneg H)
  have hHeq : (H : ℝ) * (2 * L) = 128 * ((k : ℝ) * L) := by dsimp only [H]; push_cast; ring
  change 140 * R / L < c * (P.card : ℝ) * log R at hbudget
  change _ ≤ 2 * log (k : ℝ) + (H : ℝ) * log (B : ℝ) + 2 * (n : ℝ) * (3 * L) at hloghi
  rw [hHeq] at hHB
  linarith only [hloghi, hrloge, hbudget, hkRL, hkL, hnL, hlogk, hHB,
    show 140 * R / L = 140 * (R / L) by ring]

private abbrev lineHit (a : ℕ → ℤ) (T : ℕ → Finset ℤ) (p : ℕ) (v : ℤ × ℤ) : Prop :=
  ∃ s ∈ T p, (v.2 : ZMod p) = (a p : ZMod p) - (s : ZMod p) * (v.1 : ZMod p)

set_option maxHeartbeats 1200000 in
/-- Away from primes dividing the denominator of the line, a bad intercept leaves at most
one first-coordinate residue for each slope. Pairwise collisions control the total incidence. -/
private lemma bad_line_incidence {z R S α η c : ℝ} (hz : 2 ≤ z) (hL : 1 ≤ log z)
    (hα : 0 < α) (hη : 0 < η) (hc : 0 < c) (hS : S ≤ z ^ 3)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ z ^ α ≤ (p : ℝ))
    (hbin : η * R / 4 ≤ (P.card : ℝ) * log z)
    (hdiv : 6 / α ≤ (c / 4) * (P.card : ℝ))
    (hsmall : 1 + 4 * (6 / α) / η ≤ (c / 4) ^ 2 * (log z) ^ 5)
    (a : ℕ → ℤ) (T : ℕ → Finset ℤ)
    (hT : (∑ p ∈ P, ((T p).card : ℝ)) ≤ (P.card : ℝ) * R / (log z) ^ 6)
    (d : ℕ) (m b : ℤ) (Y : Finset (ℤ × ℤ)) (hd : 0 < d) (hdz : (d : ℝ) ≤ z)
    (hline : ∀ v ∈ Y, (d : ℤ) * v.2 = m * v.1 + b ∧
      0 ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ S ∧ 0 ≤ (v.2 : ℝ) ∧ (v.2 : ℝ) ≤ S)
    (hinj : Set.InjOn Prod.fst (Y : Set (ℤ × ℤ))) (hY : R ≤ (Y.card : ℝ)) :
    let r : ℚ := (b : ℚ) / (d : ℚ)
    (∑ p ∈ P.filter (fun p => p ∣ d ∨ ¬aligns a r p), ((Y.filter (lineHit a T p)).card : ℝ)) ≤
      (c / 2) * (P.card : ℝ) * (Y.card : ℝ) := by
  intro r
  let E := P.filter (fun p => p ∣ d)
  let F := P.filter (fun p => ¬ p ∣ d ∧ ¬aligns a r p)
  let N := (P.card : ℝ)
  let M := (Y.card : ℝ)
  let L := log z
  let C := 6 / α
  have hz1 : 1 < z := by linarith
  have hL0 : 0 < L := by linarith
  have hC : 0 ≤ C := by positivity
  have hz6 : z ≤ z ^ (6 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hz1.le (by norm_num : (1 : ℝ) ≤ 6)
  have hE : (E.card : ℝ) ≤ C :=
    prime_divisor_count hz1 hα E hd
      (fun p hp => ⟨(hP p (mem_filter.mp hp).1).1, (hP p (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩)
      (hdz.trans hz6)
  have hEsum : ∑ p ∈ E, ((Y.filter (lineHit a T p)).card : ℝ) ≤ (c / 4) * N * M := calc
    _ ≤ ∑ _p ∈ E, M := Finset.sum_le_sum fun p _ => Nat.cast_le.mpr (card_filter_le ..)
    _ = (E.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hE.trans hdiv) (by positivity)
  let residues (p : ℕ) : Finset (ZMod p) := (T p).image fun (s : ℤ) =>
    ((d : ZMod p) * (a p : ZMod p) - (b : ZMod p)) *
      ((m : ZMod p) + (d : ZMod p) * (s : ZMod p))⁻¹
  have hrat : r.num * (d : ℤ) = b * (r.den : ℤ) := by
    have he := (div_eq_div_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)
      (by exact_mod_cast hd.ne' : (d : ℚ) ≠ 0)).mp (Rat.num_div_den r)
    exact_mod_cast he
  have hres (p : ℕ) (hp : p ∈ F) (v : ℤ × ℤ) (hv : v ∈ Y.filter (lineHit a T p)) :
      (v.1 : ZMod p) ∈ residues p := by
    obtain ⟨hpP, hpd, hpbad⟩ := mem_filter.mp hp
    obtain ⟨hvY, s, hs, hys⟩ := mem_filter.mp hv
    let : Fact p.Prime := ⟨(hP p hpP).1⟩
    have hd0 : (d : ZMod p) ≠ 0 := fun h => hpd ((ZMod.natCast_eq_zero_iff d p).mp h)
    have hcross := congrArg (fun x : ℤ => (x : ZMod p)) hrat
    simp only [Int.cast_mul, Int.cast_natCast] at hcross
    have ha0 : (d : ZMod p) * (a p : ZMod p) - (b : ZMod p) ≠ 0 := by
      intro he
      apply hpbad
      unfold aligns
      apply mul_left_cancel₀ hd0
      calc
        _ = (r.den : ZMod p) * ((d : ZMod p) * (a p : ZMod p)) := by ring
        _ = (r.den : ZMod p) * (b : ZMod p) := by rw [sub_eq_zero.mp he]
        _ = _ := by linear_combination -hcross
    have hmod := congrArg (fun x : ℤ => (x : ZMod p)) (hline v hvY).1
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at hmod
    rw [hys] at hmod
    have he : ((m : ZMod p) + (d : ZMod p) * (s : ZMod p)) * (v.1 : ZMod p) =
        (d : ZMod p) * (a p : ZMod p) - (b : ZMod p) := by
      linear_combination -hmod
    have hne : (m : ZMod p) + (d : ZMod p) * (s : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at he
      exact ha0 he.symm
    apply mem_image.mpr
    refine ⟨s, hs, ?_⟩
    rw [← div_eq_mul_inv]
    exact (div_eq_iff hne).mpr (he.symm.trans (mul_comm _ _))
  let I := F.sigma residues
  let hits (i : Σ p : ℕ, ZMod p) (v : ℤ × ℤ) := (v.1 : ZMod i.1) = i.2
  let (i : Σ p : ℕ, ZMod p) (v : ℤ × ℤ) : Decidable (hits i v) := Classical.propDecidable _
  have hI : (I.card : ℝ) ≤ N * R / L ^ 6 := by
    simp only [I, Finset.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ p ∈ F, ((T p).card : ℝ) := Finset.sum_le_sum fun p _ =>
        Nat.cast_le.mpr (Finset.card_image_le)
      _ ≤ ∑ p ∈ P, ((T p).card : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := hT
  have hsum : ∑ p ∈ F, ((Y.filter (lineHit a T p)).card : ℝ) ≤
      ∑ i ∈ I, ((Y.filter (hits i)).card : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_le_sum fun p hp => ?_
    let Yp := Y.filter (fun v => (v.1 : ZMod p) ∈ residues p)
    have hmem : ∀ v ∈ Yp, (v.1 : ZMod p) ∈ residues p := fun _ hv => (mem_filter.mp hv).2
    have hcount := Finset.card_eq_sum_card_fiberwise (f := fun v : ℤ × ℤ => (v.1 : ZMod p)) hmem
    calc
      _ ≤ (Yp.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card fun v hv =>
        mem_filter.mpr ⟨(mem_filter.mp hv).1, hres p hp v hv⟩)
      _ = _ := by
        have he (j : ZMod p) (hj : j ∈ residues p) :
            Yp.filter (fun v => (v.1 : ZMod p) = j) = Y.filter (hits ⟨p, j⟩) := by
          ext v
          simp only [Yp, mem_filter, hits]
          constructor
          · rintro ⟨⟨hv, _⟩, he⟩
            exact ⟨hv, he⟩
          · rintro ⟨hv, he⟩
            exact ⟨⟨hv, he ▸ hj⟩, he⟩
        rw [hcount, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j hj => by rw [he j hj]
  have hproj (v : ℤ × ℤ) (J : Finset (Σ p : ℕ, ZMod p))
      (hf : ∀ i ∈ J, hits i v) : Set.InjOn Sigma.fst (J : Set (Σ p : ℕ, ZMod p)) := by
    intro i hi j hj hij
    have hv := hf i hi
    have hw := hf j hj
    obtain ⟨p, x⟩ := i
    obtain ⟨q, y⟩ := j
    change p = q at hij
    subst q
    have : x = y := hv.symm.trans hw
    subst y
    rfl
  have hdiag (v : ℤ × ℤ) (_hv : v ∈ Y) : ((I.filter (fun i => hits i v)).card : ℝ) ≤ N := by
    apply Nat.cast_le.mpr
    exact Finset.card_le_card_of_injOn Sigma.fst
      (fun i hi => (mem_filter.mp (mem_sigma.mp (mem_filter.mp hi).1).1).1)
      (hproj v _ fun _ hi => (mem_filter.mp hi).2)
  have hoff (v : ℤ × ℤ) (hv : v ∈ Y) (w : ℤ × ℤ) (hw : w ∈ Y) (hvne : v ≠ w) :
      ((I.filter fun i => hits i v ∧ hits i w).card : ℝ) ≤ C := by
    let n := (v.1 - w.1).natAbs
    have hn : 0 < n := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr
      (fun h => hvne (hinj hv hw h))))
    have hheight : (n : ℝ) ≤ z ^ (6 : ℝ) := by
      have hvb := (hline v hv).2
      have hwb := (hline w hw).2
      dsimp only [n]
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      have habs : |(v.1 : ℝ) - (w.1 : ℝ)| ≤ S := abs_le.mpr
        ⟨by linarith only [hvb.1, hwb.2.1], by linarith only [hvb.2.1, hwb.1]⟩
      refine habs.trans (hS.trans ?_)
      rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_right₀ hz1.le (by decide : 3 ≤ 6)
    let D := P.filter (fun p => p ∣ n)
    have hD : (D.card : ℝ) ≤ C := prime_divisor_count hz1 hα D hn
      (fun p hp => ⟨(hP p (mem_filter.mp hp).1).1, (hP p (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩) hheight
    apply le_trans _ hD
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn Sigma.fst (fun i hi => ?_)
      (hproj v _ fun _ hi => ((mem_filter (p := fun i => hits i v ∧ hits i w)).mp hi).2.1)
    obtain ⟨hiI, hiv, hiw⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨(mem_filter.mp (mem_sigma.mp hiI).1).1, ?_⟩
    apply Int.natCast_dvd.mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (hiv.trans hiw.symm)
  have hsquare := incidence_sq_le I Y hits hC hdiag hoff
  change (∑ i ∈ I, ((Y.filter (hits i)).card : ℝ)) ^ 2 ≤ (I.card : ℝ) * (M * N + M ^ 2 * C) at hsquare
  have hFsquare := (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum 2).trans
    (hsquare.trans (mul_le_mul_of_nonneg_right hI (by positivity)))
  have hRbin : R ≤ (4 / η) * (N * L) := by
    field_simp [hη.ne']
    linarith only [hbin]
  have hcore : R * (M * N + M ^ 2 * C) ≤ M ^ 2 * N * L * (1 + 4 * C / η) := calc
    _ = R * M * N + R * M ^ 2 * C := by ring
    _ ≤ M * M * N + ((4 / η) * (N * L)) * M ^ 2 * C := by gcongr
    _ ≤ L * (M * M * N) + ((4 / η) * (N * L)) * M ^ 2 * C :=
      add_le_add (le_mul_of_one_le_left (show 0 ≤ M * M * N by positivity) hL) (le_refl _)
    _ = _ := by ring
  have hFsquare' : (N * R / L ^ 6) * (M * N + M ^ 2 * C) ≤ ((c / 4) * N * M) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hL0 _)]
    calc
      _ = N * (R * (M * N + M ^ 2 * C)) := by ring
      _ ≤ N * (M ^ 2 * N * L * (1 + 4 * C / η)) := by gcongr
      _ ≤ N * (M ^ 2 * N * L * ((c / 4) ^ 2 * L ^ 5)) := by gcongr
      _ = _ := by ring
  have hFsum : ∑ p ∈ F, ((Y.filter (lineHit a T p)).card : ℝ) ≤ (c / 4) * N * M := by
    by_contra! h
    exact (not_lt_of_ge (hFsquare.trans hFsquare')) (pow_lt_pow_left₀ h (by dsimp [N, M]; positivity) (by decide : (2 : ℕ) ≠ 0))
  let bad := P.filter (fun p => p ∣ d ∨ ¬aligns a r p)
  have hsplitE : bad.filter (fun p => p ∣ d) = E := by
    ext p
    simp only [bad, E, mem_filter]
    tauto
  have hsplitF : bad.filter (fun p => ¬ p ∣ d) = F := by
    ext p
    simp only [bad, F, mem_filter]
    tauto
  change (∑ p ∈ bad, ((Y.filter (lineHit a T p)).card : ℝ)) ≤ (c / 2) * N * M
  rw [← Finset.sum_filter_add_sum_filter_not bad (fun p => p ∣ d), hsplitE, hsplitF]
  linarith only [hEsum, hFsum]

private lemma eventually_log_square_le_rpow {α K : ℝ} (hα : 0 < α) (hK : 0 < K) :
    ∀ᶠ z : ℝ in atTop, K * (log z) ^ 2 ≤ z ^ α := by
  have hε : 0 < 1 / Real.sqrt K := by positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (isLittleO_log_rpow_atTop (r := α / 2) (by positivity)).bound hε] with z hz h
  have hz0 : 0 < z := by linarith
  have hlog : 0 ≤ log z := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg (Real.rpow_nonneg hz0.le _)] at h
  rw [one_div_mul_eq_div] at h
  have hl : Real.sqrt K * log z ≤ z ^ (α / 2) := by
    simpa only [mul_comm] using (le_div_iff₀ (Real.sqrt_pos.mpr hK)).mp h
  calc
    K * (log z) ^ 2 = (Real.sqrt K * log z) ^ 2 := by rw [mul_pow, Real.sq_sqrt hK.le]
    _ ≤ (z ^ (α / 2)) ^ 2 := pow_le_pow_left₀ (mul_nonneg (by positivity) hlog) hl 2
    _ = z ^ α := by rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num

end Erdos687PrimeBin

open Erdos687PrimeBin Filter Finset Real
open scoped Classical

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro η α c hη hα hc
  let C := (6 : ℝ) / α
  let K₁ := 8 * C / (η * c ^ 2)
  let K₂ := 16 * C / (η * c)
  let K := 2 + K₁ + K₂
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁, C]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂, C]; positivity
  have hK : 0 < K := by dsimp only [K]; linarith only [hK₁, hK₂]
  obtain ⟨R₀, hcount⟩ := eventually_atTop.mp (uniform_prime_bin_count hη)
  filter_upwards [eventually_ge_atTop (3 : ℝ), tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (100 : ℝ),
    (tendsto_rpow_atTop hα).eventually_ge_atTop R₀, eventually_log_square_le_rpow hα hK,
    tendsto_log_atTop.eventually_gt_atTop (560 / (c * η)),
    tendsto_log_atTop.eventually_ge_atTop ((1 + 4 * C / η) / (c / 4) ^ 2)] with
    z hz hL hLL hzR hscaleZ hlogPoly hlogLine
  change 100 ≤ log (log z) at hLL
  dsimp only
  intro R θ S hRlo hRhi hθlo hθhi _hS0 hS
  let P := primeBin R θ
  let Z := exp (log z / log (log z))
  change 0 < P.card ∧ _ ∧ _
  have hz0 : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hL0 : 0 < log z := by linarith
  have hθ0 : 0 ≤ θ := hη.le.trans hθlo
  obtain ⟨hR2, hcountR⟩ := hcount R (hzR.trans hRlo)
  have hR0 : 0 < R := by linarith
  have hR1 : 1 < R := by linarith
  have hRz : R ≤ z := hRhi.trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hz1 (by norm_num : (1 : ℝ) / 100 ≤ 1))
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ 2 * R := by
    obtain ⟨hprime, hlo, hhi⟩ := (mem_primeBin hR0.le hθ0 p).mp hp
    refine ⟨hprime, hlo, hhi.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hR0.le
  have hPα (p : ℕ) (hp : p ∈ P) : p.Prime ∧ z ^ α ≤ (p : ℝ) :=
    ⟨(hP p hp).1, hRlo.trans (hP p hp).2.1.le⟩
  have hPcard : (P.card : ℝ) ≤ 2 * R := by
    have hs : P ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := by
      intro p hp
      exact mem_Icc.mpr ⟨(hP p hp).1.one_lt.le,
        (Nat.le_floor_iff (by positivity)).mpr (hP p hp).2.2⟩
    have hb := Finset.card_le_card hs
    rw [Nat.card_Icc] at hb
    have hn : P.card ≤ ⌊2 * R⌋₊ := by omega
    exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
  have hlR : 0 < log R := log_pos hR1
  have hbinR : η * R / 4 ≤ (P.card : ℝ) * log R := by
    have hcR := (div_le_iff₀ (by positivity : 0 < 4 * log R)).mp (hcountR θ hθlo hθhi).1
    have hηR := mul_le_mul_of_nonneg_right hθlo hR0.le
    change θ * R ≤ (P.card : ℝ) * (4 * log R) at hcR
    linarith only [hcR, hηR]
  have hbin : η * R / 4 ≤ (P.card : ℝ) * log z :=
    hbinR.trans (mul_le_mul_of_nonneg_left (log_le_log hR0 hRz) (Nat.cast_nonneg _))
  have hPpos : 0 < (P.card : ℝ) :=
    pos_of_mul_pos_left ((by positivity : 0 < η * R / 4).trans_le hbinR) hlR.le
  have hKscale := hscaleZ.trans hRlo
  have hRscale : 2 ≤ R / (log z) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hL0)).mpr
    exact (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [hK₁, hK₂]) (sq_nonneg _)).trans hKscale
  have hRscale' : K * log z ≤ R := by
    have hLL' : log z ≤ (log z) ^ 2 := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hL hL0.le
    exact (mul_le_mul_of_nonneg_left hLL' hK.le).trans hKscale
  have hcardK : η * K / 4 ≤ (P.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hL0
    calc
      _ = η * (K * log z) / 4 := by ring
      _ ≤ η * R / 4 := by gcongr
      _ ≤ _ := hbin
  have hcoll : C ≤ c ^ 2 * (P.card : ℝ) / 2 := calc
    C = c ^ 2 * (η * K₁ / 4) / 2 := by
      dsimp only [K₁]
      field_simp [hc.ne', hη.ne']
      ring
    _ ≤ c ^ 2 * (η * K / 4) / 2 := by
      gcongr
      dsimp only [K]
      linarith only [hK₂]
    _ ≤ _ := by gcongr
  have hden : C ≤ (c / 4) * (P.card : ℝ) := calc
    C = (c / 4) * (η * K₂ / 4) := by
      dsimp only [K₂]
      field_simp [hc.ne', hη.ne']
      ring
    _ ≤ (c / 4) * (η * K / 4) := by
      gcongr
      dsimp only [K]
      linarith only [hK₁]
    _ ≤ _ := by gcongr
  have hsmall : 1 + 4 * C / η ≤ (c / 4) ^ 2 * (log z) ^ 5 := calc
    _ ≤ log z * (c / 4) ^ 2 := (div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < c / 4))).mp hlogLine
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using (pow_le_pow_right₀ hL (by decide : 1 ≤ 5))) (sq_nonneg _)
  have hbudget : 140 * R / log z < c * (P.card : ℝ) * log R := calc
    _ < (c * η / 4) * R := by
      apply (div_lt_iff₀ hL0).mpr
      have hh := (div_lt_iff₀ (mul_pos hc hη)).mp hlogPoly
      nlinarith only [mul_lt_mul_of_pos_right hh hR0]
    _ = c * (η * R / 4) := by ring
    _ ≤ c * ((P.card : ℝ) * log R) := mul_le_mul_of_nonneg_left hbinR hc.le
    _ = _ := by ring
  have hR_half : R ≤ z ^ ((1 : ℝ) / 2) := hRhi.trans (rpow_le_rpow_of_exponent_le hz1 (by norm_num))
  have hZ10 : Z ^ 10 ≤ z ^ ((1 : ℝ) / 2) := by
    dsimp only [Z]
    rw [← Real.exp_nat_mul, rpow_def_of_pos hz0]
    apply exp_le_exp.mpr
    have hlogdiv := div_le_div_of_nonneg_left hL0.le (by norm_num : (0 : ℝ) < 100) hLL
    push_cast
    linarith only [hlogdiv, hL]
  have hRZ : R * Z ^ 10 ≤ z := calc
    _ ≤ z ^ ((1 : ℝ) / 2) * z ^ ((1 : ℝ) / 2) := by gcongr
    _ = _ := by rw [← rpow_add hz0]; norm_num
  have hSRZ : S * R * Z ^ 10 ≤ z ^ 4 := calc
    _ = S * (R * Z ^ 10) := by ring
    _ ≤ z ^ 3 * z := mul_le_mul hS hRZ (by dsimp [Z]; positivity) (by positivity)
    _ = _ := by ring
  refine ⟨by exact_mod_cast hPpos, ?_, ?_⟩
  · intro a
    exact rational_list (by linarith only [hz]) hα hc P hPpos hPα a hSRZ hRZ hcoll
  · intro a T hT
    refine ⟨auxiliary_polynomial hz hL hR2 hRz hRscale hS P hP hPcard hbudget a T hT, ?_⟩
    intro d m b Y hd _hcop hdz hline hinj hY
    have hRY : R ≤ (Y.card : ℝ) :=
      hRhi.trans ((rpow_le_rpow_of_exponent_le hz1 (by norm_num)).trans hY)
    exact bad_line_incidence (by linarith only [hz]) hL hα hη hc hS P hPα hbin hden hsmall a T hT
      d m b Y hd (hdz.trans hRZ) hline hinj hRY
