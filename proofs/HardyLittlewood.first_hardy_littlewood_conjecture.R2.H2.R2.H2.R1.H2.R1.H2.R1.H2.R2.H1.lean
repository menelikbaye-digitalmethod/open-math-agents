import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

section kitPNT
/-!
# Prime Number Theorem kit (namespace `OMAPNT`), self-contained, pinned Mathlib

Route: Newman's analytic theorem (Zagier's version) in Mellin form, with the contour replaced by
rectangles, so only Mathlib's Cauchy-Goursat for rectangles is needed.

* `RI_pole`: rectangle Cauchy formula `∮ H(z)/z dz = 2πi H(0)` for `[-a,c]×[-b,b]`, `0<a≤c`.
* `newman` / `newman_real`: if `a` is bounded measurable on `[1,∞)` and `∫_1^∞ a(x)x^{-z-1}dx`
  extends holomorphically to an open set containing `Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges.
* `taub`: monotone `S` with convergent `∫_1^X (S(x)/x - c)/x dx` has `S(x)/x → c`.
* `tendsto_psiAP`: PNT in arithmetic progressions, `ψ(x;q,b)/x → 1/φ(q)` for `b` a unit
  (input: Mathlib's `LFunctionResidueClassAux` and non-vanishing of Dirichlet L-functions).
* `tendsto_psi_div`, `tendsto_theta_div`, `tendsto_primeCounting_div`,
  `primeCounting_isEquivalent`, `tendsto_primeCounting_nat`: the PNT.
-/

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace OMAPNT

/-! ## Rectangle integrals -/

/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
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

/-- Integrability of `f` on the four sides of a rectangle. -/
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

theorem RI_sub {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z - g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 - RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_sub hf.1 hg.1, intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1, intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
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

/-! ## Newman's analytic theorem, Mellin form -/

/-- Truncated Mellin transform `∫_1^X a(x) x^{-z-1} dx`. -/
noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

/-- Mellin transform `∫_1^∞ a(x) x^{-z-1} dx`. -/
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

/-! ## Kernel estimates -/

/-- Newman's kernel numerator `X^z (1 + z^2/R^2)` with `L = log X`. -/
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

/-! ## Newman's contour estimate -/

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
  -- integrability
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
  -- decomposition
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
  -- pointwise bounds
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
  -- integral bounds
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

/-- **Newman's analytic theorem** (Mellin form): if `a` is bounded and measurable on `[1,∞)` and
its Mellin transform `∫_1^∞ a(x) x^{-z-1} dx` extends holomorphically to an open set containing
`Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges to the value at `0`. -/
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

/-- Real form of Newman's theorem. -/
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

/-! ## Tauberian step: convergence of `∫ (S(x)/x - c)/x` forces `S(x)/x → c` -/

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
  -- upper bound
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
  -- lower bound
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

/-! ## Primes in arithmetic progressions and the Prime Number Theorem -/

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

/-- Chebyshev's `ψ` restricted to the residue class `b` mod `q`. -/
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

/-- The open set on which the auxiliary function is holomorphic (shifted by one). -/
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

/-- The shifted auxiliary function `(Aux(z+1) - 1/φ(q)) / (z+1)`. -/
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

/-- **Prime number theorem in arithmetic progressions**: `ψ(x; q, b) / x → 1/φ(q)`. -/
theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

/-! ## The Prime Number Theorem -/

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

/-- `ψ(x) / x → 1`. -/
theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

/-- `θ(x) / x → 1`. -/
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

/-- **Prime Number Theorem**: `π(x) / (x / log x) → 1`. -/
theorem tendsto_primeCounting_div : Tendsto
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
  have hE : Tendsto (fun x => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x) *
      (Real.log x / x)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => |C| / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hC, eventually_gt_atTop 1] with x hx hx1
    have hl : 0 < Real.log x := Real.log_pos hx1
    have hx0 : 0 < x := by linarith
    rw [norm_mul, Real.norm_eq_abs (Real.log x / x), abs_of_pos (by positivity)]
    rw [Real.norm_eq_abs (x / Real.log x ^ 2), abs_of_pos (by positivity)] at hx
    calc _ ≤ C * (x / Real.log x ^ 2) * (Real.log x / x) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = C / Real.log x := by field_simp
      _ ≤ |C| / Real.log x := div_le_div_of_nonneg_right (le_abs_self C) hl.le
  have := tendsto_theta_div.add hE
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  field_simp
  ring

/-- **Prime Number Theorem**, asymptotic-equivalence form: `π(x) ~ x / log x`. -/
theorem primeCounting_isEquivalent : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
    (fun x : ℝ => x / Real.log x) :=
  isEquivalent_of_tendsto_one tendsto_primeCounting_div

/-- **Prime Number Theorem** for natural numbers: `π(n) / (n / log n) → 1`. -/
theorem tendsto_primeCounting_nat : Tendsto
    (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 1) := by
  have := tendsto_primeCounting_div.comp tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  simp [Function.comp, Nat.floor_natCast]

end pnt

end OMAPNT

end kitPNT


section kitSelberg
/-!
# General k-Dimensional Selberg Upper-Bound Sieve for Admissible k-Tuples

Standalone, unconditional Lean 4 proof of the general `k`-dimensional Selberg upper-bound sieve
for any `k ≥ 1`, any injective tuple `m : Fin k → ℕ`, any wheel `W > 0` divisible by all primes
`p ≤ k + Finset.univ.sup m`, and any residue class `r : ZMod W`:

```
∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
  (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ k *
    (((Finset.Ioc 0 N).filter (fun n : ℕ =>
      (n : ZMod W) = r ∧ ∀ i : Fin k, (n + m i).Prime)).card : ℝ) ≤ C
```
-/

open Filter Finset
open scoped Topology

namespace SelbergKTuple

/-! ## Section 1: Elementary arithmetic & squarefree helpers -/

private lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hne : n ≠ 0 := hn.ne_zero
  have hfac := Nat.prod_factorization_pow_eq_self hne
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have heq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = ∏ p ∈ n.primeFactors, p := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpos : 0 < n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
    have hle : n.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ n.factorization p := by omega
      have hdvd : p ^ 2 ∣ n := (hp_prime.pow_dvd_iff_le_factorization hne).mpr h2
      rw [sq] at hdvd
      exact hp_prime.ne_one (Nat.isUnit_iff.mp (hn p hdvd))
    have h1 : n.factorization p = 1 := by omega
    rw [h1, pow_one]
  rw [← heq, hfac]

private lemma primeFactors_prod_of_primes {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p).primeFactors = t := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := ht a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => ht p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp => (hs_prime p hp).ne_zero)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_prime.ne_zero hprod_ne,
      ih hs_prime, ha_prime.primeFactors, Finset.singleton_union]

private lemma primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq, Nat.lcm_ne_zero ha hb,
    ha, hb, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hdvd_mul : p ∣ a * b := dvd_trans hdvd (Nat.lcm_dvd_mul a b)
    rcases hp.dvd_mul.mp hdvd_mul with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_right a b)⟩

private lemma primeFactors_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_inter, ne_eq, Nat.gcd_ne_zero_left ha,
    ha, hb, not_false_eq_true, and_true, Nat.dvd_gcd_iff]
  tauto

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  intro d hdd
  by_contra hnu
  have hlcm_ne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  have hd_ne0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_dvd_iff] at hdd
    exact hlcm_ne hdd
  have hd_ne1 : d ≠ 1 := fun h1 => hnu (by simp [h1])
  obtain ⟨p, hp_prime, hpd⟩ := Nat.exists_prime_and_dvd hd_ne1
  have hpp : p * p ∣ Nat.lcm a b := dvd_trans (mul_dvd_mul hpd hpd) hdd
  by_cases hpa : p ∣ a
  · by_cases hpb : p ∣ b
    · rcases hpa with ⟨a', rfl⟩
      rcases hpb with ⟨b', rfl⟩
      have hpg : p ∣ Nat.gcd (p * a') (p * b') :=
        Nat.dvd_gcd (dvd_mul_right p a') (dvd_mul_right p b')
      have hmul : p * (p * p) ∣ Nat.gcd (p * a') (p * b') * Nat.lcm (p * a') (p * b') :=
        mul_dvd_mul hpg hpp
      rw [Nat.gcd_mul_lcm] at hmul
      have hmul' : p * p * p ∣ p * p * (a' * b') := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
      have hpab : p ∣ a' * b' :=
        (mul_dvd_mul_iff_left (mul_ne_zero hp_prime.ne_zero hp_prime.ne_zero)).mp hmul'
      rcases hp_prime.dvd_mul.mp hpab with ha' | hb'
      · exact hp_prime.ne_one (Nat.isUnit_iff.mp (ha p (mul_dvd_mul_left p ha')))
      · exact hp_prime.ne_one (Nat.isUnit_iff.mp (hb p (mul_dvd_mul_left p hb')))
    · have hcop : Nat.Coprime (p * p) b :=
        (hp_prime.coprime_iff_not_dvd.mpr hpb).mul_left (hp_prime.coprime_iff_not_dvd.mpr hpb)
      have hdiv : p * p ∣ a * b := dvd_trans hpp (Nat.lcm_dvd_mul a b)
      have hdiv_a : p * p ∣ a := hcop.dvd_of_dvd_mul_right hdiv
      exact hp_prime.ne_one (Nat.isUnit_iff.mp (ha p hdiv_a))
  · have hcop : Nat.Coprime (p * p) a :=
      (hp_prime.coprime_iff_not_dvd.mpr hpa).mul_left (hp_prime.coprime_iff_not_dvd.mpr hpa)
    have hdiv : p * p ∣ a * b := dvd_trans hpp (Nat.lcm_dvd_mul a b)
    have hdiv_b : p * p ∣ b := hcop.dvd_of_dvd_mul_left hdiv
    exact hp_prime.ne_one (Nat.isUnit_iff.mp (hb p hdiv_b))

private lemma squarefree_finset_lcm {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : ∀ i ∈ s, Squarefree (f i)) : Squarefree (s.lcm f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.lcm_insert]
    exact squarefree_lcm (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma squarefree_mul_of_coprime {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hcop : Nat.Coprime a b) : Squarefree (a * b) := by
  intro x hx
  have hga_sq : Nat.gcd x a * Nat.gcd x a ∣ a := by
    have h1 : Nat.gcd x a * Nat.gcd x a ∣ a * b :=
      dvd_trans (mul_dvd_mul (Nat.gcd_dvd_left x a) (Nat.gcd_dvd_left x a)) hx
    have hcop_ga_b : Nat.Coprime (Nat.gcd x a * Nat.gcd x a) b :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right x a)).mul_left
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right x a))
    exact hcop_ga_b.dvd_of_dvd_mul_right h1
  have hgb_sq : Nat.gcd x b * Nat.gcd x b ∣ b := by
    have h1 : Nat.gcd x b * Nat.gcd x b ∣ a * b :=
      dvd_trans (mul_dvd_mul (Nat.gcd_dvd_left x b) (Nat.gcd_dvd_left x b)) hx
    have hcop_gb_a : Nat.Coprime (Nat.gcd x b * Nat.gcd x b) a :=
      (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right x b)).mul_left
        (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right x b))
    exact hcop_gb_a.dvd_of_dvd_mul_left h1
  have hxa : Nat.Coprime x a := Nat.isUnit_iff.mp (ha _ hga_sq)
  have hxb : Nat.Coprime x b := Nat.isUnit_iff.mp (hb _ hgb_sq)
  have hxab : Nat.Coprime x (a * b) := hxa.mul_right hxb
  have hxdvd : x ∣ Nat.gcd x (a * b) :=
    Nat.dvd_gcd dvd_rfl (dvd_trans (dvd_mul_right x x) hx)
  rw [hxab.gcd_eq_one] at hxdvd
  exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp hxdvd)

private lemma gcd_mul_eq_left_of_dvd_of_coprime {e m d : ℕ}
    (hed : e ∣ d) (hdm : Nat.Coprime d m) :
    Nat.gcd (e * m) d = e := by
  apply Nat.dvd_antisymm
  · have hcop : Nat.Coprime (Nat.gcd (e * m) d) m :=
      hdm.coprime_dvd_left (Nat.gcd_dvd_right (e * m) d)
    exact hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left (e * m) d)
  · exact Nat.dvd_gcd (dvd_mul_right e m) hed

private lemma lt_of_mem_primeFactors_of_coprime {W M n p : ℕ}
    (hW_primes : ∀ q : ℕ, q.Prime → q ≤ M → q ∣ W)
    (hcop : Nat.Coprime n W) (hp : p ∈ n.primeFactors) : M < p := by
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
  by_contra hle
  have hpW : p ∣ W := hW_primes p hp_prime (Nat.le_of_not_lt hle)
  have h1 : p ∣ Nat.gcd n W := Nat.dvd_gcd hp_dvd hpW
  rw [hcop.gcd_eq_one] at h1
  exact hp_prime.not_dvd_one h1

private lemma pow_card_primeFactors_le_self {k q : ℕ} (hq : Squarefree q)
    (hgt : ∀ p ∈ q.primeFactors, k < p) :
    k ^ q.primeFactors.card ≤ q := by
  calc
    k ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, k := (Finset.prod_const k).symm
    _ ≤ ∏ p ∈ q.primeFactors, p :=
      Finset.prod_le_prod' (fun p hp => (hgt p hp).le)
    _ = q := prod_primeFactors_eq_of_squarefree hq

/-! ## Section 2: Periodic interval counting & exact CRT root counting -/

private lemma card_Ioc_mod_bounds (N M x : ℕ) (hM : 0 < M) (hx : x < M) :
    N / M ≤ ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card ∧
    ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card ≤ N / M + 1 := by
  constructor
  · by_cases hx0 : x = 0
    · subst hx0
      have hinj : Set.InjOn (fun k => (k + 1) * M) (Finset.range (N / M) : Set ℕ) := by
        intro k₁ _ k₂ _ h
        have h1 : k₁ + 1 = k₂ + 1 := Nat.eq_of_mul_eq_mul_right hM h
        omega
      have hsub :
          (Finset.range (N / M)).image (fun k => (k + 1) * M) ⊆
            (Finset.Ioc 0 N).filter (fun n => n % M = 0) := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
        have hklt : k < N / M := Finset.mem_range.mp hk
        have hle : (k + 1) * M ≤ N :=
          le_trans (Nat.mul_le_mul_right M (Nat.succ_le_of_lt hklt)) (Nat.div_mul_le_self N M)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos (Nat.succ_pos k) hM, hle⟩, ?_⟩
        exact Nat.mul_mod_left (k + 1) M
      calc
        N / M = (Finset.range (N / M)).card := (Finset.card_range _).symm
        _ = ((Finset.range (N / M)).image (fun k => (k + 1) * M)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.Ioc 0 N).filter (fun n => n % M = 0)).card := Finset.card_le_card hsub
    · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      have hinj : Set.InjOn (fun k => k * M + x) (Finset.range (N / M) : Set ℕ) := by
        intro k₁ _ k₂ _ h
        have h1 : k₁ * M = k₂ * M := Nat.add_right_cancel h
        exact Nat.eq_of_mul_eq_mul_right hM h1
      have hsub :
          (Finset.range (N / M)).image (fun k => k * M + x) ⊆
            (Finset.Ioc 0 N).filter (fun n => n % M = x) := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
        have hklt : k < N / M := Finset.mem_range.mp hk
        have hlt : k * M + x < (k + 1) * M := by
          rw [Nat.succ_mul]
          omega
        have hle : k * M + x ≤ N :=
          le_trans (le_of_lt hlt)
            (le_trans (Nat.mul_le_mul_right M (Nat.succ_le_of_lt hklt)) (Nat.div_mul_le_self N M))
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hle⟩, ?_⟩
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
      calc
        N / M = (Finset.range (N / M)).card := (Finset.card_range _).symm
        _ = ((Finset.range (N / M)).image (fun k => k * M + x)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card := Finset.card_le_card hsub
  · have hmaps :
        ∀ n ∈ (Finset.Ioc 0 N).filter (fun n => n % M = x),
          n / M ∈ Finset.range (N / M + 1) := by
      intro n hn
      have hnN : n ≤ N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnN))
    have hinj :
        Set.InjOn (fun n => n / M)
          (((Finset.Ioc 0 N).filter (fun n => n % M = x) : Finset ℕ) : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hdiv
      dsimp only at hdiv
      have h1 : n₁ % M = x := (Finset.mem_filter.mp hn₁).2
      have h2 : n₂ % M = x := (Finset.mem_filter.mp hn₂).2
      have heq1 := Nat.div_add_mod n₁ M
      have heq2 := Nat.div_add_mod n₂ M
      rw [h1] at heq1
      rw [h2] at heq2
      rw [← heq1, ← heq2, hdiv]
    calc
      ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card
          ≤ (Finset.range (N / M + 1)).card :=
        Finset.card_le_card_of_injOn (fun n => n / M) hmaps hinj
      _ = N / M + 1 := Finset.card_range _

private lemma card_Ioc_periodic_sub_le (N M : ℕ) (hM : 0 < M) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ n, P n ↔ P (n % M)) :
    |((((Finset.Ioc 0 N).filter P).card : ℝ) -
      ((N : ℝ) / (M : ℝ)) * (((Finset.range M).filter P).card : ℝ))| ≤
      (((Finset.range M).filter P).card : ℝ) := by
  set R := (Finset.range M).filter P
  have hpart :
      (Finset.Ioc 0 N).filter P =
        R.biUnion (fun x => (Finset.Ioc 0 N).filter (fun n => n % M = x)) := by
    ext n
    simp only [R, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro ⟨hn, hPn⟩
      exact ⟨n % M, ⟨Nat.mod_lt n hM, (hP n).mp hPn⟩, hn, rfl⟩
    · rintro ⟨x, ⟨_, hPx⟩, hn, rfl⟩
      exact ⟨hn, (hP n).mpr hPx⟩
  have hdisj :
      Set.PairwiseDisjoint (R : Set ℕ)
        (fun x => (Finset.Ioc 0 N).filter (fun n => n % M = x)) := by
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    exact hne ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
  have hcard_eq :
      ((Finset.Ioc 0 N).filter P).card =
        ∑ x ∈ R, ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card := by
    rw [hpart, Finset.card_biUnion hdisj]
  have hlow_nat : R.card * (N / M) ≤ ((Finset.Ioc 0 N).filter P).card := by
    rw [hcard_eq]
    calc
      R.card * (N / M) = ∑ _x ∈ R, (N / M) := by simp
      _ ≤ ∑ x ∈ R, ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card := by
        apply Finset.sum_le_sum
        intro x hx
        exact (card_Ioc_mod_bounds N M x hM (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)).1
  have hhigh_nat : ((Finset.Ioc 0 N).filter P).card ≤ R.card * (N / M + 1) := by
    rw [hcard_eq]
    calc
      ∑ x ∈ R, ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card
          ≤ ∑ _x ∈ R, (N / M + 1) := by
        apply Finset.sum_le_sum
        intro x hx
        exact (card_Ioc_mod_bounds N M x hM (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)).2
      _ = R.card * (N / M + 1) := by simp
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hdiv_le : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMposR]
    exact_mod_cast Nat.div_mul_le_self N M
  have hdiv_ge : (N : ℝ) / (M : ℝ) - 1 ≤ ((N / M : ℕ) : ℝ) := by
    have hlt : N < M * (N / M + 1) := Nat.lt_mul_div_succ N hM
    have hltR : (N : ℝ) < (M : ℝ) * (((N / M : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    have hdiv_lt : (N : ℝ) / (M : ℝ) < ((N / M : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hMposR]
      linarith
    linarith
  have hlowR : (R.card : ℝ) * ((N / M : ℕ) : ℝ) ≤ (((Finset.Ioc 0 N).filter P).card : ℝ) := by
    exact_mod_cast hlow_nat
  have hhighR :
      (((Finset.Ioc 0 N).filter P).card : ℝ) ≤ (R.card : ℝ) * (((N / M : ℕ) : ℝ) + 1) := by
    exact_mod_cast hhigh_nat
  have hRnn : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor
  · have h1 : (R.card : ℝ) * ((N : ℝ) / (M : ℝ) - 1) ≤ (R.card : ℝ) * ((N / M : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv_ge hRnn
    linarith
  · have h2 : (R.card : ℝ) * (((N / M : ℕ) : ℝ) + 1) ≤ (R.card : ℝ) * ((N : ℝ) / (M : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hRnn
    linarith

private lemma prod_shift_modeq {k : ℕ} (m : Fin k → ℕ) {a b q : ℕ} (h : a ≡ b [MOD q]) :
    (∏ i : Fin k, (a + m i)) ≡ (∏ i : Fin k, (b + m i)) [MOD q] := by
  classical
  have : ∀ s : Finset (Fin k),
      (∏ i ∈ s, (a + m i)) ≡ (∏ i ∈ s, (b + m i)) [MOD q] := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Nat.ModEq.refl]
    | insert i s his ih =>
      rw [Finset.prod_insert his, Finset.prod_insert his]
      exact (h.add_right (m i)).mul ih
  exact this Finset.univ

private lemma card_roots_mod_prime {k : ℕ} (m : Fin k → ℕ) (hinj : Function.Injective m)
    {p : ℕ} (hp : p.Prime) (hgt : Finset.univ.sup m < p) :
    ((Finset.range p).filter (fun z : ℕ => p ∣ ∏ i : Fin k, (z + m i))).card = k := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfilt_eq :
      (Finset.range p).filter (fun z : ℕ => p ∣ ∏ i : Fin k, (z + m i)) =
        Finset.univ.image (fun i : Fin k => (-(m i : ZMod p)).val) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hzp, hdvd⟩
      rw [hp.prime.dvd_finsetProd_iff] at hdvd
      rcases hdvd with ⟨i, _, hi⟩
      refine ⟨i, ?_⟩
      have hzero : ((z + m i : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (z + m i) p).mpr hi
      have hzeq : (z : ZMod p) = -(m i : ZMod p) := by
        rw [Nat.cast_add] at hzero
        exact eq_neg_of_add_eq_zero_left hzero
      rw [← hzeq, ZMod.val_natCast_of_lt hzp]
    · rintro ⟨i, rfl⟩
      refine ⟨ZMod.val_lt _, ?_⟩
      rw [hp.prime.dvd_finsetProd_iff]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      rw [Nat.cast_add, ZMod.natCast_zmod_val, neg_add_cancel]
  have himg_inj :
      Set.InjOn (fun i : Fin k => (-(m i : ZMod p)).val) ((Finset.univ : Finset (Fin k)) : Set (Fin k)) := by
    intro i _ j _ hval
    have hneg : -(m i : ZMod p) = -(m j : ZMod p) := ZMod.val_injective p hval
    have hcast : (m i : ZMod p) = (m j : ZMod p) := neg_injective hneg
    have hmi_lt : m i < p := lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hgt
    have hmj_lt : m j < p := lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ j)) hgt
    have hmeq : m i = m j := by
      have h := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hmi_lt, ZMod.val_natCast_of_lt hmj_lt] at h
    exact hinj hmeq
  rw [hfilt_eq, Finset.card_image_of_injOn himg_inj, Finset.card_univ, Fintype.card_fin]

private lemma card_roots_crt_step {k : ℕ} (m : Fin k → ℕ) {W q' p : ℕ} (r : ZMod W)
    (hW : 0 < W) (hq' : 0 < q') (hp : p.Prime)
    (hcop_W : Nat.Coprime W p) (hcop_q' : Nat.Coprime q' p) :
    ((Finset.range (W * (p * q'))).filter (fun x : ℕ =>
      (x : ZMod W) = r ∧ p * q' ∣ ∏ i : Fin k, (x + m i))).card =
    ((Finset.range (W * q')).filter (fun y : ℕ =>
      (y : ZMod W) = r ∧ q' ∣ ∏ i : Fin k, (y + m i))).card *
    ((Finset.range p).filter (fun z : ℕ => p ∣ ∏ i : Fin k, (z + m i))).card := by
  set M := W * q'
  have hM_pos : 0 < M := Nat.mul_pos hW hq'
  have hcop_Mp : Nat.Coprime M p := hcop_W.mul_left hcop_q'
  have hrange_eq : W * (p * q') = M * p := by ring
  rw [hrange_eq, ← Finset.card_product]
  apply Finset.card_bij (fun x _ => (x % M, x % p))
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, hxr, hdiv⟩
    have hdiv_mod := Nat.div_add_mod x M
    have hzmod : ((x % M : ℕ) : ZMod W) = (x : ZMod W) := by
      have hcast : ((W * q' * (x / M) + x % M : ℕ) : ZMod W) = (x : ZMod W) := by
        simpa [M] using congrArg (Nat.cast (R := ZMod W)) hdiv_mod
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul,
        zero_add] at hcast
      exact hcast
    have hmodeq_q' : x % M ≡ x [MOD q'] := by
      have h1 : q' ∣ M * (x / M) := dvd_mul_of_dvd_left (dvd_mul_left q' W) _
      have h2 : x % M + 0 ≡ x % M + M * (x / M) [MOD q'] :=
        Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr h1).symm
      rw [add_zero, add_comm, hdiv_mod] at h2
      exact h2
    have hmodeq_p : x % p ≡ x [MOD p] := Nat.mod_modEq x p
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hM_pos), ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hp.pos), ?_⟩⟩
    · rw [hzmod, hxr]
    · exact (Nat.ModEq.dvd_iff (prod_shift_modeq m hmodeq_q') dvd_rfl).mpr
        (dvd_trans (dvd_mul_left q' p) hdiv)
    · exact (Nat.ModEq.dvd_iff (prod_shift_modeq m hmodeq_p) dvd_rfl).mpr
        (dvd_trans (dvd_mul_right p q') hdiv)
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases Prod.mk.inj heq with ⟨hM_eq, hp_eq⟩
    have hx₁_lt : x₁ < M * p := Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1
    have hx₂_lt : x₂ < M * p := Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1
    have haux : ∀ a b, a < M * p → b < M * p → a % M = b % M → a % p = b % p → a ≤ b → a = b := by
      intro a b _ hb hM_ab hp_ab hab
      have hM_dvd : M ∣ b - a := by
        have h := (Nat.modEq_iff_dvd' hab).mp hM_ab
        exact h
      have hp_dvd : p ∣ b - a := by
        have h := (Nat.modEq_iff_dvd' hab).mp hp_ab
        exact h
      have hMp_dvd : M * p ∣ b - a := hcop_Mp.mul_dvd_of_dvd_of_dvd hM_dvd hp_dvd
      have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hMp_dvd (by omega)
      omega
    rcases le_total x₁ x₂ with hle | hle
    · exact haux x₁ x₂ hx₁_lt hx₂_lt hM_eq hp_eq hle
    · exact (haux x₂ x₁ hx₂_lt hx₁_lt hM_eq.symm hp_eq.symm hle).symm
  · intro yz hyz
    rcases Finset.mem_product.mp hyz with ⟨hy, hz⟩
    rcases Finset.mem_filter.mp hy with ⟨hy_lt, hyr, hy_div⟩
    rcases Finset.mem_filter.mp hz with ⟨hz_lt, hz_div⟩
    have hyM : yz.1 < M := Finset.mem_range.mp hy_lt
    have hzp : yz.2 < p := Finset.mem_range.mp hz_lt
    let cr := Nat.chineseRemainder hcop_Mp yz.1 yz.2
    set x := cr.1 % (M * p)
    have hx_lt : x < M * p := Nat.mod_lt _ (Nat.mul_pos hM_pos hp.pos)
    have hx_mod_M : x % M = yz.1 := by
      have h1 : x ≡ cr.1 [MOD M] := by
        have hdiv := Nat.div_add_mod cr.1 (M * p)
        have hd : M ∣ M * p * (cr.1 / (M * p)) := dvd_mul_of_dvd_left (dvd_mul_right M p) _
        have h2 : x + 0 ≡ x + M * p * (cr.1 / (M * p)) [MOD M] :=
          Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr hd).symm
        rw [add_zero, add_comm, hdiv] at h2
        exact h2
      have h2 : x ≡ yz.1 [MOD M] := h1.trans cr.2.1
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hyM] using h2
    have hx_mod_p : x % p = yz.2 := by
      have h1 : x ≡ cr.1 [MOD p] := by
        have hdiv := Nat.div_add_mod cr.1 (M * p)
        have hd : p ∣ M * p * (cr.1 / (M * p)) := dvd_mul_of_dvd_left (dvd_mul_left p M) _
        have h2 : x + 0 ≡ x + M * p * (cr.1 / (M * p)) [MOD p] :=
          Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr hd).symm
        rw [add_zero, add_comm, hdiv] at h2
        exact h2
      have h2 : x ≡ yz.2 [MOD p] := h1.trans cr.2.2
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hzp] using h2
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, ?_, ?_⟩, Prod.ext hx_mod_M hx_mod_p⟩
    · have hdiv_mod := Nat.div_add_mod x M
      have hcast : ((W * q' * (x / M) + x % M : ℕ) : ZMod W) = (x : ZMod W) := by
        simpa [M] using congrArg (Nat.cast (R := ZMod W)) hdiv_mod
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul,
        zero_add, hx_mod_M, hyr] at hcast
      exact hcast.symm
    · have hmodeq_q' : yz.1 ≡ x [MOD q'] := by
        rw [← hx_mod_M]
        have hdiv_mod := Nat.div_add_mod x M
        have h1 : q' ∣ M * (x / M) := dvd_mul_of_dvd_left (dvd_mul_left q' W) _
        have h2 : x % M + 0 ≡ x % M + M * (x / M) [MOD q'] :=
          Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr h1).symm
        rw [add_zero, add_comm, hdiv_mod] at h2
        exact h2
      have hmodeq_p : yz.2 ≡ x [MOD p] := by
        rw [← hx_mod_p]
        exact Nat.mod_modEq x p
      have hq'_dvd : q' ∣ ∏ i : Fin k, (x + m i) :=
        (Nat.ModEq.dvd_iff (prod_shift_modeq m hmodeq_q') dvd_rfl).mp hy_div
      have hp_dvd : p ∣ ∏ i : Fin k, (x + m i) :=
        (Nat.ModEq.dvd_iff (prod_shift_modeq m hmodeq_p) dvd_rfl).mp hz_div
      exact hcop_q'.symm.mul_dvd_of_dvd_of_dvd hp_dvd hq'_dvd

private lemma card_roots_eq_pow_card_primeFactors {k : ℕ} (m : Fin k → ℕ)
    (hinj : Function.Injective m) {W : ℕ} (hW : 0 < W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k + Finset.univ.sup m → p ∣ W)
    (r : ZMod W) {q : ℕ} (hq_sqf : Squarefree q) (hq_cop : Nat.Coprime q W) :
    ((Finset.range (W * q)).filter (fun x : ℕ =>
      (x : ZMod W) = r ∧ q ∣ ∏ i : Fin k, (x + m i))).card = k ^ q.primeFactors.card := by
  have hprod : ∏ p ∈ q.primeFactors, p = q := prod_primeFactors_eq_of_squarefree hq_sqf
  suffices h : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ ¬ (p ∣ W)) →
      ((Finset.range (W * ∏ p ∈ t, p)).filter (fun x : ℕ =>
        (x : ZMod W) = r ∧ (∏ p ∈ t, p) ∣ ∏ i : Fin k, (x + m i))).card = k ^ t.card by
    have ht : ∀ p ∈ q.primeFactors, p.Prime ∧ ¬ (p ∣ W) := by
      intro p hp
      refine ⟨(Nat.mem_primeFactors.mp hp).1, ?_⟩
      intro hpW
      have h1 : p ∣ Nat.gcd q W := Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1 hpW
      rw [hq_cop.gcd_eq_one] at h1
      exact (Nat.mem_primeFactors.mp hp).1.not_dvd_one h1
    simpa [hprod] using h q.primeFactors ht
  intro t ht
  classical
  induction t using Finset.induction_on with
  | empty =>
    have : NeZero W := ⟨hW.ne'⟩
    simp only [Finset.prod_empty, mul_one, one_dvd, and_true, Finset.card_empty, pow_zero]
    have hfilt : (Finset.range W).filter (fun x : ℕ => (x : ZMod W) = r) = {r.val} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hxW, hxr⟩
        rw [← hxr, ZMod.val_natCast_of_lt hxW]
      · rintro rfl
        exact ⟨ZMod.val_lt r, ZMod.natCast_zmod_val r⟩
    rw [hfilt, Finset.card_singleton]
  | insert p s hps ih =>
    have hp : p.Prime := (ht p (Finset.mem_insert_self p s)).1
    have hp_notW : ¬ (p ∣ W) := (ht p (Finset.mem_insert_self p s)).2
    have hs : ∀ q ∈ s, q.Prime ∧ ¬ (q ∣ W) := fun q hq => ht q (Finset.mem_insert_of_mem hq)
    set q' := ∏ q ∈ s, q
    have hq'_pos : 0 < q' := Finset.prod_pos (fun q hq => (hs q hq).1.pos)
    have hcop_W : Nat.Coprime W p := (hp.coprime_iff_not_dvd.mpr hp_notW).symm
    have hcop_q' : Nat.Coprime q' p := by
      refine Nat.Coprime.prod_left fun q hq => ?_
      have hqp : p ≠ q := fun heq => hps (heq ▸ hq)
      exact ((hp.coprime_iff_not_dvd.mpr (fun hdvd =>
        hqp (((hs q hq).1.dvd_iff_eq hp.ne_one).mp hdvd).symm))).symm
    have hp_gt : Finset.univ.sup m < p := by
      by_contra hle
      have hle' : p ≤ k + Finset.univ.sup m := by omega
      exact hp_notW (hW_primes p hp hle')
    rw [Finset.prod_insert hps, Finset.card_insert_of_notMem hps, pow_succ]
    rw [card_roots_crt_step m r hW hq'_pos hp hcop_W hcop_q']
    rw [ih hs, card_roots_mod_prime m hinj hp hp_gt]

/-! ## Section 3: General k-dimensional Selberg diagonalization & weight boundedness -/

private noncomputable def selbergF (k n : ℕ) : ℝ :=
  (n : ℝ) / (k : ℝ) ^ n.primeFactors.card

private noncomputable def selbergH (k n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, ((p : ℝ) - (k : ℝ)) / (k : ℝ)

private noncomputable def selbergG (k n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ))

private lemma inv_selbergH_eq (k n : ℕ) :
    (selbergH k n)⁻¹ = selbergG k n := by
  unfold selbergH selbergG
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [inv_div]

private lemma selbergG_mul_of_coprime {k a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    selbergG k (a * b) = selbergG k a * selbergG k b := by
  unfold selbergG
  rw [Nat.primeFactors_mul ha hb]
  apply Finset.prod_union
  refine Finset.disjoint_left.mpr ?_
  intro p hpa hpb
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hpa).1
  have hdvd : p ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.mem_primeFactors.mp hpa).2.1 (Nat.mem_primeFactors.mp hpb).2.1
  rw [hcop.gcd_eq_one] at hdvd
  exact hp_prime.ne_one (Nat.dvd_one.mp hdvd)

private lemma lcm_density_eq {k a b : ℕ} (hk : 1 ≤ k) (ha : a ≠ 0) (hb : b ≠ 0) :
    (k : ℝ) ^ (Nat.lcm a b).primeFactors.card / ((Nat.lcm a b : ℕ) : ℝ) =
      selbergF k (Nat.gcd a b) / (selbergF k a * selbergF k b) := by
  unfold selbergF
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hlcm_ne : (Nat.lcm a b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero ha hb)
  have hmul_nat : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  have hcard :
      (Nat.lcm a b).primeFactors.card + (Nat.gcd a b).primeFactors.card =
        a.primeFactors.card + b.primeFactors.card := by
    rw [primeFactors_lcm ha hb, primeFactors_gcd ha hb]
    exact Finset.card_union_add_card_inter a.primeFactors b.primeFactors
  have hpow :
      (k : ℝ) ^ (Nat.lcm a b).primeFactors.card * (k : ℝ) ^ (Nat.gcd a b).primeFactors.card =
        (k : ℝ) ^ a.primeFactors.card * (k : ℝ) ^ b.primeFactors.card := by
    rw [← pow_add, ← pow_add, hcard]
  have hka : (k : ℝ) ^ a.primeFactors.card ≠ 0 := pow_ne_zero _ hk_ne
  have hkb : (k : ℝ) ^ b.primeFactors.card ≠ 0 := pow_ne_zero _ hk_ne
  have hkg : (k : ℝ) ^ (Nat.gcd a b).primeFactors.card ≠ 0 := pow_ne_zero _ hk_ne
  field_simp
  calc
    (k : ℝ) ^ (Nat.lcm a b).primeFactors.card *
        (k : ℝ) ^ (Nat.gcd a b).primeFactors.card * (a : ℝ) * (b : ℝ)
      = ((k : ℝ) ^ (Nat.lcm a b).primeFactors.card *
          (k : ℝ) ^ (Nat.gcd a b).primeFactors.card) * ((a : ℝ) * (b : ℝ)) := by ring
    _ = ((k : ℝ) ^ a.primeFactors.card * (k : ℝ) ^ b.primeFactors.card) *
          ((Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ)) := by rw [hpow, hmul_nat]
    _ = (Nat.lcm a b : ℝ) * (Nat.gcd a b : ℝ) *
          (k : ℝ) ^ a.primeFactors.card * (k : ℝ) ^ b.primeFactors.card := by ring

private lemma f_eq_sum_divisors_h {k n : ℕ} (hk : 1 ≤ k) (hn : Squarefree n) :
    selbergF k n = ∑ d ∈ n.divisors, selbergH k d := by
  unfold selbergF selbergH
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod_nat : ∏ p ∈ n.primeFactors, p = n := prod_primeFactors_eq_of_squarefree hn
  have hprod_real : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← hprod_nat]
    push_cast
    rfl
  have hkpow : (k : ℝ) ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (k : ℝ) := by
    rw [Finset.prod_const]
  have hstep1 :
      (n : ℝ) / (k : ℝ) ^ n.primeFactors.card =
        ∏ p ∈ n.primeFactors, (1 + ((p : ℝ) - (k : ℝ)) / (k : ℝ)) := by
    rw [hprod_real, hkpow, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p _
    field_simp [hk_ne]
    ring
  rw [hstep1, Finset.prod_one_add]
  apply Finset.sum_bij (fun t _ => ∏ p ∈ t, p)
  · intro t ht
    have hsub : t ⊆ n.primeFactors := Finset.mem_powerset.mp ht
    have hdvd : (∏ p ∈ t, p) ∣ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset t n.primeFactors id hsub
    rw [hprod_nat] at hdvd
    exact Nat.mem_divisors.mpr ⟨hdvd, hn.ne_zero⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : ∀ p ∈ t₁, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp ht₁ hp)).1
    have h2 : ∀ p ∈ t₂, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp ht₂ hp)).1
    have := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_of_primes h1, primeFactors_prod_of_primes h2] at this
  · intro d hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd_sqf : Squarefree d := hn.squarefree_of_dvd hdn
    refine ⟨d.primeFactors, ?_, prod_primeFactors_eq_of_squarefree hd_sqf⟩
    rw [Finset.mem_powerset]
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
      dvd_trans (Nat.mem_primeFactors.mp hp).2.1 hdn, hn.ne_zero⟩
  · intro t ht
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp ht hp)).1
    rw [primeFactors_prod_of_primes ht_prime]

private lemma f_mul_selbergG_eq_sum_divisors {k d : ℕ} (hk : 1 ≤ k) (hd_sqf : Squarefree d)
    (hgt : ∀ p ∈ d.primeFactors, k < p) :
    selbergF k d * selbergG k d = ∑ e ∈ d.divisors, selbergG k e := by
  unfold selbergF selbergG
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod_nat : ∏ p ∈ d.primeFactors, p = d := prod_primeFactors_eq_of_squarefree hd_sqf
  have hprod_real : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← hprod_nat]
    push_cast
    rfl
  have hkpow : (k : ℝ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (k : ℝ) := by
    rw [Finset.prod_const]
  have hstep :
      ((d : ℝ) / (k : ℝ) ^ d.primeFactors.card) *
          (∏ p ∈ d.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ))) =
        ∏ p ∈ d.primeFactors, (1 + (k : ℝ) / ((p : ℝ) - (k : ℝ))) := by
    rw [hprod_real, hkpow, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpk : (k : ℝ) < (p : ℝ) := by exact_mod_cast hgt p hp
    have hne : (p : ℝ) - (k : ℝ) ≠ 0 := by linarith
    field_simp [hk_ne, hne]
    ring
  rw [hstep, Finset.prod_one_add]
  apply Finset.sum_bij (fun t _ => ∏ p ∈ t, p)
  · intro t ht
    have hsub : t ⊆ d.primeFactors := Finset.mem_powerset.mp ht
    have hdvd : (∏ p ∈ t, p) ∣ ∏ p ∈ d.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset t d.primeFactors id hsub
    rw [hprod_nat] at hdvd
    exact Nat.mem_divisors.mpr ⟨hdvd, hd_sqf.ne_zero⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : ∀ p ∈ t₁, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp ht₁ hp)).1
    have h2 : ∀ p ∈ t₂, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp ht₂ hp)).1
    have := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_of_primes h1, primeFactors_prod_of_primes h2] at this
  · intro e he
    have hed : e ∣ d := (Nat.mem_divisors.mp he).1
    have he_sqf : Squarefree e := hd_sqf.squarefree_of_dvd hed
    refine ⟨e.primeFactors, ?_, prod_primeFactors_eq_of_squarefree he_sqf⟩
    rw [Finset.mem_powerset]
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
      dvd_trans (Nat.mem_primeFactors.mp hp).2.1 hed, hd_sqf.ne_zero⟩
  · intro t ht
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp ht hp)).1
    rw [primeFactors_prod_of_primes ht_prime]

private lemma sum_powerset_neg_one_pow (s : Finset ℕ) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s = ∅ then 1 else 0 := by
  have h1 : ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = ∑ t ∈ s.powerset, ∏ _p ∈ t, (-1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.prod_const]
  rw [h1, ← Finset.prod_one_add]
  have h0 : ∏ _p ∈ s, (1 + (-1 : ℝ)) = (0 : ℝ) ^ s.card := by
    simp [Finset.prod_const]
  rw [h0]
  by_cases hs : s = ∅
  · simp [hs]
  · have hpos : s.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    simp [hs, zero_pow hpos]

private lemma sum_divisors_between_neg_one_pow {j m : ℕ} (hm : Squarefree m) (hjm : j ∣ m) :
    ∑ d ∈ m.divisors.filter (fun d => j ∣ d), (-1 : ℝ) ^ d.primeFactors.card =
      if j = m then (-1 : ℝ) ^ j.primeFactors.card else 0 := by
  have hj_sqf : Squarefree j := hm.squarefree_of_dvd hjm
  have hj_ne : j ≠ 0 := hj_sqf.ne_zero
  have hm_ne : m ≠ 0 := hm.ne_zero
  have hsub_jm : j.primeFactors ⊆ m.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
      dvd_trans (Nat.mem_primeFactors.mp hp).2.1 hjm, hm_ne⟩
  have hbij :
      ∑ d ∈ m.divisors.filter (fun d => j ∣ d), (-1 : ℝ) ^ d.primeFactors.card =
        ∑ t ∈ (m.primeFactors \ j.primeFactors).powerset,
          (-1 : ℝ) ^ j.primeFactors.card * (-1 : ℝ) ^ t.card := by
    symm
    apply Finset.sum_bij (fun t _ => j * ∏ p ∈ t, p)
    · intro t ht
      have ht_sub : t ⊆ m.primeFactors \ j.primeFactors := Finset.mem_powerset.mp ht
      have hdisj : Disjoint j.primeFactors t :=
        Finset.disjoint_left.mpr (fun p hpj hpt => (Finset.mem_sdiff.mp (ht_sub hpt)).2 hpj)
      have hunion_sub : j.primeFactors ∪ t ⊆ m.primeFactors :=
        Finset.union_subset hsub_jm (fun p hp => (Finset.mem_sdiff.mp (ht_sub hp)).1)
      have hprod_eq : j * ∏ p ∈ t, p = ∏ p ∈ j.primeFactors ∪ t, p := by
        rw [Finset.prod_union hdisj, prod_primeFactors_eq_of_squarefree hj_sqf]
      have hdvd_m : j * ∏ p ∈ t, p ∣ m := by
        rw [hprod_eq, ← prod_primeFactors_eq_of_squarefree hm]
        exact Finset.prod_dvd_prod_of_subset _ _ id hunion_sub
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd_m, hm_ne⟩, dvd_mul_right j _⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht₁_sub : t₁ ⊆ m.primeFactors \ j.primeFactors := Finset.mem_powerset.mp ht₁
      have ht₂_sub : t₂ ⊆ m.primeFactors \ j.primeFactors := Finset.mem_powerset.mp ht₂
      have h1 : ∀ p ∈ t₁, p.Prime := fun p hp =>
        (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp (ht₁_sub hp)).1).1
      have h2 : ∀ p ∈ t₂, p.Prime := fun p hp =>
        (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp (ht₂_sub hp)).1).1
      have hmul : ∏ p ∈ t₁, p = ∏ p ∈ t₂, p := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hj_ne) heq
      have := congrArg Nat.primeFactors hmul
      rwa [primeFactors_prod_of_primes h1, primeFactors_prod_of_primes h2] at this
    · intro d hd
      have hd_div : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hjd : j ∣ d := (Finset.mem_filter.mp hd).2
      have hd_sqf : Squarefree d := hm.squarefree_of_dvd hd_div
      have hsub_jd : j.primeFactors ⊆ d.primeFactors := by
        intro p hp
        exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
          dvd_trans (Nat.mem_primeFactors.mp hp).2.1 hjd, hd_sqf.ne_zero⟩
      have hsub_dm : d.primeFactors ⊆ m.primeFactors := by
        intro p hp
        exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
          dvd_trans (Nat.mem_primeFactors.mp hp).2.1 hd_div, hm_ne⟩
      refine ⟨d.primeFactors \ j.primeFactors, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro p hp
        exact Finset.mem_sdiff.mpr ⟨hsub_dm (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
      · have hdisj : Disjoint j.primeFactors (d.primeFactors \ j.primeFactors) :=
          Finset.disjoint_sdiff
        have hunion : j.primeFactors ∪ (d.primeFactors \ j.primeFactors) = d.primeFactors :=
          Finset.union_sdiff_of_subset hsub_jd
        calc
          j * ∏ p ∈ d.primeFactors \ j.primeFactors, p
            = (∏ p ∈ j.primeFactors, p) * ∏ p ∈ d.primeFactors \ j.primeFactors, p := by
                rw [prod_primeFactors_eq_of_squarefree hj_sqf]
          _ = ∏ p ∈ j.primeFactors ∪ (d.primeFactors \ j.primeFactors), p := by
                rw [← Finset.prod_union hdisj]
          _ = ∏ p ∈ d.primeFactors, p := by rw [hunion]
          _ = d := prod_primeFactors_eq_of_squarefree hd_sqf
    · intro t ht
      have ht_sub : t ⊆ m.primeFactors \ j.primeFactors := Finset.mem_powerset.mp ht
      have ht_prime : ∀ p ∈ t, p.Prime := fun p hp =>
        (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp (ht_sub hp)).1).1
      have hprod_ne : (∏ p ∈ t, p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun p hp => (ht_prime p hp).ne_zero)
      have hdisj : Disjoint j.primeFactors t :=
        Finset.disjoint_left.mpr (fun p hpj hpt => (Finset.mem_sdiff.mp (ht_sub hpt)).2 hpj)
      rw [Nat.primeFactors_mul hj_ne hprod_ne, primeFactors_prod_of_primes ht_prime,
        Finset.card_union_of_disjoint hdisj, pow_add]
  rw [hbij, ← Finset.mul_sum, sum_powerset_neg_one_pow]
  have hsdiff_iff : m.primeFactors \ j.primeFactors = ∅ ↔ j = m := by
    constructor
    · intro hempty
      have hsub_mj : m.primeFactors ⊆ j.primeFactors := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have heq_pf : j.primeFactors = m.primeFactors := Finset.Subset.antisymm hsub_jm hsub_mj
      rw [← prod_primeFactors_eq_of_squarefree hj_sqf, ← prod_primeFactors_eq_of_squarefree hm, heq_pf]
    · intro heq
      subst heq
      simp
  by_cases h : j = m
  · rw [if_pos (hsdiff_iff.mpr h), if_pos h, mul_one]
  · rw [if_neg (fun hs => h (hsdiff_iff.mp hs)), if_neg h, mul_zero]

private lemma selberg_weight_boundedness {k W z d : ℕ} (hk : 1 ≤ k)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ W)
    (hd : d ∈ (Finset.Icc 1 z).filter (fun n => Squarefree n ∧ Nat.Coprime n W)) :
    selbergF k d *
      (∑ n ∈ ((Finset.Icc 1 z).filter (fun n => Squarefree n ∧ Nat.Coprime n W)).filter (fun n => d ∣ n),
        selbergG k n) ≤
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => Squarefree n ∧ Nat.Coprime n W),
        selbergG k n := by
  have hd_icc : 1 ≤ d ∧ d ≤ z := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  have hd_pos : 0 < d := hd_icc.1
  have hd_sqf : Squarefree d := (Finset.mem_filter.mp hd).2.1
  have hd_cop : Nat.Coprime d W := (Finset.mem_filter.mp hd).2.2
  set S : Finset ℕ := (Finset.Icc 1 z).filter (fun n => Squarefree n ∧ Nat.Coprime n W)
  set Sd : Finset ℕ := S.filter (fun n => d ∣ n)
  set M : Finset ℕ :=
    (Finset.Icc 1 (z / d)).filter (fun m => Squarefree m ∧ Nat.Coprime m W ∧ Nat.Coprime d m)
  have hSd_eq : ∑ n ∈ Sd, selbergG k n = selbergG k d * ∑ m ∈ M, selbergG k m := by
    rw [Finset.mul_sum]
    symm
    apply Finset.sum_bij (fun m _ => d * m)
    · intro m hm
      have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have hm_rest := (Finset.mem_filter.mp hm).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩,
        dvd_mul_right d m⟩
      · exact Nat.mul_pos hd_icc.1 hm_icc.1
      · exact le_trans (Nat.mul_le_mul_left d hm_icc.2) (Nat.mul_div_le z d)
      · exact squarefree_mul_of_coprime hd_sqf hm_rest.1 hm_rest.2.2
      · exact hd_cop.mul_left hm_rest.2.1
    · intro m₁ _ m₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hd_pos heq
    · intro n hn
      have hnS := (Finset.mem_filter.mp hn).1
      have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1
      have hn_rest := (Finset.mem_filter.mp hnS).2
      obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hn).2
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        omega
      have hm_le : m ≤ z / d :=
        (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hn_icc.2)
      have hm_sqf : Squarefree m := hn_rest.1.squarefree_of_dvd (dvd_mul_left m d)
      have hm_cop : Nat.Coprime m W := hn_rest.2.coprime_dvd_left (dvd_mul_left m d)
      have hdm : Nat.Coprime d m := by
        have hsq : Nat.gcd d m * Nat.gcd d m ∣ d * m :=
          mul_dvd_mul (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_right d m)
        exact Nat.isUnit_iff.mp (hn_rest.1 _ hsq)
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_sqf, hm_cop, hdm⟩, rfl⟩
    · intro m hm
      have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hdm : Nat.Coprime d m := (Finset.mem_filter.mp hm).2.2.2
      exact (selbergG_mul_of_coprime hd_pos.ne' hm_pos.ne' hdm).symm
  have hd_gt : ∀ p ∈ d.primeFactors, k < p := fun p hp =>
    lt_of_mem_primeFactors_of_coprime hW_primes hd_cop hp
  have hprod_eq :
      selbergF k d * (∑ n ∈ Sd, selbergG k n) =
        ∑ p ∈ d.divisors ×ˢ M, selbergG k (p.1 * p.2) := by
    rw [hSd_eq, ← mul_assoc, f_mul_selbergG_eq_sum_divisors hk hd_sqf hd_gt,
      Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p hp
    have he_div : p.1 ∣ d := (Nat.mem_divisors.mp (Finset.mem_product.mp hp).1).1
    have he_ne : p.1 ≠ 0 := fun h0 => by
      rw [h0, zero_dvd_iff] at he_div
      exact hd_pos.ne' he_div
    have hm_mem := (Finset.mem_product.mp hp).2
    have hm_pos : 0 < p.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
    have hdm : Nat.Coprime d p.2 := (Finset.mem_filter.mp hm_mem).2.2.2
    exact (selbergG_mul_of_coprime he_ne hm_pos.ne' (hdm.coprime_dvd_left he_div)).symm
  rw [hprod_eq]
  set I : Finset ℕ := (d.divisors ×ˢ M).image (fun p => p.1 * p.2)
  have hI_sum : ∑ p ∈ d.divisors ×ˢ M, selbergG k (p.1 * p.2) = ∑ n ∈ I, selbergG k n := by
    symm
    apply Finset.sum_image
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have he₁_div : p₁.1 ∣ d := (Nat.mem_divisors.mp (Finset.mem_product.mp hp₁).1).1
    have he₂_div : p₂.1 ∣ d := (Nat.mem_divisors.mp (Finset.mem_product.mp hp₂).1).1
    have hdm₁ : Nat.Coprime d p₁.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2.2.2
    have hdm₂ : Nat.Coprime d p₂.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2.2.2
    have h1 : p₁.1 = p₂.1 := by
      have hg1 := gcd_mul_eq_left_of_dvd_of_coprime he₁_div hdm₁
      have hg2 := gcd_mul_eq_left_of_dvd_of_coprime he₂_div hdm₂
      rw [← hg1, heq, hg2]
    have he₁_pos : 0 < p₁.1 := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_dvd_iff] at he₁_div
      exact hd_pos.ne' he₁_div
    have h2 : p₁.2 = p₂.2 := by
      rw [h1] at heq
      exact Nat.eq_of_mul_eq_mul_left (h1 ▸ he₁_pos) heq
    exact Prod.ext h1 h2
  rw [hI_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨⟨e, m⟩, hmem, rfl⟩ := Finset.mem_image.mp hn
    have he_div : e ∣ d := (Nat.mem_divisors.mp (Finset.mem_product.mp hmem).1).1
    have he_pos : 1 ≤ e := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_dvd_iff] at he_div
      exact hd_pos.ne' he_div
    have he_le : e ≤ d := Nat.le_of_dvd hd_pos he_div
    have hm_mem := (Finset.mem_product.mp hmem).2
    have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1
    have hm_rest := (Finset.mem_filter.mp hm_mem).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · exact Nat.mul_pos he_pos hm_icc.1
    · exact le_trans (Nat.mul_le_mul he_le hm_icc.2) (Nat.mul_div_le z d)
    · exact squarefree_mul_of_coprime (hd_sqf.squarefree_of_dvd he_div) hm_rest.1
        (hm_rest.2.2.coprime_dvd_left he_div)
    · exact (hd_cop.coprime_dvd_left he_div).mul_left hm_rest.2.1
  · intro n hn _
    unfold selbergG
    apply Finset.prod_nonneg
    intro p hp
    have hpk : (k : ℝ) < (p : ℝ) := by
      exact_mod_cast lt_of_mem_primeFactors_of_coprime hW_primes (Finset.mem_filter.mp hn).2.2 hp
    exact div_nonneg (Nat.cast_nonneg k) (by linarith)

private lemma selberg_optimal_weights {k W z : ℕ} (hk : 1 ≤ k) (hz1 : 1 ≤ z)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ W) :
    let S := (Finset.Icc 1 z).filter (fun n => Squarefree n ∧ Nat.Coprime n W)
    let G := ∑ n ∈ S, selbergG k n
    0 < G ∧ ∃ lam : ℕ → ℝ, lam 1 = 1 ∧ (∀ d, |lam d| ≤ 1) ∧
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) = 1 / G := by
  intro S G
  have h1_mem : 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz1⟩, squarefree_one, Nat.coprime_one_left _⟩
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hh_pos : ∀ n ∈ S, 0 < selbergH k n := fun n hn => by
    unfold selbergH
    apply Finset.prod_pos
    intro p hp
    have hpk : (k : ℝ) < (p : ℝ) := by
      exact_mod_cast lt_of_mem_primeFactors_of_coprime hW_primes (Finset.mem_filter.mp hn).2.2 hp
    exact div_pos (by linarith) hk_posR
  have hg_pos : ∀ n ∈ S, 0 < selbergG k n := fun n hn => by
    rw [← inv_selbergH_eq]
    exact inv_pos.mpr (hh_pos n hn)
  have hG_pos : 0 < G := by
    have hterm : selbergG k 1 ≤ G :=
      Finset.single_le_sum (fun n hn => (hg_pos n hn).le) h1_mem
    linarith [hg_pos 1 h1_mem]
  have hf_pos : ∀ d ∈ S, 0 < selbergF k d := fun d hd => by
    unfold selbergF
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    exact div_pos hd_pos (pow_pos hk_posR _)
  let lam : ℕ → ℝ := fun d =>
    if d ∈ S then
      ((-1 : ℝ) ^ d.primeFactors.card) * selbergF k d *
        (∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m) / G
    else 0
  refine ⟨hG_pos, lam, ?_, ?_, ?_⟩
  · simp only [lam, if_pos h1_mem]
    have hf1 : selbergF k 1 = 1 := by simp [selbergF]
    have hfilt1 : S.filter (fun m => 1 ∣ m) = S := by
      ext m
      simp
    rw [Nat.primeFactors_one, Finset.card_empty, pow_zero, hf1, hfilt1]
    field_simp [hG_pos.ne']
    rfl
  · intro d
    by_cases hd : d ∈ S
    · simp only [lam, if_pos hd]
      have hGd_nn : 0 ≤ ∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m :=
        Finset.sum_nonneg (fun m hm => (hg_pos m (Finset.mem_filter.mp hm).1).le)
      have hnum_nn : 0 ≤ selbergF k d * (∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m) :=
        mul_nonneg (hf_pos d hd).le hGd_nn
      have habs :
          |((-1 : ℝ) ^ d.primeFactors.card) * selbergF k d *
              (∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m) / G| =
            selbergF k d * (∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m) / G := by
        rw [abs_div, abs_of_pos hG_pos, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_of_nonneg hnum_nn]
      rw [habs, div_le_one hG_pos]
      exact selberg_weight_boundedness hk hW_primes hd
    · simp [lam, hd]
  · have hdiag :
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          lam d₁ * lam d₂ *
            ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) =
          ∑ n ∈ S, selbergH k n * (∑ d ∈ S.filter (fun d => n ∣ d), lam d / selbergF k d) ^ 2 := by
      have hstep :
          ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            lam d₁ * lam d₂ *
              ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) =
            ∑ d₁ ∈ S, ∑ d₂ ∈ S,
              (lam d₁ / selbergF k d₁) * (lam d₂ / selbergF k d₂) *
                ∑ n ∈ S, if n ∣ d₁ ∧ n ∣ d₂ then selbergH k n else 0 := by
        apply Finset.sum_congr rfl
        intro d₁ hd₁
        apply Finset.sum_congr rfl
        intro d₂ hd₂
        have hd₁_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
        have hd₂_pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
        have hg_sqf : Squarefree (Nat.gcd d₁ d₂) :=
          (Finset.mem_filter.mp hd₁).2.1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
        rw [lcm_density_eq hk hd₁_pos.ne' hd₂_pos.ne']
        have hrearr :
            lam d₁ * lam d₂ * (selbergF k (Nat.gcd d₁ d₂) / (selbergF k d₁ * selbergF k d₂)) =
              (lam d₁ / selbergF k d₁) * (lam d₂ / selbergF k d₂) * selbergF k (Nat.gcd d₁ d₂) := by
          ring
        rw [hrearr, f_eq_sum_divisors_h hk hg_sqf]
        congr 1
        have hdiv_eq : (Nat.gcd d₁ d₂).divisors = S.filter (fun n => n ∣ d₁ ∧ n ∣ d₂) := by
          ext n
          simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq,
            Nat.gcd_ne_zero_left hd₁_pos.ne', not_false_eq_true, and_true,
            Finset.mem_filter, S, Finset.mem_Icc]
          constructor
          · rintro ⟨hn1, hn2⟩
            have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by
              rw [h0, zero_dvd_iff] at hn1; exact hd₁_pos.ne' hn1)
            have hn_le : n ≤ z := le_trans (Nat.le_of_dvd hd₁_pos hn1)
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
            have hn_sqf : Squarefree n := (Finset.mem_filter.mp hd₁).2.1.squarefree_of_dvd hn1
            have hn_cop : Nat.Coprime n W :=
              (Finset.mem_filter.mp hd₁).2.2.coprime_dvd_left hn1
            exact ⟨⟨⟨hn_pos, hn_le⟩, hn_sqf, hn_cop⟩, hn1, hn2⟩
          · rintro ⟨_, hn1, hn2⟩
            exact ⟨hn1, hn2⟩
        rw [hdiv_eq, Finset.sum_filter]
      rw [hstep]
      calc
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            (lam d₁ / selbergF k d₁) * (lam d₂ / selbergF k d₂) *
              (∑ n ∈ S, if n ∣ d₁ ∧ n ∣ d₂ then selbergH k n else 0)
          = ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ n ∈ S,
              if n ∣ d₁ ∧ n ∣ d₂ then
                (lam d₁ / selbergF k d₁) * (lam d₂ / selbergF k d₂) * selbergH k n
              else 0 := by
            apply Finset.sum_congr rfl
            intro d₁ _
            apply Finset.sum_congr rfl
            intro d₂ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n _
            split_ifs <;> ring
        _ = ∑ d₁ ∈ S, ∑ n ∈ S, ∑ d₂ ∈ S,
              if n ∣ d₁ ∧ n ∣ d₂ then
                (lam d₁ / selbergF k d₁) * (lam d₂ / selbergF k d₂) * selbergH k n
              else 0 := by
            apply Finset.sum_congr rfl
            intro d₁ _
            rw [Finset.sum_comm]
        _ = ∑ n ∈ S, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
              if n ∣ d₁ ∧ n ∣ d₂ then
                (lam d₁ / selbergF k d₁) * (lam d₂ / selbergF k d₂) * selbergH k n
              else 0 := by
            rw [Finset.sum_comm]
        _ = ∑ n ∈ S, selbergH k n * (∑ d ∈ S.filter (fun d => n ∣ d), lam d / selbergF k d) ^ 2 := by
            apply Finset.sum_congr rfl
            intro n _
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            simp only [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro d₁ _
            by_cases h1 : n ∣ d₁
            · simp only [h1, true_and, if_true, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro d₂ _
              by_cases h2 : n ∣ d₂
              · simp only [h2, if_true]; ring
              · simp [h2]
            · simp [h1]
    have hy_eval :
        ∀ n ∈ S,
          ∑ d ∈ S.filter (fun d => n ∣ d), lam d / selbergF k d =
            ((-1 : ℝ) ^ n.primeFactors.card) * selbergG k n / G := by
      intro n hn
      have hterm_eq :
          ∑ d ∈ S.filter (fun d => n ∣ d), lam d / selbergF k d =
            (∑ d ∈ S.filter (fun d => n ∣ d),
              ((-1 : ℝ) ^ d.primeFactors.card) *
                (∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m)) / G := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro d hd
        have hdS : d ∈ S := (Finset.mem_filter.mp hd).1
        have hfd : selbergF k d ≠ 0 := (hf_pos d hdS).ne'
        simp only [lam, if_pos hdS]
        field_simp [hfd, hG_pos.ne']
      rw [hterm_eq]
      congr 1
      calc
        ∑ d ∈ S.filter (fun d => n ∣ d),
            ((-1 : ℝ) ^ d.primeFactors.card) *
              (∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m)
          = ∑ d ∈ S, ∑ m ∈ S,
              if n ∣ d ∧ d ∣ m then ((-1 : ℝ) ^ d.primeFactors.card) * selbergG k m else 0 := by
            simp only [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro d _
            by_cases hnd : n ∣ d
            · simp only [hnd, true_and, if_true, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro m _
              split_ifs <;> ring
            · simp [hnd]
        _ = ∑ m ∈ S, ∑ d ∈ S,
              if n ∣ d ∧ d ∣ m then ((-1 : ℝ) ^ d.primeFactors.card) * selbergG k m else 0 := by
            rw [Finset.sum_comm]
        _ = ∑ m ∈ S, if n = m then ((-1 : ℝ) ^ n.primeFactors.card) * selbergG k m else 0 := by
            apply Finset.sum_congr rfl
            intro m hm
            by_cases hnm : n ∣ m
            · have hm_sqf : Squarefree m := (Finset.mem_filter.mp hm).2.1
              have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
              have hinner_eq :
                  (∑ d ∈ S, if n ∣ d ∧ d ∣ m then ((-1 : ℝ) ^ d.primeFactors.card) * selbergG k m else 0) =
                    (∑ d ∈ m.divisors.filter (fun d => n ∣ d), (-1 : ℝ) ^ d.primeFactors.card) * selbergG k m := by
                rw [Finset.sum_mul, ← Finset.sum_filter]
                apply Finset.sum_congr _ (fun _ _ => rfl)
                ext d
                simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, hm_pos.ne',
                  not_false_eq_true, and_true, S, Finset.mem_Icc]
                constructor
                · rintro ⟨_, hnd, hdm⟩
                  exact ⟨hdm, hnd⟩
                · rintro ⟨hdm, hnd⟩
                  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by
                    rw [h0, zero_dvd_iff] at hdm; exact hm_pos.ne' hdm)
                  have hd_le : d ≤ z := le_trans (Nat.le_of_dvd hm_pos hdm)
                    (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
                  have hd_sqf : Squarefree d := hm_sqf.squarefree_of_dvd hdm
                  have hd_cop : Nat.Coprime d W :=
                    (Finset.mem_filter.mp hm).2.2.coprime_dvd_left hdm
                  exact ⟨⟨⟨hd_pos, hd_le⟩, hd_sqf, hd_cop⟩, hnd, hdm⟩
              rw [hinner_eq, sum_divisors_between_neg_one_pow hm_sqf hnm]
              split_ifs <;> ring
            · have hne : n ≠ m := fun heq => hnm (heq ▸ dvd_rfl)
              rw [if_neg hne]
              apply Finset.sum_eq_zero
              intro d _
              rw [if_neg]
              rintro ⟨hnd, hdm⟩
              exact hnm (dvd_trans hnd hdm)
        _ = ((-1 : ℝ) ^ n.primeFactors.card) * selbergG k n := by
            simp [hn]
    rw [hdiag]
    have hsum_step :
        ∑ n ∈ S, selbergH k n * (∑ d ∈ S.filter (fun d => n ∣ d), lam d / selbergF k d) ^ 2 =
          ∑ n ∈ S, selbergG k n / G ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hy_eval n hn]
      have hhn_ne : selbergH k n ≠ 0 := (hh_pos n hn).ne'
      have hmul : selbergH k n * selbergG k n = 1 := by
        rw [← inv_selbergH_eq]
        exact mul_inv_cancel₀ hhn_ne
      have hneg_sq : ((-1 : ℝ) ^ n.primeFactors.card) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc
        selbergH k n * (((-1 : ℝ) ^ n.primeFactors.card) * selbergG k n / G) ^ 2
          = (selbergH k n * selbergG k n) * ((-1 : ℝ) ^ n.primeFactors.card) ^ 2 *
              (selbergG k n / G ^ 2) := by ring
        _ = selbergG k n / G ^ 2 := by rw [hmul, hneg_sq]; ring
    rw [hsum_step, ← Finset.sum_div]
    field_simp [hG_pos.ne']
    rfl

/-! ## Section 4: General k-dimensional Mertens lower bound for G_k(z) -/

private lemma bernoulli_local_bound {k p : ℕ} (hk : 1 ≤ k) (hkp : k < p) :
    (1 + 1 / (p : ℝ)) ^ k - 1 ≤ (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hk_lt_p : (k : ℝ) < (p : ℝ) := by exact_mod_cast hkp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have h1_div_p_le : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 hp_pos.le
  have hbern : 1 + (k : ℝ) * (-(1 / (p : ℝ))) ≤ (1 + (-(1 / (p : ℝ)))) ^ k :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / (p : ℝ))) k
  have hbern' : 1 - (k : ℝ) / (p : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ k := by
    have h1 : 1 + (k : ℝ) * (-(1 / (p : ℝ))) = 1 - (k : ℝ) / (p : ℝ) := by ring
    have h2 : 1 + (-(1 / (p : ℝ))) = 1 - 1 / (p : ℝ) := by ring
    rw [h1, h2] at hbern
    exact hbern
  have hpos_pow : 0 ≤ (1 + 1 / (p : ℝ)) ^ k := by positivity
  have hmul : (1 - (k : ℝ) / (p : ℝ)) * (1 + 1 / (p : ℝ)) ^ k ≤ 1 := by
    calc
      (1 - (k : ℝ) / (p : ℝ)) * (1 + 1 / (p : ℝ)) ^ k
          ≤ (1 - 1 / (p : ℝ)) ^ k * (1 + 1 / (p : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_right hbern' hpos_pow
      _ = ((1 - 1 / (p : ℝ)) * (1 + 1 / (p : ℝ))) ^ k := (mul_pow _ _ k).symm
      _ = (1 - 1 / (p : ℝ) ^ 2) ^ k := by ring
      _ ≤ 1 ^ k := by
            apply pow_le_pow_left₀
            · have : 1 / (p : ℝ) ^ 2 ≤ 1 := by
                rw [div_le_one (pow_pos hp_pos 2)]
                nlinarith
              linarith
            · have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 := by positivity
              linarith
      _ = 1 := one_pow k
  have hden_pos : 0 < 1 - (k : ℝ) / (p : ℝ) := by
    have : (k : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hk_lt_p
    linarith
  have hle : (1 + 1 / (p : ℝ)) ^ k ≤ 1 / (1 - (k : ℝ) / (p : ℝ)) := by
    rw [le_div_iff₀ hden_pos, mul_comm]
    exact hmul
  have hident : 1 / (1 - (k : ℝ) / (p : ℝ)) - 1 = (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
    have hpk_ne : (p : ℝ) - (k : ℝ) ≠ 0 := by linarith
    field_simp [hp_pos.ne', hpk_ne]
    ring
  linarith

private lemma finset_lcm_mul_of_coprime {k : ℕ} {p d' : ℕ} (hcop : Nat.Coprime p d')
    {a b : Fin k → ℕ} (ha : ∀ i, a i ∣ p) (hb : ∀ i, b i ∣ d') :
    Finset.univ.lcm (fun i => a i * b i) = Finset.univ.lcm a * Finset.univ.lcm b := by
  have hcop_lcm : Nat.Coprime (Finset.univ.lcm a) (Finset.univ.lcm b) := by
    have hla : Finset.univ.lcm a ∣ p := Finset.lcm_dvd (fun i _ => ha i)
    have hlb : Finset.univ.lcm b ∣ d' := Finset.lcm_dvd (fun i _ => hb i)
    exact (hcop.coprime_dvd_left hla).coprime_dvd_right hlb
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun i _ => ?_
    exact mul_dvd_mul (Finset.dvd_lcm (Finset.mem_univ i)) (Finset.dvd_lcm (Finset.mem_univ i))
  · apply hcop_lcm.mul_dvd_of_dvd_of_dvd
    · refine Finset.lcm_dvd fun i _ => ?_
      exact dvd_trans (dvd_mul_right (a i) (b i)) (Finset.dvd_lcm (f := fun i => a i * b i) (Finset.mem_univ i))
    · refine Finset.lcm_dvd fun i _ => ?_
      exact dvd_trans (dvd_mul_left (b i) (a i)) (Finset.dvd_lcm (f := fun i => a i * b i) (Finset.mem_univ i))

private lemma lcm_tuples_sum_eq_prod {k : ℕ} {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    let d := ∏ p ∈ t, p
    ∑ a ∈ (Fintype.piFinset (fun _ : Fin k => d.divisors)).filter (fun a => Finset.univ.lcm a = d),
      ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) =
    ∏ p ∈ t, ((1 + 1 / (p : ℝ)) ^ k - 1) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.divisors_one]
    have hfilt :
        (Fintype.piFinset (fun _ : Fin k => ({1} : Finset ℕ))).filter
            (fun a => Finset.univ.lcm a = 1) = {fun _ => 1} := by
      ext a
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro ⟨ha, _⟩
        funext i
        exact ha i
      · rintro rfl
        refine ⟨fun _ => rfl, ?_⟩
        apply Nat.dvd_one.mp
        exact Finset.lcm_dvd (fun _ _ => dvd_rfl)
    rw [hfilt, Finset.sum_singleton]
    simp
  | insert p s hps ih =>
    have hp : p.Prime := ht p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => ht q (Finset.mem_insert_of_mem hq)
    set d' := ∏ q ∈ s, q
    have hd'_ne : d' ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hs q hq).ne_zero)
    have hd'_pos : 0 < d' := Nat.pos_of_ne_zero hd'_ne
    have hcop : Nat.Coprime p d' := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := hs q hq
      have hpq : p ≠ q := fun h => hps (h ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => hpq ((hq_prime.dvd_iff_eq hp.ne_one).mp hdvd).symm)
    have hd_eq : ∏ q ∈ insert p s, q = p * d' := Finset.prod_insert hps
    have hpd_ne : p * d' ≠ 0 := mul_ne_zero hp.ne_zero hd'_ne
    set F : ℕ → Finset (Fin k → ℕ) := fun n =>
      (Fintype.piFinset (fun _ : Fin k => n.divisors)).filter (fun a => Finset.univ.lcm a = n)
    change ∑ a ∈ F (∏ q ∈ insert p s, q), ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) =
      ∏ q ∈ insert p s, ((1 + 1 / (q : ℝ)) ^ k - 1)
    rw [hd_eq, Finset.prod_insert hps, ← ih hs]
    set NE : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powerset.filter Finset.Nonempty
    let φ : Finset (Fin k) → (Fin k → ℕ) → (Fin k → ℕ) :=
      fun J a i => if i ∈ J then p * a i else a i
    have hmem_F : ∀ {n} {a : Fin k → ℕ}, n ≠ 0 →
        (a ∈ F n ↔ (∀ i : Fin k, a i ∣ n) ∧ Finset.univ.lcm a = n) := by
      intro n a hn
      simp only [F, Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors, ne_eq, hn,
        not_false_eq_true, and_true]
    have hnot_dvd_of_mem : ∀ a ∈ F d', ∀ i : Fin k, ¬ (p ∣ a i) := by
      intro a ha i hpa
      have hai : a i ∣ d' := ((hmem_F hd'_ne).mp ha).1 i
      have h1 : p ∣ Nat.gcd p d' := Nat.dvd_gcd dvd_rfl (dvd_trans hpa hai)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    have hdecomp : F (p * d') = NE.biUnion (fun J => (F d').image (φ J)) := by
      ext a
      rw [hmem_F hpd_ne, Finset.mem_biUnion]
      constructor
      · rintro ⟨ha_dvd, ha_lcm⟩
        set J : Finset (Fin k) := Finset.univ.filter (fun i => p ∣ a i)
        have hJ_ne : J.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall : ∀ i : Fin k, a i ∣ d' := by
            intro i
            have hnp : ¬ (p ∣ a i) := by
              intro hpai
              have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpai⟩
              rw [hempty] at hiJ
              exact Finset.notMem_empty i hiJ
            exact (hp.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_left (ha_dvd i)
          have hpd_dvd : p * d' ∣ d' := ha_lcm ▸ Finset.lcm_dvd (fun i _ => hall i)
          have hle : p * d' ≤ d' := Nat.le_of_dvd hd'_pos hpd_dvd
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        let a' : Fin k → ℕ := fun i => if i ∈ J then a i / p else a i
        have ha'_eq : φ J a' = a := by
          funext i
          dsimp [φ, a']
          by_cases hi : i ∈ J
          · simp only [if_pos hi]
            exact Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
          · simp only [if_neg hi]
        have ha'_dvd : ∀ i : Fin k, a' i ∣ d' := by
          intro i
          dsimp [a']
          by_cases hi : i ∈ J
          · simp only [if_pos hi]
            have hpai : p ∣ a i := (Finset.mem_filter.mp hi).2
            have h1 : p * (a i / p) ∣ p * d' := by
              rw [Nat.mul_div_cancel' hpai]
              exact ha_dvd i
            exact (mul_dvd_mul_iff_left hp.ne_zero).mp h1
          · simp only [if_neg hi]
            have hnp : ¬ (p ∣ a i) := fun hpai => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpai⟩)
            exact (hp.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_left (ha_dvd i)
        have ha'_lcm : Finset.univ.lcm a' = d' := by
          let u : Fin k → ℕ := fun i => if i ∈ J then p else 1
          have hu_dvd : ∀ i, u i ∣ p := fun i => by dsimp [u]; split_ifs <;> simp
          have hu_lcm : Finset.univ.lcm u = p := by
            apply Nat.dvd_antisymm
            · exact Finset.lcm_dvd (fun i _ => hu_dvd i)
            · rcases hJ_ne with ⟨i₀, hi₀⟩
              have : u i₀ = p := if_pos hi₀
              rw [← this]
              exact Finset.dvd_lcm (Finset.mem_univ i₀)
          have hmul : (fun i => u i * a' i) = a := by
            funext i
            rw [← ha'_eq]
            dsimp [u, φ]
            split_ifs <;> simp
          have hlcm := finset_lcm_mul_of_coprime hcop hu_dvd ha'_dvd
          rw [hmul, ha_lcm, hu_lcm] at hlcm
          exact Nat.eq_of_mul_eq_mul_left hp.pos hlcm.symm
        refine ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ J), hJ_ne⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨a', (hmem_F hd'_ne).mpr ⟨ha'_dvd, ha'_lcm⟩, ha'_eq⟩
      · rintro ⟨J, hJ, ha_img⟩
        rcases Finset.mem_filter.mp hJ with ⟨_, hJ_ne⟩
        rcases Finset.mem_image.mp ha_img with ⟨a', ha', rfl⟩
        rcases (hmem_F hd'_ne).mp ha' with ⟨ha'_dvd, ha'_lcm⟩
        refine ⟨fun i => ?_, ?_⟩
        · dsimp [φ]
          split_ifs
          · exact mul_dvd_mul_left p (ha'_dvd i)
          · exact dvd_mul_of_dvd_right (ha'_dvd i) p
        · let u : Fin k → ℕ := fun i => if i ∈ J then p else 1
          have hu_dvd : ∀ i, u i ∣ p := fun i => by dsimp [u]; split_ifs <;> simp
          have hu_lcm : Finset.univ.lcm u = p := by
            apply Nat.dvd_antisymm
            · exact Finset.lcm_dvd (fun i _ => hu_dvd i)
            · rcases hJ_ne with ⟨i₀, hi₀⟩
              have : u i₀ = p := if_pos hi₀
              rw [← this]
              exact Finset.dvd_lcm (Finset.mem_univ i₀)
          have hmul : (fun i => u i * a' i) = φ J a' := by
            funext i
            dsimp [u, φ]
            split_ifs <;> simp
          have hlcm := finset_lcm_mul_of_coprime hcop hu_dvd ha'_dvd
          rw [hmul, hu_lcm, ha'_lcm] at hlcm
          exact hlcm
    have hdisj : Set.PairwiseDisjoint (NE : Set (Finset (Fin k))) (fun J => (F d').image (φ J)) := by
      intro J₁ _ J₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨a₂, ha₂, hEq⟩
      apply hne
      ext i
      have hval := congrFun hEq i
      dsimp [φ] at hval
      constructor
      · intro hi1
        by_contra hi2
        rw [if_pos hi1, if_neg hi2] at hval
        exact hnot_dvd_of_mem a₂ ha₂ i ⟨a₁ i, hval⟩
      · intro hi2
        by_contra hi1
        rw [if_neg hi1, if_pos hi2] at hval
        exact hnot_dvd_of_mem a₁ ha₁ i ⟨a₂ i, hval.symm⟩
    have hinj : ∀ J ∈ NE, Set.InjOn (φ J) (F d') := by
      intro J _ a₁ _ a₂ _ hEq
      funext i
      have hval := congrFun hEq i
      dsimp [φ] at hval
      split_ifs at hval with hi
      · exact Nat.eq_of_mul_eq_mul_left hp.pos hval
      · exact hval
    rw [hdecomp, Finset.sum_biUnion hdisj]
    have hterm :
        ∀ J ∈ NE,
          ∑ a ∈ (F d').image (φ J), ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) =
            (1 / (p : ℝ)) ^ J.card * ∑ a ∈ F d', ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) := by
      intro J hJ
      rw [Finset.sum_image (hinj J hJ), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have hprod :
          ∏ i : Fin k, (1 : ℝ) / ((φ J a i : ℕ) : ℝ) =
            (∏ i : Fin k, if i ∈ J then (1 / (p : ℝ)) else 1) *
              ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        dsimp [φ]
        split_ifs
        · push_cast; ring
        · ring
      rw [hprod]
      congr 1
      rw [← Finset.prod_filter, Finset.prod_const]
      congr 2
      ext i
      simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    have hpowerset_sum :
        ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (1 / (p : ℝ)) ^ J.card =
          (1 + 1 / (p : ℝ)) ^ k := by
      have h1 :
          ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (1 / (p : ℝ)) ^ J.card =
            ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, ∏ _i ∈ J, (1 / (p : ℝ)) := by
        apply Finset.sum_congr rfl
        intro J _
        rw [Finset.prod_const]
      rw [h1, ← Finset.prod_one_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hNE_eq : NE = (Finset.univ : Finset (Fin k)).powerset.erase ∅ := by
      ext J
      simp [NE, Finset.nonempty_iff_ne_empty]
    have hempty_mem : (∅ : Finset (Fin k)) ∈ (Finset.univ : Finset (Fin k)).powerset :=
      Finset.empty_mem_powerset _
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin k)).powerset
      (fun J => (1 / (p : ℝ)) ^ J.card) hempty_mem
    rw [Finset.card_empty, pow_zero] at hadd
    rw [hNE_eq]
    linarith

private lemma kpow_selberg_bound {k W z : ℕ} (hk : 1 ≤ k)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ W) :
    let M := Nat.floor ((z : ℝ) ^ (1 / (k : ℝ)))
    let A := (Finset.Icc 1 M).filter (fun a => Squarefree a ∧ Nat.Coprime a W)
    let S := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d W)
    (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ k ≤ ∑ d ∈ S, selbergG k d := by
  intro M A S
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hMk_le : M ^ k ≤ z := by
    have hM_le : (M : ℝ) ≤ (z : ℝ) ^ (1 / (k : ℝ)) := Nat.floor_le (by positivity)
    have hpow : (M : ℝ) ^ k ≤ ((z : ℝ) ^ (1 / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le k
    have hrpow : ((z : ℝ) ^ (1 / (k : ℝ))) ^ k = (z : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg z)]
      have h1 : (1 / (k : ℝ)) * (k : ℝ) = 1 := one_div_mul_cancel hk_posR.ne'
      rw [h1, Real.rpow_one]
    rw [hrpow] at hpow
    exact_mod_cast hpow
  have hpow_eq :
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ k =
        ∑ a ∈ Fintype.piFinset (fun _ : Fin k => A), ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) := by
    rw [← Finset.prod_univ_sum (t := fun _ : Fin k => A) (f := fun _ a => (1 : ℝ) / (a : ℝ))]
    simp [Finset.prod_const]
  rw [hpow_eq]
  have hmaps : ∀ a ∈ Fintype.piFinset (fun _ : Fin k => A), Finset.univ.lcm a ∈ S := by
    intro a ha
    have hai : ∀ i : Fin k, a i ∈ A := fun i => Fintype.mem_piFinset.mp ha i
    have hprod_pos : 0 < ∏ i : Fin k, a i :=
      Finset.prod_pos (fun i _ => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hai i)).1).1)
    have hlcm_dvd_prod : Finset.univ.lcm a ∣ ∏ i : Fin k, a i :=
      Finset.lcm_dvd (fun i _ => Finset.dvd_prod_of_mem a (Finset.mem_univ i))
    have hlcm_pos : 1 ≤ Finset.univ.lcm a := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_dvd_iff] at hlcm_dvd_prod
      exact hprod_pos.ne' hlcm_dvd_prod
    have hlcm_le : Finset.univ.lcm a ≤ z := by
      calc
        Finset.univ.lcm a ≤ ∏ i : Fin k, a i := Nat.le_of_dvd hprod_pos hlcm_dvd_prod
        _ ≤ ∏ _i : Fin k, M :=
            Finset.prod_le_prod' (fun i _ => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hai i)).1).2)
        _ = M ^ k := by simp [Finset.prod_const]
        _ ≤ z := hMk_le
    have hlcm_sqf : Squarefree (Finset.univ.lcm a) :=
      squarefree_finset_lcm Finset.univ a (fun i _ => (Finset.mem_filter.mp (hai i)).2.1)
    have hlcm_cop : Nat.Coprime (Finset.univ.lcm a) W := by
      have hprod_cop : Nat.Coprime (∏ i : Fin k, a i) W :=
        Nat.Coprime.prod_left (fun i _ => (Finset.mem_filter.mp (hai i)).2.2)
      exact hprod_cop.coprime_dvd_left hlcm_dvd_prod
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlcm_pos, hlcm_le⟩, hlcm_sqf, hlcm_cop⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro d hd
  rcases Finset.mem_filter.mp hd with ⟨_, hd_sqf, hd_cop⟩
  have hd_ne : d ≠ 0 := hd_sqf.ne_zero
  have hsub :
      (Fintype.piFinset (fun _ : Fin k => A)).filter (fun a => Finset.univ.lcm a = d) ⊆
        (Fintype.piFinset (fun _ : Fin k => d.divisors)).filter (fun a => Finset.univ.lcm a = d) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨_, hlcm⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hlcm⟩
    exact Nat.mem_divisors.mpr ⟨hlcm ▸ Finset.dvd_lcm (Finset.mem_univ i), hd_ne⟩
  have hle1 :
      ∑ a ∈ (Fintype.piFinset (fun _ : Fin k => A)).filter (fun a => Finset.univ.lcm a = d),
          ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) ≤
        ∑ a ∈ (Fintype.piFinset (fun _ : Fin k => d.divisors)).filter (fun a => Finset.univ.lcm a = d),
          ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro a _ _
    exact Finset.prod_nonneg (fun i _ => by positivity)
  have hprod_d : ∏ p ∈ d.primeFactors, p = d := prod_primeFactors_eq_of_squarefree hd_sqf
  have heval :
      ∑ a ∈ (Fintype.piFinset (fun _ : Fin k => d.divisors)).filter (fun a => Finset.univ.lcm a = d),
          ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) =
        ∏ p ∈ d.primeFactors, ((1 + 1 / (p : ℝ)) ^ k - 1) := by
    have h := lcm_tuples_sum_eq_prod (k := k) (t := d.primeFactors)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    simpa [hprod_d] using h
  have hle2 :
      ∏ p ∈ d.primeFactors, ((1 + 1 / (p : ℝ)) ^ k - 1) ≤ selbergG k d := by
    unfold selbergG
    apply Finset.prod_le_prod
    · intro p _
      have : (1 : ℝ) ≤ (1 + 1 / (p : ℝ)) ^ k :=
        one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
      linarith
    · intro p hp
      exact bernoulli_local_bound hk (lt_of_mem_primeFactors_of_coprime hW_primes hd_cop hp)
  exact le_trans hle1 (heval.le.trans hle2)

private lemma exists_squarefree_mul_sq (n : ℕ) (hn : 0 < n) :
    ∃ a s : ℕ, Squarefree a ∧ 1 ≤ s ∧ n = a * s ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsq : Squarefree n
    · exact ⟨n, 1, hsq, le_rfl, by ring⟩
    · rw [Squarefree] at hsq
      push Not at hsq
      rcases hsq with ⟨d, hdvd, hnu⟩
      have hd_ne0 : d ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_dvd_iff] at hdvd
        omega
      have hd_ne1 : d ≠ 1 := fun h1 => hnu (by simp [h1])
      have hd2 : 2 ≤ d := by omega
      rcases hdvd with ⟨m, rfl⟩
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        simp at hn
      have hdd : 4 ≤ d * d := by nlinarith
      have hm_lt : m < d * d * m := by nlinarith
      rcases ih m hm_lt hm_pos with ⟨a, s, ha, hs, rfl⟩
      refine ⟨a, d * s, ha, by nlinarith, ?_⟩
      ring

private lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ s ∈ Finset.Icc 1 M, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 := by
  suffices h : ∀ n : ℕ, 1 ≤ n → ∑ s ∈ Finset.Icc 1 n, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have h1 := h M hM
      have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have ihm := ih hm
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hstep : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        have hdiff : (1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          field_simp [hm_pos.ne', hm1_pos.ne']
          ring
        rw [hdiff, div_le_div_iff₀ (pow_pos hm1_pos 2) (mul_pos hm_pos hm1_pos)]
        nlinarith
      push_cast
      linarith

private lemma harmonic_coprime_le_two_mul_squarefree (W M : ℕ) :
    ∑ n ∈ (Finset.Icc 1 M).filter (fun n => Nat.Coprime n W), (1 : ℝ) / (n : ℝ) ≤
      2 * ∑ a ∈ (Finset.Icc 1 M).filter (fun a => Squarefree a ∧ Nat.Coprime a W),
        (1 : ℝ) / (a : ℝ) := by
  classical
  set B := (Finset.Icc 1 M).filter (fun n => Nat.Coprime n W)
  set A := (Finset.Icc 1 M).filter (fun a => Squarefree a ∧ Nat.Coprime a W)
  have hex : ∀ n ∈ B, ∃ p ∈ A ×ˢ Finset.Icc 1 M, p.1 * p.2 ^ 2 = n := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hncop⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnM⟩
    rcases exists_squarefree_mul_sq n (by omega) with ⟨a, s, ha_sqf, hs1, hEq⟩
    have ha1 : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      simp at hEq
      omega
    have haM : a ≤ M := by
      have : a ≤ a * s ^ 2 := Nat.le_mul_of_pos_right a (by positivity)
      omega
    have hsM : s ≤ M := by
      have h1 : s ≤ s ^ 2 := by nlinarith
      have h2 : s ^ 2 ≤ a * s ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have ha_cop : Nat.Coprime a W := hncop.coprime_dvd_left ⟨s ^ 2, hEq⟩
    refine ⟨(a, s), Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ⟨hs1, hsM⟩⟩, hEq.symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haM⟩, ha_sqf, ha_cop⟩
  let φ : ℕ → ℕ × ℕ := fun n =>
    if h : n ∈ B then Classical.choose (hex n h) else (0, 0)
  have hφ_mem : ∀ n ∈ B, φ n ∈ A ×ˢ Finset.Icc 1 M := fun n hn => by
    simp only [φ, dif_pos hn]
    exact (Classical.choose_spec (hex n hn)).1
  have hφ_eq : ∀ n ∈ B, (φ n).1 * (φ n).2 ^ 2 = n := fun n hn => by
    simp only [φ, dif_pos hn]
    exact (Classical.choose_spec (hex n hn)).2
  have hφ_inj : Set.InjOn φ B := by
    intro n₁ hn₁ n₂ hn₂ hEq
    have h1 := hφ_eq n₁ hn₁
    have h2 := hφ_eq n₂ hn₂
    rw [hEq] at h1
    omega
  have hstep1 : ∑ n ∈ B, (1 : ℝ) / (n : ℝ) =
      ∑ p ∈ B.image φ, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := by
    rw [Finset.sum_image hφ_inj]
    apply Finset.sum_congr rfl
    intro n hn
    have hnat : ((φ n).1 * (φ n).2 ^ 2 : ℝ) = (n : ℝ) := by exact_mod_cast hφ_eq n hn
    rw [← hnat]
  have hsub : B.image φ ⊆ A ×ˢ Finset.Icc 1 M := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
    exact hφ_mem n hn
  have hstep2 : ∑ p ∈ B.image φ, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) ≤
      ∑ p ∈ A ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    positivity
  have hstep3 : ∑ p ∈ A ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) =
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ s ∈ Finset.Icc 1 M, (1 : ℝ) / (s : ℝ) ^ 2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hA_nn : 0 ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg (fun a _ => by positivity)
  calc
    ∑ n ∈ B, (1 : ℝ) / (n : ℝ)
      = ∑ p ∈ B.image φ, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := hstep1
    _ ≤ ∑ p ∈ A ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := hstep2
    _ = (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ s ∈ Finset.Icc 1 M, (1 : ℝ) / (s : ℝ) ^ 2) := hstep3
    _ ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M) hA_nn
    _ = 2 * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by ring

private lemma log_le_harmonic (K : ℕ) :
    Real.log ((K : ℝ) + 1) ≤ ∑ m ∈ Finset.range K, (1 : ℝ) / ((m : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog_step : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
      have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']
        ring
      linarith
    rw [Real.log_div hk2_pos.ne' hk1_pos.ne'] at hlog_step
    have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

private lemma ap_harmonic_lower_bound {W M : ℕ} (hW : 0 < W) :
    (1 / (W : ℝ)) * Real.log (((M / W : ℕ) : ℝ) + 1) ≤
      ∑ n ∈ (Finset.Icc 1 M).filter (fun n => Nat.Coprime n W), (1 : ℝ) / (n : ℝ) := by
  set K := M / W
  set B := (Finset.Icc 1 M).filter (fun n => Nat.Coprime n W)
  let g : ℕ → ℕ := fun m => W * m + 1
  have hg_inj : Set.InjOn g (Finset.range K) := by
    intro m₁ _ m₂ _ hEq
    dsimp [g] at hEq
    have hmul : W * m₁ = W * m₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hW hmul
  have hg_sub : (Finset.range K).image g ⊆ B := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
    dsimp [g]
    have hmK : m < K := Finset.mem_range.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · have h1 : W * m + 1 ≤ W * (m + 1) := by nlinarith
      have h2 : W * (m + 1) ≤ W * K := Nat.mul_le_mul_left W hmK
      have h3 : W * K ≤ M := Nat.mul_div_le M W
      omega
    · rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      have hd1 : Nat.gcd (W * m + 1) W ∣ W * m + 1 := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (W * m + 1) W ∣ W * m := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) m
      exact (Nat.dvd_add_right hd2).mp hd1
  have hstep1 : ∑ m ∈ Finset.range K, (1 : ℝ) / ((g m : ℕ) : ℝ) ≤ ∑ n ∈ B, (1 : ℝ) / (n : ℝ) := by
    have himg : ∑ n ∈ (Finset.range K).image g, (1 : ℝ) / (n : ℝ) =
        ∑ m ∈ Finset.range K, (1 : ℝ) / ((g m : ℕ) : ℝ) := Finset.sum_image hg_inj
    rw [← himg]
    apply Finset.sum_le_sum_of_subset_of_nonneg hg_sub
    intro n _ _
    positivity
  have hstep2 : (1 / (W : ℝ)) * ∑ m ∈ Finset.range K, (1 : ℝ) / ((m : ℝ) + 1) ≤
      ∑ m ∈ Finset.range K, (1 : ℝ) / ((g m : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    have hg_pos : (0 : ℝ) < ((g m : ℕ) : ℝ) := by dsimp [g]; positivity
    have hg_le : ((g m : ℕ) : ℝ) ≤ (W : ℝ) * ((m : ℝ) + 1) := by
      dsimp [g]
      have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
      push_cast
      nlinarith
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le hg_pos hg_le
  have hstep3 := mul_le_mul_of_nonneg_left (log_le_harmonic K) (by positivity : (0 : ℝ) ≤ 1 / (W : ℝ))
  exact le_trans hstep3 (le_trans hstep2 hstep1)

private lemma selberg_G_mertens_lower_bound {k W : ℕ} (hk : 1 ≤ k) (hW : 0 < W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      let z := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
      c * (Real.log ((N : ℝ) + 2)) ^ k ≤
        ∑ d ∈ (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          selbergG k d := by
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  refine ⟨(1 / (32 * (k : ℝ) * (W : ℝ))) ^ k, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (((2 * W ^ 2) ^ k) ^ 8)] with N hN
  set z := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  set M := Nat.floor ((z : ℝ) ^ (1 / (k : ℝ)))
  set K := M / W
  have hsqrt1 : ((2 * W ^ 2) ^ k) ^ 4 ≤ Nat.sqrt N := by
    apply Nat.le_sqrt.mpr
    calc
      ((2 * W ^ 2) ^ k) ^ 4 * ((2 * W ^ 2) ^ k) ^ 4 = ((2 * W ^ 2) ^ k) ^ 8 := by ring
      _ ≤ N := hN
  have hsqrt2 : ((2 * W ^ 2) ^ k) ^ 2 ≤ Nat.sqrt (Nat.sqrt N) := by
    apply Nat.le_sqrt.mpr
    calc
      ((2 * W ^ 2) ^ k) ^ 2 * ((2 * W ^ 2) ^ k) ^ 2 = ((2 * W ^ 2) ^ k) ^ 4 := by ring
      _ ≤ Nat.sqrt N := hsqrt1
  have hz_ge : (2 * W ^ 2) ^ k ≤ z := by
    apply Nat.le_sqrt.mpr
    calc
      (2 * W ^ 2) ^ k * (2 * W ^ 2) ^ k = ((2 * W ^ 2) ^ k) ^ 2 := by ring
      _ ≤ Nat.sqrt (Nat.sqrt N) := hsqrt2
  have hM_ge : 2 * W ^ 2 ≤ M := by
    rw [Nat.le_floor_iff (by positivity)]
    have hz_geR : ((2 * W ^ 2 : ℕ) : ℝ) ^ k ≤ (z : ℝ) := by exact_mod_cast hz_ge
    calc
      ((2 * W ^ 2 : ℕ) : ℝ) = (((2 * W ^ 2 : ℕ) : ℝ) ^ k) ^ (1 / (k : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_one_div_cancel hk_posR.ne', Real.rpow_one]
      _ ≤ (z : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_le_rpow (by positivity) hz_geR (by positivity)
  have hK_ge : 2 * W ≤ K := by
    rw [Nat.le_div_iff_mul_le hW]
    nlinarith
  have hM_lt : M + 1 ≤ W * (K + 1) := by
    have hlt : M < W * (K + 1) := Nat.lt_mul_div_succ M hW
    omega
  have hz_lt_Mk : z + 1 ≤ (M + 1) ^ k := by
    have hltR : (z : ℝ) ^ (1 / (k : ℝ)) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow : ((z : ℝ) ^ (1 / (k : ℝ))) ^ k < ((M : ℝ) + 1) ^ k :=
      pow_lt_pow_left₀ hltR (by positivity) (by omega : k ≠ 0)
    have hrpow : ((z : ℝ) ^ (1 / (k : ℝ))) ^ k = (z : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg z),
        one_div_mul_cancel hk_posR.ne', Real.rpow_one]
    rw [hrpow] at hpow
    have hlt_nat : z < (M + 1) ^ k := by exact_mod_cast hpow
    omega
  have hN_le : N + 1 ≤ (z + 1) ^ 8 := by
    have h1 : Nat.sqrt (Nat.sqrt N) + 1 ≤ (z + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt (Nat.sqrt N))
    have h2 : Nat.sqrt N + 1 ≤ (z + 1) ^ 4 := by
      have hlt : Nat.sqrt N + 1 ≤ (Nat.sqrt (Nat.sqrt N) + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt N)
      calc
        Nat.sqrt N + 1 ≤ (Nat.sqrt (Nat.sqrt N) + 1) ^ 2 := hlt
        _ ≤ ((z + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = (z + 1) ^ 4 := by ring
    have h3 : N + 1 ≤ (Nat.sqrt N + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt N
    calc
      N + 1 ≤ (Nat.sqrt N + 1) ^ 2 := h3
      _ ≤ ((z + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = (z + 1) ^ 8 := by ring
  have hN2_le : N + 2 ≤ (K + 1) ^ (16 * k) := by
    have hpow_le : 2 * W ^ (8 * k) ≤ (K + 1) ^ (8 * k) := by
      have h2W : 2 * W ≤ K + 1 := by omega
      have h1 : (2 * W) ^ (8 * k) ≤ (K + 1) ^ (8 * k) := Nat.pow_le_pow_left h2W (8 * k)
      have h2 : 2 ≤ 2 ^ (8 * k) := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc
        2 * W ^ (8 * k) ≤ 2 ^ (8 * k) * W ^ (8 * k) := Nat.mul_le_mul_right _ h2
        _ = (2 * W) ^ (8 * k) := (mul_pow 2 W (8 * k)).symm
        _ ≤ (K + 1) ^ (8 * k) := h1
    calc
      N + 2 ≤ 2 * (N + 1) := by omega
      _ ≤ 2 * (z + 1) ^ 8 := Nat.mul_le_mul_left 2 hN_le
      _ ≤ 2 * ((M + 1) ^ k) ^ 8 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hz_lt_Mk 8)
      _ = 2 * (M + 1) ^ (8 * k) := by rw [← pow_mul, mul_comm k 8]
      _ ≤ 2 * (W * (K + 1)) ^ (8 * k) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hM_lt (8 * k))
      _ = (2 * W ^ (8 * k)) * (K + 1) ^ (8 * k) := by rw [mul_pow]; ring
      _ ≤ (K + 1) ^ (8 * k) * (K + 1) ^ (8 * k) := Nat.mul_le_mul_right _ hpow_le
      _ = (K + 1) ^ (16 * k) := by rw [← pow_add]; congr 1; omega
  have hN2_leR : (N : ℝ) + 2 ≤ ((K : ℝ) + 1) ^ (16 * k) := by exact_mod_cast hN2_le
  have hlog_le : (1 / (16 * (k : ℝ))) * Real.log ((N : ℝ) + 2) ≤ Real.log ((K : ℝ) + 1) := by
    have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have h := Real.log_le_log hN2_pos hN2_leR
    rw [Real.log_pow] at h
    push_cast at h
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (k : ℝ))]
    linarith
  set A := (Finset.Icc 1 M).filter (fun a => Squarefree a ∧ Nat.Coprime a W)
  have hstep3 := ap_harmonic_lower_bound (M := M) hW
  have hstep2 := harmonic_coprime_le_two_mul_squarefree W M
  have hA_lb :
      (1 / (32 * (k : ℝ) * (W : ℝ))) * Real.log ((N : ℝ) + 2) ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
    have h1 :
        (1 / (W : ℝ)) * ((1 / (16 * (k : ℝ))) * Real.log ((N : ℝ) + 2)) ≤
          (1 / (W : ℝ)) * Real.log ((K : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have h2 :
        (1 / (W : ℝ)) * ((1 / (16 * (k : ℝ))) * Real.log ((N : ℝ) + 2)) ≤
          2 * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) :=
      le_trans h1 (le_trans hstep3 hstep2)
    have h3 :
        (1 / (W : ℝ)) * ((1 / (16 * (k : ℝ))) * Real.log ((N : ℝ) + 2)) =
          2 * ((1 / (32 * (k : ℝ) * (W : ℝ))) * Real.log ((N : ℝ) + 2)) := by
      field_simp [hW_posR.ne', hk_posR.ne']
      ring
    linarith
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hpow_lb :
      (1 / (32 * (k : ℝ) * (W : ℝ))) ^ k * (Real.log ((N : ℝ) + 2)) ^ k ≤
        (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) hlog_nn) hA_lb k
  exact le_trans hpow_lb (kpow_selberg_bound hk hW_primes)

/-! ## Section 5: Sieve quadratic expansion & asymptotic remainder bound -/

private lemma divisors_prod_prime_filter_le {k z : ℕ} {f : Fin k → ℕ}
    (hpr : ∀ i : Fin k, (f i).Prime) (hz1 : 1 ≤ z) (hgt : ∀ i : Fin k, z < f i) :
    (∏ i : Fin k, f i).divisors.filter (· ≤ z) = {1} := by
  have hprod_ne : (∏ i : Fin k, f i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => (hpr i).ne_zero)
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd, _⟩, hdz⟩
    by_contra hd1
    have hd0 : d ≠ 0 := fun h0 => hprod_ne (zero_dvd_iff.mp (h0 ▸ hd))
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
    have hp_prod : p ∣ ∏ i : Fin k, f i := dvd_trans hpd hd
    rw [hp.prime.dvd_finsetProd_iff] at hp_prod
    rcases hp_prod with ⟨i, _, hpi⟩
    have hpeq : p = f i := ((hpr i).dvd_iff_eq hp.ne_one).mp hpi |>.symm
    have hple : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd
    have := hgt i
    omega
  · rintro rfl
    exact ⟨⟨one_dvd _, hprod_ne⟩, hz1⟩

private lemma card_prime_tuples_le_small_add_selberg {k N z : ℕ} {m : Fin k → ℕ}
    {S_N S : Finset ℕ} {lam : ℕ → ℝ}
    (hSN : S_N ⊆ Finset.Ioc 0 N) (hz1 : 1 ≤ z) (hS_le : ∀ d ∈ S, d ≤ z)
    (h1S : 1 ∈ S) (hlam1 : lam 1 = 1) :
    ((S_N.filter (fun n => ∀ i : Fin k, (n + m i).Prime)).card : ℝ) ≤
      (z : ℝ) + ∑ n ∈ S_N,
        (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 := by
  set P := S_N.filter (fun n => ∀ i : Fin k, (n + m i).Prime)
  set P_small := P.filter (fun n => ∃ i : Fin k, n + m i ≤ z)
  set P_large := P.filter (fun n => ¬ ∃ i : Fin k, n + m i ≤ z)
  have hcard : P.card = P_small.card + P_large.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext n
      simp only [P_small, P_large, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [P_small, P_large, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
  have hsmall : P_small.card ≤ z := by
    have hsub : P_small ⊆ Finset.Ioc 0 z := by
      intro n hn
      have hnP : n ∈ P := (Finset.mem_filter.mp hn).1
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hn).2
      have hnSN : n ∈ S_N := (Finset.mem_filter.mp hnP).1
      have hn0 : 0 < n := (Finset.mem_Ioc.mp (hSN hnSN)).1
      exact Finset.mem_Ioc.mpr ⟨hn0, by omega⟩
    calc
      P_small.card ≤ (Finset.Ioc 0 z).card := Finset.card_le_card hsub
      _ = z := by simp
  have hlarge :
      (P_large.card : ℝ) ≤
        ∑ n ∈ S_N, (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 := by
    have heq :
        (P_large.card : ℝ) =
          ∑ n ∈ P_large, (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 := by
      calc
        (P_large.card : ℝ) = ∑ _n ∈ P_large, (1 : ℝ) := by simp
        _ = ∑ n ∈ P_large, (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 := by
          apply Finset.sum_congr rfl
          intro n hn
          have hnP : n ∈ P := (Finset.mem_filter.mp hn).1
          have hcond : ¬ ∃ i : Fin k, n + m i ≤ z := (Finset.mem_filter.mp hn).2
          have hpr : ∀ i : Fin k, (n + m i).Prime := (Finset.mem_filter.mp hnP).2
          have hgt : ∀ i : Fin k, z < n + m i := fun i => by
            by_contra hle
            exact hcond ⟨i, Nat.le_of_not_lt hle⟩
          have hdiv := divisors_prod_prime_filter_le hpr hz1 hgt
          have hfilt_eq : S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)) = {1} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hdS, hdvd⟩
              have hprod_ne : (∏ i : Fin k, (n + m i)) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr (fun i _ => (hpr i).ne_zero)
              have hd_mem : d ∈ (∏ i : Fin k, (n + m i)).divisors.filter (· ≤ z) :=
                Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hprod_ne⟩, hS_le d hdS⟩
              rw [hdiv, Finset.mem_singleton] at hd_mem
              exact hd_mem
            · rintro rfl
              exact ⟨h1S, one_dvd _⟩
          rw [hfilt_eq, Finset.sum_singleton, hlam1]
          norm_num
    rw [heq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    · intro n _ _
      exact sq_nonneg _
  have hcardR : (P.card : ℝ) = (P_small.card : ℝ) + (P_large.card : ℝ) := by exact_mod_cast hcard
  have hsmallR : (P_small.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hsmall
  linarith

private lemma selberg_quadratic_expansion {k : ℕ} {m : Fin k → ℕ} {S_N S : Finset ℕ}
    {lam : ℕ → ℝ} :
    ∑ n ∈ S_N, (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          ((S_N.filter (fun n => Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) := by
  have hterm : ∀ n ∈ S_N,
      (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i) then lam d₁ * lam d₂ else 0 := by
    intro n _
    set M := ∏ i : Fin k, (n + m i)
    rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d₁ _
    by_cases h1 : d₁ ∣ M
    · rw [if_pos h1, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d₂ _
      by_cases h2 : d₂ ∣ M
      · rw [if_pos h2, if_pos (Nat.lcm_dvd_iff.mpr ⟨h1, h2⟩)]
      · rw [if_neg h2, if_neg (fun h => h2 (Nat.lcm_dvd_iff.mp h).2)]
    · rw [if_neg h1]
      symm
      apply Finset.sum_eq_zero
      intro d₂ _
      rw [if_neg (fun h => h1 (Nat.lcm_dvd_iff.mp h).1)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d₂ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma remainder_asymptotic_le_one {k W N : ℕ} (hk : 1 ≤ k)
    (hN : max 2 (2 * (W * (4 * k) ^ k) ^ 4) ≤ N) :
    (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ k *
      ((Nat.sqrt (Nat.sqrt (Nat.sqrt N)) : ℕ) : ℝ) ^ 4 ≤ 1 := by
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNW : 2 * (W * (4 * k) ^ k) ^ 4 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set x : ℝ := (N : ℝ) + 2
  have hx_pos : 0 < x := by dsimp [x]; positivity
  set a : ℝ := 4 * (k : ℝ)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  set u : ℝ := x ^ (1 / a)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx_pos _
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) N])
  have hlog_le : Real.log x ≤ a * u := by
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have hlog_u : Real.log u = (1 / a) * Real.log x := by
      dsimp [u]
      rw [Real.log_rpow hx_pos]
    have hmul : a * Real.log u = Real.log x := by
      rw [hlog_u]
      field_simp [ha_pos.ne']
    nlinarith
  have hlog_pow : (Real.log x) ^ k ≤ a ^ k * x ^ (1 / 4 : ℝ) := by
    have h1 : (Real.log x) ^ k ≤ (a * u) ^ k := pow_le_pow_left₀ hlog_nn hlog_le k
    have huk : u ^ k = x ^ (1 / 4 : ℝ) := by
      dsimp [u, a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      congr 1
      field_simp [hk_posR.ne']
    rw [mul_pow, huk] at h1
    exact h1
  set z : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  have hz8_nat : z ^ 8 ≤ N := by
    have h1 : z * z ≤ Nat.sqrt (Nat.sqrt N) := Nat.sqrt_le _
    have h2 : Nat.sqrt (Nat.sqrt N) * Nat.sqrt (Nat.sqrt N) ≤ Nat.sqrt N := Nat.sqrt_le _
    have h3 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    calc
      z ^ 8 = ((z * z) * (z * z)) * ((z * z) * (z * z)) := by ring
      _ ≤ (Nat.sqrt (Nat.sqrt N) * Nat.sqrt (Nat.sqrt N)) *
            (Nat.sqrt (Nat.sqrt N) * Nat.sqrt (Nat.sqrt N)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h1) (Nat.mul_le_mul h1 h1)
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h2 h2
      _ ≤ N := h3
  have hz8 : (z : ℝ) ^ 8 ≤ (N : ℝ) := by exact_mod_cast hz8_nat
  have hNW_real : 2 * ((W : ℝ) * a ^ k) ^ 4 ≤ (N : ℝ) := by
    dsimp [a]
    exact_mod_cast hNW
  have hN2_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hx_pow4 : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hpow4 : ((W : ℝ) * a ^ k * x ^ (1 / 4 : ℝ) * (z : ℝ) ^ 4) ^ 4 ≤ (N : ℝ) ^ 4 := by
    have heq :
        ((W : ℝ) * a ^ k * x ^ (1 / 4 : ℝ) * (z : ℝ) ^ 4) ^ 4 =
          ((W : ℝ) * a ^ k) ^ 4 * (x ^ (1 / 4 : ℝ)) ^ 4 * ((z : ℝ) ^ 8) ^ 2 := by ring
    rw [heq, hx_pow4]
    have hx_le : x ≤ 2 * (N : ℝ) := by dsimp [x]; linarith
    have hz16 : ((z : ℝ) ^ 8) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hz8 2
    calc
      ((W : ℝ) * a ^ k) ^ 4 * x * ((z : ℝ) ^ 8) ^ 2
          ≤ ((W : ℝ) * a ^ k) ^ 4 * (2 * (N : ℝ)) * (N : ℝ) ^ 2 := by
            have h1 : ((W : ℝ) * a ^ k) ^ 4 * x ≤ ((W : ℝ) * a ^ k) ^ 4 * (2 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hx_le (by positivity)
            exact mul_le_mul h1 hz16 (by positivity) (by positivity)
      _ = (2 * ((W : ℝ) * a ^ k) ^ 4) * (N : ℝ) ^ 3 := by ring
      _ ≤ (N : ℝ) * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hNW_real (by positivity)
      _ = (N : ℝ) ^ 4 := by ring
  have hleN : (W : ℝ) * a ^ k * x ^ (1 / 4 : ℝ) * (z : ℝ) ^ 4 ≤ (N : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hNpos.le hpow4
  have hstep :
      (W : ℝ) / (N : ℝ) * (Real.log x) ^ k * (z : ℝ) ^ 4 ≤
        (W : ℝ) / (N : ℝ) * (a ^ k * x ^ (1 / 4 : ℝ)) * (z : ℝ) ^ 4 := by
    have h1 :
        (W : ℝ) / (N : ℝ) * (Real.log x) ^ k ≤
          (W : ℝ) / (N : ℝ) * (a ^ k * x ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  calc
    (W : ℝ) / (N : ℝ) * (Real.log x) ^ k * (z : ℝ) ^ 4
        ≤ (W : ℝ) / (N : ℝ) * (a ^ k * x ^ (1 / 4 : ℝ)) * (z : ℝ) ^ 4 := hstep
    _ = ((W : ℝ) * a ^ k * x ^ (1 / 4 : ℝ) * (z : ℝ) ^ 4) / (N : ℝ) := by ring
    _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hleN hNpos.le
    _ = 1 := div_self hNpos.ne'

/-! ## Section 6: Main Theorem — General k-Dimensional Selberg Upper-Bound Sieve -/

/-- **General `k`-Dimensional Selberg Upper-Bound Sieve for Admissible `k`-Tuples.**
For any `k ≥ 1`, any injective tuple `m : Fin k → ℕ`, any `W > 0` divisible by all primes
`p ≤ k + Finset.univ.sup m`, and any residue class `r : ZMod W`, there exists `C > 0` such that
eventually in `N`,
`(W / N) * (log (N + 2))^k * |{n ∈ (0, N] : n ≡ r (mod W) ∧ ∀ i, (n + m i).Prime}| ≤ C`. -/
theorem selberg_ktuple_upper_bound
    {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ) (hinj : Function.Injective m)
    {W : ℕ} (hW : 0 < W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k + Finset.univ.sup m → p ∣ W)
    (r : ZMod W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ k *
        (((Finset.Ioc 0 N).filter (fun n : ℕ =>
          (n : ZMod W) = r ∧ ∀ i : Fin k, (n + m i).Prime)).card : ℝ) ≤ C := by
  have hW_k : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ W := fun p hp hpk =>
    hW_primes p hp (le_trans hpk (Nat.le_add_right k _))
  obtain ⟨c, hc_pos, hG_ev⟩ := selberg_G_mertens_lower_bound hk hW hW_k
  refine ⟨1 / c + 2, by positivity, ?_⟩
  filter_upwards [hG_ev, Filter.eventually_ge_atTop (max 2 (2 * (W * (4 * k) ^ k) ^ 4))] with N hG_lb hNbig
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hNbig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hWposR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  set z : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  have hz1 : 1 ≤ z := by
    have h1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    have h2 : 1 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  set S : Finset ℕ := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d W)
  set G : ℝ := ∑ d ∈ S, selbergG k d
  obtain ⟨hG_pos, lam, hlam1, hlam_bd, hquad_eq⟩ := selberg_optimal_weights hk hz1 hW_k
  set S_N : Finset ℕ := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  have hSN_sub : S_N ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  have hS_le : ∀ d ∈ S, d ≤ z := fun d hd => (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
  have h1S : 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz1⟩, squarefree_one, Nat.coprime_one_left _⟩
  have hfilt_pr :
      (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r ∧ ∀ i : Fin k, (n + m i).Prime) =
        S_N.filter (fun n => ∀ i : Fin k, (n + m i).Prime) := by
    dsimp only [S_N]
    rw [Finset.filter_filter]
  have hcard_le :
      (((Finset.Ioc 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ ∀ i : Fin k, (n + m i).Prime)).card : ℝ) ≤
      (z : ℝ) + ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          (((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) := by
    rw [hfilt_pr]
    calc
      ((S_N.filter (fun n => ∀ i : Fin k, (n + m i).Prime)).card : ℝ)
          ≤ (z : ℝ) + ∑ n ∈ S_N,
              (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 :=
            card_prime_tuples_le_small_add_selberg hSN_sub hz1 hS_le h1S hlam1
      _ = (z : ℝ) + ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            lam d₁ * lam d₂ *
              ((S_N.filter (fun n => Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) := by
            rw [selberg_quadratic_expansion]
      _ = (z : ℝ) + ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            lam d₁ * lam d₂ *
              (((Finset.Ioc 0 N).filter (fun n : ℕ =>
                (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) := by
            congr 1
            apply Finset.sum_congr rfl
            intro d₁ _
            apply Finset.sum_congr rfl
            intro d₂ _
            congr 2
            dsimp only [S_N]
            rw [Finset.filter_filter]
  set cN : ℝ := (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ k
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hcN0 : 0 ≤ cN := mul_nonneg (div_nonneg hWposR.le hNpos.le) (pow_nonneg hlog_nn k)
  have hasymp : cN * (z : ℝ) ^ 4 ≤ 1 := remainder_asymptotic_le_one hk hNbig
  have hsmall : cN * (z : ℝ) ≤ 1 := by
    have hz1R : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    have hz_le_z4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
      calc
        (z : ℝ) = (z : ℝ) * 1 ^ 3 := by ring
        _ ≤ (z : ℝ) * (z : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hz1R 3) (by positivity)
        _ = (z : ℝ) ^ 4 := by ring
    exact le_trans (mul_le_mul_of_nonneg_left hz_le_z4 hcN0) hasymp
  have hterm_rem : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
      |((((Finset.Ioc 0 N).filter (fun n : ℕ =>
          (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) -
        ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
          ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card))| ≤ (z : ℝ) ^ 2 := by
    intro d₁ hd₁ d₂ hd₂
    have hd₁_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1
    have hd₂_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1
    have hd₁_rest := (Finset.mem_filter.mp hd₁).2
    have hd₂_rest := (Finset.mem_filter.mp hd₂).2
    set q := Nat.lcm d₁ d₂
    have hq_pos : 0 < q := Nat.lcm_pos hd₁_icc.1 hd₂_icc.1
    have hq_sqf : Squarefree q := squarefree_lcm hd₁_rest.1 hd₂_rest.1
    have hq_cop : Nat.Coprime q W :=
      (hd₁_rest.2.mul_left hd₂_rest.2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
    have hM_pos : 0 < W * q := Nat.mul_pos hW hq_pos
    have hper : ∀ n : ℕ,
        ((n : ZMod W) = r ∧ q ∣ ∏ i : Fin k, (n + m i)) ↔
        (((n % (W * q) : ℕ) : ZMod W) = r ∧ q ∣ ∏ i : Fin k, (n % (W * q) + m i)) := by
      intro n
      have hdiv_mod := Nat.div_add_mod n (W * q)
      have hzmod : ((n % (W * q) : ℕ) : ZMod W) = (n : ZMod W) := by
        have hcast : ((W * q * (n / (W * q)) + n % (W * q) : ℕ) : ZMod W) = (n : ZMod W) := by
          rw [hdiv_mod]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul,
          zero_add] at hcast
        exact hcast
      have hmodeq : n % (W * q) ≡ n [MOD q] := by
        have h1 : q ∣ W * q * (n / (W * q)) := dvd_mul_of_dvd_left (dvd_mul_left q W) _
        have h2 : n % (W * q) + 0 ≡ n % (W * q) + W * q * (n / (W * q)) [MOD q] :=
          Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr h1).symm
        rw [add_zero, add_comm, hdiv_mod] at h2
        exact h2
      rw [hzmod, Nat.ModEq.dvd_iff (prod_shift_modeq m hmodeq) dvd_rfl]
    have hbound1 :=
      card_Ioc_periodic_sub_le N (W * q) hM_pos
        (fun n => (n : ZMod W) = r ∧ q ∣ ∏ i : Fin k, (n + m i)) hper
    rw [Nat.cast_mul] at hbound1
    have hroots := card_roots_eq_pow_card_primeFactors m hinj hW hW_primes r hq_sqf hq_cop
    rw [hroots] at hbound1
    push_cast at hbound1
    have hpow_le_q : k ^ q.primeFactors.card ≤ q :=
      pow_card_primeFactors_le_self hq_sqf (fun p hp => lt_of_mem_primeFactors_of_coprime hW_k hq_cop hp)
    have hq_le : q ≤ z * z := by
      calc
        q ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos hd₁_icc.1 hd₂_icc.1) (Nat.lcm_dvd_mul d₁ d₂)
        _ ≤ z * z := Nat.mul_le_mul hd₁_icc.2 hd₂_icc.2
    have hpow_leR : (k : ℝ) ^ q.primeFactors.card ≤ (z : ℝ) ^ 2 := by
      have : k ^ q.primeFactors.card ≤ z ^ 2 := by
        calc
          k ^ q.primeFactors.card ≤ q := hpow_le_q
          _ ≤ z * z := hq_le
          _ = z ^ 2 := (sq z).symm
      exact_mod_cast this
    exact le_trans hbound1 hpow_leR
  have hsum_le :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          (((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) ≤
      (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
            ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card))) +
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, (z : ℝ) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d₁ hd₁
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d₂ hd₂
    set A := (((Finset.Ioc 0 N).filter (fun n : ℕ =>
      (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ)
    set B := ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
      ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card)
    have hlam_prod : |lam d₁ * lam d₂| ≤ 1 := by
      rw [abs_mul]
      calc
        |lam d₁| * |lam d₂| ≤ 1 * 1 :=
          mul_le_mul (hlam_bd d₁) (hlam_bd d₂) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hrem : lam d₁ * lam d₂ * (A - B) ≤ (z : ℝ) ^ 2 := by
      calc
        lam d₁ * lam d₂ * (A - B) ≤ |lam d₁ * lam d₂ * (A - B)| := le_abs_self _
        _ = |lam d₁ * lam d₂| * |A - B| := abs_mul _ _
        _ ≤ 1 * |A - B| := mul_le_mul_of_nonneg_right hlam_prod (abs_nonneg _)
        _ = |A - B| := one_mul _
        _ ≤ (z : ℝ) ^ 2 := hterm_rem d₁ hd₁ d₂ hd₂
    linarith
  have hmain_eq :
      cN * ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
            ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card)) =
      (Real.log ((N : ℝ) + 2)) ^ k * (1 / G) := by
    rw [← hquad_eq]
    dsimp only [cN]
    rw [mul_comm ((W : ℝ) / (N : ℝ)), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d₂ _
    have hWne : (W : ℝ) ≠ 0 := hWposR.ne'
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp [hWne, hNne]
  have hmain_le : (Real.log ((N : ℝ) + 2)) ^ k * (1 / G) ≤ 1 / c := by
    rw [mul_one_div, div_le_div_iff₀ hG_pos hc_pos, one_mul]
    linarith
  have hrem_sum_le : ∑ _d₁ ∈ S, ∑ _d₂ ∈ S, (z : ℝ) ^ 2 ≤ (z : ℝ) ^ 4 := by
    have hScard : S.card ≤ z := by
      calc
        S.card ≤ (Finset.Icc 1 z).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = z := by simp
    have hScardR : (S.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hScard
    have hS2 : (S.card : ℝ) * (S.card : ℝ) ≤ (z : ℝ) * (z : ℝ) :=
      mul_le_mul hScardR hScardR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc
      (S.card : ℝ) * ((S.card : ℝ) * (z : ℝ) ^ 2)
          = ((S.card : ℝ) * (S.card : ℝ)) * (z : ℝ) ^ 2 := by ring
      _ ≤ ((z : ℝ) * (z : ℝ)) * (z : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hS2 (sq_nonneg _)
      _ = (z : ℝ) ^ 4 := by ring
  have hrem_total : cN * (∑ _d₁ ∈ S, ∑ _d₂ ∈ S, (z : ℝ) ^ 2) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hrem_sum_le hcN0) hasymp
  have hquad_total :
      cN * ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          (((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) ≤
      1 / c + 1 := by
    calc
      cN * ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          lam d₁ * lam d₂ *
            (((Finset.Ioc 0 N).filter (fun n : ℕ =>
              (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ)
          ≤ cN * ((∑ d₁ ∈ S, ∑ d₂ ∈ S,
              lam d₁ * lam d₂ *
                (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                  ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card))) +
            (∑ _d₁ ∈ S, ∑ _d₂ ∈ S, (z : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hsum_le hcN0
      _ = cN * (∑ d₁ ∈ S, ∑ d₂ ∈ S,
              lam d₁ * lam d₂ *
                (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                  ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card))) +
          cN * (∑ _d₁ ∈ S, ∑ _d₂ ∈ S, (z : ℝ) ^ 2) := mul_add _ _ _
      _ ≤ 1 / c + 1 := by
            rw [hmain_eq]
            exact add_le_add hmain_le hrem_total
  have htotal :
      cN * (((Finset.Ioc 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ ∀ i : Fin k, (n + m i).Prime)).card : ℝ) ≤
      cN * (z : ℝ) + cN * ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          (((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hcard_le hcN0
  linarith

end SelbergKTuple
end kitSelberg


section higherOrderBoundaryH1

open Filter Finset ArithmeticFunction Complex
open scoped Topology

private lemma sum_Ioc_nonprime_vonMangoldt_eq_psi_sub_theta (M : ℕ) :
    ∑ u ∈ (Finset.Ioc 0 M).filter (fun u => ¬ u.Prime), ArithmeticFunction.vonMangoldt u =
      Chebyshev.psi (M : ℝ) - Chebyshev.theta (M : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 M) (fun u : ℕ => u.Prime)
    (fun u => ArithmeticFunction.vonMangoldt u)
  have htheta :
      ∑ u ∈ (Finset.Ioc 0 M).filter (fun u : ℕ => u.Prime), ArithmeticFunction.vonMangoldt u =
        Chebyshev.theta (M : ℝ) := by
    simp only [Chebyshev.theta, Nat.floor_natCast]
    apply Finset.sum_congr rfl
    intro u hu
    exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hu).2
  have hpsi : ∑ u ∈ Finset.Ioc 0 M, ArithmeticFunction.vonMangoldt u = Chebyshev.psi (M : ℝ) := by
    simp [Chebyshev.psi]
  linarith

private lemma sum_Ioc_nonprime_vonMangoldt_shift_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (c N : ℕ), c ≤ N →
      ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ (n + c).Prime),
        ArithmeticFunction.vonMangoldt (n + c) ≤ C₀ * Real.sqrt (2 * (N : ℝ)) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 1, by positivity, ?_⟩
  intro c N hcN
  have hinj :
      Set.InjOn (fun n : ℕ => n + c)
        (((Finset.Ioc 0 N).filter (fun n => ¬ (n + c).Prime) : Finset ℕ) : Set ℕ) := by
    intro a _ b _ h
    exact Nat.add_right_cancel h
  have hsub :
      ((Finset.Ioc 0 N).filter (fun n => ¬ (n + c).Prime)).image (fun n : ℕ => n + c) ⊆
        (Finset.Ioc 0 (N + c)).filter (fun u => ¬ u.Prime) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨n, hn, rfl⟩
    rcases Finset.mem_filter.mp hn with ⟨hnIoc, hnp⟩
    rcases Finset.mem_Ioc.mp hnIoc with ⟨hn0, hnN⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hnp⟩
  have hsum_le :
      ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ (n + c).Prime),
        ArithmeticFunction.vonMangoldt (n + c) ≤
      Chebyshev.psi ((N + c : ℕ) : ℝ) - Chebyshev.theta ((N + c : ℕ) : ℝ) := by
    rw [← Finset.sum_image hinj, ← sum_Ioc_nonprime_vonMangoldt_eq_psi_sub_theta]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hNc : ((N + c : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : N + c ≤ 2 * N := by omega
    exact_mod_cast this
  have hsqrt_le : Real.sqrt ((N + c : ℕ) : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) :=
    Real.sqrt_le_sqrt hNc
  calc
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ (n + c).Prime),
        ArithmeticFunction.vonMangoldt (n + c)
        ≤ Chebyshev.psi ((N + c : ℕ) : ℝ) - Chebyshev.theta ((N + c : ℕ) : ℝ) := hsum_le
    _ ≤ C * Real.sqrt ((N + c : ℕ) : ℝ) := hC ((N + c : ℕ) : ℝ)
    _ ≤ max C 1 * Real.sqrt ((N + c : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    _ ≤ max C 1 * Real.sqrt (2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)

private lemma eventually_log_pow_div_sqrt_le_one (d : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, (Real.log ((N : ℝ) + 2)) ^ d / Real.sqrt (N : ℝ) ≤ 1 := by
  set a : ℝ := 4 * ((d : ℝ) + 1)
  have ha_pos : 0 < a := by positivity
  set N₀ : ℕ := max 2 ⌈(a ^ d) ^ 4 * 2⌉₊
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ceil : ⌈(a ^ d) ^ 4 * 2⌉₊ ≤ N := le_trans (le_max_right _ _) hN
  have hN_ge : (a ^ d) ^ 4 * 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN_ceil)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  set x : ℝ := (N : ℝ) + 2
  have hx1 : (1 : ℝ) ≤ x := by dsimp [x]; linarith
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog_le : Real.log x ≤ a * x ^ a⁻¹ := by
    have h := Real.log_le_rpow_div hx_pos.le (inv_pos.mpr ha_pos)
    rwa [div_inv_eq_mul, mul_comm] at h
  have hpow_le : (Real.log x) ^ d ≤ a ^ d * x ^ (1 / 4 : ℝ) := by
    have h1 : (Real.log x) ^ d ≤ (a * x ^ a⁻¹) ^ d := pow_le_pow_left₀ hlog_nn hlog_le d
    have h2 : (a * x ^ a⁻¹) ^ d = a ^ d * x ^ ((d : ℝ) * a⁻¹) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ a⁻¹), ← Real.rpow_mul hx_pos.le, mul_comm a⁻¹]
    have hexp_le : (d : ℝ) * a⁻¹ ≤ 1 / 4 := by
      dsimp only [a]
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h3 : x ^ ((d : ℝ) * a⁻¹) ≤ x ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
    calc
      (Real.log x) ^ d ≤ (a * x ^ a⁻¹) ^ d := h1
      _ = a ^ d * x ^ ((d : ℝ) * a⁻¹) := h2
      _ ≤ a ^ d * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hx_le_2N : x ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    dsimp [x]
    linarith
  have hx_rpow_le : x ^ (1 / 4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hx_pos.le hx_le_2N (by norm_num)
  have hpow4 : (a ^ d * (2 * (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 ≤ (Real.sqrt (N : ℝ)) ^ 4 := by
    have h2N_pow4 : ((2 * (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 = 2 * (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hsqrt_pow4 : (Real.sqrt (N : ℝ)) ^ 4 = (N : ℝ) ^ 2 := by
      have : (Real.sqrt (N : ℝ)) ^ 4 = ((Real.sqrt (N : ℝ)) ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt hNpos.le]
    rw [mul_pow, h2N_pow4, hsqrt_pow4]
    have hmul : (a ^ d) ^ 4 * 2 * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hN_ge hNpos.le
    nlinarith
  have hnum_le : a ^ d * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Real.sqrt_nonneg _) hpow4
  have hfinal : (Real.log x) ^ d ≤ Real.sqrt (N : ℝ) :=
    le_trans hpow_le (le_trans (mul_le_mul_of_nonneg_left hx_rpow_le (by positivity)) hnum_le)
  rw [div_le_one hsqrt_pos]
  exact hfinal

private lemma vonMangoldt_shift_le_two_log (c N n : ℕ) (hN2 : 2 ≤ N) (hcN : c ≤ N) (hnN : n ≤ N) :
    ArithmeticFunction.vonMangoldt (n + c) ≤ 2 * Real.log ((N : ℝ) + 2) := by
  have hle_log := ArithmeticFunction.vonMangoldt_le_log (n := n + c)
  by_cases h0 : n + c = 0
  · rw [h0]
    simp only [ArithmeticFunction.map_zero]
    have : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
    linarith
  · have hpos : (0 : ℝ) < ((n + c : ℕ) : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
    have hle_sq : ((n + c : ℕ) : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := by
      have h1 : n + c ≤ 2 * N := by omega
      have h2 : ((n + c : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h1
      nlinarith
    calc
      ArithmeticFunction.vonMangoldt (n + c) ≤ Real.log ((n + c : ℕ) : ℝ) := hle_log
      _ ≤ Real.log (((N : ℝ) + 2) ^ 2) := Real.log_le_log hpos hle_sq
      _ = 2 * Real.log ((N : ℝ) + 2) := by rw [Real.log_pow]; norm_num

private lemma selberg_vonMangoldt_prod_bound
    {k' : ℕ} (hk' : 1 ≤ k') (t : Fin k' → ℕ) (hinj : Function.Injective t)
    {W : ℕ} (hW : 0 < W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k' + Finset.univ.sup t → p ∣ W)
    (r : ZMod W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      (W : ℝ) / (N : ℝ) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j) ≤ C := by
  obtain ⟨Cs, hCs_pos, hCs_ev⟩ :=
    SelbergKTuple.selberg_ktuple_upper_bound hk' t hinj hW hW_primes r
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := sum_Ioc_nonprime_vonMangoldt_shift_le
  set M := Finset.univ.sup t
  set C_np : ℝ := (W : ℝ) * (k' : ℝ) * C₀ * 2 ^ (k' - 1) * Real.sqrt 2
  refine ⟨2 ^ k' * Cs + C_np + 1, by positivity, ?_⟩
  filter_upwards [hCs_ev, eventually_log_pow_div_sqrt_le_one (k' - 1),
    Filter.eventually_ge_atTop (max 2 M)] with N hCsN hlogN hNbig
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hNbig
  have hNM : M ≤ N := le_trans (le_max_right _ _) hNbig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
  set A := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  have hsplit := Finset.sum_filter_add_sum_filter_not A
    (fun n => ∀ j : Fin k', (n + t j).Prime)
    (fun n => ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j))
  have hprime_part :
      (W : ℝ) / (N : ℝ) *
        ∑ n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
          ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j) ≤ 2 ^ k' * Cs := by
    have hterm :
        ∀ n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
          ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j) ≤
            2 ^ k' * (Real.log ((N : ℝ) + 2)) ^ k' := by
      intro n hn
      have hnN : n ≤ N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
      calc
        ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j)
            ≤ ∏ _j : Fin k', (2 * Real.log ((N : ℝ) + 2)) := by
              apply Finset.prod_le_prod
              · intro j _; exact ArithmeticFunction.vonMangoldt_nonneg
              · intro j _
                have htj : t j ≤ N := le_trans (Finset.le_sup (Finset.mem_univ j)) hNM
                exact vonMangoldt_shift_le_two_log (t j) N n hN2 htj hnN
        _ = (2 * Real.log ((N : ℝ) + 2)) ^ k' := by simp
        _ = 2 ^ k' * (Real.log ((N : ℝ) + 2)) ^ k' := mul_pow _ _ _
    have hfilt_eq :
        A.filter (fun n => ∀ j : Fin k', (n + t j).Prime) =
          (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r ∧ ∀ j : Fin k', (n + t j).Prime) := by
      dsimp only [A]
      ext n
      simp only [Finset.mem_filter]
      tauto
    have hsum_le :
        ∑ n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
          ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j) ≤
        ((A.filter (fun n => ∀ j : Fin k', (n + t j).Prime)).card : ℝ) *
          (2 ^ k' * (Real.log ((N : ℝ) + 2)) ^ k') := by
      calc
        ∑ n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
            ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j)
            ≤ ∑ _n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
                (2 ^ k' * (Real.log ((N : ℝ) + 2)) ^ k') := Finset.sum_le_sum hterm
        _ = ((A.filter (fun n => ∀ j : Fin k', (n + t j).Prime)).card : ℝ) *
              (2 ^ k' * (Real.log ((N : ℝ) + 2)) ^ k') := by simp
    calc
      (W : ℝ) / (N : ℝ) *
          ∑ n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
            ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j)
          ≤ (W : ℝ) / (N : ℝ) *
              (((A.filter (fun n => ∀ j : Fin k', (n + t j).Prime)).card : ℝ) *
                (2 ^ k' * (Real.log ((N : ℝ) + 2)) ^ k')) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 ^ k' *
            ((W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ k' *
              (((Finset.Ioc 0 N).filter (fun n : ℕ =>
                (n : ZMod W) = r ∧ ∀ j : Fin k', (n + t j).Prime)).card : ℝ)) := by
            rw [hfilt_eq]; ring
      _ ≤ 2 ^ k' * Cs := mul_le_mul_of_nonneg_left hCsN (by positivity)
  have hnonprime_part :
      (W : ℝ) / (N : ℝ) *
        ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
          ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j) ≤ C_np := by
    have hterm_np :
        ∀ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
          ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j) ≤
            (2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) *
              ∑ j : Fin k', if ¬ (n + t j).Prime then ArithmeticFunction.vonMangoldt (n + t j) else 0 := by
      intro n hn
      have hnN : n ≤ N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
      have hnotall : ¬ ∀ j : Fin k', (n + t j).Prime := (Finset.mem_filter.mp hn).2
      push Not at hnotall
      obtain ⟨j₀, hj₀⟩ := hnotall
      have hprod_split :
          ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j) =
            ArithmeticFunction.vonMangoldt (n + t j₀) *
              ∏ j ∈ (Finset.univ : Finset (Fin k')).erase j₀,
                ArithmeticFunction.vonMangoldt (n + t j) :=
        (Finset.mul_prod_erase Finset.univ (fun j => ArithmeticFunction.vonMangoldt (n + t j))
          (Finset.mem_univ j₀)).symm
      have herase_le :
          ∏ j ∈ (Finset.univ : Finset (Fin k')).erase j₀,
              ArithmeticFunction.vonMangoldt (n + t j) ≤
            (2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) := by
        calc
          ∏ j ∈ (Finset.univ : Finset (Fin k')).erase j₀,
              ArithmeticFunction.vonMangoldt (n + t j)
              ≤ ∏ _j ∈ (Finset.univ : Finset (Fin k')).erase j₀,
                  (2 * Real.log ((N : ℝ) + 2)) := by
                apply Finset.prod_le_prod
                · intro j _; exact ArithmeticFunction.vonMangoldt_nonneg
                · intro j _
                  have htj : t j ≤ N := le_trans (Finset.le_sup (Finset.mem_univ j)) hNM
                  exact vonMangoldt_shift_le_two_log (t j) N n hN2 htj hnN
          _ = (2 * Real.log ((N : ℝ) + 2)) ^ (((Finset.univ : Finset (Fin k')).erase j₀).card) := by
                simp
          _ = (2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      have hsingle_le :
          ArithmeticFunction.vonMangoldt (n + t j₀) ≤
            ∑ j : Fin k', if ¬ (n + t j).Prime then ArithmeticFunction.vonMangoldt (n + t j) else 0 := by
        have hmem := Finset.single_le_sum
          (f := fun j : Fin k' => if ¬ (n + t j).Prime then ArithmeticFunction.vonMangoldt (n + t j) else 0)
          (fun j _ => by split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg])
          (Finset.mem_univ j₀)
        simpa [hj₀] using hmem
      rw [hprod_split]
      calc
        ArithmeticFunction.vonMangoldt (n + t j₀) *
            ∏ j ∈ (Finset.univ : Finset (Fin k')).erase j₀, ArithmeticFunction.vonMangoldt (n + t j)
            ≤ ArithmeticFunction.vonMangoldt (n + t j₀) * (2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) :=
          mul_le_mul_of_nonneg_left herase_le ArithmeticFunction.vonMangoldt_nonneg
        _ = (2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) * ArithmeticFunction.vonMangoldt (n + t j₀) :=
          mul_comm _ _
        _ ≤ (2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) *
              ∑ j : Fin k', if ¬ (n + t j).Prime then ArithmeticFunction.vonMangoldt (n + t j) else 0 :=
          mul_le_mul_of_nonneg_left hsingle_le (by positivity)
    have hsub_Ioc : A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime) ⊆ Finset.Ioc 0 N :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_np_le :
        ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
          ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j) ≤
        (2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) * ((k' : ℝ) * (C₀ * Real.sqrt (2 * (N : ℝ)))) := by
      calc
        ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
            ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j)
            ≤ ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
                ((2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) *
                  ∑ j : Fin k', if ¬ (n + t j).Prime then ArithmeticFunction.vonMangoldt (n + t j) else 0) :=
              Finset.sum_le_sum hterm_np
        _ = (2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) *
              ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
                ∑ j : Fin k', if ¬ (n + t j).Prime then ArithmeticFunction.vonMangoldt (n + t j) else 0 := by
              rw [← Finset.mul_sum]
        _ ≤ (2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) *
              ∑ n ∈ Finset.Ioc 0 N,
                ∑ j : Fin k', if ¬ (n + t j).Prime then ArithmeticFunction.vonMangoldt (n + t j) else 0 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc
              intro n _ _
              apply Finset.sum_nonneg
              intro j _
              split_ifs
              · exact le_rfl
              · exact ArithmeticFunction.vonMangoldt_nonneg
        _ = (2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) *
              ∑ j : Fin k', ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ (n + t j).Prime),
                ArithmeticFunction.vonMangoldt (n + t j) := by
              congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.sum_filter]
        _ ≤ (2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) *
              ∑ _j : Fin k', (C₀ * Real.sqrt (2 * (N : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Finset.sum_le_sum
              intro j _
              exact hC₀ (t j) N (le_trans (Finset.le_sup (Finset.mem_univ j)) hNM)
        _ = (2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) * ((k' : ℝ) * (C₀ * Real.sqrt (2 * (N : ℝ)))) := by
              simp
    have hsqrt_div : Real.sqrt (2 * (N : ℝ)) / (N : ℝ) = Real.sqrt 2 / Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      have hne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      field_simp [hne]
      linarith
    calc
      (W : ℝ) / (N : ℝ) *
          ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
            ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j)
          ≤ (W : ℝ) / (N : ℝ) *
              ((2 * Real.log ((N : ℝ) + 2)) ^ (k' - 1) *
                ((k' : ℝ) * (C₀ * Real.sqrt (2 * (N : ℝ))))) :=
            mul_le_mul_of_nonneg_left hsum_np_le (by positivity)
      _ = (W : ℝ) * (k' : ℝ) * C₀ * 2 ^ (k' - 1) *
            ((Real.log ((N : ℝ) + 2)) ^ (k' - 1) * (Real.sqrt (2 * (N : ℝ)) / (N : ℝ))) := by
            rw [mul_pow]; ring
      _ = C_np * ((Real.log ((N : ℝ) + 2)) ^ (k' - 1) / Real.sqrt (N : ℝ)) := by
            rw [hsqrt_div]; dsimp only [C_np]; ring
      _ ≤ C_np * 1 := mul_le_mul_of_nonneg_left hlogN (by positivity)
      _ = C_np := mul_one _
  calc
    (W : ℝ) / (N : ℝ) * ∑ n ∈ A, ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j)
        = (W : ℝ) / (N : ℝ) *
            ∑ n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
              ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j) +
          (W : ℝ) / (N : ℝ) *
            ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
              ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j) := by
          rw [← hsplit, mul_add]
    _ ≤ 2 ^ k' * Cs + C_np := add_le_add hprime_part hnonprime_part
    _ ≤ 2 ^ k' * Cs + C_np + 1 := by linarith

private lemma abs_f_le_vonMangoldt_add_one {W : ℕ} (hW : 0 < W) (n : ℕ) :
    |(W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt n - 1| ≤
      ArithmeticFunction.vonMangoldt n + 1 := by
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hα_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
    rw [div_le_one hWpos]
    exact_mod_cast Nat.totient_le W
  have hα_nn : 0 ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
  have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  calc
    |(W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt n - 1|
        ≤ |(W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt n| + |(-1 : ℝ)| := by
          simpa [sub_eq_add_neg] using
            abs_add_le ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt n) (-1)
    _ = (W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt n + 1 := by
          rw [abs_of_nonneg (mul_nonneg hα_nn hΛ_nn), abs_neg, abs_one]
    _ ≤ 1 * ArithmeticFunction.vonMangoldt n + 1 := by
          linarith [mul_le_mul_of_nonneg_right hα_le hΛ_nn]
    _ = ArithmeticFunction.vonMangoldt n + 1 := by ring



private lemma sum_powerset_neg_one_pow {J : Type*} [DecidableEq J] (S : Finset J) :
    ∑ Z ∈ S.powerset, (-1 : ℂ) ^ Z.card = if S = ∅ then 1 else 0 := by
  have hprod : ∏ _j ∈ S, ((-1 : ℂ) + 1) = ∑ Z ∈ S.powerset, (-1 : ℂ) ^ Z.card := by
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro Z _
    simp
  rw [← hprod]
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [if_neg hS]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    exact Finset.prod_eq_zero hj (by ring)

private lemma sum_filter_exists_zero {J : Type*} [Fintype J] [DecidableEq J]
    (N : ℕ) (F : (J → Fin (N + 1)) → ℂ) :
    ∑ ξ ∈ (Finset.univ : Finset (J → Fin (N + 1))).filter (fun ξ => ∃ j : J, (ξ j).val = 0), F ξ =
      - ∑ Z ∈ (Finset.univ : Finset J).powerset.filter Finset.Nonempty,
          ((-1 : ℂ) ^ Z.card) *
            ∑ ξ ∈ (Finset.univ : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0), F ξ := by
  classical
  set P : Finset (Finset J) := (Finset.univ : Finset J).powerset.filter Finset.Nonempty
  have hrhs :
      ∑ Z ∈ P, ((-1 : ℂ) ^ Z.card) *
          ∑ ξ ∈ (Finset.univ : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0), F ξ =
      ∑ ξ : J → Fin (N + 1),
        (∑ Z ∈ P, if (∀ j ∈ Z, (ξ j).val = 0) then (-1 : ℂ) ^ Z.card else 0) * F ξ := by
    calc
      ∑ Z ∈ P, ((-1 : ℂ) ^ Z.card) *
          ∑ ξ ∈ (Finset.univ : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0), F ξ
          = ∑ Z ∈ P, ∑ ξ : J → Fin (N + 1),
              (if (∀ j ∈ Z, (ξ j).val = 0) then (-1 : ℂ) ^ Z.card else 0) * F ξ := by
            apply Finset.sum_congr rfl
            intro Z _
            rw [Finset.sum_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ξ _
            split_ifs <;> ring
      _ = ∑ ξ : J → Fin (N + 1), ∑ Z ∈ P,
            (if (∀ j ∈ Z, (ξ j).val = 0) then (-1 : ℂ) ^ Z.card else 0) * F ξ :=
            Finset.sum_comm
      _ = ∑ ξ : J → Fin (N + 1),
            (∑ Z ∈ P, if (∀ j ∈ Z, (ξ j).val = 0) then (-1 : ℂ) ^ Z.card else 0) * F ξ := by
            apply Finset.sum_congr rfl
            intro ξ _
            rw [Finset.sum_mul]
  rw [hrhs, ← Finset.sum_neg_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ξ _
  set S : Finset J := Finset.univ.filter (fun j : J => (ξ j).val = 0)
  have hfilter_eq :
      P.filter (fun Z => ∀ j ∈ Z, (ξ j).val = 0) = S.powerset.filter Finset.Nonempty := by
    ext Z
    simp only [P, S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨_, hZne⟩, hZ0⟩
      exact ⟨fun j hj => hZ0 j hj, hZne⟩
    · rintro ⟨hZ0, hZne⟩
      exact ⟨⟨fun _ _ => trivial, hZne⟩, fun j hj => hZ0 j hj⟩
  have hinner :
      ∑ Z ∈ P, (if (∀ j ∈ Z, (ξ j).val = 0) then (-1 : ℂ) ^ Z.card else 0) =
        ∑ Z ∈ S.powerset.filter Finset.Nonempty, (-1 : ℂ) ^ Z.card := by
    rw [← Finset.sum_filter, hfilter_eq]
  have hpow_split :
      S.powerset = insert ∅ (S.powerset.filter Finset.Nonempty) := by
    ext Z
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hZS
      by_cases hZ : Z = ∅
      · exact Or.inl hZ
      · exact Or.inr ⟨hZS, Finset.nonempty_iff_ne_empty.mpr hZ⟩
    · rintro (rfl | ⟨hZS, _⟩)
      · exact Finset.empty_subset S
      · exact hZS
  have hempty_not : (∅ : Finset J) ∉ S.powerset.filter Finset.Nonempty := by
    simp
  have hsum_nonempty :
      1 + ∑ Z ∈ S.powerset.filter Finset.Nonempty, (-1 : ℂ) ^ Z.card =
        if S = ∅ then 1 else 0 := by
    have h1 := sum_powerset_neg_one_pow S
    rw [hpow_split, Finset.sum_insert hempty_not] at h1
    simpa using h1
  rw [hinner]
  by_cases hex : ∃ j : J, (ξ j).val = 0
  · have hSne : S ≠ ∅ := by
      intro hS
      obtain ⟨j, hj⟩ := hex
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hS] at hjS
      exact Finset.notMem_empty j hjS
    rw [if_neg hSne] at hsum_nonempty
    rw [if_pos hex]
    have hval : ∑ Z ∈ S.powerset.filter Finset.Nonempty, (-1 : ℂ) ^ Z.card = -1 := by
      linear_combination hsum_nonempty
    rw [hval]
    ring
  · have hSe : S = ∅ := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hj
      exact hex ⟨j, hj⟩
    rw [if_pos hSe] at hsum_nonempty
    rw [if_neg hex]
    have hval : ∑ Z ∈ S.powerset.filter Finset.Nonempty, (-1 : ℂ) ^ Z.card = 0 := by
      linear_combination hsum_nonempty
    rw [hval]
    ring

private lemma card_erase_sdiff_eq {α : Type*} [DecidableEq α]
    (I : Finset α) (i₀ : α) (Z : Finset (I.erase i₀)) :
    (I.erase i₀).card = Z.card + ((I \ Z.image Subtype.val).erase i₀).card := by
  have hsub_eq : (I \ Z.image Subtype.val).erase i₀ = (I.erase i₀) \ Z.image Subtype.val := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff]
    tauto
  have hsub : Z.image Subtype.val ⊆ I.erase i₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact j.2
  have hcard_img : (Z.image Subtype.val).card = Z.card :=
    Finset.card_image_of_injective Z Subtype.val_injective
  rw [hsub_eq, ← hcard_img, add_comm, Finset.card_sdiff_add_card_eq_card hsub]

private lemma mem_sdiff_image_erase {α : Type*} [DecidableEq α]
    (I : Finset α) (i₀ : α) (hi₀ : i₀ ∈ I) (Z : Finset (I.erase i₀)) :
    i₀ ∈ I \ Z.image Subtype.val := by
  refine Finset.mem_sdiff.mpr ⟨hi₀, ?_⟩
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  exact (Finset.mem_erase.mp j.2).1 hj

private lemma sum_filter_forall_zero_eq {α : Type*} [DecidableEq α]
    (I : Finset α) (i₀ : α) (hi₀ : i₀ ∈ I)
    (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc 0 N) (f : α → ℕ → ℝ)
    (Z : Finset (I.erase i₀)) :
    let I' : Finset α := I \ Z.image Subtype.val
    let E : α → ℂ → ℂ := fun i x =>
      ∑ n ∈ A, (f i n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (x * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
    ∑ ξ ∈ (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
        (fun ξ => ∀ j ∈ Z, (ξ j).val = 0),
        (∏ j : I.erase i₀, E j.1 ((ξ j).val : ℂ)) *
          starRingEnd ℂ (E i₀ (∑ j : I.erase i₀, ((ξ j).val : ℂ))) =
      (∏ j ∈ Z, E j.1 0) *
        (((N + 1 : ℕ) : ℂ) ^ (I'.erase i₀).card * ((∑ n ∈ A, ∏ i ∈ I', f i n : ℝ) : ℂ)) := by
  classical
  intro I' E
  let J := I.erase i₀
  let J' := I'.erase i₀
  have hi₀' : i₀ ∈ I' := mem_sdiff_image_erase I i₀ hi₀ Z
  have hmemJ' : ∀ j : J, j ∉ Z → j.1 ∈ J' := by
    intro j hj
    have hj_ne : j.1 ≠ i₀ := (Finset.mem_erase.mp j.2).1
    have hj_I : j.1 ∈ I := (Finset.mem_erase.mp j.2).2
    refine Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_sdiff.mpr ⟨hj_I, ?_⟩⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j', hj'Z, hj'eq⟩
    have : j' = j := Subtype.ext hj'eq
    subst this
    exact hj hj'Z
  have hmemJ : ∀ j' : J', j'.1 ∈ J := by
    intro j'
    have h1 := Finset.mem_erase.mp j'.2
    have h2 := Finset.mem_sdiff.mp h1.2
    exact Finset.mem_erase.mpr ⟨h1.1, h2.1⟩
  have hnotZ : ∀ j' : J', (⟨j'.1, hmemJ j'⟩ : J) ∉ Z := by
    intro j' hmem
    have h2 := (Finset.mem_sdiff.mp (Finset.mem_erase.mp j'.2).2).2
    exact h2 (Finset.mem_image.mpr ⟨⟨j'.1, hmemJ j'⟩, hmem, rfl⟩)
  let ext_ξ : (J' → Fin (N + 1)) → (J → Fin (N + 1)) := fun η j =>
    if hj : j ∈ Z then ⟨0, Nat.succ_pos N⟩ else η ⟨j.1, hmemJ' j hj⟩
  have hbij :
      ∑ ξ ∈ (Finset.univ : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0),
          (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
            starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ))) =
      ∑ η : J' → Fin (N + 1),
          (∏ j : J, E j.1 ((ext_ξ η j).val : ℂ)) *
            starRingEnd ℂ (E i₀ (∑ j : J, ((ext_ξ η j).val : ℂ))) := by
    symm
    refine Finset.sum_nbij ext_ξ ?_ ?_ ?_ ?_
    · intro η _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      simp [ext_ξ, hj]
    · intro η₁ _ η₂ _ h
      funext j'
      have hj := congrFun h ⟨j'.1, hmemJ j'⟩
      have hnz := hnotZ j'
      simpa [ext_ξ, hnz] using hj
    · intro ξ hξ
      have hξ0 : ∀ j ∈ Z, (ξ j).val = 0 := (Finset.mem_filter.mp hξ).2
      refine ⟨fun j' => ξ ⟨j'.1, hmemJ j'⟩, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j ∈ Z
      · simp only [ext_ξ, dif_pos hj]
        exact Fin.ext (hξ0 j hj).symm
      · simp [ext_ξ, hj]
    · intro η _
      rfl
  rw [hbij]
  have hterm : ∀ η : J' → Fin (N + 1),
      (∏ j : J, E j.1 ((ext_ξ η j).val : ℂ)) *
        starRingEnd ℂ (E i₀ (∑ j : J, ((ext_ξ η j).val : ℂ))) =
      (∏ j ∈ Z, E j.1 0) *
        ((∏ j' : J', E j'.1 ((η j').val : ℂ)) *
          starRingEnd ℂ (E i₀ (∑ j' : J', ((η j').val : ℂ)))) := by
    intro η
    have hprod_split :
        ∏ j : J, E j.1 ((ext_ξ η j).val : ℂ) =
          (∏ j ∈ Z, E j.1 0) * ∏ j' : J', E j'.1 ((η j').val : ℂ) := by
      have h1 := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset J)
        (fun j : J => j ∈ Z) (fun j : J => E j.1 ((ext_ξ η j).val : ℂ))).symm
      rw [h1]
      congr 1
      · have hfilt : (Finset.univ : Finset J).filter (fun j : J => j ∈ Z) = Z := by
          ext j; simp
        rw [hfilt]
        apply Finset.prod_congr rfl
        intro j hj
        simp [ext_ξ, hj]
      · symm
        refine Finset.prod_nbij (fun j' : J' => (⟨j'.1, hmemJ j'⟩ : J)) ?_ ?_ ?_ ?_
        · intro j' _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotZ j'⟩
        · intro a _ b _ h
          exact Subtype.ext (congrArg (fun x : J => x.1) h)
        · intro j hj
          have hnz : j ∉ Z := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1, hmemJ' j hnz⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        · intro j' _
          simp only [ext_ξ, dif_neg (hnotZ j')]
    have hsum_split :
        ∑ j : J, ((ext_ξ η j).val : ℂ) = ∑ j' : J', ((η j').val : ℂ) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J)
        (fun j : J => j ∈ Z) (fun j : J => ((ext_ξ η j).val : ℂ))).symm
      rw [h1]
      have hzero : ∑ j ∈ (Finset.univ : Finset J).filter (fun j : J => j ∈ Z),
          ((ext_ξ η j).val : ℂ) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjZ : j ∈ Z := (Finset.mem_filter.mp hj).2
        simp [ext_ξ, hjZ]
      rw [hzero, zero_add]
      symm
      refine Finset.sum_nbij (fun j' : J' => (⟨j'.1, hmemJ j'⟩ : J)) ?_ ?_ ?_ ?_
      · intro j' _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotZ j'⟩
      · intro a _ b _ h
        exact Subtype.ext (congrArg (fun x : J => x.1) h)
      · intro j hj
        have hnz : j ∉ Z := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.1, hmemJ' j hnz⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      · intro j' _
        simp only [ext_ξ, dif_neg (hnotZ j')]
    rw [hprod_split, hsum_split, mul_assoc]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  have hfour :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1.discrete_multilinear_fourier
      I' i₀ hi₀' N A hA f
  have hM0 : ((N + 1 : ℕ) : ℂ) ^ J'.card ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero N)
  have hfour' :
      ((N + 1 : ℕ) : ℂ) ^ J'.card * ((∑ n ∈ A, ∏ i ∈ I', f i n : ℝ) : ℂ) =
        ∑ η : J' → Fin (N + 1),
          (∏ j' : J', E j'.1 ((η j').val : ℂ)) *
            starRingEnd ℂ (E i₀ (∑ j' : J', ((η j').val : ℂ))) := by
    rw [hfour, ← mul_assoc, mul_one_div_cancel hM0, one_mul]
  exact hfour'.symm

private lemma bounded_f_prod
    {k : ℕ} (m : Fin (k + 2) → ℕ) (hinj : Function.Injective m)
    {W : ℕ} (hW : 0 < W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ (k + 2) + Finset.univ.sup m → p ∣ W)
    (r : ZMod W) (I' : Finset (Fin (k + 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ∏ i ∈ I', ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1)| ≤ C := by
  classical
  have hsub_bound : ∀ T ∈ I'.powerset,
      ∃ C_T : ℝ, 0 < C_T ∧ ∀ᶠ N : ℕ in Filter.atTop,
        (W : ℝ) / (N : ℝ) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ∏ i ∈ T, ArithmeticFunction.vonMangoldt (n + m i) ≤ C_T := by
    intro T _
    by_cases hT : T.Nonempty
    · let k' : ℕ := T.card
      have hk' : 1 ≤ k' := Finset.Nonempty.card_pos hT
      let e : Fin k' ≃ T := T.equivFin.symm
      let t : Fin k' → ℕ := fun j => m (e j).1
      have ht_inj : Function.Injective t := fun a b hab =>
        e.injective (Subtype.ext (hinj hab))
      have hk'_le : k' ≤ k + 2 := by
        calc
          k' = T.card := rfl
          _ ≤ (Finset.univ : Finset (Fin (k + 2))).card := Finset.card_le_card (Finset.subset_univ T)
          _ = k + 2 := by simp
      have hsup_le : Finset.univ.sup t ≤ Finset.univ.sup m := by
        rw [Finset.sup_le_iff]
        intro j _
        exact Finset.le_sup (Finset.mem_univ (e j).1)
      obtain ⟨CT, hCT_pos, hCT_ev⟩ :=
        selberg_vonMangoldt_prod_bound hk' t ht_inj hW
          (fun p hp hle => hW_primes p hp (by omega)) r
      refine ⟨CT, hCT_pos, ?_⟩
      filter_upwards [hCT_ev] with N hN
      have hprod_eq : ∀ n : ℕ,
          ∏ i ∈ T, ArithmeticFunction.vonMangoldt (n + m i) =
            ∏ j : Fin k', ArithmeticFunction.vonMangoldt (n + t j) := by
        intro n
        rw [← Finset.prod_coe_sort T]
        exact (Fintype.prod_equiv e _ _ (fun j => rfl)).symm
      simpa only [hprod_eq] using hN
    · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst hTe
      refine ⟨(W : ℝ) + 1, by positivity, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      set A := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      have hA_card : (A.card : ℝ) ≤ (N : ℝ) := by
        have hle : A.card ≤ N := by
          calc
            A.card ≤ (Finset.Ioc 0 N).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = N := by simp
        exact_mod_cast hle
      have hsum : ∑ _n ∈ A, (1 : ℝ) = (A.card : ℝ) := by simp
      simp only [Finset.prod_empty, hsum]
      calc
        (W : ℝ) / (N : ℝ) * (A.card : ℝ) ≤ (W : ℝ) / (N : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hA_card (by positivity)
        _ = (W : ℝ) := div_mul_cancel₀ _ hNpos.ne'
        _ ≤ (W : ℝ) + 1 := by linarith
  choose C_T hC_T_pos hC_T_ev using hsub_bound
  refine ⟨(∑ T ∈ I'.powerset.attach, C_T T.1 T.2) + 1, ?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ T ∈ I'.powerset.attach, C_T T.1 T.2 :=
      Finset.sum_nonneg (fun T _ => (hC_T_pos T.1 T.2).le)
    linarith
  · have hall : ∀ᶠ N : ℕ in Filter.atTop,
        ∀ T ∈ I'.powerset.attach,
          (W : ℝ) / (N : ℝ) *
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              ∏ i ∈ T.1, ArithmeticFunction.vonMangoldt (n + m i) ≤ C_T T.1 T.2 :=
      Filter.eventually_all_finset I'.powerset.attach |>.mpr (fun T _ => hC_T_ev T.1 T.2)
    filter_upwards [hall, Filter.eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    set A := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W : ℝ) / (N : ℝ))]
    have hsum_le :
        |∑ n ∈ A, ∏ i ∈ I', ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1)| ≤
          ∑ T ∈ I'.powerset, ∑ n ∈ A, ∏ i ∈ T, ArithmeticFunction.vonMangoldt (n + m i) := by
      calc
        |∑ n ∈ A, ∏ i ∈ I', ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1)|
            ≤ ∑ n ∈ A, |∏ i ∈ I', ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ n ∈ A, ∏ i ∈ I', |(W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1| := by
              apply Finset.sum_congr rfl; intro n _; exact Finset.abs_prod _ _
        _ ≤ ∑ n ∈ A, ∏ i ∈ I', (ArithmeticFunction.vonMangoldt (n + m i) + 1) := by
              apply Finset.sum_le_sum; intro n _
              apply Finset.prod_le_prod (fun i _ => abs_nonneg _)
                (fun i _ => abs_f_le_vonMangoldt_add_one hW (n + m i))
        _ = ∑ n ∈ A, ∑ T ∈ I'.powerset, ∏ i ∈ T, ArithmeticFunction.vonMangoldt (n + m i) := by
              apply Finset.sum_congr rfl; intro n _
              rw [Finset.prod_add]
              apply Finset.sum_congr rfl; intro T _; simp
        _ = ∑ T ∈ I'.powerset, ∑ n ∈ A, ∏ i ∈ T, ArithmeticFunction.vonMangoldt (n + m i) :=
              Finset.sum_comm
    calc
      (W : ℝ) / (N : ℝ) *
          |∑ n ∈ A, ∏ i ∈ I', ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1)|
          ≤ (W : ℝ) / (N : ℝ) *
              ∑ T ∈ I'.powerset, ∑ n ∈ A, ∏ i ∈ T, ArithmeticFunction.vonMangoldt (n + m i) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ∑ T ∈ I'.powerset, (W : ℝ) / (N : ℝ) *
            ∑ n ∈ A, ∏ i ∈ T, ArithmeticFunction.vonMangoldt (n + m i) :=
            Finset.mul_sum _ _ _
      _ = ∑ T ∈ I'.powerset.attach, (W : ℝ) / (N : ℝ) *
            ∑ n ∈ A, ∏ i ∈ T.1, ArithmeticFunction.vonMangoldt (n + m i) :=
            (Finset.sum_attach I'.powerset _).symm
      _ ≤ ∑ T ∈ I'.powerset.attach, C_T T.1 T.2 :=
            Finset.sum_le_sum (fun T hT => hN T hT)
      _ ≤ (∑ T ∈ I'.powerset.attach, C_T T.1 T.2) + 1 := by linarith

private lemma tendsto_E0_norm_div_succ {W : ℕ} (hW : 0 < W) (r : ZMod W) (c : ℕ)
    (hu : IsUnit (r + (c : ZMod W))) :
    Tendsto (fun N : ℕ =>
      ‖(∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + c) - 1 : ℝ) : ℂ)) /
        ((N + 1 : ℕ) : ℂ)‖) atTop (𝓝 0) := by
  have hAP : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.H1 := by
    intro q hq a ha
    have : NeZero q := ⟨hq.ne'⟩
    have hT : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    have h := ((OMAPNT.tendsto_psiAP a ha).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (q.totient : ℝ)
    rw [mul_inv_cancel₀ hT] at h
    refine h.congr' ?_
    filter_upwards with N
    simp only [Function.comp_apply, OMAPNT.psiAP, Nat.floor_natCast, OMAPNT.Icc_one_eq_Ioc_zero,
      ArithmeticFunction.vonMangoldt.residueClass, Set.indicator, Set.mem_ofPred_eq,
      Finset.sum_filter, mul_div_assoc, div_mul_eq_mul_div]
  have hWne : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have h1 := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.tendsto_shift_psiAP
    hAP W hW r c hu
  have h2 := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.tendsto_residue_class_density
    W hW r
  have hsub := (h1.sub h2).const_mul (1 / (W : ℝ))
  rw [sub_self, mul_zero] at hsub
  have hreal : Tendsto (fun N : ℕ =>
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + c) - 1)) / (N : ℝ))
      atTop (𝓝 0) := by
    refine hsub.congr' ?_
    filter_upwards with N
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp [hWne]
  have habs : Tendsto (fun N : ℕ =>
      |∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + c) - 1)| / (N : ℝ))
      atTop (𝓝 0) := by
    have hnorm := hreal.abs
    rw [abs_zero] at hnorm
    refine hnorm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    rw [abs_div, abs_of_pos hNpos]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ habs
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
  rw [norm_div, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hNpos hNle

end higherOrderBoundaryH1

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro k m _ _ hinj _ I _ i₀ hi₀ ε hε
  classical
  set M : ℕ := (k + 2) + Finset.univ.sup m
  let P_prime : ℕ → Prop := fun p => p.Prime ∧ 3 ≤ p
  let s₀ : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} :=
    ((Finset.range (M + 1)).filter P_prime).attach.image
      (fun x => ⟨x.1, by exact (Finset.mem_filter.mp x.2).2⟩)
  filter_upwards [Filter.eventually_ge_atTop s₀] with s hs
  intro W r hr
  have hW : 0 < W := by
    change 0 < 2 * ∏ q ∈ s, (q : ℕ)
    have hprod : 0 < ∏ q ∈ s, (q : ℕ) := Finset.prod_pos fun q _ => q.2.1.pos
    omega
  have hW_primes : ∀ p : ℕ, p.Prime → p ≤ M → p ∣ W := by
    intro p hp hpM
    change p ∣ 2 * ∏ q ∈ s, (q : ℕ)
    by_cases hp2 : p = 2
    · subst hp2
      exact dvd_mul_right 2 _
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      let q : {q : ℕ // q.Prime ∧ 3 ≤ q} := ⟨p, hp, hp3⟩
      have hqs₀ : q ∈ s₀ := by
        dsimp only [s₀]
        refine Finset.mem_image.mpr ?_
        have hmem : p ∈ (Finset.range (M + 1)).filter P_prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp3⟩
        exact ⟨⟨p, hmem⟩, Finset.mem_attach _ _, rfl⟩
      have hqs : q ∈ s := hs hqs₀
      exact dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} => (q : ℕ)) hqs) 2
  set J := I.erase i₀
  set P : Finset (Finset J) := (Finset.univ : Finset J).powerset.filter Finset.Nonempty
  set δ : ℝ := ε / ((P.card : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  set f : Fin (k + 2) → ℕ → ℝ := fun i n =>
    (W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1
  have hZ_small : ∀ Z ∈ P,
      ∀ᶠ N : ℕ in Filter.atTop,
        let A := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
        let I' := I \ Z.image Subtype.val
        (∏ j ∈ Z, ‖(∑ n ∈ A, (f j.1 n : ℂ)) / ((N + 1 : ℕ) : ℂ)‖) *
          |(W : ℝ) / (N : ℝ) * ∑ n ∈ A, ∏ i ∈ I', f i n| < δ := by
    intro Z hZP
    have hZne : Z.Nonempty := (Finset.mem_filter.mp hZP).2
    set I' := I \ Z.image Subtype.val
    obtain ⟨CZ, hCZ_pos, hCZ_ev⟩ := bounded_f_prod m hinj hW hW_primes r I'
    have hprod_zero :
        Filter.Tendsto (fun N : ℕ =>
          ∏ j ∈ Z, ‖(∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (f j.1 n : ℂ)) / ((N + 1 : ℕ) : ℂ)‖) Filter.atTop (nhds 0) := by
      have h0 : (∏ _j ∈ Z, (0 : ℝ)) = 0 := by
        obtain ⟨j₀, hj₀⟩ := hZne
        exact Finset.prod_eq_zero hj₀ rfl
      rw [← h0]
      exact tendsto_finsetProd Z (fun j _ => tendsto_E0_norm_div_succ hW r (m j.1) (hr j.1))
    have hprod_small :
        ∀ᶠ N : ℕ in Filter.atTop,
          ∏ j ∈ Z, ‖(∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (f j.1 n : ℂ)) / ((N + 1 : ℕ) : ℂ)‖ < δ / CZ :=
      hprod_zero.eventually (gt_mem_nhds (div_pos hδ_pos hCZ_pos))
    filter_upwards [hCZ_ev, hprod_small] with N hCZ_N hprod_N
    have hprod_nn : 0 ≤ ∏ j ∈ Z, ‖(∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        (f j.1 n : ℂ)) / ((N + 1 : ℕ) : ℂ)‖ :=
      Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    calc
      (∏ j ∈ Z, ‖(∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (f j.1 n : ℂ)) / ((N + 1 : ℕ) : ℂ)‖) *
        |(W : ℝ) / (N : ℝ) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r), ∏ i ∈ I', f i n|
          ≤ (∏ j ∈ Z, ‖(∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (f j.1 n : ℂ)) / ((N + 1 : ℕ) : ℂ)‖) * CZ :=
            mul_le_mul_of_nonneg_left hCZ_N hprod_nn
      _ < (δ / CZ) * CZ := mul_lt_mul_of_pos_right hprod_N hCZ_pos
      _ = δ := div_mul_cancel₀ δ hCZ_pos.ne'
  have hall_Z := (Filter.eventually_all_finset P).mpr hZ_small
  filter_upwards [hall_Z, Filter.eventually_ge_atTop 1] with N hN_Z hN1
  set A := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set E : Fin (k + 2) → ℂ → ℂ := fun i x =>
    ∑ n ∈ A, (f i n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (x * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  have hE0 : ∀ i : Fin (k + 2), E i 0 = ∑ n ∈ A, (f i n : ℂ) := by
    intro i; simp [E]
  have hM0 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hIE := sum_filter_exists_zero N (fun ξ : J → Fin (N + 1) =>
    (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
      starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ))))
  have hgoal_rw :
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ J.card)) *
        ∑ ξ ∈ (Finset.univ : Finset (J → Fin (N + 1))).filter (fun ξ => ∃ j : J, (ξ j).val = 0),
          (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
            starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ))) =
      - ∑ Z ∈ P, ((-1 : ℂ) ^ Z.card) *
          (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ J.card)) *
            ∑ ξ ∈ (Finset.univ : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0),
              (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
                starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ)))) := by
    rw [hIE, mul_neg, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro Z _
    ring
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ J.card)) *
        ∑ ξ ∈ (Finset.univ : Finset (J → Fin (N + 1))).filter (fun ξ => ∃ j : J, (ξ j).val = 0),
          (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
            starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ)))‖ < ε
  rw [hgoal_rw, norm_neg]
  calc
    ‖∑ Z ∈ P, ((-1 : ℂ) ^ Z.card) *
        (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ J.card)) *
          ∑ ξ ∈ (Finset.univ : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0),
            (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
              starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ))))‖
        ≤ ∑ Z ∈ P, ‖((-1 : ℂ) ^ Z.card) *
            (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ J.card)) *
              ∑ ξ ∈ (Finset.univ : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0),
                (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
                  starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ))))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _Z ∈ P, δ := by
          apply Finset.sum_le_sum
          intro Z hZP
          set I' := I \ Z.image Subtype.val
          have hslice := sum_filter_forall_zero_eq I i₀ hi₀ N A (Finset.filter_subset _ _) f Z
          have hcard := card_erase_sdiff_eq I i₀ Z
          have hMJ'0 : ((N + 1 : ℕ) : ℂ) ^ (I'.erase i₀).card ≠ 0 := pow_ne_zero _ hM0
          have hnorm_term :
              ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ J.card)) *
                ∑ ξ ∈ (Finset.univ : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0),
                  (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
                    starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ))) =
              (∏ j ∈ Z, (E j.1 0 / ((N + 1 : ℕ) : ℂ))) *
                (((W : ℝ) / (N : ℝ) * ∑ n ∈ A, ∏ i ∈ I', f i n : ℝ) : ℂ) := by
            rw [hslice, hcard, pow_add, Finset.prod_div_distrib, Finset.prod_const,
              Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
            field_simp [hMJ'0]
            dsimp only [E, I']
            simp only [mul_zero, zero_mul, zero_div]
            rfl
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnorm_term, norm_mul,
            norm_prod, Complex.norm_real, Real.norm_eq_abs]
          simp_rw [hE0]
          exact (hN_Z Z hZP).le
    _ = (P.card : ℝ) * δ := by simp
    _ < ε := by
          dsimp only [δ]
          have hpos : (0 : ℝ) < (P.card : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith

