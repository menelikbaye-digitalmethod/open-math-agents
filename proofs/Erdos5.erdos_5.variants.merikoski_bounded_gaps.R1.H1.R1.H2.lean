import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H2`

Elementary Erdős–Rankin / Westzynthius covering of `[h 0, h (k - 1)] \ {h 0, ..., h (k - 1)}`
by primes dividing a squarefree `W ≤ X ^ (1 / 100)` avoiding any single prime `p₀`, with `h i`
approximating `β i * log X`.

Credits & reuse:
- `OMAPNT` (`tendsto_psiAP`): Prime Number Theorem in arithmetic progressions kit from merged
  `proofs/HardyLittlewood.first_hardy_littlewood_conjecture.R2.H1.lean` by @hoodbroskillson.
- Greedy prime-sieve stage adapted from `proofs/Erdos5.erdos_5.variants.westzynthius.lean`
  by @mucoucah / @ldy985.
-/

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

end OMAPNT
end kitPNT

namespace OMA.MerikoskiBoundedGapsH2

open Filter Real Finset
open scoped Topology Classical

/-! ### Part 1: Primes in short linear intervals `(α L, β L]` in a coprime residue class -/

lemma sum_vonMangoldt_not_prime_eq (x : ℝ) :
    (∑ k ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi x - Chebyshev.theta x := by
  rw [OMAPNT.Icc_one_eq_Ioc_zero]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime
    (fun k => ArithmeticFunction.vonMangoldt k)).symm
  have htheta : (∑ k ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt k) =
      Chebyshev.theta x := by
    rw [Chebyshev.theta]
    exact Finset.sum_congr rfl fun p hp =>
      ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
  rw [Chebyshev.psi] at *
  linarith

lemma exists_prime_Ioc_mod {Q : ℕ} (hQ : 1 ≤ Q) (c : ℕ) (hc : Nat.Coprime c Q)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∀ᶠ L : ℝ in atTop, ∀ p₀ : ℕ,
      ∃ p : ℕ, p.Prime ∧ p ≠ p₀ ∧ α * L < (p : ℝ) ∧ (p : ℝ) ≤ β * L ∧ p % Q = c % Q := by
  letI : NeZero Q := ⟨by omega⟩
  have hβ : 0 < β := lt_trans hα hαβ
  let b : ZMod Q := (c : ZMod Q)
  have hb : IsUnit b := (ZMod.isUnit_iff_coprime c Q).mpr hc
  have hlim_β : Tendsto (fun L : ℝ => β * (OMAPNT.psiAP b (β * L) / (β * L))) atTop
      (𝓝 (β * (Q.totient : ℝ)⁻¹)) :=
    ((OMAPNT.tendsto_psiAP b hb).comp (tendsto_id.const_mul_atTop hβ)).const_mul β
  have hlim_α : Tendsto (fun L : ℝ => α * (OMAPNT.psiAP b (α * L) / (α * L))) atTop
      (𝓝 (α * (Q.totient : ℝ)⁻¹)) :=
    ((OMAPNT.tendsto_psiAP b hb).comp (tendsto_id.const_mul_atTop hα)).const_mul α
  have hlim_diff : Tendsto (fun L : ℝ => (OMAPNT.psiAP b (β * L) - OMAPNT.psiAP b (α * L)) / L)
      atTop (𝓝 ((β - α) * (Q.totient : ℝ)⁻¹)) := by
    rw [show (β - α) * (Q.totient : ℝ)⁻¹ = β * (Q.totient : ℝ)⁻¹ - α * (Q.totient : ℝ)⁻¹ by ring]
    refine (hlim_β.sub hlim_α).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hL0 : L ≠ 0 := hL.ne'
    have hα0 : α ≠ 0 := hα.ne'
    have hβ0 : β ≠ 0 := hβ.ne'
    field_simp
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have herr_log : Tendsto (fun L : ℝ => Real.log (β * L) / L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      simpa using h
    have h2 : Tendsto (fun L : ℝ => β * (Real.log (β * L) / (β * L))) atTop (𝓝 (β * 0)) :=
      (h1.comp (tendsto_id.const_mul_atTop hβ)).const_mul β
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hL0 : L ≠ 0 := hL.ne'
    have hβ0 : β ≠ 0 := hβ.ne'
    field_simp
  have herr_sqrt : Tendsto (fun L : ℝ => C' * Real.sqrt (β * L) / L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => C' * Real.sqrt β / Real.sqrt L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [Real.sqrt_mul hβ.le, div_eq_div_iff (Real.sqrt_pos.mpr hL).ne' hL.ne']
    calc C' * Real.sqrt β * L
        = C' * Real.sqrt β * (Real.sqrt L * Real.sqrt L) := by rw [Real.mul_self_sqrt hL.le]
      _ = C' * (Real.sqrt β * Real.sqrt L) * Real.sqrt L := by ring
  have hpos_lim : 0 < (β - α) * (Q.totient : ℝ)⁻¹ := by
    have htot : 0 < Q.totient := Nat.totient_pos.mpr hQ
    have : 0 < β - α := sub_pos.mpr hαβ
    positivity
  have hev1 := hlim_diff.eventually
    (Ioi_mem_nhds (show (β - α) * (Q.totient : ℝ)⁻¹ / 2 < (β - α) * (Q.totient : ℝ)⁻¹ by linarith))
  have herr_sum : Tendsto (fun L : ℝ => Real.log (β * L) / L + C' * Real.sqrt (β * L) / L)
      atTop (𝓝 0) := by
    simpa using herr_log.add herr_sqrt
  have hev2 := herr_sum.eventually
    (Iio_mem_nhds (show (0 : ℝ) < (β - α) * (Q.totient : ℝ)⁻¹ / 2 by positivity))
  filter_upwards [hev1, hev2, eventually_ge_atTop (max (2 / α) (2 / β))] with L hdiff herr hLge p₀
  have hLα : 2 ≤ α * L := by
    have : 2 / α ≤ L := (le_max_left _ _).trans hLge
    linarith [(div_le_iff₀ hα).mp this]
  have hLpos : 0 < L := by
    have : 0 < α * L := by linarith
    nlinarith
  have hαL_le_βL : α * L ≤ β * L := mul_le_mul_of_nonneg_right hαβ.le hLpos.le
  set A := ⌊α * L⌋₊
  set B := ⌊β * L⌋₊
  have hAB : A ≤ B := Nat.floor_le_floor hαL_le_βL
  have hA1 : 1 ≤ A := Nat.le_floor (by norm_num; linarith)
  by_contra hno
  push_neg at hno
  have hsplit_Icc : Finset.Icc 1 B = Finset.Icc 1 A ∪ Finset.Icc (A + 1) B := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj_Icc : Disjoint (Finset.Icc 1 A) (Finset.Icc (A + 1) B) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hpsi_sub : OMAPNT.psiAP b (β * L) - OMAPNT.psiAP b (α * L) =
      ∑ k ∈ Finset.Icc (A + 1) B, ArithmeticFunction.vonMangoldt.residueClass b k := by
    simp only [OMAPNT.psiAP, A, B]
    rw [hsplit_Icc, Finset.sum_union hdisj_Icc]
    ring
  let I := Finset.Icc (A + 1) B
  have hsum_split : (∑ k ∈ I, ArithmeticFunction.vonMangoldt.residueClass b k) =
      (∑ k ∈ I.filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass b k) +
      (∑ k ∈ I.filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt.residueClass b k) :=
    (Finset.sum_filter_add_sum_filter_not I Nat.Prime _).symm
  have hprime_le : (∑ k ∈ I.filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass b k) ≤
      Real.log (β * L) := by
    have hsub_p₀ : ∀ k ∈ I.filter Nat.Prime, k ≠ p₀ →
        ArithmeticFunction.vonMangoldt.residueClass b k = 0 := by
      intro k hk hne
      obtain ⟨hkI, hkP⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkA, hkB⟩ := Finset.mem_Icc.mp hkI
      have hk_gt : α * L < (k : ℝ) := by
        have h1 : α * L < (A : ℝ) + 1 := Nat.lt_floor_add_one (α * L)
        have h2 : (A : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkA
        linarith
      have hk_le : (k : ℝ) ≤ β * L :=
        (show (k : ℝ) ≤ (B : ℝ) by exact_mod_cast hkB).trans (Nat.floor_le (by positivity))
      have hmod_ne : k % Q ≠ c % Q := hno k hkP hne hk_gt hk_le
      have hzmod_ne : (k : ZMod Q) ≠ b := by
        intro heq
        exact hmod_ne ((ZMod.natCast_eq_natCast_iff k c Q).mp heq)
      exact Set.indicator_of_notMem (s := {n : ℕ | (n : ZMod Q) = b}) hzmod_ne _
    have hle_single : (∑ k ∈ I.filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass b k) ≤
        ∑ k ∈ (I.filter Nat.Prime).filter (fun k => k = p₀),
          ArithmeticFunction.vonMangoldt.residueClass b k := by
      rw [← Finset.sum_filter_add_sum_filter_not (I.filter Nat.Prime) (fun k => k = p₀)]
      have hz : ∑ k ∈ (I.filter Nat.Prime).filter (fun k => ¬ k = p₀),
          ArithmeticFunction.vonMangoldt.residueClass b k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        exact hsub_p₀ k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2
      rw [hz, add_zero]
    refine hle_single.trans ?_
    by_cases hp_mem : p₀ ∈ I.filter Nat.Prime
    · obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp_mem
      have hflt : (I.filter Nat.Prime).filter (fun k => k = p₀) = {p₀} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨⟨h ▸ hpI, h ▸ hpP⟩, h⟩⟩
      rw [hflt, Finset.sum_singleton]
      have hpB : (p₀ : ℝ) ≤ β * L :=
        (show (p₀ : ℝ) ≤ (B : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hpI).2).trans
          (Nat.floor_le (by positivity))
      calc ArithmeticFunction.vonMangoldt.residueClass b p₀
          ≤ ArithmeticFunction.vonMangoldt p₀ :=
            ArithmeticFunction.vonMangoldt.residueClass_le b p₀
        _ = Real.log p₀ := ArithmeticFunction.vonMangoldt_apply_prime hpP
        _ ≤ Real.log (β * L) := Real.log_le_log (by exact_mod_cast hpP.pos) hpB
    · have hflt : (I.filter Nat.Prime).filter (fun k => k = p₀) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k hk heq
        exact hp_mem (heq ▸ hk)
      rw [hflt, Finset.sum_empty]
      exact Real.log_nonneg (by linarith)
  have hnonprime_le : (∑ k ∈ I.filter (fun k => ¬ k.Prime),
      ArithmeticFunction.vonMangoldt.residueClass b k) ≤ C' * Real.sqrt (β * L) := by
    have hsub : I.filter (fun k => ¬ k.Prime) ⊆ (Finset.Icc 1 B).filter (fun k => ¬ k.Prime) := by
      refine Finset.filter_subset_filter _ ?_
      intro k hk
      simp only [I, Finset.mem_Icc] at hk ⊢
      omega
    calc (∑ k ∈ I.filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt.residueClass b k)
        ≤ ∑ k ∈ I.filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k :=
          Finset.sum_le_sum fun k _ => ArithmeticFunction.vonMangoldt.residueClass_le b k
      _ ≤ ∑ k ∈ (Finset.Icc 1 B).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
            ArithmeticFunction.vonMangoldt_nonneg
      _ = Chebyshev.psi (β * L) - Chebyshev.theta (β * L) := sum_vonMangoldt_not_prime_eq (β * L)
      _ ≤ C * Real.sqrt (β * L) := hC (β * L)
      _ ≤ C' * Real.sqrt (β * L) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)
  have htot_le : OMAPNT.psiAP b (β * L) - OMAPNT.psiAP b (α * L) ≤
      Real.log (β * L) + C' * Real.sqrt (β * L) := by
    rw [hpsi_sub, hsum_split]
    linarith
  have hdiv_le : (OMAPNT.psiAP b (β * L) - OMAPNT.psiAP b (α * L)) / L ≤
      Real.log (β * L) / L + C' * Real.sqrt (β * L) / L := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right htot_le hLpos.le
  linarith

/-! ### Part 2: Greedy, `p₀`-avoiding zero-stage count, and difference-avoiding one-by-one stage -/

lemma greedy_stage (S : Finset ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) :
    ∃ a : ℕ → ℕ, ((S.filter (fun j => ∀ p ∈ T, j % p ≠ a p)).card : ℝ) ≤
      Real.exp (-(∑ p ∈ T, (1 : ℝ) / p)) * S.card := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert q T' hq ih =>
    obtain ⟨a, ha⟩ := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
    have hqpos : 0 < q := hT q (Finset.mem_insert_self q T')
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqpos
    obtain ⟨r, _, hfib⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := S.filter (fun j => ∀ p ∈ T', j % p ≠ a p)) (t := Finset.range q)
      (f := fun j => j % q)
      (b := ((S.filter (fun j => ∀ p ∈ T', j % p ≠ a p)).card : ℝ) / q)
      (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hqpos))
      ⟨0, Finset.mem_range.mpr hqpos⟩
      (by rw [Finset.card_range, nsmul_eq_mul]; exact le_of_eq (by field_simp))
    refine ⟨Function.update a q r, ?_⟩
    set S1 := S.filter (fun j => ∀ p ∈ T', j % p ≠ a p)
    set F := S1.filter (fun j => j % q = r)
    set S2 := S.filter (fun j => ∀ p ∈ insert q T', j % p ≠ Function.update a q r p)
    have hfib' : (S1.card : ℝ) / q ≤ F.card := hfib
    have hsub : S2 ∪ F ⊆ S1 := by
      intro j hj
      rcases Finset.mem_union.mp hj with h | h
      · obtain ⟨hjS, hjP⟩ := Finset.mem_filter.mp h
        refine Finset.mem_filter.mpr ⟨hjS, fun p hp => ?_⟩
        have h3 := hjP p (Finset.mem_insert_of_mem hp)
        have hne : p ≠ q := by rintro rfl; exact hq hp
        rwa [Function.update_of_ne hne] at h3
      · exact (Finset.mem_filter.mp h).1
    have hdisj : Disjoint S2 F := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have h3 := (Finset.mem_filter.mp h1).2 q (Finset.mem_insert_self q T')
      rw [Function.update_self] at h3
      exact h3 (Finset.mem_filter.mp h2).2
    have hcard : S2.card + F.card ≤ S1.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    have hcardR : (S2.card : ℝ) + F.card ≤ S1.card := by exact_mod_cast hcard
    have h1 : (S2.card : ℝ) ≤ (1 - 1 / q) * S1.card := by
      have e : (1 - 1 / (q : ℝ)) * S1.card = S1.card - S1.card / q := by ring
      rw [e]; linarith
    have h2 : (1 - 1 / (q : ℝ)) ≤ Real.exp (-(1 / (q : ℝ))) := Real.one_sub_le_exp_neg _
    rw [Finset.sum_insert hq, neg_add, Real.exp_add]
    calc (S2.card : ℝ) ≤ (1 - 1 / q) * S1.card := h1
      _ ≤ Real.exp (-(1 / (q : ℝ))) * S1.card :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ ≤ Real.exp (-(1 / (q : ℝ))) * (Real.exp (-(∑ p ∈ T', (1 : ℝ) / p)) * S.card) :=
          mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le
      _ = _ := by ring

lemma strip_prime_pow {p₀ : ℕ} (hp₀ : 2 ≤ p₀) :
    ∀ n : ℕ, 1 ≤ n → ∃ e u : ℕ, n = p₀ ^ e * u ∧ 1 ≤ u ∧ ¬ p₀ ∣ u := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases hdvd : p₀ ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hn1
        · exact hpos
      have hmlt : m < p₀ * m := by
        calc m = 1 * m := (one_mul m).symm
          _ < p₀ * m := Nat.mul_lt_mul_of_pos_right hp₀ hm1
      obtain ⟨e, u, hmu, hu1, hundvd⟩ := ih m hmlt hm1
      refine ⟨e + 1, u, ?_, hu1, hundvd⟩
      rw [pow_succ', mul_assoc, ← hmu]
    · exact ⟨0, n, by simp, hn1, hdvd⟩

lemma pow4_le_const_two_pow (e : ℕ) : e ^ 4 ≤ 64 * 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    by_cases h : e ≤ 7
    · interval_cases e <;> norm_num
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, e = d + 8 := ⟨e - 8, by omega⟩
      have h1 : (d + 8 + 1) ^ 4 ≤ 2 * (d + 8) ^ 4 := by
        have hd3 : 0 ≤ d ^ 3 := Nat.zero_le _
        have hd4 : 0 ≤ d ^ 4 := Nat.zero_le _
        ring_nf
        nlinarith [sq_nonneg d]
      calc (d + 8 + 1) ^ 4 ≤ 2 * (d + 8) ^ 4 := h1
        _ ≤ 2 * (64 * 2 ^ (d + 8)) := Nat.mul_le_mul_left 2 ih
        _ = 64 * 2 ^ (d + 8 + 1) := by rw [pow_succ]; ring

lemma exp_bound_fourth_root {e N : ℕ} (hpow : 2 ^ e ≤ N) :
    e ≤ 3 * N.sqrt.sqrt + 3 := by
  by_contra hgt
  push_neg at hgt
  set r := N.sqrt.sqrt
  have h1 : (r + 1) ^ 2 > N.sqrt := by
    have := Nat.lt_succ_sqrt N.sqrt
    linarith [show (r + 1) ^ 2 = (r + 1) * (r + 1) by ring]
  have h2 : (N.sqrt + 1) ^ 2 > N := by
    have := Nat.lt_succ_sqrt N
    linarith [show (N.sqrt + 1) ^ 2 = (N.sqrt + 1) * (N.sqrt + 1) by ring]
  have h3 : N < (r + 1) ^ 4 := by
    have hr1 : N.sqrt + 1 ≤ (r + 1) ^ 2 := h1
    have hsq : (N.sqrt + 1) ^ 2 ≤ ((r + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hr1 2
    calc N < (N.sqrt + 1) ^ 2 := h2
      _ ≤ ((r + 1) ^ 2) ^ 2 := hsq
      _ = (r + 1) ^ 4 := by ring
  have he_ge : 3 * (r + 1) < e := by omega
  have he4 : 81 * (r + 1) ^ 4 < e ^ 4 := by
    calc 81 * (r + 1) ^ 4 = (3 * (r + 1)) ^ 4 := by ring
      _ < e ^ 4 := Nat.pow_lt_pow_left he_ge (by norm_num)
  have h64 : e ^ 4 ≤ 64 * N := (pow4_le_const_two_pow e).trans (Nat.mul_le_mul_left 64 hpow)
  omega

lemma count_S1_avoid (D z m p₀ : ℕ) (hD : 1 ≤ D) (hz2 : 2 ≤ z) (S : Finset ℕ)
    (hS : ∀ j ∈ S, 1 ≤ j ∧ j ≤ D * m ∧
      ∀ p, p.Prime → z ≤ p → p ≤ m → p ≠ p₀ → ¬ p ∣ j) :
    (S.card : ℝ) ≤ (3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) *
        2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) +
      D * (Nat.primeCounting (D * m) : ℝ) := by
  classical
  set N := D * m
  set E := 3 * N.sqrt.sqrt + 4
  let p_base : ℕ := if z ≤ p₀ ∧ p₀ ≤ m ∧ p₀.Prime then p₀ else 2
  have hp_base2 : 2 ≤ p_base := by
    dsimp [p_base]
    split_ifs with h
    · omega
    · exact le_rfl
  have hsub : S ⊆ Finset.image (fun pr : ℕ × ℕ => p_base ^ pr.1 * pr.2)
        (Finset.range E ×ˢ Nat.smoothNumbersUpTo N z) ∪
      Finset.image (fun pr : ℕ × ℕ => pr.1 * pr.2)
        (Finset.range D ×ˢ Nat.primesLE N) := by
    intro j hj
    obtain ⟨hj1, hjN, hjP⟩ := hS j hj
    by_cases hp_case : z ≤ p₀ ∧ p₀ ≤ m ∧ p₀.Prime
    · have hpb : p_base = p₀ := if_pos hp_case
      obtain ⟨e, u, hju, hu1, hundvd⟩ := strip_prime_pow (by omega : 2 ≤ p₀) j hj1
      have huN : u ≤ N := by
        have h1 : 1 ≤ p₀ ^ e := Nat.one_le_pow e p₀ (by omega)
        calc u = 1 * u := (one_mul u).symm
          _ ≤ p₀ ^ e * u := Nat.mul_le_mul_right u h1
          _ = j := hju.symm
          _ ≤ N := hjN
      by_cases hs : u ∈ Nat.smoothNumbers z
      · have h2e : 2 ^ e ≤ N := by
          calc 2 ^ e ≤ p₀ ^ e := Nat.pow_le_pow_left (by omega) e
            _ ≤ p₀ ^ e * u := Nat.le_mul_of_pos_right _ hu1
            _ = j := hju.symm
            _ ≤ N := hjN
        have heE : e < E := by
          have := exp_bound_fourth_root h2e
          omega
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(e, u), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr heE,
            Nat.mem_smoothNumbersUpTo.mpr ⟨huN, hs⟩⟩
        · rw [hpb]; exact hju.symm
      · have hex : ∃ q, q.Prime ∧ q ∣ u ∧ z ≤ q := by
          by_contra hcon
          apply hs
          rw [Nat.mem_smoothNumbers']
          intro p hp hpu
          by_contra hlt
          exact hcon ⟨p, hp, hpu, by omega⟩
        obtain ⟨q, hq, hqu, hzq⟩ := hex
        have hqj : q ∣ j := dvd_trans hqu ⟨p₀ ^ e, by rw [hju, mul_comm]⟩
        have hqp₀ : q ≠ p₀ := fun heq => hundvd (heq ▸ hqu)
        have hqm : m < q := by
          by_contra hle
          exact hjP q hq hzq (by omega) hqp₀ hqj
        obtain ⟨t, rfl⟩ := hqj
        have ht0 : 0 < t := by
          rcases Nat.eq_zero_or_pos t with rfl | hpos
          · simp at hj1
          · exact hpos
        have ht : t < D := by
          by_contra hle
          have h1 : (m + 1) * D ≤ q * t := Nat.mul_le_mul (Nat.succ_le_of_lt hqm) (not_lt.mp hle)
          have h2 : (m + 1) * D = D * m + D := by ring
          dsimp [N] at hjN
          omega
        have hqN : q ≤ N := le_trans (Nat.le_mul_of_pos_right q ht0) hjN
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t, q), ?_, Nat.mul_comm t q⟩)
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ht, Nat.mem_primesLE.mpr ⟨hqN, hq⟩⟩
    · -- Either p₀ is not a prime in [z, m], so NO prime in [z, m] divides j at all!
      have hjP_all : ∀ p, p.Prime → z ≤ p → p ≤ m → ¬ p ∣ j := by
        intro p hp hzp hpm hpj
        by_cases heq : p = p₀
        · subst heq; exact hp_case ⟨hzp, hpm, hp⟩
        · exact hjP p hp hzp hpm heq hpj
      by_cases hs : j ∈ Nat.smoothNumbers z
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, j), ?_, by simp⟩)
        have hE0 : 0 < E := by omega
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hE0,
          Nat.mem_smoothNumbersUpTo.mpr ⟨hjN, hs⟩⟩
      · have hex : ∃ q, q.Prime ∧ q ∣ j ∧ z ≤ q := by
          by_contra hcon
          apply hs
          rw [Nat.mem_smoothNumbers']
          intro p hp hpj
          by_contra hlt
          exact hcon ⟨p, hp, hpj, by omega⟩
        obtain ⟨q, hq, hqj, hzq⟩ := hex
        have hqm : m < q := by
          by_contra hle
          exact hjP_all q hq hzq (by omega) hqj
        obtain ⟨t, rfl⟩ := hqj
        have ht0 : 0 < t := by
          rcases Nat.eq_zero_or_pos t with rfl | hpos
          · simp at hj1
          · exact hpos
        have ht : t < D := by
          by_contra hle
          have h1 : (m + 1) * D ≤ q * t := Nat.mul_le_mul (Nat.succ_le_of_lt hqm) (not_lt.mp hle)
          have h2 : (m + 1) * D = D * m + D := by ring
          dsimp [N] at hjN
          omega
        have hqN : q ≤ N := le_trans (Nat.le_mul_of_pos_right q ht0) hjN
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t, q), ?_, Nat.mul_comm t q⟩)
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ht, Nat.mem_primesLE.mpr ⟨hqN, hq⟩⟩
  have hA : (Finset.image (fun pr : ℕ × ℕ => p_base ^ pr.1 * pr.2)
      (Finset.range E ×ˢ Nat.smoothNumbersUpTo N z)).card ≤ E * (2 ^ z * N.sqrt) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
    have hc : (Nat.primesBelow z).card ≤ z :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range z)
    have hsm : (Nat.smoothNumbersUpTo N z).card ≤ 2 ^ z * N.sqrt :=
      (Nat.smoothNumbersUpTo_card_le N z).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hc))
    exact Nat.mul_le_mul_left E hsm
  have hB : (Finset.image (fun pr : ℕ × ℕ => pr.1 * pr.2)
      (Finset.range D ×ˢ Nat.primesLE N)).card ≤ D * Nat.primeCounting N := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Nat.primesLE_card_eq_primeCounting]
  have h1 : S.card ≤ E * (2 ^ z * N.sqrt) + D * Nat.primeCounting N :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hA hB))
  have h1R : (S.card : ℝ) ≤ (E : ℝ) * (2 ^ z * (N.sqrt : ℝ)) +
      D * (Nat.primeCounting N : ℝ) := by exact_mod_cast h1
  have hsqrtN : (N.sqrt : ℝ) ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
  have hsqrt2N : (N.sqrt.sqrt : ℝ) ≤ Real.sqrt (Real.sqrt (N : ℝ)) :=
    Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt hsqrtN)
  have hER : (E : ℝ) ≤ 3 * Real.sqrt (Real.sqrt (N : ℝ)) + 4 := by
    dsimp [E]; push_cast; linarith
  have hprod : (E : ℝ) * (2 ^ z * (N.sqrt : ℝ)) ≤
      (3 * Real.sqrt (Real.sqrt (N : ℝ)) + 4) * 2 ^ z * Real.sqrt (N : ℝ) := by
    have h2z : (0 : ℝ) ≤ 2 ^ z := by positivity
    calc (E : ℝ) * (2 ^ z * (N.sqrt : ℝ))
        ≤ (3 * Real.sqrt (Real.sqrt (N : ℝ)) + 4) * (2 ^ z * Real.sqrt (N : ℝ)) :=
          mul_le_mul hER (mul_le_mul_of_nonneg_left hsqrtN h2z) (by positivity) (by positivity)
      _ = (3 * Real.sqrt (Real.sqrt (N : ℝ)) + 4) * 2 ^ z * Real.sqrt (N : ℝ) := by ring
  linarith

/-- Difference-avoiding one-by-one prime assignment: each survivor `j ∈ S` gets a distinct prime
`p ∈ T` with `j % p = aO p`, while `h i % p ≠ aO p` for all `i : Fin k`. -/
lemma one_by_one_avoid {k D m : ℕ} (hmD : D ≤ m) (h : Fin k → ℕ)
    (hh : ∀ i : Fin k, 1 ≤ h i ∧ h i ≤ D * m) :
    ∀ (S T : Finset ℕ),
      (∀ j ∈ S, 1 ≤ j ∧ j ≤ D * m ∧ ∀ i : Fin k, j ≠ h i) →
      (∀ p ∈ T, p.Prime ∧ m < p) →
      S.card + k ≤ T.card →
      ∃ (T_used : Finset ℕ) (aO : ℕ → ℕ),
        T_used ⊆ T ∧
        (∀ j ∈ S, ∃ p ∈ T_used, j % p = aO p) ∧
        (∀ p ∈ T_used, aO p < p ∧ ∀ i : Fin k, h i % p ≠ aO p) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro T _ _ _
    exact ⟨∅, fun _ => 0, Finset.empty_subset T, by simp, by simp⟩
  | insert j S' hj ih =>
    intro T hS hT hcard
    rw [Finset.card_insert_of_notMem hj] at hcard
    obtain ⟨hj1, hjDm, hjne⟩ := hS j (Finset.mem_insert_self j S')
    -- For each `i : Fin k`, at most 1 prime `p ∈ T` satisfies `h i % p = j % p`
    let bad (i : Fin k) : Finset ℕ := T.filter (fun p => h i % p = j % p)
    have hbad_le : ∀ i : Fin k, (bad i).card ≤ 1 := by
      intro i
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      by_contra hne
      obtain ⟨hp₁T, hmod₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hp₂T, hmod₂⟩ := Finset.mem_filter.mp hp₂
      obtain ⟨hp₁P, hp₁m⟩ := hT p₁ hp₁T
      obtain ⟨hp₂P, hp₂m⟩ := hT p₂ hp₂T
      obtain ⟨hi1, hiDm⟩ := hh i
      let d : ℕ := if h i ≤ j then j - h i else h i - j
      have hd_pos : 0 < d := by
        dsimp [d]; split_ifs <;> have := hjne i <;> omega
      have hd_le : d ≤ m * m := by
        have hd_Dm : d ≤ D * m := by dsimp [d]; split_ifs <;> omega
        exact hd_Dm.trans (Nat.mul_le_mul_right m hmD)
      have hdvd1 : p₁ ∣ d := by
        dsimp [d]; split_ifs with hle
        · exact (Nat.modEq_iff_dvd' hle).mp hmod₁
        · exact (Nat.modEq_iff_dvd' (by omega)).mp hmod₁.symm
      have hdvd2 : p₂ ∣ d := by
        dsimp [d]; split_ifs with hle
        · exact (Nat.modEq_iff_dvd' hle).mp hmod₂
        · exact (Nat.modEq_iff_dvd' (by omega)).mp hmod₂.symm
      have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁P hp₂P).mpr hne
      have hmul_dvd : p₁ * p₂ ∣ d := hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
      have hmul_le : p₁ * p₂ ≤ m * m := (Nat.le_of_dvd hd_pos hmul_dvd).trans hd_le
      have hmul_gt : (m + 1) * (m + 1) ≤ p₁ * p₂ := Nat.mul_le_mul hp₁m hp₂m
      nlinarith
    let BadAll : Finset ℕ := Finset.univ.biUnion bad
    have hBadAll_card : BadAll.card ≤ k := by
      calc BadAll.card ≤ ∑ i : Fin k, (bad i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => hbad_le i
        _ = k := by simp
    have hgood_ne : (T \ BadAll).Nonempty := by
      have hlt : (T ∩ BadAll).card < T.card := by
        calc (T ∩ BadAll).card ≤ BadAll.card := Finset.card_le_card Finset.inter_subset_right
          _ ≤ k := hBadAll_card
          _ < S'.card + 1 + k := by omega
          _ ≤ T.card := hcard
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : T ⊆ BadAll := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have heq : T ∩ BadAll = T := Finset.inter_eq_left.mpr hsub
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨p, hp_good⟩ := hgood_ne
    obtain ⟨hpT, hp_not_bad⟩ := Finset.mem_sdiff.mp hp_good
    have hp_avoid : ∀ i : Fin k, h i % p ≠ j % p := by
      intro i heq
      apply hp_not_bad
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hpT, heq⟩⟩
    obtain ⟨T_used', aO', hsub', hcov', havoid'⟩ := ih (T.erase p)
      (fun x hx => hS x (Finset.mem_insert_of_mem hx))
      (fun q hq => hT q (Finset.mem_of_mem_erase hq))
      (by rw [Finset.card_erase_of_mem hpT]; omega)
    have hp_notMem : p ∉ T_used' := fun h =>
      (Finset.mem_erase.mp (hsub' h)).1 rfl
    refine ⟨insert p T_used', Function.update aO' p (j % p), ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hpT
      · exact Finset.mem_of_mem_erase (hsub' hq')
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨p, Finset.mem_insert_self p T_used', by simp⟩
      · obtain ⟨q, hq', hqx⟩ := hcov' x hx'
        have hqp : q ≠ p := fun heq => hp_notMem (heq ▸ hq')
        refine ⟨q, Finset.mem_insert_of_mem hq', ?_⟩
        rw [Function.update_of_ne hqp]
        exact hqx
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · rw [Function.update_self]
        exact ⟨Nat.mod_lt j (hT q hpT).1.pos, hp_avoid⟩
      · have hqp : q ≠ p := fun heq => hp_notMem (heq ▸ hq')
        rw [Function.update_of_ne hqp]
        exact havoid' q hq'

lemma exists_z_avoid (k : ℕ) (B : ℝ) (hB : 0 < B) :
    ∃ z : ℕ, k + 3 ≤ z ∧ ∀ p₀ : ℕ,
      Real.exp (-(∑ p ∈ (Nat.primesBelow z).filter (fun p => k + 2 < p ∧ p ≠ p₀), (1 : ℝ) / p)) ≤
        1 / B := by
  have hns : ¬ Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n)) :=
    not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _)] at hns
  obtain ⟨z, hz_sum, hz_k⟩ := ((hns.eventually (Filter.eventually_ge_atTop
    (Real.log B + (k + 4 : ℝ)))).and (Filter.eventually_ge_atTop (k + 3))).exists
  refine ⟨z, hz_k, fun p₀ => ?_⟩
  have heq_sum : ∑ i ∈ Finset.range z, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i
      = ∑ p ∈ Nat.primesBelow z, (1 : ℝ) / p := by
    rw [Nat.primesBelow_eq_filter_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  rw [heq_sum] at hz_sum
  set TG := (Nat.primesBelow z).filter (fun p => k + 2 < p ∧ p ≠ p₀)
  set Tbad := (Nat.primesBelow z).filter (fun p => ¬ (k + 2 < p ∧ p ≠ p₀))
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Nat.primesBelow z)
    (fun p => k + 2 < p ∧ p ≠ p₀) (fun p => (1 : ℝ) / p)).symm
  have hbad_sub : Tbad ⊆ Finset.range (k + 3) ∪ {p₀} := by
    intro p hp
    obtain ⟨_, hnot⟩ := Finset.mem_filter.mp hp
    by_cases hpk : p ≤ k + 2
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · have : p = p₀ := by omega
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr this)
  have hbad_sum : ∑ p ∈ Tbad, (1 : ℝ) / p ≤ (k : ℝ) + 4 := by
    calc ∑ p ∈ Tbad, (1 : ℝ) / p
        ≤ ∑ _p ∈ Tbad, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpP.pos
          exact div_le_one_of_le₀ hp1 (by positivity)
      _ = Tbad.card := by simp
      _ ≤ ((Finset.range (k + 3) ∪ {p₀}).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hbad_sub
      _ ≤ ((Finset.range (k + 3)).card + ({p₀} : Finset ℕ).card : ℕ) := by
          exact_mod_cast Finset.card_union_le _ _
      _ = (k : ℝ) + 4 := by simp; ring
  have hTG_ge : Real.log B ≤ ∑ p ∈ TG, (1 : ℝ) / p := by linarith
  calc Real.exp (-(∑ p ∈ TG, (1 : ℝ) / p))
      ≤ Real.exp (-Real.log B) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / B := by rw [Real.exp_neg, Real.exp_log hB, one_div]

/-! ### Part 3: Analytic Chebyshev comparison for the modified survivor bound -/

lemma rpow_three_quarters_log_small (B : ℝ) (hB : 0 < B) :
    ∀ᶠ m : ℕ in Filter.atTop,
      B * (Real.log m * ((m : ℝ) ^ (3 / 4 : ℝ))) ≤ m := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by positivity : 0 < 1 / B)
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [h', Filter.eventually_ge_atTop 1] with m hm hm1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have h1 : Real.log m ≤ 1 / B * (m : ℝ) ^ (1 / 4 : ℝ) := by
    calc Real.log m ≤ ‖Real.log m‖ := Real.le_norm_self _
      _ ≤ 1 / B * ‖(m : ℝ) ^ (1 / 4 : ℝ)‖ := hm
      _ = 1 / B * (m : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hm0.le _)]
  have hmul : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) = m := by
    rw [← Real.rpow_add hm0]
    norm_num
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hm0.le (3 / 4 : ℝ))) hB.le
  calc B * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ))
      ≤ B * (1 / B * (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)) := h2
    _ = B * (1 / B * m) := by rw [mul_assoc (1 / B), hmul]
    _ = m := by field_simp

set_option maxHeartbeats 800000 in
lemma analytic_avoid (k D z : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ m : ℕ in Filter.atTop,
      (1 / (16 * (D : ℝ) ^ 2)) *
          ((3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) *
            2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) +
          D * (Nat.primeCounting (D * m) : ℝ)) + (k + 1 : ℝ) ≤
        (Nat.primeCounting (16 * m) : ℝ) - Nat.primeCounting m := by
  set C1 : ℝ := (7 * (D : ℝ) * 2 ^ z) / (16 * (D : ℝ) ^ 2) + (k + 4 : ℝ) + (D : ℝ)
  have hC1 : 0 < C1 := by positivity
  filter_upwards [rpow_three_quarters_log_small (4 * C1) (by positivity),
      Filter.eventually_ge_atTop 17] with m hsmall hm17
  have hmR : (17 : ℝ) ≤ m := by exact_mod_cast hm17
  have hmpos : (0 : ℝ) < m := by linarith
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hℓpos : 0 < Real.log m := Real.log_pos (by linarith)
  have hrpow_ge_one : 1 ≤ (m : ℝ) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hsqrt_le : Real.sqrt m ≤ (m : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsqrt34_eq : Real.sqrt (Real.sqrt m) * Real.sqrt m = (m : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hmpos.le, ← Real.rpow_add hmpos]
    norm_num
  have hDm_sqrt : Real.sqrt ((D * m : ℕ) : ℝ) = Real.sqrt D * Real.sqrt m := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg D)]
  have hDm_sqrt4 : Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) =
      Real.sqrt (Real.sqrt D) * Real.sqrt (Real.sqrt m) := by
    rw [hDm_sqrt, Real.sqrt_mul (Real.sqrt_nonneg D)]
  have hD_fourth_le : Real.sqrt (Real.sqrt D) * Real.sqrt D ≤ D := by
    have h1 : Real.sqrt D ≤ D := by
      have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (Nat.cast_nonneg D)
      have hge1 : 1 ≤ Real.sqrt D := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hDR
      nlinarith
    have hge1' : 1 ≤ Real.sqrt (Real.sqrt D) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hDR)
    have h2 : Real.sqrt (Real.sqrt D) ≤ Real.sqrt D := by
      have hsq : Real.sqrt (Real.sqrt D) * Real.sqrt (Real.sqrt D) = Real.sqrt D :=
        Real.mul_self_sqrt (Real.sqrt_nonneg D)
      nlinarith
    calc Real.sqrt (Real.sqrt D) * Real.sqrt D ≤ Real.sqrt D * Real.sqrt D :=
          mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg D)
      _ = D := Real.mul_self_sqrt (Nat.cast_nonneg D)
  have hsmooth_term : (3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) *
        Real.sqrt ((D * m : ℕ) : ℝ) ≤ 7 * (D : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hDm_sqrt4, hDm_sqrt]
    have h1 : Real.sqrt (Real.sqrt D) * Real.sqrt (Real.sqrt m) * (Real.sqrt D * Real.sqrt m) =
        (Real.sqrt (Real.sqrt D) * Real.sqrt D) * (Real.sqrt (Real.sqrt m) * Real.sqrt m) := by ring
    have h2 : Real.sqrt D ≤ D := by
      have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (Nat.cast_nonneg D)
      have hge1 : 1 ≤ Real.sqrt D := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hDR
      nlinarith
    calc (3 * (Real.sqrt (Real.sqrt D) * Real.sqrt (Real.sqrt m)) + 4) *
          (Real.sqrt D * Real.sqrt m)
        = 3 * ((Real.sqrt (Real.sqrt D) * Real.sqrt D) * (Real.sqrt (Real.sqrt m) * Real.sqrt m)) +
            4 * (Real.sqrt D * Real.sqrt m) := by ring
      _ ≤ 3 * ((D : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)) + 4 * ((D : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)) := by
          rw [hsqrt34_eq]
          gcongr
      _ = 7 * (D : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) := by ring
  have hlam : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog4nn : 0 ≤ Real.log 4 := by rw [hlog4]; linarith
  -- upper Chebyshev bound at `m`
  have h1 : Real.log m * (Nat.primeCounting m : ℝ) ≤
      4 * Real.log 2 * m + Real.log m * (m : ℝ) ^ (3 / 4 : ℝ) := by
    have h := Chebyshev.pi_le_log4_mul_div (x := (m : ℝ)) (by linarith)
    rw [Nat.floor_natCast, Real.log_sqrt (Nat.cast_nonneg m)] at h
    have h' := (le_div_iff₀ (half_pos hℓpos)).mp
      (by linarith : (Nat.primeCounting m : ℝ) - Real.sqrt m ≤ Real.log 4 * m / (Real.log m / 2))
    rw [hlog4] at h'
    nlinarith [h', mul_le_mul_of_nonneg_left hsqrt_le hℓpos.le]
  -- lower Chebyshev bound at `16 m`
  have h2 : 8 * (m : ℝ) * Real.log 2 - Real.log m ≤
      Real.log m * (Nat.primeCounting (16 * m) : ℝ) := by
    have h := Chebyshev.pi_ge (16 * m)
    have hcast : ((16 * m : ℕ) : ℝ) = 16 * (m : ℝ) := by push_cast; ring
    rw [hcast] at h
    have hlog16pos : 0 < Real.log (16 * (m : ℝ)) := Real.log_pos (by linarith)
    have h' := (div_le_iff₀ hlog16pos).mp h
    have hl16 : Real.log (16 * (m : ℝ)) ≤ 2 * Real.log m := by
      have h6 : Real.log (16 * (m : ℝ)) ≤ Real.log ((m : ℝ) * m) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rw [Real.log_mul hmpos.ne' hmpos.ne'] at h6
      linarith
    have hl17 : Real.log (16 * (m : ℝ) + 1) ≤ 2 * Real.log m := by
      have h6 : Real.log (16 * (m : ℝ) + 1) ≤ Real.log ((m : ℝ) * m) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rw [Real.log_mul hmpos.ne' hmpos.ne'] at h6
      linarith
    have h7 := mul_le_mul_of_nonneg_left hl16
      (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (16 * m)))
    nlinarith [h', h7, hl17]
  -- upper Chebyshev bound at `D m`
  have hcastD : ((D * m : ℕ) : ℝ) = (D : ℝ) * m := Nat.cast_mul D m
  have h3 : Real.log m * (Nat.primeCounting (D * m) : ℝ) ≤
      4 * Real.log 2 * ((D : ℝ) * m) + (D : ℝ) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) := by
    have hy_ge : (m : ℝ) ≤ ((D * m : ℕ) : ℝ) := by rw [hcastD]; nlinarith
    have h := Chebyshev.pi_le_log4_mul_div (x := ((D * m : ℕ) : ℝ)) (by linarith)
    rw [Nat.floor_natCast] at h
    have hl : Real.log m / 2 ≤ Real.log (Real.sqrt ((D * m : ℕ) : ℝ)) := by
      rw [Real.log_sqrt (Nat.cast_nonneg _)]
      have h6 := Real.log_le_log hmpos hy_ge
      linarith
    have hd : Real.log 4 * ((D * m : ℕ) : ℝ) / Real.log (Real.sqrt ((D * m : ℕ) : ℝ)) ≤
        Real.log 4 * ((D * m : ℕ) : ℝ) / (Real.log m / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg hlog4nn (Nat.cast_nonneg _)) (half_pos hℓpos) hl
    have h' := (le_div_iff₀ (half_pos hℓpos)).mp
      (by linarith : (Nat.primeCounting (D * m) : ℝ) - Real.sqrt ((D * m : ℕ) : ℝ) ≤
        Real.log 4 * ((D * m : ℕ) : ℝ) / (Real.log m / 2))
    have hsqrtD_le : Real.sqrt D ≤ D := by
      have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (Nat.cast_nonneg D)
      have hge1 : 1 ≤ Real.sqrt D := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hDR
      nlinarith
    have hDm_le : Real.sqrt ((D * m : ℕ) : ℝ) ≤ (D : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) := by
      rw [hDm_sqrt]
      exact mul_le_mul hsqrtD_le hsqrt_le (Real.sqrt_nonneg m) (Nat.cast_nonneg D)
    rw [hlog4, hcastD] at h'
    rw [hcastD] at hDm_le
    nlinarith [h', mul_le_mul_of_nonneg_left hDm_le hℓpos.le]
  -- Combine all bounds multiplied by `Real.log m > 0`
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hD2_pos : (0 : ℝ) < 16 * (D : ℝ) ^ 2 := by positivity
  have h3_scaled : Real.log m * ((1 / (16 * (D : ℝ) ^ 2)) * (D * (Nat.primeCounting (D * m) : ℝ))) ≤
      (1 / 4) * Real.log 2 * m + Real.log m * (m : ℝ) ^ (3 / 4 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (D : ℝ) / (16 * (D : ℝ) ^ 2) by positivity)
    have heq1 : ((D : ℝ) / (16 * (D : ℝ) ^ 2)) * (4 * Real.log 2 * ((D : ℝ) * m)) =
        (1 / 4) * Real.log 2 * m := by field_simp; ring
    have hle2 : ((D : ℝ) / (16 * (D : ℝ) ^ 2)) * ((D : ℝ) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ))) =
        (1 / 16) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) := by field_simp
    have heqL : ((D : ℝ) / (16 * (D : ℝ) ^ 2)) * (Real.log m * (Nat.primeCounting (D * m) : ℝ)) =
        Real.log m * ((1 / (16 * (D : ℝ) ^ 2)) * (D * (Nat.primeCounting (D * m) : ℝ))) := by ring
    rw [heqL] at hmul
    have hrpos : 0 ≤ Real.log m * (m : ℝ) ^ (3 / 4 : ℝ) := by positivity
    linarith
  have hsmooth_scaled : Real.log m * ((1 / (16 * (D : ℝ) ^ 2)) *
        ((3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) * 2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ))) ≤
      ((7 * (D : ℝ) * 2 ^ z) / (16 * (D : ℝ) ^ 2)) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hsmooth_term
      (show 0 ≤ Real.log m * (2 ^ z : ℝ) / (16 * (D : ℝ) ^ 2) by positivity)
    calc Real.log m * ((1 / (16 * (D : ℝ) ^ 2)) *
          ((3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) * 2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ)))
        = (Real.log m * (2 ^ z : ℝ) / (16 * (D : ℝ) ^ 2)) *
            ((3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) * Real.sqrt ((D * m : ℕ) : ℝ)) := by ring
      _ ≤ (Real.log m * (2 ^ z : ℝ) / (16 * (D : ℝ) ^ 2)) * (7 * (D : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)) := hmul
      _ = ((7 * (D : ℝ) * 2 ^ z) / (16 * (D : ℝ) ^ 2)) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) := by ring
  have hk_scaled : Real.log m * (k + 1 : ℝ) + Real.log m ≤
      (k + 2 : ℝ) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) := by
    have : Real.log m ≤ Real.log m * (m : ℝ) ^ (3 / 4 : ℝ) := by nlinarith
    have hk0 : (0 : ℝ) ≤ (k + 2 : ℝ) := by positivity
    calc Real.log m * (k + 1 : ℝ) + Real.log m = (k + 2 : ℝ) * Real.log m := by ring
      _ ≤ (k + 2 : ℝ) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left this hk0
  have key : Real.log m * ((1 / (16 * (D : ℝ) ^ 2)) *
        ((3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) *
          2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) +
        D * (Nat.primeCounting (D * m) : ℝ)) + (k + 1 : ℝ)) ≤
      Real.log m * ((Nat.primeCounting (16 * m) : ℝ) - Nat.primeCounting m) := by
    have hC1_def : C1 * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) =
        (((7 * (D : ℝ) * 2 ^ z) / (16 * (D : ℝ) ^ 2)) + (k + 4 : ℝ) + (D : ℝ)) *
          (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) := rfl
    have hmain : (15 / 4 : ℝ) * Real.log 2 * m ≥ (15 / 8 : ℝ) * m := by nlinarith
    have hrpos : 0 ≤ Real.log m * (m : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith [h1, h2, h3_scaled, hsmooth_scaled, hk_scaled, hsmall, hC1_def, hmain,
      mul_nonneg hD0 hrpos]
  exact le_of_mul_le_mul_left key hℓpos

/-! ### Part 4: Algebraic helpers for prime products and CRT -/

lemma squarefree_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  classical
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
  · intro p hp
    exact (hP p hp).squarefree

lemma prod_primes_dvd_primorial {n : ℕ} (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) :
    (∏ p ∈ P, p) ∣ primorial n := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    obtain ⟨hpP, hpn⟩ := hP p (Finset.mem_insert_self p s)
    have hsP : ∀ q ∈ s, q.Prime ∧ q ≤ n := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpP (hsP q hq).1).mpr (fun heq => hp (heq ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd ((Nat.Prime.dvd_primorial_iff hpP).mpr hpn) (ih hsP)

lemma crt_on_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (f : ℕ → ℕ) :
    ∃ x : ℕ, ∀ p ∈ P, x ≡ f p [MOD p] := by
  classical
  have hs : ∀ p ∈ P, (id p : ℕ) ≠ 0 := fun p hp => (hP p hp).ne_zero
  have pp : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (hP p (Finset.mem_coe.mp hp))
      (hP q (Finset.mem_coe.mp hq))).mpr hne
  let res := Nat.chineseRemainderOfFinset f id P hs pp
  exact ⟨res.1, res.2⟩

lemma admissible_of_gt_primes {k : ℕ} (h : Fin k → ℕ)
    (hprime : ∀ i : Fin k, (h i).Prime ∧ k < h i) :
    ∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i : Fin k, h i % p ≠ r % p := by
  classical
  intro p hp
  by_cases hpk : p ≤ k
  · refine ⟨0, fun i => ?_⟩
    rw [Nat.zero_mod]
    obtain ⟨hiP, hik⟩ := hprime i
    intro hmod
    have hdvd : p ∣ h i := Nat.dvd_of_mod_eq_zero hmod
    have heq := (Nat.prime_dvd_prime_iff_eq hp hiP).mp hdvd
    omega
  · push_neg at hpk
    let img := Finset.univ.image (fun i : Fin k => h i % p)
    have hcard : img.card < (Finset.range p).card := by
      rw [Finset.card_range]
      calc img.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
        _ < p := hpk
    have hsub : img ⊆ Finset.range p := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    have hne : (Finset.range p \ img).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub' := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have heq := Finset.Subset.antisymm hsub hsub'
      rw [heq] at hcard
      exact lt_irrefl _ hcard
    obtain ⟨r, hr⟩ := hne
    obtain ⟨hr_lt, hr_not⟩ := Finset.mem_sdiff.mp hr
    refine ⟨r, fun i heq => hr_not ?_⟩
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hr_lt)] at heq
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩

/-! ### Part 5: Main assembly of `H2` -/

set_option maxHeartbeats 800000 in
theorem prove_H2 : OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1.H2 := by
  classical
  intro k hk2 β hβ0 hβmono ε hε
  -- Step 1: Pairwise minimum gap of `β` and disjoint windows `(α i * L, γ i * L]`
  let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun pr : Fin k × Fin k => pr.1 < pr.2)
  have hpairs_ne : pairs.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Fin.mk_lt_mk]
    omega
  let gap_min : ℝ := pairs.inf' hpairs_ne (fun pr => β pr.2 - β pr.1)
  have hgap_pos : 0 < gap_min :=
    (Finset.lt_inf'_iff hpairs_ne).mpr fun pr hpr => sub_pos.mpr (hβmono (Finset.mem_filter.mp hpr).2)
  have hgap_le : ∀ i j : Fin k, i < j → gap_min ≤ β j - β i := fun i j hij => by
    have hmem : (i, j) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩
    exact Finset.inf'_le (fun pr => β pr.2 - β pr.1) hmem
  set δ : ℝ := min (ε / 2) (gap_min / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_ε : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_gap : 4 * δ ≤ gap_min := by
    have := min_le_right (ε / 2) (gap_min / 4)
    linarith
  let α : Fin k → ℝ := fun i => β i + δ / 4
  let γ : Fin k → ℝ := fun i => β i + 3 * δ / 4
  have hα_pos : ∀ i, 0 < α i := fun i => by have := hβ0 i; dsimp [α]; linarith
  have hα_lt_γ : ∀ i, α i < γ i := fun i => by dsimp [α, γ]; linarith
  -- Step 2: Parameters `c₀`, `D`, and `z`
  set c₀ : ℝ := min (1 / 4000) (δ / 128)
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_le : c₀ ≤ 1 / 4000 := min_le_left _ _
  have hc₀_δ : 16 * c₀ ≤ δ / 8 := by
    have := min_le_right (1 / 4000 : ℝ) (δ / 128)
    linarith
  set B_top : ℝ := β ⟨k - 1, by omega⟩ + ε
  have hB_top_pos : 0 < B_top := by have := hβ0 ⟨k - 1, by omega⟩; dsimp [B_top]; linarith
  set D : ℕ := ⌈B_top / c₀⌉₊ + 2
  have hD1 : 1 ≤ D := by omega
  obtain ⟨z, hz_k, hz_exp⟩ := exists_z_avoid k (16 * (D : ℝ) ^ 2) (by positivity)
  have hz2 : 2 ≤ z := by omega
  -- Step 3: Eventual conditions on `X : ℕ`
  have hlog_atTop : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm_atTop : Tendsto (fun X : ℕ => ⌊c₀ * Real.log (X : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hlog_atTop.const_mul_atTop hc₀_pos)
  -- Uniform prime existence across all `i : Fin k`, `Q ∈ Icc 1 (primorial z)`, `c < Q` coprime to `Q`
  let Q_set : Finset ℕ := Finset.Icc 1 (primorial z)
  have hprime_ev_i : ∀ i : Fin k, ∀ Q ∈ Q_set,
      ∀ c ∈ (Finset.range Q).filter (fun c => Nat.Coprime c Q),
        ∀ᶠ X : ℕ in atTop, ∀ p₀ : ℕ,
          ∃ p : ℕ, p.Prime ∧ p ≠ p₀ ∧ α i * Real.log (X : ℝ) < (p : ℝ) ∧
            (p : ℝ) ≤ γ i * Real.log (X : ℝ) ∧ p % Q = c % Q := by
    intro i Q hQ c hc
    exact hlog_atTop.eventually
      (exists_prime_Ioc_mod (Finset.mem_Icc.mp hQ).1 c (Finset.mem_filter.mp hc).2
        (hα_pos i) (hα_lt_γ i))
  have hprime_ev : ∀ᶠ X : ℕ in atTop, ∀ i : Fin k, ∀ Q ∈ Q_set,
      ∀ c ∈ (Finset.range Q).filter (fun c => Nat.Coprime c Q), ∀ p₀ : ℕ,
        ∃ p : ℕ, p.Prime ∧ p ≠ p₀ ∧ α i * Real.log (X : ℝ) < (p : ℝ) ∧
          (p : ℝ) ≤ γ i * Real.log (X : ℝ) ∧ p % Q = c % Q := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all_finset]
    intro Q hQ
    rw [Filter.eventually_all_finset]
    intro c hc
    exact hprime_ev_i i Q hQ c hc
  have hanalytic_ev : ∀ᶠ X : ℕ in atTop,
      (1 / (16 * (D : ℝ) ^ 2)) *
          ((3 * Real.sqrt (Real.sqrt ((D * ⌊c₀ * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ)) + 4) *
            2 ^ z * Real.sqrt ((D * ⌊c₀ * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ) +
          D * (Nat.primeCounting (D * ⌊c₀ * Real.log (X : ℝ)⌋₊) : ℝ)) + (k + 1 : ℝ) ≤
        (Nat.primeCounting (16 * ⌊c₀ * Real.log (X : ℝ)⌋₊) : ℝ) -
          Nat.primeCounting ⌊c₀ * Real.log (X : ℝ)⌋₊ :=
    hm_atTop.eventually (analytic_avoid k D z hD1)
  have hm_big_ev : ∀ᶠ X : ℕ in atTop, max D (z + k + 17) ≤ ⌊c₀ * Real.log (X : ℝ)⌋₊ :=
    hm_atTop.eventually (Filter.eventually_ge_atTop _)
  have hlog_vs_rpow : ∀ᶠ X : ℕ in atTop, B_top * Real.log (X : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := by
    have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).bound
      (show 0 < 1 / B_top by positivity)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho,
        Filter.eventually_ge_atTop 2] with X hX hX2
    have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1 : Real.log (X : ℝ) ≤ 1 / B_top * (X : ℝ) ^ (1 / 100 : ℝ) := by
      calc Real.log (X : ℝ) ≤ ‖Real.log (X : ℝ)‖ := Real.le_norm_self _
        _ ≤ 1 / B_top * ‖(X : ℝ) ^ (1 / 100 : ℝ)‖ := hX
        _ = 1 / B_top * (X : ℝ) ^ (1 / 100 : ℝ) := by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)]
    have h2 := mul_le_mul_of_nonneg_left h1 hB_top_pos.le
    calc B_top * Real.log (X : ℝ) ≤ B_top * (1 / B_top * (X : ℝ) ^ (1 / 100 : ℝ)) := h2
      _ = (X : ℝ) ^ (1 / 100 : ℝ) := by field_simp
  have hlog_large : ∀ᶠ X : ℕ in atTop, (D : ℝ) / c₀ ≤ Real.log (X : ℝ) :=
    hlog_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hprime_ev, hanalytic_ev, hm_big_ev, hlog_vs_rpow, hlog_large,
      Filter.eventually_ge_atTop 3] with X hprimeX hanalX hmbigX hrpowX hlogX hX3 p₀
  set L : ℝ := Real.log (X : ℝ)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  set m : ℕ := ⌊c₀ * L⌋₊
  have hm_ge_D : D ≤ m := (le_max_left _ _).trans hmbigX
  have hm_ge_zk : z + k + 17 ≤ m := (le_max_right _ _).trans hmbigX
  have hm_le_cL : (m : ℝ) ≤ c₀ * L := Nat.floor_le (by positivity)
  have hcL_le_m1 : c₀ * L ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one (c₀ * L)).le
  have hBtop_le_Dm : B_top * L ≤ ((D * m : ℕ) : ℝ) := by
    have hD_ge : B_top / c₀ + 2 ≤ (D : ℝ) := by
      dsimp [D]; push_cast; linarith [Nat.le_ceil (B_top / c₀)]
    have hDcL : (D : ℝ) ≤ c₀ * L := by linarith [(div_le_iff₀ hc₀_pos).mp hlogX]
    have h1 : B_top * L = (B_top / c₀) * (c₀ * L) := by field_simp
    rw [Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_right hD_ge (show 0 ≤ (m : ℝ) by positivity)]
  -- Step 4: Run Zero-Stage and Greedy-Stage on `Icc 1 (D * m)`
  let TZ : Finset ℕ := (Nat.primesLE m \ Nat.primesBelow z).erase p₀
  let TG : Finset ℕ := (Nat.primesBelow z).filter (fun p => k + 2 < p ∧ p ≠ p₀)
  let S1 : Finset ℕ := (Finset.Icc 1 (D * m)).filter
    (fun j => ∀ p, p.Prime → z ≤ p → p ≤ m → p ≠ p₀ → ¬ p ∣ j)
  obtain ⟨aG, haG⟩ := greedy_stage S1 TG
    (fun p hp => (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2.pos)
  let S2 : Finset ℕ := S1.filter (fun j => ∀ p ∈ TG, j % p ≠ aG p)
  -- Step 5: Pick safe coprime residue `c mod Q` avoiding `aG p` for all `p ∈ TG`, then pick primes `h i`
  let Q : ℕ := ∏ p ∈ TG, p
  have hTG_primes : ∀ p ∈ TG, p.Prime := fun p hp =>
    (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
  have hQ_pos : 1 ≤ Q := Finset.prod_pos fun p hp => (hTG_primes p hp).pos
  have hQ_dvd : Q ∣ primorial z := prod_primes_dvd_primorial TG fun p hp => by
    have hpB := Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1
    exact ⟨hpB.2, hpB.1.le⟩
  have hQ_mem : Q ∈ Q_set := Finset.mem_Icc.mpr
    ⟨hQ_pos, Nat.le_of_dvd (primorial_pos z) hQ_dvd⟩
  let c_target : ℕ → ℕ := fun p => if aG p % p = 1 then 2 else 1
  obtain ⟨c0, hc0⟩ := crt_on_primes TG hTG_primes c_target
  set c : ℕ := c0 % Q
  have hc_lt_Q : c < Q := Nat.mod_lt c0 hQ_pos
  have hc_cop : Nat.Coprime c Q := by
    apply Nat.Coprime.prod_right
    intro p hp
    have hpP := hTG_primes p hp
    have hp_gt2 : 2 < p := by have := (Finset.mem_filter.mp hp).2.1; omega
    have hp_dvd_Q : p ∣ Q := Finset.dvd_prod_of_mem _ hp
    have hmod_p : c ≡ c_target p [MOD p] :=
      ((Nat.mod_modEq c0 Q).of_dvd hp_dvd_Q).trans (hc0 p hp)
    refine ((Nat.Prime.coprime_iff_not_dvd hpP).mpr ?_).symm
    intro hdvd
    have h0 : c % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hct_lt : c_target p < p := by dsimp [c_target]; split_ifs <;> omega
    have hct_pos : 0 < c_target p := by dsimp [c_target]; split_ifs <;> omega
    have hmod_eq : c % p = c_target p := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hct_lt] using hmod_p
    omega
  have hc_mem : c ∈ (Finset.range Q).filter (fun x => Nat.Coprime x Q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt_Q, hc_cop⟩
  have hex_h : ∀ i : Fin k, ∃ p : ℕ, p.Prime ∧ p ≠ p₀ ∧ α i * L < (p : ℝ) ∧
      (p : ℝ) ≤ γ i * L ∧ p % Q = c % Q :=
    fun i => hprimeX i Q hQ_mem c hc_mem p₀
  choose h hh_prime hh_nep₀ hh_gt hh_le_γ hh_modQ using hex_h
  -- Basic properties of `h`
  have hh_gt_16m : ∀ i : Fin k, 16 * m < h i := by
    intro i
    have h1 : ((16 * m : ℕ) : ℝ) < (h i : ℝ) := by
      calc ((16 * m : ℕ) : ℝ) = 16 * (m : ℝ) := by push_cast; ring
        _ ≤ 16 * (c₀ * L) := mul_le_mul_of_nonneg_left hm_le_cL (by norm_num)
        _ = (16 * c₀) * L := by ring
        _ ≤ (δ / 8) * L := mul_le_mul_of_nonneg_right hc₀_δ hL_pos.le
        _ < (β i + δ / 4) * L := by
            have := hβ0 i
            exact mul_lt_mul_of_pos_right (by linarith) hL_pos
        _ = α i * L := rfl
        _ < (h i : ℝ) := hh_gt i
    exact_mod_cast h1
  have hh_le_Dm : ∀ i : Fin k, h i ≤ D * m := by
    intro i
    have hβ_le : β i ≤ β ⟨k - 1, by omega⟩ :=
      hβmono.monotone (Nat.le_sub_one_of_lt i.2)
    have hγ_le : γ i ≤ B_top := by
      dsimp [γ, B_top]; linarith
    have h1 : (h i : ℝ) ≤ ((D * m : ℕ) : ℝ) :=
      (hh_le_γ i).trans ((mul_le_mul_of_nonneg_right hγ_le hL_pos.le).trans hBtop_le_Dm)
    exact_mod_cast h1
  have hh_strict : StrictMono h := by
    intro i j hij
    have hsep := hgap_le i j hij
    have hγ_lt_α : γ i < α j := by
      dsimp [γ, α]; linarith
    have h1 : (h i : ℝ) < (h j : ℝ) :=
      (hh_le_γ i).trans_lt ((mul_lt_mul_of_pos_right hγ_lt_α hL_pos).trans (hh_gt j))
    exact_mod_cast h1
  -- Step 6: Run difference-avoiding one-by-one on `S2_rem = S2 \ image h`
  let H_img : Finset ℕ := Finset.univ.image h
  let S2_rem : Finset ℕ := S2 \ H_img
  let TO : Finset ℕ := (Nat.primesLE (16 * m) \ Nat.primesLE m).erase p₀
  have hS1_card := count_S1_avoid D z m p₀ hD1 hz2 S1 fun j hj => by
    obtain ⟨hjI, hjP⟩ := Finset.mem_filter.mp hj
    exact ⟨(Finset.mem_Icc.mp hjI).1, (Finset.mem_Icc.mp hjI).2, hjP⟩
  have hS2_card : (S2.card : ℝ) ≤ (1 / (16 * (D : ℝ) ^ 2)) *
      ((3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) *
        2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) + D * (Nat.primeCounting (D * m) : ℝ)) := by
    calc (S2.card : ℝ) ≤ Real.exp (-(∑ p ∈ TG, (1 : ℝ) / p)) * S1.card := haG
      _ ≤ (1 / (16 * (D : ℝ) ^ 2)) *
          ((3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) *
            2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) + D * (Nat.primeCounting (D * m) : ℝ)) :=
        mul_le_mul (hz_exp p₀) hS1_card (Nat.cast_nonneg _) (by positivity)
  have hTO_card : (Nat.primeCounting (16 * m) : ℝ) - Nat.primeCounting m - 1 ≤ (TO.card : ℝ) := by
    have h1 := Finset.le_card_sdiff (Nat.primesLE m) (Nat.primesLE (16 * m))
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h1
    have h2 : (Nat.primesLE (16 * m) \ Nat.primesLE m).card - 1 ≤ TO.card :=
      Finset.pred_card_le_card_erase
    have h3 : Nat.primeCounting (16 * m) ≤ TO.card + 1 + Nat.primeCounting m := by omega
    have h3R : (Nat.primeCounting (16 * m) : ℝ) ≤ (TO.card : ℝ) + 1 + Nat.primeCounting m := by
      exact_mod_cast h3
    linarith
  have hcard_fit : S2_rem.card + k ≤ TO.card := by
    have hrem_le : S2_rem.card ≤ S2.card := Finset.card_le_card Finset.sdiff_subset
    have hR : (S2_rem.card : ℝ) + k ≤ (TO.card : ℝ) := by
      have hremR : (S2_rem.card : ℝ) ≤ S2.card := by exact_mod_cast hrem_le
      linarith [hS2_card, hanalX, hTO_card]
    exact_mod_cast hR
  obtain ⟨T_used, aO, hT_used_sub, hO_cov, hO_avoid⟩ := one_by_one_avoid hm_ge_D h
    (fun i => ⟨by have := hh_gt_16m i; omega, hh_le_Dm i⟩)
    S2_rem TO
    (fun j hj => by
      obtain ⟨hjS2, hjnotH⟩ := Finset.mem_sdiff.mp hj
      have hjI := (Finset.mem_filter.mp (Finset.mem_filter.mp hjS2).1).1
      refine ⟨(Finset.mem_Icc.mp hjI).1, (Finset.mem_Icc.mp hjI).2, fun i heq => hjnotH ?_⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)
    (fun p hp => by
      have hp1 := Finset.mem_of_mem_erase hp
      obtain ⟨hp16, hnotm⟩ := Finset.mem_sdiff.mp hp1
      have hpP := (Nat.mem_primesLE.mp hp16).2
      have hgt : m < p := by
        by_contra hle
        exact hnotm (Nat.mem_primesLE.mpr ⟨by omega, hpP⟩)
      exact ⟨hpP, hgt⟩)
    hcard_fit
  -- Step 7: Build squarefree `W` and residue `b` via CRT on `P_all = TG ∪ TZ ∪ T_used`
  let P_all : Finset ℕ := TG ∪ TZ ∪ T_used
  have hP_all_info : ∀ p ∈ P_all, p.Prime ∧ p ≤ 16 * m ∧ p ≠ p₀ := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hpO
    · rcases Finset.mem_union.mp hp1 with hpG | hpZ
      · have hpB := Nat.mem_primesBelow.mp (Finset.mem_filter.mp hpG).1
        exact ⟨hpB.2, by omega, (Finset.mem_filter.mp hpG).2.2⟩
      · have hne := (Finset.mem_erase.mp hpZ).1
        have hpM := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hpZ).2).1
        exact ⟨hpM.2, by omega, hne⟩
    · have hpTO := hT_used_sub hpO
      have hne := (Finset.mem_erase.mp hpTO).1
      have hp16 := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hpTO).2).1
      exact ⟨hp16.2, hp16.1, hne⟩
  let a_full : ℕ → ℕ := fun p =>
    if p < z then aG p % p else if p ≤ m then 0 else aO p % p
  obtain ⟨b, hb_mod⟩ := crt_on_primes P_all (fun p hp => (hP_all_info p hp).1)
    (fun p => p - a_full p)
  let W : ℕ := ∏ p ∈ P_all, p
  have hafull_lt : ∀ p ∈ P_all, a_full p < p := by
    intro p hp
    have hpP := (hP_all_info p hp).1
    dsimp [a_full]
    split_ifs
    · exact Nat.mod_lt _ hpP.pos
    · exact hpP.pos
    · exact Nat.mod_lt _ hpP.pos
  have hdvd_bt_iff : ∀ p ∈ P_all, ∀ t : ℕ, p ∣ b + t ↔ t % p = a_full p := by
    intro p hp t
    have hpP := (hP_all_info p hp).1
    have hlt := hafull_lt p hp
    have hbm := hb_mod p hp
    constructor
    · intro hdvd
      have h1 : (p - a_full p) + t ≡ b + t [MOD p] := (hbm.symm).add_right t
      have h2 : b + t ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
      have h3 : 0 ≡ (p - a_full p) + a_full p [MOD p] := by
        rw [Nat.sub_add_cancel hlt.le]
        exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm
      have h4 : (p - a_full p) + t ≡ (p - a_full p) + a_full p [MOD p] :=
        h1.trans (h2.trans h3)
      have h5 : t ≡ a_full p [MOD p] := Nat.ModEq.add_left_cancel' (p - a_full p) h4
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using h5
    · intro hmod
      have ht_mod : t ≡ a_full p [MOD p] := by
        change t % p = (a_full p) % p
        rw [hmod, Nat.mod_eq_of_lt hlt]
      have hsum : b + t ≡ (p - a_full p) + a_full p [MOD p] := hbm.add ht_mod
      rw [Nat.sub_add_cancel hlt.le] at hsum
      exact Nat.modEq_zero_iff_dvd.mp (hsum.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))
  refine ⟨W, b, h, ?_, ?_, ?_, ?_, hh_strict, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1 ≤ W
    exact Finset.prod_pos fun p hp => (hP_all_info p hp).1.pos
  · -- Squarefree W
    exact squarefree_prod_primes P_all fun p hp => (hP_all_info p hp).1
  · -- (W : ℝ) ≤ X ^ (1 / 100)
    have hdvd : W ∣ primorial (16 * m) := prod_primes_dvd_primorial P_all fun p hp =>
      ⟨(hP_all_info p hp).1, (hP_all_info p hp).2.1⟩
    have hW_le_4 : W ≤ 4 ^ (16 * m) :=
      (Nat.le_of_dvd (primorial_pos (16 * m)) hdvd).trans (primorial_le_four_pow (16 * m))
    have hlog4_lt2 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    calc (W : ℝ) ≤ ((4 ^ (16 * m) : ℕ) : ℝ) := by exact_mod_cast hW_le_4
      _ = (4 : ℝ) ^ (16 * m) := by push_cast; rfl
      _ = Real.exp ((16 * m : ℕ) * Real.log 4) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ ≤ Real.exp ((1 / 100 : ℝ) * L) := by
          apply Real.exp_le_exp.mpr
          have hm16 : ((16 * m : ℕ) : ℝ) = 16 * (m : ℝ) := by push_cast; ring
          rw [hm16]
          have h1 : 16 * (m : ℝ) * Real.log 4 ≤ 16 * (c₀ * L) * 2 := by
            have hlog4nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            calc 16 * (m : ℝ) * Real.log 4 ≤ 16 * (c₀ * L) * Real.log 4 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le_cL (by norm_num)) hlog4nn
              _ ≤ 16 * (c₀ * L) * 2 :=
                  mul_le_mul_of_nonneg_left hlog4_lt2 (by positivity)
          have h2 : 16 * (c₀ * L) * 2 ≤ (32 / 4000 : ℝ) * L := by
            have := mul_le_mul_of_nonneg_right hc₀_le hL_pos.le
            linarith
          linarith
      _ = (X : ℝ) ^ (1 / 100 : ℝ) := by
          rw [Real.rpow_def_of_pos hXpos, mul_comm]
  · -- p₀.Prime → ¬ p₀ ∣ W
    intro hp₀P hdvd
    have hcop : Nat.Coprime p₀ W := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp₀P (hP_all_info q hq).1).mpr (hP_all_info q hq).2.2.symm
    exact hp₀P.ne_one (Nat.eq_one_of_dvd_coprimes hcop (dvd_refl p₀) hdvd)
  · -- ∀ i, (h i : ℝ) ≤ X ^ (1 / 100)
    intro i
    have hβ_le : β i ≤ β ⟨k - 1, by omega⟩ := hβmono.monotone (Nat.le_sub_one_of_lt i.2)
    have hγ_le : γ i ≤ B_top := by dsimp [γ, B_top]; linarith
    exact (hh_le_γ i).trans ((mul_le_mul_of_nonneg_right hγ_le hL_pos.le).trans hrpowX)
  · -- Admissibility of `h`
    exact admissible_of_gt_primes h fun i => ⟨hh_prime i, by have := hh_gt_16m i; omega⟩
  · -- ∀ i, Nat.Coprime (b + h i) W
    intro i
    apply Nat.Coprime.prod_right
    intro p hp
    have hpP := (hP_all_info p hp).1
    refine ((Nat.Prime.coprime_iff_not_dvd hpP).mpr ?_).symm
    rw [hdvd_bt_iff p hp (h i)]
    rcases Finset.mem_union.mp hp with hp1 | hpO
    · rcases Finset.mem_union.mp hp1 with hpG | hpZ
      · -- p ∈ TG (so p < z)
        have hp_lt_z : p < z := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hpG).1).1
        have hp_gt2 : 2 < p := by have := (Finset.mem_filter.mp hpG).2.1; omega
        dsimp [a_full]
        rw [if_pos hp_lt_z]
        have hp_dvd_Q : p ∣ Q := Finset.dvd_prod_of_mem _ hpG
        have hhi_Q : h i ≡ c [MOD Q] := by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hc_lt_Q] using hh_modQ i
        have hhi_p : h i ≡ c_target p [MOD p] :=
          (hhi_Q.of_dvd hp_dvd_Q).trans (((Nat.mod_modEq c0 Q).of_dvd hp_dvd_Q).trans (hc0 p hpG))
        have hct_lt : c_target p < p := by dsimp [c_target]; split_ifs <;> omega
        have hhi_eq : h i % p = c_target p := by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hct_lt] using hhi_p
        rw [hhi_eq]
        dsimp [c_target]
        split_ifs with h1
        · omega
        · exact fun heq => h1 heq.symm
      · -- p ∈ TZ (so z ≤ p ≤ m)
        have hpZ' := (Finset.mem_erase.mp hpZ).2
        obtain ⟨hp_le_m, hp_not_z⟩ := Finset.mem_sdiff.mp hpZ'
        have hz_le_p : z ≤ p := by
          by_contra hlt
          exact hp_not_z (Nat.mem_primesBelow.mpr ⟨by omega, hpP⟩)
        have hp_le_m' : p ≤ m := (Nat.mem_primesLE.mp hp_le_m).1
        dsimp [a_full]
        rw [if_neg (by omega : ¬ p < z), if_pos hp_le_m']
        intro hmod0
        have hdvd := Nat.dvd_of_mod_eq_zero hmod0
        have heq := (Nat.prime_dvd_prime_iff_eq hpP (hh_prime i)).mp hdvd
        have := hh_gt_16m i
        omega
    · -- p ∈ T_used (so m < p ≤ 16 * m)
      have hpTO := hT_used_sub hpO
      obtain ⟨_, hp_not_m⟩ := Finset.mem_sdiff.mp (Finset.mem_erase.mp hpTO).2
      have hm_lt_p : m < p := by
        by_contra hle
        exact hp_not_m (Nat.mem_primesLE.mpr ⟨by omega, hpP⟩)
      dsimp [a_full]
      rw [if_neg (by omega : ¬ p < z), if_neg (by omega : ¬ p ≤ m)]
      obtain ⟨haO_lt, hav⟩ := hO_avoid p hpO
      rw [Nat.mod_eq_of_lt haO_lt]
      exact hav i
  · -- |(h i : ℝ) - β i * L| ≤ ε * L
    intro i
    rw [abs_le]
    have hlo := hh_gt i
    have hhi := hh_le_γ i
    dsimp [α, γ] at hlo hhi
    constructor <;> nlinarith
  · -- Covering of every `t ∈ [h i, h j] \ {h 0, ..., h (k - 1)}`
    intro i j t hti htj ht_ne
    have ht1 : 1 ≤ t := by have := hh_gt_16m i; omega
    have htDm : t ≤ D * m := (htj).trans (hh_le_Dm j)
    by_cases hZ : ∃ p, p.Prime ∧ z ≤ p ∧ p ≤ m ∧ p ≠ p₀ ∧ p ∣ t
    · obtain ⟨p, hpP, hzp, hpm, hpne, hpt⟩ := hZ
      have hpTZ : p ∈ TZ := by
        refine Finset.mem_erase.mpr ⟨hpne, Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpm, hpP⟩, ?_⟩⟩
        intro hbel
        have := (Nat.mem_primesBelow.mp hbel).1
        omega
      have hpP_all : p ∈ P_all := Finset.mem_union_left _ (Finset.mem_union_right _ hpTZ)
      refine ⟨p, hpP, Finset.dvd_prod_of_mem _ hpP_all, ?_⟩
      rw [hdvd_bt_iff p hpP_all t]
      dsimp [a_full]
      rw [if_neg (by omega : ¬ p < z), if_pos hpm]
      exact Nat.mod_eq_zero_of_dvd hpt
    · have htS1 : t ∈ S1 := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨ht1, htDm⟩, fun p hpP hzp hpm hpne hpt => hZ ⟨p, hpP, hzp, hpm, hpne, hpt⟩⟩
      by_cases hG : ∃ p ∈ TG, t % p = aG p
      · obtain ⟨p, hpG, htp⟩ := hG
        have hpP_all : p ∈ P_all := Finset.mem_union_left _ (Finset.mem_union_left _ hpG)
        have hp_lt_z : p < z := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hpG).1).1
        refine ⟨p, hTG_primes p hpG, Finset.dvd_prod_of_mem _ hpP_all, ?_⟩
        rw [hdvd_bt_iff p hpP_all t]
        dsimp [a_full]
        rw [if_pos hp_lt_z, ← htp, Nat.mod_mod]
      · push_neg at hG
        have htS2 : t ∈ S2 := Finset.mem_filter.mpr ⟨htS1, hG⟩
        have htnotH : t ∉ H_img := by
          intro hmem
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
          exact ht_ne r hr.symm
        have htS2_rem : t ∈ S2_rem := Finset.mem_sdiff.mpr ⟨htS2, htnotH⟩
        obtain ⟨p, hpO, htp⟩ := hO_cov t htS2_rem
        have hpP_all : p ∈ P_all := Finset.mem_union_right _ hpO
        have hpP := (hP_all_info p hpP_all).1
        have hpTO := hT_used_sub hpO
        obtain ⟨_, hp_not_m⟩ := Finset.mem_sdiff.mp (Finset.mem_erase.mp hpTO).2
        have hm_lt_p : m < p := by
          by_contra hle
          exact hp_not_m (Nat.mem_primesLE.mpr ⟨by omega, hpP⟩)
        refine ⟨p, hpP, Finset.dvd_prod_of_mem _ hpP_all, ?_⟩
        rw [hdvd_bt_iff p hpP_all t]
        dsimp [a_full]
        rw [if_neg (by omega : ¬ p < z), if_neg (by omega : ¬ p ≤ m), ← htp, Nat.mod_mod]

end OMA.MerikoskiBoundedGapsH2

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1.H2 :=
  OMA.MerikoskiBoundedGapsH2.prove_H2
