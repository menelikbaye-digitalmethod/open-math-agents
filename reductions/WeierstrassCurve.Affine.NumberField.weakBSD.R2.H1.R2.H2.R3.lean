import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2
-- Credit: @theopavlove

/-! Mellin inversion and rectangular contour shifting give the small-argument estimate with
no polar terms from an entire continuation with uniform strip decay. The initial-line
Mellin identity and the continuation are separate hypotheses. -/

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology Interval

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R3

lemma vertical_integrable_of_strip_bound {f : ℂ → ℂ} (hf : Continuous f)
    {a b C : ℝ} (h : ∀ z : ℂ, z.re ∈ Icc a b → ‖f z‖ ≤ C / (1 + z.im ^ 2))
    {c : ℝ} (hc : c ∈ Icc a b) : VerticalIntegrable f c := by
  refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ ?_
  · exact (hf.comp (by fun_prop : Continuous (fun y : ℝ ↦ (c : ℂ) + y * I))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y
    simpa [div_eq_mul_inv] using h ((c : ℂ) + y * I) (by simpa using hc)

lemma vertical_integral_eq_of_strip_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a b C : ℝ} (hab : a ≤ b) (h : ∀ z : ℂ, z.re ∈ Icc a b → ‖f z‖ ≤ C / (1 + z.im ^ 2)) :
    (∫ y : ℝ, f ((a : ℂ) + y * I)) = ∫ y : ℝ, f ((b : ℂ) + y * I) := by
  let A := fun t : ℝ ↦ ∫ y : ℝ in -t..t, f ((a : ℂ) + y * I)
  let B := fun t : ℝ ↦ ∫ y : ℝ in -t..t, f ((b : ℂ) + y * I)
  let H := fun t : ℝ ↦ ∫ x : ℝ in a..b, f ((x : ℂ) + t * I)
  have hA : Tendsto A atTop (𝓝 (∫ y : ℝ, f ((a : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral
      (vertical_integrable_of_strip_bound hf.continuous h (left_mem_Icc.mpr hab)) tendsto_neg_atTop_atBot tendsto_id
  have hB : Tendsto B atTop (𝓝 (∫ y : ℝ, f ((b : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral
      (vertical_integrable_of_strip_bound hf.continuous h (right_mem_Icc.mpr hab)) tendsto_neg_atTop_atBot tendsto_id
  have hH (t : ℝ) : ‖H t‖ ≤ C / (1 + t ^ 2) * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hxm : x ∈ Icc a b := by
      apply Ioc_subset_Icc_self
      simpa [uIoc_of_le hab] using hx
    simpa using h ((x : ℂ) + t * I) (by simpa using hxm)
  have hden : Tendsto (fun t : ℝ ↦ 1 + t ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  have hM : Tendsto (fun t : ℝ ↦ C / (1 + t ^ 2) * |b - a|) atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp hden
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, zero_mul] using (hi.const_mul C).mul_const |b - a|
  have hHp : Tendsto H atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hH hM)
  have hHn : Tendsto (fun t : ℝ ↦ H (-t)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hM)
    intro t
    simpa only [neg_sq] using hH (-t)
  have hrect (t : ℝ) : H (-t) - H t + I • B t - I • A t = 0 := by
    simpa [A, B, H] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((a : ℂ) + (-t : ℝ) * I) ((b : ℂ) + t * I) hf.differentiableOn
  have hL := ((hHn.sub hHp).add (hB.const_smul I)).sub (hA.const_smul I)
  have hz := tendsto_nhds_unique hL
    (show Tendsto (fun t : ℝ ↦ H (-t) - H t + I • B t - I • A t) atTop (𝓝 0) by
      simpa only [hrect] using (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) atTop (𝓝 0)))
  rw [sub_zero, zero_add, sub_eq_zero] at hz
  exact (mul_left_cancel₀ I_ne_zero hz).symm

lemma bsd_mellin_shift {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a b C x : ℝ}
    (h : ∀ z : ℂ, z.re ∈ Icc a b → ‖f z‖ ≤ C / (1 + z.im ^ 2))
    (hab : a ≤ b) (hx : 0 < x) (hx1 : x ≤ 1) : mellinInv a f x = mellinInv b f x := by
  let g := fun z : ℂ ↦ (x : ℂ) ^ (-z) * f z
  let _ : NeZero (x : ℂ) := ⟨ofReal_ne_zero.mpr hx.ne'⟩
  have hg : Differentiable ℂ g :=
    ((differentiable_const_cpow_of_neZero (x : ℂ)).comp differentiable_neg).mul hf
  have hb (z : ℂ) (hz : z.re ∈ Icc a b) : ‖g z‖ ≤ x ^ (-b) * C / (1 + z.im ^ 2) := by
    have he : x ^ (-z.re) ≤ x ^ (-b) := Real.rpow_le_rpow_of_exponent_ge hx hx1 (neg_le_neg hz.2)
    change ‖(x : ℂ) ^ (-z) * f z‖ ≤ _
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, neg_re, mul_div_assoc]
    exact mul_le_mul he (h z hz) (norm_nonneg _) (Real.rpow_nonneg hx.le _)
  change (1 / (2 * Real.pi) : ℝ) • (∫ y : ℝ, g (↑a + y * I)) =
    (1 / (2 * Real.pi) : ℝ) • (∫ y : ℝ, g (↑b + y * I))
  rw [vertical_integral_eq_of_strip_bound hg hab hb]

lemma bsd_mellin_decay (f : ℂ → ℂ) (a : ℝ) :
    (fun x : ℝ ↦ mellinInv a f x) =O[𝓝[>] 0] (fun x ↦ x ^ (-a)) := by
  let C := ∫ y : ℝ, ‖f ((a : ℂ) + y * I)‖
  refine IsBigO.of_bound (‖(1 : ℝ) / (2 * Real.pi)‖ * C) ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  change 0 < x at hx
  have hN (y : ℝ) : ‖(x : ℂ) ^ (-((a : ℂ) + y * I)) • f ((a : ℂ) + y * I)‖ =
      x ^ (-a) * ‖f ((a : ℂ) + y * I)‖ := by
    simp [smul_eq_mul, norm_cpow_eq_rpow_re_of_pos hx]
  rw [mellinInv, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  calc
    _ ≤ ‖(1 : ℝ) / (2 * Real.pi)‖ * (∫ y : ℝ, ‖(x : ℂ) ^ (-((a : ℂ) + y * I)) • f ((a : ℂ) + y * I)‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
    _ = _ := by simp_rw [hN, integral_const_mul, C]; ring

lemma bsd_rapid_of_entire_mellin {θ : ℝ → ℂ} {F : ℂ → ℂ} {σ : ℝ}
    (hθ : ContinuousOn θ (Ioi 0)) (hconv : MellinConvergent θ (σ : ℂ))
    (hF : Differentiable ℂ F) (hEq : ∀ y : ℝ, mellin θ ((σ : ℂ) + y * I) = F ((σ : ℂ) + y * I))
    (hdecay : ∀ a b : ℝ, ∃ C ≥ 0, ∀ z : ℂ, z.re ∈ Icc a b → ‖F z‖ ≤ C / (1 + z.im ^ 2))
    (r : ℝ) : θ =O[𝓝[>] 0] (fun x ↦ x ^ r) := by
  let a := min (-r) σ
  have hab : a ≤ σ := min_le_right ..
  obtain ⟨C, _, hB⟩ := hdecay a σ
  have hm : VerticalIntegrable (mellin θ) σ := by
    refine (vertical_integrable_of_strip_bound hF.continuous hB (right_mem_Icc.mpr hab)).congr ?_
    exact Eventually.of_forall (fun y ↦ (hEq y).symm)
  have ht (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) : θ x = mellinInv a F x := by
    rw [bsd_mellin_shift hF hB hab hx hx1]
    rw [← mellinInv_mellin_eq σ θ hx hconv hm (hθ.continuousAt (Ioi_mem_nhds hx))]
    simp only [mellinInv, hEq]
  have hTail : θ =ᶠ[𝓝[>] (0 : ℝ)] (fun x ↦ mellinInv a F x) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact ht x hx.1 hx.2.le
  have hPow : (fun x : ℝ ↦ x ^ (-a)) =O[𝓝[>] 0] (fun x ↦ x ^ r) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith [min_le_left (-r) σ])
  exact ((bsd_mellin_decay F a).congr' hTail.symm EventuallyEq.rfl).trans hPow

/-- Initial-line Mellin computation at a real part strictly beyond the available
Dirichlet coefficient growth bound. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ContinuousOn θ (Ioi 0) ∧
      ∀ s : ℂ, s.re = (d : ℝ) + 6 → HasMellin θ s (Gamma s ^ d * E.LSeries s)

/-- Entire continuation of the completed L-function, together with an integrable
bound uniform on each closed vertical strip. This does not assume a reflection law. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, (d : ℝ) + 6 ≤ s.re → F s = Gamma s ^ d * E.LSeries s) ∧
      ∀ a b : ℝ, ∃ C ≥ 0, ∀ z : ℂ, z.re ∈ Icc a b → ‖F z‖ ≤ C / (1 + z.im ^ 2)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2.H2 := by
  intro h1 h2 K _ _ _ E _
  let d := Module.finrank ℚ K
  let σ : ℝ := (d : ℝ) + 6
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let θ : ℝ → ℂ := fun x ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
  obtain ⟨hθ, hM⟩ := h1 K E
  obtain ⟨F, hF, hEq, hDecay⟩ := h2 K E
  have h0 : MellinConvergent θ (σ : ℂ) := (hM (σ : ℂ) (by simp [σ, d])).1
  have hVert (y : ℝ) : mellin θ ((σ : ℂ) + y * I) = F ((σ : ℂ) + y * I) := by
    have hry : ((σ : ℂ) + y * I).re = (d : ℝ) + 6 := by simp [σ]
    exact (hM _ hry).2.trans (hEq _ (le_of_eq hry.symm)).symm
  refine ⟨0, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j, fun r ↦ ?_⟩
  simpa using bsd_rapid_of_entire_mellin hθ h0 hF hVert hDecay r

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R3
