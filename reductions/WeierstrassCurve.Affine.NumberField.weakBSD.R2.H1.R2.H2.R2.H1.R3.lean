import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
import Mathlib.Analysis.Complex.PhragmenLindelof

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1
-- Credit: @dongbei-vb
-- Mellin inversion lemmas from @theopavlove, PR #145872.

/-! The degree-one reflection law and growth on one strip suffice for the strip decay
used in Mellin inversion. The absolute-convergence data form a separate hypothesis. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology Interval

private lemma vertical_integrable_of_strip_bound {f : ℂ → ℂ} (hf : Continuous f)
    {a b C : ℝ} (h : ∀ z : ℂ, z.re ∈ Icc a b → ‖f z‖ ≤ C / (1 + z.im ^ 2))
    {c : ℝ} (hc : c ∈ Icc a b) : VerticalIntegrable f c := by
  refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ ?_
  · exact (hf.comp (by fun_prop : Continuous (fun y : ℝ ↦ (c : ℂ) + y * I))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y
    simpa [div_eq_mul_inv] using h ((c : ℂ) + y * I) (by simpa using hc)

private lemma vertical_integral_eq_of_strip_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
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

private lemma bsd_mellin_shift {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a b C x : ℝ}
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

private lemma bsd_mellin_decay (f : ℂ → ℂ) (a : ℝ) :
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

private lemma bsd_rapid_of_entire_mellin {θ : ℝ → ℂ} {F : ℂ → ℂ} {σ : ℝ}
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

private theorem middle_strip {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {M D L R : ℝ} (hM : 0 ≤ M)
    (hgrowth : ∀ z : ℂ, z.re ∈ Icc (-1 : ℝ) 3 → ‖F z‖ ≤ M * Real.exp (D * |z.im|))
    (hleft : ∀ z : ℂ, z.re = -1 → ‖F z‖ * (1 + z.im ^ 2) ≤ L)
    (hright : ∀ z : ℂ, z.re = 3 → ‖F z‖ * (1 + z.im ^ 2) ≤ R) :
    ∃ C ≥ 0, ∀ z : ℂ, z.re ∈ Icc (-1 : ℝ) 3 → ‖F z‖ * (1 + z.im ^ 2) ≤ C := by
  let P : ℂ → ℂ := fun z ↦ z ^ 2 * F z
  let B : ℝ := 9 * max L R
  have hP : Differentiable ℂ P := (differentiable_id.pow 2).mul hF
  have hnorm (z : ℂ) (hz : z.re ∈ Icc (-1 : ℝ) 3) : ‖z‖ ^ 2 ≤ 9 + z.im ^ 2 := by
    have h1 : -3 ≤ z.re := by linarith [hz.1]
    have h2 : z.re ≤ 3 := hz.2
    nlinarith [Complex.sq_norm_sub_sq_re z, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hB (z : ℂ) (hz : z.re ∈ Icc (-1 : ℝ) 3)
      (hb : ‖F z‖ * (1 + z.im ^ 2) ≤ max L R) : ‖P z‖ ≤ B := by
    calc
      ‖P z‖ = ‖z‖ ^ 2 * ‖F z‖ := by simp [P]
      _ ≤ (9 * (1 + z.im ^ 2)) * ‖F z‖ := by
        gcongr
        nlinarith [hnorm z hz, sq_nonneg z.im]
      _ = 9 * (‖F z‖ * (1 + z.im ^ 2)) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left hb (by norm_num)
  have hpg : ∃ c < Real.pi / (3 - (-1 : ℝ)), ∃ b,
      P =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-1 : ℝ) 3)]
        fun z ↦ Real.exp (b * Real.exp (c * |z.im|)) := by
    refine ⟨1 / 4, by linarith [Real.two_le_pi], 4 * |D| + 1, IsBigO.of_bound (41 * M) ?_⟩
    have he : ∀ᶠ z : ℂ in comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟
        (Complex.re ⁻¹' Ioo (-1 : ℝ) 3), z.re ∈ Ioo (-1 : ℝ) 3 :=
      (eventually_mem_principal (Complex.re ⁻¹' Ioo (-1 : ℝ) 3)).filter_mono inf_le_right
    filter_upwards [he] with z hz
    let t : ℝ := |z.im| / 4
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hsq : z.im ^ 2 ≤ 32 * Real.exp t := by
      have he := Real.quadratic_le_exp_of_nonneg ht
      have htz : t ^ 2 = z.im ^ 2 / 16 := by norm_num [t, div_pow, sq_abs]
      linarith
    have he1 : 1 ≤ Real.exp t := by simpa using Real.exp_le_exp.mpr ht
    have htx : (D * |z.im|) + t ≤ (4 * |D| + 1) * Real.exp t := by
      calc
        D * |z.im| + t ≤ |D| * |z.im| + t := by gcongr; exact le_abs_self _
        _ = (4 * |D| + 1) * t := by dsimp [t]; ring
        _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp t]
    have heq : (1 / 4 : ℝ) * |z.im| = t := by dsimp [t]; ring
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), heq]
    calc
      ‖P z‖ = ‖z‖ ^ 2 * ‖F z‖ := by simp [P]
      _ ≤ (41 * Real.exp t) * (M * Real.exp (D * |z.im|)) := by
        gcongr
        · linarith [hnorm z (Ioo_subset_Icc_self hz)]
        · exact hgrowth z (Ioo_subset_Icc_self hz)
      _ = (41 * M) * Real.exp (D * |z.im| + t) := by rw [Real.exp_add]; ring
      _ ≤ (41 * M) * Real.exp ((4 * |D| + 1) * Real.exp t) := by gcongr
  refine ⟨max (2 * B) (2 * (M * Real.exp |D|)), le_max_of_le_right (by positivity), ?_⟩
  intro z hz
  have hPz := PhragmenLindelof.vertical_strip hP.diffContOnCl hpg
    (fun w hw ↦ hB w ⟨by linarith, by linarith⟩ ((hleft w hw).trans (le_max_left _ _)))
    (fun w hw ↦ hB w ⟨by linarith, by linarith⟩ ((hright w hw).trans (le_max_right _ _)))
    hz.1 hz.2
  by_cases hi : 1 ≤ |z.im|
  · have hs : 1 ≤ z.im ^ 2 := by nlinarith [sq_abs z.im, sq_nonneg (|z.im| - 1)]
    calc
      ‖F z‖ * (1 + z.im ^ 2) ≤ ‖F z‖ * (2 * ‖z‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        nlinarith [Complex.sq_norm_sub_sq_re z, sq_nonneg z.re]
      _ = 2 * ‖P z‖ := by simp [P]; ring
      _ ≤ 2 * B := by gcongr
      _ ≤ _ := le_max_left _ _
  · have hi' : |z.im| ≤ 1 := le_of_not_ge hi
    have ht : D * |z.im| ≤ |D| := by
      calc
        D * |z.im| ≤ |D| * |z.im| := by gcongr; exact le_abs_self _
        _ ≤ |D| * 1 := by gcongr
        _ = _ := mul_one _
    have hy : z.im ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [mul_nonneg (abs_nonneg z.im) (sub_nonneg.mpr hi')]
    calc
      ‖F z‖ * (1 + z.im ^ 2) ≤ (M * Real.exp |D|) * 2 := by
        gcongr
        · exact (hgrowth z hz).trans (by gcongr)
        · linarith
      _ = 2 * (M * Real.exp |D|) := mul_comm _ _
      _ ≤ _ := le_max_right _ _

private theorem reflected_strip_decay {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {A : ℝ} (hA : 0 < A) {ε : ℂ} (hε : ‖ε‖ = 1)
    (hfe : ∀ z : ℂ, F z = ε * (A : ℂ) ^ (2 - 2 * z) * F (2 - z))
    (hRight : ∀ b : ℝ, 3 ≤ b → ∃ C ≥ 0, ∀ z : ℂ, z.re ∈ Icc 3 b →
      ‖F z‖ * (1 + z.im ^ 2) ≤ C)
    {M D : ℝ} (hM : 0 ≤ M)
    (hgrowth : ∀ z : ℂ, z.re ∈ Icc (-1 : ℝ) 3 → ‖F z‖ ≤ M * Real.exp (D * |z.im|)) :
    ∀ a b : ℝ, ∃ C ≥ 0, ∀ z : ℂ, z.re ∈ Icc a b → ‖F z‖ ≤ C / (1 + z.im ^ 2) := by
  have hreflect (z : ℂ) : ‖F z‖ * (1 + z.im ^ 2) =
      A ^ (2 - 2 * z.re) * (‖F (2 - z)‖ * (1 + (2 - z).im ^ 2)) := by
    conv_lhs => rw [hfe z]
    simp [norm_cpow_eq_rpow_re_of_pos hA, hε, mul_assoc, sub_re, mul_re]
  obtain ⟨C, _, hC⟩ := hRight 3 le_rfl
  have hright (z : ℂ) (hz : z.re = 3) : ‖F z‖ * (1 + z.im ^ 2) ≤ C :=
    hC z ⟨hz.ge, hz.le⟩
  have hleft (z : ℂ) (hz : z.re = -1) : ‖F z‖ * (1 + z.im ^ 2) ≤ A ^ (4 : ℝ) * C := by
    rw [hreflect, hz, show (2 - 2 * (-1) : ℝ) = 4 by norm_num]
    gcongr
    apply hright
    norm_num [hz, sub_re]
  obtain ⟨Cmid, hCmid, hmid⟩ := middle_strip hF hM hgrowth hleft hright
  intro a b
  let u := max 3 (max b (2 - a))
  obtain ⟨C', hC', hR⟩ := hRight u (le_max_left _ _)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := 2 - 2 * b) (b := 2 - 2 * a)).bddAbove_image
    (Real.continuous_const_rpow hA.ne').continuousOn
  refine ⟨max Cmid (max C' (max 0 K * C')), le_max_of_le_left hCmid, ?_⟩
  intro z hz
  apply (le_div_iff₀ (by positivity)).2
  by_cases hzR : 3 ≤ z.re
  · exact (hR z ⟨hzR, hz.2.trans ((le_max_left b (2 - a)).trans (le_max_right 3 _))⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  by_cases hzM : -1 ≤ z.re
  · exact (hmid z ⟨hzM, le_of_not_ge hzR⟩).trans (le_max_left _ _)
  · have hZu : (2 - z).re ∈ Icc 3 u := by
      simp only [mem_Icc, sub_re, re_ofNat]
      exact ⟨by linarith, (by linarith [hz.1] : 2 - z.re ≤ 2 - a).trans
        ((le_max_right b (2 - a)).trans (le_max_right 3 _))⟩
    have hKa : A ^ (2 - 2 * z.re) ≤ K := hK ⟨_, ⟨by linarith [hz.2], by linarith [hz.1]⟩, rfl⟩
    calc
      ‖F z‖ * (1 + z.im ^ 2) = _ := hreflect z
      _ ≤ max 0 K * C' := mul_le_mul (hKa.trans (le_max_right _ _)) (hR _ hZu)
        (by positivity) (le_max_left _ _)
      _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)

/-- Absolute-convergence data on the right, including a quadratic vertical decay bound. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 1 →
    let θ : ℝ → ℂ := fun x ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n * x)) : ℂ)
    ContinuousOn θ (Ioi 0) ∧
    (∀ s : ℂ, s.re = 3 → HasMellin θ s (Gamma s * E.LSeries s)) ∧
    ∀ b : ℝ, 3 ≤ b → ∃ C ≥ 0, ∀ z : ℂ, z.re ∈ Icc 3 b →
      ‖Gamma z * E.LSeries z‖ * (1 + z.im ^ 2) ≤ C

/-- Entire continuation, a conductor-scaled reflection law, and exponential growth allowed
in the single strip between the lines of real part 3 and -1. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 1 →
    ∃ (A : ℝ) (ε : ℂ) (F : ℂ → ℂ), 0 < A ∧ ‖ε‖ = 1 ∧ Differentiable ℂ F ∧
      (∀ s : ℂ, 3 ≤ s.re → F s = Gamma s * E.LSeries s) ∧
      (∀ s : ℂ, F s = ε * (A : ℂ) ^ (2 - 2 * s) * F (2 - s)) ∧
      ∃ M ≥ 0, ∃ D : ℝ, ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 3 →
        ‖F s‖ ≤ M * Real.exp (D * |s.im|)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2.H1 := by
  intro h1 h2 K _ _ _ E _ hd r
  let θ : ℝ → ℂ := fun x ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n * x)) : ℂ)
  obtain ⟨hθ, hM, hR⟩ := h1 K E hd
  obtain ⟨A, ε, F, hA, hε, hF, hEq, hfe, M, hM0, D, hgrowth⟩ := h2 K E hd
  have hr : ∀ b : ℝ, 3 ≤ b → ∃ C ≥ 0, ∀ z : ℂ, z.re ∈ Icc 3 b →
      ‖F z‖ * (1 + z.im ^ 2) ≤ C := by
    intro b hb
    obtain ⟨C, hC0, hC⟩ := hR b hb
    exact ⟨C, hC0, fun z hz ↦ hEq z hz.1 ▸ hC z hz⟩
  have hmline (y : ℝ) : mellin θ ((3 : ℂ) + y * I) = F ((3 : ℂ) + y * I) := by
    have hre : ((3 : ℂ) + y * I).re = 3 := by simp
    rw [hEq _ hre.ge]
    exact (hM _ hre).2
  exact bsd_rapid_of_entire_mellin
    hθ (hM 3 (by norm_num)).1 hF hmline (reflected_strip_decay hF hA hε hfe hr hM0 hgrowth) r

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3
