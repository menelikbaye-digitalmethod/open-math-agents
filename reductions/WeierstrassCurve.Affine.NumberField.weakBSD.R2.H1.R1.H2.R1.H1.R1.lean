import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1
import Mathlib

-- Reduction of WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1
-- Credit: @theopavlove

/-! Separate a right-half-plane coefficient estimate from cancellation near zero.
The log-gamma product envelope gives continuity on the positive axis and an
integrable large-argument tail from absolute summability at 2. Only the
small-argument integral of the unscaled profile is left as a separate input. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1

open MeasureTheory Filter Set
open scoped Topology

private lemma exp_jacobian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) :
    Integrable (fun t : ℝ ↦ Real.exp t • f (Real.exp t)) ↔ IntegrableOn f (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn f
  simpa only [image_univ, Real.range_exp, integrableOn_univ, abs_of_pos (Real.exp_pos _)] using h.symm

private lemma exp_neg_le_inv_sq {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 2 / y^2 := by
  apply (le_div_iff₀ (pow_pos hy 2)).2
  rw [Real.exp_neg, inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos y)).2
  have h := Real.pow_div_factorial_le_exp y hy.le 2
  norm_num [Nat.factorial] at h
  linarith only [h]

private lemma kernel_regular (m : ℕ) :
    let W := fun x : ℝ ↦ ∫ u : Fin m → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    ∃ C : ℝ, 0 ≤ C ∧ ContinuousOn W (Ioi 0) ∧ ∀ x : ℝ, 0 < x → 0 ≤ W x ∧ W x ≤ C / x^2 := by
  intro W
  let inner (x : ℝ) (u : Fin m → ℝ) :=
    Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let env (u : Fin m → ℝ) := ∏ i, Real.exp (2 * u i - Real.exp (u i))
  have henv : Integrable env := by
    have hg : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x) (Ioi 0) := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
        Real.GammaIntegral_convergent (s := 2) (by norm_num)
    have hf : Integrable (fun t : ℝ ↦ Real.exp (2 * t - Real.exp t)) := by
      refine ((exp_jacobian _).mpr hg).congr (Eventually.of_forall fun t ↦ ?_)
      simp only [smul_eq_mul, two_mul, sub_eq_add_neg, Real.exp_add]
      ring
    rw [volume_pi]
    exact Integrable.fintype_prod (fun _ ↦ hf)
  have henv0 (u : Fin m → ℝ) : 0 ≤ env u := Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hinner (x : ℝ) : Continuous (inner x) := by dsimp [inner]; fun_prop
  have hb {x : ℝ} (hx : 0 < x) (u : Fin m → ℝ) : ‖inner x u‖ ≤ (2 / x^2) * env u := by
    let S : ℝ := ∑ i, u i
    let T : ℝ := ∑ i, Real.exp (u i)
    have he : env u = Real.exp (2 * S) * Real.exp (-T) := by
      dsimp only [env]
      rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_add_neg, Real.exp_add]
    have hy := exp_neg_le_inv_sq (y := x * Real.exp (-S)) (by positivity)
    change ‖Real.exp (-(x * Real.exp (-S) + T))‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_add, Real.exp_add, he]
    calc
      _ ≤ (2 / (x * Real.exp (-S))^2) * Real.exp (-T) :=
        mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
      _ = _ := by
        rw [Real.exp_neg, show Real.exp (2*S) = Real.exp S ^ 2 by rw [two_mul, Real.exp_add, pow_two]]
        field_simp [hx.ne', (Real.exp_pos S).ne']
  let C : ℝ := 2 * ∫ u, env u
  refine ⟨C, mul_nonneg (by norm_num) (integral_nonneg henv0), ?_, ?_⟩
  · intro x hx
    have hx' : 0 < x := hx
    let δ : ℝ := x / 2
    have hδ : 0 < δ := half_pos hx'
    have hlt : δ < x := by dsimp [δ]; linarith
    have h : ContinuousOn W (Ici δ) := by
      change ContinuousOn (fun y ↦ ∫ u, inner y u) (Ici δ)
      apply continuousOn_of_dominated (bound := fun u ↦ (2 / δ^2) * env u)
      · exact fun y _ ↦ (hinner y).aestronglyMeasurable
      · intro y hy
        refine Eventually.of_forall fun u ↦ (hb (hδ.trans_le hy) u).trans
          (mul_le_mul_of_nonneg_right ?_ (henv0 u))
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hδ.le hy 2)
      · exact henv.const_mul _
      · refine Eventually.of_forall fun u ↦ Continuous.continuousOn ?_
        dsimp [inner]
        fun_prop
    exact ((h x hlt.le).continuousAt (Ici_mem_nhds hlt)).continuousWithinAt
  · intro x hx
    refine ⟨integral_nonneg (fun u ↦ (Real.exp_pos _).le), ?_⟩
    let M : (Fin m → ℝ) → ℝ := fun u ↦ (2 / x^2) * env u
    have hM : Integrable M := henv.const_mul _
    have hi : Integrable (inner x) := hM.mono' (hinner x).aestronglyMeasurable
      (Eventually.of_forall (hb hx))
    calc
      W x ≤ ∫ u, M u := integral_mono hi hM (fun u ↦ (le_abs_self _).trans (hb hx u))
      _ = _ := by dsimp [C, M]; rw [integral_const_mul]; ring

private lemma theta_regular_tail (m : ℕ) {a : ℕ → ℂ} (ha : a 0 = 0)
    (hs : Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ)^2)) :
    let W := fun x : ℝ ↦ ∫ u : Fin m → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, a n * (W (n * x) : ℂ)
    ContinuousOn θ (Ioi 0) ∧ IntegrableOn θ (Ioi 1) := by
  intro W θ
  let w (n : ℕ) : ℝ := ‖a n‖ / (n : ℝ)^2
  obtain ⟨C, hC, hwc, hwb⟩ := kernel_regular m
  change ContinuousOn W (Ioi 0) at hwc
  change ∀ x : ℝ, 0 < x → 0 ≤ W x ∧ W x ≤ C / x^2 at hwb
  have ht {x : ℝ} (hx : 0 < x) (n : ℕ) : ‖a n * (W (n * x) : ℂ)‖ ≤ (C / x^2) * w n := by
    by_cases hn : n = 0
    · simp [hn, ha, w]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    obtain ⟨h0, hw⟩ := hwb _ (mul_pos hn' hx)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    calc
      _ ≤ ‖a n‖ * (C / (n * x)^2) := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ = _ := by dsimp [w]; field_simp [hx.ne', hn'.ne']
  have hcont : ContinuousOn θ (Ioi 0) := by
    intro x hx
    have hx' : 0 < x := hx
    let δ := x / 2
    have hδ : 0 < δ := half_pos hx'
    have hlt : δ < x := by dsimp [δ]; linarith
    have h : ContinuousOn θ (Ici δ) := by
      change ContinuousOn (fun y ↦ ∑' n : ℕ, a n * (W (n * y) : ℂ)) (Ici δ)
      refine continuousOn_tsum ?_ (hs.mul_left (C / δ^2)) ?_
      · intro n
        by_cases hn : n = 0
        · simp [hn, ha, continuousOn_const]
        have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hc : ContinuousOn (fun y : ℝ ↦ W ((n : ℝ) * y)) (Ici δ) :=
          hwc.comp (by fun_prop) fun y hy ↦ mul_pos hn' (hδ.trans_le hy)
        exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc)
      · intro n y hy
        change ‖a n * (W (n * y) : ℂ)‖ ≤ (C / δ^2) * w n
        refine (ht (hδ.trans_le hy) n).trans (mul_le_mul_of_nonneg_right ?_ (by dsimp [w]; positivity))
        exact div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hδ.le hy 2)
    exact ((h x hlt.le).continuousAt (Ici_mem_nhds hlt)).continuousWithinAt
  refine ⟨hcont, ?_⟩
  let S := ∑' n, w n
  have hb (x : ℝ) (hx : 0 < x) : ‖θ x‖ ≤ (C / x^2) * S := by
    have hd : Summable (fun n ↦ (C / x^2) * w n) := hs.mul_left _
    have hnorm : Summable (fun n : ℕ ↦ ‖a n * (W (n * x) : ℂ)‖) :=
      hd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (ht hx)
    calc
      _ ≤ ∑' n : ℕ, ‖a n * (W (n * x) : ℂ)‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' n, (C / x^2) * w n := hnorm.tsum_le_tsum (ht hx) hd
      _ = _ := tsum_mul_left
  have hi : IntegrableOn (fun x : ℝ ↦ (C*S) * x^(-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
  apply hi.mono'
  · exact (hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi : MeasurableSet (Ioi (1:ℝ)))] with x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    rw [Real.rpow_neg hx'.le, Real.rpow_ofNat]
    simpa only [div_eq_mul_inv, mul_right_comm] using hb x hx'

private lemma regular_at_scale (θ : ℝ → ℂ)
    (h : Continuous (fun t : ℝ ↦ (Real.exp t : ℂ) * θ (Real.exp t)) ∧
      Integrable (fun t : ℝ ↦ (Real.exp t : ℂ) * θ (Real.exp t)))
    (c : ℝ) (hc : 0 < c) :
    Continuous (fun t : ℝ ↦ (Real.exp t : ℂ) * θ (c * Real.exp t)) ∧
      Integrable (fun t : ℝ ↦ (Real.exp t : ℂ) * θ (c * Real.exp t)) := by
  let F : ℝ → ℂ := fun t ↦ (Real.exp t : ℂ) * θ (Real.exp t)
  have he : (fun t : ℝ ↦ (Real.exp t : ℂ) * θ (c * Real.exp t)) =
      fun t ↦ ((c : ℂ)⁻¹) * F (t + Real.log c) := by
    funext t
    change _ = ((c : ℂ)⁻¹) * ((Real.exp (t + Real.log c) : ℂ) * θ (Real.exp (t + Real.log c)))
    rw [Real.exp_add, Real.exp_log hc, mul_comm (Real.exp t) c, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hc.ne']
  rw [he]
  refine ⟨continuous_const.mul (h.1.comp (continuous_id.add continuous_const)), ?_⟩
  simpa [F, add_comm] using (h.2.comp_add_left (Real.log c)).const_mul ((c : ℂ)⁻¹)

/-- Absolute convergence at one point suffices for the regularity and the upper tail. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 2

/-- Only the small positive arguments of the unscaled profile need a new bound. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun x : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)) (Ioc 0 1)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1.H1 := by
  intro hconv hsmall K _ _ _ E _ d W g c hc
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  let θ : ℝ → ℂ := fun x ↦ ∑' n : ℕ, a n * (W (n * x) : ℂ)
  have h0 : a 0 = 0 := by simp [a]
  have hs : Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ)^2) := by
    refine (hconv K E).norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, Real.rpow_ofNat, a]
  obtain ⟨hθ, htail⟩ := theta_regular_tail (d-1) h0 hs
  change ContinuousOn θ (Ioi 0) at hθ
  change IntegrableOn θ (Ioi 1) at htail
  have hi : IntegrableOn θ (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
    exact ⟨hsmall K E, htail⟩
  have hce : Continuous (fun t : ℝ ↦ (Real.exp t : ℂ) * θ (Real.exp t)) :=
    (show Continuous (fun t : ℝ ↦ (Real.exp t : ℂ)) by fun_prop).mul
      (hθ.comp_continuous Real.continuous_exp Real.exp_pos)
  have hie : Integrable (fun t : ℝ ↦ (Real.exp t : ℂ) * θ (Real.exp t)) := by
    simpa only [Complex.real_smul] using (exp_jacobian θ).mpr hi
  have he : g c = fun t : ℝ ↦ (Real.exp t : ℂ) * θ (c * Real.exp t) := by
    funext t
    change (Real.exp t : ℂ) * (∑' n : ℕ, a n * (W (c * n * Real.exp t) : ℂ)) = _
    congr 1
    apply tsum_congr
    intro n
    rw [mul_assoc, mul_left_comm c]
  rw [he]
  exact regular_at_scale θ ⟨hce, hie⟩ c hc

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1
