import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1

open MeasureTheory

/-- Real analyticity of the unscaled theta profile on the positive axis. This is
an analytic estimate, independent of any functional equation. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    ∀ x > 0, AnalyticAt ℝ θ x

/-- A single-center test on the Taylor jet of the weighted log profile:
odd coefficients vanish for sign +1, and even coefficients for sign -1. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    ∃ k : ℝ, 0 < k ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ n : ℕ, ((-1 : ℂ)^n - ε) *
        iteratedDeriv n (fun t : ℝ ↦ ((k * Real.exp t : ℝ) : ℂ) * θ (k * Real.exp t)) 0 = 0

lemma reciprocity {θ : ℝ → ℂ} (hθ : ∀ x > 0, AnalyticAt ℝ θ x)
    {k : ℝ} (hk : 0 < k) (ε : ℂ)
    (hj : ∀ n : ℕ, ((-1 : ℂ)^n - ε) *
      iteratedDeriv n (fun t : ℝ ↦ ((k * Real.exp t : ℝ) : ℂ) * θ (k * Real.exp t)) 0 = 0) :
    ∀ x > 0, θ (k^2 / x) = (ε / ((k^2 : ℝ) : ℂ)) * (x : ℂ)^2 * θ x := by
  let P : ℝ → ℂ := fun t ↦ ((k * Real.exp t : ℝ) : ℂ) * θ (k * Real.exp t)
  have hP (t : ℝ) : AnalyticAt ℝ P t := by
    have hA : AnalyticAt ℝ (fun s : ℝ ↦ k * Real.exp s) t :=
      analyticAt_const.mul analyticAt_rexp
    have hB : AnalyticAt ℝ (fun s : ℝ ↦ θ (k * Real.exp s)) t :=
      AnalyticAt.comp (f := fun s : ℝ ↦ k * Real.exp s)
        (hθ (k * Real.exp t) (mul_pos hk (Real.exp_pos t))) hA
    exact ((Complex.ofRealCLM.analyticAt _).comp hA).mul hB
  have hneg (t : ℝ) : AnalyticAt ℝ (fun s ↦ P (-s)) t :=
    (hP (-t)).comp analyticAt_id.neg
  have hmul (t : ℝ) : AnalyticAt ℝ (fun s ↦ ε * P s) t :=
    analyticAt_const.mul (hP t)
  let F : ℝ → ℂ := fun t ↦ P (-t) - ε * P t
  have hF (t : ℝ) : AnalyticAt ℝ F t := (hneg t).sub (hmul t)
  have hd (n : ℕ) : iteratedDeriv n F 0 = 0 := by
    change iteratedDeriv n (fun t : ℝ ↦ P (-t) - ε * P t) 0 = 0
    rw [iteratedDeriv_fun_sub (hneg 0).contDiffAt (hmul 0).contDiffAt,
      iteratedDeriv_comp_neg, neg_zero]
    change ((-1 : ℝ)^n) • iteratedDeriv n P 0 -
      iteratedDeriv n (ε • P ·) 0 = 0
    rw [iteratedDeriv_fun_const_smul_field]
    simpa only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      smul_eq_mul, ← sub_mul] using hj n
  have top : analyticOrderAt F 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    exact fun n ↦ (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hF 0)).2
      (fun j _ ↦ hd j)
  have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hF).1 top
  intro x hx
  let t := Real.log (x / k)
  have ht : Real.exp t = x / k := Real.exp_log (div_pos hx hk)
  have hp : k * Real.exp t = x := by rw [ht]; field_simp
  have hm : k * Real.exp (-t) = k^2 / x := by rw [Real.exp_neg, ht]; field_simp
  have h := congrFun hz t
  change ((k * Real.exp (-t) : ℝ) : ℂ) * θ (k * Real.exp (-t)) -
    ε * (((k * Real.exp t : ℝ) : ℂ) * θ (k * Real.exp t)) = 0 at h
  rw [hp, hm, sub_eq_zero] at h
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  push_cast at h ⊢
  calc
    θ (k^2 / x) = (ε * ((x : ℂ) * θ x)) / ((k : ℂ)^2 / (x : ℂ)) :=
      (eq_div_iff (div_ne_zero (pow_ne_zero _ hkC) hxC)).2 (by rw [mul_comm]; exact h)
    _ = _ := by field_simp

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1.H2 := by
  intro ha hp K _ _ _ E _
  obtain ⟨k, hk, ε, hε, hj⟩ := hp K E
  exact ⟨k^2, pow_pos hk _, ε, hε, reciprocity (ha K E) hk ε hj⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1
