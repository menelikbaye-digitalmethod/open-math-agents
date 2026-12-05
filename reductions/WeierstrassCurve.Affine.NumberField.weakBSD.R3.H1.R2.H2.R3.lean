import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Finite logarithmic moments for local reflection

Taylor expansion at 2 reaches 1 inside the given half-plane. The inner
Dirichlet cutoff tends to infinity at fixed Taylor degree. No estimate on a
joint diagonal of the two cutoffs is needed.
-/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2
-- Credit: @andrewleber

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3

open Filter Set
open scoped Topology

theorem finite_log_moment (f g : ℂ → ℂ) (b : ℕ → ℂ) (q : ℕ)
    (hb : LSeries.abscissaOfAbsConv b < (2 : ℂ).re)
    (hg : AnalyticAt ℂ g 2) (heq : f =ᶠ[𝓝 2] g * LSeries b) :
    Tendsto (fun N => ∑ i ∈ Finset.range (q+1),
      (q.choose i : ℂ) * iteratedDeriv i g 2 * ((-1 : ℂ)^(q-i) *
        ∑ n ∈ Finset.range N, LSeries.term (LSeries.logMul^[q-i] b) 2 n))
      atTop (𝓝 (iteratedDeriv q f 2)) := by
  rw [heq.iteratedDeriv_eq q, iteratedDeriv_mul hg.contDiffAt
    ((LSeries_analyticOnNhd b 2 hb).contDiffAt)]
  apply tendsto_finsetSum
  intro i _
  rw [LSeries_iteratedDeriv _ hb]
  apply Filter.Tendsto.const_mul
  apply Filter.Tendsto.const_mul
  exact (LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (show LSeries.abscissaOfAbsConv (LSeries.logMul^[q-i] b) < (2 : ℂ).re by simpa using hb)
    ).hasSum.tendsto_sum_nat

theorem two_limits {U : ℕ → ℕ → ℂ} {V : ℕ → ℂ} {z : ℂ}
    (hi : ∀ M, Tendsto (U M) atTop (𝓝 (V M)))
    (ho : Tendsto V atTop (𝓝 z))
    (small : ∀ e : ℝ, 0 < e → ∃ᶠ M in atTop, ∀ᶠ N in atTop, ‖U M N‖ ≤ e) : z = 0 := by
  by_contra h
  have hp := norm_pos_iff.mpr h
  have hle : ‖z‖ ≤ ‖z‖/2 := le_of_tendsto_of_frequently ho.norm <|
    (small _ (half_pos hp)).mono fun M hM => le_of_tendsto (hi M).norm hM
  linarith

theorem central_jet (f : ℂ → ℂ) (j : ℕ)
    (hf : AnalyticOnNhd ℂ f {s | 1/2 < s.re}) :
    Tendsto (fun M => ∑ k ∈ Finset.range M,
      (k.factorial : ℂ)⁻¹ * ((-1 : ℂ)^k * iteratedDeriv (k+j) f 2))
      atTop (𝓝 (iteratedDeriv j f 1)) := by
  have hd : DifferentiableOn ℂ (iteratedDeriv j f) (Metric.ball 2 (5/4)) := by
    intro z hz
    have hdist := Complex.abs_re_le_norm (z-2)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hsmall := (abs_lt.mp (lt_of_le_of_lt hdist hz)).1
    have hre : 1/2 < z.re := by simp at hsmall; linarith
    have ha := hf z hre
    have hiter : ∀ m : ℕ, AnalyticAt ℂ (iteratedDeriv m f) z := by
      intro m
      induction m with
      | zero => simpa using ha
      | succ m hm => rw [iteratedDeriv_succ]; exact hm.deriv
    exact (hiter _).differentiableAt.differentiableWithinAt
  have hz : (1 : ℂ) ∈ Metric.ball 2 (5/4) := by
    rw [Metric.mem_ball, dist_eq_norm]; norm_num
  have hh := (Complex.hasSum_taylorSeries_on_ball hd hz).tendsto_sum_nat
  simpa only [smul_eq_mul, show (1:ℂ)-2 = -1 by norm_num, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply] using hh

theorem parity_reflection (f : ℂ → ℂ) (p : Fin 2)
    (hf : AnalyticOnNhd ℂ f {s | 1/2 < s.re})
    (hz : ∀ j : ℕ, j % 2 ≠ p.val → iteratedDeriv j f 1 = 0) :
    ∀ᶠ s in 𝓝 (1:ℂ), f s = (-1 : ℂ)^p.val * f (2-s) := by
  have hd : DifferentiableOn ℂ f (Metric.ball 1 (1/4)) := by
    intro z h
    have hr := Complex.abs_re_le_norm (z-1)
    rw [Metric.mem_ball, dist_eq_norm] at h
    have hl := (abs_lt.mp (lt_of_le_of_lt hr h)).1
    apply (hf z ?_).differentiableAt.differentiableWithinAt
    simp at hl; change 1/2 < z.re; linarith
  filter_upwards [Metric.ball_mem_nhds (1:ℂ) (by norm_num : 0 < (1/4 : ℝ))] with s hs
  have harg : (2:ℂ)-s-1 = -(s-1) := by ring
  have ht : 2-s ∈ Metric.ball (1:ℂ) (1/4) := by
    simpa only [Metric.mem_ball, dist_eq_norm, harg, norm_neg] using hs
  rw [← Complex.taylorSeries_eq_on_ball' hs hd, ← Complex.taylorSeries_eq_on_ball' ht hd,
    ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [harg, neg_eq_neg_one_mul (s-1), mul_pow]
  by_cases he : j%2 = p.val
  · have hsq : ((-1:ℂ)^p.val) * ((-1:ℂ)^j) = 1 := by
      rw [neg_one_pow_eq_pow_mod_two j, he, ← mul_pow]; norm_num
    calc
      _ = (((-1:ℂ)^p.val)*((-1:ℂ)^j)) *
          ((j.factorial:ℂ)⁻¹ * iteratedDeriv j f 1 * (s-1)^j) := by rw [hsq, one_mul]
      _ = _ := by ring
  · simp [hz j he]

/-- A nonzero admissible continuation forces the Dirichlet series into its
half-plane of absolute convergence at the expansion point. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F : ℂ → ℂ),
    AnalyticOnNhd ℂ F {s | 1/2 < s.re} →
    (∀ s : ℂ, 3/2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹)^Module.finrank ℚ K = E.LSeries s) →
    (∃ z : ℂ, 1/2 < z.re ∧ F z ≠ 0) →
    LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction : ℕ → ℂ) < (2 : ℂ).re

/-- An arithmetic test with finite Dirichlet and Taylor cutoffs. The only
derivatives in this condition belong to explicit archimedean factors. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let b : ℕ → ℂ := (↑) ∘ E.LFunction
    LSeries.abscissaOfAbsConv b < (2 : ℂ).re →
    ∃ (a : ℝ) (p : Fin 2),
    let g := fun s : ℂ => Complex.exp ((a:ℂ)/2*(s-1)) * Complex.Gammaℂ s ^ Module.finrank ℚ K
    let A := fun (q N : ℕ) => ∑ i ∈ Finset.range (q+1),
      (q.choose i : ℂ) * iteratedDeriv i g 2 * ((-1 : ℂ)^(q-i) *
        ∑ n ∈ Finset.range N, LSeries.term (LSeries.logMul^[q-i] b) 2 n)
    ∀ j : ℕ, j%2 ≠ p.val → ∀ e : ℝ, 0 < e →
      ∃ᶠ M in atTop, ∀ᶠ N in atTop, ‖∑ k ∈ Finset.range M,
        (k.factorial:ℂ)⁻¹ * ((-1:ℂ)^k * A (k+j) N)‖ ≤ e

theorem gamma_ne {s : ℂ} (h : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  apply mul_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos h)
  apply mul_ne_zero two_ne_zero
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2.H2 := by
  intro habs small K _ _ _ E _
  let b : ℕ → ℂ := (↑) ∘ E.LFunction
  by_cases hb : LSeries.abscissaOfAbsConv b < (2:ℂ).re
  · obtain ⟨a,p,hp⟩ := small K E hb
    refine ⟨a, (-1:ℂ)^p.val, ?_⟩
    intro F hF hright
    let w := fun s : ℂ => Complex.exp ((a:ℂ)/2*(s-1))
    let g := fun s : ℂ => w s * Complex.Gammaℂ s ^ Module.finrank ℚ K
    let f := fun s : ℂ => w s * F s
    have hw (s : ℂ) : AnalyticAt ℂ w s := by dsimp [w]; fun_prop
    have hf : AnalyticOnNhd ℂ f {s | 1/2 < s.re} := fun s hs => (hw s).mul (hF s hs)
    have hgamma : AnalyticAt ℂ Complex.Gammaℂ 2 := by
      have h := (Complex.differentiable_Gammaℂ_inv.analyticAt 2).inv
        (inv_ne_zero (gamma_ne (by norm_num : 0 < (2:ℂ).re)))
      change AnalyticAt ℂ (fun s : ℂ => ((Complex.Gammaℂ s)⁻¹)⁻¹) 2 at h
      simpa only [inv_inv] using h
    have hg : AnalyticAt ℂ g 2 := (hw 2).mul (hgamma.pow _)
    have hf_eq : f =ᶠ[𝓝 2] g * LSeries b := by
      have hnear : ∀ᶠ s : ℂ in 𝓝 2, 3/2 < s.re := (isOpen_lt continuous_const
        Complex.continuous_re).mem_nhds (by norm_num : 3/2 < (2:ℂ).re)
      filter_upwards [hnear] with s hs
      change w s * F s = (w s * Complex.Gammaℂ s ^ _) * E.LSeries s
      rw [← hright s hs]
      have hn := gamma_ne (show 0 < s.re by linarith)
      rw [inv_pow]
      field_simp
    have hzero (j : ℕ) (hj : j%2 ≠ p.val) : iteratedDeriv j f 1 = 0 := by
      refine two_limits ?_ (central_jet f j hf) (hp j hj)
      intro M
      apply tendsto_finsetSum
      intro k _
      exact ((finite_log_moment f g b (k+j) hb hg hf_eq).const_mul _).const_mul _
    apply Filter.Eventually.frequently
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [parity_reflection f p hf hzero] with s hs
    change w s * F s = (-1:ℂ)^p.val * (w (2-s) * F (2-s)) at hs
    have hwid : w s * Complex.exp ((a:ℂ)*(1-s)) = w (2-s) := by
      dsimp [w]; rw [← Complex.exp_add]; congr 1; ring
    apply mul_left_cancel₀ (Complex.exp_ne_zero ((a:ℂ)/2*(s-1)))
    calc
      w s * F s = _ := hs
      _ = w s * ((-1:ℂ)^p.val * Complex.exp ((a:ℂ)*(1-s)) * F (2-s)) := by
        rw [← hwid]; ring
  · refine ⟨0, 0, ?_⟩
    intro F hF hright
    have hz (s : ℂ) (hs : 1/2 < s.re) : F s = 0 := by
      by_contra h
      exact hb (habs K E F hF hright ⟨s,hs,h⟩)
    have hnear : ∀ᶠ s : ℂ in 𝓝 1, 1/2 < s.re := (isOpen_lt continuous_const
      Complex.continuous_re).mem_nhds (by norm_num : 1/2 < (1:ℂ).re)
    exact ((hnear.filter_mono nhdsWithin_le_nhds).mono fun s hs => by simp [hz s hs]).frequently

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3
