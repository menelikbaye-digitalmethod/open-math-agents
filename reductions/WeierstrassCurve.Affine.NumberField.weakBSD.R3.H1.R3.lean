import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3
import Mathlib

/-! Use the known potential-automorphy cases for totally real and CM fields.
Over the remaining fields, a bound on the factorial-normalized logarithmic
Dirichlet moments at one ordinary point would give an entire continuation. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3

open Filter HasseWeil NumberField
open scoped Topology

private theorem entire_of_moments {a : ℕ → ℂ}
    (hbound : LSeries.abscissaOfAbsConv a ≤ (3 / 2 : ℝ))
    (hmom : ∀ r : NNReal, ∃ C : ℝ, ∀ n : ℕ,
      ‖LSeries (LSeries.logMul^[n] a) 4 / n.factorial‖ * (r : ℝ) ^ n ≤ C) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧
      ∀ z : ℂ, 3 / 2 < z.re → g z = LSeries a z := by
  let f := LSeries a
  let U : Set ℂ := {z | 3 / 2 < z.re}
  have hf : AnalyticOnNhd ℂ f U := fun z hz =>
    LSeries_analyticOnNhd a z (hbound.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
  have h4 : (4 : ℂ) ∈ U := by norm_num [U]
  have ha4 : LSeries.abscissaOfAbsConv a < (4 : ℂ).re :=
    hbound.trans_lt (EReal.coe_lt_coe_iff.mpr h4)
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n f 4 / n.factorial)
  have hp : p.radius = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    obtain ⟨C, hC⟩ := hmom r
    refine p.le_radius_of_bound C fun n => ?_
    simpa only [p, f, FormalMultilinearSeries.ofScalars_norm, LSeries_iteratedDeriv n ha4,
      norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using hC n
  let g := fun z : ℂ => p.sum (z - 4)
  have hgp : HasFPowerSeriesOnBall g p 4 p.radius := by
    simpa using (p.hasFPowerSeriesOnBall (by simp [hp])).comp_sub (4 : ℂ)
  have hg : AnalyticOnNhd ℂ g (Metric.eball 4 p.radius) := by
    simpa using p.analyticOnNhd.comp_sub (4 : ℂ)
  have hge (z : ℂ) : AnalyticAt ℂ g z := hg z (by simp [hp])
  have he : f =ᶠ[𝓝 (4 : ℂ)] g := by
    obtain ⟨r, hfp⟩ := (hf 4 h4).hasFPowerSeriesAt
    exact Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.eball 4 r, Metric.eball_mem_nhds _ hfp.r_pos,
        hfp.unique (hgp.mono hfp.r_pos hfp.r_le)⟩
  have hconn : IsPreconnected U := (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
  exact ⟨g, hge, fun z hz =>
    (hf.eqOn_of_preconnected_of_eventuallyEq (fun w _ => hge w) hconn h4 he hz).symm⟩

/-- Absolute convergence in the original domain of the Euler product. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (x : ℝ), 3 / 2 < x →
    LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) x

/-- The totally real potential-automorphy case. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

/-- The CM potential-automorphy case. -/
def H3 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

/-- Signed moment cancellation at a point strictly inside absolute convergence. -/
def H4 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    ∀ r : NNReal, ∃ C : ℝ, ∀ n : ℕ,
      ‖LSeries (LSeries.logMul^[n] (fun k : ℕ => (E.LFunction k : ℂ))) 4 / n.factorial‖ *
        (r : ℝ) ^ n ≤ C

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H1 := by
  intro convergence real cm moments K _ _ _ E _
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact real K E
  by_cases hc : IsCMField K
  · let := hc
    exact cm K E
  obtain ⟨g, hg, he⟩ := entire_of_moments
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (convergence K E))
    (moments K E hr hc)
  exact ⟨g, (fun z => (hg z).meromorphicAt), he⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3
