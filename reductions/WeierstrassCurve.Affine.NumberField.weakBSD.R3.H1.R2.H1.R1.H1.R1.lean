import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Convex.Basic

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R1

open Set Filter
open scoped Topology

-- Continue only a positive distance past the critical line, not to a fixed left boundary.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ (d : ℝ) (G : ℂ → ℂ), 0 < d ∧ MeromorphicOn G {z | 1 - d < z.re} ∧
      AnalyticOnNhd ℂ G {z | 3/2 < z.re} ∧ ∀ z : ℂ, 3/2 < z.re → G z = E.LSeries z

-- The weight-two functional equation is needed only as a germ at the central point.
-- B is the reciprocal of the completion factor: one Gammaℂ per field degree.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (d : ℝ) (G : ℂ → ℂ),
    0 < d → MeromorphicOn G {z | 1 - d < z.re} →
    (∀ z : ℂ, 3/2 < z.re → G z = E.LSeries z) →
    ∃ (N : ℕ) (w : ℂ), 0 < N ∧ (w = 1 ∨ w = -1) ∧
      let B := fun s : ℂ ↦ Complex.exp (-(Complex.log (N : ℂ) * (s / 2))) *
        ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K
      G =ᶠ[𝓝[≠] (1 : ℂ)] (fun s : ℂ ↦ w * B s * G (2 - s) / B (2 - s))

lemma reciprocal_factor_analytic (N m : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun s : ℂ ↦ Complex.exp (-(Complex.log (N : ℂ) * (s / 2))) *
      ((Complex.Gammaℂ s)⁻¹) ^ m) z := by
  have hdiv : AnalyticAt ℂ (fun s : ℂ ↦ s / 2) z := analyticAt_id.div_const
  have harg : AnalyticAt ℂ (fun s : ℂ ↦ -(Complex.log (N : ℂ) * (s / 2))) z :=
    (analyticAt_const.fun_mul hdiv).fun_neg
  exact harg.cexp'.fun_mul ((Complex.differentiable_Gammaℂ_inv.analyticAt z).fun_pow m)

lemma same_germ_on_strip {d : ℝ} (hd : 0 < d) {f g : ℂ → ℂ}
    (hf : MeromorphicOn f {z | 1 - d < z.re})
    (hg : MeromorphicOn g {z | z.re < 1 + d})
    (h : f =ᶠ[𝓝[≠] (1 : ℂ)] g) (z : ℂ) (hz : z.re = 1) :
    f =ᶠ[𝓝[≠] z] g := by
  let U : Set ℂ := {v | 1 - d < v.re} ∩ {v | v.re < 1 + d}
  have hU : IsPreconnected U :=
    ((convex_halfSpace_gt Complex.reLm.isLinear (1 - d)).inter
      (convex_halfSpace_lt Complex.reLm.isLinear (1 + d))).isPreconnected
  have hMer : MeromorphicOn (f - g) U := fun v hv ↦ (hf v hv.1).sub (hg v hv.2)
  have hOne : (1 : ℂ) ∈ U := by
    change 1 - d < (1 : ℂ).re ∧ (1 : ℂ).re < 1 + d
    simp only [Complex.one_re]
    constructor <;> linarith
  have hZ : z ∈ U := by
    change 1 - d < z.re ∧ z.re < 1 + d
    rw [hz]
    constructor <;> linarith
  have hOrd : meromorphicOrderAt (f - g) (1 : ℂ) = ⊤ :=
    meromorphicOrderAt_eq_top_iff.2 (h.mono fun v hv ↦ sub_eq_zero.mpr hv)
  have hOrdZ : meromorphicOrderAt (f - g) z = ⊤ := by
    by_contra hn
    exact (hMer.meromorphicOrderAt_ne_top_of_isPreconnected hU hZ hOne hn) hOrd
  exact (meromorphicOrderAt_eq_top_iff.1 hOrdZ).mono fun v hv ↦ sub_eq_zero.mp hv

lemma meromorphic_glue {d : ℝ} (hd : 0 < d) {f g : ℂ → ℂ}
    (hf : MeromorphicOn f {z | 1 - d < z.re})
    (hg : MeromorphicOn g {z | z.re < 1 + d})
    (h : f =ᶠ[𝓝[≠] (1 : ℂ)] g) :
    Meromorphic (fun z : ℂ ↦ if 1 < z.re then f z else g z) := by
  intro z
  rcases lt_trichotomy z.re 1 with hlt | he | hgt
  · have hdom : z ∈ {v : ℂ | v.re < 1 + d} := by change z.re < 1 + d; linarith
    refine (hg z hdom).congr ?_
    filter_upwards [nhdsWithin_le_nhds ((Complex.isOpen_re_lt 1).mem_nhds hlt)] with v hv
    change v.re < 1 at hv
    exact (if_neg (not_lt_of_ge (le_of_lt hv))).symm
  · have hdom : z ∈ {v : ℂ | 1 - d < v.re} := by change 1 - d < z.re; linarith
    refine (hf z hdom).congr ?_
    filter_upwards [same_germ_on_strip hd hf hg h z he] with v hv
    by_cases ht : 1 < v.re
    · simp only [if_pos ht]
    · simpa only [if_neg ht] using hv
  · have hdom : z ∈ {v : ℂ | 1 - d < v.re} := by change 1 - d < z.re; linarith
    refine (hf z hdom).congr ?_
    filter_upwards [nhdsWithin_le_nhds ((Complex.isOpen_re_gt 1).mem_nhds hgt)] with v hv
    exact (if_pos hv).symm

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  obtain ⟨d, G, hd, hG, haG, hL⟩ := h1 K E
  obtain ⟨N, w, _, _, hEq⟩ := h2 K E d G hd hG hL
  let B := fun s : ℂ ↦ Complex.exp (-(Complex.log (N : ℂ) * (s / 2))) *
    ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K
  let R := fun s : ℂ ↦ w * B s * G (2 - s) / B (2 - s)
  have hR : MeromorphicOn R {z | z.re < 1 + d} := by
    intro z hz
    change z.re < 1 + d at hz
    have hz' : (2 - z) ∈ {s : ℂ | 1 - d < s.re} := by
      change 1 - d < (2 - z).re
      simp only [Complex.sub_re, Complex.re_ofNat]
      linarith
    have hT : AnalyticAt ℂ (fun s : ℂ ↦ 2 - s) z := analyticAt_const.fun_sub analyticAt_id
    have hA (s : ℂ) : AnalyticAt ℂ B s := reciprocal_factor_analytic N _ s
    have hm : MeromorphicAt (fun s : ℂ ↦ G (2 - s)) z := (hG _ hz').comp_analyticAt hT
    have hn : MeromorphicAt (fun s : ℂ ↦ B (2 - s)) z := ((hA (2 - z)).fun_comp hT).meromorphicAt
    have hw : AnalyticAt ℂ (fun s : ℂ ↦ w * B s) z := analyticAt_const.fun_mul (hA z)
    exact (hw.meromorphicAt.fun_mul hm).fun_div hn
  let F := fun z : ℂ ↦ if 1 < z.re then G z else R z
  have hF : Meromorphic F := meromorphic_glue hd hG hR hEq
  refine ⟨F, fun z _ ↦ hF z, ?_, ?_⟩
  · intro z hz
    have hRight : 1 < z.re := by change 3/2 < z.re at hz; linarith
    refine (haG z hz).congr ?_
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds hRight] with v hv
    exact (if_pos hv).symm
  · intro z hz
    have hRight : 1 < z.re := by linarith
    simpa only [F, if_pos hRight] using hL z hz

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R1
