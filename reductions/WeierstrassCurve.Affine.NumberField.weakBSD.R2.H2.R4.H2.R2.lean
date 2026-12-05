import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2
-- Credit: @hafidh561
--
-- The target is the rank ≤ analytic order half of BSD.  This reduction proves the
-- rank-zero, non-pole case outright: if the Mordell--Weil rank is 0 and the continuation L
-- has nonnegative order at 1 (in particular if L vanishes identically near 1), then the
-- eventual lower bound holds.  What remains is split into two proper sub-cases:
--   H1: rank zero and a genuine pole of L at 1 (negative order);
--   H2: positive Mordell--Weil rank.
-- Each is a strictly smaller universal statement than the target, and H1 is the rank-zero
-- case that the target's own slack cannot settle without ruling out a pole of L at 1.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2

open Filter Topology

-- Residue calculation of the parent reduction, by @ijohanne.
private theorem log_derivative_residue (f : ℂ → ℂ) (hm : MeromorphicAt f 1)
    (hf : meromorphicOrderAt f 1 ≠ ⊤) :
    Tendsto (fun z : ℂ => (z - 1) * logDeriv f z) (𝓝[≠] 1)
      (𝓝 ((meromorphicOrderAt f 1).untop₀ : ℂ)) := by
  let m := (meromorphicOrderAt f 1).untop₀
  obtain ⟨g, hg, hne, hfac⟩ := (meromorphicOrderAt_ne_top_iff hm).mp hf
  have hlog : ContinuousAt (logDeriv g) 1 := hg.deriv.continuousAt.div hg.continuousAt hne
  have hlim : Tendsto (fun z : ℂ => (m : ℂ) + (z - 1) * logDeriv g z)
      (𝓝[≠] 1) (𝓝 (m : ℂ)) := by
    have hc : ContinuousAt (fun z : ℂ => (m : ℂ) + (z - 1) * logDeriv g z) 1 :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hlog)
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))
    simpa only [sub_self, zero_mul, add_zero] using ht
  apply hlim.congr'
  have hfac' : f =ᶠ[𝓝[≠] 1] fun z => (z-1)^m * g z := hfac
  filter_upwards [logDeriv_congr_nhdsNE hfac', self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds hg.eventually_analyticAt,
    eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hne)] with z he hz ha hn
  have hbase : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hd : DifferentiableAt ℂ (fun u : ℂ => u - 1) z := by fun_prop
  rw [he, logDeriv_mul (f := fun u : ℂ => (u - 1)^m) (g := g) z (zpow_ne_zero _ hbase) hn
    (hd.zpow (Or.inl hbase)) ha.differentiableAt,
    logDeriv_fun_zpow hd m]
  have deriv_sub : deriv (fun u : ℂ => u - 1) z = 1 := by simp
  rw [logDeriv_apply (fun u : ℂ => u - 1), deriv_sub]
  field_simp [hbase] <;> ring

private theorem real_approach :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change (x : ℂ) ≠ 1
    exact_mod_cast (ne_of_gt hx)

-- The case proved in this file: no pole of `L` at `1`.
private theorem case_rank_zero {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] {L : ℂ → ℂ}
    (hm : MeromorphicAt L 1)
    (hord : meromorphicOrderAt L 1 = ⊤ ∨ ∃ a : ℤ, 0 ≤ a ∧ meromorphicOrderAt L 1 = a) :
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      ((0 : ℕ) : ℝ) - 1 / 2 ≤ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» := by
  rcases hord with htop | ⟨a, ha, hord⟩
  · have hfac : L =ᶠ[𝓝[≠] 1] fun _ => (0 : ℂ) := meromorphicOrderAt_eq_top_iff.mp htop
    have hlog : (fun z : ℂ => (z - 1) * logDeriv L z) =ᶠ[𝓝[≠] 1] fun _ => (0 : ℂ) := by
      filter_upwards [logDeriv_congr_nhdsNE hfac] with z hz
      rw [hz]
      simp [logDeriv_apply]
    filter_upwards [real_approach.eventually hlog] with x hx
    rw [hx]
    norm_num
  · have hf : meromorphicOrderAt L 1 ≠ ⊤ := by rw [hord]; exact WithTop.coe_ne_top
    have hu : ((meromorphicOrderAt L 1).untop₀ : ℂ) = (a : ℂ) := by rw [hord]; simp
    have ht := (log_derivative_residue L hm hf).comp real_approach
    rw [hu] at ht
    have hre : Tendsto (fun x : ℝ => (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re)
        (𝓝[>] 1) (𝓝 (a : ℝ)) := by
      have h0 : Tendsto (fun x : ℝ => (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re)
          (𝓝[>] 1) (𝓝 ((a : ℂ).re)) :=
        (Complex.continuous_re.tendsto (a : ℂ)).comp ht
      rwa [Complex.intCast_re] at h0
    have ha' : (-1 / 2 : ℝ) < (a : ℝ) := by
      have : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    filter_upwards [hre.eventually (Ioi_mem_nhds ha')] with x hx
    linarith

/-- Rank zero and a pole of `L` at `1`: the remaining rank-zero case. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    ¬ (meromorphicOrderAt L 1 = ⊤ ∨ ∃ a : ℤ, 0 ≤ a ∧ meromorphicOrderAt L 1 = a) →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (Module.finrank ℤ E.Point : ℝ) - 1 / 2 ≤ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re»

/-- Positive Mordell--Weil rank: the remaining positive-rank case. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point ≠ 0 →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (Module.finrank ℤ E.Point : ℝ) - 1 / 2 ≤ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re»

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  by_cases hr : Module.finrank ℤ E.Point = 0
  · by_cases ho : meromorphicOrderAt L 1 = ⊤ ∨
        ∃ a : ℤ, 0 ≤ a ∧ meromorphicOrderAt L 1 = a
    · rw [hr]
      exact case_rank_zero E (hL.1 1) ho
    · exact h1 K E L hL hr ho
  · exact h2 K E L hL hr

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2
