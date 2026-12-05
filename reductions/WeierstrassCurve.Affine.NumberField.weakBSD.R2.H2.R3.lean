import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2
import Mathlib

/-!
A parity comparison and two bounds with one order of slack suffice.
The two bounds permit off-by-one differences, which parity then excludes.
The residue calculation follows the parent reduction by @ijohanne.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3

open Filter Topology

-- Residue and real-approach lemmas from @ijohanne’s reduction of number-field weak BSD.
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
  field_simp [hbase]

private theorem real_approach :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change (x : ℂ) ≠ 1
    exact_mod_cast (ne_of_gt hx)

-- uses note #511032
/-- Converse of `recover_order` in the reduction: a finite order `r` at `1` gives the observable. -/
private theorem obs_of_order {L : ℂ → ℂ} (hm : MeromorphicAt L 1) (r : ℕ)
    (h : meromorphicOrderAt L 1 = r) :
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).re - (r : ℝ)| ≤ 1/2 := by
  have hf : meromorphicOrderAt L 1 ≠ ⊤ := by rw [h]; exact WithTop.coe_ne_top
  have hu : ((meromorphicOrderAt L 1).untop₀ : ℂ) = (r : ℂ) := by rw [h]; simp
  have ht := (log_derivative_residue L hm hf).comp real_approach
  rw [hu] at ht
  have hre : Tendsto (fun x : ℝ => (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re) (𝓝[>] 1)
      (𝓝 (r : ℝ)) := by
    have h0 : Tendsto (fun x : ℝ => (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re) (𝓝[>] 1)
        (𝓝 ((r : ℂ).re)) := (Complex.continuous_re.tendsto (r : ℂ)).comp ht
    rwa [Complex.natCast_re] at h0
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 1,
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).re - (r : ℝ)| ≤ 1/2 := by
    filter_upwards [hre.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2))]
      with x hx
    rw [Real.dist_eq] at hx
    exact hx.le
  have h2 : ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 :=
    real_approach.eventually ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp hf)
  exact (h2.and h1).frequently

/-- The analytic order is finite and has the parity of the Mordell–Weil rank. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ a : ℤ, meromorphicOrderAt L 1 = a ∧
      a % 2 = (Module.finrank ℤ E.Point : ℤ) % 2

/-- The analytic order exceeds the Mordell–Weil rank by at most one. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a →
      a ≤ (Module.finrank ℤ E.Point : ℤ) + 1

/-- The Mordell–Weil rank exceeds the analytic order by at most one. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a →
      (Module.finrank ℤ E.Point : ℤ) ≤ a + 1

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2.H2 := by
  intro parity upper lower K _ _ _ E _ L hL
  obtain ⟨a, ha, hparity⟩ := parity K E L hL
  have hupper := upper K E L hL a ha
  have hlower := lower K E L hL a ha
  have heq : a = (Module.finrank ℤ E.Point : ℤ) := by omega
  exact obs_of_order (hL.1 1) _ (ha.trans (congrArg (fun j : ℤ => (j : WithTop ℤ)) heq))

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3
