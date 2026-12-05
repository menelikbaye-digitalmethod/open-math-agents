import OMAStatements.S_mo_412756
import Mathlib
open OMA.S_mo_412756 Filter Topology

private lemma decays {f : ℝ → ℝ} (hf : HasCompactSupport f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := IsCompact.bddAbove hf
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop a] with x hx
  by_contra hn
  exact hx.not_ge (ha (subset_tsupport f (Ne.symm hn)))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412756.main) := by
  intro Hall
  have H := Hall 0
  change ∀ u v, graphClosure regular u v → graphClosure (fun f => regular f ∧ deriv (deriv f) 0 = 0) u v at H
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f := fun x : ℝ => b x * (x * x)
  have hc : ContDiff ℝ 2 f := b.contDiff.mul (contDiff_id.mul contDiff_id)
  have hk : HasCompactSupport f := b.hasCompactSupport.mul_right
  have he : f =ᶠ[𝓝 0] (fun x : ℝ => x * x) := by
    filter_upwards [b.eventuallyEq_one] with x hx
    simp [f, show b x = 1 from hx]
  have hd : deriv (fun x : ℝ => x*x) = fun x => x+x := by
    funext x
    simpa using ((hasDerivAt_id x).mul (hasDerivAt_id x)).deriv
  have h1 := he.deriv.self_of_nhds
  have h2 := he.deriv.deriv.self_of_nhds
  rw [hd] at h1 h2
  have hadd : deriv (fun x : ℝ => x+x) 0 = 2 := by norm_num
  have hl : lap f 0 = 1 := by simp [lap, h2, hadd]
  have cf : Czero f := ⟨hc.continuous.continuousOn, decays hk⟩
  have cl : Czero (lap f) := by
    constructor
    · apply Continuous.continuousOn
      have hc1 : ContDiff ℝ 1 (deriv f) := hc.deriv' (n := 1)
      exact (hc1.continuous_deriv (by decide)).div_const 2
    · change Tendsto (fun x => deriv (deriv f) x / 2) atTop (𝓝 0)
      simpa only [zero_div] using (decays hk.deriv.deriv).div_const 2
  have r : regular f := ⟨hc, by simpa using h1, cf, cl⟩
  have h := H f (lap f) ⟨cf, cl, fun ε hε => ⟨f, r, by intro x hx; simpa using hε⟩⟩
  obtain ⟨g, hg, ha⟩ := h.2.2 1 one_pos
  have bad := ha 0 le_rfl
  rw [hl, show lap g 0 = 0 by simp [lap, hg.2]] at bad
  norm_num at bad
  linarith [abs_nonneg (f 0 - g 0)]
