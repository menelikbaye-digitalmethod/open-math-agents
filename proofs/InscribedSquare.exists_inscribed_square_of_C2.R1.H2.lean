import OMAReductions.R_InscribedSquare_exists_inscribed_square_of_C2_R1
import Mathlib

-- Lift-curve C^2 immersion setup adapted from proofs/InscribedSquare.exists_inscribed_square_of_C2.lean.

namespace OMA.C2Square

open Topology ContDiff Manifold
open scoped EuclideanGeometry RealInnerProductSpace

/-- Periodic lift of a curve `γ : Circle → ℝ²` to `ℝ` with period `1`. -/
noncomputable def liftCurve (γ : Circle → ℝ²) (t : ℝ) : ℝ² :=
  γ (Circle.exp (2 * Real.pi * t))

theorem liftCurve_periodic (γ : Circle → ℝ²) : Function.Periodic (liftCurve γ) 1 := by
  intro t
  unfold liftCurve
  have harg : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  rw [harg]
  congr 1
  exact Circle.periodic_exp (2 * Real.pi * t)

theorem liftCurve_continuous {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) 2 γ) :
    Continuous (liftCurve γ) :=
  hγ.isEmbedding.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))

theorem liftCurve_eq_iff {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) 2 γ)
    (s t : ℝ) : liftCurve γ s = liftCurve γ t ↔ ∃ k : ℤ, s - t = k := by
  unfold liftCurve
  rw [hγ.isEmbedding.injective.eq_iff, Circle.exp_eq_exp]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hs : s = t + (k : ℝ) := by linarith
    rw [hs]
    ring

theorem liftCurve_injOn {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) 2 γ) :
    Set.InjOn (liftCurve γ) (Set.Ico 0 1) := by
  intro s hs t ht hst
  obtain ⟨k, hk⟩ := (liftCurve_eq_iff hγ s t).mp hst
  have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [hs.1, ht.2]
  have h2 : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
  have hk0 : k = 0 := by
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  subst hk0
  simp only [Int.cast_zero] at hk
  linarith

private theorem liftCurve_contDiff {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) 2 γ) :
    ContDiff ℝ 2 (liftCurve γ) := by
  have he : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 2 (fun t : ℝ => Circle.exp (2 * Real.pi * t)) := by
    have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (fun t : ℝ => 2 * Real.pi * t) :=
      (contDiff_const.mul contDiff_id).contMDiff
    exact (contMDiff_circleExp (m := (2 : WithTop ℕ∞))).comp hlin
  have hw : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 2 (liftCurve γ) := hγ.contMDiff.comp he
  exact contMDiff_iff_contDiff.mp hw

private theorem liftCurve_deriv_ne_zero {γ : Circle → ℝ²}
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) 2 γ) (t : ℝ) :
    deriv (liftCurve γ) t ≠ 0 := by
  let e : ℝ → Circle := fun s => Circle.exp (2 * Real.pi * s)
  have he_cont : Continuous e := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  have he_mdiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 2 e :=
    (contMDiff_circleExp (m := (2 : WithTop ℕ∞))).comp
      (contDiff_const.mul contDiff_id).contMDiff
  obtain ⟨F, _, _, himmAll⟩ := hγ.isImmersion
  have himm := himmAll (e t)
  let φ := himm.domChart
  let ψ := himm.codChart
  let eqv := himm.equiv
  have hxt : e t ∈ φ.source := himm.mem_domChart_source
  have hγxt : γ (e t) ∈ ψ.source := himm.mem_codChart_source
  have hφ_mem : φ ∈ IsManifold.maximalAtlas (𝓡 1) 2 Circle := himm.domChart_mem_maximalAtlas
  have hψ_mem : ψ ∈ IsManifold.maximalAtlas (𝓡 2) 2 ℝ² := himm.codChart_mem_maximalAtlas
  have hwr := himm.writtenInCharts
  have hU_mem : e ⁻¹' φ.source ∈ 𝓝 t :=
    he_cont.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hxt)
  -- Differentiability of `φ ∘ e` at `t`
  have hφ_mdiff : ContMDiffAt (𝓡 1) (𝓡 1) 2 φ (e t) :=
    contMDiffAt_of_mem_maximalAtlas hφ_mem hxt
  have hu_diff : DifferentiableAt ℝ (φ ∘ e) t := by
    have hcmd : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) 2 (φ ∘ e) t :=
      hφ_mdiff.comp t he_mdiff.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp hcmd).differentiableAt (by simp)
  -- Differentiability of `ψ` at `liftCurve γ t`
  have hψ_diff : DifferentiableAt ℝ ψ (liftCurve γ t) := by
    have hcmd : ContMDiffAt (𝓡 2) (𝓡 2) 2 ψ (liftCurve γ t) :=
      contMDiffAt_of_mem_maximalAtlas hψ_mem hγxt
    exact (contMDiffAt_iff_contDiffAt.mp hcmd).differentiableAt (by simp)
  -- Differentiability of `(fun z : Circle => (z : ℂ)) ∘ φ.symm : ℝ^1 → ℂ` at `φ (e t)`
  have hcoe_diff : DifferentiableAt ℝ ((fun z : Circle => (z : ℂ)) ∘ φ.symm) (φ (e t)) := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    have hφsymm : ContMDiffAt (𝓡 1) (𝓡 1) 2 φ.symm (φ (e t)) :=
      contMDiffAt_symm_of_mem_maximalAtlas hφ_mem (φ.map_source hxt)
    have hcoe_all : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ω (fun z : Circle => (z : ℂ)) :=
      contMDiff_coe_sphere (E := ℂ) (n := 1)
    have hcoe : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) 2 (fun z : Circle => (z : ℂ)) (φ.symm (φ (e t))) :=
      (hcoe_all.of_le (by simp)).contMDiffAt
    have hcomp := hcoe.comp (φ (e t)) hφsymm
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)
  -- Equality near `t`: `ψ ∘ liftCurve γ = eqv ∘ (·, 0) ∘ (φ ∘ e)`
  have h_eq1 : (ψ ∘ liftCurve γ) =ᶠ[𝓝 t] (fun s => eqv ((φ ∘ e) s, (0 : F))) := by
    filter_upwards [hU_mem] with s hs
    have hmem : φ (e s) ∈ (φ.extend (𝓡 1)).target := by
      simpa using φ.map_source hs
    have hval := hwr hmem
    have hleft : φ.symm (φ (e s)) = e s := φ.left_inv hs
    simpa [Function.comp_apply, liftCurve, e, φ, ψ, eqv, hleft] using hval
  -- Equality near `t`: `(fun z : Circle => (z : ℂ)) ∘ e = ((fun z : Circle => (z : ℂ)) ∘ φ.symm) ∘ (φ ∘ e)`
  have h_eq2 : ((fun z : Circle => (z : ℂ)) ∘ e) =ᶠ[𝓝 t]
      (((fun z : Circle => (z : ℂ)) ∘ φ.symm) ∘ (φ ∘ e)) := by
    filter_upwards [hU_mem] with s hs
    change ((e s : ℂ)) = ((φ.symm (φ (e s)) : ℂ))
    rw [φ.left_inv hs]
  intro hzero
  have hw_diff : DifferentiableAt ℝ (liftCurve γ) t :=
    (liftCurve_contDiff hγ).differentiable (by simp) t
  have hfw_zero : fderiv ℝ (liftCurve γ) t = 0 := by
    apply ContinuousLinearMap.ext_ring
    rw [fderiv_apply_one_eq_deriv, hzero]
    rfl
  -- Hence `fderiv ℝ (ψ ∘ liftCurve γ) t = 0`
  have hfg_zero : fderiv ℝ (ψ ∘ liftCurve γ) t = 0 := by
    rw [fderiv_comp t hψ_diff hw_diff, hfw_zero, ContinuousLinearMap.comp_zero]
  -- Hence `fderiv ℝ (fun s => eqv ((φ ∘ e) s, 0)) t = 0`
  have hfg_eq : fderiv ℝ (ψ ∘ liftCurve γ) t =
      (eqv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ F)).comp
        (fderiv ℝ (φ ∘ e) t) := by
    rw [h_eq1.fderiv_eq]
    have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => eqv (x, (0 : F)))
        (eqv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ F)) ((φ ∘ e) t) :=
      (eqv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ F)).hasFDerivAt
    exact (hlin.comp t hu_diff.hasFDerivAt).fderiv
  have hfu_zero : fderiv ℝ (φ ∘ e) t = 0 := by
    apply ContinuousLinearMap.ext_ring
    have h1 : eqv ((fderiv ℝ (φ ∘ e) t 1), (0 : F)) = 0 := by
      have h0 := congrArg (fun L => L 1) (hfg_eq.symm.trans hfg_zero)
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearEquiv.coe_coe, zero_apply] using h0
    have hpair : ((fderiv ℝ (φ ∘ e) t 1), (0 : F)) = (0, 0) :=
      eqv.injective (by rw [h1]; exact (map_zero eqv).symm)
    exact (congrArg Prod.fst hpair).trans (by rfl)
  -- Hence `fderiv ℝ ((fun z : Circle => (z : ℂ)) ∘ e) t = 0`
  have hfe_zero : fderiv ℝ ((fun z : Circle => (z : ℂ)) ∘ e) t = 0 := by
    rw [h_eq2.fderiv_eq, fderiv_comp t hcoe_diff hu_diff, hfu_zero, ContinuousLinearMap.comp_zero]
  -- But `deriv ((fun z : Circle => (z : ℂ)) ∘ e) t = 2 * π * I * exp (2 * π * t * I) ≠ 0`
  have hfe_deriv : HasDerivAt ((fun z : Circle => (z : ℂ)) ∘ e)
      ((2 * Real.pi : ℂ) * Complex.I * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) t := by
    have hfn : ((fun z : Circle => (z : ℂ)) ∘ e) =
        fun s : ℝ => Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
      ext s
      change (Circle.exp (2 * Real.pi * s) : ℂ) = _
      rw [Circle.coe_exp]
    rw [hfn]
    have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * s : ℝ)) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun s : ℝ => (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t := by
      simpa using (h1.ofReal_comp).mul_const Complex.I
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2.cexp
  have hval0 : (2 * Real.pi : ℂ) * Complex.I * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) = 0 := by
    have h1 := congrArg (fun L => L 1) hfe_zero
    rw [fderiv_apply_one_eq_deriv, hfe_deriv.deriv] at h1
    exact h1
  have hne : (2 * Real.pi : ℂ) * Complex.I * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) (Complex.exp_ne_zero _)
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  exact hne hval0

private theorem deriv_liftCurve_periodic {γ : Circle → ℝ²} :
    Function.Periodic (deriv (liftCurve γ)) 1 := by
  intro t
  have hcomp : (fun s => liftCurve γ (s + 1)) = liftCurve γ := funext (liftCurve_periodic γ)
  have h := deriv_comp_add_const (liftCurve γ) 1 t
  simpa [hcomp] using h.symm


private lemma liftCurve_speed_bounds {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) 2 γ) :
    ∃ m L : ℝ, 0 < m ∧ 0 < L ∧ (∀ t : ℝ, m ≤ ‖deriv (liftCurve γ) t‖) ∧
      (∀ t : ℝ, ‖deriv (liftCurve γ) t‖ ≤ L) := by
  let w' := deriv (liftCurve γ)
  have hw'_cont : Continuous w' := ((liftCurve_contDiff hγ).of_le (by simp)).continuous_deriv le_rfl
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨t_min, _, ht_min⟩ := isCompact_Icc.exists_isMinOn hne (continuous_norm.comp hw'_cont).continuousOn
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn hne (continuous_norm.comp hw'_cont).continuousOn
  have hm_pos : 0 < ‖w' t_min‖ := norm_pos_iff.mpr (liftCurve_deriv_ne_zero hγ t_min)
  have hper : ∀ t : ℝ, w' t = w' (Int.fract t) := fun t => by
    have hsplit : t = Int.fract t + ((⌊t⌋ : ℤ) : ℝ) * 1 := by
      have := Int.floor_add_fract t; linarith
    calc w' t = w' (Int.fract t + ((⌊t⌋ : ℤ) : ℝ) * 1) := by rw [← hsplit]
      _ = w' (Int.fract t) := deriv_liftCurve_periodic.int_mul ⌊t⌋ (Int.fract t)
  have hL_pos : 0 < ‖w' t_max‖ := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact lt_of_lt_of_le hm_pos ((ht_min h0).trans (ht_max h0))
  refine ⟨‖w' t_min‖, ‖w' t_max‖, hm_pos, hL_pos, fun t => ?_, fun t => ?_⟩
  · change ‖w' t_min‖ ≤ ‖w' t‖
    rw [hper t]; exact ht_min ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  · change ‖w' t‖ ≤ ‖w' t_max‖
    rw [hper t]; exact ht_max ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

private lemma liftCurve_deriv_osc {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) 2 γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∀ s t : ℝ, |s - t| ≤ δ →
      ‖deriv (liftCurve γ) s - deriv (liftCurve γ) t‖ ≤ ε := by
  let w' := deriv (liftCurve γ)
  have hw'_cont : Continuous w' := ((liftCurve_contDiff hγ).of_le (by simp)).continuous_deriv le_rfl
  have huc : UniformContinuousOn w' (Set.Icc (-1 : ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hw'_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc ε hε
  let δ : ℝ := min (δ₀ / 2) (1 / 8)
  refine ⟨δ, lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro s t hst
  let k : ℤ := ⌊t⌋
  let t' : ℝ := Int.fract t
  let s' : ℝ := s - k
  have ht'_mem : t' ∈ Set.Icc (-1 : ℝ) 2 :=
    ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩
  have hkt : (k : ℝ) + t' = t := Int.floor_add_fract t
  have hdiff : s' - t' = s - t := by dsimp only [s', t']; linarith
  have hs'_mem : s' ∈ Set.Icc (-1 : ℝ) 2 := by
    have h1 : |s' - t'| ≤ 1 / 8 := by rw [hdiff]; exact hst.trans (min_le_right _ _)
    have h2 := abs_le.mp h1
    exact ⟨by linarith [Int.fract_nonneg t, h2.1], by linarith [Int.fract_lt_one t, h2.2]⟩
  have hdist_lt : dist s' t' < δ₀ := by
    rw [Real.dist_eq, hdiff]
    exact hst.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hper_s : w' s = w' s' := by
    have hs_eq : s = s' + (k : ℝ) * 1 := by dsimp only [s']; ring
    calc w' s = w' (s' + (k : ℝ) * 1) := by rw [← hs_eq]
      _ = w' s' := deriv_liftCurve_periodic.int_mul k s'
  have hper_t : w' t = w' t' := by
    have ht_eq : t = t' + (k : ℝ) * 1 := by linarith
    calc w' t = w' (t' + (k : ℝ) * 1) := by rw [← ht_eq]
      _ = w' t' := deriv_liftCurve_periodic.int_mul k t'
  change ‖w' s - w' t‖ ≤ ε
  rw [hper_s, hper_t, ← dist_eq_norm]
  exact (hδ₀ s' hs'_mem t' ht'_mem hdist_lt).le

set_option maxHeartbeats 800000 in
private lemma periodic_far_sep {X : Type*} [MetricSpace X] {w : ℝ → X} (hw_cont : Continuous w)
    (hw_per : Function.Periodic w 1)
    (hw_inj : ∀ s t : ℝ, w s = w t ↔ ∃ k : ℤ, s = t + k)
    {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∃ η : ℝ, 0 < η ∧ ∀ s t : ℝ, (∀ k : ℤ, δ / 2 ≤ |s - t - k|) →
      η ≤ dist (w s) (w t) := by
  have hR_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (δ / 2) (1 - δ / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  have hR_ne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (δ / 2) (1 - δ / 2)).Nonempty :=
    ⟨(0, 1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by linarith only [hδ4], by linarith only [hδ4]⟩⟩
  have hcont : Continuous (fun p : ℝ × ℝ => dist (w p.1) (w (p.1 + p.2))) :=
    (hw_cont.comp continuous_fst).dist (hw_cont.comp (continuous_fst.add continuous_snd))
  obtain ⟨p0, hp0, hmin⟩ := hR_comp.exists_isMinOn hR_ne hcont.continuousOn
  have hη_pos : 0 < dist (w p0.1) (w (p0.1 + p0.2)) := by
    rw [dist_pos]
    intro heq
    obtain ⟨k, hk⟩ := (hw_inj p0.1 (p0.1 + p0.2)).mp heq
    have hk1 : (-1 : ℝ) < (k : ℝ) := by linarith only [hp0.2.2, hk, hδ]
    have hk2 : (k : ℝ) < 0 := by linarith only [hp0.2.1, hk, hδ]
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk1
    have h2 : k < (0 : ℤ) := by exact_mod_cast hk2
    omega
  refine ⟨dist (w p0.1) (w (p0.1 + p0.2)), hη_pos, fun s t hfar => ?_⟩
  have hs'_mem : Int.fract s ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hfl_ts := Int.floor_add_fract (t - s)
  have hfl_s := Int.floor_add_fract s
  have hd_lo : δ / 2 ≤ Int.fract (t - s) := by
    have h1 := hfar (-⌊t - s⌋)
    have heq : s - t - ((-⌊t - s⌋ : ℤ) : ℝ) = -Int.fract (t - s) := by
      push_cast; linarith only [hfl_ts]
    rw [heq, abs_neg, abs_of_nonneg (Int.fract_nonneg (t - s))] at h1
    exact h1
  have hd_hi : Int.fract (t - s) ≤ 1 - δ / 2 := by
    have h1 := hfar (-(⌊t - s⌋ + 1))
    have heq : s - t - ((-(⌊t - s⌋ + 1) : ℤ) : ℝ) = 1 - Int.fract (t - s) := by
      push_cast; linarith only [hfl_ts]
    have hd_lt1 := Int.fract_lt_one (t - s)
    rw [heq, abs_of_nonneg (by linarith only [hd_lt1])] at h1
    linarith only [h1]
  have hp_mem : (Int.fract s, Int.fract (t - s)) ∈
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (δ / 2) (1 - δ / 2) :=
    ⟨hs'_mem, hd_lo, hd_hi⟩
  have hws : w s = w (Int.fract s) := by
    have hsplit : s = Int.fract s + ((⌊s⌋ : ℤ) : ℝ) * 1 := by linarith only [hfl_s]
    calc w s = w (Int.fract s + ((⌊s⌋ : ℤ) : ℝ) * 1) := by rw [← hsplit]
      _ = w (Int.fract s) := hw_per.int_mul ⌊s⌋ (Int.fract s)
  have hwt : w t = w (Int.fract s + Int.fract (t - s)) := by
    have hsplit : t = (Int.fract s + Int.fract (t - s)) + (((⌊s⌋ + ⌊t - s⌋ : ℤ)) : ℝ) * 1 := by
      push_cast; linarith only [hfl_s, hfl_ts]
    calc w t = w ((Int.fract s + Int.fract (t - s)) + (((⌊s⌋ + ⌊t - s⌋ : ℤ)) : ℝ) * 1) := by rw [← hsplit]
      _ = w (Int.fract s + Int.fract (t - s)) := hw_per.int_mul (⌊s⌋ + ⌊t - s⌋) (Int.fract s + Int.fract (t - s))
  rw [hws, hwt]
  exact hmin hp_mem

private lemma liftCurve_far_sep {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) 2 γ)
    {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∃ η : ℝ, 0 < η ∧ ∀ s t : ℝ, (∀ k : ℤ, δ / 2 ≤ |s - t - k|) →
      η ≤ dist (liftCurve γ s) (liftCurve γ t) :=
  periodic_far_sep (liftCurve_continuous hγ) (liftCurve_periodic γ)
    (fun s t => (liftCurve_eq_iff hγ s t).trans
      ⟨fun ⟨k, hk⟩ => ⟨k, by linarith⟩, fun ⟨k, hk⟩ => ⟨k, by linarith⟩⟩)
    hδ hδ4

/-- Piecewise linear periodic lift interpolating `w` at `k / M` (`k : ℤ`). -/
private noncomputable def polyLift (w : ℝ → ℝ²) (M : ℕ) (t : ℝ) : ℝ² :=
  let k : ℤ := ⌊(M : ℝ) * t⌋
  let α : ℝ := Int.fract ((M : ℝ) * t)
  (1 - α) • w ((k : ℝ) / (M : ℝ)) + α • w (((k + 1 : ℤ) : ℝ) / (M : ℝ))

private lemma polyLift_eq_affine {w : ℝ → ℝ²} {M : ℕ} (hM : 0 < M) {k : ℤ} {t : ℝ}
    (ht1 : (k : ℝ) / (M : ℝ) ≤ t) (ht2 : t ≤ ((k + 1 : ℤ) : ℝ) / (M : ℝ)) :
    polyLift w M t =
      (1 - ((M : ℝ) * t - (k : ℝ))) • w ((k : ℝ) / (M : ℝ)) +
      ((M : ℝ) * t - (k : ℝ)) • w (((k + 1 : ℤ) : ℝ) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlo : (k : ℝ) ≤ (M : ℝ) * t := by
    have := mul_le_mul_of_nonneg_left ht1 hMpos.le
    rwa [mul_div_cancel₀ _ hMpos.ne'] at this
  have hhi : (M : ℝ) * t ≤ (k : ℝ) + 1 := by
    have := mul_le_mul_of_nonneg_left ht2 hMpos.le
    rw [mul_div_cancel₀ _ hMpos.ne'] at this
    simpa only [Int.cast_add, Int.cast_one] using this
  rcases lt_or_eq_of_le hhi with hlt | heq
  · have hfl : ⌊(M : ℝ) * t⌋ = k := Int.floor_eq_iff.mpr ⟨hlo, hlt⟩
    have hfr : Int.fract ((M : ℝ) * t) = (M : ℝ) * t - (k : ℝ) := by
      rw [Int.fract, hfl]
    simp only [polyLift, hfl, hfr]
  · have hfl : ⌊(M : ℝ) * t⌋ = k + 1 := by
      rw [heq]; norm_cast; exact Int.floor_intCast (k + 1)
    have hfr : Int.fract ((M : ℝ) * t) = 0 := by
      rw [Int.fract, hfl, heq]; push_cast; ring
    have hsub : (M : ℝ) * t - (k : ℝ) = 1 := by linarith
    simp only [polyLift, hfl, hfr, hsub, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]

private lemma polyLift_periodic {w : ℝ → ℝ²} (hw : Function.Periodic w 1) {M : ℕ} (hM : 0 < M) :
    Function.Periodic (polyLift w M) 1 := by
  intro t
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hmul : (M : ℝ) * (t + 1) = (M : ℝ) * t + ((M : ℤ) : ℝ) := by push_cast; ring
  have hfl : ⌊(M : ℝ) * (t + 1)⌋ = ⌊(M : ℝ) * t⌋ + (M : ℤ) := by
    rw [hmul, Int.floor_add_intCast]
  have hfr : Int.fract ((M : ℝ) * (t + 1)) = Int.fract ((M : ℝ) * t) := by
    rw [hmul, Int.fract_add_intCast]
  have h1 : (((⌊(M : ℝ) * t⌋ + (M : ℤ) : ℤ) : ℝ) / (M : ℝ)) = (⌊(M : ℝ) * t⌋ : ℝ) / (M : ℝ) + 1 := by
    push_cast; field_simp [hMne]
  have h2 : ((((⌊(M : ℝ) * t⌋ + (M : ℤ) + 1 : ℤ) : ℝ)) / (M : ℝ)) =
      (((⌊(M : ℝ) * t⌋ + 1 : ℤ) : ℝ) / (M : ℝ)) + 1 := by
    push_cast; field_simp [hMne]; ring
  dsimp only [polyLift]
  rw [hfl, hfr, h1, h2, hw, hw]

private lemma polyLift_continuous {w : ℝ → ℝ²} {M : ℕ} (hM : 0 < M) :
    Continuous (polyLift w M) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [continuous_iff_continuousAt]
  intro t0
  let k : ℤ := ⌊(M : ℝ) * t0⌋
  let L : ℝ → ℝ² := fun t =>
    (1 - ((M : ℝ) * t - ((k - 1 : ℤ) : ℝ))) • w (((k - 1 : ℤ) : ℝ) / (M : ℝ)) +
    ((M : ℝ) * t - ((k - 1 : ℤ) : ℝ)) • w ((k : ℝ) / (M : ℝ))
  let R : ℝ → ℝ² := fun t =>
    (1 - ((M : ℝ) * t - (k : ℝ))) • w ((k : ℝ) / (M : ℝ)) +
    ((M : ℝ) * t - (k : ℝ)) • w (((k + 1 : ℤ) : ℝ) / (M : ℝ))
  have hLcont : Continuous L := by fun_prop
  have hRcont : Continuous R := by fun_prop
  let f : ℝ → ℝ² := fun t => if t ≤ (k : ℝ) / (M : ℝ) then L t else R t
  have hf_cont : Continuous f := by
    apply Continuous.if_le hLcont hRcont continuous_id continuous_const
    intro t ht
    rw [id_eq] at ht
    have hmt : (M : ℝ) * t = (k : ℝ) := by rw [ht, mul_div_cancel₀ _ hMpos.ne']
    dsimp only [L, R]
    rw [hmt]
    have h1 : (k : ℝ) - ((k - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
    have h2 : (k : ℝ) - (k : ℝ) = 0 := sub_self _
    rw [h1, h2]
    simp
  have hIoo : Set.Ioo (((k - 1 : ℤ) : ℝ) / (M : ℝ)) (((k + 1 : ℤ) : ℝ) / (M : ℝ)) ∈ 𝓝 t0 := by
    apply IsOpen.mem_nhds isOpen_Ioo
    have hlo : (k : ℝ) ≤ (M : ℝ) * t0 := Int.floor_le _
    have hhi : (M : ℝ) * t0 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    constructor
    · rw [div_lt_iff₀ hMpos]; push_cast; linarith
    · rw [lt_div_iff₀ hMpos]; push_cast; linarith
  have heq : polyLift w M =ᶠ[𝓝 t0] f := by
    filter_upwards [hIoo] with t ht
    dsimp only [f]
    split_ifs with hle
    · have h := polyLift_eq_affine (w := w) hM (k := k - 1) ht.1.le (by
        simpa only [sub_add_cancel] using hle)
      simpa only [L, sub_add_cancel] using h
    · exact polyLift_eq_affine (w := w) hM (k := k) (le_of_not_ge hle) ht.2.le
  exact hf_cont.continuousAt.congr heq.symm

private lemma polyLift_dist_le {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) 2 γ)
    {L : ℝ} (hL : ∀ t : ℝ, ‖deriv (liftCurve γ) t‖ ≤ L) {M : ℕ} (hM : 0 < M) (t : ℝ) :
    dist (liftCurve γ t) (polyLift (liftCurve γ) M t) ≤ L / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hw_hasDeriv : ∀ s, HasDerivAt (liftCurve γ) (deriv (liftCurve γ) s) s := fun s =>
    ((liftCurve_contDiff hγ).differentiable (by decide) s).hasDerivAt
  have hlip : ∀ a b : ℝ, a ≤ b → ‖liftCurve γ b - liftCurve γ a‖ ≤ L * (b - a) := fun a b hab => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hw_hasDeriv s).hasDerivWithinAt) (fun s _ => hL s) (convex_Icc a b)
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h
  let k : ℤ := ⌊(M : ℝ) * t⌋
  let α : ℝ := Int.fract ((M : ℝ) * t)
  have hα0 : 0 ≤ α := Int.fract_nonneg _
  have hα1 : α ≤ 1 := (Int.fract_lt_one _).le
  have ht1 : (k : ℝ) / (M : ℝ) ≤ t := (div_le_iff₀ hMpos).mpr (by rw [mul_comm]; exact Int.floor_le _)
  have ht2 : t ≤ ((k + 1 : ℤ) : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos, mul_comm]; push_cast; exact (Int.lt_floor_add_one _).le
  have h1 : ‖liftCurve γ ((k : ℝ) / (M : ℝ)) - liftCurve γ t‖ ≤ L / (M : ℝ) := by
    rw [norm_sub_rev]
    have hd : t - (k : ℝ) / (M : ℝ) ≤ 1 / (M : ℝ) := by
      have : ((k + 1 : ℤ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        push_cast; field_simp [hMpos.ne']; ring
      linarith
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
    calc ‖liftCurve γ t - liftCurve γ ((k : ℝ) / (M : ℝ))‖ ≤ L * (t - (k : ℝ) / (M : ℝ)) :=
          hlip _ _ ht1
      _ ≤ L * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hd hL0
      _ = L / (M : ℝ) := by ring
  have h2 : ‖liftCurve γ (((k + 1 : ℤ) : ℝ) / (M : ℝ)) - liftCurve γ t‖ ≤ L / (M : ℝ) := by
    have hd : ((k + 1 : ℤ) : ℝ) / (M : ℝ) - t ≤ 1 / (M : ℝ) := by
      have : ((k + 1 : ℤ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        push_cast; field_simp [hMpos.ne']; ring
      linarith
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
    calc ‖liftCurve γ (((k + 1 : ℤ) : ℝ) / (M : ℝ)) - liftCurve γ t‖
        ≤ L * (((k + 1 : ℤ) : ℝ) / (M : ℝ) - t) := hlip _ _ ht2
      _ ≤ L * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hd hL0
      _ = L / (M : ℝ) := by ring
  rw [dist_comm, dist_eq_norm]
  have hcomb : polyLift (liftCurve γ) M t - liftCurve γ t =
      (1 - α) • (liftCurve γ ((k : ℝ) / (M : ℝ)) - liftCurve γ t) +
      α • (liftCurve γ (((k + 1 : ℤ) : ℝ) / (M : ℝ)) - liftCurve γ t) := by
    dsimp only [polyLift, k, α]
    rw [smul_sub, smul_sub]
    have hsum : (1 - α) • liftCurve γ t + α • liftCurve γ t = liftCurve γ t := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc (1 - α) • liftCurve γ ((k : ℝ) / (M : ℝ)) +
          α • liftCurve γ (((k + 1 : ℤ) : ℝ) / (M : ℝ)) - liftCurve γ t
        = (1 - α) • liftCurve γ ((k : ℝ) / (M : ℝ)) +
          α • liftCurve γ (((k + 1 : ℤ) : ℝ) / (M : ℝ)) -
          ((1 - α) • liftCurve γ t + α • liftCurve γ t) := by rw [hsum]
      _ = _ := by abel
  rw [hcomb]
  calc ‖(1 - α) • (liftCurve γ ((k : ℝ) / (M : ℝ)) - liftCurve γ t) +
        α • (liftCurve γ (((k + 1 : ℤ) : ℝ) / (M : ℝ)) - liftCurve γ t)‖
      ≤ ‖(1 - α) • (liftCurve γ ((k : ℝ) / (M : ℝ)) - liftCurve γ t)‖ +
        ‖α • (liftCurve γ (((k + 1 : ℤ) : ℝ) / (M : ℝ)) - liftCurve γ t)‖ := norm_add_le _ _
    _ = (1 - α) * ‖liftCurve γ ((k : ℝ) / (M : ℝ)) - liftCurve γ t‖ +
        α * ‖liftCurve γ (((k + 1 : ℤ) : ℝ) / (M : ℝ)) - liftCurve γ t‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hα0]
    _ ≤ (1 - α) * (L / (M : ℝ)) + α * (L / (M : ℝ)) := by
          gcongr
    _ = L / (M : ℝ) := by ring

private lemma polyLift_local_approx {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) 2 γ)
    {ε δ : ℝ} (hδ : 0 < δ)
    (hosc : ∀ s t : ℝ, |s - t| ≤ δ → ‖deriv (liftCurve γ) s - deriv (liftCurve γ) t‖ ≤ ε)
    {M : ℕ} (hM : 0 < M) (hstep : 1 / (M : ℝ) ≤ δ / 2)
    (t0 s1 s2 : ℝ) (hs1 : |s1 - t0| ≤ δ / 2) (hs2 : |s2 - t0| ≤ δ / 2) (hle : s1 ≤ s2) :
    ‖(polyLift (liftCurve γ) M s2 - polyLift (liftCurve γ) M s1) -
        (s2 - s1) • deriv (liftCurve γ) t0‖ ≤ ε * (s2 - s1) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let w := liftCurve γ
  let v := deriv w t0
  have hw_hasDeriv : ∀ s, HasDerivAt w (deriv w s) s := fun s =>
    ((liftCurve_contDiff hγ).differentiable (by decide) s).hasDerivAt
  -- Single-cell bound: on any grid interval [k/M, (k+1)/M] meeting [t0 - δ/2, t0 + δ/2]
  have hcell : ∀ (k : ℤ) (a b : ℝ), (k : ℝ) / (M : ℝ) ≤ a → a ≤ b → b ≤ ((k + 1 : ℤ) : ℝ) / (M : ℝ) →
      |a - t0| ≤ δ / 2 → |b - t0| ≤ δ / 2 →
      ‖(polyLift w M b - polyLift w M a) - (b - a) • v‖ ≤ ε * (b - a) := by
    intro k a b ha hab hb ha0 hb0
    let p0 : ℝ := (k : ℝ) / (M : ℝ)
    let p1 : ℝ := ((k + 1 : ℤ) : ℝ) / (M : ℝ)
    have hp10 : p1 - p0 = 1 / (M : ℝ) := by
      dsimp [p0, p1]; push_cast; field_simp [hMpos.ne']; ring
    have hp01 : p0 ≤ p1 := by linarith [hp10, one_div_pos.mpr hMpos]
    have hdiff_eq : polyLift w M b - polyLift w M a =
        ((M : ℝ) * (b - a)) • (w p1 - w p0) := by
      rw [polyLift_eq_affine hM (ha.trans hab) hb, polyLift_eq_affine hM ha (hab.trans hb)]
      dsimp only [p0, p1]
      match_scalars <;> ring
    have hsub_eq : (polyLift w M b - polyLift w M a) - (b - a) • v =
        ((M : ℝ) * (b - a)) • ((w p1 - w p0) - (p1 - p0) • v) := by
      rw [hdiff_eq, hp10]
      have hmul : (M : ℝ) * (b - a) * (1 / (M : ℝ)) = b - a := by field_simp [hMpos.ne']
      calc ((M : ℝ) * (b - a)) • (w p1 - w p0) - (b - a) • v
          = ((M : ℝ) * (b - a)) • (w p1 - w p0) - ((M : ℝ) * (b - a) * (1 / (M : ℝ))) • v := by rw [hmul]
        _ = ((M : ℝ) * (b - a)) • (w p1 - w p0) - ((M : ℝ) * (b - a)) • ((1 / (M : ℝ)) • v) := by
            congr 1; rw [mul_smul]
        _ = ((M : ℝ) * (b - a)) • ((w p1 - w p0) - (1 / (M : ℝ)) • v) := (smul_sub _ _ _).symm
    -- MVT on g(s) = w s - s • v over [p0, p1]
    have hg_bd : ∀ s ∈ Set.Icc p0 p1, ‖deriv w s - v‖ ≤ ε := by
      intro s hs
      apply hosc s t0
      have hsa : |s - a| ≤ 1 / (M : ℝ) := by
        rw [abs_le]
        exact ⟨by linarith [hs.1, hab, hb, hp10], by linarith [hs.2, ha, hp10]⟩
      calc |s - t0| = |(s - a) + (a - t0)| := by ring_nf
        _ ≤ |s - a| + |a - t0| := abs_add_le _ _
        _ ≤ 1 / (M : ℝ) + δ / 2 := add_le_add hsa ha0
        _ ≤ δ := by linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => w s - s • v) (f' := fun s => deriv w s - v) (s := Set.Icc p0 p1) (C := ε)
      (fun s _ => by
        have h := ((hw_hasDeriv s).sub ((hasDerivAt_id s).smul_const v)).hasDerivWithinAt (s := Set.Icc p0 p1)
        rwa [one_smul] at h)
      hg_bd (convex_Icc p0 p1) (Set.left_mem_Icc.mpr hp01) (Set.right_mem_Icc.mpr hp01)
    have hg_diff : (w p1 - p1 • v) - (w p0 - p0 • v) = (w p1 - w p0) - (p1 - p0) • v := by
      rw [sub_smul]; abel
    rw [hg_diff, Real.norm_of_nonneg (sub_nonneg.mpr hp01)] at hmvt
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg (mul_nonneg hMpos.le (sub_nonneg.mpr hab))]
    calc (M : ℝ) * (b - a) * ‖(w p1 - w p0) - (p1 - p0) • v‖
        ≤ (M : ℝ) * (b - a) * (ε * (p1 - p0)) :=
          mul_le_mul_of_nonneg_left hmvt (mul_nonneg hMpos.le (sub_nonneg.mpr hab))
      _ = ε * (b - a) := by rw [hp10]; field_simp [hMpos.ne']
  -- Induction on the integer cell gap `N = (⌊M*s2⌋ - ⌊M*s1⌋).toNat`
  have hmain : ∀ (N : ℕ) (a b : ℝ), |a - t0| ≤ δ / 2 → |b - t0| ≤ δ / 2 → a ≤ b →
      ⌊(M : ℝ) * b⌋ - ⌊(M : ℝ) * a⌋ ≤ (N : ℤ) →
      ‖(polyLift w M b - polyLift w M a) - (b - a) • v‖ ≤ ε * (b - a) := by
    intro N
    induction N with
    | zero =>
      intro a b ha0 hb0 hab hgap
      have hfl_le : ⌊(M : ℝ) * a⌋ ≤ ⌊(M : ℝ) * b⌋ :=
        Int.floor_mono (mul_le_mul_of_nonneg_left hab hMpos.le)
      have hfl_eq : ⌊(M : ℝ) * b⌋ = ⌊(M : ℝ) * a⌋ := by omega
      let k : ℤ := ⌊(M : ℝ) * a⌋
      have ha : (k : ℝ) / (M : ℝ) ≤ a := (div_le_iff₀ hMpos).mpr (by rw [mul_comm]; exact Int.floor_le _)
      have hb : b ≤ ((k + 1 : ℤ) : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hMpos, mul_comm]; push_cast
        have := (Int.lt_floor_add_one ((M : ℝ) * b)).le
        rwa [hfl_eq] at this
      exact hcell k a b ha hab hb ha0 hb0
    | succ N ih =>
      intro a b ha0 hb0 hab hgap
      let k : ℤ := ⌊(M : ℝ) * a⌋
      let c : ℝ := ((k + 1 : ℤ) : ℝ) / (M : ℝ)
      by_cases hbc : b ≤ c
      · have ha : (k : ℝ) / (M : ℝ) ≤ a := (div_le_iff₀ hMpos).mpr (by rw [mul_comm]; exact Int.floor_le _)
        exact hcell k a b ha hab hbc ha0 hb0
      · push Not at hbc
        have hac : a ≤ c := by
          dsimp only [c]; rw [le_div_iff₀ hMpos, mul_comm]; push_cast
          exact (Int.lt_floor_add_one _).le
        have hc0 : |c - t0| ≤ δ / 2 := by
          rw [abs_le] at ha0 hb0 ⊢
          exact ⟨by linarith, by linarith⟩
        have ha : (k : ℝ) / (M : ℝ) ≤ a := (div_le_iff₀ hMpos).mpr (by rw [mul_comm]; exact Int.floor_le _)
        have h1 := hcell k a c ha hac le_rfl ha0 hc0
        have hfl_c : ⌊(M : ℝ) * c⌋ = k + 1 := by
          have : (M : ℝ) * c = ((k + 1 : ℤ) : ℝ) := by dsimp [c]; field_simp [hMpos.ne']
          rw [this, Int.floor_intCast]
        have hgap' : ⌊(M : ℝ) * b⌋ - ⌊(M : ℝ) * c⌋ ≤ (N : ℤ) := by
          rw [hfl_c]; push_cast at hgap ⊢; omega
        have h2 := ih c b hc0 hb0 hbc.le hgap'
        have hsplit : (polyLift w M b - polyLift w M a) - (b - a) • v =
            ((polyLift w M c - polyLift w M a) - (c - a) • v) +
            ((polyLift w M b - polyLift w M c) - (b - c) • v) := by
          have hs : (b - a) • v = (c - a) • v + (b - c) • v := by rw [← add_smul]; congr 1; ring
          rw [hs]; abel
        rw [hsplit]
        calc ‖((polyLift w M c - polyLift w M a) - (c - a) • v) +
              ((polyLift w M b - polyLift w M c) - (b - c) • v)‖
            ≤ ‖(polyLift w M c - polyLift w M a) - (c - a) • v‖ +
              ‖(polyLift w M b - polyLift w M c) - (b - c) • v‖ := norm_add_le _ _
          _ ≤ ε * (c - a) + ε * (b - c) := add_le_add h1 h2
          _ = ε * (b - a) := by ring
  exact hmain (⌊(M : ℝ) * s2⌋ - ⌊(M : ℝ) * s1⌋).toNat s1 s2 hs1 hs2 hle (Int.self_le_toNat _)

/-- Descend `polyLift` to `Circle` via `Complex.arg`. -/
private noncomputable def polyCurve (w : ℝ → ℝ²) (M : ℕ) (z : Circle) : ℝ² :=
  polyLift w M (Complex.arg (z : ℂ) / (2 * Real.pi))

private lemma polyCurve_exp {w : ℝ → ℝ²} (hw : Function.Periodic w 1) {M : ℕ} (hM : 0 < M) (t : ℝ) :
    polyCurve w M (Circle.exp (2 * Real.pi * t)) = polyLift w M t := by
  unfold polyCurve
  have harg : Circle.exp (Complex.arg ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ)) =
      Circle.exp (2 * Real.pi * t) := by
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_exp]
    have hnorm : ‖Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    have := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))
    rw [hnorm, Complex.ofReal_one, one_mul] at this
    simpa [Circle.coe_exp] using this
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp harg
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have ht_eq : Complex.arg ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ) / (2 * Real.pi) =
      t + (k : ℝ) * 1 := by
    field_simp [hpi]; linarith
  rw [ht_eq]
  exact (polyLift_periodic hw hM).int_mul k t

private lemma polyCurve_continuous {w : ℝ → ℝ²} (hw : Function.Periodic w 1) {M : ℕ} (hM : 0 < M) :
    Continuous (polyCurve w M) := by
  let e : Set.Icc (0 : ℝ) 1 → Circle := fun t => Circle.exp (2 * Real.pi * t.1)
  have he_cont : Continuous e :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  have he_surj : Function.Surjective e := by
    intro z
    let s : ℝ := Complex.arg (z : ℂ) / (2 * Real.pi)
    let t : ℝ := Int.fract s
    refine ⟨⟨t, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    dsimp only [e]
    have hsplit : 2 * Real.pi * s = 2 * Real.pi * t + (⌊s⌋ : ℤ) * (2 * Real.pi) := by
      dsimp only [t]
      have hf := Int.floor_add_fract s
      linear_combination 2 * Real.pi * hf.symm
    have hexp_eq : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * s) := by
      rw [Circle.exp_eq_exp]
      exact ⟨-⌊s⌋, by push_cast; linarith⟩
    rw [hexp_eq]
    have hmul : 2 * Real.pi * s = Complex.arg (z : ℂ) := by
      dsimp only [s]; field_simp [Real.pi_ne_zero]
    rw [hmul]
    apply Subtype.ext
    rw [Circle.coe_exp]
    have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [hnorm, Complex.ofReal_one, one_mul] at this
    exact this
  have hq : Topology.IsQuotientMap e :=
    he_cont.isClosedMap.isQuotientMap he_cont he_surj
  rw [hq.continuous_iff]
  have hcomp : polyCurve w M ∘ e = fun t : Set.Icc (0 : ℝ) 1 => polyLift w M t.1 := by
    funext t; exact polyCurve_exp hw hM t.1
  rw [hcomp]
  exact (polyLift_continuous hM).comp continuous_subtype_val

private lemma polyCurve_range {w : ℝ → ℝ²} (hw : Function.Periodic w 1) {M : ℕ} (hM : 0 < M) :
    Set.range (polyCurve w M) =
      ⋃ i : Fin M, segment ℝ (w ((i.val : ℝ) / (M : ℝ))) (w (((i.val + 1 : ℕ) : ℝ) / (M : ℝ))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  ext y
  simp only [Set.mem_range, Set.mem_iUnion, segment_eq_image]
  constructor
  · rintro ⟨z, rfl⟩
    let s : ℝ := Int.fract (Complex.arg (z : ℂ) / (2 * Real.pi))
    have hs0 : 0 ≤ s := Int.fract_nonneg _
    have hs1 : s < 1 := Int.fract_lt_one _
    have hval : polyCurve w M z = polyLift w M s := by
      unfold polyCurve
      have hsplit : Complex.arg (z : ℂ) / (2 * Real.pi) =
          s + (⌊Complex.arg (z : ℂ) / (2 * Real.pi)⌋ : ℤ) * 1 := by
        dsimp [s]; linarith [Int.floor_add_fract (Complex.arg (z : ℂ) / (2 * Real.pi))]
      rw [hsplit]
      exact (polyLift_periodic hw hM).int_mul _ s
    rw [hval]
    let k : ℕ := ⌊(M : ℝ) * s⌋₊
    have hk_lt : k < M := (Nat.floor_lt (mul_nonneg hMpos.le hs0)).mpr (by nlinarith)
    have hk_eq : (k : ℤ) = ⌊(M : ℝ) * s⌋ := Int.natCast_floor_eq_floor (mul_nonneg hMpos.le hs0)
    refine ⟨⟨k, hk_lt⟩, Int.fract ((M : ℝ) * s), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    dsimp only [polyLift]
    rw [← hk_eq]
    push_cast
    rfl
  · rintro ⟨i, α, ⟨hα0, hα1⟩, hy⟩
    let t : ℝ := ((i.val : ℝ) + α) / (M : ℝ)
    refine ⟨Circle.exp (2 * Real.pi * t), ?_⟩
    rw [polyCurve_exp hw hM t]
    have ht1 : ((i.val : ℤ) : ℝ) / (M : ℝ) ≤ t := by
      dsimp only [t]; push_cast; exact div_le_div_of_nonneg_right (by linarith) hMpos.le
    have ht2 : t ≤ (((i.val : ℤ) + 1 : ℤ) : ℝ) / (M : ℝ) := by
      dsimp only [t]; push_cast; exact div_le_div_of_nonneg_right (by linarith) hMpos.le
    rw [polyLift_eq_affine hM ht1 ht2]
    have hsub : (M : ℝ) * t - ((i.val : ℤ) : ℝ) = α := by
      dsimp only [t]; push_cast; field_simp [hMpos.ne']; ring
    rw [hsub, ← hy]
    push_cast
    rfl

private theorem inscribedSquare_R1_H2 :
    OMA.R_InscribedSquare_exists_inscribed_square_of_C2_R1.H2 := by
  intro γ hγ
  obtain ⟨m, L, hm_pos, hL_pos, hm_le, hL_le⟩ := liftCurve_speed_bounds hγ
  obtain ⟨δ, hδ_pos, hδ4, hosc⟩ := liftCurve_deriv_osc hγ (ε := m / 18) (by positivity)
  obtain ⟨η, hη_pos, hfar⟩ := liftCurve_far_sep hγ hδ_pos hδ4
  let w := liftCurve γ
  have hw_per : Function.Periodic w 1 := liftCurve_periodic γ
  let M : ℕ → ℕ := fun n =>
    max 1 (max ⌈2 / δ⌉₊ (max ⌈3 * L / η⌉₊ ⌈L * ((n : ℝ) + 1)⌉₊))
  have hM_pos : ∀ n, 0 < M n := fun n => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM_step : ∀ n, 1 / ((M n : ℝ)) ≤ δ / 2 := fun n => by
    have h1 : 2 / δ ≤ (M n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _))
    rw [div_le_iff₀ (by exact_mod_cast hM_pos n : (0 : ℝ) < M n)]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ δ / 2)
    have h2 : δ / 2 * (2 / δ) = 1 := by field_simp [hδ_pos.ne']
    linarith
  have hM_eta : ∀ n, L / (M n : ℝ) ≤ η / 3 := fun n => by
    have h1 : 3 * L / η ≤ (M n : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right 1 _))
    rw [div_le_iff₀ (by exact_mod_cast hM_pos n : (0 : ℝ) < M n)]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ η / 3)
    have h2 : η / 3 * (3 * L / η) = L := by field_simp [hη_pos.ne']
    linarith
  have hM_err : ∀ n, L / (M n : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1n : ⌈L * ((n : ℝ) + 1)⌉₊ ≤ M n :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right 1 _)
    have h1 : L * ((n : ℝ) + 1) ≤ (M n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr h1n)
    rw [div_le_div_iff₀ (by exact_mod_cast hM_pos n : (0 : ℝ) < M n) hn1]
    linarith
  let p : ℕ → Circle → ℝ² := fun n => polyCurve w (M n)
  refine ⟨p, ?_, ?_, ?_⟩
  · -- Part 1: Each p n is an embedding whose range is a finite union of segments
    intro n
    have hcont : Continuous (p n) := polyCurve_continuous hw_per (hM_pos n)
    have hinj : Function.Injective (p n) := by
      intro z1 z2 hz
      by_contra hne
      let s1 : ℝ := Complex.arg (z1 : ℂ) / (2 * Real.pi)
      let s2 : ℝ := Complex.arg (z2 : ℂ) / (2 * Real.pi)
      have harg_eq : ∀ z : Circle, Circle.exp (2 * Real.pi * (Complex.arg (z : ℂ) / (2 * Real.pi))) = z := fun z => by
        have hm : 2 * Real.pi * (Complex.arg (z : ℂ) / (2 * Real.pi)) = Complex.arg (z : ℂ) := by
          field_simp [Real.pi_ne_zero]
        rw [hm]
        apply Subtype.ext
        rw [Circle.coe_exp]
        have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
        rw [Circle.norm_coe z, Complex.ofReal_one, one_mul] at this
        exact this
      have hp1 : p n z1 = polyLift w (M n) s1 := by
        rw [← harg_eq z1]; exact polyCurve_exp hw_per (hM_pos n) s1
      have hp2 : p n z2 = polyLift w (M n) s2 := by
        rw [← harg_eq z2]; exact polyCurve_exp hw_per (hM_pos n) s2
      have hpeq : polyLift w (M n) s1 = polyLift w (M n) s2 := by rw [← hp1, ← hp2, hz]
      by_cases hnear : ∃ k : ℤ, |s1 - s2 - (k : ℝ)| < δ / 2
      · obtain ⟨k, hk⟩ := hnear
        let s2' : ℝ := s2 + (k : ℝ)
        have hpeq' : polyLift w (M n) s1 = polyLift w (M n) s2' := by
          have hk1 : s2' = s2 + (k : ℝ) * 1 := by dsimp [s2']; ring
          rw [hpeq, hk1]; exact ((polyLift_periodic hw_per (hM_pos n)).int_mul k s2).symm
        have hsne : s1 ≠ s2' := by
          intro hEq
          apply hne
          rw [← harg_eq z1, ← harg_eq z2]
          change Circle.exp (2 * Real.pi * s1) = Circle.exp (2 * Real.pi * s2)
          rw [hEq]
          dsimp only [s2']
          rw [Circle.exp_eq_exp]
          exact ⟨k, by ring⟩
        have hdiff_abs : |s1 - s2'| ≤ δ / 2 := by
          have : s1 - s2' = s1 - s2 - (k : ℝ) := by dsimp [s2']; ring
          rw [this]; exact hk.le
        have hbound : (17 / 18 : ℝ) * ‖deriv w s1‖ * |s2' - s1| ≤
            ‖polyLift w (M n) s2' - polyLift w (M n) s1‖ := by
          rcases le_total s1 s2' with hle | hle
          · have ha := polyLift_local_approx hγ hδ_pos hosc (hM_pos n) (hM_step n)
              s1 s1 s2' (by rw [sub_self, abs_zero]; linarith) (by rw [abs_sub_comm]; exact hdiff_abs) hle
            have htri := norm_sub_norm_le ((s2' - s1) • deriv w s1)
              (polyLift w (M n) s2' - polyLift w (M n) s1)
            rw [norm_sub_rev ((s2' - s1) • deriv w s1)] at htri
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle)] at htri
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            have hm1 := hm_le s1
            dsimp only [w] at htri ⊢
            nlinarith
          · have ha := polyLift_local_approx hγ hδ_pos hosc (hM_pos n) (hM_step n)
              s1 s2' s1 (by rw [abs_sub_comm]; exact hdiff_abs) (by rw [sub_self, abs_zero]; linarith) hle
            have htri := norm_sub_norm_le ((s1 - s2') • deriv w s1)
              (polyLift w (M n) s1 - polyLift w (M n) s2')
            rw [norm_sub_rev ((s1 - s2') • deriv w s1)] at htri
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle)] at htri
            rw [norm_sub_rev (polyLift w (M n) s2')]
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
            have hm1 := hm_le s1
            dsimp only [w] at htri ⊢
            nlinarith
        rw [hpeq', sub_self, norm_zero] at hbound
        have hpos_lhs : 0 < (17 / 18 : ℝ) * ‖deriv w s1‖ * |s2' - s1| :=
          mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le hm_pos (hm_le s1)))
            (abs_pos.mpr (sub_ne_zero.mpr hsne.symm))
        linarith
      · push Not at hnear
        have hsep := hfar s1 s2 hnear
        have hd1 := polyLift_dist_le hγ hL_le (hM_pos n) s1
        have hd2 := polyLift_dist_le hγ hL_le (hM_pos n) s2
        have htri : dist (w s1) (w s2) ≤ dist (w s1) (polyLift w (M n) s1) + dist (w s2) (polyLift w (M n) s2) := by
          calc dist (w s1) (w s2)
              ≤ dist (w s1) (polyLift w (M n) s1) + dist (polyLift w (M n) s1) (w s2) := dist_triangle _ _ _
            _ = dist (w s1) (polyLift w (M n) s1) + dist (w s2) (polyLift w (M n) s2) := by
                rw [hpeq, dist_comm (polyLift w (M n) s2) (w s2)]
        have heta := hM_eta n
        dsimp only [w] at htri
        linarith
    refine ⟨(hcont.isClosedEmbedding hinj).isEmbedding, M n,
      fun i => w ((i.val : ℝ) / (M n : ℝ)),
      fun i => w (((i.val + 1 : ℕ) : ℝ) / (M n : ℝ)),
      polyCurve_range hw_per (hM_pos n)⟩
  · -- Part 2: Uniform convergence dist (γ t) (p n t) ≤ 1 / (n + 1)
    intro n z
    let s : ℝ := Complex.arg (z : ℂ) / (2 * Real.pi)
    have harg_eq : Circle.exp (2 * Real.pi * s) = z := by
      have hm : 2 * Real.pi * s = Complex.arg (z : ℂ) := by
        dsimp [s]; field_simp [Real.pi_ne_zero]
      rw [hm]
      apply Subtype.ext
      rw [Circle.coe_exp]
      have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rw [Circle.norm_coe z, Complex.ofReal_one, one_mul] at this
      exact this
    rw [← harg_eq]
    have hp_eq : p n (Circle.exp (2 * Real.pi * s)) = polyLift w (M n) s :=
      polyCurve_exp hw_per (hM_pos n) s
    rw [hp_eq]
    exact (polyLift_dist_le hγ hL_le (hM_pos n) s).trans (hM_err n)
  · -- Part 3: Local 9/8 distortion around every t : Circle
    intro t
    let t0 : ℝ := Complex.arg (t : ℂ) / (2 * Real.pi)
    have ht0 : Circle.exp (2 * Real.pi * t0) = t := by
      have hm : 2 * Real.pi * t0 = Complex.arg (t : ℂ) := by
        dsimp [t0]; field_simp [Real.pi_ne_zero]
      rw [hm]
      apply Subtype.ext
      rw [Circle.coe_exp]
      have := Complex.norm_mul_exp_arg_mul_I (t : ℂ)
      rw [Circle.norm_coe t, Complex.ofReal_one, one_mul] at this
      exact this
    let θ : Circle → ℝ := fun z => Complex.arg (((z * t⁻¹ : Circle) : ℂ)) / (2 * Real.pi)
    have hθ_cont : ContinuousAt θ t := by
      have h1 : ContinuousAt (fun z : Circle => ((z * t⁻¹ : Circle) : ℂ)) t :=
        (continuous_subtype_val.comp (continuous_id.mul continuous_const)).continuousAt
      have hval1 : ((t * t⁻¹ : Circle) : ℂ) = 1 := by simp
      have harg1 : ContinuousAt Complex.arg ((t * t⁻¹ : Circle) : ℂ) := by
        rw [hval1]; exact Complex.continuousAt_arg (Or.inl zero_lt_one)
      exact (ContinuousAt.comp (f := fun z : Circle => ((z * t⁻¹ : Circle) : ℂ))
        (g := Complex.arg) harg1 h1).div_const (2 * Real.pi)
    have hθ_zero : θ t = 0 := by
      dsimp only [θ]; simp
    let U : Set Circle := {z : Circle | |θ z| ≤ δ / 2}
    have hU : U ∈ 𝓝 t := by
      have hopen : {z : Circle | |θ z| < δ / 2} ∈ 𝓝 t := by
        have hcont_abs : ContinuousAt (fun z => |θ z|) t := continuous_abs.continuousAt.comp hθ_cont
        exact hcont_abs.eventually (gt_mem_nhds (by dsimp only; rw [hθ_zero, abs_zero]; linarith))
      exact Filter.mem_of_superset hopen fun z (hz : |θ z| < δ / 2) =>
        show |θ z| ≤ δ / 2 from le_of_lt hz
    refine ⟨U, hU, Filter.Eventually.of_forall fun n => ?_⟩
    let c : ℝ := (17 / 18 : ℝ) * ‖deriv w t0‖
    refine ⟨fun z => c * θ z, fun v hv w0 hw0 => ?_⟩
    have hv_exp : Circle.exp (2 * Real.pi * (t0 + θ v)) = v := by
      rw [mul_add, Circle.exp_add, ht0]
      have hθv : 2 * Real.pi * θ v = Complex.arg (((v * t⁻¹ : Circle) : ℂ)) := by
        dsimp [θ]; field_simp [Real.pi_ne_zero]
      rw [hθv]
      have hsub : Circle.exp (Complex.arg (((v * t⁻¹ : Circle) : ℂ))) = v * t⁻¹ := by
        apply Subtype.ext
        rw [Circle.coe_exp]
        have harg := Complex.norm_mul_exp_arg_mul_I (((v * t⁻¹ : Circle) : ℂ))
        have hnorm : ‖((v * t⁻¹ : Circle) : ℂ)‖ = 1 := Circle.norm_coe (v * t⁻¹)
        rw [hnorm, Complex.ofReal_one, one_mul] at harg
        exact harg
      rw [hsub, mul_comm t (v * t⁻¹), mul_assoc, inv_mul_cancel, mul_one]
    have hw_exp : Circle.exp (2 * Real.pi * (t0 + θ w0)) = w0 := by
      rw [mul_add, Circle.exp_add, ht0]
      have hθw : 2 * Real.pi * θ w0 = Complex.arg (((w0 * t⁻¹ : Circle) : ℂ)) := by
        dsimp [θ]; field_simp [Real.pi_ne_zero]
      rw [hθw]
      have hsub : Circle.exp (Complex.arg (((w0 * t⁻¹ : Circle) : ℂ))) = w0 * t⁻¹ := by
        apply Subtype.ext
        rw [Circle.coe_exp]
        have harg := Complex.norm_mul_exp_arg_mul_I (((w0 * t⁻¹ : Circle) : ℂ))
        have hnorm : ‖((w0 * t⁻¹ : Circle) : ℂ)‖ = 1 := Circle.norm_coe (w0 * t⁻¹)
        rw [hnorm, Complex.ofReal_one, one_mul] at harg
        exact harg
      rw [hsub, mul_comm t (w0 * t⁻¹), mul_assoc, inv_mul_cancel, mul_one]
    have hpv : p n v = polyLift w (M n) (t0 + θ v) := by
      conv_lhs => rw [← hv_exp]
      exact polyCurve_exp hw_per (hM_pos n) (t0 + θ v)
    have hpw : p n w0 = polyLift w (M n) (t0 + θ w0) := by
      conv_lhs => rw [← hw_exp]
      exact polyCurve_exp hw_per (hM_pos n) (t0 + θ w0)
    have hs1 : |(t0 + θ v) - t0| ≤ δ / 2 := by
      rw [add_sub_cancel_left]; exact hv
    have hs2 : |(t0 + θ w0) - t0| ≤ δ / 2 := by
      rw [add_sub_cancel_left]; exact hw0
    have happrox_symm :
        ‖(polyLift w (M n) (t0 + θ v) - polyLift w (M n) (t0 + θ w0)) -
            (θ v - θ w0) • deriv w t0‖ ≤ (m / 18) * |θ v - θ w0| := by
      rcases le_total (θ w0) (θ v) with hle | hle
      · have h := polyLift_local_approx hγ hδ_pos hosc (hM_pos n) (hM_step n)
          t0 (t0 + θ w0) (t0 + θ v) hs2 hs1 (by linarith)
        have hsub : (t0 + θ v) - (t0 + θ w0) = θ v - θ w0 := by ring
        rw [hsub] at h
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact h
      · have h := polyLift_local_approx hγ hδ_pos hosc (hM_pos n) (hM_step n)
          t0 (t0 + θ v) (t0 + θ w0) hs1 hs2 (by linarith)
        have hsub : (t0 + θ w0) - (t0 + θ v) = -(θ v - θ w0) := by ring
        have hneg : (polyLift w (M n) (t0 + θ w0) - polyLift w (M n) (t0 + θ v)) -
            (-(θ v - θ w0)) • deriv w t0 =
            -((polyLift w (M n) (t0 + θ v) - polyLift w (M n) (t0 + θ w0)) -
              (θ v - θ w0) • deriv w t0) := by rw [neg_smul]; abel
        rw [hsub, hneg, norm_neg] at h
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        exact h
    have hdist_eq : dist (p n v) (p n w0) =
        ‖polyLift w (M n) (t0 + θ v) - polyLift w (M n) (t0 + θ w0)‖ := by
      rw [hpv, hpw, dist_eq_norm]
    have hf_eq : |c * θ v - c * θ w0| = (17 / 18 : ℝ) * ‖deriv w t0‖ * |θ v - θ w0| := by
      rw [← mul_sub, abs_mul, abs_of_pos (show 0 < c by dsimp [c]; linarith [hm_le t0])]
    have hm_t0 : m ≤ ‖deriv w t0‖ := hm_le t0
    have habs0 : 0 ≤ |θ v - θ w0| := abs_nonneg _
    rw [hdist_eq, hf_eq]
    have hnorm_lin : ‖(θ v - θ w0) • deriv w t0‖ = |θ v - θ w0| * ‖deriv w t0‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have hlo : ‖(θ v - θ w0) • deriv w t0‖ -
        ‖(polyLift w (M n) (t0 + θ v) - polyLift w (M n) (t0 + θ w0)) -
          (θ v - θ w0) • deriv w t0‖ ≤
        ‖polyLift w (M n) (t0 + θ v) - polyLift w (M n) (t0 + θ w0)‖ := by
      have htri := norm_sub_norm_le ((θ v - θ w0) • deriv w t0)
        (polyLift w (M n) (t0 + θ v) - polyLift w (M n) (t0 + θ w0))
      have hrev : ‖(θ v - θ w0) • deriv w t0 -
          (polyLift w (M n) (t0 + θ v) - polyLift w (M n) (t0 + θ w0))‖ =
          ‖(polyLift w (M n) (t0 + θ v) - polyLift w (M n) (t0 + θ w0)) -
          (θ v - θ w0) • deriv w t0‖ := norm_sub_rev _ _
      linarith
    have hhi : ‖polyLift w (M n) (t0 + θ v) - polyLift w (M n) (t0 + θ w0)‖ ≤
        ‖(θ v - θ w0) • deriv w t0‖ +
        ‖(polyLift w (M n) (t0 + θ v) - polyLift w (M n) (t0 + θ w0)) -
          (θ v - θ w0) • deriv w t0‖ := by
      have := norm_add_le ((θ v - θ w0) • deriv w t0)
        ((polyLift w (M n) (t0 + θ v) - polyLift w (M n) (t0 + θ w0)) -
          (θ v - θ w0) • deriv w t0)
      simpa only [add_sub_cancel] using this
    rw [hnorm_lin] at hlo hhi
    constructor
    · nlinarith
    · nlinarith

end OMA.C2Square

theorem OMA.solution : OMA.R_InscribedSquare_exists_inscribed_square_of_C2_R1.H2 :=
  OMA.C2Square.inscribedSquare_R1_H2
