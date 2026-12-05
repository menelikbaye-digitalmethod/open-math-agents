import OMAStatements.S_mo_272706
import Mathlib
open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_272706.main := by
  let q : ℂ → ℝ := fun z => z.re ^ 2 + z.im ^ 2
  let f : ℂ → ℝ := fun z => (1 - (1 + q z)⁻¹) / 2
  let g : ℂ → ℝ := fun z => ((1 + q z)^2)⁻¹
  have hq (z : ℂ) : 0 ≤ q z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp (z : ℂ) : 0 < 1 + q z := by linarith [hq z]
  have hs : ContDiff ℝ ⊤ q := (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have hi : ContDiff ℝ ⊤ (fun z => (1 + q z)⁻¹) := (contDiff_const.add hs).inv (fun z => (hp z).ne')
  refine ⟨f, g, (contDiff_const.sub hi).div_const 2, ?_, ?_, ?_, ?_, isCompact_singleton, ?_, ?_, ?_⟩
  · exact ((contDiff_const.add hs).pow 2).inv (fun z => pow_ne_zero _ (hp z).ne')
  · intro z
    exact inv_pos.mpr (pow_pos (hp z) _)
  · intro z
    simpa using (continuous_id.tendsto (0 : ℂ)).mul_const z |>.mono_left nhdsWithin_le_nhds
  · ext z
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨w, hw⟩
      by_contra hz
      have hn : Tendsto (fun t : ℂ => ‖t‖) (comap (fun t : ℂ => ‖t‖) atTop) atTop := tendsto_comap
      have hb : Tendsto (fun t : ℂ => ‖t * z‖) (comap (fun t : ℂ => ‖t‖) atTop) atTop := by
        simpa only [norm_mul] using hn.atTop_mul_const (norm_pos_iff.mpr hz)
      have hc : Tendsto (fun t : ℂ => ‖t * z‖) (comap (fun t : ℂ => ‖t‖) atTop) (𝓝 ‖w‖) := (continuous_norm.tendsto w).comp hw
      haveI : NeBot (comap (fun t : ℂ => ‖t‖) atTop) := by
        apply Filter.comap_neBot
        intro t ht
        obtain ⟨b, hb⟩ := mem_atTop_sets.mp ht
        refine ⟨((max b 0 : ℝ) : ℂ), ?_⟩
        rw [Complex.norm_of_nonneg (le_max_right b 0)]
        exact hb _ (le_max_left b 0)
      exact not_tendsto_atTop_of_tendsto_nhds hc hb
    · rintro rfl
      exact ⟨0, by simp⟩
  · intro z
    have hd := (Complex.reCLM.hasFDerivAt.pow 2).add (Complex.imCLM.hasFDerivAt.pow 2) (x := z)
    have hd' := (hasDerivAt_inv (hp z).ne').comp_hasFDerivAt z ((hasFDerivAt_const (c := (1 : ℝ)) (x := z)).add hd)
    have hh := ((hasFDerivAt_const (c := (1 : ℝ)) (x := z)).sub hd').const_mul (1 / 2 : ℝ)
    refine (hh.congr_of_eventuallyEq (f₁ := f) ?_).congr_fderiv ?_
    · filter_upwards with v
      change (1 - (1 + q v)⁻¹) / 2 = (1 / 2) * (1 - (1 + q v)⁻¹)
      ring
    · apply ContinuousLinearMap.ext
      intro v
      simp [g]
      ring
  · intro z s
    simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_exp s)).mul_const z)
  · refine ⟨1, ?_⟩
    have hf (z : ℂ) : f z ≤ 1 := by
      dsimp [f]
      linarith [inv_pos.mpr (hp z)]
    intro hc
    obtain ⟨b, hb⟩ := (hc.image continuous_norm).bddAbove
    have hle := hb (show ‖((max b 0 + 1 : ℝ) : ℂ)‖ ∈ _ from ⟨_, hf _, rfl⟩)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
    linarith [le_max_left b 0]
