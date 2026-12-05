import OMAStatements.S_mo_461197
import Mathlib
open OMA.S_mo_461197 Filter MeasureTheory InnerProductSpace
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_461197.main := by
  let f : ℂ → ℂ := fun z => (1-z)⁻¹ + (1-z)⁻¹ - 1
  have ha (z : ℂ) (hz : z ≠ 1) : AnalyticAt ℂ f z := by
    dsimp [f]
    fun_prop (disch := exact sub_ne_zero.mpr hz.symm)
  have hb (p : ℂ) (hp : ‖p‖ = 1) (hn : p ≠ 1) : Upper (fun z => (f z).re) p := by
    have hs := Complex.sq_norm p
    rw [hp, Complex.normSq_apply] at hs
    have hd : Complex.normSq (1-p) ≠ 0 := Complex.normSq_eq_zero.not.mpr (sub_ne_zero.mpr hn.symm)
    have he : (f p).re = 0 := by
      simp only [f, Complex.sub_re, Complex.add_re, Complex.inv_re, Complex.one_re]
      field_simp [hd]
      simp [Complex.normSq_apply] <;> nlinarith
    intro ε hε
    have hc := Complex.continuous_re.continuousAt.comp (ha p hn).continuousAt
    exact ((hc.tendsto.eventually (gt_mem_nhds (by simpa [Function.comp_def, he] using hε : (Complex.re ∘ f) p < ε)))).filter_mono nhdsWithin_le_nhds
  refine ⟨fun z => (f z).re, ?_, hb, ?_, ?_⟩
  · intro z hz
    apply (ha z ?_).harmonicAt_re
    rintro rfl
    simp at hz
  · intro μ inst
    have hn : ∀ᵐ p ∂μ, p ≠ (1 : ℂ) := by
      rw [ae_iff]
      simpa using (measure_singleton (μ := μ) (1 : ℂ))
    filter_upwards [hn] with p hp using fun h => hb p h hp
  · norm_num [f]
