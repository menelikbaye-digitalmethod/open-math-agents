import OMAStatements.S_mo_506235
import Mathlib

open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506235.main) := by
  rintro ⟨f,g,hf,hg,hn,_,h⟩
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_inv]
    exact tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  have hd : Differentiable ℂ (fun z : ℂ => f (z,0)) := hf.comp (differentiable_id.prodMk (differentiable_const 0))
  apply hn (0,0)
  apply hd.apply_eq_of_tendsto_cocompact
  have hg' : Continuous (fun z : ℂ => g (z,0)) := hg.continuous.comp (continuous_id.prodMk continuous_const)
  have ht := hi.neg.mul ((hg'.tendsto 0).comp hi)
  simp only [neg_zero, zero_mul] at ht
  apply ht.congr'
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
  simpa [Function.comp_def] using (h z 0 hz).symm
