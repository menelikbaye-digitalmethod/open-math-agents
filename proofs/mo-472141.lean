import OMAStatements.S_mo_472141
import Mathlib
open Topology Set TopologicalSpace OMA.S_mo_472141

theorem OMA.solution : type_of% @OMA.S_mo_472141.main := by
  letI : TopologicalSpace (B →ₐ[ℂ] ℂ) := pointwise B
  letI : TopologicalSpace (F →ₐ[ℂ] ℂ) := pointwise F
  intro e hn
  have h : Continuous restrictChar := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro f
    exact (continuous_apply (f : B)).comp (continuous_induced_dom : Continuous (fun χ : B →ₐ[ℂ] ℂ => (χ : B → ℂ)))
  refine ⟨h, ?_⟩
  by_contra! hs
  apply hn
  let S := restrictChar ∘ e
  have hS : Continuous S := h.comp e.continuous
  have sur : Function.Surjective S := Function.Surjective.comp (show Function.Surjective restrictChar from hs) e.surjective
  obtain ⟨d,hc,hd⟩ := exists_countable_dense ℝ
  let f := S ∘ stoneCechUnit (α := ℝ)
  have hf : Continuous f := hS.comp continuous_stoneCechUnit
  have hden : DenseRange f := sur.denseRange.comp denseRange_stoneCechUnit hS
  refine ⟨f '' d, hc.image f, dense_iff_inter_open.mpr ?_⟩
  intro U ho hu
  obtain ⟨x,hx⟩ := hden.exists_mem_open ho hu
  obtain ⟨z,hz,hU⟩ := hd.exists_mem_open (ho.preimage hf) ⟨x,hx⟩
  exact ⟨f z,hU,⟨z,hz,rfl⟩⟩
