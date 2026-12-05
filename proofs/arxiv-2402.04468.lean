import OMAStatements.S_arxiv_2402_04468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_04468.main := by
  intro k V _ _ _ Q Δ H hQQ hQΔ hΔΔ
  have hres : ∀ x ∈ LinearMap.ker Q, Δ x ∈ LinearMap.ker Q := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := hQΔ x
    rw [hx, map_zero, add_zero] at this
    exact this
  let Δ' : Module.End k (LinearMap.ker Q) := Δ.restrict hres
  have hle : OMA.S_arxiv_2402_04468.boundaries Q ≤
      (OMA.S_arxiv_2402_04468.boundaries Q).comap Δ' := by
    intro v hv
    simp only [OMA.S_arxiv_2402_04468.boundaries, Submodule.mem_comap,
      Submodule.subtype_apply, LinearMap.mem_range] at hv ⊢
    obtain ⟨u, hu⟩ := hv
    refine ⟨-Δ u, ?_⟩
    have h1 := hQΔ u
    rw [hu] at h1
    show Q (-Δ u) = Δ (v : V)
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_right h1
  refine ⟨(OMA.S_arxiv_2402_04468.boundaries Q).mapQ
      (OMA.S_arxiv_2402_04468.boundaries Q) Δ' hle, ?_, ?_⟩
  · intro v w hvw
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
    congr 1
    exact Subtype.ext hvw
  · apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      rw [LinearMap.comp_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
        LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
      simp only [OMA.S_arxiv_2402_04468.boundaries, Submodule.mem_comap,
        Submodule.subtype_apply, LinearMap.mem_range]
      refine ⟨H v, ?_⟩
      show Q (H v) = Δ (Δ (v : V))
      rw [hΔΔ, LinearMap.mem_ker.mp v.2, map_zero, add_zero]
