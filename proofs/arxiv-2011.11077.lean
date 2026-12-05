import OMAStatements.S_arxiv_2011_11077
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11077.main := by
  intro R W _ _ _ B V ambient intersection restricted
  refine ⟨⟨Submodule.mapQ intersection ambient V.subtype le_rfl, ?_⟩, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.Quotient.mk_eq_zero]
      exact hx
  · have H : intersection ≤ restricted := by
      intro v hv
      have hv' : B (v : W) = 0 := hv
      show (B.compl₁₂ V.subtype V.subtype) v = 0
      ext w
      simp [LinearMap.compl₁₂_apply, hv']
    exact ⟨Submodule.factor H, Submodule.factor_surjective H⟩
