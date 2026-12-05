import OMAStatements.S_mo_321453

theorem DP10_cc_cont {B F E : Type*} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace E] {proj : E → B} (e₁ e₂ : Bundle.Trivialization F proj) (U : Set B)
    (hU : U ⊆ e₁.baseSet ∩ e₂.baseSet) :
    Continuous (fun p : U × F => e₁.coordChange e₂ p.1 p.2) := by
  have hf : Continuous (fun p : U × F => ((p.1 : B), p.2)) := by fun_prop
  have h1 : Continuous (fun p : U × F => e₁.toOpenPartialHomeomorph.symm ((p.1 : B), p.2)) := by
    refine e₁.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous hf ?_
    intro p
    rw [e₁.target_eq]
    exact ⟨(hU p.1.2).1, Set.mem_univ _⟩
  have h2 : Continuous (fun p : U × F =>
      e₂.toOpenPartialHomeomorph (e₁.toOpenPartialHomeomorph.symm ((p.1 : B), p.2))) := by
    refine e₂.toOpenPartialHomeomorph.continuousOn.comp_continuous h1 ?_
    intro p
    rw [e₂.mem_source, e₁.proj_symm_apply' (hU p.1.2).1]
    exact (hU p.1.2).2
  exact continuous_snd.comp h2

theorem OMA.solution : type_of% @OMA.S_mo_321453.main := by
  refine ⟨?_, ?_⟩
  · intro B F E _ _ _ proj _ ei ej
    let G : C((ei.baseSet ∩ ej.baseSet : Set B) × F, F) :=
      ⟨fun p => ej.coordChange ei p.1 p.2,
        DP10_cc_cont ej ei _ (fun x hx => ⟨hx.2, hx.1⟩)⟩
    have : (fun x : ↥(ei.baseSet ∩ ej.baseSet) =>
        OMA.S_mo_321453.toCO (OMA.S_mo_321453.transition ei ej x.2.1 x.2.2).symm) = G.curry := by
      funext x
      ext y
      rfl
    rw [this]
    exact G.curry.continuous
  · intro B F E _ _ _ proj _ ei ej ek
    let G : C((ei.baseSet ∩ ej.baseSet ∩ ek.baseSet : Set B) × F, F) :=
      ⟨fun p => ei.coordChange ek p.1 p.2,
        DP10_cc_cont ei ek _ (fun x hx => ⟨hx.1.1, hx.2⟩)⟩
    have : (fun x : ↥(ei.baseSet ∩ ej.baseSet ∩ ek.baseSet) =>
        OMA.S_mo_321453.toCO ((OMA.S_mo_321453.transition ei ej x.2.1.1 x.2.1.2).trans
          (OMA.S_mo_321453.transition ej ek x.2.1.2 x.2.2))) = G.curry := by
      funext x
      ext y
      show ej.coordChange ek x (ei.coordChange ej x y) = ei.coordChange ek x y
      exact Bundle.Trivialization.coordChange_coordChange ei ej ek x.2.1.1 x.2.1.2 y
    rw [this]
    exact G.curry.continuous
