import OMAStatements.S_mo_97562

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_97562.main := by
  intro C J _ _ c F hc
  have h : c.π.app c.pt = 𝟙 c.pt := by
    apply hc.hom_ext
    intro j
    simpa using (c.w (c.π.app (F.obj j)))
  refine ⟨IsInitial.ofUniqueHom (fun x => c.π.app x) ?_⟩
  intro x f
  simpa [h] using (c.w f)
