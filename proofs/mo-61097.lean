import OMAStatements.S_mo_61097

open OMA.S_mo_61097

theorem OMA.solution : type_of% @OMA.S_mo_61097.main := by
  intro k F _ _ _ B _
  constructor
  · intro σ
    constructor
    · intro he
      let e := (σ.subalgebraMap B).trans (Subalgebra.equivOfEq _ _ he)
      refine ⟨e,fun _ => rfl,?_⟩
      intro g hg
      ext b
      exact hg b
    · rintro ⟨e,h,_⟩
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact h ⟨x,hx⟩ ▸ (e ⟨x,hx⟩).property
      · intro hy
        obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
        exact ⟨x,x.property,(h x).symm.trans (congrArg Subtype.val hx)⟩
  · intro e
    refine ⟨IsFractionRing.algEquivOfAlgEquiv e,fun b => ?_⟩
    exact (IsFractionRing.algEquivOfAlgEquiv_algebraMap e b).symm
