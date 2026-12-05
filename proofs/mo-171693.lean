import OMAStatements.S_mo_171693

open OMA.S_mo_171693

theorem OMA.solution : type_of% @OMA.S_mo_171693.main := by
  refine ⟨2, 2, by decide, by decide, by decide, ?_⟩
  rintro ⟨f, hf, hline⟩
  let a : Fin 2 → Fin 2 := ![0, 0]
  let b : Fin 2 → Fin 2 := ![1, 0]
  let d : Fin 2 → Fin 2 := ![1, 1]
  have hab := hline 0 a b (by decide) (by decide)
  have hbd := hline 1 b d (by decide) (by decide)
  have had : f a = f d := by
    funext c
    have h₁ := hab c
    have h₂ := hbd c
    omega
  exact (by decide : a 0 ≠ d 0) (congrFun (hf.1 had) 0)
