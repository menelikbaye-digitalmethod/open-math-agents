import OMAStatements.S_mo_290131
open Polynomial OMA.S_mo_290131

theorem OMA.solution : type_of% @OMA.S_mo_290131.main := by
  rintro D hinf s ⟨p,h⟩
  have heq : p = C 2 := by
    apply p.eq_of_infinite_eval_eq
    apply hinf.mono
    intro z hz
    simpa [coord,iwahoriTrace] using h (.inl ⟨z,hz⟩)
  have he := h (.inr ())
  norm_num [heq,coord,iwahoriTrace] at he
