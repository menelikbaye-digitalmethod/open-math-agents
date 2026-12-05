import OMAStatements.S_mo_439114
import Mathlib

open OMA.S_mo_439114

theorem OMA.solution : type_of% @OMA.S_mo_439114.main := by
  constructor
  · intro g
    constructor
    · intro h
      obtain ⟨ha,hb⟩ := h (0,1)
      obtain ⟨hc,hd⟩ := h (1,0)
      have e := congrArg Prod.fst ha
      have f := congrArg Prod.snd ha
      have k := congrArg Prod.fst hd
      simp [A,B,act] at e f k
      have d : g 1 1 = g 0 0 := by linear_combination -e / 2
      refine ⟨g 0 0, ?_⟩
      rintro ⟨x,y⟩
      apply Prod.ext <;> simp [act,f,k,d]
    · rintro ⟨c,h⟩ v
      constructor <;> rw [h, h v] <;> apply Prod.ext <;> simp [A,B,act] <;> ring
  · constructor
    · norm_num [A, Matrix.det_fin_two]
    · intro h
      have hp : Cohomologous (boundary (1,0)) 0 := ⟨(1,0), sub_zero _⟩
      obtain ⟨w,hw⟩ := h _ _ hp
      have he := congrArg (fun p : V × V => p.2.1) hw
      norm_num [onPeriods,boundary,act,A,B] at he
