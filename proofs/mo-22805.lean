import OMAStatements.S_mo_22805
import Mathlib
open Matrix OMA.S_mo_22805
theorem OMA.solution : type_of% @OMA.S_mo_22805.main := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro Z h
  have d (i j : Fin 2) : act Z i j = (![1,-1] i : ℂ) * Z i j * (![1,-1] j : ℂ) := by
    fin_cases i <;> fin_cases j <;> simp [act,D, Matrix.mul_apply,Matrix.diagonal]
  constructor
  · intro hf
    have e (i j : Fin 2) := (d i j).symm.trans (congrFun (congrFun hf i) j)
    have e₁ := e 0 1
    have e₂ := e 1 0
    simp at e₁ e₂
    have p := h.2 (![1,0]) (by intro he; have := congrFun he 0; norm_num at this)
    have q := h.2 (![0,1]) (by intro he; have := congrFun he 1; norm_num at this)
    refine ⟨Z 0 0,Z 1 1, ?_, ?_, ?_⟩
    · simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using p
    · simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using q
    · ext i j
      fin_cases i <;> fin_cases j <;> simp_all [Matrix.diagonal]
      · linear_combination -e₁ / 2
      · linear_combination -e₂ / 2
  · rintro ⟨a,b,ha,hb,rfl⟩
    ext i j
    rw [d]
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
