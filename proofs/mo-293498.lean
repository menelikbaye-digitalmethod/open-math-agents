import OMAStatements.S_mo_293498
import Mathlib

namespace OMA.P293498

/-- The matrix T = [[1,1],[0,1]] in SL(2,Z). -/
def T : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- T has no square root in SL(2,Z). -/
theorem no_sqrt (h : Matrix.SpecialLinearGroup (Fin 2) ℤ) : h ^ 2 ≠ T := by
  intro hh
  have hdet : (h : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := h.2
  have hm : (h : Matrix (Fin 2) (Fin 2) ℤ) * (h : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
    have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℤ => (x : Matrix (Fin 2) (Fin 2) ℤ)) hh
    simpa [pow_two, T] using this
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun hm 0) 0
  have e01 := congrFun (congrFun hm 0) 1
  have e10 := congrFun (congrFun hm 1) 0
  have e11 := congrFun (congrFun hm 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  set a := (h : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set b := (h : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set c := (h : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set d := (h : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  -- b * (a + d) = 1, so a + d = 1 or a + d = -1
  have hb : b * (a + d) = 1 := by linarith
  have ht : a + d = 1 ∨ a + d = -1 := Int.eq_one_or_neg_one_of_mul_eq_one' hb |>.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  -- trace relation: (a + d) * h = h ^ 2 + I = [[2,1],[0,2]]
  have hc : c * (a + d) = 0 := by linarith
  have hc0 : c = 0 := by
    rcases ht with ht | ht <;> rw [ht] at hc <;> linarith
  subst_vars
  rcases ht with ht | ht <;> nlinarith

end OMA.P293498

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293498.main) := by
  intro H
  obtain ⟨h, hh⟩ := H OMA.P293498.T 2 (by norm_num)
  exact OMA.P293498.no_sqrt h hh
