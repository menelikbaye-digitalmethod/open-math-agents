import OMAStatements.S_mo_506146
import Mathlib
open OMA.S_mo_506146
private def pts : Fin 3 → ℂ := ![1,-1,Complex.I]
private def val : Fin 3 → M 1 := ![1,1,-1]
private lemma pn (k : Fin 3) : ‖pts k‖ = 1 := by fin_cases k <;> simp [pts]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506146.main) := by
  intro h
  have inj : Function.Injective pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [pts, Complex.ext_iff] at *
  have vu (k : Fin 3) : val k ∈ Matrix.unitaryGroup (Fin 1) ℂ := by fin_cases k <;> simp [val, Matrix.mem_unitaryGroup_iff]
  obtain ⟨N,D,hu,hi⟩ := h 1 1 (by decide) pts inj pn val vu
  have he (k : Fin 3) : ev N (pts k) = val k * ev D (pts k) := by
    rw [← hi k, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hu _ (pn k)).1, Matrix.mul_one]
  have a := he 0
  have b := he 1
  simp [ev, Fin.sum_univ_two, pts, val] at a b
  have e0 : N 0 = D 0 := by
    ext i j
    have x := congrArg (fun A : M 1 => A i j) a
    have y := congrArg (fun A : M 1 => A i j) b
    simp only [Matrix.add_apply, Matrix.neg_apply] at x y
    linear_combination (x+y)/2
  have e1 : N 1 = D 1 := by rw [e0] at a; exact add_left_cancel a
  have eq : N = D := by funext k; fin_cases k <;> assumption
  have c := hi (2 : Fin 3)
  rw [eq, Matrix.mul_nonsing_inv _ (hu _ (pn 2)).1] at c
  change (1 : M 1) = -1 at c
  have bad := congrArg (fun A : M 1 => A 0 0) c
  norm_num at bad
