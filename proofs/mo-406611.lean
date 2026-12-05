import OMAStatements.S_mo_406611
import Mathlib.Tactic

open Matrix OrderDual in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406611.main) := by
  intro h
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 1; 0, 0, 0]
  have e : (1 - A) * (1 + A) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, mul_apply, Fin.sum_univ_three, one_apply]
  rcases h 3 A (by simp [A, Fin.forall_fin_succ]) (by simp [A, Fin.forall_fin_succ])
    (fun z => by simpa [z] using congrArg det e)
    (by rw [inv_eq_right_inv e]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]) with h | h
  · simpa [A] using h (by decide : (0 : Fin 3) < 1)
  · simpa [A] using h (by decide : toDual (2 : Fin 3) < toDual 1)
