import OMAStatements.S_mo_264269
import Mathlib

open Matrix OMA.S_mo_264269

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264269.main) := by
  intro h
  let J : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := fun x => ![-x 1, x 0, -x 3, x 2, x 5, -x 4, -x 7, x 6]
      map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by funext i; fin_cases i <;> simp }
  rcases h J
    (fun x y => by simp [J, dotProduct, Fin.sum_univ_eight]; ring)
    ⟨0, fun x => by simp [J, dotProduct, Fin.sum_univ_eight]; ring⟩ with ⟨u, _, hu | hu⟩
  on_goal 1 => have a2 := congrFun (hu (Pi.single 2 1)) 3
  on_goal 2 => have a2 := congrFun (hu (Pi.single 4 1)) 5
  all_goals
    have a1 := congrFun (hu (Pi.single 0 1)) 1
    simp [J, omul, ofPair, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at a1 a2
    simp [toPair] at a1 a2
    linarith
