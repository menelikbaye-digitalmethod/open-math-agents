import OMAStatements.S_mo_332685
import Mathlib

open Polynomial OMA.S_mo_332685 in
theorem OMA.solution : type_of% @OMA.S_mo_332685.main := by
  let e : Biv ℚ := X + C (X - 1)
  let p : Biv ℚ := C X * X
  let g (i : Fin 2) : ℚ := i.val
  have hg : Function.Injective g := fun _ _ h => Fin.ext (Nat.cast_injective h)
  have he : e.natDegree = 1 := natDegree_X_add_C _
  have hp : p.natDegree = 1 := by simp [p, natDegree_mul]
  have se : degreeX e = 1 := by rw [degreeX, show swap e = e by simp [swap, e, map_sub]; ring]; exact he
  have sp : degreeX p = 1 := by rw [degreeX, show swap p = p by simp [swap, p]]; exact hp
  refine ⟨ℚ, inferInstance, 2, 2, g, g, e, p, by decide, by decide, hg, hg,
    fun h => by simp [h] at he, fun h => by simp [h] at hp, by omega, by omega, by omega,
    fun i => by fin_cases i <;> simp [atX, g, e, p],
    fun i => by fin_cases i <;> simp [atY, g, e, p], fun d => ?_⟩
  have := map_dvd ((evalRingHom (-1 : ℚ)).comp (mapRingHom (evalRingHom 2))) d
  norm_num [e, p] at this
