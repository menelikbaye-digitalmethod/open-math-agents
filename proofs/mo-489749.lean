import OMAStatements.S_mo_489749
import Mathlib

open OMA.S_mo_489749
open scoped Quaternion

theorem OMA.solution : type_of% @OMA.S_mo_489749.main := by
  intro n hn h
  let k : Fin n := ⟨0, hn⟩
  let u : Fin n → ℍ := fun i => if i = k then 1 else 0
  have hu : u ≠ 0 := by
    intro he
    have hk := congrFun he k
    simp [u] at hk
  have hq : radiusSq (0 : Fin n → ℍ) < 1 := by simp [radiusSq]
  have hs : (∑ j, u j * star (u j)) = (1 : ℍ) := by
    have he (j : Fin n) : u j * star (u j) = if j = k then 1 else 0 := by
      by_cases hje : j = k <;> simp [u, hje]
    simp [he]
  have hp := h 0 hq u hu
  norm_num [g, radiusSq, hs] at hp
