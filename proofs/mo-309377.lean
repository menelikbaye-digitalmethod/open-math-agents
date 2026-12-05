import OMAStatements.S_mo_309377
import Mathlib

open OMA.S_mo_309377 in
theorem OMA.solution : type_of% @OMA.S_mo_309377.main := by
  intro K hK ⟨D, _, h⟩
  let x : V := ![1,0]
  let y : V := ![0,1]
  have h₁ := h x y
  have h₂ := h (x+x) y
  rw [map_add, LinearMap.add_apply, h₁] at h₂
  norm_num [Matrix.det_fin_two, surfaceCurvature, x, y, Pi.add_apply] at h₂
  apply hK
  nlinarith [sq_nonneg K]
