import OMAStatements.S_mo_377385
import Mathlib

open Filter Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_377385.main := by
  intro E _ _ _ L c x
  let h : E ≃ₜ E := Homeomorph.pointReflection (V := E) x
  have hm : Filter.map h (𝓝 x) = 𝓝 x := by
    rw [h.map_nhds_eq]
    simp [h, Homeomorph.coe_pointReflection]
  unfold OMA.S_mo_377385.strongSlope
  conv_lhs => rw [← hm, ← limsup_comp]
  congr 1
  funext y
  simp only [Function.comp_apply, h, Homeomorph.coe_pointReflection, dist_left_pointReflection]
  congr 3
  change L x + c - (L ((x - y) + x) + c) = _
  rw [map_add, map_sub]
  ring
