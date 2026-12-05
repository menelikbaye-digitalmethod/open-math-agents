import OMAStatements.S_mo_65135
import Mathlib
open OMA.S_mo_65135

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65135.main) := by
  intro h
  have he := h 3 2 2 (by decide) (by decide) (by decide) (by decide)
  have hx : ((1,0) : Tors 2) ∈ toric 2 := rfl
  rw [he] at hx
  have hy : ((0,1) : Tors 2) ∈ fixed 2 2 := by
    intro t
    have htwo : (2 : ZMod 2) = 0 := by decide
    simp [inertia, htwo]
  have hz := hx.2 (0,1) hy
  change (1 * 1 - 0 * 0 : ZMod 2) = 0 at hz
  norm_num at hz
