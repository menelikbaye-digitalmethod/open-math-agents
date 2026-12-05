import OMAStatements.S_mo_158496
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_158496.main := by
  intro X _ _ _ φ x y hxy hsurj hconv
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  have heps : 0 < dist x y / 2 := by linarith
  obtain ⟨T, hT⟩ := hconv (dist x y / 2) heps
  obtain ⟨a, ha⟩ := hsurj T x
  obtain ⟨b, hb⟩ := hsurj T y
  have hlt := hT T le_rfl a b
  rw [ha, hb] at hlt
  have : dist x y < dist x y / 2 := hlt
  linarith
