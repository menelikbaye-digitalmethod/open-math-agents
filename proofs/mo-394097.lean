import OMAStatements.S_mo_394097
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_394097.main := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  ext w
  change (∀ x : Fin 8 → ZMod 2, w ⬝ᵥ x = x ⬝ᵥ ((CartanMatrix.E₈.map (fun a : ℤ => (a : ZMod 2))) *ᵥ x)) ↔ w = 0
  constructor
  · intro h
    funext i
    specialize h (Pi.single i 1)
    rw [dotProduct_single_one, Matrix.mulVec_single_one, single_one_dotProduct] at h
    have hd : ∀ j : Fin 8, CartanMatrix.E₈ j j = 2 := by decide
    simpa [Matrix.col_apply, hd, htwo] using h
  · rintro rfl x
    simp only [zero_dotProduct]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, CartanMatrix.E₈]
    ring_nf
    simp only [htwo, mul_zero, add_zero]
