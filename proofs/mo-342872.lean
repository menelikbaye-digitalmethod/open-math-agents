import OMAStatements.S_mo_342872
import Mathlib

-- Disproof: the quiver with four arrows from vertex 0 to vertex 1 and five from 1 to 2. Its
-- Cartan matrix has entry sum 12 (the dimension) and its inverse has entry sum 14.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_342872
open OMA.S_mo_342872

/-- The quiver with four arrows from vertex 0 to vertex 1 and five from vertex 1 to vertex 2. -/
def M0 : Matrix (Fin 3) (Fin 3) ℕ := !![0, 4, 0; 0, 0, 5; 0, 0, 0]

/-- The inverse of its Cartan matrix. -/
def B0 : Matrix (Fin 3) (Fin 3) ℚ := !![1, -4, 20; 0, 1, -5; 0, 0, 1]

lemma acyclic : ∀ i j : Fin 3, j ≤ i → M0 i j = 0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

lemma mul_B0 : cartan 3 M0 * B0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartan, M0, B0, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  norm_num

lemma inv_eq : (cartan 3 M0)⁻¹ = B0 := Matrix.inv_eq_right_inv mul_B0

theorem solution : ¬ (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℕ), (∀ i j, j ≤ i → M i j = 0) →
    ∑ i, ∑ j, (cartan n M)⁻¹ i j ≤ ∑ i, ∑ j, cartan n M i j) := by
  intro h
  have h3 := h 3 M0 acyclic
  rw [inv_eq] at h3
  simp [cartan, M0, B0, Fin.sum_univ_three, Matrix.one_apply] at h3
  norm_num at h3

end OMA.P_mo_342872

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342872.main) := OMA.P_mo_342872.solution
