import OMAStatements.S_mo_54588
import Mathlib

open scoped BigOperators
open Polynomial

namespace Mo54588Proof

theorem main :
    ¬ (∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
      (∃! i, P i i = 1) →
      ∃ bound : ℝ, bound < 1 ∧
        ∀ z ∈ ((P.map Complex.ofReal).charpoly.roots).erase 1, ‖z‖ ≤ bound) := by
  intro h
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  have hnonneg (i j : Fin 3) : 0 ≤ P i j := by
    fin_cases i <;> fin_cases j <;> norm_num [P]
  have hsum (i : Fin 3) : ∑ j, P i j = 1 := by
    fin_cases i <;> norm_num [P, Fin.sum_univ_three] <;> rfl
  have habsorb : ∃! i, P i i = 1 := by
    refine ⟨0, by norm_num [P], ?_⟩
    intro i hi
    fin_cases i
    · rfl
    · exact False.elim (by norm_num [P] at hi)
    · exact False.elim (by norm_num [P] at hi)
  have hpoly : (P.map Complex.ofReal).charpoly =
      (X - C (1 : ℂ)) * ((X - C 1) * (X - C (-1))) := by
    simp [P, Matrix.charpoly, Matrix.det_fin_three]
    ring
  have hroots : (P.map Complex.ofReal).charpoly.roots =
      ({1} : Multiset ℂ) + ({1} + {-1}) := by
    rw [hpoly, roots_mul, roots_mul]
    · simp only [roots_X_sub_C]
    all_goals exact mul_ne_zero (X_sub_C_ne_zero _) (by
      first | exact X_sub_C_ne_zero _ | exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
  obtain ⟨r, hr, hbound⟩ := h 3 P hnonneg hsum habsorb
  have hmem : (1 : ℂ) ∈ ((P.map Complex.ofReal).charpoly.roots).erase 1 := by
    rw [hroots, Multiset.singleton_add, Multiset.erase_cons_head]
    simp
  have := hbound 1 hmem
  rw [norm_one] at this
  exact (not_lt_of_ge this) hr

end Mo54588Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54588.main) := Mo54588Proof.main
