import OMAStatements.S_mo_275035
import Mathlib

open OMA.S_mo_275035

private lemma lhs_eq (i j k l p q : Fin 2) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      leviCivita a b c * pauli a i j * pauli b k l * pauli c p q =
    pauli 0 i j * pauli 1 k l * pauli 2 p q +
    pauli 1 i j * pauli 2 k l * pauli 0 p q +
    pauli 2 i j * pauli 0 k l * pauli 1 p q -
    pauli 0 i j * pauli 2 k l * pauli 1 p q -
    pauli 2 i j * pauli 1 k l * pauli 0 p q -
    pauli 1 i j * pauli 0 k l * pauli 2 p q := by
  simp only [Fin.sum_univ_three, leviCivita]
  simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_275035.main := by
  intro i j k l p q
  rw [lhs_eq]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases p <;> fin_cases q <;>
    simp [pauli, kronecker] <;> ring
