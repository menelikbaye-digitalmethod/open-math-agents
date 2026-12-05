import OMAStatements.S_mo_336379
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336379.main) := by
  intro h
  let R : Fin 4 → Fin 4 → Prop := fun i j =>
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨
    (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)
  have hacyclic : ∀ i j, R i j → i.val < j.val := by
    intro i j hij
    dsimp [R] at hij
    rcases hij with h | h | h | h
    · omega
    · omega
    · omega
    · omega
  have hcycle :
      OMA.S_mo_336379.underlying R 0 1 ∧
      OMA.S_mo_336379.underlying R 1 3 ∧
      OMA.S_mo_336379.underlying R 3 2 ∧
      OMA.S_mo_336379.underlying R 2 0 := by
    dsimp [OMA.S_mo_336379.underlying, R]
    norm_num
  exact (h R hacyclic) hcycle
