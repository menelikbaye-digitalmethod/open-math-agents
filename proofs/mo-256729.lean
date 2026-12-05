import OMAStatements.S_mo_256729

open Finset

-- Clamp each coordinate at the sum of b: a column with a nonzero entry already has x j at most that sum.
theorem OMA.solution : type_of% @OMA.S_mo_256729.main := fun m n A b => by
  rw [OMA.S_mo_256729.hasSolution, decide_eq_true_eq, iff_comm, and_self]
  refine ⟨fun ⟨x, h⟩ => ⟨_, h⟩, fun ⟨x, h⟩ => ⟨fun j => Fin.clamp (x j) _, fun i => (sum_congr rfl fun j _ => ?_).trans (h i)⟩⟩
  obtain g | g := (A i j).eq_zero_or_pos <;> simp [g]
  rw [min_eq_left ((Nat.le_mul_of_pos_left _ g).trans ((h i ▸ single_le_sum (by simp) (mem_univ j)).trans (single_le_sum (by simp) (mem_univ i))))]
