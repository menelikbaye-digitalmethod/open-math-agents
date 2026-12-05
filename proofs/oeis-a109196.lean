import OMAStatements.S_oeis_a109196
import Mathlib
namespace OMA.S_oeis_a109196
theorem hc2 : hyperC 2 = 4/3 := by
  simp [hyperC, Finset.sum_range_succ, poch, Nat.factorial]
  norm_num
theorem b2 : b025565 2 = 2 := by rfl
end OMA.S_oeis_a109196

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a109196.main) := by
  intro h
  have := (h 2 le_rfl).2.2
  rw [OMA.S_oeis_a109196.hc2, OMA.S_oeis_a109196.b2] at this
  norm_num at this
