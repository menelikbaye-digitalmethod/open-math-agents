import OMAStatements.S_mo_233336
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233336.main) := by
  intro h
  obtain ⟨b, hb⟩ := h 2 2 1 (by norm_num) (by norm_num) 1 (fun _ => 1)
  have : b + 1 ≤ b := hb ![1, b + 1] (by simp [Fin.forall_fin_two])
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all)
    (by simp)
    (by simp [Fin.sum_univ_two]; positivity)
    (by simp [Fin.sum_univ_two, ← le_sub_iff_add_le']; norm_num; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 b))
  omega
