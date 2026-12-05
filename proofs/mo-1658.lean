import OMAStatements.S_mo_1658
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_1658.main) := by
  intro H
  have hf : OMA.S_mo_1658.IsSignomial (fun _ => 0) :=
    ⟨fun _ => 0, fun _ => 0, fun _ => le_refl _, fun x _ => by simpa using hasSum_zero⟩
  have hg : OMA.S_mo_1658.IsSignomial (fun _ => -1) :=
    ⟨fun n => if n = 0 then -1 else 0, fun _ => 0, fun _ => le_refl _, fun x _ => by
      simpa using hasSum_ite_eq (0:ℕ) (-1:ℝ)⟩
  obtain ⟨h, _, hh⟩ := H _ _ hf hg
  have := (hh 1 one_pos).1
  norm_num at this
