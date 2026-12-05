import OMAReductions.R_BusyBeaver_BB_3_R1

/-! The three-state champion has a live configuration at time 21 and none at 22. -/
-- Credit: @steveDOTdigital

open Turing Turing.BusyBeaver BusyBeaver

theorem OMA.solution : OMA.R_BusyBeaver_BB_3_R1.H1 := by
  let M : Machine (Fin 2) (Fin 3) := fun q s => match q.val, s.val with
    | 0, 0 => some (some 1, ⟨1, .right⟩)
    | 0, _ => some (none, ⟨1, .right⟩)
    | 1, 0 => some (some 1, ⟨1, .left⟩)
    | 1, _ => some (some 2, ⟨0, .right⟩)
    | _, 0 => some (some 2, ⟨1, .left⟩)
    | _, _ => some (some 0, ⟨1, .left⟩)
  have h := Machine.haltingNumber_def M 21 (Option.isSome_iff_exists.mp (by rfl)) rfl
  exact ⟨⟨Fin 2, Fin 3, inferInstance, by simp, inferInstance,
    inferInstance, by simp, inferInstance, M,
    (Machine.isHalting_iff_exists_haltsAt M).2 ⟨21, rfl⟩⟩, h⟩
