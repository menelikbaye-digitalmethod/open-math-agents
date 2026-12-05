import OMAStatements.S_mo_101522

open Finset OMA.S_mo_101522

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101522.main) := by
  intro h
  let F : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else -1
  have hd : Feasible F (fun _ => 0) (fun _ _ => true) := by
    intro j
    fin_cases j <;> norm_num [F, bitValue, Fin.sum_univ_two]
  obtain ⟨π, X, ⟨_, hg⟩, hr⟩ := h 2 2 (fun _ _ => 1) F (fun _ => 0) ⟨_, hd⟩
  have hu := hg _ hd
  have hf := (hr 0).1 (π 0)
  simp [F] at hf
  generalize π 0 = i at hf
  fin_cases i <;> cases h00 : X 0 0 <;> cases h01 : X 0 1 <;>
    cases h10 : X 1 0 <;> cases h11 : X 1 1 <;> revert hu hf <;>
    norm_num [assignmentValue, rowValue, bitValue, Fin.sum_univ_two, h00, h01, h10, h11]
