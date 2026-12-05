import OMAStatements.S_mo_69690

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_69690.main) := by
  intro h
  have := h (Fin 2) (Fin 2) (Fin 2) .count ![![![3/10, 2/5], ![3/10, 0]], ![![1/2, 0], ![0, 1/2]]]
    ⟨fun a b c => by fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num,
      fun _ _ => .of_finite, fun a => by fin_cases a <;> norm_num [Fin.sum_univ_two]⟩
    0 0 0 1 ⟨fun a => by fin_cases a <;> norm_num, fun a => by fin_cases a <;> norm_num⟩
  norm_num [OMA.S_mo_69690.likelihood, Fin.sum_univ_two] at this
