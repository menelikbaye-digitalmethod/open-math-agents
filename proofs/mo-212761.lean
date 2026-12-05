import OMAStatements.S_mo_212761

open OMA.S_mo_212761

/-- With one edge and a constant community label, every pairing is internal. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212761.main) := by
  intro h
  let e : Fin 1 → Fin 2 × Fin 2 := fun _ => (0, 1)
  let c : Fin 2 → Fin 1 := fun _ => 0
  have eq := h 2 1 1 e c (by decide) (fun _ _ _ => Subsingleton.elim _ _) (by decide)
  have deg (v : Fin 2) : degree e v = 1 := by fin_cases v <;> decide
  norm_num [fraction, expected, proposed, c, deg, Fin.sum_univ_two, Fintype.card_perm] at eq
