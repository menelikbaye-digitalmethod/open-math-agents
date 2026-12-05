import OMAStatements.S_mo_464446

open OMA.S_mo_464446

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464446.main) := by
  intro h
  let g : ℝ → ℝ := fun t => t - 3 / 2
  obtain ⟨inv, hinv⟩ := h 2 1 g (by intro a ha b hb hab; dsimp [g] at hab; linarith)
  let x : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 else 0
  let y : Fin 2 → Fin 1 → ℝ := fun _ _ => 1 / 2
  have he : message g x = message g y := by
    funext i k
    fin_cases i <;> norm_num [message, g, x, y, Finset.univ_fin2]
  have eq := congrFun (congrFun (hinv.injective he) 0) 0
  norm_num [x, y] at eq
