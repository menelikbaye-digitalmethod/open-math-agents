import OMAStatements.S_mo_306159

-- Proof against a statement another account has sent (pull request 119453); not merged yet.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306159.main) := by
  intro h
  have hX : Function.Injective (fun i : Fin 3 => ((i : ℕ) : ℝ) - 1) := by
    intro a b hab
    apply Fin.ext
    have h2 : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by simpa using hab
    exact_mod_cast h2
  obtain ⟨A, B, hAB⟩ := h (Fin 3) (fun _ => 1 / 3) (fun _ => by norm_num)
    (by simp)
    (fun i : Fin 3 => ((i : ℕ) : ℝ) - 1) (fun _ => 0) ![1, -2, 1] hX
    (by simp [Fin.sum_univ_three]; norm_num)
    (by simp)
    (by simp [Fin.sum_univ_three]; norm_num)
  have := hAB 1
  simp at this
