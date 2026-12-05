import OMAStatements.S_mo_280515

theorem OMA.solution : type_of% @OMA.S_mo_280515.main := by
  intro n
  have h : n ^ 3 % 6 = n % 6 := by
    rw [show n ^ 3 % 6 = (n % 6) ^ 3 % 6 from ((Int.mod_modEq n 6).pow 3).symm]
    have := Int.emod_nonneg n (by decide : (6 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 6)
    interval_cases n % 6 <;> decide
  let m := (n ^ 3 - n) / 6
  refine ⟨![n, -(m + 1), -(m - 1), m, m, 0, 0, 0, 0], ?_⟩
  simp [Fin.sum_univ_succ]
  ring_nf
  dsimp [m]
  omega
