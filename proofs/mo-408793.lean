import OMAStatements.S_mo_408793

theorem OMA.solution : type_of% @OMA.S_mo_408793.main := by
  intro p q hp hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : {x : ℝ | 0 ≤ x ∧ 0 ≤ (p : ℝ) - (q : ℝ) * x} =
      Set.Icc 0 ((p : ℝ) / q) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, (le_div_iff₀ hq').2 (by linarith)⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, by have := (le_div_iff₀ hq').1 h; linarith⟩
  rw [hs, Real.volume_Icc]
  simp