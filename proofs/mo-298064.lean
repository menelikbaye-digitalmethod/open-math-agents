import OMAStatements.S_mo_298064

open OMA.S_mo_298064 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298064.main) := fun h => by
  have hle := h (ZMod 2) 1 1 1 one_ne_zero
  have : Finite (traceRankFamily (ZMod 2) 1 1 1) := by unfold traceRankFamily; infer_instance
  have : Nonempty (traceRankFamily (ZMod 2) 1 1 1) := ⟨⟨1, Matrix.isSymm_one, by simp, by simp⟩⟩
  have e : IsEmpty (traceRankFamily (ZMod 2) 1 1 0) := ⟨fun ⟨M, _, hr, ht⟩ => by
    have e : M = 0 := by ext i j; fin_cases i; fin_cases j; simpa [Matrix.trace] using ht
    simp [e] at hr⟩
  have := Nat.card_pos (α := traceRankFamily (ZMod 2) 1 1 1)
  rw [Nat.card_eq_zero.2 (Or.inl e)] at hle; omega
