import OMAStatements.S_oeis_a308355

open OMA.S_oeis_a308355 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308355.main) := by
  intro h
  obtain ⟨m, hm⟩ := h 1 (by decide)
  suffices ∀ l : List ℕ, common [1] l ≠ 2 from this _ (hm m (Nat.le_refl m))
  intro l
  cases l <;> simp [common]
  split <;> decide
