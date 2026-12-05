import OMAStatements.S_oeis_a238938

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a238938.main) := by
  intro h
  have hw : 2 ^ 72 ∈ {m : ℕ | (∃ e : ℕ, m = 2 ^ e) ∧ 0 ∉ Nat.digits 10 m} :=
    ⟨⟨72, rfl⟩, by decide +kernel⟩
  rw [h] at hw
  exact (by decide +kernel : ¬ _) hw
