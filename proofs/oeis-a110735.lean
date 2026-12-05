import OMAStatements.S_oeis_a110735
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a110735.main) := fun h => by
  obtain ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩, hl, hb, -, x, hd⟩ := h 101 (by decide) <;> simp [OMA.S_oeis_a110735.insertDigits, Nat.ofDigits] at * <;> by_cases x ≤ 990 + b + 99 * c + 9901 * d <;> omega
