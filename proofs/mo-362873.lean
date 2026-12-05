import OMAStatements.S_mo_362873

theorem OMA.solution : type_of% @OMA.S_mo_362873.main := by
  refine fun n => ⟨?_, fun ⟨h3, h6⟩ => ?_⟩
  · rintro ⟨a, b, c, rfl⟩
    have e := ZMod.intCast_mod (a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c) 9
    have := (by decide +kernel : ∀ a b c : ZMod 9, a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ≠ 3 ∧
      a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ≠ 6) a b c
    push_cast at e this
    constructor <;> intro k <;> rw [k] at e
    exacts [this.1 (by simpa using e.symm), this.2 (by simpa using e.symm)]
  · rcases (by omega : n % 3 = 1 ∨ n % 3 = 2 ∨ n % 9 = 0) with h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
      exact ⟨k, k, k + 1, by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
      exact ⟨k, k + 1, k + 1, by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = 9 * k := ⟨n / 9, by omega⟩
      exact ⟨k - 1, k, k + 1, by ring⟩
