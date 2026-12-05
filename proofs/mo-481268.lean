import OMAStatements.S_mo_481268

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481268.main) := by
  rintro ⟨A, f, -, hu⟩
  have c {a b : ℤ} {t u : ℕ} (ha : a ∈ A) (hb : b ∈ A) (ht : f a ≤ t) (hv : f b ≤ u)
      (e : a + (t : ℤ) ^ 2 = b + (u : ℤ) ^ 2) : a = b := by
    obtain ⟨_, _, q⟩ := hu (a + (t : ℤ) ^ 2)
    exact congrArg Prod.fst ((q (a, t) ⟨ha, ht, rfl⟩).trans (q (b, u) ⟨hb, hv, e⟩).symm)
  have key {a b : ℤ} {s : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hs : f b ≤ s)
      (hz : b + (s : ℤ) ^ 2 ≤ a - 4 * f a - 4) : (a - b) % 4 = 2 := by
    have : 4 * (s : ℤ) ≤ s ^ 2 + 4 := by nlinarith [sq_nonneg ((s : ℤ) - 2)]
    have : 2 * (s : ℤ) ≤ s ^ 2 + 1 := by nlinarith [sq_nonneg ((s : ℤ) - 1)]
    rcases (by omega : (a - b) % 2 = 1 ∨ (a - b) % 4 = 0 ∨ (a - b) % 4 = 2) with h | h | h
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, a - b = 2 * k + 1 := ⟨((a - b) / 2).toNat, by omega⟩
      have := c hb ha (t := k + 1) (u := k) (by omega) (by omega) (by push_cast; linear_combination -hk)
      omega
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, a - b = 4 * k + 4 := ⟨((a - b) / 4 - 1).toNat, by omega⟩
      have := c hb ha (t := k + 2) (u := k) (by omega) (by omega) (by push_cast; linear_combination -hk)
      omega
    · exact h
  obtain ⟨⟨a, _⟩, ⟨ha, -⟩, -⟩ := hu 0
  obtain ⟨⟨b, s⟩, ⟨hb, hs, e⟩, -⟩ := hu (a - 4 * f a - 4)
  obtain ⟨⟨d, r⟩, ⟨hd, hr, e'⟩, -⟩ := hu (b - 4 * f b - 4)
  dsimp only at *
  have := key ha hb hs e.ge
  have := key hb hd hr e'.ge
  have := key ha hd hr (by have := sq_nonneg (s : ℤ); omega)
  omega
