import OMAStatements.S_oeis_a316676

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a316676

theorem OMA.solution : type_of% @OMA.S_oeis_a316676.main := by
  rintro d h ⟨t, o⟩
  have g : ∀ s j b, d.Prime → 3 ≤ s → 2 < j → 0 < b → j * (2 + (s - 2) * b) = d * 2 → False := by
    intro s j b p x y z e
    have := Nat.mul_le_mul_left j (Nat.add_lt_add_left (Nat.mul_pos (by omega : 0 < s - 2) z) 2)
    have := Nat.mul_le_mul_right (2 + (s - 2) * b) y
    obtain a | a := p.dvd_mul.1 ⟨2, e⟩ <;> have := Nat.le_of_dvd (by omega) a <;> omega
  have i : ∀ s k, k * (2 + (s - 2) * (k - 1)) = polygonal s k * 2 := fun s k => by
    unfold polygonal
    linear_combination (s - 2) * (Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)).symm
  refine ⟨Not.imp_symm fun p => ?_, ?_⟩
  · by_cases a : 3 ∣ d
    · exact .inr (.inl ⟨(t + 5) / 3, 4, by omega, le_rfl, by simp [polygonal]; omega⟩)
    by_cases b : 5 ∣ d
    · exact .inl ⟨(t + 8) / 5, 5, by omega, le_rfl, by simp [polygonal]; omega⟩
    have f : ∀ m, m ∣ d → m ≠ 1 → ∃ s k, 3 ≤ s ∧ (k = 3 ∨ k = 4) ∧ m = polygonal s k + 1 := by
      intro m w _
      have := mt (dvd_trans · w) a
      have := mt (dvd_trans · w) b
      have := mt (dvd_trans · w) (by omega : ¬2 ∣ d)
      obtain c | c : m % 6 = 1 ∨ m % 6 = 5 := by omega
      · exact ⟨(m + 2) / 3, 3, by omega, .inl rfl, by simp [polygonal]; omega⟩
      · exact ⟨(m + 7) / 6, 4, by omega, .inr rfl, by simp [polygonal]; omega⟩
    obtain ⟨u, ⟨v, rfl⟩, _, l⟩ := Nat.exists_dvd_of_not_prime2 (by omega) p
    obtain ⟨s, k, x, y, rfl⟩ := f u ⟨v, rfl⟩ (by omega)
    obtain ⟨r, q, z, w, rfl⟩ := f v ⟨_, mul_comm ..⟩ (by rintro rfl; omega)
    exact .inr (.inr ⟨s, r, k, q, x, z, y, w, rfl⟩)
  · rintro p (⟨s, k, x, y, rfl⟩ | ⟨s, k, x, y, rfl⟩ | ⟨s, r, k, q, -, -, y, z, rfl⟩)
    · exact g s k (k - 1) p x (by omega) (by omega) (i s k)
    · exact g s (k - 1) k p x (by omega) (by omega)
        (by linear_combination i s k + 2 * (by omega : polygonal s k + (k - 1) = polygonal s k - 1 + k))
    · refine Nat.not_prime_mul ?_ ?_ p <;> unfold polygonal <;> omega
