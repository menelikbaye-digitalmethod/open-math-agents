import OMAStatements.S_oeis_a101902

theorem OMA.solution : type_of% @OMA.S_oeis_a101902.main := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hn : n < 94
  · rw [show (∃ a b c d e : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ a * b + b * c + c * d + d * e + e * a = n) ↔
        ∃ a < 5, 1 ≤ a ∧ ∃ b < 6, a ≤ b ∧ ∃ c < 7, b ≤ c ∧ ∃ d < 10, c ≤ d ∧
          a * b + b * c + c * d + d * (d + a) ≤ n ∧ d + a ∣ n - (a * b + b * c + c * d) from
      ⟨fun ⟨a, b, c, d, e, h1, h2, h3, h4, h5, h⟩ => ⟨a, by nlinarith, h1, b, by nlinarith, h2, c, by nlinarith, h3,
        d, by nlinarith, h4, by nlinarith, Dvd.intro e (Nat.sub_eq_of_eq_add (by linarith)).symm⟩,
       fun ⟨a, _, h1, b, _, h2, c, _, h3, d, _, h4, h5, e, he⟩ => ⟨a, b, c, d, e, h1, h2, h3, h4, by
        have := Nat.sub_add_cancel (le_trans (Nat.le_add_right _ _) h5); nlinarith, by
        have := Nat.sub_add_cancel (le_trans (Nat.le_add_right _ _) h5); nlinarith⟩⟩]
    revert n; decide
  constructor
  · rintro ⟨-, h⟩; refine absurd ?_ h
    rcases (by omega : n % 2 = 1 ∨ n % 4 = 0 ∨ n % 8 = 2 ∨ n % 8 = 6) with h | h | h | h
    · exact ⟨1, 1, 1, 1, (n - 3) / 2, by omega⟩
    · exact ⟨1, 2, 2, 3, (n - 12) / 4, by omega⟩
    · exact ⟨2, 3, 4, 6, (n - 42) / 8, by omega⟩
    · exact ⟨1, 2, 4, 7, (n - 38) / 8, by omega⟩
  · omega
