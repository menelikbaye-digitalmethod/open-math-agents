import OMAStatements.S_oeis_a261678

open OMA.S_oeis_a261678

private theorem pal_parity {n : ℕ} (h : pal n) : n = 0 ∨ n % 2 = 1 := by
  by_cases hn : n = 0
  · exact Or.inl hn
  have hd := Nat.getLast_digit_ne_zero 2 hn
  have bridge (l : List ℕ) (hl : l ≠ []) : l.head hl = l.head! := by
    simp [List.head!_eq_head?_getD, List.head?_eq_some_head hl]
  simp only [List.getLast_eq_head_reverse, List.Palindrome.reverse_eq h, bridge, Nat.head!_digits (by decide : 2 ≠ 1)] at hd
  exact Or.inr (by omega)

private theorem even_three {n : ℕ} (he : Even n) (ht : three n) : two n := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := ht
  obtain ⟨k, hk⟩ := he
  have hzero : a = 0 ∨ b = 0 ∨ c = 0 := by grind [→ pal_parity]
  rcases hzero with rfl | rfl | rfl
  · exact ⟨b, c, hb, hc, by simp⟩
  · exact ⟨a, c, ha, hc, by simp⟩
  · exact ⟨a, b, ha, hb, by simp⟩
theorem OMA.solution : type_of% @OMA.S_oeis_a261678.main := by
  have zero : pal 0 := by simp [pal, List.Palindrome.iff_reverse_eq]
  have one : pal 1 := by simp [pal, List.Palindrome.iff_reverse_eq]
  have subset : {n | Even n ∧ ¬ two n} ⊆ {n | ¬ three n} :=
    fun _ hn ht => hn.2 (even_three hn.1 ht)
  refine ⟨subset, fun h => subset.antisymm ?_, ?_⟩
  · intro n ht
    refine ⟨(Nat.even_or_odd n).resolve_right (fun ho => ht (h n ho)), ?_⟩
    rintro ⟨a, b, ha, hb, rfl⟩
    exact ht ⟨a, b, 0, ha, hb, zero, (add_zero _).symm⟩
  constructor
  · intro h n
    rcases n with _ | n
    · exact ⟨0, 0, 0, 0, zero, zero, zero, zero, rfl⟩
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
    · obtain ⟨a, b, c, ha, hb, hc, he⟩ := h (n+1) ⟨k, by omega⟩
      exact ⟨a, b, c, 0, ha, hb, hc, zero, by simpa using he⟩
    · obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := h n ho
      exact ⟨a, b, c, 1, ha, hb, hc, one, rfl⟩
  · intro h n ⟨k, hk⟩
    obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := h n
    have hzero : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by grind [→ pal_parity]
    rcases hzero with rfl | rfl | rfl | rfl
    · exact ⟨b, c, d, hb, hc, hd, by simp⟩
    · exact ⟨a, c, d, ha, hc, hd, by simp⟩
    · exact ⟨a, b, d, ha, hb, hd, by simp⟩
    · exact ⟨a, b, c, ha, hb, hc, by simp⟩