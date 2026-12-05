import OMAStatements.S_oeis_a285354

open OMA.S_oeis_a285354

private theorem zeroPositions :
    A285346 0 = 3 ∧ A285346 1 = 3 ∧ A285346 2 = 4 ∧
      A285346 3 = 7 ∧ A285346 4 = 8 := by
  let P (i : ℕ) := 1 ≤ i ∧ A285345 i = 0
  have h (j k : ℕ) (hj : P j) (hc : Nat.count P j = k) : Nat.nth P k = j :=
    hc ▸ Nat.nth_count hj
  have h3 := h 3 0 ⟨by decide, rfl⟩ (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have h4 := h 4 1 ⟨by decide, rfl⟩ (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have h7 := h 7 2 ⟨by decide, rfl⟩ (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  have h8 := h 8 3 ⟨by decide, rfl⟩ (by rw [Nat.count_eq_card_filter_range]; decide +kernel)
  exact ⟨h3, h3, h4, h7, h8⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285354.main) := by
  intro h
  obtain ⟨h0, h1, h2, h3, h4⟩ := zeroPositions
  let P (i : ℕ) := 1 ≤ i ∧ A285351 i = 1
  have hp : P 4 := by norm_num [P, A285351, h4]
  have hc : Nat.count P 4 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    have hf : (Finset.range 4).filter P = {2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hP⟩
        interval_cases i <;> norm_num [P, A285351, h0, h1, h2, h3] at hP <;> omega
      · rintro rfl
        norm_num [P, A285351, h2]
    rw [hf, Finset.card_singleton]
  have hv := Nat.nth_count hp
  rw [hc] at hv
  have ha : a 2 = 4 := hv
  have H := h 2 (by decide)
  rw [ha] at H
  norm_num [Set.mem_insert_iff, Set.mem_singleton_iff] at H