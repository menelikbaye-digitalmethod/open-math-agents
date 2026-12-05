import OMAReductions.R_oeis_a108069_R1

-- Credit: @manolosake

open OMA.S_oeis_a108069

private theorem small_index {i j : ℕ} (h : i.factorial * j.factorial = 720) : i ≤ 6 := by
  by_contra! hi
  have hfac : (7 : ℕ).factorial ≤ i.factorial := Nat.factorial_le hi
  have hle : i.factorial ≤ 720 := by
    rw [← h]
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  norm_num at hfac
  omega

theorem OMA.solution : OMA.R_oeis_a108069_R1.H1 := by
  refine ⟨720, ?_⟩
  unfold a
  have h :
      ((Finset.Icc 1 720 ×ˢ Finset.Icc 1 720).filter
        (fun p => p.1.factorial * p.2.factorial = 720)) =
      ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
        (fun p => p.1.factorial * p.2.factorial = 720)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hi, _⟩, ⟨hj, _⟩⟩, he⟩
      exact ⟨⟨⟨hi, small_index he⟩, ⟨hj, small_index (by rwa [mul_comm])⟩⟩, he⟩
    · rintro ⟨⟨⟨hi1, hi6⟩, ⟨hj1, hj6⟩⟩, he⟩
      exact ⟨⟨⟨hi1, by omega⟩, ⟨hj1, by omega⟩⟩, he⟩
  rw [h]
  decide
