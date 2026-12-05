import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R3

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R3.H1 := by
  intro n a b h hab
  obtain ⟨-, ha, -, -, q, hq⟩ := (Arxiv.«1601.03081».isCrystalWithComponents_iff_sum_sq_dvd ..).1 h
  rcases lt_trichotomy q 4 with _ | rfl | h5
  · interval_cases q <;> (have : b ≤ 12 := by nlinarith) <;> interval_cases b <;> interval_cases a <;> simp_all
  · obtain ⟨_ | j, rfl | rfl | rfl | rfl⟩ : ∃ k, b = a + 4 * k ∨ b = a + 4 * k + 1 ∨ b = a + 4 * k + 2 ∨ b = a + 4 * k + 3 := ⟨(b - a) / 4, by omega⟩
    all_goals first | exact .inr (.inr (.inl ⟨j, by nlinarith, by nlinarith⟩)) | ring_nf at hq; omega
  by_cases h : 2 * q < a
  · exact .inr (.inr (.inr ⟨q, h5, h, by linarith⟩))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h5.le
  zify at *
  generalize hc : (d + 4 : ℤ) * (a + 1) - 2 * a - b = c
  have : (a + c) ^ 2 = (d + 4) * ((a + 1) * (c + 1)) := by linear_combination hq - (c - b) * hc
  have : 0 ≤ (a + 1) * (c + 1) := by nlinarith
  have : -1 ≤ c := by nlinarith
  have : c ≤ 6 := by nlinarith
  rcases le_or_gt a (d + 4) <;> interval_cases c <;> first | nlinarith | exact .inr (.inl ⟨d, by nlinarith, by nlinarith⟩)
