import OMAStatements.S_oeis_a078703

open Finset OMA.S_oeis_a078703

theorem OMA.solution : type_of% @OMA.S_oeis_a078703.main := by
  ext n
  simp only [lambert, a, PowerSeries.coeff_mk]
  have K : ∀ x k, 0 < x → x ^ 2 = n + k * (k + 1) →
      ∃ i, x = k + (i + 1) ∧ n = (i + 1) ^ 2 + k * (2 * i + 1) := fun x k h0 h => by
    obtain ⟨i, rfl⟩ : ∃ i, x = k + (i + 1) := ⟨x - k - 1, by have : k < x := (by nlinarith); omega⟩
    exact ⟨i, rfl, by nlinarith⟩
  have E : ∀ i, 2 * (i + 1) - 1 = 2 * i + 1 := by omega
  refine card_nbij' (fun p => p.1 - p.2) (fun j => (j + (n - j ^ 2) / (2 * j - 1), (n - j ^ 2) / (2 * j - 1)))
    ?_ ?_ ?_ ?_
  · rintro ⟨x, k⟩ h
    simp [squareWays, rows] at h ⊢
    obtain ⟨i, rfl, rfl⟩ := K x k (by omega) h.2
    simp [E]
    nlinarith
  · rintro j h
    simp [squareWays, rows] at h ⊢
    obtain ⟨⟨h1, -⟩, h3, c, hc⟩ := h
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [E] at hc ⊢
    obtain rfl : n = (i + 1) ^ 2 + (2 * i + 1) * c := by omega
    simp [Nat.mul_div_cancel_left _ (by omega : 0 < 2 * i + 1)]
    exact ⟨⟨⟨by omega, by nlinarith⟩, by nlinarith⟩, by ring⟩
  · rintro ⟨x, k⟩ h
    simp [squareWays] at h
    obtain ⟨i, rfl, rfl⟩ := K x k (by omega) h.2
    simp [E, Nat.mul_div_cancel _ (by omega : 0 < 2 * i + 1)]
    omega
  · exact fun j _ => by simp
