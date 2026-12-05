import OMAStatements.S_oeis_a164012

namespace OMA.P_oeis_a164012

open OMA.S_oeis_a164012 Finset

lemma L2 (k r : ℕ) (hk : 36 < k) (hr : r ≤ 11) : lowerDiv (k * (k + r)) = k := by
  unfold lowerDiv
  refine le_antisymm (Finset.sup_le fun d hd => ?_) (le_sup (f := id) (by simp; exact ⟨by omega, by nlinarith⟩))
  simp at hd
  by_contra hlt
  obtain ⟨s, rfl⟩ : ∃ s, d = k + s := ⟨d - k, by simp at hlt; omega⟩
  simp at hlt
  have h2 : 2 * s < r := by by_contra! hc; nlinarith [Nat.mul_le_mul_left k hc, hd.2, Nat.pos_of_ne_zero hlt]
  obtain ⟨t, rfl⟩ : ∃ t, r = s + t := ⟨r - s, by omega⟩
  have := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) ((Nat.dvd_add_right hd.1.1).1 (show k + s ∣ k * (k + (s + t)) + s * t from ⟨k + t, by ring⟩))
  nlinarith

lemma solve : ∀ n : ℕ, 36 < n → a n = n * (n + 11) := by
  intro n hn
  rw [a, if_neg (by omega), T]
  have hc : Nat.count (fun j => lowerDiv j = n) (n * (n + 11)) = 11 := by
    rw [Nat.count_eq_card_filter_range, show (range (n * (n + 11))).filter (fun j => lowerDiv j = n) = (range 11).image (fun r => n * (n + r)) by
      ext j
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hj, hl⟩
        have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp [lowerDiv] at hl; omega)
        obtain ⟨d, hd, h⟩ := exists_mem_eq_sup ((Nat.divisors j).filter fun d => d * d ≤ j) ⟨1, by simp; omega⟩ id
        rw [lowerDiv, h, id] at hl
        rw [hl] at hd
        simp at hd
        obtain ⟨m, rfl⟩ := hd.1.1
        have := Nat.le_of_mul_le_mul_left hd.2 (by omega)
        have := Nat.lt_of_mul_lt_mul_left hj
        exact ⟨m - n, by omega, by rw [show n + (m - n) = m by omega]⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) (by omega), L2 n r hn (by omega)⟩,
      card_image_of_injective _ fun x y h => by simpa using Nat.eq_of_mul_eq_mul_left (by omega) h]
    simp
  simpa [hc] using Nat.nth_count (p := (lowerDiv · = n)) (L2 n 11 hn le_rfl)

end OMA.P_oeis_a164012

theorem OMA.solution : type_of% @OMA.S_oeis_a164012.main := OMA.P_oeis_a164012.solve
