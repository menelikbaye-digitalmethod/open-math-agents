import OMAStatements.S_oeis_a164011

open OMA.S_oeis_a164011 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a164011.main := by
  intro n hn
  rw [a, if_neg (by omega), T]
  have mem : ∀ j, lowerDiv j = n → n ∣ j ∧ n * n ≤ j := fun j h => by
    rcases j.eq_zero_or_pos with rfl | hj
    · simp [lowerDiv] at h; omega
    obtain ⟨d, hd, e⟩ := exists_mem_eq_sup ((Nat.divisors j).filter fun d => d * d ≤ j) ⟨1, by simp; omega⟩ id
    rw [← h, lowerDiv, e]; simp at hd; exact ⟨hd.1.1, hd.2⟩
  have key : ∀ r ≤ 10, lowerDiv (n * (n + r)) = n := fun r hr => by
    apply le_antisymm
    · refine Finset.sup_le fun d hd => ?_
      simp at hd
      obtain ⟨⟨hdvd, -⟩, hsq⟩ := hd
      by_contra hlt
      obtain ⟨s, rfl⟩ : ∃ s, d = n + s + 1 := ⟨d - n - 1, by simp at hlt; omega⟩
      have : 2 * s + 2 < r := by nlinarith
      obtain ⟨t, rfl⟩ : ∃ t, r = s + 1 + t := ⟨r - s - 1, by omega⟩
      have := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
        ((Nat.dvd_add_right hdvd).1 ⟨n + t, by ring⟩ : n + s + 1 ∣ (s + 1) * t)
      nlinarith
    · exact le_sup (f := id) (by simp; exact ⟨by omega, by nlinarith⟩)
  have sm : StrictMono fun r => n * (n + r) := fun a b h => by simp; nlinarith
  rw [← Nat.nth_comp_of_strictMono sm (fun k hk => ?_) fun hf => ?_, Nat.nth_of_forall fun r hr => key r (by omega)]
  · obtain ⟨⟨m, rfl⟩, h⟩ := mem k hk
    exact ⟨m - n, by simp [Nat.add_sub_cancel' (Nat.le_of_mul_le_mul_left h (by omega))]⟩
  · have := card_le_card (show (range 11).image (fun r => n * (n + r)) ⊆ hf.toFinset from fun x hx => by
      simp at hx ⊢; obtain ⟨r, hr, rfl⟩ := hx; exact key r (by omega))
    rw [card_image_of_injective _ sm.injective, card_range] at this; omega
