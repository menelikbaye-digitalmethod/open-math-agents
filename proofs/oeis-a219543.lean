import OMAStatements.S_oeis_a219543

open Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a219543.main := by
  have H : ∀ n, (bernoulli n).den % 9 = 3 → (bernoulli n).den % 4 = 2 := by
    intro n hn
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hn
      obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
      rw [← add_sum_erase _ _ (show 2 ∈ (range (2 * k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * k by simp [hk, Nat.prime_two])] at hz
      set r := ∑ p ∈ ((range (2 * k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * k).erase 2, (1 : ℚ) / p
      have ho : ¬ 2 ∣ r.den := fun h => by
        obtain ⟨p, hp, hpd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).1 (h.trans (Rat.den_sum_dvd_prod_den _ _))
        simp at hp
        rw [show ((1 : ℚ) / p).den = p by simp [hp.2.2.1.ne_zero]] at hpd
        exact hp.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2.2.1).1 hpd).symm
      have h1 := Rat.add_den_dvd (1 / 2) r
      have h2 := Rat.sub_den_dvd (1 / 2 + r) r
      rw [add_sub_cancel_right] at h2
      rw [show bernoulli (2 * k) = z - (1 / 2 + r) by linarith, Rat.intCast_sub_den]
      simp only [one_div, Rat.inv_ofNat_den] at h1 h2 ⊢
      have := (Nat.prime_two.dvd_mul.1 h2).resolve_right ho
      have : ¬ 4 ∣ (2⁻¹ + r).den := fun h => ho (by obtain ⟨m, hm⟩ := h.trans h1; exact ⟨m, by omega⟩)
      omega
    · rcases k with _ | k
      · simp [bernoulli_one, neg_div] at hn
      rw [bernoulli_eq_zero_of_odd ⟨k + 1, rfl⟩ (by omega)] at hn
      simp at hn
  intro i j hi hj
  exact Nat.modEq_iff_dvd.mp (Nat.mod_lcm ((H i hi).trans (H j hj).symm) (hi.trans hj.symm))
