import OMAReductions.R_OeisA108569_conjecture_R2_H1_R1

theorem OMA.solution : OMA.R_OeisA108569_conjecture_R2_H1_R1.H1 := by
  rintro p hp ⟨k, rfl⟩ hc he
  have := hp.two_le
  rw [Nat.totient_prime hp, Nat.add_sub_cancel] at he hc
  have key := Nat.totient_mul_prod_primeFactors (2*k+1+2*k)
  rw [← he] at key
  have h3 : ∀ q ∈ (2*k+1+2*k).primeFactors, ∃ a, q = a + 3 := fun q hq => ⟨q - 3, by
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    rcases (by omega : q = 2 ∨ 3 ≤ q) with rfl | h <;> have := Nat.dvd_of_mem_primeFactors hq <;> omega⟩
  interval_cases h : (2*k+1+2*k).primeFactors.card
  · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h
    omega
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h
    obtain ⟨a, rfl⟩ := h3 q (by simp [hq])
    simp [hq] at key
    nlinarith
  · obtain ⟨q, r, hqr, hq⟩ := Finset.card_eq_two.1 h
    obtain ⟨a, rfl⟩ := h3 q (by simp [hq])
    obtain ⟨b, rfl⟩ := h3 r (by simp [hq])
    simp [hq, Finset.prod_pair hqr] at key
    nlinarith [Nat.zero_le (k*a*b), Nat.le_mul_of_pos_right k (by omega : 0 < a+b)]
