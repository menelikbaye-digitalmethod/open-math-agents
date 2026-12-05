import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R2

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R2.H4.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R2.H4.R2

/-! Put m = n - i. Since p divides m and i < p, n mod p^j = m mod p^j + i for j at least 1, because m mod p^j is a multiple of p below p^j. So every j counted for m is also counted for n, whose range is longer. -/

theorem OMA.p6_key (p m i j : ℕ) (hj : 1 ≤ j) (hip : i < p) (hd : p ∣ m) :
    (m + i) % p ^ j = m % p ^ j + i := by
  have hpj : p ∣ p ^ j := dvd_pow_self p (by omega)
  have hp : 0 < p := by omega
  have hpos : 0 < p ^ j := pow_pos hp j
  have h1 : p ∣ m % p ^ j := (Nat.dvd_mod_iff hpj).2 hd
  have hlt : m % p ^ j < p ^ j := Nat.mod_lt _ hpos
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := hpj
  have hab : a < b := by
    by_contra hc
    have : p * b ≤ p * a := Nat.mul_le_mul_left p (by omega)
    omega
  have hle : p * a + p ≤ p * b := by
    have : p * (a + 1) ≤ p * b := Nat.mul_le_mul_left p hab
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  have hip' : i < p ^ j := by omega
  have hsum : m % p ^ j + i < p ^ j := by omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt hip', Nat.mod_eq_of_lt hsum]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R2.H1 := by
  intro p k n i hkp hik hkn hdvd
  have hip : i < p := by omega
  have hin : i ≤ n := by omega
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hj
  have key : (n - i + i) % p ^ j = (n - i) % p ^ j + i := OMA.p6_key p (n - i) i j h1 hip hdvd
  rw [Nat.sub_add_cancel hin] at key
  refine ⟨⟨h1, by omega⟩, ?_⟩
  rw [key]
  omega
