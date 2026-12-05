import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2
-- Shorter proof (the first solve keeps its credit). Credit: @harrisonsmoove
-- If p^L divides n + 1, then for 1 <= j <= L also p^j divides n + 1, so n mod p^j = p^j - 1 >= p^j / 2, and p^j <= p^L <= n + 1 <= 2 n gives j <= log_p (2 n); so every such j is counted.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2.H1 := by
  intro p n L hp hn h
  have h1 := Nat.le_of_dvd (by omega) h
  refine (by simp : L = (Finset.Icc 1 L).card).trans_le (Finset.card_le_card fun j hj => ?_)
  simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
  have h3 := Nat.div_add_mod n (p ^ j)
  have h4 := Nat.mod_lt n (pow_pos hp.pos j)
  have h5 := Nat.one_lt_pow (by omega : j ≠ 0) hp.one_lt
  have h7 := (Nat.pow_le_pow_right hp.pos hj.2).trans h1
  have h6 : p ^ j ≤ n % p ^ j + 1 := Nat.le_of_dvd (Nat.succ_pos _) ((Nat.dvd_add_right (dvd_mul_right (p ^ j) (n / p ^ j))).1
    (by rw [← add_assoc, h3]; exact (pow_dvd_pow p hj.2).trans h))
  exact ⟨⟨hj.1, Nat.le_log_of_pow_le hp.one_lt (by omega)⟩, by omega⟩
