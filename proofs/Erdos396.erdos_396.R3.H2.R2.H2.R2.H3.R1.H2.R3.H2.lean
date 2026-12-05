import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R3
-- Same statement as an earlier step proved by this author; same proof.

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3.H2 := by
  intro p a n hp hn hdvd
  have hp1 : 1 < p := hp.one_lt
  have hpa : p ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
  have hsub : Icc 1 a ⊆ (Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hpj : p ^ j ≤ p ^ a := Nat.pow_le_pow_right hp.pos hj.2
    have hP2 : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
    have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
    have hr : n % p ^ j < p ^ j := Nat.mod_lt _ (by omega)
    have hd2 : p ^ j ∣ n % p ^ j + 1 := by
      have h := Nat.mod_add_div n (p ^ j)
      have : n + 1 = (n % p ^ j + 1) + p ^ j * (n / p ^ j) := by linarith
      rw [this] at hdj
      exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp hdj
    have hle : p ^ j ≤ n % p ^ j + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd2
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hj.1, ?_⟩, by omega⟩
    exact Nat.le_log_of_pow_le hp1 (by omega)
  calc a = (Icc 1 a).card := by simp
    _ ≤ _ := Finset.card_le_card hsub
