import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1.H2 := by
  intro m hm
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · obtain rfl : m = 1 := by omega
    decide
  set S := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime with hS
  have hlt : ∀ p ∈ S, 2 ^ m < p ∧ p < 2 ^ (m + 1) := by
    intro p hp
    simp only [hS, Finset.mem_filter, Finset.mem_Ico] at hp
    refine ⟨lt_of_le_of_ne hp.1.1 ?_, hp.1.2⟩
    intro he
    have := (Nat.Prime.pow_eq_iff (he ▸ hp.2)).1 he
    omega
  have hdvd : (∏ p ∈ S, p) ∣ Nat.choose (2 ^ (m + 1)) (2 ^ m) := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.1 hp).2.prime
    · intro p hp
      obtain ⟨h1, h2⟩ := hlt p hp
      have hpr := (Finset.mem_filter.1 hp).2
      apply hpr.dvd_choose h1 _ h2.le
      rw [pow_succ]; omega
  have hpos : 0 < Nat.choose (2 ^ (m + 1)) (2 ^ m) := Nat.choose_pos (by rw [pow_succ]; omega)
  have h3 : (2 ^ m) ^ S.card ≤ ∏ p ∈ S, p := by
    apply Finset.pow_card_le_prod
    intro p hp; exact (hlt p hp).1.le
  have h4 : Nat.choose (2 ^ (m + 1)) (2 ^ m) ≤ 2 ^ (2 ^ (m + 1)) := Nat.choose_le_two_pow _ _
  have h5 : 2 ^ (m * S.card) ≤ 2 ^ (2 * 2 ^ m) := by
    rw [pow_mul]
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [this] at h4 hdvd hpos
    exact h3.trans ((Nat.le_of_dvd hpos hdvd).trans h4)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h5
