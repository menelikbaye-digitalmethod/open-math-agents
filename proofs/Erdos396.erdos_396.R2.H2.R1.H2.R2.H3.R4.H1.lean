import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R4.H1 := by
  intro p q i hp hi hdvd
  obtain ⟨d, hd⟩ : ∃ d : ℕ, p ≤ 2 * ((q / p ^ d) % p) := by
    by_contra! hs
    have hnc : ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j := fun j => by
      induction j with
      | zero => simp [Nat.mod_one]
      | succ j ih =>
        rw [pow_succ, Nat.mod_mul]
        nlinarith [Nat.mul_le_mul_left (p ^ j) (Nat.succ_le_of_lt (hs j))]
    have hpos := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero q)).mp hdvd
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))] at hpos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have := hnc j
    have := (Finset.mem_filter.mp hj).2
    omega
  refine ⟨d + 1, ?_⟩
  rwa [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hi, add_zero]
