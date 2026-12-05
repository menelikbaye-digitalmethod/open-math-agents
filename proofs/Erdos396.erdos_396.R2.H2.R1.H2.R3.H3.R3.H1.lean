import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3.H1
  have kum : ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ∣ n.centralBinom := by
    intro n p j hp hj hle
    have hn2 : p ^ j ≤ 2 * n := hle.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
    have hjlog : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hn2
    have hf := @Nat.factorization_choose' p n n (Nat.log p (2 * n) + 1) hp
      (by rw [← two_mul]; exact Nat.lt_succ_self _)
    have hmem : j ∈ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, Nat.lt_succ_of_le hjlog⟩,
        by rw [← two_mul]; exact hle⟩
    have hpos : 0 < (Nat.centralBinom n).factorization p := by
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hf]
      exact Finset.card_pos.mpr ⟨j, hmem⟩
    exact Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hpos)
  intro n p j hp hj hlt
  apply kum n p j hp hj
  by_contra hc
  push_neg at hc
  have hpj : 0 < p ^ j := pow_pos hp.pos j
  have hdm := Nat.div_add_mod n (p ^ j)
  have h2 : 2 * n / p ^ j = 2 * (n / p ^ j) := by
    apply Nat.div_eq_of_lt_le
    · have e : 2 * (n / p ^ j) * p ^ j = 2 * (p ^ j * (n / p ^ j)) := by ring
      rw [e]; omega
    · have e : (2 * (n / p ^ j) + 1) * p ^ j = 2 * (p ^ j * (n / p ^ j)) + p ^ j := by ring
      rw [e]; omega
  rw [h2] at hlt
  exact lt_irrefl _ hlt

end ODStep_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3.H1 := ODStep_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H1.leaf
