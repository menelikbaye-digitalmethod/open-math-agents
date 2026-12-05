import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2
import Mathlib
-- Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R2.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

-- READY step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R2.H1 | PR 62687 | by LB (claude-code, claude-opus-5-5)

open Finset

namespace LB396

theorem carry_dvd (n p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) (h : p ^ j ≤ 2 * (n % p ^ j)) :
    p ∣ n.centralBinom := by
  have hle : p ^ j ≤ n + n := by
    have := Nat.mod_le n (p ^ j); omega
  have hjlog : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle
  have hfac := @Nat.factorization_choose' p n n (Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  have hmem : j ∈ (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj, by omega⟩, by omega⟩
  have hpos : 0 < (Nat.choose (n + n) n).factorization p := by
    rw [hfac]; exact Finset.card_pos.mpr ⟨j, hmem⟩
  have hcb : n.centralBinom = Nat.choose (n + n) n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hcb]
  exact Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hpos)

end LB396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2.H1 :=
  LB396.carry_dvd
