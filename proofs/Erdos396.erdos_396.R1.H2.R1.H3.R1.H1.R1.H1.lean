import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  intro m p hp hle
  have hlog : Nat.log p (m + m) < Nat.log p (2 * m) + 1 := by
    rw [← two_mul]
    exact Nat.lt_succ_self _
  have hchoose := Nat.factorization_choose' (p := p) (n := m) (k := m)
    (b := Nat.log p (2 * m) + 1) hp hlog
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose]
  refine hle.trans (Finset.card_le_card fun r hr => ?_)
  rw [Finset.mem_filter] at hr ⊢
  rw [← two_mul]
  exact hr
