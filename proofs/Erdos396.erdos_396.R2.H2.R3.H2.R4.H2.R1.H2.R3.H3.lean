import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3.H3 := by
  intro p q hp hlt
  have : Fact p.Prime := ⟨hp⟩
  have d := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := q) (n := q)
  have e : (Nat.digits p (q + q)).sum < (Nat.digits p q).sum + (Nat.digits p q).sum := by
    simpa [two_mul] using hlt
  have b : 0 < (p - 1) * padicValNat p ((q + q).choose q) := by omega
  have c : 0 < padicValNat p ((q + q).choose q) := by
    by_contra h0
    have f : padicValNat p ((q + q).choose q) = 0 := by omega
    rw [f, mul_zero] at b
    omega
  have a : 0 < ((q + q).choose q).factorization p := by
    rw [Nat.factorization_def _ hp]
    exact c
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))] at a
  obtain ⟨j, hj⟩ := Finset.card_pos.mp a
  obtain ⟨hjI, hjc⟩ := Finset.mem_filter.mp hj
  exact ⟨j, (Finset.mem_Ico.mp hjI).1, by omega⟩
