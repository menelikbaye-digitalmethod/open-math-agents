import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H1.R1.H1
-- Credit: @quenzburn

open Finset

namespace T3





open Finset

theorem mers_eq (q : ℕ) (h : ordCompl[2] (1 + q) = 1) :
    2 ^ ((1 + q).factorization 2) = 1 + q := by
  have := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [h, mul_one] at this
  exact this

theorem mers1 (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (h : ordCompl[2] (1 + q) = 1) :
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) := by
  have he := mers_eq q h
  set k := (1 + q).factorization 2
  have hk3 : 3 ≤ k := by
    by_contra hc
    push Not at hc
    have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨hk3, ?_⟩
  have hq' : (2 ^ k - 1).Prime := by
    have : 2 ^ k - 1 = q := by omega
    rw [this]; exact hq
  exact (Nat.prime_of_pow_sub_one_prime (by omega) hq').2




end T3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1.H1
  exact T3.mers1
