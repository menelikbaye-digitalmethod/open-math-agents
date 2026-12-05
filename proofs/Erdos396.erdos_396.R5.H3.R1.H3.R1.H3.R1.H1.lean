import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R1_H3_R1
import Mathlib

open Finset

lemma oma_aux_card_pow (Y c : ℕ) (hc : c ≤ Y) : c * 2 ^ (3 * Y) ≤ 3 ^ (3 * Y) := by
  have hY : Y < 3 ^ Y := Nat.lt_pow_self (by norm_num)
  calc c * 2 ^ (3 * Y) ≤ 3 ^ Y * 2 ^ (3 * Y) :=
        Nat.mul_le_mul_right _ (le_of_lt (lt_of_le_of_lt hc hY))
    _ = 24 ^ Y := by rw [pow_mul, ← mul_pow]; norm_num
    _ ≤ 27 ^ Y := Nat.pow_le_pow_left (by norm_num) Y
    _ = 3 ^ (3 * Y) := by rw [pow_mul]; norm_num

lemma oma_aux_sum (B Y T : ℕ) (hB0 : 0 < B) (S : Finset ℕ) (hS : ∀ p ∈ S, B ≤ p)
    (hcard : S.card ≤ Y) :
    ∑ p ∈ S, (2 ^ (3 * Y) * (T / p)) / 3 ^ (3 * Y) ≤ T / B := by
  have hterm : ∀ p ∈ S, (2 ^ (3 * Y) * (T / p)) / 3 ^ (3 * Y)
      ≤ (2 ^ (3 * Y) * (T / B)) / 3 ^ (3 * Y) := by
    intro p hp
    apply Nat.div_le_div_right
    apply Nat.mul_le_mul_left
    exact Nat.div_le_div_left (hS p hp) hB0
  calc ∑ p ∈ S, (2 ^ (3 * Y) * (T / p)) / 3 ^ (3 * Y)
      ≤ ∑ p ∈ S, (2 ^ (3 * Y) * (T / B)) / 3 ^ (3 * Y) := Finset.sum_le_sum hterm
    _ = S.card * ((2 ^ (3 * Y) * (T / B)) / 3 ^ (3 * Y)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (S.card * (2 ^ (3 * Y) * (T / B))) / 3 ^ (3 * Y) :=
        Nat.mul_div_le_mul_div_assoc _ _ _
    _ ≤ (3 ^ (3 * Y) * (T / B)) / 3 ^ (3 * Y) := by
        apply Nat.div_le_div_right
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (oma_aux_card_pow Y S.card hcard)
    _ = T / B := Nat.mul_div_cancel_left _ (by positivity)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1_H3_R1.H1
  intro B Y hB hBY
  refine ⟨3 * Y, fun T => ?_⟩
  apply oma_aux_sum B Y T (by omega)
  · intro p hp
    exact le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  · refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Ioc]
    exact Nat.sub_le Y B
