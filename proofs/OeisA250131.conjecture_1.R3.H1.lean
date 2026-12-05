import OMAReductions.R_OeisA250131_conjecture_1_R3
import Mathlib

-- READY step OeisA250131.conjecture_1.R3.H1 | PR 101243 | by LD (claude-code, claude-opus-5-5)

namespace LDA250131

open Nat OeisA250131

theorem h1 : OMA.R_OeisA250131_conjecture_1_R3.H1 := by
  intro m hm
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : 3 ^ m ≠ 0 := by positivity
  have hlen : 10 ^ (Nat.digits 10 (3 ^ m)).length ≤ 10 * 3 ^ m :=
    Nat.base_pow_length_digits_le 10 (3 ^ m) (by norm_num) h3
  have hdL : (Nat.digits 10 (3 ^ m)).sum ≤ 9 * (Nat.digits 10 (3 ^ m)).length := by
    have hx : ∀ x ∈ Nat.digits 10 (3 ^ m), x ≤ 9 := fun x hx => by
      have := Nat.digits_lt_base (by norm_num : 1 < 10) hx
      omega
    have := List.sum_le_card_nsmul (Nat.digits 10 (3 ^ m)) 9 hx
    simpa [smul_eq_mul, mul_comm] using this
  have h9 : 9 ∣ (Nat.digits 10 (3 ^ m)).sum := by
    rw [← Nat.nine_dvd_iff]
    have e : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [e]
    exact pow_dvd_pow 3 hm
  have hL1 : 1 ≤ (Nat.digits 10 (3 ^ m)).length :=
    List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr h3)
  have ha : a m ≤ (Nat.digits 10 (3 ^ m)).length := by
    set d := (Nat.digits 10 (3 ^ m)).sum with hd
    have hadef : a m = d / (3 ^ padicValNat 3 d * 2 ^ padicValNat 2 d) := rfl
    rw [hadef]
    by_cases hd0 : d = 0
    · rw [hd0]
      simp
    · have hv3 : 2 ≤ padicValNat 3 d := by
        have h9' : 3 ^ 2 ∣ d := by simpa using h9
        exact (padicValNat_dvd_iff_le hd0).mp h9'
      have hp3 : 9 ≤ 3 ^ padicValNat 3 d :=
        calc (9 : ℕ) = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ padicValNat 3 d := Nat.pow_le_pow_right (by norm_num) hv3
      have hp2 : 1 ≤ 2 ^ padicValNat 2 d := Nat.one_le_two_pow
      have hden : 9 ≤ 3 ^ padicValNat 3 d * 2 ^ padicValNat 2 d := by nlinarith
      calc d / (3 ^ padicValNat 3 d * 2 ^ padicValNat 2 d) ≤ d / 9 :=
            Nat.div_le_div_left hden (by norm_num)
        _ ≤ (Nat.digits 10 (3 ^ m)).length := by omega
  calc 10 ^ (a m - 1) ≤ 10 ^ ((Nat.digits 10 (3 ^ m)).length - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ 3 ^ m := by
      have e : 10 ^ (Nat.digits 10 (3 ^ m)).length =
          10 * 10 ^ ((Nat.digits 10 (3 ^ m)).length - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      omega

end LDA250131

theorem OMA.solution : OMA.R_OeisA250131_conjecture_1_R3.H1 :=
  LDA250131.h1
