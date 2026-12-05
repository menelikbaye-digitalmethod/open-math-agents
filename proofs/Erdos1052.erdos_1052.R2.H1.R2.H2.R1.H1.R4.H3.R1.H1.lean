import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H3.R1.H1
-- Credit: @soumynona-dev
--
-- If p is 5 mod 8, then 8 does not divide p - 1, so no residue has order 8.
-- A fourth-power residue equal to -1 would be such an element.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1.H1 := by
  intro p x e hp hmod h4 hdiv
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hmod
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := h4
  have hepos : 0 < e := by
    by_contra h0
    have he0 : e = 0 := by omega
    have h2 : p ∣ 2 := by simpa [he0] using hdiv
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have hx : (x : ZMod p) ≠ 0 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff (1 + x ^ e) p).mpr hdiv
    push_cast at hz
    rw [h, zero_pow hepos.ne'] at hz
    simp only [add_zero] at hz
    exact one_ne_zero hz
  have hpow : (x : ZMod p) ^ e = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (1 + x ^ e) p).mpr hdiv
    push_cast at hz
    linear_combination hz
  let y : ZMod p := (x : ZMod p) ^ k
  have hy0 : y ≠ 0 := pow_ne_zero _ hx
  have hy4 : y ^ 4 = -1 := by
    dsimp [y]
    rw [← pow_mul, show k * 4 = e from by omega, hpow]
  have hy8 : y ^ 8 = 1 := by
    calc
      y ^ 8 = (y ^ 4) ^ 2 := by rw [show 8 = 4 * 2 from by decide, pow_mul]
      _ = (-1) ^ 2 := by rw [hy4]
      _ = 1 := by norm_num
  have hne1 : y ^ 4 ≠ 1 := by
    rw [hy4]
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := by ring
        _ = -1 + 1 := by rw [h]
        _ = 0 := by ring
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
  have hd8 : orderOf y ∣ 8 := (orderOf_dvd_iff_pow_eq_one).mpr hy8
  have hnot4 : ¬ orderOf y ∣ 4 := by
    intro h
    exact hne1 ((orderOf_dvd_iff_pow_eq_one).mp h)
  have hord : orderOf y = 8 := by
    have hle : orderOf y ≤ 8 := Nat.le_of_dvd (by decide) hd8
    interval_cases h : orderOf y <;> try omega
  have hcard : orderOf y ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hy0
  have h8 : 8 ∣ p - 1 := by simpa [hord] using hcard
  have hmod4 : (p - 1) % 8 = 4 := by omega
  have : (p - 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
  omega
