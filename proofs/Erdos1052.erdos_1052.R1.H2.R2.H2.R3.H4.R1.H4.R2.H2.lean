import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2.H2 := by
  intro q e hq hq2
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hqm : q % 2 = 1 := Nat.odd_iff.mp hqodd
  constructor
  · rintro ⟨m, rfl⟩
    have h8 : 8 ∣ q ^ 2 - 1 := Nat.eight_dvd_sq_sub_one_of_odd hqodd
    have hq2pos : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq.pos
    have hmod : q ^ 2 % 4 = 1 := by omega
    have hpow : q ^ (m + m) = (q ^ 2) ^ m := by rw [← pow_mul, two_mul]
    have h1 : (q ^ 2) ^ m % 4 = 1 := by
      rw [Nat.pow_mod, hmod]
      simp
    obtain ⟨y, hy⟩ : ∃ y, 1 + q ^ (m + m) = 2 * y := ⟨(1 + q ^ (m + m)) / 2, by omega⟩
    have hyodd : ¬ 2 ∣ y := by omega
    have hy0 : y ≠ 0 := by omega
    rw [hy, padicValNat.mul (by norm_num) hy0, padicValNat_self,
      padicValNat.eq_zero_of_not_dvd hyodd]
  · intro he
    have hdvd : 1 + q ∣ 1 + q ^ e := by
      have := Odd.nat_add_dvd_pow_add_pow 1 q he
      simpa using this
    refine ⟨hdvd, ?_⟩
    obtain ⟨c, hc⟩ := hdvd
    have hcodd : ¬ 2 ∣ c := by
      intro h2c
      have hG := geom_sum₂_mul (q : ℤ) (-1) e
      have hneg : ((-1 : ℤ)) ^ e = -1 := Odd.neg_one_pow he
      have hcZ : (1 : ℤ) + (q : ℤ) ^ e = (1 + (q : ℤ)) * (c : ℤ) := by exact_mod_cast hc
      have hem : e % 2 = 1 := Nat.odd_iff.mp he
      have hxy : (2 : ℤ) ∣ (q : ℤ) - (-1) := by omega
      have hx : ¬ (2 : ℤ) ∣ (q : ℤ) := by omega
      have hn : ¬ (2 : ℤ) ∣ ((e : ℕ) : ℤ) := by omega
      have hnd := not_dvd_geom_sum₂ Int.prime_two hxy hx hn
      apply hnd
      have hne : ((q : ℤ) - (-1)) ≠ 0 := by omega
      have hGc : (∑ i ∈ Finset.range e, (q : ℤ) ^ i * (-1) ^ (e - 1 - i)) = (c : ℤ) := by
        apply mul_right_cancel₀ hne
        linear_combination hG + hcZ - hneg
      rw [hGc]
      exact_mod_cast h2c
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      omega
    rw [hc, padicValNat.mul (by omega) hc0, padicValNat.eq_zero_of_not_dvd hcodd, add_zero]
