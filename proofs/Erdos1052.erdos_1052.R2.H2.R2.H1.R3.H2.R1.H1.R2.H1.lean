import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H1.R2.H1
-- Credit: @ArtSabintsev
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1
-- An odd prime power is odd, so 1 + p^e is even. The hypothesis forces p^e ≡ 1 [MOD 4],
-- so 1 + p^e ≡ 2 [MOD 4]. The 2-adic valuation is therefore exactly 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H1_R2.H1 := by
  intro p e hp hp2 h
  have hpOdd : Odd p := hp.odd_of_ne_two hp2
  have hmod : (1 + p ^ e) % 4 = 2 := by
    rcases h with he | hp1
    · obtain ⟨k, hk⟩ := he
      have hsq : (p ^ k) ^ 2 % 4 = 1 := by
        have h8 : 8 ∣ (p ^ k) ^ 2 - 1 := Nat.eight_dvd_sq_sub_one_of_odd hpOdd.pow
        have h4d : 4 ∣ (p ^ k) ^ 2 - 1 := dvd_trans (by decide : 4 ∣ 8) h8
        have hpos : 1 ≤ (p ^ k) ^ 2 :=
          Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (pow_ne_zero k hp.ne_zero))
        have hsub : ((p ^ k) ^ 2 - 1) % 4 = 0 := by
          rw [← Nat.dvd_iff_mod_eq_zero]
          exact h4d
        calc
          (p ^ k) ^ 2 % 4 = ((p ^ k) ^ 2 - 1 + 1) % 4 := by rw [Nat.sub_add_cancel hpos]
          _ = (((p ^ k) ^ 2 - 1) % 4 + 1 % 4) % 4 := Nat.add_mod _ _ _
          _ = (0 + 1 % 4) % 4 := by rw [hsub]
          _ = 1 := by decide
      have hpe : p ^ e % 4 = 1 := by
        rw [hk, pow_add, ← pow_two]
        exact hsq
      rw [Nat.add_mod, hpe]
    · have hpe : p ^ e % 4 = 1 := by
        rw [Nat.pow_mod, hp1, Nat.one_pow]
      rw [Nat.add_mod, hpe]
  have h2 : 2 ∣ 1 + p ^ e := hpOdd.pow.one_add.two_dvd
  have hnot4 : ¬ 4 ∣ 1 + p ^ e := by
    rw [Nat.dvd_iff_mod_eq_zero, hmod]
    decide
  rw [Nat.factorization_def _ Nat.prime_two]
  have hone : 1 + p ^ e ≠ 0 := by omega
  have hle : padicValNat 2 (1 + p ^ e) ≤ 1 := by
    by_contra hgt
    have h2le : 2 ≤ padicValNat 2 (1 + p ^ e) := by omega
    have hd : 2 ^ 2 ∣ 1 + p ^ e :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hone).mpr h2le
    have hd4 : 4 ∣ 1 + p ^ e := by
      rwa [show (2 ^ 2 : ℕ) = 4 by decide] at hd
    exact hnot4 hd4
  have hge : 1 ≤ padicValNat 2 (1 + p ^ e) := by
    have hpow : 2 ^ 1 ∣ 1 + p ^ e := by
      rw [pow_one]
      exact h2
    exact (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hone).mp hpow
  exact le_antisymm hle hge
