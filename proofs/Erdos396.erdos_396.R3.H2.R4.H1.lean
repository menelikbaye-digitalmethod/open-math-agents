import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4
import Mathlib

-- Credit: @Hankyone

/-! Bound the valuations using the square of the factorial, then count the carries
at prime powers dividing the factorial. -/

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4.H1 := by
  intro k t p hp hpk n
  have := Fact.mk hp
  let F := (k + 1).factorial
  have hpF : p ∣ F := (Nat.Prime.dvd_factorial hp).mpr hpk
  have hkF : k + 1 ≤ F := Nat.self_le_factorial _
  have hF : 2 ≤ F := hp.two_le.trans (hpk.trans hkF)
  have hn : n + 1 = F ^ 2 * (t + 1) := by
    have hpos : 0 < F ^ 2 * (t + 1) := by positivity
    exact Nat.sub_add_cancel hpos
  have hkn : k < n := by
    have : F < F ^ 2 := by nlinarith [Nat.mul_le_mul_left F hF]
    have hM : F ^ 2 ≤ n + 1 := by
      rw [hn]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    omega
  have hd : F ∣ n + 1 := by
    rw [hn, pow_two]
    exact (dvd_mul_right F F).mul_right _
  calc
    _ ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      by_contra! h
      have hA : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 := by
        rw [hn, pow_succ, pow_two]
        exact (Nat.mul_dvd_mul (pow_padicValNat_dvd.trans
          (Nat.dvd_factorial (Nat.succ_pos i) (by omega))) hpF).mul_right _
      have hB := (padicValNat_dvd_iff_le (by omega : n - i ≠ 0)).2 h
      have hC := Nat.dvd_sub hA hB
      rw [show n + 1 - (n - i) = i + 1 by omega] at hC
      exact Nat.not_succ_le_self _ ((padicValNat_dvd_iff_le (Nat.succ_ne_zero i)).1 hC)
    _ = padicValNat p F := by
      simpa only [F, ← Nat.factorial_eq_prod_range_add_one, Nat.factorization_def _ hp] using
        (Nat.factorization_prod_apply (p := p) (S := range (k + 1)) (g := fun i => i + 1)
          (fun i _ => Nat.succ_ne_zero i)).symm
    _ = (Icc 1 (padicValNat p F)).card := by simp
    _ ≤ _ := by
      apply card_le_card
      intro j hj
      obtain ⟨h1, hj⟩ := mem_Icc.mp hj
      have hpj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj).trans (pow_padicValNat_dvd.trans hd)
      have hJ : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hpj
      have hpow : 2 ≤ p ^ j := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos h1
      have hlt := Nat.lt_pow_self (n := j) hp.one_lt
      have hmod : p ^ j ∣ n % p ^ j + 1 := by
        simpa only [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod] using hpj
      have := Nat.le_of_dvd (Nat.succ_pos _) hmod
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, by omega⟩, by omega⟩
