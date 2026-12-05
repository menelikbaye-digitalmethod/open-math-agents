import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R3.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R3.H1.R2.H2.R1.H1.R1
-- Credit: @muhuuh (same new-prime-factor argument as our proof of ...R2.H2.R1.H1, Ω(s) ≤ ω(2^s - 1))
-- With y = 4^(q^i), 4^(q^(i+1)) + 1 = y^q + 1 = (y + 1) · C, C = Σ y^j (-1)^(q-1-j) > 1. A prime p | C that also
-- divided y + 1 would see y ≡ -1, hence C ≡ q (mod p), so p = q and q | y + 1; but y ≡ 4 (mod q) by Fermat, so
-- q | 5, impossible for q > 5. Hence p ∤ y + 1, i.e. (-4)^(q^i) ≠ 1 while (-4)^(q^(i+1)) = 1 in ZMod p.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1_H1_R1.H1 := by
  intro q hq hq5 i
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hpow : 4 ^ (q ^ (i + 1)) = (4 ^ (q ^ i)) ^ q := by rw [pow_succ, pow_mul]
  generalize hy : 4 ^ (q ^ i) = y at hpow
  have hy4 : 4 ≤ y := by rw [← hy]; exact Nat.le_self_pow (pow_ne_zero _ hq.ne_zero) 4
  have hdvd : y + 1 ∣ y ^ q + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow (x := y) (y := 1) hqodd
  obtain ⟨C, hC⟩ := hdvd
  have hC1 : 1 < C := by
    by_contra h
    push_neg at h
    have h2 : y ^ 2 ≤ y ^ q := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : y ^ 2 = y * y := sq y
    have h4 : (y + 1) * C ≤ y + 1 := by nlinarith
    nlinarith
  obtain ⟨p, hp, hpC⟩ := Nat.exists_prime_and_dvd (show C ≠ 1 by omega)
  have hpN : p ∣ y ^ q + 1 := by
    rw [hC]
    exact dvd_mul_of_dvd_right hpC _
  have hpy : ¬ p ∣ y + 1 := by
    intro hpy1
    have hym : ((y : ℕ) : ZMod p) = -1 := by
      have h0 : ((y + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpy1
      push_cast at h0
      linear_combination h0
    have hgeom := Commute.geom_sum₂_mul (Commute.all (y : ℤ) (-1)) q
    have hCz : (C : ℤ) = ∑ j ∈ Finset.range q, (y : ℤ) ^ j * (-1) ^ (q - 1 - j) := by
      have h1 : ((y : ℤ) + 1) * (C : ℤ) = (y : ℤ) ^ q + 1 := by exact_mod_cast hC.symm
      have h2 : ((y : ℤ) + 1) * (∑ j ∈ Finset.range q, (y : ℤ) ^ j * (-1) ^ (q - 1 - j)) =
          (y : ℤ) ^ q + 1 := by
        rw [mul_comm, show (y : ℤ) + 1 = (y : ℤ) - (-1) by ring, hgeom, hqodd.neg_one_pow]
        ring
      have hne : (y : ℤ) + 1 ≠ 0 := by positivity
      exact mul_left_cancel₀ hne (h1.trans h2.symm)
    have hCp : ((C : ℤ) : ZMod p) = (q : ZMod p) := by
      rw [hCz]
      push_cast
      have hterm : ∀ j ∈ Finset.range q, ((y : ZMod p)) ^ j * (-1) ^ (q - 1 - j) = 1 := by
        intro j hj
        have hjq := Finset.mem_range.mp hj
        rw [hym, ← pow_add, show j + (q - 1 - j) = q - 1 by omega]
        exact Even.neg_one_pow (by obtain ⟨k, hk⟩ := hqodd; exact ⟨k, by omega⟩)
      rw [Finset.sum_congr rfl hterm]
      simp
    have hC0 : ((C : ℤ) : ZMod p) = 0 := by
      have := (ZMod.natCast_eq_zero_iff C p).mpr hpC
      exact_mod_cast this
    have hq0 : ((q : ℕ) : ZMod p) = 0 := hCp ▸ hC0
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp hq0)
    rw [hpq] at hpy1
    have := Fact.mk hq
    have h4 : ((y : ℕ) : ZMod q) = 4 := by
      rw [← hy]
      push_cast
      exact ZMod.pow_card_pow (4 : ZMod q)
    have h5 : ((5 : ℕ) : ZMod q) = 0 := by
      have h0 : ((y + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpy1
      push_cast at h0 ⊢
      rw [h4] at h0
      linear_combination h0
    have h5q : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp h5
    have := Nat.le_of_dvd (by norm_num) h5q
    omega
  refine ⟨p, hp, by rw [hpow]; exact hpN, ?_⟩
  have := Fact.mk hq
  apply orderOf_eq_prime_pow
  · intro h
    apply hpy
    rw [(hqodd.pow : Odd (q ^ i)).neg_pow] at h
    have h0 : ((y + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [← hy]
      push_cast
      linear_combination -h
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  · rw [(hqodd.pow : Odd (q ^ (i + 1))).neg_pow]
    have h0 : ((4 ^ (q ^ (i + 1)) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [hpow]; exact hpN)
    push_cast at h0
    linear_combination -h0
