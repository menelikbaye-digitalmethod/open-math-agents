import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R3.H1 := by
  intro n i p hp hin hip hdvd
  haveI := Fact.mk hp
  have hp1 := hp.one_lt
  set m := n - i with hm
  have hn : n = m + i := by omega
  constructor
  · intro h2i
    -- key: for j ≥ 1, n % p^j = m % p^j + i, and m % p^j = p * a with p * a + p ≤ p^j
    have key : ∀ j : ℕ, 1 ≤ j → (p ^ j ≤ 2 * (m % p ^ j) ↔ p ^ j ≤ 2 * (n % p ^ j)) := by
      intro j hj
      obtain ⟨q, hq⟩ : ∃ q, p ^ j = p * q := ⟨p ^ (j - 1), by
        rw [← pow_succ']; congr 1; omega⟩
      have hpj : 0 < p ^ j := pow_pos hp.pos j
      have hpdvd : p ∣ m % p ^ j := (Nat.dvd_mod_iff ⟨q, hq⟩).mpr hdvd
      obtain ⟨a, ha⟩ := hpdvd
      have hlt : m % p ^ j < p ^ j := Nat.mod_lt _ hpj
      rw [ha, hq] at hlt
      have haq : a < q := Nat.lt_of_mul_lt_mul_left hlt
      have hle : p * a + p ≤ p * q := by
        have := Nat.mul_le_mul_left p (show a + 1 ≤ q by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; exact this
      have hip' : i < p ^ j := lt_of_lt_of_le hip (by
        rw [hq]; exact Nat.le_mul_of_pos_right p (by
          rcases Nat.eq_zero_or_pos q with h | h
          · rw [h] at hq; omega
          · exact h))
      have hnm : n % p ^ j = m % p ^ j + i := by
        rw [hn, Nat.add_mod, Nat.mod_eq_of_lt hip']
        apply Nat.mod_eq_of_lt
        rw [ha, hq]; omega
      rw [hnm, ha, hq]
      constructor
      · intro h; omega
      · intro h
        -- p*q ≤ 2*(p*a + i) with 2i < p  ⟹ q ≤ 2a
        have h3 : p * q < p * (2 * a + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          calc p * q ≤ 2 * (p * a + i) := h
            _ < 2 * (p * a) + p := by omega
            _ = p * (2 * a) + p := by ring
        have := Nat.lt_of_mul_lt_mul_left h3
        have := Nat.mul_le_mul_left p (show q ≤ 2 * a by omega)
        nlinarith
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      have h4 := (key j h1).mp h3
      refine ⟨⟨h1, Nat.le_log_of_pow_le hp1 ?_⟩, h4⟩
      exact le_trans h4 (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
    · rintro ⟨⟨h1, _⟩, h3⟩
      have h4 := (key j h1).mpr h3
      refine ⟨⟨h1, Nat.le_log_of_pow_le hp1 ?_⟩, h4⟩
      exact le_trans h4 (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
  · intro hpi hsq
    have hm0 : m ≠ 0 := by omega
    have hv : padicValNat p m ≤ 1 := by
      by_contra hc
      exact hsq ((padicValNat_dvd_iff_le hm0).mpr (by omega))
    refine le_trans hv ?_
    apply Finset.one_le_card.mpr
    refine ⟨1, ?_⟩
    have hmod : n % p = i := by
      rw [hn, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hip]
    simp only [Finset.mem_filter, Finset.mem_Icc, pow_one]
    refine ⟨⟨le_rfl, Nat.le_log_of_pow_le hp1 (by rw [pow_one]; omega)⟩, ?_⟩
    rw [hmod]; exact hpi
