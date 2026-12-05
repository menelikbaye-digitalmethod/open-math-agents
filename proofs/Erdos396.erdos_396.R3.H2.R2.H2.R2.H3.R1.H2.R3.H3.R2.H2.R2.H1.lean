import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R2
import Mathlib

/-!
Carry test for `n = p ^ e * q + i` with `i < p` and `0 < e`: for `j ≤ e` the residue
`n % p ^ j` is `i`, and for `j = e + m` it is `p ^ e * (q % p ^ m) + i`.
-/

namespace OMA_Erdos396CarryH1

theorem key (P M r i : ℕ) (hi : i < P) :
    P * M ≤ 2 * (P * r + i) ↔ M ≤ 2 * r + (if P ≤ 2 * i then 1 else 0) := by
  constructor
  · intro h
    have h1 : P * M < P * (2 * r + 2) := by nlinarith
    have h2 : M < 2 * r + 2 := Nat.lt_of_mul_lt_mul_left h1
    split_ifs with hP
    · omega
    · by_contra hc
      have hM : M = 2 * r + 1 := by omega
      subst hM
      apply hP
      nlinarith
  · intro h
    split_ifs at h with hP
    · calc P * M ≤ P * (2 * r + 1) := Nat.mul_le_mul_left _ h
        _ = 2 * (P * r) + P := by ring
        _ ≤ 2 * (P * r + i) := by omega
    · calc P * M ≤ P * (2 * r) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 * (P * r + i) := by nlinarith

theorem mod_low (p e q i j : ℕ) (hi : i < p) (hje : j ≤ e) (hj : 1 ≤ j) :
    (p ^ e * q + i) % p ^ j = i := by
  have h : p ^ e * q = p ^ j * (p ^ (e - j) * q) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hje]
  rw [h, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hi (Nat.le_self_pow (by omega) p))

theorem mod_high (P M q i : ℕ) (hi : i < P) :
    (P * q + i) % (P * M) = P * (q % M) + i := by
  rw [Nat.mod_mul]
  have h1 : (P * q + i) % P = i := by
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hi
  have h2 : (P * q + i) / P = q := by
    have hP : 0 < P := by omega
    rw [Nat.mul_add_div hP, Nat.div_eq_of_lt hi, Nat.add_zero]
  rw [h1, h2]
  ring

theorem carry (p n i e q j : ℕ) (hp : 2 ≤ p) (hi : i < p) (he : 0 < e)
    (hn : n = p ^ e * q + i) (hj : 1 ≤ j) :
    (p ^ j ≤ 2 * (n % p ^ j) ↔
      (j = 1 ∧ p ≤ 2 * i) ∨
        (e < j ∧ p ^ (j - e) ≤ 2 * (q % p ^ (j - e)) + (if p ^ e ≤ 2 * i then 1 else 0))) := by
  subst hn
  have hpe : p ≤ p ^ e := Nat.le_self_pow (by omega) p
  by_cases hje : j ≤ e
  · rw [mod_low p e q i j hi hje hj]
    constructor
    · intro h
      left
      rcases Nat.lt_or_ge j 2 with hj2 | hj2
      · have hj1 : j = 1 := by omega
        subst hj1
        exact ⟨rfl, by simpa using h⟩
      · exfalso
        have h3 : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj2
        nlinarith
    · rintro (⟨rfl, h⟩ | ⟨h, _⟩)
      · simpa using h
      · omega
  · rw [not_le] at hje
    obtain ⟨m, rfl⟩ : ∃ m, j = e + m := ⟨j - e, by omega⟩
    have hm : e + m - e = m := by omega
    rw [hm, pow_add]
    have hiP : i < p ^ e := lt_of_lt_of_le hi hpe
    rw [mod_high (p ^ e) (p ^ m) q i hiP, key (p ^ e) (p ^ m) (q % p ^ m) i hiP]
    constructor
    · intro h
      exact Or.inr ⟨hje, h⟩
    · rintro (⟨h1, _⟩ | ⟨_, h⟩)
      · omega
      · exact h

end OMA_Erdos396CarryH1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R2.H1 := by
  intro p n i e q j hp hi he hn hj
  exact OMA_Erdos396CarryH1.carry p n i e q j hp hi he hn hj
