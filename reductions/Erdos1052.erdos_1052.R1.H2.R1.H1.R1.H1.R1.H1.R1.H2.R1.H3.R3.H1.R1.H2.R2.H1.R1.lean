import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2.R2.H1
-- Credit: @survexman

/-!
Dyadic gap argument.  Write `S = ∏ (p+1) = 2^b * m` with `m` odd.  From
`S ∣ 2^a * 3^7 * N'` (`N' = ∏ p` over `P.erase 547`) we get `m ∣ 3^7 * N'`, say `3^7 * N' = m * k`.
Then `4374 * ∏ p = 1094 * m * k` and `2188 * S = 1094 * m * 2^(b+1)`, so the ratio
`4374 * ∏ p / (2188 * S)` equals `k / 2^(b+1)`.  If it exceeds `1` then `k ≥ 2^(b+1) + 1`, so it
exceeds `1 + 2^-(b+1)`.  Hence the `2^256` gap holds unconditionally unless `2^255 ∣ ∏ (p+1)`.

The surviving core therefore carries the extra hypothesis `2^255 ∣ ∏ (p+1)`; it is split on
`17 ∈ P` (`H1`) / `17 ∉ P` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2_H1_R1

open Finset

private lemma gap_core {T X m k N' : ℕ} (hXT : 2 * X < T) (hmk : 3 ^ 7 * N' = m * k)
    (hlt : 2188 * (X * m) < 4374 * (547 * N')) :
    (T + 1) * 2188 * (X * m) < T * 4374 * (547 * N') := by
  have e1 : 4374 * (547 * N') = 1094 * (m * k) := by rw [← hmk]; ring
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; rw [e1] at hlt; simp at hlt
    · exact h
  have hk : 2 * X + 1 ≤ k := by
    rw [e1] at hlt
    have h2 : m * (2 * X) < m * k := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left h2
    omega
  have key : (T + 1) * (2 * X) < T * k := by
    have := Nat.mul_le_mul_left T hk
    nlinarith
  calc (T + 1) * 2188 * (X * m) = (1094 * m) * ((T + 1) * (2 * X)) := by ring
    _ < (1094 * m) * (T * k) := Nat.mul_lt_mul_of_pos_left key (by positivity)
    _ = T * (1094 * (m * k)) := by ring
    _ = T * 4374 * (547 * N') := by rw [← e1]; ring

private lemma dyadic_gap {S N' a : ℕ} (hS : S ≠ 0) (hdvd : S ∣ 2 ^ a * 3 ^ 7 * N')
    (hlt : 2188 * S < 4374 * (547 * N')) (h : ¬ 2 ^ 255 ∣ S) :
    (2 ^ 256 + 1) * 2188 * S < 2 ^ 256 * 4374 * (547 * N') := by
  obtain ⟨b, m, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hS
  have hb : b < 255 := by
    by_contra hb
    exact h (Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) m)
  have hmd : m ∣ 2 ^ a * (3 ^ 7 * N') := by
    rw [← mul_assoc]; exact (Dvd.intro_left _ rfl).trans hdvd
  have hcop : Nat.Coprime m (2 ^ a) :=
    Nat.Coprime.pow_right a (Nat.coprime_two_right.mpr hodd)
  obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left hmd
  have hXT : 2 * 2 ^ b < 2 ^ 256 := by
    have : 2 * 2 ^ b = 2 ^ (b + 1) := by ring
    rw [this]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact gap_core hXT hk hlt

def H1 : Prop := ∀ P : Finset ℕ,
  (∀ p ∈ P, p.Prime ∧ 3 < p) →
  ({5,7,23,137,547} : Finset ℕ) ⊆ P →
  (∃ a : ℕ, (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) →
  (∃ q ∈ P, q < 2^258 ∧ q % 3 = 2 ∧ q % 2097152 = 1 ∧
    ∃ t : ℕ, 20 ≤ t ∧ t ≤ 256 ∧ q ∣ 2^(2^t)+1) →
  11 ∉ P → 13 ∈ P → 19 ∈ P → 17 ∈ P →
  2^255 ∣ (∏ p ∈ P, (p+1)) →
  2188 * (∏ p ∈ P, (p+1)) < 4374 * ∏ p ∈ P, p →
  (2^256+1)*2188*(∏ p ∈ P, (p+1)) < 2^256*4374*∏ p ∈ P, p

def H2 : Prop := ∀ P : Finset ℕ,
  (∀ p ∈ P, p.Prime ∧ 3 < p) →
  ({5,7,23,137,547} : Finset ℕ) ⊆ P →
  (∃ a : ℕ, (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) →
  (∃ q ∈ P, q < 2^258 ∧ q % 3 = 2 ∧ q % 2097152 = 1 ∧
    ∃ t : ℕ, 20 ≤ t ∧ t ≤ 256 ∧ q ∣ 2^(2^t)+1) →
  11 ∉ P → 13 ∈ P → 19 ∈ P → 17 ∉ P →
  2^255 ∣ (∏ p ∈ P, (p+1)) →
  2188 * (∏ p ∈ P, (p+1)) < 4374 * ∏ p ∈ P, p →
  (2^256+1)*2188*(∏ p ∈ P, (p+1)) < 2^256*4374*∏ p ∈ P, p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2.H1 := by
  intro h1 h2 P hP hbase hdvd hq h11 h13 h19 hlt
  by_cases h255 : 2 ^ 255 ∣ (∏ p ∈ P, (p + 1))
  · by_cases h17 : 17 ∈ P
    · exact h1 P hP hbase hdvd hq h11 h13 h19 h17 h255 hlt
    · exact h2 P hP hbase hdvd hq h11 h13 h19 h17 h255 hlt
  · obtain ⟨a, ha⟩ := hdvd
    have h547 : 547 ∈ P := hbase (by decide)
    have hN : (∏ p ∈ P, p) = 547 * ∏ p ∈ P.erase 547, p :=
      (Finset.mul_prod_erase P (fun p => p) h547).symm
    have hS : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
    rw [hN] at hlt ⊢
    exact dyadic_gap hS ha hlt h255

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2_H1_R1
