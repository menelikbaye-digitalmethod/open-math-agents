import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3

/-!
The result was first formalized by CurioSAI Lab in #47468 using a
finite successor search. This version uses the weighted forest bound
of SlipstreamAI, with the 257-branch decomposition of Tomabana.
Only ten small successor ranges need inspection. The weights telescope
along the allowed initial chains, then the generic forest bound applies.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one master_gen mersenne_bound
  two_pow_of_no_odd_prime one_add_le_B B_anti)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (far_step kk_le pinned_close zleaves_one)

private theorem quotient_pattern {p c k : ℕ} (hp3 : p % 3 = 1) (hOdd : Odd p)
    (hc2 : c % 2 = 1) (hc3 : c % 3 = 1 ∨ c % 3 = 2) (hk : p + 1 = c * k) :
    ∃ j, k = 6 * j + (if c % 3 = 1 then 2 else 4) := by
  have hm2 : ((c % 2) * (k % 2)) % 2 = 0 := by
    rw [← Nat.mul_mod, ← hk]
    obtain ⟨u, hu⟩ := hOdd
    omega
  have hm3 : ((c % 3) * (k % 3)) % 3 = 2 := by
    rw [← Nat.mul_mod, ← hk]
    omega
  simp only [hc2, one_mul, Nat.mod_mod] at hm2
  rcases hc3 with hc3 | hc3
  · simp only [hc3, one_mul, Nat.mod_mod, ↓reduceIte] at hm3 ⊢
    exact ⟨k / 6, by omega⟩
  · simp only [hc3, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte] at hm3 ⊢
    exact ⟨k / 6, by omega⟩

set_option maxHeartbeats 550000 in
private theorem source_5 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 1) (hd : 5 ∣ p + 1)
    (hm : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → 5 ≤ q)
    (hp13 : p ≠ 13) (hp19 : p ≠ 19) (h13 : ¬ 13 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1)
    (hsq : ¬ 5 * 5 ∣ p + 1)
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1) :
    p = 79 ∨ 139 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ : ∃ j, k = 6*j+4 := by
    simpa using quotient_pattern hp3 (hp.odd_of_ne_two hp2)
      (by decide : 5 % 2 = 1) (by decide) hk
  have hsmall : p < 139 := hlt.2
  have hjb : j < 5 := by
    clear * - hk hj hsmall
    omega
  obtain rfl : p = 5 * (6*j+4) - 1 := by
    clear * - hk hj
    omega
  clear hk hj hp3
  have hj0 : 0 ≤ j := Nat.zero_le _
  interval_cases j using hj0, hjb
  · exact hp19 rfl
  · norm_num at hp
  · exact hlt.1 rfl
  · exact hbad 11 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · norm_num at hsmall

set_option maxHeartbeats 550000 in
private theorem source_7 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hm : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → 7 ≤ q)
    (hp13 : p ≠ 13) (hp19 : p ≠ 19) (h13 : ¬ 13 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1)
    (hsq : ¬ 7 * 7 ∣ p + 1)
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1) :
    p = 223 ∨ 433 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ : ∃ j, k = 6*j+2 := by
    simpa using quotient_pattern hp3 (hp.odd_of_ne_two hp2)
      (by decide : 7 % 2 = 1) (by decide) hk
  have hsmall : p < 433 := hlt.2
  have hjb : j < 11 := by
    clear * - hk hj hsmall
    omega
  obtain rfl : p = 7 * (6*j+2) - 1 := by
    clear * - hk hj
    omega
  clear hk hj hp3
  have hj0 : 0 ≤ j := Nat.zero_le _
  interval_cases j using hj0, hjb
  · exact hp13 rfl
  · norm_num at hp
  · exact hsq (by decide)
  · exact (by decide : ¬ 7 ≤ 5) (hm 5 (by norm_num) (by decide) (by decide) (by decide))
  · exact h13 (by decide)
  · exact hlt.1 rfl
  · norm_num at hp
  · exact hbad 11 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact (by decide : ¬ 7 ≤ 5) (hm 5 (by norm_num) (by decide) (by decide) (by decide))
  · norm_num at hp
  · norm_num at hsmall

set_option maxHeartbeats 550000 in
private theorem source_31 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 1) (hd : 31 ∣ p + 1)
    (hm : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → 31 ≤ q)
    (hp13 : p ≠ 13) (hp19 : p ≠ 19) (h13 : ¬ 13 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1)
    (hsq : ¬ 31 * 31 ∣ p + 1)
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1) :
    p = 61 ∨ 991 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ : ∃ j, k = 6*j+2 := by
    simpa using quotient_pattern hp3 (hp.odd_of_ne_two hp2)
      (by decide : 31 % 2 = 1) (by decide) hk
  have hsmall : p < 991 := hlt.2
  have hjb : j < 6 := by
    clear * - hk hj hsmall
    omega
  obtain rfl : p = 31 * (6*j+2) - 1 := by
    clear * - hk hj
    omega
  clear hk hj hp3
  have hj0 : 0 ≤ j := Nat.zero_le _
  interval_cases j using hj0, hjb
  · exact hlt.1 rfl
  · norm_num at hp
  · exact (by decide : ¬ 31 ≤ 7) (hm 7 (by norm_num) (by decide) (by decide) (by decide))
  · exact (by decide : ¬ 31 ≤ 5) (hm 5 (by norm_num) (by decide) (by decide) (by decide))
  · norm_num at hp
  · norm_num at hsmall

set_option maxHeartbeats 550000 in
private theorem source_61 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 1) (hd : 61 ∣ p + 1)
    (hm : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → 61 ≤ q)
    (hp13 : p ≠ 13) (hp19 : p ≠ 19) (h13 : ¬ 13 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1)
    (hsq : ¬ 61 * 61 ∣ p + 1)
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1) :
    p = 487 ∨ 1951 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ : ∃ j, k = 6*j+2 := by
    simpa using quotient_pattern hp3 (hp.odd_of_ne_two hp2)
      (by decide : 61 % 2 = 1) (by decide) hk
  have hsmall : p < 1951 := hlt.2
  have hjb : j < 6 := by
    clear * - hk hj hsmall
    omega
  obtain rfl : p = 61 * (6*j+2) - 1 := by
    clear * - hk hj
    omega
  clear hk hj hp3
  have hj0 : 0 ≤ j := Nat.zero_le _
  interval_cases j using hj0, hjb
  · norm_num at hp
  · exact hlt.1 rfl
  · exact (by decide : ¬ 61 ≤ 7) (hm 7 (by norm_num) (by decide) (by decide) (by decide))
  · norm_num at hp
  · norm_num at hp
  · norm_num at hsmall

set_option maxHeartbeats 550000 in
private theorem source_79 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 1) (hd : 79 ∣ p + 1)
    (hm : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → 79 ≤ q)
    (hp13 : p ≠ 13) (hp19 : p ≠ 19) (h13 : ¬ 13 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1)
    (hsq : ¬ 79 * 79 ∣ p + 1)
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1) :
    p = 157 ∨ 631 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ : ∃ j, k = 6*j+2 := by
    simpa using quotient_pattern hp3 (hp.odd_of_ne_two hp2)
      (by decide : 79 % 2 = 1) (by decide) hk
  have hsmall : p < 631 := hlt.2
  have hjb : j < 2 := by
    clear * - hk hj hsmall
    omega
  obtain rfl : p = 79 * (6*j+2) - 1 := by
    clear * - hk hj
    omega
  clear hk hj hp3
  have hj0 : 0 ≤ j := Nat.zero_le _
  interval_cases j using hj0, hjb
  · exact hlt.1 rfl
  · norm_num at hsmall

set_option maxHeartbeats 550000 in
private theorem source_127 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 1) (hd : 127 ∣ p + 1)
    (hm : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → 127 ≤ q)
    (hp13 : p ≠ 13) (hp19 : p ≠ 19) (h13 : ¬ 13 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1)
    (hsq : ¬ 127 * 127 ∣ p + 1)
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1) :
    4063 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ : ∃ j, k = 6*j+2 := by
    simpa using quotient_pattern hp3 (hp.odd_of_ne_two hp2)
      (by decide : 127 % 2 = 1) (by decide) hk
  have hsmall : p < 4063 := hlt
  have hjb : j < 6 := by
    clear * - hk hj hsmall
    omega
  obtain rfl : p = 127 * (6*j+2) - 1 := by
    clear * - hk hj
    omega
  clear hk hj hp3
  have hj0 : 0 ≤ j := Nat.zero_le _
  interval_cases j using hj0, hjb
  · norm_num at hp
  · norm_num at hp
  · exact (by decide : ¬ 127 ≤ 7) (hm 7 (by norm_num) (by decide) (by decide) (by decide))
  · exact (by decide : ¬ 127 ≤ 5) (hm 5 (by norm_num) (by decide) (by decide) (by decide))
  · exact h13 (by decide)
  · norm_num at hsmall

set_option maxHeartbeats 550000 in
private theorem source_157 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 1) (hd : 157 ∣ p + 1)
    (hm : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → 157 ≤ q)
    (hp13 : p ≠ 13) (hp19 : p ≠ 19) (h13 : ¬ 13 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1)
    (hsq : ¬ 157 * 157 ∣ p + 1)
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1) :
    p = 313 ∨ 5023 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ : ∃ j, k = 6*j+2 := by
    simpa using quotient_pattern hp3 (hp.odd_of_ne_two hp2)
      (by decide : 157 % 2 = 1) (by decide) hk
  have hsmall : p < 5023 := hlt.2
  have hjb : j < 6 := by
    clear * - hk hj hsmall
    omega
  obtain rfl : p = 157 * (6*j+2) - 1 := by
    clear * - hk hj
    omega
  clear hk hj hp3
  have hj0 : 0 ≤ j := Nat.zero_le _
  interval_cases j using hj0, hjb
  · exact hlt.1 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hsmall

set_option maxHeartbeats 550000 in
private theorem source_223 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 1) (hd : 223 ∣ p + 1)
    (hm : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → 223 ≤ q)
    (hp13 : p ≠ 13) (hp19 : p ≠ 19) (h13 : ¬ 13 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1)
    (hsq : ¬ 223 * 223 ∣ p + 1)
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1) :
    1783 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ : ∃ j, k = 6*j+2 := by
    simpa using quotient_pattern hp3 (hp.odd_of_ne_two hp2)
      (by decide : 223 % 2 = 1) (by decide) hk
  have hsmall : p < 1783 := hlt
  have hjb : j < 2 := by
    clear * - hk hj hsmall
    omega
  obtain rfl : p = 223 * (6*j+2) - 1 := by
    clear * - hk hj
    omega
  clear hk hj hp3
  have hj0 : 0 ≤ j := Nat.zero_le _
  interval_cases j using hj0, hjb
  · norm_num at hp
  · norm_num at hsmall

set_option maxHeartbeats 550000 in
private theorem source_313 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 1) (hd : 313 ∣ p + 1)
    (hm : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → 313 ≤ q)
    (hp13 : p ≠ 13) (hp19 : p ≠ 19) (h13 : ¬ 13 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1)
    (hsq : ¬ 313 * 313 ∣ p + 1)
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1) :
    2503 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ : ∃ j, k = 6*j+2 := by
    simpa using quotient_pattern hp3 (hp.odd_of_ne_two hp2)
      (by decide : 313 % 2 = 1) (by decide) hk
  have hsmall : p < 2503 := hlt
  have hjb : j < 2 := by
    clear * - hk hj hsmall
    omega
  obtain rfl : p = 313 * (6*j+2) - 1 := by
    clear * - hk hj
    omega
  clear hk hj hp3
  have hj0 : 0 ≤ j := Nat.zero_le _
  interval_cases j using hj0, hjb
  · norm_num at hp
  · norm_num at hsmall

set_option maxHeartbeats 550000 in
private theorem source_487 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 1) (hd : 487 ∣ p + 1)
    (hm : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → 487 ≤ q)
    (hp13 : p ≠ 13) (hp19 : p ≠ 19) (h13 : ¬ 13 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1)
    (hsq : ¬ 487 * 487 ∣ p + 1)
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1) :
    15583 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ : ∃ j, k = 6*j+2 := by
    simpa using quotient_pattern hp3 (hp.odd_of_ne_two hp2)
      (by decide : 487 % 2 = 1) (by decide) hk
  have hsmall : p < 15583 := hlt
  have hjb : j < 6 := by
    clear * - hk hj hsmall
    omega
  obtain rfl : p = 487 * (6*j+2) - 1 := by
    clear * - hk hj
    omega
  clear hk hj hp3
  have hj0 : 0 ≤ j := Nat.zero_le _
  interval_cases j using hj0, hjb
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact (by decide : ¬ 487 ≤ 5) (hm 5 (by norm_num) (by decide) (by decide) (by decide))
  · norm_num at hp
  · norm_num at hsmall

private theorem mod_three {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h : ¬ 3 ∣ p + 1) :
    p % 3 = 1 := by
  have h0 : p % 3 ≠ 0 := fun hx => hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp
    (Nat.dvd_of_mod_eq_zero hx)).symm
  have h2 : p % 3 ≠ 2 := fun hx => h (Nat.dvd_of_mod_eq_zero (by omega))
  omega

private theorem weight_finish {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : 24 ≤ a) (he : 2 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (β : ℕ → ℚ) (hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({257} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hsmall : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hexact : (1 + 1 / (2 : ℚ) ^ 11) * (((1 + 257^2 : ℕ) : ℚ) / ((257^2 : ℕ) : ℚ)) *
      ((β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
      ((257 : ℚ)^2 / ((257 : ℚ)^2 - 3) * (4112 / 4110 * (8224 / 8222)))) < 2) :
    False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨L, hLP, hleaf, heuler⟩ := master_gen hP hK (by positivity) E β hβ hstep
  have htype : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hβ x (hLP hx)).1
  let C := β 3 * β 7 * β 31 * β 127 * (2048 / 2047)
  let Z := (257 : ℚ)^2 / ((257 : ℚ)^2 - 3) * (4112 / 4110 * (8224 / 8222))
  have hC : ∏ x ∈ L.filter (fun x => ¬ 257 ∣ x + 1), β x ≤ C := by
    apply mersenne_bound
    · exact fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hx, hxz⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (htype x hx c hc h2 hd ▸ hd))
    · exact fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, (hβ x (hLP (Finset.mem_filter.mp hx).1)).2⟩
    · exact hsmall
  have hZ' := zleaves_one (z := 257) (s := 5) (q0 := 4111) hz (by norm_num) (by norm_num)
    (fun k hk hk5 hp => by interval_cases k <;> first | rfl | (norm_num at hp))
    (fun x hx => hP x (hLP hx)) htype
  have hZ : ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x ≤ Z := by
    have hZ'' : ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ Z := by
      norm_num [Z] at hZ' ⊢
      exact hZ'
    apply le_trans ?_ hZ''
    exact Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (hβ x (hLP (Finset.mem_filter.mp hx).1)).2)
  have hC0 : 0 ≤ C := by
    obtain ⟨h3,h7,h31,h127⟩ := hsmall
    have h3p := zero_le_one.trans h3
    have h7p := zero_le_one.trans h7
    have h31p := zero_le_one.trans h31
    have h127p := zero_le_one.trans h127
    positivity
  have hZ0 : 0 ≤ ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x :=
    Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hprod : ∏ x ∈ L, β x ≤ C * Z := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hC hZ hZ0 hC0
  apply pinned_close (C := C) (Z := Z) (by omega : 11 ≤ a)
    (heuler.trans (mul_le_mul_of_nonneg_left hprod (by positivity)))
    (by positivity) (kk_le (by norm_num : 1 ≤ 257) (le_refl 257) he)
    hC0
  · dsimp [Z]
    positivity
  · exact le_refl Z
  · exact hexact

set_option maxHeartbeats 1000000 in
private theorem noMiddlePrimes {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : 24 ≤ a) (he : 2 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∈ P) (h13 : 13 ∉ P) (h19 : 19 ∉ P) : False := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨source_mem, _, uniq, _, _, no_square, _, _⟩ := facts hP hK E
  have only_five (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p + 1) : p = 5 :=
    uniq 3 (by norm_num) (by decide) (by decide) p hp 5 h5 hd (by decide)
  have hmod (p : ℕ) (hp : p ∈ P) (h3 : p ≠ 3) (h5p : p ≠ 5) : p % 3 = 1 :=
    mod_three (hP p hp).1 h3 (fun hd => h5p (only_five p hp hd))
  have hbad (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
      (hq3 : q % 3 = 2) (hq5 : q ≠ 5) (hd : q ∣ p + 1) : False := by
    have hqP := source_mem q hq hq2 (by simpa using hq257) p hp hd
    have hq_3 : q ≠ 3 := by omega
    have := hmod q hqP hq_3 hq5
    omega
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 2048 / 1251
    else if x = 5 then 512 / 417
    else if x = 7 then 1024 / 891
    else if x = 31 then 8192 / 7791
    else if x = 61 then 7936 / 7791
    else if x = 79 then 1280 / 1251
    else if x = 127 then 2048 / 2031
    else if x = 157 then 1264 / 1251
    else if x = 223 then 896 / 891
    else if x = 313 then 1256 / 1251
    else if x = 487 then 7808 / 7791
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h : p ∈ ({3, 5, 7, 31, 61, 79, 127, 157, 223, 313, 487} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [β]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      unfold β
      simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  refine weight_finish hP ha he E β hβ ?_ (by norm_num [β]) (by norm_num [β])
  intro p hp c hc hd hl hne
  have hs : c ∈ ({3, 5, 7, 31, 61, 79, 127, 157, 223, 313, 487} : Finset ℕ) := by
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    apply hne
    unfold β
    simp only [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1,
      hn.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.1,
      hn.2.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [only_five p hp hd]
    norm_num [β]
  · have hcase := source_5 (hP p hp).1 (hP p hp).2 (hmod p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)) hd
      (fun r hr hr2 hz hrp => hl r hr hr2 (by simpa using hz) hrp)
      (fun hc => h13 (hc ▸ hp)) (fun hc => h19 (hc ▸ hp))
      (fun hd13 => h13 (source_mem 13 (by norm_num) (by decide) (by decide) p hp hd13))
      (fun hd19 => h19 (source_mem 19 (by norm_num) (by decide) (by decide) p hp hd19))
      (no_square _ (by norm_num) (by decide) (by decide) p hp) (hbad p hp)
    rcases hcase with rfl | hf
    · norm_num [β]
    · exact far_step (N := 139) (by decide) hf (hβ p hp).2 (by norm_num [β])
  · have hcase := source_7 (hP p hp).1 (hP p hp).2 (hmod p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)) hd
      (fun r hr hr2 hz hrp => hl r hr hr2 (by simpa using hz) hrp)
      (fun hc => h13 (hc ▸ hp)) (fun hc => h19 (hc ▸ hp))
      (fun hd13 => h13 (source_mem 13 (by norm_num) (by decide) (by decide) p hp hd13))
      (fun hd19 => h19 (source_mem 19 (by norm_num) (by decide) (by decide) p hp hd19))
      (no_square _ (by norm_num) (by decide) (by decide) p hp) (hbad p hp)
    rcases hcase with rfl | hf
    · norm_num [β]
    · exact far_step (N := 433) (by decide) hf (hβ p hp).2 (by norm_num [β])
  · have hcase := source_31 (hP p hp).1 (hP p hp).2 (hmod p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)) hd
      (fun r hr hr2 hz hrp => hl r hr hr2 (by simpa using hz) hrp)
      (fun hc => h13 (hc ▸ hp)) (fun hc => h19 (hc ▸ hp))
      (fun hd13 => h13 (source_mem 13 (by norm_num) (by decide) (by decide) p hp hd13))
      (fun hd19 => h19 (source_mem 19 (by norm_num) (by decide) (by decide) p hp hd19))
      (no_square _ (by norm_num) (by decide) (by decide) p hp) (hbad p hp)
    rcases hcase with rfl | hf
    · norm_num [β]
    · exact far_step (N := 991) (by decide) hf (hβ p hp).2 (by norm_num [β])
  · have hcase := source_61 (hP p hp).1 (hP p hp).2 (hmod p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)) hd
      (fun r hr hr2 hz hrp => hl r hr hr2 (by simpa using hz) hrp)
      (fun hc => h13 (hc ▸ hp)) (fun hc => h19 (hc ▸ hp))
      (fun hd13 => h13 (source_mem 13 (by norm_num) (by decide) (by decide) p hp hd13))
      (fun hd19 => h19 (source_mem 19 (by norm_num) (by decide) (by decide) p hp hd19))
      (no_square _ (by norm_num) (by decide) (by decide) p hp) (hbad p hp)
    rcases hcase with rfl | hf
    · norm_num [β]
    · exact far_step (N := 1951) (by decide) hf (hβ p hp).2 (by norm_num [β])
  · have hcase := source_79 (hP p hp).1 (hP p hp).2 (hmod p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)) hd
      (fun r hr hr2 hz hrp => hl r hr hr2 (by simpa using hz) hrp)
      (fun hc => h13 (hc ▸ hp)) (fun hc => h19 (hc ▸ hp))
      (fun hd13 => h13 (source_mem 13 (by norm_num) (by decide) (by decide) p hp hd13))
      (fun hd19 => h19 (source_mem 19 (by norm_num) (by decide) (by decide) p hp hd19))
      (no_square _ (by norm_num) (by decide) (by decide) p hp) (hbad p hp)
    rcases hcase with rfl | hf
    · norm_num [β]
    · exact far_step (N := 631) (by decide) hf (hβ p hp).2 (by norm_num [β])
  · have hcase := source_127 (hP p hp).1 (hP p hp).2 (hmod p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)) hd
      (fun r hr hr2 hz hrp => hl r hr hr2 (by simpa using hz) hrp)
      (fun hc => h13 (hc ▸ hp)) (fun hc => h19 (hc ▸ hp))
      (fun hd13 => h13 (source_mem 13 (by norm_num) (by decide) (by decide) p hp hd13))
      (fun hd19 => h19 (source_mem 19 (by norm_num) (by decide) (by decide) p hp hd19))
      (no_square _ (by norm_num) (by decide) (by decide) p hp) (hbad p hp)
    exact far_step (N := 4063) (by decide) hcase (hβ p hp).2 (by norm_num [β])
  · have hcase := source_157 (hP p hp).1 (hP p hp).2 (hmod p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)) hd
      (fun r hr hr2 hz hrp => hl r hr hr2 (by simpa using hz) hrp)
      (fun hc => h13 (hc ▸ hp)) (fun hc => h19 (hc ▸ hp))
      (fun hd13 => h13 (source_mem 13 (by norm_num) (by decide) (by decide) p hp hd13))
      (fun hd19 => h19 (source_mem 19 (by norm_num) (by decide) (by decide) p hp hd19))
      (no_square _ (by norm_num) (by decide) (by decide) p hp) (hbad p hp)
    rcases hcase with rfl | hf
    · norm_num [β]
    · exact far_step (N := 5023) (by decide) hf (hβ p hp).2 (by norm_num [β])
  · have hcase := source_223 (hP p hp).1 (hP p hp).2 (hmod p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)) hd
      (fun r hr hr2 hz hrp => hl r hr hr2 (by simpa using hz) hrp)
      (fun hc => h13 (hc ▸ hp)) (fun hc => h19 (hc ▸ hp))
      (fun hd13 => h13 (source_mem 13 (by norm_num) (by decide) (by decide) p hp hd13))
      (fun hd19 => h19 (source_mem 19 (by norm_num) (by decide) (by decide) p hp hd19))
      (no_square _ (by norm_num) (by decide) (by decide) p hp) (hbad p hp)
    exact far_step (N := 1783) (by decide) hcase (hβ p hp).2 (by norm_num [β])
  · have hcase := source_313 (hP p hp).1 (hP p hp).2 (hmod p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)) hd
      (fun r hr hr2 hz hrp => hl r hr hr2 (by simpa using hz) hrp)
      (fun hc => h13 (hc ▸ hp)) (fun hc => h19 (hc ▸ hp))
      (fun hd13 => h13 (source_mem 13 (by norm_num) (by decide) (by decide) p hp hd13))
      (fun hd19 => h19 (source_mem 19 (by norm_num) (by decide) (by decide) p hp hd19))
      (no_square _ (by norm_num) (by decide) (by decide) p hp) (hbad p hp)
    exact far_step (N := 2503) (by decide) hcase (hβ p hp).2 (by norm_num [β])
  · have hcase := source_487 (hP p hp).1 (hP p hp).2 (hmod p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)) hd
      (fun r hr hr2 hz hrp => hl r hr hr2 (by simpa using hz) hrp)
      (fun hc => h13 (hc ▸ hp)) (fun hc => h19 (hc ▸ hp))
      (fun hd13 => h13 (source_mem 13 (by norm_num) (by decide) (by decide) p hp hd13))
      (fun hd19 => h19 (source_mem 19 (by norm_num) (by decide) (by decide) p hp hd19))
      (no_square _ (by norm_num) (by decide) (by decide) p hp) (hbad p hp)
    exact far_step (N := 15583) (by decide) hcase (hβ p hp).2 (by norm_num [β])

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3.H3 := by
  refine ⟨0, ?_⟩
  intro n hn hS _ _ ha _ h5 _ h13 h19 _ _
  exfalso
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({257} : Finset ℕ))
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzd, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hzP := Nat.mem_primeFactors.mpr ⟨hz, hzd, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzP (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he : 2 ≤ n.factorization 257 :=
    (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 257).mpr rfl).2.2
  have h5P : 5 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn.2.ne'⟩⟩, by decide⟩
  have dvd_of_mem {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  exact noMiddlePrimes hP ha he E h5P (h13 ∘ dvd_of_mem) (h19 ∘ dvd_of_mem)

