import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2

-- Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H1
-- Proves uniformly that q <= 22000 for any prime q | n (q != 2, 5) with 3 | q + 1
-- when n is unitary perfect with unique repeated odd prime 5, e(5) = 4, and Even a, 128 <= a.
--
-- Proof outline:
-- Suppose q >= 22001. Since 3 in P (three_present), uniqueness of the prime p in P with 3 | p + 1
-- implies (1) the unique child of 3 is q >= 22001, so beta(3) <= (4/3) * (22002/22000), and
-- (2) every prime p in P with p < 22001 satisfies not (3 | p + 1).
-- Stripping the closed kernel chain F = {79, 157, 313} (from 1 + 5^4 = 2 * 313) yields exact
-- base ratio 1024/1000 and leaves at most 3 factors of 5 in P \ F.
-- Sharpening the parent trees for 7 (7 -> 13 -> 103 -> 823 -> >= 21397), 31 (31 -> 61 -> 487 -> >= 9739),
-- 127 (127 -> >= 1777), 19 (19 -> 37 -> 73 -> >= 1459), and 199 (199 -> 397 -> >= 5557) using
-- not (3 | p + 1) below 22001 gives total product <= 1.9951 < 2, contradiction.

namespace ProofH2R2H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen B_anti B_nonneg one_add_le_B
  mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup kill_v5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2 (three_present)

theorem strip_subset {m K K' : ℕ} {P F : Finset ℕ} (hFP : F ⊆ P)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (2 ^ m + 1) * (K' * ∏ p ∈ F, (p + 1)) * ∏ p ∈ P \ F, (p + 1) =
      2 ^ (m + 1) * (K * ∏ p ∈ F, p) * ∏ p ∈ P \ F, p := by
  rw [← Finset.prod_sdiff (f := fun p => p + 1) hFP,
      ← Finset.prod_sdiff (f := fun p => p) hFP] at E
  linarith

theorem hK_strip5 {F : Finset ℕ} (hFp : ∀ p ∈ F, p.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ 5 ^ 4 * ∏ p ∈ F, p → c ∈ insert 5 F := by
  intro c hc hd
  rcases (hc.dvd_mul).mp hd with h5 | hF
  · have heq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow h5)
    subst heq
    exact Finset.mem_insert_self 5 F
  · obtain ⟨p, hpF, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hF
    have heq := (Nat.prime_dvd_prime_iff_eq hc (hFp p hpF)).mp hcp
    subst heq
    exact Finset.mem_insert_of_mem hpF

theorem far_step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hbc : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hbc

theorem close_128 {m : ℕ} {KK R : ℚ} (hm : 128 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * R) (hKK : 0 ≤ KK) (hR : 0 ≤ R)
    (hnum : (1 + 1 / (2 : ℚ) ^ 30) * KK * R < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 30 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * R ≤ (1 + 1 / (2 : ℚ) ^ 30) * KK * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKK) hR
  linarith

-- Kept-parent lemmas (using not (3 | p + 1) for p < 22001).

theorem nx7 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h3 : p < 22001 → ¬ 3 ∣ p + 1) :
    p = 13 ∨ 41 ≤ p := by
  by_contra hcon; push Not at hcon
  have h3' := h3 (by omega)
  obtain ⟨k, hk⟩ := hd; have hklt : k < 6 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3' (by decide))

theorem nx13 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) (h3 : p < 22001 → ¬ 3 ∣ p + 1)
    (h7 : ¬ 7 ∣ p + 1) : p = 103 ∨ 337 ≤ p := by
  by_contra hcon; push Not at hcon
  have h3' := h3 (by omega)
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3' (by decide)) | (exact h7 (by decide))

theorem nx103 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1) (h3 : p < 22001 → ¬ 3 ∣ p + 1) :
    p = 823 ∨ 2059 ≤ p := by
  by_contra hcon; push Not at hcon
  have h3' := h3 (by omega)
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 103 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3' (by decide))

theorem nx823 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1) (h3 : p < 22001 → ¬ 3 ∣ p + 1) :
    21397 ≤ p := by
  by_contra hcon; push Not at hcon
  have h3' := h3 (by omega)
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 823 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3' (by decide))

theorem nx31 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (h3 : p < 22001 → ¬ 3 ∣ p + 1) :
    p = 61 ∨ 433 ≤ p := by
  by_contra hcon; push Not at hcon
  have h3' := h3 (by omega)
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3' (by decide))

theorem nx61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) (h3 : p < 22001 → ¬ 3 ∣ p + 1)
    (h7 : ¬ 7 ∣ p + 1) : p = 487 ∨ 1219 ≤ p := by
  by_contra hcon; push Not at hcon
  have h3' := h3 (by omega)
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3' (by decide)) | (exact h7 (by decide))

theorem nx487 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1) (h3 : p < 22001 → ¬ 3 ∣ p + 1) :
    9739 ≤ p := by
  by_contra hcon; push Not at hcon
  have h3' := h3 (by omega)
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 487 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3' (by decide))

theorem nx127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) (h3 : p < 22001 → ¬ 3 ∣ p + 1) :
    1777 ≤ p := by
  by_contra hcon; push Not at hcon
  have h3' := h3 (by omega)
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3' (by decide))

theorem nx19 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (h3 : p < 22001 → ¬ 3 ∣ p + 1) :
    p = 37 ∨ 151 ≤ p := by
  by_contra hcon; push Not at hcon
  have h3' := h3 (by omega)
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3' (by decide))

theorem nx37 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1) (h3 : p < 22001 → ¬ 3 ∣ p + 1) :
    p = 73 ∨ 739 ≤ p := by
  by_contra hcon; push Not at hcon
  have h3' := h3 (by omega)
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3' (by decide))

theorem nx73 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1) (h3 : p < 22001 → ¬ 3 ∣ p + 1)
    (h7 : ¬ 7 ∣ p + 1) : 1459 ≤ p := by
  by_contra hcon; push Not at hcon
  have h3' := h3 (by omega)
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 73 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3' (by decide)) | (exact h7 (by decide))

theorem nx199 {p : ℕ} (hp : p.Prime) (hd : 199 ∣ p + 1) (h3 : p < 22001 → ¬ 3 ∣ p + 1) :
    p = 397 ∨ 6367 ≤ p := by
  by_contra hcon; push Not at hcon
  have h3' := h3 (by omega)
  obtain ⟨k, hk⟩ := hd; have hklt : k < 32 := by omega
  obtain rfl : p = 199 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3' (by decide))

theorem nx397 {p : ℕ} (hp : p.Prime) (hd : 397 ∣ p + 1) (h3 : p < 22001 → ¬ 3 ∣ p + 1) :
    5557 ≤ p := by
  by_contra hcon; push Not at hcon
  have h3' := h3 (by omega)
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 397 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3' (by decide))

-- 5-leaf size lemmas (outside F = {79, 157, 313}).

theorem leaf5_j1_ge {q k : ℕ} (hqp : q.Prime) (hq19 : q ≠ 19) (hq79 : q ≠ 79)
    (hk1 : 1 ≤ k) (heq : q + 1 = 2 ^ k * 5) : 1279 ≤ q := by
  by_contra hlt
  have hk8 : k < 8 := by
    by_contra hge
    have hpow : 256 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 8 ≤ k))
    nlinarith
  have hq' : q = 2 ^ k * 5 - 1 := by omega
  rw [hq'] at hqp hq19 hq79
  interval_cases k <;> first | (norm_num at hqp; done) | (norm_num at hq19; done) | (norm_num at hq79; done)

theorem leaf5_j2_ge {q k : ℕ} (hqp : q.Prime) (hq199 : q ≠ 199)
    (hk1 : 1 ≤ k) (heq : q + 1 = 2 ^ k * 25) : 1279 ≤ q := by
  by_contra hlt
  have hk6 : k < 6 := by
    by_contra hge
    have hpow : 64 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 6 ≤ k))
    nlinarith
  have hq' : q = 2 ^ k * 25 - 1 := by omega
  rw [hq'] at hqp hq199
  interval_cases k <;> first | (norm_num at hqp; done) | (norm_num at hq199; done)

theorem leaf5_ge_199 {q k j : ℕ} (hqp : q.Prime) (hq19 : q ≠ 19) (hq79 : q ≠ 79)
    (hk1 : 1 ≤ k) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (heq : q + 1 = 2 ^ k * 5 ^ j) : 199 ≤ q := by
  rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
  · rw [pow_one] at heq
    exact (by norm_num : 199 ≤ 1279).trans (leaf5_j1_ge hqp hq19 hq79 hk1 heq)
  · by_cases h199 : q = 199
    · omega
    · exact (by norm_num : 199 ≤ 1279).trans (leaf5_j2_ge hqp h199 hk1 (by simpa using heq))
  · have h2 : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk1)
    have h125 : 5 ^ 3 = 125 := by norm_num
    rw [h125] at heq
    nlinarith

theorem bound_q_22000 {m q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hm : 128 ≤ m) (hqP : q ∈ P) (hq3 : 3 ∣ q + 1) : q ≤ 22000 := by
  by_contra hqgt
  have hq22 : 22001 ≤ q := by omega
  obtain ⟨F1, -, F3, -, -, -, F7, F8⟩ := facts hP (hK5 4) E
  have h313 : 313 ∈ P := F7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h313cl : ∀ p ∈ P, ¬ 313 ∣ p + 1 := F8 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h157 : 157 ∈ P := F1 157 (by norm_num) (by norm_num) (by decide) 313 h313 (by norm_num)
  have h157u : ∀ p ∈ P, 157 ∣ p + 1 → p = 313 := fun p hp hd =>
    F3 157 (by norm_num) (by norm_num) (by decide) p hp 313 h313 hd (by norm_num)
  have h79 : 79 ∈ P := F1 79 (by norm_num) (by norm_num) (by decide) 157 h157 (by norm_num)
  have h79u : ∀ p ∈ P, 79 ∣ p + 1 → p = 157 := fun p hp hd =>
    F3 79 (by norm_num) (by norm_num) (by decide) p hp 157 h157 hd (by norm_num)
  have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = q := fun p hp hd =>
    F3 3 Nat.prime_three (by norm_num) (by decide) p hp q hqP hd hq3
  have hno3_lt : ∀ p ∈ P, p < 22001 → ¬ 3 ∣ p + 1 := fun p hp hlt hd => by
    have := h3u p hp hd; omega
  set F : Finset ℕ := {79, 157, 313}
  have hFP : F ⊆ P := by
    intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hE' := strip_subset hFP E
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hFp : ∀ p ∈ F, p.Prime := by
    intro p hp; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hK0 : 0 < 5 ^ 4 * ∏ p ∈ F, p := by decide
  have hKK : ((((1 + 5 ^ 4) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((5 ^ 4 * ∏ p ∈ F, p : ℕ) : ℚ)) =
      1024 / 1000 := by
    have hnum : (1 + 5 ^ 4) * ∏ p ∈ F, (p + 1) = 626 * (80 * 158 * 314) := by decide
    have hden : 5 ^ 4 * ∏ p ∈ F, p = 625 * (79 * 157 * 313) := by decide
    rw [hnum, hden]; norm_num
  -- Remaining 5-valuation sum outside F is at most 3 (since 79 + 1 = 80 uses 1 of 4).
  have hv5_sum : ∀ S : Finset ℕ, S ⊆ P \ F → ∑ p ∈ S, padicValNat 5 (p + 1) ≤ 3 := by
    intro S hSP
    by_contra hgt
    have h79nS : 79 ∉ S := fun h => (Finset.mem_sdiff.mp (hSP h)).2 (by simp [F])
    have hS5 : 5 ^ (∑ p ∈ S, padicValNat 5 (p + 1)) ∣ ∏ p ∈ S, (p + 1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_padicValNat_dvd
    have h79_5 : 5 ∣ 79 + 1 := by norm_num
    have hmul : 5 ^ (1 + ∑ p ∈ S, padicValNat 5 (p + 1)) ∣ ∏ p ∈ insert 79 S, (p + 1) := by
      rw [Finset.prod_insert h79nS, pow_add, pow_one]
      exact mul_dvd_mul h79_5 hS5
    have h5_5 : 5 ^ 5 ∣ ∏ p ∈ insert 79 S, (p + 1) :=
      (pow_dvd_pow 5 (by omega : 5 ≤ 1 + ∑ p ∈ S, padicValNat 5 (p + 1))).trans hmul
    have hinsP : insert 79 S ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact h79
      · exact (Finset.mem_sdiff.mp (hSP hxS)).1
    exact kill_v5 hP h5P E (one_dvd _) hinsP (dvd_mul_of_dvd_right h5_5 _)
  -- Sharpened weights for {3, 7, 13, 103, 823, 31, 61, 487, 127, 19, 37, 73, 199, 397}.
  let b3 : ℚ := (4 / 3) * (22002 / 22000)
  let b823 : ℚ := (824 / 823) * (21398 / 21396)
  let b103 : ℚ := (104 / 103) * b823
  let b13 : ℚ := (14 / 13) * b103
  let b7 : ℚ := (8 / 7) * b13
  let b487 : ℚ := (488 / 487) * (9740 / 9738)
  let b61 : ℚ := (62 / 61) * b487
  let b31 : ℚ := (32 / 31) * b61
  let b127 : ℚ := (128 / 127) * (1778 / 1776)
  let b73 : ℚ := (74 / 73) * (1460 / 1458)
  let b37 : ℚ := (38 / 37) * b73
  let b19 : ℚ := (20 / 19) * b37
  let b397 : ℚ := (398 / 397) * (5558 / 5556)
  let b199 : ℚ := (200 / 199) * b397
  let β : ℕ → ℚ := fun x =>
    if x = 3 then b3
    else if x = 7 then b7
    else if x = 13 then b13
    else if x = 103 then b103
    else if x = 823 then b823
    else if x = 31 then b31
    else if x = 61 then b61
    else if x = 487 then b487
    else if x = 127 then b127
    else if x = 19 then b19
    else if x = 37 then b37
    else if x = 73 then b73
    else if x = 199 then b199
    else if x = 397 then b397
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P \ F, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; simp only [β]; norm_num [b3]
    by_cases e7 : p = 7; · subst e7; simp only [β]; norm_num [b7, b13, b103, b823]
    by_cases e13 : p = 13; · subst e13; simp only [β]; norm_num [b13, b103, b823]
    by_cases e103 : p = 103; · subst e103; simp only [β]; norm_num [b103, b823]
    by_cases e823 : p = 823; · subst e823; simp only [β]; norm_num [b823]
    by_cases e31 : p = 31; · subst e31; simp only [β]; norm_num [b31, b61, b487]
    by_cases e61 : p = 61; · subst e61; simp only [β]; norm_num [b61, b487]
    by_cases e487 : p = 487; · subst e487; simp only [β]; norm_num [b487]
    by_cases e127 : p = 127; · subst e127; simp only [β]; norm_num [b127]
    by_cases e19 : p = 19; · subst e19; simp only [β]; norm_num [b19, b37, b73]
    by_cases e37 : p = 37; · subst e37; simp only [β]; norm_num [b37, b73]
    by_cases e73 : p = 73; · subst e73; simp only [β]; norm_num [b73]
    by_cases e199 : p = 199; · subst e199; simp only [β]; norm_num [b199, b397]
    by_cases e397 : p = 397; · subst e397; simp only [β]; norm_num [b397]
    simp only [β, if_neg e3, if_neg e7, if_neg e13, if_neg e103, if_neg e823, if_neg e31,
      if_neg e61, if_neg e487, if_neg e127, if_neg e19, if_neg e37, if_neg e73, if_neg e199, if_neg e397]
    exact ⟨one_add_le_B (hP' p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P \ F, ∀ c ∈ P \ F, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 5 F → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP' p hp).1
    have hwp := (hBd p hp).2
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    have h3p : p < 22001 → ¬ 3 ∣ p + 1 := hno3_lt p hpP
    have hcases : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨
        c = 487 ∨ c = 127 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 199 ∨ c = 397 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5,
        if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11, if_neg c12,
        if_neg c13, if_neg c14])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show β 3 = b3 by simp [β]]
      have hp22 : 22001 ≤ p := by rw [h3u p hpP hd]; exact hq22
      exact far_step (c := 3) (N := 22001) (by norm_num) hp22 hwp (by norm_num [b3])
    · rw [show β 7 = b7 by simp [β]]
      rcases nx7 hpp hd h3p with rfl | hfar
      · rw [show β 13 = b13 by simp [β]]; norm_num [b7, b13, b103, b823]
      · exact far_step (c := 7) (N := 41) (by norm_num) hfar hwp (by norm_num [b7, b13, b103, b823])
    · rw [show β 13 = b13 by simp [β]]
      have h7n : ¬ 7 ∣ p + 1 := fun h7d => by
        have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
      rcases nx13 hpp hd h3p h7n with rfl | hfar
      · rw [show β 103 = b103 by simp [β]]; norm_num [b13, b103, b823]
      · exact far_step (c := 13) (N := 337) (by norm_num) hfar hwp (by norm_num [b13, b103, b823])
    · rw [show β 103 = b103 by simp [β]]
      rcases nx103 hpp hd h3p with rfl | hfar
      · rw [show β 823 = b823 by simp [β]]; norm_num [b103, b823]
      · exact far_step (c := 103) (N := 2059) (by norm_num) hfar hwp (by norm_num [b103, b823])
    · rw [show β 823 = b823 by simp [β]]
      exact far_step (c := 823) (N := 21397) (by norm_num) (nx823 hpp hd h3p) hwp (by norm_num [b823])
    · rw [show β 31 = b31 by simp [β]]
      rcases nx31 hpp hd h3p with rfl | hfar
      · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61, b487]
      · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b31, b61, b487])
    · rw [show β 61 = b61 by simp [β]]
      have h7n : ¬ 7 ∣ p + 1 := fun h7d => by
        have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
      rcases nx61 hpp hd h3p h7n with rfl | hfar
      · rw [show β 487 = b487 by simp [β]]; norm_num [b61, b487]
      · exact far_step (c := 61) (N := 1219) (by norm_num) hfar hwp (by norm_num [b61, b487])
    · rw [show β 487 = b487 by simp [β]]
      exact far_step (c := 487) (N := 9739) (by norm_num) (nx487 hpp hd h3p) hwp (by norm_num [b487])
    · rw [show β 127 = b127 by simp [β]]
      exact far_step (c := 127) (N := 1777) (by norm_num) (nx127 hpp hd h3p) hwp (by norm_num [b127])
    · rw [show β 19 = b19 by simp [β]]
      rcases nx19 hpp hd h3p with rfl | hfar
      · rw [show β 37 = b37 by simp [β]]; norm_num [b19, b37, b73]
      · exact far_step (c := 19) (N := 151) (by norm_num) hfar hwp (by norm_num [b19, b37, b73])
    · rw [show β 37 = b37 by simp [β]]
      rcases nx37 hpp hd h3p with rfl | hfar
      · rw [show β 73 = b73 by simp [β]]; norm_num [b37, b73]
      · exact far_step (c := 37) (N := 739) (by norm_num) hfar hwp (by norm_num [b37, b73])
    · rw [show β 73 = b73 by simp [β]]
      have h7n : ¬ 7 ∣ p + 1 := fun h7d => by
        have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
      exact far_step (c := 73) (N := 1459) (by norm_num) (nx73 hpp hd h3p h7n) hwp (by norm_num [b73])
    · rw [show β 199 = b199 by simp [β]]
      rcases nx199 hpp hd h3p with rfl | hfar
      · rw [show β 397 = b397 by simp [β]]; norm_num [b199, b397]
      · exact far_step (c := 199) (N := 6367) (by norm_num) hfar hwp (by norm_num [b199, b397])
    · rw [show β 397 = b397 by simp [β]]
      exact far_step (c := 397) (N := 5557) (by norm_num) (nx397 hpp hd h3p) hwp (by norm_num [b397])
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen hP' (hK_strip5 hFp) hK0 hE' β hBd h4β
  have hleaf5 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5 := by
    intro q hq c hc h2 hd
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp (hLP' hq)
    have hmem := hLleaf q hq c hc h2 hd
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hmem hqF
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (h79u q hqP hd) (fun he => hqF (by simp [he]))
    · exact absurd (h157u q hqP hd) (fun he => hqF (by simp [he]))
    · exact absurd hd (h313cl q hqP)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP' hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x ≤ (b3 * b7 * b31 * b127) * (2048 / 2047) := by
    have h := mersenne_bound β (L.filter (fun x => ¬ 5 ∣ x + 1))
      (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hn5⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn5 (hleaf5 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, (hBd x (hLP' (Finset.mem_filter.mp hx).1)).2⟩)
      (by simp only [β]; norm_num [b3, b7, b13, b103, b823, b31, b61, b487, b127])
    have hβ3 : β 3 = b3 := by simp [β]
    have hβ7 : β 7 = b7 := by simp [β]
    have hβ31 : β 31 = b31 := by simp [β]
    have hβ127 : β 127 = b127 := by simp [β]
    rw [hβ3, hβ7, hβ31, hβ127] at h
    linarith
  -- Bound the 5-leaves in L: sum of v_5(x + 1) <= 3 -> product <= b19 * b199.
  have hZ : ∏ x ∈ L.filter (fun x => 5 ∣ x + 1), β x ≤ b19 * b199 := by
    set S := L.filter (fun x => 5 ∣ x + 1)
    have hSP : S ⊆ P \ F := (Finset.filter_subset _ _).trans hLP'
    have hS5 : ∀ x ∈ S, 5 ∣ x + 1 := fun x hx => (Finset.mem_filter.mp hx).2
    have hsum3 : ∑ x ∈ S, padicValNat 5 (x + 1) ≤ 3 := hv5_sum S hSP
    haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hv1 : ∀ x ∈ S, 1 ≤ padicValNat 5 (x + 1) := fun x hx =>
      one_le_padicValNat_of_dvd (Nat.succ_ne_zero x) (hS5 x hx)
    have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ j ≤ 3 ∧ j = padicValNat 5 (x + 1) ∧
        x + 1 = 2 ^ k * 5 ^ j := by
      intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      have hxPF := hLP' hxL
      obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 5) (by omega)
        (hleaf5 x hxL)
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have hodd : Odd x := (hP' x hxPF).1.odd_of_ne_two (hP' x hxPF).2
        have h5o : Odd (5 ^ j) := Odd.pow (by decide)
        rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at h5o
        rcases hodd with ⟨u, hu⟩; rcases h5o with ⟨v, hv⟩; omega
      have hv_eq : padicValNat 5 (x + 1) = j := by
        rw [hkj, padicValNat.mul (by positivity) (by positivity),
          padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
              (Nat.prime_five.dvd_of_dvd_pow hd); omega),
          zero_add, padicValNat.prime_pow]
      have hj1 : 1 ≤ j := hv_eq ▸ hv1 x hx
      have hj3 : j ≤ 3 := by
        have hle := Finset.single_le_sum (f := fun y => padicValNat 5 (y + 1)) (fun _ _ => Nat.zero_le _) hx
        omega
      exact ⟨k, j, hk1, hj1, hj3, hv_eq.symm, hkj⟩
    by_cases h19S : 19 ∈ S
    · rw [← Finset.mul_prod_erase S β h19S, show β 19 = b19 by simp [β]]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num [b19, b37, b73])
      have hv19 : padicValNat 5 (19 + 1) = 1 := by
        rw [show 19 + 1 = 5 ^ 1 * 4 by norm_num, padicValNat.mul (by positivity) (by decide),
          padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide), add_zero]
      have hsum2 : ∑ x ∈ S.erase 19, padicValNat 5 (x + 1) ≤ 2 := by
        have := Finset.add_sum_erase S (fun x => padicValNat 5 (x + 1)) h19S
        omega
      by_cases h199S : 199 ∈ S.erase 19
      · have hv199 : padicValNat 5 (199 + 1) = 2 := by
          rw [show 199 + 1 = 5 ^ 2 * 8 by norm_num, padicValNat.mul (by positivity) (by decide),
            padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide), add_zero]
        have heq : S.erase 19 = {199} := by
          ext x; simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hne
            have hmem2 : x ∈ (S.erase 19).erase 199 := Finset.mem_erase.mpr ⟨hne, hx⟩
            have h1 := hv1 x (Finset.mem_of_mem_erase hx)
            have hle := Finset.single_le_sum (f := fun y => padicValNat 5 (y + 1))
              (fun _ _ => Nat.zero_le _) hmem2
            have hsplit := Finset.add_sum_erase (S.erase 19) (fun y => padicValNat 5 (y + 1)) h199S
            omega
          · rintro rfl; exact h199S
        rw [heq, Finset.prod_singleton, show β 199 = b199 by simp [β]]
      · have hcard2 : (S.erase 19).card ≤ 2 := by
          have h1 : (S.erase 19).card = ∑ _ ∈ S.erase 19, 1 := by simp
          have h2 : ∑ _ ∈ S.erase 19, 1 ≤ ∑ x ∈ S.erase 19, padicValNat 5 (x + 1) :=
            Finset.sum_le_sum fun x hx => hv1 x (Finset.mem_of_mem_erase hx)
          omega
        have hle_each : ∀ x ∈ S.erase 19, β x ≤ 1280 / 1278 := by
          intro x hx
          have hxS := Finset.mem_of_mem_erase hx
          have hx19 : x ≠ 19 := Finset.ne_of_mem_erase hx
          have hx199 : x ≠ 199 := fun he => h199S (he ▸ hx)
          have hx79 : x ≠ 79 := fun he => (Finset.mem_sdiff.mp (hSP hxS)).2 (by simp [F, he])
          obtain ⟨k, j, hk1, hj1, -, hjv, hkj⟩ := hform x hxS
          have hj2 : j ≤ 2 := by
            have hle := Finset.single_le_sum (f := fun y => padicValNat 5 (y + 1))
              (fun _ _ => Nat.zero_le _) hx
            omega
          have hx1279 : 1279 ≤ x := by
            rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
            · exact leaf5_j1_ge (hP' x (hSP hxS)).1 hx19 hx79 hk1 (by simpa using hkj)
            · exact leaf5_j2_ge (hP' x (hSP hxS)).1 hx199 hk1 (by simpa using hkj)
          exact (hBd x (hSP hxS)).2.trans ((B_anti (by norm_num) hx1279).trans (by norm_num))
        have hprod := Finset.prod_le_prod
          (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le) hle_each
        rw [Finset.prod_const] at hprod
        exact hprod.trans ((pow_le_pow_right₀ (by norm_num) hcard2).trans (by norm_num [b199, b397]))
    · have hcard3 : S.card ≤ 3 := by
        have h1 : S.card = ∑ _ ∈ S, 1 := by simp
        have h2 : ∑ _ ∈ S, 1 ≤ ∑ x ∈ S, padicValNat 5 (x + 1) :=
          Finset.sum_le_sum fun x hx => hv1 x hx
        omega
      have hle_each : ∀ x ∈ S, β x ≤ 200 / 198 := by
        intro x hx
        have hx19 : x ≠ 19 := fun he => h19S (he ▸ hx)
        have hx79 : x ≠ 79 := fun he => (Finset.mem_sdiff.mp (hSP hx)).2 (by simp [F, he])
        obtain ⟨k, j, hk1, hj1, hj3, -, hkj⟩ := hform x hx
        have hx199 := leaf5_ge_199 (hP' x (hSP hx)).1 hx19 hx79 hk1 hj1 hj3 hkj
        exact (hBd x (hSP hx)).2.trans ((B_anti (by norm_num) hx199).trans (by norm_num))
      have hprod := Finset.prod_le_prod
        (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) hle_each
      rw [Finset.prod_const] at hprod
      exact hprod.trans ((pow_le_pow_right₀ (by norm_num) hcard3).trans
        (by norm_num [b19, b37, b73, b199, b397]))
  have hX : ∏ x ∈ L, β x ≤ ((b3 * b7 * b31 * b127) * (2048 / 2047)) * (b19 * b199) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 5 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by norm_num [b3, b7, b13, b103, b823, b31, b61, b487, b127])
  have hmain' := hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  rw [hKK] at hmain'
  exact close_128 hm hmain' (by norm_num)
    (by norm_num [b3, b7, b13, b103, b823, b31, b61, b487, b127, b19, b37, b73, b199, b397])
    (by norm_num [b3, b7, b13, b103, b823, b31, b61, b487, b127, b19, b37, b73, b199, b397])

end ProofH2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2.H1 := by
  refine ⟨22000, fun n h hiff he _ h128 _ q hqp hqn hq2 hq5 hq3 => ?_⟩
  obtain ⟨hP, h5P, E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hiff
  rw [he] at E
  have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqn, h.2.ne'⟩⟩,
      by simp [hq5]⟩
  exact ProofH2R2H1.bound_q_22000 hP h5P E h128 hqP hq3
