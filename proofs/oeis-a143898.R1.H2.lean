import OMAReductions.R_oeis_a143898_R1
import Mathlib

namespace OMA_oeis_a143898_R1_H2

open OMA.S_oeis_a143898 Real

private def findDiv (m d : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if Nat.ble m d then false
    else if Nat.beq (m % d) 0 then true
    else findDiv m (d + 1) fuel

private lemma findDiv_sound (m d fuel : Nat) (h : findDiv m d fuel = true) (hd : 2 ≤ d) :
    ¬ m.Prime := by
  induction fuel generalizing d with
  | zero => simp [findDiv] at h
  | succ f ih =>
    unfold findDiv at h
    by_cases hle : m ≤ d
    · have hb : Nat.ble m d = true := Nat.ble_eq.mpr hle
      simp [hb] at h
    · have hb : Nat.ble m d = false := by
        cases hc : Nat.ble m d with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp hc) hle
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hmod : m % d = 0
      · intro hp
        have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
      · have hmb : Nat.beq (m % d) 0 = false := by
          cases hc : Nat.beq (m % d) 0 with
          | false => rfl
          | true => exact absurd (Nat.beq_eq.mp hc) hmod
        simp only [hmb, Bool.false_eq_true, ↓reduceIte] at h
        exact ih (d + 1) h (by omega)

private def checkGap (lo hi : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if Nat.ble hi lo then true
    else findDiv lo 2 40 && checkGap (lo + 1) hi fuel

private lemma checkGap_sound (lo hi fuel : Nat) (h : checkGap lo hi fuel = true)
    (hfuel : hi ≤ lo + fuel) : ∀ m, lo ≤ m → m < hi → ¬ m.Prime := by
  induction fuel generalizing lo with
  | zero => intro m h1 h2; omega
  | succ f ih =>
    unfold checkGap at h
    by_cases hle : hi ≤ lo
    · intro m h1 h2; omega
    · have hb : Nat.ble hi lo = false := by
        cases hc : Nat.ble hi lo with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp hc) hle
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      intro m h1 h2
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact findDiv_sound lo 2 40 h.1 (by omega)
      · exact ih (lo + 1) h.2 (by omega) m (by omega) h2

private lemma gap_no_prime (p q : Nat) (h : checkGap (p + 1) q (q - p) = true) :
    ∀ m, p < m → m < q → ¬ m.Prime :=
  fun m h1 h2 => checkGap_sound (p + 1) q (q - p) h (by omega) m (by omega) h2

private lemma not_primeInEveryInterval_of_gap {K : ℝ} (hK : PrimeInEveryInterval K)
    {n p q : ℕ} (hn : 1 ≤ n) (hgap : ∀ m, p < m → m < q → ¬ m.Prime)
    (hlo : (p : ℝ) ≤ (n : ℝ) ^ K) (hhi : ((n : ℝ) + 1) ^ K ≤ (q : ℝ)) : False := by
  obtain ⟨m, hm_prime, hm1, hm2⟩ := hK n hn
  have h1 : p < m := by
    have : (p : ℝ) < (m : ℝ) := lt_of_le_of_lt hlo hm1
    exact_mod_cast this
  have h2 : m < q := by
    have : (m : ℝ) < (q : ℝ) := lt_of_lt_of_le hm2 hhi
    exact_mod_cast this
  exact hgap m h1 h2 hm_prime

private lemma nat_rpow_ge_of_pow_le {n p a b : ℕ} (hn : 1 ≤ n) (hb : 0 < b)
    (hpow : p ^ b ≤ n ^ a) {K : ℝ} (hK : (a : ℝ) / (b : ℝ) ≤ K) :
    (p : ℝ) ≤ (n : ℝ) ^ K := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hstep1 : (p : ℝ) ^ (b : ℝ) ≤ ((n : ℝ) ^ ((a : ℝ) / (b : ℝ))) ^ (b : ℝ) := by
    rw [← rpow_mul hn_pos.le, div_mul_cancel₀ _ (ne_of_gt hb_pos)]
    rw [rpow_natCast, rpow_natCast]
    exact_mod_cast hpow
  have hstep2 : (p : ℝ) ≤ (n : ℝ) ^ ((a : ℝ) / (b : ℝ)) := by
    have hnn2 : (0 : ℝ) ≤ (n : ℝ) ^ ((a : ℝ) / (b : ℝ)) := rpow_nonneg hn_pos.le _
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hstep1 (rpow_lt_rpow hnn2 hgt hb_pos)
  exact le_trans hstep2 (rpow_le_rpow_of_exponent_le hn1 hK)

private lemma nat_rpow_le_of_pow_le {n q c d : ℕ} (hd : 0 < d)
    (hpow : (n + 1) ^ c ≤ q ^ d) {K : ℝ} (hK : K ≤ (c : ℝ) / (d : ℝ)) :
    ((n : ℝ) + 1) ^ K ≤ (q : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hstep1 : (((n : ℝ) + 1) ^ ((c : ℝ) / (d : ℝ))) ^ (d : ℝ) ≤ (q : ℝ) ^ (d : ℝ) := by
    rw [← rpow_mul hn_pos.le, div_mul_cancel₀ _ (ne_of_gt hd_pos)]
    rw [rpow_natCast, rpow_natCast]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [← hcast]
    exact_mod_cast hpow
  have hstep2 : ((n : ℝ) + 1) ^ ((c : ℝ) / (d : ℝ)) ≤ (q : ℝ) := by
    have hnn2 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hstep1 (rpow_lt_rpow hnn2 hgt hd_pos)
  exact le_trans (rpow_le_rpow_of_exponent_le hn1 hK) hstep2

private lemma checkAllGaps :
    checkGap (3 + 1) 5 (5 - 3) = true ∧
    checkGap (7 + 1) 11 (11 - 7) = true ∧
    checkGap (13 + 1) 17 (17 - 13) = true ∧
    checkGap (23 + 1) 29 (29 - 23) = true ∧
    checkGap (113 + 1) 127 (127 - 113) = true ∧
    checkGap (211 + 1) 223 (223 - 211) = true ∧
    checkGap (1129 + 1) 1151 (1151 - 1129) = true ∧
    checkGap (1327 + 1) 1361 (1361 - 1327) = true := by
  decide +kernel

private lemma hi_0 : 4 ^ 8 ≤ 5 ^ 7 := by decide +kernel
private lemma lo_1 : 7 ^ 7 ≤ 6 ^ 8 := by decide +kernel
private lemma hi_1 : 7 ^ 11 ≤ 11 ^ 9 := by decide +kernel
private lemma lo_2 : 7 ^ 9 ≤ 5 ^ 11 := by decide +kernel
private lemma hi_2 : 6 ^ 4 ≤ 11 ^ 3 := by decide +kernel
private lemma lo_3 : 13 ^ 3 ≤ 7 ^ 4 := by decide +kernel
private lemma hi_3 : 8 ^ 79 ≤ 17 ^ 58 := by decide +kernel
private lemma lo_4 : 23 ^ 58 ≤ 10 ^ 79 := by decide +kernel
private lemma hi_4 : 11 ^ 66 ≤ 29 ^ 47 := by decide +kernel
private lemma lo_5 : 7 ^ 47 ≤ 4 ^ 66 := by decide +kernel
private lemma hi_5 : 5 ^ 61 ≤ 11 ^ 41 := by decide +kernel
private lemma lo_6 : 113 ^ 41 ≤ 24 ^ 61 := by decide +kernel
private lemma hi_6 : 25 ^ 155 ≤ 127 ^ 103 := by decide +kernel
private lemma lo_7 : 1327 ^ 103 ≤ 119 ^ 155 := by decide +kernel
private lemma hi_7 : 120 ^ 104 ≤ 1361 ^ 69 := by decide +kernel
private lemma lo_8 : 211 ^ 69 ≤ 35 ^ 104 := by decide +kernel
private lemma hi_8 : 36 ^ 86 ≤ 223 ^ 57 := by decide +kernel
private lemma lo_9 : 23 ^ 57 ≤ 8 ^ 86 := by decide +kernel
private lemma hi_9 : 9 ^ 26 ≤ 29 ^ 17 := by decide +kernel
private lemma lo_10 : 113 ^ 17 ≤ 22 ^ 26 := by decide +kernel
private lemma hi_10 : 23 ^ 122 ≤ 127 ^ 79 := by decide +kernel
private lemma lo_11 : 211 ^ 79 ≤ 32 ^ 122 := by decide +kernel
private lemma hi_11 : 33 ^ 17 ≤ 223 ^ 11 := by decide +kernel
private lemma lo_12 : 1327 ^ 11 ≤ 105 ^ 17 := by decide +kernel
private lemma hi_12 : 106 ^ 82 ≤ 1361 ^ 53 := by decide +kernel
private lemma lo_13 : 1129 ^ 53 ≤ 94 ^ 82 := by decide +kernel

end OMA_oeis_a143898_R1_H2

theorem OMA.solution : OMA.R_oeis_a143898_R1.H2 := by
  intro K hK
  open OMA.S_oeis_a143898 OMA_oeis_a143898_R1_H2 Real in
  by_contra hlt
  push Not at hlt
  have hK_gt1 : (1 : ℝ) < K := by
    by_contra hle1
    push Not at hle1
    obtain ⟨p, hp, h1, h2⟩ := hK 1 (le_refl 1)
    have h2K : ((1 : ℕ) + 1 : ℝ) ^ K ≤ 2 := by
      have hstep : ((1 : ℕ) + 1 : ℝ) ^ K ≤ ((1 : ℕ) + 1 : ℝ) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) hle1
      rw [rpow_one] at hstep
      norm_num at hstep ⊢
      exact hstep
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  obtain ⟨g_3_5, g_7_11, g_13_17, g_23_29, g_113_127, g_211_223, g_1129_1151, g_1327_1361⟩ := checkAllGaps
  by_cases h0 : K ≤ (8 : ℝ) / (7 : ℝ)
  · exact not_primeInEveryInterval_of_gap hK (n := 3) (p := 3) (q := 5) (by omega) (gap_no_prime 3 5 g_3_5) (by
      calc ((3 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) ^ (1 : ℝ) := by simp
        _ ≤ ((3 : ℕ) : ℝ) ^ K := rpow_le_rpow_of_exponent_le (by norm_num) hK_gt1.le) (nat_rpow_le_of_pow_le (by omega) hi_0 h0)
  · push Not at h0
    by_cases h1 : K ≤ (11 : ℝ) / (9 : ℝ)
    · exact not_primeInEveryInterval_of_gap hK (n := 6) (p := 7) (q := 11) (by omega) (gap_no_prime 7 11 g_7_11) (nat_rpow_ge_of_pow_le (by omega) (by omega) lo_1 h0.le) (nat_rpow_le_of_pow_le (by omega) hi_1 h1)
    · push Not at h1
      by_cases h2 : K ≤ (4 : ℝ) / (3 : ℝ)
      · exact not_primeInEveryInterval_of_gap hK (n := 5) (p := 7) (q := 11) (by omega) (gap_no_prime 7 11 g_7_11) (nat_rpow_ge_of_pow_le (by omega) (by omega) lo_2 h1.le) (nat_rpow_le_of_pow_le (by omega) hi_2 h2)
      · push Not at h2
        by_cases h3 : K ≤ (79 : ℝ) / (58 : ℝ)
        · exact not_primeInEveryInterval_of_gap hK (n := 7) (p := 13) (q := 17) (by omega) (gap_no_prime 13 17 g_13_17) (nat_rpow_ge_of_pow_le (by omega) (by omega) lo_3 h2.le) (nat_rpow_le_of_pow_le (by omega) hi_3 h3)
        · push Not at h3
          by_cases h4 : K ≤ (66 : ℝ) / (47 : ℝ)
          · exact not_primeInEveryInterval_of_gap hK (n := 10) (p := 23) (q := 29) (by omega) (gap_no_prime 23 29 g_23_29) (nat_rpow_ge_of_pow_le (by omega) (by omega) lo_4 h3.le) (nat_rpow_le_of_pow_le (by omega) hi_4 h4)
          · push Not at h4
            by_cases h5 : K ≤ (61 : ℝ) / (41 : ℝ)
            · exact not_primeInEveryInterval_of_gap hK (n := 4) (p := 7) (q := 11) (by omega) (gap_no_prime 7 11 g_7_11) (nat_rpow_ge_of_pow_le (by omega) (by omega) lo_5 h4.le) (nat_rpow_le_of_pow_le (by omega) hi_5 h5)
            · push Not at h5
              by_cases h6 : K ≤ (155 : ℝ) / (103 : ℝ)
              · exact not_primeInEveryInterval_of_gap hK (n := 24) (p := 113) (q := 127) (by omega) (gap_no_prime 113 127 g_113_127) (nat_rpow_ge_of_pow_le (by omega) (by omega) lo_6 h5.le) (nat_rpow_le_of_pow_le (by omega) hi_6 h6)
              · push Not at h6
                by_cases h7 : K ≤ (104 : ℝ) / (69 : ℝ)
                · exact not_primeInEveryInterval_of_gap hK (n := 119) (p := 1327) (q := 1361) (by omega) (gap_no_prime 1327 1361 g_1327_1361) (nat_rpow_ge_of_pow_le (by omega) (by omega) lo_7 h6.le) (nat_rpow_le_of_pow_le (by omega) hi_7 h7)
                · push Not at h7
                  by_cases h8 : K ≤ (86 : ℝ) / (57 : ℝ)
                  · exact not_primeInEveryInterval_of_gap hK (n := 35) (p := 211) (q := 223) (by omega) (gap_no_prime 211 223 g_211_223) (nat_rpow_ge_of_pow_le (by omega) (by omega) lo_8 h7.le) (nat_rpow_le_of_pow_le (by omega) hi_8 h8)
                  · push Not at h8
                    by_cases h9 : K ≤ (26 : ℝ) / (17 : ℝ)
                    · exact not_primeInEveryInterval_of_gap hK (n := 8) (p := 23) (q := 29) (by omega) (gap_no_prime 23 29 g_23_29) (nat_rpow_ge_of_pow_le (by omega) (by omega) lo_9 h8.le) (nat_rpow_le_of_pow_le (by omega) hi_9 h9)
                    · push Not at h9
                      by_cases h10 : K ≤ (122 : ℝ) / (79 : ℝ)
                      · exact not_primeInEveryInterval_of_gap hK (n := 22) (p := 113) (q := 127) (by omega) (gap_no_prime 113 127 g_113_127) (nat_rpow_ge_of_pow_le (by omega) (by omega) lo_10 h9.le) (nat_rpow_le_of_pow_le (by omega) hi_10 h10)
                      · push Not at h10
                        by_cases h11 : K ≤ (17 : ℝ) / (11 : ℝ)
                        · exact not_primeInEveryInterval_of_gap hK (n := 32) (p := 211) (q := 223) (by omega) (gap_no_prime 211 223 g_211_223) (nat_rpow_ge_of_pow_le (by omega) (by omega) lo_11 h10.le) (nat_rpow_le_of_pow_le (by omega) hi_11 h11)
                        · push Not at h11
                          by_cases h12 : K ≤ (82 : ℝ) / (53 : ℝ)
                          · exact not_primeInEveryInterval_of_gap hK (n := 105) (p := 1327) (q := 1361) (by omega) (gap_no_prime 1327 1361 g_1327_1361) (nat_rpow_ge_of_pow_le (by omega) (by omega) lo_12 h11.le) (nat_rpow_le_of_pow_le (by omega) hi_12 h12)
                          · push Not at h12
                            have hhi_last : ((94 : ℝ) + 1) ^ K ≤ (1151 : ℝ) := by
                              have h95 : (94 : ℝ) + 1 = 95 := by norm_num
                              rw [h95]
                              have hlog95 : 0 < Real.log 95 := Real.log_pos (by norm_num)
                              have hlog1151 : (95 : ℝ) ^ (Real.log 1151 / Real.log 95) = 1151 := by
                                rw [rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ (ne_of_gt hlog95), Real.exp_log (by norm_num)]
                              rw [← hlog1151]
                              exact rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
                            exact not_primeInEveryInterval_of_gap hK (n := 94) (p := 1129) (q := 1151) (by omega) (gap_no_prime 1129 1151 g_1129_1151) (nat_rpow_ge_of_pow_le (by omega) (by omega) lo_13 h12.le) hhi_last
