import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1

Splits step `H1` of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1`
(`8191 ∣ n`, `16381 ∣ n`, `¬ 7933 ∣ n`, `¬ 19423 ∣ n`, simple-prime gap `68378`)
into three strictly stronger subcases `H1`, `H2`, `H3` according to whether `126943` or `131071`
is a simple prime divisor of `n`.

Using the parent lower bound `T16381_33548287` (`16381 ∣ p + 1 → 33548287 ≤ p`), the mutual
exclusion `excl_126943_131071` (via `S_abund`, since the 12-prime unitary abundance exceeds `2`),
a tightened smooth leaf bound `sumD_exact_25` separating kernel primes from composites, `masterU_48`,
and the cardinality-dependent admissibility product `∏ (z + 1) / (z - 2 - |S|) ≤ 2101 / 2097`,
we prove unconditionally:
1. `126943` and `131071` cannot both be simple prime divisors of `n`.
2. In `H1` (`126943` simple, `131071` not simple): simple-prime exclusion boosted from `68378` to
   `148213`, `117195 / 117194 < ∏ z ∈ S, (1 + 5 / z)`, and `S.card ≤ 1114`.
3. In `H2` (`131071` simple, `126943` not simple): simple-prime exclusion boosted from `68378` to
   `142956`, `845118 / 845117 < ∏ z ∈ S, (1 + 5 / z)`, and `S.card ≤ 8057`.
4. In `H3` (neither `126943` nor `131071` simple): `31653 / 31652 < ∏ z ∈ S, (1 + 5 / z)` and
   `S.card ≤ 298`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

namespace Erdos1052C21

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19

theorem T16381_33548287 {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p + 1)
    (hsq : ¬ 16381 * 16381 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 16381 ∨ 13215 ≤ r) :
    33548287 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 10 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 10 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 16381 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    · exact absurd hp (not_prime_of_mul (a := 181) (b := 181) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 21841) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 7) (b := 18721) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 87365) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 19) (b := 27589) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 349461) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 233) (b := 8999) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 1397845) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 7) (b := 1198153) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 5591381) (by decide) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 16381 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with rfl | h
    · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

-- Mutual exclusion of 126943 and 131071 when 8191, 16381 ∈ P.
theorem excl_126943_131071 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h126 : 126943 ∈ P) (h131 : 131071 ∈ P) : False := by
  have hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943, 131071} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
    · exact h3967
    · exact h8191
    · exact h16
    · exact h126
    · exact h131
  have h := S_abund hP (K_pos hN hK) hKK1 E hA
  have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943, 131071} : Finset ℕ), (p + 1) =
      148280292510988679803154737397760 := by decide
  have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943, 131071} : Finset ℕ), p =
      74140080835517103888998305782945 := by decide
  rw [e1, e2] at h
  omega

-- Simple-prime gap 148213 when 8191, 16381, 126943 ∈ P.
theorem gap_126943 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h126 : 126943 ∈ P) :
    ∀ q ∈ P, q < 148213 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 126943 := by
  have hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
    · exact h3967
    · exact h8191
    · exact h16
    · exact h126
  intro q hq hlt
  by_cases hqA : q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
    exact hqA
  · exfalso
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943} : Finset ℕ), (p + 1) =
        1131288852775487364220846080 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943} : Finset ℕ), p =
        565648242826537555134227295 := by decide
    rw [e1, e2] at h
    omega

-- Simple-prime gap 142956 when 8191, 16381, 131071 ∈ P.
theorem gap_131071 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h131 : 131071 ∈ P) :
    ∀ q ∈ P, q < 142956 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 131071 := by
  have hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 131071} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
    · exact h3967
    · exact h8191
    · exact h16
    · exact h131
  intro q hq hlt
  by_cases hqA : q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 131071} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
    exact hqA
  · exfalso
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 131071} : Finset ℕ), (p + 1) =
        1168076415671388012061655040 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 131071} : Finset ℕ), p =
        584042293277432421551391615 := by decide
    rw [e1, e2] at h
    omega

-- Tight smooth leaf sum bound in terms of ∑ z ∈ N, 1 / z.
theorem sumD_exact_25 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 25000 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (75000 / 74996) * (∑ z ∈ N, (1 / (z : ℚ))) +
      4 / 3 * (75000 / 74996) * (1 / 300000000) := by
  have hUge : ∀ u ∈ U, 25000 ≤ u := fun u hu' => by
    obtain ⟨h0, h1, hr⟩ := hU u hu'
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    have := (hN _ hmem).2
    have := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    omega
  have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 + 1 / 24999 :=
    prod_recip_25000 (fun z hz => (hN z hz).2) hY5
  set Uin := U.filter (fun u => u ∈ N)
  set Uout := U.filter (fun u => u ∉ N)
  have hdisj : Disjoint N Uout := Finset.disjoint_left.mpr fun z hzN hzU =>
    (Finset.mem_filter.mp hzU).2 hzN
  have h1NU : 1 ∉ N ∪ Uout := by
    intro h1
    rcases Finset.mem_union.mp h1 with h1N | h1U
    · have := (hN 1 h1N).2; omega
    · exact (hU 1 (Finset.mem_filter.mp h1U).1).2.1 rfl
  have hsmooth_NU : 1 + ∑ z ∈ N, (1 / (z : ℚ)) + ∑ u ∈ Uout, (1 / (u : ℚ)) ≤
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
    have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 (N ∪ Uout)) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le; omega)⟩
      · rcases Finset.mem_union.mp hu' with huN | huU
        · exact ⟨(hN u huN).1.ne_zero, fun r hr hd => by
            rwa [(Nat.prime_dvd_prime_iff_eq hr (hN u huN).1).mp hd]⟩
        · exact ⟨(hU u (Finset.mem_filter.mp huU).1).1, (hU u (Finset.mem_filter.mp huU).1).2.2⟩)
    rw [Finset.sum_insert h1NU, Finset.sum_union hdisj] at hs
    simp only [Nat.cast_one, div_one] at hs
    linarith
  have hprod_eq : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) = ∏ z ∈ N, (1 + 1 / ((z : ℚ) - 1)) := by
    refine Finset.prod_congr rfl fun z hz => ?_
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
    have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  set s : ℚ := ∑ z ∈ N, (1 / ((z : ℚ) - 1))
  have ha_nn : ∀ z ∈ N, (0 : ℚ) ≤ 1 / ((z : ℚ) - 1) := fun z hz => by
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
    exact div_nonneg zero_le_one (by linarith)
  have hs_nn : 0 ≤ s := Finset.sum_nonneg ha_nn
  have hs_le : s ≤ 1 / 24999 := by
    have hlow := one_add_sum_le_prod N (fun z => 1 / ((z : ℚ) - 1)) ha_nn
    rw [← hprod_eq] at hlow
    linarith
  have hprod_up : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 / (1 - s) := by
    rw [hprod_eq]
    exact prod_one_add_le_inv_one_sub N (fun z => 1 / ((z : ℚ) - 1)) ha_nn (by linarith)
  have hdiff : s - ∑ z ∈ N, (1 / (z : ℚ)) ≤ s / 25000 := by
    have hsub : s - ∑ z ∈ N, (1 / (z : ℚ)) = ∑ z ∈ N, (1 / ((z : ℚ) - 1) - 1 / (z : ℚ)) := by
      rw [Finset.sum_sub_distrib]
    rw [hsub, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
    have e : 1 / ((z : ℚ) - 1) - 1 / (z : ℚ) = 1 / ((z : ℚ) - 1) * (1 / (z : ℚ)) := by
      have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
      have hz0 : (z : ℚ) ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    have h1 : 1 / (z : ℚ) ≤ (25000 : ℚ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hz'
    exact mul_le_mul_of_nonneg_left h1 (ha_nn z hz)
  have hUout_sum : ∑ u ∈ Uout, (1 / (u : ℚ)) ≤ 1 / 300000000 := by
    have hinv : 1 / (1 - s) - 1 - s = s * s / (1 - s) := by
      have hs1 : (1 : ℚ) - s ≠ 0 := by linarith
      field_simp; ring
    have hss : s * s / (1 - s) ≤ (1 / 24999) * (1 / 24999) / (1 - 1 / 24999) := by
      have hnum : s * s ≤ (1 / 24999) * (1 / 24999) :=
        mul_le_mul hs_le hs_le hs_nn (by norm_num)
      have hden : 1 - (1 : ℚ) / 24999 ≤ 1 - s := by linarith
      exact div_le_div₀ (by positivity) hnum (by norm_num) hden
    have hcomb : ∑ u ∈ Uout, (1 / (u : ℚ)) ≤ s * s / (1 - s) + s / 25000 := by linarith
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not U (fun u => u ∈ N)
    (fun u => if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
  have hout_part : ∑ u ∈ Uout, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (75000 / 74996) * (1 / 300000000) := by
    have hle : ∑ u ∈ Uout, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        ∑ u ∈ Uout, 4 / 3 * (75000 / 74996) * (1 / (u : ℚ)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have h := xw_le (c := 25000) (by norm_num) (hUge u (Finset.mem_filter.mp hu).1)
      norm_num at h ⊢
      exact h
    rw [← Finset.mul_sum] at hle
    have := mul_le_mul_of_nonneg_left hUout_sum (by norm_num : (0 : ℚ) ≤ 4 / 3 * (75000 / 74996))
    linarith
  have hin_part : ∑ u ∈ Uin, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (75000 / 74996) * (∑ z ∈ N, (1 / (z : ℚ))) := by
    have hle : ∑ u ∈ Uin, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        ∑ u ∈ Uin, 4 / 3 * (75000 / 74996) * (1 / (u : ℚ)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have h := xw_le (c := 25000) (by norm_num) (hUge u (Finset.mem_filter.mp hu).1)
      norm_num at h ⊢
      exact h
    rw [← Finset.mul_sum] at hle
    have hsub : Uin ⊆ N := fun u hu => (Finset.mem_filter.mp hu).2
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => 1 / (z : ℚ)) hsub
      (fun z _ _ => by positivity)
    have := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℚ) ≤ 4 / 3 * (75000 / 74996))
    linarith
  linarith

-- Total reciprocal sum of N from prod (1 + 5/z) <= B.
theorem sum_inv_le_of_Y {N : Finset ℕ} {B : ℚ} (hY : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ B) :
    ∑ z ∈ N, (1 / (z : ℚ)) ≤ (B - 1) / 5 := by
  have h1 := one_add_sum_le_prod N (fun z => 5 / (z : ℚ)) (fun z _ => by positivity)
  have h2 : ∑ z ∈ N, (5 / (z : ℚ)) = 5 * ∑ z ∈ N, (1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith

-- Cardinality-dependent reciprocal sum bound from prod (z+1)/(z-2-|N|) <= 2101/2097.
theorem sum_inv_le_of_adm {N : Finset ℕ}
    (hadm1 : ∀ z ∈ N, 128 ≤ z ∧ N.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) ≤ 4 / 2097 := by
  have hle : ∏ z ∈ N, (1 + ((N.card : ℚ) + 3) / (z : ℚ)) ≤
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hz1 : (128 : ℚ) ≤ z := by exact_mod_cast (hadm1 z hz).1
    have hzk : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hk0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (N.card : ℚ) := by linarith
    have hzpos : (0 : ℚ) < z := by linarith
    rw [show 1 + ((N.card : ℚ) + 3) / (z : ℚ) = ((z : ℚ) + (N.card : ℚ) + 3) / (z : ℚ) by
      field_simp; ring]
    rw [div_le_div_iff₀ hzpos hden]
    nlinarith
  have h1 := one_add_sum_le_prod N (fun z => ((N.card : ℚ) + 3) / (z : ℚ))
    (fun z _ => by positivity)
  have h2 : ∑ z ∈ N, (((N.card : ℚ) + 3) / (z : ℚ)) =
      ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith

-- Extract product lower bound and cardinality upper bound from a lower bound on ∑ z ∈ N, 1 / z.
theorem kernel_bounds_of_s {N : Finset ℕ} {s_lb : ℚ} {M K : ℕ}
    (hadm1 : ∀ z ∈ N, 128 ≤ z ∧ N.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (hs_nn : 0 ≤ s_lb) (hs : s_lb < ∑ z ∈ N, (1 / (z : ℚ)))
    (hMpos : (0 : ℚ) < (M : ℚ)) (hM : 1 / (5 * (M : ℚ)) ≤ s_lb)
    (hK : 4 / 2097 ≤ ((K + 4 : ℕ) : ℚ) * s_lb) :
    ((M : ℚ) + 1) / (M : ℚ) < ∏ z ∈ N, (1 + 5 / (z : ℚ)) ∧ N.card ≤ K := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hsum := sum_inv_le_of_Y hle
    have heq : (((M : ℚ) + 1) / (M : ℚ) - 1) / 5 = 1 / (5 * (M : ℚ)) := by
      have hMne : (M : ℚ) ≠ 0 := hMpos.ne'
      field_simp; ring
    rw [heq] at hsum
    linarith
  · by_contra hgt
    have hcard : K + 4 ≤ N.card + 3 := by omega
    have hcardq : ((K + 4 : ℕ) : ℚ) ≤ (N.card : ℚ) + 3 := by exact_mod_cast hcard
    have hadm := sum_inv_le_of_adm hadm1 hadm2
    have hpos : (0 : ℚ) < (N.card : ℚ) + 3 := by positivity
    have h1 : ((K + 4 : ℕ) : ℚ) * s_lb ≤ ((N.card : ℚ) + 3) * s_lb :=
      mul_le_mul_of_nonneg_right hcardq hs_nn
    have h2 : ((N.card : ℚ) + 3) * s_lb < ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) :=
      mul_lt_mul_of_pos_left hs hpos
    linarith

-- Case H1 node: 16381 ∈ P, 126943 ∈ P, 131071 ∉ P with D = 228 / 100000000.
theorem node_16381_H1 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hPN : ∀ p ∈ P, p ∉ N)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        228 / 100000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h19423 : 19423 ∉ P) (h126 : 126943 ∈ P) (h131 : 131071 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    rcases hs 127 h (by norm_num) with e | e | e | e | e <;> norm_num at e
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h8191N : 8191 ∉ N := fun h => by have := hN25 8191 h; omega
  have h16N : 16381 ∉ N := fun h => by have := hN25 16381 h; omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 h3967 hd (by norm_num)
  have T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 126943 := fun p hp hd =>
    S2 3967 (by norm_num) (by norm_num) h3967N p hp 126943 h126 hd (by decide)
  have T8191 : ∀ p ∈ P, 8191 ∣ p + 1 → p = 16381 := fun p hp hd =>
    S2 8191 (by norm_num) (by norm_num) h8191N p hp 16381 h16 hd (by decide)
  have h994 : 9943873 ∉ P := fun h => by
    have := T8191 9943873 h (by decide)
    norm_num at this
  have gap := gap9_8191 hP hN hK hKK1 E m3 m5 m7 m19 m31 h223 h607 h3967 h8191
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 8191 ∨ 13215 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN25 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e8191 : r = 8191; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e8191))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e8191)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008))) else
      if p = 19 then 20 / 19 * (608 / 607 * (16043010 / 16043008)) else
      if p = 607 then 608 / 607 * (16043010 / 16043008) else
      if p = 7 then 8 / 7 * (224 / 223 * (5893890 / 5893888)) else
      if p = 223 then 224 / 223 * (5893890 / 5893888) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (126944 / 126943 * (16248704 / 16248702))) else
      if p = 3967 then 3968 / 3967 * (126944 / 126943 * (16248704 / 16248702)) else
      if p = 126943 then 126944 / 126943 * (16248704 / 16248702) else
      if p = 127 then 1 else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else
      if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
      if p = 131071 then 1 else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048572) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (16043010 / 16043008)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (16043010 / 16043008) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (5893890 / 5893888)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (5893890 / 5893888) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (126944 / 126943 * (16248704 / 16248702))) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (126944 / 126943 * (16248704 / 16248702)) := by rw [hβ]; norm_num
  have b126 : β 126943 = 126944 / 126943 * (16248704 / 16248702) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 1 := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048572) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 126943 → c ≠ 127 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 524287 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e3967 e126 e127 e8191 e16 e131 e524 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e3967, if_neg e126, if_neg e127, if_neg e8191, if_neg e16, if_neg e131, if_neg e524]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e126 : p = 126943; · subst e126; rw [b126]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16 : p = 16381; · subst e16; rw [b16381]; norm_num
    by_cases e131 : p = 131071; · subst e131; exact absurd hp h131
    by_cases e524 : p = 524287; · subst e524; rw [b524287]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e126 e127 e8191 e16 e131 e524]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterU_48 hP hN hK hKr hNb (228 / 100000000) (by norm_num) hD E
    hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 16043009 ≤ p := T607_16043009 (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h19423 (h ▸ hp))
        (fun h => h994 (h ▸ hp))
      rw [b607]
      exact step_ge (c := 607) (t := 16043009) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 5893889 ≤ p := T223_5893889 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      rw [b223]
      exact step_ge (c := 223) (t := 5893889) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967; · subst e3967; obtain rfl : p = 126943 := T3967 p hp hd; rw [b3967, b126]; norm_num
    by_cases e126 : c = 126943
    · subst e126
      have hge : 16248703 ≤ p := T126943_13215 (hP p hp).1 hd
        (S4b 126943 (hP 126943 hc).1 (by norm_num) (hPN 126943 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b126]
      exact step_ge (c := 126943) (t := 16248703) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; obtain rfl : p = 16381 := T8191 p hp hd; rw [b8191, b16381]; norm_num
    by_cases e16 : c = 16381
    · subst e16
      have hge : 33548287 ≤ p := T16381_33548287 (hP p hp).1 hd
        (S4b 16381 (by norm_num) (by norm_num) h16N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b16381]
      exact step_ge (c := 16381) (t := 33548287) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131 : c = 131071; · subst e131; exact absurd hc h131
    by_cases e524 : c = 524287
    · subst e524
      have hge : 1048573 ≤ p := by
        have := two_mul_le (hP 524287 hc).1 (by norm_num) (hP p hp).1 (hP p hp).2 hd
        omega
      rw [b524287]
      exact step_ge (c := 524287) (t := 1048573) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e3967 e126 e127 e8191 e16 e131 e524) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b131071]
  · rw [b524287]; norm_num
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num

-- Case H2 node: 16381 ∈ P, 126943 ∉ P, 131071 ∈ P with D = 32 / 100000000.
theorem node_16381_H2 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hPN : ∀ p ∈ P, p ∉ N)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        32 / 100000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h19423 : 19423 ∉ P) (h126 : 126943 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    rcases hs 127 h (by norm_num) with e | e | e | e | e <;> norm_num at e
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h8191N : 8191 ∉ N := fun h => by have := hN25 8191 h; omega
  have h16N : 16381 ∉ N := fun h => by have := hN25 16381 h; omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 h3967 hd (by norm_num)
  have T8191 : ∀ p ∈ P, 8191 ∣ p + 1 → p = 16381 := fun p hp hd =>
    S2 8191 (by norm_num) (by norm_num) h8191N p hp 16381 h16 hd (by decide)
  have gap := gap9_8191 hP hN hK hKK1 E m3 m5 m7 m19 m31 h223 h607 h3967 h8191
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 8191 ∨ 13215 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN25 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e8191 : r = 8191; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e8191))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e8191)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872))) else
      if p = 19 then 20 / 19 * (608 / 607 * (9943874 / 9943872)) else
      if p = 607 then 608 / 607 * (9943874 / 9943872) else
      if p = 7 then 8 / 7 * (224 / 223 * (1769282 / 1769280)) else
      if p = 223 then 224 / 223 * (1769282 / 1769280) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) else
      if p = 3967 then 3968 / 3967 * (2031104 / 2031102) else
      if p = 127 then 1 else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else
      if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048572) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (9943874 / 9943872)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (9943874 / 9943872) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1769282 / 1769280)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1769282 / 1769280) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (2031104 / 2031102) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048572) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 127 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 524287 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e3967, if_neg e127, if_neg e8191, if_neg e16, if_neg e131, if_neg e524]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16 : p = 16381; · subst e16; rw [b16381]; norm_num
    by_cases e131 : p = 131071; · subst e131; rw [b131071]; norm_num
    by_cases e524 : p = 524287; · subst e524; rw [b524287]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterU_48 hP hN hK hKr hNb (32 / 100000000) (by norm_num) hD E
    hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 9943873 ≤ p := T607_9943873 (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h19423 (h ▸ hp))
      rw [b607]
      exact step_ge (c := 607) (t := 9943873) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 1769281 ≤ p := T223_1769281 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      rw [b223]
      exact step_ge (c := 223) (t := 1769281) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967
    · subst e3967
      have hge : 2031103 ≤ p := T3967_2031103 (hP p hp).1 hd
        (S4b 3967 (by norm_num) (by norm_num) h3967N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 7933 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h126 (h ▸ hp))
      rw [b3967]
      exact step_ge (c := 3967) (t := 2031103) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; obtain rfl : p = 16381 := T8191 p hp hd; rw [b8191, b16381]; norm_num
    by_cases e16 : c = 16381
    · subst e16
      have hge : 33548287 ≤ p := T16381_33548287 (hP p hp).1 hd
        (S4b 16381 (by norm_num) (by norm_num) h16N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b16381]
      exact step_ge (c := 16381) (t := 33548287) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131 : c = 131071
    · subst e131
      have hge : 4194271 ≤ p := T131071_13215 (hP p hp).1 hd
        (S4b 131071 (hP 131071 hc).1 (by norm_num) (hPN 131071 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b131071]
      exact step_ge (c := 131071) (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e524 : c = 524287
    · subst e524
      have hge : 1048573 ≤ p := by
        have := two_mul_le (hP 524287 hc).1 (by norm_num) (hP p hp).1 (hP p hp).2 hd
        omega
      rw [b524287]
      exact step_ge (c := 524287) (t := 1048573) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b131071]; norm_num
  · rw [b524287]; norm_num
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num

-- Case H3 node: 16381 ∈ P, 126943 ∉ P, 131071 ∉ P with D = 843 / 100000000.
theorem node_16381_H3 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        843 / 100000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h19423 : 19423 ∉ P) (h126 : 126943 ∉ P) (h131 : 131071 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    rcases hs 127 h (by norm_num) with e | e | e | e | e <;> norm_num at e
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h8191N : 8191 ∉ N := fun h => by have := hN25 8191 h; omega
  have h16N : 16381 ∉ N := fun h => by have := hN25 16381 h; omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 h3967 hd (by norm_num)
  have T8191 : ∀ p ∈ P, 8191 ∣ p + 1 → p = 16381 := fun p hp hd =>
    S2 8191 (by norm_num) (by norm_num) h8191N p hp 16381 h16 hd (by decide)
  have gap := gap9_8191 hP hN hK hKK1 E m3 m5 m7 m19 m31 h223 h607 h3967 h8191
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 8191 ∨ 13215 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN25 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e8191 : r = 8191; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e8191))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e8191)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872))) else
      if p = 19 then 20 / 19 * (608 / 607 * (9943874 / 9943872)) else
      if p = 607 then 608 / 607 * (9943874 / 9943872) else
      if p = 7 then 8 / 7 * (224 / 223 * (1769282 / 1769280)) else
      if p = 223 then 224 / 223 * (1769282 / 1769280) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) else
      if p = 3967 then 3968 / 3967 * (2031104 / 2031102) else
      if p = 127 then 1 else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else
      if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
      if p = 131071 then 1 else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048572) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (9943874 / 9943872)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (9943874 / 9943872) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1769282 / 1769280)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1769282 / 1769280) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (2031104 / 2031102) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 1 := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048572) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 127 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 524287 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e3967, if_neg e127, if_neg e8191, if_neg e16, if_neg e131, if_neg e524]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16 : p = 16381; · subst e16; rw [b16381]; norm_num
    by_cases e131 : p = 131071; · subst e131; exact absurd hp h131
    by_cases e524 : p = 524287; · subst e524; rw [b524287]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterU_48 hP hN hK hKr hNb (843 / 100000000) (by norm_num) hD E
    hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 9943873 ≤ p := T607_9943873 (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h19423 (h ▸ hp))
      rw [b607]
      exact step_ge (c := 607) (t := 9943873) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 1769281 ≤ p := T223_1769281 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      rw [b223]
      exact step_ge (c := 223) (t := 1769281) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967
    · subst e3967
      have hge : 2031103 ≤ p := T3967_2031103 (hP p hp).1 hd
        (S4b 3967 (by norm_num) (by norm_num) h3967N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 7933 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h126 (h ▸ hp))
      rw [b3967]
      exact step_ge (c := 3967) (t := 2031103) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; obtain rfl : p = 16381 := T8191 p hp hd; rw [b8191, b16381]; norm_num
    by_cases e16 : c = 16381
    · subst e16
      have hge : 33548287 ≤ p := T16381_33548287 (hP p hp).1 hd
        (S4b 16381 (by norm_num) (by norm_num) h16N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b16381]
      exact step_ge (c := 16381) (t := 33548287) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131 : c = 131071; · subst e131; exact absurd hc h131
    by_cases e524 : c = 524287
    · subst e524
      have hge : 1048573 ≤ p := by
        have := two_mul_le (hP 524287 hc).1 (by norm_num) (hP p hp).1 (hP p hp).2 hd
        omega
      rw [b524287]
      exact step_ge (c := 524287) (t := 1048573) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b131071]
  · rw [b524287]; norm_num
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num

-- Master 3-way classification for the 16381 | n branch.
set_option maxHeartbeats 800000 in
theorem h1_16381_split {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n) (h3967 : 3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (hge : ∀ z ∈ S, 25000 ≤ z)
    (h8191 : 8191 ∣ n) (h16381 : 16381 ∣ n) (hn19 : ¬ 19423 ∣ n)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) :
    ((126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ (131071 ∣ n → 131071 ^ 2 ∣ n) ∧
        117195 / 117194 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) ∧ S.card ≤ 1114 ∧
        ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 148213 →
          q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
            q = 8191 ∨ q = 16381 ∨ q = 126943) ∨
      ((126943 ∣ n → 126943 ^ 2 ∣ n) ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
        845118 / 845117 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) ∧ S.card ≤ 8057 ∧
        ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 142956 →
          q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
            q = 8191 ∨ q = 16381 ∨ q = 131071) ∨
      ((126943 ∣ n → 126943 ^ 2 ∣ n) ∧ (131071 ∣ n → 131071 ^ 2 ∣ n) ∧
        31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) ∧ S.card ≤ 298)) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hPN : ∀ p ∈ P, p ∉ S := fun p hp => ((hmem p).mp hp).2.2.2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m8191 := mem 8191 (by norm_num) h8191 (by norm_num) (by norm_num)
  have m16 := mem 16381 (by norm_num) h16381 (by norm_num) (by norm_num)
  have n19423 : 19423 ∉ P := fun hx => hn19 ((hmem 19423).mp hx).2.2.1
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := fun q hq hlt => by
    obtain ⟨hqp, hq2, hqn, hqS⟩ := (hmem q).mp hq
    have hnsq : ¬ q ^ 2 ∣ n := fun hsq => hqS ((hS q).mpr ⟨hqp, hq2, hsq⟩)
    rcases hgap q hqp hqn hnsq (lt_trans hlt (by norm_num)) with
      e | e | e | e | e | e | e | e | e | e | e
    · exact absurd e hq2
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
  have h126_notP : 126943 ∉ P → (126943 ∣ n → 126943 ^ 2 ∣ n) := fun hnP hd => by
    by_contra hnsq
    exact hnP ((hmem 126943).mpr ⟨by norm_num, by norm_num, hd, fun hx => hnsq ((hS 126943).mp hx).2.2⟩)
  have h131_notP : 131071 ∉ P → (131071 ∣ n → 131071 ^ 2 ∣ n) := fun hnP hd => by
    by_contra hnsq
    exact hnP ((hmem 131071).mpr ⟨by norm_num, by norm_num, hd, fun hx => hnsq ((hS 131071).mp hx).2.2⟩)
  by_cases m126 : 126943 ∈ P
  · left
    have n131 : 131071 ∉ P := fun m131 =>
      excl_126943_131071 hP hNS hK hKK1 E m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 m126 m131
    have hs_gt : (1706575 / 1000000000000 : ℚ) < ∑ z ∈ S, (1 / (z : ℚ)) := by
      by_contra hle
      push Not at hle
      have hD : ∀ U : Finset ℕ,
          (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) →
          ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
            228 / 100000000 := fun U hU => by
        have h1 := sumD_exact_25 (fun w hw => ⟨(hNS w hw).1, hge w hw⟩) hthin U hU
        have h2 := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 4 / 3 * (75000 / 74996))
        linarith
      exact node_16381_H1 hP hPN hNS hK hKr hKK1 hNb hge hD E h48 T3 T5 hs
        m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 n19423 m126 n131
    obtain ⟨hYlb, hcard⟩ := kernel_bounds_of_s (M := 117194) (K := 1114) hadm1 hadm2
      (by norm_num) hs_gt (by norm_num) (by norm_num) (by norm_num)
    norm_num at hYlb
    have h126d : 126943 ∣ n := ((hmem 126943).mp m126).2.2.1
    have h126nsq : ¬ 126943 ^ 2 ∣ n := fun hsq =>
      ((hmem 126943).mp m126).2.2.2 ((hS 126943).mpr ⟨((hmem 126943).mp m126).1, by norm_num, hsq⟩)
    refine ⟨h126d, h126nsq, h131_notP n131, hYlb, hcard, fun q hqp hqn hnsq hlt => ?_⟩
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    · have hqS : q ∉ S := fun hx => hnsq ((hS q).mp hx).2.2
      have hqP : q ∈ P := (hmem q).mpr ⟨hqp, hq2, hqn, hqS⟩
      exact Or.inr (gap_126943 hP hNS hK hKK1 E m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 m126 q hqP hlt)
  · by_cases m131 : 131071 ∈ P
    · right; left
      have hs_gt : (2366538 / 10000000000000 : ℚ) < ∑ z ∈ S, (1 / (z : ℚ)) := by
        by_contra hle
        push Not at hle
        have hD : ∀ U : Finset ℕ,
            (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) →
            ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
              32 / 100000000 := fun U hU => by
          have h1 := sumD_exact_25 (fun w hw => ⟨(hNS w hw).1, hge w hw⟩) hthin U hU
          have h2 := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 4 / 3 * (75000 / 74996))
          linarith
        exact node_16381_H2 hP hPN hNS hK hKr hKK1 hNb hge hD E h48 T3 T5 hs
          m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 n19423 m126
      obtain ⟨hYlb, hcard⟩ := kernel_bounds_of_s (M := 845117) (K := 8057) hadm1 hadm2
        (by norm_num) hs_gt (by norm_num) (by norm_num) (by norm_num)
      norm_num at hYlb
      have h131d : 131071 ∣ n := ((hmem 131071).mp m131).2.2.1
      have h131nsq : ¬ 131071 ^ 2 ∣ n := fun hsq =>
        ((hmem 131071).mp m131).2.2.2 ((hS 131071).mpr ⟨((hmem 131071).mp m131).1, by norm_num, hsq⟩)
      refine ⟨h126_notP m126, h131d, h131nsq, hYlb, hcard, fun q hqp hqn hnsq hlt => ?_⟩
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      · have hqS : q ∉ S := fun hx => hnsq ((hS q).mp hx).2.2
        have hqP : q ∈ P := (hmem q).mpr ⟨hqp, hq2, hqn, hqS⟩
        exact Or.inr (gap_131071 hP hNS hK hKK1 E m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 m131 q hqP hlt)
    · right; right
      have hs_gt : (6318829 / 1000000000000 : ℚ) < ∑ z ∈ S, (1 / (z : ℚ)) := by
        by_contra hle
        push Not at hle
        have hD : ∀ U : Finset ℕ,
            (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) →
            ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
              843 / 100000000 := fun U hU => by
          have h1 := sumD_exact_25 (fun w hw => ⟨(hNS w hw).1, hge w hw⟩) hthin U hU
          have h2 := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 4 / 3 * (75000 / 74996))
          linarith
        exact node_16381_H3 hP hNS hK hKr hKK1 hNb hge hD E h48 T3 T5 hs
          m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 n19423 m126 m131
      obtain ⟨hYlb, hcard⟩ := kernel_bounds_of_s (M := 31652) (K := 298) hadm1 hadm2
        (by norm_num) hs_gt (by norm_num) (by norm_num) (by norm_num)
      norm_num at hYlb
      exact ⟨h126_notP m126, h131_notP m131, hYlb, hcard⟩

end Erdos1052C21

-- Case H1: 126943 simple, 131071 not simple, |S| <= 1114, Y > 117195/117194, simple-prime gap 148213.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    126943 ∣ n → ¬ 126943 ^ 2 ∣ n → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    117195 / 117194 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 1114 →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 148213 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 126943) →
    padicValNat 2 n ≤ A

-- Case H2: 131071 simple, 126943 not simple, |S| <= 8057, Y > 845118/845117, simple-prime gap 142956.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n →
    845118 / 845117 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 8057 →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 142956 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 131071) →
    padicValNat 2 n ≤ A

-- Case H3: neither 126943 nor 131071 simple, |S| <= 298, Y > 31653/31652, simple-prime gap 68378.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31
    h223 h607 h3967 h48 hthin hge h8191 hn7933 h16381 hn19 hgap => ?_⟩
  rcases Erdos1052C21.h1_16381_split h hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 h3967 h48 hthin
    hge h8191 h16381 hn19 hgap with
    ⟨h126d, h126n, h131s, hY1, hc1, hgap1⟩ |
    ⟨h126s, h131d, h131n, hY2, hc2, hgap2⟩ |
    ⟨h126s, h131s, hY3, hc3⟩
  · exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
      hthin hge h8191 hn7933 h16381 hn19 h126d h126n h131s hY1 hc1 hgap1).trans (le_max_left _ _)
  · exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
      hthin hge h8191 hn7933 h16381 hn19 h126s h131d h131n hY2 hc2 hgap2).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
      hthin hge h8191 hn7933 h16381 hn19 h126s h131s hY3 hc3 hgap).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
