import OMAReductions.R_oeis_a370394_R1

-- Reduction oeis-a370394.R1.H2.R1 of step oeis-a370394.R1.H2
-- Credit: @Cameron-Lyons

/-!
# Affine-orbit descent on `n ≡ 27 (mod 54)` modulo `486`

For `f(x) = 5x + 1` (odd `x`) and `⌊x / 3⌋` (even `x`), refining `n = 54 q + 27` modulo `486 = 54 · 9`
(using lifts modulo `1458 = 54 · 27` so `3^6` divides the leading coefficient) proves unconditionally
that the four residue classes `n ≡ 189, 297, 351, 459 (mod 486)` descend strictly below `n` in `10`
steps, leaving the five classes `n ≡ 27, 81, 135, 243, 405 (mod 486)`.
-/

namespace OMA.R_oeis_a370394_R1_H2_R1

open OMA.S_oeis_a370394
open OMA.R_oeis_a370394_R1 (st)

def H1 : Prop := ∀ n : ℕ, (n % 486 = 27 ∨ n % 486 = 81) → ∃ k : ℕ, f^[k] n < n

def H2 : Prop := ∀ n : ℕ, (n % 486 = 135 ∨ n % 486 = 243) → ∃ k : ℕ, f^[k] n < n

def H3 : Prop := ∀ n : ℕ, n % 486 = 405 → ∃ k : ℕ, f^[k] n < n

set_option maxHeartbeats 800000 in
lemma drop_27_3 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 189) < 1458 * u + 189 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 189) (7290 * u + 946) (by omega)]
  rw [st (7290 * u + 946) (2430 * u + 315) (by omega)]
  rw [st (2430 * u + 315) (12150 * u + 1576) (by omega)]
  rw [st (12150 * u + 1576) (4050 * u + 525) (by omega)]
  rw [st (4050 * u + 525) (20250 * u + 2626) (by omega)]
  rw [st (20250 * u + 2626) (6750 * u + 875) (by omega)]
  rw [st (6750 * u + 875) (33750 * u + 4376) (by omega)]
  rw [st (33750 * u + 4376) (11250 * u + 1458) (by omega)]
  rw [st (11250 * u + 1458) (3750 * u + 486) (by omega)]
  rw [st (3750 * u + 486) (1250 * u + 162) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_12 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 675) < 1458 * u + 675 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 675) (7290 * u + 3376) (by omega)]
  rw [st (7290 * u + 3376) (2430 * u + 1125) (by omega)]
  rw [st (2430 * u + 1125) (12150 * u + 5626) (by omega)]
  rw [st (12150 * u + 5626) (4050 * u + 1875) (by omega)]
  rw [st (4050 * u + 1875) (20250 * u + 9376) (by omega)]
  rw [st (20250 * u + 9376) (6750 * u + 3125) (by omega)]
  rw [st (6750 * u + 3125) (33750 * u + 15626) (by omega)]
  rw [st (33750 * u + 15626) (11250 * u + 5208) (by omega)]
  rw [st (11250 * u + 5208) (3750 * u + 1736) (by omega)]
  rw [st (3750 * u + 1736) (1250 * u + 578) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_21 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 1161) < 1458 * u + 1161 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 1161) (7290 * u + 5806) (by omega)]
  rw [st (7290 * u + 5806) (2430 * u + 1935) (by omega)]
  rw [st (2430 * u + 1935) (12150 * u + 9676) (by omega)]
  rw [st (12150 * u + 9676) (4050 * u + 3225) (by omega)]
  rw [st (4050 * u + 3225) (20250 * u + 16126) (by omega)]
  rw [st (20250 * u + 16126) (6750 * u + 5375) (by omega)]
  rw [st (6750 * u + 5375) (33750 * u + 26876) (by omega)]
  rw [st (33750 * u + 26876) (11250 * u + 8958) (by omega)]
  rw [st (11250 * u + 8958) (3750 * u + 2986) (by omega)]
  rw [st (3750 * u + 2986) (1250 * u + 995) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_5 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 297) < 1458 * u + 297 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 297) (7290 * u + 1486) (by omega)]
  rw [st (7290 * u + 1486) (2430 * u + 495) (by omega)]
  rw [st (2430 * u + 495) (12150 * u + 2476) (by omega)]
  rw [st (12150 * u + 2476) (4050 * u + 825) (by omega)]
  rw [st (4050 * u + 825) (20250 * u + 4126) (by omega)]
  rw [st (20250 * u + 4126) (6750 * u + 1375) (by omega)]
  rw [st (6750 * u + 1375) (33750 * u + 6876) (by omega)]
  rw [st (33750 * u + 6876) (11250 * u + 2292) (by omega)]
  rw [st (11250 * u + 2292) (3750 * u + 764) (by omega)]
  rw [st (3750 * u + 764) (1250 * u + 254) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_14 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 783) < 1458 * u + 783 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 783) (7290 * u + 3916) (by omega)]
  rw [st (7290 * u + 3916) (2430 * u + 1305) (by omega)]
  rw [st (2430 * u + 1305) (12150 * u + 6526) (by omega)]
  rw [st (12150 * u + 6526) (4050 * u + 2175) (by omega)]
  rw [st (4050 * u + 2175) (20250 * u + 10876) (by omega)]
  rw [st (20250 * u + 10876) (6750 * u + 3625) (by omega)]
  rw [st (6750 * u + 3625) (33750 * u + 18126) (by omega)]
  rw [st (33750 * u + 18126) (11250 * u + 6042) (by omega)]
  rw [st (11250 * u + 6042) (3750 * u + 2014) (by omega)]
  rw [st (3750 * u + 2014) (1250 * u + 671) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_23 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 1269) < 1458 * u + 1269 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 1269) (7290 * u + 6346) (by omega)]
  rw [st (7290 * u + 6346) (2430 * u + 2115) (by omega)]
  rw [st (2430 * u + 2115) (12150 * u + 10576) (by omega)]
  rw [st (12150 * u + 10576) (4050 * u + 3525) (by omega)]
  rw [st (4050 * u + 3525) (20250 * u + 17626) (by omega)]
  rw [st (20250 * u + 17626) (6750 * u + 5875) (by omega)]
  rw [st (6750 * u + 5875) (33750 * u + 29376) (by omega)]
  rw [st (33750 * u + 29376) (11250 * u + 9792) (by omega)]
  rw [st (11250 * u + 9792) (3750 * u + 3264) (by omega)]
  rw [st (3750 * u + 3264) (1250 * u + 1088) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_6 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 351) < 1458 * u + 351 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 351) (7290 * u + 1756) (by omega)]
  rw [st (7290 * u + 1756) (2430 * u + 585) (by omega)]
  rw [st (2430 * u + 585) (12150 * u + 2926) (by omega)]
  rw [st (12150 * u + 2926) (4050 * u + 975) (by omega)]
  rw [st (4050 * u + 975) (20250 * u + 4876) (by omega)]
  rw [st (20250 * u + 4876) (6750 * u + 1625) (by omega)]
  rw [st (6750 * u + 1625) (33750 * u + 8126) (by omega)]
  rw [st (33750 * u + 8126) (11250 * u + 2708) (by omega)]
  rw [st (11250 * u + 2708) (3750 * u + 902) (by omega)]
  rw [st (3750 * u + 902) (1250 * u + 300) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_15 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 837) < 1458 * u + 837 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 837) (7290 * u + 4186) (by omega)]
  rw [st (7290 * u + 4186) (2430 * u + 1395) (by omega)]
  rw [st (2430 * u + 1395) (12150 * u + 6976) (by omega)]
  rw [st (12150 * u + 6976) (4050 * u + 2325) (by omega)]
  rw [st (4050 * u + 2325) (20250 * u + 11626) (by omega)]
  rw [st (20250 * u + 11626) (6750 * u + 3875) (by omega)]
  rw [st (6750 * u + 3875) (33750 * u + 19376) (by omega)]
  rw [st (33750 * u + 19376) (11250 * u + 6458) (by omega)]
  rw [st (11250 * u + 6458) (3750 * u + 2152) (by omega)]
  rw [st (3750 * u + 2152) (1250 * u + 717) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_24 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 1323) < 1458 * u + 1323 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 1323) (7290 * u + 6616) (by omega)]
  rw [st (7290 * u + 6616) (2430 * u + 2205) (by omega)]
  rw [st (2430 * u + 2205) (12150 * u + 11026) (by omega)]
  rw [st (12150 * u + 11026) (4050 * u + 3675) (by omega)]
  rw [st (4050 * u + 3675) (20250 * u + 18376) (by omega)]
  rw [st (20250 * u + 18376) (6750 * u + 6125) (by omega)]
  rw [st (6750 * u + 6125) (33750 * u + 30626) (by omega)]
  rw [st (33750 * u + 30626) (11250 * u + 10208) (by omega)]
  rw [st (11250 * u + 10208) (3750 * u + 3402) (by omega)]
  rw [st (3750 * u + 3402) (1250 * u + 1134) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_8 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 459) < 1458 * u + 459 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 459) (7290 * u + 2296) (by omega)]
  rw [st (7290 * u + 2296) (2430 * u + 765) (by omega)]
  rw [st (2430 * u + 765) (12150 * u + 3826) (by omega)]
  rw [st (12150 * u + 3826) (4050 * u + 1275) (by omega)]
  rw [st (4050 * u + 1275) (20250 * u + 6376) (by omega)]
  rw [st (20250 * u + 6376) (6750 * u + 2125) (by omega)]
  rw [st (6750 * u + 2125) (33750 * u + 10626) (by omega)]
  rw [st (33750 * u + 10626) (11250 * u + 3542) (by omega)]
  rw [st (11250 * u + 3542) (3750 * u + 1180) (by omega)]
  rw [st (3750 * u + 1180) (1250 * u + 393) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_17 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 945) < 1458 * u + 945 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 945) (7290 * u + 4726) (by omega)]
  rw [st (7290 * u + 4726) (2430 * u + 1575) (by omega)]
  rw [st (2430 * u + 1575) (12150 * u + 7876) (by omega)]
  rw [st (12150 * u + 7876) (4050 * u + 2625) (by omega)]
  rw [st (4050 * u + 2625) (20250 * u + 13126) (by omega)]
  rw [st (20250 * u + 13126) (6750 * u + 4375) (by omega)]
  rw [st (6750 * u + 4375) (33750 * u + 21876) (by omega)]
  rw [st (33750 * u + 21876) (11250 * u + 7292) (by omega)]
  rw [st (11250 * u + 7292) (3750 * u + 2430) (by omega)]
  rw [st (3750 * u + 2430) (1250 * u + 810) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_26 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 1431) < 1458 * u + 1431 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 1431) (7290 * u + 7156) (by omega)]
  rw [st (7290 * u + 7156) (2430 * u + 2385) (by omega)]
  rw [st (2430 * u + 2385) (12150 * u + 11926) (by omega)]
  rw [st (12150 * u + 11926) (4050 * u + 3975) (by omega)]
  rw [st (4050 * u + 3975) (20250 * u + 19876) (by omega)]
  rw [st (20250 * u + 19876) (6750 * u + 6625) (by omega)]
  rw [st (6750 * u + 6625) (33750 * u + 33126) (by omega)]
  rw [st (33750 * u + 33126) (11250 * u + 11042) (by omega)]
  rw [st (11250 * u + 11042) (3750 * u + 3680) (by omega)]
  rw [st (3750 * u + 3680) (1250 * u + 1226) (by omega)]
  omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a370394_R1.H2 := by
  intro h1 h2 h3 n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = 54 * q + 27 := ⟨n / 54, by omega⟩
  have hq9 : q % 9 < 9 := Nat.mod_lt q (by norm_num)
  generalize hr1 : q % 9 = r1 at hq9
  interval_cases r1
  · exact h1 (54 * q + 27) (Or.inl (by omega))
  · exact h1 (54 * q + 27) (Or.inr (by omega))
  · exact h2 (54 * q + 27) (Or.inl (by omega))
  · obtain ⟨q1, hq⟩ : ∃ q1, q = 9 * q1 + 3 := ⟨q / 9, by omega⟩
    have hq1 : q1 % 3 < 3 := Nat.mod_lt q1 (by norm_num)
    generalize hr2 : q1 % 3 = r2 at hq1
    interval_cases r2
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 0 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 27 = 1458 * u + 189 := by omega
      rw [hneq]; exact drop_27_3 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 1 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 27 = 1458 * u + 675 := by omega
      rw [hneq]; exact drop_27_12 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 2 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 27 = 1458 * u + 1161 := by omega
      rw [hneq]; exact drop_27_21 u
  · exact h2 (54 * q + 27) (Or.inr (by omega))
  · obtain ⟨q1, hq⟩ : ∃ q1, q = 9 * q1 + 5 := ⟨q / 9, by omega⟩
    have hq1 : q1 % 3 < 3 := Nat.mod_lt q1 (by norm_num)
    generalize hr2 : q1 % 3 = r2 at hq1
    interval_cases r2
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 0 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 27 = 1458 * u + 297 := by omega
      rw [hneq]; exact drop_27_5 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 1 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 27 = 1458 * u + 783 := by omega
      rw [hneq]; exact drop_27_14 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 2 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 27 = 1458 * u + 1269 := by omega
      rw [hneq]; exact drop_27_23 u
  · obtain ⟨q1, hq⟩ : ∃ q1, q = 9 * q1 + 6 := ⟨q / 9, by omega⟩
    have hq1 : q1 % 3 < 3 := Nat.mod_lt q1 (by norm_num)
    generalize hr2 : q1 % 3 = r2 at hq1
    interval_cases r2
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 0 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 27 = 1458 * u + 351 := by omega
      rw [hneq]; exact drop_27_6 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 1 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 27 = 1458 * u + 837 := by omega
      rw [hneq]; exact drop_27_15 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 2 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 27 = 1458 * u + 1323 := by omega
      rw [hneq]; exact drop_27_24 u
  · exact h3 (54 * q + 27) (by omega)
  · obtain ⟨q1, hq⟩ : ∃ q1, q = 9 * q1 + 8 := ⟨q / 9, by omega⟩
    have hq1 : q1 % 3 < 3 := Nat.mod_lt q1 (by norm_num)
    generalize hr2 : q1 % 3 = r2 at hq1
    interval_cases r2
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 0 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 27 = 1458 * u + 459 := by omega
      rw [hneq]; exact drop_27_8 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 1 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 27 = 1458 * u + 945 := by omega
      rw [hneq]; exact drop_27_17 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 2 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 27 = 1458 * u + 1431 := by omega
      rw [hneq]; exact drop_27_26 u

end OMA.R_oeis_a370394_R1_H2_R1
