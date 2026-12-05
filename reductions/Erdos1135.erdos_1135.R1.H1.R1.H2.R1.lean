import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1

/-!
Reduction Erdos1135.erdos_1135.R1.H1.R1.H2.R1 of step Erdos1135.erdos_1135.R1.H1.R1.H2.

Each of the sixteen classes mod 1024 of this step lifts to sixteen classes mod 16384.  For
76 of the 256 lifts the plain Collatz orbit of 16384 t + s is affine in t long enough to
drop below its start (uniform chains of at most 21 steps); these are proved here.  The
remaining 180 lifts are split into H1 to H4.
-/

namespace OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1

open CollatzConjecture

/-- Remaining lifts mod 16384, group 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 16384 ∈ ([91, 103, 111, 127, 155, 359, 411, 603, 639, 859, 871, 895, 1115, 1127, 1151, 1179, 1383, 1407, 1627, 1639, 1663, 1883, 1895, 1903, 1919, 2139, 2151, 2159, 2175, 2407, 2459, 2651, 2671, 2687, 2919, 2927, 2943, 3163, 3175, 3183, 3199, 3227, 3431, 3695, 3711] : List ℕ) →
    ∃ t : ℕ, collatzStep^[t] n < n

/-- Remaining lifts mod 16384, group 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 16384 ∈ ([3931, 3943, 3951, 4187, 4207, 4699, 4719, 4735, 4967, 4991, 5211, 5223, 5231, 5247, 5479, 5503, 5735, 5759, 5991, 5999, 6015, 6235, 6247, 6255, 6271, 6503, 6527, 6555, 6759, 6767, 6783, 7015, 7039, 7271, 7279, 7295, 7323, 7527, 7551, 7579, 7783, 7807, 8027, 8039, 8063] : List ℕ) →
    ∃ t : ℕ, collatzStep^[t] n < n

/-- Remaining lifts mod 16384, group 3. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 16384 ∈ ([8283, 8295, 8303, 8319, 8347, 8551, 8603, 8795, 8831, 9051, 9063, 9087, 9307, 9319, 9343, 9371, 9575, 9599, 9819, 9831, 9855, 10075, 10087, 10095, 10111, 10331, 10343, 10351, 10367, 10599, 10651, 10843, 10863, 10879, 11111, 11119, 11135, 11355, 11367, 11375, 11391, 11419, 11623, 11887, 11903] : List ℕ) →
    ∃ t : ℕ, collatzStep^[t] n < n

/-- Remaining lifts mod 16384, group 4. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 16384 ∈ ([12123, 12135, 12143, 12379, 12399, 12891, 12911, 12927, 13159, 13183, 13403, 13415, 13423, 13439, 13671, 13695, 13927, 13951, 14183, 14191, 14207, 14427, 14439, 14447, 14463, 14695, 14719, 14747, 14951, 14959, 14975, 15207, 15231, 15463, 15471, 15487, 15515, 15719, 15743, 15771, 15975, 15999, 16219, 16231, 16255] : List ℕ) →
    ∃ t : ℕ, collatzStep^[t] n < n

lemma s_val (y v : ℕ) (h : (y % 2 = 0 ∧ 2 * v = y) ∨ (y % 2 = 1 ∧ v = 3 * y + 1)) :
    collatzStep y = v := by
  unfold collatzStep
  split_ifs with he <;> simp only [Nat.even_iff] at he <;> omega

lemma desc_383 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 383) < 16384 * t + 383 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 383) (49152 * t + 1150) (by omega),
    s_val (49152 * t + 1150) (24576 * t + 575) (by omega),
    s_val (24576 * t + 575) (73728 * t + 1726) (by omega),
    s_val (73728 * t + 1726) (36864 * t + 863) (by omega),
    s_val (36864 * t + 863) (110592 * t + 2590) (by omega),
    s_val (110592 * t + 2590) (55296 * t + 1295) (by omega),
    s_val (55296 * t + 1295) (165888 * t + 3886) (by omega),
    s_val (165888 * t + 3886) (82944 * t + 1943) (by omega),
    s_val (82944 * t + 1943) (248832 * t + 5830) (by omega),
    s_val (248832 * t + 5830) (124416 * t + 2915) (by omega),
    s_val (124416 * t + 2915) (373248 * t + 8746) (by omega),
    s_val (373248 * t + 8746) (186624 * t + 4373) (by omega),
    s_val (186624 * t + 4373) (559872 * t + 13120) (by omega),
    s_val (559872 * t + 13120) (279936 * t + 6560) (by omega),
    s_val (279936 * t + 6560) (139968 * t + 3280) (by omega),
    s_val (139968 * t + 3280) (69984 * t + 1640) (by omega),
    s_val (69984 * t + 1640) (34992 * t + 820) (by omega),
    s_val (34992 * t + 820) (17496 * t + 410) (by omega),
    s_val (17496 * t + 410) (8748 * t + 205) (by omega)]
  omega

lemma desc_615 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 615) < 16384 * t + 615 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 615) (49152 * t + 1846) (by omega),
    s_val (49152 * t + 1846) (24576 * t + 923) (by omega),
    s_val (24576 * t + 923) (73728 * t + 2770) (by omega),
    s_val (73728 * t + 2770) (36864 * t + 1385) (by omega),
    s_val (36864 * t + 1385) (110592 * t + 4156) (by omega),
    s_val (110592 * t + 4156) (55296 * t + 2078) (by omega),
    s_val (55296 * t + 2078) (27648 * t + 1039) (by omega),
    s_val (27648 * t + 1039) (82944 * t + 3118) (by omega),
    s_val (82944 * t + 3118) (41472 * t + 1559) (by omega),
    s_val (41472 * t + 1559) (124416 * t + 4678) (by omega),
    s_val (124416 * t + 4678) (62208 * t + 2339) (by omega),
    s_val (62208 * t + 2339) (186624 * t + 7018) (by omega),
    s_val (186624 * t + 7018) (93312 * t + 3509) (by omega),
    s_val (93312 * t + 3509) (279936 * t + 10528) (by omega),
    s_val (279936 * t + 10528) (139968 * t + 5264) (by omega),
    s_val (139968 * t + 5264) (69984 * t + 2632) (by omega),
    s_val (69984 * t + 2632) (34992 * t + 1316) (by omega),
    s_val (34992 * t + 1316) (17496 * t + 658) (by omega),
    s_val (17496 * t + 658) (8748 * t + 329) (by omega)]
  omega

lemma desc_623 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 623) < 16384 * t + 623 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 623) (49152 * t + 1870) (by omega),
    s_val (49152 * t + 1870) (24576 * t + 935) (by omega),
    s_val (24576 * t + 935) (73728 * t + 2806) (by omega),
    s_val (73728 * t + 2806) (36864 * t + 1403) (by omega),
    s_val (36864 * t + 1403) (110592 * t + 4210) (by omega),
    s_val (110592 * t + 4210) (55296 * t + 2105) (by omega),
    s_val (55296 * t + 2105) (165888 * t + 6316) (by omega),
    s_val (165888 * t + 6316) (82944 * t + 3158) (by omega),
    s_val (82944 * t + 3158) (41472 * t + 1579) (by omega),
    s_val (41472 * t + 1579) (124416 * t + 4738) (by omega),
    s_val (124416 * t + 4738) (62208 * t + 2369) (by omega),
    s_val (62208 * t + 2369) (186624 * t + 7108) (by omega),
    s_val (186624 * t + 7108) (93312 * t + 3554) (by omega),
    s_val (93312 * t + 3554) (46656 * t + 1777) (by omega),
    s_val (46656 * t + 1777) (139968 * t + 5332) (by omega),
    s_val (139968 * t + 5332) (69984 * t + 2666) (by omega),
    s_val (69984 * t + 2666) (34992 * t + 1333) (by omega),
    s_val (34992 * t + 1333) (104976 * t + 4000) (by omega),
    s_val (104976 * t + 4000) (52488 * t + 2000) (by omega),
    s_val (52488 * t + 2000) (26244 * t + 1000) (by omega),
    s_val (26244 * t + 1000) (13122 * t + 500) (by omega)]
  omega

lemma desc_879 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 879) < 16384 * t + 879 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 879) (49152 * t + 2638) (by omega),
    s_val (49152 * t + 2638) (24576 * t + 1319) (by omega),
    s_val (24576 * t + 1319) (73728 * t + 3958) (by omega),
    s_val (73728 * t + 3958) (36864 * t + 1979) (by omega),
    s_val (36864 * t + 1979) (110592 * t + 5938) (by omega),
    s_val (110592 * t + 5938) (55296 * t + 2969) (by omega),
    s_val (55296 * t + 2969) (165888 * t + 8908) (by omega),
    s_val (165888 * t + 8908) (82944 * t + 4454) (by omega),
    s_val (82944 * t + 4454) (41472 * t + 2227) (by omega),
    s_val (41472 * t + 2227) (124416 * t + 6682) (by omega),
    s_val (124416 * t + 6682) (62208 * t + 3341) (by omega),
    s_val (62208 * t + 3341) (186624 * t + 10024) (by omega),
    s_val (186624 * t + 10024) (93312 * t + 5012) (by omega),
    s_val (93312 * t + 5012) (46656 * t + 2506) (by omega),
    s_val (46656 * t + 2506) (23328 * t + 1253) (by omega),
    s_val (23328 * t + 1253) (69984 * t + 3760) (by omega),
    s_val (69984 * t + 3760) (34992 * t + 1880) (by omega),
    s_val (34992 * t + 1880) (17496 * t + 940) (by omega),
    s_val (17496 * t + 940) (8748 * t + 470) (by omega)]
  omega

lemma desc_1135 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 1135) < 16384 * t + 1135 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1135) (49152 * t + 3406) (by omega),
    s_val (49152 * t + 3406) (24576 * t + 1703) (by omega),
    s_val (24576 * t + 1703) (73728 * t + 5110) (by omega),
    s_val (73728 * t + 5110) (36864 * t + 2555) (by omega),
    s_val (36864 * t + 2555) (110592 * t + 7666) (by omega),
    s_val (110592 * t + 7666) (55296 * t + 3833) (by omega),
    s_val (55296 * t + 3833) (165888 * t + 11500) (by omega),
    s_val (165888 * t + 11500) (82944 * t + 5750) (by omega),
    s_val (82944 * t + 5750) (41472 * t + 2875) (by omega),
    s_val (41472 * t + 2875) (124416 * t + 8626) (by omega),
    s_val (124416 * t + 8626) (62208 * t + 4313) (by omega),
    s_val (62208 * t + 4313) (186624 * t + 12940) (by omega),
    s_val (186624 * t + 12940) (93312 * t + 6470) (by omega),
    s_val (93312 * t + 6470) (46656 * t + 3235) (by omega),
    s_val (46656 * t + 3235) (139968 * t + 9706) (by omega),
    s_val (139968 * t + 9706) (69984 * t + 4853) (by omega),
    s_val (69984 * t + 4853) (209952 * t + 14560) (by omega),
    s_val (209952 * t + 14560) (104976 * t + 7280) (by omega),
    s_val (104976 * t + 7280) (52488 * t + 3640) (by omega),
    s_val (52488 * t + 3640) (26244 * t + 1820) (by omega),
    s_val (26244 * t + 1820) (13122 * t + 910) (by omega)]
  omega

lemma desc_1435 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 1435) < 16384 * t + 1435 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1435) (49152 * t + 4306) (by omega),
    s_val (49152 * t + 4306) (24576 * t + 2153) (by omega),
    s_val (24576 * t + 2153) (73728 * t + 6460) (by omega),
    s_val (73728 * t + 6460) (36864 * t + 3230) (by omega),
    s_val (36864 * t + 3230) (18432 * t + 1615) (by omega),
    s_val (18432 * t + 1615) (55296 * t + 4846) (by omega),
    s_val (55296 * t + 4846) (27648 * t + 2423) (by omega),
    s_val (27648 * t + 2423) (82944 * t + 7270) (by omega),
    s_val (82944 * t + 7270) (41472 * t + 3635) (by omega),
    s_val (41472 * t + 3635) (124416 * t + 10906) (by omega),
    s_val (124416 * t + 10906) (62208 * t + 5453) (by omega),
    s_val (62208 * t + 5453) (186624 * t + 16360) (by omega),
    s_val (186624 * t + 16360) (93312 * t + 8180) (by omega),
    s_val (93312 * t + 8180) (46656 * t + 4090) (by omega),
    s_val (46656 * t + 4090) (23328 * t + 2045) (by omega),
    s_val (23328 * t + 2045) (69984 * t + 6136) (by omega),
    s_val (69984 * t + 6136) (34992 * t + 3068) (by omega),
    s_val (34992 * t + 3068) (17496 * t + 1534) (by omega),
    s_val (17496 * t + 1534) (8748 * t + 767) (by omega)]
  omega

lemma desc_1647 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 1647) < 16384 * t + 1647 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1647) (49152 * t + 4942) (by omega),
    s_val (49152 * t + 4942) (24576 * t + 2471) (by omega),
    s_val (24576 * t + 2471) (73728 * t + 7414) (by omega),
    s_val (73728 * t + 7414) (36864 * t + 3707) (by omega),
    s_val (36864 * t + 3707) (110592 * t + 11122) (by omega),
    s_val (110592 * t + 11122) (55296 * t + 5561) (by omega),
    s_val (55296 * t + 5561) (165888 * t + 16684) (by omega),
    s_val (165888 * t + 16684) (82944 * t + 8342) (by omega),
    s_val (82944 * t + 8342) (41472 * t + 4171) (by omega),
    s_val (41472 * t + 4171) (124416 * t + 12514) (by omega),
    s_val (124416 * t + 12514) (62208 * t + 6257) (by omega),
    s_val (62208 * t + 6257) (186624 * t + 18772) (by omega),
    s_val (186624 * t + 18772) (93312 * t + 9386) (by omega),
    s_val (93312 * t + 9386) (46656 * t + 4693) (by omega),
    s_val (46656 * t + 4693) (139968 * t + 14080) (by omega),
    s_val (139968 * t + 14080) (69984 * t + 7040) (by omega),
    s_val (69984 * t + 7040) (34992 * t + 3520) (by omega),
    s_val (34992 * t + 3520) (17496 * t + 1760) (by omega),
    s_val (17496 * t + 1760) (8748 * t + 880) (by omega)]
  omega

lemma desc_2203 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 2203) < 16384 * t + 2203 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2203) (49152 * t + 6610) (by omega),
    s_val (49152 * t + 6610) (24576 * t + 3305) (by omega),
    s_val (24576 * t + 3305) (73728 * t + 9916) (by omega),
    s_val (73728 * t + 9916) (36864 * t + 4958) (by omega),
    s_val (36864 * t + 4958) (18432 * t + 2479) (by omega),
    s_val (18432 * t + 2479) (55296 * t + 7438) (by omega),
    s_val (55296 * t + 7438) (27648 * t + 3719) (by omega),
    s_val (27648 * t + 3719) (82944 * t + 11158) (by omega),
    s_val (82944 * t + 11158) (41472 * t + 5579) (by omega),
    s_val (41472 * t + 5579) (124416 * t + 16738) (by omega),
    s_val (124416 * t + 16738) (62208 * t + 8369) (by omega),
    s_val (62208 * t + 8369) (186624 * t + 25108) (by omega),
    s_val (186624 * t + 25108) (93312 * t + 12554) (by omega),
    s_val (93312 * t + 12554) (46656 * t + 6277) (by omega),
    s_val (46656 * t + 6277) (139968 * t + 18832) (by omega),
    s_val (139968 * t + 18832) (69984 * t + 9416) (by omega),
    s_val (69984 * t + 9416) (34992 * t + 4708) (by omega),
    s_val (34992 * t + 4708) (17496 * t + 2354) (by omega),
    s_val (17496 * t + 2354) (8748 * t + 1177) (by omega)]
  omega

lemma desc_2431 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 2431) < 16384 * t + 2431 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2431) (49152 * t + 7294) (by omega),
    s_val (49152 * t + 7294) (24576 * t + 3647) (by omega),
    s_val (24576 * t + 3647) (73728 * t + 10942) (by omega),
    s_val (73728 * t + 10942) (36864 * t + 5471) (by omega),
    s_val (36864 * t + 5471) (110592 * t + 16414) (by omega),
    s_val (110592 * t + 16414) (55296 * t + 8207) (by omega),
    s_val (55296 * t + 8207) (165888 * t + 24622) (by omega),
    s_val (165888 * t + 24622) (82944 * t + 12311) (by omega),
    s_val (82944 * t + 12311) (248832 * t + 36934) (by omega),
    s_val (248832 * t + 36934) (124416 * t + 18467) (by omega),
    s_val (124416 * t + 18467) (373248 * t + 55402) (by omega),
    s_val (373248 * t + 55402) (186624 * t + 27701) (by omega),
    s_val (186624 * t + 27701) (559872 * t + 83104) (by omega),
    s_val (559872 * t + 83104) (279936 * t + 41552) (by omega),
    s_val (279936 * t + 41552) (139968 * t + 20776) (by omega),
    s_val (139968 * t + 20776) (69984 * t + 10388) (by omega),
    s_val (69984 * t + 10388) (34992 * t + 5194) (by omega),
    s_val (34992 * t + 5194) (17496 * t + 2597) (by omega),
    s_val (17496 * t + 2597) (52488 * t + 7792) (by omega),
    s_val (52488 * t + 7792) (26244 * t + 3896) (by omega),
    s_val (26244 * t + 3896) (13122 * t + 1948) (by omega)]
  omega

lemma desc_2663 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 2663) < 16384 * t + 2663 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2663) (49152 * t + 7990) (by omega),
    s_val (49152 * t + 7990) (24576 * t + 3995) (by omega),
    s_val (24576 * t + 3995) (73728 * t + 11986) (by omega),
    s_val (73728 * t + 11986) (36864 * t + 5993) (by omega),
    s_val (36864 * t + 5993) (110592 * t + 17980) (by omega),
    s_val (110592 * t + 17980) (55296 * t + 8990) (by omega),
    s_val (55296 * t + 8990) (27648 * t + 4495) (by omega),
    s_val (27648 * t + 4495) (82944 * t + 13486) (by omega),
    s_val (82944 * t + 13486) (41472 * t + 6743) (by omega),
    s_val (41472 * t + 6743) (124416 * t + 20230) (by omega),
    s_val (124416 * t + 20230) (62208 * t + 10115) (by omega),
    s_val (62208 * t + 10115) (186624 * t + 30346) (by omega),
    s_val (186624 * t + 30346) (93312 * t + 15173) (by omega),
    s_val (93312 * t + 15173) (279936 * t + 45520) (by omega),
    s_val (279936 * t + 45520) (139968 * t + 22760) (by omega),
    s_val (139968 * t + 22760) (69984 * t + 11380) (by omega),
    s_val (69984 * t + 11380) (34992 * t + 5690) (by omega),
    s_val (34992 * t + 5690) (17496 * t + 2845) (by omega),
    s_val (17496 * t + 2845) (52488 * t + 8536) (by omega),
    s_val (52488 * t + 8536) (26244 * t + 4268) (by omega),
    s_val (26244 * t + 4268) (13122 * t + 2134) (by omega)]
  omega

lemma desc_2907 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 2907) < 16384 * t + 2907 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2907) (49152 * t + 8722) (by omega),
    s_val (49152 * t + 8722) (24576 * t + 4361) (by omega),
    s_val (24576 * t + 4361) (73728 * t + 13084) (by omega),
    s_val (73728 * t + 13084) (36864 * t + 6542) (by omega),
    s_val (36864 * t + 6542) (18432 * t + 3271) (by omega),
    s_val (18432 * t + 3271) (55296 * t + 9814) (by omega),
    s_val (55296 * t + 9814) (27648 * t + 4907) (by omega),
    s_val (27648 * t + 4907) (82944 * t + 14722) (by omega),
    s_val (82944 * t + 14722) (41472 * t + 7361) (by omega),
    s_val (41472 * t + 7361) (124416 * t + 22084) (by omega),
    s_val (124416 * t + 22084) (62208 * t + 11042) (by omega),
    s_val (62208 * t + 11042) (31104 * t + 5521) (by omega),
    s_val (31104 * t + 5521) (93312 * t + 16564) (by omega),
    s_val (93312 * t + 16564) (46656 * t + 8282) (by omega),
    s_val (46656 * t + 8282) (23328 * t + 4141) (by omega),
    s_val (23328 * t + 4141) (69984 * t + 12424) (by omega),
    s_val (69984 * t + 12424) (34992 * t + 6212) (by omega),
    s_val (34992 * t + 6212) (17496 * t + 3106) (by omega),
    s_val (17496 * t + 3106) (8748 * t + 1553) (by omega)]
  omega

lemma desc_3455 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 3455) < 16384 * t + 3455 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3455) (49152 * t + 10366) (by omega),
    s_val (49152 * t + 10366) (24576 * t + 5183) (by omega),
    s_val (24576 * t + 5183) (73728 * t + 15550) (by omega),
    s_val (73728 * t + 15550) (36864 * t + 7775) (by omega),
    s_val (36864 * t + 7775) (110592 * t + 23326) (by omega),
    s_val (110592 * t + 23326) (55296 * t + 11663) (by omega),
    s_val (55296 * t + 11663) (165888 * t + 34990) (by omega),
    s_val (165888 * t + 34990) (82944 * t + 17495) (by omega),
    s_val (82944 * t + 17495) (248832 * t + 52486) (by omega),
    s_val (248832 * t + 52486) (124416 * t + 26243) (by omega),
    s_val (124416 * t + 26243) (373248 * t + 78730) (by omega),
    s_val (373248 * t + 78730) (186624 * t + 39365) (by omega),
    s_val (186624 * t + 39365) (559872 * t + 118096) (by omega),
    s_val (559872 * t + 118096) (279936 * t + 59048) (by omega),
    s_val (279936 * t + 59048) (139968 * t + 29524) (by omega),
    s_val (139968 * t + 29524) (69984 * t + 14762) (by omega),
    s_val (69984 * t + 14762) (34992 * t + 7381) (by omega),
    s_val (34992 * t + 7381) (104976 * t + 22144) (by omega),
    s_val (104976 * t + 22144) (52488 * t + 11072) (by omega),
    s_val (52488 * t + 11072) (26244 * t + 5536) (by omega),
    s_val (26244 * t + 5536) (13122 * t + 2768) (by omega)]
  omega

lemma desc_3483 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 3483) < 16384 * t + 3483 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3483) (49152 * t + 10450) (by omega),
    s_val (49152 * t + 10450) (24576 * t + 5225) (by omega),
    s_val (24576 * t + 5225) (73728 * t + 15676) (by omega),
    s_val (73728 * t + 15676) (36864 * t + 7838) (by omega),
    s_val (36864 * t + 7838) (18432 * t + 3919) (by omega),
    s_val (18432 * t + 3919) (55296 * t + 11758) (by omega),
    s_val (55296 * t + 11758) (27648 * t + 5879) (by omega),
    s_val (27648 * t + 5879) (82944 * t + 17638) (by omega),
    s_val (82944 * t + 17638) (41472 * t + 8819) (by omega),
    s_val (41472 * t + 8819) (124416 * t + 26458) (by omega),
    s_val (124416 * t + 26458) (62208 * t + 13229) (by omega),
    s_val (62208 * t + 13229) (186624 * t + 39688) (by omega),
    s_val (186624 * t + 39688) (93312 * t + 19844) (by omega),
    s_val (93312 * t + 19844) (46656 * t + 9922) (by omega),
    s_val (46656 * t + 9922) (23328 * t + 4961) (by omega),
    s_val (23328 * t + 4961) (69984 * t + 14884) (by omega),
    s_val (69984 * t + 14884) (34992 * t + 7442) (by omega),
    s_val (34992 * t + 7442) (17496 * t + 3721) (by omega),
    s_val (17496 * t + 3721) (52488 * t + 11164) (by omega),
    s_val (52488 * t + 11164) (26244 * t + 5582) (by omega),
    s_val (26244 * t + 5582) (13122 * t + 2791) (by omega)]
  omega

lemma desc_3675 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 3675) < 16384 * t + 3675 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3675) (49152 * t + 11026) (by omega),
    s_val (49152 * t + 11026) (24576 * t + 5513) (by omega),
    s_val (24576 * t + 5513) (73728 * t + 16540) (by omega),
    s_val (73728 * t + 16540) (36864 * t + 8270) (by omega),
    s_val (36864 * t + 8270) (18432 * t + 4135) (by omega),
    s_val (18432 * t + 4135) (55296 * t + 12406) (by omega),
    s_val (55296 * t + 12406) (27648 * t + 6203) (by omega),
    s_val (27648 * t + 6203) (82944 * t + 18610) (by omega),
    s_val (82944 * t + 18610) (41472 * t + 9305) (by omega),
    s_val (41472 * t + 9305) (124416 * t + 27916) (by omega),
    s_val (124416 * t + 27916) (62208 * t + 13958) (by omega),
    s_val (62208 * t + 13958) (31104 * t + 6979) (by omega),
    s_val (31104 * t + 6979) (93312 * t + 20938) (by omega),
    s_val (93312 * t + 20938) (46656 * t + 10469) (by omega),
    s_val (46656 * t + 10469) (139968 * t + 31408) (by omega),
    s_val (139968 * t + 31408) (69984 * t + 15704) (by omega),
    s_val (69984 * t + 15704) (34992 * t + 7852) (by omega),
    s_val (34992 * t + 7852) (17496 * t + 3926) (by omega),
    s_val (17496 * t + 3926) (8748 * t + 1963) (by omega)]
  omega

lemma desc_3687 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 3687) < 16384 * t + 3687 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3687) (49152 * t + 11062) (by omega),
    s_val (49152 * t + 11062) (24576 * t + 5531) (by omega),
    s_val (24576 * t + 5531) (73728 * t + 16594) (by omega),
    s_val (73728 * t + 16594) (36864 * t + 8297) (by omega),
    s_val (36864 * t + 8297) (110592 * t + 24892) (by omega),
    s_val (110592 * t + 24892) (55296 * t + 12446) (by omega),
    s_val (55296 * t + 12446) (27648 * t + 6223) (by omega),
    s_val (27648 * t + 6223) (82944 * t + 18670) (by omega),
    s_val (82944 * t + 18670) (41472 * t + 9335) (by omega),
    s_val (41472 * t + 9335) (124416 * t + 28006) (by omega),
    s_val (124416 * t + 28006) (62208 * t + 14003) (by omega),
    s_val (62208 * t + 14003) (186624 * t + 42010) (by omega),
    s_val (186624 * t + 42010) (93312 * t + 21005) (by omega),
    s_val (93312 * t + 21005) (279936 * t + 63016) (by omega),
    s_val (279936 * t + 63016) (139968 * t + 31508) (by omega),
    s_val (139968 * t + 31508) (69984 * t + 15754) (by omega),
    s_val (69984 * t + 15754) (34992 * t + 7877) (by omega),
    s_val (34992 * t + 7877) (104976 * t + 23632) (by omega),
    s_val (104976 * t + 23632) (52488 * t + 11816) (by omega),
    s_val (52488 * t + 11816) (26244 * t + 5908) (by omega),
    s_val (26244 * t + 5908) (13122 * t + 2954) (by omega)]
  omega

lemma desc_3967 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 3967) < 16384 * t + 3967 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3967) (49152 * t + 11902) (by omega),
    s_val (49152 * t + 11902) (24576 * t + 5951) (by omega),
    s_val (24576 * t + 5951) (73728 * t + 17854) (by omega),
    s_val (73728 * t + 17854) (36864 * t + 8927) (by omega),
    s_val (36864 * t + 8927) (110592 * t + 26782) (by omega),
    s_val (110592 * t + 26782) (55296 * t + 13391) (by omega),
    s_val (55296 * t + 13391) (165888 * t + 40174) (by omega),
    s_val (165888 * t + 40174) (82944 * t + 20087) (by omega),
    s_val (82944 * t + 20087) (248832 * t + 60262) (by omega),
    s_val (248832 * t + 60262) (124416 * t + 30131) (by omega),
    s_val (124416 * t + 30131) (373248 * t + 90394) (by omega),
    s_val (373248 * t + 90394) (186624 * t + 45197) (by omega),
    s_val (186624 * t + 45197) (559872 * t + 135592) (by omega),
    s_val (559872 * t + 135592) (279936 * t + 67796) (by omega),
    s_val (279936 * t + 67796) (139968 * t + 33898) (by omega),
    s_val (139968 * t + 33898) (69984 * t + 16949) (by omega),
    s_val (69984 * t + 16949) (209952 * t + 50848) (by omega),
    s_val (209952 * t + 50848) (104976 * t + 25424) (by omega),
    s_val (104976 * t + 25424) (52488 * t + 12712) (by omega),
    s_val (52488 * t + 12712) (26244 * t + 6356) (by omega),
    s_val (26244 * t + 6356) (13122 * t + 3178) (by omega)]
  omega

lemma desc_4199 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4199) < 16384 * t + 4199 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4199) (49152 * t + 12598) (by omega),
    s_val (49152 * t + 12598) (24576 * t + 6299) (by omega),
    s_val (24576 * t + 6299) (73728 * t + 18898) (by omega),
    s_val (73728 * t + 18898) (36864 * t + 9449) (by omega),
    s_val (36864 * t + 9449) (110592 * t + 28348) (by omega),
    s_val (110592 * t + 28348) (55296 * t + 14174) (by omega),
    s_val (55296 * t + 14174) (27648 * t + 7087) (by omega),
    s_val (27648 * t + 7087) (82944 * t + 21262) (by omega),
    s_val (82944 * t + 21262) (41472 * t + 10631) (by omega),
    s_val (41472 * t + 10631) (124416 * t + 31894) (by omega),
    s_val (124416 * t + 31894) (62208 * t + 15947) (by omega),
    s_val (62208 * t + 15947) (186624 * t + 47842) (by omega),
    s_val (186624 * t + 47842) (93312 * t + 23921) (by omega),
    s_val (93312 * t + 23921) (279936 * t + 71764) (by omega),
    s_val (279936 * t + 71764) (139968 * t + 35882) (by omega),
    s_val (139968 * t + 35882) (69984 * t + 17941) (by omega),
    s_val (69984 * t + 17941) (209952 * t + 53824) (by omega),
    s_val (209952 * t + 53824) (104976 * t + 26912) (by omega),
    s_val (104976 * t + 26912) (52488 * t + 13456) (by omega),
    s_val (52488 * t + 13456) (26244 * t + 6728) (by omega),
    s_val (26244 * t + 6728) (13122 * t + 3364) (by omega)]
  omega

lemma desc_4223 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4223) < 16384 * t + 4223 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4223) (49152 * t + 12670) (by omega),
    s_val (49152 * t + 12670) (24576 * t + 6335) (by omega),
    s_val (24576 * t + 6335) (73728 * t + 19006) (by omega),
    s_val (73728 * t + 19006) (36864 * t + 9503) (by omega),
    s_val (36864 * t + 9503) (110592 * t + 28510) (by omega),
    s_val (110592 * t + 28510) (55296 * t + 14255) (by omega),
    s_val (55296 * t + 14255) (165888 * t + 42766) (by omega),
    s_val (165888 * t + 42766) (82944 * t + 21383) (by omega),
    s_val (82944 * t + 21383) (248832 * t + 64150) (by omega),
    s_val (248832 * t + 64150) (124416 * t + 32075) (by omega),
    s_val (124416 * t + 32075) (373248 * t + 96226) (by omega),
    s_val (373248 * t + 96226) (186624 * t + 48113) (by omega),
    s_val (186624 * t + 48113) (559872 * t + 144340) (by omega),
    s_val (559872 * t + 144340) (279936 * t + 72170) (by omega),
    s_val (279936 * t + 72170) (139968 * t + 36085) (by omega),
    s_val (139968 * t + 36085) (419904 * t + 108256) (by omega),
    s_val (419904 * t + 108256) (209952 * t + 54128) (by omega),
    s_val (209952 * t + 54128) (104976 * t + 27064) (by omega),
    s_val (104976 * t + 27064) (52488 * t + 13532) (by omega),
    s_val (52488 * t + 13532) (26244 * t + 6766) (by omega),
    s_val (26244 * t + 6766) (13122 * t + 3383) (by omega)]
  omega

lemma desc_4251 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4251) < 16384 * t + 4251 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4251) (49152 * t + 12754) (by omega),
    s_val (49152 * t + 12754) (24576 * t + 6377) (by omega),
    s_val (24576 * t + 6377) (73728 * t + 19132) (by omega),
    s_val (73728 * t + 19132) (36864 * t + 9566) (by omega),
    s_val (36864 * t + 9566) (18432 * t + 4783) (by omega),
    s_val (18432 * t + 4783) (55296 * t + 14350) (by omega),
    s_val (55296 * t + 14350) (27648 * t + 7175) (by omega),
    s_val (27648 * t + 7175) (82944 * t + 21526) (by omega),
    s_val (82944 * t + 21526) (41472 * t + 10763) (by omega),
    s_val (41472 * t + 10763) (124416 * t + 32290) (by omega),
    s_val (124416 * t + 32290) (62208 * t + 16145) (by omega),
    s_val (62208 * t + 16145) (186624 * t + 48436) (by omega),
    s_val (186624 * t + 48436) (93312 * t + 24218) (by omega),
    s_val (93312 * t + 24218) (46656 * t + 12109) (by omega),
    s_val (46656 * t + 12109) (139968 * t + 36328) (by omega),
    s_val (139968 * t + 36328) (69984 * t + 18164) (by omega),
    s_val (69984 * t + 18164) (34992 * t + 9082) (by omega),
    s_val (34992 * t + 9082) (17496 * t + 4541) (by omega),
    s_val (17496 * t + 4541) (52488 * t + 13624) (by omega),
    s_val (52488 * t + 13624) (26244 * t + 6812) (by omega),
    s_val (26244 * t + 6812) (13122 * t + 3406) (by omega)]
  omega

lemma desc_4455 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4455) < 16384 * t + 4455 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4455) (49152 * t + 13366) (by omega),
    s_val (49152 * t + 13366) (24576 * t + 6683) (by omega),
    s_val (24576 * t + 6683) (73728 * t + 20050) (by omega),
    s_val (73728 * t + 20050) (36864 * t + 10025) (by omega),
    s_val (36864 * t + 10025) (110592 * t + 30076) (by omega),
    s_val (110592 * t + 30076) (55296 * t + 15038) (by omega),
    s_val (55296 * t + 15038) (27648 * t + 7519) (by omega),
    s_val (27648 * t + 7519) (82944 * t + 22558) (by omega),
    s_val (82944 * t + 22558) (41472 * t + 11279) (by omega),
    s_val (41472 * t + 11279) (124416 * t + 33838) (by omega),
    s_val (124416 * t + 33838) (62208 * t + 16919) (by omega),
    s_val (62208 * t + 16919) (186624 * t + 50758) (by omega),
    s_val (186624 * t + 50758) (93312 * t + 25379) (by omega),
    s_val (93312 * t + 25379) (279936 * t + 76138) (by omega),
    s_val (279936 * t + 76138) (139968 * t + 38069) (by omega),
    s_val (139968 * t + 38069) (419904 * t + 114208) (by omega),
    s_val (419904 * t + 114208) (209952 * t + 57104) (by omega),
    s_val (209952 * t + 57104) (104976 * t + 28552) (by omega),
    s_val (104976 * t + 28552) (52488 * t + 14276) (by omega),
    s_val (52488 * t + 14276) (26244 * t + 7138) (by omega),
    s_val (26244 * t + 7138) (13122 * t + 3569) (by omega)]
  omega

lemma desc_4479 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4479) < 16384 * t + 4479 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4479) (49152 * t + 13438) (by omega),
    s_val (49152 * t + 13438) (24576 * t + 6719) (by omega),
    s_val (24576 * t + 6719) (73728 * t + 20158) (by omega),
    s_val (73728 * t + 20158) (36864 * t + 10079) (by omega),
    s_val (36864 * t + 10079) (110592 * t + 30238) (by omega),
    s_val (110592 * t + 30238) (55296 * t + 15119) (by omega),
    s_val (55296 * t + 15119) (165888 * t + 45358) (by omega),
    s_val (165888 * t + 45358) (82944 * t + 22679) (by omega),
    s_val (82944 * t + 22679) (248832 * t + 68038) (by omega),
    s_val (248832 * t + 68038) (124416 * t + 34019) (by omega),
    s_val (124416 * t + 34019) (373248 * t + 102058) (by omega),
    s_val (373248 * t + 102058) (186624 * t + 51029) (by omega),
    s_val (186624 * t + 51029) (559872 * t + 153088) (by omega),
    s_val (559872 * t + 153088) (279936 * t + 76544) (by omega),
    s_val (279936 * t + 76544) (139968 * t + 38272) (by omega),
    s_val (139968 * t + 38272) (69984 * t + 19136) (by omega),
    s_val (69984 * t + 19136) (34992 * t + 9568) (by omega),
    s_val (34992 * t + 9568) (17496 * t + 4784) (by omega),
    s_val (17496 * t + 4784) (8748 * t + 2392) (by omega)]
  omega

lemma desc_4507 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4507) < 16384 * t + 4507 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4507) (49152 * t + 13522) (by omega),
    s_val (49152 * t + 13522) (24576 * t + 6761) (by omega),
    s_val (24576 * t + 6761) (73728 * t + 20284) (by omega),
    s_val (73728 * t + 20284) (36864 * t + 10142) (by omega),
    s_val (36864 * t + 10142) (18432 * t + 5071) (by omega),
    s_val (18432 * t + 5071) (55296 * t + 15214) (by omega),
    s_val (55296 * t + 15214) (27648 * t + 7607) (by omega),
    s_val (27648 * t + 7607) (82944 * t + 22822) (by omega),
    s_val (82944 * t + 22822) (41472 * t + 11411) (by omega),
    s_val (41472 * t + 11411) (124416 * t + 34234) (by omega),
    s_val (124416 * t + 34234) (62208 * t + 17117) (by omega),
    s_val (62208 * t + 17117) (186624 * t + 51352) (by omega),
    s_val (186624 * t + 51352) (93312 * t + 25676) (by omega),
    s_val (93312 * t + 25676) (46656 * t + 12838) (by omega),
    s_val (46656 * t + 12838) (23328 * t + 6419) (by omega),
    s_val (23328 * t + 6419) (69984 * t + 19258) (by omega),
    s_val (69984 * t + 19258) (34992 * t + 9629) (by omega),
    s_val (34992 * t + 9629) (104976 * t + 28888) (by omega),
    s_val (104976 * t + 28888) (52488 * t + 14444) (by omega),
    s_val (52488 * t + 14444) (26244 * t + 7222) (by omega),
    s_val (26244 * t + 7222) (13122 * t + 3611) (by omega)]
  omega

lemma desc_4711 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4711) < 16384 * t + 4711 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4711) (49152 * t + 14134) (by omega),
    s_val (49152 * t + 14134) (24576 * t + 7067) (by omega),
    s_val (24576 * t + 7067) (73728 * t + 21202) (by omega),
    s_val (73728 * t + 21202) (36864 * t + 10601) (by omega),
    s_val (36864 * t + 10601) (110592 * t + 31804) (by omega),
    s_val (110592 * t + 31804) (55296 * t + 15902) (by omega),
    s_val (55296 * t + 15902) (27648 * t + 7951) (by omega),
    s_val (27648 * t + 7951) (82944 * t + 23854) (by omega),
    s_val (82944 * t + 23854) (41472 * t + 11927) (by omega),
    s_val (41472 * t + 11927) (124416 * t + 35782) (by omega),
    s_val (124416 * t + 35782) (62208 * t + 17891) (by omega),
    s_val (62208 * t + 17891) (186624 * t + 53674) (by omega),
    s_val (186624 * t + 53674) (93312 * t + 26837) (by omega),
    s_val (93312 * t + 26837) (279936 * t + 80512) (by omega),
    s_val (279936 * t + 80512) (139968 * t + 40256) (by omega),
    s_val (139968 * t + 40256) (69984 * t + 20128) (by omega),
    s_val (69984 * t + 20128) (34992 * t + 10064) (by omega),
    s_val (34992 * t + 10064) (17496 * t + 5032) (by omega),
    s_val (17496 * t + 5032) (8748 * t + 2516) (by omega)]
  omega

lemma desc_4955 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4955) < 16384 * t + 4955 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4955) (49152 * t + 14866) (by omega),
    s_val (49152 * t + 14866) (24576 * t + 7433) (by omega),
    s_val (24576 * t + 7433) (73728 * t + 22300) (by omega),
    s_val (73728 * t + 22300) (36864 * t + 11150) (by omega),
    s_val (36864 * t + 11150) (18432 * t + 5575) (by omega),
    s_val (18432 * t + 5575) (55296 * t + 16726) (by omega),
    s_val (55296 * t + 16726) (27648 * t + 8363) (by omega),
    s_val (27648 * t + 8363) (82944 * t + 25090) (by omega),
    s_val (82944 * t + 25090) (41472 * t + 12545) (by omega),
    s_val (41472 * t + 12545) (124416 * t + 37636) (by omega),
    s_val (124416 * t + 37636) (62208 * t + 18818) (by omega),
    s_val (62208 * t + 18818) (31104 * t + 9409) (by omega),
    s_val (31104 * t + 9409) (93312 * t + 28228) (by omega),
    s_val (93312 * t + 28228) (46656 * t + 14114) (by omega),
    s_val (46656 * t + 14114) (23328 * t + 7057) (by omega),
    s_val (23328 * t + 7057) (69984 * t + 21172) (by omega),
    s_val (69984 * t + 21172) (34992 * t + 10586) (by omega),
    s_val (34992 * t + 10586) (17496 * t + 5293) (by omega),
    s_val (17496 * t + 5293) (52488 * t + 15880) (by omega),
    s_val (52488 * t + 15880) (26244 * t + 7940) (by omega),
    s_val (26244 * t + 7940) (13122 * t + 3970) (by omega)]
  omega

lemma desc_4975 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4975) < 16384 * t + 4975 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4975) (49152 * t + 14926) (by omega),
    s_val (49152 * t + 14926) (24576 * t + 7463) (by omega),
    s_val (24576 * t + 7463) (73728 * t + 22390) (by omega),
    s_val (73728 * t + 22390) (36864 * t + 11195) (by omega),
    s_val (36864 * t + 11195) (110592 * t + 33586) (by omega),
    s_val (110592 * t + 33586) (55296 * t + 16793) (by omega),
    s_val (55296 * t + 16793) (165888 * t + 50380) (by omega),
    s_val (165888 * t + 50380) (82944 * t + 25190) (by omega),
    s_val (82944 * t + 25190) (41472 * t + 12595) (by omega),
    s_val (41472 * t + 12595) (124416 * t + 37786) (by omega),
    s_val (124416 * t + 37786) (62208 * t + 18893) (by omega),
    s_val (62208 * t + 18893) (186624 * t + 56680) (by omega),
    s_val (186624 * t + 56680) (93312 * t + 28340) (by omega),
    s_val (93312 * t + 28340) (46656 * t + 14170) (by omega),
    s_val (46656 * t + 14170) (23328 * t + 7085) (by omega),
    s_val (23328 * t + 7085) (69984 * t + 21256) (by omega),
    s_val (69984 * t + 21256) (34992 * t + 10628) (by omega),
    s_val (34992 * t + 10628) (17496 * t + 5314) (by omega),
    s_val (17496 * t + 5314) (8748 * t + 2657) (by omega)]
  omega

lemma desc_5275 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5275) < 16384 * t + 5275 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5275) (49152 * t + 15826) (by omega),
    s_val (49152 * t + 15826) (24576 * t + 7913) (by omega),
    s_val (24576 * t + 7913) (73728 * t + 23740) (by omega),
    s_val (73728 * t + 23740) (36864 * t + 11870) (by omega),
    s_val (36864 * t + 11870) (18432 * t + 5935) (by omega),
    s_val (18432 * t + 5935) (55296 * t + 17806) (by omega),
    s_val (55296 * t + 17806) (27648 * t + 8903) (by omega),
    s_val (27648 * t + 8903) (82944 * t + 26710) (by omega),
    s_val (82944 * t + 26710) (41472 * t + 13355) (by omega),
    s_val (41472 * t + 13355) (124416 * t + 40066) (by omega),
    s_val (124416 * t + 40066) (62208 * t + 20033) (by omega),
    s_val (62208 * t + 20033) (186624 * t + 60100) (by omega),
    s_val (186624 * t + 60100) (93312 * t + 30050) (by omega),
    s_val (93312 * t + 30050) (46656 * t + 15025) (by omega),
    s_val (46656 * t + 15025) (139968 * t + 45076) (by omega),
    s_val (139968 * t + 45076) (69984 * t + 22538) (by omega),
    s_val (69984 * t + 22538) (34992 * t + 11269) (by omega),
    s_val (34992 * t + 11269) (104976 * t + 33808) (by omega),
    s_val (104976 * t + 33808) (52488 * t + 16904) (by omega),
    s_val (52488 * t + 16904) (26244 * t + 8452) (by omega),
    s_val (26244 * t + 8452) (13122 * t + 4226) (by omega)]
  omega

lemma desc_5531 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5531) < 16384 * t + 5531 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5531) (49152 * t + 16594) (by omega),
    s_val (49152 * t + 16594) (24576 * t + 8297) (by omega),
    s_val (24576 * t + 8297) (73728 * t + 24892) (by omega),
    s_val (73728 * t + 24892) (36864 * t + 12446) (by omega),
    s_val (36864 * t + 12446) (18432 * t + 6223) (by omega),
    s_val (18432 * t + 6223) (55296 * t + 18670) (by omega),
    s_val (55296 * t + 18670) (27648 * t + 9335) (by omega),
    s_val (27648 * t + 9335) (82944 * t + 28006) (by omega),
    s_val (82944 * t + 28006) (41472 * t + 14003) (by omega),
    s_val (41472 * t + 14003) (124416 * t + 42010) (by omega),
    s_val (124416 * t + 42010) (62208 * t + 21005) (by omega),
    s_val (62208 * t + 21005) (186624 * t + 63016) (by omega),
    s_val (186624 * t + 63016) (93312 * t + 31508) (by omega),
    s_val (93312 * t + 31508) (46656 * t + 15754) (by omega),
    s_val (46656 * t + 15754) (23328 * t + 7877) (by omega),
    s_val (23328 * t + 7877) (69984 * t + 23632) (by omega),
    s_val (69984 * t + 23632) (34992 * t + 11816) (by omega),
    s_val (34992 * t + 11816) (17496 * t + 5908) (by omega),
    s_val (17496 * t + 5908) (8748 * t + 2954) (by omega)]
  omega

lemma desc_5723 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5723) < 16384 * t + 5723 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5723) (49152 * t + 17170) (by omega),
    s_val (49152 * t + 17170) (24576 * t + 8585) (by omega),
    s_val (24576 * t + 8585) (73728 * t + 25756) (by omega),
    s_val (73728 * t + 25756) (36864 * t + 12878) (by omega),
    s_val (36864 * t + 12878) (18432 * t + 6439) (by omega),
    s_val (18432 * t + 6439) (55296 * t + 19318) (by omega),
    s_val (55296 * t + 19318) (27648 * t + 9659) (by omega),
    s_val (27648 * t + 9659) (82944 * t + 28978) (by omega),
    s_val (82944 * t + 28978) (41472 * t + 14489) (by omega),
    s_val (41472 * t + 14489) (124416 * t + 43468) (by omega),
    s_val (124416 * t + 43468) (62208 * t + 21734) (by omega),
    s_val (62208 * t + 21734) (31104 * t + 10867) (by omega),
    s_val (31104 * t + 10867) (93312 * t + 32602) (by omega),
    s_val (93312 * t + 32602) (46656 * t + 16301) (by omega),
    s_val (46656 * t + 16301) (139968 * t + 48904) (by omega),
    s_val (139968 * t + 48904) (69984 * t + 24452) (by omega),
    s_val (69984 * t + 24452) (34992 * t + 12226) (by omega),
    s_val (34992 * t + 12226) (17496 * t + 6113) (by omega),
    s_val (17496 * t + 6113) (52488 * t + 18340) (by omega),
    s_val (52488 * t + 18340) (26244 * t + 9170) (by omega),
    s_val (26244 * t + 9170) (13122 * t + 4585) (by omega)]
  omega

lemma desc_5743 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5743) < 16384 * t + 5743 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5743) (49152 * t + 17230) (by omega),
    s_val (49152 * t + 17230) (24576 * t + 8615) (by omega),
    s_val (24576 * t + 8615) (73728 * t + 25846) (by omega),
    s_val (73728 * t + 25846) (36864 * t + 12923) (by omega),
    s_val (36864 * t + 12923) (110592 * t + 38770) (by omega),
    s_val (110592 * t + 38770) (55296 * t + 19385) (by omega),
    s_val (55296 * t + 19385) (165888 * t + 58156) (by omega),
    s_val (165888 * t + 58156) (82944 * t + 29078) (by omega),
    s_val (82944 * t + 29078) (41472 * t + 14539) (by omega),
    s_val (41472 * t + 14539) (124416 * t + 43618) (by omega),
    s_val (124416 * t + 43618) (62208 * t + 21809) (by omega),
    s_val (62208 * t + 21809) (186624 * t + 65428) (by omega),
    s_val (186624 * t + 65428) (93312 * t + 32714) (by omega),
    s_val (93312 * t + 32714) (46656 * t + 16357) (by omega),
    s_val (46656 * t + 16357) (139968 * t + 49072) (by omega),
    s_val (139968 * t + 49072) (69984 * t + 24536) (by omega),
    s_val (69984 * t + 24536) (34992 * t + 12268) (by omega),
    s_val (34992 * t + 12268) (17496 * t + 6134) (by omega),
    s_val (17496 * t + 6134) (8748 * t + 3067) (by omega)]
  omega

lemma desc_5979 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5979) < 16384 * t + 5979 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5979) (49152 * t + 17938) (by omega),
    s_val (49152 * t + 17938) (24576 * t + 8969) (by omega),
    s_val (24576 * t + 8969) (73728 * t + 26908) (by omega),
    s_val (73728 * t + 26908) (36864 * t + 13454) (by omega),
    s_val (36864 * t + 13454) (18432 * t + 6727) (by omega),
    s_val (18432 * t + 6727) (55296 * t + 20182) (by omega),
    s_val (55296 * t + 20182) (27648 * t + 10091) (by omega),
    s_val (27648 * t + 10091) (82944 * t + 30274) (by omega),
    s_val (82944 * t + 30274) (41472 * t + 15137) (by omega),
    s_val (41472 * t + 15137) (124416 * t + 45412) (by omega),
    s_val (124416 * t + 45412) (62208 * t + 22706) (by omega),
    s_val (62208 * t + 22706) (31104 * t + 11353) (by omega),
    s_val (31104 * t + 11353) (93312 * t + 34060) (by omega),
    s_val (93312 * t + 34060) (46656 * t + 17030) (by omega),
    s_val (46656 * t + 17030) (23328 * t + 8515) (by omega),
    s_val (23328 * t + 8515) (69984 * t + 25546) (by omega),
    s_val (69984 * t + 25546) (34992 * t + 12773) (by omega),
    s_val (34992 * t + 12773) (104976 * t + 38320) (by omega),
    s_val (104976 * t + 38320) (52488 * t + 19160) (by omega),
    s_val (52488 * t + 19160) (26244 * t + 9580) (by omega),
    s_val (26244 * t + 9580) (13122 * t + 4790) (by omega)]
  omega

lemma desc_6299 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 6299) < 16384 * t + 6299 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6299) (49152 * t + 18898) (by omega),
    s_val (49152 * t + 18898) (24576 * t + 9449) (by omega),
    s_val (24576 * t + 9449) (73728 * t + 28348) (by omega),
    s_val (73728 * t + 28348) (36864 * t + 14174) (by omega),
    s_val (36864 * t + 14174) (18432 * t + 7087) (by omega),
    s_val (18432 * t + 7087) (55296 * t + 21262) (by omega),
    s_val (55296 * t + 21262) (27648 * t + 10631) (by omega),
    s_val (27648 * t + 10631) (82944 * t + 31894) (by omega),
    s_val (82944 * t + 31894) (41472 * t + 15947) (by omega),
    s_val (41472 * t + 15947) (124416 * t + 47842) (by omega),
    s_val (124416 * t + 47842) (62208 * t + 23921) (by omega),
    s_val (62208 * t + 23921) (186624 * t + 71764) (by omega),
    s_val (186624 * t + 71764) (93312 * t + 35882) (by omega),
    s_val (93312 * t + 35882) (46656 * t + 17941) (by omega),
    s_val (46656 * t + 17941) (139968 * t + 53824) (by omega),
    s_val (139968 * t + 53824) (69984 * t + 26912) (by omega),
    s_val (69984 * t + 26912) (34992 * t + 13456) (by omega),
    s_val (34992 * t + 13456) (17496 * t + 6728) (by omega),
    s_val (17496 * t + 6728) (8748 * t + 3364) (by omega)]
  omega

lemma desc_6747 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 6747) < 16384 * t + 6747 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6747) (49152 * t + 20242) (by omega),
    s_val (49152 * t + 20242) (24576 * t + 10121) (by omega),
    s_val (24576 * t + 10121) (73728 * t + 30364) (by omega),
    s_val (73728 * t + 30364) (36864 * t + 15182) (by omega),
    s_val (36864 * t + 15182) (18432 * t + 7591) (by omega),
    s_val (18432 * t + 7591) (55296 * t + 22774) (by omega),
    s_val (55296 * t + 22774) (27648 * t + 11387) (by omega),
    s_val (27648 * t + 11387) (82944 * t + 34162) (by omega),
    s_val (82944 * t + 34162) (41472 * t + 17081) (by omega),
    s_val (41472 * t + 17081) (124416 * t + 51244) (by omega),
    s_val (124416 * t + 51244) (62208 * t + 25622) (by omega),
    s_val (62208 * t + 25622) (31104 * t + 12811) (by omega),
    s_val (31104 * t + 12811) (93312 * t + 38434) (by omega),
    s_val (93312 * t + 38434) (46656 * t + 19217) (by omega),
    s_val (46656 * t + 19217) (139968 * t + 57652) (by omega),
    s_val (139968 * t + 57652) (69984 * t + 28826) (by omega),
    s_val (69984 * t + 28826) (34992 * t + 14413) (by omega),
    s_val (34992 * t + 14413) (104976 * t + 43240) (by omega),
    s_val (104976 * t + 43240) (52488 * t + 21620) (by omega),
    s_val (52488 * t + 21620) (26244 * t + 10810) (by omega),
    s_val (26244 * t + 10810) (13122 * t + 5405) (by omega)]
  omega

lemma desc_7003 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7003) < 16384 * t + 7003 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7003) (49152 * t + 21010) (by omega),
    s_val (49152 * t + 21010) (24576 * t + 10505) (by omega),
    s_val (24576 * t + 10505) (73728 * t + 31516) (by omega),
    s_val (73728 * t + 31516) (36864 * t + 15758) (by omega),
    s_val (36864 * t + 15758) (18432 * t + 7879) (by omega),
    s_val (18432 * t + 7879) (55296 * t + 23638) (by omega),
    s_val (55296 * t + 23638) (27648 * t + 11819) (by omega),
    s_val (27648 * t + 11819) (82944 * t + 35458) (by omega),
    s_val (82944 * t + 35458) (41472 * t + 17729) (by omega),
    s_val (41472 * t + 17729) (124416 * t + 53188) (by omega),
    s_val (124416 * t + 53188) (62208 * t + 26594) (by omega),
    s_val (62208 * t + 26594) (31104 * t + 13297) (by omega),
    s_val (31104 * t + 13297) (93312 * t + 39892) (by omega),
    s_val (93312 * t + 39892) (46656 * t + 19946) (by omega),
    s_val (46656 * t + 19946) (23328 * t + 9973) (by omega),
    s_val (23328 * t + 9973) (69984 * t + 29920) (by omega),
    s_val (69984 * t + 29920) (34992 * t + 14960) (by omega),
    s_val (34992 * t + 14960) (17496 * t + 7480) (by omega),
    s_val (17496 * t + 7480) (8748 * t + 3740) (by omega)]
  omega

lemma desc_7023 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7023) < 16384 * t + 7023 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7023) (49152 * t + 21070) (by omega),
    s_val (49152 * t + 21070) (24576 * t + 10535) (by omega),
    s_val (24576 * t + 10535) (73728 * t + 31606) (by omega),
    s_val (73728 * t + 31606) (36864 * t + 15803) (by omega),
    s_val (36864 * t + 15803) (110592 * t + 47410) (by omega),
    s_val (110592 * t + 47410) (55296 * t + 23705) (by omega),
    s_val (55296 * t + 23705) (165888 * t + 71116) (by omega),
    s_val (165888 * t + 71116) (82944 * t + 35558) (by omega),
    s_val (82944 * t + 35558) (41472 * t + 17779) (by omega),
    s_val (41472 * t + 17779) (124416 * t + 53338) (by omega),
    s_val (124416 * t + 53338) (62208 * t + 26669) (by omega),
    s_val (62208 * t + 26669) (186624 * t + 80008) (by omega),
    s_val (186624 * t + 80008) (93312 * t + 40004) (by omega),
    s_val (93312 * t + 40004) (46656 * t + 20002) (by omega),
    s_val (46656 * t + 20002) (23328 * t + 10001) (by omega),
    s_val (23328 * t + 10001) (69984 * t + 30004) (by omega),
    s_val (69984 * t + 30004) (34992 * t + 15002) (by omega),
    s_val (34992 * t + 15002) (17496 * t + 7501) (by omega),
    s_val (17496 * t + 7501) (52488 * t + 22504) (by omega),
    s_val (52488 * t + 22504) (26244 * t + 11252) (by omega),
    s_val (26244 * t + 11252) (13122 * t + 5626) (by omega)]
  omega

lemma desc_7259 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7259) < 16384 * t + 7259 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7259) (49152 * t + 21778) (by omega),
    s_val (49152 * t + 21778) (24576 * t + 10889) (by omega),
    s_val (24576 * t + 10889) (73728 * t + 32668) (by omega),
    s_val (73728 * t + 32668) (36864 * t + 16334) (by omega),
    s_val (36864 * t + 16334) (18432 * t + 8167) (by omega),
    s_val (18432 * t + 8167) (55296 * t + 24502) (by omega),
    s_val (55296 * t + 24502) (27648 * t + 12251) (by omega),
    s_val (27648 * t + 12251) (82944 * t + 36754) (by omega),
    s_val (82944 * t + 36754) (41472 * t + 18377) (by omega),
    s_val (41472 * t + 18377) (124416 * t + 55132) (by omega),
    s_val (124416 * t + 55132) (62208 * t + 27566) (by omega),
    s_val (62208 * t + 27566) (31104 * t + 13783) (by omega),
    s_val (31104 * t + 13783) (93312 * t + 41350) (by omega),
    s_val (93312 * t + 41350) (46656 * t + 20675) (by omega),
    s_val (46656 * t + 20675) (139968 * t + 62026) (by omega),
    s_val (139968 * t + 62026) (69984 * t + 31013) (by omega),
    s_val (69984 * t + 31013) (209952 * t + 93040) (by omega),
    s_val (209952 * t + 93040) (104976 * t + 46520) (by omega),
    s_val (104976 * t + 46520) (52488 * t + 23260) (by omega),
    s_val (52488 * t + 23260) (26244 * t + 11630) (by omega),
    s_val (26244 * t + 11630) (13122 * t + 5815) (by omega)]
  omega

lemma desc_7771 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7771) < 16384 * t + 7771 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7771) (49152 * t + 23314) (by omega),
    s_val (49152 * t + 23314) (24576 * t + 11657) (by omega),
    s_val (24576 * t + 11657) (73728 * t + 34972) (by omega),
    s_val (73728 * t + 34972) (36864 * t + 17486) (by omega),
    s_val (36864 * t + 17486) (18432 * t + 8743) (by omega),
    s_val (18432 * t + 8743) (55296 * t + 26230) (by omega),
    s_val (55296 * t + 26230) (27648 * t + 13115) (by omega),
    s_val (27648 * t + 13115) (82944 * t + 39346) (by omega),
    s_val (82944 * t + 39346) (41472 * t + 19673) (by omega),
    s_val (41472 * t + 19673) (124416 * t + 59020) (by omega),
    s_val (124416 * t + 59020) (62208 * t + 29510) (by omega),
    s_val (62208 * t + 29510) (31104 * t + 14755) (by omega),
    s_val (31104 * t + 14755) (93312 * t + 44266) (by omega),
    s_val (93312 * t + 44266) (46656 * t + 22133) (by omega),
    s_val (46656 * t + 22133) (139968 * t + 66400) (by omega),
    s_val (139968 * t + 66400) (69984 * t + 33200) (by omega),
    s_val (69984 * t + 33200) (34992 * t + 16600) (by omega),
    s_val (34992 * t + 16600) (17496 * t + 8300) (by omega),
    s_val (17496 * t + 8300) (8748 * t + 4150) (by omega)]
  omega

lemma desc_7791 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7791) < 16384 * t + 7791 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7791) (49152 * t + 23374) (by omega),
    s_val (49152 * t + 23374) (24576 * t + 11687) (by omega),
    s_val (24576 * t + 11687) (73728 * t + 35062) (by omega),
    s_val (73728 * t + 35062) (36864 * t + 17531) (by omega),
    s_val (36864 * t + 17531) (110592 * t + 52594) (by omega),
    s_val (110592 * t + 52594) (55296 * t + 26297) (by omega),
    s_val (55296 * t + 26297) (165888 * t + 78892) (by omega),
    s_val (165888 * t + 78892) (82944 * t + 39446) (by omega),
    s_val (82944 * t + 39446) (41472 * t + 19723) (by omega),
    s_val (41472 * t + 19723) (124416 * t + 59170) (by omega),
    s_val (124416 * t + 59170) (62208 * t + 29585) (by omega),
    s_val (62208 * t + 29585) (186624 * t + 88756) (by omega),
    s_val (186624 * t + 88756) (93312 * t + 44378) (by omega),
    s_val (93312 * t + 44378) (46656 * t + 22189) (by omega),
    s_val (46656 * t + 22189) (139968 * t + 66568) (by omega),
    s_val (139968 * t + 66568) (69984 * t + 33284) (by omega),
    s_val (69984 * t + 33284) (34992 * t + 16642) (by omega),
    s_val (34992 * t + 16642) (17496 * t + 8321) (by omega),
    s_val (17496 * t + 8321) (52488 * t + 24964) (by omega),
    s_val (52488 * t + 24964) (26244 * t + 12482) (by omega),
    s_val (26244 * t + 12482) (13122 * t + 6241) (by omega)]
  omega

lemma desc_8047 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 8047) < 16384 * t + 8047 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8047) (49152 * t + 24142) (by omega),
    s_val (49152 * t + 24142) (24576 * t + 12071) (by omega),
    s_val (24576 * t + 12071) (73728 * t + 36214) (by omega),
    s_val (73728 * t + 36214) (36864 * t + 18107) (by omega),
    s_val (36864 * t + 18107) (110592 * t + 54322) (by omega),
    s_val (110592 * t + 54322) (55296 * t + 27161) (by omega),
    s_val (55296 * t + 27161) (165888 * t + 81484) (by omega),
    s_val (165888 * t + 81484) (82944 * t + 40742) (by omega),
    s_val (82944 * t + 40742) (41472 * t + 20371) (by omega),
    s_val (41472 * t + 20371) (124416 * t + 61114) (by omega),
    s_val (124416 * t + 61114) (62208 * t + 30557) (by omega),
    s_val (62208 * t + 30557) (186624 * t + 91672) (by omega),
    s_val (186624 * t + 91672) (93312 * t + 45836) (by omega),
    s_val (93312 * t + 45836) (46656 * t + 22918) (by omega),
    s_val (46656 * t + 22918) (23328 * t + 11459) (by omega),
    s_val (23328 * t + 11459) (69984 * t + 34378) (by omega),
    s_val (69984 * t + 34378) (34992 * t + 17189) (by omega),
    s_val (34992 * t + 17189) (104976 * t + 51568) (by omega),
    s_val (104976 * t + 51568) (52488 * t + 25784) (by omega),
    s_val (52488 * t + 25784) (26244 * t + 12892) (by omega),
    s_val (26244 * t + 12892) (13122 * t + 6446) (by omega)]
  omega

lemma desc_8575 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 8575) < 16384 * t + 8575 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8575) (49152 * t + 25726) (by omega),
    s_val (49152 * t + 25726) (24576 * t + 12863) (by omega),
    s_val (24576 * t + 12863) (73728 * t + 38590) (by omega),
    s_val (73728 * t + 38590) (36864 * t + 19295) (by omega),
    s_val (36864 * t + 19295) (110592 * t + 57886) (by omega),
    s_val (110592 * t + 57886) (55296 * t + 28943) (by omega),
    s_val (55296 * t + 28943) (165888 * t + 86830) (by omega),
    s_val (165888 * t + 86830) (82944 * t + 43415) (by omega),
    s_val (82944 * t + 43415) (248832 * t + 130246) (by omega),
    s_val (248832 * t + 130246) (124416 * t + 65123) (by omega),
    s_val (124416 * t + 65123) (373248 * t + 195370) (by omega),
    s_val (373248 * t + 195370) (186624 * t + 97685) (by omega),
    s_val (186624 * t + 97685) (559872 * t + 293056) (by omega),
    s_val (559872 * t + 293056) (279936 * t + 146528) (by omega),
    s_val (279936 * t + 146528) (139968 * t + 73264) (by omega),
    s_val (139968 * t + 73264) (69984 * t + 36632) (by omega),
    s_val (69984 * t + 36632) (34992 * t + 18316) (by omega),
    s_val (34992 * t + 18316) (17496 * t + 9158) (by omega),
    s_val (17496 * t + 9158) (8748 * t + 4579) (by omega)]
  omega

lemma desc_8807 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 8807) < 16384 * t + 8807 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8807) (49152 * t + 26422) (by omega),
    s_val (49152 * t + 26422) (24576 * t + 13211) (by omega),
    s_val (24576 * t + 13211) (73728 * t + 39634) (by omega),
    s_val (73728 * t + 39634) (36864 * t + 19817) (by omega),
    s_val (36864 * t + 19817) (110592 * t + 59452) (by omega),
    s_val (110592 * t + 59452) (55296 * t + 29726) (by omega),
    s_val (55296 * t + 29726) (27648 * t + 14863) (by omega),
    s_val (27648 * t + 14863) (82944 * t + 44590) (by omega),
    s_val (82944 * t + 44590) (41472 * t + 22295) (by omega),
    s_val (41472 * t + 22295) (124416 * t + 66886) (by omega),
    s_val (124416 * t + 66886) (62208 * t + 33443) (by omega),
    s_val (62208 * t + 33443) (186624 * t + 100330) (by omega),
    s_val (186624 * t + 100330) (93312 * t + 50165) (by omega),
    s_val (93312 * t + 50165) (279936 * t + 150496) (by omega),
    s_val (279936 * t + 150496) (139968 * t + 75248) (by omega),
    s_val (139968 * t + 75248) (69984 * t + 37624) (by omega),
    s_val (69984 * t + 37624) (34992 * t + 18812) (by omega),
    s_val (34992 * t + 18812) (17496 * t + 9406) (by omega),
    s_val (17496 * t + 9406) (8748 * t + 4703) (by omega)]
  omega

lemma desc_8815 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 8815) < 16384 * t + 8815 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8815) (49152 * t + 26446) (by omega),
    s_val (49152 * t + 26446) (24576 * t + 13223) (by omega),
    s_val (24576 * t + 13223) (73728 * t + 39670) (by omega),
    s_val (73728 * t + 39670) (36864 * t + 19835) (by omega),
    s_val (36864 * t + 19835) (110592 * t + 59506) (by omega),
    s_val (110592 * t + 59506) (55296 * t + 29753) (by omega),
    s_val (55296 * t + 29753) (165888 * t + 89260) (by omega),
    s_val (165888 * t + 89260) (82944 * t + 44630) (by omega),
    s_val (82944 * t + 44630) (41472 * t + 22315) (by omega),
    s_val (41472 * t + 22315) (124416 * t + 66946) (by omega),
    s_val (124416 * t + 66946) (62208 * t + 33473) (by omega),
    s_val (62208 * t + 33473) (186624 * t + 100420) (by omega),
    s_val (186624 * t + 100420) (93312 * t + 50210) (by omega),
    s_val (93312 * t + 50210) (46656 * t + 25105) (by omega),
    s_val (46656 * t + 25105) (139968 * t + 75316) (by omega),
    s_val (139968 * t + 75316) (69984 * t + 37658) (by omega),
    s_val (69984 * t + 37658) (34992 * t + 18829) (by omega),
    s_val (34992 * t + 18829) (104976 * t + 56488) (by omega),
    s_val (104976 * t + 56488) (52488 * t + 28244) (by omega),
    s_val (52488 * t + 28244) (26244 * t + 14122) (by omega),
    s_val (26244 * t + 14122) (13122 * t + 7061) (by omega)]
  omega

lemma desc_9071 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 9071) < 16384 * t + 9071 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9071) (49152 * t + 27214) (by omega),
    s_val (49152 * t + 27214) (24576 * t + 13607) (by omega),
    s_val (24576 * t + 13607) (73728 * t + 40822) (by omega),
    s_val (73728 * t + 40822) (36864 * t + 20411) (by omega),
    s_val (36864 * t + 20411) (110592 * t + 61234) (by omega),
    s_val (110592 * t + 61234) (55296 * t + 30617) (by omega),
    s_val (55296 * t + 30617) (165888 * t + 91852) (by omega),
    s_val (165888 * t + 91852) (82944 * t + 45926) (by omega),
    s_val (82944 * t + 45926) (41472 * t + 22963) (by omega),
    s_val (41472 * t + 22963) (124416 * t + 68890) (by omega),
    s_val (124416 * t + 68890) (62208 * t + 34445) (by omega),
    s_val (62208 * t + 34445) (186624 * t + 103336) (by omega),
    s_val (186624 * t + 103336) (93312 * t + 51668) (by omega),
    s_val (93312 * t + 51668) (46656 * t + 25834) (by omega),
    s_val (46656 * t + 25834) (23328 * t + 12917) (by omega),
    s_val (23328 * t + 12917) (69984 * t + 38752) (by omega),
    s_val (69984 * t + 38752) (34992 * t + 19376) (by omega),
    s_val (34992 * t + 19376) (17496 * t + 9688) (by omega),
    s_val (17496 * t + 9688) (8748 * t + 4844) (by omega)]
  omega

lemma desc_9327 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 9327) < 16384 * t + 9327 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9327) (49152 * t + 27982) (by omega),
    s_val (49152 * t + 27982) (24576 * t + 13991) (by omega),
    s_val (24576 * t + 13991) (73728 * t + 41974) (by omega),
    s_val (73728 * t + 41974) (36864 * t + 20987) (by omega),
    s_val (36864 * t + 20987) (110592 * t + 62962) (by omega),
    s_val (110592 * t + 62962) (55296 * t + 31481) (by omega),
    s_val (55296 * t + 31481) (165888 * t + 94444) (by omega),
    s_val (165888 * t + 94444) (82944 * t + 47222) (by omega),
    s_val (82944 * t + 47222) (41472 * t + 23611) (by omega),
    s_val (41472 * t + 23611) (124416 * t + 70834) (by omega),
    s_val (124416 * t + 70834) (62208 * t + 35417) (by omega),
    s_val (62208 * t + 35417) (186624 * t + 106252) (by omega),
    s_val (186624 * t + 106252) (93312 * t + 53126) (by omega),
    s_val (93312 * t + 53126) (46656 * t + 26563) (by omega),
    s_val (46656 * t + 26563) (139968 * t + 79690) (by omega),
    s_val (139968 * t + 79690) (69984 * t + 39845) (by omega),
    s_val (69984 * t + 39845) (209952 * t + 119536) (by omega),
    s_val (209952 * t + 119536) (104976 * t + 59768) (by omega),
    s_val (104976 * t + 59768) (52488 * t + 29884) (by omega),
    s_val (52488 * t + 29884) (26244 * t + 14942) (by omega),
    s_val (26244 * t + 14942) (13122 * t + 7471) (by omega)]
  omega

lemma desc_9627 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 9627) < 16384 * t + 9627 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9627) (49152 * t + 28882) (by omega),
    s_val (49152 * t + 28882) (24576 * t + 14441) (by omega),
    s_val (24576 * t + 14441) (73728 * t + 43324) (by omega),
    s_val (73728 * t + 43324) (36864 * t + 21662) (by omega),
    s_val (36864 * t + 21662) (18432 * t + 10831) (by omega),
    s_val (18432 * t + 10831) (55296 * t + 32494) (by omega),
    s_val (55296 * t + 32494) (27648 * t + 16247) (by omega),
    s_val (27648 * t + 16247) (82944 * t + 48742) (by omega),
    s_val (82944 * t + 48742) (41472 * t + 24371) (by omega),
    s_val (41472 * t + 24371) (124416 * t + 73114) (by omega),
    s_val (124416 * t + 73114) (62208 * t + 36557) (by omega),
    s_val (62208 * t + 36557) (186624 * t + 109672) (by omega),
    s_val (186624 * t + 109672) (93312 * t + 54836) (by omega),
    s_val (93312 * t + 54836) (46656 * t + 27418) (by omega),
    s_val (46656 * t + 27418) (23328 * t + 13709) (by omega),
    s_val (23328 * t + 13709) (69984 * t + 41128) (by omega),
    s_val (69984 * t + 41128) (34992 * t + 20564) (by omega),
    s_val (34992 * t + 20564) (17496 * t + 10282) (by omega),
    s_val (17496 * t + 10282) (8748 * t + 5141) (by omega)]
  omega

lemma desc_9839 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 9839) < 16384 * t + 9839 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9839) (49152 * t + 29518) (by omega),
    s_val (49152 * t + 29518) (24576 * t + 14759) (by omega),
    s_val (24576 * t + 14759) (73728 * t + 44278) (by omega),
    s_val (73728 * t + 44278) (36864 * t + 22139) (by omega),
    s_val (36864 * t + 22139) (110592 * t + 66418) (by omega),
    s_val (110592 * t + 66418) (55296 * t + 33209) (by omega),
    s_val (55296 * t + 33209) (165888 * t + 99628) (by omega),
    s_val (165888 * t + 99628) (82944 * t + 49814) (by omega),
    s_val (82944 * t + 49814) (41472 * t + 24907) (by omega),
    s_val (41472 * t + 24907) (124416 * t + 74722) (by omega),
    s_val (124416 * t + 74722) (62208 * t + 37361) (by omega),
    s_val (62208 * t + 37361) (186624 * t + 112084) (by omega),
    s_val (186624 * t + 112084) (93312 * t + 56042) (by omega),
    s_val (93312 * t + 56042) (46656 * t + 28021) (by omega),
    s_val (46656 * t + 28021) (139968 * t + 84064) (by omega),
    s_val (139968 * t + 84064) (69984 * t + 42032) (by omega),
    s_val (69984 * t + 42032) (34992 * t + 21016) (by omega),
    s_val (34992 * t + 21016) (17496 * t + 10508) (by omega),
    s_val (17496 * t + 10508) (8748 * t + 5254) (by omega)]
  omega

lemma desc_10395 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 10395) < 16384 * t + 10395 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10395) (49152 * t + 31186) (by omega),
    s_val (49152 * t + 31186) (24576 * t + 15593) (by omega),
    s_val (24576 * t + 15593) (73728 * t + 46780) (by omega),
    s_val (73728 * t + 46780) (36864 * t + 23390) (by omega),
    s_val (36864 * t + 23390) (18432 * t + 11695) (by omega),
    s_val (18432 * t + 11695) (55296 * t + 35086) (by omega),
    s_val (55296 * t + 35086) (27648 * t + 17543) (by omega),
    s_val (27648 * t + 17543) (82944 * t + 52630) (by omega),
    s_val (82944 * t + 52630) (41472 * t + 26315) (by omega),
    s_val (41472 * t + 26315) (124416 * t + 78946) (by omega),
    s_val (124416 * t + 78946) (62208 * t + 39473) (by omega),
    s_val (62208 * t + 39473) (186624 * t + 118420) (by omega),
    s_val (186624 * t + 118420) (93312 * t + 59210) (by omega),
    s_val (93312 * t + 59210) (46656 * t + 29605) (by omega),
    s_val (46656 * t + 29605) (139968 * t + 88816) (by omega),
    s_val (139968 * t + 88816) (69984 * t + 44408) (by omega),
    s_val (69984 * t + 44408) (34992 * t + 22204) (by omega),
    s_val (34992 * t + 22204) (17496 * t + 11102) (by omega),
    s_val (17496 * t + 11102) (8748 * t + 5551) (by omega)]
  omega

lemma desc_10623 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 10623) < 16384 * t + 10623 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10623) (49152 * t + 31870) (by omega),
    s_val (49152 * t + 31870) (24576 * t + 15935) (by omega),
    s_val (24576 * t + 15935) (73728 * t + 47806) (by omega),
    s_val (73728 * t + 47806) (36864 * t + 23903) (by omega),
    s_val (36864 * t + 23903) (110592 * t + 71710) (by omega),
    s_val (110592 * t + 71710) (55296 * t + 35855) (by omega),
    s_val (55296 * t + 35855) (165888 * t + 107566) (by omega),
    s_val (165888 * t + 107566) (82944 * t + 53783) (by omega),
    s_val (82944 * t + 53783) (248832 * t + 161350) (by omega),
    s_val (248832 * t + 161350) (124416 * t + 80675) (by omega),
    s_val (124416 * t + 80675) (373248 * t + 242026) (by omega),
    s_val (373248 * t + 242026) (186624 * t + 121013) (by omega),
    s_val (186624 * t + 121013) (559872 * t + 363040) (by omega),
    s_val (559872 * t + 363040) (279936 * t + 181520) (by omega),
    s_val (279936 * t + 181520) (139968 * t + 90760) (by omega),
    s_val (139968 * t + 90760) (69984 * t + 45380) (by omega),
    s_val (69984 * t + 45380) (34992 * t + 22690) (by omega),
    s_val (34992 * t + 22690) (17496 * t + 11345) (by omega),
    s_val (17496 * t + 11345) (52488 * t + 34036) (by omega),
    s_val (52488 * t + 34036) (26244 * t + 17018) (by omega),
    s_val (26244 * t + 17018) (13122 * t + 8509) (by omega)]
  omega

lemma desc_10855 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 10855) < 16384 * t + 10855 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10855) (49152 * t + 32566) (by omega),
    s_val (49152 * t + 32566) (24576 * t + 16283) (by omega),
    s_val (24576 * t + 16283) (73728 * t + 48850) (by omega),
    s_val (73728 * t + 48850) (36864 * t + 24425) (by omega),
    s_val (36864 * t + 24425) (110592 * t + 73276) (by omega),
    s_val (110592 * t + 73276) (55296 * t + 36638) (by omega),
    s_val (55296 * t + 36638) (27648 * t + 18319) (by omega),
    s_val (27648 * t + 18319) (82944 * t + 54958) (by omega),
    s_val (82944 * t + 54958) (41472 * t + 27479) (by omega),
    s_val (41472 * t + 27479) (124416 * t + 82438) (by omega),
    s_val (124416 * t + 82438) (62208 * t + 41219) (by omega),
    s_val (62208 * t + 41219) (186624 * t + 123658) (by omega),
    s_val (186624 * t + 123658) (93312 * t + 61829) (by omega),
    s_val (93312 * t + 61829) (279936 * t + 185488) (by omega),
    s_val (279936 * t + 185488) (139968 * t + 92744) (by omega),
    s_val (139968 * t + 92744) (69984 * t + 46372) (by omega),
    s_val (69984 * t + 46372) (34992 * t + 23186) (by omega),
    s_val (34992 * t + 23186) (17496 * t + 11593) (by omega),
    s_val (17496 * t + 11593) (52488 * t + 34780) (by omega),
    s_val (52488 * t + 34780) (26244 * t + 17390) (by omega),
    s_val (26244 * t + 17390) (13122 * t + 8695) (by omega)]
  omega

lemma desc_11099 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 11099) < 16384 * t + 11099 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11099) (49152 * t + 33298) (by omega),
    s_val (49152 * t + 33298) (24576 * t + 16649) (by omega),
    s_val (24576 * t + 16649) (73728 * t + 49948) (by omega),
    s_val (73728 * t + 49948) (36864 * t + 24974) (by omega),
    s_val (36864 * t + 24974) (18432 * t + 12487) (by omega),
    s_val (18432 * t + 12487) (55296 * t + 37462) (by omega),
    s_val (55296 * t + 37462) (27648 * t + 18731) (by omega),
    s_val (27648 * t + 18731) (82944 * t + 56194) (by omega),
    s_val (82944 * t + 56194) (41472 * t + 28097) (by omega),
    s_val (41472 * t + 28097) (124416 * t + 84292) (by omega),
    s_val (124416 * t + 84292) (62208 * t + 42146) (by omega),
    s_val (62208 * t + 42146) (31104 * t + 21073) (by omega),
    s_val (31104 * t + 21073) (93312 * t + 63220) (by omega),
    s_val (93312 * t + 63220) (46656 * t + 31610) (by omega),
    s_val (46656 * t + 31610) (23328 * t + 15805) (by omega),
    s_val (23328 * t + 15805) (69984 * t + 47416) (by omega),
    s_val (69984 * t + 47416) (34992 * t + 23708) (by omega),
    s_val (34992 * t + 23708) (17496 * t + 11854) (by omega),
    s_val (17496 * t + 11854) (8748 * t + 5927) (by omega)]
  omega

lemma desc_11647 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 11647) < 16384 * t + 11647 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11647) (49152 * t + 34942) (by omega),
    s_val (49152 * t + 34942) (24576 * t + 17471) (by omega),
    s_val (24576 * t + 17471) (73728 * t + 52414) (by omega),
    s_val (73728 * t + 52414) (36864 * t + 26207) (by omega),
    s_val (36864 * t + 26207) (110592 * t + 78622) (by omega),
    s_val (110592 * t + 78622) (55296 * t + 39311) (by omega),
    s_val (55296 * t + 39311) (165888 * t + 117934) (by omega),
    s_val (165888 * t + 117934) (82944 * t + 58967) (by omega),
    s_val (82944 * t + 58967) (248832 * t + 176902) (by omega),
    s_val (248832 * t + 176902) (124416 * t + 88451) (by omega),
    s_val (124416 * t + 88451) (373248 * t + 265354) (by omega),
    s_val (373248 * t + 265354) (186624 * t + 132677) (by omega),
    s_val (186624 * t + 132677) (559872 * t + 398032) (by omega),
    s_val (559872 * t + 398032) (279936 * t + 199016) (by omega),
    s_val (279936 * t + 199016) (139968 * t + 99508) (by omega),
    s_val (139968 * t + 99508) (69984 * t + 49754) (by omega),
    s_val (69984 * t + 49754) (34992 * t + 24877) (by omega),
    s_val (34992 * t + 24877) (104976 * t + 74632) (by omega),
    s_val (104976 * t + 74632) (52488 * t + 37316) (by omega),
    s_val (52488 * t + 37316) (26244 * t + 18658) (by omega),
    s_val (26244 * t + 18658) (13122 * t + 9329) (by omega)]
  omega

lemma desc_11675 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 11675) < 16384 * t + 11675 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11675) (49152 * t + 35026) (by omega),
    s_val (49152 * t + 35026) (24576 * t + 17513) (by omega),
    s_val (24576 * t + 17513) (73728 * t + 52540) (by omega),
    s_val (73728 * t + 52540) (36864 * t + 26270) (by omega),
    s_val (36864 * t + 26270) (18432 * t + 13135) (by omega),
    s_val (18432 * t + 13135) (55296 * t + 39406) (by omega),
    s_val (55296 * t + 39406) (27648 * t + 19703) (by omega),
    s_val (27648 * t + 19703) (82944 * t + 59110) (by omega),
    s_val (82944 * t + 59110) (41472 * t + 29555) (by omega),
    s_val (41472 * t + 29555) (124416 * t + 88666) (by omega),
    s_val (124416 * t + 88666) (62208 * t + 44333) (by omega),
    s_val (62208 * t + 44333) (186624 * t + 133000) (by omega),
    s_val (186624 * t + 133000) (93312 * t + 66500) (by omega),
    s_val (93312 * t + 66500) (46656 * t + 33250) (by omega),
    s_val (46656 * t + 33250) (23328 * t + 16625) (by omega),
    s_val (23328 * t + 16625) (69984 * t + 49876) (by omega),
    s_val (69984 * t + 49876) (34992 * t + 24938) (by omega),
    s_val (34992 * t + 24938) (17496 * t + 12469) (by omega),
    s_val (17496 * t + 12469) (52488 * t + 37408) (by omega),
    s_val (52488 * t + 37408) (26244 * t + 18704) (by omega),
    s_val (26244 * t + 18704) (13122 * t + 9352) (by omega)]
  omega

lemma desc_11867 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 11867) < 16384 * t + 11867 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11867) (49152 * t + 35602) (by omega),
    s_val (49152 * t + 35602) (24576 * t + 17801) (by omega),
    s_val (24576 * t + 17801) (73728 * t + 53404) (by omega),
    s_val (73728 * t + 53404) (36864 * t + 26702) (by omega),
    s_val (36864 * t + 26702) (18432 * t + 13351) (by omega),
    s_val (18432 * t + 13351) (55296 * t + 40054) (by omega),
    s_val (55296 * t + 40054) (27648 * t + 20027) (by omega),
    s_val (27648 * t + 20027) (82944 * t + 60082) (by omega),
    s_val (82944 * t + 60082) (41472 * t + 30041) (by omega),
    s_val (41472 * t + 30041) (124416 * t + 90124) (by omega),
    s_val (124416 * t + 90124) (62208 * t + 45062) (by omega),
    s_val (62208 * t + 45062) (31104 * t + 22531) (by omega),
    s_val (31104 * t + 22531) (93312 * t + 67594) (by omega),
    s_val (93312 * t + 67594) (46656 * t + 33797) (by omega),
    s_val (46656 * t + 33797) (139968 * t + 101392) (by omega),
    s_val (139968 * t + 101392) (69984 * t + 50696) (by omega),
    s_val (69984 * t + 50696) (34992 * t + 25348) (by omega),
    s_val (34992 * t + 25348) (17496 * t + 12674) (by omega),
    s_val (17496 * t + 12674) (8748 * t + 6337) (by omega)]
  omega

lemma desc_11879 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 11879) < 16384 * t + 11879 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11879) (49152 * t + 35638) (by omega),
    s_val (49152 * t + 35638) (24576 * t + 17819) (by omega),
    s_val (24576 * t + 17819) (73728 * t + 53458) (by omega),
    s_val (73728 * t + 53458) (36864 * t + 26729) (by omega),
    s_val (36864 * t + 26729) (110592 * t + 80188) (by omega),
    s_val (110592 * t + 80188) (55296 * t + 40094) (by omega),
    s_val (55296 * t + 40094) (27648 * t + 20047) (by omega),
    s_val (27648 * t + 20047) (82944 * t + 60142) (by omega),
    s_val (82944 * t + 60142) (41472 * t + 30071) (by omega),
    s_val (41472 * t + 30071) (124416 * t + 90214) (by omega),
    s_val (124416 * t + 90214) (62208 * t + 45107) (by omega),
    s_val (62208 * t + 45107) (186624 * t + 135322) (by omega),
    s_val (186624 * t + 135322) (93312 * t + 67661) (by omega),
    s_val (93312 * t + 67661) (279936 * t + 202984) (by omega),
    s_val (279936 * t + 202984) (139968 * t + 101492) (by omega),
    s_val (139968 * t + 101492) (69984 * t + 50746) (by omega),
    s_val (69984 * t + 50746) (34992 * t + 25373) (by omega),
    s_val (34992 * t + 25373) (104976 * t + 76120) (by omega),
    s_val (104976 * t + 76120) (52488 * t + 38060) (by omega),
    s_val (52488 * t + 38060) (26244 * t + 19030) (by omega),
    s_val (26244 * t + 19030) (13122 * t + 9515) (by omega)]
  omega

lemma desc_12159 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12159) < 16384 * t + 12159 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12159) (49152 * t + 36478) (by omega),
    s_val (49152 * t + 36478) (24576 * t + 18239) (by omega),
    s_val (24576 * t + 18239) (73728 * t + 54718) (by omega),
    s_val (73728 * t + 54718) (36864 * t + 27359) (by omega),
    s_val (36864 * t + 27359) (110592 * t + 82078) (by omega),
    s_val (110592 * t + 82078) (55296 * t + 41039) (by omega),
    s_val (55296 * t + 41039) (165888 * t + 123118) (by omega),
    s_val (165888 * t + 123118) (82944 * t + 61559) (by omega),
    s_val (82944 * t + 61559) (248832 * t + 184678) (by omega),
    s_val (248832 * t + 184678) (124416 * t + 92339) (by omega),
    s_val (124416 * t + 92339) (373248 * t + 277018) (by omega),
    s_val (373248 * t + 277018) (186624 * t + 138509) (by omega),
    s_val (186624 * t + 138509) (559872 * t + 415528) (by omega),
    s_val (559872 * t + 415528) (279936 * t + 207764) (by omega),
    s_val (279936 * t + 207764) (139968 * t + 103882) (by omega),
    s_val (139968 * t + 103882) (69984 * t + 51941) (by omega),
    s_val (69984 * t + 51941) (209952 * t + 155824) (by omega),
    s_val (209952 * t + 155824) (104976 * t + 77912) (by omega),
    s_val (104976 * t + 77912) (52488 * t + 38956) (by omega),
    s_val (52488 * t + 38956) (26244 * t + 19478) (by omega),
    s_val (26244 * t + 19478) (13122 * t + 9739) (by omega)]
  omega

lemma desc_12391 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12391) < 16384 * t + 12391 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12391) (49152 * t + 37174) (by omega),
    s_val (49152 * t + 37174) (24576 * t + 18587) (by omega),
    s_val (24576 * t + 18587) (73728 * t + 55762) (by omega),
    s_val (73728 * t + 55762) (36864 * t + 27881) (by omega),
    s_val (36864 * t + 27881) (110592 * t + 83644) (by omega),
    s_val (110592 * t + 83644) (55296 * t + 41822) (by omega),
    s_val (55296 * t + 41822) (27648 * t + 20911) (by omega),
    s_val (27648 * t + 20911) (82944 * t + 62734) (by omega),
    s_val (82944 * t + 62734) (41472 * t + 31367) (by omega),
    s_val (41472 * t + 31367) (124416 * t + 94102) (by omega),
    s_val (124416 * t + 94102) (62208 * t + 47051) (by omega),
    s_val (62208 * t + 47051) (186624 * t + 141154) (by omega),
    s_val (186624 * t + 141154) (93312 * t + 70577) (by omega),
    s_val (93312 * t + 70577) (279936 * t + 211732) (by omega),
    s_val (279936 * t + 211732) (139968 * t + 105866) (by omega),
    s_val (139968 * t + 105866) (69984 * t + 52933) (by omega),
    s_val (69984 * t + 52933) (209952 * t + 158800) (by omega),
    s_val (209952 * t + 158800) (104976 * t + 79400) (by omega),
    s_val (104976 * t + 79400) (52488 * t + 39700) (by omega),
    s_val (52488 * t + 39700) (26244 * t + 19850) (by omega),
    s_val (26244 * t + 19850) (13122 * t + 9925) (by omega)]
  omega

lemma desc_12415 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12415) < 16384 * t + 12415 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12415) (49152 * t + 37246) (by omega),
    s_val (49152 * t + 37246) (24576 * t + 18623) (by omega),
    s_val (24576 * t + 18623) (73728 * t + 55870) (by omega),
    s_val (73728 * t + 55870) (36864 * t + 27935) (by omega),
    s_val (36864 * t + 27935) (110592 * t + 83806) (by omega),
    s_val (110592 * t + 83806) (55296 * t + 41903) (by omega),
    s_val (55296 * t + 41903) (165888 * t + 125710) (by omega),
    s_val (165888 * t + 125710) (82944 * t + 62855) (by omega),
    s_val (82944 * t + 62855) (248832 * t + 188566) (by omega),
    s_val (248832 * t + 188566) (124416 * t + 94283) (by omega),
    s_val (124416 * t + 94283) (373248 * t + 282850) (by omega),
    s_val (373248 * t + 282850) (186624 * t + 141425) (by omega),
    s_val (186624 * t + 141425) (559872 * t + 424276) (by omega),
    s_val (559872 * t + 424276) (279936 * t + 212138) (by omega),
    s_val (279936 * t + 212138) (139968 * t + 106069) (by omega),
    s_val (139968 * t + 106069) (419904 * t + 318208) (by omega),
    s_val (419904 * t + 318208) (209952 * t + 159104) (by omega),
    s_val (209952 * t + 159104) (104976 * t + 79552) (by omega),
    s_val (104976 * t + 79552) (52488 * t + 39776) (by omega),
    s_val (52488 * t + 39776) (26244 * t + 19888) (by omega),
    s_val (26244 * t + 19888) (13122 * t + 9944) (by omega)]
  omega

lemma desc_12443 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12443) < 16384 * t + 12443 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12443) (49152 * t + 37330) (by omega),
    s_val (49152 * t + 37330) (24576 * t + 18665) (by omega),
    s_val (24576 * t + 18665) (73728 * t + 55996) (by omega),
    s_val (73728 * t + 55996) (36864 * t + 27998) (by omega),
    s_val (36864 * t + 27998) (18432 * t + 13999) (by omega),
    s_val (18432 * t + 13999) (55296 * t + 41998) (by omega),
    s_val (55296 * t + 41998) (27648 * t + 20999) (by omega),
    s_val (27648 * t + 20999) (82944 * t + 62998) (by omega),
    s_val (82944 * t + 62998) (41472 * t + 31499) (by omega),
    s_val (41472 * t + 31499) (124416 * t + 94498) (by omega),
    s_val (124416 * t + 94498) (62208 * t + 47249) (by omega),
    s_val (62208 * t + 47249) (186624 * t + 141748) (by omega),
    s_val (186624 * t + 141748) (93312 * t + 70874) (by omega),
    s_val (93312 * t + 70874) (46656 * t + 35437) (by omega),
    s_val (46656 * t + 35437) (139968 * t + 106312) (by omega),
    s_val (139968 * t + 106312) (69984 * t + 53156) (by omega),
    s_val (69984 * t + 53156) (34992 * t + 26578) (by omega),
    s_val (34992 * t + 26578) (17496 * t + 13289) (by omega),
    s_val (17496 * t + 13289) (52488 * t + 39868) (by omega),
    s_val (52488 * t + 39868) (26244 * t + 19934) (by omega),
    s_val (26244 * t + 19934) (13122 * t + 9967) (by omega)]
  omega

lemma desc_12647 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12647) < 16384 * t + 12647 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12647) (49152 * t + 37942) (by omega),
    s_val (49152 * t + 37942) (24576 * t + 18971) (by omega),
    s_val (24576 * t + 18971) (73728 * t + 56914) (by omega),
    s_val (73728 * t + 56914) (36864 * t + 28457) (by omega),
    s_val (36864 * t + 28457) (110592 * t + 85372) (by omega),
    s_val (110592 * t + 85372) (55296 * t + 42686) (by omega),
    s_val (55296 * t + 42686) (27648 * t + 21343) (by omega),
    s_val (27648 * t + 21343) (82944 * t + 64030) (by omega),
    s_val (82944 * t + 64030) (41472 * t + 32015) (by omega),
    s_val (41472 * t + 32015) (124416 * t + 96046) (by omega),
    s_val (124416 * t + 96046) (62208 * t + 48023) (by omega),
    s_val (62208 * t + 48023) (186624 * t + 144070) (by omega),
    s_val (186624 * t + 144070) (93312 * t + 72035) (by omega),
    s_val (93312 * t + 72035) (279936 * t + 216106) (by omega),
    s_val (279936 * t + 216106) (139968 * t + 108053) (by omega),
    s_val (139968 * t + 108053) (419904 * t + 324160) (by omega),
    s_val (419904 * t + 324160) (209952 * t + 162080) (by omega),
    s_val (209952 * t + 162080) (104976 * t + 81040) (by omega),
    s_val (104976 * t + 81040) (52488 * t + 40520) (by omega),
    s_val (52488 * t + 40520) (26244 * t + 20260) (by omega),
    s_val (26244 * t + 20260) (13122 * t + 10130) (by omega)]
  omega

lemma desc_12671 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12671) < 16384 * t + 12671 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12671) (49152 * t + 38014) (by omega),
    s_val (49152 * t + 38014) (24576 * t + 19007) (by omega),
    s_val (24576 * t + 19007) (73728 * t + 57022) (by omega),
    s_val (73728 * t + 57022) (36864 * t + 28511) (by omega),
    s_val (36864 * t + 28511) (110592 * t + 85534) (by omega),
    s_val (110592 * t + 85534) (55296 * t + 42767) (by omega),
    s_val (55296 * t + 42767) (165888 * t + 128302) (by omega),
    s_val (165888 * t + 128302) (82944 * t + 64151) (by omega),
    s_val (82944 * t + 64151) (248832 * t + 192454) (by omega),
    s_val (248832 * t + 192454) (124416 * t + 96227) (by omega),
    s_val (124416 * t + 96227) (373248 * t + 288682) (by omega),
    s_val (373248 * t + 288682) (186624 * t + 144341) (by omega),
    s_val (186624 * t + 144341) (559872 * t + 433024) (by omega),
    s_val (559872 * t + 433024) (279936 * t + 216512) (by omega),
    s_val (279936 * t + 216512) (139968 * t + 108256) (by omega),
    s_val (139968 * t + 108256) (69984 * t + 54128) (by omega),
    s_val (69984 * t + 54128) (34992 * t + 27064) (by omega),
    s_val (34992 * t + 27064) (17496 * t + 13532) (by omega),
    s_val (17496 * t + 13532) (8748 * t + 6766) (by omega)]
  omega

lemma desc_12699 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12699) < 16384 * t + 12699 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12699) (49152 * t + 38098) (by omega),
    s_val (49152 * t + 38098) (24576 * t + 19049) (by omega),
    s_val (24576 * t + 19049) (73728 * t + 57148) (by omega),
    s_val (73728 * t + 57148) (36864 * t + 28574) (by omega),
    s_val (36864 * t + 28574) (18432 * t + 14287) (by omega),
    s_val (18432 * t + 14287) (55296 * t + 42862) (by omega),
    s_val (55296 * t + 42862) (27648 * t + 21431) (by omega),
    s_val (27648 * t + 21431) (82944 * t + 64294) (by omega),
    s_val (82944 * t + 64294) (41472 * t + 32147) (by omega),
    s_val (41472 * t + 32147) (124416 * t + 96442) (by omega),
    s_val (124416 * t + 96442) (62208 * t + 48221) (by omega),
    s_val (62208 * t + 48221) (186624 * t + 144664) (by omega),
    s_val (186624 * t + 144664) (93312 * t + 72332) (by omega),
    s_val (93312 * t + 72332) (46656 * t + 36166) (by omega),
    s_val (46656 * t + 36166) (23328 * t + 18083) (by omega),
    s_val (23328 * t + 18083) (69984 * t + 54250) (by omega),
    s_val (69984 * t + 54250) (34992 * t + 27125) (by omega),
    s_val (34992 * t + 27125) (104976 * t + 81376) (by omega),
    s_val (104976 * t + 81376) (52488 * t + 40688) (by omega),
    s_val (52488 * t + 40688) (26244 * t + 20344) (by omega),
    s_val (26244 * t + 20344) (13122 * t + 10172) (by omega)]
  omega

lemma desc_12903 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12903) < 16384 * t + 12903 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12903) (49152 * t + 38710) (by omega),
    s_val (49152 * t + 38710) (24576 * t + 19355) (by omega),
    s_val (24576 * t + 19355) (73728 * t + 58066) (by omega),
    s_val (73728 * t + 58066) (36864 * t + 29033) (by omega),
    s_val (36864 * t + 29033) (110592 * t + 87100) (by omega),
    s_val (110592 * t + 87100) (55296 * t + 43550) (by omega),
    s_val (55296 * t + 43550) (27648 * t + 21775) (by omega),
    s_val (27648 * t + 21775) (82944 * t + 65326) (by omega),
    s_val (82944 * t + 65326) (41472 * t + 32663) (by omega),
    s_val (41472 * t + 32663) (124416 * t + 97990) (by omega),
    s_val (124416 * t + 97990) (62208 * t + 48995) (by omega),
    s_val (62208 * t + 48995) (186624 * t + 146986) (by omega),
    s_val (186624 * t + 146986) (93312 * t + 73493) (by omega),
    s_val (93312 * t + 73493) (279936 * t + 220480) (by omega),
    s_val (279936 * t + 220480) (139968 * t + 110240) (by omega),
    s_val (139968 * t + 110240) (69984 * t + 55120) (by omega),
    s_val (69984 * t + 55120) (34992 * t + 27560) (by omega),
    s_val (34992 * t + 27560) (17496 * t + 13780) (by omega),
    s_val (17496 * t + 13780) (8748 * t + 6890) (by omega)]
  omega

lemma desc_13147 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13147) < 16384 * t + 13147 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13147) (49152 * t + 39442) (by omega),
    s_val (49152 * t + 39442) (24576 * t + 19721) (by omega),
    s_val (24576 * t + 19721) (73728 * t + 59164) (by omega),
    s_val (73728 * t + 59164) (36864 * t + 29582) (by omega),
    s_val (36864 * t + 29582) (18432 * t + 14791) (by omega),
    s_val (18432 * t + 14791) (55296 * t + 44374) (by omega),
    s_val (55296 * t + 44374) (27648 * t + 22187) (by omega),
    s_val (27648 * t + 22187) (82944 * t + 66562) (by omega),
    s_val (82944 * t + 66562) (41472 * t + 33281) (by omega),
    s_val (41472 * t + 33281) (124416 * t + 99844) (by omega),
    s_val (124416 * t + 99844) (62208 * t + 49922) (by omega),
    s_val (62208 * t + 49922) (31104 * t + 24961) (by omega),
    s_val (31104 * t + 24961) (93312 * t + 74884) (by omega),
    s_val (93312 * t + 74884) (46656 * t + 37442) (by omega),
    s_val (46656 * t + 37442) (23328 * t + 18721) (by omega),
    s_val (23328 * t + 18721) (69984 * t + 56164) (by omega),
    s_val (69984 * t + 56164) (34992 * t + 28082) (by omega),
    s_val (34992 * t + 28082) (17496 * t + 14041) (by omega),
    s_val (17496 * t + 14041) (52488 * t + 42124) (by omega),
    s_val (52488 * t + 42124) (26244 * t + 21062) (by omega),
    s_val (26244 * t + 21062) (13122 * t + 10531) (by omega)]
  omega

lemma desc_13167 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13167) < 16384 * t + 13167 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13167) (49152 * t + 39502) (by omega),
    s_val (49152 * t + 39502) (24576 * t + 19751) (by omega),
    s_val (24576 * t + 19751) (73728 * t + 59254) (by omega),
    s_val (73728 * t + 59254) (36864 * t + 29627) (by omega),
    s_val (36864 * t + 29627) (110592 * t + 88882) (by omega),
    s_val (110592 * t + 88882) (55296 * t + 44441) (by omega),
    s_val (55296 * t + 44441) (165888 * t + 133324) (by omega),
    s_val (165888 * t + 133324) (82944 * t + 66662) (by omega),
    s_val (82944 * t + 66662) (41472 * t + 33331) (by omega),
    s_val (41472 * t + 33331) (124416 * t + 99994) (by omega),
    s_val (124416 * t + 99994) (62208 * t + 49997) (by omega),
    s_val (62208 * t + 49997) (186624 * t + 149992) (by omega),
    s_val (186624 * t + 149992) (93312 * t + 74996) (by omega),
    s_val (93312 * t + 74996) (46656 * t + 37498) (by omega),
    s_val (46656 * t + 37498) (23328 * t + 18749) (by omega),
    s_val (23328 * t + 18749) (69984 * t + 56248) (by omega),
    s_val (69984 * t + 56248) (34992 * t + 28124) (by omega),
    s_val (34992 * t + 28124) (17496 * t + 14062) (by omega),
    s_val (17496 * t + 14062) (8748 * t + 7031) (by omega)]
  omega

lemma desc_13467 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13467) < 16384 * t + 13467 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13467) (49152 * t + 40402) (by omega),
    s_val (49152 * t + 40402) (24576 * t + 20201) (by omega),
    s_val (24576 * t + 20201) (73728 * t + 60604) (by omega),
    s_val (73728 * t + 60604) (36864 * t + 30302) (by omega),
    s_val (36864 * t + 30302) (18432 * t + 15151) (by omega),
    s_val (18432 * t + 15151) (55296 * t + 45454) (by omega),
    s_val (55296 * t + 45454) (27648 * t + 22727) (by omega),
    s_val (27648 * t + 22727) (82944 * t + 68182) (by omega),
    s_val (82944 * t + 68182) (41472 * t + 34091) (by omega),
    s_val (41472 * t + 34091) (124416 * t + 102274) (by omega),
    s_val (124416 * t + 102274) (62208 * t + 51137) (by omega),
    s_val (62208 * t + 51137) (186624 * t + 153412) (by omega),
    s_val (186624 * t + 153412) (93312 * t + 76706) (by omega),
    s_val (93312 * t + 76706) (46656 * t + 38353) (by omega),
    s_val (46656 * t + 38353) (139968 * t + 115060) (by omega),
    s_val (139968 * t + 115060) (69984 * t + 57530) (by omega),
    s_val (69984 * t + 57530) (34992 * t + 28765) (by omega),
    s_val (34992 * t + 28765) (104976 * t + 86296) (by omega),
    s_val (104976 * t + 86296) (52488 * t + 43148) (by omega),
    s_val (52488 * t + 43148) (26244 * t + 21574) (by omega),
    s_val (26244 * t + 21574) (13122 * t + 10787) (by omega)]
  omega

lemma desc_13723 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13723) < 16384 * t + 13723 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13723) (49152 * t + 41170) (by omega),
    s_val (49152 * t + 41170) (24576 * t + 20585) (by omega),
    s_val (24576 * t + 20585) (73728 * t + 61756) (by omega),
    s_val (73728 * t + 61756) (36864 * t + 30878) (by omega),
    s_val (36864 * t + 30878) (18432 * t + 15439) (by omega),
    s_val (18432 * t + 15439) (55296 * t + 46318) (by omega),
    s_val (55296 * t + 46318) (27648 * t + 23159) (by omega),
    s_val (27648 * t + 23159) (82944 * t + 69478) (by omega),
    s_val (82944 * t + 69478) (41472 * t + 34739) (by omega),
    s_val (41472 * t + 34739) (124416 * t + 104218) (by omega),
    s_val (124416 * t + 104218) (62208 * t + 52109) (by omega),
    s_val (62208 * t + 52109) (186624 * t + 156328) (by omega),
    s_val (186624 * t + 156328) (93312 * t + 78164) (by omega),
    s_val (93312 * t + 78164) (46656 * t + 39082) (by omega),
    s_val (46656 * t + 39082) (23328 * t + 19541) (by omega),
    s_val (23328 * t + 19541) (69984 * t + 58624) (by omega),
    s_val (69984 * t + 58624) (34992 * t + 29312) (by omega),
    s_val (34992 * t + 29312) (17496 * t + 14656) (by omega),
    s_val (17496 * t + 14656) (8748 * t + 7328) (by omega)]
  omega

lemma desc_13915 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13915) < 16384 * t + 13915 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13915) (49152 * t + 41746) (by omega),
    s_val (49152 * t + 41746) (24576 * t + 20873) (by omega),
    s_val (24576 * t + 20873) (73728 * t + 62620) (by omega),
    s_val (73728 * t + 62620) (36864 * t + 31310) (by omega),
    s_val (36864 * t + 31310) (18432 * t + 15655) (by omega),
    s_val (18432 * t + 15655) (55296 * t + 46966) (by omega),
    s_val (55296 * t + 46966) (27648 * t + 23483) (by omega),
    s_val (27648 * t + 23483) (82944 * t + 70450) (by omega),
    s_val (82944 * t + 70450) (41472 * t + 35225) (by omega),
    s_val (41472 * t + 35225) (124416 * t + 105676) (by omega),
    s_val (124416 * t + 105676) (62208 * t + 52838) (by omega),
    s_val (62208 * t + 52838) (31104 * t + 26419) (by omega),
    s_val (31104 * t + 26419) (93312 * t + 79258) (by omega),
    s_val (93312 * t + 79258) (46656 * t + 39629) (by omega),
    s_val (46656 * t + 39629) (139968 * t + 118888) (by omega),
    s_val (139968 * t + 118888) (69984 * t + 59444) (by omega),
    s_val (69984 * t + 59444) (34992 * t + 29722) (by omega),
    s_val (34992 * t + 29722) (17496 * t + 14861) (by omega),
    s_val (17496 * t + 14861) (52488 * t + 44584) (by omega),
    s_val (52488 * t + 44584) (26244 * t + 22292) (by omega),
    s_val (26244 * t + 22292) (13122 * t + 11146) (by omega)]
  omega

lemma desc_13935 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13935) < 16384 * t + 13935 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13935) (49152 * t + 41806) (by omega),
    s_val (49152 * t + 41806) (24576 * t + 20903) (by omega),
    s_val (24576 * t + 20903) (73728 * t + 62710) (by omega),
    s_val (73728 * t + 62710) (36864 * t + 31355) (by omega),
    s_val (36864 * t + 31355) (110592 * t + 94066) (by omega),
    s_val (110592 * t + 94066) (55296 * t + 47033) (by omega),
    s_val (55296 * t + 47033) (165888 * t + 141100) (by omega),
    s_val (165888 * t + 141100) (82944 * t + 70550) (by omega),
    s_val (82944 * t + 70550) (41472 * t + 35275) (by omega),
    s_val (41472 * t + 35275) (124416 * t + 105826) (by omega),
    s_val (124416 * t + 105826) (62208 * t + 52913) (by omega),
    s_val (62208 * t + 52913) (186624 * t + 158740) (by omega),
    s_val (186624 * t + 158740) (93312 * t + 79370) (by omega),
    s_val (93312 * t + 79370) (46656 * t + 39685) (by omega),
    s_val (46656 * t + 39685) (139968 * t + 119056) (by omega),
    s_val (139968 * t + 119056) (69984 * t + 59528) (by omega),
    s_val (69984 * t + 59528) (34992 * t + 29764) (by omega),
    s_val (34992 * t + 29764) (17496 * t + 14882) (by omega),
    s_val (17496 * t + 14882) (8748 * t + 7441) (by omega)]
  omega

lemma desc_14171 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 14171) < 16384 * t + 14171 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14171) (49152 * t + 42514) (by omega),
    s_val (49152 * t + 42514) (24576 * t + 21257) (by omega),
    s_val (24576 * t + 21257) (73728 * t + 63772) (by omega),
    s_val (73728 * t + 63772) (36864 * t + 31886) (by omega),
    s_val (36864 * t + 31886) (18432 * t + 15943) (by omega),
    s_val (18432 * t + 15943) (55296 * t + 47830) (by omega),
    s_val (55296 * t + 47830) (27648 * t + 23915) (by omega),
    s_val (27648 * t + 23915) (82944 * t + 71746) (by omega),
    s_val (82944 * t + 71746) (41472 * t + 35873) (by omega),
    s_val (41472 * t + 35873) (124416 * t + 107620) (by omega),
    s_val (124416 * t + 107620) (62208 * t + 53810) (by omega),
    s_val (62208 * t + 53810) (31104 * t + 26905) (by omega),
    s_val (31104 * t + 26905) (93312 * t + 80716) (by omega),
    s_val (93312 * t + 80716) (46656 * t + 40358) (by omega),
    s_val (46656 * t + 40358) (23328 * t + 20179) (by omega),
    s_val (23328 * t + 20179) (69984 * t + 60538) (by omega),
    s_val (69984 * t + 60538) (34992 * t + 30269) (by omega),
    s_val (34992 * t + 30269) (104976 * t + 90808) (by omega),
    s_val (104976 * t + 90808) (52488 * t + 45404) (by omega),
    s_val (52488 * t + 45404) (26244 * t + 22702) (by omega),
    s_val (26244 * t + 22702) (13122 * t + 11351) (by omega)]
  omega

lemma desc_14491 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 14491) < 16384 * t + 14491 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14491) (49152 * t + 43474) (by omega),
    s_val (49152 * t + 43474) (24576 * t + 21737) (by omega),
    s_val (24576 * t + 21737) (73728 * t + 65212) (by omega),
    s_val (73728 * t + 65212) (36864 * t + 32606) (by omega),
    s_val (36864 * t + 32606) (18432 * t + 16303) (by omega),
    s_val (18432 * t + 16303) (55296 * t + 48910) (by omega),
    s_val (55296 * t + 48910) (27648 * t + 24455) (by omega),
    s_val (27648 * t + 24455) (82944 * t + 73366) (by omega),
    s_val (82944 * t + 73366) (41472 * t + 36683) (by omega),
    s_val (41472 * t + 36683) (124416 * t + 110050) (by omega),
    s_val (124416 * t + 110050) (62208 * t + 55025) (by omega),
    s_val (62208 * t + 55025) (186624 * t + 165076) (by omega),
    s_val (186624 * t + 165076) (93312 * t + 82538) (by omega),
    s_val (93312 * t + 82538) (46656 * t + 41269) (by omega),
    s_val (46656 * t + 41269) (139968 * t + 123808) (by omega),
    s_val (139968 * t + 123808) (69984 * t + 61904) (by omega),
    s_val (69984 * t + 61904) (34992 * t + 30952) (by omega),
    s_val (34992 * t + 30952) (17496 * t + 15476) (by omega),
    s_val (17496 * t + 15476) (8748 * t + 7738) (by omega)]
  omega

lemma desc_14939 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 14939) < 16384 * t + 14939 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14939) (49152 * t + 44818) (by omega),
    s_val (49152 * t + 44818) (24576 * t + 22409) (by omega),
    s_val (24576 * t + 22409) (73728 * t + 67228) (by omega),
    s_val (73728 * t + 67228) (36864 * t + 33614) (by omega),
    s_val (36864 * t + 33614) (18432 * t + 16807) (by omega),
    s_val (18432 * t + 16807) (55296 * t + 50422) (by omega),
    s_val (55296 * t + 50422) (27648 * t + 25211) (by omega),
    s_val (27648 * t + 25211) (82944 * t + 75634) (by omega),
    s_val (82944 * t + 75634) (41472 * t + 37817) (by omega),
    s_val (41472 * t + 37817) (124416 * t + 113452) (by omega),
    s_val (124416 * t + 113452) (62208 * t + 56726) (by omega),
    s_val (62208 * t + 56726) (31104 * t + 28363) (by omega),
    s_val (31104 * t + 28363) (93312 * t + 85090) (by omega),
    s_val (93312 * t + 85090) (46656 * t + 42545) (by omega),
    s_val (46656 * t + 42545) (139968 * t + 127636) (by omega),
    s_val (139968 * t + 127636) (69984 * t + 63818) (by omega),
    s_val (69984 * t + 63818) (34992 * t + 31909) (by omega),
    s_val (34992 * t + 31909) (104976 * t + 95728) (by omega),
    s_val (104976 * t + 95728) (52488 * t + 47864) (by omega),
    s_val (52488 * t + 47864) (26244 * t + 23932) (by omega),
    s_val (26244 * t + 23932) (13122 * t + 11966) (by omega)]
  omega

lemma desc_15195 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 15195) < 16384 * t + 15195 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15195) (49152 * t + 45586) (by omega),
    s_val (49152 * t + 45586) (24576 * t + 22793) (by omega),
    s_val (24576 * t + 22793) (73728 * t + 68380) (by omega),
    s_val (73728 * t + 68380) (36864 * t + 34190) (by omega),
    s_val (36864 * t + 34190) (18432 * t + 17095) (by omega),
    s_val (18432 * t + 17095) (55296 * t + 51286) (by omega),
    s_val (55296 * t + 51286) (27648 * t + 25643) (by omega),
    s_val (27648 * t + 25643) (82944 * t + 76930) (by omega),
    s_val (82944 * t + 76930) (41472 * t + 38465) (by omega),
    s_val (41472 * t + 38465) (124416 * t + 115396) (by omega),
    s_val (124416 * t + 115396) (62208 * t + 57698) (by omega),
    s_val (62208 * t + 57698) (31104 * t + 28849) (by omega),
    s_val (31104 * t + 28849) (93312 * t + 86548) (by omega),
    s_val (93312 * t + 86548) (46656 * t + 43274) (by omega),
    s_val (46656 * t + 43274) (23328 * t + 21637) (by omega),
    s_val (23328 * t + 21637) (69984 * t + 64912) (by omega),
    s_val (69984 * t + 64912) (34992 * t + 32456) (by omega),
    s_val (34992 * t + 32456) (17496 * t + 16228) (by omega),
    s_val (17496 * t + 16228) (8748 * t + 8114) (by omega)]
  omega

lemma desc_15215 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 15215) < 16384 * t + 15215 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15215) (49152 * t + 45646) (by omega),
    s_val (49152 * t + 45646) (24576 * t + 22823) (by omega),
    s_val (24576 * t + 22823) (73728 * t + 68470) (by omega),
    s_val (73728 * t + 68470) (36864 * t + 34235) (by omega),
    s_val (36864 * t + 34235) (110592 * t + 102706) (by omega),
    s_val (110592 * t + 102706) (55296 * t + 51353) (by omega),
    s_val (55296 * t + 51353) (165888 * t + 154060) (by omega),
    s_val (165888 * t + 154060) (82944 * t + 77030) (by omega),
    s_val (82944 * t + 77030) (41472 * t + 38515) (by omega),
    s_val (41472 * t + 38515) (124416 * t + 115546) (by omega),
    s_val (124416 * t + 115546) (62208 * t + 57773) (by omega),
    s_val (62208 * t + 57773) (186624 * t + 173320) (by omega),
    s_val (186624 * t + 173320) (93312 * t + 86660) (by omega),
    s_val (93312 * t + 86660) (46656 * t + 43330) (by omega),
    s_val (46656 * t + 43330) (23328 * t + 21665) (by omega),
    s_val (23328 * t + 21665) (69984 * t + 64996) (by omega),
    s_val (69984 * t + 64996) (34992 * t + 32498) (by omega),
    s_val (34992 * t + 32498) (17496 * t + 16249) (by omega),
    s_val (17496 * t + 16249) (52488 * t + 48748) (by omega),
    s_val (52488 * t + 48748) (26244 * t + 24374) (by omega),
    s_val (26244 * t + 24374) (13122 * t + 12187) (by omega)]
  omega

lemma desc_15451 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 15451) < 16384 * t + 15451 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15451) (49152 * t + 46354) (by omega),
    s_val (49152 * t + 46354) (24576 * t + 23177) (by omega),
    s_val (24576 * t + 23177) (73728 * t + 69532) (by omega),
    s_val (73728 * t + 69532) (36864 * t + 34766) (by omega),
    s_val (36864 * t + 34766) (18432 * t + 17383) (by omega),
    s_val (18432 * t + 17383) (55296 * t + 52150) (by omega),
    s_val (55296 * t + 52150) (27648 * t + 26075) (by omega),
    s_val (27648 * t + 26075) (82944 * t + 78226) (by omega),
    s_val (82944 * t + 78226) (41472 * t + 39113) (by omega),
    s_val (41472 * t + 39113) (124416 * t + 117340) (by omega),
    s_val (124416 * t + 117340) (62208 * t + 58670) (by omega),
    s_val (62208 * t + 58670) (31104 * t + 29335) (by omega),
    s_val (31104 * t + 29335) (93312 * t + 88006) (by omega),
    s_val (93312 * t + 88006) (46656 * t + 44003) (by omega),
    s_val (46656 * t + 44003) (139968 * t + 132010) (by omega),
    s_val (139968 * t + 132010) (69984 * t + 66005) (by omega),
    s_val (69984 * t + 66005) (209952 * t + 198016) (by omega),
    s_val (209952 * t + 198016) (104976 * t + 99008) (by omega),
    s_val (104976 * t + 99008) (52488 * t + 49504) (by omega),
    s_val (52488 * t + 49504) (26244 * t + 24752) (by omega),
    s_val (26244 * t + 24752) (13122 * t + 12376) (by omega)]
  omega

lemma desc_15963 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 15963) < 16384 * t + 15963 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15963) (49152 * t + 47890) (by omega),
    s_val (49152 * t + 47890) (24576 * t + 23945) (by omega),
    s_val (24576 * t + 23945) (73728 * t + 71836) (by omega),
    s_val (73728 * t + 71836) (36864 * t + 35918) (by omega),
    s_val (36864 * t + 35918) (18432 * t + 17959) (by omega),
    s_val (18432 * t + 17959) (55296 * t + 53878) (by omega),
    s_val (55296 * t + 53878) (27648 * t + 26939) (by omega),
    s_val (27648 * t + 26939) (82944 * t + 80818) (by omega),
    s_val (82944 * t + 80818) (41472 * t + 40409) (by omega),
    s_val (41472 * t + 40409) (124416 * t + 121228) (by omega),
    s_val (124416 * t + 121228) (62208 * t + 60614) (by omega),
    s_val (62208 * t + 60614) (31104 * t + 30307) (by omega),
    s_val (31104 * t + 30307) (93312 * t + 90922) (by omega),
    s_val (93312 * t + 90922) (46656 * t + 45461) (by omega),
    s_val (46656 * t + 45461) (139968 * t + 136384) (by omega),
    s_val (139968 * t + 136384) (69984 * t + 68192) (by omega),
    s_val (69984 * t + 68192) (34992 * t + 34096) (by omega),
    s_val (34992 * t + 34096) (17496 * t + 17048) (by omega),
    s_val (17496 * t + 17048) (8748 * t + 8524) (by omega)]
  omega

lemma desc_15983 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 15983) < 16384 * t + 15983 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15983) (49152 * t + 47950) (by omega),
    s_val (49152 * t + 47950) (24576 * t + 23975) (by omega),
    s_val (24576 * t + 23975) (73728 * t + 71926) (by omega),
    s_val (73728 * t + 71926) (36864 * t + 35963) (by omega),
    s_val (36864 * t + 35963) (110592 * t + 107890) (by omega),
    s_val (110592 * t + 107890) (55296 * t + 53945) (by omega),
    s_val (55296 * t + 53945) (165888 * t + 161836) (by omega),
    s_val (165888 * t + 161836) (82944 * t + 80918) (by omega),
    s_val (82944 * t + 80918) (41472 * t + 40459) (by omega),
    s_val (41472 * t + 40459) (124416 * t + 121378) (by omega),
    s_val (124416 * t + 121378) (62208 * t + 60689) (by omega),
    s_val (62208 * t + 60689) (186624 * t + 182068) (by omega),
    s_val (186624 * t + 182068) (93312 * t + 91034) (by omega),
    s_val (93312 * t + 91034) (46656 * t + 45517) (by omega),
    s_val (46656 * t + 45517) (139968 * t + 136552) (by omega),
    s_val (139968 * t + 136552) (69984 * t + 68276) (by omega),
    s_val (69984 * t + 68276) (34992 * t + 34138) (by omega),
    s_val (34992 * t + 34138) (17496 * t + 17069) (by omega),
    s_val (17496 * t + 17069) (52488 * t + 51208) (by omega),
    s_val (52488 * t + 51208) (26244 * t + 25604) (by omega),
    s_val (26244 * t + 25604) (13122 * t + 12802) (by omega)]
  omega

lemma desc_16239 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 16239) < 16384 * t + 16239 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 16239) (49152 * t + 48718) (by omega),
    s_val (49152 * t + 48718) (24576 * t + 24359) (by omega),
    s_val (24576 * t + 24359) (73728 * t + 73078) (by omega),
    s_val (73728 * t + 73078) (36864 * t + 36539) (by omega),
    s_val (36864 * t + 36539) (110592 * t + 109618) (by omega),
    s_val (110592 * t + 109618) (55296 * t + 54809) (by omega),
    s_val (55296 * t + 54809) (165888 * t + 164428) (by omega),
    s_val (165888 * t + 164428) (82944 * t + 82214) (by omega),
    s_val (82944 * t + 82214) (41472 * t + 41107) (by omega),
    s_val (41472 * t + 41107) (124416 * t + 123322) (by omega),
    s_val (124416 * t + 123322) (62208 * t + 61661) (by omega),
    s_val (62208 * t + 61661) (186624 * t + 184984) (by omega),
    s_val (186624 * t + 184984) (93312 * t + 92492) (by omega),
    s_val (93312 * t + 92492) (46656 * t + 46246) (by omega),
    s_val (46656 * t + 46246) (23328 * t + 23123) (by omega),
    s_val (23328 * t + 23123) (69984 * t + 69370) (by omega),
    s_val (69984 * t + 69370) (34992 * t + 34685) (by omega),
    s_val (34992 * t + 34685) (104976 * t + 104056) (by omega),
    s_val (104976 * t + 104056) (52488 * t + 52028) (by omega),
    s_val (52488 * t + 52028) (26244 * t + 26014) (by omega),
    s_val (26244 * t + 26014) (13122 * t + 13007) (by omega)]
  omega

lemma part_91 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 91)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 91 ∨ r = 1115 ∨ r = 2139 ∨ r = 3163 ∨ r = 4187 ∨ r = 5211 ∨ r = 6235 ∨ r = 7259 ∨ r = 8283 ∨ r = 9307 ∨ r = 10331 ∨ r = 11355 ∨ r = 12379 ∨ r = 13403 ∨ r = 14427 ∨ r = 15451 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 91) % 16384 = 91 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1115) % 16384 = 1115 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2139) % 16384 = 2139 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3163) % 16384 = 3163 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4187) % 16384 = 4187 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5211) % 16384 = 5211 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6235) % 16384 = 6235 by omega]; decide)
  · exact desc_7259 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8283) % 16384 = 8283 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9307) % 16384 = 9307 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10331) % 16384 = 10331 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11355) % 16384 = 11355 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12379) % 16384 = 12379 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13403) % 16384 = 13403 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14427) % 16384 = 14427 by omega]; decide)
  · exact desc_15451 t

lemma part_603 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 603)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 603 ∨ r = 1627 ∨ r = 2651 ∨ r = 3675 ∨ r = 4699 ∨ r = 5723 ∨ r = 6747 ∨ r = 7771 ∨ r = 8795 ∨ r = 9819 ∨ r = 10843 ∨ r = 11867 ∨ r = 12891 ∨ r = 13915 ∨ r = 14939 ∨ r = 15963 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 603) % 16384 = 603 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1627) % 16384 = 1627 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2651) % 16384 = 2651 by omega]; decide)
  · exact desc_3675 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4699) % 16384 = 4699 by omega]; decide)
  · exact desc_5723 t
  · exact desc_6747 t
  · exact desc_7771 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8795) % 16384 = 8795 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9819) % 16384 = 9819 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10843) % 16384 = 10843 by omega]; decide)
  · exact desc_11867 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12891) % 16384 = 12891 by omega]; decide)
  · exact desc_13915 t
  · exact desc_14939 t
  · exact desc_15963 t

lemma part_859 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 859)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 859 ∨ r = 1883 ∨ r = 2907 ∨ r = 3931 ∨ r = 4955 ∨ r = 5979 ∨ r = 7003 ∨ r = 8027 ∨ r = 9051 ∨ r = 10075 ∨ r = 11099 ∨ r = 12123 ∨ r = 13147 ∨ r = 14171 ∨ r = 15195 ∨ r = 16219 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 859) % 16384 = 859 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1883) % 16384 = 1883 by omega]; decide)
  · exact desc_2907 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 3931) % 16384 = 3931 by omega]; decide)
  · exact desc_4955 t
  · exact desc_5979 t
  · exact desc_7003 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 8027) % 16384 = 8027 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9051) % 16384 = 9051 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10075) % 16384 = 10075 by omega]; decide)
  · exact desc_11099 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12123) % 16384 = 12123 by omega]; decide)
  · exact desc_13147 t
  · exact desc_14171 t
  · exact desc_15195 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16219) % 16384 = 16219 by omega]; decide)

lemma part_103 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 103)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 103 ∨ r = 1127 ∨ r = 2151 ∨ r = 3175 ∨ r = 4199 ∨ r = 5223 ∨ r = 6247 ∨ r = 7271 ∨ r = 8295 ∨ r = 9319 ∨ r = 10343 ∨ r = 11367 ∨ r = 12391 ∨ r = 13415 ∨ r = 14439 ∨ r = 15463 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 103) % 16384 = 103 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1127) % 16384 = 1127 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2151) % 16384 = 2151 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3175) % 16384 = 3175 by omega]; decide)
  · exact desc_4199 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5223) % 16384 = 5223 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6247) % 16384 = 6247 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7271) % 16384 = 7271 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8295) % 16384 = 8295 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9319) % 16384 = 9319 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10343) % 16384 = 10343 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11367) % 16384 = 11367 by omega]; decide)
  · exact desc_12391 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13415) % 16384 = 13415 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14439) % 16384 = 14439 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15463) % 16384 = 15463 by omega]; decide)

lemma part_359 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 359)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 359 ∨ r = 1383 ∨ r = 2407 ∨ r = 3431 ∨ r = 4455 ∨ r = 5479 ∨ r = 6503 ∨ r = 7527 ∨ r = 8551 ∨ r = 9575 ∨ r = 10599 ∨ r = 11623 ∨ r = 12647 ∨ r = 13671 ∨ r = 14695 ∨ r = 15719 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 359) % 16384 = 359 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1383) % 16384 = 1383 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2407) % 16384 = 2407 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3431) % 16384 = 3431 by omega]; decide)
  · exact desc_4455 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5479) % 16384 = 5479 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6503) % 16384 = 6503 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7527) % 16384 = 7527 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8551) % 16384 = 8551 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9575) % 16384 = 9575 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10599) % 16384 = 10599 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11623) % 16384 = 11623 by omega]; decide)
  · exact desc_12647 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13671) % 16384 = 13671 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14695) % 16384 = 14695 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15719) % 16384 = 15719 by omega]; decide)

lemma part_615 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 615)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 615 ∨ r = 1639 ∨ r = 2663 ∨ r = 3687 ∨ r = 4711 ∨ r = 5735 ∨ r = 6759 ∨ r = 7783 ∨ r = 8807 ∨ r = 9831 ∨ r = 10855 ∨ r = 11879 ∨ r = 12903 ∨ r = 13927 ∨ r = 14951 ∨ r = 15975 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_615 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1639) % 16384 = 1639 by omega]; decide)
  · exact desc_2663 t
  · exact desc_3687 t
  · exact desc_4711 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5735) % 16384 = 5735 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6759) % 16384 = 6759 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7783) % 16384 = 7783 by omega]; decide)
  · exact desc_8807 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9831) % 16384 = 9831 by omega]; decide)
  · exact desc_10855 t
  · exact desc_11879 t
  · exact desc_12903 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13927) % 16384 = 13927 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14951) % 16384 = 14951 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15975) % 16384 = 15975 by omega]; decide)

lemma part_871 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 871)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 871 ∨ r = 1895 ∨ r = 2919 ∨ r = 3943 ∨ r = 4967 ∨ r = 5991 ∨ r = 7015 ∨ r = 8039 ∨ r = 9063 ∨ r = 10087 ∨ r = 11111 ∨ r = 12135 ∨ r = 13159 ∨ r = 14183 ∨ r = 15207 ∨ r = 16231 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 871) % 16384 = 871 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1895) % 16384 = 1895 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2919) % 16384 = 2919 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 3943) % 16384 = 3943 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4967) % 16384 = 4967 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5991) % 16384 = 5991 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7015) % 16384 = 7015 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 8039) % 16384 = 8039 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9063) % 16384 = 9063 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10087) % 16384 = 10087 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11111) % 16384 = 11111 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12135) % 16384 = 12135 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13159) % 16384 = 13159 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14183) % 16384 = 14183 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15207) % 16384 = 15207 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16231) % 16384 = 16231 by omega]; decide)

lemma part_111 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 111)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 111 ∨ r = 1135 ∨ r = 2159 ∨ r = 3183 ∨ r = 4207 ∨ r = 5231 ∨ r = 6255 ∨ r = 7279 ∨ r = 8303 ∨ r = 9327 ∨ r = 10351 ∨ r = 11375 ∨ r = 12399 ∨ r = 13423 ∨ r = 14447 ∨ r = 15471 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 111) % 16384 = 111 by omega]; decide)
  · exact desc_1135 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2159) % 16384 = 2159 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3183) % 16384 = 3183 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4207) % 16384 = 4207 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5231) % 16384 = 5231 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6255) % 16384 = 6255 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7279) % 16384 = 7279 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8303) % 16384 = 8303 by omega]; decide)
  · exact desc_9327 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10351) % 16384 = 10351 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11375) % 16384 = 11375 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12399) % 16384 = 12399 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13423) % 16384 = 13423 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14447) % 16384 = 14447 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15471) % 16384 = 15471 by omega]; decide)

lemma part_623 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 623)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 623 ∨ r = 1647 ∨ r = 2671 ∨ r = 3695 ∨ r = 4719 ∨ r = 5743 ∨ r = 6767 ∨ r = 7791 ∨ r = 8815 ∨ r = 9839 ∨ r = 10863 ∨ r = 11887 ∨ r = 12911 ∨ r = 13935 ∨ r = 14959 ∨ r = 15983 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_623 t
  · exact desc_1647 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2671) % 16384 = 2671 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3695) % 16384 = 3695 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4719) % 16384 = 4719 by omega]; decide)
  · exact desc_5743 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6767) % 16384 = 6767 by omega]; decide)
  · exact desc_7791 t
  · exact desc_8815 t
  · exact desc_9839 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10863) % 16384 = 10863 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11887) % 16384 = 11887 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12911) % 16384 = 12911 by omega]; decide)
  · exact desc_13935 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14959) % 16384 = 14959 by omega]; decide)
  · exact desc_15983 t

lemma part_879 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 879)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 879 ∨ r = 1903 ∨ r = 2927 ∨ r = 3951 ∨ r = 4975 ∨ r = 5999 ∨ r = 7023 ∨ r = 8047 ∨ r = 9071 ∨ r = 10095 ∨ r = 11119 ∨ r = 12143 ∨ r = 13167 ∨ r = 14191 ∨ r = 15215 ∨ r = 16239 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_879 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1903) % 16384 = 1903 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2927) % 16384 = 2927 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 3951) % 16384 = 3951 by omega]; decide)
  · exact desc_4975 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5999) % 16384 = 5999 by omega]; decide)
  · exact desc_7023 t
  · exact desc_8047 t
  · exact desc_9071 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10095) % 16384 = 10095 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11119) % 16384 = 11119 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12143) % 16384 = 12143 by omega]; decide)
  · exact desc_13167 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14191) % 16384 = 14191 by omega]; decide)
  · exact desc_15215 t
  · exact desc_16239 t

lemma part_127 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 127)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 127 ∨ r = 1151 ∨ r = 2175 ∨ r = 3199 ∨ r = 4223 ∨ r = 5247 ∨ r = 6271 ∨ r = 7295 ∨ r = 8319 ∨ r = 9343 ∨ r = 10367 ∨ r = 11391 ∨ r = 12415 ∨ r = 13439 ∨ r = 14463 ∨ r = 15487 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 127) % 16384 = 127 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1151) % 16384 = 1151 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2175) % 16384 = 2175 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3199) % 16384 = 3199 by omega]; decide)
  · exact desc_4223 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5247) % 16384 = 5247 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6271) % 16384 = 6271 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7295) % 16384 = 7295 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8319) % 16384 = 8319 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9343) % 16384 = 9343 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10367) % 16384 = 10367 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11391) % 16384 = 11391 by omega]; decide)
  · exact desc_12415 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13439) % 16384 = 13439 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14463) % 16384 = 14463 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15487) % 16384 = 15487 by omega]; decide)

lemma part_383 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 383)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 383 ∨ r = 1407 ∨ r = 2431 ∨ r = 3455 ∨ r = 4479 ∨ r = 5503 ∨ r = 6527 ∨ r = 7551 ∨ r = 8575 ∨ r = 9599 ∨ r = 10623 ∨ r = 11647 ∨ r = 12671 ∨ r = 13695 ∨ r = 14719 ∨ r = 15743 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_383 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1407) % 16384 = 1407 by omega]; decide)
  · exact desc_2431 t
  · exact desc_3455 t
  · exact desc_4479 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5503) % 16384 = 5503 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6527) % 16384 = 6527 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7551) % 16384 = 7551 by omega]; decide)
  · exact desc_8575 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9599) % 16384 = 9599 by omega]; decide)
  · exact desc_10623 t
  · exact desc_11647 t
  · exact desc_12671 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13695) % 16384 = 13695 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14719) % 16384 = 14719 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15743) % 16384 = 15743 by omega]; decide)

lemma part_639 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 639)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 639 ∨ r = 1663 ∨ r = 2687 ∨ r = 3711 ∨ r = 4735 ∨ r = 5759 ∨ r = 6783 ∨ r = 7807 ∨ r = 8831 ∨ r = 9855 ∨ r = 10879 ∨ r = 11903 ∨ r = 12927 ∨ r = 13951 ∨ r = 14975 ∨ r = 15999 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 639) % 16384 = 639 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1663) % 16384 = 1663 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2687) % 16384 = 2687 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3711) % 16384 = 3711 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4735) % 16384 = 4735 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5759) % 16384 = 5759 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6783) % 16384 = 6783 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7807) % 16384 = 7807 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8831) % 16384 = 8831 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9855) % 16384 = 9855 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10879) % 16384 = 10879 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11903) % 16384 = 11903 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12927) % 16384 = 12927 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13951) % 16384 = 13951 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14975) % 16384 = 14975 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15999) % 16384 = 15999 by omega]; decide)

lemma part_895 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 895)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 895 ∨ r = 1919 ∨ r = 2943 ∨ r = 3967 ∨ r = 4991 ∨ r = 6015 ∨ r = 7039 ∨ r = 8063 ∨ r = 9087 ∨ r = 10111 ∨ r = 11135 ∨ r = 12159 ∨ r = 13183 ∨ r = 14207 ∨ r = 15231 ∨ r = 16255 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 895) % 16384 = 895 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1919) % 16384 = 1919 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2943) % 16384 = 2943 by omega]; decide)
  · exact desc_3967 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4991) % 16384 = 4991 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6015) % 16384 = 6015 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7039) % 16384 = 7039 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 8063) % 16384 = 8063 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9087) % 16384 = 9087 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10111) % 16384 = 10111 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11135) % 16384 = 11135 by omega]; decide)
  · exact desc_12159 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13183) % 16384 = 13183 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14207) % 16384 = 14207 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15231) % 16384 = 15231 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16255) % 16384 = 16255 by omega]; decide)

lemma part_155 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 155)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 155 ∨ r = 1179 ∨ r = 2203 ∨ r = 3227 ∨ r = 4251 ∨ r = 5275 ∨ r = 6299 ∨ r = 7323 ∨ r = 8347 ∨ r = 9371 ∨ r = 10395 ∨ r = 11419 ∨ r = 12443 ∨ r = 13467 ∨ r = 14491 ∨ r = 15515 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 155) % 16384 = 155 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1179) % 16384 = 1179 by omega]; decide)
  · exact desc_2203 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3227) % 16384 = 3227 by omega]; decide)
  · exact desc_4251 t
  · exact desc_5275 t
  · exact desc_6299 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7323) % 16384 = 7323 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8347) % 16384 = 8347 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9371) % 16384 = 9371 by omega]; decide)
  · exact desc_10395 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11419) % 16384 = 11419 by omega]; decide)
  · exact desc_12443 t
  · exact desc_13467 t
  · exact desc_14491 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15515) % 16384 = 15515 by omega]; decide)

lemma part_411 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 411)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 411 ∨ r = 1435 ∨ r = 2459 ∨ r = 3483 ∨ r = 4507 ∨ r = 5531 ∨ r = 6555 ∨ r = 7579 ∨ r = 8603 ∨ r = 9627 ∨ r = 10651 ∨ r = 11675 ∨ r = 12699 ∨ r = 13723 ∨ r = 14747 ∨ r = 15771 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 411) % 16384 = 411 by omega]; decide)
  · exact desc_1435 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2459) % 16384 = 2459 by omega]; decide)
  · exact desc_3483 t
  · exact desc_4507 t
  · exact desc_5531 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6555) % 16384 = 6555 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7579) % 16384 = 7579 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8603) % 16384 = 8603 by omega]; decide)
  · exact desc_9627 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10651) % 16384 = 10651 by omega]; decide)
  · exact desc_11675 t
  · exact desc_12699 t
  · exact desc_13723 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14747) % 16384 = 14747 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15771) % 16384 = 15771 by omega]; decide)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1135_erdos_1135_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n hn h27 hmem
  obtain ⟨t, r, hr2, rfl⟩ : ∃ t r, r < 16384 ∧ n = 16384 * t + r :=
    ⟨n / 16384, n % 16384, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 16384).symm⟩
  have hr : r % 1024 ∈ ([91, 603, 859, 103, 359, 615, 871, 111, 623, 879, 127, 383, 639, 895, 155, 411] : List ℕ) := by
    rwa [show (16384 * t + r) % 1024 = r % 1024 by omega] at hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact part_91 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_603 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_859 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_103 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_359 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_615 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_871 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_111 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_623 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_879 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_127 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_383 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_639 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_895 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_155 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_411 h1 h2 h3 h4 t r h hr2 hn h27

end OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1

