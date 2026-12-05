import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1

/-!
Reduction Erdos1135.erdos_1135.R1.H1.R1.H3.R1 of step Erdos1135.erdos_1135.R1.H1.R1.H3.

Each of the sixteen classes mod 1024 of this step lifts to sixteen classes mod 16384.  For
70 of the 256 lifts the plain Collatz orbit of 16384 t + s is affine in t long enough to
drop below its start (uniform chains of at most 21 steps); these are proved here.  The
remaining 186 lifts are split into H1 to H4.
-/

namespace OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1

open CollatzConjecture

/-- Remaining lifts mod 16384, group 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 16384 ∈ ([159, 167, 223, 415, 447, 667, 671, 703, 927, 959, 1183, 1439, 1471, 1487, 1691, 1695, 1743, 1951, 1959, 2207, 2215, 2255, 2463, 2495, 2511, 2715, 2719, 2727, 2751, 2767, 2983, 3007, 3231, 3239, 3263, 3279, 3487, 3519, 3535, 3739, 3743, 3751, 3775, 3791, 3999, 4007, 4031] : List ℕ) →
    ∃ t : ℕ, collatzStep^[t] n < n

/-- Remaining lifts mod 16384, group 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 16384 ∈ ([4255, 4263, 4287, 4303, 4319, 4511, 4543, 4763, 4767, 4775, 4799, 4815, 5055, 5279, 5287, 5311, 5343, 5535, 5567, 5583, 5791, 5823, 5839, 6055, 6079, 6303, 6311, 6351, 6367, 6591, 6811, 6823, 6847, 6863, 7103, 7327, 7335, 7359, 7583, 7615, 7835, 7839, 7871, 7887, 8095, 8127, 8351] : List ℕ) →
    ∃ t : ℕ, collatzStep^[t] n < n

/-- Remaining lifts mod 16384, group 3. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 16384 ∈ ([8359, 8415, 8607, 8639, 8859, 8863, 8895, 9119, 9151, 9375, 9631, 9663, 9679, 9883, 9887, 9935, 10143, 10151, 10399, 10407, 10447, 10655, 10687, 10703, 10907, 10911, 10919, 10943, 10959, 11175, 11199, 11423, 11431, 11455, 11471, 11679, 11711, 11727, 11931, 11935, 11943, 11967, 11983, 12191, 12199, 12223, 12447] : List ℕ) →
    ∃ t : ℕ, collatzStep^[t] n < n

/-- Remaining lifts mod 16384, group 4. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 16384 ∈ ([12455, 12479, 12495, 12511, 12703, 12735, 12955, 12959, 12967, 12991, 13007, 13247, 13471, 13479, 13503, 13535, 13727, 13759, 13775, 13983, 14015, 14031, 14247, 14271, 14495, 14503, 14543, 14559, 14783, 15003, 15015, 15039, 15055, 15295, 15519, 15527, 15551, 15775, 15807, 16027, 16031, 16063, 16079, 16287, 16319] : List ℕ) →
    ∃ t : ℕ, collatzStep^[t] n < n

lemma s_val (y v : ℕ) (h : (y % 2 = 0 ∧ 2 * v = y) ∨ (y % 2 = 1 ∧ v = 3 * y + 1)) :
    collatzStep y = v := by
  unfold collatzStep
  split_ifs with he <;> simp only [Nat.even_iff] at he <;> omega

lemma desc_191 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 191) < 16384 * t + 191 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 191) (49152 * t + 574) (by omega),
    s_val (49152 * t + 574) (24576 * t + 287) (by omega),
    s_val (24576 * t + 287) (73728 * t + 862) (by omega),
    s_val (73728 * t + 862) (36864 * t + 431) (by omega),
    s_val (36864 * t + 431) (110592 * t + 1294) (by omega),
    s_val (110592 * t + 1294) (55296 * t + 647) (by omega),
    s_val (55296 * t + 647) (165888 * t + 1942) (by omega),
    s_val (165888 * t + 1942) (82944 * t + 971) (by omega),
    s_val (82944 * t + 971) (248832 * t + 2914) (by omega),
    s_val (248832 * t + 2914) (124416 * t + 1457) (by omega),
    s_val (124416 * t + 1457) (373248 * t + 4372) (by omega),
    s_val (373248 * t + 4372) (186624 * t + 2186) (by omega),
    s_val (186624 * t + 2186) (93312 * t + 1093) (by omega),
    s_val (93312 * t + 1093) (279936 * t + 3280) (by omega),
    s_val (279936 * t + 3280) (139968 * t + 1640) (by omega),
    s_val (139968 * t + 1640) (69984 * t + 820) (by omega),
    s_val (69984 * t + 820) (34992 * t + 410) (by omega),
    s_val (34992 * t + 410) (17496 * t + 205) (by omega),
    s_val (17496 * t + 205) (52488 * t + 616) (by omega),
    s_val (52488 * t + 616) (26244 * t + 308) (by omega),
    s_val (26244 * t + 308) (13122 * t + 154) (by omega)]
  omega

lemma desc_207 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 207) < 16384 * t + 207 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 207) (49152 * t + 622) (by omega),
    s_val (49152 * t + 622) (24576 * t + 311) (by omega),
    s_val (24576 * t + 311) (73728 * t + 934) (by omega),
    s_val (73728 * t + 934) (36864 * t + 467) (by omega),
    s_val (36864 * t + 467) (110592 * t + 1402) (by omega),
    s_val (110592 * t + 1402) (55296 * t + 701) (by omega),
    s_val (55296 * t + 701) (165888 * t + 2104) (by omega),
    s_val (165888 * t + 2104) (82944 * t + 1052) (by omega),
    s_val (82944 * t + 1052) (41472 * t + 526) (by omega),
    s_val (41472 * t + 526) (20736 * t + 263) (by omega),
    s_val (20736 * t + 263) (62208 * t + 790) (by omega),
    s_val (62208 * t + 790) (31104 * t + 395) (by omega),
    s_val (31104 * t + 395) (93312 * t + 1186) (by omega),
    s_val (93312 * t + 1186) (46656 * t + 593) (by omega),
    s_val (46656 * t + 593) (139968 * t + 1780) (by omega),
    s_val (139968 * t + 1780) (69984 * t + 890) (by omega),
    s_val (69984 * t + 890) (34992 * t + 445) (by omega),
    s_val (34992 * t + 445) (104976 * t + 1336) (by omega),
    s_val (104976 * t + 1336) (52488 * t + 668) (by omega),
    s_val (52488 * t + 668) (26244 * t + 334) (by omega),
    s_val (26244 * t + 334) (13122 * t + 167) (by omega)]
  omega

lemma desc_463 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 463) < 16384 * t + 463 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 463) (49152 * t + 1390) (by omega),
    s_val (49152 * t + 1390) (24576 * t + 695) (by omega),
    s_val (24576 * t + 695) (73728 * t + 2086) (by omega),
    s_val (73728 * t + 2086) (36864 * t + 1043) (by omega),
    s_val (36864 * t + 1043) (110592 * t + 3130) (by omega),
    s_val (110592 * t + 3130) (55296 * t + 1565) (by omega),
    s_val (55296 * t + 1565) (165888 * t + 4696) (by omega),
    s_val (165888 * t + 4696) (82944 * t + 2348) (by omega),
    s_val (82944 * t + 2348) (41472 * t + 1174) (by omega),
    s_val (41472 * t + 1174) (20736 * t + 587) (by omega),
    s_val (20736 * t + 587) (62208 * t + 1762) (by omega),
    s_val (62208 * t + 1762) (31104 * t + 881) (by omega),
    s_val (31104 * t + 881) (93312 * t + 2644) (by omega),
    s_val (93312 * t + 2644) (46656 * t + 1322) (by omega),
    s_val (46656 * t + 1322) (23328 * t + 661) (by omega),
    s_val (23328 * t + 661) (69984 * t + 1984) (by omega),
    s_val (69984 * t + 1984) (34992 * t + 992) (by omega),
    s_val (34992 * t + 992) (17496 * t + 496) (by omega),
    s_val (17496 * t + 496) (8748 * t + 248) (by omega)]
  omega

lemma desc_679 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 679) < 16384 * t + 679 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 679) (49152 * t + 2038) (by omega),
    s_val (49152 * t + 2038) (24576 * t + 1019) (by omega),
    s_val (24576 * t + 1019) (73728 * t + 3058) (by omega),
    s_val (73728 * t + 3058) (36864 * t + 1529) (by omega),
    s_val (36864 * t + 1529) (110592 * t + 4588) (by omega),
    s_val (110592 * t + 4588) (55296 * t + 2294) (by omega),
    s_val (55296 * t + 2294) (27648 * t + 1147) (by omega),
    s_val (27648 * t + 1147) (82944 * t + 3442) (by omega),
    s_val (82944 * t + 3442) (41472 * t + 1721) (by omega),
    s_val (41472 * t + 1721) (124416 * t + 5164) (by omega),
    s_val (124416 * t + 5164) (62208 * t + 2582) (by omega),
    s_val (62208 * t + 2582) (31104 * t + 1291) (by omega),
    s_val (31104 * t + 1291) (93312 * t + 3874) (by omega),
    s_val (93312 * t + 3874) (46656 * t + 1937) (by omega),
    s_val (46656 * t + 1937) (139968 * t + 5812) (by omega),
    s_val (139968 * t + 5812) (69984 * t + 2906) (by omega),
    s_val (69984 * t + 2906) (34992 * t + 1453) (by omega),
    s_val (34992 * t + 1453) (104976 * t + 4360) (by omega),
    s_val (104976 * t + 4360) (52488 * t + 2180) (by omega),
    s_val (52488 * t + 2180) (26244 * t + 1090) (by omega),
    s_val (26244 * t + 1090) (13122 * t + 545) (by omega)]
  omega

lemma desc_719 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 719) < 16384 * t + 719 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 719) (49152 * t + 2158) (by omega),
    s_val (49152 * t + 2158) (24576 * t + 1079) (by omega),
    s_val (24576 * t + 1079) (73728 * t + 3238) (by omega),
    s_val (73728 * t + 3238) (36864 * t + 1619) (by omega),
    s_val (36864 * t + 1619) (110592 * t + 4858) (by omega),
    s_val (110592 * t + 4858) (55296 * t + 2429) (by omega),
    s_val (55296 * t + 2429) (165888 * t + 7288) (by omega),
    s_val (165888 * t + 7288) (82944 * t + 3644) (by omega),
    s_val (82944 * t + 3644) (41472 * t + 1822) (by omega),
    s_val (41472 * t + 1822) (20736 * t + 911) (by omega),
    s_val (20736 * t + 911) (62208 * t + 2734) (by omega),
    s_val (62208 * t + 2734) (31104 * t + 1367) (by omega),
    s_val (31104 * t + 1367) (93312 * t + 4102) (by omega),
    s_val (93312 * t + 4102) (46656 * t + 2051) (by omega),
    s_val (46656 * t + 2051) (139968 * t + 6154) (by omega),
    s_val (139968 * t + 6154) (69984 * t + 3077) (by omega),
    s_val (69984 * t + 3077) (209952 * t + 9232) (by omega),
    s_val (209952 * t + 9232) (104976 * t + 4616) (by omega),
    s_val (104976 * t + 4616) (52488 * t + 2308) (by omega),
    s_val (52488 * t + 2308) (26244 * t + 1154) (by omega),
    s_val (26244 * t + 1154) (13122 * t + 577) (by omega)]
  omega

lemma desc_935 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 935) < 16384 * t + 935 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 935) (49152 * t + 2806) (by omega),
    s_val (49152 * t + 2806) (24576 * t + 1403) (by omega),
    s_val (24576 * t + 1403) (73728 * t + 4210) (by omega),
    s_val (73728 * t + 4210) (36864 * t + 2105) (by omega),
    s_val (36864 * t + 2105) (110592 * t + 6316) (by omega),
    s_val (110592 * t + 6316) (55296 * t + 3158) (by omega),
    s_val (55296 * t + 3158) (27648 * t + 1579) (by omega),
    s_val (27648 * t + 1579) (82944 * t + 4738) (by omega),
    s_val (82944 * t + 4738) (41472 * t + 2369) (by omega),
    s_val (41472 * t + 2369) (124416 * t + 7108) (by omega),
    s_val (124416 * t + 7108) (62208 * t + 3554) (by omega),
    s_val (62208 * t + 3554) (31104 * t + 1777) (by omega),
    s_val (31104 * t + 1777) (93312 * t + 5332) (by omega),
    s_val (93312 * t + 5332) (46656 * t + 2666) (by omega),
    s_val (46656 * t + 2666) (23328 * t + 1333) (by omega),
    s_val (23328 * t + 1333) (69984 * t + 4000) (by omega),
    s_val (69984 * t + 4000) (34992 * t + 2000) (by omega),
    s_val (34992 * t + 2000) (17496 * t + 1000) (by omega),
    s_val (17496 * t + 1000) (8748 * t + 500) (by omega)]
  omega

lemma desc_1191 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 1191) < 16384 * t + 1191 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1191) (49152 * t + 3574) (by omega),
    s_val (49152 * t + 3574) (24576 * t + 1787) (by omega),
    s_val (24576 * t + 1787) (73728 * t + 5362) (by omega),
    s_val (73728 * t + 5362) (36864 * t + 2681) (by omega),
    s_val (36864 * t + 2681) (110592 * t + 8044) (by omega),
    s_val (110592 * t + 8044) (55296 * t + 4022) (by omega),
    s_val (55296 * t + 4022) (27648 * t + 2011) (by omega),
    s_val (27648 * t + 2011) (82944 * t + 6034) (by omega),
    s_val (82944 * t + 6034) (41472 * t + 3017) (by omega),
    s_val (41472 * t + 3017) (124416 * t + 9052) (by omega),
    s_val (124416 * t + 9052) (62208 * t + 4526) (by omega),
    s_val (62208 * t + 4526) (31104 * t + 2263) (by omega),
    s_val (31104 * t + 2263) (93312 * t + 6790) (by omega),
    s_val (93312 * t + 6790) (46656 * t + 3395) (by omega),
    s_val (46656 * t + 3395) (139968 * t + 10186) (by omega),
    s_val (139968 * t + 10186) (69984 * t + 5093) (by omega),
    s_val (69984 * t + 5093) (209952 * t + 15280) (by omega),
    s_val (209952 * t + 15280) (104976 * t + 7640) (by omega),
    s_val (104976 * t + 7640) (52488 * t + 3820) (by omega),
    s_val (52488 * t + 3820) (26244 * t + 1910) (by omega),
    s_val (26244 * t + 1910) (13122 * t + 955) (by omega)]
  omega

lemma desc_1215 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 1215) < 16384 * t + 1215 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1215) (49152 * t + 3646) (by omega),
    s_val (49152 * t + 3646) (24576 * t + 1823) (by omega),
    s_val (24576 * t + 1823) (73728 * t + 5470) (by omega),
    s_val (73728 * t + 5470) (36864 * t + 2735) (by omega),
    s_val (36864 * t + 2735) (110592 * t + 8206) (by omega),
    s_val (110592 * t + 8206) (55296 * t + 4103) (by omega),
    s_val (55296 * t + 4103) (165888 * t + 12310) (by omega),
    s_val (165888 * t + 12310) (82944 * t + 6155) (by omega),
    s_val (82944 * t + 6155) (248832 * t + 18466) (by omega),
    s_val (248832 * t + 18466) (124416 * t + 9233) (by omega),
    s_val (124416 * t + 9233) (373248 * t + 27700) (by omega),
    s_val (373248 * t + 27700) (186624 * t + 13850) (by omega),
    s_val (186624 * t + 13850) (93312 * t + 6925) (by omega),
    s_val (93312 * t + 6925) (279936 * t + 20776) (by omega),
    s_val (279936 * t + 20776) (139968 * t + 10388) (by omega),
    s_val (139968 * t + 10388) (69984 * t + 5194) (by omega),
    s_val (69984 * t + 5194) (34992 * t + 2597) (by omega),
    s_val (34992 * t + 2597) (104976 * t + 7792) (by omega),
    s_val (104976 * t + 7792) (52488 * t + 3896) (by omega),
    s_val (52488 * t + 3896) (26244 * t + 1948) (by omega),
    s_val (26244 * t + 1948) (13122 * t + 974) (by omega)]
  omega

lemma desc_1231 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 1231) < 16384 * t + 1231 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1231) (49152 * t + 3694) (by omega),
    s_val (49152 * t + 3694) (24576 * t + 1847) (by omega),
    s_val (24576 * t + 1847) (73728 * t + 5542) (by omega),
    s_val (73728 * t + 5542) (36864 * t + 2771) (by omega),
    s_val (36864 * t + 2771) (110592 * t + 8314) (by omega),
    s_val (110592 * t + 8314) (55296 * t + 4157) (by omega),
    s_val (55296 * t + 4157) (165888 * t + 12472) (by omega),
    s_val (165888 * t + 12472) (82944 * t + 6236) (by omega),
    s_val (82944 * t + 6236) (41472 * t + 3118) (by omega),
    s_val (41472 * t + 3118) (20736 * t + 1559) (by omega),
    s_val (20736 * t + 1559) (62208 * t + 4678) (by omega),
    s_val (62208 * t + 4678) (31104 * t + 2339) (by omega),
    s_val (31104 * t + 2339) (93312 * t + 7018) (by omega),
    s_val (93312 * t + 7018) (46656 * t + 3509) (by omega),
    s_val (46656 * t + 3509) (139968 * t + 10528) (by omega),
    s_val (139968 * t + 10528) (69984 * t + 5264) (by omega),
    s_val (69984 * t + 5264) (34992 * t + 2632) (by omega),
    s_val (34992 * t + 2632) (17496 * t + 1316) (by omega),
    s_val (17496 * t + 1316) (8748 * t + 658) (by omega)]
  omega

lemma desc_1247 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 1247) < 16384 * t + 1247 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1247) (49152 * t + 3742) (by omega),
    s_val (49152 * t + 3742) (24576 * t + 1871) (by omega),
    s_val (24576 * t + 1871) (73728 * t + 5614) (by omega),
    s_val (73728 * t + 5614) (36864 * t + 2807) (by omega),
    s_val (36864 * t + 2807) (110592 * t + 8422) (by omega),
    s_val (110592 * t + 8422) (55296 * t + 4211) (by omega),
    s_val (55296 * t + 4211) (165888 * t + 12634) (by omega),
    s_val (165888 * t + 12634) (82944 * t + 6317) (by omega),
    s_val (82944 * t + 6317) (248832 * t + 18952) (by omega),
    s_val (248832 * t + 18952) (124416 * t + 9476) (by omega),
    s_val (124416 * t + 9476) (62208 * t + 4738) (by omega),
    s_val (62208 * t + 4738) (31104 * t + 2369) (by omega),
    s_val (31104 * t + 2369) (93312 * t + 7108) (by omega),
    s_val (93312 * t + 7108) (46656 * t + 3554) (by omega),
    s_val (46656 * t + 3554) (23328 * t + 1777) (by omega),
    s_val (23328 * t + 1777) (69984 * t + 5332) (by omega),
    s_val (69984 * t + 5332) (34992 * t + 2666) (by omega),
    s_val (34992 * t + 2666) (17496 * t + 1333) (by omega),
    s_val (17496 * t + 1333) (52488 * t + 4000) (by omega),
    s_val (52488 * t + 4000) (26244 * t + 2000) (by omega),
    s_val (26244 * t + 2000) (13122 * t + 1000) (by omega)]
  omega

lemma desc_1703 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 1703) < 16384 * t + 1703 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1703) (49152 * t + 5110) (by omega),
    s_val (49152 * t + 5110) (24576 * t + 2555) (by omega),
    s_val (24576 * t + 2555) (73728 * t + 7666) (by omega),
    s_val (73728 * t + 7666) (36864 * t + 3833) (by omega),
    s_val (36864 * t + 3833) (110592 * t + 11500) (by omega),
    s_val (110592 * t + 11500) (55296 * t + 5750) (by omega),
    s_val (55296 * t + 5750) (27648 * t + 2875) (by omega),
    s_val (27648 * t + 2875) (82944 * t + 8626) (by omega),
    s_val (82944 * t + 8626) (41472 * t + 4313) (by omega),
    s_val (41472 * t + 4313) (124416 * t + 12940) (by omega),
    s_val (124416 * t + 12940) (62208 * t + 6470) (by omega),
    s_val (62208 * t + 6470) (31104 * t + 3235) (by omega),
    s_val (31104 * t + 3235) (93312 * t + 9706) (by omega),
    s_val (93312 * t + 9706) (46656 * t + 4853) (by omega),
    s_val (46656 * t + 4853) (139968 * t + 14560) (by omega),
    s_val (139968 * t + 14560) (69984 * t + 7280) (by omega),
    s_val (69984 * t + 7280) (34992 * t + 3640) (by omega),
    s_val (34992 * t + 3640) (17496 * t + 1820) (by omega),
    s_val (17496 * t + 1820) (8748 * t + 910) (by omega)]
  omega

lemma desc_1727 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 1727) < 16384 * t + 1727 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1727) (49152 * t + 5182) (by omega),
    s_val (49152 * t + 5182) (24576 * t + 2591) (by omega),
    s_val (24576 * t + 2591) (73728 * t + 7774) (by omega),
    s_val (73728 * t + 7774) (36864 * t + 3887) (by omega),
    s_val (36864 * t + 3887) (110592 * t + 11662) (by omega),
    s_val (110592 * t + 11662) (55296 * t + 5831) (by omega),
    s_val (55296 * t + 5831) (165888 * t + 17494) (by omega),
    s_val (165888 * t + 17494) (82944 * t + 8747) (by omega),
    s_val (82944 * t + 8747) (248832 * t + 26242) (by omega),
    s_val (248832 * t + 26242) (124416 * t + 13121) (by omega),
    s_val (124416 * t + 13121) (373248 * t + 39364) (by omega),
    s_val (373248 * t + 39364) (186624 * t + 19682) (by omega),
    s_val (186624 * t + 19682) (93312 * t + 9841) (by omega),
    s_val (93312 * t + 9841) (279936 * t + 29524) (by omega),
    s_val (279936 * t + 29524) (139968 * t + 14762) (by omega),
    s_val (139968 * t + 14762) (69984 * t + 7381) (by omega),
    s_val (69984 * t + 7381) (209952 * t + 22144) (by omega),
    s_val (209952 * t + 22144) (104976 * t + 11072) (by omega),
    s_val (104976 * t + 11072) (52488 * t + 5536) (by omega),
    s_val (52488 * t + 5536) (26244 * t + 2768) (by omega),
    s_val (26244 * t + 2768) (13122 * t + 1384) (by omega)]
  omega

lemma desc_1983 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 1983) < 16384 * t + 1983 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1983) (49152 * t + 5950) (by omega),
    s_val (49152 * t + 5950) (24576 * t + 2975) (by omega),
    s_val (24576 * t + 2975) (73728 * t + 8926) (by omega),
    s_val (73728 * t + 8926) (36864 * t + 4463) (by omega),
    s_val (36864 * t + 4463) (110592 * t + 13390) (by omega),
    s_val (110592 * t + 13390) (55296 * t + 6695) (by omega),
    s_val (55296 * t + 6695) (165888 * t + 20086) (by omega),
    s_val (165888 * t + 20086) (82944 * t + 10043) (by omega),
    s_val (82944 * t + 10043) (248832 * t + 30130) (by omega),
    s_val (248832 * t + 30130) (124416 * t + 15065) (by omega),
    s_val (124416 * t + 15065) (373248 * t + 45196) (by omega),
    s_val (373248 * t + 45196) (186624 * t + 22598) (by omega),
    s_val (186624 * t + 22598) (93312 * t + 11299) (by omega),
    s_val (93312 * t + 11299) (279936 * t + 33898) (by omega),
    s_val (279936 * t + 33898) (139968 * t + 16949) (by omega),
    s_val (139968 * t + 16949) (419904 * t + 50848) (by omega),
    s_val (419904 * t + 50848) (209952 * t + 25424) (by omega),
    s_val (209952 * t + 25424) (104976 * t + 12712) (by omega),
    s_val (104976 * t + 12712) (52488 * t + 6356) (by omega),
    s_val (52488 * t + 6356) (26244 * t + 3178) (by omega),
    s_val (26244 * t + 3178) (13122 * t + 1589) (by omega)]
  omega

lemma desc_2239 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 2239) < 16384 * t + 2239 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2239) (49152 * t + 6718) (by omega),
    s_val (49152 * t + 6718) (24576 * t + 3359) (by omega),
    s_val (24576 * t + 3359) (73728 * t + 10078) (by omega),
    s_val (73728 * t + 10078) (36864 * t + 5039) (by omega),
    s_val (36864 * t + 5039) (110592 * t + 15118) (by omega),
    s_val (110592 * t + 15118) (55296 * t + 7559) (by omega),
    s_val (55296 * t + 7559) (165888 * t + 22678) (by omega),
    s_val (165888 * t + 22678) (82944 * t + 11339) (by omega),
    s_val (82944 * t + 11339) (248832 * t + 34018) (by omega),
    s_val (248832 * t + 34018) (124416 * t + 17009) (by omega),
    s_val (124416 * t + 17009) (373248 * t + 51028) (by omega),
    s_val (373248 * t + 51028) (186624 * t + 25514) (by omega),
    s_val (186624 * t + 25514) (93312 * t + 12757) (by omega),
    s_val (93312 * t + 12757) (279936 * t + 38272) (by omega),
    s_val (279936 * t + 38272) (139968 * t + 19136) (by omega),
    s_val (139968 * t + 19136) (69984 * t + 9568) (by omega),
    s_val (69984 * t + 9568) (34992 * t + 4784) (by omega),
    s_val (34992 * t + 4784) (17496 * t + 2392) (by omega),
    s_val (17496 * t + 2392) (8748 * t + 1196) (by omega)]
  omega

lemma desc_2271 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 2271) < 16384 * t + 2271 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2271) (49152 * t + 6814) (by omega),
    s_val (49152 * t + 6814) (24576 * t + 3407) (by omega),
    s_val (24576 * t + 3407) (73728 * t + 10222) (by omega),
    s_val (73728 * t + 10222) (36864 * t + 5111) (by omega),
    s_val (36864 * t + 5111) (110592 * t + 15334) (by omega),
    s_val (110592 * t + 15334) (55296 * t + 7667) (by omega),
    s_val (55296 * t + 7667) (165888 * t + 23002) (by omega),
    s_val (165888 * t + 23002) (82944 * t + 11501) (by omega),
    s_val (82944 * t + 11501) (248832 * t + 34504) (by omega),
    s_val (248832 * t + 34504) (124416 * t + 17252) (by omega),
    s_val (124416 * t + 17252) (62208 * t + 8626) (by omega),
    s_val (62208 * t + 8626) (31104 * t + 4313) (by omega),
    s_val (31104 * t + 4313) (93312 * t + 12940) (by omega),
    s_val (93312 * t + 12940) (46656 * t + 6470) (by omega),
    s_val (46656 * t + 6470) (23328 * t + 3235) (by omega),
    s_val (23328 * t + 3235) (69984 * t + 9706) (by omega),
    s_val (69984 * t + 9706) (34992 * t + 4853) (by omega),
    s_val (34992 * t + 4853) (104976 * t + 14560) (by omega),
    s_val (104976 * t + 14560) (52488 * t + 7280) (by omega),
    s_val (52488 * t + 7280) (26244 * t + 3640) (by omega),
    s_val (26244 * t + 3640) (13122 * t + 1820) (by omega)]
  omega

lemma desc_2975 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 2975) < 16384 * t + 2975 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2975) (49152 * t + 8926) (by omega),
    s_val (49152 * t + 8926) (24576 * t + 4463) (by omega),
    s_val (24576 * t + 4463) (73728 * t + 13390) (by omega),
    s_val (73728 * t + 13390) (36864 * t + 6695) (by omega),
    s_val (36864 * t + 6695) (110592 * t + 20086) (by omega),
    s_val (110592 * t + 20086) (55296 * t + 10043) (by omega),
    s_val (55296 * t + 10043) (165888 * t + 30130) (by omega),
    s_val (165888 * t + 30130) (82944 * t + 15065) (by omega),
    s_val (82944 * t + 15065) (248832 * t + 45196) (by omega),
    s_val (248832 * t + 45196) (124416 * t + 22598) (by omega),
    s_val (124416 * t + 22598) (62208 * t + 11299) (by omega),
    s_val (62208 * t + 11299) (186624 * t + 33898) (by omega),
    s_val (186624 * t + 33898) (93312 * t + 16949) (by omega),
    s_val (93312 * t + 16949) (279936 * t + 50848) (by omega),
    s_val (279936 * t + 50848) (139968 * t + 25424) (by omega),
    s_val (139968 * t + 25424) (69984 * t + 12712) (by omega),
    s_val (69984 * t + 12712) (34992 * t + 6356) (by omega),
    s_val (34992 * t + 6356) (17496 * t + 3178) (by omega),
    s_val (17496 * t + 3178) (8748 * t + 1589) (by omega)]
  omega

lemma desc_3295 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 3295) < 16384 * t + 3295 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3295) (49152 * t + 9886) (by omega),
    s_val (49152 * t + 9886) (24576 * t + 4943) (by omega),
    s_val (24576 * t + 4943) (73728 * t + 14830) (by omega),
    s_val (73728 * t + 14830) (36864 * t + 7415) (by omega),
    s_val (36864 * t + 7415) (110592 * t + 22246) (by omega),
    s_val (110592 * t + 22246) (55296 * t + 11123) (by omega),
    s_val (55296 * t + 11123) (165888 * t + 33370) (by omega),
    s_val (165888 * t + 33370) (82944 * t + 16685) (by omega),
    s_val (82944 * t + 16685) (248832 * t + 50056) (by omega),
    s_val (248832 * t + 50056) (124416 * t + 25028) (by omega),
    s_val (124416 * t + 25028) (62208 * t + 12514) (by omega),
    s_val (62208 * t + 12514) (31104 * t + 6257) (by omega),
    s_val (31104 * t + 6257) (93312 * t + 18772) (by omega),
    s_val (93312 * t + 18772) (46656 * t + 9386) (by omega),
    s_val (46656 * t + 9386) (23328 * t + 4693) (by omega),
    s_val (23328 * t + 4693) (69984 * t + 14080) (by omega),
    s_val (69984 * t + 14080) (34992 * t + 7040) (by omega),
    s_val (34992 * t + 7040) (17496 * t + 3520) (by omega),
    s_val (17496 * t + 3520) (8748 * t + 1760) (by omega)]
  omega

lemma desc_4559 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4559) < 16384 * t + 4559 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4559) (49152 * t + 13678) (by omega),
    s_val (49152 * t + 13678) (24576 * t + 6839) (by omega),
    s_val (24576 * t + 6839) (73728 * t + 20518) (by omega),
    s_val (73728 * t + 20518) (36864 * t + 10259) (by omega),
    s_val (36864 * t + 10259) (110592 * t + 30778) (by omega),
    s_val (110592 * t + 30778) (55296 * t + 15389) (by omega),
    s_val (55296 * t + 15389) (165888 * t + 46168) (by omega),
    s_val (165888 * t + 46168) (82944 * t + 23084) (by omega),
    s_val (82944 * t + 23084) (41472 * t + 11542) (by omega),
    s_val (41472 * t + 11542) (20736 * t + 5771) (by omega),
    s_val (20736 * t + 5771) (62208 * t + 17314) (by omega),
    s_val (62208 * t + 17314) (31104 * t + 8657) (by omega),
    s_val (31104 * t + 8657) (93312 * t + 25972) (by omega),
    s_val (93312 * t + 25972) (46656 * t + 12986) (by omega),
    s_val (46656 * t + 12986) (23328 * t + 6493) (by omega),
    s_val (23328 * t + 6493) (69984 * t + 19480) (by omega),
    s_val (69984 * t + 19480) (34992 * t + 9740) (by omega),
    s_val (34992 * t + 9740) (17496 * t + 4870) (by omega),
    s_val (17496 * t + 4870) (8748 * t + 2435) (by omega)]
  omega

lemma desc_5023 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5023) < 16384 * t + 5023 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5023) (49152 * t + 15070) (by omega),
    s_val (49152 * t + 15070) (24576 * t + 7535) (by omega),
    s_val (24576 * t + 7535) (73728 * t + 22606) (by omega),
    s_val (73728 * t + 22606) (36864 * t + 11303) (by omega),
    s_val (36864 * t + 11303) (110592 * t + 33910) (by omega),
    s_val (110592 * t + 33910) (55296 * t + 16955) (by omega),
    s_val (55296 * t + 16955) (165888 * t + 50866) (by omega),
    s_val (165888 * t + 50866) (82944 * t + 25433) (by omega),
    s_val (82944 * t + 25433) (248832 * t + 76300) (by omega),
    s_val (248832 * t + 76300) (124416 * t + 38150) (by omega),
    s_val (124416 * t + 38150) (62208 * t + 19075) (by omega),
    s_val (62208 * t + 19075) (186624 * t + 57226) (by omega),
    s_val (186624 * t + 57226) (93312 * t + 28613) (by omega),
    s_val (93312 * t + 28613) (279936 * t + 85840) (by omega),
    s_val (279936 * t + 85840) (139968 * t + 42920) (by omega),
    s_val (139968 * t + 42920) (69984 * t + 21460) (by omega),
    s_val (69984 * t + 21460) (34992 * t + 10730) (by omega),
    s_val (34992 * t + 10730) (17496 * t + 5365) (by omega),
    s_val (17496 * t + 5365) (52488 * t + 16096) (by omega),
    s_val (52488 * t + 16096) (26244 * t + 8048) (by omega),
    s_val (26244 * t + 8048) (13122 * t + 4024) (by omega)]
  omega

lemma desc_5031 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5031) < 16384 * t + 5031 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5031) (49152 * t + 15094) (by omega),
    s_val (49152 * t + 15094) (24576 * t + 7547) (by omega),
    s_val (24576 * t + 7547) (73728 * t + 22642) (by omega),
    s_val (73728 * t + 22642) (36864 * t + 11321) (by omega),
    s_val (36864 * t + 11321) (110592 * t + 33964) (by omega),
    s_val (110592 * t + 33964) (55296 * t + 16982) (by omega),
    s_val (55296 * t + 16982) (27648 * t + 8491) (by omega),
    s_val (27648 * t + 8491) (82944 * t + 25474) (by omega),
    s_val (82944 * t + 25474) (41472 * t + 12737) (by omega),
    s_val (41472 * t + 12737) (124416 * t + 38212) (by omega),
    s_val (124416 * t + 38212) (62208 * t + 19106) (by omega),
    s_val (62208 * t + 19106) (31104 * t + 9553) (by omega),
    s_val (31104 * t + 9553) (93312 * t + 28660) (by omega),
    s_val (93312 * t + 28660) (46656 * t + 14330) (by omega),
    s_val (46656 * t + 14330) (23328 * t + 7165) (by omega),
    s_val (23328 * t + 7165) (69984 * t + 21496) (by omega),
    s_val (69984 * t + 21496) (34992 * t + 10748) (by omega),
    s_val (34992 * t + 10748) (17496 * t + 5374) (by omega),
    s_val (17496 * t + 5374) (8748 * t + 2687) (by omega)]
  omega

lemma desc_5327 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5327) < 16384 * t + 5327 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5327) (49152 * t + 15982) (by omega),
    s_val (49152 * t + 15982) (24576 * t + 7991) (by omega),
    s_val (24576 * t + 7991) (73728 * t + 23974) (by omega),
    s_val (73728 * t + 23974) (36864 * t + 11987) (by omega),
    s_val (36864 * t + 11987) (110592 * t + 35962) (by omega),
    s_val (110592 * t + 35962) (55296 * t + 17981) (by omega),
    s_val (55296 * t + 17981) (165888 * t + 53944) (by omega),
    s_val (165888 * t + 53944) (82944 * t + 26972) (by omega),
    s_val (82944 * t + 26972) (41472 * t + 13486) (by omega),
    s_val (41472 * t + 13486) (20736 * t + 6743) (by omega),
    s_val (20736 * t + 6743) (62208 * t + 20230) (by omega),
    s_val (62208 * t + 20230) (31104 * t + 10115) (by omega),
    s_val (31104 * t + 10115) (93312 * t + 30346) (by omega),
    s_val (93312 * t + 30346) (46656 * t + 15173) (by omega),
    s_val (46656 * t + 15173) (139968 * t + 45520) (by omega),
    s_val (139968 * t + 45520) (69984 * t + 22760) (by omega),
    s_val (69984 * t + 22760) (34992 * t + 11380) (by omega),
    s_val (34992 * t + 11380) (17496 * t + 5690) (by omega),
    s_val (17496 * t + 5690) (8748 * t + 2845) (by omega)]
  omega

lemma desc_5787 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5787) < 16384 * t + 5787 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5787) (49152 * t + 17362) (by omega),
    s_val (49152 * t + 17362) (24576 * t + 8681) (by omega),
    s_val (24576 * t + 8681) (73728 * t + 26044) (by omega),
    s_val (73728 * t + 26044) (36864 * t + 13022) (by omega),
    s_val (36864 * t + 13022) (18432 * t + 6511) (by omega),
    s_val (18432 * t + 6511) (55296 * t + 19534) (by omega),
    s_val (55296 * t + 19534) (27648 * t + 9767) (by omega),
    s_val (27648 * t + 9767) (82944 * t + 29302) (by omega),
    s_val (82944 * t + 29302) (41472 * t + 14651) (by omega),
    s_val (41472 * t + 14651) (124416 * t + 43954) (by omega),
    s_val (124416 * t + 43954) (62208 * t + 21977) (by omega),
    s_val (62208 * t + 21977) (186624 * t + 65932) (by omega),
    s_val (186624 * t + 65932) (93312 * t + 32966) (by omega),
    s_val (93312 * t + 32966) (46656 * t + 16483) (by omega),
    s_val (46656 * t + 16483) (139968 * t + 49450) (by omega),
    s_val (139968 * t + 49450) (69984 * t + 24725) (by omega),
    s_val (69984 * t + 24725) (209952 * t + 74176) (by omega),
    s_val (209952 * t + 74176) (104976 * t + 37088) (by omega),
    s_val (104976 * t + 37088) (52488 * t + 18544) (by omega),
    s_val (52488 * t + 18544) (26244 * t + 9272) (by omega),
    s_val (26244 * t + 9272) (13122 * t + 4636) (by omega)]
  omega

lemma desc_5799 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5799) < 16384 * t + 5799 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5799) (49152 * t + 17398) (by omega),
    s_val (49152 * t + 17398) (24576 * t + 8699) (by omega),
    s_val (24576 * t + 8699) (73728 * t + 26098) (by omega),
    s_val (73728 * t + 26098) (36864 * t + 13049) (by omega),
    s_val (36864 * t + 13049) (110592 * t + 39148) (by omega),
    s_val (110592 * t + 39148) (55296 * t + 19574) (by omega),
    s_val (55296 * t + 19574) (27648 * t + 9787) (by omega),
    s_val (27648 * t + 9787) (82944 * t + 29362) (by omega),
    s_val (82944 * t + 29362) (41472 * t + 14681) (by omega),
    s_val (41472 * t + 14681) (124416 * t + 44044) (by omega),
    s_val (124416 * t + 44044) (62208 * t + 22022) (by omega),
    s_val (62208 * t + 22022) (31104 * t + 11011) (by omega),
    s_val (31104 * t + 11011) (93312 * t + 33034) (by omega),
    s_val (93312 * t + 33034) (46656 * t + 16517) (by omega),
    s_val (46656 * t + 16517) (139968 * t + 49552) (by omega),
    s_val (139968 * t + 49552) (69984 * t + 24776) (by omega),
    s_val (69984 * t + 24776) (34992 * t + 12388) (by omega),
    s_val (34992 * t + 12388) (17496 * t + 6194) (by omega),
    s_val (17496 * t + 6194) (8748 * t + 3097) (by omega)]
  omega

lemma desc_6047 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 6047) < 16384 * t + 6047 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6047) (49152 * t + 18142) (by omega),
    s_val (49152 * t + 18142) (24576 * t + 9071) (by omega),
    s_val (24576 * t + 9071) (73728 * t + 27214) (by omega),
    s_val (73728 * t + 27214) (36864 * t + 13607) (by omega),
    s_val (36864 * t + 13607) (110592 * t + 40822) (by omega),
    s_val (110592 * t + 40822) (55296 * t + 20411) (by omega),
    s_val (55296 * t + 20411) (165888 * t + 61234) (by omega),
    s_val (165888 * t + 61234) (82944 * t + 30617) (by omega),
    s_val (82944 * t + 30617) (248832 * t + 91852) (by omega),
    s_val (248832 * t + 91852) (124416 * t + 45926) (by omega),
    s_val (124416 * t + 45926) (62208 * t + 22963) (by omega),
    s_val (62208 * t + 22963) (186624 * t + 68890) (by omega),
    s_val (186624 * t + 68890) (93312 * t + 34445) (by omega),
    s_val (93312 * t + 34445) (279936 * t + 103336) (by omega),
    s_val (279936 * t + 103336) (139968 * t + 51668) (by omega),
    s_val (139968 * t + 51668) (69984 * t + 25834) (by omega),
    s_val (69984 * t + 25834) (34992 * t + 12917) (by omega),
    s_val (34992 * t + 12917) (104976 * t + 38752) (by omega),
    s_val (104976 * t + 38752) (52488 * t + 19376) (by omega),
    s_val (52488 * t + 19376) (26244 * t + 9688) (by omega),
    s_val (26244 * t + 9688) (13122 * t + 4844) (by omega)]
  omega

lemma desc_6335 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 6335) < 16384 * t + 6335 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6335) (49152 * t + 19006) (by omega),
    s_val (49152 * t + 19006) (24576 * t + 9503) (by omega),
    s_val (24576 * t + 9503) (73728 * t + 28510) (by omega),
    s_val (73728 * t + 28510) (36864 * t + 14255) (by omega),
    s_val (36864 * t + 14255) (110592 * t + 42766) (by omega),
    s_val (110592 * t + 42766) (55296 * t + 21383) (by omega),
    s_val (55296 * t + 21383) (165888 * t + 64150) (by omega),
    s_val (165888 * t + 64150) (82944 * t + 32075) (by omega),
    s_val (82944 * t + 32075) (248832 * t + 96226) (by omega),
    s_val (248832 * t + 96226) (124416 * t + 48113) (by omega),
    s_val (124416 * t + 48113) (373248 * t + 144340) (by omega),
    s_val (373248 * t + 144340) (186624 * t + 72170) (by omega),
    s_val (186624 * t + 72170) (93312 * t + 36085) (by omega),
    s_val (93312 * t + 36085) (279936 * t + 108256) (by omega),
    s_val (279936 * t + 108256) (139968 * t + 54128) (by omega),
    s_val (139968 * t + 54128) (69984 * t + 27064) (by omega),
    s_val (69984 * t + 27064) (34992 * t + 13532) (by omega),
    s_val (34992 * t + 13532) (17496 * t + 6766) (by omega),
    s_val (17496 * t + 6766) (8748 * t + 3383) (by omega)]
  omega

lemma desc_6559 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 6559) < 16384 * t + 6559 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6559) (49152 * t + 19678) (by omega),
    s_val (49152 * t + 19678) (24576 * t + 9839) (by omega),
    s_val (24576 * t + 9839) (73728 * t + 29518) (by omega),
    s_val (73728 * t + 29518) (36864 * t + 14759) (by omega),
    s_val (36864 * t + 14759) (110592 * t + 44278) (by omega),
    s_val (110592 * t + 44278) (55296 * t + 22139) (by omega),
    s_val (55296 * t + 22139) (165888 * t + 66418) (by omega),
    s_val (165888 * t + 66418) (82944 * t + 33209) (by omega),
    s_val (82944 * t + 33209) (248832 * t + 99628) (by omega),
    s_val (248832 * t + 99628) (124416 * t + 49814) (by omega),
    s_val (124416 * t + 49814) (62208 * t + 24907) (by omega),
    s_val (62208 * t + 24907) (186624 * t + 74722) (by omega),
    s_val (186624 * t + 74722) (93312 * t + 37361) (by omega),
    s_val (93312 * t + 37361) (279936 * t + 112084) (by omega),
    s_val (279936 * t + 112084) (139968 * t + 56042) (by omega),
    s_val (139968 * t + 56042) (69984 * t + 28021) (by omega),
    s_val (69984 * t + 28021) (209952 * t + 84064) (by omega),
    s_val (209952 * t + 84064) (104976 * t + 42032) (by omega),
    s_val (104976 * t + 42032) (52488 * t + 21016) (by omega),
    s_val (52488 * t + 21016) (26244 * t + 10508) (by omega),
    s_val (26244 * t + 10508) (13122 * t + 5254) (by omega)]
  omega

lemma desc_6607 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 6607) < 16384 * t + 6607 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6607) (49152 * t + 19822) (by omega),
    s_val (49152 * t + 19822) (24576 * t + 9911) (by omega),
    s_val (24576 * t + 9911) (73728 * t + 29734) (by omega),
    s_val (73728 * t + 29734) (36864 * t + 14867) (by omega),
    s_val (36864 * t + 14867) (110592 * t + 44602) (by omega),
    s_val (110592 * t + 44602) (55296 * t + 22301) (by omega),
    s_val (55296 * t + 22301) (165888 * t + 66904) (by omega),
    s_val (165888 * t + 66904) (82944 * t + 33452) (by omega),
    s_val (82944 * t + 33452) (41472 * t + 16726) (by omega),
    s_val (41472 * t + 16726) (20736 * t + 8363) (by omega),
    s_val (20736 * t + 8363) (62208 * t + 25090) (by omega),
    s_val (62208 * t + 25090) (31104 * t + 12545) (by omega),
    s_val (31104 * t + 12545) (93312 * t + 37636) (by omega),
    s_val (93312 * t + 37636) (46656 * t + 18818) (by omega),
    s_val (46656 * t + 18818) (23328 * t + 9409) (by omega),
    s_val (23328 * t + 9409) (69984 * t + 28228) (by omega),
    s_val (69984 * t + 28228) (34992 * t + 14114) (by omega),
    s_val (34992 * t + 14114) (17496 * t + 7057) (by omega),
    s_val (17496 * t + 7057) (52488 * t + 21172) (by omega),
    s_val (52488 * t + 21172) (26244 * t + 10586) (by omega),
    s_val (26244 * t + 10586) (13122 * t + 5293) (by omega)]
  omega

lemma desc_6815 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 6815) < 16384 * t + 6815 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6815) (49152 * t + 20446) (by omega),
    s_val (49152 * t + 20446) (24576 * t + 10223) (by omega),
    s_val (24576 * t + 10223) (73728 * t + 30670) (by omega),
    s_val (73728 * t + 30670) (36864 * t + 15335) (by omega),
    s_val (36864 * t + 15335) (110592 * t + 46006) (by omega),
    s_val (110592 * t + 46006) (55296 * t + 23003) (by omega),
    s_val (55296 * t + 23003) (165888 * t + 69010) (by omega),
    s_val (165888 * t + 69010) (82944 * t + 34505) (by omega),
    s_val (82944 * t + 34505) (248832 * t + 103516) (by omega),
    s_val (248832 * t + 103516) (124416 * t + 51758) (by omega),
    s_val (124416 * t + 51758) (62208 * t + 25879) (by omega),
    s_val (62208 * t + 25879) (186624 * t + 77638) (by omega),
    s_val (186624 * t + 77638) (93312 * t + 38819) (by omega),
    s_val (93312 * t + 38819) (279936 * t + 116458) (by omega),
    s_val (279936 * t + 116458) (139968 * t + 58229) (by omega),
    s_val (139968 * t + 58229) (419904 * t + 174688) (by omega),
    s_val (419904 * t + 174688) (209952 * t + 87344) (by omega),
    s_val (209952 * t + 87344) (104976 * t + 43672) (by omega),
    s_val (104976 * t + 43672) (52488 * t + 21836) (by omega),
    s_val (52488 * t + 21836) (26244 * t + 10918) (by omega),
    s_val (26244 * t + 10918) (13122 * t + 5459) (by omega)]
  omega

lemma desc_7071 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7071) < 16384 * t + 7071 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7071) (49152 * t + 21214) (by omega),
    s_val (49152 * t + 21214) (24576 * t + 10607) (by omega),
    s_val (24576 * t + 10607) (73728 * t + 31822) (by omega),
    s_val (73728 * t + 31822) (36864 * t + 15911) (by omega),
    s_val (36864 * t + 15911) (110592 * t + 47734) (by omega),
    s_val (110592 * t + 47734) (55296 * t + 23867) (by omega),
    s_val (55296 * t + 23867) (165888 * t + 71602) (by omega),
    s_val (165888 * t + 71602) (82944 * t + 35801) (by omega),
    s_val (82944 * t + 35801) (248832 * t + 107404) (by omega),
    s_val (248832 * t + 107404) (124416 * t + 53702) (by omega),
    s_val (124416 * t + 53702) (62208 * t + 26851) (by omega),
    s_val (62208 * t + 26851) (186624 * t + 80554) (by omega),
    s_val (186624 * t + 80554) (93312 * t + 40277) (by omega),
    s_val (93312 * t + 40277) (279936 * t + 120832) (by omega),
    s_val (279936 * t + 120832) (139968 * t + 60416) (by omega),
    s_val (139968 * t + 60416) (69984 * t + 30208) (by omega),
    s_val (69984 * t + 30208) (34992 * t + 15104) (by omega),
    s_val (34992 * t + 15104) (17496 * t + 7552) (by omega),
    s_val (17496 * t + 7552) (8748 * t + 3776) (by omega)]
  omega

lemma desc_7079 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7079) < 16384 * t + 7079 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7079) (49152 * t + 21238) (by omega),
    s_val (49152 * t + 21238) (24576 * t + 10619) (by omega),
    s_val (24576 * t + 10619) (73728 * t + 31858) (by omega),
    s_val (73728 * t + 31858) (36864 * t + 15929) (by omega),
    s_val (36864 * t + 15929) (110592 * t + 47788) (by omega),
    s_val (110592 * t + 47788) (55296 * t + 23894) (by omega),
    s_val (55296 * t + 23894) (27648 * t + 11947) (by omega),
    s_val (27648 * t + 11947) (82944 * t + 35842) (by omega),
    s_val (82944 * t + 35842) (41472 * t + 17921) (by omega),
    s_val (41472 * t + 17921) (124416 * t + 53764) (by omega),
    s_val (124416 * t + 53764) (62208 * t + 26882) (by omega),
    s_val (62208 * t + 26882) (31104 * t + 13441) (by omega),
    s_val (31104 * t + 13441) (93312 * t + 40324) (by omega),
    s_val (93312 * t + 40324) (46656 * t + 20162) (by omega),
    s_val (46656 * t + 20162) (23328 * t + 10081) (by omega),
    s_val (23328 * t + 10081) (69984 * t + 30244) (by omega),
    s_val (69984 * t + 30244) (34992 * t + 15122) (by omega),
    s_val (34992 * t + 15122) (17496 * t + 7561) (by omega),
    s_val (17496 * t + 7561) (52488 * t + 22684) (by omega),
    s_val (52488 * t + 22684) (26244 * t + 11342) (by omega),
    s_val (26244 * t + 11342) (13122 * t + 5671) (by omega)]
  omega

lemma desc_7375 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7375) < 16384 * t + 7375 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7375) (49152 * t + 22126) (by omega),
    s_val (49152 * t + 22126) (24576 * t + 11063) (by omega),
    s_val (24576 * t + 11063) (73728 * t + 33190) (by omega),
    s_val (73728 * t + 33190) (36864 * t + 16595) (by omega),
    s_val (36864 * t + 16595) (110592 * t + 49786) (by omega),
    s_val (110592 * t + 49786) (55296 * t + 24893) (by omega),
    s_val (55296 * t + 24893) (165888 * t + 74680) (by omega),
    s_val (165888 * t + 74680) (82944 * t + 37340) (by omega),
    s_val (82944 * t + 37340) (41472 * t + 18670) (by omega),
    s_val (41472 * t + 18670) (20736 * t + 9335) (by omega),
    s_val (20736 * t + 9335) (62208 * t + 28006) (by omega),
    s_val (62208 * t + 28006) (31104 * t + 14003) (by omega),
    s_val (31104 * t + 14003) (93312 * t + 42010) (by omega),
    s_val (93312 * t + 42010) (46656 * t + 21005) (by omega),
    s_val (46656 * t + 21005) (139968 * t + 63016) (by omega),
    s_val (139968 * t + 63016) (69984 * t + 31508) (by omega),
    s_val (69984 * t + 31508) (34992 * t + 15754) (by omega),
    s_val (34992 * t + 15754) (17496 * t + 7877) (by omega),
    s_val (17496 * t + 7877) (52488 * t + 23632) (by omega),
    s_val (52488 * t + 23632) (26244 * t + 11816) (by omega),
    s_val (26244 * t + 11816) (13122 * t + 5908) (by omega)]
  omega

lemma desc_7391 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7391) < 16384 * t + 7391 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7391) (49152 * t + 22174) (by omega),
    s_val (49152 * t + 22174) (24576 * t + 11087) (by omega),
    s_val (24576 * t + 11087) (73728 * t + 33262) (by omega),
    s_val (73728 * t + 33262) (36864 * t + 16631) (by omega),
    s_val (36864 * t + 16631) (110592 * t + 49894) (by omega),
    s_val (110592 * t + 49894) (55296 * t + 24947) (by omega),
    s_val (55296 * t + 24947) (165888 * t + 74842) (by omega),
    s_val (165888 * t + 74842) (82944 * t + 37421) (by omega),
    s_val (82944 * t + 37421) (248832 * t + 112264) (by omega),
    s_val (248832 * t + 112264) (124416 * t + 56132) (by omega),
    s_val (124416 * t + 56132) (62208 * t + 28066) (by omega),
    s_val (62208 * t + 28066) (31104 * t + 14033) (by omega),
    s_val (31104 * t + 14033) (93312 * t + 42100) (by omega),
    s_val (93312 * t + 42100) (46656 * t + 21050) (by omega),
    s_val (46656 * t + 21050) (23328 * t + 10525) (by omega),
    s_val (23328 * t + 10525) (69984 * t + 31576) (by omega),
    s_val (69984 * t + 31576) (34992 * t + 15788) (by omega),
    s_val (34992 * t + 15788) (17496 * t + 7894) (by omega),
    s_val (17496 * t + 7894) (8748 * t + 3947) (by omega)]
  omega

lemma desc_7631 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7631) < 16384 * t + 7631 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7631) (49152 * t + 22894) (by omega),
    s_val (49152 * t + 22894) (24576 * t + 11447) (by omega),
    s_val (24576 * t + 11447) (73728 * t + 34342) (by omega),
    s_val (73728 * t + 34342) (36864 * t + 17171) (by omega),
    s_val (36864 * t + 17171) (110592 * t + 51514) (by omega),
    s_val (110592 * t + 51514) (55296 * t + 25757) (by omega),
    s_val (55296 * t + 25757) (165888 * t + 77272) (by omega),
    s_val (165888 * t + 77272) (82944 * t + 38636) (by omega),
    s_val (82944 * t + 38636) (41472 * t + 19318) (by omega),
    s_val (41472 * t + 19318) (20736 * t + 9659) (by omega),
    s_val (20736 * t + 9659) (62208 * t + 28978) (by omega),
    s_val (62208 * t + 28978) (31104 * t + 14489) (by omega),
    s_val (31104 * t + 14489) (93312 * t + 43468) (by omega),
    s_val (93312 * t + 43468) (46656 * t + 21734) (by omega),
    s_val (46656 * t + 21734) (23328 * t + 10867) (by omega),
    s_val (23328 * t + 10867) (69984 * t + 32602) (by omega),
    s_val (69984 * t + 32602) (34992 * t + 16301) (by omega),
    s_val (34992 * t + 16301) (104976 * t + 48904) (by omega),
    s_val (104976 * t + 48904) (52488 * t + 24452) (by omega),
    s_val (52488 * t + 24452) (26244 * t + 12226) (by omega),
    s_val (26244 * t + 12226) (13122 * t + 6113) (by omega)]
  omega

lemma desc_7847 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7847) < 16384 * t + 7847 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7847) (49152 * t + 23542) (by omega),
    s_val (49152 * t + 23542) (24576 * t + 11771) (by omega),
    s_val (24576 * t + 11771) (73728 * t + 35314) (by omega),
    s_val (73728 * t + 35314) (36864 * t + 17657) (by omega),
    s_val (36864 * t + 17657) (110592 * t + 52972) (by omega),
    s_val (110592 * t + 52972) (55296 * t + 26486) (by omega),
    s_val (55296 * t + 26486) (27648 * t + 13243) (by omega),
    s_val (27648 * t + 13243) (82944 * t + 39730) (by omega),
    s_val (82944 * t + 39730) (41472 * t + 19865) (by omega),
    s_val (41472 * t + 19865) (124416 * t + 59596) (by omega),
    s_val (124416 * t + 59596) (62208 * t + 29798) (by omega),
    s_val (62208 * t + 29798) (31104 * t + 14899) (by omega),
    s_val (31104 * t + 14899) (93312 * t + 44698) (by omega),
    s_val (93312 * t + 44698) (46656 * t + 22349) (by omega),
    s_val (46656 * t + 22349) (139968 * t + 67048) (by omega),
    s_val (139968 * t + 67048) (69984 * t + 33524) (by omega),
    s_val (69984 * t + 33524) (34992 * t + 16762) (by omega),
    s_val (34992 * t + 16762) (17496 * t + 8381) (by omega),
    s_val (17496 * t + 8381) (52488 * t + 25144) (by omega),
    s_val (52488 * t + 25144) (26244 * t + 12572) (by omega),
    s_val (26244 * t + 12572) (13122 * t + 6286) (by omega)]
  omega

lemma desc_8103 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 8103) < 16384 * t + 8103 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8103) (49152 * t + 24310) (by omega),
    s_val (49152 * t + 24310) (24576 * t + 12155) (by omega),
    s_val (24576 * t + 12155) (73728 * t + 36466) (by omega),
    s_val (73728 * t + 36466) (36864 * t + 18233) (by omega),
    s_val (36864 * t + 18233) (110592 * t + 54700) (by omega),
    s_val (110592 * t + 54700) (55296 * t + 27350) (by omega),
    s_val (55296 * t + 27350) (27648 * t + 13675) (by omega),
    s_val (27648 * t + 13675) (82944 * t + 41026) (by omega),
    s_val (82944 * t + 41026) (41472 * t + 20513) (by omega),
    s_val (41472 * t + 20513) (124416 * t + 61540) (by omega),
    s_val (124416 * t + 61540) (62208 * t + 30770) (by omega),
    s_val (62208 * t + 30770) (31104 * t + 15385) (by omega),
    s_val (31104 * t + 15385) (93312 * t + 46156) (by omega),
    s_val (93312 * t + 46156) (46656 * t + 23078) (by omega),
    s_val (46656 * t + 23078) (23328 * t + 11539) (by omega),
    s_val (23328 * t + 11539) (69984 * t + 34618) (by omega),
    s_val (69984 * t + 34618) (34992 * t + 17309) (by omega),
    s_val (34992 * t + 17309) (104976 * t + 51928) (by omega),
    s_val (104976 * t + 51928) (52488 * t + 25964) (by omega),
    s_val (52488 * t + 25964) (26244 * t + 12982) (by omega),
    s_val (26244 * t + 12982) (13122 * t + 6491) (by omega)]
  omega

lemma desc_8383 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 8383) < 16384 * t + 8383 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8383) (49152 * t + 25150) (by omega),
    s_val (49152 * t + 25150) (24576 * t + 12575) (by omega),
    s_val (24576 * t + 12575) (73728 * t + 37726) (by omega),
    s_val (73728 * t + 37726) (36864 * t + 18863) (by omega),
    s_val (36864 * t + 18863) (110592 * t + 56590) (by omega),
    s_val (110592 * t + 56590) (55296 * t + 28295) (by omega),
    s_val (55296 * t + 28295) (165888 * t + 84886) (by omega),
    s_val (165888 * t + 84886) (82944 * t + 42443) (by omega),
    s_val (82944 * t + 42443) (248832 * t + 127330) (by omega),
    s_val (248832 * t + 127330) (124416 * t + 63665) (by omega),
    s_val (124416 * t + 63665) (373248 * t + 190996) (by omega),
    s_val (373248 * t + 190996) (186624 * t + 95498) (by omega),
    s_val (186624 * t + 95498) (93312 * t + 47749) (by omega),
    s_val (93312 * t + 47749) (279936 * t + 143248) (by omega),
    s_val (279936 * t + 143248) (139968 * t + 71624) (by omega),
    s_val (139968 * t + 71624) (69984 * t + 35812) (by omega),
    s_val (69984 * t + 35812) (34992 * t + 17906) (by omega),
    s_val (34992 * t + 17906) (17496 * t + 8953) (by omega),
    s_val (17496 * t + 8953) (52488 * t + 26860) (by omega),
    s_val (52488 * t + 26860) (26244 * t + 13430) (by omega),
    s_val (26244 * t + 13430) (13122 * t + 6715) (by omega)]
  omega

lemma desc_8399 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 8399) < 16384 * t + 8399 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8399) (49152 * t + 25198) (by omega),
    s_val (49152 * t + 25198) (24576 * t + 12599) (by omega),
    s_val (24576 * t + 12599) (73728 * t + 37798) (by omega),
    s_val (73728 * t + 37798) (36864 * t + 18899) (by omega),
    s_val (36864 * t + 18899) (110592 * t + 56698) (by omega),
    s_val (110592 * t + 56698) (55296 * t + 28349) (by omega),
    s_val (55296 * t + 28349) (165888 * t + 85048) (by omega),
    s_val (165888 * t + 85048) (82944 * t + 42524) (by omega),
    s_val (82944 * t + 42524) (41472 * t + 21262) (by omega),
    s_val (41472 * t + 21262) (20736 * t + 10631) (by omega),
    s_val (20736 * t + 10631) (62208 * t + 31894) (by omega),
    s_val (62208 * t + 31894) (31104 * t + 15947) (by omega),
    s_val (31104 * t + 15947) (93312 * t + 47842) (by omega),
    s_val (93312 * t + 47842) (46656 * t + 23921) (by omega),
    s_val (46656 * t + 23921) (139968 * t + 71764) (by omega),
    s_val (139968 * t + 71764) (69984 * t + 35882) (by omega),
    s_val (69984 * t + 35882) (34992 * t + 17941) (by omega),
    s_val (34992 * t + 17941) (104976 * t + 53824) (by omega),
    s_val (104976 * t + 53824) (52488 * t + 26912) (by omega),
    s_val (52488 * t + 26912) (26244 * t + 13456) (by omega),
    s_val (26244 * t + 13456) (13122 * t + 6728) (by omega)]
  omega

lemma desc_8655 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 8655) < 16384 * t + 8655 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8655) (49152 * t + 25966) (by omega),
    s_val (49152 * t + 25966) (24576 * t + 12983) (by omega),
    s_val (24576 * t + 12983) (73728 * t + 38950) (by omega),
    s_val (73728 * t + 38950) (36864 * t + 19475) (by omega),
    s_val (36864 * t + 19475) (110592 * t + 58426) (by omega),
    s_val (110592 * t + 58426) (55296 * t + 29213) (by omega),
    s_val (55296 * t + 29213) (165888 * t + 87640) (by omega),
    s_val (165888 * t + 87640) (82944 * t + 43820) (by omega),
    s_val (82944 * t + 43820) (41472 * t + 21910) (by omega),
    s_val (41472 * t + 21910) (20736 * t + 10955) (by omega),
    s_val (20736 * t + 10955) (62208 * t + 32866) (by omega),
    s_val (62208 * t + 32866) (31104 * t + 16433) (by omega),
    s_val (31104 * t + 16433) (93312 * t + 49300) (by omega),
    s_val (93312 * t + 49300) (46656 * t + 24650) (by omega),
    s_val (46656 * t + 24650) (23328 * t + 12325) (by omega),
    s_val (23328 * t + 12325) (69984 * t + 36976) (by omega),
    s_val (69984 * t + 36976) (34992 * t + 18488) (by omega),
    s_val (34992 * t + 18488) (17496 * t + 9244) (by omega),
    s_val (17496 * t + 9244) (8748 * t + 4622) (by omega)]
  omega

lemma desc_8871 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 8871) < 16384 * t + 8871 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8871) (49152 * t + 26614) (by omega),
    s_val (49152 * t + 26614) (24576 * t + 13307) (by omega),
    s_val (24576 * t + 13307) (73728 * t + 39922) (by omega),
    s_val (73728 * t + 39922) (36864 * t + 19961) (by omega),
    s_val (36864 * t + 19961) (110592 * t + 59884) (by omega),
    s_val (110592 * t + 59884) (55296 * t + 29942) (by omega),
    s_val (55296 * t + 29942) (27648 * t + 14971) (by omega),
    s_val (27648 * t + 14971) (82944 * t + 44914) (by omega),
    s_val (82944 * t + 44914) (41472 * t + 22457) (by omega),
    s_val (41472 * t + 22457) (124416 * t + 67372) (by omega),
    s_val (124416 * t + 67372) (62208 * t + 33686) (by omega),
    s_val (62208 * t + 33686) (31104 * t + 16843) (by omega),
    s_val (31104 * t + 16843) (93312 * t + 50530) (by omega),
    s_val (93312 * t + 50530) (46656 * t + 25265) (by omega),
    s_val (46656 * t + 25265) (139968 * t + 75796) (by omega),
    s_val (139968 * t + 75796) (69984 * t + 37898) (by omega),
    s_val (69984 * t + 37898) (34992 * t + 18949) (by omega),
    s_val (34992 * t + 18949) (104976 * t + 56848) (by omega),
    s_val (104976 * t + 56848) (52488 * t + 28424) (by omega),
    s_val (52488 * t + 28424) (26244 * t + 14212) (by omega),
    s_val (26244 * t + 14212) (13122 * t + 7106) (by omega)]
  omega

lemma desc_8911 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 8911) < 16384 * t + 8911 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8911) (49152 * t + 26734) (by omega),
    s_val (49152 * t + 26734) (24576 * t + 13367) (by omega),
    s_val (24576 * t + 13367) (73728 * t + 40102) (by omega),
    s_val (73728 * t + 40102) (36864 * t + 20051) (by omega),
    s_val (36864 * t + 20051) (110592 * t + 60154) (by omega),
    s_val (110592 * t + 60154) (55296 * t + 30077) (by omega),
    s_val (55296 * t + 30077) (165888 * t + 90232) (by omega),
    s_val (165888 * t + 90232) (82944 * t + 45116) (by omega),
    s_val (82944 * t + 45116) (41472 * t + 22558) (by omega),
    s_val (41472 * t + 22558) (20736 * t + 11279) (by omega),
    s_val (20736 * t + 11279) (62208 * t + 33838) (by omega),
    s_val (62208 * t + 33838) (31104 * t + 16919) (by omega),
    s_val (31104 * t + 16919) (93312 * t + 50758) (by omega),
    s_val (93312 * t + 50758) (46656 * t + 25379) (by omega),
    s_val (46656 * t + 25379) (139968 * t + 76138) (by omega),
    s_val (139968 * t + 76138) (69984 * t + 38069) (by omega),
    s_val (69984 * t + 38069) (209952 * t + 114208) (by omega),
    s_val (209952 * t + 114208) (104976 * t + 57104) (by omega),
    s_val (104976 * t + 57104) (52488 * t + 28552) (by omega),
    s_val (52488 * t + 28552) (26244 * t + 14276) (by omega),
    s_val (26244 * t + 14276) (13122 * t + 7138) (by omega)]
  omega

lemma desc_9127 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 9127) < 16384 * t + 9127 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9127) (49152 * t + 27382) (by omega),
    s_val (49152 * t + 27382) (24576 * t + 13691) (by omega),
    s_val (24576 * t + 13691) (73728 * t + 41074) (by omega),
    s_val (73728 * t + 41074) (36864 * t + 20537) (by omega),
    s_val (36864 * t + 20537) (110592 * t + 61612) (by omega),
    s_val (110592 * t + 61612) (55296 * t + 30806) (by omega),
    s_val (55296 * t + 30806) (27648 * t + 15403) (by omega),
    s_val (27648 * t + 15403) (82944 * t + 46210) (by omega),
    s_val (82944 * t + 46210) (41472 * t + 23105) (by omega),
    s_val (41472 * t + 23105) (124416 * t + 69316) (by omega),
    s_val (124416 * t + 69316) (62208 * t + 34658) (by omega),
    s_val (62208 * t + 34658) (31104 * t + 17329) (by omega),
    s_val (31104 * t + 17329) (93312 * t + 51988) (by omega),
    s_val (93312 * t + 51988) (46656 * t + 25994) (by omega),
    s_val (46656 * t + 25994) (23328 * t + 12997) (by omega),
    s_val (23328 * t + 12997) (69984 * t + 38992) (by omega),
    s_val (69984 * t + 38992) (34992 * t + 19496) (by omega),
    s_val (34992 * t + 19496) (17496 * t + 9748) (by omega),
    s_val (17496 * t + 9748) (8748 * t + 4874) (by omega)]
  omega

lemma desc_9383 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 9383) < 16384 * t + 9383 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9383) (49152 * t + 28150) (by omega),
    s_val (49152 * t + 28150) (24576 * t + 14075) (by omega),
    s_val (24576 * t + 14075) (73728 * t + 42226) (by omega),
    s_val (73728 * t + 42226) (36864 * t + 21113) (by omega),
    s_val (36864 * t + 21113) (110592 * t + 63340) (by omega),
    s_val (110592 * t + 63340) (55296 * t + 31670) (by omega),
    s_val (55296 * t + 31670) (27648 * t + 15835) (by omega),
    s_val (27648 * t + 15835) (82944 * t + 47506) (by omega),
    s_val (82944 * t + 47506) (41472 * t + 23753) (by omega),
    s_val (41472 * t + 23753) (124416 * t + 71260) (by omega),
    s_val (124416 * t + 71260) (62208 * t + 35630) (by omega),
    s_val (62208 * t + 35630) (31104 * t + 17815) (by omega),
    s_val (31104 * t + 17815) (93312 * t + 53446) (by omega),
    s_val (93312 * t + 53446) (46656 * t + 26723) (by omega),
    s_val (46656 * t + 26723) (139968 * t + 80170) (by omega),
    s_val (139968 * t + 80170) (69984 * t + 40085) (by omega),
    s_val (69984 * t + 40085) (209952 * t + 120256) (by omega),
    s_val (209952 * t + 120256) (104976 * t + 60128) (by omega),
    s_val (104976 * t + 60128) (52488 * t + 30064) (by omega),
    s_val (52488 * t + 30064) (26244 * t + 15032) (by omega),
    s_val (26244 * t + 15032) (13122 * t + 7516) (by omega)]
  omega

lemma desc_9407 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 9407) < 16384 * t + 9407 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9407) (49152 * t + 28222) (by omega),
    s_val (49152 * t + 28222) (24576 * t + 14111) (by omega),
    s_val (24576 * t + 14111) (73728 * t + 42334) (by omega),
    s_val (73728 * t + 42334) (36864 * t + 21167) (by omega),
    s_val (36864 * t + 21167) (110592 * t + 63502) (by omega),
    s_val (110592 * t + 63502) (55296 * t + 31751) (by omega),
    s_val (55296 * t + 31751) (165888 * t + 95254) (by omega),
    s_val (165888 * t + 95254) (82944 * t + 47627) (by omega),
    s_val (82944 * t + 47627) (248832 * t + 142882) (by omega),
    s_val (248832 * t + 142882) (124416 * t + 71441) (by omega),
    s_val (124416 * t + 71441) (373248 * t + 214324) (by omega),
    s_val (373248 * t + 214324) (186624 * t + 107162) (by omega),
    s_val (186624 * t + 107162) (93312 * t + 53581) (by omega),
    s_val (93312 * t + 53581) (279936 * t + 160744) (by omega),
    s_val (279936 * t + 160744) (139968 * t + 80372) (by omega),
    s_val (139968 * t + 80372) (69984 * t + 40186) (by omega),
    s_val (69984 * t + 40186) (34992 * t + 20093) (by omega),
    s_val (34992 * t + 20093) (104976 * t + 60280) (by omega),
    s_val (104976 * t + 60280) (52488 * t + 30140) (by omega),
    s_val (52488 * t + 30140) (26244 * t + 15070) (by omega),
    s_val (26244 * t + 15070) (13122 * t + 7535) (by omega)]
  omega

lemma desc_9423 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 9423) < 16384 * t + 9423 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9423) (49152 * t + 28270) (by omega),
    s_val (49152 * t + 28270) (24576 * t + 14135) (by omega),
    s_val (24576 * t + 14135) (73728 * t + 42406) (by omega),
    s_val (73728 * t + 42406) (36864 * t + 21203) (by omega),
    s_val (36864 * t + 21203) (110592 * t + 63610) (by omega),
    s_val (110592 * t + 63610) (55296 * t + 31805) (by omega),
    s_val (55296 * t + 31805) (165888 * t + 95416) (by omega),
    s_val (165888 * t + 95416) (82944 * t + 47708) (by omega),
    s_val (82944 * t + 47708) (41472 * t + 23854) (by omega),
    s_val (41472 * t + 23854) (20736 * t + 11927) (by omega),
    s_val (20736 * t + 11927) (62208 * t + 35782) (by omega),
    s_val (62208 * t + 35782) (31104 * t + 17891) (by omega),
    s_val (31104 * t + 17891) (93312 * t + 53674) (by omega),
    s_val (93312 * t + 53674) (46656 * t + 26837) (by omega),
    s_val (46656 * t + 26837) (139968 * t + 80512) (by omega),
    s_val (139968 * t + 80512) (69984 * t + 40256) (by omega),
    s_val (69984 * t + 40256) (34992 * t + 20128) (by omega),
    s_val (34992 * t + 20128) (17496 * t + 10064) (by omega),
    s_val (17496 * t + 10064) (8748 * t + 5032) (by omega)]
  omega

lemma desc_9439 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 9439) < 16384 * t + 9439 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9439) (49152 * t + 28318) (by omega),
    s_val (49152 * t + 28318) (24576 * t + 14159) (by omega),
    s_val (24576 * t + 14159) (73728 * t + 42478) (by omega),
    s_val (73728 * t + 42478) (36864 * t + 21239) (by omega),
    s_val (36864 * t + 21239) (110592 * t + 63718) (by omega),
    s_val (110592 * t + 63718) (55296 * t + 31859) (by omega),
    s_val (55296 * t + 31859) (165888 * t + 95578) (by omega),
    s_val (165888 * t + 95578) (82944 * t + 47789) (by omega),
    s_val (82944 * t + 47789) (248832 * t + 143368) (by omega),
    s_val (248832 * t + 143368) (124416 * t + 71684) (by omega),
    s_val (124416 * t + 71684) (62208 * t + 35842) (by omega),
    s_val (62208 * t + 35842) (31104 * t + 17921) (by omega),
    s_val (31104 * t + 17921) (93312 * t + 53764) (by omega),
    s_val (93312 * t + 53764) (46656 * t + 26882) (by omega),
    s_val (46656 * t + 26882) (23328 * t + 13441) (by omega),
    s_val (23328 * t + 13441) (69984 * t + 40324) (by omega),
    s_val (69984 * t + 40324) (34992 * t + 20162) (by omega),
    s_val (34992 * t + 20162) (17496 * t + 10081) (by omega),
    s_val (17496 * t + 10081) (52488 * t + 30244) (by omega),
    s_val (52488 * t + 30244) (26244 * t + 15122) (by omega),
    s_val (26244 * t + 15122) (13122 * t + 7561) (by omega)]
  omega

lemma desc_9895 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 9895) < 16384 * t + 9895 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9895) (49152 * t + 29686) (by omega),
    s_val (49152 * t + 29686) (24576 * t + 14843) (by omega),
    s_val (24576 * t + 14843) (73728 * t + 44530) (by omega),
    s_val (73728 * t + 44530) (36864 * t + 22265) (by omega),
    s_val (36864 * t + 22265) (110592 * t + 66796) (by omega),
    s_val (110592 * t + 66796) (55296 * t + 33398) (by omega),
    s_val (55296 * t + 33398) (27648 * t + 16699) (by omega),
    s_val (27648 * t + 16699) (82944 * t + 50098) (by omega),
    s_val (82944 * t + 50098) (41472 * t + 25049) (by omega),
    s_val (41472 * t + 25049) (124416 * t + 75148) (by omega),
    s_val (124416 * t + 75148) (62208 * t + 37574) (by omega),
    s_val (62208 * t + 37574) (31104 * t + 18787) (by omega),
    s_val (31104 * t + 18787) (93312 * t + 56362) (by omega),
    s_val (93312 * t + 56362) (46656 * t + 28181) (by omega),
    s_val (46656 * t + 28181) (139968 * t + 84544) (by omega),
    s_val (139968 * t + 84544) (69984 * t + 42272) (by omega),
    s_val (69984 * t + 42272) (34992 * t + 21136) (by omega),
    s_val (34992 * t + 21136) (17496 * t + 10568) (by omega),
    s_val (17496 * t + 10568) (8748 * t + 5284) (by omega)]
  omega

lemma desc_9919 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 9919) < 16384 * t + 9919 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9919) (49152 * t + 29758) (by omega),
    s_val (49152 * t + 29758) (24576 * t + 14879) (by omega),
    s_val (24576 * t + 14879) (73728 * t + 44638) (by omega),
    s_val (73728 * t + 44638) (36864 * t + 22319) (by omega),
    s_val (36864 * t + 22319) (110592 * t + 66958) (by omega),
    s_val (110592 * t + 66958) (55296 * t + 33479) (by omega),
    s_val (55296 * t + 33479) (165888 * t + 100438) (by omega),
    s_val (165888 * t + 100438) (82944 * t + 50219) (by omega),
    s_val (82944 * t + 50219) (248832 * t + 150658) (by omega),
    s_val (248832 * t + 150658) (124416 * t + 75329) (by omega),
    s_val (124416 * t + 75329) (373248 * t + 225988) (by omega),
    s_val (373248 * t + 225988) (186624 * t + 112994) (by omega),
    s_val (186624 * t + 112994) (93312 * t + 56497) (by omega),
    s_val (93312 * t + 56497) (279936 * t + 169492) (by omega),
    s_val (279936 * t + 169492) (139968 * t + 84746) (by omega),
    s_val (139968 * t + 84746) (69984 * t + 42373) (by omega),
    s_val (69984 * t + 42373) (209952 * t + 127120) (by omega),
    s_val (209952 * t + 127120) (104976 * t + 63560) (by omega),
    s_val (104976 * t + 63560) (52488 * t + 31780) (by omega),
    s_val (52488 * t + 31780) (26244 * t + 15890) (by omega),
    s_val (26244 * t + 15890) (13122 * t + 7945) (by omega)]
  omega

lemma desc_10175 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 10175) < 16384 * t + 10175 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10175) (49152 * t + 30526) (by omega),
    s_val (49152 * t + 30526) (24576 * t + 15263) (by omega),
    s_val (24576 * t + 15263) (73728 * t + 45790) (by omega),
    s_val (73728 * t + 45790) (36864 * t + 22895) (by omega),
    s_val (36864 * t + 22895) (110592 * t + 68686) (by omega),
    s_val (110592 * t + 68686) (55296 * t + 34343) (by omega),
    s_val (55296 * t + 34343) (165888 * t + 103030) (by omega),
    s_val (165888 * t + 103030) (82944 * t + 51515) (by omega),
    s_val (82944 * t + 51515) (248832 * t + 154546) (by omega),
    s_val (248832 * t + 154546) (124416 * t + 77273) (by omega),
    s_val (124416 * t + 77273) (373248 * t + 231820) (by omega),
    s_val (373248 * t + 231820) (186624 * t + 115910) (by omega),
    s_val (186624 * t + 115910) (93312 * t + 57955) (by omega),
    s_val (93312 * t + 57955) (279936 * t + 173866) (by omega),
    s_val (279936 * t + 173866) (139968 * t + 86933) (by omega),
    s_val (139968 * t + 86933) (419904 * t + 260800) (by omega),
    s_val (419904 * t + 260800) (209952 * t + 130400) (by omega),
    s_val (209952 * t + 130400) (104976 * t + 65200) (by omega),
    s_val (104976 * t + 65200) (52488 * t + 32600) (by omega),
    s_val (52488 * t + 32600) (26244 * t + 16300) (by omega),
    s_val (26244 * t + 16300) (13122 * t + 8150) (by omega)]
  omega

lemma desc_10431 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 10431) < 16384 * t + 10431 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10431) (49152 * t + 31294) (by omega),
    s_val (49152 * t + 31294) (24576 * t + 15647) (by omega),
    s_val (24576 * t + 15647) (73728 * t + 46942) (by omega),
    s_val (73728 * t + 46942) (36864 * t + 23471) (by omega),
    s_val (36864 * t + 23471) (110592 * t + 70414) (by omega),
    s_val (110592 * t + 70414) (55296 * t + 35207) (by omega),
    s_val (55296 * t + 35207) (165888 * t + 105622) (by omega),
    s_val (165888 * t + 105622) (82944 * t + 52811) (by omega),
    s_val (82944 * t + 52811) (248832 * t + 158434) (by omega),
    s_val (248832 * t + 158434) (124416 * t + 79217) (by omega),
    s_val (124416 * t + 79217) (373248 * t + 237652) (by omega),
    s_val (373248 * t + 237652) (186624 * t + 118826) (by omega),
    s_val (186624 * t + 118826) (93312 * t + 59413) (by omega),
    s_val (93312 * t + 59413) (279936 * t + 178240) (by omega),
    s_val (279936 * t + 178240) (139968 * t + 89120) (by omega),
    s_val (139968 * t + 89120) (69984 * t + 44560) (by omega),
    s_val (69984 * t + 44560) (34992 * t + 22280) (by omega),
    s_val (34992 * t + 22280) (17496 * t + 11140) (by omega),
    s_val (17496 * t + 11140) (8748 * t + 5570) (by omega)]
  omega

lemma desc_10463 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 10463) < 16384 * t + 10463 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10463) (49152 * t + 31390) (by omega),
    s_val (49152 * t + 31390) (24576 * t + 15695) (by omega),
    s_val (24576 * t + 15695) (73728 * t + 47086) (by omega),
    s_val (73728 * t + 47086) (36864 * t + 23543) (by omega),
    s_val (36864 * t + 23543) (110592 * t + 70630) (by omega),
    s_val (110592 * t + 70630) (55296 * t + 35315) (by omega),
    s_val (55296 * t + 35315) (165888 * t + 105946) (by omega),
    s_val (165888 * t + 105946) (82944 * t + 52973) (by omega),
    s_val (82944 * t + 52973) (248832 * t + 158920) (by omega),
    s_val (248832 * t + 158920) (124416 * t + 79460) (by omega),
    s_val (124416 * t + 79460) (62208 * t + 39730) (by omega),
    s_val (62208 * t + 39730) (31104 * t + 19865) (by omega),
    s_val (31104 * t + 19865) (93312 * t + 59596) (by omega),
    s_val (93312 * t + 59596) (46656 * t + 29798) (by omega),
    s_val (46656 * t + 29798) (23328 * t + 14899) (by omega),
    s_val (23328 * t + 14899) (69984 * t + 44698) (by omega),
    s_val (69984 * t + 44698) (34992 * t + 22349) (by omega),
    s_val (34992 * t + 22349) (104976 * t + 67048) (by omega),
    s_val (104976 * t + 67048) (52488 * t + 33524) (by omega),
    s_val (52488 * t + 33524) (26244 * t + 16762) (by omega),
    s_val (26244 * t + 16762) (13122 * t + 8381) (by omega)]
  omega

lemma desc_11167 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 11167) < 16384 * t + 11167 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11167) (49152 * t + 33502) (by omega),
    s_val (49152 * t + 33502) (24576 * t + 16751) (by omega),
    s_val (24576 * t + 16751) (73728 * t + 50254) (by omega),
    s_val (73728 * t + 50254) (36864 * t + 25127) (by omega),
    s_val (36864 * t + 25127) (110592 * t + 75382) (by omega),
    s_val (110592 * t + 75382) (55296 * t + 37691) (by omega),
    s_val (55296 * t + 37691) (165888 * t + 113074) (by omega),
    s_val (165888 * t + 113074) (82944 * t + 56537) (by omega),
    s_val (82944 * t + 56537) (248832 * t + 169612) (by omega),
    s_val (248832 * t + 169612) (124416 * t + 84806) (by omega),
    s_val (124416 * t + 84806) (62208 * t + 42403) (by omega),
    s_val (62208 * t + 42403) (186624 * t + 127210) (by omega),
    s_val (186624 * t + 127210) (93312 * t + 63605) (by omega),
    s_val (93312 * t + 63605) (279936 * t + 190816) (by omega),
    s_val (279936 * t + 190816) (139968 * t + 95408) (by omega),
    s_val (139968 * t + 95408) (69984 * t + 47704) (by omega),
    s_val (69984 * t + 47704) (34992 * t + 23852) (by omega),
    s_val (34992 * t + 23852) (17496 * t + 11926) (by omega),
    s_val (17496 * t + 11926) (8748 * t + 5963) (by omega)]
  omega

lemma desc_11487 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 11487) < 16384 * t + 11487 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11487) (49152 * t + 34462) (by omega),
    s_val (49152 * t + 34462) (24576 * t + 17231) (by omega),
    s_val (24576 * t + 17231) (73728 * t + 51694) (by omega),
    s_val (73728 * t + 51694) (36864 * t + 25847) (by omega),
    s_val (36864 * t + 25847) (110592 * t + 77542) (by omega),
    s_val (110592 * t + 77542) (55296 * t + 38771) (by omega),
    s_val (55296 * t + 38771) (165888 * t + 116314) (by omega),
    s_val (165888 * t + 116314) (82944 * t + 58157) (by omega),
    s_val (82944 * t + 58157) (248832 * t + 174472) (by omega),
    s_val (248832 * t + 174472) (124416 * t + 87236) (by omega),
    s_val (124416 * t + 87236) (62208 * t + 43618) (by omega),
    s_val (62208 * t + 43618) (31104 * t + 21809) (by omega),
    s_val (31104 * t + 21809) (93312 * t + 65428) (by omega),
    s_val (93312 * t + 65428) (46656 * t + 32714) (by omega),
    s_val (46656 * t + 32714) (23328 * t + 16357) (by omega),
    s_val (23328 * t + 16357) (69984 * t + 49072) (by omega),
    s_val (69984 * t + 49072) (34992 * t + 24536) (by omega),
    s_val (34992 * t + 24536) (17496 * t + 12268) (by omega),
    s_val (17496 * t + 12268) (8748 * t + 6134) (by omega)]
  omega

lemma desc_12751 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12751) < 16384 * t + 12751 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12751) (49152 * t + 38254) (by omega),
    s_val (49152 * t + 38254) (24576 * t + 19127) (by omega),
    s_val (24576 * t + 19127) (73728 * t + 57382) (by omega),
    s_val (73728 * t + 57382) (36864 * t + 28691) (by omega),
    s_val (36864 * t + 28691) (110592 * t + 86074) (by omega),
    s_val (110592 * t + 86074) (55296 * t + 43037) (by omega),
    s_val (55296 * t + 43037) (165888 * t + 129112) (by omega),
    s_val (165888 * t + 129112) (82944 * t + 64556) (by omega),
    s_val (82944 * t + 64556) (41472 * t + 32278) (by omega),
    s_val (41472 * t + 32278) (20736 * t + 16139) (by omega),
    s_val (20736 * t + 16139) (62208 * t + 48418) (by omega),
    s_val (62208 * t + 48418) (31104 * t + 24209) (by omega),
    s_val (31104 * t + 24209) (93312 * t + 72628) (by omega),
    s_val (93312 * t + 72628) (46656 * t + 36314) (by omega),
    s_val (46656 * t + 36314) (23328 * t + 18157) (by omega),
    s_val (23328 * t + 18157) (69984 * t + 54472) (by omega),
    s_val (69984 * t + 54472) (34992 * t + 27236) (by omega),
    s_val (34992 * t + 27236) (17496 * t + 13618) (by omega),
    s_val (17496 * t + 13618) (8748 * t + 6809) (by omega)]
  omega

lemma desc_13215 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13215) < 16384 * t + 13215 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13215) (49152 * t + 39646) (by omega),
    s_val (49152 * t + 39646) (24576 * t + 19823) (by omega),
    s_val (24576 * t + 19823) (73728 * t + 59470) (by omega),
    s_val (73728 * t + 59470) (36864 * t + 29735) (by omega),
    s_val (36864 * t + 29735) (110592 * t + 89206) (by omega),
    s_val (110592 * t + 89206) (55296 * t + 44603) (by omega),
    s_val (55296 * t + 44603) (165888 * t + 133810) (by omega),
    s_val (165888 * t + 133810) (82944 * t + 66905) (by omega),
    s_val (82944 * t + 66905) (248832 * t + 200716) (by omega),
    s_val (248832 * t + 200716) (124416 * t + 100358) (by omega),
    s_val (124416 * t + 100358) (62208 * t + 50179) (by omega),
    s_val (62208 * t + 50179) (186624 * t + 150538) (by omega),
    s_val (186624 * t + 150538) (93312 * t + 75269) (by omega),
    s_val (93312 * t + 75269) (279936 * t + 225808) (by omega),
    s_val (279936 * t + 225808) (139968 * t + 112904) (by omega),
    s_val (139968 * t + 112904) (69984 * t + 56452) (by omega),
    s_val (69984 * t + 56452) (34992 * t + 28226) (by omega),
    s_val (34992 * t + 28226) (17496 * t + 14113) (by omega),
    s_val (17496 * t + 14113) (52488 * t + 42340) (by omega),
    s_val (52488 * t + 42340) (26244 * t + 21170) (by omega),
    s_val (26244 * t + 21170) (13122 * t + 10585) (by omega)]
  omega

lemma desc_13223 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13223) < 16384 * t + 13223 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13223) (49152 * t + 39670) (by omega),
    s_val (49152 * t + 39670) (24576 * t + 19835) (by omega),
    s_val (24576 * t + 19835) (73728 * t + 59506) (by omega),
    s_val (73728 * t + 59506) (36864 * t + 29753) (by omega),
    s_val (36864 * t + 29753) (110592 * t + 89260) (by omega),
    s_val (110592 * t + 89260) (55296 * t + 44630) (by omega),
    s_val (55296 * t + 44630) (27648 * t + 22315) (by omega),
    s_val (27648 * t + 22315) (82944 * t + 66946) (by omega),
    s_val (82944 * t + 66946) (41472 * t + 33473) (by omega),
    s_val (41472 * t + 33473) (124416 * t + 100420) (by omega),
    s_val (124416 * t + 100420) (62208 * t + 50210) (by omega),
    s_val (62208 * t + 50210) (31104 * t + 25105) (by omega),
    s_val (31104 * t + 25105) (93312 * t + 75316) (by omega),
    s_val (93312 * t + 75316) (46656 * t + 37658) (by omega),
    s_val (46656 * t + 37658) (23328 * t + 18829) (by omega),
    s_val (23328 * t + 18829) (69984 * t + 56488) (by omega),
    s_val (69984 * t + 56488) (34992 * t + 28244) (by omega),
    s_val (34992 * t + 28244) (17496 * t + 14122) (by omega),
    s_val (17496 * t + 14122) (8748 * t + 7061) (by omega)]
  omega

lemma desc_13519 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13519) < 16384 * t + 13519 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13519) (49152 * t + 40558) (by omega),
    s_val (49152 * t + 40558) (24576 * t + 20279) (by omega),
    s_val (24576 * t + 20279) (73728 * t + 60838) (by omega),
    s_val (73728 * t + 60838) (36864 * t + 30419) (by omega),
    s_val (36864 * t + 30419) (110592 * t + 91258) (by omega),
    s_val (110592 * t + 91258) (55296 * t + 45629) (by omega),
    s_val (55296 * t + 45629) (165888 * t + 136888) (by omega),
    s_val (165888 * t + 136888) (82944 * t + 68444) (by omega),
    s_val (82944 * t + 68444) (41472 * t + 34222) (by omega),
    s_val (41472 * t + 34222) (20736 * t + 17111) (by omega),
    s_val (20736 * t + 17111) (62208 * t + 51334) (by omega),
    s_val (62208 * t + 51334) (31104 * t + 25667) (by omega),
    s_val (31104 * t + 25667) (93312 * t + 77002) (by omega),
    s_val (93312 * t + 77002) (46656 * t + 38501) (by omega),
    s_val (46656 * t + 38501) (139968 * t + 115504) (by omega),
    s_val (139968 * t + 115504) (69984 * t + 57752) (by omega),
    s_val (69984 * t + 57752) (34992 * t + 28876) (by omega),
    s_val (34992 * t + 28876) (17496 * t + 14438) (by omega),
    s_val (17496 * t + 14438) (8748 * t + 7219) (by omega)]
  omega

lemma desc_13979 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13979) < 16384 * t + 13979 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13979) (49152 * t + 41938) (by omega),
    s_val (49152 * t + 41938) (24576 * t + 20969) (by omega),
    s_val (24576 * t + 20969) (73728 * t + 62908) (by omega),
    s_val (73728 * t + 62908) (36864 * t + 31454) (by omega),
    s_val (36864 * t + 31454) (18432 * t + 15727) (by omega),
    s_val (18432 * t + 15727) (55296 * t + 47182) (by omega),
    s_val (55296 * t + 47182) (27648 * t + 23591) (by omega),
    s_val (27648 * t + 23591) (82944 * t + 70774) (by omega),
    s_val (82944 * t + 70774) (41472 * t + 35387) (by omega),
    s_val (41472 * t + 35387) (124416 * t + 106162) (by omega),
    s_val (124416 * t + 106162) (62208 * t + 53081) (by omega),
    s_val (62208 * t + 53081) (186624 * t + 159244) (by omega),
    s_val (186624 * t + 159244) (93312 * t + 79622) (by omega),
    s_val (93312 * t + 79622) (46656 * t + 39811) (by omega),
    s_val (46656 * t + 39811) (139968 * t + 119434) (by omega),
    s_val (139968 * t + 119434) (69984 * t + 59717) (by omega),
    s_val (69984 * t + 59717) (209952 * t + 179152) (by omega),
    s_val (209952 * t + 179152) (104976 * t + 89576) (by omega),
    s_val (104976 * t + 89576) (52488 * t + 44788) (by omega),
    s_val (52488 * t + 44788) (26244 * t + 22394) (by omega),
    s_val (26244 * t + 22394) (13122 * t + 11197) (by omega)]
  omega

lemma desc_13991 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13991) < 16384 * t + 13991 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13991) (49152 * t + 41974) (by omega),
    s_val (49152 * t + 41974) (24576 * t + 20987) (by omega),
    s_val (24576 * t + 20987) (73728 * t + 62962) (by omega),
    s_val (73728 * t + 62962) (36864 * t + 31481) (by omega),
    s_val (36864 * t + 31481) (110592 * t + 94444) (by omega),
    s_val (110592 * t + 94444) (55296 * t + 47222) (by omega),
    s_val (55296 * t + 47222) (27648 * t + 23611) (by omega),
    s_val (27648 * t + 23611) (82944 * t + 70834) (by omega),
    s_val (82944 * t + 70834) (41472 * t + 35417) (by omega),
    s_val (41472 * t + 35417) (124416 * t + 106252) (by omega),
    s_val (124416 * t + 106252) (62208 * t + 53126) (by omega),
    s_val (62208 * t + 53126) (31104 * t + 26563) (by omega),
    s_val (31104 * t + 26563) (93312 * t + 79690) (by omega),
    s_val (93312 * t + 79690) (46656 * t + 39845) (by omega),
    s_val (46656 * t + 39845) (139968 * t + 119536) (by omega),
    s_val (139968 * t + 119536) (69984 * t + 59768) (by omega),
    s_val (69984 * t + 59768) (34992 * t + 29884) (by omega),
    s_val (34992 * t + 29884) (17496 * t + 14942) (by omega),
    s_val (17496 * t + 14942) (8748 * t + 7471) (by omega)]
  omega

lemma desc_14239 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 14239) < 16384 * t + 14239 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14239) (49152 * t + 42718) (by omega),
    s_val (49152 * t + 42718) (24576 * t + 21359) (by omega),
    s_val (24576 * t + 21359) (73728 * t + 64078) (by omega),
    s_val (73728 * t + 64078) (36864 * t + 32039) (by omega),
    s_val (36864 * t + 32039) (110592 * t + 96118) (by omega),
    s_val (110592 * t + 96118) (55296 * t + 48059) (by omega),
    s_val (55296 * t + 48059) (165888 * t + 144178) (by omega),
    s_val (165888 * t + 144178) (82944 * t + 72089) (by omega),
    s_val (82944 * t + 72089) (248832 * t + 216268) (by omega),
    s_val (248832 * t + 216268) (124416 * t + 108134) (by omega),
    s_val (124416 * t + 108134) (62208 * t + 54067) (by omega),
    s_val (62208 * t + 54067) (186624 * t + 162202) (by omega),
    s_val (186624 * t + 162202) (93312 * t + 81101) (by omega),
    s_val (93312 * t + 81101) (279936 * t + 243304) (by omega),
    s_val (279936 * t + 243304) (139968 * t + 121652) (by omega),
    s_val (139968 * t + 121652) (69984 * t + 60826) (by omega),
    s_val (69984 * t + 60826) (34992 * t + 30413) (by omega),
    s_val (34992 * t + 30413) (104976 * t + 91240) (by omega),
    s_val (104976 * t + 91240) (52488 * t + 45620) (by omega),
    s_val (52488 * t + 45620) (26244 * t + 22810) (by omega),
    s_val (26244 * t + 22810) (13122 * t + 11405) (by omega)]
  omega

lemma desc_14527 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 14527) < 16384 * t + 14527 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14527) (49152 * t + 43582) (by omega),
    s_val (49152 * t + 43582) (24576 * t + 21791) (by omega),
    s_val (24576 * t + 21791) (73728 * t + 65374) (by omega),
    s_val (73728 * t + 65374) (36864 * t + 32687) (by omega),
    s_val (36864 * t + 32687) (110592 * t + 98062) (by omega),
    s_val (110592 * t + 98062) (55296 * t + 49031) (by omega),
    s_val (55296 * t + 49031) (165888 * t + 147094) (by omega),
    s_val (165888 * t + 147094) (82944 * t + 73547) (by omega),
    s_val (82944 * t + 73547) (248832 * t + 220642) (by omega),
    s_val (248832 * t + 220642) (124416 * t + 110321) (by omega),
    s_val (124416 * t + 110321) (373248 * t + 330964) (by omega),
    s_val (373248 * t + 330964) (186624 * t + 165482) (by omega),
    s_val (186624 * t + 165482) (93312 * t + 82741) (by omega),
    s_val (93312 * t + 82741) (279936 * t + 248224) (by omega),
    s_val (279936 * t + 248224) (139968 * t + 124112) (by omega),
    s_val (139968 * t + 124112) (69984 * t + 62056) (by omega),
    s_val (69984 * t + 62056) (34992 * t + 31028) (by omega),
    s_val (34992 * t + 31028) (17496 * t + 15514) (by omega),
    s_val (17496 * t + 15514) (8748 * t + 7757) (by omega)]
  omega

lemma desc_14751 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 14751) < 16384 * t + 14751 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14751) (49152 * t + 44254) (by omega),
    s_val (49152 * t + 44254) (24576 * t + 22127) (by omega),
    s_val (24576 * t + 22127) (73728 * t + 66382) (by omega),
    s_val (73728 * t + 66382) (36864 * t + 33191) (by omega),
    s_val (36864 * t + 33191) (110592 * t + 99574) (by omega),
    s_val (110592 * t + 99574) (55296 * t + 49787) (by omega),
    s_val (55296 * t + 49787) (165888 * t + 149362) (by omega),
    s_val (165888 * t + 149362) (82944 * t + 74681) (by omega),
    s_val (82944 * t + 74681) (248832 * t + 224044) (by omega),
    s_val (248832 * t + 224044) (124416 * t + 112022) (by omega),
    s_val (124416 * t + 112022) (62208 * t + 56011) (by omega),
    s_val (62208 * t + 56011) (186624 * t + 168034) (by omega),
    s_val (186624 * t + 168034) (93312 * t + 84017) (by omega),
    s_val (93312 * t + 84017) (279936 * t + 252052) (by omega),
    s_val (279936 * t + 252052) (139968 * t + 126026) (by omega),
    s_val (139968 * t + 126026) (69984 * t + 63013) (by omega),
    s_val (69984 * t + 63013) (209952 * t + 189040) (by omega),
    s_val (209952 * t + 189040) (104976 * t + 94520) (by omega),
    s_val (104976 * t + 94520) (52488 * t + 47260) (by omega),
    s_val (52488 * t + 47260) (26244 * t + 23630) (by omega),
    s_val (26244 * t + 23630) (13122 * t + 11815) (by omega)]
  omega

lemma desc_14799 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 14799) < 16384 * t + 14799 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14799) (49152 * t + 44398) (by omega),
    s_val (49152 * t + 44398) (24576 * t + 22199) (by omega),
    s_val (24576 * t + 22199) (73728 * t + 66598) (by omega),
    s_val (73728 * t + 66598) (36864 * t + 33299) (by omega),
    s_val (36864 * t + 33299) (110592 * t + 99898) (by omega),
    s_val (110592 * t + 99898) (55296 * t + 49949) (by omega),
    s_val (55296 * t + 49949) (165888 * t + 149848) (by omega),
    s_val (165888 * t + 149848) (82944 * t + 74924) (by omega),
    s_val (82944 * t + 74924) (41472 * t + 37462) (by omega),
    s_val (41472 * t + 37462) (20736 * t + 18731) (by omega),
    s_val (20736 * t + 18731) (62208 * t + 56194) (by omega),
    s_val (62208 * t + 56194) (31104 * t + 28097) (by omega),
    s_val (31104 * t + 28097) (93312 * t + 84292) (by omega),
    s_val (93312 * t + 84292) (46656 * t + 42146) (by omega),
    s_val (46656 * t + 42146) (23328 * t + 21073) (by omega),
    s_val (23328 * t + 21073) (69984 * t + 63220) (by omega),
    s_val (69984 * t + 63220) (34992 * t + 31610) (by omega),
    s_val (34992 * t + 31610) (17496 * t + 15805) (by omega),
    s_val (17496 * t + 15805) (52488 * t + 47416) (by omega),
    s_val (52488 * t + 47416) (26244 * t + 23708) (by omega),
    s_val (26244 * t + 23708) (13122 * t + 11854) (by omega)]
  omega

lemma desc_15007 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 15007) < 16384 * t + 15007 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15007) (49152 * t + 45022) (by omega),
    s_val (49152 * t + 45022) (24576 * t + 22511) (by omega),
    s_val (24576 * t + 22511) (73728 * t + 67534) (by omega),
    s_val (73728 * t + 67534) (36864 * t + 33767) (by omega),
    s_val (36864 * t + 33767) (110592 * t + 101302) (by omega),
    s_val (110592 * t + 101302) (55296 * t + 50651) (by omega),
    s_val (55296 * t + 50651) (165888 * t + 151954) (by omega),
    s_val (165888 * t + 151954) (82944 * t + 75977) (by omega),
    s_val (82944 * t + 75977) (248832 * t + 227932) (by omega),
    s_val (248832 * t + 227932) (124416 * t + 113966) (by omega),
    s_val (124416 * t + 113966) (62208 * t + 56983) (by omega),
    s_val (62208 * t + 56983) (186624 * t + 170950) (by omega),
    s_val (186624 * t + 170950) (93312 * t + 85475) (by omega),
    s_val (93312 * t + 85475) (279936 * t + 256426) (by omega),
    s_val (279936 * t + 256426) (139968 * t + 128213) (by omega),
    s_val (139968 * t + 128213) (419904 * t + 384640) (by omega),
    s_val (419904 * t + 384640) (209952 * t + 192320) (by omega),
    s_val (209952 * t + 192320) (104976 * t + 96160) (by omega),
    s_val (104976 * t + 96160) (52488 * t + 48080) (by omega),
    s_val (52488 * t + 48080) (26244 * t + 24040) (by omega),
    s_val (26244 * t + 24040) (13122 * t + 12020) (by omega)]
  omega

lemma desc_15263 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 15263) < 16384 * t + 15263 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15263) (49152 * t + 45790) (by omega),
    s_val (49152 * t + 45790) (24576 * t + 22895) (by omega),
    s_val (24576 * t + 22895) (73728 * t + 68686) (by omega),
    s_val (73728 * t + 68686) (36864 * t + 34343) (by omega),
    s_val (36864 * t + 34343) (110592 * t + 103030) (by omega),
    s_val (110592 * t + 103030) (55296 * t + 51515) (by omega),
    s_val (55296 * t + 51515) (165888 * t + 154546) (by omega),
    s_val (165888 * t + 154546) (82944 * t + 77273) (by omega),
    s_val (82944 * t + 77273) (248832 * t + 231820) (by omega),
    s_val (248832 * t + 231820) (124416 * t + 115910) (by omega),
    s_val (124416 * t + 115910) (62208 * t + 57955) (by omega),
    s_val (62208 * t + 57955) (186624 * t + 173866) (by omega),
    s_val (186624 * t + 173866) (93312 * t + 86933) (by omega),
    s_val (93312 * t + 86933) (279936 * t + 260800) (by omega),
    s_val (279936 * t + 260800) (139968 * t + 130400) (by omega),
    s_val (139968 * t + 130400) (69984 * t + 65200) (by omega),
    s_val (69984 * t + 65200) (34992 * t + 32600) (by omega),
    s_val (34992 * t + 32600) (17496 * t + 16300) (by omega),
    s_val (17496 * t + 16300) (8748 * t + 8150) (by omega)]
  omega

lemma desc_15271 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 15271) < 16384 * t + 15271 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15271) (49152 * t + 45814) (by omega),
    s_val (49152 * t + 45814) (24576 * t + 22907) (by omega),
    s_val (24576 * t + 22907) (73728 * t + 68722) (by omega),
    s_val (73728 * t + 68722) (36864 * t + 34361) (by omega),
    s_val (36864 * t + 34361) (110592 * t + 103084) (by omega),
    s_val (110592 * t + 103084) (55296 * t + 51542) (by omega),
    s_val (55296 * t + 51542) (27648 * t + 25771) (by omega),
    s_val (27648 * t + 25771) (82944 * t + 77314) (by omega),
    s_val (82944 * t + 77314) (41472 * t + 38657) (by omega),
    s_val (41472 * t + 38657) (124416 * t + 115972) (by omega),
    s_val (124416 * t + 115972) (62208 * t + 57986) (by omega),
    s_val (62208 * t + 57986) (31104 * t + 28993) (by omega),
    s_val (31104 * t + 28993) (93312 * t + 86980) (by omega),
    s_val (93312 * t + 86980) (46656 * t + 43490) (by omega),
    s_val (46656 * t + 43490) (23328 * t + 21745) (by omega),
    s_val (23328 * t + 21745) (69984 * t + 65236) (by omega),
    s_val (69984 * t + 65236) (34992 * t + 32618) (by omega),
    s_val (34992 * t + 32618) (17496 * t + 16309) (by omega),
    s_val (17496 * t + 16309) (52488 * t + 48928) (by omega),
    s_val (52488 * t + 48928) (26244 * t + 24464) (by omega),
    s_val (26244 * t + 24464) (13122 * t + 12232) (by omega)]
  omega

lemma desc_15567 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 15567) < 16384 * t + 15567 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15567) (49152 * t + 46702) (by omega),
    s_val (49152 * t + 46702) (24576 * t + 23351) (by omega),
    s_val (24576 * t + 23351) (73728 * t + 70054) (by omega),
    s_val (73728 * t + 70054) (36864 * t + 35027) (by omega),
    s_val (36864 * t + 35027) (110592 * t + 105082) (by omega),
    s_val (110592 * t + 105082) (55296 * t + 52541) (by omega),
    s_val (55296 * t + 52541) (165888 * t + 157624) (by omega),
    s_val (165888 * t + 157624) (82944 * t + 78812) (by omega),
    s_val (82944 * t + 78812) (41472 * t + 39406) (by omega),
    s_val (41472 * t + 39406) (20736 * t + 19703) (by omega),
    s_val (20736 * t + 19703) (62208 * t + 59110) (by omega),
    s_val (62208 * t + 59110) (31104 * t + 29555) (by omega),
    s_val (31104 * t + 29555) (93312 * t + 88666) (by omega),
    s_val (93312 * t + 88666) (46656 * t + 44333) (by omega),
    s_val (46656 * t + 44333) (139968 * t + 133000) (by omega),
    s_val (139968 * t + 133000) (69984 * t + 66500) (by omega),
    s_val (69984 * t + 66500) (34992 * t + 33250) (by omega),
    s_val (34992 * t + 33250) (17496 * t + 16625) (by omega),
    s_val (17496 * t + 16625) (52488 * t + 49876) (by omega),
    s_val (52488 * t + 49876) (26244 * t + 24938) (by omega),
    s_val (26244 * t + 24938) (13122 * t + 12469) (by omega)]
  omega

lemma desc_15583 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 15583) < 16384 * t + 15583 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15583) (49152 * t + 46750) (by omega),
    s_val (49152 * t + 46750) (24576 * t + 23375) (by omega),
    s_val (24576 * t + 23375) (73728 * t + 70126) (by omega),
    s_val (73728 * t + 70126) (36864 * t + 35063) (by omega),
    s_val (36864 * t + 35063) (110592 * t + 105190) (by omega),
    s_val (110592 * t + 105190) (55296 * t + 52595) (by omega),
    s_val (55296 * t + 52595) (165888 * t + 157786) (by omega),
    s_val (165888 * t + 157786) (82944 * t + 78893) (by omega),
    s_val (82944 * t + 78893) (248832 * t + 236680) (by omega),
    s_val (248832 * t + 236680) (124416 * t + 118340) (by omega),
    s_val (124416 * t + 118340) (62208 * t + 59170) (by omega),
    s_val (62208 * t + 59170) (31104 * t + 29585) (by omega),
    s_val (31104 * t + 29585) (93312 * t + 88756) (by omega),
    s_val (93312 * t + 88756) (46656 * t + 44378) (by omega),
    s_val (46656 * t + 44378) (23328 * t + 22189) (by omega),
    s_val (23328 * t + 22189) (69984 * t + 66568) (by omega),
    s_val (69984 * t + 66568) (34992 * t + 33284) (by omega),
    s_val (34992 * t + 33284) (17496 * t + 16642) (by omega),
    s_val (17496 * t + 16642) (8748 * t + 8321) (by omega)]
  omega

lemma desc_15823 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 15823) < 16384 * t + 15823 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15823) (49152 * t + 47470) (by omega),
    s_val (49152 * t + 47470) (24576 * t + 23735) (by omega),
    s_val (24576 * t + 23735) (73728 * t + 71206) (by omega),
    s_val (73728 * t + 71206) (36864 * t + 35603) (by omega),
    s_val (36864 * t + 35603) (110592 * t + 106810) (by omega),
    s_val (110592 * t + 106810) (55296 * t + 53405) (by omega),
    s_val (55296 * t + 53405) (165888 * t + 160216) (by omega),
    s_val (165888 * t + 160216) (82944 * t + 80108) (by omega),
    s_val (82944 * t + 80108) (41472 * t + 40054) (by omega),
    s_val (41472 * t + 40054) (20736 * t + 20027) (by omega),
    s_val (20736 * t + 20027) (62208 * t + 60082) (by omega),
    s_val (62208 * t + 60082) (31104 * t + 30041) (by omega),
    s_val (31104 * t + 30041) (93312 * t + 90124) (by omega),
    s_val (93312 * t + 90124) (46656 * t + 45062) (by omega),
    s_val (46656 * t + 45062) (23328 * t + 22531) (by omega),
    s_val (23328 * t + 22531) (69984 * t + 67594) (by omega),
    s_val (69984 * t + 67594) (34992 * t + 33797) (by omega),
    s_val (34992 * t + 33797) (104976 * t + 101392) (by omega),
    s_val (104976 * t + 101392) (52488 * t + 50696) (by omega),
    s_val (52488 * t + 50696) (26244 * t + 25348) (by omega),
    s_val (26244 * t + 25348) (13122 * t + 12674) (by omega)]
  omega

lemma desc_16039 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 16039) < 16384 * t + 16039 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 16039) (49152 * t + 48118) (by omega),
    s_val (49152 * t + 48118) (24576 * t + 24059) (by omega),
    s_val (24576 * t + 24059) (73728 * t + 72178) (by omega),
    s_val (73728 * t + 72178) (36864 * t + 36089) (by omega),
    s_val (36864 * t + 36089) (110592 * t + 108268) (by omega),
    s_val (110592 * t + 108268) (55296 * t + 54134) (by omega),
    s_val (55296 * t + 54134) (27648 * t + 27067) (by omega),
    s_val (27648 * t + 27067) (82944 * t + 81202) (by omega),
    s_val (82944 * t + 81202) (41472 * t + 40601) (by omega),
    s_val (41472 * t + 40601) (124416 * t + 121804) (by omega),
    s_val (124416 * t + 121804) (62208 * t + 60902) (by omega),
    s_val (62208 * t + 60902) (31104 * t + 30451) (by omega),
    s_val (31104 * t + 30451) (93312 * t + 91354) (by omega),
    s_val (93312 * t + 91354) (46656 * t + 45677) (by omega),
    s_val (46656 * t + 45677) (139968 * t + 137032) (by omega),
    s_val (139968 * t + 137032) (69984 * t + 68516) (by omega),
    s_val (69984 * t + 68516) (34992 * t + 34258) (by omega),
    s_val (34992 * t + 34258) (17496 * t + 17129) (by omega),
    s_val (17496 * t + 17129) (52488 * t + 51388) (by omega),
    s_val (52488 * t + 51388) (26244 * t + 25694) (by omega),
    s_val (26244 * t + 25694) (13122 * t + 12847) (by omega)]
  omega

lemma desc_16295 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 16295) < 16384 * t + 16295 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 16295) (49152 * t + 48886) (by omega),
    s_val (49152 * t + 48886) (24576 * t + 24443) (by omega),
    s_val (24576 * t + 24443) (73728 * t + 73330) (by omega),
    s_val (73728 * t + 73330) (36864 * t + 36665) (by omega),
    s_val (36864 * t + 36665) (110592 * t + 109996) (by omega),
    s_val (110592 * t + 109996) (55296 * t + 54998) (by omega),
    s_val (55296 * t + 54998) (27648 * t + 27499) (by omega),
    s_val (27648 * t + 27499) (82944 * t + 82498) (by omega),
    s_val (82944 * t + 82498) (41472 * t + 41249) (by omega),
    s_val (41472 * t + 41249) (124416 * t + 123748) (by omega),
    s_val (124416 * t + 123748) (62208 * t + 61874) (by omega),
    s_val (62208 * t + 61874) (31104 * t + 30937) (by omega),
    s_val (31104 * t + 30937) (93312 * t + 92812) (by omega),
    s_val (93312 * t + 92812) (46656 * t + 46406) (by omega),
    s_val (46656 * t + 46406) (23328 * t + 23203) (by omega),
    s_val (23328 * t + 23203) (69984 * t + 69610) (by omega),
    s_val (69984 * t + 69610) (34992 * t + 34805) (by omega),
    s_val (34992 * t + 34805) (104976 * t + 104416) (by omega),
    s_val (104976 * t + 104416) (52488 * t + 52208) (by omega),
    s_val (52488 * t + 52208) (26244 * t + 26104) (by omega),
    s_val (26244 * t + 26104) (13122 * t + 13052) (by omega)]
  omega

lemma part_667 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 667)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 667 ∨ r = 1691 ∨ r = 2715 ∨ r = 3739 ∨ r = 4763 ∨ r = 5787 ∨ r = 6811 ∨ r = 7835 ∨ r = 8859 ∨ r = 9883 ∨ r = 10907 ∨ r = 11931 ∨ r = 12955 ∨ r = 13979 ∨ r = 15003 ∨ r = 16027 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 667) % 16384 = 667 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1691) % 16384 = 1691 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2715) % 16384 = 2715 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3739) % 16384 = 3739 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4763) % 16384 = 4763 by omega]; decide)
  · exact desc_5787 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6811) % 16384 = 6811 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7835) % 16384 = 7835 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8859) % 16384 = 8859 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9883) % 16384 = 9883 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10907) % 16384 = 10907 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11931) % 16384 = 11931 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12955) % 16384 = 12955 by omega]; decide)
  · exact desc_13979 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15003) % 16384 = 15003 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16027) % 16384 = 16027 by omega]; decide)

lemma part_159 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 159)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 159 ∨ r = 1183 ∨ r = 2207 ∨ r = 3231 ∨ r = 4255 ∨ r = 5279 ∨ r = 6303 ∨ r = 7327 ∨ r = 8351 ∨ r = 9375 ∨ r = 10399 ∨ r = 11423 ∨ r = 12447 ∨ r = 13471 ∨ r = 14495 ∨ r = 15519 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 159) % 16384 = 159 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1183) % 16384 = 1183 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2207) % 16384 = 2207 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3231) % 16384 = 3231 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4255) % 16384 = 4255 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5279) % 16384 = 5279 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6303) % 16384 = 6303 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7327) % 16384 = 7327 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 8351) % 16384 = 8351 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9375) % 16384 = 9375 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10399) % 16384 = 10399 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11423) % 16384 = 11423 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 12447) % 16384 = 12447 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13471) % 16384 = 13471 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14495) % 16384 = 14495 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15519) % 16384 = 15519 by omega]; decide)

lemma part_415 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 415)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 415 ∨ r = 1439 ∨ r = 2463 ∨ r = 3487 ∨ r = 4511 ∨ r = 5535 ∨ r = 6559 ∨ r = 7583 ∨ r = 8607 ∨ r = 9631 ∨ r = 10655 ∨ r = 11679 ∨ r = 12703 ∨ r = 13727 ∨ r = 14751 ∨ r = 15775 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 415) % 16384 = 415 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1439) % 16384 = 1439 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2463) % 16384 = 2463 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3487) % 16384 = 3487 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4511) % 16384 = 4511 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5535) % 16384 = 5535 by omega]; decide)
  · exact desc_6559 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7583) % 16384 = 7583 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8607) % 16384 = 8607 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9631) % 16384 = 9631 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10655) % 16384 = 10655 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11679) % 16384 = 11679 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12703) % 16384 = 12703 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13727) % 16384 = 13727 by omega]; decide)
  · exact desc_14751 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15775) % 16384 = 15775 by omega]; decide)

lemma part_671 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 671)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 671 ∨ r = 1695 ∨ r = 2719 ∨ r = 3743 ∨ r = 4767 ∨ r = 5791 ∨ r = 6815 ∨ r = 7839 ∨ r = 8863 ∨ r = 9887 ∨ r = 10911 ∨ r = 11935 ∨ r = 12959 ∨ r = 13983 ∨ r = 15007 ∨ r = 16031 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 671) % 16384 = 671 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1695) % 16384 = 1695 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2719) % 16384 = 2719 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3743) % 16384 = 3743 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4767) % 16384 = 4767 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5791) % 16384 = 5791 by omega]; decide)
  · exact desc_6815 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7839) % 16384 = 7839 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8863) % 16384 = 8863 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9887) % 16384 = 9887 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10911) % 16384 = 10911 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11935) % 16384 = 11935 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12959) % 16384 = 12959 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13983) % 16384 = 13983 by omega]; decide)
  · exact desc_15007 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16031) % 16384 = 16031 by omega]; decide)

lemma part_927 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 927)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 927 ∨ r = 1951 ∨ r = 2975 ∨ r = 3999 ∨ r = 5023 ∨ r = 6047 ∨ r = 7071 ∨ r = 8095 ∨ r = 9119 ∨ r = 10143 ∨ r = 11167 ∨ r = 12191 ∨ r = 13215 ∨ r = 14239 ∨ r = 15263 ∨ r = 16287 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 927) % 16384 = 927 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1951) % 16384 = 1951 by omega]; decide)
  · exact desc_2975 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3999) % 16384 = 3999 by omega]; decide)
  · exact desc_5023 t
  · exact desc_6047 t
  · exact desc_7071 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 8095) % 16384 = 8095 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9119) % 16384 = 9119 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10143) % 16384 = 10143 by omega]; decide)
  · exact desc_11167 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 12191) % 16384 = 12191 by omega]; decide)
  · exact desc_13215 t
  · exact desc_14239 t
  · exact desc_15263 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16287) % 16384 = 16287 by omega]; decide)

lemma part_167 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 167)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 167 ∨ r = 1191 ∨ r = 2215 ∨ r = 3239 ∨ r = 4263 ∨ r = 5287 ∨ r = 6311 ∨ r = 7335 ∨ r = 8359 ∨ r = 9383 ∨ r = 10407 ∨ r = 11431 ∨ r = 12455 ∨ r = 13479 ∨ r = 14503 ∨ r = 15527 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 167) % 16384 = 167 by omega]; decide)
  · exact desc_1191 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2215) % 16384 = 2215 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3239) % 16384 = 3239 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4263) % 16384 = 4263 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5287) % 16384 = 5287 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6311) % 16384 = 6311 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7335) % 16384 = 7335 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8359) % 16384 = 8359 by omega]; decide)
  · exact desc_9383 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10407) % 16384 = 10407 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11431) % 16384 = 11431 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12455) % 16384 = 12455 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13479) % 16384 = 13479 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14503) % 16384 = 14503 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15527) % 16384 = 15527 by omega]; decide)

lemma part_679 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 679)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 679 ∨ r = 1703 ∨ r = 2727 ∨ r = 3751 ∨ r = 4775 ∨ r = 5799 ∨ r = 6823 ∨ r = 7847 ∨ r = 8871 ∨ r = 9895 ∨ r = 10919 ∨ r = 11943 ∨ r = 12967 ∨ r = 13991 ∨ r = 15015 ∨ r = 16039 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_679 t
  · exact desc_1703 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2727) % 16384 = 2727 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3751) % 16384 = 3751 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4775) % 16384 = 4775 by omega]; decide)
  · exact desc_5799 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6823) % 16384 = 6823 by omega]; decide)
  · exact desc_7847 t
  · exact desc_8871 t
  · exact desc_9895 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10919) % 16384 = 10919 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11943) % 16384 = 11943 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12967) % 16384 = 12967 by omega]; decide)
  · exact desc_13991 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15015) % 16384 = 15015 by omega]; decide)
  · exact desc_16039 t

lemma part_935 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 935)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 935 ∨ r = 1959 ∨ r = 2983 ∨ r = 4007 ∨ r = 5031 ∨ r = 6055 ∨ r = 7079 ∨ r = 8103 ∨ r = 9127 ∨ r = 10151 ∨ r = 11175 ∨ r = 12199 ∨ r = 13223 ∨ r = 14247 ∨ r = 15271 ∨ r = 16295 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_935 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1959) % 16384 = 1959 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2983) % 16384 = 2983 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 4007) % 16384 = 4007 by omega]; decide)
  · exact desc_5031 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6055) % 16384 = 6055 by omega]; decide)
  · exact desc_7079 t
  · exact desc_8103 t
  · exact desc_9127 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10151) % 16384 = 10151 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11175) % 16384 = 11175 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 12199) % 16384 = 12199 by omega]; decide)
  · exact desc_13223 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14247) % 16384 = 14247 by omega]; decide)
  · exact desc_15271 t
  · exact desc_16295 t

lemma part_191 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 191)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 191 ∨ r = 1215 ∨ r = 2239 ∨ r = 3263 ∨ r = 4287 ∨ r = 5311 ∨ r = 6335 ∨ r = 7359 ∨ r = 8383 ∨ r = 9407 ∨ r = 10431 ∨ r = 11455 ∨ r = 12479 ∨ r = 13503 ∨ r = 14527 ∨ r = 15551 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_191 t
  · exact desc_1215 t
  · exact desc_2239 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3263) % 16384 = 3263 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4287) % 16384 = 4287 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5311) % 16384 = 5311 by omega]; decide)
  · exact desc_6335 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7359) % 16384 = 7359 by omega]; decide)
  · exact desc_8383 t
  · exact desc_9407 t
  · exact desc_10431 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11455) % 16384 = 11455 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12479) % 16384 = 12479 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13503) % 16384 = 13503 by omega]; decide)
  · exact desc_14527 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15551) % 16384 = 15551 by omega]; decide)

lemma part_447 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 447)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 447 ∨ r = 1471 ∨ r = 2495 ∨ r = 3519 ∨ r = 4543 ∨ r = 5567 ∨ r = 6591 ∨ r = 7615 ∨ r = 8639 ∨ r = 9663 ∨ r = 10687 ∨ r = 11711 ∨ r = 12735 ∨ r = 13759 ∨ r = 14783 ∨ r = 15807 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 447) % 16384 = 447 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1471) % 16384 = 1471 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2495) % 16384 = 2495 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3519) % 16384 = 3519 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4543) % 16384 = 4543 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5567) % 16384 = 5567 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6591) % 16384 = 6591 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7615) % 16384 = 7615 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8639) % 16384 = 8639 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9663) % 16384 = 9663 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10687) % 16384 = 10687 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11711) % 16384 = 11711 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12735) % 16384 = 12735 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13759) % 16384 = 13759 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14783) % 16384 = 14783 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15807) % 16384 = 15807 by omega]; decide)

lemma part_703 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 703)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 703 ∨ r = 1727 ∨ r = 2751 ∨ r = 3775 ∨ r = 4799 ∨ r = 5823 ∨ r = 6847 ∨ r = 7871 ∨ r = 8895 ∨ r = 9919 ∨ r = 10943 ∨ r = 11967 ∨ r = 12991 ∨ r = 14015 ∨ r = 15039 ∨ r = 16063 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 703) % 16384 = 703 by omega]; decide)
  · exact desc_1727 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2751) % 16384 = 2751 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3775) % 16384 = 3775 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4799) % 16384 = 4799 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5823) % 16384 = 5823 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6847) % 16384 = 6847 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7871) % 16384 = 7871 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8895) % 16384 = 8895 by omega]; decide)
  · exact desc_9919 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10943) % 16384 = 10943 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11967) % 16384 = 11967 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12991) % 16384 = 12991 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14015) % 16384 = 14015 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15039) % 16384 = 15039 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16063) % 16384 = 16063 by omega]; decide)

lemma part_959 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 959)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 959 ∨ r = 1983 ∨ r = 3007 ∨ r = 4031 ∨ r = 5055 ∨ r = 6079 ∨ r = 7103 ∨ r = 8127 ∨ r = 9151 ∨ r = 10175 ∨ r = 11199 ∨ r = 12223 ∨ r = 13247 ∨ r = 14271 ∨ r = 15295 ∨ r = 16319 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 959) % 16384 = 959 by omega]; decide)
  · exact desc_1983 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3007) % 16384 = 3007 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 4031) % 16384 = 4031 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5055) % 16384 = 5055 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6079) % 16384 = 6079 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7103) % 16384 = 7103 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 8127) % 16384 = 8127 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9151) % 16384 = 9151 by omega]; decide)
  · exact desc_10175 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11199) % 16384 = 11199 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 12223) % 16384 = 12223 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13247) % 16384 = 13247 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14271) % 16384 = 14271 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15295) % 16384 = 15295 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16319) % 16384 = 16319 by omega]; decide)

lemma part_207 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 207)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 207 ∨ r = 1231 ∨ r = 2255 ∨ r = 3279 ∨ r = 4303 ∨ r = 5327 ∨ r = 6351 ∨ r = 7375 ∨ r = 8399 ∨ r = 9423 ∨ r = 10447 ∨ r = 11471 ∨ r = 12495 ∨ r = 13519 ∨ r = 14543 ∨ r = 15567 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_207 t
  · exact desc_1231 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2255) % 16384 = 2255 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3279) % 16384 = 3279 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4303) % 16384 = 4303 by omega]; decide)
  · exact desc_5327 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6351) % 16384 = 6351 by omega]; decide)
  · exact desc_7375 t
  · exact desc_8399 t
  · exact desc_9423 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10447) % 16384 = 10447 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11471) % 16384 = 11471 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12495) % 16384 = 12495 by omega]; decide)
  · exact desc_13519 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14543) % 16384 = 14543 by omega]; decide)
  · exact desc_15567 t

lemma part_463 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 463)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 463 ∨ r = 1487 ∨ r = 2511 ∨ r = 3535 ∨ r = 4559 ∨ r = 5583 ∨ r = 6607 ∨ r = 7631 ∨ r = 8655 ∨ r = 9679 ∨ r = 10703 ∨ r = 11727 ∨ r = 12751 ∨ r = 13775 ∨ r = 14799 ∨ r = 15823 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_463 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1487) % 16384 = 1487 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2511) % 16384 = 2511 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3535) % 16384 = 3535 by omega]; decide)
  · exact desc_4559 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5583) % 16384 = 5583 by omega]; decide)
  · exact desc_6607 t
  · exact desc_7631 t
  · exact desc_8655 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9679) % 16384 = 9679 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10703) % 16384 = 10703 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11727) % 16384 = 11727 by omega]; decide)
  · exact desc_12751 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13775) % 16384 = 13775 by omega]; decide)
  · exact desc_14799 t
  · exact desc_15823 t

lemma part_719 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 719)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 719 ∨ r = 1743 ∨ r = 2767 ∨ r = 3791 ∨ r = 4815 ∨ r = 5839 ∨ r = 6863 ∨ r = 7887 ∨ r = 8911 ∨ r = 9935 ∨ r = 10959 ∨ r = 11983 ∨ r = 13007 ∨ r = 14031 ∨ r = 15055 ∨ r = 16079 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_719 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1743) % 16384 = 1743 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2767) % 16384 = 2767 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3791) % 16384 = 3791 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4815) % 16384 = 4815 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5839) % 16384 = 5839 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6863) % 16384 = 6863 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7887) % 16384 = 7887 by omega]; decide)
  · exact desc_8911 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9935) % 16384 = 9935 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10959) % 16384 = 10959 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11983) % 16384 = 11983 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13007) % 16384 = 13007 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14031) % 16384 = 14031 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15055) % 16384 = 15055 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16079) % 16384 = 16079 by omega]; decide)

lemma part_223 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 223)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 223 ∨ r = 1247 ∨ r = 2271 ∨ r = 3295 ∨ r = 4319 ∨ r = 5343 ∨ r = 6367 ∨ r = 7391 ∨ r = 8415 ∨ r = 9439 ∨ r = 10463 ∨ r = 11487 ∨ r = 12511 ∨ r = 13535 ∨ r = 14559 ∨ r = 15583 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 223) % 16384 = 223 by omega]; decide)
  · exact desc_1247 t
  · exact desc_2271 t
  · exact desc_3295 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4319) % 16384 = 4319 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5343) % 16384 = 5343 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6367) % 16384 = 6367 by omega]; decide)
  · exact desc_7391 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8415) % 16384 = 8415 by omega]; decide)
  · exact desc_9439 t
  · exact desc_10463 t
  · exact desc_11487 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12511) % 16384 = 12511 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13535) % 16384 = 13535 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14559) % 16384 = 14559 by omega]; decide)
  · exact desc_15583 t

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1135_erdos_1135_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 n hn h27 hmem
  obtain ⟨t, r, hr2, rfl⟩ : ∃ t r, r < 16384 ∧ n = 16384 * t + r :=
    ⟨n / 16384, n % 16384, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 16384).symm⟩
  have hr : r % 1024 ∈ ([667, 159, 415, 671, 927, 167, 679, 935, 191, 447, 703, 959, 207, 463, 719, 223] : List ℕ) := by
    rwa [show (16384 * t + r) % 1024 = r % 1024 by omega] at hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact part_667 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_159 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_415 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_671 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_927 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_167 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_679 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_935 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_191 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_447 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_703 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_959 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_207 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_463 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_719 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_223 h1 h2 h3 h4 t r h hr2 hn h27

end OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1

