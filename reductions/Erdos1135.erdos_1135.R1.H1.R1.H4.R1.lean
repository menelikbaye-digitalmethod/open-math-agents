import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1

/-!
Reduction Erdos1135.erdos_1135.R1.H1.R1.H4.R1 of step Erdos1135.erdos_1135.R1.H1.R1.H4.

Each of the sixteen classes mod 1024 of this step lifts to sixteen classes mod 16384.  For
60 of the 256 lifts the plain Collatz orbit of 16384 t + s is affine in t long enough to
drop below its start (uniform chains of at most 21 steps); these are proved here.  The
remaining 196 lifts are split into H1 to H4.
-/

namespace OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1

open CollatzConjecture

/-- Remaining lifts mod 16384, group 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 16384 ∈ ([239, 251, 479, 487, 495, 511, 743, 751, 763, 767, 991, 1007, 1023, 1255, 1263, 1275, 1279, 1503, 1511, 1519, 1535, 1767, 1775, 1791, 2043, 2047, 2279, 2287, 2299, 2303, 2527, 2535, 2543, 2559, 2791, 2799, 2811, 2815, 3055, 3071, 3303, 3311, 3323, 3327, 3567, 3583, 3815, 3823, 3839] : List ℕ) →
    ∃ t : ℕ, collatzStep^[t] n < n

/-- Remaining lifts mod 16384, group 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 16384 ∈ ([4095, 4335, 4347, 4351, 4575, 4583, 4591, 4607, 4839, 4847, 4863, 5087, 5119, 5351, 5359, 5375, 5599, 5631, 5863, 5887, 6111, 6139, 6143, 6383, 6395, 6399, 6623, 6639, 6655, 6887, 6895, 6907, 6911, 7135, 7151, 7163, 7167, 7407, 7419, 7423, 7647, 7663, 7679, 7919, 7931, 7935, 8175, 8187, 8191] : List ℕ) →
    ∃ t : ℕ, collatzStep^[t] n < n

/-- Remaining lifts mod 16384, group 3. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 16384 ∈ ([8431, 8443, 8671, 8679, 8687, 8703, 8935, 8943, 8955, 8959, 9183, 9199, 9215, 9447, 9455, 9467, 9471, 9695, 9703, 9711, 9727, 9959, 9967, 9983, 10235, 10239, 10471, 10479, 10491, 10495, 10719, 10727, 10735, 10751, 10983, 10991, 11003, 11007, 11247, 11263, 11495, 11503, 11515, 11519, 11759, 11775, 12007, 12015, 12031] : List ℕ) →
    ∃ t : ℕ, collatzStep^[t] n < n

/-- Remaining lifts mod 16384, group 4. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 16384 ∈ ([12287, 12527, 12539, 12543, 12767, 12775, 12783, 12799, 13031, 13039, 13055, 13279, 13311, 13543, 13551, 13567, 13791, 13823, 14055, 14079, 14303, 14331, 14335, 14575, 14587, 14591, 14815, 14831, 14847, 15079, 15087, 15099, 15103, 15327, 15343, 15355, 15359, 15599, 15611, 15615, 15839, 15855, 15871, 16111, 16123, 16127, 16367, 16379, 16383] : List ℕ) →
    ∃ t : ℕ, collatzStep^[t] n < n

lemma s_val (y v : ℕ) (h : (y % 2 = 0 ∧ 2 * v = y) ∨ (y % 2 = 1 ∧ v = 3 * y + 1)) :
    collatzStep y = v := by
  unfold collatzStep
  split_ifs with he <;> simp only [Nat.even_iff] at he <;> omega

lemma desc_231 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 231) < 16384 * t + 231 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 231) (49152 * t + 694) (by omega),
    s_val (49152 * t + 694) (24576 * t + 347) (by omega),
    s_val (24576 * t + 347) (73728 * t + 1042) (by omega),
    s_val (73728 * t + 1042) (36864 * t + 521) (by omega),
    s_val (36864 * t + 521) (110592 * t + 1564) (by omega),
    s_val (110592 * t + 1564) (55296 * t + 782) (by omega),
    s_val (55296 * t + 782) (27648 * t + 391) (by omega),
    s_val (27648 * t + 391) (82944 * t + 1174) (by omega),
    s_val (82944 * t + 1174) (41472 * t + 587) (by omega),
    s_val (41472 * t + 587) (124416 * t + 1762) (by omega),
    s_val (124416 * t + 1762) (62208 * t + 881) (by omega),
    s_val (62208 * t + 881) (186624 * t + 2644) (by omega),
    s_val (186624 * t + 2644) (93312 * t + 1322) (by omega),
    s_val (93312 * t + 1322) (46656 * t + 661) (by omega),
    s_val (46656 * t + 661) (139968 * t + 1984) (by omega),
    s_val (139968 * t + 1984) (69984 * t + 992) (by omega),
    s_val (69984 * t + 992) (34992 * t + 496) (by omega),
    s_val (34992 * t + 496) (17496 * t + 248) (by omega),
    s_val (17496 * t + 248) (8748 * t + 124) (by omega)]
  omega

lemma desc_255 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 255) < 16384 * t + 255 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 255) (49152 * t + 766) (by omega),
    s_val (49152 * t + 766) (24576 * t + 383) (by omega),
    s_val (24576 * t + 383) (73728 * t + 1150) (by omega),
    s_val (73728 * t + 1150) (36864 * t + 575) (by omega),
    s_val (36864 * t + 575) (110592 * t + 1726) (by omega),
    s_val (110592 * t + 1726) (55296 * t + 863) (by omega),
    s_val (55296 * t + 863) (165888 * t + 2590) (by omega),
    s_val (165888 * t + 2590) (82944 * t + 1295) (by omega),
    s_val (82944 * t + 1295) (248832 * t + 3886) (by omega),
    s_val (248832 * t + 3886) (124416 * t + 1943) (by omega),
    s_val (124416 * t + 1943) (373248 * t + 5830) (by omega),
    s_val (373248 * t + 5830) (186624 * t + 2915) (by omega),
    s_val (186624 * t + 2915) (559872 * t + 8746) (by omega),
    s_val (559872 * t + 8746) (279936 * t + 4373) (by omega),
    s_val (279936 * t + 4373) (839808 * t + 13120) (by omega),
    s_val (839808 * t + 13120) (419904 * t + 6560) (by omega),
    s_val (419904 * t + 6560) (209952 * t + 3280) (by omega),
    s_val (209952 * t + 3280) (104976 * t + 1640) (by omega),
    s_val (104976 * t + 1640) (52488 * t + 820) (by omega),
    s_val (52488 * t + 820) (26244 * t + 410) (by omega),
    s_val (26244 * t + 410) (13122 * t + 205) (by omega)]
  omega

lemma desc_1019 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 1019) < 16384 * t + 1019 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1019) (49152 * t + 3058) (by omega),
    s_val (49152 * t + 3058) (24576 * t + 1529) (by omega),
    s_val (24576 * t + 1529) (73728 * t + 4588) (by omega),
    s_val (73728 * t + 4588) (36864 * t + 2294) (by omega),
    s_val (36864 * t + 2294) (18432 * t + 1147) (by omega),
    s_val (18432 * t + 1147) (55296 * t + 3442) (by omega),
    s_val (55296 * t + 3442) (27648 * t + 1721) (by omega),
    s_val (27648 * t + 1721) (82944 * t + 5164) (by omega),
    s_val (82944 * t + 5164) (41472 * t + 2582) (by omega),
    s_val (41472 * t + 2582) (20736 * t + 1291) (by omega),
    s_val (20736 * t + 1291) (62208 * t + 3874) (by omega),
    s_val (62208 * t + 3874) (31104 * t + 1937) (by omega),
    s_val (31104 * t + 1937) (93312 * t + 5812) (by omega),
    s_val (93312 * t + 5812) (46656 * t + 2906) (by omega),
    s_val (46656 * t + 2906) (23328 * t + 1453) (by omega),
    s_val (23328 * t + 1453) (69984 * t + 4360) (by omega),
    s_val (69984 * t + 4360) (34992 * t + 2180) (by omega),
    s_val (34992 * t + 2180) (17496 * t + 1090) (by omega),
    s_val (17496 * t + 1090) (8748 * t + 545) (by omega)]
  omega

lemma desc_1787 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 1787) < 16384 * t + 1787 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1787) (49152 * t + 5362) (by omega),
    s_val (49152 * t + 5362) (24576 * t + 2681) (by omega),
    s_val (24576 * t + 2681) (73728 * t + 8044) (by omega),
    s_val (73728 * t + 8044) (36864 * t + 4022) (by omega),
    s_val (36864 * t + 4022) (18432 * t + 2011) (by omega),
    s_val (18432 * t + 2011) (55296 * t + 6034) (by omega),
    s_val (55296 * t + 6034) (27648 * t + 3017) (by omega),
    s_val (27648 * t + 3017) (82944 * t + 9052) (by omega),
    s_val (82944 * t + 9052) (41472 * t + 4526) (by omega),
    s_val (41472 * t + 4526) (20736 * t + 2263) (by omega),
    s_val (20736 * t + 2263) (62208 * t + 6790) (by omega),
    s_val (62208 * t + 6790) (31104 * t + 3395) (by omega),
    s_val (31104 * t + 3395) (93312 * t + 10186) (by omega),
    s_val (93312 * t + 10186) (46656 * t + 5093) (by omega),
    s_val (46656 * t + 5093) (139968 * t + 15280) (by omega),
    s_val (139968 * t + 15280) (69984 * t + 7640) (by omega),
    s_val (69984 * t + 7640) (34992 * t + 3820) (by omega),
    s_val (34992 * t + 3820) (17496 * t + 1910) (by omega),
    s_val (17496 * t + 1910) (8748 * t + 955) (by omega)]
  omega

lemma desc_2015 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 2015) < 16384 * t + 2015 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2015) (49152 * t + 6046) (by omega),
    s_val (49152 * t + 6046) (24576 * t + 3023) (by omega),
    s_val (24576 * t + 3023) (73728 * t + 9070) (by omega),
    s_val (73728 * t + 9070) (36864 * t + 4535) (by omega),
    s_val (36864 * t + 4535) (110592 * t + 13606) (by omega),
    s_val (110592 * t + 13606) (55296 * t + 6803) (by omega),
    s_val (55296 * t + 6803) (165888 * t + 20410) (by omega),
    s_val (165888 * t + 20410) (82944 * t + 10205) (by omega),
    s_val (82944 * t + 10205) (248832 * t + 30616) (by omega),
    s_val (248832 * t + 30616) (124416 * t + 15308) (by omega),
    s_val (124416 * t + 15308) (62208 * t + 7654) (by omega),
    s_val (62208 * t + 7654) (31104 * t + 3827) (by omega),
    s_val (31104 * t + 3827) (93312 * t + 11482) (by omega),
    s_val (93312 * t + 11482) (46656 * t + 5741) (by omega),
    s_val (46656 * t + 5741) (139968 * t + 17224) (by omega),
    s_val (139968 * t + 17224) (69984 * t + 8612) (by omega),
    s_val (69984 * t + 8612) (34992 * t + 4306) (by omega),
    s_val (34992 * t + 4306) (17496 * t + 2153) (by omega),
    s_val (17496 * t + 2153) (52488 * t + 6460) (by omega),
    s_val (52488 * t + 6460) (26244 * t + 3230) (by omega),
    s_val (26244 * t + 3230) (13122 * t + 1615) (by omega)]
  omega

lemma desc_2031 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 2031) < 16384 * t + 2031 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2031) (49152 * t + 6094) (by omega),
    s_val (49152 * t + 6094) (24576 * t + 3047) (by omega),
    s_val (24576 * t + 3047) (73728 * t + 9142) (by omega),
    s_val (73728 * t + 9142) (36864 * t + 4571) (by omega),
    s_val (36864 * t + 4571) (110592 * t + 13714) (by omega),
    s_val (110592 * t + 13714) (55296 * t + 6857) (by omega),
    s_val (55296 * t + 6857) (165888 * t + 20572) (by omega),
    s_val (165888 * t + 20572) (82944 * t + 10286) (by omega),
    s_val (82944 * t + 10286) (41472 * t + 5143) (by omega),
    s_val (41472 * t + 5143) (124416 * t + 15430) (by omega),
    s_val (124416 * t + 15430) (62208 * t + 7715) (by omega),
    s_val (62208 * t + 7715) (186624 * t + 23146) (by omega),
    s_val (186624 * t + 23146) (93312 * t + 11573) (by omega),
    s_val (93312 * t + 11573) (279936 * t + 34720) (by omega),
    s_val (279936 * t + 34720) (139968 * t + 17360) (by omega),
    s_val (139968 * t + 17360) (69984 * t + 8680) (by omega),
    s_val (69984 * t + 8680) (34992 * t + 4340) (by omega),
    s_val (34992 * t + 4340) (17496 * t + 2170) (by omega),
    s_val (17496 * t + 2170) (8748 * t + 1085) (by omega)]
  omega

lemma desc_3039 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 3039) < 16384 * t + 3039 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3039) (49152 * t + 9118) (by omega),
    s_val (49152 * t + 9118) (24576 * t + 4559) (by omega),
    s_val (24576 * t + 4559) (73728 * t + 13678) (by omega),
    s_val (73728 * t + 13678) (36864 * t + 6839) (by omega),
    s_val (36864 * t + 6839) (110592 * t + 20518) (by omega),
    s_val (110592 * t + 20518) (55296 * t + 10259) (by omega),
    s_val (55296 * t + 10259) (165888 * t + 30778) (by omega),
    s_val (165888 * t + 30778) (82944 * t + 15389) (by omega),
    s_val (82944 * t + 15389) (248832 * t + 46168) (by omega),
    s_val (248832 * t + 46168) (124416 * t + 23084) (by omega),
    s_val (124416 * t + 23084) (62208 * t + 11542) (by omega),
    s_val (62208 * t + 11542) (31104 * t + 5771) (by omega),
    s_val (31104 * t + 5771) (93312 * t + 17314) (by omega),
    s_val (93312 * t + 17314) (46656 * t + 8657) (by omega),
    s_val (46656 * t + 8657) (139968 * t + 25972) (by omega),
    s_val (139968 * t + 25972) (69984 * t + 12986) (by omega),
    s_val (69984 * t + 12986) (34992 * t + 6493) (by omega),
    s_val (34992 * t + 6493) (104976 * t + 19480) (by omega),
    s_val (104976 * t + 19480) (52488 * t + 9740) (by omega),
    s_val (52488 * t + 9740) (26244 * t + 4870) (by omega),
    s_val (26244 * t + 4870) (13122 * t + 2435) (by omega)]
  omega

lemma desc_3067 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 3067) < 16384 * t + 3067 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3067) (49152 * t + 9202) (by omega),
    s_val (49152 * t + 9202) (24576 * t + 4601) (by omega),
    s_val (24576 * t + 4601) (73728 * t + 13804) (by omega),
    s_val (73728 * t + 13804) (36864 * t + 6902) (by omega),
    s_val (36864 * t + 6902) (18432 * t + 3451) (by omega),
    s_val (18432 * t + 3451) (55296 * t + 10354) (by omega),
    s_val (55296 * t + 10354) (27648 * t + 5177) (by omega),
    s_val (27648 * t + 5177) (82944 * t + 15532) (by omega),
    s_val (82944 * t + 15532) (41472 * t + 7766) (by omega),
    s_val (41472 * t + 7766) (20736 * t + 3883) (by omega),
    s_val (20736 * t + 3883) (62208 * t + 11650) (by omega),
    s_val (62208 * t + 11650) (31104 * t + 5825) (by omega),
    s_val (31104 * t + 5825) (93312 * t + 17476) (by omega),
    s_val (93312 * t + 17476) (46656 * t + 8738) (by omega),
    s_val (46656 * t + 8738) (23328 * t + 4369) (by omega),
    s_val (23328 * t + 4369) (69984 * t + 13108) (by omega),
    s_val (69984 * t + 13108) (34992 * t + 6554) (by omega),
    s_val (34992 * t + 6554) (17496 * t + 3277) (by omega),
    s_val (17496 * t + 3277) (52488 * t + 9832) (by omega),
    s_val (52488 * t + 9832) (26244 * t + 4916) (by omega),
    s_val (26244 * t + 4916) (13122 * t + 2458) (by omega)]
  omega

lemma desc_3551 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 3551) < 16384 * t + 3551 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3551) (49152 * t + 10654) (by omega),
    s_val (49152 * t + 10654) (24576 * t + 5327) (by omega),
    s_val (24576 * t + 5327) (73728 * t + 15982) (by omega),
    s_val (73728 * t + 15982) (36864 * t + 7991) (by omega),
    s_val (36864 * t + 7991) (110592 * t + 23974) (by omega),
    s_val (110592 * t + 23974) (55296 * t + 11987) (by omega),
    s_val (55296 * t + 11987) (165888 * t + 35962) (by omega),
    s_val (165888 * t + 35962) (82944 * t + 17981) (by omega),
    s_val (82944 * t + 17981) (248832 * t + 53944) (by omega),
    s_val (248832 * t + 53944) (124416 * t + 26972) (by omega),
    s_val (124416 * t + 26972) (62208 * t + 13486) (by omega),
    s_val (62208 * t + 13486) (31104 * t + 6743) (by omega),
    s_val (31104 * t + 6743) (93312 * t + 20230) (by omega),
    s_val (93312 * t + 20230) (46656 * t + 10115) (by omega),
    s_val (46656 * t + 10115) (139968 * t + 30346) (by omega),
    s_val (139968 * t + 30346) (69984 * t + 15173) (by omega),
    s_val (69984 * t + 15173) (209952 * t + 45520) (by omega),
    s_val (209952 * t + 45520) (104976 * t + 22760) (by omega),
    s_val (104976 * t + 22760) (52488 * t + 11380) (by omega),
    s_val (52488 * t + 11380) (26244 * t + 5690) (by omega),
    s_val (26244 * t + 5690) (13122 * t + 2845) (by omega)]
  omega

lemma desc_3559 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 3559) < 16384 * t + 3559 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3559) (49152 * t + 10678) (by omega),
    s_val (49152 * t + 10678) (24576 * t + 5339) (by omega),
    s_val (24576 * t + 5339) (73728 * t + 16018) (by omega),
    s_val (73728 * t + 16018) (36864 * t + 8009) (by omega),
    s_val (36864 * t + 8009) (110592 * t + 24028) (by omega),
    s_val (110592 * t + 24028) (55296 * t + 12014) (by omega),
    s_val (55296 * t + 12014) (27648 * t + 6007) (by omega),
    s_val (27648 * t + 6007) (82944 * t + 18022) (by omega),
    s_val (82944 * t + 18022) (41472 * t + 9011) (by omega),
    s_val (41472 * t + 9011) (124416 * t + 27034) (by omega),
    s_val (124416 * t + 27034) (62208 * t + 13517) (by omega),
    s_val (62208 * t + 13517) (186624 * t + 40552) (by omega),
    s_val (186624 * t + 40552) (93312 * t + 20276) (by omega),
    s_val (93312 * t + 20276) (46656 * t + 10138) (by omega),
    s_val (46656 * t + 10138) (23328 * t + 5069) (by omega),
    s_val (23328 * t + 5069) (69984 * t + 15208) (by omega),
    s_val (69984 * t + 15208) (34992 * t + 7604) (by omega),
    s_val (34992 * t + 7604) (17496 * t + 3802) (by omega),
    s_val (17496 * t + 3802) (8748 * t + 1901) (by omega)]
  omega

lemma desc_3835 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 3835) < 16384 * t + 3835 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3835) (49152 * t + 11506) (by omega),
    s_val (49152 * t + 11506) (24576 * t + 5753) (by omega),
    s_val (24576 * t + 5753) (73728 * t + 17260) (by omega),
    s_val (73728 * t + 17260) (36864 * t + 8630) (by omega),
    s_val (36864 * t + 8630) (18432 * t + 4315) (by omega),
    s_val (18432 * t + 4315) (55296 * t + 12946) (by omega),
    s_val (55296 * t + 12946) (27648 * t + 6473) (by omega),
    s_val (27648 * t + 6473) (82944 * t + 19420) (by omega),
    s_val (82944 * t + 19420) (41472 * t + 9710) (by omega),
    s_val (41472 * t + 9710) (20736 * t + 4855) (by omega),
    s_val (20736 * t + 4855) (62208 * t + 14566) (by omega),
    s_val (62208 * t + 14566) (31104 * t + 7283) (by omega),
    s_val (31104 * t + 7283) (93312 * t + 21850) (by omega),
    s_val (93312 * t + 21850) (46656 * t + 10925) (by omega),
    s_val (46656 * t + 10925) (139968 * t + 32776) (by omega),
    s_val (139968 * t + 32776) (69984 * t + 16388) (by omega),
    s_val (69984 * t + 16388) (34992 * t + 8194) (by omega),
    s_val (34992 * t + 8194) (17496 * t + 4097) (by omega),
    s_val (17496 * t + 4097) (52488 * t + 12292) (by omega),
    s_val (52488 * t + 12292) (26244 * t + 6146) (by omega),
    s_val (26244 * t + 6146) (13122 * t + 3073) (by omega)]
  omega

lemma desc_4063 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4063) < 16384 * t + 4063 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4063) (49152 * t + 12190) (by omega),
    s_val (49152 * t + 12190) (24576 * t + 6095) (by omega),
    s_val (24576 * t + 6095) (73728 * t + 18286) (by omega),
    s_val (73728 * t + 18286) (36864 * t + 9143) (by omega),
    s_val (36864 * t + 9143) (110592 * t + 27430) (by omega),
    s_val (110592 * t + 27430) (55296 * t + 13715) (by omega),
    s_val (55296 * t + 13715) (165888 * t + 41146) (by omega),
    s_val (165888 * t + 41146) (82944 * t + 20573) (by omega),
    s_val (82944 * t + 20573) (248832 * t + 61720) (by omega),
    s_val (248832 * t + 61720) (124416 * t + 30860) (by omega),
    s_val (124416 * t + 30860) (62208 * t + 15430) (by omega),
    s_val (62208 * t + 15430) (31104 * t + 7715) (by omega),
    s_val (31104 * t + 7715) (93312 * t + 23146) (by omega),
    s_val (93312 * t + 23146) (46656 * t + 11573) (by omega),
    s_val (46656 * t + 11573) (139968 * t + 34720) (by omega),
    s_val (139968 * t + 34720) (69984 * t + 17360) (by omega),
    s_val (69984 * t + 17360) (34992 * t + 8680) (by omega),
    s_val (34992 * t + 8680) (17496 * t + 4340) (by omega),
    s_val (17496 * t + 4340) (8748 * t + 2170) (by omega)]
  omega

lemma desc_4079 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4079) < 16384 * t + 4079 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4079) (49152 * t + 12238) (by omega),
    s_val (49152 * t + 12238) (24576 * t + 6119) (by omega),
    s_val (24576 * t + 6119) (73728 * t + 18358) (by omega),
    s_val (73728 * t + 18358) (36864 * t + 9179) (by omega),
    s_val (36864 * t + 9179) (110592 * t + 27538) (by omega),
    s_val (110592 * t + 27538) (55296 * t + 13769) (by omega),
    s_val (55296 * t + 13769) (165888 * t + 41308) (by omega),
    s_val (165888 * t + 41308) (82944 * t + 20654) (by omega),
    s_val (82944 * t + 20654) (41472 * t + 10327) (by omega),
    s_val (41472 * t + 10327) (124416 * t + 30982) (by omega),
    s_val (124416 * t + 30982) (62208 * t + 15491) (by omega),
    s_val (62208 * t + 15491) (186624 * t + 46474) (by omega),
    s_val (186624 * t + 46474) (93312 * t + 23237) (by omega),
    s_val (93312 * t + 23237) (279936 * t + 69712) (by omega),
    s_val (279936 * t + 69712) (139968 * t + 34856) (by omega),
    s_val (139968 * t + 34856) (69984 * t + 17428) (by omega),
    s_val (69984 * t + 17428) (34992 * t + 8714) (by omega),
    s_val (34992 * t + 8714) (17496 * t + 4357) (by omega),
    s_val (17496 * t + 4357) (52488 * t + 13072) (by omega),
    s_val (52488 * t + 13072) (26244 * t + 6536) (by omega),
    s_val (26244 * t + 6536) (13122 * t + 3268) (by omega)]
  omega

lemma desc_4091 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4091) < 16384 * t + 4091 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4091) (49152 * t + 12274) (by omega),
    s_val (49152 * t + 12274) (24576 * t + 6137) (by omega),
    s_val (24576 * t + 6137) (73728 * t + 18412) (by omega),
    s_val (73728 * t + 18412) (36864 * t + 9206) (by omega),
    s_val (36864 * t + 9206) (18432 * t + 4603) (by omega),
    s_val (18432 * t + 4603) (55296 * t + 13810) (by omega),
    s_val (55296 * t + 13810) (27648 * t + 6905) (by omega),
    s_val (27648 * t + 6905) (82944 * t + 20716) (by omega),
    s_val (82944 * t + 20716) (41472 * t + 10358) (by omega),
    s_val (41472 * t + 10358) (20736 * t + 5179) (by omega),
    s_val (20736 * t + 5179) (62208 * t + 15538) (by omega),
    s_val (62208 * t + 15538) (31104 * t + 7769) (by omega),
    s_val (31104 * t + 7769) (93312 * t + 23308) (by omega),
    s_val (93312 * t + 23308) (46656 * t + 11654) (by omega),
    s_val (46656 * t + 11654) (23328 * t + 5827) (by omega),
    s_val (23328 * t + 5827) (69984 * t + 17482) (by omega),
    s_val (69984 * t + 17482) (34992 * t + 8741) (by omega),
    s_val (34992 * t + 8741) (104976 * t + 26224) (by omega),
    s_val (104976 * t + 26224) (52488 * t + 13112) (by omega),
    s_val (52488 * t + 13112) (26244 * t + 6556) (by omega),
    s_val (26244 * t + 6556) (13122 * t + 3278) (by omega)]
  omega

lemma desc_4327 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4327) < 16384 * t + 4327 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4327) (49152 * t + 12982) (by omega),
    s_val (49152 * t + 12982) (24576 * t + 6491) (by omega),
    s_val (24576 * t + 6491) (73728 * t + 19474) (by omega),
    s_val (73728 * t + 19474) (36864 * t + 9737) (by omega),
    s_val (36864 * t + 9737) (110592 * t + 29212) (by omega),
    s_val (110592 * t + 29212) (55296 * t + 14606) (by omega),
    s_val (55296 * t + 14606) (27648 * t + 7303) (by omega),
    s_val (27648 * t + 7303) (82944 * t + 21910) (by omega),
    s_val (82944 * t + 21910) (41472 * t + 10955) (by omega),
    s_val (41472 * t + 10955) (124416 * t + 32866) (by omega),
    s_val (124416 * t + 32866) (62208 * t + 16433) (by omega),
    s_val (62208 * t + 16433) (186624 * t + 49300) (by omega),
    s_val (186624 * t + 49300) (93312 * t + 24650) (by omega),
    s_val (93312 * t + 24650) (46656 * t + 12325) (by omega),
    s_val (46656 * t + 12325) (139968 * t + 36976) (by omega),
    s_val (139968 * t + 36976) (69984 * t + 18488) (by omega),
    s_val (69984 * t + 18488) (34992 * t + 9244) (by omega),
    s_val (34992 * t + 9244) (17496 * t + 4622) (by omega),
    s_val (17496 * t + 4622) (8748 * t + 2311) (by omega)]
  omega

lemma desc_4859 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 4859) < 16384 * t + 4859 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4859) (49152 * t + 14578) (by omega),
    s_val (49152 * t + 14578) (24576 * t + 7289) (by omega),
    s_val (24576 * t + 7289) (73728 * t + 21868) (by omega),
    s_val (73728 * t + 21868) (36864 * t + 10934) (by omega),
    s_val (36864 * t + 10934) (18432 * t + 5467) (by omega),
    s_val (18432 * t + 5467) (55296 * t + 16402) (by omega),
    s_val (55296 * t + 16402) (27648 * t + 8201) (by omega),
    s_val (27648 * t + 8201) (82944 * t + 24604) (by omega),
    s_val (82944 * t + 24604) (41472 * t + 12302) (by omega),
    s_val (41472 * t + 12302) (20736 * t + 6151) (by omega),
    s_val (20736 * t + 6151) (62208 * t + 18454) (by omega),
    s_val (62208 * t + 18454) (31104 * t + 9227) (by omega),
    s_val (31104 * t + 9227) (93312 * t + 27682) (by omega),
    s_val (93312 * t + 27682) (46656 * t + 13841) (by omega),
    s_val (46656 * t + 13841) (139968 * t + 41524) (by omega),
    s_val (139968 * t + 41524) (69984 * t + 20762) (by omega),
    s_val (69984 * t + 20762) (34992 * t + 10381) (by omega),
    s_val (34992 * t + 10381) (104976 * t + 31144) (by omega),
    s_val (104976 * t + 31144) (52488 * t + 15572) (by omega),
    s_val (52488 * t + 15572) (26244 * t + 7786) (by omega),
    s_val (26244 * t + 7786) (13122 * t + 3893) (by omega)]
  omega

lemma desc_5103 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5103) < 16384 * t + 5103 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5103) (49152 * t + 15310) (by omega),
    s_val (49152 * t + 15310) (24576 * t + 7655) (by omega),
    s_val (24576 * t + 7655) (73728 * t + 22966) (by omega),
    s_val (73728 * t + 22966) (36864 * t + 11483) (by omega),
    s_val (36864 * t + 11483) (110592 * t + 34450) (by omega),
    s_val (110592 * t + 34450) (55296 * t + 17225) (by omega),
    s_val (55296 * t + 17225) (165888 * t + 51676) (by omega),
    s_val (165888 * t + 51676) (82944 * t + 25838) (by omega),
    s_val (82944 * t + 25838) (41472 * t + 12919) (by omega),
    s_val (41472 * t + 12919) (124416 * t + 38758) (by omega),
    s_val (124416 * t + 38758) (62208 * t + 19379) (by omega),
    s_val (62208 * t + 19379) (186624 * t + 58138) (by omega),
    s_val (186624 * t + 58138) (93312 * t + 29069) (by omega),
    s_val (93312 * t + 29069) (279936 * t + 87208) (by omega),
    s_val (279936 * t + 87208) (139968 * t + 43604) (by omega),
    s_val (139968 * t + 43604) (69984 * t + 21802) (by omega),
    s_val (69984 * t + 21802) (34992 * t + 10901) (by omega),
    s_val (34992 * t + 10901) (104976 * t + 32704) (by omega),
    s_val (104976 * t + 32704) (52488 * t + 16352) (by omega),
    s_val (52488 * t + 16352) (26244 * t + 8176) (by omega),
    s_val (26244 * t + 8176) (13122 * t + 4088) (by omega)]
  omega

lemma desc_5115 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5115) < 16384 * t + 5115 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5115) (49152 * t + 15346) (by omega),
    s_val (49152 * t + 15346) (24576 * t + 7673) (by omega),
    s_val (24576 * t + 7673) (73728 * t + 23020) (by omega),
    s_val (73728 * t + 23020) (36864 * t + 11510) (by omega),
    s_val (36864 * t + 11510) (18432 * t + 5755) (by omega),
    s_val (18432 * t + 5755) (55296 * t + 17266) (by omega),
    s_val (55296 * t + 17266) (27648 * t + 8633) (by omega),
    s_val (27648 * t + 8633) (82944 * t + 25900) (by omega),
    s_val (82944 * t + 25900) (41472 * t + 12950) (by omega),
    s_val (41472 * t + 12950) (20736 * t + 6475) (by omega),
    s_val (20736 * t + 6475) (62208 * t + 19426) (by omega),
    s_val (62208 * t + 19426) (31104 * t + 9713) (by omega),
    s_val (31104 * t + 9713) (93312 * t + 29140) (by omega),
    s_val (93312 * t + 29140) (46656 * t + 14570) (by omega),
    s_val (46656 * t + 14570) (23328 * t + 7285) (by omega),
    s_val (23328 * t + 7285) (69984 * t + 21856) (by omega),
    s_val (69984 * t + 21856) (34992 * t + 10928) (by omega),
    s_val (34992 * t + 10928) (17496 * t + 5464) (by omega),
    s_val (17496 * t + 5464) (8748 * t + 2732) (by omega)]
  omega

lemma desc_5371 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5371) < 16384 * t + 5371 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5371) (49152 * t + 16114) (by omega),
    s_val (49152 * t + 16114) (24576 * t + 8057) (by omega),
    s_val (24576 * t + 8057) (73728 * t + 24172) (by omega),
    s_val (73728 * t + 24172) (36864 * t + 12086) (by omega),
    s_val (36864 * t + 12086) (18432 * t + 6043) (by omega),
    s_val (18432 * t + 6043) (55296 * t + 18130) (by omega),
    s_val (55296 * t + 18130) (27648 * t + 9065) (by omega),
    s_val (27648 * t + 9065) (82944 * t + 27196) (by omega),
    s_val (82944 * t + 27196) (41472 * t + 13598) (by omega),
    s_val (41472 * t + 13598) (20736 * t + 6799) (by omega),
    s_val (20736 * t + 6799) (62208 * t + 20398) (by omega),
    s_val (62208 * t + 20398) (31104 * t + 10199) (by omega),
    s_val (31104 * t + 10199) (93312 * t + 30598) (by omega),
    s_val (93312 * t + 30598) (46656 * t + 15299) (by omega),
    s_val (46656 * t + 15299) (139968 * t + 45898) (by omega),
    s_val (139968 * t + 45898) (69984 * t + 22949) (by omega),
    s_val (69984 * t + 22949) (209952 * t + 68848) (by omega),
    s_val (209952 * t + 68848) (104976 * t + 34424) (by omega),
    s_val (104976 * t + 34424) (52488 * t + 17212) (by omega),
    s_val (52488 * t + 17212) (26244 * t + 8606) (by omega),
    s_val (26244 * t + 8606) (13122 * t + 4303) (by omega)]
  omega

lemma desc_5607 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5607) < 16384 * t + 5607 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5607) (49152 * t + 16822) (by omega),
    s_val (49152 * t + 16822) (24576 * t + 8411) (by omega),
    s_val (24576 * t + 8411) (73728 * t + 25234) (by omega),
    s_val (73728 * t + 25234) (36864 * t + 12617) (by omega),
    s_val (36864 * t + 12617) (110592 * t + 37852) (by omega),
    s_val (110592 * t + 37852) (55296 * t + 18926) (by omega),
    s_val (55296 * t + 18926) (27648 * t + 9463) (by omega),
    s_val (27648 * t + 9463) (82944 * t + 28390) (by omega),
    s_val (82944 * t + 28390) (41472 * t + 14195) (by omega),
    s_val (41472 * t + 14195) (124416 * t + 42586) (by omega),
    s_val (124416 * t + 42586) (62208 * t + 21293) (by omega),
    s_val (62208 * t + 21293) (186624 * t + 63880) (by omega),
    s_val (186624 * t + 63880) (93312 * t + 31940) (by omega),
    s_val (93312 * t + 31940) (46656 * t + 15970) (by omega),
    s_val (46656 * t + 15970) (23328 * t + 7985) (by omega),
    s_val (23328 * t + 7985) (69984 * t + 23956) (by omega),
    s_val (69984 * t + 23956) (34992 * t + 11978) (by omega),
    s_val (34992 * t + 11978) (17496 * t + 5989) (by omega),
    s_val (17496 * t + 5989) (52488 * t + 17968) (by omega),
    s_val (52488 * t + 17968) (26244 * t + 8984) (by omega),
    s_val (26244 * t + 8984) (13122 * t + 4492) (by omega)]
  omega

lemma desc_5615 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5615) < 16384 * t + 5615 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5615) (49152 * t + 16846) (by omega),
    s_val (49152 * t + 16846) (24576 * t + 8423) (by omega),
    s_val (24576 * t + 8423) (73728 * t + 25270) (by omega),
    s_val (73728 * t + 25270) (36864 * t + 12635) (by omega),
    s_val (36864 * t + 12635) (110592 * t + 37906) (by omega),
    s_val (110592 * t + 37906) (55296 * t + 18953) (by omega),
    s_val (55296 * t + 18953) (165888 * t + 56860) (by omega),
    s_val (165888 * t + 56860) (82944 * t + 28430) (by omega),
    s_val (82944 * t + 28430) (41472 * t + 14215) (by omega),
    s_val (41472 * t + 14215) (124416 * t + 42646) (by omega),
    s_val (124416 * t + 42646) (62208 * t + 21323) (by omega),
    s_val (62208 * t + 21323) (186624 * t + 63970) (by omega),
    s_val (186624 * t + 63970) (93312 * t + 31985) (by omega),
    s_val (93312 * t + 31985) (279936 * t + 95956) (by omega),
    s_val (279936 * t + 95956) (139968 * t + 47978) (by omega),
    s_val (139968 * t + 47978) (69984 * t + 23989) (by omega),
    s_val (69984 * t + 23989) (209952 * t + 71968) (by omega),
    s_val (209952 * t + 71968) (104976 * t + 35984) (by omega),
    s_val (104976 * t + 35984) (52488 * t + 17992) (by omega),
    s_val (52488 * t + 17992) (26244 * t + 8996) (by omega),
    s_val (26244 * t + 8996) (13122 * t + 4498) (by omega)]
  omega

lemma desc_5871 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5871) < 16384 * t + 5871 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5871) (49152 * t + 17614) (by omega),
    s_val (49152 * t + 17614) (24576 * t + 8807) (by omega),
    s_val (24576 * t + 8807) (73728 * t + 26422) (by omega),
    s_val (73728 * t + 26422) (36864 * t + 13211) (by omega),
    s_val (36864 * t + 13211) (110592 * t + 39634) (by omega),
    s_val (110592 * t + 39634) (55296 * t + 19817) (by omega),
    s_val (55296 * t + 19817) (165888 * t + 59452) (by omega),
    s_val (165888 * t + 59452) (82944 * t + 29726) (by omega),
    s_val (82944 * t + 29726) (41472 * t + 14863) (by omega),
    s_val (41472 * t + 14863) (124416 * t + 44590) (by omega),
    s_val (124416 * t + 44590) (62208 * t + 22295) (by omega),
    s_val (62208 * t + 22295) (186624 * t + 66886) (by omega),
    s_val (186624 * t + 66886) (93312 * t + 33443) (by omega),
    s_val (93312 * t + 33443) (279936 * t + 100330) (by omega),
    s_val (279936 * t + 100330) (139968 * t + 50165) (by omega),
    s_val (139968 * t + 50165) (419904 * t + 150496) (by omega),
    s_val (419904 * t + 150496) (209952 * t + 75248) (by omega),
    s_val (209952 * t + 75248) (104976 * t + 37624) (by omega),
    s_val (104976 * t + 37624) (52488 * t + 18812) (by omega),
    s_val (52488 * t + 18812) (26244 * t + 9406) (by omega),
    s_val (26244 * t + 9406) (13122 * t + 4703) (by omega)]
  omega

lemma desc_5883 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 5883) < 16384 * t + 5883 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5883) (49152 * t + 17650) (by omega),
    s_val (49152 * t + 17650) (24576 * t + 8825) (by omega),
    s_val (24576 * t + 8825) (73728 * t + 26476) (by omega),
    s_val (73728 * t + 26476) (36864 * t + 13238) (by omega),
    s_val (36864 * t + 13238) (18432 * t + 6619) (by omega),
    s_val (18432 * t + 6619) (55296 * t + 19858) (by omega),
    s_val (55296 * t + 19858) (27648 * t + 9929) (by omega),
    s_val (27648 * t + 9929) (82944 * t + 29788) (by omega),
    s_val (82944 * t + 29788) (41472 * t + 14894) (by omega),
    s_val (41472 * t + 14894) (20736 * t + 7447) (by omega),
    s_val (20736 * t + 7447) (62208 * t + 22342) (by omega),
    s_val (62208 * t + 22342) (31104 * t + 11171) (by omega),
    s_val (31104 * t + 11171) (93312 * t + 33514) (by omega),
    s_val (93312 * t + 33514) (46656 * t + 16757) (by omega),
    s_val (46656 * t + 16757) (139968 * t + 50272) (by omega),
    s_val (139968 * t + 50272) (69984 * t + 25136) (by omega),
    s_val (69984 * t + 25136) (34992 * t + 12568) (by omega),
    s_val (34992 * t + 12568) (17496 * t + 6284) (by omega),
    s_val (17496 * t + 6284) (8748 * t + 3142) (by omega)]
  omega

lemma desc_6127 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 6127) < 16384 * t + 6127 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6127) (49152 * t + 18382) (by omega),
    s_val (49152 * t + 18382) (24576 * t + 9191) (by omega),
    s_val (24576 * t + 9191) (73728 * t + 27574) (by omega),
    s_val (73728 * t + 27574) (36864 * t + 13787) (by omega),
    s_val (36864 * t + 13787) (110592 * t + 41362) (by omega),
    s_val (110592 * t + 41362) (55296 * t + 20681) (by omega),
    s_val (55296 * t + 20681) (165888 * t + 62044) (by omega),
    s_val (165888 * t + 62044) (82944 * t + 31022) (by omega),
    s_val (82944 * t + 31022) (41472 * t + 15511) (by omega),
    s_val (41472 * t + 15511) (124416 * t + 46534) (by omega),
    s_val (124416 * t + 46534) (62208 * t + 23267) (by omega),
    s_val (62208 * t + 23267) (186624 * t + 69802) (by omega),
    s_val (186624 * t + 69802) (93312 * t + 34901) (by omega),
    s_val (93312 * t + 34901) (279936 * t + 104704) (by omega),
    s_val (279936 * t + 104704) (139968 * t + 52352) (by omega),
    s_val (139968 * t + 52352) (69984 * t + 26176) (by omega),
    s_val (69984 * t + 26176) (34992 * t + 13088) (by omega),
    s_val (34992 * t + 13088) (17496 * t + 6544) (by omega),
    s_val (17496 * t + 6544) (8748 * t + 3272) (by omega)]
  omega

lemma desc_6375 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 6375) < 16384 * t + 6375 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6375) (49152 * t + 19126) (by omega),
    s_val (49152 * t + 19126) (24576 * t + 9563) (by omega),
    s_val (24576 * t + 9563) (73728 * t + 28690) (by omega),
    s_val (73728 * t + 28690) (36864 * t + 14345) (by omega),
    s_val (36864 * t + 14345) (110592 * t + 43036) (by omega),
    s_val (110592 * t + 43036) (55296 * t + 21518) (by omega),
    s_val (55296 * t + 21518) (27648 * t + 10759) (by omega),
    s_val (27648 * t + 10759) (82944 * t + 32278) (by omega),
    s_val (82944 * t + 32278) (41472 * t + 16139) (by omega),
    s_val (41472 * t + 16139) (124416 * t + 48418) (by omega),
    s_val (124416 * t + 48418) (62208 * t + 24209) (by omega),
    s_val (62208 * t + 24209) (186624 * t + 72628) (by omega),
    s_val (186624 * t + 72628) (93312 * t + 36314) (by omega),
    s_val (93312 * t + 36314) (46656 * t + 18157) (by omega),
    s_val (46656 * t + 18157) (139968 * t + 54472) (by omega),
    s_val (139968 * t + 54472) (69984 * t + 27236) (by omega),
    s_val (69984 * t + 27236) (34992 * t + 13618) (by omega),
    s_val (34992 * t + 13618) (17496 * t + 6809) (by omega),
    s_val (17496 * t + 6809) (52488 * t + 20428) (by omega),
    s_val (52488 * t + 20428) (26244 * t + 10214) (by omega),
    s_val (26244 * t + 10214) (13122 * t + 5107) (by omega)]
  omega

lemma desc_6631 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 6631) < 16384 * t + 6631 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6631) (49152 * t + 19894) (by omega),
    s_val (49152 * t + 19894) (24576 * t + 9947) (by omega),
    s_val (24576 * t + 9947) (73728 * t + 29842) (by omega),
    s_val (73728 * t + 29842) (36864 * t + 14921) (by omega),
    s_val (36864 * t + 14921) (110592 * t + 44764) (by omega),
    s_val (110592 * t + 44764) (55296 * t + 22382) (by omega),
    s_val (55296 * t + 22382) (27648 * t + 11191) (by omega),
    s_val (27648 * t + 11191) (82944 * t + 33574) (by omega),
    s_val (82944 * t + 33574) (41472 * t + 16787) (by omega),
    s_val (41472 * t + 16787) (124416 * t + 50362) (by omega),
    s_val (124416 * t + 50362) (62208 * t + 25181) (by omega),
    s_val (62208 * t + 25181) (186624 * t + 75544) (by omega),
    s_val (186624 * t + 75544) (93312 * t + 37772) (by omega),
    s_val (93312 * t + 37772) (46656 * t + 18886) (by omega),
    s_val (46656 * t + 18886) (23328 * t + 9443) (by omega),
    s_val (23328 * t + 9443) (69984 * t + 28330) (by omega),
    s_val (69984 * t + 28330) (34992 * t + 14165) (by omega),
    s_val (34992 * t + 14165) (104976 * t + 42496) (by omega),
    s_val (104976 * t + 42496) (52488 * t + 21248) (by omega),
    s_val (52488 * t + 21248) (26244 * t + 10624) (by omega),
    s_val (26244 * t + 10624) (13122 * t + 5312) (by omega)]
  omega

lemma desc_7399 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7399) < 16384 * t + 7399 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7399) (49152 * t + 22198) (by omega),
    s_val (49152 * t + 22198) (24576 * t + 11099) (by omega),
    s_val (24576 * t + 11099) (73728 * t + 33298) (by omega),
    s_val (73728 * t + 33298) (36864 * t + 16649) (by omega),
    s_val (36864 * t + 16649) (110592 * t + 49948) (by omega),
    s_val (110592 * t + 49948) (55296 * t + 24974) (by omega),
    s_val (55296 * t + 24974) (27648 * t + 12487) (by omega),
    s_val (27648 * t + 12487) (82944 * t + 37462) (by omega),
    s_val (82944 * t + 37462) (41472 * t + 18731) (by omega),
    s_val (41472 * t + 18731) (124416 * t + 56194) (by omega),
    s_val (124416 * t + 56194) (62208 * t + 28097) (by omega),
    s_val (62208 * t + 28097) (186624 * t + 84292) (by omega),
    s_val (186624 * t + 84292) (93312 * t + 42146) (by omega),
    s_val (93312 * t + 42146) (46656 * t + 21073) (by omega),
    s_val (46656 * t + 21073) (139968 * t + 63220) (by omega),
    s_val (139968 * t + 63220) (69984 * t + 31610) (by omega),
    s_val (69984 * t + 31610) (34992 * t + 15805) (by omega),
    s_val (34992 * t + 15805) (104976 * t + 47416) (by omega),
    s_val (104976 * t + 47416) (52488 * t + 23708) (by omega),
    s_val (52488 * t + 23708) (26244 * t + 11854) (by omega),
    s_val (26244 * t + 11854) (13122 * t + 5927) (by omega)]
  omega

lemma desc_7655 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7655) < 16384 * t + 7655 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7655) (49152 * t + 22966) (by omega),
    s_val (49152 * t + 22966) (24576 * t + 11483) (by omega),
    s_val (24576 * t + 11483) (73728 * t + 34450) (by omega),
    s_val (73728 * t + 34450) (36864 * t + 17225) (by omega),
    s_val (36864 * t + 17225) (110592 * t + 51676) (by omega),
    s_val (110592 * t + 51676) (55296 * t + 25838) (by omega),
    s_val (55296 * t + 25838) (27648 * t + 12919) (by omega),
    s_val (27648 * t + 12919) (82944 * t + 38758) (by omega),
    s_val (82944 * t + 38758) (41472 * t + 19379) (by omega),
    s_val (41472 * t + 19379) (124416 * t + 58138) (by omega),
    s_val (124416 * t + 58138) (62208 * t + 29069) (by omega),
    s_val (62208 * t + 29069) (186624 * t + 87208) (by omega),
    s_val (186624 * t + 87208) (93312 * t + 43604) (by omega),
    s_val (93312 * t + 43604) (46656 * t + 21802) (by omega),
    s_val (46656 * t + 21802) (23328 * t + 10901) (by omega),
    s_val (23328 * t + 10901) (69984 * t + 32704) (by omega),
    s_val (69984 * t + 32704) (34992 * t + 16352) (by omega),
    s_val (34992 * t + 16352) (17496 * t + 8176) (by omega),
    s_val (17496 * t + 8176) (8748 * t + 4088) (by omega)]
  omega

lemma desc_7911 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 7911) < 16384 * t + 7911 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7911) (49152 * t + 23734) (by omega),
    s_val (49152 * t + 23734) (24576 * t + 11867) (by omega),
    s_val (24576 * t + 11867) (73728 * t + 35602) (by omega),
    s_val (73728 * t + 35602) (36864 * t + 17801) (by omega),
    s_val (36864 * t + 17801) (110592 * t + 53404) (by omega),
    s_val (110592 * t + 53404) (55296 * t + 26702) (by omega),
    s_val (55296 * t + 26702) (27648 * t + 13351) (by omega),
    s_val (27648 * t + 13351) (82944 * t + 40054) (by omega),
    s_val (82944 * t + 40054) (41472 * t + 20027) (by omega),
    s_val (41472 * t + 20027) (124416 * t + 60082) (by omega),
    s_val (124416 * t + 60082) (62208 * t + 30041) (by omega),
    s_val (62208 * t + 30041) (186624 * t + 90124) (by omega),
    s_val (186624 * t + 90124) (93312 * t + 45062) (by omega),
    s_val (93312 * t + 45062) (46656 * t + 22531) (by omega),
    s_val (46656 * t + 22531) (139968 * t + 67594) (by omega),
    s_val (139968 * t + 67594) (69984 * t + 33797) (by omega),
    s_val (69984 * t + 33797) (209952 * t + 101392) (by omega),
    s_val (209952 * t + 101392) (104976 * t + 50696) (by omega),
    s_val (104976 * t + 50696) (52488 * t + 25348) (by omega),
    s_val (52488 * t + 25348) (26244 * t + 12674) (by omega),
    s_val (26244 * t + 12674) (13122 * t + 6337) (by omega)]
  omega

lemma desc_8159 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 8159) < 16384 * t + 8159 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8159) (49152 * t + 24478) (by omega),
    s_val (49152 * t + 24478) (24576 * t + 12239) (by omega),
    s_val (24576 * t + 12239) (73728 * t + 36718) (by omega),
    s_val (73728 * t + 36718) (36864 * t + 18359) (by omega),
    s_val (36864 * t + 18359) (110592 * t + 55078) (by omega),
    s_val (110592 * t + 55078) (55296 * t + 27539) (by omega),
    s_val (55296 * t + 27539) (165888 * t + 82618) (by omega),
    s_val (165888 * t + 82618) (82944 * t + 41309) (by omega),
    s_val (82944 * t + 41309) (248832 * t + 123928) (by omega),
    s_val (248832 * t + 123928) (124416 * t + 61964) (by omega),
    s_val (124416 * t + 61964) (62208 * t + 30982) (by omega),
    s_val (62208 * t + 30982) (31104 * t + 15491) (by omega),
    s_val (31104 * t + 15491) (93312 * t + 46474) (by omega),
    s_val (93312 * t + 46474) (46656 * t + 23237) (by omega),
    s_val (46656 * t + 23237) (139968 * t + 69712) (by omega),
    s_val (139968 * t + 69712) (69984 * t + 34856) (by omega),
    s_val (69984 * t + 34856) (34992 * t + 17428) (by omega),
    s_val (34992 * t + 17428) (17496 * t + 8714) (by omega),
    s_val (17496 * t + 8714) (8748 * t + 4357) (by omega)]
  omega

lemma desc_8423 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 8423) < 16384 * t + 8423 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8423) (49152 * t + 25270) (by omega),
    s_val (49152 * t + 25270) (24576 * t + 12635) (by omega),
    s_val (24576 * t + 12635) (73728 * t + 37906) (by omega),
    s_val (73728 * t + 37906) (36864 * t + 18953) (by omega),
    s_val (36864 * t + 18953) (110592 * t + 56860) (by omega),
    s_val (110592 * t + 56860) (55296 * t + 28430) (by omega),
    s_val (55296 * t + 28430) (27648 * t + 14215) (by omega),
    s_val (27648 * t + 14215) (82944 * t + 42646) (by omega),
    s_val (82944 * t + 42646) (41472 * t + 21323) (by omega),
    s_val (41472 * t + 21323) (124416 * t + 63970) (by omega),
    s_val (124416 * t + 63970) (62208 * t + 31985) (by omega),
    s_val (62208 * t + 31985) (186624 * t + 95956) (by omega),
    s_val (186624 * t + 95956) (93312 * t + 47978) (by omega),
    s_val (93312 * t + 47978) (46656 * t + 23989) (by omega),
    s_val (46656 * t + 23989) (139968 * t + 71968) (by omega),
    s_val (139968 * t + 71968) (69984 * t + 35984) (by omega),
    s_val (69984 * t + 35984) (34992 * t + 17992) (by omega),
    s_val (34992 * t + 17992) (17496 * t + 8996) (by omega),
    s_val (17496 * t + 8996) (8748 * t + 4498) (by omega)]
  omega

lemma desc_8447 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 8447) < 16384 * t + 8447 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8447) (49152 * t + 25342) (by omega),
    s_val (49152 * t + 25342) (24576 * t + 12671) (by omega),
    s_val (24576 * t + 12671) (73728 * t + 38014) (by omega),
    s_val (73728 * t + 38014) (36864 * t + 19007) (by omega),
    s_val (36864 * t + 19007) (110592 * t + 57022) (by omega),
    s_val (110592 * t + 57022) (55296 * t + 28511) (by omega),
    s_val (55296 * t + 28511) (165888 * t + 85534) (by omega),
    s_val (165888 * t + 85534) (82944 * t + 42767) (by omega),
    s_val (82944 * t + 42767) (248832 * t + 128302) (by omega),
    s_val (248832 * t + 128302) (124416 * t + 64151) (by omega),
    s_val (124416 * t + 64151) (373248 * t + 192454) (by omega),
    s_val (373248 * t + 192454) (186624 * t + 96227) (by omega),
    s_val (186624 * t + 96227) (559872 * t + 288682) (by omega),
    s_val (559872 * t + 288682) (279936 * t + 144341) (by omega),
    s_val (279936 * t + 144341) (839808 * t + 433024) (by omega),
    s_val (839808 * t + 433024) (419904 * t + 216512) (by omega),
    s_val (419904 * t + 216512) (209952 * t + 108256) (by omega),
    s_val (209952 * t + 108256) (104976 * t + 54128) (by omega),
    s_val (104976 * t + 54128) (52488 * t + 27064) (by omega),
    s_val (52488 * t + 27064) (26244 * t + 13532) (by omega),
    s_val (26244 * t + 13532) (13122 * t + 6766) (by omega)]
  omega

lemma desc_9211 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 9211) < 16384 * t + 9211 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9211) (49152 * t + 27634) (by omega),
    s_val (49152 * t + 27634) (24576 * t + 13817) (by omega),
    s_val (24576 * t + 13817) (73728 * t + 41452) (by omega),
    s_val (73728 * t + 41452) (36864 * t + 20726) (by omega),
    s_val (36864 * t + 20726) (18432 * t + 10363) (by omega),
    s_val (18432 * t + 10363) (55296 * t + 31090) (by omega),
    s_val (55296 * t + 31090) (27648 * t + 15545) (by omega),
    s_val (27648 * t + 15545) (82944 * t + 46636) (by omega),
    s_val (82944 * t + 46636) (41472 * t + 23318) (by omega),
    s_val (41472 * t + 23318) (20736 * t + 11659) (by omega),
    s_val (20736 * t + 11659) (62208 * t + 34978) (by omega),
    s_val (62208 * t + 34978) (31104 * t + 17489) (by omega),
    s_val (31104 * t + 17489) (93312 * t + 52468) (by omega),
    s_val (93312 * t + 52468) (46656 * t + 26234) (by omega),
    s_val (46656 * t + 26234) (23328 * t + 13117) (by omega),
    s_val (23328 * t + 13117) (69984 * t + 39352) (by omega),
    s_val (69984 * t + 39352) (34992 * t + 19676) (by omega),
    s_val (34992 * t + 19676) (17496 * t + 9838) (by omega),
    s_val (17496 * t + 9838) (8748 * t + 4919) (by omega)]
  omega

lemma desc_9979 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 9979) < 16384 * t + 9979 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9979) (49152 * t + 29938) (by omega),
    s_val (49152 * t + 29938) (24576 * t + 14969) (by omega),
    s_val (24576 * t + 14969) (73728 * t + 44908) (by omega),
    s_val (73728 * t + 44908) (36864 * t + 22454) (by omega),
    s_val (36864 * t + 22454) (18432 * t + 11227) (by omega),
    s_val (18432 * t + 11227) (55296 * t + 33682) (by omega),
    s_val (55296 * t + 33682) (27648 * t + 16841) (by omega),
    s_val (27648 * t + 16841) (82944 * t + 50524) (by omega),
    s_val (82944 * t + 50524) (41472 * t + 25262) (by omega),
    s_val (41472 * t + 25262) (20736 * t + 12631) (by omega),
    s_val (20736 * t + 12631) (62208 * t + 37894) (by omega),
    s_val (62208 * t + 37894) (31104 * t + 18947) (by omega),
    s_val (31104 * t + 18947) (93312 * t + 56842) (by omega),
    s_val (93312 * t + 56842) (46656 * t + 28421) (by omega),
    s_val (46656 * t + 28421) (139968 * t + 85264) (by omega),
    s_val (139968 * t + 85264) (69984 * t + 42632) (by omega),
    s_val (69984 * t + 42632) (34992 * t + 21316) (by omega),
    s_val (34992 * t + 21316) (17496 * t + 10658) (by omega),
    s_val (17496 * t + 10658) (8748 * t + 5329) (by omega)]
  omega

lemma desc_10207 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 10207) < 16384 * t + 10207 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10207) (49152 * t + 30622) (by omega),
    s_val (49152 * t + 30622) (24576 * t + 15311) (by omega),
    s_val (24576 * t + 15311) (73728 * t + 45934) (by omega),
    s_val (73728 * t + 45934) (36864 * t + 22967) (by omega),
    s_val (36864 * t + 22967) (110592 * t + 68902) (by omega),
    s_val (110592 * t + 68902) (55296 * t + 34451) (by omega),
    s_val (55296 * t + 34451) (165888 * t + 103354) (by omega),
    s_val (165888 * t + 103354) (82944 * t + 51677) (by omega),
    s_val (82944 * t + 51677) (248832 * t + 155032) (by omega),
    s_val (248832 * t + 155032) (124416 * t + 77516) (by omega),
    s_val (124416 * t + 77516) (62208 * t + 38758) (by omega),
    s_val (62208 * t + 38758) (31104 * t + 19379) (by omega),
    s_val (31104 * t + 19379) (93312 * t + 58138) (by omega),
    s_val (93312 * t + 58138) (46656 * t + 29069) (by omega),
    s_val (46656 * t + 29069) (139968 * t + 87208) (by omega),
    s_val (139968 * t + 87208) (69984 * t + 43604) (by omega),
    s_val (69984 * t + 43604) (34992 * t + 21802) (by omega),
    s_val (34992 * t + 21802) (17496 * t + 10901) (by omega),
    s_val (17496 * t + 10901) (52488 * t + 32704) (by omega),
    s_val (52488 * t + 32704) (26244 * t + 16352) (by omega),
    s_val (26244 * t + 16352) (13122 * t + 8176) (by omega)]
  omega

lemma desc_10223 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 10223) < 16384 * t + 10223 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10223) (49152 * t + 30670) (by omega),
    s_val (49152 * t + 30670) (24576 * t + 15335) (by omega),
    s_val (24576 * t + 15335) (73728 * t + 46006) (by omega),
    s_val (73728 * t + 46006) (36864 * t + 23003) (by omega),
    s_val (36864 * t + 23003) (110592 * t + 69010) (by omega),
    s_val (110592 * t + 69010) (55296 * t + 34505) (by omega),
    s_val (55296 * t + 34505) (165888 * t + 103516) (by omega),
    s_val (165888 * t + 103516) (82944 * t + 51758) (by omega),
    s_val (82944 * t + 51758) (41472 * t + 25879) (by omega),
    s_val (41472 * t + 25879) (124416 * t + 77638) (by omega),
    s_val (124416 * t + 77638) (62208 * t + 38819) (by omega),
    s_val (62208 * t + 38819) (186624 * t + 116458) (by omega),
    s_val (186624 * t + 116458) (93312 * t + 58229) (by omega),
    s_val (93312 * t + 58229) (279936 * t + 174688) (by omega),
    s_val (279936 * t + 174688) (139968 * t + 87344) (by omega),
    s_val (139968 * t + 87344) (69984 * t + 43672) (by omega),
    s_val (69984 * t + 43672) (34992 * t + 21836) (by omega),
    s_val (34992 * t + 21836) (17496 * t + 10918) (by omega),
    s_val (17496 * t + 10918) (8748 * t + 5459) (by omega)]
  omega

lemma desc_11231 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 11231) < 16384 * t + 11231 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11231) (49152 * t + 33694) (by omega),
    s_val (49152 * t + 33694) (24576 * t + 16847) (by omega),
    s_val (24576 * t + 16847) (73728 * t + 50542) (by omega),
    s_val (73728 * t + 50542) (36864 * t + 25271) (by omega),
    s_val (36864 * t + 25271) (110592 * t + 75814) (by omega),
    s_val (110592 * t + 75814) (55296 * t + 37907) (by omega),
    s_val (55296 * t + 37907) (165888 * t + 113722) (by omega),
    s_val (165888 * t + 113722) (82944 * t + 56861) (by omega),
    s_val (82944 * t + 56861) (248832 * t + 170584) (by omega),
    s_val (248832 * t + 170584) (124416 * t + 85292) (by omega),
    s_val (124416 * t + 85292) (62208 * t + 42646) (by omega),
    s_val (62208 * t + 42646) (31104 * t + 21323) (by omega),
    s_val (31104 * t + 21323) (93312 * t + 63970) (by omega),
    s_val (93312 * t + 63970) (46656 * t + 31985) (by omega),
    s_val (46656 * t + 31985) (139968 * t + 95956) (by omega),
    s_val (139968 * t + 95956) (69984 * t + 47978) (by omega),
    s_val (69984 * t + 47978) (34992 * t + 23989) (by omega),
    s_val (34992 * t + 23989) (104976 * t + 71968) (by omega),
    s_val (104976 * t + 71968) (52488 * t + 35984) (by omega),
    s_val (52488 * t + 35984) (26244 * t + 17992) (by omega),
    s_val (26244 * t + 17992) (13122 * t + 8996) (by omega)]
  omega

lemma desc_11259 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 11259) < 16384 * t + 11259 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11259) (49152 * t + 33778) (by omega),
    s_val (49152 * t + 33778) (24576 * t + 16889) (by omega),
    s_val (24576 * t + 16889) (73728 * t + 50668) (by omega),
    s_val (73728 * t + 50668) (36864 * t + 25334) (by omega),
    s_val (36864 * t + 25334) (18432 * t + 12667) (by omega),
    s_val (18432 * t + 12667) (55296 * t + 38002) (by omega),
    s_val (55296 * t + 38002) (27648 * t + 19001) (by omega),
    s_val (27648 * t + 19001) (82944 * t + 57004) (by omega),
    s_val (82944 * t + 57004) (41472 * t + 28502) (by omega),
    s_val (41472 * t + 28502) (20736 * t + 14251) (by omega),
    s_val (20736 * t + 14251) (62208 * t + 42754) (by omega),
    s_val (62208 * t + 42754) (31104 * t + 21377) (by omega),
    s_val (31104 * t + 21377) (93312 * t + 64132) (by omega),
    s_val (93312 * t + 64132) (46656 * t + 32066) (by omega),
    s_val (46656 * t + 32066) (23328 * t + 16033) (by omega),
    s_val (23328 * t + 16033) (69984 * t + 48100) (by omega),
    s_val (69984 * t + 48100) (34992 * t + 24050) (by omega),
    s_val (34992 * t + 24050) (17496 * t + 12025) (by omega),
    s_val (17496 * t + 12025) (52488 * t + 36076) (by omega),
    s_val (52488 * t + 36076) (26244 * t + 18038) (by omega),
    s_val (26244 * t + 18038) (13122 * t + 9019) (by omega)]
  omega

lemma desc_11743 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 11743) < 16384 * t + 11743 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11743) (49152 * t + 35230) (by omega),
    s_val (49152 * t + 35230) (24576 * t + 17615) (by omega),
    s_val (24576 * t + 17615) (73728 * t + 52846) (by omega),
    s_val (73728 * t + 52846) (36864 * t + 26423) (by omega),
    s_val (36864 * t + 26423) (110592 * t + 79270) (by omega),
    s_val (110592 * t + 79270) (55296 * t + 39635) (by omega),
    s_val (55296 * t + 39635) (165888 * t + 118906) (by omega),
    s_val (165888 * t + 118906) (82944 * t + 59453) (by omega),
    s_val (82944 * t + 59453) (248832 * t + 178360) (by omega),
    s_val (248832 * t + 178360) (124416 * t + 89180) (by omega),
    s_val (124416 * t + 89180) (62208 * t + 44590) (by omega),
    s_val (62208 * t + 44590) (31104 * t + 22295) (by omega),
    s_val (31104 * t + 22295) (93312 * t + 66886) (by omega),
    s_val (93312 * t + 66886) (46656 * t + 33443) (by omega),
    s_val (46656 * t + 33443) (139968 * t + 100330) (by omega),
    s_val (139968 * t + 100330) (69984 * t + 50165) (by omega),
    s_val (69984 * t + 50165) (209952 * t + 150496) (by omega),
    s_val (209952 * t + 150496) (104976 * t + 75248) (by omega),
    s_val (104976 * t + 75248) (52488 * t + 37624) (by omega),
    s_val (52488 * t + 37624) (26244 * t + 18812) (by omega),
    s_val (26244 * t + 18812) (13122 * t + 9406) (by omega)]
  omega

lemma desc_11751 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 11751) < 16384 * t + 11751 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11751) (49152 * t + 35254) (by omega),
    s_val (49152 * t + 35254) (24576 * t + 17627) (by omega),
    s_val (24576 * t + 17627) (73728 * t + 52882) (by omega),
    s_val (73728 * t + 52882) (36864 * t + 26441) (by omega),
    s_val (36864 * t + 26441) (110592 * t + 79324) (by omega),
    s_val (110592 * t + 79324) (55296 * t + 39662) (by omega),
    s_val (55296 * t + 39662) (27648 * t + 19831) (by omega),
    s_val (27648 * t + 19831) (82944 * t + 59494) (by omega),
    s_val (82944 * t + 59494) (41472 * t + 29747) (by omega),
    s_val (41472 * t + 29747) (124416 * t + 89242) (by omega),
    s_val (124416 * t + 89242) (62208 * t + 44621) (by omega),
    s_val (62208 * t + 44621) (186624 * t + 133864) (by omega),
    s_val (186624 * t + 133864) (93312 * t + 66932) (by omega),
    s_val (93312 * t + 66932) (46656 * t + 33466) (by omega),
    s_val (46656 * t + 33466) (23328 * t + 16733) (by omega),
    s_val (23328 * t + 16733) (69984 * t + 50200) (by omega),
    s_val (69984 * t + 50200) (34992 * t + 25100) (by omega),
    s_val (34992 * t + 25100) (17496 * t + 12550) (by omega),
    s_val (17496 * t + 12550) (8748 * t + 6275) (by omega)]
  omega

lemma desc_12027 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12027) < 16384 * t + 12027 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12027) (49152 * t + 36082) (by omega),
    s_val (49152 * t + 36082) (24576 * t + 18041) (by omega),
    s_val (24576 * t + 18041) (73728 * t + 54124) (by omega),
    s_val (73728 * t + 54124) (36864 * t + 27062) (by omega),
    s_val (36864 * t + 27062) (18432 * t + 13531) (by omega),
    s_val (18432 * t + 13531) (55296 * t + 40594) (by omega),
    s_val (55296 * t + 40594) (27648 * t + 20297) (by omega),
    s_val (27648 * t + 20297) (82944 * t + 60892) (by omega),
    s_val (82944 * t + 60892) (41472 * t + 30446) (by omega),
    s_val (41472 * t + 30446) (20736 * t + 15223) (by omega),
    s_val (20736 * t + 15223) (62208 * t + 45670) (by omega),
    s_val (62208 * t + 45670) (31104 * t + 22835) (by omega),
    s_val (31104 * t + 22835) (93312 * t + 68506) (by omega),
    s_val (93312 * t + 68506) (46656 * t + 34253) (by omega),
    s_val (46656 * t + 34253) (139968 * t + 102760) (by omega),
    s_val (139968 * t + 102760) (69984 * t + 51380) (by omega),
    s_val (69984 * t + 51380) (34992 * t + 25690) (by omega),
    s_val (34992 * t + 25690) (17496 * t + 12845) (by omega),
    s_val (17496 * t + 12845) (52488 * t + 38536) (by omega),
    s_val (52488 * t + 38536) (26244 * t + 19268) (by omega),
    s_val (26244 * t + 19268) (13122 * t + 9634) (by omega)]
  omega

lemma desc_12255 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12255) < 16384 * t + 12255 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12255) (49152 * t + 36766) (by omega),
    s_val (49152 * t + 36766) (24576 * t + 18383) (by omega),
    s_val (24576 * t + 18383) (73728 * t + 55150) (by omega),
    s_val (73728 * t + 55150) (36864 * t + 27575) (by omega),
    s_val (36864 * t + 27575) (110592 * t + 82726) (by omega),
    s_val (110592 * t + 82726) (55296 * t + 41363) (by omega),
    s_val (55296 * t + 41363) (165888 * t + 124090) (by omega),
    s_val (165888 * t + 124090) (82944 * t + 62045) (by omega),
    s_val (82944 * t + 62045) (248832 * t + 186136) (by omega),
    s_val (248832 * t + 186136) (124416 * t + 93068) (by omega),
    s_val (124416 * t + 93068) (62208 * t + 46534) (by omega),
    s_val (62208 * t + 46534) (31104 * t + 23267) (by omega),
    s_val (31104 * t + 23267) (93312 * t + 69802) (by omega),
    s_val (93312 * t + 69802) (46656 * t + 34901) (by omega),
    s_val (46656 * t + 34901) (139968 * t + 104704) (by omega),
    s_val (139968 * t + 104704) (69984 * t + 52352) (by omega),
    s_val (69984 * t + 52352) (34992 * t + 26176) (by omega),
    s_val (34992 * t + 26176) (17496 * t + 13088) (by omega),
    s_val (17496 * t + 13088) (8748 * t + 6544) (by omega)]
  omega

lemma desc_12271 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12271) < 16384 * t + 12271 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12271) (49152 * t + 36814) (by omega),
    s_val (49152 * t + 36814) (24576 * t + 18407) (by omega),
    s_val (24576 * t + 18407) (73728 * t + 55222) (by omega),
    s_val (73728 * t + 55222) (36864 * t + 27611) (by omega),
    s_val (36864 * t + 27611) (110592 * t + 82834) (by omega),
    s_val (110592 * t + 82834) (55296 * t + 41417) (by omega),
    s_val (55296 * t + 41417) (165888 * t + 124252) (by omega),
    s_val (165888 * t + 124252) (82944 * t + 62126) (by omega),
    s_val (82944 * t + 62126) (41472 * t + 31063) (by omega),
    s_val (41472 * t + 31063) (124416 * t + 93190) (by omega),
    s_val (124416 * t + 93190) (62208 * t + 46595) (by omega),
    s_val (62208 * t + 46595) (186624 * t + 139786) (by omega),
    s_val (186624 * t + 139786) (93312 * t + 69893) (by omega),
    s_val (93312 * t + 69893) (279936 * t + 209680) (by omega),
    s_val (279936 * t + 209680) (139968 * t + 104840) (by omega),
    s_val (139968 * t + 104840) (69984 * t + 52420) (by omega),
    s_val (69984 * t + 52420) (34992 * t + 26210) (by omega),
    s_val (34992 * t + 26210) (17496 * t + 13105) (by omega),
    s_val (17496 * t + 13105) (52488 * t + 39316) (by omega),
    s_val (52488 * t + 39316) (26244 * t + 19658) (by omega),
    s_val (26244 * t + 19658) (13122 * t + 9829) (by omega)]
  omega

lemma desc_12283 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12283) < 16384 * t + 12283 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12283) (49152 * t + 36850) (by omega),
    s_val (49152 * t + 36850) (24576 * t + 18425) (by omega),
    s_val (24576 * t + 18425) (73728 * t + 55276) (by omega),
    s_val (73728 * t + 55276) (36864 * t + 27638) (by omega),
    s_val (36864 * t + 27638) (18432 * t + 13819) (by omega),
    s_val (18432 * t + 13819) (55296 * t + 41458) (by omega),
    s_val (55296 * t + 41458) (27648 * t + 20729) (by omega),
    s_val (27648 * t + 20729) (82944 * t + 62188) (by omega),
    s_val (82944 * t + 62188) (41472 * t + 31094) (by omega),
    s_val (41472 * t + 31094) (20736 * t + 15547) (by omega),
    s_val (20736 * t + 15547) (62208 * t + 46642) (by omega),
    s_val (62208 * t + 46642) (31104 * t + 23321) (by omega),
    s_val (31104 * t + 23321) (93312 * t + 69964) (by omega),
    s_val (93312 * t + 69964) (46656 * t + 34982) (by omega),
    s_val (46656 * t + 34982) (23328 * t + 17491) (by omega),
    s_val (23328 * t + 17491) (69984 * t + 52474) (by omega),
    s_val (69984 * t + 52474) (34992 * t + 26237) (by omega),
    s_val (34992 * t + 26237) (104976 * t + 78712) (by omega),
    s_val (104976 * t + 78712) (52488 * t + 39356) (by omega),
    s_val (52488 * t + 39356) (26244 * t + 19678) (by omega),
    s_val (26244 * t + 19678) (13122 * t + 9839) (by omega)]
  omega

lemma desc_12519 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 12519) < 16384 * t + 12519 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12519) (49152 * t + 37558) (by omega),
    s_val (49152 * t + 37558) (24576 * t + 18779) (by omega),
    s_val (24576 * t + 18779) (73728 * t + 56338) (by omega),
    s_val (73728 * t + 56338) (36864 * t + 28169) (by omega),
    s_val (36864 * t + 28169) (110592 * t + 84508) (by omega),
    s_val (110592 * t + 84508) (55296 * t + 42254) (by omega),
    s_val (55296 * t + 42254) (27648 * t + 21127) (by omega),
    s_val (27648 * t + 21127) (82944 * t + 63382) (by omega),
    s_val (82944 * t + 63382) (41472 * t + 31691) (by omega),
    s_val (41472 * t + 31691) (124416 * t + 95074) (by omega),
    s_val (124416 * t + 95074) (62208 * t + 47537) (by omega),
    s_val (62208 * t + 47537) (186624 * t + 142612) (by omega),
    s_val (186624 * t + 142612) (93312 * t + 71306) (by omega),
    s_val (93312 * t + 71306) (46656 * t + 35653) (by omega),
    s_val (46656 * t + 35653) (139968 * t + 106960) (by omega),
    s_val (139968 * t + 106960) (69984 * t + 53480) (by omega),
    s_val (69984 * t + 53480) (34992 * t + 26740) (by omega),
    s_val (34992 * t + 26740) (17496 * t + 13370) (by omega),
    s_val (17496 * t + 13370) (8748 * t + 6685) (by omega)]
  omega

lemma desc_13051 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13051) < 16384 * t + 13051 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13051) (49152 * t + 39154) (by omega),
    s_val (49152 * t + 39154) (24576 * t + 19577) (by omega),
    s_val (24576 * t + 19577) (73728 * t + 58732) (by omega),
    s_val (73728 * t + 58732) (36864 * t + 29366) (by omega),
    s_val (36864 * t + 29366) (18432 * t + 14683) (by omega),
    s_val (18432 * t + 14683) (55296 * t + 44050) (by omega),
    s_val (55296 * t + 44050) (27648 * t + 22025) (by omega),
    s_val (27648 * t + 22025) (82944 * t + 66076) (by omega),
    s_val (82944 * t + 66076) (41472 * t + 33038) (by omega),
    s_val (41472 * t + 33038) (20736 * t + 16519) (by omega),
    s_val (20736 * t + 16519) (62208 * t + 49558) (by omega),
    s_val (62208 * t + 49558) (31104 * t + 24779) (by omega),
    s_val (31104 * t + 24779) (93312 * t + 74338) (by omega),
    s_val (93312 * t + 74338) (46656 * t + 37169) (by omega),
    s_val (46656 * t + 37169) (139968 * t + 111508) (by omega),
    s_val (139968 * t + 111508) (69984 * t + 55754) (by omega),
    s_val (69984 * t + 55754) (34992 * t + 27877) (by omega),
    s_val (34992 * t + 27877) (104976 * t + 83632) (by omega),
    s_val (104976 * t + 83632) (52488 * t + 41816) (by omega),
    s_val (52488 * t + 41816) (26244 * t + 20908) (by omega),
    s_val (26244 * t + 20908) (13122 * t + 10454) (by omega)]
  omega

lemma desc_13295 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13295) < 16384 * t + 13295 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13295) (49152 * t + 39886) (by omega),
    s_val (49152 * t + 39886) (24576 * t + 19943) (by omega),
    s_val (24576 * t + 19943) (73728 * t + 59830) (by omega),
    s_val (73728 * t + 59830) (36864 * t + 29915) (by omega),
    s_val (36864 * t + 29915) (110592 * t + 89746) (by omega),
    s_val (110592 * t + 89746) (55296 * t + 44873) (by omega),
    s_val (55296 * t + 44873) (165888 * t + 134620) (by omega),
    s_val (165888 * t + 134620) (82944 * t + 67310) (by omega),
    s_val (82944 * t + 67310) (41472 * t + 33655) (by omega),
    s_val (41472 * t + 33655) (124416 * t + 100966) (by omega),
    s_val (124416 * t + 100966) (62208 * t + 50483) (by omega),
    s_val (62208 * t + 50483) (186624 * t + 151450) (by omega),
    s_val (186624 * t + 151450) (93312 * t + 75725) (by omega),
    s_val (93312 * t + 75725) (279936 * t + 227176) (by omega),
    s_val (279936 * t + 227176) (139968 * t + 113588) (by omega),
    s_val (139968 * t + 113588) (69984 * t + 56794) (by omega),
    s_val (69984 * t + 56794) (34992 * t + 28397) (by omega),
    s_val (34992 * t + 28397) (104976 * t + 85192) (by omega),
    s_val (104976 * t + 85192) (52488 * t + 42596) (by omega),
    s_val (52488 * t + 42596) (26244 * t + 21298) (by omega),
    s_val (26244 * t + 21298) (13122 * t + 10649) (by omega)]
  omega

lemma desc_13307 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13307) < 16384 * t + 13307 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13307) (49152 * t + 39922) (by omega),
    s_val (49152 * t + 39922) (24576 * t + 19961) (by omega),
    s_val (24576 * t + 19961) (73728 * t + 59884) (by omega),
    s_val (73728 * t + 59884) (36864 * t + 29942) (by omega),
    s_val (36864 * t + 29942) (18432 * t + 14971) (by omega),
    s_val (18432 * t + 14971) (55296 * t + 44914) (by omega),
    s_val (55296 * t + 44914) (27648 * t + 22457) (by omega),
    s_val (27648 * t + 22457) (82944 * t + 67372) (by omega),
    s_val (82944 * t + 67372) (41472 * t + 33686) (by omega),
    s_val (41472 * t + 33686) (20736 * t + 16843) (by omega),
    s_val (20736 * t + 16843) (62208 * t + 50530) (by omega),
    s_val (62208 * t + 50530) (31104 * t + 25265) (by omega),
    s_val (31104 * t + 25265) (93312 * t + 75796) (by omega),
    s_val (93312 * t + 75796) (46656 * t + 37898) (by omega),
    s_val (46656 * t + 37898) (23328 * t + 18949) (by omega),
    s_val (23328 * t + 18949) (69984 * t + 56848) (by omega),
    s_val (69984 * t + 56848) (34992 * t + 28424) (by omega),
    s_val (34992 * t + 28424) (17496 * t + 14212) (by omega),
    s_val (17496 * t + 14212) (8748 * t + 7106) (by omega)]
  omega

lemma desc_13563 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13563) < 16384 * t + 13563 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13563) (49152 * t + 40690) (by omega),
    s_val (49152 * t + 40690) (24576 * t + 20345) (by omega),
    s_val (24576 * t + 20345) (73728 * t + 61036) (by omega),
    s_val (73728 * t + 61036) (36864 * t + 30518) (by omega),
    s_val (36864 * t + 30518) (18432 * t + 15259) (by omega),
    s_val (18432 * t + 15259) (55296 * t + 45778) (by omega),
    s_val (55296 * t + 45778) (27648 * t + 22889) (by omega),
    s_val (27648 * t + 22889) (82944 * t + 68668) (by omega),
    s_val (82944 * t + 68668) (41472 * t + 34334) (by omega),
    s_val (41472 * t + 34334) (20736 * t + 17167) (by omega),
    s_val (20736 * t + 17167) (62208 * t + 51502) (by omega),
    s_val (62208 * t + 51502) (31104 * t + 25751) (by omega),
    s_val (31104 * t + 25751) (93312 * t + 77254) (by omega),
    s_val (93312 * t + 77254) (46656 * t + 38627) (by omega),
    s_val (46656 * t + 38627) (139968 * t + 115882) (by omega),
    s_val (139968 * t + 115882) (69984 * t + 57941) (by omega),
    s_val (69984 * t + 57941) (209952 * t + 173824) (by omega),
    s_val (209952 * t + 173824) (104976 * t + 86912) (by omega),
    s_val (104976 * t + 86912) (52488 * t + 43456) (by omega),
    s_val (52488 * t + 43456) (26244 * t + 21728) (by omega),
    s_val (26244 * t + 21728) (13122 * t + 10864) (by omega)]
  omega

lemma desc_13799 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13799) < 16384 * t + 13799 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13799) (49152 * t + 41398) (by omega),
    s_val (49152 * t + 41398) (24576 * t + 20699) (by omega),
    s_val (24576 * t + 20699) (73728 * t + 62098) (by omega),
    s_val (73728 * t + 62098) (36864 * t + 31049) (by omega),
    s_val (36864 * t + 31049) (110592 * t + 93148) (by omega),
    s_val (110592 * t + 93148) (55296 * t + 46574) (by omega),
    s_val (55296 * t + 46574) (27648 * t + 23287) (by omega),
    s_val (27648 * t + 23287) (82944 * t + 69862) (by omega),
    s_val (82944 * t + 69862) (41472 * t + 34931) (by omega),
    s_val (41472 * t + 34931) (124416 * t + 104794) (by omega),
    s_val (124416 * t + 104794) (62208 * t + 52397) (by omega),
    s_val (62208 * t + 52397) (186624 * t + 157192) (by omega),
    s_val (186624 * t + 157192) (93312 * t + 78596) (by omega),
    s_val (93312 * t + 78596) (46656 * t + 39298) (by omega),
    s_val (46656 * t + 39298) (23328 * t + 19649) (by omega),
    s_val (23328 * t + 19649) (69984 * t + 58948) (by omega),
    s_val (69984 * t + 58948) (34992 * t + 29474) (by omega),
    s_val (34992 * t + 29474) (17496 * t + 14737) (by omega),
    s_val (17496 * t + 14737) (52488 * t + 44212) (by omega),
    s_val (52488 * t + 44212) (26244 * t + 22106) (by omega),
    s_val (26244 * t + 22106) (13122 * t + 11053) (by omega)]
  omega

lemma desc_13807 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 13807) < 16384 * t + 13807 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13807) (49152 * t + 41422) (by omega),
    s_val (49152 * t + 41422) (24576 * t + 20711) (by omega),
    s_val (24576 * t + 20711) (73728 * t + 62134) (by omega),
    s_val (73728 * t + 62134) (36864 * t + 31067) (by omega),
    s_val (36864 * t + 31067) (110592 * t + 93202) (by omega),
    s_val (110592 * t + 93202) (55296 * t + 46601) (by omega),
    s_val (55296 * t + 46601) (165888 * t + 139804) (by omega),
    s_val (165888 * t + 139804) (82944 * t + 69902) (by omega),
    s_val (82944 * t + 69902) (41472 * t + 34951) (by omega),
    s_val (41472 * t + 34951) (124416 * t + 104854) (by omega),
    s_val (124416 * t + 104854) (62208 * t + 52427) (by omega),
    s_val (62208 * t + 52427) (186624 * t + 157282) (by omega),
    s_val (186624 * t + 157282) (93312 * t + 78641) (by omega),
    s_val (93312 * t + 78641) (279936 * t + 235924) (by omega),
    s_val (279936 * t + 235924) (139968 * t + 117962) (by omega),
    s_val (139968 * t + 117962) (69984 * t + 58981) (by omega),
    s_val (69984 * t + 58981) (209952 * t + 176944) (by omega),
    s_val (209952 * t + 176944) (104976 * t + 88472) (by omega),
    s_val (104976 * t + 88472) (52488 * t + 44236) (by omega),
    s_val (52488 * t + 44236) (26244 * t + 22118) (by omega),
    s_val (26244 * t + 22118) (13122 * t + 11059) (by omega)]
  omega

lemma desc_14063 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 14063) < 16384 * t + 14063 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14063) (49152 * t + 42190) (by omega),
    s_val (49152 * t + 42190) (24576 * t + 21095) (by omega),
    s_val (24576 * t + 21095) (73728 * t + 63286) (by omega),
    s_val (73728 * t + 63286) (36864 * t + 31643) (by omega),
    s_val (36864 * t + 31643) (110592 * t + 94930) (by omega),
    s_val (110592 * t + 94930) (55296 * t + 47465) (by omega),
    s_val (55296 * t + 47465) (165888 * t + 142396) (by omega),
    s_val (165888 * t + 142396) (82944 * t + 71198) (by omega),
    s_val (82944 * t + 71198) (41472 * t + 35599) (by omega),
    s_val (41472 * t + 35599) (124416 * t + 106798) (by omega),
    s_val (124416 * t + 106798) (62208 * t + 53399) (by omega),
    s_val (62208 * t + 53399) (186624 * t + 160198) (by omega),
    s_val (186624 * t + 160198) (93312 * t + 80099) (by omega),
    s_val (93312 * t + 80099) (279936 * t + 240298) (by omega),
    s_val (279936 * t + 240298) (139968 * t + 120149) (by omega),
    s_val (139968 * t + 120149) (419904 * t + 360448) (by omega),
    s_val (419904 * t + 360448) (209952 * t + 180224) (by omega),
    s_val (209952 * t + 180224) (104976 * t + 90112) (by omega),
    s_val (104976 * t + 90112) (52488 * t + 45056) (by omega),
    s_val (52488 * t + 45056) (26244 * t + 22528) (by omega),
    s_val (26244 * t + 22528) (13122 * t + 11264) (by omega)]
  omega

lemma desc_14075 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 14075) < 16384 * t + 14075 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14075) (49152 * t + 42226) (by omega),
    s_val (49152 * t + 42226) (24576 * t + 21113) (by omega),
    s_val (24576 * t + 21113) (73728 * t + 63340) (by omega),
    s_val (73728 * t + 63340) (36864 * t + 31670) (by omega),
    s_val (36864 * t + 31670) (18432 * t + 15835) (by omega),
    s_val (18432 * t + 15835) (55296 * t + 47506) (by omega),
    s_val (55296 * t + 47506) (27648 * t + 23753) (by omega),
    s_val (27648 * t + 23753) (82944 * t + 71260) (by omega),
    s_val (82944 * t + 71260) (41472 * t + 35630) (by omega),
    s_val (41472 * t + 35630) (20736 * t + 17815) (by omega),
    s_val (20736 * t + 17815) (62208 * t + 53446) (by omega),
    s_val (62208 * t + 53446) (31104 * t + 26723) (by omega),
    s_val (31104 * t + 26723) (93312 * t + 80170) (by omega),
    s_val (93312 * t + 80170) (46656 * t + 40085) (by omega),
    s_val (46656 * t + 40085) (139968 * t + 120256) (by omega),
    s_val (139968 * t + 120256) (69984 * t + 60128) (by omega),
    s_val (69984 * t + 60128) (34992 * t + 30064) (by omega),
    s_val (34992 * t + 30064) (17496 * t + 15032) (by omega),
    s_val (17496 * t + 15032) (8748 * t + 7516) (by omega)]
  omega

lemma desc_14319 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 14319) < 16384 * t + 14319 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14319) (49152 * t + 42958) (by omega),
    s_val (49152 * t + 42958) (24576 * t + 21479) (by omega),
    s_val (24576 * t + 21479) (73728 * t + 64438) (by omega),
    s_val (73728 * t + 64438) (36864 * t + 32219) (by omega),
    s_val (36864 * t + 32219) (110592 * t + 96658) (by omega),
    s_val (110592 * t + 96658) (55296 * t + 48329) (by omega),
    s_val (55296 * t + 48329) (165888 * t + 144988) (by omega),
    s_val (165888 * t + 144988) (82944 * t + 72494) (by omega),
    s_val (82944 * t + 72494) (41472 * t + 36247) (by omega),
    s_val (41472 * t + 36247) (124416 * t + 108742) (by omega),
    s_val (124416 * t + 108742) (62208 * t + 54371) (by omega),
    s_val (62208 * t + 54371) (186624 * t + 163114) (by omega),
    s_val (186624 * t + 163114) (93312 * t + 81557) (by omega),
    s_val (93312 * t + 81557) (279936 * t + 244672) (by omega),
    s_val (279936 * t + 244672) (139968 * t + 122336) (by omega),
    s_val (139968 * t + 122336) (69984 * t + 61168) (by omega),
    s_val (69984 * t + 61168) (34992 * t + 30584) (by omega),
    s_val (34992 * t + 30584) (17496 * t + 15292) (by omega),
    s_val (17496 * t + 15292) (8748 * t + 7646) (by omega)]
  omega

lemma desc_14567 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 14567) < 16384 * t + 14567 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14567) (49152 * t + 43702) (by omega),
    s_val (49152 * t + 43702) (24576 * t + 21851) (by omega),
    s_val (24576 * t + 21851) (73728 * t + 65554) (by omega),
    s_val (73728 * t + 65554) (36864 * t + 32777) (by omega),
    s_val (36864 * t + 32777) (110592 * t + 98332) (by omega),
    s_val (110592 * t + 98332) (55296 * t + 49166) (by omega),
    s_val (55296 * t + 49166) (27648 * t + 24583) (by omega),
    s_val (27648 * t + 24583) (82944 * t + 73750) (by omega),
    s_val (82944 * t + 73750) (41472 * t + 36875) (by omega),
    s_val (41472 * t + 36875) (124416 * t + 110626) (by omega),
    s_val (124416 * t + 110626) (62208 * t + 55313) (by omega),
    s_val (62208 * t + 55313) (186624 * t + 165940) (by omega),
    s_val (186624 * t + 165940) (93312 * t + 82970) (by omega),
    s_val (93312 * t + 82970) (46656 * t + 41485) (by omega),
    s_val (46656 * t + 41485) (139968 * t + 124456) (by omega),
    s_val (139968 * t + 124456) (69984 * t + 62228) (by omega),
    s_val (69984 * t + 62228) (34992 * t + 31114) (by omega),
    s_val (34992 * t + 31114) (17496 * t + 15557) (by omega),
    s_val (17496 * t + 15557) (52488 * t + 46672) (by omega),
    s_val (52488 * t + 46672) (26244 * t + 23336) (by omega),
    s_val (26244 * t + 23336) (13122 * t + 11668) (by omega)]
  omega

lemma desc_14823 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 14823) < 16384 * t + 14823 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14823) (49152 * t + 44470) (by omega),
    s_val (49152 * t + 44470) (24576 * t + 22235) (by omega),
    s_val (24576 * t + 22235) (73728 * t + 66706) (by omega),
    s_val (73728 * t + 66706) (36864 * t + 33353) (by omega),
    s_val (36864 * t + 33353) (110592 * t + 100060) (by omega),
    s_val (110592 * t + 100060) (55296 * t + 50030) (by omega),
    s_val (55296 * t + 50030) (27648 * t + 25015) (by omega),
    s_val (27648 * t + 25015) (82944 * t + 75046) (by omega),
    s_val (82944 * t + 75046) (41472 * t + 37523) (by omega),
    s_val (41472 * t + 37523) (124416 * t + 112570) (by omega),
    s_val (124416 * t + 112570) (62208 * t + 56285) (by omega),
    s_val (62208 * t + 56285) (186624 * t + 168856) (by omega),
    s_val (186624 * t + 168856) (93312 * t + 84428) (by omega),
    s_val (93312 * t + 84428) (46656 * t + 42214) (by omega),
    s_val (46656 * t + 42214) (23328 * t + 21107) (by omega),
    s_val (23328 * t + 21107) (69984 * t + 63322) (by omega),
    s_val (69984 * t + 63322) (34992 * t + 31661) (by omega),
    s_val (34992 * t + 31661) (104976 * t + 94984) (by omega),
    s_val (104976 * t + 94984) (52488 * t + 47492) (by omega),
    s_val (52488 * t + 47492) (26244 * t + 23746) (by omega),
    s_val (26244 * t + 23746) (13122 * t + 11873) (by omega)]
  omega

lemma desc_15591 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 15591) < 16384 * t + 15591 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15591) (49152 * t + 46774) (by omega),
    s_val (49152 * t + 46774) (24576 * t + 23387) (by omega),
    s_val (24576 * t + 23387) (73728 * t + 70162) (by omega),
    s_val (73728 * t + 70162) (36864 * t + 35081) (by omega),
    s_val (36864 * t + 35081) (110592 * t + 105244) (by omega),
    s_val (110592 * t + 105244) (55296 * t + 52622) (by omega),
    s_val (55296 * t + 52622) (27648 * t + 26311) (by omega),
    s_val (27648 * t + 26311) (82944 * t + 78934) (by omega),
    s_val (82944 * t + 78934) (41472 * t + 39467) (by omega),
    s_val (41472 * t + 39467) (124416 * t + 118402) (by omega),
    s_val (124416 * t + 118402) (62208 * t + 59201) (by omega),
    s_val (62208 * t + 59201) (186624 * t + 177604) (by omega),
    s_val (186624 * t + 177604) (93312 * t + 88802) (by omega),
    s_val (93312 * t + 88802) (46656 * t + 44401) (by omega),
    s_val (46656 * t + 44401) (139968 * t + 133204) (by omega),
    s_val (139968 * t + 133204) (69984 * t + 66602) (by omega),
    s_val (69984 * t + 66602) (34992 * t + 33301) (by omega),
    s_val (34992 * t + 33301) (104976 * t + 99904) (by omega),
    s_val (104976 * t + 99904) (52488 * t + 49952) (by omega),
    s_val (52488 * t + 49952) (26244 * t + 24976) (by omega),
    s_val (26244 * t + 24976) (13122 * t + 12488) (by omega)]
  omega

lemma desc_15847 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 15847) < 16384 * t + 15847 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15847) (49152 * t + 47542) (by omega),
    s_val (49152 * t + 47542) (24576 * t + 23771) (by omega),
    s_val (24576 * t + 23771) (73728 * t + 71314) (by omega),
    s_val (73728 * t + 71314) (36864 * t + 35657) (by omega),
    s_val (36864 * t + 35657) (110592 * t + 106972) (by omega),
    s_val (110592 * t + 106972) (55296 * t + 53486) (by omega),
    s_val (55296 * t + 53486) (27648 * t + 26743) (by omega),
    s_val (27648 * t + 26743) (82944 * t + 80230) (by omega),
    s_val (82944 * t + 80230) (41472 * t + 40115) (by omega),
    s_val (41472 * t + 40115) (124416 * t + 120346) (by omega),
    s_val (124416 * t + 120346) (62208 * t + 60173) (by omega),
    s_val (62208 * t + 60173) (186624 * t + 180520) (by omega),
    s_val (186624 * t + 180520) (93312 * t + 90260) (by omega),
    s_val (93312 * t + 90260) (46656 * t + 45130) (by omega),
    s_val (46656 * t + 45130) (23328 * t + 22565) (by omega),
    s_val (23328 * t + 22565) (69984 * t + 67696) (by omega),
    s_val (69984 * t + 67696) (34992 * t + 33848) (by omega),
    s_val (34992 * t + 33848) (17496 * t + 16924) (by omega),
    s_val (17496 * t + 16924) (8748 * t + 8462) (by omega)]
  omega

lemma desc_16103 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 16103) < 16384 * t + 16103 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 16103) (49152 * t + 48310) (by omega),
    s_val (49152 * t + 48310) (24576 * t + 24155) (by omega),
    s_val (24576 * t + 24155) (73728 * t + 72466) (by omega),
    s_val (73728 * t + 72466) (36864 * t + 36233) (by omega),
    s_val (36864 * t + 36233) (110592 * t + 108700) (by omega),
    s_val (110592 * t + 108700) (55296 * t + 54350) (by omega),
    s_val (55296 * t + 54350) (27648 * t + 27175) (by omega),
    s_val (27648 * t + 27175) (82944 * t + 81526) (by omega),
    s_val (82944 * t + 81526) (41472 * t + 40763) (by omega),
    s_val (41472 * t + 40763) (124416 * t + 122290) (by omega),
    s_val (124416 * t + 122290) (62208 * t + 61145) (by omega),
    s_val (62208 * t + 61145) (186624 * t + 183436) (by omega),
    s_val (186624 * t + 183436) (93312 * t + 91718) (by omega),
    s_val (93312 * t + 91718) (46656 * t + 45859) (by omega),
    s_val (46656 * t + 45859) (139968 * t + 137578) (by omega),
    s_val (139968 * t + 137578) (69984 * t + 68789) (by omega),
    s_val (69984 * t + 68789) (209952 * t + 206368) (by omega),
    s_val (209952 * t + 206368) (104976 * t + 103184) (by omega),
    s_val (104976 * t + 103184) (52488 * t + 51592) (by omega),
    s_val (52488 * t + 51592) (26244 * t + 25796) (by omega),
    s_val (26244 * t + 25796) (13122 * t + 12898) (by omega)]
  omega

lemma desc_16351 (t : ℕ) : ∃ k : ℕ, collatzStep^[k] (16384 * t + 16351) < 16384 * t + 16351 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 16351) (49152 * t + 49054) (by omega),
    s_val (49152 * t + 49054) (24576 * t + 24527) (by omega),
    s_val (24576 * t + 24527) (73728 * t + 73582) (by omega),
    s_val (73728 * t + 73582) (36864 * t + 36791) (by omega),
    s_val (36864 * t + 36791) (110592 * t + 110374) (by omega),
    s_val (110592 * t + 110374) (55296 * t + 55187) (by omega),
    s_val (55296 * t + 55187) (165888 * t + 165562) (by omega),
    s_val (165888 * t + 165562) (82944 * t + 82781) (by omega),
    s_val (82944 * t + 82781) (248832 * t + 248344) (by omega),
    s_val (248832 * t + 248344) (124416 * t + 124172) (by omega),
    s_val (124416 * t + 124172) (62208 * t + 62086) (by omega),
    s_val (62208 * t + 62086) (31104 * t + 31043) (by omega),
    s_val (31104 * t + 31043) (93312 * t + 93130) (by omega),
    s_val (93312 * t + 93130) (46656 * t + 46565) (by omega),
    s_val (46656 * t + 46565) (139968 * t + 139696) (by omega),
    s_val (139968 * t + 139696) (69984 * t + 69848) (by omega),
    s_val (69984 * t + 69848) (34992 * t + 34924) (by omega),
    s_val (34992 * t + 34924) (17496 * t + 17462) (by omega),
    s_val (17496 * t + 17462) (8748 * t + 8731) (by omega)]
  omega

lemma part_479 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 479)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 479 ∨ r = 1503 ∨ r = 2527 ∨ r = 3551 ∨ r = 4575 ∨ r = 5599 ∨ r = 6623 ∨ r = 7647 ∨ r = 8671 ∨ r = 9695 ∨ r = 10719 ∨ r = 11743 ∨ r = 12767 ∨ r = 13791 ∨ r = 14815 ∨ r = 15839 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 479) % 16384 = 479 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1503) % 16384 = 1503 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2527) % 16384 = 2527 by omega]; decide)
  · exact desc_3551 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4575) % 16384 = 4575 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5599) % 16384 = 5599 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6623) % 16384 = 6623 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7647) % 16384 = 7647 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8671) % 16384 = 8671 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9695) % 16384 = 9695 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10719) % 16384 = 10719 by omega]; decide)
  · exact desc_11743 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12767) % 16384 = 12767 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13791) % 16384 = 13791 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14815) % 16384 = 14815 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15839) % 16384 = 15839 by omega]; decide)

lemma part_991 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 991)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 991 ∨ r = 2015 ∨ r = 3039 ∨ r = 4063 ∨ r = 5087 ∨ r = 6111 ∨ r = 7135 ∨ r = 8159 ∨ r = 9183 ∨ r = 10207 ∨ r = 11231 ∨ r = 12255 ∨ r = 13279 ∨ r = 14303 ∨ r = 15327 ∨ r = 16351 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 991) % 16384 = 991 by omega]; decide)
  · exact desc_2015 t
  · exact desc_3039 t
  · exact desc_4063 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5087) % 16384 = 5087 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6111) % 16384 = 6111 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7135) % 16384 = 7135 by omega]; decide)
  · exact desc_8159 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9183) % 16384 = 9183 by omega]; decide)
  · exact desc_10207 t
  · exact desc_11231 t
  · exact desc_12255 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13279) % 16384 = 13279 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14303) % 16384 = 14303 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15327) % 16384 = 15327 by omega]; decide)
  · exact desc_16351 t

lemma part_231 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 231)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 231 ∨ r = 1255 ∨ r = 2279 ∨ r = 3303 ∨ r = 4327 ∨ r = 5351 ∨ r = 6375 ∨ r = 7399 ∨ r = 8423 ∨ r = 9447 ∨ r = 10471 ∨ r = 11495 ∨ r = 12519 ∨ r = 13543 ∨ r = 14567 ∨ r = 15591 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_231 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1255) % 16384 = 1255 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2279) % 16384 = 2279 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3303) % 16384 = 3303 by omega]; decide)
  · exact desc_4327 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5351) % 16384 = 5351 by omega]; decide)
  · exact desc_6375 t
  · exact desc_7399 t
  · exact desc_8423 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9447) % 16384 = 9447 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10471) % 16384 = 10471 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11495) % 16384 = 11495 by omega]; decide)
  · exact desc_12519 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13543) % 16384 = 13543 by omega]; decide)
  · exact desc_14567 t
  · exact desc_15591 t

lemma part_487 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 487)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 487 ∨ r = 1511 ∨ r = 2535 ∨ r = 3559 ∨ r = 4583 ∨ r = 5607 ∨ r = 6631 ∨ r = 7655 ∨ r = 8679 ∨ r = 9703 ∨ r = 10727 ∨ r = 11751 ∨ r = 12775 ∨ r = 13799 ∨ r = 14823 ∨ r = 15847 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 487) % 16384 = 487 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1511) % 16384 = 1511 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2535) % 16384 = 2535 by omega]; decide)
  · exact desc_3559 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4583) % 16384 = 4583 by omega]; decide)
  · exact desc_5607 t
  · exact desc_6631 t
  · exact desc_7655 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8679) % 16384 = 8679 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9703) % 16384 = 9703 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10727) % 16384 = 10727 by omega]; decide)
  · exact desc_11751 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12775) % 16384 = 12775 by omega]; decide)
  · exact desc_13799 t
  · exact desc_14823 t
  · exact desc_15847 t

lemma part_743 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 743)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 743 ∨ r = 1767 ∨ r = 2791 ∨ r = 3815 ∨ r = 4839 ∨ r = 5863 ∨ r = 6887 ∨ r = 7911 ∨ r = 8935 ∨ r = 9959 ∨ r = 10983 ∨ r = 12007 ∨ r = 13031 ∨ r = 14055 ∨ r = 15079 ∨ r = 16103 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 743) % 16384 = 743 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1767) % 16384 = 1767 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2791) % 16384 = 2791 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3815) % 16384 = 3815 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4839) % 16384 = 4839 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5863) % 16384 = 5863 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6887) % 16384 = 6887 by omega]; decide)
  · exact desc_7911 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8935) % 16384 = 8935 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9959) % 16384 = 9959 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10983) % 16384 = 10983 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 12007) % 16384 = 12007 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13031) % 16384 = 13031 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14055) % 16384 = 14055 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15079) % 16384 = 15079 by omega]; decide)
  · exact desc_16103 t

lemma part_239 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 239)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 239 ∨ r = 1263 ∨ r = 2287 ∨ r = 3311 ∨ r = 4335 ∨ r = 5359 ∨ r = 6383 ∨ r = 7407 ∨ r = 8431 ∨ r = 9455 ∨ r = 10479 ∨ r = 11503 ∨ r = 12527 ∨ r = 13551 ∨ r = 14575 ∨ r = 15599 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 239) % 16384 = 239 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1263) % 16384 = 1263 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2287) % 16384 = 2287 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3311) % 16384 = 3311 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4335) % 16384 = 4335 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5359) % 16384 = 5359 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6383) % 16384 = 6383 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7407) % 16384 = 7407 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8431) % 16384 = 8431 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9455) % 16384 = 9455 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10479) % 16384 = 10479 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11503) % 16384 = 11503 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12527) % 16384 = 12527 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13551) % 16384 = 13551 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14575) % 16384 = 14575 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15599) % 16384 = 15599 by omega]; decide)

lemma part_495 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 495)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 495 ∨ r = 1519 ∨ r = 2543 ∨ r = 3567 ∨ r = 4591 ∨ r = 5615 ∨ r = 6639 ∨ r = 7663 ∨ r = 8687 ∨ r = 9711 ∨ r = 10735 ∨ r = 11759 ∨ r = 12783 ∨ r = 13807 ∨ r = 14831 ∨ r = 15855 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 495) % 16384 = 495 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1519) % 16384 = 1519 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2543) % 16384 = 2543 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3567) % 16384 = 3567 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4591) % 16384 = 4591 by omega]; decide)
  · exact desc_5615 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6639) % 16384 = 6639 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7663) % 16384 = 7663 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8687) % 16384 = 8687 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9711) % 16384 = 9711 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10735) % 16384 = 10735 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11759) % 16384 = 11759 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12783) % 16384 = 12783 by omega]; decide)
  · exact desc_13807 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14831) % 16384 = 14831 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15855) % 16384 = 15855 by omega]; decide)

lemma part_751 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 751)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 751 ∨ r = 1775 ∨ r = 2799 ∨ r = 3823 ∨ r = 4847 ∨ r = 5871 ∨ r = 6895 ∨ r = 7919 ∨ r = 8943 ∨ r = 9967 ∨ r = 10991 ∨ r = 12015 ∨ r = 13039 ∨ r = 14063 ∨ r = 15087 ∨ r = 16111 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 751) % 16384 = 751 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1775) % 16384 = 1775 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2799) % 16384 = 2799 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3823) % 16384 = 3823 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4847) % 16384 = 4847 by omega]; decide)
  · exact desc_5871 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6895) % 16384 = 6895 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7919) % 16384 = 7919 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8943) % 16384 = 8943 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9967) % 16384 = 9967 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10991) % 16384 = 10991 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 12015) % 16384 = 12015 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13039) % 16384 = 13039 by omega]; decide)
  · exact desc_14063 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15087) % 16384 = 15087 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16111) % 16384 = 16111 by omega]; decide)

lemma part_1007 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 1007)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 1007 ∨ r = 2031 ∨ r = 3055 ∨ r = 4079 ∨ r = 5103 ∨ r = 6127 ∨ r = 7151 ∨ r = 8175 ∨ r = 9199 ∨ r = 10223 ∨ r = 11247 ∨ r = 12271 ∨ r = 13295 ∨ r = 14319 ∨ r = 15343 ∨ r = 16367 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1007) % 16384 = 1007 by omega]; decide)
  · exact desc_2031 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3055) % 16384 = 3055 by omega]; decide)
  · exact desc_4079 t
  · exact desc_5103 t
  · exact desc_6127 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7151) % 16384 = 7151 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 8175) % 16384 = 8175 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9199) % 16384 = 9199 by omega]; decide)
  · exact desc_10223 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11247) % 16384 = 11247 by omega]; decide)
  · exact desc_12271 t
  · exact desc_13295 t
  · exact desc_14319 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15343) % 16384 = 15343 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16367) % 16384 = 16367 by omega]; decide)

lemma part_251 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 251)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 251 ∨ r = 1275 ∨ r = 2299 ∨ r = 3323 ∨ r = 4347 ∨ r = 5371 ∨ r = 6395 ∨ r = 7419 ∨ r = 8443 ∨ r = 9467 ∨ r = 10491 ∨ r = 11515 ∨ r = 12539 ∨ r = 13563 ∨ r = 14587 ∨ r = 15611 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 251) % 16384 = 251 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1275) % 16384 = 1275 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2299) % 16384 = 2299 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3323) % 16384 = 3323 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4347) % 16384 = 4347 by omega]; decide)
  · exact desc_5371 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6395) % 16384 = 6395 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7419) % 16384 = 7419 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8443) % 16384 = 8443 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9467) % 16384 = 9467 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10491) % 16384 = 10491 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11515) % 16384 = 11515 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12539) % 16384 = 12539 by omega]; decide)
  · exact desc_13563 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14587) % 16384 = 14587 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15611) % 16384 = 15611 by omega]; decide)

lemma part_763 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 763)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 763 ∨ r = 1787 ∨ r = 2811 ∨ r = 3835 ∨ r = 4859 ∨ r = 5883 ∨ r = 6907 ∨ r = 7931 ∨ r = 8955 ∨ r = 9979 ∨ r = 11003 ∨ r = 12027 ∨ r = 13051 ∨ r = 14075 ∨ r = 15099 ∨ r = 16123 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 763) % 16384 = 763 by omega]; decide)
  · exact desc_1787 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2811) % 16384 = 2811 by omega]; decide)
  · exact desc_3835 t
  · exact desc_4859 t
  · exact desc_5883 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6907) % 16384 = 6907 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7931) % 16384 = 7931 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8955) % 16384 = 8955 by omega]; decide)
  · exact desc_9979 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11003) % 16384 = 11003 by omega]; decide)
  · exact desc_12027 t
  · exact desc_13051 t
  · exact desc_14075 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15099) % 16384 = 15099 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16123) % 16384 = 16123 by omega]; decide)

lemma part_1019 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 1019)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 1019 ∨ r = 2043 ∨ r = 3067 ∨ r = 4091 ∨ r = 5115 ∨ r = 6139 ∨ r = 7163 ∨ r = 8187 ∨ r = 9211 ∨ r = 10235 ∨ r = 11259 ∨ r = 12283 ∨ r = 13307 ∨ r = 14331 ∨ r = 15355 ∨ r = 16379 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_1019 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2043) % 16384 = 2043 by omega]; decide)
  · exact desc_3067 t
  · exact desc_4091 t
  · exact desc_5115 t
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6139) % 16384 = 6139 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7163) % 16384 = 7163 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 8187) % 16384 = 8187 by omega]; decide)
  · exact desc_9211 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10235) % 16384 = 10235 by omega]; decide)
  · exact desc_11259 t
  · exact desc_12283 t
  · exact desc_13307 t
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14331) % 16384 = 14331 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15355) % 16384 = 15355 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16379) % 16384 = 16379 by omega]; decide)

lemma part_255 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 255)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 255 ∨ r = 1279 ∨ r = 2303 ∨ r = 3327 ∨ r = 4351 ∨ r = 5375 ∨ r = 6399 ∨ r = 7423 ∨ r = 8447 ∨ r = 9471 ∨ r = 10495 ∨ r = 11519 ∨ r = 12543 ∨ r = 13567 ∨ r = 14591 ∨ r = 15615 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_255 t
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1279) % 16384 = 1279 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2303) % 16384 = 2303 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3327) % 16384 = 3327 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4351) % 16384 = 4351 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5375) % 16384 = 5375 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6399) % 16384 = 6399 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7423) % 16384 = 7423 by omega]; decide)
  · exact desc_8447 t
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9471) % 16384 = 9471 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10495) % 16384 = 10495 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11519) % 16384 = 11519 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12543) % 16384 = 12543 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13567) % 16384 = 13567 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14591) % 16384 = 14591 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15615) % 16384 = 15615 by omega]; decide)

lemma part_511 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 511)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 511 ∨ r = 1535 ∨ r = 2559 ∨ r = 3583 ∨ r = 4607 ∨ r = 5631 ∨ r = 6655 ∨ r = 7679 ∨ r = 8703 ∨ r = 9727 ∨ r = 10751 ∨ r = 11775 ∨ r = 12799 ∨ r = 13823 ∨ r = 14847 ∨ r = 15871 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 511) % 16384 = 511 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1535) % 16384 = 1535 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2559) % 16384 = 2559 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3583) % 16384 = 3583 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4607) % 16384 = 4607 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5631) % 16384 = 5631 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6655) % 16384 = 6655 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7679) % 16384 = 7679 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8703) % 16384 = 8703 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9727) % 16384 = 9727 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10751) % 16384 = 10751 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11775) % 16384 = 11775 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12799) % 16384 = 12799 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13823) % 16384 = 13823 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14847) % 16384 = 14847 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15871) % 16384 = 15871 by omega]; decide)

lemma part_767 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 767)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 767 ∨ r = 1791 ∨ r = 2815 ∨ r = 3839 ∨ r = 4863 ∨ r = 5887 ∨ r = 6911 ∨ r = 7935 ∨ r = 8959 ∨ r = 9983 ∨ r = 11007 ∨ r = 12031 ∨ r = 13055 ∨ r = 14079 ∨ r = 15103 ∨ r = 16127 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 767) % 16384 = 767 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1791) % 16384 = 1791 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2815) % 16384 = 2815 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3839) % 16384 = 3839 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4863) % 16384 = 4863 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5887) % 16384 = 5887 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6911) % 16384 = 6911 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7935) % 16384 = 7935 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 8959) % 16384 = 8959 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9983) % 16384 = 9983 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11007) % 16384 = 11007 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 12031) % 16384 = 12031 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13055) % 16384 = 13055 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14079) % 16384 = 14079 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15103) % 16384 = 15103 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16127) % 16384 = 16127 by omega]; decide)

lemma part_1023 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 1023)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r)
    (h27 : (16384 * t + r) % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) : ∃ k : ℕ, collatzStep^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 1023 ∨ r = 2047 ∨ r = 3071 ∨ r = 4095 ∨ r = 5119 ∨ r = 6143 ∨ r = 7167 ∨ r = 8191 ∨ r = 9215 ∨ r = 10239 ∨ r = 11263 ∨ r = 12287 ∨ r = 13311 ∨ r = 14335 ∨ r = 15359 ∨ r = 16383 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn h27 (by rw [show (16384 * t + 1023) % 16384 = 1023 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 2047) % 16384 = 2047 by omega]; decide)
  · exact h1 _ hn h27 (by rw [show (16384 * t + 3071) % 16384 = 3071 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 4095) % 16384 = 4095 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 5119) % 16384 = 5119 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 6143) % 16384 = 6143 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 7167) % 16384 = 7167 by omega]; decide)
  · exact h2 _ hn h27 (by rw [show (16384 * t + 8191) % 16384 = 8191 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 9215) % 16384 = 9215 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 10239) % 16384 = 10239 by omega]; decide)
  · exact h3 _ hn h27 (by rw [show (16384 * t + 11263) % 16384 = 11263 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 12287) % 16384 = 12287 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 13311) % 16384 = 13311 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 14335) % 16384 = 14335 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 15359) % 16384 = 15359 by omega]; decide)
  · exact h4 _ hn h27 (by rw [show (16384 * t + 16383) % 16384 = 16383 by omega]; decide)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1135_erdos_1135_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 n hn h27 hmem
  obtain ⟨t, r, hr2, rfl⟩ : ∃ t r, r < 16384 ∧ n = 16384 * t + r :=
    ⟨n / 16384, n % 16384, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 16384).symm⟩
  have hr : r % 1024 ∈ ([479, 991, 231, 487, 743, 239, 495, 751, 1007, 251, 763, 1019, 255, 511, 767, 1023] : List ℕ) := by
    rwa [show (16384 * t + r) % 1024 = r % 1024 by omega] at hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact part_479 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_991 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_231 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_487 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_743 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_239 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_495 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_751 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_1007 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_251 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_763 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_1019 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_255 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_511 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_767 h1 h2 h3 h4 t r h hr2 hn h27
  · exact part_1023 h1 h2 h3 h4 t r h hr2 hn h27

end OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1

