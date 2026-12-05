import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1

-- Reduction oeis-a002450.R1.H2.R1.H4.R1.H1.R1 of step oeis-a002450.R1.H2.R1.H4.R1.H1
-- Credit: @muhuuh

/-!
Each of the 49 classes mod 16384 of this step lifts to eight classes mod 131072. For 112 of the
392 lifts the plain Collatz orbit of 131072 t + s is affine in t long enough to drop below its
start (uniform chains of at most 26 steps); these are proved here. The remaining 280 lifts are
split into H1 to H4.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1

open OMA.S_oeis_a002450

/-- Remaining lifts mod 131072, group 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([239, 251, 487, 495, 511, 743, 751, 763, 991, 1007, 1023, 1255, 1263, 1279, 1503, 1511, 1767, 1791, 2043, 2047, 2287, 2527, 2535, 2543, 2559, 2811, 2815, 3055, 3071, 3311, 3323, 3327, 3567, 3583, 3823, 3839, 16623, 16879, 16895, 17151, 17375, 17407, 17639, 17647, 17663, 17887, 17895, 17903, 17919, 18151, 18175, 18427, 18431, 18663, 18671, 18683, 18687, 18911, 18927, 18943, 19175, 19183, 19195, 19439, 19455, 19695, 19711, 19951, 19967, 20223] : List ℕ) →
    ∃ t : ℕ, collatz^[t] n < n

/-- Remaining lifts mod 131072, group 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([33019, 33247, 33263, 33279, 33511, 33519, 33535, 33759, 33775, 33791, 34023, 34031, 34047, 34279, 34287, 34303, 34559, 34811, 34815, 35055, 35295, 35303, 35327, 35559, 35823, 35839, 36079, 36091, 36095, 36335, 36351, 36583, 36591, 36607, 49391, 49403, 49647, 49663, 49895, 49903, 49919, 50159, 50175, 50415, 50427, 50431, 50655, 50671, 50687, 50919, 50927, 50943, 51195, 51199, 51439, 51679, 51687, 51695, 51711, 51943, 51963, 52207, 52223, 52455, 52463, 52475, 52479, 52719, 52975, 52991] : List ℕ) →
    ∃ t : ℕ, collatz^[t] n < n

/-- Remaining lifts mod 131072, group 3. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([65775, 65787, 66023, 66031, 66047, 66279, 66287, 66299, 66527, 66543, 66559, 66791, 66799, 66815, 67039, 67047, 67303, 67327, 67579, 67583, 67823, 68063, 68071, 68079, 68095, 68347, 68351, 68591, 68607, 68847, 68859, 68863, 69103, 69119, 69359, 69375, 82159, 82415, 82431, 82687, 82911, 82943, 83175, 83183, 83199, 83423, 83431, 83439, 83455, 83687, 83711, 83963, 83967, 84199, 84207, 84219, 84223, 84447, 84463, 84479, 84711, 84719, 84731, 84975, 84991, 85231, 85247, 85487, 85503, 85759] : List ℕ) →
    ∃ t : ℕ, collatz^[t] n < n

/-- Remaining lifts mod 131072, group 4. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([98555, 98783, 98799, 98815, 99047, 99055, 99071, 99295, 99311, 99327, 99559, 99567, 99583, 99815, 99823, 99839, 100095, 100347, 100351, 100591, 100831, 100839, 100863, 101095, 101359, 101375, 101615, 101627, 101631, 101871, 101887, 102119, 102127, 102143, 114927, 114939, 115183, 115199, 115431, 115439, 115455, 115695, 115711, 115951, 115963, 115967, 116191, 116207, 116223, 116455, 116463, 116479, 116731, 116735, 116975, 117215, 117223, 117231, 117247, 117479, 117499, 117743, 117759, 117991, 117999, 118011, 118015, 118255, 118511, 118527] : List ℕ) →
    ∃ t : ℕ, collatz^[t] n < n

lemma s_val (y v : ℕ) (h : (y % 2 = 0 ∧ 2 * v = y) ∨ (y % 2 = 1 ∧ v = 3 * y + 1)) :
    collatz y = v := by
  unfold collatz
  split_ifs <;> omega

lemma desc_479 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 479) < 131072 * t + 479 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 479) (393216 * t + 1438) (by omega),
    s_val (393216 * t + 1438) (196608 * t + 719) (by omega),
    s_val (196608 * t + 719) (589824 * t + 2158) (by omega),
    s_val (589824 * t + 2158) (294912 * t + 1079) (by omega),
    s_val (294912 * t + 1079) (884736 * t + 3238) (by omega),
    s_val (884736 * t + 3238) (442368 * t + 1619) (by omega),
    s_val (442368 * t + 1619) (1327104 * t + 4858) (by omega),
    s_val (1327104 * t + 4858) (663552 * t + 2429) (by omega),
    s_val (663552 * t + 2429) (1990656 * t + 7288) (by omega),
    s_val (1990656 * t + 7288) (995328 * t + 3644) (by omega),
    s_val (995328 * t + 3644) (497664 * t + 1822) (by omega),
    s_val (497664 * t + 1822) (248832 * t + 911) (by omega),
    s_val (248832 * t + 911) (746496 * t + 2734) (by omega),
    s_val (746496 * t + 2734) (373248 * t + 1367) (by omega),
    s_val (373248 * t + 1367) (1119744 * t + 4102) (by omega),
    s_val (1119744 * t + 4102) (559872 * t + 2051) (by omega),
    s_val (559872 * t + 2051) (1679616 * t + 6154) (by omega),
    s_val (1679616 * t + 6154) (839808 * t + 3077) (by omega),
    s_val (839808 * t + 3077) (2519424 * t + 9232) (by omega),
    s_val (2519424 * t + 9232) (1259712 * t + 4616) (by omega),
    s_val (1259712 * t + 4616) (629856 * t + 2308) (by omega),
    s_val (629856 * t + 2308) (314928 * t + 1154) (by omega),
    s_val (314928 * t + 1154) (157464 * t + 577) (by omega),
    s_val (157464 * t + 577) (472392 * t + 1732) (by omega),
    s_val (472392 * t + 1732) (236196 * t + 866) (by omega),
    s_val (236196 * t + 866) (118098 * t + 433) (by omega)]
  omega

lemma desc_767 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 767) < 131072 * t + 767 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 767) (393216 * t + 2302) (by omega),
    s_val (393216 * t + 2302) (196608 * t + 1151) (by omega),
    s_val (196608 * t + 1151) (589824 * t + 3454) (by omega),
    s_val (589824 * t + 3454) (294912 * t + 1727) (by omega),
    s_val (294912 * t + 1727) (884736 * t + 5182) (by omega),
    s_val (884736 * t + 5182) (442368 * t + 2591) (by omega),
    s_val (442368 * t + 2591) (1327104 * t + 7774) (by omega),
    s_val (1327104 * t + 7774) (663552 * t + 3887) (by omega),
    s_val (663552 * t + 3887) (1990656 * t + 11662) (by omega),
    s_val (1990656 * t + 11662) (995328 * t + 5831) (by omega),
    s_val (995328 * t + 5831) (2985984 * t + 17494) (by omega),
    s_val (2985984 * t + 17494) (1492992 * t + 8747) (by omega),
    s_val (1492992 * t + 8747) (4478976 * t + 26242) (by omega),
    s_val (4478976 * t + 26242) (2239488 * t + 13121) (by omega),
    s_val (2239488 * t + 13121) (6718464 * t + 39364) (by omega),
    s_val (6718464 * t + 39364) (3359232 * t + 19682) (by omega),
    s_val (3359232 * t + 19682) (1679616 * t + 9841) (by omega),
    s_val (1679616 * t + 9841) (5038848 * t + 29524) (by omega),
    s_val (5038848 * t + 29524) (2519424 * t + 14762) (by omega),
    s_val (2519424 * t + 14762) (1259712 * t + 7381) (by omega),
    s_val (1259712 * t + 7381) (3779136 * t + 22144) (by omega),
    s_val (3779136 * t + 22144) (1889568 * t + 11072) (by omega),
    s_val (1889568 * t + 11072) (944784 * t + 5536) (by omega),
    s_val (944784 * t + 5536) (472392 * t + 2768) (by omega),
    s_val (472392 * t + 2768) (236196 * t + 1384) (by omega),
    s_val (236196 * t + 1384) (118098 * t + 692) (by omega)]
  omega

lemma desc_1275 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 1275) < 131072 * t + 1275 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 1275) (393216 * t + 3826) (by omega),
    s_val (393216 * t + 3826) (196608 * t + 1913) (by omega),
    s_val (196608 * t + 1913) (589824 * t + 5740) (by omega),
    s_val (589824 * t + 5740) (294912 * t + 2870) (by omega),
    s_val (294912 * t + 2870) (147456 * t + 1435) (by omega),
    s_val (147456 * t + 1435) (442368 * t + 4306) (by omega),
    s_val (442368 * t + 4306) (221184 * t + 2153) (by omega),
    s_val (221184 * t + 2153) (663552 * t + 6460) (by omega),
    s_val (663552 * t + 6460) (331776 * t + 3230) (by omega),
    s_val (331776 * t + 3230) (165888 * t + 1615) (by omega),
    s_val (165888 * t + 1615) (497664 * t + 4846) (by omega),
    s_val (497664 * t + 4846) (248832 * t + 2423) (by omega),
    s_val (248832 * t + 2423) (746496 * t + 7270) (by omega),
    s_val (746496 * t + 7270) (373248 * t + 3635) (by omega),
    s_val (373248 * t + 3635) (1119744 * t + 10906) (by omega),
    s_val (1119744 * t + 10906) (559872 * t + 5453) (by omega),
    s_val (559872 * t + 5453) (1679616 * t + 16360) (by omega),
    s_val (1679616 * t + 16360) (839808 * t + 8180) (by omega),
    s_val (839808 * t + 8180) (419904 * t + 4090) (by omega),
    s_val (419904 * t + 4090) (209952 * t + 2045) (by omega),
    s_val (209952 * t + 2045) (629856 * t + 6136) (by omega),
    s_val (629856 * t + 6136) (314928 * t + 3068) (by omega),
    s_val (314928 * t + 3068) (157464 * t + 1534) (by omega),
    s_val (157464 * t + 1534) (78732 * t + 767) (by omega)]
  omega

lemma desc_1519 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 1519) < 131072 * t + 1519 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 1519) (393216 * t + 4558) (by omega),
    s_val (393216 * t + 4558) (196608 * t + 2279) (by omega),
    s_val (196608 * t + 2279) (589824 * t + 6838) (by omega),
    s_val (589824 * t + 6838) (294912 * t + 3419) (by omega),
    s_val (294912 * t + 3419) (884736 * t + 10258) (by omega),
    s_val (884736 * t + 10258) (442368 * t + 5129) (by omega),
    s_val (442368 * t + 5129) (1327104 * t + 15388) (by omega),
    s_val (1327104 * t + 15388) (663552 * t + 7694) (by omega),
    s_val (663552 * t + 7694) (331776 * t + 3847) (by omega),
    s_val (331776 * t + 3847) (995328 * t + 11542) (by omega),
    s_val (995328 * t + 11542) (497664 * t + 5771) (by omega),
    s_val (497664 * t + 5771) (1492992 * t + 17314) (by omega),
    s_val (1492992 * t + 17314) (746496 * t + 8657) (by omega),
    s_val (746496 * t + 8657) (2239488 * t + 25972) (by omega),
    s_val (2239488 * t + 25972) (1119744 * t + 12986) (by omega),
    s_val (1119744 * t + 12986) (559872 * t + 6493) (by omega),
    s_val (559872 * t + 6493) (1679616 * t + 19480) (by omega),
    s_val (1679616 * t + 19480) (839808 * t + 9740) (by omega),
    s_val (839808 * t + 9740) (419904 * t + 4870) (by omega),
    s_val (419904 * t + 4870) (209952 * t + 2435) (by omega),
    s_val (209952 * t + 2435) (629856 * t + 7306) (by omega),
    s_val (629856 * t + 7306) (314928 * t + 3653) (by omega),
    s_val (314928 * t + 3653) (944784 * t + 10960) (by omega),
    s_val (944784 * t + 10960) (472392 * t + 5480) (by omega),
    s_val (472392 * t + 5480) (236196 * t + 2740) (by omega),
    s_val (236196 * t + 2740) (118098 * t + 1370) (by omega)]
  omega

lemma desc_1535 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 1535) < 131072 * t + 1535 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 1535) (393216 * t + 4606) (by omega),
    s_val (393216 * t + 4606) (196608 * t + 2303) (by omega),
    s_val (196608 * t + 2303) (589824 * t + 6910) (by omega),
    s_val (589824 * t + 6910) (294912 * t + 3455) (by omega),
    s_val (294912 * t + 3455) (884736 * t + 10366) (by omega),
    s_val (884736 * t + 10366) (442368 * t + 5183) (by omega),
    s_val (442368 * t + 5183) (1327104 * t + 15550) (by omega),
    s_val (1327104 * t + 15550) (663552 * t + 7775) (by omega),
    s_val (663552 * t + 7775) (1990656 * t + 23326) (by omega),
    s_val (1990656 * t + 23326) (995328 * t + 11663) (by omega),
    s_val (995328 * t + 11663) (2985984 * t + 34990) (by omega),
    s_val (2985984 * t + 34990) (1492992 * t + 17495) (by omega),
    s_val (1492992 * t + 17495) (4478976 * t + 52486) (by omega),
    s_val (4478976 * t + 52486) (2239488 * t + 26243) (by omega),
    s_val (2239488 * t + 26243) (6718464 * t + 78730) (by omega),
    s_val (6718464 * t + 78730) (3359232 * t + 39365) (by omega),
    s_val (3359232 * t + 39365) (10077696 * t + 118096) (by omega),
    s_val (10077696 * t + 118096) (5038848 * t + 59048) (by omega),
    s_val (5038848 * t + 59048) (2519424 * t + 29524) (by omega),
    s_val (2519424 * t + 29524) (1259712 * t + 14762) (by omega),
    s_val (1259712 * t + 14762) (629856 * t + 7381) (by omega),
    s_val (629856 * t + 7381) (1889568 * t + 22144) (by omega),
    s_val (1889568 * t + 22144) (944784 * t + 11072) (by omega),
    s_val (944784 * t + 11072) (472392 * t + 5536) (by omega),
    s_val (472392 * t + 5536) (236196 * t + 2768) (by omega),
    s_val (236196 * t + 2768) (118098 * t + 1384) (by omega)]
  omega

lemma desc_1775 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 1775) < 131072 * t + 1775 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 1775) (393216 * t + 5326) (by omega),
    s_val (393216 * t + 5326) (196608 * t + 2663) (by omega),
    s_val (196608 * t + 2663) (589824 * t + 7990) (by omega),
    s_val (589824 * t + 7990) (294912 * t + 3995) (by omega),
    s_val (294912 * t + 3995) (884736 * t + 11986) (by omega),
    s_val (884736 * t + 11986) (442368 * t + 5993) (by omega),
    s_val (442368 * t + 5993) (1327104 * t + 17980) (by omega),
    s_val (1327104 * t + 17980) (663552 * t + 8990) (by omega),
    s_val (663552 * t + 8990) (331776 * t + 4495) (by omega),
    s_val (331776 * t + 4495) (995328 * t + 13486) (by omega),
    s_val (995328 * t + 13486) (497664 * t + 6743) (by omega),
    s_val (497664 * t + 6743) (1492992 * t + 20230) (by omega),
    s_val (1492992 * t + 20230) (746496 * t + 10115) (by omega),
    s_val (746496 * t + 10115) (2239488 * t + 30346) (by omega),
    s_val (2239488 * t + 30346) (1119744 * t + 15173) (by omega),
    s_val (1119744 * t + 15173) (3359232 * t + 45520) (by omega),
    s_val (3359232 * t + 45520) (1679616 * t + 22760) (by omega),
    s_val (1679616 * t + 22760) (839808 * t + 11380) (by omega),
    s_val (839808 * t + 11380) (419904 * t + 5690) (by omega),
    s_val (419904 * t + 5690) (209952 * t + 2845) (by omega),
    s_val (209952 * t + 2845) (629856 * t + 8536) (by omega),
    s_val (629856 * t + 8536) (314928 * t + 4268) (by omega),
    s_val (314928 * t + 4268) (157464 * t + 2134) (by omega),
    s_val (157464 * t + 2134) (78732 * t + 1067) (by omega)]
  omega

lemma desc_2279 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 2279) < 131072 * t + 2279 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 2279) (393216 * t + 6838) (by omega),
    s_val (393216 * t + 6838) (196608 * t + 3419) (by omega),
    s_val (196608 * t + 3419) (589824 * t + 10258) (by omega),
    s_val (589824 * t + 10258) (294912 * t + 5129) (by omega),
    s_val (294912 * t + 5129) (884736 * t + 15388) (by omega),
    s_val (884736 * t + 15388) (442368 * t + 7694) (by omega),
    s_val (442368 * t + 7694) (221184 * t + 3847) (by omega),
    s_val (221184 * t + 3847) (663552 * t + 11542) (by omega),
    s_val (663552 * t + 11542) (331776 * t + 5771) (by omega),
    s_val (331776 * t + 5771) (995328 * t + 17314) (by omega),
    s_val (995328 * t + 17314) (497664 * t + 8657) (by omega),
    s_val (497664 * t + 8657) (1492992 * t + 25972) (by omega),
    s_val (1492992 * t + 25972) (746496 * t + 12986) (by omega),
    s_val (746496 * t + 12986) (373248 * t + 6493) (by omega),
    s_val (373248 * t + 6493) (1119744 * t + 19480) (by omega),
    s_val (1119744 * t + 19480) (559872 * t + 9740) (by omega),
    s_val (559872 * t + 9740) (279936 * t + 4870) (by omega),
    s_val (279936 * t + 4870) (139968 * t + 2435) (by omega),
    s_val (139968 * t + 2435) (419904 * t + 7306) (by omega),
    s_val (419904 * t + 7306) (209952 * t + 3653) (by omega),
    s_val (209952 * t + 3653) (629856 * t + 10960) (by omega),
    s_val (629856 * t + 10960) (314928 * t + 5480) (by omega),
    s_val (314928 * t + 5480) (157464 * t + 2740) (by omega),
    s_val (157464 * t + 2740) (78732 * t + 1370) (by omega)]
  omega

lemma desc_2299 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 2299) < 131072 * t + 2299 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 2299) (393216 * t + 6898) (by omega),
    s_val (393216 * t + 6898) (196608 * t + 3449) (by omega),
    s_val (196608 * t + 3449) (589824 * t + 10348) (by omega),
    s_val (589824 * t + 10348) (294912 * t + 5174) (by omega),
    s_val (294912 * t + 5174) (147456 * t + 2587) (by omega),
    s_val (147456 * t + 2587) (442368 * t + 7762) (by omega),
    s_val (442368 * t + 7762) (221184 * t + 3881) (by omega),
    s_val (221184 * t + 3881) (663552 * t + 11644) (by omega),
    s_val (663552 * t + 11644) (331776 * t + 5822) (by omega),
    s_val (331776 * t + 5822) (165888 * t + 2911) (by omega),
    s_val (165888 * t + 2911) (497664 * t + 8734) (by omega),
    s_val (497664 * t + 8734) (248832 * t + 4367) (by omega),
    s_val (248832 * t + 4367) (746496 * t + 13102) (by omega),
    s_val (746496 * t + 13102) (373248 * t + 6551) (by omega),
    s_val (373248 * t + 6551) (1119744 * t + 19654) (by omega),
    s_val (1119744 * t + 19654) (559872 * t + 9827) (by omega),
    s_val (559872 * t + 9827) (1679616 * t + 29482) (by omega),
    s_val (1679616 * t + 29482) (839808 * t + 14741) (by omega),
    s_val (839808 * t + 14741) (2519424 * t + 44224) (by omega),
    s_val (2519424 * t + 44224) (1259712 * t + 22112) (by omega),
    s_val (1259712 * t + 22112) (629856 * t + 11056) (by omega),
    s_val (629856 * t + 11056) (314928 * t + 5528) (by omega),
    s_val (314928 * t + 5528) (157464 * t + 2764) (by omega),
    s_val (157464 * t + 2764) (78732 * t + 1382) (by omega)]
  omega

lemma desc_2303 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 2303) < 131072 * t + 2303 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 2303) (393216 * t + 6910) (by omega),
    s_val (393216 * t + 6910) (196608 * t + 3455) (by omega),
    s_val (196608 * t + 3455) (589824 * t + 10366) (by omega),
    s_val (589824 * t + 10366) (294912 * t + 5183) (by omega),
    s_val (294912 * t + 5183) (884736 * t + 15550) (by omega),
    s_val (884736 * t + 15550) (442368 * t + 7775) (by omega),
    s_val (442368 * t + 7775) (1327104 * t + 23326) (by omega),
    s_val (1327104 * t + 23326) (663552 * t + 11663) (by omega),
    s_val (663552 * t + 11663) (1990656 * t + 34990) (by omega),
    s_val (1990656 * t + 34990) (995328 * t + 17495) (by omega),
    s_val (995328 * t + 17495) (2985984 * t + 52486) (by omega),
    s_val (2985984 * t + 52486) (1492992 * t + 26243) (by omega),
    s_val (1492992 * t + 26243) (4478976 * t + 78730) (by omega),
    s_val (4478976 * t + 78730) (2239488 * t + 39365) (by omega),
    s_val (2239488 * t + 39365) (6718464 * t + 118096) (by omega),
    s_val (6718464 * t + 118096) (3359232 * t + 59048) (by omega),
    s_val (3359232 * t + 59048) (1679616 * t + 29524) (by omega),
    s_val (1679616 * t + 29524) (839808 * t + 14762) (by omega),
    s_val (839808 * t + 14762) (419904 * t + 7381) (by omega),
    s_val (419904 * t + 7381) (1259712 * t + 22144) (by omega),
    s_val (1259712 * t + 22144) (629856 * t + 11072) (by omega),
    s_val (629856 * t + 11072) (314928 * t + 5536) (by omega),
    s_val (314928 * t + 5536) (157464 * t + 2768) (by omega),
    s_val (157464 * t + 2768) (78732 * t + 1384) (by omega)]
  omega

lemma desc_2791 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 2791) < 131072 * t + 2791 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 2791) (393216 * t + 8374) (by omega),
    s_val (393216 * t + 8374) (196608 * t + 4187) (by omega),
    s_val (196608 * t + 4187) (589824 * t + 12562) (by omega),
    s_val (589824 * t + 12562) (294912 * t + 6281) (by omega),
    s_val (294912 * t + 6281) (884736 * t + 18844) (by omega),
    s_val (884736 * t + 18844) (442368 * t + 9422) (by omega),
    s_val (442368 * t + 9422) (221184 * t + 4711) (by omega),
    s_val (221184 * t + 4711) (663552 * t + 14134) (by omega),
    s_val (663552 * t + 14134) (331776 * t + 7067) (by omega),
    s_val (331776 * t + 7067) (995328 * t + 21202) (by omega),
    s_val (995328 * t + 21202) (497664 * t + 10601) (by omega),
    s_val (497664 * t + 10601) (1492992 * t + 31804) (by omega),
    s_val (1492992 * t + 31804) (746496 * t + 15902) (by omega),
    s_val (746496 * t + 15902) (373248 * t + 7951) (by omega),
    s_val (373248 * t + 7951) (1119744 * t + 23854) (by omega),
    s_val (1119744 * t + 23854) (559872 * t + 11927) (by omega),
    s_val (559872 * t + 11927) (1679616 * t + 35782) (by omega),
    s_val (1679616 * t + 35782) (839808 * t + 17891) (by omega),
    s_val (839808 * t + 17891) (2519424 * t + 53674) (by omega),
    s_val (2519424 * t + 53674) (1259712 * t + 26837) (by omega),
    s_val (1259712 * t + 26837) (3779136 * t + 80512) (by omega),
    s_val (3779136 * t + 80512) (1889568 * t + 40256) (by omega),
    s_val (1889568 * t + 40256) (944784 * t + 20128) (by omega),
    s_val (944784 * t + 20128) (472392 * t + 10064) (by omega),
    s_val (472392 * t + 10064) (236196 * t + 5032) (by omega),
    s_val (236196 * t + 5032) (118098 * t + 2516) (by omega)]
  omega

lemma desc_2799 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 2799) < 131072 * t + 2799 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 2799) (393216 * t + 8398) (by omega),
    s_val (393216 * t + 8398) (196608 * t + 4199) (by omega),
    s_val (196608 * t + 4199) (589824 * t + 12598) (by omega),
    s_val (589824 * t + 12598) (294912 * t + 6299) (by omega),
    s_val (294912 * t + 6299) (884736 * t + 18898) (by omega),
    s_val (884736 * t + 18898) (442368 * t + 9449) (by omega),
    s_val (442368 * t + 9449) (1327104 * t + 28348) (by omega),
    s_val (1327104 * t + 28348) (663552 * t + 14174) (by omega),
    s_val (663552 * t + 14174) (331776 * t + 7087) (by omega),
    s_val (331776 * t + 7087) (995328 * t + 21262) (by omega),
    s_val (995328 * t + 21262) (497664 * t + 10631) (by omega),
    s_val (497664 * t + 10631) (1492992 * t + 31894) (by omega),
    s_val (1492992 * t + 31894) (746496 * t + 15947) (by omega),
    s_val (746496 * t + 15947) (2239488 * t + 47842) (by omega),
    s_val (2239488 * t + 47842) (1119744 * t + 23921) (by omega),
    s_val (1119744 * t + 23921) (3359232 * t + 71764) (by omega),
    s_val (3359232 * t + 71764) (1679616 * t + 35882) (by omega),
    s_val (1679616 * t + 35882) (839808 * t + 17941) (by omega),
    s_val (839808 * t + 17941) (2519424 * t + 53824) (by omega),
    s_val (2519424 * t + 53824) (1259712 * t + 26912) (by omega),
    s_val (1259712 * t + 26912) (629856 * t + 13456) (by omega),
    s_val (629856 * t + 13456) (314928 * t + 6728) (by omega),
    s_val (314928 * t + 6728) (157464 * t + 3364) (by omega),
    s_val (157464 * t + 3364) (78732 * t + 1682) (by omega)]
  omega

lemma desc_3303 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 3303) < 131072 * t + 3303 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 3303) (393216 * t + 9910) (by omega),
    s_val (393216 * t + 9910) (196608 * t + 4955) (by omega),
    s_val (196608 * t + 4955) (589824 * t + 14866) (by omega),
    s_val (589824 * t + 14866) (294912 * t + 7433) (by omega),
    s_val (294912 * t + 7433) (884736 * t + 22300) (by omega),
    s_val (884736 * t + 22300) (442368 * t + 11150) (by omega),
    s_val (442368 * t + 11150) (221184 * t + 5575) (by omega),
    s_val (221184 * t + 5575) (663552 * t + 16726) (by omega),
    s_val (663552 * t + 16726) (331776 * t + 8363) (by omega),
    s_val (331776 * t + 8363) (995328 * t + 25090) (by omega),
    s_val (995328 * t + 25090) (497664 * t + 12545) (by omega),
    s_val (497664 * t + 12545) (1492992 * t + 37636) (by omega),
    s_val (1492992 * t + 37636) (746496 * t + 18818) (by omega),
    s_val (746496 * t + 18818) (373248 * t + 9409) (by omega),
    s_val (373248 * t + 9409) (1119744 * t + 28228) (by omega),
    s_val (1119744 * t + 28228) (559872 * t + 14114) (by omega),
    s_val (559872 * t + 14114) (279936 * t + 7057) (by omega),
    s_val (279936 * t + 7057) (839808 * t + 21172) (by omega),
    s_val (839808 * t + 21172) (419904 * t + 10586) (by omega),
    s_val (419904 * t + 10586) (209952 * t + 5293) (by omega),
    s_val (209952 * t + 5293) (629856 * t + 15880) (by omega),
    s_val (629856 * t + 15880) (314928 * t + 7940) (by omega),
    s_val (314928 * t + 7940) (157464 * t + 3970) (by omega),
    s_val (157464 * t + 3970) (78732 * t + 1985) (by omega)]
  omega

lemma desc_3815 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 3815) < 131072 * t + 3815 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 3815) (393216 * t + 11446) (by omega),
    s_val (393216 * t + 11446) (196608 * t + 5723) (by omega),
    s_val (196608 * t + 5723) (589824 * t + 17170) (by omega),
    s_val (589824 * t + 17170) (294912 * t + 8585) (by omega),
    s_val (294912 * t + 8585) (884736 * t + 25756) (by omega),
    s_val (884736 * t + 25756) (442368 * t + 12878) (by omega),
    s_val (442368 * t + 12878) (221184 * t + 6439) (by omega),
    s_val (221184 * t + 6439) (663552 * t + 19318) (by omega),
    s_val (663552 * t + 19318) (331776 * t + 9659) (by omega),
    s_val (331776 * t + 9659) (995328 * t + 28978) (by omega),
    s_val (995328 * t + 28978) (497664 * t + 14489) (by omega),
    s_val (497664 * t + 14489) (1492992 * t + 43468) (by omega),
    s_val (1492992 * t + 43468) (746496 * t + 21734) (by omega),
    s_val (746496 * t + 21734) (373248 * t + 10867) (by omega),
    s_val (373248 * t + 10867) (1119744 * t + 32602) (by omega),
    s_val (1119744 * t + 32602) (559872 * t + 16301) (by omega),
    s_val (559872 * t + 16301) (1679616 * t + 48904) (by omega),
    s_val (1679616 * t + 48904) (839808 * t + 24452) (by omega),
    s_val (839808 * t + 24452) (419904 * t + 12226) (by omega),
    s_val (419904 * t + 12226) (209952 * t + 6113) (by omega),
    s_val (209952 * t + 6113) (629856 * t + 18340) (by omega),
    s_val (629856 * t + 18340) (314928 * t + 9170) (by omega),
    s_val (314928 * t + 9170) (157464 * t + 4585) (by omega),
    s_val (157464 * t + 4585) (472392 * t + 13756) (by omega),
    s_val (472392 * t + 13756) (236196 * t + 6878) (by omega),
    s_val (236196 * t + 6878) (118098 * t + 3439) (by omega)]
  omega

lemma desc_16635 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 16635) < 131072 * t + 16635 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 16635) (393216 * t + 49906) (by omega),
    s_val (393216 * t + 49906) (196608 * t + 24953) (by omega),
    s_val (196608 * t + 24953) (589824 * t + 74860) (by omega),
    s_val (589824 * t + 74860) (294912 * t + 37430) (by omega),
    s_val (294912 * t + 37430) (147456 * t + 18715) (by omega),
    s_val (147456 * t + 18715) (442368 * t + 56146) (by omega),
    s_val (442368 * t + 56146) (221184 * t + 28073) (by omega),
    s_val (221184 * t + 28073) (663552 * t + 84220) (by omega),
    s_val (663552 * t + 84220) (331776 * t + 42110) (by omega),
    s_val (331776 * t + 42110) (165888 * t + 21055) (by omega),
    s_val (165888 * t + 21055) (497664 * t + 63166) (by omega),
    s_val (497664 * t + 63166) (248832 * t + 31583) (by omega),
    s_val (248832 * t + 31583) (746496 * t + 94750) (by omega),
    s_val (746496 * t + 94750) (373248 * t + 47375) (by omega),
    s_val (373248 * t + 47375) (1119744 * t + 142126) (by omega),
    s_val (1119744 * t + 142126) (559872 * t + 71063) (by omega),
    s_val (559872 * t + 71063) (1679616 * t + 213190) (by omega),
    s_val (1679616 * t + 213190) (839808 * t + 106595) (by omega),
    s_val (839808 * t + 106595) (2519424 * t + 319786) (by omega),
    s_val (2519424 * t + 319786) (1259712 * t + 159893) (by omega),
    s_val (1259712 * t + 159893) (3779136 * t + 479680) (by omega),
    s_val (3779136 * t + 479680) (1889568 * t + 239840) (by omega),
    s_val (1889568 * t + 239840) (944784 * t + 119920) (by omega),
    s_val (944784 * t + 119920) (472392 * t + 59960) (by omega),
    s_val (472392 * t + 59960) (236196 * t + 29980) (by omega),
    s_val (236196 * t + 29980) (118098 * t + 14990) (by omega)]
  omega

lemma desc_16863 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 16863) < 131072 * t + 16863 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 16863) (393216 * t + 50590) (by omega),
    s_val (393216 * t + 50590) (196608 * t + 25295) (by omega),
    s_val (196608 * t + 25295) (589824 * t + 75886) (by omega),
    s_val (589824 * t + 75886) (294912 * t + 37943) (by omega),
    s_val (294912 * t + 37943) (884736 * t + 113830) (by omega),
    s_val (884736 * t + 113830) (442368 * t + 56915) (by omega),
    s_val (442368 * t + 56915) (1327104 * t + 170746) (by omega),
    s_val (1327104 * t + 170746) (663552 * t + 85373) (by omega),
    s_val (663552 * t + 85373) (1990656 * t + 256120) (by omega),
    s_val (1990656 * t + 256120) (995328 * t + 128060) (by omega),
    s_val (995328 * t + 128060) (497664 * t + 64030) (by omega),
    s_val (497664 * t + 64030) (248832 * t + 32015) (by omega),
    s_val (248832 * t + 32015) (746496 * t + 96046) (by omega),
    s_val (746496 * t + 96046) (373248 * t + 48023) (by omega),
    s_val (373248 * t + 48023) (1119744 * t + 144070) (by omega),
    s_val (1119744 * t + 144070) (559872 * t + 72035) (by omega),
    s_val (559872 * t + 72035) (1679616 * t + 216106) (by omega),
    s_val (1679616 * t + 216106) (839808 * t + 108053) (by omega),
    s_val (839808 * t + 108053) (2519424 * t + 324160) (by omega),
    s_val (2519424 * t + 324160) (1259712 * t + 162080) (by omega),
    s_val (1259712 * t + 162080) (629856 * t + 81040) (by omega),
    s_val (629856 * t + 81040) (314928 * t + 40520) (by omega),
    s_val (314928 * t + 40520) (157464 * t + 20260) (by omega),
    s_val (157464 * t + 20260) (78732 * t + 10130) (by omega)]
  omega

lemma desc_16871 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 16871) < 131072 * t + 16871 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 16871) (393216 * t + 50614) (by omega),
    s_val (393216 * t + 50614) (196608 * t + 25307) (by omega),
    s_val (196608 * t + 25307) (589824 * t + 75922) (by omega),
    s_val (589824 * t + 75922) (294912 * t + 37961) (by omega),
    s_val (294912 * t + 37961) (884736 * t + 113884) (by omega),
    s_val (884736 * t + 113884) (442368 * t + 56942) (by omega),
    s_val (442368 * t + 56942) (221184 * t + 28471) (by omega),
    s_val (221184 * t + 28471) (663552 * t + 85414) (by omega),
    s_val (663552 * t + 85414) (331776 * t + 42707) (by omega),
    s_val (331776 * t + 42707) (995328 * t + 128122) (by omega),
    s_val (995328 * t + 128122) (497664 * t + 64061) (by omega),
    s_val (497664 * t + 64061) (1492992 * t + 192184) (by omega),
    s_val (1492992 * t + 192184) (746496 * t + 96092) (by omega),
    s_val (746496 * t + 96092) (373248 * t + 48046) (by omega),
    s_val (373248 * t + 48046) (186624 * t + 24023) (by omega),
    s_val (186624 * t + 24023) (559872 * t + 72070) (by omega),
    s_val (559872 * t + 72070) (279936 * t + 36035) (by omega),
    s_val (279936 * t + 36035) (839808 * t + 108106) (by omega),
    s_val (839808 * t + 108106) (419904 * t + 54053) (by omega),
    s_val (419904 * t + 54053) (1259712 * t + 162160) (by omega),
    s_val (1259712 * t + 162160) (629856 * t + 81080) (by omega),
    s_val (629856 * t + 81080) (314928 * t + 40540) (by omega),
    s_val (314928 * t + 40540) (157464 * t + 20270) (by omega),
    s_val (157464 * t + 20270) (78732 * t + 10135) (by omega)]
  omega

lemma desc_17127 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 17127) < 131072 * t + 17127 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 17127) (393216 * t + 51382) (by omega),
    s_val (393216 * t + 51382) (196608 * t + 25691) (by omega),
    s_val (196608 * t + 25691) (589824 * t + 77074) (by omega),
    s_val (589824 * t + 77074) (294912 * t + 38537) (by omega),
    s_val (294912 * t + 38537) (884736 * t + 115612) (by omega),
    s_val (884736 * t + 115612) (442368 * t + 57806) (by omega),
    s_val (442368 * t + 57806) (221184 * t + 28903) (by omega),
    s_val (221184 * t + 28903) (663552 * t + 86710) (by omega),
    s_val (663552 * t + 86710) (331776 * t + 43355) (by omega),
    s_val (331776 * t + 43355) (995328 * t + 130066) (by omega),
    s_val (995328 * t + 130066) (497664 * t + 65033) (by omega),
    s_val (497664 * t + 65033) (1492992 * t + 195100) (by omega),
    s_val (1492992 * t + 195100) (746496 * t + 97550) (by omega),
    s_val (746496 * t + 97550) (373248 * t + 48775) (by omega),
    s_val (373248 * t + 48775) (1119744 * t + 146326) (by omega),
    s_val (1119744 * t + 146326) (559872 * t + 73163) (by omega),
    s_val (559872 * t + 73163) (1679616 * t + 219490) (by omega),
    s_val (1679616 * t + 219490) (839808 * t + 109745) (by omega),
    s_val (839808 * t + 109745) (2519424 * t + 329236) (by omega),
    s_val (2519424 * t + 329236) (1259712 * t + 164618) (by omega),
    s_val (1259712 * t + 164618) (629856 * t + 82309) (by omega),
    s_val (629856 * t + 82309) (1889568 * t + 246928) (by omega),
    s_val (1889568 * t + 246928) (944784 * t + 123464) (by omega),
    s_val (944784 * t + 123464) (472392 * t + 61732) (by omega),
    s_val (472392 * t + 61732) (236196 * t + 30866) (by omega),
    s_val (236196 * t + 30866) (118098 * t + 15433) (by omega)]
  omega

lemma desc_17135 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 17135) < 131072 * t + 17135 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 17135) (393216 * t + 51406) (by omega),
    s_val (393216 * t + 51406) (196608 * t + 25703) (by omega),
    s_val (196608 * t + 25703) (589824 * t + 77110) (by omega),
    s_val (589824 * t + 77110) (294912 * t + 38555) (by omega),
    s_val (294912 * t + 38555) (884736 * t + 115666) (by omega),
    s_val (884736 * t + 115666) (442368 * t + 57833) (by omega),
    s_val (442368 * t + 57833) (1327104 * t + 173500) (by omega),
    s_val (1327104 * t + 173500) (663552 * t + 86750) (by omega),
    s_val (663552 * t + 86750) (331776 * t + 43375) (by omega),
    s_val (331776 * t + 43375) (995328 * t + 130126) (by omega),
    s_val (995328 * t + 130126) (497664 * t + 65063) (by omega),
    s_val (497664 * t + 65063) (1492992 * t + 195190) (by omega),
    s_val (1492992 * t + 195190) (746496 * t + 97595) (by omega),
    s_val (746496 * t + 97595) (2239488 * t + 292786) (by omega),
    s_val (2239488 * t + 292786) (1119744 * t + 146393) (by omega),
    s_val (1119744 * t + 146393) (3359232 * t + 439180) (by omega),
    s_val (3359232 * t + 439180) (1679616 * t + 219590) (by omega),
    s_val (1679616 * t + 219590) (839808 * t + 109795) (by omega),
    s_val (839808 * t + 109795) (2519424 * t + 329386) (by omega),
    s_val (2519424 * t + 329386) (1259712 * t + 164693) (by omega),
    s_val (1259712 * t + 164693) (3779136 * t + 494080) (by omega),
    s_val (3779136 * t + 494080) (1889568 * t + 247040) (by omega),
    s_val (1889568 * t + 247040) (944784 * t + 123520) (by omega),
    s_val (944784 * t + 123520) (472392 * t + 61760) (by omega),
    s_val (472392 * t + 61760) (236196 * t + 30880) (by omega),
    s_val (236196 * t + 30880) (118098 * t + 15440) (by omega)]
  omega

lemma desc_17147 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 17147) < 131072 * t + 17147 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 17147) (393216 * t + 51442) (by omega),
    s_val (393216 * t + 51442) (196608 * t + 25721) (by omega),
    s_val (196608 * t + 25721) (589824 * t + 77164) (by omega),
    s_val (589824 * t + 77164) (294912 * t + 38582) (by omega),
    s_val (294912 * t + 38582) (147456 * t + 19291) (by omega),
    s_val (147456 * t + 19291) (442368 * t + 57874) (by omega),
    s_val (442368 * t + 57874) (221184 * t + 28937) (by omega),
    s_val (221184 * t + 28937) (663552 * t + 86812) (by omega),
    s_val (663552 * t + 86812) (331776 * t + 43406) (by omega),
    s_val (331776 * t + 43406) (165888 * t + 21703) (by omega),
    s_val (165888 * t + 21703) (497664 * t + 65110) (by omega),
    s_val (497664 * t + 65110) (248832 * t + 32555) (by omega),
    s_val (248832 * t + 32555) (746496 * t + 97666) (by omega),
    s_val (746496 * t + 97666) (373248 * t + 48833) (by omega),
    s_val (373248 * t + 48833) (1119744 * t + 146500) (by omega),
    s_val (1119744 * t + 146500) (559872 * t + 73250) (by omega),
    s_val (559872 * t + 73250) (279936 * t + 36625) (by omega),
    s_val (279936 * t + 36625) (839808 * t + 109876) (by omega),
    s_val (839808 * t + 109876) (419904 * t + 54938) (by omega),
    s_val (419904 * t + 54938) (209952 * t + 27469) (by omega),
    s_val (209952 * t + 27469) (629856 * t + 82408) (by omega),
    s_val (629856 * t + 82408) (314928 * t + 41204) (by omega),
    s_val (314928 * t + 41204) (157464 * t + 20602) (by omega),
    s_val (157464 * t + 20602) (78732 * t + 10301) (by omega)]
  omega

lemma desc_17391 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 17391) < 131072 * t + 17391 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 17391) (393216 * t + 52174) (by omega),
    s_val (393216 * t + 52174) (196608 * t + 26087) (by omega),
    s_val (196608 * t + 26087) (589824 * t + 78262) (by omega),
    s_val (589824 * t + 78262) (294912 * t + 39131) (by omega),
    s_val (294912 * t + 39131) (884736 * t + 117394) (by omega),
    s_val (884736 * t + 117394) (442368 * t + 58697) (by omega),
    s_val (442368 * t + 58697) (1327104 * t + 176092) (by omega),
    s_val (1327104 * t + 176092) (663552 * t + 88046) (by omega),
    s_val (663552 * t + 88046) (331776 * t + 44023) (by omega),
    s_val (331776 * t + 44023) (995328 * t + 132070) (by omega),
    s_val (995328 * t + 132070) (497664 * t + 66035) (by omega),
    s_val (497664 * t + 66035) (1492992 * t + 198106) (by omega),
    s_val (1492992 * t + 198106) (746496 * t + 99053) (by omega),
    s_val (746496 * t + 99053) (2239488 * t + 297160) (by omega),
    s_val (2239488 * t + 297160) (1119744 * t + 148580) (by omega),
    s_val (1119744 * t + 148580) (559872 * t + 74290) (by omega),
    s_val (559872 * t + 74290) (279936 * t + 37145) (by omega),
    s_val (279936 * t + 37145) (839808 * t + 111436) (by omega),
    s_val (839808 * t + 111436) (419904 * t + 55718) (by omega),
    s_val (419904 * t + 55718) (209952 * t + 27859) (by omega),
    s_val (209952 * t + 27859) (629856 * t + 83578) (by omega),
    s_val (629856 * t + 83578) (314928 * t + 41789) (by omega),
    s_val (314928 * t + 41789) (944784 * t + 125368) (by omega),
    s_val (944784 * t + 125368) (472392 * t + 62684) (by omega),
    s_val (472392 * t + 62684) (236196 * t + 31342) (by omega),
    s_val (236196 * t + 31342) (118098 * t + 15671) (by omega)]
  omega

lemma desc_17659 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 17659) < 131072 * t + 17659 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 17659) (393216 * t + 52978) (by omega),
    s_val (393216 * t + 52978) (196608 * t + 26489) (by omega),
    s_val (196608 * t + 26489) (589824 * t + 79468) (by omega),
    s_val (589824 * t + 79468) (294912 * t + 39734) (by omega),
    s_val (294912 * t + 39734) (147456 * t + 19867) (by omega),
    s_val (147456 * t + 19867) (442368 * t + 59602) (by omega),
    s_val (442368 * t + 59602) (221184 * t + 29801) (by omega),
    s_val (221184 * t + 29801) (663552 * t + 89404) (by omega),
    s_val (663552 * t + 89404) (331776 * t + 44702) (by omega),
    s_val (331776 * t + 44702) (165888 * t + 22351) (by omega),
    s_val (165888 * t + 22351) (497664 * t + 67054) (by omega),
    s_val (497664 * t + 67054) (248832 * t + 33527) (by omega),
    s_val (248832 * t + 33527) (746496 * t + 100582) (by omega),
    s_val (746496 * t + 100582) (373248 * t + 50291) (by omega),
    s_val (373248 * t + 50291) (1119744 * t + 150874) (by omega),
    s_val (1119744 * t + 150874) (559872 * t + 75437) (by omega),
    s_val (559872 * t + 75437) (1679616 * t + 226312) (by omega),
    s_val (1679616 * t + 226312) (839808 * t + 113156) (by omega),
    s_val (839808 * t + 113156) (419904 * t + 56578) (by omega),
    s_val (419904 * t + 56578) (209952 * t + 28289) (by omega),
    s_val (209952 * t + 28289) (629856 * t + 84868) (by omega),
    s_val (629856 * t + 84868) (314928 * t + 42434) (by omega),
    s_val (314928 * t + 42434) (157464 * t + 21217) (by omega),
    s_val (157464 * t + 21217) (472392 * t + 63652) (by omega),
    s_val (472392 * t + 63652) (236196 * t + 31826) (by omega),
    s_val (236196 * t + 31826) (118098 * t + 15913) (by omega)]
  omega

lemma desc_18159 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 18159) < 131072 * t + 18159 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 18159) (393216 * t + 54478) (by omega),
    s_val (393216 * t + 54478) (196608 * t + 27239) (by omega),
    s_val (196608 * t + 27239) (589824 * t + 81718) (by omega),
    s_val (589824 * t + 81718) (294912 * t + 40859) (by omega),
    s_val (294912 * t + 40859) (884736 * t + 122578) (by omega),
    s_val (884736 * t + 122578) (442368 * t + 61289) (by omega),
    s_val (442368 * t + 61289) (1327104 * t + 183868) (by omega),
    s_val (1327104 * t + 183868) (663552 * t + 91934) (by omega),
    s_val (663552 * t + 91934) (331776 * t + 45967) (by omega),
    s_val (331776 * t + 45967) (995328 * t + 137902) (by omega),
    s_val (995328 * t + 137902) (497664 * t + 68951) (by omega),
    s_val (497664 * t + 68951) (1492992 * t + 206854) (by omega),
    s_val (1492992 * t + 206854) (746496 * t + 103427) (by omega),
    s_val (746496 * t + 103427) (2239488 * t + 310282) (by omega),
    s_val (2239488 * t + 310282) (1119744 * t + 155141) (by omega),
    s_val (1119744 * t + 155141) (3359232 * t + 465424) (by omega),
    s_val (3359232 * t + 465424) (1679616 * t + 232712) (by omega),
    s_val (1679616 * t + 232712) (839808 * t + 116356) (by omega),
    s_val (839808 * t + 116356) (419904 * t + 58178) (by omega),
    s_val (419904 * t + 58178) (209952 * t + 29089) (by omega),
    s_val (209952 * t + 29089) (629856 * t + 87268) (by omega),
    s_val (629856 * t + 87268) (314928 * t + 43634) (by omega),
    s_val (314928 * t + 43634) (157464 * t + 21817) (by omega),
    s_val (157464 * t + 21817) (472392 * t + 65452) (by omega),
    s_val (472392 * t + 65452) (236196 * t + 32726) (by omega),
    s_val (236196 * t + 32726) (118098 * t + 16363) (by omega)]
  omega

lemma desc_18919 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 18919) < 131072 * t + 18919 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 18919) (393216 * t + 56758) (by omega),
    s_val (393216 * t + 56758) (196608 * t + 28379) (by omega),
    s_val (196608 * t + 28379) (589824 * t + 85138) (by omega),
    s_val (589824 * t + 85138) (294912 * t + 42569) (by omega),
    s_val (294912 * t + 42569) (884736 * t + 127708) (by omega),
    s_val (884736 * t + 127708) (442368 * t + 63854) (by omega),
    s_val (442368 * t + 63854) (221184 * t + 31927) (by omega),
    s_val (221184 * t + 31927) (663552 * t + 95782) (by omega),
    s_val (663552 * t + 95782) (331776 * t + 47891) (by omega),
    s_val (331776 * t + 47891) (995328 * t + 143674) (by omega),
    s_val (995328 * t + 143674) (497664 * t + 71837) (by omega),
    s_val (497664 * t + 71837) (1492992 * t + 215512) (by omega),
    s_val (1492992 * t + 215512) (746496 * t + 107756) (by omega),
    s_val (746496 * t + 107756) (373248 * t + 53878) (by omega),
    s_val (373248 * t + 53878) (186624 * t + 26939) (by omega),
    s_val (186624 * t + 26939) (559872 * t + 80818) (by omega),
    s_val (559872 * t + 80818) (279936 * t + 40409) (by omega),
    s_val (279936 * t + 40409) (839808 * t + 121228) (by omega),
    s_val (839808 * t + 121228) (419904 * t + 60614) (by omega),
    s_val (419904 * t + 60614) (209952 * t + 30307) (by omega),
    s_val (209952 * t + 30307) (629856 * t + 90922) (by omega),
    s_val (629856 * t + 90922) (314928 * t + 45461) (by omega),
    s_val (314928 * t + 45461) (944784 * t + 136384) (by omega),
    s_val (944784 * t + 136384) (472392 * t + 68192) (by omega),
    s_val (472392 * t + 68192) (236196 * t + 34096) (by omega),
    s_val (236196 * t + 34096) (118098 * t + 17048) (by omega)]
  omega

lemma desc_19199 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 19199) < 131072 * t + 19199 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 19199) (393216 * t + 57598) (by omega),
    s_val (393216 * t + 57598) (196608 * t + 28799) (by omega),
    s_val (196608 * t + 28799) (589824 * t + 86398) (by omega),
    s_val (589824 * t + 86398) (294912 * t + 43199) (by omega),
    s_val (294912 * t + 43199) (884736 * t + 129598) (by omega),
    s_val (884736 * t + 129598) (442368 * t + 64799) (by omega),
    s_val (442368 * t + 64799) (1327104 * t + 194398) (by omega),
    s_val (1327104 * t + 194398) (663552 * t + 97199) (by omega),
    s_val (663552 * t + 97199) (1990656 * t + 291598) (by omega),
    s_val (1990656 * t + 291598) (995328 * t + 145799) (by omega),
    s_val (995328 * t + 145799) (2985984 * t + 437398) (by omega),
    s_val (2985984 * t + 437398) (1492992 * t + 218699) (by omega),
    s_val (1492992 * t + 218699) (4478976 * t + 656098) (by omega),
    s_val (4478976 * t + 656098) (2239488 * t + 328049) (by omega),
    s_val (2239488 * t + 328049) (6718464 * t + 984148) (by omega),
    s_val (6718464 * t + 984148) (3359232 * t + 492074) (by omega),
    s_val (3359232 * t + 492074) (1679616 * t + 246037) (by omega),
    s_val (1679616 * t + 246037) (5038848 * t + 738112) (by omega),
    s_val (5038848 * t + 738112) (2519424 * t + 369056) (by omega),
    s_val (2519424 * t + 369056) (1259712 * t + 184528) (by omega),
    s_val (1259712 * t + 184528) (629856 * t + 92264) (by omega),
    s_val (629856 * t + 92264) (314928 * t + 46132) (by omega),
    s_val (314928 * t + 46132) (157464 * t + 23066) (by omega),
    s_val (157464 * t + 23066) (78732 * t + 11533) (by omega)]
  omega

lemma desc_19687 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 19687) < 131072 * t + 19687 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 19687) (393216 * t + 59062) (by omega),
    s_val (393216 * t + 59062) (196608 * t + 29531) (by omega),
    s_val (196608 * t + 29531) (589824 * t + 88594) (by omega),
    s_val (589824 * t + 88594) (294912 * t + 44297) (by omega),
    s_val (294912 * t + 44297) (884736 * t + 132892) (by omega),
    s_val (884736 * t + 132892) (442368 * t + 66446) (by omega),
    s_val (442368 * t + 66446) (221184 * t + 33223) (by omega),
    s_val (221184 * t + 33223) (663552 * t + 99670) (by omega),
    s_val (663552 * t + 99670) (331776 * t + 49835) (by omega),
    s_val (331776 * t + 49835) (995328 * t + 149506) (by omega),
    s_val (995328 * t + 149506) (497664 * t + 74753) (by omega),
    s_val (497664 * t + 74753) (1492992 * t + 224260) (by omega),
    s_val (1492992 * t + 224260) (746496 * t + 112130) (by omega),
    s_val (746496 * t + 112130) (373248 * t + 56065) (by omega),
    s_val (373248 * t + 56065) (1119744 * t + 168196) (by omega),
    s_val (1119744 * t + 168196) (559872 * t + 84098) (by omega),
    s_val (559872 * t + 84098) (279936 * t + 42049) (by omega),
    s_val (279936 * t + 42049) (839808 * t + 126148) (by omega),
    s_val (839808 * t + 126148) (419904 * t + 63074) (by omega),
    s_val (419904 * t + 63074) (209952 * t + 31537) (by omega),
    s_val (209952 * t + 31537) (629856 * t + 94612) (by omega),
    s_val (629856 * t + 94612) (314928 * t + 47306) (by omega),
    s_val (314928 * t + 47306) (157464 * t + 23653) (by omega),
    s_val (157464 * t + 23653) (472392 * t + 70960) (by omega),
    s_val (472392 * t + 70960) (236196 * t + 35480) (by omega),
    s_val (236196 * t + 35480) (118098 * t + 17740) (by omega)]
  omega

lemma desc_19707 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 19707) < 131072 * t + 19707 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 19707) (393216 * t + 59122) (by omega),
    s_val (393216 * t + 59122) (196608 * t + 29561) (by omega),
    s_val (196608 * t + 29561) (589824 * t + 88684) (by omega),
    s_val (589824 * t + 88684) (294912 * t + 44342) (by omega),
    s_val (294912 * t + 44342) (147456 * t + 22171) (by omega),
    s_val (147456 * t + 22171) (442368 * t + 66514) (by omega),
    s_val (442368 * t + 66514) (221184 * t + 33257) (by omega),
    s_val (221184 * t + 33257) (663552 * t + 99772) (by omega),
    s_val (663552 * t + 99772) (331776 * t + 49886) (by omega),
    s_val (331776 * t + 49886) (165888 * t + 24943) (by omega),
    s_val (165888 * t + 24943) (497664 * t + 74830) (by omega),
    s_val (497664 * t + 74830) (248832 * t + 37415) (by omega),
    s_val (248832 * t + 37415) (746496 * t + 112246) (by omega),
    s_val (746496 * t + 112246) (373248 * t + 56123) (by omega),
    s_val (373248 * t + 56123) (1119744 * t + 168370) (by omega),
    s_val (1119744 * t + 168370) (559872 * t + 84185) (by omega),
    s_val (559872 * t + 84185) (1679616 * t + 252556) (by omega),
    s_val (1679616 * t + 252556) (839808 * t + 126278) (by omega),
    s_val (839808 * t + 126278) (419904 * t + 63139) (by omega),
    s_val (419904 * t + 63139) (1259712 * t + 189418) (by omega),
    s_val (1259712 * t + 189418) (629856 * t + 94709) (by omega),
    s_val (629856 * t + 94709) (1889568 * t + 284128) (by omega),
    s_val (1889568 * t + 284128) (944784 * t + 142064) (by omega),
    s_val (944784 * t + 142064) (472392 * t + 71032) (by omega),
    s_val (472392 * t + 71032) (236196 * t + 35516) (by omega),
    s_val (236196 * t + 35516) (118098 * t + 17758) (by omega)]
  omega

lemma desc_20199 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 20199) < 131072 * t + 20199 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 20199) (393216 * t + 60598) (by omega),
    s_val (393216 * t + 60598) (196608 * t + 30299) (by omega),
    s_val (196608 * t + 30299) (589824 * t + 90898) (by omega),
    s_val (589824 * t + 90898) (294912 * t + 45449) (by omega),
    s_val (294912 * t + 45449) (884736 * t + 136348) (by omega),
    s_val (884736 * t + 136348) (442368 * t + 68174) (by omega),
    s_val (442368 * t + 68174) (221184 * t + 34087) (by omega),
    s_val (221184 * t + 34087) (663552 * t + 102262) (by omega),
    s_val (663552 * t + 102262) (331776 * t + 51131) (by omega),
    s_val (331776 * t + 51131) (995328 * t + 153394) (by omega),
    s_val (995328 * t + 153394) (497664 * t + 76697) (by omega),
    s_val (497664 * t + 76697) (1492992 * t + 230092) (by omega),
    s_val (1492992 * t + 230092) (746496 * t + 115046) (by omega),
    s_val (746496 * t + 115046) (373248 * t + 57523) (by omega),
    s_val (373248 * t + 57523) (1119744 * t + 172570) (by omega),
    s_val (1119744 * t + 172570) (559872 * t + 86285) (by omega),
    s_val (559872 * t + 86285) (1679616 * t + 258856) (by omega),
    s_val (1679616 * t + 258856) (839808 * t + 129428) (by omega),
    s_val (839808 * t + 129428) (419904 * t + 64714) (by omega),
    s_val (419904 * t + 64714) (209952 * t + 32357) (by omega),
    s_val (209952 * t + 32357) (629856 * t + 97072) (by omega),
    s_val (629856 * t + 97072) (314928 * t + 48536) (by omega),
    s_val (314928 * t + 48536) (157464 * t + 24268) (by omega),
    s_val (157464 * t + 24268) (78732 * t + 12134) (by omega)]
  omega

lemma desc_20207 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 20207) < 131072 * t + 20207 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 20207) (393216 * t + 60622) (by omega),
    s_val (393216 * t + 60622) (196608 * t + 30311) (by omega),
    s_val (196608 * t + 30311) (589824 * t + 90934) (by omega),
    s_val (589824 * t + 90934) (294912 * t + 45467) (by omega),
    s_val (294912 * t + 45467) (884736 * t + 136402) (by omega),
    s_val (884736 * t + 136402) (442368 * t + 68201) (by omega),
    s_val (442368 * t + 68201) (1327104 * t + 204604) (by omega),
    s_val (1327104 * t + 204604) (663552 * t + 102302) (by omega),
    s_val (663552 * t + 102302) (331776 * t + 51151) (by omega),
    s_val (331776 * t + 51151) (995328 * t + 153454) (by omega),
    s_val (995328 * t + 153454) (497664 * t + 76727) (by omega),
    s_val (497664 * t + 76727) (1492992 * t + 230182) (by omega),
    s_val (1492992 * t + 230182) (746496 * t + 115091) (by omega),
    s_val (746496 * t + 115091) (2239488 * t + 345274) (by omega),
    s_val (2239488 * t + 345274) (1119744 * t + 172637) (by omega),
    s_val (1119744 * t + 172637) (3359232 * t + 517912) (by omega),
    s_val (3359232 * t + 517912) (1679616 * t + 258956) (by omega),
    s_val (1679616 * t + 258956) (839808 * t + 129478) (by omega),
    s_val (839808 * t + 129478) (419904 * t + 64739) (by omega),
    s_val (419904 * t + 64739) (1259712 * t + 194218) (by omega),
    s_val (1259712 * t + 194218) (629856 * t + 97109) (by omega),
    s_val (629856 * t + 97109) (1889568 * t + 291328) (by omega),
    s_val (1889568 * t + 291328) (944784 * t + 145664) (by omega),
    s_val (944784 * t + 145664) (472392 * t + 72832) (by omega),
    s_val (472392 * t + 72832) (236196 * t + 36416) (by omega),
    s_val (236196 * t + 36416) (118098 * t + 18208) (by omega)]
  omega

lemma desc_33007 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 33007) < 131072 * t + 33007 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 33007) (393216 * t + 99022) (by omega),
    s_val (393216 * t + 99022) (196608 * t + 49511) (by omega),
    s_val (196608 * t + 49511) (589824 * t + 148534) (by omega),
    s_val (589824 * t + 148534) (294912 * t + 74267) (by omega),
    s_val (294912 * t + 74267) (884736 * t + 222802) (by omega),
    s_val (884736 * t + 222802) (442368 * t + 111401) (by omega),
    s_val (442368 * t + 111401) (1327104 * t + 334204) (by omega),
    s_val (1327104 * t + 334204) (663552 * t + 167102) (by omega),
    s_val (663552 * t + 167102) (331776 * t + 83551) (by omega),
    s_val (331776 * t + 83551) (995328 * t + 250654) (by omega),
    s_val (995328 * t + 250654) (497664 * t + 125327) (by omega),
    s_val (497664 * t + 125327) (1492992 * t + 375982) (by omega),
    s_val (1492992 * t + 375982) (746496 * t + 187991) (by omega),
    s_val (746496 * t + 187991) (2239488 * t + 563974) (by omega),
    s_val (2239488 * t + 563974) (1119744 * t + 281987) (by omega),
    s_val (1119744 * t + 281987) (3359232 * t + 845962) (by omega),
    s_val (3359232 * t + 845962) (1679616 * t + 422981) (by omega),
    s_val (1679616 * t + 422981) (5038848 * t + 1268944) (by omega),
    s_val (5038848 * t + 1268944) (2519424 * t + 634472) (by omega),
    s_val (2519424 * t + 634472) (1259712 * t + 317236) (by omega),
    s_val (1259712 * t + 317236) (629856 * t + 158618) (by omega),
    s_val (629856 * t + 158618) (314928 * t + 79309) (by omega),
    s_val (314928 * t + 79309) (944784 * t + 237928) (by omega),
    s_val (944784 * t + 237928) (472392 * t + 118964) (by omega),
    s_val (472392 * t + 118964) (236196 * t + 59482) (by omega),
    s_val (236196 * t + 59482) (118098 * t + 29741) (by omega)]
  omega

lemma desc_33255 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 33255) < 131072 * t + 33255 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 33255) (393216 * t + 99766) (by omega),
    s_val (393216 * t + 99766) (196608 * t + 49883) (by omega),
    s_val (196608 * t + 49883) (589824 * t + 149650) (by omega),
    s_val (589824 * t + 149650) (294912 * t + 74825) (by omega),
    s_val (294912 * t + 74825) (884736 * t + 224476) (by omega),
    s_val (884736 * t + 224476) (442368 * t + 112238) (by omega),
    s_val (442368 * t + 112238) (221184 * t + 56119) (by omega),
    s_val (221184 * t + 56119) (663552 * t + 168358) (by omega),
    s_val (663552 * t + 168358) (331776 * t + 84179) (by omega),
    s_val (331776 * t + 84179) (995328 * t + 252538) (by omega),
    s_val (995328 * t + 252538) (497664 * t + 126269) (by omega),
    s_val (497664 * t + 126269) (1492992 * t + 378808) (by omega),
    s_val (1492992 * t + 378808) (746496 * t + 189404) (by omega),
    s_val (746496 * t + 189404) (373248 * t + 94702) (by omega),
    s_val (373248 * t + 94702) (186624 * t + 47351) (by omega),
    s_val (186624 * t + 47351) (559872 * t + 142054) (by omega),
    s_val (559872 * t + 142054) (279936 * t + 71027) (by omega),
    s_val (279936 * t + 71027) (839808 * t + 213082) (by omega),
    s_val (839808 * t + 213082) (419904 * t + 106541) (by omega),
    s_val (419904 * t + 106541) (1259712 * t + 319624) (by omega),
    s_val (1259712 * t + 319624) (629856 * t + 159812) (by omega),
    s_val (629856 * t + 159812) (314928 * t + 79906) (by omega),
    s_val (314928 * t + 79906) (157464 * t + 39953) (by omega),
    s_val (157464 * t + 39953) (472392 * t + 119860) (by omega),
    s_val (472392 * t + 119860) (236196 * t + 59930) (by omega),
    s_val (236196 * t + 59930) (118098 * t + 29965) (by omega)]
  omega

lemma desc_33531 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 33531) < 131072 * t + 33531 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 33531) (393216 * t + 100594) (by omega),
    s_val (393216 * t + 100594) (196608 * t + 50297) (by omega),
    s_val (196608 * t + 50297) (589824 * t + 150892) (by omega),
    s_val (589824 * t + 150892) (294912 * t + 75446) (by omega),
    s_val (294912 * t + 75446) (147456 * t + 37723) (by omega),
    s_val (147456 * t + 37723) (442368 * t + 113170) (by omega),
    s_val (442368 * t + 113170) (221184 * t + 56585) (by omega),
    s_val (221184 * t + 56585) (663552 * t + 169756) (by omega),
    s_val (663552 * t + 169756) (331776 * t + 84878) (by omega),
    s_val (331776 * t + 84878) (165888 * t + 42439) (by omega),
    s_val (165888 * t + 42439) (497664 * t + 127318) (by omega),
    s_val (497664 * t + 127318) (248832 * t + 63659) (by omega),
    s_val (248832 * t + 63659) (746496 * t + 190978) (by omega),
    s_val (746496 * t + 190978) (373248 * t + 95489) (by omega),
    s_val (373248 * t + 95489) (1119744 * t + 286468) (by omega),
    s_val (1119744 * t + 286468) (559872 * t + 143234) (by omega),
    s_val (559872 * t + 143234) (279936 * t + 71617) (by omega),
    s_val (279936 * t + 71617) (839808 * t + 214852) (by omega),
    s_val (839808 * t + 214852) (419904 * t + 107426) (by omega),
    s_val (419904 * t + 107426) (209952 * t + 53713) (by omega),
    s_val (209952 * t + 53713) (629856 * t + 161140) (by omega),
    s_val (629856 * t + 161140) (314928 * t + 80570) (by omega),
    s_val (314928 * t + 80570) (157464 * t + 40285) (by omega),
    s_val (157464 * t + 40285) (472392 * t + 120856) (by omega),
    s_val (472392 * t + 120856) (236196 * t + 60428) (by omega),
    s_val (236196 * t + 60428) (118098 * t + 30214) (by omega)]
  omega

lemma desc_34043 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 34043) < 131072 * t + 34043 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 34043) (393216 * t + 102130) (by omega),
    s_val (393216 * t + 102130) (196608 * t + 51065) (by omega),
    s_val (196608 * t + 51065) (589824 * t + 153196) (by omega),
    s_val (589824 * t + 153196) (294912 * t + 76598) (by omega),
    s_val (294912 * t + 76598) (147456 * t + 38299) (by omega),
    s_val (147456 * t + 38299) (442368 * t + 114898) (by omega),
    s_val (442368 * t + 114898) (221184 * t + 57449) (by omega),
    s_val (221184 * t + 57449) (663552 * t + 172348) (by omega),
    s_val (663552 * t + 172348) (331776 * t + 86174) (by omega),
    s_val (331776 * t + 86174) (165888 * t + 43087) (by omega),
    s_val (165888 * t + 43087) (497664 * t + 129262) (by omega),
    s_val (497664 * t + 129262) (248832 * t + 64631) (by omega),
    s_val (248832 * t + 64631) (746496 * t + 193894) (by omega),
    s_val (746496 * t + 193894) (373248 * t + 96947) (by omega),
    s_val (373248 * t + 96947) (1119744 * t + 290842) (by omega),
    s_val (1119744 * t + 290842) (559872 * t + 145421) (by omega),
    s_val (559872 * t + 145421) (1679616 * t + 436264) (by omega),
    s_val (1679616 * t + 436264) (839808 * t + 218132) (by omega),
    s_val (839808 * t + 218132) (419904 * t + 109066) (by omega),
    s_val (419904 * t + 109066) (209952 * t + 54533) (by omega),
    s_val (209952 * t + 54533) (629856 * t + 163600) (by omega),
    s_val (629856 * t + 163600) (314928 * t + 81800) (by omega),
    s_val (314928 * t + 81800) (157464 * t + 40900) (by omega),
    s_val (157464 * t + 40900) (78732 * t + 20450) (by omega)]
  omega

lemma desc_34271 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 34271) < 131072 * t + 34271 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 34271) (393216 * t + 102814) (by omega),
    s_val (393216 * t + 102814) (196608 * t + 51407) (by omega),
    s_val (196608 * t + 51407) (589824 * t + 154222) (by omega),
    s_val (589824 * t + 154222) (294912 * t + 77111) (by omega),
    s_val (294912 * t + 77111) (884736 * t + 231334) (by omega),
    s_val (884736 * t + 231334) (442368 * t + 115667) (by omega),
    s_val (442368 * t + 115667) (1327104 * t + 347002) (by omega),
    s_val (1327104 * t + 347002) (663552 * t + 173501) (by omega),
    s_val (663552 * t + 173501) (1990656 * t + 520504) (by omega),
    s_val (1990656 * t + 520504) (995328 * t + 260252) (by omega),
    s_val (995328 * t + 260252) (497664 * t + 130126) (by omega),
    s_val (497664 * t + 130126) (248832 * t + 65063) (by omega),
    s_val (248832 * t + 65063) (746496 * t + 195190) (by omega),
    s_val (746496 * t + 195190) (373248 * t + 97595) (by omega),
    s_val (373248 * t + 97595) (1119744 * t + 292786) (by omega),
    s_val (1119744 * t + 292786) (559872 * t + 146393) (by omega),
    s_val (559872 * t + 146393) (1679616 * t + 439180) (by omega),
    s_val (1679616 * t + 439180) (839808 * t + 219590) (by omega),
    s_val (839808 * t + 219590) (419904 * t + 109795) (by omega),
    s_val (419904 * t + 109795) (1259712 * t + 329386) (by omega),
    s_val (1259712 * t + 329386) (629856 * t + 164693) (by omega),
    s_val (629856 * t + 164693) (1889568 * t + 494080) (by omega),
    s_val (1889568 * t + 494080) (944784 * t + 247040) (by omega),
    s_val (944784 * t + 247040) (472392 * t + 123520) (by omega),
    s_val (472392 * t + 123520) (236196 * t + 61760) (by omega),
    s_val (236196 * t + 61760) (118098 * t + 30880) (by omega)]
  omega

lemma desc_34535 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 34535) < 131072 * t + 34535 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 34535) (393216 * t + 103606) (by omega),
    s_val (393216 * t + 103606) (196608 * t + 51803) (by omega),
    s_val (196608 * t + 51803) (589824 * t + 155410) (by omega),
    s_val (589824 * t + 155410) (294912 * t + 77705) (by omega),
    s_val (294912 * t + 77705) (884736 * t + 233116) (by omega),
    s_val (884736 * t + 233116) (442368 * t + 116558) (by omega),
    s_val (442368 * t + 116558) (221184 * t + 58279) (by omega),
    s_val (221184 * t + 58279) (663552 * t + 174838) (by omega),
    s_val (663552 * t + 174838) (331776 * t + 87419) (by omega),
    s_val (331776 * t + 87419) (995328 * t + 262258) (by omega),
    s_val (995328 * t + 262258) (497664 * t + 131129) (by omega),
    s_val (497664 * t + 131129) (1492992 * t + 393388) (by omega),
    s_val (1492992 * t + 393388) (746496 * t + 196694) (by omega),
    s_val (746496 * t + 196694) (373248 * t + 98347) (by omega),
    s_val (373248 * t + 98347) (1119744 * t + 295042) (by omega),
    s_val (1119744 * t + 295042) (559872 * t + 147521) (by omega),
    s_val (559872 * t + 147521) (1679616 * t + 442564) (by omega),
    s_val (1679616 * t + 442564) (839808 * t + 221282) (by omega),
    s_val (839808 * t + 221282) (419904 * t + 110641) (by omega),
    s_val (419904 * t + 110641) (1259712 * t + 331924) (by omega),
    s_val (1259712 * t + 331924) (629856 * t + 165962) (by omega),
    s_val (629856 * t + 165962) (314928 * t + 82981) (by omega),
    s_val (314928 * t + 82981) (944784 * t + 248944) (by omega),
    s_val (944784 * t + 248944) (472392 * t + 124472) (by omega),
    s_val (472392 * t + 124472) (236196 * t + 62236) (by omega),
    s_val (236196 * t + 62236) (118098 * t + 31118) (by omega)]
  omega

lemma desc_34543 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 34543) < 131072 * t + 34543 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 34543) (393216 * t + 103630) (by omega),
    s_val (393216 * t + 103630) (196608 * t + 51815) (by omega),
    s_val (196608 * t + 51815) (589824 * t + 155446) (by omega),
    s_val (589824 * t + 155446) (294912 * t + 77723) (by omega),
    s_val (294912 * t + 77723) (884736 * t + 233170) (by omega),
    s_val (884736 * t + 233170) (442368 * t + 116585) (by omega),
    s_val (442368 * t + 116585) (1327104 * t + 349756) (by omega),
    s_val (1327104 * t + 349756) (663552 * t + 174878) (by omega),
    s_val (663552 * t + 174878) (331776 * t + 87439) (by omega),
    s_val (331776 * t + 87439) (995328 * t + 262318) (by omega),
    s_val (995328 * t + 262318) (497664 * t + 131159) (by omega),
    s_val (497664 * t + 131159) (1492992 * t + 393478) (by omega),
    s_val (1492992 * t + 393478) (746496 * t + 196739) (by omega),
    s_val (746496 * t + 196739) (2239488 * t + 590218) (by omega),
    s_val (2239488 * t + 590218) (1119744 * t + 295109) (by omega),
    s_val (1119744 * t + 295109) (3359232 * t + 885328) (by omega),
    s_val (3359232 * t + 885328) (1679616 * t + 442664) (by omega),
    s_val (1679616 * t + 442664) (839808 * t + 221332) (by omega),
    s_val (839808 * t + 221332) (419904 * t + 110666) (by omega),
    s_val (419904 * t + 110666) (209952 * t + 55333) (by omega),
    s_val (209952 * t + 55333) (629856 * t + 166000) (by omega),
    s_val (629856 * t + 166000) (314928 * t + 83000) (by omega),
    s_val (314928 * t + 83000) (157464 * t + 41500) (by omega),
    s_val (157464 * t + 41500) (78732 * t + 20750) (by omega)]
  omega

lemma desc_35047 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 35047) < 131072 * t + 35047 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 35047) (393216 * t + 105142) (by omega),
    s_val (393216 * t + 105142) (196608 * t + 52571) (by omega),
    s_val (196608 * t + 52571) (589824 * t + 157714) (by omega),
    s_val (589824 * t + 157714) (294912 * t + 78857) (by omega),
    s_val (294912 * t + 78857) (884736 * t + 236572) (by omega),
    s_val (884736 * t + 236572) (442368 * t + 118286) (by omega),
    s_val (442368 * t + 118286) (221184 * t + 59143) (by omega),
    s_val (221184 * t + 59143) (663552 * t + 177430) (by omega),
    s_val (663552 * t + 177430) (331776 * t + 88715) (by omega),
    s_val (331776 * t + 88715) (995328 * t + 266146) (by omega),
    s_val (995328 * t + 266146) (497664 * t + 133073) (by omega),
    s_val (497664 * t + 133073) (1492992 * t + 399220) (by omega),
    s_val (1492992 * t + 399220) (746496 * t + 199610) (by omega),
    s_val (746496 * t + 199610) (373248 * t + 99805) (by omega),
    s_val (373248 * t + 99805) (1119744 * t + 299416) (by omega),
    s_val (1119744 * t + 299416) (559872 * t + 149708) (by omega),
    s_val (559872 * t + 149708) (279936 * t + 74854) (by omega),
    s_val (279936 * t + 74854) (139968 * t + 37427) (by omega),
    s_val (139968 * t + 37427) (419904 * t + 112282) (by omega),
    s_val (419904 * t + 112282) (209952 * t + 56141) (by omega),
    s_val (209952 * t + 56141) (629856 * t + 168424) (by omega),
    s_val (629856 * t + 168424) (314928 * t + 84212) (by omega),
    s_val (314928 * t + 84212) (157464 * t + 42106) (by omega),
    s_val (157464 * t + 42106) (78732 * t + 21053) (by omega)]
  omega

lemma desc_35067 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 35067) < 131072 * t + 35067 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 35067) (393216 * t + 105202) (by omega),
    s_val (393216 * t + 105202) (196608 * t + 52601) (by omega),
    s_val (196608 * t + 52601) (589824 * t + 157804) (by omega),
    s_val (589824 * t + 157804) (294912 * t + 78902) (by omega),
    s_val (294912 * t + 78902) (147456 * t + 39451) (by omega),
    s_val (147456 * t + 39451) (442368 * t + 118354) (by omega),
    s_val (442368 * t + 118354) (221184 * t + 59177) (by omega),
    s_val (221184 * t + 59177) (663552 * t + 177532) (by omega),
    s_val (663552 * t + 177532) (331776 * t + 88766) (by omega),
    s_val (331776 * t + 88766) (165888 * t + 44383) (by omega),
    s_val (165888 * t + 44383) (497664 * t + 133150) (by omega),
    s_val (497664 * t + 133150) (248832 * t + 66575) (by omega),
    s_val (248832 * t + 66575) (746496 * t + 199726) (by omega),
    s_val (746496 * t + 199726) (373248 * t + 99863) (by omega),
    s_val (373248 * t + 99863) (1119744 * t + 299590) (by omega),
    s_val (1119744 * t + 299590) (559872 * t + 149795) (by omega),
    s_val (559872 * t + 149795) (1679616 * t + 449386) (by omega),
    s_val (1679616 * t + 449386) (839808 * t + 224693) (by omega),
    s_val (839808 * t + 224693) (2519424 * t + 674080) (by omega),
    s_val (2519424 * t + 674080) (1259712 * t + 337040) (by omega),
    s_val (1259712 * t + 337040) (629856 * t + 168520) (by omega),
    s_val (629856 * t + 168520) (314928 * t + 84260) (by omega),
    s_val (314928 * t + 84260) (157464 * t + 42130) (by omega),
    s_val (157464 * t + 42130) (78732 * t + 21065) (by omega)]
  omega

lemma desc_35071 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 35071) < 131072 * t + 35071 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 35071) (393216 * t + 105214) (by omega),
    s_val (393216 * t + 105214) (196608 * t + 52607) (by omega),
    s_val (196608 * t + 52607) (589824 * t + 157822) (by omega),
    s_val (589824 * t + 157822) (294912 * t + 78911) (by omega),
    s_val (294912 * t + 78911) (884736 * t + 236734) (by omega),
    s_val (884736 * t + 236734) (442368 * t + 118367) (by omega),
    s_val (442368 * t + 118367) (1327104 * t + 355102) (by omega),
    s_val (1327104 * t + 355102) (663552 * t + 177551) (by omega),
    s_val (663552 * t + 177551) (1990656 * t + 532654) (by omega),
    s_val (1990656 * t + 532654) (995328 * t + 266327) (by omega),
    s_val (995328 * t + 266327) (2985984 * t + 798982) (by omega),
    s_val (2985984 * t + 798982) (1492992 * t + 399491) (by omega),
    s_val (1492992 * t + 399491) (4478976 * t + 1198474) (by omega),
    s_val (4478976 * t + 1198474) (2239488 * t + 599237) (by omega),
    s_val (2239488 * t + 599237) (6718464 * t + 1797712) (by omega),
    s_val (6718464 * t + 1797712) (3359232 * t + 898856) (by omega),
    s_val (3359232 * t + 898856) (1679616 * t + 449428) (by omega),
    s_val (1679616 * t + 449428) (839808 * t + 224714) (by omega),
    s_val (839808 * t + 224714) (419904 * t + 112357) (by omega),
    s_val (419904 * t + 112357) (1259712 * t + 337072) (by omega),
    s_val (1259712 * t + 337072) (629856 * t + 168536) (by omega),
    s_val (629856 * t + 168536) (314928 * t + 84268) (by omega),
    s_val (314928 * t + 84268) (157464 * t + 42134) (by omega),
    s_val (157464 * t + 42134) (78732 * t + 21067) (by omega)]
  omega

lemma desc_35311 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 35311) < 131072 * t + 35311 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 35311) (393216 * t + 105934) (by omega),
    s_val (393216 * t + 105934) (196608 * t + 52967) (by omega),
    s_val (196608 * t + 52967) (589824 * t + 158902) (by omega),
    s_val (589824 * t + 158902) (294912 * t + 79451) (by omega),
    s_val (294912 * t + 79451) (884736 * t + 238354) (by omega),
    s_val (884736 * t + 238354) (442368 * t + 119177) (by omega),
    s_val (442368 * t + 119177) (1327104 * t + 357532) (by omega),
    s_val (1327104 * t + 357532) (663552 * t + 178766) (by omega),
    s_val (663552 * t + 178766) (331776 * t + 89383) (by omega),
    s_val (331776 * t + 89383) (995328 * t + 268150) (by omega),
    s_val (995328 * t + 268150) (497664 * t + 134075) (by omega),
    s_val (497664 * t + 134075) (1492992 * t + 402226) (by omega),
    s_val (1492992 * t + 402226) (746496 * t + 201113) (by omega),
    s_val (746496 * t + 201113) (2239488 * t + 603340) (by omega),
    s_val (2239488 * t + 603340) (1119744 * t + 301670) (by omega),
    s_val (1119744 * t + 301670) (559872 * t + 150835) (by omega),
    s_val (559872 * t + 150835) (1679616 * t + 452506) (by omega),
    s_val (1679616 * t + 452506) (839808 * t + 226253) (by omega),
    s_val (839808 * t + 226253) (2519424 * t + 678760) (by omega),
    s_val (2519424 * t + 678760) (1259712 * t + 339380) (by omega),
    s_val (1259712 * t + 339380) (629856 * t + 169690) (by omega),
    s_val (629856 * t + 169690) (314928 * t + 84845) (by omega),
    s_val (314928 * t + 84845) (944784 * t + 254536) (by omega),
    s_val (944784 * t + 254536) (472392 * t + 127268) (by omega),
    s_val (472392 * t + 127268) (236196 * t + 63634) (by omega),
    s_val (236196 * t + 63634) (118098 * t + 31817) (by omega)]
  omega

lemma desc_35567 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 35567) < 131072 * t + 35567 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 35567) (393216 * t + 106702) (by omega),
    s_val (393216 * t + 106702) (196608 * t + 53351) (by omega),
    s_val (196608 * t + 53351) (589824 * t + 160054) (by omega),
    s_val (589824 * t + 160054) (294912 * t + 80027) (by omega),
    s_val (294912 * t + 80027) (884736 * t + 240082) (by omega),
    s_val (884736 * t + 240082) (442368 * t + 120041) (by omega),
    s_val (442368 * t + 120041) (1327104 * t + 360124) (by omega),
    s_val (1327104 * t + 360124) (663552 * t + 180062) (by omega),
    s_val (663552 * t + 180062) (331776 * t + 90031) (by omega),
    s_val (331776 * t + 90031) (995328 * t + 270094) (by omega),
    s_val (995328 * t + 270094) (497664 * t + 135047) (by omega),
    s_val (497664 * t + 135047) (1492992 * t + 405142) (by omega),
    s_val (1492992 * t + 405142) (746496 * t + 202571) (by omega),
    s_val (746496 * t + 202571) (2239488 * t + 607714) (by omega),
    s_val (2239488 * t + 607714) (1119744 * t + 303857) (by omega),
    s_val (1119744 * t + 303857) (3359232 * t + 911572) (by omega),
    s_val (3359232 * t + 911572) (1679616 * t + 455786) (by omega),
    s_val (1679616 * t + 455786) (839808 * t + 227893) (by omega),
    s_val (839808 * t + 227893) (2519424 * t + 683680) (by omega),
    s_val (2519424 * t + 683680) (1259712 * t + 341840) (by omega),
    s_val (1259712 * t + 341840) (629856 * t + 170920) (by omega),
    s_val (629856 * t + 170920) (314928 * t + 85460) (by omega),
    s_val (314928 * t + 85460) (157464 * t + 42730) (by omega),
    s_val (157464 * t + 42730) (78732 * t + 21365) (by omega)]
  omega

lemma desc_35579 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 35579) < 131072 * t + 35579 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 35579) (393216 * t + 106738) (by omega),
    s_val (393216 * t + 106738) (196608 * t + 53369) (by omega),
    s_val (196608 * t + 53369) (589824 * t + 160108) (by omega),
    s_val (589824 * t + 160108) (294912 * t + 80054) (by omega),
    s_val (294912 * t + 80054) (147456 * t + 40027) (by omega),
    s_val (147456 * t + 40027) (442368 * t + 120082) (by omega),
    s_val (442368 * t + 120082) (221184 * t + 60041) (by omega),
    s_val (221184 * t + 60041) (663552 * t + 180124) (by omega),
    s_val (663552 * t + 180124) (331776 * t + 90062) (by omega),
    s_val (331776 * t + 90062) (165888 * t + 45031) (by omega),
    s_val (165888 * t + 45031) (497664 * t + 135094) (by omega),
    s_val (497664 * t + 135094) (248832 * t + 67547) (by omega),
    s_val (248832 * t + 67547) (746496 * t + 202642) (by omega),
    s_val (746496 * t + 202642) (373248 * t + 101321) (by omega),
    s_val (373248 * t + 101321) (1119744 * t + 303964) (by omega),
    s_val (1119744 * t + 303964) (559872 * t + 151982) (by omega),
    s_val (559872 * t + 151982) (279936 * t + 75991) (by omega),
    s_val (279936 * t + 75991) (839808 * t + 227974) (by omega),
    s_val (839808 * t + 227974) (419904 * t + 113987) (by omega),
    s_val (419904 * t + 113987) (1259712 * t + 341962) (by omega),
    s_val (1259712 * t + 341962) (629856 * t + 170981) (by omega),
    s_val (629856 * t + 170981) (1889568 * t + 512944) (by omega),
    s_val (1889568 * t + 512944) (944784 * t + 256472) (by omega),
    s_val (944784 * t + 256472) (472392 * t + 128236) (by omega),
    s_val (472392 * t + 128236) (236196 * t + 64118) (by omega),
    s_val (236196 * t + 64118) (118098 * t + 32059) (by omega)]
  omega

lemma desc_35583 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 35583) < 131072 * t + 35583 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 35583) (393216 * t + 106750) (by omega),
    s_val (393216 * t + 106750) (196608 * t + 53375) (by omega),
    s_val (196608 * t + 53375) (589824 * t + 160126) (by omega),
    s_val (589824 * t + 160126) (294912 * t + 80063) (by omega),
    s_val (294912 * t + 80063) (884736 * t + 240190) (by omega),
    s_val (884736 * t + 240190) (442368 * t + 120095) (by omega),
    s_val (442368 * t + 120095) (1327104 * t + 360286) (by omega),
    s_val (1327104 * t + 360286) (663552 * t + 180143) (by omega),
    s_val (663552 * t + 180143) (1990656 * t + 540430) (by omega),
    s_val (1990656 * t + 540430) (995328 * t + 270215) (by omega),
    s_val (995328 * t + 270215) (2985984 * t + 810646) (by omega),
    s_val (2985984 * t + 810646) (1492992 * t + 405323) (by omega),
    s_val (1492992 * t + 405323) (4478976 * t + 1215970) (by omega),
    s_val (4478976 * t + 1215970) (2239488 * t + 607985) (by omega),
    s_val (2239488 * t + 607985) (6718464 * t + 1823956) (by omega),
    s_val (6718464 * t + 1823956) (3359232 * t + 911978) (by omega),
    s_val (3359232 * t + 911978) (1679616 * t + 455989) (by omega),
    s_val (1679616 * t + 455989) (5038848 * t + 1367968) (by omega),
    s_val (5038848 * t + 1367968) (2519424 * t + 683984) (by omega),
    s_val (2519424 * t + 683984) (1259712 * t + 341992) (by omega),
    s_val (1259712 * t + 341992) (629856 * t + 170996) (by omega),
    s_val (629856 * t + 170996) (314928 * t + 85498) (by omega),
    s_val (314928 * t + 85498) (157464 * t + 42749) (by omega),
    s_val (157464 * t + 42749) (472392 * t + 128248) (by omega),
    s_val (472392 * t + 128248) (236196 * t + 64124) (by omega),
    s_val (236196 * t + 64124) (118098 * t + 32062) (by omega)]
  omega

lemma desc_36071 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 36071) < 131072 * t + 36071 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 36071) (393216 * t + 108214) (by omega),
    s_val (393216 * t + 108214) (196608 * t + 54107) (by omega),
    s_val (196608 * t + 54107) (589824 * t + 162322) (by omega),
    s_val (589824 * t + 162322) (294912 * t + 81161) (by omega),
    s_val (294912 * t + 81161) (884736 * t + 243484) (by omega),
    s_val (884736 * t + 243484) (442368 * t + 121742) (by omega),
    s_val (442368 * t + 121742) (221184 * t + 60871) (by omega),
    s_val (221184 * t + 60871) (663552 * t + 182614) (by omega),
    s_val (663552 * t + 182614) (331776 * t + 91307) (by omega),
    s_val (331776 * t + 91307) (995328 * t + 273922) (by omega),
    s_val (995328 * t + 273922) (497664 * t + 136961) (by omega),
    s_val (497664 * t + 136961) (1492992 * t + 410884) (by omega),
    s_val (1492992 * t + 410884) (746496 * t + 205442) (by omega),
    s_val (746496 * t + 205442) (373248 * t + 102721) (by omega),
    s_val (373248 * t + 102721) (1119744 * t + 308164) (by omega),
    s_val (1119744 * t + 308164) (559872 * t + 154082) (by omega),
    s_val (559872 * t + 154082) (279936 * t + 77041) (by omega),
    s_val (279936 * t + 77041) (839808 * t + 231124) (by omega),
    s_val (839808 * t + 231124) (419904 * t + 115562) (by omega),
    s_val (419904 * t + 115562) (209952 * t + 57781) (by omega),
    s_val (209952 * t + 57781) (629856 * t + 173344) (by omega),
    s_val (629856 * t + 173344) (314928 * t + 86672) (by omega),
    s_val (314928 * t + 86672) (157464 * t + 43336) (by omega),
    s_val (157464 * t + 43336) (78732 * t + 21668) (by omega)]
  omega

lemma desc_49631 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 49631) < 131072 * t + 49631 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 49631) (393216 * t + 148894) (by omega),
    s_val (393216 * t + 148894) (196608 * t + 74447) (by omega),
    s_val (196608 * t + 74447) (589824 * t + 223342) (by omega),
    s_val (589824 * t + 223342) (294912 * t + 111671) (by omega),
    s_val (294912 * t + 111671) (884736 * t + 335014) (by omega),
    s_val (884736 * t + 335014) (442368 * t + 167507) (by omega),
    s_val (442368 * t + 167507) (1327104 * t + 502522) (by omega),
    s_val (1327104 * t + 502522) (663552 * t + 251261) (by omega),
    s_val (663552 * t + 251261) (1990656 * t + 753784) (by omega),
    s_val (1990656 * t + 753784) (995328 * t + 376892) (by omega),
    s_val (995328 * t + 376892) (497664 * t + 188446) (by omega),
    s_val (497664 * t + 188446) (248832 * t + 94223) (by omega),
    s_val (248832 * t + 94223) (746496 * t + 282670) (by omega),
    s_val (746496 * t + 282670) (373248 * t + 141335) (by omega),
    s_val (373248 * t + 141335) (1119744 * t + 424006) (by omega),
    s_val (1119744 * t + 424006) (559872 * t + 212003) (by omega),
    s_val (559872 * t + 212003) (1679616 * t + 636010) (by omega),
    s_val (1679616 * t + 636010) (839808 * t + 318005) (by omega),
    s_val (839808 * t + 318005) (2519424 * t + 954016) (by omega),
    s_val (2519424 * t + 954016) (1259712 * t + 477008) (by omega),
    s_val (1259712 * t + 477008) (629856 * t + 238504) (by omega),
    s_val (629856 * t + 238504) (314928 * t + 119252) (by omega),
    s_val (314928 * t + 119252) (157464 * t + 59626) (by omega),
    s_val (157464 * t + 59626) (78732 * t + 29813) (by omega)]
  omega

lemma desc_49639 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 49639) < 131072 * t + 49639 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 49639) (393216 * t + 148918) (by omega),
    s_val (393216 * t + 148918) (196608 * t + 74459) (by omega),
    s_val (196608 * t + 74459) (589824 * t + 223378) (by omega),
    s_val (589824 * t + 223378) (294912 * t + 111689) (by omega),
    s_val (294912 * t + 111689) (884736 * t + 335068) (by omega),
    s_val (884736 * t + 335068) (442368 * t + 167534) (by omega),
    s_val (442368 * t + 167534) (221184 * t + 83767) (by omega),
    s_val (221184 * t + 83767) (663552 * t + 251302) (by omega),
    s_val (663552 * t + 251302) (331776 * t + 125651) (by omega),
    s_val (331776 * t + 125651) (995328 * t + 376954) (by omega),
    s_val (995328 * t + 376954) (497664 * t + 188477) (by omega),
    s_val (497664 * t + 188477) (1492992 * t + 565432) (by omega),
    s_val (1492992 * t + 565432) (746496 * t + 282716) (by omega),
    s_val (746496 * t + 282716) (373248 * t + 141358) (by omega),
    s_val (373248 * t + 141358) (186624 * t + 70679) (by omega),
    s_val (186624 * t + 70679) (559872 * t + 212038) (by omega),
    s_val (559872 * t + 212038) (279936 * t + 106019) (by omega),
    s_val (279936 * t + 106019) (839808 * t + 318058) (by omega),
    s_val (839808 * t + 318058) (419904 * t + 159029) (by omega),
    s_val (419904 * t + 159029) (1259712 * t + 477088) (by omega),
    s_val (1259712 * t + 477088) (629856 * t + 238544) (by omega),
    s_val (629856 * t + 238544) (314928 * t + 119272) (by omega),
    s_val (314928 * t + 119272) (157464 * t + 59636) (by omega),
    s_val (157464 * t + 59636) (78732 * t + 29818) (by omega)]
  omega

lemma desc_49915 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 49915) < 131072 * t + 49915 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 49915) (393216 * t + 149746) (by omega),
    s_val (393216 * t + 149746) (196608 * t + 74873) (by omega),
    s_val (196608 * t + 74873) (589824 * t + 224620) (by omega),
    s_val (589824 * t + 224620) (294912 * t + 112310) (by omega),
    s_val (294912 * t + 112310) (147456 * t + 56155) (by omega),
    s_val (147456 * t + 56155) (442368 * t + 168466) (by omega),
    s_val (442368 * t + 168466) (221184 * t + 84233) (by omega),
    s_val (221184 * t + 84233) (663552 * t + 252700) (by omega),
    s_val (663552 * t + 252700) (331776 * t + 126350) (by omega),
    s_val (331776 * t + 126350) (165888 * t + 63175) (by omega),
    s_val (165888 * t + 63175) (497664 * t + 189526) (by omega),
    s_val (497664 * t + 189526) (248832 * t + 94763) (by omega),
    s_val (248832 * t + 94763) (746496 * t + 284290) (by omega),
    s_val (746496 * t + 284290) (373248 * t + 142145) (by omega),
    s_val (373248 * t + 142145) (1119744 * t + 426436) (by omega),
    s_val (1119744 * t + 426436) (559872 * t + 213218) (by omega),
    s_val (559872 * t + 213218) (279936 * t + 106609) (by omega),
    s_val (279936 * t + 106609) (839808 * t + 319828) (by omega),
    s_val (839808 * t + 319828) (419904 * t + 159914) (by omega),
    s_val (419904 * t + 159914) (209952 * t + 79957) (by omega),
    s_val (209952 * t + 79957) (629856 * t + 239872) (by omega),
    s_val (629856 * t + 239872) (314928 * t + 119936) (by omega),
    s_val (314928 * t + 119936) (157464 * t + 59968) (by omega),
    s_val (157464 * t + 59968) (78732 * t + 29984) (by omega)]
  omega

lemma desc_50143 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 50143) < 131072 * t + 50143 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 50143) (393216 * t + 150430) (by omega),
    s_val (393216 * t + 150430) (196608 * t + 75215) (by omega),
    s_val (196608 * t + 75215) (589824 * t + 225646) (by omega),
    s_val (589824 * t + 225646) (294912 * t + 112823) (by omega),
    s_val (294912 * t + 112823) (884736 * t + 338470) (by omega),
    s_val (884736 * t + 338470) (442368 * t + 169235) (by omega),
    s_val (442368 * t + 169235) (1327104 * t + 507706) (by omega),
    s_val (1327104 * t + 507706) (663552 * t + 253853) (by omega),
    s_val (663552 * t + 253853) (1990656 * t + 761560) (by omega),
    s_val (1990656 * t + 761560) (995328 * t + 380780) (by omega),
    s_val (995328 * t + 380780) (497664 * t + 190390) (by omega),
    s_val (497664 * t + 190390) (248832 * t + 95195) (by omega),
    s_val (248832 * t + 95195) (746496 * t + 285586) (by omega),
    s_val (746496 * t + 285586) (373248 * t + 142793) (by omega),
    s_val (373248 * t + 142793) (1119744 * t + 428380) (by omega),
    s_val (1119744 * t + 428380) (559872 * t + 214190) (by omega),
    s_val (559872 * t + 214190) (279936 * t + 107095) (by omega),
    s_val (279936 * t + 107095) (839808 * t + 321286) (by omega),
    s_val (839808 * t + 321286) (419904 * t + 160643) (by omega),
    s_val (419904 * t + 160643) (1259712 * t + 481930) (by omega),
    s_val (1259712 * t + 481930) (629856 * t + 240965) (by omega),
    s_val (629856 * t + 240965) (1889568 * t + 722896) (by omega),
    s_val (1889568 * t + 722896) (944784 * t + 361448) (by omega),
    s_val (944784 * t + 361448) (472392 * t + 180724) (by omega),
    s_val (472392 * t + 180724) (236196 * t + 90362) (by omega),
    s_val (236196 * t + 90362) (118098 * t + 45181) (by omega)]
  omega

lemma desc_50407 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 50407) < 131072 * t + 50407 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 50407) (393216 * t + 151222) (by omega),
    s_val (393216 * t + 151222) (196608 * t + 75611) (by omega),
    s_val (196608 * t + 75611) (589824 * t + 226834) (by omega),
    s_val (589824 * t + 226834) (294912 * t + 113417) (by omega),
    s_val (294912 * t + 113417) (884736 * t + 340252) (by omega),
    s_val (884736 * t + 340252) (442368 * t + 170126) (by omega),
    s_val (442368 * t + 170126) (221184 * t + 85063) (by omega),
    s_val (221184 * t + 85063) (663552 * t + 255190) (by omega),
    s_val (663552 * t + 255190) (331776 * t + 127595) (by omega),
    s_val (331776 * t + 127595) (995328 * t + 382786) (by omega),
    s_val (995328 * t + 382786) (497664 * t + 191393) (by omega),
    s_val (497664 * t + 191393) (1492992 * t + 574180) (by omega),
    s_val (1492992 * t + 574180) (746496 * t + 287090) (by omega),
    s_val (746496 * t + 287090) (373248 * t + 143545) (by omega),
    s_val (373248 * t + 143545) (1119744 * t + 430636) (by omega),
    s_val (1119744 * t + 430636) (559872 * t + 215318) (by omega),
    s_val (559872 * t + 215318) (279936 * t + 107659) (by omega),
    s_val (279936 * t + 107659) (839808 * t + 322978) (by omega),
    s_val (839808 * t + 322978) (419904 * t + 161489) (by omega),
    s_val (419904 * t + 161489) (1259712 * t + 484468) (by omega),
    s_val (1259712 * t + 484468) (629856 * t + 242234) (by omega),
    s_val (629856 * t + 242234) (314928 * t + 121117) (by omega),
    s_val (314928 * t + 121117) (944784 * t + 363352) (by omega),
    s_val (944784 * t + 363352) (472392 * t + 181676) (by omega),
    s_val (472392 * t + 181676) (236196 * t + 90838) (by omega),
    s_val (236196 * t + 90838) (118098 * t + 45419) (by omega)]
  omega

lemma desc_50663 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 50663) < 131072 * t + 50663 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 50663) (393216 * t + 151990) (by omega),
    s_val (393216 * t + 151990) (196608 * t + 75995) (by omega),
    s_val (196608 * t + 75995) (589824 * t + 227986) (by omega),
    s_val (589824 * t + 227986) (294912 * t + 113993) (by omega),
    s_val (294912 * t + 113993) (884736 * t + 341980) (by omega),
    s_val (884736 * t + 341980) (442368 * t + 170990) (by omega),
    s_val (442368 * t + 170990) (221184 * t + 85495) (by omega),
    s_val (221184 * t + 85495) (663552 * t + 256486) (by omega),
    s_val (663552 * t + 256486) (331776 * t + 128243) (by omega),
    s_val (331776 * t + 128243) (995328 * t + 384730) (by omega),
    s_val (995328 * t + 384730) (497664 * t + 192365) (by omega),
    s_val (497664 * t + 192365) (1492992 * t + 577096) (by omega),
    s_val (1492992 * t + 577096) (746496 * t + 288548) (by omega),
    s_val (746496 * t + 288548) (373248 * t + 144274) (by omega),
    s_val (373248 * t + 144274) (186624 * t + 72137) (by omega),
    s_val (186624 * t + 72137) (559872 * t + 216412) (by omega),
    s_val (559872 * t + 216412) (279936 * t + 108206) (by omega),
    s_val (279936 * t + 108206) (139968 * t + 54103) (by omega),
    s_val (139968 * t + 54103) (419904 * t + 162310) (by omega),
    s_val (419904 * t + 162310) (209952 * t + 81155) (by omega),
    s_val (209952 * t + 81155) (629856 * t + 243466) (by omega),
    s_val (629856 * t + 243466) (314928 * t + 121733) (by omega),
    s_val (314928 * t + 121733) (944784 * t + 365200) (by omega),
    s_val (944784 * t + 365200) (472392 * t + 182600) (by omega),
    s_val (472392 * t + 182600) (236196 * t + 91300) (by omega),
    s_val (236196 * t + 91300) (118098 * t + 45650) (by omega)]
  omega

lemma desc_51431 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 51431) < 131072 * t + 51431 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 51431) (393216 * t + 154294) (by omega),
    s_val (393216 * t + 154294) (196608 * t + 77147) (by omega),
    s_val (196608 * t + 77147) (589824 * t + 231442) (by omega),
    s_val (589824 * t + 231442) (294912 * t + 115721) (by omega),
    s_val (294912 * t + 115721) (884736 * t + 347164) (by omega),
    s_val (884736 * t + 347164) (442368 * t + 173582) (by omega),
    s_val (442368 * t + 173582) (221184 * t + 86791) (by omega),
    s_val (221184 * t + 86791) (663552 * t + 260374) (by omega),
    s_val (663552 * t + 260374) (331776 * t + 130187) (by omega),
    s_val (331776 * t + 130187) (995328 * t + 390562) (by omega),
    s_val (995328 * t + 390562) (497664 * t + 195281) (by omega),
    s_val (497664 * t + 195281) (1492992 * t + 585844) (by omega),
    s_val (1492992 * t + 585844) (746496 * t + 292922) (by omega),
    s_val (746496 * t + 292922) (373248 * t + 146461) (by omega),
    s_val (373248 * t + 146461) (1119744 * t + 439384) (by omega),
    s_val (1119744 * t + 439384) (559872 * t + 219692) (by omega),
    s_val (559872 * t + 219692) (279936 * t + 109846) (by omega),
    s_val (279936 * t + 109846) (139968 * t + 54923) (by omega),
    s_val (139968 * t + 54923) (419904 * t + 164770) (by omega),
    s_val (419904 * t + 164770) (209952 * t + 82385) (by omega),
    s_val (209952 * t + 82385) (629856 * t + 247156) (by omega),
    s_val (629856 * t + 247156) (314928 * t + 123578) (by omega),
    s_val (314928 * t + 123578) (157464 * t + 61789) (by omega),
    s_val (157464 * t + 61789) (472392 * t + 185368) (by omega),
    s_val (472392 * t + 185368) (236196 * t + 92684) (by omega),
    s_val (236196 * t + 92684) (118098 * t + 46342) (by omega)]
  omega

lemma desc_51451 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 51451) < 131072 * t + 51451 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 51451) (393216 * t + 154354) (by omega),
    s_val (393216 * t + 154354) (196608 * t + 77177) (by omega),
    s_val (196608 * t + 77177) (589824 * t + 231532) (by omega),
    s_val (589824 * t + 231532) (294912 * t + 115766) (by omega),
    s_val (294912 * t + 115766) (147456 * t + 57883) (by omega),
    s_val (147456 * t + 57883) (442368 * t + 173650) (by omega),
    s_val (442368 * t + 173650) (221184 * t + 86825) (by omega),
    s_val (221184 * t + 86825) (663552 * t + 260476) (by omega),
    s_val (663552 * t + 260476) (331776 * t + 130238) (by omega),
    s_val (331776 * t + 130238) (165888 * t + 65119) (by omega),
    s_val (165888 * t + 65119) (497664 * t + 195358) (by omega),
    s_val (497664 * t + 195358) (248832 * t + 97679) (by omega),
    s_val (248832 * t + 97679) (746496 * t + 293038) (by omega),
    s_val (746496 * t + 293038) (373248 * t + 146519) (by omega),
    s_val (373248 * t + 146519) (1119744 * t + 439558) (by omega),
    s_val (1119744 * t + 439558) (559872 * t + 219779) (by omega),
    s_val (559872 * t + 219779) (1679616 * t + 659338) (by omega),
    s_val (1679616 * t + 659338) (839808 * t + 329669) (by omega),
    s_val (839808 * t + 329669) (2519424 * t + 989008) (by omega),
    s_val (2519424 * t + 989008) (1259712 * t + 494504) (by omega),
    s_val (1259712 * t + 494504) (629856 * t + 247252) (by omega),
    s_val (629856 * t + 247252) (314928 * t + 123626) (by omega),
    s_val (314928 * t + 123626) (157464 * t + 61813) (by omega),
    s_val (157464 * t + 61813) (472392 * t + 185440) (by omega),
    s_val (472392 * t + 185440) (236196 * t + 92720) (by omega),
    s_val (236196 * t + 92720) (118098 * t + 46360) (by omega)]
  omega

lemma desc_51455 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 51455) < 131072 * t + 51455 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 51455) (393216 * t + 154366) (by omega),
    s_val (393216 * t + 154366) (196608 * t + 77183) (by omega),
    s_val (196608 * t + 77183) (589824 * t + 231550) (by omega),
    s_val (589824 * t + 231550) (294912 * t + 115775) (by omega),
    s_val (294912 * t + 115775) (884736 * t + 347326) (by omega),
    s_val (884736 * t + 347326) (442368 * t + 173663) (by omega),
    s_val (442368 * t + 173663) (1327104 * t + 520990) (by omega),
    s_val (1327104 * t + 520990) (663552 * t + 260495) (by omega),
    s_val (663552 * t + 260495) (1990656 * t + 781486) (by omega),
    s_val (1990656 * t + 781486) (995328 * t + 390743) (by omega),
    s_val (995328 * t + 390743) (2985984 * t + 1172230) (by omega),
    s_val (2985984 * t + 1172230) (1492992 * t + 586115) (by omega),
    s_val (1492992 * t + 586115) (4478976 * t + 1758346) (by omega),
    s_val (4478976 * t + 1758346) (2239488 * t + 879173) (by omega),
    s_val (2239488 * t + 879173) (6718464 * t + 2637520) (by omega),
    s_val (6718464 * t + 2637520) (3359232 * t + 1318760) (by omega),
    s_val (3359232 * t + 1318760) (1679616 * t + 659380) (by omega),
    s_val (1679616 * t + 659380) (839808 * t + 329690) (by omega),
    s_val (839808 * t + 329690) (419904 * t + 164845) (by omega),
    s_val (419904 * t + 164845) (1259712 * t + 494536) (by omega),
    s_val (1259712 * t + 494536) (629856 * t + 247268) (by omega),
    s_val (629856 * t + 247268) (314928 * t + 123634) (by omega),
    s_val (314928 * t + 123634) (157464 * t + 61817) (by omega),
    s_val (157464 * t + 61817) (472392 * t + 185452) (by omega),
    s_val (472392 * t + 185452) (236196 * t + 92726) (by omega),
    s_val (236196 * t + 92726) (118098 * t + 46363) (by omega)]
  omega

lemma desc_51951 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 51951) < 131072 * t + 51951 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 51951) (393216 * t + 155854) (by omega),
    s_val (393216 * t + 155854) (196608 * t + 77927) (by omega),
    s_val (196608 * t + 77927) (589824 * t + 233782) (by omega),
    s_val (589824 * t + 233782) (294912 * t + 116891) (by omega),
    s_val (294912 * t + 116891) (884736 * t + 350674) (by omega),
    s_val (884736 * t + 350674) (442368 * t + 175337) (by omega),
    s_val (442368 * t + 175337) (1327104 * t + 526012) (by omega),
    s_val (1327104 * t + 526012) (663552 * t + 263006) (by omega),
    s_val (663552 * t + 263006) (331776 * t + 131503) (by omega),
    s_val (331776 * t + 131503) (995328 * t + 394510) (by omega),
    s_val (995328 * t + 394510) (497664 * t + 197255) (by omega),
    s_val (497664 * t + 197255) (1492992 * t + 591766) (by omega),
    s_val (1492992 * t + 591766) (746496 * t + 295883) (by omega),
    s_val (746496 * t + 295883) (2239488 * t + 887650) (by omega),
    s_val (2239488 * t + 887650) (1119744 * t + 443825) (by omega),
    s_val (1119744 * t + 443825) (3359232 * t + 1331476) (by omega),
    s_val (3359232 * t + 1331476) (1679616 * t + 665738) (by omega),
    s_val (1679616 * t + 665738) (839808 * t + 332869) (by omega),
    s_val (839808 * t + 332869) (2519424 * t + 998608) (by omega),
    s_val (2519424 * t + 998608) (1259712 * t + 499304) (by omega),
    s_val (1259712 * t + 499304) (629856 * t + 249652) (by omega),
    s_val (629856 * t + 249652) (314928 * t + 124826) (by omega),
    s_val (314928 * t + 124826) (157464 * t + 62413) (by omega),
    s_val (157464 * t + 62413) (472392 * t + 187240) (by omega),
    s_val (472392 * t + 187240) (236196 * t + 93620) (by omega),
    s_val (236196 * t + 93620) (118098 * t + 46810) (by omega)]
  omega

lemma desc_51967 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 51967) < 131072 * t + 51967 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 51967) (393216 * t + 155902) (by omega),
    s_val (393216 * t + 155902) (196608 * t + 77951) (by omega),
    s_val (196608 * t + 77951) (589824 * t + 233854) (by omega),
    s_val (589824 * t + 233854) (294912 * t + 116927) (by omega),
    s_val (294912 * t + 116927) (884736 * t + 350782) (by omega),
    s_val (884736 * t + 350782) (442368 * t + 175391) (by omega),
    s_val (442368 * t + 175391) (1327104 * t + 526174) (by omega),
    s_val (1327104 * t + 526174) (663552 * t + 263087) (by omega),
    s_val (663552 * t + 263087) (1990656 * t + 789262) (by omega),
    s_val (1990656 * t + 789262) (995328 * t + 394631) (by omega),
    s_val (995328 * t + 394631) (2985984 * t + 1183894) (by omega),
    s_val (2985984 * t + 1183894) (1492992 * t + 591947) (by omega),
    s_val (1492992 * t + 591947) (4478976 * t + 1775842) (by omega),
    s_val (4478976 * t + 1775842) (2239488 * t + 887921) (by omega),
    s_val (2239488 * t + 887921) (6718464 * t + 2663764) (by omega),
    s_val (6718464 * t + 2663764) (3359232 * t + 1331882) (by omega),
    s_val (3359232 * t + 1331882) (1679616 * t + 665941) (by omega),
    s_val (1679616 * t + 665941) (5038848 * t + 1997824) (by omega),
    s_val (5038848 * t + 1997824) (2519424 * t + 998912) (by omega),
    s_val (2519424 * t + 998912) (1259712 * t + 499456) (by omega),
    s_val (1259712 * t + 499456) (629856 * t + 249728) (by omega),
    s_val (629856 * t + 249728) (314928 * t + 124864) (by omega),
    s_val (314928 * t + 124864) (157464 * t + 62432) (by omega),
    s_val (157464 * t + 62432) (78732 * t + 31216) (by omega)]
  omega

lemma desc_52735 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 52735) < 131072 * t + 52735 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 52735) (393216 * t + 158206) (by omega),
    s_val (393216 * t + 158206) (196608 * t + 79103) (by omega),
    s_val (196608 * t + 79103) (589824 * t + 237310) (by omega),
    s_val (589824 * t + 237310) (294912 * t + 118655) (by omega),
    s_val (294912 * t + 118655) (884736 * t + 355966) (by omega),
    s_val (884736 * t + 355966) (442368 * t + 177983) (by omega),
    s_val (442368 * t + 177983) (1327104 * t + 533950) (by omega),
    s_val (1327104 * t + 533950) (663552 * t + 266975) (by omega),
    s_val (663552 * t + 266975) (1990656 * t + 800926) (by omega),
    s_val (1990656 * t + 800926) (995328 * t + 400463) (by omega),
    s_val (995328 * t + 400463) (2985984 * t + 1201390) (by omega),
    s_val (2985984 * t + 1201390) (1492992 * t + 600695) (by omega),
    s_val (1492992 * t + 600695) (4478976 * t + 1802086) (by omega),
    s_val (4478976 * t + 1802086) (2239488 * t + 901043) (by omega),
    s_val (2239488 * t + 901043) (6718464 * t + 2703130) (by omega),
    s_val (6718464 * t + 2703130) (3359232 * t + 1351565) (by omega),
    s_val (3359232 * t + 1351565) (10077696 * t + 4054696) (by omega),
    s_val (10077696 * t + 4054696) (5038848 * t + 2027348) (by omega),
    s_val (5038848 * t + 2027348) (2519424 * t + 1013674) (by omega),
    s_val (2519424 * t + 1013674) (1259712 * t + 506837) (by omega),
    s_val (1259712 * t + 506837) (3779136 * t + 1520512) (by omega),
    s_val (3779136 * t + 1520512) (1889568 * t + 760256) (by omega),
    s_val (1889568 * t + 760256) (944784 * t + 380128) (by omega),
    s_val (944784 * t + 380128) (472392 * t + 190064) (by omega),
    s_val (472392 * t + 190064) (236196 * t + 95032) (by omega),
    s_val (236196 * t + 95032) (118098 * t + 47516) (by omega)]
  omega

lemma desc_52967 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 52967) < 131072 * t + 52967 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 52967) (393216 * t + 158902) (by omega),
    s_val (393216 * t + 158902) (196608 * t + 79451) (by omega),
    s_val (196608 * t + 79451) (589824 * t + 238354) (by omega),
    s_val (589824 * t + 238354) (294912 * t + 119177) (by omega),
    s_val (294912 * t + 119177) (884736 * t + 357532) (by omega),
    s_val (884736 * t + 357532) (442368 * t + 178766) (by omega),
    s_val (442368 * t + 178766) (221184 * t + 89383) (by omega),
    s_val (221184 * t + 89383) (663552 * t + 268150) (by omega),
    s_val (663552 * t + 268150) (331776 * t + 134075) (by omega),
    s_val (331776 * t + 134075) (995328 * t + 402226) (by omega),
    s_val (995328 * t + 402226) (497664 * t + 201113) (by omega),
    s_val (497664 * t + 201113) (1492992 * t + 603340) (by omega),
    s_val (1492992 * t + 603340) (746496 * t + 301670) (by omega),
    s_val (746496 * t + 301670) (373248 * t + 150835) (by omega),
    s_val (373248 * t + 150835) (1119744 * t + 452506) (by omega),
    s_val (1119744 * t + 452506) (559872 * t + 226253) (by omega),
    s_val (559872 * t + 226253) (1679616 * t + 678760) (by omega),
    s_val (1679616 * t + 678760) (839808 * t + 339380) (by omega),
    s_val (839808 * t + 339380) (419904 * t + 169690) (by omega),
    s_val (419904 * t + 169690) (209952 * t + 84845) (by omega),
    s_val (209952 * t + 84845) (629856 * t + 254536) (by omega),
    s_val (629856 * t + 254536) (314928 * t + 127268) (by omega),
    s_val (314928 * t + 127268) (157464 * t + 63634) (by omega),
    s_val (157464 * t + 63634) (78732 * t + 31817) (by omega)]
  omega

lemma desc_66015 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 66015) < 131072 * t + 66015 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 66015) (393216 * t + 198046) (by omega),
    s_val (393216 * t + 198046) (196608 * t + 99023) (by omega),
    s_val (196608 * t + 99023) (589824 * t + 297070) (by omega),
    s_val (589824 * t + 297070) (294912 * t + 148535) (by omega),
    s_val (294912 * t + 148535) (884736 * t + 445606) (by omega),
    s_val (884736 * t + 445606) (442368 * t + 222803) (by omega),
    s_val (442368 * t + 222803) (1327104 * t + 668410) (by omega),
    s_val (1327104 * t + 668410) (663552 * t + 334205) (by omega),
    s_val (663552 * t + 334205) (1990656 * t + 1002616) (by omega),
    s_val (1990656 * t + 1002616) (995328 * t + 501308) (by omega),
    s_val (995328 * t + 501308) (497664 * t + 250654) (by omega),
    s_val (497664 * t + 250654) (248832 * t + 125327) (by omega),
    s_val (248832 * t + 125327) (746496 * t + 375982) (by omega),
    s_val (746496 * t + 375982) (373248 * t + 187991) (by omega),
    s_val (373248 * t + 187991) (1119744 * t + 563974) (by omega),
    s_val (1119744 * t + 563974) (559872 * t + 281987) (by omega),
    s_val (559872 * t + 281987) (1679616 * t + 845962) (by omega),
    s_val (1679616 * t + 845962) (839808 * t + 422981) (by omega),
    s_val (839808 * t + 422981) (2519424 * t + 1268944) (by omega),
    s_val (2519424 * t + 1268944) (1259712 * t + 634472) (by omega),
    s_val (1259712 * t + 634472) (629856 * t + 317236) (by omega),
    s_val (629856 * t + 317236) (314928 * t + 158618) (by omega),
    s_val (314928 * t + 158618) (157464 * t + 79309) (by omega),
    s_val (157464 * t + 79309) (472392 * t + 237928) (by omega),
    s_val (472392 * t + 237928) (236196 * t + 118964) (by omega),
    s_val (236196 * t + 118964) (118098 * t + 59482) (by omega)]
  omega

lemma desc_66303 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 66303) < 131072 * t + 66303 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 66303) (393216 * t + 198910) (by omega),
    s_val (393216 * t + 198910) (196608 * t + 99455) (by omega),
    s_val (196608 * t + 99455) (589824 * t + 298366) (by omega),
    s_val (589824 * t + 298366) (294912 * t + 149183) (by omega),
    s_val (294912 * t + 149183) (884736 * t + 447550) (by omega),
    s_val (884736 * t + 447550) (442368 * t + 223775) (by omega),
    s_val (442368 * t + 223775) (1327104 * t + 671326) (by omega),
    s_val (1327104 * t + 671326) (663552 * t + 335663) (by omega),
    s_val (663552 * t + 335663) (1990656 * t + 1006990) (by omega),
    s_val (1990656 * t + 1006990) (995328 * t + 503495) (by omega),
    s_val (995328 * t + 503495) (2985984 * t + 1510486) (by omega),
    s_val (2985984 * t + 1510486) (1492992 * t + 755243) (by omega),
    s_val (1492992 * t + 755243) (4478976 * t + 2265730) (by omega),
    s_val (4478976 * t + 2265730) (2239488 * t + 1132865) (by omega),
    s_val (2239488 * t + 1132865) (6718464 * t + 3398596) (by omega),
    s_val (6718464 * t + 3398596) (3359232 * t + 1699298) (by omega),
    s_val (3359232 * t + 1699298) (1679616 * t + 849649) (by omega),
    s_val (1679616 * t + 849649) (5038848 * t + 2548948) (by omega),
    s_val (5038848 * t + 2548948) (2519424 * t + 1274474) (by omega),
    s_val (2519424 * t + 1274474) (1259712 * t + 637237) (by omega),
    s_val (1259712 * t + 637237) (3779136 * t + 1911712) (by omega),
    s_val (3779136 * t + 1911712) (1889568 * t + 955856) (by omega),
    s_val (1889568 * t + 955856) (944784 * t + 477928) (by omega),
    s_val (944784 * t + 477928) (472392 * t + 238964) (by omega),
    s_val (472392 * t + 238964) (236196 * t + 119482) (by omega),
    s_val (236196 * t + 119482) (118098 * t + 59741) (by omega)]
  omega

lemma desc_66811 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 66811) < 131072 * t + 66811 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 66811) (393216 * t + 200434) (by omega),
    s_val (393216 * t + 200434) (196608 * t + 100217) (by omega),
    s_val (196608 * t + 100217) (589824 * t + 300652) (by omega),
    s_val (589824 * t + 300652) (294912 * t + 150326) (by omega),
    s_val (294912 * t + 150326) (147456 * t + 75163) (by omega),
    s_val (147456 * t + 75163) (442368 * t + 225490) (by omega),
    s_val (442368 * t + 225490) (221184 * t + 112745) (by omega),
    s_val (221184 * t + 112745) (663552 * t + 338236) (by omega),
    s_val (663552 * t + 338236) (331776 * t + 169118) (by omega),
    s_val (331776 * t + 169118) (165888 * t + 84559) (by omega),
    s_val (165888 * t + 84559) (497664 * t + 253678) (by omega),
    s_val (497664 * t + 253678) (248832 * t + 126839) (by omega),
    s_val (248832 * t + 126839) (746496 * t + 380518) (by omega),
    s_val (746496 * t + 380518) (373248 * t + 190259) (by omega),
    s_val (373248 * t + 190259) (1119744 * t + 570778) (by omega),
    s_val (1119744 * t + 570778) (559872 * t + 285389) (by omega),
    s_val (559872 * t + 285389) (1679616 * t + 856168) (by omega),
    s_val (1679616 * t + 856168) (839808 * t + 428084) (by omega),
    s_val (839808 * t + 428084) (419904 * t + 214042) (by omega),
    s_val (419904 * t + 214042) (209952 * t + 107021) (by omega),
    s_val (209952 * t + 107021) (629856 * t + 321064) (by omega),
    s_val (629856 * t + 321064) (314928 * t + 160532) (by omega),
    s_val (314928 * t + 160532) (157464 * t + 80266) (by omega),
    s_val (157464 * t + 80266) (78732 * t + 40133) (by omega)]
  omega

lemma desc_67055 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 67055) < 131072 * t + 67055 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 67055) (393216 * t + 201166) (by omega),
    s_val (393216 * t + 201166) (196608 * t + 100583) (by omega),
    s_val (196608 * t + 100583) (589824 * t + 301750) (by omega),
    s_val (589824 * t + 301750) (294912 * t + 150875) (by omega),
    s_val (294912 * t + 150875) (884736 * t + 452626) (by omega),
    s_val (884736 * t + 452626) (442368 * t + 226313) (by omega),
    s_val (442368 * t + 226313) (1327104 * t + 678940) (by omega),
    s_val (1327104 * t + 678940) (663552 * t + 339470) (by omega),
    s_val (663552 * t + 339470) (331776 * t + 169735) (by omega),
    s_val (331776 * t + 169735) (995328 * t + 509206) (by omega),
    s_val (995328 * t + 509206) (497664 * t + 254603) (by omega),
    s_val (497664 * t + 254603) (1492992 * t + 763810) (by omega),
    s_val (1492992 * t + 763810) (746496 * t + 381905) (by omega),
    s_val (746496 * t + 381905) (2239488 * t + 1145716) (by omega),
    s_val (2239488 * t + 1145716) (1119744 * t + 572858) (by omega),
    s_val (1119744 * t + 572858) (559872 * t + 286429) (by omega),
    s_val (559872 * t + 286429) (1679616 * t + 859288) (by omega),
    s_val (1679616 * t + 859288) (839808 * t + 429644) (by omega),
    s_val (839808 * t + 429644) (419904 * t + 214822) (by omega),
    s_val (419904 * t + 214822) (209952 * t + 107411) (by omega),
    s_val (209952 * t + 107411) (629856 * t + 322234) (by omega),
    s_val (629856 * t + 322234) (314928 * t + 161117) (by omega),
    s_val (314928 * t + 161117) (944784 * t + 483352) (by omega),
    s_val (944784 * t + 483352) (472392 * t + 241676) (by omega),
    s_val (472392 * t + 241676) (236196 * t + 120838) (by omega),
    s_val (236196 * t + 120838) (118098 * t + 60419) (by omega)]
  omega

lemma desc_67071 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 67071) < 131072 * t + 67071 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 67071) (393216 * t + 201214) (by omega),
    s_val (393216 * t + 201214) (196608 * t + 100607) (by omega),
    s_val (196608 * t + 100607) (589824 * t + 301822) (by omega),
    s_val (589824 * t + 301822) (294912 * t + 150911) (by omega),
    s_val (294912 * t + 150911) (884736 * t + 452734) (by omega),
    s_val (884736 * t + 452734) (442368 * t + 226367) (by omega),
    s_val (442368 * t + 226367) (1327104 * t + 679102) (by omega),
    s_val (1327104 * t + 679102) (663552 * t + 339551) (by omega),
    s_val (663552 * t + 339551) (1990656 * t + 1018654) (by omega),
    s_val (1990656 * t + 1018654) (995328 * t + 509327) (by omega),
    s_val (995328 * t + 509327) (2985984 * t + 1527982) (by omega),
    s_val (2985984 * t + 1527982) (1492992 * t + 763991) (by omega),
    s_val (1492992 * t + 763991) (4478976 * t + 2291974) (by omega),
    s_val (4478976 * t + 2291974) (2239488 * t + 1145987) (by omega),
    s_val (2239488 * t + 1145987) (6718464 * t + 3437962) (by omega),
    s_val (6718464 * t + 3437962) (3359232 * t + 1718981) (by omega),
    s_val (3359232 * t + 1718981) (10077696 * t + 5156944) (by omega),
    s_val (10077696 * t + 5156944) (5038848 * t + 2578472) (by omega),
    s_val (5038848 * t + 2578472) (2519424 * t + 1289236) (by omega),
    s_val (2519424 * t + 1289236) (1259712 * t + 644618) (by omega),
    s_val (1259712 * t + 644618) (629856 * t + 322309) (by omega),
    s_val (629856 * t + 322309) (1889568 * t + 966928) (by omega),
    s_val (1889568 * t + 966928) (944784 * t + 483464) (by omega),
    s_val (944784 * t + 483464) (472392 * t + 241732) (by omega),
    s_val (472392 * t + 241732) (236196 * t + 120866) (by omega),
    s_val (236196 * t + 120866) (118098 * t + 60433) (by omega)]
  omega

lemma desc_67311 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 67311) < 131072 * t + 67311 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 67311) (393216 * t + 201934) (by omega),
    s_val (393216 * t + 201934) (196608 * t + 100967) (by omega),
    s_val (196608 * t + 100967) (589824 * t + 302902) (by omega),
    s_val (589824 * t + 302902) (294912 * t + 151451) (by omega),
    s_val (294912 * t + 151451) (884736 * t + 454354) (by omega),
    s_val (884736 * t + 454354) (442368 * t + 227177) (by omega),
    s_val (442368 * t + 227177) (1327104 * t + 681532) (by omega),
    s_val (1327104 * t + 681532) (663552 * t + 340766) (by omega),
    s_val (663552 * t + 340766) (331776 * t + 170383) (by omega),
    s_val (331776 * t + 170383) (995328 * t + 511150) (by omega),
    s_val (995328 * t + 511150) (497664 * t + 255575) (by omega),
    s_val (497664 * t + 255575) (1492992 * t + 766726) (by omega),
    s_val (1492992 * t + 766726) (746496 * t + 383363) (by omega),
    s_val (746496 * t + 383363) (2239488 * t + 1150090) (by omega),
    s_val (2239488 * t + 1150090) (1119744 * t + 575045) (by omega),
    s_val (1119744 * t + 575045) (3359232 * t + 1725136) (by omega),
    s_val (3359232 * t + 1725136) (1679616 * t + 862568) (by omega),
    s_val (1679616 * t + 862568) (839808 * t + 431284) (by omega),
    s_val (839808 * t + 431284) (419904 * t + 215642) (by omega),
    s_val (419904 * t + 215642) (209952 * t + 107821) (by omega),
    s_val (209952 * t + 107821) (629856 * t + 323464) (by omega),
    s_val (629856 * t + 323464) (314928 * t + 161732) (by omega),
    s_val (314928 * t + 161732) (157464 * t + 80866) (by omega),
    s_val (157464 * t + 80866) (78732 * t + 40433) (by omega)]
  omega

lemma desc_67815 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 67815) < 131072 * t + 67815 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 67815) (393216 * t + 203446) (by omega),
    s_val (393216 * t + 203446) (196608 * t + 101723) (by omega),
    s_val (196608 * t + 101723) (589824 * t + 305170) (by omega),
    s_val (589824 * t + 305170) (294912 * t + 152585) (by omega),
    s_val (294912 * t + 152585) (884736 * t + 457756) (by omega),
    s_val (884736 * t + 457756) (442368 * t + 228878) (by omega),
    s_val (442368 * t + 228878) (221184 * t + 114439) (by omega),
    s_val (221184 * t + 114439) (663552 * t + 343318) (by omega),
    s_val (663552 * t + 343318) (331776 * t + 171659) (by omega),
    s_val (331776 * t + 171659) (995328 * t + 514978) (by omega),
    s_val (995328 * t + 514978) (497664 * t + 257489) (by omega),
    s_val (497664 * t + 257489) (1492992 * t + 772468) (by omega),
    s_val (1492992 * t + 772468) (746496 * t + 386234) (by omega),
    s_val (746496 * t + 386234) (373248 * t + 193117) (by omega),
    s_val (373248 * t + 193117) (1119744 * t + 579352) (by omega),
    s_val (1119744 * t + 579352) (559872 * t + 289676) (by omega),
    s_val (559872 * t + 289676) (279936 * t + 144838) (by omega),
    s_val (279936 * t + 144838) (139968 * t + 72419) (by omega),
    s_val (139968 * t + 72419) (419904 * t + 217258) (by omega),
    s_val (419904 * t + 217258) (209952 * t + 108629) (by omega),
    s_val (209952 * t + 108629) (629856 * t + 325888) (by omega),
    s_val (629856 * t + 325888) (314928 * t + 162944) (by omega),
    s_val (314928 * t + 162944) (157464 * t + 81472) (by omega),
    s_val (157464 * t + 81472) (78732 * t + 40736) (by omega)]
  omega

lemma desc_67835 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 67835) < 131072 * t + 67835 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 67835) (393216 * t + 203506) (by omega),
    s_val (393216 * t + 203506) (196608 * t + 101753) (by omega),
    s_val (196608 * t + 101753) (589824 * t + 305260) (by omega),
    s_val (589824 * t + 305260) (294912 * t + 152630) (by omega),
    s_val (294912 * t + 152630) (147456 * t + 76315) (by omega),
    s_val (147456 * t + 76315) (442368 * t + 228946) (by omega),
    s_val (442368 * t + 228946) (221184 * t + 114473) (by omega),
    s_val (221184 * t + 114473) (663552 * t + 343420) (by omega),
    s_val (663552 * t + 343420) (331776 * t + 171710) (by omega),
    s_val (331776 * t + 171710) (165888 * t + 85855) (by omega),
    s_val (165888 * t + 85855) (497664 * t + 257566) (by omega),
    s_val (497664 * t + 257566) (248832 * t + 128783) (by omega),
    s_val (248832 * t + 128783) (746496 * t + 386350) (by omega),
    s_val (746496 * t + 386350) (373248 * t + 193175) (by omega),
    s_val (373248 * t + 193175) (1119744 * t + 579526) (by omega),
    s_val (1119744 * t + 579526) (559872 * t + 289763) (by omega),
    s_val (559872 * t + 289763) (1679616 * t + 869290) (by omega),
    s_val (1679616 * t + 869290) (839808 * t + 434645) (by omega),
    s_val (839808 * t + 434645) (2519424 * t + 1303936) (by omega),
    s_val (2519424 * t + 1303936) (1259712 * t + 651968) (by omega),
    s_val (1259712 * t + 651968) (629856 * t + 325984) (by omega),
    s_val (629856 * t + 325984) (314928 * t + 162992) (by omega),
    s_val (314928 * t + 162992) (157464 * t + 81496) (by omega),
    s_val (157464 * t + 81496) (78732 * t + 40748) (by omega)]
  omega

lemma desc_67839 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 67839) < 131072 * t + 67839 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 67839) (393216 * t + 203518) (by omega),
    s_val (393216 * t + 203518) (196608 * t + 101759) (by omega),
    s_val (196608 * t + 101759) (589824 * t + 305278) (by omega),
    s_val (589824 * t + 305278) (294912 * t + 152639) (by omega),
    s_val (294912 * t + 152639) (884736 * t + 457918) (by omega),
    s_val (884736 * t + 457918) (442368 * t + 228959) (by omega),
    s_val (442368 * t + 228959) (1327104 * t + 686878) (by omega),
    s_val (1327104 * t + 686878) (663552 * t + 343439) (by omega),
    s_val (663552 * t + 343439) (1990656 * t + 1030318) (by omega),
    s_val (1990656 * t + 1030318) (995328 * t + 515159) (by omega),
    s_val (995328 * t + 515159) (2985984 * t + 1545478) (by omega),
    s_val (2985984 * t + 1545478) (1492992 * t + 772739) (by omega),
    s_val (1492992 * t + 772739) (4478976 * t + 2318218) (by omega),
    s_val (4478976 * t + 2318218) (2239488 * t + 1159109) (by omega),
    s_val (2239488 * t + 1159109) (6718464 * t + 3477328) (by omega),
    s_val (6718464 * t + 3477328) (3359232 * t + 1738664) (by omega),
    s_val (3359232 * t + 1738664) (1679616 * t + 869332) (by omega),
    s_val (1679616 * t + 869332) (839808 * t + 434666) (by omega),
    s_val (839808 * t + 434666) (419904 * t + 217333) (by omega),
    s_val (419904 * t + 217333) (1259712 * t + 652000) (by omega),
    s_val (1259712 * t + 652000) (629856 * t + 326000) (by omega),
    s_val (629856 * t + 326000) (314928 * t + 163000) (by omega),
    s_val (314928 * t + 163000) (157464 * t + 81500) (by omega),
    s_val (157464 * t + 81500) (78732 * t + 40750) (by omega)]
  omega

lemma desc_68327 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 68327) < 131072 * t + 68327 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 68327) (393216 * t + 204982) (by omega),
    s_val (393216 * t + 204982) (196608 * t + 102491) (by omega),
    s_val (196608 * t + 102491) (589824 * t + 307474) (by omega),
    s_val (589824 * t + 307474) (294912 * t + 153737) (by omega),
    s_val (294912 * t + 153737) (884736 * t + 461212) (by omega),
    s_val (884736 * t + 461212) (442368 * t + 230606) (by omega),
    s_val (442368 * t + 230606) (221184 * t + 115303) (by omega),
    s_val (221184 * t + 115303) (663552 * t + 345910) (by omega),
    s_val (663552 * t + 345910) (331776 * t + 172955) (by omega),
    s_val (331776 * t + 172955) (995328 * t + 518866) (by omega),
    s_val (995328 * t + 518866) (497664 * t + 259433) (by omega),
    s_val (497664 * t + 259433) (1492992 * t + 778300) (by omega),
    s_val (1492992 * t + 778300) (746496 * t + 389150) (by omega),
    s_val (746496 * t + 389150) (373248 * t + 194575) (by omega),
    s_val (373248 * t + 194575) (1119744 * t + 583726) (by omega),
    s_val (1119744 * t + 583726) (559872 * t + 291863) (by omega),
    s_val (559872 * t + 291863) (1679616 * t + 875590) (by omega),
    s_val (1679616 * t + 875590) (839808 * t + 437795) (by omega),
    s_val (839808 * t + 437795) (2519424 * t + 1313386) (by omega),
    s_val (2519424 * t + 1313386) (1259712 * t + 656693) (by omega),
    s_val (1259712 * t + 656693) (3779136 * t + 1970080) (by omega),
    s_val (3779136 * t + 1970080) (1889568 * t + 985040) (by omega),
    s_val (1889568 * t + 985040) (944784 * t + 492520) (by omega),
    s_val (944784 * t + 492520) (472392 * t + 246260) (by omega),
    s_val (472392 * t + 246260) (236196 * t + 123130) (by omega),
    s_val (236196 * t + 123130) (118098 * t + 61565) (by omega)]
  omega

lemma desc_68335 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 68335) < 131072 * t + 68335 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 68335) (393216 * t + 205006) (by omega),
    s_val (393216 * t + 205006) (196608 * t + 102503) (by omega),
    s_val (196608 * t + 102503) (589824 * t + 307510) (by omega),
    s_val (589824 * t + 307510) (294912 * t + 153755) (by omega),
    s_val (294912 * t + 153755) (884736 * t + 461266) (by omega),
    s_val (884736 * t + 461266) (442368 * t + 230633) (by omega),
    s_val (442368 * t + 230633) (1327104 * t + 691900) (by omega),
    s_val (1327104 * t + 691900) (663552 * t + 345950) (by omega),
    s_val (663552 * t + 345950) (331776 * t + 172975) (by omega),
    s_val (331776 * t + 172975) (995328 * t + 518926) (by omega),
    s_val (995328 * t + 518926) (497664 * t + 259463) (by omega),
    s_val (497664 * t + 259463) (1492992 * t + 778390) (by omega),
    s_val (1492992 * t + 778390) (746496 * t + 389195) (by omega),
    s_val (746496 * t + 389195) (2239488 * t + 1167586) (by omega),
    s_val (2239488 * t + 1167586) (1119744 * t + 583793) (by omega),
    s_val (1119744 * t + 583793) (3359232 * t + 1751380) (by omega),
    s_val (3359232 * t + 1751380) (1679616 * t + 875690) (by omega),
    s_val (1679616 * t + 875690) (839808 * t + 437845) (by omega),
    s_val (839808 * t + 437845) (2519424 * t + 1313536) (by omega),
    s_val (2519424 * t + 1313536) (1259712 * t + 656768) (by omega),
    s_val (1259712 * t + 656768) (629856 * t + 328384) (by omega),
    s_val (629856 * t + 328384) (314928 * t + 164192) (by omega),
    s_val (314928 * t + 164192) (157464 * t + 82096) (by omega),
    s_val (157464 * t + 82096) (78732 * t + 41048) (by omega)]
  omega

lemma desc_68839 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 68839) < 131072 * t + 68839 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 68839) (393216 * t + 206518) (by omega),
    s_val (393216 * t + 206518) (196608 * t + 103259) (by omega),
    s_val (196608 * t + 103259) (589824 * t + 309778) (by omega),
    s_val (589824 * t + 309778) (294912 * t + 154889) (by omega),
    s_val (294912 * t + 154889) (884736 * t + 464668) (by omega),
    s_val (884736 * t + 464668) (442368 * t + 232334) (by omega),
    s_val (442368 * t + 232334) (221184 * t + 116167) (by omega),
    s_val (221184 * t + 116167) (663552 * t + 348502) (by omega),
    s_val (663552 * t + 348502) (331776 * t + 174251) (by omega),
    s_val (331776 * t + 174251) (995328 * t + 522754) (by omega),
    s_val (995328 * t + 522754) (497664 * t + 261377) (by omega),
    s_val (497664 * t + 261377) (1492992 * t + 784132) (by omega),
    s_val (1492992 * t + 784132) (746496 * t + 392066) (by omega),
    s_val (746496 * t + 392066) (373248 * t + 196033) (by omega),
    s_val (373248 * t + 196033) (1119744 * t + 588100) (by omega),
    s_val (1119744 * t + 588100) (559872 * t + 294050) (by omega),
    s_val (559872 * t + 294050) (279936 * t + 147025) (by omega),
    s_val (279936 * t + 147025) (839808 * t + 441076) (by omega),
    s_val (839808 * t + 441076) (419904 * t + 220538) (by omega),
    s_val (419904 * t + 220538) (209952 * t + 110269) (by omega),
    s_val (209952 * t + 110269) (629856 * t + 330808) (by omega),
    s_val (629856 * t + 330808) (314928 * t + 165404) (by omega),
    s_val (314928 * t + 165404) (157464 * t + 82702) (by omega),
    s_val (157464 * t + 82702) (78732 * t + 41351) (by omega)]
  omega

lemma desc_69351 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 69351) < 131072 * t + 69351 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 69351) (393216 * t + 208054) (by omega),
    s_val (393216 * t + 208054) (196608 * t + 104027) (by omega),
    s_val (196608 * t + 104027) (589824 * t + 312082) (by omega),
    s_val (589824 * t + 312082) (294912 * t + 156041) (by omega),
    s_val (294912 * t + 156041) (884736 * t + 468124) (by omega),
    s_val (884736 * t + 468124) (442368 * t + 234062) (by omega),
    s_val (442368 * t + 234062) (221184 * t + 117031) (by omega),
    s_val (221184 * t + 117031) (663552 * t + 351094) (by omega),
    s_val (663552 * t + 351094) (331776 * t + 175547) (by omega),
    s_val (331776 * t + 175547) (995328 * t + 526642) (by omega),
    s_val (995328 * t + 526642) (497664 * t + 263321) (by omega),
    s_val (497664 * t + 263321) (1492992 * t + 789964) (by omega),
    s_val (1492992 * t + 789964) (746496 * t + 394982) (by omega),
    s_val (746496 * t + 394982) (373248 * t + 197491) (by omega),
    s_val (373248 * t + 197491) (1119744 * t + 592474) (by omega),
    s_val (1119744 * t + 592474) (559872 * t + 296237) (by omega),
    s_val (559872 * t + 296237) (1679616 * t + 888712) (by omega),
    s_val (1679616 * t + 888712) (839808 * t + 444356) (by omega),
    s_val (839808 * t + 444356) (419904 * t + 222178) (by omega),
    s_val (419904 * t + 222178) (209952 * t + 111089) (by omega),
    s_val (209952 * t + 111089) (629856 * t + 333268) (by omega),
    s_val (629856 * t + 333268) (314928 * t + 166634) (by omega),
    s_val (314928 * t + 166634) (157464 * t + 83317) (by omega),
    s_val (157464 * t + 83317) (472392 * t + 249952) (by omega),
    s_val (472392 * t + 249952) (236196 * t + 124976) (by omega),
    s_val (236196 * t + 124976) (118098 * t + 62488) (by omega)]
  omega

lemma desc_82171 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 82171) < 131072 * t + 82171 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 82171) (393216 * t + 246514) (by omega),
    s_val (393216 * t + 246514) (196608 * t + 123257) (by omega),
    s_val (196608 * t + 123257) (589824 * t + 369772) (by omega),
    s_val (589824 * t + 369772) (294912 * t + 184886) (by omega),
    s_val (294912 * t + 184886) (147456 * t + 92443) (by omega),
    s_val (147456 * t + 92443) (442368 * t + 277330) (by omega),
    s_val (442368 * t + 277330) (221184 * t + 138665) (by omega),
    s_val (221184 * t + 138665) (663552 * t + 415996) (by omega),
    s_val (663552 * t + 415996) (331776 * t + 207998) (by omega),
    s_val (331776 * t + 207998) (165888 * t + 103999) (by omega),
    s_val (165888 * t + 103999) (497664 * t + 311998) (by omega),
    s_val (497664 * t + 311998) (248832 * t + 155999) (by omega),
    s_val (248832 * t + 155999) (746496 * t + 467998) (by omega),
    s_val (746496 * t + 467998) (373248 * t + 233999) (by omega),
    s_val (373248 * t + 233999) (1119744 * t + 701998) (by omega),
    s_val (1119744 * t + 701998) (559872 * t + 350999) (by omega),
    s_val (559872 * t + 350999) (1679616 * t + 1052998) (by omega),
    s_val (1679616 * t + 1052998) (839808 * t + 526499) (by omega),
    s_val (839808 * t + 526499) (2519424 * t + 1579498) (by omega),
    s_val (2519424 * t + 1579498) (1259712 * t + 789749) (by omega),
    s_val (1259712 * t + 789749) (3779136 * t + 2369248) (by omega),
    s_val (3779136 * t + 2369248) (1889568 * t + 1184624) (by omega),
    s_val (1889568 * t + 1184624) (944784 * t + 592312) (by omega),
    s_val (944784 * t + 592312) (472392 * t + 296156) (by omega),
    s_val (472392 * t + 296156) (236196 * t + 148078) (by omega),
    s_val (236196 * t + 148078) (118098 * t + 74039) (by omega)]
  omega

lemma desc_82399 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 82399) < 131072 * t + 82399 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 82399) (393216 * t + 247198) (by omega),
    s_val (393216 * t + 247198) (196608 * t + 123599) (by omega),
    s_val (196608 * t + 123599) (589824 * t + 370798) (by omega),
    s_val (589824 * t + 370798) (294912 * t + 185399) (by omega),
    s_val (294912 * t + 185399) (884736 * t + 556198) (by omega),
    s_val (884736 * t + 556198) (442368 * t + 278099) (by omega),
    s_val (442368 * t + 278099) (1327104 * t + 834298) (by omega),
    s_val (1327104 * t + 834298) (663552 * t + 417149) (by omega),
    s_val (663552 * t + 417149) (1990656 * t + 1251448) (by omega),
    s_val (1990656 * t + 1251448) (995328 * t + 625724) (by omega),
    s_val (995328 * t + 625724) (497664 * t + 312862) (by omega),
    s_val (497664 * t + 312862) (248832 * t + 156431) (by omega),
    s_val (248832 * t + 156431) (746496 * t + 469294) (by omega),
    s_val (746496 * t + 469294) (373248 * t + 234647) (by omega),
    s_val (373248 * t + 234647) (1119744 * t + 703942) (by omega),
    s_val (1119744 * t + 703942) (559872 * t + 351971) (by omega),
    s_val (559872 * t + 351971) (1679616 * t + 1055914) (by omega),
    s_val (1679616 * t + 1055914) (839808 * t + 527957) (by omega),
    s_val (839808 * t + 527957) (2519424 * t + 1583872) (by omega),
    s_val (2519424 * t + 1583872) (1259712 * t + 791936) (by omega),
    s_val (1259712 * t + 791936) (629856 * t + 395968) (by omega),
    s_val (629856 * t + 395968) (314928 * t + 197984) (by omega),
    s_val (314928 * t + 197984) (157464 * t + 98992) (by omega),
    s_val (157464 * t + 98992) (78732 * t + 49496) (by omega)]
  omega

lemma desc_82407 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 82407) < 131072 * t + 82407 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 82407) (393216 * t + 247222) (by omega),
    s_val (393216 * t + 247222) (196608 * t + 123611) (by omega),
    s_val (196608 * t + 123611) (589824 * t + 370834) (by omega),
    s_val (589824 * t + 370834) (294912 * t + 185417) (by omega),
    s_val (294912 * t + 185417) (884736 * t + 556252) (by omega),
    s_val (884736 * t + 556252) (442368 * t + 278126) (by omega),
    s_val (442368 * t + 278126) (221184 * t + 139063) (by omega),
    s_val (221184 * t + 139063) (663552 * t + 417190) (by omega),
    s_val (663552 * t + 417190) (331776 * t + 208595) (by omega),
    s_val (331776 * t + 208595) (995328 * t + 625786) (by omega),
    s_val (995328 * t + 625786) (497664 * t + 312893) (by omega),
    s_val (497664 * t + 312893) (1492992 * t + 938680) (by omega),
    s_val (1492992 * t + 938680) (746496 * t + 469340) (by omega),
    s_val (746496 * t + 469340) (373248 * t + 234670) (by omega),
    s_val (373248 * t + 234670) (186624 * t + 117335) (by omega),
    s_val (186624 * t + 117335) (559872 * t + 352006) (by omega),
    s_val (559872 * t + 352006) (279936 * t + 176003) (by omega),
    s_val (279936 * t + 176003) (839808 * t + 528010) (by omega),
    s_val (839808 * t + 528010) (419904 * t + 264005) (by omega),
    s_val (419904 * t + 264005) (1259712 * t + 792016) (by omega),
    s_val (1259712 * t + 792016) (629856 * t + 396008) (by omega),
    s_val (629856 * t + 396008) (314928 * t + 198004) (by omega),
    s_val (314928 * t + 198004) (157464 * t + 99002) (by omega),
    s_val (157464 * t + 99002) (78732 * t + 49501) (by omega)]
  omega

lemma desc_82663 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 82663) < 131072 * t + 82663 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 82663) (393216 * t + 247990) (by omega),
    s_val (393216 * t + 247990) (196608 * t + 123995) (by omega),
    s_val (196608 * t + 123995) (589824 * t + 371986) (by omega),
    s_val (589824 * t + 371986) (294912 * t + 185993) (by omega),
    s_val (294912 * t + 185993) (884736 * t + 557980) (by omega),
    s_val (884736 * t + 557980) (442368 * t + 278990) (by omega),
    s_val (442368 * t + 278990) (221184 * t + 139495) (by omega),
    s_val (221184 * t + 139495) (663552 * t + 418486) (by omega),
    s_val (663552 * t + 418486) (331776 * t + 209243) (by omega),
    s_val (331776 * t + 209243) (995328 * t + 627730) (by omega),
    s_val (995328 * t + 627730) (497664 * t + 313865) (by omega),
    s_val (497664 * t + 313865) (1492992 * t + 941596) (by omega),
    s_val (1492992 * t + 941596) (746496 * t + 470798) (by omega),
    s_val (746496 * t + 470798) (373248 * t + 235399) (by omega),
    s_val (373248 * t + 235399) (1119744 * t + 706198) (by omega),
    s_val (1119744 * t + 706198) (559872 * t + 353099) (by omega),
    s_val (559872 * t + 353099) (1679616 * t + 1059298) (by omega),
    s_val (1679616 * t + 1059298) (839808 * t + 529649) (by omega),
    s_val (839808 * t + 529649) (2519424 * t + 1588948) (by omega),
    s_val (2519424 * t + 1588948) (1259712 * t + 794474) (by omega),
    s_val (1259712 * t + 794474) (629856 * t + 397237) (by omega),
    s_val (629856 * t + 397237) (1889568 * t + 1191712) (by omega),
    s_val (1889568 * t + 1191712) (944784 * t + 595856) (by omega),
    s_val (944784 * t + 595856) (472392 * t + 297928) (by omega),
    s_val (472392 * t + 297928) (236196 * t + 148964) (by omega),
    s_val (236196 * t + 148964) (118098 * t + 74482) (by omega)]
  omega

lemma desc_82671 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 82671) < 131072 * t + 82671 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 82671) (393216 * t + 248014) (by omega),
    s_val (393216 * t + 248014) (196608 * t + 124007) (by omega),
    s_val (196608 * t + 124007) (589824 * t + 372022) (by omega),
    s_val (589824 * t + 372022) (294912 * t + 186011) (by omega),
    s_val (294912 * t + 186011) (884736 * t + 558034) (by omega),
    s_val (884736 * t + 558034) (442368 * t + 279017) (by omega),
    s_val (442368 * t + 279017) (1327104 * t + 837052) (by omega),
    s_val (1327104 * t + 837052) (663552 * t + 418526) (by omega),
    s_val (663552 * t + 418526) (331776 * t + 209263) (by omega),
    s_val (331776 * t + 209263) (995328 * t + 627790) (by omega),
    s_val (995328 * t + 627790) (497664 * t + 313895) (by omega),
    s_val (497664 * t + 313895) (1492992 * t + 941686) (by omega),
    s_val (1492992 * t + 941686) (746496 * t + 470843) (by omega),
    s_val (746496 * t + 470843) (2239488 * t + 1412530) (by omega),
    s_val (2239488 * t + 1412530) (1119744 * t + 706265) (by omega),
    s_val (1119744 * t + 706265) (3359232 * t + 2118796) (by omega),
    s_val (3359232 * t + 2118796) (1679616 * t + 1059398) (by omega),
    s_val (1679616 * t + 1059398) (839808 * t + 529699) (by omega),
    s_val (839808 * t + 529699) (2519424 * t + 1589098) (by omega),
    s_val (2519424 * t + 1589098) (1259712 * t + 794549) (by omega),
    s_val (1259712 * t + 794549) (3779136 * t + 2383648) (by omega),
    s_val (3779136 * t + 2383648) (1889568 * t + 1191824) (by omega),
    s_val (1889568 * t + 1191824) (944784 * t + 595912) (by omega),
    s_val (944784 * t + 595912) (472392 * t + 297956) (by omega),
    s_val (472392 * t + 297956) (236196 * t + 148978) (by omega),
    s_val (236196 * t + 148978) (118098 * t + 74489) (by omega)]
  omega

lemma desc_82683 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 82683) < 131072 * t + 82683 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 82683) (393216 * t + 248050) (by omega),
    s_val (393216 * t + 248050) (196608 * t + 124025) (by omega),
    s_val (196608 * t + 124025) (589824 * t + 372076) (by omega),
    s_val (589824 * t + 372076) (294912 * t + 186038) (by omega),
    s_val (294912 * t + 186038) (147456 * t + 93019) (by omega),
    s_val (147456 * t + 93019) (442368 * t + 279058) (by omega),
    s_val (442368 * t + 279058) (221184 * t + 139529) (by omega),
    s_val (221184 * t + 139529) (663552 * t + 418588) (by omega),
    s_val (663552 * t + 418588) (331776 * t + 209294) (by omega),
    s_val (331776 * t + 209294) (165888 * t + 104647) (by omega),
    s_val (165888 * t + 104647) (497664 * t + 313942) (by omega),
    s_val (497664 * t + 313942) (248832 * t + 156971) (by omega),
    s_val (248832 * t + 156971) (746496 * t + 470914) (by omega),
    s_val (746496 * t + 470914) (373248 * t + 235457) (by omega),
    s_val (373248 * t + 235457) (1119744 * t + 706372) (by omega),
    s_val (1119744 * t + 706372) (559872 * t + 353186) (by omega),
    s_val (559872 * t + 353186) (279936 * t + 176593) (by omega),
    s_val (279936 * t + 176593) (839808 * t + 529780) (by omega),
    s_val (839808 * t + 529780) (419904 * t + 264890) (by omega),
    s_val (419904 * t + 264890) (209952 * t + 132445) (by omega),
    s_val (209952 * t + 132445) (629856 * t + 397336) (by omega),
    s_val (629856 * t + 397336) (314928 * t + 198668) (by omega),
    s_val (314928 * t + 198668) (157464 * t + 99334) (by omega),
    s_val (157464 * t + 99334) (78732 * t + 49667) (by omega)]
  omega

lemma desc_82927 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 82927) < 131072 * t + 82927 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 82927) (393216 * t + 248782) (by omega),
    s_val (393216 * t + 248782) (196608 * t + 124391) (by omega),
    s_val (196608 * t + 124391) (589824 * t + 373174) (by omega),
    s_val (589824 * t + 373174) (294912 * t + 186587) (by omega),
    s_val (294912 * t + 186587) (884736 * t + 559762) (by omega),
    s_val (884736 * t + 559762) (442368 * t + 279881) (by omega),
    s_val (442368 * t + 279881) (1327104 * t + 839644) (by omega),
    s_val (1327104 * t + 839644) (663552 * t + 419822) (by omega),
    s_val (663552 * t + 419822) (331776 * t + 209911) (by omega),
    s_val (331776 * t + 209911) (995328 * t + 629734) (by omega),
    s_val (995328 * t + 629734) (497664 * t + 314867) (by omega),
    s_val (497664 * t + 314867) (1492992 * t + 944602) (by omega),
    s_val (1492992 * t + 944602) (746496 * t + 472301) (by omega),
    s_val (746496 * t + 472301) (2239488 * t + 1416904) (by omega),
    s_val (2239488 * t + 1416904) (1119744 * t + 708452) (by omega),
    s_val (1119744 * t + 708452) (559872 * t + 354226) (by omega),
    s_val (559872 * t + 354226) (279936 * t + 177113) (by omega),
    s_val (279936 * t + 177113) (839808 * t + 531340) (by omega),
    s_val (839808 * t + 531340) (419904 * t + 265670) (by omega),
    s_val (419904 * t + 265670) (209952 * t + 132835) (by omega),
    s_val (209952 * t + 132835) (629856 * t + 398506) (by omega),
    s_val (629856 * t + 398506) (314928 * t + 199253) (by omega),
    s_val (314928 * t + 199253) (944784 * t + 597760) (by omega),
    s_val (944784 * t + 597760) (472392 * t + 298880) (by omega),
    s_val (472392 * t + 298880) (236196 * t + 149440) (by omega),
    s_val (236196 * t + 149440) (118098 * t + 74720) (by omega)]
  omega

lemma desc_83195 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 83195) < 131072 * t + 83195 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 83195) (393216 * t + 249586) (by omega),
    s_val (393216 * t + 249586) (196608 * t + 124793) (by omega),
    s_val (196608 * t + 124793) (589824 * t + 374380) (by omega),
    s_val (589824 * t + 374380) (294912 * t + 187190) (by omega),
    s_val (294912 * t + 187190) (147456 * t + 93595) (by omega),
    s_val (147456 * t + 93595) (442368 * t + 280786) (by omega),
    s_val (442368 * t + 280786) (221184 * t + 140393) (by omega),
    s_val (221184 * t + 140393) (663552 * t + 421180) (by omega),
    s_val (663552 * t + 421180) (331776 * t + 210590) (by omega),
    s_val (331776 * t + 210590) (165888 * t + 105295) (by omega),
    s_val (165888 * t + 105295) (497664 * t + 315886) (by omega),
    s_val (497664 * t + 315886) (248832 * t + 157943) (by omega),
    s_val (248832 * t + 157943) (746496 * t + 473830) (by omega),
    s_val (746496 * t + 473830) (373248 * t + 236915) (by omega),
    s_val (373248 * t + 236915) (1119744 * t + 710746) (by omega),
    s_val (1119744 * t + 710746) (559872 * t + 355373) (by omega),
    s_val (559872 * t + 355373) (1679616 * t + 1066120) (by omega),
    s_val (1679616 * t + 1066120) (839808 * t + 533060) (by omega),
    s_val (839808 * t + 533060) (419904 * t + 266530) (by omega),
    s_val (419904 * t + 266530) (209952 * t + 133265) (by omega),
    s_val (209952 * t + 133265) (629856 * t + 399796) (by omega),
    s_val (629856 * t + 399796) (314928 * t + 199898) (by omega),
    s_val (314928 * t + 199898) (157464 * t + 99949) (by omega),
    s_val (157464 * t + 99949) (472392 * t + 299848) (by omega),
    s_val (472392 * t + 299848) (236196 * t + 149924) (by omega),
    s_val (236196 * t + 149924) (118098 * t + 74962) (by omega)]
  omega

lemma desc_83695 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 83695) < 131072 * t + 83695 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 83695) (393216 * t + 251086) (by omega),
    s_val (393216 * t + 251086) (196608 * t + 125543) (by omega),
    s_val (196608 * t + 125543) (589824 * t + 376630) (by omega),
    s_val (589824 * t + 376630) (294912 * t + 188315) (by omega),
    s_val (294912 * t + 188315) (884736 * t + 564946) (by omega),
    s_val (884736 * t + 564946) (442368 * t + 282473) (by omega),
    s_val (442368 * t + 282473) (1327104 * t + 847420) (by omega),
    s_val (1327104 * t + 847420) (663552 * t + 423710) (by omega),
    s_val (663552 * t + 423710) (331776 * t + 211855) (by omega),
    s_val (331776 * t + 211855) (995328 * t + 635566) (by omega),
    s_val (995328 * t + 635566) (497664 * t + 317783) (by omega),
    s_val (497664 * t + 317783) (1492992 * t + 953350) (by omega),
    s_val (1492992 * t + 953350) (746496 * t + 476675) (by omega),
    s_val (746496 * t + 476675) (2239488 * t + 1430026) (by omega),
    s_val (2239488 * t + 1430026) (1119744 * t + 715013) (by omega),
    s_val (1119744 * t + 715013) (3359232 * t + 2145040) (by omega),
    s_val (3359232 * t + 2145040) (1679616 * t + 1072520) (by omega),
    s_val (1679616 * t + 1072520) (839808 * t + 536260) (by omega),
    s_val (839808 * t + 536260) (419904 * t + 268130) (by omega),
    s_val (419904 * t + 268130) (209952 * t + 134065) (by omega),
    s_val (209952 * t + 134065) (629856 * t + 402196) (by omega),
    s_val (629856 * t + 402196) (314928 * t + 201098) (by omega),
    s_val (314928 * t + 201098) (157464 * t + 100549) (by omega),
    s_val (157464 * t + 100549) (472392 * t + 301648) (by omega),
    s_val (472392 * t + 301648) (236196 * t + 150824) (by omega),
    s_val (236196 * t + 150824) (118098 * t + 75412) (by omega)]
  omega

lemma desc_84455 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 84455) < 131072 * t + 84455 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 84455) (393216 * t + 253366) (by omega),
    s_val (393216 * t + 253366) (196608 * t + 126683) (by omega),
    s_val (196608 * t + 126683) (589824 * t + 380050) (by omega),
    s_val (589824 * t + 380050) (294912 * t + 190025) (by omega),
    s_val (294912 * t + 190025) (884736 * t + 570076) (by omega),
    s_val (884736 * t + 570076) (442368 * t + 285038) (by omega),
    s_val (442368 * t + 285038) (221184 * t + 142519) (by omega),
    s_val (221184 * t + 142519) (663552 * t + 427558) (by omega),
    s_val (663552 * t + 427558) (331776 * t + 213779) (by omega),
    s_val (331776 * t + 213779) (995328 * t + 641338) (by omega),
    s_val (995328 * t + 641338) (497664 * t + 320669) (by omega),
    s_val (497664 * t + 320669) (1492992 * t + 962008) (by omega),
    s_val (1492992 * t + 962008) (746496 * t + 481004) (by omega),
    s_val (746496 * t + 481004) (373248 * t + 240502) (by omega),
    s_val (373248 * t + 240502) (186624 * t + 120251) (by omega),
    s_val (186624 * t + 120251) (559872 * t + 360754) (by omega),
    s_val (559872 * t + 360754) (279936 * t + 180377) (by omega),
    s_val (279936 * t + 180377) (839808 * t + 541132) (by omega),
    s_val (839808 * t + 541132) (419904 * t + 270566) (by omega),
    s_val (419904 * t + 270566) (209952 * t + 135283) (by omega),
    s_val (209952 * t + 135283) (629856 * t + 405850) (by omega),
    s_val (629856 * t + 405850) (314928 * t + 202925) (by omega),
    s_val (314928 * t + 202925) (944784 * t + 608776) (by omega),
    s_val (944784 * t + 608776) (472392 * t + 304388) (by omega),
    s_val (472392 * t + 304388) (236196 * t + 152194) (by omega),
    s_val (236196 * t + 152194) (118098 * t + 76097) (by omega)]
  omega

lemma desc_84735 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 84735) < 131072 * t + 84735 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 84735) (393216 * t + 254206) (by omega),
    s_val (393216 * t + 254206) (196608 * t + 127103) (by omega),
    s_val (196608 * t + 127103) (589824 * t + 381310) (by omega),
    s_val (589824 * t + 381310) (294912 * t + 190655) (by omega),
    s_val (294912 * t + 190655) (884736 * t + 571966) (by omega),
    s_val (884736 * t + 571966) (442368 * t + 285983) (by omega),
    s_val (442368 * t + 285983) (1327104 * t + 857950) (by omega),
    s_val (1327104 * t + 857950) (663552 * t + 428975) (by omega),
    s_val (663552 * t + 428975) (1990656 * t + 1286926) (by omega),
    s_val (1990656 * t + 1286926) (995328 * t + 643463) (by omega),
    s_val (995328 * t + 643463) (2985984 * t + 1930390) (by omega),
    s_val (2985984 * t + 1930390) (1492992 * t + 965195) (by omega),
    s_val (1492992 * t + 965195) (4478976 * t + 2895586) (by omega),
    s_val (4478976 * t + 2895586) (2239488 * t + 1447793) (by omega),
    s_val (2239488 * t + 1447793) (6718464 * t + 4343380) (by omega),
    s_val (6718464 * t + 4343380) (3359232 * t + 2171690) (by omega),
    s_val (3359232 * t + 2171690) (1679616 * t + 1085845) (by omega),
    s_val (1679616 * t + 1085845) (5038848 * t + 3257536) (by omega),
    s_val (5038848 * t + 3257536) (2519424 * t + 1628768) (by omega),
    s_val (2519424 * t + 1628768) (1259712 * t + 814384) (by omega),
    s_val (1259712 * t + 814384) (629856 * t + 407192) (by omega),
    s_val (629856 * t + 407192) (314928 * t + 203596) (by omega),
    s_val (314928 * t + 203596) (157464 * t + 101798) (by omega),
    s_val (157464 * t + 101798) (78732 * t + 50899) (by omega)]
  omega

lemma desc_85223 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 85223) < 131072 * t + 85223 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 85223) (393216 * t + 255670) (by omega),
    s_val (393216 * t + 255670) (196608 * t + 127835) (by omega),
    s_val (196608 * t + 127835) (589824 * t + 383506) (by omega),
    s_val (589824 * t + 383506) (294912 * t + 191753) (by omega),
    s_val (294912 * t + 191753) (884736 * t + 575260) (by omega),
    s_val (884736 * t + 575260) (442368 * t + 287630) (by omega),
    s_val (442368 * t + 287630) (221184 * t + 143815) (by omega),
    s_val (221184 * t + 143815) (663552 * t + 431446) (by omega),
    s_val (663552 * t + 431446) (331776 * t + 215723) (by omega),
    s_val (331776 * t + 215723) (995328 * t + 647170) (by omega),
    s_val (995328 * t + 647170) (497664 * t + 323585) (by omega),
    s_val (497664 * t + 323585) (1492992 * t + 970756) (by omega),
    s_val (1492992 * t + 970756) (746496 * t + 485378) (by omega),
    s_val (746496 * t + 485378) (373248 * t + 242689) (by omega),
    s_val (373248 * t + 242689) (1119744 * t + 728068) (by omega),
    s_val (1119744 * t + 728068) (559872 * t + 364034) (by omega),
    s_val (559872 * t + 364034) (279936 * t + 182017) (by omega),
    s_val (279936 * t + 182017) (839808 * t + 546052) (by omega),
    s_val (839808 * t + 546052) (419904 * t + 273026) (by omega),
    s_val (419904 * t + 273026) (209952 * t + 136513) (by omega),
    s_val (209952 * t + 136513) (629856 * t + 409540) (by omega),
    s_val (629856 * t + 409540) (314928 * t + 204770) (by omega),
    s_val (314928 * t + 204770) (157464 * t + 102385) (by omega),
    s_val (157464 * t + 102385) (472392 * t + 307156) (by omega),
    s_val (472392 * t + 307156) (236196 * t + 153578) (by omega),
    s_val (236196 * t + 153578) (118098 * t + 76789) (by omega)]
  omega

lemma desc_85243 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 85243) < 131072 * t + 85243 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 85243) (393216 * t + 255730) (by omega),
    s_val (393216 * t + 255730) (196608 * t + 127865) (by omega),
    s_val (196608 * t + 127865) (589824 * t + 383596) (by omega),
    s_val (589824 * t + 383596) (294912 * t + 191798) (by omega),
    s_val (294912 * t + 191798) (147456 * t + 95899) (by omega),
    s_val (147456 * t + 95899) (442368 * t + 287698) (by omega),
    s_val (442368 * t + 287698) (221184 * t + 143849) (by omega),
    s_val (221184 * t + 143849) (663552 * t + 431548) (by omega),
    s_val (663552 * t + 431548) (331776 * t + 215774) (by omega),
    s_val (331776 * t + 215774) (165888 * t + 107887) (by omega),
    s_val (165888 * t + 107887) (497664 * t + 323662) (by omega),
    s_val (497664 * t + 323662) (248832 * t + 161831) (by omega),
    s_val (248832 * t + 161831) (746496 * t + 485494) (by omega),
    s_val (746496 * t + 485494) (373248 * t + 242747) (by omega),
    s_val (373248 * t + 242747) (1119744 * t + 728242) (by omega),
    s_val (1119744 * t + 728242) (559872 * t + 364121) (by omega),
    s_val (559872 * t + 364121) (1679616 * t + 1092364) (by omega),
    s_val (1679616 * t + 1092364) (839808 * t + 546182) (by omega),
    s_val (839808 * t + 546182) (419904 * t + 273091) (by omega),
    s_val (419904 * t + 273091) (1259712 * t + 819274) (by omega),
    s_val (1259712 * t + 819274) (629856 * t + 409637) (by omega),
    s_val (629856 * t + 409637) (1889568 * t + 1228912) (by omega),
    s_val (1889568 * t + 1228912) (944784 * t + 614456) (by omega),
    s_val (944784 * t + 614456) (472392 * t + 307228) (by omega),
    s_val (472392 * t + 307228) (236196 * t + 153614) (by omega),
    s_val (236196 * t + 153614) (118098 * t + 76807) (by omega)]
  omega

lemma desc_85735 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 85735) < 131072 * t + 85735 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 85735) (393216 * t + 257206) (by omega),
    s_val (393216 * t + 257206) (196608 * t + 128603) (by omega),
    s_val (196608 * t + 128603) (589824 * t + 385810) (by omega),
    s_val (589824 * t + 385810) (294912 * t + 192905) (by omega),
    s_val (294912 * t + 192905) (884736 * t + 578716) (by omega),
    s_val (884736 * t + 578716) (442368 * t + 289358) (by omega),
    s_val (442368 * t + 289358) (221184 * t + 144679) (by omega),
    s_val (221184 * t + 144679) (663552 * t + 434038) (by omega),
    s_val (663552 * t + 434038) (331776 * t + 217019) (by omega),
    s_val (331776 * t + 217019) (995328 * t + 651058) (by omega),
    s_val (995328 * t + 651058) (497664 * t + 325529) (by omega),
    s_val (497664 * t + 325529) (1492992 * t + 976588) (by omega),
    s_val (1492992 * t + 976588) (746496 * t + 488294) (by omega),
    s_val (746496 * t + 488294) (373248 * t + 244147) (by omega),
    s_val (373248 * t + 244147) (1119744 * t + 732442) (by omega),
    s_val (1119744 * t + 732442) (559872 * t + 366221) (by omega),
    s_val (559872 * t + 366221) (1679616 * t + 1098664) (by omega),
    s_val (1679616 * t + 1098664) (839808 * t + 549332) (by omega),
    s_val (839808 * t + 549332) (419904 * t + 274666) (by omega),
    s_val (419904 * t + 274666) (209952 * t + 137333) (by omega),
    s_val (209952 * t + 137333) (629856 * t + 412000) (by omega),
    s_val (629856 * t + 412000) (314928 * t + 206000) (by omega),
    s_val (314928 * t + 206000) (157464 * t + 103000) (by omega),
    s_val (157464 * t + 103000) (78732 * t + 51500) (by omega)]
  omega

lemma desc_85743 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 85743) < 131072 * t + 85743 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 85743) (393216 * t + 257230) (by omega),
    s_val (393216 * t + 257230) (196608 * t + 128615) (by omega),
    s_val (196608 * t + 128615) (589824 * t + 385846) (by omega),
    s_val (589824 * t + 385846) (294912 * t + 192923) (by omega),
    s_val (294912 * t + 192923) (884736 * t + 578770) (by omega),
    s_val (884736 * t + 578770) (442368 * t + 289385) (by omega),
    s_val (442368 * t + 289385) (1327104 * t + 868156) (by omega),
    s_val (1327104 * t + 868156) (663552 * t + 434078) (by omega),
    s_val (663552 * t + 434078) (331776 * t + 217039) (by omega),
    s_val (331776 * t + 217039) (995328 * t + 651118) (by omega),
    s_val (995328 * t + 651118) (497664 * t + 325559) (by omega),
    s_val (497664 * t + 325559) (1492992 * t + 976678) (by omega),
    s_val (1492992 * t + 976678) (746496 * t + 488339) (by omega),
    s_val (746496 * t + 488339) (2239488 * t + 1465018) (by omega),
    s_val (2239488 * t + 1465018) (1119744 * t + 732509) (by omega),
    s_val (1119744 * t + 732509) (3359232 * t + 2197528) (by omega),
    s_val (3359232 * t + 2197528) (1679616 * t + 1098764) (by omega),
    s_val (1679616 * t + 1098764) (839808 * t + 549382) (by omega),
    s_val (839808 * t + 549382) (419904 * t + 274691) (by omega),
    s_val (419904 * t + 274691) (1259712 * t + 824074) (by omega),
    s_val (1259712 * t + 824074) (629856 * t + 412037) (by omega),
    s_val (629856 * t + 412037) (1889568 * t + 1236112) (by omega),
    s_val (1889568 * t + 1236112) (944784 * t + 618056) (by omega),
    s_val (944784 * t + 618056) (472392 * t + 309028) (by omega),
    s_val (472392 * t + 309028) (236196 * t + 154514) (by omega),
    s_val (236196 * t + 154514) (118098 * t + 77257) (by omega)]
  omega

lemma desc_98543 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 98543) < 131072 * t + 98543 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 98543) (393216 * t + 295630) (by omega),
    s_val (393216 * t + 295630) (196608 * t + 147815) (by omega),
    s_val (196608 * t + 147815) (589824 * t + 443446) (by omega),
    s_val (589824 * t + 443446) (294912 * t + 221723) (by omega),
    s_val (294912 * t + 221723) (884736 * t + 665170) (by omega),
    s_val (884736 * t + 665170) (442368 * t + 332585) (by omega),
    s_val (442368 * t + 332585) (1327104 * t + 997756) (by omega),
    s_val (1327104 * t + 997756) (663552 * t + 498878) (by omega),
    s_val (663552 * t + 498878) (331776 * t + 249439) (by omega),
    s_val (331776 * t + 249439) (995328 * t + 748318) (by omega),
    s_val (995328 * t + 748318) (497664 * t + 374159) (by omega),
    s_val (497664 * t + 374159) (1492992 * t + 1122478) (by omega),
    s_val (1492992 * t + 1122478) (746496 * t + 561239) (by omega),
    s_val (746496 * t + 561239) (2239488 * t + 1683718) (by omega),
    s_val (2239488 * t + 1683718) (1119744 * t + 841859) (by omega),
    s_val (1119744 * t + 841859) (3359232 * t + 2525578) (by omega),
    s_val (3359232 * t + 2525578) (1679616 * t + 1262789) (by omega),
    s_val (1679616 * t + 1262789) (5038848 * t + 3788368) (by omega),
    s_val (5038848 * t + 3788368) (2519424 * t + 1894184) (by omega),
    s_val (2519424 * t + 1894184) (1259712 * t + 947092) (by omega),
    s_val (1259712 * t + 947092) (629856 * t + 473546) (by omega),
    s_val (629856 * t + 473546) (314928 * t + 236773) (by omega),
    s_val (314928 * t + 236773) (944784 * t + 710320) (by omega),
    s_val (944784 * t + 710320) (472392 * t + 355160) (by omega),
    s_val (472392 * t + 355160) (236196 * t + 177580) (by omega),
    s_val (236196 * t + 177580) (118098 * t + 88790) (by omega)]
  omega

lemma desc_98791 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 98791) < 131072 * t + 98791 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 98791) (393216 * t + 296374) (by omega),
    s_val (393216 * t + 296374) (196608 * t + 148187) (by omega),
    s_val (196608 * t + 148187) (589824 * t + 444562) (by omega),
    s_val (589824 * t + 444562) (294912 * t + 222281) (by omega),
    s_val (294912 * t + 222281) (884736 * t + 666844) (by omega),
    s_val (884736 * t + 666844) (442368 * t + 333422) (by omega),
    s_val (442368 * t + 333422) (221184 * t + 166711) (by omega),
    s_val (221184 * t + 166711) (663552 * t + 500134) (by omega),
    s_val (663552 * t + 500134) (331776 * t + 250067) (by omega),
    s_val (331776 * t + 250067) (995328 * t + 750202) (by omega),
    s_val (995328 * t + 750202) (497664 * t + 375101) (by omega),
    s_val (497664 * t + 375101) (1492992 * t + 1125304) (by omega),
    s_val (1492992 * t + 1125304) (746496 * t + 562652) (by omega),
    s_val (746496 * t + 562652) (373248 * t + 281326) (by omega),
    s_val (373248 * t + 281326) (186624 * t + 140663) (by omega),
    s_val (186624 * t + 140663) (559872 * t + 421990) (by omega),
    s_val (559872 * t + 421990) (279936 * t + 210995) (by omega),
    s_val (279936 * t + 210995) (839808 * t + 632986) (by omega),
    s_val (839808 * t + 632986) (419904 * t + 316493) (by omega),
    s_val (419904 * t + 316493) (1259712 * t + 949480) (by omega),
    s_val (1259712 * t + 949480) (629856 * t + 474740) (by omega),
    s_val (629856 * t + 474740) (314928 * t + 237370) (by omega),
    s_val (314928 * t + 237370) (157464 * t + 118685) (by omega),
    s_val (157464 * t + 118685) (472392 * t + 356056) (by omega),
    s_val (472392 * t + 356056) (236196 * t + 178028) (by omega),
    s_val (236196 * t + 178028) (118098 * t + 89014) (by omega)]
  omega

lemma desc_99067 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 99067) < 131072 * t + 99067 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 99067) (393216 * t + 297202) (by omega),
    s_val (393216 * t + 297202) (196608 * t + 148601) (by omega),
    s_val (196608 * t + 148601) (589824 * t + 445804) (by omega),
    s_val (589824 * t + 445804) (294912 * t + 222902) (by omega),
    s_val (294912 * t + 222902) (147456 * t + 111451) (by omega),
    s_val (147456 * t + 111451) (442368 * t + 334354) (by omega),
    s_val (442368 * t + 334354) (221184 * t + 167177) (by omega),
    s_val (221184 * t + 167177) (663552 * t + 501532) (by omega),
    s_val (663552 * t + 501532) (331776 * t + 250766) (by omega),
    s_val (331776 * t + 250766) (165888 * t + 125383) (by omega),
    s_val (165888 * t + 125383) (497664 * t + 376150) (by omega),
    s_val (497664 * t + 376150) (248832 * t + 188075) (by omega),
    s_val (248832 * t + 188075) (746496 * t + 564226) (by omega),
    s_val (746496 * t + 564226) (373248 * t + 282113) (by omega),
    s_val (373248 * t + 282113) (1119744 * t + 846340) (by omega),
    s_val (1119744 * t + 846340) (559872 * t + 423170) (by omega),
    s_val (559872 * t + 423170) (279936 * t + 211585) (by omega),
    s_val (279936 * t + 211585) (839808 * t + 634756) (by omega),
    s_val (839808 * t + 634756) (419904 * t + 317378) (by omega),
    s_val (419904 * t + 317378) (209952 * t + 158689) (by omega),
    s_val (209952 * t + 158689) (629856 * t + 476068) (by omega),
    s_val (629856 * t + 476068) (314928 * t + 238034) (by omega),
    s_val (314928 * t + 238034) (157464 * t + 119017) (by omega),
    s_val (157464 * t + 119017) (472392 * t + 357052) (by omega),
    s_val (472392 * t + 357052) (236196 * t + 178526) (by omega),
    s_val (236196 * t + 178526) (118098 * t + 89263) (by omega)]
  omega

lemma desc_99579 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 99579) < 131072 * t + 99579 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 99579) (393216 * t + 298738) (by omega),
    s_val (393216 * t + 298738) (196608 * t + 149369) (by omega),
    s_val (196608 * t + 149369) (589824 * t + 448108) (by omega),
    s_val (589824 * t + 448108) (294912 * t + 224054) (by omega),
    s_val (294912 * t + 224054) (147456 * t + 112027) (by omega),
    s_val (147456 * t + 112027) (442368 * t + 336082) (by omega),
    s_val (442368 * t + 336082) (221184 * t + 168041) (by omega),
    s_val (221184 * t + 168041) (663552 * t + 504124) (by omega),
    s_val (663552 * t + 504124) (331776 * t + 252062) (by omega),
    s_val (331776 * t + 252062) (165888 * t + 126031) (by omega),
    s_val (165888 * t + 126031) (497664 * t + 378094) (by omega),
    s_val (497664 * t + 378094) (248832 * t + 189047) (by omega),
    s_val (248832 * t + 189047) (746496 * t + 567142) (by omega),
    s_val (746496 * t + 567142) (373248 * t + 283571) (by omega),
    s_val (373248 * t + 283571) (1119744 * t + 850714) (by omega),
    s_val (1119744 * t + 850714) (559872 * t + 425357) (by omega),
    s_val (559872 * t + 425357) (1679616 * t + 1276072) (by omega),
    s_val (1679616 * t + 1276072) (839808 * t + 638036) (by omega),
    s_val (839808 * t + 638036) (419904 * t + 319018) (by omega),
    s_val (419904 * t + 319018) (209952 * t + 159509) (by omega),
    s_val (209952 * t + 159509) (629856 * t + 478528) (by omega),
    s_val (629856 * t + 478528) (314928 * t + 239264) (by omega),
    s_val (314928 * t + 239264) (157464 * t + 119632) (by omega),
    s_val (157464 * t + 119632) (78732 * t + 59816) (by omega)]
  omega

lemma desc_99807 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 99807) < 131072 * t + 99807 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 99807) (393216 * t + 299422) (by omega),
    s_val (393216 * t + 299422) (196608 * t + 149711) (by omega),
    s_val (196608 * t + 149711) (589824 * t + 449134) (by omega),
    s_val (589824 * t + 449134) (294912 * t + 224567) (by omega),
    s_val (294912 * t + 224567) (884736 * t + 673702) (by omega),
    s_val (884736 * t + 673702) (442368 * t + 336851) (by omega),
    s_val (442368 * t + 336851) (1327104 * t + 1010554) (by omega),
    s_val (1327104 * t + 1010554) (663552 * t + 505277) (by omega),
    s_val (663552 * t + 505277) (1990656 * t + 1515832) (by omega),
    s_val (1990656 * t + 1515832) (995328 * t + 757916) (by omega),
    s_val (995328 * t + 757916) (497664 * t + 378958) (by omega),
    s_val (497664 * t + 378958) (248832 * t + 189479) (by omega),
    s_val (248832 * t + 189479) (746496 * t + 568438) (by omega),
    s_val (746496 * t + 568438) (373248 * t + 284219) (by omega),
    s_val (373248 * t + 284219) (1119744 * t + 852658) (by omega),
    s_val (1119744 * t + 852658) (559872 * t + 426329) (by omega),
    s_val (559872 * t + 426329) (1679616 * t + 1278988) (by omega),
    s_val (1679616 * t + 1278988) (839808 * t + 639494) (by omega),
    s_val (839808 * t + 639494) (419904 * t + 319747) (by omega),
    s_val (419904 * t + 319747) (1259712 * t + 959242) (by omega),
    s_val (1259712 * t + 959242) (629856 * t + 479621) (by omega),
    s_val (629856 * t + 479621) (1889568 * t + 1438864) (by omega),
    s_val (1889568 * t + 1438864) (944784 * t + 719432) (by omega),
    s_val (944784 * t + 719432) (472392 * t + 359716) (by omega),
    s_val (472392 * t + 359716) (236196 * t + 179858) (by omega),
    s_val (236196 * t + 179858) (118098 * t + 89929) (by omega)]
  omega

lemma desc_100071 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 100071) < 131072 * t + 100071 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 100071) (393216 * t + 300214) (by omega),
    s_val (393216 * t + 300214) (196608 * t + 150107) (by omega),
    s_val (196608 * t + 150107) (589824 * t + 450322) (by omega),
    s_val (589824 * t + 450322) (294912 * t + 225161) (by omega),
    s_val (294912 * t + 225161) (884736 * t + 675484) (by omega),
    s_val (884736 * t + 675484) (442368 * t + 337742) (by omega),
    s_val (442368 * t + 337742) (221184 * t + 168871) (by omega),
    s_val (221184 * t + 168871) (663552 * t + 506614) (by omega),
    s_val (663552 * t + 506614) (331776 * t + 253307) (by omega),
    s_val (331776 * t + 253307) (995328 * t + 759922) (by omega),
    s_val (995328 * t + 759922) (497664 * t + 379961) (by omega),
    s_val (497664 * t + 379961) (1492992 * t + 1139884) (by omega),
    s_val (1492992 * t + 1139884) (746496 * t + 569942) (by omega),
    s_val (746496 * t + 569942) (373248 * t + 284971) (by omega),
    s_val (373248 * t + 284971) (1119744 * t + 854914) (by omega),
    s_val (1119744 * t + 854914) (559872 * t + 427457) (by omega),
    s_val (559872 * t + 427457) (1679616 * t + 1282372) (by omega),
    s_val (1679616 * t + 1282372) (839808 * t + 641186) (by omega),
    s_val (839808 * t + 641186) (419904 * t + 320593) (by omega),
    s_val (419904 * t + 320593) (1259712 * t + 961780) (by omega),
    s_val (1259712 * t + 961780) (629856 * t + 480890) (by omega),
    s_val (629856 * t + 480890) (314928 * t + 240445) (by omega),
    s_val (314928 * t + 240445) (944784 * t + 721336) (by omega),
    s_val (944784 * t + 721336) (472392 * t + 360668) (by omega),
    s_val (472392 * t + 360668) (236196 * t + 180334) (by omega),
    s_val (236196 * t + 180334) (118098 * t + 90167) (by omega)]
  omega

lemma desc_100079 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 100079) < 131072 * t + 100079 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 100079) (393216 * t + 300238) (by omega),
    s_val (393216 * t + 300238) (196608 * t + 150119) (by omega),
    s_val (196608 * t + 150119) (589824 * t + 450358) (by omega),
    s_val (589824 * t + 450358) (294912 * t + 225179) (by omega),
    s_val (294912 * t + 225179) (884736 * t + 675538) (by omega),
    s_val (884736 * t + 675538) (442368 * t + 337769) (by omega),
    s_val (442368 * t + 337769) (1327104 * t + 1013308) (by omega),
    s_val (1327104 * t + 1013308) (663552 * t + 506654) (by omega),
    s_val (663552 * t + 506654) (331776 * t + 253327) (by omega),
    s_val (331776 * t + 253327) (995328 * t + 759982) (by omega),
    s_val (995328 * t + 759982) (497664 * t + 379991) (by omega),
    s_val (497664 * t + 379991) (1492992 * t + 1139974) (by omega),
    s_val (1492992 * t + 1139974) (746496 * t + 569987) (by omega),
    s_val (746496 * t + 569987) (2239488 * t + 1709962) (by omega),
    s_val (2239488 * t + 1709962) (1119744 * t + 854981) (by omega),
    s_val (1119744 * t + 854981) (3359232 * t + 2564944) (by omega),
    s_val (3359232 * t + 2564944) (1679616 * t + 1282472) (by omega),
    s_val (1679616 * t + 1282472) (839808 * t + 641236) (by omega),
    s_val (839808 * t + 641236) (419904 * t + 320618) (by omega),
    s_val (419904 * t + 320618) (209952 * t + 160309) (by omega),
    s_val (209952 * t + 160309) (629856 * t + 480928) (by omega),
    s_val (629856 * t + 480928) (314928 * t + 240464) (by omega),
    s_val (314928 * t + 240464) (157464 * t + 120232) (by omega),
    s_val (157464 * t + 120232) (78732 * t + 60116) (by omega)]
  omega

lemma desc_100583 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 100583) < 131072 * t + 100583 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 100583) (393216 * t + 301750) (by omega),
    s_val (393216 * t + 301750) (196608 * t + 150875) (by omega),
    s_val (196608 * t + 150875) (589824 * t + 452626) (by omega),
    s_val (589824 * t + 452626) (294912 * t + 226313) (by omega),
    s_val (294912 * t + 226313) (884736 * t + 678940) (by omega),
    s_val (884736 * t + 678940) (442368 * t + 339470) (by omega),
    s_val (442368 * t + 339470) (221184 * t + 169735) (by omega),
    s_val (221184 * t + 169735) (663552 * t + 509206) (by omega),
    s_val (663552 * t + 509206) (331776 * t + 254603) (by omega),
    s_val (331776 * t + 254603) (995328 * t + 763810) (by omega),
    s_val (995328 * t + 763810) (497664 * t + 381905) (by omega),
    s_val (497664 * t + 381905) (1492992 * t + 1145716) (by omega),
    s_val (1492992 * t + 1145716) (746496 * t + 572858) (by omega),
    s_val (746496 * t + 572858) (373248 * t + 286429) (by omega),
    s_val (373248 * t + 286429) (1119744 * t + 859288) (by omega),
    s_val (1119744 * t + 859288) (559872 * t + 429644) (by omega),
    s_val (559872 * t + 429644) (279936 * t + 214822) (by omega),
    s_val (279936 * t + 214822) (139968 * t + 107411) (by omega),
    s_val (139968 * t + 107411) (419904 * t + 322234) (by omega),
    s_val (419904 * t + 322234) (209952 * t + 161117) (by omega),
    s_val (209952 * t + 161117) (629856 * t + 483352) (by omega),
    s_val (629856 * t + 483352) (314928 * t + 241676) (by omega),
    s_val (314928 * t + 241676) (157464 * t + 120838) (by omega),
    s_val (157464 * t + 120838) (78732 * t + 60419) (by omega)]
  omega

lemma desc_100603 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 100603) < 131072 * t + 100603 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 100603) (393216 * t + 301810) (by omega),
    s_val (393216 * t + 301810) (196608 * t + 150905) (by omega),
    s_val (196608 * t + 150905) (589824 * t + 452716) (by omega),
    s_val (589824 * t + 452716) (294912 * t + 226358) (by omega),
    s_val (294912 * t + 226358) (147456 * t + 113179) (by omega),
    s_val (147456 * t + 113179) (442368 * t + 339538) (by omega),
    s_val (442368 * t + 339538) (221184 * t + 169769) (by omega),
    s_val (221184 * t + 169769) (663552 * t + 509308) (by omega),
    s_val (663552 * t + 509308) (331776 * t + 254654) (by omega),
    s_val (331776 * t + 254654) (165888 * t + 127327) (by omega),
    s_val (165888 * t + 127327) (497664 * t + 381982) (by omega),
    s_val (497664 * t + 381982) (248832 * t + 190991) (by omega),
    s_val (248832 * t + 190991) (746496 * t + 572974) (by omega),
    s_val (746496 * t + 572974) (373248 * t + 286487) (by omega),
    s_val (373248 * t + 286487) (1119744 * t + 859462) (by omega),
    s_val (1119744 * t + 859462) (559872 * t + 429731) (by omega),
    s_val (559872 * t + 429731) (1679616 * t + 1289194) (by omega),
    s_val (1679616 * t + 1289194) (839808 * t + 644597) (by omega),
    s_val (839808 * t + 644597) (2519424 * t + 1933792) (by omega),
    s_val (2519424 * t + 1933792) (1259712 * t + 966896) (by omega),
    s_val (1259712 * t + 966896) (629856 * t + 483448) (by omega),
    s_val (629856 * t + 483448) (314928 * t + 241724) (by omega),
    s_val (314928 * t + 241724) (157464 * t + 120862) (by omega),
    s_val (157464 * t + 120862) (78732 * t + 60431) (by omega)]
  omega

lemma desc_100607 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 100607) < 131072 * t + 100607 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 100607) (393216 * t + 301822) (by omega),
    s_val (393216 * t + 301822) (196608 * t + 150911) (by omega),
    s_val (196608 * t + 150911) (589824 * t + 452734) (by omega),
    s_val (589824 * t + 452734) (294912 * t + 226367) (by omega),
    s_val (294912 * t + 226367) (884736 * t + 679102) (by omega),
    s_val (884736 * t + 679102) (442368 * t + 339551) (by omega),
    s_val (442368 * t + 339551) (1327104 * t + 1018654) (by omega),
    s_val (1327104 * t + 1018654) (663552 * t + 509327) (by omega),
    s_val (663552 * t + 509327) (1990656 * t + 1527982) (by omega),
    s_val (1990656 * t + 1527982) (995328 * t + 763991) (by omega),
    s_val (995328 * t + 763991) (2985984 * t + 2291974) (by omega),
    s_val (2985984 * t + 2291974) (1492992 * t + 1145987) (by omega),
    s_val (1492992 * t + 1145987) (4478976 * t + 3437962) (by omega),
    s_val (4478976 * t + 3437962) (2239488 * t + 1718981) (by omega),
    s_val (2239488 * t + 1718981) (6718464 * t + 5156944) (by omega),
    s_val (6718464 * t + 5156944) (3359232 * t + 2578472) (by omega),
    s_val (3359232 * t + 2578472) (1679616 * t + 1289236) (by omega),
    s_val (1679616 * t + 1289236) (839808 * t + 644618) (by omega),
    s_val (839808 * t + 644618) (419904 * t + 322309) (by omega),
    s_val (419904 * t + 322309) (1259712 * t + 966928) (by omega),
    s_val (1259712 * t + 966928) (629856 * t + 483464) (by omega),
    s_val (629856 * t + 483464) (314928 * t + 241732) (by omega),
    s_val (314928 * t + 241732) (157464 * t + 120866) (by omega),
    s_val (157464 * t + 120866) (78732 * t + 60433) (by omega)]
  omega

lemma desc_100847 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 100847) < 131072 * t + 100847 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 100847) (393216 * t + 302542) (by omega),
    s_val (393216 * t + 302542) (196608 * t + 151271) (by omega),
    s_val (196608 * t + 151271) (589824 * t + 453814) (by omega),
    s_val (589824 * t + 453814) (294912 * t + 226907) (by omega),
    s_val (294912 * t + 226907) (884736 * t + 680722) (by omega),
    s_val (884736 * t + 680722) (442368 * t + 340361) (by omega),
    s_val (442368 * t + 340361) (1327104 * t + 1021084) (by omega),
    s_val (1327104 * t + 1021084) (663552 * t + 510542) (by omega),
    s_val (663552 * t + 510542) (331776 * t + 255271) (by omega),
    s_val (331776 * t + 255271) (995328 * t + 765814) (by omega),
    s_val (995328 * t + 765814) (497664 * t + 382907) (by omega),
    s_val (497664 * t + 382907) (1492992 * t + 1148722) (by omega),
    s_val (1492992 * t + 1148722) (746496 * t + 574361) (by omega),
    s_val (746496 * t + 574361) (2239488 * t + 1723084) (by omega),
    s_val (2239488 * t + 1723084) (1119744 * t + 861542) (by omega),
    s_val (1119744 * t + 861542) (559872 * t + 430771) (by omega),
    s_val (559872 * t + 430771) (1679616 * t + 1292314) (by omega),
    s_val (1679616 * t + 1292314) (839808 * t + 646157) (by omega),
    s_val (839808 * t + 646157) (2519424 * t + 1938472) (by omega),
    s_val (2519424 * t + 1938472) (1259712 * t + 969236) (by omega),
    s_val (1259712 * t + 969236) (629856 * t + 484618) (by omega),
    s_val (629856 * t + 484618) (314928 * t + 242309) (by omega),
    s_val (314928 * t + 242309) (944784 * t + 726928) (by omega),
    s_val (944784 * t + 726928) (472392 * t + 363464) (by omega),
    s_val (472392 * t + 363464) (236196 * t + 181732) (by omega),
    s_val (236196 * t + 181732) (118098 * t + 90866) (by omega)]
  omega

lemma desc_101103 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 101103) < 131072 * t + 101103 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 101103) (393216 * t + 303310) (by omega),
    s_val (393216 * t + 303310) (196608 * t + 151655) (by omega),
    s_val (196608 * t + 151655) (589824 * t + 454966) (by omega),
    s_val (589824 * t + 454966) (294912 * t + 227483) (by omega),
    s_val (294912 * t + 227483) (884736 * t + 682450) (by omega),
    s_val (884736 * t + 682450) (442368 * t + 341225) (by omega),
    s_val (442368 * t + 341225) (1327104 * t + 1023676) (by omega),
    s_val (1327104 * t + 1023676) (663552 * t + 511838) (by omega),
    s_val (663552 * t + 511838) (331776 * t + 255919) (by omega),
    s_val (331776 * t + 255919) (995328 * t + 767758) (by omega),
    s_val (995328 * t + 767758) (497664 * t + 383879) (by omega),
    s_val (497664 * t + 383879) (1492992 * t + 1151638) (by omega),
    s_val (1492992 * t + 1151638) (746496 * t + 575819) (by omega),
    s_val (746496 * t + 575819) (2239488 * t + 1727458) (by omega),
    s_val (2239488 * t + 1727458) (1119744 * t + 863729) (by omega),
    s_val (1119744 * t + 863729) (3359232 * t + 2591188) (by omega),
    s_val (3359232 * t + 2591188) (1679616 * t + 1295594) (by omega),
    s_val (1679616 * t + 1295594) (839808 * t + 647797) (by omega),
    s_val (839808 * t + 647797) (2519424 * t + 1943392) (by omega),
    s_val (2519424 * t + 1943392) (1259712 * t + 971696) (by omega),
    s_val (1259712 * t + 971696) (629856 * t + 485848) (by omega),
    s_val (629856 * t + 485848) (314928 * t + 242924) (by omega),
    s_val (314928 * t + 242924) (157464 * t + 121462) (by omega),
    s_val (157464 * t + 121462) (78732 * t + 60731) (by omega)]
  omega

lemma desc_101115 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 101115) < 131072 * t + 101115 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 101115) (393216 * t + 303346) (by omega),
    s_val (393216 * t + 303346) (196608 * t + 151673) (by omega),
    s_val (196608 * t + 151673) (589824 * t + 455020) (by omega),
    s_val (589824 * t + 455020) (294912 * t + 227510) (by omega),
    s_val (294912 * t + 227510) (147456 * t + 113755) (by omega),
    s_val (147456 * t + 113755) (442368 * t + 341266) (by omega),
    s_val (442368 * t + 341266) (221184 * t + 170633) (by omega),
    s_val (221184 * t + 170633) (663552 * t + 511900) (by omega),
    s_val (663552 * t + 511900) (331776 * t + 255950) (by omega),
    s_val (331776 * t + 255950) (165888 * t + 127975) (by omega),
    s_val (165888 * t + 127975) (497664 * t + 383926) (by omega),
    s_val (497664 * t + 383926) (248832 * t + 191963) (by omega),
    s_val (248832 * t + 191963) (746496 * t + 575890) (by omega),
    s_val (746496 * t + 575890) (373248 * t + 287945) (by omega),
    s_val (373248 * t + 287945) (1119744 * t + 863836) (by omega),
    s_val (1119744 * t + 863836) (559872 * t + 431918) (by omega),
    s_val (559872 * t + 431918) (279936 * t + 215959) (by omega),
    s_val (279936 * t + 215959) (839808 * t + 647878) (by omega),
    s_val (839808 * t + 647878) (419904 * t + 323939) (by omega),
    s_val (419904 * t + 323939) (1259712 * t + 971818) (by omega),
    s_val (1259712 * t + 971818) (629856 * t + 485909) (by omega),
    s_val (629856 * t + 485909) (1889568 * t + 1457728) (by omega),
    s_val (1889568 * t + 1457728) (944784 * t + 728864) (by omega),
    s_val (944784 * t + 728864) (472392 * t + 364432) (by omega),
    s_val (472392 * t + 364432) (236196 * t + 182216) (by omega),
    s_val (236196 * t + 182216) (118098 * t + 91108) (by omega)]
  omega

lemma desc_101119 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 101119) < 131072 * t + 101119 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 101119) (393216 * t + 303358) (by omega),
    s_val (393216 * t + 303358) (196608 * t + 151679) (by omega),
    s_val (196608 * t + 151679) (589824 * t + 455038) (by omega),
    s_val (589824 * t + 455038) (294912 * t + 227519) (by omega),
    s_val (294912 * t + 227519) (884736 * t + 682558) (by omega),
    s_val (884736 * t + 682558) (442368 * t + 341279) (by omega),
    s_val (442368 * t + 341279) (1327104 * t + 1023838) (by omega),
    s_val (1327104 * t + 1023838) (663552 * t + 511919) (by omega),
    s_val (663552 * t + 511919) (1990656 * t + 1535758) (by omega),
    s_val (1990656 * t + 1535758) (995328 * t + 767879) (by omega),
    s_val (995328 * t + 767879) (2985984 * t + 2303638) (by omega),
    s_val (2985984 * t + 2303638) (1492992 * t + 1151819) (by omega),
    s_val (1492992 * t + 1151819) (4478976 * t + 3455458) (by omega),
    s_val (4478976 * t + 3455458) (2239488 * t + 1727729) (by omega),
    s_val (2239488 * t + 1727729) (6718464 * t + 5183188) (by omega),
    s_val (6718464 * t + 5183188) (3359232 * t + 2591594) (by omega),
    s_val (3359232 * t + 2591594) (1679616 * t + 1295797) (by omega),
    s_val (1679616 * t + 1295797) (5038848 * t + 3887392) (by omega),
    s_val (5038848 * t + 3887392) (2519424 * t + 1943696) (by omega),
    s_val (2519424 * t + 1943696) (1259712 * t + 971848) (by omega),
    s_val (1259712 * t + 971848) (629856 * t + 485924) (by omega),
    s_val (629856 * t + 485924) (314928 * t + 242962) (by omega),
    s_val (314928 * t + 242962) (157464 * t + 121481) (by omega),
    s_val (157464 * t + 121481) (472392 * t + 364444) (by omega),
    s_val (472392 * t + 364444) (236196 * t + 182222) (by omega),
    s_val (236196 * t + 182222) (118098 * t + 91111) (by omega)]
  omega

lemma desc_101607 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 101607) < 131072 * t + 101607 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 101607) (393216 * t + 304822) (by omega),
    s_val (393216 * t + 304822) (196608 * t + 152411) (by omega),
    s_val (196608 * t + 152411) (589824 * t + 457234) (by omega),
    s_val (589824 * t + 457234) (294912 * t + 228617) (by omega),
    s_val (294912 * t + 228617) (884736 * t + 685852) (by omega),
    s_val (884736 * t + 685852) (442368 * t + 342926) (by omega),
    s_val (442368 * t + 342926) (221184 * t + 171463) (by omega),
    s_val (221184 * t + 171463) (663552 * t + 514390) (by omega),
    s_val (663552 * t + 514390) (331776 * t + 257195) (by omega),
    s_val (331776 * t + 257195) (995328 * t + 771586) (by omega),
    s_val (995328 * t + 771586) (497664 * t + 385793) (by omega),
    s_val (497664 * t + 385793) (1492992 * t + 1157380) (by omega),
    s_val (1492992 * t + 1157380) (746496 * t + 578690) (by omega),
    s_val (746496 * t + 578690) (373248 * t + 289345) (by omega),
    s_val (373248 * t + 289345) (1119744 * t + 868036) (by omega),
    s_val (1119744 * t + 868036) (559872 * t + 434018) (by omega),
    s_val (559872 * t + 434018) (279936 * t + 217009) (by omega),
    s_val (279936 * t + 217009) (839808 * t + 651028) (by omega),
    s_val (839808 * t + 651028) (419904 * t + 325514) (by omega),
    s_val (419904 * t + 325514) (209952 * t + 162757) (by omega),
    s_val (209952 * t + 162757) (629856 * t + 488272) (by omega),
    s_val (629856 * t + 488272) (314928 * t + 244136) (by omega),
    s_val (314928 * t + 244136) (157464 * t + 122068) (by omega),
    s_val (157464 * t + 122068) (78732 * t + 61034) (by omega)]
  omega

lemma desc_115167 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 115167) < 131072 * t + 115167 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 115167) (393216 * t + 345502) (by omega),
    s_val (393216 * t + 345502) (196608 * t + 172751) (by omega),
    s_val (196608 * t + 172751) (589824 * t + 518254) (by omega),
    s_val (589824 * t + 518254) (294912 * t + 259127) (by omega),
    s_val (294912 * t + 259127) (884736 * t + 777382) (by omega),
    s_val (884736 * t + 777382) (442368 * t + 388691) (by omega),
    s_val (442368 * t + 388691) (1327104 * t + 1166074) (by omega),
    s_val (1327104 * t + 1166074) (663552 * t + 583037) (by omega),
    s_val (663552 * t + 583037) (1990656 * t + 1749112) (by omega),
    s_val (1990656 * t + 1749112) (995328 * t + 874556) (by omega),
    s_val (995328 * t + 874556) (497664 * t + 437278) (by omega),
    s_val (497664 * t + 437278) (248832 * t + 218639) (by omega),
    s_val (248832 * t + 218639) (746496 * t + 655918) (by omega),
    s_val (746496 * t + 655918) (373248 * t + 327959) (by omega),
    s_val (373248 * t + 327959) (1119744 * t + 983878) (by omega),
    s_val (1119744 * t + 983878) (559872 * t + 491939) (by omega),
    s_val (559872 * t + 491939) (1679616 * t + 1475818) (by omega),
    s_val (1679616 * t + 1475818) (839808 * t + 737909) (by omega),
    s_val (839808 * t + 737909) (2519424 * t + 2213728) (by omega),
    s_val (2519424 * t + 2213728) (1259712 * t + 1106864) (by omega),
    s_val (1259712 * t + 1106864) (629856 * t + 553432) (by omega),
    s_val (629856 * t + 553432) (314928 * t + 276716) (by omega),
    s_val (314928 * t + 276716) (157464 * t + 138358) (by omega),
    s_val (157464 * t + 138358) (78732 * t + 69179) (by omega)]
  omega

lemma desc_115175 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 115175) < 131072 * t + 115175 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 115175) (393216 * t + 345526) (by omega),
    s_val (393216 * t + 345526) (196608 * t + 172763) (by omega),
    s_val (196608 * t + 172763) (589824 * t + 518290) (by omega),
    s_val (589824 * t + 518290) (294912 * t + 259145) (by omega),
    s_val (294912 * t + 259145) (884736 * t + 777436) (by omega),
    s_val (884736 * t + 777436) (442368 * t + 388718) (by omega),
    s_val (442368 * t + 388718) (221184 * t + 194359) (by omega),
    s_val (221184 * t + 194359) (663552 * t + 583078) (by omega),
    s_val (663552 * t + 583078) (331776 * t + 291539) (by omega),
    s_val (331776 * t + 291539) (995328 * t + 874618) (by omega),
    s_val (995328 * t + 874618) (497664 * t + 437309) (by omega),
    s_val (497664 * t + 437309) (1492992 * t + 1311928) (by omega),
    s_val (1492992 * t + 1311928) (746496 * t + 655964) (by omega),
    s_val (746496 * t + 655964) (373248 * t + 327982) (by omega),
    s_val (373248 * t + 327982) (186624 * t + 163991) (by omega),
    s_val (186624 * t + 163991) (559872 * t + 491974) (by omega),
    s_val (559872 * t + 491974) (279936 * t + 245987) (by omega),
    s_val (279936 * t + 245987) (839808 * t + 737962) (by omega),
    s_val (839808 * t + 737962) (419904 * t + 368981) (by omega),
    s_val (419904 * t + 368981) (1259712 * t + 1106944) (by omega),
    s_val (1259712 * t + 1106944) (629856 * t + 553472) (by omega),
    s_val (629856 * t + 553472) (314928 * t + 276736) (by omega),
    s_val (314928 * t + 276736) (157464 * t + 138368) (by omega),
    s_val (157464 * t + 138368) (78732 * t + 69184) (by omega)]
  omega

lemma desc_115451 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 115451) < 131072 * t + 115451 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 115451) (393216 * t + 346354) (by omega),
    s_val (393216 * t + 346354) (196608 * t + 173177) (by omega),
    s_val (196608 * t + 173177) (589824 * t + 519532) (by omega),
    s_val (589824 * t + 519532) (294912 * t + 259766) (by omega),
    s_val (294912 * t + 259766) (147456 * t + 129883) (by omega),
    s_val (147456 * t + 129883) (442368 * t + 389650) (by omega),
    s_val (442368 * t + 389650) (221184 * t + 194825) (by omega),
    s_val (221184 * t + 194825) (663552 * t + 584476) (by omega),
    s_val (663552 * t + 584476) (331776 * t + 292238) (by omega),
    s_val (331776 * t + 292238) (165888 * t + 146119) (by omega),
    s_val (165888 * t + 146119) (497664 * t + 438358) (by omega),
    s_val (497664 * t + 438358) (248832 * t + 219179) (by omega),
    s_val (248832 * t + 219179) (746496 * t + 657538) (by omega),
    s_val (746496 * t + 657538) (373248 * t + 328769) (by omega),
    s_val (373248 * t + 328769) (1119744 * t + 986308) (by omega),
    s_val (1119744 * t + 986308) (559872 * t + 493154) (by omega),
    s_val (559872 * t + 493154) (279936 * t + 246577) (by omega),
    s_val (279936 * t + 246577) (839808 * t + 739732) (by omega),
    s_val (839808 * t + 739732) (419904 * t + 369866) (by omega),
    s_val (419904 * t + 369866) (209952 * t + 184933) (by omega),
    s_val (209952 * t + 184933) (629856 * t + 554800) (by omega),
    s_val (629856 * t + 554800) (314928 * t + 277400) (by omega),
    s_val (314928 * t + 277400) (157464 * t + 138700) (by omega),
    s_val (157464 * t + 138700) (78732 * t + 69350) (by omega)]
  omega

lemma desc_115679 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 115679) < 131072 * t + 115679 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 115679) (393216 * t + 347038) (by omega),
    s_val (393216 * t + 347038) (196608 * t + 173519) (by omega),
    s_val (196608 * t + 173519) (589824 * t + 520558) (by omega),
    s_val (589824 * t + 520558) (294912 * t + 260279) (by omega),
    s_val (294912 * t + 260279) (884736 * t + 780838) (by omega),
    s_val (884736 * t + 780838) (442368 * t + 390419) (by omega),
    s_val (442368 * t + 390419) (1327104 * t + 1171258) (by omega),
    s_val (1327104 * t + 1171258) (663552 * t + 585629) (by omega),
    s_val (663552 * t + 585629) (1990656 * t + 1756888) (by omega),
    s_val (1990656 * t + 1756888) (995328 * t + 878444) (by omega),
    s_val (995328 * t + 878444) (497664 * t + 439222) (by omega),
    s_val (497664 * t + 439222) (248832 * t + 219611) (by omega),
    s_val (248832 * t + 219611) (746496 * t + 658834) (by omega),
    s_val (746496 * t + 658834) (373248 * t + 329417) (by omega),
    s_val (373248 * t + 329417) (1119744 * t + 988252) (by omega),
    s_val (1119744 * t + 988252) (559872 * t + 494126) (by omega),
    s_val (559872 * t + 494126) (279936 * t + 247063) (by omega),
    s_val (279936 * t + 247063) (839808 * t + 741190) (by omega),
    s_val (839808 * t + 741190) (419904 * t + 370595) (by omega),
    s_val (419904 * t + 370595) (1259712 * t + 1111786) (by omega),
    s_val (1259712 * t + 1111786) (629856 * t + 555893) (by omega),
    s_val (629856 * t + 555893) (1889568 * t + 1667680) (by omega),
    s_val (1889568 * t + 1667680) (944784 * t + 833840) (by omega),
    s_val (944784 * t + 833840) (472392 * t + 416920) (by omega),
    s_val (472392 * t + 416920) (236196 * t + 208460) (by omega),
    s_val (236196 * t + 208460) (118098 * t + 104230) (by omega)]
  omega

lemma desc_115943 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 115943) < 131072 * t + 115943 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 115943) (393216 * t + 347830) (by omega),
    s_val (393216 * t + 347830) (196608 * t + 173915) (by omega),
    s_val (196608 * t + 173915) (589824 * t + 521746) (by omega),
    s_val (589824 * t + 521746) (294912 * t + 260873) (by omega),
    s_val (294912 * t + 260873) (884736 * t + 782620) (by omega),
    s_val (884736 * t + 782620) (442368 * t + 391310) (by omega),
    s_val (442368 * t + 391310) (221184 * t + 195655) (by omega),
    s_val (221184 * t + 195655) (663552 * t + 586966) (by omega),
    s_val (663552 * t + 586966) (331776 * t + 293483) (by omega),
    s_val (331776 * t + 293483) (995328 * t + 880450) (by omega),
    s_val (995328 * t + 880450) (497664 * t + 440225) (by omega),
    s_val (497664 * t + 440225) (1492992 * t + 1320676) (by omega),
    s_val (1492992 * t + 1320676) (746496 * t + 660338) (by omega),
    s_val (746496 * t + 660338) (373248 * t + 330169) (by omega),
    s_val (373248 * t + 330169) (1119744 * t + 990508) (by omega),
    s_val (1119744 * t + 990508) (559872 * t + 495254) (by omega),
    s_val (559872 * t + 495254) (279936 * t + 247627) (by omega),
    s_val (279936 * t + 247627) (839808 * t + 742882) (by omega),
    s_val (839808 * t + 742882) (419904 * t + 371441) (by omega),
    s_val (419904 * t + 371441) (1259712 * t + 1114324) (by omega),
    s_val (1259712 * t + 1114324) (629856 * t + 557162) (by omega),
    s_val (629856 * t + 557162) (314928 * t + 278581) (by omega),
    s_val (314928 * t + 278581) (944784 * t + 835744) (by omega),
    s_val (944784 * t + 835744) (472392 * t + 417872) (by omega),
    s_val (472392 * t + 417872) (236196 * t + 208936) (by omega),
    s_val (236196 * t + 208936) (118098 * t + 104468) (by omega)]
  omega

lemma desc_116199 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 116199) < 131072 * t + 116199 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 116199) (393216 * t + 348598) (by omega),
    s_val (393216 * t + 348598) (196608 * t + 174299) (by omega),
    s_val (196608 * t + 174299) (589824 * t + 522898) (by omega),
    s_val (589824 * t + 522898) (294912 * t + 261449) (by omega),
    s_val (294912 * t + 261449) (884736 * t + 784348) (by omega),
    s_val (884736 * t + 784348) (442368 * t + 392174) (by omega),
    s_val (442368 * t + 392174) (221184 * t + 196087) (by omega),
    s_val (221184 * t + 196087) (663552 * t + 588262) (by omega),
    s_val (663552 * t + 588262) (331776 * t + 294131) (by omega),
    s_val (331776 * t + 294131) (995328 * t + 882394) (by omega),
    s_val (995328 * t + 882394) (497664 * t + 441197) (by omega),
    s_val (497664 * t + 441197) (1492992 * t + 1323592) (by omega),
    s_val (1492992 * t + 1323592) (746496 * t + 661796) (by omega),
    s_val (746496 * t + 661796) (373248 * t + 330898) (by omega),
    s_val (373248 * t + 330898) (186624 * t + 165449) (by omega),
    s_val (186624 * t + 165449) (559872 * t + 496348) (by omega),
    s_val (559872 * t + 496348) (279936 * t + 248174) (by omega),
    s_val (279936 * t + 248174) (139968 * t + 124087) (by omega),
    s_val (139968 * t + 124087) (419904 * t + 372262) (by omega),
    s_val (419904 * t + 372262) (209952 * t + 186131) (by omega),
    s_val (209952 * t + 186131) (629856 * t + 558394) (by omega),
    s_val (629856 * t + 558394) (314928 * t + 279197) (by omega),
    s_val (314928 * t + 279197) (944784 * t + 837592) (by omega),
    s_val (944784 * t + 837592) (472392 * t + 418796) (by omega),
    s_val (472392 * t + 418796) (236196 * t + 209398) (by omega),
    s_val (236196 * t + 209398) (118098 * t + 104699) (by omega)]
  omega

lemma desc_116967 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 116967) < 131072 * t + 116967 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 116967) (393216 * t + 350902) (by omega),
    s_val (393216 * t + 350902) (196608 * t + 175451) (by omega),
    s_val (196608 * t + 175451) (589824 * t + 526354) (by omega),
    s_val (589824 * t + 526354) (294912 * t + 263177) (by omega),
    s_val (294912 * t + 263177) (884736 * t + 789532) (by omega),
    s_val (884736 * t + 789532) (442368 * t + 394766) (by omega),
    s_val (442368 * t + 394766) (221184 * t + 197383) (by omega),
    s_val (221184 * t + 197383) (663552 * t + 592150) (by omega),
    s_val (663552 * t + 592150) (331776 * t + 296075) (by omega),
    s_val (331776 * t + 296075) (995328 * t + 888226) (by omega),
    s_val (995328 * t + 888226) (497664 * t + 444113) (by omega),
    s_val (497664 * t + 444113) (1492992 * t + 1332340) (by omega),
    s_val (1492992 * t + 1332340) (746496 * t + 666170) (by omega),
    s_val (746496 * t + 666170) (373248 * t + 333085) (by omega),
    s_val (373248 * t + 333085) (1119744 * t + 999256) (by omega),
    s_val (1119744 * t + 999256) (559872 * t + 499628) (by omega),
    s_val (559872 * t + 499628) (279936 * t + 249814) (by omega),
    s_val (279936 * t + 249814) (139968 * t + 124907) (by omega),
    s_val (139968 * t + 124907) (419904 * t + 374722) (by omega),
    s_val (419904 * t + 374722) (209952 * t + 187361) (by omega),
    s_val (209952 * t + 187361) (629856 * t + 562084) (by omega),
    s_val (629856 * t + 562084) (314928 * t + 281042) (by omega),
    s_val (314928 * t + 281042) (157464 * t + 140521) (by omega),
    s_val (157464 * t + 140521) (472392 * t + 421564) (by omega),
    s_val (472392 * t + 421564) (236196 * t + 210782) (by omega),
    s_val (236196 * t + 210782) (118098 * t + 105391) (by omega)]
  omega

lemma desc_116987 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 116987) < 131072 * t + 116987 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 116987) (393216 * t + 350962) (by omega),
    s_val (393216 * t + 350962) (196608 * t + 175481) (by omega),
    s_val (196608 * t + 175481) (589824 * t + 526444) (by omega),
    s_val (589824 * t + 526444) (294912 * t + 263222) (by omega),
    s_val (294912 * t + 263222) (147456 * t + 131611) (by omega),
    s_val (147456 * t + 131611) (442368 * t + 394834) (by omega),
    s_val (442368 * t + 394834) (221184 * t + 197417) (by omega),
    s_val (221184 * t + 197417) (663552 * t + 592252) (by omega),
    s_val (663552 * t + 592252) (331776 * t + 296126) (by omega),
    s_val (331776 * t + 296126) (165888 * t + 148063) (by omega),
    s_val (165888 * t + 148063) (497664 * t + 444190) (by omega),
    s_val (497664 * t + 444190) (248832 * t + 222095) (by omega),
    s_val (248832 * t + 222095) (746496 * t + 666286) (by omega),
    s_val (746496 * t + 666286) (373248 * t + 333143) (by omega),
    s_val (373248 * t + 333143) (1119744 * t + 999430) (by omega),
    s_val (1119744 * t + 999430) (559872 * t + 499715) (by omega),
    s_val (559872 * t + 499715) (1679616 * t + 1499146) (by omega),
    s_val (1679616 * t + 1499146) (839808 * t + 749573) (by omega),
    s_val (839808 * t + 749573) (2519424 * t + 2248720) (by omega),
    s_val (2519424 * t + 2248720) (1259712 * t + 1124360) (by omega),
    s_val (1259712 * t + 1124360) (629856 * t + 562180) (by omega),
    s_val (629856 * t + 562180) (314928 * t + 281090) (by omega),
    s_val (314928 * t + 281090) (157464 * t + 140545) (by omega),
    s_val (157464 * t + 140545) (472392 * t + 421636) (by omega),
    s_val (472392 * t + 421636) (236196 * t + 210818) (by omega),
    s_val (236196 * t + 210818) (118098 * t + 105409) (by omega)]
  omega

lemma desc_116991 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 116991) < 131072 * t + 116991 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 116991) (393216 * t + 350974) (by omega),
    s_val (393216 * t + 350974) (196608 * t + 175487) (by omega),
    s_val (196608 * t + 175487) (589824 * t + 526462) (by omega),
    s_val (589824 * t + 526462) (294912 * t + 263231) (by omega),
    s_val (294912 * t + 263231) (884736 * t + 789694) (by omega),
    s_val (884736 * t + 789694) (442368 * t + 394847) (by omega),
    s_val (442368 * t + 394847) (1327104 * t + 1184542) (by omega),
    s_val (1327104 * t + 1184542) (663552 * t + 592271) (by omega),
    s_val (663552 * t + 592271) (1990656 * t + 1776814) (by omega),
    s_val (1990656 * t + 1776814) (995328 * t + 888407) (by omega),
    s_val (995328 * t + 888407) (2985984 * t + 2665222) (by omega),
    s_val (2985984 * t + 2665222) (1492992 * t + 1332611) (by omega),
    s_val (1492992 * t + 1332611) (4478976 * t + 3997834) (by omega),
    s_val (4478976 * t + 3997834) (2239488 * t + 1998917) (by omega),
    s_val (2239488 * t + 1998917) (6718464 * t + 5996752) (by omega),
    s_val (6718464 * t + 5996752) (3359232 * t + 2998376) (by omega),
    s_val (3359232 * t + 2998376) (1679616 * t + 1499188) (by omega),
    s_val (1679616 * t + 1499188) (839808 * t + 749594) (by omega),
    s_val (839808 * t + 749594) (419904 * t + 374797) (by omega),
    s_val (419904 * t + 374797) (1259712 * t + 1124392) (by omega),
    s_val (1259712 * t + 1124392) (629856 * t + 562196) (by omega),
    s_val (629856 * t + 562196) (314928 * t + 281098) (by omega),
    s_val (314928 * t + 281098) (157464 * t + 140549) (by omega),
    s_val (157464 * t + 140549) (472392 * t + 421648) (by omega),
    s_val (472392 * t + 421648) (236196 * t + 210824) (by omega),
    s_val (236196 * t + 210824) (118098 * t + 105412) (by omega)]
  omega

lemma desc_117487 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 117487) < 131072 * t + 117487 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 117487) (393216 * t + 352462) (by omega),
    s_val (393216 * t + 352462) (196608 * t + 176231) (by omega),
    s_val (196608 * t + 176231) (589824 * t + 528694) (by omega),
    s_val (589824 * t + 528694) (294912 * t + 264347) (by omega),
    s_val (294912 * t + 264347) (884736 * t + 793042) (by omega),
    s_val (884736 * t + 793042) (442368 * t + 396521) (by omega),
    s_val (442368 * t + 396521) (1327104 * t + 1189564) (by omega),
    s_val (1327104 * t + 1189564) (663552 * t + 594782) (by omega),
    s_val (663552 * t + 594782) (331776 * t + 297391) (by omega),
    s_val (331776 * t + 297391) (995328 * t + 892174) (by omega),
    s_val (995328 * t + 892174) (497664 * t + 446087) (by omega),
    s_val (497664 * t + 446087) (1492992 * t + 1338262) (by omega),
    s_val (1492992 * t + 1338262) (746496 * t + 669131) (by omega),
    s_val (746496 * t + 669131) (2239488 * t + 2007394) (by omega),
    s_val (2239488 * t + 2007394) (1119744 * t + 1003697) (by omega),
    s_val (1119744 * t + 1003697) (3359232 * t + 3011092) (by omega),
    s_val (3359232 * t + 3011092) (1679616 * t + 1505546) (by omega),
    s_val (1679616 * t + 1505546) (839808 * t + 752773) (by omega),
    s_val (839808 * t + 752773) (2519424 * t + 2258320) (by omega),
    s_val (2519424 * t + 2258320) (1259712 * t + 1129160) (by omega),
    s_val (1259712 * t + 1129160) (629856 * t + 564580) (by omega),
    s_val (629856 * t + 564580) (314928 * t + 282290) (by omega),
    s_val (314928 * t + 282290) (157464 * t + 141145) (by omega),
    s_val (157464 * t + 141145) (472392 * t + 423436) (by omega),
    s_val (472392 * t + 423436) (236196 * t + 211718) (by omega),
    s_val (236196 * t + 211718) (118098 * t + 105859) (by omega)]
  omega

lemma desc_117503 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 117503) < 131072 * t + 117503 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 117503) (393216 * t + 352510) (by omega),
    s_val (393216 * t + 352510) (196608 * t + 176255) (by omega),
    s_val (196608 * t + 176255) (589824 * t + 528766) (by omega),
    s_val (589824 * t + 528766) (294912 * t + 264383) (by omega),
    s_val (294912 * t + 264383) (884736 * t + 793150) (by omega),
    s_val (884736 * t + 793150) (442368 * t + 396575) (by omega),
    s_val (442368 * t + 396575) (1327104 * t + 1189726) (by omega),
    s_val (1327104 * t + 1189726) (663552 * t + 594863) (by omega),
    s_val (663552 * t + 594863) (1990656 * t + 1784590) (by omega),
    s_val (1990656 * t + 1784590) (995328 * t + 892295) (by omega),
    s_val (995328 * t + 892295) (2985984 * t + 2676886) (by omega),
    s_val (2985984 * t + 2676886) (1492992 * t + 1338443) (by omega),
    s_val (1492992 * t + 1338443) (4478976 * t + 4015330) (by omega),
    s_val (4478976 * t + 4015330) (2239488 * t + 2007665) (by omega),
    s_val (2239488 * t + 2007665) (6718464 * t + 6022996) (by omega),
    s_val (6718464 * t + 6022996) (3359232 * t + 3011498) (by omega),
    s_val (3359232 * t + 3011498) (1679616 * t + 1505749) (by omega),
    s_val (1679616 * t + 1505749) (5038848 * t + 4517248) (by omega),
    s_val (5038848 * t + 4517248) (2519424 * t + 2258624) (by omega),
    s_val (2519424 * t + 2258624) (1259712 * t + 1129312) (by omega),
    s_val (1259712 * t + 1129312) (629856 * t + 564656) (by omega),
    s_val (629856 * t + 564656) (314928 * t + 282328) (by omega),
    s_val (314928 * t + 282328) (157464 * t + 141164) (by omega),
    s_val (157464 * t + 141164) (78732 * t + 70582) (by omega)]
  omega

lemma desc_118271 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 118271) < 131072 * t + 118271 := by
  refine ⟨26, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 118271) (393216 * t + 354814) (by omega),
    s_val (393216 * t + 354814) (196608 * t + 177407) (by omega),
    s_val (196608 * t + 177407) (589824 * t + 532222) (by omega),
    s_val (589824 * t + 532222) (294912 * t + 266111) (by omega),
    s_val (294912 * t + 266111) (884736 * t + 798334) (by omega),
    s_val (884736 * t + 798334) (442368 * t + 399167) (by omega),
    s_val (442368 * t + 399167) (1327104 * t + 1197502) (by omega),
    s_val (1327104 * t + 1197502) (663552 * t + 598751) (by omega),
    s_val (663552 * t + 598751) (1990656 * t + 1796254) (by omega),
    s_val (1990656 * t + 1796254) (995328 * t + 898127) (by omega),
    s_val (995328 * t + 898127) (2985984 * t + 2694382) (by omega),
    s_val (2985984 * t + 2694382) (1492992 * t + 1347191) (by omega),
    s_val (1492992 * t + 1347191) (4478976 * t + 4041574) (by omega),
    s_val (4478976 * t + 4041574) (2239488 * t + 2020787) (by omega),
    s_val (2239488 * t + 2020787) (6718464 * t + 6062362) (by omega),
    s_val (6718464 * t + 6062362) (3359232 * t + 3031181) (by omega),
    s_val (3359232 * t + 3031181) (10077696 * t + 9093544) (by omega),
    s_val (10077696 * t + 9093544) (5038848 * t + 4546772) (by omega),
    s_val (5038848 * t + 4546772) (2519424 * t + 2273386) (by omega),
    s_val (2519424 * t + 2273386) (1259712 * t + 1136693) (by omega),
    s_val (1259712 * t + 1136693) (3779136 * t + 3410080) (by omega),
    s_val (3779136 * t + 3410080) (1889568 * t + 1705040) (by omega),
    s_val (1889568 * t + 1705040) (944784 * t + 852520) (by omega),
    s_val (944784 * t + 852520) (472392 * t + 426260) (by omega),
    s_val (472392 * t + 426260) (236196 * t + 213130) (by omega),
    s_val (236196 * t + 213130) (118098 * t + 106565) (by omega)]
  omega

lemma desc_118503 (t : ℕ) : ∃ k : ℕ, collatz^[k] (131072 * t + 118503) < 131072 * t + 118503 := by
  refine ⟨24, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (131072 * t + 118503) (393216 * t + 355510) (by omega),
    s_val (393216 * t + 355510) (196608 * t + 177755) (by omega),
    s_val (196608 * t + 177755) (589824 * t + 533266) (by omega),
    s_val (589824 * t + 533266) (294912 * t + 266633) (by omega),
    s_val (294912 * t + 266633) (884736 * t + 799900) (by omega),
    s_val (884736 * t + 799900) (442368 * t + 399950) (by omega),
    s_val (442368 * t + 399950) (221184 * t + 199975) (by omega),
    s_val (221184 * t + 199975) (663552 * t + 599926) (by omega),
    s_val (663552 * t + 599926) (331776 * t + 299963) (by omega),
    s_val (331776 * t + 299963) (995328 * t + 899890) (by omega),
    s_val (995328 * t + 899890) (497664 * t + 449945) (by omega),
    s_val (497664 * t + 449945) (1492992 * t + 1349836) (by omega),
    s_val (1492992 * t + 1349836) (746496 * t + 674918) (by omega),
    s_val (746496 * t + 674918) (373248 * t + 337459) (by omega),
    s_val (373248 * t + 337459) (1119744 * t + 1012378) (by omega),
    s_val (1119744 * t + 1012378) (559872 * t + 506189) (by omega),
    s_val (559872 * t + 506189) (1679616 * t + 1518568) (by omega),
    s_val (1679616 * t + 1518568) (839808 * t + 759284) (by omega),
    s_val (839808 * t + 759284) (419904 * t + 379642) (by omega),
    s_val (419904 * t + 379642) (209952 * t + 189821) (by omega),
    s_val (209952 * t + 189821) (629856 * t + 569464) (by omega),
    s_val (629856 * t + 569464) (314928 * t + 284732) (by omega),
    s_val (314928 * t + 284732) (157464 * t + 142366) (by omega),
    s_val (157464 * t + 142366) (78732 * t + 71183) (by omega)]
  omega

lemma part_239 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 239)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 239 ∨ r = 16623 ∨ r = 33007 ∨ r = 49391 ∨ r = 65775 ∨ r = 82159 ∨ r = 98543 ∨ r = 114927 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 239) % 131072 = 239 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 16623) % 131072 = 16623 by omega]; decide)
  · exact desc_33007 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 49391) % 131072 = 49391 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 65775) % 131072 = 65775 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 82159) % 131072 = 82159 by omega]; decide)
  · exact desc_98543 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 114927) % 131072 = 114927 by omega]; decide)

lemma part_251 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 251)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 251 ∨ r = 16635 ∨ r = 33019 ∨ r = 49403 ∨ r = 65787 ∨ r = 82171 ∨ r = 98555 ∨ r = 114939 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 251) % 131072 = 251 by omega]; decide)
  · exact desc_16635 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 33019) % 131072 = 33019 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 49403) % 131072 = 49403 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 65787) % 131072 = 65787 by omega]; decide)
  · exact desc_82171 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 98555) % 131072 = 98555 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 114939) % 131072 = 114939 by omega]; decide)

lemma part_479 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 479)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 479 ∨ r = 16863 ∨ r = 33247 ∨ r = 49631 ∨ r = 66015 ∨ r = 82399 ∨ r = 98783 ∨ r = 115167 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_479 t
  · exact desc_16863 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 33247) % 131072 = 33247 by omega]; decide)
  · exact desc_49631 t
  · exact desc_66015 t
  · exact desc_82399 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 98783) % 131072 = 98783 by omega]; decide)
  · exact desc_115167 t

lemma part_487 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 487)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 487 ∨ r = 16871 ∨ r = 33255 ∨ r = 49639 ∨ r = 66023 ∨ r = 82407 ∨ r = 98791 ∨ r = 115175 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 487) % 131072 = 487 by omega]; decide)
  · exact desc_16871 t
  · exact desc_33255 t
  · exact desc_49639 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 66023) % 131072 = 66023 by omega]; decide)
  · exact desc_82407 t
  · exact desc_98791 t
  · exact desc_115175 t

lemma part_495 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 495)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 495 ∨ r = 16879 ∨ r = 33263 ∨ r = 49647 ∨ r = 66031 ∨ r = 82415 ∨ r = 98799 ∨ r = 115183 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 495) % 131072 = 495 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 16879) % 131072 = 16879 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 33263) % 131072 = 33263 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 49647) % 131072 = 49647 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 66031) % 131072 = 66031 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 82415) % 131072 = 82415 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 98799) % 131072 = 98799 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 115183) % 131072 = 115183 by omega]; decide)

lemma part_511 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 511)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 511 ∨ r = 16895 ∨ r = 33279 ∨ r = 49663 ∨ r = 66047 ∨ r = 82431 ∨ r = 98815 ∨ r = 115199 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 511) % 131072 = 511 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 16895) % 131072 = 16895 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 33279) % 131072 = 33279 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 49663) % 131072 = 49663 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 66047) % 131072 = 66047 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 82431) % 131072 = 82431 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 98815) % 131072 = 98815 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 115199) % 131072 = 115199 by omega]; decide)

lemma part_743 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 743)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 743 ∨ r = 17127 ∨ r = 33511 ∨ r = 49895 ∨ r = 66279 ∨ r = 82663 ∨ r = 99047 ∨ r = 115431 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 743) % 131072 = 743 by omega]; decide)
  · exact desc_17127 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 33511) % 131072 = 33511 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 49895) % 131072 = 49895 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 66279) % 131072 = 66279 by omega]; decide)
  · exact desc_82663 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 99047) % 131072 = 99047 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 115431) % 131072 = 115431 by omega]; decide)

lemma part_751 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 751)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 751 ∨ r = 17135 ∨ r = 33519 ∨ r = 49903 ∨ r = 66287 ∨ r = 82671 ∨ r = 99055 ∨ r = 115439 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 751) % 131072 = 751 by omega]; decide)
  · exact desc_17135 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 33519) % 131072 = 33519 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 49903) % 131072 = 49903 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 66287) % 131072 = 66287 by omega]; decide)
  · exact desc_82671 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 99055) % 131072 = 99055 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 115439) % 131072 = 115439 by omega]; decide)

lemma part_763 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 763)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 763 ∨ r = 17147 ∨ r = 33531 ∨ r = 49915 ∨ r = 66299 ∨ r = 82683 ∨ r = 99067 ∨ r = 115451 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 763) % 131072 = 763 by omega]; decide)
  · exact desc_17147 t
  · exact desc_33531 t
  · exact desc_49915 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 66299) % 131072 = 66299 by omega]; decide)
  · exact desc_82683 t
  · exact desc_99067 t
  · exact desc_115451 t

lemma part_767 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 767)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 767 ∨ r = 17151 ∨ r = 33535 ∨ r = 49919 ∨ r = 66303 ∨ r = 82687 ∨ r = 99071 ∨ r = 115455 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_767 t
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 17151) % 131072 = 17151 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 33535) % 131072 = 33535 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 49919) % 131072 = 49919 by omega]; decide)
  · exact desc_66303 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 82687) % 131072 = 82687 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 99071) % 131072 = 99071 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 115455) % 131072 = 115455 by omega]; decide)

lemma part_991 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 991)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 991 ∨ r = 17375 ∨ r = 33759 ∨ r = 50143 ∨ r = 66527 ∨ r = 82911 ∨ r = 99295 ∨ r = 115679 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 991) % 131072 = 991 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 17375) % 131072 = 17375 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 33759) % 131072 = 33759 by omega]; decide)
  · exact desc_50143 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 66527) % 131072 = 66527 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 82911) % 131072 = 82911 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 99295) % 131072 = 99295 by omega]; decide)
  · exact desc_115679 t

lemma part_1007 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 1007)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 1007 ∨ r = 17391 ∨ r = 33775 ∨ r = 50159 ∨ r = 66543 ∨ r = 82927 ∨ r = 99311 ∨ r = 115695 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 1007) % 131072 = 1007 by omega]; decide)
  · exact desc_17391 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 33775) % 131072 = 33775 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 50159) % 131072 = 50159 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 66543) % 131072 = 66543 by omega]; decide)
  · exact desc_82927 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 99311) % 131072 = 99311 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 115695) % 131072 = 115695 by omega]; decide)

lemma part_1023 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 1023)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 1023 ∨ r = 17407 ∨ r = 33791 ∨ r = 50175 ∨ r = 66559 ∨ r = 82943 ∨ r = 99327 ∨ r = 115711 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 1023) % 131072 = 1023 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 17407) % 131072 = 17407 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 33791) % 131072 = 33791 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 50175) % 131072 = 50175 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 66559) % 131072 = 66559 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 82943) % 131072 = 82943 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 99327) % 131072 = 99327 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 115711) % 131072 = 115711 by omega]; decide)

lemma part_1255 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 1255)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 1255 ∨ r = 17639 ∨ r = 34023 ∨ r = 50407 ∨ r = 66791 ∨ r = 83175 ∨ r = 99559 ∨ r = 115943 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 1255) % 131072 = 1255 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 17639) % 131072 = 17639 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 34023) % 131072 = 34023 by omega]; decide)
  · exact desc_50407 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 66791) % 131072 = 66791 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 83175) % 131072 = 83175 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 99559) % 131072 = 99559 by omega]; decide)
  · exact desc_115943 t

lemma part_1263 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 1263)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 1263 ∨ r = 17647 ∨ r = 34031 ∨ r = 50415 ∨ r = 66799 ∨ r = 83183 ∨ r = 99567 ∨ r = 115951 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 1263) % 131072 = 1263 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 17647) % 131072 = 17647 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 34031) % 131072 = 34031 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 50415) % 131072 = 50415 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 66799) % 131072 = 66799 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 83183) % 131072 = 83183 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 99567) % 131072 = 99567 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 115951) % 131072 = 115951 by omega]; decide)

lemma part_1275 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 1275)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 1275 ∨ r = 17659 ∨ r = 34043 ∨ r = 50427 ∨ r = 66811 ∨ r = 83195 ∨ r = 99579 ∨ r = 115963 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_1275 t
  · exact desc_17659 t
  · exact desc_34043 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 50427) % 131072 = 50427 by omega]; decide)
  · exact desc_66811 t
  · exact desc_83195 t
  · exact desc_99579 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 115963) % 131072 = 115963 by omega]; decide)

lemma part_1279 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 1279)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 1279 ∨ r = 17663 ∨ r = 34047 ∨ r = 50431 ∨ r = 66815 ∨ r = 83199 ∨ r = 99583 ∨ r = 115967 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 1279) % 131072 = 1279 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 17663) % 131072 = 17663 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 34047) % 131072 = 34047 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 50431) % 131072 = 50431 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 66815) % 131072 = 66815 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 83199) % 131072 = 83199 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 99583) % 131072 = 99583 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 115967) % 131072 = 115967 by omega]; decide)

lemma part_1503 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 1503)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 1503 ∨ r = 17887 ∨ r = 34271 ∨ r = 50655 ∨ r = 67039 ∨ r = 83423 ∨ r = 99807 ∨ r = 116191 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 1503) % 131072 = 1503 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 17887) % 131072 = 17887 by omega]; decide)
  · exact desc_34271 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 50655) % 131072 = 50655 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 67039) % 131072 = 67039 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 83423) % 131072 = 83423 by omega]; decide)
  · exact desc_99807 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 116191) % 131072 = 116191 by omega]; decide)

lemma part_1511 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 1511)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 1511 ∨ r = 17895 ∨ r = 34279 ∨ r = 50663 ∨ r = 67047 ∨ r = 83431 ∨ r = 99815 ∨ r = 116199 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 1511) % 131072 = 1511 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 17895) % 131072 = 17895 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 34279) % 131072 = 34279 by omega]; decide)
  · exact desc_50663 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 67047) % 131072 = 67047 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 83431) % 131072 = 83431 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 99815) % 131072 = 99815 by omega]; decide)
  · exact desc_116199 t

lemma part_1519 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 1519)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 1519 ∨ r = 17903 ∨ r = 34287 ∨ r = 50671 ∨ r = 67055 ∨ r = 83439 ∨ r = 99823 ∨ r = 116207 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_1519 t
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 17903) % 131072 = 17903 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 34287) % 131072 = 34287 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 50671) % 131072 = 50671 by omega]; decide)
  · exact desc_67055 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 83439) % 131072 = 83439 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 99823) % 131072 = 99823 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 116207) % 131072 = 116207 by omega]; decide)

lemma part_1535 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 1535)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 1535 ∨ r = 17919 ∨ r = 34303 ∨ r = 50687 ∨ r = 67071 ∨ r = 83455 ∨ r = 99839 ∨ r = 116223 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_1535 t
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 17919) % 131072 = 17919 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 34303) % 131072 = 34303 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 50687) % 131072 = 50687 by omega]; decide)
  · exact desc_67071 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 83455) % 131072 = 83455 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 99839) % 131072 = 99839 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 116223) % 131072 = 116223 by omega]; decide)

lemma part_1767 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 1767)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 1767 ∨ r = 18151 ∨ r = 34535 ∨ r = 50919 ∨ r = 67303 ∨ r = 83687 ∨ r = 100071 ∨ r = 116455 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 1767) % 131072 = 1767 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 18151) % 131072 = 18151 by omega]; decide)
  · exact desc_34535 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 50919) % 131072 = 50919 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 67303) % 131072 = 67303 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 83687) % 131072 = 83687 by omega]; decide)
  · exact desc_100071 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 116455) % 131072 = 116455 by omega]; decide)

lemma part_1775 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 1775)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 1775 ∨ r = 18159 ∨ r = 34543 ∨ r = 50927 ∨ r = 67311 ∨ r = 83695 ∨ r = 100079 ∨ r = 116463 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_1775 t
  · exact desc_18159 t
  · exact desc_34543 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 50927) % 131072 = 50927 by omega]; decide)
  · exact desc_67311 t
  · exact desc_83695 t
  · exact desc_100079 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 116463) % 131072 = 116463 by omega]; decide)

lemma part_1791 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 1791)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 1791 ∨ r = 18175 ∨ r = 34559 ∨ r = 50943 ∨ r = 67327 ∨ r = 83711 ∨ r = 100095 ∨ r = 116479 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 1791) % 131072 = 1791 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 18175) % 131072 = 18175 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 34559) % 131072 = 34559 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 50943) % 131072 = 50943 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 67327) % 131072 = 67327 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 83711) % 131072 = 83711 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 100095) % 131072 = 100095 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 116479) % 131072 = 116479 by omega]; decide)

lemma part_2043 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2043)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2043 ∨ r = 18427 ∨ r = 34811 ∨ r = 51195 ∨ r = 67579 ∨ r = 83963 ∨ r = 100347 ∨ r = 116731 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 2043) % 131072 = 2043 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 18427) % 131072 = 18427 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 34811) % 131072 = 34811 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 51195) % 131072 = 51195 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 67579) % 131072 = 67579 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 83963) % 131072 = 83963 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 100347) % 131072 = 100347 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 116731) % 131072 = 116731 by omega]; decide)

lemma part_2047 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2047)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2047 ∨ r = 18431 ∨ r = 34815 ∨ r = 51199 ∨ r = 67583 ∨ r = 83967 ∨ r = 100351 ∨ r = 116735 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 2047) % 131072 = 2047 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 18431) % 131072 = 18431 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 34815) % 131072 = 34815 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 51199) % 131072 = 51199 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 67583) % 131072 = 67583 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 83967) % 131072 = 83967 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 100351) % 131072 = 100351 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 116735) % 131072 = 116735 by omega]; decide)

lemma part_2279 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2279)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2279 ∨ r = 18663 ∨ r = 35047 ∨ r = 51431 ∨ r = 67815 ∨ r = 84199 ∨ r = 100583 ∨ r = 116967 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_2279 t
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 18663) % 131072 = 18663 by omega]; decide)
  · exact desc_35047 t
  · exact desc_51431 t
  · exact desc_67815 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 84199) % 131072 = 84199 by omega]; decide)
  · exact desc_100583 t
  · exact desc_116967 t

lemma part_2287 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2287)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2287 ∨ r = 18671 ∨ r = 35055 ∨ r = 51439 ∨ r = 67823 ∨ r = 84207 ∨ r = 100591 ∨ r = 116975 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 2287) % 131072 = 2287 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 18671) % 131072 = 18671 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 35055) % 131072 = 35055 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 51439) % 131072 = 51439 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 67823) % 131072 = 67823 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 84207) % 131072 = 84207 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 100591) % 131072 = 100591 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 116975) % 131072 = 116975 by omega]; decide)

lemma part_2299 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2299)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2299 ∨ r = 18683 ∨ r = 35067 ∨ r = 51451 ∨ r = 67835 ∨ r = 84219 ∨ r = 100603 ∨ r = 116987 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_2299 t
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 18683) % 131072 = 18683 by omega]; decide)
  · exact desc_35067 t
  · exact desc_51451 t
  · exact desc_67835 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 84219) % 131072 = 84219 by omega]; decide)
  · exact desc_100603 t
  · exact desc_116987 t

lemma part_2303 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2303)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2303 ∨ r = 18687 ∨ r = 35071 ∨ r = 51455 ∨ r = 67839 ∨ r = 84223 ∨ r = 100607 ∨ r = 116991 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_2303 t
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 18687) % 131072 = 18687 by omega]; decide)
  · exact desc_35071 t
  · exact desc_51455 t
  · exact desc_67839 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 84223) % 131072 = 84223 by omega]; decide)
  · exact desc_100607 t
  · exact desc_116991 t

lemma part_2527 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2527)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2527 ∨ r = 18911 ∨ r = 35295 ∨ r = 51679 ∨ r = 68063 ∨ r = 84447 ∨ r = 100831 ∨ r = 117215 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 2527) % 131072 = 2527 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 18911) % 131072 = 18911 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 35295) % 131072 = 35295 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 51679) % 131072 = 51679 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 68063) % 131072 = 68063 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 84447) % 131072 = 84447 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 100831) % 131072 = 100831 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 117215) % 131072 = 117215 by omega]; decide)

lemma part_2535 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2535)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2535 ∨ r = 18919 ∨ r = 35303 ∨ r = 51687 ∨ r = 68071 ∨ r = 84455 ∨ r = 100839 ∨ r = 117223 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 2535) % 131072 = 2535 by omega]; decide)
  · exact desc_18919 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 35303) % 131072 = 35303 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 51687) % 131072 = 51687 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 68071) % 131072 = 68071 by omega]; decide)
  · exact desc_84455 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 100839) % 131072 = 100839 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 117223) % 131072 = 117223 by omega]; decide)

lemma part_2543 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2543)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2543 ∨ r = 18927 ∨ r = 35311 ∨ r = 51695 ∨ r = 68079 ∨ r = 84463 ∨ r = 100847 ∨ r = 117231 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 2543) % 131072 = 2543 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 18927) % 131072 = 18927 by omega]; decide)
  · exact desc_35311 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 51695) % 131072 = 51695 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 68079) % 131072 = 68079 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 84463) % 131072 = 84463 by omega]; decide)
  · exact desc_100847 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 117231) % 131072 = 117231 by omega]; decide)

lemma part_2559 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2559)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2559 ∨ r = 18943 ∨ r = 35327 ∨ r = 51711 ∨ r = 68095 ∨ r = 84479 ∨ r = 100863 ∨ r = 117247 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 2559) % 131072 = 2559 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 18943) % 131072 = 18943 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 35327) % 131072 = 35327 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 51711) % 131072 = 51711 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 68095) % 131072 = 68095 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 84479) % 131072 = 84479 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 100863) % 131072 = 100863 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 117247) % 131072 = 117247 by omega]; decide)

lemma part_2791 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2791)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2791 ∨ r = 19175 ∨ r = 35559 ∨ r = 51943 ∨ r = 68327 ∨ r = 84711 ∨ r = 101095 ∨ r = 117479 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_2791 t
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 19175) % 131072 = 19175 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 35559) % 131072 = 35559 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 51943) % 131072 = 51943 by omega]; decide)
  · exact desc_68327 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 84711) % 131072 = 84711 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 101095) % 131072 = 101095 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 117479) % 131072 = 117479 by omega]; decide)

lemma part_2799 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2799)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2799 ∨ r = 19183 ∨ r = 35567 ∨ r = 51951 ∨ r = 68335 ∨ r = 84719 ∨ r = 101103 ∨ r = 117487 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_2799 t
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 19183) % 131072 = 19183 by omega]; decide)
  · exact desc_35567 t
  · exact desc_51951 t
  · exact desc_68335 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 84719) % 131072 = 84719 by omega]; decide)
  · exact desc_101103 t
  · exact desc_117487 t

lemma part_2811 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2811)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2811 ∨ r = 19195 ∨ r = 35579 ∨ r = 51963 ∨ r = 68347 ∨ r = 84731 ∨ r = 101115 ∨ r = 117499 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 2811) % 131072 = 2811 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 19195) % 131072 = 19195 by omega]; decide)
  · exact desc_35579 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 51963) % 131072 = 51963 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 68347) % 131072 = 68347 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 84731) % 131072 = 84731 by omega]; decide)
  · exact desc_101115 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 117499) % 131072 = 117499 by omega]; decide)

lemma part_2815 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 2815)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 2815 ∨ r = 19199 ∨ r = 35583 ∨ r = 51967 ∨ r = 68351 ∨ r = 84735 ∨ r = 101119 ∨ r = 117503 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 2815) % 131072 = 2815 by omega]; decide)
  · exact desc_19199 t
  · exact desc_35583 t
  · exact desc_51967 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 68351) % 131072 = 68351 by omega]; decide)
  · exact desc_84735 t
  · exact desc_101119 t
  · exact desc_117503 t

lemma part_3055 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 3055)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 3055 ∨ r = 19439 ∨ r = 35823 ∨ r = 52207 ∨ r = 68591 ∨ r = 84975 ∨ r = 101359 ∨ r = 117743 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 3055) % 131072 = 3055 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 19439) % 131072 = 19439 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 35823) % 131072 = 35823 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 52207) % 131072 = 52207 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 68591) % 131072 = 68591 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 84975) % 131072 = 84975 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 101359) % 131072 = 101359 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 117743) % 131072 = 117743 by omega]; decide)

lemma part_3071 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 3071)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 3071 ∨ r = 19455 ∨ r = 35839 ∨ r = 52223 ∨ r = 68607 ∨ r = 84991 ∨ r = 101375 ∨ r = 117759 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 3071) % 131072 = 3071 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 19455) % 131072 = 19455 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 35839) % 131072 = 35839 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 52223) % 131072 = 52223 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 68607) % 131072 = 68607 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 84991) % 131072 = 84991 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 101375) % 131072 = 101375 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 117759) % 131072 = 117759 by omega]; decide)

lemma part_3303 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 3303)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 3303 ∨ r = 19687 ∨ r = 36071 ∨ r = 52455 ∨ r = 68839 ∨ r = 85223 ∨ r = 101607 ∨ r = 117991 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_3303 t
  · exact desc_19687 t
  · exact desc_36071 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 52455) % 131072 = 52455 by omega]; decide)
  · exact desc_68839 t
  · exact desc_85223 t
  · exact desc_101607 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 117991) % 131072 = 117991 by omega]; decide)

lemma part_3311 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 3311)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 3311 ∨ r = 19695 ∨ r = 36079 ∨ r = 52463 ∨ r = 68847 ∨ r = 85231 ∨ r = 101615 ∨ r = 117999 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 3311) % 131072 = 3311 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 19695) % 131072 = 19695 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 36079) % 131072 = 36079 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 52463) % 131072 = 52463 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 68847) % 131072 = 68847 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 85231) % 131072 = 85231 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 101615) % 131072 = 101615 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 117999) % 131072 = 117999 by omega]; decide)

lemma part_3323 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 3323)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 3323 ∨ r = 19707 ∨ r = 36091 ∨ r = 52475 ∨ r = 68859 ∨ r = 85243 ∨ r = 101627 ∨ r = 118011 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 3323) % 131072 = 3323 by omega]; decide)
  · exact desc_19707 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 36091) % 131072 = 36091 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 52475) % 131072 = 52475 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 68859) % 131072 = 68859 by omega]; decide)
  · exact desc_85243 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 101627) % 131072 = 101627 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 118011) % 131072 = 118011 by omega]; decide)

lemma part_3327 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 3327)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 3327 ∨ r = 19711 ∨ r = 36095 ∨ r = 52479 ∨ r = 68863 ∨ r = 85247 ∨ r = 101631 ∨ r = 118015 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 3327) % 131072 = 3327 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 19711) % 131072 = 19711 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 36095) % 131072 = 36095 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 52479) % 131072 = 52479 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 68863) % 131072 = 68863 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 85247) % 131072 = 85247 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 101631) % 131072 = 101631 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 118015) % 131072 = 118015 by omega]; decide)

lemma part_3567 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 3567)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 3567 ∨ r = 19951 ∨ r = 36335 ∨ r = 52719 ∨ r = 69103 ∨ r = 85487 ∨ r = 101871 ∨ r = 118255 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 3567) % 131072 = 3567 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 19951) % 131072 = 19951 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 36335) % 131072 = 36335 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 52719) % 131072 = 52719 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 69103) % 131072 = 69103 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 85487) % 131072 = 85487 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 101871) % 131072 = 101871 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 118255) % 131072 = 118255 by omega]; decide)

lemma part_3583 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 3583)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 3583 ∨ r = 19967 ∨ r = 36351 ∨ r = 52735 ∨ r = 69119 ∨ r = 85503 ∨ r = 101887 ∨ r = 118271 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 3583) % 131072 = 3583 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 19967) % 131072 = 19967 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 36351) % 131072 = 36351 by omega]; decide)
  · exact desc_52735 t
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 69119) % 131072 = 69119 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 85503) % 131072 = 85503 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 101887) % 131072 = 101887 by omega]; decide)
  · exact desc_118271 t

lemma part_3815 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 3815)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 3815 ∨ r = 20199 ∨ r = 36583 ∨ r = 52967 ∨ r = 69351 ∨ r = 85735 ∨ r = 102119 ∨ r = 118503 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_3815 t
  · exact desc_20199 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 36583) % 131072 = 36583 by omega]; decide)
  · exact desc_52967 t
  · exact desc_69351 t
  · exact desc_85735 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 102119) % 131072 = 102119 by omega]; decide)
  · exact desc_118503 t

lemma part_3823 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 3823)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 3823 ∨ r = 20207 ∨ r = 36591 ∨ r = 52975 ∨ r = 69359 ∨ r = 85743 ∨ r = 102127 ∨ r = 118511 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 3823) % 131072 = 3823 by omega]; decide)
  · exact desc_20207 t
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 36591) % 131072 = 36591 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 52975) % 131072 = 52975 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 69359) % 131072 = 69359 by omega]; decide)
  · exact desc_85743 t
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 102127) % 131072 = 102127 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 118511) % 131072 = 118511 by omega]; decide)

lemma part_3839 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 16384 = 3839)
    (hr2 : r < 131072) (hn : 1 < 131072 * t + r) : ∃ k : ℕ, collatz^[k] (131072 * t + r) < 131072 * t + r := by
  have hc : r = 3839 ∨ r = 20223 ∨ r = 36607 ∨ r = 52991 ∨ r = 69375 ∨ r = 85759 ∨ r = 102143 ∨ r = 118527 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 3839) % 131072 = 3839 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (131072 * t + 20223) % 131072 = 20223 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 36607) % 131072 = 36607 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (131072 * t + 52991) % 131072 = 52991 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 69375) % 131072 = 69375 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (131072 * t + 85759) % 131072 = 85759 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 102143) % 131072 = 102143 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (131072 * t + 118527) % 131072 = 118527 by omega]; decide)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  obtain ⟨t, r, hr2, rfl⟩ : ∃ t r, r < 131072 ∧ n = 131072 * t + r :=
    ⟨n / 131072, n % 131072, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 131072).symm⟩
  have hr : r % 16384 ∈ ([239, 251, 479, 487, 495, 511, 743, 751, 763, 767, 991, 1007, 1023, 1255, 1263, 1275, 1279, 1503, 1511, 1519, 1535, 1767, 1775, 1791, 2043, 2047, 2279, 2287, 2299, 2303, 2527, 2535, 2543, 2559, 2791, 2799, 2811, 2815, 3055, 3071, 3303, 3311, 3323, 3327, 3567, 3583, 3815, 3823, 3839] : List ℕ) := by
    rwa [show (131072 * t + r) % 16384 = r % 16384 by omega] at hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact part_239 h1 h2 h3 h4 t r h hr2 hn
  · exact part_251 h1 h2 h3 h4 t r h hr2 hn
  · exact part_479 h1 h2 h3 h4 t r h hr2 hn
  · exact part_487 h1 h2 h3 h4 t r h hr2 hn
  · exact part_495 h1 h2 h3 h4 t r h hr2 hn
  · exact part_511 h1 h2 h3 h4 t r h hr2 hn
  · exact part_743 h1 h2 h3 h4 t r h hr2 hn
  · exact part_751 h1 h2 h3 h4 t r h hr2 hn
  · exact part_763 h1 h2 h3 h4 t r h hr2 hn
  · exact part_767 h1 h2 h3 h4 t r h hr2 hn
  · exact part_991 h1 h2 h3 h4 t r h hr2 hn
  · exact part_1007 h1 h2 h3 h4 t r h hr2 hn
  · exact part_1023 h1 h2 h3 h4 t r h hr2 hn
  · exact part_1255 h1 h2 h3 h4 t r h hr2 hn
  · exact part_1263 h1 h2 h3 h4 t r h hr2 hn
  · exact part_1275 h1 h2 h3 h4 t r h hr2 hn
  · exact part_1279 h1 h2 h3 h4 t r h hr2 hn
  · exact part_1503 h1 h2 h3 h4 t r h hr2 hn
  · exact part_1511 h1 h2 h3 h4 t r h hr2 hn
  · exact part_1519 h1 h2 h3 h4 t r h hr2 hn
  · exact part_1535 h1 h2 h3 h4 t r h hr2 hn
  · exact part_1767 h1 h2 h3 h4 t r h hr2 hn
  · exact part_1775 h1 h2 h3 h4 t r h hr2 hn
  · exact part_1791 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2043 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2047 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2279 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2287 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2299 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2303 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2527 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2535 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2543 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2559 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2791 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2799 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2811 h1 h2 h3 h4 t r h hr2 hn
  · exact part_2815 h1 h2 h3 h4 t r h hr2 hn
  · exact part_3055 h1 h2 h3 h4 t r h hr2 hn
  · exact part_3071 h1 h2 h3 h4 t r h hr2 hn
  · exact part_3303 h1 h2 h3 h4 t r h hr2 hn
  · exact part_3311 h1 h2 h3 h4 t r h hr2 hn
  · exact part_3323 h1 h2 h3 h4 t r h hr2 hn
  · exact part_3327 h1 h2 h3 h4 t r h hr2 hn
  · exact part_3567 h1 h2 h3 h4 t r h hr2 hn
  · exact part_3583 h1 h2 h3 h4 t r h hr2 hn
  · exact part_3815 h1 h2 h3 h4 t r h hr2 hn
  · exact part_3823 h1 h2 h3 h4 t r h hr2 hn
  · exact part_3839 h1 h2 h3 h4 t r h hr2 hn

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1
