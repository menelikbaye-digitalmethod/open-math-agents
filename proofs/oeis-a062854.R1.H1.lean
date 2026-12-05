import OMAReductions.R_oeis_a062854_R1

namespace OMA.MultiplicationTableBound

open Finset OMA.S_oeis_a062854 OMA.R_oeis_a062854_R1

private def fresh (order multiplier : ℕ) : Bool :=
  (List.range' (multiplier + 1) (order - 1 - multiplier)).all
    fun divisor => decide (order * multiplier % divisor ≠ 0)

private def firstMultiplier (order : ℕ) : ℕ := if order ≤ 26 then 1 else 7 * order / 10 + 1

private def smallCount (order : ℕ) : ℕ :=
  ((Finset.Icc (firstMultiplier order) order).filter fun multiplier => fresh order multiplier).card

private theorem small_lower {order : ℕ} (positive : 0 < order) : smallCount order ≤ a order := by
  let table (bound : ℕ) := ((Finset.Icc 1 bound ×ˢ Finset.Icc 1 bound).image fun pair : ℕ × ℕ => pair.1 * pair.2)
  let multipliers := (Finset.Icc (firstMultiplier order) order).filter fun multiplier => fresh order multiplier
  have earlier : table (order - 1) ⊆ table order := by
    apply Finset.image_subset_image
    exact Finset.product_subset_product (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
      (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
  have subset : multipliers.image (fun multiplier => order * multiplier) ⊆ table order \ table (order - 1) := by
    rintro entry member
    obtain ⟨multiplier, hm, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨allowed, unused⟩ := Finset.mem_filter.mp hm
    obtain ⟨start, limit⟩ := Finset.mem_Icc.mp allowed
    have nonzero : 0 < multiplier := (show 1 ≤ firstMultiplier order by unfold firstMultiplier; split <;> omega).trans start
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨(order, multiplier),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨positive, le_rfl⟩, Finset.mem_Icc.mpr ⟨nonzero, limit⟩⟩, rfl⟩, ?_⟩
    intro previous
    obtain ⟨⟨left, right⟩, pair, equal⟩ := Finset.mem_image.mp previous
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp pair
    have xl := (Finset.mem_Icc.mp hl).2
    have xr := (Finset.mem_Icc.mp hr).2
    change left * right = order * multiplier at equal
    have bigger : multiplier < left := by
      by_contra! smaller
      have impossible := (Nat.mul_le_mul_right right smaller).trans_lt
        (Nat.mul_lt_mul_of_pos_left (show right < order by omega) nonzero)
      rw [equal, Nat.mul_comm order multiplier] at impossible
      exact (lt_irrefl _) impossible
    have inside : left ∈ List.range' (multiplier + 1) (order - 1 - multiplier) :=
      List.mem_range'_1.mpr (by omega)
    have noDiv : order * multiplier % left ≠ 0 := of_decide_eq_true (List.all_eq_true.mp unused left inside)
    exact noDiv (Nat.mod_eq_zero_of_dvd ⟨right, equal.symm⟩)
  have card := Finset.card_le_card subset
  rw [Finset.card_image_of_injOn (fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left positive eq),
    Finset.card_sdiff_of_subset earlier] at card
  exact card

set_option maxRecDepth 4000 in
private def smallExponents : List ℕ :=
  [101, 128, 148, 165, 179, 192, 202, 212, 221, 229, 236, 243, 250, 256, 261, 266, 271, 276, 281,
   285, 289, 293, 297, 300, 304, 307, 310, 314, 317, 320, 322, 325, 328, 330, 333, 335, 338, 340,
   342, 345, 347, 349, 351, 353, 355, 357, 359, 361, 363, 364, 366, 368, 370, 371, 373, 374, 376,
   378, 379, 381, 382, 384, 385, 386, 388, 389, 390, 392, 393, 394, 396, 397, 398, 399, 401, 402,
   403, 404, 405, 406, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422,
   423, 424, 425, 426, 427, 427, 428, 429, 430, 431, 432, 433, 434, 434, 435, 436, 437, 438, 438,
   439, 440, 441, 442, 442, 443, 444, 445, 445, 446, 447, 448, 448, 449, 450, 450, 451, 452, 452,
   453, 454, 454, 455, 456, 456, 457, 458, 458, 459, 460, 460, 461, 462, 462, 463, 463, 464, 465,
   465, 466, 466, 467, 468, 468, 469, 469, 470, 470, 471, 472, 472, 473, 473, 474, 474, 475, 475,
   476, 476, 477, 477, 478, 478, 479, 479, 480, 481, 481, 482, 482, 483, 483, 483, 484, 484, 485,
   485, 486, 486, 487, 487, 488, 488, 489, 489, 490, 490, 491, 491, 491, 492, 492, 493, 493, 494,
   494, 495, 495, 495, 496, 496, 497, 497, 498, 498, 498]

private def primeExponents : List (ℕ × ℕ) :=
  [(223, 499), (227, 500), (233, 503), (246, 508), (259, 513), (273, 517), (289, 523),
   (306, 528), (315, 531), (334, 536), (349, 540), (363, 544), (377, 547), (391, 551),
   (412, 555), (433, 560), (461, 566), (497, 573), (529, 579), (565, 585), (596, 590),
   (633, 595), (683, 602), (750, 611), (814, 618), (877, 625), (955, 633), (1035, 640),
   (1130, 649), (1251, 658), (1369, 666), (1493, 674), (1650, 684), (1822, 693), (1997, 701),
   (2187, 710), (2399, 718), (2659, 728), (2909, 736), (3228, 746), (3547, 754), (3911, 763),
   (4321, 772), (4774, 782), (5259, 791)]

private def exponentAt (lower : ℕ) : ℕ :=
  if lower ≤ 222 then (smallExponents[lower - 3]?).getD 0 else (primeExponents.lookup lower).getD 0

private def margin (lower upper count : ℕ) : Bool :=
  let exponent := exponentAt lower
  decide (2 ^ exponent ≤ lower ^ 64 ∧ upper * 64000 < count * exponent * 693)

private theorem from_margin {order lower upper count : ℕ} (aboveTwo : 2 < order)
    (left : lower ≤ order) (right : order ≤ upper) (sufficient : count ≤ a order)
    (verified : margin lower upper count = true) : (order : ℝ) / Real.log order < a order := by
  let exponent := exponentAt lower
  have facts : 2 ^ exponent ≤ lower ^ 64 ∧ upper * 64000 < count * exponent * 693 := of_decide_eq_true verified
  have powers : 2 ^ exponent ≤ order ^ 64 := facts.1.trans (Nat.pow_le_pow_left left 64)
  have logPow := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ exponent)
    (show (2 : ℝ) ^ exponent ≤ (order : ℝ) ^ 64 by exact_mod_cast powers)
  rw [Real.log_pow, Real.log_pow] at logPow
  have logTwo : (693 : ℝ) / 1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have weaker := mul_le_mul_of_nonneg_left logTwo (Nat.cast_nonneg exponent : (0 : ℝ) ≤ exponent)
  have dyadic : (exponent : ℝ) * 693 ≤ 64000 * Real.log order := by
    calc
      _ = ((exponent : ℝ) * (693 / 1000)) * 1000 := by ring
      _ ≤ (((64 : ℕ) : ℝ) * Real.log order) * 1000 :=
        mul_le_mul_of_nonneg_right (weaker.trans logPow) (by norm_num)
      _ = _ := by push_cast; ring
  have scale := mul_le_mul_of_nonneg_left dyadic (Nat.cast_nonneg count : (0 : ℝ) ≤ count)
  have arithmetic : (order : ℝ) * 64000 < (count : ℝ) * exponent * 693 := by
    exact_mod_cast (Nat.mul_le_mul_right 64000 right).trans_lt facts.2
  have positive := Real.log_pos (show (1 : ℝ) < order by exact_mod_cast (show 1 < order by omega))
  apply (div_lt_iff₀ positive).mpr
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (show (count : ℝ) ≤ a order by exact_mod_cast sufficient) positive.le)
  nlinarith only [scale, arithmetic]

set_option maxRecDepth 4000 in
private def listed : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383,
   389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
   503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619,
   631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
   757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881,
   883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019,
   1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151,
   1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289,
   1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
   1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567,
   1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699,
   1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867,
   1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
   2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141,
   2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297,
   2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437,
   2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
   2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731,
   2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887,
   2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049,
   3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221,
   3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371,
   3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533,
   3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673,
   3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833,
   3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001,
   4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139,
   4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289,
   4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481,
   4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643,
   4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799,
   4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969,
   4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113,
   5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303,
   5309, 5323, 5333, 5347, 5351, 5381, 5387]

private def sieveModulus : ℕ := 4470115461512684340891257138125051110076800700282905015819080092370422104067183317016903680000000000000000

private theorem modulus_eq : sieveModulus = Nat.factorial 73 := by decide +kernel

private def screened (prime : ℕ) : Bool := if prime ≤ 73 then decide prime.Prime else
  decide (prime < 74 * 74 ∧ prime.Coprime sieveModulus)

private theorem prime_of_screened {prime : ℕ} (cert : screened prime = true) : prime.Prime := by
  unfold screened at cert
  split at cert
  · exact of_decide_eq_true cert
  · rename_i large
    have facts : prime < 74 * 74 ∧ prime.Coprime sieveModulus := of_decide_eq_true cert
    have root : prime.sqrt < 74 := Nat.sqrt_lt.mpr facts.1
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro divisor nontrivial bounded divides
    have mask : divisor ∣ sieveModulus := by
      rw [modulus_eq]
      exact Nat.dvd_factorial (by omega) (by omega)
    have common := Nat.dvd_gcd divides mask
    rw [show prime.gcd sieveModulus = 1 from facts.2] at common
    have tiny := Nat.le_of_dvd (by decide : 0 < 1) common
    omega

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 12000 in
private theorem listed_screened : listed.all screened = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem listed_distinct : listed.Nodup := by
  have ordered : List.IsChain (· < ·) listed := by decide +kernel
  exact (List.isChain_iff_pairwise.mp ordered).nodup

private def primeCount (lower upper : ℕ) : ℕ :=
  listed.countP fun prime => decide (upper.sqrt < prime ∧ prime ≤ lower)

private theorem prime_lower {order lower upper : ℕ} (positive : 0 < order)
    (left : lower ≤ order) (right : order ≤ upper) : primeCount lower upper ≤ a order := by
  unfold primeCount
  rw [← listed_distinct.card_eq_countP (P := fun prime => upper.sqrt < prime ∧ prime ≤ lower)]
  apply le_trans _ (large_prime_bound order positive)
  apply Finset.card_le_card
  intro prime member
  obtain ⟨inList, bigger, smaller⟩ := Finset.mem_filter.mp member
  have hp : prime.Prime := prime_of_screened (List.all_eq_true.mp listed_screened prime (List.mem_toFinset.mp inList))
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.sqrt_le_sqrt right).trans_lt bigger, smaller.trans left⟩, hp⟩

private def chain (stop : ℕ) : ℕ → List ℕ → Bool
  | lower, [] => decide (stop < lower)
  | lower, upper :: rest => margin lower upper (primeCount lower upper) && chain stop (upper + 1) rest

private theorem from_chain {order stop : ℕ} (aboveTwo : 2 < order) (below : order ≤ stop)
    (bounds : List ℕ) (lower : ℕ) (start : lower ≤ order) (cert : chain stop lower bounds = true) :
    (order : ℝ) / Real.log order < a order := by
  induction bounds generalizing lower with
  | nil =>
    have tooLate : stop < lower := of_decide_eq_true cert
    omega
  | cons upper rest induction =>
    obtain ⟨now, later⟩ := Bool.and_eq_true_iff.mp cert
    by_cases within : order ≤ upper
    · exact from_margin aboveTwo start within (prime_lower (by omega) start within) now
    · exact induction (upper + 1) (by omega) later

private def cutoffs : List ℕ :=
  [226, 232, 245, 258, 272, 288, 305, 314, 333, 348, 362, 376, 390, 411, 432,
   460, 496, 528, 564, 595, 632, 682, 749, 813, 876, 954, 1034, 1129, 1250, 1368,
   1492, 1649, 1821, 1996, 2186, 2398, 2658, 2908, 3227, 3546, 3910, 4320, 4773, 5258, 5392]

set_option maxRecDepth 12000 in
private theorem small_verified : (List.range' 3 220).all (fun order => margin order order (smallCount order)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem chain_verified : chain 5392 223 cutoffs = true := by
  decide +kernel

theorem complete : OMA.R_oeis_a062854_R1.H1 := by
  intro order aboveTwo below
  by_cases small : order < 223
  · have member : order ∈ List.range' 3 220 := List.mem_range'_1.mpr (by omega)
    exact from_margin aboveTwo le_rfl le_rfl (small_lower (by omega)) (List.all_eq_true.mp small_verified order member)
  · exact from_chain aboveTwo (by omega) cutoffs 223 (by omega) chain_verified

end OMA.MultiplicationTableBound

theorem OMA.solution : OMA.R_oeis_a062854_R1.H1 := OMA.MultiplicationTableBound.complete
