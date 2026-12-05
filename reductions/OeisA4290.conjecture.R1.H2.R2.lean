import OMAReductions.R_OeisA4290_conjecture_R1

/-!
Every modulus sharing a factor with ten is dominated by a power of two times its coprime part.
The trailing-zero principle is recorded by Jianing Song in OEIS A004290. We prove it here and
show that only the first admissible decimal scale and the greatest eligible binary exponent
at that scale need to be tested. The exponent is at most four; subsequent scales gain nine
places while consuming at most four more zeros. The two remaining cases distinguish whether
the coprime part has one fewer decimal digit or the same number. Both conditions are necessary.
A breadth-first search furnished positive decimal witnesses for all 2000 coprime parts below
5000. Lean independently checks each bit mask, its divisibility and its length. Consequently
the full non-coprime step holds through the four-digit range and for these cores at every scale.
-/

namespace OMA.R_OeisA4290_conjecture_R1_H2_R2

private theorem maskDigits (mask : ℕ) (digit : ℕ) (member : digit ∈ Nat.digits 10 (Nat.ofDigits 10 (Nat.digits 2 mask))) : digit = 0 ∨ digit = 1 := by
  have identity := Nat.digits_ofDigits 10 (by decide) (Nat.digits 2 mask) (fun value hv =>
    (Nat.digits_lt_base (by decide : 1 < 2) hv).trans (by decide : 2 < 10))
    (fun nonempty => Nat.getLast_digit_ne_zero 2 (Nat.digits_ne_nil_iff_ne_zero.mp nonempty))
  rw [identity] at member
  have small := Nat.digits_lt_base (by decide : 1 < 2) member
  omega

private theorem validatedBatch (start : ℕ) (masks : List ℕ)
    (verified : ∀ row : Fin 25, ∀ slot : Fin 4,
      let core := 10 * (start + row.val) + (if slot.val = 0 then 1 else if slot.val = 1 then 3 else if slot.val = 2 then 7 else 9)
      let word := Nat.ofDigits 10 (Nat.digits 2 (masks.getD (4 * row.val + slot.val) 0))
      0 < word ∧ core ∣ word ∧ word < 10 ^ (if core < 5 then 5 else if core < 50 then 14 else if core < 500 then 23 else 32))
    (core : ℕ) (lower : 10 * start ≤ core) (upper : core < 10 * (start + 25)) (coprime : Nat.Coprime core 10) :
    ∃ word < 10 ^ (if core < 5 then 5 else if core < 50 then 14 else if core < 500 then 23 else 32),
      0 < word ∧ core ∣ word ∧ ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1 := by
  have notTwo : ¬ 2 ∣ core := by
    intro hd
    have unit := Nat.dvd_gcd hd (by decide : 2 ∣ 10)
    rw [coprime] at unit
    norm_num at unit
  have notFive : ¬ 5 ∣ core := by
    intro hd
    have unit := Nat.dvd_gcd hd (by decide : 5 ∣ 10)
    rw [coprime] at unit
    norm_num at unit
  have digits : core % 10 = 1 ∨ core % 10 = 3 ∨ core % 10 = 7 ∨ core % 10 = 9 := by omega
  let row : Fin 25 := ⟨core / 10 - start, by omega⟩
  let pos := if core % 10 = 1 then 0 else if core % 10 = 3 then 1 else if core % 10 = 7 then 2 else 3
  let slot : Fin 4 := ⟨pos, by dsimp only [pos]; split <;> (try split) <;> (try split) <;> omega⟩
  have code : 10 * (start + row.val) + (if slot.val = 0 then 1 else if slot.val = 1 then 3 else if slot.val = 2 then 7 else 9) = core := by
    dsimp only [row, slot, pos]
    rcases digits with hh | hh | hh | hh <;> norm_num [hh] <;> omega
  have cert := verified row slot
  dsimp only at cert
  rw [code] at cert
  exact ⟨_, cert.2.2, cert.1, cert.2.1, maskDigits _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fourDecades (core : ℕ) (range : core < 5000) (coprime : Nat.Coprime core 10) :
    ∃ word < 10 ^ (if core < 5 then 5 else if core < 50 then 14 else if core < 500 then 23 else 32),
      0 < word ∧ core ∣ word ∧ ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1 := by
  by_cases bound0 : core < 250
  · exact validatedBatch 0 [1,7,9,511,3,9,29,25,21,53,895,109,59,63,7,21,31,109,19,97,35,35,25,223,37,991,107,133,19,17,9,147,1021,43,215,213,9,131,225,262143,5,225,275,599,7,91,1407,315,27,1127,211,289,41,239,17,437,19,9,97,55,113,1527,1387,35,239,87,251,189,991,717,303,215,79,37,75,5591,239,25,837,451,145,215,1787,39,419,19,131,119,315,633,205,1059,63,499,343,127,61,2551,513,993] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound25 : core < 500
  · exact validatedBatch 25 [393,249,41,21,1519,141,767,291,31,21,445,2007,327,1211,93,817,311,391,507903,1197,847,95,1123,945,337,203,4159,489,423,213,599,241,479,511,11,683,201,97,701,801,5727,1385,315,599,239,573,13,3707,315,347,227,301,349,213,2013,91,3525,41,209,991,985,463,63,777,119,1893,437,143,307,2527,657,63,357,137,239,1123,2037,385,1083,487,1023,1115,617,3947,61,419,263,801,3565,507,2029,39,21,359,823,259,2389,489,197,1795] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound50 : core < 750
  · exact validatedBatch 50 [261,837,189,2403,153,3447,627,717,695,3533,887,569,2811,93,215,189,171,1929,37,3805,669,397,117,3313,315,847,5853,723,529,1027,395,25,1281,75,151,1739,1701,579,791,1399,1631,1015,4821,215,801,395,103,1683,2687,847,483,35,351,3155,189,2527,911,1221,1433,303,131,29,3023,1959,2593,315,951,633,111,289,4789,945,1783,2109,1981,315,1201,262143,155,615,1463,161,45,3809,2011,769,20731,2561,945,1115,2833,3065,857,1135,435,55,1449,177,2495,14139] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound75 : core < 1000
  · exact validatedBatch 75 [967,917,2891,249,1763,919,1893,2257,41,1475,21,713,627,5867,1423,2853,3319,657,1133,877,767,51,679,1863,593,32767,3713,1407,1067,797,4361,193,6005,657,2007,1823,2437,741,27,1265,133,593,1181,3067,3235,3189,2713,147,463,3311,5587,619,293,109,1543,5023,524283,2171,1197,15305,35,907,1115,393215,2585,993,1423,5587,6087,1317,3949,773,2659,1917,1465,769,267,589,717,153,5099,2395,489,153,83,3771,1157,3947,77,657,753,831,1019,1597,2375,129001,49,711,3969,134217727] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound100 : core < 1250
  · exact validatedBatch 100 [9,3969,2039,9343,11,1077,3319,881,1251,1179,15059,97,77,3787,657,1359,1355,1597,5967,2127,83,5853,1017,1385,4345,8245,225,97,3833,287,599,1281,649,3547,1103,655359,2091,509,971,77823,13,931,6887,6317,15,315,1781,347,2321,283,419,2073,2961,225,2501,1961,2331,2041,469,1337,3359,289,2001,139,2813,4957,1699,2349,2233,6143,423,4927,2705,189,2181,2201,1579,1765,991,999,1509,2617,4027,1179,5943,3639,43,769,63,319,1813,2169,2169,11567,177,3969,1275,2481,109,3889] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound125 : core < 1500
  · exact validatedBatch 125 [2543,215,497,271,945,2729,2803,3947,4681,3009,5817,4747,3213,977,262143,1313,1491,2723,12319,137,1623,7083,3497,315,3325,45,1309,3161,9119,6397,7919,385,891,661,239,945,1519,397,7097,3059,2803,1251,875,2029,939,3339,1865,1337,2897,2549,3947,1701,541,6691,2737,3819,13811,1353,2085,2269,1227,369,4213,2209,2323,3565,2637,867,2907,1141,14317,1257,2029,6947,13285,407,123,21,593,4011,5563,4301,7093,1201,2041,513,5439,6933,2513,2389,419,489,1205,1681,2717,3743,2375,10539,7457,407] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound150 : core < 1750
  · exact validatedBatch 150 [835,4959,51,1701,181,213,1127,1179,4011,1469,2403,657,1487,1649,3231,3947,1887,3215,315,1077,627,4303,1019,859,5133,739,575,4397,2173,27,613,2149,9441,813,6143,5925,2023,6271,4983,6887,505,7669,3067,8867,3997,4707,189,1997,271,1663,5159,3451,1497,1317,1981,927,37,769,4007,2633,5151,669,1399,2785,1017,3061,2039,3149,5389,381,5233,2261,2945,524223,3811,2289,213,233,1553,1691,13781,4125,723,5675,2811,529,75,3035,1281,509,5055,513,3573,1489,3325,2527,927,1281,3073,315] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound175 : core < 2000
  · exact validatedBatch 175 [2149,2333,2155,1891,6891,5263,4961,10623,1197,3035,339,1209,153,103,4703,1899,11163,2331,3073,2545,13979,1841,657,5591,2365,189,981,2643,7301,905,3047,673,6273,3339,783,1433,2853,7013,2931,11375,641,7113,1683,189,2543,6875,7673,2637,3453,1561,3489,2811,262143,11471,35,25007,4847,8013,93,5071,2231,717,1761,4707,189,1213,3709,125,7919,5975,10475,7591,409,2715,2781,23279,1433,12143,303,829,6761,2751,1187,9329,35,1017,2943,8589,3023,983,5113,8431,8339,3805,2615,4989,1929,117,4189,7687] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound200 : core < 2250
  · exact validatedBatch 200 [1089,2169,1503,2325,9407,111,9961,289,269,8253,1103,2497,9749,2077,945,13053,40033,1783,4347,2109,1173,6857,717,5061,1981,4253,315,439,7113,4057,463,2547711,2207,2403,5015,2071,7265,1197,6495,601,1983,3905,3613,161,3869,11389,2955,2331,215,825,4809,6089,10557,3323,7821,769,7369,4717,5187,1123,20731,1055,2561,5023,1465,945,1701,4855,2349,155,3033,2335,3339,371,4831,1131,203,857,6563,1841,9441,1583,16299,29129,435,2179,4441,4535,4183,5943,7733,7909,2231,2043,385,377,2495,1501,16343,5943] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound225 : core < 2500
  · exact validatedBatch 225 [2927,3651,3213,3391,4439,2227,30687,7703,3681,2859,1015803,4733,1183,10329,2107,2637,1053,833,9975,1539,3969,12299,6663,191,1221,3487,9455,1475,4065,1355,1893,1275,1407,3685,14797,2273,723,627,9973,5867,3035,5979,1843,3003,17705,657,3743,8387,2271,3319,4285,3213,1879,2701,1179,497,1133,1435,2229,3751,873,3323,5683,13311,4575,25303,8883,4123,6815,7455,2215,15129,315,10093,2583,34991999,8641,801,4189,3979,4543,633,5727,21723,7953,5839,5599,797,3113,3901,409,1015,4549,9243,193,10009,1409,6005,2247,16259] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound250 : core < 2750
  · exact validatedBatch 250 [7203,11783,1833,5931,6621,2607,3857,1059,5075,3149,239,3827,2883,9307,3623,6441,8127,1081,7145,7643,8463,133,4975,6691,1701,615,2643,3549,1181,2323,7531,4279,1997,3707,1353,5195,6161,11653,4413,91,7123,2737,2949,521,1511,24507,5203,5979,791,1307,2527,16383,7879,1327,6973,681,613,1475,5259,9535,4611,2501,4651,1997,7891,6087,5023,6745,6723,524283,7433,3059,7369,707,1033,12279,4011,4155,15305,1263,119,35,3633,6069,3269,1003,513,5057,1115,2781,393215,10177,1463,8775,9081,993,3695,5071,2573,12457] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound275 : core < 3000
  · exact validatedBatch 275 [5371,2607,12031,7093,393,6087,3973,4577,22359,1447,4027,2571,5815,2049,10703,8745,3039,2659,7249,1917,439,5521,1707,3111,4693,6017,4575,1999,1179,9791,123,14797,5449,22195,7929,3787,717,3895,4199,63,753,5099,3661,2713,2403,6119,953,6561,507903,5679,1649,4419,1307,769,803,3771,10345,141,1767,5133,13939,4019,3947,1137,11467,13735,4813,2543,349,343,8351,215,753,7531,2637,1431,717,3559,2293,26073,5925,28063,2089,291,6649,4857,129961,13213,7451,49,9531,2027,1023,8691,2389,657,3969,5219,266338303,20649] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound300 : core < 3250
  · exact validatedBatch 300 [12863,63,11231,3969,5247,8287,3707,559,3009,8559,9343,1497,5447,3003,9947,2643,3449,7173,1947,2873,5535,3633,881,239,3349,1251,3133,1031679,1281,1123,6285,6575,15059,3659,2037,5701,741,20799,20093,6681,3319,9329,381,547,5329,10533,2473,13965,15215,6905,4133,8279,655,19377,8623,847,5967,1461,2127,801,2261,16253,1719,6635,11271,6607,7657,16463,13087,1717,14955,4287,3085,8037,625,16123,3263,4853,16919,13487,945,9429,97,3905,4617,6775,2741,287,8095,3519,6691,71903,3447,18421,1281,8215,419,2527,3671,3547] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound325 : core < 3500
  · exact validatedBatch 325 [8737,6833,638939,1047,1103,9091,1023999,2367,7653,9393,4301,10139,6425,8719,1415,1197,6801,1981,137815,7197,3941,3549,673,931,8583,949,5083,1167,6887,14041,7981,2021,2995,4095,19,7891,9729,473,1667,2873,2281,10363,4927,4523,11371,9947,21,8853,751,649,4089,3159,7783,24215,5083,16507,5537,4989,2147,945,1013,5873,553,2609,7327,32971,7299,2853,1011,2331,5305,7979,4573,12279,7603,22247,469,3279,10201,4889,4989,16373,141,289,737,7503,2637,1383,2637,3495,6043,1773,9821,15021,4347,7455,2811,5075,10307,8777] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound350 : core < 3750
  · exact validatedBatch 350 [9911,6849,2349,2103,21583,2233,12215,7773,1701,93,11983,7049,423,8623,4927,2675,1025,11509,18933,189,3009,7113,10945,319,13333,11023,3955,3653,4867,6649,1649,5935,59,3719,2743,945,8161,865,1833,10345,27875,9093,1021,6575,9131,6793,18025,801,4883,20391,2751,239,4243,5943,7737,12663,711,5409,16813,5687,9197,2943,769,5361,9665,262143,25,23611,4517,6293,6341,12685,9195,6017,2169,1605,15201,2169,13639,11567,7767,5005,363,17223,3211,9285,6271,5503,24863,4709,11723,2481,93,23113,175,10903,18825,14691,11699,20623] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound375 : core < 4000
  · exact validatedBatch 375 [2157,13753,8253,215,761,501,3769,14883,6959,873,1811,9197,791,945,4989,5079,2633,369,5223,17677,5979,1021,3947,391,945,32767,2757,3009,2719,2369,847,4847,34651,10675,4747,801,4231,4847,15145,977,16987,4889,11149,4873,2547711,9443,13939,1275,22985,7553,6241,3707,7405,8043,4011,375,16311,11749,959,2545,24339,3269,3051,7083,7677,6069,133,1387,8839,4145,315,4409,1749,3325,2297,1365,847,30715,8799,3279,6645,47447,3161,6559,499,9119,661,10967,12825,4301,465,9771,7959,8157,3319,20957,10107,6693,1857,15999] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound400 : core < 4250
  · exact validatedBatch 400 [15971,2279,4811,14525,6271,5333,945,2771,2641,5039,1061,2011,14815,2947,429,7437,7097,3033,3059,3145,1061,3125,3259,1761279,5371,635,1281,6921,5645,2551,2029,3543,315,4381,1307,3339,10213,2049,3467,2909,1865,2583,1337,11723,463,9687,4697,5821,25209,11243,13053,1447,3947,22737,1701,3889,2015,11981,2043,9851,12159,4145,17823,6847,2737,875,3819,2547,2307,15779,1355,28329,1477,7093,8191,7177,2823,9959,7235,13189,8063,7759,4103,17383,8637,5043,5595,1589,5591,465,10479,9649,16363,3273,4939,9197,14181,6973,2227,6813] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound425 : core < 4500
  · exact validatedBatch 425 [2637,1727,913407,3337,4887,3047,3233,1141,18387,6501,801,927,29293,1379,1257,7209,11735,3391,5957,8279,6285,19839,6341,3931,13285,9147,407,309,1519,123,58017,1407,2989,1683,1271,15123,4577,1445,7153,4177,6043,5563,3821,4301,6199,7221,6897,10537,7093,4351,40827,191,3003,2041,2077,1449,1839,239,15853,1969,6831,315,7417,1195,4641,2513,8013,7603,11141,193,2077,4793,4391,1179,1663,3325,14893,1205,8077,6121,9297,629,601,873,4479,13307,3743,8711,36237,10733,2247,18833,13161,875,2733,5947,10591,7073,407,777] (by decide +kernel) core (by omega) (by omega) coprime
  by_cases bound450 : core < 4750
  · exact validatedBatch 450 [8057,11719,5195,14155,5351,16287,9401,37477,13311,3667,7711,24985,12361,7235,801,1103,2921,3969,32191,29889,1127,11507,1179,4839,1339,5979,613,1537,14877,3273,10993,4855,3805,1663,3597,13593,803,5267,10389,15645,15359,30419,155,7809,8041,7109,3947,15475,6961,1887,3527,6693,8187,2539,11117,1411,315,20393,3919,127,2013,1046523,19339,8843,8853,5717,2607,9801,8133,6485,6583,14119,7197,6407,2033,5373,633,11377,657,3773,5487,4009,11691,114569,4201,17275,26017,8127,4795,20425,16055,27117,31737,9863,6121,5655,5835,12779,95,813] (by decide +kernel) core (by omega) (by omega) coprime
  exact validatedBatch 475 [347,6397,11039,4841,6875,411,20223,17329,3549,2023,327,6271,4023,4283,53,161,4983,9449,6887,4971,559,1203,8139,12983,11895,28185,1047,4513,8301,315,8867,10107,4347,11671,3879,4707,7199,1717,2443,2583,524223,419,3887,2983,4303,13165,17393,1663,22887,3465,6881,7733,5159,21033,5979,6197,3133,9539,5085,2527,681,10805,8627,10499,1981,12663,1083,15705,1449,4847,6215,769,2595,14249,6355,1263,4007,2299,22673,485,10687,8757,6943,3991,9951,9007,1169,12407,27139,6725,7603,19071,1043,2643,11959,3061,6921,1465,1801,30727] (by decide +kernel) core (by omega) (by omega) coprime

theorem coreFactorization (n : ℕ) (positive : 0 < n) :
    ∃ core twos fives : ℕ, 0 < core ∧ Nat.Coprime core 10 ∧ n = 2 ^ twos * 5 ^ fives * core := by
  induction n using Nat.strong_induction_on with
  | h n recur =>
    by_cases even : 2 ∣ n
    · obtain ⟨part, eq⟩ := even
      obtain ⟨core, twos, fives, pos, free, form⟩ := recur part (by omega) (by omega)
      exact ⟨core, twos + 1, fives, pos, free, by rw [eq, form, pow_succ]; ring⟩
    by_cases fifth : 5 ∣ n
    · obtain ⟨part, eq⟩ := fifth
      obtain ⟨core, twos, fives, pos, free, form⟩ := recur part (by omega) (by omega)
      exact ⟨core, twos, fives + 1, pos, free, by rw [eq, form, pow_succ]; ring⟩
    refine ⟨n, 0, 0, positive, ?_, by simp⟩
    rw [show (10 : ℕ) = 2 * 5 by decide, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr even).symm, ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fifth).symm⟩

theorem dominatingLift {n core twos fives : ℕ} (form : n = 2 ^ twos * 5 ^ fives * core) :
    2 ^ max twos fives * core ≤ n ∧ n ∣ 10 ^ max twos fives * core := by
  subst n
  constructor
  · apply Nat.mul_le_mul_right
    rcases le_total twos fives with order | order
    · rw [max_eq_right order]
      exact (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 5) fives).trans (Nat.le_mul_of_pos_left _ (by positivity))
    · rw [max_eq_left order]
      exact Nat.le_mul_of_pos_right _ (by positivity)
  · rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 2 (le_max_left _ _)) (pow_dvd_pow 5 (le_max_right _ _))) (dvd_refl core)

theorem binaryUpper (width word : ℕ) (short : word < 10 ^ width)
    (binary : ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1) : 9 * word + 1 ≤ 10 ^ width := by
  induction width generalizing word with
  | zero => simp at short; simp [short]
  | succ width recur =>
    rw [pow_succ] at short ⊢
    by_cases zero : word = 0
    · subst word
      change 1 ≤ 10 ^ width * 10
      exact Nat.mul_pos (pow_pos (by decide : (0 : ℕ) < 10) width) (by decide : (0 : ℕ) < 10)
    have form := Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero zero)
    have units := binary (word % 10) (by rw [form]; simp)
    have bound := recur (word / 10) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr short)
      (fun digit member => binary digit (by rw [form]; exact List.mem_cons_of_mem _ member))
    have reconstruct := Nat.mod_add_div word 10
    omega

theorem shiftBelow {word width exponent budget : ℕ} (positive : 0 < word) (shift : 0 < exponent)
    (short : word < 10 ^ width) (room : width + exponent ≤ budget)
    (binary : ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1) :
    10 ^ exponent * word < (10 ^ budget - 1) / 9 ∧
    ∀ digit ∈ Nat.digits 10 (10 ^ exponent * word), digit = 0 ∨ digit = 1 := by
  constructor
  · have ceiling := Nat.mul_le_mul_right (10 ^ exponent) (binaryUpper width word short binary)
    have total := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 10) room
    rw [pow_add] at total
    have ten : 10 ≤ 10 ^ exponent := by simpa using Nat.pow_le_pow_right (by decide : (0 : ℕ) < 10) (show 1 ≤ exponent from shift)
    have regroup : (9 * word + 1) * 10 ^ exponent = 9 * (10 ^ exponent * word) + 10 ^ exponent := by ring
    rw [regroup] at ceiling
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr
    omega
  · intro digit member
    rw [Nat.digits_base_pow_mul (by decide : 1 < 10) positive] at member
    rcases List.mem_append.mp member with zero | tail
    · exact Or.inl (List.mem_replicate.mp zero).2
    · exact binary digit tail

private theorem criticalExponent {limit core : ℕ} (inRange : 2 * core < limit) (last : limit ≤ 32 * core) :
    ∃ exponent : ℕ, 1 ≤ exponent ∧ exponent ≤ 4 ∧ 2 ^ exponent * core < limit ∧ limit ≤ 2 ^ (exponent + 1) * core := by
  by_cases four : 16 * core < limit
  · exact ⟨4, by decide, by decide, by simpa using four, by simpa using last⟩
  by_cases three : 8 * core < limit
  · exact ⟨3, by decide, by decide, by simpa using three, by norm_num; omega⟩
  by_cases two : 4 * core < limit
  · exact ⟨2, by decide, by decide, by simpa using two, by norm_num; omega⟩
  exact ⟨1, by decide, by decide, by simpa using inRange, by norm_num; omega⟩

theorem propagateCritical {core : ℕ} (positive : 0 < core)
    (critical : ∀ k exponent : ℕ, 0 < k → 10 ^ (k - 1) - 1 ≤ 2 * core → 1 ≤ exponent → exponent ≤ 4 →
      2 ^ exponent * core < 10 ^ k - 1 → 10 ^ k - 1 ≤ 2 ^ (exponent + 1) * core →
      ∃ word < 10 ^ (9 * k - exponent), 0 < word ∧ core ∣ word ∧ ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1) :
    ∀ k exponent : ℕ, 0 < exponent → 2 ^ exponent * core < 10 ^ k - 1 →
      ∃ word < 10 ^ (9 * k - exponent), 0 < word ∧ core ∣ word ∧ ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k recur =>
    intro exponent exponentPos allowed
    have atLeast : 2 * core ≤ 2 ^ exponent * core := by
      apply Nat.mul_le_mul_right
      simpa using Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (show 1 ≤ exponent from exponentPos)
    by_cases prev : 2 * core < 10 ^ k - 1
    · let prior := max 1 (exponent - 4)
      have fits : 2 ^ prior * core < 10 ^ k - 1 := by
        by_cases small : exponent ≤ 5
        · have same : prior = 1 := by dsimp only [prior]; omega
          simpa only [same, pow_one] using prev
        · have same : prior + 4 = exponent := by dsimp only [prior]; omega
          rw [← same, pow_add, show (2 : ℕ) ^ 4 = 16 by decide, pow_succ] at allowed
          have regroup : 2 ^ prior * 16 * core = 16 * (2 ^ prior * core) := by ring
          rw [regroup] at allowed
          omega
      obtain ⟨word, short, pos, div, good⟩ := recur prior (lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)) fits
      exact ⟨word, short.trans_le (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 10) (by dsimp only [prior]; omega)), pos, div, good⟩
    · have last : 10 ^ (k + 1) - 1 ≤ 32 * core := by rw [pow_succ]; omega
      obtain ⟨finalExp, first, four, valid, maximal⟩ := criticalExponent (atLeast.trans_lt allowed) last
      have below : exponent ≤ finalExp := by
        by_contra! larger
        have tooBig := Nat.mul_le_mul_right core (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (show finalExp + 1 ≤ exponent by omega))
        omega
      obtain ⟨word, short, pos, div, good⟩ := critical (k + 1) finalExp (by omega) (by simpa only [Nat.add_sub_cancel] using Nat.le_of_not_gt prev) first four valid maximal
      exact ⟨word, short.trans_le (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 10) (by omega)), pos, div, good⟩

theorem smallCores {core : ℕ} (positive : 0 < core) (coprime : Nat.Coprime core 10) (small : core < 5000) :
    ∀ k exponent : ℕ, 0 < exponent → 2 ^ exponent * core < 10 ^ k - 1 →
      ∃ word < 10 ^ (9 * k - exponent), 0 < word ∧ core ∣ word ∧ ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1 := by
  apply propagateCritical positive
  intro k exponent kpos first lower upper allowed _maximal
  have minPower : 2 * core ≤ 2 ^ exponent * core := by
    apply Nat.mul_le_mul_right
    simpa using Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) lower
  have eligible := minPower.trans_lt allowed
  have kBound : k ≤ 4 := by
    by_contra! high
    have later := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 10) (show 4 ≤ k - 1 by omega)
    norm_num at later
    omega
  obtain ⟨word, size, pos, dvd, binary⟩ := fourDecades core small coprime
  have budget : (if core < 5 then 5 else if core < 50 then 14 else if core < 500 then 23 else 32) ≤ 9 * k - exponent := by
    interval_cases k <;> norm_num at eligible ⊢ <;> split_ifs <;> omega
  exact ⟨word, size.trans_le (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 10) budget), pos, dvd, binary⟩

private theorem transfer {n k : ℕ} (positive : 0 < n) (shared : ¬ Nat.Coprime n 10)
    (prefixes : ∀ core exponent : ℕ, 0 < core → Nat.Coprime core 10 → 0 < exponent → 2 ^ exponent * core ≤ n →
      ∃ word < 10 ^ (9 * k - exponent), 0 < word ∧ core ∣ word ∧ ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1) :
    ∃ m < (10 ^ (9 * k) - 1) / 9, 0 < m ∧ n ∣ m ∧ ∀ digit ∈ Nat.digits 10 m, digit = 0 ∨ digit = 1 := by
  obtain ⟨core, twos, fives, pos, cop, eq⟩ := coreFactorization n positive
  let exponent := max twos fives
  have shift : 0 < exponent := by
    by_contra! zero
    have eh : twos = 0 ∧ fives = 0 := by dsimp only [exponent] at zero; omega
    have same : n = core := by simpa [eh.1, eh.2] using eq
    exact shared (same ▸ cop)
  obtain ⟨order, cover⟩ := dominatingLift eq
  obtain ⟨word, short, wp, wd, digits⟩ := prefixes core exponent pos cop shift order
  have room : exponent ≤ 9 * k := by
    by_contra! neg
    rw [Nat.sub_eq_zero_of_le neg.le, pow_zero] at short
    omega
  obtain ⟨bound, good⟩ := shiftBelow wp shift short (by rw [Nat.sub_add_cancel room]) digits
  exact ⟨_, bound, Nat.mul_pos (by positivity) wp, cover.trans (Nat.mul_dvd_mul_left _ wd), good⟩

theorem throughFourDecades (k n : ℕ) (small : k ≤ 4) (positive : 0 < n) (below : n < 10 ^ k - 1) (shared : ¬ Nat.Coprime n 10) :
    ∃ m < (10 ^ (9 * k) - 1) / 9, 0 < m ∧ n ∣ m ∧ ∀ digit ∈ Nat.digits 10 m, digit = 0 ∨ digit = 1 := by
  apply transfer positive shared
  intro core exponent pos cop ep order
  have minPower : 2 * core ≤ 2 ^ exponent * core := by
    apply Nat.mul_le_mul_right
    simpa using Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (show 1 ≤ exponent from ep)
  have cap := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 10) small
  norm_num at cap
  exact smallCores pos cop (by omega) k exponent ep (order.trans_lt below)

theorem stripTwos (exponent word : ℕ) (positive : 0 < word) (evenPower : 2 ^ exponent ∣ word)
    (binary : ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1) :
    ∃ coreWord : ℕ, 0 < coreWord ∧ word = 10 ^ exponent * coreWord ∧
      ∀ digit ∈ Nat.digits 10 coreWord, digit = 0 ∨ digit = 1 := by
  induction exponent generalizing word with
  | zero => exact ⟨word, positive, by simp, binary⟩
  | succ exponent recur =>
    have even : 2 ∣ word := (dvd_pow_self 2 (Nat.succ_ne_zero exponent)).trans evenPower
    have form := Nat.digits_def' (by decide : 1 < 10) positive
    have units := binary (word % 10) (by rw [form]; simp)
    have tens : word = 10 * (word / 10) := by have := Nat.mod_add_div word 10; omega
    have coreDiv : 2 ^ exponent ∣ word / 10 := by
      apply ((by decide : Nat.Coprime 2 5).pow_left exponent).dvd_of_dvd_mul_left
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rw [pow_succ'] at evenPower
      simpa only [← Nat.mul_assoc, show (2 : ℕ) * 5 = 10 by decide, ← tens] using evenPower
    obtain ⟨coreWord, pos, eq, good⟩ := recur (word / 10) (by omega) coreDiv (fun digit member => binary digit (by rw [form]; exact List.mem_cons_of_mem _ member))
    exact ⟨coreWord, pos, by calc word = 10 * (word / 10) := tens
                                  _ = 10 ^ (exponent + 1) * coreWord := by rw [eq, pow_succ']; ring, good⟩

private theorem requiredPrefix (all : OMA.R_OeisA4290_conjecture_R1.H2) {k core exponent : ℕ}
    (positive : 0 < core) (cop : Nat.Coprime core 10) (shift : 0 < exponent) (room : exponent ≤ 9 * k)
    (eligible : 2 ^ exponent * core < 10 ^ k - 1) :
    ∃ word < 10 ^ (9 * k - exponent), 0 < word ∧ core ∣ word ∧ ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1 := by
  have two : 2 ∣ 2 ^ exponent * core := dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.ne_of_gt shift)) core
  have shared : ¬ Nat.Coprime (2 ^ exponent * core) 10 := by
    intro free
    have unit := Nat.dvd_gcd two (by decide : 2 ∣ 10)
    rw [free] at unit
    norm_num at unit
  obtain ⟨witness, short, wp, multiple, digits⟩ := all k _ (by positivity) eligible shared
  obtain ⟨word, wp', eq, binary⟩ := stripTwos exponent witness wp ((Nat.dvd_mul_right _ _).trans multiple) digits
  have coreDvd : core ∣ witness := (Nat.dvd_mul_left _ _).trans multiple
  rw [eq] at coreDvd short
  have bound := short.trans_le ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have regroup : (10 : ℕ) ^ (9 * k) = 10 ^ exponent * 10 ^ (9 * k - exponent) := by rw [← pow_add]; congr 1; omega
  rw [regroup] at bound
  exact ⟨word, Nat.lt_of_mul_lt_mul_left bound, wp', (cop.pow_right exponent).dvd_of_dvd_mul_left coreDvd, binary⟩

def H1 : Prop :=
  ∀ k core exponent : ℕ, 5 ≤ k → 0 < core → Nat.Coprime core 10 → 10 ^ (k - 1) - 1 ≤ 2 * core →
    core < 10 ^ (k - 1) → 3 ≤ exponent → exponent ≤ 4 →
    2 ^ exponent * core < 10 ^ k - 1 → 10 ^ k - 1 ≤ 2 ^ (exponent + 1) * core →
    ∃ word < 10 ^ (9 * k - exponent), 0 < word ∧ core ∣ word ∧ ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1

def H2 : Prop :=
  ∀ k core exponent : ℕ, 5 ≤ k → 0 < core → Nat.Coprime core 10 → 10 ^ (k - 1) - 1 ≤ 2 * core →
    10 ^ (k - 1) ≤ core → 1 ≤ exponent → exponent ≤ 3 →
    2 ^ exponent * core < 10 ^ k - 1 → 10 ^ k - 1 ≤ 2 ^ (exponent + 1) * core →
    ∃ word < 10 ^ (9 * k - exponent), 0 < word ∧ core ∣ word ∧ ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1

theorem main : H1 → H2 → OMA.R_OeisA4290_conjecture_R1.H2 := by
  intro shortCore longCore k n positive below shared
  apply transfer positive shared
  intro core exponent pos cop shift order
  apply propagateCritical pos _ k exponent shift (order.trans_lt below)
  intro test amount nonzero first amountPos four eligible maximal
  have minPower : 2 * core ≤ 2 ^ amount * core := by
    apply Nat.mul_le_mul_right
    simpa using Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) amountPos
  by_cases tiny : test ≤ 4
  · have cap := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 10) tiny
    norm_num at cap
    exact smallCores pos cop (by omega) test amount amountPos eligible
  have unfoldPower : (10 : ℕ) ^ test = 10 ^ (test - 1) * 10 := by
    conv_lhs => rw [show test = (test - 1) + 1 by omega, pow_succ]
  by_cases thin : core < 10 ^ (test - 1)
  · have triple : 3 ≤ amount := by
      by_contra! small
      have power := Nat.mul_le_mul_right core (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (show amount + 1 ≤ 3 by omega))
      norm_num at power
      omega
    exact shortCore test core amount (by omega) pos cop first thin triple four eligible maximal
  · have triple : amount ≤ 3 := by
      by_contra! big
      have power := Nat.mul_le_mul_right core (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (show 4 ≤ amount by omega))
      norm_num at power
      omega
    exact longCore test core amount (by omega) pos cop first (by omega) amountPos triple eligible maximal

theorem criticalCasesNecessary (all : OMA.R_OeisA4290_conjecture_R1.H2) : H1 ∧ H2 := by
  constructor <;> intro k core exponent five pos cop _first _side lower upper eligible _maximal <;>
    exact requiredPrefix all pos cop (by omega) (by omega) eligible

end OMA.R_OeisA4290_conjecture_R1_H2_R2
