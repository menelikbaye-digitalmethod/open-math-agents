import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1_H2_R2

/-! A parity sieve with a verified finite prime table and rational geometric tail. -/

open Finset
open scoped BigOperators

namespace PrimitiveArithmetic

private def scale : ℕ := 100000000

def base (p : ℕ) : ℕ := p * 4 ^ Nat.log 3 p

private def smallTable : Array (Array ℕ) := #[
  #[0, 0, 0, 19078571, 0, 13572089, 0, 10844961, 0, 0, 0, 3184136, 0, 2848554, 0, 0, 0, 2382068, 0, 2211826, 0, 0, 0, 1947309, 0, 0, 0, 0, 0, 662138, 0, 633343, 0, 0, 0, 0, 0, 562876, 0, 0, 0, 525643, 0, 509215, 0, 0, 0, 479898, 0, 0, 0, 0, 0, 442959, 0, 0, 0, 0, 0, 412394, 0, 403330, 0, 0],
  #[0, 0, 0, 378876, 0, 0, 0, 364509, 0, 357821, 0, 0, 0, 0, 0, 339466, 0, 0, 0, 130354, 0, 0, 0, 0, 0, 124427, 0, 0, 0, 0, 0, 0, 0, 117488, 0, 0, 0, 114365, 0, 112880, 0, 0, 0, 110049, 0, 108699, 0, 0, 0, 106118, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 98169],
  #[0, 0, 0, 96160, 0, 0, 0, 0, 0, 93332, 0, 92434, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88251, 0, 87470, 0, 0, 0, 0, 0, 85227, 0, 0, 0, 0, 0, 83122, 0, 0, 0, 81790, 0, 0, 0, 0, 0, 79887, 0, 0, 0, 0, 0, 78092, 0, 77516, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74786],
  #[0, 74269, 0, 0, 0, 73260, 0, 72768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 69982, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67449, 0, 0, 0, 66654, 0, 66265, 0, 0, 0, 65505, 0, 0, 0, 0, 0, 64404, 0, 64047, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24738, 0, 0, 0, 0],
  #[0, 24351, 0, 0, 0, 0, 0, 23979, 0, 0, 0, 0, 0, 23622, 0, 23505, 0, 0, 0, 0, 0, 23164, 0, 0, 0, 22944, 0, 22836, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22313, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21630, 0, 0, 0, 21444, 0, 21352, 0, 0, 0, 21172, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20571, 0, 0, 0, 0, 0, 20326, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19934, 0, 19858, 0, 0, 0, 19707, 0, 0, 0, 0, 0, 19487, 0, 0, 0, 0, 0, 0, 0, 19203, 0, 0, 0, 0, 0, 18996, 0, 0, 0, 0, 0, 18795, 0, 0, 0, 18664],
  #[0, 0, 0, 0, 0, 18472, 0, 0, 0, 0, 0, 0, 0, 18223, 0, 0, 0, 18102, 0, 0, 0, 0, 0, 0, 0, 17865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17579, 0, 17524, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17252, 0, 17198, 0, 0, 0, 0, 0, 17041, 0, 0, 0, 16939, 0, 0, 0, 0],
  #[0, 16787, 0, 0, 0, 0, 0, 0, 0, 16591, 0, 0, 0, 16495, 0, 16447, 0, 0, 0, 16353, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16079, 0, 0, 0, 0, 0, 0, 0, 15902, 0, 0, 0, 15816, 0, 0, 0, 0, 0, 0, 0, 15646, 0, 0, 0, 15563, 0, 0, 0, 0, 0, 15441, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 15203, 0, 15164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14826, 0, 0, 0, 0, 0, 14717, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14540, 0, 0, 0, 0, 0, 14437, 0, 0, 0, 0, 0, 14335, 0, 14302, 0, 0, 0, 0],
  #[0, 14202, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14041, 0, 0, 0, 0, 0, 13946, 0, 0, 0, 0, 0, 13853, 0, 13822, 0, 0, 0, 0, 0, 13731, 0, 0, 0, 0, 0, 13641, 0, 0, 0, 13582, 0, 13553, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13380, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 13241, 0, 13213, 0, 0, 0, 13159, 0, 0, 0, 0, 0, 13078, 0, 0, 0, 0, 0, 12998, 0, 12972, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12818, 0, 0, 0, 12767, 0, 0, 0, 0, 0, 12692, 0, 0, 0, 0, 0, 0, 0, 12594, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12474, 0, 0],
  #[0, 0, 0, 0, 0, 12380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12265, 0, 0, 0, 0, 0, 0, 0, 12175, 0, 0, 0, 0, 0, 4805, 0, 0, 0, 0, 0, 4779, 0, 0, 0, 4762, 0, 0, 0, 0, 0, 0, 0, 4728, 0, 0, 0, 0, 0, 4703, 0, 0, 0, 4687, 0, 0, 0, 0, 0, 0],
  #[0, 4654, 0, 0, 0, 4638, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4583, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4545, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4500, 0, 4492, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4456, 0, 4448, 0, 0, 0, 4434, 0, 4427, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 4392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4344, 0, 0, 0, 4330, 0, 4323, 0, 0, 0, 4310, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4264, 0, 0, 0, 4251, 0, 4245, 0, 0, 0, 4232, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4169, 0, 0, 0, 4157, 0, 0, 0, 0, 0, 0, 0, 4133, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4103, 0, 0, 0, 0, 0, 0, 0, 4080, 0, 0, 0, 4068, 0, 0, 0, 0, 0, 4051, 0, 0, 0, 0, 0, 4034, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 3995, 0, 0, 0, 3984, 0, 0, 0, 0, 0, 3968, 0, 0, 0, 0, 0, 3952, 0, 0, 0, 0, 0, 0, 0, 3930, 0, 0, 0, 0, 0, 3915, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3883, 0, 0, 0, 3873, 0, 0, 0, 0, 0, 3858, 0, 3853, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 3828, 0, 3823, 0, 0, 0, 0, 0, 3808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3784, 0, 3779, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3756, 0, 3751, 0, 0, 0, 0, 0, 3737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3695],
  #[0, 0, 0, 3686, 0, 3682, 0, 0, 0, 3673, 0, 0, 0, 0, 0, 3660, 0, 0, 0, 0, 0, 3646, 0, 0, 0, 0, 0, 0, 0, 3629, 0, 0, 0, 0, 0, 3616, 0, 0, 0, 0, 0, 3603, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3557],
  #[0, 3553, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3533, 0, 0, 0, 0, 0, 0, 0, 3517, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3497, 0, 0, 0, 0, 0, 3485, 0, 0, 0, 0, 0, 3473, 0, 0, 0, 0, 0, 0, 0, 3458, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3435, 0, 0],
  #[0, 3427, 0, 0, 0, 0, 0, 3416, 0, 0, 0, 0, 0, 3405, 0, 3401, 0, 0, 0, 0, 0, 3390, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3369, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3351, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3319, 0, 3316],
  #[0, 0, 0, 3309, 0, 0, 0, 0, 0, 3299, 0, 3295, 0, 0, 0, 0, 0, 3285, 0, 0, 0, 3278, 0, 3275, 0, 0, 0, 3268, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3248, 0, 3245, 0, 0, 0, 0, 0, 3235, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3181, 0, 0, 0, 0, 0, 3172, 0, 0, 0, 0, 0, 3163, 0, 0, 0, 0, 0, 0, 0, 3150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3123, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 3109, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3088, 0, 0, 0, 3082, 0, 3079, 0, 0, 0, 3074, 0, 0, 0, 0, 0, 3065, 0, 0, 0, 0, 0, 0, 0, 3054, 0, 0, 0, 3048, 0, 3045, 0, 0, 0, 0, 0, 3037, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3021],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 3007, 0, 3004, 0, 0, 0, 2999, 0, 2996, 0, 0, 0, 2991, 0, 0, 0, 0, 0, 2983, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2967, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2951, 0, 0, 0, 0, 0, 0, 0, 2941, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 2926, 0, 0, 0, 0, 0, 2918, 0, 0, 0, 2913, 0, 0, 0, 0, 0, 2906, 0, 0, 0, 0, 0, 0, 0, 2896, 0, 0, 0, 2891, 0, 0, 0, 0, 0, 0, 0, 2881, 0, 0, 0, 2876, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2860, 0, 0],
  #[0, 2855, 0, 0, 0, 0, 0, 2848, 0, 2845, 0, 0, 0, 2841, 0, 0, 0, 0, 0, 2834, 0, 2831, 0, 0, 0, 0, 0, 2824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2813, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2790, 0, 0, 0, 0, 0, 2783],
  #[0, 0, 0, 2779, 0, 2777, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2750, 0, 0, 0, 2746, 0, 2744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2733, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2721, 0, 2718, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 2708, 0, 0, 0, 0, 0, 0, 0, 2700, 0, 0, 0, 0, 0, 2693, 0, 0, 0, 0, 0, 2687, 0, 0, 0, 0, 0, 2681, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2663, 0, 0, 0, 0, 0, 2657, 0, 0, 0, 2653, 0, 2651, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2639, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2630, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2618, 0, 0, 0, 0, 0, 0, 0, 2610, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2595, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 2582, 0, 0, 0, 0, 0, 2577, 0, 0, 0, 2573, 0, 2571, 0, 0, 0, 2568, 0, 2566, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2557, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2546, 0, 0, 0, 0, 0, 2541, 0, 0, 0, 0, 0, 2535, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2520, 0, 2518, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2504, 0, 2502, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2484, 0, 0, 0, 0, 0, 2479, 0, 0, 0, 0],
  #[0, 0, 0, 2472, 0, 0, 0, 0, 0, 2467, 0, 0, 0, 2464, 0, 2462, 0, 0, 0, 2459, 0, 0, 0, 0, 0, 0, 0, 2452, 0, 0, 0, 0, 0, 2447, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2439, 0, 2438, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2430, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 2419, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2411, 0, 0, 0, 0, 0, 2406, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2397, 0, 2395, 0, 0, 0, 2392, 0, 2391, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2383, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2374],
  #[0, 2373, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2361, 0, 2359, 0, 0, 0, 0, 0, 2355, 0, 0, 0, 2352, 0, 2351, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2343, 0, 0, 0, 0, 0, 0, 0, 2337, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 2325, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def rounded (p : ℕ) : ℕ := (smallTable[p / 64]?.getD #[])[p % 64]?.getD 0

private def factorTable : Array (Array ℕ) := #[
  #[0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3],
  #[2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0],
  #[2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0],
  #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 11, 2, 3],
  #[2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 11],
  #[2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0],
  #[2, 5, 2, 3, 2, 0, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3],
  #[2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7],
  #[2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 19, 2, 7, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5],
  #[2, 0, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 19, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3],
  #[2, 0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2, 19],
  #[2, 3, 2, 7, 2, 0, 2, 3, 2, 23, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 13],
  #[2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 13, 2, 3, 2, 0, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3],
  #[2, 7, 2, 5, 2, 3, 2, 0, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 19, 2, 5],
  #[2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 23, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7],
  #[2, 31, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 23, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3],
  #[2, 5, 2, 13, 2, 3, 2, 0, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 0],
  #[2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 19, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 0],
  #[2, 0, 2, 3, 2, 13, 2, 19, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 29, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3],
  #[2, 0, 2, 23, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2, 0, 2, 0],
  #[2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17],
  #[2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 0, 2, 29, 2, 3, 2, 0, 2, 37, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 0, 2, 3, 2, 23, 2, 5, 2, 3],
  #[2, 0, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 31, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 0],
  #[2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 17, 2, 3, 2, 37, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5],
  #[2, 29, 2, 3, 2, 23, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 0, 2, 3],
  #[2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 23, 2, 3, 2, 0, 2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 0],
  #[2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 13, 2, 5, 2, 3, 2, 0, 2, 29, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11],
  #[2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 37, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 41, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3],
  #[2, 11, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 7, 2, 3, 2, 23, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 31, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2, 0, 2, 43, 2, 3, 2, 17, 2, 5],
  #[2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 23, 2, 3, 2, 0, 2, 5, 2, 3, 2, 19],
  #[2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2, 0, 2, 0, 2, 3, 2, 13, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3],
  #[2, 5, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 43, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 23],
  #[2, 3, 2, 7, 2, 0, 2, 3, 2, 11, 2, 29, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 31, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0],
  #[2, 0, 2, 3, 2, 29, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 17, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 13, 2, 41, 2, 3],
  #[2, 7, 2, 0, 2, 3, 2, 37, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 31, 2, 0, 2, 3, 2, 0, 2, 47, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 23, 2, 7, 2, 3, 2, 0, 2, 0]
]

private def smallFactor (p : ℕ) : ℕ := (factorTable[p / 64]?.getD #[])[p % 64]?.getD 0

private def RowValid (q : ℕ) : Prop :=
  ∀ i : Fin 64, let p := q * 64 + i.val
    2 < p → p < 2187 → (scale ^ 3 ≤ rounded p ^ 3 * base p ^ 2 ∨
      (1 < smallFactor p ∧ smallFactor p < p ∧ p % smallFactor p = 0))

private instance (q : ℕ) : Decidable (RowValid q) := by unfold RowValid; infer_instance

private theorem checked_0 : RowValid 0 := by decide +kernel
private theorem checked_1 : RowValid 1 := by decide +kernel
private theorem checked_2 : RowValid 2 := by decide +kernel
private theorem checked_3 : RowValid 3 := by decide +kernel
private theorem checked_4 : RowValid 4 := by decide +kernel
private theorem checked_5 : RowValid 5 := by decide +kernel
private theorem checked_6 : RowValid 6 := by decide +kernel
private theorem checked_7 : RowValid 7 := by decide +kernel
private theorem checked_8 : RowValid 8 := by decide +kernel
private theorem checked_9 : RowValid 9 := by decide +kernel
private theorem checked_10 : RowValid 10 := by decide +kernel
private theorem checked_11 : RowValid 11 := by decide +kernel
private theorem checked_12 : RowValid 12 := by decide +kernel
private theorem checked_13 : RowValid 13 := by decide +kernel
private theorem checked_14 : RowValid 14 := by decide +kernel
private theorem checked_15 : RowValid 15 := by decide +kernel
private theorem checked_16 : RowValid 16 := by decide +kernel
private theorem checked_17 : RowValid 17 := by decide +kernel
private theorem checked_18 : RowValid 18 := by decide +kernel
private theorem checked_19 : RowValid 19 := by decide +kernel
private theorem checked_20 : RowValid 20 := by decide +kernel
private theorem checked_21 : RowValid 21 := by decide +kernel
private theorem checked_22 : RowValid 22 := by decide +kernel
private theorem checked_23 : RowValid 23 := by decide +kernel
private theorem checked_24 : RowValid 24 := by decide +kernel
private theorem checked_25 : RowValid 25 := by decide +kernel
private theorem checked_26 : RowValid 26 := by decide +kernel
private theorem checked_27 : RowValid 27 := by decide +kernel
private theorem checked_28 : RowValid 28 := by decide +kernel
private theorem checked_29 : RowValid 29 := by decide +kernel
private theorem checked_30 : RowValid 30 := by decide +kernel
private theorem checked_31 : RowValid 31 := by decide +kernel
private theorem checked_32 : RowValid 32 := by decide +kernel
private theorem checked_33 : RowValid 33 := by decide +kernel
private theorem checked_34 : RowValid 34 := by decide +kernel

private theorem rowValid (q : ℕ) (hq : q < 35) : RowValid q := by
  interval_cases q
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
  · exact checked_17
  · exact checked_18
  · exact checked_19
  · exact checked_20
  · exact checked_21
  · exact checked_22
  · exact checked_23
  · exact checked_24
  · exact checked_25
  · exact checked_26
  · exact checked_27
  · exact checked_28
  · exact checked_29
  · exact checked_30
  · exact checked_31
  · exact checked_32
  · exact checked_33
  · exact checked_34

private theorem small_cert {p : ℕ} (hp : p.Prime) (hodd : 2 < p) (hlt : p < 2187) :
    scale ^ 3 ≤ rounded p ^ 3 * base p ^ 2 := by
  have he : p / 64 * 64 + p % 64 = p := by omega
  have h := rowValid (p / 64) (by omega) ⟨p % 64, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  rw [he] at h
  rcases h hodd hlt with hgood | ⟨h₁, h₂, h₃⟩
  · exact hgood
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h₃) with he | he <;> omega

private theorem splitWeight (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ p ∈ Ico a c, rounded p) =
      (∑ p ∈ Ico a b, rounded p) + ∑ p ∈ Ico b c, rounded p := by
  have heq : Ico a b ∪ Ico b c = Ico a c := by
    ext x
    simp only [mem_union, mem_Ico]
    omega
  have hd : Disjoint (Ico a b) (Ico b c) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [mem_Ico] at hx hy
    omega
  rw [← heq, Finset.sum_union hd]

private theorem sum_0 : ∑ p ∈ Ico 3 64, rounded p = 60701310 := by decide +kernel
private theorem sum_1 : ∑ p ∈ Ico 64 128, rounded p = 2463221 := by decide +kernel
private theorem sum_2 : ∑ p ∈ Ico 128 192, rounded p = 1018067 := by decide +kernel
private theorem sum_3 : ∑ p ∈ Ico 192 256, rounded p = 709341 := by decide +kernel
private theorem sum_4 : ∑ p ∈ Ico 256 320, rounded p = 272312 := by decide +kernel
private theorem sum_5 : ∑ p ∈ Ico 320 384, rounded p = 195541 := by decide +kernel
private theorem sum_6 : ∑ p ∈ Ico 384 448, rounded p = 176195 := by decide +kernel
private theorem sum_7 : ∑ p ∈ Ico 448 512, rounded p = 177120 := by decide +kernel
private theorem sum_8 : ∑ p ∈ Ico 512 576, rounded p = 117524 := by decide +kernel
private theorem sum_9 : ∑ p ∈ Ico 576 640, rounded p = 137751 := by decide +kernel
private theorem sum_10 : ∑ p ∈ Ico 640 704, rounded p = 142006 := by decide +kernel
private theorem sum_11 : ∑ p ∈ Ico 704 768, rounded p = 65284 := by decide +kernel
private theorem sum_12 : ∑ p ∈ Ico 768 832, rounded p = 45177 := by decide +kernel
private theorem sum_13 : ∑ p ∈ Ico 832 896, rounded p = 38691 := by decide +kernel
private theorem sum_14 : ∑ p ∈ Ico 896 960, rounded p = 32795 := by decide +kernel
private theorem sum_15 : ∑ p ∈ Ico 960 1024, rounded p = 39211 := by decide +kernel
private theorem sum_16 : ∑ p ∈ Ico 1024 1088, rounded p = 33961 := by decide +kernel
private theorem sum_17 : ∑ p ∈ Ico 1088 1152, rounded p = 32752 := by decide +kernel
private theorem sum_18 : ∑ p ∈ Ico 1152 1216, rounded p = 27951 := by decide +kernel
private theorem sum_19 : ∑ p ∈ Ico 1216 1280, rounded p = 30394 := by decide +kernel
private theorem sum_20 : ∑ p ∈ Ico 1280 1344, rounded p = 32737 := by decide +kernel
private theorem sum_21 : ∑ p ∈ Ico 1344 1408, rounded p = 15789 := by decide +kernel
private theorem sum_22 : ∑ p ∈ Ico 1408 1472, rounded p = 33702 := by decide +kernel
private theorem sum_23 : ∑ p ∈ Ico 1472 1536, rounded p = 26839 := by decide +kernel
private theorem sum_24 : ∑ p ∈ Ico 1536 1600, rounded p = 26067 := by decide +kernel
private theorem sum_25 : ∑ p ∈ Ico 1600 1664, rounded p = 28264 := by decide +kernel
private theorem sum_26 : ∑ p ∈ Ico 1664 1728, rounded p = 21968 := by decide +kernel
private theorem sum_27 : ∑ p ∈ Ico 1728 1792, rounded p = 24093 := by decide +kernel
private theorem sum_28 : ∑ p ∈ Ico 1792 1856, rounded p = 13092 := by decide +kernel
private theorem sum_29 : ∑ p ∈ Ico 1856 1920, rounded p = 25616 := by decide +kernel
private theorem sum_30 : ∑ p ∈ Ico 1920 1984, rounded p = 15007 := by decide +kernel
private theorem sum_31 : ∑ p ∈ Ico 1984 2048, rounded p = 24530 := by decide +kernel
private theorem sum_32 : ∑ p ∈ Ico 2048 2112, rounded p = 21568 := by decide +kernel
private theorem sum_33 : ∑ p ∈ Ico 2112 2176, rounded p = 18831 := by decide +kernel
private theorem sum_34 : ∑ p ∈ Ico 2176 2187, rounded p = 2325 := by decide +kernel

private theorem total_sum : ∑ p ∈ Ico 3 2187, rounded p = 66787032 := by
  rw [splitWeight 3 64 2187 (by decide) (by decide), sum_0]
  rw [splitWeight 64 128 2187 (by decide) (by decide), sum_1]
  rw [splitWeight 128 192 2187 (by decide) (by decide), sum_2]
  rw [splitWeight 192 256 2187 (by decide) (by decide), sum_3]
  rw [splitWeight 256 320 2187 (by decide) (by decide), sum_4]
  rw [splitWeight 320 384 2187 (by decide) (by decide), sum_5]
  rw [splitWeight 384 448 2187 (by decide) (by decide), sum_6]
  rw [splitWeight 448 512 2187 (by decide) (by decide), sum_7]
  rw [splitWeight 512 576 2187 (by decide) (by decide), sum_8]
  rw [splitWeight 576 640 2187 (by decide) (by decide), sum_9]
  rw [splitWeight 640 704 2187 (by decide) (by decide), sum_10]
  rw [splitWeight 704 768 2187 (by decide) (by decide), sum_11]
  rw [splitWeight 768 832 2187 (by decide) (by decide), sum_12]
  rw [splitWeight 832 896 2187 (by decide) (by decide), sum_13]
  rw [splitWeight 896 960 2187 (by decide) (by decide), sum_14]
  rw [splitWeight 960 1024 2187 (by decide) (by decide), sum_15]
  rw [splitWeight 1024 1088 2187 (by decide) (by decide), sum_16]
  rw [splitWeight 1088 1152 2187 (by decide) (by decide), sum_17]
  rw [splitWeight 1152 1216 2187 (by decide) (by decide), sum_18]
  rw [splitWeight 1216 1280 2187 (by decide) (by decide), sum_19]
  rw [splitWeight 1280 1344 2187 (by decide) (by decide), sum_20]
  rw [splitWeight 1344 1408 2187 (by decide) (by decide), sum_21]
  rw [splitWeight 1408 1472 2187 (by decide) (by decide), sum_22]
  rw [splitWeight 1472 1536 2187 (by decide) (by decide), sum_23]
  rw [splitWeight 1536 1600 2187 (by decide) (by decide), sum_24]
  rw [splitWeight 1600 1664 2187 (by decide) (by decide), sum_25]
  rw [splitWeight 1664 1728 2187 (by decide) (by decide), sum_26]
  rw [splitWeight 1728 1792 2187 (by decide) (by decide), sum_27]
  rw [splitWeight 1792 1856 2187 (by decide) (by decide), sum_28]
  rw [splitWeight 1856 1920 2187 (by decide) (by decide), sum_29]
  rw [splitWeight 1920 1984 2187 (by decide) (by decide), sum_30]
  rw [splitWeight 1984 2048 2187 (by decide) (by decide), sum_31]
  rw [splitWeight 2048 2112 2187 (by decide) (by decide), sum_32]
  rw [splitWeight 2112 2176 2187 (by decide) (by decide), sum_33]
  rw [sum_34]

private theorem small_sum :
    ∑ p ∈ (Ico 3 2187).filter Nat.Prime, rounded p ≤ 66787032 := by
  calc
    _ ≤ ∑ p ∈ Ico 3 2187, rounded p :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 66787032 := total_sum

/-- Square upper bounds before paying for the last point of each progression. -/
def weight (p : ℕ) : ℚ :=
  if p < 2187 then (rounded p : ℚ) / (scale : ℚ)
  else
    let k := Nat.log 3 p
    (23 / 120 : ℚ)^k * if p < 2 * 3 ^ k then 1 else 2 / 3

theorem weight_nonneg (p : ℕ) : 0 ≤ weight p := by
  unfold weight
  split <;> positivity

private theorem base_pos {p : ℕ} (hp : 0 < p) : (0 : ℚ) < (base p : ℚ) := by
  unfold base
  positivity

private theorem weight_cube {p : ℕ} (hp : p.Prime) (_hodd : 2 < p) :
    (1 : ℚ) ≤ weight p ^ 3 * (base p : ℚ) ^ 2 := by
  unfold weight
  split
  next hs =>
    have hc := small_cert hp _hodd hs
    have hq : (scale : ℚ)^3 ≤ (rounded p : ℚ)^3 * (base p : ℚ)^2 := by exact_mod_cast hc
    rw [div_pow, div_mul_eq_mul_div]
    exact (le_div_iff₀ (by unfold scale; positivity)).mpr (by simpa using hq)
  next hs =>
    let k := Nat.log 3 p
    have hlo : 3 ^ k ≤ p := Nat.pow_log_le_self 3 (by omega)
    have hb : 12 ^ k ≤ base p := by
      rw [show (12:ℕ) = 3 * 4 by decide, mul_pow]
      exact Nat.mul_le_mul_right _ hlo
    have hc : (1 : ℚ) ≤ ((23 / 120 : ℚ)^3 * (12 : ℚ)^2)^k :=
      one_le_pow₀ (by norm_num)
    have hm : (1 : ℚ) ≤ ((23 / 120 : ℚ)^k)^3 * ((12 : ℚ)^k)^2 := by
      simpa only [mul_pow, ← pow_mul, Nat.mul_comm] using hc
    change (1 : ℚ) ≤ ((23 / 120 : ℚ)^k * (if p < 2 * 3 ^ k then 1 else 2 / 3))^3 * (base p : ℚ)^2
    split
    next h =>
      have hb' : (12 : ℚ)^k ≤ (base p : ℚ) := by exact_mod_cast hb
      simp only [mul_one]
      exact hm.trans (by gcongr)
    next h =>
      have hs : 2 * 12 ^ k ≤ base p := by
        rw [show (12:ℕ) = 3 * 4 by decide, mul_pow, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.le_of_not_gt h)
      have hs' : (2 : ℚ) * (12 : ℚ)^k ≤ (base p : ℚ) := by exact_mod_cast hs
      calc
        _ ≤ ((23 / 120 : ℚ)^k)^3 * ((12 : ℚ)^k)^2 := hm
        _ ≤ ((23 / 120 : ℚ)^k * (2 / 3))^3 * ((2 : ℚ) * (12 : ℚ)^k)^2 := by
          rw [mul_pow, mul_pow]
          nlinarith only [mul_nonneg (show (0 : ℚ) ≤ ((23 / 120 : ℚ)^k)^3 by positivity)
            (show (0 : ℚ) ≤ ((12 : ℚ)^k)^2 by positivity)]
        _ ≤ _ := by gcongr

theorem sq_le_weight {p : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (u : ℚ) (hu : 0 ≤ u) (hc : u^3 * (base p : ℚ) ≤ 1) :
    u^2 ≤ weight p := by
  have hw := weight_cube hp hodd
  have hb := base_pos hp.pos
  have hh : (u^2)^3 * (base p : ℚ)^2 ≤ 1 := by
    calc
      _ = (u^3 * (base p : ℚ))^2 := by ring
      _ ≤ (1 : ℚ)^2 := by gcongr
      _ = 1 := by norm_num
  by_contra! h
  have hlt : weight p ^ 3 < (u^2)^3 :=
    pow_lt_pow_left₀ h (weight_nonneg _) (by decide)
  exact (not_lt_of_ge hh) (hw.trans_lt (mul_lt_mul_of_pos_right hlt (by positivity)))

private def wheel : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

private theorem residue_cert : ∀ x : Fin 30, x.val.Coprime 30 → x.val ∈ wheel := by
  decide

private theorem prime_residue {p : ℕ} (hp : p.Prime) (hlarge : 30 < p) :
    p % 30 ∈ wheel := by
  have hc : p.Coprime 30 :=
    hp.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt hlarge) (Nat.le_of_dvd (by decide) h)
  exact residue_cert ⟨p % 30, Nat.mod_lt _ (by decide)⟩ ((ZMod.coprime_mod_iff_coprime _ _).mpr hc)

private theorem wheel_count (F : Finset ℕ) (a m : ℕ)
    (hF : ∀ x ∈ F, a ≤ x ∧ x < a + m ∧ x % 30 ∈ wheel) :
    (F.card : ℚ) ≤ (4 / 15 : ℚ) * m + 8 := by
  have hinj : F.card ≤ ((range (m / 30 + 1)) ×ˢ wheel).card := by
    apply Finset.card_le_card_of_injOn (fun x => ((x - a) / 30, x % 30))
    · intro x hx
      obtain ⟨hl, hr, hw⟩ := hF x hx
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_range.mpr (by change (x-a)/30 < m/30+1; omega), hw⟩
    · intro x hx y hy he
      obtain ⟨hlx, _, _⟩ := hF x hx
      obtain ⟨hly, _, _⟩ := hF y hy
      have h₁ : (x - a) / 30 = (y - a) / 30 := congrArg Prod.fst he
      have h₂ : x % 30 = y % 30 := congrArg Prod.snd he
      omega
  have hnat : F.card ≤ (m / 30 + 1) * 8 := by
    simpa [wheel, Finset.card_product] using hinj
  have hm : (30 : ℚ) * (m / 30 : ℕ) ≤ m := by
    exact_mod_cast (by simpa [Nat.mul_comm] using Nat.div_mul_le_self m 30 : 30 * (m / 30) ≤ m)
  have hcast : (F.card : ℚ) ≤ ((m / 30 : ℕ) + 1 : ℚ) * 8 := by exact_mod_cast hnat
  linarith

private theorem band (k : ℕ) (hk : 7 ≤ k) (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime ∧ Nat.log 3 p = k) :
    ∑ p ∈ F, weight p ≤ (4 / 9 : ℚ) * (23 / 40 : ℚ)^k + (40 / 3 : ℚ) * (1 / 5 : ℚ)^k := by
  let a : ℕ := 3^k
  have ha : 2187 ≤ a := by
    exact (show (2187 : ℕ) = 3^7 by decide).le.trans (Nat.pow_le_pow_right (by decide) hk)
  have hlim (p : ℕ) (hp : p ∈ F) : a ≤ p ∧ p < 3 * a ∧ p % 30 ∈ wheel := by
    obtain ⟨hp', hl⟩ := hF p hp
    have hlo : a ≤ p := by simpa [a, hl] using Nat.pow_log_le_self 3 hp'.ne_zero
    have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
    rw [hl, pow_succ, mul_comm] at hhi
    exact ⟨hlo, hhi, prime_residue hp' (by omega)⟩
  let F₁ := F.filter (fun p => p < 2 * a)
  let F₂ := F.filter (fun p => ¬ p < 2 * a)
  have h₁ : (F₁.card : ℚ) ≤ (4 / 15 : ℚ) * a + 8 := by
    apply wheel_count F₁ a a
    intro p hp
    obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl, _, hw⟩ := hlim p hm
    exact ⟨hl, by omega, hw⟩
  have h₂ : (F₂.card : ℚ) ≤ (4 / 15 : ℚ) * a + 8 := by
    apply wheel_count F₂ (2*a) a
    intro p hp
    obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hr, hw⟩ := hlim p hm
    exact ⟨by omega, by omega, hw⟩
  let w := (23 / 120 : ℚ)^k
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have sum₁ : ∑ p ∈ F₁, weight p = F₁.card * w := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hpF, hp'⟩ := Finset.mem_filter.mp hp
    have h : ¬ p < 2187 := by have := (hlim p hpF).1; omega
    simp [weight, h, (hF p hpF).2, w, show p < 2 * 3 ^ k from hp']
  have sum₂ : ∑ p ∈ F₂, weight p = F₂.card * (w * (2 / 3)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hpF, hp'⟩ := Finset.mem_filter.mp hp
    have h : ¬ p < 2187 := by have := (hlim p hpF).1; omega
    simp [weight, h, (hF p hpF).2, w, show ¬ p < 2 * 3 ^ k from hp']
  have hpw : (a : ℚ) * w = (23 / 40 : ℚ)^k := by
    dsimp [a, w]
    push_cast
    rw [← mul_pow]
    norm_num
  have hwr : w ≤ (1 / 5 : ℚ)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [← Finset.sum_filter_add_sum_filter_not F (fun p => p < 2 * a) weight]
  change (∑ p ∈ F₁, weight p) + (∑ p ∈ F₂, weight p) ≤ _
  rw [sum₁, sum₂]
  calc
    _ ≤ ((4 / 15 : ℚ) * a + 8) * w + ((4 / 15 : ℚ) * a + 8) * (w * (2 / 3)) := by gcongr
    _ = (4 / 9 : ℚ) * ((a : ℚ) * w) + (40 / 3 : ℚ) * w := by ring
    _ ≤ _ := by rw [hpw]; gcongr

private theorem geometric {q : ℚ} (h₀ : 0 ≤ q) (h₁ : q < 1) {K : ℕ} (hK : 7 ≤ K) :
    ∑ k ∈ Ico 7 K, q ^ k ≤ q ^ 7 / (1 - q) := by
  apply (le_div_iff₀ (sub_pos.mpr h₁)).mpr
  rw [geom_sum_Ico_mul_neg q hK]
  exact sub_le_self _ (pow_nonneg h₀ _)

theorem sum_weight (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    ∑ p ∈ P, weight p ≤ (69 / 100 : ℚ) := by
  let small := P.filter (fun p => p < 2187)
  let tail := P.filter (fun p => ¬p < 2187)
  have hsmall : ∑ p ∈ small, weight p ≤ (66787032 / 100000000 : ℚ) := by
    have hsub : small ⊆ (Ico 3 2187).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpP, hpLt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hprime, hgt⟩ := hP p hpP
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hpLt⟩, hprime⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => weight_nonneg p)).trans ?_
    calc
      _ = ∑ p ∈ (Ico 3 2187).filter Nat.Prime, (rounded p : ℚ) / (scale : ℚ) := by
        apply sum_congr rfl
        intro p hp
        simp [weight, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2]
      _ ≤ _ := by
        rw [← Finset.sum_div, ← Nat.cast_sum]
        unfold scale
        apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 100000000)).mpr
        exact_mod_cast small_sum
  let K := 7 + P.sup id + 1
  have hK : 7 ≤ K := by dsimp [K]; omega
  have hmaps : ∀ p ∈ tail, Nat.log 3 p ∈ Ico 7 K := by
    intro p hp
    obtain ⟨hpP, hlarge⟩ := Finset.mem_filter.mp hp
    have hpmax : p ≤ P.sup id := Finset.le_sup (f:=id) hpP
    have hlo : 7 ≤ Nat.log 3 p :=
      Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
    exact Finset.mem_Ico.mpr ⟨hlo, (Nat.log_le_self 3 p).trans_lt (by dsimp [K]; omega)⟩
  have htail : ∑ p ∈ tail, weight p ≤ (3438248807 / 156672000000 : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps weight]
    calc
      _ ≤ ∑ k ∈ Ico 7 K, ((4 / 9 : ℚ) * (23 / 40 : ℚ)^k +
          (40 / 3 : ℚ) * (1 / 5 : ℚ)^k) := by
        apply Finset.sum_le_sum
        intro k hk
        apply band k (Finset.mem_Ico.mp hk).1
        intro p hp
        obtain ⟨ht, he⟩ := Finset.mem_filter.mp hp
        exact ⟨(hP p (Finset.mem_filter.mp ht).1).1, he⟩
      _ = (4 / 9 : ℚ) * (∑ k ∈ Ico 7 K, (23 / 40 : ℚ)^k) +
          (40 / 3 : ℚ) * (∑ k ∈ Ico 7 K, (1 / 5 : ℚ)^k) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (4 / 9 : ℚ) * ((23 / 40 : ℚ)^7 / (1 - 23 / 40)) +
          (40 / 3 : ℚ) * ((1 / 5 : ℚ)^7 / (1 - 1 / 5)) := by
        gcongr
        · exact geometric (by norm_num) (by norm_num) hK
        · exact geometric (by norm_num) (by norm_num) hK
      _ = _ := by norm_num
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p < 2187) weight]
  change (∑ p ∈ small, weight p) + (∑ p ∈ tail, weight p) ≤ _
  linarith

/-- Restriction on arithmetic progressions in the density-increment branch. -/
def Dilates (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k M a s : ℕ, 0 < M → M < N → 3^k*M ≤ N → 0 < s →
    N*(2^k)^2*((Icc 1 M).filter (fun x => a+s*(x-1)∈A)).card^3 < M*A.card^3

private theorem floor_fiber (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    {p r : ℕ} (_hp : 0 < p) (_hr : r < p) :
    let M := N / p
    let a := if r = 0 then p else r
    ((A.filter fun x => x % p = r).card) ≤
      ((Icc 1 M).filter (fun x => a + p * (x-1) ∈ A)).card + 1 := by
  dsimp only
  let M := N / p
  let a := if r = 0 then p else r
  let C := (Icc 1 M).filter (fun x => a+p*(x-1)∈A)
  let j (x : ℕ) := if r = 0 then x / p else x / p + 1
  have hj (x : ℕ) (hx : x ∈ A.filter fun x => x % p = r) :
      1 ≤ j x ∧ j x ≤ M + 1 ∧ x = a + p * (j x - 1) := by
    obtain ⟨hxA, hxr⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hA hxA)
    have hlo' : x / p ≤ M := Nat.div_le_div_right hhi
    have he : r + p * (x / p) = x := by
      rw [← hxr]
      exact Nat.mod_add_div x p
    by_cases h₀ : r = 0
    · have hq : 1 ≤ x / p := by
        by_cases hz : x / p = 0
        · rw [h₀, hz] at he
          simp at he
          omega
        · exact Nat.one_le_iff_ne_zero.mpr hz
      refine ⟨by simpa [j, h₀] using hq, ?_, ?_⟩
      · simpa [j, h₀] using hlo'.trans (Nat.le_succ _)
      · simp only [j, a, h₀, if_pos]
        have hsp : (x / p - 1) + 1 = x / p := by omega
        rw [← hsp, Nat.mul_add, Nat.mul_one] at he
        omega
    · refine ⟨by simp [j, h₀], by simpa [j, h₀] using Nat.succ_le_succ hlo', ?_⟩
      simpa [j, a, h₀] using he.symm
  have hc : (A.filter (fun x => x % p = r)).card ≤ (insert (M+1) C).card := by
    apply Finset.card_le_card_of_injOn j
    · intro x hx
      obtain ⟨hl, hu, he⟩ := hj x hx
      by_cases hh : j x = M+1
      · exact Finset.mem_insert.mpr (Or.inl hh)
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, by omega⟩, ?_⟩)
        rw [← he]
        exact (Finset.mem_filter.mp hx).1
    · intro x hx y hy hxy
      exact (hj x hx).2.2.trans (hxy ▸ (hj y hy).2.2.symm)
  exact hc.trans (Finset.card_insert_le _ _)

private theorem dense_fiber (N : ℕ) (A : Finset ℕ) (hN : 0 < N)
    (hA : A ⊆ Icc 1 N) (hcount : 0 < A.card) (hD : Dilates N A)
    {p r : ℕ} (hp : 2 ≤ p) (hpN : p ≤ N) :
    ∃ u : ℚ, 0 ≤ u ∧ u ^ 3 * (base p : ℚ) ≤ 1 ∧
      ((A.filter fun x => x % p = r).card : ℚ) ≤ (u + 1 / (A.card : ℚ)) * A.card := by
  have hpos : (0 : ℚ) < A.card := by exact_mod_cast hcount
  by_cases hr : r < p
  · let M := N / p
    let a := if r = 0 then p else r
    let c := ((Icc 1 M).filter (fun x => a+p*(x-1)∈A)).card
    let k := Nat.log 3 p
    have hM : 0 < M := Nat.div_pos hpN (by omega)
    have hMp : M * p ≤ N := Nat.div_mul_le_self _ _
    have hMN : M < N := Nat.div_lt_self hN (by omega)
    have hk : 3 ^ k ≤ p := Nat.pow_log_le_self _ (by omega)
    have hl : 3^k * M ≤ N := (Nat.mul_le_mul_right M hk).trans (by simpa [Nat.mul_comm] using hMp)
    have horig : N * (2^k)^2 * c^3 < M * A.card^3 := hD k M a p hM hMN hl (by omega)
    have hscaled : N * (4^k * c^3 * p) < N * A.card^3 := by
      calc
        _ = (N * (2^k)^2 * c^3) * p := by
          rw [← pow_mul, Nat.mul_comm k, pow_mul]
          norm_num
          ring
        _ < (M * A.card^3) * p := Nat.mul_lt_mul_of_pos_right horig (by omega)
        _ = (M * p) * A.card^3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hMp
    have hcb : c^3 * base p ≤ A.card^3 := by
      have h := Nat.le_of_lt ((Nat.mul_lt_mul_left hN).mp hscaled)
      simpa only [base, k, Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_comm, Nat.mul_left_comm] using h
    let u := (c : ℚ) / A.card
    refine ⟨u, div_nonneg (Nat.cast_nonneg _) hpos.le, ?_, ?_⟩
    · have h : (c : ℚ)^3 * (base p : ℚ) ≤ (A.card : ℚ)^3 := by exact_mod_cast hcb
      dsimp [u]
      rw [div_pow, div_mul_eq_mul_div]
      exact (div_le_iff₀ (pow_pos hpos _)).mpr (by simpa using h)
    · have ha := floor_fiber N A hA (show 0 < p by omega) hr
      change (A.filter (fun x => x % p = r)).card ≤ c + 1 at ha
      have hac : ((A.filter fun x => x % p = r).card : ℚ) ≤ (c : ℚ) + 1 := by exact_mod_cast ha
      convert hac using 1
      dsimp [u]
      field_simp [ne_of_gt hpos]
  · refine ⟨0, by norm_num, by norm_num, ?_⟩
    have he : A.filter (fun x => x % p = r) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxr := (Finset.mem_filter.mp hx).2
      exact hr (hxr ▸ Nat.mod_lt x (by omega))
    rw [he]
    positivity

/-- The adjusted square weight pays for at most one omitted point per fiber. -/
def adjusted (t p : ℕ) : ℚ := (129 / 128 : ℚ) * weight p + 129 / (t : ℚ)^2

theorem cap_adjusted (N : ℕ) (A : Finset ℕ) (hN : 0 < N)
    (hA : A ⊆ Icc 1 N) (hcount : 0 < A.card) (hD : Dilates N A)
    {p : ℕ} (hp : p.Prime) (hodd : 2 < p) (hpN : p ≤ N) (r : ℕ) :
    ((A.filter fun x => x % p = r).card : ℚ)^2 ≤ adjusted A.card p * (A.card : ℚ)^2 := by
  obtain ⟨u, hu, hcu, hf⟩ := dense_fiber N A hN hA hcount hD hp.two_le hpN (r := r)
  have ht : (0 : ℚ) < A.card := by exact_mod_cast hcount
  have hw := sq_le_weight hp hodd u hu hcu
  let e : ℚ := 1 / A.card
  have hY : (u + e)^2 ≤ (129 / 128 : ℚ) * u^2 + 129 * e^2 := by
    nlinarith only [sq_nonneg (u - 128 * e)]
  calc
    _ ≤ ((u + e) * A.card)^2 := by gcongr
    _ = (u + e)^2 * (A.card : ℚ)^2 := by ring
    _ ≤ ((129 / 128 : ℚ) * u^2 + 129 * e^2) * (A.card : ℚ)^2 := by gcongr
    _ ≤ _ := by
      unfold adjusted
      have he : 129 * e^2 = 129 / (A.card : ℚ)^2 := by dsimp [e]; ring
      rw [he]
      gcongr

theorem parity_cap (N : ℕ) (A : Finset ℕ) (hN : 0 < N)
    (hA : A ⊆ Icc 1 N) (hcount : 32768 < A.card) (hD : Dilates N A)
    (h₂ : 2 ≤ N) (r : ℕ) :
    ((A.filter fun x => x % 2 = r).card : ℚ) ≤ (4 / 5 : ℚ) * A.card := by
  obtain ⟨u, hu, hcu, hf⟩ := dense_fiber N A hN hA (by omega) hD (by decide : 2 ≤ 2) h₂ (r := r)
  have ht : (32768 : ℚ) < A.card := by exact_mod_cast hcount
  have hu' : u ≤ 159 / 200 := by
    have hbase : base 2 = 2 := by decide
    rw [hbase] at hcu
    by_contra! hn
    have hpow : (159 / 200 : ℚ)^3 < u^3 :=
      pow_lt_pow_left₀ hn (by norm_num) (by decide)
    norm_num at hcu
    linarith
  have he : 1 / (A.card : ℚ) ≤ (1 / 32768 : ℚ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht.le
  exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end PrimitiveArithmetic

open scoped Classical

namespace PrimitiveUnion

private def triples (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) := A ×ˢ (A ×ˢ A)

private def mixed (r : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  ¬ ((x.1 % 2 = r ∧ x.2.1 % 2 = r ∧ x.2.2 % 2 = r) ∨
    (x.1 % 2 ≠ r ∧ x.2.1 % 2 ≠ r ∧ x.2.2 % 2 ≠ r))

private def same (p : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  x.2.1 % p = x.1 % p ∧ x.2.2 % p = x.1 % p

private def minority (r : ℕ) (A : Finset ℕ) := A.filter fun x => x % 2 = r

private def fiber (p j : ℕ) (A : Finset ℕ) := A.filter fun x => x % p = j

private noncomputable def bad (r : ℕ) (A : Finset ℕ) (p : ℕ) :=
  (triples A).filter fun x => mixed r x ∧ same p x

private lemma mixed_count (r : ℕ) (A : Finset ℕ) :
    (((triples A).filter (mixed r)).card : ℚ) =
      3 * (minority r A).card * ((A.card : ℚ) - (minority r A).card) * A.card := by
  let E := minority r A
  let O := A.filter fun x => x % 2 ≠ r
  have hh : ((triples A).filter (fun x => ¬ mixed r x)) = triples E ∪ triples O := by
    ext x
    simp only [mixed, not_not, triples, E, O, minority, mem_filter, mem_union, mem_product]
    tauto
  have hd : Disjoint (triples E) (triples O) := by
    rw [disjoint_left]
    intro x hE hO
    exact (mem_filter.mp (mem_product.mp hO).1).2 (mem_filter.mp (mem_product.mp hE).1).2
  have hk := card_filter_add_card_filter_not (s := triples A) (p := mixed r)
  rw [hh, card_union_of_disjoint hd] at hk
  have hPart := card_filter_add_card_filter_not (s := A) (p := fun x => x % 2 = r)
  change E.card + O.card = A.card at hPart
  have hk' : (((triples A).filter (mixed r)).card : ℚ) +
      ((E.card : ℚ) * (E.card * E.card) + (O.card : ℚ) * (O.card * O.card)) =
      (A.card : ℚ) * (A.card * A.card) := by
    simp only [triples, card_product] at hk
    exact_mod_cast hk
  have hPart' : (E.card : ℚ) + O.card = A.card := by exact_mod_cast hPart
  change _ = 3 * (E.card : ℚ) * ((A.card : ℚ) - E.card) * A.card
  rw [← hPart'] at hk' ⊢
  linarith [show
    ((E.card : ℚ) + O.card) * (((E.card : ℚ) + O.card) * ((E.card : ℚ) + O.card)) -
      ((E.card : ℚ) * (E.card * E.card) + (O.card : ℚ) * (O.card * O.card)) =
      3 * (E.card : ℚ) * (((E.card : ℚ) + O.card) - E.card) * ((E.card : ℚ) + O.card)
    by ring]

private lemma fibers_sum (p : ℕ) (hp : 0 < p) (A : Finset ℕ) :
    (∑ j ∈ range p, ((fiber p j A).card : ℚ)) = A.card := by
  exact_mod_cast (card_eq_sum_card_fiberwise (f := fun x => x % p)
    (s := A) (t := range p) (fun x _ => mem_range.mpr (Nat.mod_lt x hp))).symm

private lemma bad_count (r p : ℕ) (hp : 0 < p) (A : Finset ℕ) :
    (bad r A p).card = ∑ j ∈ range p, ((triples (fiber p j A)).filter (mixed r)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun x : ℕ × ℕ × ℕ => x.1 % p)
    (t := range p) (fun x _ => mem_range.mpr (Nat.mod_lt x.1 hp))]
  apply sum_congr rfl
  intro j _
  apply congrArg Finset.card
  apply Finset.ext
  intro x
  have hb : x ∈ bad r A p ↔
      (x.1 ∈ A ∧ x.2.1 ∈ A ∧ x.2.2 ∈ A) ∧ mixed r x ∧ same p x := by
    simp only [bad, triples, mem_filter, mem_product]
  rw [mem_filter, hb]
  simp only [triples, fiber, same, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hx, hy, hz⟩, hm, h1, h2⟩, he⟩
    exact ⟨⟨⟨hx, he⟩, ⟨hy, h1.trans he⟩, ⟨hz, h2.trans he⟩⟩, hm⟩
  · rintro ⟨⟨⟨hx, h1⟩, ⟨hy, h2⟩, ⟨hz, h3⟩⟩, hm⟩
    exact ⟨⟨⟨hx, hy, hz⟩, hm, h2.trans h1.symm, h3.trans h1.symm⟩, h1⟩

private lemma minority_comm (r p j : ℕ) (A : Finset ℕ) :
    minority r (fiber p j A) = fiber p j (minority r A) := by
  ext x
  simp only [minority, fiber, mem_filter]
  tauto

private lemma bad_bounds (r p : ℕ) (hp : 0 < p) (A : Finset ℕ) (B : ℚ)
    (hf : ∀ j, ((fiber p j A).card : ℚ) ^ 2 ≤ B * (A.card : ℚ) ^ 2) :
    ((bad r A p).card : ℚ) ≤ (3 / 4) * B * (A.card : ℚ) ^ 3 ∧
    ((bad r A p).card : ℚ) ≤ 3 * B * (A.card : ℚ) ^ 2 * (minority r A).card := by
  have hcount : ((bad r A p).card : ℚ) = ∑ j ∈ range p,
      3 * ((minority r (fiber p j A)).card : ℚ) *
        (((fiber p j A).card : ℚ) - (minority r (fiber p j A)).card) *
          (fiber p j A).card := by
    rw [bad_count r p hp A, Nat.cast_sum]
    exact sum_congr rfl fun j _ => mixed_count r (fiber p j A)
  constructor
  · rw [hcount]
    calc
      _ ≤ ∑ j ∈ range p, (3 / 4 : ℚ) * (B * (A.card : ℚ) ^ 2) * (fiber p j A).card := by
        apply sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg (((fiber p j A).card : ℚ) -
          2 * (minority r (fiber p j A)).card), hf j]
      _ = _ := by rw [← mul_sum, fibers_sum p hp]; ring
  · rw [hcount]
    calc
      _ ≤ ∑ j ∈ range p, 3 * (B * (A.card : ℚ) ^ 2) * (minority r (fiber p j A)).card := by
        apply sum_le_sum
        intro j _
        have hj : (((fiber p j A).card : ℚ) - (minority r (fiber p j A)).card) *
              (fiber p j A).card ≤ (B * (A.card : ℚ) ^ 2) := by
          calc
            _ ≤ ((fiber p j A).card : ℚ) ^ 2 := by
              rw [pow_two]
              exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
            _ ≤ _ := hf j
        calc
          _ = (3 * (((fiber p j A).card : ℚ) - (minority r (fiber p j A)).card) *
              (fiber p j A).card) * (minority r (fiber p j A)).card := by ring
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℚ) ≤ 3))
              (show (0 : ℚ) ≤ (minority r (fiber p j A)).card by positivity)
            linarith
      _ = _ := by simp_rw [minority_comm]; rw [← mul_sum, fibers_sum p hp]; ring

theorem card_le_primitive
    (A P : Finset ℕ) (r : ℕ) (B : ℕ → ℚ) (hp : ∀ p ∈ P, 0 < p)
    (hm : (A.card : ℚ) / 5 ≤ (A.filter (fun x => x % 2 = r)).card)
    (hM : ((A.filter (fun x => x % 2 = r)).card : ℚ) ≤ (A.card : ℚ) / 2)
    (hf : ∀ p ∈ P, ∀ j, ((A.filter (fun x => x % p = j)).card : ℚ) ^ 2 ≤ B p * (A.card : ℚ) ^ 2)
    (hs : ∑ p ∈ P, B p ≤ 7 / 10) :
    A.card ^ 3 ≤ 256 * ((A ×ˢ (A ×ˢ A)).filter fun x =>
      ¬ (x.2.1 % 2 = x.1 % 2 ∧ x.2.2 % 2 = x.1 % 2) ∧
      ∀ p ∈ P, ¬ (x.2.1 % p = x.1 % p ∧ x.2.2 % p = x.1 % p)).card := by
  let G := (triples A).filter fun x => mixed r x ∧ ∀ p ∈ P, ¬ same p x
  have hup : (triples A).filter (mixed r) ⊆ G ∪ P.biUnion (bad r A) := by
    intro x hx
    simp only [G, bad, mem_filter, mem_union, mem_biUnion] at hx ⊢
    by_cases h : ∀ p ∈ P, ¬ same p x
    · exact Or.inl ⟨hx.1, hx.2, h⟩
    · push Not at h
      obtain ⟨p, hp, hs⟩ := h
      exact Or.inr ⟨p, hp, hx.1, hx.2, hs⟩
  have hnat := ((card_le_card hup).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le G.card)
  have hq : (((triples A).filter (mixed r)).card : ℚ) ≤ (G.card : ℚ) + ∑ p ∈ P, ((bad r A p).card : ℚ) :=
    by exact_mod_cast hnat
  let t : ℚ := A.card
  let m : ℚ := (minority r A).card
  have ht : 0 ≤ t := by positivity
  have hm₀ : 0 ≤ m := by positivity
  have hmn : t / 5 ≤ m := hm
  have hmx : m ≤ t / 2 := hM
  have hq' : 3 * m * (t - m) * t ≤ (G.card : ℚ) + ∑ p ∈ P, ((bad r A p).card : ℚ) := by
    rw [← mixed_count r A]
    exact hq
  have hG : t ^ 3 ≤ 256 * (G.card : ℚ) := by
    by_cases hl : t / 4 ≤ m
    · have hsum : ∑ p ∈ P, ((bad r A p).card : ℚ) ≤ (3 / 4 : ℚ) * t ^ 3 * (7 / 10) := calc
        _ ≤ ∑ p ∈ P, ((3 / 4 : ℚ) * t ^ 3) * B p := by
          apply sum_le_sum
          intro p hpP
          convert (bad_bounds r p (hp p hpP) A (B p) (hf p hpP)).1 using 1 <;>
            first | rfl | ring
        _ = _ * (∑ p ∈ P, B p) := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
      have hfrac : 3 / 16 * t ^ 2 ≤ m * (t - m) := by
        nlinarith [mul_nonneg (show 0 ≤ m - t / 4 by linarith)
            (show 0 ≤ 3 * t / 4 - m by linarith)]
      have hx := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ 3 * t by positivity)
      nlinarith only [hq', hsum, hx, mul_nonneg (sq_nonneg t) ht]
    · have hsum : ∑ p ∈ P, ((bad r A p).card : ℚ) ≤ 3 * t ^ 2 * m * (7 / 10) := calc
        _ ≤ ∑ p ∈ P, (3 * t ^ 2 * m) * B p := by
          apply sum_le_sum
          intro p hpP
          convert (bad_bounds r p (hp p hpP) A (B p) (hf p hpP)).2 using 1 <;>
            first | rfl | ring
        _ = _ * (∑ p ∈ P, B p) := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
      have h₁ := mul_le_mul_of_nonneg_left
        (show t / 20 ≤ t - m - (7 / 10 : ℚ) * t by linarith)
        (show 0 ≤ 3 * m * t by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hmn (show 0 ≤ (3 / 20 : ℚ) * t ^ 2 by positivity)
      nlinarith only [hq', hsum, h₁, h₂, mul_nonneg (sq_nonneg t) ht]
  have hnatG : A.card ^ 3 ≤ 256 * G.card := by
    change (A.card : ℚ) ^ 3 ≤ 256 * (G.card : ℚ) at hG
    exact_mod_cast hG
  apply hnatG.trans (Nat.mul_le_mul_left 256 (card_le_card ?_))
  intro x hx
  have hx' := mem_filter.mp hx
  apply mem_filter.mpr
  refine ⟨hx'.1, ?_, hx'.2.2⟩
  rintro ⟨h1, h2⟩
  apply hx'.2.1
  by_cases h : x.1 % 2 = r
  · exact Or.inl ⟨h, h1.trans h, h2.trans h⟩
  · exact Or.inr ⟨h, fun h' => h (h1.symm.trans h'), fun h' => h (h2.symm.trans h')⟩

end PrimitiveUnion


namespace PrimitiveArithmetic
open scoped Classical

private theorem minority (N : ℕ) (A : Finset ℕ) (hN : 0 < N)
    (hA : A ⊆ Icc 1 N) (hcount : 32768 < A.card) (hD : Dilates N A) (h₂ : 2 ≤ N) :
    ∃ r : ℕ, (A.card : ℚ) / 5 ≤ (A.filter (fun x => x % 2 = r)).card ∧
      ((A.filter (fun x => x % 2 = r)).card : ℚ) ≤ (A.card : ℚ) / 2 := by
  have h0 := parity_cap N A hN hA hcount hD h₂ 0
  have h1 := parity_cap N A hN hA hcount hD h₂ 1
  have hother : A.filter (fun x => ¬ x % 2 = 0) = A.filter (fun x => x % 2 = 1) := by
    ext x
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    have := Nat.mod_lt x (by decide : 0 < 2)
    omega
  have hpart := Finset.card_filter_add_card_filter_not (s := A) (fun x => x % 2 = 0)
  rw [hother] at hpart
  have hpart' : ((A.filter (fun x => x % 2 = 0)).card : ℚ) +
      ((A.filter (fun x => x % 2 = 1)).card : ℚ) = (A.card : ℚ) := by exact_mod_cast hpart
  by_cases h : ((A.filter (fun x => x % 2 = 0)).card : ℚ) ≤ (A.card : ℚ) / 2
  · exact ⟨0, by linarith, h⟩
  · exact ⟨1, by linarith, by linarith⟩

theorem primitive_count (N : ℕ) (A : Finset ℕ) (hN : 0 < N) (hA : A ⊆ Icc 1 N)
    (hdense : 32768 * N < A.card ^ 2) (hD : Dilates N A) :
    A.card^3 ≤ 256*((A ×ˢ (A ×ˢ A)).filter (fun t : ℕ × ℕ × ℕ => ∀ p ∈ range (N+1), p.Prime →
      ¬(t.2.1%p=t.1%p ∧ t.2.2%p=t.1%p))).card := by
  have haN : A.card ≤ N := by simpa using Finset.card_le_card hA
  have hcard : 32768 < A.card := by
    by_contra! h
    exact (not_le_of_gt hdense) (calc
      _ = A.card * A.card := Nat.pow_two _
      _ ≤ 32768 * A.card := Nat.mul_le_mul_right _ h
      _ ≤ _ := Nat.mul_le_mul_left _ haN)
  obtain ⟨r, hm, hM⟩ := minority N A hN hA hcard hD (by omega)
  let P := (range (N+1)).filter (fun (p : ℕ) => p.Prime ∧ 2 < p)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 < p ∧ p ≤ N := by
    obtain ⟨hpN, hp', ho⟩ := Finset.mem_filter.mp hp
    exact ⟨hp', ho, Nat.le_of_lt_succ (Finset.mem_range.mp hpN)⟩
  have hsum : ∑ p ∈ P, adjusted A.card p ≤ (7/10 : ℚ) := by
    have hcardP : P.card ≤ N := by
      apply (Finset.card_le_card (t := Icc 1 N) (fun p hp => Finset.mem_Icc.mpr ⟨by have := (hP p hp).2.1; omega, (hP p hp).2.2⟩)).trans
      simp
    have hN' : (32768 : ℚ) * N < (A.card : ℚ)^2 := by exact_mod_cast hdense
    have hcardP' : (P.card : ℚ) ≤ (N : ℚ) := by exact_mod_cast hcardP
    have ratio : (P.card : ℚ) / (A.card : ℚ)^2 ≤ 1 / 32768 := by
      have hcardpos : (0 : ℚ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
      apply (div_le_iff₀ (pow_pos hcardpos 2)).mpr
      linarith
    have h := sum_weight P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
    simp only [adjusted, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    calc
      _ = (129 / 128 : ℚ) * (∑ p ∈ P, weight p) +
           129 * ((P.card : ℚ) / (A.card : ℚ)^2) := by ring
      _ ≤ (129 / 128 : ℚ) * (69 / 100) + 129 * (1 / 32768) := by gcongr
      _ ≤ _ := by norm_num
  have hup := PrimitiveUnion.card_le_primitive A P r (adjusted A.card)
    (fun p hp => (hP p hp).1.pos) hm hM (fun p hp j =>
      cap_adjusted N A hN hA (by omega) hD (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2 j)
    hsum
  refine hup.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro x hx
  obtain ⟨hprod, htwo, hodd⟩ := Finset.mem_filter.mp hx
  refine (@Finset.mem_filter (ℕ × ℕ × ℕ)
    (fun z => ∀ p ∈ range (N+1), p.Prime →
      ¬(z.2.1%p=z.1%p ∧ z.2.2%p=z.1%p))
    (fun _ => Classical.propDecidable _) _ x).2 ⟨hprod, ?_⟩
  intro p hp hp'
  by_cases he : p = 2
  · simpa only [he] using htwo
  · have hgt := hp'.two_le
    exact hodd p (Finset.mem_filter.mpr ⟨hp, hp', by omega⟩)

end PrimitiveArithmetic


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1_H2_R2.H1 := PrimitiveArithmetic.primitive_count
