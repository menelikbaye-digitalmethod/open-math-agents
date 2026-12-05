import OMAReductions.R_OeisA40_conjecture_R1
import Mathlib

/-! The segmented prime sieve is adapted from
proofs/OeisA111291.colton_conjecture.R1.H1.lean by @Genbox.
The population-count argument is from proofs/oeis-a067786.lean by @umarsxlim,
and the table for the first
fifty prime gaps is from proofs/Firoozbakht.firoozbakht_conjecture.R1.H1.lean
by @dogaozden. Each subsequent interval certifies both a gap bound and a rank.
-/


namespace ColtonSieve

open Finset

/-- The first entries of a periodic mask have no gaps in units of its stride. -/
def pulses (step len : Nat) : Nat :=
  ((2 ^ step) ^ len - 1) / (2 ^ step - 1)

lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len+1) = (pulses step len <<< step) ||| 1 := by
  have hbase : 2 ≤ (2 : Nat)^step := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ step by omega)
  unfold pulses
  rw [← Nat.geomSum_eq hbase, ← Nat.geomSum_eq hbase, geom_sum_succ]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show 1 < (2 : Nat)^step by omega)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j := by
  induction len generalizing i with
  | zero => simp [pulses]
  | succ len ih =>
    rw [pulses_succ hs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi, j, hj, h⟩ | rfl)
      · refine ⟨j+1, by omega, ?_⟩
        rw [Nat.mul_succ]
        omega
      · exact ⟨0, by omega, by simp⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inr (by simpa using h)
      | succ j =>
        rw [Nat.mul_succ] at h
        exact Or.inl ⟨by omega, j, by omega, by omega⟩

/-- Offset from the segment start to the first multiple of p. -/
def phase (lo p : Nat) : Nat := p * ((lo+p-1)/p) - lo

lemma phase_bounds {p : Nat} (hp : 0 < p) (lo : Nat) :
    phase lo p < p ∧ p ∣ lo + phase lo p := by
  have hmod := Nat.mod_lt (lo+p-1) hp
  have hdiv := Nat.mod_add_div (lo+p-1) p
  unfold phase
  constructor
  · omega
  · refine ⟨(lo+p-1)/p, ?_⟩
    omega

lemma divides_phase {p : Nat} (hp : 0 < p) (lo i : Nat) :
    p ∣ lo+i ↔ ∃ j, i = phase lo p + p*j := by
  have ⟨hbound, q, hq⟩ := phase_bounds hp lo
  constructor
  · rintro ⟨r, hr⟩
    have hqr : q ≤ r := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p (show r+1 ≤ q by omega)
      rw [Nat.mul_succ] at hm
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hqr
    rw [Nat.mul_add] at hr
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    refine ⟨q+j, ?_⟩
    rw [Nat.mul_add]
    omega

/-- Bit zero describes lo. Wider bit positions reserve unused bits for digit sums. -/
def progressionMask (width lo len p : Nat) : Nat :=
  pulses (width*p) (len/p+1) <<< (width * phase lo p)

lemma progression_bit {width p : Nat} (hw : 0 < width) (hp : 0 < p)
    (lo len i : Nat) (hi : i < len) :
    (progressionMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i := by
  rw [progressionMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    pulses_bit (Nat.mul_pos hw hp), divides_phase hp]
  constructor
  · rintro ⟨hle, j, _, he⟩
    have hle' : phase lo p ≤ i := Nat.le_of_mul_le_mul_left hle hw
    have he' : width * (i-phase lo p) = width * (p*j) := by
      simpa only [Nat.mul_sub, Nat.mul_assoc] using he
    exact ⟨j, by have := Nat.eq_of_mul_eq_mul_left hw he'; omega⟩
  · rintro ⟨j, rfl⟩
    have hj : j < len/p+1 := by
      have h : p*j ≤ len := by omega
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h))
    refine ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), j, hj, ?_⟩
    simp [Nat.mul_add, Nat.mul_assoc]

private lemma pulses_lt (step len : Nat) : pulses step len < 2^(step*len) := by
  unfold pulses
  rw [Nat.pow_mul]
  have hp : 0 < (2^step : Nat)^len := by positivity
  exact (Nat.div_le_self _ _).trans_lt (by omega)

private def encoded (width len : Nat) (f : Nat → Bool) : Nat :=
  ∑ i ∈ range len, if f i then 2^(width*i) else 0

private lemma encoded_bound {width len : Nat} (hw : 0 < width) (f : Nat → Bool) :
    encoded width len f < 2^(width*len) := by
  have h2 : 2 ≤ (2 : Nat)^width := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ width by omega)
  refine lt_of_le_of_lt ?_ (pulses_lt width len)
  unfold pulses encoded
  rw [← Nat.geomSum_eq h2]
  refine sum_le_sum fun i hi => ?_
  rw [← Nat.pow_mul]
  split <;> simp

private lemma encoded_bit {width : Nat} (hw : 0 < width) (len i : Nat) (f : Nat → Bool) :
    (encoded width len f).testBit i = true ↔ ∃ j < len, i = width*j ∧ f j = true := by
  induction len generalizing i with
  | zero => simp [encoded]
  | succ len ih =>
    have hsplit : encoded width (len+1) f =
        (((f len).toNat <<< (width*len)) ||| encoded width len f) := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (encoded_bound hw f)]
      unfold encoded
      rw [sum_range_succ, Nat.add_comm]
      cases h : f len <;> simp [Nat.shiftLeft_eq]
    rw [hsplit, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨hi,hbit⟩ | ⟨j,hj,he,hf⟩)
      · have h : f len = true := by
          cases h : f len <;> simp [h] at hbit ⊢
        have he : i = width*len := by
          rw [h] at hbit
          change (1 : Nat).testBit (i-width*len) = true at hbit
          have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
          omega
        exact ⟨len, by omega, he, h⟩
      · exact ⟨j, by omega, he, hf⟩
    · rintro ⟨j,hj,he,hf⟩
      by_cases h : j = len
      · subst j
        rw [he, hf]
        simp
      · exact Or.inr ⟨j, by omega, he, hf⟩

private lemma encoded_mod {width len : Nat} (hw : 2 ≤ width)
    (hlen : len < 2^width-1) (f : Nat → Bool) :
    encoded width len f % (2^width-1) = ∑ i ∈ range len, (f i).toNat := by
  let b : Nat := 2^width
  have hb : 4 ≤ b := by
    simpa [b] using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hw
  have hm : b ≡ 1 [MOD b-1] := by
    have he : b-1+1 = b := by omega
    calc
      b = b-1+1 := he.symm
      _ ≡ 0+1 [MOD b-1] := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (b-1))).add_right 1
  have hrel : encoded width len f ≡ (∑ i ∈ range len, (f i).toNat) [MOD b-1] := by
    induction len with
    | zero => simp [encoded, Nat.ModEq]
    | succ len ih =>
      have hi : encoded width len f ≡ (∑ i ∈ range len, (f i).toNat) [MOD b-1] :=
        ih (by omega)
      unfold encoded at *
      rw [sum_range_succ, sum_range_succ]
      apply hi.add
      cases hf : f len
      · simp [Nat.ModEq]
      · simp only [if_true, Bool.toNat_true]
        rw [Nat.pow_mul]
        have hp := hm.pow len
        simpa [b] using hp
  have hs : (∑ i ∈ range len, (f i).toNat) ≤ len := by
    calc
      _ ≤ ∑ i ∈ range len, (1:Nat) := sum_le_sum <| fun i hi => by cases f i <;> decide
      _ = len := by simp
  unfold Nat.ModEq at hrel
  exact hrel.trans (Nat.mod_eq_of_lt (hs.trans_lt hlen))

private def eligibleDivisors : List Nat :=
  (List.range 10002).filter (fun p => decide (2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64))))

private def smallDivisors : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4489, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4757, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4891, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5041, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5183, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5293, 5297, 5303, 5309, 5323, 5329, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5561, 5563, 5569, 5573, 5581, 5591, 5609, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5767, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5893, 5897, 5903, 5923, 5927, 5939, 5953, 5963, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6059, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6241, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6319, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6497, 6499, 6521, 6529, 6547, 6551, 6553, 6557, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6767, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6887, 6889, 6899, 6901, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7031, 7039, 7043, 7057, 7069, 7079, 7081, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7169, 7171, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7303, 7307, 7309, 7313, 7321, 7331, 7333, 7349, 7351, 7369, 7373, 7387, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7519, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7571, 7573, 7577, 7583, 7589, 7591, 7597, 7603, 7607, 7621, 7639, 7643, 7649, 7663, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7739, 7741, 7753, 7757, 7759, 7789, 7793, 7811, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7921, 7927, 7933, 7937, 7949, 7951, 7957, 7963, 7979, 7993, 8009, 8011, 8017, 8023, 8039, 8051, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8137, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8249, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8383, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8453, 8461, 8467, 8501, 8509, 8513, 8521, 8527, 8537, 8539, 8543, 8549, 8563, 8573, 8581, 8597, 8599, 8609, 8611, 8623, 8627, 8629, 8633, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8777, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8881, 8887, 8893, 8923, 8927, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8989, 8999, 9001, 9007, 9011, 9013, 9017, 9029, 9041, 9043, 9047, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9167, 9173, 9179, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9271, 9277, 9281, 9283, 9293, 9301, 9311, 9313, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9379, 9391, 9397, 9403, 9409, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9523, 9533, 9539, 9547, 9551, 9563, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9701, 9719, 9721, 9727, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9797, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9869, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 9983, 9991, 10001]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem smallDivisors_eq : smallDivisors = eligibleDivisors := by decide +kernel

private lemma mem_smallDivisors {p : Nat} :
    p ∈ smallDivisors ↔ p < 10002 ∧ 2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64)) := by
  rw [smallDivisors_eq, eligibleDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma prime_mem_smallDivisors {p : Nat} (hp : p.Prime) (hb : p < 10002) :
    p ∈ smallDivisors := by
  refine mem_smallDivisors.mpr ⟨hb,hp.two_le,?_⟩
  by_cases h : p ≤ 64
  · exact Or.inl h
  · exact Or.inr (hp.coprime_factorial_of_lt (by omega))

private def properMask (width lo len p : Nat) : Nat :=
  progressionMask width lo len p ^^^
    (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0)

private lemma properMask_bit {width lo len p i : Nat} (hw : 0 < width) (hp : 0 < p)
    (hi : i < len) :
    (properMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i ∧ p ≠ lo+i := by
  have singleton :
      (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
        (width*i) = true ↔ p = lo+i := by
    split
    · next h =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro ⟨hle,hzero⟩
        have he : width*i = width*(p-lo) := by omega
        have hi := Nat.eq_of_mul_eq_mul_left hw he
        omega
      · intro he
        have hi : p-lo = i := by omega
        simp [hi]
    · next h =>
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  unfold properMask
  rw [Nat.testBit_xor]
  by_cases h : p = lo+i
  · have hm := (progression_bit hw hp lo len i hi).mpr (h ▸ (dvd_rfl : p ∣ p))
    rw [hm, singleton.mpr h]
    simp [h]
  · have hs : (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
          (width*i) = false := Bool.eq_false_iff.mpr (h ∘ singleton.mp)
    rw [hs, Bool.xor_false, progression_bit hw hp lo len i hi]
    simp [h]

private def rejectMask (width lo len : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => (properMask width lo len p) ||| rejectMask width lo len ps

private lemma rejectMask_bit {width lo len i : Nat} (hw : 0 < width) (hi : i < len)
    (ps : List Nat) (hps : ∀ p ∈ ps, 0 < p) :
    (rejectMask width lo len ps).testBit (width*i) = true ↔ ∃ p ∈ ps, p ∣ lo+i ∧ p ≠ lo+i := by
  induction ps with
  | nil => simp [rejectMask]
  | cons p ps ih =>
    rw [rejectMask, Nat.testBit_or, Bool.or_eq_true, properMask_bit hw (hps p (by simp)) hi,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q,hq,hd⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hd⟩
    · rintro ⟨q,rfl | hq, hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨q,hq,hd⟩

private def intervalDivisors (limit : Nat) : List Nat :=
  smallDivisors.filter (fun p => decide (p^2 < limit))

private lemma mem_intervalDivisors {limit p : Nat} :
    p ∈ intervalDivisors limit ↔ p ∈ smallDivisors ∧ p^2 < limit := by
  rw [intervalDivisors, List.mem_filter, decide_eq_true_eq]

private lemma no_small_factor {n limit : Nat} (hlo : 2 ≤ n) (hn : n < limit) (hhi : limit ≤ 100020001) :
    (¬ ∃ p ∈ intervalDivisors limit, p ∣ n ∧ p ≠ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin : n.minFac < 10002 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      norm_num at this
      omega
    exact h ⟨n.minFac, mem_intervalDivisors.mpr ⟨prime_mem_smallDivisors hp hmin, hs.trans_lt hn⟩, n.minFac_dvd,
      ne_of_lt ((Nat.not_prime_iff_minFac_lt hlo).mp hnot)⟩
  · intro h hn
    obtain ⟨p, hp, hd, hne⟩ := hn
    obtain ⟨hbound,hp,_⟩ := mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1
    exact hne ((Nat.dvd_prime_two_le h hp).mp hd)

private def liveMask (width lo len : Nat) : Nat :=
  let box := pulses width len
  box ^^^ (box &&& rejectMask width lo len (intervalDivisors (lo+len)))

private lemma liveMask_eq {width lo len : Nat} (hw : 0 < width)
    (hlo : 2 ≤ lo) (hhi : lo+len ≤ 100020001) :
    liveMask width lo len = encoded width len (fun i => decide ((lo+i).Prime)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have he :
      (liveMask width lo len).testBit j = true ↔
        ∃ i < len, j = width*i ∧ (lo+i).Prime := by
    unfold liveMask
    rw [Nat.testBit_xor, Nat.testBit_and]
    cases h : (pulses width len).testBit j
    · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, false_iff]
      rintro ⟨i, hi, hj, _⟩
      have htrue := (pulses_bit hw len j).mpr ⟨i,hi,hj⟩
      rw [h] at htrue
      cases htrue
    · simp only [Bool.true_and, Bool.true_xor]
      obtain ⟨i,hi,rfl⟩ := (pulses_bit hw len j).mp h
      have hit := rejectMask_bit (lo := lo) hw hi (intervalDivisors (lo+len))
          (fun p hp => Nat.lt_of_lt_of_le (by decide : 0 < 2) (mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1).2.1)
      have hbool :
          (!(rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i)) = true ↔
          (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false := by
        cases (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) <;> decide
      have hnn : (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false
          ↔ ¬ ∃ p ∈ intervalDivisors (lo+len), p ∣ lo+i ∧ p ≠ lo+i := by
        rw [← Bool.not_eq_true, hit]
      rw [hbool, hnn, no_small_factor (by omega) (by omega) hhi]
      constructor
      · intro hp
        exact ⟨i,hi,rfl,hp⟩
      · rintro ⟨k,hk,hik,hp⟩
        have heq := Nat.eq_of_mul_eq_mul_left hw hik
        simpa only [heq] using hp
  apply Bool.eq_iff_iff.mpr
  rw [he, encoded_bit hw]
  simp only [decide_eq_true_eq]

/-- Unwidened packed prime flags for a segment starting at two or later. -/
def primeMask (lo len : Nat) : Nat := liveMask 1 lo len

theorem primeMask_bit {lo len i : Nat} (hlo : 2 ≤ lo) (hhi : lo+len ≤ 100020001)
    (hi : i < len) : (primeMask lo len).testBit i = true ↔ (lo+i).Prime := by
  unfold primeMask
  rw [liveMask_eq (by decide) hlo hhi, encoded_bit (by decide : 0 < 1)]
  simp only [one_mul, decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,rfl,hp⟩
    exact hp
  · intro h
    exact ⟨i,hi,rfl,h⟩

end ColtonSieve

def OMA.FirR1H1.L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

/-- Each table entry is prime and is preceded by exactly its index many primes. -/
lemma OMA.FirR1H1.table : ∀ i < 51,
    Nat.Prime (OMA.FirR1H1.L.getD i 0) ∧ Nat.count Nat.Prime (OMA.FirR1H1.L.getD i 0) = i := by
  decide +kernel

/-- The integer form of the inequality on the table. -/
lemma OMA.FirR1H1.ineq : ∀ n < 50,
    (OMA.FirR1H1.L.getD (n + 1) 0) ^ (n + 1) < (OMA.FirR1H1.L.getD n 0) ^ (n + 2) := by
  decide +kernel



namespace OrdowskiGaps

open Finset
private def fastPow2 (n : Nat) : Nat := 2 ^ n

private lemma fastPow2_eq {n : ℕ} (hn : n < 2 ^ 25) : fastPow2 n = 2 ^ n := by
  rfl

/-! ## Base-B digit extraction and bit testing -/

private lemma sum_pow_lt {B : ℕ} (hB : 2 ≤ B) : ∀ (r : ℕ) (c : ℕ → ℕ),
    (∀ j < r, c j < B) → ∑ j ∈ Finset.range r, c j * B ^ j < B ^ r
  | 0, _, _ => by simp
  | r + 1, c, hc => by
    rw [Finset.sum_range_succ]
    have ih := sum_pow_lt hB r c (fun j hj => hc j (by omega))
    have hcr : c r + 1 ≤ B := hc r (by omega)
    calc (∑ j ∈ Finset.range r, c j * B ^ j) + c r * B ^ r
      _ < B ^ r + c r * B ^ r := Nat.add_lt_add_right ih _
      _ = (c r + 1) * B ^ r := by ring
      _ ≤ B * B ^ r := Nat.mul_le_mul_right _ hcr
      _ = B ^ (r + 1) := by ring

private lemma digit_extract {B : ℕ} (hB : 2 ≤ B) (r : ℕ) (c : ℕ → ℕ)
    (hc : ∀ j < r, c j < B) (j : ℕ) (hj : j < r) :
    (∑ i ∈ Finset.range r, c i * B ^ i) / B ^ j % B = c j := by
  have hsplit : ∑ i ∈ Finset.range r, c i * B ^ i =
      (∑ i ∈ Finset.range j, c i * B ^ i) +
      c j * B ^ j +
      (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B ^ (j + 1) := by
    have hr1 : r = j + (r - j) := by omega
    have hr2 : r - j = 1 + (r - j - 1) := by omega
    conv_lhs => rw [hr1, Finset.sum_range_add, hr2, Finset.sum_range_add]
    simp only [Finset.sum_range_one, add_zero]
    rw [← add_assoc]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have : j + (1 + i) = j + 1 + i := by omega
    rw [this, pow_add]
    ring
  rw [hsplit]
  have hlt : ∑ i ∈ Finset.range j, c i * B ^ i < B ^ j :=
    sum_pow_lt hB j c (fun i hi => hc i (by omega))
  have hBj_pos : 0 < B ^ j := pow_pos (by omega) j
  have hrew : (∑ i ∈ Finset.range j, c i * B ^ i) + c j * B ^ j +
      (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B ^ (j + 1) =
      (∑ i ∈ Finset.range j, c i * B ^ i) +
      (c j + (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B) * B ^ j := by
    rw [pow_succ]; ring
  rw [hrew, Nat.add_mul_div_right _ _ hBj_pos, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc j hj)]

private lemma geom_sum_base {B : ℕ} (hB : 2 ≤ B) : ∀ r : ℕ,
    (∑ j ∈ Finset.range r, (B - 1) * B ^ j) = B ^ r - 1
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, geom_sum_base hB r]
    have h1 : 1 ≤ B ^ r := Nat.one_le_pow r B (by omega)
    have h3 : 1 ≤ B ^ (r + 1) := Nat.one_le_pow (r + 1) B (by omega)
    zify [h1, show 1 ≤ B by omega, h3]
    rw [pow_succ]; ring

private lemma geom_sum_pow2 (p : ℕ) (hp : 1 ≤ p) : ∀ r : ℕ,
    (∑ k ∈ Finset.range r, 2 ^ (k * p)) * (2 ^ p - 1) = 2 ^ (p * r) - 1
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_pow2 p hp r]
    have h1 : 1 ≤ 2 ^ (p * r) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ 2 ^ (p * (r + 1)) := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2, h3]
    rw [show p * (r + 1) = p * r + p by ring, pow_add, mul_comm r p]; ring

/-! ## Sieve bitmask specification -/


private def swarStep (allOnes : Nat) (k : Nat) (x : Nat) : Nat :=
  let w := fastPow2 k
  let mask := allOnes / (fastPow2 w + 1)
  (x &&& mask) + ((x >>> w) &&& mask)

private def swarLoop (allOnes : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, k, x => swarLoop allOnes fuel (k + 1) (swarStep allOnes k x)

private def swarPopcount (d : Nat) (x : Nat) : Nat :=
  let allOnes := fastPow2 (fastPow2 d) - 1
  swarLoop allOnes d 0 x

private def bitCount (x lo len : ℕ) : ℕ :=
  #{i ∈ Finset.Ico lo (lo + len) | x.testBit i = true}

private lemma bitCount_le (x lo len : ℕ) : bitCount x lo len ≤ len := by
  calc bitCount x lo len ≤ (Finset.Ico lo (lo + len)).card := Finset.card_filter_le _ _
    _ = len := by rw [Nat.card_Ico]; omega

private lemma bitCount_add (x lo a b : ℕ) :
    bitCount x lo (a + b) = bitCount x lo a + bitCount x (lo + a) b := by
  unfold bitCount
  have hsplit : Finset.Ico lo (lo + (a + b)) = Finset.Ico lo (lo + a) ∪ Finset.Ico (lo + a) (lo + a + b) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico lo (lo + a)) (Finset.Ico (lo + a) (lo + a + b)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]

private lemma swarMask_eq {d k : ℕ} (hk : k < d) (_hd : 2 ^ d < 2 ^ 25) :
    (2 ^ (2 ^ d) - 1) / (2 ^ (2 ^ k) + 1) =
      ∑ j ∈ Finset.range (2 ^ (d - k - 1)), (2 ^ (2 ^ k) - 1) * (2 ^ (2 ^ (k + 1))) ^ j := by
  set w := 2 ^ k
  set m := 2 ^ (d - k - 1)
  have h2w : 2 ^ (k + 1) = 2 * w := by dsimp [w]; ring
  have hdim : 2 * w * m = 2 ^ d := by
    dsimp [w, m]
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  have hB : 2 ≤ 2 ^ (2 * w) := by
    have hw1 : 1 ≤ w := Nat.one_le_pow k 2 (by omega)
    have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hgeom := geom_sum_base hB m
  have hpow_m : (2 ^ (2 * w)) ^ m = 2 ^ (2 ^ d) := by
    rw [← pow_mul, hdim]
  rw [hpow_m] at hgeom
  have hmul : (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 * w)) ^ j) * (2 ^ w + 1) =
      2 ^ (2 ^ d) - 1 := by
    rw [Finset.sum_mul, ← hgeom]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ (2 * w) := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2]
    rw [show 2 * w = w + w by ring, pow_add]; ring
  have hden_pos : 0 < 2 ^ w + 1 := by positivity
  rw [h2w, ← hmul, Nat.mul_div_cancel _ hden_pos]

private lemma land_swarMask_eq {d k x : ℕ} (hk : k < d) (hd : 2 ^ d < 2 ^ 25) (hx : x < 2 ^ (2 ^ d)) :
    x &&& ((2 ^ (2 ^ d) - 1) / (2 ^ (2 ^ k) + 1)) =
      ∑ j ∈ Finset.range (2 ^ (d - k - 1)),
        ((x / 2 ^ (2 * j * 2 ^ k)) % 2 ^ (2 ^ k)) * (2 ^ (2 ^ (k + 1))) ^ j := by
  set w := 2 ^ k
  set m := 2 ^ (d - k - 1)
  have hw_pos : 1 ≤ w := Nat.one_le_pow k 2 (by omega)
  have h2w : 2 ^ (k + 1) = 2 * w := by dsimp [w]; ring
  have hdim : 2 * w * m = 2 ^ d := by
    dsimp [w, m]; rw [← pow_succ', ← pow_add]; congr 1; omega
  have hmask := swarMask_eq hk hd
  -- Prove equality by extensionality on testBit!
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, hmask]
  by_cases hi : i < 2 ^ d
  · set q := i / (2 * w)
    set r := i % (2 * w)
    have hq_lt : q < m := by
      have : i < m * (2 * w) := by linarith
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr this
    have hr_lt : r < 2 * w := Nat.mod_lt i (by omega)
    have hi_eq : i = q * (2 * w) + r := (Nat.div_add_mod' i (2 * w)).symm
    have hB : 2 ≤ 2 ^ (2 * w) := by
      have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    -- Helper: testBit i of ∑ j < m, f j * (2^(2w))^j = (f q).testBit r!
    have hsum_tb : ∀ (f : ℕ → ℕ), (∀ j < m, f j < 2 ^ (2 * w)) →
        (∑ j ∈ Finset.range m, f j * (2 ^ (2 * w)) ^ j).testBit i = (f q).testBit r := by
      intro f hf
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow_i : 2 ^ i = (2 ^ (2 * w)) ^ q * 2 ^ r := by
        conv_lhs => rw [hi_eq]
        rw [pow_add, ← pow_mul, mul_comm (2 * w) q]
      rw [hpow_i, ← Nat.div_div_eq_div_mul]
      set Q := (∑ j ∈ Finset.range m, f j * (2 ^ (2 * w)) ^ j) / (2 ^ (2 * w)) ^ q
      have hQ_mod : Q % 2 ^ (2 * w) = f q := digit_extract hB m f hf q hq_lt
      have hQ_split : Q = (Q / 2 ^ (2 * w)) * 2 ^ (2 * w) + f q := by
        rw [← hQ_mod, mul_comm]; exact (Nat.div_add_mod Q (2 ^ (2 * w))).symm
      have hdiv2 : Q / 2 ^ r = (Q / 2 ^ (2 * w)) * 2 ^ (2 * w - r) + f q / 2 ^ r := by
        conv_lhs => rw [hQ_split]
        have h2p : 2 ^ (2 * w) = 2 ^ (2 * w - r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
        have hrew : (Q / 2 ^ (2 * w)) * 2 ^ (2 * w) + f q =
            2 ^ r * ((Q / 2 ^ (2 * w)) * 2 ^ (2 * w - r)) + f q := by rw [h2p]; ring
        rw [hrew, Nat.mul_add_div (pow_pos (by omega) _)]
      rw [hdiv2]
      obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (2 * w - r) := dvd_pow_self 2 (by omega)
      rw [ht, show (Q / 2 ^ (2 * w)) * (2 * t) = 2 * ((Q / 2 ^ (2 * w)) * t) by ring, Nat.mul_add_mod]
    have hlt_pow : 2 ^ w < 2 ^ (2 * w) := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [h2w]
    rw [hsum_tb (fun _ => 2 ^ w - 1) (fun _ _ => by omega)]
    rw [hsum_tb (fun j => (x / 2 ^ (2 * j * w)) % 2 ^ w) (fun j _ => (Nat.mod_lt _ (pow_pos (by omega) _)).trans hlt_pow)]
    -- Now compare LHS: x.testBit i && (2^w - 1).testBit r  vs  RHS: ((x / 2^(2*q*w)) % 2^w).testBit r
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hrw : r < w
    · simp only [hrw, decide_true, Bool.and_true, Nat.testBit_mod_two_pow, Bool.true_and,
                 Nat.testBit_div_two_pow]
      congr 1; rw [hi_eq]; ring
    · simp only [hrw, decide_false, Bool.and_false, Nat.testBit_mod_two_pow, Bool.false_and]
  · -- i >= 2^d: both sides are < 2^(2^d), so testBit i = false!
    have hge : 2 ^ d ≤ i := by omega
    have hlhs_lt : x &&& (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 ^ (k + 1))) ^ j) < 2 ^ (2 ^ d) := by
      have : x &&& (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 ^ (k + 1))) ^ j) ≤ x :=
        Nat.and_le_left
      omega
    have hlt_pow : 2 ^ w < 2 ^ (2 * w) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hrhs_lt : ∑ j ∈ Finset.range m,
        ((x / 2 ^ (2 * j * w)) % 2 ^ w) * (2 ^ (2 ^ (k + 1))) ^ j < 2 ^ (2 ^ d) := by
      rw [h2w]
      have hB : 2 ≤ 2 ^ (2 * w) := by
        have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hs := sum_pow_lt hB m (fun j => (x / 2 ^ (2 * j * w)) % 2 ^ w)
        (fun j _ => (Nat.mod_lt _ (pow_pos (by omega) _)).trans hlt_pow)
      rwa [← pow_mul, hdim] at hs
    rw [← Nat.testBit_and]
    have h1 : (x &&& (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 ^ (k + 1))) ^ j)).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlhs_lt (Nat.pow_le_pow_right (by omega) hge))
    have h2 : (∑ j ∈ Finset.range m, ((x / 2 ^ (2 * j * w)) % 2 ^ w) * (2 ^ (2 ^ (k + 1))) ^ j).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hrhs_lt (Nat.pow_le_pow_right (by omega) hge))
    rw [h1, h2]



private lemma swarStep_spec {d k orig cur : ℕ} (hk : k < d) (hd : 2 ^ d < 2 ^ 25)
    (hcur_lt : cur < 2 ^ (2 ^ d))
    (hinv : ∀ j < 2 ^ (d - k), (cur / 2 ^ (j * 2 ^ k)) % 2 ^ (2 ^ k) = bitCount orig (j * 2 ^ k) (2 ^ k)) :
    let nxt := swarStep (2 ^ (2 ^ d) - 1) k cur
    nxt < 2 ^ (2 ^ d) ∧
    ∀ j < 2 ^ (d - (k + 1)),
      (nxt / 2 ^ (j * 2 ^ (k + 1))) % 2 ^ (2 ^ (k + 1)) = bitCount orig (j * 2 ^ (k + 1)) (2 ^ (k + 1)) := by
  set w := 2 ^ k
  set m := 2 ^ (d - k - 1)
  have hk25 : k < 2 ^ 25 := lt_of_lt_of_le (Nat.lt_two_pow_self) (by
    have : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hk.le
    omega)
  have hw25 : w < 2 ^ 25 := by
    have : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hk.le
    omega
  have h2w : 2 ^ (k + 1) = 2 * w := by dsimp [w]; ring
  have hdim : 2 * w * m = 2 ^ d := by
    dsimp [w, m]; rw [← pow_succ', ← pow_add]; congr 1; omega
  have hB : 2 ≤ 2 ^ (2 * w) := by
    have : 1 ≤ w := Nat.one_le_pow k 2 (by omega)
    have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hshr_lt : cur >>> w < 2 ^ (2 ^ d) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hcur_lt
  have hstep_eq : swarStep (2 ^ (2 ^ d) - 1) k cur =
      ∑ j ∈ Finset.range m,
        (bitCount orig (j * (2 * w)) (2 * w)) * (2 ^ (2 * w)) ^ j := by
    unfold swarStep
    dsimp only
    rw [fastPow2_eq hk25, fastPow2_eq hw25]
    rw [land_swarMask_eq hk hd hcur_lt, land_swarMask_eq hk hd hshr_lt, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hj1 : 2 * j < 2 ^ (d - k) := by
      have : 2 ^ (d - k) = 2 * m := by dsimp [m]; rw [← pow_succ']; congr 1; omega
      omega
    have hj2 : 2 * j + 1 < 2 ^ (d - k) := by
      have : 2 ^ (d - k) = 2 * m := by dsimp [m]; rw [← pow_succ']; congr 1; omega
      omega
    have ha := hinv (2 * j) hj1
    have hb := hinv (2 * j + 1) hj2
    have hshr_div : (cur >>> w) / 2 ^ (2 * j * w) = cur / 2 ^ ((2 * j + 1) * w) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2; ring
    rw [hshr_div, ha, hb, ← add_mul, h2w]
    congr 1
    have hlo : j * (2 * w) = 2 * j * w := by ring
    have hlo2 : 2 * j * w + w = (2 * j + 1) * w := by ring
    rw [hlo, show 2 * w = w + w by ring, bitCount_add, hlo2]
  have hlt_coeff : ∀ j < m, bitCount orig (j * (2 * w)) (2 * w) < 2 ^ (2 * w) := by
    intro j _
    calc bitCount orig (j * (2 * w)) (2 * w) ≤ 2 * w := bitCount_le _ _ _
      _ < 2 ^ (2 * w) := Nat.lt_two_pow_self
  dsimp only
  rw [hstep_eq]
  constructor
  · have hs := sum_pow_lt hB m (fun j => bitCount orig (j * (2 * w)) (2 * w)) hlt_coeff
    rwa [← pow_mul, hdim] at hs
  · intro j hj
    have hjm : j < m := by
      dsimp [m]; convert hj using 2; omega
    have hpow_j : 2 ^ (j * (2 * w)) = (2 ^ (2 * w)) ^ j := by
      rw [← pow_mul, mul_comm (2 * w) j]
    rw [h2w, hpow_j]
    exact digit_extract hB m (fun i => bitCount orig (i * (2 * w)) (2 * w)) hlt_coeff j hjm

private lemma swarLoop_spec (d : ℕ) (hd : 2 ^ d < 2 ^ 25) (orig : ℕ) :
    ∀ fuel k cur, fuel + k = d →
    cur < 2 ^ (2 ^ d) →
    (∀ j < 2 ^ (d - k), (cur / 2 ^ (j * 2 ^ k)) % 2 ^ (2 ^ k) = bitCount orig (j * 2 ^ k) (2 ^ k)) →
    swarLoop (2 ^ (2 ^ d) - 1) fuel k cur = bitCount orig 0 (2 ^ d)
  | 0, k, cur, hkd, hcur_lt, hinv => by
    have hk : k = d := by omega
    subst hk
    simp only [swarLoop]
    have h0 := hinv 0 (by simp)
    simp only [zero_mul, pow_zero, Nat.div_one] at h0
    rwa [Nat.mod_eq_of_lt hcur_lt] at h0
  | fuel + 1, k, cur, hkd, hcur_lt, hinv => by
    simp only [swarLoop]
    have hk : k < d := by omega
    obtain ⟨hnxt_lt, hnxt_inv⟩ := swarStep_spec hk hd hcur_lt hinv
    exact swarLoop_spec d hd orig fuel (k + 1) _ (by omega) hnxt_lt hnxt_inv

private lemma swarPopcount_eq {d x : ℕ} (hd : 2 ^ d < 2 ^ 25) (hx : x < 2 ^ (2 ^ d)) :
    swarPopcount d x = bitCount x 0 (2 ^ d) := by
  unfold swarPopcount
  have hd25 : d < 2 ^ 25 := lt_of_lt_of_le Nat.lt_two_pow_self hd.le
  rw [fastPow2_eq hd25, fastPow2_eq hd]
  apply swarLoop_spec d hd x d 0 x (by omega) hx
  intro j _
  have hIco : Finset.Ico j (j + 1) = {j} := by
    ext a; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  simp only [pow_zero, mul_one, pow_one, bitCount, hIco]
  by_cases htb : x.testBit j = true
  · have hmod : (x / 2 ^ j) % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb; exact htb
    rw [hmod, Finset.filter_singleton, if_pos htb, Finset.card_singleton]
  · have hmod : (x / 2 ^ j) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
      omega
    rw [hmod, Finset.filter_singleton, if_neg htb, Finset.card_empty]




private abbrev Target (n : ℕ) : Prop := Real.log (Real.log (OeisA40.a (n+1) : ℝ)) -
  Real.log (Real.log (OeisA40.a n : ℝ)) < 1/(n:ℝ)

private theorem log_ratio {p q n : ℝ} (hp : 1<p) (hq : 1<q) (hn : 0<n)
    (ineq : n*Real.log q < (n+1)*Real.log p) :
    Real.log (Real.log q)-Real.log (Real.log p) < 1/n := by
  have u := Real.log_pos hp
  have v := Real.log_pos hq
  rw [← Real.log_div v.ne' u.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos v u)).trans_lt
  field_simp
  nlinarith

private theorem log_tangent {p q n : ℝ} (hp : 1<p) (hq : 1<q) (hn : 0<n)
    (bound : n*(q-p) < p*Real.log p) :
    Real.log (Real.log q)-Real.log (Real.log p) < 1/n := by
  have hpp : 0<p := by linarith
  have hqp : 0<q := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hqp hpp)
  rw [Real.log_div hqp.ne' hpp.ne'] at h
  have hmul := mul_le_mul_of_nonneg_left h hn.le
  have h' : n*(q/p-1)<Real.log p := by
    have ht : n*(q/p-1)*p < Real.log p*p := by
      calc n*(q/p-1)*p = n*(q-p) := by field_simp
           _ < Real.log p*p := by linarith
    exact lt_of_mul_lt_mul_right ht hpp.le
  apply log_ratio hp hq hn
  linarith

private noncomputable abbrev primeAt (k : ℕ) := Nat.nth Nat.Prime k
private lemma primeAt_prime (k : ℕ) : (primeAt k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private theorem small {k : ℕ} (hk : k<50) : Target (k+1) := by
  have e (i : ℕ) (hi : i<51) : primeAt i = OMA.FirR1H1.L.getD i 0 := by
    obtain ⟨hp,hr⟩ := OMA.FirR1H1.table i hi
    have h := Nat.nth_count hp
    rw [hr] at h
    exact h
  have lt : primeAt (k+1)^(k+1) < primeAt k^(k+2) := by
    rw [e k (by omega),e (k+1) (by omega)]
    exact OMA.FirR1H1.ineq k hk
  have P : (1:ℝ)<primeAt k := by exact_mod_cast (primeAt_prime k).one_lt
  have Q : (1:ℝ)<primeAt (k+1) := by exact_mod_cast (primeAt_prime (k+1)).one_lt
  have lt' : (primeAt (k+1):ℝ)^(k+1) < (primeAt k:ℝ)^(k+2) := by exact_mod_cast lt
  have h := Real.log_lt_log (x:=(primeAt (k+1):ℝ)^(k+1)) (by positivity) lt'
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  change Real.log (Real.log (primeAt (k+1):ℝ))-Real.log (Real.log (primeAt k:ℝ)) < 1/((k+1:ℕ):ℝ)
  push_cast
  exact log_ratio P Q (by positivity) (by linarith)

private def near (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | g+1 => (w >>> (g+1)) ||| near w g

private theorem near_spec {w i g : ℕ} (h : (near w g).testBit i = true) :
    ∃ d, 0 < d ∧ d ≤ g ∧ w.testBit (d+i) = true := by
  induction g with
  | zero => simp [near] at h
  | succ g ih =>
    simp only [near,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rcases h with h | h
    · exact ⟨g+1,by omega,by omega,h⟩
    · obtain ⟨d,hd,hg,hh⟩ := ih h
      exact ⟨d,hd,by omega,hh⟩

private def pass (lo len rank delta G : ℕ) : Bool :=
  let w := ColtonSieve.primeMask lo (len+G)
  decide (lo ≥ 2 ∧ len ≤ 2^17 ∧ lo+len+G ≤ 100020001 ∧
    3*(rank+delta)*G < 2*lo*lo.log2) &&
    decide (swarPopcount 17 (w % 2^len) = delta) &&
    decide ((near w G) % 2^len = 2^len-1)

private def Region (lo hi rank fin : ℕ) : Prop :=
  Nat.count Nat.Prime lo = rank →
    Nat.count Nat.Prime hi = fin ∧ (∀ n, rank < n → n ≤ fin → Target n)

private theorem pass_sound (lo len rank delta G : ℕ) (check : pass lo len rank delta G = true) :
    Region lo (lo+len) rank (rank+delta) := by
  let w := ColtonSieve.primeMask lo (len+G)
  change (decide _ && decide (swarPopcount 17 (w%2^len)=delta) &&
    decide ((near w G)%2^len=2^len-1)) = true at check
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨hlo,hlen,hmax,hgap⟩,hc⟩,hcover⟩ := check
  have bit (i : ℕ) (hi : i < len+G) : w.testBit i = true ↔ (lo+i).Prime :=
    ColtonSieve.primeMask_bit hlo (by omega) hi
  intro hr
  have ecount : Nat.count Nat.Prime (lo+len) = rank+delta := by
    have wb : w%2^len < 2^(2^17) := (Nat.mod_lt _ (by positivity)).trans_le
      (Nat.pow_le_pow_right (by decide) hlen)
    rw [Nat.count_add,hr,← hc,swarPopcount_eq (by decide) wb,bitCount,
      Nat.zero_add,Nat.Ico_zero_eq_range,Nat.count_eq_card_filter_range]
    clear wb
    apply congrArg (fun x : ℕ => rank+x)
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Nat.testBit_mod_two_pow,
      Bool.and_eq_true,decide_eq_true_eq]
    by_cases hi : i<len
    · have hp : i < 131072 := by omega
      simpa [hi,show (2:ℕ)^17=131072 by decide,hp] using (bit i (by omega)).symm
    · simp [hi]
  refine ⟨ecount,?_⟩
  rintro (_|k) hl hh
  · omega
  let p := primeAt k
  let q := primeAt (k+1)
  have pl : lo ≤ p := (Nat.count_le_iff_le_nth (p:=Nat.Prime) Nat.infinite_setOfPred_prime).mp (by change Nat.count Nat.Prime lo ≤ k; rw [hr]; omega)
  have ph : p < lo+len := Nat.nth_lt_of_lt_count (p:=Nat.Prime) (by
    change k < Nat.count Nat.Prime (lo+len)
    rw [ecount]
    omega)
  let i := p-lo
  have hi : i < len := by dsimp [i]; omega
  have j := congrArg (fun b : ℕ => b.testBit i) hcover
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true hi,
    Bool.true_and] at j
  obtain ⟨d,hd,dG,hw⟩ := near_spec j
  have pr := (bit (d+i) (by omega)).1 hw
  have eql : lo+(d+i)=p+d := by dsimp [i]; omega
  rw [eql] at pr
  have hpi := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
  have incr := Nat.count_strict_mono (primeAt_prime k) (by omega : p<p+d)
  change Nat.count Nat.Prime p = k at hpi
  change Nat.count Nat.Prime p < Nat.count Nat.Prime (p+d) at incr
  rw [hpi] at incr
  have e := Nat.nth_count pr
  have qle : q ≤ p+d := by
    rw [← e]
    exact Nat.nth_monotone (p:=Nat.Prime) Nat.infinite_setOfPred_prime incr
  have hrp : (1:ℝ)<p := by exact_mod_cast (primeAt_prime k).one_lt
  have hrq : (1:ℝ)<q := by exact_mod_cast (primeAt_prime (k+1)).one_lt
  have nr : (k:ℝ)+1≤(rank:ℝ)+delta := by exact_mod_cast hh
  have dr : (q:ℝ) - p ≤ G := by
    have : q ≤ p+G := by omega
    have h : (q:ℝ) ≤ p+G := by exact_mod_cast this
    linarith
  have br : (lo:ℝ)≤p := by exact_mod_cast pl
  have base : (2:ℝ)^lo.log2 ≤ p := by exact_mod_cast (Nat.log2_self_le (by omega : lo≠0)).trans pl
  have logs := Real.log_le_log (by positivity : 0<(2:ℝ)^lo.log2) base
  rw [Real.log_pow] at logs
  have lh := Real.log_two_gt_d9
  have dlog : (2:ℝ)*(lo.log2:ℝ) ≤ 3*Real.log (p:ℝ) := by
    nlinarith only [logs,mul_nonneg (Nat.cast_nonneg lo.log2) (by linarith only [lh] : 0≤3*Real.log 2-2)]
  have gr : 3*((rank:ℝ)+delta)*G < 2*lo*(lo.log2:ℝ) := by exact_mod_cast hgap
  have kn : (0:ℝ) < (k:ℝ)+1 := by
    linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hbnd : ((k:ℝ)+1)*((q:ℝ)-p) < p*Real.log p := by
    have r1 := mul_le_mul_of_nonneg_left dr kn.le
    have r2 := mul_le_mul_of_nonneg_right nr (Nat.cast_nonneg G)
    have r3 := mul_le_mul_of_nonneg_right br (Nat.cast_nonneg lo.log2)
    have r4 := mul_le_mul_of_nonneg_left dlog (Nat.cast_nonneg p)
    nlinarith only [r1,r2,r3,r4,gr]
  change Real.log (Real.log (q:ℝ))-Real.log (Real.log (p:ℝ)) < 1/((k+1:ℕ):ℝ)
  push_cast
  exact log_tangent hrp hrq kn hbnd

private theorem join {l m r i j k} (A : Region l m i j) (B : Region m r j k) :
    Region l r i k := by
  intro hr
  obtain ⟨hm,ha⟩ := A hr
  obtain ⟨he,hb⟩ := B hm
  refine ⟨he,fun n hn hf=>?_⟩
  by_cases h : n≤j
  · exact ha n hn h
  · exact hb n (by omega) hf


set_option maxRecDepth 50000 in
private def cert0 : PLift (pass 233 140 50 23 14 = true) := ⟨by decide +kernel⟩

private theorem region0 : Region 233 373 50 73 :=
  pass_sound 233 140 50 23 14 cert0.down

set_option maxRecDepth 50000 in
private def cert1 : PLift (pass 373 136 73 23 12 = true) := ⟨by decide +kernel⟩

private theorem region1 : Region 373 509 73 96 :=
  pass_sound 373 136 73 23 12 cert1.down

set_option maxRecDepth 50000 in
private def cert2 : PLift (pass 509 314 96 46 18 = true) := ⟨by decide +kernel⟩

private theorem region2 : Region 509 823 96 142 :=
  pass_sound 509 314 96 46 18 cert2.down

set_option maxRecDepth 50000 in
private def cert3 : PLift (pass 823 306 142 46 20 = true) := ⟨by decide +kernel⟩

private theorem region3 : Region 823 1129 142 188 :=
  pass_sound 823 306 142 46 20 cert3.down

set_option maxRecDepth 50000 in
private def cert4 : PLift (pass 1129 172 188 23 22 = true) := ⟨by decide +kernel⟩

private theorem region4 : Region 1129 1301 188 211 :=
  pass_sound 1129 172 188 23 22 cert4.down

set_option maxRecDepth 50000 in
private def cert5 : PLift (pass 1301 182 211 23 34 = true) := ⟨by decide +kernel⟩

private theorem region5 : Region 1301 1483 211 234 :=
  pass_sound 1301 182 211 23 34 cert5.down

set_option maxRecDepth 50000 in
private def cert6 : PLift (pass 1483 696 234 92 24 = true) := ⟨by decide +kernel⟩

private theorem region6 : Region 1483 2179 234 326 :=
  pass_sound 1483 696 234 92 24 cert6.down

set_option maxRecDepth 50000 in
private def cert7 : PLift (pass 2179 708 326 91 26 = true) := ⟨by decide +kernel⟩

private theorem region7 : Region 2179 2887 326 417 :=
  pass_sound 2179 708 326 91 26 cert7.down

set_option maxRecDepth 50000 in
private def cert8 : PLift (pass 2887 1534 417 183 30 = true) := ⟨by decide +kernel⟩

private theorem region8 : Region 2887 4421 417 600 :=
  pass_sound 2887 1534 417 183 30 cert8.down

set_option maxRecDepth 50000 in
private def cert9 : PLift (pass 4421 1586 600 183 32 = true) := ⟨by decide +kernel⟩

private theorem region9 : Region 4421 6007 600 783 :=
  pass_sound 4421 1586 600 183 32 cert9.down

set_option maxRecDepth 50000 in
private def cert10 : PLift (pass 6007 3276 783 366 34 = true) := ⟨by decide +kernel⟩

private theorem region10 : Region 6007 9283 783 1149 :=
  pass_sound 6007 3276 783 366 34 cert10.down

set_option maxRecDepth 50000 in
private def cert11 : PLift (pass 9283 3414 1149 366 36 = true) := ⟨by decide +kernel⟩

private theorem region11 : Region 9283 12697 1149 1515 :=
  pass_sound 9283 3414 1149 366 36 cert11.down

set_option maxRecDepth 50000 in
private def cert12 : PLift (pass 12697 3496 1515 367 44 = true) := ⟨by decide +kernel⟩

private theorem region12 : Region 12697 16193 1515 1882 :=
  pass_sound 12697 3496 1515 367 44 cert12.down

set_option maxRecDepth 50000 in
private def cert13 : PLift (pass 16193 3696 1882 366 52 = true) := ⟨by decide +kernel⟩

private theorem region13 : Region 16193 19889 1882 2248 :=
  pass_sound 16193 3696 1882 366 52 cert13.down

set_option maxRecDepth 50000 in
private def cert14 : PLift (pass 19889 7350 2248 732 52 = true) := ⟨by decide +kernel⟩

private theorem region14 : Region 19889 27239 2248 2980 :=
  pass_sound 19889 7350 2248 732 52 cert14.down

set_option maxRecDepth 50000 in
private def cert15 : PLift (pass 27239 3840 2980 367 48 = true) := ⟨by decide +kernel⟩

private theorem region15 : Region 27239 31079 2980 3347 :=
  pass_sound 27239 3840 2980 367 48 cert15.down

set_option maxRecDepth 50000 in
private def cert16 : PLift (pass 31079 3684 3347 366 72 = true) := ⟨by decide +kernel⟩

private theorem region16 : Region 31079 34763 3347 3713 :=
  pass_sound 31079 3684 3347 366 72 cert16.down

set_option maxRecDepth 50000 in
private def cert17 : PLift (pass 34763 7728 3713 732 54 = true) := ⟨by decide +kernel⟩

private theorem region17 : Region 34763 42491 3713 4445 :=
  pass_sound 34763 7728 3713 732 54 cert17.down

set_option maxRecDepth 50000 in
private def cert18 : PLift (pass 42491 15900 4445 1465 60 = true) := ⟨by decide +kernel⟩

private theorem region18 : Region 42491 58391 4445 5910 :=
  pass_sound 42491 15900 4445 1465 60 cert18.down

set_option maxRecDepth 50000 in
private def cert19 : PLift (pass 58391 33032 5910 2930 64 = true) := ⟨by decide +kernel⟩

private theorem region19 : Region 58391 91423 5910 8840 :=
  pass_sound 58391 33032 5910 2930 64 cert19.down

set_option maxRecDepth 50000 in
private def cert20 : PLift (pass 91423 33984 8840 2929 64 = true) := ⟨by decide +kernel⟩

private theorem region20 : Region 91423 125407 8840 11769 :=
  pass_sound 91423 33984 8840 2929 64 cert20.down

set_option maxRecDepth 50000 in
private def cert21 : PLift (pass 125407 34762 11769 2930 86 = true) := ⟨by decide +kernel⟩

private theorem region21 : Region 125407 160169 11769 14699 :=
  pass_sound 125407 34762 11769 2930 86 cert21.down

set_option maxRecDepth 50000 in
private def cert22 : PLift (pass 160169 35540 14699 2930 78 = true) := ⟨by decide +kernel⟩

private theorem region22 : Region 160169 195709 14699 17629 :=
  pass_sound 160169 35540 14699 2930 78 cert22.down

set_option maxRecDepth 50000 in
private def cert23 : PLift (pass 195709 72252 17629 5859 82 = true) := ⟨by decide +kernel⟩

private theorem region23 : Region 195709 267961 17629 23488 :=
  pass_sound 195709 72252 17629 5859 82 cert23.down

set_option maxRecDepth 50000 in
private def cert24 : PLift (pass 267961 74110 23488 5860 86 = true) := ⟨by decide +kernel⟩

private theorem region24 : Region 267961 342071 23488 29348 :=
  pass_sound 267961 74110 23488 5860 86 cert24.down

set_option maxRecDepth 50000 in
private def cert25 : PLift (pass 342071 75660 29348 5859 112 = true) := ⟨by decide +kernel⟩

private theorem region25 : Region 342071 417731 29348 35207 :=
  pass_sound 342071 75660 29348 5859 112 cert25.down

set_option maxRecDepth 50000 in
private def cert26 : PLift (pass 417731 76242 35207 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region26 : Region 417731 493973 35207 41066 :=
  pass_sound 417731 76242 35207 5859 114 cert26.down

set_option maxRecDepth 50000 in
private def cert27 : PLift (pass 493973 77306 41066 5859 88 = true) := ⟨by decide +kernel⟩

private theorem region27 : Region 493973 571279 41066 46925 :=
  pass_sound 493973 77306 41066 5859 88 cert27.down

set_option maxRecDepth 50000 in
private def cert28 : PLift (pass 571279 78222 46925 5860 98 = true) := ⟨by decide +kernel⟩

private theorem region28 : Region 571279 649501 46925 52785 :=
  pass_sound 571279 78222 46925 5860 98 cert28.down

set_option maxRecDepth 50000 in
private def cert29 : PLift (pass 649501 78612 52785 5859 82 = true) := ⟨by decide +kernel⟩

private theorem region29 : Region 649501 728113 52785 58644 :=
  pass_sound 649501 78612 52785 5859 82 cert29.down

set_option maxRecDepth 50000 in
private def cert30 : PLift (pass 728113 79380 58644 5859 78 = true) := ⟨by decide +kernel⟩

private theorem region30 : Region 728113 807493 58644 64503 :=
  pass_sound 728113 79380 58644 5859 78 cert30.down

set_option maxRecDepth 50000 in
private def cert31 : PLift (pass 807493 79894 64503 5859 100 = true) := ⟨by decide +kernel⟩

private theorem region31 : Region 807493 887387 64503 70362 :=
  pass_sound 807493 79894 64503 5859 100 cert31.down

set_option maxRecDepth 50000 in
private def cert32 : PLift (pass 887387 80864 70362 5860 92 = true) := ⟨by decide +kernel⟩

private theorem region32 : Region 887387 968251 70362 76222 :=
  pass_sound 887387 80864 70362 5860 92 cert32.down

set_option maxRecDepth 50000 in
private def cert33 : PLift (pass 968251 81046 76222 5859 84 = true) := ⟨by decide +kernel⟩

private theorem region33 : Region 968251 1049297 76222 82081 :=
  pass_sound 968251 81046 76222 5859 84 cert33.down

set_option maxRecDepth 50000 in
private def cert34 : PLift (pass 1049297 81510 82081 5859 106 = true) := ⟨by decide +kernel⟩

private theorem region34 : Region 1049297 1130807 82081 87940 :=
  pass_sound 1049297 81510 82081 5859 106 cert34.down

set_option maxRecDepth 50000 in
private def cert35 : PLift (pass 1130807 81666 87940 5859 98 = true) := ⟨by decide +kernel⟩

private theorem region35 : Region 1130807 1212473 87940 93799 :=
  pass_sound 1130807 81666 87940 5859 98 cert35.down

set_option maxRecDepth 50000 in
private def cert36 : PLift (pass 1212473 82368 93799 5860 96 = true) := ⟨by decide +kernel⟩

private theorem region36 : Region 1212473 1294841 93799 99659 :=
  pass_sound 1212473 82368 93799 5860 96 cert36.down

set_option maxRecDepth 50000 in
private def cert37 : PLift (pass 1294841 82950 99659 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region37 : Region 1294841 1377791 99659 105518 :=
  pass_sound 1294841 82950 99659 5859 132 cert37.down

set_option maxRecDepth 50000 in
private def cert38 : PLift (pass 1377791 82842 105518 5859 104 = true) := ⟨by decide +kernel⟩

private theorem region38 : Region 1377791 1460633 105518 111377 :=
  pass_sound 1377791 82842 105518 5859 104 cert38.down

set_option maxRecDepth 50000 in
private def cert39 : PLift (pass 1460633 83394 111377 5859 110 = true) := ⟨by decide +kernel⟩

private theorem region39 : Region 1460633 1544027 111377 117236 :=
  pass_sound 1460633 83394 111377 5859 110 cert39.down

set_option maxRecDepth 50000 in
private def cert40 : PLift (pass 1544027 83766 117236 5860 132 = true) := ⟨by decide +kernel⟩

private theorem region40 : Region 1544027 1627793 117236 123096 :=
  pass_sound 1544027 83766 117236 5860 132 cert40.down

set_option maxRecDepth 50000 in
private def cert41 : PLift (pass 1627793 83960 123096 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region41 : Region 1627793 1711753 123096 128955 :=
  pass_sound 1627793 83960 123096 5859 126 cert41.down

set_option maxRecDepth 50000 in
private def cert42 : PLift (pass 1711753 84556 128955 5859 102 = true) := ⟨by decide +kernel⟩

private theorem region42 : Region 1711753 1796309 128955 134814 :=
  pass_sound 1711753 84556 128955 5859 102 cert42.down

set_option maxRecDepth 50000 in
private def cert43 : PLift (pass 1796309 84204 134814 5859 90 = true) := ⟨by decide +kernel⟩

private theorem region43 : Region 1796309 1880513 134814 140673 :=
  pass_sound 1796309 84204 134814 5859 90 cert43.down

set_option maxRecDepth 50000 in
private def cert44 : PLift (pass 1880513 84564 140673 5860 126 = true) := ⟨by decide +kernel⟩

private theorem region44 : Region 1880513 1965077 140673 146533 :=
  pass_sound 1880513 84564 140673 5860 126 cert44.down

set_option maxRecDepth 50000 in
private def cert45 : PLift (pass 1965077 85086 146533 5859 148 = true) := ⟨by decide +kernel⟩

private theorem region45 : Region 1965077 2050163 146533 152392 :=
  pass_sound 1965077 85086 146533 5859 148 cert45.down

set_option maxRecDepth 50000 in
private def cert46 : PLift (pass 2050163 85500 152392 5859 106 = true) := ⟨by decide +kernel⟩

private theorem region46 : Region 2050163 2135663 152392 158251 :=
  pass_sound 2050163 85500 152392 5859 106 cert46.down

set_option maxRecDepth 50000 in
private def cert47 : PLift (pass 2135663 85718 158251 5859 96 = true) := ⟨by decide +kernel⟩

private theorem region47 : Region 2135663 2221381 158251 164110 :=
  pass_sound 2135663 85718 158251 5859 96 cert47.down

set_option maxRecDepth 50000 in
private def cert48 : PLift (pass 2221381 85470 164110 5860 108 = true) := ⟨by decide +kernel⟩

private theorem region48 : Region 2221381 2306851 164110 169970 :=
  pass_sound 2221381 85470 164110 5860 108 cert48.down

set_option maxRecDepth 50000 in
private def cert49 : PLift (pass 2306851 86250 169970 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region49 : Region 2306851 2393101 169970 175829 :=
  pass_sound 2306851 86250 169970 5859 108 cert49.down

set_option maxRecDepth 50000 in
private def cert50 : PLift (pass 2393101 86568 175829 5859 90 = true) := ⟨by decide +kernel⟩

private theorem region50 : Region 2393101 2479669 175829 181688 :=
  pass_sound 2393101 86568 175829 5859 90 cert50.down

set_option maxRecDepth 50000 in
private def cert51 : PLift (pass 2479669 86472 181688 5859 96 = true) := ⟨by decide +kernel⟩

private theorem region51 : Region 2479669 2566141 181688 187547 :=
  pass_sound 2479669 86472 181688 5859 96 cert51.down

set_option maxRecDepth 50000 in
private def cert52 : PLift (pass 2566141 85990 187547 5860 112 = true) := ⟨by decide +kernel⟩

private theorem region52 : Region 2566141 2652131 187547 193407 :=
  pass_sound 2566141 85990 187547 5860 112 cert52.down

set_option maxRecDepth 50000 in
private def cert53 : PLift (pass 2652131 87150 193407 5859 96 = true) := ⟨by decide +kernel⟩

private theorem region53 : Region 2652131 2739281 193407 199266 :=
  pass_sound 2652131 87150 193407 5859 96 cert53.down

set_option maxRecDepth 50000 in
private def cert54 : PLift (pass 2739281 86198 199266 5860 100 = true) := ⟨by decide +kernel⟩

private theorem region54 : Region 2739281 2825479 199266 205126 :=
  pass_sound 2739281 86198 199266 5860 100 cert54.down

set_option maxRecDepth 50000 in
private def cert55 : PLift (pass 2825479 87588 205126 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region55 : Region 2825479 2913067 205126 210985 :=
  pass_sound 2825479 87588 205126 5859 120 cert55.down

set_option maxRecDepth 50000 in
private def cert56 : PLift (pass 2913067 87456 210985 5860 94 = true) := ⟨by decide +kernel⟩

private theorem region56 : Region 2913067 3000523 210985 216845 :=
  pass_sound 2913067 87456 210985 5860 94 cert56.down

set_option maxRecDepth 50000 in
private def cert57 : PLift (pass 3000523 87598 216845 5859 110 = true) := ⟨by decide +kernel⟩

private theorem region57 : Region 3000523 3088121 216845 222704 :=
  pass_sound 3000523 87598 216845 5859 110 cert57.down

set_option maxRecDepth 50000 in
private def cert58 : PLift (pass 3088121 87486 222704 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region58 : Region 3088121 3175607 222704 228563 :=
  pass_sound 3088121 87486 222704 5859 122 cert58.down

set_option maxRecDepth 50000 in
private def cert59 : PLift (pass 3175607 87032 228563 5859 110 = true) := ⟨by decide +kernel⟩

private theorem region59 : Region 3175607 3262639 228563 234422 :=
  pass_sound 3175607 87032 228563 5859 110 cert59.down

set_option maxRecDepth 50000 in
private def cert60 : PLift (pass 3262639 88188 234422 5860 108 = true) := ⟨by decide +kernel⟩

private theorem region60 : Region 3262639 3350827 234422 240282 :=
  pass_sound 3262639 88188 234422 5860 108 cert60.down

set_option maxRecDepth 50000 in
private def cert61 : PLift (pass 3350827 87756 240282 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region61 : Region 3350827 3438583 240282 246141 :=
  pass_sound 3350827 87756 240282 5859 108 cert61.down

set_option maxRecDepth 50000 in
private def cert62 : PLift (pass 3438583 89826 246141 5859 110 = true) := ⟨by decide +kernel⟩

private theorem region62 : Region 3438583 3528409 246141 252000 :=
  pass_sound 3438583 89826 246141 5859 110 cert62.down

set_option maxRecDepth 50000 in
private def cert63 : PLift (pass 3528409 88122 252000 5859 112 = true) := ⟨by decide +kernel⟩

private theorem region63 : Region 3528409 3616531 252000 257859 :=
  pass_sound 3528409 88122 252000 5859 112 cert63.down

set_option maxRecDepth 50000 in
private def cert64 : PLift (pass 3616531 88288 257859 5860 92 = true) := ⟨by decide +kernel⟩

private theorem region64 : Region 3616531 3704819 257859 263719 :=
  pass_sound 3616531 88288 257859 5860 92 cert64.down

set_option maxRecDepth 50000 in
private def cert65 : PLift (pass 3704819 89018 263719 5859 96 = true) := ⟨by decide +kernel⟩

private theorem region65 : Region 3704819 3793837 263719 269578 :=
  pass_sound 3704819 89018 263719 5859 96 cert65.down

set_option maxRecDepth 50000 in
private def cert66 : PLift (pass 3793837 88750 269578 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region66 : Region 3793837 3882587 269578 275437 :=
  pass_sound 3793837 88750 269578 5859 138 cert66.down

set_option maxRecDepth 50000 in
private def cert67 : PLift (pass 3882587 88836 275437 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region67 : Region 3882587 3971423 275437 281296 :=
  pass_sound 3882587 88836 275437 5859 132 cert67.down

set_option maxRecDepth 50000 in
private def cert68 : PLift (pass 3971423 88946 281296 5860 102 = true) := ⟨by decide +kernel⟩

private theorem region68 : Region 3971423 4060369 281296 287156 :=
  pass_sound 3971423 88946 281296 5860 102 cert68.down

set_option maxRecDepth 50000 in
private def cert69 : PLift (pass 4060369 89674 287156 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region69 : Region 4060369 4150043 287156 293015 :=
  pass_sound 4060369 89674 287156 5859 114 cert69.down

set_option maxRecDepth 50000 in
private def cert70 : PLift (pass 4150043 89288 293015 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region70 : Region 4150043 4239331 293015 298874 :=
  pass_sound 4150043 89288 293015 5859 114 cert70.down

set_option maxRecDepth 50000 in
private def cert71 : PLift (pass 4239331 89722 298874 5859 106 = true) := ⟨by decide +kernel⟩

private theorem region71 : Region 4239331 4329053 298874 304733 :=
  pass_sound 4239331 89722 298874 5859 106 cert71.down

set_option maxRecDepth 50000 in
private def cert72 : PLift (pass 4329053 90084 304733 5860 100 = true) := ⟨by decide +kernel⟩

private theorem region72 : Region 4329053 4419137 304733 310593 :=
  pass_sound 4329053 90084 304733 5860 100 cert72.down

set_option maxRecDepth 50000 in
private def cert73 : PLift (pass 4419137 88400 310593 5859 104 = true) := ⟨by decide +kernel⟩

private theorem region73 : Region 4419137 4507537 310593 316452 :=
  pass_sound 4419137 88400 310593 5859 104 cert73.down

set_option maxRecDepth 50000 in
private def cert74 : PLift (pass 4507537 90310 316452 5859 104 = true) := ⟨by decide +kernel⟩

private theorem region74 : Region 4507537 4597847 316452 322311 :=
  pass_sound 4507537 90310 316452 5859 104 cert74.down

set_option maxRecDepth 50000 in
private def cert75 : PLift (pass 4597847 89804 322311 5859 154 = true) := ⟨by decide +kernel⟩

private theorem region75 : Region 4597847 4687651 322311 328170 :=
  pass_sound 4597847 89804 322311 5859 154 cert75.down

set_option maxRecDepth 50000 in
private def cert76 : PLift (pass 4687651 90478 328170 5860 126 = true) := ⟨by decide +kernel⟩

private theorem region76 : Region 4687651 4778129 328170 334030 :=
  pass_sound 4687651 90478 328170 5860 126 cert76.down

set_option maxRecDepth 50000 in
private def cert77 : PLift (pass 4778129 90078 334030 5859 100 = true) := ⟨by decide +kernel⟩

private theorem region77 : Region 4778129 4868207 334030 339889 :=
  pass_sound 4778129 90078 334030 5859 100 cert77.down

set_option maxRecDepth 50000 in
private def cert78 : PLift (pass 4868207 89516 339889 5859 96 = true) := ⟨by decide +kernel⟩

private theorem region78 : Region 4868207 4957723 339889 345748 :=
  pass_sound 4868207 89516 339889 5859 96 cert78.down

set_option maxRecDepth 50000 in
private def cert79 : PLift (pass 4957723 90498 345748 5859 110 = true) := ⟨by decide +kernel⟩

private theorem region79 : Region 4957723 5048221 345748 351607 :=
  pass_sound 4957723 90498 345748 5859 110 cert79.down

set_option maxRecDepth 50000 in
private def cert80 : PLift (pass 5048221 90436 351607 5860 104 = true) := ⟨by decide +kernel⟩

private theorem region80 : Region 5048221 5138657 351607 357467 :=
  pass_sound 5048221 90436 351607 5860 104 cert80.down

set_option maxRecDepth 50000 in
private def cert81 : PLift (pass 5138657 90774 357467 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region81 : Region 5138657 5229431 357467 363326 :=
  pass_sound 5138657 90774 357467 5859 108 cert81.down

set_option maxRecDepth 50000 in
private def cert82 : PLift (pass 5229431 90480 363326 5859 98 = true) := ⟨by decide +kernel⟩

private theorem region82 : Region 5229431 5319911 363326 369185 :=
  pass_sound 5229431 90480 363326 5859 98 cert82.down

set_option maxRecDepth 50000 in
private def cert83 : PLift (pass 5319911 90882 369185 5859 102 = true) := ⟨by decide +kernel⟩

private theorem region83 : Region 5319911 5410793 369185 375044 :=
  pass_sound 5319911 90882 369185 5859 102 cert83.down

set_option maxRecDepth 50000 in
private def cert84 : PLift (pass 5410793 90894 375044 5860 96 = true) := ⟨by decide +kernel⟩

private theorem region84 : Region 5410793 5501687 375044 380904 :=
  pass_sound 5410793 90894 375044 5860 96 cert84.down

set_option maxRecDepth 50000 in
private def cert85 : PLift (pass 5501687 91652 380904 5859 130 = true) := ⟨by decide +kernel⟩

private theorem region85 : Region 5501687 5593339 380904 386763 :=
  pass_sound 5501687 91652 380904 5859 130 cert85.down

set_option maxRecDepth 50000 in
private def cert86 : PLift (pass 5593339 91882 386763 5860 108 = true) := ⟨by decide +kernel⟩

private theorem region86 : Region 5593339 5685221 386763 392623 :=
  pass_sound 5593339 91882 386763 5860 108 cert86.down

set_option maxRecDepth 50000 in
private def cert87 : PLift (pass 5685221 90888 392623 5859 100 = true) := ⟨by decide +kernel⟩

private theorem region87 : Region 5685221 5776109 392623 398482 :=
  pass_sound 5685221 90888 392623 5859 100 cert87.down

set_option maxRecDepth 50000 in
private def cert88 : PLift (pass 5776109 91860 398482 5860 126 = true) := ⟨by decide +kernel⟩

private theorem region88 : Region 5776109 5867969 398482 404342 :=
  pass_sound 5776109 91860 398482 5860 126 cert88.down

set_option maxRecDepth 50000 in
private def cert89 : PLift (pass 5867969 90348 404342 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region89 : Region 5867969 5958317 404342 410201 :=
  pass_sound 5867969 90348 404342 5859 132 cert89.down

set_option maxRecDepth 50000 in
private def cert90 : PLift (pass 5958317 92022 410201 5859 146 = true) := ⟨by decide +kernel⟩

private theorem region90 : Region 5958317 6050339 410201 416060 :=
  pass_sound 5958317 92022 410201 5859 146 cert90.down

set_option maxRecDepth 50000 in
private def cert91 : PLift (pass 6050339 91340 416060 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region91 : Region 6050339 6141679 416060 421919 :=
  pass_sound 6050339 91340 416060 5859 126 cert91.down

set_option maxRecDepth 50000 in
private def cert92 : PLift (pass 6141679 92064 421919 5860 118 = true) := ⟨by decide +kernel⟩

private theorem region92 : Region 6141679 6233743 421919 427779 :=
  pass_sound 6141679 92064 421919 5860 118 cert92.down

set_option maxRecDepth 50000 in
private def cert93 : PLift (pass 6233743 90658 427779 5859 100 = true) := ⟨by decide +kernel⟩

private theorem region93 : Region 6233743 6324401 427779 433638 :=
  pass_sound 6233743 90658 427779 5859 100 cert93.down

set_option maxRecDepth 50000 in
private def cert94 : PLift (pass 6324401 92732 433638 5859 136 = true) := ⟨by decide +kernel⟩

private theorem region94 : Region 6324401 6417133 433638 439497 :=
  pass_sound 6324401 92732 433638 5859 136 cert94.down

set_option maxRecDepth 50000 in
private def cert95 : PLift (pass 6417133 92176 439497 5859 100 = true) := ⟨by decide +kernel⟩

private theorem region95 : Region 6417133 6509309 439497 445356 :=
  pass_sound 6417133 92176 439497 5859 100 cert95.down

set_option maxRecDepth 50000 in
private def cert96 : PLift (pass 6509309 91640 445356 5860 96 = true) := ⟨by decide +kernel⟩

private theorem region96 : Region 6509309 6600949 445356 451216 :=
  pass_sound 6509309 91640 445356 5860 96 cert96.down

set_option maxRecDepth 50000 in
private def cert97 : PLift (pass 6600949 92524 451216 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region97 : Region 6600949 6693473 451216 457075 :=
  pass_sound 6600949 92524 451216 5859 122 cert97.down

set_option maxRecDepth 50000 in
private def cert98 : PLift (pass 6693473 91530 457075 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region98 : Region 6693473 6785003 457075 462934 :=
  pass_sound 6693473 91530 457075 5859 126 cert98.down

set_option maxRecDepth 50000 in
private def cert99 : PLift (pass 6785003 91604 462934 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region99 : Region 6785003 6876607 462934 468793 :=
  pass_sound 6785003 91604 462934 5859 124 cert99.down

set_option maxRecDepth 50000 in
private def cert100 : PLift (pass 6876607 91854 468793 5860 134 = true) := ⟨by decide +kernel⟩

private theorem region100 : Region 6876607 6968461 468793 474653 :=
  pass_sound 6876607 91854 468793 5860 134 cert100.down

set_option maxRecDepth 50000 in
private def cert101 : PLift (pass 6968461 91896 474653 5859 106 = true) := ⟨by decide +kernel⟩

private theorem region101 : Region 6968461 7060357 474653 480512 :=
  pass_sound 6968461 91896 474653 5859 106 cert101.down

set_option maxRecDepth 50000 in
private def cert102 : PLift (pass 7060357 92842 480512 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region102 : Region 7060357 7153199 480512 486371 :=
  pass_sound 7060357 92842 480512 5859 126 cert102.down

set_option maxRecDepth 50000 in
private def cert103 : PLift (pass 7153199 92738 486371 5859 148 = true) := ⟨by decide +kernel⟩

private theorem region103 : Region 7153199 7245937 486371 492230 :=
  pass_sound 7153199 92738 486371 5859 148 cert103.down

set_option maxRecDepth 50000 in
private def cert104 : PLift (pass 7245937 92670 492230 5860 104 = true) := ⟨by decide +kernel⟩

private theorem region104 : Region 7245937 7338607 492230 498090 :=
  pass_sound 7245937 92670 492230 5860 104 cert104.down

set_option maxRecDepth 50000 in
private def cert105 : PLift (pass 7338607 92812 498090 5859 112 = true) := ⟨by decide +kernel⟩

private theorem region105 : Region 7338607 7431419 498090 503949 :=
  pass_sound 7338607 92812 498090 5859 112 cert105.down

set_option maxRecDepth 50000 in
private def cert106 : PLift (pass 7431419 93344 503949 5859 112 = true) := ⟨by decide +kernel⟩

private theorem region106 : Region 7431419 7524763 503949 509808 :=
  pass_sound 7431419 93344 503949 5859 112 cert106.down

set_option maxRecDepth 50000 in
private def cert107 : PLift (pass 7524763 92530 509808 5859 112 = true) := ⟨by decide +kernel⟩

private theorem region107 : Region 7524763 7617293 509808 515667 :=
  pass_sound 7524763 92530 509808 5859 112 cert107.down

set_option maxRecDepth 50000 in
private def cert108 : PLift (pass 7617293 92834 515667 5860 140 = true) := ⟨by decide +kernel⟩

private theorem region108 : Region 7617293 7710127 515667 521527 :=
  pass_sound 7617293 92834 515667 5860 140 cert108.down

set_option maxRecDepth 50000 in
private def cert109 : PLift (pass 7710127 93700 521527 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region109 : Region 7710127 7803827 521527 527386 :=
  pass_sound 7710127 93700 521527 5859 138 cert109.down

set_option maxRecDepth 50000 in
private def cert110 : PLift (pass 7803827 91920 527386 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region110 : Region 7803827 7895747 527386 533245 :=
  pass_sound 7803827 91920 527386 5859 120 cert110.down

set_option maxRecDepth 50000 in
private def cert111 : PLift (pass 7895747 93110 533245 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region111 : Region 7895747 7988857 533245 539104 :=
  pass_sound 7895747 93110 533245 5859 108 cert111.down

set_option maxRecDepth 50000 in
private def cert112 : PLift (pass 7988857 93972 539104 5860 132 = true) := ⟨by decide +kernel⟩

private theorem region112 : Region 7988857 8082829 539104 544964 :=
  pass_sound 7988857 93972 539104 5860 132 cert112.down

set_option maxRecDepth 50000 in
private def cert113 : PLift (pass 8082829 93630 544964 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region113 : Region 8082829 8176459 544964 550823 :=
  pass_sound 8082829 93630 544964 5859 108 cert113.down

set_option maxRecDepth 50000 in
private def cert114 : PLift (pass 8176459 92988 550823 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region114 : Region 8176459 8269447 550823 556682 :=
  pass_sound 8176459 92988 550823 5859 114 cert114.down

set_option maxRecDepth 50000 in
private def cert115 : PLift (pass 8269447 93280 556682 5859 104 = true) := ⟨by decide +kernel⟩

private theorem region115 : Region 8269447 8362727 556682 562541 :=
  pass_sound 8269447 93280 556682 5859 104 cert115.down

set_option maxRecDepth 50000 in
private def cert116 : PLift (pass 8362727 94070 562541 5860 152 = true) := ⟨by decide +kernel⟩

private theorem region116 : Region 8362727 8456797 562541 568401 :=
  pass_sound 8362727 94070 562541 5860 152 cert116.down

set_option maxRecDepth 50000 in
private def cert117 : PLift (pass 8456797 92922 568401 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region117 : Region 8456797 8549719 568401 574260 :=
  pass_sound 8456797 92922 568401 5859 126 cert117.down

set_option maxRecDepth 50000 in
private def cert118 : PLift (pass 8549719 92872 574260 5860 104 = true) := ⟨by decide +kernel⟩

private theorem region118 : Region 8549719 8642591 574260 580120 :=
  pass_sound 8549719 92872 574260 5860 104 cert118.down

set_option maxRecDepth 50000 in
private def cert119 : PLift (pass 8642591 93288 580120 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region119 : Region 8642591 8735879 580120 585979 :=
  pass_sound 8642591 93288 580120 5859 120 cert119.down

set_option maxRecDepth 50000 in
private def cert120 : PLift (pass 8735879 93434 585979 5860 116 = true) := ⟨by decide +kernel⟩

private theorem region120 : Region 8735879 8829313 585979 591839 :=
  pass_sound 8735879 93434 585979 5860 116 cert120.down

set_option maxRecDepth 50000 in
private def cert121 : PLift (pass 8829313 94300 591839 5859 140 = true) := ⟨by decide +kernel⟩

private theorem region121 : Region 8829313 8923613 591839 597698 :=
  pass_sound 8829313 94300 591839 5859 140 cert121.down

set_option maxRecDepth 50000 in
private def cert122 : PLift (pass 8923613 94398 597698 5859 102 = true) := ⟨by decide +kernel⟩

private theorem region122 : Region 8923613 9018011 597698 603557 :=
  pass_sound 8923613 94398 597698 5859 102 cert122.down

set_option maxRecDepth 50000 in
private def cert123 : PLift (pass 9018011 93888 603557 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region123 : Region 9018011 9111899 603557 609416 :=
  pass_sound 9018011 93888 603557 5859 108 cert123.down

set_option maxRecDepth 50000 in
private def cert124 : PLift (pass 9111899 94224 609416 5860 116 = true) := ⟨by decide +kernel⟩

private theorem region124 : Region 9111899 9206123 609416 615276 :=
  pass_sound 9111899 94224 609416 5860 116 cert124.down

set_option maxRecDepth 50000 in
private def cert125 : PLift (pass 9206123 93264 615276 5859 136 = true) := ⟨by decide +kernel⟩

private theorem region125 : Region 9206123 9299387 615276 621135 :=
  pass_sound 9206123 93264 615276 5859 136 cert125.down

set_option maxRecDepth 50000 in
private def cert126 : PLift (pass 9299387 94040 621135 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region126 : Region 9299387 9393427 621135 626994 :=
  pass_sound 9299387 94040 621135 5859 108 cert126.down

set_option maxRecDepth 50000 in
private def cert127 : PLift (pass 9393427 94780 626994 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region127 : Region 9393427 9488207 626994 632853 :=
  pass_sound 9393427 94780 626994 5859 120 cert127.down

set_option maxRecDepth 50000 in
private def cert128 : PLift (pass 9488207 93896 632853 5860 104 = true) := ⟨by decide +kernel⟩

private theorem region128 : Region 9488207 9582103 632853 638713 :=
  pass_sound 9488207 93896 632853 5860 104 cert128.down

set_option maxRecDepth 50000 in
private def cert129 : PLift (pass 9582103 93858 638713 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region129 : Region 9582103 9675961 638713 644572 :=
  pass_sound 9582103 93858 638713 5859 108 cert129.down

set_option maxRecDepth 50000 in
private def cert130 : PLift (pass 9675961 94686 644572 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region130 : Region 9675961 9770647 644572 650431 :=
  pass_sound 9675961 94686 644572 5859 124 cert130.down

set_option maxRecDepth 50000 in
private def cert131 : PLift (pass 9770647 94480 650431 5859 128 = true) := ⟨by decide +kernel⟩

private theorem region131 : Region 9770647 9865127 650431 656290 :=
  pass_sound 9770647 94480 650431 5859 128 cert131.down

set_option maxRecDepth 50000 in
private def cert132 : PLift (pass 9865127 95042 656290 5860 116 = true) := ⟨by decide +kernel⟩

private theorem region132 : Region 9865127 9960169 656290 662150 :=
  pass_sound 9865127 95042 656290 5860 116 cert132.down

set_option maxRecDepth 50000 in
private def cert133 : PLift (pass 9960169 94518 662150 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region133 : Region 9960169 10054687 662150 668009 :=
  pass_sound 9960169 94518 662150 5859 120 cert133.down

set_option maxRecDepth 50000 in
private def cert134 : PLift (pass 10054687 94420 668009 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region134 : Region 10054687 10149107 668009 673868 :=
  pass_sound 10054687 94420 668009 5859 126 cert134.down

set_option maxRecDepth 50000 in
private def cert135 : PLift (pass 10149107 95430 673868 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region135 : Region 10149107 10244537 673868 679727 :=
  pass_sound 10149107 95430 673868 5859 138 cert135.down

set_option maxRecDepth 50000 in
private def cert136 : PLift (pass 10244537 94212 679727 5860 140 = true) := ⟨by decide +kernel⟩

private theorem region136 : Region 10244537 10338749 679727 685587 :=
  pass_sound 10244537 94212 679727 5860 140 cert136.down

set_option maxRecDepth 50000 in
private def cert137 : PLift (pass 10338749 94334 685587 5859 142 = true) := ⟨by decide +kernel⟩

private theorem region137 : Region 10338749 10433083 685587 691446 :=
  pass_sound 10338749 94334 685587 5859 142 cert137.down

set_option maxRecDepth 50000 in
private def cert138 : PLift (pass 10433083 94386 691446 5859 110 = true) := ⟨by decide +kernel⟩

private theorem region138 : Region 10433083 10527469 691446 697305 :=
  pass_sound 10433083 94386 691446 5859 110 cert138.down

set_option maxRecDepth 50000 in
private def cert139 : PLift (pass 10527469 95064 697305 5859 106 = true) := ⟨by decide +kernel⟩

private theorem region139 : Region 10527469 10622533 697305 703164 :=
  pass_sound 10527469 95064 697305 5859 106 cert139.down

set_option maxRecDepth 50000 in
private def cert140 : PLift (pass 10622533 93376 703164 5860 108 = true) := ⟨by decide +kernel⟩

private theorem region140 : Region 10622533 10715909 703164 709024 :=
  pass_sound 10622533 93376 703164 5860 108 cert140.down

set_option maxRecDepth 50000 in
private def cert141 : PLift (pass 10715909 95774 709024 5859 112 = true) := ⟨by decide +kernel⟩

private theorem region141 : Region 10715909 10811683 709024 714883 :=
  pass_sound 10715909 95774 709024 5859 112 cert141.down

set_option maxRecDepth 50000 in
private def cert142 : PLift (pass 10811683 94704 714883 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region142 : Region 10811683 10906387 714883 720742 :=
  pass_sound 10811683 94704 714883 5859 120 cert142.down

set_option maxRecDepth 50000 in
private def cert143 : PLift (pass 10906387 94894 720742 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region143 : Region 10906387 11001281 720742 726601 :=
  pass_sound 10906387 94894 720742 5859 108 cert143.down

set_option maxRecDepth 50000 in
private def cert144 : PLift (pass 11001281 94838 726601 5860 132 = true) := ⟨by decide +kernel⟩

private theorem region144 : Region 11001281 11096119 726601 732461 :=
  pass_sound 11001281 94838 726601 5860 132 cert144.down

set_option maxRecDepth 50000 in
private def cert145 : PLift (pass 11096119 94770 732461 5859 154 = true) := ⟨by decide +kernel⟩

private theorem region145 : Region 11096119 11190889 732461 738320 :=
  pass_sound 11096119 94770 732461 5859 154 cert145.down

set_option maxRecDepth 50000 in
private def cert146 : PLift (pass 11190889 95830 738320 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region146 : Region 11190889 11286719 738320 744179 :=
  pass_sound 11190889 95830 738320 5859 126 cert146.down

set_option maxRecDepth 50000 in
private def cert147 : PLift (pass 11286719 95492 744179 5859 128 = true) := ⟨by decide +kernel⟩

private theorem region147 : Region 11286719 11382211 744179 750038 :=
  pass_sound 11286719 95492 744179 5859 128 cert147.down

set_option maxRecDepth 50000 in
private def cert148 : PLift (pass 11382211 94972 750038 5860 116 = true) := ⟨by decide +kernel⟩

private theorem region148 : Region 11382211 11477183 750038 755898 :=
  pass_sound 11382211 94972 750038 5860 116 cert148.down

set_option maxRecDepth 50000 in
private def cert149 : PLift (pass 11477183 95120 755898 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region149 : Region 11477183 11572303 755898 761757 :=
  pass_sound 11477183 95120 755898 5859 138 cert149.down

set_option maxRecDepth 50000 in
private def cert150 : PLift (pass 11572303 94684 761757 5860 120 = true) := ⟨by decide +kernel⟩

private theorem region150 : Region 11572303 11666987 761757 767617 :=
  pass_sound 11572303 94684 761757 5860 120 cert150.down

set_option maxRecDepth 50000 in
private def cert151 : PLift (pass 11666987 95810 767617 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region151 : Region 11666987 11762797 767617 773476 :=
  pass_sound 11666987 95810 767617 5859 126 cert151.down

set_option maxRecDepth 50000 in
private def cert152 : PLift (pass 11762797 95746 773476 5860 112 = true) := ⟨by decide +kernel⟩

private theorem region152 : Region 11762797 11858543 773476 779336 :=
  pass_sound 11762797 95746 773476 5860 112 cert152.down

set_option maxRecDepth 50000 in
private def cert153 : PLift (pass 11858543 94584 779336 5859 116 = true) := ⟨by decide +kernel⟩

private theorem region153 : Region 11858543 11953127 779336 785195 :=
  pass_sound 11858543 94584 779336 5859 116 cert153.down

set_option maxRecDepth 50000 in
private def cert154 : PLift (pass 11953127 96026 785195 5859 144 = true) := ⟨by decide +kernel⟩

private theorem region154 : Region 11953127 12049153 785195 791054 :=
  pass_sound 11953127 96026 785195 5859 144 cert154.down

set_option maxRecDepth 50000 in
private def cert155 : PLift (pass 12049153 95428 791054 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region155 : Region 12049153 12144581 791054 796913 :=
  pass_sound 12049153 95428 791054 5859 120 cert155.down

set_option maxRecDepth 50000 in
private def cert156 : PLift (pass 12144581 95760 796913 5860 120 = true) := ⟨by decide +kernel⟩

private theorem region156 : Region 12144581 12240341 796913 802773 :=
  pass_sound 12144581 95760 796913 5860 120 cert156.down

set_option maxRecDepth 50000 in
private def cert157 : PLift (pass 12240341 95366 802773 5859 116 = true) := ⟨by decide +kernel⟩

private theorem region157 : Region 12240341 12335707 802773 808632 :=
  pass_sound 12240341 95366 802773 5859 116 cert157.down

set_option maxRecDepth 50000 in
private def cert158 : PLift (pass 12335707 94756 808632 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region158 : Region 12335707 12430463 808632 814491 :=
  pass_sound 12335707 94756 808632 5859 120 cert158.down

set_option maxRecDepth 50000 in
private def cert159 : PLift (pass 12430463 96204 814491 5859 136 = true) := ⟨by decide +kernel⟩

private theorem region159 : Region 12430463 12526667 814491 820350 :=
  pass_sound 12430463 96204 814491 5859 136 cert159.down

set_option maxRecDepth 50000 in
private def cert160 : PLift (pass 12526667 96014 820350 5860 108 = true) := ⟨by decide +kernel⟩

private theorem region160 : Region 12526667 12622681 820350 826210 :=
  pass_sound 12526667 96014 820350 5860 108 cert160.down

set_option maxRecDepth 50000 in
private def cert161 : PLift (pass 12622681 95506 826210 5859 134 = true) := ⟨by decide +kernel⟩

private theorem region161 : Region 12622681 12718187 826210 832069 :=
  pass_sound 12622681 95506 826210 5859 134 cert161.down

set_option maxRecDepth 50000 in
private def cert162 : PLift (pass 12718187 95574 832069 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region162 : Region 12718187 12813761 832069 837928 :=
  pass_sound 12718187 95574 832069 5859 132 cert162.down

set_option maxRecDepth 50000 in
private def cert163 : PLift (pass 12813761 96272 837928 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region163 : Region 12813761 12910033 837928 843787 :=
  pass_sound 12813761 96272 837928 5859 132 cert163.down

set_option maxRecDepth 50000 in
private def cert164 : PLift (pass 12910033 96346 843787 5860 108 = true) := ⟨by decide +kernel⟩

private theorem region164 : Region 12910033 13006379 843787 849647 :=
  pass_sound 12910033 96346 843787 5860 108 cert164.down

set_option maxRecDepth 50000 in
private def cert165 : PLift (pass 13006379 97298 849647 5859 106 = true) := ⟨by decide +kernel⟩

private theorem region165 : Region 13006379 13103677 849647 855506 :=
  pass_sound 13006379 97298 849647 5859 106 cert165.down

set_option maxRecDepth 50000 in
private def cert166 : PLift (pass 13103677 95746 855506 5859 118 = true) := ⟨by decide +kernel⟩

private theorem region166 : Region 13103677 13199423 855506 861365 :=
  pass_sound 13103677 95746 855506 5859 118 cert166.down

set_option maxRecDepth 50000 in
private def cert167 : PLift (pass 13199423 96710 861365 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region167 : Region 13199423 13296133 861365 867224 :=
  pass_sound 13199423 96710 861365 5859 122 cert167.down

set_option maxRecDepth 50000 in
private def cert168 : PLift (pass 13296133 95568 867224 5860 128 = true) := ⟨by decide +kernel⟩

private theorem region168 : Region 13296133 13391701 867224 873084 :=
  pass_sound 13296133 95568 867224 5860 128 cert168.down

set_option maxRecDepth 50000 in
private def cert169 : PLift (pass 13391701 96850 873084 5859 116 = true) := ⟨by decide +kernel⟩

private theorem region169 : Region 13391701 13488551 873084 878943 :=
  pass_sound 13391701 96850 873084 5859 116 cert169.down

set_option maxRecDepth 50000 in
private def cert170 : PLift (pass 13488551 96782 878943 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region170 : Region 13488551 13585333 878943 884802 :=
  pass_sound 13488551 96782 878943 5859 108 cert170.down

set_option maxRecDepth 50000 in
private def cert171 : PLift (pass 13585333 95106 884802 5859 150 = true) := ⟨by decide +kernel⟩

private theorem region171 : Region 13585333 13680439 884802 890661 :=
  pass_sound 13585333 95106 884802 5859 150 cert171.down

set_option maxRecDepth 50000 in
private def cert172 : PLift (pass 13680439 96994 890661 5860 132 = true) := ⟨by decide +kernel⟩

private theorem region172 : Region 13680439 13777433 890661 896521 :=
  pass_sound 13680439 96994 890661 5860 132 cert172.down

set_option maxRecDepth 50000 in
private def cert173 : PLift (pass 13777433 95466 896521 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region173 : Region 13777433 13872899 896521 902380 :=
  pass_sound 13777433 95466 896521 5859 108 cert173.down

set_option maxRecDepth 50000 in
private def cert174 : PLift (pass 13872899 96318 902380 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region174 : Region 13872899 13969217 902380 908239 :=
  pass_sound 13872899 96318 902380 5859 114 cert174.down

set_option maxRecDepth 50000 in
private def cert175 : PLift (pass 13969217 97334 908239 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region175 : Region 13969217 14066551 908239 914098 :=
  pass_sound 13969217 97334 908239 5859 138 cert175.down

set_option maxRecDepth 50000 in
private def cert176 : PLift (pass 14066551 96040 914098 5860 138 = true) := ⟨by decide +kernel⟩

private theorem region176 : Region 14066551 14162591 914098 919958 :=
  pass_sound 14066551 96040 914098 5860 138 cert176.down

set_option maxRecDepth 50000 in
private def cert177 : PLift (pass 14162591 96932 919958 5859 142 = true) := ⟨by decide +kernel⟩

private theorem region177 : Region 14162591 14259523 919958 925817 :=
  pass_sound 14162591 96932 919958 5859 142 cert177.down

set_option maxRecDepth 50000 in
private def cert178 : PLift (pass 14259523 95446 925817 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region178 : Region 14259523 14354969 925817 931676 :=
  pass_sound 14259523 95446 925817 5859 126 cert178.down

set_option maxRecDepth 50000 in
private def cert179 : PLift (pass 14354969 96542 931676 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region179 : Region 14354969 14451511 931676 937535 :=
  pass_sound 14354969 96542 931676 5859 120 cert179.down

set_option maxRecDepth 50000 in
private def cert180 : PLift (pass 14451511 97132 937535 5860 140 = true) := ⟨by decide +kernel⟩

private theorem region180 : Region 14451511 14548643 937535 943395 :=
  pass_sound 14451511 97132 937535 5860 140 cert180.down

set_option maxRecDepth 50000 in
private def cert181 : PLift (pass 14548643 96720 943395 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region181 : Region 14548643 14645363 943395 949254 :=
  pass_sound 14548643 96720 943395 5859 114 cert181.down

set_option maxRecDepth 50000 in
private def cert182 : PLift (pass 14645363 96596 949254 5860 118 = true) := ⟨by decide +kernel⟩

private theorem region182 : Region 14645363 14741959 949254 955114 :=
  pass_sound 14645363 96596 949254 5860 118 cert182.down

set_option maxRecDepth 50000 in
private def cert183 : PLift (pass 14741959 96318 955114 5859 104 = true) := ⟨by decide +kernel⟩

private theorem region183 : Region 14741959 14838277 955114 960973 :=
  pass_sound 14741959 96318 955114 5859 104 cert183.down

set_option maxRecDepth 50000 in
private def cert184 : PLift (pass 14838277 97536 960973 5860 132 = true) := ⟨by decide +kernel⟩

private theorem region184 : Region 14838277 14935813 960973 966833 :=
  pass_sound 14838277 97536 960973 5860 132 cert184.down

set_option maxRecDepth 50000 in
private def cert185 : PLift (pass 14935813 96894 966833 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region185 : Region 14935813 15032707 966833 972692 :=
  pass_sound 14935813 96894 966833 5859 124 cert185.down

set_option maxRecDepth 50000 in
private def cert186 : PLift (pass 15032707 97266 972692 5859 116 = true) := ⟨by decide +kernel⟩

private theorem region186 : Region 15032707 15129973 972692 978551 :=
  pass_sound 15032707 97266 972692 5859 116 cert186.down

set_option maxRecDepth 50000 in
private def cert187 : PLift (pass 15129973 97366 978551 5859 154 = true) := ⟨by decide +kernel⟩

private theorem region187 : Region 15129973 15227339 978551 984410 :=
  pass_sound 15129973 97366 978551 5859 154 cert187.down

set_option maxRecDepth 50000 in
private def cert188 : PLift (pass 15227339 96122 984410 5860 110 = true) := ⟨by decide +kernel⟩

private theorem region188 : Region 15227339 15323461 984410 990270 :=
  pass_sound 15227339 96122 984410 5860 110 cert188.down

set_option maxRecDepth 50000 in
private def cert189 : PLift (pass 15323461 97848 990270 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region189 : Region 15323461 15421309 990270 996129 :=
  pass_sound 15323461 97848 990270 5859 122 cert189.down

set_option maxRecDepth 50000 in
private def cert190 : PLift (pass 15421309 97002 996129 5859 134 = true) := ⟨by decide +kernel⟩

private theorem region190 : Region 15421309 15518311 996129 1001988 :=
  pass_sound 15421309 97002 996129 5859 134 cert190.down

set_option maxRecDepth 50000 in
private def cert191 : PLift (pass 15518311 96100 1001988 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region191 : Region 15518311 15614411 1001988 1007847 :=
  pass_sound 15518311 96100 1001988 5859 120 cert191.down

set_option maxRecDepth 50000 in
private def cert192 : PLift (pass 15614411 97062 1007847 5860 134 = true) := ⟨by decide +kernel⟩

private theorem region192 : Region 15614411 15711473 1007847 1013707 :=
  pass_sound 15614411 97062 1007847 5860 134 cert192.down

set_option maxRecDepth 50000 in
private def cert193 : PLift (pass 15711473 97764 1013707 5859 116 = true) := ⟨by decide +kernel⟩

private theorem region193 : Region 15711473 15809237 1013707 1019566 :=
  pass_sound 15711473 97764 1013707 5859 116 cert193.down

set_option maxRecDepth 50000 in
private def cert194 : PLift (pass 15809237 96216 1019566 5859 134 = true) := ⟨by decide +kernel⟩

private theorem region194 : Region 15809237 15905453 1019566 1025425 :=
  pass_sound 15809237 96216 1019566 5859 134 cert194.down

set_option maxRecDepth 50000 in
private def cert195 : PLift (pass 15905453 97260 1025425 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region195 : Region 15905453 16002713 1025425 1031284 :=
  pass_sound 15905453 97260 1025425 5859 122 cert195.down

set_option maxRecDepth 50000 in
private def cert196 : PLift (pass 16002713 97610 1031284 5860 126 = true) := ⟨by decide +kernel⟩

private theorem region196 : Region 16002713 16100323 1031284 1037144 :=
  pass_sound 16002713 97610 1031284 5860 126 cert196.down

set_option maxRecDepth 50000 in
private def cert197 : PLift (pass 16100323 97666 1037144 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region197 : Region 16100323 16197989 1037144 1043003 :=
  pass_sound 16100323 97666 1037144 5859 120 cert197.down

set_option maxRecDepth 50000 in
private def cert198 : PLift (pass 16197989 96602 1043003 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region198 : Region 16197989 16294591 1043003 1048862 :=
  pass_sound 16197989 96602 1043003 5859 108 cert198.down

set_option maxRecDepth 50000 in
private def cert199 : PLift (pass 16294591 98332 1048862 5859 110 = true) := ⟨by decide +kernel⟩

private theorem region199 : Region 16294591 16392923 1048862 1054721 :=
  pass_sound 16294591 98332 1048862 5859 110 cert199.down

set_option maxRecDepth 50000 in
private def cert200 : PLift (pass 16392923 97076 1054721 5860 118 = true) := ⟨by decide +kernel⟩

private theorem region200 : Region 16392923 16489999 1054721 1060581 :=
  pass_sound 16392923 97076 1054721 5860 118 cert200.down

set_option maxRecDepth 50000 in
private def cert201 : PLift (pass 16489999 97980 1060581 5859 140 = true) := ⟨by decide +kernel⟩

private theorem region201 : Region 16489999 16587979 1060581 1066440 :=
  pass_sound 16489999 97980 1060581 5859 140 cert201.down

set_option maxRecDepth 50000 in
private def cert202 : PLift (pass 16587979 96772 1066440 5859 140 = true) := ⟨by decide +kernel⟩

private theorem region202 : Region 16587979 16684751 1066440 1072299 :=
  pass_sound 16587979 96772 1066440 5859 140 cert202.down

set_option maxRecDepth 50000 in
private def cert203 : PLift (pass 16684751 97158 1072299 5859 128 = true) := ⟨by decide +kernel⟩

private theorem region203 : Region 16684751 16781909 1072299 1078158 :=
  pass_sound 16684751 97158 1072299 5859 128 cert203.down

set_option maxRecDepth 50000 in
private def cert204 : PLift (pass 16781909 97568 1078158 5860 112 = true) := ⟨by decide +kernel⟩

private theorem region204 : Region 16781909 16879477 1078158 1084018 :=
  pass_sound 16781909 97568 1078158 5860 112 cert204.down

set_option maxRecDepth 50000 in
private def cert205 : PLift (pass 16879477 96756 1084018 5859 110 = true) := ⟨by decide +kernel⟩

private theorem region205 : Region 16879477 16976233 1084018 1089877 :=
  pass_sound 16879477 96756 1084018 5859 110 cert205.down

set_option maxRecDepth 50000 in
private def cert206 : PLift (pass 16976233 96910 1089877 5859 180 = true) := ⟨by decide +kernel⟩

private theorem region206 : Region 16976233 17073143 1089877 1095736 :=
  pass_sound 16976233 96910 1089877 5859 180 cert206.down

set_option maxRecDepth 50000 in
private def cert207 : PLift (pass 17073143 98490 1095736 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region207 : Region 17073143 17171633 1095736 1101595 :=
  pass_sound 17073143 98490 1095736 5859 120 cert207.down

set_option maxRecDepth 50000 in
private def cert208 : PLift (pass 17171633 98430 1101595 5860 120 = true) := ⟨by decide +kernel⟩

private theorem region208 : Region 17171633 17270063 1101595 1107455 :=
  pass_sound 17171633 98430 1101595 5860 120 cert208.down

set_option maxRecDepth 50000 in
private def cert209 : PLift (pass 17270063 96626 1107455 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region209 : Region 17270063 17366689 1107455 1113314 :=
  pass_sound 17270063 96626 1107455 5859 126 cert209.down

set_option maxRecDepth 50000 in
private def cert210 : PLift (pass 17366689 97350 1113314 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region210 : Region 17366689 17464039 1113314 1119173 :=
  pass_sound 17366689 97350 1113314 5859 114 cert210.down

set_option maxRecDepth 50000 in
private def cert211 : PLift (pass 17464039 96678 1119173 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region211 : Region 17464039 17560717 1119173 1125032 :=
  pass_sound 17464039 96678 1119173 5859 120 cert211.down

set_option maxRecDepth 50000 in
private def cert212 : PLift (pass 17560717 97930 1125032 5860 150 = true) := ⟨by decide +kernel⟩

private theorem region212 : Region 17560717 17658647 1125032 1130892 :=
  pass_sound 17560717 97930 1125032 5860 150 cert212.down

set_option maxRecDepth 50000 in
private def cert213 : PLift (pass 17658647 98634 1130892 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region213 : Region 17658647 17757281 1130892 1136751 :=
  pass_sound 17658647 98634 1130892 5859 120 cert213.down

set_option maxRecDepth 50000 in
private def cert214 : PLift (pass 17757281 98072 1136751 5860 152 = true) := ⟨by decide +kernel⟩

private theorem region214 : Region 17757281 17855353 1136751 1142611 :=
  pass_sound 17757281 98072 1136751 5860 152 cert214.down

set_option maxRecDepth 50000 in
private def cert215 : PLift (pass 17855353 97074 1142611 5859 112 = true) := ⟨by decide +kernel⟩

private theorem region215 : Region 17855353 17952427 1142611 1148470 :=
  pass_sound 17855353 97074 1142611 5859 112 cert215.down

set_option maxRecDepth 50000 in
private def cert216 : PLift (pass 17952427 97914 1148470 5860 156 = true) := ⟨by decide +kernel⟩

private theorem region216 : Region 17952427 18050341 1148470 1154330 :=
  pass_sound 17952427 97914 1148470 5860 156 cert216.down

set_option maxRecDepth 50000 in
private def cert217 : PLift (pass 18050341 98266 1154330 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region217 : Region 18050341 18148607 1154330 1160189 :=
  pass_sound 18050341 98266 1154330 5859 108 cert217.down

set_option maxRecDepth 50000 in
private def cert218 : PLift (pass 18148607 97860 1160189 5859 102 = true) := ⟨by decide +kernel⟩

private theorem region218 : Region 18148607 18246467 1160189 1166048 :=
  pass_sound 18148607 97860 1160189 5859 102 cert218.down

set_option maxRecDepth 50000 in
private def cert219 : PLift (pass 18246467 97284 1166048 5859 106 = true) := ⟨by decide +kernel⟩

private theorem region219 : Region 18246467 18343751 1166048 1171907 :=
  pass_sound 18246467 97284 1166048 5859 106 cert219.down

set_option maxRecDepth 50000 in
private def cert220 : PLift (pass 18343751 98472 1171907 5860 112 = true) := ⟨by decide +kernel⟩

private theorem region220 : Region 18343751 18442223 1171907 1177767 :=
  pass_sound 18343751 98472 1171907 5860 112 cert220.down

set_option maxRecDepth 50000 in
private def cert221 : PLift (pass 18442223 99224 1177767 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region221 : Region 18442223 18541447 1177767 1183626 :=
  pass_sound 18442223 99224 1177767 5859 120 cert221.down

set_option maxRecDepth 50000 in
private def cert222 : PLift (pass 18541447 97416 1183626 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region222 : Region 18541447 18638863 1183626 1189485 :=
  pass_sound 18541447 97416 1183626 5859 126 cert222.down

set_option maxRecDepth 50000 in
private def cert223 : PLift (pass 18638863 97996 1189485 5859 144 = true) := ⟨by decide +kernel⟩

private theorem region223 : Region 18638863 18736859 1189485 1195344 :=
  pass_sound 18638863 97996 1189485 5859 144 cert223.down

set_option maxRecDepth 50000 in
private def cert224 : PLift (pass 18736859 98394 1195344 5860 126 = true) := ⟨by decide +kernel⟩

private theorem region224 : Region 18736859 18835253 1195344 1201204 :=
  pass_sound 18736859 98394 1195344 5860 126 cert224.down

set_option maxRecDepth 50000 in
private def cert225 : PLift (pass 18835253 97940 1201204 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region225 : Region 18835253 18933193 1201204 1207063 :=
  pass_sound 18835253 97940 1201204 5859 120 cert225.down

set_option maxRecDepth 50000 in
private def cert226 : PLift (pass 18933193 98604 1207063 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region226 : Region 18933193 19031797 1207063 1212922 :=
  pass_sound 18933193 98604 1207063 5859 120 cert226.down

set_option maxRecDepth 50000 in
private def cert227 : PLift (pass 19031797 98590 1212922 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region227 : Region 19031797 19130387 1212922 1218781 :=
  pass_sound 19031797 98590 1212922 5859 114 cert227.down

set_option maxRecDepth 50000 in
private def cert228 : PLift (pass 19130387 98414 1218781 5860 106 = true) := ⟨by decide +kernel⟩

private theorem region228 : Region 19130387 19228801 1218781 1224641 :=
  pass_sound 19130387 98414 1218781 5860 106 cert228.down

set_option maxRecDepth 50000 in
private def cert229 : PLift (pass 19228801 97920 1224641 5859 112 = true) := ⟨by decide +kernel⟩

private theorem region229 : Region 19228801 19326721 1224641 1230500 :=
  pass_sound 19228801 97920 1224641 5859 112 cert229.down

set_option maxRecDepth 50000 in
private def cert230 : PLift (pass 19326721 97660 1230500 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region230 : Region 19326721 19424381 1230500 1236359 :=
  pass_sound 19326721 97660 1230500 5859 108 cert230.down

set_option maxRecDepth 50000 in
private def cert231 : PLift (pass 19424381 98868 1236359 5859 104 = true) := ⟨by decide +kernel⟩

private theorem region231 : Region 19424381 19523249 1236359 1242218 :=
  pass_sound 19424381 98868 1236359 5859 104 cert231.down

set_option maxRecDepth 50000 in
private def cert232 : PLift (pass 19523249 99168 1242218 5860 108 = true) := ⟨by decide +kernel⟩

private theorem region232 : Region 19523249 19622417 1242218 1248078 :=
  pass_sound 19523249 99168 1242218 5860 108 cert232.down

set_option maxRecDepth 50000 in
private def cert233 : PLift (pass 19622417 98474 1248078 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region233 : Region 19622417 19720891 1248078 1253937 :=
  pass_sound 19622417 98474 1248078 5859 132 cert233.down

set_option maxRecDepth 50000 in
private def cert234 : PLift (pass 19720891 97902 1253937 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region234 : Region 19720891 19818793 1253937 1259796 :=
  pass_sound 19720891 97902 1253937 5859 126 cert234.down

set_option maxRecDepth 50000 in
private def cert235 : PLift (pass 19818793 98568 1259796 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region235 : Region 19818793 19917361 1259796 1265655 :=
  pass_sound 19818793 98568 1259796 5859 126 cert235.down

set_option maxRecDepth 50000 in
private def cert236 : PLift (pass 19917361 97992 1265655 5860 148 = true) := ⟨by decide +kernel⟩

private theorem region236 : Region 19917361 20015353 1265655 1271515 :=
  pass_sound 19917361 97992 1265655 5860 148 cert236.down

set_option maxRecDepth 50000 in
private def cert237 : PLift (pass 20015353 97864 1271515 5859 144 = true) := ⟨by decide +kernel⟩

private theorem region237 : Region 20015353 20113217 1271515 1277374 :=
  pass_sound 20015353 97864 1271515 5859 144 cert237.down

set_option maxRecDepth 50000 in
private def cert238 : PLift (pass 20113217 99200 1277374 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region238 : Region 20113217 20212417 1277374 1283233 :=
  pass_sound 20113217 99200 1277374 5859 114 cert238.down

set_option maxRecDepth 50000 in
private def cert239 : PLift (pass 20212417 98914 1283233 5859 164 = true) := ⟨by decide +kernel⟩

private theorem region239 : Region 20212417 20311331 1283233 1289092 :=
  pass_sound 20212417 98914 1283233 5859 164 cert239.down

set_option maxRecDepth 50000 in
private def cert240 : PLift (pass 20311331 99018 1289092 5860 144 = true) := ⟨by decide +kernel⟩

private theorem region240 : Region 20311331 20410349 1289092 1294952 :=
  pass_sound 20311331 99018 1289092 5860 144 cert240.down

set_option maxRecDepth 50000 in
private def cert241 : PLift (pass 20410349 99020 1294952 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region241 : Region 20410349 20509369 1294952 1300811 :=
  pass_sound 20410349 99020 1294952 5859 132 cert241.down

set_option maxRecDepth 50000 in
private def cert242 : PLift (pass 20509369 98560 1300811 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region242 : Region 20509369 20607929 1300811 1306670 :=
  pass_sound 20509369 98560 1300811 5859 114 cert242.down

set_option maxRecDepth 50000 in
private def cert243 : PLift (pass 20607929 97710 1306670 5859 112 = true) := ⟨by decide +kernel⟩

private theorem region243 : Region 20607929 20705639 1306670 1312529 :=
  pass_sound 20607929 97710 1306670 5859 112 cert243.down

set_option maxRecDepth 50000 in
private def cert244 : PLift (pass 20705639 99108 1312529 5860 116 = true) := ⟨by decide +kernel⟩

private theorem region244 : Region 20705639 20804747 1312529 1318389 :=
  pass_sound 20705639 99108 1312529 5860 116 cert244.down

set_option maxRecDepth 50000 in
private def cert245 : PLift (pass 20804747 98874 1318389 5859 210 = true) := ⟨by decide +kernel⟩

private theorem region245 : Region 20804747 20903621 1318389 1324248 :=
  pass_sound 20804747 98874 1318389 5859 210 cert245.down

set_option maxRecDepth 50000 in
private def cert246 : PLift (pass 20903621 99056 1324248 5859 104 = true) := ⟨by decide +kernel⟩

private theorem region246 : Region 20903621 21002677 1324248 1330107 :=
  pass_sound 20903621 99056 1324248 5859 104 cert246.down

set_option maxRecDepth 50000 in
private def cert247 : PLift (pass 21002677 98694 1330107 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region247 : Region 21002677 21101371 1330107 1335966 :=
  pass_sound 21002677 98694 1330107 5859 108 cert247.down

set_option maxRecDepth 50000 in
private def cert248 : PLift (pass 21101371 99232 1335966 5860 120 = true) := ⟨by decide +kernel⟩

private theorem region248 : Region 21101371 21200603 1335966 1341826 :=
  pass_sound 21101371 99232 1335966 5860 120 cert248.down

set_option maxRecDepth 50000 in
private def cert249 : PLift (pass 21200603 98414 1341826 5859 116 = true) := ⟨by decide +kernel⟩

private theorem region249 : Region 21200603 21299017 1341826 1347685 :=
  pass_sound 21200603 98414 1341826 5859 116 cert249.down

set_option maxRecDepth 50000 in
private def cert250 : PLift (pass 21299017 99154 1347685 5859 100 = true) := ⟨by decide +kernel⟩

private theorem region250 : Region 21299017 21398171 1347685 1353544 :=
  pass_sound 21299017 99154 1347685 5859 100 cert250.down

set_option maxRecDepth 50000 in
private def cert251 : PLift (pass 21398171 97986 1353544 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region251 : Region 21398171 21496157 1353544 1359403 :=
  pass_sound 21398171 97986 1353544 5859 122 cert251.down

set_option maxRecDepth 50000 in
private def cert252 : PLift (pass 21496157 99630 1359403 5860 136 = true) := ⟨by decide +kernel⟩

private theorem region252 : Region 21496157 21595787 1359403 1365263 :=
  pass_sound 21496157 99630 1359403 5860 136 cert252.down

set_option maxRecDepth 50000 in
private def cert253 : PLift (pass 21595787 99030 1365263 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region253 : Region 21595787 21694817 1365263 1371122 :=
  pass_sound 21595787 99030 1365263 5859 122 cert253.down

set_option maxRecDepth 50000 in
private def cert254 : PLift (pass 21694817 98274 1371122 5859 144 = true) := ⟨by decide +kernel⟩

private theorem region254 : Region 21694817 21793091 1371122 1376981 :=
  pass_sound 21694817 98274 1371122 5859 144 cert254.down

set_option maxRecDepth 50000 in
private def cert255 : PLift (pass 21793091 98858 1376981 5859 130 = true) := ⟨by decide +kernel⟩

private theorem region255 : Region 21793091 21891949 1376981 1382840 :=
  pass_sound 21793091 98858 1376981 5859 130 cert255.down

set_option maxRecDepth 50000 in
private def cert256 : PLift (pass 21891949 98400 1382840 5860 132 = true) := ⟨by decide +kernel⟩

private theorem region256 : Region 21891949 21990349 1382840 1388700 :=
  pass_sound 21891949 98400 1382840 5860 132 cert256.down

set_option maxRecDepth 50000 in
private def cert257 : PLift (pass 21990349 99582 1388700 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region257 : Region 21990349 22089931 1388700 1394559 :=
  pass_sound 21990349 99582 1388700 5859 124 cert257.down

set_option maxRecDepth 50000 in
private def cert258 : PLift (pass 22089931 99690 1394559 5859 130 = true) := ⟨by decide +kernel⟩

private theorem region258 : Region 22089931 22189621 1394559 1400418 :=
  pass_sound 22089931 99690 1394559 5859 130 cert258.down

set_option maxRecDepth 50000 in
private def cert259 : PLift (pass 22189621 100342 1400418 5859 102 = true) := ⟨by decide +kernel⟩

private theorem region259 : Region 22189621 22289963 1400418 1406277 :=
  pass_sound 22189621 100342 1400418 5859 102 cert259.down

set_option maxRecDepth 50000 in
private def cert260 : PLift (pass 22289963 99644 1406277 5860 142 = true) := ⟨by decide +kernel⟩

private theorem region260 : Region 22289963 22389607 1406277 1412137 :=
  pass_sound 22289963 99644 1406277 5860 142 cert260.down

set_option maxRecDepth 50000 in
private def cert261 : PLift (pass 22389607 99280 1412137 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region261 : Region 22389607 22488887 1412137 1417996 :=
  pass_sound 22389607 99280 1412137 5859 126 cert261.down

set_option maxRecDepth 50000 in
private def cert262 : PLift (pass 22488887 98346 1417996 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region262 : Region 22488887 22587233 1417996 1423855 :=
  pass_sound 22488887 98346 1417996 5859 138 cert262.down

set_option maxRecDepth 50000 in
private def cert263 : PLift (pass 22587233 99500 1423855 5859 118 = true) := ⟨by decide +kernel⟩

private theorem region263 : Region 22587233 22686733 1423855 1429714 :=
  pass_sound 22587233 99500 1423855 5859 118 cert263.down

set_option maxRecDepth 50000 in
private def cert264 : PLift (pass 22686733 98916 1429714 5860 116 = true) := ⟨by decide +kernel⟩

private theorem region264 : Region 22686733 22785649 1429714 1435574 :=
  pass_sound 22686733 98916 1429714 5860 116 cert264.down

set_option maxRecDepth 50000 in
private def cert265 : PLift (pass 22785649 99102 1435574 5859 150 = true) := ⟨by decide +kernel⟩

private theorem region265 : Region 22785649 22884751 1435574 1441433 :=
  pass_sound 22785649 99102 1435574 5859 150 cert265.down

set_option maxRecDepth 50000 in
private def cert266 : PLift (pass 22884751 99370 1441433 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region266 : Region 22884751 22984121 1441433 1447292 :=
  pass_sound 22884751 99370 1441433 5859 122 cert266.down

set_option maxRecDepth 50000 in
private def cert267 : PLift (pass 22984121 98550 1447292 5859 140 = true) := ⟨by decide +kernel⟩

private theorem region267 : Region 22984121 23082671 1447292 1453151 :=
  pass_sound 22984121 98550 1447292 5859 140 cert267.down

set_option maxRecDepth 50000 in
private def cert268 : PLift (pass 23082671 99596 1453151 5860 132 = true) := ⟨by decide +kernel⟩

private theorem region268 : Region 23082671 23182267 1453151 1459011 :=
  pass_sound 23082671 99596 1453151 5860 132 cert268.down

set_option maxRecDepth 50000 in
private def cert269 : PLift (pass 23182267 99604 1459011 5859 116 = true) := ⟨by decide +kernel⟩

private theorem region269 : Region 23182267 23281871 1459011 1464870 :=
  pass_sound 23182267 99604 1459011 5859 116 cert269.down

set_option maxRecDepth 50000 in
private def cert270 : PLift (pass 23281871 98778 1464870 5859 112 = true) := ⟨by decide +kernel⟩

private theorem region270 : Region 23281871 23380649 1464870 1470729 :=
  pass_sound 23281871 98778 1464870 5859 112 cert270.down

set_option maxRecDepth 50000 in
private def cert271 : PLift (pass 23380649 99902 1470729 5859 136 = true) := ⟨by decide +kernel⟩

private theorem region271 : Region 23380649 23480551 1470729 1476588 :=
  pass_sound 23380649 99902 1470729 5859 136 cert271.down

set_option maxRecDepth 50000 in
private def cert272 : PLift (pass 23480551 99636 1476588 5860 130 = true) := ⟨by decide +kernel⟩

private theorem region272 : Region 23480551 23580187 1476588 1482448 :=
  pass_sound 23480551 99636 1476588 5860 130 cert272.down

set_option maxRecDepth 50000 in
private def cert273 : PLift (pass 23580187 99310 1482448 5859 110 = true) := ⟨by decide +kernel⟩

private theorem region273 : Region 23580187 23679497 1482448 1488307 :=
  pass_sound 23580187 99310 1482448 5859 110 cert273.down

set_option maxRecDepth 50000 in
private def cert274 : PLift (pass 23679497 100152 1488307 5859 116 = true) := ⟨by decide +kernel⟩

private theorem region274 : Region 23679497 23779649 1488307 1494166 :=
  pass_sound 23679497 100152 1488307 5859 116 cert274.down

set_option maxRecDepth 50000 in
private def cert275 : PLift (pass 23779649 100310 1494166 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region275 : Region 23779649 23879959 1494166 1500025 :=
  pass_sound 23779649 100310 1494166 5859 114 cert275.down

set_option maxRecDepth 50000 in
private def cert276 : PLift (pass 23879959 99270 1500025 5860 124 = true) := ⟨by decide +kernel⟩

private theorem region276 : Region 23879959 23979229 1500025 1505885 :=
  pass_sound 23879959 99270 1500025 5860 124 cert276.down

set_option maxRecDepth 50000 in
private def cert277 : PLift (pass 23979229 98794 1505885 5859 140 = true) := ⟨by decide +kernel⟩

private theorem region277 : Region 23979229 24078023 1505885 1511744 :=
  pass_sound 23979229 98794 1505885 5859 140 cert277.down

set_option maxRecDepth 50000 in
private def cert278 : PLift (pass 24078023 100160 1511744 5860 146 = true) := ⟨by decide +kernel⟩

private theorem region278 : Region 24078023 24178183 1511744 1517604 :=
  pass_sound 24078023 100160 1511744 5860 146 cert278.down

set_option maxRecDepth 50000 in
private def cert279 : PLift (pass 24178183 98920 1517604 5859 100 = true) := ⟨by decide +kernel⟩

private theorem region279 : Region 24178183 24277103 1517604 1523463 :=
  pass_sound 24178183 98920 1517604 5859 100 cert279.down

set_option maxRecDepth 50000 in
private def cert280 : PLift (pass 24277103 99320 1523463 5860 114 = true) := ⟨by decide +kernel⟩

private theorem region280 : Region 24277103 24376423 1523463 1529323 :=
  pass_sound 24277103 99320 1523463 5860 114 cert280.down

set_option maxRecDepth 50000 in
private def cert281 : PLift (pass 24376423 100066 1529323 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region281 : Region 24376423 24476489 1529323 1535182 :=
  pass_sound 24376423 100066 1529323 5859 124 cert281.down

set_option maxRecDepth 50000 in
private def cert282 : PLift (pass 24476489 99224 1535182 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region282 : Region 24476489 24575713 1535182 1541041 :=
  pass_sound 24476489 99224 1535182 5859 120 cert282.down

set_option maxRecDepth 50000 in
private def cert283 : PLift (pass 24575713 99870 1541041 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region283 : Region 24575713 24675583 1541041 1546900 :=
  pass_sound 24575713 99870 1541041 5859 122 cert283.down

set_option maxRecDepth 50000 in
private def cert284 : PLift (pass 24675583 98778 1546900 5860 124 = true) := ⟨by decide +kernel⟩

private theorem region284 : Region 24675583 24774361 1546900 1552760 :=
  pass_sound 24675583 98778 1546900 5860 124 cert284.down

set_option maxRecDepth 50000 in
private def cert285 : PLift (pass 24774361 100282 1552760 5859 130 = true) := ⟨by decide +kernel⟩

private theorem region285 : Region 24774361 24874643 1552760 1558619 :=
  pass_sound 24774361 100282 1552760 5859 130 cert285.down

set_option maxRecDepth 50000 in
private def cert286 : PLift (pass 24874643 100254 1558619 5859 136 = true) := ⟨by decide +kernel⟩

private theorem region286 : Region 24874643 24974897 1558619 1564478 :=
  pass_sound 24874643 100254 1558619 5859 136 cert286.down

set_option maxRecDepth 50000 in
private def cert287 : PLift (pass 24974897 100116 1564478 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region287 : Region 24974897 25075013 1564478 1570337 :=
  pass_sound 24974897 100116 1564478 5859 132 cert287.down

set_option maxRecDepth 50000 in
private def cert288 : PLift (pass 25075013 100008 1570337 5860 156 = true) := ⟨by decide +kernel⟩

private theorem region288 : Region 25075013 25175021 1570337 1576197 :=
  pass_sound 25075013 100008 1570337 5860 156 cert288.down

set_option maxRecDepth 50000 in
private def cert289 : PLift (pass 25175021 100832 1576197 5859 150 = true) := ⟨by decide +kernel⟩

private theorem region289 : Region 25175021 25275853 1576197 1582056 :=
  pass_sound 25175021 100832 1576197 5859 150 cert289.down

set_option maxRecDepth 50000 in
private def cert290 : PLift (pass 25275853 100644 1582056 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region290 : Region 25275853 25376497 1582056 1587915 :=
  pass_sound 25275853 100644 1582056 5859 120 cert290.down

set_option maxRecDepth 50000 in
private def cert291 : PLift (pass 25376497 99136 1587915 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region291 : Region 25376497 25475633 1587915 1593774 :=
  pass_sound 25376497 99136 1587915 5859 132 cert291.down

set_option maxRecDepth 50000 in
private def cert292 : PLift (pass 25475633 100314 1593774 5860 144 = true) := ⟨by decide +kernel⟩

private theorem region292 : Region 25475633 25575947 1593774 1599634 :=
  pass_sound 25475633 100314 1593774 5860 144 cert292.down

set_option maxRecDepth 50000 in
private def cert293 : PLift (pass 25575947 100800 1599634 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region293 : Region 25575947 25676747 1599634 1605493 :=
  pass_sound 25575947 100800 1599634 5859 122 cert293.down

set_option maxRecDepth 50000 in
private def cert294 : PLift (pass 25676747 99050 1605493 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region294 : Region 25676747 25775797 1605493 1611352 :=
  pass_sound 25676747 99050 1605493 5859 114 cert294.down

set_option maxRecDepth 50000 in
private def cert295 : PLift (pass 25775797 99700 1611352 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region295 : Region 25775797 25875497 1611352 1617211 :=
  pass_sound 25775797 99700 1611352 5859 120 cert295.down

set_option maxRecDepth 50000 in
private def cert296 : PLift (pass 25875497 99836 1617211 5860 120 = true) := ⟨by decide +kernel⟩

private theorem region296 : Region 25875497 25975333 1617211 1623071 :=
  pass_sound 25875497 99836 1617211 5860 120 cert296.down

set_option maxRecDepth 50000 in
private def cert297 : PLift (pass 25975333 99934 1623071 5859 118 = true) := ⟨by decide +kernel⟩

private theorem region297 : Region 25975333 26075267 1623071 1628930 :=
  pass_sound 25975333 99934 1623071 5859 118 cert297.down

set_option maxRecDepth 50000 in
private def cert298 : PLift (pass 26075267 100230 1628930 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region298 : Region 26075267 26175497 1628930 1634789 :=
  pass_sound 26075267 100230 1628930 5859 124 cert298.down

set_option maxRecDepth 50000 in
private def cert299 : PLift (pass 26175497 100700 1634789 5859 96 = true) := ⟨by decide +kernel⟩

private theorem region299 : Region 26175497 26276197 1634789 1640648 :=
  pass_sound 26175497 100700 1634789 5859 96 cert299.down

set_option maxRecDepth 50000 in
private def cert300 : PLift (pass 26276197 100152 1640648 5860 126 = true) := ⟨by decide +kernel⟩

private theorem region300 : Region 26276197 26376349 1640648 1646508 :=
  pass_sound 26276197 100152 1640648 5860 126 cert300.down

set_option maxRecDepth 50000 in
private def cert301 : PLift (pass 26376349 99244 1646508 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region301 : Region 26376349 26475593 1646508 1652367 :=
  pass_sound 26376349 99244 1646508 5859 138 cert301.down

set_option maxRecDepth 50000 in
private def cert302 : PLift (pass 26475593 99528 1652367 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region302 : Region 26475593 26575121 1652367 1658226 :=
  pass_sound 26475593 99528 1652367 5859 126 cert302.down

set_option maxRecDepth 50000 in
private def cert303 : PLift (pass 26575121 100296 1658226 5859 134 = true) := ⟨by decide +kernel⟩

private theorem region303 : Region 26575121 26675417 1658226 1664085 :=
  pass_sound 26575121 100296 1658226 5859 134 cert303.down

set_option maxRecDepth 50000 in
private def cert304 : PLift (pass 26675417 101054 1664085 5860 126 = true) := ⟨by decide +kernel⟩

private theorem region304 : Region 26675417 26776471 1664085 1669945 :=
  pass_sound 26675417 101054 1664085 5860 126 cert304.down

set_option maxRecDepth 50000 in
private def cert305 : PLift (pass 26776471 100030 1669945 5859 142 = true) := ⟨by decide +kernel⟩

private theorem region305 : Region 26776471 26876501 1669945 1675804 :=
  pass_sound 26776471 100030 1669945 5859 142 cert305.down

set_option maxRecDepth 50000 in
private def cert306 : PLift (pass 26876501 99576 1675804 5859 102 = true) := ⟨by decide +kernel⟩

private theorem region306 : Region 26876501 26976077 1675804 1681663 :=
  pass_sound 26876501 99576 1675804 5859 102 cert306.down

set_option maxRecDepth 50000 in
private def cert307 : PLift (pass 26976077 100244 1681663 5859 156 = true) := ⟨by decide +kernel⟩

private theorem region307 : Region 26976077 27076321 1681663 1687522 :=
  pass_sound 26976077 100244 1681663 5859 156 cert307.down

set_option maxRecDepth 50000 in
private def cert308 : PLift (pass 27076321 99682 1687522 5860 130 = true) := ⟨by decide +kernel⟩

private theorem region308 : Region 27076321 27176003 1687522 1693382 :=
  pass_sound 27076321 99682 1687522 5860 130 cert308.down

set_option maxRecDepth 50000 in
private def cert309 : PLift (pass 27176003 101706 1693382 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region309 : Region 27176003 27277709 1693382 1699241 :=
  pass_sound 27176003 101706 1693382 5859 122 cert309.down

set_option maxRecDepth 50000 in
private def cert310 : PLift (pass 27277709 100562 1699241 5860 138 = true) := ⟨by decide +kernel⟩

private theorem region310 : Region 27277709 27378271 1699241 1705101 :=
  pass_sound 27277709 100562 1699241 5860 138 cert310.down

set_option maxRecDepth 50000 in
private def cert311 : PLift (pass 27378271 99736 1705101 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region311 : Region 27378271 27478007 1705101 1710960 :=
  pass_sound 27378271 99736 1705101 5859 132 cert311.down

set_option maxRecDepth 50000 in
private def cert312 : PLift (pass 27478007 100416 1710960 5860 116 = true) := ⟨by decide +kernel⟩

private theorem region312 : Region 27478007 27578423 1710960 1716820 :=
  pass_sound 27478007 100416 1710960 5860 116 cert312.down

set_option maxRecDepth 50000 in
private def cert313 : PLift (pass 27578423 100080 1716820 5859 118 = true) := ⟨by decide +kernel⟩

private theorem region313 : Region 27578423 27678503 1716820 1722679 :=
  pass_sound 27578423 100080 1716820 5859 118 cert313.down

set_option maxRecDepth 50000 in
private def cert314 : PLift (pass 27678503 100074 1722679 5859 116 = true) := ⟨by decide +kernel⟩

private theorem region314 : Region 27678503 27778577 1722679 1728538 :=
  pass_sound 27678503 100074 1722679 5859 116 cert314.down

set_option maxRecDepth 50000 in
private def cert315 : PLift (pass 27778577 101084 1728538 5859 112 = true) := ⟨by decide +kernel⟩

private theorem region315 : Region 27778577 27879661 1728538 1734397 :=
  pass_sound 27778577 101084 1728538 5859 112 cert315.down

set_option maxRecDepth 50000 in
private def cert316 : PLift (pass 27879661 99760 1734397 5860 170 = true) := ⟨by decide +kernel⟩

private theorem region316 : Region 27879661 27979421 1734397 1740257 :=
  pass_sound 27879661 99760 1734397 5860 170 cert316.down

set_option maxRecDepth 50000 in
private def cert317 : PLift (pass 27979421 100938 1740257 5859 150 = true) := ⟨by decide +kernel⟩

private theorem region317 : Region 27979421 28080359 1740257 1746116 :=
  pass_sound 27979421 100938 1740257 5859 150 cert317.down

set_option maxRecDepth 50000 in
private def cert318 : PLift (pass 28080359 100412 1746116 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region318 : Region 28080359 28180771 1746116 1751975 :=
  pass_sound 28080359 100412 1746116 5859 132 cert318.down

set_option maxRecDepth 50000 in
private def cert319 : PLift (pass 28180771 100096 1751975 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region319 : Region 28180771 28280867 1751975 1757834 :=
  pass_sound 28180771 100096 1751975 5859 126 cert319.down

set_option maxRecDepth 50000 in
private def cert320 : PLift (pass 28280867 100572 1757834 5860 120 = true) := ⟨by decide +kernel⟩

private theorem region320 : Region 28280867 28381439 1757834 1763694 :=
  pass_sound 28280867 100572 1757834 5860 120 cert320.down

set_option maxRecDepth 50000 in
private def cert321 : PLift (pass 28381439 101282 1763694 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region321 : Region 28381439 28482721 1763694 1769553 :=
  pass_sound 28381439 101282 1763694 5859 124 cert321.down

set_option maxRecDepth 50000 in
private def cert322 : PLift (pass 28482721 99810 1769553 5859 134 = true) := ⟨by decide +kernel⟩

private theorem region322 : Region 28482721 28582531 1769553 1775412 :=
  pass_sound 28482721 99810 1769553 5859 134 cert322.down

set_option maxRecDepth 50000 in
private def cert323 : PLift (pass 28582531 100086 1775412 5859 146 = true) := ⟨by decide +kernel⟩

private theorem region323 : Region 28582531 28682617 1775412 1781271 :=
  pass_sound 28582531 100086 1775412 5859 146 cert323.down

set_option maxRecDepth 50000 in
private def cert324 : PLift (pass 28682617 101550 1781271 5860 144 = true) := ⟨by decide +kernel⟩

private theorem region324 : Region 28682617 28784167 1781271 1787131 :=
  pass_sound 28682617 101550 1781271 5860 144 cert324.down

set_option maxRecDepth 50000 in
private def cert325 : PLift (pass 28784167 100894 1787131 5859 100 = true) := ⟨by decide +kernel⟩

private theorem region325 : Region 28784167 28885061 1787131 1792990 :=
  pass_sound 28784167 100894 1787131 5859 100 cert325.down

set_option maxRecDepth 50000 in
private def cert326 : PLift (pass 28885061 100878 1792990 5859 104 = true) := ⟨by decide +kernel⟩

private theorem region326 : Region 28885061 28985939 1792990 1798849 :=
  pass_sound 28885061 100878 1792990 5859 104 cert326.down

set_option maxRecDepth 50000 in
private def cert327 : PLift (pass 28985939 100928 1798849 5859 134 = true) := ⟨by decide +kernel⟩

private theorem region327 : Region 28985939 29086867 1798849 1804708 :=
  pass_sound 28985939 100928 1798849 5859 134 cert327.down

set_option maxRecDepth 50000 in
private def cert328 : PLift (pass 29086867 101350 1804708 5860 136 = true) := ⟨by decide +kernel⟩

private theorem region328 : Region 29086867 29188217 1804708 1810568 :=
  pass_sound 29086867 101350 1804708 5860 136 cert328.down

set_option maxRecDepth 50000 in
private def cert329 : PLift (pass 29188217 100670 1810568 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region329 : Region 29188217 29288887 1810568 1816427 :=
  pass_sound 29188217 100670 1810568 5859 126 cert329.down

set_option maxRecDepth 50000 in
private def cert330 : PLift (pass 29288887 99580 1816427 5859 130 = true) := ⟨by decide +kernel⟩

private theorem region330 : Region 29288887 29388467 1816427 1822286 :=
  pass_sound 29288887 99580 1816427 5859 130 cert330.down

set_option maxRecDepth 50000 in
private def cert331 : PLift (pass 29388467 101886 1822286 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region331 : Region 29388467 29490353 1822286 1828145 :=
  pass_sound 29388467 101886 1822286 5859 120 cert331.down

set_option maxRecDepth 50000 in
private def cert332 : PLift (pass 29490353 101114 1828145 5860 116 = true) := ⟨by decide +kernel⟩

private theorem region332 : Region 29490353 29591467 1828145 1834005 :=
  pass_sound 29490353 101114 1828145 5860 116 cert332.down

set_option maxRecDepth 50000 in
private def cert333 : PLift (pass 29591467 100276 1834005 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region333 : Region 29591467 29691743 1834005 1839864 :=
  pass_sound 29591467 100276 1834005 5859 138 cert333.down

set_option maxRecDepth 50000 in
private def cert334 : PLift (pass 29691743 101066 1839864 5859 128 = true) := ⟨by decide +kernel⟩

private theorem region334 : Region 29691743 29792809 1839864 1845723 :=
  pass_sound 29691743 101066 1839864 5859 128 cert334.down

set_option maxRecDepth 50000 in
private def cert335 : PLift (pass 29792809 100078 1845723 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region335 : Region 29792809 29892887 1845723 1851582 :=
  pass_sound 29792809 100078 1845723 5859 132 cert335.down

set_option maxRecDepth 50000 in
private def cert336 : PLift (pass 29892887 99996 1851582 5860 132 = true) := ⟨by decide +kernel⟩

private theorem region336 : Region 29892887 29992883 1851582 1857442 :=
  pass_sound 29892887 99996 1851582 5860 132 cert336.down

set_option maxRecDepth 50000 in
private def cert337 : PLift (pass 29992883 99668 1857442 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region337 : Region 29992883 30092551 1857442 1863301 :=
  pass_sound 29992883 99668 1857442 5859 138 cert337.down

set_option maxRecDepth 50000 in
private def cert338 : PLift (pass 30092551 101278 1863301 5859 110 = true) := ⟨by decide +kernel⟩

private theorem region338 : Region 30092551 30193829 1863301 1869160 :=
  pass_sound 30092551 101278 1863301 5859 110 cert338.down

set_option maxRecDepth 50000 in
private def cert339 : PLift (pass 30193829 100340 1869160 5859 110 = true) := ⟨by decide +kernel⟩

private theorem region339 : Region 30193829 30294169 1869160 1875019 :=
  pass_sound 30193829 100340 1869160 5859 110 cert339.down

set_option maxRecDepth 50000 in
private def cert340 : PLift (pass 30294169 100564 1875019 5860 130 = true) := ⟨by decide +kernel⟩

private theorem region340 : Region 30294169 30394733 1875019 1880879 :=
  pass_sound 30294169 100564 1875019 5860 130 cert340.down

set_option maxRecDepth 50000 in
private def cert341 : PLift (pass 30394733 101946 1880879 5859 116 = true) := ⟨by decide +kernel⟩

private theorem region341 : Region 30394733 30496679 1880879 1886738 :=
  pass_sound 30394733 101946 1880879 5859 116 cert341.down

set_option maxRecDepth 50000 in
private def cert342 : PLift (pass 30496679 100092 1886738 5860 112 = true) := ⟨by decide +kernel⟩

private theorem region342 : Region 30496679 30596771 1886738 1892598 :=
  pass_sound 30496679 100092 1886738 5860 112 cert342.down

set_option maxRecDepth 50000 in
private def cert343 : PLift (pass 30596771 100152 1892598 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region343 : Region 30596771 30696923 1892598 1898457 :=
  pass_sound 30596771 100152 1892598 5859 126 cert343.down

set_option maxRecDepth 50000 in
private def cert344 : PLift (pass 30696923 101496 1898457 5860 130 = true) := ⟨by decide +kernel⟩

private theorem region344 : Region 30696923 30798419 1898457 1904317 :=
  pass_sound 30696923 101496 1898457 5860 130 cert344.down

set_option maxRecDepth 50000 in
private def cert345 : PLift (pass 30798419 100320 1904317 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region345 : Region 30798419 30898739 1904317 1910176 :=
  pass_sound 30798419 100320 1904317 5859 108 cert345.down

set_option maxRecDepth 50000 in
private def cert346 : PLift (pass 30898739 102230 1910176 5859 118 = true) := ⟨by decide +kernel⟩

private theorem region346 : Region 30898739 31000969 1910176 1916035 :=
  pass_sound 30898739 102230 1910176 5859 118 cert346.down

set_option maxRecDepth 50000 in
private def cert347 : PLift (pass 31000969 102204 1916035 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region347 : Region 31000969 31103173 1916035 1921894 :=
  pass_sound 31000969 102204 1916035 5859 120 cert347.down

set_option maxRecDepth 50000 in
private def cert348 : PLift (pass 31103173 101314 1921894 5860 116 = true) := ⟨by decide +kernel⟩

private theorem region348 : Region 31103173 31204487 1921894 1927754 :=
  pass_sound 31103173 101314 1921894 5860 116 cert348.down

set_option maxRecDepth 50000 in
private def cert349 : PLift (pass 31204487 100716 1927754 5859 148 = true) := ⟨by decide +kernel⟩

private theorem region349 : Region 31204487 31305203 1927754 1933613 :=
  pass_sound 31204487 100716 1927754 5859 148 cert349.down

set_option maxRecDepth 50000 in
private def cert350 : PLift (pass 31305203 101306 1933613 5859 148 = true) := ⟨by decide +kernel⟩

private theorem region350 : Region 31305203 31406509 1933613 1939472 :=
  pass_sound 31305203 101306 1933613 5859 148 cert350.down

set_option maxRecDepth 50000 in
private def cert351 : PLift (pass 31406509 102438 1939472 5859 104 = true) := ⟨by decide +kernel⟩

private theorem region351 : Region 31406509 31508947 1939472 1945331 :=
  pass_sound 31406509 102438 1939472 5859 104 cert351.down

set_option maxRecDepth 50000 in
private def cert352 : PLift (pass 31508947 100902 1945331 5860 144 = true) := ⟨by decide +kernel⟩

private theorem region352 : Region 31508947 31609849 1945331 1951191 :=
  pass_sound 31508947 100902 1945331 5860 144 cert352.down

set_option maxRecDepth 50000 in
private def cert353 : PLift (pass 31609849 100750 1951191 5859 142 = true) := ⟨by decide +kernel⟩

private theorem region353 : Region 31609849 31710599 1951191 1957050 :=
  pass_sound 31609849 100750 1951191 5859 142 cert353.down

set_option maxRecDepth 50000 in
private def cert354 : PLift (pass 31710599 101582 1957050 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region354 : Region 31710599 31812181 1957050 1962909 :=
  pass_sound 31710599 101582 1957050 5859 120 cert354.down

set_option maxRecDepth 50000 in
private def cert355 : PLift (pass 31812181 100758 1962909 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region355 : Region 31812181 31912939 1962909 1968768 :=
  pass_sound 31812181 100758 1962909 5859 114 cert355.down

set_option maxRecDepth 50000 in
private def cert356 : PLift (pass 31912939 101184 1968768 5860 124 = true) := ⟨by decide +kernel⟩

private theorem region356 : Region 31912939 32014123 1968768 1974628 :=
  pass_sound 31912939 101184 1968768 5860 124 cert356.down

set_option maxRecDepth 50000 in
private def cert357 : PLift (pass 32014123 100936 1974628 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region357 : Region 32014123 32115059 1974628 1980487 :=
  pass_sound 32014123 100936 1974628 5859 120 cert357.down

set_option maxRecDepth 50000 in
private def cert358 : PLift (pass 32115059 102012 1980487 5859 148 = true) := ⟨by decide +kernel⟩

private theorem region358 : Region 32115059 32217071 1980487 1986346 :=
  pass_sound 32115059 102012 1980487 5859 148 cert358.down

set_option maxRecDepth 50000 in
private def cert359 : PLift (pass 32217071 101088 1986346 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region359 : Region 32217071 32318159 1986346 1992205 :=
  pass_sound 32217071 101088 1986346 5859 120 cert359.down

set_option maxRecDepth 50000 in
private def cert360 : PLift (pass 32318159 101178 1992205 5860 140 = true) := ⟨by decide +kernel⟩

private theorem region360 : Region 32318159 32419337 1992205 1998065 :=
  pass_sound 32318159 101178 1992205 5860 140 cert360.down

set_option maxRecDepth 50000 in
private def cert361 : PLift (pass 32419337 101192 1998065 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region361 : Region 32419337 32520529 1998065 2003924 :=
  pass_sound 32419337 101192 1998065 5859 120 cert361.down

set_option maxRecDepth 50000 in
private def cert362 : PLift (pass 32520529 100728 2003924 5859 118 = true) := ⟨by decide +kernel⟩

private theorem region362 : Region 32520529 32621257 2003924 2009783 :=
  pass_sound 32520529 100728 2003924 5859 118 cert362.down

set_option maxRecDepth 50000 in
private def cert363 : PLift (pass 32621257 101310 2009783 5859 142 = true) := ⟨by decide +kernel⟩

private theorem region363 : Region 32621257 32722567 2009783 2015642 :=
  pass_sound 32621257 101310 2009783 5859 142 cert363.down

set_option maxRecDepth 50000 in
private def cert364 : PLift (pass 32722567 102184 2015642 5860 144 = true) := ⟨by decide +kernel⟩

private theorem region364 : Region 32722567 32824751 2015642 2021502 :=
  pass_sound 32722567 102184 2015642 5860 144 cert364.down

set_option maxRecDepth 50000 in
private def cert365 : PLift (pass 32824751 101540 2021502 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region365 : Region 32824751 32926291 2021502 2027361 :=
  pass_sound 32824751 101540 2021502 5859 126 cert365.down

set_option maxRecDepth 50000 in
private def cert366 : PLift (pass 32926291 100792 2027361 5859 112 = true) := ⟨by decide +kernel⟩

private theorem region366 : Region 32926291 33027083 2027361 2033220 :=
  pass_sound 32926291 100792 2027361 5859 112 cert366.down

set_option maxRecDepth 50000 in
private def cert367 : PLift (pass 33027083 101960 2033220 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region367 : Region 33027083 33129043 2033220 2039079 :=
  pass_sound 33027083 101960 2033220 5859 114 cert367.down

set_option maxRecDepth 50000 in
private def cert368 : PLift (pass 33129043 101464 2039079 5860 140 = true) := ⟨by decide +kernel⟩

private theorem region368 : Region 33129043 33230507 2039079 2044939 :=
  pass_sound 33129043 101464 2039079 5860 140 cert368.down

set_option maxRecDepth 50000 in
private def cert369 : PLift (pass 33230507 100412 2044939 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region369 : Region 33230507 33330919 2044939 2050798 :=
  pass_sound 33230507 100412 2044939 5859 114 cert369.down

set_option maxRecDepth 50000 in
private def cert370 : PLift (pass 33330919 101028 2050798 5859 150 = true) := ⟨by decide +kernel⟩

private theorem region370 : Region 33330919 33431947 2050798 2056657 :=
  pass_sound 33330919 101028 2050798 5859 150 cert370.down

set_option maxRecDepth 50000 in
private def cert371 : PLift (pass 33431947 102360 2056657 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region371 : Region 33431947 33534307 2056657 2062516 :=
  pass_sound 33431947 102360 2056657 5859 114 cert371.down

set_option maxRecDepth 50000 in
private def cert372 : PLift (pass 33534307 101700 2062516 5860 118 = true) := ⟨by decide +kernel⟩

private theorem region372 : Region 33534307 33636007 2062516 2068376 :=
  pass_sound 33534307 101700 2062516 5860 118 cert372.down

set_option maxRecDepth 50000 in
private def cert373 : PLift (pass 33636007 101484 2068376 5859 140 = true) := ⟨by decide +kernel⟩

private theorem region373 : Region 33636007 33737491 2068376 2074235 :=
  pass_sound 33636007 101484 2068376 5859 140 cert373.down

set_option maxRecDepth 50000 in
private def cert374 : PLift (pass 33737491 100732 2074235 5860 160 = true) := ⟨by decide +kernel⟩

private theorem region374 : Region 33737491 33838223 2074235 2080095 :=
  pass_sound 33737491 100732 2074235 5860 160 cert374.down

set_option maxRecDepth 50000 in
private def cert375 : PLift (pass 33838223 101736 2080095 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region375 : Region 33838223 33939959 2080095 2085954 :=
  pass_sound 33838223 101736 2080095 5859 120 cert375.down

set_option maxRecDepth 50000 in
private def cert376 : PLift (pass 33939959 102542 2085954 5860 130 = true) := ⟨by decide +kernel⟩

private theorem region376 : Region 33939959 34042501 2085954 2091814 :=
  pass_sound 33939959 102542 2085954 5860 130 cert376.down

set_option maxRecDepth 50000 in
private def cert377 : PLift (pass 34042501 102408 2091814 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region377 : Region 34042501 34144909 2091814 2097673 :=
  pass_sound 34042501 102408 2091814 5859 138 cert377.down

set_option maxRecDepth 50000 in
private def cert378 : PLift (pass 34144909 103014 2097673 5859 140 = true) := ⟨by decide +kernel⟩

private theorem region378 : Region 34144909 34247923 2097673 2103532 :=
  pass_sound 34144909 103014 2097673 5859 140 cert378.down

set_option maxRecDepth 50000 in
private def cert379 : PLift (pass 34247923 102676 2103532 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region379 : Region 34247923 34350599 2103532 2109391 :=
  pass_sound 34247923 102676 2103532 5859 114 cert379.down

set_option maxRecDepth 50000 in
private def cert380 : PLift (pass 34350599 102030 2109391 5860 102 = true) := ⟨by decide +kernel⟩

private theorem region380 : Region 34350599 34452629 2109391 2115251 :=
  pass_sound 34350599 102030 2109391 5860 102 cert380.down

set_option maxRecDepth 50000 in
private def cert381 : PLift (pass 34452629 101054 2115251 5859 136 = true) := ⟨by decide +kernel⟩

private theorem region381 : Region 34452629 34553683 2115251 2121110 :=
  pass_sound 34452629 101054 2115251 5859 136 cert381.down

set_option maxRecDepth 50000 in
private def cert382 : PLift (pass 34553683 102076 2121110 5859 136 = true) := ⟨by decide +kernel⟩

private theorem region382 : Region 34553683 34655759 2121110 2126969 :=
  pass_sound 34553683 102076 2121110 5859 136 cert382.down

set_option maxRecDepth 50000 in
private def cert383 : PLift (pass 34655759 103254 2126969 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region383 : Region 34655759 34759013 2126969 2132828 :=
  pass_sound 34655759 103254 2126969 5859 138 cert383.down

set_option maxRecDepth 50000 in
private def cert384 : PLift (pass 34759013 101574 2132828 5860 136 = true) := ⟨by decide +kernel⟩

private theorem region384 : Region 34759013 34860587 2132828 2138688 :=
  pass_sound 34759013 101574 2132828 5860 136 cert384.down

set_option maxRecDepth 50000 in
private def cert385 : PLift (pass 34860587 100476 2138688 5859 106 = true) := ⟨by decide +kernel⟩

private theorem region385 : Region 34860587 34961063 2138688 2144547 :=
  pass_sound 34860587 100476 2138688 5859 106 cert385.down

set_option maxRecDepth 50000 in
private def cert386 : PLift (pass 34961063 102858 2144547 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region386 : Region 34961063 35063921 2144547 2150406 :=
  pass_sound 34961063 102858 2144547 5859 132 cert386.down

set_option maxRecDepth 50000 in
private def cert387 : PLift (pass 35063921 101390 2150406 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region387 : Region 35063921 35165311 2150406 2156265 :=
  pass_sound 35063921 101390 2150406 5859 122 cert387.down

set_option maxRecDepth 50000 in
private def cert388 : PLift (pass 35165311 101548 2156265 5860 134 = true) := ⟨by decide +kernel⟩

private theorem region388 : Region 35165311 35266859 2156265 2162125 :=
  pass_sound 35165311 101548 2156265 5860 134 cert388.down

set_option maxRecDepth 50000 in
private def cert389 : PLift (pass 35266859 102528 2162125 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region389 : Region 35266859 35369387 2162125 2167984 :=
  pass_sound 35266859 102528 2162125 5859 114 cert389.down

set_option maxRecDepth 50000 in
private def cert390 : PLift (pass 35369387 101166 2167984 5859 116 = true) := ⟨by decide +kernel⟩

private theorem region390 : Region 35369387 35470553 2167984 2173843 :=
  pass_sound 35369387 101166 2167984 5859 116 cert390.down

set_option maxRecDepth 50000 in
private def cert391 : PLift (pass 35470553 101784 2173843 5859 150 = true) := ⟨by decide +kernel⟩

private theorem region391 : Region 35470553 35572337 2173843 2179702 :=
  pass_sound 35470553 101784 2173843 5859 150 cert391.down

set_option maxRecDepth 50000 in
private def cert392 : PLift (pass 35572337 101922 2179702 5860 138 = true) := ⟨by decide +kernel⟩

private theorem region392 : Region 35572337 35674259 2179702 2185562 :=
  pass_sound 35572337 101922 2179702 5860 138 cert392.down

set_option maxRecDepth 50000 in
private def cert393 : PLift (pass 35674259 101948 2185562 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region393 : Region 35674259 35776207 2185562 2191421 :=
  pass_sound 35674259 101948 2185562 5859 120 cert393.down

set_option maxRecDepth 50000 in
private def cert394 : PLift (pass 35776207 102150 2191421 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region394 : Region 35776207 35878357 2191421 2197280 :=
  pass_sound 35776207 102150 2191421 5859 132 cert394.down

set_option maxRecDepth 50000 in
private def cert395 : PLift (pass 35878357 102492 2197280 5859 144 = true) := ⟨by decide +kernel⟩

private theorem region395 : Region 35878357 35980849 2197280 2203139 :=
  pass_sound 35878357 102492 2197280 5859 144 cert395.down

set_option maxRecDepth 50000 in
private def cert396 : PLift (pass 35980849 101598 2203139 5860 140 = true) := ⟨by decide +kernel⟩

private theorem region396 : Region 35980849 36082447 2203139 2208999 :=
  pass_sound 35980849 101598 2203139 5860 140 cert396.down

set_option maxRecDepth 50000 in
private def cert397 : PLift (pass 36082447 102256 2208999 5859 140 = true) := ⟨by decide +kernel⟩

private theorem region397 : Region 36082447 36184703 2208999 2214858 :=
  pass_sound 36082447 102256 2208999 5859 140 cert397.down

set_option maxRecDepth 50000 in
private def cert398 : PLift (pass 36184703 101298 2214858 5859 182 = true) := ⟨by decide +kernel⟩

private theorem region398 : Region 36184703 36286001 2214858 2220717 :=
  pass_sound 36184703 101298 2214858 5859 182 cert398.down

set_option maxRecDepth 50000 in
private def cert399 : PLift (pass 36286001 101432 2220717 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region399 : Region 36286001 36387433 2220717 2226576 :=
  pass_sound 36286001 101432 2220717 5859 126 cert399.down

set_option maxRecDepth 50000 in
private def cert400 : PLift (pass 36387433 101920 2226576 5860 124 = true) := ⟨by decide +kernel⟩

private theorem region400 : Region 36387433 36489353 2226576 2232436 :=
  pass_sound 36387433 101920 2226576 5860 124 cert400.down

set_option maxRecDepth 50000 in
private def cert401 : PLift (pass 36489353 102108 2232436 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region401 : Region 36489353 36591461 2232436 2238295 :=
  pass_sound 36489353 102108 2232436 5859 114 cert401.down

set_option maxRecDepth 50000 in
private def cert402 : PLift (pass 36591461 102908 2238295 5859 128 = true) := ⟨by decide +kernel⟩

private theorem region402 : Region 36591461 36694369 2238295 2244154 :=
  pass_sound 36591461 102908 2238295 5859 128 cert402.down

set_option maxRecDepth 50000 in
private def cert403 : PLift (pass 36694369 102280 2244154 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region403 : Region 36694369 36796649 2244154 2250013 :=
  pass_sound 36694369 102280 2244154 5859 114 cert403.down

set_option maxRecDepth 50000 in
private def cert404 : PLift (pass 36796649 102932 2250013 5860 122 = true) := ⟨by decide +kernel⟩

private theorem region404 : Region 36796649 36899581 2250013 2255873 :=
  pass_sound 36796649 102932 2250013 5860 122 cert404.down

set_option maxRecDepth 50000 in
private def cert405 : PLift (pass 36899581 102180 2255873 5859 118 = true) := ⟨by decide +kernel⟩

private theorem region405 : Region 36899581 37001761 2255873 2261732 :=
  pass_sound 36899581 102180 2255873 5859 118 cert405.down

set_option maxRecDepth 50000 in
private def cert406 : PLift (pass 37001761 101542 2261732 5860 116 = true) := ⟨by decide +kernel⟩

private theorem region406 : Region 37001761 37103303 2261732 2267592 :=
  pass_sound 37001761 101542 2261732 5860 116 cert406.down

set_option maxRecDepth 50000 in
private def cert407 : PLift (pass 37103303 100938 2267592 5859 152 = true) := ⟨by decide +kernel⟩

private theorem region407 : Region 37103303 37204241 2267592 2273451 :=
  pass_sound 37103303 100938 2267592 5859 152 cert407.down

set_option maxRecDepth 50000 in
private def cert408 : PLift (pass 37204241 103538 2273451 5860 168 = true) := ⟨by decide +kernel⟩

private theorem region408 : Region 37204241 37307779 2273451 2279311 :=
  pass_sound 37204241 103538 2273451 5860 168 cert408.down

set_option maxRecDepth 50000 in
private def cert409 : PLift (pass 37307779 101358 2279311 5859 150 = true) := ⟨by decide +kernel⟩

private theorem region409 : Region 37307779 37409137 2279311 2285170 :=
  pass_sound 37307779 101358 2279311 5859 150 cert409.down

set_option maxRecDepth 50000 in
private def cert410 : PLift (pass 37409137 102336 2285170 5859 112 = true) := ⟨by decide +kernel⟩

private theorem region410 : Region 37409137 37511473 2285170 2291029 :=
  pass_sound 37409137 102336 2285170 5859 112 cert410.down

set_option maxRecDepth 50000 in
private def cert411 : PLift (pass 37511473 102366 2291029 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region411 : Region 37511473 37613839 2291029 2296888 :=
  pass_sound 37511473 102366 2291029 5859 138 cert411.down

set_option maxRecDepth 50000 in
private def cert412 : PLift (pass 37613839 102162 2296888 5860 152 = true) := ⟨by decide +kernel⟩

private theorem region412 : Region 37613839 37716001 2296888 2302748 :=
  pass_sound 37613839 102162 2296888 5860 152 cert412.down

set_option maxRecDepth 50000 in
private def cert413 : PLift (pass 37716001 102706 2302748 5859 134 = true) := ⟨by decide +kernel⟩

private theorem region413 : Region 37716001 37818707 2302748 2308607 :=
  pass_sound 37716001 102706 2302748 5859 134 cert413.down

set_option maxRecDepth 50000 in
private def cert414 : PLift (pass 37818707 102432 2308607 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region414 : Region 37818707 37921139 2308607 2314466 :=
  pass_sound 37818707 102432 2308607 5859 122 cert414.down

set_option maxRecDepth 50000 in
private def cert415 : PLift (pass 37921139 102204 2314466 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region415 : Region 37921139 38023343 2314466 2320325 :=
  pass_sound 37921139 102204 2314466 5859 122 cert415.down

set_option maxRecDepth 50000 in
private def cert416 : PLift (pass 38023343 101726 2320325 5860 176 = true) := ⟨by decide +kernel⟩

private theorem region416 : Region 38023343 38125069 2320325 2326185 :=
  pass_sound 38023343 101726 2320325 5860 176 cert416.down

set_option maxRecDepth 50000 in
private def cert417 : PLift (pass 38125069 101752 2326185 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region417 : Region 38125069 38226821 2326185 2332044 :=
  pass_sound 38125069 101752 2326185 5859 114 cert417.down

set_option maxRecDepth 50000 in
private def cert418 : PLift (pass 38226821 101076 2332044 5859 110 = true) := ⟨by decide +kernel⟩

private theorem region418 : Region 38226821 38327897 2332044 2337903 :=
  pass_sound 38226821 101076 2332044 5859 110 cert418.down

set_option maxRecDepth 50000 in
private def cert419 : PLift (pass 38327897 102672 2337903 5859 172 = true) := ⟨by decide +kernel⟩

private theorem region419 : Region 38327897 38430569 2337903 2343762 :=
  pass_sound 38327897 102672 2337903 5859 172 cert419.down

set_option maxRecDepth 50000 in
private def cert420 : PLift (pass 38430569 101828 2343762 5860 122 = true) := ⟨by decide +kernel⟩

private theorem region420 : Region 38430569 38532397 2343762 2349622 :=
  pass_sound 38430569 101828 2343762 5860 122 cert420.down

set_option maxRecDepth 50000 in
private def cert421 : PLift (pass 38532397 103710 2349622 5859 128 = true) := ⟨by decide +kernel⟩

private theorem region421 : Region 38532397 38636107 2349622 2355481 :=
  pass_sound 38532397 103710 2349622 5859 128 cert421.down

set_option maxRecDepth 50000 in
private def cert422 : PLift (pass 38636107 101442 2355481 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region422 : Region 38636107 38737549 2355481 2361340 :=
  pass_sound 38636107 101442 2355481 5859 124 cert422.down

set_option maxRecDepth 50000 in
private def cert423 : PLift (pass 38737549 101950 2361340 5859 134 = true) := ⟨by decide +kernel⟩

private theorem region423 : Region 38737549 38839499 2361340 2367199 :=
  pass_sound 38737549 101950 2361340 5859 134 cert423.down

set_option maxRecDepth 50000 in
private def cert424 : PLift (pass 38839499 101162 2367199 5860 132 = true) := ⟨by decide +kernel⟩

private theorem region424 : Region 38839499 38940661 2367199 2373059 :=
  pass_sound 38839499 101162 2367199 5860 132 cert424.down

set_option maxRecDepth 50000 in
private def cert425 : PLift (pass 38940661 103450 2373059 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region425 : Region 38940661 39044111 2373059 2378918 :=
  pass_sound 38940661 103450 2373059 5859 138 cert425.down

set_option maxRecDepth 50000 in
private def cert426 : PLift (pass 39044111 102198 2378918 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region426 : Region 39044111 39146309 2378918 2384777 :=
  pass_sound 39044111 102198 2378918 5859 122 cert426.down

set_option maxRecDepth 50000 in
private def cert427 : PLift (pass 39146309 102020 2384777 5859 162 = true) := ⟨by decide +kernel⟩

private theorem region427 : Region 39146309 39248329 2384777 2390636 :=
  pass_sound 39146309 102020 2384777 5859 162 cert427.down

set_option maxRecDepth 50000 in
private def cert428 : PLift (pass 39248329 101064 2390636 5860 134 = true) := ⟨by decide +kernel⟩

private theorem region428 : Region 39248329 39349393 2390636 2396496 :=
  pass_sound 39248329 101064 2390636 5860 134 cert428.down

set_option maxRecDepth 50000 in
private def cert429 : PLift (pass 39349393 102504 2396496 5859 178 = true) := ⟨by decide +kernel⟩

private theorem region429 : Region 39349393 39451897 2396496 2402355 :=
  pass_sound 39349393 102504 2396496 5859 178 cert429.down

set_option maxRecDepth 50000 in
private def cert430 : PLift (pass 39451897 102256 2402355 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region430 : Region 39451897 39554153 2402355 2408214 :=
  pass_sound 39451897 102256 2402355 5859 120 cert430.down

set_option maxRecDepth 50000 in
private def cert431 : PLift (pass 39554153 101546 2408214 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region431 : Region 39554153 39655699 2408214 2414073 :=
  pass_sound 39554153 101546 2408214 5859 122 cert431.down

set_option maxRecDepth 50000 in
private def cert432 : PLift (pass 39655699 102990 2414073 5860 124 = true) := ⟨by decide +kernel⟩

private theorem region432 : Region 39655699 39758689 2414073 2419933 :=
  pass_sound 39655699 102990 2414073 5860 124 cert432.down

set_option maxRecDepth 50000 in
private def cert433 : PLift (pass 39758689 102712 2419933 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region433 : Region 39758689 39861401 2419933 2425792 :=
  pass_sound 39758689 102712 2419933 5859 126 cert433.down

set_option maxRecDepth 50000 in
private def cert434 : PLift (pass 39861401 103728 2425792 5859 150 = true) := ⟨by decide +kernel⟩

private theorem region434 : Region 39861401 39965129 2425792 2431651 :=
  pass_sound 39861401 103728 2425792 5859 150 cert434.down

set_option maxRecDepth 50000 in
private def cert435 : PLift (pass 39965129 103058 2431651 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region435 : Region 39965129 40068187 2431651 2437510 :=
  pass_sound 39965129 103058 2431651 5859 122 cert435.down

set_option maxRecDepth 50000 in
private def cert436 : PLift (pass 40068187 101476 2437510 5860 116 = true) := ⟨by decide +kernel⟩

private theorem region436 : Region 40068187 40169663 2437510 2443370 :=
  pass_sound 40068187 101476 2437510 5860 116 cert436.down

set_option maxRecDepth 50000 in
private def cert437 : PLift (pass 40169663 103160 2443370 5859 162 = true) := ⟨by decide +kernel⟩

private theorem region437 : Region 40169663 40272823 2443370 2449229 :=
  pass_sound 40169663 103160 2443370 5859 162 cert437.down

set_option maxRecDepth 50000 in
private def cert438 : PLift (pass 40272823 101274 2449229 5860 144 = true) := ⟨by decide +kernel⟩

private theorem region438 : Region 40272823 40374097 2449229 2455089 :=
  pass_sound 40272823 101274 2449229 5860 144 cert438.down

set_option maxRecDepth 50000 in
private def cert439 : PLift (pass 40374097 103084 2455089 5859 140 = true) := ⟨by decide +kernel⟩

private theorem region439 : Region 40374097 40477181 2455089 2460948 :=
  pass_sound 40374097 103084 2455089 5859 140 cert439.down

set_option maxRecDepth 50000 in
private def cert440 : PLift (pass 40477181 103386 2460948 5860 108 = true) := ⟨by decide +kernel⟩

private theorem region440 : Region 40477181 40580567 2460948 2466808 :=
  pass_sound 40477181 103386 2460948 5860 108 cert440.down

set_option maxRecDepth 50000 in
private def cert441 : PLift (pass 40580567 103424 2466808 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region441 : Region 40580567 40683991 2466808 2472667 :=
  pass_sound 40580567 103424 2466808 5859 126 cert441.down

set_option maxRecDepth 50000 in
private def cert442 : PLift (pass 40683991 100780 2472667 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region442 : Region 40683991 40784771 2472667 2478526 :=
  pass_sound 40683991 100780 2472667 5859 120 cert442.down

set_option maxRecDepth 50000 in
private def cert443 : PLift (pass 40784771 102518 2478526 5859 150 = true) := ⟨by decide +kernel⟩

private theorem region443 : Region 40784771 40887289 2478526 2484385 :=
  pass_sound 40784771 102518 2478526 5859 150 cert443.down

set_option maxRecDepth 50000 in
private def cert444 : PLift (pass 40887289 103618 2484385 5860 126 = true) := ⟨by decide +kernel⟩

private theorem region444 : Region 40887289 40990907 2484385 2490245 :=
  pass_sound 40887289 103618 2484385 5860 126 cert444.down

set_option maxRecDepth 50000 in
private def cert445 : PLift (pass 40990907 102776 2490245 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region445 : Region 40990907 41093683 2490245 2496104 :=
  pass_sound 40990907 102776 2490245 5859 114 cert445.down

set_option maxRecDepth 50000 in
private def cert446 : PLift (pass 41093683 102114 2496104 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region446 : Region 41093683 41195797 2496104 2501963 :=
  pass_sound 41093683 102114 2496104 5859 126 cert446.down

set_option maxRecDepth 50000 in
private def cert447 : PLift (pass 41195797 103702 2501963 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region447 : Region 41195797 41299499 2501963 2507822 :=
  pass_sound 41195797 103702 2501963 5859 122 cert447.down

set_option maxRecDepth 50000 in
private def cert448 : PLift (pass 41299499 102912 2507822 5860 126 = true) := ⟨by decide +kernel⟩

private theorem region448 : Region 41299499 41402411 2507822 2513682 :=
  pass_sound 41299499 102912 2507822 5860 126 cert448.down

set_option maxRecDepth 50000 in
private def cert449 : PLift (pass 41402411 102566 2513682 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region449 : Region 41402411 41504977 2513682 2519541 :=
  pass_sound 41402411 102566 2513682 5859 126 cert449.down

set_option maxRecDepth 50000 in
private def cert450 : PLift (pass 41504977 104082 2519541 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region450 : Region 41504977 41609059 2519541 2525400 :=
  pass_sound 41504977 104082 2519541 5859 124 cert450.down

set_option maxRecDepth 50000 in
private def cert451 : PLift (pass 41609059 102900 2525400 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region451 : Region 41609059 41711959 2525400 2531259 :=
  pass_sound 41609059 102900 2525400 5859 124 cert451.down

set_option maxRecDepth 50000 in
private def cert452 : PLift (pass 41711959 102498 2531259 5860 124 = true) := ⟨by decide +kernel⟩

private theorem region452 : Region 41711959 41814457 2531259 2537119 :=
  pass_sound 41711959 102498 2531259 5860 124 cert452.down

set_option maxRecDepth 50000 in
private def cert453 : PLift (pass 41814457 102702 2537119 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region453 : Region 41814457 41917159 2537119 2542978 :=
  pass_sound 41814457 102702 2537119 5859 120 cert453.down

set_option maxRecDepth 50000 in
private def cert454 : PLift (pass 41917159 104082 2542978 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region454 : Region 41917159 42021241 2542978 2548837 :=
  pass_sound 41917159 104082 2542978 5859 132 cert454.down

set_option maxRecDepth 50000 in
private def cert455 : PLift (pass 42021241 103458 2548837 5859 168 = true) := ⟨by decide +kernel⟩

private theorem region455 : Region 42021241 42124699 2548837 2554696 :=
  pass_sound 42021241 103458 2548837 5859 168 cert455.down

set_option maxRecDepth 50000 in
private def cert456 : PLift (pass 42124699 101962 2554696 5860 122 = true) := ⟨by decide +kernel⟩

private theorem region456 : Region 42124699 42226661 2554696 2560556 :=
  pass_sound 42124699 101962 2554696 5860 122 cert456.down

set_option maxRecDepth 50000 in
private def cert457 : PLift (pass 42226661 101832 2560556 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region457 : Region 42226661 42328493 2560556 2566415 :=
  pass_sound 42226661 101832 2560556 5859 114 cert457.down

set_option maxRecDepth 50000 in
private def cert458 : PLift (pass 42328493 103430 2566415 5859 140 = true) := ⟨by decide +kernel⟩

private theorem region458 : Region 42328493 42431923 2566415 2572274 :=
  pass_sound 42328493 103430 2566415 5859 140 cert458.down

set_option maxRecDepth 50000 in
private def cert459 : PLift (pass 42431923 102078 2572274 5859 116 = true) := ⟨by decide +kernel⟩

private theorem region459 : Region 42431923 42534001 2572274 2578133 :=
  pass_sound 42431923 102078 2572274 5859 116 cert459.down

set_option maxRecDepth 50000 in
private def cert460 : PLift (pass 42534001 103830 2578133 5860 152 = true) := ⟨by decide +kernel⟩

private theorem region460 : Region 42534001 42637831 2578133 2583993 :=
  pass_sound 42534001 103830 2578133 5860 152 cert460.down

set_option maxRecDepth 50000 in
private def cert461 : PLift (pass 42637831 102886 2583993 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region461 : Region 42637831 42740717 2583993 2589852 :=
  pass_sound 42637831 102886 2583993 5859 124 cert461.down

set_option maxRecDepth 50000 in
private def cert462 : PLift (pass 42740717 102890 2589852 5859 142 = true) := ⟨by decide +kernel⟩

private theorem region462 : Region 42740717 42843607 2589852 2595711 :=
  pass_sound 42740717 102890 2589852 5859 142 cert462.down

set_option maxRecDepth 50000 in
private def cert463 : PLift (pass 42843607 103734 2595711 5859 156 = true) := ⟨by decide +kernel⟩

private theorem region463 : Region 42843607 42947341 2595711 2601570 :=
  pass_sound 42843607 103734 2595711 5859 156 cert463.down

set_option maxRecDepth 50000 in
private def cert464 : PLift (pass 42947341 104376 2601570 5860 124 = true) := ⟨by decide +kernel⟩

private theorem region464 : Region 42947341 43051717 2601570 2607430 :=
  pass_sound 42947341 104376 2601570 5860 124 cert464.down

set_option maxRecDepth 50000 in
private def cert465 : PLift (pass 43051717 102760 2607430 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region465 : Region 43051717 43154477 2607430 2613289 :=
  pass_sound 43051717 102760 2607430 5859 138 cert465.down

set_option maxRecDepth 50000 in
private def cert466 : PLift (pass 43154477 102564 2613289 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region466 : Region 43154477 43257041 2613289 2619148 :=
  pass_sound 43154477 102564 2613289 5859 138 cert466.down

set_option maxRecDepth 50000 in
private def cert467 : PLift (pass 43257041 102606 2619148 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region467 : Region 43257041 43359647 2619148 2625007 :=
  pass_sound 43257041 102606 2619148 5859 126 cert467.down

set_option maxRecDepth 50000 in
private def cert468 : PLift (pass 43359647 103170 2625007 5860 134 = true) := ⟨by decide +kernel⟩

private theorem region468 : Region 43359647 43462817 2625007 2630867 :=
  pass_sound 43359647 103170 2625007 5860 134 cert468.down

set_option maxRecDepth 50000 in
private def cert469 : PLift (pass 43462817 102156 2630867 5859 142 = true) := ⟨by decide +kernel⟩

private theorem region469 : Region 43462817 43564973 2630867 2636726 :=
  pass_sound 43462817 102156 2630867 5859 142 cert469.down

set_option maxRecDepth 50000 in
private def cert470 : PLift (pass 43564973 104628 2636726 5860 144 = true) := ⟨by decide +kernel⟩

private theorem region470 : Region 43564973 43669601 2636726 2642586 :=
  pass_sound 43564973 104628 2636726 5860 144 cert470.down

set_option maxRecDepth 50000 in
private def cert471 : PLift (pass 43669601 103146 2642586 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region471 : Region 43669601 43772747 2642586 2648445 :=
  pass_sound 43669601 103146 2642586 5859 120 cert471.down

set_option maxRecDepth 50000 in
private def cert472 : PLift (pass 43772747 103650 2648445 5860 132 = true) := ⟨by decide +kernel⟩

private theorem region472 : Region 43772747 43876397 2648445 2654305 :=
  pass_sound 43772747 103650 2648445 5860 132 cert472.down

set_option maxRecDepth 50000 in
private def cert473 : PLift (pass 43876397 102002 2654305 5859 148 = true) := ⟨by decide +kernel⟩

private theorem region473 : Region 43876397 43978399 2654305 2660164 :=
  pass_sound 43876397 102002 2654305 5859 148 cert473.down

set_option maxRecDepth 50000 in
private def cert474 : PLift (pass 43978399 103134 2660164 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region474 : Region 43978399 44081533 2660164 2666023 :=
  pass_sound 43978399 103134 2660164 5859 126 cert474.down

set_option maxRecDepth 50000 in
private def cert475 : PLift (pass 44081533 104046 2666023 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region475 : Region 44081533 44185579 2666023 2671882 :=
  pass_sound 44081533 104046 2666023 5859 138 cert475.down

set_option maxRecDepth 50000 in
private def cert476 : PLift (pass 44185579 102234 2671882 5860 120 = true) := ⟨by decide +kernel⟩

private theorem region476 : Region 44185579 44287813 2671882 2677742 :=
  pass_sound 44185579 102234 2671882 5860 120 cert476.down

set_option maxRecDepth 50000 in
private def cert477 : PLift (pass 44287813 104196 2677742 5859 150 = true) := ⟨by decide +kernel⟩

private theorem region477 : Region 44287813 44392009 2677742 2683601 :=
  pass_sound 44287813 104196 2677742 5859 150 cert477.down

set_option maxRecDepth 50000 in
private def cert478 : PLift (pass 44392009 103324 2683601 5859 144 = true) := ⟨by decide +kernel⟩

private theorem region478 : Region 44392009 44495333 2683601 2689460 :=
  pass_sound 44392009 103324 2683601 5859 144 cert478.down

set_option maxRecDepth 50000 in
private def cert479 : PLift (pass 44495333 102270 2689460 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region479 : Region 44495333 44597603 2689460 2695319 :=
  pass_sound 44495333 102270 2689460 5859 114 cert479.down

set_option maxRecDepth 50000 in
private def cert480 : PLift (pass 44597603 102764 2695319 5860 140 = true) := ⟨by decide +kernel⟩

private theorem region480 : Region 44597603 44700367 2695319 2701179 :=
  pass_sound 44597603 102764 2695319 5860 140 cert480.down

set_option maxRecDepth 50000 in
private def cert481 : PLift (pass 44700367 103030 2701179 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region481 : Region 44700367 44803397 2701179 2707038 :=
  pass_sound 44700367 103030 2701179 5859 124 cert481.down

set_option maxRecDepth 50000 in
private def cert482 : PLift (pass 44803397 103656 2707038 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region482 : Region 44803397 44907053 2707038 2712897 :=
  pass_sound 44803397 103656 2707038 5859 132 cert482.down

set_option maxRecDepth 50000 in
private def cert483 : PLift (pass 44907053 103350 2712897 5859 134 = true) := ⟨by decide +kernel⟩

private theorem region483 : Region 44907053 45010403 2712897 2718756 :=
  pass_sound 44907053 103350 2712897 5859 134 cert483.down

set_option maxRecDepth 50000 in
private def cert484 : PLift (pass 45010403 102530 2718756 5860 116 = true) := ⟨by decide +kernel⟩

private theorem region484 : Region 45010403 45112933 2718756 2724616 :=
  pass_sound 45010403 102530 2718756 5860 116 cert484.down

set_option maxRecDepth 50000 in
private def cert485 : PLift (pass 45112933 104010 2724616 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region485 : Region 45112933 45216943 2724616 2730475 :=
  pass_sound 45112933 104010 2724616 5859 132 cert485.down

set_option maxRecDepth 50000 in
private def cert486 : PLift (pass 45216943 101598 2730475 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region486 : Region 45216943 45318541 2730475 2736334 :=
  pass_sound 45216943 101598 2730475 5859 132 cert486.down

set_option maxRecDepth 50000 in
private def cert487 : PLift (pass 45318541 103240 2736334 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region487 : Region 45318541 45421781 2736334 2742193 :=
  pass_sound 45318541 103240 2736334 5859 122 cert487.down

set_option maxRecDepth 50000 in
private def cert488 : PLift (pass 45421781 102350 2742193 5860 126 = true) := ⟨by decide +kernel⟩

private theorem region488 : Region 45421781 45524131 2742193 2748053 :=
  pass_sound 45421781 102350 2742193 5860 126 cert488.down

set_option maxRecDepth 50000 in
private def cert489 : PLift (pass 45524131 102676 2748053 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region489 : Region 45524131 45626807 2748053 2753912 :=
  pass_sound 45524131 102676 2748053 5859 132 cert489.down

set_option maxRecDepth 50000 in
private def cert490 : PLift (pass 45626807 103784 2753912 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region490 : Region 45626807 45730591 2753912 2759771 :=
  pass_sound 45626807 103784 2753912 5859 120 cert490.down

set_option maxRecDepth 50000 in
private def cert491 : PLift (pass 45730591 104026 2759771 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region491 : Region 45730591 45834617 2759771 2765630 :=
  pass_sound 45730591 104026 2759771 5859 138 cert491.down

set_option maxRecDepth 50000 in
private def cert492 : PLift (pass 45834617 101970 2765630 5860 122 = true) := ⟨by decide +kernel⟩

private theorem region492 : Region 45834617 45936587 2765630 2771490 :=
  pass_sound 45834617 101970 2765630 5860 122 cert492.down

set_option maxRecDepth 50000 in
private def cert493 : PLift (pass 45936587 104106 2771490 5859 198 = true) := ⟨by decide +kernel⟩

private theorem region493 : Region 45936587 46040693 2771490 2777349 :=
  pass_sound 45936587 104106 2771490 5859 198 cert493.down

set_option maxRecDepth 50000 in
private def cert494 : PLift (pass 46040693 103844 2777349 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region494 : Region 46040693 46144537 2777349 2783208 :=
  pass_sound 46040693 103844 2777349 5859 120 cert494.down

set_option maxRecDepth 50000 in
private def cert495 : PLift (pass 46144537 103374 2783208 5859 108 = true) := ⟨by decide +kernel⟩

private theorem region495 : Region 46144537 46247911 2783208 2789067 :=
  pass_sound 46144537 103374 2783208 5859 108 cert495.down

set_option maxRecDepth 50000 in
private def cert496 : PLift (pass 46247911 103648 2789067 5860 132 = true) := ⟨by decide +kernel⟩

private theorem region496 : Region 46247911 46351559 2789067 2794927 :=
  pass_sound 46247911 103648 2789067 5860 132 cert496.down

set_option maxRecDepth 50000 in
private def cert497 : PLift (pass 46351559 103940 2794927 5859 162 = true) := ⟨by decide +kernel⟩

private theorem region497 : Region 46351559 46455499 2794927 2800786 :=
  pass_sound 46351559 103940 2794927 5859 162 cert497.down

set_option maxRecDepth 50000 in
private def cert498 : PLift (pass 46455499 103254 2800786 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region498 : Region 46455499 46558753 2800786 2806645 :=
  pass_sound 46455499 103254 2800786 5859 132 cert498.down

set_option maxRecDepth 50000 in
private def cert499 : PLift (pass 46558753 102828 2806645 5859 114 = true) := ⟨by decide +kernel⟩

private theorem region499 : Region 46558753 46661581 2806645 2812504 :=
  pass_sound 46558753 102828 2806645 5859 114 cert499.down

set_option maxRecDepth 50000 in
private def cert500 : PLift (pass 46661581 103602 2812504 5860 138 = true) := ⟨by decide +kernel⟩

private theorem region500 : Region 46661581 46765183 2812504 2818364 :=
  pass_sound 46661581 103602 2812504 5860 138 cert500.down

set_option maxRecDepth 50000 in
private def cert501 : PLift (pass 46765183 103498 2818364 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region501 : Region 46765183 46868681 2818364 2824223 :=
  pass_sound 46765183 103498 2818364 5859 138 cert501.down

set_option maxRecDepth 50000 in
private def cert502 : PLift (pass 46868681 103392 2824223 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region502 : Region 46868681 46972073 2824223 2830082 :=
  pass_sound 46868681 103392 2824223 5859 124 cert502.down

set_option maxRecDepth 50000 in
private def cert503 : PLift (pass 46972073 104540 2830082 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region503 : Region 46972073 47076613 2830082 2835941 :=
  pass_sound 46972073 104540 2830082 5859 138 cert503.down

set_option maxRecDepth 50000 in
private def cert504 : PLift (pass 47076613 102774 2835941 5860 162 = true) := ⟨by decide +kernel⟩

private theorem region504 : Region 47076613 47179387 2835941 2841801 :=
  pass_sound 47076613 102774 2835941 5860 162 cert504.down

set_option maxRecDepth 50000 in
private def cert505 : PLift (pass 47179387 103440 2841801 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region505 : Region 47179387 47282827 2841801 2847660 :=
  pass_sound 47179387 103440 2841801 5859 120 cert505.down

set_option maxRecDepth 50000 in
private def cert506 : PLift (pass 47282827 103396 2847660 5859 220 = true) := ⟨by decide +kernel⟩

private theorem region506 : Region 47282827 47386223 2847660 2853519 :=
  pass_sound 47282827 103396 2847660 5859 220 cert506.down

set_option maxRecDepth 50000 in
private def cert507 : PLift (pass 47386223 103808 2853519 5859 176 = true) := ⟨by decide +kernel⟩

private theorem region507 : Region 47386223 47490031 2853519 2859378 :=
  pass_sound 47386223 103808 2853519 5859 176 cert507.down

set_option maxRecDepth 50000 in
private def cert508 : PLift (pass 47490031 103642 2859378 5860 134 = true) := ⟨by decide +kernel⟩

private theorem region508 : Region 47490031 47593673 2859378 2865238 :=
  pass_sound 47490031 103642 2859378 5860 134 cert508.down

set_option maxRecDepth 50000 in
private def cert509 : PLift (pass 47593673 104268 2865238 5859 126 = true) := ⟨by decide +kernel⟩

private theorem region509 : Region 47593673 47697941 2865238 2871097 :=
  pass_sound 47593673 104268 2865238 5859 126 cert509.down

set_option maxRecDepth 50000 in
private def cert510 : PLift (pass 47697941 104426 2871097 5859 140 = true) := ⟨by decide +kernel⟩

private theorem region510 : Region 47697941 47802367 2871097 2876956 :=
  pass_sound 47697941 104426 2871097 5859 140 cert510.down

set_option maxRecDepth 50000 in
private def cert511 : PLift (pass 47802367 102610 2876956 5859 136 = true) := ⟨by decide +kernel⟩

private theorem region511 : Region 47802367 47904977 2876956 2882815 :=
  pass_sound 47802367 102610 2876956 5859 136 cert511.down

set_option maxRecDepth 50000 in
private def cert512 : PLift (pass 47904977 104580 2882815 5860 164 = true) := ⟨by decide +kernel⟩

private theorem region512 : Region 47904977 48009557 2882815 2888675 :=
  pass_sound 47904977 104580 2882815 5860 164 cert512.down

set_option maxRecDepth 50000 in
private def cert513 : PLift (pass 48009557 103910 2888675 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region513 : Region 48009557 48113467 2888675 2894534 :=
  pass_sound 48009557 103910 2888675 5859 132 cert513.down

set_option maxRecDepth 50000 in
private def cert514 : PLift (pass 48113467 103782 2894534 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region514 : Region 48113467 48217249 2894534 2900393 :=
  pass_sound 48113467 103782 2894534 5859 124 cert514.down

set_option maxRecDepth 50000 in
private def cert515 : PLift (pass 48217249 103918 2900393 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region515 : Region 48217249 48321167 2900393 2906252 :=
  pass_sound 48217249 103918 2900393 5859 120 cert515.down

set_option maxRecDepth 50000 in
private def cert516 : PLift (pass 48321167 103956 2906252 5860 148 = true) := ⟨by decide +kernel⟩

private theorem region516 : Region 48321167 48425123 2906252 2912112 :=
  pass_sound 48321167 103956 2906252 5860 148 cert516.down

set_option maxRecDepth 50000 in
private def cert517 : PLift (pass 48425123 103034 2912112 5859 140 = true) := ⟨by decide +kernel⟩

private theorem region517 : Region 48425123 48528157 2912112 2917971 :=
  pass_sound 48425123 103034 2912112 5859 140 cert517.down

set_option maxRecDepth 50000 in
private def cert518 : PLift (pass 48528157 104410 2917971 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region518 : Region 48528157 48632567 2917971 2923830 :=
  pass_sound 48528157 104410 2917971 5859 132 cert518.down

set_option maxRecDepth 50000 in
private def cert519 : PLift (pass 48632567 104544 2923830 5859 118 = true) := ⟨by decide +kernel⟩

private theorem region519 : Region 48632567 48737111 2923830 2929689 :=
  pass_sound 48632567 104544 2923830 5859 118 cert519.down

set_option maxRecDepth 50000 in
private def cert520 : PLift (pass 48737111 103388 2929689 5860 138 = true) := ⟨by decide +kernel⟩

private theorem region520 : Region 48737111 48840499 2929689 2935549 :=
  pass_sound 48737111 103388 2929689 5860 138 cert520.down

set_option maxRecDepth 50000 in
private def cert521 : PLift (pass 48840499 103918 2935549 5859 122 = true) := ⟨by decide +kernel⟩

private theorem region521 : Region 48840499 48944417 2935549 2941408 :=
  pass_sound 48840499 103918 2935549 5859 122 cert521.down

set_option maxRecDepth 50000 in
private def cert522 : PLift (pass 48944417 104120 2941408 5859 146 = true) := ⟨by decide +kernel⟩

private theorem region522 : Region 48944417 49048537 2941408 2947267 :=
  pass_sound 48944417 104120 2941408 5859 146 cert522.down

set_option maxRecDepth 50000 in
private def cert523 : PLift (pass 49048537 103900 2947267 5859 138 = true) := ⟨by decide +kernel⟩

private theorem region523 : Region 49048537 49152437 2947267 2953126 :=
  pass_sound 49048537 103900 2947267 5859 138 cert523.down

set_option maxRecDepth 50000 in
private def cert524 : PLift (pass 49152437 103002 2953126 5860 128 = true) := ⟨by decide +kernel⟩

private theorem region524 : Region 49152437 49255439 2953126 2958986 :=
  pass_sound 49152437 103002 2953126 5860 128 cert524.down

set_option maxRecDepth 50000 in
private def cert525 : PLift (pass 49255439 103664 2958986 5859 158 = true) := ⟨by decide +kernel⟩

private theorem region525 : Region 49255439 49359103 2958986 2964845 :=
  pass_sound 49255439 103664 2958986 5859 158 cert525.down

set_option maxRecDepth 50000 in
private def cert526 : PLift (pass 49359103 103470 2964845 5859 150 = true) := ⟨by decide +kernel⟩

private theorem region526 : Region 49359103 49462573 2964845 2970704 :=
  pass_sound 49359103 103470 2964845 5859 150 cert526.down

set_option maxRecDepth 50000 in
private def cert527 : PLift (pass 49462573 102928 2970704 5859 120 = true) := ⟨by decide +kernel⟩

private theorem region527 : Region 49462573 49565501 2970704 2976563 :=
  pass_sound 49462573 102928 2970704 5859 120 cert527.down

set_option maxRecDepth 50000 in
private def cert528 : PLift (pass 49565501 102998 2976563 5860 118 = true) := ⟨by decide +kernel⟩

private theorem region528 : Region 49565501 49668499 2976563 2982423 :=
  pass_sound 49565501 102998 2976563 5860 118 cert528.down

set_option maxRecDepth 50000 in
private def cert529 : PLift (pass 49668499 104100 2982423 5859 132 = true) := ⟨by decide +kernel⟩

private theorem region529 : Region 49668499 49772599 2982423 2988282 :=
  pass_sound 49668499 104100 2982423 5859 132 cert529.down

set_option maxRecDepth 50000 in
private def cert530 : PLift (pass 49772599 103900 2988282 5859 124 = true) := ⟨by decide +kernel⟩

private theorem region530 : Region 49772599 49876499 2988282 2994141 :=
  pass_sound 49772599 103900 2988282 5859 124 cert530.down

set_option maxRecDepth 50000 in
private def cert531 : PLift (pass 49876499 103194 2994141 5859 156 = true) := ⟨by decide +kernel⟩

private theorem region531 : Region 49876499 49979693 2994141 3000000 :=
  pass_sound 49876499 103194 2994141 5859 156 cert531.down

private theorem certRegion : Region 233 49979693 50 3000000 := (join (join (join (join (join (join (join (join (join (join region0 region1) (join region2 region3)) (join (join region4 region5) (join region6 region7))) (join (join (join region8 region9) (join region10 region11)) (join (join region12 region13) (join region14 region15)))) (join (join (join (join region16 region17) (join region18 region19)) (join (join region20 region21) (join region22 region23))) (join (join (join region24 region25) (join region26 region27)) (join (join region28 region29) (join region30 region31))))) (join (join (join (join (join region32 region33) (join region34 region35)) (join (join region36 region37) (join region38 region39))) (join (join (join region40 region41) (join region42 region43)) (join (join region44 region45) (join region46 region47)))) (join (join (join (join region48 region49) (join region50 region51)) (join (join region52 region53) (join region54 region55))) (join (join (join region56 region57) (join region58 region59)) (join (join region60 region61) (join region62 region63)))))) (join (join (join (join (join (join region64 region65) (join region66 region67)) (join (join region68 region69) (join region70 region71))) (join (join (join region72 region73) (join region74 region75)) (join (join region76 region77) (join region78 region79)))) (join (join (join (join region80 region81) (join region82 region83)) (join (join region84 region85) (join region86 region87))) (join (join (join region88 region89) (join region90 region91)) (join (join region92 region93) (join region94 region95))))) (join (join (join (join (join region96 region97) (join region98 region99)) (join (join region100 region101) (join region102 region103))) (join (join (join region104 region105) (join region106 region107)) (join (join region108 region109) (join region110 region111)))) (join (join (join (join region112 region113) (join region114 region115)) (join (join region116 region117) (join region118 region119))) (join (join (join region120 region121) (join region122 region123)) (join (join region124 region125) (join region126 region127))))))) (join (join (join (join (join (join (join region128 region129) (join region130 region131)) (join (join region132 region133) (join region134 region135))) (join (join (join region136 region137) (join region138 region139)) (join (join region140 region141) (join region142 region143)))) (join (join (join (join region144 region145) (join region146 region147)) (join (join region148 region149) (join region150 region151))) (join (join (join region152 region153) (join region154 region155)) (join (join region156 region157) (join region158 region159))))) (join (join (join (join (join region160 region161) (join region162 region163)) (join (join region164 region165) (join region166 region167))) (join (join (join region168 region169) (join region170 region171)) (join (join region172 region173) (join region174 region175)))) (join (join (join (join region176 region177) (join region178 region179)) (join (join region180 region181) (join region182 region183))) (join (join (join region184 region185) (join region186 region187)) (join (join region188 region189) (join region190 region191)))))) (join (join (join (join (join (join region192 region193) (join region194 region195)) (join (join region196 region197) (join region198 region199))) (join (join (join region200 region201) (join region202 region203)) (join (join region204 region205) (join region206 region207)))) (join (join (join (join region208 region209) (join region210 region211)) (join (join region212 region213) (join region214 region215))) (join (join (join region216 region217) (join region218 region219)) (join (join region220 region221) (join region222 region223))))) (join (join (join (join (join region224 region225) (join region226 region227)) (join (join region228 region229) (join region230 region231))) (join (join (join region232 region233) (join region234 region235)) (join (join region236 region237) (join region238 region239)))) (join (join (join (join region240 region241) (join region242 region243)) (join (join region244 region245) (join region246 region247))) (join (join (join region248 region249) (join region250 region251)) (join (join region252 region253) (join region254 region255)))))))) (join (join (join (join (join (join (join (join region256 region257) (join region258 region259)) (join (join region260 region261) (join region262 region263))) (join (join (join region264 region265) (join region266 region267)) (join (join region268 region269) (join region270 region271)))) (join (join (join (join region272 region273) (join region274 region275)) (join (join region276 region277) (join region278 region279))) (join (join (join region280 region281) (join region282 region283)) (join (join region284 region285) (join region286 region287))))) (join (join (join (join (join region288 region289) (join region290 region291)) (join (join region292 region293) (join region294 region295))) (join (join (join region296 region297) (join region298 region299)) (join (join region300 region301) (join region302 region303)))) (join (join (join (join region304 region305) (join region306 region307)) (join (join region308 region309) (join region310 region311))) (join (join (join region312 region313) (join region314 region315)) (join (join region316 region317) (join region318 region319)))))) (join (join (join (join (join (join region320 region321) (join region322 region323)) (join (join region324 region325) (join region326 region327))) (join (join (join region328 region329) (join region330 region331)) (join (join region332 region333) (join region334 region335)))) (join (join (join (join region336 region337) (join region338 region339)) (join (join region340 region341) (join region342 region343))) (join (join (join region344 region345) (join region346 region347)) (join (join region348 region349) (join region350 region351))))) (join (join (join (join (join region352 region353) (join region354 region355)) (join (join region356 region357) (join region358 region359))) (join (join (join region360 region361) (join region362 region363)) (join (join region364 region365) (join region366 region367)))) (join (join (join (join region368 region369) (join region370 region371)) (join (join region372 region373) (join region374 region375))) (join (join (join region376 region377) (join region378 region379)) (join (join region380 region381) (join region382 region383))))))) (join (join (join (join (join (join (join region384 region385) (join region386 region387)) (join (join region388 region389) (join region390 region391))) (join (join (join region392 region393) (join region394 region395)) (join (join region396 region397) (join region398 region399)))) (join (join (join (join region400 region401) (join region402 region403)) (join (join region404 region405) (join region406 region407))) (join (join (join region408 region409) (join region410 region411)) (join (join region412 region413) (join region414 region415))))) (join (join (join (join (join region416 region417) (join region418 region419)) (join (join region420 region421) (join region422 region423))) (join (join (join region424 region425) (join region426 region427)) (join (join region428 region429) (join region430 region431)))) (join (join (join (join region432 region433) (join region434 region435)) (join (join region436 region437) (join region438 region439))) (join (join (join region440 region441) (join region442 region443)) (join (join region444 region445) (join region446 region447)))))) (join (join (join (join (join (join region448 region449) (join region450 region451)) (join (join region452 region453) (join region454 region455))) (join (join (join region456 region457) (join region458 region459)) (join (join region460 region461) (join region462 region463)))) (join (join (join (join region464 region465) (join region466 region467)) (join (join region468 region469) (join region470 region471))) (join (join (join region472 region473) (join region474 region475)) (join (join region476 region477) (join region478 region479))))) (join (join (join (join (join region480 region481) (join region482 region483)) (join (join region484 region485) (join region486 region487))) (join (join (join region488 region489) (join region490 region491)) (join (join region492 region493) (join region494 region495)))) (join (join (join (join region496 region497) (join region498 region499)) (join (join region500 region501) (join region502 region503))) (join (join (join region504 region505) (join region506 region507)) (join (join region508 region509) (join region510 region511))))))))) (join (join (join (join (join region512 region513) (join region514 region515)) (join (join region516 region517) (join region518 region519))) (join (join (join region520 region521) (join region522 region523)) (join (join region524 region525) (join region526 region527)))) (join (join region528 region529) (join region530 region531))))

private theorem full {n : ℕ} (h : 0<n) (u : n≤3000000) : Target n := by
  cases n with
  | zero => omega
  | succ k =>
    by_cases hk : k<50
    · exact small hk
    · exact (certRegion (by decide +kernel)).2 (k+1) (by omega) u

end OrdowskiGaps

theorem OMA.solution : OMA.R_OeisA40_conjecture_R1.H1 := by
  intro n hn hu
  exact OrdowskiGaps.full hn hu
