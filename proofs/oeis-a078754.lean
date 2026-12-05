import OMAStatements.S_oeis_a078754
import Mathlib

namespace OMA.A078754Proof

open OMA.S_oeis_a078754 Nat

theorem primeCount_eq (m : ℕ) (hm : 1 ≤ m) :
    primeCount m = Nat.count (fun k => Nat.Prime (m + k)) (m + 1) := by
  unfold primeCount Nat.primeCounting Nat.primeCounting'
  rw [show 2 * m + 1 = m + (m + 1) by omega, Nat.count_add, show m - 1 + 1 = m by omega]
  omega

theorem window_ge (m : ℕ) :
    ((Finset.Ioc m (2 * m)).filter Nat.Prime).card ≤
      Nat.count (fun k => Nat.Prime (m + k)) (m + 1) := by
  rw [Nat.count_eq_card_filter_range]
  apply Finset.card_le_card_of_injOn (fun p => p - m)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    refine ⟨by omega, ?_⟩
    rw [show m + (p - m) = p by omega]; exact hp.2
  · intro p hp q hq h
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hp hq
    simp only at h
    omega

theorem list_ge (Lp : List ℕ) (hL : ∀ p ∈ Lp, p.Prime) (hN : Lp.Nodup) (m lo hi : ℕ)
    (h1 : m ≤ lo) (h2 : hi ≤ 2 * m) :
    (Lp.filter (fun p => decide (lo ≤ p ∧ p ≤ hi))).length ≤
      Nat.count (fun k => Nat.Prime (m + k)) (m + 1) := by
  rw [Nat.count_eq_card_filter_range, ← List.toFinset_card_of_nodup (hN.filter _)]
  apply Finset.card_le_card_of_injOn (fun p => p - m)
  · intro p hp
    simp only [List.coe_toFinset, List.mem_filter, decide_eq_true_eq, Set.mem_setOf_eq] at hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    refine ⟨by omega, ?_⟩
    rw [show m + (p - m) = p by omega]; exact hL p hp.1
  · intro p hp q hq h
    simp only [List.coe_toFinset, List.mem_filter, decide_eq_true_eq, Set.mem_setOf_eq] at hp hq
    simp only at h
    omega

def pb (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (sqrt n + 1)).all (fun m => decide (m < 2) || n % m != 0)

theorem pb_iff (n : ℕ) : pb n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm1 hm2 => ?_⟩
    rcases h m (by omega) with h | h
    · omega
    · exact h
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm => ?_⟩
    by_cases hm2 : m < 2
    · left; exact hm2
    · right; exact h m (by omega) (by omega)

theorem count_pb (a n : ℕ) : Nat.count (fun k => Nat.Prime (a + k)) n =
    Nat.count (fun k => pb (a + k) = true) n := by
  simp only [Nat.count_eq_card_filter_range, pb_iff]

theorem cb_bound (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let f x := x ^ n.centralBinom.factorization x
  have hsplit : centralBinom n = (∏ x ∈ Finset.range (2 * n / 3 + 1), f x) *
      ∏ x ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), f x := by
    rw [Finset.prod_range_mul_prod_Ico _ (by omega)]
    exact (Nat.prod_pow_factorization_centralBinom n).symm
  rw [hsplit]
  apply mul_le_mul'
  · let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · calc ∏ x ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), f x
        ≤ ∏ x ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), (if x.Prime ∧ n < x then x else 1) := by
          apply Finset.prod_le_prod'
          intro x hx
          rw [Finset.mem_Ico] at hx
          split_ifs with h
          · have : n.centralBinom.factorization x ≤ 1 := by
              apply Nat.factorization_choose_le_one
              nlinarith
            exact (pow_right_mono₀ h.1.one_lt.le this).trans (pow_one x).le
          · by_cases hp : x.Prime
            · have hxn : x ≤ n := by
                by_contra hc; exact h ⟨hp, by omega⟩
              dsimp only [f]
              rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hxn
                (by omega), pow_zero]
            · dsimp only [f]; rw [factorization_eq_zero_of_not_prime _ hp, pow_zero]
      _ = ∏ x ∈ (Finset.Ico (2 * n / 3 + 1) (2 * n + 1)).filter (fun x => x.Prime ∧ n < x), x := by
          rw [Finset.prod_filter]
      _ = ∏ x ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, x := by
          congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp, h3⟩; exact ⟨⟨h3, by omega⟩, hp⟩
          · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, by omega⟩, hp, h1⟩
      _ ≤ (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
          apply Finset.prod_le_pow_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hx
          omega

theorem expo (j : ℕ) (hj : 13 ≤ j) :
    3 * ((j + 1) + (j + 2) * (2 ^ ((j + 3) / 2) + 56)) + 6 ≤ 2 ^ (j + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = 13 + k := ⟨j - 13, by omega⟩
  have key : ∀ k, (3 * ((13 + 2 * k + 1) + (13 + 2 * k + 2) * (2 ^ (8 + k) + 56)) + 6 ≤
      2 ^ (13 + 2 * k + 1)) ∧
      (3 * ((14 + 2 * k + 1) + (14 + 2 * k + 2) * (2 ^ (8 + k) + 56)) + 6 ≤
      2 ^ (14 + 2 * k + 1)) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have e1 : 2 ^ (8 + (k + 1)) = 2 * 2 ^ (8 + k) := by rw [show 8 + (k+1) = (8 + k) + 1 by omega, pow_succ]; ring
      have e2 : 2 ^ (13 + 2 * (k + 1) + 1) = 4 * 2 ^ (13 + 2 * k + 1) := by
        rw [show 13 + 2 * (k+1) + 1 = (13 + 2 * k + 1) + 2 by omega, pow_add]; ring
      have e3 : 2 ^ (14 + 2 * (k + 1) + 1) = 4 * 2 ^ (14 + 2 * k + 1) := by
        rw [show 14 + 2 * (k+1) + 1 = (14 + 2 * k + 1) + 2 by omega, pow_add]; ring
      rw [e1, e2, e3]
      constructor <;> nlinarith [Nat.zero_le (2 ^ (8 + k)), Nat.zero_le k]
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    have := (key r).1
    rw [show (13 + (r + r) + 3) / 2 = 8 + r by omega, show 13 + (r + r) = 13 + 2 * r by ring]
    exact this
  · subst hr
    have := (key r).2
    rw [show (13 + (2 * r + 1) + 3) / 2 = 8 + r by omega,
      show 13 + (2 * r + 1) = 14 + 2 * r by ring]
    exact this

theorem tail_big (n : ℕ) (hn : 8192 ≤ n) :
    n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ 56) ≤ 4 ^ n := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hj : 13 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  generalize Nat.log 2 n = j at h1 h2 hj
  have hE := expo j hj
  generalize ht : (j + 3) / 2 = t at hE
  have hp1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hp2 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
  have h2n : 2 * n ≤ 2 ^ (j + 2) := by omega
  have hs : sqrt (2 * n) < 2 ^ t := by
    rw [Nat.sqrt_lt']
    calc 2 * n < 2 ^ (j + 2) := by omega
      _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
  have hA : (2 * n) ^ sqrt (2 * n) ≤ (2 ^ (j + 2)) ^ (2 ^ t) :=
    (Nat.pow_le_pow_left h2n _).trans (Nat.pow_le_pow_right (by positivity) hs.le)
  calc n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ 56)
      ≤ 2 ^ (j + 1) * ((2 ^ (j + 2)) ^ (2 ^ t) * 4 ^ (2 * n / 3) * (2 ^ (j + 2)) ^ 56) := by
        apply Nat.mul_le_mul (by omega)
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hA) (Nat.pow_le_pow_left h2n 56)
    _ = 4 ^ (2 * n / 3) * 2 ^ ((j + 1) + (j + 2) * (2 ^ t + 56)) := by
        rw [← pow_mul, ← pow_mul]; ring
    _ ≤ 4 ^ (2 * n / 3) * 2 ^ (2 * (n - 2 * n / 3)) := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 4 ^ n := by
        rw [pow_mul, show (2:ℕ) ^ 2 = 4 by norm_num, ← pow_add]; congr 1; omega

theorem block (a b n : ℕ) (hab : b * (2 * b) ^ (sqrt (2 * b) + 56) ≤ 4 ^ (a / 3))
    (ha : a ≤ n) (hb : n ≤ b) :
    n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ 56) ≤ 4 ^ n := by
  have h2 : 2 * n ≤ 2 * b := by omega
  have hs : sqrt (2 * n) ≤ sqrt (2 * b) := Nat.sqrt_le_sqrt h2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ 56)
      ≤ b * ((2 * b) ^ sqrt (2 * b) * 4 ^ (2 * n / 3) * (2 * b) ^ 56) := by
        apply Nat.mul_le_mul hb
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left h2 _).trans
          (Nat.pow_le_pow_right (by omega) hs))) (Nat.pow_le_pow_left h2 _)
    _ = (b * (2 * b) ^ (sqrt (2 * b) + 56)) * 4 ^ (2 * n / 3) := by rw [pow_add]; ring
    _ ≤ 4 ^ (a / 3) * 4 ^ (2 * n / 3) := Nat.mul_le_mul_right _ hab
    _ ≤ 4 ^ (n - 2 * n / 3) * 4 ^ (2 * n / 3) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 4 ^ n := by rw [← pow_add]; congr 1; omega

theorem blk1 : 4590 * (2 * 4590) ^ (sqrt (2 * 4590) + 56) ≤ 4 ^ (3000 / 3) := by decide +kernel

theorem blk2 : 8192 * (2 * 8192) ^ (sqrt (2 * 8192) + 56) ≤ 4 ^ (4590 / 3) := by decide +kernel

theorem tail (n : ℕ) (hn : 3000 ≤ n) : 57 ≤ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  by_contra h
  push_neg at h
  have hI : n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ 56) ≤ 4 ^ n := by
    by_cases hb : 8192 ≤ n
    · exact tail_big n hb
    · by_cases hc : n ≤ 4590
      · exact block 3000 4590 n blk1 hn hc
      · exact block 4590 8192 n blk2 (by omega) (by omega)
  have hc := cb_bound n (by omega)
  have h4 := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hp : (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card ≤ (2 * n) ^ 56 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.mul_le_mul_left n (hc.trans (Nat.mul_le_mul_left _ hp))
  omega

def Lp : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987]

def Lp1 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]

theorem Lp_pb : ∀ p ∈ Lp, pb p = true := by decide +kernel

theorem Lp_prime : ∀ p ∈ Lp, p.Prime := fun p hp => (pb_iff p).1 (Lp_pb p hp)

theorem Lp_chain : Lp.IsChain (· < ·) := by decide +kernel

theorem Lp_nodup : Lp.Nodup :=
  (List.isChain_iff_pairwise.mp Lp_chain).imp (fun h => Nat.ne_of_lt h)

theorem Lp1_pb : ∀ p ∈ Lp1, pb p = true := by decide +kernel

theorem Lp1_prime : ∀ p ∈ Lp1, p.Prime := fun p hp => (pb_iff p).1 (Lp1_pb p hp)

theorem Lp1_chain : Lp1.IsChain (· < ·) := by decide +kernel

theorem Lp1_nodup : Lp1.Nodup :=
  (List.isChain_iff_pairwise.mp Lp1_chain).imp (fun h => Nat.ne_of_lt h)

def chunks : List (ℕ × ℕ) :=
  [(364, 367), (368, 373), (374, 383), (384, 401), (402, 431), (432, 491), (492, 601),
    (602, 811), (812, 1229), (1230, 2029), (2030, 2999)]

theorem chunks_cover (m : ℕ) (h1 : m < 3000) (h2 : 364 ≤ m) :
    ∃ c ∈ chunks, c.1 ≤ m ∧ m ≤ c.2 := by
  have h : (364 ≤ m ∧ m ≤ 367) ∨
      (368 ≤ m ∧ m ≤ 373) ∨
      (374 ≤ m ∧ m ≤ 383) ∨
      (384 ≤ m ∧ m ≤ 401) ∨
      (402 ≤ m ∧ m ≤ 431) ∨
      (432 ≤ m ∧ m ≤ 491) ∨
      (492 ≤ m ∧ m ≤ 601) ∨
      (602 ≤ m ∧ m ≤ 811) ∨
      (812 ≤ m ∧ m ≤ 1229) ∨
      (1230 ≤ m ∧ m ≤ 2029) ∨
      (2030 ≤ m ∧ m ≤ 2999) := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨(364, 367), by simp [chunks], by simp only; omega, by simp only; omega⟩
  · exact ⟨(368, 373), by simp [chunks], by simp only; omega, by simp only; omega⟩
  · exact ⟨(374, 383), by simp [chunks], by simp only; omega, by simp only; omega⟩
  · exact ⟨(384, 401), by simp [chunks], by simp only; omega, by simp only; omega⟩
  · exact ⟨(402, 431), by simp [chunks], by simp only; omega, by simp only; omega⟩
  · exact ⟨(432, 491), by simp [chunks], by simp only; omega, by simp only; omega⟩
  · exact ⟨(492, 601), by simp [chunks], by simp only; omega, by simp only; omega⟩
  · exact ⟨(602, 811), by simp [chunks], by simp only; omega, by simp only; omega⟩
  · exact ⟨(812, 1229), by simp [chunks], by simp only; omega, by simp only; omega⟩
  · exact ⟨(1230, 2029), by simp [chunks], by simp only; omega, by simp only; omega⟩
  · exact ⟨(2030, 2999), by simp [chunks], by simp only; omega, by simp only; omega⟩

theorem chunks_ok : ∀ c ∈ chunks,
    56 < (Lp.filter (fun p => decide (c.2 ≤ p ∧ p ≤ 2 * c.1))).length := by decide +kernel

theorem midA (m : ℕ) (h1 : m < 3000) (h2 : 364 ≤ m) :
    56 < Nat.count (fun k => Nat.Prime (m + k)) (m + 1) := by
  obtain ⟨c, hc, hc1, hc2⟩ := chunks_cover m h1 h2
  have := chunks_ok c hc
  have := list_ge Lp Lp_prime Lp_nodup m c.2 (2 * c.1) hc2 (by omega)
  omega

theorem midB1 : ∀ m < 364, 1 ≤ m →
    (publishedCutoffs.filter (fun x => decide (x < m))).length <
      (Lp1.filter (fun p => decide (m ≤ p ∧ p ≤ 2 * m))).length := by decide +kernel

theorem midB2 : ∀ i : Fin publishedCutoffs.length, ∀ m < 364, publishedCutoffs.get i < m →
    i.val + 1 ≤ (publishedCutoffs.filter (fun x => decide (x < m))).length := by decide +kernel

theorem midB (i : Fin publishedCutoffs.length) (m : ℕ) (h1 : m < 364)
    (h2 : publishedCutoffs.get i < m) :
    i.val + 1 < Nat.count (fun k => Nat.Prime (m + k)) (m + 1) := by
  have := midB1 m h1 (by omega)
  have := midB2 i m h1 h2
  have := list_ge Lp1 Lp1_prime Lp1_nodup m m (2 * m) le_rfl le_rfl
  omega

theorem upper_pb : ∀ i : Fin publishedCutoffs.length, 1 ≤ publishedCutoffs.get i ∧
    Nat.count (fun k => pb (publishedCutoffs.get i + k) = true) (publishedCutoffs.get i + 1)
      ≤ i.val + 1 := by decide +kernel

theorem upper (i : Fin publishedCutoffs.length) : 1 ≤ publishedCutoffs.get i ∧
    Nat.count (fun k => Nat.Prime (publishedCutoffs.get i + k)) (publishedCutoffs.get i + 1)
      ≤ i.val + 1 := by
  rw [count_pb]; exact upper_pb i

end OMA.A078754Proof

open OMA.A078754Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a078754.main := by
  intro i
  have hi : i.val < 56 := i.isLt
  constructor
  · intro m hm
    have hm1 : 1 ≤ m := by omega
    rw [primeCount_eq m hm1]
    by_cases h1 : 3000 ≤ m
    · have := tail m h1
      have := window_ge m
      omega
    by_cases h2 : 364 ≤ m
    · have := midA m (by omega) h2
      omega
    · have := midB i m (by omega) hm
      omega
  · intro b hb
    by_contra hc
    push_neg at hc
    have h := hb _ hc
    obtain ⟨hpos, hup⟩ := upper i
    rw [primeCount_eq _ hpos] at h
    omega
