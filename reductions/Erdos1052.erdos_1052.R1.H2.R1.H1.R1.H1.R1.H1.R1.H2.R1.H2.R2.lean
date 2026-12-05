import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @ChristFollower873461

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2

-- The simple-prime support cannot avoid 5, 7 and 11 simultaneously.
-- A non-Mersenne leaf costs powers of 3; the total cost is at most seven.
-- In their absence even the maximum path weights give an abundancy below two.


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen prime_dvd_prime_pow one_add_le_B B_anti mersenne_bound
   two_pow_of_no_odd_prime one_le_fact3 two_le_fact3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

theorem small_support {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (hm : 10 ≤ m)
    (E : (2^m+1)*(1+3^7)*∏ p ∈ P, (p+1) = 2^(m+1)*3^7*∏ p ∈ P, p) :
    5 ∈ P ∨ 7 ∈ P ∨ 11 ∈ P := by
  classical
  by_contra! h
  let B := fun p : ℕ => if p = 3 ∨ p = 7 then (1 : ℚ) else ((p : ℚ)+1)/(p-1)
  have hb {p : ℕ} (hp : p ∈ P) : B p = ((p : ℚ)+1)/(p-1) := by
    have hne : ¬ (p = 3 ∨ p = 7) := by rintro (rfl|rfl); exact h3 hp; exact h.2.1 hp
    simp [B,hne]
  obtain ⟨L, hL, hleaf, htop⟩ := master_gen hP (prime_dvd_prime_pow Nat.prime_three)
    (by decide) E B (fun p hp => by rw [hb hp]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩)
    (fun p hp c hc _ _ hne => False.elim (hne (hb hc)))
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hT : T ⊆ P := (Finset.filter_subset _ _).trans hL
  have hw : ∑ q ∈ T, (q+1).factorization 3 ≤ 7 := by
    have hr := budget_kernel3 hP h3 E hT
    have hne : ∏ q ∈ T, (q+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (mul_ne_zero (by positivity) hne),
      Nat.factorization_mul (by positivity) hne, Finsupp.add_apply,
      Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply] at hr
    by_contra! hlarge
    apply hr
    change 7 + 1 ≤ (2 ^ m + 1).factorization 3 + ∑ i ∈ T, (i+1).factorization 3
    omega
  have hwt : ∏ q ∈ T, B q ≤ (12/11 : ℚ)^7 := by
    calc
      _ ≤ ∏ q ∈ T, (12/11 : ℚ)^((q+1).factorization 3) := by
        apply Finset.prod_le_prod
        · intro q hq
          rw [hb (hT hq)]
          have htwo : (2 : ℚ) ≤ q := by exact_mod_cast (hP q (hT hq)).1.two_le
          exact div_nonneg (by positivity) (by linarith)
        · intro q hq
          have hd := (Finset.mem_filter.mp hq).2
          have hqP := hT hq
          rw [hb hqP]
          by_cases h17 : q = 17
          · subst q
            have h2 := two_le_fact3 (x := 18) (by decide) (by decide)
            exact le_trans (by norm_num : ((17:ℚ)+1)/(17-1) ≤ (12/11)^2)
              (pow_le_pow_right₀ (by norm_num) h2)
          · have hl : 23 ≤ q := by
              by_contra! small
              have hp := (hP q hqP).1
              have h2 := (hP q hqP).2
              have h5 : q ≠ 5 := fun e => h.1 (e ▸ hqP)
              have h11 : q ≠ 11 := fun e => h.2.2 (e ▸ hqP)
              interval_cases q <;> norm_num at *
            exact (B_anti (by decide) hl).trans ((by norm_num : ((23:ℚ)+1)/(23-1) ≤ (12/11)^1).trans
              (pow_le_pow_right₀ (by norm_num) (one_le_fact3 (by omega) hd)))
      _ = _ ^ (∑ q ∈ T, (q+1).factorization 3) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hw
  have hmemb {q} (hq : q ∈ M) := hL (Finset.mem_filter.mp hq).1
  have hmer := mersenne_bound B M (fun q hq => (hP q (hmemb hq)).1)
    (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hd => by
      have he := hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 hd
      have := Finset.mem_singleton.mp he
      subst c
      exact (Finset.mem_filter.mp hq).2 hd))
    (fun q hq => by
      rw [hb (hmemb hq)]
      have htwo : (2 : ℚ) ≤ q := by exact_mod_cast (hP q (hmemb hq)).1.two_le
      exact ⟨div_pos (by positivity) (by linarith),le_rfl⟩)
    (by norm_num [B])
  norm_num [B] at hmer
  have hs := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1) B
  change (∏ q ∈ T, B q)*(∏ q ∈ M, B q) = _ at hs
  rw [← hs] at htop
  have h2m : (1024 : ℚ) ≤ 2^m := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
  have hbase : 1+1/(2:ℚ)^m ≤ 1+1/1024 := by gcongr
  have hpos : ∀ q ∈ L, 0 ≤ B q := by
    intro q hq
    rw [hb (hL hq)]
    have htwo : (2 : ℚ) ≤ q := by exact_mod_cast (hP q (hL hq)).1.two_le
    exact div_nonneg (by positivity) (by linarith)
  have htm := mul_le_mul hwt hmer (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1)) (by positivity)
  have ha := mul_le_mul (mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ ((1+3^7:ℕ):ℚ) / (3^7:ℕ)))
    htm (mul_nonneg (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1))
      (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1))) (by positivity)
  have habs := htop.trans ha
  norm_num at habs

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n → padicValNat 2 n % 2 = 0 → padicValNat 2 n % 16 ≠ 0 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ (({262, 268, 274, 278, 284, 296, 298, 302, 314, 316, 326, 328, 334, 344, 346, 358, 362, 376, 382,
      386, 388, 394, 398, 412, 422, 428, 436, 446, 452, 454, 458, 466, 478, 482, 502, 508, 514,
      526, 536, 538, 542, 548, 554, 562, 568, 586, 604, 614, 622, 626} : Finset ℕ) ∪
      ({628, 632, 634, 652, 662, 674, 694, 698, 712, 718, 724, 758, 766, 776, 778, 788, 794, 802, 818,
      824, 838, 842, 856, 862, 866, 878, 892, 898, 904, 908, 914, 922, 932, 934, 958, 974, 982,
      998, 1006, 1018, 1042, 1046, 1048, 1076, 1082, 1084, 1126, 1138, 1142, 1154} : Finset ℕ) ∪
      ({1172, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1304, 1318, 1324, 1346, 1382, 1384, 1388,
      1396, 1418, 1432, 1438, 1454, 1466, 1468, 1478, 1492, 1502, 1522, 1528, 1544, 1546, 1574,
      1604, 1618, 1622, 1636, 1646, 1654, 1678, 1688, 1698, 1706, 1718, 1726, 1754, 1756, 1762,
      1766, 1784, 1796, 1816} : Finset ℕ) ∪
      ({1822, 1832, 1838, 1844, 1858, 1864, 1868, 1874, 1882, 1894, 1912, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2056, 2062, 2066, 2098, 2102, 2104, 2126, 2138, 2168, 2174, 2182, 2186, 2188,
      2194, 2206, 2216, 2218, 2234, 2238, 2246, 2284, 2302, 2306, 2308, 2326, 2342, 2348, 2362,
      2372, 2374, 2396, 2402} : Finset ℕ) ∪
      ({2428, 2434, 2446, 2458, 2462, 2468, 2474, 2498, 2518, 2524, 2536, 2554, 2564, 2566, 2572, 2578,
      2594, 2602, 2606, 2612, 2614, 2636, 2638, 2644, 2648, 2654, 2692, 2722, 2734, 2762, 2764,
      2778, 2798, 2818, 2824, 2846, 2854, 2858, 2878, 2902, 2906, 2908, 2932, 2942, 2962, 2966,
      2972, 2974, 2978} : Finset ℕ)),
      padicValNat 2 n % (2 * d) ≠ d) →
    ¬5 ∣ n → ¬7 ∣ n → 11 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n → padicValNat 2 n % 2 = 0 → padicValNat 2 n % 16 ≠ 0 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ (({262, 268, 274, 278, 284, 296, 298, 302, 314, 316, 326, 328, 334, 344, 346, 358, 362, 376, 382,
      386, 388, 394, 398, 412, 422, 428, 436, 446, 452, 454, 458, 466, 478, 482, 502, 508, 514,
      526, 536, 538, 542, 548, 554, 562, 568, 586, 604, 614, 622, 626} : Finset ℕ) ∪
      ({628, 632, 634, 652, 662, 674, 694, 698, 712, 718, 724, 758, 766, 776, 778, 788, 794, 802, 818,
      824, 838, 842, 856, 862, 866, 878, 892, 898, 904, 908, 914, 922, 932, 934, 958, 974, 982,
      998, 1006, 1018, 1042, 1046, 1048, 1076, 1082, 1084, 1126, 1138, 1142, 1154} : Finset ℕ) ∪
      ({1172, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1304, 1318, 1324, 1346, 1382, 1384, 1388,
      1396, 1418, 1432, 1438, 1454, 1466, 1468, 1478, 1492, 1502, 1522, 1528, 1544, 1546, 1574,
      1604, 1618, 1622, 1636, 1646, 1654, 1678, 1688, 1698, 1706, 1718, 1726, 1754, 1756, 1762,
      1766, 1784, 1796, 1816} : Finset ℕ) ∪
      ({1822, 1832, 1838, 1844, 1858, 1864, 1868, 1874, 1882, 1894, 1912, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2056, 2062, 2066, 2098, 2102, 2104, 2126, 2138, 2168, 2174, 2182, 2186, 2188,
      2194, 2206, 2216, 2218, 2234, 2238, 2246, 2284, 2302, 2306, 2308, 2326, 2342, 2348, 2362,
      2372, 2374, 2396, 2402} : Finset ℕ) ∪
      ({2428, 2434, 2446, 2458, 2462, 2468, 2474, 2498, 2518, 2524, 2536, 2554, 2564, 2566, 2572, 2578,
      2594, 2602, 2606, 2612, 2614, 2636, 2638, 2644, 2648, 2654, 2692, 2722, 2734, 2762, 2764,
      2778, 2798, 2818, 2824, 2846, 2854, 2858, 2878, 2902, 2906, 2908, 2932, 2942, 2962, 2966,
      2972, 2974, 2978} : Finset ℕ)),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n → padicValNat 2 n % 2 = 0 → padicValNat 2 n % 16 ≠ 0 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ (({262, 268, 274, 278, 284, 296, 298, 302, 314, 316, 326, 328, 334, 344, 346, 358, 362, 376, 382,
      386, 388, 394, 398, 412, 422, 428, 436, 446, 452, 454, 458, 466, 478, 482, 502, 508, 514,
      526, 536, 538, 542, 548, 554, 562, 568, 586, 604, 614, 622, 626} : Finset ℕ) ∪
      ({628, 632, 634, 652, 662, 674, 694, 698, 712, 718, 724, 758, 766, 776, 778, 788, 794, 802, 818,
      824, 838, 842, 856, 862, 866, 878, 892, 898, 904, 908, 914, 922, 932, 934, 958, 974, 982,
      998, 1006, 1018, 1042, 1046, 1048, 1076, 1082, 1084, 1126, 1138, 1142, 1154} : Finset ℕ) ∪
      ({1172, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1304, 1318, 1324, 1346, 1382, 1384, 1388,
      1396, 1418, 1432, 1438, 1454, 1466, 1468, 1478, 1492, 1502, 1522, 1528, 1544, 1546, 1574,
      1604, 1618, 1622, 1636, 1646, 1654, 1678, 1688, 1698, 1706, 1718, 1726, 1754, 1756, 1762,
      1766, 1784, 1796, 1816} : Finset ℕ) ∪
      ({1822, 1832, 1838, 1844, 1858, 1864, 1868, 1874, 1882, 1894, 1912, 1934, 1942, 1982, 1994, 2018,
      2026, 2038, 2056, 2062, 2066, 2098, 2102, 2104, 2126, 2138, 2168, 2174, 2182, 2186, 2188,
      2194, 2206, 2216, 2218, 2234, 2238, 2246, 2284, 2302, 2306, 2308, 2326, 2342, 2348, 2362,
      2372, 2374, 2396, 2402} : Finset ℕ) ∪
      ({2428, 2434, 2446, 2458, 2462, 2468, 2474, 2498, 2518, 2524, 2536, 2554, 2564, 2566, 2572, 2578,
      2594, 2602, 2606, 2612, 2614, 2636, 2638, 2644, 2648, 2654, 2692, 2722, 2734, 2762, 2764,
      2778, 2798, 2818, 2824, 2846, 2854, 2858, 2878, 2902, 2906, 2908, 2932, 2942, 2962, 2966,
      2972, 2974, 2978} : Finset ℕ)),
      padicValNat 2 n % (2 * d) ≠ d) →
    ¬5 ∣ n → 7 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A,x⟩ ⟨B,y⟩ ⟨C,z⟩
  refine ⟨max A (max B C), ?_⟩
  intro n h iff3 he hm heven hmod sieve wide
  by_cases h5 : 5 ∣ n
  · exact (y n h iff3 he hm heven hmod sieve wide h5).trans ((le_max_left B C).trans (le_max_right _ _))
  by_cases h7 : 7 ∣ n
  · exact (z n h iff3 he hm heven hmod sieve wide h5 h7).trans ((le_max_right B C).trans (le_max_right _ _))
  have hn0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬2 ≤ n.factorization r := fun hh =>
      hr3 ((iff3 r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hp,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  rcases small_support hp (by simp) (by omega) E with hc|hc|hc
  all_goals have hd := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hc).1)
  · contradiction
  · contradiction
  · exact (x n h iff3 he hm heven hmod sieve wide h5 h7 hd).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2
