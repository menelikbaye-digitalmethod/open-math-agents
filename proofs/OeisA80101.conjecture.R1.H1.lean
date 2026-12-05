import OMAReductions.R_OeisA80101_conjecture_R1
import Mathlib

/-!
Proper prime powers strictly between consecutive primes, for the first `100000` gaps.

A Chebyshev-type bound from the central binomial coefficient gives more than `100000` primes
below `2 ^ 22 + 1`, so every gap in question lies below `2 ^ 22`. The increasing list `W` holds
all proper prime powers up to `2 ^ 22`, and the `i`-th entry of `S` is a prime strictly between
the `i`-th and the `(i + 2)`-th entry of `W`. Three prime powers inside one prime gap would have
such a prime between them. All finite checks are linear walks evaluated by the kernel.
-/

namespace PfA80101

/-- The primes up to `2048`. -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039]

/-- All `p ^ k` with `p` prime, `2 ≤ k` and `p ^ k ≤ 2 ^ 22`, in increasing order. -/
def W : List ℕ := [4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 289, 343, 361, 512, 529, 625, 729, 841, 961, 1024, 1331, 1369, 1681, 1849, 2048, 2187, 2197, 2209, 2401, 2809, 3125, 3481, 3721, 4096, 4489, 4913, 5041, 5329, 6241, 6561, 6859, 6889, 7921, 8192, 9409, 10201, 10609, 11449, 11881, 12167, 12769, 14641, 15625, 16129, 16384, 16807, 17161, 18769, 19321, 19683, 22201, 22801, 24389, 24649, 26569, 27889, 28561, 29791, 29929, 32041, 32761, 32768, 36481, 37249, 38809, 39601, 44521, 49729, 50653, 51529, 52441, 54289, 57121, 58081, 59049, 63001, 65536, 66049, 68921, 69169, 72361, 73441, 76729, 78125, 78961, 79507, 80089, 83521, 85849, 94249, 96721, 97969, 100489, 103823, 109561, 113569, 117649, 120409, 121801, 124609, 128881, 130321, 131072, 134689, 139129, 143641, 146689, 148877, 151321, 157609, 160801, 161051, 167281, 175561, 177147, 177241, 185761, 187489, 192721, 196249, 201601, 205379, 208849, 212521, 214369, 218089, 226981, 229441, 237169, 241081, 249001, 253009, 259081, 262144, 271441, 273529, 279841, 292681, 299209, 300763, 310249, 316969, 323761, 326041, 332929, 344569, 351649, 357911, 358801, 361201, 368449, 371293, 375769, 380689, 383161, 389017, 390625, 398161, 410881, 413449, 418609, 426409, 434281, 436921, 452929, 458329, 466489, 477481, 491401, 493039, 502681, 516961, 524288, 528529, 531441, 537289, 546121, 552049, 564001, 571787, 573049, 579121, 591361, 597529, 619369, 635209, 654481, 657721, 674041, 677329, 683929, 687241, 703921, 704969, 707281, 727609, 734449, 737881, 744769, 769129, 776161, 779689, 786769, 822649, 823543, 829921, 844561, 863041, 877969, 885481, 896809, 908209, 912673, 923521, 935089, 942841, 954529, 966289, 982081, 994009, 1018081, 1026169, 1030301, 1038361, 1042441, 1048576, 1062961, 1067089, 1079521, 1092727, 1100401, 1104601, 1125721, 1129969, 1142761, 1181569, 1190281, 1194649, 1203409, 1216609, 1225043, 1229881, 1247689, 1261129, 1274641, 1295029, 1324801, 1329409, 1352569, 1371241, 1394761, 1408969, 1419857, 1423249, 1442401, 1442897, 1471369, 1481089, 1495729, 1510441, 1515361, 1530169, 1560001, 1585081, 1594323, 1630729, 1635841, 1646089, 1661521, 1666681, 1682209, 1692601, 1697809, 1708249, 1739761, 1745041, 1760929, 1771561, 1852321, 1868689, 1874161, 1885129, 1907161, 1953125, 1957201, 1985281, 2024929, 2036329, 2042041, 2048383, 2053489, 2070721, 2093809, 2097152, 2105401, 2111209, 2128681, 2163841, 2193361, 2199289, 2211169, 2217121, 2229049, 2247001, 2248091, 2283121, 2319529, 2343961, 2380849, 2399401, 2411809, 2430481, 2455489, 2468041, 2476099, 2493241, 2505889, 2550409, 2563201, 2571353, 2582449, 2588881, 2601769, 2621161, 2627641, 2647129, 2679769, 2685619, 2745649, 2765569, 2778889, 2785561, 2825761, 2866249, 2879809, 2886601, 2920681, 2961841, 2968729, 3003289, 3031081, 3052009, 3073009, 3094081, 3157729, 3179089, 3193369, 3200521, 3243601, 3279721, 3307949, 3323329, 3352561, 3411409, 3418801, 3442951, 3463321, 3485689, 3500641, 3508129, 3523129, 3530641, 3568321, 3613801, 3636649, 3659569, 3728761, 3736489, 3798601, 3806401, 3869893, 3892729, 3916441, 3948169, 3972049, 3988009, 3996001, 4012009, 4044121, 4068289, 4108729, 4116841, 4157521, 4194304]

/-- Separating primes: entry `i` lies strictly between entries `i` and `i + 2` of `W`. -/
def S : List ℕ := [5, 11, 11, 17, 29, 29, 37, 53, 67, 83, 127, 127, 131, 173, 251, 257, 293, 347, 367, 521, 541, 631, 733, 853, 967, 1031, 1361, 1373, 1693, 1861, 2053, 2203, 2203, 2213, 2411, 2819, 3137, 3491, 3727, 4099, 4493, 4919, 5051, 5333, 6247, 6563, 6863, 6899, 7927, 8209, 9413, 10211, 10613, 11467, 11887, 12197, 12781, 14653, 15629, 16139, 16411, 16811, 17167, 18773, 19333, 19687, 22229, 22807, 24391, 24659, 26573, 27893, 28571, 29803, 29947, 32051, 32771, 32771, 36493, 37253, 38821, 39607, 44531, 49739, 50671, 51539, 52453, 54293, 57131, 58099, 59051, 63029, 65537, 66067, 68927, 69191, 72367, 73453, 76733, 78137, 78977, 79531, 80107, 83537, 85853, 94253, 96731, 97973, 100493, 103837, 109567, 113591, 117659, 120413, 121843, 124633, 128903, 130337, 131101, 134699, 139133, 143651, 146701, 148891, 151337, 157627, 160807, 161053, 167309, 175573, 177167, 177257, 185767, 187507, 192737, 196271, 201611, 205391, 208877, 212557, 214373, 218107, 226991, 229459, 237173, 241093, 249017, 253013, 259099, 262147, 271451, 273551, 279847, 292693, 299213, 300779, 310273, 316991, 323767, 326057, 332933, 344587, 351653, 357913, 358811, 361211, 368453, 371299, 375773, 380707, 383171, 389023, 390647, 398171, 410899, 413461, 418631, 426421, 434293, 436957, 452953, 458333, 466517, 477497, 491417, 493043, 502687, 516973, 524309, 528559, 531457, 537307, 546137, 552053, 564013, 571789, 573101, 579133, 591377, 597539, 619373, 635249, 654491, 657743, 674057, 677333, 683933, 687277, 703943, 704983, 707293, 727613, 734471, 737887, 744791, 769147, 776173, 779693, 786803, 822667, 823547, 829949, 844601, 863047, 877997, 885487, 896837, 908213, 912727, 923539, 935093, 942847, 954539, 966293, 982087, 994013, 1018091, 1026197, 1030307, 1038383, 1042451, 1048583, 1062977, 1067137, 1079527, 1092731, 1100419, 1104613, 1125739, 1129991, 1142773, 1181573, 1190291, 1194659, 1203421, 1216619, 1225061, 1229897, 1247693, 1261133, 1274671, 1295033, 1324819, 1329437, 1352597, 1371259, 1394777, 1408987, 1419877, 1423259, 1442411, 1442899, 1471397, 1481099, 1495751, 1510469, 1515377, 1530173, 1560007, 1585093, 1594331, 1630763, 1635863, 1646101, 1661549, 1666711, 1682237, 1692629, 1697827, 1708283, 1739767, 1745057, 1760947, 1771607, 1852327, 1868693, 1874177, 1885151, 1907189, 1953151, 1957243, 1985287, 2024933, 2036339, 2042059, 2048413, 2053507, 2070737, 2093813, 2097169, 2105407, 2111231, 2128697, 2163851, 2193371, 2199299, 2211179, 2217143, 2229083, 2247019, 2248117, 2283137, 2319533, 2343967, 2380853, 2399407, 2411821, 2430487, 2455499, 2468047, 2476121, 2493259, 2505901, 2550437, 2563207, 2571409, 2582491, 2588893, 2601773, 2621167, 2627657, 2647133, 2679773, 2685629, 2745661, 2765579, 2778901, 2785577, 2825773, 2866261, 2879819, 2886607, 2920691, 2961851, 2968733, 3003307, 3031103, 3052033, 3073013, 3094099, 3157751, 3179107, 3193381, 3200543, 3243613, 3279737, 3307973, 3323399, 3352571, 3411433, 3418829, 3442963, 3463333, 3485701, 3500671, 3508139, 3523141, 3530647, 3568337, 3613807, 3636667, 3659587, 3728779, 3736501, 3798629, 3806423, 3869917, 3892741, 3916453, 3948173, 3972071, 3988021, 3996007, 4012013, 4044179, 4068301, 4108757, 4116857]

def small : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

def asc : List ℕ → Bool
  | a :: b :: r => decide (a < b) && asc (b :: r)
  | _ => true

def chk : List ℕ → List ℕ → Bool
  | a :: _ :: c :: _, [] => decide (a < 0) && decide (0 < c)
  | a :: b :: c :: r, s :: t => decide (a < s) && decide (s < c) && chk (b :: c :: r) t
  | _, _ => true

def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

theorem prime_of_gcd (q m : ℕ) (h2 : 2 ≤ q) (hlt : q < (m + 1) ^ 2)
    (hg : Nat.gcd q (fact m) = 1) : q.Prime := by
  by_contra hnp
  have hd : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have hle : q.minFac ≤ m := by
    by_contra hgt
    have : (m + 1) ^ 2 ≤ q.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have h1 : q.minFac ∣ fact m := by
    rw [fact_eq]
    exact (Nat.Prime.dvd_factorial hd).mpr hle
  have h3 : q.minFac ∣ Nat.gcd q (fact m) := Nat.dvd_gcd (Nat.minFac_dvd q) h1
  rw [hg] at h3
  exact hd.one_lt.ne' (Nat.dvd_one.mp h3)

set_option maxRecDepth 100000 in
theorem S_check : S.all (fun q => decide (2 ≤ q) && decide (q < 4198401) &&
    (decide (2048 < q) || (decide (45 < q) && decide (q < 2116) && Nat.gcd q (fact 45) == 1) ||
      (decide (6 < q) && decide (q < 49) && Nat.gcd q (fact 6) == 1) ||
      q == 2 || q == 3 || q == 5)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem S_big : Nat.gcd ((S.filter (fun q => decide (2048 < q))).prod) (fact 2048) = 1 := by
  decide +kernel

theorem S_prime (q : ℕ) (hq : q ∈ S) : q.Prime := by
  have h := List.all_eq_true.mp S_check q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h2, hlt⟩, h⟩ := h
  rcases h with ((((hbig | ⟨⟨_, h1⟩, h3⟩) | ⟨⟨_, h1⟩, h3⟩) | rfl) | rfl) | rfl
  · apply prime_of_gcd q 2048 h2 (by omega)
    have hdvd : q ∣ (S.filter (fun q => decide (2048 < q))).prod :=
      List.dvd_prod (List.mem_filter.mpr ⟨hq, by simpa using hbig⟩)
    exact Nat.Coprime.coprime_dvd_left hdvd S_big
  · exact prime_of_gcd q 45 h2 (by omega) h3
  · exact prime_of_gcd q 6 h2 (by omega) h3
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact Nat.prime_five

set_option maxRecDepth 100000 in
theorem PL_check : (List.range 2049).filter
    (fun p => decide (2 ≤ p) && small.all (fun d => p == d || p % d != 0)) = PL := by
  decide +kernel

theorem small_two : ∀ d ∈ small, 2 ≤ d := by
  decide

theorem mem_PL (p : ℕ) (hp : p.Prime) (hlt : p < 2049) : p ∈ PL := by
  rw [← PL_check, List.mem_filter]
  refine ⟨List.mem_range.mpr hlt, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  by_cases hmod : p % d = 0
  · left
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have h2 : 2 ≤ d := small_two d hd
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · omega
    · exact h.symm
  · right
    exact hmod

/-- The `k`-th powers of the listed primes that are at most `2 ^ 22`. -/
def pk (k : ℕ) : List ℕ := (PL.map (· ^ k)).filter (fun w => decide (w ≤ 4194304))

set_option maxRecDepth 100000 in
theorem W_check : (List.range' 2 21).all (fun k => (pk k).isSublist W) = true := by
  decide +kernel

theorem W_mem (p k : ℕ) (hp : p ∈ PL) (hk2 : 2 ≤ k) (hk : k < 23) (hle : p ^ k ≤ 4194304) :
    p ^ k ∈ W := by
  have h := List.all_eq_true.mp W_check k (List.mem_range'_1.mpr ⟨hk2, by omega⟩)
  have hsub := List.isSublist_iff_sublist.mp h
  apply hsub.subset
  unfold pk
  rw [List.mem_filter]
  exact ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, by simpa using hle⟩

set_option maxRecDepth 100000 in
theorem W_asc : asc W = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem W_chk : chk W S = true := by
  decide +kernel

theorem asc_tail (a : ℕ) (l : List ℕ) (h : asc (a :: l) = true) : asc l = true := by
  cases l with
  | nil => rfl
  | cons b r =>
    simp only [asc, Bool.and_eq_true] at h
    exact h.2

theorem asc_head (l : List ℕ) : ∀ a : ℕ, asc (a :: l) = true → ∀ y ∈ l, a < y := by
  induction l with
  | nil => intro a _ y hy; simp at hy
  | cons b r ih =>
    intro a h y hy
    simp only [asc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact lt_trans h.1 (ih b h.2 y hy)

theorem chk_tail (a : ℕ) (l T : List ℕ) (h : chk (a :: l) T = true) : chk l T.tail = true := by
  match l, T, h with
  | [], _, _ => simp [chk]
  | [b], _, _ => simp [chk]
  | b :: c :: r, [], h => simp [chk] at h
  | b :: c :: r, s :: t, h =>
    simp only [chk, Bool.and_eq_true] at h
    exact h.2

theorem sep (l : List ℕ) : ∀ T : List ℕ, asc l = true → chk l T = true →
    ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, x < y → y < z → ∃ s ∈ T, x < s ∧ s < z := by
  induction l with
  | nil => intro T _ _ x hx; simp at hx
  | cons a l ih =>
    intro T hasc hchk x hx y hy z hz hxy hyz
    have hhead := asc_head l a hasc
    have htail := asc_tail a l hasc
    by_cases hxa : x = a
    · subst hxa
      have hy' : y ∈ l := by
        rcases List.mem_cons.mp hy with h | h
        · omega
        · exact h
      have hz' : z ∈ l := by
        rcases List.mem_cons.mp hz with h | h
        · omega
        · exact h
      match l, T, hchk, hy', hz', htail with
      | [], _, _, hy', _, _ => simp at hy'
      | b :: l2, T, hchk, hy', hz', htail =>
        have hb := asc_head l2 b htail
        have hby : b ≤ y := by
          rcases List.mem_cons.mp hy' with h | h
          · omega
          · exact (hb y h).le
        have hz2 : z ∈ l2 := by
          rcases List.mem_cons.mp hz' with h | h
          · omega
          · exact h
        match l2, T, hchk, hz2, htail with
        | [], _, _, hz2, _ => simp at hz2
        | c :: r, [], hchk, _, _ => simp [chk] at hchk
        | c :: r, s :: t, hchk, hz2, htail =>
          have hc := asc_head r c (asc_tail b _ htail)
          have hcz : c ≤ z := by
            rcases List.mem_cons.mp hz2 with h | h
            · omega
            · exact (hc z h).le
          simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hchk
          exact ⟨s, List.mem_cons_self, hchk.1.1, by omega⟩
    · have hx' : x ∈ l := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h hxa
        · exact h
      have hax := hhead x hx'
      have hy' : y ∈ l := by
        rcases List.mem_cons.mp hy with h | h
        · omega
        · exact h
      have hz' : z ∈ l := by
        rcases List.mem_cons.mp hz with h | h
        · omega
        · exact h
      obtain ⟨s, hs, h1, h2⟩ := ih T.tail htail (chk_tail a l T hchk) x hx' y hy' z hz' hxy hyz
      exact ⟨s, List.mem_of_mem_tail hs, h1, h2⟩

theorem central_le (n : ℕ) (hn : 0 < n) :
    Nat.centralBinom n ≤ (2 * n) ^ Nat.count Nat.Prime (2 * n + 1) := by
  rw [Nat.count_eq_card_filter_range]
  conv_lhs => rw [← Nat.prod_pow_factorization_centralBinom n]
  rw [← Finset.prod_filter_of_ne (p := Nat.Prime)]
  · refine le_trans (Finset.prod_le_prod' (g := fun _ => 2 * n) ?_) ?_
    · intro p _
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.pow_factorization_choose_le (by omega)
    · rw [Finset.prod_const]
  · intro p _ hne
    by_contra hp
    exact hne (by rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero])

theorem count_lower (m : ℕ) (hm : 2 ≤ m) :
    2 ^ (m + 1) < m + (m + 1) * Nat.count Nat.Prime (2 * 2 ^ m + 1) := by
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have h1 := Nat.four_pow_lt_mul_centralBinom (2 ^ m) h4
  have h2 := central_le (2 ^ m) (by omega)
  have h3 : (2 : ℕ) ^ (2 ^ (m + 1)) <
      2 ^ (m + (m + 1) * Nat.count Nat.Prime (2 * 2 ^ m + 1)) := by
    calc (2 : ℕ) ^ (2 ^ (m + 1)) = 4 ^ (2 ^ m) := by
          rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_succ']
      _ < 2 ^ m * Nat.centralBinom (2 ^ m) := h1
      _ ≤ 2 ^ m * (2 * 2 ^ m) ^ Nat.count Nat.Prime (2 * 2 ^ m + 1) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (m + (m + 1) * Nat.count Nat.Prime (2 * 2 ^ m + 1)) := by
          rw [← pow_succ', ← pow_mul, ← pow_add]
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h3

/-- More than `100000` primes lie below `2 ^ 22 + 1`. -/
theorem many_primes : 100000 < Nat.count Nat.Prime (4194304 + 1) := by
  have h := count_lower 21 (by omega)
  have e : 2 * 2 ^ 21 + 1 = 4194304 + 1 := by norm_num
  rw [e] at h
  have e2 : (2 : ℕ) ^ (21 + 1) = 4194304 := by norm_num
  rw [e2] at h
  omega

/-- No prime lies strictly between consecutive primes. -/
theorem no_prime_between (n q : ℕ) (hn : n ≠ 0) (hq : q.Prime)
    (h1 : Nat.nth Nat.Prime (n - 1) < q) (h2 : q < Nat.nth Nat.Prime n) : False := by
  rw [← Nat.nth_count hq] at h1 h2
  have a := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp h1
  have b := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp h2
  omega

theorem mem_W (n w : ℕ) (hn : n ≠ 0) (hle : n ≤ 100000) (hw : IsPrimePow w)
    (h1 : Nat.nth Nat.Prime (n - 1) < w) (h2 : w < Nat.nth Nat.Prime n) : w ∈ W := by
  have hb : Nat.nth Nat.Prime n < 4194304 + 1 :=
    Nat.nth_lt_of_lt_count (lt_of_le_of_lt hle many_primes)
  have hwb : w ≤ 4194304 := by omega
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff w).mp hw
  have hk2 : 2 ≤ k := by
    by_contra hk1
    have : k = 1 := by omega
    subst this
    rw [pow_one] at h1 h2
    exact no_prime_between n p hn hp h1 h2
  have hp2 : p < 2049 := by
    by_contra hge
    have : 2049 ^ 2 ≤ p ^ k :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hp.pos hk2)
    norm_num at this
    omega
  have hk23 : k < 23 := by
    by_contra hge
    have : 2 ^ 23 ≤ p ^ k :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : 23 ≤ k))
        (Nat.pow_le_pow_left hp.two_le k)
    norm_num at this
    omega
  exact W_mem p k (mem_PL p hp hp2) hk2 hk23 hwb

theorem key (n x y z : ℕ) (hn : n ≠ 0) (hle : n ≤ 100000)
    (hx : (Nat.nth Nat.Prime (n - 1) < x ∧ x < Nat.nth Nat.Prime n) ∧ IsPrimePow x)
    (hy : (Nat.nth Nat.Prime (n - 1) < y ∧ y < Nat.nth Nat.Prime n) ∧ IsPrimePow y)
    (hz : (Nat.nth Nat.Prime (n - 1) < z ∧ z < Nat.nth Nat.Prime n) ∧ IsPrimePow z)
    (hxy : x < y) (hyz : y < z) : False := by
  obtain ⟨s, hs, h1, h2⟩ := sep W S W_asc W_chk
    x (mem_W n x hn hle hx.2 hx.1.1 hx.1.2) y (mem_W n y hn hle hy.2 hy.1.1 hy.1.2)
    z (mem_W n z hn hle hz.2 hz.1.1 hz.1.2) hxy hyz
  exact no_prime_between n s hn (S_prime s hs) (by omega) (by omega)

end PfA80101

open PfA80101 in
theorem OMA.solution : OMA.R_OeisA80101_conjecture_R1.H1 := by
  intro n hle
  unfold OeisA80101.a
  split_ifs with hn
  · omega
  · by_contra hcon
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (not_le.mp hcon)
    simp only [Finset.mem_filter, Finset.mem_Ioo] at ha hb hc
    rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
      rcases Nat.lt_or_gt_of_ne hbc with h3 | h3
    · exact key n a b c hn hle ha hb hc h1 h3
    · exact key n a c b hn hle ha hc hb h2 h3
    · omega
    · exact key n c a b hn hle hc ha hb h2 h1
    · exact key n b a c hn hle hb ha hc h1 h2
    · omega
    · exact key n b c a hn hle hb hc ha h3 h2
    · exact key n c b a hn hle hc hb ha h3 h1
