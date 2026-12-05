import OMAReductions.R_OeisA92243_conjecture4_R1

/-! Prime-gap score states and the odd scan are adapted from the merged
OeisA92243.conjecture1 certificate and PR 111078. This step certifies a
positive score above 860000, using an independent sieve through sixteen million. The bit-window sieve follows the merged Firoozbakht lower-bound proof. -/

open OeisA92243

namespace OMA.PrimeGap

structure State where
  index : ℕ
  last : ℕ
  gap : ℕ
  up : ℕ
  down : ℕ
  deriving DecidableEq

def next (s : State) (p : ℕ) : State :=
  let gap := p - s.last
  ⟨s.index + 1, p, gap, s.up + (if s.gap < gap then 1 else 0), s.down + (if gap < s.gap then 1 else 0)⟩

def Valid (b : ℕ) (s : State) : Prop :=
  2 ≤ s.index ∧ Nat.count Nat.Prime b = s.index + 1 ∧
  Nat.nth Nat.Prime s.index = s.last ∧ OeisA92243.primeGap s.index = s.gap ∧ a s.index = (s.up : ℤ) - s.down

lemma score_succ {i : ℕ} (hi : 2 ≤ i) :
    a (i + 1) = a i + ((OeisA92243.primeGap (i + 1) : ℤ) - OeisA92243.primeGap i).sign := by
  simp only [a, if_neg (show ¬ i + 1 ≤ 1 by omega), if_neg (show ¬ i ≤ 1 by omega)]
  exact Finset.sum_Icc_succ_top (by omega : 2 ≤ i + 1) _

lemma valid_next {b : ℕ} {s : State} (hs : Valid b s) (hp : b.Prime) :
    Valid (b+1) (next s b) := by
  obtain ⟨hi, hc, hl, hg, ha⟩ := hs
  have hn : Nat.nth Nat.Prime (s.index + 1) = b := hc ▸ Nat.nth_count hp
  have hgap : OeisA92243.primeGap (s.index+1) = b - s.last := by simp [OeisA92243.primeGap, hn, hl]
  exact ⟨by dsimp [next]; omega, by simp [next, Nat.count_succ, hc, hp],
    hn, hgap, by
      simp only [next]
      rw [score_succ hi,hgap,hg,ha]
      rcases lt_trichotomy (b-s.last) s.gap with h|h|h
      · simp [h,not_lt_of_ge h.le,Int.sign_eq_neg_one_of_neg (show ((b-s.last : ℕ) : ℤ) - s.gap < 0 by omega)]
        <;> omega
      · simp [next,h]
      · simp [h,not_lt_of_ge h.le,Int.sign_eq_one_of_pos (show 0 < ((b-s.last : ℕ) : ℤ) - s.gap by omega)]
        <;> omega⟩

lemma valid_skip {b : ℕ} {s : State} (hs : Valid b s) (hp : ¬ b.Prime) :
    Valid (b+1) s :=
  ⟨hs.1, by simpa only [Nat.count_succ, if_neg hp, add_zero] using hs.2.1,
    hs.2.2⟩


/-
  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.
-/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/- A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

def smallSieve : ℕ := sieveW 0 4000 (List.range' 2 63)

theorem testBit_smallSieve {i : ℕ} (hi : i < 4000) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 63, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 4000 → p ∈ List.range' 2 63 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 63, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 4000) _ hall h2, zero_add]


def ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989]

theorem ds_eq : ds = (List.range 4000).filter (fun p => smallSieve.testBit p) := by
  decide +kernel

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 4000 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `4000 ^ 2`. -/
def NMax : ℕ := 4000 * 4000

theorem testBit_sieveW_ds {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < NMax) _ hall h2]


lemma initial : Valid 6 ⟨2,5,2,1,0⟩ := by
  refine ⟨by decide, by norm_num [Nat.count_succ, Nat.count_zero], Nat.nth_prime_two_eq_five, ?_, by simpa using OeisA92243.a_2⟩
  simp [OeisA92243.primeGap, Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]

structure Params where
  first : ℕ
  second : ℕ
  tail : State
  deriving DecidableEq

def offsets (width x : ℕ) : List ℕ := (List.range width).filter (fun i => x.testBit i)

def compile : List ℕ → Params
  | [] => ⟨0,0,⟨0,0,0,0,0⟩⟩
  | [p] => ⟨p,0,⟨1,p,0,0,0⟩⟩
  | p::q::rs => ⟨p,q,rs.foldl next ⟨2,q,q-p,0,0⟩⟩

def shift (i base inc dec : ℕ) (s : State) : State :=
  ⟨i+s.index,base+s.last,s.gap,inc+s.up,dec+s.down⟩

lemma shift_next (i b u d : ℕ) (s : State) (p : ℕ) :
    next (shift i b u d s) (b+p) = shift i b u d (next s p) := by
  simp [next,shift,Nat.add_assoc, show b+p-(b+s.last) = p-s.last by omega]

lemma shift_fold (i b u d : ℕ) (s : State) (rs : List ℕ) :
    ((rs.map (b+·)).foldl next (shift i b u d s)) = shift i b u d (rs.foldl next s) := by
  induction rs generalizing s with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,List.foldl_cons,shift_next,ih]

def applyParams (d : Params) (b : ℕ) (s : State) : State :=
  if d.tail.index = 0 then s else if d.tail.index = 1 then next s (b+d.first) else
  let t := next (next s (b+d.first)) (b+d.second)
  shift s.index b t.up t.down d.tail

lemma next_index_fold (rs : List ℕ) (s : State) :
    (rs.foldl next s).index = s.index+rs.length := by
  induction rs generalizing s with
  | nil => simp
  | cons p ps ih => simp only [List.foldl_cons,ih,next,List.length_cons]; omega

lemma apply_compile (b : ℕ) (s : State) (ps : List ℕ) :
    applyParams (compile ps) b s = (ps.map (b+·)).foldl next s := by
  rcases ps with _|⟨p,_|⟨q,rs⟩⟩
  · rfl
  · rfl
  · let t := next (next s (b+p)) (b+q)
    have h : t = shift s.index b t.up t.down ⟨2,q,q-p,0,0⟩ := by
      simp only [t,next,shift,Nat.add_sub_add_left,Nat.add_zero,Nat.add_assoc]
    simp only [compile,applyParams,next_index_fold,List.map_cons,List.foldl_cons]
    simp only [show 2+rs.length ≠ 0 by omega,show 2+rs.length ≠ 1 by omega,if_false]
    change shift s.index b t.up t.down _ = (rs.map (b+·)).foldl next t
    conv_rhs => rw [h,shift_fold]

lemma real_offsets (w b x : ℕ) (s : State) (hs : Valid b s)
    (bits : ∀ i < w, x.testBit i = true ↔ (b+i).Prime) :
    Valid (b+w) (((offsets w x).map (b+·)).foldl next s) := by
  induction w with
  | zero => simpa [offsets] using hs
  | succ w ih =>
    have h := ih (fun i hi => bits i (by omega))
    by_cases hb : x.testBit w = true
    · simpa [offsets,List.range_succ,hb,Nat.add_assoc] using valid_next h ((bits w (by omega)).mp hb)
    · simpa [offsets,List.range_succ,hb,Nat.add_assoc] using valid_skip h (fun hp => hb ((bits w (by omega)).mpr hp))

def compact (x : ℕ) : ℕ :=
  let x := x &&& 21845
  let x := (x ||| (x >>> 1)) &&& 13107
  let x := (x ||| (x >>> 2)) &&& 3855
  ((x ||| (x >>> 4)) % 256)

def expand (v : ℕ) : ℕ :=
  let x := (v ||| (v <<< 4)) &&& 3855
  let x := (x ||| (x <<< 2)) &&& 13107
  (x ||| (x <<< 1)) &&& 21845

def lut : ℕ := 4270549489078607132127631535676426493531163066808627166151961687400647874739084503515713779320306397819243273433489487418845238582194563742909755031113580912341026255921488507777506214561042328375724047250690508858733783471696185514749110869420097168927555629245684568254690000578498291533818694891996637599937359986520870244518334587615284264740125324290634246641372649734396477596055425262780756924183339317744170962128338491114799343806879814664323407930533001996172116110720206357768780943745304490929573571897343343061567848261838205698443680361869866890181572497075719003669200576457333674907645868285456261696055057313435791261071088634758648168036860421682176620396557478674109371842478671727610398493814261386188758997109572443202375423864551675066491045659482644743836850219573039192016850823017293361097360899912079837563713426395216391391958323412640603907911968258248383409773787369457953258961840958785992791183895206546742335602367496665037355093098947626694977620064896335267933280242470718641648670383247144865538357175038133815358455587384359503340054532954141825363287495546880742244761356026511017760119423077033216658858484399282177438708128940532128462659452107406788335899794659727945191829683629879354660530292947062943208561394594384301086568037104645723421904768626248709160963868754682266584182314534522948633356659052546585570612602281009131377107259332903414791019699176683807376844359095879670959997433618475451933344552904212433557138295107328939337651518120344898447951241544872996290123395557963263704112962065995235803656814471505953027398268203645222282588131591420716457072194844708999560560082243853645694836202403403894146710328785685365022119208164192724325551752056010442940195959865926370304075613421581203222706142559349146337130680527172734855739697023833877739752174505009148116655151098378668177240434592312626993889002483939942473155977987753871370976331821734337192340326404591167393857442143660721231535899263504770184712875113496470565322557733119720905901331877120645880008044014929206797532612738108803840369331816055994873663946646204092458874411503462027957745376271459780097744524666136694936662179840

def entry (v : ℕ) : Params :=
  let z := lut >>> (28*v)
  ⟨(z >>> 4)%16, (z >>> 8)%16, ⟨z%16,(z >>> 12)%16,(z >>> 16)%16,(z >>> 20)%16,(z >>> 24)%16⟩⟩

lemma entry_correct : ∀ v < 256, entry v = compile (offsets 16 (expand v)) := by decide +kernel

def batch (x b : ℕ) (s : State) : State :=
  let key := compact x
  if expand key = x then applyParams (entry key) b s else applyParams (compile (offsets 16 x)) b s

lemma batch_ok (b x : ℕ) (s : State) (hs : Valid b s)
    (bits : ∀ j < 16, x.testBit j = true ↔ (b+j).Prime) : Valid (b+16) (batch x b s) := by
  unfold batch
  dsimp only
  split_ifs with h
  · rw [entry_correct (compact x) (Nat.mod_lt _ (by decide)),h,apply_compile]
    exact real_offsets _ _ _ _ hs bits
  · rw [apply_compile]
    exact real_offsets _ _ _ _ hs bits

def tableTree : ℕ → ℕ → ℕ → State → State
  | 0, b, x, s => batch (x%65536) b s
  | h+1, b, x, s =>
    let w := 16 * 2^h
    tableTree h (b+w) (x >>> w) (tableTree h b (x % 2^w) s)

lemma tree_ok (h b x : ℕ) (s : State) (hs : Valid b s)
    (bits : ∀ i < 16*2^h, x.testBit i = true ↔ (b+i).Prime) :
    Valid (b+16*2^h) (tableTree h b x s) := by
  induction h generalizing b x s with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, tableTree] at *
    apply batch_ok _ _ _ hs
    intro i hi
    change (x%2^16).testBit i = true ↔ _
    rw [Nat.testBit_mod_two_pow]
    simpa [hi] using bits i hi
  | succ h ih =>
    let w := 16*2^h
    have hw : 16*2^(h+1) = w+w := by simp [w, pow_succ]; omega
    have left := ih b (x % 2^w) s hs (by
      intro i hi
      rw [Nat.testBit_mod_two_pow]
      have hle : i < w := hi
      simpa [hle] using bits i (by rw [hw]; omega))
    have right := ih (b+w) (x >>> w) _ left (by
      intro i hi
      rw [Nat.testBit_shiftRight]
      simpa [Nat.add_assoc] using bits (w+i) (by rw [hw]; change i < w at hi; omega))
    simpa only [hw, tableTree, Nat.add_assoc,w] using right

lemma tree_advance {b h : ℕ} {s t : State} (hs : Valid b s)
    (hb : b+16*2^h ≤ NMax)
    (hscan : tableTree h b (sieveW b (16*2^h) ds) s = t) : Valid (b+16*2^h) t :=
  hscan ▸ tree_ok h b _ s hs (testBit_sieveW_ds hb)

lemma block0 : Valid 7 ⟨2, 5, 2, 1, 0⟩ := valid_skip initial (by decide)

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 10000000 in
section

lemma block10 : Valid 2621447 ⟨191307,2621431,44,92093,92370⟩ := by
  have block1 : Valid 262151 ⟨23000,262147,8,11043,10989⟩ := by
    refine tree_advance (h := 14) block0 ?_ ?_ <;> decide +kernel
  have block2 : Valid 524295 ⟨43389,524287,18,20830,20825⟩ := by
    refine tree_advance (h := 14) block1 ?_ ?_ <;> decide +kernel
  have block3 : Valid 786439 ⟨62946,786433,2,30272,30230⟩ := by
    refine tree_advance (h := 14) block2 ?_ ?_ <;> decide +kernel
  have block4 : Valid 1048583 ⟨82024,1048573,2,39494,39402⟩ := by
    refine tree_advance (h := 14) block3 ?_ ?_ <;> decide +kernel
  have block5 : Valid 1310727 ⟨100786,1310723,4,48567,48433⟩ := by
    refine tree_advance (h := 14) block4 ?_ ?_ <;> decide +kernel
  have block6 : Valid 1572871 ⟨119268,1572869,16,57439,57381⟩ := by
    refine tree_advance (h := 14) block5 ?_ ?_ <;> decide +kernel
  have block7 : Valid 1835015 ⟨137523,1835003,4,66208,66270⟩ := by
    refine tree_advance (h := 14) block6 ?_ ?_ <;> decide +kernel
  have block8 : Valid 2097159 ⟨155610,2097143,10,74912,75033⟩ := by
    refine tree_advance (h := 14) block7 ?_ ?_ <;> decide +kernel
  have block9 : Valid 2359303 ⟨173513,2359267,6,83571,83714⟩ := by
    refine tree_advance (h := 14) block8 ?_ ?_ <;> decide +kernel
  refine tree_advance (h := 14) block9 ?_ ?_ <;> decide +kernel

lemma block20 : Valid 5242887 ⟨364195,5242883,6,175974,175792⟩ := by
  have block11 : Valid 2883591 ⟨209013,2883577,14,100662,100912⟩ := by
    refine tree_advance (h := 14) block10 ?_ ?_ <;> decide +kernel
  have block12 : Valid 3145735 ⟨226548,3145721,10,109189,109383⟩ := by
    refine tree_advance (h := 14) block11 ?_ ?_ <;> decide +kernel
  have block13 : Valid 3407879 ⟨244068,3407857,6,117683,117869⟩ := by
    refine tree_advance (h := 14) block12 ?_ ?_ <;> decide +kernel
  have block14 : Valid 3670023 ⟨261377,3670013,12,126151,126154⟩ := by
    refine tree_advance (h := 14) block13 ?_ ?_ <;> decide +kernel
  have block15 : Valid 3932167 ⟨278736,3932153,6,134552,134534⟩ := by
    refine tree_advance (h := 14) block14 ?_ ?_ <;> decide +kernel
  have block16 : Valid 4194311 ⟨295946,4194301,14,142931,142809⟩ := by
    refine tree_advance (h := 14) block15 ?_ ?_ <;> decide +kernel
  have block17 : Valid 4456455 ⟨313086,4456453,2,151276,151065⟩ := by
    refine tree_advance (h := 14) block16 ?_ ?_ <;> decide +kernel
  have block18 : Valid 4718599 ⟨330176,4718579,10,159565,159292⟩ := by
    refine tree_advance (h := 14) block17 ?_ ?_ <;> decide +kernel
  have block19 : Valid 4980743 ⟨347258,4980727,36,167741,167658⟩ := by
    refine tree_advance (h := 14) block18 ?_ ?_ <;> decide +kernel
  refine tree_advance (h := 14) block19 ?_ ?_ <;> decide +kernel

lemma block30 : Valid 7864327 ⟨531251,7864301,10,257092,256396⟩ := by
  have block21 : Valid 5505031 ⟨381112,5505023,22,184145,183986⟩ := by
    refine tree_advance (h := 14) block20 ?_ ?_ <;> decide +kernel
  have block22 : Valid 5767175 ⟨397907,5767171,2,192286,192097⟩ := by
    refine tree_advance (h := 14) block21 ?_ ?_ <;> decide +kernel
  have block23 : Valid 6029319 ⟨414770,6029299,18,200435,200232⟩ := by
    refine tree_advance (h := 14) block22 ?_ ?_ <;> decide +kernel
  have block24 : Valid 6291463 ⟨431501,6291449,12,208591,208259⟩ := by
    refine tree_advance (h := 14) block23 ?_ ?_ <;> decide +kernel
  have block25 : Valid 6553607 ⟨448181,6553577,6,216643,216326⟩ := by
    refine tree_advance (h := 14) block24 ?_ ?_ <;> decide +kernel
  have block26 : Valid 6815751 ⟨464881,6815749,8,224777,224381⟩ := by
    refine tree_advance (h := 14) block25 ?_ ?_ <;> decide +kernel
  have block27 : Valid 7077895 ⟨481615,7077893,10,232865,232483⟩ := by
    refine tree_advance (h := 14) block26 ?_ ?_ <;> decide +kernel
  have block28 : Valid 7340039 ⟨498177,7340033,24,240933,240454⟩ := by
    refine tree_advance (h := 14) block27 ?_ ?_ <;> decide +kernel
  have block29 : Valid 7602183 ⟨514704,7602151,8,248981,248433⟩ := by
    refine tree_advance (h := 14) block28 ?_ ?_ <;> decide +kernel
  refine tree_advance (h := 14) block29 ?_ ?_ <;> decide +kernel

lemma block40 : Valid 10485767 ⟨694715,10485751,20,336362,335637⟩ := by
  have block31 : Valid 8126471 ⟨547711,8126453,4,265061,264395⟩ := by
    refine tree_advance (h := 14) block30 ?_ ?_ <;> decide +kernel
  have block32 : Valid 8388615 ⟨564162,8388593,6,273076,272332⟩ := by
    refine tree_advance (h := 14) block31 ?_ ?_ <;> decide +kernel
  have block33 : Valid 8650759 ⟨580619,8650753,26,281093,280279⟩ := by
    refine tree_advance (h := 14) block32 ?_ ?_ <;> decide +kernel
  have block34 : Valid 8912903 ⟨597015,8912887,24,289021,288255⟩ := by
    refine tree_advance (h := 14) block33 ?_ ?_ <;> decide +kernel
  have block35 : Valid 9175047 ⟨613333,9175037,24,296882,296195⟩ := by
    refine tree_advance (h := 14) block34 ?_ ?_ <;> decide +kernel
  have block36 : Valid 9437191 ⟨629686,9437189,10,304808,304082⟩ := by
    refine tree_advance (h := 14) block35 ?_ ?_ <;> decide +kernel
  have block37 : Valid 9699335 ⟨646005,9699331,8,312707,311995⟩ := by
    refine tree_advance (h := 14) block36 ?_ ?_ <;> decide +kernel
  have block38 : Valid 9961479 ⟨662225,9961463,4,320596,319851⟩ := by
    refine tree_advance (h := 14) block37 ?_ ?_ <;> decide +kernel
  have block39 : Valid 10223623 ⟨678427,10223621,4,328430,327749⟩ := by
    refine tree_advance (h := 14) block38 ?_ ?_ <;> decide +kernel
  refine tree_advance (h := 14) block39 ?_ ?_ <;> decide +kernel

lemma block50 : Valid 13107207 ⟨855731,13107197,6,414363,413715⟩ := by
  have block41 : Valid 10747911 ⟨710975,10747903,14,344254,343520⟩ := by
    refine tree_advance (h := 14) block40 ?_ ?_ <;> decide +kernel
  have block42 : Valid 11010055 ⟨727127,11010037,8,352041,351375⟩ := by
    refine tree_advance (h := 14) block41 ?_ ?_ <;> decide +kernel
  have block43 : Valid 11272199 ⟨743287,11272193,12,359916,359168⟩ := by
    refine tree_advance (h := 14) block42 ?_ ?_ <;> decide +kernel
  have block44 : Valid 11534343 ⟨759400,11534329,20,367763,366965⟩ := by
    refine tree_advance (h := 14) block43 ?_ ?_ <;> decide +kernel
  have block45 : Valid 11796487 ⟨775548,11796469,2,375574,374809⟩ := by
    refine tree_advance (h := 14) block44 ?_ ?_ <;> decide +kernel
  have block46 : Valid 12058631 ⟨791651,12058621,12,383340,382627⟩ := by
    refine tree_advance (h := 14) block45 ?_ ?_ <;> decide +kernel
  have block47 : Valid 12320775 ⟨807738,12320773,20,391130,390424⟩ := by
    refine tree_advance (h := 14) block46 ?_ ?_ <;> decide +kernel
  have block48 : Valid 12582919 ⟨823749,12582917,24,398875,398190⟩ := by
    refine tree_advance (h := 14) block47 ?_ ?_ <;> decide +kernel
  have block49 : Valid 12845063 ⟨839844,12845033,46,406635,406043⟩ := by
    refine tree_advance (h := 14) block48 ?_ ?_ <;> decide +kernel
  refine tree_advance (h := 14) block49 ?_ ?_ <;> decide +kernel

lemma block51 : Valid 13369351 ⟨871734,13369333,44,422101,421499⟩ := by
  refine tree_advance (h := 14) block50 ?_ ?_ <;> decide +kernel

end
end
end OMA.PrimeGap
theorem OMA.solution : OMA.R_OeisA92243_conjecture4_R1.H1 := by
  intro M hM
  refine ⟨871734, by omega, by decide, ?_⟩
  have h := OMA.PrimeGap.block51.2.2.2.2
  change OeisA92243.a 871734 = (422101:ℤ) - 421499 at h
  omega
