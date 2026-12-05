import OMAReductions.R_OeisA92243_conjecture2_R1

/-! A segmented Eratosthenes sieve certifies the increasing prime enumeration.
The count/nth invariant adapts the proof in
`proofs/OeisA92243.conjecture1.lean`. Each certificate records the final
prime index, prime, gap and score, and the minimum score within the block.
The incoming score is included in each new minimum. -/

open OeisA92243

namespace OMA.PrimeGapFloor

structure State where
  index : ℕ
  last : ℕ
  gap : ℕ
  score : ℤ
  deriving DecidableEq

def next (s : State) (p : ℕ) : State :=
  let gap := p - s.last
  ⟨s.index + 1, p, gap, s.score + ((gap : ℤ) - s.gap).sign⟩

def Valid (b : ℕ) (s : State) : Prop :=
  2 ≤ s.index ∧ Nat.count Nat.Prime b = s.index + 1 ∧
  Nat.nth Nat.Prime s.index = s.last ∧ OeisA92243.primeGap s.index = s.gap ∧ a s.index = s.score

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
    hn, hgap, by simp [next, score_succ hi, hgap, hg, ha]⟩

lemma valid_skip {b : ℕ} {s : State} (hs : Valid b s) (hp : ¬ b.Prime) :
    Valid (b+1) s :=
  ⟨hs.1, by simpa only [Nat.count_succ, if_neg hp, add_zero] using hs.2.1,
    hs.2.2⟩

lemma initial : Valid 6 ⟨2,5,2,1⟩ := by
  refine ⟨by decide, by decide +kernel, Nat.nth_prime_two_eq_five, ?_, OeisA92243.a_2⟩
  simp [OeisA92243.primeGap, Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]

/-- Every score encountered since the block began is bounded by its running minimum. -/
def Covers (start : ℕ) (s : State) (low : ℤ) : Prop :=
  ∀ n, start ≤ n → n ≤ s.index → low ≤ a n

def Certified (b : ℕ) (s : State) : Prop :=
  Valid b s ∧ ∀ n ≤ s.index, (-303 : ℤ) ≤ a n

lemma covers_next {start b : ℕ} {s : State} {low : ℤ}
    (hs : Valid b s) (hp : b.Prime) (hc : Covers start s low) :
    Covers start (next s b) (min low (next s b).score) := by
  intro n hlo hhi
  by_cases h : n ≤ s.index
  · exact (min_le_left _ _).trans (hc n hlo h)
  · have hn : n = (next s b).index := by simp only [next] at hhi ⊢; omega
    rw [hn, (valid_next hs hp).2.2.2.2]
    exact min_le_right _ _

lemma block0 : Certified 7 ⟨2, 5, 2, 1⟩ := by
  refine ⟨valid_skip initial (by decide), ?_⟩
  intro n hn
  change n ≤ 2 at hn
  interval_cases n <;> simp [OeisA92243.a_0, OeisA92243.a_1, OeisA92243.a_2]


/-- Bits at the first `2^k` multiples of `p`, including zero. -/
def tiles (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let t := tiles p k; t ||| (t <<< (p * 2^k))

lemma tiles_spec {p : ℕ} (hp : 0 < p) (k j : ℕ) :
    (tiles p k).testBit j = true ↔ j < p*2^k ∧ p ∣ j := by
  induction k generalizing j with
  | zero =>
    simp only [tiles, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl; exact ⟨hp, dvd_zero _⟩
    · rintro ⟨hlt, hd⟩
      exact Nat.eq_zero_of_dvd_of_lt hd hlt
  | succ k ih =>
    simp only [tiles, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← Nat.mul_assoc]
    have hd : p ∣ p*2^k := dvd_mul_right _ _
    by_cases h : p*2^k ≤ j
    · rw [Nat.dvd_sub_iff_left h hd]
      omega
    · omega

def strike (top width p : ℕ) : ℕ :=
  tiles p ((width / p).log2 + 1) <<< (top % p)

lemma strike_spec {p top width j : ℕ} (hp : 0 < p) (hw : j < width) (hj : j ≤ top) :
    (strike top width p).testBit j = true ↔ p ∣ top-j := by
  have hpow : width/p < 2^((width/p).log2+1) := by
    by_cases hz : width/p = 0
    · simp [hz]
    · exact (Nat.log2_lt hz).mp (by omega)
  have hw' := (Nat.div_lt_iff_lt_mul hp).mp hpow
  rw [Nat.mul_comm _ p] at hw'
  simp only [strike, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    tiles_spec hp, Nat.modEq_iff_dvd' hj |>.symm]
  have hmod := Nat.mod_lt top hp
  change (top%p ≤ j ∧ j-top%p < p*2^((width/p).log2+1) ∧ p ∣ j-top%p) ↔ j%p=top%p
  constructor
  · rintro ⟨hl, _, hd⟩
    have h := (Nat.modEq_iff_dvd' hl).mpr hd
    change top%p%p = j%p at h
    simpa using h.symm
  · intro h
    have hl : top%p ≤ j := h ▸ Nat.mod_le j p
    refine ⟨hl, by omega, (Nat.modEq_iff_dvd' hl).mp ?_⟩
    change top%p%p = j%p
    simp [h]

/-- Keep the part of the progression beginning at the square of the prime. -/
def compositesFor (top width p : ℕ) : ℕ :=
  if top < p*p then 0 else
    let run := strike top width p
    if width ≤ top+1-p*p then run else run % (1 <<< (top+1-p*p))

lemma compositesFor_spec {p top width j : ℕ} (hp : 0 < p) (hw : j < width) (hj : j ≤ top) :
    (compositesFor top width p).testBit j = true ↔ p*p ≤ top-j ∧ p ∣ top-j := by
  unfold compositesFor
  split_ifs with h h'
  · simp [show ¬p*p ≤ top-j by omega]
  · simp [strike_spec hp hw hj, show p*p ≤ top-j by omega]
  · simp only [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, strike_spec hp hw hj]
    omega

def sieve (top width : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => compositesFor top width p ||| sieve top width ps

lemma sieve_spec (ps : List ℕ) {top width j : ℕ}
    (hs : ∀ p ∈ ps, 0 < p) (hw : j < width) (hj : j ≤ top) :
    (sieve top width ps).testBit j = true ↔ ∃ p ∈ ps, p*p ≤ top-j ∧ p ∣ top-j := by
  induction ps with
  | nil => simp [sieve]
  | cons p ps ih =>
    simp only [sieve, Nat.testBit_or, Bool.or_eq_true, compositesFor_spec (hs p (by simp)) hw hj,
      ih (fun q hq => hs q (by simp [hq])), List.mem_cons, exists_eq_or_imp]

/-- The sieving primes up to a bound larger than the square root of 15485868. -/
def divisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
   307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
   547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
   659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
   797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
   929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033,
   1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
   1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249,
   1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367,
   1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481,
   1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579,
   1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693,
   1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801,
   1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931,
   1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039,
   2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143,
   2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281,
   2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383,
   2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
   2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
   2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731,
   2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851,
   2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971,
   2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119,
   3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253,
   3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361,
   3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499,
   3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
   3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719,
   3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851,
   3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931]

def smallTest (n : ℕ) : Bool :=
  if n ≤ 63 then decide n.Prime else Nat.gcd n 1982608315404440064116146708361898137544773690227268628106279599612729753600000000000000 == 1

lemma small_spec (n : ℕ) (hle : n ≤ 3940) : smallTest n = true ↔ n.Prime := by
  unfold smallTest
  split_ifs with h
  · simp
  have hf : Nat.factorial 63 = 1982608315404440064116146708361898137544773690227268628106279599612729753600000000000000 := by rfl
  rw [← hf, beq_iff_eq]
  change n.Coprime (Nat.factorial 63) ↔ n.Prime
  constructor
  · intro hc
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hmin := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
    nlinarith
  · intro hp
    exact hp.coprime_factorial_of_lt (by omega)

set_option maxRecDepth 20000 in
lemma divisor_table : divisors = (List.range 3941).filter smallTest := by
  decide +kernel

lemma mem_divisors (p : ℕ) : p ∈ divisors ↔ p < 3941 ∧ p.Prime := by
  simp only [divisor_table, List.mem_filter, List.mem_range]
  exact and_congr_right fun h => small_spec p (by omega)

lemma composite_iff {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 15485868) :
    ¬ n.Prime ↔ ∃ p ∈ divisors, p*p ≤ n ∧ p ∣ n := by
  constructor
  · intro h
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) h
    refine ⟨n.minFac, (mem_divisors _).mpr ⟨by nlinarith, Nat.minFac_prime (by omega)⟩,
      ?_, Nat.minFac_dvd n⟩
    simpa [pow_two] using hs
  · rintro ⟨p, hmem, hsq, hd⟩ hp
    have hprime := ((mem_divisors _).mp hmem).2
    rcases hp.eq_one_or_self_of_dvd p hd with h | rfl
    · exact hprime.ne_one h
    · have := hprime.two_le
      nlinarith

/-- Bit `j` represents the integer `top - j`. Reading the set bits from the
most significant end therefore enumerates primes in increasing order. -/
def primeMask (top width : ℕ) : ℕ :=
  (((1 <<< width)-1) ^^^ sieve top width divisors) % (1 <<< width)

def Represents (b top mask : ℕ) : Prop :=
  mask < 2^(top+1-b) ∧
    ∀ n, b ≤ n → n ≤ top → (mask.testBit (top-n) = true ↔ n.Prime)

lemma mask_spec {b top : ℕ} (hl : 2 ≤ b) (hu : top ≤ 15485868) :
    Represents b top (primeMask top (top+1-b)) := by
  refine ⟨by simp only [primeMask, Nat.one_shiftLeft]; apply Nat.mod_lt; positivity, ?_⟩
  intro n hb ht
  have hw : top-n < top+1-b := by omega
  have hj : top-n ≤ top := Nat.sub_le _ _
  have he : top-(top-n) = n := by omega
  have hs := sieve_spec divisors (fun p hp => ((mem_divisors _).mp hp).2.pos) hw hj
  rw [he] at hs
  have hc := composite_iff (n := n) (by omega) (by omega)
  simp only [primeMask, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, hw,
    decide_true, Bool.true_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  have hbit : (sieve top (top+1-b) divisors).testBit (top-n) = true ↔ ¬ n.Prime := hs.trans hc.symm
  cases h : (sieve top (top+1-b) divisors).testBit (top-n) <;> simpa [h] using (not_congr hbit)


lemma skip_to {b c : ℕ} {s : State} (hs : Valid b s) (hbc : b ≤ c)
    (hc : ∀ n, b ≤ n → n < c → ¬ n.Prime) : Valid c s := by
  induction c, hbc using Nat.le_induction with
  | base => exact hs
  | succ c h ih =>
    apply valid_skip (ih (fun n hn hn' => hc n hn (by omega)))
    exact hc c h (by omega)

lemma empty_valid {b top : ℕ} {s : State} (hs : Valid b s) (hb : b ≤ top+1)
    (hr : Represents b top 0) : Valid (top+1) s := by
  apply skip_to hs hb
  intro n h₁ h₂ hp
  have hn := (hr.2 n h₁ (by omega)).mpr hp
  simp at hn

/-- After removing its highest bit, the same mask represents the part of the
segment strictly after the corresponding prime. -/
lemma take_prime {b top m : ℕ} {s : State} (h : Represents b top m)
    (hs : Valid b s) (hm : m ≠ 0) :
    let p := top - m.log2
    Valid p s ∧ p.Prime ∧ p ≤ top ∧ Represents (p+1) top (m % (1 <<< m.log2)) := by
  have hj := (Nat.log2_lt hm).mpr h.1
  have hp : b ≤ top - m.log2 := by omega
  have he : top-(top-m.log2) = m.log2 := by omega
  have hprime := (h.2 (top-m.log2) hp (Nat.sub_le _ _)).mp (by rw [he]; exact Nat.testBit_log2 hm)
  refine ⟨skip_to hs hp ?_, hprime, Nat.sub_le _ _, ?_, ?_⟩
  · intro n hn hn' hpr
    have hbit := (h.2 n hn (by omega)).mpr hpr
    have hlt : m.log2 < top-n := by omega
    rw [Nat.testBit_lt_two_pow ((Nat.log2_lt hm).mp hlt)] at hbit
    contradiction
  · rw [Nat.one_shiftLeft, show top+1-(top-m.log2+1) = m.log2 by omega]
    exact Nat.mod_lt _ (by positivity)
  · intro n hn hnt
    have hlt : top-n < m.log2 := by omega
    simpa only [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, hlt, decide_true, Bool.true_and]
      using h.2 n (by omega) hnt

/-- For a nonempty mask the quotient has only as many bits as the gap to
the next prime. This avoids taking the logarithm of a whole sieve segment. -/
def highBit (width m : ℕ) : ℕ :=
  width - 1 - (((1 <<< width)-1) / m).log2

lemma highBit_eq {w m : ℕ} (hm : m ≠ 0) (hw : m < 2^w) : highBit w m = m.log2 := by
  let k := m.log2
  let d := w-1-k
  have hk : k < w := (Nat.log2_lt hm).mpr hw
  have he : d + (k+1) = w := by dsimp [d]; omega
  have he' : d+1+k = w := by omega
  obtain ⟨ha,hb⟩ := (Nat.log2_eq_iff hm).mp (rfl : m.log2 = k)
  have h₁ : 2^d * m < 2^w := by
    rw [← he, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hb (by positivity)
  have h₂ : 2^w ≤ 2^(d+1)*m := by
    rw [← he', pow_add (2:ℕ) (d+1) k]
    exact Nat.mul_le_mul_left _ ha
  have hlow : 2^d ≤ (2^w-1)/m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hupp : (2^w-1)/m < 2^(d+1) := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
    have : 0 < (2:ℕ)^w := by positivity
    omega)
  have hpos : 0 < (2:ℕ)^d := by positivity
  have hlog := (Nat.log2_eq_iff (by omega : (2^w-1)/m ≠ 0)).mpr ⟨hlow,hupp⟩
  simp only [highBit, Nat.one_shiftLeft, hlog]
  dsimp [d]
  omega

/-- The fuel is a bound on the number of set bits. The unconsumed mask is
returned and checked to be zero at each boundary. -/
def readPrimes : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → ℕ × State × ℤ
  | 0, _, _, m, i, p, g, v, low => (m, ⟨i,p,g,v⟩, low)
  | fuel+1, top, width, m, i, p, g, v, low =>
    if m = 0 then (0, ⟨i,p,g,v⟩, low) else
    let j := highBit width m
    let q := top-j
    let d := q-p
    let w := v + ((d : ℤ) - g).sign
    readPrimes fuel top j (m % (1 <<< j)) (i+1) q d w (min low w)

lemma read_sound (fuel b top m start : ℕ) (s : State) (low : ℤ)
    (hs : Valid b s) (hb : b ≤ top+1) (hr : Represents b top m) (hc : Covers start s low) :
    let r := readPrimes fuel top (top+1-b) m s.index s.last s.gap s.score low
    r.1 = 0 → Valid (top+1) r.2.1 ∧ Covers start r.2.1 r.2.2 := by
  induction fuel generalizing b m s low with
  | zero =>
    simp only [readPrimes]
    rintro rfl
    exact ⟨empty_valid hs hb hr, hc⟩
  | succ fuel ih =>
    by_cases hm : m = 0
    · subst m
      simpa only [readPrimes, if_true, true_implies] using
        And.intro (empty_valid hs hb hr) hc
    · have he : top+1-(top-m.log2+1) = m.log2 := by
        have := (Nat.log2_lt hm).mpr hr.1
        omega
      obtain ⟨hseen, hp, ht, htail⟩ := take_prime hr hs hm
      simpa only [readPrimes, if_neg hm, highBit_eq hm hr.1, he, next] using
        ih (top-m.log2+1) (m % (1 <<< m.log2)) (next s (top-m.log2))
          (min low (next s (top-m.log2)).score) (valid_next hseen hp) (by omega) htail
          (covers_next hseen hp hc)

lemma certify {b top fuel : ℕ} {s t : State} {low : ℤ} (hs : Certified b s)
    (hb : b ≤ top+1) (hl : 2 ≤ b) (hu : top ≤ 15485868) (bound : (-303 : ℤ) ≤ low)
    (result : readPrimes fuel top (top+1-b) (primeMask top (top+1-b)) s.index s.last s.gap s.score s.score
      = (0, t, low)) : Certified (top+1) t := by
  have start : Covers s.index s s.score := by
    intro n h₁ h₂
    rw [le_antisymm h₂ h₁, hs.1.2.2.2.2]
  have h := read_sound fuel b top _ s.index s s.score hs.1 hb (mask_spec hl hu) start
  rw [result] at h
  obtain ⟨hv, hc⟩ := h rfl
  refine ⟨hv, fun n hn => ?_⟩
  by_cases hle : n ≤ s.index
  · exact hs.2 n hle
  · exact bound.trans (hc n (by omega) hn)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma blocksTo80 (block0 : Certified 7 ⟨2, 5, 2, 1⟩) :
    Certified 1310727 ⟨100786, 1310723, 4, 134⟩ := by
  have block1 : Certified 16391 ⟨1899, 16381, 12, 35⟩ := by
    refine certify (top := 16390) (fuel := 1897) (low := (0)) block0 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block2 : Certified 32775 ⟨3512, 32771, 22, 37⟩ := by
    refine certify (top := 32774) (fuel := 1613) (low := (14)) block1 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block3 : Certified 49159 ⟨5051, 49157, 18, 32⟩ := by
    refine certify (top := 49158) (fuel := 1539) (low := (28)) block2 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block4 : Certified 65543 ⟨6543, 65539, 2, 38⟩ := by
    refine certify (top := 65542) (fuel := 1492) (low := (28)) block3 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block5 : Certified 81927 ⟨8008, 81919, 18, 53⟩ := by
    refine certify (top := 81926) (fuel := 1465) (low := (31)) block4 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block6 : Certified 98311 ⟨9438, 98299, 2, 66⟩ := by
    refine certify (top := 98310) (fuel := 1430) (low := (43)) block5 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block7 : Certified 114695 ⟨10847, 114691, 2, 51⟩ := by
    refine certify (top := 114694) (fuel := 1409) (low := (39)) block6 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block8 : Certified 131079 ⟨12250, 131071, 8, 68⟩ := by
    refine certify (top := 131078) (fuel := 1403) (low := (42)) block7 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block9 : Certified 147463 ⟨13631, 147457, 6, 69⟩ := by
    refine certify (top := 147462) (fuel := 1381) (low := (60)) block8 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block10 : Certified 163847 ⟨14999, 163841, 22, 83⟩ := by
    refine certify (top := 163846) (fuel := 1368) (low := (56)) block9 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block11 : Certified 180231 ⟨16356, 180221, 10, 54⟩ := by
    refine certify (top := 180230) (fuel := 1357) (low := (49)) block10 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block12 : Certified 196615 ⟨17704, 196613, 16, 61⟩ := by
    refine certify (top := 196614) (fuel := 1348) (low := (40)) block11 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block13 : Certified 212999 ⟨19044, 212987, 6, 47⟩ := by
    refine certify (top := 212998) (fuel := 1340) (low := (44)) block12 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block14 : Certified 229383 ⟨20378, 229373, 22, 49⟩ := by
    refine certify (top := 229382) (fuel := 1334) (low := (36)) block13 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block15 : Certified 245767 ⟨21694, 245759, 6, 39⟩ := by
    refine certify (top := 245766) (fuel := 1316) (low := (30)) block14 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block16 : Certified 262151 ⟨23000, 262147, 8, 54⟩ := by
    refine certify (top := 262150) (fuel := 1306) (low := (17)) block15 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block17 : Certified 278535 ⟨24317, 278503, 2, 13⟩ := by
    refine certify (top := 278534) (fuel := 1317) (low := (7)) block16 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block18 : Certified 294919 ⟨25606, 294911, 18, 37⟩ := by
    refine certify (top := 294918) (fuel := 1289) (low := (9)) block17 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block19 : Certified 311303 ⟨26899, 311299, 6, 39⟩ := by
    refine certify (top := 311302) (fuel := 1293) (low := (22)) block18 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block20 : Certified 327687 ⟨28222, 327673, 6, 42⟩ := by
    refine certify (top := 327686) (fuel := 1323) (low := (34)) block19 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block21 : Certified 344071 ⟨29503, 344053, 14, 33⟩ := by
    refine certify (top := 344070) (fuel := 1281) (low := (30)) block20 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block22 : Certified 360455 ⟨30788, 360439, 18, 27⟩ := by
    refine certify (top := 360454) (fuel := 1285) (low := (13)) block21 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block23 : Certified 376839 ⟨32055, 376837, 14, 57⟩ := by
    refine certify (top := 376838) (fuel := 1267) (low := (21)) block22 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block24 : Certified 393223 ⟨33334, 393209, 6, 26⟩ := by
    refine certify (top := 393222) (fuel := 1279) (low := (25)) block23 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block25 : Certified 409607 ⟨34578, 409597, 8, 28⟩ := by
    refine certify (top := 409606) (fuel := 1244) (low := (16)) block24 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block26 : Certified 425991 ⟨35852, 425989, 2, 25⟩ := by
    refine certify (top := 425990) (fuel := 1274) (low := (20)) block25 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block27 : Certified 442375 ⟨37125, 442367, 4, 29⟩ := by
    refine certify (top := 442374) (fuel := 1273) (low := (16)) block26 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block28 : Certified 458759 ⟨38367, 458747, 18, 33⟩ := by
    refine certify (top := 458758) (fuel := 1242) (low := (17)) block27 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block29 : Certified 475143 ⟨39627, 475141, 32, 18⟩ := by
    refine certify (top := 475142) (fuel := 1260) (low := (9)) block28 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block30 : Certified 491527 ⟨40882, 491503, 2, 17⟩ := by
    refine certify (top := 491526) (fuel := 1255) (low := (8)) block29 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block31 : Certified 507911 ⟨42132, 507907, 6, -1⟩ := by
    refine certify (top := 507910) (fuel := 1250) (low := (-15)) block30 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block32 : Certified 524295 ⟨43389, 524287, 18, 5⟩ := by
    refine certify (top := 524294) (fuel := 1257) (low := (-10)) block31 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block33 : Certified 540679 ⟨44622, 540677, 48, 21⟩ := by
    refine certify (top := 540678) (fuel := 1233) (low := (3)) block32 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block34 : Certified 557063 ⟨45859, 557059, 2, 33⟩ := by
    refine certify (top := 557062) (fuel := 1237) (low := (10)) block33 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block35 : Certified 573447 ⟨47087, 573437, 28, 29⟩ := by
    refine certify (top := 573446) (fuel := 1228) (low := (22)) block34 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block36 : Certified 589831 ⟨48340, 589829, 18, 58⟩ := by
    refine certify (top := 589830) (fuel := 1253) (low := (18)) block35 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block37 : Certified 606215 ⟨49568, 606181, 8, 51⟩ := by
    refine certify (top := 606214) (fuel := 1228) (low := (33)) block36 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block38 : Certified 622599 ⟨50804, 622577, 6, 71⟩ := by
    refine certify (top := 622598) (fuel := 1236) (low := (47)) block37 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block39 : Certified 638983 ⟨51999, 638977, 6, 40⟩ := by
    refine certify (top := 638982) (fuel := 1195) (low := (40)) block38 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block40 : Certified 655367 ⟨53227, 655357, 6, 38⟩ := by
    refine certify (top := 655366) (fuel := 1228) (low := (30)) block39 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block41 : Certified 671751 ⟨54438, 671743, 14, 49⟩ := by
    refine certify (top := 671750) (fuel := 1211) (low := (35)) block40 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block42 : Certified 688135 ⟨55672, 688133, 22, 41⟩ := by
    refine certify (top := 688134) (fuel := 1234) (low := (33)) block41 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block43 : Certified 704519 ⟨56883, 704507, 30, 58⟩ := by
    refine certify (top := 704518) (fuel := 1211) (low := (40)) block42 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block44 : Certified 720903 ⟨58097, 720901, 2, 66⟩ := by
    refine certify (top := 720902) (fuel := 1214) (low := (45)) block43 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block45 : Certified 737287 ⟨59323, 737281, 2, 53⟩ := by
    refine certify (top := 737286) (fuel := 1226) (low := (49)) block44 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block46 : Certified 753671 ⟨60508, 753659, 12, 12⟩ := by
    refine certify (top := 753670) (fuel := 1185) (low := (11)) block45 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block47 : Certified 770055 ⟨61737, 770053, 6, 20⟩ := by
    refine certify (top := 770054) (fuel := 1229) (low := (5)) block46 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block48 : Certified 786439 ⟨62946, 786433, 2, 42⟩ := by
    refine certify (top := 786438) (fuel := 1209) (low := (14)) block47 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block49 : Certified 802823 ⟨64161, 802811, 12, 60⟩ := by
    refine certify (top := 802822) (fuel := 1215) (low := (40)) block48 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block50 : Certified 819207 ⟨65347, 819187, 14, 53⟩ := by
    refine certify (top := 819206) (fuel := 1186) (low := (49)) block49 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block51 : Certified 835591 ⟨66569, 835559, 6, 44⟩ := by
    refine certify (top := 835590) (fuel := 1222) (low := (24)) block50 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block52 : Certified 851975 ⟨67763, 851971, 14, 46⟩ := by
    refine certify (top := 851974) (fuel := 1194) (low := (29)) block51 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block53 : Certified 868359 ⟨68969, 868349, 12, 66⟩ := by
    refine certify (top := 868358) (fuel := 1206) (low := (38)) block52 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block54 : Certified 884743 ⟨70168, 884717, 18, 71⟩ := by
    refine certify (top := 884742) (fuel := 1199) (low := (65)) block53 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block55 : Certified 901127 ⟨71356, 901111, 14, 82⟩ := by
    refine certify (top := 901126) (fuel := 1188) (low := (54)) block54 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block56 : Certified 917511 ⟨72546, 917503, 32, 86⟩ := by
    refine certify (top := 917510) (fuel := 1190) (low := (79)) block55 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block57 : Certified 933895 ⟨73747, 933893, 10, 64⟩ := by
    refine certify (top := 933894) (fuel := 1201) (low := (62)) block56 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block58 : Certified 950279 ⟨74927, 950269, 18, 66⟩ := by
    refine certify (top := 950278) (fuel := 1180) (low := (60)) block57 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block59 : Certified 966663 ⟨76115, 966661, 2, 47⟩ := by
    refine certify (top := 966662) (fuel := 1188) (low := (44)) block58 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block60 : Certified 983047 ⟨77278, 982981, 8, 73⟩ := by
    refine certify (top := 983046) (fuel := 1163) (low := (41)) block59 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block61 : Certified 999431 ⟨78459, 999389, 12, 55⟩ := by
    refine certify (top := 999430) (fuel := 1181) (low := (53)) block60 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block62 : Certified 1015815 ⟨79667, 1015813, 44, 69⟩ := by
    refine certify (top := 1015814) (fuel := 1208) (low := (46)) block61 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block63 : Certified 1032199 ⟨80844, 1032193, 2, 87⟩ := by
    refine certify (top := 1032198) (fuel := 1177) (low := (66)) block62 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block64 : Certified 1048583 ⟨82024, 1048573, 2, 92⟩ := by
    refine certify (top := 1048582) (fuel := 1180) (low := (71)) block63 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block65 : Certified 1064967 ⟨83183, 1064957, 4, 81⟩ := by
    refine certify (top := 1064966) (fuel := 1159) (low := (66)) block64 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block66 : Certified 1081351 ⟨84378, 1081337, 6, 118⟩ := by
    refine certify (top := 1081350) (fuel := 1195) (low := (80)) block65 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block67 : Certified 1097735 ⟨85557, 1097729, 12, 122⟩ := by
    refine certify (top := 1097734) (fuel := 1179) (low := (113)) block66 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block68 : Certified 1114119 ⟨86756, 1114117, 6, 165⟩ := by
    refine certify (top := 1114118) (fuel := 1199) (low := (122)) block67 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block69 : Certified 1130503 ⟨87918, 1130501, 4, 144⟩ := by
    refine certify (top := 1130502) (fuel := 1162) (low := (142)) block68 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block70 : Certified 1146887 ⟨89082, 1146881, 4, 145⟩ := by
    refine certify (top := 1146886) (fuel := 1164) (low := (129)) block69 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block71 : Certified 1163271 ⟨90287, 1163263, 6, 134⟩ := by
    refine certify (top := 1163270) (fuel := 1205) (low := (121)) block70 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block72 : Certified 1179655 ⟨91465, 1179649, 8, 152⟩ := by
    refine certify (top := 1179654) (fuel := 1178) (low := (133)) block71 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block73 : Certified 1196039 ⟨92654, 1196033, 4, 118⟩ := by
    refine certify (top := 1196038) (fuel := 1189) (low := (114)) block72 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block74 : Certified 1212423 ⟨93793, 1212401, 4, 101⟩ := by
    refine certify (top := 1212422) (fuel := 1139) (low := (101)) block73 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block75 : Certified 1228807 ⟨94963, 1228789, 6, 103⟩ := by
    refine certify (top := 1228806) (fuel := 1170) (low := (97)) block74 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block76 : Certified 1245191 ⟨96113, 1245187, 18, 126⟩ := by
    refine certify (top := 1245190) (fuel := 1150) (low := (101)) block75 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block77 : Certified 1261575 ⟨97291, 1261571, 4, 152⟩ := by
    refine certify (top := 1261574) (fuel := 1178) (low := (118)) block76 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block78 : Certified 1277959 ⟨98460, 1277957, 46, 126⟩ := by
    refine certify (top := 1277958) (fuel := 1169) (low := (123)) block77 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block79 : Certified 1294343 ⟨99627, 1294339, 30, 137⟩ := by
    refine certify (top := 1294342) (fuel := 1167) (low := (105)) block78 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block80 : Certified 1310727 ⟨100786, 1310723, 4, 134⟩ := by
    refine certify (top := 1310726) (fuel := 1159) (low := (115)) block79 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  exact block80

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma blocksTo161 (block80 : Certified 1310727 ⟨100786, 1310723, 4, 134⟩) :
    Certified 2631531 ⟨191999, 2631529, 2, -303⟩ := by
  have block81 : Certified 1327111 ⟨101952, 1327099, 8, 146⟩ := by
    refine certify (top := 1327110) (fuel := 1166) (low := (119)) block80 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block82 : Certified 1343495 ⟨103109, 1343491, 12, 99⟩ := by
    refine certify (top := 1343494) (fuel := 1157) (low := (98)) block81 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block83 : Certified 1359879 ⟨104247, 1359871, 12, 130⟩ := by
    refine certify (top := 1359878) (fuel := 1138) (low := (97)) block82 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block84 : Certified 1376263 ⟨105407, 1376257, 20, 115⟩ := by
    refine certify (top := 1376262) (fuel := 1160) (low := (104)) block83 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block85 : Certified 1392647 ⟨106564, 1392631, 12, 117⟩ := by
    refine certify (top := 1392646) (fuel := 1157) (low := (106)) block84 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block86 : Certified 1409031 ⟨107738, 1409027, 10, 128⟩ := by
    refine certify (top := 1409030) (fuel := 1174) (low := (110)) block85 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block87 : Certified 1425415 ⟨108869, 1425371, 4, 121⟩ := by
    refine certify (top := 1425414) (fuel := 1131) (low := (108)) block86 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block88 : Certified 1441799 ⟨110055, 1441771, 14, 127⟩ := by
    refine certify (top := 1441798) (fuel := 1186) (low := (107)) block87 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block89 : Certified 1458183 ⟨111213, 1458179, 10, 123⟩ := by
    refine certify (top := 1458182) (fuel := 1158) (low := (98)) block88 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block90 : Certified 1474567 ⟨112362, 1474559, 10, 118⟩ := by
    refine certify (top := 1474566) (fuel := 1149) (low := (105)) block89 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block91 : Certified 1490951 ⟨113527, 1490941, 8, 107⟩ := by
    refine certify (top := 1490950) (fuel := 1165) (low := (107)) block90 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block92 : Certified 1507335 ⟨114699, 1507321, 20, 96⟩ := by
    refine certify (top := 1507334) (fuel := 1172) (low := (91)) block91 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block93 : Certified 1523719 ⟨115841, 1523707, 6, 82⟩ := by
    refine certify (top := 1523718) (fuel := 1142) (low := (74)) block92 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block94 : Certified 1540103 ⟨116972, 1540087, 8, 76⟩ := by
    refine certify (top := 1540102) (fuel := 1131) (low := (63)) block93 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block95 : Certified 1556487 ⟨118119, 1556473, 20, 65⟩ := by
    refine certify (top := 1556486) (fuel := 1147) (low := (61)) block94 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block96 : Certified 1572871 ⟨119268, 1572869, 16, 58⟩ := by
    refine certify (top := 1572870) (fuel := 1149) (low := (41)) block95 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block97 : Certified 1589255 ⟨120391, 1589251, 2, 35⟩ := by
    refine certify (top := 1589254) (fuel := 1123) (low := (31)) block96 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block98 : Certified 1605639 ⟨121549, 1605631, 2, -7⟩ := by
    refine certify (top := 1605638) (fuel := 1158) (low := (-7)) block97 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block99 : Certified 1622023 ⟨122681, 1622009, 16, -18⟩ := by
    refine certify (top := 1622022) (fuel := 1132) (low := (-36)) block98 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block100 : Certified 1638407 ⟨123840, 1638353, 4, -20⟩ := by
    refine certify (top := 1638406) (fuel := 1159) (low := (-24)) block99 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block101 : Certified 1654791 ⟨124973, 1654789, 2, -14⟩ := by
    refine certify (top := 1654790) (fuel := 1133) (low := (-21)) block100 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block102 : Certified 1671175 ⟨126128, 1671161, 22, -14⟩ := by
    refine certify (top := 1671174) (fuel := 1155) (low := (-26)) block101 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block103 : Certified 1687559 ⟨127264, 1687549, 18, -1⟩ := by
    refine certify (top := 1687558) (fuel := 1136) (low := (-17)) block102 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block104 : Certified 1703943 ⟨128413, 1703941, 38, 2⟩ := by
    refine certify (top := 1703942) (fuel := 1149) (low := (-17)) block103 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block105 : Certified 1720327 ⟨129549, 1720321, 14, -31⟩ := by
    refine certify (top := 1720326) (fuel := 1136) (low := (-35)) block104 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block106 : Certified 1736711 ⟨130665, 1736701, 12, -32⟩ := by
    refine certify (top := 1736710) (fuel := 1116) (low := (-43)) block105 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block107 : Certified 1753095 ⟨131836, 1753093, 24, -33⟩ := by
    refine certify (top := 1753094) (fuel := 1171) (low := (-44)) block106 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block108 : Certified 1769479 ⟨132937, 1769473, 32, -61⟩ := by
    refine certify (top := 1769478) (fuel := 1101) (low := (-63)) block107 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block109 : Certified 1785863 ⟨134085, 1785857, 4, -47⟩ := by
    refine certify (top := 1785862) (fuel := 1148) (low := (-70)) block108 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block110 : Certified 1802247 ⟨135226, 1802239, 8, -67⟩ := by
    refine certify (top := 1802246) (fuel := 1141) (low := (-67)) block109 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block111 : Certified 1818631 ⟨136360, 1818617, 6, -71⟩ := by
    refine certify (top := 1818630) (fuel := 1134) (low := (-77)) block110 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block112 : Certified 1835015 ⟨137523, 1835003, 4, -62⟩ := by
    refine certify (top := 1835014) (fuel := 1163) (low := (-71)) block111 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block113 : Certified 1851399 ⟨138629, 1851391, 18, -72⟩ := by
    refine certify (top := 1851398) (fuel := 1106) (low := (-89)) block112 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block114 : Certified 1867783 ⟨139801, 1867771, 2, -93⟩ := by
    refine certify (top := 1867782) (fuel := 1172) (low := (-96)) block113 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block115 : Certified 1884167 ⟨140929, 1884133, 12, -91⟩ := by
    refine certify (top := 1884166) (fuel := 1128) (low := (-99)) block114 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block116 : Certified 1900551 ⟨142070, 1900543, 2, -57⟩ := by
    refine certify (top := 1900550) (fuel := 1141) (low := (-94)) block115 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block117 : Certified 1916935 ⟨143209, 1916921, 4, -59⟩ := by
    refine certify (top := 1916934) (fuel := 1139) (low := (-59)) block116 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block118 : Certified 1933319 ⟨144347, 1933301, 12, -64⟩ := by
    refine certify (top := 1933318) (fuel := 1138) (low := (-74)) block117 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block119 : Certified 1949703 ⟨145480, 1949657, 18, -104⟩ := by
    refine certify (top := 1949702) (fuel := 1133) (low := (-110)) block118 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block120 : Certified 1966087 ⟨146604, 1966079, 30, -92⟩ := by
    refine certify (top := 1966086) (fuel := 1124) (low := (-104)) block119 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block121 : Certified 1982471 ⟨147705, 1982467, 20, -66⟩ := by
    refine certify (top := 1982470) (fuel := 1101) (low := (-99)) block120 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block122 : Certified 1998855 ⟨148857, 1998839, 12, -80⟩ := by
    refine certify (top := 1998854) (fuel := 1152) (low := (-81)) block121 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block123 : Certified 2015239 ⟨150004, 2015213, 10, -81⟩ := by
    refine certify (top := 2015238) (fuel := 1147) (low := (-93)) block122 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block124 : Certified 2031623 ⟨151127, 2031611, 12, -78⟩ := by
    refine certify (top := 2031622) (fuel := 1123) (low := (-104)) block123 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block125 : Certified 2048007 ⟨152252, 2048003, 10, -105⟩ := by
    refine certify (top := 2048006) (fuel := 1125) (low := (-106)) block124 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block126 : Certified 2064391 ⟨153384, 2064389, 10, -113⟩ := by
    refine certify (top := 2064390) (fuel := 1132) (low := (-116)) block125 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block127 : Certified 2080775 ⟨154498, 2080763, 4, -90⟩ := by
    refine certify (top := 2080774) (fuel := 1114) (low := (-117)) block126 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block128 : Certified 2097159 ⟨155610, 2097143, 10, -121⟩ := by
    refine certify (top := 2097158) (fuel := 1112) (low := (-128)) block127 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block129 : Certified 2113543 ⟨156741, 2113523, 10, -140⟩ := by
    refine certify (top := 2113542) (fuel := 1131) (low := (-155)) block128 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block130 : Certified 2129927 ⟨157879, 2129903, 12, -132⟩ := by
    refine certify (top := 2129926) (fuel := 1138) (low := (-142)) block129 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block131 : Certified 2146311 ⟨159005, 2146307, 4, -111⟩ := by
    refine certify (top := 2146310) (fuel := 1126) (low := (-143)) block130 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block132 : Certified 2162695 ⟨160143, 2162681, 18, -143⟩ := by
    refine certify (top := 2162694) (fuel := 1138) (low := (-145)) block131 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block133 : Certified 2179079 ⟨161260, 2179063, 14, -141⟩ := by
    refine certify (top := 2179078) (fuel := 1117) (low := (-164)) block132 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block134 : Certified 2195463 ⟨162373, 2195461, 18, -117⟩ := by
    refine certify (top := 2195462) (fuel := 1113) (low := (-148)) block133 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block135 : Certified 2211847 ⟨163487, 2211821, 4, -102⟩ := by
    refine certify (top := 2211846) (fuel := 1114) (low := (-127)) block134 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block136 : Certified 2228231 ⟨164597, 2228221, 12, -121⟩ := by
    refine certify (top := 2228230) (fuel := 1110) (low := (-125)) block135 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block137 : Certified 2244615 ⟨165704, 2244611, 22, -141⟩ := by
    refine certify (top := 2244614) (fuel := 1107) (low := (-150)) block136 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block138 : Certified 2260999 ⟨166848, 2260967, 6, -155⟩ := by
    refine certify (top := 2260998) (fuel := 1144) (low := (-161)) block137 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block139 : Certified 2277383 ⟨167986, 2277377, 10, -171⟩ := by
    refine certify (top := 2277382) (fuel := 1138) (low := (-183)) block138 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block140 : Certified 2293767 ⟨169083, 2293757, 6, -169⟩ := by
    refine certify (top := 2293766) (fuel := 1097) (low := (-176)) block139 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block141 : Certified 2310151 ⟨170207, 2310137, 30, -164⟩ := by
    refine certify (top := 2310150) (fuel := 1124) (low := (-181)) block140 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block142 : Certified 2326535 ⟨171291, 2326517, 10, -133⟩ := by
    refine certify (top := 2326534) (fuel := 1084) (low := (-170)) block141 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block143 : Certified 2342919 ⟨172409, 2342869, 30, -113⟩ := by
    refine certify (top := 2342918) (fuel := 1118) (low := (-137)) block142 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block144 : Certified 2359303 ⟨173513, 2359267, 6, -143⟩ := by
    refine certify (top := 2359302) (fuel := 1104) (low := (-151)) block143 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block145 : Certified 2375687 ⟨174620, 2375671, 30, -145⟩ := by
    refine certify (top := 2375686) (fuel := 1107) (low := (-149)) block144 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block146 : Certified 2392071 ⟨175761, 2392067, 10, -134⟩ := by
    refine certify (top := 2392070) (fuel := 1141) (low := (-151)) block145 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block147 : Certified 2408455 ⟨176860, 2408437, 6, -137⟩ := by
    refine certify (top := 2408454) (fuel := 1099) (low := (-146)) block146 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block148 : Certified 2424839 ⟨177974, 2424833, 6, -129⟩ := by
    refine certify (top := 2424838) (fuel := 1114) (low := (-142)) block147 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block149 : Certified 2441223 ⟨179082, 2441221, 12, -150⟩ := by
    refine certify (top := 2441222) (fuel := 1108) (low := (-160)) block148 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block150 : Certified 2457607 ⟨180196, 2457569, 6, -137⟩ := by
    refine certify (top := 2457606) (fuel := 1114) (low := (-156)) block149 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block151 : Certified 2473991 ⟨181310, 2473979, 12, -157⟩ := by
    refine certify (top := 2473990) (fuel := 1114) (low := (-164)) block150 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block152 : Certified 2490375 ⟨182419, 2490337, 8, -191⟩ := by
    refine certify (top := 2490374) (fuel := 1109) (low := (-193)) block151 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block153 : Certified 2506759 ⟨183535, 2506729, 6, -232⟩ := by
    refine certify (top := 2506758) (fuel := 1116) (low := (-234)) block152 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block154 : Certified 2523143 ⟨184634, 2523139, 6, -239⟩ := by
    refine certify (top := 2523142) (fuel := 1099) (low := (-251)) block153 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block155 : Certified 2539527 ⟨185765, 2539519, 6, -242⟩ := by
    refine certify (top := 2539526) (fuel := 1131) (low := (-251)) block154 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block156 : Certified 2555911 ⟨186865, 2555897, 4, -212⟩ := by
    refine certify (top := 2555910) (fuel := 1100) (low := (-245)) block155 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block157 : Certified 2572295 ⟨187974, 2572289, 10, -242⟩ := by
    refine certify (top := 2572294) (fuel := 1109) (low := (-247)) block156 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block158 : Certified 2588679 ⟨189110, 2588671, 2, -253⟩ := by
    refine certify (top := 2588678) (fuel := 1136) (low := (-267)) block157 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block159 : Certified 2605063 ⟨190209, 2605039, 18, -243⟩ := by
    refine certify (top := 2605062) (fuel := 1099) (low := (-255)) block158 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block160 : Certified 2621447 ⟨191307, 2621431, 44, -277⟩ := by
    refine certify (top := 2621446) (fuel := 1098) (low := (-283)) block159 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block161 : Certified 2631531 ⟨191999, 2631529, 2, -303⟩ := by
    refine certify (top := 2631530) (fuel := 692) (low := (-303)) block160 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  exact block161

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma blocksTo272 (block161 : Certified 2631531 ⟨191999, 2631529, 2, -303⟩) :
    Certified 4440071 ⟨312001, 4440067, 18, 180⟩ := by
  have block162 : Certified 2637831 ⟨192425, 2637799, 2, -295⟩ := by
    refine certify (top := 2637830) (fuel := 426) (low := (-303)) block161 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block163 : Certified 2654215 ⟨193541, 2654213, 4, -291⟩ := by
    refine certify (top := 2654214) (fuel := 1116) (low := (-300)) block162 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block164 : Certified 2670599 ⟨194641, 2670589, 18, -274⟩ := by
    refine certify (top := 2670598) (fuel := 1100) (low := (-302)) block163 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block165 : Certified 2686983 ⟨195746, 2686979, 6, -245⟩ := by
    refine certify (top := 2686982) (fuel := 1105) (low := (-276)) block164 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block166 : Certified 2703367 ⟨196860, 2703347, 6, -231⟩ := by
    refine certify (top := 2703366) (fuel := 1114) (low := (-250)) block165 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block167 : Certified 2719751 ⟨198007, 2719747, 6, -235⟩ := by
    refine certify (top := 2719750) (fuel := 1147) (low := (-238)) block166 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block168 : Certified 2736135 ⟨199062, 2736131, 42, -211⟩ := by
    refine certify (top := 2736134) (fuel := 1055) (low := (-238)) block167 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block169 : Certified 2752519 ⟨200168, 2752517, 4, -235⟩ := by
    refine certify (top := 2752518) (fuel := 1106) (low := (-235)) block168 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block170 : Certified 2768903 ⟨201277, 2768897, 4, -252⟩ := by
    refine certify (top := 2768902) (fuel := 1109) (low := (-256)) block169 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block171 : Certified 2785287 ⟨202375, 2785273, 12, -244⟩ := by
    refine certify (top := 2785286) (fuel := 1098) (low := (-256)) block170 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block172 : Certified 2801671 ⟨203469, 2801641, 20, -208⟩ := by
    refine certify (top := 2801670) (fuel := 1094) (low := (-245)) block171 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block173 : Certified 2818055 ⟨204612, 2818043, 10, -217⟩ := by
    refine certify (top := 2818054) (fuel := 1143) (low := (-235)) block172 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block174 : Certified 2834439 ⟨205730, 2834417, 4, -228⟩ := by
    refine certify (top := 2834438) (fuel := 1118) (low := (-233)) block173 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block175 : Certified 2850823 ⟨206842, 2850811, 14, -232⟩ := by
    refine certify (top := 2850822) (fuel := 1112) (low := (-243)) block174 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block176 : Certified 2867207 ⟨207936, 2867107, 8, -253⟩ := by
    refine certify (top := 2867206) (fuel := 1094) (low := (-263)) block175 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block177 : Certified 2883591 ⟨209013, 2883577, 14, -250⟩ := by
    refine certify (top := 2883590) (fuel := 1077) (low := (-261)) block176 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block178 : Certified 2899975 ⟨210105, 2899943, 12, -238⟩ := by
    refine certify (top := 2899974) (fuel := 1092) (low := (-250)) block177 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block179 : Certified 2916359 ⟨211204, 2916343, 6, -249⟩ := by
    refine certify (top := 2916358) (fuel := 1099) (low := (-255)) block178 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block180 : Certified 2932743 ⟨212304, 2932711, 8, -234⟩ := by
    refine certify (top := 2932742) (fuel := 1100) (low := (-257)) block179 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block181 : Certified 2949127 ⟨213389, 2949119, 6, -232⟩ := by
    refine certify (top := 2949126) (fuel := 1085) (low := (-251)) block180 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block182 : Certified 2965511 ⟨214491, 2965499, 16, -237⟩ := by
    refine certify (top := 2965510) (fuel := 1102) (low := (-238)) block181 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block183 : Certified 2981895 ⟨215593, 2981887, 14, -237⟩ := by
    refine certify (top := 2981894) (fuel := 1102) (low := (-242)) block182 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block184 : Certified 2998279 ⟨216702, 2998253, 10, -222⟩ := by
    refine certify (top := 2998278) (fuel := 1109) (low := (-247)) block183 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block185 : Certified 3014663 ⟨217807, 3014659, 6, -220⟩ := by
    refine certify (top := 3014662) (fuel := 1105) (low := (-231)) block184 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block186 : Certified 3031047 ⟨218882, 3031043, 12, -218⟩ := by
    refine certify (top := 3031046) (fuel := 1075) (low := (-240)) block185 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block187 : Certified 3047431 ⟨219972, 3047423, 4, -196⟩ := by
    refine certify (top := 3047430) (fuel := 1090) (low := (-219)) block186 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block188 : Certified 3063815 ⟨221050, 3063803, 4, -185⟩ := by
    refine certify (top := 3063814) (fuel := 1078) (low := (-200)) block187 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block189 : Certified 3080199 ⟨222164, 3080167, 8, -180⟩ := by
    refine certify (top := 3080198) (fuel := 1114) (low := (-198)) block188 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block190 : Certified 3096583 ⟨223283, 3096571, 18, -205⟩ := by
    refine certify (top := 3096582) (fuel := 1119) (low := (-214)) block189 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block191 : Certified 3112967 ⟨224357, 3112943, 10, -200⟩ := by
    refine certify (top := 3112966) (fuel := 1074) (low := (-207)) block190 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block192 : Certified 3129351 ⟨225463, 3129323, 34, -188⟩ := by
    refine certify (top := 3129350) (fuel := 1106) (low := (-207)) block191 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block193 : Certified 3145735 ⟨226548, 3145721, 10, -194⟩ := by
    refine certify (top := 3145734) (fuel := 1085) (low := (-204)) block192 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block194 : Certified 3162119 ⟨227640, 3162101, 34, -189⟩ := by
    refine certify (top := 3162118) (fuel := 1092) (low := (-203)) block193 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block195 : Certified 3178503 ⟨228754, 3178499, 10, -164⟩ := by
    refine certify (top := 3178502) (fuel := 1114) (low := (-203)) block194 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block196 : Certified 3194887 ⟨229861, 3194881, 2, -165⟩ := by
    refine certify (top := 3194886) (fuel := 1107) (low := (-177)) block195 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block197 : Certified 3211271 ⟨230983, 3211213, 6, -144⟩ := by
    refine certify (top := 3211270) (fuel := 1122) (low := (-167)) block196 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block198 : Certified 3227655 ⟨232076, 3227641, 2, -166⟩ := by
    refine certify (top := 3227654) (fuel := 1093) (low := (-172)) block197 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block199 : Certified 3244039 ⟨233181, 3244013, 4, -198⟩ := by
    refine certify (top := 3244038) (fuel := 1105) (low := (-198)) block198 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block200 : Certified 3260423 ⟨234274, 3260417, 10, -196⟩ := by
    refine certify (top := 3260422) (fuel := 1093) (low := (-205)) block199 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block201 : Certified 3276807 ⟨235370, 3276803, 4, -203⟩ := by
    refine certify (top := 3276806) (fuel := 1096) (low := (-210)) block200 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block202 : Certified 3293191 ⟨236465, 3293183, 6, -180⟩ := by
    refine certify (top := 3293190) (fuel := 1095) (low := (-203)) block201 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block203 : Certified 3309575 ⟨237544, 3309571, 8, -168⟩ := by
    refine certify (top := 3309574) (fuel := 1079) (low := (-180)) block202 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block204 : Certified 3325959 ⟨238636, 3325957, 14, -182⟩ := by
    refine certify (top := 3325958) (fuel := 1092) (low := (-188)) block203 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block205 : Certified 3342343 ⟨239725, 3342341, 10, -150⟩ := by
    refine certify (top := 3342342) (fuel := 1089) (low := (-191)) block204 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block206 : Certified 3358727 ⟨240777, 3358723, 20, -157⟩ := by
    refine certify (top := 3358726) (fuel := 1052) (low := (-162)) block205 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block207 : Certified 3375111 ⟨241873, 3375109, 26, -141⟩ := by
    refine certify (top := 3375110) (fuel := 1096) (low := (-159)) block206 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block208 : Certified 3391495 ⟨242977, 3391489, 12, -177⟩ := by
    refine certify (top := 3391494) (fuel := 1104) (low := (-183)) block207 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block209 : Certified 3407879 ⟨244068, 3407857, 6, -186⟩ := by
    refine certify (top := 3407878) (fuel := 1091) (low := (-197)) block208 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block210 : Certified 3424263 ⟨245167, 3424261, 12, -185⟩ := by
    refine certify (top := 3424262) (fuel := 1099) (low := (-200)) block209 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block211 : Certified 3440647 ⟨246281, 3440627, 6, -165⟩ := by
    refine certify (top := 3440646) (fuel := 1114) (low := (-188)) block210 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block212 : Certified 3457031 ⟨247364, 3457019, 12, -141⟩ := by
    refine certify (top := 3457030) (fuel := 1083) (low := (-165)) block211 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block213 : Certified 3473415 ⟨248428, 3473399, 16, -144⟩ := by
    refine certify (top := 3473414) (fuel := 1064) (low := (-150)) block212 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block214 : Certified 3489799 ⟨249467, 3489793, 12, -132⟩ := by
    refine certify (top := 3489798) (fuel := 1039) (low := (-153)) block213 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block215 : Certified 3506183 ⟨250562, 3506179, 8, -132⟩ := by
    refine certify (top := 3506182) (fuel := 1095) (low := (-143)) block214 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block216 : Certified 3522567 ⟨251627, 3522559, 8, -147⟩ := by
    refine certify (top := 3522566) (fuel := 1065) (low := (-151)) block215 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block217 : Certified 3538951 ⟨252687, 3538949, 16, -125⟩ := by
    refine certify (top := 3538950) (fuel := 1060) (low := (-147)) block216 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block218 : Certified 3555335 ⟨253763, 3555311, 42, -113⟩ := by
    refine certify (top := 3555334) (fuel := 1076) (low := (-131)) block217 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block219 : Certified 3571719 ⟨254866, 3571699, 18, -94⟩ := by
    refine certify (top := 3571718) (fuel := 1103) (low := (-124)) block218 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block220 : Certified 3588103 ⟨255943, 3588097, 20, -70⟩ := by
    refine certify (top := 3588102) (fuel := 1077) (low := (-110)) block219 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block221 : Certified 3604487 ⟨257024, 3604481, 30, -25⟩ := by
    refine certify (top := 3604486) (fuel := 1081) (low := (-71)) block220 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block222 : Certified 3620871 ⟨258141, 3620843, 4, -14⟩ := by
    refine certify (top := 3620870) (fuel := 1117) (low := (-30)) block221 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block223 : Certified 3637255 ⟨259243, 3637223, 6, -10⟩ := by
    refine certify (top := 3637254) (fuel := 1102) (low := (-19)) block222 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block224 : Certified 3653639 ⟨260284, 3653603, 4, -24⟩ := by
    refine certify (top := 3653638) (fuel := 1041) (low := (-39)) block223 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block225 : Certified 3670023 ⟨261377, 3670013, 12, -3⟩ := by
    refine certify (top := 3670022) (fuel := 1093) (low := (-25)) block224 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block226 : Certified 3686407 ⟨262479, 3686401, 14, -13⟩ := by
    refine certify (top := 3686406) (fuel := 1102) (low := (-17)) block225 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block227 : Certified 3702791 ⟨263581, 3702757, 60, 2⟩ := by
    refine certify (top := 3702790) (fuel := 1102) (low := (-23)) block226 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block228 : Certified 3719175 ⟨264660, 3719167, 6, -20⟩ := by
    refine certify (top := 3719174) (fuel := 1079) (low := (-33)) block227 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block229 : Certified 3735559 ⟨265772, 3735553, 6, -17⟩ := by
    refine certify (top := 3735558) (fuel := 1112) (low := (-33)) block228 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block230 : Certified 3751943 ⟨266855, 3751919, 12, -13⟩ := by
    refine certify (top := 3751942) (fuel := 1083) (low := (-23)) block229 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block231 : Certified 3768327 ⟨267907, 3768311, 4, -22⟩ := by
    refine certify (top := 3768326) (fuel := 1052) (low := (-22)) block230 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block232 : Certified 3784711 ⟨268983, 3784691, 4, 4⟩ := by
    refine certify (top := 3784710) (fuel := 1076) (low := (-24)) block231 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block233 : Certified 3801095 ⟨270054, 3801073, 6, 48⟩ := by
    refine certify (top := 3801094) (fuel := 1071) (low := (1)) block232 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block234 : Certified 3817479 ⟨271157, 3817447, 50, 38⟩ := by
    refine certify (top := 3817478) (fuel := 1103) (low := (32)) block233 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block235 : Certified 3833863 ⟨272243, 3833833, 56, 53⟩ := by
    refine certify (top := 3833862) (fuel := 1086) (low := (21)) block234 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block236 : Certified 3850247 ⟨273336, 3850241, 4, 61⟩ := by
    refine certify (top := 3850246) (fuel := 1093) (low := (48)) block235 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block237 : Certified 3866631 ⟨274394, 3866627, 4, 44⟩ := by
    refine certify (top := 3866630) (fuel := 1058) (low := (41)) block236 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block238 : Certified 3883015 ⟨275466, 3883001, 42, 34⟩ := by
    refine certify (top := 3883014) (fuel := 1072) (low := (29)) block237 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block239 : Certified 3899399 ⟨276569, 3899383, 2, 27⟩ := by
    refine certify (top := 3899398) (fuel := 1103) (low := (20)) block238 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block240 : Certified 3915783 ⟨277639, 3915781, 20, 42⟩ := by
    refine certify (top := 3915782) (fuel := 1070) (low := (15)) block239 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block241 : Certified 3932167 ⟨278736, 3932153, 6, 18⟩ := by
    refine certify (top := 3932166) (fuel := 1097) (low := (12)) block240 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block242 : Certified 3948551 ⟨279821, 3948547, 6, 23⟩ := by
    refine certify (top := 3948550) (fuel := 1085) (low := (16)) block241 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block243 : Certified 3964935 ⟨280881, 3964913, 6, 36⟩ := by
    refine certify (top := 3964934) (fuel := 1060) (low := (18)) block242 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block244 : Certified 3981319 ⟨281954, 3981301, 48, 59⟩ := by
    refine certify (top := 3981318) (fuel := 1073) (low := (29)) block243 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block245 : Certified 3997703 ⟨282991, 3997673, 24, 57⟩ := by
    refine certify (top := 3997702) (fuel := 1037) (low := (46)) block244 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block246 : Certified 4014087 ⟨284072, 4014071, 18, 59⟩ := by
    refine certify (top := 4014086) (fuel := 1081) (low := (46)) block245 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block247 : Certified 4030471 ⟨285162, 4030469, 6, 65⟩ := by
    refine certify (top := 4030470) (fuel := 1090) (low := (36)) block246 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block248 : Certified 4046855 ⟨286284, 4046851, 2, 77⟩ := by
    refine certify (top := 4046854) (fuel := 1122) (low := (60)) block247 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block249 : Certified 4063239 ⟨287346, 4063237, 20, 127⟩ := by
    refine certify (top := 4063238) (fuel := 1062) (low := (76)) block248 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block250 : Certified 4079623 ⟨288429, 4079617, 44, 139⟩ := by
    refine certify (top := 4079622) (fuel := 1083) (low := (115)) block249 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block251 : Certified 4096007 ⟨289510, 4095991, 12, 134⟩ := by
    refine certify (top := 4096006) (fuel := 1081) (low := (127)) block250 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block252 : Certified 4112391 ⟨290593, 4112371, 8, 130⟩ := by
    refine certify (top := 4112390) (fuel := 1083) (low := (119)) block251 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block253 : Certified 4128775 ⟨291639, 4128767, 4, 93⟩ := by
    refine certify (top := 4128774) (fuel := 1046) (low := (87)) block252 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block254 : Certified 4145159 ⟨292689, 4145117, 6, 93⟩ := by
    refine certify (top := 4145158) (fuel := 1050) (low := (80)) block253 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block255 : Certified 4161543 ⟨293777, 4161539, 12, 103⟩ := by
    refine certify (top := 4161542) (fuel := 1088) (low := (81)) block254 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block256 : Certified 4177927 ⟨294846, 4177913, 4, 122⟩ := by
    refine certify (top := 4177926) (fuel := 1069) (low := (95)) block255 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block257 : Certified 4194311 ⟨295946, 4194301, 14, 122⟩ := by
    refine certify (top := 4194310) (fuel := 1100) (low := (119)) block256 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block258 : Certified 4210695 ⟨297032, 4210693, 26, 130⟩ := by
    refine certify (top := 4210694) (fuel := 1086) (low := (115)) block257 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block259 : Certified 4227079 ⟨298101, 4227077, 16, 103⟩ := by
    refine certify (top := 4227078) (fuel := 1069) (low := (98)) block258 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block260 : Certified 4243463 ⟨299160, 4243453, 14, 131⟩ := by
    refine certify (top := 4243462) (fuel := 1059) (low := (100)) block259 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block261 : Certified 4259847 ⟨300235, 4259837, 4, 138⟩ := by
    refine certify (top := 4259846) (fuel := 1075) (low := (131)) block260 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block262 : Certified 4276231 ⟨301297, 4276213, 2, 160⟩ := by
    refine certify (top := 4276230) (fuel := 1062) (low := (137)) block261 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block263 : Certified 4292615 ⟨302351, 4292611, 14, 174⟩ := by
    refine certify (top := 4292614) (fuel := 1054) (low := (145)) block262 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block264 : Certified 4308999 ⟨303420, 4308989, 28, 160⟩ := by
    refine certify (top := 4308998) (fuel := 1069) (low := (146)) block263 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block265 : Certified 4325383 ⟨304472, 4325359, 8, 167⟩ := by
    refine certify (top := 4325382) (fuel := 1052) (low := (151)) block264 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block266 : Certified 4341767 ⟨305562, 4341763, 66, 176⟩ := by
    refine certify (top := 4341766) (fuel := 1090) (low := (159)) block265 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block267 : Certified 4358151 ⟨306606, 4358143, 2, 199⟩ := by
    refine certify (top := 4358150) (fuel := 1044) (low := (175)) block266 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block268 : Certified 4374535 ⟨307696, 4374527, 6, 196⟩ := by
    refine certify (top := 4374534) (fuel := 1090) (low := (192)) block267 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block269 : Certified 4390919 ⟨308757, 4390909, 20, 184⟩ := by
    refine certify (top := 4390918) (fuel := 1061) (low := (182)) block268 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block270 : Certified 4407303 ⟨309806, 4407289, 2, 186⟩ := by
    refine certify (top := 4407302) (fuel := 1049) (low := (176)) block269 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block271 : Certified 4423687 ⟨310902, 4423681, 8, 211⟩ := by
    refine certify (top := 4423686) (fuel := 1096) (low := (185)) block270 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block272 : Certified 4440071 ⟨312001, 4440067, 18, 180⟩ := by
    refine certify (top := 4440070) (fuel := 1099) (low := (179)) block271 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  exact block272

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma blocksTo384 (block272 : Certified 4440071 ⟨312001, 4440067, 18, 180⟩) :
    Certified 6275079 ⟨430437, 6275077, 24, 343⟩ := by
  have block273 : Certified 4456455 ⟨313086, 4456453, 2, 211⟩ := by
    refine certify (top := 4456454) (fuel := 1085) (low := (172)) block272 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block274 : Certified 4472839 ⟨314160, 4472827, 6, 231⟩ := by
    refine certify (top := 4472838) (fuel := 1074) (low := (208)) block273 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block275 : Certified 4489223 ⟨315259, 4489193, 4, 247⟩ := by
    refine certify (top := 4489222) (fuel := 1099) (low := (230)) block274 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block276 : Certified 4505607 ⟨316323, 4505597, 4, 269⟩ := by
    refine certify (top := 4505606) (fuel := 1064) (low := (245)) block275 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block277 : Certified 4521991 ⟨317367, 4521977, 4, 254⟩ := by
    refine certify (top := 4521990) (fuel := 1044) (low := (229)) block276 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block278 : Certified 4538375 ⟨318407, 4538333, 4, 234⟩ := by
    refine certify (top := 4538374) (fuel := 1040) (low := (231)) block277 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block279 : Certified 4554759 ⟨319492, 4554751, 2, 239⟩ := by
    refine certify (top := 4554758) (fuel := 1085) (low := (231)) block278 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block280 : Certified 4571143 ⟨320568, 4571107, 6, 218⟩ := by
    refine certify (top := 4571142) (fuel := 1076) (low := (218)) block279 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block281 : Certified 4587527 ⟨321633, 4587503, 6, 242⟩ := by
    refine certify (top := 4587526) (fuel := 1065) (low := (218)) block280 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block282 : Certified 4603911 ⟨322698, 4603901, 4, 246⟩ := by
    refine certify (top := 4603910) (fuel := 1065) (low := (234)) block281 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block283 : Certified 4620295 ⟨323777, 4620289, 6, 230⟩ := by
    refine certify (top := 4620294) (fuel := 1079) (low := (227)) block282 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block284 : Certified 4636679 ⟨324835, 4636669, 6, 266⟩ := by
    refine certify (top := 4636678) (fuel := 1058) (low := (225)) block283 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block285 : Certified 4653063 ⟨325892, 4653059, 18, 272⟩ := by
    refine certify (top := 4653062) (fuel := 1057) (low := (261)) block284 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block286 : Certified 4669447 ⟨326951, 4669429, 18, 308⟩ := by
    refine certify (top := 4669446) (fuel := 1059) (low := (270)) block285 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block287 : Certified 4685831 ⟨328041, 4685827, 18, 315⟩ := by
    refine certify (top := 4685830) (fuel := 1090) (low := (302)) block286 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block288 : Certified 4702215 ⟨329116, 4702211, 4, 263⟩ := by
    refine certify (top := 4702214) (fuel := 1075) (low := (260)) block287 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block289 : Certified 4718599 ⟨330176, 4718579, 10, 273⟩ := by
    refine certify (top := 4718598) (fuel := 1060) (low := (261)) block288 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block290 : Certified 4734983 ⟨331257, 4734979, 30, 269⟩ := by
    refine certify (top := 4734982) (fuel := 1081) (low := (264)) block289 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block291 : Certified 4751367 ⟨332308, 4751359, 26, 276⟩ := by
    refine certify (top := 4751366) (fuel := 1051) (low := (262)) block290 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block292 : Certified 4767751 ⟨333367, 4767673, 12, 286⟩ := by
    refine certify (top := 4767750) (fuel := 1059) (low := (266)) block291 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block293 : Certified 4784135 ⟨334420, 4784107, 14, 271⟩ := by
    refine certify (top := 4784134) (fuel := 1053) (low := (254)) block292 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block294 : Certified 4800519 ⟨335470, 4800487, 36, 249⟩ := by
    refine certify (top := 4800518) (fuel := 1050) (low := (244)) block293 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block295 : Certified 4816903 ⟨336537, 4816901, 4, 252⟩ := by
    refine certify (top := 4816902) (fuel := 1067) (low := (244)) block294 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block296 : Certified 4833287 ⟨337599, 4833271, 24, 267⟩ := by
    refine certify (top := 4833286) (fuel := 1062) (low := (252)) block295 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block297 : Certified 4849671 ⟨338676, 4849651, 12, 237⟩ := by
    refine certify (top := 4849670) (fuel := 1077) (low := (230)) block296 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block298 : Certified 4866055 ⟨339741, 4866049, 2, 235⟩ := by
    refine certify (top := 4866054) (fuel := 1065) (low := (221)) block297 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block299 : Certified 4882439 ⟨340814, 4882433, 4, 206⟩ := by
    refine certify (top := 4882438) (fuel := 1073) (low := (203)) block298 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block300 : Certified 4898823 ⟨341912, 4898821, 2, 180⟩ := by
    refine certify (top := 4898822) (fuel := 1098) (low := (180)) block299 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block301 : Certified 4915207 ⟨342977, 4915171, 18, 177⟩ := by
    refine certify (top := 4915206) (fuel := 1065) (low := (170)) block300 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block302 : Certified 4931591 ⟨344032, 4931587, 26, 161⟩ := by
    refine certify (top := 4931590) (fuel := 1055) (low := (160)) block301 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block303 : Certified 4947975 ⟨345105, 4947959, 10, 133⟩ := by
    refine certify (top := 4947974) (fuel := 1073) (low := (131)) block302 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block304 : Certified 4964359 ⟨346173, 4964341, 24, 117⟩ := by
    refine certify (top := 4964358) (fuel := 1068) (low := (105)) block303 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block305 : Certified 4980743 ⟨347258, 4980727, 36, 83⟩ := by
    refine certify (top := 4980742) (fuel := 1085) (low := (79)) block304 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block306 : Certified 4997127 ⟨348325, 4997119, 18, 75⟩ := by
    refine certify (top := 4997126) (fuel := 1067) (low := (69)) block305 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block307 : Certified 5013511 ⟨349372, 5013479, 22, 102⟩ := by
    refine certify (top := 5013510) (fuel := 1047) (low := (73)) block306 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block308 : Certified 5029895 ⟨350443, 5029837, 6, 108⟩ := by
    refine certify (top := 5029894) (fuel := 1071) (low := (80)) block307 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block309 : Certified 5046279 ⟨351487, 5046277, 18, 108⟩ := by
    refine certify (top := 5046278) (fuel := 1044) (low := (94)) block308 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block310 : Certified 5062663 ⟨352552, 5062661, 12, 101⟩ := by
    refine certify (top := 5062662) (fuel := 1065) (low := (94)) block309 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block311 : Certified 5079047 ⟨353609, 5079037, 44, 94⟩ := by
    refine certify (top := 5079046) (fuel := 1057) (low := (77)) block310 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block312 : Certified 5095431 ⟨354678, 5095429, 26, 110⟩ := by
    refine certify (top := 5095430) (fuel := 1069) (low := (91)) block311 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block313 : Certified 5111815 ⟨355719, 5111791, 30, 139⟩ := by
    refine certify (top := 5111814) (fuel := 1041) (low := (107)) block312 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block314 : Certified 5128199 ⟨356780, 5128153, 90, 177⟩ := by
    refine certify (top := 5128198) (fuel := 1061) (low := (139)) block313 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block315 : Certified 5144583 ⟨357853, 5144569, 2, 173⟩ := by
    refine certify (top := 5144582) (fuel := 1073) (low := (164)) block314 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block316 : Certified 5160967 ⟨358906, 5160959, 18, 165⟩ := by
    refine certify (top := 5160966) (fuel := 1053) (low := (154)) block315 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block317 : Certified 5177351 ⟨359951, 5177339, 12, 180⟩ := by
    refine certify (top := 5177350) (fuel := 1045) (low := (161)) block316 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block318 : Certified 5193735 ⟨360995, 5193733, 14, 182⟩ := by
    refine certify (top := 5193734) (fuel := 1044) (low := (171)) block317 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block319 : Certified 5210119 ⟨362074, 5210099, 12, 194⟩ := by
    refine certify (top := 5210118) (fuel := 1079) (low := (179)) block318 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block320 : Certified 5226503 ⟨363139, 5226491, 12, 189⟩ := by
    refine certify (top := 5226502) (fuel := 1065) (low := (170)) block319 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block321 : Certified 5242887 ⟨364195, 5242883, 6, 182⟩ := by
    refine certify (top := 5242886) (fuel := 1056) (low := (170)) block320 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block322 : Certified 5259271 ⟨365268, 5259269, 6, 167⟩ := by
    refine certify (top := 5259270) (fuel := 1073) (low := (164)) block321 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block323 : Certified 5275655 ⟨366337, 5275639, 56, 149⟩ := by
    refine certify (top := 5275654) (fuel := 1069) (low := (144)) block322 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block324 : Certified 5292039 ⟨367389, 5292031, 14, 159⟩ := by
    refine certify (top := 5292038) (fuel := 1052) (low := (143)) block323 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block325 : Certified 5308423 ⟨368456, 5308417, 38, 145⟩ := by
    refine certify (top := 5308422) (fuel := 1067) (low := (136)) block324 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block326 : Certified 5324807 ⟨369492, 5324801, 12, 144⟩ := by
    refine certify (top := 5324806) (fuel := 1036) (low := (124)) block325 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block327 : Certified 5341191 ⟨370564, 5341187, 10, 140⟩ := by
    refine certify (top := 5341190) (fuel := 1072) (low := (132)) block326 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block328 : Certified 5357575 ⟨371616, 5357557, 20, 176⟩ := by
    refine certify (top := 5357574) (fuel := 1052) (low := (140)) block327 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block329 : Certified 5373959 ⟨372662, 5373931, 8, 174⟩ := by
    refine certify (top := 5373958) (fuel := 1046) (low := (165)) block328 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block330 : Certified 5390343 ⟨373744, 5390327, 4, 156⟩ := by
    refine certify (top := 5390342) (fuel := 1082) (low := (152)) block329 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block331 : Certified 5406727 ⟨374777, 5406719, 12, 157⟩ := by
    refine certify (top := 5406726) (fuel := 1033) (low := (147)) block330 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block332 : Certified 5423111 ⟨375839, 5423071, 14, 127⟩ := by
    refine certify (top := 5423110) (fuel := 1062) (low := (124)) block331 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block333 : Certified 5439495 ⟨376902, 5439479, 16, 132⟩ := by
    refine certify (top := 5439494) (fuel := 1063) (low := (126)) block332 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block334 : Certified 5455879 ⟨377956, 5455867, 8, 151⟩ := by
    refine certify (top := 5455878) (fuel := 1054) (low := (127)) block333 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block335 : Certified 5472263 ⟨379013, 5472239, 12, 169⟩ := by
    refine certify (top := 5472262) (fuel := 1057) (low := (140)) block334 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block336 : Certified 5488647 ⟨380060, 5488607, 6, 173⟩ := by
    refine certify (top := 5488646) (fuel := 1047) (low := (158)) block335 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block337 : Certified 5505031 ⟨381112, 5505023, 22, 159⟩ := by
    refine certify (top := 5505030) (fuel := 1052) (low := (152)) block336 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block338 : Certified 5521415 ⟨382157, 5521393, 2, 149⟩ := by
    refine certify (top := 5521414) (fuel := 1045) (low := (137)) block337 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block339 : Certified 5537799 ⟨383217, 5537789, 6, 134⟩ := by
    refine certify (top := 5537798) (fuel := 1060) (low := (132)) block338 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block340 : Certified 5554183 ⟨384249, 5554169, 6, 165⟩ := by
    refine certify (top := 5554182) (fuel := 1032) (low := (130)) block339 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block341 : Certified 5570567 ⟨385310, 5570533, 14, 173⟩ := by
    refine certify (top := 5570566) (fuel := 1061) (low := (155)) block340 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block342 : Certified 5586951 ⟨386359, 5586943, 60, 167⟩ := by
    refine certify (top := 5586950) (fuel := 1049) (low := (165)) block341 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block343 : Certified 5603335 ⟨387407, 5603291, 24, 197⟩ := by
    refine certify (top := 5603334) (fuel := 1048) (low := (164)) block342 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block344 : Certified 5619719 ⟨388459, 5619709, 6, 172⟩ := by
    refine certify (top := 5619718) (fuel := 1052) (low := (168)) block343 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block345 : Certified 5636103 ⟨389512, 5636077, 8, 183⟩ := by
    refine certify (top := 5636102) (fuel := 1053) (low := (167)) block344 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block346 : Certified 5652487 ⟨390543, 5652469, 38, 161⟩ := by
    refine certify (top := 5652486) (fuel := 1031) (low := (157)) block345 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block347 : Certified 5668871 ⟨391581, 5668867, 38, 153⟩ := by
    refine certify (top := 5668870) (fuel := 1038) (low := (137)) block346 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block348 : Certified 5685255 ⟨392625, 5685241, 14, 131⟩ := by
    refine certify (top := 5685254) (fuel := 1044) (low := (129)) block347 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block349 : Certified 5701639 ⟨393710, 5701637, 10, 183⟩ := by
    refine certify (top := 5701638) (fuel := 1085) (low := (131)) block348 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block350 : Certified 5718023 ⟨394771, 5717977, 14, 178⟩ := by
    refine certify (top := 5718022) (fuel := 1061) (low := (170)) block349 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block351 : Certified 5734407 ⟨395816, 5734357, 14, 210⟩ := by
    refine certify (top := 5734406) (fuel := 1045) (low := (174)) block350 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block352 : Certified 5750791 ⟨396867, 5750747, 10, 190⟩ := by
    refine certify (top := 5750790) (fuel := 1051) (low := (180)) block351 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block353 : Certified 5767175 ⟨397907, 5767171, 2, 189⟩ := by
    refine certify (top := 5767174) (fuel := 1040) (low := (184)) block352 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block354 : Certified 5783559 ⟨398948, 5783551, 2, 214⟩ := by
    refine certify (top := 5783558) (fuel := 1041) (low := (187)) block353 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block355 : Certified 5799943 ⟨399987, 5799931, 2, 200⟩ := by
    refine certify (top := 5799942) (fuel := 1039) (low := (181)) block354 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block356 : Certified 5816327 ⟨401051, 5816303, 36, 192⟩ := by
    refine certify (top := 5816326) (fuel := 1064) (low := (180)) block355 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block357 : Certified 5832711 ⟨402094, 5832709, 30, 197⟩ := by
    refine certify (top := 5832710) (fuel := 1043) (low := (175)) block356 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block358 : Certified 5849095 ⟨403146, 5849089, 2, 201⟩ := by
    refine certify (top := 5849094) (fuel := 1052) (low := (190)) block357 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block359 : Certified 5865479 ⟨404178, 5865473, 6, 192⟩ := by
    refine certify (top := 5865478) (fuel := 1032) (low := (189)) block358 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block360 : Certified 5881863 ⟨405237, 5881831, 8, 222⟩ := by
    refine certify (top := 5881862) (fuel := 1059) (low := (189)) block359 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block361 : Certified 5898247 ⟨406314, 5898209, 10, 228⟩ := by
    refine certify (top := 5898246) (fuel := 1077) (low := (213)) block360 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block362 : Certified 5914631 ⟨407392, 5914627, 18, 199⟩ := by
    refine certify (top := 5914630) (fuel := 1078) (low := (194)) block361 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block363 : Certified 5931015 ⟨408458, 5930963, 6, 165⟩ := by
    refine certify (top := 5931014) (fuel := 1066) (low := (161)) block362 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block364 : Certified 5947399 ⟨409507, 5947397, 6, 164⟩ := by
    refine certify (top := 5947398) (fuel := 1049) (low := (152)) block363 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block365 : Certified 5963783 ⟨410553, 5963773, 12, 154⟩ := by
    refine certify (top := 5963782) (fuel := 1046) (low := (149)) block364 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block366 : Certified 5980167 ⟨411588, 5980151, 22, 153⟩ := by
    refine certify (top := 5980166) (fuel := 1035) (low := (141)) block365 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block367 : Certified 5996551 ⟨412628, 5996539, 12, 135⟩ := by
    refine certify (top := 5996550) (fuel := 1040) (low := (133)) block366 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block368 : Certified 6012935 ⟨413694, 6012899, 6, 171⟩ := by
    refine certify (top := 6012934) (fuel := 1066) (low := (135)) block367 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block369 : Certified 6029319 ⟨414770, 6029299, 18, 203⟩ := by
    refine certify (top := 6029318) (fuel := 1076) (low := (166)) block368 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block370 : Certified 6045703 ⟨415781, 6045701, 22, 190⟩ := by
    refine certify (top := 6045702) (fuel := 1011) (low := (187)) block369 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block371 : Certified 6062087 ⟨416824, 6062053, 14, 227⟩ := by
    refine certify (top := 6062086) (fuel := 1043) (low := (185)) block370 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block372 : Certified 6078471 ⟨417872, 6078451, 12, 248⟩ := by
    refine certify (top := 6078470) (fuel := 1048) (low := (221)) block371 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block373 : Certified 6094855 ⟨418898, 6094807, 20, 273⟩ := by
    refine certify (top := 6094854) (fuel := 1026) (low := (248)) block372 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block374 : Certified 6111239 ⟨419976, 6111233, 4, 278⟩ := by
    refine certify (top := 6111238) (fuel := 1078) (low := (273)) block373 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block375 : Certified 6127623 ⟨421015, 6127609, 6, 311⟩ := by
    refine certify (top := 6127622) (fuel := 1039) (low := (278)) block374 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block376 : Certified 6144007 ⟨422062, 6144001, 2, 328⟩ := by
    refine certify (top := 6144006) (fuel := 1047) (low := (309)) block375 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block377 : Certified 6160391 ⟨423118, 6160381, 2, 339⟩ := by
    refine certify (top := 6160390) (fuel := 1056) (low := (323)) block376 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block378 : Certified 6176775 ⟨424171, 6176747, 6, 341⟩ := by
    refine certify (top := 6176774) (fuel := 1053) (low := (323)) block377 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block379 : Certified 6193159 ⟨425185, 6193157, 24, 371⟩ := by
    refine certify (top := 6193158) (fuel := 1014) (low := (329)) block378 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block380 : Certified 6209543 ⟨426258, 6209537, 10, 357⟩ := by
    refine certify (top := 6209542) (fuel := 1073) (low := (340)) block379 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block381 : Certified 6225927 ⟨427275, 6225917, 18, 361⟩ := by
    refine certify (top := 6225926) (fuel := 1017) (low := (351)) block380 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block382 : Certified 6242311 ⟨428334, 6242263, 2, 378⟩ := by
    refine certify (top := 6242310) (fuel := 1059) (low := (357)) block381 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block383 : Certified 6258695 ⟨429386, 6258689, 12, 379⟩ := by
    refine certify (top := 6258694) (fuel := 1052) (low := (365)) block382 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block384 : Certified 6275079 ⟨430437, 6275077, 24, 343⟩ := by
    refine certify (top := 6275078) (fuel := 1051) (low := (339)) block383 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  exact block384

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma blocksTo496 (block384 : Certified 6275079 ⟨430437, 6275077, 24, 343⟩) :
    Certified 8110087 ⟨546645, 8110043, 10, 670⟩ := by
  have block385 : Certified 6291463 ⟨431501, 6291449, 12, 332⟩ := by
    refine certify (top := 6291462) (fuel := 1064) (low := (320)) block384 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block386 : Certified 6307847 ⟨432589, 6307841, 10, 308⟩ := by
    refine certify (top := 6307846) (fuel := 1088) (low := (301)) block385 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block387 : Certified 6324231 ⟨433627, 6324223, 20, 334⟩ := by
    refine certify (top := 6324230) (fuel := 1038) (low := (302)) block386 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block388 : Certified 6340615 ⟨434668, 6340597, 24, 335⟩ := by
    refine certify (top := 6340614) (fuel := 1041) (low := (321)) block387 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block389 : Certified 6356999 ⟨435710, 6356983, 2, 346⟩ := by
    refine certify (top := 6356998) (fuel := 1042) (low := (319)) block388 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block390 : Certified 6373383 ⟨436729, 6373363, 26, 329⟩ := by
    refine certify (top := 6373382) (fuel := 1019) (low := (327)) block389 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block391 : Certified 6389767 ⟨437743, 6389749, 8, 298⟩ := by
    refine certify (top := 6389766) (fuel := 1014) (low := (290)) block390 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block392 : Certified 6406151 ⟨438799, 6406123, 12, 308⟩ := by
    refine certify (top := 6406150) (fuel := 1056) (low := (298)) block391 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block393 : Certified 6422535 ⟨439839, 6422531, 12, 309⟩ := by
    refine certify (top := 6422534) (fuel := 1040) (low := (300)) block392 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block394 : Certified 6438919 ⟨440861, 6438911, 18, 350⟩ := by
    refine certify (top := 6438918) (fuel := 1022) (low := (308)) block393 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block395 : Certified 6455303 ⟨441921, 6455297, 34, 358⟩ := by
    refine certify (top := 6455302) (fuel := 1060) (low := (344)) block394 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block396 : Certified 6471687 ⟨442962, 6471677, 10, 369⟩ := by
    refine certify (top := 6471686) (fuel := 1041) (low := (351)) block395 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block397 : Certified 6488071 ⟨443986, 6488023, 20, 354⟩ := by
    refine certify (top := 6488070) (fuel := 1024) (low := (352)) block396 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block398 : Certified 6504455 ⟨445060, 6504419, 18, 374⟩ := by
    refine certify (top := 6504454) (fuel := 1074) (low := (348)) block397 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block399 : Certified 6520839 ⟨446095, 6520837, 6, 335⟩ := by
    refine certify (top := 6520838) (fuel := 1035) (low := (328)) block398 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block400 : Certified 6537223 ⟨447139, 6537217, 6, 340⟩ := by
    refine certify (top := 6537222) (fuel := 1044) (low := (327)) block399 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block401 : Certified 6553607 ⟨448181, 6553577, 6, 317⟩ := by
    refine certify (top := 6553606) (fuel := 1042) (low := (314)) block400 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block402 : Certified 6569991 ⟨449226, 6569987, 16, 312⟩ := by
    refine certify (top := 6569990) (fuel := 1045) (low := (308)) block401 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block403 : Certified 6586375 ⟨450297, 6586373, 16, 307⟩ := by
    refine certify (top := 6586374) (fuel := 1071) (low := (306)) block402 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block404 : Certified 6602759 ⟨451338, 6602753, 16, 312⟩ := by
    refine certify (top := 6602758) (fuel := 1041) (low := (301)) block403 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block405 : Certified 6619143 ⟨452413, 6619141, 2, 326⟩ := by
    refine certify (top := 6619142) (fuel := 1075) (low := (304)) block404 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block406 : Certified 6635527 ⟨453415, 6635521, 8, 357⟩ := by
    refine certify (top := 6635526) (fuel := 1002) (low := (326)) block405 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block407 : Certified 6651911 ⟨454451, 6651907, 50, 387⟩ := by
    refine certify (top := 6651910) (fuel := 1036) (low := (356)) block406 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block408 : Certified 6668295 ⟨455485, 6668273, 4, 401⟩ := by
    refine certify (top := 6668294) (fuel := 1034) (low := (380)) block407 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block409 : Certified 6684679 ⟨456518, 6684677, 4, 389⟩ := by
    refine certify (top := 6684678) (fuel := 1033) (low := (383)) block408 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block410 : Certified 6701063 ⟨457563, 6701039, 10, 390⟩ := by
    refine certify (top := 6701062) (fuel := 1045) (low := (377)) block409 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block411 : Certified 6717447 ⟨458635, 6717433, 6, 370⟩ := by
    refine certify (top := 6717446) (fuel := 1072) (low := (356)) block410 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block412 : Certified 6733831 ⟨459678, 6733823, 6, 363⟩ := by
    refine certify (top := 6733830) (fuel := 1043) (low := (351)) block411 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block413 : Certified 6750215 ⟨460717, 6750209, 6, 348⟩ := by
    refine certify (top := 6750214) (fuel := 1039) (low := (347)) block412 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block414 : Certified 6766599 ⟨461773, 6766583, 4, 350⟩ := by
    refine certify (top := 6766598) (fuel := 1056) (low := (342)) block413 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block415 : Certified 6782983 ⟨462805, 6782977, 8, 370⟩ := by
    refine certify (top := 6782982) (fuel := 1032) (low := (337)) block414 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block416 : Certified 6799367 ⟨463830, 6799363, 20, 381⟩ := by
    refine certify (top := 6799366) (fuel := 1025) (low := (355)) block415 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block417 : Certified 6815751 ⟨464881, 6815749, 8, 396⟩ := by
    refine certify (top := 6815750) (fuel := 1051) (low := (375)) block416 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block418 : Certified 6832135 ⟨465924, 6832103, 4, 379⟩ := by
    refine certify (top := 6832134) (fuel := 1043) (low := (378)) block417 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block419 : Certified 6848519 ⟨466968, 6848509, 26, 391⟩ := by
    refine certify (top := 6848518) (fuel := 1044) (low := (375)) block418 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block420 : Certified 6864903 ⟨468043, 6864881, 28, 389⟩ := by
    refine certify (top := 6864902) (fuel := 1075) (low := (374)) block419 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block421 : Certified 6881287 ⟨469088, 6881269, 6, 370⟩ := by
    refine certify (top := 6881286) (fuel := 1045) (low := (365)) block420 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block422 : Certified 6897671 ⟨470141, 6897659, 16, 392⟩ := by
    refine certify (top := 6897670) (fuel := 1053) (low := (367)) block421 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block423 : Certified 6914055 ⟨471171, 6914021, 18, 409⟩ := by
    refine certify (top := 6914054) (fuel := 1030) (low := (386)) block422 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block424 : Certified 6930439 ⟨472202, 6930431, 22, 395⟩ := by
    refine certify (top := 6930438) (fuel := 1031) (low := (372)) block423 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block425 : Certified 6946823 ⟨473247, 6946817, 4, 390⟩ := by
    refine certify (top := 6946822) (fuel := 1045) (low := (387)) block424 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block426 : Certified 6963207 ⟨474315, 6963199, 20, 365⟩ := by
    refine certify (top := 6963206) (fuel := 1068) (low := (363)) block425 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block427 : Certified 6979591 ⟨475355, 6979579, 6, 345⟩ := by
    refine certify (top := 6979590) (fuel := 1040) (low := (344)) block426 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block428 : Certified 6995975 ⟨476387, 6995957, 6, 368⟩ := by
    refine certify (top := 6995974) (fuel := 1032) (low := (341)) block427 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block429 : Certified 7012359 ⟨477414, 7012337, 4, 351⟩ := by
    refine certify (top := 7012358) (fuel := 1027) (low := (349)) block428 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block430 : Certified 7028743 ⟨478480, 7028741, 22, 371⟩ := by
    refine certify (top := 7028742) (fuel := 1066) (low := (351)) block429 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block431 : Certified 7045127 ⟨479542, 7045111, 2, 364⟩ := by
    refine certify (top := 7045126) (fuel := 1062) (low := (363)) block430 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block432 : Certified 7061511 ⟨480584, 7061501, 12, 350⟩ := by
    refine certify (top := 7061510) (fuel := 1042) (low := (347)) block431 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block433 : Certified 7077895 ⟨481615, 7077893, 10, 382⟩ := by
    refine certify (top := 7077894) (fuel := 1031) (low := (349)) block432 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block434 : Certified 7094279 ⟨482658, 7094251, 18, 394⟩ := by
    refine certify (top := 7094278) (fuel := 1043) (low := (375)) block433 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block435 : Certified 7110663 ⟨483716, 7110661, 2, 404⟩ := by
    refine certify (top := 7110662) (fuel := 1058) (low := (386)) block434 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block436 : Certified 7127047 ⟨484730, 7127039, 12, 411⟩ := by
    refine certify (top := 7127046) (fuel := 1014) (low := (402)) block435 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block437 : Certified 7143431 ⟨485754, 7143421, 2, 444⟩ := by
    refine certify (top := 7143430) (fuel := 1024) (low := (402)) block436 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block438 : Certified 7159815 ⟨486795, 7159813, 2, 462⟩ := by
    refine certify (top := 7159814) (fuel := 1041) (low := (435)) block437 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block439 : Certified 7176199 ⟨487819, 7176181, 2, 468⟩ := by
    refine certify (top := 7176198) (fuel := 1024) (low := (443)) block438 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block440 : Certified 7192583 ⟨488857, 7192579, 6, 491⟩ := by
    refine certify (top := 7192582) (fuel := 1038) (low := (464)) block439 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block441 : Certified 7208967 ⟨489886, 7208951, 10, 519⟩ := by
    refine certify (top := 7208966) (fuel := 1029) (low := (491)) block440 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block442 : Certified 7225351 ⟨490926, 7225349, 22, 509⟩ := by
    refine certify (top := 7225350) (fuel := 1040) (low := (504)) block441 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block443 : Certified 7241735 ⟨491959, 7241723, 22, 502⟩ := by
    refine certify (top := 7241734) (fuel := 1033) (low := (488)) block442 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block444 : Certified 7258119 ⟨493001, 7258109, 16, 514⟩ := by
    refine certify (top := 7258118) (fuel := 1042) (low := (500)) block443 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block445 : Certified 7274503 ⟨494050, 7274489, 10, 529⟩ := by
    refine certify (top := 7274502) (fuel := 1049) (low := (508)) block444 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block446 : Certified 7290887 ⟨495089, 7290883, 20, 535⟩ := by
    refine certify (top := 7290886) (fuel := 1039) (low := (511)) block445 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block447 : Certified 7307271 ⟨496117, 7307239, 20, 521⟩ := by
    refine certify (top := 7307270) (fuel := 1028) (low := (511)) block446 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block448 : Certified 7323655 ⟨497155, 7323647, 24, 499⟩ := by
    refine certify (top := 7323654) (fuel := 1038) (low := (495)) block447 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block449 : Certified 7340039 ⟨498177, 7340033, 24, 479⟩ := by
    refine certify (top := 7340038) (fuel := 1022) (low := (458)) block448 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block450 : Certified 7356423 ⟨499213, 7356421, 12, 520⟩ := by
    refine certify (top := 7356422) (fuel := 1036) (low := (474)) block449 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block451 : Certified 7372807 ⟨500241, 7372753, 32, 523⟩ := by
    refine certify (top := 7372806) (fuel := 1028) (low := (505)) block450 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block452 : Certified 7389191 ⟨501293, 7389181, 32, 496⟩ := by
    refine certify (top := 7389190) (fuel := 1052) (low := (492)) block451 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block453 : Certified 7405575 ⟨502304, 7405571, 24, 499⟩ := by
    refine certify (top := 7405574) (fuel := 1011) (low := (488)) block452 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block454 : Certified 7421959 ⟨503345, 7421923, 32, 497⟩ := by
    refine certify (top := 7421958) (fuel := 1041) (low := (488)) block453 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block455 : Certified 7438343 ⟨504379, 7438339, 2, 475⟩ := by
    refine certify (top := 7438342) (fuel := 1034) (low := (472)) block454 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block456 : Certified 7454727 ⟨505432, 7454701, 50, 510⟩ := by
    refine certify (top := 7454726) (fuel := 1053) (low := (473)) block455 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block457 : Certified 7471111 ⟨506438, 7471099, 18, 506⟩ := by
    refine certify (top := 7471110) (fuel := 1006) (low := (495)) block456 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block458 : Certified 7487495 ⟨507492, 7487453, 4, 497⟩ := by
    refine certify (top := 7487494) (fuel := 1054) (low := (485)) block457 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block459 : Certified 7503879 ⟨508496, 7503877, 8, 511⟩ := by
    refine certify (top := 7503878) (fuel := 1004) (low := (493)) block458 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block460 : Certified 7520263 ⟨509526, 7520221, 12, 497⟩ := by
    refine certify (top := 7520262) (fuel := 1030) (low := (496)) block459 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block461 : Certified 7536647 ⟨510552, 7536637, 48, 519⟩ := by
    refine certify (top := 7536646) (fuel := 1026) (low := (494)) block460 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block462 : Certified 7553031 ⟨511619, 7553027, 10, 533⟩ := by
    refine certify (top := 7553030) (fuel := 1067) (low := (514)) block461 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block463 : Certified 7569415 ⟨512631, 7569409, 20, 526⟩ := by
    refine certify (top := 7569414) (fuel := 1012) (low := (522)) block462 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block464 : Certified 7585799 ⟨513644, 7585789, 18, 541⟩ := by
    refine certify (top := 7585798) (fuel := 1013) (low := (521)) block463 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block465 : Certified 7602183 ⟨514704, 7602151, 8, 548⟩ := by
    refine certify (top := 7602182) (fuel := 1060) (low := (521)) block464 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block466 : Certified 7618567 ⟨515748, 7618549, 2, 509⟩ := by
    refine certify (top := 7618566) (fuel := 1044) (low := (506)) block465 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block467 : Certified 7634951 ⟨516786, 7634933, 4, 518⟩ := by
    refine certify (top := 7634950) (fuel := 1038) (low := (506)) block466 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block468 : Certified 7651335 ⟨517817, 7651289, 12, 520⟩ := by
    refine certify (top := 7651334) (fuel := 1031) (low := (515)) block467 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block469 : Certified 7667719 ⟨518854, 7667713, 2, 545⟩ := by
    refine certify (top := 7667718) (fuel := 1037) (low := (515)) block468 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block470 : Certified 7684103 ⟨519883, 7684091, 4, 575⟩ := by
    refine certify (top := 7684102) (fuel := 1029) (low := (545)) block469 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block471 : Certified 7700487 ⟨520938, 7700479, 8, 589⟩ := by
    refine certify (top := 7700486) (fuel := 1055) (low := (575)) block470 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block472 : Certified 7716871 ⟨521963, 7716847, 14, 589⟩ := by
    refine certify (top := 7716870) (fuel := 1025) (low := (575)) block471 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block473 : Certified 7733255 ⟨522988, 7733251, 18, 572⟩ := by
    refine certify (top := 7733254) (fuel := 1025) (low := (569)) block472 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block474 : Certified 7749639 ⟨524006, 7749611, 18, 584⟩ := by
    refine certify (top := 7749638) (fuel := 1018) (low := (571)) block473 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block475 : Certified 7766023 ⟨525034, 7766021, 12, 569⟩ := by
    refine certify (top := 7766022) (fuel := 1028) (low := (558)) block474 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block476 : Certified 7782407 ⟨526068, 7782403, 26, 587⟩ := by
    refine certify (top := 7782406) (fuel := 1034) (low := (563)) block475 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block477 : Certified 7798791 ⟨527071, 7798783, 30, 596⟩ := by
    refine certify (top := 7798790) (fuel := 1003) (low := (576)) block476 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block478 : Certified 7815175 ⟨528136, 7815169, 6, 611⟩ := by
    refine certify (top := 7815174) (fuel := 1065) (low := (585)) block477 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block479 : Certified 7831559 ⟨529147, 7831517, 6, 637⟩ := by
    refine certify (top := 7831558) (fuel := 1011) (low := (602)) block478 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block480 : Certified 7847943 ⟨530217, 7847941, 14, 677⟩ := by
    refine certify (top := 7847942) (fuel := 1070) (low := (635)) block479 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block481 : Certified 7864327 ⟨531251, 7864301, 10, 696⟩ := by
    refine certify (top := 7864326) (fuel := 1034) (low := (674)) block480 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block482 : Certified 7880711 ⟨532285, 7880693, 22, 720⟩ := by
    refine certify (top := 7880710) (fuel := 1034) (low := (684)) block481 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block483 : Certified 7897095 ⟨533327, 7897063, 14, 712⟩ := by
    refine certify (top := 7897094) (fuel := 1042) (low := (706)) block482 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block484 : Certified 7913479 ⟨534348, 7913473, 6, 699⟩ := by
    refine certify (top := 7913478) (fuel := 1021) (low := (691)) block483 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block485 : Certified 7929863 ⟨535374, 7929833, 4, 694⟩ := by
    refine certify (top := 7929862) (fuel := 1026) (low := (691)) block484 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block486 : Certified 7946247 ⟨536416, 7946233, 44, 724⟩ := by
    refine certify (top := 7946246) (fuel := 1042) (low := (688)) block485 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block487 : Certified 7962631 ⟨537430, 7962607, 14, 721⟩ := by
    refine certify (top := 7962630) (fuel := 1014) (low := (717)) block486 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block488 : Certified 7979015 ⟨538473, 7979009, 28, 704⟩ := by
    refine certify (top := 7979014) (fuel := 1043) (low := (703)) block487 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block489 : Certified 7995399 ⟨539493, 7995397, 6, 688⟩ := by
    refine certify (top := 7995398) (fuel := 1020) (low := (671)) block488 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block490 : Certified 8011783 ⟨540516, 8011781, 18, 687⟩ := by
    refine certify (top := 8011782) (fuel := 1023) (low := (677)) block489 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block491 : Certified 8028167 ⟨541541, 8028151, 30, 670⟩ := by
    refine certify (top := 8028166) (fuel := 1025) (low := (657)) block490 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block492 : Certified 8044551 ⟨542557, 8044529, 22, 650⟩ := by
    refine certify (top := 8044550) (fuel := 1016) (low := (644)) block491 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block493 : Certified 8060935 ⟨543604, 8060891, 10, 661⟩ := by
    refine certify (top := 8060934) (fuel := 1047) (low := (647)) block492 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block494 : Certified 8077319 ⟨544629, 8077271, 12, 672⟩ := by
    refine certify (top := 8077318) (fuel := 1025) (low := (659)) block493 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block495 : Certified 8093703 ⟨545637, 8093699, 10, 667⟩ := by
    refine certify (top := 8093702) (fuel := 1008) (low := (661)) block494 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block496 : Certified 8110087 ⟨546645, 8110043, 10, 670⟩ := by
    refine certify (top := 8110086) (fuel := 1008) (low := (660)) block495 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  exact block496

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma blocksTo608 (block496 : Certified 8110087 ⟨546645, 8110043, 10, 670⟩) :
    Certified 9945095 ⟨661226, 9945077, 6, 749⟩ := by
  have block497 : Certified 8126471 ⟨547711, 8126453, 4, 666⟩ := by
    refine certify (top := 8126470) (fuel := 1066) (low := (655)) block496 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block498 : Certified 8142855 ⟨548711, 8142853, 14, 700⟩ := by
    refine certify (top := 8142854) (fuel := 1000) (low := (664)) block497 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block499 : Certified 8159239 ⟨549752, 8159233, 14, 694⟩ := by
    refine certify (top := 8159238) (fuel := 1041) (low := (689)) block498 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block500 : Certified 8175623 ⟨550772, 8175619, 42, 670⟩ := by
    refine certify (top := 8175622) (fuel := 1020) (low := (665)) block499 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block501 : Certified 8192007 ⟨551814, 8192003, 12, 698⟩ := by
    refine certify (top := 8192006) (fuel := 1042) (low := (665)) block500 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block502 : Certified 8208391 ⟨552857, 8208383, 6, 715⟩ := by
    refine certify (top := 8208390) (fuel := 1043) (low := (693)) block501 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block503 : Certified 8224775 ⟨553882, 8224763, 12, 739⟩ := by
    refine certify (top := 8224774) (fuel := 1025) (low := (710)) block502 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block504 : Certified 8241159 ⟨554924, 8241143, 4, 730⟩ := by
    refine certify (top := 8241158) (fuel := 1042) (low := (725)) block503 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block505 : Certified 8257543 ⟨555941, 8257537, 6, 716⟩ := by
    refine certify (top := 8257542) (fuel := 1017) (low := (709)) block504 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block506 : Certified 8273927 ⟨556957, 8273921, 22, 704⟩ := by
    refine certify (top := 8273926) (fuel := 1016) (low := (702)) block505 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block507 : Certified 8290311 ⟨557991, 8290309, 12, 715⟩ := by
    refine certify (top := 8290310) (fuel := 1034) (low := (701)) block506 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block508 : Certified 8306695 ⟨559034, 8306687, 6, 724⟩ := by
    refine certify (top := 8306694) (fuel := 1043) (low := (710)) block507 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block509 : Certified 8323079 ⟨560058, 8323069, 26, 725⟩ := by
    refine certify (top := 8323078) (fuel := 1024) (low := (704)) block508 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block510 : Certified 8339463 ⟨561069, 8339453, 4, 733⟩ := by
    refine certify (top := 8339462) (fuel := 1011) (low := (724)) block509 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block511 : Certified 8355847 ⟨562128, 8355827, 10, 723⟩ := by
    refine certify (top := 8355846) (fuel := 1059) (low := (717)) block510 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block512 : Certified 8372231 ⟨563125, 8372227, 8, 726⟩ := by
    refine certify (top := 8372230) (fuel := 997) (low := (718)) block511 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block513 : Certified 8388615 ⟨564162, 8388593, 6, 744⟩ := by
    refine certify (top := 8388614) (fuel := 1037) (low := (721)) block512 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block514 : Certified 8404999 ⟨565184, 8404997, 4, 745⟩ := by
    refine certify (top := 8404998) (fuel := 1022) (low := (740)) block513 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block515 : Certified 8421383 ⟨566213, 8421251, 10, 725⟩ := by
    refine certify (top := 8421382) (fuel := 1029) (low := (725)) block514 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block516 : Certified 8437767 ⟨567227, 8437733, 6, 736⟩ := by
    refine certify (top := 8437766) (fuel := 1014) (low := (714)) block515 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block517 : Certified 8454151 ⟨568233, 8454143, 4, 772⟩ := by
    refine certify (top := 8454150) (fuel := 1006) (low := (734)) block516 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block518 : Certified 8470535 ⟨569251, 8470531, 24, 773⟩ := by
    refine certify (top := 8470534) (fuel := 1018) (low := (764)) block517 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block519 : Certified 8486919 ⟨570304, 8486917, 14, 766⟩ := by
    refine certify (top := 8486918) (fuel := 1053) (low := (754)) block518 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block520 : Certified 8503303 ⟨571333, 8503289, 6, 750⟩ := by
    refine certify (top := 8503302) (fuel := 1029) (low := (746)) block519 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block521 : Certified 8519687 ⟨572365, 8519681, 34, 774⟩ := by
    refine certify (top := 8519686) (fuel := 1032) (low := (750)) block520 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block522 : Certified 8536071 ⟨573414, 8536069, 26, 790⟩ := by
    refine certify (top := 8536070) (fuel := 1049) (low := (755)) block521 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block523 : Certified 8552455 ⟨574441, 8552443, 6, 787⟩ := by
    refine certify (top := 8552454) (fuel := 1027) (low := (777)) block522 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block524 : Certified 8568839 ⟨575459, 8568823, 36, 792⟩ := by
    refine certify (top := 8568838) (fuel := 1018) (low := (782)) block523 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block525 : Certified 8585223 ⟨576519, 8585209, 18, 827⟩ := by
    refine certify (top := 8585222) (fuel := 1060) (low := (790)) block524 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block526 : Certified 8601607 ⟨577540, 8601587, 6, 847⟩ := by
    refine certify (top := 8601606) (fuel := 1021) (low := (827)) block525 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block527 : Certified 8617991 ⟨578579, 8617949, 6, 870⟩ := by
    refine certify (top := 8617990) (fuel := 1039) (low := (846)) block526 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block528 : Certified 8634375 ⟨579591, 8634371, 12, 845⟩ := by
    refine certify (top := 8634374) (fuel := 1012) (low := (843)) block527 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block529 : Certified 8650759 ⟨580619, 8650753, 26, 814⟩ := by
    refine certify (top := 8650758) (fuel := 1028) (low := (808)) block528 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block530 : Certified 8667143 ⟨581656, 8667137, 16, 812⟩ := by
    refine certify (top := 8667142) (fuel := 1037) (low := (797)) block529 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block531 : Certified 8683527 ⟨582667, 8683523, 6, 801⟩ := by
    refine certify (top := 8683526) (fuel := 1011) (low := (793)) block530 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block532 : Certified 8699911 ⟨583705, 8699893, 14, 812⟩ := by
    refine certify (top := 8699910) (fuel := 1038) (low := (796)) block531 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block533 : Certified 8716295 ⟨584751, 8716289, 6, 819⟩ := by
    refine certify (top := 8716294) (fuel := 1046) (low := (806)) block532 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block534 : Certified 8732679 ⟨585791, 8732677, 24, 803⟩ := by
    refine certify (top := 8732678) (fuel := 1040) (low := (797)) block533 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block535 : Certified 8749063 ⟨586798, 8749049, 30, 775⟩ := by
    refine certify (top := 8749062) (fuel := 1007) (low := (773)) block534 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block536 : Certified 8765447 ⟨587844, 8765437, 8, 745⟩ := by
    refine certify (top := 8765446) (fuel := 1046) (low := (744)) block535 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block537 : Certified 8781831 ⟨588866, 8781797, 4, 739⟩ := by
    refine certify (top := 8781830) (fuel := 1022) (low := (735)) block536 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block538 : Certified 8798215 ⟨589895, 8798201, 28, 766⟩ := by
    refine certify (top := 8798214) (fuel := 1029) (low := (730)) block537 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block539 : Certified 8814599 ⟨590909, 8814593, 16, 773⟩ := by
    refine certify (top := 8814598) (fuel := 1014) (low := (758)) block538 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block540 : Certified 8830983 ⟨591932, 8830961, 4, 779⟩ := by
    refine certify (top := 8830982) (fuel := 1023) (low := (769)) block539 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block541 : Certified 8847367 ⟨592936, 8847359, 6, 780⟩ := by
    refine certify (top := 8847366) (fuel := 1004) (low := (753)) block540 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block542 : Certified 8863751 ⟨593957, 8863703, 6, 756⟩ := by
    refine certify (top := 8863750) (fuel := 1021) (low := (755)) block541 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block543 : Certified 8880135 ⟨594979, 8880107, 6, 748⟩ := by
    refine certify (top := 8880134) (fuel := 1022) (low := (740)) block542 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block544 : Certified 8896519 ⟨596001, 8896507, 20, 771⟩ := by
    refine certify (top := 8896518) (fuel := 1022) (low := (744)) block543 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block545 : Certified 8912903 ⟨597015, 8912887, 24, 766⟩ := by
    refine certify (top := 8912902) (fuel := 1014) (low := (762)) block544 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block546 : Certified 8929287 ⟨598070, 8929253, 22, 728⟩ := by
    refine certify (top := 8929286) (fuel := 1055) (low := (723)) block545 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block547 : Certified 8945671 ⟨599086, 8945669, 6, 734⟩ := by
    refine certify (top := 8945670) (fuel := 1016) (low := (719)) block546 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block548 : Certified 8962055 ⟨600099, 8962039, 12, 726⟩ := by
    refine certify (top := 8962054) (fuel := 1013) (low := (717)) block547 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block549 : Certified 8978439 ⟨601107, 8978381, 4, 701⟩ := by
    refine certify (top := 8978438) (fuel := 1008) (low := (694)) block548 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block550 : Certified 8994823 ⟨602154, 8994781, 2, 673⟩ := by
    refine certify (top := 8994822) (fuel := 1047) (low := (669)) block549 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block551 : Certified 9011207 ⟨603142, 9011201, 18, 665⟩ := by
    refine certify (top := 9011206) (fuel := 988) (low := (660)) block550 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block552 : Certified 9027591 ⟨604155, 9027587, 28, 665⟩ := by
    refine certify (top := 9027590) (fuel := 1013) (low := (658)) block551 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block553 : Certified 9043975 ⟨605169, 9043967, 4, 658⟩ := by
    refine certify (top := 9043974) (fuel := 1014) (low := (655)) block552 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block554 : Certified 9060359 ⟨606181, 9060349, 26, 659⟩ := by
    refine certify (top := 9060358) (fuel := 1012) (low := (642)) block553 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block555 : Certified 9076743 ⟨607197, 9076733, 10, 654⟩ := by
    refine certify (top := 9076742) (fuel := 1016) (low := (636)) block554 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block556 : Certified 9093127 ⟨608243, 9093121, 12, 651⟩ := by
    refine certify (top := 9093126) (fuel := 1046) (low := (639)) block555 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block557 : Certified 9109511 ⟨609267, 9109483, 14, 652⟩ := by
    refine certify (top := 9109510) (fuel := 1024) (low := (643)) block556 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block558 : Certified 9125895 ⟨610262, 9125891, 4, 645⟩ := by
    refine certify (top := 9125894) (fuel := 995) (low := (639)) block557 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block559 : Certified 9142279 ⟨611305, 9142229, 22, 648⟩ := by
    refine certify (top := 9142278) (fuel := 1043) (low := (645)) block558 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block560 : Certified 9158663 ⟨612311, 9158651, 52, 680⟩ := by
    refine certify (top := 9158662) (fuel := 1006) (low := (638)) block559 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block561 : Certified 9175047 ⟨613333, 9175037, 24, 687⟩ := by
    refine certify (top := 9175046) (fuel := 1022) (low := (678)) block560 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block562 : Certified 9191431 ⟨614373, 9191423, 6, 655⟩ := by
    refine certify (top := 9191430) (fuel := 1040) (low := (649)) block561 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block563 : Certified 9207815 ⟨615392, 9207787, 14, 655⟩ := by
    refine certify (top := 9207814) (fuel := 1019) (low := (643)) block562 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block564 : Certified 9224199 ⟨616438, 9224197, 6, 646⟩ := by
    refine certify (top := 9224198) (fuel := 1046) (low := (644)) block563 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block565 : Certified 9240583 ⟨617463, 9240523, 14, 609⟩ := by
    refine certify (top := 9240582) (fuel := 1025) (low := (609)) block564 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block566 : Certified 9256967 ⟨618492, 9256963, 6, 618⟩ := by
    refine certify (top := 9256966) (fuel := 1029) (low := (609)) block565 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block567 : Certified 9273351 ⟨619510, 9273323, 6, 606⟩ := by
    refine certify (top := 9273350) (fuel := 1018) (low := (604)) block566 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block568 : Certified 9289735 ⟨620525, 9289733, 70, 630⟩ := by
    refine certify (top := 9289734) (fuel := 1015) (low := (601)) block567 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block569 : Certified 9306119 ⟨621558, 9306097, 18, 630⟩ := by
    refine certify (top := 9306118) (fuel := 1033) (low := (621)) block568 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block570 : Certified 9322503 ⟨622560, 9322501, 8, 620⟩ := by
    refine certify (top := 9322502) (fuel := 1002) (low := (618)) block569 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block571 : Certified 9338887 ⟨623600, 9338881, 18, 651⟩ := by
    refine certify (top := 9338886) (fuel := 1040) (low := (619)) block570 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block572 : Certified 9355271 ⟨624624, 9355267, 18, 661⟩ := by
    refine certify (top := 9355270) (fuel := 1024) (low := (643)) block571 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block573 : Certified 9371655 ⟨625656, 9371651, 22, 644⟩ := by
    refine certify (top := 9371654) (fuel := 1032) (low := (643)) block572 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block574 : Certified 9388039 ⟨626658, 9388031, 24, 665⟩ := by
    refine certify (top := 9388038) (fuel := 1002) (low := (642)) block573 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block575 : Certified 9404423 ⟨627669, 9404399, 6, 713⟩ := by
    refine certify (top := 9404422) (fuel := 1011) (low := (663)) block574 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block576 : Certified 9420807 ⟨628687, 9420793, 36, 735⟩ := by
    refine certify (top := 9420806) (fuel := 1018) (low := (708)) block575 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block577 : Certified 9437191 ⟨629686, 9437189, 10, 726⟩ := by
    refine certify (top := 9437190) (fuel := 999) (low := (708)) block576 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block578 : Certified 9453575 ⟨630704, 9453569, 10, 736⟩ := by
    refine certify (top := 9453574) (fuel := 1018) (low := (714)) block577 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block579 : Certified 9469959 ⟨631719, 9469939, 2, 714⟩ := by
    refine certify (top := 9469958) (fuel := 1015) (low := (710)) block578 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block580 : Certified 9486343 ⟨632731, 9486331, 14, 726⟩ := by
    refine certify (top := 9486342) (fuel := 1012) (low := (712)) block579 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block581 : Certified 9502727 ⟨633755, 9502723, 2, 721⟩ := by
    refine certify (top := 9502726) (fuel := 1024) (low := (710)) block580 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block582 : Certified 9519111 ⟨634771, 9519109, 36, 726⟩ := by
    refine certify (top := 9519110) (fuel := 1016) (low := (715)) block581 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block583 : Certified 9535495 ⟨635803, 9535469, 18, 748⟩ := by
    refine certify (top := 9535494) (fuel := 1032) (low := (723)) block582 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block584 : Certified 9551879 ⟨636803, 9551837, 4, 726⟩ := by
    refine certify (top := 9551878) (fuel := 1000) (low := (725)) block583 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block585 : Certified 9568263 ⟨637820, 9568259, 40, 741⟩ := by
    refine certify (top := 9568262) (fuel := 1017) (low := (717)) block584 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block586 : Certified 9584647 ⟨638885, 9584639, 6, 715⟩ := by
    refine certify (top := 9584646) (fuel := 1065) (low := (713)) block585 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block587 : Certified 9601031 ⟨639915, 9601027, 14, 692⟩ := by
    refine certify (top := 9601030) (fuel := 1030) (low := (690)) block586 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block588 : Certified 9617415 ⟨640926, 9617371, 2, 681⟩ := by
    refine certify (top := 9617414) (fuel := 1011) (low := (675)) block587 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block589 : Certified 9633799 ⟨641939, 9633797, 10, 702⟩ := by
    refine certify (top := 9633798) (fuel := 1013) (low := (678)) block588 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block590 : Certified 9650183 ⟨642972, 9650171, 4, 695⟩ := by
    refine certify (top := 9650182) (fuel := 1033) (low := (685)) block589 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block591 : Certified 9666567 ⟨643991, 9666563, 12, 695⟩ := by
    refine certify (top := 9666566) (fuel := 1019) (low := (682)) block590 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block592 : Certified 9682951 ⟨645019, 9682919, 18, 693⟩ := by
    refine certify (top := 9682950) (fuel := 1028) (low := (673)) block591 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block593 : Certified 9699335 ⟨646005, 9699331, 8, 712⟩ := by
    refine certify (top := 9699334) (fuel := 986) (low := (691)) block592 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block594 : Certified 9715719 ⟨647024, 9715709, 12, 708⟩ := by
    refine certify (top := 9715718) (fuel := 1019) (low := (691)) block593 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block595 : Certified 9732103 ⟨648052, 9732097, 6, 720⟩ := by
    refine certify (top := 9732102) (fuel := 1028) (low := (700)) block594 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block596 : Certified 9748487 ⟨649083, 9748469, 12, 735⟩ := by
    refine certify (top := 9748486) (fuel := 1031) (low := (714)) block595 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block597 : Certified 9764871 ⟨650081, 9764863, 14, 738⟩ := by
    refine certify (top := 9764870) (fuel := 998) (low := (718)) block596 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block598 : Certified 9781255 ⟨651087, 9781249, 12, 738⟩ := by
    refine certify (top := 9781254) (fuel := 1006) (low := (729)) block597 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block599 : Certified 9797639 ⟨652113, 9797603, 52, 735⟩ := by
    refine certify (top := 9797638) (fuel := 1026) (low := (728)) block598 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block600 : Certified 9814023 ⟨653128, 9813997, 26, 723⟩ := by
    refine certify (top := 9814022) (fuel := 1015) (low := (716)) block599 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block601 : Certified 9830407 ⟨654169, 9830393, 16, 729⟩ := by
    refine certify (top := 9830406) (fuel := 1041) (low := (710)) block600 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block602 : Certified 9846791 ⟨655159, 9846779, 36, 749⟩ := by
    refine certify (top := 9846790) (fuel := 990) (low := (725)) block601 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block603 : Certified 9863175 ⟨656180, 9863171, 22, 763⟩ := by
    refine certify (top := 9863174) (fuel := 1021) (low := (733)) block602 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block604 : Certified 9879559 ⟨657175, 9879557, 36, 753⟩ := by
    refine certify (top := 9879558) (fuel := 995) (low := (751)) block603 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block605 : Certified 9895943 ⟨658197, 9895939, 50, 749⟩ := by
    refine certify (top := 9895942) (fuel := 1022) (low := (744)) block604 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block606 : Certified 9912327 ⟨659196, 9912313, 2, 763⟩ := by
    refine certify (top := 9912326) (fuel := 999) (low := (743)) block605 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block607 : Certified 9928711 ⟨660195, 9928693, 14, 763⟩ := by
    refine certify (top := 9928710) (fuel := 999) (low := (759)) block606 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block608 : Certified 9945095 ⟨661226, 9945077, 6, 749⟩ := by
    refine certify (top := 9945094) (fuel := 1031) (low := (749)) block607 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  exact block608

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma blocksTo720 (block608 : Certified 9945095 ⟨661226, 9945077, 6, 749⟩) :
    Certified 11780103 ⟨774522, 11780101, 20, 763⟩ := by
  have block609 : Certified 9961479 ⟨662225, 9961463, 4, 745⟩ := by
    refine certify (top := 9961478) (fuel := 999) (low := (741)) block608 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block610 : Certified 9977863 ⟨663238, 9977839, 20, 742⟩ := by
    refine certify (top := 9977862) (fuel := 1013) (low := (734)) block609 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block611 : Certified 9994247 ⟨664227, 9994223, 4, 736⟩ := by
    refine certify (top := 9994246) (fuel := 989) (low := (723)) block610 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block612 : Certified 10010631 ⟨665236, 10010629, 36, 757⟩ := by
    refine certify (top := 10010630) (fuel := 1009) (low := (736)) block611 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block613 : Certified 10027015 ⟨666269, 10027009, 30, 723⟩ := by
    refine certify (top := 10027014) (fuel := 1033) (low := (715)) block612 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block614 : Certified 10043399 ⟨667291, 10043351, 4, 686⟩ := by
    refine certify (top := 10043398) (fuel := 1022) (low := (684)) block613 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block615 : Certified 10059783 ⟨668322, 10059761, 4, 705⟩ := by
    refine certify (top := 10059782) (fuel := 1031) (low := (681)) block614 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block616 : Certified 10076167 ⟨669331, 10076161, 2, 698⟩ := by
    refine certify (top := 10076166) (fuel := 1009) (low := (697)) block615 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block617 : Certified 10092551 ⟨670352, 10092547, 8, 686⟩ := by
    refine certify (top := 10092550) (fuel := 1021) (low := (676)) block616 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block618 : Certified 10108935 ⟨671367, 10108933, 6, 682⟩ := by
    refine certify (top := 10108934) (fuel := 1015) (low := (664)) block617 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block619 : Certified 10125319 ⟨672389, 10125317, 10, 682⟩ := by
    refine certify (top := 10125318) (fuel := 1022) (low := (677)) block618 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block620 : Certified 10141703 ⟨673401, 10141667, 36, 665⟩ := by
    refine certify (top := 10141702) (fuel := 1012) (low := (662)) block619 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block621 : Certified 10158087 ⟨674424, 10158079, 2, 669⟩ := by
    refine certify (top := 10158086) (fuel := 1023) (low := (659)) block620 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block622 : Certified 10174471 ⟨675423, 10174457, 4, 660⟩ := by
    refine certify (top := 10174470) (fuel := 999) (low := (657)) block621 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block623 : Certified 10190855 ⟨676426, 10190827, 8, 664⟩ := by
    refine certify (top := 10190854) (fuel := 1003) (low := (651)) block622 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block624 : Certified 10207239 ⟨677425, 10207229, 28, 648⟩ := by
    refine certify (top := 10207238) (fuel := 999) (low := (639)) block623 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block625 : Certified 10223623 ⟨678427, 10223621, 4, 681⟩ := by
    refine certify (top := 10223622) (fuel := 1002) (low := (647)) block624 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block626 : Certified 10240007 ⟨679460, 10239989, 16, 680⟩ := by
    refine certify (top := 10240006) (fuel := 1033) (low := (660)) block625 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block627 : Certified 10256391 ⟨680469, 10256369, 16, 701⟩ := by
    refine certify (top := 10256390) (fuel := 1009) (low := (680)) block626 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block628 : Certified 10272775 ⟨681497, 10272767, 4, 690⟩ := by
    refine certify (top := 10272774) (fuel := 1028) (low := (686)) block627 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block629 : Certified 10289159 ⟨682512, 10289141, 12, 724⟩ := by
    refine certify (top := 10289158) (fuel := 1015) (low := (684)) block628 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block630 : Certified 10305543 ⟨683511, 10305539, 18, 716⟩ := by
    refine certify (top := 10305542) (fuel := 999) (low := (712)) block629 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block631 : Certified 10321927 ⟨684517, 10321919, 18, 709⟩ := by
    refine certify (top := 10321926) (fuel := 1006) (low := (708)) block630 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block632 : Certified 10338311 ⟨685552, 10338287, 18, 708⟩ := by
    refine certify (top := 10338310) (fuel := 1035) (low := (695)) block631 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block633 : Certified 10354695 ⟨686546, 10354667, 10, 694⟩ := by
    refine certify (top := 10354694) (fuel := 994) (low := (680)) block632 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block634 : Certified 10371079 ⟨687583, 10371077, 18, 680⟩ := by
    refine certify (top := 10371078) (fuel := 1037) (low := (672)) block633 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block635 : Certified 10387463 ⟨688587, 10387427, 30, 688⟩ := by
    refine certify (top := 10387462) (fuel := 1004) (low := (664)) block634 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block636 : Certified 10403847 ⟨689631, 10403839, 8, 698⟩ := by
    refine certify (top := 10403846) (fuel := 1044) (low := (686)) block635 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block637 : Certified 10420231 ⟨690645, 10420217, 34, 716⟩ := by
    refine certify (top := 10420230) (fuel := 1014) (low := (687)) block636 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block638 : Certified 10436615 ⟨691663, 10436609, 6, 700⟩ := by
    refine certify (top := 10436614) (fuel := 1018) (low := (699)) block637 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block639 : Certified 10452999 ⟨692668, 10452997, 24, 729⟩ := by
    refine certify (top := 10452998) (fuel := 1005) (low := (696)) block638 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block640 : Certified 10469383 ⟨693706, 10469363, 42, 733⟩ := by
    refine certify (top := 10469382) (fuel := 1038) (low := (722)) block639 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block641 : Certified 10485767 ⟨694715, 10485751, 20, 725⟩ := by
    refine certify (top := 10485766) (fuel := 1009) (low := (722)) block640 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block642 : Certified 10502151 ⟨695741, 10502143, 12, 757⟩ := by
    refine certify (top := 10502150) (fuel := 1026) (low := (723)) block641 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block643 : Certified 10518535 ⟨696755, 10518527, 4, 764⟩ := by
    refine certify (top := 10518534) (fuel := 1014) (low := (749)) block642 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block644 : Certified 10534919 ⟨697748, 10534913, 10, 782⟩ := by
    refine certify (top := 10534918) (fuel := 993) (low := (758)) block643 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block645 : Certified 10551303 ⟨698782, 10551301, 38, 780⟩ := by
    refine certify (top := 10551302) (fuel := 1034) (low := (777)) block644 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block646 : Certified 10567687 ⟨699809, 10567679, 6, 769⟩ := by
    refine certify (top := 10567686) (fuel := 1027) (low := (765)) block645 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block647 : Certified 10584071 ⟨700801, 10584061, 32, 774⟩ := by
    refine certify (top := 10584070) (fuel := 992) (low := (762)) block646 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block648 : Certified 10600455 ⟨701814, 10600439, 28, 758⟩ := by
    refine certify (top := 10600454) (fuel := 1013) (low := (757)) block647 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block649 : Certified 10616839 ⟨702825, 10616831, 40, 763⟩ := by
    refine certify (top := 10616838) (fuel := 1011) (low := (755)) block648 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block650 : Certified 10633223 ⟨703836, 10633219, 26, 750⟩ := by
    refine certify (top := 10633222) (fuel := 1011) (low := (737)) block649 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block651 : Certified 10649607 ⟨704868, 10649593, 12, 764⟩ := by
    refine certify (top := 10649606) (fuel := 1032) (low := (745)) block650 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block652 : Certified 10665991 ⟨705867, 10665983, 4, 760⟩ := by
    refine certify (top := 10665990) (fuel := 999) (low := (743)) block651 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block653 : Certified 10682375 ⟨706918, 10682339, 22, 745⟩ := by
    refine certify (top := 10682374) (fuel := 1051) (low := (740)) block652 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block654 : Certified 10698759 ⟨707937, 10698757, 26, 748⟩ := by
    refine certify (top := 10698758) (fuel := 1019) (low := (723)) block653 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block655 : Certified 10715143 ⟨708965, 10715141, 4, 746⟩ := by
    refine certify (top := 10715142) (fuel := 1028) (low := (737)) block654 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block656 : Certified 10731527 ⟨709966, 10731509, 10, 748⟩ := by
    refine certify (top := 10731526) (fuel := 1001) (low := (735)) block655 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block657 : Certified 10747911 ⟨710975, 10747903, 14, 734⟩ := by
    refine certify (top := 10747910) (fuel := 1009) (low := (722)) block656 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block658 : Certified 10764295 ⟨711975, 10764293, 82, 713⟩ := by
    refine certify (top := 10764294) (fuel := 1000) (low := (710)) block657 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block659 : Certified 10780679 ⟨712974, 10780673, 12, 716⟩ := by
    refine certify (top := 10780678) (fuel := 999) (low := (700)) block658 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block660 : Certified 10797063 ⟨713970, 10797053, 10, 714⟩ := by
    refine certify (top := 10797062) (fuel := 996) (low := (706)) block659 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block661 : Certified 10813447 ⟨714997, 10813423, 20, 693⟩ := by
    refine certify (top := 10813446) (fuel := 1027) (low := (692)) block660 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block662 : Certified 10829831 ⟨715980, 10829801, 30, 696⟩ := by
    refine certify (top := 10829830) (fuel := 983) (low := (677)) block661 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block663 : Certified 10846215 ⟨717018, 10846193, 34, 706⟩ := by
    refine certify (top := 10846214) (fuel := 1038) (low := (668)) block662 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block664 : Certified 10862599 ⟨718038, 10862597, 6, 729⟩ := by
    refine certify (top := 10862598) (fuel := 1020) (low := (699)) block663 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block665 : Certified 10878983 ⟨719035, 10878979, 18, 722⟩ := by
    refine certify (top := 10878982) (fuel := 997) (low := (713)) block664 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block666 : Certified 10895367 ⟨720039, 10895363, 4, 702⟩ := by
    refine certify (top := 10895366) (fuel := 1004) (low := (702)) block665 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block667 : Certified 10911751 ⟨721069, 10911731, 34, 703⟩ := by
    refine certify (top := 10911750) (fuel := 1030) (low := (696)) block666 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block668 : Certified 10928135 ⟨722087, 10928131, 30, 708⟩ := by
    refine certify (top := 10928134) (fuel := 1018) (low := (697)) block667 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block669 : Certified 10944519 ⟨723103, 10944511, 2, 700⟩ := by
    refine certify (top := 10944518) (fuel := 1016) (low := (693)) block668 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block670 : Certified 10960903 ⟨724116, 10960889, 18, 672⟩ := by
    refine certify (top := 10960902) (fuel := 1013) (low := (664)) block669 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block671 : Certified 10977287 ⟨725123, 10977259, 8, 700⟩ := by
    refine certify (top := 10977286) (fuel := 1007) (low := (662)) block670 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block672 : Certified 10993671 ⟨726127, 10993669, 32, 695⟩ := by
    refine certify (top := 10993670) (fuel := 1004) (low := (679)) block671 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block673 : Certified 11010055 ⟨727127, 11010037, 8, 666⟩ := by
    refine certify (top := 11010054) (fuel := 1000) (low := (662)) block672 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block674 : Certified 11026439 ⟨728125, 11026423, 26, 657⟩ := by
    refine certify (top := 11026438) (fuel := 998) (low := (648)) block673 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block675 : Certified 11042823 ⟨729130, 11042813, 6, 689⟩ := by
    refine certify (top := 11042822) (fuel := 1005) (low := (652)) block674 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block676 : Certified 11059207 ⟨730170, 11059201, 14, 683⟩ := by
    refine certify (top := 11059206) (fuel := 1040) (low := (681)) block675 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block677 : Certified 11075591 ⟨731185, 11075573, 6, 694⟩ := by
    refine certify (top := 11075590) (fuel := 1015) (low := (677)) block676 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block678 : Certified 11091975 ⟨732204, 11091959, 12, 675⟩ := by
    refine certify (top := 11091974) (fuel := 1019) (low := (665)) block677 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block679 : Certified 11108359 ⟨733216, 11108347, 6, 677⟩ := by
    refine certify (top := 11108358) (fuel := 1012) (low := (663)) block678 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block680 : Certified 11124743 ⟨734213, 11124731, 4, 725⟩ := by
    refine certify (top := 11124742) (fuel := 997) (low := (675)) block679 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block681 : Certified 11141127 ⟨735202, 11141113, 2, 747⟩ := by
    refine certify (top := 11141126) (fuel := 989) (low := (724)) block680 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block682 : Certified 11157511 ⟨736234, 11157499, 6, 736⟩ := by
    refine certify (top := 11157510) (fuel := 1032) (low := (725)) block681 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block683 : Certified 11173895 ⟨737254, 11173873, 14, 726⟩ := by
    refine certify (top := 11173894) (fuel := 1020) (low := (716)) block682 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block684 : Certified 11190279 ⟨738274, 11190269, 18, 733⟩ := by
    refine certify (top := 11190278) (fuel := 1020) (low := (712)) block683 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block685 : Certified 11206663 ⟨739283, 11206649, 22, 734⟩ := by
    refine certify (top := 11206662) (fuel := 1009) (low := (724)) block684 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block686 : Certified 11223047 ⟨740276, 11223031, 24, 746⟩ := by
    refine certify (top := 11223046) (fuel := 993) (low := (714)) block685 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block687 : Certified 11239431 ⟨741276, 11239429, 2, 722⟩ := by
    refine certify (top := 11239430) (fuel := 1000) (low := (722)) block686 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block688 : Certified 11255815 ⟨742309, 11255813, 22, 718⟩ := by
    refine certify (top := 11255814) (fuel := 1033) (low := (713)) block687 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block689 : Certified 11272199 ⟨743287, 11272193, 12, 748⟩ := by
    refine certify (top := 11272198) (fuel := 978) (low := (710)) block688 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block690 : Certified 11288583 ⟨744299, 11288579, 12, 752⟩ := by
    refine certify (top := 11288582) (fuel := 1012) (low := (744)) block689 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block691 : Certified 11304967 ⟨745299, 11304961, 2, 742⟩ := by
    refine certify (top := 11304966) (fuel := 1000) (low := (741)) block690 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block692 : Certified 11321351 ⟨746316, 11321347, 18, 756⟩ := by
    refine certify (top := 11321350) (fuel := 1017) (low := (740)) block691 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block693 : Certified 11337735 ⟨747322, 11337727, 26, 780⟩ := by
    refine certify (top := 11337734) (fuel := 1006) (low := (749)) block692 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block694 : Certified 11354119 ⟨748328, 11354099, 18, 772⟩ := by
    refine certify (top := 11354118) (fuel := 1006) (low := (769)) block693 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block695 : Certified 11370503 ⟨749316, 11370497, 48, 792⟩ := by
    refine certify (top := 11370502) (fuel := 988) (low := (768)) block694 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block696 : Certified 11386887 ⟨750331, 11386883, 6, 759⟩ := by
    refine certify (top := 11386886) (fuel := 1015) (low := (754)) block695 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block697 : Certified 11403271 ⟨751332, 11403247, 26, 757⟩ := by
    refine certify (top := 11403270) (fuel := 1001) (low := (740)) block696 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block698 : Certified 11419655 ⟨752342, 11419651, 18, 766⟩ := by
    refine certify (top := 11419654) (fuel := 1010) (low := (747)) block697 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block699 : Certified 11436039 ⟨753326, 11436023, 10, 760⟩ := by
    refine certify (top := 11436038) (fuel := 984) (low := (753)) block698 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block700 : Certified 11452423 ⟨754334, 11452403, 16, 772⟩ := by
    refine certify (top := 11452422) (fuel := 1008) (low := (752)) block699 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block701 : Certified 11468807 ⟨755375, 11468801, 4, 769⟩ := by
    refine certify (top := 11468806) (fuel := 1041) (low := (737)) block700 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block702 : Certified 11485191 ⟨756374, 11485157, 6, 772⟩ := by
    refine certify (top := 11485190) (fuel := 999) (low := (757)) block701 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block703 : Certified 11501575 ⟨757391, 11501569, 12, 780⟩ := by
    refine certify (top := 11501574) (fuel := 1017) (low := (771)) block702 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block704 : Certified 11517959 ⟨758371, 11517953, 4, 785⟩ := by
    refine certify (top := 11517958) (fuel := 980) (low := (770)) block703 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block705 : Certified 11534343 ⟨759400, 11534329, 20, 798⟩ := by
    refine certify (top := 11534342) (fuel := 1029) (low := (781)) block704 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block706 : Certified 11550727 ⟨760434, 11550719, 6, 795⟩ := by
    refine certify (top := 11550726) (fuel := 1034) (low := (790)) block705 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block707 : Certified 11567111 ⟨761444, 11567099, 22, 797⟩ := by
    refine certify (top := 11567110) (fuel := 1010) (low := (783)) block706 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block708 : Certified 11583495 ⟨762447, 11583493, 30, 794⟩ := by
    refine certify (top := 11583494) (fuel := 1003) (low := (784)) block707 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block709 : Certified 11599879 ⟨763448, 11599873, 6, 787⟩ := by
    refine certify (top := 11599878) (fuel := 1001) (low := (784)) block708 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block710 : Certified 11616263 ⟨764502, 11616251, 4, 797⟩ := by
    refine certify (top := 11616262) (fuel := 1054) (low := (777)) block709 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block711 : Certified 11632647 ⟨765517, 11632637, 4, 770⟩ := by
    refine certify (top := 11632646) (fuel := 1015) (low := (767)) block710 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block712 : Certified 11649031 ⟨766490, 11649023, 10, 783⟩ := by
    refine certify (top := 11649030) (fuel := 973) (low := (751)) block711 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block713 : Certified 11665415 ⟨767513, 11665403, 12, 765⟩ := by
    refine certify (top := 11665414) (fuel := 1023) (low := (765)) block712 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block714 : Certified 11681799 ⟨768488, 11681779, 2, 775⟩ := by
    refine certify (top := 11681798) (fuel := 975) (low := (760)) block713 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block715 : Certified 11698183 ⟨769516, 11698171, 54, 785⟩ := by
    refine certify (top := 11698182) (fuel := 1028) (low := (772)) block714 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block716 : Certified 11714567 ⟨770518, 11714539, 8, 788⟩ := by
    refine certify (top := 11714566) (fuel := 1002) (low := (774)) block715 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block717 : Certified 11730951 ⟨771517, 11730949, 18, 775⟩ := by
    refine certify (top := 11730950) (fuel := 999) (low := (762)) block716 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block718 : Certified 11747335 ⟨772529, 11747317, 20, 787⟩ := by
    refine certify (top := 11747334) (fuel := 1012) (low := (758)) block717 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block719 : Certified 11763719 ⟨773527, 11763707, 16, 791⟩ := by
    refine certify (top := 11763718) (fuel := 998) (low := (786)) block718 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block720 : Certified 11780103 ⟨774522, 11780101, 20, 763⟩ := by
    refine certify (top := 11780102) (fuel := 995) (low := (757)) block719 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  exact block720

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma blocksTo832 (block720 : Certified 11780103 ⟨774522, 11780101, 20, 763⟩) :
    Certified 13615111 ⟨886658, 13615109, 10, 582⟩ := by
  have block721 : Certified 11796487 ⟨775548, 11796469, 2, 765⟩ := by
    refine certify (top := 11796486) (fuel := 1026) (low := (757)) block720 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block722 : Certified 11812871 ⟨776558, 11812849, 30, 776⟩ := by
    refine certify (top := 11812870) (fuel := 1010) (low := (765)) block721 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block723 : Certified 11829255 ⟨777578, 11829253, 26, 792⟩ := by
    refine certify (top := 11829254) (fuel := 1020) (low := (766)) block722 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block724 : Certified 11845639 ⟨778538, 11845619, 10, 805⟩ := by
    refine certify (top := 11845638) (fuel := 960) (low := (786)) block723 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block725 : Certified 11862023 ⟨779562, 11862013, 6, 808⟩ := by
    refine certify (top := 11862022) (fuel := 1024) (low := (790)) block724 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block726 : Certified 11878407 ⟨780581, 11878403, 16, 808⟩ := by
    refine certify (top := 11878406) (fuel := 1019) (low := (797)) block725 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block727 : Certified 11894791 ⟨781574, 11894767, 8, 803⟩ := by
    refine certify (top := 11894790) (fuel := 993) (low := (801)) block726 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block728 : Certified 11911175 ⟨782591, 11911127, 6, 828⟩ := by
    refine certify (top := 11911174) (fuel := 1017) (low := (797)) block727 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block729 : Certified 11927559 ⟨783617, 11927551, 18, 812⟩ := by
    refine certify (top := 11927558) (fuel := 1026) (low := (806)) block728 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block730 : Certified 11943943 ⟨784612, 11943941, 12, 818⟩ := by
    refine certify (top := 11943942) (fuel := 995) (low := (800)) block729 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block731 : Certified 11960327 ⟨785646, 11960309, 12, 802⟩ := by
    refine certify (top := 11960326) (fuel := 1034) (low := (792)) block730 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block732 : Certified 11976711 ⟨786639, 11976703, 6, 796⟩ := by
    refine certify (top := 11976710) (fuel := 993) (low := (788)) block731 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block733 : Certified 11993095 ⟨787642, 11993083, 6, 822⟩ := by
    refine certify (top := 11993094) (fuel := 1003) (low := (789)) block732 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block734 : Certified 12009479 ⟨788621, 12009469, 26, 764⟩ := by
    refine certify (top := 12009478) (fuel := 979) (low := (759)) block733 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block735 : Certified 12025863 ⟨789634, 12025823, 10, 760⟩ := by
    refine certify (top := 12025862) (fuel := 1013) (low := (748)) block734 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block736 : Certified 12042247 ⟨790634, 12042241, 44, 723⟩ := by
    refine certify (top := 12042246) (fuel := 1000) (low := (719)) block735 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block737 : Certified 12058631 ⟨791651, 12058621, 12, 713⟩ := by
    refine certify (top := 12058630) (fuel := 1017) (low := (706)) block736 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block738 : Certified 12075015 ⟨792660, 12075001, 12, 691⟩ := by
    refine certify (top := 12075014) (fuel := 1009) (low := (684)) block737 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block739 : Certified 12091399 ⟨793649, 12091381, 2, 713⟩ := by
    refine certify (top := 12091398) (fuel := 989) (low := (684)) block738 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block740 : Certified 12107783 ⟨794639, 12107759, 10, 741⟩ := by
    refine certify (top := 12107782) (fuel := 990) (low := (711)) block739 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block741 : Certified 12124167 ⟨795652, 12124163, 6, 761⟩ := by
    refine certify (top := 12124166) (fuel := 1013) (low := (733)) block740 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block742 : Certified 12140551 ⟨796654, 12140549, 6, 733⟩ := by
    refine certify (top := 12140550) (fuel := 1002) (low := (731)) block741 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block743 : Certified 12156935 ⟨797671, 12156899, 52, 726⟩ := by
    refine certify (top := 12156934) (fuel := 1017) (low := (713)) block742 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block744 : Certified 12173319 ⟨798663, 12173303, 4, 721⟩ := by
    refine certify (top := 12173318) (fuel := 992) (low := (699)) block743 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block745 : Certified 12189703 ⟨799657, 12189677, 30, 744⟩ := by
    refine certify (top := 12189702) (fuel := 994) (low := (719)) block744 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block746 : Certified 12206087 ⟨800645, 12206081, 24, 747⟩ := by
    refine certify (top := 12206086) (fuel := 988) (low := (741)) block745 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block747 : Certified 12222471 ⟨801663, 12222461, 28, 726⟩ := by
    refine certify (top := 12222470) (fuel := 1018) (low := (724)) block746 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block748 : Certified 12238855 ⟨802684, 12238843, 44, 720⟩ := by
    refine certify (top := 12238854) (fuel := 1021) (low := (714)) block747 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block749 : Certified 12255239 ⟨803670, 12255227, 48, 711⟩ := by
    refine certify (top := 12255238) (fuel := 986) (low := (696)) block748 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block750 : Certified 12271623 ⟨804683, 12271621, 8, 721⟩ := by
    refine certify (top := 12271622) (fuel := 1013) (low := (704)) block749 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block751 : Certified 12288007 ⟨805679, 12287999, 6, 726⟩ := by
    refine certify (top := 12288006) (fuel := 996) (low := (698)) block750 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block752 : Certified 12304391 ⟨806701, 12304373, 10, 735⟩ := by
    refine certify (top := 12304390) (fuel := 1022) (low := (713)) block751 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block753 : Certified 12320775 ⟨807738, 12320773, 20, 706⟩ := by
    refine certify (top := 12320774) (fuel := 1037) (low := (705)) block752 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block754 : Certified 12337159 ⟨808715, 12337133, 24, 723⟩ := by
    refine certify (top := 12337158) (fuel := 977) (low := (696)) block753 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block755 : Certified 12353543 ⟨809704, 12353533, 12, 707⟩ := by
    refine certify (top := 12353542) (fuel := 989) (low := (706)) block754 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block756 : Certified 12369927 ⟨810772, 12369919, 32, 686⟩ := by
    refine certify (top := 12369926) (fuel := 1068) (low := (670)) block755 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block757 : Certified 12386311 ⟨811761, 12386299, 6, 666⟩ := by
    refine certify (top := 12386310) (fuel := 989) (low := (664)) block756 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block758 : Certified 12402695 ⟨812762, 12402679, 12, 674⟩ := by
    refine certify (top := 12402694) (fuel := 1001) (low := (654)) block757 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block759 : Certified 12419079 ⟨813782, 12419063, 42, 711⟩ := by
    refine certify (top := 12419078) (fuel := 1020) (low := (663)) block758 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block760 : Certified 12435463 ⟨814785, 12435431, 10, 679⟩ := by
    refine certify (top := 12435462) (fuel := 1003) (low := (678)) block759 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block761 : Certified 12451847 ⟨815781, 12451843, 2, 680⟩ := by
    refine certify (top := 12451846) (fuel := 996) (low := (676)) block760 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block762 : Certified 12468231 ⟨816778, 12468229, 2, 643⟩ := by
    refine certify (top := 12468230) (fuel := 997) (low := (643)) block761 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block763 : Certified 12484615 ⟨817804, 12484609, 6, 636⟩ := by
    refine certify (top := 12484614) (fuel := 1026) (low := (635)) block762 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block764 : Certified 12500999 ⟨818755, 12500989, 12, 631⟩ := by
    refine certify (top := 12500998) (fuel := 951) (low := (626)) block763 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block765 : Certified 12517383 ⟨819767, 12517339, 20, 661⟩ := by
    refine certify (top := 12517382) (fuel := 1012) (low := (630)) block764 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block766 : Certified 12533767 ⟨820782, 12533753, 16, 689⟩ := by
    refine certify (top := 12533766) (fuel := 1015) (low := (659)) block765 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block767 : Certified 12550151 ⟨821758, 12550147, 24, 703⟩ := by
    refine certify (top := 12550150) (fuel := 976) (low := (678)) block766 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block768 : Certified 12566535 ⟨822737, 12566509, 36, 685⟩ := by
    refine certify (top := 12566534) (fuel := 979) (low := (678)) block767 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block769 : Certified 12582919 ⟨823749, 12582917, 24, 685⟩ := by
    refine certify (top := 12582918) (fuel := 1012) (low := (672)) block768 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block770 : Certified 12599303 ⟨824752, 12599297, 66, 677⟩ := by
    refine certify (top := 12599302) (fuel := 1003) (low := (674)) block769 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block771 : Certified 12615687 ⟨825768, 12615653, 30, 689⟩ := by
    refine certify (top := 12615686) (fuel := 1016) (low := (672)) block770 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block772 : Certified 12632071 ⟨826787, 12632057, 6, 689⟩ := by
    refine certify (top := 12632070) (fuel := 1019) (low := (679)) block771 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block773 : Certified 12648455 ⟨827785, 12648451, 12, 682⟩ := by
    refine certify (top := 12648454) (fuel := 998) (low := (669)) block772 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block774 : Certified 12664839 ⟨828769, 12664829, 22, 695⟩ := by
    refine certify (top := 12664838) (fuel := 984) (low := (682)) block773 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block775 : Certified 12681223 ⟨829785, 12681217, 8, 693⟩ := by
    refine certify (top := 12681222) (fuel := 1016) (low := (685)) block774 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block776 : Certified 12697607 ⟨830773, 12697579, 36, 699⟩ := by
    refine certify (top := 12697606) (fuel := 988) (low := (690)) block775 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block777 : Certified 12713991 ⟨831786, 12713989, 30, 686⟩ := by
    refine certify (top := 12713990) (fuel := 1013) (low := (670)) block776 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block778 : Certified 12730375 ⟨832798, 12730363, 14, 697⟩ := by
    refine certify (top := 12730374) (fuel := 1012) (low := (677)) block777 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block779 : Certified 12746759 ⟨833831, 12746737, 26, 646⟩ := by
    refine certify (top := 12746758) (fuel := 1033) (low := (643)) block778 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block780 : Certified 12763143 ⟨834839, 12763133, 10, 636⟩ := by
    refine certify (top := 12763142) (fuel := 1008) (low := (631)) block779 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block781 : Certified 12779527 ⟨835854, 12779483, 34, 616⟩ := by
    refine certify (top := 12779526) (fuel := 1015) (low := (616)) block780 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block782 : Certified 12795911 ⟨836832, 12795907, 30, 597⟩ := by
    refine certify (top := 12795910) (fuel := 978) (low := (590)) block781 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block783 : Certified 12812295 ⟨837842, 12812291, 48, 575⟩ := by
    refine certify (top := 12812294) (fuel := 1010) (low := (568)) block782 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block784 : Certified 12828679 ⟨838844, 12828661, 12, 581⟩ := by
    refine certify (top := 12828678) (fuel := 1002) (low := (568)) block783 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block785 : Certified 12845063 ⟨839844, 12845033, 46, 592⟩ := by
    refine certify (top := 12845062) (fuel := 1000) (low := (579)) block784 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block786 : Certified 12861447 ⟨840866, 12861427, 6, 614⟩ := by
    refine certify (top := 12861446) (fuel := 1022) (low := (589)) block785 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block787 : Certified 12877831 ⟨841863, 12877807, 50, 624⟩ := by
    refine certify (top := 12877830) (fuel := 997) (low := (601)) block786 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block788 : Certified 12894215 ⟨842860, 12894197, 10, 628⟩ := by
    refine certify (top := 12894214) (fuel := 997) (low := (615)) block787 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block789 : Certified 12910599 ⟨843827, 12910591, 14, 634⟩ := by
    refine certify (top := 12910598) (fuel := 967) (low := (624)) block788 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block790 : Certified 12926983 ⟨844809, 12926981, 24, 646⟩ := by
    refine certify (top := 12926982) (fuel := 982) (low := (627)) block789 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block791 : Certified 12943367 ⟨845799, 12943327, 30, 671⟩ := by
    refine certify (top := 12943366) (fuel := 990) (low := (643)) block790 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block792 : Certified 12959751 ⟨846797, 12959677, 8, 672⟩ := by
    refine certify (top := 12959750) (fuel := 998) (low := (655)) block791 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block793 : Certified 12976135 ⟨847798, 12976121, 12, 686⟩ := by
    refine certify (top := 12976134) (fuel := 1001) (low := (672)) block792 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block794 : Certified 12992519 ⟨848776, 12992501, 12, 670⟩ := by
    refine certify (top := 12992518) (fuel := 978) (low := (665)) block793 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block795 : Certified 13008903 ⟨849801, 13008883, 2, 667⟩ := by
    refine certify (top := 13008902) (fuel := 1025) (low := (654)) block794 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block796 : Certified 13025287 ⟨850803, 13025267, 36, 700⟩ := by
    refine certify (top := 13025286) (fuel := 1002) (low := (662)) block795 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block797 : Certified 13041671 ⟨851787, 13041661, 14, 684⟩ := by
    refine certify (top := 13041670) (fuel := 984) (low := (679)) block796 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block798 : Certified 13058055 ⟨852776, 13058029, 18, 688⟩ := by
    refine certify (top := 13058054) (fuel := 989) (low := (675)) block797 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block799 : Certified 13074439 ⟨853752, 13074433, 6, 671⟩ := by
    refine certify (top := 13074438) (fuel := 976) (low := (671)) block798 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block800 : Certified 13090823 ⟨854734, 13090793, 22, 676⟩ := by
    refine certify (top := 13090822) (fuel := 982) (low := (669)) block799 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block801 : Certified 13107207 ⟨855731, 13107197, 6, 648⟩ := by
    refine certify (top := 13107206) (fuel := 997) (low := (647)) block800 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block802 : Certified 13123591 ⟨856716, 13123589, 12, 630⟩ := by
    refine certify (top := 13123590) (fuel := 985) (low := (630)) block801 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block803 : Certified 13139975 ⟨857729, 13139947, 6, 621⟩ := by
    refine certify (top := 13139974) (fuel := 1013) (low := (619)) block802 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block804 : Certified 13156359 ⟨858720, 13156357, 20, 607⟩ := by
    refine certify (top := 13156358) (fuel := 991) (low := (601)) block803 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block805 : Certified 13172743 ⟨859708, 13172729, 12, 628⟩ := by
    refine certify (top := 13172742) (fuel := 988) (low := (591)) block804 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block806 : Certified 13189127 ⟨860729, 13189091, 4, 627⟩ := by
    refine certify (top := 13189126) (fuel := 1021) (low := (616)) block805 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block807 : Certified 13205511 ⟨861740, 13205509, 32, 648⟩ := by
    refine certify (top := 13205510) (fuel := 1011) (low := (622)) block806 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block808 : Certified 13221895 ⟨862737, 13221881, 4, 653⟩ := by
    refine certify (top := 13221894) (fuel := 997) (low := (633)) block807 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block809 : Certified 13238279 ⟨863735, 13238273, 10, 600⟩ := by
    refine certify (top := 13238278) (fuel := 998) (low := (600)) block808 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block810 : Certified 13254663 ⟨864738, 13254649, 8, 610⟩ := by
    refine certify (top := 13254662) (fuel := 1003) (low := (589)) block809 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block811 : Certified 13271047 ⟨865711, 13271039, 10, 631⟩ := by
    refine certify (top := 13271046) (fuel := 973) (low := (610)) block810 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block812 : Certified 13287431 ⟨866727, 13287397, 8, 632⟩ := by
    refine certify (top := 13287430) (fuel := 1016) (low := (617)) block811 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block813 : Certified 13303815 ⟨867718, 13303811, 12, 636⟩ := by
    refine certify (top := 13303814) (fuel := 991) (low := (616)) block812 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block814 : Certified 13320199 ⟨868735, 13320191, 22, 599⟩ := by
    refine certify (top := 13320198) (fuel := 1017) (low := (598)) block813 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block815 : Certified 13336583 ⟨869725, 13336577, 6, 610⟩ := by
    refine certify (top := 13336582) (fuel := 990) (low := (597)) block814 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block816 : Certified 13352967 ⟨870711, 13352959, 30, 610⟩ := by
    refine certify (top := 13352966) (fuel := 986) (low := (606)) block815 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block817 : Certified 13369351 ⟨871734, 13369333, 44, 602⟩ := by
    refine certify (top := 13369350) (fuel := 1023) (low := (595)) block816 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block818 : Certified 13385735 ⟨872717, 13385731, 32, 599⟩ := by
    refine certify (top := 13385734) (fuel := 983) (low := (596)) block817 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block819 : Certified 13402119 ⟨873727, 13402099, 36, 592⟩ := by
    refine certify (top := 13402118) (fuel := 1010) (low := (585)) block818 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block820 : Certified 13418503 ⟨874707, 13418501, 22, 602⟩ := by
    refine certify (top := 13418502) (fuel := 980) (low := (590)) block819 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block821 : Certified 13434887 ⟨875702, 13434853, 2, 618⟩ := by
    refine certify (top := 13434886) (fuel := 995) (low := (597)) block820 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block822 : Certified 13451271 ⟨876691, 13451257, 20, 624⟩ := by
    refine certify (top := 13451270) (fuel := 989) (low := (609)) block821 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block823 : Certified 13467655 ⟨877667, 13467653, 6, 625⟩ := by
    refine certify (top := 13467654) (fuel := 976) (low := (612)) block822 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block824 : Certified 13484039 ⟨878664, 13484017, 6, 617⟩ := by
    refine certify (top := 13484038) (fuel := 997) (low := (607)) block823 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block825 : Certified 13500423 ⟨879662, 13500419, 46, 652⟩ := by
    refine certify (top := 13500422) (fuel := 998) (low := (612)) block824 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block826 : Certified 13516807 ⟨880641, 13516787, 28, 662⟩ := by
    refine certify (top := 13516806) (fuel := 979) (low := (637)) block825 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block827 : Certified 13533191 ⟨881638, 13533161, 10, 667⟩ := by
    refine certify (top := 13533190) (fuel := 997) (low := (659)) block826 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block828 : Certified 13549575 ⟨882624, 13549559, 18, 641⟩ := by
    refine certify (top := 13549574) (fuel := 986) (low := (638)) block827 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block829 : Certified 13565959 ⟨883619, 13565953, 56, 611⟩ := by
    refine certify (top := 13565958) (fuel := 995) (low := (604)) block828 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block830 : Certified 13582343 ⟨884621, 13582297, 6, 617⟩ := by
    refine certify (top := 13582342) (fuel := 1002) (low := (606)) block829 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block831 : Certified 13598727 ⟨885625, 13598719, 26, 574⟩ := by
    refine certify (top := 13598726) (fuel := 1004) (low := (561)) block830 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block832 : Certified 13615111 ⟨886658, 13615109, 10, 582⟩ := by
    refine certify (top := 13615110) (fuel := 1033) (low := (565)) block831 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  exact block832

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma blocksTo947 (block832 : Certified 13615111 ⟨886658, 13615109, 10, 582⟩) :
    Certified 15485869 ⟨1000000, 15485867, 4, 343⟩ := by
  have block833 : Certified 13631495 ⟨887643, 13631491, 2, 583⟩ := by
    refine certify (top := 13631494) (fuel := 985) (low := (566)) block832 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block834 : Certified 13647879 ⟨888639, 13647869, 6, 581⟩ := by
    refine certify (top := 13647878) (fuel := 996) (low := (574)) block833 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block835 : Certified 13664263 ⟨889642, 13664257, 6, 587⟩ := by
    refine certify (top := 13664262) (fuel := 1003) (low := (565)) block834 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block836 : Certified 13680647 ⟨890670, 13680643, 6, 592⟩ := by
    refine certify (top := 13680646) (fuel := 1028) (low := (584)) block835 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block837 : Certified 13697031 ⟨891662, 13697023, 20, 591⟩ := by
    refine certify (top := 13697030) (fuel := 992) (low := (570)) block836 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block838 : Certified 13713415 ⟨892650, 13713397, 6, 596⟩ := by
    refine certify (top := 13713414) (fuel := 988) (low := (575)) block837 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block839 : Certified 13729799 ⟨893651, 13729783, 24, 608⟩ := by
    refine certify (top := 13729798) (fuel := 1001) (low := (596)) block838 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block840 : Certified 13746183 ⟨894633, 13746181, 2, 632⟩ := by
    refine certify (top := 13746182) (fuel := 982) (low := (600)) block839 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block841 : Certified 13762567 ⟨895637, 13762549, 2, 633⟩ := by
    refine certify (top := 13762566) (fuel := 1004) (low := (625)) block840 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block842 : Certified 13778951 ⟨896614, 13778929, 2, 601⟩ := by
    refine certify (top := 13778950) (fuel := 977) (low := (601)) block841 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block843 : Certified 13795335 ⟨897664, 13795307, 16, 629⟩ := by
    refine certify (top := 13795334) (fuel := 1050) (low := (601)) block842 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block844 : Certified 13811719 ⟨898651, 13811713, 26, 641⟩ := by
    refine certify (top := 13811718) (fuel := 987) (low := (627)) block843 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block845 : Certified 13828103 ⟨899637, 13828093, 2, 640⟩ := by
    refine certify (top := 13828102) (fuel := 986) (low := (636)) block844 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block846 : Certified 13844487 ⟨900645, 13844471, 22, 651⟩ := by
    refine certify (top := 13844486) (fuel := 1008) (low := (639)) block845 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block847 : Certified 13860871 ⟨901651, 13860859, 2, 645⟩ := by
    refine certify (top := 13860870) (fuel := 1006) (low := (640)) block846 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block848 : Certified 13877255 ⟨902655, 13877251, 2, 639⟩ := by
    refine certify (top := 13877254) (fuel := 1004) (low := (637)) block847 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block849 : Certified 13893639 ⟨903648, 13893637, 24, 649⟩ := by
    refine certify (top := 13893638) (fuel := 993) (low := (635)) block848 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block850 : Certified 13910023 ⟨904678, 13910003, 4, 646⟩ := by
    refine certify (top := 13910022) (fuel := 1030) (low := (641)) block849 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block851 : Certified 13926407 ⟨905678, 13926403, 12, 646⟩ := by
    refine certify (top := 13926406) (fuel := 1000) (low := (624)) block850 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block852 : Certified 13942791 ⟨906668, 13942783, 14, 666⟩ := by
    refine certify (top := 13942790) (fuel := 990) (low := (640)) block851 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block853 : Certified 13959175 ⟨907633, 13959163, 12, 645⟩ := by
    refine certify (top := 13959174) (fuel := 965) (low := (641)) block852 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block854 : Certified 13975559 ⟨908608, 13975541, 4, 636⟩ := by
    refine certify (top := 13975558) (fuel := 975) (low := (629)) block853 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block855 : Certified 13991943 ⟨909581, 13991933, 22, 650⟩ := by
    refine certify (top := 13991942) (fuel := 973) (low := (635)) block854 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block856 : Certified 14008327 ⟨910567, 14008307, 34, 658⟩ := by
    refine certify (top := 14008326) (fuel := 986) (low := (645)) block855 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block857 : Certified 14024711 ⟨911572, 14024707, 36, 635⟩ := by
    refine certify (top := 14024710) (fuel := 1005) (low := (623)) block856 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block858 : Certified 14041095 ⟨912578, 14041087, 6, 610⟩ := by
    refine certify (top := 14041094) (fuel := 1006) (low := (607)) block857 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block859 : Certified 14057479 ⟨913537, 14057467, 26, 571⟩ := by
    refine certify (top := 14057478) (fuel := 959) (low := (564)) block858 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block860 : Certified 14073863 ⟨914550, 14073853, 6, 576⟩ := by
    refine certify (top := 14073862) (fuel := 1013) (low := (562)) block859 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block861 : Certified 14090247 ⟨915555, 14090239, 6, 589⟩ := by
    refine certify (top := 14090246) (fuel := 1005) (low := (572)) block860 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block862 : Certified 14106631 ⟨916543, 14106619, 8, 554⟩ := by
    refine certify (top := 14106630) (fuel := 988) (low := (551)) block861 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block863 : Certified 14123015 ⟨917563, 14123009, 6, 554⟩ := by
    refine certify (top := 14123014) (fuel := 1020) (low := (540)) block862 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block864 : Certified 14139399 ⟨918562, 14139397, 36, 536⟩ := by
    refine certify (top := 14139398) (fuel := 999) (low := (532)) block863 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block865 : Certified 14155783 ⟨919552, 14155777, 14, 533⟩ := by
    refine certify (top := 14155782) (fuel := 990) (low := (527)) block864 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block866 : Certified 14172167 ⟨920541, 14172161, 30, 534⟩ := by
    refine certify (top := 14172166) (fuel := 989) (low := (515)) block865 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block867 : Certified 14188551 ⟨921520, 14188549, 20, 524⟩ := by
    refine certify (top := 14188550) (fuel := 979) (low := (516)) block866 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block868 : Certified 14204935 ⟨922480, 14204923, 6, 514⟩ := by
    refine certify (top := 14204934) (fuel := 960) (low := (508)) block867 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block869 : Certified 14221319 ⟨923485, 14221309, 12, 535⟩ := by
    refine certify (top := 14221318) (fuel := 1005) (low := (508)) block868 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block870 : Certified 14237703 ⟨924489, 14237681, 4, 533⟩ := by
    refine certify (top := 14237702) (fuel := 1004) (low := (523)) block869 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block871 : Certified 14254087 ⟨925476, 14254073, 114, 529⟩ := by
    refine certify (top := 14254086) (fuel := 987) (low := (518)) block870 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block872 : Certified 14270471 ⟨926478, 14270467, 6, 541⟩ := by
    refine certify (top := 14270470) (fuel := 1002) (low := (520)) block871 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block873 : Certified 14286855 ⟨927495, 14286809, 10, 529⟩ := by
    refine certify (top := 14286854) (fuel := 1017) (low := (518)) block872 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block874 : Certified 14303239 ⟨928481, 14303221, 8, 553⟩ := by
    refine certify (top := 14303238) (fuel := 986) (low := (526)) block873 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block875 : Certified 14319623 ⟨929499, 14319601, 18, 532⟩ := by
    refine certify (top := 14319622) (fuel := 1018) (low := (522)) block874 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block876 : Certified 14336007 ⟨930476, 14335963, 2, 533⟩ := by
    refine certify (top := 14336006) (fuel := 977) (low := (520)) block875 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block877 : Certified 14352391 ⟨931494, 14352389, 22, 538⟩ := by
    refine certify (top := 14352390) (fuel := 1018) (low := (532)) block876 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block878 : Certified 14368775 ⟨932504, 14368763, 16, 555⟩ := by
    refine certify (top := 14368774) (fuel := 1010) (low := (531)) block877 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block879 : Certified 14385159 ⟨933519, 14385139, 18, 569⟩ := by
    refine certify (top := 14385158) (fuel := 1015) (low := (554)) block878 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block880 : Certified 14401543 ⟨934528, 14401529, 6, 568⟩ := by
    refine certify (top := 14401542) (fuel := 1009) (low := (566)) block879 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block881 : Certified 14417927 ⟨935511, 14417881, 12, 568⟩ := by
    refine certify (top := 14417926) (fuel := 983) (low := (563)) block880 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block882 : Certified 14434311 ⟨936493, 14434307, 10, 554⟩ := by
    refine certify (top := 14434310) (fuel := 982) (low := (544)) block881 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block883 : Certified 14450695 ⟨937485, 14450669, 28, 515⟩ := by
    refine certify (top := 14450694) (fuel := 992) (low := (513)) block882 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block884 : Certified 14467079 ⟨938464, 14467021, 12, 503⟩ := by
    refine certify (top := 14467078) (fuel := 979) (low := (497)) block883 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block885 : Certified 14483463 ⟨939485, 14483437, 6, 493⟩ := by
    refine certify (top := 14483462) (fuel := 1021) (low := (477)) block884 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block886 : Certified 14499847 ⟨940447, 14499841, 2, 494⟩ := by
    refine certify (top := 14499846) (fuel := 962) (low := (491)) block885 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block887 : Certified 14516231 ⟨941433, 14516219, 6, 489⟩ := by
    refine certify (top := 14516230) (fuel := 986) (low := (484)) block886 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block888 : Certified 14532615 ⟨942432, 14532613, 2, 484⟩ := by
    refine certify (top := 14532614) (fuel := 999) (low := (479)) block887 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block889 : Certified 14548999 ⟨943417, 14548997, 18, 499⟩ := by
    refine certify (top := 14548998) (fuel := 985) (low := (471)) block888 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block890 : Certified 14565383 ⟨944424, 14565367, 8, 495⟩ := by
    refine certify (top := 14565382) (fuel := 1007) (low := (481)) block889 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block891 : Certified 14581767 ⟨945437, 14581757, 18, 503⟩ := by
    refine certify (top := 14581766) (fuel := 1013) (low := (488)) block890 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block892 : Certified 14598151 ⟨946444, 14598127, 18, 514⟩ := by
    refine certify (top := 14598150) (fuel := 1007) (low := (499)) block891 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block893 : Certified 14614535 ⟨947404, 14614507, 18, 515⟩ := by
    refine certify (top := 14614534) (fuel := 960) (low := (509)) block892 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block894 : Certified 14630919 ⟨948378, 14630909, 22, 546⟩ := by
    refine certify (top := 14630918) (fuel := 974) (low := (508)) block893 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block895 : Certified 14647303 ⟨949354, 14647273, 6, 543⟩ := by
    refine certify (top := 14647302) (fuel := 976) (low := (538)) block894 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block896 : Certified 14663687 ⟨950348, 14663681, 22, 529⟩ := by
    refine certify (top := 14663686) (fuel := 994) (low := (525)) block895 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block897 : Certified 14680071 ⟨951351, 14680067, 4, 516⟩ := by
    refine certify (top := 14680070) (fuel := 1003) (low := (508)) block896 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block898 : Certified 14696455 ⟨952364, 14696447, 16, 511⟩ := by
    refine certify (top := 14696454) (fuel := 1013) (low := (501)) block897 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block899 : Certified 14712839 ⟨953341, 14712811, 12, 483⟩ := by
    refine certify (top := 14712838) (fuel := 977) (low := (473)) block898 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block900 : Certified 14729223 ⟨954338, 14729207, 4, 490⟩ := by
    refine certify (top := 14729222) (fuel := 997) (low := (483)) block899 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block901 : Certified 14745607 ⟨955331, 14745559, 12, 486⟩ := by
    refine certify (top := 14745606) (fuel := 993) (low := (477)) block900 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block902 : Certified 14761991 ⟨956332, 14761961, 24, 483⟩ := by
    refine certify (top := 14761990) (fuel := 1001) (low := (476)) block901 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block903 : Certified 14778375 ⟨957356, 14778373, 6, 476⟩ := by
    refine certify (top := 14778374) (fuel := 1024) (low := (471)) block902 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block904 : Certified 14794759 ⟨958331, 14794729, 8, 458⟩ := by
    refine certify (top := 14794758) (fuel := 975) (low := (458)) block903 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block905 : Certified 14811143 ⟨959332, 14811133, 26, 471⟩ := by
    refine certify (top := 14811142) (fuel := 1001) (low := (447)) block904 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block906 : Certified 14827527 ⟨960315, 14827523, 12, 476⟩ := by
    refine certify (top := 14827526) (fuel := 983) (low := (464)) block905 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block907 : Certified 14843911 ⟨961332, 14843903, 6, 494⟩ := by
    refine certify (top := 14843910) (fuel := 1017) (low := (473)) block906 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block908 : Certified 14860295 ⟨962306, 14860283, 34, 470⟩ := by
    refine certify (top := 14860294) (fuel := 974) (low := (463)) block907 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block909 : Certified 14876679 ⟨963300, 14876657, 6, 425⟩ := by
    refine certify (top := 14876678) (fuel := 994) (low := (423)) block908 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block910 : Certified 14893063 ⟨964274, 14893057, 8, 411⟩ := by
    refine certify (top := 14893062) (fuel := 974) (low := (401)) block909 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block911 : Certified 14909447 ⟨965250, 14909441, 12, 361⟩ := by
    refine certify (top := 14909446) (fuel := 976) (low := (360)) block910 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block912 : Certified 14925831 ⟨966233, 14925829, 8, 347⟩ := by
    refine certify (top := 14925830) (fuel := 983) (low := (347)) block911 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block913 : Certified 14942215 ⟨967230, 14942209, 12, 349⟩ := by
    refine certify (top := 14942214) (fuel := 997) (low := (330)) block912 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block914 : Certified 14958599 ⟨968237, 14958569, 42, 369⟩ := by
    refine certify (top := 14958598) (fuel := 1007) (low := (342)) block913 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block915 : Certified 14974983 ⟨969196, 14974979, 48, 382⟩ := by
    refine certify (top := 14974982) (fuel := 959) (low := (365)) block914 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block916 : Certified 14991367 ⟨970174, 14991349, 36, 371⟩ := by
    refine certify (top := 14991366) (fuel := 978) (low := (361)) block915 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block917 : Certified 15007751 ⟨971172, 15007723, 2, 366⟩ := by
    refine certify (top := 15007750) (fuel := 998) (low := (351)) block916 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block918 : Certified 15024135 ⟨972165, 15024133, 2, 345⟩ := by
    refine certify (top := 15024134) (fuel := 993) (low := (345)) block917 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block919 : Certified 15040519 ⟨973167, 15040489, 20, 352⟩ := by
    refine certify (top := 15040518) (fuel := 1002) (low := (338)) block918 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block920 : Certified 15056903 ⟨974158, 15056869, 8, 317⟩ := by
    refine certify (top := 15056902) (fuel := 991) (low := (314)) block919 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block921 : Certified 15073287 ⟨975128, 15073277, 60, 320⟩ := by
    refine certify (top := 15073286) (fuel := 970) (low := (308)) block920 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block922 : Certified 15089671 ⟨976130, 15089651, 12, 308⟩ := by
    refine certify (top := 15089670) (fuel := 1002) (low := (303)) block921 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block923 : Certified 15106055 ⟨977117, 15106051, 8, 313⟩ := by
    refine certify (top := 15106054) (fuel := 987) (low := (285)) block922 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block924 : Certified 15122439 ⟨978098, 15122413, 6, 301⟩ := by
    refine certify (top := 15122438) (fuel := 981) (low := (297)) block923 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block925 : Certified 15138823 ⟨979097, 15138821, 28, 291⟩ := by
    refine certify (top := 15138822) (fuel := 999) (low := (290)) block924 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block926 : Certified 15155207 ⟨980073, 15155167, 36, 269⟩ := by
    refine certify (top := 15155206) (fuel := 976) (low := (266)) block925 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block927 : Certified 15171591 ⟨981099, 15171539, 16, 230⟩ := by
    refine certify (top := 15171590) (fuel := 1026) (low := (228)) block926 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block928 : Certified 15187975 ⟨982055, 15187943, 10, 224⟩ := by
    refine certify (top := 15187974) (fuel := 956) (low := (218)) block927 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block929 : Certified 15204359 ⟨983028, 15204349, 12, 229⟩ := by
    refine certify (top := 15204358) (fuel := 973) (low := (208)) block928 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block930 : Certified 15220743 ⟨984024, 15220741, 2, 262⟩ := by
    refine certify (top := 15220742) (fuel := 996) (low := (225)) block929 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block931 : Certified 15237127 ⟨985021, 15237113, 54, 271⟩ := by
    refine certify (top := 15237126) (fuel := 997) (low := (255)) block930 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block932 : Certified 15253511 ⟨986023, 15253501, 2, 263⟩ := by
    refine certify (top := 15253510) (fuel := 1002) (low := (253)) block931 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block933 : Certified 15269895 ⟨987025, 15269869, 18, 236⟩ := by
    refine certify (top := 15269894) (fuel := 1002) (low := (235)) block932 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block934 : Certified 15286279 ⟨988020, 15286267, 6, 252⟩ := by
    refine certify (top := 15286278) (fuel := 995) (low := (226)) block933 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block935 : Certified 15302663 ⟨989014, 15302647, 6, 288⟩ := by
    refine certify (top := 15302662) (fuel := 994) (low := (250)) block934 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block936 : Certified 15319047 ⟨990007, 15319043, 6, 319⟩ := by
    refine certify (top := 15319046) (fuel := 993) (low := (283)) block935 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block937 : Certified 15335431 ⟨990983, 15335407, 14, 315⟩ := by
    refine certify (top := 15335430) (fuel := 976) (low := (296)) block936 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block938 : Certified 15351815 ⟨991987, 15351797, 4, 303⟩ := by
    refine certify (top := 15351814) (fuel := 1004) (low := (298)) block937 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block939 : Certified 15368199 ⟨992984, 15368189, 28, 313⟩ := by
    refine certify (top := 15368198) (fuel := 997) (low := (303)) block938 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block940 : Certified 15384583 ⟨993929, 15384581, 10, 326⟩ := by
    refine certify (top := 15384582) (fuel := 945) (low := (311)) block939 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block941 : Certified 15400967 ⟨994888, 15400951, 2, 349⟩ := by
    refine certify (top := 15400966) (fuel := 959) (low := (324)) block940 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block942 : Certified 15417351 ⟨995872, 15417343, 24, 369⟩ := by
    refine certify (top := 15417350) (fuel := 984) (low := (342)) block941 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block943 : Certified 15433735 ⟨996861, 15433727, 54, 394⟩ := by
    refine certify (top := 15433734) (fuel := 989) (low := (364)) block942 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block944 : Certified 15450119 ⟨997826, 15450107, 6, 380⟩ := by
    refine certify (top := 15450118) (fuel := 965) (low := (372)) block943 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block945 : Certified 15466503 ⟨998841, 15466501, 2, 351⟩ := by
    refine certify (top := 15466502) (fuel := 1015) (low := (346)) block944 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block946 : Certified 15482887 ⟨999821, 15482861, 10, 338⟩ := by
    refine certify (top := 15482886) (fuel := 980) (low := (329)) block945 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  have block947 : Certified 15485869 ⟨1000000, 15485867, 4, 343⟩ := by
    refine certify (top := 15485868) (fuel := 179) (low := (336)) block946 ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  exact block947

lemma throughMinimum : Certified 2631531 ⟨191999, 2631529, 2, -303⟩ :=
  (blocksTo161 (blocksTo80 block0))

lemma attains_floor : a 191999 = -303 := throughMinimum.1.2.2.2.2

lemma throughMillion : Certified 15485869 ⟨1000000, 15485867, 4, 343⟩ :=
  (blocksTo947 (blocksTo832 (blocksTo720 (blocksTo608 (blocksTo496 (blocksTo384 (blocksTo272 throughMinimum)))))))

end OMA.PrimeGapFloor

theorem OMA.solution : OMA.R_OeisA92243_conjecture2_R1.H1 :=
  OMA.PrimeGapFloor.throughMillion.2
