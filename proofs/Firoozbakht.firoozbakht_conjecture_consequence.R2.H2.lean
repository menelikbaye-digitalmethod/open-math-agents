import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2

/-! # Verified finite endpoint inequality for Firoozbakht R2.H2

We prove `0 <= Nat.primeCounting 1772201 - Chebyshev.theta 1772201 / log 1772201 - (1772201 / (log 1772201)^2 + 2 * 1772201 / (log 1772201)^3)`
by rewriting `pi(N) - theta(N) / log N = sum_{p <= N, p prime} (1 - log p / log N)` and lower-bounding
this nonnegative sum over 216 disjoint blocks of 4096 odd numbers via a verified bitmask Eratosthenes sieve.
-/

namespace FiroozR2H2

abbrev Bit (word i : ℕ) := word.testBit i = true

def repeatMarks (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, k =>
    if k = 0 then 0 else
      let h := k / 2
      let lower := repeatMarks p d h
      let upper := lower <<< (p * h)
      let extra := if k % 2 = 1 then 1 <<< (p * (2 * h)) else 0
      lower ||| (upper ||| extra)

private lemma or_bit {a b i : ℕ} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by
  simp [Bit]

private lemma shift_bit {a s i : ℕ} : Bit (a <<< s) i ↔ s ≤ i ∧ Bit a (i - s) := by
  simp [Bit]

private lemma one_mark {s i : ℕ} : Bit (1 <<< s) i ↔ i = s := by
  rw [shift_bit]
  by_cases h : s ≤ i
  · simp only [h, true_and, Bit, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  · simp [h]
    omega

private lemma repeatMarks_bit (p d k i : ℕ) (hk : k < 2 ^ d) :
    Bit (repeatMarks p d k) i ↔ ∃ j < k, i = p * j := by
  induction d generalizing k i with
  | zero =>
    have : k = 0 := by simpa using hk
    subst k
    simp [Bit, repeatMarks]
  | succ d ih =>
    by_cases hz : k = 0
    · subst k; simp [repeatMarks, Bit]
    rw [repeatMarks, if_neg hz]
    dsimp only
    have hd : k / 2 < 2 ^ d := by rw [Nat.pow_succ] at hk; omega
    rw [or_bit, or_bit, shift_bit, ih (k / 2) i hd, ih (k / 2) (i - p * (k / 2)) hd]
    constructor
    · rintro (⟨j, hj, eq⟩ | ⟨hle, j, hj, hq⟩ | tail)
      · exact ⟨j, by omega, eq⟩
      · refine ⟨k / 2 + j, by omega, ?_⟩
        rw [Nat.mul_add]
        omega
      · by_cases h : k % 2 = 1
        · rw [if_pos h, one_mark] at tail
          exact ⟨2 * (k / 2), by omega, tail⟩
        · rw [if_neg h] at tail
          simp [Bit] at tail
    · rintro ⟨j, hj, rfl⟩
      by_cases hj' : j < k / 2
      · exact Or.inl ⟨j, hj', rfl⟩
      · right
        by_cases hhigh : j < 2 * (k / 2)
        · left
          exact ⟨Nat.mul_le_mul_left p (by omega), j - k / 2, by omega,
            (Nat.mul_sub p j (k / 2)).symm⟩
        · right
          have h0 : k % 2 = 1 := by omega
          have h1 : j = 2 * (k / 2) := by omega
          rw [if_pos h0, one_mark, h1]

def primeMarks0 (p depth width : ℕ) : ℕ :=
  let s := p * p / 2
  if s < width then
    repeatMarks p depth (1 + (width - 1 - s) / p) <<< s
  else 0

def composite0 (ps : List ℕ) (depth width : ℕ) : ℕ :=
  ps.foldr (fun p mask => primeMarks0 p depth width ||| mask) 1

private lemma mark0_contains {p d width i j : ℕ} (hp : 0 < p)
    (hw : width < 2 ^ d) (hi : i < width) (hj : i = p * p / 2 + p * j) :
    Bit (primeMarks0 p d width) i := by
  let s := p * p / 2
  have hs : s < width := by dsimp [s]; omega
  have hcount : j < 1 + (width - 1 - s) / p := by
    have hm : j * p ≤ width - 1 - s := by dsimp [s]; rw [Nat.mul_comm]; omega
    have hdiv := (Nat.le_div_iff_mul_le hp).mpr hm
    omega
  have hdepth : 1 + (width - 1 - s) / p < 2 ^ d := by
    have hd := Nat.div_le_self (width - 1 - s) p
    omega
  unfold primeMarks0
  dsimp only
  rw [if_pos hs, shift_bit]
  refine ⟨by omega, (repeatMarks_bit p d _ _ hdepth).mpr ⟨j, hcount, ?_⟩⟩
  omega

private lemma marked0_if_mem {ps : List ℕ} {p depth width i : ℕ}
    (hp : p ∈ ps) (hm : Bit (primeMarks0 p depth width) i) :
    Bit (composite0 ps depth width) i := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    change Bit (primeMarks0 q depth width ||| composite0 ps depth width) i
    rw [or_bit]
    rcases List.mem_cons.mp hp with rfl | h
    · exact Or.inl hm
    · exact Or.inr (ih h)

private lemma unit_marked0 (ps : List ℕ) (depth width : ℕ) :
    Bit (composite0 ps depth width) 0 := by
  induction ps with
  | nil => simp [composite0, Bit]
  | cons p ps ih =>
    change Bit (primeMarks0 p depth width ||| composite0 ps depth width) 0
    exact or_bit.mpr (Or.inr ih)

private lemma unmarked_prime0 {ps : List ℕ} {bound depth width i : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p % 2 = 1 → p ∈ ps)
    (hwidth : width < 2 ^ depth) (hi : i < width)
    (hxbound : 2 * i + 1 < (bound + 1) ^ 2)
    (hx : (composite0 ps depth width).testBit i = false) :
    (2 * i + 1).Prime := by
  let x := 2 * i + 1
  have hpos : 0 < x := by dsimp [x]; omega
  have hn : x ≠ 1 := by
    intro eq
    have hz : i = 0 := by dsimp [x] at eq; omega
    subst hz
    have hu := unit_marked0 ps depth width
    change (composite0 ps depth width).testBit 0 = true at hu
    rw [hx] at hu
    contradiction
  by_contra notPrime
  let p := x.minFac
  have hprime : p.Prime := Nat.minFac_prime hn
  have hsq : p ^ 2 ≤ x := Nat.minFac_sq_le_self hpos notPrime
  have hsmall : p ≤ bound := by
    by_contra! h
    have hs : (bound + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    change x < (bound + 1) ^ 2 at hxbound
    omega
  obtain ⟨q, eq⟩ := Nat.minFac_dvd x
  change x = p * q at eq
  have hodd : x % 2 = 1 := by dsimp [x]; omega
  have hop : p % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ p := by omega
    have : 2 ∣ x := dvd_trans h2 ⟨q, eq⟩
    omega
  have hoq : q % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ q := by omega
    have : 2 ∣ x := dvd_trans h2 ⟨p, by rw [eq, Nat.mul_comm]⟩
    omega
  have hp : 0 < p := hprime.pos
  have hord : p ≤ q := by
    rw [eq, pow_two] at hsq
    exact Nat.le_of_mul_le_mul_left hsq hp
  let j := (q - p) / 2
  have hqp : q = p + 2 * j := by dsimp [j]; omega
  have hmul : p * q = p * p + 2 * (p * j) := by rw [hqp]; ring
  have hsqodd : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hop]
  have hline : i = p * p / 2 + p * j := by dsimp [x] at eq; omega
  have hh := marked0_if_mem (complete p hsmall hprime hop) (mark0_contains hp hwidth hi hline)
  change (composite0 ps depth width).testBit i = true at hh
  rw [hx] at hh
  contradiction

def population (width word : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width, (word.testBit i).toNat

private lemma pop_divide (left right word : ℕ) :
    population (left + right) word = population left word + population right (word >>> left) := by
  unfold population
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_shiftRight]

private lemma pop_crop (width word : ℕ) :
    population width (word % (1 <<< width)) = population width word := by
  unfold population
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow]
  simp [Finset.mem_range.mp hi]

private def octet (word : ℕ) : ℕ :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4 * (word % 256))) % 16

set_option maxRecDepth 30000 in
private lemma octet_table : ∀ i : Fin 256, octet i.val = population 8 i.val := by decide +kernel

private lemma octet_exact (word : ℕ) : octet word = population 8 word := by
  have ht := octet_table ⟨word % 256, Nat.mod_lt _ (by decide)⟩
  have hl : octet (word % 256) = octet word := by simp [octet]
  rw [hl] at ht
  exact ht.trans (pop_crop 8 word)

private def pop32 (word : ℕ) : ℕ :=
  octet word + (octet (word >>> 8) + (octet (word >>> 16) + octet (word >>> 24)))

private lemma pop32_exact (word : ℕ) : pop32 word = population 32 word := by
  rw [show (32 : ℕ) = 8 + (8 + (8 + 8)) by decide, pop_divide 8 24, pop_divide 8 16, pop_divide 8 8]
  simp only [pop32, octet_exact, ← Nat.shiftRight_add]

private def blkWidth (n : ℕ) : ℕ := 32 * 2 ^ n

private lemma double_blkWidth (n : ℕ) : blkWidth (n + 1) = blkWidth n + blkWidth n := by
  simp [blkWidth, Nat.pow_succ, Nat.mul_two, Nat.mul_add]

private lemma pop_full (n : ℕ) : population n ((1 <<< n) - 1) = n := by
  unfold population
  calc
    _ = ∑ _i ∈ Finset.range n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      simp [Finset.mem_range.mp hi]
    _ = n := by simp

def countBlock : ℕ → ℕ → ℕ
  | 0, word =>
    if word = 0 then 0
    else if word = (1 <<< blkWidth 0) - 1 then blkWidth 0
    else pop32 word
  | step + 1, word =>
    if word = 0 then 0
    else if word = (1 <<< blkWidth (step + 1)) - 1 then blkWidth (step + 1)
    else
      let half := blkWidth step
      countBlock step (word % (1 <<< half)) + countBlock step (word >>> half)

private lemma countBlock_exact (depth word : ℕ) :
    countBlock depth word = population (blkWidth depth) word := by
  induction depth generalizing word with
  | zero =>
    by_cases h0 : word = 0
    · subst word; simp [countBlock, population]
    · by_cases hf : word = (1 <<< blkWidth 0) - 1
      · rw [countBlock, if_neg h0, if_pos hf, hf, pop_full]
      · rw [countBlock, if_neg h0, if_neg hf]
        exact pop32_exact word
  | succ depth ih =>
    by_cases h0 : word = 0
    · subst word; simp [countBlock, population]
    · by_cases hf : word = (1 <<< blkWidth (depth + 1)) - 1
      · rw [countBlock, if_neg h0, if_pos hf, hf, pop_full]
      · rw [countBlock, if_neg h0, if_neg hf]
        dsimp only
        rw [ih, ih, double_blkWidth, pop_divide, pop_crop]

private lemma pop_card_eq (width word : ℕ) :
    population width word = ((Finset.range width).filter (fun i => word.testBit i)).card := by
  classical
  calc
    population width word = ∑ i ∈ Finset.range width, (if word.testBit i then (1 : ℕ) else 0) := by
      unfold population
      apply Finset.sum_congr rfl
      intro i _
      cases word.testBit i <;> decide
    _ = _ := by simp

def oddPrimes : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
  139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
  229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
  521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
  619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
  733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
  839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947,
  953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051,
  1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
  1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289,
  1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327
]

def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

set_option maxRecDepth 200000 in
private lemma oddPrimes_check :
    ∀ p : Fin 1332, p.val % 2 = 1 → 3 ≤ p.val →
      (∀ d ∈ smallDivs, d * d ≤ p.val → p.val % d ≠ 0) → p.val ∈ oddPrimes := by
  decide +kernel

private lemma oddPrimes_complete : ∀ p ≤ 1331, p.Prime → p % 2 = 1 → p ∈ oddPrimes := by
  intro p hp hpr hodd
  have h3 : 3 ≤ p := by have := hpr.two_le; omega
  refine oddPrimes_check ⟨p, by omega⟩ hodd h3 ?_
  intro d hd hdsq hmod
  have hd2 : 2 ≤ d := by
    simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  have hlt : d < p := by nlinarith
  rcases hpr.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

def blockParams : List (ℕ × ℕ) := [
  (12, 6938), (13, 6939), (14, 4055), (14, 6939), (15, 2232), (15, 4056), (15, 5599), (15, 6939),
  (16, 1178), (16, 2232), (16, 3185), (16, 4056), (16, 4857), (16, 5599), (16, 6291), (16, 6939),
  (17, 607), (17, 1178), (17, 1719), (17, 2232), (17, 2720), (17, 3185), (17, 3630), (17, 4056),
  (17, 4464), (17, 4857), (17, 5235), (17, 5599), (17, 5951), (17, 6291), (17, 6621), (17, 6939),
  (18, 308), (18, 607), (18, 897), (18, 1178), (18, 1452), (18, 1719), (18, 1979), (18, 2232),
  (18, 2479), (18, 2720), (18, 2955), (18, 3185), (18, 3410), (18, 3630), (18, 3845), (18, 4056),
  (18, 4262), (18, 4464), (18, 4663), (18, 4857), (18, 5048), (18, 5235), (18, 5419), (18, 5600),
  (18, 5777), (18, 5951), (18, 6123), (18, 6291), (18, 6457), (18, 6621), (18, 6781), (18, 6940),
  (19, 156), (19, 308), (19, 459), (19, 607), (19, 753), (19, 897), (19, 1038), (19, 1178),
  (19, 1316), (19, 1452), (19, 1587), (19, 1719), (19, 1850), (19, 1979), (19, 2106), (19, 2232),
  (19, 2356), (19, 2479), (19, 2600), (19, 2720), (19, 2838), (19, 2955), (19, 3071), (19, 3185),
  (19, 3298), (19, 3410), (19, 3521), (19, 3630), (19, 3738), (19, 3845), (19, 3951), (19, 4056),
  (19, 4160), (19, 4262), (19, 4364), (19, 4464), (19, 4564), (19, 4663), (19, 4760), (19, 4857),
  (19, 4953), (19, 5048), (19, 5142), (19, 5235), (19, 5327), (19, 5419), (19, 5510), (19, 5600),
  (19, 5689), (19, 5777), (19, 5865), (19, 5951), (19, 6037), (19, 6123), (19, 6207), (19, 6291),
  (19, 6375), (19, 6457), (19, 6539), (19, 6621), (19, 6701), (19, 6781), (19, 6861), (19, 6940),
  (20, 78), (20, 156), (20, 232), (20, 308), (20, 384), (20, 459), (20, 533), (20, 607),
  (20, 680), (20, 753), (20, 825), (20, 897), (20, 968), (20, 1038), (20, 1109), (20, 1178),
  (20, 1248), (20, 1316), (20, 1385), (20, 1452), (20, 1520), (20, 1587), (20, 1653), (20, 1719),
  (20, 1785), (20, 1850), (20, 1914), (20, 1979), (20, 2043), (20, 2106), (20, 2169), (20, 2232),
  (20, 2294), (20, 2356), (20, 2418), (20, 2479), (20, 2540), (20, 2600), (20, 2660), (20, 2720),
  (20, 2779), (20, 2838), (20, 2897), (20, 2955), (20, 3013), (20, 3071), (20, 3128), (20, 3185),
  (20, 3242), (20, 3298), (20, 3354), (20, 3410), (20, 3465), (20, 3521), (20, 3575), (20, 3630),
  (20, 3684), (20, 3738), (20, 3792), (20, 3845), (20, 3898), (20, 3951), (20, 4004), (20, 4056),
  (20, 4108), (20, 4160), (20, 4211), (20, 4262), (20, 4313), (20, 4364), (20, 4414), (20, 4464),
  (20, 4514), (20, 4564), (20, 4613), (20, 4663), (20, 4712), (20, 4760), (20, 4809), (20, 4857),
  (20, 4905), (20, 4953), (20, 5000), (20, 5048), (20, 5095), (20, 5142), (20, 5189), (20, 5235)
]

def checkParamAt (k e a : ℕ) : Bool :=
  let hi := 8192 * k + 8191
  decide (24 * 10000 ^ 4 * hi ≤
    2 ^ e * (24 * 10000 ^ 4 + 24 * 10000 ^ 3 * a + 12 * 10000 ^ 2 * a ^ 2 + 4 * 10000 * a ^ 3 + a ^ 4)) &&
  decide (e * 6931471808 + a * 1000000 ≤ 143877000000)

def checkParams : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | k, (e, a) :: rest => checkParamAt k e a && checkParams (k + 1) rest

set_option maxRecDepth 50000 in
private lemma blockParams_ok : checkParams 0 blockParams = true := by decide +kernel

private lemma blockParams_len : blockParams.length = 216 := by decide +kernel

def accumBlocks : ℕ → List (ℕ × ℕ) → ℕ × ℕ × ℕ
  | _, [] => (0, 0, 0)
  | word, (e, a) :: rest =>
    let c := 4096 - countBlock 7 (word % (1 <<< 4096))
    let res := accumBlocks (word >>> 4096) rest
    (c + res.1, c * e + res.2.1, c * a + res.2.2)

set_option maxRecDepth 200000 in
private lemma accum_val :
    accumBlocks (composite0 oddPrimes 20 884736) blockParams = (132936, 2485080, 480092035) := by
  decide +kernel

private lemma log_le_of_taylor {b e a : ℕ} (hb : 0 < b)
    (ht : 24 * 10000 ^ 4 * b ≤
      2 ^ e * (24 * 10000 ^ 4 + 24 * 10000 ^ 3 * a + 12 * 10000 ^ 2 * a ^ 2 +
        4 * 10000 * a ^ 3 + a ^ 4)) :
    Real.log (b : ℝ) ≤ (e : ℝ) * Real.log 2 + (a : ℝ) / 10000 := by
  set r : ℝ := (a : ℝ) / 10000
  have hr : 0 ≤ r := by positivity
  have hexp := Real.sum_le_exp_of_nonneg hr 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at hexp
  have hpoly : (b : ℝ) ≤ (2 : ℝ) ^ e * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24) := by
    have htr : (24 * 10000 ^ 4 * b : ℝ) ≤
        (2 : ℝ) ^ e * (24 * 10000 ^ 4 + 24 * 10000 ^ 3 * (a : ℝ) +
          12 * 10000 ^ 2 * (a : ℝ) ^ 2 + 4 * 10000 * (a : ℝ) ^ 3 + (a : ℝ) ^ 4) := by
      exact_mod_cast ht
    have hpos : (0 : ℝ) < 24 * 10000 ^ 4 := by norm_num
    have heq : (2 : ℝ) ^ e * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24) * (24 * 10000 ^ 4) =
        (2 : ℝ) ^ e * (24 * 10000 ^ 4 + 24 * 10000 ^ 3 * (a : ℝ) +
          12 * 10000 ^ 2 * (a : ℝ) ^ 2 + 4 * 10000 * (a : ℝ) ^ 3 + (a : ℝ) ^ 4) := by
      dsimp [r]; ring
    nlinarith
  have hle : (b : ℝ) ≤ Real.exp ((e : ℝ) * Real.log 2 + r) := by
    rw [Real.exp_add, mul_comm (e : ℝ), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast]
    calc (b : ℝ) ≤ (2 : ℝ) ^ e * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24) := hpoly
      _ ≤ (2 : ℝ) ^ e * Real.exp r := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        norm_num at hexp ⊢
        linarith
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hb) hle
  rwa [Real.log_exp] at hlog

lemma log_1772201_ge : (143877 / 10000 : ℝ) ≤ Real.log (1772201 : ℝ) := by
  have hx : Real.exp (52476 / 100000 : ℝ) ≤ (1772201 : ℝ) / (2 : ℝ) ^ 20 := by
    have hb := Real.exp_bound' (x := (52476 / 100000 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hb
    norm_num at hb ⊢
    linarith
  have hle : Real.exp ((20 : ℝ) * Real.log 2 + (52476 / 100000 : ℝ)) ≤ (1772201 : ℝ) := by
    rw [Real.exp_add, mul_comm (20 : ℝ), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ 20 := by positivity
    exact (le_div_iff₀' h2).mp hx
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  have h2 := Real.log_two_gt_d9
  linarith

noncomputable def blockPrimeSet (k : ℕ) : Finset ℕ :=
  ((Finset.range 4096).filter (fun i => (2 * (4096 * k + i) + 1).Prime)).image
    (fun i => 2 * (4096 * k + i) + 1)

noncomputable def blockSum : ℕ → List (ℕ × ℕ) → ℝ
  | _, [] => 0
  | k, _ :: rest =>
    (∑ p ∈ blockPrimeSet k, (1 - Real.log (p : ℝ) / Real.log (1772201 : ℝ))) +
      blockSum (k + 1) rest

private lemma accumBlocks_le_blockSum (L : List (ℕ × ℕ)) (k word : ℕ)
    (hprime : ∀ j < 4096 * L.length, word.testBit j = false → (2 * (4096 * k + j) + 1).Prime)
    (hchk : checkParams k L = true) :
    let res := accumBlocks word L
    (res.1 : ℝ) - ((res.2.1 : ℝ) * Real.log 2 + (res.2.2 : ℝ) / 10000) / Real.log (1772201 : ℝ) ≤
      blockSum k L := by
  induction L generalizing k word with
  | nil =>
    simp [accumBlocks, blockSum]
  | cons hd rest ih =>
    rcases hd with ⟨e, a⟩
    simp only [checkParams, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hhead, htail⟩
    simp only [checkParamAt, Bool.and_eq_true, decide_eq_true_eq] at hhead
    rcases hhead with ⟨htaylor, hub⟩
    have hlogN_pos : (0 : ℝ) < Real.log (1772201 : ℝ) := by
      have := log_1772201_ge; linarith
    have hu_le : (e : ℝ) * Real.log 2 + (a : ℝ) / 10000 ≤ Real.log (1772201 : ℝ) := by
      have h2 := Real.log_two_lt_d9
      have hN := log_1772201_ge
      have hubR : (e : ℝ) * 6931471808 + (a : ℝ) * 1000000 ≤ 143877000000 := by exact_mod_cast hub
      nlinarith
    have hlog_hi : Real.log ((8192 * k + 8191 : ℕ) : ℝ) ≤ (e : ℝ) * Real.log 2 + (a : ℝ) / 10000 :=
      log_le_of_taylor (by omega) htaylor
    -- Head block count lower bound
    set c : ℕ := 4096 - countBlock 7 (word % (1 <<< 4096))
    have hc_le : c ≤ (blockPrimeSet k).card := by
      have hcnt : countBlock 7 (word % (1 <<< 4096)) =
          ((Finset.range 4096).filter (fun i => word.testBit i)).card := by
        rw [countBlock_exact, show blkWidth 7 = 4096 by decide, pop_crop, pop_card_eq]
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range 4096)
        (fun i => word.testBit i = true)
      rw [Finset.card_range] at hpart
      have hce : c = ((Finset.range 4096).filter (fun i => ¬ word.testBit i = true)).card := by
        change 4096 - countBlock 7 (word % (1 <<< 4096)) = _
        rw [hcnt]; omega
      rw [hce]
      have hinj : Set.InjOn (fun i => 2 * (4096 * k + i) + 1)
          ((Finset.range 4096).filter (fun i => (2 * (4096 * k + i) + 1).Prime) : Set ℕ) := by
        intro i _ j _ h
        dsimp only at h
        omega
      rw [blockPrimeSet, Finset.card_image_of_injOn hinj]
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      refine ⟨hi.1, hprime i ?_ (Bool.eq_false_iff.mpr hi.2)⟩
      simp only [List.length_cons]
      omega
    have hterm_nonneg : 0 ≤ 1 - ((e : ℝ) * Real.log 2 + (a : ℝ) / 10000) / Real.log (1772201 : ℝ) := by
      have : ((e : ℝ) * Real.log 2 + (a : ℝ) / 10000) / Real.log (1772201 : ℝ) ≤ 1 :=
        (div_le_one hlogN_pos).mpr hu_le
      linarith
    have hhead_le : (c : ℝ) * (1 - ((e : ℝ) * Real.log 2 + (a : ℝ) / 10000) / Real.log (1772201 : ℝ)) ≤
        ∑ p ∈ blockPrimeSet k, (1 - Real.log (p : ℝ) / Real.log (1772201 : ℝ)) := by
      calc (c : ℝ) * (1 - ((e : ℝ) * Real.log 2 + (a : ℝ) / 10000) / Real.log (1772201 : ℝ))
          ≤ ((blockPrimeSet k).card : ℝ) *
              (1 - ((e : ℝ) * Real.log 2 + (a : ℝ) / 10000) / Real.log (1772201 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc_le) hterm_nonneg
        _ = ∑ _p ∈ blockPrimeSet k,
              (1 - ((e : ℝ) * Real.log 2 + (a : ℝ) / 10000) / Real.log (1772201 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ blockPrimeSet k, (1 - Real.log (p : ℝ) / Real.log (1772201 : ℝ)) := by
            apply Finset.sum_le_sum
            intro p hp
            rw [blockPrimeSet, Finset.mem_image] at hp
            rcases hp with ⟨i, hi, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_range] at hi
            have hp_pos : (0 : ℝ) < ((2 * (4096 * k + i) + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show 0 < 2 * (4096 * k + i) + 1 by omega)
            have hp_le : ((2 * (4096 * k + i) + 1 : ℕ) : ℝ) ≤ ((8192 * k + 8191 : ℕ) : ℝ) := by
              exact_mod_cast (show 2 * (4096 * k + i) + 1 ≤ 8192 * k + 8191 by omega)
            have hlp : Real.log ((2 * (4096 * k + i) + 1 : ℕ) : ℝ) ≤
                (e : ℝ) * Real.log 2 + (a : ℝ) / 10000 :=
              (Real.log_le_log hp_pos hp_le).trans hlog_hi
            have hdiv : Real.log ((2 * (4096 * k + i) + 1 : ℕ) : ℝ) / Real.log (1772201 : ℝ) ≤
                ((e : ℝ) * Real.log 2 + (a : ℝ) / 10000) / Real.log (1772201 : ℝ) :=
              div_le_div_of_nonneg_right hlp hlogN_pos.le
            linarith
    -- Tail via IH
    have hih := ih (k + 1) (word >>> 4096) ?_ htail
    · set res := accumBlocks (word >>> 4096) rest
      have hacc_eq : accumBlocks word ((e, a) :: rest) = (c + res.1, c * e + res.2.1, c * a + res.2.2) := rfl
      rw [hacc_eq]
      dsimp only [blockSum]
      have hcast1 : ((c + res.1 : ℕ) : ℝ) = (c : ℝ) + (res.1 : ℝ) := by push_cast; ring
      have hcast2 : ((c * e + res.2.1 : ℕ) : ℝ) = (c : ℝ) * (e : ℝ) + (res.2.1 : ℝ) := by
        push_cast; ring
      have hcast3 : ((c * a + res.2.2 : ℕ) : ℝ) = (c : ℝ) * (a : ℝ) + (res.2.2 : ℝ) := by
        push_cast; ring
      rw [hcast1, hcast2, hcast3]
      have halg : (c : ℝ) + (res.1 : ℝ) -
          (((c : ℝ) * (e : ℝ) + (res.2.1 : ℝ)) * Real.log 2 +
            ((c : ℝ) * (a : ℝ) + (res.2.2 : ℝ)) / 10000) / Real.log (1772201 : ℝ) =
          (c : ℝ) * (1 - ((e : ℝ) * Real.log 2 + (a : ℝ) / 10000) / Real.log (1772201 : ℝ)) +
          ((res.1 : ℝ) - ((res.2.1 : ℝ) * Real.log 2 + (res.2.2 : ℝ) / 10000) /
            Real.log (1772201 : ℝ)) := by ring
      rw [halg]
      linarith
    · intro j hj hbit
      rw [Nat.testBit_shiftRight] at hbit
      have hjp := hprime (4096 + j) (by simp only [List.length_cons]; omega) hbit
      have heq : 2 * (4096 * (k + 1) + j) + 1 = 2 * (4096 * k + (4096 + j)) + 1 := by omega
      rwa [heq]

private lemma blockSum_eq_sum_biUnion (L : List (ℕ × ℕ)) (k : ℕ) :
    blockSum k L =
      ∑ p ∈ (Finset.range L.length).biUnion (fun m => blockPrimeSet (k + m)),
        (1 - Real.log (p : ℝ) / Real.log (1772201 : ℝ)) := by
  induction L generalizing k with
  | nil =>
    simp [blockSum]
  | cons _ rest ih =>
    simp only [blockSum, List.length_cons]
    rw [ih (k + 1)]
    have hrange : (Finset.range (rest.length + 1)).biUnion (fun m => blockPrimeSet (k + m)) =
        blockPrimeSet k ∪ (Finset.range rest.length).biUnion (fun m => blockPrimeSet (k + 1 + m)) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
      constructor
      · rintro ⟨m, hm, hp⟩
        cases m with
        | zero => left; simpa using hp
        | succ m =>
          right
          refine ⟨m, by omega, ?_⟩
          have : k + (m + 1) = k + 1 + m := by omega
          rwa [← this]
      · rintro (hp | ⟨m, hm, hp⟩)
        · exact ⟨0, by omega, by simpa using hp⟩
        · refine ⟨m + 1, by omega, ?_⟩
          have : k + (m + 1) = k + 1 + m := by omega
          rwa [this]
    have hdisj : Disjoint (blockPrimeSet k)
        ((Finset.range rest.length).biUnion (fun m => blockPrimeSet (k + 1 + m))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [blockPrimeSet, Finset.mem_image] at hp1
      rcases hp1 with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      simp only [Finset.mem_biUnion, Finset.mem_range] at hp2
      rcases hp2 with ⟨m, _, hpm⟩
      rw [blockPrimeSet, Finset.mem_image] at hpm
      rcases hpm with ⟨j, hj, heq⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      omega
    rw [hrange, Finset.sum_union hdisj]

lemma primeCounting_sub_theta_eq :
    (Nat.primeCounting 1772201 : ℝ) - Chebyshev.theta 1772201 / Real.log 1772201 =
      ∑ p ∈ (Finset.range 1772202).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / Real.log (1772201 : ℝ)) := by
  have hcard : Nat.primeCounting 1772201 = ((Finset.range 1772202).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hpi : (Nat.primeCounting 1772201 : ℝ) =
      ∑ _p ∈ (Finset.range 1772202).filter Nat.Prime, (1 : ℝ) := by
    rw [hcard, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hset : (Finset.Ioc 0 1772201).filter Nat.Prime = (Finset.range 1772202).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩
  have htheta : Chebyshev.theta (1772201 : ℝ) =
      ∑ p ∈ (Finset.range 1772202).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta]
    have hfl : ⌊(1772201 : ℝ)⌋₊ = 1772201 := by norm_num
    rw [hfl, hset]
  rw [hpi, htheta, Finset.sum_div, ← Finset.sum_sub_distrib]

set_option maxRecDepth 50000 in
lemma main_proof : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2.H2 := by
  unfold OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2.H2
  rw [primeCounting_sub_theta_eq]
  have hcomp_prime : ∀ j < 4096 * blockParams.length,
      (composite0 oddPrimes 20 884736).testBit j = false →
        (2 * (4096 * 0 + j) + 1).Prime := by
    intro j hj hbit
    rw [blockParams_len] at hj
    simpa only [mul_zero, zero_add] using
      unmarked_prime0 oddPrimes_complete
        (by decide : 884736 < 2 ^ 20) (by omega) (by omega : 2 * j + 1 < (1331 + 1) ^ 2) hbit
  have hacc := accumBlocks_le_blockSum blockParams 0
    (composite0 oddPrimes 20 884736) hcomp_prime blockParams_ok
  rw [accum_val] at hacc
  dsimp only at hacc
  rw [blockSum_eq_sum_biUnion, blockParams_len] at hacc
  have hlogN_pos : (0 : ℝ) < Real.log (1772201 : ℝ) := by
    have := log_1772201_ge; linarith
  have hsub : (Finset.range 216).biUnion (fun m => blockPrimeSet (0 + m)) ⊆
      (Finset.range 1772202).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_range, zero_add] at hp
    rcases hp with ⟨m, hm, hpm⟩
    rw [blockPrimeSet, Finset.mem_image] at hpm
    rcases hpm with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, hi.2⟩
  have hsum_le :
      ∑ p ∈ (Finset.range 216).biUnion (fun m => blockPrimeSet (0 + m)),
        (1 - Real.log (p : ℝ) / Real.log (1772201 : ℝ)) ≤
      ∑ p ∈ (Finset.range 1772202).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / Real.log (1772201 : ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have hlp : Real.log (p : ℝ) ≤ Real.log (1772201 : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hp.2.pos) (by exact_mod_cast (show p ≤ 1772201 by omega))
    have hdiv : Real.log (p : ℝ) / Real.log (1772201 : ℝ) ≤ 1 :=
      (div_le_one hlogN_pos).mpr hlp
    linarith
  have hL : (143877 / 10000 : ℝ) ≤ Real.log (1772201 : ℝ) := log_1772201_ge
  have h2 : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  set L : ℝ := Real.log (1772201 : ℝ)
  have hL_pos : 0 < L := hlogN_pos
  have hnum_nonneg : (0 : ℝ) ≤ (2485080 : ℝ) * Real.log 2 + (480092035 : ℝ) / 10000 := by
    have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have h1 : ((2485080 : ℝ) * Real.log 2 + (480092035 : ℝ) / 10000) / L ≤
      ((2485080 : ℝ) * (6931471808 / 10000000000) + (480092035 : ℝ) / 10000) / (143877 / 10000) := by
    calc ((2485080 : ℝ) * Real.log 2 + (480092035 : ℝ) / 10000) / L
        ≤ ((2485080 : ℝ) * Real.log 2 + (480092035 : ℝ) / 10000) / (143877 / 10000) :=
          div_le_div_of_nonneg_left hnum_nonneg (by norm_num) hL
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          linarith
  have hsq : (143877 / 10000 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith
  have hcb : (143877 / 10000 : ℝ) ^ 3 ≤ L ^ 3 := by nlinarith
  have h2_bound : (1772201 : ℝ) / L ^ 2 ≤ (1772201 : ℝ) / (143877 / 10000 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
  have h3_bound : 2 * (1772201 : ℝ) / L ^ 3 ≤ 2 * (1772201 : ℝ) / (143877 / 10000 : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hcb
  have hfinal : ((2485080 : ℝ) * (6931471808 / 10000000000) + (480092035 : ℝ) / 10000) /
      (143877 / 10000) + (1772201 : ℝ) / (143877 / 10000 : ℝ) ^ 2 +
      2 * (1772201 : ℝ) / (143877 / 10000 : ℝ) ^ 3 ≤ (132936 : ℝ) := by norm_num
  linarith

end FiroozR2H2

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2.H2 :=
  FiroozR2H2.main_proof
