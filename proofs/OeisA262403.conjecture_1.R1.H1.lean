import OMAReductions.R_OeisA262403_conjecture_1_R1

/-!
A complete kernel certificate for 5 <= n <= 3000 in A262403, conjecture (i).

A windowed bitmask sieve certifies all 3001 values pi(T(n)), where T(n)=n*(n+1)/2.
Packed witnesses then certify 2 <= k < m < n and pi(T(n))=pi(T(k))+pi(T(m))
for every n in the required range. Every finite check uses the ordinary Lean kernel
with decide +kernel. The unbounded conjecture is not asserted here.

Credit: @Dolcruz

Attribution. The sieve (`multMask`, `stepW`, `sieveW`, ...), the SWAR population count
(`dsum`, `swar`, `pc`, ...) and the certified-table checker (`Good`, `chk`, ...) are adapted
from Neal Patel's refutation of A262995,
https://github.com/thatnealpatel/proofs, file
Proofs/Sorry/NumberComplexity/A262995Refutation.lean at commit
e0c9810910fd2faa896326257d0a7b95216756cc, used under the MIT License:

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

(Double quotes in the license notice are written as single quotes because this
repository forbids the double-quote character.) The generic implementation is
adapted from the accepted proofs/oeis-a262999.lean and the complete windowed
A262446 certificate submitted by @Dolcruz in pending PR80358:
https://github.com/lefttosolve2/open-math-agents/pull/80358
(file proofs/OeisA262446.conjecture_1.R1.H1.lean).
Changes here: the prime-count queries are T(n) instead of T(n)+1, the lower
witness bound is 2, and the independently generated witness table covers n=5..3000.
The packed input data are untrusted until the kernel verifies the certificate.
-/


namespace A262403Certificate
/-! ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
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

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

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

/-! ## Population count by SWAR -/

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

/-- `(q ^ L - 1) / (q - 1) = 1 + q + ... + q ^ (L - 1)`. -/
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

/-- The mask selecting the low `w` bits of each of `L` consecutive `2 * w`-bit fields,
in closed form. -/
def evenMask (w L : ℕ) : ℕ := (2 ^ w - 1) * (((2 ^ (2 * w)) ^ L - 1) / (2 ^ (2 * w) - 1))

theorem evenMask_succ (w L : ℕ) :
    evenMask w (L + 1) = 2 ^ (2 * w) * evenMask w L + (2 ^ w - 1) := by
  have hq : 2 ≤ 2 ^ (2 * w) ∨ w = 0 := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inr h
    · left
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases hq with hq | rfl
  · rw [evenMask, evenMask, geo_succ hq]
    ring
  · simp [evenMask]

/-- One SWAR step: add adjacent `w`-bit fields into `2 * w`-bit fields. -/
def swar (w L x : ℕ) : ℕ := (x &&& evenMask w L) + ((x >>> w) &&& evenMask w L)

theorem land_evenMask_succ (w L x : ℕ) :
    x &&& evenMask w (L + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& evenMask w L) + x % 2 ^ w := by
  have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.one_le_two_pow (n := w); omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, evenMask_succ, Nat.testBit_two_pow_mul_add _ h1,
    Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hj
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

theorem swar_succ (w L x : ℕ) :
    swar w (L + 1) x =
      2 ^ (2 * w) * swar w L (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have hshift : x >>> w / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [swar, swar, land_evenMask_succ, land_evenMask_succ, hshift, Nat.shiftRight_eq_div_pow x w]
  ring

theorem dsum_swar {w : ℕ} (hw : 0 < w) (L : ℕ) :
    ∀ x : ℕ, dsum (2 * w) L (swar w L x) = dsum w (2 * L) x := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    have hd0 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hd1 : x / 2 ^ w % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by omega
    have hdiv : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
    rw [swar_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by ring, dsum, dsum, dsum,
      Nat.add_comm (2 ^ (2 * w) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add, ih, hdiv, add_assoc]

theorem dsum_swar' {w w2 L L2 : ℕ} (hw : 0 < w) (hw2 : w2 = 2 * w) (hL2 : L2 = 2 * L)
    (x : ℕ) : dsum w2 L (swar w L x) = dsum w L2 x := by
  rw [hw2, hL2, dsum_swar hw]

/-- Population count of the low `32768` bits, by fifteen SWAR steps. -/
def pc (x : ℕ) : ℕ :=
  swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8 (swar 1024 16 (swar 512 32
    (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512 (swar 16 1024 (swar 8 2048
      (swar 4 4096 (swar 2 8192 (swar 1 16384 x)))))))))))))) % 2 ^ 32768

theorem pc_eq_dsum (x : ℕ) : pc x = dsum 1 32768 x := by
  have h : pc x = dsum 32768 1 (swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8
      (swar 1024 16 (swar 512 32 (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512
        (swar 16 1024 (swar 8 2048 (swar 4 4096 (swar 2 8192 (swar 1 16384 x))))))))))))))) := by
    rw [pc, dsum, dsum, add_zero]
  rw [h, dsum_swar' (w := 16384) (w2 := 32768) (L := 1) (L2 := 2) (by norm_num) rfl rfl,
    dsum_swar' (w := 8192) (w2 := 16384) (L := 2) (L2 := 4) (by norm_num) rfl rfl,
    dsum_swar' (w := 4096) (w2 := 8192) (L := 4) (L2 := 8) (by norm_num) rfl rfl,
    dsum_swar' (w := 2048) (w2 := 4096) (L := 8) (L2 := 16) (by norm_num) rfl rfl,
    dsum_swar' (w := 1024) (w2 := 2048) (L := 16) (L2 := 32) (by norm_num) rfl rfl,
    dsum_swar' (w := 512) (w2 := 1024) (L := 32) (L2 := 64) (by norm_num) rfl rfl,
    dsum_swar' (w := 256) (w2 := 512) (L := 64) (L2 := 128) (by norm_num) rfl rfl,
    dsum_swar' (w := 128) (w2 := 256) (L := 128) (L2 := 256) (by norm_num) rfl rfl,
    dsum_swar' (w := 64) (w2 := 128) (L := 256) (L2 := 512) (by norm_num) rfl rfl,
    dsum_swar' (w := 32) (w2 := 64) (L := 512) (L2 := 1024) (by norm_num) rfl rfl,
    dsum_swar' (w := 16) (w2 := 32) (L := 1024) (L2 := 2048) (by norm_num) rfl rfl,
    dsum_swar' (w := 8) (w2 := 16) (L := 2048) (L2 := 4096) (by norm_num) rfl rfl,
    dsum_swar' (w := 4) (w2 := 8) (L := 4096) (L2 := 8192) (by norm_num) rfl rfl,
    dsum_swar' (w := 2) (w2 := 4) (L := 8192) (L2 := 16384) (by norm_num) rfl rfl,
    dsum_swar' (w := 1) (w2 := 2) (L := 16384) (L2 := 32768) (by norm_num) rfl rfl]

theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

/-- The number of set bits of `B` at positions `a, ..., a + len - 1`, for `len ≤ 32768`. -/
def segCount (B a len : ℕ) : ℕ := pc ((B >>> a) % 2 ^ len)

theorem segCount_eq {len : ℕ} (B a : ℕ) (hlen : len ≤ 32768) :
    segCount B a len = Nat.count (fun i => B.testBit (a + i) = true) len := by
  rw [segCount, pc_eq_dsum, dsum_one_eq_count, ← count_lt_and _ hlen]
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]

/-! ## Certified tables of prime counts -/

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/-- The list `L` records the number of primes below `f (j + i)` at its index `i`. -/
def Good (f : ℕ → ℕ) (j : ℕ) (L : List ℕ) : Prop :=
  ∀ i < L.length, Nat.count Nat.Prime (f (j + i)) = L.getD i 0

theorem Good.append {f : ℕ → ℕ} {j j' : ℕ} {L1 L2 : List ℕ} (h1 : Good f j L1)
    (h2 : Good f j' L2) (hj : j + L1.length = j') : Good f j (L1 ++ L2) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i < L1.length
  · rw [List.getD_append _ _ _ _ hlt]
    exact h1 i hlt
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have h := h2 (i - L1.length) (by omega)
    rwa [show j' + (i - L1.length) = j + i by omega] at h

theorem Good.count_eq {f : ℕ → ℕ} {j : ℕ} {L : List ℕ} (h : Good f j L) {i c : ℕ}
    (hi : i < L.length) (hc : L.getD i 0 = c) : Nat.count Nat.Prime (f (j + i)) = c :=
  (h i hi).trans hc

/-- Checker for claimed prime counts along `f j, f (j + 1), ...`, starting from the count `c`
below `f j`, using the bitmask `B` of the primes in the window `[lo, lo + S)`. -/
def chk (f : ℕ → ℕ) (B lo S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | j, c, v :: l =>
      (lo ≤ f j && f j ≤ f (j + 1) && f (j + 1) - f j ≤ 32768 && f (j + 1) ≤ lo + S &&
        v == c + segCount B (f j - lo) (f (j + 1) - f j)) && chk f B lo S (j + 1) v l

theorem chk_sound (f : ℕ → ℕ) (B lo S : ℕ)
    (hB : ∀ i < S, B.testBit i = true ↔ (lo + i).Prime) (l : List ℕ) :
    ∀ j c : ℕ, chk f B lo S j c l = true → Nat.count Nat.Prime (f j) = c →
      Good f (j + 1) l := by
  induction l with
  | nil => intro j c _ _ i hi; simp at hi
  | cons v l ih =>
    intro j c hchk hc
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hlo, hmono⟩, hgap⟩, hS⟩, hv⟩, hrest⟩ := hchk
    have hcount : Nat.count Nat.Prime (f (j + 1)) = v := by
      have hsplit : f (j + 1) = f j + (f (j + 1) - f j) := by omega
      rw [hsplit, Nat.count_add, hc, hv, segCount_eq _ _ hgap]
      congr 1
      apply count_congr_lt
      intro i hi
      rw [hB _ (by omega), show lo + (f j - lo + i) = f j + i by omega]
    have hgood := ih (j + 1) v hrest hcount
    intro i hi
    rcases i with _ | i
    · simpa using hcount
    · have h := hgood i (by simpa using hi)
      rw [List.getD_cons_succ, ← h, show j + 1 + (i + 1) = j + 1 + 1 + i by omega]

/-! ## The sieving primes: the primes below `2300` -/

/-- The prime bitmask of `[0, 2300)`, sieved by `2, ..., 47`. -/
def smallSieve : ℕ := sieveW 0 2300 (List.range' 2 46)

theorem testBit_smallSieve {i : ℕ} (hi : i < 2300) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 46, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 2300 → p ∈ List.range' 2 46 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 46, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 2300) _ hall h2, zero_add]


/-- The primes below `2300`. -/
def ds : List ℕ := (List.range 2300).filter (fun p => smallSieve.testBit p)

theorem ds_eq : ds = (List.range 2300).filter (fun p => smallSieve.testBit p) := rfl

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 2300 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `2300 ^ 2`. -/
def NMax : ℕ := 2300 * 2300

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


def f (n : ℕ) : ℕ := n * (n + 1) / 2 + 1

theorem count_f (n : ℕ) : Nat.count Nat.Prime (f n) = OeisA262403.primeCountTriangular n := rfl

theorem hc0 : Nat.count Nat.Prime (f 0) = 0 := by decide +kernel

theorem base0 : Good f 0 [0] := by
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  simpa using hc0

set_option maxRecDepth 20000 in
def L0 : List ℕ := [0,2,3,4,6,8,9,11,14,16,18,21,24,27,30,32,36,39,42,46,50,54,58,62,66,70,74,79,84,90,94,99,102,108,114,121,126,131,137,141,149,154,160,166,174,180,188,193,200,205,216,220,226,235,242,250,259,267,274,281,290,297,305,312,324,329,338,347,358,367,374,381,393,403,413,422,431,440,446,457,467,478,487,499,510,522,531,541,552,564,574,587,596,607,617,629,640,650,661,675,686,697,708,721,734,747,757,775,783,796,808,823,836,847,859,873,887,903,914,928,938,950,968,982,994,1007,1022,1035,1049,1061,1076,1093,1108,1124,1137,1152,1170,1184,1199,1217,1231,1246,1262,1277,1290,1308,1322,1336,1354,1369,1383,1398,1411,1430,1446,1463,1480,1500,1518,1532,1553,1570,1585,1602,1619,1637,1654,1669,1683,1701,1720,1742,1757,1776,1799,1816,1837,1857,1875,1891,1908,1926,1943,1961,1981,2000,2020,2039,2057,2080,2101,2122,2137,2152,2169,2188,2213,2230,2250,2271,2293,2313,2330,2352,2373,2394,2416,2437,2460,2484,2502,2524,2547,2565,2591,2609,2631,2654,2679,2700,2721,2738,2759,2781,2803,2825,2847,2868,2893,2915,2939,2963,2984,3004,3022,3052,3074,3095,3124,3147,3169,3195,3217,3238,3259,3282,3302,3330,3352,3380,3401,3424,3447,3476,3503,3525,3553,3578,3607,3632,3653,3679,3707,3731,3754,3780,3801,3829,3854,3879,3907,3935,3960,3990,4009,4034,4059,4086,4112,4140,4166,4196,4221,4241,4266,4295,4324,4352,4381,4411,4444,4473,4502,4522,4549,4572,4604,4632,4660,4687,4714,4739,4765,4794,4822,4849,4873,4905,4935,4963,4990,5022,5051,5081,5110,5141,5172,5197,5224,5254,5289,5319,5349,5375,5406,5437,5465,5497,5521,5557,5585,5615,5641,5679,5709,5741,5776,5811,5836,5870,5903,5933,5962,5996,6033,6060,6091,6120,6152,6179,6214,6243,6273,6304,6333,6369,6407,6434,6462,6492,6526,6563,6595,6623,6656,6691,6727,6762,6794,6822,6855,6885,6914,6949,6985,7016,7053,7091,7128,7164,7197,7232,7260,7295,7330,7363,7399,7434,7472,7503,7537,7570,7606,7649,7681,7713,7746,7782,7813,7852,7885,7926,7965,8000,8038,8078,8109,8145,8178,8214,8250,8283,8321,8357,8393,8429,8464,8502,8542,8569,8605,8644,8686,8726,8763,8798,8835,8869,8908,8949,8991,9032,9065,9102,9143,9184,9222,9261,9299,9339,9373,9410,9443,9482,9526,9563,9600,9641,9675,9716,9759,9804,9841,9872,9911,9952,9989,10031,10073,10108,10151,10193,10229,10264,10306,10344,10388,10430,10465,10508,10549,10586,10627,10668,10708,10752,10790,10828,10868,10909,10958,10995,11033,11076,11121,11159,11200,11243,11282,11326,11367,11411,11458,11501,11543,11583,11630,11671,11712,11756,11800,11843,11885,11920,11969,12007,12055,12100,12146,12186,12232,12271,12314,12355,12403,12448,12488,12535,12572,12617,12665,12714,12761,12805,12846,12896,12934,12978,13022,13071,13117,13166,13210,13252,13289,13337,13378,13422,13466,13516,13559,13603,13651,13693,13738,13789,13838,13886,13930,13979,14030,14076,14123,14168,14214,14260,14307,14357,14395,14441,14493,14535,14582,14623,14677,14721,14770,14817,14862,14909,14955,15005,15057,15094,15143,15185,15233,15287,15332,15373,15418,15465,15517,15570,15615,15665,15716,15765,15812,15864,15912,15952,16002,16062,16108,16150,16202,16257,16313,16366,16410,16451,16503,16558,16604,16656,16706,16757,16810,16869,16915,16970,17014,17064,17115,17172,17216,17267,17318,17369,17424,17475,17525,17573,17625,17678,17726,17778,17832,17884,17932,17988,18035,18084,18141,18188,18236,18289,18341,18391,18446,18502,18552,18611,18664,18716,18774,18834,18887,18940,18992,19036,19090,19145,19202,19249,19299,19349,19406,19454,19508,19563,19624,19675,19729,19787,19835,19899,19947,20003,20057,20113,20167,20220,20271,20330,20389,20452,20509,20563,20618,20669,20715,20769,20827,20880,20928,20983,21032,21093,21148,21202,21258,21314,21375,21435,21488,21542,21605,21659,21716,21773,21830,21890,21953,22011,22064,22114,22179,22235,22288,22347,22400,22466,22521,22577,22630,22685,22749,22801,22858,22914,22970,23024,23080,23141,23197,23259,23319,23375,23442,23508,23564,23626,23683,23743,23801,23862,23918,23972,24031,24093,24156,24213,24270,24330,24384,24443,24504,24567,24631,24693,24747,24809,24871,24930,24986,25039,25093,25159,25218,25286,25346,25401,25463,25516,25579,25639,25696,25762,25814,25877,25932,25990,26054,26120,26178,26242,26308,26373,26438,26500,26566,26630,26682,26747,26805,26869,26924,26990,27051,27122,27185,27245,27307,27373,27442,27506,27576,27644,27703,27768,27833,27894,27951,28026,28092,28150,28219,28286,28343,28412,28478,28542,28607,28665,28729,28792,28858,28922,28991,29056,29118,29178,29241,29307,29376,29435,29502,29568,29630,29701,29770,29831,29896,29964,30024,30098,30164,30232,30299,30369,30436,30496,30555,30623,30694,30755,30810,30877,30949,31011,31079,31147,31215,31284,31356,31421,31483,31542,31599,31664,31733,31801,31864,31943,32009,32078,32141,32207,32280,32345,32412,32473,32542,32613,32682,32752,32826,32883,32949,33016,33089,33163,33230,33308,33385,33449,33522,33585,33653,33722,33794,33864,33928,33988,34057,34125,34200,34257,34328,34389,34463,34537,34610,34681,34753,34826,34885,34956,35031,35101,35169,35242,35320,35389,35459,35529,35593,35672,35746,35819,35881,35950,36025,36086,36172,36243,36316,36394,36470,36541,36625,36694,36764,36825,36894,36971,37047,37118,37197,37278,37355,37417,37483,37552,37617,37694,37773,37851,37918,37979,38053,38129,38196,38278,38343,38418,38483,38555,38620,38686,38769,38853,38925,38987,39069,39151,39220,39304,39380,39453,39523,39604,39686,39765,39829,39907,39983,40060,40135,40212,40288,40363,40422,40494,40570,40652,40731,40808,40885,40955,41031,41107,41191,41273,41343,41418,41497,41579,41658,41724,41795,41871,41957,42029,42106,42181,42251,42334,42413,42478,42562,42640,42707,42794,42885,42956,43037,43114,43194,43276,43350,43419,43507,43592,43667,43740,43817,43901,43972,44055,44134,44203,44279,44371,44441,44521,44592,44668,44753,44835,44908,44980,45058,45136,45214,45298,45379,45461,45535,45618,45700,45765,45857,45928,46004,46093,46177,46241,46329,46409,46489,46566,46636,46720,46801,46891,46972,47060,47137,47212,47296,47379,47458,47538,47620,47708,47785,47872,47948,48037,48123,48215,48291,48368,48445,48522,48613,48694,48778,48859,48946,49020,49101,49185,49268,49352,49437,49520,49599,49684,49767,49857,49938,50022,50104,50184,50268,50360,50449,50525,50607,50695,50775,50850,50940,51022,51098,51179,51258,51341,51413,51507,51589,51676,51766,51850,51939,52004,52088,52168,52250,52326,52419,52508,52590,52683,52764,52852,52933,53020,53103,53195,53275,53358,53443,53526,53621,53702,53790,53879,53972,54052,54139,54216,54301,54389,54480,54564,54649,54738,54820,54899,54994,55092,55181,55265,55350,55435,55527,55612,55702,55789,55871,55960,56047,56139,56229,56313,56405,56483,56569,56657,56748,56833,56935,57020,57107,57206,57290,57388,57474,57567,57642,57732,57824,57901,57985,58073,58172,58257,58355,58448,58533,58627,58716,58801,58889,58980,59067,59161,59257,59340,59428,59526,59614,59701,59784,59863,59945,60032,60121,60214,60301,60402,60487,60588,60679,60757,60846,60938,61036,61135,61220,61316,61411,61510,61596,61689,61786,61878,61966,62061,62146,62232,62329,62423,62507,62608,62697,62793,62891,62974,63070,63165,63258,63348,63445,63544,63634,63734,63828,63910,64019,64103,64189,64282,64386,64471,64558,64654,64752,64844,64940,65030,65121,65219,65307,65407,65503,65599,65697,65793,65894,65989,66079,66167,66263,66371,66465,66550,66645,66734,66828,66919,67015,67113,67208,67300,67391,67489,67585,67679,67775,67865,67959,68054,68156,68247,68344,68443,68551,68634,68739,68834,68937,69036,69138,69222,69321,69410,69518,69613,69707,69810,69912,70006,70106,70194,70296,70396,70496,70584,70683,70783,70885,70983,71073,71176,71262,71359,71454,71545,71649,71748,71856,71962,72061,72164,72254,72339,72436,72538,72641,72737,72835,72940,73043,73148,73249,73339,73441,73538,73633,73730,73840,73931,74028,74128,74223,74330,74433,74535,74627,74717,74816,74916,75023,75121,75218,75315,75404,75504,75603,75709,75812,75917,76019,76118,76213,76316,76417,76530,76625,76733,76832,76919,77026,77113,77217,77316,77412,77517,77617,77712,77817,77918,78018,78118,78218,78326,78433,78531,78638,78747,78844,78944,79055,79167,79268,79372,79478,79581,79685,79791,79883,79995,80105,80206,80306,80413,80518,80619,80726,80826,80923,81032,81133,81237,81339,81433,81542,81643,81752,81856,81958]

set_option maxRecDepth 20000 in
def L1 : List ℕ := [82061,82171,82266,82364,82469,82573,82672,82781,82886,82980,83080,83194,83293,83398,83504,83616,83717,83820,83932,84045,84142,84246,84366,84472,84573,84672,84780,84885,84979,85095,85202,85319,85432,85535,85633,85746,85848,85962,86071,86181,86288,86401,86506,86623,86731,86838,86944,87055,87151,87268,87365,87468,87573,87679,87793,87898,88011,88125,88233,88343,88447,88553,88654,88765,88868,88979,89079,89186,89291,89412,89514,89624,89731,89849,89963,90071,90183,90307,90419,90529,90635,90747,90856,90961,91065,91177,91288,91404,91524,91638,91751,91865,91972,92089,92201,92311,92420,92533,92642,92755,92857,92968,93073,93180,93286,93391,93495,93601,93712,93832,93951,94061,94181,94285,94394,94504,94612,94724,94842,94944,95056,95173,95275,95376,95477,95594,95711,95821,95930,96045,96152,96272,96391,96510,96615,96715,96843,96951,97075,97188,97296,97413,97519,97651,97763,97878,97996,98104,98225,98325,98436,98551,98661,98778,98892,99004,99125,99244,99358,99464,99579,99687,99803,99915,100026,100144,100261,100373,100489,100595,100712,100836,100949,101058,101165,101286,101403,101504,101643,101756,101868,101984,102095,102204,102324,102442,102546,102667,102784,102904,103028,103145,103253,103364,103479,103587,103705,103819,103938,104066,104171,104291,104407,104522,104647,104758,104877,104993,105108,105222,105339,105457,105586,105710,105830,105934,106051,106175,106289,106402,106524,106632,106756,106885,107021,107146,107254,107368,107484,107591,107713,107831,107951,108081,108179,108288,108401,108518,108638,108757,108879,109007,109121,109235,109366,109492,109625,109741,109864,109978,110097,110213,110334,110464,110573,110702,110817,110934,111073,111180,111298,111418,111553,111669,111799,111913,112028,112139,112267,112386,112491,112627,112756,112873,113001,113120,113236,113355,113491,113612,113742,113863,113987,114097,114216,114340,114464,114602,114725,114848,114975,115094,115225,115340,115465,115582,115698,115813,115947,116061,116180,116304,116416,116530,116654,116780,116905,117033,117152,117261,117386,117514,117643,117759,117888,118002,118139,118260,118398,118505,118628,118757,118885,118994,119119,119255,119378,119498,119623,119741,119866,119984,120111,120228,120343,120482,120591,120709,120846,120965,121088,121208,121352,121492,121607,121732,121854,121987,122099,122224,122347,122476,122602,122728,122854,122986,123118,123245,123367,123499,123640,123765,123872,123995,124113,124247,124374,124501,124625,124752,124882,125017,125151,125263,125391,125510,125631,125759,125907,126041,126165,126284,126421,126547,126685,126814,126941,127049,127188,127315,127430,127564,127693,127817,127946,128084,128218,128357,128470,128598,128728,128860,128987,129106,129240,129366,129490,129619,129744,129874,130005,130130,130257,130385,130514,130640,130764,130903,131034,131158,131281,131425,131567,131698,131838,131965,132088,132215,132329,132447,132583,132711,132840,132972,133099,133232,133367,133498,133634,133768,133902,134036,134161,134290,134419,134556,134683,134821,134949,135089,135222,135344,135480,135618,135754,135888,136013,136152,136278,136399,136538,136664,136814,136951,137087,137222,137361,137489,137614,137735,137860,137991,138135,138266,138406,138540,138669,138805,138948,139083,139221,139351,139484,139624,139772,139907,140033,140165,140293,140431,140573,140696,140838,140967,141104,141238,141381,141513,141657,141789,141920,142049,142177,142311,142438,142580,142720,142857,142995,143137,143280,143404,143541,143670,143804,143958,144098,144233,144363,144496,144629,144767,144910,145048,145183,145329,145459,145591,145720,145872,146003,146130,146269,146411,146537,146676,146804,146930,147063,147189,147327,147460,147609,147755,147890,148019,148162,148296,148436,148573,148719,148867,149002,149139,149277,149414,149569,149699,149835,149988,150131,150266,150404,150544,150672,150810,150958,151092,151242,151389,151524,151652,151793,151935,152067,152210,152335,152478,152609,152754,152891,153035,153176,153309,153459,153599,153737,153879,154020,154149,154279,154431,154564,154704,154839,154989,155131,155270,155411,155546]

set_option maxRecDepth 20000 in
def L2 : List ℕ := [155681,155821,155968,156112,156257,156396,156539,156673,156814,156962,157109,157238,157380,157516,157667,157808,157948,158094,158225,158376,158512,158655,158802,158961,159094,159233,159370,159513,159659,159814,159967,160103,160249,160382,160517,160664,160806,160953,161099,161248,161381,161516,161662,161802,161949,162094,162239,162378,162524,162647,162792,162933,163076,163234,163383,163529,163653,163798,163938,164073,164215,164360,164509,164663,164802,164946,165099,165246,165387,165529,165668,165816,165964,166098,166236,166385,166546,166701,166849,166983,167134,167287,167438,167594,167748,167899,168037,168177,168314,168447,168590,168737,168886,169034,169178,169316,169468,169630,169773,169907,170057,170210,170356,170492,170640,170778,170919,171064,171204,171356,171505,171641,171796,171946,172091,172231,172386,172530,172663,172815,172963,173098,173258,173395,173555,173697,173858,174006,174158,174308,174449,174585,174738,174882,175040,175189,175331,175492,175649,175798,175936,176076,176243,176386,176537,176684,176833,176965,177113,177272,177422,177581,177726,177882,178024,178175,178321,178466,178613,178762,178906,179058,179206,179362,179510,179661,179817,179977,180123,180274,180433,180578,180740,180882,181021,181176,181320,181473,181621,181769,181922,182068,182230,182382,182531,182673,182829,182983,183133,183289,183450,183591,183742,183899,184057,184203,184341,184498,184653,184827,184968,185134,185290,185434,185588,185738,185878,186031,186189,186326,186487,186640,186798,186942,187094,187253,187415,187558,187720,187871,188025,188181,188346,188503,188671,188826,188975,189128,189282,189430,189594,189747,189901,190051,190200,190348,190501,190654,190806,190975,191131,191274,191427,191585,191735,191887,192060,192220,192367,192514,192676,192832,193003,193155,193308,193464,193620,193795,193950,194100,194256,194414,194560,194697,194857,195015,195170,195328,195481,195643,195799,195962,196118,196283,196436,196595,196757,196903,197073,197231,197389,197547,197707,197868,198035,198177,198337,198483,198642,198798,198954,199095,199246,199414,199579,199731,199894,200038,200202,200351,200510,200670,200839,200992,201155,201320,201472,201629,201782,201943,202099,202255,202424,202577,202724,202887,203046,203196,203373,203527,203701,203859,204024,204197,204365,204519,204683,204851,205022,205177,205316,205485,205652,205827,205999,206155,206313,206464,206625,206794,206950,207112,207261,207419,207583,207744,207913,208069,208218,208392,208534,208690,208852,209016,209175,209341,209504,209656,209817,209971,210142,210300,210464,210626,210795,210949,211103,211267,211438,211600,211768,211931,212080,212247,212399,212568,212741,212895,213047,213214,213366,213539,213700,213862,214009,214179,214346,214516,214679,214851,215006,215169,215326,215490,215666,215834,215995,216146,216313,216478,216643,216817,216979,217150,217312,217473,217650,217810,217963,218121,218293,218443,218619,218781,218939,219105,219258,219430,219588,219766,219924,220085,220242,220415,220574,220741,220908,221063,221212,221387,221562,221729,221918,222083,222254,222411,222580,222757,222927,223097,223262,223422,223562,223744,223916,224085,224252,224409,224582,224766,224932,225096,225256,225422,225600,225761,225926,226082,226256,226419]

set_option maxRecDepth 20000 in
def L3 : List ℕ := [226586,226755,226918,227102,227272,227434,227602,227762,227946,228102,228276,228457,228617,228788,228944,229131,229292,229465,229638,229809,229979,230156,230331,230509,230669,230852,231030,231186,231368,231538,231705,231875,232042,232219,232381,232554,232740,232918,233073,233235,233410,233574,233747,233907,234081,234259,234428,234595,234774,234940,235108,235278,235466,235628,235794,235963,236133,236320,236484,236645,236819,236975,237142,237316,237487,237665,237844,238016,238180,238346,238519,238701,238872,239036,239199,239366,239541,239728,239898,240061,240239,240399,240569,240734,240888,241051,241239,241424,241602,241769,241936,242129,242294,242463,242635,242820,242995,243155,243334,243506,243683,243879,244044,244214,244403,244573,244742,244913,245084,245264,245443,245606,245792,245961,246155,246328,246509,246684,246854,247036,247198,247374,247542,247713,247872,248048,248235,248393,248569,248732,248903,249063,249231,249402,249579,249759,249930,250099,250263,250454,250619,250796,250977,251160,251314,251496,251667,251832,252003,252173,252355,252536,252700,252872,253041,253226,253400,253570,253747,253926,254107,254281,254464,254647,254825,254995,255173,255341,255514,255698,255875,256050,256213,256404,256586,256767,256945,257131,257315,257503,257694,257871,258048,258233,258427,258605,258782,258964,259137,259311,259487,259663,259838,260008,260166,260335,260527,260708,260871,261063,261236,261419,261613,261791,261988,262168,262340,262517,262696,262884,263062,263246,263435,263617,263796,263972,264138,264331,264507,264690,264880,265062,265251,265445,265632,265807,265990,266157,266335,266513,266698,266886,267070,267251,267426,267578,267761,267942,268113,268292,268474,268668,268852,269029,269214,269380,269568,269736,269934,270116,270299,270474,270657,270846,271038,271231,271412,271606,271778,271962,272151,272319,272502,272688,272883,273060,273251,273422,273608,273788,273975,274158,274337,274522,274695,274875,275055,275231,275418,275599,275794,275980,276175,276366,276543,276723,276894,277085,277283,277461,277640,277820,278009,278196,278382,278583,278759,278939,279129,279323,279506,279690,279892,280073,280240,280429,280605,280781,280961,281140,281331,281526,281720,281900,282079,282246,282433,282612,282799,282974,283159,283357,283520,283727,283912,284095,284283,284466,284657,284846,285035,285226,285416,285611,285805,286000,286191,286385,286573,286760,286927,287124,287310,287491,287680,287863,288064,288247,288446,288623,288803,289010,289189,289384,289575,289764,289937,290125,290321,290521,290699,290886,291055,291243,291432,291619,291802,291970,292160,292350,292535,292728,292912,293115,293295,293495,293684,293895,294081,294269,294450,294640,294822,295017,295214,295414,295602,295797]

set_option maxRecDepth 20000 in
def L4 : List ℕ := [295984,296172,296361,296552,296754,296940,297136,297318,297506,297697,297895,298086,298266,298450,298645,298821,299014,299210,299391,299590,299787,299979,300168,300359,300551,300735,300919,301118,301304,301490,301691,301862,302058,302236,302432,302617,302810,303002,303202,303393,303580,303780,303966,304168,304338,304534,304741,304927,305111,305313,305508,305693,305878,306073,306255,306453,306638,306828,307021,307212,307400,307621,307808,307990,308194,308395,308585,308773,308962,309156,309339,309535,309728,309911,310108,310313,310507,310713,310912,311110,311320,311509,311698,311907,312114,312310,312505,312706,312901,313096,313291,313494,313685,313881,314075,314270,314473,314664,314859,315076,315278,315473,315660,315854,316050]

def T4 : List ℕ := L4

def T3 : List ℕ := L3 ++ T4

def T2 : List ℕ := L2 ++ T3

def T1 : List ℕ := L1 ++ T2

def T0 : List ℕ := L0 ++ T1

def table : List ℕ := 0 :: T0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
theorem good_table : Good f 0 table := by
  have ck0 : chk f (sieveW 0 1047629 ds) 0 1047629 0 0 L0 = true := by decide +kernel
  have g0 : Good f 1 L0 :=
    chk_sound f _ 0 1047629 (testBit_sieveW_ds (by norm_num [NMax])) L0 0 0 ck0
      hc0
  have ck1 : chk f (sieveW 1047629 1048500 ds) 1047629 1048500 1447 81958 L1 = true := by decide +kernel
  have g1 : Good f 1448 L1 :=
    chk_sound f _ 1047629 1048500 (testBit_sieveW_ds (by norm_num [NMax])) L1 1447 81958 ck1
      (g0.count_eq (i := 1446) (by decide +kernel) (by decide +kernel))
  have ck2 : chk f (sieveW 2096129 1047650 ds) 2096129 1047650 2047 155546 L2 = true := by decide +kernel
  have g2 : Good f 2048 L2 :=
    chk_sound f _ 2096129 1047650 (testBit_sieveW_ds (by norm_num [NMax])) L2 2047 155546 ck2
      (g1.count_eq (i := 599) (by decide +kernel) (by decide +kernel))
  have ck3 : chk f (sieveW 3143779 1048182 ds) 3143779 1048182 2507 226419 L3 = true := by decide +kernel
  have g3 : Good f 2508 L3 :=
    chk_sound f _ 3143779 1048182 (testBit_sieveW_ds (by norm_num [NMax])) L3 2507 226419 ck3
      (g2.count_eq (i := 459) (by decide +kernel) (by decide +kernel))
  have ck4 : chk f (sieveW 4191961 309540 ds) 4191961 309540 2895 295797 L4 = true := by decide +kernel
  have g4 : Good f 2896 L4 :=
    chk_sound f _ 4191961 309540 (testBit_sieveW_ds (by norm_num [NMax])) L4 2895 295797 ck4
      (g3.count_eq (i := 387) (by decide +kernel) (by decide +kernel))
  have gt4 : Good f 2896 T4 := g4
  have gt3 : Good f 2508 T3 := Good.append g3 gt4 (by decide +kernel)
  have gt2 : Good f 2048 T2 := Good.append g2 gt3 (by decide +kernel)
  have gt1 : Good f 1448 T1 := Good.append g1 gt2 (by decide +kernel)
  have gt0 : Good f 1 T0 := Good.append g0 gt1 (by decide +kernel)
  exact Good.append base0 gt0 rfl

set_option maxRecDepth 20000 in
theorem table_length : table.length = 3001 := by decide +kernel

def unpack (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, p => p % 2 ^ w :: unpack w n (p >>> w)

theorem unpack_getD (w n : ℕ) : ∀ p i : ℕ, i < n →
    (unpack w n p).getD i 0 = (p >>> (w * i)) % 2 ^ w := by
  induction n with
  | zero => intro p i hi; omega
  | succ n ih =>
    intro p i hi
    cases i with
    | zero => simp [unpack]
    | succ i =>
      rw [unpack, List.getD_cons_succ, ih (p >>> w) i (by omega)]
      rw [← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm (w * i) w]

def packedCounts : ℕ := 0x4d2929a39d344326828ccf8e99d89337ae66944cc699973d32b6e650ccc9559912d31f2e63844c64598b05312e661fb4c332984c73064a606acc01897e8d2fa025edccbceb978532ed725d4bcb9e09723f2e16e5bd24b6e296c4b2d5a65a55cb3e29662d2c98258d2cb0c8960192bd3657464adce95a2b2b13e55cccaad69543b2a5925450ca7d794e3f2999652cb4a4d29485128d7a51524a1dc942432818a4fcd49eda93c33275824e4e49bea9364d269ee4cd9498f89307d25dde4b5fc960792a8f2522249e5c930b9248d245fe48654900691e8b23a5646e948d1a918cd22e9e4570c8a22912cd222c243f64873290cd1216a6427648430906eb20aca40fb4812e900d31fe9a3f7847e328fafb1f3063e03c7b348f4ef1e6be3c7dc78308eef11dade3aff475408e9051cf6a3991c72688e3571c3be382346f8b8ddb31b84636a6c6c918d7c91ac9e3534469a58d1e51a08e33b7c66be8cbef19502323bc63c08c6071893a30ca460cf8c05117db62f58c5def8ba61171b62dd5c5ae88b455165ae2c57457f18ae65159ee2adfc55088a89f14e02296ec52178a2bd142be27fa44f4189d0d1377e269644c788976d12bce251a449818919b1207623b6c46b088c13115522245443d2886371096620cdc40e78806f0fdba1f5a43df987a790f2221deac3b23874bb0e67a1c79c383f86f1d0db3e1b06435528691f0cf6a198fc326f863770c41e182d42fa185ddd0b8de16be42cc88581d0ad8e1552429f3852610a1da13dfc271784cb50968a127b42434846ff08afa10ff421418411507f6e0f9241e6e83b51074020e2241b9e835cb068d20cbe418ba8300905d460b53415f182a750528a09f9c133e8250d0472a0888c105f81f5b03c1a0727c0da0819cb0308e05b340ab0813e5024ee0445c07ca80e49019d202e0c050b8089d00e5a017240228802eb00312000c3ff647fd3eff7b5fe95bfc747f78efec1dfd323f9af7f1defe119fbd43f6fe7ec9efd67dfa77bf4417e728fcb79f916bf17b7e172fc001f7a7bee9e7dbbefb48df635bebb17d5fefa929f4ca3e8d57d064f9e0df3693e61a7cadaf9315f209be3697c56ef8801f0a4be09b7bfccf7ccdef413ddd87ba54f71c5ede43db1c7b4f0f670dec86bd8637af70f5c4deb343d5b27aa30f5185e9d63d2fb7a4acf465de879bd04a79f3ef3bade71d3cd8f799cef311de5ce3caf979492f26ade4783c84078f42f1bd9e3273c59e789f8f1119e1ce3c2ed78470f062de064bc02077eccefb0ddf083bd5c77962ef019ddaebbab3773ecee531dc53bb7e376e64eda19dae9bb53376908ecf2dd98fbb276763a2ec441d834bafc275e20eb95dd6cdbacf8758bceaee5d587baa6f7537aea469d4383a7b574e0ce997dd2de3a518748dae8eddd1853a26474380e8451d030b9faf73e08e7959ced7b9d13738cae6f11cd9039a6573376e6449cc36397ca72e1ce5991cade39516728c6e4ef1c989b926172366e444dc83338fc271e26e39c5c6eb38d24718d4e2ef5c58db8a6a71386e2465c439387c870e24e19d9c2e23850d708dae0eedc1863825b70362e0419c02cb7fac6fe16df941beda37d096f8d2deed1bd8337a6a6f364de449bc35377c86ee3cdd999bae1b751a6e8e6dcf41b991372866e3c2dc501b84736fe86de90dba91b6ff36d466d932daff1b5aab6aac6d400da529b45f3681e6cef2d9b3db312b65746c996d90b9b1c1b62de6c442d85e9b065b601c6bf0ed7bb1af22b5d9e6b9fed7149addab5b146b4ecd6711ac933587a6afc2d5cedab4eb55fb6aa96d52d5aa04b536b6a5a4d48c9a8c0b50e06a07cd3e4da778b4e4369b3cd33e5a62934bbb69634d29c9a4e13491e69102d1f79a3a1b469768be8d1529a251b43f9686ccd0b11a111b4176681bcd00dd9fcfb3f0567cb0cf6bd9e8bb3c70677b6cece19d48339ee67286ce27d9c02b376b66d84cd8819abe334de66866cce65997c332606637acc45d983c32fd465e64cba59970432d5a6598acb0a595c032adf65476ca67594843286664f94c9c859340325e964a96c92bd9201b23546455ac881190bcb20de64066c7e2d8f73b1e4d63b4ac73e18e29b1bb56360ec69b58cde319266310ec5f918ba8b16b862c1ec55cd8a6bb14366273ac4c018934311c362240c421d87ef30f3e61d3ec382986b330cd661866c2e6d857b30a4e6136ec24a98447307f260ea6c1b058310b0593609d8c112d81d5b030d604dec07458093b00955ffe6bfd517f5dafe165faf4bf35d7e1dafb995f600be9897ce3af9295f112be0017bb72f6d05ec68bd6797a81af4545e770bcc717941af1eb5e280bc29178012ef6f5ddb8bb8f176c7aecf75d8c2baf0d75952ea9b5d3feba559745f2e8255cf18b9be17331ae5cd5ca66b926971fb2e3625c590b88bd70cd2e0ff5c0aeb7ee96f8aade795bbbeb75216e532dc175b6eab6b596d1f2d9ae5b220b61dd6beb2d74d5ad5eb58596ac52d4f45a8b4b4f2969972d2885a3f6b453568592d01559f16b3be5672dacdbe59a4eb326965fcacb5d5958eb28b564c8ac903590dcb1f59639a2c6a258c12b15d56270ac44858770b0c7561492c204582c4b034560192bf9b57e12af9a55ee6abd3657944af0195db92bada57494ae6d55c912b89156ffeadda15b6d2b63e56b5aad4395a3c2b3d95668aacb0559162b19956204ac1cd57e62af4055d6cab88556c22ace3558aaaaf0155912aa92553f2aa5c554722a84e54f6ca9c895340aa5f354aa6a932952152a3a35461ea89dd50f92a1625418ea80ed4fd529f1453cf2a77c54eae29cc453870a6e9d4d8d29a90533f8a65d14c712984952f66a5cb54b4f295fc52ac8a53694a25293b652642a4a3948ffa917a521e2a419547eda8f4451d54a383946bba8cde5188ea2f054596a8a92513e2a257144692884c50f70a1c91434ca860b50afca13ad4229283c25066ea0a75410428177501d2a01893feb27f454fd929f8dd3ed127d044f8ea9efa13daba7adc4f4949e6fd3c972789d4f0149ddf93b76276654ebc09d52d3a5ca74264e7309cc15393f271f94e2ce9c37d382326fab4de329ba293700a6d764d9e29b14935dfa6b304d5509a84534c7268fc4d0e099f8d33a6266c44cc6c996d532912648e4c80298ded3176262614c3a0985013056a60214bf3497c4d2f4325dfb4bada9735d2e2825bc44b67e96a9d2d12a59a44b22e962252bffa57734adba959612ae5a553b4a9649508529cf2530f4a5249480d28bfa50f14a0c893f9127aea4eca49c68936b9268d24c904982092e11257d24a73493c89252d2461a484148f4c91c752349a460a48b06913bd222ea43d44869090b092119a41b24825690265200223f7f47dea8f9dd1ef923d74479e88f1a51df5a3b5d475a48e94d1ce8239384716e8e0cd1bd8a371f46d308d8391abfa34f5468e08cfad19b4a32e2464ac8c6f1189b230b5460588bec11790a2e9345c128b601167a22c66457ce8ad851570a2a60453ba8a5651464a284544f6c89cc11353a262644b30894751247a24054470a88c051141a21fc442d088371102ba1fd543e9687b110f1aa1dad43a58872990e0d21b974360e86a110d03a198e43222862450c032177f42dee859b90aec2155a4299e8515909ec2134d425a08492908e12113842160840d907d8a0f2541d4a8386d06ce20d13419248304505ca20b0e415108280904bd208f7410e081fad03b6206e840cce8179d02afa04e9408ee80fe101bea02fe404e4807bd00b0a00d1400ac7ff68ffab9fecc3fca07f748fea89fcd13f8a47ef54fda91fad03f4a67e748fcab1f8d83f0a47df6cfbae1f6d83ecac7d758fab29f4da3e8a87cf28f9a49f2cd3e4987c718f8a99f0d43e0927bf74f7af1eedd3dca67b754f6a61ecd53d8b27af4cf59f9eabf3d48c7a73cf4a79e8df3d0b279f48f3a81e6d13ccaa79758f2ab9e4d13c8b678f80f1ba9e2f83c4d67879cf0b69e0ee3c0d477f98efb41deea3bcd8777aceeb81dcf33b90676ff8edc21db073b52876820ecbc1d9003b10a76038ebc29d70f3ad447585cead21d52f3a960750e8e9de9d3473a59474948e8eb9d14f3a1a474194e7f29cf6439dd2739f8e6fa1cd7b399e473200e5ff9cb8b3961472a28e5069c9a039252722a4e4161c7ae38e6471b00e3281c5d438aba713ace2329c3f2386fc70c24e1461c2193832c7047ce0501c02537f546fc80df521be2837b626f50cde639bc4e377986ed4cdd659ba54373c06e5a4dc749b87436fe66ddacdb811b68b36c166d670da949b4b73686a6cf04d99d1b2c2364986c784d8ab1b0e1360dc6bfb4d7c01aefe35d0a6b844d6cd1ad283595a6b0e4d5da1ab36355666a904d4e79a94f351aa6a178d3f31a77134e0069a4cd3189a5af34a6e69304d2239a3dc346d068bd8d1451a20d3430a68410d0441a01c33f4467cc4cf5f99e4333b9c67598ce7719c72337e266deccd8319a9433442666b4cc9b198c73309465f5ccbb1996eb32d0465808cac59951932946650dcc9e219355325d2649d0c8fc191803221664248c81518fb431e7863b3cc73018dec31af86342cc64018c1b3174c62cb4c56118a55313c8625a0c479988893102a61e94c398186ba30c966176cc2b3984fb3091061078c1d6183353057860930c0ed18165301ee60210c00a97fb12fe705fb30bf2b17de32fae65f3bcbe4297c102f7485ecccbd5b97a4b2f3965e59cbc7f178872f0205de60bb96976ba2ec9a5d77cbab5174f52e9205d0acb9e2973502e5c05c9e8b902171942e2505c2e8b82696fe52deda5bbfcb74416e102db425b4dcb66796c662d7f85ae44b59416ab92d4a65a788b4ba969042d12e5a0a4b3dc967442cdb25999cb2fb165842ca1859260b214963b92c6a258ba0b13d9620b2c342584ccb061960472bfae57dacaf7c95e832bc30576a8aea215ccb2b8c456fdcadc995b242b57a56938acf49597f2b22e562a4ac1e957cb2aeb455bc4ab3f956152ab5855514aa721546f2a81e54e80a99b152cb2a4be547a8a8c0951102a14a540dca7e514f5829de453a04a70f94db829a8e53348a63394bf32972a52cb0a56014a5d293f052638a48b148ae2909a51f70a3b61470528d40518c0a2e31455d289f451220a212143c6286ba50bc0a146942252837850568a07d9408d2804c4ff009fac13eeb27d0c4f8649edd93d55279da4f2209e0d93bba276ac4ebac9d4313a1d273644e5389c749387b270164debc9ba2936dd26cec4d8309ad21353f2699e4d18099fe1339b2665c4cb0c9930931f6263144c49898611305e25ff24be40979892ecd25cc84b81096d092d39259c44b1dc961012bbd256a24abc8954092a1c2536a4a55894799288d2504849ef493a9926f024d18498cc92e91257124a1e492909220123dd2470648c9c91609225a243de486409096120cb240e0480088fd091f4223dc2479ec8f1091dbc23aa6473b08e4191c212378246d688d7a11a932347c467908cbe9191a23160461108bf09177922e3c45afc8b2f1160822b424551c8a729147f2283644ee089b0112fc22530448c888ed1117622230442c8882590fed21f1c43c88876490e6621c24436b086a490ce2219064306885e390b5b215f042a5c851e109d6212ee42464845f9085f2100241e84839f906e420d10418a482e39056720a18412b8822a903f62074240d0c816b902772043e4071480b31010120142400fc7fef8ff7f1fe363fb0c7f308fe061fb583f5307e780fc8e1f85c3ef5c7dc10fb1a1f57a3e99c7d098f9a61f2a83e3d87c490f8381efaa3ddd07b8d0f6bd1ecbc3d7f87ad58f5491e9d23d2407a158f3d71e6f23cc6079610f26d1e41c3c6d878ad0f0f91e1383c11877f18ef841de483bb3c77360ee0a1db5c3b55476838ecac1d88e3afc875c68eb361d5b23aa0075148e9d71d3103a4d4746f0e8861d04839f3073bc8e7191cd763999073048e5b11cab83940c72528e4501c7e638e44719e0e2d91c502388b470f00e1841c2543837c70410e02c1bf9437dd86f898debc1bcce378046ed60dd511b9f23728c6e2a8dbf91b74a36d2c6d778da981b47e367b46ccb0d93c1b1ce3622c6c1b0d7e11af1a35cd06b690d6731ac48357486abc8d5241a9a0351d46a0e8d3c81a6f634c90696a0d2771a43c3471868ba8d1161a186341b8680d8cfcb19ede33c7067628ce7419c383372c66b70cd1c1998633198660d0cbc8196f032c9065718ca8a1946c3277064c28c933191aa32234641d0c7eb18f3431d38637e0c6a218cae3181c62d78c55d18a22312e0622e0c4081877030d9861890c2c1184ce3085060df8c1701823a30320603a0c02117f9a2fdf05f990bedb17d142f8d85ef28bd8a17a7a2f3c05e518bc57177f62ee945da60bb00175522e9705d020b9b2172c42e44c5c600b86c170422df505bbe0b72b16da22da005b160b5e616b322d5245a7c8b4a1168c22d03459da0b368166422cb1459420b232163be2c65458a18b0f21613c2c14058010afb415ed82bc8c57688ae7c15c602b7a456cc8ad53159ee2b2ac56330ac17157882adf455948aadc155262a92054f98a99b152ac2a430545d0a86a1503a29f3053c28a72a14da629a4053210a5ee14b5a2957852858a4c5148f4290b451f28a38f1468628bf0515d0a26b144322872850bf8a139141ce2824c502389ffb13f6a27da04f8d89ecc13cf4278b84ef309dab13ac0274504e6389c7c1385e26f8c4dca89b551360c26ad04d3189a1d133a8266204c9a098ef1313a2612c4c06897c512ee225c784b6e0969b12ca6258484ae38958612a68253c44a528945b1283c24f6c49c68933e125e224ac0493589229123d62467848a6890fe1216e241ac480f08fd911f3823d58478888ebd11cec238a846ee08d9311a98233d8465c88c6e1185222fac45d108b581161222b24454188a3d113f0226a844b08891d111ae2223044228880a10f8221de44399086e910d3e21954430c085d110b30215344284884c410910211204201083ba106ea20cc44179082a9104d22087040e70818b10282203e0405a88073100741ffc03fd507f650fe3c1fb643f4e07e590fc301f73c3ec687d4e0fa121f31c3e3c07c390f7ea1eec03db787b360f5f61eaf43d3e07a340f3de1e6ac3cb3879230f1ca1e2743c2d078230efcc1de7c3bad877200edc81da843b2d876180eba81d6483aa40750c0e9901d21c3a25074050e77c1ce00399f072fb0e5801c9ec391c871fa0e37c1c600389f870fa0e1741c1e0381c86ff90df7e1bdf8379f06efc0dd6e1b9f8371d86df60db781b5e8369786cf60d9721b1e0361b86bfc0d7701adc8359906aed0d5561a9b43518869f20d3561a5b83496068f50d16a1a1ec341d068060cf8c19e1033a3067050cd8819a083321066080cb8c1961832a6065150c9ac192883230064270c7d618eb031bb863390c60418b183141062470c40a1873c30cd061620c24e183a43055860750c06e17fdc2fdc05f7b0be8017c282f6705e950bcb8178742eef85da40badc174d82e7c85cbf0b906171282e0605bd40b72416d3c2d8b85adb0b53a169942d14059f00b374166082ca5059110b1ba162742c33058310aff215f082bc00574b0ae2015b6c2b51856620ac60157ec2ae0855820aa8c154342a6a0549b0a8ca1509829f8053bb0a6fe14d082985052d20a538149942914051f70a3801464028ad851210a1d6142f42845050530a03a13f9027d284f6a09e5e13bf0276384e9109cb21388c26f584dbb09af61352c268884cdb09950131ac261a04bfe0979c12e5425b184b310960412b24254904a5c09460127f024e384992092ac124702474048b3090f0121182407047d708f4a11dc4239e0470c08dba11a9023398464408c181177022d40457208a7c11438226c844a5088ea1110c2208043d90874c10dcc21a004314085b610aa0213b0424a084261079420d5041750828410440206e040ae080ee1010c200d03fee07f720fe041fa503f1607dd80faf81f4103e5007c500f7e01ee203d9507ac80f4c41e7f83cd20793a0f1a41e1d03c0d077c80eedc1dc083b510764e0ebd81d6883a9d074d60e8f41d07039e1073640e6041caa8391f071ec0e31c1c4e83869070760e0541bf1837b406f0c0dd601b95836fc06d9c0da6c1b350363e06c1c0d7741ad50357d06aa60d48c1a7b834cc069340d1b81a2103419067d20cf1019cd0336e0667a0cc3c196f032b20650c0c980191703205063b20c6a818bc83149062380c3dc1864030a0060e60c10c180d02fef05f900be6817b902f4405e2e0bb9c176082e9005cda0b90c170c02dec05b800b65c16b702d3f05a2e0b3b4166102c93058ce0b0f8160902beb057800ae5c15b882b44056320abcc156702a9d054e80a930151302a00053a80a6b014c18295a0526a0a4301470828be051280a1a014210281804fea09f4413d38277c04eb209cbc1382826e004d6e09a4013388264c04c3e097d012e5825a904b000956c129b0250a049c609308124e8247b048a6090b41203023e00476e08e3811b4823480463e08bd41166022a50450608978111d82216043dc0871010ce82179042bc084d81088020ed041920829410408205b04074080580ff901fd103f5a07e380fb301f4003e3a07bd80f6681eac03d0a079980f2101e2103c02077840edb01d9203ae20753c0e9801d0a039ce0730c0e5101c7f038b8071000e0e81bfc037b006ecc0dc681b680369206c940d8101ae50358e06a980d4501a6a0348e0688c0d00019df033860668c0cbf0195c0327c064880c83818e10317a062800c40818630308c0608c0c04017e802f9605eb00bc88176c02e9405cb40b87816ee02d9805acc0b480166d02c9a058bc0b04815ef02ba2056d40ac88157902ab2054f40a8f014ff029ca0531c0a5481486028d0051340a1a01415027ec04f6409dd8139e026fc04d8c09a3813290261204bc4096b012ba0253a04a0c09350124f024680486008fe011dc0238a046a808cb01179022b8044ec088e81100021c80431c085501091020fa0419008230102c0202003fd807ed80fc201f5203e5807bc00f5f01e8603c9c078700ef501db203b10075500e9301cf60397c072280e3001c2e037e806f080dc501b5e0365006bb80d6001a92034d0068c00d02019cc03348065d80ca601922031ec063080c4b018680305c060100bec0179c02ef005d400b93016f602d8c05a680b340163e02c24057980add0158e02ac8055080a8c014ee02978052380a310143e0281404f9809dc0138c026d004ce00985012e00256804a2809300123402424047a808df01194022d804528088c010f2021a0042c8084a0106a020800404807f700fc801f4003de807a900f2e01e1803ba0076300ea601d0403968071800e0e01bc0036e806ce00d7001a9403498068500cec0199403298064200c62018880308805fc00bdc0177002e4005b700b4c0165802c18057600ace0156402a50053800a54014700285004fd009dc013780267804c10095e01280024900480008e201190022a004450086801094020c8040b007fc00fbc01f1003d60079000ed801d5003a00072400e1c01bb80369006b600d3c01a2003370065000c70018780307005ea00bac016f002d10058800ae40157002a30052a00a28014000275004d20097c012a0024b0047c008d001140021d004260082800ff001f3003ce0077800e9801c90037c006e000d7801a60033a0064c00c48017d002ec005bc00b30015b002a40052400a20013800262004a4009100119002240042c0081800fa001e4003ac0071000dc001b0003340064000c100178002d00057000a60014000268004a8008d001120020c003f00079000e4001b0003300063000bc00168002a0004f000940011800210003e00074000d800190002e000540009c0012000200003c0006c000c00015000240004000070000b00012000200003000040000600008000000000

def countValue (n : ℕ) : ℕ := (packedCounts >>> (19 * n)) % 524288

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem table_packed : table = unpack 19 3001 packedCounts := by decide +kernel

theorem count_lookup (n : ℕ) (hn : n ≤ 3000) :
    OeisA262403.primeCountTriangular n = countValue n := by
  rw [← count_f]
  have h := good_table n (by rw [table_length]; omega)
  rw [zero_add, table_packed, unpack_getD 19 3001 packedCounts n (by omega)] at h
  exact h

def packedWitnesses : ℕ := 0xbad0c3bb5048bae0a3bae098b771f7ba30f1b9c120bad06db69221ba8096ba7096b89179b8717eba508ab990faba407cba307db7e193b721cbba304ab8c12dba005cb7d17cb9d06eb9d05eb9908bb9808ab7d15eb9905db9a032b691b9aeb36fb97030b9207ab52210b6c190b7e11bb9202fb890adb8e05cb8b07cb3825cb8b05db39251b8b02fb8805bb89030b8407ab69155b6d136b8206ab790c9b7e087b481e8b7c089b6c113b720dbb7d049b7c04ab750a0b75094b7706cb700b5b78031b63112b5f128b75031b3a1e7b73030b71048b70047b6f047b6e046b5e0f3b630bfb66093b59103b6607ab50135b4c149b5d0bfb6207bb64048b4c12fb5b0aab19226af52a6b5b086b5f030b59086b540b4b2f1a7b5b02eb5607ab4e0c9b5506bb5702fb5405ab5206ca813c7b52049b4e07ab4f05ab5002fb07221b420d3b4d02fb4c031b4905bb2a15fafc233b35109aee261b4602fb350f2b0020fb27146b42031b4102eb380a9b3809db3e030b3609dadf26eb3a045b2c0e0b3606ab3605ab2e0b2b3602fb32069b1a13ab3105bb32031b2a09fb3002fac429eb1f0eaad026db2b047b19102b2805ab2902eae6204b21093b150fbb20087b1e091b1a0b3b21046a64389b1b086b170aaaed1b7b1d02faec1b2b1806cb07109ad3213ae21ceb16048b060f0b0f092afe11cb12047ad41f0b1102fac5226b0b079b0a078b0a068b040a6af8105b08058af70feacc1e7ad51b9aec136a822e5b0402eafc09daf80bbaa825aaed106aff02eafc058ac91c3aef0d8af8069ae7107aec0d8af7046af406aaf405aaf206aaf402e9cd46aaf005ba6e2e3ada11bae20d7aee02eac9171ae10c6ae6085ab91b3ae5077ae802eace12fac814fae4048ae3048aba18badc08fac9128abd16aadf02eade02eadc045ad9069ad5090a43318ad8046ad802eaaa19ead3069acb0bbaa11bbad2048ab713b9dd3fbace058ab413aac20ceab6120a3c303aca047aca030ac8048ab3111ac6045ac5045ab70dda9d17eaa3157ac0056ac102fac002ca9e15daa6126aa412daa1139ab20aeab8057a9e139a7e1d9ab5055a8d188aad0a5aac0a5a8c17eab202faaf058aaa08fa811a1aa8090aac045aa40a8aaa048aa6079aa00b0a9f0b0a92113aa40599bd3d9aa4030aa302ca601f9a9e069a9a090a80150a8d0f4a4c231a9c02fa98067a8c0dba93090a9802ea5b1dea880daa830faa8d099a8c098a880b6a6e165a860b6a571cba860a1a3f223a89066a84099a8309aa40210a8802da3622fa81084a82069a81069a6f10aa780bba6f0fba3f1efa7a085a7e02fa481bba6f0d2a79058a5f135a6e0c0a7208da76043a6c0b7a6e099a70074a381d4a2e1faa5a11aa6e057a0627fa6b068a2f1e1a6c02da57105a3d193a68044a321bda6702da560e8a62065a560d8a60066a550d0a5d073a5c073a41142a48111a530b5a3018fa5b02aa58058a58045a55066a5108c9c72f0a460dda51066a3b11fa5202ea4d072a4e054a4d054a4e02ba4b055a36112a48066a34112a47056a3f0aba43071a42073a0f1bda43043a330e9a3f067a3a099a2911ba3b076a3d0469ca29ca39066a38067a38056a15165a3802ea2011aa34055a220ff94f3bea210f9a30057a2c081a280a3a05182a2b065a26098a2c02ba0b14ea1b0dfa0b142a1a0d6a26045a26030a22066a1f0809d122a9cb23ca2102fa0014ba1f02aa1a0719f6172a1c02ba170749c9226a051029e71a3a1207fa12072a0a0bda0b0ab9fa123a030dea0e064a1002c9de1a3a060a0a0708ba040a0a04095a0a02d9fb0d59fa0d5a0702d9f70de9f40ed9e31529e812f97b2cfa0102c9f90969ff02f9fd0439712dc9fc02c9f20aa9e31169f80449e90dd9f702d9f602b9f007e9ec0a09ce1689d414193934c9e00e79ea0809bf1989cb1579373449a61f59cc1419e60649e50659e60439d30fc9ce1179e00749e302b9dc08c9df0569df0449da0809ca1019cc0ec9ce0d59d80649d30969d70539d50659d702b9c21009d502d9ce08a9c80bb9d202b9cd0729c20d39cc0659cd0449cb0549ca0549c20a79c00b19c902d9c009e9c207d9b50ea92d2f49c402c9c302b9b60c39c102c9bb07f9ad0f29bd0419b10c39b80709b409499d1369b407c9b802b9ad0b39b30659b40449a20f198d1669ac08b9a50c39a00e29ad0579751bc9ab0549ab0419ab02997e1829a50709a60549a406299a0c099f0879980c09980b899f0639920d899a08799908799e02c9910c099b0439571e798b0d89890e19890d99830fd99602b99404397713493723d9870b997712299002d9860a698808898907098b04098a0429790e79022bd95918d96f1159820709750df97b0a695717f9491b893520397d06195f14297609c96b0ed9700bf95017997209b92f1fb97802a97406397107b94b1759650d797302996d07c9122439251fe95a1009630b696d02a96c02a9600b794b13c96506f96704296009196602a94d11296106196204296202c95d06d80147895b06d91020790f20795c02d95b0299570629111f195307a92b17e9191c695502995205393d1099470b795004092617494c06393910294c0449490629361018d628093e0b793d0b992d12092514694007c94402a9320e594104393b0879330c693f02d93e02a93906e9280f79300b48f01f492b0cd93605292e0a39350409230ea90c1679210e98fe19d91711c92d06290616b91b0ef92c04292c02b91a0e192a02991310391e0aa91f0998ca2309130e990b1169180b29220289200408cc21591e03f8ea19c91d02b8fd1389031109110a391902b90f0a390c0b58e81819130529120519090ac91104090b08590d0618ff0da8fe0da90a0607ef3f28c61de9050779040778e514b90702b9060278f40e28ff07a8f90ac90103f8e31318fe0538fe0408f907a8fc03f8f30a28f706d8f00aa8ef0aa8f00978f10848f602b8e70ca8e60c98ac1e28e10df8da1078972208eb06d8ea06c8ec03f8d70fb8da0e08e903e8e90298e60508e702a8e00838e40408ca1188e302a8e00508e10298d809988a2118dc0528d70848d70788db02a8d308d8d803f8d703f8d405f8b01568d205e8cc0958951bd8c30d08991a58d00277e33888b610b8cc03d8a814c8cb02a8c705e8b80df8c802c8c70288c602d8c40408ba0a88b10e48bd0778be05e8b60a88ae0dd8be0288bb0518b10b08b60768ba02a89514a89c1208b70298ad09e8b106b8841818a80af8ad0758711c18af03e8aa0758a708b8ac03c89d0cf8a805f89f0b085a1f68a703e8a008c8a602b8920e989a0a688f0ef89909d89809d88312489d04e89e02989807588f0be89a03e8950768860e98920817e72fe8880c789305088c09487213889103c89102988a0808840af87211e86914788707588706a88a02985f16388108a87c0ae8860298740da88303e87a09d8431b888102886e0e18690fa81b23186d0d387806987b02b87a02787902b87207e86f09381123686f07f87006987104e8660b386c07586f03f86d04e81a20086d0298271cc86805a86606786902886604c7ff23e84513685d0938491178560bb85d07486003f85d05d85e03d8480f985409a85b03e85b02985903d85704b8470d98570278480c585007685303f85302a8460b682a1518460a584808984a06a7d62658420a48380e584a02984208784108883b0b48310f184403c8370ba84302883a09284003e83b07483c05c83e02a83d02983a04c83706582b0c880618383505a8290c183305d83502983105c8300598320288280998181017f01b17c723482c03d82309a8160f08200a182803c81c0b27f517e82602980a1128190ab80412781e0668021277d11e87bd2238051078190698110ab7f115a81705981902781604d7e21888050d681403d80f07281005a8060b18110268040b180e03c80e02880707d7d618b7d518b7e01587e214b80207d8070287fe08f7e51297622c67f90a180004d7ff04c7fa07c7f50a07f807c7fd0287fb03c7f507c7e80da7ea0c67ed0a87dd1097f30597f40397c41727f30287e70a87e20c57ef03d7e80867ed03b7ed0287eb03c7eb0277b61807e90267d00fe7e00847e20657e403b7d90a87e30287db0857ba1497df03e7c80f97ce0cd7c90e77cf0b77d80587d804b75b2687d604d7b81227d305b7cf07b7d204c7bf0e57d20277bb0f07d00277bd0d77cc04d7b90e37cc0277ca03b7c705876022c7a612e7c603c7af0f57c50297bd0817622147c20257c00397c00257be03a7b608c7bd0257bb03c77a1ad7a90d17b90267b703c7a00f673a25d79e0f67b303c7ad07a7b103c7b003c79c0e37ac0577a20ae7960f579c0ca7a109f7aa02a7960dc7a40647a70277a503a79d08d79c08c7970ad7a202775d1b579e04a7930ac79b05679806e78a0d679b02679308476e15579406479206f77d0ff79502776d14378a09579004a77211e7830b477c0db78c04978d0257880657800a678804a76b11878604a78405976f0f276d0f872b1f478104a78103b77908a78002677708a77e02677a05477c02477507a77903a77803b77307076f08b7760277630d477402576f06277202477102576b06f76e03970422276c03b76b03b76805776606376208276207876504976305776304976402774f0dd75f05676003973514e74a0e475906e75c03a75c02675308875407675803975306b7550497500747470b774d07f75302375103875003874f03a74d04b74e02671d16274b03a71816d7330ed74902672b10d74603874602574106173a0987340bc73e06174102673a07573a06b73508f73c03873c02573407f73307f73803973207773405571c0fd6ac26872b09272d07673103a7220bc72c0606e81b171b0d572c03772a04772904772a0226d01e872703a6de1b77260257250277190a07120c971f0576f514e71907e71f02470b0d471b04771a04871706271307f71704871306b7010e571206071006971005e7070a66ea13b6e31546d917770f02870c04870b04870b0396c819f7070557090257080257070256fe0866c319b70005f7010466fb07f69c2056eb0de6ed0cc6f906d6f50866f90546fa0376f80476f90276f107b6f305e6f00736e00dc6f10536e90956d80f86ec06a6eb06a6eb0605c138c6ec0396a919d6e60686e605d6e60536c312b6ca1056e205f6e40396e40246e30276e20236df0476dc05e6d409c6d90696bb11d6d805e6cf0a26d605f6c90bd6d80256ba1056d60236cd0836a315b6d10466d20236cd05e6a51436cd0456cd0376c905f6c40866cb0266c108d6c803869715b6232926b00e16c304662f2716b20c46ad0db6b808d6c00246b00b76be0246b209c6bb0366ba0366b60606b70476b50536b305f6a40c96ae0796b204567f1636b103568b12b6b00236ad0486aa05d6960e669d0b66a705d6a70526841276a306869f08369c0946970b06a20466a30246a10366531b66a002369b06069906969c03969c02569b02669a02369902369703869405260b25167c0ec67710067410968f0506760f768f03868c05168c0445d62ac66f10068904368a0236890226601316790af68205d68205168402268203666111168102367a0716650f063719c67309266d0b467805267903664415f67802366e08967503666b0916710516660a56610be66a0786491295fb21566a05c66905b66c02366a03566a0226680356630666670226630526570ac6620456560a566202465a07665e04462e14f65d03465209765408063911264f09765605265504f65106f65602465403364d07764908f65004464c06561b15b64b05b64c04464c03664905064307f6410876370c264802263c09564503464502363e06f6430246410356410236220ff63906d63d03563a04e63a04263b02463a02263306f63008063405163006f5cc1f26320436330226140fe6160ef63002262707f62d03261d0b462a04562407761e09a6240646150c562106b6080fb60211161f0625f314561a07c6210215f413761b05961e02161b04361b03461b0226130766100856040ca61206561006c6010ca5f51006020b860709160e04c5d217460b0575ff0ae60c03360208c60b02160406d5fe0955e610e5f70b460304f5f10cc6020435f60a16020235ff0446000235fd0445ba1855f90585fb0335f307d5dd0f65f107e5f504e5f60335e60b35ed07e5d210b5f20345f20225f10235da0d25ec04e5e70735ed0215ec0245e90405e10825ae1655e007b5d40c15e304c5d50b05d10c25c50f95d30ab5e10225e00235871b95d806a5dd0235c40dc5d903f5d90315d20735d60415ca09f5d40415ce0745ae1195d30225ce0595ca0745cf0345cc04e5bc0bc5ab1075cc0235cb0215bd09e5c604d5c70335c00735bf0725c204c5c00565c301f5c00405c10225c00205bc04d5bd0355b507b5541db5a10e15b60585ac09c5b504c5891335b304c5ac0805af05f5b30205b20235861275b001f5ab0565ac0405ad0205a009459f0945a90305a80325a30605a60325a602158e0d25a104b59f0555a003f5a101f5a002159e0325850dc59a04b59805559804b58e09559604b59604058c08e5820c458d07958c0795840a853f1a058a07258807958209c58408858c03258a04158506958008758604b56f0d958603358503258403257e06858302258103158003156c0bf5700a457d03157706557b03254913a56f08b57902055410657503c56d07e5650aa57402057302256c0675590d356a06756d03e5570cd56d02056c02156804b55e0905680325680204f91dc5630485610545550a35620325500b355e04856002055f01e55c03e55d02155a03f55506650a19053510455702f55404954b08b5450a852812254808b55202155101e52b10852611754905e54706554a03e54406c54903254902153f07c5340b754601e5240f854402052e0c254202254102053e03d53508153b04853606c4ef18453a03053a01e53803153802153305353602053402f53303153103d53202153002f52707b52f01f52e02152507452c01f52008952a02252802f52802052701d5260215250205140a652203152102f51f03d52002251f02051d02f51c03051c02150a0a951a01f51901e4fd0da51701f50f06b51303c4fa0d551004851103050608650e03c50d03b50e01f50108d50b02e50406b50a01f50902250603b50404750601e4fb08150005350103d50003d4fd0524d710f4fe02f4fb0464f90514f80514fb01e4f902f4642184f603c4d90e44d50f04c312c4f10464e60924d60db4f101d4eb05b49b18b4ee01f48c1ab4ec01e4eb0204e10794e901e4e702f4e503b4ce0ca4e10514d509d4d907e4e003b4cc0bb4e001d4df01f4d80614d904f4db02e4d50624d902e4d50514af10b40c26b4b10fc4d50204cc0704ca0774cf0474d10204bc0b34cd0394b50ca4c008d4c50694c80474c10744c802f4c702e4ae0ca4a60e64bd06c4ac0c54c301c4b40944ba0684be03b4b10954bc03a4980fa4b70584bb01f4b604e4b106f4aa0934b602d4781494b501f49a0ce4861154ad0574a906d4b00204ab04d4ae01d4ab0394a10834ab01e4830ff4a20694a50464a503c4a601d4a50204a203b49608d4a202149807449109849e02d49905647e0e049904549b01d49a01e4830ba49106648c08249403948e06649401e49004447a0c348a06648508148f01d48805f48c03048b02d48b01c48604d48802d48305548701d47d0734830384810424630e146f0ab47d04d47c04f47607347b04447b03947207943f13a47505547604346909447304d4570da4680894720383cf21447102d46607e46c04c43e1183fe1b346606246605b46406346a01d46802a44b0d346701d46601e4520a745907c46301f43211445906946001c45c04245a04a44b0a345c01e41415445803845106b44b08945105c42711145204345401d44b06a45102c45101d43e0a244f01e44905444805444c01c44505b40714744901d44205b44701d44403744501b43b07043209d44201d43d04a42e0a143e02a43d02a42f08d42e08d43903a4370434360424250a542a0884200b243303843104143103743201c42f03743001d42308042506f42b03942107b42b01e42803642901d42801a41609a42502b41f05941e05a41d05842201d41d04941009441b04941905241805141605a41206d41a01b41504a40d07941701d3fd0bb3d912d41103f41004040d0513f00da40d04040c03e40506c40b03740c01a3db10b3ee0c73aa17e40801c40602a40303f40501d3ff0513f408f40102b3ff0373fc0493fc03f3fe01b3ef0893f70533f50593e60a53f40523ed0783f602a3ec0713e907c3f401d3f003e3f201c3ee03f3f001a3ea0503ed0293ea03f3da09c3e70473e90273e90193e801c3c50da3e601c3c40d63e401a3e202c3e201d3d30863d20863df01a3dd02a3d605d3dc01c3d604e3d60453d80263ba0c93bd0bb3d303f3d203f3ce0573cf0473d102a3c507c3be0993cf01c3c705f3c605f3cc01a3ca0293c902b3c901d3c40463c50353c40333c50183c103f3c301d3c10293c10193bf0273be0273bc0323a70a73b903d3ba0293980d438510b3b801b3a50953ae0613920d83b401c39d0a83b00313ae03b3b00193af0183a60633ac02b3ac01c39d0843a504c39a0883a60313a60263a601a39f0563a401d3940883a102a39208834715d39706239406d39b03239206d39a02639a01839703539801b39701c38d06739501a39401a39103438806d3900283780ab38f01a38c03238007b38704c38903338803337d07536a0c138701b38601b36e0a637b06438103137c05238002737e03037a04a36d08e37d01a37b02837a0273790263770313770273760283580bf34a0e737302837301b31116536c04a37001936e02636e01b36d01a36505835709835509c36703036603236403a35a07336501935607d3360eb36201936101c35f02635e02735b03834709e35306235a02435a01835802735702835602735204334608135004135301834906234c04834b04734d03134605d34904134605033e07834902734901a34304a34005734601934501b34203031c0d734102533d04230610a3200bd33e01833d01933b0253230a42d715e33901933503832608833601831f09d3140c033103033201932e03832905532f01732805030c0c332c01932a02532803030f0ab3260303270173260193230303060b83220253010c13040b430f08731805631e01a2f10df30809331b01931a01831304e30d06a31104e30907431501931103730d04d31201730c04730b04730805530e01930d0182ff07330a02630a01930702f3080173070193010453050172fc0572fb0572ff0363010192fe02e2e90962f30672f00702fc0182f80372ec0762f70302f30442f70192f60162ec05d2e20862f20242f20182f10182f00162ef0182ec02f2e903e2ea02d2d90862ea0162e702d2e70232de05c2e004b2e50182dd0512e30162df0362da0532e00172dc0362ca08c2dd0182d803f2db0192ce06b2d005b2c20922d70182141ca2cc05a2d202c2d30162cc0492cb0492cc03c2960f42c106e2cc0222bd0772bf06a2c90242c90192c00552c00502c402d2c40242c10352c30152c002d2c10172be02e2bd02d2bd0232bc0232ba02d2bb0162b50442b90162b602d2b60242a906b2b302c2b10352b30162af0342ac0412ad0322a60572aa03929f0702ac0172ab0162aa0142a702b2a602c2a701626f0e929b05f2830b129c04d29d04129705d2a001629d02c29e01629a03329a02b29006229802b29901729801625410028f04c28607229401629003227d08929101529001528306628c02c28a03228c01628902928404828702c27108f27607a28601727407927906028003428201527905127b03f27f01527b03127a03227305527803126b07027603126f05526d05a27402a27103927401627003226905526406726a04526d02926e0152690392420c126a02126902126403e26204426602226303126501526302026102b26201422c0d825e02a25904425e01525a03225c0142460842580272500542320b325403325303225302925301f25301325201424d03825001524605324903e24c02024803724504424005724901524403723a06324502023b05524202624002f24102024101623f01e23f01323b02f23704123b02123b01523a01423602f23602823303623302f20d0b32340162000cc23002823101322405e22f01421d07122d01520e09922b01422a01420d09322503022701421b05a22302822202822003021e03621a04620409121f01321106021b02721a02721b01520c06321303f21602521303421501c21501321102f21002f21201420f02720e0251f708420a03420d01520703b20802f2060352050351f207d1fe04d20501d20202e20102d1ff0331d90ae20001d1fb0391ff0121fe0141fb0261fc0141f90261e307f1ec05d1f701d1f103d1f60131f30261a80ed1f10251c40b51c60af1e00681eb0331ee0131ec01e1d607a1e503d1df0541e70251e80121e601d1e501c1e30251e20251dc0411de0321dd0321df01e1cb0711db02b1da02b1d204f1da01d1d60311d602b1ca05d1d50241d501d1bd07c1d20241d30131c30601cd0301d00131c80401ce0111cd0131c40441c503a1ca0131c90131b80621c30301c60121b90541c102c1b904d1c101d1ad06f1bd0291b40501bd01b1b005716a0e81bb0121b901a1b60291b701b1b103b1b003a1b50121b301c1af0301ad0361b001a1af01b19e0641ae0131ab0231ac0121a20461a70291a602a18f07a1a50241a60131a50121a40111a300e19f02919904119a03819f01119e01119d01118b06119702d19a01119901118606419701118406419103018206419201b19201219001b18504b18f01217407818d01118503b18b01018a01018801c18801117e04318202d17805317a04817f02d18201117e02617f01a17c02616a06617a02817404017b01116506817103e17103917502117601117301f16804c17300f16904216e02617001016404916e01116304516004b16802616a01016203916303016700f15106516500e16301b16301116001e15f01e16000f15703c15d01815d00e15c01015403815901715900e14f04115402515302515500f13507b15101f14305315001a14205014f01014e00f14b01f14a01d14b00f13d04b14901114800d14701014401e14401811109b14002414200f14100f13803a13f00f13e00e13304113b01813901e13403213900f12e04013701013600e13401713400f13301013200d13100e12d02212104b12803012b01c12c00e12b00e12303312302f12801012601512600e12102812301712201811e02912100f11b02b11b02611d01711c01611a01a11103c10d04611900f11701611601610f03211500e11301511101b11001b11100f10c0260f406610703110c01510a01b0f805410a00c0f70520fa04710700d10501610102510400c1020161010160fe0210ff0150e90580fe00e0f702d0fb0140f801f0fa00c0f80150f70150ee0360ec0380e60460f400c0f300c0f001a0ed0240ee01b0bc0850ed0150ed00c0ea01a0eb00f0ea00b0d704b0e800c0e700d0e600d0e201e0e30140e300c0e00190df0190da0290db0210de00c0da01d0dc00c0db00c0d801a0cd03c0d60190d700b0d10260d500b0cf0260cf0220d200b0d100d0ce0190cf00c0c702c0cd00c0cc00c0ca0120c10300c80130c20280c700c0c40180c40130bc02d0c20110c10100c000f0bf0110bf00c0be00c0b90200bc00b0ba0120b90120b80120b401e0b700b0aa0370b500b0ac02c0b300a0b200b0af0170b000c0ac01b0ad0130a402d0a901b09e0370a70190a900b0a80090a60100a201d0a500b0a10190a20100a101009e01a0a000c09f00909e00b09b01609a01509601f09a00a09801009601309401809600909101c09400b09300909200909100b08602c08d01408e00a08a01808c00908b00b08701808900908800b07203f08002108500a08301008201008100e07f01208000907702407b01607b01207801907b00907a00b07701107700d07700907600807500a07400907300907001107100806b01c06e00e06901b06c00c06c00606b00b06801106701206201d06600d06600806500806400806300906200806000c06000805c01305d00c05d00805c00705801404803005601305800805401305600704802805400805200c05200705100804f00c04f00804e00504d00704c00704b00704801004601104401404600904500a04500704400804300704200703f00d03e00e03801803e00603c00a03c00703a00903800d03900603800703700603500a03500703400503300403200802c01202a01402c00e02e00602d00502c00602b00502a00502201402800602700402600502001002200b01f00e02200502100502000301e00701e00401d00501a00901a00701a00401900401800401700401600401500401400401300401200301100301000400f00200e00300d00300c00300b00300a002009002008003007002005003005002004002

def pair (n : ℕ) : ℕ × ℕ :=
  let v := (packedWitnesses >>> (24 * (n - 5))) % 16777216
  (v % 4096, v / 4096)

def checkPair (n : ℕ) : Bool :=
  decide (2 ≤ (pair n).1 ∧ (pair n).1 < (pair n).2 ∧ (pair n).2 < n ∧
    countValue n = countValue (pair n).1 + countValue (pair n).2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
theorem pair_checked (n : ℕ) (hn : 4 < n) (hN : n ≤ 3000) : checkPair n = true := by
  have checked00 : (List.range' 5 50).all checkPair = true := by decide +kernel
  have checked01 : (List.range' 55 50).all checkPair = true := by decide +kernel
  have checked02 : (List.range' 105 50).all checkPair = true := by decide +kernel
  have checked03 : (List.range' 155 50).all checkPair = true := by decide +kernel
  have checked04 : (List.range' 205 50).all checkPair = true := by decide +kernel
  have checked05 : (List.range' 255 50).all checkPair = true := by decide +kernel
  have checked06 : (List.range' 305 50).all checkPair = true := by decide +kernel
  have checked07 : (List.range' 355 50).all checkPair = true := by decide +kernel
  have checked08 : (List.range' 405 50).all checkPair = true := by decide +kernel
  have checked09 : (List.range' 455 50).all checkPair = true := by decide +kernel
  have checked10 : (List.range' 505 50).all checkPair = true := by decide +kernel
  have checked11 : (List.range' 555 50).all checkPair = true := by decide +kernel
  have checked12 : (List.range' 605 50).all checkPair = true := by decide +kernel
  have checked13 : (List.range' 655 50).all checkPair = true := by decide +kernel
  have checked14 : (List.range' 705 50).all checkPair = true := by decide +kernel
  have checked15 : (List.range' 755 50).all checkPair = true := by decide +kernel
  have checked16 : (List.range' 805 50).all checkPair = true := by decide +kernel
  have checked17 : (List.range' 855 50).all checkPair = true := by decide +kernel
  have checked18 : (List.range' 905 50).all checkPair = true := by decide +kernel
  have checked19 : (List.range' 955 50).all checkPair = true := by decide +kernel
  have checked20 : (List.range' 1005 50).all checkPair = true := by decide +kernel
  have checked21 : (List.range' 1055 50).all checkPair = true := by decide +kernel
  have checked22 : (List.range' 1105 50).all checkPair = true := by decide +kernel
  have checked23 : (List.range' 1155 50).all checkPair = true := by decide +kernel
  have checked24 : (List.range' 1205 50).all checkPair = true := by decide +kernel
  have checked25 : (List.range' 1255 50).all checkPair = true := by decide +kernel
  have checked26 : (List.range' 1305 50).all checkPair = true := by decide +kernel
  have checked27 : (List.range' 1355 50).all checkPair = true := by decide +kernel
  have checked28 : (List.range' 1405 50).all checkPair = true := by decide +kernel
  have checked29 : (List.range' 1455 50).all checkPair = true := by decide +kernel
  have checked30 : (List.range' 1505 50).all checkPair = true := by decide +kernel
  have checked31 : (List.range' 1555 50).all checkPair = true := by decide +kernel
  have checked32 : (List.range' 1605 50).all checkPair = true := by decide +kernel
  have checked33 : (List.range' 1655 50).all checkPair = true := by decide +kernel
  have checked34 : (List.range' 1705 50).all checkPair = true := by decide +kernel
  have checked35 : (List.range' 1755 50).all checkPair = true := by decide +kernel
  have checked36 : (List.range' 1805 50).all checkPair = true := by decide +kernel
  have checked37 : (List.range' 1855 50).all checkPair = true := by decide +kernel
  have checked38 : (List.range' 1905 50).all checkPair = true := by decide +kernel
  have checked39 : (List.range' 1955 50).all checkPair = true := by decide +kernel
  have checked40 : (List.range' 2005 50).all checkPair = true := by decide +kernel
  have checked41 : (List.range' 2055 50).all checkPair = true := by decide +kernel
  have checked42 : (List.range' 2105 50).all checkPair = true := by decide +kernel
  have checked43 : (List.range' 2155 50).all checkPair = true := by decide +kernel
  have checked44 : (List.range' 2205 50).all checkPair = true := by decide +kernel
  have checked45 : (List.range' 2255 50).all checkPair = true := by decide +kernel
  have checked46 : (List.range' 2305 50).all checkPair = true := by decide +kernel
  have checked47 : (List.range' 2355 50).all checkPair = true := by decide +kernel
  have checked48 : (List.range' 2405 50).all checkPair = true := by decide +kernel
  have checked49 : (List.range' 2455 50).all checkPair = true := by decide +kernel
  have checked50 : (List.range' 2505 50).all checkPair = true := by decide +kernel
  have checked51 : (List.range' 2555 50).all checkPair = true := by decide +kernel
  have checked52 : (List.range' 2605 50).all checkPair = true := by decide +kernel
  have checked53 : (List.range' 2655 50).all checkPair = true := by decide +kernel
  have checked54 : (List.range' 2705 50).all checkPair = true := by decide +kernel
  have checked55 : (List.range' 2755 50).all checkPair = true := by decide +kernel
  have checked56 : (List.range' 2805 50).all checkPair = true := by decide +kernel
  have checked57 : (List.range' 2855 50).all checkPair = true := by decide +kernel
  have checked58 : (List.range' 2905 50).all checkPair = true := by decide +kernel
  have checked59 : (List.range' 2955 46).all checkPair = true := by decide +kernel
  have hi : (n - 5) / 50 ≤ 59 := by omega
  generalize hq : (n - 5) / 50 = q at hi
  interval_cases q
  · exact List.all_eq_true.mp checked00 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked01 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked02 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked03 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked04 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked05 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked06 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked07 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked08 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked09 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked10 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked11 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked12 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked13 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked14 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked15 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked16 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked17 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked18 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked19 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked20 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked21 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked22 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked23 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked24 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked25 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked26 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked27 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked28 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked29 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked30 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked31 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked32 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked33 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked34 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked35 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked36 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked37 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked38 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked39 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked40 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked41 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked42 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked43 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked44 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked45 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked46 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked47 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked48 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked49 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked50 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked51 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked52 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked53 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked54 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked55 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked56 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked57 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked58 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked59 n (by rw [List.mem_range'_1]; omega)

theorem positive_of_pair (n k m : ℕ)
    (hk : 2 ≤ k) (hkm : k < m) (hm : m < n)
    (he : OeisA262403.primeCountTriangular n =
      OeisA262403.primeCountTriangular k + OeisA262403.primeCountTriangular m) :
    0 < OeisA262403.a n := by
  unfold OeisA262403.a
  apply Finset.sum_pos'
  · intro i hi
    exact Nat.zero_le _
  · refine ⟨k, Finset.mem_Icc.2 ⟨hk, by omega⟩, ?_⟩
    apply Finset.card_pos.2
    exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, he⟩⟩

theorem positive (n : ℕ) (hn : 4 < n) (hN : n ≤ 3000) : 0 < OeisA262403.a n := by
  have hc : checkPair n = true := pair_checked n hn hN
  have hp : 2 ≤ (pair n).1 ∧ (pair n).1 < (pair n).2 ∧ (pair n).2 < n ∧
      countValue n = countValue (pair n).1 + countValue (pair n).2 :=
    of_decide_eq_true hc
  apply positive_of_pair n (pair n).1 (pair n).2 hp.1 hp.2.1 hp.2.2.1
  rw [count_lookup n hN, count_lookup (pair n).1 (by omega), count_lookup (pair n).2 (by omega)]
  exact hp.2.2.2

end A262403Certificate

theorem OMA.solution : OMA.R_OeisA262403_conjecture_1_R1.H1 :=
  A262403Certificate.positive

