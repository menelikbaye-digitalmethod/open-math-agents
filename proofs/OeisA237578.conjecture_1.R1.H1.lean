import OMAReductions.R_OeisA237578_conjecture_1_R1

/-!
A complete kernel certificate for 3 <= n <= 2000 in A237578, conjecture (i).

For every n, the independently generated witness is a positive k < n such that
pi(k*n) is prime. All required prime counts lie at endpoints at most 124608.
A single sieve certifies 1254 count queries, and a smaller sieve certifies the
primality of all 1998 witness values. Every computation uses decide +kernel.
The unbounded conjecture is not asserted here.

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
Changes here: one 124609-bit sieve window; arbitrary sorted prime-count
queries encoded in a 17-bit table; primality of the resulting counts from a
16384-bit sieve; and 1998 independently generated witnesses with k < n.
The sorted query/count scaffolding is adapted from this session's A238902
certificate. The input data are untrusted until the kernel verifies them.
-/

namespace A237578Certificate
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

/-! ## The sieving primes: the primes below `400` -/

/-- The prime bitmask of `[0, 400)`, sieved by `2, ..., 20`. -/
def smallSieve : ℕ := sieveW 0 400 (List.range' 2 19)

theorem testBit_smallSieve {i : ℕ} (hi : i < 400) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 19, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 400 → p ∈ List.range' 2 19 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 19, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 400) _ hall h2, zero_add]


/-- The primes below `400`. -/
def ds : List ℕ := (List.range 400).filter (fun p => smallSieve.testBit p)

theorem ds_eq : ds = (List.range 400).filter (fun p => smallSieve.testBit p) := rfl

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 400 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `400 ^ 2`. -/
def NMax : ℕ := 400 * 400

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


def packedPoints : ℕ := 0x3cd839f8dc256dcb0a44bf1b818c9ec5305f53ef3fb79fbbc61dde74e49370feb7405b89cc7c360f4ae24d69a6b3995730ab30d5232a7e950ffa75c53ad29a754c92a60252bc694b249e8a2f6d103e8735433ea18c506fa832340d4a0084ffba7fd53fae9f870f6227b0d3d1d9e8c4eff277cd3bc09ddfcec62757a39ec1cccce662729937799bbb0db9e6b5335989acbcd2566781338719c14cd346543324698d7cc62c625130f298360be805ec12f1697614bb025d612eaf973f0b7225b8d2d6d16b64b5765ab52c90163b0b18c58c52c4296200b04257612b2a956cca9d0542b2a1314fdca68e518f289614484a236511927bd13d8c9eae4f53278493b109d204e6726c0935dc9a8e4d3125f892fb096204a5324b492544925648cb24601204c8e1046f9237891b9c8d1446842300918008ada456b228291410891e448a22431114087da43e6210f9087882b2414f20a6905048276408d1fc28fdfc7e4a3f011f708fb787dae3ed11f658f9dc7ce23e6d1ef88f7847bb63dd71eb60f5a47ac23d5d1ead0f298787a3bd41de30ef1475c23ad91d428e944749a3a151ce20e5f4715238981c490e24470dc386c1c348ddd46ee2376f1bb48dd906eba37591bab8dd446e78372d1b910dba46c62362e1b148d8946aa635301a8c8d34469a034ce1a528d290693e33fa19fa8cde4666232f219670ca886542323519198c8c4645a31ec18ef8c5a862123108186c8c3106160309118450c2246042301c180c8c060602e301317d68bdc45d6e2eb5174c8ba4c5d1a2e8b17378b9b05cd22e6817318b9805cba2df616f88b6205b0a2d7f16bc8b5d85ae62ccb16628b310597a2c7716388b1ac586a2c32155c8aadc55622aa915398a9c454d22a6714f48a7a0531e296014a08a40451fe28f9146d8a34c519228c8140f89f044f7827bb13b489d844e6a2728138d89c504e22270d138609c1c4e0426fd137d89be04d9026c6136289a244cd8266b13068972c4b8625c212a509514498224be12348917c48b42458122a8913c47282329114e88a64453022931137889b84492224811228891044862241111f888f8447a222f110c888544424219410c88863c4316218910ac0855442a22143106b88344419e20cb106488304417e20bc10318818440582027101287edc3f561f820fbe87d443dba1ed90f6707b343d5a1eab0f5487aa03d4c1ea50f26879303c2a1df20ef6877b03bd61de90ef4077903b8a1dc10ede876ec3acc1d3e0e9e8741c3a0a1d020e7e87324398a1cc30e6087300397a1cb90e408720038fe1c7b0e3c8709838481c1d0de886f40379a1bcc0de486f1c373a1b990d7d06bd435aa1ad40d6906b4435921ac80d6286b0c35841ac10d5f06af435541a2d0d15868a034221a0f0d068682834121a010d00067fc339a19ca0ce48651c31be18de0c6b86350317218b50c56862b0315618a90c328618430bc18590c2605fa42fce17e40bf185bd82dea16e10b6f05b742d5c16ab0b4885a342d1216850b4105a042d00167d0b3e059ec2cee164e0b25859282c9016150b03058102c0616000aff857f42bf415b90ac10550c2a1415070a58052b4295214a509fc84fdc27ec13f509ea84f5027a213cd09e504f24278c13c509ab84d5426a8135209a884d2426901318098b04c5426241311096684b28259012c7096204b0c256a12af095704ab4255812a9095404a98254a12a3095084a7825321241091f048f42474123908f28478423ba11d908e884738239a11cc08e5847242390118108c0045f422f4117708ba045c822e21139089c044d4226811320897843e821f210f5085d042e4216e10b6085a842d02078102a081383f441fa00fcd07e503f241f8e0fc507e203f041ed60f6a07b483d341e960f49075b83ad81d6a0eb3074d83a641d300e97071d838e41c700e37070b838581c2a0e1307088383c1c1c0e0d0705837cc1be20df006f7837b41bd60dea06f48371c1b8a0dc306e0836fc1b460da206cf036641b2e0d9506ca0364c1b220d8f06aa835501aa60d5206a8833ec19f40cf906728331c198c0cc506620330c19820cbf065e832c8195e0cac06548329c194c0ca506520328c19420ca0064f831b418d60c6a0634831a018ce0c6506320318c185e0c2e0616830ac18520c2806138301c180a0c0406018300417fe0bfe05fe82f3c179c0bc205df82ef016ca0b6405b182d8816c20b5f05ab82d4c16040b01057f82bf415f80afb057c82bdc15ec0af5056082b00157e0aa9055402a9c154a0aa3055102a8414fe0a7e053e8298414c00a5f052f0297414b60a5a052c828e414700a37051a828d0146609f704e382714138809c304e082700137e09be04de826ec137209b804db826d4136609b204d8826bc129e092a04708238011be08bd045e022ec117208b7045b022d4116608b20458822bc107e083e041e820ec10720838041b820d410460815040a0204c1024081103f681e2c0f14078903c401e1c0f0c078503c201e0c0f04078103c001dfc0efc077d03be01dec0ef4074503a201d0c0e84074103a001cfc0e7c073d039e01cec0e740739039c01c9c0e4c0725039201c8c0e440721039001bf40df806d3036901b440da006cf036701b140d8806c3036101b040d8006bf035f01af40d78069d034e01a6c0d340699034c01a5c0d2c0695034a01a4c0d240691034801a3c0d1c068d034601a2c0d140689034401a1c0d0c065b032d019640cb00657032b019040c80063f031f017ec0bf405f902fc017dc0bec05f502fa0179c0bcc05e502f20178c0bc405e102f00177c0bbc05dd02ee017240b9005c702e3017140b8805c302e1017040b8005ab02d5016a40b50059f02cf016740b38059b02cd0163c0b1c058d02c60162c0b14058902c40161c0b0c058502c20160c0b040515028a0144c0a2404c7026301314098804c30261012f4097804bb025d012e4097004b7025b012d4096804b30259012740938049b024d0126409300497024b012540928048b024501224091004870243012140908048302410110c088404410220010b40858042b0215010a408500409020400f9407c803e301f100f8407c003cb01e500f24079003a101d000e7c073c039d01ce00e6c0734039901cc00dc406e0036f01b700d7c06bc035d01ae00ca406500327019300c9406480323019100c840640031f018f00c4c06240311018800c3c061c030d018600c2c06140309018400c1c060c02e7017300b9405c802cf016700b34059802cb016500b24059002c70163009ac04d40259012c0094404a0024f01270093404980239011c008dc046c0235011a008b40458022b0115008a4045002270113008940448020901040081c040c020501020080c040402010100007fc03fc01cf00e7006c40360019900cc0065c032c019500ca0064c0324017500ba005cc02e4017100b80059c02cc016500b20058c02c4015100a80053c029c014d00a600494024801230091004840240011f008f0047402380119008c0045c022c00fb007d003e401f000f7007b003d401e800f300790037c01bc00dd006e0036c01b400d9006c0035c01ac00d5006a00304018000b5005a0028c014400a100500027c013c0083004100204010000710038001bc00dc0059002c0015c00ac0055002a0011c008c00450022000f40078002b00150009400480023001100084004000130009000340018000700030001400080000

def f (i : ℕ) : ℕ := (packedPoints >>> (17 * i)) % 131072

theorem hc0 : Nat.count Nat.Prime (f 0) = 0 := by decide +kernel

theorem base0 : Good f 0 [0] := by
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  simpa using hc0

set_option maxRecDepth 20000 in
def L0 : List ℕ := [2,2,3,3,5,5,7,7,11,11,11,11,11,11,13,13,17,17,19,19,19,19,23,23,23,23,23,23,29,29,29,29,31,31,31,31,37,37,37,37,37,37,41,41,43,43,47,47,47,47,47,47,47,47,47,47,47,47,53,53,53,53,53,53,53,53,53,53,59,59,59,59,61,61,61,61,61,61,61,61,61,61,67,67,67,67,67,67,71,71,71,71,71,71,73,73,73,73,73,73,79,79,79,79,79,79,79,79,83,83,89,89,97,97,97,97,97,97,97,97,97,97,97,97,101,101,101,101,101,101,101,101,101,101,103,103,103,103,103,103,107,107,107,107,107,107,109,109,113,113,127,127,127,127,127,127,127,127,127,127,131,131,131,131,137,137,137,137,137,137,137,137,137,137,137,137,137,137,139,139,139,139,139,139,139,139,139,139,139,139,149,149,149,149,151,151,151,151,157,157,157,157,157,157,157,157,157,157,163,163,163,163,167,167,167,167,167,167,173,173,179,179,179,179,179,179,181,181,181,181,191,191,191,191,191,191,191,191,191,191,193,193,193,193,193,193,193,193,193,193,197,197,197,197,197,197,197,197,197,197,197,197,199,199,199,199,199,199,211,211,211,211,223,223,223,223,223,223,223,223,223,223,223,223,223,223,227,227,227,227,227,227,229,229,229,229,233,233,233,233,233,233,233,233,233,233,239,239,239,239,239,239,239,239,239,239,239,239,241,241,241,241,241,241,241,241,251,251,251,251,257,257,257,257,257,257,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,269,269,269,269,269,269,269,269,269,269,271,271,271,271,271,271,277,277,281,281,281,281,281,281,281,281,283,283,283,283,283,283,283,283,283,283,283,283,283,283,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,307,311,311,311,311,311,313,317,317,317,317,317,317,317,317,331,331,331,331,331,331,331,331,331,331,331,337,337,337,347,353,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,373,379,379,379,379,379,379,383,383,383,383,383,383,383,383,389,389,389,397,397,397,397,397,397,397,401,401,401,409,409,409,409,409,409,409,409,409,409,419,419,421,421,421,421,421,421,431,431,431,433,433,439,439,439,439,439,439,439,439,443,443,443,443,443,443,443,449,449,449,449,449,449,449,449,449,457,457,457,457,457,457,457,457,457,457,457,457,461,461,461,461,461,461,461,461,463,467,467,467,479,479,479,479,479,487,487,487,487,487,487,487,487,487,487,491,491,491,491,491,499,499,499,499,499,499,499,499,503,503,503,503,503,503,503,503,503,509,509,509,509,521,521,521,521,523,523,523,523,541,541,541,547,547,547,557,557,557,557,557,557,557,557,557,569,569,571,587,587,587,587,587,587,593,593,593,599,599,599,599,599,599,607,607,607,607,607,607,607,607,617,617,617,617,617,617,617,619,619,619,619,631,631,631,631,631,641,641,641,641,641,641,641,641,641,641,641,641,643,647,647,647,647,647,647,653,653,653,653,653,659,659,661,661,661,661,661,677,677,677,677,677,677,677,677,683,683,683,683,701,701,701,701,709,709,719,727,733,739,739,739,739,739,739,739,743,751,751,751,751,757,757,757,757,757,757,757,757,757,757,757,761,761,769,769,769,773,773,797,797,797,797,809,811,811,811,811,821,821,821,821,823,823,827,827,829,829,839,853,853,853,857,857,857,859,859,859,859,859,863,863,863,877,881,881,881,881,881,881,881,881,883,883,883,883,887,887,907,907,911,911,911,911,911,911,919,919,919,929,929,929,929,929,937,937,937,937,937,937,937,941,941,941,941,947,947,953,967,967,967,967,971,971,971,971,971,971,971,977,983,983,991,991,991,991,991,991,997,997,997,997,1009,1013,1013,1019,1021,1031,1031,1033,1039,1039,1049,1049,1049,1051,1051,1051,1051,1051,1061,1063,1063,1063,1069,1069,1069,1069,1069,1087,1087,1087,1091,1093,1093,1093,1093,1093,1093,1093,1093,1093,1097,1097,1103,1103,1103,1103,1117,1129,1151,1151,1151,1151,1151,1153,1163,1163,1181,1181,1193,1193,1193,1201,1213,1213,1217,1223,1223,1223,1229,1229,1229,1229,1229,1229,1229,1229,1229,1231,1231,1231,1237,1237,1249,1249,1249,1259,1277,1277,1277,1279,1283,1283,1283,1289,1291,1297,1307,1307,1319,1319,1321,1321,1327,1327,1327,1327,1367,1367,1373,1373,1373,1381,1381,1381,1381,1399,1399,1399,1399,1399,1399,1409,1409,1423,1423,1423,1423,1423,1423,1423,1427,1427,1427,1429,1433,1433,1453,1459,1471,1471,1471,1471,1471,1471,1483,1483,1483,1487,1489,1493,1499,1499,1511,1523,1523,1531,1531,1531,1531,1543,1543,1549,1553,1559,1567,1579,1579,1597,1597,1597,1601,1601,1601,1607,1609,1613,1637,1637,1637,1637,1657,1663,1663,1663,1667,1667,1667,1667,1669,1669,1669,1669,1669,1693,1693,1693,1697,1697,1697,1699,1721,1733,1741,1747,1747,1753,1759,1759,1787,1787,1789,1801,1811,1831,1831,1831,1831,1831,1847,1847,1847,1847,1861,1861,1861,1871,1871,1871,1873,1873,1877,1879,1889,1889,1913,1931,1933,1933,1933,1933,1951,1951,1997,1999,2011,2017,2017,2017,2029,2029,2039,2039,2053,2053,2069,2069,2081,2081,2081,2083,2113,2129,2129,2137,2141,2143,2161,2179,2203,2203,2237,2239,2243,2243,2269,2273,2281,2287,2293,2293,2293,2297,2339,2339,2339,2341,2347,2393,2411,2417,2417,2437,2459,2477,2503,2521,2531,2531,2539,2539,2543,2549,2591,2591,2593,2593,2609,2609,2647,2659,2659,2663,2663,2683,2699,2707,2741,2767,2777,2797,2803,2833,2851,2887,2897,2897,2909,2953,2999,2999,3001,3067,3089,3089,3187,3203,3203,3217,3251,3271,3301,3301,3307,3313,3373,3373,3389,3389,3461,3499,3511,3511,3517,3557,3593,3607,3671,3677,3697,3719,3803,4001,4021,4049,4099,4127,4159,4231,4231,4337,4493,4517,4603,4639,4759,4787,4871,5099,5233,5717,5737,5861,5923,6163,6217,6269,6269,6427,7013,7127,7177,7333,9151,9547,10141,11701]

def table : List ℕ := 0 :: L0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
theorem good_table : Good f 0 table := by
  have ck : chk f (sieveW 0 124609 ds) 0 124609 0 0 L0 = true := by decide +kernel
  have g : Good f 1 L0 :=
    chk_sound f _ 0 124609 (testBit_sieveW_ds (by norm_num [NMax])) L0 0 0 ck hc0
  exact Good.append base0 g rfl

set_option maxRecDepth 20000 in
theorem table_length : table.length = 1254 := by decide +kernel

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

def packedCounts : ℕ := 0xb6d679d952e3bf7295c096f5db65646d87d61f5849604d7235b9566959554714fad3074acd297487d1fb469518d43c5087421d03f407d0033f44fb53e84edb3a1ce713974e57385ce093794dbd36dcdb736acd8534f4d3d34b4d2d33c4ceb3394ce5331ccb33244c83320cc733044c112fecbb92edcbb72e24b5d2d44b512d1cb232c44af32bb4ad92b3cab52a4ca8b29eca67299ca63298ca5728c4a312884a21287ca1f27d49ef27ac9eb278c9e327649c726b499b261497125c496b256492b2494923248c92323e48f523d48f523bc8e923848dd230c8c322fc8bd226c89b220c871217c85d21648512144841208c8212084821205481520148051fdc7f71fb47ed1f847e11f847db1f3c7cd1e7c79f1e3478d1e3478d1e2c7791d847611d5c7551d447511d3c74f1d3c7451d147451cdc7371cdc7371c9c7271c9c7271c9c7131c246fd1bec6fb1b7c6df1b646d31b4c6cd1b146b91a8c6a11a846a11a7469d1a746851a146851a146851a0c6831a0c68319fc67f19fc679199466519946651934649191c641190464118f463d18f462b18ac61f185c6111834607181c5fb17ec5fb17ec5f317cc5e7176c5db17545d1173c5cb172c5cb16fc5bf16fc5bf16fc5bf16cc5ad16645991654593164c593163c58f163c58f163c58f163c581160457715dc57715dc57715dc5651594565159455d157455d155c55714bc52f14bc52f14a4529149c527146c51b144450b1424503140c50313fc4fd13f44fd13ac4e113844e113544d5133c4cf133c4cd13344cd13344cd13344cd13344cd131c4c7131c4c112f44bd12c44a912a44a9127449d122c48b120447f11fc47f11fc47f11a445d113c44f113c44f11244491114445111444511144451114445111444310fc43f10fc42d10b442d10b442d109c427109c425106c41b106c41b106c4191064419103c40f1024407101c3fd0fec3f50fd43f10f943e50f943e50f7c3df0f7c3df0f7c3df0f5c3d70f443cb0f2c3cb0f2c3cb0f2c3cb0f1c3c70f1c3c70ee43b30ecc3ad0eb43ad0eb43a90ea43a90ea43a90ea43a90e843a10e843a10e843970e5c3970e3c38f0e3c38f0e3c38f0e2c38b0ddc3770dcc3730dcc3730dc43710dc43710dc43710dc43710db435f0d7c35f0d6c35b0d6c35b0d6c3590d643590d543550d543470cf433d0cec33b0cdc3370cd43350cd43350cac32b0cac32b0ca431d0c7431d0c743050c143010c043010be42f90bd42f50bd42f50bd42f50bd42f50bd42f50bd42ef0bbc2ef0bbc2e70b8c2e30b8c2e30b8c2e30b8c2dd0b5c2cf0b142c50af42bd0af42bd0aac2ab0aac2ab0a942a50a942a50a942a50a942a50a542950a542950a542930a4c28d0a3428d0a3428d0a1c2870a1c2870a1c2870a0c2810a042810a042810a042810a042810a042810a0427709dc27709dc27709ac26b09ac26b09a426909a426909a426909a425f097c25f097c25f097c25f097c257095c257095c257095c2510944251092c24b092c24b092c24b08ec23908e422d08b422d08b422d08b422d08b422d088c223088c21d087421d082c20b082c20b0824209082420907f41fd07f41fd07dc1f707dc1f707dc1f707dc1f707dc1f307cc1f307cc1f307cc1f307cc1eb07ac1eb07ac1eb079c1e7079c1e7079c1e7079c1e7079c1e7077c1df077c1df077c1d3074c1d3073c1cd07341cd07341cd07341cd07341c907241c907241c907241c907241c907241c907241c107041c107041c107041c107041c106ec1bb06ec1bb06ec1bb06ec1b706dc1b706dc1b706dc1b706dc1b106c41af06bc1af06941a506941a506941a5068c1a3066419906641990664199066419906641990644191064418d063418d063418d063418d0614185061417f05fc17f05fc17f05fc17f05fc17b05ec17b05ec17b05ec17505bc16f05bc16f05bc16f05bc16f05bc16f05bc16f05bc16f05bc16f05bc16f058415b0544151054414b052c14b052c14b052c14b052c14b052c14b04f413d04f413d04f413d04f413d04e413704dc13704dc13704cc12504941250494125049412504941250494125049412504941250494125049411b046c11b046c11b046c11b046c11b046c11b046c11b046c1190464119046411904641190464115045410f043c10f043c10f043c10d043410d043410d043410d043410d0434107041c107041c107041c107041c107041c107041c107041c107041c107041c107041c107041c107041c1010404101040410104040fb03ec0fb03ec0f103c40f103c40f103c40f103c40ef03bc0ef03bc0ef03bc0ef03bc0ef03bc0ef03bc0e903a40e903a40e903a40e903a40e903a40e503940e503940e3038c0e3038c0e3038c0df037c0df037c0df037c0df037c0df037c0df037c0df037c0d3034c0d3034c0c7031c0c7031c0c7031c0c503140c503140c503140c503140c503140c503140c103040c103040c103040c103040c103040bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0b502d40b502d40b302cc0b302cc0b302cc0ad02b40a7029c0a7029c0a7029c0a3028c0a3028c09d027409d027409d027409d027409d0274097025c097025c0950254095025408b022c08b022c08b022c08b022c08b022c08b022c0890224089022408902240890224089022408902240890224083020c083020c07f01fc07f01fc07f01fc07f01fc07f01fc07101c406d01b406b01ac06b01ac06b01ac067019c067019c067019c065019406501940650194065019406501940610184061018406101840610184061018406101840590164053014c04f013c04f013c04f013c04f013c049012404901240490124047011c047011c047011c043010c043010c043010c03d00f403d00f403d00f403d00f403d00f403b00ec03b00ec03500d403500d403500d403500d403500d402f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02b00ac02900a402500940250094025009401f007c01f007c01d007401d0074017005c017005c017005c013004c013004c011004400d003400b002c00b002c00b002c007001c0050014003000c0020008000

def countValue (i : ℕ) : ℕ := (packedCounts >>> (14 * i)) % 16384

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem table_packed : table = unpack 14 1254 packedCounts := by decide +kernel

theorem count_lookup (i : ℕ) (hi : i < 1254) :
    Nat.count Nat.Prime (f i) = countValue i := by
  have h := good_table i (by rw [table_length]; exact hi)
  rw [zero_add, table_packed, unpack_getD 14 1254 packedCounts i hi] at h
  exact h

def primeMask : ℕ := sieveW 0 16384 ds

theorem primeMask_spec (i : ℕ) (hi : i < 16384) :
    primeMask.testBit i = true ↔ i.Prime := by
  simpa only [primeMask, zero_add] using
    testBit_sieveW_ds (lo := 0) (S := 16384) (by norm_num [NMax]) i hi

def packedWitnesses : ℕ := 0x3a5000503a3000503a2000503a1000503a00005039e0005049c000d03e100060490000c0456000904e3003204c2001203df000603de000603dd0006039c0005046b000a046a000a0437000803db000603d9000603d7000603d5000604ab000f0468000a0359000403580004026d0002026b00020356000404e4003604b5001004de00240399000504aa000f043200080431000803550004035300040350000403d3000602f20003026a0002026900020268000204b20010047a000b048c000c02f0000302ef000304090007044f00090397000504e5004004c60014040800070467000a044e000903d1000603d0000603cf0006034f00040479000b04e200310498000d02ed000302ec000303940005044d00090404000701a2000101a1000101a00001019f0001019e0001019d0001019c0001019b0001019a000101990001019800010197000101960001019500010194000101930001019200010191000104af001003cc000603cb000603930005039200050496000d04e10027034500040344000402e0000302df000302dd000303ff000704b600110478000b03c8000603c7000603c6000604d4001b04a6000f04c3001404ad001004d200190477000b0476000b04dd002203c5000604cb001602dc00030267000202650002026400020481000c02db000302d9000302d8000302d6000302d5000304a5000f0461000a03fd0007033f000404bd00120263000202620002026000020426000804bc0012038f000503fc0007038e0005038d000501900001018f0001018e0001018d0001018c0001018b0001018a0001018900010188000101870001018600010185000101840001018300010470000b045e000a04bb001204a90010033a00040339000403370004033500040334000404dc002203f8000702d3000304c10013046e000b04ca0016048e000d018200010181000101800001017f0001017e0001017d0001017c0001017b0001032f0004025f0002025e0002025c000204b80012049a000e045b000a045a000a02d200030421000804bf001303bf0006041e000803bc000604be001303f2000704420009041b000804b00011025b00020259000202580002025700020256000202540002025300020441000902d1000302d0000303f000070440000904cc00180497000e048b000d017a000101790001043b00090252000202510002024f0002024e0002024d0002024b000203290004032700040454000a03ec000703eb00070419000803b9000603870005038500050384000504ac001104d60020032500040324000402cf000302ce0003024a00020249000202480002024700020246000203e40007040e000804df002903800005037d0005037a000504c900170486000d0378000503b5000603b4000604330009017800010177000101760001017500010174000101730001024200020241000202400002023e0002023d0002023c0002040d0008040b0008017200010171000101700001016f0001016e0001016d0001016c0001016b0001016a0001016900010493000e04d8002204c30016037400050372000503210004031e000404a30010031d0004031b000403180004031600040492000e04d5002103e00007036f0005023b0002023900020237000202c9000303dc000704ce001a042a00090407000803db000703d8000703ae000603ac00060460000b045f000b016800010167000101660001016500010164000101630001016200010161000101600001015f0001015e0001015d0001015c0001015b0001015a000101590001015800010157000101560001015500010154000101530001015200010151000103110004030f0004030d000403a20006030c0004039f000603cd000702360002023400020489000e03630005047b000d04a0001004c40017039b0006045d000b04240009030900040233000202bd000302bb0003036100050360000502b90003039a00060423000904d0001c0458000b04ba00140398000603cc000703ca000703c900070232000202300002022e0002022d0002022c0002022b000202b8000302b6000302b5000301500001014f0001014e0001014d0001014c0001014b00010227000202260002022400020222000202210002021f000204a20011035c0005035b00050395000604ae0013041f0009043c000a04d7002403f60008041d000902b3000302b2000302b0000302af0003014a000101490001014800010147000102ad00030450000b02ac000302a9000302a8000302a60003021e0002021d0002021b00020219000202180002021600020436000a0434000a03010004030000040359000502ff000402fc0004035700050417000904b4001404130009049800100432000a04110009035400050351000503910006047e000e0463000c0473000d0462000c03ef000803c2000702fb000402fa000402150002021300020212000202110002020f000203ec000803ea000803be0007034e0005038b0006038a00060488000f046d000d04cd001c049d001104a8001304d1001e042d000a040c0009034d0005020e0002020d0002020b0002020a00020209000202070002034c0005034b00050347000501460001014500010144000101430001014200010141000101400001013f0001034200050487000f02970003029600030293000302910003049400100485000f045c000c03b8000704e0003002060002013e0001013d0001013c0001013b0001013a0001013900010138000101370001013600010135000101340001013300010427000a03400005049100100466000d03b30007028f0003028e0003028d0003028c0003028b00030289000304db002a033e0005033c0005033b00050475000e04b700160455000c013200010131000101300001012f0001012e0001012d0001012c0001012b0001012a00010129000103d3000802870003028600030284000302830003048d001002f0000402ee0004037f0006037b000604d30022033200050201000201ff000201fd000201fc00020376000603ad000704c7001b01fb00020128000101270001012600010125000104a4001303fb000902eb000402ea000402e9000402e8000402e6000402e400040124000101230001012200010121000101200001011f0001037300060371000603a7000703a6000703a40007027f0003027d0003027a0003032b000503280005011e0001011d0001011c0001011b0001011a000101190001011800010117000101160001011500010114000101130001011200010111000101f8000201f7000201f6000201f4000201f3000201f2000201f00002036b0006036a000603680006048000100365000604b1001604cf00200449000c0447000c0446000c042b000b02d400040459000d049e001303ee0009040a000a027900030474000f04bb001803960007032300050322000502780003027700030444000c01ef000201ed000204da002d031f000504a30014031c0005031a00050317000503e7000903c3000803c100080315000501ec000201ea000201e9000201e8000201e600020452000d03be000803bd000803e300090443000c0471000f035e00060406000a035d00060451000d02750003027400030273000302710003026f0003026e000301e5000201e3000203bb00080314000503120005046c000f044c000d035a00060499001303100005030e00050439000c030b0005038e0007038c000701e2000201e0000201de000201dd000201db000202ce000402cd000402cc00040307000503d6000904c8001e0420000b03580006026c000303560006041c000b03b6000803b400080432000c0430000c01da000201d8000201d7000201d500020268000304d9002f044b000d0389000701100001010f0001010e0001010d000103f9000a03d200090306000503ce0009048a001204a700160418000b0416000b0414000b049b00140448000d03f7000a0410000b040f000b04a100150465000f0457000e04c5001e02cb000402c800040348000601d4000203cc00090304000503ae0008030200050345000602c7000402c5000402c4000402c2000402c0000403c7000902fe00050453000e03ab000803aa000803820007048f001303c400090429000c0266000302640003037e00070379000701d3000201d2000201d0000201cf000201cd000201cb000201ca000201c9000201c7000201c6000201c5000201c3000201c20002033d000602be000402bb00040468001002ba0004039a000803e9000a03e5000a043a000d0405000b033a000603380006033500060402000b02f6000502f40005010c0001010b0001010a00010109000101080001010700010333000603300006025f0003025d00030106000101050001010400010103000101020001010100010100000100ff000100fe000100fd000100fc000100fb000102570003025500030253000302ad00040484001302aa000402a8000402a5000402a3000401c100020252000302500003024e0003024c0003032900060326000603620007041a000c03b900090415000c00fa000100f9000100f8000100f7000100f6000100f5000100f4000100f3000100f2000100f100010451000f04b9001c02a00004029e0004029c0004038f000803cf000a0244000300f0000100ef000100ee000100ed000100ec000100eb000100ea000100e9000100e8000100e7000102e6000502e3000502e10005043d000e0425000d049f001703cb000a029b0004029a0004029900040298000402de0005029700040295000402920004023a000301bf000201bd0002047c001303ed000b0422000d0435000e03ac0009047200120358000702da000502d7000502d50005046f00120403000c0430000e0352000702900004028e000401bc000201ba000201b9000201b8000201b6000201b5000201b3000201b2000203a20009030a0006034f00070235000304890015047f001403e2000b039d00090288000402860004023300030469001203fe000c03810008037c0008034c0007034900070346000703c0000a0377000800e6000100e5000100e4000100e3000102810004028000040443000f022a00030229000302280003022700030225000302220003022000030428000e034100070373000803700008043c000f03f8000c027e0004027b000400e2000100e1000100e0000100df000100de000100dd00010424000e03050006021e0003021c0003021900030217000303b7000a01b1000201af000201ae000201ad000201ab000201aa00020367000803660008042f000f03f1000c0390000903b1000a04b3001e0331000701a9000202fa000602140003021200030210000303620008042e000f01a8000201a6000200dc000100db000104830016032d0007032c000703af000a020e0003020c0003020a00030208000302ca0005042c000f02f6000602f3000604c00022032a00070327000702c6000501a3000202c3000502760004027400040272000402700004026e000402050003043f0010043c0010040e000e0204000302030003020200030388000903a2000a03a0000a03fa000d00da000100d9000100d8000100d7000100d6000100d5000102bf000502bc000503f5000d02b90005026b0004048200170386000903f4000d03f3000d0320000703d3000c026a00040268000402b7000502b4000503150007037b000903f2000d0201000301fe000300d4000100d3000100d2000100d1000101fa000301a2000201a00002019e0002019c0002019a00020198000201960002019400020192000202aa000502a7000502a4000502a2000502a1000502df000603b2000b03b0000b036e000903e6000d036c0009047d00170412000f0308000702dc0006026500040438001101f9000301f7000301f5000301f3000301f1000302620004029d0005038f000a0364000901900002018e000200d0000100cf000100ce000100cd000100cc000100cb000100ca000100c9000100c8000100c7000103f8000e01ee0003029b00050182000201800002017e0002017c000202940005025e000401eb000301e9000301e700030464001503d4000d030100070442001202fd00070259000402570004025400040401000f02d000060290000501e40003017a0002028a000502510004024e0004024b00040327000803ec000e0400000f0387000a01e1000301de000301dc000302ce00060249000400c6000100c5000100c4000100c30001035600090378000a02f5000701780002017600020174000201d5000302400004023d000403fb000f0172000201700002016e0002016c000200c2000100c1000100c0000100bf0001031e0008031d0008027e0005027a000503e0000e023b000402370004034a000901d4000303db000e03ae000c043e00130168000201660002016400020162000201600002015e0002015c0002015a00020158000201560002015400020152000201d3000301d1000301cf000301cc000301ca000301c8000301c6000301c4000301c200030233000402bb000602e7000702e2000703e8000f04ba002803cc000e0338000902300004022d0004022b000402b6000601500002014e0002014c0002022700040224000400be000100bd000100bc000100bb000100ba000100b9000100b8000100b7000100b6000100b5000100b4000100b3000102a80006021e000401c100030218000403d9000f0301000803260009026c0005041700120413001200b2000100b1000100b0000100af000100ae000100ad000100ac000100ab000100aa000100a9000100a8000100a7000100a6000100a5000103a9000d03a8000d034d000a020d0004020a000402070004034b000a0146000201440002014200020140000203190009029700060293000603c6000f01be000302ce0007013e0002013c0002013a000201380002013600020134000204270014035f000b02610005028e000601bb000301b9000301b7000300a4000100a3000100a2000100a10001012e0002012c0002012a000203d30010028600060283000602f00008037f000c02ca00070201000401fd00040376000c04450017012800020126000202c1000702eb0008025a0005025700050124000200a00001009f0001009e0001009d0001009c0001009b0001009a00010099000100980001009700010118000201160002011400020112000201f8000401b0000301ae000301ac000301aa000303da0011024500050243000502420005023f000501a9000302f900090343000b02f700090322000a01a7000301a4000302b2000702ae0007031a000a02ad000702ab000701ec000401e9000401e6000403be00100383000d044a001901a30003033c000b0274000602710006026e000601e300040314000a0336000b035a000c029f000703a2000f038e000e01e2000401de000401db000402cd000802330005049500250358000c0356000c036d000d032e000b01da000401d70004022b00050296000701100002010e00020227000502230005021f000502ed00090414001601a10003019e0003019b000301980003019500030192000303cc0012021e0005021a00050216000502c2000803c7001203ba001103aa00100285000702dc00090264000602d9000901d2000401cf000401cb000401c9000401c6000401900003018d0003009600010095000101840003020c0005020900050335000c02f6000a010c0002010a000201080002017c0003025f00060106000201040002010200020100000200fe000200fc0002009400010093000102d0000902a80008017a000302520006024e00060329000c009200010091000100900001008f0001008e0001008d000100f200020380000f02a00008020000050178000300f0000200ee000200ec000200ea000200e80002016e0003016b000302fd000b0374000f029a0008029800080297000802920008008c0001008b0001008a000100890001008800010087000101620003015f0003015c000301590003015600030153000300860001008500010084000100830001008200010081000100800001007f0001007e0001007d000103c0001400e6000200e400020281000801500003014d000302270006022200060267000701e40005043c001e027e000800e2000200e0000200de000201e1000501dd000502190006031e000d01af000401ad000401aa000402e8000b01d9000501d500050331000e007c0001007b0001007a00010079000100780001007700010076000100750001007400010073000100720001007100010140000301a300040276000802720008026e0008013d0003013a0003013700030134000301ce000500da000200d8000200d6000202bf000a0369001101310003012e0003012b0003038e00130268000802b4000a023800070201000600d4000200d200020127000301a00004019c000401980004012300030120000302a4000a02a1000a027a0009011e0003011b000301180003011500030112000301c0000501f3000602310007022c00070190000400d0000200ce000200700001006f000100c8000203750013029b000a01800004017c0004025e000801bd00050217000702f1000d02fd000e0257000802730009026e0009017a000401b8000501b4000502b6000b02e5000d01de000602ce000c00c6000200c400020356001202b1000b0176000401d50006023d0008010f0003006e0001006d000100c0000202020007027e000a03e0001c0237000801d40006029c000b016800040164000401600004015c0004015800040154000401d3000601cf000601ca000601c6000601a5000502bb000c02e2000e043a002703380012006c0001006b0001006a0001006900010068000100670001006600010065000100b6000200b4000202a8000c01c10006024e00090282000b0313001100b2000200b0000200ae000200ac000200aa000200a8000200a6000200ec000300e90003019800050193000501440004014000040297000c01df000702ce000e013c000401380004013400040303001101d600070064000100630001006200010061000100600001005f000101820005017d000501fd000800e5000301260004022a00090227000900a00002005e0001005d0001005c0001005b0001005a00010059000101f8000801ae000601aa0006017700050242000a01a9000601700005016b000500dc000302ae000e020e000901ec000801e600080287000d01660005016100050058000100570001005600010055000100540001005300010233000a027c000d02f8001301da0008022b000a011000040201000900d3000301fa0009019e0006014a00050192000601b500070216000a0240000b03aa002002dc001201f9000901cf000801c90008019000060096000200cc000300c9000301460005010a0004017c0006010600040102000400fe00040094000202d00012017a0006022f000b0092000200900002008e000200c50003005200010051000100500001004f0001004e0001004d0001004c0001004b0001004a0001004900010088000201620006004800010047000100460001004500010082000200800002007e00020202000b00e40004015000060227000c00bd000300ba000300b7000300b40003018b00070184000701ad000800b2000300af0003007c0002007a0002007800020076000200740002007200020140000602760010026e0010013a00060044000100430001004200010041000100400001003f0001003e0001003d0001003c0001003b0001015c0007009f0003009c00030099000300fa000500f5000501ae0009022c000e00d000040070000200c80004029b0014017c000801bd000a01c7000b0257001001fd000d01b8000a003a000100390001003800010037000100360001003500010034000100330001003200010031000100300001002f0001015c00080154000801cf000c012700070096000301210007006c0002006a000200680002006600020094000300d90005024e001200910003008e000300ac000400a8000400ec0006002e0001002d0001021f0011008b000300880003015f0009006400020062000200600002007f000301fd001001260008002c0001002b0001005c0002005a000200c60005019d000b01080007007b00030078000300750003007200030166000a00580002005600020054000200e90007012e0009022b0014002a0001002900010028000100270001002600010025000100ac000500a70005007000030146000a00de00070102000800940004017a000c00920004008e00040052000200500002004e0002004c0002004a000200880004004800020046000200820004007e0004006c0003006900030066000300b4000600cc000700b200060024000100230001002200010021000101fa0017004400020042000200400002003e0002003c000200940005005d0003005a000301ae001200d0000800bb000700b400070089000500200001001f0001001e0001001d000100340002003200020030000200e9000b007c000500770005006c0004006800040094000600e5000b008e000600510003002e0002004b0003008800060047000300600004016f0013002c0002005c0004001c0001001b0001001a000100190001001800010017000100400003002a0002002800020026000200ac000a0070000600de000e00940008003a000300370003003400030031000300160001001500010014000100130001007000070024000200220002008b000900420004003e0004001200010011000100500005004b000500200002001e0002002a000300270003007c000a005d000700440005003f0005002e00040079000b00600008002c0004001c0002001a000200100001000f00010028000400a3001300b40015001f0003000e0001000d0001000c0001000b0001000a00010009000100120002001b000300180003002a0006002400050044000a002e000800150003001c000400100002001200030041000d0008000100070001000a000200120004001000030024000a00060001000500010012000600080002000a0004000d000500040001000300010002000100010001

def witnessField (n j : ℕ) : ℕ :=
  (packedWitnesses >>> (32 * (n - 3) + 16 * j)) % 65536

def kVal (n : ℕ) : ℕ := witnessField n 0
def iVal (n : ℕ) : ℕ := witnessField n 1

def checkWitness (n : ℕ) : Bool :=
  decide (0 < kVal n ∧ kVal n < n ∧ iVal n < 1254 ∧
    f (iVal n) = kVal n * n + 1 ∧ countValue (iVal n) < 16384) &&
    primeMask.testBit (countValue (iVal n))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
theorem witness_checked (n : ℕ) (hn : 2 < n) (hN : n ≤ 2000) : checkWitness n = true := by
  have checked00 : (List.range' 3 50).all checkWitness = true := by decide +kernel
  have checked01 : (List.range' 53 50).all checkWitness = true := by decide +kernel
  have checked02 : (List.range' 103 50).all checkWitness = true := by decide +kernel
  have checked03 : (List.range' 153 50).all checkWitness = true := by decide +kernel
  have checked04 : (List.range' 203 50).all checkWitness = true := by decide +kernel
  have checked05 : (List.range' 253 50).all checkWitness = true := by decide +kernel
  have checked06 : (List.range' 303 50).all checkWitness = true := by decide +kernel
  have checked07 : (List.range' 353 50).all checkWitness = true := by decide +kernel
  have checked08 : (List.range' 403 50).all checkWitness = true := by decide +kernel
  have checked09 : (List.range' 453 50).all checkWitness = true := by decide +kernel
  have checked10 : (List.range' 503 50).all checkWitness = true := by decide +kernel
  have checked11 : (List.range' 553 50).all checkWitness = true := by decide +kernel
  have checked12 : (List.range' 603 50).all checkWitness = true := by decide +kernel
  have checked13 : (List.range' 653 50).all checkWitness = true := by decide +kernel
  have checked14 : (List.range' 703 50).all checkWitness = true := by decide +kernel
  have checked15 : (List.range' 753 50).all checkWitness = true := by decide +kernel
  have checked16 : (List.range' 803 50).all checkWitness = true := by decide +kernel
  have checked17 : (List.range' 853 50).all checkWitness = true := by decide +kernel
  have checked18 : (List.range' 903 50).all checkWitness = true := by decide +kernel
  have checked19 : (List.range' 953 50).all checkWitness = true := by decide +kernel
  have checked20 : (List.range' 1003 50).all checkWitness = true := by decide +kernel
  have checked21 : (List.range' 1053 50).all checkWitness = true := by decide +kernel
  have checked22 : (List.range' 1103 50).all checkWitness = true := by decide +kernel
  have checked23 : (List.range' 1153 50).all checkWitness = true := by decide +kernel
  have checked24 : (List.range' 1203 50).all checkWitness = true := by decide +kernel
  have checked25 : (List.range' 1253 50).all checkWitness = true := by decide +kernel
  have checked26 : (List.range' 1303 50).all checkWitness = true := by decide +kernel
  have checked27 : (List.range' 1353 50).all checkWitness = true := by decide +kernel
  have checked28 : (List.range' 1403 50).all checkWitness = true := by decide +kernel
  have checked29 : (List.range' 1453 50).all checkWitness = true := by decide +kernel
  have checked30 : (List.range' 1503 50).all checkWitness = true := by decide +kernel
  have checked31 : (List.range' 1553 50).all checkWitness = true := by decide +kernel
  have checked32 : (List.range' 1603 50).all checkWitness = true := by decide +kernel
  have checked33 : (List.range' 1653 50).all checkWitness = true := by decide +kernel
  have checked34 : (List.range' 1703 50).all checkWitness = true := by decide +kernel
  have checked35 : (List.range' 1753 50).all checkWitness = true := by decide +kernel
  have checked36 : (List.range' 1803 50).all checkWitness = true := by decide +kernel
  have checked37 : (List.range' 1853 50).all checkWitness = true := by decide +kernel
  have checked38 : (List.range' 1903 50).all checkWitness = true := by decide +kernel
  have checked39 : (List.range' 1953 48).all checkWitness = true := by decide +kernel
  by_cases h00 : n < 53
  · exact List.all_eq_true.mp checked00 n (by rw [List.mem_range'_1]; omega)
  by_cases h01 : n < 103
  · exact List.all_eq_true.mp checked01 n (by rw [List.mem_range'_1]; omega)
  by_cases h02 : n < 153
  · exact List.all_eq_true.mp checked02 n (by rw [List.mem_range'_1]; omega)
  by_cases h03 : n < 203
  · exact List.all_eq_true.mp checked03 n (by rw [List.mem_range'_1]; omega)
  by_cases h04 : n < 253
  · exact List.all_eq_true.mp checked04 n (by rw [List.mem_range'_1]; omega)
  by_cases h05 : n < 303
  · exact List.all_eq_true.mp checked05 n (by rw [List.mem_range'_1]; omega)
  by_cases h06 : n < 353
  · exact List.all_eq_true.mp checked06 n (by rw [List.mem_range'_1]; omega)
  by_cases h07 : n < 403
  · exact List.all_eq_true.mp checked07 n (by rw [List.mem_range'_1]; omega)
  by_cases h08 : n < 453
  · exact List.all_eq_true.mp checked08 n (by rw [List.mem_range'_1]; omega)
  by_cases h09 : n < 503
  · exact List.all_eq_true.mp checked09 n (by rw [List.mem_range'_1]; omega)
  by_cases h10 : n < 553
  · exact List.all_eq_true.mp checked10 n (by rw [List.mem_range'_1]; omega)
  by_cases h11 : n < 603
  · exact List.all_eq_true.mp checked11 n (by rw [List.mem_range'_1]; omega)
  by_cases h12 : n < 653
  · exact List.all_eq_true.mp checked12 n (by rw [List.mem_range'_1]; omega)
  by_cases h13 : n < 703
  · exact List.all_eq_true.mp checked13 n (by rw [List.mem_range'_1]; omega)
  by_cases h14 : n < 753
  · exact List.all_eq_true.mp checked14 n (by rw [List.mem_range'_1]; omega)
  by_cases h15 : n < 803
  · exact List.all_eq_true.mp checked15 n (by rw [List.mem_range'_1]; omega)
  by_cases h16 : n < 853
  · exact List.all_eq_true.mp checked16 n (by rw [List.mem_range'_1]; omega)
  by_cases h17 : n < 903
  · exact List.all_eq_true.mp checked17 n (by rw [List.mem_range'_1]; omega)
  by_cases h18 : n < 953
  · exact List.all_eq_true.mp checked18 n (by rw [List.mem_range'_1]; omega)
  by_cases h19 : n < 1003
  · exact List.all_eq_true.mp checked19 n (by rw [List.mem_range'_1]; omega)
  by_cases h20 : n < 1053
  · exact List.all_eq_true.mp checked20 n (by rw [List.mem_range'_1]; omega)
  by_cases h21 : n < 1103
  · exact List.all_eq_true.mp checked21 n (by rw [List.mem_range'_1]; omega)
  by_cases h22 : n < 1153
  · exact List.all_eq_true.mp checked22 n (by rw [List.mem_range'_1]; omega)
  by_cases h23 : n < 1203
  · exact List.all_eq_true.mp checked23 n (by rw [List.mem_range'_1]; omega)
  by_cases h24 : n < 1253
  · exact List.all_eq_true.mp checked24 n (by rw [List.mem_range'_1]; omega)
  by_cases h25 : n < 1303
  · exact List.all_eq_true.mp checked25 n (by rw [List.mem_range'_1]; omega)
  by_cases h26 : n < 1353
  · exact List.all_eq_true.mp checked26 n (by rw [List.mem_range'_1]; omega)
  by_cases h27 : n < 1403
  · exact List.all_eq_true.mp checked27 n (by rw [List.mem_range'_1]; omega)
  by_cases h28 : n < 1453
  · exact List.all_eq_true.mp checked28 n (by rw [List.mem_range'_1]; omega)
  by_cases h29 : n < 1503
  · exact List.all_eq_true.mp checked29 n (by rw [List.mem_range'_1]; omega)
  by_cases h30 : n < 1553
  · exact List.all_eq_true.mp checked30 n (by rw [List.mem_range'_1]; omega)
  by_cases h31 : n < 1603
  · exact List.all_eq_true.mp checked31 n (by rw [List.mem_range'_1]; omega)
  by_cases h32 : n < 1653
  · exact List.all_eq_true.mp checked32 n (by rw [List.mem_range'_1]; omega)
  by_cases h33 : n < 1703
  · exact List.all_eq_true.mp checked33 n (by rw [List.mem_range'_1]; omega)
  by_cases h34 : n < 1753
  · exact List.all_eq_true.mp checked34 n (by rw [List.mem_range'_1]; omega)
  by_cases h35 : n < 1803
  · exact List.all_eq_true.mp checked35 n (by rw [List.mem_range'_1]; omega)
  by_cases h36 : n < 1853
  · exact List.all_eq_true.mp checked36 n (by rw [List.mem_range'_1]; omega)
  by_cases h37 : n < 1903
  · exact List.all_eq_true.mp checked37 n (by rw [List.mem_range'_1]; omega)
  by_cases h38 : n < 1953
  · exact List.all_eq_true.mp checked38 n (by rw [List.mem_range'_1]; omega)
  exact List.all_eq_true.mp checked39 n (by rw [List.mem_range'_1]; omega)

theorem finite_case (n : ℕ) (hn : 2 < n) (hN : n ≤ 2000) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (Nat.primeCounting (k * n)).Prime := by
  have hc := witness_checked n hn hN
  obtain ⟨hdata, hbit⟩ := (Bool.and_eq_true _ _).mp hc
  have h : 0 < kVal n ∧ kVal n < n ∧ iVal n < 1254 ∧
      f (iVal n) = kVal n * n + 1 ∧ countValue (iVal n) < 16384 :=
    of_decide_eq_true hdata
  obtain ⟨hk, hkn, hi, hf, hpbound⟩ := h
  have hcount : Nat.primeCounting (kVal n * n) = countValue (iVal n) := by
    change Nat.count Nat.Prime (kVal n * n + 1) = _
    rw [← hf]
    exact count_lookup (iVal n) hi
  refine ⟨kVal n, hk, hkn, ?_⟩
  rw [hcount]
  exact (primeMask_spec _ hpbound).mp hbit

end A237578Certificate

theorem OMA.solution : OMA.R_OeisA237578_conjecture_1_R1.H1 := by
  intro n hn hN
  obtain ⟨k, hk, hkn, hp⟩ := A237578Certificate.finite_case n hn hN
  unfold OeisA237578.a
  have hmem : k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hk, hkn⟩
  have hle := Finset.single_le_sum
    (f := fun j => if (Nat.primeCounting (j * n)).Prime then 1 else 0)
    (fun j _ => Nat.zero_le _) hmem
  rw [if_pos hp] at hle
  exact Nat.lt_of_lt_of_le (by decide : 0 < 1) hle

