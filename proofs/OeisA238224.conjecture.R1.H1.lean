import OMAReductions.R_OeisA238224_conjecture_R1

/-!
A complete kernel certificate for 2 <= n <= 2000 in A238224.

Every n has positive j < k <= n with k = j*q+1, q positive, and pi(j*n)
dividing pi(k*n). The certificate verifies all required prime counts with two
sieve windows and checks all 1999 witnesses against the exact j/q ranges.
All computations use decide +kernel. The unbounded conjecture is not asserted.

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
Changes here: two sieve windows through 1844280, arbitrary sorted count
queries encoded in a 21-bit table, and 1999 independently generated divisibility
witnesses with their exact j/q bounds. The sorted query/count scaffolding is
adapted from this session's A238902 certificate. All certificate data are
untrusted until verified by the kernel.
-/

namespace A238224Certificate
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


def packedPoints : ℕ := 0x1c2439e00006e000360001a8000d00006600032000188000c00005e0002e507b70000b4000596772c000158000ab74754000290001400009e598ce477a70001307f5980004b2c665000123da290000476eaa3000110000840004185c600000fdb497d4633e09c1f0000f7ca37aaa3bc8345e3fbef000076f98ba0001cebd6e591772b6939597dc8cf4e36357000037fed1b0000d41ad6800033f8459c592c8d096400031efad8de76c40c5614f13074d982572c00005f56baf9e857cc74bde615ebb32ef1c970752b80005b5fdad6db568d5eb2f0258b04ac168960000af67b575c2ab5cad5483ea800052bef28ca45453dea0f33501fba800013d1e69df994ed25a7418136fca99cc64cd86a640ad3000097cd04b876a5bf352d95e962a6496b3a4960d241a29180d487f5a400011d9ba8e2bd46f95a376f91b0ba8d19645319a2873d1000087b4543cf8a1e0d50e55a863ce43125a14cfd07c2283aa640eda2061dd000fe800003ff001fd0bcfdf6a7e95e3f3909f57ccfa6c27c4c73da909eceb4f61467b07f3d5181e2e54f000077bae3bbd01dd338ee2e076b9a3b4c09da1f4ec9207645d3b0cc1d675cea482748c039f709ccad0e31167171138a031c2100e00006ff9137d7f9bea78def6e6eee9374559b8ad0da24a6ca813632c9af690d79126afe73576c9a71a0d2ba268be4343c61a0000cf058676ff334ae998c34cc2aa6609a322b718eb64c6e5a6244131153185540c29fa60f283072098181cc036c600002fd0097ddecbe5485f2a12f20d177fdcbbb765dd242eb9c975cd0ba2ca5cf082e14f16fe30b72625b50f2d6de16a278b2a7a595352c886964404b1dca58b462c475960000afb6a56e9c2b74b95b340ac92e55fe72af90157560ab6965593f2ac301538cca5ed8528b528ed2944da4a249650c3f285dd14288ca117a506b9282009400009e8244f2822791693c64c9d7ba4e1a426f799366849b0d64d83f26b6613324c98f824c50c25a8592a9cc94f9e4a0dd24dbc926b7490bc248346240409200008f77e476862371591b6d48cfde46282231049184548bbca45907229c5913a9089bdc44de1225fa912990893ba449052200910e3c086652433212182210bdc48528c4245720ff81075e4834b240d89205d890274880fc2401ff200a89000007faba3fc941fce38fd4847ea2e3f0ee1f81a0fc0c47e04a3eecd1f7618fb9047dbb83eab41f4f08f9c987cca63e3811ee0d8f5c147aaf23d45f1e7858f36a079a983cab51e3500f1468786a43c2dd1dfbd0ef734776f63b9dd1dafb8ecf68765c23b00b1d8038ebe7c75bc23acb11d6140eaf04752883a8b81d3090e952473d3239d511cd978e6950731fc3986b1cbd10e5794723443904f1c6748e3318718e2389291c3328e0f5470442380201c0000df6ec6f95c375af1b94a8dc5046dafc368451b4098d9d5c6cb12361701af4a8d78546b7aa35b171ad5d8d61c46af22356eb1a7640d36386962e349031a38e8d0c006830a3417519f7e0cfa18676ca337a419ac08cd57c666ea33259198488cc07c65c7a32d6d1962c8ca1346491a32477191d88c7ef463b8c31bba18d280c5d6862624313091897e8c4b1061c8230cc91863d0c28486110230435182138c0fa46029a3000017f668bf3745f2d62f8fb17b910bc9745e2aa2f0fe178688bc0645d86a2e709172908b93645c5f02e22c170e38b84085bb502daab16cfe0b67645b2c62d87116bc68b5a445aa662d4a116a1c8b47545a0aa2cfc9167a68b38d4596c22ca91164eb8b1be058c9e2c5891613c8b055c57faa2bdbe15e7b0aee24576562b857158c98ac56455f702ae34156e48ab38c553ca2a8dd153390a867853ef829d4514d0c8a67bc5303429816149608a4244520c028f1a145f78a2cb8513a2287dd143348a17ac50a26281cf140768a00004f5262770913a9689d0104e63826fda137ce89a87c4cf7226626132f70995104c2ce25f6d12ebb8974e04b4da25543129f5894d5849f5e24e2d12677092724491bc2487a1237289171c489522437f121bc8903704801423fdd11f9988fb6447d7a236b9118f188be0445e4222f0c1173688b32045602228d0113ca889cbc4497822462110d088846843e2621efd10f700879cc43be22197f10c730851d442842213fd109df0846ac4234221197107df8839e4419d220c59105e5882efc4167820b101054e0829dc4141a2091910400881f7c40c8e204d5101e8880984400001ff010ff3707f3283e9381f3f50f99c87cc1c3e37a1f1880f80007bdd83ddfa1ea240f418879bfc3c8d81e1790f0b987839c3bbc41d7730eb940757f83a8ac1d3860e903073c3c39cb21cda40e598872bfc3954e1ca7a0e52f8728d43912c1c8270e38786f73c37b321baf20dce686e6b43700a1b7890db5e86d5f4369ec1b4070d80486ae1c355941aa410d4e706a3c034e1a1a5370d1f4868dd4341661a0a70cfd3867e7c33f0219e9d0cef086771033a8e19c3f0cd9086660432ef4195cd0cad086562c32ace193b70c90c064684321f218fef0c7af863a2831cd218dd50c5d2062e383150218a660c4e08625743129c1894a0c411861c6c30d821866c0c2d3861534309481839a0c1448601cc3008c180000bf9985f9f82fcc217e010bee185f4ac2f4721794a0bc6b85e18c2f0001778b0bba885d5f42e7aa172df0b89c85c2b82e062170010b7d705be682dba816cc00b57485a3382cfda166c60b233858f242c5be162b30b1088582042bc3a15e180ada6056b042b3e2159a60aca68564fc2b04e157630aba985533c2a98a152620a9038546742a2cc1515f0a8548541cc2a00a14abd0a5110527282919a147db0a32f850344280b213ec109e9384f30c278c813b0109d2884e558272361389209bb884dc8c26e141362409ae284d704269d8134e809a6084d10426702133210997f04c93c2635c131290986904c04425f8812faf097c084bc1025d5e12e6b0970184b7b425b9e12dab096ba84b25c258da12b2a0956b84a6d425362129180943e84a1ec24dd8126d10931c8497f424b82123ff091db048d342460a122ab09036847d0423c3e11d1008e3e8470002355211a3108ce4046504230fa1187008c0384600422dce116d408b2084539c224a61125108817843a98219aa10cbf0865e843104216ba10a4008500842714210b0107c1083db041e1c20efe107110834f8417f020b761051f082748410f820862103fc081fc040f202071a1023a0800003fdc41feaa0fe2c07e8783f4341f8c60fbde07de383ef081f6220fa9c07d4883dda41ee120f60a07aa283d5041e8020f3380788d83bc501ddaa0ee710772203b56c1d8de0ea01074ef0395941cabe0e4670722e0390641c66e0e31e070f88387b01c3d60e16f070a083823c1bea80df4106f90837b881bd820dd9506e738373541b9660dc8f06e0a836a3c1b46a0da3206d1703688c1b0da0d85906bd8835d101ae200d6c306b1a0357041aa100d3dd069a8834d3c1a5e20d2b5069078345e81a2b80d12f068770342781a0ba0d01f06800833dc819d720cd010667b8330941953e0c9be0648a032380191560c88306382831a8c18c9a0c649062cd030ec4186fe0c33d0616e030a881845a0c1440604082ff2c17ed20bf2705f6602fa9417c420bdea05ee002f474178be0bbeb05dde82ec7c175ca0ba7f05d3782e8dc1731a0b8e205c2402dc1416af60b54b05a9082d1441673a0b3910599c02ccc4166020b2c10593a82c854163aa0b1770585282c284161240b0700580c82bdf415dce0ae910573582b68c15ab20acef0560582af24157760abb70559d82abac155a80aa1e054d282a5e4152c60a95c054ab82a2741505c0a7610536c029b2414b100a55905247828fe4146160a26d051130287a4140420a01b04f99827b6013d6609ea104f3482797c13c7a09e0204ef98276c413b5809d2704e920273281398209c7904e13826b0c134c20993104c878262e013064097e104bea825ee812f1a0977504ba0025c6412e26096f104b4a8259e412b1c0949704a24824cdc12662092a10490c82485c1239809179048a1024204120ce08ec704752023a5411c9808e390471c02370411a1e08cb30462d0230701180808b7a045b90229bc112ee089290443002206010ee8086e104370021b2810d64085d70426c8211bc108800834f041360209081041e080ee0400d0200000ff1207f3103f7481f7480f9f207c3f03de481ee640f68207b0103d7501eab00f51a079d203cb481e36c0f1400789d03c1e81e0940f02e0780f03bd681de940ef320779203b9281d9700ebd20759a03abb81d5580ea720748903a2c81ceac0e74207357038e401c4a40e226070810380181be080dedc06f550374201b99c0db2e06d3b0367501b16c0d7ea06bf2035a081a8a40d3a406961034a981a0200cd8606660033030197e40cb8606499032328190cc0c81a063e0031d9818e740c6720633503169818ae40c52206263030b18184bc0c1f8060fa030668183200c15e060ad030468180c40c0500601902fe7017f1c0bec205efa02f78817b8c0bca205ddf02ee081748c0ba3805cf202e688173040b8e805c7102e288170e00b86205c0502dd2816e740b73605b3f02d8f016afc0b54c05a7902d288168f40b43a059e302cd381650c0b26c0592d02c950163e40b0f60579d02bc7015e2c0ae760573602b96815c840ae24056d702b5c815a140acfa0566e02b050157240ab72055a602ab08153780a9b0054bd02a548151200a80e053f7029f6014f580a7960534e0295c0149140a476051e7028d78146a40a2ec051580288b01438c0a192050a90284a81412409fee04fe3027f0013f2409eda04f6902796013c4409df004ec10275b8139b409cd804e590271381388c09c4204dc7026de8136e009b6c04d91026c581356409a1c04cf50266f013118097f604bf9025e4812ec0096f204b65025a1812cf8095e604aef02571812b040953a04a61024cb01245c0921a048850243b8120c40904a047c302371011b2408d52046a50233801193408c4804621023040117ac08b62045ad022be01149008a22044d70226981133408982044bc022400111e40889204417021fc810f6c0878804395021c9010d940866c0433302198810cb00862a042f102166810b1c085820428202132810990084b204255021280109380845a042220210b810828083ce041e3020df8106d008306040df0206781028408100040750202d0100f80807803f8501fa080fd0007e6203e0501ed000f40c079de03ce401e3b00f1540786403c1e01df900edac0768203b0101d6880e99c074cc03a5f01d2e80e96807462039f801ceb80e758073420398901cb980e5c8072820391d01c8d00e464072280390601c4600e1c4070ac0384901c0e80def806f2c0374301b6c80db5406d54036a301b5080da7006d2a0369101b3900d89406c340360901af780d7b406bd2035a101acb00d60c06a920352801a8880d40c069b6034bf01a4e80d238068ae0344101a1880cf64067a6033b9019cb00cdec066de0335a019a880cd3c06672033370198500cbb006582032b20195500ca8406512032870194200c8d40644c03223018f780c71806362031ab018cc80c630063020316f018aa80c4580622a0310f0188700c3c80615c0309f0184f00c21406108030790183180c0d80605e030150180600c02c0600c03005017f800bf5805eb602f410179d00bccc05e5802f100178200bb9c05d8602eab0173a00b94405c9402e27016e380b64c05b1602d5b0169680b49805a4a02cf30167400b39c0595e02ca40163180b1300582e02bf9015fb00afac057c802bc8015e080aec40572002b75015a880acb80564002a9f0154400aa000540c029e1014e480a6e405370029b4014d880a6900532202989014c180a5f4052b402957014a580a4f405256028f40147400a3780517a028b50145380a24c0510e028720143800a194050520282101400809fdc04fc2027aa013d3809e1404e84026fe01368809b0c04d82026ad01351009a5c04d28026850133b0098a404c38026170130980982c04b4402599012bb8095d404ab20253b01294809470049f4024f10127580934404954024a90124c809244048fe024640123080913404886024290121380908404840023c1011c1808de4046b6023320117b808bc804580022b401155008a40044ea022670113300895c04490022350111a008890044420222001103808808043d2021d9010e3008704043460219c010c28086000425802104010808083b4041ca020d7010430082040409a0204a0101a8080a403fe401fcd00fd8807e5c03f2201f8900fc0807d8c03eba01f5600fa8807d4003e9601f4100f9e007c7c03e3201f0100f7b007bc403ddc01ece00f64807b1403d7601eba00f5a807ac003d4201e9d00f4c807a5c03d0a01e8000f3b80799403cba01e5b00f208078b803c5201e2400f1000785403c2001e0b00efc8077bc03bd001de300eef00777403baa01dc500ee08076c403b4e01d9c00ec980764403b1e01d8e00ebd0075d403adc01d6200ea680750403a6801d2700e8a807410039f001ccb00e40807200038da01c6800e208070e40385601bef00df2006f400379201bb300dd7006e880371801b7c00dbb006dac036b201b5400da5006d000367201b3400d96806ca40362201afd00d6f006b140353201a9000d46006a14034d601a5a00d2800692c0346a01a1400cf600679c03386019bb00cb2806544032980192e00c94806490032220190900c808063dc031b2018c000c53806288031300188400c408061c4030b80185000c1c8060d4030540182400c03805ff402ff2017f800bfa805f9002fbe017da00bea805f4802fa2017cb00be0805ef002f5a0179e00bc2005d6002ea60173f00b9e005ce802e6c0173500b79805b6c02da4016cf00b66005acc02d3e0169900b43005a0402ce40166d00b328058fc02c720163600b0c00584802c1c0160900aff8057d402b82015b500ad680567402b2c0158b00abf8055cc02a8c0153700a9a0054ac02a3c0150400a7f0053ec029ea014e900a698053440299c014a100a490051e4028de0146a00a3200517c028980143500a13005014027f8013e3009ea004f2802780013bd009ce804e60026fe01375009b4804d98026ae01354009a9004d34026660132a00983804c0402600012fd0097a004bcc025dc012d500968004adc0253c0129400948804a34024c401261009228049100246a012210090d0048340241001203008f780475c0236c011aa008d200467c0232a01190008c580460c022f801159008a780442402204011010086f004294020f20106d0082b8041540209601049008210041040206e010110080480400001ff200ff1007f4003f8401fa600fba007d0803e7c01f3a00f9b007cc803e5401f0a00f7d007bc803dd401ed600f67007b1803d7801eb200f55007a3803cf401e6e00f3300798803c8801e3200f0d00782003c0401dfa00efb0077c803bdc01de200ee900769803b3801d9a00ec900763803b1401d8200eb300754803a9c01d4600ea10074e803a5401d1a00e86007418039fc01cfa00e7b0073c8039d001ce600e6d0073300396c01cb200e490072300391401c8600e3d0071d8038bc01c4600e1b0070d00386401c1a00e05007018037d801bea00ded006f080377c01bb600dd3006e880374001b9200dc7006e280370401b7600db9006da8036cc01b6400da5006ce00366401b2600d81006bf8035f401af600d77006bb0035cc01ae200d66006ae80356401aaa00d420069e8034ec01a6c00d350069a0034cc01a5a00d210068c80345401a2600d0c006818033f8019f200cea006748033a0019ce00cdf0066e80336c019aa00cd1006668033300199600cc9006618033080198200cb9006598032b80193a00c9b0064c8032500192000c8d0064400321c0190c00c83006408031f0018f600c790063b8031cc018da00c6900634003194018c200c5e0062d803164018ae00c55006288031000186c00c330061280307c0182a00c100060680300c017ba00bda005ec802f5c017a200bc5005da002ecc0176000ba7005ce802e540171200b82005be802de4016ee00b75005b9802db8016ca00b5f005ae002d240168600b370059a802cc80164200b200058f802c740163200b0d00585802c240160600af90057b802b90015bc00add0056a802b340159200ac60055f802af40157200ab700558802a940154200a9f0054e802a700152c00a83005408029cc014c000a5d0052a80294c0149a00a2d005138028540142200a09005008027cc013dc009eb004f48027640139a009c5004dc8026d40134600995004c2802608013020097f004b6802584012b600955004a900254401286009370049a8024cc012620092e004968024a401242009130048880242801208008f80047b8023cc011e2008ed00473802398011ca008e10046e802368011a2008ce0046580231401182008bd0045c8022bc01158008a9004538022940114600895004498022440111200886004418021ec010f200871004368021ac010d0008620042880211401064008290041300204c0101e0080b0040380200800ff2007f3003f0801f7c00fbc007db003ea801f3000f94007c9003e4001f1800f8a007c4003e1801f0800f82007c0003df801ef800f7a007bc003dd001ee400f6e007b5003da001ec400f60007af003d7001eb000f54007a9003d3001e9400f46007a1003cf001e7400f3600799003cb801e5800f2a00794003c9801e4800f220078f003c7001e3400f180078b003c5001e2400f1000787003c2801e1000f0600782003c0801e0000efc0077b003bd001de000eee00776003ba801dd000ee200770003b7801db800eda0076c003b5801da800ec600762003b0801d8000ebe0075d003ac801d6000eae00755003a8801d3800e9a0074c003a5001d2400e9000745003a2001d0c00e820073c0039d801ce400e70007360039a001ccc00e620073000396801cb000e540072900394001c9c00e4c0072400391801c8400e400071e0038e801c7000e360071a0038c801c6000e2e007160038a001c4800e200070f00387001c3000e160070900384001c1800e0a007010037f801bf800dfa006fc0037d801be800df0006f60037a801bc800de0006ef00377001bb400dd8006eb00374001b9c00dcc006e500371801b8800dc2006e00036f801b6c00db2006d70036b001b5400da8006d300369001b4400da0006ce00364801b2000d8e006c600362001b0c00d84006c10035f801af400d76006b70035b001ad400d68006b300358801ac000d5c006ad00356001aac00d54006a900354001a9800d4a006a400351801a8400d400069f0034e801a7000d36006990034c001a5c00d2a0069400349801a4800d220069000347801a3800d180068b00344801a2000d0e0068600342801a1000d060068200340801a0000cfe0067e0033e8019f000cf60067a0033c8019dc00cec00675003388019c000cdc0066d003360019a800cd0006650033200198c00cc2006600032f80197800cba0065c0032d80196400cb0006570032a80195000ca6006520032880194000c9e0064d0032600192800c92006480032380191800c8a006430031f8018f400c780063b0031c8018e000c6a00634003190018c400c600062d003158018a400c50006270031300189400c48006230031100188000c3e0061e0030e80187000c36006170030b00185400c24006110030800183c00c1a0060c0030480181800c0200600002ff8017f800bfa005f9002fc0017dc00be8005f2002f88017c000bdc005ed002f58017a800bd2005e7002f300179400bc6005e1002f000177c00bbc005dd002ee00176c00bb2005d8002eb00175400ba8005d3002e900174400ba0005cf002e700173400b98005cb002e500172000b8e005c6002e200170c00b84005c1002e00016fc00b7c005bd002dc8016e000b6e005b6002da8016c800b62005af002d70016ac00b54005a9002d400169c00b48005a3002d080167c00b3c0059d002cd80166400b3000595002ca00164c00b2400591002c780163800b1800589002c400161800b0800583002c08015fc00af60057a002bc8015dc00aec00575002b90015c400ae00056e002b68015ac00ad400569002b400159800aca00563002b100158400abc0055a002ac80156000aac00555002aa00154c00aa40054f002a680153000a960054a002a480152000a8a00544002a100150400a800053f0029f0014f400a780053b0029c8014e000a6e005360029a8014d000a6600531002970014b000a52005280029300149400a48005220029080148000a3e0051e0028e80147000a360051a0028c80146000a2c005150028980144800a22005100028780143400a14005080028380141000a06005000027f8013f4009f8004fb0027c0013dc009e6004f2002788013bc009dc004ed002758013a8009d2004e800273801398009ca004e400271001384009be004de0026e801370009ae004d50026a00134c009a4004d10026800133400998004ca0026480131c0098c004c40026100130400980004bd0025e0012ec00974004b90025c0012dc0096a004b4002598012c800962004b0002578012b80095a004aa002548012a00094e004a60025280128c00944004a10025000127c0093c0049d0024e00126400930004970024a00124c0091e0048e002468012300091600489002440012180090a0048400241801204009000047f0023f0011ec008f2004760023a8011c8008e00046f002370011b4008d80046b0023400119c008c80046300231001180008bc0045c0022c80115c008a80045300229001144008a00044f002270011340089000447002230011140088400441002200010f80087a0043c0021d8010e400870004370021a8010d0008600042f002168010b000856004280021280109000846004200020f001074008360041a0020c8010600082e004150020a001048008220040f00207001034008180040b0020480101c0080c0040500201001000007fa003fc001fd800fe8007f2003f8001fb800fd4007e8003f3001f9000fc4007de003ed001f6000fac007d0003e5001f2000f84007ba003da001eb800f54007a8003d3001e8800f3c0079c003cd001e5800f2400790003c7001e2800f1000780003bd001dd800edc0076a003b4001d9800ec800762003b0001d7800eb400756003aa001d4800ea00074e003a5001d2000e8c0073e0039e001cd800e680072e00396001ca800e4c007220038f001c7000e300071600389001c4000e08007020037d001be000dec006f400378001bb000dd4006e80036f001b6800db0006d60036a001b4800da0006ce00366001b2800d90006c600362001af800d78006ba0035c001ad800d68006b000355001aa000d4c006a400351001a7800d380069a00349001a4000d1c0068c00345001a1800d0800682003400019f000cf4006780033a0019c800ce00066c003350019a000cc4006600032d00195800ca8006520032800193000c8c006440032100190000c74006380031a0018c000c4c006240031100187800c34006180030a00184000c1800600002ff0017f000bec005f4002f90017b000bd4005e8002f100177800bb8005da002ec00175800ba8005d2002e700172800b90005c6002e00016e800b70005b6002da0016b800b54005a6002d100167800b380059a002cc00165800b2800592002c600162800b1000586002c200160000afc0057a002bc0015d800adc0056c002b100158000abc0055c002ad00154000a9400548002a20014f000a6c00534002990014c000a5c0052a0029300149000a440051e0028d00146000a240050c0028500141800a04004f0002770013b0009d4004e00026f001370009b4004d20026800133000990004c6002620012e80096c004a800253001290009400049e0024b00124800918004880024300121000904004800023f0011e8008f000476002390011b8008d80046600231001180008bc0045c0022d001160008ac0045400229001138008980044a0022400111800884004400021e0010d00086400430002170010b000854004200020f00105800828004100020700103000810004060020200100800800003fc001fa000fc8007e0003ea001f2000f88007c0003dc001ed000f400079c003ca001e4000f0800780003be001de000ed800768003ae001d5000e98007440039e001ce000e680073000390001c7000e200070c00384001c0000df0006f400378001bb000dc0006dc0036c001b5000da0006cc00362001ae000d380069400348001a2000d0000674003380019a000cc00065c0032c00195000c88006400031e0018d000c60006280031200187000c30006100030600182000c0800600002fe0017e000bd8005e4002f000173000b90005c4002de0016d000b60005a8002d200168000b3800594002c800163000b1000584002c00015f000ae800570002b60015a000ac000558002a600150000a7800538002980014b000a50005240028e00145000a180050800282001400009f8004f80027a0013c0009d0004e40026a00134000998004c80026200130000970004b4002580012b000950004a00024e0012500092000484002400011e0008e00046c00232001180008b8004580022a0011400089800448002220011000087000434002180010b000848004180020a0010300080800400001fe000fe0007e8003f0001f6000fa0007c8003e0001ee000f60007a8003d0001e6000f2000778003b8001da000ec000758003a0001ce000e600072800390001c6000e20007080037c001bc000dd0006e00036c001b4000d90006c000358001aa000d400069800348001a0000cf0006600032c00194000c80006380031800188000c30006100030400180000bf0005e8002ec00174000b90005c0002dc0016c000b5000590002c400160000af000570002b400158000ab000550002a40014e000a60005280028c00144000a10005000027c0013c0009d0004e00026c00134000990004c00025c0012c000950004a00024c00124000900004700023400118000880004280020c00104000810003f8001f8000fa0007c0003d8001e4000f0000770003b0001d4000e800073000388001c0000de0006d000358001a8000d20006800033800198000ca0006400031000184000c00005d0002e00016c000b00005500029800148000a20004f0002700012c000940004900023800114000880004300021000104000800003f0001f0000f4000780003a0001c8000e00006e000360001a0000cc0006200030000178000b80005a0002b000150000a400050000270001280008c0003e0001e0000e80006c00032000180000b8000580002a0001400009800044000200000f00007000034000160000a000048000200000e00006000028000100000600000

def f (i : ℕ) : ℕ := (packedPoints >>> (21 * i)) % 2097152

theorem hc0 : Nat.count Nat.Prime (f 0) = 0 := by decide +kernel

theorem base0 : Good f 0 [0] := by
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  simpa using hc0

set_option maxRecDepth 20000 in
def L0 : List ℕ := [1,2,2,3,3,4,4,4,4,5,6,6,6,6,7,8,8,8,8,9,9,9,9,10,10,11,11,12,12,12,13,13,14,14,14,15,15,15,15,16,16,16,16,16,17,17,18,18,18,18,18,18,19,19,19,20,21,21,21,21,22,22,22,23,23,24,24,24,24,24,25,25,25,26,26,27,27,27,27,28,29,29,29,30,30,30,30,30,30,30,30,30,30,30,30,31,31,31,32,32,34,34,34,34,34,34,34,34,35,35,36,36,36,36,36,36,37,37,37,37,37,37,38,38,38,39,39,39,39,39,40,40,40,40,40,41,42,42,42,42,42,42,42,42,43,43,44,44,44,45,45,46,46,46,46,46,46,46,46,47,47,47,47,47,47,47,47,47,47,47,48,48,48,49,49,50,50,50,51,51,51,51,51,53,53,53,53,53,53,53,53,53,53,54,54,54,54,54,54,55,55,55,56,56,56,56,57,58,58,58,58,58,58,59,59,59,59,60,61,61,61,61,61,61,62,62,62,62,62,62,62,62,62,62,62,63,63,64,65,65,65,66,66,66,66,66,66,66,66,66,66,66,67,67,67,67,68,68,68,68,68,69,69,70,70,70,71,71,71,71,71,72,72,72,72,72,72,73,73,73,74,74,74,75,75,76,76,76,76,76,77,77,77,77,77,77,78,78,78,79,79,79,79,80,80,80,80,80,81,81,82,82,83,84,84,84,84,84,85,85,86,86,86,86,87,87,87,87,87,88,88,89,89,90,90,91,91,91,91,91,91,92,92,92,92,92,93,94,94,94,94,94,95,96,96,96,97,97,97,97,97,97,97,97,97,98,98,99,99,99,99,99,99,99,99,100,100,100,100,101,101,101,101,101,101,101,101,101,102,102,102,102,102,103,103,103,104,105,105,105,105,105,106,106,106,106,106,106,107,107,108,108,108,110,110,111,111,111,112,112,112,114,114,114,114,114,114,114,115,115,116,117,117,118,118,118,119,119,119,119,120,121,121,121,121,121,121,122,122,122,123,124,124,124,124,124,125,125,125,125,125,126,126,126,126,126,126,127,127,127,127,127,127,127,127,128,128,128,128,129,129,129,129,130,130,131,131,131,132,132,132,132,132,132,132,133,133,133,134,134,135,135,135,135,135,137,137,137,137,137,137,137,137,137,138,138,138,138,139,139,139,139,139,139,139,140,140,141,141,141,141,141,142,143,143,143,144,144,145,145,145,145,145,145,145,145,146,146,146,146,146,146,146,146,146,146,147,148,148,149,149,149,149,150,150,150,150,150,150,150,150,150,150,150,150,151,153,153,153,154,154,154,154,154,154,154,154,154,154,155,155,155,156,156,156,156,156,157,157,157,157,158,158,158,158,158,158,159,159,159,160,160,160,160,160,161,161,161,162,162,162,162,162,162,163,163,163,164,164,164,164,165,165,165,165,166,166,167,167,167,168,168,168,168,168,168,169,169,169,169,170,170,170,170,170,171,171,172,172,172,172,172,173,174,174,174,174,174,175,175,175,175,175,175,175,176,176,177,177,177,177,177,177,179,179,179,179,180,180,180,180,180,180,180,180,180,180,180,181,181,181,182,183,183,183,184,184,184,185,185,185,185,185,186,186,186,187,187,187,187,188,188,188,189,189,189,189,189,189,189,189,189,189,189,189,189,190,190,191,191,191,191,191,191,191,192,192,192,192,192,193,193,193,193,193,193,194,194,194,194,194,194,195,195,195,195,195,196,196,196,196,196,196,197,197,197,197,197,197,197,197,197,197,197,198,198,199,199,199,199,200,200,200,200,202,202,202,202,202,202,203,203,203,203,203,203,204,204,204,204,204,204,204,204,204,205,205,205,205,205,205,205,205,205,205,205,206,207,207,208,208,208,209,210,210,210,210,211,211,211,212,213,213,213,213,214,214,214,214,214,214,214,214,214,214,215,215,216,216,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,218,218,218,218,218,219,219,219,220,220,220,220,220,221,221,221,221,221,221,221,221,221,221,221,221,221,222,222,222,222,222,223,223,223,223,223,223,223,223,224,224,224,225,225,226,226,227,227,227,227,228,228,228,228,229,229,229,229,231,231,231,231,232,232,232,232,232,232,232,232,233,233,233,233,233,233,233,233,234,234,235,235,235,235,236,236,237,237,237,237,238,238,238,238,239,239,239,239,239,239,239,239,239,239,240,240,240,240,240,240,240,240,241,241,241,241,242,242,242,242,242,242,243,243,243,244,244,244,245,245,245,245,246,246,246,246,246,247,247,247,248,248,248,248,248,248,248,249,250,250,250,250,250,250,250,250,250,250,251,252,252,252,252,253,253,254,254,254,255,255,255,255,255,256,256,257,257,257,257,258,258,258,258,258,258,258,258,258,259,259,259,259,259,259,259,259,259,259,259,260,260,260,260,260,260,261,261,261,261,262,262,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,264,264,264,265,266,266,266,266,266,266,266,266,266,267,267,267,267,267,267,267,267,268,269,269,269,269,269,269,270,270,270,270,271,271,271,271,271,272,272,272,272,272,273,273,274,274,274,274,274,274,274,274,274,274,274,274,274,274,275,275,275,276,276,276,277,277,278,278,278,278,278,278,278,279,279,279,279,279,279,280,280,280,280,280,280,280,280,280,280,281,281,281,281,281,281,282,282,282,282,282,282,282,282,282,282,283,283,283,283,283,283,283,283,284,284,284,285,285,285,286,287,288,289,289,289,289,289,289,290,290,290,290,290,290,291,291,291,291,292,292,292,292,292,293,293,293,293,293,293,293,293,293,293,293,293,293,293,294,294,295,295,295,295,295,295,295,295,295,295,295,295,296,297,297,297,297,297,297,297,297,297,297,297,297,297,298,298,298,299,299,299,299,299,299,299,299,300,300,300,300,300,301,301,304,304,305,305,305,308,309,309,310,310,310,311,314,315,316,319,319,324,324,325,325,325,326,326,326,327,327,327,327,327,329,329,330,330,330,331,331,331,333,334,334,335,335,335,336,337,338,338,338,339,340,340,341,341,342,344,344,344,345,347,348,348,349,349,349,350,350,354,354,354,356,357,358,360,360,360,360,363,364,367,367,367,368,368,370,370,371,372,375,375,375,376,378,378,382,382,382,383,383,387,390,391,394,396,396,396,397,397,399,400,400,400,401,402,402,402,403,404,404,404,409,409,409,410,410,410,412,413,413,413,413,416,416,416,417,418,420,421,421,422,423,423,423,423,424,424,424,427,429,429,429,429,429,432,434,434,434,434,434,439,441,441,442,442,442,445,445,445,446,446,446,446,446,447,448,449,449,449,449,450,451,452,452,452,452,452,453,453,453,454,454,455,456,456,456,457,457,459,461,461,461,462,462,462,462,462,462,462,462,462,464,464,464,464,467,468,469,470,471,472,472,473,475,476,476,476,476,476,476,478,479,480,480,480,481,481,481,481,482,482,482,482,487,487,487,488,489,489,489,490,490,491,491,491,492,494,494,494,496,497,497,499,500,500,502,502,503,504,504,504,506,507,509,510,510,510,510,510,512,513,514,515,516,516,517,517,517,518,518,518,519,520,522,522,522,522,522,523,525,526,526,526,526,526,527,529,531,531,531,532,532,532,532,534,536,536,538,539,539,539,540,544,544,546,546,546,547,548,548,548,549,549,550,550,550,550,550,556,558,560,560,562,562,564,565,566,570,573,573,573,573,574,574,575,576,584,590,594,594,595,602,602,607,608,609,610,610,611,612,614,615,618,620,623,623,623,624,626,630,632,632,635,635,639,640,640,641,644,648,649,650,650,650,650,651,651,651,655,656,660,661,661,661,663,664,666,667,672,672,676,676,677,677,680,684,685,687,689,691,693,693,693,694,697,698,700,705,705,705,708,708,708,708,708,712,715,716,716,720,725,726,728,730,732,732,732,734,738,739,740,741,742,744,748,748,750,753,754,756,757,757,759,759,762,765,765,766,768,773,780,780,780,780,780,781,781,785,788,790,792,793,794,795,795,795,796,796,797,799,800,800,800,801,804,804,804,806,810,811,812,816,816,818,820,820,824,828,833,834,834,834,836,836,836,840,840,842,852,852,855,855,860,865,867,868,869,870,873,875,875,876,881,885,888,890,892,892,894,895,896,898,899,900,902,904,904,906,908,909,909,911,911,914,914,920,923,924,928,928,929,929,938,940,941,942,945,945,948,950,952,954,955,956,960,960,960,960,962,964,965,967,967,968,970,970,971,971,971,972,975,976,977,978,978,979,980,982,985,985,985,987,987,987,990,990,990,990,992,992,992,992,994,996,997,999,1000,1000,1002,1005,1006,1007,1007,1008,1009,1009,1010,1010,1010,1013,1014,1014,1015,1020,1022,1026,1032,1035,1036,1036,1044,1044,1051,1052,1053,1057,1057,1059,1068,1068,1071,1072,1075,1076,1078,1080,1084,1085,1088,1088,1089,1092,1092,1093,1095,1096,1096,1098,1102,1106,1106,1108,1112,1112,1119,1125,1127,1127,1134,1146,1146,1146,1146,1149,1150,1152,1152,1156,1158,1158,1160,1160,1166,1170,1170,1172,1177,1178,1179,1183,1184,1184,1188,1190,1200,1202,1203,1203,1204,1214,1217,1218,1218,1220,1220,1222,1222,1225,1229,1233,1242,1245,1246,1252,1254,1254,1260,1261,1269,1270,1270,1272,1272,1274,1274,1275,1280,1281,1282,1288,1288,1290,1290,1290,1295,1295,1297,1298,1300,1302,1302,1302,1302,1304,1306,1311,1322,1323,1327,1337,1338,1344,1348,1350,1355,1356,1356,1357,1358,1360,1360,1364,1370,1372,1378,1379,1386,1386,1388,1392,1392,1392,1396,1400,1400,1406,1416,1421,1421,1424,1432,1435,1438,1440,1443,1446,1446,1446,1446,1452,1463,1467,1470,1470,1470,1470,1471,1473,1473,1478,1480,1482,1482,1485,1485,1487,1496,1500,1500,1500,1500,1508,1512,1514,1514,1515,1518,1518,1520,1524,1530,1530,1531,1540,1540,1540,1543,1544,1545,1547,1552,1556,1560,1560,1562,1562,1562,1566,1568,1570,1573,1576,1577,1585,1586,1588,1594,1596,1600,1602,1605,1606,1608,1612,1620,1622,1624,1632,1632,1632,1635,1636,1637,1648,1650,1650,1650,1650,1650,1650,1656,1656,1664,1672,1675,1683,1688,1690,1694,1696,1710,1710,1710,1710,1710,1716,1720,1720,1723,1727,1734,1734,1738,1745,1748,1749,1749,1750,1750,1758,1764,1771,1775,1792,1798,1800,1804,1808,1818,1818,1820,1840,1848,1879,1882,1882,1889,1905,1905,1908,1912,1912,1914,1919,1920,1938,1940,1942,1944,1944,1950,1950,1952,1954,1956,1956,1957,1958,1960,1960,1962,1969,1970,1971,1974,1977,1980,1980,1980,1981,1985,1988,1989,1994,1996,2001,2004,2010,2016,2016,2022,2024,2025,2025,2025,2030,2032,2040,2044,2046,2050,2055,2057,2057,2064,2065,2072,2072,2075,2080,2104,2116,2116,2124,2125,2134,2135,2146,2163,2169,2170,2174,2175,2176,2184,2184,2187,2190,2192,2196,2205,2205,2214,2226,2230,2232,2240,2245,2246,2250,2250,2250,2250,2262,2262,2262,2268,2270,2270,2280,2280,2285,2288,2290,2295,2295,2307,2310,2310,2310,2320,2325,2327,2328,2330,2338,2344,2345,2352,2352,2358,2367,2368,2380,2395,2406,2406,2408,2411,2413,2421,2432,2434,2436,2436,2451,2457,2460,2460,2466,2480,2482,2483,2489,2490,2497,2499,2500,2500,2500,2508,2508,2508,2530,2544,2550,2550,2550,2550,2560,2565,2576,2580,2581,2584,2590,2592,2600,2604,2610,2610,2611,2618,2625,2626,2630,2632,2632,2640,2642,2646,2652,2652,2668,2673,2688,2700,2700,2700,2710,2720,2720,2726,2727,2728,2736,2737,2738,2740,2740,2745,2745,2750,2755,2780,2783,2788,2788,2800,2800,2810,2810,2814,2821,2825,2830,2835,2865,2868,2871,2880,2890,2919,2958,2958,2970,2976,3000,3015,3015,3024,3042,3052,3060,3077,3081,3100,3102,3104,3124,3136,3150,3152,3164,3204,3213,3213,3227,3230,3245,3248,3250,3255,3264,3275,3293,3302,3302,3302,3303,3315,3315,3315,3318,3330,3330,3335,3348,3360,3380,3385,3385,3388,3396,3402,3408,3419,3432,3455,3485,3492,3504,3512,3516,3538,3564,3570,3575,3600,3625,3630,3638,3660,3682,3686,3689,3689,3703,3717,3725,3744,3751,3774,3795,3795,3808,3810,3816,3828,3836,3850,3861,3861,3861,3870,3870,3874,3920,3922,3939,3944,3952,3960,3960,3973,3990,3990,4011,4018,4040,4059,4060,4070,4074,4075,4080,4086,4088,4092,4095,4096,4104,4114,4125,4128,4158,4165,4200,4208,4215,4216,4224,4224,4235,4235,4240,4240,4247,4250,4251,4256,4257,4260,4266,4290,4290,4335,4340,4347,4365,4389,4403,4424,4429,4462,4466,4480,4500,4508,4522,4522,4522,4522,4528,4537,4555,4556,4564,4572,4573,4576,4584,4608,4615,4620,4641,4645,4653,4667,4680,4688,4692,4692,4692,4712,4719,4725,4734,4740,4746,4752,4752,4758,4760,4775,4794,4796,4802,4840,4867,4880,4895,4914,4920,4922,4932,4935,4950,4953,4964,4980,4997,5000,5005,5018,5022,5030,5035,5045,5065,5083,5104,5117,5122,5130,5136,5143,5187,5200,5200,5208,5216,5250,5255,5260,5267,5285,5307,5343,5358,5358,5400,5418,5432,5434,5440,5445,5452,5456,5460,5465,5478,5496,5500,5508,5508,5518,5548,5567,5577,5588,5595,5600,5609,5625,5626,5668,5670,5670,5670,5680,5712,5723,5728,5734,5736,5751,5782,5785,5792,5796,5797,5825,5840,5845,5859,5859,5860,5886,5889,5911,5920,5920,5940,5940,6048,6050,6102,6125,6145,6149,6156,6160,6210,6256,6270,6300,6300,6318,6336,6345,6424,6426,6435,6448,6450,6450,6461,6474,6475,6500,6528,6530,6542,6600,6624,6630,6635,6636,6641,6642,6656,6660,6675,6682,6699,6708,6720,6720,6725,6726,6740,6775,6780,6785,6804,6825,6838,6838,6840,6880,6909,6960,6960,7018,7050,7068,7070,7095,7095,7105,7105,7128,7140,7150,7161,7190,7200,7216,7236,7260,7287,7339,7347,7355,7362,7371,7409,7416,7420,7434,7435,7474,7474,7488,7500,7500,7525,7533,7560,7564,7582,7585,7590,7595,7595,7605,7611,7623,7635,7641,7644,7650,7665,7670,7684,7695,7712,7715,7722,7740,7748,7750,7750,7770,7770,7780,7800,7803,7810,7837,7848,7854,7875,7890,7925,7938,7946,7980,8019,8028,8153,8185,8204,8228,8239,8250,8364,8372,8379,8398,8400,8405,8415,8421,8470,8470,8534,8534,8551,8568,8568,8575,8580,8595,8613,8679,8680,8740,8772,8784,8789,8806,8823,8875,8897,8920,8976,9018,9042,9078,9082,9087,9090,9102,9114,9152,9174,9216,9259,9261,9271,9282,9291,9300,9322,9384,9395,9399,9410,9410,9425,9439,9445,9450,9500,9525,9546,9560,9570,9588,9594,9600,9622,9648,9648,9650,9657,9670,9672,9696,9700,9752,9765,9770,9792,9804,9828,9840,9850,9878,9912,9916,9917,9920,9962,10010,10040,10070,10090,10098,10100,10116,10140,10143,10143,10164,10166,10229,10234,10258,10304,10340,10366,10374,10387,10404,10500,10585,10608,10619,10650,10664,10675,10710,10714,10744,10795,10800,11004,11023,11033,11070,11074,11076,11080,11086,11092,11148,11160,11175,11242,11270,11292,11327,11349,11357,11508,11572,11583,11583,11652,11704,11730,11775,11880,11890,11900,11931,11934,11968,11970,11986,11997,12180,12222,12232,12251,12298,12330,12351,12384,12420,12425,12450,12467,12478,12480,12488,12489,12502,12505,12516,12532,12558,12586,12627,12628,12630,12675,12679,12684,12690,12797,12810,12906,12915,12925,12926,12927,12970,12980,13040,13050,13104,13112,13140,13192,13224,13260,13272,13272,13277,13333,13430,13600,13603,13611,13629,13632,13650,13700,13700,13725,13752,13780,13818,13824,13845,13910,13940,13972,14056,14070,14101,14208,14268,14272,14313,14357,14433,14448,14455,14490,14539,14652,14658,14725,14750,14775,14812,14880,14999,15022,15042,15104,15120,15132,15163,15200,15229,15246,15316,15340,15344,15385,15498,15498,15540,15544,15611,15660,15708,15804,15860,15879,15936,15953,15960,15998,16038,16044,16182,16247,16254,16287,16306,16354,16390,16408,16461,16478,16492,16560,16576,16592,16650,16675,16685,16695,16728,16779,16786,16800,16836,16860,16878,16896,16905,16909,16920,16986,17050,17072,17080,17094,17139,17145,17182,17290,17370,17388,17392,17400,17424,17523,17556,17568,17640,17682,17704,17731,17787,17792,17794,17885,17918,17968,17976,18005,18091,18095,18096,18096,18190,18252,18280,18320,18360,18445,18456,18460,18542,18630,18655,18673,18711,18722,18761,18786,18834,18837,18879,18961,19018,19026,19080,19080,19108,19200,19232,19272,19320,19344,19516,19530,19546,19600,19608,19624,19669,19680,19740,19824,19864,19879,19885,19992,20070,20097,20160,20306,20328,20379,20382,20430,20470,20522,20580,20640,20648,20650,20713,20737,20832,20862,20880,20888,20915,20930,20972,21000,21136,21150,21204,21216,21266,21275,21286,21312,21350,21360,21360,21420,21443,21482,21560,21600,21648,21681,21749,21760,21800,21830,21920,21976,21984,22015,22113,22140,22176,22278,22422,22487,22506,22560,22578,22638,22644,22655,22656,22680,22680,22680,22698,22785,22785,22878,22932,22950,23000,23026,23042,23165,23200,23240,23280,23552,23621,23670,23760,23863,23985,23998,24057,24057,24180,24319,24500,24521,24530,24564,24610,24612,24624,24717,24840,24932,24990,25012,25024,25118,25245,25250,25422,25520,25607,25620,25665,25721,26144,26159,26264,26418,26474,26680,27000,27055,27160,27368,27398,27400,27429,27542,27600,27810,27918,27930,27939,27972,28223,28302,28356,28396,28428,28458,28470,28593,28615,28820,29040,29172,29790,29997,30012,30057,30100,30134,30150,30245,30420,30456,30456,30751,30789,30960,31005,31080,31125,31126,31212,31212,31584,31680,31824,31911,32043,32103,32349,32391,32505,32505,32629,32640,32683,32766,33048,33048,33152,33200,33335,33371,33456,33609,33630,33750,33756,34008,34038,34398,34476,34686,35224,35242,35275,35400,35673,35696,35851,35992,36075,36281,36423,36790,36806,37056,37076,37264,37352,37466,37814,37924,38038,38212,38270,38280,38360,38368,38520,38745,38808,38844,39368,39606,39804,39990,40141,40296,40350,40356,40415,40432,40467,40590,40662,40716,40796,40883,41106,41713,41827,41832,41888,41922,42224,42504,42560,42900,42946,43070,43155,43350,43390,43400,43870,43966,44525,44583,44988,45280,45312,45600,45708,45738,45758,45858,46505,46585,47432,47564,47664,47696,47765,47957,48340,48638,48800,48970,49056,49210,50236,50440,50504,50523,50745,50805,51106,51300,51337,51861,52303,52500,52600,52780,53228,53297,53508,54032,54189,54891,55672,56358,57334,57722,57921,58096,58212,58528,59000,59450,59829,60126,60509,60588,61670,62172,62304,62456,62480,62540,62946,63300,63500,63751,64172,65046,65280,65348,65603,67221,67728,67763,69000,70169,72542,72547,73568,73875,74160,74166,74210,74741,74928,76693,77279,77865,77880,78858,79605,79667,79716,80431,81355,82025]

set_option maxRecDepth 20000 in
def L1 : List ℕ := [83798,84379,86756,89082,90792,91465,92612,93794,95172,96113,96258,98460,98790,99828,100786,103109,105407,107428,107738,110056,111680,112363,114700,115425,116973,119268,121550,123841,126129,128413,130666,132937,135227,137524,138142]

def table : List ℕ := 0 :: (L0 ++ L1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
theorem good_table : Good f 0 table := by
  have ck0 : chk f (sieveW 0 1048576 ds) 0 1048576 0 0 L0 = true := by decide +kernel
  have g0 : Good f 1 L0 :=
    chk_sound f _ 0 1048576 (testBit_sieveW_ds (by norm_num [NMax])) L0 0 0 ck0 hc0
  have ck1 : chk f (sieveW 1048576 795705 ds) 1048576 795705
      3641 82025 L1 = true := by decide +kernel
  have g1 : Good f 3642 L1 :=
    chk_sound f _ 1048576 795705 (testBit_sieveW_ds (by norm_num [NMax]))
      L1 3641 82025 ck1
      (g0.count_eq (i := 3640) (by decide +kernel) (by decide +kernel))
  have gt : Good f 1 (L0 ++ L1) := Good.append g0 g1 (by decide +kernel)
  exact Good.append base0 gt rfl

set_option maxRecDepth 20000 in
theorem table_length : table.length = 3677 := by decide +kernel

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

def packedCounts : ℕ := 0x21b9e864d2103b81d25fe6a7d675ecb178f05dace74791c8ed70b85c00c6dbadb4406b7a1a4da68e919bbf64b1589b2617d181e66027178025ddc573c45b98969c45952562a856fe952e45266d4756501a53dcb4e8bd37644dccd36f54d02930384c0a52ddf4ae5524b048fd521e2486d921b04824d1f6046d8d1b5e448650d88422cd089041a5500433fd10ff003f858faac3e41cf80c3dd10f5e23d130f4103cfe0f3603cb70f0e63b2b0ec5d3ab78e9b53a0e8e67839280e36438bc0e241385e8dff637098d978359acd3ad34c40d104340c4cfec338b0cd7833450cc4f32a54c88932190c7a2319d4c6393156cc54831420c43c300e8bfa02fd28bea02f7f8bcd42ed54ba952e940ba302e730b9482d7e4b5a92cc88b2be2caa8b28c2c880b1002c380afbc2b89caded2aef8ab5e2a620a97e2a558a8932a0f8a7c229e50a64029820a4f028f08a3a028da0a36328bc4a09227ecc9f5c27c309ed627a389e13277c09ddf276909d9e275a09ccd270d89b7c26ad899c825ef0979825d6496782578095d825620957e2551094962509093b62496891e82464090d4243008fc623ed88e47236e48ceb232608c0b22dc08b592292089cb226a8899821df886ac2197884f62136083dc20f58835e20d2482b02096c8237206c081802046081181fff87fab1fe007f751fbe47ef91fa1c7e5d1f59c7d2b1f29c7c501ef007b601e7b079ec1e65879951e5a0791d1e3c078451e07c76f81dbe076d41d89475c61d6d875941d5a4753c1d4b4745e1c7d071701c2506fc71bec46f361bca86f0c1bbb06ec41ba386e3f1b5106d231b4686d0e1b2886bd01ae586b251ac206b061aba06a181a6bc69781a0e0676a19cc86698198bc6620191e4644119050640718ec0634e18a88629d1887861c0186d0619e18590610818234603018090602217fd05fd217f245fb417bfc5e74177e45df9176f85db1174dc5cd0171d85c45170005af016b205aa0169f45a02167c859d81669859941657859011640458aa162605898162605880161fc5874161b858321608057ea15f5c579615c1856a0159f05661157fc55e01576055a01551855281540054f5152c4549015180543814fa853c314eb0537014dc0536614d00532614c6c531214b8052d414a7852901482051ec1470851b3146605190145f851601440450e9142a850a8142805064140a84ff613f384f9e13e6c4f6813d484ec013a044e66138604dad1369c4d98135c04d1c133804cd5132a04c98132404c5a131284c3c12e404b7812d204b2012c004aa412a204a88129484a4a1284449bf126544992125884949124884917123c448df12318486e1207048181203447b811e40476811d30470e11ac046b011abc46ab119544638118c045fe11774458211600457b1150c45281144844e8112804494111cc441010fe043f010fb043da10e28431e10be442f310b1842b810ac0429a1096842181083442091080041ee1077041c41068041921062c4158104dc412d1048c410a1034040c0102c0406c10178404d1006040060ff883fb20fe7c3f7e0fddc3f360fab03ea60f9f83e580f9443e400f81c3df40f6f03d5c0f4b03cfb0f2e03cb40f2283c8a0f0643bf00efb03bd40ee383b7d0ed803b3b0ec703b100ec003ac20eab83a970e88039dc0e6dc399e0e61439420e4f038cb0e26838770e1c038610e05437e90df0037bc0de0037150dbd836e80da5036740d95836150d80035fa0d75035b80d67435840d61035520d500353d0d4ac35230d48034760d05433dd0cf6033d80cf3033a80ce2033540cce033300cbe832f00cad032aa0c9fc327e0c9f432730c9a8320a0c7f431920c63031870c60c31560c55031530c4a8310e0c3d030e40c36430d60c32430c80c30030be0c2cc30a20c22430840c180303f0c0a8300a0bf6c2fc80bef82f940bb742ed20bb082ec00ba782e9b0b9f02e720b9a02dff0b7482db80b6102d3f0b4fc2d340b3d02c5d0b1542c3f0b0702c060afa82ba70ae602b8c0ad502b4e0ad202b440ad082b3e0ac642b0f0abf02a300a8ac29f80a76829d60a6cc29a80a668297b0a5c029590a41028a40a24c28860a1f828640a100281209fe827f509ed827b409e7c279f09e70278409dd0277209da8275609ce0271a09ba826c009af426bc09ae02696099e8267009990264c09900262a0989426180979025e00972025c6096e425b2096c025b0096582580095e825740958825580952825350947024ea0939424df0934424c20930824b7092cc24a8091a824540912c2442090dc242d090ac240008f5823c008e68238e08e08237f08de8237608d48233a08c4022d808b0422ab089dc2266089542250089102224087a021e708694219308610217f085e021780859c21560855821160845820e50837c20d50834020ce082ec20b4082b0203a080bc2024080301ff907f641f5c07d4c1f2c07c281f0207bd41ed207b0c1eae07aa01e9d07a081e7b079e01e64079681e5a079181e46079101e3c078a81e23078801e0f078101df6077c41de2077701dd90774c1dc7076ec1db5076ac1dab076981da1076781d8c076201d6d075941d4c075301d40074c81d320742c1d0a073f01cf8073c41ccb073081cbb072cc1cab071dc1c5c071101c30070801c1606fe41bee06f901bd806f041bc106edc1bb706e781b9c06e281b6a06cc01b3006bf41ae006ae01ab606ad81aa906a501a81069f01a77069501a46069141a40069001a34068ac1a1a0684c1a040680019f2067c419ec067ac19e60678019c80663819820660019640652c194a064f41932064c819300648c191a0646018c90630018ae06270189c061f818700610818100603018050600417ed05f5817a205e80173405cd0172005c80171705c0416fe05b9016e305b8c16d505b4016c105a9416a405a80169905a581677059a0166605980165b059401630058981626058981624057e815f9057a415e00576c15d40572415bf056b0158e056101584055f0157805598155905550155005530154505500153a054e0152a0546014ee053b814df052ec14a50524c148c0521c14820518014580514014500510c141705040140a0500813fd04fc013db04f2413b504eac13a604e78139a04e34138804e14137404d90135904d58134704d10133a04ce0133204c7c131004c0c12e804b0812bc04ae812a704a60129604a40129004a281284049f81275049bc126804950125404950125004920123b048b4122504884120c0481c1200047a011e00477411dc0475011cc0472c11b9046c011aa046a811aa046a8119c046501180045c8116e045341148044cc11250443410fb043d010ef0430810c2042a810a40428410a00426c109a0425c109004240108b0422c1080042001078041dc1070041a01045040f8102004074101204020100003ffc0ffc03fe00ff603fc00feb03fa80fe603f700fdb03f200fb203eac0f9603e580f8503de00f7803dc00f6803d8c0f5203d400f2203c780f1e03c540f1503c540f0a03bf00ef403ba00ee203b800ed303b4c0ebe03a9c0ea003a340e85039dc0e69039a40e66039880e4c038d80e2e038a40e10037dc0df2037b00dd2036f00db8036c00da4036740d7f035a00d5b035400d4a035100d3c034e40d39034d00d20034500d07034080d02033d80cf3033cc0cf30339c0ce6033980ce6033740ccb033000cb7032c80cb0032b40c9e0326c0c8d032340c84031700c50031380c40030d00c20030780c1c030240c0502fd00bec02f880bd002f1c0bc702ee00ba002e680b8e02e380b6702d280b4002cdc0b3402cc40b1302c380b0902c140afe02be80afa02bc00af002b900ae402b7c0adc02b0c0abe02ae40ab902ad00ab402ac80ab102ac00aa802a9c0aa602a800aa002a580a8c02a300a8c02a000a71029b00a5c029700a56029480a50029200a48029180a42029040a3a028cc0a32028c80a2c028a00a20028780a18028540a14028400a050280009f6027d809f6027d809f00278809cc0273009cc0271009c40271009c30270409ba026e409b3026c809b002688099c0267009990264c0984026100982026000975025b4096b025a0096602598095b025300940024fc0936024c00930024a4092802488091a024600917024540910024180906024180903023dc08f7023c808f0023b408e8023a008de0237808dc0235808d60235808ca0232808ca0232808c60231408c0022e008b6022c808a602274089d02250089002238088b02220088802200087f021f8087a021e4087302188085702158084d02130084402110083802080081b0206008180204408100202408090201c080201ff807fc01fe007f001fb807e901fa407e901fa007e601f8007e001f6807d401f4407cc01f2807c501f1007c101ef407bc01ef007bc01ee407b601ecc07b201ec407aa01ea007a801e9807a501e9007a401e8807a001e78079e01e60079801e58079401e48078001dfc077a01de0077801dd0077101dc4076101d68075a01d5c073801cc0071c01c68071a01c40070c01c20070601c0006ef01bac06e401b7806d601b5806d501b5406d401b4406ca01b1806c601afc06bb01ae006b801ad006ae01ab806ae01ab806ae01a80069e01a68069801a4c068b01a200680019e00678019c80672019c80672019c80672019c00665019900663019800660019800658019580654019300648019180645019080640018f0063a018d00632018c40629018a0062501888062001878061a01868061a0186006180185006100182c06090182006070181006040181005fb017e805fa017d005f0017b805ee017ac05ea017a805e80179005dc0177005dc0177005d80173c05cd0173405ca0172805c80171805c10170405bf016f805be016f805be016ec05b7016b005a60169805a60169805a301680059e0166c059801640058d016340588015f80578015e00574015c00570015c0056c015a8056a0158c056201570055a01550055001540054e01534054c01530054b01518054401500053a014e4052f014ac052a0147c051a0146005160145805160145805140144805110143c050f01428050a014280508014200502014040500013ec04fa013e804f8013e004f6013d804f5013b404ec0139804e60139004de0137404da0134404cd0132404c60131804c40131004c20130804c1012f804b4012cc04b3012c804b00129804a40128004a00127c049b01268049901250049201248048e01220048801218048601210048001200047e011f4047a011e8047a011e8046e0119c046701194045f01160045801150045201148044e011280448011200447011140444011100441011000440010f4043c010e00436010d00433010c0042f010b0042c0108c042101084041d01070041b01050041401030040c0102c04080100803fe00ff003f700fd803f600fd403f200fc803f200fc403f100fc003ef00fbc03ee00fb403ea00fa003e800f9c03e500f9003e200f8003e000f8003e000f7803de00f7803de00f6c03db00f6c03d900f6403d900f5803d400f4c03d200f4803d100f4003cf00f3003cb00f2c03cb00f2803ca00f2003c700f1c03c500f1003c200f0003c000f0003c000ef003bb00ee803b800ed803b400ec403b100eb803ad00eb003aa00e8403a100e8003a000e70039b00e60039200e48038f00e3c038d00e34038c00e28038800e20038600e10038300e08038000dfc037e00df0037c00de8037800dd4037100db0036b00dac036900d98036500d90036300d84035c00d5c035700d50035400d28034800d20034400d10034400d08034200d08034100cf0033800cd0033400cc8033000cc0032c00cac032a00c98032400c90032400c84032000c80032000c7c031d00c70031c00c6c031b00c6c031a00c64031800c58031400c44030d00c34030c00c30030c00c30030c00c14030000bf802fd00bf402fa00bdc02f700bd402f500bd002f200bc402ee00bb002ec00ba002e600b9402e400b8c02e200b7802dc00b7002dc00b6802d800b5802d500b4002cc00b3002cb00b2002c400b1002c400b1002c400b0402c100b0402bc00ae802b900ad802b500ad402b500acc02b100abc02ad00ab002a800a9402a500a9002a400a8002a000a6c029a00a60029700a54029500a54029400a40028f00a2c028b00a2c028a00a28028a00a28028900a20028400a04028000a00027f009ec027b009e00278009d80272009c0026f009bc026f009b0026a0099c02660099002630098802620098402600097c025a00968025300948025200938024800900023f008f8023e008f4023d008f4023d008e80236008d40234008c80232008c00230008b8022c0089802260089802260089802250089402240089002240088c022200888022200880022000870021b0086c021b0086802180086002160085002140085002140084c02130084c02110083c020e00838020e00838020e00834020b00828020a00828020a0082802080081c02060081802060081402050081402040081002030080802010080001fe007f801fe007f801fe007f401fb007e801f8007e001f8007dc01f6007d801f4007d001f3007c401f1007c001ee007b801ee007b001eb007ac01eb007a801ea007a401e9007a401e80079c01e70079c01e20078801e20078801e10078401e10078401e00078001e00077c01de0077001dc0077001dc0077001dc0076c01d90076001d80075c01d60075401d40074c01d00074001d00074001ce0073801ce0073801ce0073801ce0073801ce0073401cd0073401cb0072401c90072001c80072001c70071801c60071401c50071401c40071001c40071001c40070c01c20070401c10070401c10070001bf006f801be006f801be006f801bd006f401bd006e801ba006e801b9006e401b7006c801b2006c801b2006c801b0006b401ad006b401ad006b401ab006a001a8006a001a70069c01a70069c01a60069401a50069001a20068401a00068001a000674019d00674019d00670019a00668019a0066401990066401940065001940064c01920064801920064401900064001900063c018d00634018c00630018c006280187006180183005fc017f005f8017e005f8017a005e80178005dc0177005dc0174005cc0172005c80170005c0016f005bc016f005b0016b005a00168005a0016800598016500590016200588016200578015e00574015d00574015c00570015b00564015800560015800558015500554015400550015300548015200548015100540014f0053c014f00538014e00534014b0052c014b00528014a0052801490052401470051c01470051c0147005180146005180145005140145005100144004fc013f004f0013b004e80137004d80136004d80135004d40134004c40131004c40130004c0012d004b4012c004b0012c004b0012c004ac012b004ac012b004ac012b004ac012b004a8012a004a80129004a40129004a40129004a40129004a40129004a40129004a40129004a001270049c01270049c01270049c01270049c01270049c01270049c01260049801250049401250049401250049401250049401250049401250049401250049401240049001240049001240048c01230048c012300488012200488012200488012200484012100484012100484012100480011f00478011d00474011d00470011c00470011b0046c011b0046c011b0046c011b0046c011a00468011a00468011a00468011a00468011a0046801190046401190046401190046401180046001180046001180046001180046001180046001170045c01170045c01170045c01160045801160045801160045801160045401150045001140045001130044c011300448011200448011200448011200448011200448011200448011200448011200444011100440011000440011000440010f0043c010f0043c010f00438010e00438010e00434010d00434010d00434010d00430010b0042c010b0042c010b0042c010b0042c010a00428010a00428010a00428010a00428010a0042401080042001080041c01070041c01070041c01070041c01070041c01070041c01070041c01070041c01070041c01070041c01070041801060041401050041401050041001040041001040041001040040c01030040c01030040c01030040c01030040c01030040c0102004080102004080102004080102004080102004040101004040101004000100003fc00ff003fc00ff003fc00fe003f800fe003f400fd003f000fc003f000fc003ec00fa003e800fa003e800fa003e800fa003e800fa003e800f9003e000f8003e000f8003e000f8003e000f7003dc00f7003d800f6003d800f6003d800f5003d400f5003d400f4003d000f4003cc00f3003cc00f2003c800f2003c800f2003c800f1003c400f1003c400f0003c000f0003c000f0003c000f0003c000ef003bc00ef003bc00ef003bc00ef003bc00ef003bc00ee003b800ee003b800ed003b400ed003b400ec003b000eb003ac00eb003ac00ea003a800e9003a400e9003a400e9003a400e9003a400e8003a000e8003a000e8003a000e8003a000e70039c00e70039c00e50039400e50039400e40039000e40039000e30038c00e30038c00e20038800e10038400e00038000e00037c00df0037c00df0037c00df0037c00df0037800de0037800de0037800dd0037400dd0037400dd0037400dd0037400dd0037400dd0037400dd0037000dc0037000dc0037000db0036c00db0036800da0036800da0036800d90036400d90036400d90036400d90036400d90036400d90036400d90036400d90036400d90036400d90036400d90036400d90036400d90036000d80035c00d70035800d60035800d60035800d60035800d60035800d60035400d50035400d50035000d30034c00d30034800d20034800d20034400d00034000d00033c00cf0033800cd0033400cd0033400cd0033400cd0033400cd0033400cd0033000cc0033000cc0033000cc0033000cc0033000cb0032c00cb0032c00cb0032c00ca0032800ca0032800ca0032800c80032000c80032000c70031c00c70031c00c60031800c50031400c50031400c50031400c50031400c50031400c50031000c40031000c40031000c40030c00c30030c00c30030c00c20030800c20030800c20030800c10030400c10030400c10030400c00030000c00030000c0002fc00bf002fc00bf002fc00bf002fc00be002f800bd002f400bd002f400bd002f400bd002f400bd002f400bd002f400bd002f000bc002f000bb002ec00bb002ec00ba002e800ba002e400b9002e400b9002e400b8002e000b8002dc00b7002dc00b6002d400b5002d400b4002d000b4002d000b4002d000b4002d000b4002d000b4002cc00b3002cc00b3002c400b1002c400b1002c400b1002c000b0002bc00af002bc00af002bc00af002bc00ae002b800ae002b800ae002b400ac002b000ac002b000ac002ac00ab002a800aa002a800aa002a800a9002a400a9002a400a8002a000a8002a000a8002a000a70029c00a70029800a60029400a50029400a50029000a40029000a40028c00a30028c00a20028800a20028800a20028800a10028400a10028000a00028000a000280009f0027c009f00278009e00278009e00278009e00274009d00274009d00270009c00270009c00270009b0026c009b00268009a00268009a00268009a00268009a00268009a0026400990026400970025800960025800960025800960025800960025800960025800960025400950025400950025000940024c009200248009200248009200248009200248009200248009100244009100244009100244009100244009000240008f0023c008f00238008d00234008d00234008d00230008c0022c008b0022c008b0022c008b0022c008a00228008a0022800890022400890022400890022400890022400890021c00870021c00870021c00860021800850021400850021000840021000840021000840021000830020c0083002080082002040081002040081002000080002000080001fc007f001fc007f001fc007f001fc007f001f8007e001f8007e001f8007e001f4007d001f4007d001f4007c001f0007c001f0007c001ec007a001e8007a001e40079001e40079001e40079001e00077001dc0077001dc0076001d80076001d40075001d00073001cc0072001c80072001c80072001c80072001c00070001c0006f001bc006f001b8006e001b0006c001b0006b001ac006a001a8006a001a8006a001a80069001a40069001a40069001a000670019c00670019800660019800660019800650019400650019400650019400650019400650019000640019000640018c00630018c00630018c00630018c00630018800620018400610018400610018400610018400610018400600018000600017c005e00178005e00178005e00174005c00170005c00170005c0016c005b0016c005b0016c005b00168005a0016400590016000580015c00570015c00570015c00560015800560015800550015400540015000540015000540014c00520014800510014400500014000500014000500013c004f0013c004f00138004e00138004d00134004d00134004d00134004c00130004c00130004c0012c004b00128004a0012800490012400490012000480012000480012000480011c00470011c00470011c00460011800460011400450011000440011000440011000430010c00430010c0042001080042001080042001080042001080042001080042001040041001040040000fc003f000f8003e000f8003e000f8003e000f8003e000f8003e000f8003d000f4003d000f4003d000f4003c000ec003b000ec003b000e8003a000e8003a000e8003a000e40038000e00038000e00037000dc0037000d80036000d80036000d80036000d40035000d40035000d40035000d40035000d40035000cc0033000cc0033000cc0032000c80032000c40031000c00030000c0002f000bc002f000bc002f000bc002f000bc002f000bc002f000b8002e000b8002e000b8002e000b8002e000b4002d000b0002c000b0002b000ac002a000a8002a000a8002a000a8002a000a80029000a00028000a00028000a000270009c00270009c00270009800260009800250009400250009400250009400240009000240009000240009000230008c002200088002200088002200088002200088002000080001f0007c001f00078001e00078001e00078001e00078001e00078001e00078001e00074001d00074001c0006c001b0006c001b00068001a0006400190006400180006000180006000180005c00170005800160005800150005400150005400140004c00130004c00120004800120004800120004800110004400100004000100004000100003c000f0003c000f00038000e00038000d00034000c00030000c0002c000b00028000a0002400090002400090002000080002000080001c00060001800060001800050001000040001000040000c0003000080002000040000

def countValue (i : ℕ) : ℕ := (packedCounts >>> (18 * i)) % 262144

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem table_packed : table = unpack 18 3677 packedCounts := by decide +kernel

theorem count_lookup (i : ℕ) (hi : i < 3677) :
    Nat.count Nat.Prime (f i) = countValue i := by
  have h := good_table i (by rw [table_length]; exact hi)
  rw [zero_add, table_packed, unpack_getD 18 3677 packedCounts i hi] at h
  exact h

def packedWitnesses : ℕ := 0xaa10677000d000208950676000300020894067500030002089206740003000208910673000300020c670526005700010e34067200fe00020a820525001800010dcf0524010300010d4c0523009c00010d6c0791002c00040cc30522006b00010e190521018d00010d54052000a000010ceb051f007600010e37051e020400010cbb051d006900010d26051c008700010c0a051b004300010da6051a00de00010dec07f0003c00050a800518001800010c30066e002500020c890517005e00010b3f051600270001094e07ed000200050c080515004300010c58066d002a0002094c07ec000200050cb60513006900010c66078b001600040c2e066b002500020b3d0512002700010d280511008900010d2d0510008b00010cff050f007c00010dca0669008000020c97050e006200010e1e066800d000020d3e050d009300010e11050c018000010dc10784003e00040d4d06fb003500030d67050b00b200010ddf050a011b00010e3308f0003900090e2d0948002c000b0dc00781003e00040d2c0508008c0001094607e900020005094507e8000200050ac80507001d00010dd10506010a00010e0a066500b900020b3606f8000d00030e29077e007800040e32050401fd00010d82077d003100040dbe050300f900010c440502005000010c1b0501004700010ce30500007700010e1704ff019200010c4a04fe005200010ded04fd013400010e4e0834007e00060d6204fc00ab00010d4404fb009800010d480661004e00020ce004f9007700010df904f80149000109e304f7001000010ac304f6001d00010dba04f500f900010c4104f4005000010ba60776000d00040c7304f3005d00010d5304f200a500010deb04f1013400010d2f04f0009000010dbf065e007e00020d3504ee009200010bea065d002000020e3a04ed022f00010d81065b006300020dbd065a007e00020dde04ec012100010b5504eb002b00010c740659002f00020ba3076e000d00040cc504e9007000010dee04e8013900010d8f08e1001700090e3604e602140001094007e0000200050ba0076c000d00040d7d076b003100040e3e04e4026600010e2104e301bb00010bf004e2004200010b9e076a000d00040dfd04e0015500010b0504df002400010ca20657003400020b7706ed001000030c6206ec001e00030be6065500200002093c07dd000200050d990654006e00020c700653002f00020e0d04dd018600010c6104dc005a00010d4504db009c00010bc604da003900010d7904d900c100010cc706eb002600030a3604d8001500010b1f06ea000d00030e1d08b3003600080cfa0650004000020e5c04d703d4000109a504d6000d00010d0a04d5008500010d2207d9001c00050cb404d4006e00010dc3064e008200020d8808d0001700090c1d064d002500020bb204d3003700010c8c090a000a000a0c8b0909000a000a0e5104d2032b00010df704d1015000010b3a04d0002900010df1064a00a500020ab204cf001d000109db04ce001000010bd804cd003e00010b730649001800020e13075b006800040e2f04cc020b00010b9b04cb003500010cbd04ca007100010daa06470079000209d904c9001000010d590646005700020b710645001800020c170644002500020de50643009c00020b3404c8002900010ddb04c7012800010c430641002a00020da304c600ec00010c4204c5005400010e2a064000fe00020d7a04c400c800010d4306e2003500030d9704c300de00010c1204c2004900010e1b08a8003600080e4704c102c000010e2b04c001fe00010dcc06e0005c00030e03063e00b800020df30866003000070d6f04be00c100010c5706df001e00030d0b04bd008900010d0f04bc008b00010cd004bb007800010bb804ba003900010c1804b9004b00010d3a063c004e00020cc204b8007400010c8304b7006500010dd30639008f00020a2504b600150001099b04b5000d00010d850638006900020dce04b4011900010db004b300fb00010cc604b2007600010d4e04b100ac00010a2304b0001500010d2304af009100010c0f063600250002099804ad000d00010c9a04ac006b00010d9a09020017000a0c6804ab00600001092407c9000200050a7b04aa001a00010db40753004000040d5f04a900b600010b1006da000d00030bf504a7004600010b670632001800020cf004a6008400010e0504a5018200010e15089c003600080d5c04a400b60001099404a3000d00010b650631001800020c9f04a2006d00010b8104a1003400010e24085a004500070b640630001800020c3a062f002a00020bf804a0004800010ddc06d70066000307c7049f0004000107c6049e000400010ca5049d006f00010dc8049c011900010abc049b001f00010dbb049a010e00010e1406d4009100030dda0499013100010c39062c002a00020a1f0498001500010a730497001a00010bd907c5000d00050e0f074d0069000409920496000d00010da1062b007900020d040495008b00010d51049400b200010be50493004400010a710492001a00010e40049102a20001098f0490000d00010d6b0628006300020dac0627008000020b79048f003400010c2f048e005300010b4f048d002d00010cfe062500450002084e062400030002084d06230003000207bf048a000400010dcb0489011e00010de00488013b00010e00048701760001084b06210003000208480620000300020c4806cf001e00030b87061f001b00020847061e000300020e22048501e50001091207bb000200050bf20484004800010d010483008c00010da7048200fd000107b80481000400010de70480014c00010d39047f00a300010985047e000d00010dfa047d017000010e310741008e000407b6047c000400010bcf061a002000020c04073f001300040cd706ca002b00030d290619004e000207b5047b000400010982047a000d00010d55047900b900010cb30478007700010cde073d002100040af70477002600010ce404760086000107b304750004000108440618000300020843061700030002084206160003000208410615000300020dbc0472011800010da00614007c000207b104710004000108400612000300020d3b0611005300020d0606c7003000030af10470002600010d33046f00a3000107af046e0004000107ae046d000400010cf8046c008c00010e12073a007000040d5b046b00bf00010b7a046a003600010c4d060f002f00020c6f0469006800010e07046801a200010d50046700b900010d57046600bd00010bc40465003f00010bf30464004a00010db60463011400010cb00932000a000c0c760462006a00010b500461002f00010def0460016100010e38045f026300010bf7073600130004097a045e000d00010ae8045d002600010c96045c007100010bef060a002500020a5f045b001a00010b6c045a003400010e44045902e100010cd506060042000209770458000d00010e1c045701db00010d3807f6001c00060d6e06c10046000307a90455000400010d6d045400d100010de30a2a000e00180cb50452007b00010b4c0451002f00010d27045000a000010b00044f002800010d80044e00e200010df2060300b800020a77044d001c000109dc044c001200010bec0601002500020dfc044b018200010b53044a0031000109040449000a00010a240448001700010d63044700c800010da90446010b00010c6c0445006a000107a704440004000107a60443000400010d7f044200e200010bb90441003f00010cb10440007b00010c64043f006800010e26087a004500080c33043d005900010d2e043c00a600010b72043b003600010d7c06ba004b00030e0e043a01c1000107a4043900040001083305fb00030002083205f9000300020d3d06b9003a00030df006b8007c00030c780437006e00010bca0436004300010cda05f7004500020c8d04350072000109000434000a00010d8a043300ed0001082e05f5000300020d47043200b700010e4205f4017700020d98043100fe00010d8e06b5005000030b4a05f10018000208fe0430000a00010de206b4007300030a20042e001700010b4805ef001800020db9042d012500010b95042c003c00010cba042b008000010d87042a00ec00010c6e0429006d00010cdc0428008c00010c540427006500010c8705eb003900020cb80426008000010cbe0425008200010ac60424002300010d1a06b1003500030a1c0423001700010c5104220065000109cd04210012000108f70420000a00010cf9041f009500010df4041e018000010d1d041d00a100010d3605e80057000209ca041c0012000109c8041b001200010c980727001e000408f6041a000a00010cb70419008100010df60418018500010c930417007700010dc90416013900010bed07e4000d00060bb50796000d00050795041400040001082405e000030002082305df000300020bb40793000d00050b630413003600010b3905dd001800020b930412003d0001095d0411000d0001095b0410000d0001082105da000300020ced040f009400010e1a040e01f200010bac05d9002000020cf1097d000a000f0d91040d00fa00010ae4040c002800010e0805d600e20002078f040b00040001078e040a000400010e0c040901ce00010cd20956000a000e0d4005d3005c00020ae2040800280001081e05d1000300020ba10407003f000108e9078c000200050e0b040601cc00010a9c0405002100010bb00404004100010788040300040001078704020004000107860401000400010c910400007900010dd703ff015200010c8f06a4002800030a9803fe002100010c7e03fd007500010c3e03fc006200010b5903fb003600010b9903fa003f00010db703f9012f00010dae05cc009200020da507d6002f00060cad092f000a000d0ace03f8002600010c8603f7007700010d83077e003100050cac092d000a000d08de077c000200050ca103f5007f00010c7903f4007500010d6803f300e100010c8203f2007700010b9d0716001000040c6a03f1007100010e0203f001af00010bbd05c90022000208da077a0002000508d907790002000508d60778000200050bba05c70022000209ea03ee0015000108d507760002000508d407750002000508d30774000200050c6305c6003800020acc03ed002600010b5603ec003600010c9003eb007b00010de403ea017800010b1603e9002f00010be907710010000508cf07700002000508ce076f000200050b8c03e8003f00010c0903e7005700010bda03e6004c00010e4609c7002a00140c7d0709001e00040be203e5004e00010d5e069a004800030ddd03e4016b00010ce103e3009800010d7b03e200f400010c0b05c5002c00020b9a03e1004100010ce605c3004d00020be007cb000d0006076703df00040001076403de000400010baa03dd004300010db30699006600030b9603dc00410001076303db000400010c1503da005b00010e010698009300030da403d9012200010d890697005600030b1d03d8003100010d0003d700a300010dff03d601b4000108c903d5000a000108c803d4000a00010c3c03d3006500010b6603d2003a00010d6505be007100020a4603d1001c00010a4403d0001c00010d460692004300030bbf03cf004700010c6503ce007400010c2503cd005f00010b1903cc0031000109b303cb001200010bdb03ca004e00010c5903c9007000010c7c03c8007b00010cea03c7009e00010b0703c6002f0001075903c5000400010cf605ba005100020db503c3013900010c6e069000280003093a03c2000d00010de803c1018900010c6003c0007300010ba405b9002200020d6903bf00ed00010abe03be002600010dad03bd013500010b7c03bc003f00010ce503bb009e00010c5f03ba007300010d4b03b900d10001093603b8000d00010cef05b5005100020d5605b4006e00020d7005b3007900020da803b7012f00010b0403b6002f00010a8103b5002100010c9503b4008300010ca803b3008900010bdc0756001000050c0e05b1002e00020dcd03b2015f00010dd903b1017200010c6905b0003c00020d3703b000c200010c9e03af008700010cae0930000a000e0bb6068d001800030c0007f7000d00070ca603ad008a00010aed03ac002d00010d5d03ab00e300010d9c06f4004900040ce2096b000a00100e2805ae014200020a1d03a9001a00010ba803a8004600010d5805ad00700002092c03a7000d00010d9b068b006100030e2003a6023b00010cdd03a5009f00010a1803a4001a00010b2405ac001a0002092a03a3000d00010dc206ef005500040a6103a2001f00010bd703a1005100010cf707af001c00060ca90927000a000e0b1303a0003200010ad7039f002b00010cd8039e009e00010bc1039d004b00010b2005a9001a00020dc705a700b000020c3f039b006c00010b76039a004000010b1e05a5001a00020d52039900df000108bd074c0002000508bc074b000200050b520398003900010c2a0397006700010e2c05a4014c00020d32039600c600010c3805a2003500020ccd0395009b00010cd60394009f00010b1b05a1001a00020d0c039300b4000108bb0748000200050d49039200d800010c5c06e6001e00040c1005a0003000020d9f059f009800020c3d0391006d00010d750390010300010d12038f00b7000108b807440002000509ce038e0015000109cc038d001500010de9038c01a2000108b70742000200050cc80687003400030b5c038b003d00010cf406e5002b00040d8d0389011a00010c6b0685002a00030dc60388016300010cce0387009e00010b6a0683001500030c710386008100010bf10385005b00010d960384012600010bc50383004e00010b15059a001a00020bc90382005000010d64038100f400010dd208fb001d000d0a6a0380002100010bc2037f004e00010e16037e023600010b600597001f00020c7707a3001600060d41037d00d500010a890595001200020b5d0594001f00020cf507e3001900070b37037c003800010b5b0593001f00020d60037a00f100010ccc094f000a00100a680379002100010c800378008700010d930377012600010aae0376002800010e060375020900010d1f05910060000208b10737000200050b6d0374004100010c7507de001300070b2e0373003800010b750372004300010ca00371009100010d4a037000e100010cc9036f00a100010dc4036e016a00010d1b06790040000308ac073400020005099d036d001200010733036c0004000108ab0732000200050ac2036b002a00010cf2036a00b200010cbc0369009c00010ba50368004b00010c460367007500010b110366003500010a370365001e00010d3f0799002400060c1c0817000d00080caf036300990001081603620007000108130361000700010b2f0360003900010d31035f00d200010dd5035e018900010d19035d00c200010c1a0810000d000809f0035c0019000108a0072f0002000507d10588000300020c35035b007000010d940671006500030a95035a0027000107cf05870003000207cd0586000300020cee097b000a00120b270358003900010c320585003800020a850357002500010cec035600b300010ca40355009700010d95066c006700030db20354015e00010d34035300d600010c370352007200010dd60351019400010e4b03500430000109eb034f001900010caa034e009a00010bcb034d005500010c2d034c007000010c36034b007200010d10034a00c400010c520584003f00020cc0034900a300010c9b072b001e00050ab00583001500020baf0347004f00010c6d034600890001072a03450004000107290344000400010dfb034301f200010d7406c8004600040c450342007900010d050662004000030c8805820048000207280341000400010aac0581001500020a090340001c00010898033f000a00010d1807fd001900080d1507fc001900080b80033e004900010bbb033d005200010dd806c6006900040d76057f008e00020c0c033c006900010a220722000600050d7e0772003100060cd4033a00ae00010bd60339005b00010c160338006c00010db8057e00bb00020c4c0658002a00030b5e0337004300010d21033600cf00010d03057c006100020c7a057b00480002088f0720000200050b2c0335003c00010c070334006900010d2a033300d800010cab06c000280004071f033200040001071e0331000400010b4c065200150003088d071d000200050aa2032f002a00010ae5032e003300010a5a032d00230001071c032c000400010c23032b007100010d78032a012300010ab30329002c00010b8a0328004d00010c020578003500020a170327001e000108880326000a000108870719000200050d860325013400010af30324003500010c400577003e00020c4f0322008300010ccb07f3001600080ca30920000a001008850717000200050b420648001500030b0d03210039000108840715000200050ca70645003600030a11031f001e00010cb9031e00a900010b3e0642001500030bb7031c005500010b09031b0039000108810713000200050bce07b0000d00070712031a0004000107100319000400010bbc0574002b00020b450318004000010d8b0317013f0001087e070e00020005070d031600040001070c0315000400010ccf0952000a00120c27031400750001087d0708000200050d0d031300d10001087c07070002000507060311000400010b330637001500030d6107ad002700070d770310012c00010bab030f005400010d13030e00d400010704030d000400010c8e030c009c000109ba030b001700010879030a000a00010bd506ac001800040d770309012e00010dd0030801ae00010c4b0307008500010b830306004f000109b80305001700010a4203040023000108760303000a00010cfc030200cb00010bb30630001d0003087407020002000508720701000200050d1c030000da0001087102ff000a00010a9d02fe002c0001070002fd0004000106fe02fc0004000106fc02fb000400010da206a6005b00040a3e02fa00230001086e02f9000a00010c2102f8007700010d9202f7015000010c5302f6008b00010d9d02f5016600010bbe02f4005a0001086b02f3000a00010c2b0567003e00020a480566001200020bd106a4001800040cd302f100bd00010c9202f000a300010ce90973000a00140b170562001f000207d702ef0007000106fa02ee000400010bd006a3001800040beb056100350002086506f7000200050b8202ed005100010a5002ec0025000107d302eb000700010af502ea00390001086306f6000200050d84061b006e00030bcc055f003000020a4f02e7002500010dab08ea001a000f07d002e60007000107ce02e5000700010c1302e4007600010a6602e300270001085e06f300020005085d06f2000200050d9002e1015800010b1c02e00040000106f102df00040001085b06f0000200050d0e055b006f00020d0802de00da00010b0f055a001f000207cc02dd000700010cfd0610004700030acd0558001a00020c5d02dc009400010ab102db003000010d2b0557007800020a7c0792000600070d1702da00e200010cca0554006000020a6e02d9002900010ac102d800320001097c02d7001400010d1602d600e300010b2902d50043000109da02d4001b0001085106e900020005085006e800020005097902d300140001084f06e7000200050b78054f002900020c550605003100030b9802d10058000108fc02d0000f00010abd02cf003200010b0a0604001500030c2602ce007f00010d66054c009b00020a1e02cd002200010cdf054b0067000208f902cc000f00010a72077f000600070b070600001500030b7f02cb005400010de6054a0105000209d302ca001b00010acf07f4000600090aca0548001a00020c5e02c9009900010b030546001f0002096d02c7001400010a1402c6002200010ac702c5003400010d2502c400f300010d3c02c30104000108f102c2000f00010a32072d000600060b490544002400020ac40543001a00020a2f0542001200020ce702c100d600010b7002c0005200010c3102bf008700010ba902be005d00010aeb081c0006000a0d07068e003900040c0502bd007a00010c5b02bc009a000109b202bb00190001083c06dc0002000507b502ba000700010a8b053d001700020d0902b800e700010bfe02b7007a0001083b06d9000200050a88053c0017000209b102b5001900010b8f053b002d000209e7053a000f00020bdd02b3006d000108e302b2000f0001083806d6000200050afe05e6001500030ae608180006000a0b1302b1004300010d7302b0015200010cbf05e30042000308dd02af000f00010bfc02ae007b00010ab502ad003400010c94090f000a00120afb05dc001500030b1802ac004500010ae3080e0006000a0be1075a001000070cd102ab00d100010bad02aa006100010b060536002100020ae0080b0006000a0c1107ab001000080af802a8003f00010ba70689001800040c2c02a7008b00010d1402a600f400010cf30688003900040a9c02a5003200010c8502a400b1000109df06ce000600050b9202a2005d0001083006cd00020005082f06cc000200050d3002a0010c00010bcd029f006b000109a10684000600040b68029e005400010bff029d007f000109de06c9000600050ce8029c00e2000109a7029b001900010c84029a00b300010daf029901b9000108ca0298000f00010d4f0532009900020a510752000600070c8a0531005b00020b6f02960057000107a2029500070001099f0680000600040b40052f00260002099e067f000600040d6a0293015600010ad507fb0006000a09470292001400010d20067d004000040df80a56000e002c099a067c000600040ad10290003b000106c4028f000400010a49074e000600070999067a0006000409d706c300060005079f028b0007000109d606c20006000509d5028a001e000106c1028900040001079d028800070001079c028700070001081f0286000a00010a6c052a0017000209810285001700010b44086f0006000d06bf02840004000106be0283000400010a7e0797000600080aa907c8000600090a7d0794000600080c9a028100c3000109d206bd000600050aa705bd0012000309d006bc000600050ac0027f003900010be805bc0029000309900671000600040790027e00070001098e0670000600040b5a0519002b0002081a06b7000200050a76027d003000010c2407c4001000090be70514003e0002078b027c000700010a000512001200020c2207c2001000090b0b027b0048000109870668000600040785027a0007000107830279000700010b2d0278004e00010b6b0509002d00020a620508001700020a9e07bd000600090a6f027600300001099702750019000109960274001900010a9a07ba0006000909c306ae00060005081206ad0002000509c104fd000f00020a160271002700010aa302700037000109f806f5000600060afd026f0046000106ab026e000400010adf080c0006000b0a5804f1001700020aa604ef001c00020773026d00070001080906aa000200050bb104ec003600020a4e05ab000f0003090305aa000600030b4e026b00540001080806a9000200050d2404e5008b0002080606a8000200050b9704e10034000208ff05a80006000308b50269000f00010d710268017b0001076602670007000109d40266002000010975065100060004098602640019000108fa05a30006000307ff06a5000200050cc1026200e200010a9007ac000600090971064f00060004091b026000140001075e025f0007000106a2025e000400010a8d07a800060009096f064a000600040afa08220006000c0b89025b006700010c28025a009b00010ba2059e0024000307f906a0000200050af908200006000c09ec06e4000600060a6b0258003200010a4704c60017000207f8069d0002000508a90257000f00010c56025600b4000108ed0599000600030c3b0598003700030967063d00060004097e02540019000108a50253000f000109e906de000600060966063c000600040963063a000600040a540757000600080aea0638001200040d190250011c00010b41024f0056000108e60592000600030c49024e00b000010974024d0019000108e2058e000600030753024c00070001089e024b000f000107f20696000200050b2804a5002a000207f006950002000507ef06940002000507ee0693000200050bdf024a008400010a7f079b0006000907eb0691000200050be4049d00430002095c062d000600040c0d0248009700010d110247012000010935024600160001093302450016000107ea0690000200050ad20244004400010cc407e70016000b0b4602430059000109310242001600010b5f0241006100010c9907c10016000a0953048b000c00020c5a0489005f00020c2007be0010000a0bd402400084000109500486000c00020b26023f005600010745023e000700010893023d000f00010890023c000f00010ad6023b004700010adf023a004900010a8c0239003a00010a230238002d000109830237001b00010b130236005300010b2502350057000109220234001600010b3c086a0006000f094a0473000c00020a4d0472001900020c1f023200a300010c9d023100e400010bde0230008900010bae022f007800010af0022e004d00010b4b0580001f00030c34022d00ae00010c060468004e00020944060d00060004068a022c000400010739022b000700010a4304610019000208830229000f00010abf0228004300010943060b000600040a750227003800010bc30226008000010adb0225004b00010a8e0456001e000209410455000c000209ed04530014000209150224001600010aa50223004000010a130222002d00010c7b022100db00010b040220005300010b4d087b000600100910021f001600010bc8021e008500010a60075e000600090993021c001d00010cfb05fd004900040bee021b0098000109cb0576000c00030bd20219008900010a3b0438001900020cd90218011400010add0217004d00010bfa0216009f000108be05750006000308730215000f00010a940214003f0001067e021300040001093405f0000600040a96042e0020000208e002120014000109b5021100220001080c0429000600020b9108c4000600140ada0210004d000108b9057200060003072a020f000700010bf6020e00a000010a86020d003d000109a6020c00200001092b05e7000600040678020b000400010c290828000d000e092905e4000600040725020a00070001072402090007000107230208000700010c19020700ad000109bc056d000c00030a780410001e00020923040f000c00020721020500070001091f05d8000600040a59020400380001091e05d5000600040ae90203005300010c810569004e0003091d0407000c0002091c05cf000600040a260404001900020bfb020200a7000109fd0201002d000108ad05650006000309fc0564000f00030a0c01ff002f0001091a03f9000c00020a9201fe004200010a2d01fd00330001091903f6000c00020c0101fc00ab0001091703f4000c0002091601fb0018000108a705600006000307f501fa000c0001091403ef000c00020b8e08c2000600150b54088e0006001208a1055d0006000309d803ed00140002096801f9001d000108f301f80016000109f5055c000f0003090d03e8000c00020b3b03e6003300020ad301f600500001088601f50011000108ed01f400160001089d0556000600030af603e0002c00020b9c01f3008400010aff0652001200050a8701f1004200010ab703da002500020b7b03d9003e00020a3001f000350001089a0550000600030b0e01ef005f00010afc08250006000f0a0b01ed00310001095e01ec001d00010c4701eb00d500010a2801ea0035000109dd01e9002a000109ff05bb000c00040bd301e8009c00010ad803c4002a0002095701e7001d000109c601e6002800010b6901e5007700010af2063f001200050b8d08c30006001608d201e4001600010a5505b6000f00040b210855000600110af401e3005b00010b3101e2006900010a0201e1003100010bfd01e000b50001088c0541000600030c500540004b00030aef01df005b00010a8f03ae002300020b1a084c00060011095f03aa000f000208cc01dd001600010b0803a8003100020a1c01dc00350001095903a6000f00020a7401db00420001094901da001d00010cb201d90120000108c601d8001600010aa801d7004c00010b8501d60086000109c901d5002a000109f205a6000c00040ae1062a001200050a4c01d4003d00010b2b0398003600020aaf01d2004e000109b901d1002800010adc01d0005a0001077b062200020005085c01cf001100010c1e01ce00c800010777061d000200050bc701cd009d00010a2e01cc00390001085901cb001100010b0c08390006001109a00534000c000308770533000600030b5801ca007900010ade059b0017000408e80384000c0002099c059a000900040769061500020005076806130002000508e3037e000c0002097001c70021000109e80595000c00040b8801c5008c000108df037b000c0002086c052e0006000309b003780014000208dc0376000c0002090c052d000900030b7e01c3008a00010a8a03730025000209ef0371001900020a6401c2004300010b2a01c1007100010b8b08c1000600180ab601c0005300010a35058b000f000409910529000c000307b703660006000209c4036400160002098b0527000c00030b12083e000600120b6201be0082000108fd01bd001a0001099501bc002500010b3201bb00740001087801ba00130001075405fc00020005096a0359001100020c720517005b000309be01b8002c00010a4501b700410001095a01b6002100010853050f000600030a70034f002400020bf405ee002700050ab8034b002b00020b3801b300770001075005eb00020005074f05ea000200050ab901b20057000108490343000900020c140342006a00020be301b100ba00010a5701b000450001074a05e500020005083101af00110001074905e1000200050b6e01ae008c0001074705de00020005074605db0002000508f804ea000900030a1904e700140003074305d7000200050a1504e300140003074005d400020005073e05d20002000508bf01ad00180001083d03300009000207a101ab000c00010a0d01aa003b00010aba05ce0012000508ee04d5000900030a6d05cd000f0005083a032600090002096001a900230001079e032300060002085201a7001300010b0101a6006e00010a3f032100220002079a0320000600020798031e00060002081f01a500110001093f01a4002100010836031a0009000209c201a30030000108e004bf0009000309f601a2003900010b4301a100810001078d01a0000c00010a2103120020000208db04b4000900030a0504b1001400030a6504ae001900030b47019f0083000106db056f00020004082d0309000900020a830307002900020c7f056e004d00040a5d05bf000f0005082b03010009000206d7056c0002000406d5056a000200040a5b049a001900030a3402fb002200020984019b0028000109e002f8001b00020b57019a008e0001088201990016000109fb05b8000c00050a7a02f200290002094d0563000900040a2b0198004400010b7408b60006001a09620197002600010a2702ed00220002076502eb00060002081d02e900090002076202e800060002089f0195001800010a060194003f00010802019300110001092c02e200110002075d0191000c0001075c0190000c0001081b02de000900020918018f002100010a0e018e004100010870018d0016000109af0555000c000405a5018c000400010b9408c50006001d08d8018b001d00010a3d018a004a000109ad0551000c00040a9b02d2002f000209a80189002f0001093b054e000900040ad006040012000608cd0187001d000108640186001600010965018500280001059c0184000400010a070183004200010b2201820088000108cb0181001d0001085f0180001600010ad402c4003800020b23017f008900010976017e002a00010b7d017d00ab00010989017c002c00010858017b001600010a03042f001600030abb02bc003400020d02017901c600010a0a02b90022000207e601780011000106b0053c0002000406af053b00020004098c058c0009000509e50177003d00010b510176009800010a1201750047000109800174002c000109a3017300300001089b0172001a000106f9058900020005090702ab00110002073b02a90006000209ab040a001100030ad90171007700010bc005d0002200060b1402a5004500020a5e02a3002b0002073802a1000600020a69016f005800010804016e001300010a0f06820009000809b6016d003600010ab4016c006c00010939016b00270001073102970006000209ee016a0042000107fd0169001300010aad0168006b00010a970167006700010826016600150001072e0291000600020a390165005100010a99028d0034000207e5028b000900020b30028a004c0002096e0164002d0001081f01630015000109810162002f000109a203d90011000308ef028200110002075f0161000e00010a0105be000c000608ec0280001100020a3303cd001b000307f1015f001300010a93015e006900010958027d001600020978015d002f00010988015c0031000109f90669000900080a0803ba0019000309f7027800240002095202770016000206b3015b000900010905015a0025000108d702730011000208960159001c00010b3504fa0028000408d1026f00110002087f03a900090003097f01570031000106aa01560009000107e10155001300010b86015400c9000108f203a0000c000309f1026a002400020a1b015300510001080301520015000107110265000600020aaa0263003a00020a530151005e0001070a0261000600020a7901500067000107c3025d0009000206a1014f0009000108e504cc00090004086d038a000900030703025900060002069e014d00090001069c014c00090001092e014b002b00010899014a001e00010ac505e20012000706fd02520006000209f40251002600020a9101490071000108750148001c000109ac0552000c00050b61024c0060000209720147003300010b9f014600df0001069301450009000109fe0249002800020b020144009a000108680248000e000207300143000e00010690014200090001068f01410009000109080140002900010b8405c8001f0007066f0489000200040964013f0033000106ee023f000600020acb013d008800010928013c002d00010aec013b009800010a4b053e0014000508570235000e0002066304740002000409f30233002800020a040231002a000208ba0138002300010660046b00020004065f046800020004065c04640002000406e1022a0006000209e102280026000209d1057c000c00060951013700330001065604550002000406520451000200040aee0135009e00010a1006860009000a0a2c013400600001064c044300020004083f0133001c000109ae021a0021000206480438000200040a4001320067000108620131001e000106d302140006000207100130000e000109bf05ed000900080a3c012f006700010aab012e0087000109cf012d004b00010705012c000e000109fa041c00160004063504190002000406330415000200040925012b0031000109bb05dc0009000807bc012900150001062e040d000200040a3a01280069000108460127001e000106290406000200040b62012600dd00010869012500200001082a01ff000e000206660124000900010664012300090001061c03f400020004094b012200370001096c0121003b00010a5c012000750001065e011f0009000108ae011e002600010937011d003500010a41011c00700001060f03e3000200040c0303e0005800040837011b001e0001060c03da0002000406e8011a000e0001098d0119004100010ac901ed004e00020a6301eb003d0002060203ca00020004060003c60002000407a001180015000109550117003b00010a6704c10019000505fa03b8000200040a3101e300370002080d01e1000e000205f303b10002000406dd0113000e0001091101de001a00020634011200090001089701110026000109a4011000480001078a010f00150001080001d7000e0002093802af00130003062a010d0009000109b7010c0050000108e7010b0030000106d0010a000e000109e60109005e00010a520108007e0001092101cb001c000208eb01070031000108190106001e000107d50105001a0001088901040027000109aa01c80027000209c5010300570001078901c4000b0002082701020020000108a40291000e000309c0028e001d0003060801010009000105c4036d0002000405c1036a0002000407580100001500010a4a00ff0082000105ff00fe00090001076d01bc000b0002093d00fd003e000107fa00fc001e000105f600fb0009000105f400fa00090001076001b5000b0002086000f90026000105b203480002000408c000f80030000105af0342000200040a9f00f700a600010a1a00f60078000107fb00f5001f0001084500f400250001086100f300270001054900f200060001096902690018000307db00f0001d000108800263000e000306ff00ef0012000107b900ee001b000108a301a80017000207fa01a600100002059d0320000200040a3800ed0086000106cb00ec00100001069b00eb000e0001081400ea00220001098a00e90050000105c200e8000900010961019f00250002058d03090002000409b400e6005e0001090e00e5003f00010aa400e400b50001082900e30025000109bd05ec0009000b095400e2004a0001053000e100060001082c01980013000206e300e000120001061c00df000b00010aa003ae0025000508c70194001c0002052b00de0006000109e400dd00720001084a018f00150002077500dc001a00010640018c00060002080700db0024000108e400da003c0001063b018900060002081100d900250001060200d8000b0001050500d700060001050000d60006000107d800d500210001094e00d4004e0001092600d300480001090b00d200440001071a00d10016000104de00d000060001057002b60002000405e900cf000b0001093e00ce004d0001079500cd001d0001090100cc00430001056b02ab0002000405d500cb000b000109a9017000330002056802a300020004078200ca001d000106b600c90012000107c001fc000b000306da00c800140001055e029400020004068c00c7001000010a8400c600c30001085401f6001000030556028a00020004055302860002000405c000c2000b0001079400c1001f000108af00c0003b000107da00bf00250001080100be0029000105b900bd000b000105b700bc000b0001070b00bb00180001076100ba001e0001053f02720002000408b000b8003d000109060157002600020539026c00020004088a00b700390001080500b6002b000108b401d30015000308aa00b4003e0001088b00b3003a00010535025c0002000408a2014e001f000206af00b20014000108b200b100400001059600b0000b000107b400af0025000107ca00ae00270001052c024c0002000406fa00ac00190001071b00ab001b00010a2901bf003c000306d200aa00170001054500a90009000107fe00a8002e0001070f00a7001b0001064400a600100001078100a50023000106bb0139000b0002058200a3000b0001075501af000b000306d100a20018000103c600a100060001078000a000240001057a009f000b00010579009e000b000108f5021d0015000407d4021a000b00040751009c0022000104c402140002000404bf021200020004080a009b0033000107d2009a002d0001063500990011000104a4020800020004020600980003000108f400970058000107dc0096002f0001048c0200000200040726009500200001058f0094000d0001086700930042000107b20092002c0001058a0091000d00010634009000120001046201f20002000407e2011a00190002085602d0000b00060584008e000d00010344008d00060001073901160012000205f8008b0011000105f3008a0011000108150089003a00010330008800060001041b01d900020004072c010e00120002067b00870016000106a70086001a0001031800850006000105730084000d000108a600830054000107aa008200300001066a00810016000102fd0080000600010913007f00710001058b007e000f0001071400ff001200020681007d0018000106c5007c001e000107df007b0039000106d801b4000800040942007a00810001080f007900410001054d0078000d000107a500770033000102c8007600060001073c0075002b000102be01500002000302ba00730006000102b400720006000102b100710006000105710070000f00010590006f00110001064e014600080003029f006d0006000105cb006c001400010609006b001600010485006a000b0001028c006900060001034501920002000405590068000f0001033b018c0002000405ca00670015000101880066000300010328006500080001073500d500180002031d017d000200040317017a000200040266006400060001083500ce002b000205fe012a0008000305d500630017000105f2012600080003025000620006000104a80061000d000106b2006000250001071800c50018000203dd005f000b0001023e005e000600010237005d000600010547005c00110001060e005b001b0001057d00b9000a000202b6005a0008000102b100590008000105da0058001a000103e40057000c0001014e0056000300010667005500210001060f0054001d0001069f00ad00140002053700530012000104440052000e0001064b005100210001060701b50005000604bf00a40008000201ee00f600020003026b004f000800010136004e0003000102dd004d000a000102d7004c000a00010255004b000800010626004a0022000101cd00490006000101c900480006000101c600e100020003023c004700080001042d00920008000203e30045000f000105f6008f0011000201b300d800020003021a00440008000101140043000300010111004200030001039c00cd0005000301a500cb000200030107004100030001019e00c800020003019d00c600020003057a0040001d0001019600c00002000300fa003f0003000100f8003e0003000100f5003d00030001043e00f10005000401ce003c0008000100ed003b0003000101c400e900020004040500e600050004032f006c00080002013e00390005000102b60038000e0001016000a20002000301ac0037000800010158009d0002000302910036000e000105280035001d0001019c003400080001053800330020000100c700320003000100c3003100030001013a008e000200030115002f0005000101b9005a0005000200b5002d000300010239005600070002012a00810002000300ab002b0003000100d4005100020002011b007a0002000302ed002800150001011400740002000301f70027000e00010108006e000200030103006b0002000301920025000b000100da002400050001008c00230003000100ac00420002000200cb00210005000100e7006100020003007e00200003000101e5001f001100010111001e000800010074001d000300010070001c00030001008d003a0002000200f8001b00080001012000370005000201ed001a0015000100b200480002000300ab0046000200030073003000020002005a001900030001005600180003000100c30017000800010064002900020002004d001600030001005e002600020002005a00250002000200c40014000a0001006300130005000100f00020000700020066002e00020003002c0010000200010050000f0005000100590027000200030032000e000300010042000d00050001005f000c00080001001d000b000200010025000a00030001002a00130002000200110009000100010022000f00020002001e00070004000100120006000200010015000500030001000d000400020001000700030001000100080002000200010003000100010001

def witnessField (n field : ℕ) : ℕ :=
  (packedWitnesses >>> (64 * (n - 2) + 16 * field)) % 65536

def jVal (n : ℕ) : ℕ := witnessField n 0
def qVal (n : ℕ) : ℕ := witnessField n 1
def ijVal (n : ℕ) : ℕ := witnessField n 2
def ikVal (n : ℕ) : ℕ := witnessField n 3

def checkWitness (n : ℕ) : Bool :=
  decide (0 < jVal n ∧ jVal n < n ∧ 0 < qVal n ∧ qVal n ≤ (n - 1) / jVal n ∧
    ijVal n < 3677 ∧ ikVal n < 3677 ∧
    f (ijVal n) = jVal n * n + 1 ∧
    f (ikVal n) = (jVal n * qVal n + 1) * n + 1 ∧
    countValue (ijVal n) ∣ countValue (ikVal n))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
theorem witness_checked (n : ℕ) (hn : 1 < n) (hN : n ≤ 2000) : checkWitness n = true := by
  have checked00 : (List.range' 2 50).all checkWitness = true := by decide +kernel
  have checked01 : (List.range' 52 50).all checkWitness = true := by decide +kernel
  have checked02 : (List.range' 102 50).all checkWitness = true := by decide +kernel
  have checked03 : (List.range' 152 50).all checkWitness = true := by decide +kernel
  have checked04 : (List.range' 202 50).all checkWitness = true := by decide +kernel
  have checked05 : (List.range' 252 50).all checkWitness = true := by decide +kernel
  have checked06 : (List.range' 302 50).all checkWitness = true := by decide +kernel
  have checked07 : (List.range' 352 50).all checkWitness = true := by decide +kernel
  have checked08 : (List.range' 402 50).all checkWitness = true := by decide +kernel
  have checked09 : (List.range' 452 50).all checkWitness = true := by decide +kernel
  have checked10 : (List.range' 502 50).all checkWitness = true := by decide +kernel
  have checked11 : (List.range' 552 50).all checkWitness = true := by decide +kernel
  have checked12 : (List.range' 602 50).all checkWitness = true := by decide +kernel
  have checked13 : (List.range' 652 50).all checkWitness = true := by decide +kernel
  have checked14 : (List.range' 702 50).all checkWitness = true := by decide +kernel
  have checked15 : (List.range' 752 50).all checkWitness = true := by decide +kernel
  have checked16 : (List.range' 802 50).all checkWitness = true := by decide +kernel
  have checked17 : (List.range' 852 50).all checkWitness = true := by decide +kernel
  have checked18 : (List.range' 902 50).all checkWitness = true := by decide +kernel
  have checked19 : (List.range' 952 50).all checkWitness = true := by decide +kernel
  have checked20 : (List.range' 1002 50).all checkWitness = true := by decide +kernel
  have checked21 : (List.range' 1052 50).all checkWitness = true := by decide +kernel
  have checked22 : (List.range' 1102 50).all checkWitness = true := by decide +kernel
  have checked23 : (List.range' 1152 50).all checkWitness = true := by decide +kernel
  have checked24 : (List.range' 1202 50).all checkWitness = true := by decide +kernel
  have checked25 : (List.range' 1252 50).all checkWitness = true := by decide +kernel
  have checked26 : (List.range' 1302 50).all checkWitness = true := by decide +kernel
  have checked27 : (List.range' 1352 50).all checkWitness = true := by decide +kernel
  have checked28 : (List.range' 1402 50).all checkWitness = true := by decide +kernel
  have checked29 : (List.range' 1452 50).all checkWitness = true := by decide +kernel
  have checked30 : (List.range' 1502 50).all checkWitness = true := by decide +kernel
  have checked31 : (List.range' 1552 50).all checkWitness = true := by decide +kernel
  have checked32 : (List.range' 1602 50).all checkWitness = true := by decide +kernel
  have checked33 : (List.range' 1652 50).all checkWitness = true := by decide +kernel
  have checked34 : (List.range' 1702 50).all checkWitness = true := by decide +kernel
  have checked35 : (List.range' 1752 50).all checkWitness = true := by decide +kernel
  have checked36 : (List.range' 1802 50).all checkWitness = true := by decide +kernel
  have checked37 : (List.range' 1852 50).all checkWitness = true := by decide +kernel
  have checked38 : (List.range' 1902 50).all checkWitness = true := by decide +kernel
  have checked39 : (List.range' 1952 49).all checkWitness = true := by decide +kernel
  by_cases h00 : n < 52
  · exact List.all_eq_true.mp checked00 n (by rw [List.mem_range'_1]; omega)
  by_cases h01 : n < 102
  · exact List.all_eq_true.mp checked01 n (by rw [List.mem_range'_1]; omega)
  by_cases h02 : n < 152
  · exact List.all_eq_true.mp checked02 n (by rw [List.mem_range'_1]; omega)
  by_cases h03 : n < 202
  · exact List.all_eq_true.mp checked03 n (by rw [List.mem_range'_1]; omega)
  by_cases h04 : n < 252
  · exact List.all_eq_true.mp checked04 n (by rw [List.mem_range'_1]; omega)
  by_cases h05 : n < 302
  · exact List.all_eq_true.mp checked05 n (by rw [List.mem_range'_1]; omega)
  by_cases h06 : n < 352
  · exact List.all_eq_true.mp checked06 n (by rw [List.mem_range'_1]; omega)
  by_cases h07 : n < 402
  · exact List.all_eq_true.mp checked07 n (by rw [List.mem_range'_1]; omega)
  by_cases h08 : n < 452
  · exact List.all_eq_true.mp checked08 n (by rw [List.mem_range'_1]; omega)
  by_cases h09 : n < 502
  · exact List.all_eq_true.mp checked09 n (by rw [List.mem_range'_1]; omega)
  by_cases h10 : n < 552
  · exact List.all_eq_true.mp checked10 n (by rw [List.mem_range'_1]; omega)
  by_cases h11 : n < 602
  · exact List.all_eq_true.mp checked11 n (by rw [List.mem_range'_1]; omega)
  by_cases h12 : n < 652
  · exact List.all_eq_true.mp checked12 n (by rw [List.mem_range'_1]; omega)
  by_cases h13 : n < 702
  · exact List.all_eq_true.mp checked13 n (by rw [List.mem_range'_1]; omega)
  by_cases h14 : n < 752
  · exact List.all_eq_true.mp checked14 n (by rw [List.mem_range'_1]; omega)
  by_cases h15 : n < 802
  · exact List.all_eq_true.mp checked15 n (by rw [List.mem_range'_1]; omega)
  by_cases h16 : n < 852
  · exact List.all_eq_true.mp checked16 n (by rw [List.mem_range'_1]; omega)
  by_cases h17 : n < 902
  · exact List.all_eq_true.mp checked17 n (by rw [List.mem_range'_1]; omega)
  by_cases h18 : n < 952
  · exact List.all_eq_true.mp checked18 n (by rw [List.mem_range'_1]; omega)
  by_cases h19 : n < 1002
  · exact List.all_eq_true.mp checked19 n (by rw [List.mem_range'_1]; omega)
  by_cases h20 : n < 1052
  · exact List.all_eq_true.mp checked20 n (by rw [List.mem_range'_1]; omega)
  by_cases h21 : n < 1102
  · exact List.all_eq_true.mp checked21 n (by rw [List.mem_range'_1]; omega)
  by_cases h22 : n < 1152
  · exact List.all_eq_true.mp checked22 n (by rw [List.mem_range'_1]; omega)
  by_cases h23 : n < 1202
  · exact List.all_eq_true.mp checked23 n (by rw [List.mem_range'_1]; omega)
  by_cases h24 : n < 1252
  · exact List.all_eq_true.mp checked24 n (by rw [List.mem_range'_1]; omega)
  by_cases h25 : n < 1302
  · exact List.all_eq_true.mp checked25 n (by rw [List.mem_range'_1]; omega)
  by_cases h26 : n < 1352
  · exact List.all_eq_true.mp checked26 n (by rw [List.mem_range'_1]; omega)
  by_cases h27 : n < 1402
  · exact List.all_eq_true.mp checked27 n (by rw [List.mem_range'_1]; omega)
  by_cases h28 : n < 1452
  · exact List.all_eq_true.mp checked28 n (by rw [List.mem_range'_1]; omega)
  by_cases h29 : n < 1502
  · exact List.all_eq_true.mp checked29 n (by rw [List.mem_range'_1]; omega)
  by_cases h30 : n < 1552
  · exact List.all_eq_true.mp checked30 n (by rw [List.mem_range'_1]; omega)
  by_cases h31 : n < 1602
  · exact List.all_eq_true.mp checked31 n (by rw [List.mem_range'_1]; omega)
  by_cases h32 : n < 1652
  · exact List.all_eq_true.mp checked32 n (by rw [List.mem_range'_1]; omega)
  by_cases h33 : n < 1702
  · exact List.all_eq_true.mp checked33 n (by rw [List.mem_range'_1]; omega)
  by_cases h34 : n < 1752
  · exact List.all_eq_true.mp checked34 n (by rw [List.mem_range'_1]; omega)
  by_cases h35 : n < 1802
  · exact List.all_eq_true.mp checked35 n (by rw [List.mem_range'_1]; omega)
  by_cases h36 : n < 1852
  · exact List.all_eq_true.mp checked36 n (by rw [List.mem_range'_1]; omega)
  by_cases h37 : n < 1902
  · exact List.all_eq_true.mp checked37 n (by rw [List.mem_range'_1]; omega)
  by_cases h38 : n < 1952
  · exact List.all_eq_true.mp checked38 n (by rw [List.mem_range'_1]; omega)
  exact List.all_eq_true.mp checked39 n (by rw [List.mem_range'_1]; omega)

theorem finite_case (n : ℕ) (hn : 1 < n) (hN : n ≤ 2000) :
    ∃ j q : ℕ, 0 < j ∧ j < n ∧ 0 < q ∧ q ≤ (n - 1) / j ∧
      Nat.primeCounting (j * n) ∣ Nat.primeCounting ((j * q + 1) * n) := by
  have hc := witness_checked n hn hN
  have h : 0 < jVal n ∧ jVal n < n ∧ 0 < qVal n ∧ qVal n ≤ (n - 1) / jVal n ∧
      ijVal n < 3677 ∧ ikVal n < 3677 ∧
      f (ijVal n) = jVal n * n + 1 ∧
      f (ikVal n) = (jVal n * qVal n + 1) * n + 1 ∧
      countValue (ijVal n) ∣ countValue (ikVal n) := of_decide_eq_true hc
  obtain ⟨hj, hjn, hq, hqn, hij, hik, hfj, hfk, hdiv⟩ := h
  have hcj : Nat.primeCounting (jVal n * n) = countValue (ijVal n) := by
    change Nat.count Nat.Prime (jVal n * n + 1) = _
    rw [← hfj]
    exact count_lookup (ijVal n) hij
  have hck : Nat.primeCounting ((jVal n * qVal n + 1) * n) = countValue (ikVal n) := by
    change Nat.count Nat.Prime ((jVal n * qVal n + 1) * n + 1) = _
    rw [← hfk]
    exact count_lookup (ikVal n) hik
  refine ⟨jVal n, qVal n, hj, hjn, hq, hqn, ?_⟩
  rw [hcj, hck]
  exact hdiv

end A238224Certificate

theorem OMA.solution : OMA.R_OeisA238224_conjecture_R1.H1 := by
  intro n hn hN
  obtain ⟨j, q, hj, hjn, hq, hqn, hdiv⟩ := A238224Certificate.finite_case n hn hN
  have hjmem : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hj, hjn⟩
  have hqmem : q ∈ Finset.Icc 1 ((n - 1) / j) := Finset.mem_Icc.mpr ⟨hq, hqn⟩
  have hinner := Finset.single_le_sum
    (f := fun r => if Nat.primeCounting (j * n) ∣ Nat.primeCounting ((j * r + 1) * n)
      then 1 else 0) (fun r _ => Nat.zero_le _) hqmem
  rw [if_pos hdiv] at hinner
  have houter := Finset.single_le_sum
    (f := fun i => ∑ r ∈ Finset.Icc 1 ((n - 1) / i),
      if Nat.primeCounting (i * n) ∣ Nat.primeCounting ((i * r + 1) * n) then 1 else 0)
    (fun i _ => Nat.zero_le _) hjmem
  exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (hinner.trans houter)

