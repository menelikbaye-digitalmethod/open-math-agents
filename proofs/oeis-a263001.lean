import OMAStatements.S_oeis_a263001
import Mathlib

/-!
# A disproof of the conjecture recorded in OEIS A263001

The statement says that, for `n > 0`, `a(n) = 1` only for `n = 1, 4, 6`, where `a(n)` counts the
pairs `(k, m)` of positive integers with `π(k(k+1)) + π(m(m+1)/2) = n`. We show `a(51156) = 1`:
the only pair is `(16, 1119)`, with `π(272) + π(626640) = 58 + 51098 = 51156`. This
counterexample is the one recorded for A263001 in the site's data/settled_elsewhere/oeis.json
(Adamczewski, OEIS Open, 2026: `a(51156) = 1`); the computation here is our own.

Method. The values `π(k(k+1))` for `k ≤ 792` and `π(m(m+1)/2)` for `m ≤ 1120` are certified by a
bitmask sieve of Eratosthenes on the single window `[0, 630000)`, evaluated by the kernel
(`decide +kernel`). Since `π(792 * 793) = 51200 > 51156` and `π(1120 * 1121 / 2) = 51179 > 51156`,
every pair has `k ≤ 791` and `m ≤ 1119`. A merge of the two sorted value lists `π(k(k+1))` and
`51156 - π(m(m+1)/2)` finds the single common value `58`, and monotonicity of `π` pins down
`k = 16` and `m = 1119`.

Attribution. Everything except the data, the two point sequences and the final pair check is
copied, with the window and the sieving primes made smaller, from the site's accepted file
proofs/oeis-a262999.lean (the refutation of Sun's conjecture on A262999), whose sieve, population
count and certified-table checker are in turn adapted from Neal Patel's refutation of A262995,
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

(Double quotes in the notice are written as single quotes, since this repository forbids the
double-quote character.)
-/

namespace OMA.A263001Disproof

open OMA.S_oeis_a263001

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
    linear_combination (q : ℤ) * hs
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

/-! ## The sieving primes: the primes below `1031` -/

/-- The prime bitmask of `[0, 1031)`, sieved by `2, ..., 32`. -/
def smallSieve : ℕ := sieveW 0 1031 (List.range' 2 31)

theorem testBit_smallSieve {i : ℕ} (hi : i < 1031) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 31, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 1031 → p ∈ List.range' 2 31 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 31, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 1031) _ hall h2, zero_add]


/-- The primes below `1031`. -/
def ds : List ℕ := (List.range 1031).filter (fun p => smallSieve.testBit p)

theorem ds_eq : ds = (List.range 1031).filter (fun p => smallSieve.testBit p) := rfl

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 1031 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `1031 ^ 2`. -/
def NMax : ℕ := 1031 * 1031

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


/-! ## The two point sequences -/

/-- The number of primes below `fA k` is `π(k(k+1))`. -/
def fA (k : ℕ) : ℕ := k * (k + 1) + 1

/-- The number of primes below `fB m` is `π(m(m+1)/2)`. -/
def fB (m : ℕ) : ℕ := m * (m + 1) / 2 + 1

theorem count_fA (k : ℕ) : Nat.count Nat.Prime (fA k) = Nat.primeCounting (k * (k + 1)) := rfl

theorem count_fB (m : ℕ) :
    Nat.count Nat.Prime (fB m) = Nat.primeCounting (m * (m + 1) / 2) := rfl

/-- One window `[lo, lo + S)`, sieved once, checks a run of each sequence. -/
def chk2 (lo S jA cA : ℕ) (LA : List ℕ) (jB cB : ℕ) (LB : List ℕ) : Bool :=
  chk fA (sieveW lo S ds) lo S jA cA LA && chk fB (sieveW lo S ds) lo S jB cB LB

theorem chk2_sound {lo S jA cA : ℕ} {LA : List ℕ} {jB cB : ℕ} {LB : List ℕ}
    (hN : lo + S ≤ NMax) (h : chk2 lo S jA cA LA jB cB LB = true)
    (hA : Nat.count Nat.Prime (fA jA) = cA) (hB : Nat.count Nat.Prime (fB jB) = cB) :
    Good fA (jA + 1) LA ∧ Good fB (jB + 1) LB := by
  rw [chk2, Bool.and_eq_true] at h
  exact ⟨chk_sound fA _ lo S (testBit_sieveW_ds hN) LA jA cA h.1 hA,
    chk_sound fB _ lo S (testBit_sieveW_ds hN) LB jB cB h.2 hB⟩

theorem hc0A : Nat.count Nat.Prime (fA 0) = 0 := by decide

theorem hc0B : Nat.count Nat.Prime (fB 0) = 0 := by decide

/-- Second differences, zigzag, in base-8 varint nibbles. -/
def dec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _, _, _ => []
  | f+1, p, d, z, m, y =>
    if y % 16 < 8 then
      let z := z + y % 16 * m
      let e := if z % 2 = 0 then d + z / 2 else d - (z + 1) / 2
      (p + e) :: dec f (p + e) e 0 1 (y / 16)
    else dec f p d (z + (y % 16 - 8) * m) (8 * m) (y / 16)

/-! ## The data: `LA` lists `π(k(k+1))` for `k = 1, ..., 792` and `LB` lists `π(m(m+1)/2)` for
`m = 1, ..., 1120`. -/

def LA : List ℕ := dec 1212 0 0 0 1 0x3c5f3e2b3e3b1d481f0651c1d281b31e041b2d5c23b502c03192e2f28191c1d1482d2a3b4e5f4a191c291e52b3a238692a1e1f1a1b1e7282b1a191b2e182f2804d6e29230611b2a282b1b1e029638293054c03b1841f484d1a1a0291c194c3d04e3b2c52b6183e3f3b4c52a1d492c46281b1b76361831e02b1e2711c1b194c2f18552e1d28271a2b32a123f1c014871f2338129281f182d3e24243f6201a42c5d2e2e3f51c2021961852052e2918721c7191c3256293c5501d1844181d13c7191e2b181b42a1f46631819281f182933e181b2b4383b01e40576383b1a74285f4852c1b645451c71d182c1d1b3a2d7280251c1f21a352e41d01a2191b172a1e1f4450182b1c1c1d2a1a4d2c2c3b182d2e1d2c771c1802b2e1d1e296611c1f352c182f2e2b2e3d1a2e2d73e23d61a2e695c191f3a2b1a1f1c181c2d422a3b1c67321a01b18181b31c031f2831b48392a1b1c1063751e0761552c0571a2a3b1c3542a1f2410011928321e391e1c3b1c1c1c4b2e553c2f122e3b1a41202c2f1b1e4015381919181d1a11e2d33a1d1e2906383b1c191e742061b1928572800171a47451a171e1b51852e571e2d1841a2b181e13b3c031b2c71829218321b4281f28315281d1e1971e181d002261b2a2b2800121f2a1a391871a51e41d1a1b41a0561f1a21a50191a11d2801d281031a51a01b182d3c2b2a4772183221802d61e1b64505281b1a111451c1819701a1b2850650171c07181c1951e19528291a61f38190200116561964071c5421192a5030183321a19231a274232187031a3121180003192a0701a192183047201e1d443022122112631412430434232020212022

def LB : List ℕ := dec 1613 0 0 0 1 0x1a1b1f3e191f1c1c3952818336291e31c7322161e391c562b3c0023f1c53a2d2c2d1c42712a32d1e292a53c1d501f684f193a1a596e4912a1f251c001c12952a1a292c5b481e2b738391e1832b54e191f4672c4f18582d1b4e3b73a1931a3b2c1a1a3956181a2f32801c1d0351c183a3f1143233c3d522e551f3e390582b2f24a21d1e2b2c493e2943a1b2d143876183d742819128282923d3a1931a43d6a3b1c1e2d1193e1b02291a1a31918383b223103a2b3c4b1e12a71b3621a2b2a3912e1d21c22a4918234281b41f1e61b6394819118283551d62001c2b1a381b2b62a11d56141f3c1f6181f32a71282b6663571a3611c1d235382b32e1f294c7701c2931c19618451f2c192e291c1d3a2f31850141c1f41c61f2e3b2a552c291e191f2a1d3825550281f32441a1b601b261a319636191c2b12e731c191a43011a2f2a4522d3a1b1c5293e5191966006292a21d11a0411b381b1e19191828197251b1802831343283f482b1862b1c21c291e062b422c1f101d41c11b2a1b21a311a22b2842928734181921831718001e391c21c2d2a391c4231c2962e5295262c73b2c2c1f71a3321a1f21a4187291c1c1d383d41814331a2b3a1b1a2b1c282f6202321941a7131c61b1821d1c061d2e19319651a01c2f2a55326282b1e1951e3181d1c1b252c2d3c1d110601b1e3176651a7461d41a22f282401b18101873281d31c71e11b1281d01a74281b1f441e1d1801d1a1c761b4125018181f1241a54353662a394610031a50651a294673281b28196202d1e6161d616301e1d451121c1921c151a751241a719618422d41e3221b281963182b61a1512a2b0641f38741f381f18501a70191a641b041251a1332851162301072a71e290762210181a191918341401c2d1a506051e1961741a771851c1931c041d1c1b28540171811b2811f3831504518100021870742181f28192181b2412011a532261f1c4401b031a112142122331181b18181d6218131204371e7360251c321518071a31227627645234632342371c47619404233611a2b285004005621141476322252163211a5001031a03340181d1a1234011223641d1c345434025183203206323202000000020141000201221020140

/-- `tabA[k] = π(k(k+1))`. -/
def tabA : List ℕ := 0 :: LA

/-- `tabB[m] = π(m(m+1)/2)`. -/
def tabB : List ℕ := 0 :: LB

theorem base0 (f : ℕ → ℕ) (h : Nat.count Nat.Prime (f 0) = 0) : Good f 0 [0] := by
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  simpa using h

set_option maxHeartbeats 400000000 in
/-- The single window check. -/
theorem goodAB : Good fA 0 tabA ∧ Good fB 0 tabB := by
  have ck : chk2 0 630000 0 0 LA 0 0 LB = true := by decide +kernel
  have g : Good fA 1 LA ∧ Good fB 1 LB := chk2_sound (by norm_num [NMax]) ck hc0A hc0B
  exact ⟨Good.append (base0 fA hc0A) g.1 rfl, Good.append (base0 fB hc0B) g.2 rfl⟩

theorem tabA_length : tabA.length = 793 := by decide +kernel

theorem tabB_length : tabB.length = 1121 := by decide +kernel

/-- `π(k(k+1)) = tabA[k]` for `k ≤ 792`. -/
theorem primeCounting_pron (k : ℕ) (hk : k ≤ 792) :
    Nat.primeCounting (k * (k + 1)) = tabA.getD k 0 := by
  rw [← count_fA]
  have h := goodAB.1 k (by rw [tabA_length]; omega)
  rwa [zero_add] at h

/-- `π(m(m+1)/2) = tabB[m]` for `m ≤ 1120`. -/
theorem primeCounting_tri (m : ℕ) (hm : m ≤ 1120) :
    Nat.primeCounting (m * (m + 1) / 2) = tabB.getD m 0 := by
  rw [← count_fB]
  have h := goodAB.2 m (by rw [tabB_length]; omega)
  rwa [zero_add] at h

theorem pron_mono {k k' : ℕ} (h : k ≤ k') : k * (k + 1) ≤ k' * (k' + 1) :=
  Nat.mul_le_mul h (by omega)

theorem tri_mono {k k' : ℕ} (h : k ≤ k') : k * (k + 1) / 2 ≤ k' * (k' + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-! ## A merge of two sorted lists -/

/-- Adjacent entries are in order. -/
def sortedB : List ℕ → Bool
  | a :: b :: l => decide (a ≤ b) && sortedB (b :: l)
  | _ => true

theorem sortedB_tail {a : ℕ} {l : List ℕ} (h : sortedB (a :: l) = true) : sortedB l = true := by
  match l, h with
  | [], _ => rfl
  | b :: l, h =>
    simp only [sortedB, Bool.and_eq_true] at h
    exact h.2

theorem sortedB_head {a : ℕ} : ∀ {l : List ℕ}, sortedB (a :: l) = true → ∀ x ∈ l, a ≤ x
  | [], _, x, hx => by simp at hx
  | b :: l, h, x, hx => by
    simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact le_trans h.1 (sortedB_head h.2 x hx)

/-- The common values of two sorted lists, by a merge with fuel `n`. -/
def common : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, _ :: _, [] => []
  | n + 1, a :: as, b :: bs =>
    if a < b then common n as (b :: bs)
    else if b < a then common n (a :: as) bs
    else a :: common n as bs

theorem mem_common : ∀ (n : ℕ) (as bs : List ℕ), as.length + bs.length ≤ n →
    sortedB as = true → sortedB bs = true → ∀ x, x ∈ as → x ∈ bs → x ∈ common n as bs
  | 0, as, bs, hn, _, _, x, hx, _ => by
    have : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp at hx
  | _ + 1, [], _, _, _, _, x, hx, _ => by simp at hx
  | _ + 1, _ :: _, [], _, _, _, x, _, hy => by simp at hy
  | n + 1, a :: as, b :: bs, hn, hsa, hsb, x, hx, hy => by
    simp only [List.length_cons] at hn
    simp only [common]
    by_cases h1 : a < b
    · rw [if_pos h1]
      apply mem_common n as (b :: bs) (by simp only [List.length_cons]; omega)
        (sortedB_tail hsa) hsb x _ hy
      rcases List.mem_cons.mp hx with hxa | hx'
      · exfalso
        rcases List.mem_cons.mp hy with h | h
        · omega
        · have := sortedB_head hsb x h
          omega
      · exact hx'
    · rw [if_neg h1]
      by_cases h2 : b < a
      · rw [if_pos h2]
        apply mem_common n (a :: as) bs (by simp only [List.length_cons]; omega)
          hsa (sortedB_tail hsb) x hx _
        rcases List.mem_cons.mp hy with hyb | hy'
        · exfalso
          rcases List.mem_cons.mp hx with h | h
          · omega
          · have := sortedB_head hsa x h
            omega
        · exact hy'
      · rw [if_neg h2]
        by_cases hxa : x = a
        · rw [hxa]
          exact List.mem_cons_self
        · apply List.mem_cons_of_mem
          apply mem_common n as bs (by omega) (sortedB_tail hsa) (sortedB_tail hsb) x
          · exact (List.mem_cons.mp hx).resolve_left hxa
          · exact (List.mem_cons.mp hy).resolve_left (by omega)

/-! ## The pair check for `n = 51156` -/

/-- `π(k(k+1))` for `k ≤ 791`. -/
def AL : List ℕ := tabA.take 792

/-- `51156 - π(m(m+1)/2)` for `m = 1119, ..., 0`, in increasing order. -/
def BL : List ℕ := ((tabB.take 1120).map (fun y => 51156 - y)).reverse

theorem merge_check : sortedB AL = true ∧ sortedB BL = true ∧ AL.length + BL.length ≤ 2000 ∧
    common 2000 AL BL = [58] := by
  decide +kernel

theorem table_values : tabA.getD 792 0 = 51200 ∧ tabB.getD 1120 0 = 51179 ∧
    tabA.getD 15 0 = 52 ∧ tabA.getD 16 0 = 58 ∧ tabA.getD 17 0 = 62 ∧
    tabB.getD 1118 0 = 51022 ∧ tabB.getD 1119 0 = 51098 := by
  decide +kernel

theorem getD_mem_take {L : List ℕ} {n k : ℕ} (hk : k < n) (hkL : k < L.length) :
    L.getD k 0 ∈ L.take n := by
  rw [List.getD_eq_getElem _ _ hkL]
  have h : k < (L.take n).length := by rw [List.length_take]; omega
  have hm := List.getElem_mem h
  rwa [List.getElem_take] at hm

/-- The only representation of `51156` is `(16, 1119)`. -/
theorem uniq (k m : ℕ)
    (heq : Nat.primeCounting (k * (k + 1)) + Nat.primeCounting (m * (m + 1) / 2) = 51156) :
    k = 16 ∧ m = 1119 := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := table_values
  obtain ⟨s1, s2, s3, s4⟩ := merge_check
  have hk : k ≤ 791 := by
    by_contra h
    have := Nat.monotone_primeCounting (pron_mono (show 792 ≤ k by omega))
    rw [primeCounting_pron 792 le_rfl, v1] at this
    omega
  have hm : m ≤ 1119 := by
    by_contra h
    have := Nat.monotone_primeCounting (tri_mono (show 1120 ≤ m by omega))
    rw [primeCounting_tri 1120 le_rfl, v2] at this
    omega
  rw [primeCounting_pron k (by omega), primeCounting_tri m (by omega)] at heq
  have hA : tabA.getD k 0 ∈ AL := getD_mem_take (by omega) (by rw [tabA_length]; omega)
  have hB0 : tabB.getD m 0 ∈ tabB.take 1120 :=
    getD_mem_take (by omega) (by rw [tabB_length]; omega)
  have hB : tabA.getD k 0 ∈ BL := by
    rw [BL, List.mem_reverse, show tabA.getD k 0 = 51156 - tabB.getD m 0 by omega]
    exact List.mem_map.mpr ⟨_, hB0, rfl⟩
  have hc := mem_common 2000 AL BL s3 s1 s2 _ hA hB
  rw [s4, List.mem_singleton] at hc
  constructor
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := Nat.monotone_primeCounting (pron_mono (show k ≤ 15 by omega))
      rw [primeCounting_pron k (by omega), primeCounting_pron 15 (by norm_num), v3] at this
      omega
    · have := Nat.monotone_primeCounting (pron_mono (show 17 ≤ k by omega))
      rw [primeCounting_pron k (by omega), primeCounting_pron 17 (by norm_num), v5] at this
      omega
  · by_contra hne
    have h : m ≤ 1118 := by omega
    have := Nat.monotone_primeCounting (tri_mono h)
    rw [primeCounting_tri m (by omega), primeCounting_tri 1118 (by norm_num), v6] at this
    omega

theorem rep : Nat.primeCounting (16 * (16 + 1)) + Nat.primeCounting (1119 * (1119 + 1) / 2) =
    51156 := by
  rw [primeCounting_pron 16 (by norm_num), primeCounting_tri 1119 (by norm_num)]
  obtain ⟨-, -, -, v4, -, -, v7⟩ := table_values
  omega

theorem set_eq : {t : ℕ × ℕ | P 51156 t.1 t.2} = {(16, 1119)} := by
  ext ⟨k, m⟩
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq, P]
  constructor
  · rintro ⟨-, -, heq⟩
    exact uniq k m heq
  · rintro ⟨rfl, rfl⟩
    exact ⟨by norm_num, by norm_num, rep⟩

theorem a_eq_one : a 51156 = 1 := by
  rw [a, set_eq, Set.ncard_singleton]

end OMA.A263001Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263001.main) := by
  intro h
  have h1 := (h 51156 (by norm_num)).2 OMA.A263001Disproof.a_eq_one
  simp at h1
