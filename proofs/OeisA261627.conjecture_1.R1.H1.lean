import OMAReductions.R_OeisA261627_conjecture_1_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Eval
import Mathlib.Tactic.DSimpPercent

/- BitsetSupport -/

namespace P8Certificate

/-- The low `width` bits, all set to one. -/
def lowMask (width : ℕ) : ℕ := 2 ^ width - 1

theorem testBit_lowMask (width i : ℕ) :
    (lowMask width).testBit i = true ↔ i < width := by
  simp [lowMask]

theorem testBit_or_iff (a b i : ℕ) :
    (a ||| b).testBit i = true ↔ a.testBit i = true ∨ b.testBit i = true := by
  simp

theorem testBit_and_iff (a b i : ℕ) :
    (a &&& b).testBit i = true ↔ a.testBit i = true ∧ b.testBit i = true := by
  simp

theorem testBit_shiftRight_iff (a shift i : ℕ) :
    (a >>> shift).testBit i = true ↔ a.testBit (shift + i) = true := by
  rw [Nat.testBit_shiftRight]

theorem testBit_shiftLeft_iff (a shift i : ℕ) :
    (a <<< shift).testBit i = true ↔ shift ≤ i ∧ a.testBit (i - shift) = true := by
  simp [Nat.testBit_shiftLeft]

theorem testBit_shiftedAnd_iff (a left right i : ℕ) :
    ((a >>> left) &&& (a >>> right)).testBit i = true ↔
      a.testBit (left + i) = true ∧ a.testBit (right + i) = true := by
  simp [Nat.testBit_shiftRight]

theorem testBit_masked_iff (a width i : ℕ) :
    (a &&& lowMask width).testBit i = true ↔ a.testBit i = true ∧ i < width := by
  simp [lowMask, and_comm]

theorem testBit_complement_iff (a width i : ℕ) (hi : i < width) :
    (lowMask width ^^^ a).testBit i = true ↔ a.testBit i = false := by
  simp [lowMask, Nat.testBit_xor, hi]

theorem testBit_singleton_iff (shift i : ℕ) :
    (1 <<< shift).testBit i = true ↔ i = shift := by
  rw [testBit_shiftLeft_iff, Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

/-- Bitwise union, evaluated using the accumulator form needed by the checker. -/
def orMasks {α : Type*} (f : α → ℕ) (ps : List α) : ℕ :=
  ps.foldl (fun acc p => acc ||| f p) 0

theorem testBit_foldl_or_iff {α : Type*} (f : α → ℕ) (ps : List α) (acc i : ℕ) :
    (ps.foldl (fun acc p => acc ||| f p) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ p ∈ ps, (f p).testBit i = true := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
      simp only [List.foldl_cons, ih, testBit_or_iff, List.mem_cons]
      constructor
      · rintro ((ha | hp) | ⟨q, hq, hbit⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨p, Or.inl rfl, hp⟩
        · exact Or.inr ⟨q, Or.inr hq, hbit⟩
      · rintro (ha | ⟨q, hq | hq, hbit⟩)
        · exact Or.inl (Or.inl ha)
        · subst q
          exact Or.inl (Or.inr hbit)
        · exact Or.inr ⟨q, hq, hbit⟩

theorem testBit_orMasks_iff {α : Type*} (f : α → ℕ) (ps : List α) (i : ℕ) :
    (orMasks f ps).testBit i = true ↔ ∃ p ∈ ps, (f p).testBit i = true := by
  simp [orMasks, testBit_foldl_or_iff]

theorem exists_of_testBit_orMasks {α : Type*} {f : α → ℕ} {ps : List α} {i : ℕ}
    (h : (orMasks f ps).testBit i = true) :
    ∃ p ∈ ps, (f p).testBit i = true :=
  (testBit_orMasks_iff f ps i).mp h

theorem testBit_orMasks_of_mem {α : Type*} {f : α → ℕ} {ps : List α} {p : α} {i : ℕ}
    (hp : p ∈ ps) (h : (f p).testBit i = true) :
    (orMasks f ps).testBit i = true :=
  (testBit_orMasks_iff f ps i).mpr ⟨p, hp, h⟩

/-- An equality of bit masks certifies every index in a bounded interval at once. -/
theorem all_testBit_of_mask_eq {a width : ℕ}
    (h : a &&& lowMask width = lowMask width) {i : ℕ} (hi : i < width) :
    a.testBit i = true := by
  have hb : (a &&& lowMask width).testBit i = true := by
    rw [h]
    exact (testBit_lowMask width i).mpr hi
  exact ((testBit_masked_iff a width i).mp hb).1

theorem exists_mask_witness_of_cover {α : Type*} {f : α → ℕ} {ps : List α} {width i : ℕ}
    (h : orMasks f ps &&& lowMask width = lowMask width) (hi : i < width) :
    ∃ p ∈ ps, (f p).testBit i = true := by
  exact exists_of_testBit_orMasks (all_testBit_of_mask_eq h hi)

theorem exists_shifted_pair_of_cover {α : Type*} {a width i : ℕ} {left right : α → ℕ}
    {ps : List α}
    (h : orMasks (fun p => (a >>> left p) &&& (a >>> right p)) ps &&& lowMask width =
      lowMask width) (hi : i < width) :
    ∃ p ∈ ps, a.testBit (left p + i) = true ∧ a.testBit (right p + i) = true := by
  obtain ⟨p, hp, hpair⟩ := exists_mask_witness_of_cover h hi
  exact ⟨p, hp, (testBit_shiftedAnd_iff a (left p) (right p) i).mp hpair⟩

/-- A geometric bit pattern, assembled by doubling rather than one bit at a time. -/
def geo (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k =>
    if k = 0 then 0 else
    let g := geo p fuel (k / 2)
    let gg := g ||| (g <<< ((k / 2) * p))
    if k % 2 = 0 then gg else gg ||| (1 <<< ((k - 1) * p))

theorem testBit_double_pattern (p m a : ℕ)
    (ha : ∀ t, a.testBit t = true ↔ ∃ j < m, t = j * p) (t : ℕ) :
    (a ||| (a <<< (m * p))).testBit t = true ↔ ∃ j < 2 * m, t = j * p := by
  rw [testBit_or_iff, testBit_shiftLeft_iff, ha, ha]
  constructor
  · rintro (⟨j, hj, hjt⟩ | ⟨ht, j, hj, hjt⟩)
    · exact ⟨j, by omega, hjt⟩
    · refine ⟨m + j, by omega, ?_⟩
      calc
        t = (t - m * p) + m * p := (Nat.sub_add_cancel ht).symm
        _ = j * p + m * p := by rw [hjt]
        _ = (m + j) * p := by simp [Nat.add_mul, Nat.add_comm]
  · rintro ⟨j, hj, hjt⟩
    by_cases hjm : j < m
    · exact Or.inl ⟨j, hjm, hjt⟩
    · have hmj : m ≤ j := by omega
      refine Or.inr ⟨?_, j - m, by omega, ?_⟩
      · rw [hjt]
        exact Nat.mul_le_mul_right p hmj
      · rw [hjt, Nat.sub_mul]

/-- Sufficient recursion fuel makes the geometric pattern exact at every bit. -/
theorem testBit_geo (p fuel k t : ℕ) (hk : k < 2 ^ fuel) :
    (geo p fuel k).testBit t = true ↔ ∃ j < k, t = j * p := by
  induction fuel generalizing k t with
  | zero =>
      have hk0 : k = 0 := by simpa using hk
      simp [geo, hk0]
  | succ fuel ih =>
      have hkhalf : k / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hk
        omega
      by_cases hk0 : k = 0
      · simp [geo, hk0]
      · simp only [geo, hk0, ↓reduceIte]
        have hd := testBit_double_pattern p (k / 2) (geo p fuel (k / 2))
          (fun t => ih (k / 2) t hkhalf) t
        split_ifs with heven
        · rw [hd]
          have hkeq : k = 2 * (k / 2) := by omega
          rw [← hkeq]
        · rw [testBit_or_iff, hd, testBit_singleton_iff]
          have hkodd : k = 2 * (k / 2) + 1 := by omega
          constructor
          · rintro (⟨j, hj, hjt⟩ | ht)
            · exact ⟨j, by omega, hjt⟩
            · exact ⟨k - 1, by omega, ht⟩
          · rintro ⟨j, hj, hjt⟩
            by_cases hjhalf : j < 2 * (k / 2)
            · exact Or.inl ⟨j, hjhalf, hjt⟩
            · have hjeq : j = k - 1 := by omega
              exact Or.inr (by simpa [hjeq] using hjt)

/-- A simple specification of the geometric sum, used only in its correctness proof. -/
def geoSeries (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ p * geoSeries p k + 1

theorem geoSeries_mul_add_one (p k : ℕ) :
    (2 ^ p - 1) * geoSeries p k + 1 = 2 ^ (k * p) := by
  have hb : 1 ≤ 2 ^ p := Nat.two_pow_pos p
  induction k with
  | zero => simp [geoSeries]
  | succ k ih =>
      calc
        (2 ^ p - 1) * geoSeries p (k + 1) + 1 =
            2 ^ p * ((2 ^ p - 1) * geoSeries p k + 1) := by
          simp [geoSeries, Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc,
            Nat.sub_add_cancel hb]
        _ = 2 ^ p * 2 ^ (k * p) := by rw [ih]
        _ = 2 ^ ((k + 1) * p) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
          exact Nat.mul_comm _ _

theorem testBit_geoSeries (p k t : ℕ) (hp : 0 < p) :
    (geoSeries p k).testBit t = true ↔ ∃ j < k, t = j * p := by
  have hp2 : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
  induction k generalizing t with
  | zero => simp [geoSeries]
  | succ k ih =>
      rw [geoSeries, Nat.testBit_two_pow_mul_add _ hp2]
      split_ifs with htp
      · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
        constructor
        · intro ht0
          exact ⟨0, by omega, by simpa using ht0⟩
        · rintro ⟨j, hj, hjt⟩
          by_cases hj0 : j = 0
          · simpa [hj0] using hjt
          · have hge : p ≤ j * p := by
              calc
                p = 1 * p := by simp
                _ ≤ j * p := Nat.mul_le_mul_right p (by omega)
            omega
      · apply Iff.trans (ih (t - p))
        constructor
        · rintro ⟨j, hj, hjt⟩
          refine ⟨j + 1, by omega, ?_⟩
          calc
            t = (t - p) + p := (Nat.sub_add_cancel (by omega)).symm
            _ = j * p + p := by rw [hjt]
            _ = (j + 1) * p := by simp [Nat.add_mul]
        · rintro ⟨j, hj, hjt⟩
          have hj0 : 0 < j := by
            by_contra hj0
            have hzero : j = 0 := by omega
            simp only [hzero, Nat.zero_mul] at hjt
            omega
          refine ⟨j - 1, by omega, ?_⟩
          rw [hjt, Nat.sub_mul, Nat.one_mul]

/-- Geometric bit pattern evaluated by one exact natural-number quotient. -/
def geoDiv (p k : ℕ) : ℕ := (2 ^ (k * p) - 1) / (2 ^ p - 1)

theorem geoDiv_eq_geoSeries (p k : ℕ) (hp : 0 < p) :
    geoDiv p k = geoSeries p k := by
  have hp2 : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
  have hmul : 2 ^ (k * p) - 1 = geoSeries p k * (2 ^ p - 1) := by
    rw [← geoSeries_mul_add_one p k]
    simp [Nat.mul_comm]
  exact Nat.div_eq_of_eq_mul_left (by omega) hmul

theorem testBit_geoDiv (p k t : ℕ) (hp : 0 < p) :
    (geoDiv p k).testBit t = true ↔ ∃ j < k, t = j * p := by
  rw [geoDiv_eq_geoSeries p k hp]
  exact testBit_geoSeries p k t hp

theorem geoDiv_eq_geo (p fuel k : ℕ) (hp : 0 < p) (hk : k < 2 ^ fuel) :
    geoDiv p k = geo p fuel k := by
  apply Nat.eq_of_testBit_eq
  intro t
  exact Bool.eq_iff_iff.mpr ((testBit_geoDiv p k t hp).trans (testBit_geo p fuel k t hk).symm)

theorem testBit_geoDiv_shift (p k off i : ℕ) (hp : 0 < p) :
    ((geoDiv p k) <<< off).testBit i = true ↔ ∃ j < k, i = off + j * p := by
  rw [testBit_shiftLeft_iff, testBit_geoDiv p k (i - off) hp]
  constructor
  · rintro ⟨hoi, j, hj, hji⟩
    refine ⟨j, hj, ?_⟩
    calc
      i = off + (i - off) := (Nat.add_sub_of_le hoi).symm
      _ = off + j * p := by rw [hji]
  · rintro ⟨j, hj, hji⟩
    refine ⟨?_, j, hj, ?_⟩
    · omega
    · rw [hji, Nat.add_sub_cancel_left]

theorem testBit_periodic_window (p width off i : ℕ) (hp : 0 < p) :
    (((geoDiv p (width / p + 1)) <<< off) &&& lowMask width).testBit i = true ↔
      i < width ∧ ∃ j, i = off + j * p := by
  rw [testBit_masked_iff, testBit_geoDiv_shift p (width / p + 1) off i hp]
  constructor
  · rintro ⟨⟨j, _, hji⟩, hi⟩
    exact ⟨hi, j, hji⟩
  · rintro ⟨hi, j, hji⟩
    refine ⟨⟨j, ?_, hji⟩, hi⟩
    have hjp : j * p ≤ width := by omega
    have hj : j ≤ width / p := (Nat.le_div_iff_mul_le hp).mpr hjp
    omega

end P8Certificate

/- SieveSupport -/

namespace P8Certificate

/-- A reference list whose equality to an explicit prime table is kernel-checkable. -/
def referenceOddPrimes (B : ℕ) : List ℕ :=
  (List.range (B + 1)).filter (fun p => decide (p.Prime ∧ p ≠ 2))

theorem mem_referenceOddPrimes {B p : ℕ} :
    p ∈ referenceOddPrimes B ↔ p ≤ B ∧ p.Prime ∧ p ≠ 2 := by
  constructor
  · intro h
    obtain ⟨hrange, hpred⟩ := List.mem_filter.mp h
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hrange), of_decide_eq_true hpred⟩
  · rintro ⟨hB, hp, htwo⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true ⟨hp, htwo⟩⟩

theorem referenceOddPrimes_odd {B p : ℕ} (hp : p ∈ referenceOddPrimes B) :
    p % 2 = 1 := by
  obtain ⟨_, hprime, htwo⟩ := mem_referenceOddPrimes.mp hp
  exact hprime.eq_two_or_odd.resolve_left htwo

theorem referenceOddPrimes_complete (B p : ℕ) (hp : p.Prime)
    (hB : p ≤ B) (h2 : p ≠ 2) : p ∈ referenceOddPrimes B :=
  mem_referenceOddPrimes.mpr ⟨hB, hp, h2⟩

/-- Trial division needs only prime divisors through the square root. -/
theorem prime_of_no_small_prime_divisor {n B : ℕ}
    (hn : 2 ≤ n) (hB : n < (B + 1) ^ 2)
    (htrial : ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ n) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hn, ?_⟩
  intro m hm hms hmd
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hps : p ≤ Nat.sqrt n := (Nat.le_of_dvd (by omega) hpm).trans hms
  have hs : Nat.sqrt n < B + 1 := Nat.sqrt_lt'.mpr hB
  exact htrial p hp (by omega) (hpm.trans hmd)

/-- An odd candidate can omit the divisor two from its trial-division list. -/
theorem prime_of_odd_trial_list {n B : ℕ} (ps : List ℕ)
    (hn : 2 ≤ n) (hodd : n % 2 = 1) (hB : n < (B + 1) ^ 2)
    (hcomplete : ∀ p : ℕ, p.Prime → p ≤ B → p ≠ 2 → p ∈ ps)
    (htrial : ∀ p ∈ ps, ¬ p ∣ n) : n.Prime := by
  apply prime_of_no_small_prime_divisor hn hB
  intro p hp hpB hpd
  by_cases hp2 : p = 2
  · subst p
    have hz := Nat.mod_eq_zero_of_dvd hpd
    omega
  · exact htrial p (hcomplete p hp hpB hp2) hpd

/-- Initial odd-index residue for multiples of an odd divisor. -/
def strikeOffset (N p : ℕ) : ℕ :=
  ((p - N % p) * ((p + 1) / 2)) % p

theorem strikeOffset_lt {N p : ℕ} (hp : 0 < p) : strikeOffset N p < p :=
  Nat.mod_lt _ hp

theorem two_mul_half_succ {p : ℕ} (hp : p % 2 = 1) :
    2 * ((p + 1) / 2) = p + 1 := by omega

theorem cast_strikeOffset (N p : ℕ) (hp : 0 < p) :
    (strikeOffset N p : ZMod p) = -(N : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) := by
  unfold strikeOffset
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt N hp).le]
  simp only [ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

/-- The residue computed by the sieve is exactly the residue of odd multiples. -/
theorem dvd_odd_value_iff {N p i : ℕ} (hp : p % 2 = 1) :
    p ∣ N + 2 * i ↔ i % p = strikeOffset N p := by
  have hpp : 0 < p := by omega
  have hhalf : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
    have hc := congrArg (fun x : ℕ => (x : ZMod p)) (two_mul_half_succ hp)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      ZMod.natCast_self, zero_add] using hc
  have hoff := cast_strikeOffset N p hpp
  constructor
  · intro hd
    have hz : (N : ZMod p) + 2 * (i : ZMod p) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        (ZMod.natCast_eq_zero_iff (N + 2 * i) p).mpr hd
    have heq : (i : ZMod p) = (strikeOffset N p : ZMod p) := by
      rw [hoff]
      calc
        (i : ZMod p) = (((p + 1) / 2 : ℕ) : ZMod p) *
            ((N : ZMod p) + 2 * (i : ZMod p)) -
            (N : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) := by
          linear_combination -(i : ZMod p) * hhalf
        _ = _ := by rw [hz]; simp
    simpa only [Nat.mod_eq_of_lt (strikeOffset_lt hpp)] using
      (ZMod.natCast_eq_natCast_iff' i (strikeOffset N p) p).mp heq
  · intro heq
    have hc : (i : ZMod p) = (strikeOffset N p : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' i (strikeOffset N p) p).mpr
        (by simpa only [Nat.mod_eq_of_lt (strikeOffset_lt hpp)] using heq)
    apply (ZMod.natCast_eq_zero_iff (N + 2 * i) p).mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hc, hoff]
    linear_combination -(N : ZMod p) * hhalf

/-- An in-range multiple occurs in the finite progression used by its sieve mask. -/
theorem divisor_has_strike_index {N W p i : ℕ} (hp : p % 2 = 1)
    (hi : i < W) (hd : p ∣ N + 2 * i) :
    strikeOffset N p < W ∧
      ∃ j < (W - 1 - strikeOffset N p) / p + 1,
        i = strikeOffset N p + j * p := by
  have hp0 : 0 < p := by omega
  have hmod := dvd_odd_value_iff hp |>.mp hd
  have hoff : strikeOffset N p ≤ i := by
    rw [← hmod]
    exact Nat.mod_le i p
  refine ⟨hoff.trans_lt hi, i / p, ?_, ?_⟩
  · have hmul : i / p * p ≤ W - 1 - strikeOffset N p := by
      have hdecomp := Nat.mod_add_div i p
      rw [hmod] at hdecomp
      rw [Nat.mul_comm (i / p) p]
      omega
    have hdiv := (Nat.le_div_iff_mul_le hp0).mpr hmul
    omega
  · have hdecomp := Nat.mod_add_div i p
    rw [hmod] at hdecomp
    simpa only [Nat.mul_comm] using hdecomp.symm

/-- Every bit which survives a complete divisor sieve represents a prime. -/
theorem prime_of_surviving_bit {N W B i board : ℕ} (ps : List ℕ)
    (hN : 2 ≤ N) (hodd : N % 2 = 1) (hi : i < W)
    (hbound : N + 2 * W ≤ (B + 1) ^ 2)
    (hcomplete : ∀ p : ℕ, p.Prime → p ≤ B → p ≠ 2 → p ∈ ps)
    (hmark : ∀ p ∈ ps, p ∣ N + 2 * i → board.testBit i = true)
    (hsurvive : board.testBit i = false) : (N + 2 * i).Prime := by
  apply prime_of_odd_trial_list ps (by omega) (by omega) (by omega) hcomplete
  intro p hmem hd
  have := hmark p hmem hd
  rw [hsurvive] at this
  contradiction

/-- A strided bit mask positioned at the first divisible odd candidate. -/
def sieveMarkWith (g : ℕ → ℕ → ℕ) (N W p : ℕ) : ℕ :=
  let off := strikeOffset N p
  if off < W then (g p ((W - 1 - off) / p + 1)) <<< off else 0

def compositeBoardWith (g : ℕ → ℕ → ℕ) (ps : List ℕ) (N W : ℕ) : ℕ :=
  orMasks (sieveMarkWith g N W) ps

def primeBoardWith (g : ℕ → ℕ → ℕ) (ps : List ℕ) (N W : ℕ) : ℕ :=
  lowMask W ^^^ compositeBoardWith g ps N W

theorem sieveMarkWith_covers {g : ℕ → ℕ → ℕ} {N W p i : ℕ}
    (hgeom : ∀ k j : ℕ, k ≤ W → j < k → (g p k).testBit (j * p) = true)
    (hp : p % 2 = 1) (hi : i < W) (hd : p ∣ N + 2 * i) :
    (sieveMarkWith g N W p).testBit i = true := by
  obtain ⟨hoff, j, hj, hij⟩ := divisor_has_strike_index hp hi hd
  have hcount : (W - 1 - strikeOffset N p) / p + 1 ≤ W := by
    have := Nat.div_le_self (W - 1 - strikeOffset N p) p
    omega
  unfold sieveMarkWith
  dsimp only
  rw [if_pos hoff]
  apply (testBit_shiftLeft_iff _ _ _).mpr
  refine ⟨by omega, ?_⟩
  have hsub : i - strikeOffset N p = j * p := by omega
  rw [hsub]
  exact hgeom _ j hcount hj

/-- A complete list of small odd primes certifies every surviving bit of a segment. -/
theorem primeBoardWith_sound {g : ℕ → ℕ → ℕ} {ps : List ℕ} {N W B i : ℕ}
    (hgeom : ∀ p ∈ ps, ∀ k j : ℕ, k ≤ W → j < k →
      (g p k).testBit (j * p) = true)
    (hoddps : ∀ p ∈ ps, p % 2 = 1)
    (hcomplete : ∀ p : ℕ, p.Prime → p ≤ B → p ≠ 2 → p ∈ ps)
    (hN : 2 ≤ N) (hodd : N % 2 = 1) (hi : i < W)
    (hbound : N + 2 * W ≤ (B + 1) ^ 2)
    (hbit : (primeBoardWith g ps N W).testBit i = true) :
    (N + 2 * i).Prime := by
  apply prime_of_surviving_bit (board := compositeBoardWith g ps N W)
    ps hN hodd hi hbound hcomplete
  · intro p hp hd
    apply testBit_orMasks_of_mem hp
    exact sieveMarkWith_covers (hgeom p hp) (hoddps p hp) hi hd
  · exact (testBit_complement_iff (compositeBoardWith g ps N W) W i hi).mp hbit

/-- The concrete division-based mask used for the checked computations. -/
def sieveMark (N W p : ℕ) : ℕ := sieveMarkWith geoDiv N W p

def compositeBoard (ps : List ℕ) (N W : ℕ) : ℕ :=
  compositeBoardWith geoDiv ps N W

def primeBoard (ps : List ℕ) (N W : ℕ) : ℕ :=
  primeBoardWith geoDiv ps N W

theorem primeBoard_sound {ps : List ℕ} {N W B i : ℕ}
    (hoddps : ∀ p ∈ ps, p % 2 = 1)
    (hcomplete : ∀ p : ℕ, p.Prime → p ≤ B → p ≠ 2 → p ∈ ps)
    (hN : 2 ≤ N) (hodd : N % 2 = 1) (hi : i < W)
    (hbound : N + 2 * W ≤ (B + 1) ^ 2)
    (hbit : (primeBoard ps N W).testBit i = true) :
    (N + 2 * i).Prime := by
  apply primeBoardWith_sound (g := geoDiv) (ps := ps) ?_ hoddps hcomplete
    hN hodd hi hbound hbit
  intro p hp k j _ hj
  have hp0 : 0 < p := by have := hoddps p hp; omega
  exact (testBit_geoDiv p k (j * p) hp0).mpr ⟨j, hj, rfl⟩

/-- Geometric masks independent of the segment origin can be computed once and reused. -/
def sieveTable (ps : List ℕ) (W : ℕ) : List (ℕ × ℕ) :=
  ps.map (fun p => (p, geoDiv p (W / p + 1)))

theorem sieveTable_entry {ps : List ℕ} {W p : ℕ} (hp : p ∈ ps) :
    (p, geoDiv p (W / p + 1)) ∈ sieveTable ps W := by
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem entries_of_sieveTable_eq {table : List (ℕ × ℕ)} {ps : List ℕ} {W : ℕ}
    (htable : table = sieveTable ps W) :
    ∀ p ∈ ps, ∃ M : ℕ, (p, M) ∈ table ∧ M = geoDiv p (W / p + 1) := by
  intro p hp
  refine ⟨geoDiv p (W / p + 1), ?_, rfl⟩
  rw [htable]
  exact sieveTable_entry hp

def compositeBoardTable (table : List (ℕ × ℕ)) (N : ℕ) : ℕ :=
  orMasks (fun pm => pm.2 <<< strikeOffset N pm.1) table

/-- Truncating the complemented board makes every true bit represent an in-range candidate. -/
def primeBoardTable (table : List (ℕ × ℕ)) (N W : ℕ) : ℕ :=
  (lowMask W ^^^ compositeBoardTable table N) &&& lowMask W

theorem cached_strike_covers {N W p i M : ℕ} (hp : p % 2 = 1)
    (hM : M = geoDiv p (W / p + 1)) (hi : i < W) (hd : p ∣ N + 2 * i) :
    (M <<< strikeOffset N p).testBit i = true := by
  have hp0 : 0 < p := by omega
  have hmod := dvd_odd_value_iff hp |>.mp hd
  have hoff : strikeOffset N p ≤ i := by
    rw [← hmod]
    exact Nat.mod_le i p
  have hdecomp := Nat.mod_add_div i p
  rw [hmod] at hdecomp
  have hj : i / p < W / p + 1 := by
    have := Nat.div_le_div_right hi.le (c := p)
    omega
  apply (testBit_shiftLeft_iff _ _ _).mpr
  refine ⟨hoff, ?_⟩
  rw [hM]
  apply (testBit_geoDiv p (W / p + 1) (i - strikeOffset N p) hp0).mpr
  refine ⟨i / p, hj, ?_⟩
  rw [Nat.mul_comm (i / p) p]
  omega

/-- Soundness of a cached table; no assumption about bits outside the segment is needed. -/
theorem primeBoardTable_sound {table : List (ℕ × ℕ)} {ps : List ℕ} {N W B : ℕ}
    (hentries : ∀ p ∈ ps, ∃ M : ℕ, (p, M) ∈ table ∧ M = geoDiv p (W / p + 1))
    (hcomplete : ∀ p : ℕ, p.Prime → p ≤ B → p ≠ 2 → p ∈ ps)
    (hN : 2 ≤ N) (hodd : N % 2 = 1)
    (hbound : N + 2 * W ≤ (B + 1) ^ 2)
    (i : ℕ) (hbit : (primeBoardTable table N W).testBit i = true) :
    (N + 2 * i).Prime := by
  obtain ⟨hxor, hi⟩ := (testBit_masked_iff
    (lowMask W ^^^ compositeBoardTable table N) W i).mp hbit
  have hsurvive := (testBit_complement_iff (compositeBoardTable table N) W i hi).mp hxor
  apply prime_of_no_small_prime_divisor (B := B) (by omega) (by omega)
  intro p hp hpB hpd
  by_cases hp2 : p = 2
  · subst p
    have hz := Nat.mod_eq_zero_of_dvd hpd
    omega
  · have hpodd := hp.eq_two_or_odd.resolve_left hp2
    obtain ⟨M, hmem, hM⟩ := hentries p (hcomplete p hp hpB hp2)
    have hm : (compositeBoardTable table N).testBit i = true :=
      testBit_orMasks_of_mem hmem (cached_strike_covers hpodd hM hi hpd)
    rw [hsurvive] at hm
    contradiction

end P8Certificate

/- InitialSupport -/

namespace P8Certificate

/-- Apply a finite block certificate at an arbitrary natural-number index in that block. -/
theorem block_certificate_apply {P : ℕ → Prop} {start length i : ℕ}
    (hcert : ∀ j : Fin length, P (start + j.val))
    (hlo : start ≤ i) (hhi : i < start + length) : P i := by
  have hj : i - start < length := by omega
  have h := hcert ⟨i - start, hj⟩
  simpa only [Nat.add_sub_of_le hlo] using h

/-- A fixed square-root bound keeps finite primality checks small. -/
theorem prime_of_bounded_divisor_tests {n B : ℕ} (hn : 2 ≤ n)
    (hbound : n < (B + 1) ^ 2)
    (htrial : ∀ d : Fin (B + 1), 2 ≤ d.val → d.val * d.val ≤ n → ¬ d.val ∣ n) :
    n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hn, ?_⟩
  intro d hd hds
  have hsq : Nat.sqrt n < B + 1 := Nat.sqrt_lt'.mpr hbound
  exact htrial ⟨d, hds.trans_lt hsq⟩ hd (Nat.le_sqrt.mp hds)

/-- Reinstate the odd trial primes which the initial sieve strikes out themselves. -/
def initialPrimeRestoration (ps : List ℕ) : ℕ :=
  orMasks (fun p => 1 <<< ((p - 3) / 2)) ps

theorem initialPrimeRestoration_sound {ps : List ℕ} {i : ℕ}
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, p % 2 = 1)
    (hbit : (initialPrimeRestoration ps).testBit i = true) :
    (3 + 2 * i).Prime := by
  obtain ⟨p, hp, hpi⟩ := exists_of_testBit_orMasks hbit
  have hip : i = (p - 3) / 2 := (testBit_singleton_iff _ _).mp hpi
  have hp2 := (hprime p hp).two_le
  have hpodd := hodd p hp
  have heq : 3 + 2 * i = p := by omega
  rw [heq]
  exact hprime p hp

/-- The restored initial table is cropped to its intended interval. -/
def restoredInitialBoard (bits width : ℕ) (ps : List ℕ) : ℕ :=
  (bits ||| initialPrimeRestoration ps) &&& lowMask width

theorem restoredInitialBoard_bit_lt {bits width i : ℕ} {ps : List ℕ}
    (hbit : (restoredInitialBoard bits width ps).testBit i = true) : i < width :=
  ((testBit_masked_iff _ _ _).mp hbit).2

theorem restoredInitialBoard_sound {bits width : ℕ} {ps : List ℕ}
    (hsound : ∀ i : ℕ, bits.testBit i = true → (3 + 2 * i).Prime)
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, p % 2 = 1) :
    ∀ i : ℕ, (restoredInitialBoard bits width ps).testBit i = true →
      (3 + 2 * i).Prime := by
  intro i hbit
  have hmem := ((testBit_masked_iff _ _ _).mp hbit).1
  rcases (testBit_or_iff _ _ _).mp hmem with hbase | hrestored
  · exact hsound i hbase
  · exact initialPrimeRestoration_sound hprime hodd hrestored

theorem restoredInitialBoard_sound_of_bounded {bits width : ℕ} {ps : List ℕ}
    (hsound : ∀ i : ℕ, i < width → bits.testBit i = true → (3 + 2 * i).Prime)
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, p % 2 = 1) :
    ∀ i : ℕ, (restoredInitialBoard bits width ps).testBit i = true →
      (3 + 2 * i).Prime := by
  intro i hbit
  obtain ⟨hmem, hi⟩ := (testBit_masked_iff _ _ _).mp hbit
  rcases (testBit_or_iff _ _ _).mp hmem with hbase | hrestored
  · exact hsound i hi hbase
  · exact initialPrimeRestoration_sound hprime hodd hrestored

/-- Cropping turns a bounded soundness statement into an unbounded one. -/
theorem cropped_prime_table_sound {base bits width : ℕ}
    (hsound : ∀ i : ℕ, i < width → bits.testBit i = true → (base + 2 * i).Prime) :
    ∀ i : ℕ, (bits &&& lowMask width).testBit i = true → (base + 2 * i).Prime := by
  intro i hbit
  obtain ⟨hmem, hi⟩ := (testBit_masked_iff _ _ _).mp hbit
  exact hsound i hi hmem

end P8Certificate

/- SmallSieveSupport -/

namespace P8Certificate

/-- Every set bit in a periodic strike mask is a multiple of its odd divisor. -/
theorem cached_strike_divides {N W p i : ℕ} (hp : p % 2 = 1)
    (hbit : ((geoDiv p (W / p + 1)) <<< strikeOffset N p).testBit i = true) :
    p ∣ N + 2 * i := by
  have hp0 : 0 < p := by omega
  obtain ⟨j, hj, hji⟩ := (testBit_geoDiv_shift p (W / p + 1)
    (strikeOffset N p) i hp0).mp hbit
  apply (dvd_odd_value_iff hp).mpr
  rw [hji, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (strikeOffset_lt hp0)

/-- A prime not listed among the divisors survives the complete cached sieve. -/
theorem primeBoardTable_complete {ps : List ℕ} {N W i : ℕ}
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, p % 2 = 1)
    (hi : i < W) (hq : (N + 2 * i).Prime) (hnot : N + 2 * i ∉ ps) :
    (primeBoardTable (sieveTable ps W) N W).testBit i = true := by
  apply (testBit_masked_iff _ _ _).mpr
  refine ⟨(testBit_complement_iff _ _ _ hi).mpr ?_, hi⟩
  apply Bool.eq_false_iff.mpr
  intro hbad
  obtain ⟨pm, hpm, hbit⟩ := exists_of_testBit_orMasks hbad
  obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hpm
  subst pm
  have hdiv := cached_strike_divides (hodd p hp) hbit
  rcases (Nat.dvd_prime hq).mp hdiv with hp1 | heq
  · have := (hprime p hp).two_le
    omega
  · exact hnot (heq ▸ hp)

/-- Restoring the trial primes gives every prime in the initial segment. -/
theorem restoredInitialBoard_complete {ps : List ℕ} {W i : ℕ}
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, p % 2 = 1)
    (hi : i < W) (hq : (3 + 2 * i).Prime) :
    (restoredInitialBoard (primeBoardTable (sieveTable ps W) 3 W) W ps).testBit i = true := by
  apply (testBit_masked_iff _ _ _).mpr
  refine ⟨(testBit_or_iff _ _ _).mpr ?_, hi⟩
  by_cases hmem : 3 + 2 * i ∈ ps
  · apply Or.inr
    apply testBit_orMasks_of_mem hmem
    exact (testBit_singleton_iff _ _).mpr (by omega)
  · exact Or.inl (primeBoardTable_complete hprime hodd hi hq hmem)

end P8Certificate

/- SmallPrimes -/

namespace P8Certificate

namespace SmallPrimesData

def tinyPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem tinyPrimes_eq_reference : tinyPrimes = referenceOddPrimes 181 := by
  decide +kernel

theorem tinyPrimes_prime (p : ℕ) (hp : p ∈ tinyPrimes) : p.Prime := by
  rw [tinyPrimes_eq_reference] at hp
  exact (mem_referenceOddPrimes.mp hp).2.1

theorem tinyPrimes_odd (p : ℕ) (hp : p ∈ tinyPrimes) : p % 2 = 1 := by
  rw [tinyPrimes_eq_reference] at hp
  exact referenceOddPrimes_odd hp

theorem tinyPrimes_complete (p : ℕ) (hp : p.Prime)
    (hB : p ≤ 181) (h2 : p ≠ 2) : p ∈ tinyPrimes := by
  rw [tinyPrimes_eq_reference]
  exact referenceOddPrimes_complete 181 p hp hB h2

/-- The finite sieve contains precisely the odd primes through 32768. -/
def smallPrimeSieveBits : ℕ := 0x200069024000240821901129800b0014904100182430802994820582580002902802106420406006010922590030090422120000010110810c00080480180420d80104014890100480424016102c008a2000000002d100200a4c10002512c245000a6804d10180010c24104812000490022900402086130c208900221200040948824209240000808068108220b00300805001060040120149020061208041121208801a04a49804104020300240041004a0000c94102810102000c820120001064008a0104122c00094002010802122410c34010112404484020110420c841240909900200205000968800100820248220045101200a40a0104c009044840268905305241304328028120204044a01909000060004308960000021108060104001061848209005100a0404896006022100014014894c125065a0002980802404090006000430c02004c00882500c200048008800101a4120c00102410000404034102930104090092004d00480430c06084822080480400992c325820048900024020a01000828840108244844901021100a20a0016182100902490882004d10100020822816020804530484080900c80100c801141220204204908148209825808028100000064a44041804024225008360000225221000241909004a4084080802c020021940840161008201148020848205020200209124100044100801005024221008a00140324041304008820000800144240120308040a08b49124209025048829020008261244a0800d12082024896004000c264000b40948205a21900208008104040804001820124840b04201001009a20244041020104845a0c329108021804808120024320000940148804304a2190420116032000034026100420182024880082420c02400014116c104020000a0106902906030494106502124080804880402084510c02814102424184082010820c000b0c308960009a05348100008104a4580012016800122004012100d109225008120801300045b0806014110880584480880000c020304b4106102080400c101048001064208300160001840144a0086922500084022080c100804a0834092920804414026102c12182084480180122180120880814c104221848020000009204904861001209264848b6810532000020422080910824134006012030080004ca0102402880120410006c100021004000129020224104821044200200800940008301a04208029149020a0114082080d20c020b00a4904420802434c00882030d800200329060109864108041061004064008308809001821800140860328041004209925009041808b48044224a0130000804400d064044008121120200248b2100930100494806094400106410010014120800530082980c105000248900840024a00340929000209821204020009028064800b40000304044940b6800800484030400814920ca01000048925024821b4000014520d821048060844204040a00921141020844a0c20184910c265008908049020821908121128220040a00040825109000944301105220205144929128101020a04b2000c001a64a0404084020c245148300801205804208001900204200a04a40001005840900a01860005000308960168100860044220164009860b4c200809120240840808108104224908029060204001940a0900110882180014914500482520004092800d805244820165128000208260844201205008848804124a01308248809304244944809028228841a00140900208a2430c101120001a24004b2800c009a0014012184832502484014004d224825800041060308a0080082802910006004404990500520410484080c008a41044829140020200b0c201068025061840100109120221800241901324240004221008129060140149045024a20044001808304205a00b00044008204b0886080d12500410082894432004530432006000c000240221901205041904a0910520c02520c00886020906520810000512084090496006c321240900268144021a0080c120941220a40a4024100110982034c001904229000240160864305005008929049128a24048340860221005848820001205065000308908008240b40a4012c30804114810012422c821204009808001060a44120169020824800a00068205205148a00940205064a0c32892110ca0190080900800806030830810002522134090804400c824004208141120a4494c300025101064808b4010c301800a0426184832020104402990d008800108a0180120022124c84892430426484022916002104430882184902522014012000810500480c329941224845000268024229021b4c04000422920014c160164009a41a4492000502102480c82002d008221140900049304a0110406194902c244b04240824200040a0cb4004402980410484996020124404830016902180494806082402122184000890c32186190800806812c041304809801325820040141965008a0434086012810c80124422902c101244a4086106132c24110036880802406030c141949300041b0022890520d00080c200941208a0510c001928104224844029128101a60840a2184d12d24584082880c100265108040029104a04904a69025320060a48b0116022500100886980c10d82420430916912006030092086d204044108348049221821a0034802132ca05144a4110412d841344b4084022480004c169960108264a0892110c009224b4026184c328244940928845005a05a04361821028a45244221128325841a4c90992120182514416894c308a25244b0902d021a6490cb4106c325261940b6894d325a65b7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem smallPrimeSieveBits_eq : smallPrimeSieveBits =
    restoredInitialBoard (primeBoardTable (sieveTable tinyPrimes 16383) 3 16383)
      16383 tinyPrimes := by
  decide +kernel

theorem smallPrimeSieveBits_sound (i : ℕ)
    (hbit : smallPrimeSieveBits.testBit i = true) : (3 + 2 * i).Prime := by
  rw [smallPrimeSieveBits_eq] at hbit
  have hs : ∀ i, (primeBoardTable (sieveTable tinyPrimes 16383) 3 16383).testBit i = true →
      (3 + 2 * i).Prime :=
    primeBoardTable_sound (ps := tinyPrimes) (B := 181) (entries_of_sieveTable_eq rfl)
      tinyPrimes_complete (by decide) (by decide) (by decide)
  exact restoredInitialBoard_sound hs tinyPrimes_prime tinyPrimes_odd i hbit

theorem smallPrimeSieveBits_complete {i : ℕ} (hi : i < 16383)
    (hq : (3 + 2 * i).Prime) : smallPrimeSieveBits.testBit i = true := by
  rw [smallPrimeSieveBits_eq]
  exact restoredInitialBoard_complete tinyPrimes_prime tinyPrimes_odd hi hq

def block00 : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
  293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383,
  389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
  479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577,
  587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661,
  673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769,
  773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
  881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983,
  991, 997, 1009, 1013, 1019, 1021]

def block01 : List ℕ := [
  1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117,
  1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231,
  1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327,
  1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459,
  1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567,
  1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667,
  1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787,
  1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907,
  1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027,
  2029, 2039]

def block02 : List ℕ := [
  2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143,
  2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281,
  2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383,
  2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
  2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
  2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731,
  2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851,
  2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971,
  2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067]

def block03 : List ℕ := [
  3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209,
  3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329,
  3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461,
  3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559,
  3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677,
  3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803,
  3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923,
  3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051,
  4057, 4073, 4079, 4091, 4093]

def block04 : List ℕ := [
  4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229,
  4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349,
  4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483,
  4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
  4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733,
  4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889,
  4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999,
  5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113,
  5119]

def block05 : List ℕ := [
  5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279,
  5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417,
  5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521,
  5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657,
  5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791,
  5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881,
  5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053,
  6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143]

def block06 : List ℕ := [
  6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271,
  6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373,
  6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551,
  6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679,
  6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803,
  6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947,
  6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043,
  7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159]

def block07 : List ℕ := [
  7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307,
  7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477,
  7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573,
  7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691,
  7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841,
  7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963,
  7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117,
  8123, 8147, 8161, 8167, 8171, 8179, 8191]

def block08 : List ℕ := [
  8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311,
  8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461,
  8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623,
  8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731,
  8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849,
  8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001,
  9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137,
  9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209]

def block09 : List ℕ := [
  9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343,
  9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463,
  9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619,
  9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743,
  9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859,
  9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037,
  10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159,
  10163, 10169, 10177, 10181, 10193, 10211, 10223]

def block10 : List ℕ := [
  10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337,
  10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499,
  10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651,
  10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789,
  10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939,
  10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087,
  11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243,
  11251, 11257, 11261]

def block11 : List ℕ := [
  11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411,
  11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551,
  11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719,
  11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863,
  11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981,
  11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119,
  12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269,
  12277, 12281]

def block12 : List ℕ := [
  12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433,
  12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547,
  12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671,
  12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823,
  12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967,
  12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103,
  13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241,
  13249, 13259, 13267, 13291, 13297, 13309]

def block13 : List ℕ := [
  13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457,
  13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619,
  13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729,
  13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879,
  13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029,
  14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197,
  14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327]

def block14 : List ℕ := [
  14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461,
  14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621,
  14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741,
  14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867,
  14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017,
  15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161,
  15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289,
  15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359]

def block15 : List ℕ := [
  15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493,
  15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643,
  15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767,
  15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907,
  15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067,
  16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217,
  16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369,
  16381]

def block16 : List ℕ := [
  16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547,
  16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691,
  16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871,
  16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993,
  17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137,
  17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317,
  17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401]

def block17 : List ℕ := [
  17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539,
  17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683,
  17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851,
  17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981,
  17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127,
  18131, 18133, 18143, 18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253,
  18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397,
  18401, 18413, 18427]

def block18 : List ℕ := [
  18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553,
  18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749,
  18757, 18773, 18787, 18793, 18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947,
  18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121,
  19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267,
  19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423,
  19427, 19429, 19433, 19441, 19447]

def block19 : List ℕ := [
  19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571,
  19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751,
  19753, 19759, 19763, 19777, 19793, 19801, 19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891,
  19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023,
  20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149,
  20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287, 20297, 20323, 20327,
  20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443,
  20477, 20479]

def block20 : List ℕ := [
  20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641,
  20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753, 20759, 20771, 20773, 20789,
  20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903, 20921, 20929, 20939, 20947, 20959,
  20963, 20981, 20983, 21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059, 21061, 21067, 21089, 21101,
  21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193, 21211, 21221, 21227,
  21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383, 21391, 21397,
  21401, 21407, 21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503]

def block21 : List ℕ := [
  21517, 21521, 21523, 21529, 21557, 21559, 21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613,
  21617, 21647, 21649, 21661, 21673, 21683, 21701, 21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773,
  21787, 21799, 21803, 21817, 21821, 21839, 21841, 21851, 21859, 21863, 21871, 21881, 21893, 21911, 21929,
  21937, 21943, 21961, 21977, 21991, 21997, 22003, 22013, 22027, 22031, 22037, 22039, 22051, 22063, 22067,
  22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147, 22153, 22157, 22159, 22171, 22189,
  22193, 22229, 22247, 22259, 22271, 22273, 22277, 22279, 22283, 22291, 22303, 22307, 22343, 22349, 22367,
  22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483, 22501, 22511]

def block22 : List ℕ := [
  22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637, 22639, 22643, 22651, 22669,
  22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787,
  22807, 22811, 22817, 22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963,
  22973, 22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071,
  23081, 23087, 23099, 23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227,
  23251, 23269, 23279, 23291, 23293, 23297, 23311, 23321, 23327, 23333, 23339, 23357, 23369, 23371, 23399,
  23417, 23431, 23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549]

def block23 : List ℕ := [
  23557, 23561, 23563, 23567, 23581, 23593, 23599, 23603, 23609, 23623, 23627, 23629, 23633, 23663, 23669,
  23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761, 23767, 23773, 23789, 23801, 23813,
  23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899, 23909, 23911, 23917, 23929,
  23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077,
  24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137, 24151, 24169, 24179, 24181, 24197,
  24203, 24223, 24229, 24239, 24247, 24251, 24281, 24317, 24329, 24337, 24359, 24371, 24373, 24379, 24391,
  24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499, 24509, 24517, 24527, 24533, 24547,
  24551, 24571]

def block24 : List ℕ := [
  24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767,
  24781, 24793, 24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923,
  24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097,
  25111, 25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237, 25243,
  25247, 25253, 25261, 25301, 25303, 25307, 25309, 25321, 25339, 25343, 25349, 25357, 25367, 25373, 25391,
  25409, 25411, 25423, 25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541, 25561, 25577,
  25579, 25583, 25589]

def block25 : List ℕ := [
  25601, 25603, 25609, 25621, 25633, 25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717, 25733,
  25741, 25747, 25759, 25763, 25771, 25793, 25799, 25801, 25819, 25841, 25847, 25849, 25867, 25873, 25889,
  25903, 25913, 25919, 25931, 25933, 25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021,
  26029, 26041, 26053, 26083, 26099, 26107, 26111, 26113, 26119, 26141, 26153, 26161, 26171, 26177, 26183,
  26189, 26203, 26209, 26227, 26237, 26249, 26251, 26261, 26263, 26267, 26293, 26297, 26309, 26317, 26321,
  26339, 26347, 26357, 26371, 26387, 26393, 26399, 26407, 26417, 26423, 26431, 26437, 26449, 26459, 26479,
  26489, 26497, 26501, 26513, 26539, 26557, 26561, 26573, 26591, 26597]

def block26 : List ℕ := [
  26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693, 26699, 26701, 26711, 26713, 26717, 26723,
  26729, 26731, 26737, 26759, 26777, 26783, 26801, 26813, 26821, 26833, 26839, 26849, 26861, 26863, 26879,
  26881, 26891, 26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959, 26981, 26987, 26993, 27011, 27017,
  27031, 27043, 27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143, 27179, 27191,
  27197, 27211, 27239, 27241, 27253, 27259, 27271, 27277, 27281, 27283, 27299, 27329, 27337, 27361, 27367,
  27397, 27407, 27409, 27427, 27431, 27437, 27449, 27457, 27479, 27481, 27487, 27509, 27527, 27529, 27539,
  27541, 27551, 27581, 27583, 27611, 27617, 27631, 27647]

def block27 : List ℕ := [
  27653, 27673, 27689, 27691, 27697, 27701, 27733, 27737, 27739, 27743, 27749, 27751, 27763, 27767, 27773,
  27779, 27791, 27793, 27799, 27803, 27809, 27817, 27823, 27827, 27847, 27851, 27883, 27893, 27901, 27917,
  27919, 27941, 27943, 27947, 27953, 27961, 27967, 27983, 27997, 28001, 28019, 28027, 28031, 28051, 28057,
  28069, 28081, 28087, 28097, 28099, 28109, 28111, 28123, 28151, 28163, 28181, 28183, 28201, 28211, 28219,
  28229, 28277, 28279, 28283, 28289, 28297, 28307, 28309, 28319, 28349, 28351, 28387, 28393, 28403, 28409,
  28411, 28429, 28433, 28439, 28447, 28463, 28477, 28493, 28499, 28513, 28517, 28537, 28541, 28547, 28549,
  28559, 28571, 28573, 28579, 28591, 28597, 28603, 28607, 28619, 28621, 28627, 28631, 28643, 28649, 28657,
  28661, 28663, 28669]

def block28 : List ℕ := [
  28687, 28697, 28703, 28711, 28723, 28729, 28751, 28753, 28759, 28771, 28789, 28793, 28807, 28813, 28817,
  28837, 28843, 28859, 28867, 28871, 28879, 28901, 28909, 28921, 28927, 28933, 28949, 28961, 28979, 29009,
  29017, 29021, 29023, 29027, 29033, 29059, 29063, 29077, 29101, 29123, 29129, 29131, 29137, 29147, 29153,
  29167, 29173, 29179, 29191, 29201, 29207, 29209, 29221, 29231, 29243, 29251, 29269, 29287, 29297, 29303,
  29311, 29327, 29333, 29339, 29347, 29363, 29383, 29387, 29389, 29399, 29401, 29411, 29423, 29429, 29437,
  29443, 29453, 29473, 29483, 29501, 29527, 29531, 29537, 29567, 29569, 29573, 29581, 29587, 29599, 29611,
  29629, 29633, 29641, 29663, 29669, 29671, 29683]

def block29 : List ℕ := [
  29717, 29723, 29741, 29753, 29759, 29761, 29789, 29803, 29819, 29833, 29837, 29851, 29863, 29867, 29873,
  29879, 29881, 29917, 29921, 29927, 29947, 29959, 29983, 29989, 30011, 30013, 30029, 30047, 30059, 30071,
  30089, 30091, 30097, 30103, 30109, 30113, 30119, 30133, 30137, 30139, 30161, 30169, 30181, 30187, 30197,
  30203, 30211, 30223, 30241, 30253, 30259, 30269, 30271, 30293, 30307, 30313, 30319, 30323, 30341, 30347,
  30367, 30389, 30391, 30403, 30427, 30431, 30449, 30467, 30469, 30491, 30493, 30497, 30509, 30517, 30529,
  30539, 30553, 30557, 30559, 30577, 30593, 30631, 30637, 30643, 30649, 30661, 30671, 30677, 30689, 30697,
  30703, 30707, 30713]

def block30 : List ℕ := [
  30727, 30757, 30763, 30773, 30781, 30803, 30809, 30817, 30829, 30839, 30841, 30851, 30853, 30859, 30869,
  30871, 30881, 30893, 30911, 30931, 30937, 30941, 30949, 30971, 30977, 30983, 31013, 31019, 31033, 31039,
  31051, 31063, 31069, 31079, 31081, 31091, 31121, 31123, 31139, 31147, 31151, 31153, 31159, 31177, 31181,
  31183, 31189, 31193, 31219, 31223, 31231, 31237, 31247, 31249, 31253, 31259, 31267, 31271, 31277, 31307,
  31319, 31321, 31327, 31333, 31337, 31357, 31379, 31387, 31391, 31393, 31397, 31469, 31477, 31481, 31489,
  31511, 31513, 31517, 31531, 31541, 31543, 31547, 31567, 31573, 31583, 31601, 31607, 31627, 31643, 31649,
  31657, 31663, 31667, 31687, 31699, 31721, 31723, 31727, 31729, 31741]

def block31 : List ℕ := [
  31751, 31769, 31771, 31793, 31799, 31817, 31847, 31849, 31859, 31873, 31883, 31891, 31907, 31957, 31963,
  31973, 31981, 31991, 32003, 32009, 32027, 32029, 32051, 32057, 32059, 32063, 32069, 32077, 32083, 32089,
  32099, 32117, 32119, 32141, 32143, 32159, 32173, 32183, 32189, 32191, 32203, 32213, 32233, 32237, 32251,
  32257, 32261, 32297, 32299, 32303, 32309, 32321, 32323, 32327, 32341, 32353, 32359, 32363, 32369, 32371,
  32377, 32381, 32401, 32411, 32413, 32423, 32429, 32441, 32443, 32467, 32479, 32491, 32497, 32503, 32507,
  32531, 32533, 32537, 32561, 32563, 32569, 32573, 32579, 32587, 32603, 32609, 32611, 32621, 32633, 32647,
  32653, 32687, 32693, 32707, 32713, 32717, 32719, 32749]

end SmallPrimesData

open SmallPrimesData

def smallPrimes : List ℕ :=
  block00 ++ block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem smallPrimes_shape_check :
    smallPrimes.all (fun p => decide (3 ≤ p ∧ p % 2 = 1 ∧ p ≤ 32768)) = true := by
  decide +kernel

theorem smallPrimes_shape (p : ℕ) (hp : p ∈ smallPrimes) :
    3 ≤ p ∧ p % 2 = 1 ∧ p ≤ 32768 :=
  of_decide_eq_true (List.all_eq_true.mp smallPrimes_shape_check p hp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem smallPrimes_bits : initialPrimeRestoration smallPrimes = smallPrimeSieveBits := by
  decide +kernel

theorem smallPrimes_odd (p : ℕ) (hp : p ∈ smallPrimes) : p % 2 = 1 :=
  (smallPrimes_shape p hp).2.1

theorem smallPrimes_prime (p : ℕ) (hp : p ∈ smallPrimes) : p.Prime ∧ p ≠ 2 := by
  have hshape := smallPrimes_shape p hp
  let i := (p - 3) / 2
  have hbit : (initialPrimeRestoration smallPrimes).testBit i = true :=
    testBit_orMasks_of_mem hp ((testBit_singleton_iff _ _).mpr rfl)
  rw [smallPrimes_bits] at hbit
  have hprime := smallPrimeSieveBits_sound i hbit
  have heq : 3 + 2 * i = p := by dsimp [i]; omega
  rw [heq] at hprime
  exact ⟨hprime, by omega⟩

theorem smallPrimes_complete (p : ℕ) (hp : p.Prime)
    (hB : p ≤ 32768) (h2 : p ≠ 2) : p ∈ smallPrimes := by
  have hpodd := hp.eq_two_or_odd.resolve_left h2
  have hp2 := hp.two_le
  let i := (p - 3) / 2
  have hi : i < 16383 := by dsimp [i]; omega
  have heq : 3 + 2 * i = p := by dsimp [i]; omega
  have hbit : smallPrimeSieveBits.testBit i = true :=
    smallPrimeSieveBits_complete hi (heq.symm ▸ hp)
  rw [← smallPrimes_bits] at hbit
  obtain ⟨q, hq, hqi⟩ := exists_of_testBit_orMasks hbit
  have hiq := (testBit_singleton_iff _ _).mp hqi
  have hqshape := smallPrimes_shape q hq
  have hqp : q = p := by dsimp [i] at hiq; omega
  simpa only [hqp] using hq

theorem smallPrimes_mem_iff {p : ℕ} :
    p ∈ smallPrimes ↔ p ≤ 32768 ∧ p.Prime ∧ p ≠ 2 := by
  constructor
  · intro hp
    exact ⟨(smallPrimes_shape p hp).2.2, smallPrimes_prime p hp⟩
  · rintro ⟨hB, hp, h2⟩
    exact smallPrimes_complete p hp hB h2

def allSmallPrimes : List ℕ := 2 :: smallPrimes

theorem allSmallPrimes_prime (p : ℕ) (hp : p ∈ allSmallPrimes) : p.Prime := by
  obtain rfl | hp := List.mem_cons.mp hp
  · exact Nat.prime_two
  · exact (smallPrimes_prime p hp).1

theorem allSmallPrimes_complete (p : ℕ) (hp : p.Prime)
    (hB : p ≤ 32768) : p ∈ allSmallPrimes := by
  by_cases h2 : p = 2
  · subst p
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem 2 (smallPrimes_complete p hp hB h2)

end P8Certificate

/- TargetSupport -/

namespace P8Certificate

/-- An explicit symmetric prime pair contributes to the exact upstream count. -/
theorem positive_of_prime_pair {n p : ℕ}
    (hp : p.Prime)
    (hl : (n - (p * (if n % 2 = 1 then 1 else 2) - 1)).Prime)
    (hr : (n + (p * (if n % 2 = 1 then 1 else 2) - 1)).Prime) :
    0 < OeisA261627.a n := by
  have hk : p * (if n % 2 = 1 then 1 else 2) - 1 < n := by
    have := hl.two_le
    omega
  have hpn : p < n + 1 := by
    split_ifs at hk with h
    · simp only [mul_one] at hk
      omega
    · omega
  exact Finset.card_pos.mpr ⟨p,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpn, hp, hk, hl, hr⟩⟩

/-- A prime table is sound when every set bit denotes an odd prime in its interval. -/
def PrimeTableSound (base bits : ℕ) : Prop :=
  ∀ i : ℕ, bits.testBit i = true → (base + 2 * i).Prime

/-- Odd centres use displacement `p - 1`.  The margin prevents truncated subtraction. -/
theorem positive_odd_center {base bits margin i p : ℕ}
    (hbase : base % 2 = 1) (hsound : PrimeTableSound base bits)
    (hp : p.Prime) (hpodd : p % 2 = 1)
    (hmargin : (p - 1) / 2 ≤ margin)
    (hl : bits.testBit (margin - (p - 1) / 2 + i) = true)
    (hr : bits.testBit (margin + (p - 1) / 2 + i) = true) :
    0 < OeisA261627.a (base + 2 * (margin + i)) := by
  have hparity : (base + 2 * (margin + i)) % 2 = 1 := by omega
  have hpdecomp : p - 1 = 2 * ((p - 1) / 2) := by omega
  apply positive_of_prime_pair hp
  · simpa only [if_pos hparity, mul_one,
      show base + 2 * (margin + i) - (p - 1) =
        base + 2 * (margin - (p - 1) / 2 + i) by omega] using hsound _ hl
  · simpa only [if_pos hparity, mul_one,
      show base + 2 * (margin + i) + (p - 1) =
        base + 2 * (margin + (p - 1) / 2 + i) by omega] using hsound _ hr

/-- Even centres use displacement `2 * p - 1`. -/
theorem positive_even_center {base bits margin i p : ℕ}
    (hbase : base % 2 = 1) (hsound : PrimeTableSound base bits)
    (hp : p.Prime) (hmargin : p ≤ margin)
    (hl : bits.testBit (margin - p + i) = true)
    (hr : bits.testBit (margin + p - 1 + i) = true) :
    0 < OeisA261627.a (base + 2 * (margin + i) - 1) := by
  have hp2 := hp.two_le
  have hbasepos : 1 ≤ base := by omega
  have hparity : (base + 2 * (margin + i) - 1) % 2 ≠ 1 := by omega
  apply positive_of_prime_pair hp
  · simpa only [if_neg hparity,
      show base + 2 * (margin + i) - 1 - (p * 2 - 1) =
        base + 2 * (margin - p + i) by omega] using hsound _ hl
  · simpa only [if_neg hparity,
      show base + 2 * (margin + i) - 1 + (p * 2 - 1) =
        base + 2 * (margin + p - 1 + i) by omega] using hsound _ hr

end P8Certificate

/- CoverageSupport -/

namespace P8Certificate

def oddPairCoverage (bits margin : ℕ) (ps : List ℕ) : ℕ :=
  orMasks (fun p =>
    (bits >>> (margin - (p - 1) / 2)) &&&
      (bits >>> (margin + (p - 1) / 2))) ps

def evenPairCoverage (bits margin : ℕ) (ps : List ℕ) : ℕ :=
  orMasks (fun p =>
    (bits >>> (margin - p)) &&& (bits >>> (margin + p - 1))) ps

theorem positive_odd_of_coverage {base bits margin width i : ℕ} {ps : List ℕ}
    (hbase : base % 2 = 1) (hsound : PrimeTableSound base bits)
    (hprime : ∀ p ∈ ps, p.Prime)
    (hodd : ∀ p ∈ ps, p % 2 = 1)
    (hmargin : ∀ p ∈ ps, (p - 1) / 2 ≤ margin)
    (hcover : oddPairCoverage bits margin ps &&& lowMask width = lowMask width)
    (hi : i < width) :
    0 < OeisA261627.a (base + 2 * (margin + i)) := by
  obtain ⟨p, hp, hl, hr⟩ := exists_shifted_pair_of_cover hcover hi
  exact positive_odd_center hbase hsound (hprime p hp) (hodd p hp)
    (hmargin p hp) hl hr

theorem positive_even_of_coverage {base bits margin width i : ℕ} {ps : List ℕ}
    (hbase : base % 2 = 1) (hsound : PrimeTableSound base bits)
    (hprime : ∀ p ∈ ps, p.Prime)
    (hmargin : ∀ p ∈ ps, p ≤ margin)
    (hcover : evenPairCoverage bits margin ps &&& lowMask width = lowMask width)
    (hi : i < width) :
    0 < OeisA261627.a (base + 2 * (margin + i) - 1) := by
  obtain ⟨p, hp, hl, hr⟩ := exists_shifted_pair_of_cover hcover hi
  exact positive_even_center hbase hsound (hprime p hp) (hmargin p hp) hl hr

/-- The two masks certify every natural-number centre in their common interval. -/
theorem positive_interval_of_coverage {base bits margin width n : ℕ}
    {oddPrimes evenPrimes : List ℕ}
    (hbase : base % 2 = 1) (hsound : PrimeTableSound base bits)
    (hoprime : ∀ p ∈ oddPrimes, p.Prime)
    (hoodd : ∀ p ∈ oddPrimes, p % 2 = 1)
    (homargin : ∀ p ∈ oddPrimes, (p - 1) / 2 ≤ margin)
    (heprime : ∀ p ∈ evenPrimes, p.Prime)
    (hemargin : ∀ p ∈ evenPrimes, p ≤ margin)
    (hocover : oddPairCoverage bits margin oddPrimes &&& lowMask width = lowMask width)
    (hecover : evenPairCoverage bits margin evenPrimes &&& lowMask width = lowMask width)
    (hlo : base + 2 * margin - 1 ≤ n)
    (hhi : n < base + 2 * (margin + width) - 1) :
    0 < OeisA261627.a n := by
  let i := (n - (base + 2 * margin - 1)) / 2
  have hi : i < width := by dsimp [i]; omega
  by_cases hn : n % 2 = 1
  · have heq : n = base + 2 * (margin + i) := by dsimp [i]; omega
    rw [heq]
    exact positive_odd_of_coverage hbase hsound hoprime hoodd homargin hocover hi
  · have heq : n = base + 2 * (margin + i) - 1 := by dsimp [i]; omega
    rw [heq]
    exact positive_even_of_coverage hbase hsound heprime hemargin hecover hi

/-- Initial intervals use left shifts to suppress witnesses beyond the lower boundary. -/
def initialOddCoverage (bits : ℕ) (ps : List ℕ) : ℕ :=
  orMasks (fun p =>
    (bits <<< ((p - 1) / 2)) &&& (bits >>> ((p - 1) / 2))) ps ||| lowMask 2

def initialEvenCoverage (bits : ℕ) (ps : List ℕ) : ℕ :=
  orMasks (fun p => (bits <<< p) &&& (bits >>> (p - 1))) ps ||| lowMask 3

theorem positive_initial_odd_of_coverage {bits width i : ℕ} {ps : List ℕ}
    (hsound : PrimeTableSound 3 bits)
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, p % 2 = 1)
    (hcover : initialOddCoverage bits ps &&& lowMask width = lowMask width)
    (hi2 : 2 ≤ i) (hi : i < width) : 0 < OeisA261627.a (3 + 2 * i) := by
  have hc := all_testBit_of_mask_eq hcover hi
  change (orMasks _ ps ||| lowMask 2).testBit i = true at hc
  rcases (testBit_or_iff _ _ _).mp hc with hc | hc
  · obtain ⟨p, hp, hpair⟩ := exists_of_testBit_orMasks hc
    obtain ⟨hl, hr⟩ := (testBit_and_iff _ _ _).mp hpair
    obtain ⟨hpi, hl⟩ := (testBit_shiftLeft_iff _ _ _).mp hl
    rw [Nat.testBit_shiftRight] at hr
    have hr' : bits.testBit (i + (p - 1) / 2 + 0) = true := by
      have heq : i + (p - 1) / 2 + 0 = (p - 1) / 2 + i := by omega
      rw [heq]
      exact hr
    have hl' : bits.testBit (i - (p - 1) / 2 + 0) = true := by
      simpa only [Nat.add_zero] using hl
    simpa only [Nat.add_zero] using positive_odd_center
      (base := 3) (margin := i) (i := 0) (by decide)
      hsound (hprime p hp) (hodd p hp) hpi hl' hr'
  · have := (testBit_lowMask 2 i).mp hc
    omega

theorem positive_initial_even_of_coverage {bits width i : ℕ} {ps : List ℕ}
    (hsound : PrimeTableSound 3 bits)
    (hprime : ∀ p ∈ ps, p.Prime)
    (hcover : initialEvenCoverage bits ps &&& lowMask width = lowMask width)
    (hi3 : 3 ≤ i) (hi : i < width) : 0 < OeisA261627.a (2 + 2 * i) := by
  have hc := all_testBit_of_mask_eq hcover hi
  change (orMasks _ ps ||| lowMask 3).testBit i = true at hc
  rcases (testBit_or_iff _ _ _).mp hc with hc | hc
  · obtain ⟨p, hp, hpair⟩ := exists_of_testBit_orMasks hc
    obtain ⟨hl, hr⟩ := (testBit_and_iff _ _ _).mp hpair
    obtain ⟨hpi, hl⟩ := (testBit_shiftLeft_iff _ _ _).mp hl
    rw [Nat.testBit_shiftRight] at hr
    have hp2 := (hprime p hp).two_le
    have hr' : bits.testBit (i + p - 1 + 0) = true := by
      have heq : i + p - 1 + 0 = p - 1 + i := by omega
      rw [heq]
      exact hr
    have hl' : bits.testBit (i - p + 0) = true := by
      simpa only [Nat.add_zero] using hl
    have h := positive_even_center (base := 3) (margin := i) (i := 0)
      (by decide) hsound (hprime p hp) hpi hl' hr'
    simpa only [Nat.add_zero, show 3 + 2 * i - 1 = 2 + 2 * i by omega] using h
  · have := (testBit_lowMask 3 i).mp hc
    omega

theorem positive_initial_interval_of_coverage {bits width n : ℕ}
    {oddPrimes evenPrimes : List ℕ}
    (hsound : PrimeTableSound 3 bits)
    (hoprime : ∀ p ∈ oddPrimes, p.Prime) (hoodd : ∀ p ∈ oddPrimes, p % 2 = 1)
    (heprime : ∀ p ∈ evenPrimes, p.Prime)
    (hocover : initialOddCoverage bits oddPrimes &&& lowMask width = lowMask width)
    (hecover : initialEvenCoverage bits evenPrimes &&& lowMask width = lowMask width)
    (hlo : 6 < n) (hhi : n < 2 + 2 * width) : 0 < OeisA261627.a n := by
  by_cases hn : n % 2 = 1
  · have hi : (n - 3) / 2 < width := by omega
    have hi2 : 2 ≤ (n - 3) / 2 := by omega
    have heq : n = 3 + 2 * ((n - 3) / 2) := by omega
    rw [heq]
    exact positive_initial_odd_of_coverage hsound hoprime hoodd hocover hi2 hi
  · have hi : (n - 2) / 2 < width := by omega
    have hi3 : 3 ≤ (n - 2) / 2 := by omega
    have heq : n = 2 + 2 * ((n - 2) / 2) := by omega
    rw [heq]
    exact positive_initial_even_of_coverage hsound heprime hecover hi3 hi

end P8Certificate

/- PackedWitnessSupport -/

namespace P8Certificate

/-- An inexpensive certificate for a prime witness within the fixed margin. -/
def boundedOddPrimeCheck (p : ℕ) : Bool :=
  decide (3 ≤ p ∧ p ≤ 22500 ∧ p % 2 = 1) &&
    SmallPrimesData.smallPrimeSieveBits.testBit ((p - 3) / 2)

theorem boundedOddPrimeCheck_sound {p : ℕ} (h : boundedOddPrimeCheck p = true) :
    p.Prime ∧ p % 2 = 1 ∧ p ≤ 22500 := by
  have hparts : decide (3 ≤ p ∧ p ≤ 22500 ∧ p % 2 = 1) = true ∧
      SmallPrimesData.smallPrimeSieveBits.testBit ((p - 3) / 2) = true := by
    simpa only [boundedOddPrimeCheck, Bool.and_eq_true] using h
  obtain ⟨hs, hb⟩ := hparts
  have hs' : 3 ≤ p ∧ p ≤ 22500 ∧ p % 2 = 1 := of_decide_eq_true hs
  have hp := SmallPrimesData.smallPrimeSieveBits_sound ((p - 3) / 2) hb
  have heq : 3 + 2 * ((p - 3) / 2) = p := by omega
  rw [heq] at hp
  exact ⟨hp, hs'.2.2, hs'.2.1⟩

/-- Sixteen-bit entries permit constant-time access to the witness pool. -/
def packedWitnessPool : ℕ := 0x57af57a957a15789577d5777576d5761575f574d57475723571f5713570b57075705570156ff56f356e756d556b156ad569b568f568d5689568356755671566b565f565d564d564b563f56395633562f562356175615560f560b55fd55f355ed55e755d955c955b755b155a9559755855579556f55675563555b5551554f553d5539552b5527551b550d550754fd54f754eb54e954df54d154c554b354a9549d5491548f5471546d546b5461545f5455545354495441543b54375435541954135411540d53ff53fb53f553f353ef53e953db53b953ab539f53995395538f5387538353815363535d534b5347534553415323531d531552ff52eb52e552db52c952c752c352bb52b152ab52a5529d5297529352815273526d5261524b524552435227521f521b521952155213520951f751f551e351df51d351cb51c151b951a751a351a15197518f5189517951715149514751355125512351175111510d510b510750fb50ef50ed50e350d550c950b750a1509f5093508350775071505350475045503f50355029501d501b50034fff4ffd4fdb4fd94fcf4fbb4fb74faf4fa94fa54f914f874f854f814f7b4f754f6d4f674f634f494f3f4f2d4f254f194f094f074efb4ee94ed74ed14ecd4ec14eb54eb34eaf4ea14e9b4e954e914e8b4e854e794e674e5f4e534e4f4e3d4e374e354e2b4e1d4e194e174e0b4e054dfb4df94ded4de14dd74dcf4dc94db34db14d9b4d954d8d4d834d814d6b4d654d594d514d414d334d2f4d294d274d1b4d0f4d054cfd4cf34cf14ce74ce14ccd4c994c934c8d4c7f4c794c734c674c614c574c554c4b4c334c2d4c214c1b4c154c0f4c0d4c074c014bf74bf14be94be54be34bdf4bdd4bd94bcb4bbf4bbb4bb54bb34bad4b854b774b6d4b654b594b494b434b3b4b314b254b1f4b134b0d4b0b4b074aef4aed4adb4ad54ac54ac34ab14a8f4a894a874a814a7d4a6b4a5d4a574a454a414a394a234a1d4a0f4a0349e749e549e149df49d349b549ab49974973496d4969496349554945493d4937492b491f4919490d490348f748ef48e548cd48b948a1489b48974879486d486b485b485948554847483d4831481d48194813480b4807480147fb47ed47e147dd47cb47c347bf47b147a54799478947874783477d4771476f475d4751474d474b47394735472f472947234717470f470546f946e546df46d546d346cf46c946c746b146a9469d468d468b4681467f467b4679465d46454643463d4639463346274625461346094603460145f745f545ef45e345d945c745bb45af45ad45a3458f457f457d4577456145554553454945414531452b45134511450544fb44f944db44d744c944bf44bd44ad44ab44a544a1448f4483446f4465445944534451444b4445443f443b442944234417440b440943f943f143ed43eb43e743e143cf43c743bd43b543af43a943a54393438d438b43694357434f43394337433343274325431f430f430742f142e342dd42d342cb42c542b5429d42974291428942854283427d42734261425b425542534243422f42294223421f42194207420541f941f341ef41e741cb41bf41bd41b741ab4193417b4177416b41654159413f413b41354133412141154111410b410940f940f740eb40df40db40bd40b740b140a940a340914087406d40674061405d40454043403f4031402b40254021401b3ffd3ff13feb3fe93fdd3fd33fcd3fbf3fad3f913f8b3f7d3f793f673f653f5f3f593f413f3d3f3b3f373f0d3f0b3eff3eef3ee73ee13edb3ed73ec93ec53ec33ebf3ebd3eb93ea13e873e813e773e653e633e573e413e333e2f3e293e233e1d3e113e0f3e093e053df33dcf3dc93dc13dbb3db53daf3dab3d9d3d973d913d853d7b3d793d753d733d6f3d433d3f3d373d333d2d3d213d1f3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf53be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae53ae13ad53acd3ab73aa93aa53a873a793a6d3a673a633a5b3a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39bb39b339af39a739a1399b39953991398b3983397d3979396b395b394d3941393d392f392939253923391d390138ff38e338e138dd38d738d538cf38c938c538b738a73899388f387d3871386f3865385f38573853384b38473841383538333821380b380537f737f337f137df37d537c937ab37a937a3378d377f37753761375d374f37493745373f371b37073703370136f736e936e336d136cd36bb36b936af36ad368f368b366d366b366136593653364f364d363b363736353631362336113607360535ef35e735dd35d535c335bf35bd35b735a1359b3599358f358d3581357d357b35773571356f356535513541353b3533352d351d3517350934ff34f134e134d334c934bb34af34a5349d34973491348b3481346d346934633457345534453437341b34193413340f340133fd33f133eb33d333cb33c133b933ad33a333a13383337f33793373336b3367335f335b334733413335332f332b3325330732f932f332ed32e932d132cf32cb32c932b732b332ad32a7329f3299328d327b32773275326f326b3263325d325932353229321d32173215320931ff31f731ed31db31d531c731c331b131a9319f31993191317f3173316d31673161315d314b314531433139312d3127312131193109310330fd30fb30ef30e530df30d730d130cb30c730bf30b930a930a3309530913085307d307930713067305b30593055303b303730293023300d30012ff92ff52fed2fe72fdd2fdb2fd12fcf2fc32fb32fab2fa52f832f812f7d2f752f6f2f572f512f4d2f4b2f452f412f292f272f112f0b2f092f052eeb2ee72ed32ecd2ec32ec12eb72eb12ea52ea32e9d2e972e932e852e7f2e792e6f2e5b2e572e3f2e392e372e332e2d2e252e1f2e192e0d2e072e032e012ddf2dd32dc72dc52db52db32da92da12d9d2d892d712d652d612d4d2d492d432d3b2d1f2d1d2d072cff2cef2ce92ce32ce12cdb2ccf2ccb2cb72cb32cad2c9f2c932c872c812c772c692c592c572c412c392c352c2f2c232c172c0f2c092bfd2bf92bf32beb2be72bcd2bbd2ba92ba52ba32b992b972b8d2b7b2b6f2b6d2b692b552b4f2b4b2b3f2b3d2b332b312b272b132afb2af12aeb2ae32add2acd2ac52abb2ab92a9d2a972a8b2a892a832a732a6d2a6b2a652a5f2a552a4f2a2f2a252a1d2a132a0129f329ed29e929e329d729d529c329bf29ab29a729a1299b298f298729832975296f29692965295d2947293f2923292129112905290328f728ed28df28db28d928d528c128bd28bb289f28972881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b927b327af27a7279d279b2795277f27772773276d276b275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b268f26832681267b266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f254b2543253d25312527251925132507250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ff20fb20ef20ed20e720e320c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe71fe11fd31fbb1fb51faf1fa51f9d1f991f971f911f851f7b1f751f671f511f4b1f491f391f1b1f0f1f0d1f011efd1ef71eef1ee31edd1ecb1ec71ec51ec11ebb1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f1d991d951d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c731c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f716ed16eb16e516e116db16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b0007000500030002

/-- Index zero and indices outside the table use the harmless prime three. -/
def packedWitnessLookup (i : ℕ) : ℕ :=
  if 0 < i ∧ i < 2511 then (packedWitnessPool >>> (16 * i)) % 65536 else 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem packedWitnessPool_checked :
    (List.range 2511).all (fun i => boundedOddPrimeCheck (packedWitnessLookup i)) = true := by
  decide +kernel

theorem packedWitnessLookup_good (i : ℕ) :
    (packedWitnessLookup i).Prime ∧ packedWitnessLookup i % 2 = 1 ∧
      packedWitnessLookup i ≤ 22500 := by
  by_cases hi : i < 2511
  · apply boundedOddPrimeCheck_sound
    exact List.all_eq_true.mp packedWitnessPool_checked i (List.mem_range.mpr hi)
  · have hval : packedWitnessLookup i = 3 := by simp [packedWitnessLookup, hi]
    rw [hval]
    exact ⟨by decide, by decide, by decide⟩

end P8Certificate

/- GapDecoder -/

/- A compact witness decoder with predicate preservation for arbitrary lookup functions. -/

namespace P8Certificate

/-- Hexadecimal zero skips fifteen indices; a positive digit advances and emits one entry. -/
def decodeWitnessGaps (lookup : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, data, index =>
    if data = 0 then []
    else if data % 16 = 0 then
      decodeWitnessGaps lookup fuel (data / 16) (index + 15)
    else
      lookup (index + data % 16) ::
        decodeWitnessGaps lookup fuel (data / 16) (index + data % 16)

/-- The encoding cannot introduce a value outside the certified lookup range. -/
theorem decodeWitnessGaps_spec {P : Nat → Prop} {lookup : Nat → Nat}
    (hlookup : ∀ i : Nat, P (lookup i)) :
    ∀ fuel data index p : Nat, p ∈ decodeWitnessGaps lookup fuel data index → P p := by
  intro fuel
  induction fuel with
  | zero =>
    intro data index p hp
    exact False.elim (List.not_mem_nil hp)
  | succ fuel ih =>
    intro data index p hp
    by_cases hd : data = 0
    · simp only [decodeWitnessGaps, if_pos hd, List.not_mem_nil] at hp
    · by_cases hz : data % 16 = 0
      · simp only [decodeWitnessGaps, if_neg hd, if_pos hz] at hp
        exact ih _ _ p hp
      · simp only [decodeWitnessGaps, if_neg hd, if_neg hz] at hp
        obtain rfl | hp := List.mem_cons.mp hp
        · exact hlookup _
        · exact ih _ _ p hp

end P8Certificate

/- WitnessSupport -/

/- Certified prefixes of the available prime witnesses. -/

namespace P8Certificate

/-- An arbitrary prefix of the known odd primes which fit in the chosen margin. -/
def tiledOddWitnesses (margin limit : ℕ) : List ℕ :=
  (smallPrimes.filter (fun p => decide (p ≤ margin))).take limit

theorem tiledOddWitnesses_spec {margin limit p : ℕ}
    (hp : p ∈ tiledOddWitnesses margin limit) :
    p.Prime ∧ p % 2 = 1 ∧ p ≤ margin := by
  obtain ⟨hmem, hbound⟩ := List.mem_filter.mp (List.mem_of_mem_take hp)
  exact ⟨(smallPrimes_prime p hmem).1, smallPrimes_odd p hmem, of_decide_eq_true hbound⟩

/-- The even centres may additionally use the prime two. -/
def tiledEvenWitnesses (margin limit : ℕ) : List ℕ :=
  2 :: tiledOddWitnesses margin limit

theorem tiledEvenWitnesses_spec {margin limit p : ℕ} (hm : 2 ≤ margin)
    (hp : p ∈ tiledEvenWitnesses margin limit) : p.Prime ∧ p ≤ margin := by
  obtain rfl | hp := List.mem_cons.mp hp
  · exact ⟨Nat.prime_two, hm⟩
  · have h := tiledOddWitnesses_spec hp
    exact ⟨h.1, h.2.2⟩

end P8Certificate

/- LinearStrideSupport -/

namespace P8Certificate

/-- Strike index for the progression `base + stride*i`, given a certified inverse. -/
def linearStrikeOffset (base period inverse : Nat) : Nat :=
  ((period - base % period) * inverse) % period

theorem linearStrikeOffset_lt {N p inverse : Nat} (hp : 0 < p) :
    linearStrikeOffset N p inverse < p := Nat.mod_lt _ hp

theorem cast_linearStrikeOffset (N p inverse : Nat) (hp : 0 < p) :
    (linearStrikeOffset N p inverse : ZMod p) =
      -(N : ZMod p) * (inverse : ZMod p) := by
  unfold linearStrikeOffset
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt N hp).le]
  simp only [ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

/-- The only inverse fact needed by the sieve is a small modular equality. -/
theorem dvd_linear_value_iff {N stride p inverse i : Nat}
    (hp : 0 < p) (hinverse : (stride * inverse) % p = 1) :
    p ∣ N + stride * i ↔ i % p = linearStrikeOffset N p inverse := by
  have hinv : (stride : ZMod p) * (inverse : ZMod p) = 1 := by
    have hc := congrArg (fun x : Nat => (x : ZMod p)) hinverse
    simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] using hc
  have hoff := cast_linearStrikeOffset N p inverse hp
  have hofflt := linearStrikeOffset_lt (N := N) (inverse := inverse) hp
  constructor
  · intro hd
    have hz : (N : ZMod p) + (stride : ZMod p) * (i : ZMod p) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_mul] using
        (ZMod.natCast_eq_zero_iff (N + stride * i) p).mpr hd
    have heq : (i : ZMod p) = (linearStrikeOffset N p inverse : ZMod p) := by
      rw [hoff]
      calc
        (i : ZMod p) = (inverse : ZMod p) *
            ((N : ZMod p) + (stride : ZMod p) * (i : ZMod p)) -
            (N : ZMod p) * (inverse : ZMod p) := by
          linear_combination -(i : ZMod p) * hinv
        _ = _ := by rw [hz]; simp
    simpa only [Nat.mod_eq_of_lt hofflt]
      using (ZMod.natCast_eq_natCast_iff' i (linearStrikeOffset N p inverse) p).mp heq
  · intro heq
    have hc : (i : ZMod p) = (linearStrikeOffset N p inverse : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' i (linearStrikeOffset N p inverse) p).mpr
        (by simpa only [Nat.mod_eq_of_lt hofflt] using heq)
    apply (ZMod.natCast_eq_zero_iff (N + stride * i) p).mp
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [hc, hoff]
    linear_combination -(N : ZMod p) * hinv

/-- One geometric mask can be reused for many residue rows with the same period. -/
theorem linear_geo_strike_covers {N stride p inverse W fuel i : Nat}
    (hp : 0 < p) (hinverse : (stride * inverse) % p = 1)
    (hfuel : W / p + 1 < 2 ^ fuel)
    (hi : i < W) (hd : p ∣ N + stride * i) :
    ((geo p fuel (W / p + 1)) <<< linearStrikeOffset N p inverse).testBit i = true := by
  have hmod := (dvd_linear_value_iff hp hinverse).mp hd
  have hoff : linearStrikeOffset N p inverse ≤ i := by
    rw [← hmod]
    exact Nat.mod_le i p
  have hj : i / p < W / p + 1 := by
    have := Nat.div_le_div_right hi.le (c := p)
    omega
  have hindex : i - linearStrikeOffset N p inverse = (i / p) * p := by
    have h := Nat.mod_add_div i p
    rw [hmod] at h
    have hcomm : p * (i / p) = (i / p) * p := Nat.mul_comm _ _
    omega
  apply (testBit_shiftLeft_iff _ _ _).mpr
  exact ⟨hoff, (testBit_geo p fuel (W / p + 1) _ hfuel).mpr
    ⟨i / p, hj, hindex⟩⟩

/-- Primality in a residue row follows from disjointness and coprimality to the stride. -/
theorem linear_primeBoard_sound
    {ps : List Nat} {N stride W B bits fuel : Nat} {inverse : Nat → Nat}
    (hcoprime : Nat.gcd N stride = 1)
    (hinverse : ∀ p ∈ ps, (stride * inverse p) % p = 1)
    (hfuel : ∀ p ∈ ps, W / p + 1 < 2 ^ fuel)
    (hdisjoint : ∀ p ∈ ps,
      bits &&& ((geo p fuel (W / p + 1)) <<< linearStrikeOffset N p (inverse p)) = 0)
    (hcomplete : ∀ p : Nat, p.Prime → p ≤ B → ¬ p ∣ stride → p ∈ ps)
    (hN : 2 ≤ N) (hstride : 0 < stride)
    (hbound : N + stride * W ≤ (B + 1) ^ 2)
    (i : Nat) (hbit : (bits &&& lowMask W).testBit i = true) :
    (N + stride * i).Prime := by
  obtain ⟨hbits, hi⟩ := (testBit_masked_iff bits W i).mp hbit
  have hslt : stride * i < stride * W := Nat.mul_lt_mul_of_pos_left hi hstride
  apply prime_of_no_small_prime_divisor (B := B) (by omega) (by omega)
  intro p hp hpB hpd
  by_cases hps : p ∣ stride
  · have hpn : p ∣ N := (Nat.dvd_add_left (Nat.dvd_mul_right_of_dvd hps i)).mp hpd
    have hg := Nat.dvd_gcd hpn hps
    rw [hcoprime] at hg
    have hpone := Nat.dvd_one.mp hg
    have hptwo := hp.two_le
    omega
  · have hmem := hcomplete p hp hpB hps
    have hstrike := linear_geo_strike_covers hp.pos (hinverse p hmem)
      (hfuel p hmem) hi hpd
    have hb : (bits &&& ((geo p fuel (W / p + 1)) <<<
        linearStrikeOffset N p (inverse p))).testBit i = true :=
      (testBit_and_iff _ _ _).mpr ⟨hbits, hstrike⟩
    rw [hdisjoint p hmem] at hb
    simp at hb

end P8Certificate

/- InitialHundredThousandData -/

/- A kernel-checked prime table and complete coverage of the first hundred thousand centres. -/

namespace P8Certificate

/-- Bit i represents the odd integer 3 + 2*i, for i below 75000. -/
def initialHundredThousandBits : Nat := nat_lit 0x880180810086120092006100104014420182c00800000034010010184430c04980010080590482900422102084020984002020420c84004c304221a00921024000a2034880100932002080086010100584030034004900800120020902820106080420114120480110006004000902004c80102d10100010486000022020080020804000080520010104912880504024080c204020a40041025200204048009800108a40800921044129004200321820101041800108908004060100348008220a00300008928104800840240040201a2004400890020100504c80002000820484026084100122190080084022124020802002012020590086180500d02030004804020002504400906800182404c02012800182080034102c20424510884804420082000014090112000124080800012082010024012420c00424802102010d000044208004121240904220005100020100a4890030004080c02104102c00500022010510804124804010002d80100004000c20024020402900900002000c80000d22424100004084410422030020880802c040844a6092120100120810002002800014806894000020080402800d02000420000000832902100014800d000a0010430106002004180080800010c860244948800200020200920104208200044008004000244900a4086400104180012884410404010c029021000044300a0110802c800104308865028225208100004108061808020140021200104800045201224808860840300a00108120049200804000248000108020b0034006502020120c021820009a05004309109000260248000028029005948020104120a00808240821204240944040104000060a0000084520c00500812110420024020810004910882480806000110826010010800422500180424082900c805200a6900900080000c108800021820104100008200000844008120129024008220068001001140000140204a20804129941000240a0022180900582030020814400900014c000824301205000920064120800044840021224060000b00805001040900048109100001204840029024000804101120025200204940948300804004801040108a4480094106000c20000020004d12106400000894030880030000880c124060300009800205800204129144201844240228168120844a44240028204204840a0810012004120030810902000180000880c12400110820004120020414c02800420c204a4ca2104002004080436080d009060040b00840201a40808021828220040104020820109021844200005001a20040909060004020800821001101a2000400082d20000000094080400120080c00194832400034024810112404090880080002ca01244800048305020004000028021040308020800021260900a0880c00020410406004012080014400810510006084c040164220800208140828000a24840a01048020020148b00804024005900808000001a6100832884120424514020000122d041100200060209004148101808105004848a00040028240800a4000410c00100800084132402130002086000020590424100d20404000c10900420080400412886000ca40200021120000a44a0010180422100010024080c20004500804180122820004000000810182094014080000800124800994c30002100090112800922084404184010d02480014004132080410c041001004801044a09101201000144808060224000208000108009220a04100004001860040b2000812c22190022894010180100812000802ca0400026082900800004c80890020820410896184430100400482802c12000004830002002122580022014400106000c200929208240304a0800530484014080806022182020490004c10000024082002012004010880002910920184002010112426410c24892000ca4500022080102480024004014002100410802982420c80184020012012100400c00102c000020048240108000001904140000200a45204841100020840308040005200201348828108200200004228125000040808b41040020044140108041004a4530800014022c80184004000022106080084902502502110c128024000041040308004020824044141008108045040220104304a04000221069220004200208105300040004308000024005004869848100a05204a00108000800848060808028241040b0000000506580026902000c040204861009121800840100000200a25200821104004004200a28105000200b4412002122024100886000d004205304008849104a01a00020105008021004208904008004048801120108040848001128108800140320849100020808860040220004300001860100a0024026882402900000cb0010100580100494100410d80024030102010082030cb2102800506090820090102100000030010000484084002002c20c04190490110122402024c02010010c264248a01105100020000221824101000008160040324a00800168861108244140a49000105021808a01824204805040108924100044000800005020a4410020104012120004084084820520000804906100c80090086110800980010820184502820430410810030c241a00909004009260200840800004021800200140000841b0010012900004520400180130d02084490000002400014096900820104100c100025100220148a20008301024100240800020044a0024184102880400000802812c001300201901004000208029128000061a04008024109a0010c80182112124014826004c10100180000910030824580000012502002030880184100082110c04090c005000244220004021a04800a2084802d04400810080910126000012104100c804804000008100021b00101104205204100121044208000204a08140000860844021009308000048100801301000300061168328244140869924224000204048024021a2010890010810006100022004000180494c26004010820410804010c025201004128000320a00240020008209001040900860228a24000801844309800a0c809009000000244901000104000900040844100a21000228168004a0400080092900184020824092102082510000012010820580c20116000100084006000400420180082880102020080006116020c000044000009028020b4cb4112402980410c16902010404104ca20020101040044101060200000140048100201824b0404000120080100020012000182194004984022ca04244020108108844840320004100200a04a00048020064840b20044324040308008001120a04104828000120820b4010014500800020012812020006420030900500002404c241000029060000208805125a2100c040800324000900a0180400080014824092122d204240061060100a41000000040101840108a2102820000400800084000102510404800100080480484910810d861040a00004200a0000086004030822504012806100086030884002510520010884804102002010c00184132084480084082002084014c340921025a2400012014c00884104030002000924000010102822820580006804022080180414000022c04404084910d100801140300840200a04344021004205004808908161000040a08120068124040048020940201000000300009028800000008025101020004a01101008a04100008140308260a00820008101a2080814002532000400816004d10480520826882130004000006900020400030890902402522010c149068201001a4032010000982404000000c12020494084080910104400020800000c84024002110902800124800012022c225100100820004a2124c02914000022430430104002400480010800400024500410104902024010420180500182120c040925221a0110404002810086484080104c10000080486080100506084800014c00400520830014900c00124082092c30d040004840801001a00308100800001005048209100120044a48a0080400104090006084d00022020410180000024080004900020100134430090000480404080180c000a4100820102800980000002006902500014090014512100580802102800c200044008820320001308a0816420082100816006430104520c108120108a00104a40068004220100328140220804208101140220800b4086092100802110404814122100024c90000020d20420c22006d00880410012084120020494090000002402410c100801220005200a0080022804000430816422102104000910c101a04200809045000200240a4080c008024000208900101060108000901200a41004a4880900480020cb0084120100414002914400d000840200044008a40940300020008201908840004220021b04240940020804a0482010910c061a40b0082000c80120000982c00802400c120020021804204101049121021140308801005a0180020900122400100004090020080084800980102480414400014430d82020030900000804004080180002c005908b0010430000520824002132c000040060100100840200109864004204008800040205a21204801005020000940160061109221900048005201000008320028004200a44229104100800800809900028825000861040304220800008040121000a08301061009240108a08000121864200109129200000100a2812020882114010014520182120884080010424004492804c12106080084100522d04400012094800086020014080800ca05100a2900100502024000180022120420c16180800120404c92006010006414830100822002104800080c000a6100404880800c20514022810c22c040100101801001801004060100000220048020168009004b4c040001104004900008941005804b0c20004110804130084892012400000890006420480120016880420886104880812112186084c14000820c24000014084130004120c168929020240800201129301021a0084004500120010880092000ca45008200009000a04348021028020044100800044200044b00020808120005a0084102922c00010024910002922000484014c30c80180c00000810822090010102520400404886010900002010024806010484180404000102d041008a00060005a0130480000800884404410816502102004810080d120045948248140101221900100848308205044800000008861a0090116400580024c821020109040a04921100008204200a20025029020000808149205060908028928008040804048109221001b4ca0100120880000816910000c060000100108120064000141020100001848020800300a04100008800008200204200020105840a0c041024004a2020080112800404500c029144009864200340069301260108800109205004004008128120a00b0006100130006020c140104008a0030082084410d00000022912002000414084084402820000030004112080130022102122080420422182c201040b40248940008a0510804902c001220000309044000000300240800025261800820004020244100320141304a0090020112800402034430100020980030084800010522420c800041020824348020821208041848100048000061800101809000840904829008128060000200044021825008148924204860800300069100004044261044301004948000801324000900140800120844100a08108020040a0800806020800420c028824101a0080000802410924484c240020300041000b0810d30500080000802022824504004092020100100084190000420030492016000d80100000900812884014c201801125064800020009020861000120041200a45840a4110830800000090106422d00034084984030102024400804002882084016082500c22110000094d024220000048040208800304a4100112180000484016022120010402812400d845a0820010802926080004080c109025808308008205a6090032114000420084080180c00c02004010090120822004484104c20c040a40b20005000240104020061124005000160809205824b08008820000001b4020800d22882100c209000020800100941068104220a0422014810086000892004d12004404004014400002180002084022c200a04040925300000808909000029004040849808300260844100061000800040120025201201008a0010c125201808020040108840844048804028001200140840020a0420814114c10c801048029005029264048a0186400404180004884510120010436096002084014082800022082004824810400182400490010c00426100802902802020080490180400520100806804502484400806010110c00420004090032904024000016100900510c000044001a6504002900800102020082002922400410834094012082190004902832484400400002400586084090890100822020414980820c820200200140000a20b00000040229004940a2810520020110c101869104000200041821024840148300804028801300068128001240a44008004109a2084c24100032024014012804002084500010812110c00500004102400482120c80112002c224108900920001241200828001109840140241020101200000220000224800104060160128200a04a0910522906100004802000500124412084c20d004a00008045020004a0832000420000504082800900426030036100002c80100026182802504100494110122022104c12092020c02080802004d12004404080002800906084004014c02122130430014932c20024006882800804014894084000882100404106430826080c82106102980400084080800822004014804130402430020880120c801904240008320040048a08804008a2404c068120301a41004121040109a40004021804100201840b20800105801800209020220004000800020100001b0894804500182510002802800000584482012c00106404420000920006110880010100422590c04000032004094024880c10502100480102020400510812192800d20000420100400804000c02004112c00010812000c104041208040009104a05340021101021021048248164221021004001004104821844109104128a00240b2184400802500010080c204041b00320828308804004828908201000a04341140009204308020824001061208828100021020808901808229021100148804021004a0c148000220040004020004128800800340905004a2000086012400c801008101165008020808001869304200940a0884130124580c00804000c205240821028005020240308040021005340120944308044200b0112000804084c02106402800090086010100022020416000922884184080000810900030480014022000024406014400024480030102c001020108140028124200800200809200004a0c04094822080484424980510c02094c30804022480124094014030826084890902c100a0004800106010002014084804910006000036180010c804800a21001100840208841100205001204908124201021200128129100004808040005005045800800008124860100069840100840a4400910530482024020004420120120002002400920404890912502900400c94004502506400800890030120530000910022004410000080c20880110000910500480000884816830c021000021008121a00a4404084030c244948200000104820a0000890102020420084902002804190004880000c821240161920000a20a04021024008800044040008008241100940901120065100329000204a01000a0800d02580184490886422000000884014830c204044220149021224300261824105004808b28800000040000301120224041244028004021801240248004000a0030c10910c10d000808a00004001260944a0180d008061000928905020040a0014012030080124420090d220040944a08841028a0000890106000c00424010800102022424030180020506110806010c121025104108828104a00004a40124209860b0080810122c00524010900c204845000a0106400800434426086902124080884884002004100034086000c20114020110832480020c000921004020348068804009225a44900100020a4090896004c30902100012080420402080c001040220045b00801000109021a48001101004224004829800208805204220061000a20100a00041124040048a00049004064808068141300a05a00200920329800948101144024220100008008205041208021100108200308900044105201948028804120044a04001060120800a04a4982c008060040140040020a0114802804800502100c30004c000a2030830082822c220140008140225240804060940300200a40040821024860900900045008005148860824208000a00800005109800008821801128204008268109004804008309001208040b0022080912006120430812100c02000c801148104240244828104100a4404c82086532400400836080100500480c208168008240b00200004305040008a01824009020300908848200020a4082010100104014010004d20006504084800030080490014814022884014086000520400080490194422422034086004c00020584c001024021044148340021304040808340049021200004309900100a05100a0980c00d00130010806022000414c809820101a2400820812c109060200900001009061840068841304a4030000006820c005100a0110032500094c84082002c20410082800c10084104402002910120010c20104800802480002890512024400820812010c24180006802c300801a0424084420900424892900010084184032010c100224a4420102020402000834894402400190800802800020020402082122006194000182500500414c04094810086024420010510824094c00104020006084032004c200221004161009220005300821801200021104a4000002402420896800010524080010902910084020430082822100490800004902102080806886102880504080002430080194c000120220000240141148104220244101140108220b00820804305000948868001101024b0412910002800080026102400000020cb4880020582110400194420c041208328025029844200801801020000008b68048000a4010022180902c241a0006002010480090810116400000010c80110420020404820804402020420014182012102104884890030000520c22002902404484426892100980010020982002002114096912800d24120420910112180080416082930820110002090c201005a04060869204044a4404190002880090c00884000482114812992810002500c90104102100030432002422000100824810d221825808261028000a0094404900802082124004814102c825208101144100021a00000061008244804041841125041000b40001000a44000000920020a40200a0890c00d04124004006402802510080880020522484c32004410882024424004510004504002090420086500002114010820434406012822000010cb08844201a01204948840005805000809048021a0410092104820104404030890d12026030420190800ca0400002000032c04000080900402ca05048820064100a24840a0004800102024400102d005240000108844224040304060001000201300048908104061348308825229004048040820109a01808b0002802100480c22104010120084002884032120120014194830424084082080d304821008a0912402122004414114420d000a04b09008000024200860049120224108208805000840900308109200200b44848904021041804241064009a0010490180000024000000812c028004b4830100020c20504882010810524010c109001200800104a2082510982130014000020182100480812400d80104002016110880424490180402506400024804c30506080422010020c840844868109320040b0004106120d00000002804c10020004802910402804490030182402c261008840040004a25a0c328901028804244228001029040804b4182420c00004004114430086000490110c02822420494182032026004020014c001a25100200069024000240821901129800b0014904100182430802994820582580002902802106420406006010922590030090422120000010110810c00080480180420d80104014890100480424016102c008a2000000002d100200a4c10002512c245000a6804d10180010c24104812000490022900402086130c208900221200040948824209240000808068108220b00300805001060040120149020061208041121208801a04a49804104020300240041004a0000c94102810102000c820120001064008a0104122c00094002010802122410c34010112404484020110420c841240909900200205000968800100820248220045101200a40a0104c009044840268905305241304328028120204044a01909000060004308960000021108060104001061848209005100a0404896006022100014014894c125065a0002980802404090006000430c02004c00882500c200048008800101a4120c00102410000404034102930104090092004d00480430c06084822080480400992c325820048900024020a01000828840108244844901021100a20a0016182100902490882004d10100020822816020804530484080900c80100c801141220204204908148209825808028100000064a44041804024225008360000225221000241909004a4084080802c020021940840161008201148020848205020200209124100044100801005024221008a00140324041304008820000800144240120308040a08b49124209025048829020008261244a0800d12082024896004000c264000b40948205a21900208008104040804001820124840b04201001009a20244041020104845a0c329108021804808120024320000940148804304a2190420116032000034026100420182024880082420c02400014116c104020000a0106902906030494106502124080804880402084510c02814102424184082010820c000b0c308960009a05348100008104a4580012016800122004012100d109225008120801300045b0806014110880584480880000c020304b4106102080400c101048001064208300160001840144a0086922500084022080c100804a0834092920804414026102c12182084480180122180120880814c104221848020000009204904861001209264848b6810532000020422080910824134006012030080004ca0102402880120410006c100021004000129020224104821044200200800940008301a04208029149020a0114082080d20c020b00a4904420802434c00882030d800200329060109864108041061004064008308809001821800140860328041004209925009041808b48044224a0130000804400d064044008121120200248b2100930100494806094400106410010014120800530082980c105000248900840024a00340929000209821204020009028064800b40000304044940b6800800484030400814920ca01000048925024821b4000014520d821048060844204040a00921141020844a0c20184910c265008908049020821908121128220040a00040825109000944301105220205144929128101020a04b2000c001a64a0404084020c245148300801205804208001900204200a04a40001005840900a01860005000308960168100860044220164009860b4c200809120240840808108104224908029060204001940a0900110882180014914500482520004092800d805244820165128000208260844201205008848804124a01308248809304244944809028228841a00140900208a2430c101120001a24004b2800c009a0014012184832502484014004d224825800041060308a0080082802910006004404990500520410484080c008a41044829140020200b0c201068025061840100109120221800241901324240004221008129060140149045024a20044001808304205a00b00044008204b0886080d12500410082894432004530432006000c000240221901205041904a0910520c02520c00886020906520810000512084090496006c321240900268144021a0080c120941220a40a4024100110982034c001904229000240160864305005008929049128a24048340860221005848820001205065000308908008240b40a4012c30804114810012422c821204009808001060a44120169020824800a00068205205148a00940205064a0c32892110ca0190080900800806030830810002522134090804400c824004208141120a4494c300025101064808b4010c301800a0426184832020104402990d008800108a0180120022124c84892430426484022916002104430882184902522014012000810500480c329941224845000268024229021b4c04000422920014c160164009a41a4492000502102480c82002d008221140900049304a0110406194902c244b04240824200040a0cb4004402980410484996020124404830016902180494806082402122184000890c32186190800806812c041304809801325820040141965008a0434086012810c80124422902c101244a4086106132c24110036880802406030c141949300041b0022890520d00080c200941208a0510c001928104224844029128101a60840a2184d12d24584082880c100265108040029104a04904a69025320060a48b0116022500100886980c10d82420430916912006030092086d204044108348049221821a0034802132ca05144a4110412d841344b4084022480004c169960108264a0892110c009224b4026184c328244940928845005a05a04361821028a45244221128325841a4c90992120182514416894c308a25244b0902d021a6490cb4106c325261940b6894d325a65b7

def initialHundredThousandTrialPrimes : List Nat :=
  smallPrimes.filter (fun p => decide (p ≤ 390))

theorem initialHundredThousandTrialPrimes_prime (p : Nat)
    (hp : p ∈ initialHundredThousandTrialPrimes) : p.Prime :=
  (smallPrimes_prime p (List.mem_filter.mp hp).1).1

theorem initialHundredThousandTrialPrimes_odd (p : Nat)
    (hp : p ∈ initialHundredThousandTrialPrimes) : p % 2 = 1 :=
  smallPrimes_odd p (List.mem_filter.mp hp).1

theorem initialHundredThousandTrialPrimes_complete (p : Nat) (hp : p.Prime)
    (hB : p ≤ 390) (h2 : p ≠ 2) : p ∈ initialHundredThousandTrialPrimes := by
  exact List.mem_filter.mpr
    ⟨smallPrimes_complete p hp (hB.trans (by decide)) h2, decide_eq_true hB⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem initialHundredThousandBoard_eq :
    initialHundredThousandBits =
      restoredInitialBoard
        (primeBoardTable (sieveTable initialHundredThousandTrialPrimes 75000) 3 75000)
        75000 initialHundredThousandTrialPrimes := by
  decide +kernel

theorem initialHundredThousandBits_sound : PrimeTableSound 3 initialHundredThousandBits := by
  have hsieve : ∀ i : Nat,
      (primeBoardTable (sieveTable initialHundredThousandTrialPrimes 75000) 3 75000).testBit i =
        true → (3 + 2 * i).Prime :=
    primeBoardTable_sound (ps := initialHundredThousandTrialPrimes) (B := 390)
      (entries_of_sieveTable_eq rfl) initialHundredThousandTrialPrimes_complete
      (by decide) (by decide) (by decide)
  intro i hbit
  rw [initialHundredThousandBoard_eq] at hbit
  exact restoredInitialBoard_sound hsieve initialHundredThousandTrialPrimes_prime
    initialHundredThousandTrialPrimes_odd i hbit

/-- No extra witnesses are needed beyond the verified prefix. -/
def initialHundredThousandExtraCode : Nat := 0

def initialHundredThousandOddWitnesses : List Nat :=
  tiledOddWitnesses 22500 368 ++
    decodeWitnessGaps packedWitnessLookup 2048 initialHundredThousandExtraCode 499

def initialHundredThousandEvenWitnesses : List Nat := 2 :: initialHundredThousandOddWitnesses

theorem initialHundredThousandOddWitnesses_good (p : Nat)
    (hp : p ∈ initialHundredThousandOddWitnesses) : p.Prime ∧ p % 2 = 1 ∧ p ≤ 22500 := by
  obtain hp | hp := List.mem_append.mp hp
  · exact tiledOddWitnesses_spec hp
  · exact decodeWitnessGaps_spec
      (P := fun q => q.Prime ∧ q % 2 = 1 ∧ q ≤ 22500)
      packedWitnessLookup_good 2048 initialHundredThousandExtraCode 499 p hp

theorem initialHundredThousandOddWitnesses_prime (p : Nat)
    (hp : p ∈ initialHundredThousandOddWitnesses) : p.Prime :=
  (initialHundredThousandOddWitnesses_good p hp).1

theorem initialHundredThousandOddWitnesses_odd (p : Nat)
    (hp : p ∈ initialHundredThousandOddWitnesses) : p % 2 = 1 :=
  (initialHundredThousandOddWitnesses_good p hp).2.1

theorem initialHundredThousandEvenWitnesses_prime (p : Nat)
    (hp : p ∈ initialHundredThousandEvenWitnesses) : p.Prime := by
  obtain rfl | hp := List.mem_cons.mp hp
  · exact Nat.prime_two
  · exact initialHundredThousandOddWitnesses_prime p hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem initialHundredThousandOddCoverage_checked :
    initialOddCoverage initialHundredThousandBits initialHundredThousandOddWitnesses &&& lowMask 50000 =
      lowMask 50000 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem initialHundredThousandEvenCoverage_checked :
    initialEvenCoverage initialHundredThousandBits initialHundredThousandEvenWitnesses &&& lowMask 50000 =
      lowMask 50000 := by
  decide +kernel

end P8Certificate

/- WheelPrefix -/

namespace P8Certificate

/-- The compact initial certificate supplies the exact upstream conclusion through 100000. -/
theorem positive_through_100000 (n : ℕ) (hlo : 6 < n) (hhi : n ≤ 100000) :
    0 < OeisA261627.a n := by
  exact positive_initial_interval_of_coverage
    (bits := initialHundredThousandBits) (width := 50000)
    (oddPrimes := initialHundredThousandOddWitnesses)
    (evenPrimes := initialHundredThousandEvenWitnesses)
    initialHundredThousandBits_sound initialHundredThousandOddWitnesses_prime
    initialHundredThousandOddWitnesses_odd initialHundredThousandEvenWitnesses_prime
    initialHundredThousandOddCoverage_checked initialHundredThousandEvenCoverage_checked hlo
    (by omega)

end P8Certificate

/- Wheel30Support -/

namespace P8WheelMath

open P8Certificate

def wheelResidues : List Nat := [1, 7, 11, 13, 17, 19, 23, 29]

def rowWidth : Nat := 33334000

def rowBase (r : Nat) : Nat := 30000 + r

def wheelTrialPrimes : List Nat := smallPrimes.filter (fun p => decide (5 < p))

theorem mem_wheelResidues_iff (r : Nat) :
    r ∈ wheelResidues ↔ r < 30 ∧ r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 := by
  have htable : (List.range 30).all (fun s => decide
      (s ∈ wheelResidues ↔ s % 2 ≠ 0 ∧ s % 3 ≠ 0 ∧ s % 5 ≠ 0)) = true := by
    decide +kernel
  have hlow : r ∈ wheelResidues → r < 30 := by
    intro hr
    simp only [wheelResidues, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  constructor
  · intro hr
    have hlt := hlow hr
    have hc : r ∈ wheelResidues ↔ r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 :=
      of_decide_eq_true (List.all_eq_true.mp htable r (List.mem_range.mpr hlt))
    exact ⟨hlt, hc.mp hr⟩
  · rintro ⟨hlt, hmods⟩
    have hc : r ∈ wheelResidues ↔ r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 :=
      of_decide_eq_true (List.all_eq_true.mp htable r (List.mem_range.mpr hlt))
    exact hc.mpr hmods

theorem prime_mod_mem_wheelResidues {p : Nat} (hp : p.Prime) (hgt : 5 < p) :
    p % 30 ∈ wheelResidues := by
  have h2 : p % 2 ≠ 0 := by
    intro h
    have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h5 : p % 5 ≠ 0 := by
    intro h
    have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  apply (mem_wheelResidues_iff _).mpr
  have h30 := Nat.mod_lt p (by decide : 0 < 30)
  omega

/-- The coefficients make `coefficient*p+1` divisible by thirty. -/
def inverseCoeff30 : Nat → Nat
  | 1 => 29
  | 7 => 17
  | 11 => 19
  | 13 => 23
  | 17 => 7
  | 19 => 11
  | 23 => 13
  | 29 => 1
  | _ => 0

def inverse30 (p : Nat) : Nat := (inverseCoeff30 (p % 30) * p + 1) / 30

theorem inverseCoeff30_checked :
    wheelResidues.all (fun r => decide ((inverseCoeff30 r * r + 1) % 30 = 0)) = true := by
  decide +kernel

theorem inverse30_correct {p : Nat} (hp : p.Prime) (hgt : 5 < p) :
    (30 * inverse30 p) % p = 1 := by
  have hr := prime_mod_mem_wheelResidues hp hgt
  have hc : (inverseCoeff30 (p % 30) * (p % 30) + 1) % 30 = 0 :=
    of_decide_eq_true (List.all_eq_true.mp inverseCoeff30_checked (p % 30) hr)
  have hdiv : 30 ∣ inverseCoeff30 (p % 30) * p + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hc
  have heq : 30 * inverse30 p = inverseCoeff30 (p % 30) * p + 1 := by
    exact Nat.mul_div_cancel' hdiv
  rw [heq]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod,
    Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < p)]

theorem wheelTrialPrimes_prime (p : Nat) (hp : p ∈ wheelTrialPrimes) :
    p.Prime ∧ 5 < p ∧ p ≤ 32768 := by
  obtain ⟨hsmall, hgt⟩ := List.mem_filter.mp hp
  exact ⟨(smallPrimes_prime p hsmall).1, of_decide_eq_true hgt,
    (smallPrimes_shape p hsmall).2.2⟩

theorem prime_le_five_checked :
    (List.range 6).all (fun p => decide (p.Prime → p ∣ 30)) = true := by
  decide +kernel

theorem wheelTrialPrimes_complete (p : Nat) (hp : p.Prime)
    (hB : p ≤ 32768) (h30 : ¬ p ∣ 30) : p ∈ wheelTrialPrimes := by
  have hgt : 5 < p := by
    by_contra h
    have hm : p ∈ List.range 6 := List.mem_range.mpr (by omega)
    have hc : p.Prime → p ∣ 30 :=
      of_decide_eq_true (List.all_eq_true.mp prime_le_five_checked p hm)
    exact h30 (hc hp)
  apply List.mem_filter.mpr
  exact ⟨smallPrimes_complete p hp hB (by omega), decide_eq_true hgt⟩

theorem rowArithmetic_checked :
    wheelResidues.all (fun r => decide
      (Nat.gcd (rowBase r) 30 = 1 ∧ 2 ≤ rowBase r ∧
        rowBase r + 30 * rowWidth ≤ (32768 + 1) ^ 2)) = true := by
  decide +kernel

theorem rowArithmetic (r : Nat) (hr : r ∈ wheelResidues) :
    Nat.gcd (rowBase r) 30 = 1 ∧ 2 ≤ rowBase r ∧
      rowBase r + 30 * rowWidth ≤ (32768 + 1) ^ 2 :=
  of_decide_eq_true (List.all_eq_true.mp rowArithmetic_checked r hr)

/-- The explicit recursor matches the fastest checked exact-count mask implementation. -/
def geoFast (p : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ rec k =>
    if k = 0 then 0 else
    let g := rec (k / 2)
    let gg := Nat.lor g (Nat.shiftLeft g ((k / 2) * p))
    if k % 2 = 0 then gg else Nat.lor gg (Nat.shiftLeft 1 ((k - 1) * p)))

theorem geoFast_eq (p fuel k : Nat) : geoFast p fuel k = geo p fuel k := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    change (if k = 0 then 0 else
      let g := geoFast p fuel (k / 2)
      let gg := g ||| (g <<< ((k / 2) * p))
      if k % 2 = 0 then gg else gg ||| (1 <<< ((k - 1) * p))) =
      (if k = 0 then 0 else
      let g := geo p fuel (k / 2)
      let gg := g ||| (g <<< ((k / 2) * p))
      if k % 2 = 0 then gg else gg ||| (1 <<< ((k - 1) * p)))
    rw [ih]

/-- All eight row strikes use the same precomputed mask argument `g`. -/
def wheelCheck (rows : Nat → Nat) (p inverse g : Nat) : Nat :=
  Nat.lor
    (Nat.lor
      (Nat.lor
        (Nat.land (rows 1) (Nat.shiftLeft g (linearStrikeOffset 30001 p inverse)))
        (Nat.land (rows 7) (Nat.shiftLeft g (linearStrikeOffset 30007 p inverse))))
      (Nat.lor
        (Nat.land (rows 11) (Nat.shiftLeft g (linearStrikeOffset 30011 p inverse)))
        (Nat.land (rows 13) (Nat.shiftLeft g (linearStrikeOffset 30013 p inverse)))))
    (Nat.lor
      (Nat.lor
        (Nat.land (rows 17) (Nat.shiftLeft g (linearStrikeOffset 30017 p inverse)))
        (Nat.land (rows 19) (Nat.shiftLeft g (linearStrikeOffset 30019 p inverse))))
      (Nat.lor
        (Nat.land (rows 23) (Nat.shiftLeft g (linearStrikeOffset 30023 p inverse)))
        (Nat.land (rows 29) (Nat.shiftLeft g (linearStrikeOffset 30029 p inverse)))))

theorem wheelCheck_eq_zero_iff (rows : Nat → Nat) (p inverse g : Nat) :
    wheelCheck rows p inverse g = 0 ↔
      ∀ r ∈ wheelResidues, rows r &&& (g <<< linearStrikeOffset (rowBase r) p inverse) = 0 := by
  simp [wheelCheck, wheelResidues, rowBase, Nat.or_eq_zero_iff, and_assoc]

def primeCheck (rows : Nat → Nat) (p : Nat) : Bool :=
  wheelCheck rows p (inverse30 p) (geoFast p 30 (rowWidth / p + 1)) == 0

def rowsBoundCheck (rows : Nat → Nat) : Bool :=
  wheelResidues.all (fun r => rows r >>> rowWidth == 0)

theorem rowsBoundCheck_sound {rows : Nat → Nat} (h : rowsBoundCheck rows = true)
    (r : Nat) (hr : r ∈ wheelResidues) : rows r >>> rowWidth = 0 := by
  have hb := List.all_eq_true.mp h r hr
  simpa only [beq_iff_eq] using hb

theorem bit_lt_of_shiftRight_eq_zero {bits width i : Nat}
    (hzero : bits >>> width = 0) (hbit : bits.testBit i = true) : i < width := by
  by_contra h
  have hge : width ≤ i := by omega
  have hb : (bits >>> width).testBit (i - width) = true := by
    rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hge]
    exact hbit
  rw [hzero] at hb
  simp at hb

theorem cropped_rows_sound_of_checks {rows : Nat → Nat}
    (hchecks : ∀ p ∈ wheelTrialPrimes,
      wheelCheck rows p (inverse30 p) (geoFast p 30 (rowWidth / p + 1)) = 0)
    (r : Nat) (hr : r ∈ wheelResidues) (i : Nat)
    (hbit : (rows r &&& lowMask rowWidth).testBit i = true) :
    (rowBase r + 30 * i).Prime := by
  obtain ⟨hcoprime, hbase, hbound⟩ := rowArithmetic r hr
  apply linear_primeBoard_sound (ps := wheelTrialPrimes) (B := 32768)
    (inverse := inverse30) (fuel := 30) hcoprime ?_ ?_ ?_
    wheelTrialPrimes_complete hbase (by decide) hbound i hbit
  · intro p hp
    have hg := wheelTrialPrimes_prime p hp
    exact inverse30_correct hg.1 hg.2.1
  · intro p _
    have hdiv := Nat.div_le_self rowWidth p
    have hW : rowWidth + 1 < 2 ^ 30 := by decide +kernel
    omega
  · intro p hp
    have hc := (wheelCheck_eq_zero_iff rows p (inverse30 p)
      (geoFast p 30 (rowWidth / p + 1))).mp (hchecks p hp) r hr
    rw [geoFast_eq] at hc
    exact hc

theorem rows_sound_of_checks {rows : Nat → Nat}
    (hbound : rowsBoundCheck rows = true)
    (hchecks : ∀ p ∈ wheelTrialPrimes,
      wheelCheck rows p (inverse30 p) (geoFast p 30 (rowWidth / p + 1)) = 0)
    (r : Nat) (hr : r ∈ wheelResidues) (i : Nat)
    (hbit : (rows r).testBit i = true) : (30000 + r + 30 * i).Prime := by
  have hi := bit_lt_of_shiftRight_eq_zero (rowsBoundCheck_sound hbound r hr) hbit
  exact cropped_rows_sound_of_checks hchecks r hr i
    ((testBit_masked_iff (rows r) rowWidth i).mpr ⟨hbit, hi⟩)

theorem rows_sound_of_boolean_checks {rows : Nat → Nat}
    (hbound : rowsBoundCheck rows = true)
    (hchecks : ∀ p ∈ wheelTrialPrimes, primeCheck rows p = true)
    (r : Nat) (hr : r ∈ wheelResidues) (i : Nat)
    (hbit : (rows r).testBit i = true) : (30000 + r + 30 * i).Prime := by
  apply rows_sound_of_checks hbound ?_ r hr i hbit
  intro p hp
  have hc := hchecks p hp
  simpa only [primeCheck, beq_iff_eq] using hc

/-- A selector with a zero default gives a sound function on every natural residue. -/
def selectRows (b1 b7 b11 b13 b17 b19 b23 b29 r : Nat) : Nat :=
  if r = 1 then b1 else if r = 7 then b7 else if r = 11 then b11 else
  if r = 13 then b13 else if r = 17 then b17 else if r = 19 then b19 else
  if r = 23 then b23 else if r = 29 then b29 else 0

theorem selectRows_zero (b1 b7 b11 b13 b17 b19 b23 b29 r : Nat)
    (hr : r ∉ wheelResidues) : selectRows b1 b7 b11 b13 b17 b19 b23 b29 r = 0 := by
  simp only [wheelResidues, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h1, h7, h11, h13, h17, h19, h23, h29⟩ := hr
  simp only [selectRows, if_neg h1, if_neg h7, if_neg h11, if_neg h13,
    if_neg h17, if_neg h19, if_neg h23, if_neg h29]

theorem all_rows_sound_of_checks {rows : Nat → Nat}
    (hzero : ∀ r, r ∉ wheelResidues → rows r = 0)
    (hbound : rowsBoundCheck rows = true)
    (hchecks : ∀ p ∈ wheelTrialPrimes,
      wheelCheck rows p (inverse30 p) (geoFast p 30 (rowWidth / p + 1)) = 0) :
    ∀ r i : Nat, (rows r).testBit i = true → (30000 + r + 30 * i).Prime := by
  intro r i hbit
  by_cases hr : r ∈ wheelResidues
  · exact rows_sound_of_checks hbound hchecks r hr i hbit
  · rw [hzero r hr] at hbit
    simp at hbit

theorem selected_rows_sound (b1 b7 b11 b13 b17 b19 b23 b29 : Nat)
    (hbound : rowsBoundCheck (selectRows b1 b7 b11 b13 b17 b19 b23 b29) = true)
    (hchecks : ∀ p ∈ wheelTrialPrimes,
      wheelCheck (selectRows b1 b7 b11 b13 b17 b19 b23 b29) p (inverse30 p)
        (geoFast p 30 (rowWidth / p + 1)) = 0) :
    ∀ r i : Nat, (selectRows b1 b7 b11 b13 b17 b19 b23 b29 r).testBit i = true →
      (30000 + r + 30 * i).Prime := by
  exact all_rows_sound_of_checks
    (selectRows_zero b1 b7 b11 b13 b17 b19 b23 b29) hbound hchecks

/-- The implementation can certify its own inverse as part of each prime check. -/
def wheelCertificateCheck (rows : Nat → Nat) (p inverse g : Nat) : Bool :=
  ((30 * inverse) % p == 1) && (wheelCheck rows p inverse g == 0)

theorem wheelCertificateCheck_sound {rows : Nat → Nat} {p inverse g : Nat}
    (h : wheelCertificateCheck rows p inverse g = true) :
    (30 * inverse) % p = 1 ∧ wheelCheck rows p inverse g = 0 := by
  simpa only [wheelCertificateCheck, Bool.and_eq_true, beq_iff_eq] using h

theorem cropped_rows_sound_from_certificates
    {rows inverse masks : Nat → Nat}
    (hmasks : ∀ p ∈ wheelTrialPrimes, masks p = geo p 30 (rowWidth / p + 1))
    (hchecks : ∀ p ∈ wheelTrialPrimes,
      wheelCertificateCheck rows p (inverse p) (masks p) = true)
    (r : Nat) (hr : r ∈ wheelResidues) (i : Nat)
    (hbit : (rows r &&& lowMask rowWidth).testBit i = true) :
    (rowBase r + 30 * i).Prime := by
  obtain ⟨hcoprime, hbase, hbound⟩ := rowArithmetic r hr
  apply linear_primeBoard_sound (ps := wheelTrialPrimes) (B := 32768)
    (inverse := inverse) (fuel := 30) hcoprime ?_ ?_ ?_
    wheelTrialPrimes_complete hbase (by decide) hbound i hbit
  · intro p hp
    exact (wheelCertificateCheck_sound (hchecks p hp)).1
  · intro p _
    have hdiv := Nat.div_le_self rowWidth p
    have hW : rowWidth + 1 < 2 ^ 30 := by decide +kernel
    omega
  · intro p hp
    have hc := (wheelCheck_eq_zero_iff rows p (inverse p) (masks p)).mp
      (wheelCertificateCheck_sound (hchecks p hp)).2 r hr
    rw [hmasks p hp] at hc
    exact hc

theorem rows_sound_from_certificates
    {rows inverse masks : Nat → Nat}
    (hzero : ∀ r, r ∉ wheelResidues → rows r = 0)
    (hbound : rowsBoundCheck rows = true)
    (hmasks : ∀ p ∈ wheelTrialPrimes, masks p = geo p 30 (rowWidth / p + 1))
    (hchecks : ∀ p ∈ wheelTrialPrimes,
      wheelCertificateCheck rows p (inverse p) (masks p) = true) :
    ∀ r i : Nat, (rows r).testBit i = true → (30000 + r + 30 * i).Prime := by
  intro r i hbit
  by_cases hr : r ∈ wheelResidues
  · have hi := bit_lt_of_shiftRight_eq_zero (rowsBoundCheck_sound hbound r hr) hbit
    exact cropped_rows_sound_from_certificates hmasks hchecks r hr i
      ((testBit_masked_iff (rows r) rowWidth i).mpr ⟨hbit, hi⟩)
  · rw [hzero r hr] at hbit
    simp at hbit

/-- Batching keeps each kernel check small and avoids thousands of source declarations. -/
def CertifiedBatch (check : Nat → Bool) : Type :=
  { primes : List Nat // primes.all check = true }

def certifiedPrimes {check : Nat → Bool} (batches : List (CertifiedBatch check)) : List Nat :=
  batches.flatMap (fun batch => batch.1)

theorem certifiedBatches_all {check : Nat → Bool}
    (batches : List (CertifiedBatch check))
    (hcover : certifiedPrimes batches = wheelTrialPrimes) :
    ∀ p ∈ wheelTrialPrimes, check p = true := by
  intro p hp
  have hp' : p ∈ certifiedPrimes batches := by rw [hcover]; exact hp
  obtain ⟨batch, _hbatch, hmem⟩ := List.mem_flatMap.mp hp'
  exact List.all_eq_true.mp batch.2 p hmem

end P8WheelMath

/- WheelCoverageSupport -/

/- Coverage by thirty residue classes, with positive offsets in cropped prime rows. -/

namespace P8Certificate

/-- Every occupied row position represents a prime; unused residue rows may be zero. -/
def WheelRowsSound (base : ℕ) (rows : ℕ → ℕ) : Prop :=
  ∀ r i : ℕ, (rows r).testBit i = true → (base + r + 30 * i).Prime

/-- A common finite window in every residue row. -/
def cropWheelRows (rows : ℕ → ℕ) (start width : ℕ) : ℕ → ℕ :=
  fun r => (rows r >>> start) &&& lowMask width

theorem cropWheelRows_sound {base start width : ℕ} {rows : ℕ → ℕ}
    (hsound : WheelRowsSound base rows) :
    WheelRowsSound (base + 30 * start) (cropWheelRows rows start width) := by
  intro r i hi
  have hb : (rows r >>> start).testBit i = true :=
    ((testBit_masked_iff (rows r >>> start) width i).mp hi).1
  rw [Nat.testBit_shiftRight] at hb
  have hp := hsound r (start + i) hb
  have hv : base + r + 30 * (start + i) = base + 30 * start + r + 30 * i := by
    omega
  rw [hv] at hp
  exact hp

/-- Local windows leave 1500 quotient positions on either side of the centres. -/
def wheelBlockRows (rows : ℕ → ℕ) (origin qStart width : ℕ) : ℕ → ℕ :=
  cropWheelRows rows (origin - 2500 + qStart) (width + 3000)

theorem wheelBlockRows_sound {rows : ℕ → ℕ} {origin qStart width : ℕ}
    (hsound : WheelRowsSound 30000 rows) :
    WheelRowsSound (30000 + 30 * (origin - 2500 + qStart)) (wheelBlockRows rows origin qStart width) :=
  cropWheelRows_sound hsound

/-- Centre index `i` in class `t` of a block starting at quotient `qStart`. -/
def wheelCentre (origin qStart i t : ℕ) : ℕ := 30 * (origin + qStart + i) + t

/-- The exact displacement used by the upstream sequence. -/
def wheelDelta (t p : ℕ) : ℕ := p * (if t % 2 = 1 then 1 else 2) - 1

theorem wheelDelta_le {t p : ℕ} (hp : p ≤ 22500) : wheelDelta t p ≤ 45000 := by
  unfold wheelDelta
  split <;> omega

theorem wheelCentre_parity (origin qStart i t : ℕ) :
    wheelCentre origin qStart i t % 2 = t % 2 := by
  unfold wheelCentre
  omega

theorem wheel_left_geometry (origin qStart i t k : ℕ)
    (horigin : 2500 ≤ origin) (hk : k ≤ 45000) :
    wheelCentre origin qStart i t - k =
      (30000 + 30 * (origin - 2500 + qStart)) + (t + 45000 - k) % 30 +
        30 * ((t + 45000 - k) / 30 + i) := by
  unfold wheelCentre
  omega

theorem wheel_right_geometry (origin qStart i t k : ℕ) (horigin : 2500 ≤ origin) :
    wheelCentre origin qStart i t + k =
      (30000 + 30 * (origin - 2500 + qStart)) + (t + k) % 30 +
        30 * (1500 + (t + k) / 30 + i) := by
  unfold wheelCentre
  omega

/-- The bit mask of one witness, evaluated on already cropped residue rows. -/
def wheelPairMask (rows : ℕ → ℕ) (t p : ℕ) : ℕ :=
  let k := wheelDelta t p
  let sL := t + 45000 - k
  let sR := t + k
  (rows (sL % 30) >>> (sL / 30)) &&&
    (rows (sR % 30) >>> (1500 + sR / 30))

/-- Coverage by any finite list of prime witnesses. -/
def wheelCoverage (rows : ℕ → ℕ) (t : ℕ) (ps : List ℕ) : ℕ :=
  orMasks (wheelPairMask rows t) ps

def wheelCoverageCheck (rows : ℕ → ℕ) (t width : ℕ) (ps : List ℕ) : Bool :=
  decide (wheelCoverage rows t ps &&& lowMask width = lowMask width)

theorem wheel_positive_of_pair {rows : ℕ → ℕ} {origin qStart i t p : ℕ}
    (horigin : 2500 ≤ origin)
    (hsound : WheelRowsSound (30000 + 30 * (origin - 2500 + qStart)) rows)
    (hp : p.Prime) (hpbound : p ≤ 22500)
    (hpair : (wheelPairMask rows t p).testBit i = true) :
    0 < OeisA261627.a (wheelCentre origin qStart i t) := by
  dsimp only [wheelPairMask] at hpair
  obtain ⟨hl, hr⟩ := (testBit_and_iff _ _ _).mp hpair
  rw [Nat.testBit_shiftRight] at hl hr
  have hstep : p * (if wheelCentre origin qStart i t % 2 = 1 then 1 else 2) - 1 =
      wheelDelta t p := by
    rw [wheelCentre_parity]
    rfl
  apply positive_of_prime_pair (n := wheelCentre origin qStart i t) hp
  · rw [hstep, wheel_left_geometry origin qStart i t (wheelDelta t p) horigin (wheelDelta_le hpbound)]
    exact hsound _ _ hl
  · rw [hstep, wheel_right_geometry origin qStart i t (wheelDelta t p) horigin]
    exact hsound _ _ hr

theorem wheel_positive_of_coverage {rows : ℕ → ℕ} {origin qStart width i t : ℕ}
    {ps : List ℕ}
    (horigin : 2500 ≤ origin)
    (hsound : WheelRowsSound (30000 + 30 * (origin - 2500 + qStart)) rows)
    (hprime : ∀ p ∈ ps, p.Prime) (hbound : ∀ p ∈ ps, p ≤ 22500)
    (hcover : wheelCoverage rows t ps &&& lowMask width = lowMask width)
    (hi : i < width) : 0 < OeisA261627.a (wheelCentre origin qStart i t) := by
  obtain ⟨p, hp, hpair⟩ := exists_mask_witness_of_cover
    (f := wheelPairMask rows t) (ps := ps) hcover hi
  exact wheel_positive_of_pair horigin hsound (hprime p hp) (hbound p hp) hpair

theorem wheel_positive_of_checked_coverage {rows : ℕ → ℕ} {origin qStart width i t : ℕ}
    {ps : List ℕ}
    (horigin : 2500 ≤ origin)
    (hsound : WheelRowsSound (30000 + 30 * (origin - 2500 + qStart)) rows)
    (hprime : ∀ p ∈ ps, p.Prime) (hbound : ∀ p ∈ ps, p ≤ 22500)
    (hcheck : wheelCoverageCheck rows t width ps = true) (hi : i < width) :
    0 < OeisA261627.a (wheelCentre origin qStart i t) :=
  wheel_positive_of_coverage horigin hsound hprime hbound (of_decide_eq_true hcheck) hi

/-- Thirty classes together cover a finite range beyond any compatible checked prefix. -/
theorem positive_through_of_wheel_classes {origin prefixBound upper count : ℕ}
    (horigin : 30 * origin ≤ prefixBound + 1)
    (hupper : upper < 30 * (origin + count))
    (hprefix : ∀ n : ℕ, 6 < n → n ≤ prefixBound → 0 < OeisA261627.a n)
    (hclasses : ∀ t : ℕ, t < 30 → ∀ q : ℕ, q < count →
      0 < OeisA261627.a (wheelCentre origin 0 q t)) :
    ∀ n : ℕ, 6 < n → n ≤ upper → 0 < OeisA261627.a n := by
  intro n hn hnu
  by_cases hsmall : n ≤ prefixBound
  · exact hprefix n hn hsmall
  · have ht : n % 30 < 30 := Nat.mod_lt n (by decide)
    have hq : n / 30 - origin < count := by omega
    have heq : n = wheelCentre origin 0 (n / 30 - origin) (n % 30) := by
      unfold wheelCentre
      omega
    rw [heq]
    exact hclasses (n % 30) ht (n / 30 - origin) hq

/-- The compact prefix through 100000 suffices when the quotient origin is 3333. -/
theorem positive_through_billion_of_small_wheel_classes
    (hprefix : ∀ n : ℕ, 6 < n → n ≤ 100000 → 0 < OeisA261627.a n)
    (hclasses : ∀ t : ℕ, t < 30 → ∀ q : ℕ, q < 33330001 →
      0 < OeisA261627.a (wheelCentre 3333 0 q t)) :
    ∀ n : ℕ, 6 < n → n ≤ 1000000000 → 0 < OeisA261627.a n :=
  positive_through_of_wheel_classes (by decide) (by decide) hprefix hclasses

/-- The previous two-million prefix is also compatible with this general assembly. -/
theorem positive_through_billion_of_wheel_classes
    (hprefix : ∀ n : ℕ, 6 < n → n ≤ 2000000 → 0 < OeisA261627.a n)
    (hclasses : ∀ t : ℕ, t < 30 → ∀ q : ℕ, q < 33266668 →
      0 < OeisA261627.a (wheelCentre 66666 0 q t)) :
    ∀ n : ℕ, 6 < n → n ≤ 1000000000 → 0 < OeisA261627.a n :=
  positive_through_of_wheel_classes (by decide) (by decide) hprefix hclasses

end P8Certificate

/- WheelBlockAssembly -/

/- Finite block certificates assemble into the complete searched range. -/

namespace P8Certificate

/-- The final block is shortened so that no certificate asserts coverage beyond the grid. -/
def wheelLocalWidth (total blockWidth b : ℕ) : ℕ :=
  min blockWidth (total - blockWidth * b)

/-- A single Boolean certificate for the thirty centre residue classes. -/
def wheelBlockCoverageCheck (rows : ℕ → ℕ) (width : ℕ) (witnesses : ℕ → List ℕ) : Bool :=
  (List.range 30).all (fun t => wheelCoverageCheck rows t width (witnesses t))

theorem wheelBlockCoverageCheck_class {rows : ℕ → ℕ} {width t : ℕ}
    {witnesses : ℕ → List ℕ}
    (h : wheelBlockCoverageCheck rows width witnesses = true) (ht : t < 30) :
    wheelCoverageCheck rows t width (witnesses t) = true :=
  List.all_eq_true.mp h t (List.mem_range.mpr ht)

theorem wheel_classes_of_block_intervals {origin total blockWidth blockCount : ℕ}
    (hwidth : 0 < blockWidth) (hcapacity : total ≤ blockWidth * blockCount)
    (hblocks : ∀ b : ℕ, b < blockCount → ∀ t : ℕ, t < 30 →
      ∀ i : ℕ, i < wheelLocalWidth total blockWidth b →
      0 < OeisA261627.a (wheelCentre origin (blockWidth * b) i t)) :
    ∀ t : ℕ, t < 30 → ∀ q : ℕ, q < total →
      0 < OeisA261627.a (wheelCentre origin 0 q t) := by
  intro t ht q hq
  let b := q / blockWidth
  let i := q % blockWidth
  have hb : b < blockCount := by
    apply (Nat.div_lt_iff_lt_mul hwidth).mpr
    have h := lt_of_lt_of_le hq hcapacity
    simpa only [Nat.mul_comm] using h
  have hiwidth : i < blockWidth := Nat.mod_lt q hwidth
  have hdecomp : q = blockWidth * b + i := (Nat.div_add_mod q blockWidth).symm
  have hitail : i < total - blockWidth * b := by omega
  have hi : i < wheelLocalWidth total blockWidth b := lt_min hiwidth hitail
  have heq : wheelCentre origin 0 q t = wheelCentre origin (blockWidth * b) i t := by
    unfold wheelCentre
    omega
  rw [heq]
  exact hblocks b hb t ht i hi

/-- Materialized local rows may be chosen inside each block certificate. -/
theorem positive_through_of_wheel_block_certificates
    {origin prefixBound upper total blockWidth blockCount : ℕ}
    {witnesses : ℕ → ℕ → List ℕ}
    (horigin : 2500 ≤ origin)
    (hprefixorigin : 30 * origin ≤ prefixBound + 1)
    (hupper : upper < 30 * (origin + total))
    (hwidth : 0 < blockWidth) (hcapacity : total ≤ blockWidth * blockCount)
    (hprefix : ∀ n : ℕ, 6 < n → n ≤ prefixBound → 0 < OeisA261627.a n)
    (hprime : ∀ b : ℕ, b < blockCount → ∀ t : ℕ, t < 30 →
      ∀ p ∈ witnesses b t, p.Prime)
    (hbound : ∀ b : ℕ, b < blockCount → ∀ t : ℕ, t < 30 →
      ∀ p ∈ witnesses b t, p ≤ 22500)
    (hcert : ∀ b : ℕ, b < blockCount → ∃ rows : ℕ → ℕ,
      WheelRowsSound (30000 + 30 * (origin - 2500 + blockWidth * b)) rows ∧
      wheelBlockCoverageCheck rows (wheelLocalWidth total blockWidth b) (witnesses b) = true) :
    ∀ n : ℕ, 6 < n → n ≤ upper → 0 < OeisA261627.a n := by
  apply positive_through_of_wheel_classes
    (origin := origin) (prefixBound := prefixBound) (upper := upper) (count := total)
    hprefixorigin hupper hprefix
  apply wheel_classes_of_block_intervals
    (origin := origin) (total := total) (blockWidth := blockWidth) (blockCount := blockCount)
    hwidth hcapacity
  intro b hb t ht i hi
  obtain ⟨rows, hs, hc⟩ := hcert b hb
  exact wheel_positive_of_checked_coverage horigin hs (hprime b hb t ht)
    (hbound b hb t ht) (wheelBlockCoverageCheck_class hc ht) hi

/-- Specialization to the complete target with the compact checked prefix. -/
theorem positive_through_billion_of_wheel_block_certificates
    {blockWidth blockCount : ℕ} {witnesses : ℕ → ℕ → List ℕ}
    (hwidth : 0 < blockWidth) (hcapacity : 33330001 ≤ blockWidth * blockCount)
    (hprefix : ∀ n : ℕ, 6 < n → n ≤ 100000 → 0 < OeisA261627.a n)
    (hprime : ∀ b : ℕ, b < blockCount → ∀ t : ℕ, t < 30 →
      ∀ p ∈ witnesses b t, p.Prime)
    (hbound : ∀ b : ℕ, b < blockCount → ∀ t : ℕ, t < 30 →
      ∀ p ∈ witnesses b t, p ≤ 22500)
    (hcert : ∀ b : ℕ, b < blockCount → ∃ rows : ℕ → ℕ,
      WheelRowsSound (30000 + 30 * (833 + blockWidth * b)) rows ∧
      wheelBlockCoverageCheck rows (wheelLocalWidth 33330001 blockWidth b) (witnesses b) = true) :
    ∀ n : ℕ, 6 < n → n ≤ 1000000000 → 0 < OeisA261627.a n :=
  positive_through_of_wheel_block_certificates
    (origin := 3333) (prefixBound := 100000) (upper := 1000000000) (total := 33330001)
    (by decide) (by decide) (by decide) hwidth hcapacity hprefix hprime hbound hcert

end P8Certificate

/- WheelWitnessSupport -/

namespace P8Certificate

/-- A short explicit prefix, independently identified with the proved prime list. -/
def wheelCommonRaw : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem wheelCommonRaw_eq : wheelCommonRaw = tiledEvenWitnesses 22500 299 := by
  decide +kernel

/-- Residues outside the wheel cannot contribute to these large centres. -/
def wheelWitnessAllowed (t p : Nat) : Bool :=
  let k := wheelDelta t p
  P8WheelMath.wheelResidues.contains ((t + 45000 - k) % 30) &&
    P8WheelMath.wheelResidues.contains ((t + k) % 30)

def wheelCommonWitnesses (t : Nat) : List Nat :=
  wheelCommonRaw.filter (wheelWitnessAllowed t)

/-- Every additional index decodes through the separately certified prime pool. -/
def wheelWitnessesForCode (t code : Nat) : List Nat :=
  wheelCommonWitnesses t ++ decodeWitnessGaps packedWitnessLookup 2048 code 299

theorem wheelCommonWitnesses_spec {t p : Nat}
    (hp : p ∈ wheelCommonWitnesses t) : p.Prime ∧ p ≤ 22500 := by
  have hmem := (List.mem_filter.mp hp).1
  rw [wheelCommonRaw_eq] at hmem
  exact tiledEvenWitnesses_spec (by decide : 2 ≤ 22500) hmem

theorem wheelWitnessesForCode_spec {t code p : Nat}
    (hp : p ∈ wheelWitnessesForCode t code) : p.Prime ∧ p ≤ 22500 := by
  rcases List.mem_append.mp hp with hc | he
  · exact wheelCommonWitnesses_spec hc
  · have h := decodeWitnessGaps_spec
      (P := fun q => q.Prime ∧ q % 2 = 1 ∧ q ≤ 22500)
      (lookup := packedWitnessLookup) packedWitnessLookup_good 2048 code 299 p he
    exact ⟨h.1, h.2.2⟩

end P8Certificate

/- BalancedOrSupport -/

namespace P8Certificate

theorem foldl_or_eq_orMasks {α : Type*} (f : α → Nat) (ps : List α) (acc : Nat) :
    ps.foldl (fun a p => a ||| f p) acc = acc ||| orMasks f ps := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [testBit_foldl_or_iff, testBit_or_iff, testBit_orMasks_iff]

theorem orMasks_append {α : Type*} (f : α → Nat) (left right : List α) :
    orMasks f (left ++ right) = orMasks f left ||| orMasks f right := by
  unfold orMasks
  rw [List.foldl_append]
  exact foldl_or_eq_orMasks f right (left.foldl (fun a p => a ||| f p) 0)

/-- Split a known witness list into a balanced OR tree; fuel zero remains exact. -/
def balancedOrMasks {α : Type*} (f : α → Nat) : Nat → List α → Nat
  | 0, ps => orMasks f ps
  | _ + 1, [] => 0
  | _ + 1, [p] => f p
  | fuel + 1, p :: q :: ps =>
      let all := p :: q :: ps
      let half := all.length / 2
      Nat.lor (balancedOrMasks f fuel (all.take half))
        (balancedOrMasks f fuel (all.drop half))

theorem balancedOrMasks_eq_orMasks {α : Type*} (f : α → Nat) (fuel : Nat)
    (ps : List α) : balancedOrMasks f fuel ps = orMasks f ps := by
  induction fuel generalizing ps with
  | zero => rfl
  | succ fuel ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      cases ps with
      | nil => simp [balancedOrMasks, orMasks]
      | cons q ps =>
        change (balancedOrMasks f fuel ((p :: q :: ps).take ((p :: q :: ps).length / 2)) |||
          balancedOrMasks f fuel ((p :: q :: ps).drop ((p :: q :: ps).length / 2))) = _
        rw [ih, ih, ← orMasks_append, List.take_append_drop]

end P8Certificate

/- P8WheelDataNat -/

namespace P8WheelData

def inverseCoeff30 (r : Nat) : Nat :=
  match r with
  | 1 => 29 | 7 => 17 | 11 => 19 | 13 => 23
  | 17 => 7 | 19 => 11 | 23 => 13 | 29 => 1
  | _ => 0

def inverse30 (p : Nat) : Nat :=
  (inverseCoeff30 (p % 30) * p + 1) / 30

/-- Candidate data only; every mathematical property is checked separately. -/
def nativeGeo : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, p, k =>
    if k == 0 then 0 else
      let h := k / 2
      let g := nativeGeo fuel p h
      let gg := Nat.lor g (Nat.shiftLeft g (h * p))
      if k % 2 == 0 then gg else Nat.lor gg (Nat.shiftLeft 1 ((k - 1) * p))

def nativeRows (width : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut a1 := 0
  let mut a7 := 0
  let mut a11 := 0
  let mut a13 := 0
  let mut a17 := 0
  let mut a19 := 0
  let mut a23 := 0
  let mut a29 := 0
  for p in P8Certificate.smallPrimes do
    if 5 < p then
      let inverse := inverse30 p
      let g := nativeGeo 30 p (width / p + 1)
      a1 := Nat.lor a1 (Nat.shiftLeft g (((p - 30001 % p) * inverse) % p))
      a7 := Nat.lor a7 (Nat.shiftLeft g (((p - 30007 % p) * inverse) % p))
      a11 := Nat.lor a11 (Nat.shiftLeft g (((p - 30011 % p) * inverse) % p))
      a13 := Nat.lor a13 (Nat.shiftLeft g (((p - 30013 % p) * inverse) % p))
      a17 := Nat.lor a17 (Nat.shiftLeft g (((p - 30017 % p) * inverse) % p))
      a19 := Nat.lor a19 (Nat.shiftLeft g (((p - 30019 % p) * inverse) % p))
      a23 := Nat.lor a23 (Nat.shiftLeft g (((p - 30023 % p) * inverse) % p))
      a29 := Nat.lor a29 (Nat.shiftLeft g (((p - 30029 % p) * inverse) % p))
  let mask := (1 <<< width) - 1
  return (Nat.land (Nat.xor mask a1) mask,
    Nat.land (Nat.xor mask a7) mask,
    Nat.land (Nat.xor mask a11) mask,
    Nat.land (Nat.xor mask a13) mask,
    Nat.land (Nat.xor mask a17) mask,
    Nat.land (Nat.xor mask a19) mask,
    Nat.land (Nat.xor mask a23) mask,
    Nat.land (Nat.xor mask a29) mask)

noncomputable def rowData : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  eval% (nativeRows 33334000)

noncomputable def b1 : Nat := dsimp% [rowData] rowData.1
noncomputable def b7 : Nat := dsimp% [rowData] rowData.2.1
noncomputable def b11 : Nat := dsimp% [rowData] rowData.2.2.1
noncomputable def b13 : Nat := dsimp% [rowData] rowData.2.2.2.1
noncomputable def b17 : Nat := dsimp% [rowData] rowData.2.2.2.2.1
noncomputable def b19 : Nat := dsimp% [rowData] rowData.2.2.2.2.2.1
noncomputable def b23 : Nat := dsimp% [rowData] rowData.2.2.2.2.2.2.1
noncomputable def b29 : Nat := dsimp% [rowData] rowData.2.2.2.2.2.2.2

noncomputable def rows (r : Nat) : Nat :=
  match r with
  | 1 => b1 | 7 => b7 | 11 => b11 | 13 => b13
  | 17 => b17 | 19 => b19 | 23 => b23 | 29 => b29
  | _ => 0

noncomputable def geoFast (p : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ rec k =>
    if k = 0 then 0 else
      let g := rec (k / 2)
      let gg := Nat.lor g (Nat.shiftLeft g ((k / 2) * p))
      if k % 2 = 0 then gg else Nat.lor gg (Nat.shiftLeft 1 ((k - 1) * p)))

noncomputable def strikeOffset (r p inverse : Nat) : Nat :=
  ((p - (30000 + r) % p) * inverse) % p

noncomputable def check (p inverse g : Nat) : Nat :=
  Nat.lor
    (Nat.lor
      (Nat.lor (Nat.land b1 (Nat.shiftLeft g (strikeOffset 1 p inverse)))
        (Nat.land b7 (Nat.shiftLeft g (strikeOffset 7 p inverse))))
      (Nat.lor (Nat.land b11 (Nat.shiftLeft g (strikeOffset 11 p inverse)))
        (Nat.land b13 (Nat.shiftLeft g (strikeOffset 13 p inverse)))))
    (Nat.lor
      (Nat.lor (Nat.land b17 (Nat.shiftLeft g (strikeOffset 17 p inverse)))
        (Nat.land b19 (Nat.shiftLeft g (strikeOffset 19 p inverse))))
      (Nat.lor (Nat.land b23 (Nat.shiftLeft g (strikeOffset 23 p inverse)))
        (Nat.land b29 (Nat.shiftLeft g (strikeOffset 29 p inverse)))))

noncomputable def primeCheck (p : Nat) : Prop :=
  (30 * inverse30 p) % p = 1 ∧
  check p (inverse30 p) (geoFast p 30 (33334000 / p + 1)) = 0

noncomputable def primeCheckBool (p : Nat) : Bool :=
  ((30 * inverse30 p) % p == 1) &&
  (check p (inverse30 p) (geoFast p 30 (33334000 / p + 1)) == 0)

end P8WheelData

/- WheelDataSoundness -/

namespace P8WheelMath

theorem actual_geoFast_eq (p fuel k : Nat) :
    P8WheelData.geoFast p fuel k = P8Certificate.geo p fuel k := by
  change geoFast p fuel k = P8Certificate.geo p fuel k
  exact geoFast_eq p fuel k

theorem actual_check_eq (p inverse g : Nat) :
    P8WheelData.check p inverse g = wheelCheck P8WheelData.rows p inverse g := by
  rfl

theorem actual_primeCheckBool_eq (p : Nat) :
    P8WheelData.primeCheckBool p =
      wheelCertificateCheck P8WheelData.rows p (P8WheelData.inverse30 p)
        (P8WheelData.geoFast p 30 (rowWidth / p + 1)) := by
  rfl

theorem actual_rows_zero (r : Nat) (hr : r ∉ wheelResidues) :
    P8WheelData.rows r = 0 := by
  unfold P8WheelData.rows
  split <;> simp_all [wheelResidues]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem actual_rows_bounds : rowsBoundCheck P8WheelData.rows = true := by
  decide +kernel

/-- Only the finite trial-prime certificates remain as an input to actual row soundness. -/
theorem actual_rows_sound
    (hchecks : ∀ p ∈ wheelTrialPrimes, P8WheelData.primeCheckBool p = true) :
    ∀ r i : Nat, (P8WheelData.rows r).testBit i = true →
      (30000 + r + 30 * i).Prime := by
  refine rows_sound_from_certificates
    (rows := P8WheelData.rows) (inverse := P8WheelData.inverse30)
    (masks := fun p => P8WheelData.geoFast p 30 (rowWidth / p + 1))
    actual_rows_zero actual_rows_bounds ?_ ?_
  · intro p _
    exact actual_geoFast_eq p 30 (rowWidth / p + 1)
  · intro p hp
    rw [← actual_primeCheckBool_eq]
    exact hchecks p hp

end P8WheelMath

/- P8WheelPrimeCertificates -/

namespace P8WheelPrimeCertificate

open P8WheelData P8WheelMath

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch000 : CertifiedBatch primeCheckBool :=
  ⟨[7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch001 : CertifiedBatch primeCheckBool :=
  ⟨[71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch002 : CertifiedBatch primeCheckBool :=
  ⟨[151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch003 : CertifiedBatch primeCheckBool :=
  ⟨[239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch004 : CertifiedBatch primeCheckBool :=
  ⟨[337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch005 : CertifiedBatch primeCheckBool :=
  ⟨[433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch006 : CertifiedBatch primeCheckBool :=
  ⟨[541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch007 : CertifiedBatch primeCheckBool :=
  ⟨[641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch008 : CertifiedBatch primeCheckBool :=
  ⟨[743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch009 : CertifiedBatch primeCheckBool :=
  ⟨[857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch010 : CertifiedBatch primeCheckBool :=
  ⟨[971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch011 : CertifiedBatch primeCheckBool :=
  ⟨[1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch012 : CertifiedBatch primeCheckBool :=
  ⟨[1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch013 : CertifiedBatch primeCheckBool :=
  ⟨[1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch014 : CertifiedBatch primeCheckBool :=
  ⟨[1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch015 : CertifiedBatch primeCheckBool :=
  ⟨[1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch016 : CertifiedBatch primeCheckBool :=
  ⟨[1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch017 : CertifiedBatch primeCheckBool :=
  ⟨[1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch018 : CertifiedBatch primeCheckBool :=
  ⟨[1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch019 : CertifiedBatch primeCheckBool :=
  ⟨[2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch020 : CertifiedBatch primeCheckBool :=
  ⟨[2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch021 : CertifiedBatch primeCheckBool :=
  ⟨[2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch022 : CertifiedBatch primeCheckBool :=
  ⟨[2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch023 : CertifiedBatch primeCheckBool :=
  ⟨[2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch024 : CertifiedBatch primeCheckBool :=
  ⟨[2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch025 : CertifiedBatch primeCheckBool :=
  ⟨[2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch026 : CertifiedBatch primeCheckBool :=
  ⟨[2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch027 : CertifiedBatch primeCheckBool :=
  ⟨[3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch028 : CertifiedBatch primeCheckBool :=
  ⟨[3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch029 : CertifiedBatch primeCheckBool :=
  ⟨[3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch030 : CertifiedBatch primeCheckBool :=
  ⟨[3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch031 : CertifiedBatch primeCheckBool :=
  ⟨[3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch032 : CertifiedBatch primeCheckBool :=
  ⟨[3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch033 : CertifiedBatch primeCheckBool :=
  ⟨[3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch034 : CertifiedBatch primeCheckBool :=
  ⟨[3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch035 : CertifiedBatch primeCheckBool :=
  ⟨[4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch036 : CertifiedBatch primeCheckBool :=
  ⟨[4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch037 : CertifiedBatch primeCheckBool :=
  ⟨[4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch038 : CertifiedBatch primeCheckBool :=
  ⟨[4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch039 : CertifiedBatch primeCheckBool :=
  ⟨[4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch040 : CertifiedBatch primeCheckBool :=
  ⟨[4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch041 : CertifiedBatch primeCheckBool :=
  ⟨[4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch042 : CertifiedBatch primeCheckBool :=
  ⟨[5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch043 : CertifiedBatch primeCheckBool :=
  ⟨[5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch044 : CertifiedBatch primeCheckBool :=
  ⟨[5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch045 : CertifiedBatch primeCheckBool :=
  ⟨[5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch046 : CertifiedBatch primeCheckBool :=
  ⟨[5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch047 : CertifiedBatch primeCheckBool :=
  ⟨[5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch048 : CertifiedBatch primeCheckBool :=
  ⟨[5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch049 : CertifiedBatch primeCheckBool :=
  ⟨[6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch050 : CertifiedBatch primeCheckBool :=
  ⟨[6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch051 : CertifiedBatch primeCheckBool :=
  ⟨[6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch052 : CertifiedBatch primeCheckBool :=
  ⟨[6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch053 : CertifiedBatch primeCheckBool :=
  ⟨[6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch054 : CertifiedBatch primeCheckBool :=
  ⟨[6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch055 : CertifiedBatch primeCheckBool :=
  ⟨[6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch056 : CertifiedBatch primeCheckBool :=
  ⟨[6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch057 : CertifiedBatch primeCheckBool :=
  ⟨[7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch058 : CertifiedBatch primeCheckBool :=
  ⟨[7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch059 : CertifiedBatch primeCheckBool :=
  ⟨[7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch060 : CertifiedBatch primeCheckBool :=
  ⟨[7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch061 : CertifiedBatch primeCheckBool :=
  ⟨[7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch062 : CertifiedBatch primeCheckBool :=
  ⟨[7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch063 : CertifiedBatch primeCheckBool :=
  ⟨[8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch064 : CertifiedBatch primeCheckBool :=
  ⟨[8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch065 : CertifiedBatch primeCheckBool :=
  ⟨[8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch066 : CertifiedBatch primeCheckBool :=
  ⟨[8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch067 : CertifiedBatch primeCheckBool :=
  ⟨[8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch068 : CertifiedBatch primeCheckBool :=
  ⟨[8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch069 : CertifiedBatch primeCheckBool :=
  ⟨[8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch070 : CertifiedBatch primeCheckBool :=
  ⟨[9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch071 : CertifiedBatch primeCheckBool :=
  ⟨[9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch072 : CertifiedBatch primeCheckBool :=
  ⟨[9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch073 : CertifiedBatch primeCheckBool :=
  ⟨[9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch074 : CertifiedBatch primeCheckBool :=
  ⟨[9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch075 : CertifiedBatch primeCheckBool :=
  ⟨[9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch076 : CertifiedBatch primeCheckBool :=
  ⟨[9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch077 : CertifiedBatch primeCheckBool :=
  ⟨[10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch078 : CertifiedBatch primeCheckBool :=
  ⟨[10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch079 : CertifiedBatch primeCheckBool :=
  ⟨[10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch080 : CertifiedBatch primeCheckBool :=
  ⟨[10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch081 : CertifiedBatch primeCheckBool :=
  ⟨[10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch082 : CertifiedBatch primeCheckBool :=
  ⟨[10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch083 : CertifiedBatch primeCheckBool :=
  ⟨[10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch084 : CertifiedBatch primeCheckBool :=
  ⟨[11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch085 : CertifiedBatch primeCheckBool :=
  ⟨[11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch086 : CertifiedBatch primeCheckBool :=
  ⟨[11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch087 : CertifiedBatch primeCheckBool :=
  ⟨[11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch088 : CertifiedBatch primeCheckBool :=
  ⟨[11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch089 : CertifiedBatch primeCheckBool :=
  ⟨[11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch090 : CertifiedBatch primeCheckBool :=
  ⟨[12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch091 : CertifiedBatch primeCheckBool :=
  ⟨[12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch092 : CertifiedBatch primeCheckBool :=
  ⟨[12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch093 : CertifiedBatch primeCheckBool :=
  ⟨[12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch094 : CertifiedBatch primeCheckBool :=
  ⟨[12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch095 : CertifiedBatch primeCheckBool :=
  ⟨[12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch096 : CertifiedBatch primeCheckBool :=
  ⟨[12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch097 : CertifiedBatch primeCheckBool :=
  ⟨[13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch098 : CertifiedBatch primeCheckBool :=
  ⟨[13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch099 : CertifiedBatch primeCheckBool :=
  ⟨[13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch100 : CertifiedBatch primeCheckBool :=
  ⟨[13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch101 : CertifiedBatch primeCheckBool :=
  ⟨[13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch102 : CertifiedBatch primeCheckBool :=
  ⟨[13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch103 : CertifiedBatch primeCheckBool :=
  ⟨[13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch104 : CertifiedBatch primeCheckBool :=
  ⟨[14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341, 14347], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch105 : CertifiedBatch primeCheckBool :=
  ⟨[14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch106 : CertifiedBatch primeCheckBool :=
  ⟨[14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch107 : CertifiedBatch primeCheckBool :=
  ⟨[14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch108 : CertifiedBatch primeCheckBool :=
  ⟨[14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch109 : CertifiedBatch primeCheckBool :=
  ⟨[14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch110 : CertifiedBatch primeCheckBool :=
  ⟨[15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch111 : CertifiedBatch primeCheckBool :=
  ⟨[15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch112 : CertifiedBatch primeCheckBool :=
  ⟨[15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch113 : CertifiedBatch primeCheckBool :=
  ⟨[15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch114 : CertifiedBatch primeCheckBool :=
  ⟨[15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch115 : CertifiedBatch primeCheckBool :=
  ⟨[15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch116 : CertifiedBatch primeCheckBool :=
  ⟨[15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch117 : CertifiedBatch primeCheckBool :=
  ⟨[16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch118 : CertifiedBatch primeCheckBool :=
  ⟨[16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433, 16447, 16451], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch119 : CertifiedBatch primeCheckBool :=
  ⟨[16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch120 : CertifiedBatch primeCheckBool :=
  ⟨[16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch121 : CertifiedBatch primeCheckBool :=
  ⟨[16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch122 : CertifiedBatch primeCheckBool :=
  ⟨[16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch123 : CertifiedBatch primeCheckBool :=
  ⟨[17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch124 : CertifiedBatch primeCheckBool :=
  ⟨[17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401, 17417], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch125 : CertifiedBatch primeCheckBool :=
  ⟨[17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch126 : CertifiedBatch primeCheckBool :=
  ⟨[17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch127 : CertifiedBatch primeCheckBool :=
  ⟨[17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851, 17863, 17881, 17891, 17903], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch128 : CertifiedBatch primeCheckBool :=
  ⟨[17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch129 : CertifiedBatch primeCheckBool :=
  ⟨[18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch130 : CertifiedBatch primeCheckBool :=
  ⟨[18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch131 : CertifiedBatch primeCheckBool :=
  ⟨[18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch132 : CertifiedBatch primeCheckBool :=
  ⟨[18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch133 : CertifiedBatch primeCheckBool :=
  ⟨[18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803, 18839], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch134 : CertifiedBatch primeCheckBool :=
  ⟨[18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch135 : CertifiedBatch primeCheckBool :=
  ⟨[19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch136 : CertifiedBatch primeCheckBool :=
  ⟨[19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch137 : CertifiedBatch primeCheckBool :=
  ⟨[19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch138 : CertifiedBatch primeCheckBool :=
  ⟨[19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch139 : CertifiedBatch primeCheckBool :=
  ⟨[19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813, 19819], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch140 : CertifiedBatch primeCheckBool :=
  ⟨[19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch141 : CertifiedBatch primeCheckBool :=
  ⟨[19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107, 20113, 20117], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch142 : CertifiedBatch primeCheckBool :=
  ⟨[20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249, 20261, 20269], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch143 : CertifiedBatch primeCheckBool :=
  ⟨[20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399, 20407, 20411], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch144 : CertifiedBatch primeCheckBool :=
  ⟨[20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch145 : CertifiedBatch primeCheckBool :=
  ⟨[20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753, 20759], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch146 : CertifiedBatch primeCheckBool :=
  ⟨[20771, 20773, 20789, 20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903, 20921, 20929, 20939], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch147 : CertifiedBatch primeCheckBool :=
  ⟨[20947, 20959, 20963, 20981, 20983, 21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059, 21061, 21067, 21089], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch148 : CertifiedBatch primeCheckBool :=
  ⟨[21101, 21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193, 21211, 21221, 21227], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch149 : CertifiedBatch primeCheckBool :=
  ⟨[21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383, 21391, 21397, 21401], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch150 : CertifiedBatch primeCheckBool :=
  ⟨[21407, 21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529, 21557, 21559], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch151 : CertifiedBatch primeCheckBool :=
  ⟨[21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617, 21647, 21649, 21661, 21673, 21683, 21701], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch152 : CertifiedBatch primeCheckBool :=
  ⟨[21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839, 21841, 21851], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch153 : CertifiedBatch primeCheckBool :=
  ⟨[21859, 21863, 21871, 21881, 21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991, 21997, 22003, 22013, 22027], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch154 : CertifiedBatch primeCheckBool :=
  ⟨[22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch155 : CertifiedBatch primeCheckBool :=
  ⟨[22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273, 22277, 22279, 22283, 22291, 22303], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch156 : CertifiedBatch primeCheckBool :=
  ⟨[22307, 22343, 22349, 22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch157 : CertifiedBatch primeCheckBool :=
  ⟨[22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637, 22639, 22643, 22651], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch158 : CertifiedBatch primeCheckBool :=
  ⟨[22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch159 : CertifiedBatch primeCheckBool :=
  ⟨[22807, 22811, 22817, 22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch160 : CertifiedBatch primeCheckBool :=
  ⟨[22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch161 : CertifiedBatch primeCheckBool :=
  ⟨[23099, 23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227, 23251, 23269, 23279], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch162 : CertifiedBatch primeCheckBool :=
  ⟨[23291, 23293, 23297, 23311, 23321, 23327, 23333, 23339, 23357, 23369, 23371, 23399, 23417, 23431, 23447, 23459], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch163 : CertifiedBatch primeCheckBool :=
  ⟨[23473, 23497, 23509, 23531, 23537, 23539, 23549, 23557, 23561, 23563, 23567, 23581, 23593, 23599, 23603, 23609], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch164 : CertifiedBatch primeCheckBool :=
  ⟨[23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch165 : CertifiedBatch primeCheckBool :=
  ⟨[23767, 23773, 23789, 23801, 23813, 23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch166 : CertifiedBatch primeCheckBool :=
  ⟨[23909, 23911, 23917, 23929, 23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch167 : CertifiedBatch primeCheckBool :=
  ⟨[24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137, 24151, 24169, 24179], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch168 : CertifiedBatch primeCheckBool :=
  ⟨[24181, 24197, 24203, 24223, 24229, 24239, 24247, 24251, 24281, 24317, 24329, 24337, 24359, 24371, 24373, 24379], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch169 : CertifiedBatch primeCheckBool :=
  ⟨[24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499, 24509, 24517, 24527, 24533, 24547], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch170 : CertifiedBatch primeCheckBool :=
  ⟨[24551, 24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch171 : CertifiedBatch primeCheckBool :=
  ⟨[24767, 24781, 24793, 24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch172 : CertifiedBatch primeCheckBool :=
  ⟨[24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097, 25111], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch173 : CertifiedBatch primeCheckBool :=
  ⟨[25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237, 25243, 25247, 25253], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch174 : CertifiedBatch primeCheckBool :=
  ⟨[25261, 25301, 25303, 25307, 25309, 25321, 25339, 25343, 25349, 25357, 25367, 25373, 25391, 25409, 25411, 25423], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch175 : CertifiedBatch primeCheckBool :=
  ⟨[25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541, 25561, 25577, 25579, 25583, 25589, 25601], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch176 : CertifiedBatch primeCheckBool :=
  ⟨[25603, 25609, 25621, 25633, 25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717, 25733, 25741, 25747], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch177 : CertifiedBatch primeCheckBool :=
  ⟨[25759, 25763, 25771, 25793, 25799, 25801, 25819, 25841, 25847, 25849, 25867, 25873, 25889, 25903, 25913, 25919], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch178 : CertifiedBatch primeCheckBool :=
  ⟨[25931, 25933, 25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021, 26029, 26041, 26053, 26083], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch179 : CertifiedBatch primeCheckBool :=
  ⟨[26099, 26107, 26111, 26113, 26119, 26141, 26153, 26161, 26171, 26177, 26183, 26189, 26203, 26209, 26227, 26237], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch180 : CertifiedBatch primeCheckBool :=
  ⟨[26249, 26251, 26261, 26263, 26267, 26293, 26297, 26309, 26317, 26321, 26339, 26347, 26357, 26371, 26387, 26393], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch181 : CertifiedBatch primeCheckBool :=
  ⟨[26399, 26407, 26417, 26423, 26431, 26437, 26449, 26459, 26479, 26489, 26497, 26501, 26513, 26539, 26557, 26561], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch182 : CertifiedBatch primeCheckBool :=
  ⟨[26573, 26591, 26597, 26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693, 26699, 26701, 26711, 26713], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch183 : CertifiedBatch primeCheckBool :=
  ⟨[26717, 26723, 26729, 26731, 26737, 26759, 26777, 26783, 26801, 26813, 26821, 26833, 26839, 26849, 26861, 26863], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch184 : CertifiedBatch primeCheckBool :=
  ⟨[26879, 26881, 26891, 26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959, 26981, 26987, 26993, 27011, 27017], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch185 : CertifiedBatch primeCheckBool :=
  ⟨[27031, 27043, 27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143, 27179, 27191, 27197], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch186 : CertifiedBatch primeCheckBool :=
  ⟨[27211, 27239, 27241, 27253, 27259, 27271, 27277, 27281, 27283, 27299, 27329, 27337, 27361, 27367, 27397, 27407], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch187 : CertifiedBatch primeCheckBool :=
  ⟨[27409, 27427, 27431, 27437, 27449, 27457, 27479, 27481, 27487, 27509, 27527, 27529, 27539, 27541, 27551, 27581], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch188 : CertifiedBatch primeCheckBool :=
  ⟨[27583, 27611, 27617, 27631, 27647, 27653, 27673, 27689, 27691, 27697, 27701, 27733, 27737, 27739, 27743, 27749], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch189 : CertifiedBatch primeCheckBool :=
  ⟨[27751, 27763, 27767, 27773, 27779, 27791, 27793, 27799, 27803, 27809, 27817, 27823, 27827, 27847, 27851, 27883], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch190 : CertifiedBatch primeCheckBool :=
  ⟨[27893, 27901, 27917, 27919, 27941, 27943, 27947, 27953, 27961, 27967, 27983, 27997, 28001, 28019, 28027, 28031], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch191 : CertifiedBatch primeCheckBool :=
  ⟨[28051, 28057, 28069, 28081, 28087, 28097, 28099, 28109, 28111, 28123, 28151, 28163, 28181, 28183, 28201, 28211], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch192 : CertifiedBatch primeCheckBool :=
  ⟨[28219, 28229, 28277, 28279, 28283, 28289, 28297, 28307, 28309, 28319, 28349, 28351, 28387, 28393, 28403, 28409], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch193 : CertifiedBatch primeCheckBool :=
  ⟨[28411, 28429, 28433, 28439, 28447, 28463, 28477, 28493, 28499, 28513, 28517, 28537, 28541, 28547, 28549, 28559], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch194 : CertifiedBatch primeCheckBool :=
  ⟨[28571, 28573, 28579, 28591, 28597, 28603, 28607, 28619, 28621, 28627, 28631, 28643, 28649, 28657, 28661, 28663], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch195 : CertifiedBatch primeCheckBool :=
  ⟨[28669, 28687, 28697, 28703, 28711, 28723, 28729, 28751, 28753, 28759, 28771, 28789, 28793, 28807, 28813, 28817], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch196 : CertifiedBatch primeCheckBool :=
  ⟨[28837, 28843, 28859, 28867, 28871, 28879, 28901, 28909, 28921, 28927, 28933, 28949, 28961, 28979, 29009, 29017], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch197 : CertifiedBatch primeCheckBool :=
  ⟨[29021, 29023, 29027, 29033, 29059, 29063, 29077, 29101, 29123, 29129, 29131, 29137, 29147, 29153, 29167, 29173], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch198 : CertifiedBatch primeCheckBool :=
  ⟨[29179, 29191, 29201, 29207, 29209, 29221, 29231, 29243, 29251, 29269, 29287, 29297, 29303, 29311, 29327, 29333], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch199 : CertifiedBatch primeCheckBool :=
  ⟨[29339, 29347, 29363, 29383, 29387, 29389, 29399, 29401, 29411, 29423, 29429, 29437, 29443, 29453, 29473, 29483], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch200 : CertifiedBatch primeCheckBool :=
  ⟨[29501, 29527, 29531, 29537, 29567, 29569, 29573, 29581, 29587, 29599, 29611, 29629, 29633, 29641, 29663, 29669], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch201 : CertifiedBatch primeCheckBool :=
  ⟨[29671, 29683, 29717, 29723, 29741, 29753, 29759, 29761, 29789, 29803, 29819, 29833, 29837, 29851, 29863, 29867], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch202 : CertifiedBatch primeCheckBool :=
  ⟨[29873, 29879, 29881, 29917, 29921, 29927, 29947, 29959, 29983, 29989, 30011, 30013, 30029, 30047, 30059, 30071], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch203 : CertifiedBatch primeCheckBool :=
  ⟨[30089, 30091, 30097, 30103, 30109, 30113, 30119, 30133, 30137, 30139, 30161, 30169, 30181, 30187, 30197, 30203], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch204 : CertifiedBatch primeCheckBool :=
  ⟨[30211, 30223, 30241, 30253, 30259, 30269, 30271, 30293, 30307, 30313, 30319, 30323, 30341, 30347, 30367, 30389], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch205 : CertifiedBatch primeCheckBool :=
  ⟨[30391, 30403, 30427, 30431, 30449, 30467, 30469, 30491, 30493, 30497, 30509, 30517, 30529, 30539, 30553, 30557], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch206 : CertifiedBatch primeCheckBool :=
  ⟨[30559, 30577, 30593, 30631, 30637, 30643, 30649, 30661, 30671, 30677, 30689, 30697, 30703, 30707, 30713, 30727], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch207 : CertifiedBatch primeCheckBool :=
  ⟨[30757, 30763, 30773, 30781, 30803, 30809, 30817, 30829, 30839, 30841, 30851, 30853, 30859, 30869, 30871, 30881], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch208 : CertifiedBatch primeCheckBool :=
  ⟨[30893, 30911, 30931, 30937, 30941, 30949, 30971, 30977, 30983, 31013, 31019, 31033, 31039, 31051, 31063, 31069], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch209 : CertifiedBatch primeCheckBool :=
  ⟨[31079, 31081, 31091, 31121, 31123, 31139, 31147, 31151, 31153, 31159, 31177, 31181, 31183, 31189, 31193, 31219], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch210 : CertifiedBatch primeCheckBool :=
  ⟨[31223, 31231, 31237, 31247, 31249, 31253, 31259, 31267, 31271, 31277, 31307, 31319, 31321, 31327, 31333, 31337], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch211 : CertifiedBatch primeCheckBool :=
  ⟨[31357, 31379, 31387, 31391, 31393, 31397, 31469, 31477, 31481, 31489, 31511, 31513, 31517, 31531, 31541, 31543], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch212 : CertifiedBatch primeCheckBool :=
  ⟨[31547, 31567, 31573, 31583, 31601, 31607, 31627, 31643, 31649, 31657, 31663, 31667, 31687, 31699, 31721, 31723], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch213 : CertifiedBatch primeCheckBool :=
  ⟨[31727, 31729, 31741, 31751, 31769, 31771, 31793, 31799, 31817, 31847, 31849, 31859, 31873, 31883, 31891, 31907], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch214 : CertifiedBatch primeCheckBool :=
  ⟨[31957, 31963, 31973, 31981, 31991, 32003, 32009, 32027, 32029, 32051, 32057, 32059, 32063, 32069, 32077, 32083], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch215 : CertifiedBatch primeCheckBool :=
  ⟨[32089, 32099, 32117, 32119, 32141, 32143, 32159, 32173, 32183, 32189, 32191, 32203, 32213, 32233, 32237, 32251], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch216 : CertifiedBatch primeCheckBool :=
  ⟨[32257, 32261, 32297, 32299, 32303, 32309, 32321, 32323, 32327, 32341, 32353, 32359, 32363, 32369, 32371, 32377], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch217 : CertifiedBatch primeCheckBool :=
  ⟨[32381, 32401, 32411, 32413, 32423, 32429, 32441, 32443, 32467, 32479, 32491, 32497, 32503, 32507, 32531, 32533], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch218 : CertifiedBatch primeCheckBool :=
  ⟨[32537, 32561, 32563, 32569, 32573, 32579, 32587, 32603, 32609, 32611, 32621, 32633, 32647, 32653, 32687, 32693], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batch219 : CertifiedBatch primeCheckBool :=
  ⟨[32707, 32713, 32717, 32719, 32749], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def batches : List (CertifiedBatch primeCheckBool) :=
  [batch000, batch001, batch002, batch003, batch004, batch005, batch006, batch007, batch008, batch009, batch010, batch011, batch012, batch013, batch014, batch015, batch016, batch017, batch018, batch019, batch020, batch021, batch022, batch023, batch024, batch025, batch026, batch027, batch028, batch029, batch030, batch031, batch032, batch033, batch034, batch035, batch036, batch037, batch038, batch039, batch040, batch041, batch042, batch043, batch044, batch045, batch046, batch047, batch048, batch049, batch050, batch051, batch052, batch053, batch054, batch055, batch056, batch057, batch058, batch059, batch060, batch061, batch062, batch063, batch064, batch065, batch066, batch067, batch068, batch069, batch070, batch071, batch072, batch073, batch074, batch075, batch076, batch077, batch078, batch079, batch080, batch081, batch082, batch083, batch084, batch085, batch086, batch087, batch088, batch089, batch090, batch091, batch092, batch093, batch094, batch095, batch096, batch097, batch098, batch099, batch100, batch101, batch102, batch103, batch104, batch105, batch106, batch107, batch108, batch109, batch110, batch111, batch112, batch113, batch114, batch115, batch116, batch117, batch118, batch119, batch120, batch121, batch122, batch123, batch124, batch125, batch126, batch127, batch128, batch129, batch130, batch131, batch132, batch133, batch134, batch135, batch136, batch137, batch138, batch139, batch140, batch141, batch142, batch143, batch144, batch145, batch146, batch147, batch148, batch149, batch150, batch151, batch152, batch153, batch154, batch155, batch156, batch157, batch158, batch159, batch160, batch161, batch162, batch163, batch164, batch165, batch166, batch167, batch168, batch169, batch170, batch171, batch172, batch173, batch174, batch175, batch176, batch177, batch178, batch179, batch180, batch181, batch182, batch183, batch184, batch185, batch186, batch187, batch188, batch189, batch190, batch191, batch192, batch193, batch194, batch195, batch196, batch197, batch198, batch199, batch200, batch201, batch202, batch203, batch204, batch205, batch206, batch207, batch208, batch209, batch210, batch211, batch212, batch213, batch214, batch215, batch216, batch217, batch218, batch219]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem batches_cover : certifiedPrimes batches = wheelTrialPrimes := by
  decide +kernel

theorem allTrialChecks : ∀ p ∈ wheelTrialPrimes, primeCheckBool p = true :=
  certifiedBatches_all batches batches_cover

theorem rows_prime : ∀ r i : Nat, (P8WheelData.rows r).testBit i = true →
    (30000 + r + 30 * i).Prime :=
  actual_rows_sound allTrialChecks

end P8WheelPrimeCertificate

/- WheelCropSupport -/

namespace P8Certificate

/-- Eight residue rows; other residues contribute no occupied positions. -/
def wheelRowSelect (a1 a7 a11 a13 a17 a19 a23 a29 : Nat) : Nat → Nat
  | 1 => a1
  | 7 => a7
  | 11 => a11
  | 13 => a13
  | 17 => a17
  | 19 => a19
  | 23 => a23
  | 29 => a29
  | _ => 0

/-- Cropping the selector commutes with cropping each of its eight entries. -/
theorem cropWheelRows_wheelRowSelect
    (a1 a7 a11 a13 a17 a19 a23 a29 start width : Nat) :
    cropWheelRows (wheelRowSelect a1 a7 a11 a13 a17 a19 a23 a29) start width =
      wheelRowSelect ((a1 >>> start) &&& lowMask width)
        ((a7 >>> start) &&& lowMask width) ((a11 >>> start) &&& lowMask width)
        ((a13 >>> start) &&& lowMask width) ((a17 >>> start) &&& lowMask width)
        ((a19 >>> start) &&& lowMask width) ((a23 >>> start) &&& lowMask width)
        ((a29 >>> start) &&& lowMask width) := by
  funext r
  simp only [cropWheelRows, wheelRowSelect]
  split <;> simp_all

/-- Eight scalar crop identities transport global primality to materialized local rows. -/
theorem wheelRowSelect_crop_sound
    {base start width a1 a7 a11 a13 a17 a19 a23 a29 c1 c7 c11 c13 c17 c19 c23 c29 : Nat}
    (hs : WheelRowsSound base (wheelRowSelect a1 a7 a11 a13 a17 a19 a23 a29))
    (h1 : c1 = (a1 >>> start) &&& lowMask width)
    (h7 : c7 = (a7 >>> start) &&& lowMask width)
    (h11 : c11 = (a11 >>> start) &&& lowMask width)
    (h13 : c13 = (a13 >>> start) &&& lowMask width)
    (h17 : c17 = (a17 >>> start) &&& lowMask width)
    (h19 : c19 = (a19 >>> start) &&& lowMask width)
    (h23 : c23 = (a23 >>> start) &&& lowMask width)
    (h29 : c29 = (a29 >>> start) &&& lowMask width) :
    WheelRowsSound (base + 30 * start) (wheelRowSelect c1 c7 c11 c13 c17 c19 c23 c29) := by
  rw [h1, h7, h11, h13, h17, h19, h23, h29, ← cropWheelRows_wheelRowSelect]
  exact cropWheelRows_sound hs

end P8Certificate

/- WheelFinalSupport -/

namespace P8Certificate

/-- A cheap independent primality certificate for an arbitrary candidate witness. -/
def wheelWitnessCheck (p : Nat) : Bool :=
  (p == 2) || boundedOddPrimeCheck p

theorem wheelWitnessCheck_sound {p : Nat} (h : wheelWitnessCheck p = true) :
    p.Prime ∧ p ≤ 22500 := by
  have hparts : (p == 2) = true ∨ boundedOddPrimeCheck p = true := by
    simpa only [wheelWitnessCheck, Bool.or_eq_true] using h
  rcases hparts with hp | hp
  · have hp2 : p = 2 := beq_iff_eq.mp hp
    subst p
    exact ⟨by decide, by decide⟩
  · have hp' := boundedOddPrimeCheck_sound hp
    exact ⟨hp'.1, hp'.2.2⟩

theorem wheelWitnessListCheck_sound {ps : List Nat}
    (h : ps.all wheelWitnessCheck = true) :
    ∀ p ∈ ps, p.Prime ∧ p ≤ 22500 := by
  intro p hp
  exact wheelWitnessCheck_sound (List.all_eq_true.mp h p hp)

/-- Independent witness and coverage checks concern exactly the same literal lists. -/
theorem positive_through_billion_of_witness_certificates
    (witnesses : Nat → Nat → List Nat)
    (hgood : ∀ b : Nat, b < 9 → ∀ t : Nat, t < 30 →
      (witnesses b t).all wheelWitnessCheck = true)
    (hcert : ∀ b : Nat, b < 9 → ∃ rows : Nat → Nat,
      WheelRowsSound (30000 + 30 * (833 + 4000000 * b)) rows ∧
      wheelBlockCoverageCheck rows (wheelLocalWidth 33330001 4000000 b)
        (witnesses b) = true) :
    ∀ n : Nat, 6 < n → n ≤ 1000000000 → 0 < OeisA261627.a n := by
  apply positive_through_billion_of_wheel_block_certificates
    (blockWidth := 4000000) (blockCount := 9) (witnesses := witnesses)
    (by decide) (by decide) positive_through_100000
  · intro b hb t ht p hp
    exact (wheelWitnessListCheck_sound (hgood b hb t ht) p hp).1
  · intro b hb t ht p hp
    exact (wheelWitnessListCheck_sound (hgood b hb t ht) p hp).2
  · exact hcert

/-- Nine certified blocks and the checked short prefix cover the exact target range. -/
theorem positive_through_billion_of_code_certificates
    (extraCode : Nat → Nat → Nat)
    (hcert : ∀ b : Nat, b < 9 → ∃ rows : Nat → Nat,
      WheelRowsSound (30000 + 30 * (833 + 4000000 * b)) rows ∧
      wheelBlockCoverageCheck rows (wheelLocalWidth 33330001 4000000 b)
        (fun t => wheelWitnessesForCode t (extraCode b t)) = true) :
    ∀ n : Nat, 6 < n → n ≤ 1000000000 → 0 < OeisA261627.a n := by
  apply positive_through_billion_of_wheel_block_certificates
    (blockWidth := 4000000) (blockCount := 9)
    (witnesses := fun b t => wheelWitnessesForCode t (extraCode b t))
    (by decide) (by decide) positive_through_100000
  · intro b hb t ht p hp
    exact (wheelWitnessesForCode_spec hp).1
  · intro b hb t ht p hp
    exact (wheelWitnessesForCode_spec hp).2
  · exact hcert

end P8Certificate

/- P8WheelCoverage -/

/- Native data is untrusted: the kernel checks every witness and every coverage certificate. -/

namespace P8WheelCoverage

open P8Certificate

theorem fromBalanced {rows : Nat → Nat} {t width : Nat} {ps : List Nat}
    (h : Nat.land (balancedOrMasks (wheelPairMask rows t) 12 ps) (lowMask width) =
      lowMask width) : wheelCoverageCheck rows t width ps = true := by
  apply decide_eq_true
  simpa only [balancedOrMasks_eq_orMasks, wheelCoverage, Nat.land_eq] using h

def codes0 : List Nat :=
  [0x3070e60005f00030b000000aa500f0099fa00450b008700400000a0820400a400004069090070500000760003d0045af0c2742407409800fb2f52000702055906ac9308007af500b64000e52000f170d040b030380000de61f04038050070447000a46903,
   0xf40c803000890a00b00000201000010bef001203d000800001e00820c7f6f9b40504002fa6906005090d40009f088600308500091400000020000000bc9c09441f6c0b001c00010b0d64b00031e0f0020067d340c02609cc00082fb90ff03bb201290,
   0x55b4000360a56000000565d004d1da5434f00cc050b930960005604e6ad706040b0540000c2806380002409a70e50060c03cb3000e46040302002052000035f221d0a20031000ef007000694f000020369090010e9e04ec14f5864d0f50b65b60cf60405d94552a223440c594,
   0x60c5f0310083a90804f0026f50d0a55f0070300008445d000e400b20400b0301020500955900305093606c500c9a0000f8c05ea020404000f080eb401ba0cf40a3e979720fa10200c053080061bb0400520e645077c20c83df9dd073cef0864150097c270d790072060e5652,
   0x40100a000084e060e50490cd000ca400020d0f3a000030400cc00500709313e0100e003d7f0820a600800d000e0b0a851210a02800030000004054005098000006600072e0c000e608120e000000300f70b5000008201020093004c60903130445a3534,
   0x9000506e900006002000000d30fda0006b0004000a001000d300030e2040a0800c10506f0180914b300000000002030107000620500c8aa501020eb0ae50d59b10d36a090710153a9e1034000ba1402093200000010830643a0b0180607b07004c006,
   0xe00100005100380100d000a0303509000000000a000070040003000e2077000d0600400040c0e071000dc000090c90f200b000706052e4070a54b0b72e090060ab4006050e0f1b53b40e40310a50b203fd20a04b0bc0070def02ce308b510777dc068,
   0x4a30a006000a0b00021800f20000040cc33063100538344e509d00a2000087e300960e00976500007501a60007a140103540d0380e3400e1aa10008504a080072fc00938653b10500b20a03203ac90029451a97a0d0046f094530050650950992090830760b66136771b45e049858100,
   0x20f201ab400090ff00080902340b001440574f00a2903be022000400105908010d2c600eb0033000070040a240000ed00038310752e60302a040d00dbcbe0084018008093c59004c0210e008f4490a601f209b5003990aa440a1001e5716fa7d07c0660905080d3057a22704575d,
   0x7020070000a800040005af03d10c800210508307f00400e000570008001020304e06d081050040e4079000a0200007000f50b0003170f059500e080000606d00030895002007007305095100b0f000341847000b1c2040000f500ba70900e01c2c10a884,
   0xffe7006003f00002000e097d2000906600030024000070f330d01000003e003704f40d80302000722000706000e0d700910a0008f0000310200856305000c0a0047050204090363061d010a02300306710009600f300a7100005000dc7c900c9772060200,
   0x10f8000000050300000093173060300020050308f210900007005109040100006030503e4f6060d600430601700a09d0db00b0a00a6002f0006900084cb0ea020050070b0010700900e00173e70e0b900b0167d16fe07e9d0af17012050ff3007050e541,
   0x160e00000180066e09930002c040000b40d70088d2001cc20053012b70a24010d94d5a000999c44f00056e0017e007ea20300020a0db20f552602070a00867a30c610b63a20b2700900f4110000306a5703020bb66a03bdc453000405340100f91a06285a592822c370b0330aea302540,
   0x5400009200038d00a0d00d25009ace6000a32049c0f00c80879b0028004201000b1d0031f00049f010937400000a47800dbc804f201030e1a64bd00e61fdb50108470500e200350080095180a407f002994464e2000630406560cb0320950972b001f4d980d9ff57c1544941394a015,
   0x7002d05000000000060d310d7420161000505206d00000f3670000063005a0300400e00f0740fd000d00000400000220098630005d0e5040d000500ce0e03ab406060cf4030000315207b0f20d6023bf16fa000fc0000300006065e592034490759b,
   0x484a610045640d0abb0018b000104be00d0c01000d08799600400110000000000000001000104000810007100050500040000c06c80c100509e50050d00e60000089600a400b03ac000a50001f210a0436c074ecc2006000ddd00a780213c300fc055104,
   0xd000600000500225020401c700004000207065080000f000000000f0d06280e300210400030f601040800900000c8e507224700e0000027540560000005000630d08a103050c101000030f9004049b0142fa908a0080f5a7609530174d0002b0ec55884,
   0x2000b07000bd003002030f18000c50000f0deda04a20009100061000b00210000eb30041b674909067bb00007b408b510f002a2041b30e1d743002050a04b501ff04404c8b009a10eed05030000369299730439b1002e806b02006501850308934207187010b15736b4b41086303458b05,
   0x7080470c0b00b03066002000c6f39000043086e00a6d0002705056074bc00800769e123e60c0c44b0c07550970720c0100d0e80eb00298a4ab0f0a90d021e0807020df050353000fb0423000acd3637fd3a0b44c36009ca6d71a40975000604688965ba2099302dc01207a0e5,
   0x70000000090e000090000000050a0e0df8614000c407005100004930e0200650600b0e06f0e00e10024d232800fef308b090800800dab8000710e70600064100106b90661c040307e8858000400100090e54025100302c00a6a6639ae82300a00009a028,
   0xdc0ad0e60750000328c00107000002f0200d0303061000c0260b0009730a730c7000b300350485a008060d00001060065300ab00c8500000b0d056da4020f800000700e60010085010a0100000000600f90910000ec085d0f3000029b10070353252,
   0x200003400ac0b0b0170dd10317070900c4bc00c70000d7000ae0ccb0300301b6fa4b0008000e03000010c09400f000000003805009002002e000f00000c46e0014cb065b0200a591007dd000106000dccfb31001500b0004089e3080f13740084,
   0x700aba0a4a909698602d00810520e004b85431379509600340000c00c4702f0f3f4b00002009404c2e00470020000e1040d200b3050d03060409b803f9f04008d00027b0f000a005b0b0b8139f7048d6b9d000603884a2b645100052124f000723b02605d0010867d70434f97e4,
   0xf000a3f8da00ff80b004d2500d08f000a300ed90030800100042d800601c00000468004c20560101b752430000f734903600010432c040069aa474060801b31600072408b04ce1301f300005e9410d4141d6009b9864b340b60000a01c50651e1d030700488b0e0613d71ff044913138060,
   0x50000befe040ec000000000008000120060093d0004002400c0043086907700075009700f0004705b010b09c0000e0702000a00e00f2000005700004f5200702c004007a07806e406886c8e20100c0af300015847b6062942cd0b30775000010b13f8e,
   0x807005050b200b080e1000d000300600004f0070d7074a0008800068000600a23a0050109b90500060d00008000700090000020000a10005ce40c00703831000320c291010659103304305070005000d1bf922170b207c32b90e1782a20010009f4990,
   0xd106030a30000069000a960bb80f00900900680005002d17000000c00008061092000506005672000500d00200060b05a0018e70004004000aeea00600a00d520077e00ba00e0681d708005f0e002fed0400000e79102740001340049a7bb4a8327,
   0xf041009b8630000009080100c059003ea8d08a0318980005e90ab7d00000a10780c9a5004308f0010d070830008ef60301e45700870400f0000312c4caf2900031000ae8286a60440019b081701a0701000b271007640018100f7d0342d700065100410c4450974d07f9bde267,
   0xd47eb4232bd0000acc0e00e0597000d0b780066cc3a00100090d60240047707e2040952007604ee031b6005f0200ea845000e8050100060500f00180040083000f0030a03ec0032070d6d160d06406e610b0c0a3d3480b0012c5864800033423d06052023407775b0ca0b4525594,
   0xb078030020a000094b500e0603000e0a00d005e0040700140700004401ee000fe76040020042cf067fd00e200406070d0000080a0000050b00fe07008038b330006000d521d888050701000060040407706602b01010a5bc040590357860017320b88]

def codes1 : List Nat :=
  [0x16eda0dc009020200000108643d4590090100fa404f084c08306556079309070694080e0f0031042400000000dd0720a009a00a908300000200d0510000f07059024200f00828035ba051800250144540430b0600068fd60b04400c86020dd63da9a88bb810304941a10303,
   0x300fb200700a51200020a41b000a200c0400c09806360b075a10005a0090000b3060c8600a00060023050b0302000007eb00c800235600070c96157d00484e0ba08000006ec06a7000a1d62da1082098a9fae0d4c663027905072c678d30a95235977666bf00a05086a,
   0x4d28010140401990962011042d00905f0001200778069cc0b910000007416027080709a02005200904490403a30a08fc0671c30c0008b0203010060e000005fa300135401eeadac2080668c02b53779b024581390490402063103020d0310862ba510a1b0164baa0a7232056d857c7021088e4147a2234010e4,
   0x28c5f03624dc0d00b0ed8fa400405303502070bc0c3308f005e400b7900090a840680c9af5e3720a0283bd58034230055070ef70029e0100e106059ab80ef020053108200e9619b6701037204bc0160000830c915030061660add706030546c0357276914510986520705404ae9490b7774647e0b2,
   0x90076076030000062e000c303f00500a900900650200600f36d01043000009f00005020099269066329000c100009022b00050e0cc2d001000000a54bab60030100a410a405600202507fa0d708120b1660933bddae073c90a870002e02045ced03201f09b18133a075104,
   0x403000080393c00f00e00a0b500400a075202db03000030087a6074780000000e000600a0f08c10300b1c26091a040400ed67050050030a200900654c50f4ca020e7c52a0b033b3507702053000263c0a038a00202f00607a6007010a736950d306a460044d940306031026,
   0x20590aef81130ba0610076029bff00707005002b0f042008b05000e86207750e0000a0000660dd20000060633062069c0902000a00200c005160c8900025960380c046c0b9ee000070990610b3420526082070b06be69905d5018f000ad003b0132fd124603532b3,
   0xcf70b91380dc04900a08500f102029a8000207a9bd3aeef55383409e9b002ab008f06d9b0204e004c6bc001b75900005aad7b6069907955f21030a5d7f060903cd1001d2cf3c01b86401500030a554400100006f15454890e1c09380d106601605320d1018983672017837b0ec36b31f57cad44304205,
   0x3da0d45b400090f307080820045f0001440574349e090c3a0030635006060270503706038a09510102b04cd400033e5a2920260070d608bb290201c0900409b00665100240035f4180060e20b036621009520500249449fd03102036f042030db5700880fd64ba70d342320567e70231104908e4578247045604,
   0xe2000000c58000202003066f1ac304d073000e0c950400e00010e010a40f9e30c603010b070005d08fc0b3f79000a9400000060f29e0026b000026001709f0d77904f3200c5500963de02505106000040a7d2800c039c7d0005bf10f0020a03060412c148bb325454,
   0x4b2fdc0ae004080000050904cd600500f00000500805505c69260200099005a0f400030b033070000c37e70200401040806901070c0631004000403095d6590002ebe00048993009cf10035057000d050002002400ff6c0c3800688721040ab028f414257e2046460c53c,
   0x50a0005000d500000302600a3100daa100700030860d5cc030d00141900300006b6300f53b076040f6002c690d90400800c0207060300235400200b70070c846ae443b84b0410351200050066000055103c00603ce0a742f00169060020392406063110036f107680c01023bb90041,
   0x56f4f2d709000e40505e00bb3200f6357fc5003d0700710d0007b0bb047200240602f16a5080f2c0a242010100568902bbb0e7f305d04401d3505091204a5730000021a021703048205836dd20195d97e03046052b80d1a10607238036008cf09970ca062c005bf42041028546108250050a330a270505301,
   0x5e00b67f3000d0fa08154064d2a0e2004009a773300e1056f5570b107983002800e00000107ee001067f0b5c77e916000743435b83c05409b0f73083681aa10008500e1001040bd03886401f9308d0e5680a3414ea0b9b547164ec0018b0d100db033771d01e350601fb046dc17101f577b894458a015,
   0xbd096072000341808ba06e330010b100520a900800165080000f3a90c0d007002020033a03f27203302200045000500803800605b0b010640269000a00a6007c56d0f5c00e0207350080220341006a050086f03e00a00002f644a3030000800b200043e0409240312fac35174,
   0x7025006000000e05000000fb00018050001275df95903020036d070c600d0374070b00e0000100157ba3003a080f90fbf8f00c6ba23d03002508d001bd000e40427040085352050000313d337d9000c03619700003bb0baccfd0201a014560604c0701a36200dd10fb4,
   0xf60010030a300200d8f110504f60da000050083900670000420f310000c050093600a090000350a7d0230fe000050d0ead1008704e18610b10ac00a02c73930510fa4610000c0f010724b0934a00a060080000003d107b8a508a9990bf040035481010115700233103e80884,
   0x580020930000818f0a0d00f72a050d4d002040bd39035f008be2718830028000041e24094d10e2c004c67a0003c10af003aa14470608fc0523560f0e1a648e020e64604ff0002c013538640103200b20406ada75a4f007d4377b3009b7002e01c5065f9410302037073010453b157974b85b3b8a34585b0,
   0xbca66f70500003406e56f00050090530b80c550be0088dfac05200b0bbb3724079707a90060309552312010600680bbbece253008603108eb002920e157d30710100062141207809175203af0a304b00304702420001ac3d970d353b33b4975a0309090208250000af10235f10a5c102f35760a2073672255e,
   0x100a400c50d1802db007200c407ae020010d03090950340e000700c6c0b000913b90050f63c46000600504506a6900197000004e8c4aea45e0f006f40802f788c9fa0b00606033f900a00037ec0460900606030cf130ce60002d0c943040f805180872c7c07386128b5,
   0xe010c0800b5ad0bda000914010d1008200c300000d00000f21bd8ec00900f06000540300330b3ccc0206070100500110b0d20c4250c240510007a02004058425b0001c1d000e04c0018c06ecc0e0081051000010060cf96120f50ecea00da03482e225f0977800c25b2,
   0x12020000e5a800090a0100020005023a0600041003000f0c300b00e901020304623306053d90006a86d64390003b089000732510000030b2082000159004d02c200054d023a00f044e0066053c352046a09c5400050000a000039cf338b00bfa0204a703000602a438f5571354,
   0xc300aba003004b20206503fe02320077049f7434800d083a001000505cc92886c4734060b2b0b38000441000d0a0c30200536106b0ba89d00d084248d900005050d0013578d00230020b0d4e010700024d13100091f6b36568c0590788450ded412cc1649220fd3423c5b60ca23150c7d8697a2238b45604,
   0xc030062000006f0b4aa0b7a3260cf0354002603a50472ed86f58b8b68279109936400cb098409432025016a0d5b67f0d0e4ae9000a4c80510f10a001600a41aa626a001004e200040bc0c8614e1f500e30063203a2000046a5477309ad063064010705063201cb530bd2088ab0d1561978b9743658d4db05,
   0x52000094a05405ae96a90006e0007f5040b0050020acf007007540070076ee906006702b3100060b003104d9e800008004002a0a4a2d60b604031000a0c000603000200e9002000432ad7a0600594070500e8d30403515f20e0bd30509038a004eaf04e15025dbf84433,
   0xef00050f00c40d700a07000000fb009d0b300fc0030006d72003600e05600c00510c10b07bd80d0730000000c10435963cb0070510ba54c2035080d20a009074701dd06f97030c9890088c0380aee81019f30800010539126b433510260f443600068e6060b233,
   0xff0700d09000dba004503c9c7056002033000016065070c04030c01d051b010ac010420034ba30b035000207bc0200090b10600601007040c2880e0270000536a305000e3002ed3ff0973690030e0e60920a044800004002a8ea0dbe2a0808400d00b604e810380e8c,
   0xf0341004003031000005080508005510000e58c0031208a450b559bd0001407dd3060572003ee0b9c00376290b081990280030f603004d82d600a40540400e8318aca0cf40de910b6e810ad8bc01814d02cbc4ac4005906164c0766434675bdfc008721cef086ed02cc22ae971055947c5b671067,
   0x207b037b70c090a5e092bc508102320fb304940347f80900a009070600160250280a88002005200432044904038000f0c05e73cd600010720a06c8049a105080835c90808401a30912003100fa2250930039086d1399ad546020940408c720d353883a83053c5863a237703d4c0660c01a0be7369f243d0604,
   0x301822090039000f1000030790b0560b0c5670e0d8900040aa97001300000359036560305060ff6400600e00ddf00900008001c26f02265d1000280540500848870ecf0091e6c0e830171000d2ae3e0040098a220048d00830fc043e0f6055d6e180e020154a0032035b8]

def codes2 : List Nat :=
  [0x1000092820051070a96090e003060437a53e09074010803e410000a0023f004005706400a600f00216a4506063030ca60705e720400010045a10198a7a7b43a0800065072000702055f0410bc00a0051f23677f7045054306a000d0000949005001709d7e330863d752026f09081d917434003,
   0x20020b60000e23080c40100024a090000a0000e0f035c84d634001478d09002a0b603050ff660a90600e30b1c30090290000900c550319ad02000d67c809084540263562db400990083121b0793040a0e87690a420020802e0101504503c400d01010a5470712605c0c2d0ebd313e721,
   0x4f3019b1800a903e0c5b0809023900601d2d4770e9ccf508000800756025028034052e20d055900c70200c380080750cee240700e57473201c0ea040d00376122060004850d09379c52080503304052036301763a1c070a020635ef665ea43d34ada536c413c5863c32c03a7296a6d445202902008b478247f45604,
   0xb2503020364061aa2000c070802268000dddc08b8390031208e5010ed06be0004002a63ef5095550e14b02aa0e5003420ad710b8ef900d220ac0a0b05e0094ab9ac50539873590e96a207f2e5b04f40193100170c86706035ea61b10c0d30837006999021200091d56326c043c446e637444480a4a386602b2,
   0x3c0504dd050005cb5e00036a021010d5004000205206504705070a90000c0ea05a10b970500003f1000641df6080005010f067000e2a0840002069f0bd1440567510f556a0500110a10500e0f4b833250500920400c004042d60247430099010a0500a052030061016c229677026a5b22,
   0x90207b0000234691020085d6001640f000070f9b00b00010508610380067750500be000f06af20d6e104534067d8070d40102006d684450668f02009fd0f0e03b000c5e74000c086501670310007529fc040c000d7801e1dbd17c9e097ac04620c080a03306242079a03826251,
   0x400b10010d5c75ae90608020e000bbf1000000966022850400318850400d080de2f77400000078a0c010710433bc7500004085002bc968d32d3950b410639000514a6b00fb00e100d0000005246096000034503370b04a9d0b2a0e30508e00d939800203006706d835932ef3032e,
   0xf000a37000360f0a081004d27b0ba94c900d21c01c3a1db350408b80983002d0640042066fb797e6c001d0b0101b7510a4900b0c010862350045a60f0e1aaf07700f1d385010c34080938613f1080ca0d080801007b4321199867b906204506676550d5063a7eff31a6360169a5053b156134d31b4906891345494106,
   0x90830325b70de90a57b106bf00b5f2b465201df83f00900d0000f005c454302cb706040b05101025a0d00d20b0c301000a42603200e10720a062aed809007389203d001840e037260ca2b0e62c021037732006d42d367045104d922040d907a3341bba536d757586d232f07352c0620452023c7e50e457a43447dc274,
   0x50d0001ab0a20b08096100f744eda574757e3070100a50ef001de2404b0002100707502107b89000000000051000470000300004c02a300f0419f00202417b0609f0c0160ea1015009b003e0c509541700400e2a0b950dc7cce3490a09222b7b90602c12074010a2665712001354,
   0x707903ac02a60000003d045010d100450106000cc0203b0060630200e300940055109f902ad7bd005010b70800706000f70069e7882101006852000e000017563060803330010e40754c00185403c6dd04f90135e50e028070600c00007004a2019df95b0b005a67a82faf221552,
   0x4300170300903c100a501005a4a0f000920000895050a3540036d80115620014008c0b630050f064600090ce00d8f005100030031000005530a80f49f2a005046a60082020d07100123ec076b00e64250d3085214acc00af00133c33b0076022091fa33f19801607db537d02a03a71035,
   0x6400f70c907901300614610300bb0f5a3570505090eb030104b007009b4502300a2401052076920330ceb7c3113dd3402ad002b741057c740592001804d42e50970a417bc07060c065004820571366720dad2730b00d0800ea2a319c70888e3f4575cd30ca6302901e7052400b44e53fe2a2393210302d72991603d7374a,
   0x300491353054010760fa0864064f19082409359a09e37350d3a1de05840b8f1870042c0000fef57060100d5b6720e0c257eeb0020a2003d81003445ae1b460645aa70010061eef002408f0c865ed3500d0a99501000056432b54e7b95580146007c4655c501550e09632032041becd140613d71f5b8689449454106,
   0xd90d490810f077012200270f60d200500e000710516fa201000f3b000540890056e69806606000560906542300607a0204501080f00488e0b1e10a00408ba009a306000002e200a41600880820d176160e60920300d04b0d1002fe3b06000e0220190d0a360f3308c4d02553233234,
   0xcae08c0000ba04d20300000700000d49070d08109f0d001a000b06b030707a40400b0034e90002160020a0b0fb090170000e073ad000d05062010bd00ed0090c28858350142e007d3a100c95406033558c298a03364605304b1c80079101a0851000e2303a503b7c4a196120822,
   0xf004502b7e7c00600143b1052706001c404007740003060630280000f3400606c0770070f60c046800394d30809000500800803d0005010a08500300a0020040801050968e0103110a56a00a000488054001b04350753f04073310024be055310004030a340f600302e0829a313b366a32b4,
   0x1f000361900400600300110e4d2169410009009202d0dde8b08800871810a02400900e2cf3097a4c700b6bddb5cd0300d07bc74058680a385af24960a5aa88005801fdfc50b887401086401f45b0b6009203205ec031591a54e03965da44900651410c320651ee030110360169a7544692034101f5b958941354491f6,
   0x6f70250d00218006620002b350c24ff000a241500073010200b07f01002b8902500d9133a505e4100da241330c0056e1004320400e531036031a581d3486230b30455c60c603207a02620007071980501e2030803fd0bb00a4399933041026e3f9720709e8650901596120a440603083cc2231422f27750f729a603102255d1,
   0x808860201f80e40180e000024781e0308900006bb30630e090f06067005a0fd07000c66050f510c346f060050801d90a702f0700f200e002332400200706c2000341070ecd30081ab5033654b02b30976307b0366a0800309109c1093066030002602044c0a14031105257004100bbd435b8,
   0x4b00c0afc06680e0570070504cd7935020090000330e2000c0033070063094005f0f2c46280e0034e500002f7b370c0a001032204b041026000b01100c04084505e630050637600460069930034500a010c800324d00d00770504cf4000176720ee300b0022462607bab7776bb05d2,
   0x5079020000000010b0ad300b2a60d3a04710100034e2009901000e05270c800e0b086f103044434006500015ce0057075000c19806054c2000203050083f60414003600063f060004308362003970000a630306082b9accd00b30a3709c1000e46bf10290446590d856277ecffd494,
   0x90b0325b13000aef20110620b0902320d001c1f74f0fc903100c004ca000270807060330036590060e0303a26005a2308800500601032632607ec02ac0404e30eb132354a0f087c20072300a717033686054020500220d070910d495b864c575c710888364ec517757164925cfd7c0620457c34029062e4147a227f97e4,
   0x5730009135c0088df0b90099d27b00035d003e40b463390e50408a099d00d40042000303010644100d5b67f010c7510af00d731397b5903c10349ae310f3e1a3783500d0483ac720040c00538640109a88301635401ad8040004513017164e90c09006af1c380320d10f12110320565446b02b15732031785be8d43041105,
   0xb0000b32d5630ae0409b10080092c0550c300200000ccf00700e50a101073c800ac5f80006f4000b01050d7e0b300e068f9c280ee0033523cc334100605fc00a300d5960ac0070af046f0f07d1e040687057c090b31081507f39260da4420318b100702e47300b8501047c0e,
   0x4081080c70e09103be4b0305d1a01e000700ff06004784a7105053610340fa400a08d505400f60af00501050be0000a45000a0851030e20330702447000b100758f5703b5cc240c009d1283840106703097e3864400869008a700019020010802b35c72400001970d490900100ea,
   0xb0008d240710b08d06400270699cf00d0710e04c0c6f570100092000005050082046a0080122020343c0e0b30600d00001078001004624006186970c4060ba1020c4594f0b924c0b00785100091000c670eba70a000500c430f23c203005f93cda3100307148e2350500260337005384,
   0xf05b40940674aa003b509d40430000900c0660962dc35498e50b55940030a160052720aa8030021d59005d50b7f6341009500710b70fd0164946d802400e0550909e10ef0022789ade9799078106460bc0193a402ca1c4430008010164a7372b679dbac6fc0f21601d3002e106d40446e9d05d7354547c02d,
   0xdb68025b400090f30b580400a6239c0360149a5713300cc903400004004410702f003022602022095400290102e03a210a082d7a600340dd81083fb60c0b0949005050753fa00435401ad09b020b020e0b537c00401330a7024f42b92200c5e20104cbac031f5716f325703782bbbd857a236010356259457a438b457594,
   0x900900fb0004d7600c0b600038060b501f1d03090002004d907d10880006087c7247490041033007005d600100dc300b04400010da01ca0d23440a244470ff900084105dd32a0dde1b415570bf06900854637e880ea4100f0b2f007c407d0f07d0102890010a218f02cf04433f290]

def codes3 : List Nat :=
  [0x600800463548f00608000300d07a5f1300e100930204550700090235c0d20207b020d74aaf4f004060008c508a10010073c06065e00ae736303490d8200a07657040600e6b55c3070c00005f4b000b0501494070f0202e4466200640c036030784206f240433d912a02d4381f10e63131a2225803,
   0x8037c0a806a7f5d180fe00f70f0230ae00053a03009860d12269905c1652006e800017e900401006006060d600e202bc1d000e20050148806c800555a0e02c60406205041030468660009fc033b315ba800096641d63006a4a601a740f067840b073303059300a402b80580e03022d00203108,
   0x7ec127b160a2037e4b301fe00585b23405070d28977cecc903a00270a0764754160270803409c2040953300d0e80631c0505b0008c7760ba62535957b60c02a26049a4c40020350a40035782310000c70008c02b52036b0632960643063106743657007c033a1200ac0529016dc7fa3522361067e5403700e28a57824b502a274,
   0x70c4100928083a300a4400080100c1000a00870334476c31c58660bc5940546ba0708008280a80a2185d100560cc73509b0422dad50e8efd9060d64408e8829a596050d0f4843004f97d3e979745082eadc4001e0662cb5030ae0f01334110a404d75909063450f3ca50034641703c77c4442e9b8804405317c02b2,
   0x200dd0452b0c0084bd86b0360060d200302040009006c00e02030a037000266800a0468068050e0308006552a0000920c10e8b04003094067ef000050401e57cea05093018200f05681068236c560d067759f04d70c8c700adc452f4005380e110900f00910ab2268c72bd4650555d2,
   0xc200040270039600febee0080b21a06070900011ddf0000120c4fd6003004007008000060726af7085010e690d08ae00e2b71d6651094f02f301093100020de058aa5100575ee56000db3c07070400e215f06013400022a59d227080060e205277a1096b1044aa47020360e0460c135b26,
   0x30900003f2070800001001002440a0506c00000c20c700140d9018091c008ed120784050009096a900310c0e0780c00c030f084037efc596fa07e7012004404b006b105cec21050130201005b803490059106403b865784a94306b39042020860504306084bb905970008d3807942002e,
   0x1100860948060089ffa0d00f50004985e0ce3750463c0e04153b44b1079740208008dd89c7500501b120041b674c00cee91d000a140b8588f6ab32a38077470a737009d04b194200f84348f0c86e55b99203077063410a3459005a5b54719095ac09002e6541c50633e9410f13406017891b0dd503174456d6894135445470,
   0xd4400225371900a9070cab5030d5b23d0b6018057430039a2c01300003a9320574d4521061073d6510d80e200724030b30100a0807aace340308e0640750603d002000030158c200035d0f02300c51505d4507495203a076d13904705106b3657009e46410341340371005071631b32f0d4236610d8540502e43de4552a258f5255274,
   0x709dc00000bd2c08b005b00bb00059111050b034cd9000da07f079d10e05600003040020a0d7cc5054380100330000050c70043000b73731106c0865900404fc1a6054d700800083740020036d0203046eefd96c48bf06c02a3709c20eb03554342dc004a402308b3aaa2a2148b4b04,
   0xd0570a30b7cfee053a0100502ed40e241010c0f5031095044008709a000300910805dc0b0602b3a8030200050600ca700100030c0750d0066900b00a0070566026e703300e5010653300a9c0628030aaa804d00be78ac28ea1bc360d0173ac4e0fc04d02c2c930a29790b64c839,
   0xf000a97102000901000d0da0eb7000e20400600d0157c600266166790573004008c0b090504002460f050019500d9460e55380000bc686860023300ab020d6595f250460d210cdb2a369d00235005176f00a32660440855800440aac0a0333665010003254e04dac005c2466205af0e477da428,
   0x502570ac600e034040156b23d50b3200bdc07100441a042402305a61000ca08b740b74b462401058916641045e4b030c4480a0c5a00a1720c0b30be0314b820a0092014a571004310c040862025f843020d10070570b0e155032600e824336ce00353e70cc0105ee2036ba9a61058020410733c5928220210f357393012c34336105941,
   0xf000913806b08df05000b7d29720f085e09e3100cde83d03b8928f98b0711df808d171100100204b40001574c00c75f1a100c0a1d0010790b5ae38083e14673600080f1dfc50b4020a183868b1f4100d0a95137da7c07010a97730506000640a6541c50632f9410120b6360174445b012710132031744561c64494135d41f15,
   0x7006020b60a0b89daae600de307d0b0200d5c6f3000a0301f00918306e003709006050490350207807c0504000460072b017000b0089ae88f00a600f414d0065940eb01013f4fc092060401625050086c3003055070333003ce3406f8c3e803551083059028030da6c1330ac542234,
   0x7068084007100bc008b000001fe090b5030d0706f36d0507000d044000d000c597b080b07800e01b201c0340e0f900a018000b0326000406e07c05900004500040b0810536ff48c06da2000b4b270654c000743ab070cc2d690933a364319885c9e37a014a5018236971a1fa884,
   0x2d0108dd01040040e405050600200ec061b300200c6507060a030500083c0900e74209f100ce03d10066b7b05108600000740a60010a108786300010630e30a08e46f509304000705b60773000b30210e6035c6b1000020273e052375e60000102043a84910553f1950484036602013a25558322,
   0x30430094bc53000ffa0a0e4f6030d041000e5080c03560db8b9599a030e000e7182003a10a4400047674c001b771841eb00801c0108623d010283c210d041aab40e004b1724b600b1500a9386401f500d0a9637dac500050814a7839f9e61600655f1b15062301846a186128363204174491c8512bd9b31785b9520131341449205,
   0x56c7022b706007b77b0c66d2004b35c065a39000056a03d0d10445717f08910b10ab890240107f76905e60930a28d588ec403400903ae74b302c0448b1106e30292055557d30260108b406d430c95357af0600543080201f0d80e46a309710053ec0759e05702a752bd6f150bfa030896e2372010230c330466035d75d1,
   0x56400a071f8050d450f402a0010004a0c00c0d0c00e0db9608a9d9050ae13000063443024050310287f690a600e6450d310090c0047ef5030d0a53c002207166064009d41060080050893006880917c0e001402d300070af01003d7c63095900840b4a8908b443a243290d2c2e10b3a43540,
   0xf0507a30a500a000d041045010e001090600f009aa1070eb5201c0000794005c3001082a94b3003b94d44800e90c10008009830d0f3707596500c024a0030e766c00197637506f0b04544348403a80e000b0038d070000d224006963090f520008c700510c8c14402e74a5178a39d7,
   0x200060003020002085060f300c008059210b0053102b504001000e0b03b0903006000305b420000000100009b00e0d908ff4ec6cba7380c0895e500ad010097805010044e88e043947004d546706459c009c0a033829187000b1c5912c2e78a4525a2802027a650101052b93a347602a1354,
   0xec325a11e202037ef40f6bc50905940f30da57470bcc9035050ae360004160250c67340f6b28095200d04700930005f08800106b010b233b05f9049009a60072016354b8c0987570902b4032083098e0b53d0d86d1700303104d923e80107467b23840a8404177571244ba50074161042605202340290d30782434b4457774,
   0x5740e0913f858c0495afa09004d2105e8bc120003e40f63dee0463b4440f9b002400da0fe0309204f0e1015b560706c10b0020a46135748358103c4044200c076364673b3000013be200075348b041b864a5103f20d0406503a765003010547ebea99590a0b0c501550955a995042088ac1075b136e1b45b868d458a105,
   0xb0f20e054009a30000f05800370200b04b1629f600237290100110014ec841000c2e905060a0e6007000900a2607f00180030152b4d4a0ab3872008a0775002f56a800e0e107ae4ec6501804f0890ca1044020725d670b022aa3500b7703001e00302031269454707080000c2f349080b3,
   0xa008bd0408006500005d3051ca0000006201ee00020da0134f100b00a400190abf00ef696a7800e61050630d35054b0f080180f101b8050010a00d056a402c850340e20e7c7c089733e0c10120400aa48330040bf260e750a6a9febf600b209a32b104301c08004e5cb3460386226,
   0xe75047029d07000b062b1059012667e1e00d0998005025c64003008d9070040b0d0013d000580f329035060001e005100004db290100010b08259535fb9a942007f2c406030e0640096d065380059207020004a0681380004003077002fe5088002a020003c381f9e3077e90fb2255535322,
   0x220350035c867b3a7007304508fa8000803db6a68583cfc4208631500559a90200a300d30830780939590f556080160b00330c93240044ec310328658a4022048106e05800e0b121070f372f40de9791008a655d4447c0a10468cb120009058502760377c30b8a006f0753cadaa056565f77c22442e637448807b64740ad,
   0x5c60025b4000360465202a5650350905942d020149074f00ccc3100c06703764201054e42cb340f63e40951050904e8063c42005f0b0503d6c00c0303201c0ecd70000c1efe00850d0a2745e3a0f3205061033e32006d1390430423106b9236590bc6643b40a333453b0c5536f32002057062045403402c43de455c223f497594,
   0x70819c0022005030042d10000ba01c830e90fb5b6b67b99ff4000cc6008140a01005000080c83c60a0f065a02100bdde150558000ec78e10450a23b0780f4045b300035059430a0d40600015834a01d303f0060d100380d73200601081306d74000200c10a5a1f43180514403cd02370302ea]

def codes4 : List Nat :=
  [0x63070ed67a0510890f05003001200a37a311900e00bcc05315f420000965e934ff6000120e00400003e020630f21022d520000d000860bfa60350454703134000e0656b370004c320557000b0020609443004cd50302185408eb72a40b89f4a943f3803730070a7405fa3da9c4118701ca0604431006,
   0x6970000600090290007382b90028060529050a07d430fb011042084d67005a008b0ac3a758369c503b076041e01500e8f320200105534000d2047010420026530029009666005041070ea0b07c076e2eb0144000f55e8d62038e3930957382d200130b039004200f916a1003560790fe0083101123ba,
   0x207a013232ba009904b202f425038600520605201d0b7800c9031009306a07a201052502805029c38820955100d0d003c0605f0a3d50c000052003308042a804d650809035082f048435521a00b8293c5b03a4f002036d672454413210d093dd43623eff29043a155bba8305125506a0fa733423665b60540501075d9457a438b4525594,
   0x4a26101d7a50866fab3404e05044f50fd02bb0c040820a035498643070eae451b7eb04824d02a107350c9551779a198d6028503500426002c00e0d000602d500005f080eb36aca0622208810e541060a810552087c019d77001b446c636098701ba6ad6770b643f5d03006a9a01764a70677c446e9fde47203867b32b2,
   0xf20db0bd0700001032002701e601100dc0c00020340630a00003c319e0022005009910e10362d64302ea12e0000295a60500900073b0b0803400786880a9000a0e4080d08805842e600640835979900b8d050041330c647494000bc602f601b9810b201c20000354e823060c362a53134a4c4074,
   0xf74ae80c33000900100d504cf0550900e0253e4c00006010fa000c96e5012000c000f06af66a86861060552a1d9eaa040c060a0268cd00f30284e37d0b9708453a811600c52c7049050d1dc07f100fae8f0703e900070132401f07cf2e0943a772451800205a221000b0501606382446,
   0x6014020e05400e9640a000c706c374b7020e0806000482d0a14c1c48753001700517ee20734160003036ff7005004010027e0a0e1090220d8d66034686807006308006040250a04b10500f83c042000e2730d00b650d0e8b40a9706b3f47404c0b04705b97260f006a2a7062bb20d34400d1,
   0x57048aba38020060ffa0eb8ad27b01541a93560090214600de900e8b35f9d008008d94179408b10d8e00ac798e0c7521b2b001007390888834810e228f6c747e1466138201000031d38c09b4d2490b8613f10500d0a951503709005691645471643b98009066d6469d5015320e0f350601fac10cc72b3174457c154d131354e015,
   0xbb03232b400090400065035090239006014405747cb066903b0002fdc422c5105aca03d2280385140952006038ee031b10a0a5050650a480b90595747501f62486460401050cd45f0400357a21a607279c23a0033644b031020706724d1330a6c453d4d63b810003005340a5a0150716f80a04c066057a23c7303d3057a2234f92404,
   0x30080000001a800f47080f001bba0505ed38005408064a909420d0709050003007084021052384504004603a0740005370c30500b71060510247530bd005009000022505c50b4020061035ca89d07635309df433046630750010053500cb2b0340b1c8729860047f711003eb8104b56290350875051354,
   0xfdb10a7f900000eb04b5315097d10805a0240e16e033020b0000845110003009650265b001330880b30f390ddba86c7009705902e720308005340004000671020050086540036200050a64705100014100cc050d009a00028d70a5e5c69300070791743e3004054209027421831410eb1574ac26c,
   0x70a000103053009010000050b5c1120830500f15040000030f20755e610015cc0600f0374500448860f402b53050012210801c166b005e90e0fa01ce045235850ad400277ca05d50158502a0d469306c06b3b014310a00070d80834200cf0f00a0d5233016806094894373c317012605800000b9833b91,
   0xb60094a8460079019005610d320473200699540050020842380c63589040082084c29a70b372401076916a5e140f030a2443065100568650b46075e790800314402042c230b2055555f120710903c017030ca732206522080a354c6b0fb0280059a46660994d1ab33f105c790b007208602055b5391f4e328ae2a202e24b03930120730255e,
   0x18010ab631358090f18f0f306b954d29b0441ac5f000739b463ed3bfae44b9e98500d1000ee8630097ec6001b15745601093752e800004a59000302045ae39307951a6488005503b131904002b4cc0086401f3f5c30f5307da3461009301a971ae99030320c765501b1b05fdb5972b0017444610912cc34d4f5617517013134eb0,
   0x79d0d0c00c4508200904b63cf00a0e0002055c650920c00306a00fc0e00f06007000012d5400072000781300905b84000010ef842c35f16001d1000e34cb3a09506de10f0a4147e008001310399770d50db6c0554003337092317430011025504038aa0dc95702ab6c7e29d3170e8174,
   0x7070f400c0bb8b80890005fdc3500042d0e020d04e63090c000172140062000003dd2005d400af050152a07a922032000105d0010140c7030b75e05c05d0850708060045970000c22685720e7808610737d003007839954e400b36a0c0cc560100f09510667297041d13160f0537b1366f384,
   0x20098c8dd08400da7665010304f6070f042f7c00000162b00000f3c01fd2005009a01500d0f40a3302006b10800200a04c80390250002a0018e50080e0509a7ce91ff50c9101500a54c009e06227cc105008158475966d0f0a402031b2030001ee40737810995490ab30c927031a86219302,
   0x5400aba380d10360c304ba4009d2729024094100003343aa463eb2e090408097006400cc0106679467f02462005566b5601066fda0003a46180058bc107924460147b7a5a644240b0801b3e38600400da93864a55b4e20be850710a75e304869115498a3bd00809066401c5062120d101e38e04754467993bc13501b457c152041330506,
   0x100e0205e0090407302030302e2006305a5000920863305b253588d700255c184f03b8ec408007644015e00297a24444700056e50b901255e601302c04cb1106ec8989591417e20d0004691412030c70b6d207680580bb3f460142400ea22b16070d353e9541020d30702a7412405706e74f46f3053f934375c2103057330a2c735bed1,
   0xb0db508056c300902c0c0929ba0d120400b0893208c00e0585f207306bb0c809f0070e3037b50b0a400609c0509067f8050d0af20007d8002358302ab0f0c0050aa248205a02ff94b00383f0107000821d8440e73b3504022b37e010d6dd70c02209104cf130f5c222e0f2670e8394434023,
   0x820d700750006ea0008262b5904c3aa9c8c5070000e4550300005c6d0030c0b0037d5f902802000b7e76b560090d970000103bc60942732200042b0001000200544630a05b3250b200005e00218c0e000103901859257c039d00600699200725233aa06b0d700d44228600259524014434ac767,
   0xc07403a000020b3d50683672805a3bf2f0d9014453035000e100b089b000a2750c80040d199486080b8770e0000256060c30200e057030005064e0650026e2857006d024a00097806000a2a4dc014910000910034e4110208200c24d00100487ccab90013a38b8804781a5a07570074071300174,
   0x47e025a1200203604f00e050810520403601492858217800c903d0006350047541000cb3f452e10320e7070104700631f200560271000e8dc02859233050160681f0500c073958e0b04840fea99c2320e75944b012b52093017694610620591020365680663507e810ba830190864b55703a52228066057c3c940562e41b8243874975d,
   0x1f000369e00e418f05000837d250f94010b092021c0d3bda0953f46580974002606045601715030097a316c001b6106010183788323000005744200f09ec205bb43fa7310008501ae43d01040d0a938614e1f9954830aa9635020fce3b72b53177747f41480f0f914691b1b024e18aa1e3893601b4361a01dd342b317857308944d55015,
   0xa8d000b30540080260000000ef4b20030890f00057c00020059091d0f390890718f0820960c3a07026a00e075e4add3100080600810f2003ca6800007530200ba60e521c0a32b0000090004a0e51103b103e44e574a9403203ff07a1d330365460a73ae8301046426246c734e1df2594040833,
   0xf1c008c075ee0efc0080000150d000b003786006f9cba4046958680fb00069802a00760d08a258008c10c26d7460097044c0f3001d050050d2d0b000a002f235070e57568b8202cb9d56f07039700e0e1036c136c309f6290099f3900c2010b06020c014d0306841256359567501353a6,
   0x4d067104892551041070c905d072304f9c70440500b4040c0c650800003c3400ca5c07d063dd2008802000d52a1006720007a055010017d0c00be039867006100d030eb8900482024c160fcc465460609e0a403be10000cd6000f46505bb43900a00c16905c0090723e770889d46415058c,
   0xe20bc56100b705000326fa60c0580c06a8beba0c91000ced06b52e3750a90aa1078093955f4f55d86060910079c80adb430f60b10424d86062a05ba59afa9eb401ba082250b10e979bdf83020089a1c197c220617486ca90d7013341b02207708d3504d230201c54d00641a066ec2246e9b4441077b15317db5b2,
   0x2008032b4000360ae916080d0a623db0601490bf0060031003009e04c46b5250288734052e3a80e70e3239802e0340040c301000e8d60005b75f1804c24609464900a35635c3ee013234f2009745575cb0868e01020d0724d132d367091f20941e80420c16b559d334560512c57164b3257f320476a67e702fa03de457a43409c274,
   0x40e05d800e4090fe000230103da070008960200449e0d400090890f002202e0649b69cc505010c00a3600e00f0010abf053009c8c800ad064df409b62500174105010a07a0459ea0a001460d05f5e87105567c0a2010009f1306214671300027710c6a553274877180590fab934035c125973]

def codes5 : List Nat :=
  [0x630060b8f0259010896f9040b07028a3708100750d0a0e54107ff108e0200a8a2e3c05120810700231803036a4308090b0000c4061c0908400d2890a20464b38063100760bb300000d57102af7d000270ea09341e0010144603bbea333300003259a050900c85507f369a1073e06778d34d56083fe26,
   0x6508010c1fc001d90f700043300f3b0e0a0033b3e80f00a000ad5130d1b8046d017804d412036c50e07a05046600ea819080005340000030506200a6072860740965e027d41059bb84dbc201f13e08331109110700302b888010847a002c34696007c24501b0072c0097046310702459fff0e90433303,
   0x44bb0325b1100209031b2011f62065090540db201da57477001ccc3a0090a0400c42321068f3d4260d4403652004897d070c6005a50d76866e8f930405330501c02cc9495000a63268806e01850a0074205a7e9c83b02e37c0069413fdc0102033357009306507170a8d553c582431ba76c737c0676854031501081007a2234b445c274,
   0x30520d94066900103f10106264b100200b0504104060476a24449c0047559b982020775305210102821072003135555a50452046025009078a3a8f1000f6083740d62e010500510d0977b408450533222f890e9799078885560b35401444e021106506c9a08c074203725a290590f7050021cad60c241500457c4a503788003441547ae5652,
   0x4a0106a44d30374000e053fb0009cdea020b004009065070a006a81000a200e0037a5b0d280e0032500009000700d09034c0100804002144440ee08a1840210e9a801f8066d20c0493a5870979500b9385050084e3009955b1307331020b42052558500310bd07a091b0c833034c22ac4709535822,
   0xf7cd402e350660006a020094d9365d1a060000e20f300000b30b4f1470000b5a0320032400d604098af70268c797d906780500700003008d0be02103007b20cd2050f32a09257047487180b985323b07b00007640b10604c01208050210f830300250910201246b388623046a443370609003b863262851,
   0xd5800092305450a3b600b800100dfd4a040b00500660237d0d10110051d50c0070e908f1005c0096100630dc08d0404469506400624092840c57f36350474109a0040510a0000b2b0b70508080e80770a310c06103ae33e14950e2050b3a545aba0b8704605c162b07020590409d25303794400833,
   0x900a90600c058f0a08a064a321610014503560074a3401a463dee0583cfe2798e0428009a0171626d85509e2470014cd4b0a037500b00da4178bd10400da3c24cb7a41a7362e0e20647e6000831f50641b86110039b0d0e56350a751800b91195471643b909954290db501c50650d6a9631a9601744451508b1b134971f57b0913458541015,
   0x480027bfa093604b30e001503065f0001d2d7317710fccc3a00903ac9054160210e030226038244036570a481030b10024070ad7200e70b0810356574760804c2460405010a463b5fe00532021800303275208d520507032036407249413d030af2095a0444c06133a657037ec512575864e25d93d4295027a45403c957302e97a434045cd,
   0x3f9021000830bb730208f3804bf3cf00d0477530009000400b2c50f080b000a7013030d264909090774000757001653fb604002001e8bac25590073f490090000441ac7001388ec0600a838a01493bc30a72730e65913800480604040273004309c770100a47f8c07e5400800432131220f8552594,
   0x2d367903a7b000d005500f96e4cd7ce8003006004a7507010003c21e30e03098b055a0c3f38602b5d032937005309f80e005ccd3de09205027a00681004f4a83700953a65de7500206000054890aabf50eda2a366d65003300f00803cba03909b9916020170c000cf202e7720204e3852,
   0xa00505590f7e65020e11d00023030a60537000d09002b060d7229204c02128905166cc00080030204504002460f06005090b00640531a8000fb0c5300ad0800b26920c0034664304e1bd20064302903e840da00fab33328053f0cfe7916606046c24335010fc281300948aa8020c54200cb401737643e253,
   0xbd06070d006a634090120204692403096ffff084420040a010f0050380b74047be162406022d7645040402309a24444069075800d7002c25c2c0ba31f813a3666230291105a530250210008202152023dc6b5b63a20e93070b0e146012bc0ea73630372b038473f0420d9970903108570a0f45104c235965452372f97241037399a2701027595,
   0xcc060d700090ff74e95be4a327b06200f000a9b463c0e0abb929e203002400485e072c0149004e005b42bb010c75b310e00ab3187bd88340503431420583f3e1aaa0b080fe384002c3d2480c8613f103140cd05e950ace8e95722954716747300956e44065105c50153a7946a96121404d417846a0194c136b31b4109589134418a60,
   0x2c06a6060c0a041d06e0590f9a2c030900000c0c654030e02030a4e30fc0504059000a280e0035d8bf04e50104000450107d01700030e22586da5057049321010e405d5109b940af500a5b0059509d4937330d70ec7b3420f0e03b073c390008a000f794c403102c7f092340121b2722c53822,
   0xca700a081c0b800020e0000420a00b31440e0100bc40a000000724070b0f00005105002c4088060a0727c520b9102081f4e30030000f0305809000000771830002455467c00902885562046d505d31ca30430c9003361458952030733a60661eb1c240024049b0888305ce3014335a4b05a1641ffb22,
   0x204750c142b023000f40400504f27cc140d76ca400020ac68000e6021010009140d900001da02305ef039c10db641d600a3000010a10a939100b002642856000280000a9b760927008d0904335f0b59905674cd0e6039ef3bd0047039480b4e05265003e600cc3041937910789bf03f92598534,
   0x157b830bdfa004200f460eb30d230023519a35510090f0dd1d86046e44b88798989980081cd186266783097ef0a455c74b01018378dee00aa41f90e300ec204c7be1aa65a0080474e39050b1783804938613fd34f10e900807090056721145544a43be199a823000501c6055f1d0f320360178a10919415613204785b866049454106,
   0xc1020470600890b0306b60f6003965495400302020863303058885be706e0cb8247bbc401052f1336452021771035f54a241390540c5501007b04e703059031801d36e30292014a57d17e1000309141203042053543a3372080d54ce0963d025000aa5d97b20834733b49720100709026b82c903230020025332ae2822030f32a3729ac0a737d1,
   0xb40041c01800401d90fb00302b92075380e0b068d030f81ff400fa0670014406f100a094b5004410e07330420d6e01300bcf03b0f083d940308c59f95b07ab000c007674c470683000999300670991da00fbd35808643347330b3002307090c0506025225aa06cb2f4343580590357f03bb7643ae,
   0x4c30bc0ad0e6400eab0e2d96e4c8095020f300900302c158005a0f380008b10102b01090f3628030407350000c230360d00006040306a002504e3a03b500308200e535651c3c0b96606740009b20e54c0a2c7607a9091e00000331d99039f300f030083409b06d206210cbf6746316f64e12357,
   0x58e7f43a0200661ab73020b035030fda00d00c4b00324070000b60d00710680057300301b60e9b1347a00348b0075200203700000000d027d4e0aa0703d59400f0417f20054f02308804301023907b009b04cc375451d7baf0004d99505c0c75207060e7f810f34000f5331091312a4387f325184,
   0x94bb01225b400032044b40020b18c3065fd020149043477100c9031a200096f005510210ef376660386250b5480d04ee0319207e5a299b05040000586b034d9049209490080201153203ef08f570012b2052050044b012102050024d13709045106b36907000682aa283a8403112207164b550737644d5bd4457c70e48623057824344b4575274,
   0xd003ea80090476fc3a08500d299024f60009e373960123b7683100b4a8326369a01836c00960110c7b0727eb300106bddb027510e20007a104b53d83c00255f29703fa7387060206e0100e2c01f0838614e10992040e59637da34680023691130e74740b206e44024ab41c3206320d1018632034201f371093b1c504b45b8154491349d1105,
   0xdd000e05400ed20025400004063b65f904090000051d500011005ec8f0c1100d074000009061009050600d503b200400022060408104805fbe44775c0055a64022b3030c077584485d8847a10500700134a04f2f531418b681765f2849f6302b59606b40400558608f331750000f0493620d3471c1584a,
   0xe00000001a0206910400098090060d0003009300010012100a035504faf77d74010b60ad0ab0c58008c792075070ed076c0230c2c16e2901006fb00fd0560e70281956af52ae748718050d59840769372a90a7785c00830aa787870a01d74d84026620943209b43880012068aa8a1a05c002c73,
   0xc00445d0d0c006001412b602702040d40dd800b00001650e50040102d0704400108086b698062d580e05000be80b39a900d0cab09d00ec87868602c5e04270e07c30330b000420010a4135683609900c4339105008f36082004b06223a602a546bc18f8fe1b02f103a51002609002380902a92234,
   0xf6c302036406173ad004a0904f4a402d40210008ac03660a55498ed30145950eb7a00c23d8aada3509318a90b45d8c748b397280360303273a3300788b302044f220a306e05004a9eb18aca0822747590e91020eaea200840192002701c470a5080a76419110d67601b706540998252166e60986592ea2ec22aa49760be20a00d,
   0x47a0bb200893ba3f01067000023f6090180c4793209c903190010444004452541602c003a642510d65065103028c224ee03a9040f0a70e106d70035e02031804c246090080102ea0f048c71a580500a2580394433053295205002494139fb0231042b956da20e4a360403645a011e5716d237d2aa344806d857c450c7b253a57a227474925594,
   0x54008009f09b76450f6000a600174227606010b1050ee0060cc9400865890c61000a0064b102a0b5fe5242047806780e6504d0c70980031bb0e0c580a2600000696640025046a2398e66f0018964710668209180d00264e35403027020040d70087c6230331fc029300804080977e0ff030752a33d53]

def codes6 : List Nat :=
  [0x51207006000595a405960d620003c00aa5300003d090014459640008e0200df6a8706200225700c90923505000070840c750e6120f004e20432641086217263ec0af0800b10ff9627429c0d604e6000d094445c1041bc0231101200bb3084202500034d01000b058541072010733d451766a6b38300d9134b300,
   0xf5eb800025c000109004fd35100c0007006e8180a8200069a0440679050a04008266db90050e0731024f06005090dc0b05207ee0c80231c580aa6000b0b674815b03534f0b65730b00f20a6b3173014606705d72c35130c857ae0370ad881f16396d70dba2d000781953015c4844ff26205a05852554a,
   0x87ec37b70c0360451cb1a59e40010590044ed407c06ccc0c00884093d81c602d9cb3f460382809520043603010d3c3102058020207c70dd90833530390062ca040200472078fd00135401286061274702080320608d3209470658160a304242d6b635b3b4c32ee4041403a538050521631b37a0a3425056d857a236040b230142022340457774,
   0x6c70d94064000044c00384b46800026010741040b66276c399e8600eb40060807e609a10780a2185550f47010910863140062d602739070fd8e404d6220a1088ba59608627e8318a84a8022b48ba3e541090010a11044f9a144e3a8110610ac91905359761641a1025c3460190054d299f27b95a0864a10650c446a497450072047a36ab2,
   0x50108dd090f0f98c05903c60c030b2fb000c0c6509400cdf36849e02f0c48041d00035806e903de0a04129cb02002040580590b00bec08200025c4400476e536a149460940041a000053d00950a507095500445d7bb2000f731210a142f3b31018a30ac080ca0e092e803c683d120c55355322,
   0x3a0090305400802495be30dd6c2101e00000300fe00000a331c462712e200c05073000b1d000600a0ff50104300d79ee4026a00c0600ba003f30805a43ba56800a323051101d20e4020010d33bb4c72d3d0fa520f020443f20afa30340690200826530277a10f6515648103075aa603820b3b1c13e451,
   0x5774a3e05405ae9c07f0005065750570080ee0707acc8a0ca0cb085000ee2f771300f000010000004c02b4048030d601d092640a4a4b939b876a27200c5a603008401505b51020c7c031ada0d49d0e0734518704070e574a9d0b3f96f30d075c58a01870800aa308a621050379f492332e,
   0xcc0abdd0c0849c307882ea04d2727404f20d00e3a5049d1d536058b44be918799102800f049626dd6710eb1700b6bb010ce1d9200ed46c448385103c10b78021030e1aabe4000484d8009b103804c8613a5d336b0b716d0343dd4f4a0654326554777bd00450ad100d50650d1012011090174431679912b1b150471341081544d135d5f15,
   0xa015538703f99096301065021b0305405070d07477c43c66cc3a0090a0d9b1105210610710b4c310b05e07360b00638000a50b06ee803890e5b732c40662a68d940b80557163f05e08753221267da27453275d003686054020947024ecf490402092a004350643105362b64b0141775860a7d052250567a457a23c522908869528243874975274,
   0x70900190005abf60158b009320011a200004ec83ed57ec04400f08bb010dcb0cc067084024008900010890000d436940945074aa086058cd00af30500639000ac357e0354b0000e8a827d0def056080059420604200100832694ce31f0c20f49f13645d48a300570505b571a3333823137300184,
   0xf0bb10a27009040d00510081504cd40202003cff0f9930be0008a4000009662221055dc209ff043300e6600f84e9070600010525f0f0c422002d9e000303700e53565102109b638090900353300a9c0626000974e7246056d00e4cab3ac900cee0049100a3ecc42828424605107410b4a3921287,
   0xb7005d5e4090fe0002b50031a0e76030451000654996e3a1042084a36d9014faf60825a50e965045060060bad600503051d90eaa100ab0fb0c4e0523558080b02040620504204100156d308006c0be011ca2d0055e876301047340000993b5813339e0310509f0484273df6e18030b89c00b5c35e5,
   0xbc8253042052a5559da818001146be0721030c6010000013e3b40230510d0007f07b0bbe16240a69d110d74090054a28306ab05a00bbdd2c7ea926a0a2b4a36e5d263201e41760adb08bb62157ab748610893507da30f0020147042400e464b1c63396203233473c072076d5706d41290160f2ec3910a853f10372027720037b46c0642095,
   0x100012b373500c2644df0a0a0e4f9b045ac5f00028361503d863236041404f9e18b0f2a30e548d188c7c00d1b120055667100066c293109008b780058623d0b5a3c24577be146af0720504ba43c00275f001b1765e1045b030a5e95070a460045299608350a7001076ab41c5062120d101e32034d488470451d1b13427883457c1d91313414d106,
   0xe4037606072e804014064002250f60c5030001030020ac6410df0a03015850cf400940400a8082c4400036000104e06073e00005c702a0750e0c2a0005e4707a0e40eef56e66080e0735473106a5440a8d83a0d708158137bf0df0613eb92fe055dde01707000320e2aba8c92333d4a8274d84,
   0x23202500c0000b757620d700000a40090430a0003a0897d002310018402167026002600afc536202025097010108e5154100047a03701fc006213400d20444a7f5c0100200450f791da9024ec05020028857010990b08642f05045516303ed004a0310c0fcc2402f04900a0205453407a16c1200def303234,
   0x7350457894607290e0cb1a0e9009c1c20072013305a809006509800603015c79903c010409ac02c0dd00b3210220d1a671a0105500800b028017000e057e8500400980dc405f31ff554c0974c05a58518909ca0941613a05008f06f200600d602f204d01002c740071b0836402013420e0a3490255b27,
   0x1f000d060b88df0a0910e4d272906fd800b0a50463ec0d004b881618a010260002051093fc0d8e005b674c00c78d970007461310810883c1074322314e3493f3e1a334442040004be100e27c834404c864014839a10408056aa3304a4a05065547167b9a1463e40146676514f1c5063201841a530203601744a10c741c36e187574958944499205,
   0xbd060304501030e900416295db9b320065d530c004510010062588d09000184b502b820726d8007a50406036210a2413b75381037b8b0b4501ce7c0ea044020666230291100552e2080903cf51500e03220650b61932d601801101b0229c0d182a693639b0122334733b44c2076d570c752bd156109c475342044e8f952372010208739402a0d4a455,
   0x900d00bd00d90f150c04000e30000f103a072020187a5420835c450770057b061d03df73b60c6c840287a0c30630c50c306b036f9320000e341062070658a50ada576696d7a035346a610ecb09004300b00780008a1d3589004d9622af02d101016c6767ace05a0cd30a405797e05373004037427801,
   0xf11706587206078b00950a00f9504cd40504760c5000409f5d910003fa0ab03096a80510902907006903e420d265f00070c0ae1034e0b150502306e546100c0295ec09026630240d106c5ab00f543090600666dd0a3a03218900306700a3105c694000870f7a04302024038a64457200e845604049,
   0x307d6900f6c1ac0920899bc1000ac70a021bc7500332bb00d06b5b080a95080c0300006d2b053f300800406c4000216dd05f953ef040430ce050f870d99a0d0232707a09f050e02ca82d0e9d5803570e502395e089000a706043035061c7a95f09b2949030604b725a133021d72a437130084,
   0x39086205b90040096301abb9809059806701da574f0090c3a00309d003531160210efa62460203005c0453c2230e03c6005a230b08ce830886284030501e184cc0d10003798503a4f03548a830cb20232083036850140520364f724d1340070f42743335b3bc459043884ada536c820521244b37a07a5b0220457c50410e25d552a4344b45c94,
   0xb086037b0b06858c30a0ebe4a32501c244140d35004a340ba12390e0ab009691018c411db46c1ce71626900367a42c001067f0d0e958000f73453134101065c107432553f030e1a33138d00700010079c34850ac86130d39b0a035e51343d205c00021404a43b955d0429040ab5cb06e40a120203601744ac4912c561342e1b4b535158d454500,
   0x700090b5d72a05e924607b1001002107e653cd00106306080cd0860200324003b0050e9075090090b0c00a10435086073e6b0008062f08408943c33275f4a022000e7786602d050040c0d10000625c0dc50a0e64cee5f730ca98b36bb71369b73000384305036d58630a55482e304fb2010ff3103,
   0xa004272a6cc000691fee00306c119060100000f9300040c147034fd6103b104d150d000f000fbaaf340d010463001a0600a42b00000e2140020306420006420744a20893a556002060cf1050a3536400915c1c6055518263e008f00460506300bd8b8d99882012f24383500826c42308a2004946032c226,
   0x5097607604704054f964002700b73d200720416b5f000c64008a0603786d0c9695d718d0e0a31035b000e23d90268952bf5c4d0000107e0c7003b0267f00e02d50730e31014945109900e1000f3c010b0d0d3a0500812073094000012a04778ab1b367850500008009c2250130c960343042f23192,
   0xf04120d3a0674abd6df10708f28a0d0803d500a03627303998f005e400b7e008308aabc300240f54b4308c72217e91c043626008040e1e608a049442220400829aee069eb32e174a084f81ade541074d0a6a20873ea914ca621f6114067090e0d4203776a37026e0b6320073c9a40686b40642257c266e9784e6eb647643682b2,
   0xdbe07a12002036020011f4f00d565f60344a48057475098160031a20009403703002106a6734054c3a470b5c043604ee031b106402a927400c10a003de57b5016024e460e000a924554406f03575ac902b70a30020e0d3203a0765813f3670451f4d95e089307683234cba5920f58244b37fa733441610427a457a6e00b0520434405255274,
   0x40f4972070c7006efb00b7230002bed0e7056bb1a00180657605ccd62b4505e000082109bc0c502040420a906004590bc19806d78003b02db0209092e07206a5d04011003846a66244ea0d5f4001042bf0d30700376862100104a3b3000b607816b16506000c00ad35a1f76e4329f600435b83d43ea]

def codes7 : List Nat :=
  [0x1018e0a803054f54059330442040702140d6770c6000b50c020490000b0b2001c5a6a380a98f459004b0031013900d010300006ff36a00230e064207ab01740064007fc0000f020557dae1207000a7d47004ca043204554070b341b310706e172510e001d9f0547367898447310912142550084992e446431c4b05,
   0xf4b2010bc505890fa60004020a4a051060705a03905d860cc9e040589058a0616060c0659f0410fe746090660045b504a0079049037e00a0d2600288a8109fbb67c80c84105010620a00b09e2fb0220040b725e6a0d1a47f9f03829420013375813092a509261300a105a9a41d09ff28f5eb929e55,
   0x71050b4000907070542b2008a6239a50601da54347800c903d00069800b11052502c83376651040209520060be8063c9de58d27a70ea4443070ae23747320904c2a02000055683203d00135d06ecf03a8d06422606210a500769449632002402095685309ea435019283ae10112575828b530c733456b542d857a23c725b358e4578243404525e4,
   0xcac4ed4364061502000bb3ba38022680008037026a300306c4449e200c59bd451b790f04c882a6557320040f4014308603780139079c602bce5ec360b7d80240ce8374054040feb54aca0354b481ade54799078286a11044343e551430403601c815ca200570164a7a407ab1263700672b07320f098424a2e80f224680f85a03e47c0267,
   0xb28501060d088803cbd17fa72403060c12001a2f30800c0c6302800007000c0c079d03acc60332804c2e054b6b40e0f2044000500c2608a1664062b03b12651855001000a009a5d6030008423d30ca5100045c5a00133430d00120b440e337e0b4002a564e549f70502902093050e22402b540220703ac53c,
   0x40040070090300680000051f0e978003500e3f303060200a8087d6103b89013b000500000fd820080652779c8422011c8064a050053004f20434404983f30a900d0800daa3320d5754ab0180203de507778c409c410d809105007033527b2132406403bbf10081720947223320482006a308d10c5945045922321,
   0x800054280e0a3320f1e05000007aff5cb030cafe0c9d80482780517560d0600d12707f60000b296b000c710410dc3000052201050cb00af380644d10320020a50701000f0531830800060a00a963944a04200322115d6d186504552770629332a456020e0bd7bba266056828e5046403405802120b035b3,
   0x100fe91b0200858f0fa9400d29cd18b935000073504633a1b2356090446562f9b002400cb0f2c102097ec10080b70020804b4b003501310405865c6a79235f25b7836441a6460002061383ec0410b8800c1764fd345920d0a96053a76da0564574971643b9b44044230c7664f1c50153a79410992034d47144a10912bc1342b31b457c1d913449a06,
   0x430055b505f9909a0f2093509023d650430d043440b2c1ccc3f000436a085b160430280707e3a44095e0a5c43080638000f0aae66340b0e735635b750904cc09a600758685483a4609357de20727605a7830206081020500249415796d06d6b94168809c2a7857cb64ed412c552124319cd403729106d44540360c7c04552a4340975274,
   0x709000104005e43020899ad50a01bf30db176d7df07000d06b300010103a10703234a404304e06a304702004cbc536d03003dc300400d970b400e02030850069e0e04134b2310098702a09048ab400798054c5100f09440049eb9b6b0d3000471c20cad8145928020a1055906848d2167740788a7184,
   0xe0570a601506040306e0b09122013b1e0058de300c09c990400003020ff04d9630028055a38b2280104c0e421e0f7256a29025070000c0000102b006660ab00bc09058654453303660020f08b7510009c0a06d0910945153108cc7087064310557fb00800fd301610e0367506617655259e6200202157,
   0x5640005ee305300720f51050792da0c117306030005130000198000e0577238901b2001402ad30437415030410f06510abd5001502304d400ea3b90ec034e8c26f023300f000674880203460d4338a0200918900e20a710be00b33585f3888099e0000816c624092400328004b051ab482402329030b001a20331023,
   0xb4098d70205e8ae4040661061092e6ec4b9c080081a042e00108d340075f02902b8ec6d8007a550f032c0a2314d20005e650500d2c2540300a39013a342c2302631605557d1f0000202152052bc9832b63840d19d2757644012e141503223000462a4c970d353b6bd720709702904056961f525409c44e5354654322375933080739301e350523254a,
   0x2000da50008849f0a060034d214009ac900b03a6603ed5400e8be2718208c690ed608726900002912005b6745700a2752482b00c0a131f83535e5c103445a06f0e146a880053e61ea43e0fb1f320a1838641e1f4100b3ea4a1503a704001e29971dbea8042306d651410c506320941ff320320416183611045a415619e1b45685644941358af6,
   0x1c06320b24072220a3010deb02706960d1033ba90a19e0705c6502905070f32020930c020007a694a0280e0035020609412b060f905000ab0b060510dc2651943c0200e000a951030509620ae10b04147220109608e030aeb46314e4a04430a47b020052f90580c0016e0c9b03804301301502f74630c104,
   0x74030990cc0bd66b689c5a08d0a1400b0540f0003090a30f6001c4d74038005300a013d971030100fb5d00652c010b703b0f903050010640c217764235806228c59c0c084003300edcf075c28b220834c053a0dcb009f6240367000a03a605c37b1c970f018605810809203056c39501886005654,
   0x4f047700760af0080e5605043c60d40e66f2018009006505202c0110306e0066335050045a1092570f55fe0325000099f56aca0150010600cdc0e057870020309e0a62c405de7e05d0a4fd86583370a920ca746009109510f0600000002f37ea882560000255b60a3637935013f992340316f032384,
   0x15b0e0945c002685800fa6007f40055ac58b09207600ed8b05338409536940072400d48d1e2d04707a4210001b4274560101bed180000a1f48385103d03472ae129730a41a3436800004b1d20007444d064c1761d51fc08300e513502040a06e295314a4ef30e43c1107cf41c3201532f94b51e32034d4178461093b6617101875775644a313418a06,
   0xd083643044000a819005620002b32002470005400164063303051085020da08b524074bba2408007a505e402c0a24c012360375a00b4501ce7405926604ad4d48650236110195cdb0036021408da52b489832476bf30c07048b1101580800e46a6c635003233b3369c43c09457024d529012c61c04f451030355a5473522f102410a3760e34849255d1,
   0xc40280455e0600e902400440060cf47a85200020d0e01ce0300204c056b0c62a0e00a0b5040410b46875aa3ed630c5090f0024056000012d30b070a28b08424025d067ce08466470e17f04908070350f662000963251d35808a51e99420f88090163368b770f2552750f1052c03713180e0f3f007d4382e,
   0x26016450364760140f7c905c2d200504cd7607c90cf005d05010800e4e953020009db000f3080406004e270002b600250300035002966b05040029a580070050052c53565d510d7390090405c11000d8064abc10dcd3245c0170000b42124032730ad010bf02083205dd3c10e617623759b916bec323a2,
   0xcd1504f803e054e000830adf10025070da4147c7e60fcd14040092c016005eac800300304833f4a9b87a00409272b6712240e1010004df008e14070b0050d690094001507241100807240d80008a8c0a7200c18808a505941b00c03230d409f307027755ca004504b3090e7fd87033041220404a884,
   0xd700325a1190e1990f7a2d001504505f229b60149f744083fa30831a100703e00741602106801066036228095400220344ee03cf1a0f0a106536e80b835701073201c0ced7002f06592b07e0354012650a9e723c5170320b031020958d24dd964702310427494c3ba245ea203310bac052ca36f557a0a7056d854033007585945782227405e74,
   0x18010609930e03600f5000954d21040441a920a0274a3a37aa3606e046e8b107984001800420d20c08a0065502015a274b0b5a2fd91100c04614744b8d62f8072af61b30a41aab300004b194100e2b1050ac8613f109a10eb3e563203d972005f1a817307e644044fb676a01cb033e18410992034201744361a0a4157367717175b81544913454491015,
   0xa00600e0900ef60452b0006eb75e15200f300837400077080481c4053001e006d090c0900a004634003067c086073700eebe0200267c90825b06443ae531000a5a64070407e10e510852341008030000319214820e644836540e868c4a9863236b387960be200305b30242f620b0c0a086523807676035b8,
   0xcd0410bc700d76a0e30920bcd1632e4208f005f31edf00001300058e0a0907061010296048b0f303af20588c1041090c40003341000460800040e60b000d871464a027d5050105cec701015ed83504672d20590a660c00443050043a1501f81c30e0777010203a65bc4810ee430303310e63490a428,
   0xd1ed4300d010300183b6550090f60200da0a29300077063029e0003f683e0b000005008010b420003036081b5305a60a670b5c00901a04741040078688084b063000001463e0b5366606ec4bf5d203d9202a20b9230500815c60c1c0b6803a6b6a14e71c885060360070023e5001025165342bd12d04554434,
   0xc6c4ed496d66040d0be22e644b4500d0238a300a40a0730c9304d7b559bd46927ead0600ab57350912d15401045204609150a2407621f03271004ef10d680800c70829400604808ca1bafcf5ede546a7908826350444fe5920466217010709190589db197372566720583b0713630c066404068424192b0ec2246e974480083638d10b2,
   0x987a01325b50c7a360f7281b5f00490232060160149f747503696690350002064b00b028ceb7060d803655c07604ee038000a50400ca6200810b353032010848196080d0e2b29f0400850850a27eca00396233053d3209b063a132d946c460203641653fc5e461b019a364840412575716d5257f3a72276a6764457a2313030885d57a438b4575d,
   0x9fba82a72200550e350fb00104ba0d1a0b03b0ed07b0920000902073400113780912e00e324659690410b30753dd06dbc200cd20010558000e2a34705000ab02adffd65f10c8489420c2cc03091a05023bb0110307007e84fcd50b87a8008904062307e16303271130b480c726e1602329020b0c0983108]

def codes8 : List Nat :=
  [0x900030053a9509000b00000067502e000081bc02045409080005200f0863a0265c60000000208000f2f0600004500e0906644528f63e0f036103cc770d50f9069020580ca00c002a1098cd215eb0410122225946bbec000cb2a9d020230ea5031d3162020a076642500717f0860122446d53,
   0x906003087bf0090f10020b5030ea05300709d0c00c0020f006da04900160e0b04f360e00ccf0d6c3041090dc01003500e0fb0863300f602add2df40602c84f047b190c00e20a33880a6130b00237e86003ca598e0dd10b513030006e4329300a628f1802240e0f2a200b7a1253853,
   0x7c02255000a9096400b03506305200e0dfbb0406003a002106988f2101105270aa37072c101220ee0500700402fb0f0aab0ea000895747320d0815a05004ce063548386008300036e557520ec98a005506b02d4410004606b36298c020661610536da5b01257c163c3230250342a067685701b5490859457a4380575274,
   0xa501040351a0400004400080a3000580a024010b6f6c318930207b559b81e30a4a805308a602af30218f0f4d544402a38990b7a0080300fd62700c0000a405960e63eb9ac6046222f53603776379b50306a303800b0a6ebceca90d701aa9825c76012973c0db207365000865be8004465034bdb77b15360682b2,
   0x3c04c6050890009053f70013697ed4038003000005c6c001000f330a0000b030c00403a0300ec0fe5671f40c71005001060093a0070c770f302100501365a04f14400e068f4b500ae007300565021d04004512030618d0cd060060805808e10ce204c6000c0405722a01bd753235322,
   0x4a0a81040076a0e1df080d1be602000c20fd40000e0c45084a05400160dd0a00000b202050a820310ce30f005b33440705c0d610500500b0004900e0a850190b20a4b8b50b1068650b30ac400eba17004f06ee00e000840949910a79b90040043550c954258034b94235491,
   0xa7050583e0905a8010f0400000740153cdf04b046d100c70d00095e503400c0a490b000000fad000710433ad7206500090000c1600f54808da93df1cf5a680302e000f02006080206064f3c1800200930086603552b90bc060f000040062a14500aac2a2a37627025a104b30324a,
   0x1060913550008d00fa9004d2300641a93ae02207731002ed8330a6005f920209c00000240b0727e40005615700d0756ae9000b39035360f10b384e12493f3e1aa60008013b176f20d278f804c864f104595ce4ae5e030b730a036497a0300e410ad65510b1b051ed10963205041f70d12bc13501744a0544d494541015,
   0xdbc02232b200b00909b54220b03062340d74201d07440b06f03a00300107fc10527080d00f00520043604e20030005adf90ea66f80023837b32c316024ea040d0034b4afa4f035203850cd0520500837005b05d1722013963d0453d4220323ec03ec11064440aed439016410007ab106d857c43060de97a2234f97774,
   0x7400000003030110449728030c01d0d0b54801040e40009a0e000e2e0c44006000f5b8d0879220000005e005300006033b0fe5108540020308c08b0f0011c020072750328000308940006faac964336f0420610902c9da094e04c0c6010081302f8860544d4b7303c0414907b0794,
   0x2057a6bb0e040f40bd82000a401030f0160e400b07530c00b0053020000a1030105c6e0d3880e003b60608704a603a0300080590620d484600d10000d05e00065d31007fc0100004c00186066eb1206000655800000d54270c78b005000349e00ad3e662d0831452974a501610233c,
   0xea0c0000a0d90f7000e0bf4c0000025670c00a0971326e00427d4502475eb00e22494c149005090c601030600d001dda00536000208330f0003b00090d673002c5341060066d20fa010b5bf0d370090084d0044020080f0258133307e510903240044b009504a459f5378d9ebb6123b55,
   0xb7020a20570709090056b2310692b8f3030404107000e0425b2582644db30030847803b7138040f17043a502abd010a253e08bc5e092fd01a0c230004ad110c62302631105ac3002f0094067a00205b6d20dd289f0b3e1a01dc059a2e936330203ca310020d30100029070100c3a042023f97393c9930c604512fa6b405,
   0xab0c1c0d0f5000b7f9cca1ac59a09e373320b2de329b458b408098500d030dd962408303decd09b674600012771d91100c53720000900745a02930498ba870602061e868f072b1348ce418387d5d350030e051350600a0c0454867b95ae0d9010f1cb050e010211032041744b091d15615031b45401544944da60,
   0xe090d7597900ff9f05860969cc05d3824034000f2ac650b0000066079ff0108059745510c6a020003020015102b5a60900a580800600830e2dc266d704000002304012055a002206036d1001e20060f04a00d001e0002000fb0524b60174d040beca0c0840970008b1c90420627,
   0x6e000420006b0cd2087050000a7e0006a00081e80840004500c07400b080a004d3de230f9800b0c6936080a3d005f2000000ce8c950a00c0c07a0a98050713d130e0d04226d356b71400003030eb946e3c39560090663ab070c2af81003d60f0f407c034640071067164cb522,
   0x500c4c60d0900090eb090f60d2007670a150000c65030040a63090403d000a900007886950903d7006b102f6010f00c55d5000fd12e8301250f0000b140059a30a70ce0df002335d986ae0181961456a0a0469500fd0a004002f4d10700207d8090200aa07206e8410ac2398c,
   0x100860d60010b58fffa86707d216920118b9d8002076690ed8380570507718a0102d04046020c0b6001d00512010700c80d0005204318788c040802a20d6069a6410005c0a01001f8740da138176130d3350cd040e020700705655443164347980042f07b1410c501550d1f102836901f91cd3bd794318345b95894135495015,
   0x8ef70600a07b0306e036be50cf30007000860e088f0050f07740b838f40800209004b0b7c4133000c5501004809025903653b7001d36eb0320f4810043103350940157ab7489b24346652d02a304f0b201f09c0d14679c6fa8583e3694c32406304007412f09750740910a62355a952a201024b35a72402073a5525455,
   0x700a7900a0200fc000f5032ea033600a20d050d201a008004d62500140a0700200b303008e078d4f06f02001b67c0520990ee0f2006d0a2600646077c50861e25046a3030150066945200a6e20462510000360879050c009a344809043b3f0000f0cda0393745392070ca0007272c671,
   0x10d77a60713000544000b0914010d40c26c50600540003021000703d00033009d601e0aa012100bd503500070400070d5003900b80b40005f40708202605010058680a0b9400000040c07290333703d0a6a0bc078da409023b704b30070852601017acbdb204c604050524389204e5d,
   0xb70b0e00d01467b30110209808800ac5000a85430000050b08b220000e0cb0c7000e306c8c47a0040ca071c00b3f09000603003a001000a00069a009048000236900b71305702030a79b8d920022607f31700963200490890160507c52176b0004600005a204705da1812644344b004,
   0x155b70c03204915e04005044c4598b8a0df71379e06f03d000100200802f022b50251038a03b20049047006310070f0a107d106700a3388b720100ced80e00263b28000984b229002b70205008330512b5209407620304c106f4d940b60307e2688b3c60143575716f325703a7300605701102303303b452a43f497e4,
   0xe00b94530e034476c3fa0ee0d2108006000920a5013c90ef556846021e9b0f21000175d96efa09d1f000157f0be3d0ee00a4784038603c8045ae34c747a550bb0700b131763e0fc6c480c86401f9920b7735e63203e0080e29943730969404600900c50632095f12020360174ec493b1c342e187574954420499205,
   0x700009e0e0a5000700a0a0b60833203000505d0000f00205084707c000e29673900c5390002060007d092000000b90890c08108798ff9013b00060400600b602d0310000010046d6677a0f4183a45d66403c8ed306b3f4f07b93305de433062b0e2da141000621062079f4955b3,
   0x44101250e90406f0400407004006007000f72900b03b1a788f5002000a0633200a0000f60379003350e2ef0b0000d07e00761050020b710a0d0f0c0c17281f00203007cc1289d5638c770ab00551a69f0c13310002d6100e5000f7099720d25015e40f84603684126c09a03e28,
   0xf67700d0900900406090207cf0076080c0000670b18a06090608042c50770306007056d41d00330d004230c09a000000091a0169ba4e67c210c0a9603991f300bca06508d6b0005870a05060000410081900bc000bd804b60330da205410a320002386025d305d8c5313f361053372,
   0x6c4e7ab20683a608000250cba60700100008b2006c399ed0b559300199905044c04588737320095e00560cb77000e07080b8ef5004049462e070e05925e869460121084a0372f3b03e23410720100a604348e51910a621016ce70e086507a20256427bb2f700f0843ce008b205950c4442a46379007b159010652,
   0xdbb060200209030010620400102340d7601d07410e0a2c0100990900046b522e30b340400430094042290308063a51700807c06daa030003cb320d095a04030a0d51da0412005f2d30c300a760520604052070676941399a3045106746340fcc524643885706483053c58243c32c6ca522366e27e540901088e4552a43404c774,
   0xfa60560c150004677370080d5000280303300052000998076000509700c6b0f00000f0c8f6032a191ef9b019400b00100f08e00800b10b3000dac42029880203466459701700b20f476d386c080007b7e84c0f0705a000c07c62146e50000001105d6f9714c8b20a102a0b633b271]

def extraCode (b t : Nat) : Nat :=
  ([codes0, codes1, codes2, codes3, codes4, codes5, codes6, codes7, codes8].getD b []).getD t 0

noncomputable def w0_0 : List Nat :=
  eval% (wheelWitnessesForCode 0 (extraCode 0 0))

noncomputable def w0_1 : List Nat :=
  eval% (wheelWitnessesForCode 1 (extraCode 0 1))

noncomputable def w0_2 : List Nat :=
  eval% (wheelWitnessesForCode 2 (extraCode 0 2))

noncomputable def w0_3 : List Nat :=
  eval% (wheelWitnessesForCode 3 (extraCode 0 3))

noncomputable def w0_4 : List Nat :=
  eval% (wheelWitnessesForCode 4 (extraCode 0 4))

noncomputable def w0_5 : List Nat :=
  eval% (wheelWitnessesForCode 5 (extraCode 0 5))

noncomputable def w0_6 : List Nat :=
  eval% (wheelWitnessesForCode 6 (extraCode 0 6))

noncomputable def w0_7 : List Nat :=
  eval% (wheelWitnessesForCode 7 (extraCode 0 7))

noncomputable def w0_8 : List Nat :=
  eval% (wheelWitnessesForCode 8 (extraCode 0 8))

noncomputable def w0_9 : List Nat :=
  eval% (wheelWitnessesForCode 9 (extraCode 0 9))

noncomputable def w0_10 : List Nat :=
  eval% (wheelWitnessesForCode 10 (extraCode 0 10))

noncomputable def w0_11 : List Nat :=
  eval% (wheelWitnessesForCode 11 (extraCode 0 11))

noncomputable def w0_12 : List Nat :=
  eval% (wheelWitnessesForCode 12 (extraCode 0 12))

noncomputable def w0_13 : List Nat :=
  eval% (wheelWitnessesForCode 13 (extraCode 0 13))

noncomputable def w0_14 : List Nat :=
  eval% (wheelWitnessesForCode 14 (extraCode 0 14))

noncomputable def w0_15 : List Nat :=
  eval% (wheelWitnessesForCode 15 (extraCode 0 15))

noncomputable def w0_16 : List Nat :=
  eval% (wheelWitnessesForCode 16 (extraCode 0 16))

noncomputable def w0_17 : List Nat :=
  eval% (wheelWitnessesForCode 17 (extraCode 0 17))

noncomputable def w0_18 : List Nat :=
  eval% (wheelWitnessesForCode 18 (extraCode 0 18))

noncomputable def w0_19 : List Nat :=
  eval% (wheelWitnessesForCode 19 (extraCode 0 19))

noncomputable def w0_20 : List Nat :=
  eval% (wheelWitnessesForCode 20 (extraCode 0 20))

noncomputable def w0_21 : List Nat :=
  eval% (wheelWitnessesForCode 21 (extraCode 0 21))

noncomputable def w0_22 : List Nat :=
  eval% (wheelWitnessesForCode 22 (extraCode 0 22))

noncomputable def w0_23 : List Nat :=
  eval% (wheelWitnessesForCode 23 (extraCode 0 23))

noncomputable def w0_24 : List Nat :=
  eval% (wheelWitnessesForCode 24 (extraCode 0 24))

noncomputable def w0_25 : List Nat :=
  eval% (wheelWitnessesForCode 25 (extraCode 0 25))

noncomputable def w0_26 : List Nat :=
  eval% (wheelWitnessesForCode 26 (extraCode 0 26))

noncomputable def w0_27 : List Nat :=
  eval% (wheelWitnessesForCode 27 (extraCode 0 27))

noncomputable def w0_28 : List Nat :=
  eval% (wheelWitnessesForCode 28 (extraCode 0 28))

noncomputable def w0_29 : List Nat :=
  eval% (wheelWitnessesForCode 29 (extraCode 0 29))

noncomputable def w1_0 : List Nat :=
  eval% (wheelWitnessesForCode 0 (extraCode 1 0))

noncomputable def w1_1 : List Nat :=
  eval% (wheelWitnessesForCode 1 (extraCode 1 1))

noncomputable def w1_2 : List Nat :=
  eval% (wheelWitnessesForCode 2 (extraCode 1 2))

noncomputable def w1_3 : List Nat :=
  eval% (wheelWitnessesForCode 3 (extraCode 1 3))

noncomputable def w1_4 : List Nat :=
  eval% (wheelWitnessesForCode 4 (extraCode 1 4))

noncomputable def w1_5 : List Nat :=
  eval% (wheelWitnessesForCode 5 (extraCode 1 5))

noncomputable def w1_6 : List Nat :=
  eval% (wheelWitnessesForCode 6 (extraCode 1 6))

noncomputable def w1_7 : List Nat :=
  eval% (wheelWitnessesForCode 7 (extraCode 1 7))

noncomputable def w1_8 : List Nat :=
  eval% (wheelWitnessesForCode 8 (extraCode 1 8))

noncomputable def w1_9 : List Nat :=
  eval% (wheelWitnessesForCode 9 (extraCode 1 9))

noncomputable def w1_10 : List Nat :=
  eval% (wheelWitnessesForCode 10 (extraCode 1 10))

noncomputable def w1_11 : List Nat :=
  eval% (wheelWitnessesForCode 11 (extraCode 1 11))

noncomputable def w1_12 : List Nat :=
  eval% (wheelWitnessesForCode 12 (extraCode 1 12))

noncomputable def w1_13 : List Nat :=
  eval% (wheelWitnessesForCode 13 (extraCode 1 13))

noncomputable def w1_14 : List Nat :=
  eval% (wheelWitnessesForCode 14 (extraCode 1 14))

noncomputable def w1_15 : List Nat :=
  eval% (wheelWitnessesForCode 15 (extraCode 1 15))

noncomputable def w1_16 : List Nat :=
  eval% (wheelWitnessesForCode 16 (extraCode 1 16))

noncomputable def w1_17 : List Nat :=
  eval% (wheelWitnessesForCode 17 (extraCode 1 17))

noncomputable def w1_18 : List Nat :=
  eval% (wheelWitnessesForCode 18 (extraCode 1 18))

noncomputable def w1_19 : List Nat :=
  eval% (wheelWitnessesForCode 19 (extraCode 1 19))

noncomputable def w1_20 : List Nat :=
  eval% (wheelWitnessesForCode 20 (extraCode 1 20))

noncomputable def w1_21 : List Nat :=
  eval% (wheelWitnessesForCode 21 (extraCode 1 21))

noncomputable def w1_22 : List Nat :=
  eval% (wheelWitnessesForCode 22 (extraCode 1 22))

noncomputable def w1_23 : List Nat :=
  eval% (wheelWitnessesForCode 23 (extraCode 1 23))

noncomputable def w1_24 : List Nat :=
  eval% (wheelWitnessesForCode 24 (extraCode 1 24))

noncomputable def w1_25 : List Nat :=
  eval% (wheelWitnessesForCode 25 (extraCode 1 25))

noncomputable def w1_26 : List Nat :=
  eval% (wheelWitnessesForCode 26 (extraCode 1 26))

noncomputable def w1_27 : List Nat :=
  eval% (wheelWitnessesForCode 27 (extraCode 1 27))

noncomputable def w1_28 : List Nat :=
  eval% (wheelWitnessesForCode 28 (extraCode 1 28))

noncomputable def w1_29 : List Nat :=
  eval% (wheelWitnessesForCode 29 (extraCode 1 29))

noncomputable def w2_0 : List Nat :=
  eval% (wheelWitnessesForCode 0 (extraCode 2 0))

noncomputable def w2_1 : List Nat :=
  eval% (wheelWitnessesForCode 1 (extraCode 2 1))

noncomputable def w2_2 : List Nat :=
  eval% (wheelWitnessesForCode 2 (extraCode 2 2))

noncomputable def w2_3 : List Nat :=
  eval% (wheelWitnessesForCode 3 (extraCode 2 3))

noncomputable def w2_4 : List Nat :=
  eval% (wheelWitnessesForCode 4 (extraCode 2 4))

noncomputable def w2_5 : List Nat :=
  eval% (wheelWitnessesForCode 5 (extraCode 2 5))

noncomputable def w2_6 : List Nat :=
  eval% (wheelWitnessesForCode 6 (extraCode 2 6))

noncomputable def w2_7 : List Nat :=
  eval% (wheelWitnessesForCode 7 (extraCode 2 7))

noncomputable def w2_8 : List Nat :=
  eval% (wheelWitnessesForCode 8 (extraCode 2 8))

noncomputable def w2_9 : List Nat :=
  eval% (wheelWitnessesForCode 9 (extraCode 2 9))

noncomputable def w2_10 : List Nat :=
  eval% (wheelWitnessesForCode 10 (extraCode 2 10))

noncomputable def w2_11 : List Nat :=
  eval% (wheelWitnessesForCode 11 (extraCode 2 11))

noncomputable def w2_12 : List Nat :=
  eval% (wheelWitnessesForCode 12 (extraCode 2 12))

noncomputable def w2_13 : List Nat :=
  eval% (wheelWitnessesForCode 13 (extraCode 2 13))

noncomputable def w2_14 : List Nat :=
  eval% (wheelWitnessesForCode 14 (extraCode 2 14))

noncomputable def w2_15 : List Nat :=
  eval% (wheelWitnessesForCode 15 (extraCode 2 15))

noncomputable def w2_16 : List Nat :=
  eval% (wheelWitnessesForCode 16 (extraCode 2 16))

noncomputable def w2_17 : List Nat :=
  eval% (wheelWitnessesForCode 17 (extraCode 2 17))

noncomputable def w2_18 : List Nat :=
  eval% (wheelWitnessesForCode 18 (extraCode 2 18))

noncomputable def w2_19 : List Nat :=
  eval% (wheelWitnessesForCode 19 (extraCode 2 19))

noncomputable def w2_20 : List Nat :=
  eval% (wheelWitnessesForCode 20 (extraCode 2 20))

noncomputable def w2_21 : List Nat :=
  eval% (wheelWitnessesForCode 21 (extraCode 2 21))

noncomputable def w2_22 : List Nat :=
  eval% (wheelWitnessesForCode 22 (extraCode 2 22))

noncomputable def w2_23 : List Nat :=
  eval% (wheelWitnessesForCode 23 (extraCode 2 23))

noncomputable def w2_24 : List Nat :=
  eval% (wheelWitnessesForCode 24 (extraCode 2 24))

noncomputable def w2_25 : List Nat :=
  eval% (wheelWitnessesForCode 25 (extraCode 2 25))

noncomputable def w2_26 : List Nat :=
  eval% (wheelWitnessesForCode 26 (extraCode 2 26))

noncomputable def w2_27 : List Nat :=
  eval% (wheelWitnessesForCode 27 (extraCode 2 27))

noncomputable def w2_28 : List Nat :=
  eval% (wheelWitnessesForCode 28 (extraCode 2 28))

noncomputable def w2_29 : List Nat :=
  eval% (wheelWitnessesForCode 29 (extraCode 2 29))

noncomputable def w3_0 : List Nat :=
  eval% (wheelWitnessesForCode 0 (extraCode 3 0))

noncomputable def w3_1 : List Nat :=
  eval% (wheelWitnessesForCode 1 (extraCode 3 1))

noncomputable def w3_2 : List Nat :=
  eval% (wheelWitnessesForCode 2 (extraCode 3 2))

noncomputable def w3_3 : List Nat :=
  eval% (wheelWitnessesForCode 3 (extraCode 3 3))

noncomputable def w3_4 : List Nat :=
  eval% (wheelWitnessesForCode 4 (extraCode 3 4))

noncomputable def w3_5 : List Nat :=
  eval% (wheelWitnessesForCode 5 (extraCode 3 5))

noncomputable def w3_6 : List Nat :=
  eval% (wheelWitnessesForCode 6 (extraCode 3 6))

noncomputable def w3_7 : List Nat :=
  eval% (wheelWitnessesForCode 7 (extraCode 3 7))

noncomputable def w3_8 : List Nat :=
  eval% (wheelWitnessesForCode 8 (extraCode 3 8))

noncomputable def w3_9 : List Nat :=
  eval% (wheelWitnessesForCode 9 (extraCode 3 9))

noncomputable def w3_10 : List Nat :=
  eval% (wheelWitnessesForCode 10 (extraCode 3 10))

noncomputable def w3_11 : List Nat :=
  eval% (wheelWitnessesForCode 11 (extraCode 3 11))

noncomputable def w3_12 : List Nat :=
  eval% (wheelWitnessesForCode 12 (extraCode 3 12))

noncomputable def w3_13 : List Nat :=
  eval% (wheelWitnessesForCode 13 (extraCode 3 13))

noncomputable def w3_14 : List Nat :=
  eval% (wheelWitnessesForCode 14 (extraCode 3 14))

noncomputable def w3_15 : List Nat :=
  eval% (wheelWitnessesForCode 15 (extraCode 3 15))

noncomputable def w3_16 : List Nat :=
  eval% (wheelWitnessesForCode 16 (extraCode 3 16))

noncomputable def w3_17 : List Nat :=
  eval% (wheelWitnessesForCode 17 (extraCode 3 17))

noncomputable def w3_18 : List Nat :=
  eval% (wheelWitnessesForCode 18 (extraCode 3 18))

noncomputable def w3_19 : List Nat :=
  eval% (wheelWitnessesForCode 19 (extraCode 3 19))

noncomputable def w3_20 : List Nat :=
  eval% (wheelWitnessesForCode 20 (extraCode 3 20))

noncomputable def w3_21 : List Nat :=
  eval% (wheelWitnessesForCode 21 (extraCode 3 21))

noncomputable def w3_22 : List Nat :=
  eval% (wheelWitnessesForCode 22 (extraCode 3 22))

noncomputable def w3_23 : List Nat :=
  eval% (wheelWitnessesForCode 23 (extraCode 3 23))

noncomputable def w3_24 : List Nat :=
  eval% (wheelWitnessesForCode 24 (extraCode 3 24))

noncomputable def w3_25 : List Nat :=
  eval% (wheelWitnessesForCode 25 (extraCode 3 25))

noncomputable def w3_26 : List Nat :=
  eval% (wheelWitnessesForCode 26 (extraCode 3 26))

noncomputable def w3_27 : List Nat :=
  eval% (wheelWitnessesForCode 27 (extraCode 3 27))

noncomputable def w3_28 : List Nat :=
  eval% (wheelWitnessesForCode 28 (extraCode 3 28))

noncomputable def w3_29 : List Nat :=
  eval% (wheelWitnessesForCode 29 (extraCode 3 29))

noncomputable def w4_0 : List Nat :=
  eval% (wheelWitnessesForCode 0 (extraCode 4 0))

noncomputable def w4_1 : List Nat :=
  eval% (wheelWitnessesForCode 1 (extraCode 4 1))

noncomputable def w4_2 : List Nat :=
  eval% (wheelWitnessesForCode 2 (extraCode 4 2))

noncomputable def w4_3 : List Nat :=
  eval% (wheelWitnessesForCode 3 (extraCode 4 3))

noncomputable def w4_4 : List Nat :=
  eval% (wheelWitnessesForCode 4 (extraCode 4 4))

noncomputable def w4_5 : List Nat :=
  eval% (wheelWitnessesForCode 5 (extraCode 4 5))

noncomputable def w4_6 : List Nat :=
  eval% (wheelWitnessesForCode 6 (extraCode 4 6))

noncomputable def w4_7 : List Nat :=
  eval% (wheelWitnessesForCode 7 (extraCode 4 7))

noncomputable def w4_8 : List Nat :=
  eval% (wheelWitnessesForCode 8 (extraCode 4 8))

noncomputable def w4_9 : List Nat :=
  eval% (wheelWitnessesForCode 9 (extraCode 4 9))

noncomputable def w4_10 : List Nat :=
  eval% (wheelWitnessesForCode 10 (extraCode 4 10))

noncomputable def w4_11 : List Nat :=
  eval% (wheelWitnessesForCode 11 (extraCode 4 11))

noncomputable def w4_12 : List Nat :=
  eval% (wheelWitnessesForCode 12 (extraCode 4 12))

noncomputable def w4_13 : List Nat :=
  eval% (wheelWitnessesForCode 13 (extraCode 4 13))

noncomputable def w4_14 : List Nat :=
  eval% (wheelWitnessesForCode 14 (extraCode 4 14))

noncomputable def w4_15 : List Nat :=
  eval% (wheelWitnessesForCode 15 (extraCode 4 15))

noncomputable def w4_16 : List Nat :=
  eval% (wheelWitnessesForCode 16 (extraCode 4 16))

noncomputable def w4_17 : List Nat :=
  eval% (wheelWitnessesForCode 17 (extraCode 4 17))

noncomputable def w4_18 : List Nat :=
  eval% (wheelWitnessesForCode 18 (extraCode 4 18))

noncomputable def w4_19 : List Nat :=
  eval% (wheelWitnessesForCode 19 (extraCode 4 19))

noncomputable def w4_20 : List Nat :=
  eval% (wheelWitnessesForCode 20 (extraCode 4 20))

noncomputable def w4_21 : List Nat :=
  eval% (wheelWitnessesForCode 21 (extraCode 4 21))

noncomputable def w4_22 : List Nat :=
  eval% (wheelWitnessesForCode 22 (extraCode 4 22))

noncomputable def w4_23 : List Nat :=
  eval% (wheelWitnessesForCode 23 (extraCode 4 23))

noncomputable def w4_24 : List Nat :=
  eval% (wheelWitnessesForCode 24 (extraCode 4 24))

noncomputable def w4_25 : List Nat :=
  eval% (wheelWitnessesForCode 25 (extraCode 4 25))

noncomputable def w4_26 : List Nat :=
  eval% (wheelWitnessesForCode 26 (extraCode 4 26))

noncomputable def w4_27 : List Nat :=
  eval% (wheelWitnessesForCode 27 (extraCode 4 27))

noncomputable def w4_28 : List Nat :=
  eval% (wheelWitnessesForCode 28 (extraCode 4 28))

noncomputable def w4_29 : List Nat :=
  eval% (wheelWitnessesForCode 29 (extraCode 4 29))

noncomputable def w5_0 : List Nat :=
  eval% (wheelWitnessesForCode 0 (extraCode 5 0))

noncomputable def w5_1 : List Nat :=
  eval% (wheelWitnessesForCode 1 (extraCode 5 1))

noncomputable def w5_2 : List Nat :=
  eval% (wheelWitnessesForCode 2 (extraCode 5 2))

noncomputable def w5_3 : List Nat :=
  eval% (wheelWitnessesForCode 3 (extraCode 5 3))

noncomputable def w5_4 : List Nat :=
  eval% (wheelWitnessesForCode 4 (extraCode 5 4))

noncomputable def w5_5 : List Nat :=
  eval% (wheelWitnessesForCode 5 (extraCode 5 5))

noncomputable def w5_6 : List Nat :=
  eval% (wheelWitnessesForCode 6 (extraCode 5 6))

noncomputable def w5_7 : List Nat :=
  eval% (wheelWitnessesForCode 7 (extraCode 5 7))

noncomputable def w5_8 : List Nat :=
  eval% (wheelWitnessesForCode 8 (extraCode 5 8))

noncomputable def w5_9 : List Nat :=
  eval% (wheelWitnessesForCode 9 (extraCode 5 9))

noncomputable def w5_10 : List Nat :=
  eval% (wheelWitnessesForCode 10 (extraCode 5 10))

noncomputable def w5_11 : List Nat :=
  eval% (wheelWitnessesForCode 11 (extraCode 5 11))

noncomputable def w5_12 : List Nat :=
  eval% (wheelWitnessesForCode 12 (extraCode 5 12))

noncomputable def w5_13 : List Nat :=
  eval% (wheelWitnessesForCode 13 (extraCode 5 13))

noncomputable def w5_14 : List Nat :=
  eval% (wheelWitnessesForCode 14 (extraCode 5 14))

noncomputable def w5_15 : List Nat :=
  eval% (wheelWitnessesForCode 15 (extraCode 5 15))

noncomputable def w5_16 : List Nat :=
  eval% (wheelWitnessesForCode 16 (extraCode 5 16))

noncomputable def w5_17 : List Nat :=
  eval% (wheelWitnessesForCode 17 (extraCode 5 17))

noncomputable def w5_18 : List Nat :=
  eval% (wheelWitnessesForCode 18 (extraCode 5 18))

noncomputable def w5_19 : List Nat :=
  eval% (wheelWitnessesForCode 19 (extraCode 5 19))

noncomputable def w5_20 : List Nat :=
  eval% (wheelWitnessesForCode 20 (extraCode 5 20))

noncomputable def w5_21 : List Nat :=
  eval% (wheelWitnessesForCode 21 (extraCode 5 21))

noncomputable def w5_22 : List Nat :=
  eval% (wheelWitnessesForCode 22 (extraCode 5 22))

noncomputable def w5_23 : List Nat :=
  eval% (wheelWitnessesForCode 23 (extraCode 5 23))

noncomputable def w5_24 : List Nat :=
  eval% (wheelWitnessesForCode 24 (extraCode 5 24))

noncomputable def w5_25 : List Nat :=
  eval% (wheelWitnessesForCode 25 (extraCode 5 25))

noncomputable def w5_26 : List Nat :=
  eval% (wheelWitnessesForCode 26 (extraCode 5 26))

noncomputable def w5_27 : List Nat :=
  eval% (wheelWitnessesForCode 27 (extraCode 5 27))

noncomputable def w5_28 : List Nat :=
  eval% (wheelWitnessesForCode 28 (extraCode 5 28))

noncomputable def w5_29 : List Nat :=
  eval% (wheelWitnessesForCode 29 (extraCode 5 29))

noncomputable def w6_0 : List Nat :=
  eval% (wheelWitnessesForCode 0 (extraCode 6 0))

noncomputable def w6_1 : List Nat :=
  eval% (wheelWitnessesForCode 1 (extraCode 6 1))

noncomputable def w6_2 : List Nat :=
  eval% (wheelWitnessesForCode 2 (extraCode 6 2))

noncomputable def w6_3 : List Nat :=
  eval% (wheelWitnessesForCode 3 (extraCode 6 3))

noncomputable def w6_4 : List Nat :=
  eval% (wheelWitnessesForCode 4 (extraCode 6 4))

noncomputable def w6_5 : List Nat :=
  eval% (wheelWitnessesForCode 5 (extraCode 6 5))

noncomputable def w6_6 : List Nat :=
  eval% (wheelWitnessesForCode 6 (extraCode 6 6))

noncomputable def w6_7 : List Nat :=
  eval% (wheelWitnessesForCode 7 (extraCode 6 7))

noncomputable def w6_8 : List Nat :=
  eval% (wheelWitnessesForCode 8 (extraCode 6 8))

noncomputable def w6_9 : List Nat :=
  eval% (wheelWitnessesForCode 9 (extraCode 6 9))

noncomputable def w6_10 : List Nat :=
  eval% (wheelWitnessesForCode 10 (extraCode 6 10))

noncomputable def w6_11 : List Nat :=
  eval% (wheelWitnessesForCode 11 (extraCode 6 11))

noncomputable def w6_12 : List Nat :=
  eval% (wheelWitnessesForCode 12 (extraCode 6 12))

noncomputable def w6_13 : List Nat :=
  eval% (wheelWitnessesForCode 13 (extraCode 6 13))

noncomputable def w6_14 : List Nat :=
  eval% (wheelWitnessesForCode 14 (extraCode 6 14))

noncomputable def w6_15 : List Nat :=
  eval% (wheelWitnessesForCode 15 (extraCode 6 15))

noncomputable def w6_16 : List Nat :=
  eval% (wheelWitnessesForCode 16 (extraCode 6 16))

noncomputable def w6_17 : List Nat :=
  eval% (wheelWitnessesForCode 17 (extraCode 6 17))

noncomputable def w6_18 : List Nat :=
  eval% (wheelWitnessesForCode 18 (extraCode 6 18))

noncomputable def w6_19 : List Nat :=
  eval% (wheelWitnessesForCode 19 (extraCode 6 19))

noncomputable def w6_20 : List Nat :=
  eval% (wheelWitnessesForCode 20 (extraCode 6 20))

noncomputable def w6_21 : List Nat :=
  eval% (wheelWitnessesForCode 21 (extraCode 6 21))

noncomputable def w6_22 : List Nat :=
  eval% (wheelWitnessesForCode 22 (extraCode 6 22))

noncomputable def w6_23 : List Nat :=
  eval% (wheelWitnessesForCode 23 (extraCode 6 23))

noncomputable def w6_24 : List Nat :=
  eval% (wheelWitnessesForCode 24 (extraCode 6 24))

noncomputable def w6_25 : List Nat :=
  eval% (wheelWitnessesForCode 25 (extraCode 6 25))

noncomputable def w6_26 : List Nat :=
  eval% (wheelWitnessesForCode 26 (extraCode 6 26))

noncomputable def w6_27 : List Nat :=
  eval% (wheelWitnessesForCode 27 (extraCode 6 27))

noncomputable def w6_28 : List Nat :=
  eval% (wheelWitnessesForCode 28 (extraCode 6 28))

noncomputable def w6_29 : List Nat :=
  eval% (wheelWitnessesForCode 29 (extraCode 6 29))

noncomputable def w7_0 : List Nat :=
  eval% (wheelWitnessesForCode 0 (extraCode 7 0))

noncomputable def w7_1 : List Nat :=
  eval% (wheelWitnessesForCode 1 (extraCode 7 1))

noncomputable def w7_2 : List Nat :=
  eval% (wheelWitnessesForCode 2 (extraCode 7 2))

noncomputable def w7_3 : List Nat :=
  eval% (wheelWitnessesForCode 3 (extraCode 7 3))

noncomputable def w7_4 : List Nat :=
  eval% (wheelWitnessesForCode 4 (extraCode 7 4))

noncomputable def w7_5 : List Nat :=
  eval% (wheelWitnessesForCode 5 (extraCode 7 5))

noncomputable def w7_6 : List Nat :=
  eval% (wheelWitnessesForCode 6 (extraCode 7 6))

noncomputable def w7_7 : List Nat :=
  eval% (wheelWitnessesForCode 7 (extraCode 7 7))

noncomputable def w7_8 : List Nat :=
  eval% (wheelWitnessesForCode 8 (extraCode 7 8))

noncomputable def w7_9 : List Nat :=
  eval% (wheelWitnessesForCode 9 (extraCode 7 9))

noncomputable def w7_10 : List Nat :=
  eval% (wheelWitnessesForCode 10 (extraCode 7 10))

noncomputable def w7_11 : List Nat :=
  eval% (wheelWitnessesForCode 11 (extraCode 7 11))

noncomputable def w7_12 : List Nat :=
  eval% (wheelWitnessesForCode 12 (extraCode 7 12))

noncomputable def w7_13 : List Nat :=
  eval% (wheelWitnessesForCode 13 (extraCode 7 13))

noncomputable def w7_14 : List Nat :=
  eval% (wheelWitnessesForCode 14 (extraCode 7 14))

noncomputable def w7_15 : List Nat :=
  eval% (wheelWitnessesForCode 15 (extraCode 7 15))

noncomputable def w7_16 : List Nat :=
  eval% (wheelWitnessesForCode 16 (extraCode 7 16))

noncomputable def w7_17 : List Nat :=
  eval% (wheelWitnessesForCode 17 (extraCode 7 17))

noncomputable def w7_18 : List Nat :=
  eval% (wheelWitnessesForCode 18 (extraCode 7 18))

noncomputable def w7_19 : List Nat :=
  eval% (wheelWitnessesForCode 19 (extraCode 7 19))

noncomputable def w7_20 : List Nat :=
  eval% (wheelWitnessesForCode 20 (extraCode 7 20))

noncomputable def w7_21 : List Nat :=
  eval% (wheelWitnessesForCode 21 (extraCode 7 21))

noncomputable def w7_22 : List Nat :=
  eval% (wheelWitnessesForCode 22 (extraCode 7 22))

noncomputable def w7_23 : List Nat :=
  eval% (wheelWitnessesForCode 23 (extraCode 7 23))

noncomputable def w7_24 : List Nat :=
  eval% (wheelWitnessesForCode 24 (extraCode 7 24))

noncomputable def w7_25 : List Nat :=
  eval% (wheelWitnessesForCode 25 (extraCode 7 25))

noncomputable def w7_26 : List Nat :=
  eval% (wheelWitnessesForCode 26 (extraCode 7 26))

noncomputable def w7_27 : List Nat :=
  eval% (wheelWitnessesForCode 27 (extraCode 7 27))

noncomputable def w7_28 : List Nat :=
  eval% (wheelWitnessesForCode 28 (extraCode 7 28))

noncomputable def w7_29 : List Nat :=
  eval% (wheelWitnessesForCode 29 (extraCode 7 29))

noncomputable def w8_0 : List Nat :=
  eval% (wheelWitnessesForCode 0 (extraCode 8 0))

noncomputable def w8_1 : List Nat :=
  eval% (wheelWitnessesForCode 1 (extraCode 8 1))

noncomputable def w8_2 : List Nat :=
  eval% (wheelWitnessesForCode 2 (extraCode 8 2))

noncomputable def w8_3 : List Nat :=
  eval% (wheelWitnessesForCode 3 (extraCode 8 3))

noncomputable def w8_4 : List Nat :=
  eval% (wheelWitnessesForCode 4 (extraCode 8 4))

noncomputable def w8_5 : List Nat :=
  eval% (wheelWitnessesForCode 5 (extraCode 8 5))

noncomputable def w8_6 : List Nat :=
  eval% (wheelWitnessesForCode 6 (extraCode 8 6))

noncomputable def w8_7 : List Nat :=
  eval% (wheelWitnessesForCode 7 (extraCode 8 7))

noncomputable def w8_8 : List Nat :=
  eval% (wheelWitnessesForCode 8 (extraCode 8 8))

noncomputable def w8_9 : List Nat :=
  eval% (wheelWitnessesForCode 9 (extraCode 8 9))

noncomputable def w8_10 : List Nat :=
  eval% (wheelWitnessesForCode 10 (extraCode 8 10))

noncomputable def w8_11 : List Nat :=
  eval% (wheelWitnessesForCode 11 (extraCode 8 11))

noncomputable def w8_12 : List Nat :=
  eval% (wheelWitnessesForCode 12 (extraCode 8 12))

noncomputable def w8_13 : List Nat :=
  eval% (wheelWitnessesForCode 13 (extraCode 8 13))

noncomputable def w8_14 : List Nat :=
  eval% (wheelWitnessesForCode 14 (extraCode 8 14))

noncomputable def w8_15 : List Nat :=
  eval% (wheelWitnessesForCode 15 (extraCode 8 15))

noncomputable def w8_16 : List Nat :=
  eval% (wheelWitnessesForCode 16 (extraCode 8 16))

noncomputable def w8_17 : List Nat :=
  eval% (wheelWitnessesForCode 17 (extraCode 8 17))

noncomputable def w8_18 : List Nat :=
  eval% (wheelWitnessesForCode 18 (extraCode 8 18))

noncomputable def w8_19 : List Nat :=
  eval% (wheelWitnessesForCode 19 (extraCode 8 19))

noncomputable def w8_20 : List Nat :=
  eval% (wheelWitnessesForCode 20 (extraCode 8 20))

noncomputable def w8_21 : List Nat :=
  eval% (wheelWitnessesForCode 21 (extraCode 8 21))

noncomputable def w8_22 : List Nat :=
  eval% (wheelWitnessesForCode 22 (extraCode 8 22))

noncomputable def w8_23 : List Nat :=
  eval% (wheelWitnessesForCode 23 (extraCode 8 23))

noncomputable def w8_24 : List Nat :=
  eval% (wheelWitnessesForCode 24 (extraCode 8 24))

noncomputable def w8_25 : List Nat :=
  eval% (wheelWitnessesForCode 25 (extraCode 8 25))

noncomputable def w8_26 : List Nat :=
  eval% (wheelWitnessesForCode 26 (extraCode 8 26))

noncomputable def w8_27 : List Nat :=
  eval% (wheelWitnessesForCode 27 (extraCode 8 27))

noncomputable def w8_28 : List Nat :=
  eval% (wheelWitnessesForCode 28 (extraCode 8 28))

noncomputable def w8_29 : List Nat :=
  eval% (wheelWitnessesForCode 29 (extraCode 8 29))

noncomputable def ws0 : List (List Nat) :=
  [w0_0, w0_1, w0_2, w0_3, w0_4, w0_5, w0_6, w0_7, w0_8, w0_9, w0_10, w0_11, w0_12, w0_13, w0_14, w0_15, w0_16, w0_17, w0_18, w0_19, w0_20, w0_21, w0_22, w0_23, w0_24, w0_25, w0_26, w0_27, w0_28, w0_29]

noncomputable def ws1 : List (List Nat) :=
  [w1_0, w1_1, w1_2, w1_3, w1_4, w1_5, w1_6, w1_7, w1_8, w1_9, w1_10, w1_11, w1_12, w1_13, w1_14, w1_15, w1_16, w1_17, w1_18, w1_19, w1_20, w1_21, w1_22, w1_23, w1_24, w1_25, w1_26, w1_27, w1_28, w1_29]

noncomputable def ws2 : List (List Nat) :=
  [w2_0, w2_1, w2_2, w2_3, w2_4, w2_5, w2_6, w2_7, w2_8, w2_9, w2_10, w2_11, w2_12, w2_13, w2_14, w2_15, w2_16, w2_17, w2_18, w2_19, w2_20, w2_21, w2_22, w2_23, w2_24, w2_25, w2_26, w2_27, w2_28, w2_29]

noncomputable def ws3 : List (List Nat) :=
  [w3_0, w3_1, w3_2, w3_3, w3_4, w3_5, w3_6, w3_7, w3_8, w3_9, w3_10, w3_11, w3_12, w3_13, w3_14, w3_15, w3_16, w3_17, w3_18, w3_19, w3_20, w3_21, w3_22, w3_23, w3_24, w3_25, w3_26, w3_27, w3_28, w3_29]

noncomputable def ws4 : List (List Nat) :=
  [w4_0, w4_1, w4_2, w4_3, w4_4, w4_5, w4_6, w4_7, w4_8, w4_9, w4_10, w4_11, w4_12, w4_13, w4_14, w4_15, w4_16, w4_17, w4_18, w4_19, w4_20, w4_21, w4_22, w4_23, w4_24, w4_25, w4_26, w4_27, w4_28, w4_29]

noncomputable def ws5 : List (List Nat) :=
  [w5_0, w5_1, w5_2, w5_3, w5_4, w5_5, w5_6, w5_7, w5_8, w5_9, w5_10, w5_11, w5_12, w5_13, w5_14, w5_15, w5_16, w5_17, w5_18, w5_19, w5_20, w5_21, w5_22, w5_23, w5_24, w5_25, w5_26, w5_27, w5_28, w5_29]

noncomputable def ws6 : List (List Nat) :=
  [w6_0, w6_1, w6_2, w6_3, w6_4, w6_5, w6_6, w6_7, w6_8, w6_9, w6_10, w6_11, w6_12, w6_13, w6_14, w6_15, w6_16, w6_17, w6_18, w6_19, w6_20, w6_21, w6_22, w6_23, w6_24, w6_25, w6_26, w6_27, w6_28, w6_29]

noncomputable def ws7 : List (List Nat) :=
  [w7_0, w7_1, w7_2, w7_3, w7_4, w7_5, w7_6, w7_7, w7_8, w7_9, w7_10, w7_11, w7_12, w7_13, w7_14, w7_15, w7_16, w7_17, w7_18, w7_19, w7_20, w7_21, w7_22, w7_23, w7_24, w7_25, w7_26, w7_27, w7_28, w7_29]

noncomputable def ws8 : List (List Nat) :=
  [w8_0, w8_1, w8_2, w8_3, w8_4, w8_5, w8_6, w8_7, w8_8, w8_9, w8_10, w8_11, w8_12, w8_13, w8_14, w8_15, w8_16, w8_17, w8_18, w8_19, w8_20, w8_21, w8_22, w8_23, w8_24, w8_25, w8_26, w8_27, w8_28, w8_29]

noncomputable def witnesses (b t : Nat) : List Nat :=
  ([ws0, ws1, ws2, ws3, ws4, ws5, ws6, ws7, ws8].getD b []).getD t []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem good0 :
    (List.range 30).all (fun t => (witnesses 0 t).all wheelWitnessCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem good1 :
    (List.range 30).all (fun t => (witnesses 1 t).all wheelWitnessCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem good2 :
    (List.range 30).all (fun t => (witnesses 2 t).all wheelWitnessCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem good3 :
    (List.range 30).all (fun t => (witnesses 3 t).all wheelWitnessCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem good4 :
    (List.range 30).all (fun t => (witnesses 4 t).all wheelWitnessCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem good5 :
    (List.range 30).all (fun t => (witnesses 5 t).all wheelWitnessCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem good6 :
    (List.range 30).all (fun t => (witnesses 6 t).all wheelWitnessCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem good7 :
    (List.range 30).all (fun t => (witnesses 7 t).all wheelWitnessCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem good8 :
    (List.range 30).all (fun t => (witnesses 8 t).all wheelWitnessCheck) = true := by
  decide +kernel

theorem allWitnessesGood : ∀ b : Nat, b < 9 → ∀ t : Nat, t < 30 →
    (witnesses b t).all wheelWitnessCheck = true := by
  intro b hb t ht
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
  rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp good0 t (List.mem_range.mpr ht)
  · exact List.all_eq_true.mp good1 t (List.mem_range.mpr ht)
  · exact List.all_eq_true.mp good2 t (List.mem_range.mpr ht)
  · exact List.all_eq_true.mp good3 t (List.mem_range.mpr ht)
  · exact List.all_eq_true.mp good4 t (List.mem_range.mpr ht)
  · exact List.all_eq_true.mp good5 t (List.mem_range.mpr ht)
  · exact List.all_eq_true.mp good6 t (List.mem_range.mpr ht)
  · exact List.all_eq_true.mp good7 t (List.mem_range.mpr ht)
  · exact List.all_eq_true.mp good8 t (List.mem_range.mpr ht)

noncomputable def c0_1 : Nat :=
  dsimp% [P8WheelData.b1]
    (Nat.land (Nat.shiftRight P8WheelData.b1 833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e0_1 : c0_1 = (P8WheelData.b1 >>> 833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c0_7 : Nat :=
  dsimp% [P8WheelData.b7]
    (Nat.land (Nat.shiftRight P8WheelData.b7 833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e0_7 : c0_7 = (P8WheelData.b7 >>> 833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c0_11 : Nat :=
  dsimp% [P8WheelData.b11]
    (Nat.land (Nat.shiftRight P8WheelData.b11 833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e0_11 : c0_11 = (P8WheelData.b11 >>> 833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c0_13 : Nat :=
  dsimp% [P8WheelData.b13]
    (Nat.land (Nat.shiftRight P8WheelData.b13 833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e0_13 : c0_13 = (P8WheelData.b13 >>> 833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c0_17 : Nat :=
  dsimp% [P8WheelData.b17]
    (Nat.land (Nat.shiftRight P8WheelData.b17 833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e0_17 : c0_17 = (P8WheelData.b17 >>> 833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c0_19 : Nat :=
  dsimp% [P8WheelData.b19]
    (Nat.land (Nat.shiftRight P8WheelData.b19 833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e0_19 : c0_19 = (P8WheelData.b19 >>> 833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c0_23 : Nat :=
  dsimp% [P8WheelData.b23]
    (Nat.land (Nat.shiftRight P8WheelData.b23 833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e0_23 : c0_23 = (P8WheelData.b23 >>> 833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c0_29 : Nat :=
  dsimp% [P8WheelData.b29]
    (Nat.land (Nat.shiftRight P8WheelData.b29 833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e0_29 : c0_29 = (P8WheelData.b29 >>> 833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def localRows0 : Nat → Nat :=
  wheelRowSelect c0_1 c0_7 c0_11 c0_13 c0_17 c0_19 c0_23 c0_29

theorem localRows0_sound :
    WheelRowsSound (30000 + 30 * (833 + 4000000 * 0)) localRows0 := by
  exact wheelRowSelect_crop_sound
    (base := 30000) (start := 833) (width := 4003000)
    (a1 := P8WheelData.b1) (a7 := P8WheelData.b7) (a11 := P8WheelData.b11) (a13 := P8WheelData.b13) (a17 := P8WheelData.b17) (a19 := P8WheelData.b19) (a23 := P8WheelData.b23) (a29 := P8WheelData.b29)
    P8WheelPrimeCertificate.rows_prime
    e0_1 e0_7 e0_11 e0_13 e0_17 e0_19 e0_23 e0_29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_0 :
    {_token : Nat // wheelCoverageCheck localRows0 0 4000000 (witnesses 0 0) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_1 :
    {_token : Nat // wheelCoverageCheck localRows0 1 4000000 (witnesses 0 1) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_2 :
    {_token : Nat // wheelCoverageCheck localRows0 2 4000000 (witnesses 0 2) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_3 :
    {_token : Nat // wheelCoverageCheck localRows0 3 4000000 (witnesses 0 3) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_4 :
    {_token : Nat // wheelCoverageCheck localRows0 4 4000000 (witnesses 0 4) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_5 :
    {_token : Nat // wheelCoverageCheck localRows0 5 4000000 (witnesses 0 5) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_6 :
    {_token : Nat // wheelCoverageCheck localRows0 6 4000000 (witnesses 0 6) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_7 :
    {_token : Nat // wheelCoverageCheck localRows0 7 4000000 (witnesses 0 7) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_8 :
    {_token : Nat // wheelCoverageCheck localRows0 8 4000000 (witnesses 0 8) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_9 :
    {_token : Nat // wheelCoverageCheck localRows0 9 4000000 (witnesses 0 9) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_10 :
    {_token : Nat // wheelCoverageCheck localRows0 10 4000000 (witnesses 0 10) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_11 :
    {_token : Nat // wheelCoverageCheck localRows0 11 4000000 (witnesses 0 11) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_12 :
    {_token : Nat // wheelCoverageCheck localRows0 12 4000000 (witnesses 0 12) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_13 :
    {_token : Nat // wheelCoverageCheck localRows0 13 4000000 (witnesses 0 13) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_14 :
    {_token : Nat // wheelCoverageCheck localRows0 14 4000000 (witnesses 0 14) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_15 :
    {_token : Nat // wheelCoverageCheck localRows0 15 4000000 (witnesses 0 15) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_16 :
    {_token : Nat // wheelCoverageCheck localRows0 16 4000000 (witnesses 0 16) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_17 :
    {_token : Nat // wheelCoverageCheck localRows0 17 4000000 (witnesses 0 17) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_18 :
    {_token : Nat // wheelCoverageCheck localRows0 18 4000000 (witnesses 0 18) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_19 :
    {_token : Nat // wheelCoverageCheck localRows0 19 4000000 (witnesses 0 19) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_20 :
    {_token : Nat // wheelCoverageCheck localRows0 20 4000000 (witnesses 0 20) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_21 :
    {_token : Nat // wheelCoverageCheck localRows0 21 4000000 (witnesses 0 21) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_22 :
    {_token : Nat // wheelCoverageCheck localRows0 22 4000000 (witnesses 0 22) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_23 :
    {_token : Nat // wheelCoverageCheck localRows0 23 4000000 (witnesses 0 23) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_24 :
    {_token : Nat // wheelCoverageCheck localRows0 24 4000000 (witnesses 0 24) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_25 :
    {_token : Nat // wheelCoverageCheck localRows0 25 4000000 (witnesses 0 25) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_26 :
    {_token : Nat // wheelCoverageCheck localRows0 26 4000000 (witnesses 0 26) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_27 :
    {_token : Nat // wheelCoverageCheck localRows0 27 4000000 (witnesses 0 27) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_28 :
    {_token : Nat // wheelCoverageCheck localRows0 28 4000000 (witnesses 0 28) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked0_29 :
    {_token : Nat // wheelCoverageCheck localRows0 29 4000000 (witnesses 0 29) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

theorem block0_checked :
    wheelBlockCoverageCheck localRows0 (wheelLocalWidth 33330001 4000000 0)
      (fun t => witnesses 0 t) = true := by
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].all (fun t => wheelCoverageCheck localRows0 t 4000000 (witnesses 0 t))) = true
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨checked0_0.2, checked0_1.2, checked0_2.2, checked0_3.2, checked0_4.2, checked0_5.2, checked0_6.2, checked0_7.2, checked0_8.2, checked0_9.2, checked0_10.2, checked0_11.2, checked0_12.2, checked0_13.2, checked0_14.2, checked0_15.2, checked0_16.2, checked0_17.2, checked0_18.2, checked0_19.2, checked0_20.2, checked0_21.2, checked0_22.2, checked0_23.2, checked0_24.2, checked0_25.2, checked0_26.2, checked0_27.2, checked0_28.2, checked0_29.2, True.intro⟩

noncomputable def c1_1 : Nat :=
  dsimp% [P8WheelData.b1]
    (Nat.land (Nat.shiftRight P8WheelData.b1 4000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e1_1 : c1_1 = (P8WheelData.b1 >>> 4000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c1_7 : Nat :=
  dsimp% [P8WheelData.b7]
    (Nat.land (Nat.shiftRight P8WheelData.b7 4000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e1_7 : c1_7 = (P8WheelData.b7 >>> 4000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c1_11 : Nat :=
  dsimp% [P8WheelData.b11]
    (Nat.land (Nat.shiftRight P8WheelData.b11 4000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e1_11 : c1_11 = (P8WheelData.b11 >>> 4000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c1_13 : Nat :=
  dsimp% [P8WheelData.b13]
    (Nat.land (Nat.shiftRight P8WheelData.b13 4000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e1_13 : c1_13 = (P8WheelData.b13 >>> 4000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c1_17 : Nat :=
  dsimp% [P8WheelData.b17]
    (Nat.land (Nat.shiftRight P8WheelData.b17 4000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e1_17 : c1_17 = (P8WheelData.b17 >>> 4000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c1_19 : Nat :=
  dsimp% [P8WheelData.b19]
    (Nat.land (Nat.shiftRight P8WheelData.b19 4000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e1_19 : c1_19 = (P8WheelData.b19 >>> 4000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c1_23 : Nat :=
  dsimp% [P8WheelData.b23]
    (Nat.land (Nat.shiftRight P8WheelData.b23 4000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e1_23 : c1_23 = (P8WheelData.b23 >>> 4000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c1_29 : Nat :=
  dsimp% [P8WheelData.b29]
    (Nat.land (Nat.shiftRight P8WheelData.b29 4000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e1_29 : c1_29 = (P8WheelData.b29 >>> 4000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def localRows1 : Nat → Nat :=
  wheelRowSelect c1_1 c1_7 c1_11 c1_13 c1_17 c1_19 c1_23 c1_29

theorem localRows1_sound :
    WheelRowsSound (30000 + 30 * (833 + 4000000 * 1)) localRows1 := by
  exact wheelRowSelect_crop_sound
    (base := 30000) (start := 4000833) (width := 4003000)
    (a1 := P8WheelData.b1) (a7 := P8WheelData.b7) (a11 := P8WheelData.b11) (a13 := P8WheelData.b13) (a17 := P8WheelData.b17) (a19 := P8WheelData.b19) (a23 := P8WheelData.b23) (a29 := P8WheelData.b29)
    P8WheelPrimeCertificate.rows_prime
    e1_1 e1_7 e1_11 e1_13 e1_17 e1_19 e1_23 e1_29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_0 :
    {_token : Nat // wheelCoverageCheck localRows1 0 4000000 (witnesses 1 0) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_1 :
    {_token : Nat // wheelCoverageCheck localRows1 1 4000000 (witnesses 1 1) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_2 :
    {_token : Nat // wheelCoverageCheck localRows1 2 4000000 (witnesses 1 2) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_3 :
    {_token : Nat // wheelCoverageCheck localRows1 3 4000000 (witnesses 1 3) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_4 :
    {_token : Nat // wheelCoverageCheck localRows1 4 4000000 (witnesses 1 4) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_5 :
    {_token : Nat // wheelCoverageCheck localRows1 5 4000000 (witnesses 1 5) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_6 :
    {_token : Nat // wheelCoverageCheck localRows1 6 4000000 (witnesses 1 6) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_7 :
    {_token : Nat // wheelCoverageCheck localRows1 7 4000000 (witnesses 1 7) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_8 :
    {_token : Nat // wheelCoverageCheck localRows1 8 4000000 (witnesses 1 8) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_9 :
    {_token : Nat // wheelCoverageCheck localRows1 9 4000000 (witnesses 1 9) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_10 :
    {_token : Nat // wheelCoverageCheck localRows1 10 4000000 (witnesses 1 10) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_11 :
    {_token : Nat // wheelCoverageCheck localRows1 11 4000000 (witnesses 1 11) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_12 :
    {_token : Nat // wheelCoverageCheck localRows1 12 4000000 (witnesses 1 12) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_13 :
    {_token : Nat // wheelCoverageCheck localRows1 13 4000000 (witnesses 1 13) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_14 :
    {_token : Nat // wheelCoverageCheck localRows1 14 4000000 (witnesses 1 14) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_15 :
    {_token : Nat // wheelCoverageCheck localRows1 15 4000000 (witnesses 1 15) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_16 :
    {_token : Nat // wheelCoverageCheck localRows1 16 4000000 (witnesses 1 16) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_17 :
    {_token : Nat // wheelCoverageCheck localRows1 17 4000000 (witnesses 1 17) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_18 :
    {_token : Nat // wheelCoverageCheck localRows1 18 4000000 (witnesses 1 18) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_19 :
    {_token : Nat // wheelCoverageCheck localRows1 19 4000000 (witnesses 1 19) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_20 :
    {_token : Nat // wheelCoverageCheck localRows1 20 4000000 (witnesses 1 20) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_21 :
    {_token : Nat // wheelCoverageCheck localRows1 21 4000000 (witnesses 1 21) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_22 :
    {_token : Nat // wheelCoverageCheck localRows1 22 4000000 (witnesses 1 22) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_23 :
    {_token : Nat // wheelCoverageCheck localRows1 23 4000000 (witnesses 1 23) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_24 :
    {_token : Nat // wheelCoverageCheck localRows1 24 4000000 (witnesses 1 24) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_25 :
    {_token : Nat // wheelCoverageCheck localRows1 25 4000000 (witnesses 1 25) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_26 :
    {_token : Nat // wheelCoverageCheck localRows1 26 4000000 (witnesses 1 26) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_27 :
    {_token : Nat // wheelCoverageCheck localRows1 27 4000000 (witnesses 1 27) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_28 :
    {_token : Nat // wheelCoverageCheck localRows1 28 4000000 (witnesses 1 28) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked1_29 :
    {_token : Nat // wheelCoverageCheck localRows1 29 4000000 (witnesses 1 29) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

theorem block1_checked :
    wheelBlockCoverageCheck localRows1 (wheelLocalWidth 33330001 4000000 1)
      (fun t => witnesses 1 t) = true := by
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].all (fun t => wheelCoverageCheck localRows1 t 4000000 (witnesses 1 t))) = true
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨checked1_0.2, checked1_1.2, checked1_2.2, checked1_3.2, checked1_4.2, checked1_5.2, checked1_6.2, checked1_7.2, checked1_8.2, checked1_9.2, checked1_10.2, checked1_11.2, checked1_12.2, checked1_13.2, checked1_14.2, checked1_15.2, checked1_16.2, checked1_17.2, checked1_18.2, checked1_19.2, checked1_20.2, checked1_21.2, checked1_22.2, checked1_23.2, checked1_24.2, checked1_25.2, checked1_26.2, checked1_27.2, checked1_28.2, checked1_29.2, True.intro⟩

noncomputable def c2_1 : Nat :=
  dsimp% [P8WheelData.b1]
    (Nat.land (Nat.shiftRight P8WheelData.b1 8000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e2_1 : c2_1 = (P8WheelData.b1 >>> 8000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c2_7 : Nat :=
  dsimp% [P8WheelData.b7]
    (Nat.land (Nat.shiftRight P8WheelData.b7 8000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e2_7 : c2_7 = (P8WheelData.b7 >>> 8000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c2_11 : Nat :=
  dsimp% [P8WheelData.b11]
    (Nat.land (Nat.shiftRight P8WheelData.b11 8000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e2_11 : c2_11 = (P8WheelData.b11 >>> 8000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c2_13 : Nat :=
  dsimp% [P8WheelData.b13]
    (Nat.land (Nat.shiftRight P8WheelData.b13 8000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e2_13 : c2_13 = (P8WheelData.b13 >>> 8000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c2_17 : Nat :=
  dsimp% [P8WheelData.b17]
    (Nat.land (Nat.shiftRight P8WheelData.b17 8000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e2_17 : c2_17 = (P8WheelData.b17 >>> 8000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c2_19 : Nat :=
  dsimp% [P8WheelData.b19]
    (Nat.land (Nat.shiftRight P8WheelData.b19 8000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e2_19 : c2_19 = (P8WheelData.b19 >>> 8000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c2_23 : Nat :=
  dsimp% [P8WheelData.b23]
    (Nat.land (Nat.shiftRight P8WheelData.b23 8000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e2_23 : c2_23 = (P8WheelData.b23 >>> 8000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c2_29 : Nat :=
  dsimp% [P8WheelData.b29]
    (Nat.land (Nat.shiftRight P8WheelData.b29 8000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e2_29 : c2_29 = (P8WheelData.b29 >>> 8000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def localRows2 : Nat → Nat :=
  wheelRowSelect c2_1 c2_7 c2_11 c2_13 c2_17 c2_19 c2_23 c2_29

theorem localRows2_sound :
    WheelRowsSound (30000 + 30 * (833 + 4000000 * 2)) localRows2 := by
  exact wheelRowSelect_crop_sound
    (base := 30000) (start := 8000833) (width := 4003000)
    (a1 := P8WheelData.b1) (a7 := P8WheelData.b7) (a11 := P8WheelData.b11) (a13 := P8WheelData.b13) (a17 := P8WheelData.b17) (a19 := P8WheelData.b19) (a23 := P8WheelData.b23) (a29 := P8WheelData.b29)
    P8WheelPrimeCertificate.rows_prime
    e2_1 e2_7 e2_11 e2_13 e2_17 e2_19 e2_23 e2_29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_0 :
    {_token : Nat // wheelCoverageCheck localRows2 0 4000000 (witnesses 2 0) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_1 :
    {_token : Nat // wheelCoverageCheck localRows2 1 4000000 (witnesses 2 1) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_2 :
    {_token : Nat // wheelCoverageCheck localRows2 2 4000000 (witnesses 2 2) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_3 :
    {_token : Nat // wheelCoverageCheck localRows2 3 4000000 (witnesses 2 3) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_4 :
    {_token : Nat // wheelCoverageCheck localRows2 4 4000000 (witnesses 2 4) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_5 :
    {_token : Nat // wheelCoverageCheck localRows2 5 4000000 (witnesses 2 5) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_6 :
    {_token : Nat // wheelCoverageCheck localRows2 6 4000000 (witnesses 2 6) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_7 :
    {_token : Nat // wheelCoverageCheck localRows2 7 4000000 (witnesses 2 7) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_8 :
    {_token : Nat // wheelCoverageCheck localRows2 8 4000000 (witnesses 2 8) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_9 :
    {_token : Nat // wheelCoverageCheck localRows2 9 4000000 (witnesses 2 9) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_10 :
    {_token : Nat // wheelCoverageCheck localRows2 10 4000000 (witnesses 2 10) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_11 :
    {_token : Nat // wheelCoverageCheck localRows2 11 4000000 (witnesses 2 11) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_12 :
    {_token : Nat // wheelCoverageCheck localRows2 12 4000000 (witnesses 2 12) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_13 :
    {_token : Nat // wheelCoverageCheck localRows2 13 4000000 (witnesses 2 13) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_14 :
    {_token : Nat // wheelCoverageCheck localRows2 14 4000000 (witnesses 2 14) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_15 :
    {_token : Nat // wheelCoverageCheck localRows2 15 4000000 (witnesses 2 15) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_16 :
    {_token : Nat // wheelCoverageCheck localRows2 16 4000000 (witnesses 2 16) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_17 :
    {_token : Nat // wheelCoverageCheck localRows2 17 4000000 (witnesses 2 17) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_18 :
    {_token : Nat // wheelCoverageCheck localRows2 18 4000000 (witnesses 2 18) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_19 :
    {_token : Nat // wheelCoverageCheck localRows2 19 4000000 (witnesses 2 19) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_20 :
    {_token : Nat // wheelCoverageCheck localRows2 20 4000000 (witnesses 2 20) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_21 :
    {_token : Nat // wheelCoverageCheck localRows2 21 4000000 (witnesses 2 21) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_22 :
    {_token : Nat // wheelCoverageCheck localRows2 22 4000000 (witnesses 2 22) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_23 :
    {_token : Nat // wheelCoverageCheck localRows2 23 4000000 (witnesses 2 23) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_24 :
    {_token : Nat // wheelCoverageCheck localRows2 24 4000000 (witnesses 2 24) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_25 :
    {_token : Nat // wheelCoverageCheck localRows2 25 4000000 (witnesses 2 25) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_26 :
    {_token : Nat // wheelCoverageCheck localRows2 26 4000000 (witnesses 2 26) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_27 :
    {_token : Nat // wheelCoverageCheck localRows2 27 4000000 (witnesses 2 27) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_28 :
    {_token : Nat // wheelCoverageCheck localRows2 28 4000000 (witnesses 2 28) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked2_29 :
    {_token : Nat // wheelCoverageCheck localRows2 29 4000000 (witnesses 2 29) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

theorem block2_checked :
    wheelBlockCoverageCheck localRows2 (wheelLocalWidth 33330001 4000000 2)
      (fun t => witnesses 2 t) = true := by
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].all (fun t => wheelCoverageCheck localRows2 t 4000000 (witnesses 2 t))) = true
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨checked2_0.2, checked2_1.2, checked2_2.2, checked2_3.2, checked2_4.2, checked2_5.2, checked2_6.2, checked2_7.2, checked2_8.2, checked2_9.2, checked2_10.2, checked2_11.2, checked2_12.2, checked2_13.2, checked2_14.2, checked2_15.2, checked2_16.2, checked2_17.2, checked2_18.2, checked2_19.2, checked2_20.2, checked2_21.2, checked2_22.2, checked2_23.2, checked2_24.2, checked2_25.2, checked2_26.2, checked2_27.2, checked2_28.2, checked2_29.2, True.intro⟩

noncomputable def c3_1 : Nat :=
  dsimp% [P8WheelData.b1]
    (Nat.land (Nat.shiftRight P8WheelData.b1 12000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e3_1 : c3_1 = (P8WheelData.b1 >>> 12000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c3_7 : Nat :=
  dsimp% [P8WheelData.b7]
    (Nat.land (Nat.shiftRight P8WheelData.b7 12000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e3_7 : c3_7 = (P8WheelData.b7 >>> 12000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c3_11 : Nat :=
  dsimp% [P8WheelData.b11]
    (Nat.land (Nat.shiftRight P8WheelData.b11 12000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e3_11 : c3_11 = (P8WheelData.b11 >>> 12000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c3_13 : Nat :=
  dsimp% [P8WheelData.b13]
    (Nat.land (Nat.shiftRight P8WheelData.b13 12000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e3_13 : c3_13 = (P8WheelData.b13 >>> 12000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c3_17 : Nat :=
  dsimp% [P8WheelData.b17]
    (Nat.land (Nat.shiftRight P8WheelData.b17 12000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e3_17 : c3_17 = (P8WheelData.b17 >>> 12000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c3_19 : Nat :=
  dsimp% [P8WheelData.b19]
    (Nat.land (Nat.shiftRight P8WheelData.b19 12000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e3_19 : c3_19 = (P8WheelData.b19 >>> 12000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c3_23 : Nat :=
  dsimp% [P8WheelData.b23]
    (Nat.land (Nat.shiftRight P8WheelData.b23 12000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e3_23 : c3_23 = (P8WheelData.b23 >>> 12000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c3_29 : Nat :=
  dsimp% [P8WheelData.b29]
    (Nat.land (Nat.shiftRight P8WheelData.b29 12000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e3_29 : c3_29 = (P8WheelData.b29 >>> 12000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def localRows3 : Nat → Nat :=
  wheelRowSelect c3_1 c3_7 c3_11 c3_13 c3_17 c3_19 c3_23 c3_29

theorem localRows3_sound :
    WheelRowsSound (30000 + 30 * (833 + 4000000 * 3)) localRows3 := by
  exact wheelRowSelect_crop_sound
    (base := 30000) (start := 12000833) (width := 4003000)
    (a1 := P8WheelData.b1) (a7 := P8WheelData.b7) (a11 := P8WheelData.b11) (a13 := P8WheelData.b13) (a17 := P8WheelData.b17) (a19 := P8WheelData.b19) (a23 := P8WheelData.b23) (a29 := P8WheelData.b29)
    P8WheelPrimeCertificate.rows_prime
    e3_1 e3_7 e3_11 e3_13 e3_17 e3_19 e3_23 e3_29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_0 :
    {_token : Nat // wheelCoverageCheck localRows3 0 4000000 (witnesses 3 0) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_1 :
    {_token : Nat // wheelCoverageCheck localRows3 1 4000000 (witnesses 3 1) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_2 :
    {_token : Nat // wheelCoverageCheck localRows3 2 4000000 (witnesses 3 2) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_3 :
    {_token : Nat // wheelCoverageCheck localRows3 3 4000000 (witnesses 3 3) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_4 :
    {_token : Nat // wheelCoverageCheck localRows3 4 4000000 (witnesses 3 4) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_5 :
    {_token : Nat // wheelCoverageCheck localRows3 5 4000000 (witnesses 3 5) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_6 :
    {_token : Nat // wheelCoverageCheck localRows3 6 4000000 (witnesses 3 6) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_7 :
    {_token : Nat // wheelCoverageCheck localRows3 7 4000000 (witnesses 3 7) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_8 :
    {_token : Nat // wheelCoverageCheck localRows3 8 4000000 (witnesses 3 8) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_9 :
    {_token : Nat // wheelCoverageCheck localRows3 9 4000000 (witnesses 3 9) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_10 :
    {_token : Nat // wheelCoverageCheck localRows3 10 4000000 (witnesses 3 10) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_11 :
    {_token : Nat // wheelCoverageCheck localRows3 11 4000000 (witnesses 3 11) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_12 :
    {_token : Nat // wheelCoverageCheck localRows3 12 4000000 (witnesses 3 12) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_13 :
    {_token : Nat // wheelCoverageCheck localRows3 13 4000000 (witnesses 3 13) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_14 :
    {_token : Nat // wheelCoverageCheck localRows3 14 4000000 (witnesses 3 14) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_15 :
    {_token : Nat // wheelCoverageCheck localRows3 15 4000000 (witnesses 3 15) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_16 :
    {_token : Nat // wheelCoverageCheck localRows3 16 4000000 (witnesses 3 16) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_17 :
    {_token : Nat // wheelCoverageCheck localRows3 17 4000000 (witnesses 3 17) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_18 :
    {_token : Nat // wheelCoverageCheck localRows3 18 4000000 (witnesses 3 18) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_19 :
    {_token : Nat // wheelCoverageCheck localRows3 19 4000000 (witnesses 3 19) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_20 :
    {_token : Nat // wheelCoverageCheck localRows3 20 4000000 (witnesses 3 20) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_21 :
    {_token : Nat // wheelCoverageCheck localRows3 21 4000000 (witnesses 3 21) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_22 :
    {_token : Nat // wheelCoverageCheck localRows3 22 4000000 (witnesses 3 22) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_23 :
    {_token : Nat // wheelCoverageCheck localRows3 23 4000000 (witnesses 3 23) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_24 :
    {_token : Nat // wheelCoverageCheck localRows3 24 4000000 (witnesses 3 24) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_25 :
    {_token : Nat // wheelCoverageCheck localRows3 25 4000000 (witnesses 3 25) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_26 :
    {_token : Nat // wheelCoverageCheck localRows3 26 4000000 (witnesses 3 26) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_27 :
    {_token : Nat // wheelCoverageCheck localRows3 27 4000000 (witnesses 3 27) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_28 :
    {_token : Nat // wheelCoverageCheck localRows3 28 4000000 (witnesses 3 28) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked3_29 :
    {_token : Nat // wheelCoverageCheck localRows3 29 4000000 (witnesses 3 29) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

theorem block3_checked :
    wheelBlockCoverageCheck localRows3 (wheelLocalWidth 33330001 4000000 3)
      (fun t => witnesses 3 t) = true := by
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].all (fun t => wheelCoverageCheck localRows3 t 4000000 (witnesses 3 t))) = true
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨checked3_0.2, checked3_1.2, checked3_2.2, checked3_3.2, checked3_4.2, checked3_5.2, checked3_6.2, checked3_7.2, checked3_8.2, checked3_9.2, checked3_10.2, checked3_11.2, checked3_12.2, checked3_13.2, checked3_14.2, checked3_15.2, checked3_16.2, checked3_17.2, checked3_18.2, checked3_19.2, checked3_20.2, checked3_21.2, checked3_22.2, checked3_23.2, checked3_24.2, checked3_25.2, checked3_26.2, checked3_27.2, checked3_28.2, checked3_29.2, True.intro⟩

noncomputable def c4_1 : Nat :=
  dsimp% [P8WheelData.b1]
    (Nat.land (Nat.shiftRight P8WheelData.b1 16000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e4_1 : c4_1 = (P8WheelData.b1 >>> 16000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c4_7 : Nat :=
  dsimp% [P8WheelData.b7]
    (Nat.land (Nat.shiftRight P8WheelData.b7 16000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e4_7 : c4_7 = (P8WheelData.b7 >>> 16000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c4_11 : Nat :=
  dsimp% [P8WheelData.b11]
    (Nat.land (Nat.shiftRight P8WheelData.b11 16000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e4_11 : c4_11 = (P8WheelData.b11 >>> 16000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c4_13 : Nat :=
  dsimp% [P8WheelData.b13]
    (Nat.land (Nat.shiftRight P8WheelData.b13 16000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e4_13 : c4_13 = (P8WheelData.b13 >>> 16000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c4_17 : Nat :=
  dsimp% [P8WheelData.b17]
    (Nat.land (Nat.shiftRight P8WheelData.b17 16000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e4_17 : c4_17 = (P8WheelData.b17 >>> 16000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c4_19 : Nat :=
  dsimp% [P8WheelData.b19]
    (Nat.land (Nat.shiftRight P8WheelData.b19 16000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e4_19 : c4_19 = (P8WheelData.b19 >>> 16000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c4_23 : Nat :=
  dsimp% [P8WheelData.b23]
    (Nat.land (Nat.shiftRight P8WheelData.b23 16000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e4_23 : c4_23 = (P8WheelData.b23 >>> 16000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c4_29 : Nat :=
  dsimp% [P8WheelData.b29]
    (Nat.land (Nat.shiftRight P8WheelData.b29 16000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e4_29 : c4_29 = (P8WheelData.b29 >>> 16000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def localRows4 : Nat → Nat :=
  wheelRowSelect c4_1 c4_7 c4_11 c4_13 c4_17 c4_19 c4_23 c4_29

theorem localRows4_sound :
    WheelRowsSound (30000 + 30 * (833 + 4000000 * 4)) localRows4 := by
  exact wheelRowSelect_crop_sound
    (base := 30000) (start := 16000833) (width := 4003000)
    (a1 := P8WheelData.b1) (a7 := P8WheelData.b7) (a11 := P8WheelData.b11) (a13 := P8WheelData.b13) (a17 := P8WheelData.b17) (a19 := P8WheelData.b19) (a23 := P8WheelData.b23) (a29 := P8WheelData.b29)
    P8WheelPrimeCertificate.rows_prime
    e4_1 e4_7 e4_11 e4_13 e4_17 e4_19 e4_23 e4_29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_0 :
    {_token : Nat // wheelCoverageCheck localRows4 0 4000000 (witnesses 4 0) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_1 :
    {_token : Nat // wheelCoverageCheck localRows4 1 4000000 (witnesses 4 1) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_2 :
    {_token : Nat // wheelCoverageCheck localRows4 2 4000000 (witnesses 4 2) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_3 :
    {_token : Nat // wheelCoverageCheck localRows4 3 4000000 (witnesses 4 3) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_4 :
    {_token : Nat // wheelCoverageCheck localRows4 4 4000000 (witnesses 4 4) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_5 :
    {_token : Nat // wheelCoverageCheck localRows4 5 4000000 (witnesses 4 5) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_6 :
    {_token : Nat // wheelCoverageCheck localRows4 6 4000000 (witnesses 4 6) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_7 :
    {_token : Nat // wheelCoverageCheck localRows4 7 4000000 (witnesses 4 7) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_8 :
    {_token : Nat // wheelCoverageCheck localRows4 8 4000000 (witnesses 4 8) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_9 :
    {_token : Nat // wheelCoverageCheck localRows4 9 4000000 (witnesses 4 9) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_10 :
    {_token : Nat // wheelCoverageCheck localRows4 10 4000000 (witnesses 4 10) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_11 :
    {_token : Nat // wheelCoverageCheck localRows4 11 4000000 (witnesses 4 11) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_12 :
    {_token : Nat // wheelCoverageCheck localRows4 12 4000000 (witnesses 4 12) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_13 :
    {_token : Nat // wheelCoverageCheck localRows4 13 4000000 (witnesses 4 13) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_14 :
    {_token : Nat // wheelCoverageCheck localRows4 14 4000000 (witnesses 4 14) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_15 :
    {_token : Nat // wheelCoverageCheck localRows4 15 4000000 (witnesses 4 15) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_16 :
    {_token : Nat // wheelCoverageCheck localRows4 16 4000000 (witnesses 4 16) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_17 :
    {_token : Nat // wheelCoverageCheck localRows4 17 4000000 (witnesses 4 17) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_18 :
    {_token : Nat // wheelCoverageCheck localRows4 18 4000000 (witnesses 4 18) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_19 :
    {_token : Nat // wheelCoverageCheck localRows4 19 4000000 (witnesses 4 19) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_20 :
    {_token : Nat // wheelCoverageCheck localRows4 20 4000000 (witnesses 4 20) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_21 :
    {_token : Nat // wheelCoverageCheck localRows4 21 4000000 (witnesses 4 21) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_22 :
    {_token : Nat // wheelCoverageCheck localRows4 22 4000000 (witnesses 4 22) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_23 :
    {_token : Nat // wheelCoverageCheck localRows4 23 4000000 (witnesses 4 23) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_24 :
    {_token : Nat // wheelCoverageCheck localRows4 24 4000000 (witnesses 4 24) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_25 :
    {_token : Nat // wheelCoverageCheck localRows4 25 4000000 (witnesses 4 25) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_26 :
    {_token : Nat // wheelCoverageCheck localRows4 26 4000000 (witnesses 4 26) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_27 :
    {_token : Nat // wheelCoverageCheck localRows4 27 4000000 (witnesses 4 27) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_28 :
    {_token : Nat // wheelCoverageCheck localRows4 28 4000000 (witnesses 4 28) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked4_29 :
    {_token : Nat // wheelCoverageCheck localRows4 29 4000000 (witnesses 4 29) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

theorem block4_checked :
    wheelBlockCoverageCheck localRows4 (wheelLocalWidth 33330001 4000000 4)
      (fun t => witnesses 4 t) = true := by
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].all (fun t => wheelCoverageCheck localRows4 t 4000000 (witnesses 4 t))) = true
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨checked4_0.2, checked4_1.2, checked4_2.2, checked4_3.2, checked4_4.2, checked4_5.2, checked4_6.2, checked4_7.2, checked4_8.2, checked4_9.2, checked4_10.2, checked4_11.2, checked4_12.2, checked4_13.2, checked4_14.2, checked4_15.2, checked4_16.2, checked4_17.2, checked4_18.2, checked4_19.2, checked4_20.2, checked4_21.2, checked4_22.2, checked4_23.2, checked4_24.2, checked4_25.2, checked4_26.2, checked4_27.2, checked4_28.2, checked4_29.2, True.intro⟩

noncomputable def c5_1 : Nat :=
  dsimp% [P8WheelData.b1]
    (Nat.land (Nat.shiftRight P8WheelData.b1 20000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e5_1 : c5_1 = (P8WheelData.b1 >>> 20000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c5_7 : Nat :=
  dsimp% [P8WheelData.b7]
    (Nat.land (Nat.shiftRight P8WheelData.b7 20000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e5_7 : c5_7 = (P8WheelData.b7 >>> 20000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c5_11 : Nat :=
  dsimp% [P8WheelData.b11]
    (Nat.land (Nat.shiftRight P8WheelData.b11 20000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e5_11 : c5_11 = (P8WheelData.b11 >>> 20000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c5_13 : Nat :=
  dsimp% [P8WheelData.b13]
    (Nat.land (Nat.shiftRight P8WheelData.b13 20000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e5_13 : c5_13 = (P8WheelData.b13 >>> 20000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c5_17 : Nat :=
  dsimp% [P8WheelData.b17]
    (Nat.land (Nat.shiftRight P8WheelData.b17 20000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e5_17 : c5_17 = (P8WheelData.b17 >>> 20000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c5_19 : Nat :=
  dsimp% [P8WheelData.b19]
    (Nat.land (Nat.shiftRight P8WheelData.b19 20000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e5_19 : c5_19 = (P8WheelData.b19 >>> 20000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c5_23 : Nat :=
  dsimp% [P8WheelData.b23]
    (Nat.land (Nat.shiftRight P8WheelData.b23 20000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e5_23 : c5_23 = (P8WheelData.b23 >>> 20000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c5_29 : Nat :=
  dsimp% [P8WheelData.b29]
    (Nat.land (Nat.shiftRight P8WheelData.b29 20000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e5_29 : c5_29 = (P8WheelData.b29 >>> 20000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def localRows5 : Nat → Nat :=
  wheelRowSelect c5_1 c5_7 c5_11 c5_13 c5_17 c5_19 c5_23 c5_29

theorem localRows5_sound :
    WheelRowsSound (30000 + 30 * (833 + 4000000 * 5)) localRows5 := by
  exact wheelRowSelect_crop_sound
    (base := 30000) (start := 20000833) (width := 4003000)
    (a1 := P8WheelData.b1) (a7 := P8WheelData.b7) (a11 := P8WheelData.b11) (a13 := P8WheelData.b13) (a17 := P8WheelData.b17) (a19 := P8WheelData.b19) (a23 := P8WheelData.b23) (a29 := P8WheelData.b29)
    P8WheelPrimeCertificate.rows_prime
    e5_1 e5_7 e5_11 e5_13 e5_17 e5_19 e5_23 e5_29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_0 :
    {_token : Nat // wheelCoverageCheck localRows5 0 4000000 (witnesses 5 0) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_1 :
    {_token : Nat // wheelCoverageCheck localRows5 1 4000000 (witnesses 5 1) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_2 :
    {_token : Nat // wheelCoverageCheck localRows5 2 4000000 (witnesses 5 2) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_3 :
    {_token : Nat // wheelCoverageCheck localRows5 3 4000000 (witnesses 5 3) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_4 :
    {_token : Nat // wheelCoverageCheck localRows5 4 4000000 (witnesses 5 4) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_5 :
    {_token : Nat // wheelCoverageCheck localRows5 5 4000000 (witnesses 5 5) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_6 :
    {_token : Nat // wheelCoverageCheck localRows5 6 4000000 (witnesses 5 6) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_7 :
    {_token : Nat // wheelCoverageCheck localRows5 7 4000000 (witnesses 5 7) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_8 :
    {_token : Nat // wheelCoverageCheck localRows5 8 4000000 (witnesses 5 8) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_9 :
    {_token : Nat // wheelCoverageCheck localRows5 9 4000000 (witnesses 5 9) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_10 :
    {_token : Nat // wheelCoverageCheck localRows5 10 4000000 (witnesses 5 10) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_11 :
    {_token : Nat // wheelCoverageCheck localRows5 11 4000000 (witnesses 5 11) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_12 :
    {_token : Nat // wheelCoverageCheck localRows5 12 4000000 (witnesses 5 12) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_13 :
    {_token : Nat // wheelCoverageCheck localRows5 13 4000000 (witnesses 5 13) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_14 :
    {_token : Nat // wheelCoverageCheck localRows5 14 4000000 (witnesses 5 14) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_15 :
    {_token : Nat // wheelCoverageCheck localRows5 15 4000000 (witnesses 5 15) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_16 :
    {_token : Nat // wheelCoverageCheck localRows5 16 4000000 (witnesses 5 16) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_17 :
    {_token : Nat // wheelCoverageCheck localRows5 17 4000000 (witnesses 5 17) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_18 :
    {_token : Nat // wheelCoverageCheck localRows5 18 4000000 (witnesses 5 18) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_19 :
    {_token : Nat // wheelCoverageCheck localRows5 19 4000000 (witnesses 5 19) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_20 :
    {_token : Nat // wheelCoverageCheck localRows5 20 4000000 (witnesses 5 20) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_21 :
    {_token : Nat // wheelCoverageCheck localRows5 21 4000000 (witnesses 5 21) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_22 :
    {_token : Nat // wheelCoverageCheck localRows5 22 4000000 (witnesses 5 22) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_23 :
    {_token : Nat // wheelCoverageCheck localRows5 23 4000000 (witnesses 5 23) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_24 :
    {_token : Nat // wheelCoverageCheck localRows5 24 4000000 (witnesses 5 24) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_25 :
    {_token : Nat // wheelCoverageCheck localRows5 25 4000000 (witnesses 5 25) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_26 :
    {_token : Nat // wheelCoverageCheck localRows5 26 4000000 (witnesses 5 26) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_27 :
    {_token : Nat // wheelCoverageCheck localRows5 27 4000000 (witnesses 5 27) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_28 :
    {_token : Nat // wheelCoverageCheck localRows5 28 4000000 (witnesses 5 28) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked5_29 :
    {_token : Nat // wheelCoverageCheck localRows5 29 4000000 (witnesses 5 29) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

theorem block5_checked :
    wheelBlockCoverageCheck localRows5 (wheelLocalWidth 33330001 4000000 5)
      (fun t => witnesses 5 t) = true := by
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].all (fun t => wheelCoverageCheck localRows5 t 4000000 (witnesses 5 t))) = true
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨checked5_0.2, checked5_1.2, checked5_2.2, checked5_3.2, checked5_4.2, checked5_5.2, checked5_6.2, checked5_7.2, checked5_8.2, checked5_9.2, checked5_10.2, checked5_11.2, checked5_12.2, checked5_13.2, checked5_14.2, checked5_15.2, checked5_16.2, checked5_17.2, checked5_18.2, checked5_19.2, checked5_20.2, checked5_21.2, checked5_22.2, checked5_23.2, checked5_24.2, checked5_25.2, checked5_26.2, checked5_27.2, checked5_28.2, checked5_29.2, True.intro⟩

noncomputable def c6_1 : Nat :=
  dsimp% [P8WheelData.b1]
    (Nat.land (Nat.shiftRight P8WheelData.b1 24000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e6_1 : c6_1 = (P8WheelData.b1 >>> 24000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c6_7 : Nat :=
  dsimp% [P8WheelData.b7]
    (Nat.land (Nat.shiftRight P8WheelData.b7 24000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e6_7 : c6_7 = (P8WheelData.b7 >>> 24000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c6_11 : Nat :=
  dsimp% [P8WheelData.b11]
    (Nat.land (Nat.shiftRight P8WheelData.b11 24000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e6_11 : c6_11 = (P8WheelData.b11 >>> 24000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c6_13 : Nat :=
  dsimp% [P8WheelData.b13]
    (Nat.land (Nat.shiftRight P8WheelData.b13 24000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e6_13 : c6_13 = (P8WheelData.b13 >>> 24000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c6_17 : Nat :=
  dsimp% [P8WheelData.b17]
    (Nat.land (Nat.shiftRight P8WheelData.b17 24000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e6_17 : c6_17 = (P8WheelData.b17 >>> 24000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c6_19 : Nat :=
  dsimp% [P8WheelData.b19]
    (Nat.land (Nat.shiftRight P8WheelData.b19 24000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e6_19 : c6_19 = (P8WheelData.b19 >>> 24000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c6_23 : Nat :=
  dsimp% [P8WheelData.b23]
    (Nat.land (Nat.shiftRight P8WheelData.b23 24000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e6_23 : c6_23 = (P8WheelData.b23 >>> 24000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c6_29 : Nat :=
  dsimp% [P8WheelData.b29]
    (Nat.land (Nat.shiftRight P8WheelData.b29 24000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e6_29 : c6_29 = (P8WheelData.b29 >>> 24000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def localRows6 : Nat → Nat :=
  wheelRowSelect c6_1 c6_7 c6_11 c6_13 c6_17 c6_19 c6_23 c6_29

theorem localRows6_sound :
    WheelRowsSound (30000 + 30 * (833 + 4000000 * 6)) localRows6 := by
  exact wheelRowSelect_crop_sound
    (base := 30000) (start := 24000833) (width := 4003000)
    (a1 := P8WheelData.b1) (a7 := P8WheelData.b7) (a11 := P8WheelData.b11) (a13 := P8WheelData.b13) (a17 := P8WheelData.b17) (a19 := P8WheelData.b19) (a23 := P8WheelData.b23) (a29 := P8WheelData.b29)
    P8WheelPrimeCertificate.rows_prime
    e6_1 e6_7 e6_11 e6_13 e6_17 e6_19 e6_23 e6_29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_0 :
    {_token : Nat // wheelCoverageCheck localRows6 0 4000000 (witnesses 6 0) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_1 :
    {_token : Nat // wheelCoverageCheck localRows6 1 4000000 (witnesses 6 1) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_2 :
    {_token : Nat // wheelCoverageCheck localRows6 2 4000000 (witnesses 6 2) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_3 :
    {_token : Nat // wheelCoverageCheck localRows6 3 4000000 (witnesses 6 3) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_4 :
    {_token : Nat // wheelCoverageCheck localRows6 4 4000000 (witnesses 6 4) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_5 :
    {_token : Nat // wheelCoverageCheck localRows6 5 4000000 (witnesses 6 5) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_6 :
    {_token : Nat // wheelCoverageCheck localRows6 6 4000000 (witnesses 6 6) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_7 :
    {_token : Nat // wheelCoverageCheck localRows6 7 4000000 (witnesses 6 7) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_8 :
    {_token : Nat // wheelCoverageCheck localRows6 8 4000000 (witnesses 6 8) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_9 :
    {_token : Nat // wheelCoverageCheck localRows6 9 4000000 (witnesses 6 9) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_10 :
    {_token : Nat // wheelCoverageCheck localRows6 10 4000000 (witnesses 6 10) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_11 :
    {_token : Nat // wheelCoverageCheck localRows6 11 4000000 (witnesses 6 11) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_12 :
    {_token : Nat // wheelCoverageCheck localRows6 12 4000000 (witnesses 6 12) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_13 :
    {_token : Nat // wheelCoverageCheck localRows6 13 4000000 (witnesses 6 13) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_14 :
    {_token : Nat // wheelCoverageCheck localRows6 14 4000000 (witnesses 6 14) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_15 :
    {_token : Nat // wheelCoverageCheck localRows6 15 4000000 (witnesses 6 15) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_16 :
    {_token : Nat // wheelCoverageCheck localRows6 16 4000000 (witnesses 6 16) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_17 :
    {_token : Nat // wheelCoverageCheck localRows6 17 4000000 (witnesses 6 17) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_18 :
    {_token : Nat // wheelCoverageCheck localRows6 18 4000000 (witnesses 6 18) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_19 :
    {_token : Nat // wheelCoverageCheck localRows6 19 4000000 (witnesses 6 19) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_20 :
    {_token : Nat // wheelCoverageCheck localRows6 20 4000000 (witnesses 6 20) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_21 :
    {_token : Nat // wheelCoverageCheck localRows6 21 4000000 (witnesses 6 21) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_22 :
    {_token : Nat // wheelCoverageCheck localRows6 22 4000000 (witnesses 6 22) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_23 :
    {_token : Nat // wheelCoverageCheck localRows6 23 4000000 (witnesses 6 23) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_24 :
    {_token : Nat // wheelCoverageCheck localRows6 24 4000000 (witnesses 6 24) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_25 :
    {_token : Nat // wheelCoverageCheck localRows6 25 4000000 (witnesses 6 25) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_26 :
    {_token : Nat // wheelCoverageCheck localRows6 26 4000000 (witnesses 6 26) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_27 :
    {_token : Nat // wheelCoverageCheck localRows6 27 4000000 (witnesses 6 27) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_28 :
    {_token : Nat // wheelCoverageCheck localRows6 28 4000000 (witnesses 6 28) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked6_29 :
    {_token : Nat // wheelCoverageCheck localRows6 29 4000000 (witnesses 6 29) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

theorem block6_checked :
    wheelBlockCoverageCheck localRows6 (wheelLocalWidth 33330001 4000000 6)
      (fun t => witnesses 6 t) = true := by
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].all (fun t => wheelCoverageCheck localRows6 t 4000000 (witnesses 6 t))) = true
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨checked6_0.2, checked6_1.2, checked6_2.2, checked6_3.2, checked6_4.2, checked6_5.2, checked6_6.2, checked6_7.2, checked6_8.2, checked6_9.2, checked6_10.2, checked6_11.2, checked6_12.2, checked6_13.2, checked6_14.2, checked6_15.2, checked6_16.2, checked6_17.2, checked6_18.2, checked6_19.2, checked6_20.2, checked6_21.2, checked6_22.2, checked6_23.2, checked6_24.2, checked6_25.2, checked6_26.2, checked6_27.2, checked6_28.2, checked6_29.2, True.intro⟩

noncomputable def c7_1 : Nat :=
  dsimp% [P8WheelData.b1]
    (Nat.land (Nat.shiftRight P8WheelData.b1 28000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e7_1 : c7_1 = (P8WheelData.b1 >>> 28000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c7_7 : Nat :=
  dsimp% [P8WheelData.b7]
    (Nat.land (Nat.shiftRight P8WheelData.b7 28000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e7_7 : c7_7 = (P8WheelData.b7 >>> 28000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c7_11 : Nat :=
  dsimp% [P8WheelData.b11]
    (Nat.land (Nat.shiftRight P8WheelData.b11 28000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e7_11 : c7_11 = (P8WheelData.b11 >>> 28000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c7_13 : Nat :=
  dsimp% [P8WheelData.b13]
    (Nat.land (Nat.shiftRight P8WheelData.b13 28000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e7_13 : c7_13 = (P8WheelData.b13 >>> 28000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c7_17 : Nat :=
  dsimp% [P8WheelData.b17]
    (Nat.land (Nat.shiftRight P8WheelData.b17 28000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e7_17 : c7_17 = (P8WheelData.b17 >>> 28000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c7_19 : Nat :=
  dsimp% [P8WheelData.b19]
    (Nat.land (Nat.shiftRight P8WheelData.b19 28000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e7_19 : c7_19 = (P8WheelData.b19 >>> 28000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c7_23 : Nat :=
  dsimp% [P8WheelData.b23]
    (Nat.land (Nat.shiftRight P8WheelData.b23 28000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e7_23 : c7_23 = (P8WheelData.b23 >>> 28000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def c7_29 : Nat :=
  dsimp% [P8WheelData.b29]
    (Nat.land (Nat.shiftRight P8WheelData.b29 28000833) ((1 <<< 4003000) - 1))

set_option maxRecDepth 100000 in
theorem e7_29 : c7_29 = (P8WheelData.b29 >>> 28000833) &&& lowMask 4003000 := by
  decide +kernel

noncomputable def localRows7 : Nat → Nat :=
  wheelRowSelect c7_1 c7_7 c7_11 c7_13 c7_17 c7_19 c7_23 c7_29

theorem localRows7_sound :
    WheelRowsSound (30000 + 30 * (833 + 4000000 * 7)) localRows7 := by
  exact wheelRowSelect_crop_sound
    (base := 30000) (start := 28000833) (width := 4003000)
    (a1 := P8WheelData.b1) (a7 := P8WheelData.b7) (a11 := P8WheelData.b11) (a13 := P8WheelData.b13) (a17 := P8WheelData.b17) (a19 := P8WheelData.b19) (a23 := P8WheelData.b23) (a29 := P8WheelData.b29)
    P8WheelPrimeCertificate.rows_prime
    e7_1 e7_7 e7_11 e7_13 e7_17 e7_19 e7_23 e7_29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_0 :
    {_token : Nat // wheelCoverageCheck localRows7 0 4000000 (witnesses 7 0) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_1 :
    {_token : Nat // wheelCoverageCheck localRows7 1 4000000 (witnesses 7 1) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_2 :
    {_token : Nat // wheelCoverageCheck localRows7 2 4000000 (witnesses 7 2) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_3 :
    {_token : Nat // wheelCoverageCheck localRows7 3 4000000 (witnesses 7 3) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_4 :
    {_token : Nat // wheelCoverageCheck localRows7 4 4000000 (witnesses 7 4) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_5 :
    {_token : Nat // wheelCoverageCheck localRows7 5 4000000 (witnesses 7 5) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_6 :
    {_token : Nat // wheelCoverageCheck localRows7 6 4000000 (witnesses 7 6) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_7 :
    {_token : Nat // wheelCoverageCheck localRows7 7 4000000 (witnesses 7 7) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_8 :
    {_token : Nat // wheelCoverageCheck localRows7 8 4000000 (witnesses 7 8) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_9 :
    {_token : Nat // wheelCoverageCheck localRows7 9 4000000 (witnesses 7 9) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_10 :
    {_token : Nat // wheelCoverageCheck localRows7 10 4000000 (witnesses 7 10) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_11 :
    {_token : Nat // wheelCoverageCheck localRows7 11 4000000 (witnesses 7 11) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_12 :
    {_token : Nat // wheelCoverageCheck localRows7 12 4000000 (witnesses 7 12) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_13 :
    {_token : Nat // wheelCoverageCheck localRows7 13 4000000 (witnesses 7 13) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_14 :
    {_token : Nat // wheelCoverageCheck localRows7 14 4000000 (witnesses 7 14) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_15 :
    {_token : Nat // wheelCoverageCheck localRows7 15 4000000 (witnesses 7 15) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_16 :
    {_token : Nat // wheelCoverageCheck localRows7 16 4000000 (witnesses 7 16) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_17 :
    {_token : Nat // wheelCoverageCheck localRows7 17 4000000 (witnesses 7 17) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_18 :
    {_token : Nat // wheelCoverageCheck localRows7 18 4000000 (witnesses 7 18) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_19 :
    {_token : Nat // wheelCoverageCheck localRows7 19 4000000 (witnesses 7 19) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_20 :
    {_token : Nat // wheelCoverageCheck localRows7 20 4000000 (witnesses 7 20) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_21 :
    {_token : Nat // wheelCoverageCheck localRows7 21 4000000 (witnesses 7 21) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_22 :
    {_token : Nat // wheelCoverageCheck localRows7 22 4000000 (witnesses 7 22) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_23 :
    {_token : Nat // wheelCoverageCheck localRows7 23 4000000 (witnesses 7 23) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_24 :
    {_token : Nat // wheelCoverageCheck localRows7 24 4000000 (witnesses 7 24) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_25 :
    {_token : Nat // wheelCoverageCheck localRows7 25 4000000 (witnesses 7 25) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_26 :
    {_token : Nat // wheelCoverageCheck localRows7 26 4000000 (witnesses 7 26) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_27 :
    {_token : Nat // wheelCoverageCheck localRows7 27 4000000 (witnesses 7 27) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_28 :
    {_token : Nat // wheelCoverageCheck localRows7 28 4000000 (witnesses 7 28) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked7_29 :
    {_token : Nat // wheelCoverageCheck localRows7 29 4000000 (witnesses 7 29) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

theorem block7_checked :
    wheelBlockCoverageCheck localRows7 (wheelLocalWidth 33330001 4000000 7)
      (fun t => witnesses 7 t) = true := by
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].all (fun t => wheelCoverageCheck localRows7 t 4000000 (witnesses 7 t))) = true
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨checked7_0.2, checked7_1.2, checked7_2.2, checked7_3.2, checked7_4.2, checked7_5.2, checked7_6.2, checked7_7.2, checked7_8.2, checked7_9.2, checked7_10.2, checked7_11.2, checked7_12.2, checked7_13.2, checked7_14.2, checked7_15.2, checked7_16.2, checked7_17.2, checked7_18.2, checked7_19.2, checked7_20.2, checked7_21.2, checked7_22.2, checked7_23.2, checked7_24.2, checked7_25.2, checked7_26.2, checked7_27.2, checked7_28.2, checked7_29.2, True.intro⟩

noncomputable def c8_1 : Nat :=
  dsimp% [P8WheelData.b1]
    (Nat.land (Nat.shiftRight P8WheelData.b1 32000833) ((1 <<< 1333001) - 1))

set_option maxRecDepth 100000 in
theorem e8_1 : c8_1 = (P8WheelData.b1 >>> 32000833) &&& lowMask 1333001 := by
  decide +kernel

noncomputable def c8_7 : Nat :=
  dsimp% [P8WheelData.b7]
    (Nat.land (Nat.shiftRight P8WheelData.b7 32000833) ((1 <<< 1333001) - 1))

set_option maxRecDepth 100000 in
theorem e8_7 : c8_7 = (P8WheelData.b7 >>> 32000833) &&& lowMask 1333001 := by
  decide +kernel

noncomputable def c8_11 : Nat :=
  dsimp% [P8WheelData.b11]
    (Nat.land (Nat.shiftRight P8WheelData.b11 32000833) ((1 <<< 1333001) - 1))

set_option maxRecDepth 100000 in
theorem e8_11 : c8_11 = (P8WheelData.b11 >>> 32000833) &&& lowMask 1333001 := by
  decide +kernel

noncomputable def c8_13 : Nat :=
  dsimp% [P8WheelData.b13]
    (Nat.land (Nat.shiftRight P8WheelData.b13 32000833) ((1 <<< 1333001) - 1))

set_option maxRecDepth 100000 in
theorem e8_13 : c8_13 = (P8WheelData.b13 >>> 32000833) &&& lowMask 1333001 := by
  decide +kernel

noncomputable def c8_17 : Nat :=
  dsimp% [P8WheelData.b17]
    (Nat.land (Nat.shiftRight P8WheelData.b17 32000833) ((1 <<< 1333001) - 1))

set_option maxRecDepth 100000 in
theorem e8_17 : c8_17 = (P8WheelData.b17 >>> 32000833) &&& lowMask 1333001 := by
  decide +kernel

noncomputable def c8_19 : Nat :=
  dsimp% [P8WheelData.b19]
    (Nat.land (Nat.shiftRight P8WheelData.b19 32000833) ((1 <<< 1333001) - 1))

set_option maxRecDepth 100000 in
theorem e8_19 : c8_19 = (P8WheelData.b19 >>> 32000833) &&& lowMask 1333001 := by
  decide +kernel

noncomputable def c8_23 : Nat :=
  dsimp% [P8WheelData.b23]
    (Nat.land (Nat.shiftRight P8WheelData.b23 32000833) ((1 <<< 1333001) - 1))

set_option maxRecDepth 100000 in
theorem e8_23 : c8_23 = (P8WheelData.b23 >>> 32000833) &&& lowMask 1333001 := by
  decide +kernel

noncomputable def c8_29 : Nat :=
  dsimp% [P8WheelData.b29]
    (Nat.land (Nat.shiftRight P8WheelData.b29 32000833) ((1 <<< 1333001) - 1))

set_option maxRecDepth 100000 in
theorem e8_29 : c8_29 = (P8WheelData.b29 >>> 32000833) &&& lowMask 1333001 := by
  decide +kernel

noncomputable def localRows8 : Nat → Nat :=
  wheelRowSelect c8_1 c8_7 c8_11 c8_13 c8_17 c8_19 c8_23 c8_29

theorem localRows8_sound :
    WheelRowsSound (30000 + 30 * (833 + 4000000 * 8)) localRows8 := by
  exact wheelRowSelect_crop_sound
    (base := 30000) (start := 32000833) (width := 1333001)
    (a1 := P8WheelData.b1) (a7 := P8WheelData.b7) (a11 := P8WheelData.b11) (a13 := P8WheelData.b13) (a17 := P8WheelData.b17) (a19 := P8WheelData.b19) (a23 := P8WheelData.b23) (a29 := P8WheelData.b29)
    P8WheelPrimeCertificate.rows_prime
    e8_1 e8_7 e8_11 e8_13 e8_17 e8_19 e8_23 e8_29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_0 :
    {_token : Nat // wheelCoverageCheck localRows8 0 1330001 (witnesses 8 0) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_1 :
    {_token : Nat // wheelCoverageCheck localRows8 1 1330001 (witnesses 8 1) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_2 :
    {_token : Nat // wheelCoverageCheck localRows8 2 1330001 (witnesses 8 2) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_3 :
    {_token : Nat // wheelCoverageCheck localRows8 3 1330001 (witnesses 8 3) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_4 :
    {_token : Nat // wheelCoverageCheck localRows8 4 1330001 (witnesses 8 4) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_5 :
    {_token : Nat // wheelCoverageCheck localRows8 5 1330001 (witnesses 8 5) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_6 :
    {_token : Nat // wheelCoverageCheck localRows8 6 1330001 (witnesses 8 6) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_7 :
    {_token : Nat // wheelCoverageCheck localRows8 7 1330001 (witnesses 8 7) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_8 :
    {_token : Nat // wheelCoverageCheck localRows8 8 1330001 (witnesses 8 8) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_9 :
    {_token : Nat // wheelCoverageCheck localRows8 9 1330001 (witnesses 8 9) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_10 :
    {_token : Nat // wheelCoverageCheck localRows8 10 1330001 (witnesses 8 10) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_11 :
    {_token : Nat // wheelCoverageCheck localRows8 11 1330001 (witnesses 8 11) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_12 :
    {_token : Nat // wheelCoverageCheck localRows8 12 1330001 (witnesses 8 12) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_13 :
    {_token : Nat // wheelCoverageCheck localRows8 13 1330001 (witnesses 8 13) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_14 :
    {_token : Nat // wheelCoverageCheck localRows8 14 1330001 (witnesses 8 14) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_15 :
    {_token : Nat // wheelCoverageCheck localRows8 15 1330001 (witnesses 8 15) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_16 :
    {_token : Nat // wheelCoverageCheck localRows8 16 1330001 (witnesses 8 16) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_17 :
    {_token : Nat // wheelCoverageCheck localRows8 17 1330001 (witnesses 8 17) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_18 :
    {_token : Nat // wheelCoverageCheck localRows8 18 1330001 (witnesses 8 18) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_19 :
    {_token : Nat // wheelCoverageCheck localRows8 19 1330001 (witnesses 8 19) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_20 :
    {_token : Nat // wheelCoverageCheck localRows8 20 1330001 (witnesses 8 20) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_21 :
    {_token : Nat // wheelCoverageCheck localRows8 21 1330001 (witnesses 8 21) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_22 :
    {_token : Nat // wheelCoverageCheck localRows8 22 1330001 (witnesses 8 22) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_23 :
    {_token : Nat // wheelCoverageCheck localRows8 23 1330001 (witnesses 8 23) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_24 :
    {_token : Nat // wheelCoverageCheck localRows8 24 1330001 (witnesses 8 24) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_25 :
    {_token : Nat // wheelCoverageCheck localRows8 25 1330001 (witnesses 8 25) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_26 :
    {_token : Nat // wheelCoverageCheck localRows8 26 1330001 (witnesses 8 26) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_27 :
    {_token : Nat // wheelCoverageCheck localRows8 27 1330001 (witnesses 8 27) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_28 :
    {_token : Nat // wheelCoverageCheck localRows8 28 1330001 (witnesses 8 28) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
noncomputable def checked8_29 :
    {_token : Nat // wheelCoverageCheck localRows8 29 1330001 (witnesses 8 29) = true} :=
  ⟨0, by
    apply fromBalanced
    decide +kernel⟩

theorem block8_checked :
    wheelBlockCoverageCheck localRows8 (wheelLocalWidth 33330001 4000000 8)
      (fun t => witnesses 8 t) = true := by
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].all (fun t => wheelCoverageCheck localRows8 t 1330001 (witnesses 8 t))) = true
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨checked8_0.2, checked8_1.2, checked8_2.2, checked8_3.2, checked8_4.2, checked8_5.2, checked8_6.2, checked8_7.2, checked8_8.2, checked8_9.2, checked8_10.2, checked8_11.2, checked8_12.2, checked8_13.2, checked8_14.2, checked8_15.2, checked8_16.2, checked8_17.2, checked8_18.2, checked8_19.2, checked8_20.2, checked8_21.2, checked8_22.2, checked8_23.2, checked8_24.2, checked8_25.2, checked8_26.2, checked8_27.2, checked8_28.2, checked8_29.2, True.intro⟩

theorem allBlockCertificates : ∀ b : Nat, b < 9 → ∃ rows : Nat → Nat,
    WheelRowsSound (30000 + 30 * (833 + 4000000 * b)) rows ∧
    wheelBlockCoverageCheck rows (wheelLocalWidth 33330001 4000000 b)
      (fun t => witnesses b t) = true := by
  intro b hb
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
  rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨localRows0, localRows0_sound, block0_checked⟩
  · exact ⟨localRows1, localRows1_sound, block1_checked⟩
  · exact ⟨localRows2, localRows2_sound, block2_checked⟩
  · exact ⟨localRows3, localRows3_sound, block3_checked⟩
  · exact ⟨localRows4, localRows4_sound, block4_checked⟩
  · exact ⟨localRows5, localRows5_sound, block5_checked⟩
  · exact ⟨localRows6, localRows6_sound, block6_checked⟩
  · exact ⟨localRows7, localRows7_sound, block7_checked⟩
  · exact ⟨localRows8, localRows8_sound, block8_checked⟩

end P8WheelCoverage

/- FinalSolution -/

theorem OMA.solution : OMA.R_OeisA261627_conjecture_1_R1.H1 :=
  P8Certificate.positive_through_billion_of_witness_certificates
    P8WheelCoverage.witnesses P8WheelCoverage.allWitnessesGood
    P8WheelCoverage.allBlockCertificates
