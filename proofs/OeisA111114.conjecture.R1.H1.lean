import OMAReductions.R_OeisA111114_conjecture_R1
import Mathlib

/-! The segmented prime sieve and its block-count proof are from the merged
proofs/OeisA111291.colton_conjecture.R1.H1.lean by @Genbox.
The drop from 115 to 114 at 41112 provides one witness for every requested N. -/


namespace ColtonSieve

open Finset

/-- The first entries of a periodic mask have no gaps in units of its stride. -/
def pulses (step len : Nat) : Nat :=
  ((2 ^ step) ^ len - 1) / (2 ^ step - 1)

lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len+1) = (pulses step len <<< step) ||| 1 := by
  have hbase : 2 ≤ (2 : Nat)^step := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ step by omega)
  unfold pulses
  rw [← Nat.geomSum_eq hbase, ← Nat.geomSum_eq hbase, geom_sum_succ]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show 1 < (2 : Nat)^step by omega)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j := by
  induction len generalizing i with
  | zero => simp [pulses]
  | succ len ih =>
    rw [pulses_succ hs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi, j, hj, h⟩ | rfl)
      · refine ⟨j+1, by omega, ?_⟩
        rw [Nat.mul_succ]
        omega
      · exact ⟨0, by omega, by simp⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inr (by simpa using h)
      | succ j =>
        rw [Nat.mul_succ] at h
        exact Or.inl ⟨by omega, j, by omega, by omega⟩

/-- Offset from the segment start to the first multiple of p. -/
def phase (lo p : Nat) : Nat := p * ((lo+p-1)/p) - lo

lemma phase_bounds {p : Nat} (hp : 0 < p) (lo : Nat) :
    phase lo p < p ∧ p ∣ lo + phase lo p := by
  have hmod := Nat.mod_lt (lo+p-1) hp
  have hdiv := Nat.mod_add_div (lo+p-1) p
  unfold phase
  constructor
  · omega
  · refine ⟨(lo+p-1)/p, ?_⟩
    omega

lemma divides_phase {p : Nat} (hp : 0 < p) (lo i : Nat) :
    p ∣ lo+i ↔ ∃ j, i = phase lo p + p*j := by
  have ⟨hbound, q, hq⟩ := phase_bounds hp lo
  constructor
  · rintro ⟨r, hr⟩
    have hqr : q ≤ r := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p (show r+1 ≤ q by omega)
      rw [Nat.mul_succ] at hm
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hqr
    rw [Nat.mul_add] at hr
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    refine ⟨q+j, ?_⟩
    rw [Nat.mul_add]
    omega

/-- Bit zero describes lo. Wider bit positions reserve unused bits for digit sums. -/
def progressionMask (width lo len p : Nat) : Nat :=
  pulses (width*p) (len/p+1) <<< (width * phase lo p)

lemma progression_bit {width p : Nat} (hw : 0 < width) (hp : 0 < p)
    (lo len i : Nat) (hi : i < len) :
    (progressionMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i := by
  rw [progressionMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    pulses_bit (Nat.mul_pos hw hp), divides_phase hp]
  constructor
  · rintro ⟨hle, j, _, he⟩
    have hle' : phase lo p ≤ i := Nat.le_of_mul_le_mul_left hle hw
    have he' : width * (i-phase lo p) = width * (p*j) := by
      simpa only [Nat.mul_sub, Nat.mul_assoc] using he
    exact ⟨j, by have := Nat.eq_of_mul_eq_mul_left hw he'; omega⟩
  · rintro ⟨j, rfl⟩
    have hj : j < len/p+1 := by
      have h : p*j ≤ len := by omega
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h))
    refine ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), j, hj, ?_⟩
    simp [Nat.mul_add, Nat.mul_assoc]

private lemma pulses_lt (step len : Nat) : pulses step len < 2^(step*len) := by
  unfold pulses
  rw [Nat.pow_mul]
  have hp : 0 < (2^step : Nat)^len := by positivity
  exact (Nat.div_le_self _ _).trans_lt (by omega)

private def encoded (width len : Nat) (f : Nat → Bool) : Nat :=
  ∑ i ∈ range len, if f i then 2^(width*i) else 0

private lemma encoded_bound {width len : Nat} (hw : 0 < width) (f : Nat → Bool) :
    encoded width len f < 2^(width*len) := by
  have h2 : 2 ≤ (2 : Nat)^width := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ width by omega)
  refine lt_of_le_of_lt ?_ (pulses_lt width len)
  unfold pulses encoded
  rw [← Nat.geomSum_eq h2]
  refine sum_le_sum fun i hi => ?_
  rw [← Nat.pow_mul]
  split <;> simp

private lemma encoded_bit {width : Nat} (hw : 0 < width) (len i : Nat) (f : Nat → Bool) :
    (encoded width len f).testBit i = true ↔ ∃ j < len, i = width*j ∧ f j = true := by
  induction len generalizing i with
  | zero => simp [encoded]
  | succ len ih =>
    have hsplit : encoded width (len+1) f =
        (((f len).toNat <<< (width*len)) ||| encoded width len f) := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (encoded_bound hw f)]
      unfold encoded
      rw [sum_range_succ, Nat.add_comm]
      cases h : f len <;> simp [Nat.shiftLeft_eq]
    rw [hsplit, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨hi,hbit⟩ | ⟨j,hj,he,hf⟩)
      · have h : f len = true := by
          cases h : f len <;> simp [h] at hbit ⊢
        have he : i = width*len := by
          rw [h] at hbit
          change (1 : Nat).testBit (i-width*len) = true at hbit
          have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
          omega
        exact ⟨len, by omega, he, h⟩
      · exact ⟨j, by omega, he, hf⟩
    · rintro ⟨j,hj,he,hf⟩
      by_cases h : j = len
      · subst j
        rw [he, hf]
        simp
      · exact Or.inr ⟨j, by omega, he, hf⟩

private lemma encoded_mod {width len : Nat} (hw : 2 ≤ width)
    (hlen : len < 2^width-1) (f : Nat → Bool) :
    encoded width len f % (2^width-1) = ∑ i ∈ range len, (f i).toNat := by
  let b : Nat := 2^width
  have hb : 4 ≤ b := by
    simpa [b] using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hw
  have hm : b ≡ 1 [MOD b-1] := by
    have he : b-1+1 = b := by omega
    calc
      b = b-1+1 := he.symm
      _ ≡ 0+1 [MOD b-1] := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (b-1))).add_right 1
  have hrel : encoded width len f ≡ (∑ i ∈ range len, (f i).toNat) [MOD b-1] := by
    induction len with
    | zero => simp [encoded, Nat.ModEq]
    | succ len ih =>
      have hi : encoded width len f ≡ (∑ i ∈ range len, (f i).toNat) [MOD b-1] :=
        ih (by omega)
      unfold encoded at *
      rw [sum_range_succ, sum_range_succ]
      apply hi.add
      cases hf : f len
      · simp [Nat.ModEq]
      · simp only [if_true, Bool.toNat_true]
        rw [Nat.pow_mul]
        have hp := hm.pow len
        simpa [b] using hp
  have hs : (∑ i ∈ range len, (f i).toNat) ≤ len := by
    calc
      _ ≤ ∑ i ∈ range len, (1:Nat) := sum_le_sum <| fun i hi => by cases f i <;> decide
      _ = len := by simp
  unfold Nat.ModEq at hrel
  exact hrel.trans (Nat.mod_eq_of_lt (hs.trans_lt hlen))

private def eligibleDivisors : List Nat :=
  (List.range 3201).filter (fun p => decide (2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64))))

private def smallDivisors : List Nat := [
  2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
  20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37,
  38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55,
  56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 71, 73, 79, 83, 89, 97, 101, 103,
  107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
  541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
  647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
  769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883,
  887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019,
  1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
  1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279,
  1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
  1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663,
  1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801,
  1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951,
  1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
  2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239,
  2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
  2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
  2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671,
  2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789,
  2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927,
  2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083,
  3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem smallDivisors_eq : smallDivisors = eligibleDivisors := by decide +kernel

private lemma mem_smallDivisors {p : Nat} :
    p ∈ smallDivisors ↔ p < 3201 ∧ 2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64)) := by
  rw [smallDivisors_eq, eligibleDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma prime_mem_smallDivisors {p : Nat} (hp : p.Prime) (hb : p < 3201) :
    p ∈ smallDivisors := by
  refine mem_smallDivisors.mpr ⟨hb,hp.two_le,?_⟩
  by_cases h : p ≤ 64
  · exact Or.inl h
  · exact Or.inr (hp.coprime_factorial_of_lt (by omega))

private def properMask (width lo len p : Nat) : Nat :=
  progressionMask width lo len p ^^^
    (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0)

private lemma properMask_bit {width lo len p i : Nat} (hw : 0 < width) (hp : 0 < p)
    (hi : i < len) :
    (properMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i ∧ p ≠ lo+i := by
  have singleton :
      (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
        (width*i) = true ↔ p = lo+i := by
    split
    · next h =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro ⟨hle,hzero⟩
        have he : width*i = width*(p-lo) := by omega
        have hi := Nat.eq_of_mul_eq_mul_left hw he
        omega
      · intro he
        have hi : p-lo = i := by omega
        simp [hi]
    · next h =>
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  unfold properMask
  rw [Nat.testBit_xor]
  by_cases h : p = lo+i
  · have hm := (progression_bit hw hp lo len i hi).mpr (h ▸ (dvd_rfl : p ∣ p))
    rw [hm, singleton.mpr h]
    simp [h]
  · have hs : (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
          (width*i) = false := Bool.eq_false_iff.mpr (h ∘ singleton.mp)
    rw [hs, Bool.xor_false, progression_bit hw hp lo len i hi]
    simp [h]

private def rejectMask (width lo len : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => (properMask width lo len p) ||| rejectMask width lo len ps

private lemma rejectMask_bit {width lo len i : Nat} (hw : 0 < width) (hi : i < len)
    (ps : List Nat) (hps : ∀ p ∈ ps, 0 < p) :
    (rejectMask width lo len ps).testBit (width*i) = true ↔ ∃ p ∈ ps, p ∣ lo+i ∧ p ≠ lo+i := by
  induction ps with
  | nil => simp [rejectMask]
  | cons p ps ih =>
    rw [rejectMask, Nat.testBit_or, Bool.or_eq_true, properMask_bit hw (hps p (by simp)) hi,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q,hq,hd⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hd⟩
    · rintro ⟨q,rfl | hq, hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨q,hq,hd⟩

private def intervalDivisors (limit : Nat) : List Nat :=
  smallDivisors.filter (fun p => decide (p^2 < limit))

private lemma mem_intervalDivisors {limit p : Nat} :
    p ∈ intervalDivisors limit ↔ p ∈ smallDivisors ∧ p^2 < limit := by
  rw [intervalDivisors, List.mem_filter, decide_eq_true_eq]

private lemma no_small_factor {n limit : Nat} (hlo : 2 ≤ n) (hn : n < limit) (hhi : limit ≤ 10240000) :
    (¬ ∃ p ∈ intervalDivisors limit, p ∣ n ∧ p ≠ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin : n.minFac < 3201 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      norm_num at this
      omega
    exact h ⟨n.minFac, mem_intervalDivisors.mpr ⟨prime_mem_smallDivisors hp hmin, hs.trans_lt hn⟩, n.minFac_dvd,
      ne_of_lt ((Nat.not_prime_iff_minFac_lt hlo).mp hnot)⟩
  · intro h hn
    obtain ⟨p, hp, hd, hne⟩ := hn
    obtain ⟨hbound,hp,_⟩ := mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1
    exact hne ((Nat.dvd_prime_two_le h hp).mp hd)

private def liveMask (width lo len : Nat) : Nat :=
  let box := pulses width len
  box ^^^ (box &&& rejectMask width lo len (intervalDivisors (lo+len)))

private lemma liveMask_eq {width lo len : Nat} (hw : 0 < width)
    (hlo : 2 ≤ lo) (hhi : lo+len ≤ 10240000) :
    liveMask width lo len = encoded width len (fun i => decide ((lo+i).Prime)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have he :
      (liveMask width lo len).testBit j = true ↔
        ∃ i < len, j = width*i ∧ (lo+i).Prime := by
    unfold liveMask
    rw [Nat.testBit_xor, Nat.testBit_and]
    cases h : (pulses width len).testBit j
    · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, false_iff]
      rintro ⟨i, hi, hj, _⟩
      have htrue := (pulses_bit hw len j).mpr ⟨i,hi,hj⟩
      rw [h] at htrue
      cases htrue
    · simp only [Bool.true_and, Bool.true_xor]
      obtain ⟨i,hi,rfl⟩ := (pulses_bit hw len j).mp h
      have hit := rejectMask_bit (lo := lo) hw hi (intervalDivisors (lo+len))
          (fun p hp => Nat.lt_of_lt_of_le (by decide : 0 < 2) (mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1).2.1)
      have hbool :
          (!(rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i)) = true ↔
          (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false := by
        cases (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) <;> decide
      have hnn : (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false
          ↔ ¬ ∃ p ∈ intervalDivisors (lo+len), p ∣ lo+i ∧ p ≠ lo+i := by
        rw [← Bool.not_eq_true, hit]
      rw [hbool, hnn, no_small_factor (by omega) (by omega) hhi]
      constructor
      · intro hp
        exact ⟨i,hi,rfl,hp⟩
      · rintro ⟨k,hk,hik,hp⟩
        have heq := Nat.eq_of_mul_eq_mul_left hw hik
        simpa only [heq] using hp
  apply Bool.eq_iff_iff.mpr
  rw [he, encoded_bit hw]
  simp only [decide_eq_true_eq]

/-- Unwidened packed prime flags for a segment starting at two or later. -/
def primeMask (lo len : Nat) : Nat := liveMask 1 lo len

theorem primeMask_bit {lo len i : Nat} (hlo : 2 ≤ lo) (hhi : lo+len ≤ 10240000)
    (hi : i < len) : (primeMask lo len).testBit i = true ↔ (lo+i).Prime := by
  unfold primeMask
  rw [liveMask_eq (by decide) hlo hhi, encoded_bit (by decide : 0 < 1)]
  simp only [one_mul, decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,rfl,hp⟩
    exact hp
  · intro h
    exact ⟨i,hi,rfl,h⟩

/-- A rank difference for a segment shorter than 16383 integers. -/
def blockCount (lo len : Nat) : Nat := liveMask 14 lo len % (2^14-1)

private theorem count_add_range (lo len : Nat) :
    Nat.primeCounting' (lo+len) = Nat.primeCounting' lo +
      ∑ i ∈ range len, (decide ((lo+i).Prime)).toNat := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [← Nat.add_assoc, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting', ih,
      sum_range_succ, Nat.add_assoc]
    congr 1
    by_cases hp : (lo+len).Prime <;> simp [hp]

theorem blockCount_correct {lo len : Nat} (hlen : len < 16383)
    (hlo : 2 ≤ lo) (hhi : lo+len ≤ 10240000) :
    Nat.primeCounting' (lo+len) = Nat.primeCounting' lo + blockCount lo len := by
  rw [blockCount, liveMask_eq (by decide) hlo hhi,
    encoded_mod (by decide) hlen, count_add_range]

end ColtonSieve


namespace PrimeQuotientDrop


private theorem r2 : Nat.primeCounting' 2 = 0 := by decide

private def cert8194 : PLift (0 + ColtonSieve.blockCount 2 8192 = 1028) :=
  ⟨by decide +kernel⟩

private theorem r8194 : Nat.primeCounting' 8194 = 1028 := by
  have h := ColtonSieve.blockCount_correct (lo:=2) (len:=8192) (by decide) (by decide) (by decide)
  rw [r2] at h
  exact h.trans cert8194.down

private def cert16386 : PLift (1028 + ColtonSieve.blockCount 8194 8192 = 1900) :=
  ⟨by decide +kernel⟩

private theorem r16386 : Nat.primeCounting' 16386 = 1900 := by
  have h := ColtonSieve.blockCount_correct (lo:=8194) (len:=8192) (by decide) (by decide) (by decide)
  rw [r8194] at h
  exact h.trans cert16386.down

private def cert24578 : PLift (1900 + ColtonSieve.blockCount 16386 8192 = 2725) :=
  ⟨by decide +kernel⟩

private theorem r24578 : Nat.primeCounting' 24578 = 2725 := by
  have h := ColtonSieve.blockCount_correct (lo:=16386) (len:=8192) (by decide) (by decide) (by decide)
  rw [r16386] at h
  exact h.trans cert24578.down

private def cert32770 : PLift (2725 + ColtonSieve.blockCount 24578 8192 = 3512) :=
  ⟨by decide +kernel⟩

private theorem r32770 : Nat.primeCounting' 32770 = 3512 := by
  have h := ColtonSieve.blockCount_correct (lo:=24578) (len:=8192) (by decide) (by decide) (by decide)
  rw [r24578] at h
  exact h.trans cert32770.down

private def cert40962 : PLift (3512 + ColtonSieve.blockCount 32770 8192 = 4289) :=
  ⟨by decide +kernel⟩

private theorem r40962 : Nat.primeCounting' 40962 = 4289 := by
  have h := ColtonSieve.blockCount_correct (lo:=32770) (len:=8192) (by decide) (by decide) (by decide)
  rw [r32770] at h
  exact h.trans cert40962.down

private def cert41113 : PLift (4289 + ColtonSieve.blockCount 40962 151 = 4300) :=
  ⟨by decide +kernel⟩

private theorem r41113 : Nat.primeCounting' 41113 = 4300 := by
  have h := ColtonSieve.blockCount_correct (lo:=40962) (len:=151) (by decide) (by decide) (by decide)
  rw [r40962] at h
  exact h.trans cert41113.down

private def cert41114 : PLift (4300 + ColtonSieve.blockCount 41113 1 = 4301) :=
  ⟨by decide +kernel⟩

private theorem r41114 : Nat.primeCounting' 41114 = 4301 := by
  have h := ColtonSieve.blockCount_correct (lo:=41113) (len:=1) (by decide) (by decide) (by decide)
  rw [r41113] at h
  exact h.trans cert41114.down

private def cert49306 : PLift (4301 + ColtonSieve.blockCount 41114 8192 = 5066) :=
  ⟨by decide +kernel⟩

private theorem r49306 : Nat.primeCounting' 49306 = 5066 := by
  have h := ColtonSieve.blockCount_correct (lo:=41114) (len:=8192) (by decide) (by decide) (by decide)
  rw [r41114] at h
  exact h.trans cert49306.down

private def cert57498 : PLift (5066 + ColtonSieve.blockCount 49306 8192 = 5827) :=
  ⟨by decide +kernel⟩

private theorem r57498 : Nat.primeCounting' 57498 = 5827 := by
  have h := ColtonSieve.blockCount_correct (lo:=49306) (len:=8192) (by decide) (by decide) (by decide)
  rw [r49306] at h
  exact h.trans cert57498.down

private def cert65690 : PLift (5827 + ColtonSieve.blockCount 57498 8192 = 6561) :=
  ⟨by decide +kernel⟩

private theorem r65690 : Nat.primeCounting' 65690 = 6561 := by
  have h := ColtonSieve.blockCount_correct (lo:=57498) (len:=8192) (by decide) (by decide) (by decide)
  rw [r57498] at h
  exact h.trans cert65690.down

private def cert73882 : PLift (6561 + ColtonSieve.blockCount 65690 8192 = 7292) :=
  ⟨by decide +kernel⟩

private theorem r73882 : Nat.primeCounting' 73882 = 7292 := by
  have h := ColtonSieve.blockCount_correct (lo:=65690) (len:=8192) (by decide) (by decide) (by decide)
  rw [r65690] at h
  exact h.trans cert73882.down

private def cert82074 : PLift (7292 + ColtonSieve.blockCount 73882 8192 = 8028) :=
  ⟨by decide +kernel⟩

private theorem r82074 : Nat.primeCounting' 82074 = 8028 := by
  have h := ColtonSieve.blockCount_correct (lo:=73882) (len:=8192) (by decide) (by decide) (by decide)
  rw [r73882] at h
  exact h.trans cert82074.down

private def cert90266 : PLift (8028 + ColtonSieve.blockCount 82074 8192 = 8742) :=
  ⟨by decide +kernel⟩

private theorem r90266 : Nat.primeCounting' 90266 = 8742 := by
  have h := ColtonSieve.blockCount_correct (lo:=82074) (len:=8192) (by decide) (by decide) (by decide)
  rw [r82074] at h
  exact h.trans cert90266.down

private def cert98458 : PLift (8742 + ColtonSieve.blockCount 90266 8192 = 9454) :=
  ⟨by decide +kernel⟩

private theorem r98458 : Nat.primeCounting' 98458 = 9454 := by
  have h := ColtonSieve.blockCount_correct (lo:=90266) (len:=8192) (by decide) (by decide) (by decide)
  rw [r90266] at h
  exact h.trans cert98458.down

private def cert106650 : PLift (9454 + ColtonSieve.blockCount 98458 8192 = 10162) :=
  ⟨by decide +kernel⟩

private theorem r106650 : Nat.primeCounting' 106650 = 10162 := by
  have h := ColtonSieve.blockCount_correct (lo:=98458) (len:=8192) (by decide) (by decide) (by decide)
  rw [r98458] at h
  exact h.trans cert106650.down

private def cert114842 : PLift (10162 + ColtonSieve.blockCount 106650 8192 = 10861) :=
  ⟨by decide +kernel⟩

private theorem r114842 : Nat.primeCounting' 114842 = 10861 := by
  have h := ColtonSieve.blockCount_correct (lo:=106650) (len:=8192) (by decide) (by decide) (by decide)
  rw [r106650] at h
  exact h.trans cert114842.down

private def cert123034 : PLift (10861 + ColtonSieve.blockCount 114842 8192 = 11567) :=
  ⟨by decide +kernel⟩

private theorem r123034 : Nat.primeCounting' 123034 = 11567 := by
  have h := ColtonSieve.blockCount_correct (lo:=114842) (len:=8192) (by decide) (by decide) (by decide)
  rw [r114842] at h
  exact h.trans cert123034.down

private def cert131226 : PLift (11567 + ColtonSieve.blockCount 123034 8192 = 12261) :=
  ⟨by decide +kernel⟩

private theorem r131226 : Nat.primeCounting' 131226 = 12261 := by
  have h := ColtonSieve.blockCount_correct (lo:=123034) (len:=8192) (by decide) (by decide) (by decide)
  rw [r123034] at h
  exact h.trans cert131226.down

private def cert139418 : PLift (12261 + ColtonSieve.blockCount 131226 8192 = 12959) :=
  ⟨by decide +kernel⟩

private theorem r139418 : Nat.primeCounting' 139418 = 12959 := by
  have h := ColtonSieve.blockCount_correct (lo:=131226) (len:=8192) (by decide) (by decide) (by decide)
  rw [r131226] at h
  exact h.trans cert139418.down

private def cert147610 : PLift (12959 + ColtonSieve.blockCount 139418 8192 = 13643) :=
  ⟨by decide +kernel⟩

private theorem r147610 : Nat.primeCounting' 147610 = 13643 := by
  have h := ColtonSieve.blockCount_correct (lo:=139418) (len:=8192) (by decide) (by decide) (by decide)
  rw [r139418] at h
  exact h.trans cert147610.down

private def cert155802 : PLift (13643 + ColtonSieve.blockCount 147610 8192 = 14346) :=
  ⟨by decide +kernel⟩

private theorem r155802 : Nat.primeCounting' 155802 = 14346 := by
  have h := ColtonSieve.blockCount_correct (lo:=147610) (len:=8192) (by decide) (by decide) (by decide)
  rw [r147610] at h
  exact h.trans cert155802.down

private def cert163994 : PLift (14346 + ColtonSieve.blockCount 155802 8192 = 15015) :=
  ⟨by decide +kernel⟩

private theorem r163994 : Nat.primeCounting' 163994 = 15015 := by
  have h := ColtonSieve.blockCount_correct (lo:=155802) (len:=8192) (by decide) (by decide) (by decide)
  rw [r155802] at h
  exact h.trans cert163994.down

private def cert172186 : PLift (15015 + ColtonSieve.blockCount 163994 8192 = 15682) :=
  ⟨by decide +kernel⟩

private theorem r172186 : Nat.primeCounting' 172186 = 15682 := by
  have h := ColtonSieve.blockCount_correct (lo:=163994) (len:=8192) (by decide) (by decide) (by decide)
  rw [r163994] at h
  exact h.trans cert172186.down

private def cert180378 : PLift (15682 + ColtonSieve.blockCount 172186 8192 = 16374) :=
  ⟨by decide +kernel⟩

private theorem r180378 : Nat.primeCounting' 180378 = 16374 := by
  have h := ColtonSieve.blockCount_correct (lo:=172186) (len:=8192) (by decide) (by decide) (by decide)
  rw [r172186] at h
  exact h.trans cert180378.down

private def cert188570 : PLift (16374 + ColtonSieve.blockCount 180378 8192 = 17044) :=
  ⟨by decide +kernel⟩

private theorem r188570 : Nat.primeCounting' 188570 = 17044 := by
  have h := ColtonSieve.blockCount_correct (lo:=180378) (len:=8192) (by decide) (by decide) (by decide)
  rw [r180378] at h
  exact h.trans cert188570.down

private def cert196762 : PLift (17044 + ColtonSieve.blockCount 188570 8192 = 17717) :=
  ⟨by decide +kernel⟩

private theorem r196762 : Nat.primeCounting' 196762 = 17717 := by
  have h := ColtonSieve.blockCount_correct (lo:=188570) (len:=8192) (by decide) (by decide) (by decide)
  rw [r188570] at h
  exact h.trans cert196762.down

private def cert204954 : PLift (17717 + ColtonSieve.blockCount 196762 8192 = 18378) :=
  ⟨by decide +kernel⟩

private theorem r204954 : Nat.primeCounting' 204954 = 18378 := by
  have h := ColtonSieve.blockCount_correct (lo:=196762) (len:=8192) (by decide) (by decide) (by decide)
  rw [r196762] at h
  exact h.trans cert204954.down

private def cert213146 : PLift (18378 + ColtonSieve.blockCount 204954 8192 = 19058) :=
  ⟨by decide +kernel⟩

private theorem r213146 : Nat.primeCounting' 213146 = 19058 := by
  have h := ColtonSieve.blockCount_correct (lo:=204954) (len:=8192) (by decide) (by decide) (by decide)
  rw [r204954] at h
  exact h.trans cert213146.down

private def cert221338 : PLift (19058 + ColtonSieve.blockCount 213146 8192 = 19724) :=
  ⟨by decide +kernel⟩

private theorem r221338 : Nat.primeCounting' 221338 = 19724 := by
  have h := ColtonSieve.blockCount_correct (lo:=213146) (len:=8192) (by decide) (by decide) (by decide)
  rw [r213146] at h
  exact h.trans cert221338.down

private def cert229530 : PLift (19724 + ColtonSieve.blockCount 221338 8192 = 20392) :=
  ⟨by decide +kernel⟩

private theorem r229530 : Nat.primeCounting' 229530 = 20392 := by
  have h := ColtonSieve.blockCount_correct (lo:=221338) (len:=8192) (by decide) (by decide) (by decide)
  rw [r221338] at h
  exact h.trans cert229530.down

private def cert237722 : PLift (20392 + ColtonSieve.blockCount 229530 8192 = 21033) :=
  ⟨by decide +kernel⟩

private theorem r237722 : Nat.primeCounting' 237722 = 21033 := by
  have h := ColtonSieve.blockCount_correct (lo:=229530) (len:=8192) (by decide) (by decide) (by decide)
  rw [r229530] at h
  exact h.trans cert237722.down

private def cert245914 : PLift (21033 + ColtonSieve.blockCount 237722 8192 = 21707) :=
  ⟨by decide +kernel⟩

private theorem r245914 : Nat.primeCounting' 245914 = 21707 := by
  have h := ColtonSieve.blockCount_correct (lo:=237722) (len:=8192) (by decide) (by decide) (by decide)
  rw [r237722] at h
  exact h.trans cert245914.down

private def cert254106 : PLift (21707 + ColtonSieve.blockCount 245914 8192 = 22371) :=
  ⟨by decide +kernel⟩

private theorem r254106 : Nat.primeCounting' 254106 = 22371 := by
  have h := ColtonSieve.blockCount_correct (lo:=245914) (len:=8192) (by decide) (by decide) (by decide)
  rw [r245914] at h
  exact h.trans cert254106.down

private def cert262298 : PLift (22371 + ColtonSieve.blockCount 254106 8192 = 23011) :=
  ⟨by decide +kernel⟩

private theorem r262298 : Nat.primeCounting' 262298 = 23011 := by
  have h := ColtonSieve.blockCount_correct (lo:=254106) (len:=8192) (by decide) (by decide) (by decide)
  rw [r254106] at h
  exact h.trans cert262298.down

private def cert270490 : PLift (23011 + ColtonSieve.blockCount 262298 8192 = 23683) :=
  ⟨by decide +kernel⟩

private theorem r270490 : Nat.primeCounting' 270490 = 23683 := by
  have h := ColtonSieve.blockCount_correct (lo:=262298) (len:=8192) (by decide) (by decide) (by decide)
  rw [r262298] at h
  exact h.trans cert270490.down

private def cert278682 : PLift (23683 + ColtonSieve.blockCount 270490 8192 = 24333) :=
  ⟨by decide +kernel⟩

private theorem r278682 : Nat.primeCounting' 278682 = 24333 := by
  have h := ColtonSieve.blockCount_correct (lo:=270490) (len:=8192) (by decide) (by decide) (by decide)
  rw [r270490] at h
  exact h.trans cert278682.down

private def cert286874 : PLift (24333 + ColtonSieve.blockCount 278682 8192 = 24986) :=
  ⟨by decide +kernel⟩

private theorem r286874 : Nat.primeCounting' 286874 = 24986 := by
  have h := ColtonSieve.blockCount_correct (lo:=278682) (len:=8192) (by decide) (by decide) (by decide)
  rw [r278682] at h
  exact h.trans cert286874.down

private def cert295066 : PLift (24986 + ColtonSieve.blockCount 286874 8192 = 25621) :=
  ⟨by decide +kernel⟩

private theorem r295066 : Nat.primeCounting' 295066 = 25621 := by
  have h := ColtonSieve.blockCount_correct (lo:=286874) (len:=8192) (by decide) (by decide) (by decide)
  rw [r286874] at h
  exact h.trans cert295066.down

private def cert303258 : PLift (25621 + ColtonSieve.blockCount 295066 8192 = 26256) :=
  ⟨by decide +kernel⟩

private theorem r303258 : Nat.primeCounting' 303258 = 26256 := by
  have h := ColtonSieve.blockCount_correct (lo:=295066) (len:=8192) (by decide) (by decide) (by decide)
  rw [r295066] at h
  exact h.trans cert303258.down

private def cert311450 : PLift (26256 + ColtonSieve.blockCount 303258 8192 = 26911) :=
  ⟨by decide +kernel⟩

private theorem r311450 : Nat.primeCounting' 311450 = 26911 := by
  have h := ColtonSieve.blockCount_correct (lo:=303258) (len:=8192) (by decide) (by decide) (by decide)
  rw [r303258] at h
  exact h.trans cert311450.down

private def cert319642 : PLift (26911 + ColtonSieve.blockCount 311450 8192 = 27579) :=
  ⟨by decide +kernel⟩

private theorem r319642 : Nat.primeCounting' 319642 = 27579 := by
  have h := ColtonSieve.blockCount_correct (lo:=311450) (len:=8192) (by decide) (by decide) (by decide)
  rw [r311450] at h
  exact h.trans cert319642.down

private def cert327834 : PLift (27579 + ColtonSieve.blockCount 319642 8192 = 28236) :=
  ⟨by decide +kernel⟩

private theorem r327834 : Nat.primeCounting' 327834 = 28236 := by
  have h := ColtonSieve.blockCount_correct (lo:=319642) (len:=8192) (by decide) (by decide) (by decide)
  rw [r319642] at h
  exact h.trans cert327834.down

private def cert336026 : PLift (28236 + ColtonSieve.blockCount 327834 8192 = 28873) :=
  ⟨by decide +kernel⟩

private theorem r336026 : Nat.primeCounting' 336026 = 28873 := by
  have h := ColtonSieve.blockCount_correct (lo:=327834) (len:=8192) (by decide) (by decide) (by decide)
  rw [r327834] at h
  exact h.trans cert336026.down

private def cert344218 : PLift (28873 + ColtonSieve.blockCount 336026 8192 = 29517) :=
  ⟨by decide +kernel⟩

private theorem r344218 : Nat.primeCounting' 344218 = 29517 := by
  have h := ColtonSieve.blockCount_correct (lo:=336026) (len:=8192) (by decide) (by decide) (by decide)
  rw [r336026] at h
  exact h.trans cert344218.down

private def cert352410 : PLift (29517 + ColtonSieve.blockCount 344218 8192 = 30168) :=
  ⟨by decide +kernel⟩

private theorem r352410 : Nat.primeCounting' 352410 = 30168 := by
  have h := ColtonSieve.blockCount_correct (lo:=344218) (len:=8192) (by decide) (by decide) (by decide)
  rw [r344218] at h
  exact h.trans cert352410.down

private def cert360602 : PLift (30168 + ColtonSieve.blockCount 352410 8192 = 30798) :=
  ⟨by decide +kernel⟩

private theorem r360602 : Nat.primeCounting' 360602 = 30798 := by
  have h := ColtonSieve.blockCount_correct (lo:=352410) (len:=8192) (by decide) (by decide) (by decide)
  rw [r352410] at h
  exact h.trans cert360602.down

private def cert368794 : PLift (30798 + ColtonSieve.blockCount 360602 8192 = 31443) :=
  ⟨by decide +kernel⟩

private theorem r368794 : Nat.primeCounting' 368794 = 31443 := by
  have h := ColtonSieve.blockCount_correct (lo:=360602) (len:=8192) (by decide) (by decide) (by decide)
  rw [r360602] at h
  exact h.trans cert368794.down

private def cert376986 : PLift (31443 + ColtonSieve.blockCount 368794 8192 = 32069) :=
  ⟨by decide +kernel⟩

private theorem r376986 : Nat.primeCounting' 376986 = 32069 := by
  have h := ColtonSieve.blockCount_correct (lo:=368794) (len:=8192) (by decide) (by decide) (by decide)
  rw [r368794] at h
  exact h.trans cert376986.down

private def cert385178 : PLift (32069 + ColtonSieve.blockCount 376986 8192 = 32698) :=
  ⟨by decide +kernel⟩

private theorem r385178 : Nat.primeCounting' 385178 = 32698 := by
  have h := ColtonSieve.blockCount_correct (lo:=376986) (len:=8192) (by decide) (by decide) (by decide)
  rw [r376986] at h
  exact h.trans cert385178.down

private def cert393370 : PLift (32698 + ColtonSieve.blockCount 385178 8192 = 33345) :=
  ⟨by decide +kernel⟩

private theorem r393370 : Nat.primeCounting' 393370 = 33345 := by
  have h := ColtonSieve.blockCount_correct (lo:=385178) (len:=8192) (by decide) (by decide) (by decide)
  rw [r385178] at h
  exact h.trans cert393370.down

private def cert401562 : PLift (33345 + ColtonSieve.blockCount 393370 8192 = 33970) :=
  ⟨by decide +kernel⟩

private theorem r401562 : Nat.primeCounting' 401562 = 33970 := by
  have h := ColtonSieve.blockCount_correct (lo:=393370) (len:=8192) (by decide) (by decide) (by decide)
  rw [r393370] at h
  exact h.trans cert401562.down

private def cert409754 : PLift (33970 + ColtonSieve.blockCount 401562 8192 = 34590) :=
  ⟨by decide +kernel⟩

private theorem r409754 : Nat.primeCounting' 409754 = 34590 := by
  have h := ColtonSieve.blockCount_correct (lo:=401562) (len:=8192) (by decide) (by decide) (by decide)
  rw [r401562] at h
  exact h.trans cert409754.down

private def cert417946 : PLift (34590 + ColtonSieve.blockCount 409754 8192 = 35224) :=
  ⟨by decide +kernel⟩

private theorem r417946 : Nat.primeCounting' 417946 = 35224 := by
  have h := ColtonSieve.blockCount_correct (lo:=409754) (len:=8192) (by decide) (by decide) (by decide)
  rw [r409754] at h
  exact h.trans cert417946.down

private def cert426138 : PLift (35224 + ColtonSieve.blockCount 417946 8192 = 35862) :=
  ⟨by decide +kernel⟩

private theorem r426138 : Nat.primeCounting' 426138 = 35862 := by
  have h := ColtonSieve.blockCount_correct (lo:=417946) (len:=8192) (by decide) (by decide) (by decide)
  rw [r417946] at h
  exact h.trans cert426138.down

private def cert434330 : PLift (35862 + ColtonSieve.blockCount 426138 8192 = 36508) :=
  ⟨by decide +kernel⟩

private theorem r434330 : Nat.primeCounting' 434330 = 36508 := by
  have h := ColtonSieve.blockCount_correct (lo:=426138) (len:=8192) (by decide) (by decide) (by decide)
  rw [r426138] at h
  exact h.trans cert434330.down

private def cert442522 : PLift (36508 + ColtonSieve.blockCount 434330 8192 = 37137) :=
  ⟨by decide +kernel⟩

private theorem r442522 : Nat.primeCounting' 442522 = 37137 := by
  have h := ColtonSieve.blockCount_correct (lo:=434330) (len:=8192) (by decide) (by decide) (by decide)
  rw [r434330] at h
  exact h.trans cert442522.down

private def cert450714 : PLift (37137 + ColtonSieve.blockCount 442522 8192 = 37769) :=
  ⟨by decide +kernel⟩

private theorem r450714 : Nat.primeCounting' 450714 = 37769 := by
  have h := ColtonSieve.blockCount_correct (lo:=442522) (len:=8192) (by decide) (by decide) (by decide)
  rw [r442522] at h
  exact h.trans cert450714.down

private def cert458906 : PLift (37769 + ColtonSieve.blockCount 450714 8192 = 38378) :=
  ⟨by decide +kernel⟩

private theorem r458906 : Nat.primeCounting' 458906 = 38378 := by
  have h := ColtonSieve.blockCount_correct (lo:=450714) (len:=8192) (by decide) (by decide) (by decide)
  rw [r450714] at h
  exact h.trans cert458906.down

private def cert467098 : PLift (38378 + ColtonSieve.blockCount 458906 8192 = 38990) :=
  ⟨by decide +kernel⟩

private theorem r467098 : Nat.primeCounting' 467098 = 38990 := by
  have h := ColtonSieve.blockCount_correct (lo:=458906) (len:=8192) (by decide) (by decide) (by decide)
  rw [r458906] at h
  exact h.trans cert467098.down

private def cert475290 : PLift (38990 + ColtonSieve.blockCount 467098 8192 = 39640) :=
  ⟨by decide +kernel⟩

private theorem r475290 : Nat.primeCounting' 475290 = 39640 := by
  have h := ColtonSieve.blockCount_correct (lo:=467098) (len:=8192) (by decide) (by decide) (by decide)
  rw [r467098] at h
  exact h.trans cert475290.down

private def cert483482 : PLift (39640 + ColtonSieve.blockCount 475290 8192 = 40276) :=
  ⟨by decide +kernel⟩

private theorem r483482 : Nat.primeCounting' 483482 = 40276 := by
  have h := ColtonSieve.blockCount_correct (lo:=475290) (len:=8192) (by decide) (by decide) (by decide)
  rw [r475290] at h
  exact h.trans cert483482.down

private def cert491674 : PLift (40276 + ColtonSieve.blockCount 483482 8192 = 40897) :=
  ⟨by decide +kernel⟩

private theorem r491674 : Nat.primeCounting' 491674 = 40897 := by
  have h := ColtonSieve.blockCount_correct (lo:=483482) (len:=8192) (by decide) (by decide) (by decide)
  rw [r483482] at h
  exact h.trans cert491674.down

private def cert494563 : PLift (40897 + ColtonSieve.blockCount 491674 2889 = 41111) :=
  ⟨by decide +kernel⟩

private theorem r494563 : Nat.primeCounting' 494563 = 41111 := by
  have h := ColtonSieve.blockCount_correct (lo:=491674) (len:=2889) (by decide) (by decide) (by decide)
  rw [r491674] at h
  exact h.trans cert494563.down

private def cert494567 : PLift (41111 + ColtonSieve.blockCount 494563 4 = 41112) :=
  ⟨by decide +kernel⟩

private theorem r494567 : Nat.primeCounting' 494567 = 41112 := by
  have h := ColtonSieve.blockCount_correct (lo:=494563) (len:=4) (by decide) (by decide) (by decide)
  rw [r494563] at h
  exact h.trans cert494567.down

private theorem prime41112 : Nat.nth Nat.Prime 41111 = 494563 := by
  rw [← r494563]
  exact Nat.nth_count (by norm_num)

private theorem prime41113 : Nat.nth Nat.Prime 41112 = 494567 := by
  rw [← r494567]
  exact Nat.nth_count (by norm_num)

end PrimeQuotientDrop

theorem OMA.solution : OMA.R_OeisA111114_conjecture_R1.H1 := by
  intro N hN
  refine ⟨41112, by omega, by decide, ?_⟩
  change Nat.nth Nat.Prime 41112 / Nat.primeCounting' 41114 <
    Nat.nth Nat.Prime 41111 / Nat.primeCounting' 41113
  rw [PrimeQuotientDrop.prime41112, PrimeQuotientDrop.prime41113,
    PrimeQuotientDrop.r41113, PrimeQuotientDrop.r41114]
  decide
