import OMAStatements.S_oeis_a263020
import Mathlib

/-!
The counterexample is 2933100. The table certifies the prime counts at triangular
and pentagonal sample points by sieving consecutive intervals. Each bit marks a
composite number, with 0 and 1 marked separately. The sieve and two-pointer scan
reuse the method of the A263107 proof.

The scan uses monotonicity to discard a row or column at every comparison.
Both last certified counts exceed 2933100, which bounds all possible indices.
-/
namespace OMA.P_oeis_a263020

private def rep (p count : ℕ) : ℕ :=
  ((1 <<< (p * count)) - 1) / ((1 <<< p) - 1)

private theorem rep_sum {p : ℕ} (hp : 0 < p) (n : ℕ) :
    rep p n = ∑ i ∈ Finset.range n, (2 ^ p : ℕ) ^ i := by
  have hp' : 2 ≤ (2 : ℕ) ^ p := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ p by omega)
  rw [Nat.geomSum_eq hp', rep, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_mul]

private theorem rep_succ {p : ℕ} (hp : 0 < p) (n : ℕ) :
    rep p (n + 1) = 2 ^ p * rep p n + 1 := by
  rw [rep_sum hp, rep_sum hp, Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ', add_comm]

private theorem rep_bit {p : ℕ} (hp : 0 < p) (n i : ℕ) :
    (rep p n).testBit i = true ↔ ∃ j < n, i = p * j := by
  induction n generalizing i with
  | zero => simp [rep]
  | succ n ih =>
    have htwo : 1 < (2 : ℕ) ^ p := by
      simpa using Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hp
    rw [rep_succ hp, Nat.testBit_two_pow_mul_add _ htwo]
    by_cases hi : i < p
    · rw [if_pos hi, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · intro h
        exact ⟨0, by omega, by simp [h]⟩
      · rintro ⟨j, _, hj⟩
        by_contra h
        have hj1 : 1 ≤ j := by
          by_contra! hz
          have : j = 0 := by omega
          simp [this, h] at hj
        have := Nat.mul_le_mul_left p hj1
        omega
    · rw [if_neg hi, ih]
      constructor
      · rintro ⟨j, hj, he⟩
        exact ⟨j + 1, by omega, by rw [Nat.mul_succ]; omega⟩
      · rintro ⟨j, hj, he⟩
        cases j with
        | zero => simp at he; omega
        | succ j =>
          rw [Nat.mul_succ] at he
          exact ⟨j, by omega, by omega⟩

private def mask (lo len p : ℕ) : ℕ :=
  let first := max lo (p ^ 2)
  let start := p * ((first + p - 1) / p)
  let off := start - lo
  if off < len then rep p ((len - 1 - off) / p + 1) <<< off else 0

private theorem mask_bit {lo len p i : ℕ} (hp : 0 < p) (hi : i < len) :
    (mask lo len p).testBit i = true ↔ p ^ 2 ≤ lo + i ∧ p ∣ lo + i := by
  let first := max lo (p ^ 2)
  let q := (first + p - 1) / p
  let off := p * q - lo
  have first_le : first ≤ p * q := by
    have h := Nat.mod_add_div (first + p - 1) p
    have hm := Nat.mod_lt (first + p - 1) hp
    change (first + p - 1) % p + p * q = first + p - 1 at h
    omega
  have lo_le : lo ≤ p * q := (le_max_left _ _).trans first_le
  have psq_le : p ^ 2 ≤ p * q := (le_max_right _ _).trans first_le
  have off_eq : p * q = lo + off := by dsimp [off]; omega
  have off_le {r : ℕ} (h : first ≤ p * r) : off ≤ p * r - lo := by
    have hq : q ≤ r := by
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rw [Nat.mul_comm (r + 1), Nat.mul_succ]
      omega
    have := Nat.mul_le_mul_left p hq
    dsimp [off]
    omega
  have fromRight (h : p ^ 2 ≤ lo + i ∧ p ∣ lo + i) : off ≤ i := by
    obtain ⟨r, hr⟩ := h.2
    have hf : first ≤ p * r := max_le (by omega) (by omega)
    have := off_le hf
    omega
  change (if off < len then rep p ((len - 1 - off) / p + 1) <<< off else 0).testBit i = true ↔ _
  by_cases hlen : off < len
  · rw [if_pos hlen, Nat.testBit_shiftLeft]
    by_cases hio : i < off
    · simp [hio, show ¬ (p ^ 2 ≤ lo + i ∧ p ∣ lo + i) from fun h => (not_le_of_gt hio) (fromRight h)]
    · simp only [show i ≥ off by omega, decide_true, Bool.true_and, rep_bit hp]
      constructor
      · rintro ⟨j, _, hj⟩
        refine ⟨by omega, ⟨q + j, ?_⟩⟩
        rw [Nat.mul_add]
        omega
      · rintro h
        have hoi := fromRight h
        obtain ⟨r, hr⟩ := h.2
        have hqr : q ≤ r := by
          by_contra! hc
          have hm := Nat.mul_lt_mul_of_pos_left hc hp
          omega
        let j := r - q
        have hj₁ : p * r = p * q + p * j := by
          rw [← Nat.mul_add]
          congr 1
          dsimp [j]
          omega
        refine ⟨j, ?_, by omega⟩
        apply Nat.lt_succ_iff.mpr
        apply (Nat.le_div_iff_mul_le hp).mpr
        rw [Nat.mul_comm]
        omega
  · simp [hlen, show ¬ (p ^ 2 ≤ lo + i ∧ p ∣ lo + i) from fun h => hlen ((fromRight h).trans_lt hi)]

private def sieve (lo len : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun bits p => bits ||| mask lo len p)
    (if lo = 0 then 3 else if lo = 1 then 1 else 0)

private theorem fold_mask_bit {lo len i : ℕ} (ps : List ℕ) (bits : ℕ) :
    (ps.foldl (fun bits p => bits ||| mask lo len p) bits).testBit i = true ↔
      bits.testBit i = true ∨ ∃ p ∈ ps, (mask lo len p).testBit i = true := by
  induction ps generalizing bits with
  | nil => simp
  | cons p ps ih => simp [ih, or_assoc]

private theorem init_bit (lo i : ℕ) :
    (if lo = 0 then 3 else if lo = 1 then 1 else 0 : ℕ).testBit i = true ↔ lo + i < 2 := by
  have h3 : (3 : ℕ) = 2 ^ 2 - 1 := by decide
  rcases eq_or_ne lo 0 with rfl | h0
  · rw [if_pos (show (0 : ℕ) = 0 from rfl), Nat.zero_add]
    rw [h3, Nat.testBit_two_pow_sub_one]
    simp
  · rcases eq_or_ne lo 1 with rfl | h1
    · simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    · simp [h0, h1, show ¬ lo + i < 2 by omega]

private theorem sieve_bit {lo len i : ℕ} (ps : List ℕ) (hi : i < len)
    {limit : ℕ} (prime_mem : ∀ p, p ∈ ps ↔ p < limit ∧ p.Prime) (hbound : lo + len ≤ limit ^ 2) :
    (sieve lo len ps).testBit i = true ↔ ¬ (lo + i).Prime := by
  rw [sieve, fold_mask_bit, init_bit]
  constructor
  · rintro (hsmall | ⟨p, hm, hbit⟩)
    · exact fun h => (not_le_of_gt hsmall) h.two_le
    · have hp := ((prime_mem p).mp hm).2
      obtain ⟨hlt, hd⟩ := (mask_bit hp.pos hi).mp hbit
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq hp h).mp hd
      have hp2 := hp.two_le
      have hh := Nat.mul_le_mul_left p hp2
      rw [← he, pow_two] at hlt
      omega
  · intro hn
    by_cases hs : lo + i < 2
    · exact Or.inl hs
    · let p := (lo + i).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hsq : p ^ 2 ≤ lo + i := Nat.minFac_sq_le_self (by omega) hn
      have hlim : p < limit := by
        by_contra! h
        have := Nat.pow_le_pow_left h 2
        omega
      exact Or.inr ⟨p, (prime_mem p).mpr ⟨hlim, hp⟩,
        (mask_bit hp.pos hi).mpr ⟨hsq, Nat.minFac_dvd _⟩⟩

private def packed (words m : ℕ) : ℕ := rep 32 words * m

private theorem packed_succ (words m : ℕ) :
    packed (words + 1) m = 2 ^ 32 * packed words m + m := by
  simp only [packed, rep_succ (by decide : 0 < 32), add_mul, one_mul, mul_assoc]

private theorem packed_one (m : ℕ) : packed 1 m = m := by
  rw [show 1 = 0 + 1 by rfl, packed_succ]
  simp [packed, rep]

private def masked (w mask x : ℕ) : ℕ :=
  (x &&& mask) + ((x >>> w) &&& mask)

private theorem masked_le (w m x : ℕ) : masked w m x ≤ 2 * m := by
  have h : masked w m x ≤ m + m := Nat.add_le_add Nat.and_le_right Nat.and_le_right
  omega

private def combine (words w m x : ℕ) : ℕ := masked w (packed words m) x

private theorem combine_one (w m x : ℕ) :
    combine 1 w m x = (x &&& m) + ((x >>> w) &&& m) := by
  simp [combine, packed_one, masked]

private theorem combine_one_lt {w m x : ℕ} (hm : 2 * m < 2 ^ 32) :
    combine 1 w m x < 2 ^ 32 := by
  rw [combine_one]
  exact (Nat.add_le_add Nat.and_le_right Nat.and_le_right).trans_lt (by omega)

private theorem and_cat {a b c d k : ℕ} (ha : a < 2 ^ k) (hc : c < 2 ^ k) :
    (2 ^ k * b + a) &&& (2 ^ k * d + c) = 2 ^ k * (b &&& d) + (a &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.and_le_left.trans_lt ha)]
  split <;> simp

private theorem shift_and_cat {a b c d k w : ℕ} (ha : a < 2 ^ k)
    (hc : c < 2 ^ (k - w)) :
    ((2 ^ k * b + a) >>> w) &&& (2 ^ k * d + c) =
       2 ^ k * ((b >>> w) &&& d) + ((a >>> w) &&& c) := by
  have hc' : c < 2 ^ k := hc.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hc',
    Nat.testBit_two_pow_mul_add _ (Nat.and_le_right.trans_lt hc')]
  by_cases hi : i < k
  · rw [if_pos hi, if_pos hi, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hw : w + i < k
    · rw [if_pos hw]
    · have hzero : c.testBit i = false := Nat.testBit_lt_two_pow
        (hc.trans_le (Nat.pow_le_pow_right (by decide) (show k - w ≤ i by omega)))
      simp [hzero]
  · rw [if_neg hi, if_neg hi, if_neg (show ¬ w + i < k by omega),
      Nat.testBit_and, Nat.testBit_shiftRight, show w + i - k = w + (i-k) by omega]

private theorem masked_cat {k w x y m n : ℕ} (hx : x < 2 ^ k)
    (hm : m < 2 ^ (k - w)) :
    masked w (2 ^ k * n + m) (2 ^ k * y + x) =
      2 ^ k * masked w n y + masked w m x := by
  have hm' : m < 2 ^ k := hm.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  unfold masked
  rw [and_cat hx hm', shift_and_cat hx hm]
  ring

private theorem combine_cat (words w m x y : ℕ) (hx : x < 2 ^ 32)
    (hm : m < 2 ^ (32 - w)) :
    combine (words + 1) w m (2 ^ 32 * y + x) =
      2 ^ 32 * combine words w m y + combine 1 w m x := by
  rw [combine, packed_succ, masked_cat hx hm]
  simp only [combine, packed_one]

private def squash (words x : ℕ) : ℕ :=
  let x := combine words 1 1431655765 x
  let x := combine words 2 858993459 x
  let x := combine words 4 252645135 x
  let x := combine words 8 16711935 x
  combine words 16 65535 x

private theorem squash_cat (words x y : ℕ) (hx : x < 2 ^ 32) :
    squash (words + 1) (2 ^ 32 * y + x) = 2 ^ 32 * squash words y + squash 1 x := by
  unfold squash
  dsimp only
  rw [combine_cat _ _ _ _ _ hx (by decide),
    combine_cat _ _ _ _ _ (combine_one_lt (by decide)) (by decide),
    combine_cat _ _ _ _ _ (combine_one_lt (by decide)) (by decide),
    combine_cat _ _ _ _ _ (combine_one_lt (by decide)) (by decide),
    combine_cat _ _ _ _ _ (combine_one_lt (by decide)) (by decide)]

private def bitCount (n x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (x.testBit i).toNat

private theorem cpop_is_bitCount (n x : ℕ) :
    (BitVec.ofNat n x).cpop.toNat = bitCount n x := by
  rw [BitVec.toNat_cpop]
  have h (j : ℕ) (hj : j ≤ n) :
      (BitVec.ofNat n x).cpopNatRec j 0 = bitCount j x := by
    induction j with
    | zero => simp [bitCount, BitVec.cpopNatRec]
    | succ j ih =>
      rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_add, ih (by omega),
        bitCount, bitCount, Finset.sum_range_succ]
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow,
        decide_eq_true (show j < n by omega), Bool.true_and]
  exact h n le_rfl

private theorem bitCount_split (n m x : ℕ) :
    bitCount (n + m) x = bitCount n (x % 2 ^ n) + bitCount m (x / 2 ^ n) := by
  unfold bitCount
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Nat.testBit_div_two_pow, Nat.add_comm]

private theorem bitCount_le (n x : ℕ) : bitCount n x ≤ n := by
  rw [← cpop_is_bitCount]
  exact BitVec.toNat_cpop_le _


private def byteMask (words m : ℕ) : ℕ := rep 8 words * m

private theorem byteMask_succ (words m : ℕ) :
    byteMask (words + 1) m = 2 ^ 8 * byteMask words m + m := by
  simp only [byteMask, rep_succ (by decide : 0 < 8), add_mul, one_mul, mul_assoc]

private theorem byteMask_one (m : ℕ) : byteMask 1 m = m := by
  rw [show 1 = 0 + 1 by rfl, byteMask_succ]
  simp [byteMask, rep]

private def byteStep (words w m x : ℕ) : ℕ := masked w (byteMask words m) x

private theorem byteStep_one_lt {w m x : ℕ} (hm : 2 * m < 256) :
    byteStep 1 w m x < 256 := by
  rw [byteStep, byteMask_one]
  exact (masked_le w m x).trans_lt hm

private theorem byteStep_cat (words w m x y : ℕ) (hx : x < 256)
    (hm : m < 2 ^ (8 - w)) :
    byteStep (words + 1) w m (256 * y + x) =
      256 * byteStep words w m y + byteStep 1 w m x := by
  rw [byteStep, byteMask_succ, show (256 : ℕ) = 2 ^ 8 by decide,
    masked_cat (k := 8) hx hm]
  simp only [byteStep, byteMask_one]

private def squashBytes (words x : ℕ) : ℕ :=
  byteStep words 4 15 (byteStep words 2 51 (byteStep words 1 85 x))

private theorem squashBytes_cat (words x y : ℕ) (hx : x < 256) :
    squashBytes (words + 1) (256 * y + x) =
      256 * squashBytes words y + squashBytes 1 x := by
  unfold squashBytes
  rw [byteStep_cat _ _ _ _ _ hx (by decide),
    byteStep_cat _ _ _ _ _ (byteStep_one_lt (by decide)) (by decide),
    byteStep_cat _ _ _ _ _ (byteStep_one_lt (by decide)) (by decide)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem squashByte (x : ℕ) (hx : x < 256) :
    squashBytes 1 x = bitCount 8 x := by
  have certificate : ∀ v : Fin 256,
      squashBytes 1 v.val = (BitVec.ofNat 8 v.val).cpop.toNat := by decide +kernel
  rw [← cpop_is_bitCount]
  exact certificate ⟨x, hx⟩

private theorem masked_add_fields {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    masked w (2 ^ w - 1) (2 ^ w * y + x) = x + y := by
  rw [masked, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.mul_add_mod, Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt hx, Nat.add_zero, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem add_bytes (a b c d : ℕ) (ha : a < 256) (hb : b < 256)
    (hc : c < 256) (hd : d < 256) :
    masked 8 16711935 (256 * (256 * (256 * d + c) + b) + a) =
      65536 * (c + d) + (a + b) := by
  rw [show 256 * (256 * (256 * d + c) + b) + a =
      2 ^ 16 * (256 * d + c) + (256 * b + a) by omega]
  rw [show (16711935 : ℕ) = 2 ^ 16 * (2 ^ 8 - 1) + (2 ^ 8 - 1) by decide]
  have hlo : 256 * b + a < 2 ^ 16 := by omega
  rw [masked_cat (k := 16) hlo (by decide), show (256 : ℕ) = 2 ^ 8 by decide,
    masked_add_fields (w := 8) hc hd,
    masked_add_fields (w := 8) ha hb]
  norm_num

private theorem squash_one (x : ℕ) (hx : x < 2 ^ 32) :
    squash 1 x = bitCount 32 x := by
  let a := x % 256
  let q := x / 256
  let b := q % 256
  let r := q / 256
  let c := r % 256
  let d := r / 256
  have aBound : a < 256 := Nat.mod_lt _ (by decide)
  have bBound : b < 256 := Nat.mod_lt _ (by decide)
  have cBound : c < 256 := Nat.mod_lt _ (by decide)
  have dBound : d < 256 := by
    dsimp only [d, r, q]
    omega
  have eq0 : 256 * q + a = x := by
    simpa only [q, a, add_comm] using Nat.mod_add_div x 256
  have eq1 : 256 * r + b = q := by
    simpa only [r, b, add_comm] using Nat.mod_add_div q 256
  have eq2 : 256 * d + c = r := by
    simpa only [d, c, add_comm] using Nat.mod_add_div r 256
  have hpacked : squashBytes 4 x =
      256 * (256 * (256 * bitCount 8 d + bitCount 8 c) + bitCount 8 b) + bitCount 8 a := by
    rw [← eq0, squashBytes_cat _ _ _ aBound, ← eq1, squashBytes_cat _ _ _ bBound,
      ← eq2, squashBytes_cat _ _ _ cBound]
    rw [squashByte _ aBound, squashByte _ bBound, squashByte _ cBound, squashByte _ dBound]
  have four : bitCount 32 x = bitCount 8 a + (bitCount 8 b + (bitCount 8 c + bitCount 8 d)) := by
    rw [show 32 = 8 + 24 by rfl, bitCount_split, show 24 = 8 + 16 by rfl, bitCount_split,
      show 16 = 8 + 8 by rfl, bitCount_split]
    rfl
  change masked 16 65535 (masked 8 16711935 (squashBytes 4 x)) = _
  rw [hpacked, add_bytes _ _ _ _ (by have := bitCount_le 8 a; omega)
      (by have := bitCount_le 8 b; omega) (by have := bitCount_le 8 c; omega)
      (by have := bitCount_le 8 d; omega)]
  rw [show (65535 : ℕ) = 2 ^ 16 - 1 by decide, show (65536 : ℕ) = 2 ^ 16 by decide]
  rw [masked_add_fields (w := 16)
    (by have := bitCount_le 8 a; have := bitCount_le 8 b; omega)
    (by have := bitCount_le 8 c; have := bitCount_le 8 d; omega), four]
  omega

private theorem squash_mod (words x : ℕ) :
    squash words x % 4294967295 = bitCount (32 * words) x % 4294967295 := by
  induction words generalizing x with
  | zero => simp [squash, combine, packed, rep, masked, bitCount]
  | succ w ih =>
    let lo := x % 2 ^ 32
    let hi := x / 2 ^ 32
    have hh : 2 ^ 32 * hi + lo = x := by
      simpa only [lo, hi, add_comm] using Nat.mod_add_div x (2 ^ 32)
    have hlo : lo < 2 ^ 32 := Nat.mod_lt _ (by decide)
    rw [show 32 * (w + 1) = 32 + 32*w by omega, bitCount_split]
    conv_lhs => arg 1; arg 2; rw [← hh]
    rw [squash_cat _ _ _ hlo, squash_one _ hlo]
    have hfold : (2 ^ 32 * squash w hi + bitCount 32 lo) % 4294967295 =
        (squash w hi % 4294967295 + bitCount 32 lo) % 4294967295 := by
      rw [Nat.add_mod, Nat.mul_mod, show (2 : ℕ) ^ 32 % 4294967295 = 1 by decide, one_mul,
        Nat.mod_mod, ← Nat.add_mod]
      simp
    rw [hfold, ih, Nat.mod_add_mod, Nat.add_comm]

private theorem bitCount_clip {n k x : ℕ} (hk : n ≤ k) :
    bitCount k (x % 2 ^ n) = bitCount n x := by
  rw [show k = n + (k - n) by omega, bitCount_split, Nat.mod_mod,
    Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))]
  have hclip : bitCount n (x % 2 ^ n) = bitCount n x := by
    unfold bitCount
    apply Finset.sum_congr rfl
    intro i hi
    simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]
  rw [hclip]
  simp only [bitCount, Nat.zero_testBit, Bool.toNat_false, Finset.sum_const_zero, add_zero]

private def fastCount (len bits : ℕ) : ℕ :=
  squash ((len + 31) / 32) (bits &&& ((1 <<< len) - 1)) % 4294967295

private theorem fastCount_spec {len : ℕ} (h : len < 4294967295) (bits : ℕ) :
    fastCount len bits = bitCount len bits := by
  rw [fastCount, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    squash_mod, bitCount_clip (by omega), Nat.mod_eq_of_lt ((bitCount_le _ _).trans_lt h)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def primes : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
  109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
  439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
  523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
  709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
  907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
  1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
  1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193,
  1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
  1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493,
  1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
  1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699,
  1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
  1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931,
  1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029,
  2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137,
  2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
  2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357,
  2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459,
  2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
  2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693,
  2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791,
  2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
  2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023,
  3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
  3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271,
  3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373,
  3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511,
  3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
  3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709,
  3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833,
  3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931,
  3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
  4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177,
  4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283,
  4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423,
  4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547,
  4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657,
  4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789,
  4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931,
  4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011,
  5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147,
  5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279,
  5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413,
  5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507,
  5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647,
  5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743,
  5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857,
  5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007,
  6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121,
  6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247,
  6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343,
  6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473,
  6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607,
  6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733,
  6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857,
  6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971,
  6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079
]

private theorem encode_bit (ps : List ℕ) (n bits : ℕ) :
    (ps.foldl (fun acc p => acc ||| (1 <<< p)) bits).testBit n = true ↔
      bits.testBit n = true ∨ n ∈ ps := by
  induction ps generalizing bits with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    rw [eq_comm (a := p) (b := n), or_assoc]

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
    79, 83, 89, 97]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_mem (p : ℕ) : p ∈ smallPrimes ↔ p < 100 ∧ p.Prime := by
  have bounds : smallPrimes.all (· < 100) = true := by decide
  by_cases hp : p < 100
  · have h : ∀ q : Fin 100, q.val ∈ smallPrimes ↔ q.val.Prime := by decide +kernel
    simpa [hp] using h ⟨p, hp⟩
  · simp [hp, show p ∉ smallPrimes from fun hm => hp (of_decide_eq_true (List.all_eq_true.mp bounds _ hm))]

private theorem ones_bit (n i : ℕ) :
    (((1 : ℕ) <<< n) - 1).testBit i = decide (i < n) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem prime_mem (p : ℕ) : p ∈ primes ↔ p < 7100 ∧ p.Prime := by
  have bounds : primes.all (· < 7100) = true := by decide +kernel
  have enc : primes.foldl (fun bits p => bits ||| (1 <<< p)) 0 =
      ((1 <<< 7100) - 1) ^^^ sieve 0 7100 smallPrimes := by decide +kernel
  by_cases hp : p < 7100
  · have hc := sieve_bit smallPrimes hp small_mem (by decide : 0 + 7100 ≤ 100 ^ 2)
    have h := encode_bit primes p 0
    rw [enc, Nat.testBit_xor, ones_bit,
      show decide (p < 7100) = true from decide_eq_true hp] at h
    cases hb : (sieve 0 7100 smallPrimes).testBit p <;> simp_all
  · simp [hp, show p ∉ primes from fun hm => hp (of_decide_eq_true (List.all_eq_true.mp bounds _ hm))]

private theorem countBits {lo width bits : ℕ}
    (hbits : ∀ i < width, bits.testBit i = true ↔ ¬ (lo + i).Prime) :
    ∀ i ≤ width, Nat.primeCounting' (lo + i) =
      Nat.primeCounting' lo + (i - bitCount i bits) := by
  intro i
  induction i with
  | zero => simp [bitCount]
  | succ i ih =>
    intro hi
    have hik : i < width := by omega
    have hrec := ih (Nat.le_of_lt hik)
    unfold Nat.primeCounting' at *
    rw [← Nat.add_assoc, Nat.count_succ, hrec]
    have hbound := bitCount_le i bits
    unfold bitCount at hbound ⊢
    rw [Finset.sum_range_succ]
    specialize hbits i hik
    cases hb : bits.testBit i with
    | false =>
      have hp : (lo+i).Prime := by simpa [hb] using hbits
      simp [hp]
      omega
    | true =>
      have hp : ¬ (lo+i).Prime := by simpa [hb] using hbits
      simp [hp]

private def endpoint (scale i : ℕ) : ℕ :=
  if scale = 1 then i * (i + 1) / 2 + 1 else i * (3 * i - 1) / 2 + 1

private theorem endpoint_mono (scale : ℕ) : Monotone (endpoint scale) := by
  intro a b hab
  simp only [endpoint]
  split
  · exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul hab (by omega))) 1
  · exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul hab (by omega))) 1

private def checkSamples (lo len bits scale : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | i, left, base, v :: vs =>
    let x := endpoint scale i
    let count := x - left - fastCount (x - left) (bits >>> (left - lo))
    decide (left ≤ x ∧ x ≤ lo + len ∧ v = base + count) &&
      checkSamples lo len bits scale (i + 1) x v vs

private theorem checkSamples_spec {lo len bits scale : ℕ}
    (correct : ∀ left x, lo ≤ left → left ≤ x → x ≤ lo + len →
      Nat.primeCounting' x = Nat.primeCounting' left +
        (x - left - fastCount (x - left) (bits >>> (left - lo)))) :
    ∀ (i left base : ℕ) (vs : List ℕ), lo ≤ left → Nat.primeCounting' left = base →
      checkSamples lo len bits scale i left base vs = true →
      vs = (List.range' i vs.length).map (Nat.primeCounting' ∘ endpoint scale) := by
  intro i left base vs
  induction vs generalizing i left base with
  | nil => simp [checkSamples]
  | cons v vs ih =>
    intro hleft hbase h
    simp only [checkSamples, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hle, hhi, hv⟩, hrest⟩ := h
    have hv' := correct left (endpoint scale i) hleft hle hhi
    rw [hbase, ← hv] at hv'
    rw [List.length_cons, List.range'_succ, List.map_cons]
    exact congrArg₂ List.cons hv'.symm (ih _ _ _ (hleft.trans hle) hv' hrest)

private structure Row where
  nextBase : ℕ
  a : List ℕ
  b : List ℕ

private def width : ℕ := 262144

private def checkRow (lo i j base : ℕ) (r : Row) : Bool :=
  let bits := sieve lo width primes
  (decide (lo + width ≤ 7100 ^ 2 ∧ r.nextBase = base + (width - fastCount width bits)) &&
    checkSamples lo width bits 1 i lo base r.a) &&
    checkSamples lo width bits 3 j lo base r.b

private def Certificate : ℕ → ℕ → ℕ → ℕ → List Row → Prop
  | _, _, _, _, [] => True
  | lo, i, j, base, r :: rs =>
    checkRow lo i j base r = true ∧
      Certificate (lo + width) (i + r.a.length) (j + r.b.length) r.nextBase rs

private def aValues (rows : List Row) : List ℕ := rows.flatMap Row.a
private def bValues (rows : List Row) : List ℕ := rows.flatMap Row.b

private theorem certificate_spec (rows : List Row) (lo i j base : ℕ)
    (hbase : Nat.primeCounting' lo = base) (h : Certificate lo i j base rows) :
    aValues rows = (List.range' i (aValues rows).length).map
        (Nat.primeCounting' ∘ endpoint 1) ∧
      bValues rows = (List.range' j (bValues rows).length).map
        (Nat.primeCounting' ∘ endpoint 3) := by
  induction rows generalizing lo i j base with
  | nil => simp [aValues, bValues]
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := h
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with ⟨⟨⟨hbound, hnext⟩, hA⟩, hB⟩
    let bits := sieve lo width primes
    have hpi (t : ℕ) (ht : t ≤ width) :
        Nat.primeCounting' (lo + t) = base + (t - fastCount t bits) := by
      have ht' : t < 4294967295 := ht.trans_lt (by decide)
      rw [fastCount_spec ht', ← hbase]
      exact countBits (fun k hk => sieve_bit primes hk prime_mem hbound) t ht
    have interval (left x : ℕ) (hl : lo ≤ left) (hle : left ≤ x) (hhi : x ≤ lo + width) :
        Nat.primeCounting' x = Nat.primeCounting' left +
          (x - left - fastCount (x - left) (bits >>> (left - lo))) := by
      have hd : x - left < 4294967295 := by
        have : width < 4294967295 := by decide
        omega
      rw [fastCount_spec hd]
      have hs (k : ℕ) (hk : k < x - left) :
          (bits >>> (left - lo)).testBit k = true ↔ ¬ (left + k).Prime := by
        rw [Nat.testBit_shiftRight]
        have hidx : left - lo + k < width := by omega
        have hp := sieve_bit primes hidx prime_mem hbound
        change bits.testBit (left - lo + k) = true ↔ _ at hp
        rw [show lo + (left - lo + k) = left + k by omega] at hp
        exact hp
      have h := countBits (lo := left) (width := x - left) hs _ le_rfl
      simpa only [show left + (x - left) = x by omega] using h
    have hA' := checkSamples_spec interval i lo base r.a le_rfl hbase hA
    have hB' := checkSamples_spec interval j lo base r.b le_rfl hbase hB
    have hnext' : Nat.primeCounting' (lo + width) = r.nextBase :=
      (hpi width le_rfl).trans hnext.symm
    obtain ⟨hAs, hBs⟩ := ih _ _ _ _ hnext' hrs
    constructor
    · change r.a ++ aValues rs = _
      rw [show aValues (r :: rs) = r.a ++ aValues rs by rfl, List.length_append,
        ← List.range'_append_1, List.map_append]
      exact congrArg₂ (· ++ ·) hA' hAs
    · change r.b ++ bValues rs = _
      rw [show bValues (r :: rs) = r.b ++ bValues rs by rfl, List.length_append,
        ← List.range'_append_1, List.map_append]
      exact congrArg₂ (· ++ ·) hB' hBs

private def noSum (n : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | _, _, [] => true
  | 0, _ :: _, _ :: _ => false
  | fuel + 1, a :: as, b :: bs =>
    if a + b < n then noSum n fuel as (b :: bs)
    else if n < a + b then noSum n fuel (a :: as) bs
    else false

private theorem noSum_sound {n fuel : ℕ} {as bs : List ℕ}
    (ha : as.Pairwise (· ≤ ·)) (hb : bs.Pairwise (· ≥ ·)) (ht : noSum n fuel as bs = true) :
    ∀ x ∈ as, ∀ y ∈ bs, x + y ≠ n := by
  induction fuel generalizing as bs with
  | zero =>
    cases as <;> cases bs <;> simp_all [noSum]
  | succ fuel ih =>
    cases as with
    | nil => simp
    | cons a as =>
      cases bs with
      | nil => simp
      | cons b bs =>
        obtain ⟨hAa, hAs⟩ := List.pairwise_cons.mp ha
        obtain ⟨hBb, hBs⟩ := List.pairwise_cons.mp hb
        simp only [noSum] at ht
        by_cases h₁ : a + b < n
        · rw [if_pos h₁] at ht
          have rest := ih hAs hb ht
          intro x hx y hy
          rcases List.mem_cons.mp hx with rfl | hx
          · have hyb : y ≤ b := by
              rcases List.mem_cons.mp hy with rfl | hy
              · exact le_rfl
              · exact hBb y hy
            omega
          · exact rest x hx y hy
        · rw [if_neg h₁] at ht
          by_cases h₂ : n < a + b
          · rw [if_pos h₂] at ht
            have rest := ih ha hBs ht
            intro x hx y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · have hxa : a ≤ x := by
                rcases List.mem_cons.mp hx with rfl | hx
                · exact le_rfl
                · exact hAa x hx
              omega
            · exact rest x hx y hy
          · simp [h₂] at ht

private theorem values_sorted (s scale n : ℕ) :
    ((List.range' s n).map (Nat.primeCounting' ∘ endpoint scale)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact (List.pairwise_le_range' 1).imp
    (fun h => Nat.monotone_primeCounting' (endpoint_mono scale h))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def row0 : Row :=
  ⟨23000, [
  0, 2, 3, 4, 6, 8, 9, 11, 14, 16, 18, 21, 24, 27,
  30, 32, 36, 39, 42, 46, 50, 54, 58, 62, 66, 70, 74, 79,
  84, 90, 94, 99, 102, 108, 114, 121, 126, 131, 137, 141, 149, 154,
  160, 166, 174, 180, 188, 193, 200, 205, 216, 220, 226, 235, 242, 250,
  259, 267, 274, 281, 290, 297, 305, 312, 324, 329, 338, 347, 358, 367,
  374, 381, 393, 403, 413, 422, 431, 440, 446, 457, 467, 478, 487, 499,
  510, 522, 531, 541, 552, 564, 574, 587, 596, 607, 617, 629, 640, 650,
  661, 675, 686, 697, 708, 721, 734, 747, 757, 775, 783, 796, 808, 823,
  836, 847, 859, 873, 887, 903, 914, 928, 938, 950, 968, 982, 994, 1007,
  1022, 1035, 1049, 1061, 1076, 1093, 1108, 1124, 1137, 1152, 1170, 1184, 1199, 1217,
  1231, 1246, 1262, 1277, 1290, 1308, 1322, 1336, 1354, 1369, 1383, 1398, 1411, 1430,
  1446, 1463, 1480, 1500, 1518, 1532, 1553, 1570, 1585, 1602, 1619, 1637, 1654, 1669,
  1683, 1701, 1720, 1742, 1757, 1776, 1799, 1816, 1837, 1857, 1875, 1891, 1908, 1926,
  1943, 1961, 1981, 2000, 2020, 2039, 2057, 2080, 2101, 2122, 2137, 2152, 2169, 2188,
  2213, 2230, 2250, 2271, 2293, 2313, 2330, 2352, 2373, 2394, 2416, 2437, 2460, 2484,
  2502, 2524, 2547, 2565, 2591, 2609, 2631, 2654, 2679, 2700, 2721, 2738, 2759, 2781,
  2803, 2825, 2847, 2868, 2893, 2915, 2939, 2963, 2984, 3004, 3022, 3052, 3074, 3095,
  3124, 3147, 3169, 3195, 3217, 3238, 3259, 3282, 3302, 3330, 3352, 3380, 3401, 3424,
  3447, 3476, 3503, 3525, 3553, 3578, 3607, 3632, 3653, 3679, 3707, 3731, 3754, 3780,
  3801, 3829, 3854, 3879, 3907, 3935, 3960, 3990, 4009, 4034, 4059, 4086, 4112, 4140,
  4166, 4196, 4221, 4241, 4266, 4295, 4324, 4352, 4381, 4411, 4444, 4473, 4502, 4522,
  4549, 4572, 4604, 4632, 4660, 4687, 4714, 4739, 4765, 4794, 4822, 4849, 4873, 4905,
  4935, 4963, 4990, 5022, 5051, 5081, 5110, 5141, 5172, 5197, 5224, 5254, 5289, 5319,
  5349, 5375, 5406, 5437, 5465, 5497, 5521, 5557, 5585, 5615, 5641, 5679, 5709, 5741,
  5776, 5811, 5836, 5870, 5903, 5933, 5962, 5996, 6033, 6060, 6091, 6120, 6152, 6179,
  6214, 6243, 6273, 6304, 6333, 6369, 6407, 6434, 6462, 6492, 6526, 6563, 6595, 6623,
  6656, 6691, 6727, 6762, 6794, 6822, 6855, 6885, 6914, 6949, 6985, 7016, 7053, 7091,
  7128, 7164, 7197, 7232, 7260, 7295, 7330, 7363, 7399, 7434, 7472, 7503, 7537, 7570,
  7606, 7649, 7681, 7713, 7746, 7782, 7813, 7852, 7885, 7926, 7965, 8000, 8038, 8078,
  8109, 8145, 8178, 8214, 8250, 8283, 8321, 8357, 8393, 8429, 8464, 8502, 8542, 8569,
  8605, 8644, 8686, 8726, 8763, 8798, 8835, 8869, 8908, 8949, 8991, 9032, 9065, 9102,
  9143, 9184, 9222, 9261, 9299, 9339, 9373, 9410, 9443, 9482, 9526, 9563, 9600, 9641,
  9675, 9716, 9759, 9804, 9841, 9872, 9911, 9952, 9989, 10031, 10073, 10108, 10151, 10193,
  10229, 10264, 10306, 10344, 10388, 10430, 10465, 10508, 10549, 10586, 10627, 10668, 10708, 10752,
  10790, 10828, 10868, 10909, 10958, 10995, 11033, 11076, 11121, 11159, 11200, 11243, 11282, 11326,
  11367, 11411, 11458, 11501, 11543, 11583, 11630, 11671, 11712, 11756, 11800, 11843, 11885, 11920,
  11969, 12007, 12055, 12100, 12146, 12186, 12232, 12271, 12314, 12355, 12403, 12448, 12488, 12535,
  12572, 12617, 12665, 12714, 12761, 12805, 12846, 12896, 12934, 12978, 13022, 13071, 13117, 13166,
  13210, 13252, 13289, 13337, 13378, 13422, 13466, 13516, 13559, 13603, 13651, 13693, 13738, 13789,
  13838, 13886, 13930, 13979, 14030, 14076, 14123, 14168, 14214, 14260, 14307, 14357, 14395, 14441,
  14493, 14535, 14582, 14623, 14677, 14721, 14770, 14817, 14862, 14909, 14955, 15005, 15057, 15094,
  15143, 15185, 15233, 15287, 15332, 15373, 15418, 15465, 15517, 15570, 15615, 15665, 15716, 15765,
  15812, 15864, 15912, 15952, 16002, 16062, 16108, 16150, 16202, 16257, 16313, 16366, 16410, 16451,
  16503, 16558, 16604, 16656, 16706, 16757, 16810, 16869, 16915, 16970, 17014, 17064, 17115, 17172,
  17216, 17267, 17318, 17369, 17424, 17475, 17525, 17573, 17625, 17678, 17726, 17778, 17832, 17884,
  17932, 17988, 18035, 18084, 18141, 18188, 18236, 18289, 18341, 18391, 18446, 18502, 18552, 18611,
  18664, 18716, 18774, 18834, 18887, 18940, 18992, 19036, 19090, 19145, 19202, 19249, 19299, 19349,
  19406, 19454, 19508, 19563, 19624, 19675, 19729, 19787, 19835, 19899, 19947, 20003, 20057, 20113,
  20167, 20220, 20271, 20330, 20389, 20452, 20509, 20563, 20618, 20669, 20715, 20769, 20827, 20880,
  20928, 20983, 21032, 21093, 21148, 21202, 21258, 21314, 21375, 21435, 21488, 21542, 21605, 21659,
  21716, 21773, 21830, 21890, 21953, 22011, 22064, 22114, 22179, 22235, 22288, 22347, 22400, 22466,
  22521, 22577, 22630, 22685, 22749, 22801, 22858, 22914, 22970
], [
  0, 3, 5, 8, 11, 15, 19, 24, 30, 34, 40, 46, 53, 61,
  66, 74, 82, 91, 99, 107, 118, 127, 137, 146, 157, 168, 180, 191,
  203, 217, 224, 240, 255, 267, 280, 293, 308, 324, 335, 352, 367, 381,
  401, 417, 432, 446, 462, 480, 500, 519, 536, 557, 574, 593, 611, 632,
  650, 672, 691, 708, 732, 753, 777, 796, 820, 842, 863, 887, 910, 932,
  953, 981, 1005, 1026, 1051, 1073, 1103, 1127, 1153, 1183, 1208, 1233, 1262, 1288,
  1314, 1338, 1366, 1392, 1420, 1448, 1476, 1511, 1540, 1570, 1599, 1629, 1658, 1683,
  1715, 1750, 1779, 1814, 1848, 1879, 1910, 1939, 1973, 2005, 2039, 2073, 2109, 2141,
  2169, 2203, 2239, 2276, 2310, 2344, 2381, 2417, 2456, 2492, 2527, 2564, 2606, 2641,
  2686, 2719, 2751, 2788, 2828, 2866, 2907, 2947, 2984, 3018, 3063, 3099, 3147, 3186,
  3224, 3263, 3302, 3342, 3385, 3426, 3468, 3514, 3561, 3607, 3645, 3692, 3734, 3778,
  3818, 3861, 3911, 3957, 4001, 4044, 4088, 4135, 4180, 4228, 4266, 4319, 4365, 4417,
  4471, 4515, 4557, 4611, 4656, 4702, 4749, 4794, 4846, 4891, 4944, 4990, 5042, 5093,
  5149, 5196, 5244, 5299, 5349, 5400, 5452, 5505, 5559, 5606, 5658, 5712, 5774, 5828,
  5885, 5939, 5995, 6050, 6100, 6154, 6209, 6261, 6313, 6369, 6427, 6476, 6533, 6594,
  6645, 6706, 6768, 6819, 6874, 6926, 6987, 7048, 7108, 7170, 7232, 7285, 7346, 7404,
  7470, 7525, 7582, 7651, 7707, 7765, 7829, 7887, 7957, 8021, 8082, 8144, 8201, 8265,
  8326, 8388, 8450, 8520, 8572, 8637, 8705, 8774, 8837, 8897, 8974, 9040, 9101, 9170,
  9241, 9304, 9368, 9429, 9499, 9567, 9631, 9697, 9772, 9841, 9902, 9970, 10036, 10106,
  10180, 10239, 10311, 10385, 10455, 10519, 10589, 10661, 10735, 10800, 10868, 10941, 11012, 11084,
  11159, 11228, 11300, 11372, 11453, 11527, 11596, 11671, 11746, 11819, 11894, 11968, 12042, 12120,
  12194, 12265, 12339, 12418, 12490, 12563, 12648, 12729, 12805, 12883, 12955, 13033, 13113, 13196,
  13268, 13342, 13416, 13495, 13572, 13654, 13728, 13818, 13898, 13979, 14065, 14144, 14224, 14301,
  14383, 14466, 14542, 14619, 14704, 14785, 14862, 14948, 15029, 15105, 15184, 15273, 15350, 15425,
  15511, 15601, 15683, 15772, 15854, 15931, 16018, 16110, 16190, 16282, 16379, 16449, 16540, 16631,
  16713, 16802, 16898, 16986, 17069, 17161, 17244, 17333, 17426, 17517, 17600, 17687, 17777, 17868,
  17953, 18041, 18134, 18221, 18309, 18396, 18491, 18580, 18681, 18774, 18871, 18965, 19046, 19141,
  19229, 19317, 19410, 19500, 19601, 19696, 19790, 19885, 19976, 20074, 20165, 20257, 20355, 20463,
  20557, 20648, 20733, 20837, 20921, 21016, 21109, 21204, 21301, 21407, 21497, 21602, 21699, 21800,
  21901, 22002, 22088, 22199, 22292, 22392, 22494, 22589, 22686, 22785, 22884, 22979
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check0 : checkRow 0 1 1 0 row0 = true := by
  decide +kernel

private def row1 : Row :=
  ⟨43390, [
  23024, 23080, 23141, 23197, 23259, 23319, 23375, 23442, 23508, 23564, 23626, 23683, 23743, 23801,
  23862, 23918, 23972, 24031, 24093, 24156, 24213, 24270, 24330, 24384, 24443, 24504, 24567, 24631,
  24693, 24747, 24809, 24871, 24930, 24986, 25039, 25093, 25159, 25218, 25286, 25346, 25401, 25463,
  25516, 25579, 25639, 25696, 25762, 25814, 25877, 25932, 25990, 26054, 26120, 26178, 26242, 26308,
  26373, 26438, 26500, 26566, 26630, 26682, 26747, 26805, 26869, 26924, 26990, 27051, 27122, 27185,
  27245, 27307, 27373, 27442, 27506, 27576, 27644, 27703, 27768, 27833, 27894, 27951, 28026, 28092,
  28150, 28219, 28286, 28343, 28412, 28478, 28542, 28607, 28665, 28729, 28792, 28858, 28922, 28991,
  29056, 29118, 29178, 29241, 29307, 29376, 29435, 29502, 29568, 29630, 29701, 29770, 29831, 29896,
  29964, 30024, 30098, 30164, 30232, 30299, 30369, 30436, 30496, 30555, 30623, 30694, 30755, 30810,
  30877, 30949, 31011, 31079, 31147, 31215, 31284, 31356, 31421, 31483, 31542, 31599, 31664, 31733,
  31801, 31864, 31943, 32009, 32078, 32141, 32207, 32280, 32345, 32412, 32473, 32542, 32613, 32682,
  32752, 32826, 32883, 32949, 33016, 33089, 33163, 33230, 33308, 33385, 33449, 33522, 33585, 33653,
  33722, 33794, 33864, 33928, 33988, 34057, 34125, 34200, 34257, 34328, 34389, 34463, 34537, 34610,
  34681, 34753, 34826, 34885, 34956, 35031, 35101, 35169, 35242, 35320, 35389, 35459, 35529, 35593,
  35672, 35746, 35819, 35881, 35950, 36025, 36086, 36172, 36243, 36316, 36394, 36470, 36541, 36625,
  36694, 36764, 36825, 36894, 36971, 37047, 37118, 37197, 37278, 37355, 37417, 37483, 37552, 37617,
  37694, 37773, 37851, 37918, 37979, 38053, 38129, 38196, 38278, 38343, 38418, 38483, 38555, 38620,
  38686, 38769, 38853, 38925, 38987, 39069, 39151, 39220, 39304, 39380, 39453, 39523, 39604, 39686,
  39765, 39829, 39907, 39983, 40060, 40135, 40212, 40288, 40363, 40422, 40494, 40570, 40652, 40731,
  40808, 40885, 40955, 41031, 41107, 41191, 41273, 41343, 41418, 41497, 41579, 41658, 41724, 41795,
  41871, 41957, 42029, 42106, 42181, 42251, 42334, 42413, 42478, 42562, 42640, 42707, 42794, 42885,
  42956, 43037, 43114, 43194, 43276, 43350
], [
  23078, 23182, 23283, 23384, 23500, 23604, 23706, 23804, 23909, 24000, 24107, 24213, 24310, 24414,
  24519, 24630, 24726, 24839, 24933, 25033, 25128, 25240, 25348, 25451, 25543, 25652, 25758, 25855,
  25959, 26068, 26173, 26281, 26396, 26506, 26618, 26717, 26823, 26925, 27038, 27153, 27258, 27369,
  27484, 27603, 27713, 27826, 27927, 28047, 28155, 28272, 28381, 28491, 28607, 28714, 28826, 28938,
  29050, 29155, 29269, 29385, 29494, 29603, 29724, 29836, 29948, 30065, 30184, 30299, 30416, 30519,
  30635, 30753, 30853, 30966, 31087, 31208, 31329, 31440, 31545, 31649, 31770, 31880, 32009, 32124,
  32237, 32353, 32467, 32586, 32707, 32829, 32937, 33054, 33185, 33309, 33433, 33550, 33667, 33789,
  33908, 34018, 34134, 34248, 34367, 34491, 34616, 34736, 34859, 34979, 35101, 35222, 35352, 35472,
  35589, 35724, 35843, 35964, 36076, 36204, 36343, 36476, 36605, 36729, 36845, 36969, 37092, 37235,
  37365, 37476, 37593, 37721, 37858, 37971, 38091, 38224, 38344, 38467, 38590, 38706, 38851, 38970,
  39101, 39231, 39372, 39498, 39632, 39770, 39893, 40026, 40158, 40290, 40404, 40533, 40672, 40802,
  40933, 41062, 41207, 41333, 41464, 41602, 41729, 41857, 41994, 42124, 42250, 42390, 42520, 42658,
  42786, 42934, 43068, 43205, 43336
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check1 : checkRow 262144 724 419 23000 row1 = true := by
  decide +kernel

private def row2 : Row :=
  ⟨62946, [
  43419, 43507, 43592, 43667, 43740, 43817, 43901, 43972, 44055, 44134, 44203, 44279, 44371, 44441,
  44521, 44592, 44668, 44753, 44835, 44908, 44980, 45058, 45136, 45214, 45298, 45379, 45461, 45535,
  45618, 45700, 45765, 45857, 45928, 46004, 46093, 46177, 46241, 46329, 46409, 46489, 46566, 46636,
  46720, 46801, 46891, 46972, 47060, 47137, 47212, 47296, 47379, 47458, 47538, 47620, 47708, 47785,
  47872, 47948, 48037, 48123, 48215, 48291, 48368, 48445, 48522, 48613, 48694, 48778, 48859, 48946,
  49020, 49101, 49185, 49268, 49352, 49437, 49520, 49599, 49684, 49767, 49857, 49938, 50022, 50104,
  50184, 50268, 50360, 50449, 50525, 50607, 50695, 50775, 50850, 50940, 51022, 51098, 51179, 51258,
  51341, 51413, 51507, 51589, 51676, 51766, 51850, 51939, 52004, 52088, 52168, 52250, 52326, 52419,
  52508, 52590, 52683, 52764, 52852, 52933, 53020, 53103, 53195, 53275, 53358, 53443, 53526, 53621,
  53702, 53790, 53879, 53972, 54052, 54139, 54216, 54301, 54389, 54480, 54564, 54649, 54738, 54820,
  54899, 54994, 55092, 55181, 55265, 55350, 55435, 55527, 55612, 55702, 55789, 55871, 55960, 56047,
  56139, 56229, 56313, 56405, 56483, 56569, 56657, 56748, 56833, 56935, 57020, 57107, 57206, 57290,
  57388, 57474, 57567, 57642, 57732, 57824, 57901, 57985, 58073, 58172, 58257, 58355, 58448, 58533,
  58627, 58716, 58801, 58889, 58980, 59067, 59161, 59257, 59340, 59428, 59526, 59614, 59701, 59784,
  59863, 59945, 60032, 60121, 60214, 60301, 60402, 60487, 60588, 60679, 60757, 60846, 60938, 61036,
  61135, 61220, 61316, 61411, 61510, 61596, 61689, 61786, 61878, 61966, 62061, 62146, 62232, 62329,
  62423, 62507, 62608, 62697, 62793, 62891
], [
  43473, 43618, 43743, 43884, 44014, 44152, 44278, 44419, 44553, 44680, 44826, 44957, 45085, 45222,
  45363, 45503, 45642, 45766, 45912, 46048, 46191, 46325, 46458, 46598, 46728, 46883, 47022, 47163,
  47303, 47444, 47589, 47732, 47872, 48011, 48164, 48310, 48439, 48581, 48725, 48872, 49010, 49153,
  49298, 49440, 49582, 49724, 49874, 50021, 50164, 50306, 50467, 50603, 50746, 50883, 51032, 51165,
  51300, 51443, 51594, 51747, 51893, 52022, 52167, 52306, 52461, 52607, 52757, 52898, 53053, 53205,
  53344, 53492, 53648, 53792, 53945, 54095, 54235, 54385, 54536, 54686, 54838, 54984, 55146, 55289,
  55446, 55597, 55750, 55892, 56048, 56204, 56356, 56504, 56648, 56807, 56968, 57115, 57275, 57438,
  57589, 57740, 57885, 58032, 58192, 58355, 58506, 58659, 58814, 58976, 59125, 59284, 59439, 59596,
  59749, 59888, 60036, 60198, 60352, 60509, 60677, 60816, 60980, 61146, 61308, 61476, 61633, 61792,
  61951, 62109, 62261, 62424, 62587, 62745, 62909
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check2 : checkRow 524288 1024 592 43390 row2 = true := by
  decide +kernel

private def row3 : Row :=
  ⟨82025, [
  62974, 63070, 63165, 63258, 63348, 63445, 63544, 63634, 63734, 63828, 63910, 64019, 64103, 64189,
  64282, 64386, 64471, 64558, 64654, 64752, 64844, 64940, 65030, 65121, 65219, 65307, 65407, 65503,
  65599, 65697, 65793, 65894, 65989, 66079, 66167, 66263, 66371, 66465, 66550, 66645, 66734, 66828,
  66919, 67015, 67113, 67208, 67300, 67391, 67489, 67585, 67679, 67775, 67865, 67959, 68054, 68156,
  68247, 68344, 68443, 68551, 68634, 68739, 68834, 68937, 69036, 69138, 69222, 69321, 69410, 69518,
  69613, 69707, 69810, 69912, 70006, 70106, 70194, 70296, 70396, 70496, 70584, 70683, 70783, 70885,
  70983, 71073, 71176, 71262, 71359, 71454, 71545, 71649, 71748, 71856, 71962, 72061, 72164, 72254,
  72339, 72436, 72538, 72641, 72737, 72835, 72940, 73043, 73148, 73249, 73339, 73441, 73538, 73633,
  73730, 73840, 73931, 74028, 74128, 74223, 74330, 74433, 74535, 74627, 74717, 74816, 74916, 75023,
  75121, 75218, 75315, 75404, 75504, 75603, 75709, 75812, 75917, 76019, 76118, 76213, 76316, 76417,
  76530, 76625, 76733, 76832, 76919, 77026, 77113, 77217, 77316, 77412, 77517, 77617, 77712, 77817,
  77918, 78018, 78118, 78218, 78326, 78433, 78531, 78638, 78747, 78844, 78944, 79055, 79167, 79268,
  79372, 79478, 79581, 79685, 79791, 79883, 79995, 80105, 80206, 80306, 80413, 80518, 80619, 80726,
  80826, 80923, 81032, 81133, 81237, 81339, 81433, 81542, 81643, 81752, 81856, 81958
], [
  63064, 63224, 63391, 63560, 63718, 63880, 64048, 64195, 64370, 64521, 64680, 64844, 65006, 65165,
  65320, 65493, 65665, 65837, 65999, 66156, 66329, 66490, 66649, 66807, 66971, 67137, 67300, 67463,
  67629, 67793, 67954, 68120, 68284, 68450, 68615, 68799, 68965, 69140, 69302, 69457, 69637, 69808,
  69977, 70144, 70315, 70483, 70640, 70817, 70993, 71157, 71310, 71483, 71651, 71829, 72016, 72182,
  72331, 72501, 72682, 72848, 73023, 73209, 73373, 73545, 73712, 73891, 74061, 74222, 74404, 74573,
  74737, 74909, 75085, 75252, 75420, 75589, 75774, 75949, 76121, 76291, 76476, 76645, 76827, 76996,
  77161, 77330, 77506, 77680, 77853, 78028, 78201, 78384, 78559, 78750, 78926, 79109, 79289, 79476,
  79654, 79829, 80010, 80195, 80376, 80551, 80735, 80903, 81088, 81264, 81435, 81620, 81808, 81982
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check3 : checkRow 786432 1254 725 62946 row3 = true := by
  decide +kernel

private def row4 : Row :=
  ⟨100786, [
  82061, 82171, 82266, 82364, 82469, 82573, 82672, 82781, 82886, 82980, 83080, 83194, 83293, 83398,
  83504, 83616, 83717, 83820, 83932, 84045, 84142, 84246, 84366, 84472, 84573, 84672, 84780, 84885,
  84979, 85095, 85202, 85319, 85432, 85535, 85633, 85746, 85848, 85962, 86071, 86181, 86288, 86401,
  86506, 86623, 86731, 86838, 86944, 87055, 87151, 87268, 87365, 87468, 87573, 87679, 87793, 87898,
  88011, 88125, 88233, 88343, 88447, 88553, 88654, 88765, 88868, 88979, 89079, 89186, 89291, 89412,
  89514, 89624, 89731, 89849, 89963, 90071, 90183, 90307, 90419, 90529, 90635, 90747, 90856, 90961,
  91065, 91177, 91288, 91404, 91524, 91638, 91751, 91865, 91972, 92089, 92201, 92311, 92420, 92533,
  92642, 92755, 92857, 92968, 93073, 93180, 93286, 93391, 93495, 93601, 93712, 93832, 93951, 94061,
  94181, 94285, 94394, 94504, 94612, 94724, 94842, 94944, 95056, 95173, 95275, 95376, 95477, 95594,
  95711, 95821, 95930, 96045, 96152, 96272, 96391, 96510, 96615, 96715, 96843, 96951, 97075, 97188,
  97296, 97413, 97519, 97651, 97763, 97878, 97996, 98104, 98225, 98325, 98436, 98551, 98661, 98778,
  98892, 99004, 99125, 99244, 99358, 99464, 99579, 99687, 99803, 99915, 100026, 100144, 100261, 100373,
  100489, 100595, 100712
], [
  82163, 82333, 82508, 82683, 82875, 83036, 83224, 83402, 83600, 83772, 83964, 84141, 84331, 84517,
  84694, 84874, 85049, 85247, 85443, 85622, 85799, 85992, 86183, 86379, 86569, 86757, 86941, 87124,
  87308, 87485, 87665, 87863, 88048, 88243, 88428, 88609, 88791, 88982, 89165, 89345, 89544, 89722,
  89924, 90114, 90329, 90512, 90704, 90889, 91073, 91266, 91467, 91664, 91865, 92054, 92247, 92444,
  92635, 92825, 93012, 93194, 93378, 93554, 93756, 93956, 94156, 94354, 94529, 94722, 94910, 95105,
  95295, 95472, 95669, 95864, 96057, 96254, 96464, 96645, 96849, 97039, 97245, 97441, 97647, 97843,
  98044, 98238, 98425, 98623, 98825, 99014, 99223, 99418, 99612, 99804, 99998, 100203, 100396, 100591
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check4 : checkRow 1048576 1448 837 82025 row4 = true := by
  decide +kernel

private def row5 : Row :=
  ⟨119268, [
  100836, 100949, 101058, 101165, 101286, 101403, 101504, 101643, 101756, 101868, 101984, 102095, 102204, 102324,
  102442, 102546, 102667, 102784, 102904, 103028, 103145, 103253, 103364, 103479, 103587, 103705, 103819, 103938,
  104066, 104171, 104291, 104407, 104522, 104647, 104758, 104877, 104993, 105108, 105222, 105339, 105457, 105586,
  105710, 105830, 105934, 106051, 106175, 106289, 106402, 106524, 106632, 106756, 106885, 107021, 107146, 107254,
  107368, 107484, 107591, 107713, 107831, 107951, 108081, 108179, 108288, 108401, 108518, 108638, 108757, 108879,
  109007, 109121, 109235, 109366, 109492, 109625, 109741, 109864, 109978, 110097, 110213, 110334, 110464, 110573,
  110702, 110817, 110934, 111073, 111180, 111298, 111418, 111553, 111669, 111799, 111913, 112028, 112139, 112267,
  112386, 112491, 112627, 112756, 112873, 113001, 113120, 113236, 113355, 113491, 113612, 113742, 113863, 113987,
  114097, 114216, 114340, 114464, 114602, 114725, 114848, 114975, 115094, 115225, 115340, 115465, 115582, 115698,
  115813, 115947, 116061, 116180, 116304, 116416, 116530, 116654, 116780, 116905, 117033, 117152, 117261, 117386,
  117514, 117643, 117759, 117888, 118002, 118139, 118260, 118398, 118505, 118628, 118757, 118885, 118994, 119119,
  119255
], [
  100796, 100988, 101182, 101388, 101583, 101797, 101987, 102184, 102385, 102581, 102784, 102991, 103193, 103388,
  103576, 103785, 103991, 104191, 104391, 104595, 104795, 104997, 105196, 105399, 105619, 105829, 106011, 106224,
  106424, 106624, 106838, 107061, 107267, 107463, 107665, 107868, 108084, 108261, 108458, 108661, 108872, 109087,
  109295, 109511, 109722, 109933, 110137, 110345, 110553, 110762, 110973, 111182, 111389, 111607, 111821, 112020,
  112225, 112426, 112643, 112859, 113080, 113277, 113497, 113712, 113928, 114129, 114339, 114569, 114777, 114997,
  115211, 115417, 115628, 115832, 116047, 116255, 116449, 116659, 116883, 117091, 117285, 117511, 117730, 117942,
  118160, 118384, 118578, 118805, 119008, 119229
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check5 : checkRow 1310720 1619 935 100786 row5 = true := by
  decide +kernel

private def row6 : Row :=
  ⟨137524, [
  119378, 119498, 119623, 119741, 119866, 119984, 120111, 120228, 120343, 120482, 120591, 120709, 120846, 120965,
  121088, 121208, 121352, 121492, 121607, 121732, 121854, 121987, 122099, 122224, 122347, 122476, 122602, 122728,
  122854, 122986, 123118, 123245, 123367, 123499, 123640, 123765, 123872, 123995, 124113, 124247, 124374, 124501,
  124625, 124752, 124882, 125017, 125151, 125263, 125391, 125510, 125631, 125759, 125907, 126041, 126165, 126284,
  126421, 126547, 126685, 126814, 126941, 127049, 127188, 127315, 127430, 127564, 127693, 127817, 127946, 128084,
  128218, 128357, 128470, 128598, 128728, 128860, 128987, 129106, 129240, 129366, 129490, 129619, 129744, 129874,
  130005, 130130, 130257, 130385, 130514, 130640, 130764, 130903, 131034, 131158, 131281, 131425, 131567, 131698,
  131838, 131965, 132088, 132215, 132329, 132447, 132583, 132711, 132840, 132972, 133099, 133232, 133367, 133498,
  133634, 133768, 133902, 134036, 134161, 134290, 134419, 134556, 134683, 134821, 134949, 135089, 135222, 135344,
  135480, 135618, 135754, 135888, 136013, 136152, 136278, 136399, 136538, 136664, 136814, 136951, 137087, 137222,
  137361, 137489
], [
  119443, 119654, 119870, 120081, 120283, 120506, 120707, 120923, 121134, 121371, 121593, 121806, 122026, 122233,
  122453, 122676, 122885, 123119, 123336, 123568, 123785, 123986, 124200, 124427, 124639, 124862, 125096, 125303,
  125521, 125731, 125972, 126190, 126419, 126642, 126872, 127073, 127302, 127513, 127742, 127962, 128199, 128418,
  128638, 128866, 129077, 129309, 129523, 129741, 129964, 130186, 130407, 130623, 130848, 131075, 131297, 131533,
  131773, 131998, 132217, 132420, 132642, 132873, 133096, 133329, 133556, 133790, 134017, 134240, 134462, 134696,
  134916, 135163, 135382, 135619, 135855, 136076, 136300, 136529, 136757, 137000, 137238, 137471
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check6 : checkRow 1572864 1774 1025 119268 row6 = true := by
  decide +kernel

private def row7 : Row :=
  ⟨155611, [
  137614, 137735, 137860, 137991, 138135, 138266, 138406, 138540, 138669, 138805, 138948, 139083, 139221, 139351,
  139484, 139624, 139772, 139907, 140033, 140165, 140293, 140431, 140573, 140696, 140838, 140967, 141104, 141238,
  141381, 141513, 141657, 141789, 141920, 142049, 142177, 142311, 142438, 142580, 142720, 142857, 142995, 143137,
  143280, 143404, 143541, 143670, 143804, 143958, 144098, 144233, 144363, 144496, 144629, 144767, 144910, 145048,
  145183, 145329, 145459, 145591, 145720, 145872, 146003, 146130, 146269, 146411, 146537, 146676, 146804, 146930,
  147063, 147189, 147327, 147460, 147609, 147755, 147890, 148019, 148162, 148296, 148436, 148573, 148719, 148867,
  149002, 149139, 149277, 149414, 149569, 149699, 149835, 149988, 150131, 150266, 150404, 150544, 150672, 150810,
  150958, 151092, 151242, 151389, 151524, 151652, 151793, 151935, 152067, 152210, 152335, 152478, 152609, 152754,
  152891, 153035, 153176, 153309, 153459, 153599, 153737, 153879, 154020, 154149, 154279, 154431, 154564, 154704,
  154839, 154989, 155131, 155270, 155411, 155546
], [
  137682, 137901, 138142, 138375, 138594, 138838, 139081, 139317, 139546, 139790, 140022, 140244, 140483, 140718,
  140943, 141186, 141419, 141660, 141889, 142112, 142341, 142573, 142820, 143057, 143302, 143526, 143752, 144007,
  144245, 144474, 144701, 144945, 145187, 145435, 145654, 145900, 146124, 146368, 146595, 146820, 147045, 147265,
  147514, 147762, 147992, 148224, 148473, 148719, 148970, 149201, 149444, 149689, 149939, 150182, 150421, 150658,
  150899, 151133, 151394, 151623, 151862, 152100, 152331, 152568, 152803, 153060, 153297, 153551, 153794, 154029,
  154261, 154510, 154745, 154992, 155233, 155471
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check7 : checkRow 1835008 1916 1107 137524 row7 = true := by
  decide +kernel

private def row8 : Row :=
  ⟨173514, [
  155681, 155821, 155968, 156112, 156257, 156396, 156539, 156673, 156814, 156962, 157109, 157238, 157380, 157516,
  157667, 157808, 157948, 158094, 158225, 158376, 158512, 158655, 158802, 158961, 159094, 159233, 159370, 159513,
  159659, 159814, 159967, 160103, 160249, 160382, 160517, 160664, 160806, 160953, 161099, 161248, 161381, 161516,
  161662, 161802, 161949, 162094, 162239, 162378, 162524, 162647, 162792, 162933, 163076, 163234, 163383, 163529,
  163653, 163798, 163938, 164073, 164215, 164360, 164509, 164663, 164802, 164946, 165099, 165246, 165387, 165529,
  165668, 165816, 165964, 166098, 166236, 166385, 166546, 166701, 166849, 166983, 167134, 167287, 167438, 167594,
  167748, 167899, 168037, 168177, 168314, 168447, 168590, 168737, 168886, 169034, 169178, 169316, 169468, 169630,
  169773, 169907, 170057, 170210, 170356, 170492, 170640, 170778, 170919, 171064, 171204, 171356, 171505, 171641,
  171796, 171946, 172091, 172231, 172386, 172530, 172663, 172815, 172963, 173098, 173258, 173395
], [
  155708, 155960, 156209, 156462, 156694, 156937, 157187, 157425, 157675, 157926, 158168, 158414, 158657, 158920,
  159160, 159398, 159653, 159921, 160162, 160400, 160641, 160898, 161143, 161390, 161631, 161880, 162127, 162378,
  162612, 162854, 163101, 163372, 163616, 163857, 164088, 164337, 164603, 164852, 165107, 165356, 165599, 165855,
  166095, 166346, 166608, 166871, 167125, 167382, 167651, 167911, 168155, 168384, 168635, 168889, 169140, 169396,
  169664, 169905, 170167, 170408, 170656, 170904, 171152, 171412, 171652, 171915, 172166, 172425, 172664, 172924,
  173175, 173432
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check8 : checkRow 2097152 2048 1183 155611 row8 = true := by
  decide +kernel

private def row9 : Row :=
  ⟨191308, [
  173555, 173697, 173858, 174006, 174158, 174308, 174449, 174585, 174738, 174882, 175040, 175189, 175331, 175492,
  175649, 175798, 175936, 176076, 176243, 176386, 176537, 176684, 176833, 176965, 177113, 177272, 177422, 177581,
  177726, 177882, 178024, 178175, 178321, 178466, 178613, 178762, 178906, 179058, 179206, 179362, 179510, 179661,
  179817, 179977, 180123, 180274, 180433, 180578, 180740, 180882, 181021, 181176, 181320, 181473, 181621, 181769,
  181922, 182068, 182230, 182382, 182531, 182673, 182829, 182983, 183133, 183289, 183450, 183591, 183742, 183899,
  184057, 184203, 184341, 184498, 184653, 184827, 184968, 185134, 185290, 185434, 185588, 185738, 185878, 186031,
  186189, 186326, 186487, 186640, 186798, 186942, 187094, 187253, 187415, 187558, 187720, 187871, 188025, 188181,
  188346, 188503, 188671, 188826, 188975, 189128, 189282, 189430, 189594, 189747, 189901, 190051, 190200, 190348,
  190501, 190654, 190806, 190975, 191131, 191274
], [
  173684, 173963, 174214, 174475, 174719, 174972, 175233, 175502, 175764, 176005, 176283, 176534, 176791, 177038,
  177298, 177567, 177830, 178077, 178336, 178585, 178848, 179109, 179370, 179629, 179898, 180154, 180428, 180689,
  180947, 181202, 181455, 181712, 181970, 182249, 182505, 182762, 183024, 183292, 183563, 183816, 184087, 184334,
  184597, 184886, 185159, 185414, 185668, 185937, 186198, 186461, 186723, 186983, 187253, 187514, 187786, 188057,
  188333, 188611, 188885, 189151, 189408, 189689, 189946, 190209, 190464, 190734, 191017, 191271
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check9 : checkRow 2359296 2172 1255 173514 row9 = true := by
  decide +kernel

private def row10 : Row :=
  ⟨209014, [
  191427, 191585, 191735, 191887, 192060, 192220, 192367, 192514, 192676, 192832, 193003, 193155, 193308, 193464,
  193620, 193795, 193950, 194100, 194256, 194414, 194560, 194697, 194857, 195015, 195170, 195328, 195481, 195643,
  195799, 195962, 196118, 196283, 196436, 196595, 196757, 196903, 197073, 197231, 197389, 197547, 197707, 197868,
  198035, 198177, 198337, 198483, 198642, 198798, 198954, 199095, 199246, 199414, 199579, 199731, 199894, 200038,
  200202, 200351, 200510, 200670, 200839, 200992, 201155, 201320, 201472, 201629, 201782, 201943, 202099, 202255,
  202424, 202577, 202724, 202887, 203046, 203196, 203373, 203527, 203701, 203859, 204024, 204197, 204365, 204519,
  204683, 204851, 205022, 205177, 205316, 205485, 205652, 205827, 205999, 206155, 206313, 206464, 206625, 206794,
  206950, 207112, 207261, 207419, 207583, 207744, 207913, 208069, 208218, 208392, 208534, 208690, 208852
], [
  191545, 191797, 192090, 192353, 192610, 192890, 193171, 193443, 193717, 193996, 194262, 194530, 194779, 195056,
  195322, 195590, 195862, 196142, 196423, 196700, 196958, 197249, 197519, 197791, 198075, 198340, 198595, 198874,
  199126, 199401, 199682, 199953, 200221, 200493, 200771, 201049, 201334, 201601, 201871, 202136, 202423, 202681,
  202955, 203227, 203518, 203807, 204092, 204383, 204662, 204951, 205220, 205490, 205790, 206074, 206355, 206621,
  206902, 207188, 207447, 207727, 208019, 208280, 208554, 208823
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check10 : checkRow 2621440 2290 1323 191308 row10 = true := by
  decide +kernel

private def row11 : Row :=
  ⟨226549, [
  209016, 209175, 209341, 209504, 209656, 209817, 209971, 210142, 210300, 210464, 210626, 210795, 210949, 211103,
  211267, 211438, 211600, 211768, 211931, 212080, 212247, 212399, 212568, 212741, 212895, 213047, 213214, 213366,
  213539, 213700, 213862, 214009, 214179, 214346, 214516, 214679, 214851, 215006, 215169, 215326, 215490, 215666,
  215834, 215995, 216146, 216313, 216478, 216643, 216817, 216979, 217150, 217312, 217473, 217650, 217810, 217963,
  218121, 218293, 218443, 218619, 218781, 218939, 219105, 219258, 219430, 219588, 219766, 219924, 220085, 220242,
  220415, 220574, 220741, 220908, 221063, 221212, 221387, 221562, 221729, 221918, 222083, 222254, 222411, 222580,
  222757, 222927, 223097, 223262, 223422, 223562, 223744, 223916, 224085, 224252, 224409, 224582, 224766, 224932,
  225096, 225256, 225422, 225600, 225761, 225926, 226082, 226256, 226419
], [
  209108, 209385, 209661, 209942, 210225, 210503, 210787, 211061, 211334, 211625, 211912, 212191, 212457, 212764,
  213013, 213296, 213591, 213865, 214129, 214424, 214715, 214992, 215274, 215565, 215859, 216125, 216417, 216712,
  216989, 217276, 217562, 217851, 218120, 218404, 218692, 218971, 219248, 219531, 219827, 220101, 220389, 220666,
  220963, 221223, 221523, 221830, 222120, 222406, 222704, 223005, 223296, 223547, 223850, 224144, 224432, 224728,
  225018, 225301, 225605, 225890, 226175, 226453
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check11 : checkRow 2883584 2401 1387 209014 row11 = true := by
  decide +kernel

private def row12 : Row :=
  ⟨244069, [
  226586, 226755, 226918, 227102, 227272, 227434, 227602, 227762, 227946, 228102, 228276, 228457, 228617, 228788,
  228944, 229131, 229292, 229465, 229638, 229809, 229979, 230156, 230331, 230509, 230669, 230852, 231030, 231186,
  231368, 231538, 231705, 231875, 232042, 232219, 232381, 232554, 232740, 232918, 233073, 233235, 233410, 233574,
  233747, 233907, 234081, 234259, 234428, 234595, 234774, 234940, 235108, 235278, 235466, 235628, 235794, 235963,
  236133, 236320, 236484, 236645, 236819, 236975, 237142, 237316, 237487, 237665, 237844, 238016, 238180, 238346,
  238519, 238701, 238872, 239036, 239199, 239366, 239541, 239728, 239898, 240061, 240239, 240399, 240569, 240734,
  240888, 241051, 241239, 241424, 241602, 241769, 241936, 242129, 242294, 242463, 242635, 242820, 242995, 243155,
  243334, 243506, 243683, 243879, 244044
], [
  226747, 227045, 227350, 227623, 227919, 228213, 228512, 228797, 229087, 229386, 229687, 229979, 230288, 230584,
  230885, 231173, 231482, 231771, 232062, 232358, 232660, 232967, 233248, 233539, 233829, 234125, 234426, 234725,
  235015, 235315, 235608, 235908, 236202, 236497, 236797, 237070, 237373, 237672, 237974, 238260, 238562, 238866,
  239154, 239441, 239763, 240044, 240349, 240632, 240907, 241202, 241525, 241811, 242132, 242418, 242733, 243031,
  243330, 243624, 243937
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check12 : checkRow 3145728 2508 1449 226549 row12 = true := by
  decide +kernel

private def row13 : Row :=
  ⟨261378, [
  244214, 244403, 244573, 244742, 244913, 245084, 245264, 245443, 245606, 245792, 245961, 246155, 246328, 246509,
  246684, 246854, 247036, 247198, 247374, 247542, 247713, 247872, 248048, 248235, 248393, 248569, 248732, 248903,
  249063, 249231, 249402, 249579, 249759, 249930, 250099, 250263, 250454, 250619, 250796, 250977, 251160, 251314,
  251496, 251667, 251832, 252003, 252173, 252355, 252536, 252700, 252872, 253041, 253226, 253400, 253570, 253747,
  253926, 254107, 254281, 254464, 254647, 254825, 254995, 255173, 255341, 255514, 255698, 255875, 256050, 256213,
  256404, 256586, 256767, 256945, 257131, 257315, 257503, 257694, 257871, 258048, 258233, 258427, 258605, 258782,
  258964, 259137, 259311, 259487, 259663, 259838, 260008, 260166, 260335, 260527, 260708, 260871, 261063, 261236
], [
  244237, 244557, 244845, 245142, 245454, 245752, 246069, 246378, 246684, 246995, 247284, 247572, 247861, 248170,
  248468, 248753, 249041, 249335, 249637, 249942, 250226, 250550, 250836, 251156, 251446, 251739, 252032, 252339,
  252646, 252935, 253242, 253542, 253851, 254160, 254472, 254784, 255079, 255375, 255692, 256005, 256294, 256615,
  256930, 257250, 257569, 257886, 258198, 258520, 258834, 259140, 259441, 259739, 260043, 260321, 260651, 260957,
  261260
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check13 : checkRow 3407872 2611 1508 244069 row13 = true := by
  decide +kernel

private def row14 : Row :=
  ⟨278737, [
  261419, 261613, 261791, 261988, 262168, 262340, 262517, 262696, 262884, 263062, 263246, 263435, 263617, 263796,
  263972, 264138, 264331, 264507, 264690, 264880, 265062, 265251, 265445, 265632, 265807, 265990, 266157, 266335,
  266513, 266698, 266886, 267070, 267251, 267426, 267578, 267761, 267942, 268113, 268292, 268474, 268668, 268852,
  269029, 269214, 269380, 269568, 269736, 269934, 270116, 270299, 270474, 270657, 270846, 271038, 271231, 271412,
  271606, 271778, 271962, 272151, 272319, 272502, 272688, 272883, 273060, 273251, 273422, 273608, 273788, 273975,
  274158, 274337, 274522, 274695, 274875, 275055, 275231, 275418, 275599, 275794, 275980, 276175, 276366, 276543,
  276723, 276894, 277085, 277283, 277461, 277640, 277820, 278009, 278196, 278382, 278583
], [
  261588, 261909, 262221, 262533, 262850, 263169, 263481, 263796, 264089, 264407, 264730, 265044, 265382, 265693,
  266009, 266311, 266612, 266943, 267260, 267542, 267855, 268156, 268469, 268788, 269116, 269416, 269718, 270044,
  270368, 270678, 271001, 271326, 271653, 271967, 272276, 272589, 272919, 273239, 273548, 273863, 274178, 274497,
  274796, 275116, 275430, 275754, 276081, 276417, 276726, 277027, 277371, 277682, 278000, 278321, 278660
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check14 : checkRow 3670016 2709 1565 261378 row14 = true := by
  decide +kernel

private def row15 : Row :=
  ⟨295947, [
  278759, 278939, 279129, 279323, 279506, 279690, 279892, 280073, 280240, 280429, 280605, 280781, 280961, 281140,
  281331, 281526, 281720, 281900, 282079, 282246, 282433, 282612, 282799, 282974, 283159, 283357, 283520, 283727,
  283912, 284095, 284283, 284466, 284657, 284846, 285035, 285226, 285416, 285611, 285805, 286000, 286191, 286385,
  286573, 286760, 286927, 287124, 287310, 287491, 287680, 287863, 288064, 288247, 288446, 288623, 288803, 289010,
  289189, 289384, 289575, 289764, 289937, 290125, 290321, 290521, 290699, 290886, 291055, 291243, 291432, 291619,
  291802, 291970, 292160, 292350, 292535, 292728, 292912, 293115, 293295, 293495, 293684, 293895, 294081, 294269,
  294450, 294640, 294822, 295017, 295214, 295414, 295602, 295797
], [
  278964, 279297, 279619, 279950, 280255, 280570, 280888, 281195, 281524, 281853, 282160, 282468, 282787, 283092,
  283420, 283750, 284061, 284389, 284720, 285041, 285369, 285709, 286042, 286382, 286699, 287019, 287340, 287660,
  287984, 288323, 288640, 288973, 289300, 289630, 289943, 290278, 290610, 290928, 291230, 291557, 291874, 292182,
  292515, 292834, 293175, 293509, 293855, 294190, 294501, 294822, 295162, 295499, 295841
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check15 : checkRow 3932160 2804 1620 278737 row15 = true := by
  decide +kernel

private def row16 : Row :=
  ⟨313085, [
  295984, 296172, 296361, 296552, 296754, 296940, 297136, 297318, 297506, 297697, 297895, 298086, 298266, 298450,
  298645, 298821, 299014, 299210, 299391, 299590, 299787, 299979, 300168, 300359, 300551, 300735, 300919, 301118,
  301304, 301490, 301691, 301862, 302058, 302236, 302432, 302617, 302810, 303002, 303202, 303393, 303580, 303780,
  303966, 304168, 304338, 304534, 304741, 304927, 305111, 305313, 305508, 305693, 305878, 306073, 306255, 306453,
  306638, 306828, 307021, 307212, 307400, 307621, 307808, 307990, 308194, 308395, 308585, 308773, 308962, 309156,
  309339, 309535, 309728, 309911, 310108, 310313, 310507, 310713, 310912, 311110, 311320, 311509, 311698, 311907,
  312114, 312310, 312505, 312706, 312901
], [
  296162, 296492, 296828, 297160, 297476, 297813, 298143, 298463, 298783, 299113, 299438, 299785, 300113, 300444,
  300765, 301103, 301424, 301756, 302076, 302401, 302725, 303076, 303399, 303739, 304075, 304386, 304733, 305060,
  305394, 305727, 306052, 306387, 306706, 307040, 307371, 307728, 308055, 308400, 308725, 309050, 309380, 309721,
  310048, 310391, 310736, 311092, 311433, 311768, 312128, 312470, 312811
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check16 : checkRow 4194304 2896 1673 295947 row16 = true := by
  decide +kernel

private def row17 : Row :=
  ⟨330177, [
  313096, 313291, 313494, 313685, 313881, 314075, 314270, 314473, 314664, 314859, 315076, 315278, 315473, 315660,
  315854, 316050, 316250, 316450, 316633, 316818, 317015, 317207, 317405, 317588, 317787, 317982, 318172, 318360,
  318558, 318753, 318957, 319138, 319342, 319559, 319740, 319933, 320147, 320345, 320546, 320726, 320930, 321133,
  321327, 321526, 321717, 321925, 322132, 322321, 322511, 322705, 322903, 323115, 323317, 323501, 323715, 323897,
  324110, 324293, 324496, 324694, 324893, 325095, 325283, 325481, 325689, 325873, 326064, 326254, 326452, 326659,
  326850, 327057, 327258, 327460, 327665, 327880, 328084, 328290, 328472, 328675, 328891, 329084, 329286, 329469,
  329670, 329868, 330071
], [
  313150, 313494, 313829, 314167, 314511, 314846, 315210, 315541, 315877, 316217, 316556, 316879, 317217, 317544,
  317889, 318221, 318553, 318898, 319229, 319588, 319916, 320271, 320607, 320952, 321297, 321641, 321982, 322326,
  322661, 323013, 323365, 323707, 324036, 324380, 324721, 325074, 325397, 325752, 326080, 326420, 326758, 327116,
  327462, 327825, 328186, 328512, 328878, 329216, 329554, 329888
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check17 : checkRow 4456448 2985 1724 313085 row17 = true := by
  decide +kernel

private def row18 : Row :=
  ⟨347259, [
  330277, 330479, 330677, 330866, 331079, 331291, 331499, 331681, 331888, 332080, 332281, 332462, 332665, 332874,
  333074, 333277, 333480, 333667, 333873, 334065, 334266, 334465, 334668, 334859, 335050, 335258, 335462, 335673,
  335880, 336074, 336274, 336471, 336681, 336884, 337084, 337274, 337465, 337669, 337903, 338103, 338295, 338493,
  338699, 338910, 339102, 339301, 339507, 339707, 339929, 340129, 340323, 340524, 340734, 340934, 341142, 341359,
  341575, 341785, 341994, 342207, 342399, 342616, 342806, 343007, 343200, 343414, 343617, 343818, 344020, 344226,
  344425, 344634, 344835, 345054, 345246, 345455, 345665, 345861, 346078, 346299, 346503, 346694, 346896, 347122
], [
  330252, 330588, 330940, 331303, 331641, 331990, 332325, 332664, 333020, 333368, 333698, 334052, 334405, 334744,
  335077, 335429, 335795, 336131, 336478, 336837, 337172, 337514, 337896, 338241, 338588, 338945, 339282, 339638,
  340002, 340351, 340690, 341056, 341429, 341789, 342160, 342504, 342844, 343184, 343553, 343905, 344254, 344613,
  344971, 345318, 345679, 346035, 346407, 346757, 347123
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check18 : checkRow 4718592 3072 1774 330177 row18 = true := by
  decide +kernel

private def row19 : Row :=
  ⟨364195, [
  347318, 347526, 347743, 347952, 348161, 348349, 348554, 348758, 348959, 349162, 349367, 349567, 349771, 349969,
  350188, 350396, 350601, 350807, 350995, 351211, 351416, 351610, 351812, 352023, 352242, 352448, 352644, 352846,
  353057, 353256, 353469, 353679, 353885, 354097, 354303, 354508, 354711, 354925, 355125, 355322, 355527, 355731,
  355938, 356144, 356347, 356571, 356775, 356976, 357198, 357399, 357614, 357821, 358023, 358228, 358435, 358640,
  358848, 359057, 359262, 359470, 359686, 359881, 360084, 360285, 360490, 360696, 360905, 361108, 361325, 361535,
  361756, 361966, 362165, 362377, 362591, 362805, 363002, 363220, 363431, 363637, 363836, 364058
], [
  347470, 347843, 348196, 348539, 348882, 349246, 349597, 349945, 350313, 350664, 351011, 351372, 351711, 352080,
  352446, 352792, 353164, 353506, 353870, 354233, 354594, 354944, 355298, 355645, 356002, 356356, 356737, 357083,
  357451, 357817, 358161, 358533, 358884, 359241, 359602, 359950, 360303, 360662, 361016, 361385, 361758, 362118,
  362490, 362854, 363206, 363569, 363930
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check19 : checkRow 4980736 3156 1823 347259 row19 = true := by
  decide +kernel

private def row20 : Row :=
  ⟨381113, [
  364278, 364487, 364711, 364925, 365125, 365324, 365534, 365754, 365962, 366180, 366384, 366596, 366797, 366985,
  367203, 367426, 367645, 367848, 368068, 368277, 368488, 368677, 368891, 369105, 369303, 369525, 369740, 369949,
  370167, 370374, 370586, 370803, 371012, 371208, 371424, 371638, 371857, 372061, 372261, 372472, 372686, 372913,
  373117, 373354, 373558, 373770, 373975, 374184, 374393, 374598, 374807, 375017, 375234, 375446, 375655, 375871,
  376091, 376303, 376512, 376718, 376944, 377140, 377354, 377572, 377792, 378002, 378219, 378448, 378656, 378858,
  379072, 379278, 379478, 379701, 379916, 380124, 380330, 380550, 380768, 380982
], [
  364306, 364685, 365046, 365400, 365766, 366141, 366492, 366846, 367203, 367583, 367942, 368320, 368664, 369036,
  369395, 369764, 370131, 370497, 370872, 371221, 371597, 371964, 372325, 372684, 373063, 373447, 373804, 374163,
  374530, 374886, 375250, 375614, 375995, 376371, 376729, 377104, 377468, 377846, 378210, 378596, 378940, 379314,
  379682, 380046, 380410, 380787
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check20 : checkRow 5242880 3238 1870 364195 row20 = true := by
  decide +kernel

private def row21 : Row :=
  ⟨397906, [
  381203, 381415, 381616, 381838, 382035, 382241, 382457, 382658, 382871, 383109, 383325, 383533, 383735, 383948,
  384152, 384360, 384575, 384797, 385005, 385237, 385465, 385669, 385862, 386086, 386313, 386512, 386731, 386951,
  387164, 387382, 387581, 387807, 388031, 388236, 388454, 388657, 388867, 389085, 389312, 389532, 389740, 389944,
  390150, 390366, 390587, 390801, 391013, 391237, 391444, 391654, 391875, 392089, 392302, 392512, 392736, 392942,
  393177, 393402, 393633, 393857, 394065, 394270, 394499, 394722, 394946, 395160, 395384, 395596, 395808, 396014,
  396237, 396464, 396671, 396895, 397121, 397333, 397543, 397757
], [
  381157, 381526, 381890, 382247, 382606, 382982, 383372, 383723, 384084, 384448, 384828, 385206, 385584, 385950,
  386325, 386691, 387063, 387436, 387807, 388173, 388544, 388917, 389292, 389672, 390029, 390396, 390774, 391143,
  391510, 391882, 392255, 392625, 393013, 393398, 393784, 394153, 394539, 394929, 395297, 395683, 396032, 396426,
  396799, 397185, 397551
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check21 : checkRow 5505024 3318 1916 381113 row21 = true := by
  decide +kernel

private def row22 : Row :=
  ⟨414771, [
  397966, 398178, 398402, 398612, 398826, 399046, 399258, 399471, 399696, 399912, 400129, 400353, 400580, 400798,
  401015, 401226, 401448, 401657, 401874, 402103, 402312, 402526, 402746, 402967, 403197, 403426, 403642, 403840,
  404053, 404277, 404498, 404725, 404942, 405156, 405401, 405635, 405840, 406073, 406297, 406512, 406736, 406960,
  407186, 407419, 407656, 407867, 408103, 408318, 408537, 408767, 408991, 409211, 409429, 409650, 409867, 410087,
  410304, 410525, 410751, 410963, 411175, 411380, 411618, 411827, 412064, 412289, 412500, 412707, 412938, 413166,
  413398, 413631, 413845, 414069, 414286, 414522, 414762
], [
  397917, 398299, 398660, 399033, 399406, 399780, 400159, 400554, 400926, 401300, 401670, 402059, 402420, 402809,
  403202, 403581, 403954, 404326, 404714, 405086, 405499, 405879, 406267, 406648, 407036, 407433, 407827, 408215,
  408601, 408989, 409368, 409746, 410125, 410512, 410886, 411259, 411634, 412030, 412406, 412781, 413177, 413578,
  413956, 414345, 414754
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check22 : checkRow 5767168 3396 1961 397906 row22 = true := by
  decide +kernel

private def row23 : Row :=
  ⟨431502, [
  414975, 415167, 415380, 415615, 415828, 416038, 416274, 416507, 416728, 416936, 417160, 417377, 417604, 417833,
  418058, 418266, 418489, 418716, 418930, 419159, 419402, 419624, 419847, 420074, 420299, 420526, 420740, 420961,
  421189, 421404, 421626, 421860, 422079, 422294, 422538, 422768, 422989, 423210, 423433, 423671, 423892, 424118,
  424341, 424554, 424769, 424993, 425203, 425440, 425684, 425910, 426130, 426361, 426571, 426787, 427005, 427231,
  427460, 427677, 427921, 428133, 428360, 428588, 428803, 429032, 429268, 429499, 429730, 429951, 430186, 430405,
  430635, 430879, 431107, 431342
], [
  415106, 415485, 415862, 416254, 416652, 417019, 417400, 417799, 418174, 418558, 418937, 419340, 419727, 420123,
  420512, 420887, 421278, 421665, 422057, 422445, 422837, 423225, 423628, 424011, 424405, 424771, 425148, 425554,
  425954, 426344, 426717, 427094, 427497, 427887, 428272, 428659, 429044, 429448, 429853, 430244, 430633, 431045,
  431437
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check23 : checkRow 6029312 3473 2006 414771 row23 = true := by
  decide +kernel

private def row24 : Row :=
  ⟨448182, [
  431563, 431796, 432039, 432280, 432512, 432727, 432946, 433173, 433402, 433635, 433871, 434104, 434320, 434554,
  434766, 434995, 435217, 435441, 435670, 435899, 436116, 436356, 436569, 436786, 437002, 437223, 437457, 437665,
  437894, 438125, 438361, 438582, 438812, 439040, 439267, 439499, 439719, 439955, 440188, 440407, 440628, 440850,
  441080, 441307, 441530, 441772, 442010, 442232, 442458, 442693, 442916, 443138, 443371, 443593, 443830, 444051,
  444290, 444511, 444747, 444993, 445208, 445445, 445681, 445911, 446137, 446367, 446592, 446834, 447049, 447286,
  447514, 447751, 447984
], [
  431840, 432260, 432645, 433019, 433436, 433832, 434232, 434617, 435004, 435397, 435794, 436168, 436564, 436942,
  437327, 437699, 438099, 438498, 438894, 439287, 439691, 440085, 440471, 440852, 441255, 441650, 442057, 442442,
  442843, 443233, 443635, 444022, 444424, 444834, 445229, 445633, 446027, 446428, 446834, 447226, 447621, 448021
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check24 : checkRow 6291456 3547 2049 431502 row24 = true := by
  decide +kernel

private def row25 : Row :=
  ⟨464881, [
  448200, 448427, 448683, 448906, 449136, 449365, 449599, 449829, 450074, 450315, 450546, 450769, 450998, 451230,
  451465, 451703, 451934, 452182, 452424, 452636, 452860, 453097, 453321, 453543, 453781, 454013, 454252, 454464,
  454702, 454920, 455155, 455385, 455622, 455852, 456083, 456307, 456535, 456760, 457003, 457233, 457472, 457710,
  457947, 458188, 458426, 458666, 458899, 459141, 459366, 459598, 459839, 460061, 460289, 460533, 460771, 461007,
  461254, 461490, 461722, 461947, 462176, 462409, 462645, 462878, 463107, 463320, 463556, 463791, 464034, 464270,
  464498, 464743
], [
  448412, 448834, 449222, 449634, 450041, 450450, 450843, 451244, 451651, 452063, 452474, 452853, 453258, 453644,
  454055, 454446, 454845, 455237, 455641, 456043, 456440, 456834, 457242, 457654, 458064, 458482, 458887, 459303,
  459704, 460101, 460506, 460913, 461344, 461740, 462135, 462540, 462943, 463324, 463727, 464144, 464552
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check25 : checkRow 6553600 3620 2091 448182 row25 = true := by
  decide +kernel

private def row26 : Row :=
  ⟨481615, [
  464975, 465222, 465446, 465688, 465921, 466157, 466389, 466633, 466873, 467089, 467337, 467583, 467824, 468075,
  468323, 468536, 468784, 469015, 469261, 469497, 469738, 469977, 470203, 470440, 470671, 470912, 471143, 471371,
  471624, 471851, 472078, 472314, 472565, 472810, 473041, 473273, 473521, 473786, 474004, 474240, 474488, 474718,
  474953, 475191, 475431, 475655, 475891, 476127, 476369, 476613, 476843, 477077, 477317, 477541, 477786, 478027,
  478269, 478524, 478759, 479003, 479245, 479492, 479750, 479983, 480223, 480458, 480673, 480905, 481137, 481389
], [
  464963, 465380, 465784, 466184, 466599, 467001, 467426, 467838, 468273, 468670, 469081, 469496, 469905, 470308,
  470717, 471124, 471545, 471944, 472342, 472779, 473178, 473607, 474018, 474443, 474840, 475251, 475651, 476064,
  476473, 476883, 477292, 477694, 478120, 478543, 478965, 479392, 479814, 480230, 480624, 481019, 481443
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check26 : checkRow 6815744 3692 2132 464881 row26 = true := by
  decide +kernel

private def row27 : Row :=
  ⟨498177, [
  481633, 481868, 482104, 482352, 482589, 482824, 483075, 483332, 483565, 483805, 484047, 484267, 484511, 484740,
  484960, 485191, 485432, 485676, 485917, 486160, 486400, 486639, 486876, 487115, 487357, 487597, 487829, 488061,
  488295, 488536, 488783, 489016, 489262, 489505, 489744, 489980, 490228, 490462, 490704, 490949, 491187, 491419,
  491657, 491908, 492156, 492399, 492636, 492878, 493106, 493363, 493612, 493840, 494087, 494337, 494576, 494808,
  495064, 495312, 495554, 495784, 496030, 496271, 496491, 496761, 496996, 497240, 497477, 497715, 497964
], [
  481854, 482271, 482688, 483118, 483542, 483954, 484353, 484761, 485153, 485560, 485982, 486403, 486822, 487231,
  487645, 488045, 488462, 488881, 489297, 489711, 490128, 490548, 490966, 491362, 491788, 492212, 492634, 493042,
  493474, 493888, 494319, 494724, 495159, 495583, 495985, 496396, 496830, 497249, 497665, 498078
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check27 : checkRow 7077888 3762 2173 481615 row27 = true := by
  decide +kernel

private def row28 : Row :=
  ⟨514705, [
  498188, 498420, 498653, 498901, 499156, 499397, 499644, 499895, 500131, 500380, 500631, 500870, 501119, 501353,
  501585, 501825, 502069, 502295, 502539, 502786, 503038, 503288, 503521, 503770, 504018, 504266, 504501, 504746,
  505003, 505255, 505485, 505731, 505956, 506197, 506436, 506679, 506944, 507177, 507430, 507673, 507906, 508138,
  508383, 508640, 508880, 509108, 509365, 509603, 509838, 510067, 510324, 510571, 510814, 511069, 511324, 511576,
  511817, 512072, 512317, 512537, 512802, 513021, 513269, 513503, 513751, 514004, 514263, 514511
], [
  498473, 498894, 499331, 499746, 500167, 500604, 501036, 501437, 501848, 502263, 502677, 503104, 503524, 503957,
  504369, 504812, 505239, 505655, 506063, 506470, 506909, 507332, 507755, 508157, 508585, 508996, 509434, 509839,
  510264, 510678, 511122, 511560, 511982, 512398, 512825, 513234, 513650, 514083, 514530
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check28 : checkRow 7340032 3831 2213 498177 row28 = true := by
  decide +kernel

private def row29 : Row :=
  ⟨531252, [
  514766, 515021, 515277, 515518, 515755, 515980, 516249, 516516, 516742, 516986, 517231, 517473, 517735, 517983,
  518221, 518475, 518719, 518967, 519224, 519465, 519701, 519956, 520207, 520463, 520714, 520962, 521203, 521440,
  521697, 521941, 522203, 522450, 522688, 522932, 523184, 523414, 523660, 523896, 524141, 524407, 524639, 524888,
  525137, 525380, 525647, 525882, 526139, 526362, 526603, 526852, 527110, 527349, 527614, 527862, 528131, 528360,
  528615, 528858, 529100, 529344, 529608, 529869, 530130, 530380, 530638, 530879, 531134
], [
  514968, 515408, 515815, 516248, 516672, 517095, 517525, 517960, 518388, 518813, 519253, 519665, 520102, 520540,
  520971, 521381, 521820, 522264, 522681, 523100, 523521, 523938, 524375, 524800, 525219, 525665, 526096, 526497,
  526925, 527355, 527805, 528245, 528677, 529087, 529519, 529979, 530412, 530851
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check29 : checkRow 7602176 3899 2252 514705 row29 = true := by
  decide +kernel

private def row30 : Row :=
  ⟨547712, [
  531383, 531630, 531894, 532138, 532396, 532646, 532902, 533152, 533396, 533641, 533879, 534148, 534395, 534646,
  534887, 535135, 535394, 535645, 535895, 536145, 536409, 536653, 536906, 537142, 537393, 537646, 537892, 538147,
  538410, 538650, 538912, 539163, 539407, 539660, 539906, 540156, 540414, 540656, 540904, 541153, 541409, 541655,
  541894, 542142, 542398, 542668, 542902, 543162, 543432, 543687, 543944, 544184, 544444, 544685, 544926, 545173,
  545433, 545671, 545915, 546164, 546411, 546662, 546919, 547178, 547434
], [
  531290, 531721, 532156, 532603, 533042, 533466, 533879, 534326, 534756, 535190, 535628, 536061, 536508, 536931,
  537355, 537785, 538230, 538666, 539115, 539536, 539965, 540407, 540835, 541266, 541698, 542119, 542562, 542990,
  543457, 543899, 544335, 544761, 545180, 545609, 546039, 546471, 546911, 547352
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check30 : checkRow 7864320 3966 2290 531252 row30 = true := by
  decide +kernel

private def row31 : Row :=
  ⟨564163, [
  547715, 547949, 548202, 548443, 548692, 548938, 549200, 549460, 549727, 549980, 550238, 550483, 550725, 550984,
  551256, 551512, 551764, 552007, 552258, 552521, 552786, 553043, 553308, 553559, 553809, 554057, 554320, 554576,
  554835, 555100, 555345, 555610, 555853, 556106, 556347, 556592, 556856, 557116, 557371, 557643, 557893, 558141,
  558398, 558650, 558912, 559161, 559432, 559679, 559942, 560190, 560451, 560694, 560950, 561211, 561476, 561749,
  562005, 562254, 562502, 562749, 563008, 563255, 563526, 563774, 564046
], [
  547827, 548246, 548667, 549090, 549556, 550007, 550436, 550861, 551337, 551767, 552198, 552643, 553103, 553546,
  553968, 554423, 554869, 555318, 555753, 556180, 556607, 557070, 557509, 557958, 558396, 558847, 559283, 559724,
  560173, 560604, 561051, 561506, 561974, 562408, 562829, 563267, 563719
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check31 : checkRow 8126464 4031 2328 547712 row31 = true := by
  decide +kernel

private def row32 : Row :=
  ⟨580619, [
  564294, 564558, 564802, 565072, 565306, 565569, 565837, 566094, 566353, 566595, 566840, 567102, 567358, 567597,
  567855, 568105, 568371, 568632, 568885, 569133, 569387, 569653, 569925, 570188, 570443, 570707, 570972, 571224,
  571488, 571749, 572017, 572273, 572532, 572807, 573058, 573330, 573579, 573842, 574107, 574352, 574638, 574890,
  575141, 575379, 575665, 575930, 576203, 576465, 576713, 576975, 577236, 577493, 577760, 578021, 578292, 578558,
  578805, 579066, 579325, 579573, 579846, 580109, 580352, 580616
], [
  564167, 564615, 565069, 565494, 565947, 566401, 566815, 567270, 567678, 568131, 568591, 569031, 569471, 569932,
  570386, 570841, 571278, 571738, 572185, 572649, 573092, 573546, 574005, 574455, 574907, 575339, 575812, 576282,
  576714, 577165, 577620, 578082, 578541, 578990, 579421, 579880, 580318
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check32 : checkRow 8388608 4096 2365 564163 row32 = true := by
  decide +kernel

private def row33 : Row :=
  ⟨597016, [
  580894, 581159, 581431, 581669, 581946, 582183, 582427, 582701, 582974, 583237, 583497, 583758, 584014, 584279,
  584550, 584816, 585088, 585349, 585609, 585881, 586131, 586394, 586640, 586906, 587158, 587436, 587711, 587972,
  588244, 588505, 588746, 589038, 589309, 589551, 589818, 590072, 590343, 590592, 590846, 591119, 591366, 591644,
  591903, 592154, 592413, 592672, 592935, 593199, 593475, 593714, 593978, 594228, 594497, 594762, 595035, 595279,
  595561, 595819, 596086, 596338, 596585, 596872
], [
  580779, 581242, 581686, 582135, 582573, 583037, 583495, 583948, 584398, 584866, 585326, 585790, 586229, 586673,
  587127, 587594, 588064, 588516, 588973, 589426, 589874, 590336, 590768, 591221, 591695, 592133, 592581, 593043,
  593497, 593934, 594375, 594848, 595290, 595751, 596217, 596648
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check33 : checkRow 8650752 4160 2402 580619 row33 = true := by
  decide +kernel

private def row34 : Row :=
  ⟨613334, [
  597134, 597402, 597678, 597951, 598207, 598476, 598749, 599006, 599277, 599543, 599803, 600050, 600314, 600568,
  600831, 601094, 601367, 601634, 601907, 602177, 602452, 602685, 602955, 603201, 603460, 603731, 603994, 604244,
  604511, 604770, 605041, 605318, 605579, 605826, 606085, 606358, 606620, 606896, 607153, 607417, 607698, 607969,
  608236, 608502, 608769, 609041, 609300, 609555, 609812, 610078, 610341, 610602, 610875, 611157, 611433, 611695,
  611964, 612215, 612481, 612741, 613021, 613279
], [
  597120, 597581, 598065, 598521, 598977, 599430, 599881, 600333, 600783, 601231, 601720, 602178, 602628, 603063,
  603509, 603977, 604427, 604879, 605351, 605793, 606248, 606710, 607163, 607640, 608114, 608564, 609037, 609484,
  609941, 610389, 610848, 611332, 611792, 612237, 612698, 613167
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check34 : checkRow 8912896 4222 2438 597016 row34 = true := by
  decide +kernel

private def row35 : Row :=
  ⟨629686, [
  613556, 613827, 614098, 614368, 614634, 614910, 615161, 615432, 615707, 615975, 616255, 616528, 616805, 617072,
  617340, 617615, 617868, 618155, 618415, 618695, 618946, 619213, 619489, 619757, 620027, 620296, 620554, 620822,
  621101, 621383, 621637, 621912, 622191, 622441, 622706, 622975, 623244, 623517, 623772, 624056, 624334, 624605,
  624885, 625155, 625418, 625693, 625961, 626212, 626489, 626770, 627016, 627289, 627558, 627838, 628093, 628372,
  628642, 628908, 629176, 629430
], [
  613645, 614112, 614574, 615043, 615494, 615965, 616448, 616924, 617390, 617839, 618318, 618785, 619236, 619708,
  620176, 620631, 621105, 621576, 622045, 622493, 622963, 623424, 623890, 624379, 624849, 625319, 625781, 626232,
  626708, 627166, 627627, 628093, 628559, 629019, 629479
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check35 : checkRow 9175040 4284 2474 613334 row35 = true := by
  decide +kernel

private def row36 : Row :=
  ⟨646005, [
  629694, 629968, 630232, 630521, 630781, 631031, 631311, 631574, 631861, 632131, 632393, 632655, 632936, 633203,
  633475, 633748, 634030, 634307, 634578, 634831, 635112, 635369, 635649, 635919, 636199, 636468, 636738, 637008,
  637293, 637554, 637813, 638096, 638374, 638653, 638955, 639231, 639503, 639777, 640042, 640306, 640567, 640855,
  641125, 641404, 641675, 641942, 642214, 642479, 642772, 643041, 643323, 643587, 643859, 644150, 644418, 644684,
  644979, 645245, 645511, 645779
], [
  629947, 630418, 630877, 631343, 631818, 632282, 632748, 633218, 633689, 634174, 634638, 635108, 635569, 636037,
  636523, 636987, 637460, 637922, 638403, 638906, 639390, 639853, 640313, 640782, 641253, 641741, 642204, 642680,
  643157, 643634, 644117, 644582, 645065, 645529, 645985
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check36 : checkRow 9437184 4344 2509 629686 row36 = true := by
  decide +kernel

private def row37 : Row :=
  ⟨662226, [
  646039, 646305, 646586, 646869, 647123, 647396, 647675, 647965, 648237, 648522, 648796, 649072, 649341, 649607,
  649899, 650152, 650419, 650691, 650960, 651233, 651504, 651784, 652065, 652349, 652639, 652902, 653171, 653461,
  653744, 654005, 654301, 654564, 654831, 655079, 655361, 655621, 655905, 656193, 656465, 656738, 657000, 657275,
  657551, 657829, 658104, 658389, 658661, 658927, 659197, 659477, 659750, 660015, 660295, 660582, 660859, 661143,
  661402, 661687, 661953, 662221
], [
  646464, 646942, 647403, 647888, 648380, 648855, 649324, 649799, 650257, 650733, 651199, 651682, 652160, 652657,
  653118, 653612, 654091, 654562, 655010, 655485, 655961, 656448, 656914, 657389, 657859, 658351, 658817, 659280,
  659763, 660229, 660731, 661204, 661678, 662146
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check37 : checkRow 9699328 4404 2544 646005 row37 = true := by
  decide +kernel

private def row38 : Row :=
  ⟨678426, [
  662501, 662783, 663054, 663329, 663589, 663861, 664121, 664405, 664678, 664961, 665234, 665519, 665787, 666081,
  666363, 666631, 666912, 667197, 667491, 667765, 668053, 668328, 668616, 668882, 669153, 669438, 669720, 670001,
  670274, 670559, 670839, 671105, 671383, 671667, 671945, 672222, 672510, 672783, 673053, 673346, 673641, 673919,
  674192, 674465, 674744, 675016, 675283, 675571, 675849, 676129, 676393, 676650, 676936, 677232, 677501, 677770,
  678041, 678317
], [
  662630, 663099, 663566, 664026, 664513, 664988, 665463, 665949, 666439, 666925, 667422, 667904, 668386, 668871,
  669348, 669845, 670314, 670800, 671278, 671761, 672246, 672733, 673214, 673710, 674194, 674680, 675150, 675625,
  676108, 676574, 677051, 677538, 678001
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check38 : checkRow 9961472 4464 2578 662226 row38 = true := by
  decide +kernel

private def row39 : Row :=
  ⟨694716, [
  678612, 678905, 679196, 679464, 679733, 680014, 680299, 680578, 680876, 681156, 681443, 681731, 682003, 682279,
  682557, 682844, 683124, 683384, 683681, 683937, 684220, 684503, 684793, 685082, 685362, 685653, 685935, 686197,
  686482, 686754, 687048, 687323, 687632, 687891, 688172, 688463, 688741, 689037, 689328, 689620, 689889, 690173,
  690462, 690745, 691023, 691322, 691599, 691887, 692154, 692443, 692721, 693017, 693292, 693590, 693878, 694161,
  694437
], [
  678501, 678991, 679478, 679957, 680445, 680945, 681440, 681934, 682403, 682893, 683362, 683851, 684336, 684826,
  685322, 685833, 686285, 686770, 687260, 687766, 688241, 688730, 689239, 689732, 690221, 690719, 691208, 691706,
  692189, 692677, 693163, 693676, 694168, 694654
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check39 : checkRow 10223616 4522 2611 678426 row39 = true := by
  decide +kernel

private def row40 : Row :=
  ⟨710976, [
  694725, 695017, 695296, 695588, 695873, 696170, 696439, 696728, 697001, 697290, 697552, 697839, 698126, 698404,
  698707, 698988, 699281, 699570, 699868, 700140, 700409, 700690, 700982, 701260, 701558, 701831, 702118, 702392,
  702678, 702954, 703243, 703538, 703822, 704102, 704392, 704686, 704984, 705258, 705537, 705822, 706111, 706419,
  706710, 706994, 707295, 707572, 707861, 708152, 708442, 708734, 709039, 709324, 709598, 709885, 710156, 710443,
  710740
], [
  695169, 695647, 696153, 696647, 697124, 697600, 698087, 698598, 699095, 699592, 700093, 700565, 701058, 701558,
  702029, 702527, 703005, 703516, 704014, 704504, 705015, 705502, 705991, 706522, 707012, 707514, 708008, 708526,
  709034, 709520, 710009, 710498
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check40 : checkRow 10485760 4579 2645 694716 row40 = true := by
  decide +kernel

private def row41 : Row :=
  ⟨727128, [
  711011, 711302, 711582, 711863, 712151, 712415, 712699, 712995, 713278, 713549, 713841, 714135, 714423, 714704,
  715010, 715290, 715558, 715848, 716119, 716424, 716727, 717017, 717309, 717591, 717879, 718174, 718465, 718739,
  719024, 719302, 719595, 719880, 720172, 720472, 720767, 721056, 721323, 721616, 721913, 722215, 722496, 722785,
  723082, 723379, 723665, 723952, 724250, 724532, 724805, 725108, 725389, 725685, 725955, 726262, 726541, 726841,
  727111
], [
  710991, 711486, 711975, 712445, 712953, 713432, 713929, 714434, 714935, 715418, 715915, 716415, 716932, 717435,
  717927, 718426, 718928, 719402, 719907, 720413, 720916, 721405, 721918, 722419, 722921, 723450, 723938, 724440,
  724921, 725433, 725924, 726426, 726932
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check41 : checkRow 10747904 4636 2677 710976 row41 = true := by
  decide +kernel

private def row42 : Row :=
  ⟨743287, [
  727396, 727673, 727964, 728258, 728547, 728825, 729118, 729419, 729706, 730002, 730313, 730603, 730885, 731185,
  731485, 731767, 732056, 732364, 732650, 732938, 733233, 733543, 733821, 734104, 734368, 734656, 734939, 735231,
  735520, 735828, 736119, 736411, 736719, 737003, 737300, 737607, 737902, 738182, 738483, 738770, 739067, 739348,
  739640, 739926, 740222, 740503, 740780, 741080, 741370, 741669, 741966, 742265, 742541, 742844, 743124
], [
  727413, 727908, 728410, 728912, 729418, 729930, 730442, 730936, 731464, 731957, 732469, 732969, 733494, 733997,
  734459, 734958, 735463, 735977, 736485, 736998, 737522, 738033, 738540, 739037, 739532, 740031, 740533, 741036,
  741538, 742061, 742553, 743058
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check42 : checkRow 11010048 4693 2710 727128 row42 = true := by
  decide +kernel

private def row43 : Row :=
  ⟨759401, [
  743412, 743694, 743983, 744285, 744592, 744882, 745152, 745449, 745752, 746037, 746333, 746637, 746918, 747205,
  747495, 747787, 748085, 748385, 748673, 748965, 749250, 749545, 749827, 750124, 750408, 750697, 751004, 751307,
  751586, 751880, 752169, 752478, 752767, 753055, 753331, 753629, 753933, 754215, 754528, 754837, 755128, 755430,
  755739, 756026, 756317, 756597, 756888, 757197, 757485, 757774, 758056, 758349, 758639, 758961, 759255
], [
  743555, 744050, 744584, 745060, 745567, 746083, 746600, 747096, 747588, 748110, 748618, 749121, 749628, 750129,
  750620, 751136, 751648, 752150, 752670, 753155, 753668, 754183, 754712, 755234, 755757, 756262, 756757, 757262,
  757773, 758272, 758783, 759322
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check43 : checkRow 11272192 4748 2742 743287 row43 = true := by
  decide +kernel

private def row44 : Row :=
  ⟨775549, [
  759550, 759868, 760173, 760468, 760763, 761052, 761354, 761644, 761938, 762242, 762544, 762830, 763129, 763422,
  763717, 764034, 764346, 764661, 764961, 765263, 765539, 765819, 766099, 766405, 766718, 767015, 767317, 767608,
  767905, 768193, 768463, 768777, 769073, 769366, 769690, 769977, 770267, 770565, 770867, 771156, 771445, 771753,
  772044, 772342, 772643, 772943, 773241, 773525, 773826, 774114, 774394, 774718, 775033, 775329
], [
  759844, 760360, 760867, 761386, 761898, 762401, 762928, 763430, 763955, 764501, 765043, 765534, 766012, 766529,
  767072, 767580, 768091, 768580, 769110, 769628, 770138, 770651, 771163, 771677, 772196, 772717, 773227, 773710,
  774241, 774769, 775294
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check44 : checkRow 11534336 4803 2774 759401 row44 = true := by
  decide +kernel

private def row45 : Row :=
  ⟨791652, [
  775627, 775933, 776236, 776526, 776829, 777126, 777421, 777715, 778007, 778302, 778578, 778886, 779174, 779491,
  779811, 780103, 780393, 780712, 781002, 781299, 781591, 781897, 782203, 782491, 782795, 783101, 783391, 783729,
  784007, 784300, 784604, 784909, 785230, 785536, 785837, 786130, 786409, 786716, 787013, 787323, 787624, 787931,
  788212, 788501, 788812, 789126, 789412, 789703, 790007, 790303, 790610, 790899, 791208, 791511
], [
  775816, 776346, 776849, 777368, 777874, 778369, 778887, 779414, 779944, 780453, 780979, 781488, 782015, 782535,
  783061, 783587, 784102, 784626, 785162, 785696, 786209, 786711, 787243, 787759, 788262, 788784, 789315, 789820,
  790337, 790854, 791379
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check45 : checkRow 11796480 4857 2805 775549 row45 = true := by
  decide +kernel

private def row46 : Row :=
  ⟨807738, [
  791833, 792132, 792418, 792726, 793020, 793312, 793617, 793900, 794200, 794507, 794809, 795121, 795422, 795720,
  796013, 796320, 796628, 796946, 797260, 797545, 797842, 798137, 798443, 798749, 799033, 799342, 799642, 799945,
  800245, 800537, 800850, 801167, 801464, 801768, 802079, 802406, 802689, 802987, 803273, 803576, 803882, 804189,
  804493, 804806, 805107, 805392, 805707, 806026, 806322, 806626, 806946, 807277, 807576
], [
  791927, 792429, 792960, 793465, 793970, 794498, 795035, 795565, 796061, 796596, 797140, 797663, 798163, 798696,
  799203, 799734, 800250, 800768, 801319, 801834, 802389, 802891, 803400, 803935, 804453, 804991, 805501, 806048,
  806562, 807117, 807652
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check46 : checkRow 12058624 4911 2836 791652 row46 = true := by
  decide +kernel

private def row47 : Row :=
  ⟨823749, [
  807884, 808177, 808472, 808771, 809051, 809359, 809664, 809989, 810307, 810637, 810939, 811240, 811560, 811844,
  812147, 812457, 812763, 813071, 813392, 813695, 814011, 814317, 814609, 814913, 815214, 815523, 815832, 816125,
  816452, 816740, 817037, 817353, 817661, 817963, 818276, 818557, 818849, 819137, 819448, 819775, 820095, 820403,
  820705, 820987, 821295, 821608, 821911, 822219, 822520, 822811, 823124, 823428, 823732
], [
  808177, 808689, 809193, 809727, 810279, 810847, 811356, 811881, 812415, 812941, 813493, 814025, 814545, 815063,
  815601, 816120, 816659, 817177, 817721, 818243, 818740, 819267, 819807, 820351, 820868, 821399, 821923, 822453,
  822967, 823497
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check47 : checkRow 12320768 4964 2867 807738 row47 = true := by
  decide +kernel

private def row48 : Row :=
  ⟨839845, [
  824042, 824353, 824662, 824973, 825291, 825605, 825911, 826215, 826517, 826835, 827137, 827457, 827754, 828055,
  828361, 828659, 828961, 829269, 829587, 829897, 830205, 830521, 830820, 831132, 831425, 831743, 832079, 832390,
  832699, 833014, 833329, 833647, 833953, 834246, 834566, 834885, 835187, 835503, 835822, 836125, 836420, 836740,
  837052, 837355, 837660, 837971, 838276, 838592, 838909, 839219, 839537, 839834
], [
  824032, 824566, 825102, 825647, 826182, 826720, 827251, 827779, 828300, 828828, 829354, 829899, 830436, 830977,
  831487, 832066, 832598, 833142, 833687, 834209, 834759, 835296, 835849, 836367, 836901, 837446, 837971, 838499,
  839054, 839594
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check48 : checkRow 12582912 5017 2897 823749 row48 = true := by
  decide +kernel

private def row49 : Row :=
  ⟨855732, [
  840163, 840468, 840769, 841097, 841408, 841713, 842018, 842306, 842622, 842938, 843233, 843533, 843840, 844142,
  844457, 844752, 845068, 845381, 845678, 845991, 846299, 846608, 846922, 847225, 847542, 847836, 848143, 848445,
  848759, 849081, 849400, 849724, 850021, 850339, 850668, 850958, 851259, 851581, 851879, 852191, 852514, 852802,
  853099, 853400, 853719, 854040, 854338, 854647, 854934, 855256, 855564
], [
  840135, 840663, 841218, 841745, 842262, 842813, 843323, 843858, 844392, 844912, 845445, 845985, 846522, 847043,
  847591, 848108, 848641, 849202, 849751, 850281, 850828, 851348, 851887, 852435, 852957, 853473, 854026, 854554,
  855072, 855611
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check49 : checkRow 12845056 5069 2927 839845 row49 = true := by
  decide +kernel

private def row50 : Row :=
  ⟨871735, [
  855891, 856191, 856487, 856813, 857133, 857446, 857765, 858086, 858380, 858691, 859002, 859304, 859608, 859933,
  860261, 860578, 860886, 861209, 861529, 861838, 862150, 862476, 862789, 863092, 863415, 863725, 864027, 864356,
  864660, 864960, 865262, 865576, 865903, 866234, 866539, 866853, 867140, 867473, 867791, 868109, 868428, 868759,
  869051, 869362, 869687, 870001, 870316, 870624, 870945, 871254, 871592
], [
  856152, 856691, 857243, 857791, 858327, 858870, 859391, 859937, 860485, 861043, 861592, 862133, 862672, 863232,
  863768, 864307, 864841, 865372, 865918, 866472, 867000, 867553, 868108, 868678, 869193, 869749, 870291, 870824,
  871399
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check50 : checkRow 13107200 5120 2957 855732 row50 = true := by
  decide +kernel

private def row51 : Row :=
  ⟨887642, [
  871898, 872218, 872536, 872844, 873159, 873483, 873799, 874099, 874412, 874716, 875028, 875346, 875672, 876002,
  876291, 876609, 876915, 877233, 877527, 877848, 878159, 878482, 878808, 879101, 879438, 879750, 880061, 880364,
  880681, 881000, 881319, 881627, 881953, 882258, 882561, 882898, 883207, 883525, 883829, 884152, 884477, 884788,
  885133, 885439, 885744, 886080, 886413, 886735, 887047, 887336
], [
  871931, 872483, 873023, 873590, 874112, 874653, 875206, 875750, 876285, 876814, 877366, 877911, 878456, 878996,
  879545, 880091, 880623, 881173, 881723, 882264, 882818, 883366, 883906, 884464, 885028, 885566, 886121, 886697,
  887233
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check51 : checkRow 13369344 5171 2986 871735 row51 = true := by
  decide +kernel

private def row52 : Row :=
  ⟨903648, [
  887676, 888000, 888320, 888629, 888950, 889270, 889591, 889927, 890263, 890581, 890887, 891212, 891518, 891831,
  892159, 892480, 892792, 893127, 893436, 893760, 894063, 894378, 894697, 895028, 895361, 895658, 895979, 896280,
  896596, 896932, 897283, 897608, 897921, 898225, 898549, 898872, 899197, 899508, 899828, 900137, 900458, 900799,
  901125, 901439, 901777, 902071, 902403, 902727, 903049, 903380
], [
  887791, 888346, 888886, 889453, 890027, 890582, 891129, 891672, 892227, 892766, 893330, 893885, 894411, 894987,
  895528, 896086, 896613, 897204, 897771, 898315, 898867, 899422, 899965, 900521, 901102, 901653, 902209, 902759,
  903333
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check52 : checkRow 13631488 5221 3015 887642 row52 = true := by
  decide +kernel

private def row53 : Row :=
  ⟨919552, [
  903697, 904033, 904364, 904687, 905002, 905336, 905654, 905969, 906287, 906607, 906916, 907238, 907546, 907861,
  908180, 908498, 908800, 909131, 909438, 909748, 910077, 910388, 910716, 911033, 911342, 911682, 912013, 912335,
  912651, 912965, 913287, 913583, 913922, 914233, 914570, 914886, 915232, 915546, 915869, 916190, 916502, 916854,
  917173, 917495, 917813, 918138, 918466, 918810, 919113, 919430
], [
  903896, 904452, 905016, 905596, 906127, 906682, 907225, 907772, 908320, 908857, 909411, 909958, 910495, 911058,
  911619, 912196, 912735, 913290, 913848, 914392, 914963, 915526, 916088, 916645, 917211, 917771, 918343, 918907,
  919457
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check53 : checkRow 13893632 5271 3044 903648 row53 = true := by
  decide +kernel

private def row54 : Row :=
  ⟨935512, [
  919761, 920079, 920399, 920719, 921043, 921359, 921668, 921985, 922294, 922623, 922942, 923274, 923595, 923910,
  924237, 924578, 924903, 925222, 925548, 925871, 926214, 926526, 926860, 927193, 927517, 927848, 928168, 928482,
  928803, 929134, 929480, 929779, 930112, 930436, 930765, 931093, 931430, 931786, 932113, 932438, 932753, 933086,
  933411, 933758, 934089, 934419, 934731, 935058, 935382
], [
  920021, 920577, 921121, 921668, 922215, 922771, 923335, 923896, 924465, 925028, 925591, 926159, 926718, 927298,
  927860, 928424, 928978, 929556, 930108, 930674, 931235, 931854, 932410, 932961, 933547, 934119, 934678, 935241
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check54 : checkRow 14155776 5321 3073 919552 row54 = true := by
  decide +kernel

private def row55 : Row :=
  ⟨951351, [
  935691, 936030, 936346, 936665, 937000, 937330, 937650, 937971, 938299, 938613, 938937, 939293, 939616, 939932,
  940253, 940571, 940897, 941225, 941536, 941864, 942198, 942522, 942853, 943181, 943503, 943833, 944165, 944484,
  944812, 945147, 945491, 945812, 946141, 946487, 946810, 947122, 947439, 947765, 948077, 948403, 948729, 949060,
  949370, 949706, 950022, 950354, 950688, 951019
], [
  935803, 936360, 936919, 937486, 938044, 938602, 939185, 939750, 940307, 940862, 941418, 941980, 942553, 943126,
  943682, 944259, 944820, 945410, 945973, 946552, 947108, 947668, 948205, 948770, 949329, 949907, 950472, 951044
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check55 : checkRow 14417920 5370 3101 935512 row55 = true := by
  decide +kernel

private def row56 : Row :=
  ⟨967230, [
  951352, 951695, 952019, 952358, 952658, 952995, 953330, 953656, 953991, 954314, 954646, 954987, 955304, 955643,
  955977, 956301, 956628, 956970, 957321, 957640, 957972, 958298, 958624, 958968, 959290, 959613, 959945, 960272,
  960606, 960932, 961282, 961610, 961920, 962260, 962590, 962922, 963244, 963571, 963882, 964216, 964549, 964882,
  965200, 965525, 965848, 966181, 966507, 966835, 967176
], [
  951640, 952198, 952746, 953328, 953897, 954479, 955044, 955613, 956184, 956764, 957358, 957924, 958484, 959073,
  959628, 960204, 960773, 961366, 961914, 962498, 963066, 963624, 964189, 964756, 965314, 965879, 966449, 967026
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check56 : checkRow 14680064 5418 3129 951351 row56 = true := by
  decide +kernel

private def row57 : Row :=
  ⟨983029, [
  967511, 967857, 968189, 968483, 968808, 969143, 969470, 969797, 970134, 970470, 970794, 971130, 971458, 971784,
  972119, 972459, 972790, 973123, 973458, 973788, 974123, 974449, 974780, 975109, 975446, 975757, 976104, 976433,
  976776, 977101, 977430, 977761, 978089, 978425, 978752, 979095, 979411, 979749, 980077, 980410, 980774, 981112,
  981438, 981755, 982075, 982406, 982730
], [
  967619, 968196, 968738, 969301, 969867, 970457, 971019, 971584, 972172, 972751, 973338, 973905, 974479, 975049,
  975613, 976198, 976779, 977341, 977910, 978490, 979079, 979636, 980210, 980819, 981391, 981949, 982514
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check57 : checkRow 14942208 5467 3157 967230 row57 = true := by
  decide +kernel

private def row58 : Row :=
  ⟨998840, [
  983052, 983396, 983732, 984063, 984388, 984739, 985067, 985412, 985753, 986087, 986421, 986766, 987096, 987433,
  987786, 988113, 988445, 988775, 989111, 989440, 989781, 990123, 990454, 990782, 991112, 991445, 991788, 992121,
  992469, 992806, 993107, 993442, 993765, 994099, 994430, 994754, 995076, 995409, 995746, 996091, 996419, 996748,
  997067, 997405, 997733, 998078, 998408, 998758
], [
  983077, 983652, 984235, 984822, 985408, 985991, 986571, 987163, 987752, 988322, 988911, 989477, 990075, 990636,
  991206, 991805, 992391, 992973, 993517, 994087, 994657, 995213, 995797, 996380, 996954, 997532, 998110, 998695
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check58 : checkRow 15204352 5514 3184 983029 row58 = true := by
  decide +kernel

private def row59 : Row :=
  ⟨1014733, [
  999077, 999427, 999763, 1000095, 1000431, 1000770, 1001121, 1001463, 1001810, 1002158, 1002494, 1002829, 1003175, 1003502,
  1003833, 1004187, 1004535, 1004877, 1005216, 1005544, 1005884, 1006222, 1006584, 1006908, 1007240, 1007580, 1007920, 1008254,
  1008590, 1008935, 1009274, 1009605, 1009945, 1010275, 1010612, 1010979, 1011315, 1011648, 1011974, 1012309, 1012658, 1012986,
  1013328, 1013668, 1014023, 1014349, 1014679
], [
  999274, 999850, 1000438, 1001035, 1001629, 1002230, 1002810, 1003397, 1003979, 1004585, 1005173, 1005750, 1006349, 1006923,
  1007515, 1008109, 1008688, 1009276, 1009850, 1010438, 1011043, 1011627, 1012194, 1012774, 1013372, 1013973, 1014547
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check59 : checkRow 15466496 5562 3212 998840 row59 = true := by
  decide +kernel

private def row60 : Row :=
  ⟨1030567, [
  1015011, 1015359, 1015697, 1016031, 1016364, 1016709, 1017055, 1017379, 1017695, 1018043, 1018393, 1018718, 1019046, 1019379,
  1019723, 1020059, 1020397, 1020752, 1021086, 1021433, 1021780, 1022131, 1022491, 1022832, 1023176, 1023520, 1023866, 1024204,
  1024549, 1024869, 1025215, 1025555, 1025886, 1026217, 1026583, 1026917, 1027270, 1027604, 1027925, 1028271, 1028616, 1028954,
  1029297, 1029637, 1029975, 1030320
], [
  1015120, 1015712, 1016292, 1016885, 1017460, 1018038, 1018621, 1019192, 1019789, 1020361, 1020965, 1021565, 1022167, 1022770,
  1023372, 1023982, 1024564, 1025138, 1025717, 1026302, 1026909, 1027504, 1028058, 1028661, 1029266, 1029848, 1030437
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check60 : checkRow 15728640 5609 3239 1014733 row60 = true := by
  decide +kernel

private def row61 : Row :=
  ⟨1046324, [
  1030662, 1031000, 1031334, 1031670, 1032011, 1032356, 1032697, 1033051, 1033380, 1033708, 1034053, 1034387, 1034705, 1035056,
  1035415, 1035774, 1036095, 1036444, 1036774, 1037117, 1037459, 1037788, 1038138, 1038487, 1038829, 1039167, 1039504, 1039862,
  1040199, 1040525, 1040860, 1041196, 1041548, 1041870, 1042219, 1042558, 1042913, 1043259, 1043613, 1043961, 1044318, 1044646,
  1044987, 1045337, 1045693, 1046031
], [
  1031034, 1031612, 1032197, 1032794, 1033386, 1033972, 1034531, 1035131, 1035754, 1036326, 1036907, 1037509, 1038099, 1038691,
  1039279, 1039884, 1040469, 1041043, 1041630, 1042218, 1042822, 1043420, 1044021, 1044622, 1045208, 1045823
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check61 : checkRow 15990784 5655 3266 1030567 row61 = true := by
  decide +kernel

private def row62 : Row :=
  ⟨1062101, [
  1046359, 1046703, 1047059, 1047425, 1047761, 1048083, 1048426, 1048776, 1049128, 1049477, 1049835, 1050158, 1050487, 1050820,
  1051155, 1051484, 1051821, 1052180, 1052512, 1052849, 1053207, 1053552, 1053887, 1054233, 1054585, 1054930, 1055265, 1055617,
  1055967, 1056301, 1056679, 1057018, 1057364, 1057708, 1058066, 1058392, 1058713, 1059069, 1059414, 1059772, 1060114, 1060458,
  1060833, 1061174, 1061516, 1061872
], [
  1046407, 1047012, 1047616, 1048197, 1048797, 1049404, 1050003, 1050570, 1051149, 1051730, 1052330, 1052914, 1053522, 1054106,
  1054714, 1055309, 1055901, 1056503, 1057107, 1057718, 1058305, 1058889, 1059495, 1060097, 1060718, 1061321, 1061920
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check62 : checkRow 16252928 5701 3292 1046324 row62 = true := by
  decide +kernel

private def row63 : Row :=
  ⟨1077871, [
  1062196, 1062548, 1062886, 1063228, 1063573, 1063919, 1064243, 1064584, 1064934, 1065278, 1065609, 1065953, 1066305, 1066672,
  1067026, 1067377, 1067739, 1068076, 1068436, 1068770, 1069112, 1069458, 1069810, 1070162, 1070520, 1070868, 1071205, 1071556,
  1071907, 1072257, 1072603, 1072952, 1073273, 1073620, 1073976, 1074320, 1074672, 1075029, 1075377, 1075732, 1076075, 1076428,
  1076784, 1077134, 1077477, 1077829
], [
  1062512, 1063096, 1063694, 1064267, 1064870, 1065469, 1066052, 1066677, 1067285, 1067899, 1068514, 1069091, 1069692, 1070303,
  1070909, 1071511, 1072111, 1072721, 1073296, 1073903, 1074511, 1075109, 1075731, 1076334, 1076934, 1077544
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check63 : checkRow 16515072 5747 3319 1062101 row63 = true := by
  decide +kernel

private def row64 : Row :=
  ⟨1093705, [
  1078185, 1078516, 1078891, 1079248, 1079584, 1079934, 1080302, 1080652, 1080994, 1081328, 1081680, 1082039, 1082367, 1082709,
  1083073, 1083409, 1083771, 1084105, 1084438, 1084796, 1085144, 1085506, 1085856, 1086195, 1086551, 1086902, 1087249, 1087595,
  1087959, 1088304, 1088695, 1089058, 1089389, 1089752, 1090120, 1090465, 1090802, 1091172, 1091508, 1091876, 1092228, 1092577,
  1092931, 1093294, 1093642
], [
  1078156, 1078770, 1079382, 1079976, 1080605, 1081181, 1081792, 1082384, 1082988, 1083592, 1084193, 1084786, 1085398, 1086005,
  1086614, 1087218, 1087819, 1088450, 1089089, 1089690, 1090314, 1090903, 1091515, 1092156, 1092748, 1093364
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check64 : checkRow 16777216 5793 3345 1077871 row64 = true := by
  decide +kernel

private def row65 : Row :=
  ⟨1109376, [
  1093978, 1094325, 1094648, 1095021, 1095375, 1095742, 1096100, 1096438, 1096790, 1097152, 1097498, 1097842, 1098187, 1098553,
  1098893, 1099252, 1099594, 1099929, 1100290, 1100636, 1100979, 1101311, 1101659, 1101996, 1102345, 1102688, 1103038, 1103388,
  1103739, 1104073, 1104429, 1104789, 1105151, 1105510, 1105875, 1106204, 1106552, 1106909, 1107258, 1107609, 1107966, 1108321,
  1108669, 1109038
], [
  1093962, 1094544, 1095170, 1095786, 1096398, 1097016, 1097617, 1098214, 1098824, 1099438, 1100033, 1100637, 1101223, 1101828,
  1102417, 1103017, 1103623, 1104212, 1104828, 1105465, 1106073, 1106670, 1107275, 1107887, 1108506, 1109136
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check65 : checkRow 17039360 5838 3371 1093705 row65 = true := by
  decide +kernel

private def row66 : Row :=
  ⟨1125209, [
  1109407, 1109762, 1110105, 1110484, 1110860, 1111229, 1111580, 1111938, 1112268, 1112620, 1112979, 1113313, 1113664, 1114024,
  1114378, 1114734, 1115083, 1115452, 1115815, 1116195, 1116548, 1116895, 1117242, 1117597, 1117955, 1118320, 1118662, 1119006,
  1119349, 1119720, 1120093, 1120462, 1120809, 1121181, 1121560, 1121917, 1122262, 1122601, 1122952, 1123313, 1123662, 1124028,
  1124393, 1124748, 1125095
], [
  1109755, 1110375, 1111019, 1111627, 1112242, 1112845, 1113441, 1114066, 1114674, 1115295, 1115931, 1116555, 1117157, 1117775,
  1118390, 1118994, 1119614, 1120262, 1120879, 1121521, 1122133, 1122733, 1123344, 1123961, 1124596, 1125196
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check66 : checkRow 17301504 5882 3397 1109376 row66 = true := by
  decide +kernel

private def row67 : Row :=
  ⟨1140879, [
  1125457, 1125819, 1126177, 1126541, 1126897, 1127251, 1127575, 1127937, 1128297, 1128641, 1129020, 1129374, 1129734, 1130093,
  1130430, 1130780, 1131131, 1131475, 1131821, 1132178, 1132549, 1132904, 1133268, 1133622, 1133974, 1134320, 1134682, 1135028,
  1135395, 1135748, 1136094, 1136424, 1136780, 1137138, 1137487, 1137854, 1138220, 1138582, 1138969, 1139320, 1139669, 1140044,
  1140391, 1140741
], [
  1125829, 1126449, 1127073, 1127654, 1128277, 1128908, 1129526, 1130145, 1130743, 1131335, 1131934, 1132569, 1133201, 1133821,
  1134412, 1135028, 1135657, 1136245, 1136850, 1137461, 1138100, 1138741, 1139363, 1139993, 1140591
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check67 : checkRow 17563648 5927 3423 1125209 row67 = true := by
  decide +kernel

private def row68 : Row :=
  ⟨1156532, [
  1141085, 1141438, 1141785, 1142141, 1142494, 1142845, 1143233, 1143591, 1143952, 1144304, 1144656, 1145019, 1145380, 1145729,
  1146084, 1146429, 1146791, 1147161, 1147519, 1147898, 1148256, 1148642, 1149008, 1149377, 1149734, 1150110, 1150478, 1150835,
  1151186, 1151549, 1151892, 1152245, 1152605, 1152960, 1153302, 1153673, 1154024, 1154372, 1154746, 1155108, 1155441, 1155793,
  1156152, 1156486
], [
  1141203, 1141805, 1142417, 1143048, 1143681, 1144299, 1144913, 1145540, 1146138, 1146758, 1147377, 1148020, 1148685, 1149317,
  1149945, 1150582, 1151199, 1151811, 1152428, 1153034, 1153660, 1154251, 1154898, 1155495, 1156114
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check68 : checkRow 17825792 5971 3448 1140879 row68 = true := by
  decide +kernel

private def row69 : Row :=
  ⟨1172267, [
  1156851, 1157226, 1157594, 1157956, 1158299, 1158659, 1159019, 1159378, 1159756, 1160112, 1160469, 1160813, 1161164, 1161524,
  1161897, 1162246, 1162581, 1162947, 1163302, 1163658, 1164021, 1164385, 1164757, 1165116, 1165504, 1165888, 1166246, 1166609,
  1166961, 1167352, 1167700, 1168076, 1168444, 1168800, 1169163, 1169509, 1169899, 1170264, 1170624, 1171006, 1171359, 1171716,
  1172076
], [
  1156701, 1157354, 1157985, 1158599, 1159210, 1159864, 1160471, 1161074, 1161701, 1162314, 1162930, 1163549, 1164168, 1164807,
  1165460, 1166099, 1166728, 1167380, 1167996, 1168626, 1169255, 1169899, 1170524, 1171177, 1171782
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check69 : checkRow 18087936 6015 3473 1156532 row69 = true := by
  decide +kernel

private def row70 : Row :=
  ⟨1187884, [
  1172434, 1172769, 1173118, 1173484, 1173844, 1174210, 1174567, 1174925, 1175288, 1175661, 1176033, 1176411, 1176754, 1177103,
  1177469, 1177851, 1178208, 1178561, 1178934, 1179288, 1179628, 1179987, 1180345, 1180711, 1181069, 1181416, 1181790, 1182140,
  1182500, 1182858, 1183234, 1183598, 1183961, 1184325, 1184697, 1185049, 1185425, 1185791, 1186143, 1186535, 1186905, 1187262,
  1187641
], [
  1172403, 1172999, 1173621, 1174253, 1174867, 1175512, 1176156, 1176766, 1177381, 1178041, 1178648, 1179285, 1179883, 1180503,
  1181128, 1181750, 1182373, 1183005, 1183638, 1184272, 1184886, 1185532, 1186155, 1186813, 1187451
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check70 : checkRow 18350080 6058 3498 1172267 row70 = true := by
  decide +kernel

private def row71 : Row :=
  ⟨1203569, [
  1188003, 1188356, 1188734, 1189098, 1189464, 1189827, 1190215, 1190588, 1190959, 1191329, 1191686, 1192038, 1192377, 1192735,
  1193106, 1193461, 1193838, 1194199, 1194546, 1194930, 1195313, 1195700, 1196048, 1196423, 1196783, 1197164, 1197528, 1197891,
  1198249, 1198627, 1198969, 1199331, 1199694, 1200049, 1200415, 1200794, 1201148, 1201537, 1201882, 1202275, 1202632, 1203005,
  1203384
], [
  1188085, 1188716, 1189352, 1190000, 1190649, 1191286, 1191914, 1192501, 1193135, 1193765, 1194387, 1195036, 1195704, 1196322,
  1196971, 1197606, 1198228, 1198850, 1199475, 1200100, 1200746, 1201394, 1202007, 1202658, 1203312
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check71 : checkRow 18612224 6101 3523 1187884 row71 = true := by
  decide +kernel

private def row72 : Row :=
  ⟨1219173, [
  1203747, 1204113, 1204457, 1204820, 1205181, 1205518, 1205895, 1206260, 1206638, 1207032, 1207397, 1207779, 1208160, 1208507,
  1208872, 1209231, 1209592, 1209949, 1210346, 1210706, 1211079, 1211430, 1211804, 1212183, 1212520, 1212896, 1213271, 1213653,
  1214019, 1214387, 1214746, 1215094, 1215478, 1215846, 1216218, 1216593, 1216947, 1217305, 1217657, 1218026, 1218418, 1218771,
  1219163
], [
  1203929, 1204544, 1205181, 1205797, 1206431, 1207108, 1207749, 1208387, 1209019, 1209627, 1210289, 1210933, 1211550, 1212197,
  1212813, 1213463, 1214111, 1214737, 1215369, 1216010, 1216654, 1217261, 1217883, 1218551
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check72 : checkRow 18874368 6144 3548 1203569 row72 = true := by
  decide +kernel

private def row73 : Row :=
  ⟨1234798, [
  1219519, 1219886, 1220256, 1220647, 1221005, 1221370, 1221717, 1222095, 1222472, 1222844, 1223229, 1223564, 1223929, 1224297,
  1224668, 1225041, 1225394, 1225778, 1226152, 1226532, 1226896, 1227267, 1227629, 1227993, 1228359, 1228731, 1229116, 1229483,
  1229866, 1230239, 1230615, 1230992, 1231349, 1231702, 1232097, 1232469, 1232845, 1233205, 1233571, 1233958, 1234351, 1234718
], [
  1219206, 1219823, 1220483, 1221111, 1221724, 1222374, 1223039, 1223655, 1224279, 1224914, 1225547, 1226205, 1226858, 1227481,
  1228119, 1228760, 1229416, 1230054, 1230718, 1231350, 1231985, 1232645, 1233279, 1233932, 1234599
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check73 : checkRow 19136512 6187 3572 1219173 row73 = true := by
  decide +kernel

private def row74 : Row :=
  ⟨1250343, [
  1235075, 1235456, 1235831, 1236223, 1236583, 1236952, 1237339, 1237722, 1238077, 1238475, 1238817, 1239181, 1239565, 1239936,
  1240282, 1240641, 1241036, 1241395, 1241778, 1242137, 1242502, 1242868, 1243250, 1243603, 1243973, 1244323, 1244697, 1245071,
  1245427, 1245786, 1246143, 1246536, 1246909, 1247302, 1247660, 1248051, 1248435, 1248807, 1249177, 1249531, 1249895, 1250269
], [
  1235222, 1235875, 1236537, 1237180, 1237839, 1238497, 1239110, 1239764, 1240376, 1241032, 1241662, 1242302, 1242944, 1243574,
  1244203, 1244836, 1245460, 1246090, 1246752, 1247413, 1248065, 1248716, 1249352, 1249989
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check74 : checkRow 19398656 6229 3597 1234798 row74 = true := by
  decide +kernel

private def row75 : Row :=
  ⟨1266011, [
  1250636, 1251026, 1251394, 1251758, 1252142, 1252526, 1252910, 1253287, 1253664, 1254021, 1254386, 1254757, 1255139, 1255525,
  1255905, 1256276, 1256659, 1257029, 1257406, 1257773, 1258162, 1258541, 1258932, 1259313, 1259674, 1260051, 1260434, 1260792,
  1261158, 1261551, 1261942, 1262306, 1262666, 1263048, 1263427, 1263813, 1264191, 1264533, 1264902, 1265287, 1265665
], [
  1250626, 1251279, 1251921, 1252586, 1253243, 1253888, 1254522, 1255172, 1255837, 1256485, 1257149, 1257780, 1258446, 1259124,
  1259749, 1260415, 1261035, 1261702, 1262360, 1262992, 1263649, 1264316, 1264939, 1265595
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check75 : checkRow 19660800 6271 3621 1250343 row75 = true := by
  decide +kernel

private def row76 : Row :=
  ⟨1281651, [
  1266059, 1266437, 1266814, 1267180, 1267573, 1267947, 1268346, 1268709, 1269073, 1269451, 1269828, 1270206, 1270591, 1270968,
  1271335, 1271718, 1272084, 1272482, 1272869, 1273250, 1273620, 1273995, 1274365, 1274747, 1275136, 1275506, 1275881, 1276261,
  1276640, 1277023, 1277399, 1277763, 1278136, 1278508, 1278866, 1279244, 1279626, 1280002, 1280382, 1280785, 1281170, 1281570
], [
  1266263, 1266919, 1267573, 1268239, 1268876, 1269514, 1270181, 1270832, 1271482, 1272139, 1272822, 1273459, 1274120, 1274768,
  1275431, 1276082, 1276729, 1277390, 1278023, 1278674, 1279318, 1279967, 1280629, 1281318
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check76 : checkRow 19922944 6312 3645 1266011 row76 = true := by
  decide +kernel

private def row77 : Row :=
  ⟨1297106, [
  1281933, 1282285, 1282672, 1283039, 1283398, 1283764, 1284133, 1284521, 1284912, 1285295, 1285663, 1286040, 1286417, 1286776,
  1287160, 1287545, 1287918, 1288284, 1288664, 1289058, 1289444, 1289819, 1290177, 1290555, 1290930, 1291312, 1291690, 1292080,
  1292471, 1292842, 1293232, 1293622, 1293989, 1294361, 1294740, 1295098, 1295476, 1295847, 1296235, 1296601, 1296958
], [
  1281973, 1282609, 1283242, 1283876, 1284528, 1285208, 1285852, 1286506, 1287145, 1287811, 1288453, 1289112, 1289782, 1290408,
  1291064, 1291719, 1292408, 1293058, 1293730, 1294365, 1295004, 1295652, 1296313, 1296941
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check77 : checkRow 20185088 6354 3669 1281651 row77 = true := by
  decide +kernel

private def row78 : Row :=
  ⟨1312746, [
  1297346, 1297734, 1298105, 1298508, 1298882, 1299242, 1299611, 1300006, 1300393, 1300774, 1301160, 1301559, 1301942, 1302295,
  1302680, 1303051, 1303438, 1303811, 1304197, 1304613, 1304971, 1305348, 1305754, 1306140, 1306503, 1306871, 1307248, 1307638,
  1308044, 1308404, 1308786, 1309147, 1309541, 1309920, 1310301, 1310697, 1311094, 1311495, 1311875, 1312266, 1312660
], [
  1297615, 1298265, 1298932, 1299556, 1300236, 1300903, 1301586, 1302216, 1302886, 1303542, 1304196, 1304873, 1305531, 1306211,
  1306839, 1307495, 1308184, 1308825, 1309490, 1310132, 1310827, 1311515, 1312177
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check78 : checkRow 20447232 6395 3693 1297106 row78 = true := by
  decide +kernel

private def row79 : Row :=
  ⟨1328230, [
  1313054, 1313429, 1313817, 1314183, 1314574, 1314948, 1315340, 1315716, 1316103, 1316472, 1316870, 1317233, 1317625, 1317998,
  1318372, 1318760, 1319138, 1319502, 1319881, 1320254, 1320649, 1321044, 1321433, 1321814, 1322200, 1322582, 1322979, 1323371,
  1323750, 1324127, 1324497, 1324871, 1325263, 1325639, 1326027, 1326411, 1326773, 1327166, 1327556, 1327930
], [
  1312856, 1313518, 1314175, 1314834, 1315514, 1316167, 1316836, 1317480, 1318157, 1318799, 1319444, 1320085, 1320784, 1321438,
  1322109, 1322777, 1323451, 1324107, 1324748, 1325421, 1326087, 1326723, 1327410, 1328062
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check79 : checkRow 20709376 6436 3716 1312746 row79 = true := by
  decide +kernel

private def row80 : Row :=
  ⟨1343756, [
  1328294, 1328691, 1329093, 1329474, 1329859, 1330248, 1330644, 1331047, 1331429, 1331795, 1332189, 1332589, 1332956, 1333357,
  1333760, 1334119, 1334505, 1334883, 1335257, 1335626, 1336020, 1336409, 1336789, 1337199, 1337572, 1337945, 1338336, 1338734,
  1339102, 1339458, 1339841, 1340250, 1340638, 1341008, 1341388, 1341783, 1342163, 1342536, 1342922, 1343302, 1343676
], [
  1328722, 1329400, 1330064, 1330757, 1331435, 1332086, 1332762, 1333438, 1334100, 1334745, 1335413, 1336071, 1336734, 1337411,
  1338080, 1338757, 1339380, 1340062, 1340736, 1341383, 1342059, 1342714, 1343371
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check80 : checkRow 20971520 6476 3740 1328230 row80 = true := by
  decide +kernel

private def row81 : Row :=
  ⟨1359382, [
  1344065, 1344435, 1344824, 1345218, 1345626, 1346020, 1346423, 1346815, 1347211, 1347598, 1347991, 1348369, 1348761, 1349136,
  1349524, 1349903, 1350300, 1350681, 1351056, 1351444, 1351834, 1352220, 1352612, 1353010, 1353398, 1353791, 1354161, 1354562,
  1354934, 1355322, 1355702, 1356093, 1356492, 1356893, 1357299, 1357694, 1358086, 1358488, 1358886, 1359254
], [
  1344033, 1344692, 1345373, 1346059, 1346767, 1347434, 1348114, 1348773, 1349445, 1350101, 1350762, 1351432, 1352107, 1352787,
  1353459, 1354119, 1354793, 1355462, 1356125, 1356829, 1357526, 1358197, 1358896
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check81 : checkRow 21233664 6517 3763 1343756 row81 = true := by
  decide +kernel

private def row82 : Row :=
  ⟨1374873, [
  1359648, 1360000, 1360392, 1360769, 1361151, 1361542, 1361932, 1362316, 1362710, 1363095, 1363478, 1363865, 1364260, 1364652,
  1365049, 1365447, 1365830, 1366242, 1366611, 1367007, 1367401, 1367779, 1368166, 1368538, 1368936, 1369317, 1369714, 1370119,
  1370507, 1370900, 1371296, 1371680, 1372083, 1372474, 1372862, 1373245, 1373631, 1374042, 1374446, 1374814
], [
  1359551, 1360196, 1360857, 1361523, 1362194, 1362861, 1363540, 1364209, 1364897, 1365571, 1366270, 1366927, 1367601, 1368265,
  1368936, 1369606, 1370300, 1370981, 1371653, 1372344, 1373015, 1373689, 1374382
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check82 : checkRow 21495808 6557 3786 1359382 row82 = true := by
  decide +kernel

private def row83 : Row :=
  ⟨1390439, [
  1375210, 1375605, 1375975, 1376400, 1376791, 1377182, 1377549, 1377945, 1378337, 1378732, 1379129, 1379514, 1379900, 1380307,
  1380698, 1381082, 1381478, 1381868, 1382262, 1382675, 1383056, 1383426, 1383830, 1384230, 1384623, 1385020, 1385429, 1385830,
  1386249, 1386628, 1387029, 1387406, 1387796, 1388179, 1388577, 1388966, 1389360, 1389745, 1390153
], [
  1375040, 1375724, 1376421, 1377097, 1377751, 1378431, 1379125, 1379798, 1380481, 1381157, 1381835, 1382526, 1383186, 1383875,
  1384560, 1385249, 1385965, 1386641, 1387306, 1387984, 1388677, 1389349, 1390027
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check83 : checkRow 21757952 6597 3809 1374873 row83 = true := by
  decide +kernel

private def row84 : Row :=
  ⟨1405839, [
  1390529, 1390933, 1391354, 1391747, 1392163, 1392548, 1392931, 1393311, 1393707, 1394072, 1394449, 1394835, 1395225, 1395605,
  1395996, 1396386, 1396781, 1397177, 1397561, 1397963, 1398350, 1398731, 1399135, 1399532, 1399919, 1400315, 1400695, 1401068,
  1401471, 1401860, 1402235, 1402628, 1402998, 1403403, 1403791, 1404198, 1404581, 1404981, 1405373, 1405771
], [
  1390714, 1391411, 1392116, 1392783, 1393447, 1394104, 1394758, 1395433, 1396116, 1396785, 1397475, 1398156, 1398826, 1399512,
  1400202, 1400843, 1401525, 1402188, 1402857, 1403545, 1404224, 1404906, 1405591
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check84 : checkRow 22020096 6636 3832 1390439 row84 = true := by
  decide +kernel

private def row85 : Row :=
  ⟨1421284, [
  1406143, 1406546, 1406948, 1407344, 1407740, 1408150, 1408557, 1408933, 1409322, 1409702, 1410093, 1410485, 1410874, 1411289,
  1411669, 1412059, 1412437, 1412850, 1413234, 1413631, 1414041, 1414426, 1414809, 1415186, 1415587, 1415977, 1416383, 1416772,
  1417166, 1417570, 1417977, 1418358, 1418759, 1419153, 1419553, 1419954, 1420353, 1420766, 1421159
], [
  1406249, 1406946, 1407627, 1408351, 1409004, 1409670, 1410354, 1411035, 1411720, 1412381, 1413074, 1413766, 1414443, 1415117,
  1415779, 1416474, 1417156, 1417864, 1418548, 1419219, 1419918, 1420613
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check85 : checkRow 22282240 6676 3855 1405839 row85 = true := by
  decide +kernel

private def row86 : Row :=
  ⟨1436785, [
  1421559, 1421966, 1422362, 1422773, 1423171, 1423560, 1423971, 1424365, 1424757, 1425147, 1425550, 1425967, 1426371, 1426773,
  1427135, 1427525, 1427916, 1428319, 1428718, 1429115, 1429521, 1429923, 1430341, 1430736, 1431146, 1431544, 1431936, 1432333,
  1432746, 1433142, 1433544, 1433930, 1434336, 1434718, 1435111, 1435510, 1435914, 1436296, 1436692
], [
  1421307, 1422004, 1422693, 1423388, 1424090, 1424771, 1425450, 1426172, 1426852, 1427505, 1428197, 1428878, 1429580, 1430290,
  1430987, 1431678, 1432369, 1433064, 1433757, 1434439, 1435119, 1435815, 1436483
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check86 : checkRow 22544384 6715 3877 1421284 row86 = true := by
  decide +kernel

private def row87 : Row :=
  ⟨1452313, [
  1437096, 1437473, 1437880, 1438262, 1438664, 1439088, 1439497, 1439901, 1440296, 1440699, 1441087, 1441497, 1441897, 1442302,
  1442705, 1443094, 1443523, 1443912, 1444305, 1444697, 1445099, 1445503, 1445898, 1446294, 1446688, 1447089, 1447492, 1447884,
  1448285, 1448720, 1449119, 1449531, 1449940, 1450341, 1450733, 1451135, 1451546, 1451938
], [
  1437178, 1437859, 1438542, 1439256, 1439951, 1440646, 1441338, 1442040, 1442733, 1443440, 1444126, 1444812, 1445503, 1446180,
  1446875, 1447556, 1448254, 1448988, 1449682, 1450385, 1451071, 1451780
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check87 : checkRow 22806528 6754 3900 1436785 row87 = true := by
  decide +kernel

private def row88 : Row :=
  ⟨1467772, [
  1452337, 1452748, 1453147, 1453533, 1453906, 1454317, 1454725, 1455124, 1455514, 1455903, 1456307, 1456709, 1457104, 1457514,
  1457936, 1458368, 1458748, 1459144, 1459526, 1459914, 1460318, 1460705, 1461118, 1461528, 1461911, 1462310, 1462710, 1463118,
  1463521, 1463936, 1464357, 1464763, 1465169, 1465551, 1465970, 1466381, 1466803, 1467197, 1467605
], [
  1452450, 1453163, 1453818, 1454524, 1455220, 1455891, 1456587, 1457282, 1458012, 1458715, 1459390, 1460058, 1460749, 1461451,
  1462147, 1462829, 1463531, 1464246, 1464968, 1465654, 1466362, 1467068, 1467769
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check88 : checkRow 23068672 6792 3922 1452313 row88 = true := by
  decide +kernel

private def row89 : Row :=
  ⟨1483173, [
  1467998, 1468392, 1468788, 1469223, 1469633, 1470031, 1470450, 1470827, 1471215, 1471602, 1471998, 1472399, 1472793, 1473193,
  1473587, 1473995, 1474416, 1474806, 1475243, 1475638, 1476060, 1476470, 1476876, 1477255, 1477669, 1478052, 1478457, 1478850,
  1479254, 1479668, 1480079, 1480483, 1480899, 1481294, 1481691, 1482103, 1482509, 1482883
], [
  1468461, 1469177, 1469868, 1470584, 1471240, 1471921, 1472618, 1473315, 1473998, 1474718, 1475423, 1476137, 1476851, 1477531,
  1478220, 1478902, 1479619, 1480321, 1481030, 1481717, 1482426, 1483096
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check89 : checkRow 23330816 6831 3945 1467772 row89 = true := by
  decide +kernel

private def row90 : Row :=
  ⟨1498551, [
  1483303, 1483723, 1484114, 1484523, 1484929, 1485345, 1485750, 1486141, 1486532, 1486951, 1487365, 1487777, 1488188, 1488587,
  1488990, 1489399, 1489793, 1490192, 1490587, 1490987, 1491389, 1491786, 1492195, 1492589, 1493010, 1493421, 1493820, 1494234,
  1494638, 1495040, 1495440, 1495847, 1496245, 1496669, 1497077, 1497458, 1497873, 1498245
], [
  1483817, 1484516, 1485227, 1485920, 1486620, 1487329, 1488036, 1488744, 1489446, 1490130, 1490816, 1491508, 1492207, 1492914,
  1493624, 1494339, 1495031, 1495730, 1496424, 1497142, 1497830, 1498496
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check90 : checkRow 23592960 6869 3967 1483173 row90 = true := by
  decide +kernel

private def row91 : Row :=
  ⟨1514022, [
  1498647, 1499055, 1499473, 1499873, 1500288, 1500716, 1501117, 1501526, 1501959, 1502371, 1502767, 1503180, 1503583, 1503985,
  1504375, 1504781, 1505188, 1505597, 1505993, 1506403, 1506837, 1507238, 1507662, 1508065, 1508478, 1508879, 1509273, 1509711,
  1510097, 1510521, 1510931, 1511341, 1511760, 1512156, 1512557, 1512944, 1513357, 1513763
], [
  1499211, 1499910, 1500642, 1501341, 1502087, 1502774, 1503479, 1504190, 1504862, 1505578, 1506286, 1506994, 1507732, 1508428,
  1509116, 1509837, 1510549, 1511256, 1511957, 1512659, 1513359
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check91 : checkRow 23855104 6907 3989 1498551 row91 = true := by
  decide +kernel

private def row92 : Row :=
  ⟨1529497, [
  1514172, 1514557, 1514971, 1515370, 1515802, 1516213, 1516648, 1517060, 1517453, 1517872, 1518276, 1518700, 1519098, 1519501,
  1519916, 1520320, 1520752, 1521174, 1521572, 1521978, 1522407, 1522797, 1523216, 1523638, 1524063, 1524473, 1524889, 1525307,
  1525716, 1526118, 1526522, 1526933, 1527343, 1527751, 1528176, 1528584, 1528974, 1529388
], [
  1514070, 1514740, 1515443, 1516185, 1516931, 1517612, 1518332, 1519049, 1519744, 1520467, 1521193, 1521898, 1522623, 1523314,
  1524054, 1524764, 1525489, 1526188, 1526897, 1527598, 1528326, 1529025
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check92 : checkRow 24117248 6945 4010 1514022 row92 = true := by
  decide +kernel

private def row93 : Row :=
  ⟨1544878, [
  1529818, 1530232, 1530641, 1531060, 1531476, 1531892, 1532291, 1532708, 1533105, 1533508, 1533913, 1534292, 1534723, 1535116,
  1535542, 1535964, 1536368, 1536777, 1537201, 1537604, 1538022, 1538434, 1538848, 1539266, 1539696, 1540086, 1540501, 1540910,
  1541326, 1541737, 1542142, 1542551, 1542941, 1543361, 1543769, 1544198, 1544591
], [
  1529748, 1530466, 1531192, 1531909, 1532618, 1533302, 1534002, 1534712, 1535422, 1536137, 1536851, 1537560, 1538277, 1539000,
  1539732, 1540431, 1541154, 1541845, 1542558, 1543250, 1543983, 1544685
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check93 : checkRow 24379392 6983 4032 1529497 row93 = true := by
  decide +kernel

private def row94 : Row :=
  ⟨1560304, [
  1545015, 1545406, 1545838, 1546238, 1546671, 1547099, 1547529, 1547946, 1548362, 1548768, 1549201, 1549617, 1550043, 1550442,
  1550830, 1551254, 1551676, 1552065, 1552495, 1552934, 1553343, 1553757, 1554159, 1554549, 1554986, 1555398, 1555782, 1556189,
  1556601, 1557004, 1557417, 1557853, 1558266, 1558699, 1559093, 1559507, 1559921
], [
  1545390, 1546100, 1546845, 1547588, 1548308, 1549035, 1549772, 1550475, 1551174, 1551880, 1552620, 1553343, 1554052, 1554741,
  1555473, 1556156, 1556859, 1557599, 1558318, 1559032, 1559749
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check94 : checkRow 24641536 7020 4054 1544878 row94 = true := by
  decide +kernel

private def row95 : Row :=
  ⟨1575661, [
  1560327, 1560751, 1561148, 1561547, 1561956, 1562364, 1562785, 1563197, 1563620, 1564043, 1564471, 1564890, 1565296, 1565708,
  1566120, 1566544, 1566969, 1567387, 1567788, 1568183, 1568583, 1568998, 1569425, 1569853, 1570264, 1570693, 1571123, 1571525,
  1571950, 1572378, 1572809, 1573234, 1573640, 1574054, 1574433, 1574840, 1575237
], [
  1560464, 1561162, 1561878, 1562576, 1563296, 1564034, 1564784, 1565482, 1566192, 1566931, 1567650, 1568326, 1569041, 1569785,
  1570511, 1571240, 1571960, 1572711, 1573434, 1574136, 1574819, 1575538
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check95 : checkRow 24903680 7057 4075 1560304 row95 = true := by
  decide +kernel

private def row96 : Row :=
  ⟨1590923, [
  1575667, 1576093, 1576497, 1576914, 1577336, 1577737, 1578126, 1578551, 1578949, 1579357, 1579759, 1580172, 1580572, 1580991,
  1581421, 1581848, 1582272, 1582663, 1583076, 1583497, 1583932, 1584347, 1584766, 1585187, 1585617, 1586036, 1586431, 1586837,
  1587252, 1587656, 1588083, 1588506, 1588938, 1589359, 1589773, 1590174, 1590591
], [
  1576265, 1576982, 1577687, 1578393, 1579100, 1579792, 1580497, 1581229, 1581967, 1582672, 1583384, 1584127, 1584853, 1585590,
  1586293, 1586997, 1587718, 1588451, 1589188, 1589909, 1590611
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check96 : checkRow 25165824 7094 4097 1575661 row96 = true := by
  decide +kernel

private def row97 : Row :=
  ⟨1606310, [
  1590983, 1591405, 1591820, 1592253, 1592680, 1593113, 1593551, 1593986, 1594392, 1594793, 1595209, 1595610, 1596017, 1596434,
  1596868, 1597292, 1597730, 1598151, 1598558, 1598970, 1599381, 1599818, 1600248, 1600663, 1601088, 1601498, 1601918, 1602315,
  1602740, 1603182, 1603610, 1604031, 1604437, 1604829, 1605244, 1605650, 1606102
], [
  1591332, 1592051, 1592799, 1593548, 1594259, 1594987, 1595679, 1596398, 1597143, 1597889, 1598607, 1599319, 1600067, 1600802,
  1601515, 1602222, 1602953, 1603713, 1604427, 1605126, 1605851
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check97 : checkRow 25427968 7131 4118 1590923 row97 = true := by
  decide +kernel

private def row98 : Row :=
  ⟨1621721, [
  1606498, 1606929, 1607352, 1607787, 1608232, 1608628, 1609033, 1609468, 1609891, 1610322, 1610739, 1611172, 1611574, 1612014,
  1612433, 1612844, 1613285, 1613718, 1614124, 1614563, 1614989, 1615423, 1615840, 1616257, 1616670, 1617095, 1617504, 1617939,
  1618369, 1618788, 1619182, 1619625, 1620031, 1620471, 1620907, 1621324
], [
  1606575, 1607315, 1608067, 1608774, 1609506, 1610248, 1610988, 1611702, 1612442, 1613180, 1613930, 1614651, 1615407, 1616126,
  1616851, 1617562, 1618324, 1619027, 1619763, 1620498, 1621246
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check98 : checkRow 25690112 7168 4139 1606310 row98 = true := by
  decide +kernel

private def row99 : Row :=
  ⟨1637054, [
  1621726, 1622130, 1622558, 1622992, 1623424, 1623850, 1624290, 1624704, 1625113, 1625533, 1625945, 1626372, 1626789, 1627232,
  1627642, 1628071, 1628505, 1628924, 1629316, 1629767, 1630191, 1630603, 1631012, 1631441, 1631876, 1632313, 1632738, 1633150,
  1633574, 1634000, 1634425, 1634836, 1635254, 1635677, 1636076, 1636501, 1636939
], [
  1621954, 1622675, 1623424, 1624182, 1624901, 1625611, 1626342, 1627092, 1627811, 1628549, 1629261, 1630012, 1630741, 1631473,
  1632228, 1632957, 1633677, 1634419, 1635147, 1635861, 1636589
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check99 : checkRow 25952256 7204 4160 1621721 row99 = true := by
  decide +kernel

private def row100 : Row :=
  ⟨1652422, [
  1637378, 1637804, 1638222, 1638654, 1639026, 1639449, 1639856, 1640293, 1640745, 1641154, 1641576, 1642010, 1642435, 1642841,
  1643272, 1643721, 1644150, 1644557, 1644972, 1645393, 1645830, 1646259, 1646689, 1647104, 1647535, 1647975, 1648424, 1648862,
  1649308, 1649720, 1650132, 1650525, 1650953, 1651379, 1651813, 1652253
], [
  1637345, 1638069, 1638790, 1639494, 1640227, 1640968, 1641703, 1642454, 1643169, 1643940, 1644648, 1645375, 1646117, 1646869,
  1647606, 1648387, 1649143, 1649876, 1650568, 1651303, 1652055
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check100 : checkRow 26214400 7241 4181 1637054 row100 = true := by
  decide +kernel

private def row101 : Row :=
  ⟨1667776, [
  1652663, 1653100, 1653524, 1653976, 1654425, 1654831, 1655247, 1655684, 1656113, 1656538, 1656974, 1657424, 1657842, 1658259,
  1658677, 1659112, 1659550, 1659956, 1660377, 1660807, 1661232, 1661664, 1662094, 1662526, 1662948, 1663376, 1663822, 1664236,
  1664675, 1665084, 1665505, 1665930, 1666395, 1666809, 1667213, 1667632
], [
  1652785, 1653535, 1654308, 1655025, 1655778, 1656513, 1657286, 1658017, 1658751, 1659499, 1660209, 1660949, 1661699, 1662450,
  1663177, 1663939, 1664676, 1665402, 1666149, 1666885, 1667602
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check101 : checkRow 26476544 7277 4202 1652422 row101 = true := by
  decide +kernel

private def row102 : Row :=
  ⟨1683115, [
  1668043, 1668474, 1668884, 1669309, 1669750, 1670158, 1670592, 1671034, 1671457, 1671875, 1672320, 1672740, 1673144, 1673588,
  1674018, 1674448, 1674881, 1675307, 1675746, 1676183, 1676611, 1677042, 1677466, 1677905, 1678334, 1678763, 1679205, 1679630,
  1680058, 1680471, 1680928, 1681363, 1681783, 1682211, 1682632, 1683084
], [
  1668332, 1669042, 1669807, 1670534, 1671287, 1672022, 1672761, 1673492, 1674237, 1674991, 1675740, 1676492, 1677235, 1677991,
  1678724, 1679469, 1680214, 1680973, 1681720, 1682444
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check102 : checkRow 26738688 7313 4223 1667776 row102 = true := by
  decide +kernel

private def row103 : Row :=
  ⟨1698416, [
  1683515, 1683933, 1684361, 1684799, 1685214, 1685626, 1686059, 1686499, 1686931, 1687361, 1687810, 1688245, 1688704, 1689137,
  1689547, 1689980, 1690406, 1690845, 1691281, 1691717, 1692161, 1692595, 1693001, 1693439, 1693878, 1694299, 1694702, 1695147,
  1695555, 1696003, 1696427, 1696858, 1697278, 1697706, 1698139
], [
  1683200, 1683951, 1684701, 1685417, 1686168, 1686909, 1687681, 1688444, 1689201, 1689927, 1690676, 1691430, 1692193, 1692931,
  1693685, 1694410, 1695153, 1695884, 1696646, 1697358, 1698112
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check103 : checkRow 27000832 7349 4243 1683115 row103 = true := by
  decide +kernel

private def row104 : Row :=
  ⟨1713701, [
  1698572, 1698979, 1699398, 1699841, 1700275, 1700700, 1701123, 1701555, 1701973, 1702405, 1702855, 1703282, 1703707, 1704147,
  1704565, 1704978, 1705423, 1705852, 1706310, 1706733, 1707167, 1707606, 1708035, 1708485, 1708939, 1709355, 1709769, 1710212,
  1710645, 1711067, 1711492, 1711921, 1712333, 1712786, 1713224, 1713662
], [
  1698846, 1699573, 1700342, 1701070, 1701810, 1702563, 1703303, 1704069, 1704785, 1705543, 1706308, 1707039, 1707802, 1708570,
  1709332, 1710051, 1710814, 1711548, 1712265, 1713038
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check104 : checkRow 27262976 7384 4264 1698416 row104 = true := by
  decide +kernel

private def row105 : Row :=
  ⟨1729040, [
  1714097, 1714526, 1714967, 1715398, 1715834, 1716278, 1716697, 1717159, 1717604, 1718051, 1718516, 1718929, 1719340, 1719784,
  1720218, 1720663, 1721075, 1721505, 1721952, 1722360, 1722797, 1723217, 1723649, 1724094, 1724524, 1724946, 1725386, 1725855,
  1726319, 1726752, 1727190, 1727601, 1728041, 1728456, 1728910
], [
  1713796, 1714550, 1715303, 1716062, 1716809, 1717596, 1718391, 1719108, 1719856, 1720616, 1721349, 1722102, 1722838, 1723573,
  1724343, 1725070, 1725868, 1726649, 1727371, 1728134, 1728892
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check105 : checkRow 27525120 7420 4284 1713701 row105 = true := by
  decide +kernel

private def row106 : Row :=
  ⟨1744365, [
  1729319, 1729746, 1730201, 1730629, 1731054, 1731476, 1731912, 1732325, 1732762, 1733178, 1733616, 1734071, 1734517, 1734944,
  1735386, 1735833, 1736281, 1736730, 1737162, 1737609, 1738023, 1738471, 1738898, 1739340, 1739792, 1740232, 1740659, 1741081,
  1741505, 1741952, 1742409, 1742862, 1743302, 1743749, 1744160
], [
  1729619, 1730381, 1731123, 1731865, 1732585, 1733337, 1734105, 1734866, 1735633, 1736401, 1737169, 1737922, 1738679, 1739437,
  1740207, 1740942, 1741695, 1742467, 1743240, 1744003
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check106 : checkRow 27787264 7455 4305 1729040 row106 = true := by
  decide +kernel

private def row107 : Row :=
  ⟨1759651, [
  1744590, 1745013, 1745440, 1745884, 1746335, 1746770, 1747223, 1747642, 1748072, 1748502, 1748931, 1749373, 1749815, 1750279,
  1750706, 1751129, 1751574, 1751997, 1752419, 1752839, 1753278, 1753747, 1754177, 1754620, 1755072, 1755514, 1755963, 1756395,
  1756827, 1757281, 1757740, 1758155, 1758618, 1759058, 1759503
], [
  1744722, 1745468, 1746240, 1746995, 1747751, 1748496, 1749248, 1750034, 1750782, 1751537, 1752281, 1753005, 1753795, 1754553,
  1755328, 1756101, 1756847, 1757638, 1758377, 1759171
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check107 : checkRow 28049408 7490 4325 1744365 row107 = true := by
  decide +kernel

private def row108 : Row :=
  ⟨1774897, [
  1759946, 1760393, 1760826, 1761277, 1761687, 1762109, 1762541, 1762978, 1763424, 1763844, 1764282, 1764731, 1765169, 1765598,
  1766021, 1766477, 1766912, 1767378, 1767813, 1768250, 1768684, 1769110, 1769536, 1769979, 1770456, 1770919, 1771356, 1771800,
  1772239, 1772664, 1773102, 1773543, 1773990, 1774419, 1774860
], [
  1759934, 1760699, 1761450, 1762194, 1762936, 1763701, 1764456, 1765213, 1765941, 1766723, 1767507, 1768263, 1769011, 1769761,
  1770563, 1771336, 1772098, 1772852, 1773610, 1774377
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check108 : checkRow 28311552 7525 4345 1759651 row108 = true := by
  decide +kernel

private def row109 : Row :=
  ⟨1790108, [
  1775290, 1775752, 1776209, 1776611, 1777065, 1777502, 1777950, 1778407, 1778837, 1779289, 1779731, 1780167, 1780602, 1781053,
  1781496, 1781926, 1782345, 1782782, 1783217, 1783656, 1784113, 1784561, 1785017, 1785451, 1785868, 1786298, 1786745, 1787182,
  1787624, 1788080, 1788494, 1788914, 1789360, 1789822
], [
  1775128, 1775907, 1776644, 1777413, 1778197, 1778959, 1779733, 1780494, 1781264, 1782009, 1782758, 1783519, 1784285, 1785063,
  1785814, 1786561, 1787316, 1788103, 1788825, 1789598
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check109 : checkRow 28573696 7560 4365 1774897 row109 = true := by
  decide +kernel

private def row110 : Row :=
  ⟨1805352, [
  1790251, 1790696, 1791129, 1791596, 1792028, 1792485, 1792925, 1793353, 1793799, 1794251, 1794679, 1795151, 1795596, 1796032,
  1796440, 1796902, 1797338, 1797762, 1798200, 1798653, 1799108, 1799544, 1799999, 1800433, 1800877, 1801330, 1801766, 1802213,
  1802660, 1803077, 1803520, 1803964, 1804408, 1804847, 1805298
], [
  1790363, 1791122, 1791907, 1792670, 1793435, 1794209, 1794986, 1795763, 1796493, 1797278, 1798022, 1798798, 1799568, 1800332,
  1801102, 1801878, 1802643, 1803394, 1804149, 1804926
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check110 : checkRow 28835840 7594 4385 1790108 row110 = true := by
  decide +kernel

private def row111 : Row :=
  ⟨1820645, [
  1805737, 1806189, 1806630, 1807077, 1807512, 1807950, 1808399, 1808829, 1809267, 1809706, 1810146, 1810596, 1811057, 1811486,
  1811942, 1812390, 1812815, 1813234, 1813670, 1814096, 1814571, 1815019, 1815466, 1815908, 1816379, 1816838, 1817292, 1817748,
  1818183, 1818633, 1819093, 1819518, 1819976, 1820451
], [
  1805691, 1806479, 1807235, 1807995, 1808759, 1809505, 1810277, 1811062, 1811830, 1812586, 1813330, 1814076, 1814870, 1815657,
  1816442, 1817233, 1818005, 1818781, 1819552, 1820363
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check111 : checkRow 29097984 7629 4405 1805352 row111 = true := by
  decide +kernel

private def row112 : Row :=
  ⟨1835828, [
  1820905, 1821340, 1821812, 1822227, 1822667, 1823112, 1823558, 1823988, 1824419, 1824842, 1825297, 1825735, 1826175, 1826623,
  1827059, 1827507, 1827970, 1828420, 1828859, 1829289, 1829754, 1830198, 1830654, 1831117, 1831555, 1832001, 1832427, 1832865,
  1833323, 1833760, 1834229, 1834678, 1835106, 1835559
], [
  1821136, 1821929, 1822667, 1823442, 1824193, 1824942, 1825709, 1826458, 1827233, 1828022, 1828802, 1829547, 1830354, 1831134,
  1831904, 1832651, 1833432, 1834213, 1834988, 1835772
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check112 : checkRow 29360128 7663 4425 1820645 row112 = true := by
  decide +kernel

private def row113 : Row :=
  ⟨1851080, [
  1836026, 1836450, 1836908, 1837342, 1837808, 1838255, 1838719, 1839158, 1839598, 1840067, 1840525, 1840956, 1841441, 1841905,
  1842353, 1842796, 1843224, 1843654, 1844087, 1844517, 1844971, 1845407, 1845857, 1846308, 1846744, 1847178, 1847630, 1848088,
  1848529, 1848989, 1849456, 1849923, 1850389, 1850839
], [
  1836530, 1837307, 1838092, 1838883, 1839647, 1840444, 1841230, 1842039, 1842812, 1843545, 1844310, 1845075, 1845839, 1846610,
  1847376, 1848152, 1848941, 1849744, 1850541
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check113 : checkRow 29622272 7697 4445 1835828 row113 = true := by
  decide +kernel

private def row114 : Row :=
  ⟨1866444, [
  1851310, 1851755, 1852201, 1852633, 1853093, 1853541, 1853997, 1854469, 1854938, 1855387, 1855816, 1856284, 1856727, 1857198,
  1857647, 1858092, 1858564, 1859028, 1859474, 1859929, 1860380, 1860819, 1861271, 1861727, 1862175, 1862647, 1863120, 1863557,
  1864001, 1864443, 1864895, 1865344, 1865806, 1866273
], [
  1851349, 1852123, 1852887, 1853667, 1854476, 1855272, 1856048, 1856819, 1857626, 1858409, 1859210, 1859993, 1860768, 1861559,
  1862331, 1863152, 1863920, 1864666, 1865467, 1866272
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check114 : checkRow 29884416 7731 4464 1851080 row114 = true := by
  decide +kernel

private def row115 : Row :=
  ⟨1881720, [
  1866729, 1867172, 1867601, 1868057, 1868510, 1868967, 1869422, 1869873, 1870330, 1870785, 1871244, 1871697, 1872152, 1872584,
  1873042, 1873485, 1873937, 1874411, 1874844, 1875316, 1875766, 1876222, 1876678, 1877140, 1877613, 1878056, 1878511, 1878962,
  1879410, 1879834, 1880308, 1880759, 1881230, 1881696
], [
  1867053, 1867808, 1868595, 1869381, 1870178, 1870969, 1871753, 1872520, 1873301, 1874079, 1874866, 1875673, 1876455, 1877258,
  1878043, 1878836, 1879609, 1880399, 1881182
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check115 : checkRow 30146560 7765 4484 1866444 row115 = true := by
  decide +kernel

private def row116 : Row :=
  ⟨1896956, [
  1882143, 1882581, 1883003, 1883440, 1883876, 1884306, 1884777, 1885229, 1885685, 1886125, 1886590, 1887026, 1887481, 1887939,
  1888399, 1888842, 1889338, 1889790, 1890222, 1890687, 1891136, 1891598, 1892060, 1892533, 1892983, 1893438, 1893902, 1894361,
  1894799, 1895279, 1895740, 1896214, 1896680
], [
  1881982, 1882729, 1883490, 1884240, 1885024, 1885817, 1886599, 1887369, 1888172, 1888960, 1889771, 1890532, 1891342, 1892126,
  1892939, 1893726, 1894505, 1895309, 1896125, 1896940
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check116 : checkRow 30408704 7799 4503 1881720 row116 = true := by
  decide +kernel

private def row117 : Row :=
  ⟨1912154, [
  1897141, 1897585, 1898042, 1898484, 1898946, 1899404, 1899850, 1900307, 1900759, 1901218, 1901657, 1902107, 1902557, 1903004,
  1903472, 1903902, 1904374, 1904826, 1905290, 1905727, 1906217, 1906660, 1907113, 1907577, 1908050, 1908499, 1908962, 1909427,
  1909880, 1910338, 1910819, 1911267, 1911697
], [
  1897703, 1898487, 1899273, 1900059, 1900862, 1901628, 1902412, 1903196, 1903960, 1904759, 1905555, 1906360, 1907135, 1907953,
  1908733, 1909547, 1910331, 1911128, 1911913
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check117 : checkRow 30670848 7832 4523 1896956 row117 = true := by
  decide +kernel

private def row118 : Row :=
  ⟨1927204, [
  1912157, 1912606, 1913072, 1913512, 1913965, 1914408, 1914865, 1915299, 1915740, 1916211, 1916670, 1917136, 1917598, 1918046,
  1918504, 1918921, 1919361, 1919818, 1920278, 1920735, 1921162, 1921625, 1922052, 1922533, 1922994, 1923466, 1923927, 1924390,
  1924844, 1925298, 1925742, 1926194, 1926641, 1927091
], [
  1912696, 1913474, 1914261, 1915023, 1915801, 1916606, 1917394, 1918182, 1918931, 1919723, 1920507, 1921271, 1922042, 1922850,
  1923657, 1924477, 1925255, 1926025, 1926809
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check118 : checkRow 30932992 7865 4542 1912154 row118 = true := by
  decide +kernel

private def row119 : Row :=
  ⟨1942384, [
  1927538, 1928016, 1928462, 1928918, 1929386, 1929858, 1930310, 1930749, 1931198, 1931649, 1932134, 1932616, 1933074, 1933532,
  1934005, 1934454, 1934892, 1935375, 1935843, 1936295, 1936754, 1937196, 1937658, 1938116, 1938576, 1939033, 1939489, 1939950,
  1940406, 1940858, 1941311, 1941773, 1942226
], [
  1927592, 1928386, 1929181, 1929988, 1930757, 1931541, 1932366, 1933169, 1933978, 1934757, 1935568, 1936366, 1937136, 1937933,
  1938738, 1939519, 1940318, 1941109, 1941894
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check119 : checkRow 31195136 7899 4561 1927204 row119 = true := by
  decide +kernel

private def row120 : Row :=
  ⟨1957543, [
  1942672, 1943132, 1943584, 1944033, 1944481, 1944943, 1945390, 1945846, 1946301, 1946749, 1947204, 1947659, 1948123, 1948626,
  1949093, 1949551, 1950017, 1950487, 1950921, 1951386, 1951862, 1952319, 1952784, 1953231, 1953688, 1954159, 1954606, 1955106,
  1955563, 1956013, 1956486, 1956934, 1957380
], [
  1942673, 1943460, 1944230, 1945021, 1945818, 1946608, 1947385, 1948191, 1949027, 1949842, 1950628, 1951407, 1952223, 1953012,
  1953812, 1954599, 1955418, 1956236, 1957022
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check120 : checkRow 31457280 7932 4580 1942384 row120 = true := by
  decide +kernel

private def row121 : Row :=
  ⟨1972741, [
  1957830, 1958300, 1958753, 1959230, 1959665, 1960123, 1960595, 1961059, 1961520, 1961965, 1962433, 1962915, 1963379, 1963841,
  1964304, 1964775, 1965248, 1965724, 1966188, 1966648, 1967124, 1967557, 1968017, 1968482, 1968943, 1969428, 1969854, 1970330,
  1970780, 1971257, 1971715, 1972181, 1972655
], [
  1957787, 1958597, 1959386, 1960176, 1960988, 1961785, 1962589, 1963403, 1964200, 1965017, 1965830, 1966635, 1967430, 1968205,
  1969020, 1969809, 1970612, 1971417, 1972224
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check121 : checkRow 31719424 7965 4599 1957543 row121 = true := by
  decide +kernel

private def row122 : Row :=
  ⟨1987890, [
  1973100, 1973576, 1974047, 1974513, 1974951, 1975403, 1975861, 1976325, 1976787, 1977254, 1977714, 1978184, 1978650, 1979097,
  1979568, 1980063, 1980545, 1980992, 1981456, 1981912, 1982403, 1982880, 1983329, 1983784, 1984238, 1984700, 1985148, 1985618,
  1986062, 1986530, 1986963, 1987437
], [
  1973026, 1973836, 1974638, 1975413, 1976209, 1977008, 1977804, 1978623, 1979414, 1980269, 1981057, 1981858, 1982679, 1983473,
  1984273, 1985057, 1985858, 1986657, 1987435
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check122 : checkRow 31981568 7998 4618 1972741 row122 = true := by
  decide +kernel

private def row123 : Row :=
  ⟨2003091, [
  1987935, 1988385, 1988855, 1989310, 1989785, 1990242, 1990714, 1991208, 1991669, 1992130, 1992589, 1993047, 1993522, 1993986,
  1994456, 1994931, 1995392, 1995834, 1996314, 1996809, 1997258, 1997710, 1998188, 1998667, 1999099, 1999561, 2000047, 2000508,
  2000982, 2001475, 2001936, 2002400, 2002862
], [
  1988269, 1989058, 1989884, 1990684, 1991508, 1992316, 1993106, 1993916, 1994730, 1995539, 1996340, 1997159, 1997960, 1998765,
  1999551, 2000382, 2001191, 2002014, 2002817
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check123 : checkRow 32243712 8030 4637 1987890 row123 = true := by
  decide +kernel

private def row124 : Row :=
  ⟨2018258, [
  2003327, 2003787, 2004261, 2004728, 2005203, 2005654, 2006116, 2006593, 2007070, 2007535, 2008021, 2008490, 2008943, 2009427,
  2009882, 2010361, 2010821, 2011279, 2011728, 2012188, 2012691, 2013142, 2013608, 2014083, 2014560, 2015017, 2015484, 2015959,
  2016428, 2016891, 2017366, 2017810
], [
  2003631, 2004419, 2005254, 2006048, 2006859, 2007687, 2008507, 2009311, 2010124, 2010924, 2011708, 2012544, 2013331, 2014146,
  2014965, 2015785, 2016589, 2017406, 2018203
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check124 : checkRow 32505856 8063 4656 2003091 row124 = true := by
  decide +kernel

private def row125 : Row :=
  ⟨2033399, [
  2018288, 2018738, 2019210, 2019688, 2020155, 2020619, 2021089, 2021534, 2021991, 2022470, 2022927, 2023402, 2023859, 2024326,
  2024795, 2025281, 2025755, 2026217, 2026668, 2027139, 2027636, 2028107, 2028582, 2029070, 2029543, 2030018, 2030479, 2030957,
  2031425, 2031883, 2032355, 2032817, 2033290
], [
  2018997, 2019826, 2020625, 2021412, 2022224, 2023018, 2023830, 2024638, 2025468, 2026282, 2027079, 2027913, 2028743, 2029578,
  2030386, 2031207, 2032012, 2032813
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check125 : checkRow 32768000 8095 4675 2018258 row125 = true := by
  decide +kernel

private def row126 : Row :=
  ⟨2048560, [
  2033728, 2034195, 2034658, 2035126, 2035596, 2036073, 2036534, 2037000, 2037460, 2037946, 2038420, 2038888, 2039362, 2039831,
  2040305, 2040781, 2041259, 2041729, 2042201, 2042675, 2043137, 2043594, 2044079, 2044540, 2045011, 2045473, 2045965, 2046454,
  2046932, 2047380, 2047855, 2048341
], [
  2033615, 2034408, 2035223, 2036033, 2036846, 2037654, 2038477, 2039303, 2040094, 2040924, 2041753, 2042573, 2043369, 2044188,
  2045000, 2045816, 2046663, 2047463, 2048292
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check126 : checkRow 33030144 8128 4693 2033399 row126 = true := by
  decide +kernel

private def row127 : Row :=
  ⟨2063689, [
  2048797, 2049298, 2049760, 2050229, 2050713, 2051178, 2051668, 2052131, 2052595, 2053075, 2053556, 2054046, 2054520, 2054982,
  2055468, 2055925, 2056403, 2056877, 2057353, 2057817, 2058282, 2058765, 2059257, 2059705, 2060192, 2060657, 2061108, 2061586,
  2062026, 2062499, 2062974, 2063449
], [
  2049113, 2049935, 2050766, 2051579, 2052389, 2053210, 2054062, 2054870, 2055697, 2056512, 2057326, 2058145, 2058977, 2059787,
  2060591, 2061400, 2062198, 2063020
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check127 : checkRow 33292288 8160 4712 2048560 row127 = true := by
  decide +kernel

private def row128 : Row :=
  ⟨2078843, [
  2063947, 2064419, 2064897, 2065348, 2065814, 2066293, 2066767, 2067233, 2067705, 2068161, 2068631, 2069123, 2069584, 2070077,
  2070542, 2071005, 2071480, 2071959, 2072433, 2072923, 2073382, 2073863, 2074327, 2074802, 2075284, 2075782, 2076260, 2076736,
  2077209, 2077664, 2078128, 2078614
], [
  2063851, 2064681, 2065475, 2066298, 2067104, 2067921, 2068722, 2069549, 2070389, 2071195, 2072021, 2072857, 2073669, 2074479,
  2075314, 2076155, 2076987, 2077786, 2078612
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check128 : checkRow 33554432 8192 4730 2063689 row128 = true := by
  decide +kernel

private def row129 : Row :=
  ⟨2093862, [
  2079125, 2079595, 2080059, 2080540, 2081011, 2081502, 2081981, 2082443, 2082933, 2083412, 2083873, 2084344, 2084823, 2085297,
  2085757, 2086208, 2086672, 2087138, 2087607, 2088097, 2088544, 2089030, 2089520, 2089991, 2090451, 2090921, 2091394, 2091888,
  2092348, 2092799, 2093278, 2093746
], [
  2079471, 2080292, 2081096, 2081939, 2082766, 2083586, 2084399, 2085221, 2086025, 2086815, 2087626, 2088446, 2089286, 2090114,
  2090909, 2091738, 2092544, 2093357
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check129 : checkRow 33816576 8224 4749 2078843 row129 = true := by
  decide +kernel

private def row130 : Row :=
  ⟨2108859, [
  2094226, 2094708, 2095176, 2095660, 2096130, 2096603, 2097065, 2097548, 2098022, 2098488, 2098952, 2099409, 2099878, 2100338,
  2100822, 2101304, 2101783, 2102262, 2102726, 2103205, 2103654, 2104140, 2104628, 2105099, 2105580, 2106054, 2106541, 2107003,
  2107472, 2107938, 2108412
], [
  2094179, 2094985, 2095834, 2096647, 2097469, 2098279, 2099071, 2099890, 2100713, 2101546, 2102359, 2103184, 2103971, 2104819,
  2105654, 2106481, 2107293, 2108105
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check130 : checkRow 34078720 8256 4767 2093862 row130 = true := by
  decide +kernel

private def row131 : Row :=
  ⟨2123972, [
  2108885, 2109337, 2109814, 2110282, 2110745, 2111226, 2111719, 2112178, 2112673, 2113164, 2113620, 2114111, 2114567, 2115035,
  2115541, 2116018, 2116509, 2116982, 2117464, 2117943, 2118427, 2118913, 2119401, 2119897, 2120367, 2120833, 2121310, 2121794,
  2122272, 2122756, 2123232, 2123716
], [
  2108928, 2109704, 2110529, 2111350, 2112178, 2113034, 2113848, 2114664, 2115507, 2116343, 2117177, 2118004, 2118842, 2119693,
  2120518, 2121341, 2122162, 2123002, 2123832
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check131 : checkRow 34340864 8287 4785 2108859 row131 = true := by
  decide +kernel

private def row132 : Row :=
  ⟨2138970, [
  2124206, 2124663, 2125153, 2125615, 2126113, 2126573, 2127031, 2127472, 2127953, 2128435, 2128918, 2129394, 2129870, 2130360,
  2130845, 2131324, 2131788, 2132262, 2132715, 2133183, 2133693, 2134170, 2134659, 2135149, 2135644, 2136115, 2136589, 2137044,
  2137526, 2137987, 2138493
], [
  2124653, 2125479, 2126327, 2127112, 2127916, 2128744, 2129566, 2130404, 2131251, 2132050, 2132860, 2133709, 2134537, 2135397,
  2136224, 2137031, 2137845, 2138693
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check132 : checkRow 34603008 8319 4804 2123972 row132 = true := by
  decide +kernel

private def row133 : Row :=
  ⟨2154052, [
  2138989, 2139489, 2139984, 2140462, 2140952, 2141419, 2141907, 2142411, 2142896, 2143368, 2143833, 2144338, 2144811, 2145298,
  2145783, 2146241, 2146721, 2147187, 2147666, 2148159, 2148644, 2149109, 2149598, 2150058, 2150532, 2151018, 2151491, 2151981,
  2152451, 2152956, 2153441, 2153916
], [
  2139574, 2140404, 2141244, 2142073, 2142934, 2143752, 2144605, 2145432, 2146250, 2147084, 2147910, 2148741, 2149567, 2150383,
  2151219, 2152046, 2152906, 2153719
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check133 : checkRow 34865152 8350 4822 2138970 row133 = true := by
  decide +kernel

private def row134 : Row :=
  ⟨2169168, [
  2154379, 2154862, 2155356, 2155851, 2156348, 2156816, 2157289, 2157758, 2158249, 2158737, 2159221, 2159708, 2160206, 2160689,
  2161186, 2161667, 2162159, 2162617, 2163096, 2163575, 2164053, 2164545, 2165040, 2165523, 2166024, 2166500, 2166984, 2167440,
  2167918, 2168400, 2168903
], [
  2154537, 2155393, 2156244, 2157057, 2157890, 2158733, 2159579, 2160423, 2161280, 2162123, 2162919, 2163758, 2164617, 2165455,
  2166302, 2167124, 2167943, 2168798
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check134 : checkRow 35127296 8382 4840 2154052 row134 = true := by
  decide +kernel

private def row135 : Row :=
  ⟨2184255, [
  2169408, 2169900, 2170385, 2170898, 2171366, 2171844, 2172316, 2172826, 2173301, 2173770, 2174235, 2174723, 2175210, 2175696,
  2176177, 2176655, 2177144, 2177640, 2178138, 2178614, 2179111, 2179595, 2180060, 2180543, 2181021, 2181500, 2181991, 2182477,
  2182952, 2183454, 2183953
], [
  2169654, 2170514, 2171353, 2172171, 2173038, 2173857, 2174676, 2175512, 2176352, 2177189, 2178062, 2178906, 2179730, 2180560,
  2181387, 2182233, 2183059, 2183935
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check135 : checkRow 35389440 8413 4858 2169168 row135 = true := by
  decide +kernel

private def row136 : Row :=
  ⟨2199279, [
  2184437, 2184933, 2185422, 2185898, 2186379, 2186867, 2187329, 2187808, 2188293, 2188790, 2189282, 2189792, 2190272, 2190760,
  2191241, 2191732, 2192234, 2192722, 2193212, 2193664, 2194152, 2194637, 2195146, 2195628, 2196121, 2196592, 2197072, 2197550,
  2198025, 2198511, 2198986
], [
  2184781, 2185624, 2186450, 2187288, 2188097, 2188952, 2189831, 2190661, 2191508, 2192377, 2193217, 2194031, 2194881, 2195727,
  2196564, 2197392, 2198220, 2199050
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check136 : checkRow 35651584 8444 4876 2184255 row136 = true := by
  decide +kernel

private def row137 : Row :=
  ⟨2214355, [
  2199469, 2199960, 2200452, 2200947, 2201411, 2201904, 2202394, 2202883, 2203356, 2203866, 2204352, 2204858, 2205360, 2205869,
  2206352, 2206839, 2207300, 2207785, 2208261, 2208753, 2209239, 2209745, 2210231, 2210743, 2211219, 2211713, 2212189, 2212675,
  2213175, 2213646, 2214130
], [
  2199892, 2200745, 2201586, 2202422, 2203253, 2204130, 2204991, 2205864, 2206697, 2207516, 2208351, 2209210, 2210077, 2210923,
  2211760, 2212598, 2213447, 2214279
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check137 : checkRow 35913728 8475 4894 2199279 row137 = true := by
  decide +kernel

private def row138 : Row :=
  ⟨2229453, [
  2214618, 2215076, 2215571, 2216051, 2216532, 2217028, 2217535, 2218018, 2218517, 2219022, 2219520, 2220010, 2220502, 2221023,
  2221517, 2222005, 2222458, 2222961, 2223487, 2223979, 2224462, 2224958, 2225445, 2225951, 2226427, 2226898, 2227376, 2227874,
  2228352, 2228839, 2229325
], [
  2215093, 2215947, 2216798, 2217660, 2218502, 2219374, 2220215, 2221104, 2221962, 2222769, 2223672, 2224503, 2225363, 2226211,
  2227039, 2227890, 2228720
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check138 : checkRow 36175872 8506 4912 2214355 row138 = true := by
  decide +kernel

private def row139 : Row :=
  ⟨2244481, [
  2229814, 2230302, 2230803, 2231311, 2231806, 2232304, 2232801, 2233265, 2233765, 2234257, 2234735, 2235236, 2235719, 2236218,
  2236691, 2237167, 2237681, 2238189, 2238685, 2239150, 2239669, 2240159, 2240639, 2241112, 2241602, 2242109, 2242594, 2243076,
  2243549, 2244040
], [
  2229578, 2230421, 2231284, 2232140, 2232989, 2233838, 2234678, 2235525, 2236381, 2237202, 2238098, 2238952, 2239795, 2240641,
  2241467, 2242346, 2243177, 2244003
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check139 : checkRow 36438016 8537 4929 2229453 row139 = true := by
  decide +kernel

private def row140 : Row :=
  ⟨2259433, [
  2244526, 2245011, 2245485, 2245967, 2246475, 2246942, 2247455, 2247970, 2248477, 2248965, 2249472, 2249945, 2250442, 2250944,
  2251459, 2251932, 2252375, 2252873, 2253367, 2253868, 2254360, 2254853, 2255327, 2255796, 2256260, 2256723, 2257236, 2257732,
  2258232, 2258726, 2259215
], [
  2244843, 2245697, 2246522, 2247382, 2248273, 2249134, 2249975, 2250827, 2251715, 2252495, 2253364, 2254224, 2255073, 2255893,
  2256686, 2257553, 2258420, 2259272
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check140 : checkRow 36700160 8567 4947 2244481 row140 = true := by
  decide +kernel

private def row141 : Row :=
  ⟨2274583, [
  2259710, 2260221, 2260720, 2261234, 2261715, 2262214, 2262721, 2263201, 2263715, 2264198, 2264695, 2265200, 2265681, 2266176,
  2266658, 2267180, 2267691, 2268188, 2268715, 2269222, 2269735, 2270225, 2270712, 2271189, 2271683, 2272171, 2272669, 2273162,
  2273673, 2274174
], [
  2260144, 2261013, 2261878, 2262734, 2263596, 2264454, 2265311, 2266159, 2267023, 2267907, 2268797, 2269684, 2270538, 2271370,
  2272227, 2273079, 2273950
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check141 : checkRow 36962304 8598 4965 2259433 row141 = true := by
  decide +kernel

private def row142 : Row :=
  ⟨2289574, [
  2274655, 2275124, 2275619, 2276117, 2276573, 2277077, 2277573, 2278078, 2278553, 2279044, 2279548, 2280044, 2280530, 2281037,
  2281513, 2282023, 2282537, 2283020, 2283513, 2284024, 2284532, 2285039, 2285539, 2285993, 2286515, 2286978, 2287455, 2287966,
  2288460, 2288967, 2289471
], [
  2274782, 2275629, 2276463, 2277318, 2278171, 2279016, 2279881, 2280738, 2281590, 2282471, 2283325, 2284207, 2285082, 2285902,
  2286763, 2287592, 2288462, 2289341
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check142 : checkRow 37224448 8628 4982 2274583 row142 = true := by
  decide +kernel

private def row143 : Row :=
  ⟨2304655, [
  2289984, 2290475, 2290986, 2291522, 2291985, 2292501, 2293006, 2293493, 2293985, 2294473, 2294955, 2295431, 2295948, 2296447,
  2296946, 2297452, 2297938, 2298442, 2298952, 2299422, 2299948, 2300466, 2300932, 2301443, 2301924, 2302430, 2302931, 2303438,
  2303931, 2304423
], [
  2290202, 2291088, 2291951, 2292837, 2293686, 2294538, 2295364, 2296241, 2297119, 2297971, 2298850, 2299698, 2300587, 2301431,
  2302276, 2303147, 2304014
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check143 : checkRow 37486592 8659 5000 2289574 row143 = true := by
  decide +kernel

private def row144 : Row :=
  ⟨2319602, [
  2304935, 2305398, 2305910, 2306400, 2306897, 2307400, 2307878, 2308374, 2308864, 2309383, 2309909, 2310381, 2310875, 2311366,
  2311859, 2312346, 2312836, 2313338, 2313858, 2314342, 2314847, 2315357, 2315837, 2316311, 2316837, 2317336, 2317824, 2318316,
  2318822, 2319320
], [
  2304890, 2305726, 2306591, 2307455, 2308298, 2309136, 2310061, 2310895, 2311747, 2312595, 2313462, 2314326, 2315195, 2316037,
  2316913, 2317779, 2318619, 2319492
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check144 : checkRow 37748736 8689 5017 2304655 row144 = true := by
  decide +kernel

private def row145 : Row :=
  ⟨2334718, [
  2319832, 2320344, 2320803, 2321315, 2321821, 2322336, 2322842, 2323357, 2323881, 2324351, 2324860, 2325346, 2325872, 2326367,
  2326864, 2327372, 2327865, 2328360, 2328889, 2329393, 2329920, 2330412, 2330898, 2331412, 2331897, 2332404, 2332906, 2333404,
  2333932, 2334432
], [
  2320381, 2321215, 2322100, 2322987, 2323895, 2324723, 2325592, 2326471, 2327337, 2328207, 2329092, 2329988, 2330843, 2331708,
  2332581, 2333440, 2334335
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check145 : checkRow 38010880 8719 5035 2319602 row145 = true := by
  decide +kernel

private def row146 : Row :=
  ⟨2349759, [
  2334943, 2335443, 2335962, 2336477, 2336990, 2337479, 2337998, 2338487, 2338984, 2339475, 2339964, 2340470, 2340991, 2341472,
  2341971, 2342444, 2342956, 2343482, 2343990, 2344502, 2345000, 2345491, 2346007, 2346502, 2346988, 2347492, 2348002, 2348527,
  2349047, 2349543
], [
  2335201, 2336105, 2336988, 2337850, 2338710, 2339565, 2340430, 2341313, 2342162, 2343029, 2343915, 2344796, 2345649, 2346524,
  2347377, 2348285, 2349159
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check146 : checkRow 38273024 8749 5052 2334718 row146 = true := by
  decide +kernel

private def row147 : Row :=
  ⟨2364789, [
  2350013, 2350515, 2351007, 2351501, 2352000, 2352485, 2353005, 2353514, 2354004, 2354507, 2355001, 2355495, 2355998, 2356504,
  2357009, 2357509, 2357998, 2358515, 2359022, 2359542, 2360080, 2360579, 2361066, 2361602, 2362103, 2362600, 2363099, 2363627,
  2364123, 2364637
], [
  2350005, 2350861, 2351727, 2352572, 2353474, 2354320, 2355187, 2356048, 2356919, 2357778, 2358675, 2359553, 2360459, 2361339,
  2362217, 2363081, 2363947
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check147 : checkRow 38535168 8779 5069 2349759 row147 = true := by
  decide +kernel

private def row148 : Row :=
  ⟨2379786, [
  2365153, 2365658, 2366135, 2366649, 2367151, 2367664, 2368195, 2368716, 2369217, 2369716, 2370242, 2370735, 2371221, 2371730,
  2372257, 2372792, 2373289, 2373792, 2374284, 2374773, 2375267, 2375775, 2376278, 2376756, 2377278, 2377780, 2378272, 2378798,
  2379306
], [
  2364865, 2365718, 2366598, 2367471, 2368371, 2369254, 2370145, 2371000, 2371881, 2372794, 2373661, 2374520, 2375371, 2376251,
  2377113, 2377986, 2378862, 2379728
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check148 : checkRow 38797312 8809 5086 2364789 row148 = true := by
  decide +kernel

private def row149 : Row :=
  ⟨2394890, [
  2379788, 2380290, 2380794, 2381312, 2381845, 2382337, 2382829, 2383343, 2383844, 2384364, 2384879, 2385392, 2385905, 2386389,
  2386896, 2387400, 2387893, 2388404, 2388912, 2389435, 2389942, 2390456, 2390968, 2391452, 2391956, 2392485, 2393025, 2393544,
  2394066, 2394585
], [
  2380598, 2381475, 2382365, 2383243, 2384108, 2385002, 2385900, 2386751, 2387630, 2388493, 2389395, 2390281, 2391140, 2392018,
  2392936, 2393843, 2394743
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check149 : checkRow 39059456 8838 5104 2379786 row149 = true := by
  decide +kernel

private def row150 : Row :=
  ⟨2409895, [
  2395099, 2395618, 2396106, 2396632, 2397121, 2397620, 2398136, 2398636, 2399140, 2399654, 2400182, 2400699, 2401199, 2401688,
  2402207, 2402724, 2403203, 2403715, 2404230, 2404739, 2405253, 2405781, 2406321, 2406804, 2407298, 2407826, 2408338, 2408837,
  2409322, 2409842
], [
  2395643, 2396517, 2397385, 2398241, 2399124, 2400024, 2400906, 2401774, 2402672, 2403533, 2404429, 2405301, 2406234, 2407080,
  2407971, 2408846, 2409715
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check150 : checkRow 39321600 8868 5121 2394890 row150 = true := by
  decide +kernel

private def row151 : Row :=
  ⟨2424907, [
  2410350, 2410860, 2411391, 2411931, 2412448, 2412958, 2413462, 2413986, 2414475, 2415004, 2415520, 2416020, 2416529, 2417039,
  2417530, 2418026, 2418530, 2419030, 2419540, 2420067, 2420566, 2421095, 2421609, 2422121, 2422623, 2423131, 2423602, 2424125,
  2424638
], [
  2410607, 2411501, 2412421, 2413293, 2414183, 2415081, 2415967, 2416858, 2417695, 2418570, 2419449, 2420336, 2421233, 2422121,
  2422998, 2423855, 2424740
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check151 : checkRow 39583744 8898 5138 2409895 row151 = true := by
  decide +kernel

private def row152 : Row :=
  ⟨2439815, [
  2425155, 2425667, 2426175, 2426669, 2427174, 2427675, 2428203, 2428720, 2429224, 2429731, 2430215, 2430708, 2431210, 2431722,
  2432258, 2432745, 2433250, 2433773, 2434294, 2434794, 2435292, 2435793, 2436295, 2436814, 2437311, 2437825, 2438348, 2438848,
  2439394
], [
  2425629, 2426522, 2427376, 2428260, 2429149, 2430035, 2430874, 2431749, 2432640, 2433519, 2434428, 2435285, 2436164, 2437037,
  2437919, 2438806, 2439719
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check152 : checkRow 39845888 8927 5155 2424907 row152 = true := by
  decide +kernel

private def row153 : Row :=
  ⟨2454858, [
  2439901, 2440424, 2440941, 2441449, 2441969, 2442470, 2442977, 2443515, 2444000, 2444514, 2445022, 2445524, 2446026, 2446546,
  2447042, 2447567, 2448068, 2448568, 2449115, 2449635, 2450175, 2450687, 2451208, 2451714, 2452253, 2452764, 2453270, 2453794,
  2454313, 2454823
], [
  2440632, 2441505, 2442382, 2443293, 2444156, 2445045, 2445915, 2446791, 2447689, 2448546, 2449483, 2450400, 2451289, 2452203,
  2453086, 2453982
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check153 : checkRow 40108032 8956 5172 2439815 row153 = true := by
  decide +kernel

private def row154 : Row :=
  ⟨2469725, [
  2455353, 2455863, 2456390, 2456887, 2457373, 2457892, 2458395, 2458902, 2459415, 2459935, 2460453, 2460963, 2461479, 2461999,
  2462512, 2463010, 2463541, 2464048, 2464564, 2465079, 2465574, 2466082, 2466581, 2467080, 2467604, 2468111, 2468623, 2469139,
  2469638
], [
  2454873, 2455768, 2456668, 2457514, 2458404, 2459289, 2460187, 2461063, 2461968, 2462855, 2463756, 2464650, 2465510, 2466395,
  2467255, 2468142, 2469042
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check154 : checkRow 40370176 8986 5188 2454858 row154 = true := by
  decide +kernel

private def row155 : Row :=
  ⟨2484775, [
  2470142, 2470661, 2471183, 2471700, 2472207, 2472709, 2473222, 2473758, 2474276, 2474813, 2475342, 2475878, 2476393, 2476913,
  2477426, 2477946, 2478481, 2479011, 2479514, 2480020, 2480539, 2481059, 2481596, 2482122, 2482628, 2483155, 2483667, 2484180,
  2484666
], [
  2469900, 2470810, 2471700, 2472575, 2473482, 2474382, 2475302, 2476221, 2477114, 2478021, 2478938, 2479814, 2480704, 2481627,
  2482507, 2483420, 2484299
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check155 : checkRow 40632320 9015 5205 2469725 row155 = true := by
  decide +kernel

private def row156 : Row :=
  ⟨2499710, [
  2485158, 2485660, 2486174, 2486678, 2487198, 2487706, 2488224, 2488735, 2489247, 2489778, 2490314, 2490817, 2491330, 2491850,
  2492383, 2492883, 2493398, 2493893, 2494413, 2494934, 2495459, 2495990, 2496520, 2497028, 2497559, 2498058, 2498583, 2499108,
  2499639
], [
  2485147, 2486031, 2486899, 2487783, 2488684, 2489579, 2490513, 2491380, 2492297, 2493178, 2494046, 2494951, 2495860, 2496772,
  2497685, 2498563, 2499479
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check156 : checkRow 40894464 9044 5222 2484775 row156 = true := by
  decide +kernel

private def row157 : Row :=
  ⟨2514594, [
  2500127, 2500663, 2501173, 2501718, 2502229, 2502726, 2503240, 2503780, 2504286, 2504795, 2505301, 2505812, 2506328, 2506836,
  2507363, 2507869, 2508382, 2508907, 2509437, 2509964, 2510490, 2511001, 2511508, 2512016, 2512536, 2513066, 2513561, 2514084,
  2514587
], [
  2500367, 2501259, 2502173, 2503052, 2503952, 2504839, 2505718, 2506607, 2507514, 2508387, 2509299, 2510224, 2511106, 2511992,
  2512894, 2513785
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check157 : checkRow 41156608 9073 5239 2499710 row157 = true := by
  decide +kernel

private def row158 : Row :=
  ⟨2529470, [
  2515095, 2515632, 2516160, 2516686, 2517230, 2517734, 2518232, 2518761, 2519286, 2519809, 2520309, 2520823, 2521339, 2521879,
  2522406, 2522923, 2523403, 2523916, 2524430, 2524951, 2525452, 2525948, 2526474, 2526973, 2527493, 2528026, 2528543, 2529072
], [
  2514648, 2515558, 2516482, 2517393, 2518267, 2519176, 2520067, 2520956, 2521877, 2522785, 2523648, 2524533, 2525410, 2526299,
  2527172, 2528082, 2528993
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check158 : checkRow 41418752 9102 5255 2514594 row158 = true := by
  decide +kernel

private def row159 : Row :=
  ⟨2544401, [
  2529595, 2530126, 2530657, 2531175, 2531696, 2532205, 2532710, 2533244, 2533762, 2534291, 2534828, 2535347, 2535862, 2536378,
  2536911, 2537437, 2537969, 2538519, 2539045, 2539562, 2540083, 2540583, 2541100, 2541633, 2542144, 2542667, 2543178, 2543676,
  2544185
], [
  2529880, 2530820, 2531716, 2532610, 2533511, 2534419, 2535335, 2536244, 2537155, 2538064, 2538989, 2539890, 2540780, 2541684,
  2542588, 2543466, 2544331
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check159 : checkRow 41680896 9130 5272 2529470 row159 = true := by
  decide +kernel

private def row160 : Row :=
  ⟨2559336, [
  2544710, 2545238, 2545759, 2546257, 2546767, 2547280, 2547797, 2548324, 2548850, 2549345, 2549875, 2550413, 2550920, 2551419,
  2551953, 2552486, 2553024, 2553551, 2554048, 2554573, 2555086, 2555634, 2556173, 2556710, 2557227, 2557747, 2558278, 2558782,
  2559324
], [
  2545253, 2546137, 2547011, 2547910, 2548831, 2549718, 2550629, 2551511, 2552421, 2553347, 2554247, 2555126, 2556068, 2556979,
  2557895, 2558784
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check160 : checkRow 41943040 9159 5289 2544401 row160 = true := by
  decide +kernel

private def row161 : Row :=
  ⟨2574297, [
  2559848, 2560373, 2560894, 2561419, 2561980, 2562483, 2563019, 2563549, 2564070, 2564609, 2565167, 2565702, 2566203, 2566727,
  2567248, 2567772, 2568289, 2568813, 2569360, 2569878, 2570388, 2570892, 2571422, 2571932, 2572463, 2572981, 2573523, 2574039
], [
  2559724, 2560625, 2561536, 2562449, 2563384, 2564300, 2565232, 2566139, 2567039, 2567932, 2568850, 2569779, 2570657, 2571561,
  2572459, 2573377, 2574269
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check161 : checkRow 42205184 9188 5305 2559336 row161 = true := by
  decide +kernel

private def row162 : Row :=
  ⟨2589210, [
  2574582, 2575115, 2575654, 2576172, 2576689, 2577226, 2577752, 2578263, 2578775, 2579323, 2579835, 2580338, 2580857, 2581370,
  2581905, 2582439, 2582963, 2583480, 2583999, 2584521, 2585094, 2585611, 2586122, 2586650, 2587167, 2587692, 2588232, 2588743
], [
  2575224, 2576125, 2577048, 2577950, 2578835, 2579753, 2580641, 2581538, 2582465, 2583363, 2584262, 2585223, 2586111, 2587016,
  2587946, 2588840
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check162 : checkRow 42467328 9216 5322 2574297 row162 = true := by
  decide +kernel

private def row163 : Row :=
  ⟨2604053, [
  2589260, 2589793, 2590321, 2590829, 2591376, 2591880, 2592429, 2592948, 2593496, 2594032, 2594554, 2595066, 2595587, 2596128,
  2596658, 2597160, 2597674, 2598198, 2598701, 2599221, 2599740, 2600267, 2600789, 2601335, 2601860, 2602373, 2602882, 2603401,
  2603937
], [
  2589743, 2590647, 2591557, 2592485, 2593400, 2594336, 2595234, 2596140, 2597041, 2597933, 2598820, 2599717, 2600633, 2601562,
  2602456, 2603347
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check163 : checkRow 42729472 9244 5338 2589210 row163 = true := by
  decide +kernel

private def row164 : Row :=
  ⟨2618966, [
  2604472, 2604979, 2605489, 2606021, 2606566, 2607082, 2607598, 2608122, 2608653, 2609202, 2609751, 2610287, 2610814, 2611325,
  2611861, 2612391, 2612916, 2613425, 2614000, 2614520, 2615054, 2615568, 2616091, 2616639, 2617158, 2617681, 2618204, 2618734
], [
  2604268, 2605160, 2606058, 2606989, 2607868, 2608787, 2609753, 2610666, 2611566, 2612492, 2613385, 2614346, 2615265, 2616165,
  2617074, 2618002, 2618911
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check164 : checkRow 42991616 9273 5354 2604053 row164 = true := by
  decide +kernel

private def row165 : Row :=
  ⟨2633905, [
  2619252, 2619771, 2620298, 2620819, 2621352, 2621884, 2622417, 2622938, 2623465, 2624007, 2624553, 2625106, 2625598, 2626143,
  2626665, 2627199, 2627728, 2628255, 2628803, 2629308, 2629867, 2630403, 2630933, 2631456, 2631983, 2632523, 2633072, 2633612
], [
  2619797, 2620698, 2621626, 2622551, 2623455, 2624391, 2625314, 2626243, 2627156, 2628068, 2628984, 2629928, 2630840, 2631747,
  2632690, 2633630
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check165 : checkRow 43253760 9301 5371 2618966 row165 = true := by
  decide +kernel

private def row166 : Row :=
  ⟨2648744, [
  2634118, 2634658, 2635188, 2635735, 2636275, 2636818, 2637362, 2637888, 2638391, 2638925, 2639439, 2639959, 2640493, 2641004,
  2641540, 2642056, 2642563, 2643098, 2643636, 2644153, 2644667, 2645216, 2645740, 2646276, 2646805, 2647321, 2647876, 2648405
], [
  2634533, 2635459, 2636400, 2637342, 2638241, 2639141, 2640041, 2640946, 2641873, 2642750, 2643677, 2644570, 2645508, 2646429,
  2647332, 2648256
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check166 : checkRow 43515904 9329 5387 2633905 row166 = true := by
  decide +kernel

private def row167 : Row :=
  ⟨2663655, [
  2648926, 2649479, 2649990, 2650506, 2651031, 2651579, 2652121, 2652650, 2653161, 2653737, 2654233, 2654782, 2655286, 2655796,
  2656335, 2656864, 2657389, 2657942, 2658487, 2659044, 2659605, 2660141, 2660693, 2661223, 2661734, 2662271, 2662794, 2663316
], [
  2649180, 2650086, 2651003, 2651942, 2652870, 2653807, 2654704, 2655606, 2656512, 2657430, 2658377, 2659361, 2660289, 2661222,
  2662118, 2663020
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check167 : checkRow 43778048 9357 5403 2648744 row167 = true := by
  decide +kernel

private def row168 : Row :=
  ⟨2678553, [
  2663878, 2664412, 2664935, 2665468, 2666013, 2666527, 2667046, 2667573, 2668104, 2668620, 2669157, 2669684, 2670214, 2670762,
  2671284, 2671829, 2672358, 2672908, 2673458, 2673974, 2674499, 2675033, 2675557, 2676093, 2676632, 2677190, 2677757, 2678290
], [
  2663973, 2664901, 2665832, 2666719, 2667638, 2668543, 2669467, 2670395, 2671310, 2672233, 2673187, 2674099, 2675022, 2675942,
  2676890, 2677844
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check168 : checkRow 44040192 9385 5419 2663655 row168 = true := by
  decide +kernel

private def row169 : Row :=
  ⟨2693393, [
  2678826, 2679331, 2679857, 2680404, 2680934, 2681458, 2682002, 2682532, 2683055, 2683588, 2684116, 2684652, 2685223, 2685744,
  2686275, 2686814, 2687349, 2687886, 2688432, 2688956, 2689469, 2690001, 2690529, 2691083, 2691611, 2692162, 2692698, 2693220
], [
  2678767, 2679677, 2680599, 2681510, 2682448, 2683346, 2684272, 2685242, 2686141, 2687081, 2688009, 2688935, 2689842, 2690767,
  2691708, 2692627
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check169 : checkRow 44302336 9413 5435 2678553 row169 = true := by
  decide +kernel

private def row170 : Row :=
  ⟨2708355, [
  2693770, 2694320, 2694865, 2695400, 2695962, 2696515, 2697042, 2697551, 2698104, 2698648, 2699159, 2699686, 2700243, 2700784,
  2701336, 2701888, 2702412, 2702947, 2703502, 2704027, 2704581, 2705142, 2705669, 2706205, 2706737, 2707263, 2707785, 2708336
], [
  2693566, 2694514, 2695456, 2696411, 2697315, 2698249, 2699166, 2700098, 2701057, 2701999, 2702914, 2703855, 2704810, 2705735,
  2706666, 2707574
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check170 : checkRow 44564480 9441 5451 2693393 row170 = true := by
  decide +kernel

private def row171 : Row :=
  ⟨2723262, [
  2708831, 2709386, 2709904, 2710472, 2711012, 2711548, 2712066, 2712605, 2713151, 2713681, 2714220, 2714750, 2715294, 2715848,
  2716392, 2716921, 2717452, 2717987, 2718542, 2719073, 2719616, 2720131, 2720682, 2721217, 2721810, 2722353, 2722915
], [
  2708500, 2709420, 2710356, 2711290, 2712204, 2713147, 2714067, 2714998, 2715963, 2716882, 2717809, 2718732, 2719669, 2720602,
  2721585, 2722527
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check171 : checkRow 44826624 9469 5467 2708355 row171 = true := by
  decide +kernel

private def row172 : Row :=
  ⟨2738200, [
  2723423, 2723955, 2724493, 2725037, 2725587, 2726109, 2726645, 2727169, 2727683, 2728232, 2728775, 2729297, 2729833, 2730370,
  2730940, 2731500, 2732047, 2732584, 2733126, 2733661, 2734217, 2734768, 2735306, 2735845, 2736409, 2736989, 2737494, 2738063
], [
  2723448, 2724370, 2725309, 2726237, 2727152, 2728064, 2729016, 2729924, 2730884, 2731834, 2732781, 2733715, 2734679, 2735611,
  2736584, 2737511
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check172 : checkRow 45088768 9496 5483 2723262 row172 = true := by
  decide +kernel

private def row173 : Row :=
  ⟨2753124, [
  2738620, 2739164, 2739709, 2740222, 2740752, 2741311, 2741830, 2742365, 2742919, 2743470, 2744035, 2744585, 2745153, 2745677,
  2746193, 2746729, 2747276, 2747823, 2748364, 2748928, 2749458, 2749982, 2750536, 2751069, 2751628, 2752192, 2752718
], [
  2738484, 2739420, 2740336, 2741285, 2742191, 2743157, 2744117, 2745084, 2746001, 2746926, 2747870, 2748818, 2749748, 2750665,
  2751633, 2752574
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check173 : checkRow 45350912 9524 5499 2738200 row173 = true := by
  decide +kernel

private def row174 : Row :=
  ⟨2767974, [
  2753273, 2753818, 2754363, 2754889, 2755432, 2755960, 2756521, 2757057, 2757597, 2758142, 2758683, 2759221, 2759750, 2760295,
  2760862, 2761420, 2761958, 2762516, 2763035, 2763557, 2764081, 2764628, 2765157, 2765683, 2766251, 2766790, 2767345, 2767897
], [
  2753539, 2754470, 2755396, 2756337, 2757275, 2758212, 2759153, 2760064, 2761045, 2761995, 2762926, 2763813, 2764775, 2765679,
  2766633, 2767579
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check174 : checkRow 45613056 9551 5515 2753124 row174 = true := by
  decide +kernel

private def row175 : Row :=
  ⟨2782805, [
  2768431, 2768980, 2769548, 2770098, 2770645, 2771198, 2771739, 2772278, 2772834, 2773343, 2773868, 2774415, 2774971, 2775510,
  2776074, 2776597, 2777123, 2777679, 2778243, 2778794, 2779325, 2779873, 2780416, 2780943, 2781493, 2782024, 2782548
], [
  2768531, 2769505, 2770454, 2771396, 2772347, 2773266, 2774173, 2775139, 2776094, 2777009, 2777967, 2778920, 2779859, 2780784,
  2781709, 2782637
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check175 : checkRow 45875200 9579 5531 2767974 row175 = true := by
  decide +kernel

private def row176 : Row :=
  ⟨2797625, [
  2783089, 2783637, 2784172, 2784716, 2785283, 2785808, 2786358, 2786928, 2787459, 2788010, 2788561, 2789082, 2789631, 2790168,
  2790700, 2791222, 2791762, 2792316, 2792876, 2793419, 2793970, 2794513, 2795071, 2795589, 2796159, 2796705, 2797236
], [
  2783590, 2784514, 2785476, 2786415, 2787365, 2788310, 2789247, 2790179, 2791095, 2792032, 2792986, 2793944, 2794883, 2795816,
  2796781
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check176 : checkRow 46137344 9606 5547 2782805 row176 = true := by
  decide +kernel

private def row177 : Row :=
  ⟨2812509, [
  2797778, 2798325, 2798888, 2799434, 2799968, 2800499, 2801038, 2801576, 2802150, 2802691, 2803241, 2803803, 2804361, 2804890,
  2805450, 2806001, 2806505, 2807066, 2807596, 2808158, 2808690, 2809273, 2809821, 2810379, 2810924, 2811485, 2812016
], [
  2797709, 2798663, 2799614, 2800534, 2801471, 2802432, 2803386, 2804362, 2805301, 2806235, 2807175, 2808119, 2809064, 2810033,
  2810997, 2811943
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check177 : checkRow 46399488 9633 5562 2797625 row177 = true := by
  decide +kernel

private def row178 : Row :=
  ⟨2827371, [
  2812568, 2813116, 2813675, 2814215, 2814774, 2815329, 2815851, 2816381, 2816928, 2817496, 2818037, 2818567, 2819137, 2819685,
  2820238, 2820796, 2821336, 2821893, 2822440, 2822976, 2823523, 2824059, 2824615, 2825158, 2825734, 2826298, 2826837
], [
  2812905, 2813851, 2814801, 2815751, 2816666, 2817618, 2818556, 2819532, 2820487, 2821434, 2822383, 2823320, 2824270, 2825213,
  2826203, 2827142
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check178 : checkRow 46661632 9660 5578 2812509 row178 = true := by
  decide +kernel

private def row179 : Row :=
  ⟨2842191, [
  2827373, 2827911, 2828479, 2829028, 2829558, 2830097, 2830649, 2831202, 2831781, 2832322, 2832859, 2833406, 2833963, 2834480,
  2835020, 2835550, 2836084, 2836625, 2837176, 2837750, 2838299, 2838848, 2839412, 2839977, 2840525, 2841061, 2841619, 2842183
], [
  2828083, 2829046, 2829961, 2830931, 2831911, 2832834, 2833793, 2834721, 2835632, 2836564, 2837525, 2838474, 2839467, 2840422,
  2841385
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check179 : checkRow 46923776 9687 5594 2827371 row179 = true := by
  decide +kernel

private def row180 : Row :=
  ⟨2856983, [
  2842742, 2843292, 2843843, 2844375, 2844912, 2845465, 2846007, 2846546, 2847125, 2847667, 2848224, 2848773, 2849340, 2849889,
  2850462, 2850985, 2851514, 2852052, 2852614, 2853182, 2853748, 2854277, 2854824, 2855366, 2855927, 2856463
], [
  2842335, 2843303, 2844234, 2845174, 2846120, 2847095, 2848048, 2849004, 2849971, 2850920, 2851839, 2852810, 2853776, 2854711,
  2855672, 2856620
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check180 : checkRow 47185920 9715 5609 2842191 row180 = true := by
  decide +kernel

private def row181 : Row :=
  ⟨2871770, [
  2857005, 2857553, 2858091, 2858669, 2859229, 2859797, 2860341, 2860894, 2861435, 2862015, 2862555, 2863101, 2863654, 2864201,
  2864747, 2865304, 2865844, 2866388, 2866935, 2867501, 2868044, 2868573, 2869113, 2869657, 2870209, 2870760, 2871317
], [
  2857552, 2858512, 2859477, 2860453, 2861396, 2862378, 2863315, 2864269, 2865211, 2866179, 2867114, 2868068, 2868987, 2869934,
  2870910
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check181 : checkRow 47448064 9741 5625 2856983 row181 = true := by
  decide +kernel

private def row182 : Row :=
  ⟨2886618, [
  2871847, 2872409, 2872986, 2873529, 2874063, 2874612, 2875185, 2875740, 2876269, 2876812, 2877383, 2877934, 2878503, 2879045,
  2879607, 2880180, 2880730, 2881317, 2881862, 2882412, 2882960, 2883504, 2884047, 2884597, 2885144, 2885688, 2886253
], [
  2871836, 2872822, 2873757, 2874712, 2875684, 2876624, 2877589, 2878550, 2879513, 2880491, 2881499, 2882429, 2883376, 2884328,
  2885272, 2886233
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check182 : checkRow 47710208 9768 5640 2871770 row182 = true := by
  decide +kernel

private def row183 : Row :=
  ⟨2901307, [
  2886807, 2887330, 2887892, 2888428, 2888981, 2889551, 2890111, 2890641, 2891194, 2891717, 2892265, 2892813, 2893384, 2893954,
  2894514, 2895061, 2895632, 2896188, 2896728, 2897264, 2897833, 2898389, 2898923, 2899497, 2900037, 2900594, 2901110
], [
  2887173, 2888123, 2889069, 2890055, 2890978, 2891908, 2892868, 2893838, 2894805, 2895782, 2896735, 2897701, 2898639, 2899605,
  2900557
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check183 : checkRow 47972352 9795 5656 2886618 row183 = true := by
  decide +kernel

private def row184 : Row :=
  ⟨2916148, [
  2901667, 2902225, 2902773, 2903348, 2903895, 2904461, 2905010, 2905569, 2906147, 2906690, 2907253, 2907828, 2908381, 2908907,
  2909466, 2910041, 2910594, 2911167, 2911703, 2912247, 2912784, 2913341, 2913875, 2914451, 2915010, 2915564, 2916142
], [
  2901480, 2902435, 2903429, 2904391, 2905350, 2906327, 2907288, 2908270, 2909197, 2910188, 2911163, 2912099, 2913027, 2913977,
  2914967, 2915943
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check184 : checkRow 48234496 9822 5671 2901307 row184 = true := by
  decide +kernel

private def row185 : Row :=
  ⟨2930883, [
  2916703, 2917272, 2917862, 2918384, 2918939, 2919463, 2920018, 2920563, 2921129, 2921725, 2922276, 2922830, 2923392, 2923922,
  2924460, 2925007, 2925608, 2926150, 2926708, 2927266, 2927818, 2928374, 2928906, 2929466, 2930017, 2930560
], [
  2916927, 2917930, 2918859, 2919786, 2920752, 2921745, 2922709, 2923677, 2924586, 2925589, 2926550, 2927508, 2928466, 2929412,
  2930360
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check185 : checkRow 48496640 9849 5687 2916148 row185 = true := by
  decide +kernel

private def row186 : Row :=
  ⟨2945718, [
  2931100, 2931644, 2932212, 2932779, 2933337
], [
  2931304, 2932261, 2933237
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check186 : checkRow 48758784 9875 5702 2930883 row186 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def rows : List Row := [
  row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13,
  row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27,
  row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41,
  row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55,
  row56, row57, row58, row59, row60, row61, row62, row63, row64, row65, row66, row67, row68, row69,
  row70, row71, row72, row73, row74, row75, row76, row77, row78, row79, row80, row81, row82, row83,
  row84, row85, row86, row87, row88, row89, row90, row91, row92, row93, row94, row95, row96, row97,
  row98, row99, row100, row101, row102, row103, row104, row105, row106, row107, row108, row109, row110, row111,
  row112, row113, row114, row115, row116, row117, row118, row119, row120, row121, row122, row123, row124, row125,
  row126, row127, row128, row129, row130, row131, row132, row133, row134, row135, row136, row137, row138, row139,
  row140, row141, row142, row143, row144, row145, row146, row147, row148, row149, row150, row151, row152, row153,
  row154, row155, row156, row157, row158, row159, row160, row161, row162, row163, row164, row165, row166, row167,
  row168, row169, row170, row171, row172, row173, row174, row175, row176, row177, row178, row179, row180, row181,
  row182, row183, row184, row185, row186
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem certified : Certificate 0 1 1 0 rows := by
  exact ⟨
    check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11,
    check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23,
    check24, check25, check26, check27, check28, check29, check30, check31, check32, check33, check34, check35,
    check36, check37, check38, check39, check40, check41, check42, check43, check44, check45, check46, check47,
    check48, check49, check50, check51, check52, check53, check54, check55, check56, check57, check58, check59,
    check60, check61, check62, check63, check64, check65, check66, check67, check68, check69, check70, check71,
    check72, check73, check74, check75, check76, check77, check78, check79, check80, check81, check82, check83,
    check84, check85, check86, check87, check88, check89, check90, check91, check92, check93, check94, check95,
    check96, check97, check98, check99, check100, check101, check102, check103, check104, check105, check106, check107,
    check108, check109, check110, check111, check112, check113, check114, check115, check116, check117, check118, check119,
    check120, check121, check122, check123, check124, check125, check126, check127, check128, check129, check130, check131,
    check132, check133, check134, check135, check136, check137, check138, check139, check140, check141, check142, check143,
    check144, check145, check146, check147, check148, check149, check150, check151, check152, check153, check154, check155,
    check156, check157, check158, check159, check160, check161, check162, check163, check164, check165, check166, check167,
    check168, check169, check170, check171, check172, check173, check174, check175, check176, check177, check178, check179,
    check180, check181, check182, check183, check184, check185, check186,
    True.intro⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem length_a : (aValues rows).length = 9879 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem length_b : (bValues rows).length = 5704 := by decide +kernel

private theorem checked_values :
    aValues rows = (List.range' 1 9879).map (Nat.primeCounting' ∘ endpoint 1) ∧
      bValues rows = (List.range' 1 5704).map (Nat.primeCounting' ∘ endpoint 3) := by
  have h := certificate_spec rows 0 1 1 0 (by decide) certified
  rw [length_a, length_b] at h
  exact h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem last_a : Nat.primeCounting' (endpoint 1 9879) = 2933337 := by
  have h := congrArg (fun xs : List ℕ => xs[9878]?) checked_values.1
  change (aValues rows)[9878]? = _ at h
  have hv : (aValues rows)[9878]? = some 2933337 := by decide +kernel
  have hi : (List.range' 1 9879)[9878]? = some 9879 := List.getElem?_range' (by decide)
  rw [hv, List.getElem?_map, hi, Option.map_some, Function.comp_apply] at h
  exact (Option.some.inj h).symm

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem last_b : Nat.primeCounting' (endpoint 3 5704) = 2933237 := by
  have h := congrArg (fun xs : List ℕ => xs[5703]?) checked_values.2
  change (bValues rows)[5703]? = _ at h
  have hv : (bValues rows)[5703]? = some 2933237 := by decide +kernel
  have hi : (List.range' 1 5704)[5703]? = some 5704 := List.getElem?_range' (by decide)
  rw [hv, List.getElem?_map, hi, Option.map_some, Function.comp_apply] at h
  exact (Option.some.inj h).symm

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem no_hits : noSum 2933100 15584 (aValues rows) (bValues rows).reverse = true := by
  decide +kernel

private theorem no_representation (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    Nat.primeCounting' (endpoint 1 k) + Nat.primeCounting' (endpoint 3 m) ≠ 2933100 := by
  intro h
  have hkl : k < 9879 := by
    by_contra! hp
    have hmono := Nat.monotone_primeCounting' (endpoint_mono 1 hp)
    rw [last_a] at hmono
    omega
  have hml : m < 5704 := by
    by_contra! hp
    have hmono := Nat.monotone_primeCounting' (endpoint_mono 3 hp)
    rw [last_b] at hmono
    omega
  have hA : Nat.primeCounting' (endpoint 1 k) ∈ aValues rows := by
    rw [checked_values.1]
    exact List.mem_map.mpr ⟨k, List.mem_range'.mpr ⟨k - 1, by omega, by omega⟩, rfl⟩
  have hB : Nat.primeCounting' (endpoint 3 m) ∈ bValues rows := by
    rw [checked_values.2]
    exact List.mem_map.mpr ⟨m, List.mem_range'.mpr ⟨m - 1, by omega, by omega⟩, rfl⟩
  have sa : (aValues rows).Pairwise (· ≤ ·) := checked_values.1 ▸ values_sorted 1 1 9879
  have sb : (bValues rows).Pairwise (· ≤ ·) := checked_values.2 ▸ values_sorted 1 3 5704
  have sr : (bValues rows).reverse.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr sb
  exact noSum_sound sa sr no_hits _ hA _ (List.mem_reverse.mpr hB) h

theorem counterexample : OMA.S_oeis_a263020.a 2933100 = 0 := by
  unfold OMA.S_oeis_a263020.a
  have he : {t : ℕ × ℕ | OMA.S_oeis_a263020.P 2933100 t.1 t.2} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨k, m⟩
    rintro ⟨hk, hm, h⟩
    apply no_representation k m hk hm
    simpa [endpoint, Nat.primeCounting_eq_primeCounting'_succ] using h
  rw [he, Set.ncard_empty]

end OMA.P_oeis_a263020

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263020.main) := by
  intro h
  have hp := h 2933100 (by decide)
  rw [OMA.P_oeis_a263020.counterexample] at hp
  omega
