import OMAStatements.S_oeis_a263427

/-! Segmented sieve adapted from OMA.A237598Certificate, proofs/oeis-a237598.lean. -/
namespace A263Sieve

-- A bit is set when the corresponding integer is not prime.
def period (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 =>
    let m := period p l
    m ||| (m <<< (p * 2 ^ l))

theorem period_spec (p : ℕ) (hp : 0 < p) (l i : ℕ) :
    (period p l).testBit i = true ↔ i < p * 2 ^ l ∧ p ∣ i := by
  induction l generalizing i with
  | zero =>
    simp only [period, pow_zero, mul_one, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl
      exact ⟨hp, Nat.dvd_zero p⟩
    · rintro ⟨hi, hd⟩
      by_contra hn
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
      omega
  | succ l ih =>
    simp only [period, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← Nat.mul_assoc]
    have hd : p ∣ p * 2 ^ l := Nat.dvd_mul_right p _
    constructor
    · rintro (⟨hi, hv⟩ | ⟨hg, hi, hv⟩)
      · exact ⟨by omega, hv⟩
      · refine ⟨by omega, ?_⟩
        have hh := Nat.dvd_add hd hv
        have he : p * 2 ^ l + (i - p * 2 ^ l) = i := by omega
        rw [he] at hh
        exact hh
    · rintro ⟨hi, hv⟩
      by_cases hh : i < p * 2 ^ l
      · exact Or.inl ⟨hh, hv⟩
      · exact Or.inr ⟨by omega, by omega, Nat.dvd_sub hv hd⟩

def fuel (p : ℕ) : ℕ := 19 - p.log2

set_option maxRecDepth 10000 in
def ps : List ℕ := eval% ((List.range 8375).filter (fun p => decide p.Prime))

set_option maxRecDepth 10000 in
theorem ps_bounds : ∀ p ∈ ps, 2 ≤ p ∧ p < 8375 := by decide +kernel

theorem ps_good (p : ℕ) (h : p ∈ ps) : 2 ≤ p ∧ 262144 + p ≤ p * 2 ^ fuel p := by
  obtain ⟨hp, hb⟩ := ps_bounds p h
  have pn : p ≠ 0 := by omega
  have hh : p.log2 < 14 := (Nat.log2_lt pn).mpr (by omega)
  have he : p.log2 + fuel p = 19 := by unfold fuel; omega
  have hl := Nat.mul_le_mul_right (2^fuel p) (Nat.log2_self_le pn)
  rw [← pow_add, he] at hl
  exact ⟨hp, by omega⟩

def maskOf : List ℕ → ℕ
  | [] => 0
  | p :: rest => (1 <<< p) ||| maskOf rest

theorem maskOf_spec (l : List ℕ) (q : ℕ) : (maskOf l).testBit q = true ↔ q ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons p rest ih =>
    rw [maskOf, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    exact or_congr eq_comm Iff.rfl

set_option maxRecDepth 10000 in
def primeMask : ℕ := eval% maskOf ps

set_option maxRecDepth 10000 in
theorem mask_eq : maskOf ps = primeMask := by decide +kernel

/-- A seven-bit divisor field for each composite in the base sieve. -/
def factors : ℕ := eval% ((List.range 8375).foldr
  (fun i z => 128*z + (if i.Prime then 0 else i.minFac)) 0)

def covered (q : ℕ) : Bool :=
  let d := (factors >>> (7*q)) % 128
  (q < 2) || primeMask.testBit q || (decide (2 ≤ d) && decide (d < q) && (q%d == 0))

def allCovered : ℕ → Bool
  | 0 => true
  | n+1 => covered n && allCovered n

theorem allCovered_spec (n q : ℕ) (hq : q < n) (h : allCovered n = true) : covered q = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allCovered, Bool.and_eq_true] at h
    obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq)
    · exact ih hlt h.2
    · exact h.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem complete_mask : allCovered 8375 = true := by decide +kernel

theorem ps_complete (p : ℕ) (hp : p.Prime) (hb : p < 8375) : p ∈ ps := by
  have h := allCovered_spec 8375 p hb complete_mask
  simp only [covered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (hlt | hm) | ⟨⟨hd, hlt⟩, hv⟩
  · have := hp.two_le
    omega
  · exact (maskOf_spec ps p).mp (mask_eq ▸ hm)
  · have heq := (Nat.dvd_prime_two_le hp hd).mp (Nat.dvd_of_mod_eq_zero hv)
    omega

-- In an interval beginning at a, mark multiples of p other than p itself.
def mark (a w p : ℕ) : ℕ :=
  ((period p (fuel p) >>> (a % p)) % 2 ^ w) &&& ((2 ^ w - 1) <<< (2 * p - a))

theorem mark_spec (a w p i : ℕ) (hp : 0 < p)
    (hf : w + p ≤ p * 2 ^ fuel p) (hi : i < w) :
    (mark a w p).testBit i = true ↔ p ∣ a + i ∧ 2 * p ≤ a + i := by
  unfold mark
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_eq, period_spec p hp]
  have hrem : a % p < p := Nat.mod_lt _ hp
  have hrange : a % p + i < p * 2 ^ fuel p := by omega
  have hrewrite : a + i = p * (a / p) + (a % p + i) := by
    have h := Nat.mod_add_div a p
    omega
  have hdiv : p ∣ a % p + i ↔ p ∣ a + i := by
    rw [hrewrite]
    have hm : p ∣ p * (a / p) := Nat.dvd_mul_right p _
    constructor
    · exact Nat.dvd_add hm
    · intro hd
      have hh := Nat.dvd_sub hd hm
      have he : p * (a / p) + (a % p + i) - p * (a / p) = a % p + i := by omega
      rw [he] at hh
      exact hh
  constructor
  · rintro ⟨⟨_, _, hd⟩, hg, _⟩
    exact ⟨hdiv.mp hd, by omega⟩
  · rintro ⟨hd, hg⟩
    exact ⟨⟨hi, hrange, hdiv.mpr hd⟩, by omega, by omega⟩

def combine (a w : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: rest => mark a w p ||| combine a w rest

theorem combine_spec (a w i : ℕ) (l : List ℕ)
    (h : ∀ p ∈ l, 2 ≤ p ∧ w + p ≤ p * 2 ^ fuel p) (hi : i < w) :
    (combine a w l).testBit i = true ↔ ∃ p ∈ l, p ∣ a + i ∧ 2 * p ≤ a + i := by
  induction l with
  | nil => simp [combine]
  | cons p rest ih =>
    have hp := h p (by simp)
    have hr : ∀ q ∈ rest, 2 ≤ q ∧ w + q ≤ q * 2 ^ fuel q := by
      intro q hq
      exact h q (List.mem_cons_of_mem p hq)
    rw [combine, Nat.testBit_or, Bool.or_eq_true,
      mark_spec a w p i (by omega) hp.2 hi, ih hr]
    constructor
    · rintro (⟨hd, hb⟩ | ⟨q, hq, hd, hb⟩)
      · exact ⟨p, by simp, hd, hb⟩
      · exact ⟨q, List.mem_cons_of_mem p hq, hd, hb⟩
    · rintro ⟨q, hq, hd, hb⟩
      rcases List.mem_cons.mp hq with hqp | hqr
      · subst q
        exact Or.inl ⟨hd, hb⟩
      · exact Or.inr ⟨q, hqr, hd, hb⟩

def sieve (a w : ℕ) : ℕ := (if a = 1 then 1 else 0) ||| combine a w ps

theorem sieve_spec (a w i : ℕ) (ha : 1 ≤ a) (hw : w ≤ 262144)
    (hi : i < w) (hmax : a + i ≤ 70117700) :
    (sieve a w).testBit i = false ↔ (a + i).Prime := by
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ w + p ≤ p * 2 ^ fuel p := by
    intro p hp
    have hh := ps_good p hp
    exact ⟨hh.1, by omega⟩
  have hone : (if a = 1 then 1 else 0 : ℕ).testBit i = true ↔ a + i = 1 := by
    by_cases h : a = 1
    · simp only [if_pos h, Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    · simp only [if_neg h, Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  have hs : (sieve a w).testBit i = true ↔ ¬ (a + i).Prime := by
    unfold sieve
    rw [Nat.testBit_or, Bool.or_eq_true, hone, combine_spec a w i ps hps hi]
    constructor
    · rintro (hh | ⟨p, hp, hd, hb⟩)
      · rw [hh]
        exact Nat.not_prime_one
      · intro hn
        have he := (Nat.dvd_prime_two_le hn (ps_good p hp).1).mp hd
        have hp2 := (ps_good p hp).1
        omega
    · intro hn
      by_cases hh : a + i = 1
      · exact Or.inl hh
      · have hpos : 0 < a + i := by omega
        let p := (a + i).minFac
        have hp : p.Prime := Nat.minFac_prime hh
        have hsq : p * p ≤ a + i := by
          simpa only [p, pow_two] using Nat.minFac_sq_le_self hpos hn
        have hb : p < 8375 := by
          by_contra! hc
          have hm : 8375 * 8375 ≤ p * p := Nat.mul_le_mul hc hc
          omega
        have hmem := ps_complete p hp hb
        have hd : p ∣ a + i := Nat.minFac_dvd _
        have htwo : 2 * p ≤ a + i := le_trans (Nat.mul_le_mul_right p hp.two_le) hsq
        exact Or.inr ⟨p, hmem, hd, htwo⟩
  constructor
  · intro hb
    by_contra hn
    have ht := hs.mpr hn
    simp [hb] at ht
  · intro hp
    cases hb : (sieve a w).testBit i with
    | false => rfl
    | true => exact False.elim ((hs.mp hb) hp)

end A263Sieve

namespace A263Sieve

theorem digit_sum_mod {b : ℕ} (hb : 2 < b) (n v : ℕ) (hv : v < b^n) :
    v ≡ (∑ i ∈ Finset.range n, v/b^i%b) [MOD b - 1] := by
  have hb' : b ≡ 1 [MOD b - 1] := by
    have he : b = (b - 1)+1 := by omega
    change b%(b - 1)=1%(b - 1)
    nth_rw 1 [he]
    rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
  induction n generalizing v with
  | zero =>
    have hv0 : v=0 := by simpa using hv
    simp [hv0,Nat.ModEq]
  | succ n ih =>
    have hq : v/b < b^n := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hv)
    have h := (Nat.ModEq.refl (v%b)).add (hb'.mul (ih (v/b) hq))
    simpa only [Nat.mod_add_div,Nat.one_mul,Finset.sum_range_succ',pow_zero,Nat.div_one,
      pow_succ',←Nat.div_div_eq_div_mul,Nat.add_comm] using h

theorem flag_residue {b n v : ℕ} (hb : 2 < b) (hn : n < b - 1) (hv : v < b^n)
    (flag : ℕ → Prop) [DecidablePred flag]
    (hd : ∀ i < n, v/b^i%b = if flag i then 1 else 0) :
    v%(b - 1) = ((Finset.range n).filter flag).card := by
  have h := digit_sum_mod hb n v hv
  change v%(b - 1) = _%(b - 1) at h
  have eq : (∑ i ∈ Finset.range n, v/b^i%b) = ((Finset.range n).filter flag).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i hi => hd i (Finset.mem_range.mp hi)
  have hh : ((Finset.range n).filter flag).card < b - 1 :=
    (Finset.card_filter_le _ _).trans_lt (by simpa using hn)
  rwa [eq,Nat.mod_eq_of_lt hh] at h

def column (m k j : ℕ) : ℕ :=
  let u := period 32 k
  u ^^^ ((m >>> j) &&& u)

theorem column_bit (m k j t : ℕ) : (column m k j).testBit t = true ↔
    t < 32 * 2^k ∧ 32 ∣ t ∧ m.testBit (j+t) = false := by
  have hp := period_spec 32 (by decide) k t
  simp only [column, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
  cases h : (period 32 k).testBit t <;> cases b : m.testBit (j+t) <;> simp_all

theorem column_spec (m k j : ℕ) (hk : k ≤ 13) :
    column m k j % (2^32-1) =
      ((Finset.range (2^k)).filter (fun i => m.testBit (32*i+j) = false)).card := by
  have hk' : 2^k ≤ 8192 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  apply flag_residue (by decide : 2 < 2^32) (by omega)
  · rw [← pow_mul]
    apply Nat.lt_pow_two_of_testBit
    intro t ht
    cases h : (column m k j).testBit t
    · rfl
    · exact False.elim ((Nat.not_lt_of_ge ht) ((column_bit _ _ _ _).mp h).1)
  · intro i hi
    apply Nat.eq_of_testBit_eq
    intro t
    rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
    by_cases hz : t = 0
    · subst t
      simp only [Nat.add_zero, Nat.zero_lt_succ, decide_true, Bool.true_and]
      have h := column_bit m k j (32*i)
      have hr : 32*i < 32*2^k := by omega
      have hd : 32 ∣ 32*i := dvd_mul_right .. 
      rw [Nat.add_comm j] at h
      cases hb : m.testBit (32*i+j) <;> simp_all
    · have hnot : ¬ (t < 32 ∧ (column m k j).testBit (32*i+t) = true) := by
        rintro ⟨hb, hp⟩
        have hd := ((column_bit _ _ _ _).mp hp).2.1
        omega
      have hh : (decide (t < 32) && (column m k j).testBit (32*i+t)) = false := by
        cases hh : (decide (t < 32) && (column m k j).testBit (32*i+t)) <;> simp_all
      rw [hh]
      have h1 : (1:ℕ).testBit t = false := by
        cases hh : (1:ℕ).testBit t
        · rfl
        · exact False.elim (hz (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh))
      split <;> simp [h1]

def wide (m k : ℕ) : ℕ := ∑ j ∈ Finset.range 32, column m k j % (2^32-1)

theorem sum_columns (m n : Nat) :
    (∑ j ∈ Finset.range 32,
      ((Finset.range n).filter (fun i => m.testBit (32*i+j) = false)).card) =
      Nat.count (fun t => m.testBit t = false) (32*n) := by
  rw [Nat.count_eq_card_filter_range, Finset.card_filter]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rw [show 32 * (n + 1) = 32*n + 32 by omega, Finset.sum_range_add]
    rw [← ih]


theorem wide_spec (m k : ℕ) (hk : k ≤ 13) :
    wide m k = Nat.count (fun t => m.testBit t = false) (32*2^k) := by
  unfold wide
  simp_rw [column_spec m k _ hk]
  exact sum_columns m (2^k)

end A263Sieve

/-! Byte-wise mask counting adapted from OMA.A237598Certificate in proofs/oeis-a237598.lean. -/
namespace PrimeMask263427

theorem count_congr_local (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (n : ℕ) (h : ∀ i < n, P i ↔ Q i) : Nat.count P n = Nat.count Q n := by
  apply le_antisymm
  · exact Nat.count_mono_left (fun i hi => (h i hi).mp)
  · exact Nat.count_mono_left (fun i hi => (h i hi).mpr)

theorem count_shift (m a b : ℕ) :
    Nat.count (fun i => m.testBit i = false) (a + b) =
      Nat.count (fun i => m.testBit i = false) a +
        Nat.count (fun i => (m >>> a).testBit i = false) b := by
  rw [Nat.count_add]
  simp only [Nat.testBit_shiftRight]

def byteZeros (x : ℕ) : ℕ := (0x112122312232334122323342334344512232334233434452334344534454556122323342334344523343445344545562334344534454556344545564556566712232334233434452334344534454556233434453445455634454556455656672334344534454556344545564556566734454556455656674556566756676778 >>> (4 * x)) % 16

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem byteZeros_check : ∀ x ∈ List.range 256,
    byteZeros x = Nat.count (fun i => x.testBit i = false) 8 := by
  decide +kernel

theorem byteZeros_spec (x : ℕ) (hx : x < 256) :
    byteZeros x = Nat.count (fun i => x.testBit i = false) 8 :=
  byteZeros_check x (List.mem_range.mpr hx)

theorem count_byte_mod (m : ℕ) :
    Nat.count (fun i => (m % 256).testBit i = false) 8 =
      Nat.count (fun i => m.testBit i = false) 8 := by
  apply count_congr_local
  intro i hi
  rw [show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
  simp [hi]

def zeroBytes : ℕ → ℕ → ℕ
  | _, 0 => 0
  | m, b + 1 => byteZeros (m % 256) + zeroBytes (m >>> 8) b

theorem zeroBytes_spec (m b : ℕ) :
    zeroBytes m b = Nat.count (fun i => m.testBit i = false) (8 * b) := by
  induction b generalizing m with
  | zero => simp [zeroBytes]
  | succ b ih =>
    rw [zeroBytes, byteZeros_spec _ (Nat.mod_lt _ (by decide : 0 < 256)), count_byte_mod, ih]
    rw [show 8 * (b + 1) = 8 + 8 * b by omega, count_shift]

def zeroCount (m w : ℕ) : ℕ := zeroBytes m (w / 8) +
  Nat.count (fun i => (m >>> (8 * (w / 8))).testBit i = false) (w % 8)

theorem zeroCount_spec (m w : ℕ) :
    zeroCount m w = Nat.count (fun i => m.testBit i = false) w := by
  rw [zeroCount, zeroBytes_spec, ← count_shift]
  have he : 8 * (w / 8) + w % 8 = w := by omega
  rw [he]

/-- Divide-and-conquer zero count on blocks of `8 * 2^k` bits. -/
def fastZeros (m : ℕ) : ℕ → ℕ
  | 0 => byteZeros (m % 256)
  | k + 1 =>
    let w := 8 * 2^k
    fastZeros (m % 2^w) k + fastZeros (m >>> w) k

theorem fastZeros_spec (m k : ℕ) :
    fastZeros m k = Nat.count (fun i => m.testBit i = false) (8 * 2^k) := by
  induction k generalizing m with
  | zero =>
    simp only [fastZeros, pow_zero, mul_one]
    rw [byteZeros_spec _ (Nat.mod_lt _ (by decide : 0 < 256)), count_byte_mod]
  | succ k ih =>
    simp only [fastZeros, ih]
    have he : 8 * 2^(k+1) = 8*2^k + 8*2^k := by rw [pow_succ]; ring
    rw [he, count_shift]
    congr 1
    apply count_congr_local
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    simp [hi]

theorem primeCounting'_of_zeroCount (mask n c : ℕ)
    (hmask : ∀ i < n, mask.testBit i = false ↔ i.Prime)
    (hc : zeroCount mask n = c) : Nat.primeCounting' n = c := by
  rw [zeroCount_spec] at hc
  change Nat.count Nat.Prime n = c
  rw [← hc]
  exact (count_congr_local _ _ n hmask).symm

theorem primeCounting_of_zeroCount (mask n c : ℕ)
    (hmask : ∀ i < n + 1, mask.testBit i = false ↔ i.Prime)
    (hc : zeroCount mask (n + 1) = c) : Nat.primeCounting n = c :=
  primeCounting'_of_zeroCount mask (n + 1) c hmask hc

theorem primeCount_interval (mask base width c : ℕ)
    (hmask : ∀ i < width, mask.testBit i = false ↔ (base + i).Prime)
    (hc : zeroCount mask width = c) :
    Nat.count Nat.Prime (base + width) = Nat.count Nat.Prime base + c := by
  rw [Nat.count_add, ← hc, zeroCount_spec]
  congr 1
  exact (count_congr_local _ _ width hmask).symm

end PrimeMask263427

namespace A263Sieve
open PrimeMask263427

def score (a d : ℕ) : ℕ :=
  let m := sieve a (2^d)
  if d < 5 then zeroCount m (2^d) else wide m (d-5)

theorem score_eq (a d : ℕ) (hd : d ≤ 18) : score a d = zeroCount (sieve a (2^d)) (2^d) := by
  unfold score
  split
  · rfl
  · rename_i h
    rw [wide_spec _ _ (by omega), zeroCount_spec]
    have he : 5 + (d - 5) = d := by omega
    rw [show (32:ℕ) = 2^5 by decide, ← pow_add, he]

def span : List ℕ → ℕ
  | [] => 0
  | d :: ds => 2^d + span ds

def scores (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => score a d + scores (a+2^d) ds

theorem scores_eq (ds : List ℕ) (a : ℕ) (ha : 1 ≤ a)
    (hmax : a + span ds ≤ 70117700) (he : ∀ d ∈ ds, d ≤ 18) :
    Nat.count Nat.Prime (a + span ds) = Nat.count Nat.Prime a + scores a ds := by
  induction ds generalizing a with
  | nil => simp [span, scores]
  | cons d ds ih =>
    have hd := he d (List.mem_cons_self ..)
    have hw : 2^d ≤ 262144 := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    change a + (2^d + span ds) ≤ _ at hmax
    have hs := primeCount_interval (sieve a (2^d)) a (2^d) (score a d)
      (fun i hi => sieve_spec a (2^d) i ha hw hi (by omega)) (score_eq a d hd).symm
    rw [span, scores, ← Nat.add_assoc, ih (a+2^d) (ha.trans (Nat.le_add_right _ _)) (by omega)
      (fun e he' => he e (List.mem_cons_of_mem _ he')), hs, Nat.add_assoc]

structure Interval (a b c : ℕ) : Prop where
  count_eq : Nat.count Nat.Prime b = Nat.count Nat.Prime a + c

theorem certify (a b c : ℕ) (ds : List ℕ) (ha : 1 ≤ a) (hb : b = a + span ds)
    (hmax : b ≤ 70117700) (he : ∀ d ∈ ds, d ≤ 18) (hc : scores a ds = c) : Interval a b c := by
  subst b
  exact ⟨(scores_eq ds a ha hmax he).trans (congrArg (Nat.count Nat.Prime a + ·) hc)⟩

theorem join {a b c d e : ℕ} (h₁ : Interval a b c) (h₂ : Interval b d e) :
    Interval a d (c+e) :=
  ⟨h₂.count_eq.trans ((congrArg (· + e) h₁.count_eq).trans (Nat.add_assoc _ _ _))⟩

end A263Sieve

namespace A263Final
open OMA.S_oeis_a263427

/-- The arithmetic counterexample, conditional only on the two exclusive prime counts. -/
theorem disproof_of_counts
    (h1 : Nat.count Nat.Prime 70116679 = 4124502)
    (h2 : Nat.count Nat.Prime 70117699 = 4124562) :
    ¬ (type_of% @OMA.S_oeis_a263427.main) := by
  have ha : Nat.Prime 70116679 := by norm_num
  have hb : Nat.Prime 70117699 := by norm_num
  have hp : Nat.Prime 4124503 := by norm_num
  have hq : Nat.Prime 4124563 := by norm_num
  have hn1 : nthPrime 4124503 = 70116679 := by
    unfold nthPrime
    simpa [h1] using Nat.nth_count ha
  have hn2 : nthPrime 4124563 = 70117699 := by
    unfold nthPrime
    simpa [h2] using Nat.nth_count hb
  have heq : r 8 4124503 = r 8 4124563 := by
    unfold r
    rw [hn1, hn2]
    norm_num
  intro h
  have := h 8 (by decide) 4124503 4124563 hp hq heq
  omega

end A263Final

namespace A263Sieve

theorem block (a b c d : ℕ) (ha : 1 ≤ a) (hb : b = a + 2^d)
    (hmax : b ≤ 70117700) (he : d ≤ 18) (hc : score a d = c) : Interval a b c := by
  apply certify a b c [d] ha (by simpa [span] using hb) hmax
    (by simpa using he)
  simpa [scores] using hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem counts : Nat.count Nat.Prime 70116679 = 4124502 ∧
    Nat.count Nat.Prime 70117699 = 4124562 := by
  have row0 : Interval 1 262145 23000 :=
    block 1 262145 23000 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row1 : Interval 262145 524289 20390 :=
    block 262145 524289 20390 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row2 : Interval 524289 786433 19556 :=
    block 524289 786433 19556 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row3 : Interval 786433 1048577 19079 :=
    block 786433 1048577 19079 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row4 : Interval 1048577 1310721 18761 :=
    block 1048577 1310721 18761 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row5 : Interval 1310721 1572865 18482 :=
    block 1310721 1572865 18482 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row6 : Interval 1572865 1835009 18256 :=
    block 1572865 1835009 18256 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row7 : Interval 1835009 2097153 18087 :=
    block 1835009 2097153 18087 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row8 : Interval 2097153 2359297 17903 :=
    block 2097153 2359297 17903 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row9 : Interval 2359297 2621441 17794 :=
    block 2359297 2621441 17794 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row10 : Interval 2621441 2883585 17706 :=
    block 2621441 2883585 17706 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row11 : Interval 2883585 3145729 17535 :=
    block 2883585 3145729 17535 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row12 : Interval 3145729 3407873 17520 :=
    block 3145729 3407873 17520 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row13 : Interval 3407873 3670017 17309 :=
    block 3407873 3670017 17309 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row14 : Interval 3670017 3932161 17359 :=
    block 3670017 3932161 17359 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row15 : Interval 3932161 4194305 17210 :=
    block 3932161 4194305 17210 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row16 : Interval 4194305 4456449 17138 :=
    block 4194305 4456449 17138 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row17 : Interval 4456449 4718593 17092 :=
    block 4456449 4718593 17092 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row18 : Interval 4718593 4980737 17082 :=
    block 4718593 4980737 17082 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row19 : Interval 4980737 5242881 16936 :=
    block 4980737 5242881 16936 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row20 : Interval 5242881 5505025 16918 :=
    block 5242881 5505025 16918 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row21 : Interval 5505025 5767169 16793 :=
    block 5505025 5767169 16793 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row22 : Interval 5767169 6029313 16865 :=
    block 5767169 6029313 16865 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row23 : Interval 6029313 6291457 16731 :=
    block 6029313 6291457 16731 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row24 : Interval 6291457 6553601 16680 :=
    block 6291457 6553601 16680 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row25 : Interval 6553601 6815745 16699 :=
    block 6553601 6815745 16699 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row26 : Interval 6815745 7077889 16734 :=
    block 6815745 7077889 16734 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row27 : Interval 7077889 7340033 16562 :=
    block 7077889 7340033 16562 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row28 : Interval 7340033 7602177 16528 :=
    block 7340033 7602177 16528 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row29 : Interval 7602177 7864321 16547 :=
    block 7602177 7864321 16547 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row30 : Interval 7864321 8126465 16460 :=
    block 7864321 8126465 16460 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row31 : Interval 8126465 8388609 16451 :=
    block 8126465 8388609 16451 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row32 : Interval 8388609 8650753 16456 :=
    block 8388609 8650753 16456 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row33 : Interval 8650753 8912897 16397 :=
    block 8650753 8912897 16397 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row34 : Interval 8912897 9175041 16318 :=
    block 8912897 9175041 16318 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row35 : Interval 9175041 9437185 16352 :=
    block 9175041 9437185 16352 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row36 : Interval 9437185 9699329 16319 :=
    block 9437185 9699329 16319 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row37 : Interval 9699329 9961473 16221 :=
    block 9699329 9961473 16221 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row38 : Interval 9961473 10223617 16200 :=
    block 9961473 10223617 16200 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row39 : Interval 10223617 10485761 16290 :=
    block 10223617 10485761 16290 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row40 : Interval 10485761 10747905 16260 :=
    block 10485761 10747905 16260 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row41 : Interval 10747905 11010049 16152 :=
    block 10747905 11010049 16152 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row42 : Interval 11010049 11272193 16159 :=
    block 11010049 11272193 16159 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row43 : Interval 11272193 11534337 16114 :=
    block 11272193 11534337 16114 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row44 : Interval 11534337 11796481 16148 :=
    block 11534337 11796481 16148 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row45 : Interval 11796481 12058625 16103 :=
    block 11796481 12058625 16103 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row46 : Interval 12058625 12320769 16086 :=
    block 12058625 12320769 16086 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row47 : Interval 12320769 12582913 16011 :=
    block 12320769 12582913 16011 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row48 : Interval 12582913 12845057 16096 :=
    block 12582913 12845057 16096 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row49 : Interval 12845057 13107201 15887 :=
    block 12845057 13107201 15887 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row50 : Interval 13107201 13369345 16003 :=
    block 13107201 13369345 16003 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row51 : Interval 13369345 13631489 15907 :=
    block 13369345 13631489 15907 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row52 : Interval 13631489 13893633 16006 :=
    block 13631489 13893633 16006 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row53 : Interval 13893633 14155777 15904 :=
    block 13893633 14155777 15904 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row54 : Interval 14155777 14417921 15960 :=
    block 14155777 14417921 15960 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row55 : Interval 14417921 14680065 15839 :=
    block 14417921 14680065 15839 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row56 : Interval 14680065 14942209 15879 :=
    block 14680065 14942209 15879 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row57 : Interval 14942209 15204353 15799 :=
    block 14942209 15204353 15799 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row58 : Interval 15204353 15466497 15811 :=
    block 15204353 15466497 15811 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row59 : Interval 15466497 15728641 15893 :=
    block 15466497 15728641 15893 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row60 : Interval 15728641 15990785 15834 :=
    block 15728641 15990785 15834 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row61 : Interval 15990785 16252929 15757 :=
    block 15990785 16252929 15757 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row62 : Interval 16252929 16515073 15777 :=
    block 16252929 16515073 15777 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row63 : Interval 16515073 16777217 15770 :=
    block 16515073 16777217 15770 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row64 : Interval 16777217 17039361 15834 :=
    block 16777217 17039361 15834 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row65 : Interval 17039361 17301505 15671 :=
    block 17039361 17301505 15671 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row66 : Interval 17301505 17563649 15833 :=
    block 17301505 17563649 15833 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row67 : Interval 17563649 17825793 15670 :=
    block 17563649 17825793 15670 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row68 : Interval 17825793 18087937 15653 :=
    block 17825793 18087937 15653 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row69 : Interval 18087937 18350081 15735 :=
    block 18087937 18350081 15735 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row70 : Interval 18350081 18612225 15617 :=
    block 18350081 18612225 15617 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row71 : Interval 18612225 18874369 15685 :=
    block 18612225 18874369 15685 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row72 : Interval 18874369 19136513 15604 :=
    block 18874369 19136513 15604 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row73 : Interval 19136513 19398657 15625 :=
    block 19136513 19398657 15625 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row74 : Interval 19398657 19660801 15545 :=
    block 19398657 19660801 15545 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row75 : Interval 19660801 19922945 15668 :=
    block 19660801 19922945 15668 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row76 : Interval 19922945 20185089 15640 :=
    block 19922945 20185089 15640 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row77 : Interval 20185089 20447233 15455 :=
    block 20185089 20447233 15455 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row78 : Interval 20447233 20709377 15640 :=
    block 20447233 20709377 15640 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row79 : Interval 20709377 20971521 15484 :=
    block 20709377 20971521 15484 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row80 : Interval 20971521 21233665 15526 :=
    block 20971521 21233665 15526 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row81 : Interval 21233665 21495809 15626 :=
    block 21233665 21495809 15626 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row82 : Interval 21495809 21757953 15491 :=
    block 21495809 21757953 15491 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row83 : Interval 21757953 22020097 15566 :=
    block 21757953 22020097 15566 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row84 : Interval 22020097 22282241 15400 :=
    block 22020097 22282241 15400 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row85 : Interval 22282241 22544385 15445 :=
    block 22282241 22544385 15445 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row86 : Interval 22544385 22806529 15501 :=
    block 22544385 22806529 15501 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row87 : Interval 22806529 23068673 15528 :=
    block 22806529 23068673 15528 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row88 : Interval 23068673 23330817 15459 :=
    block 23068673 23330817 15459 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row89 : Interval 23330817 23592961 15401 :=
    block 23330817 23592961 15401 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row90 : Interval 23592961 23855105 15378 :=
    block 23592961 23855105 15378 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row91 : Interval 23855105 24117249 15471 :=
    block 23855105 24117249 15471 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row92 : Interval 24117249 24379393 15475 :=
    block 24117249 24379393 15475 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row93 : Interval 24379393 24641537 15381 :=
    block 24379393 24641537 15381 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row94 : Interval 24641537 24903681 15426 :=
    block 24641537 24903681 15426 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row95 : Interval 24903681 25165825 15357 :=
    block 24903681 25165825 15357 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row96 : Interval 25165825 25427969 15262 :=
    block 25165825 25427969 15262 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row97 : Interval 25427969 25690113 15387 :=
    block 25427969 25690113 15387 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row98 : Interval 25690113 25952257 15411 :=
    block 25690113 25952257 15411 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row99 : Interval 25952257 26214401 15333 :=
    block 25952257 26214401 15333 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row100 : Interval 26214401 26476545 15368 :=
    block 26214401 26476545 15368 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row101 : Interval 26476545 26738689 15354 :=
    block 26476545 26738689 15354 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row102 : Interval 26738689 27000833 15339 :=
    block 26738689 27000833 15339 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row103 : Interval 27000833 27262977 15301 :=
    block 27000833 27262977 15301 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row104 : Interval 27262977 27525121 15285 :=
    block 27262977 27525121 15285 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row105 : Interval 27525121 27787265 15339 :=
    block 27525121 27787265 15339 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row106 : Interval 27787265 28049409 15325 :=
    block 27787265 28049409 15325 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row107 : Interval 28049409 28311553 15286 :=
    block 28049409 28311553 15286 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row108 : Interval 28311553 28573697 15246 :=
    block 28311553 28573697 15246 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row109 : Interval 28573697 28835841 15211 :=
    block 28573697 28835841 15211 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row110 : Interval 28835841 29097985 15244 :=
    block 28835841 29097985 15244 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row111 : Interval 29097985 29360129 15293 :=
    block 29097985 29360129 15293 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row112 : Interval 29360129 29622273 15183 :=
    block 29360129 29622273 15183 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row113 : Interval 29622273 29884417 15252 :=
    block 29622273 29884417 15252 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row114 : Interval 29884417 30146561 15364 :=
    block 29884417 30146561 15364 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row115 : Interval 30146561 30408705 15276 :=
    block 30146561 30408705 15276 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row116 : Interval 30408705 30670849 15236 :=
    block 30408705 30670849 15236 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row117 : Interval 30670849 30932993 15198 :=
    block 30670849 30932993 15198 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row118 : Interval 30932993 31195137 15050 :=
    block 30932993 31195137 15050 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row119 : Interval 31195137 31457281 15180 :=
    block 31195137 31457281 15180 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row120 : Interval 31457281 31719425 15159 :=
    block 31457281 31719425 15159 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row121 : Interval 31719425 31981569 15198 :=
    block 31719425 31981569 15198 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row122 : Interval 31981569 32243713 15149 :=
    block 31981569 32243713 15149 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row123 : Interval 32243713 32505857 15201 :=
    block 32243713 32505857 15201 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row124 : Interval 32505857 32768001 15167 :=
    block 32505857 32768001 15167 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row125 : Interval 32768001 33030145 15141 :=
    block 32768001 33030145 15141 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row126 : Interval 33030145 33292289 15161 :=
    block 33030145 33292289 15161 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row127 : Interval 33292289 33554433 15129 :=
    block 33292289 33554433 15129 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row128 : Interval 33554433 33816577 15154 :=
    block 33554433 33816577 15154 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row129 : Interval 33816577 34078721 15019 :=
    block 33816577 34078721 15019 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row130 : Interval 34078721 34340865 14997 :=
    block 34078721 34340865 14997 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row131 : Interval 34340865 34603009 15113 :=
    block 34340865 34603009 15113 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row132 : Interval 34603009 34865153 14998 :=
    block 34603009 34865153 14998 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row133 : Interval 34865153 35127297 15082 :=
    block 34865153 35127297 15082 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row134 : Interval 35127297 35389441 15116 :=
    block 35127297 35389441 15116 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row135 : Interval 35389441 35651585 15087 :=
    block 35389441 35651585 15087 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row136 : Interval 35651585 35913729 15024 :=
    block 35651585 35913729 15024 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row137 : Interval 35913729 36175873 15076 :=
    block 35913729 36175873 15076 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row138 : Interval 36175873 36438017 15098 :=
    block 36175873 36438017 15098 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row139 : Interval 36438017 36700161 15028 :=
    block 36438017 36700161 15028 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row140 : Interval 36700161 36962305 14952 :=
    block 36700161 36962305 14952 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row141 : Interval 36962305 37224449 15150 :=
    block 36962305 37224449 15150 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row142 : Interval 37224449 37486593 14991 :=
    block 37224449 37486593 14991 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row143 : Interval 37486593 37748737 15081 :=
    block 37486593 37748737 15081 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row144 : Interval 37748737 38010881 14947 :=
    block 37748737 38010881 14947 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row145 : Interval 38010881 38273025 15116 :=
    block 38010881 38273025 15116 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row146 : Interval 38273025 38535169 15041 :=
    block 38273025 38535169 15041 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row147 : Interval 38535169 38797313 15030 :=
    block 38535169 38797313 15030 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row148 : Interval 38797313 39059457 14997 :=
    block 38797313 39059457 14997 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row149 : Interval 39059457 39321601 15104 :=
    block 39059457 39321601 15104 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row150 : Interval 39321601 39583745 15005 :=
    block 39321601 39583745 15005 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row151 : Interval 39583745 39845889 15012 :=
    block 39583745 39845889 15012 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row152 : Interval 39845889 40108033 14908 :=
    block 39845889 40108033 14908 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row153 : Interval 40108033 40370177 15043 :=
    block 40108033 40370177 15043 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row154 : Interval 40370177 40632321 14867 :=
    block 40370177 40632321 14867 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row155 : Interval 40632321 40894465 15050 :=
    block 40632321 40894465 15050 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row156 : Interval 40894465 41156609 14935 :=
    block 40894465 41156609 14935 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row157 : Interval 41156609 41418753 14884 :=
    block 41156609 41418753 14884 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row158 : Interval 41418753 41680897 14876 :=
    block 41418753 41680897 14876 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row159 : Interval 41680897 41943041 14931 :=
    block 41680897 41943041 14931 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row160 : Interval 41943041 42205185 14935 :=
    block 41943041 42205185 14935 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row161 : Interval 42205185 42467329 14961 :=
    block 42205185 42467329 14961 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row162 : Interval 42467329 42729473 14913 :=
    block 42467329 42729473 14913 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row163 : Interval 42729473 42991617 14843 :=
    block 42729473 42991617 14843 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row164 : Interval 42991617 43253761 14913 :=
    block 42991617 43253761 14913 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row165 : Interval 43253761 43515905 14939 :=
    block 43253761 43515905 14939 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row166 : Interval 43515905 43778049 14839 :=
    block 43515905 43778049 14839 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row167 : Interval 43778049 44040193 14911 :=
    block 43778049 44040193 14911 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row168 : Interval 44040193 44302337 14898 :=
    block 44040193 44302337 14898 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row169 : Interval 44302337 44564481 14840 :=
    block 44302337 44564481 14840 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row170 : Interval 44564481 44826625 14962 :=
    block 44564481 44826625 14962 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row171 : Interval 44826625 45088769 14907 :=
    block 44826625 45088769 14907 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row172 : Interval 45088769 45350913 14938 :=
    block 45088769 45350913 14938 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row173 : Interval 45350913 45613057 14924 :=
    block 45350913 45613057 14924 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row174 : Interval 45613057 45875201 14850 :=
    block 45613057 45875201 14850 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row175 : Interval 45875201 46137345 14831 :=
    block 45875201 46137345 14831 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row176 : Interval 46137345 46399489 14820 :=
    block 46137345 46399489 14820 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row177 : Interval 46399489 46661633 14884 :=
    block 46399489 46661633 14884 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row178 : Interval 46661633 46923777 14862 :=
    block 46661633 46923777 14862 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row179 : Interval 46923777 47185921 14820 :=
    block 46923777 47185921 14820 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row180 : Interval 47185921 47448065 14792 :=
    block 47185921 47448065 14792 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row181 : Interval 47448065 47710209 14787 :=
    block 47448065 47710209 14787 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row182 : Interval 47710209 47972353 14848 :=
    block 47710209 47972353 14848 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row183 : Interval 47972353 48234497 14689 :=
    block 47972353 48234497 14689 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row184 : Interval 48234497 48496641 14841 :=
    block 48234497 48496641 14841 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row185 : Interval 48496641 48758785 14735 :=
    block 48496641 48758785 14735 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row186 : Interval 48758785 49020929 14835 :=
    block 48758785 49020929 14835 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row187 : Interval 49020929 49283073 14820 :=
    block 49020929 49283073 14820 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row188 : Interval 49283073 49545217 14872 :=
    block 49283073 49545217 14872 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row189 : Interval 49545217 49807361 14825 :=
    block 49545217 49807361 14825 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row190 : Interval 49807361 50069505 14770 :=
    block 49807361 50069505 14770 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row191 : Interval 50069505 50331649 14810 :=
    block 50069505 50331649 14810 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row192 : Interval 50331649 50593793 14807 :=
    block 50331649 50593793 14807 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row193 : Interval 50593793 50855937 14803 :=
    block 50593793 50855937 14803 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row194 : Interval 50855937 51118081 14703 :=
    block 50855937 51118081 14703 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row195 : Interval 51118081 51380225 14774 :=
    block 51118081 51380225 14774 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row196 : Interval 51380225 51642369 14771 :=
    block 51380225 51642369 14771 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row197 : Interval 51642369 51904513 14797 :=
    block 51642369 51904513 14797 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row198 : Interval 51904513 52166657 14716 :=
    block 51904513 52166657 14716 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row199 : Interval 52166657 52428801 14726 :=
    block 52166657 52428801 14726 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row200 : Interval 52428801 52690945 14747 :=
    block 52428801 52690945 14747 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row201 : Interval 52690945 52953089 14752 :=
    block 52690945 52953089 14752 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row202 : Interval 52953089 53215233 14733 :=
    block 52953089 53215233 14733 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row203 : Interval 53215233 53477377 14733 :=
    block 53215233 53477377 14733 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row204 : Interval 53477377 53739521 14685 :=
    block 53477377 53739521 14685 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row205 : Interval 53739521 54001665 14727 :=
    block 53739521 54001665 14727 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row206 : Interval 54001665 54263809 14656 :=
    block 54001665 54263809 14656 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row207 : Interval 54263809 54525953 14657 :=
    block 54263809 54525953 14657 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row208 : Interval 54525953 54788097 14744 :=
    block 54525953 54788097 14744 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row209 : Interval 54788097 55050241 14685 :=
    block 54788097 55050241 14685 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row210 : Interval 55050241 55312385 14718 :=
    block 55050241 55312385 14718 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row211 : Interval 55312385 55574529 14658 :=
    block 55312385 55574529 14658 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row212 : Interval 55574529 55836673 14777 :=
    block 55574529 55836673 14777 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row213 : Interval 55836673 56098817 14701 :=
    block 55836673 56098817 14701 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row214 : Interval 56098817 56360961 14744 :=
    block 56098817 56360961 14744 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row215 : Interval 56360961 56623105 14614 :=
    block 56360961 56623105 14614 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row216 : Interval 56623105 56885249 14739 :=
    block 56623105 56885249 14739 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row217 : Interval 56885249 57147393 14722 :=
    block 56885249 57147393 14722 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row218 : Interval 57147393 57409537 14749 :=
    block 57147393 57409537 14749 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row219 : Interval 57409537 57671681 14626 :=
    block 57409537 57671681 14626 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row220 : Interval 57671681 57933825 14591 :=
    block 57671681 57933825 14591 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row221 : Interval 57933825 58195969 14633 :=
    block 57933825 58195969 14633 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row222 : Interval 58195969 58458113 14669 :=
    block 58195969 58458113 14669 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row223 : Interval 58458113 58720257 14682 :=
    block 58458113 58720257 14682 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row224 : Interval 58720257 58982401 14695 :=
    block 58720257 58982401 14695 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row225 : Interval 58982401 59244545 14567 :=
    block 58982401 59244545 14567 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row226 : Interval 59244545 59506689 14620 :=
    block 59244545 59506689 14620 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row227 : Interval 59506689 59768833 14651 :=
    block 59506689 59768833 14651 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row228 : Interval 59768833 60030977 14650 :=
    block 59768833 60030977 14650 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row229 : Interval 60030977 60293121 14599 :=
    block 60030977 60293121 14599 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row230 : Interval 60293121 60555265 14659 :=
    block 60293121 60555265 14659 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row231 : Interval 60555265 60817409 14696 :=
    block 60555265 60817409 14696 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row232 : Interval 60817409 61079553 14673 :=
    block 60817409 61079553 14673 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row233 : Interval 61079553 61341697 14476 :=
    block 61079553 61341697 14476 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row234 : Interval 61341697 61603841 14569 :=
    block 61341697 61603841 14569 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row235 : Interval 61603841 61865985 14624 :=
    block 61603841 61865985 14624 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row236 : Interval 61865985 62128129 14655 :=
    block 61865985 62128129 14655 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row237 : Interval 62128129 62390273 14608 :=
    block 62128129 62390273 14608 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row238 : Interval 62390273 62652417 14506 :=
    block 62390273 62652417 14506 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row239 : Interval 62652417 62914561 14676 :=
    block 62652417 62914561 14676 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row240 : Interval 62914561 63176705 14551 :=
    block 62914561 63176705 14551 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row241 : Interval 63176705 63438849 14627 :=
    block 63176705 63438849 14627 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row242 : Interval 63438849 63700993 14588 :=
    block 63438849 63700993 14588 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row243 : Interval 63700993 63963137 14696 :=
    block 63700993 63963137 14696 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row244 : Interval 63963137 64225281 14578 :=
    block 63963137 64225281 14578 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row245 : Interval 64225281 64487425 14560 :=
    block 64225281 64487425 14560 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row246 : Interval 64487425 64749569 14470 :=
    block 64487425 64749569 14470 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row247 : Interval 64749569 65011713 14547 :=
    block 64749569 65011713 14547 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row248 : Interval 65011713 65273857 14535 :=
    block 65011713 65273857 14535 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row249 : Interval 65273857 65536001 14636 :=
    block 65273857 65536001 14636 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row250 : Interval 65536001 65798145 14469 :=
    block 65536001 65798145 14469 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row251 : Interval 65798145 66060289 14674 :=
    block 65798145 66060289 14674 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row252 : Interval 66060289 66322433 14639 :=
    block 66060289 66322433 14639 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row253 : Interval 66322433 66584577 14550 :=
    block 66322433 66584577 14550 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row254 : Interval 66584577 66846721 14538 :=
    block 66584577 66846721 14538 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row255 : Interval 66846721 67108865 14573 :=
    block 66846721 67108865 14573 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row256 : Interval 67108865 67371009 14570 :=
    block 67108865 67371009 14570 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row257 : Interval 67371009 67633153 14563 :=
    block 67371009 67633153 14563 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row258 : Interval 67633153 67895297 14560 :=
    block 67633153 67895297 14560 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row259 : Interval 67895297 68157441 14541 :=
    block 67895297 68157441 14541 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row260 : Interval 68157441 68419585 14524 :=
    block 68157441 68419585 14524 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row261 : Interval 68419585 68681729 14494 :=
    block 68419585 68681729 14494 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row262 : Interval 68681729 68943873 14468 :=
    block 68681729 68943873 14468 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row263 : Interval 68943873 69206017 14514 :=
    block 68943873 69206017 14514 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row264 : Interval 69206017 69468161 14582 :=
    block 69206017 69468161 14582 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row265 : Interval 69468161 69730305 14577 :=
    block 69468161 69730305 14577 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row266 : Interval 69730305 69992449 14419 :=
    block 69730305 69992449 14419 18 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row267 : Interval 69992449 70057985 3646 :=
    block 69992449 70057985 3646 16 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row268 : Interval 70057985 70090753 1792 :=
    block 70057985 70090753 1792 15 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row269 : Interval 70090753 70107137 932 :=
    block 70090753 70107137 932 14 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row270 : Interval 70107137 70115329 442 :=
    block 70107137 70115329 442 13 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row271 : Interval 70115329 70116353 54 :=
    block 70115329 70116353 54 10 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row272 : Interval 70116353 70116609 10 :=
    block 70116353 70116609 10 8 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row273 : Interval 70116609 70116673 4 :=
    block 70116609 70116673 4 6 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row274 : Interval 70116673 70116677 0 :=
    block 70116673 70116677 0 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row275 : Interval 70116677 70116679 1 :=
    block 70116677 70116679 1 1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row276 : Interval 70116679 70117191 33 :=
    block 70116679 70117191 33 9 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row277 : Interval 70117191 70117447 13 :=
    block 70117191 70117447 13 8 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row278 : Interval 70117447 70117575 5 :=
    block 70117447 70117575 5 7 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row279 : Interval 70117575 70117639 5 :=
    block 70117575 70117639 5 6 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row280 : Interval 70117639 70117671 1 :=
    block 70117639 70117671 1 5 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row281 : Interval 70117671 70117687 1 :=
    block 70117671 70117687 1 4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row282 : Interval 70117687 70117695 2 :=
    block 70117687 70117695 2 3 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have row283 : Interval 70117695 70117699 0 :=
    block 70117695 70117699 0 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have start : Nat.count Nat.Prime 1 = 0 := by decide
  have h : Interval 1 70116679 4124502 := (@join 1 36175873 2214355 70116679 1910147 (@join 1 18087937 1156532 36175873 1057823 (@join 1 8912897 597016 18087937 559516 (@join 1 4456449 313085 8912897 283931 (@join 1 2097153 155611 4456449 157474 (@join 1 1048577 82025 2097153 73586 (@join 1 524289 43390 1048577 38635 (@join 1 262145 23000 524289 20390 row0 row1) (@join 524289 786433 19556 1048577 19079 row2 row3)) (@join 1048577 1572865 37243 2097153 36343 (@join 1048577 1310721 18761 1572865 18482 row4 row5) (@join 1572865 1835009 18256 2097153 18087 row6 row7))) (@join 2097153 3145729 70938 4456449 86536 (@join 2097153 2621441 35697 3145729 35241 (@join 2097153 2359297 17903 2621441 17794 row8 row9) (@join 2621441 2883585 17706 3145729 17535 row10 row11)) (@join 3145729 3670017 34829 4456449 51707 (@join 3145729 3407873 17520 3670017 17309 row12 row13) (@join 3670017 3932161 17359 4456449 34348 row14 (@join 3932161 4194305 17210 4456449 17138 row15 row16))))) (@join 4456449 6553601 135097 8912897 148834 (@join 4456449 5505025 68028 6553601 67069 (@join 4456449 4980737 34174 5505025 33854 (@join 4456449 4718593 17092 4980737 17082 row17 row18) (@join 4980737 5242881 16936 5505025 16918 row19 row20)) (@join 5505025 6029313 33658 6553601 33411 (@join 5505025 5767169 16793 6029313 16865 row21 row22) (@join 6029313 6291457 16731 6553601 16680 row23 row24))) (@join 6553601 7602177 66523 8912897 82311 (@join 6553601 7077889 33433 7602177 33090 (@join 6553601 6815745 16699 7077889 16734 row25 row26) (@join 7077889 7340033 16562 7602177 16528 row27 row28)) (@join 7602177 8126465 33007 8912897 49304 (@join 7602177 7864321 16547 8126465 16460 row29 row30) (@join 8126465 8388609 16451 8912897 32853 row31 (@join 8388609 8650753 16456 8912897 16397 row32 row33)))))) (@join 8912897 13369345 274719 18087937 284797 (@join 8912897 11010049 130112 13369345 144607 (@join 8912897 9961473 65210 11010049 64902 (@join 8912897 9437185 32670 9961473 32540 (@join 8912897 9175041 16318 9437185 16352 row34 row35) (@join 9437185 9699329 16319 9961473 16221 row36 row37)) (@join 9961473 10485761 32490 11010049 32412 (@join 9961473 10223617 16200 10485761 16290 row38 row39) (@join 10485761 10747905 16260 11010049 16152 row40 row41))) (@join 11010049 12058625 64524 13369345 80083 (@join 11010049 11534337 32273 12058625 32251 (@join 11010049 11272193 16159 11534337 16114 row42 row43) (@join 11534337 11796481 16148 12058625 16103 row44 row45)) (@join 12058625 12582913 32097 13369345 47986 (@join 12058625 12320769 16086 12582913 16011 row46 row47) (@join 12582913 12845057 16096 13369345 31890 row48 (@join 12845057 13107201 15887 13369345 16003 row49 row50))))) (@join 13369345 15728641 142998 18087937 141799 (@join 13369345 14417921 63777 15728641 79221 (@join 13369345 13893633 31913 14417921 31864 (@join 13369345 13631489 15907 13893633 16006 row51 row52) (@join 13893633 14155777 15904 14417921 15960 row53 row54)) (@join 14417921 14942209 31718 15728641 47503 (@join 14417921 14680065 15839 14942209 15879 row55 row56) (@join 14942209 15204353 15799 15728641 31704 row57 (@join 15204353 15466497 15811 15728641 15893 row58 row59)))) (@join 15728641 16777217 63138 18087937 78661 (@join 15728641 16252929 31591 16777217 31547 (@join 15728641 15990785 15834 16252929 15757 row60 row61) (@join 16252929 16515073 15777 16777217 15770 row62 row63)) (@join 16777217 17301505 31505 18087937 47156 (@join 16777217 17039361 15834 17301505 15671 row64 row65) (@join 17301505 17563649 15833 18087937 31323 row66 (@join 17563649 17825793 15670 18087937 15653 row67 row68))))))) (@join 18087937 27000833 526583 36175873 531240 (@join 18087937 22544385 264752 27000833 261831 (@join 18087937 20185089 125119 22544385 139633 (@join 18087937 19136513 62641 20185089 62478 (@join 18087937 18612225 31352 19136513 31289 (@join 18087937 18350081 15735 18612225 15617 row69 row70) (@join 18612225 18874369 15685 19136513 15604 row71 row72)) (@join 19136513 19660801 31170 20185089 31308 (@join 19136513 19398657 15625 19660801 15545 row73 row74) (@join 19660801 19922945 15668 20185089 15640 row75 row76))) (@join 20185089 21233665 62105 22544385 77528 (@join 20185089 20709377 31095 21233665 31010 (@join 20185089 20447233 15455 20709377 15640 row77 row78) (@join 20709377 20971521 15484 21233665 15526 row79 row80)) (@join 21233665 21757953 31117 22544385 46411 (@join 21233665 21495809 15626 21757953 15491 row81 row82) (@join 21757953 22020097 15566 22544385 30845 row83 (@join 22020097 22282241 15400 22544385 15445 row84 row85))))) (@join 22544385 24641537 123594 27000833 138237 (@join 22544385 23592961 61889 24641537 61705 (@join 22544385 23068673 31029 23592961 30860 (@join 22544385 22806529 15501 23068673 15528 row86 row87) (@join 23068673 23330817 15459 23592961 15401 row88 row89)) (@join 23592961 24117249 30849 24641537 30856 (@join 23592961 23855105 15378 24117249 15471 row90 row91) (@join 24117249 24379393 15475 24641537 15381 row92 row93))) (@join 24641537 25690113 61432 27000833 76805 (@join 24641537 25165825 30783 25690113 30649 (@join 24641537 24903681 15426 25165825 15357 row94 row95) (@join 25165825 25427969 15262 25690113 15387 row96 row97)) (@join 25690113 26214401 30744 27000833 46061 (@join 25690113 25952257 15411 26214401 15333 row98 row99) (@join 26214401 26476545 15368 27000833 30693 row100 (@join 26476545 26738689 15354 27000833 15339 row101 row102)))))) (@join 27000833 31457281 259269 36175873 271971 (@join 27000833 29097985 122237 31457281 137032 (@join 27000833 28049409 61250 29097985 60987 (@join 27000833 27525121 30586 28049409 30664 (@join 27000833 27262977 15301 27525121 15285 row103 row104) (@join 27525121 27787265 15339 28049409 15325 row105 row106)) (@join 28049409 28573697 30532 29097985 30455 (@join 28049409 28311553 15286 28573697 15246 row107 row108) (@join 28573697 28835841 15211 29097985 15244 row109 row110))) (@join 29097985 30146561 61092 31457281 75940 (@join 29097985 29622273 30476 30146561 30616 (@join 29097985 29360129 15293 29622273 15183 row111 row112) (@join 29622273 29884417 15252 30146561 15364 row113 row114)) (@join 30146561 30670849 30512 31457281 45428 (@join 30146561 30408705 15276 30670849 15236 row115 row116) (@join 30670849 30932993 15198 31457281 30230 row117 (@join 30932993 31195137 15050 31457281 15180 row118 row119))))) (@join 31457281 33816577 136459 36175873 135512 (@join 31457281 32505857 60707 33816577 75752 (@join 31457281 31981569 30357 32505857 30350 (@join 31457281 31719425 15159 31981569 15198 row120 row121) (@join 31981569 32243713 15149 32505857 15201 row122 row123)) (@join 32505857 33030145 30308 33816577 45444 (@join 32505857 32768001 15167 33030145 15141 row124 row125) (@join 33030145 33292289 15161 33816577 30283 row126 (@join 33292289 33554433 15129 33816577 15154 row127 row128)))) (@join 33816577 34865153 60127 36175873 75385 (@join 33816577 34340865 30016 34865153 30111 (@join 33816577 34078721 15019 34340865 14997 row129 row130) (@join 34340865 34603009 15113 34865153 14998 row131 row132)) (@join 34865153 35389441 30198 36175873 45187 (@join 34865153 35127297 15082 35389441 15116 row133 row134) (@join 35389441 35651585 15087 36175873 30100 row135 (@join 35651585 35913729 15024 36175873 15076 row136 row137)))))))) (@join 36175873 54263809 1026590 70116679 883557 (@join 36175873 45088769 508907 54263809 517683 (@join 36175873 40632321 255370 45088769 253537 (@join 36175873 38273025 120363 40632321 135007 (@join 36175873 37224449 60228 38273025 60135 (@join 36175873 36700161 30126 37224449 30102 (@join 36175873 36438017 15098 36700161 15028 row138 row139) (@join 36700161 36962305 14952 37224449 15150 row140 row141)) (@join 37224449 37748737 30072 38273025 30063 (@join 37224449 37486593 14991 37748737 15081 row142 row143) (@join 37748737 38010881 14947 38273025 15116 row144 row145))) (@join 38273025 39321601 60172 40632321 74835 (@join 38273025 38797313 30071 39321601 30101 (@join 38273025 38535169 15041 38797313 15030 row146 row147) (@join 38797313 39059457 14997 39321601 15104 row148 row149)) (@join 39321601 39845889 30017 40632321 44818 (@join 39321601 39583745 15005 39845889 15012 row150 row151) (@join 39845889 40108033 14908 40632321 29910 row152 (@join 40108033 40370177 15043 40632321 14867 row153 row154))))) (@join 40632321 42729473 119485 45088769 134052 (@join 40632321 41680897 59745 42729473 59740 (@join 40632321 41156609 29985 41680897 29760 (@join 40632321 40894465 15050 41156609 14935 row155 row156) (@join 41156609 41418753 14884 41680897 14876 row157 row158)) (@join 41680897 42205185 29866 42729473 29874 (@join 41680897 41943041 14931 42205185 14935 row159 row160) (@join 42205185 42467329 14961 42729473 14913 row161 row162))) (@join 42729473 43778049 59534 45088769 74518 (@join 42729473 43253761 29756 43778049 29778 (@join 42729473 42991617 14843 43253761 14913 row163 row164) (@join 43253761 43515905 14939 43778049 14839 row165 row166)) (@join 43778049 44302337 29809 45088769 44709 (@join 43778049 44040193 14911 44302337 14898 row167 row168) (@join 44302337 44564481 14840 45088769 29869 row169 (@join 44564481 44826625 14962 45088769 14907 row170 row171)))))) (@join 45088769 49545217 252148 54263809 265535 (@join 45088769 47185921 118929 49545217 133219 (@join 45088769 46137345 59543 47185921 59386 (@join 45088769 45613057 29862 46137345 29681 (@join 45088769 45350913 14938 45613057 14924 row172 row173) (@join 45613057 45875201 14850 46137345 14831 row174 row175)) (@join 46137345 46661633 29704 47185921 29682 (@join 46137345 46399489 14820 46661633 14884 row176 row177) (@join 46661633 46923777 14862 47185921 14820 row178 row179))) (@join 47185921 48234497 59116 49545217 74103 (@join 47185921 47710209 29579 48234497 29537 (@join 47185921 47448065 14792 47710209 14787 row180 row181) (@join 47710209 47972353 14848 48234497 14689 row182 row183)) (@join 48234497 48758785 29576 49545217 44527 (@join 48234497 48496641 14841 48758785 14735 row184 row185) (@join 48758785 49020929 14835 49545217 29692 row186 (@join 49020929 49283073 14820 49545217 14872 row187 row188))))) (@join 49545217 51904513 133060 54263809 132475 (@join 49545217 50593793 59212 51904513 73848 (@join 49545217 50069505 29595 50593793 29617 (@join 49545217 49807361 14825 50069505 14770 row189 row190) (@join 50069505 50331649 14810 50593793 14807 row191 row192)) (@join 50593793 51118081 29506 51904513 44342 (@join 50593793 50855937 14803 51118081 14703 row193 row194) (@join 51118081 51380225 14774 51904513 29568 row195 (@join 51380225 51642369 14771 51904513 14797 row196 row197)))) (@join 51904513 52953089 58941 54263809 73534 (@join 51904513 52428801 29442 52953089 29499 (@join 51904513 52166657 14716 52428801 14726 row198 row199) (@join 52428801 52690945 14747 52953089 14752 row200 row201)) (@join 52953089 53477377 29466 54263809 44068 (@join 52953089 53215233 14733 53477377 14733 row202 row203) (@join 53477377 53739521 14685 54263809 29383 row204 (@join 53739521 54001665 14727 54263809 14656 row205 row206))))))) (@join 54263809 63176705 498184 70116679 385373 (@join 54263809 58720257 249709 63176705 248475 (@join 54263809 56360961 117684 58720257 132025 (@join 54263809 55312385 58804 56360961 58880 (@join 54263809 54788097 29401 55312385 29403 (@join 54263809 54525953 14657 54788097 14744 row207 row208) (@join 54788097 55050241 14685 55312385 14718 row209 row210)) (@join 55312385 55836673 29435 56360961 29445 (@join 55312385 55574529 14658 55836673 14777 row211 row212) (@join 55836673 56098817 14701 56360961 14744 row213 row214))) (@join 56360961 57409537 58824 58720257 73201 (@join 56360961 56885249 29353 57409537 29471 (@join 56360961 56623105 14614 56885249 14739 row215 row216) (@join 56885249 57147393 14722 57409537 14749 row217 row218)) (@join 57409537 57933825 29217 58720257 43984 (@join 57409537 57671681 14626 57933825 14591 row219 row220) (@join 57933825 58195969 14633 58720257 29351 row221 (@join 58195969 58458113 14669 58720257 14682 row222 row223))))) (@join 58720257 60817409 117137 63176705 131338 (@join 58720257 59768833 58533 60817409 58604 (@join 58720257 59244545 29262 59768833 29271 (@join 58720257 58982401 14695 59244545 14567 row224 row225) (@join 59244545 59506689 14620 59768833 14651 row226 row227)) (@join 59768833 60293121 29249 60817409 29355 (@join 59768833 60030977 14650 60293121 14599 row228 row229) (@join 60293121 60555265 14659 60817409 14696 row230 row231))) (@join 60817409 61865985 58342 63176705 72996 (@join 60817409 61341697 29149 61865985 29193 (@join 60817409 61079553 14673 61341697 14476 row232 row233) (@join 61341697 61603841 14569 61865985 14624 row234 row235)) (@join 61865985 62390273 29263 63176705 43733 (@join 61865985 62128129 14655 62390273 14608 row236 row237) (@join 62390273 62652417 14506 63176705 29227 row238 (@join 62652417 62914561 14676 63176705 14551 row239 row240)))))) (@join 63176705 67633153 247813 70116679 137560 (@join 63176705 65273857 116601 67633153 131212 (@join 63176705 64225281 58489 65273857 58112 (@join 63176705 63700993 29215 64225281 29274 (@join 63176705 63438849 14627 63700993 14588 row241 row242) (@join 63700993 63963137 14696 64225281 14578 row243 row244)) (@join 64225281 64749569 29030 65273857 29082 (@join 64225281 64487425 14560 64749569 14470 row245 row246) (@join 64749569 65011713 14547 65273857 14535 row247 row248))) (@join 65273857 66322433 58418 67633153 72794 (@join 65273857 65798145 29105 66322433 29313 (@join 65273857 65536001 14636 65798145 14469 row249 row250) (@join 65798145 66060289 14674 66322433 14639 row251 row252)) (@join 66322433 66846721 29088 67633153 43706 (@join 66322433 66584577 14550 66846721 14538 row253 row254) (@join 66846721 67108865 14573 67633153 29133 row255 (@join 67108865 67371009 14570 67633153 14563 row256 row257))))) (@join 67633153 69992449 130679 70116679 6881 (@join 67633153 68681729 58119 69992449 72560 (@join 67633153 68157441 29101 68681729 29018 (@join 67633153 67895297 14560 68157441 14541 row258 row259) (@join 68157441 68419585 14524 68681729 14494 row260 row261)) (@join 68681729 69206017 28982 69992449 43578 (@join 68681729 68943873 14468 69206017 14514 row262 row263) (@join 69206017 69468161 14582 69992449 28996 row264 (@join 69468161 69730305 14577 69992449 14419 row265 row266)))) (@join 69992449 70115329 6812 70116679 69 (@join 69992449 70090753 5438 70115329 1374 (@join 69992449 70057985 3646 70090753 1792 row267 row268) (@join 70090753 70107137 932 70115329 442 row269 row270)) (@join 70115329 70116609 64 70116679 5 (@join 70115329 70116353 54 70116609 10 row271 row272) (@join 70116609 70116673 4 70116679 1 row273 (@join 70116673 70116677 0 70116679 1 row274 row275)))))))))
  have tail : Interval 70116679 70117699 60 := (@join 70116679 70117639 56 70117699 4 (@join 70116679 70117447 46 70117639 10 (@join 70116679 70117191 33 70117447 13 row276 row277) (@join 70117447 70117575 5 70117639 5 row278 row279)) (@join 70117639 70117687 2 70117699 2 (@join 70117639 70117671 1 70117687 1 row280 row281) (@join 70117687 70117695 2 70117699 0 row282 row283)))
  have h₁ := h.count_eq.trans (congrArg (· + 4124502) start)
  exact ⟨h₁, tail.count_eq.trans (congrArg (· + 60) h₁)⟩

end A263Sieve

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263427.main) :=
  A263Final.disproof_of_counts A263Sieve.counts.1 A263Sieve.counts.2
