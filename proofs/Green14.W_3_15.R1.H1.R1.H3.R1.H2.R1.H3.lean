import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
Finite certificate for the blue-midpoint, first-red-at-121 case of W(3,15).
The propagation lemmas adapt the merged first-red-at-122 proof. A packed
decision tree partitions 112,207 frontier states into 845 groups. Balanced
lane compaction removes closed branches between automatic splitting stages;
each group uses a checked propagation schedule. All finite computations are
verified by the Lean kernel, with at most 512 packed lanes at each split.
-/

namespace OMA.W315RedEndpoint121H3

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (448 * 2 ^ (n + 1)) = 2 ^ (448 * 2 ^ n) * 2 ^ (448 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 448 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 448 n = 448 * 2 ^ n := by
  change 448 <<< n = 448 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 448) : tiles n m < 2 ^ (448 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (448 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 448 * (2 ^ n * 2) = 448 * 2 ^ n + 448 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 448) (hj : j < 2 ^ n) (hx : x < 448) :
    Bit (tiles n m) (448 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 448 * j + x < 448 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 448 * 2 ^ n ≤ 448 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (448 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 448 * j + x - 448 * 2 ^ n = 448 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (448 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 448 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 448 := by
  change (1 <<< N) - 1 < 2 ^ 448
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 448 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (448 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 448 * j + x - k = 448 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 448 * (j' + 1) + x - k = 448 * j' + (448 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (448 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 216)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx

private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 216) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this

private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 216 := by omega
  have hd6 : 6 * d ≤ 216 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))

private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 216) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)

private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 216) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]

private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 216) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 216) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def oldForce15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (Nat.shiftRight b8 d7)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma bit_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
private lemma bit_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
private lemma bit_shr (a k i : Nat) : (Nat.shiftRight a k).testBit i = a.testBit (i+k) := by
  change (a >>> k).testBit i = _; simpa [Nat.add_comm] using Nat.testBit_shiftRight a k i

private lemma mask_land {x M : Nat} (h : Nat.land x M = x) (y : Nat) :
    Nat.land (Nat.land x y) M = Nat.land x y := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun v : Nat => v.testBit i) h
  simp only [bit_land] at hi ⊢
  cases hx : x.testBit i <;> cases hm : M.testBit i <;> simp_all
private lemma mask_lor {x y M : Nat} (hx : Nat.land x M = x) (hy : Nat.land y M = y) :
    Nat.land (Nat.lor x y) M = Nat.lor x y := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun v : Nat => v.testBit i) hx
  have hj := congrArg (fun v : Nat => v.testBit i) hy
  simp only [bit_land, bit_lor] at hi hj ⊢
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> cases hm : M.testBit i <;> simp_all
private lemma mask_R (M k x : Nat) : Nat.land (shR1 M k x) M = shR1 M k x := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [shR1, Nat.testBit_land, bit_land]
  cases hx : (x >>> k).testBit i <;> cases hm : M.testBit i <;> rfl
private lemma mask_L (M k x : Nat) : Nat.land (shL1 M k x) M = shL1 M k x := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [shL1, Nat.testBit_land, bit_land]
  cases hx : (x <<< k).testBit i <;> cases hm : M.testBit i <;> rfl
private lemma trim {x M : Nat} (h : Nat.land x M = x) (k y : Nat) :
    Nat.land x (shR1 M k y) = Nat.land x (Nat.shiftRight y k) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun v : Nat => v.testBit i) h
  simp only [shR1, bit_land, Nat.testBit_land] at hi ⊢
  cases hx : x.testBit i <;> cases hm : M.testBit i <;> simp_all

set_option maxHeartbeats 0 in
private theorem force15_eq (M d b : Nat) : oldForce15 M d b = force15 M d b := by
  let d2 := 2*d
  let d4 := 4*d
  let d6 := 6*d
  let d7 := 7*d
  let d8 := 8*d
  let o_b2 := Nat.land b (shR1 M d b)
  let o_b3 := Nat.land o_b2 (shR1 M d2 b)
  let o_b4 := Nat.land o_b2 (shR1 M d2 o_b2)
  let o_b7 := Nat.land o_b4 (shR1 M d4 o_b3)
  let o_b8 := Nat.land o_b4 (shR1 M d4 o_b4)
  let o_st15 := shR1 M d8 (shR1 M d6 M)
  let o_st7 := Nat.land o_st15 (shR1 M d7 o_b8)
  let o_st8 := shL1 M d7 (Nat.land o_st15 o_b7)
  let o_st4 := Nat.lor (Nat.lor (Nat.land o_st8 (shR1 M d4 o_b4)) (shL1 M d4 (Nat.land o_st8 o_b4)))
                     (Nat.land o_st7 (shR1 M d4 o_b3))
  let o_st3 := shL1 M d4 (Nat.land o_st7 o_b4)
  let o_st2 := Nat.lor (Nat.land o_st4 (shR1 M d2 o_b2)) (shL1 M d2 (Nat.land o_st4 o_b2))
  let o_f2 := Nat.lor (Nat.land o_st2 (shR1 M d b)) (shL1 M d (Nat.land o_st2 b))
  let o_f3 := Nat.lor (Nat.lor (Nat.land (Nat.land o_st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land o_st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land o_st3 b) (shR1 M d b)))
  let f_b2 := Nat.land b (shR1 M d b)
  let f_b3 := Nat.land f_b2 (Nat.shiftRight b d2)
  let f_b4 := Nat.land f_b2 (Nat.shiftRight f_b2 d2)
  let f_b7 := Nat.land f_b4 (Nat.shiftRight f_b3 d4)
  let f_b8 := Nat.land f_b4 (Nat.shiftRight f_b4 d4)
  let f_st15 := shR1 M d8 (shR1 M d6 M)
  let f_st7 := Nat.land f_st15 (Nat.shiftRight f_b8 d7)
  let f_st8 := shL1 M d7 (Nat.land f_st15 f_b7)
  let f_st4 := Nat.lor (Nat.lor (Nat.land f_st8 (Nat.shiftRight f_b4 d4)) (shL1 M d4 (Nat.land f_st8 f_b4)))
                     (Nat.land f_st7 (Nat.shiftRight f_b3 d4))
  let f_st3 := shL1 M d4 (Nat.land f_st7 f_b4)
  let f_st2 := Nat.lor (Nat.land f_st4 (Nat.shiftRight f_b2 d2)) (shL1 M d2 (Nat.land f_st4 f_b2))
  let f_f2 := Nat.lor (Nat.land f_st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land f_st2 b))
  let f_f3 := Nat.lor (Nat.lor (Nat.land (Nat.land f_st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land f_st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land f_st3 b) (shR1 M d b)))
  have m_b2 : Nat.land f_b2 M = f_b2 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [f_b2, shR1, bit_land, Nat.testBit_land]
    cases hx : b.testBit i <;> cases hy : (b >>> d).testBit i <;> cases hm : M.testBit i <;> rfl
  have m_b4 := mask_land m_b2 (Nat.shiftRight f_b2 d2)
  have m_st15 := mask_R M d8 (shR1 M d6 M)
  have m_st7 := mask_land m_st15 (Nat.shiftRight f_b8 d7)
  have m_st8 := mask_L M d7 (Nat.land f_st15 f_b7)
  have m_st4 := mask_lor (mask_lor (mask_land m_st8 (Nat.shiftRight f_b4 d4))
    (mask_L M d4 (Nat.land f_st8 f_b4))) (mask_land m_st7 (Nat.shiftRight f_b3 d4))
  have m_st3 := mask_L M d4 (Nat.land f_st7 f_b4)
  have m_st2 := mask_lor (mask_land m_st4 (Nat.shiftRight f_b2 d2))
    (mask_L M d2 (Nat.land f_st4 f_b2))
  have e_b3 : o_b3 = f_b3 := trim m_b2 d2 b
  have e_b4 : o_b4 = f_b4 := trim m_b2 d2 f_b2
  have e_b7 : o_b7 = f_b7 := by
    change Nat.land o_b4 (shR1 M d4 o_b3) = _
    rw [e_b4, e_b3]; exact trim m_b4 d4 f_b3
  have e_b8 : o_b8 = f_b8 := by
    change Nat.land o_b4 (shR1 M d4 o_b4) = _
    rw [e_b4]; exact trim m_b4 d4 f_b4
  have e_st7 : o_st7 = f_st7 := by
    change Nat.land f_st15 (shR1 M d7 o_b8) = _
    rw [e_b8]; exact trim m_st15 d7 f_b8
  have e_st8 : o_st8 = f_st8 := by
    change shL1 M d7 (Nat.land f_st15 o_b7) = _
    rw [e_b7]
  have e_st4 : o_st4 = f_st4 := by
    change Nat.lor (Nat.lor (Nat.land o_st8 (shR1 M d4 o_b4)) (shL1 M d4 (Nat.land o_st8 o_b4)))
      (Nat.land o_st7 (shR1 M d4 o_b3)) = _
    rw [e_st8, e_b4, e_st7, e_b3, trim m_st8, trim m_st7]
  have e_st3 : o_st3 = f_st3 := by
    change shL1 M d4 (Nat.land o_st7 o_b4) = _
    rw [e_st7, e_b4]
  have e_st2 : o_st2 = f_st2 := by
    change Nat.lor (Nat.land o_st4 (shR1 M d2 f_b2)) (shL1 M d2 (Nat.land o_st4 f_b2)) = _
    rw [e_st4, trim m_st4]
  have e_f2 : o_f2 = f_f2 := by
    change Nat.lor (Nat.land o_st2 (shR1 M d b)) (shL1 M d (Nat.land o_st2 b)) = _
    rw [e_st2, trim m_st2]
  have e_f3 : o_f3 = f_f3 := by
    change Nat.lor (Nat.lor (Nat.land (Nat.land o_st3 (shR1 M d b)) (shR1 M d2 b))
      (shL1 M d (Nat.land (Nat.land o_st3 b) (shR1 M d2 b))))
      (shL1 M d2 (Nat.land (Nat.land o_st3 b) (shR1 M d b))) = _
    rw [e_st3, trim m_st3, trim (mask_land m_st3 (Nat.shiftRight b d))]
  change Nat.lor o_f2 o_f3 = Nat.lor f_f2 f_f3
  rw [e_f2, e_f3]

private lemma oldForce15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (oldForce15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  rw [← force15_eq]
  exact oldForce15_sound hN hj hn hd hd' hmb fb

private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s =>
    let t := step M s
    if t = s then s else advance M n t

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (448 * 2 ^ g) ∧ s.2 < 2 ^ (448 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (448 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => by
    simp only [advance]
    split
    · exact hs
    · exact advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private def spread448 (m : Nat) : Nat :=
  let v := diffuse 8 m
  Nat.lor v (Nat.shiftRight v 192)

private lemma spread448_bit (m i : Nat) :
    Bit (spread448 m) i ↔ ∃ y < 448, Bit m (i+y) := by
  rw [spread448, bit_or, bit_down, diffuse_bit, diffuse_bit]
  have hpow : (2:Nat)^8 = 256 := by decide
  rw [hpow]
  constructor
  · rintro (⟨y,hy,h⟩ | ⟨y,hy,h⟩)
    · exact ⟨y,by omega,h⟩
    · exact ⟨192+y,by omega,by simpa [Nat.add_assoc] using h⟩
  · rintro ⟨y,hy,h⟩
    by_cases hlo : y<256
    · exact Or.inl ⟨y,hlo,h⟩
    · exact Or.inr ⟨y-192,by omega,by simpa [Nat.add_assoc, Nat.add_sub_of_le (by omega : 192≤y)] using h⟩

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (448 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (448 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (448 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (448 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (448 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (448 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (448 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (448 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (448 * 2 ^ n)) * 2 ^ (448 * 2 ^ n) := by
  set S := 448 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 448) (hx : x < 2 ^ (448 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 448 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (448 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 448 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (448 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 448 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 448 * j := Nat.mul_le_mul_left 448 (by omega)
      have hle : S ≤ 448 * j + y := by omega
      have hle2 : S ≤ 448 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 448 * j + y - S = 448 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 448 * j + z - S = 448 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (448 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 448 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (448 * j + x) ↔ Bit h (448 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 448 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (448 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (448 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 448 * 2 ^ n - 448 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 448 * j + x < S := by omega
      have h0ltS : 448 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (448 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (448 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (448 * j) ↔ Bit h1 (448 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 448 * j := Nat.mul_le_mul_left 448 (by omega)
      have hleS : S ≤ 448 * j + x := by omega
      have h0leS : S ≤ 448 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (448 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (448 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (448 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 448 * j + x - S = 448 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (448 * j) ↔ Bit h2 (448 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (448 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 448 * j - S = 448 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def priorityPool (g M pool : Nat) : Nat :=
  let preferred := Nat.land pool (tiles g 0xffffffffffffffffffffffff0000000000000000)
  let hasPreferred := Nat.land (diffuse 8 preferred) (tiles g 1)
  let fullPreferred := Nat.sub (Nat.shiftLeft hasPreferred 218) hasPreferred
  Nat.lor preferred (Nat.land pool (Nat.xor M fullPreferred))

private lemma priorityPool_sub {g M pool i : Nat} (h : Bit (priorityPool g M pool) i) :
    Bit pool i := by
  unfold priorityPool at h
  rcases bit_or.mp h with h | h
  · exact (bit_and.mp h).1
  · exact (bit_and.mp h).1


private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := priorityPool g M (gatherAcc (fun d => two15At M u s.2 d) 15 0)
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := priorityPool g M (gatherAcc (fun d => two15At M u s.2 d) 15 0)
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) (priorityPool_sub hk))
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (448 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := priorityPool g M (gatherAcc (fun d => two15At M u s.2 d) 15 0)
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (448 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (448 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) (priorityPool_sub h))
  have hp_lt : pool2 < 2 ^ (448 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (448 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (448 * j)
  · have hf_y : Bit full2 (448 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (448 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (448 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (448 * j + y) = true from hmy, show full2.testBit (448 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (448 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (448 * j + z) = true from hmz, show full2.testBit (448 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (448 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (448 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 448)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 448 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (448 * 2 ^ g)) (h2lt : s.2 < 2 ^ (448 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 448 * 2 ^ g
  have hoff : Nat.shiftLeft 448 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g)) < 2 ^ (448 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 448 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g)) < 2 ^ (448 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 448 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 448 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 448 * k := Nat.mul_le_mul_left 448 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 448 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 448 * k + x - off = 448 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 448 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 448 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 448 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (448 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 448 * (j + 2 ^ g) + x - off = 448 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 448 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (448 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 448 * (j + 2 ^ g) + x - off = 448 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def branchPositions : Nat := 0x2bb525263327b724b6b02fb2a22eafb4b3322dadaaa131ab3aaea634305bac393c7ea3366b84667c359c383e37429e3b88a8a4a7875d56a54764438e689a40614182803d657f4c834a987a9da063696055897b9194483f9692678b5e7d97445095529381629f59465f8a494e8d9958545a8f9b5c8c8551905345864f4d574b

private def readBranch (code : Nat) : Nat × Nat :=
  let tag := Nat.land (Nat.shiftRight code 1) 127
  if tag = 127 then
    (Nat.land (Nat.shiftRight code 8) 255, Nat.shiftRight code 16)
  else (Nat.land (Nat.shiftRight branchPositions (8 * tag)) 255, Nat.shiftRight code 8)

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := (readBranch code).1
      let bit := Nat.shiftLeft 1 p
      let l := collect h ((readBranch code).2) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 448 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := (readBranch code).1
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h ((readBranch code).2) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h ((readBranch code).2) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 448 * j + x < 448 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 448 * j + x < 448 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 448 * l.size ≤ 448 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 448 * (l.size + j) + x - 448 * l.size = 448 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 448 * l.size ≤ 448 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 448 * (l.size + j) + x - 448 * l.size = 448 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (448 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (448 * off))) (448 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 448 * (k + off) - 448 * off = 448 * k by rw [Nat.mul_add]; omega]

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


private lemma closed_to_H1 {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 121 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → 108 ≤ x.val ∧ x.val < 121)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro r hr108 hr121 hmid h3 h15
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h121 | h217
    · dsimp only at h121; subst h121; exact hr121
    · dsimp only at h217; subst h217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩
    dsimp only at hlo hhi
    simp only [c, show x < 217 by omega, dite_true]
    rcases Nat.eq_or_lt_of_le hlo with h108 | hgt
    · subst h108; exact hr108
    · exact hmid ⟨x, by omega⟩ hgt hhi

private def rootR : Nat := 0x2000000000000000000000002000000000000000000000000000000
private def rootB : Nat := 0x1fff000000000000000000000000000

private lemma b {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 121 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → 108 ≤ x.val ∧ x.val < 121 := by
  dsimp only [Bit]
  decide +kernel


private def runStages (N : Nat) : List Nat → Nat → (Nat × Nat) → Nat → ((Nat × Nat) × Nat)
  | [], _, s, active => (s, active)
  | rounds :: rest, g, s, active =>
    let M := tiles g (low N)
    let s' := advance (tiles (g + 1) (low N)) rounds (splitLanes g M s)
    let active' := Nat.lor active (Nat.shiftLeft active (Nat.shiftLeft 448 g))
    runStages N rest (g + 1) s' active'

private lemma runStages_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool}
    (hn : ¬ Goal N c) (rs : List Nat) :
    ∀ {g j s active}, j < 2 ^ g → StateOk N g j c s → Bit active (448 * j) →
    ∃ j', j' < 2 ^ (g + rs.length) ∧
      StateOk N (g + rs.length) j' c (runStages N rs g s active).1 ∧
      Bit (runStages N rs g s active).2 (448 * j') := by
  induction rs with
  | nil =>
    intro g j s active hj hs ha
    exact ⟨j, by simpa using hj, by simpa [runStages] using hs, by simpa [runStages] using ha⟩
  | cons rounds rest ih =>
    intro g j s active hj hs ha
    obtain ⟨j1, hj1eq, hj1g, hs1⟩ :=
      splitLanes_sound hN hj hs hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
    have hs2 := advance_sound hN hj1g hn rounds _ hs1
    have ha1 : Bit (Nat.lor active (Nat.shiftLeft active (Nat.shiftLeft 448 g))) (448 * j1) := by
      rw [tiles_shift_eq]
      exact active_step hj1eq ha
    obtain ⟨j2, hj2, hs2', ha2⟩ := ih hj1g hs2 ha1
    refine ⟨j2, ?_, ?_, ?_⟩
    · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hj2
    · simpa only [runStages, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hs2'
    · simpa only [runStages] using ha2

private def rejectK (N g initialRounds : Nat) (rs : List Nat) (height code : Nat)
    (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  let M := tiles g (low N)
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    let s0 := advance M initialRounds (Nat.land z.red M, Nat.land z.blue M)
    let active0 := Nat.land (tiles g 1) (low (448 * z.size))
    let result := runStages N rs g s0 active0
    let clashes := Nat.land (Nat.land result.1.1 result.1.2) (tiles (g + rs.length) (low N))
    Nat.beq (Nat.land (spread448 clashes) result.2) result.2
  else false

private lemma rejectK_sound {N : Nat} (hN : N ≤ 218) {g initialRounds height code : Nat}
    {rs : List Nat} {s : Nat × Nat} (hchk : rejectK N g initialRounds rs height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectK at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hchk
  rw [hle_b] at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j, hj, hfr, hfb⟩
  have hjz : j < z.size := hj
  have hjg : j < 2 ^ g := lt_of_lt_of_le hjz hz_le
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (448 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let initial : Nat × Nat := (Nat.land z.red M, Nat.land z.blue M)
  have hs_init : StateOk N g j c initial :=
    ⟨fact_and_left hfr, fact_and_left hfb, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
  let s0 := advance M initialRounds initial
  have hs0 : StateOk N g j c s0 := advance_sound hN hjg hn initialRounds initial hs_init
  let active0 := Nat.land (tiles g 1) (low (448 * z.size))
  have ha0 : Bit active0 (448 * j) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hjg (by decide : 0 < 448)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  let result := runStages N rs g s0 active0
  obtain ⟨j', hj', hs', ha'⟩ := runStages_sound hN hn rs hjg hs0 ha0
  rcases hs' with ⟨fr', fb', _, _, _, _⟩
  let clashes := Nat.land (Nat.land result.1.1 result.1.2) (tiles (g + rs.length) (low N))
  have heq : Nat.land (spread448 clashes) result.2 = result.2 := Nat.beq_eq.mp hchk
  have hdiff : Bit (spread448 clashes) (448 * j') := by
    rw [← heq] at ha'
    exact (bit_and.mp ha').1
  rcases (spread448_bit clashes (448 * j')).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 448 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + rs.length) (low_lt_512 hN) hj' hxpow).mp hxm)
  have hct : c x = true := fr' x hxN hxr
  have hcf : c x = false := fb' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma chkK (g initialRounds height code : Nat) (rs : List Nat) {s : Nat × Nat}
    (hk : rejectK 218 g initialRounds rs height code s = true) : ClosedState 218 s :=
  rejectK_sound (by decide) hk

private def compactLanes (N : Nat) : Nat → Nat → (Nat × Nat) → Block
  | 0, _, _ => ⟨0,0,0,0⟩
  | n+1, active, s =>
    let r := Nat.land s.1 (low N)
    let b := Nat.land s.2 (low N)
    let tail := compactLanes N n (active >>> 448) (s.1 >>> 448,s.2 >>> 448)
    if active.testBit 0 && Nat.beq (Nat.land r b) 0 then
      ⟨tail.size+1,joinBits 448 r tail.red,joinBits 448 b tail.blue,0⟩
    else tail

private lemma compactLanes_size (N n active : Nat) (s : Nat × Nat) :
    (compactLanes N n active s).size ≤ n := by
  induction n generalizing active s with
  | zero => simp [compactLanes]
  | succ n ih =>
    simp only [compactLanes]
    split
    · exact Nat.succ_le_succ (ih _ _)
    · exact Nat.le_trans (ih _ _) (Nat.le_succ n)

private lemma compactLanes_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ n active (s : Nat × Nat) j, j < n → Bit active (448*j) →
      Fact N c true j s.1 → Fact N c false j s.2 →
      ∃ k < (compactLanes N n active s).size,
        Fact N c true k (compactLanes N n active s).red ∧
        Fact N c false k (compactLanes N n active s).blue := by
  intro n
  induction n with
  | zero => intro active s j hj; omega
  | succ n ih =>
    intro active s j hj ha fr fb
    let r := Nat.land s.1 (low N)
    let b := Nat.land s.2 (low N)
    let tail := compactLanes N n (active >>> 448) (s.1 >>> 448,s.2 >>> 448)
    cases j with
    | zero =>
      have hz : Nat.land r b = 0 := by
        by_contra hne
        obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero hne
        have hrx : Bit r x := (bit_and.mp hx).1
        have hbx : Bit b x := (bit_and.mp hx).2
        have hxN : x < N := bit_low.mp (bit_and.mp hrx).2
        have htrue : c x = true := fr x hxN (by simpa [AtBit] using (bit_and.mp hrx).1)
        have hfalse : c x = false := fb x hxN (by simpa [AtBit] using (bit_and.mp hbx).1)
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
      have hkeep : (active.testBit 0 && Nat.beq (Nat.land r b) 0) = true := by
        rw [hz]
        simpa [Bit] using ha
      simp only [compactLanes, show (active.testBit 0 && Nat.beq (Nat.land (Nat.land s.1 (low N)) (Nat.land s.2 (low N))) 0) = true from hkeep, Bool.true_eq, ↓reduceIte]
      refine ⟨0,by omega,?_,?_⟩
      · intro x hx hb
        have hlt : 448*0+x < 448 := by omega
        have hr := (join_lo hlt).mp hb
        exact fr x hx (by simpa [AtBit] using (bit_and.mp hr).1)
      · intro x hx hb
        have hlt : 448*0+x < 448 := by omega
        have hb' := (join_lo hlt).mp hb
        exact fb x hx (by simpa [AtBit] using (bit_and.mp hb').1)
    | succ j =>
      have hj' : j < n := by omega
      have ha' : Bit (active >>> 448) (448*j) := by
        apply bit_down.mpr
        convert ha using 1 <;> congr 1 <;> omega
      have fr' : Fact N c true j (s.1 >>> 448) := by
        intro x hx hb
        apply fr x hx
        change Bit _ (448*(j+1)+x)
        have hh := bit_down.mp (show Bit _ (448*j+x) from hb)
        rwa [show 448*j+x+448 = 448*(j+1)+x by omega] at hh
      have fb' : Fact N c false j (s.2 >>> 448) := by
        intro x hx hb
        apply fb x hx
        change Bit _ (448*(j+1)+x)
        have hh := bit_down.mp (show Bit _ (448*j+x) from hb)
        rwa [show 448*j+x+448 = 448*(j+1)+x by omega] at hh
      obtain ⟨k,hk,hfr,hfb⟩ := ih (active >>> 448) (s.1 >>> 448,s.2 >>> 448) j hj' ha' fr' fb'
      simp only [compactLanes]
      split
      · refine ⟨k+1,by exact Nat.succ_lt_succ hk,?_,?_⟩
        · intro x hx hb
          have hle : 448 ≤ 448*(k+1)+x := by omega
          have hsub : 448*(k+1)+x-448 = 448*k+x := by omega
          apply hfr x hx
          have hh := (join_hi hle).mp hb
          rwa [hsub] at hh
        · intro x hx hb
          have hle : 448 ≤ 448*(k+1)+x := by omega
          have hsub : 448*(k+1)+x-448 = 448*k+x := by omega
          apply hfb x hx
          have hh := (join_hi hle).mp hb
          rwa [hsub] at hh
      · exact ⟨k,hk,hfr,hfb⟩
private def compactTree (N : Nat) : Nat → Nat → (Nat × Nat) → Block
  | 0, active, s =>
    if active.testBit 0 then ⟨1,Nat.land s.1 (low N),Nat.land s.2 (low N),0⟩
    else ⟨0,0,0,0⟩
  | g+1, active, s =>
    if active = 0 then ⟨0,0,0,0⟩ else
    let off := 448 * 2^g
    let cut := low off
    let l := compactTree N g (Nat.land active cut) (Nat.land s.1 cut,Nat.land s.2 cut)
    let r := compactTree N g (active >>> off) (s.1 >>> off,s.2 >>> off)
    ⟨l.size+r.size,joinBits (448*l.size) l.red r.red,
      joinBits (448*l.size) l.blue r.blue,0⟩

private lemma compactTree_size (N g active : Nat) (s : Nat × Nat) :
    (compactTree N g active s).size ≤ 2^g := by
  induction g generalizing active s with
  | zero => simp only [compactTree]; split <;> simp
  | succ g ih =>
    simp only [compactTree]
    split
    · exact Nat.zero_le _
    · have hl := ih (Nat.land active (low (448*2^g))) (Nat.land s.1 (low (448*2^g)),Nat.land s.2 (low (448*2^g)))
      have hr := ih (active >>> (448*2^g)) (s.1 >>> (448*2^g),s.2 >>> (448*2^g))
      rw [Nat.pow_succ]
      exact Nat.le_trans (Nat.add_le_add hl hr) (by omega)

private lemma compactTree_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ g active (s : Nat × Nat) j, j < 2^g → Bit active (448*j) →
      Fact N c true j s.1 → Fact N c false j s.2 →
      ∃ k < (compactTree N g active s).size,
        Fact N c true k (compactTree N g active s).red ∧
        Fact N c false k (compactTree N g active s).blue := by
  intro g
  induction g with
  | zero =>
    intro active s j hj ha fr fb
    have hj0 : j=0 := by simpa using hj
    subst j
    have ha0 : active.testBit 0 = true := by simpa [Bit] using ha
    simp only [compactTree,ha0,↓reduceIte]
    exact ⟨0,by decide,fact_and_left fr,fact_and_left fb⟩
  | succ g ih =>
    intro active s j hj ha fr fb
    have hne : active ≠ 0 := by
      intro hz; subst active; simpa [Bit] using ha
    simp only [compactTree,if_neg hne]
    let off := 448*2^g
    let cut := low off
    let l := compactTree N g (Nat.land active cut) (Nat.land s.1 cut,Nat.land s.2 cut)
    let r := compactTree N g (active >>> off) (s.1 >>> off,s.2 >>> off)
    by_cases hjlo : j < 2^g
    · have hal : Bit (Nat.land active cut) (448*j) :=
        bit_and.mpr ⟨ha,bit_low.mpr (by dsimp [cut,off]; omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ := ih (Nat.land active cut) (Nat.land s.1 cut,Nat.land s.2 cut) j hjlo hal (fact_and_left fr) (fact_and_left fb)
      refine ⟨k,lt_of_lt_of_le hk (Nat.le_add_right _ _),?_,?_⟩
      · intro x hx hb
        have hlt : 448*k+x < 448*l.size := by change k<l.size at hk; omega
        exact hfr x hx ((join_lo hlt).mp hb)
      · intro x hx hb
        have hlt : 448*k+x < 448*l.size := by change k<l.size at hk; omega
        exact hfb x hx ((join_lo hlt).mp hb)
    · have hjhi : j-2^g < 2^g := by rw [Nat.pow_succ] at hj; omega
      have hal : Bit (active >>> off) (448*(j-2^g)) := by
        apply bit_down.mpr
        convert ha using 1
        congr 1
        dsimp [off]
        omega
      have fr' : Fact N c true (j-2^g) (s.1 >>> off) := by
        intro x hx hb
        apply fr x hx
        change Bit s.1 (448*j+x)
        have hh := bit_down.mp (show Bit (s.1 >>> off) (448*(j-2^g)+x) from hb)
        have he : 448*(j-2^g)+x+off = 448*j+x := by dsimp [off]; omega
        rwa [he] at hh
      have fb' : Fact N c false (j-2^g) (s.2 >>> off) := by
        intro x hx hb
        apply fb x hx
        change Bit s.2 (448*j+x)
        have hh := bit_down.mp (show Bit (s.2 >>> off) (448*(j-2^g)+x) from hb)
        have he : 448*(j-2^g)+x+off = 448*j+x := by dsimp [off]; omega
        rwa [he] at hh
      obtain ⟨k,hk,hfr,hfb⟩ := ih (active >>> off) (s.1 >>> off,s.2 >>> off) (j-2^g) hjhi hal fr' fb'
      refine ⟨l.size+k,Nat.add_lt_add_left hk l.size,?_,?_⟩
      · intro x hx hb
        have hle : 448*l.size ≤ 448*(l.size+k)+x := by omega
        have hsub : 448*(l.size+k)+x-448*l.size = 448*k+x := by omega
        apply hfr x hx
        have hh := (join_hi hle).mp hb
        rwa [hsub] at hh
      · intro x hx hb
        have hle : 448*l.size ≤ 448*(l.size+k)+x := by omega
        have hsub : 448*(l.size+k)+x-448*l.size = 448*k+x := by omega
        apply hfb x hx
        have hh := (join_hi hle).mp hb
        rwa [hsub] at hh

private def liveHeads (g active : Nat) (s : Nat × Nat) : Nat :=
  let heads := tiles g 1
  Nat.land active (Nat.xor heads (Nat.land heads (diffuse 8 (Nat.land s.1 s.2))))

private lemma liveHeads_preserves {N g j active : Nat} (hN : N ≤ 218) (hj : j < 2^g)
    {c : Nat → Bool} {s : Nat × Nat} (hs : StateOk N g j c s) (ha : Bit active (448*j)) :
    Bit (liveHeads g active s) (448*j) := by
  have hhead : Bit (tiles g 1) (448*j) := by
    exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0<448)).mpr (by simp [Bit])
  have hno : ¬ Bit (diffuse 8 (Nat.land s.1 s.2)) (448*j) := by
    intro hb
    obtain ⟨x,hx,hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (448*j)).mp hb
    have hx448 : x<448 := by norm_num at hx; omega
    obtain ⟨hr,hb⟩ := bit_and.mp hb
    by_cases hxN : x<N
    · have htrue := hs.1 x hxN hr
      have hfalse := hs.2.1 x hxN hb
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    · exact hs.2.2.1 j x hj (by omega) hx448 hr
  apply bit_and.mpr
  refine ⟨ha,?_⟩
  change (Nat.xor (tiles g 1) (Nat.land (tiles g 1) (diffuse 8 (Nat.land s.1 s.2)))).testBit (448*j) = true
  rw [testBit_xor',testBit_land']
  have hh : (tiles g 1).testBit (448*j) = true := hhead
  have hz : (diffuse 8 (Nat.land s.1 s.2)).testBit (448*j) = false := Bool.eq_false_iff.mpr hno
  rw [hh,hz]
  decide

private def compactPower (n : Nat) : Nat :=
  if Nat.ble n 1 then 0 else if Nat.ble n 2 then 1 else if Nat.ble n 4 then 2 else
  if Nat.ble n 8 then 3 else if Nat.ble n 16 then 4 else if Nat.ble n 32 then 5 else
  if Nat.ble n 64 then 6 else if Nat.ble n 128 then 7 else if Nat.ble n 256 then 8 else
  if Nat.ble n 512 then 9 else 10

private def compactStages (N : Nat) : List Nat → Nat → (Nat × Nat) → Nat → Bool
  | [], g, s, active =>
    let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
    Nat.beq (Nat.land (spread448 clashes) active) active
  | rounds::rest, g, s, active =>
    let z := compactTree N g (liveHeads g active s) s
    let h := compactPower z.size
    if z.size = 0 then true else
    if Nat.ble z.size (Nat.shiftLeft 1 h) then
      let M := tiles h (low N)
      let initial := (Nat.land z.red M,Nat.land z.blue M)
      let a := Nat.land (tiles h 1) (low (448*z.size))
      let result := runStages N [rounds] h initial a
      compactStages N rest (h+1) result.1 result.2
    else false

private def rejectCompactChain (N g initialRounds : Nat) (rs rest : List Nat) (height code : Nat)
    (s : Nat × Nat) : Bool :=
  let z := collect (height+1) code s
  let M := tiles g (low N)
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    let s0 := advance M initialRounds (Nat.land z.red M,Nat.land z.blue M)
    let active0 := Nat.land (tiles g 1) (low (448*z.size))
    let result := runStages N rs g s0 active0
    compactStages N rest (g+rs.length) result.1 result.2
  else false
private lemma compactStages_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool}
    (hn : ¬ Goal N c) (rs : List Nat) :
    ∀ {g j s active}, j < 2^g → StateOk N g j c s → Bit active (448*j) →
      compactStages N rs g s active = true → False := by
  induction rs with
  | nil =>
    intro g j s active hj hs ha hc
    let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
    have heq : Nat.land (spread448 clashes) active = active := Nat.beq_eq.mp hc
    have hd : Bit (spread448 clashes) (448*j) := by
      rw [← heq] at ha
      exact (bit_and.mp ha).1
    obtain ⟨x,hx,hcx⟩ := (spread448_bit clashes (448*j)).mp hd
    obtain ⟨hrb,hm⟩ := bit_and.mp hcx
    obtain ⟨hr,hb⟩ := bit_and.mp hrb
    have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp hm)
    have ht := hs.1 x hxN hr
    have hf := hs.2.1 x hxN hb
    rw [ht] at hf
    exact Bool.noConfusion hf
  | cons rounds rest ih =>
    intro g j s active hj hs ha hc
    let z := compactTree N g (liveHeads g active s) s
    let h := compactPower z.size
    obtain ⟨k,hk,frk,fbk⟩ := compactTree_cover hN g (liveHeads g active s) s j
      hj (liveHeads_preserves hN hj hs ha) hs.1 hs.2.1
    change k < z.size at hk
    have hznonzero : z.size ≠ 0 := by omega
    change (if z.size = 0 then true else _) = true at hc
    rw [if_neg hznonzero] at hc
    have hzble : Nat.ble z.size (Nat.shiftLeft 1 h) = true := by
      by_contra hne
      have hf : Nat.ble z.size (Nat.shiftLeft 1 h) = false := Bool.eq_false_iff.mpr hne
      change (if Nat.ble z.size (Nat.shiftLeft 1 h) then _ else false) = true at hc
      rw [hf] at hc
      exact Bool.noConfusion hc
    change (if Nat.ble z.size (Nat.shiftLeft 1 h) then _ else false) = true at hc
    rw [hzble] at hc
    have hzle : z.size ≤ 2^h := by simpa [Nat.shiftLeft_eq] using Nat.ble_eq.mp hzble
    have hkg : k < 2^h := lt_of_lt_of_le hk hzle
    let M := tiles h (low N)
    let initial : Nat × Nat := (Nat.land z.red M,Nat.land z.blue M)
    have hMlt : M < 2 ^ (448*2^h) := tiles_bound h (low_lt_512 hN)
    have hs0 : StateOk N h k c initial :=
      ⟨fact_and_left frk,fact_and_left fbk,masked_and_M hN,masked_and_M hN,
        land_lt_of_lt hMlt,land_lt_of_lt hMlt⟩
    let a := Nat.land (tiles h 1) (low (448*z.size))
    have hak : Bit a (448*k) := by
      apply bit_and.mpr
      refine ⟨(tile_bit h (Nat.one_lt_two_pow (by decide)) hkg (by decide : 0 < 448)).mpr
        (by simp [Bit] : Bit 1 0),bit_low.mpr ?_⟩
      omega
    let result := runStages N [rounds] h initial a
    obtain ⟨k',hkg',hs',ha'⟩ := runStages_sound hN hn [rounds] hkg hs0 hak
    exact ih (g := h+1) (j := k') (s := result.1) (active := result.2) hkg' hs' ha' hc

private lemma rejectCompactChain_sound {N : Nat} (hN : N ≤ 218) {g initialRounds height code : Nat}
    {rs : List Nat} {rest : List Nat} {s : Nat × Nat}
    (hc : rejectCompactChain N g initialRounds rs rest height code s = true) : ClosedState N s := by
  intro c hn fr fb
  unfold rejectCompactChain at hc
  dsimp only at hc
  let z := collect (height+1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hc
    rw [hf] at hc
    exact Bool.noConfusion hc
  change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hc
  rw [hle_b] at hc
  have hzle : z.size ≤ 2^g := by simpa [Nat.shiftLeft_eq] using Nat.ble_eq.mp hle_b
  obtain ⟨_,j,hj,frj,fbj⟩ := collect_cover hN (height+1) code s fr fb
  change j < z.size at hj
  have hjg : j < 2^g := lt_of_lt_of_le hj hzle
  let M := tiles g (low N)
  let initial : Nat × Nat := (Nat.land z.red M,Nat.land z.blue M)
  have hMlt : M < 2 ^ (448*2^g) := tiles_bound g (low_lt_512 hN)
  have hs : StateOk N g j c initial :=
    ⟨fact_and_left frj,fact_and_left fbj,masked_and_M hN,masked_and_M hN,
      land_lt_of_lt hMlt,land_lt_of_lt hMlt⟩
  let s0 := advance M initialRounds initial
  have hs0 : StateOk N g j c s0 := advance_sound hN hjg hn initialRounds initial hs
  let active0 := Nat.land (tiles g 1) (low (448*z.size))
  have ha0 : Bit active0 (448*j) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hjg (by decide : 0 < 448)).mpr
      (by simp [Bit] : Bit 1 0),bit_low.mpr ?_⟩
    omega
  obtain ⟨j',hj',hs',ha'⟩ := runStages_sound hN hn rs hjg hs0 ha0
  exact compactStages_sound hN hn rest hj' hs' ha' hc
private theorem c (g initial : Nat) (rs : List Nat) (code : Nat) {s : Nat × Nat}
    (h : rejectCompactChain 218 g initial (rs.take 1) (rs.drop 1) 34 code s = true := by decide +kernel) :
    ClosedState 218 s := rejectCompactChain_sound (by decide) h
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem main_closed : ClosedState 218 (rootR,rootB) :=
(b 106 (b 132 (b 95 (b 93 (b 104 (b 150 (c 7 12 [4,4,8,2,3] 0x422497442da06d17bb906558c57590664e0a5ad020ede49bf04e8b435c8935e1396c276d9500ebe2ec04744235db0472a005443a0391b7bbc497212c35414d5924828b62249c35076f1d6bc6f35aa40203baca80a131074c6f354d53) (b 157 (c 7 8 [4,2,2,2,4] 0x23d6c73150db2a1dd656f2e9c1d01b06034766d440a209a811a7519d41a2a12008a6c60d029cdd48bb7c395a0a9ce9ca634436fc6f3a9cc8406df94c1c150df7ee60d63d4ca40ab993e1b124e15c8607455cf74f3224c53f7204e2b526d1cd34b6c64582a6904ca9cc343bad82435f08ee6a9ab26886e41ad854274dbeff136ae18d3457240d096f2f) (b 70 (c 7 12 [4,4,8,2,3] 0xf21e1518cb213b7a685baf14d3415096bc730e94d34a4350d66e8e6411938532716c55fe071889d8ccc2d9988c0f2695d4c4d516f14c319b0aeab5e921ac9b720d7955c6d13624b63b8ae6a23978395690f28669aa80a460168c4e5309c6f5303ff9b5788937a180a89331bc8c59d34d37) (c 8 12 [4,4,8,2,4] 0x2dcc8237534b684534c19ad4c2b8ae6922cda560c4b00292f2450a918e6594ab5d1dd83a0e8de04db1ba086d8696da42328815d46ea6088341d531d6fc0106c482be98cd73de2c92467360b461219863430cdbca4006a45c0a53370023a0ea09b43b8ea9bac3869a91a5b40701ef7fc0753751a42e03bacd869051a43c379b9a4ea0acc9189b151b936ea2d9bc3515994305c356d3ab58a9dd55ef16cda20c1dd6569c152d831bd056a53425805815717e898f6f8325d8bfe24f09bdac09d381512862981449bf126248dd444a6854dc5322444c19aefbfca3fc0d29d1251ffaa073fe0c9a53bd6927)))) (b 134 (b 64 (c 8 12 [4,4,8,2,4] 0x109a3a26a9b790608fb85d24030d0cc33b98cc930624b0bc83ac1887dbba3450c66bbff0d199434aee8082e41b55938a32477fc05688b934ac19414c2b1ff996482a3326ea9097e327455a6e82de3440c95750d015da4f375a60602baa491805330b65f1e2559d841d03c9e0a2fd35912a62490d6f7bcff034ac83062080c3120e9978460f3599d46158195e57b68d6d34d4f050629f6715b92e402ed847db4620d267c0508c23c3ff1eff245b6a215030930624e980e95015248dd415ccade462b999b84f8bdc81eb23ab780e9f0d679b) (b 72 (c 7 8 [4,2,2,2,4] 0xa4ea149d60c459b1a46e5e035a4d4a52fd4bda52b641e2c9bc8732522b9b8499b69093760575255e6ce2680a56594f071f23b511746907bf08bedbf893bb68522f5d8d48f339132f2a27a486a660d50c92f24a8932e24e992ace335902e4d95b90d2751d59e5435b49d5243b1ddba6a2f339b9f) (b 68 (c 7 8 [4,2,2,2,4] 0x8444b6af94a71015f3bd212fd7c5931bc871009bcc4bb76c482a2f857cd9c5b4fc5293454a02afdb46880988319927f6d18a21950ce6c60280866b236865431980247db126e1a83cc19ad245c92a186a6732224ccdc6316c1b2ace2257c89214f9f) (b 76 (c 7 8 [4,2,2,2,4] 0x3af6863c500cbe9401ed8bc44838c4c64b1d66f15dc164dc469c751d7cd8a210da2a1e01863831aff79bd294da3129d4a3c989b7b68c0d2240df377bffa34ec6248de49d10eced89c56d51) (c 8 12 [4,4,8,2,4] 0xbd2f0eb8b4e0e3141f4e3b82bdb460797cf82a907f8780129ff7908c3b44b0aec2b8ada0bb9f790f2638a5e3c88905b16d8b0aa2e2541c11d880f2bdb462b41c79266f3fcc40f076ce51fe03f7cf97831564a7442c80cbefc00e88bc52a20ed54d32559c3533590bdf7733e2ca1ddc9f5fb144aaaf6c4b6af891688a9840a1181c518d16c156726948169ca7189773e08c1fb68c288a3b6a75f51827cadd8926f2c88d842315c56d21))))) (b 139 (b 122 (c 7 8 [4,2,2,2,4] 0x89518f2da5389c2549e7e8c896d5f28c62e9a35b45c0788c6d44f7ee89e13118cb8a11d3ca81e6b9b210bd8d449a66b516d1a2a5572265cc4790155d4a0ee2358630635d79b47915435fe1e2e1e41c147e4a3fdb44adc954f262e25e26e5da61380d551397d7817d7b297f2a4f6317e513b04d7712da1183b959b0753) (c 8 8 [4,2,2,2,3] 0x58aecbb58888625e375b462062b8a7ae2f9065e7e64236a9072e6e4b91a89630ec8201070d6764100c0ba818bc978516d40853c0df95e640ceb15c569b11cc8412319ea9b91218e6d63a20091f12c21182ba8d61b407735e9ede36a044097835a55f7f8f363461ad06b33f3247ba8d69eb636a048f58ffbbd365d80c8e64103af7dfe469510f0336ea0ca87ef01a248cdcd74f15)) (b 99 (b 72 (c 6 8 [4,2,4,2,4] 0x3cdade5b991d4756f0665117c0adb58a729dbca4ad3710ca2ea9a2281bc8cda884de427e38b652373508a4a5b02635fb1366e542d9989a4f676f69) (c 8 12 [4,4,8,2,4] 0x5388255fe862651044cab1dc4429e75452fc911ace6bfa98306b29bf3859d446b338674d370a74d8b292f06bc771356f084af13f553322418710f0ac2ba71d90e9a69a66f19d0c19dc5322666338a6e5ac0a5adc4d56c35d9ee42d948de9c5de28eb0214a45761dd9d3ea4ec13cb3fc5ece9513c6b75438904ece4f1bc584611ba839d49380322ce1cea53c6e5394e431d2454f7b32422a5d9ad52316bd065e1aec5b40f34dbc54c8a9da6133321690839957118ea0d65cdc9b2efbd6332862c53f32693379)) (b 129 (c 7 12 [4,4,8,2,4] 0x374b226b48ddd50652f1aeea18aeb2f2151364f050d446ab725ca9a26f76650c6aa6998890e8a4c414d34ddc4ff2aff34404538105102c70558f533240bc84215c094d36b59c055680ada14fa20a02d6c09180f28fc81e5e054bddb522ca1c2ada1a30eca1517d36f) (b 124 (c 7 8 [4,2,2,2,4] 0x1a86128259f135d49e863a8b96b4f95451d41a019b4033100d333f7235a0429331ac1c4d4c89b1a5d8458a17a989dae7d656c0786db94f172c506a99f289716b95690ead6d50e5293ab5ad922750184fca2894da55c7524454b894c9da43c155a481032f01f06359114c52690193a68aa40c884e35ac955b453255ad040f008d6b255a94f6f) (b 89 (c 8 8 [4,2,2,2,3] 0x6a1aa7835b95b06b89956905703437913c9a3c967f88b3cae545b49b816f06715348d4959fdd0ceb633a5454d235a5c89958b12ada692dafdc83bdca6c9b8b2fca82f8b0bd7d444d3c8eb7c18438910cf269dd0ce138193c5438cab4dc84e136e7fc5c8af38182ab126a78e2d2de1e09add890b1ed2ed95e4050c4300b984f11244741e5f144a70f21b919c2b97f79361e31dc4742466c842f5f516f99) (c 8 12 [4,4,8,2,4] 0xd6b791cebbdd150d66169b4844993ee47febfb915951baf2e63c86614dac2fa79f5b59047aa11b5811fa828a5125f9dc2329f3dd0d6ae4311b4f4414828d7062ce999b78e61d50c694dca868e608e644d7543112d32bba13458ccb58d56d645895934892f9362f2a1d04e43bb44f52523cc4695a9751349ed2a6de4a8b777fe258a77b139cd2a2a693cee86b0a69d6d6417b58d3a617d38bf2f53846ea4db4f98692d9cea4692f276f0f07)))))))) (b 129 (b 128 (b 155 (c 8 8 [4,2,2,2,4] 0x131ebf96a288be3bd9671e85fe32089a3a26fa14717fc00835dfd96717c821d137d0df1a351846a83093d290fad9671284c441ab197c13b15d06a5d1ebc7f46c8a8d4a4b11e91c3a2623a898835670534d83270f4352509b18ce150991e67831d224c9ef054f1831e9925553675f11242235040322c228822519b0ecaa2661b1ad02ec26485f7dfe0be0d9209675f09ad527239247409a09f41127b105) (c 8 12 [4,4,8,2,4] 0x3ade107f9673d2eaeca4b93297571652e9b062f84c2bac4bc1458eaad4ad0044cebba920d7752eb22c4bc5217d635aba056b451d5753549ab13542e75cf056f2339431cdc1994990766a5541c795cdd65593d1d40a1a934319b04ec63c253a8c96f05570bd065882b2a184d978d4945937ae8039b00cd4f4260d55daa5a9bcb3362ca684a189e84ec414cc1aee865dd430d47d613759e7a3e8148f32d6cbac828be86a1529f91646afca88285e138a70ebeb10d5cf008a8d52f831dad6f67)) (b 98 (c 8 12 [4,4,8,2,4] 0xbdf40e2c152d534fae23180c18dbdc51737522b8a26219d5df4bd27edca43b02864191537b08da2b1d9bc2902db81908054d0ce9a220ce5e22149082a8cd3afd746d17e7a734d0959e149e8c9db1c2806850af32196918c6322d65f4da15d8c64246cac857631900aad016dd5c2655ca3fc02abdb9592ed4076ceb2230a9a064a42933fc8c661ad00c15bd4c6d08e6456975bcd3bfff0242afa21f75b41284854b55f7f9eccf786f83af0b2fa16424deda2cccb3906590c15f7fa7f7918096755195f) (b 140 (c 7 8 [4,2,2,2,4] 0x5aab8ce9b6290a5ede2240bde675f0011ddeadcb7728d7fef8ce57008ef1402b78184ddf1d2f90805212349c5209d5a0094b3b99a60148c10a685ca59dbcac5f0e83b2f91a48426f9d8c41d42e4906c95f191307a2b457bacee62fcad5f676f4b) (b 146 (b 123 (c 8 8 [4,2,2,2,4] 0x98265d12e12c27a46a1409642536167187642997ae84ad5f4190669c184ec6635d413c08221e99c3c138154b88c22e04f6a2627d6f223b6113eb71db08466d4c1d088264f0b5a2a5c42e15edcc21d13908daaf00f4e17155b4a3fcad29c9edd4c56b7811530941154412f012822215ed49e14143b2095f6a0e8ad3b278519d6a0ec9e15f425df4062620a8ba84e3305d3) (c 7 8 [4,2,2,2,4] 0x16a4db149b2f6f16a5e28b1c28ba3174d442177c74148442a18c2a942876610ea98c81dd530b79520c9bd4c0c97b4c3b0a4e0741951d3028dec242aa318c673750bc0a108f585bcd30434e0ed482da95862b10e801e98c5bb122b5d40765231d34f8563432144138984851daf030c490baa14ec1f47614c4644c510885c03e0dbc29c184ed4746f614b)) (b 134 (c 8 8 [4,2,4,2,3] 0x863326d63da2fb68de2e30a6c5fb1338c80a3142e9f19613140a4642298a7da29cc9361bf4d2e40eeb28b8def717ca6fa4d801b1ff44b28ba081d1058d84846f7b842537d3aa8958be510ce835f2f19d852c179ba4f0523014cc6117d370619801dd0f45b29e861654185f650f184119b17ec5546406402c27ad305ffa4b7d07ac3b2076f7088c85c1d20844a6fa5f5a0be64fa08b68736517056759) (c 7 8 [4,2,4,2,4] 0x422bea44b09ea82b2f09ccc886881948b8460c898464b0644d7c13630528e82bd93d66140cff242b2084612b9921ff22f59107f22f2b1852c548a554614bd591154290315584992b1861c58cc8a497062e2e843b1cda88b23d33974be15bc17b782e97b78ec055f490155c5102908322506f63534293885543aaba5858e2a6c422793a48c61d804017519551369)))))) (b 99 (b 138 (c 8 12 [4,4,8,2,4] 0x20af8db20a6908e2388d7f8e3f219a2d48115b0ac084e2f01756ebcce6a5ebe1749c84138a9e42f2884b884f4d185e42715811f27a0a3b6a74d5d04c44511e4de093577530307977588274ee22369c847d04e347d5b530bb4e3154426a606976fd051cb52da9c33b784f675b35008ada08af7ba077c535297d4a7a684117af8844f530906aca1eb0bc87a1ef79349b0489938e07f8a971109db999edece2a520fb238a44ed8d74e11644f209d9c56a4896d81db5dba66a445a721107123c856fffc1524abf148a8222b4c4d04a34b6a2135375) (b 102 (c 7 8 [4,2,2,2,4] 0x7535882a94d1ae2c36b890420b586928ff511793aa80906f9ba94d0a451756b71052d71620dd41d4edaebd0564691a43b4d0d2a22714b5c590e4f6a9344729d6a524dbab5b88116b0b6d75e822613aec29131d447074a6ec47134179) (b 75 (b 128 (c 7 8 [4,2,2,2,3] 0x3496a1edfa39d458ffcc9a419c908d72191eb0825b50f6fc4912932753d89bb045f95303b336a0c5a6244fbc0a6d2474311c8eb411a482a86ea0cd63fff2b5056244c33450ec892914da45347250eb12074a4ea47bf3d9b) (c 8 12 [4,4,8,2,4] 0x3480922cda8889116fc2422dfb4dd9841e9166c45951921a6493ea4c2ce2a3a8ea45bf0253247731bc8330848099b0bf4e3b5ffb89b09c5208ab38d26119c5411cd3bf5a239a5dc6bfc47048096923d6e282a61452115a520a9130aea4e461bd0a0bd3e1a12ce0f6140bcc2320d671e849481209e0ca30aea0cf16530d1384ed35d90b4aa866105aed42926563fff220863165f670dab1fff910d9cec0a6a48732148cda8527589150a45310bb899430c819fb33133c675b1ff17ca62167f9066d475896913)) (b 57 (b 174 (c 7 8 [4,2,2,2,3] 0x863d048c29a2b8c29a8a1d49267090ae429a1848421853d59134911dab4f4094a8767a524290ada3aa9868d6455d88ac242aa218069da2ca85d4d0db8e4745570ed528915c76420cca6144c93fbc09675f3d350665f3d17406475779) (c 8 12 [4,4,8,2,4] 0xda5f0dabe36c29543433a14675f0909f0a91315b5bc854d59152528d02585761d5a4124d254af3fa6236e51484990ef8a4533254292321c9ecf0a0da2fef232186d87675f3502bc2cd934ec7722b749adaf21d846524aad49547054de9eee254a4794709a6ffb4f5d08d214f0351d140a91ba90a06a2852de1b5544f5906848559d04399188e1ab084d352943091036f0a9e5dc69b7835d39511d5d7402554f286ea1a7beea15ccb8a0dba6eead2f090d52ad217cd4559c239d63436ae9a9e4439554c47410d45f1)) (b 174 (b 48 (c 8 12 [4,4,8,2,3] 0x309da68474d571442404d7b9c022fb0b0603425859c4d0481891615dbaaa83a9ec28ce756b00c197518e032f67090ea762a5c442069ab207ace75850b6c967239aaead62388e1d94dd6dc7571086eab5034d0930624b58860ee14df53b734c0d35a44c32ad8241990a685b534705325831124ad6d22b8f43d830f4aeca0cc8eb60934b587753448ee760323a6b39a87a3aab81913ef06b25771c4c44181abcd9224707a676e019883303574d79) (c 7 8 [4,2,2,2,4] 0x45570af36bb091ad165f42812859b0619f0918534845ab58a971428eba62f4d2759012061394dd42d8f4250a52214596b8330b3aa895672574c1ec29a41daca6dc8be5aac8a61089cedd4644cb5147faa463978d24aa79dc28b939864c414dbb58bd9f01ab9080669ae40bca4d27617b771c69a719ef1546919af5f04cfa064ecbe5239813b519775335)) (c 7 8 [4,2,2,2,4] 0xba0a8981215cf066b9ff4d0a82a288d45e9aba3c8544c0c1e5755c790f071b713da82606114ccb6a69a8e17bfe62198be211df19489b48aa11c5391771a792bb3b0f08e9b5e698bb55192248c25d4831abac8a0c43da4064ec47af2094882fa42bb82635314d031270f0d60c543116c9b0afc9d4a4330c4bff2757d02b92afad0a29a2cba83ffe1a06cd8aa5719770967)))))) (b 123 (b 104 (c 8 12 [4,4,8,2,4] 0x7502f095514d34a4750a25b97a6948f7f8093b0380a2e3b9ea0a5f4603976f2078057d3aa7849362789f0793fe5ac79e8083d828af3295a301276072fbfc0e5e3242f093b2fc35dccb06a5f460ace19d54670f012048e8bc64f67a52be05ed7921d5bccb1d63d6c3ac79ef289f672386b5b579490227ca2b6ce345be55d60c3ab781decbe8a40ab60d4ed6a12404157e7a9e3a8471487d3b75f3cb13e9e54949d44f3a95a52a6b51d5fe3c2ba395a051ea79a6eb7e9a4e098b617007195ba76701aa7a6eb9bace1e4674d57cbbf067577919c2404019d105577919c24688284d2a196d665d3c184c0735675ba311) (b 134 (b 157 (c 7 8 [4,2,2,2,3] 0xf31c74be5e6107711eea5d841d80ddcbef7fc2f1a9c25cffa78299817651a83abdff5f978fd7d19e528dd95fb09e8309d80f1439b2802c22e204c251008e8ee06004ec06be5e384ad462082ab44744511dc4dc094ebc0c01ca9445e355f14c2f94804841ac20d5dc467c1eb0844308176403fc0b828bc3d61f30c521610bc74222fe0c1d3b5f7d07) (c 8 12 [4,4,8,2,4] 0x19025b288b7765201a7ca21493eec6afa13cec084a7fc65840385f479e995f3e4d12f1d081c517e8a7c0ddc6881c8c4727a4d6c782dcad18ac57a4a7c0c6b28d88950ccfafae846118aa1196c3fec07a5d6cb123bdff65007cfa30051c64810ac02a6214f0520cb641a488349d32fffc05dd08e029246345622983caac3ba32ea1ac3265bb1941400c082080a381eecb5639780bd051c0414740db160f6520c339e52be14cd481459781e214f17d5eca0608bfefc059b11c9e199712eda5f65613d)) (b 146 (c 7 8 [4,2,2,2,4] 0x611386a610d49e3c79b109d8a18486fc3c13ac67c2d63d4c670f2c4c27a520e018712708b582e1e0e844070230afc1e8f15a9d781d2d71456f20140c222e0a6f4c21d139084e790143a27210445e04271e47504330d4c37e288bc6a3c8ee6a1ad68f7f8678a1a986fe3c0d49cf411332b5347) (b 128 (c 7 8 [4,2,2,2,4] 0xb151cc80c35b0a0dd435b3805b149177de41b3ac4f5b43d2d4056203c7aee2d4bc140ef783b36b199a30adef21ec4f4a46121c17af8157efa2783192d6ad0f670706aae0cad43c0fc91776a3515c6bba05c8297230c31a353d9b00a8362308a66acf0e0cd5c0bc6bfe6cf4aca300866a600a08ae190d43bfca6419b00c1a97a98bfdd41678347) (c 8 12 [4,4,8,2,4] 0x177deda1eaf0d435f71064f912441ea415d7813b15d1704f4ce4fff7abc87b16d3d394b14f1846b0e6ea543c3ab58d468ab8065e27e5648368a49dad3ebc35014a41c214383d22015845c5335476f2bcafa913c4c6281844cb64b38ab622e2b95e10af84441b16d00e57233219db4670700af54a99db433ec83abc9cbb1044f5e028baa2920280bb20f6220d9c07a31588b58060f40d464f6d023460e1dc4e115347355b))))) (b 87 (b 128 (c 8 12 [4,4,8,2,4] 0x2306ee858db82daa34299aae47321868e217af84a493b5116e1a21802525e6101b6e010502d99bbda92546042458da805d119c4b3e128145d12da99848aedd58a497667589631a659a8be01093d6d1bc730672f0bc1b7e88430110d5e7c6795804e609e346ade7a23595062e816dcb16f234ac02923882135df0e89f532f26cce518b8846ef799d4c04a896a0b02ca5a8846a5aa8ab99a3824d4a881de3ef6345220f5c926f51910456e10ed4de5212a89785202625b462b384a150763ca425512f5f004ae297131) (b 98 (c 7 8 [4,2,2,2,4] 0x1be6c1dda25f8acb5e26822ca1ddbea4c41d9bc923784b680a2936a39081bea4a9d14f97d7837829798892248a9bc06a253ece4188c94246e99f2c296eabe3cf5b57c06cdae43bb159f2d461fe3c6f4904b68a55b9dd5c092d9580a776f4753) (b 88 (c 7 8 [4,2,2,2,3] 0x3780ad20065454dd338668f4d02b2a6f0de15b70d7fe9815951bd369d6a1e08f741595496d1bc6f170276a9a5d82b80829184da4b7349b4a315d38aa3805170f4a205b9005b7172b00aee0280862b7bb80517012318b4e568e5d814bb55015b7170cac215c5236d00451b99f09) (c 8 12 [4,4,8,2,4] 0x13417cc6e56a2bcbfc626e0cab2e92d20c5345308dee4d2dc084958de1706f05095f1a453090148f3dd131552378257db6bcc52a62cbe620541e62314c624029512e636a262998a2e05cb64db5af1341d12b3c54c4174d97c19a3a986f147663c6eb9823dd67b7b3894b8ff2fa6cf60424aca4150544c566295cde5304caabeda69813a704f4c5d1c134d2aa2ba7af0dabee70e3178129cd85f3d3a9a2ef8a05f1419f2c3b8f9f5300b79fe479eafaa88e6e9249b3d812b090d16cde04ebd226d056625ad7d4a68137132c249195e271ea6d22a456628b1527)))) (b 105 (b 139 (c 7 8 [4,2,2,2,4] 0x28c751a80242463aaa817473a9586da30560a8e22484af0d756f1d447dc90805a33511c89a3081ef4101131526c1103d883dbf04d5a02b1225ba0d41e6d634732084a60e0373c0302ea204a6411bff1bcc941cf08336b1511068205e4613eebb014779) (b 149 (c 6 8 [4,2,2,2,4] 0x340780a38750d11c02a38afa8139e3691c10a38a8aa1202860848e2597e3c4746ab404548d0d41c4100a3bc8cf4b1079ef22bf3d54652309190ac29af01b46296d1628d05476f) (b 134 (c 7 12 [4,4,8,2,4] 0x19f1201670ab9e11c48ea4bb386ca9020ce8a750d00e8867210427d890091802560e861555c47e8a181a02908a30519443e7ba22517448dbc06b39d433889e60a339d434c551c48755701dd042ce299a811256ebc9567c33908a66a12814a622714848c01790719) (c 8 12 [4,4,8,2,4] 0x2545f1522a58ac532f9a8ce2b8cbc827dcde4de522993ebe1a378f26f32d77bad637d39080cb4a59e41c3c9f1ba9fb91ac2a11a280b9972014306a42690af9203c3bc8c842d102b0523dd6f0d302088194b076b0de5213258b9b26f3480108cf8980e6aa602a2e0ea08031ae66f3d5a2008467c0e32f3060667c0ca582a420cbcee86f21a702e960e623ba07791bca65f81c0485ac3d1c29868640d5ae540d0d7440e862c42e5355314be6a32d209f721acb9ae5407434501a96356faf)))) (b 102 (b 128 (c 7 8 [4,2,2,2,4] 0x8e6623a480e24f080f7605d2414170bb334c98a0fa92849288741ee12f0175483a827a86188f4644149bb0981d079784c18d68a42941bb250ea921eb69a217470bc1c8c02c097c4e06245ff16a2099f40acbd1c150407b84bc2522dd84ca4cc04471320924a0cd85e17458499941bb08e66491311) (c 8 8 [4,2,2,2,4] 0x1a40e3797db48e046ec5f5107ad60b87822beda02e238a044257ebc2f8098869af1893aa809010d6028e7508ed64d270173d2282e12025200a12b5293a91d44ac1460e4423b5a0805812443c470230602ab83b5aa5c413c24d222be01efd2a0941c7a23a29a408e041424045d2c0f047ac0f51404222e000eaa0d7ca80ba38a4419f335b096d5ac951e8c417474d0cc2dc1af91c4f2ad78220d623025f51496913)) (b 96 (b 135 (c 7 8 [4,2,2,2,4] 0x1a4535e638a43169832243151090d4359f0d48a6f0a86a231457635550929097ce04908e2533504c293ea27143dfe4ed31e01b0aee5d0d489133120c262244c543135d90136931248ef0aa2174d44b698625d355109a310a8a0464f06bb0c44da4098792454bb1f41a462284467773ea58cebb550901) (b 75 (c 8 8 [4,2,2,2,4] 0xee21412460a099dc2b051e67e644b0af1ef21300f76091391b482f792641e20a9cc453dd9022b0a1043dc9ffbb046962b1517e829f2f0929045850f4252c22b689840a5c2856137dfe9e2586dbb13bc827850218109d1015248c26d3de09c54f23d05437d6c1838f23c97b4c4b1bde60c4fa585e4579158500297bcc18562a128644cc4408b92c171ad32f22b2f6985679344343d4081d3e9706044ac462a12ce07d330929094093d4b024ac6913af) (c 8 8 [4,2,4,2,4] 0x49bf85215a2ce3480d8527c24098c98b386a450ac24d35e2e4b9995f7f9480533206fbfda409671144b0934d7df92835b919d54491304f35b903249691319d572c8101249691253fbc2ada96ebc1184c2b924f06b3e1a8684b3871259e426d22e4d426af4f05ba7350644d9f2f1411b481a894476b0a0a8466b27954d427bc2a84d793eb91cc359c7949bf14c8204c08ce0714e3509af292b11))) (b 90 (b 75 (c 8 12 [4,4,8,2,4] 0x530758137d781c5c911d6a42e0ce7a494121150af0947a82960b95c08512b530962902a05048424491e9528a3a84b3215c4b36122541c95dd1509e2a57c18cc4a7a9604843461147a96274f01441f707a96fa082120a1a8e4488a15ef1bc6f1567291127aea461445ede278668f673a848f55614890f73c81209fca629906fd1c5fa3d25d48901c8931cf01c62527505e3d494c42f49014cd051c810947b9e75102d141470eff9b2240a0c6ec0509cf0c4125275019a0958670f366d826bb17b4506642b506ed951fbc054a61c2f518383d41438a7068e311442fe107b725383096779) (c 8 12 [4,4,8,2,4] 0x1bda2339992406b38cef219a6a38498f1bd9c9b0a0bd1c792b01c4b310c59e8c3105e0d0933d188e312495a88850841e8c2b125e41e54c436a0e4286a383d0d29bf250a7151fd351c0d75042123ac2821091d617cd4406c2806a28e29612a346268544b0a779fe1a034aab94501d2c842428c35dc0252c35d616fe540b87845138129c2953e3ad614853c80d254b54d4b09b06ab0a798fbf05c4b16c4c0955850270e15a2b9eefdd08623c3ff2880a04e07fe797e3bb3ed4ce6c096779a302f0219c245247792b11)) (c 8 8 [4,2,2,2,4] 0x5e524695704c6457330546d690eee253472300252c281c6286188c82a0920e64316949009a3354598e2731cbe142e0f34732824a248d20e12de7ba0724a391853074f82e005254da4a3024a379711954d1c3bfe6c690499400834242ed60ae25c1a3925a44f9a834254ce516e0c5727ee5ac5712e0c576b6902746014f85950aeb925954240d51f14248981947c58f5baf)))))))))) (b 107 (b 87 (b 140 (b 88 (c 7 8 [4,2,2,2,4] 0x3bab92c148f81227810a6de2ca71de3453a381c147447138536e11e343bfca7318ae7a0f4d08c46a3dce6ae84b4f218921bdcff8fff9ecab0279e46c7a18491309dd425e68de9a0a470204612174ef1a270eff9b07dba9f2480a6f9a07c3d36e5f47702e7a6f2187a5d04df43bfe6c09be8de4305cd01) (c 8 12 [4,4,8,2,4] 0x460434350378c811191106b601372ee31112f022205ec23ee6e17b19385727045e407883fc0114b36f4c44dc40f0c44c11350fa8e0b03c5617907f844c4342b378bbbd011777a620987948b8652b9bc8c13004a415c080b2b65e3430ad6c13ab84c3c7c40f78c5013c6112b810b0265e6a0469c112f29c2216521321a16290782664dcad81ef613ee446239abe10edd367900eb63ca6d0e041f41c524d80c08781d2ad06fa002861605f308c08f65b0897af9225d96d7b520897816bd017117a861e82e75c5ff1d63c3c5b2f1f4b)) (b 100 (b 128 (c 7 8 [4,2,2,2,3] 0x1110c14b1290454471138273909d5f2d8c4310f24c965aa8693165490b13965325542bc0b4c8f334d3702d763516266230050c1424771c4290fa661773ffb66f1c4130113cf84624998439fe109c12ae0a1e1031fde159bcdd20ff5909c312f02c2705811183) (c 8 12 [4,4,8,2,4] 0x13c09a7ad8260d37852135bd5164310d0ac1e522132407abc4f556c41f6b78b83adb9b853571f196bcaf5b0051f4f6f350156c4f72ea2cd131ec223d0d1946f5335204aa4f216904082d8eb9da05ec42248ad95948bb15aacaa5b07f18057d0155d1e221a0046b8f879196c65197b465bb1960cf56446ed803522a4ab3e0a42196a4b72104a059bdb93eeea66a123d8570223c62261def43e0fa99af586609e043f7a09cdc44310ad444f633611e62261e10243fe565cb78a96377214d)) (b 130 (c 8 8 [4,2,2,2,3] 0x42078aa137129c8856d502b2906816b3a7520aca41a1ca5978aa0dbb33daaab0ac6e15e7cc898b80cb964f6d2f5f1b4a50b0574bda148bd4b32a66a264bb099e8b8532b2a93227221944214af9e9aad8c65115c142fdc9a81e961b4844b53550949e57aa89b4809b1a04319b07b88130f1715eb25789823cdab9a98bfe5b02cee7a0d63c26fa054b531725cdb9992c350668e370557214d) (b 145 (c 8 12 [4,4,8,2,4] 0x34722c5dc0d25bad484b751f07947591388e1a17a3e12960dde40d1192da426f3c469612420a298a61a390b1107fcb9bc53db790a736129151071f90b8e5dc48b18f302ea12dc4c6a410848429a10843f21179051d039269d54c9c632e74c843683347bfff4f90828d22c6a4a94d36846d2420bac8f86523022238d368b81f8d0289a6f6d5b909aae85b094896269271dc0a1a1a44a3dd92c4152c5ed4822a60f5b4b6be6a326645d5b152d9993d1223d9b4d59174375900a1231bd00abe2219286bedab1792f) (c 8 12 [4,4,8,2,4] 0x1f0f299be44132596242d229b14524b1720a42122e41fc511d62523781484241bce40a42d20b28ea608c1485e409159645e2cd48b8566f579a9626504c4d590f2a4c67571026da6309dd54c26b68b963a92104db921354f5d0729243295030e08c183d16e0d2c1a13102561e8360cbc5c8312863721784353029a034bc240b0799b020c66c278104c3dc40b53910f41a06c880128ac88159088688424178149c37b1ac6a462f2ca12c4212914f1d))))) (b 90 (b 129 (c 8 12 [4,4,8,2,4] 0x5cde5891a2212468a80463c2d62124094d354442a689a56234545307a68230a464e02ca242944165c858d1305c4f8503c2e856f0ea42882ca15f0858f87a19a79c2320a14c2c3dad20c18480b1f0283c27811fc770702a98570508c2a6ac88dcd0cd7ffe0288848cd05851d40e4288835fe42ef8338511054d210c4e201089160afbf2e33f90882831270085e0b4a11e925647b78cc4bba8b24d5882abc68ee205f6fa160de5f1f5a05077911e576f20c83577904c337b2b9228508c6619f08f84c6f838f4d07205dcd5a0c045f42c0f10ba918a8a53ba24c407fac42eb1a2b8390a2aa0c9199a915a162e75013d4b) (b 101 (c 7 8 [4,2,2,2,4] 0x114acde1601f2b0b8d02c62a272089817971034ee6f10cad4c1dd5c572b8d212c4154cdfff8b183450a2ae235e604e5058c090058f8150c247a5652945bc3d4159164397087262a22cc682e1e83d022a2360de4568684a18087203e7b1ab20f8c9810660ce42a47dfc07e482b0702461600ac1c7a182a46390b01e3e813d014b) (b 94 (c 8 12 [4,4,8,2,4] 0x1c6044b0b61b4e2da0af806a090e2b0eff9b0073484005f4b62da8834ac0f02d7d2c07fb882b60d5905d411f0fa410115114148424014876c07028ba1582a9d3a687d0729dde020c6b5c437d3a98158d2e826fa42299c44921c9a66420a15e34575124845052c544cc3900a31a543248ceec390c9a2bb02a1962921740ab2b133870ab32a1dd88a0a12234b75a05acc1a0bc8410d0281a2583882737e08c3919cd0c40a9aa20df0647d6bc91a2607b41f18c86a58580ab202a3d4b0a641947fa1bcd685705591f4198f5043dcd05210185) (b 150 (c 7 8 [4,2,2,2,4] 0x97b306be2587884188638d2dc1463b3529a2997ca92f8b6a6a229a3417d4ac414534159082be96365042a0382908483e0f8794c0f02d4f6644258896410cc87266259e8081e809196421a3beff12cbf1c938778d029089621c74d002462189802028071d46b22b63c72568f8fa020e444038ea34b0b85) (c 8 8 [4,2,2,2,4] 0x683c2c1eac8821a4b1f0813785a5988264090ebe1a21150220d28958840b107f8ae230849504de960ac82ca8f590909616014941c712f98bc812a59645e7bed01a179201a625680bc964252280e115b4bbb85096de1641b4a18a59e843131028603af86884540512df4830721c1e14504de6683317908205790440ab22106843fe0c4947aae96120847d4b071dc0ca5858684184aede4091ea5808f22c9782992056040757091185cf))))) (b 81 (b 140 (c 7 8 [4,2,2,2,3] 0x1a8025703a34ac18bc88eec278f8d40dd3484e21b93bc84501230a4ad8c408bfbc49cd798292b3cb985e1bd68a4292b05dd6a080845412f1a5f48c1d7c3102cd229cbca57c7d0625e4d1f374b) (b 125 (c 6 8 [4,2,2,2,4] 0x5c21b110a72be53a14147fafbc97a6a1aac68cb10565ebe533209d8c6d04af8be1cb190873630e6c6095f350846b0a9e2a96241a3466c60cd4439075f2369) (c 8 12 [4,4,8,2,4] 0x17d8a85d95186a12cc534f26e690bef2086c68c17014849602bc9b801f6de4054b5f690571e2195f5c5f10829ae056b00a46d29e02218e4028d6655c188853c02ac92cdd341ab18535e5c956156c35697b21479b1087ce52165b46a0ac436205acc8842bb02d66153c1ab981e10be84a32a208dcc2b1886362a29a793717c092f9095aaa3528c5f0c441fe66a28d79698b057591766b462c8d53c213c8d5a41c16d055e6a34bc843621a8354f8b598d5d))) (b 99 (b 85 (c 7 8 [4,2,2,2,3] 0x230739a4d79071a9790f1e6c457590de6a0b0d431ad4d0ac2b1f1ac486af61524e3f625997a51640abec920d5dc157d57210332b3cad8ae2f59414714c11cb846328a0c83d65fb14c834a11abe295a72ea03c9c42109a88339796907) (b 75 (c 7 8 [4,2,2,2,4] 0x1b4563a9142af23eab415751d452aa1536212152b02a86263e0f50c43270b11f090a95815253abc817da5ec9e1543133115cea23086ea5613c2a862722399c2736d234e6f65682a8e09464ca1544dec131569055d50c34252282b89e7aee45a9d313c39989e8942b99a28f899348947aee7234a348626098157fbbc681ce609e34627d0eff9b1521) (b 125 (c 7 8 [4,2,2,2,5] 0x5ba55335104daf20981c2b7f058130b470d5a41585bac88417503a247c2f9d4459c91b72d2f62f9d4551c91b72d2da1a08f7a3491efc13d98d06832cb236f5d4195eff8d240a35d48c8d337d21) (c 8 8 [4,2,2,2,4] 0x1f0ac8d232690ba80d7700d0b25034bd3113016294689ad8a9786b0f45ea66a388695f38939888d1315c166a1386b0a1a86226e20568e16a74a04d8a53771897c88be04ca4bf75710a54c299df5df41ddc51c53692f0d00aabc6bb852620e79e7715dd4d42afa42f60ad1a0b9118809bbc69083cb6989b86279108f6210177ffe390c4bd0c35a436d282b430654a5bc69e81943131f03d02c4d0e9409b6a8988153d098ef1a5121298b)))) (b 102 (b 85 (c 6 8 [4,2,2,2,4] 0x2a447c52449c1727ea4840cab6b2790b00b59b704e54948591cbd280205bc4a95effdb80b970a4cc8c8bbb598d084f202f5747171941f57215907) (c 8 12 [4,4,8,2,4] 0x795f05097b21b4f23c9bc7a8988134fa6e420a1085c6b2b08e9a5d8bcf5641c5b83cdc270b0dc213951317b1d4289188e4a0a8a288ef22128dc84399b852790b056133c9b8792904db4e544c62c4f368521209b4823753dd2c41093486d5f056d682790747043a9026e21eeb2210ca46f849acac35a189812330bd7c2899c5bc98831046860775410c40e5207d14ae962e0973c46790b872d21c9883482a384a62663c84a05690f01f77897b2d3eea90c45cf4188f8d227a384f22ff9f05092101)) (b 96 (b 75 (c 8 12 [4,4,8,2,4] 0x194c88c05bb411f02547d11e976161a148b90a5da385c148146e8aa5dd8f809711388e8252ec8f37662158a6bb7905c8c1eb466aedf4790994576625d90c5e245d9890a1a678dc5deccd02f8c0d27025540d0b81fcd2a49c552c151301c83ad458bb715180e4e2af21e1b91d6411bcd0c230706905d929a58370148a8ef223b49b6e109ef033471bbe826d92898e6909bacd2a82fcd0d2620d8b22bc80f371ed1d64578280d698b05e8e0e595a514214f230d28a4fbb04fbb43136d) (c 7 12 [4,4,8,2,4] 0xfbf80de2fbc8414399b83697e686d8b3951310d2af3ebd8a28a072a2d3161a06e560b9ad64faf61b87905590a8372b2cbd9782f471a73423392bd45141cad12cdc0700747252248d0cb65e034cbd2898acc42e0d7b0da0a1e51c23ad2d9ec1cb908d1cfa1a8a0285113158daf2620d8b0b)) (b 84 (c 8 12 [4,4,8,2,4] 0x36904979aaf2888a8b2e9282d99ae8263545d78c444894668a96160788e752722c2eaa1ad0c4c42a24854345024250f154b0101c1e8901c8433c7f230c497122b1e5e096471e21084264b0f0ac962590ab84b21096436e10918260b9d52c3c54042b0c65c00908d5cc0506b1e2169154560b090a3fc2b314d518b370d6097f19a124714c1f22ea5700efe472dcd416d052e23c68588e23c6998834707191041d54d7672d61183dbc0b5b11d2e7aca11a2e4d47575d0a34f85bf8334f1a82574379a89e419a81601916b0a28daf0ab3e0c90f24514f80597349f0b09758b59) (c 5 8 [4,2,2,2,4] 0x12257010eaa50691c429a10b5bd81b160d53c8e08eb61623cbd284147075d)))))))) (b 101 (b 103 (b 90 (c 8 12 [4,4,8,2,4] 0x2bc76b247dbcb60c6640f87ea9140f5b910192ca98375351830c41a950dd64322629d1c62720f4842e1483c0d53911f4d136628326cf46e20dc43d1f0230beb37a90919b13988787a372115047b7c98995707a35ff1e7262031ad392cb88051c0de164d438f0e55cdde414902022e4d9440f15710ce23a94d8230ccd801a9550f1f2248938818150b0d05634842407e54bf2989e4c52de19176568247ca4090ecb71f4d8d590730b026fe543423dbc274393025646f1217ead0ddd03d23ff292243754638ec2c525106624c41908e27836ec79e4b9ff1b8a827d93d8d3910c89090e439ad2a6242c1537224d5393d0185) (c 7 12 [4,4,8,2,4] 0xf0a5905402e521548c14b78d4d59a57b01b2a8a3e24754b615043676f2c848395b0aa95ec21c4883892fc0a91c4a1889232fd12877ade8b260de124214c3c09591080e6443f54b6418a8dd1f1bc1c155582a5711cdb884deca80701df4843ef60601215430bd79dd39930f34e0550c0f95090312a7b2195a1e2a0dd0c33cf81e994f59091f01)) (b 123 (b 75 (c 7 12 [4,4,8,2,3] 0x17256169c13c7e55adbc5d85c85391026e2880b1a8eca3a236ec246a5769216289b839e1858b23585e411b2a1c92512fde31a0e97611a447e2c54e6b153c0c29828a60f1f13e0683288a60f1f8b0678b29c881e2aa98bb08328ffc95205df07c5c750c11bf854cdc2a481fc52a45c2c08e5dc5148fdf82783c7f5ca5d3039f9509) (b 152 (c 7 8 [4,2,2,2,4] 0x468521f48b1863136e63e9a0872648ac431c2a36dc7d3695ec73468344a944a424c498dcc84a5319064084c68f89f224698dbe46a79db093e10abcdb62270959f1e926347c1d8652f2ac6ba2e816530d4682554a12a61b262482651852714c3ffe7300928ff9f9505b84a9cfd294416f4b3e12858d1f8b) (b 134 (b 100 (c 7 8 [4,2,2,2,4] 0x3697e1877e949557a4cc33ea60adcc2c1bc340b3b6139c48530d0a6443a0a4af0bc54f8fa8876930ac7415a995f7e10a14ec7e348107b5e20d4dbd95924694c6f4f8f9029f838f2558a1707796f71de067d9c489580fb9ff1ea44379f3bd303) (c 8 8 [4,2,2,2,4] 0x2458c1dc88651f6f0300391af0a4a25283f0206de1be7c160d4b3fc6f4fd4819dde818c6547848323d3c0c6f955d0de2b2903dbf291f0bb4aa60299140b790a8837a19cc86241f10842af810d05c05016bc563f1a05852a9ed8682e0f47ffc84e7120bc69db08cf430ad329e54b290b2a03336764c994f29b8100c2b51145c434d3c0e241ddcff9367a1dc2c6fcdfff881106de2ba97100543931595e3dfe4987bfcf20295967f95e2b910ac1752a647c2ef8190159624858d171d)) (c 8 12 [4,4,8,2,4] 0x723a29c0e2c2b2eccc881ec68ea2c468ecc8b9166a01f5add9122d4e2e13cca8714e0d8454c1ae907166ade32504d300c3f035e419a61f2a00c6e63256f3fe9c6a0823e4213c7d4e3574470b8c63e0b878e6319d8e651a72108906a1b76b4bda7106de6a11c47c941578ee354d84810a66e1bfca08990a2dea74e288205df24de3504e439e980caf2be06345c75345d88e721711a9220f4cacdeca3a04e91329583c2c0ad449cde2c11cb944677307a5640a0c6b0bc8c61f1e86f1f1bc9e2c0b294342bc768626b9e9c48afd3510e4f24785c13edcece53634746f9585)))) (b 99 (b 88 (b 127 (c 6 8 [4,2,2,2,3] 0x2654091d2283da6e5829610a6f4537d1f0c2959f22df8ce14ed60e296107a3929bd15c156b7d9b350723a1ca2872c2f26999c091d35c67fb0a51276c21a84d67fb7d2b) (b 135 (c 7 8 [4,2,2,2,3] 0x2d8d448de7f86a41fe0f4d07d2940988ec3b4907b485737d3afc468e9dc280b469d8761d0c44c3c54ab328765749cd867b9ff1539614ef6e7fe7d0a91550772246124f8b79f53904a4b720a0441530163bafc8ffdb552413b04e9d8411ab92e67297d6b) (c 8 12 [4,4,8,2,4] 0x1b86f77ff2e1199f84314bc48ae2b855f42345054ae4102add233b1d8d08aae22eb912460e2b86f2e33f0811cc99d141c1b48d4f0206de358778a2b82b8a0602bbe3b1a920af7a06af66514570c9929ad54c87957e10f37a850a4af962dcccbae85779428e8dad31744d61a71ecd40c15c77961e6041f6c9dcc8f37a8a0d69951575d0766a451e69c3b068a5ad841c570c479875e8975b14d63822bdecca28566ca08aef21dc29524108cec547634e4ab1588d6881d5c159482aaefaf63c81ec69dc28439dc68a9f2123a37b754e2b97a7613cec540b14b79a8153b6b06f29224ed7ffff21bca4673bc5096143))) (b 68 (c 7 8 [4,2,2,2,4] 0x184a22e83826629a8c83509c49bc29839c82631950e68a39b08135300f270b2bbada0f829c8deca87295026d29e246fd122a020681bdedf09bba489a9ace4472f64715841dd6a241ddeef85230d68c312723a8625d7a194aa294adf15d2a722547ffd128a3a25765756c6b3495c6b9507665790015779391d1e413af04c65238345b1) (b 72 (c 8 12 [4,4,8,2,4] 0x1367685431850a1e214741c87a8834de874e6a49c04a792aba1d039851d0b6a2ba4e2e8a3fcca0243c4de310eb474355404d48b64d0ae95554d848e821b3a26a46b349c808556d2da2c9800a1a79148d1850c6410a76860f4d17a86d32a260123a862e9156cac8937804ba0e402698796f8c9300546f55c398e43d845b45790036f1dde86f04613bada2b91234d69d80dad6f43611b43b5b4535) (b 104 (c 6 8 [4,2,2,2,3] 0x1112032204d7401936d0a4e6009747b29bf1f0048a14e723a521b4045b1d0d3b35428ad8e80f7a0043cb6761d8a243018927) (b 84 (c 8 8 [4,2,2,2,4] 0xbf0d0ee4c64a188c5609c3c472a0f6064f37522a548aa1a029a965432b498480ed0c042b4054a614329064b614a950e344c9b09cd6f61ac9ec43e9387918c5549480276aad2498a57b0d038067d2704351bf1524f6203223e81de2c6b096c155499414dfb5bd9a86761154042ab780d62ca10d9d2a0632a9a0c654544c0eefffc6bfc6f1de28a272461e02b06730038b4b7e09d886a933b6b6d) (c 7 8 [4,2,2,2,4] 0x9c881464f540ba95a9d55515ad8558345910434a89c0895130f4d12683a905722830666d44247b2a49c167fa0c9d5422d89ecac2c6a4064c43136b091bd0f3d9231207800d4c4c989c8c950c489014313264b64989e24ac548931594432d9eea45b11d8a277b6b350ae37ad8095743bd0e4010d64454c245897971)))))) (b 87 (b 131 (c 8 8 [4,2,2,2,4] 0x45c885d1f538c4152b01f0fd50e69c8c9c13878734e1950c0b0f091174e310461e12aa04958681241aa94e099b08773fe388eea722046133702c20a629ff73fe13a6e062c0491a544d84af3fdca1e184254c064c310624f7a0b83ac9a74889e2562f219247023d0390f2486d39b9ff1fff0f2c3034e338539b1b4163fff73fe354611dff07d348e0424840922444b68fffa458408d95b42e215d09c09538b35) (b 147 (c 7 8 [4,2,2,2,4] 0x122eb1744c560f61bbbaaab8260847c6f161a83584ba762062cc4930980b48264588c1f130c2a6215dff9a9d8c4569a03e4c138843510ddff9d95c8c562a085626e071581a5d459d84e53c4ac404003237a898b3179) (c 8 12 [4,4,8,2,4] 0x136d24d0aabc4d0a8783b4dc98d4dd010a71601368843424224247a1e831434d0ae4213366a419340d092b0744484805670f8b15d85e5cc152d8156a74c04b62062cc201090ec022b261b461890911316d203c4c3b23150d0ba016901e262a4e10e6c21cf8db8a152d827c58b0b7962eca158b6aea66a2045615db8ec46c59881e037a23c742188d0752bb11e626b16488ec022a61890c39b62f24c89f79cb206dc40c68d215c522e7cec092b2149))) (b 135 (c 7 8 [4,2,2,2,4] 0x1224eb9a962270423b29b09a8f62490a72462483b610629a15bd390137adf37260e0862c6d10af74a13804d387f98815313f18a61dca3fc9db62e4c091a8132214c7d5e49182ce12da7b0cf261e13ff21db3afc2485844d03c54122fc53cafff91bce61474340a9250a4e0121ee31d58aa8d6af0476bb1690a8981220c2adece1bf546d2483d0ad615399301) (b 127 (c 7 8 [4,2,2,2,4] 0x22d88449037e1a51791d02a566e0a6120e0f63f1a01242d67b079b0048390c49591a12472420ef2c2012c29a309150c0f03c3ace529150c34450386143896f0c32e449ae121520de63d2422e15bc457dae7fd340f1501c0f8b6b264ac1051c62858d0c50b1207793993) (c 8 12 [4,4,8,2,4] 0x29c683e53a58b9301e020050e4c0ec5634e474648461286c20153993012246b1acd8218909005572144ac5e5841c510890b18a89c889227cd142b8e81316a32603d442b228afa7c91066b0e08de2920f9100a3e157cca24228a984a1b09621cb854402c52175507c2e472b610acf3621e4dc9b0ab2ffc794d854ecaa44c2918ad850aa64e4740b015f31229cf844d48a984408482f988931519343010ac0737a46a23c80d8883429c847120aa2423919cde8158903c8553390193076f))))))) (b 89 (b 103 (b 90 (b 104 (c 7 8 [4,2,2,2,4] 0x161cc98aa0da31b84e0b726def52b4e41c5b7a88d38ce2aff1b6163db92e56c519c888b609278c6866f23d0e4f39ad3b01628ad8c653a1c9e735a7a889d819f3035edcf1c6303e1672931223e3903f92096707d3f1c2d889326f9313ce409026dcb96f95a3044131ed29f4158f3789) (c 8 8 [4,2,2,2,4] 0x58824de2707cacbb24c54498dc5473720b87a43151c95f581925627056224ca31210c5e8c8e10e2562ce8a4882f7a33a180762df365880b1f0395b170323c126fd601cdd4815290540c572d8f433cd8c80ce6cd955c42e12137224db9c55c49b2a8f87a932e63c5dbc3c93518dc5e8a82a40838363c0ca57a8077a2e40c441cd286e2e7fad00cbb2951c4b88448aff9c91326b10127608d381211b1a32388915374179)) (b 135 (c 7 8 [4,2,2,2,4] 0x91351ad06930846b67630917d6bb14526c23c9a2562d605f62d75e4987b7822b14da04b1170ab6763018df26e227eec6a420876c05cf83c199bbd03cbc7c2416c9e04937103d26b1171441aad85ef4637d2169044262264dac49b0624220fa4c84240b9ae172f93029d7090e7d7092f1f0f15224221d97239690bc16773e83f12cec61be9c2e899385) (b 125 (c 7 8 [4,2,2,2,4] 0x1405bdff07c32a2bb2ec96c410d77bb126f034f7dea27946f1b64332a373262c4ec3b2f62417a0d88f8b1b1ff0546658bc42d63ff8ece2c4b120ff1f0b6b1912c506040fc4c289f972d962fa224ece3b6429e07666b9216963) (c 8 12 [4,4,8,2,4] 0xf201b78f2051e40d5a8600a176f93318d21f02e126913ee2f37a061e0e40a06630e4511dff0290be623de8735b26b603c24d21f00ae2f2028b7ca3718f1e144402dbc5c378060e2ef36202e1e6e03dbc4495c3ee40f399305cf21e696247944a182e695c5e56c5c85c0b1f5709c9f1e1e06226142699e156c27024ae3e710f63079832b832e607832b979a5710647c471bc2888891797b020609e1453d58ac07b39bb88b7c721637d150b99993018425b3517a069f49e042e18e64fa42d20893d371f039151726973ae2e58bfe41fe5cccadc987d069080f4dede3644891f63857b)))) (b 99 (b 87 (c 6 8 [4,2,2,2,4] 0x12a368684916d222cb1a90457c24ac22e04bf4a95130caf6368de152f5f351125f1d02c14dcffec962390a7e771650ad29f408835c4b10b578b79) (b 122 (c 8 12 [4,4,8,2,4] 0x3c835744d57973328a72034f2025cadd328a4906f8b3d8f6210126514e7c63416cd439555d0da728a24d16342d9ecd42c5ae2c4f3dc2aad2cb81eb6898797d0265293a50de13b1518b16c262da88260f9ad2bd82616c4c892d9ad28391b55712f6b104d6d4514cc1cbc8260980a794a3c6946a5e3cbe8d152a35e40454136fa3eaa1796e17f9d5773ff4a0375c044c0fd29abda1803e94bc4297dd7f841fe6f9b93084fa20fdc2714fa8b6fa2f883fcf6210db9112761fff10e975cd455c48ce1a34e153469907f8a55fb76d1395) (b 128 (c 6 8 [4,2,2,2,3] 0xab4982a38d39fc0562328ca3a0e5dc6f6567c5916448aa1853808ab9948656f0c97fff1a20cae651d29419518b4337) (b 98 (c 7 8 [4,2,2,2,3] 0x9167157d044f65e0893c776c8459d140843454214518afa28a2845cb2f0be7d9c7b17810a8ae826679539291ecde0bc7d978d1f5cc54de9c149081b88c2978b6ba10a29d92a22b985f24d072b4a228adcd3c453e82a134cce68b323992a1cc84958545f704c653e7c07d574a7d7b0b651335d054bd09952989) (b 104 (c 7 8 [4,2,2,2,4] 0x28e488d1f092454e1c8c7091f1cc559e7c0247c5432520a9b8724a8f916769e0153714d4d384599891325e4516c4599a702a0122ccc4dcc98f60b74e8919cf0f65214c48092f37a1ced9c191ee347b433707c955b229fc108c96ced3d541b8c86e0dc67c634265ec5b4fa505237b7037891d99194309f4a294a4f433a667d14cc679513) (b 134 (c 8 8 [4,2,2,2,4] 0x6611353161d4335c7732b3ca871458ed9c348b278de36aa654a443372550654a0c2b160ab888a3b1fb906ee2116247e6e4c4538a2c37c5065894313c66b60a47ec6a41b8a50d7cac45234a9254a49f7645ac4763e459154554d30ec8223453623bdb1f10c54ac39973ff2b3e0df14739f1166d444513e41b73148adb121e91bb641b108b6e763e27dcd1a4486db73b1f15b921) (c 7 8 [4,2,2,2,4] 0x21574a9d821574ad3ac43735821374d551229e108a9582a930982a108ed12aa13042eb9104dac2115c767066488571cac1b49c5f41c7130e2d62dac6a458dcc0c98e6b11d83e3bd92643e199ad322615c7214f45))))))) (b 93 (b 135 (c 8 12 [4,4,8,2,4] 0x27a0c0300f120d355b0d40115ee235894f2c54e8e8a0681aaa0681f6d92f8a0667899b1aea3892ebfce2020d27c9b911622f5ee29365fdb9702f7a2a0772120699c5b23d38099f438b8b64f0349e6b130a4480c44b58688b0b8082f970d130340be297c4f97879a6178bb5c042276c57fc89450df7b90341781c5ca50d20ff08b113d869a8c58905ef40e6da42d9b69c2eb10083407979b43bc1d8877f732a06f40c6710a9a26a783fdc518131c7624031832e41eab3aa81a594ee2e4dbd05c8403135a40d67899b6f) (b 131 (c 7 8 [4,2,2,2,4] 0x2d88a26c0c0eafde5e2e4d62a5cab86ffc045f2aa6cf2688b122562be91a936a78097bfe5891ff8b12f36ab9526d1b71bfc062c6d16201ed269b53c4d6904337328aa21cc5cbb91fa20607571a6068f0ee710281abc586881c7a2c834f00d0bf8819cc179b08f1ef22a021e4796d625686856abbc839521701eb4173cd880810e2ce75256bc808854f45891d) (c 8 12 [4,4,8,2,4] 0x5d9765f355b314be3d87b492203f4c040f03c0454bb1a6c62de4690d2e29979087362a0a808561bbc8e82a05424f23a074551c011462da4345ed281f1e5781468b291c093c81eca2bfdbd368d362ae2474dae1b74daed2092782bbcee80f8fd7150111e57692c5e458a884c581a48395cb5decae0075d2e52806e4b94b8f7ae6a2a10e94ae10c54afae12162ae92078722a8b11c7775e420ee7fce4390351258b7ca51139a399058ecc69c8831ccc962f26d013458e1a8e01d8939b94f4573))) (c 7 8 [4,2,2,2,4] 0x75023b0700e6e2c5043a0d2c4acf202de026c46a2c51de5cc350154717c0d6b690113950121a049584c7b26c17ad82f5ba9658b3508f2f008875d835b57c541ca3cbc8fbd03a7312b18b7903)))) (b 83 (b 87 (b 134 (c 7 8 [4,2,2,2,4] 0xda10a5843e33698c965e01e2e2dee4852c710b9780fe3368840454258581f0f36884041f3f81e5340c98670f4b2f9502e214b1d0aad21ebc8592327e3c4a10da4f5fc07f186f52c79a60fa075e56248f59938b25449ca82192cca4cb8816d448da21056f0429644885248f6f3d61) (c 8 12 [4,4,8,2,4] 0x12452aba56bcbc17d7c594e9608e9605b1bd92716328c2425f15350618d2b22c4ac0c49666c996ab294c0163f9eaa49d389500c9e98782483d5d2a8b03c064cc22e0da93a944b095f166ade164da4b2f1fcc62f008a83e816ae42c63a24d241316e427ac7160869c1e90b183d6f6d61790172a1cb188e41abd2cc20ef16612512bae26c74e49926b6124c31edf1a238262563184398baf22d244b573508d8b6329cae14cd54ef6963181e3e6d613d69)) (b 99 (b 122 (b 125 (c 6 8 [4,2,2,2,3] 0x3383d216f0845567096aafe5b1917dba953d896b608d2c5db1ff1f59cb6bf21b932432b265575fe225b3245fb90ef1b161375e4702f62e72cb9992139) (b 135 (c 6 8 [4,2,2,2,3] 0x251ea8d7f131dd6e353eb38cede10a4c1c90dc883113d8848e5c02d9cba93b95b026023b94c7c77498f621f9971b4424987b386ab610886924d01f09670fbfd7) (c 8 12 [4,4,8,2,4] 0x5b16d245b3900eb60387884648d07a866b8f52cba20beaf8111abe8ce13011f1741c876ce968d012115024de32ce77439110a6961e194250c994226aa6234545e3e2b4337dfe5d8ec54cabe86c207aaf2f85f151eff7d07cbec204ebcbf4a358aa7a02860d72c3fafd580403db8af3bcb8b7578e7f1f19192a61087ccb16f254ca41e91896270209a967b7272f61ece4933d8be2217f349adb2e02484f6a21e9245b6f0232237908de775f8f94c7702cef236e731a049547a14928b78d538991aa54f85b5f5780446b461009451a160ef14531f04cb7ad7f2f438b))) (b 94 (c 7 8 [4,2,2,2,4] 0x434e0fbf83d04c7a2a020b6a282ba0b6be26909c83d21bf1d792fc3e21351ba22213d8110e66711b77116d7c2b074e4869c3d96cbcfa3eb88dabe8120bf8c973054da35b2c86541532484da7b39bf45) (b 73 (c 7 8 [4,2,2,2,3] 0x2ac28b184841ca665d745fef8b69608635ff320f6feece4741f6dc840569c6f10cf6fd84ba7d5f0131bcf586fc7c6f0b6cf2a17bda99a83e0103e013d7b0c72f1d0136f162e85b10dbd58e42101153b0095b4c80923ff45b38c8009ed69ac87357b5303d012e8a8d74d14abe013d7bbf85) (c 8 12 [4,4,8,2,4] 0x212c803262c82a42fa02b832a731cdecb62987db443cc8c23d37873e35c8a83a8212428a058a2090845584197d15aa65e6a21c59fead04858bb04858428d36bbc580aa5df87df42ac8a1c7a259cc762a17f82412108848089500859f4be1430ac816423fe5eae7b6b004f75b0a0f45f086b454042ca5d45742fc852d85e43d184f752130f6a6326a2881e9096ee45b194b1ec42e68a07cbc028b14c4aa98ecbc5fab454110ecae152109011cdf239e89de2e14533090a3da9979a8e64588415c12dca815013e97fb65b4b45679f)))) (b 105 (b 122 (c 6 8 [4,2,2,2,4] 0x90263db41ad780b2a9184a18092aa187996911781c07cd5936ea70d5265f5e10c8c241f2a17e242fdb94cf414cbcf62e5faf0408aafa184424004245c095f0f4b) (c 8 12 [4,4,8,2,4] 0x1bcfe229c8f25937cb8de37cba8893792c8387a6f084090f194b01eacd2a5496120930ede12eec950852d5424d43d07a9612f21642b8ae5c4902ac92cd424b90f50d14070f56496f22bf246d870842345096f99a30f407790863da266514f200ac4ab45f3c56ebcca184a5812e784ca88a4acf89925c78589943122090f4b3d6f2900e03a5bc807cd4af1d8910a5a280e85a8d3e4233c8423ba0f02e5208d168d0c9f10cd415459502b0b51a7cd43d0f68cd79f17590967)) (b 103 (c 8 12 [4,4,8,2,4] 0x178120241802128a1ec4ea317c29fcdd1470afa42255f4d44434ab4f61611495697ba50d2f60241ed24202d1cf62211dfcce1105cabe81215d2a13a200a15477900ba20285b480b431ab76150f0919046862ec84255e8a03dfc0f7308e2a4a11dc6f621231c824f4057c05a287a5683e12170a059e476823aa5ebb8502c4a4108a640459d5a163dcf09a307a17d7a280ef203e540f12cc8f39e12088163d230249443d6a345dc487a1faa730a520840179a7095d70904de4108a899214145bf471d) (b 97 (c 7 8 [4,2,2,2,4] 0x451f06f0af0ae9164c22a19cc0417403265f152292a6f1a8139585cfa317c321bcba01930039a6ebcaf8a9ec08af9bd142d9bd645796e1468a0a29a2df261f48c26455f95470022a10cd619518b37824dc88e4c135f9569) (b 122 (c 7 8 [4,2,2,2,4] 0x1475c6572ad8762a0100e1e970ab1e2b9cadae811972dc5800a8aba2422a8a263c51394caba8b5b004ba1ede359245b094284588916da7b2309e17f8da113d820cfdc893aeca2d9245b095f20c1244b5c2fb83e852170424eb889ee6c39027dc6f9b0f95) (c 8 12 [4,4,8,2,4] 0x16c5715008b6ba16d5cf6b20090f5357009748ade10a65791d16d5c5d008a83a0ebc8256408b5c022a7b02515cc568a643feae0585404070bae80e3a36a2b7d186a7905ededd05e23ff00b9a574400dda1c734a9785c28e61125f0a2261426540f4600516de4290a01459235ede078a8358b09959f670c52f710091dbf1ec00a49655c16142f8a8b6ae03ba6aeb2088543ae6f20e8bf4e0e80415bc648830658ffb2665ccbf954547))))))) (b 103 (b 104 (b 125 (c 7 8 [4,2,2,2,4] 0xa213fcf92b12108083b27d4a3e5202c641c250503ef602be1f68c8e224a24625290fa055f483fd5af602a8e4fbf21254951589011d254109980a86022789c5719821990b0109d5214ada667ee44b9fd0c8d0f94485bc234c9a45b4f8993089cd1f1d80b210bb7d4682c871d9c952443e324887dec935b177023b176fb7e429e0269e55216963) (b 77 (c 6 8 [4,2,2,2,4] 0x457cb993022935b1eac8932f15032bf51af81eacd28fa4dec449a222be5908c4f593d01) (b 65 (c 7 8 [4,2,2,2,4] 0x210822f12b06bf470706e2a449bcb72a76be0f53c6e4a8022ace13804858c16d8c5d9363d646e524491356a35f839761500b596709086670c7b9a70dc2624e62a7a023a4b8c631fcb38151a8398d8e69891a48e23f9819f38f11eac59a35b11) (c 8 8 [4,2,2,2,4] 0x12614b195c932958dec03c9839a71109462ffacc7948e803cade8522ba54559112bba590713c997cfad835c1c3e27939f00795930633b0f8582199c1c4f2b273e24cc62b5a5e0a5040714d39260706f1e0fd294d68eb784711005643b978ce02c629a8c08bc94d1c18f659cee523a318548f5191c574791f5a6e3ade00091bdac8f81f7b084058c475186e4777112c60ecbc191f59291d3d8d)))) (b 98 (b 125 (c 6 8 [4,2,2,2,2] 0x21339f44827d13363da98f9480667c248e420a084641d840b5793e3e0f9484f7ea7c64de0ebe11df4132777a7d210b63) (c 8 12 [4,4,8,2,4] 0x6f00a42692d8be01a340ad218d4d6e95ec2d888164155de42d81cf60aa60629b18062bc456cde1eedc5b0ac18220184454255e0abe5e1480c2abce3c64b2298a722299d87c31c885ca3470cf36151f198d0a429f93b81f8d053431f29ad05c3e210b6f04b3e57b781f6f1e564f4578a68f5602c095917a30f483151acfe0b091f1905610b289090b2be11ee4b2c20851c7b10cf80f12590300c388a90b19e82540c1e24b2021337b3d254211567635b164af05323ff4308a38050921610160ebe238534779e584f21ab63197d)) (b 92 (b 125 (c 7 8 [4,2,2,2,4] 0xcc1402dc85813012c466a1979ec16bc05c08f8af016700416378041c58c1814c35e0086b23891bc6189015dd230661c059c0c82461128bbff8923b1006ee06647ca4588084216185260b5e008af260ed21ec04264d63e020324a0c85f7246020b620323e52163fa3210b7828253d3990e320850e163d43016147) (b 131 (c 7 8 [4,2,2,2,4] 0xa29ec42c094681f3f260181f26005bd09037d1503e9f0900f2607d642c5793613260b9f2f02df654031034e5201e9c29018061612fa23cde347403053033d05be816019ecf8910fc982e34834b883579900b5958a3c68ae2951842b1476b0f4a35e82c8c668a8bc9fbd0f01ed203b7090561) (c 8 12 [4,4,8,2,4] 0x5459610911c05964c2ce2c8cec31a11c042a11c8bfc162c83dba0b9f61050911a050101ef6165f01585a46401978062a003ba6e05f1e6f1a3a234dc0546a3b08f602b0801b101586b43908ec635a40300b9e02001bd7d031500d468d1d005cf6ed8800bee78780139c173d0c9b01537beb2c2127a074a47d9500fc7948eac83e34838299a6bc2a574a97cfc992a072985eee0562572597d1642a7b05035b))) (b 86 (c 8 12 [4,4,8,2,4] 0x27d4d1d84005044c677d63190a60629b18550f1ed7a6353613d0a6062567e4c29a56f45e7d635b184235f58c0302ab815370018f378d1d00c02631c91a0559613d0543ab61867c1d0704210a8844a6c28e0051cd2c632f24a805031dd8c0f806379b3c83d5c5353cac99781211ef26f1a1e48d533714d68e829cf8195a52358d63e07a6e82f217a6f364d538d11c29c1824a93d0bf81cd2a878f82b0b78571f15f270257a98840042584224a63e52071d67053af93692f4a60c8fa86024f9bc03268e1ec1fb12dc08b6c753184843ea98b90109854847d5b470b7023e908b6a6d20548562612c43981d840e6037a8d0915217d676345) (c 6 8 [4,2,2,2,4] 0x32e4616f931047971022c200bda9a388a00a1807726f0afab5880444657c02319b17d7b1624693450bb57032462a8e118467a08d7c23b119090121))))) (b 99 (b 98 (b 125 (c 7 8 [4,2,2,2,4] 0x9c2fd28887d11730e62221338be21690b7396281656428f4e07c1c7d07ea5c43e97cbc9f711cd04445d3381f852fa791db43e8e682220b0ae8e690721bf085263989f4734d28895a6907530160457c118510eca78a629ab44442d2108533914e5433936e5cc467cec26999ccce4286473c70e676339f4f08339af010d68ccba54ec7d336989) (b 65 (c 7 8 [4,2,2,2,4] 0xa82b087145f4e46a98ba238be5e0f7e07ba5335d0a47e243714b982ccde2aa47b5315c5642166e7fc15b93daf819e821a7298955d7c8217cb48be3d37a71dc16a72e0f85f37a70aea2a6ce1eb14149a576ac149a5745f3d2559c7e24641f0450a5b908babf4e0bef67a4ab3976241a51c52f695530ae2b2129852cb3d82f5db95f035b) (c 8 8 [4,2,2,2,3] 0xbe2fb4bd9843d965c233a505ebe06ba00e5ea57b13d260715ed24714cbaead801ac8970b5b08ed6daba24c2c9336964bc0b610a219a54a48403595d9f0420b610db2e17a8885395f83aed6b78210b224b66f9319442523babc5b5706f223b8f83e7a1268ea6b74af6499272a09e4dc41384edf270a5e00c76a62c8e47c0e54e44770f6b58a151ac3bc5691f1907759910195a771f6f618d))) (b 104 (b 125 (c 7 8 [4,2,2,2,4] 0x761307e4c39c3908390e454aa421304408c271a51773990e3b386612a23825b411549ca9058b72b260cd9c1635f065425506062413027b6220b3b214f0ba08a347c4c16d047c4e14506e3416d930c9396b12a264adca787d8d552169) (b 71 (c 8 8 [4,2,2,2,4] 0x4a92a4aeeb689e672544c3f8095e4d0c4d4a8ceaeb21de2c77150d2ef2a33ab908390b0dc21552c94d9c0b3f8ffda0742c22a64c815b96707625dc4c64293382c00a2d4e4c7922c5f26da24f6c00c983a17da254af2627eb8aaceee420dd5c24d3f1e5565bc15cde442cb64dc3b291d0b2ee10cb316153d948f81f27e38f601690deee6e0df178adf2900200fce386f1d2939213d) (c 8 8 [4,2,2,2,4] 0x14852397b047fe86974f126217b03e934319c58590b1064e5413d44cd2abb3eb622c649caeb480a9cd394801771642c8b4a842032625554f2bb3e218f4ce19db7546711852f22a21974a555295653eb5bc0f9486e13d75a419ae87b53448f94aa8d237039443a9108bc863b38de443bb387b293d1f590052a37b980103b7df8731f5dab4148c84c48691b86f7fff8a11a7217d))) (b 125 (c 8 12 [4,4,8,2,4] 0x159c482c70b609d883b5b0ac27622bfee244a4c7ea42bee64c16ccf64ac951accc4e041363a98e604d89965c84ca82a612a8d633139f1347a038c8d3135c826541333d92108d811300e3295199091228833510adc9088995139f04c9532dcc84131b4fa431a13826152111c76704c0111ab683262dbc8bd01ede9c1353196e633bf214707c0fbd9185b0cc68832a206dc4e29a89aa8266261047c7b2da9c982a04ce40e7a008ef2c13053feee7d51332169) (b 131 (c 8 8 [4,2,2,2,4] 0x5d17484517906ebab22e843a92a9e4064c1e6c428c5908c52f30acbb8212191944b2161a5dc3a38ddc15f901204be4e343701877032302a8b5b589585be30046f7a30b6ac5e49f13f620b0d2ba8b9b5130867bf152105f84aecf82f5146e392a8b03597d08443552a4ac5340b1c74a90b6a627b04854421075d11c931f063b39d809748454279a6342b3c80c585fc6ac8028d791ccba0b2161ad) (c 7 8 [4,2,2,2,4] 0x6262107c7a0d63e7a46288547a42fa3064c53208991642085b4fb75fe10932b71845e8226321ac4c0abfc8c5426427b1a174764220aa8afe32089ad827030dd74c2398088bc515e7d065e8a984150dc1ca232fa1443a8bad27ca2830abead81a42c04542b9b8e8f1146b5a62c07223825919618d79))))) (b 105 (b 98 (c 8 12 [4,4,8,2,4] 0x13e8900c2a79490849f5f05e344989125e56447848dc0f82c486e0dc151205912ba29a1c1634256408213aeb239924b2fa109242bbcac82838c8af4f8141dc69c8183cc6828538d02a7c2fdfffbc83ac9e8be3b41abc2f8c8670c84c4b9a280c9b8284f848f53c33c2415ce2400aa6129e11e321709690f36e219b482a21664476a66e0f9acf202a9a3c6972912a405bd4313629b29529e3f12029084fb90f62421012a72614a3ccab93da96d036f) (b 92 (c 8 8 [4,2,2,2,4] 0x975282848a36b00a8612de0b2432488c32120a450520adee6165bc11ca7fcfa4982b7a180b11c15e41585a9c93096f11c168ae602047452b00212f2e60ce9a871926c97653d0f49737795906e292b1626ef227e64096910cde4c09103460e94cc82f02c7aca0a8e2e912fd0537596f8d0927a079b40503b1a7a524893283b105fba58d78de3407b6d3886409184c98ee3d154012309216f03) (c 7 8 [4,2,2,2,4] 0xc03579316206f20b36e053478d5908e02050028f1ae63224829a3a5e340563ff83ac9ebc87901964a38084b9a28470508673931b402a89ce7e2c052882105430439a0b7347011263e1be2927023688eb2a6164b14123d4cdde6341b635e44a83c7c9f5393036f91))) (b 97 (c 8 12 [4,4,8,2,4] 0xacf21582a1d791ac181bbc8d454ec46c99266a46836c9c2a280ca893851f51a6a0d68c354f24c938d00a3a2b9846c5bc81d94e2c57c5c6856af39be9e96cd40c353c89f0a278f285190522c07174289551020c18cae8380cd56d641a82c0b4a434a8172b0dde46a29427911944e6abab202f06ba21a2a564c1c3cc896d620e9226d14d6d62ba08e7343534505ed21a88d1e564e349309559412353e3734c98b84f8389e4c9359850109d2627d74a60bb6e539f8b35036f) (b 131 (b 75 (c 8 12 [4,4,8,2,4] 0x3693d2451570780a90cc80602858092129cfd482a0e83a920f0b02f53570aa3bc80a27cef1489410d19f02917f9a38aa6db22075cc01eb75c39de87307ad791647303d6d4873076da700ece16664e49973007ad5779087279c83b6a98da39d6c4c29466900f73f31641e0e04a54e74601e9c05d4848192a4504b494ff85e3b82ea634226a57a166d0126f020a2b88637fe03a344184c5a980a1bff42bcc3c04a36140669959f17) (b 71 (c 8 12 [4,4,8,2,4] 0x7c5d0aae4506e2e855d12423b88870aae4289285578b2442e85450171eb15d05722a1ac4bc13c2c581f2158ae8dff9185b911e40b5b29d6322855d15e69911b61514369a8bb0b16a248a1434deb6c23deb6d0451fe8a024d44f848b8ba27858b5308efd315dc1f89bd2e98a812f1123e2f03e6d6bb2de89b1f8b299a97a17dcff8128b024bd9c3291a6da45c070bd462e43b68c140c4a782e6d6923c2ca879371db461dd5cdc5c890b25e1f1702e3e07a30b2ae6e47851d) (c 8 8 [4,2,2,2,4] 0x5e9f2207d3e146b2a4790a8ae712174723ea7175b407c7a2c2c8542d745ebb42e545c53024f376dca04bc04c48af44ca97a2c5936ae9a82a994e372cdca97c8cf83ffe48e8903160a0626c574a9786b9f5d0e83a9934a28b82aff3584627ad5d106be530d32a2ca9e7c0ad62886e4553ad2f350da5d0e8596b409794ff81f4d916f46b5d14c41a0565372a5f3e14cbcce4f1743a178769d1c4569ad8507))) (b 125 (c 6 8 [4,2,2,2,3] 0x1a624694d9c814db4e5130a1c8b808123542912011a8030a0087c6a44806168e64354f2340294db47991014773) (c 8 12 [4,4,8,2,4] 0x2d20aa8c8e37348348545c040d242e7fc040c6a0da022ed21c80bb49c80c2ca8171d5583a1aca8488e6545885bb0eabbcac83a3495c2a060e83a820902e8500ea6bb01c3cbc3aaef2b20e80c4944b99665c142e85d697949091af0ca7717c43fe7781179fb917d5e3cc8856332382f171ad7c69c8ae910bb5f1a2be2c15240c5715e078d2368c9545cf9162be7c0aae062e01c20b2ae8832a8b8d3525453cf8152a1d0785595b)))))))))))) (b 128 (b 105 (b 95 (b 144 (b 80 (c 7 8 [4,2,2,2,4] 0x19830480f224093826ac8e232238d8bb38bb6d14d1d0209d24145313bfb58571918dae7702b78aab9338d89a66d208f840e9fcf5bc5f8e998298684efe023209d3f02930e065fc3fb6dc892ae29019c77f24c0d88fe1d2b4520ec489677c5076fe3c24c0912c6072b023c7408bd880771015fc05490173) (b 76 (c 7 8 [4,2,2,2,3] 0x2f2859c4933819fc33e592742e61be4da40bba8d38a39c98326e398d21affa1238466f2480a670e47ffaa032d35e399ba563980a3892348c9bd68021e9592209c05fc3703e508e47fe07690179b26c1b98566d03b38d819af339aa573a80e50bae2c78477b17958526da38bb530b9fe7cea57d68080544b682f7507936b) (c 8 8 [4,2,2,2,3] 0xb1348d35a34b5939623a2c444923489c343abe01c1a4935828496a86f94ce0617a53fe921d73211a4e67f046c41909ebc371226f7a938121d8c8e0e8022af2a486efe11b49cf76b4b11fc92c1c711c661249e4ebdac1199d64e6036641dc12a8c84926bd19c937b19c6664338caa8da981a00c690d2f0fe0a0137b70127b0da981a5f3e004bc2f3da9a391258d28122defd634a148de0611c54d0239afe358a5051b496d1639a931dc7494c88593311c503622fe126a6da05088b11b014901b0334db8681a1106f9137291d8117))) (b 138 (c 8 12 [4,4,8,2,4] 0xb1398398c03de908a2cd178feb14483912c60a6c44987bd1cc555e7e1241c116a563fe24a65827e8e24a941ec449238238963730fc1ec19b8e61187a23b1c135a3bfa086b069241c6b4719d5e43a391ac606145247aaf07f060e0f60cddfc04692e60e6389710cee620ccee655fe08c231e957fbfe08927f2f455fe07ca124493fbd0463d7f2dc15c61c3fb884713829fd05ac28f786e49bd0a28e09074dc9282afb1811c4ae44c18339e95d64921bdbd7841b1107141108363fec901b704923a1194268d1c11b38a7fd5e1998b92d9471ca36921c6dc1e9bca51a891d378117) (b 129 (c 8 12 [4,4,8,2,3] 0xdec101d5c4b29b10cc1986f954c378826f1b5365a51ca2e408bf4b0e40828ab9365f14ad1546e96c5240da1edcbeff32c88bc031bc8d039b270b7053194e1d7c87258256943998ad02b4a1d5eedc41b01a446f4895e6f9b271547a19b15dbf883b74084bc17f00a66192849b2e0fc0e3383620157c961e91b1ede24c5b9e82ac8d5b740b799c38295515433aa0f6049602d7d686f330cc689637ca0c8978759671d) (b 126 (c 7 8 [4,2,2,2,4] 0x2b8d2c66614ad67a07405713d875921c0e6302a87710ea389f358bac424643f81a2be58fe023fd89eb680e99c3854172982e419b1a4fe0c0b871013fcb106c5ad1c15056950e02ab8411f828e2ff060e36127060db691c5c0d8bf283f5f00c394a07eaadb7257b149) (c 8 12 [4,4,8,2,4] 0x114ce8c73016300d2400c525e2f5e0058c920cd783499b1847411ad79fee29235d7cd93892248383249471cd8c0c85e5ccee5af1d10eda4385c2419af0e73239a1cfd2409dadcd8d7c333f8091bcf06c334757dc820876651c891e8820e9f09578c82e038233f320b9051c06006b4827e93620eac70e1b07aa3991add4369224892364e02e7a12038d86303868c6e30e4980e0a92be01c9746930289205730378afe5b893022e3a4390e05c146ccd5e0d80c82998820e46121f81c465781c74f41f808a5470fe0414050749b159))))) (b 83 (b 144 (c 7 8 [4,2,2,2,4] 0x1fcd2320fc0b0e696f0d2d568b780aeb4a2c92475390704e449b69c6d3f6f031a27243873aa0178fd1536b38c5e7ede05c2c3f80802cf3e028162e5205cbb5fad6914c5e090da2af1a9c39f8ca58d600a9f17670914c12eddc4bb3f7f09e2cbb5f1a4d6393248ccf26da3f85f7169071b) (c 8 12 [4,4,8,2,4] 0xd2bb07a4a578f4c60ce2e137632966f0875f51cc90e7e03087d13f3a82221032b17c50e78b807ca10c3dda483d24cb81c2b0b78952a34f424922e7f18c121f9d5248d039ec3ac825d58960fd2f457c14cfd46694b073d0ae1fe8a99334a1f9d41c2b3681a49461d158694b5f026d64b1ed7cfe084ac0cd36e2ab1cf62b0ec887b6f31d2c561d0aa7f9934afc3806691e8062201da406da4ec60e57b97348065e4bd3e58d21e9ecda1103271caa6519147e25897a34ebe34926064f435e722f8a62f93d58bf761663421bb17d7602acc183887211590e7f0baca483a5f0cebeb233dd82e072b091b)) (b 99 (c 8 8 [4,2,2,2,4] 0x3044b8f00cfa1e7a11c3dbc8712d762b1cbf91e2310f324a439cb9a286912c2b7d46819e9ca5f15b782f87e5622e68a6a1b83b1a5281c0600c3c5696018064e0192c3e7c270dc74571a7a00ce459370b26e00ce4f7364e1b8e806562994466010d266730b0187b78564745910559746ac9a413879240c55fda3c5587abb98535d15b225c908a5cc890854c1d1a09dbc212b033975) (b 87 (b 131 (c 7 8 [4,2,2,2,4] 0x5883ab1af23821124ca8f53e52240377aeb03ca3a2689aa2508e82e81e5b1370141d0f6dcdcb1472b1c4b10d8a63694f3452127964e9c5c11b685449deac69e441eae6dd5e3952605d43d1fee55e0fe4f7ab18104d3d176d3f0f) (c 8 12 [4,4,8,2,4] 0x142210572362920995e2395c697207e5772fa5c82a5976133e81524f42b83812e61c8270740d0873270f035e5af8925c5642108fcaf81b149751d4913a8160400ba838973e0382e8e03debd8ab3881e2b174703924441bd392403c57379f7103d245c394081dd4840492b81918b01d3724c084bc13995c1cfc196de7cb93705d9fa7016951c15edd020a922f621c417a59f2489f24ddab8419c4ff7604b729a7f0f9f4b2444917016d1b)) (b 79 (c 7 8 [4,2,2,2,4] 0xb12c5cd1cbb0934239c48e8e6428a7e14d1c39210ace215730458f6d17ca62205604ae15b990a480a02d585d9f02b88a73fcf9460a322985f38c3829eac9a805124b2fe56096e2fe1e01cc1a5bf8eee77a16496fe05711d12cfe2107afe8363220bd2315e4ce54c13a4604af5292303f61ca5d5ec447a48928339112e238a3a444916ee2d657210f7375) (b 103 (c 8 12 [4,4,8,2,4] 0xb31a6e07a8a0242089a800d8cf817389fc3db4711c46c715302f6e568e4695a022c67c0236074a457936f37910088da3a98091fdb416d9cf1fc16a64708af822560de2eb21106f1a2c85bf81245891d045330568729009ea387a2b9593e4a1205874367f37b11fc3a38804fe0e804b97f7d3d074223f808d8160e94b7879f96209578aeb2bb091190046dfce21e06436e203d4c47b14d17ce5b115aed14cc452ec1e326f0b2ac91b10135604a5c9a91b1590591710db958bd2f4ad6206dfc045c01910f3d05) (b 127 (c 7 8 [4,2,2,2,4] 0x8e0a02c89d4753687e1031f26ea920ac1415b3ba84c49621d06d643f1660c45332b056058eac84c6805c88162e1e8d0ce1e0a01623a4c887e2e1ede2b51c4704cf92692361b4fc125884e4a2084522172b474501) (b 123 (c 8 12 [4,4,8,2,4] 0x248ca23248b84975a52c458a3ba827c246ecb4e7124c0afe2ba48ea36d68926505a5171b00b093d248dc4935125d4050161d05091020a7e029a9985235175d43533a5891460b0568e6b3315636926f9fcdc140e9ac141b8dbf8190d9b926c6441b755111c6a750746a2e875d61c1c51c6f0e0a2bc740d848811d3791b102b4386c1453d8aecb75d959ea3897e7338ce462ac56ca3612048b719c74f4aebc0af67945748814812bb738d02ab207954c2b923c76e811d37178d) (c 6 8 [4,2,2,2,3] 0x46492442e4882f4e674a1196292a21b81710ac4ac1fb885c3d1c371fc3db46c58876bc8e58958438b91f221b6449f94172b00ca9bfc885ec48f2dd03621736e81b1171d378d))))))))) (b 99 (b 126 (b 80 (b 147 (c 7 8 [4,2,2,2,4] 0xa5aa0f1ad04328c86d0d28a283187114eef45eac5945b58a2a0cc822cca09a41dc3cbaa81e838b1ab72195a54ffa0ae5ca4548325c5417c2c11a597190ad0e55155acbd83450a28a01ba8061aaf8e057548705482d2ca83270b181570afaa4e144c4af63fe0f56c2673a2998755703ab) (b 125 (c 6 8 [4,2,2,2,3] 0x254b87a25e3d544bc7ac7fe0c5b58d5a496a0ee5d6ca52b634a362320d64b6a2ba0cb9ff6b5b2ad1a15aacd68251b133) (b 145 (c 5 8 [4,2,2,2,4] 0xe21525cee1c01c2c34ea4f8189283358935676b60a2ca5a97b1) (b 155 (c 7 8 [4,2,2,2,3] 0x358be0a98d3ad84a28c03330e144979f39f163d4664b9ead6cec6b31422c2ff410965c65088a4655d2d01db25d128ada855559a802410a9561c23a0804155f7d6903ac72d05a52ad289889225e1144bd20d294a04506d70ffd8f0e07a82b6877db1) (c 8 12 [4,4,8,2,3] 0x154ab4b8aa82439eef8872d841ad94e2a08627a105243d335d6509734a4c192e12b2aa85bb9ff0225b836902b8f0b12cba18d27b16418f443a1833878335ea89234a1d2e86439e81a118307b0e690ee5d543b154970c6d5133e11716b8f02555b1349070e1c56c4ad6ca5a05b1e67a3cf556925381625b5003030e00434814907b495a17c027a250d7f2641e21c74c446d6bf8520d0b3b4315))))) (b 95 (c 7 8 [4,2,2,2,4] 0xd23b14ffef82a1a1d228156902ad2030d0a4748abe188330f41b484e6db5850d24244a341a453b01937b5278b0a4ea0761d3624917a4ec2721e143b1d0326e474922da80711f15243b45264023b628214ba41bc386fd21a9ae6cec1d808ee098764b3e4567d191c0c89948ded431054ae22219b877112b0371) (b 100 (c 7 8 [4,2,2,2,3] 0x148d7f83b67d188652b67f072431dcf91a7a148a26e83620e4a40c3306bfce46543690a45199c49fcd30a3487297a501631209da8a341d00471a5314309c1498d2872ba13be81da8433b0876a522b8213d2b1c8187621690d) (c 8 12 [4,4,8,2,4] 0x14a256c310be7a1ad21897ed4477f0927506908180e44a469e86b4862fe194e48f4301c96d4540418de83304262737b0a5a80dc420d25a41c838ced504b11d40d5c2d40d24329ead4b56095c1cb503391516272b51621dac664c5d266082d21a105a61544694283469b507195d0e42a01af84494ad86e9900d8a087607a167d21030d041059484129895b8511ab659162a20eec7fc3b278d11aae0672ea00c54011bc283715710dc55bfff0ea37107f9070eb1a51d8eb038a2e8875a1ddeac4e506d47406b68893106b88bd410726a0d5f3b0ec15b5076620ec76d50419c4ad6168c36b88d4199b562836a8e0ab5b58a09564292214421610938623bbd397545)))) (b 102 (b 147 (c 8 12 [4,4,8,2,4] 0x4588b6901ad8ba0b1ee7c1d155eeb5bc7b0e8a3171a450baa61497484278b1143b90c587634da2291c3a836a229223a11404ba42228523a821b8ca412889a4c85909b5a46d075451a522883a520716620a5748d1d235145e8e97a494ca2a98011d235562f4ee651505d4074684428cc8ac4e03e2caaf616296a4a2ba1ae2c22290aadebad21bc823a47088a452d4aeda8337b2b99e3245b2cda20939ed9432b4d5882c71058e57322689c9954b983296033d31154bd55975945555bd87ee3858051a4cb2d455dd426a098f827eb9e2d5604b5b8e8799057c265f3956ea9951453f) (c 8 12 [4,4,8,2,3] 0x3f134dc1046bfd8a4b5724435fe488ff162c12cccfdde8a560755c3c2dbecb21632ae8baffbd0189ab20192cca5625922321e3a2677c9600c743cb2ae134dc1bc8958c7910f06e76b5236445d3fc503e7e2c182ab0b094c9fa281d0f15856ae1ef1d6a2f55dd4bd126bcb54c6296a082d10c6f22561698b221f161bc75414d0df7a41870af0e6e0648c3785cc8e7161e31504431bfe58b16567e102ae7e8b36a24883a21298aa7ef609c237b532d0467e1dcb42931038b086f619116076a0750c661ded512325a4a5a881432d2d45b1e218aae52d193713)) (b 138 (b 95 (c 6 8 [4,2,2,2,3] 0x4513596d43b6b0a6499396c46ca00e3c44f5198ea4e8b0608f743d3f0b51d93c0d78faa336ca47628c2625c4d4107123b435b022f68ecfe0dcc1160cc12327b515) (b 140 (c 8 8 [4,2,2,2,4] 0xea4e91244ec074373c05b2434a40e85896be8e038455f4b3fa75b0ad6f11d5a23957f9825b830343d0c46939c9fbf821232184221af8436f9207f4a860969c1d1a8e0e41c3b43086348d970fcd4a508d060e1da18431b524f6a096ac725591e861e058223a93a097c258591404e8a4b8f5bad4488a227f06e60d51c4e1f51c4eb6189d43e93c8c48918b2e8befa220bb4f6a751f434278d210840356c4725222e8847589273f03) (b 100 (c 6 8 [4,2,2,2,3] 0x5b81a1201c881fcb8b6b54109138072200612915b386fffc8b53061a6061a1cf14c4f962da8733f4551020a5cabfd967e4e1383111039139) (b 125 (c 7 8 [4,2,2,2,3] 0xa90841d41b5188d44b906d429d4c88e2089f54cd51c972480b7120d05cc3d8589ce5d4212d811c492e3311d1832d4e639c49a841b9ad84e35210626623895109c7a244a65f43e3e081c34a4ea773fe4d41d790ec799393f) (c 8 12 [4,4,8,2,4] 0x912589683a926c314b5108799578d7f9127157939c891c50873611ab38ba65b511ccb75226431af1aff1c48928d7939c86600635fe27395b0e400cea4e72b752389aaeb28595b5a8415b088a20321390e4e6042ca836a020ea42721d5c43941a90b539212d5644b418a71aff139cada88e812f4ea43b2d5640b5b3503c5d31c2d6ce78c139c90897391a889fab8b5af10cd6e225c7a7e3281a751974e9131c17102ed486ad65ebce401ae7fcf41bc2cfccc0687a59fea7321ed5827157f9fd790e1d6256c997371357b))))) (b 144 (b 140 (c 7 8 [4,2,4,2,4] 0x4db5210342185a3214490d5f16ca70d1c6d4a71d1ccc9b5a347126e57f134e4495b00423beff3b8f5a4836483931e5730e70600d2f9476447ba14769a27f4c2de0c7c18910683862ebca2de483b20c374d11e0da906b63141cead27280d074d3920dca3ae4b9d49060c69cfa0b48c47fefbfc7fc900ddc3f4700cd293129d43403f0d9f8f83192b675ab73d127) (b 95 (c 7 8 [4,2,2,2,4] 0xb53bb89ee123487419c39a4936b539116ae28e0e286ea4e0fdeee21ceb43b22470d273ad1d4fc9c13ea8641d6e56e7d44470c8715b9fa9832d41380c34ee2bed51f5423a9b9c330916c87df1d8f13) (b 100 (c 7 8 [4,2,2,2,3] 0x5a8cc910303d317b4281a4e0c41b1e3d910344e91d13900427c75a83106bfad694661889cb509488189803245fc397739988061a01ae7fd0a0e71f3f92091066bf901b1e729f27b551) (b 90 (c 7 8 [4,2,2,2,4] 0xe6fa04806018984e7259fe2dd786806730dc0601e5938e6122a8131e9fde9c61cc45b398716f1bdecbd3da1d5ce5d41cc791c1cabba8e2b9ffdb4285e9c5461dbed43aa986e2591262727e23d6ebc8721cdc345dd1262062bafffc5739757191) (c 8 12 [4,4,8,2,4] 0xe447330388e29b48c404a989e1429dec8a88d20493ead0695b5ac7859229f5d51d311ce2871fc078fad01c37e2a8fec2c071238a9f515d8304f0687393f10a0d3ac381a753b03462e610b96d98f129d6d45b0480601cfc184e723a8c41ca9c8a8ae873bd10ea3a60e6de5b0b2453e515d3ac184687393f5710a322d54e644880a4ef42748d78916f1cdd419b5710bf6f3a8180335a1da8987287f3e13af6b645bc8f0febe323d0d04e9a018980393d4aeda89165b9cfc9113b489151de8ab3d3f033111d7a005c4ab3f2775397b))))) (b 129 (c 8 12 [4,4,8,2,4] 0xab48087269cfed411a8e7e32571bc324886a910304ccb0e5bcaa601c31511aa0c646a9a832265a16c5842354591a0201be8065a2a1829a3f190455cb58b21d3e8912e32222a4b82ad219535076a1be94b520856146f71872d9b0c4ba5704475d115ab270d4418269409073f0e56aae0726201dac1c58928309297b5c934c7b0e2a11a0cd22b42a13230263d7183872d5f1bc620c49cb4225c4c6440ca249141a18878262fe0c4ea86213903b1cd5a6873076a2d427be4b06f037534ed484b24307a13df2d871d) (b 123 (c 7 8 [4,2,2,2,4] 0x5a809ab2d45a439faf90e43e58ee28b5571ecaea77e16924ae0b5c41d4187a309b1372c2474055c58f091d51d315e5d4593aac5d2b8925b16ed62c290195a7e5abe0b79601f285d19bfffc52152c760c87138573d8186b09033330e7ebe2d4975b5d09f57b57bab35) (b 95 (c 7 8 [4,2,2,2,3] 0xaacb24e450e6a055a449e796a8e0c68c0c1557b4cd938fb22c38d687130a8771ce7e1c2796208d24e091572f145ac388719130a808cb87748fc851af144c2a1161c6b099ba35f0830e43ad44c47151d) (b 107 (c 7 8 [4,2,2,2,4] 0x4797a7145e581adeef8f7828b3300c6a087330e72150f70e159b03919870ae7e1cc5b5806ab96be3d84c2a082859987391d02b927b174be539f0823a0985404ba8e25d446da50c474355d0317a3304c6aa6f6d20d4349aec99834ec998357b97cb3fab) (c 8 12 [4,4,8,2,4] 0x5f154882f859f974d43f29d223f150167e3889d7442aed69aad88b15c69cbd5358aa47438d24e7e722ad7cae5d350a87ba90fc545d353d052991f9c81fafb681de555909d83dafa384e7efe0047b9b2722d0e155f1f6f60fdef843f43ab691922cd257bd809658d356325d3505de55f19333562ab61a1a822351cc357cc9174d41ca98ecc9730da30e66a398a956e709d350e727e31dcc5f0abf86aa68e8a1a469a7cb084151ad3e4824cf2ac2ad21f81938fe349991222da47efe863d8c93d1573294153f0262c0d7c439da24049da273c2d9d8e712522d9cc3d246661cfc3daa427153d031d31))))))))) (b 123 (b 95 (b 126 (c 7 8 [4,2,2,2,3] 0xa5b0d83c190aee241834715e141b078e210414751c1b853303c3284b588519250b15b191b0ca5b4742abcf8b6024950608ac4030e32126836b5b0cf6b092565162f52ea4d6c3f0d82ab83821cfc3457710707f1eda8510a0a3b2700eb6871d002ca060d876c4f4077b2b6975f88c9b1fcfe0c1fb6aac785b106c6e4998345b28835b5749) (b 102 (c 7 8 [4,2,2,2,4] 0x2bd78414d14c7f4a7f3708eba92158cc1b0ed789a6e1ae4cea35a7ca2ba08c7f426bad49065a53f9b80741475785d17208fc41176bea51693365e046bf0907134091d330af426e1ad5d2408ca41c1708e823fdf1920ea6ca26abc0e1241723a126a3abf683f070dc92248ddfc2f1d412943a2ba48b8ae0dbf8123a49af9b05) (b 90 (c 8 12 [4,4,8,2,4] 0x4115ef7fcb5331fd24a106eca9a157f85f2c32a695b94a10d8255a1e5780c4173125fc49b9946320f1701ed66cbcaf7294c3d24a4cc125ca4df7c5ca8c567a5183812b54399bd88e9300f97462b1436a4cc39bab89a0dc1e1c6f8ad94240dbb465f72b2d534125e1b81c2b99a140e3055cded40f09a1e107a12d11420b84d1c29461ca5e37260e21cad5e43a0a3cd82996c507904be1dad6141472c59fe60db85602abe8b890e6095a0a3807967f8ae15bfad72dc45acda0c082f531fc7f02e0de96a0571071da5e23cec07535b00281d10303719d17faf83) (b 144 (c 8 8 [4,2,2,2,4] 0x642406932586e27214d63f57a10ba05714283baf01aeb164e09ba237670319d5a1b034924d6b932f0ecb75f3445637032dc8e7d428121b888c94626a14cc0ef60a1ec6c68b89260d428b90a76ce0388e060388a4dcc2be040e22269264dacbe6c0fc0cfe4e06e7d42a2429fc1b032f0ce061cf76b42342da9ac63bb9740a7eae345963601015f60d42d18dc057d8350abe2e90a0da3014047f37271983) (b 96 (c 7 8 [4,2,2,2,4] 0x23c0943cd87bca04b1e9315d790e6f2e06cd65bcd97887b53505711b50dc0e0c1bb681c37b705cb03f830709ebc7b1463c68cd8c848680a0161f44833d21c3397848179fabc18386709439b918ba00a0ed6ae0fe0c7d358f490b59b02d097a1ce6c328f2f8385) (c 8 12 [4,4,8,2,4] 0x6e2f1a95e1a85eca6e06096bc2f370d42f65499306c1bd7b8414c138a2c0335d79a8ea328d833d2214659d5f064e17af4051254424e2ecc091caf19cdc92419ca21459a9edb80a41ec817f283d1817051ca063b0dc33c90dd37162e5f6f260d88e6a016f7fc0391c6f5e0cf619cdc0e3885d1d5c4424e048e921dd78dc5795e5fc20a1cb035e0f6bc6f167135303fcaf5bb642eab88e283f5b9b8775e3f83dec19384905124bc7d1395c836537022a311a0ad9034902f278f05c4e5117b29bc0843a4c696c1ab295e4e668e0930e09051a89a7e8a7fea4bc222bd065e352707532b)))))) (b 101 (b 130 (c 6 8 [4,2,2,2,3] 0xa01b10e81b992c4f51c0f40cac28c8d88b12f344160a3b5e398e6140d01474062700c727a02896af0313cf8461197847366c87a02720563a0093a192c1ca585e912b03d30b0f) (b 100 (c 7 8 [4,2,2,2,4] 0x43126bc4ba18e42c0b85b28a2287141a5e1e248564965bb02c06978790a00a4ddc980200aee042f2d86d770a370030a371cc2c3c9c6f5780ba185958fe175a8088501390925b1cc180149a101e0213c20dcac8306ab40d00e995f4e02e5616af8d49154863d098f1d) (c 8 8 [4,2,4,2,4] 0x20a3a146f0870e8341428242c4b39a1473093d0874b83370e71a10732710b858418d472b2357a172ed0aaa7610ce405240188d5bd90b707125e1596d46bc490a541470e4018d7f9f6f42f1cb88fa82048b8595883029bb782e24c0802c6aed051c0902e86566f0b428085300d1bf22dc245c14589b82d442dec8ed05dca0e24bebcb12480b8dde82f1a6e1531a510da089c4685ebec51cb19f5d65))) (b 107 (b 90 (c 8 8 [4,2,2,2,4] 0x2c280a5d470ee06209fc5f38962d920c6602820a8e0ca41abd188841a30585d12c43b94ff97c773fa11ddbca104a16f43f7103c5c1b2af3342b105eaebd2b050704b090961402bd87d18219592c241e0625ab42b29827e90ac161c2b647fd6ac5051c2c013e973fe00596b4e415a3ddc2b0bd3082817d6c85747bebb8076701e3eb46f2085c19061350fbe2095b28a14110b43c283570537) (b 85 (c 6 8 [4,2,2,2,3] 0xb16d2388f1a2ec0c47272eec67c8d0acb1af239ec0f8b030b09f351b176ca830d55c0c2ed051c9c10828af572fb107) (c 8 12 [4,4,8,2,4] 0x5f239fe876401d7cb147a1772c42c5f0dc1b43af90f628e0a217655a0351d0aee20d7c4442af81a85470500e03c784764b123bb8b1032f82325d8a3829f80ac0cd42e5faf17c2e6e388345f1389b620a8e01c1b115f852f572c4029fe7c7f075f15df67f17c3417afac45c2c4faceee158287216075e11b4a0e4681834034bd9ca4fe15eac5f136c7440aebd7d620e38998282083816c42d1c57045561406a157c8e33e98038357c9a85673910e0d3fa157c558189c7e1fd0b8e29d780a38287bd81a4287faf42e881b33d69de7c4b929b8882b6757877099f1dcdc0c2ec445c350d013620a7fc1342560f030b8b))) (b 103 (c 7 8 [4,2,2,2,4] 0x5044d57c0582a46c4930be0e3f050f46a1615ac4b13f4d0b7261d28eb6220185572c49a5881dfc8d1fc07b7859780f533f96203f4d2f46160a2e0f4ac225f3503c1c838457e15ec234ae6f023eabc7f710711aad0705b44024647d3d87948fa06372f5d8b8737d0edbc11238728f295b851d) (b 97 (c 8 12 [4,4,8,2,4] 0xb8b10146ae341838d8be0b0e46ae34183a383505371923c24b280a6e2e3a29ac457868185603f4d7c2e9a6174ade01f0435c8f848697a50acd3017305470028e850077405ef493530f3ec091734caae5855f58cf90ad3094e46a0505d5e288e46a05c1a505c4a9302b9838dbd86d5f588168f37839af0d016566a0609e1401dd1745d654924c935f006ed633e365695ade6f164383c7d094bb5d9f1b00c588c83ad85883ae80f71bd85b78075f3b894ba1a1b9940b7b17d620e01053f) (b 100 (c 6 8 [4,2,2,2,4] 0x6f4697813763784e0624c69a85da3d6e251b0a03c6b2ba48d8bb1ec3c6e7c270576e15e06ed241213a0d762f0f030d) (c 8 12 [4,4,8,2,4] 0x361a351bcb6732bc8e1a1130ace37abc1252015bcdc0382af3fc0266c14732f891b1702f1a4291c363c745d8d8bb03c67bb81d30d0cfa62481a85d10228f4a360a5d83717355d0360e4286c24a440d6e7c428d922350306c2b2f9a8b70a0e0a0ac85dfb708aee34298364f562d9587107248b70b76679bda61e1a5e06c140e0dc5c73858d214920723868eab8478521411f4c3c374457244728b9ce146c078b80f17856f15c19c3f843987a266c6ca500d5f4c34bc0d14dbc42af8d9a835abe98570f6f10a0f730350b8ffe14a1f7bff3e44962428bd2998048cc1f4a2e398d74a572f071b057b))))))) (b 102 (b 95 (b 126 (c 8 12 [4,4,8,2,4] 0xdc8d736a03a65253117cb514a825f311967c947f32818488b7f05c743c450a494067a116ff126e8611817c1ed40247aa57228d86e17cdc5f2886e238a461543712a09888717071d190223200a2232195b624b51b8baa211c523002820b8382500a0988e8226d004c42080a3a29986d551b57d1629807cfbf06ffc44449280d6815c1cbcda2e17c58ae992aa9c985d3f0eca663afcc82b989f8aebeaa05eaa092b98c5a8805cf5f80e0281f3e4c9906d3266221126255fea2014149) (b 133 (c 7 8 [4,2,2,2,4] 0x8c6b8e998460e99ea83a6f0c50c6623a4c78197f0578eeadc864c43046474cc035cff8072e11d960232205a48faa924a21c9b2e1ea19ddffedc482397b50a1af0311d446693aa0c4b73b4d067becb551937) (b 77 (c 8 12 [4,4,8,2,4] 0x6cc4cf1184abc7a194474a18abc74291f841014745330af9e1f91c57033308fc24692142920609d63fe3349930022e46298364d0e9245c0aebfcf49810927e6317361e03a335e0c81c1d334115e624e23822cca09882e0e07466bc6c33031431d3fe781daf1ea27fe8e08f5e8a7a2f83a826372229542841233311d41b5ed1eb720385c6403c215e5e1a6be6c9caf0d32600d68b88e83da924a19ad4325a865940c9bd04225a9bcbc8c09506d4de1045f6a6fe11d1bc45cd8cbf8361d0374b260be374a061946c3a2e4b89e84286bc9c5effae7fcfe5e1124c5c6e6c24e5c0ca10de78cc3308a85443323ed4937) (c 8 12 [4,4,8,2,3] 0xfe3fe085349af1262c0dd795e5f3101baf1d229988ad911b5e063f23a49595e8b0320ce0a090316459048c29c997527144088dbd6a0c575269211d746694490cbf9b81d0106c92060e8810319a4c9926189240cac7adc864410c4eefe025f806a533c9a0f9f93006b5249449ab524199277cad8b4d24c6f14526b4ac19265a40ba2d2794ce1e6e24814e4ea526bc2b5264c5c498b082624706c3a0da2d79262ea4c0d24ac2088849170714a2e8e126114199004231662228d20349af2508e820a2114d318b105528d56d78ea50c997a8b4d24c8c06caebd969424a0a643d8b7f379b2f)))) (b 107 (b 129 (c 8 8 [4,2,2,2,4] 0x310182e28988a2074e194a26203a50c4177097811d0ba9c801d0664ab4e3288c4e51a505031bb1104bb20b0700f4e188584d58ff98d2828c9f842110ca362686e940f248ae1b650d26fb1ff0666c669aa26209b1e2629535dcb9ff3ea7cd21605e474a5705038b006fa1100c220b83ed807189f6f4110bcae0e2f4222f4c72de14428d29f9880bbb1141084a11914d5428be86ef4a556944a51d8ac2e2c05a8a340ba541051d) (b 147 (c 8 12 [4,4,8,2,4] 0xae7e45104740b108fd74104748aee14dec3a450b2a574cc25bda2c5d459181fd586f0b177b45a68018b8381fa58ba2c2c743c750ae0ec78518b459934888161595c0d752408216177b0711645e88b8880b7b29c22771a4a7a10b8b0305d76bc0ce7cd2f628c58225114b422b8b49066f628c5a688b0322ca505bbe673c8bbb0fd16223d9327e0dc5a8b2828c58a27f424cb78a249102a23b14444a50199411d31) (b 141 (c 7 8 [4,2,2,2,4] 0x4c932622e8c40692125740f00c823a62264580f5a4b01d0911038a5008e80eca62837614c741d453daec24ab91426249142659ff560fcc5541084806937a0c40e2585a381d22a39988a528e84847a503a4a08311b06e9427038b05) (c 8 12 [4,4,8,2,4] 0xe88c02239240c248af9e222bd5c92060ae3aee4597c2c8a6608c1c16310c4cc0185a48635fa6a2118c46508a020b473325c0880d950c362eb4c8ebc0b088165d03492f03a0b2485709cf0300be109007c35e2ba4918f611c074e188eab88e8a1882e2ccc141193f327eaf016060ea9c493f318b004061de3cce750751616a3a605ca1268620bd58b0de16f6062603a92460eb3c66f611ab86d059193e0b08c92578113447822688d9c0e2c143c22a182f84a182fcf83a83322eb4a48884ba29543612458781d2e888051d51492302c1f8880424a08fc01470b1d0fa1605074020b318b2e8564945330333110c4608662511dd5328485e51498b03bb)))) (b 103 (c 8 12 [4,4,8,2,4] 0x66160c44407b7859c816112500519170727e62014167f2e0286e5e9aae0c8019fd592634cbc0c5d340bc0cfdfc7f2b02c6213016cf0ccf8171201052509a0b170fe5107910f428844fd34fe6272f60061e251b833760de343d1bd69c838fa0247adc2503ebc6f022f4e41e441cd381f220dd761b8ae06720e2e1b8376f510df1e3712898996f064f4e4fc77238f55e995d89a573706447fefd06fd419892541311d24c23998086376188afe52bd4c1431bb2545) (b 101 (c 7 8 [4,2,2,2,4] 0x24b9b86e5d395709b05371c872f600f36462b02cfe058e9c80b781e18893498d092ae0e72e61c976370c4e42f0c4e63c7418abc6ce6038c55e560aa7e170f397b2bce64900a921e24b8411b79266cdc010972f931748526ec1f8743f05c1c8c3c329f9b80e931080e273f49395703) (c 7 8 [4,2,4,2,4] 0x5b002826939315704d7b1949b166224423078bbd95c578b82b97b298c58d82f4885e6205cbc155c2f0020a2e0155cc62d240c124492b22c3dc2625e3d874038b0d82250664c48e8a72e61b802230f02e46f60061e37170ac3707a698c586e9101c458780988eb78761b8f60e04cc405bc39488020cd994506cf404e4c5cc04c8d398b910fcf601e5e02518b31037f))))) (b 126 (b 95 (b 87 (c 7 8 [4,2,2,2,3] 0x7f1c7dc3fcf9b83d0d3fb681e86958051c12b8874017f310c40dd7c628643918e21121c2f36189fc1ea81e370da2e11c38dbca7a2a5c9732e1e868740123571b0dc31650e843310c404333771b50752f4f9b8c41baf8c48b01d50dd26238f46e2391808a82bb94186316ca49824db725543f8307eda31a117526cad25b5749) (b 93 (c 7 8 [4,2,4,2,4] 0x2d8483c8304d1e787629c3831cf5b991132e873717ed24fb242aff2ff28b94c6b8900f728ba18c9172335f783787224690061e146943839180d713486e91b3c1d3e08b41d18503a7c3bfc5e0c316b9b1b104a60093841c4b4af846a50aad316195a4b6afde08d07ca05e0c770e0ec8c1783699b49) (b 81 (b 129 (c 6 8 [4,2,2,2,3] 0x330d8091e330cd1f0e0df28a32e92118472e1299da82ae5214257ccbba471056923c6525b519) (c 8 12 [4,4,8,2,4] 0xa63f098c90e0f21e641fef3fc3c139a0267c627e86008024dd18a67f320ba388b668fd44bf0169490a60c87a396ae98500219c7ff090383b193130ffc470ecaed2a21a4140524947aa38519046ca3dd74c2802158046c328fa20d8376a5a8c838051b23802ab81c05a5248c8b0141bb57110f32458746d04691a41d17298dee8428a66a42a0d196a53321271403d1805c424ad68c030ad21a5c42e8fd2238b6a6031a300b88766414b8a2c53191bb522c8ba501f8a017169cd017c52d5c5b4710045d1c00c39a471b5313f33)) (c 8 12 [4,4,8,2,4] 0x85124b5311583d6d0396b0a49bf2510671249141c0d22b688a620a61c1b1280aaed30a02126fc118643c5700526844983690153e028377e924280c380c98c280a0980b880a476a6e5aa1421d04145214c28fe43924a5b5bf0716a2ffe43864711fb8c776bea624a0d809504a68e198de0da883450c9240b839180e209892805414281c62670e023f8fe0500ffb7e6fa883635414cc061c830148c013e8128094704c4640533b5371d)))) (b 87 (c 8 12 [4,4,8,2,4] 0xb639755a8ea3a9c8e36aba1ca4c3514292ea12684db126853e1f6b7a249d48418a480e8d8e4c4068896d260c24e0c6c0149090ea50989c817bd17446d43f542d98875010fb1211314906e31bd0c446d5962c6d1b57c2afec6c338e994e4c418ad50c3fa183a7d00b38d862012d50c3aad42ee4e43c3a9c823872a8eb72362e684b911b537002da75062da2dba9c9e81ab50167d21750364c06c9af92649d29f4c40d499d4052454294bbde921245c84068d836ba0699c165eda33c842e90b485ed5e7ad86c3116c1f7a1f81c6549374dc84e5d4710ea5f2e188e8da3684875390f0d4b57) (b 107 (b 81 (c 8 12 [4,4,8,2,4] 0x4b82d7c621a88535655d21412c2b38627e4b8aa28c3999b90a096159c85408d8fc01d7f6c6712bb9b8c812bed9c20999bc2b28e83108c1c3c03c7a48178d03bf1191f65c1c251b1f4408ea08fae2966e0d8fabe0d98822502ce6e3a9618ae5022f9480c28a805533295f9902a99a08b833295f67091445f9949054054a57e64011982a3a438557d9e151449017b677191a59414c2a286e22a48250923d265c1f4dc747d3133510762eb4a4c686946a05249f090061456c283434b2f498a181bbe97403062e8043c33878a81be48ce147731191b8b) (b 90 (c 8 12 [4,4,8,2,4] 0x4700a8644999888e218cc1c5d07f7aad0739bf0340e19f641fecc79880a3317abe3b0723014710703fd98f00702e0cc8830e32624aa220cc48e22c2e62070f03623e950cc40f5a07e4a620d83c4808894311c490139e86564607841ad4710c0e2191485194ba32510a4e11c1d1a1a5102a1e962483d0b7a389044ba323496eb5a721f84ba3bd04a963f89330b096020a83814258082a0e050a2620512c04172f83d0d680e051834a4681df4ca144c466840fd44c51a364541dbeed83c7de81951038a32e1b0ce2a960ca84318f338937) (c 7 8 [4,2,4,2,3] 0x58144131083c50b1b8041c01e2403c79780a077d3700e6e1d9784a2383e940e7e16072fe19c1c8c3c8f5f81e14045400a159c1984948da7e0aab4b6095ac3f876d474515a160506871f52942c39510661bcb01318b))) (b 103 (c 8 8 [4,2,4,2,4] 0x85390150abe062730a0d110475f0d014059301b67690288c28087242af81a2dc2888851b88be80946c3c6efe0946c7f110140d028dafc2808a8004351c940b85804cc010dc9a2802371142c390c9260f0a8d8dc1c0375a022e0e41c22b70a1d81602ea3f8641db384ab7120dc5c220afec827611c55c4e4c403c22b603c661c4385d191c940718887850643c53990b390d1d) (c 8 8 [4,2,2,2,4] 0x1160c118a9d9d41120302009d8a85fef0ee8c834701672ea1b450be2ff782d6cd2af262888b433680802221cba8238e82d98b4c5d285f5b5d073c21ca18765320d1872ea474500b0e21bbc1672690108eb67792e16d2af262294402228883139750470619f248518cc886920e4ce021e2a05e0c120245f8c2f67ad82fb1ff10ba249231100a025d17b6ab8b60905783693105e27c92bc2802338a95a5be10f8b931b0d))))) (b 129 (b 90 (b 107 (b 77 (c 7 8 [4,2,2,2,3] 0x3b090861c15d6e062df054484138840c3c6709464665bf20a6ae83bf0ef23fcbc19b295a8517c836eae438a8ae0182cac670622378ec5cef97a56ca08c76de1dcb807722a58ffb7c05d2af8c8cc118e2a210404a35a8e19c295a510757a1) (b 95 (c 5 8 [4,2,2,2,3] 0x9a670157fd0e6936b4d9046b59c1925150a2d9022be7893d6b3c18020c9892e197d13) (c 8 12 [4,4,8,2,4] 0x9cc40aa58082517070a2620a818ce0e04c57962084c2401899461e3c14441ab0b7f0fa1606258174a3e8187ea26202cbc3ea58a83d0de94203d2c67418312c322612d83da0641c2583e78068456240decfa60e067d9072e4ee062a1422a2863f6c0c4df4773eadc818d752109c3785819078a31e16764693bf84151388a24e6219e8428c7c1857a13919d7e0ed7c81170b15070131bc11082a12c2e0c3c3897c2e0e4ba101ad0814292ab9350e508a3b6026ac0b2b41830830dae4afb405c68464bd68380c394ba5d0831df871511))) (b 95 (c 7 8 [4,2,2,2,3] 0x26511915a1319010adbc008051b491022adfca062182212808c82f2b6f0550620cac83cb490ccb8408a84e4406c04abfc8309998321b250197f28b9066e809066e808d8099dee8763692006047a056f0764a320ed24812be0e265c1304e241500aca023604c946705fc41a19ba23ff018d897047be33d51335532498bc1823df154912c035139454832b85467d5056f87) (c 7 12 [4,4,8,2,4] 0xa3149856a19c8e5390375b0e03c5c1c178d930e419430320fcf2b4e41c0b8782a3989017f6f06fa5478ee518931124de2b9c86f0bcb82a273782a37ca009cc48de8715ce485d40c431d46602b900c2e41c3b790600406ea37989cab88701007ca0ce5601f2f6a8626e4874997c17438594233c48840dbc871d40331a139154b))) (b 96 (b 95 (c 7 8 [4,2,2,2,4] 0x1169016d4695a869046d6b6dc498082f96db8a06684b70cc18120f1582919cb6702a4ed21542470ab8142a13a11960a13adeb60ed42d444d43f1a96a0aae24c6a6582e7ea8561dc4a10272f6a20ca64e09d0b48260287105cfd500405cf15874902433ca72f422e0983c2a19d54240ae78114f97a9d0da8260f692f40ec539e0baa158785) (c 8 8 [4,2,2,2,4] 0x28a815d243cc40c118080e4280aba2dbc1b0541c06fe00df4366f006fa0885d0a07cf822717d1b03c7e7d6f154b3a40782d29420f0715a2539028356d12c44fc0280f5b425b88db418d384ee285112f570a44b0b0522b55d0de84ba713c48620502391d6858384621037d0d90701918d90701c7978270f12e140302c1c8c040325896022586c05cca142b83977d085ed2aff0ae9c053e9d97888a81184704050f1b01e0143c6cc69421038bb5)) (b 93 (c 8 12 [4,4,8,2,4] 0xadbc038ce394b124de431bc3cda065e125d4362143dbc055c6f00f741b37872962b818780b9583dbd747525924074d8c1232b34c17070f6f0424e2b124461e36022a158212b014ea3792512621e07163788333378d843e7ea906ca0d846de2a10a4987cf09fb70334b28438db2a9cd9382e870540546edc44dbcb8b8138ab7b38836587711250f4a5603646d220f3caf0e670f2d) (c 8 12 [4,4,8,2,4] 0x278910ba82177028310b4b024c187b480f9bb51421ddc483fc3ce43903cfc85d55c21046d411046ac10baf29385ba5c496a42017970c6e69c176a225603931a52f26827317f0917fbd13e89712710ba8172f69e844e47b50f1504464baf2847a4f2862fe1082a3e8588da95857390c5fc0913da87c590624b2871650a5b565bdff510364749112bcaf651c55d4c75029176e472322c7a06d24deca378498d106de36caa7ca7e8a4810a4151bb7e50896a4b86d25443f91d74ea3882918292f1a89204b282857b2998e31a8e149f4091255c16054cac4d375fc7f136d246de728462ad51b11ed2e5016fcea57490f2d)))) (b 96 (b 138 (b 95 (c 6 8 [4,2,2,2,4] 0x11e86520750ce549032d49202fa31e229788a5a918a8083b1a857dc455a9488882529c4bc15d91485e15a39307014e639807cac1438e9146cabc1493a321cfc57034931) (b 107 (c 8 8 [4,2,2,2,4] 0x660208b4e7e223b8140c3444b7e510d083a202054840c3d9982a397a17072050f57bd83aad02e391d770881fdf9282fbd030557022fe0231f063a2bc9caf2f23918a88e390e404284eebd44228a0e458222a00945fc014455d242844e4121d44cdec199268408e082ab839c107a0c54418027352019790e5ed3a8c78e988bd20a882e5e0a34272230eef55a0824ea21f97c7c595e379a60a1ef60720eb60e51eb43911de852228a044470610c4401cfe01c1a123af1fc47230f150b) (c 7 8 [4,2,2,2,4] 0xde163d9141c0080a06160484482ab46cbc1c5c8b0a27273cb228038b49310f74603011a715470d00483cbc6c5c105eca715470d0364a03c8e1b01289c9167b29c1a2a0662fe2d8146a0d22856978e8d41a4507068d38e844351c6f0def60a379a81d0ecfd5c0287abdec0469d1c54340d450b4b))) (b 95 (c 8 8 [4,2,2,2,4] 0x3b1232dc48ada5a80614678680c027a03b152717d78e22f1c4d4240db4ad43b2e83b0b87f0978c12fe661cb555351279e13808ac2cf82a2bcd42a0b8340d38c4e7c983d138a836890d6361b9e05416d6fc195ab8413878335e3d15010724c065dc4c6a01ad4e65f96450020a00dac28a3b5448e638c3808e988936b031c7991f80c34c28c5466c18eba5c11191304434cb80c3b5144c99a8859b6589b69931126202139430a3fa30549) (b 107 (c 8 12 [4,4,8,2,3] 0x295ec8a351c838451c83bf87b9b1f88b9b1fd1828558c86c4c7b2f55d17363d95ca18b393102a1b665141fab88e8aee0e228a14734df7f88e459b1f82df88515efc855f8290a5f3627c242f853517e1e2a0fcd2920745f970a722222ee7fc038886da5318f0ab0507239ae5106989b55c0c3b03e943914a031326d9687398f1d1540711ffb64326600e94241ef60781e0913124e62c399891ca164878a81a9f284fc0d47450b3051e22cdb9742332b4050a909b49b114e4cd1c43988aebd458284c5089c2c27539888e2707150f0761167ee66c8b0589848861115c8abd0760a2f1121dee6c0766684cb873928403d694677c999158501) (c 8 12 [4,4,8,2,4] 0x8dec2a3d8418b311141c346c229988a334706c1a479ec06140d0f7325c0d0a60e0da30151d15244522c510da027a45804c451071b0d036720d847db45458fc3406287328a19264d58a878d8f606c79e80b983d458543450c58011b068a9881bf8b61ef84af159f15d1219008283d0b35014cf9f2b80e117b022b63a0d8123d0d8280c287a01e3216113f0440fc8e7232163a0760a161b054f404340b01416325783a161a5c8852382cd81be51501454b)))) (b 95 (c 7 8 [4,2,2,2,4] 0xbd01e888a01330728e39e07ba338de88178900b64170094802430333af19cde578250cbd19c1e4e462526c152702a4e1e0dd78273c3b0bc5c45d91480571a333070711d6f1bcec4511467bd1057a3a52059fe5e0971a38901ee206624d9ba2bcde7840917465ee68717a0a2f518b8d833e6e0c0a0eea1a80b364d18897e5af0349) (b 139 (c 6 8 [4,2,2,2,4] 0x14de45b98d4450e8686215c74373c1717516ca39ab9146c0c41e110e805cd5c3888885151c1cc7a34450e62c341ca28380a3901750729710ab87597328ea578280a637a218b03) (b 131 (c 6 8 [4,2,2,2,3] 0x3a85c00e9c5c54750680a2f177b05c3a23e24118bde8a87b170f0722c389ecbd1647844bdd1998e91ff867cc8cd94050b8e80988f61d02f0f71208ad411d0845404535d47) (c 8 12 [4,4,8,2,4] 0x175f1a0d0f7ca077501ef6890549115dc72c9101f64a2ca4dbd3102ed1af238f6660145c1c89009888e007bb5e20a3e882e452e80f272f0e83844d280504079c8a98868d88168d791c2be780286239cba815890548b7a16c360e1e09112010e8a85ef645af170cd9e3d8a1171d39314b0afba06ad8020d08a1a010b0903402068e9ec3ae781a1e2a0d9d475094507003d6875d4e4689790434028e114cc07456973c078a9ec19c6a25141d88b47431601c5ca522c48e9c807a2c3ace43b1ff03d32721a328668a03ce41dcf1b013173))))))))))) (b 124 (b 123 (b 107 (b 150 (c 8 12 [4,4,8,2,4] 0x3fa980bb11bc7f1b539100311d282cfea6175942d3fa9a08469b07c8d087f41162e21fc047ea4176c5c516458bb523eca007ae363d0f52e160a6a4a9fb33a5dc44606fb52efea6120765a1e1f063912a4c606f648a5cfe6318dd57409b6827225281bde8ba664e3befa92d534d04d1308968da3295dc5160b49cc682ba05a0171b12a4a96f2344c9c7f18ceade090b44d4e446306dd412131f6b013234716836fe3f888162d34416ea060d844c7323f85a630eb823ede136b04cd12d19a26bd630725622047c60a5d14a16fe4f85ffcb43788c4d8c9c31b44ea5660b78ba7d18e944c7d34fc051fc5ade168982791631ec2d091185) (b 130 (c 7 8 [4,2,4,2,3] 0x15c0baea9c5f5b94c34acde0be52260d6acf42405d4ca12705cfe0d112b06aca33e586a56036146b3601b0a359b1582af8e265b12640cca45d544db89f6fe1e81c3400868ce230b4376360fe3f938ddd8ba0b32d8b588e538fc1f9aab93a685f1709c0ccfc9dfdac2e44c72061687e0e4ffdf03fc5d3f91ef43933274d0f) (b 145 (c 7 8 [4,2,2,2,4] 0x9909d950a0785d0723a12686583269b92229cd594110d022bf0a0681e0617c1c1a037d03d74ab11a105d2390a6a4f569ab600cee112ed39ae5b014bb4e36175a2071b14cf4340fb280a655301135772e86a47053f4d2b) (c 8 12 [4,4,8,2,4] 0x7c4e9a1e5d9ac7218ead344c07c18ee750888e170bbb5b0cb6bc92c41f060f80d8faae28b10fadb58a5552c60d4c2405c68981e41d89c2149980eecde0f6ec019e86ec419ad9767a088d8f84833269c867b5e941c6cad95743d024635b5509dd69a0b6aa1e86c257c16e0c510971b116c3776134dc3c642c46cbb3d0907b763b906bb62b60d4aab66b99c6cac5d8b67f4e1711c1bd493a687b2968329b8d8ca853580be106c06ca335582d01b2a163e0d6c034a575feb10751f01b2dd8ba03ab3d0641ad5b28d8482e6b1bc27421e0d834163fc7872508d80b4309652b8b)))) (b 104 (b 95 (c 8 8 [4,2,2,2,4] 0x238756b24d6cbc1359cecfe34ca56c9c1b2a8240275aa73d0daa85b97b3848b9cacb15424c547a4d321b835b5f0df06090ddcadf4d06cc9551ca5e9a02f68aacdb3848b83672b2d540fe3f7c55cb090a4178ed4e531e930fb4f9706b63a3f88f036a72706b60046cc606c145c95cbc5e4c1f8d93b5dd8492709a521104c7a1f54424134d1d1349c0284c9dacec4d729ac69a6837051b277f4f) (c 8 12 [4,4,8,2,4] 0x14024a4745c950945526ab63c3ec183844756c0ea689a4f6f35815d33067ebe9102c1d995348f55291d5b63007576f1b43a368362c5d86bd8d8535dbd8280d1d0a40d670901bc6978eb785e1ca6c7433dedaeec6c5c0b8141c27d4d125f2a02f5dcfab6249c530d8b01c0706a995b121295c14756e4c0d6a716b6170ed8c951365e120481b3963415345c449463c05e55b1d750242aa5c257c5d9f9d4933a8dca8be2ff18005e1a1c11b5fa57b0750951d5829888ddd8364f1609cfc750924c13276f0140700c995a05271b4f7f)) (b 101 (b 152 (c 7 8 [4,2,2,2,4] 0x5d8b42d3b03d762e4a8b45de2851907fca8a65a5e126b4829e76c609e774606dd817c58689e769153931ec3f924b45e76092029e607fa6dee4462db92b3e2db198a17db8b6c6a6127158229175db1013960bdd8c65db2ae802a1a5e951ac206dfe2c07aec141bb113436fef628a347f4b0f46d3c06ae7fd6d2e05e6c9ede3446cbb5b412c4fe5b91951f) (b 137 (c 7 8 [4,2,2,2,4] 0x4581f8b81037323446c921216a685a95156371771fea614cc61a02b83710b96a2c0c29bfb2c356320ec57437d4d0212171d2c4515314db45da9268d42e3eca1753445c9d087895ab0cb421e14d96ec4ca0f440b29ff23f1ca23a0ca56ab55156ca9a0f6301401b2deff8ca1921ff23477038f00c2c53511f3f) (c 8 12 [4,4,8,2,4] 0x15aa71fa541e25554652b0024601e883e6e1a8bb8136d087c3b2efe458bc81a1254ec711a2f62b1d176728427fca86447b00a1f7b19cad945ec46c01fc5650032a4f96a9aa9a2362787f14c77446c26e0474f706c48b22f143d27c081623329f8b7655d87c5c170239530cdd4a0423018ab2f633f3b05c30cdd4a04cb620689e4644ab403816553225021de28d153408ecbc962a856ca0d8f66c5c759c24318c2a65a07b7c740f0acb447a9a04747b03f82811da79f86bca060d6f4a61f813534b1d14c05a59f8ca02d2cfe5c7dfc0197861652b0f8ce4b91b2c17b295903ca3a077942b670f174d))) (b 98 (c 8 12 [4,4,8,2,4] 0x1f3f1968c34230561498a34987e2d030fc7e5dfc3d1683d611701a069fb08b4ed9c22d9c064172cfc7c2d1eddb5812006ca9a6be515c72bede00e56766b05fa24d02f0d953b1c92a7b0ba2f9795b28b88b1f13aedae4c044fd37066b116d683950d6831f138c9366b7b0225622c3428ae82316bd9f0fc14fa3e304ac9d95fc6c5d83ebb1b063db5d17a2e8dac935584fb203e9331d2ae84e5a8e03f4a08a660d74118b11b160baec998e8c00b4aba8b1f22c5b0206ca4a89c0d112546f65032552c3449c22565a41aac9168c48ed8cfc572580d5d930ec0186a9cac018686503a7832d5f5b) (b 95 (b 137 (b 80 (c 6 8 [4,2,2,2,3] 0x106418e9066bbb17c68d087aec41af9066bbb8f174037700f03fc9f03d385f0ebbe8e5e28ba0501ddc4d09e04c607c0ff08f2920d758c0f4e0bf1f4e113f85fa71dbb84e5705d12b) (c 8 12 [4,4,8,2,4] 0xbb11cd38f2b2c45702074ad260ebf8da06658e213c095d3820e28a3021362074bda62eca14eab3208117838d958b832a0dc41b01b6dd84cbd4086414172f1b54450b16ec47818ca52562ae5d384af872aa865a74895cc80bec67d54652ba11a7ca6986cad342aca851b1192ecbbb8ff14e52515f8f2c4832b0f6ed94254c49e983b4e24f4e440a70326910146593171b006912ba7a1268782686c53261e1964eeccf0a227ef628fea73e19eba176529b16b)) (b 134 (c 8 12 [4,4,8,2,4] 0xa6650aaa69bbb03336651d13e09dbaa8647abe06f1576104fc4f0dc08e9760d9593d4c298182895828ecbbf83f2b20474179f9b44095d3af83d2b1353c0d1f69e6d4c6114ff8aa2b3443d819b1d13e68d39487b02be2e06b2c9b1d0fa0d5f38544ac1f66dc462e39a2a23a9e76ce70bbc7f01093714f07a11533fbb6b019b8ff410745c41388bada33947fb298a1da2c2e0ed45c67c38e294b581b0c832d14fcb80a51677125c9201b2b6af83a1f4744c3b61036daa22882c085d17368da47fe0383a2e32b6dd8293b0f41d847d36a881d171b53c4d9e93d1c17290553b1) (c 6 8 [4,2,2,2,4] 0x75541e2e1d81d55176703c0fe57f06c3a0dbfd884e653fb584997bfe4ed69e0f0811d00d4c29c7eed38071a6be54d))) (b 92 (c 8 12 [4,4,8,2,4] 0x46414974c91c341f0651f89971b12ace0500c34a12a8bef60fb4c5d9b651b930f52a0157c3f1f19c678d1d194b08c2188c3b268ad9e5c3427c34161d2907f12764d19324cec12edacca6791ccf367ac204e84120ca54f63e1c8e8e503e0a0b0f7b4a80907858ea58095f588ae5d15c9a5fca0d836ba8b1acbc3c090a5ca9a0f1d9317cca395631a3f55053cab16b0a47a121f88e1de54d0034e3f3587b0b783f4bd286d2a4a8687e1d070074a0702c35996943654286ed5c46b0ffc3672caba28562d60e594ac2f0f8b0361a0701b39658d1d930aa4d02464747d954b5b) (c 6 8 [4,2,2,2,4] 0x1e26df40cb64c9aec4b100cb17d16ca4752c35a7872979b0785d07a68586b0f0d0a5020f1d930e46bb12547214ded2a373622e843c028d8fc0dcdcb8d3ad39014931f6b4f7f))))))) (b 107 (b 126 (b 140 (c 8 12 [4,4,8,2,4] 0x78f1581f83896320bd2859c806df49cc4304ec6c14960a45c760e0bc6a29052d371c41b29258971e258161e82f8c3dbf0d3912c0e569c82e0b83e09180817430172b068b66a4b0b3900e32258782e03bec49b84b8f00e4b0f05d0c8c047c14f02ca723381a16860681a761694aa89b1919c0d0b43174e4d58c6719cdc490673525be85d0e3c12cc43e17d905c1a020dae9c80dae83f7d0d353f814d3a581d7cc5ff11b165dad2240e03a0835f45c8c44711f9174e14f72ca6a0b46c2d9702b4316ce69d94a4963a92e329c9e867cf7d10c72021a0157a863a85c3c7d112303) (b 95 (c 6 8 [4,2,2,2,4] 0x2b359ea3c5b0717b1ed77ecb115eb8d83f5b8f1110c191335829135b63065621aac4220a589e9b8ee27a48779771048cab63296c37973d03) (b 85 (c 6 8 [4,2,2,2,3] 0x2d8565b3306603b1ff1e96d240b8d40c1940e856c136b3916202279ec0c359a8927b124f66a8b410522e3516e82278b85111b) (c 8 12 [4,4,8,2,4] 0x428d84c3d0d8481b8057c06111b01a2e359a8921b8d96d7c1ac4d6d8c0dad888c9f8068bac40d6c8734a067a058854335b1866431c88805d0a18f40d6c214c47d173701a2e0693e1405620a7ec1a7f06a29d919c0614443f29866fa05e95c4390d031b7b16216529b83f0b95808078f74a1a2e1ee94d40c0d1998c35110342e35035b0351f28918432b010ad8c43278881ab2a193c7a248f48c0c2404cc4e4b1370350a022c754f67d0154e460280b4a2dbea480fd53d86818fe2081434208b864670185111b8b)))) (b 129 (b 102 (c 6 8 [4,2,2,2,3] 0x31138ac130d8cb4a0ac365e2e0987d711b697b04c560918307d380f91a5051b8b0560d20a36cb4e0d92e26e20ad7bfe0a13492d) (b 96 (c 8 12 [4,4,8,2,3] 0x363b8231534be818b4169a44c5604c11b9284d285014f29c1f160bc14265a348a1131b415c43108c2bd8d8173e818460e11dc411851b04f1b852d2841e18e5cae9c54a40cfa54a53969f87f050fc8c7b1689b480107a265a9f0a0d85a42f6d49122d2783c8511190b4493b2aa1407237d152701b232983c227e089683600db42e7af629c67eda90227f3214e52364bc2e845c852242246fa2a960444e01844bd5c56d08677d111505f0a717b1be7a2b02836037d0370a49112d35) (c 8 12 [4,4,8,2,4] 0x2a408e0455f48b12e26f7565499411939f92216b489616a3c4d3475a1534f0460a751e8358f01444050996a68222a560b6844b3ab487d4b194a47d271522c2d15a885a521fa59161e9693a68781e062d248c680c5a9e0f131a80614cb934ac0f2a4fa0b44c65a46493c1e3213dc50ace0c898a8972b118ab19134d276309e2a15ba82a32194ad342b18d1a07258a82b3f45a681504b3f7f4d4fc189069273f07f1b3f1963d3db41a81c962a1b1107d4d032880e0106cfc918b290fed20ee2d349c3f82c7f01154b0f1f))) (b 102 (c 8 12 [4,4,8,2,4] 0x12205a108dac7b24b49392c4902f16462604931138b19408aa8b891196902ee2d6f6451426b60c58b62986c170313291520fb6b5832d24eba720cb026207d5f116a544ec54949454c75116a22294be831a2cd816450054596a47c310051d04245d05b2d2eb29ee9c0322d2e4601ad88b231ba522c8b3d0a5298b2ead85852754591033174e56c39528d8220b4165248038b230ba160465266021145172b) (b 99 (c 8 12 [4,4,8,2,4] 0x2eb489c0b2eb783793b4aa81fc5a68068a89e273f1d646950c0fe3cba9a053c64e2a0629973ce5a261c8059f9387c19a9ccc88ca6a08ea6822d11ceb223a91c08cce24222d3f354503e8ac112444b617e2d0c17af8134714a996848893f6d84f3f56a265c1f9387c5d1124e7ea72202607020980c52a61a80c1353044524e7e5a9a023c73f2b422169b27c683f27a6914b407c799446069707e4109e41ff8213d38ec1c06ab42c677b13c3f27118d034464d0a63cba0672268274d188981397f04774e0086b387654a462c03811f5c61141135dac7538ec221a81e24fc2c2f034fc2f417543152b) (c 7 8 [4,2,2,2,4] 0xb64505c864c8a2121152c5ccc042903685325081a06bf8a8780d0bd0a9932069aa89c816e9c542d35650242dcf5116c0ba105a5e2e3285aa20d095314e17a10a8781835051e80d8b092f5140d02e0e02034ec2e165e818a9182e3502f059fed8b56c8b16848520165ea7513f4501a5206818620b3f0167e25818450b29a71511))))) (b 95 (b 138 (b 137 (c 8 8 [4,2,4,2,4] 0x513fbb0a82f0335126520281845b14717d262686aca07023d1883a0ee4c3bee1a81835031fc08f4357b86a062f9f98fadc8074fe557c3102531bbcf0314c1e074a407020181b710ee79881e4e241e80ebe4a933440f2a1a07eaa6a0be760300e9e0c543514d1c4d291340f26ae902530a69c44fccc473a815253a81891a920a07aca70246a06be0263a12a60982a4a339894e22753f4363) (b 92 (c 7 8 [4,2,2,2,4] 0x24b0824477a2071d24cb70397430ceca7f17cab2f2a2a196c421c09d64c14b298a7ec224c66ca95248184a948958103970ca024ac492a1acebe1207a026623a4a5514128e88a20d16c7fec425096c495256057c2ec54a40c0e20db7a92543b03365f00c1a32c4a9c9cb801b1004f51d06c985494808340d075f671b) (c 8 8 [4,2,2,2,4] 0x22812004352606af85fed13b18aa183f0fd7e5c3a8e834240a8e87ec6549557d16540e81e750d9301a0ebe360cb1e2a319ae18e25732e0f493dd890082fd394b18a13b0169c350c547d181fe7e29a2d943286afa180d97950902f7106c980d53848d41ad398af8db38180a9b83abe8aca8e88129a5c6c0c04c092a4acb9fb0bf8a1911d4a93a837d7228a06189972901849511c57c088dba54e6401c480453637d12663537509b1))) (b 102 (b 143 (c 8 12 [4,4,8,2,4] 0xc113ca2369062f261ee6c534f417517c7f9b15326ca15326caa6d21157c4f1d4fb452264e0d945d22ac7fc6517dd7f82717ae832a3960a40218c4a2866fe2e7cd3ee226d72a06414455f0aad2099b0008b84424145eca16c65ac94a124c715f26d4c247f3ab5dd84e0cc93cf5b24c277f24b5b69ae1fec7fdd401d483aa2b7221243a2db2c989f5b291717ca92724c19372dd29fc050a74b26921279e5316d960c93d371690f) (b 133 (c 7 8 [4,2,2,2,4] 0x12c182e049a54c095f552845f3f92abdff3ab88be5349690645f0454d84253ce73aac7fd22170934211ccf556c3cbb04ed32a11c646aa484e32d24a19c2762dca0420ff7ea0ca88e9f45832334a8460495417f05266193380da5266630ee7d1656e5c4112c7fc67262735cd7330ca893e7541494f6b) (c 7 8 [4,2,2,2,4] 0x4ba88d697bb30ca848be0f12ad8d612ad80fd109259fea6d24e17612865c8835dca848092ab1ad8d30f6f7101e2e5b13caa9b091d06150a7ca84cc193ee495144f02f421e50a296c9b2a9429b0be27a5d30f6913cbba12ed544f9b0927c4dd4b48054f756b499305f4f2a8b649fd9fc8ad72a34fec6e7f24c0a30bf875bc7f0ead878b92e405199b09254b))) (b 126 (c 8 12 [4,4,8,2,4] 0x68575f93490190d24e14922a2aa546e1b8e84b5f052be06a984b080c46aa90c219485e53030900d9b153549b15a116e5770cd8899b9583055546e4e5c5c1aa54962a00e5c242f5b44f0a0253d42a61b8a6072e36fe014642a0343f35cb0292585011b096023f8c53f0d09611c42ac63a89e750905c068a65c6ae206894b1ff05f2a159b128bc28dc9b580f29098d79a01d08293197dc4d4253d5720d11318099981ab9251103cd63563cbc50d6c6248b96b632f9a822971e10af79e249955c24af8530a2840d950cb931c18361e678941b276b935b) (b 129 (c 8 12 [4,4,8,2,4] 0x67944993258171d854d126353f8a19317e5085935713d359dbc0e81d61891304d272a0764dbc6f127940c21684a1975f0be26a7488e8b81ea5c09d08cb093819131d7f1518c859312c50addc64c3c0f134920cb4d3c4c96326dc26e9978674bc6b4d3cd30f9353093423503d2c151253c4d7c5501fba3fb79da93421513c1e127b4db26157b58f4c8327cb84910b63feaa25d244f941e9a2a8be429ff8d2e26324ed20a874418552e3afe07e4e2e8e20aa69e0f0da270e1656d534f07c982a0ca6e0ca90f10b529e064a46a089254e8527055f691b) (b 135 (b 93 (c 8 12 [4,4,8,2,4] 0x150482a090d136123a08a9ea65493b58855f0a4745f079d8d60f27c4fc2a44bc85a983535b1d40d9780d1bb70f00e5224985d479bbafc6c7404b3829894f8daf8b8b6188a8975f0902a1b04cfb44349704a48186d850a94f488bc0a8b3fdba6b69dc996376ee21e248cd4f1850742da02a28a273d2eda9ee2be4182f6be51425e1e04f34854b2a485759b4f5322483248a96b0d530d600a783ea512e24d9069b6b344d1894f852769) (c 8 12 [4,4,8,2,4] 0xd0022a4e02ae52793b48990a6b0d38b366a34869274f09e0f6900d03605a49fcf2c25a986b4501a8be24f7ec22a8b62d9f88a5b17d51540d978b96e140bcd83f4f4b00be5b3b0aa848360d2d85c0b80c4c0bfaa5c78fe01d2c362f7e098273b0bb3806157245f9404547415116841241aebfdca1dd75fe7e0e94c4a9d6c54838b85131103ea511118db22503514971329690d4270fd2c3f355b0a45c09098d40c8305444c29c60cd40f4b698f01a0522a8a76114097d4b01d3e522ece08a272aff548856722a88d8856722a5827151526d454f1369015f)) (c 8 12 [4,4,8,2,4] 0x6726576f1bc544b1be4c2419358ce061f9c49ad20d38a01197f1304c1d4ec05276b9349049536916c69a4b4c980619ad898260766b431324cd6922a0b3fd4e7f0bf284b0a64d4c471f93b5b784b09a6726ded2c21e03a17b91ad0c6b4945048131969026a62703a12ce0324c1e004a723f28989744a4c9a989a49cb8649da401a14d66ab6c60482a0d848182a4524d969b0328f9b67091701e831b2a896558f155ca02fab07978a4fb3c1b26b625c0366c24644c1517e86658cc19a806a1864541e3252eda194f1b695f25)))))) (b 99 (b 137 (b 138 (c 7 8 [4,2,2,2,3] 0x31d2ba187e5f9508e1a14d1e44251062b2a034549a993902f41fd0992ca2667e8a14c7e01a5f22150343750ba293a9034e0162a9181036505e5d9714e521f69c0c557c5d488c71548818155f3b3f35) (c 8 12 [4,4,8,2,4] 0xf2f95691a4c495750696535ca83e44450d25f2a139feee14058150d3f1ac02f8c221a7e621fc8806ea05a4c224fe0c9e16546590d2b0a4a35644d21eaa064ea29d0c9f3385bb0038f913a878988a09dac1e62128d21f220559c0ed394cce4a076641d53b3ddc28156cb380d55451ce3e03306a70a0f8c5149433b4879fa583f890190a6b1a46985ab2700a9c4a4cecb123a8340c7c228d20a8185dc8ed67555f174033f2157a5d2147f564e3281a01d59f8f88600c0df90fe242c2f29b91932eaabe4a10a52757b2e8ba7e1ecc41a5da71ec7e1c8a818ab3f3bbb35)) (b 122 (b 144 (c 6 8 [4,2,2,2,4] 0xff2a8e962a92dbc4b0bbd25fffbe95496936f9104d3f4b3105e539375046f60c372f69a28c9327d7150e465236f0397b24838ce9655190d) (c 8 12 [4,4,8,2,4] 0x6f3a88a151bcfc37a5dec34e4189d40fd350a7f8d1913026934f490073506a3e1f93c68c84b97313a8a9b830eb83f3519430c22a9ccb8e12307f566a32f62186a5597310a63142c9813bda88f60e6a0d45251ec27b79128b5203f83121a889bc498d68c4e3583e9fee63ae1163427a084f234284f231a264b03f1a6a324bb5c4f1903e9e1591428629117a4e5f154b02f8cc790c54d5f414d0b7a35433dba8095f55820ff1fd58d672f61ba468a04e2a462faad0f5c6bdb92c390a9183e5f3519110d95254321cb784b09a7894930a62632728a255161f6b40988939575b1)) (b 125 (c 7 8 [4,2,2,2,4] 0x2b04dac2b4d3f48a14269c92a2b24c6a2bc18904e489ca784e3567113b00d2515d18727b0ae451c12e24232a183127b4b250cc7b97264e4acfc7b12d2a2995c88969585022272b0de4aa0e089866190957b1e7b4b3f4f7f026820f92a821275093a96a838ca8992c014992f65ad3c2b7591b1) (c 8 12 [4,4,8,2,4] 0x3b3f9b82b67026350ad9d0c0dd40ace6fbfc0dbb02f5f07d4367034e604c40c13988342fa58348d448449dfe14118782083d3d0d9c0d0375150bb313ac48443a92b8312110aa2b310add42b2f8335a1a86ce08895431132a15a1cb989d40c4f027827b317f04c25ed897523e1950c9212eec647d12dae55049519cadd6c4242589a6a06046bd1bb389a26a79c9d8261a957f86b02910166a75bd03430350312d26ff2af612dfc4d033a8194b003274d3914dae443c7514d366b12d826b0f91b16f)))) (b 103 (b 102 (c 7 12 [4,4,8,2,4] 0x9503c741d0064966e04752a12620658431950a60f1d5b09323950e206056106f0601878eb78b80148cfe1e0b9cbd86f0f0bb080f711ae44632ad211e0a404cc75dc9180e9988c046c5c01912b01b07d269ed72207c2f276b319501b011f037120d80828d6621ac6c6b4f912545) (b 105 (c 7 8 [4,2,2,2,4] 0x4b8f4950a3890d02dd8c8be1d07e172a26a84dc2387dac3dbc1c83fae1a224ac86393d2ec643d1762e950d03e2e7f190906e35f28f81e948145d7dbcd4019e0c48e94c0ce270654fdfc0d394043f890ce528936ca87e1f8ce3cf6562e8a1f92aab5301a72952727837278a8150d395f0f4de17028275f0d0f69) (b 90 (c 8 8 [4,2,2,2,4] 0x6f9926c292a911bcc40046cde6e0021e2ae595757f0153f4a81e95916f11f2ee50565576ea060dc4a36390c9144509b1567099512b0a451062a269bb7c78090aca8de953702b0b76134dd77c615aec6f5a8619864bb1bcb895ed1586e2bca0dc549a6f397b02c02e52ed9cde1e2e0794c4285c1a4abe00c5c1c8a91f06ab85bb048c19fea8be120b97c1384406567e2a05f1bc18339554111f54c3f89ab85955b) (b 96 (c 8 8 [4,2,2,2,4] 0x1ec0d950fb4202e8655bc1f48c2597153da54241b8159786efb2e065b0fce454bb2d81a72f61f4340d05812e57d172dca9a836035ec946f3706dcb2a128dc251bbd8010d95171ecde1f942f61a721f8227d3ddd8112f022cefa5088f11833f955b8507d1b7b0717d1b1503f14ff85b7893859f0d41b231bc8e177f42be8260b0d956905c020d01af6008b96c9472b68c16d7f0862a4f6913e520d5b9545) (c 8 12 [4,4,8,2,4] 0x3d82e751514cfe298ba28de14dad14620dae206152cb0f7103d4da5d4048f80b75010de165e15a28b8da3fa78e93aa7a98fe1b53da42f55ad93c2ca86f850026f857f1d40f150c4eb2a29bdb4805ca978b81f938a877059f4f409e6e041ea79f8153d0f31691f40b878a89e7ede0d87ef61fa787e0fee4ac72dc878aba818171505c13c046dfdd41f8a8ff2ade3e6e428064980dd4a5008017f1185072fe0d42adbd8d6751fcd612035ad6c448d96c1881ace475b1185950010585052a52f0360a022e01afe0082c288805b5af4d406c05fdd401004942f0b171f0d4338160d2381750315bb))))) (b 87 (b 101 (c 8 12 [4,4,8,2,4] 0xff352616259ff260d0f6125c86231a9b86e610dd375d8ad5c0216eec571604b0c985bbb29d84342b16eecd52429ab8042b0a235c17f37035f20696cbc119a8b8a73f83604249a834fc5753a1bb0205c645ee4ec46c0bc89aa356f09193d514acabb355b2c458b2a6e442aa6e4c6b3e1213c4f530788c0f9b93098d5a41a41b38d4decd85b2b5d8a90bc5c1b8193b165069310dc98343c1b3796cfc0ba440b6d9307eda1aa742005d48f83ba9710921f237a06c3db64c2b5d9a9422f03f8c0f6d0d1595) (b 105 (c 6 8 [4,2,2,2,4] 0xd97490725da49cbae1a034e4f426c5d2424d4468357b0d3d09407c9ebcab49260786808d724e1efe7e3b83c04aa9481e1a0f893621787c98b8391f152811fe5356f) (b 93 (b 131 (c 7 8 [4,2,2,2,4] 0x3d918b922458b878388281e628b572442e079880962355d370bc6d4b8da977101e5e1a62688b6167f0080d0f2f9101a0693cd8548597af9a8357b458b11cd48540418fc82c0f0d2f1795) (c 8 12 [4,4,8,2,4] 0x2b5d92440b68e20d17d6d63532a22cbb2e588ac15bb1b00d1b670c5626d97951771a14aae152f459885dd2bd9740d8b1b057a1bb490365e27cbcc4e20bcc4da16043fe31a52f0d955b172540afca92268db2e72624a868a8233708c8689035ecac8bbb1ec7f22c3686546c04e2a911f02f20ff50a46a448854e4a506cac09591776ca17afad9a8620c6c56cd74b96d247b2781f510148c7b530020a1e6e1b57c2d9cb28f61f62360b8176529c680b29c6a7d6c13d257c1e25d5d1e4fa256c49d7653114c020254e2c5303e621b0f2f0d9569)) (c 6 8 [4,2,2,2,3] 0x1252ed252a04c95912706b792a254c54428a54c5624e0092413950d691023f1b3780d390483f395b14236a341a725b3f1bbb35)))) (b 83 (b 105 (c 7 8 [4,2,2,2,4] 0x9701797bb1ac24d42054a3b39a300e727e8a750a4bb3f339d4339d9d405b38b84809f25ac128201312ce369d9fc542f9d9fe8514449fa4cfe1ee4d4ccb17936123e4484455cbbd9fc35aadb4f7264e4188953e48224327151569b3510cf64612a15f07f193ad087b4ca8cf173f87be56907b69270d3ca1dc901753e508b2a1ed2afd09c8ea24c9c95a1690f6f) (b 93 (b 135 (c 8 12 [4,4,8,2,4] 0xbb17e846e14508d80f1504b3812229288b750b0d49dacec08b6b354297f744551838d85cc28081f4a8efe048be111a8bede1785f4612ce5da84220f1ec1e4a04811154be489f01a15f1b1700568e2487fc1777310388e42877464707188a73e4e13e36475d45af90263b3845c4b38b8ea763aa985ad90a0bc2c1785d5a98d617858f8b64d99441c529bd952ba01045125e4e048462a2dc19ee047d2451b9ba15f0511b5d0c45f138d8081b250a77216272f0f69) (c 7 8 [4,2,2,2,4] 0x19dec89311141c6c4508a055b115fc078a8be8a762d83c3a178f97c0f2fe382f31a317122a3453aa98d95839150eaaeb64284a2e03c5f541c84ed635ae9a8a55f35c2bd82561ffc49fcd61422f0a72215ad747f0245c04546b2d9ea5f17571bbb)) (c 7 8 [4,2,2,2,3] 0x6c2d8549654138946c443d8f68b22a884407b480924941ec6d770a4539054451c845e3f511444fc3048d430a011a115394547025c121544c445071b2acab13044fa4609d0b4caaf8951d75))) (b 131 (c 8 12 [4,4,8,2,4] 0x45015f0620746938d4dc41054b5a5404c5224f620d8dc03ca84ec5d41d1ac818d910a71a3d838b87f6d1c5d41b170aed22b8b838780f4d88c35fd570e9740bac55c27a9ac5743b1a0755caa2146c861c469a3512454e853c2fb68bf422a06da4508d8b87809b845428c6a413c28c5b458b3ba85e0b15431a15f005d4f48c6266c5c0796d4c0f3b589623b3109b2f270ed7cd441af87523e51a66c693fa7c28c958918835f1b005d4808bd7e8417b8c3c07b4a7e266c5c1c428d23e429394f94d70bcd86d48bf8a16d694f02ed7631b2b2624c7ed249ba803d550ca407f490e4c5c24d3c7ed20744c1d58a54b1379317047e51f358d61) (b 135 (c 8 12 [4,4,8,2,4] 0x45271b114ac6a1762a7d224fe1f9da29ab08360ddd9841bb1750e31245124455f38b48453b113aed21d90312b66a3f889d70839f1b22b6b48d21b14e7c2f46e06256e144db483a624fad9068a1da0c74af9c8b6dd1c82f1b786ee167c6c5c5b26e145bdd24bac98261b1a6340903ed0d889b49887d3f2889c3f088e84e3ea0d8a28176911a2e1762f5f170d2da178d851b044dd8d8245c7104ed3496d0bc5da4c458963db520c14f7f85214bed2da4185f11368d762362e8b2634aec208b9fc74670b9d22783d9da64c4101d1b41f50ac411bb1ff06b45910c526d2124833145414fb17501) (c 6 8 [4,2,2,2,3] 0x1149c6a138d42b1a84e35e3b8ff3b2c5d41d4ecd584b12286b050dcecd42dddc297607a7c6c6e2e4bac4d65b7503aa7d08051b0f3700f69978e40f0557b16993)))))))))) (b 126 (b 104 (b 103 (b 140 (b 75 (c 7 8 [4,2,2,2,3] 0x1f0be377e15b82363ab5c491a2342dd4e40f1123b362257bf22b42ca75f5e94f38ad1da110b38b85a3050d148d0681f259f1b295d5fc0de78b9f902e048c33849282807a1c7802c740f8286872315a16721c9b819c92193e0e85dc9287d110691c2e5698e07f3707e5023acf6a128b437d35a942beff04ba29f15ada6f9a1bcd8d88f0b190360eda878321b216773) (c 8 8 [4,2,2,2,4] 0x1c91e39028b8161a4a8270d2d41efc1d6256a4e6e0721ae60468e1b6a163a3a863cce680514e699efc94896eca8b529469b92a1d41b8e2d7dc5ce4c73f8142e22dadc8fe05116d48c2c7c950e63667890c45a12e67173f978b67ca539c4e78378d09c0b3e4a82ff36da28b626e401eb4da892f05c73891d399305312068b5fc6e82c8c4a0a0d85a523e9b829f0764741e63b726efacf6a22264cf1207c629e377f0a4293107dc7670d7363)) (b 152 (c 8 12 [4,4,8,2,4] 0x31844246302eceb2b63a8348931844c413c858cbe112ceb622fb2a06932226305cb6a5937b09fb9930c469216345001496fc5d7c2cf4a557e638134d8c90657a371cb2563c44f514c1b108bcf80bbd8d96c4f958900eb6b3265a13c846d17c34d51b53c85338e08bdc2b8488b2afa3186b882f8dbd8242d115f41a75952d40871fff44163305254104a361159c95179ec6d7c5c04330e52a3b814cc6ccd05d5c0d86912622d965d654bccd5a8cd7b27e54ea3602128b675cd339132a4a8992b720840512b52322425011b451f) (b 144 (c 7 8 [4,2,2,2,4] 0xe78e0323b6b8224fa432498040167571700b9c424055c49848dcb5a4593180b9ae9044b9932d1476a27a3c3ec7890b807591295b26a63ab604429e10c8e639a57b0dc224f89f13265a398649e335fc72737b011b) (c 8 12 [4,4,8,2,4] 0x16c010884b26360e46c479cad8316fa3d6c5a3f8c6b6b545258301fb52506f12011c81d4dba54ed46c0e98c72115064fa56d3c04433011b7b0b61b1113e011b932d24cc68a2186e11008d852128cd056c761c09049cfac98c93cd74adab8620d0487507188449308834d7312f18c0d6c9dc45f56c310880d112f1d4046e54398862e0cda8d84f990534f0e4a98df56c74232253f2a4396d6a3a16ee64c3fad95c19876345ab)))) (b 123 (b 152 (c 7 8 [4,2,2,2,4] 0x1ec0706c22f6be088b803f4a33414075c6dec0d86cabf8f62547cbc7f5a80b952bad9fb19ae0ba94338386d5c03ada341b0d952f005e7f5dec6c064c3f0a51f1b7b01f0d034fd6e55d4210d422419fcc91e2945223463fad4041ddb20eb726e21f926a65f97c4e0106e4dcc11b50045b6eb44256983c982a082f29088571b93172d) (c 8 12 [4,4,8,2,4] 0x1cdd414dec3c2e5a2f8171d010983a07f24ca825f1db32024b6a1d4f44f7f17c33b88081a1f3db50c67b560b5fc8b116ce036a0eb4e16a9b280a8b169d465cc3c2424ddc02337b002fe12daa78b57b0b4cc930cd6a93a51680507168caf88bb51c80f85f25ec32e6278fe4a076d42319bf833e9338bbde0808784f4abf83eea05d5e4eac6c1271fae820b5057c1a998c60468cb526829e00e0d1d17c7bfe3c0508b245aa79995e8c75392d441fe3aa98f8d7412f95e4d94458c7932d0b4cddc168caf80a02e9d8cad53c9ab8781ab524d6a31eba096a10b19985e6357ab5b)) (b 107 (b 143 (c 8 12 [4,4,8,2,4] 0x37a57b06e321b8a9f80bafca4dcb41700e7e324ca78d6f619ca4810d150106218d285431193f0c62cba02a4a8618aa42e128682a8b270f011f0512509cdcc40fafc94608c9b82974a1094c4baab031257b22c635a1a21d822a4e023a03abeff190092827b855683926b082461a95682677dfeba0281d19168049405d0473fc52ba0df246220ba4ce2e6c2983494006e495dc415d3f0357b0a454898bd90677a5f1ed04310d016711) (c 8 12 [4,4,8,2,4] 0x88311d1ec2abe720080114694fd7c0c40333463f1d2505f694907a1e0fb59280706fc6292d5f1503a82044242a021287407155f0d230d7412e5ac4f1acb5c629335d0bb566b16c1499a284a5b5d411f0dc0a770b69e450a8f8448a9f86af82535d6d3c4f19a6e1c290f84f331cae83325772e41cad94afb2892052ba66b756113725394af8a819d086772b60ff8c95ac44d4630e46ed7175aec618d3c7c2e8e98daf56821b8860ca5d447c1360baba54307a430ccc96b198839191152e0c96c38620e42cc6862d4f06e5a1ebe0fca24339062325d228f8412d636b13)) (b 99 (b 133 (c 7 8 [4,2,2,2,4] 0x5b1145f2d69104fe0d482221f694f0651a2d16cce1c0ce3cbeb61e067821cecb408c914ce9d6c2289eb662fe4a89531432342da2a54c4cda6ac0c9ecba2da29990c2ac828d6d3a8413f1786b4ca86619c48da99692d6b) (c 8 12 [4,4,8,2,4] 0x756b0d666820445599a542d5c19d5a08ab272accdae9c01fbe7a023300b157d1d4b5adcc19848021e4ab5b48ea2d0488afe22c04994135b484e13f495c99225ad056c22bf86b2d3a8c441109c425cc12c5b4cdc98155585a7a40a7866d60b4a40aaf88f416b3fb904e11a314821a317ca6e69d6c24a5505320b4952ad64ad580cae90ea540a2a090e9955decd8414ca79ac5babb9690ae12990fc412d256e416a09c66dac770d65a523101a1fc707f378a9f7d157335)) (b 95 (b 93 (c 8 12 [4,4,8,2,4] 0x90b94f9511eae2315ee457d74909e9316d233c9342b95b09e9243883874945031252fa193d6c4dc19070e4f1b99143162f8b8242305c31994905c9e36d20d9256c3c2b91814a1af892af2e10c920b0e24ad8010d802af4218a640129034023686e62a0b7464d94e78b63d56f3c46678c495cc035c5a49e13baca9126e807cd996d13f9eb60e712422775264890be0a1e2a689a32e6eab81dc439eea6504345f01d7dfe08215b1fff502b42415fddef1b65180e15ff68edf7ea97260ee8acd93e8995171b6b) (c 8 12 [4,4,8,2,4] 0x3481a3796c52e49220d72361b7e4a47ca812b4852461a3680a6202868522e360209c1929690d44c8d948c5cc2e6e11445051045e1cb60046edf4107842284946c55cc74490952a1fc54952b525a48c3424b496c692dcc8fe2a1285b8f16e8c64b9956b3505f4ba4b496c1e47a545b1c72c5ba3196b1303c0d7a882be359391882660c877230d0b83202894340d208b877fcd8335b4383c2a118cdacfc713741a2e15951b11)) (b 93 (b 127 (c 8 8 [4,2,2,2,4] 0x36ae0d9c89b154aa4978623a14a367236a4c68f6ad3a96d1e18843318b0e86b1b2da3dee946b26cc6562402850d8ffe8b382c10c6eb5c736ae348b7561a78cda896b0aca92a3486d5e2c571d1126904cd88b690623aeb4211393161cbd8dd28680873c922a157f89c4b426209eac270f708d6a15702e1e2844a8332f60c4028bf9bd95651e89dc0f5a18c482e426d151b01) (c 8 12 [4,4,8,2,4] 0xc92e805c20e43c5283d7cfb11cdb5bd8be6b1ad7425094d6721282812fe022a0244d888245c555c5b0e81a6945cc469018b17c3901150b7c234c686d5c29c2f028a16c2e3a0862f368a6222af88a1b011a4b6ae0e922d8b6ca1a5142abe0b85f12624d8179bdd1a4ea230d9c90681896b1b435fa5a4338a913362e627505c42419074255dcb6863128a35c422e21ff278da4e438a84155b69d425176b1b010d75344ad8094145b4887dd3483a2f41ad8af362d85d581117448a84489c6d7418888d2da020ee83277f0b97dfe43892f6b0d95)) (c 6 8 [4,2,4,2,4] 0x830d4032a730947718ca8040111000878dbd804808d8a80087dac2a7e1b955f0d00d95230981a4a808d8390d01b390d731d75))))))) (b 140 (b 107 (b 96 (b 153 (c 7 8 [4,2,2,2,4] 0x6711029ba3d00d247f018ce2205378134492009823ffe3602852cd03cfc0694374b018f8fa149f50c43ad006fb7a8e4399d823eb054a014de04229c94df97a060e6b48a22be8887d448b423b24503dc1ff29ad01071140202d2808f0fd81a08f485ca4293b00d430f1be083822664054211091f4dc2a50c143a1a50df43d2c005f42492068780ba58d46bfcfb7a11030b) (c 8 12 [4,4,8,2,4] 0x5b034f4034146c9363fe061e83e6a0e6ca9722b38f4ad8c1150c7c4b10c3404228e70b014b1a88a0d80868011b0052c6a0da113e825a1235a65366f96c7c2706809e818a84043400ea42e02961e4a0f4a4218f4a4ac3e8a58c7d329147d092e52444d4449247c8908cc83c529f58c433980949a48e1a086c3ff7f0d21b79fe1e971e18ddc0e3101806a4a28888a0f08a561b3d290a72b65228f67a3b9fcca1e022480f0da100692aa1d9ac29018792e1d8380e64ac9616722840e2d0e24a221f828d8b9fb3f99419c14177fff521906df49c509c4572e65290b4148154e0b19065f65c0b4935097a1251c8fa97004977d1d674b37)) (b 84 (c 7 8 [4,2,2,2,3] 0x1ac0fc4634679e994313f4301aa81e07b59186e35a18493f110fe4e044c403128086878d84643328010d22b386f63fe1959c7f7a10d8c02118fc3c7f37271acca359f92972970441d879c8392e398d19e65090343d0c3712b985818b8ca42c0b87868195812b58480591846ce1199fae04dc1b61643338b91952fe33817a90b1d0f4b) (c 8 12 [4,4,8,2,4] 0x5481a1e5483a1a8040e041f920181e160e816066e00c344ccda0b1958520885e7d2a4040c34c48102c0785d1802361a048023a8587812d0bae041185879ba583395849ac1b148004face1b2aff092486c08310586878885208d2c6aeb0a42337020043440b3867813891a587818b82d370c46c15a3a041c8d98938890b00b0fe3010d0566e03c2562c5869888862249a800343c61199001e3088da843cc4340c10217727606862069d967faa80d14dc7f91c0d8119cdc0b65cf473323f994523a8cbc6110d0f2b633f))) (b 95 (b 96 (c 8 8 [4,2,2,2,3] 0xac21e7c98e66d010658c4327c6d360150c8f1973025bf478360286008c8931c4041c8da4191f93c234db4b584806df81a026b4305769011909e3a34b2b983211b480d076b1b0f032c20c9cd8c56439cc04f40d957fae4231a4abfc69b98f02e822f3693e55fe0eccdbf44b6dcc98060db983b6d8700a4253c9b480a48018700654657302f26118284655fe0290f2602923980523691937) (b 80 (c 7 8 [4,2,2,2,3] 0x38c52a056e7b26e2b93e1227efc568e310d2326e18a4889464f83c7ada349ac7a0f0709fb9bf15a39120155c64dc3b49610dc1768c6eaeda31032fd5af10ee3c4106f7abf3b3506d3b8701aa53b18b4aa86b732b63023190906c3c23938650f292b48a4904a361e1ad2035b61c6d1b41b426b958c201c3c8e6d251b7301) (c 8 12 [4,4,8,2,4] 0x29cdc1c64cdc259b84649cf9260e138b3624c25ac0386871010ea580149930f02e0c9a42e220092692060d80d273e6e00149a907c99881e279a66c314bda554032b638b0dc8e23832c7b9878e61244864dc1b9da4b0835e2c488b3e11a7ca111e79b88639ee8236db90f0c4731a73536ae01cb7899b3b49930e64e610ac6b24dcca87db978a4c57d201c3a358fb8ee21bd38ea1ae61889276d336c6368ac6d0f0ae2bb9128492e1d389b9723b49030921e957fb9855fe491bdb80d6b0f0494704b9a084937038e224b0a38b88e5e8481a2ba487b486949078d273c56d0121))) (b 103 (b 92 (c 7 8 [4,2,2,2,4] 0x69b08b260e81c09883a95075891d0f8585297916253f2602e253e4f832161ac20891b9b970eb1246060432a25fb095fc2199e5514a117f742169285ac8c042400c087c06611f41b0130b89d200cc40ece0b02c9b73b3e1ff8e8251b218e5fc6b0ce36d205ba918783a004716993128d83e1d3104b818da3e461608c2dfc011d7537) (c 7 8 [4,2,2,2,4] 0x8ac6117c4433880848ad0c86c043c43118861209c043c15a41a444303fcb3fefc567603091b9a8228c4ea0d673b1d5cc6349b48d20eba81838b1435a4040461926cce361a02d20eba8787d31075d4dc840e9d9ccfe3fb5812314505f99453502421371fc1d672fffc05190b0f751f)) (b 99 (b 98 (c 7 8 [4,2,2,2,4] 0xd3d6b092fa1f62516041d852632a045252a8a2283584035d112b6218f46e49691240c0d15d25cdf484611a406fa16e64393d650b96901bea48b96945076523e8fb02d2030d5f0340dc70457d2da097da46b0928224afb4892e7123a924160d030ea5b0b016ea8d56a480e8a0873e16810d3b3f) (c 7 8 [4,2,2,2,4] 0xca3ea48197d084531aaa38404ba2f80df526004ba01be908861db687cfd543415938762b256e484159566455491a4ce2aa4ca86a28033f92a8a084218b4901ed2869f8fa4286d2aa00d0c43698872ee61ca2959887601aa80656006720a474ca1943c35ccacfc12b0e761d81aa865732b00d5d3a5f5a470c68932a760ec2c1a7d7303b3f468e876160d03b92175)) (b 87 (c 8 12 [4,4,8,2,4] 0x293263f0daab17c7cf40f933086819d2a4981090d0a5086565c24014993170498b812f83da715d24490d610777d814583639158b66d3b3f7f3509500928683dd28066495009b4240d0d8e43c50b0ffc5e9500c4802da932662036a4508e89e041e01e93262e16c51feca2dc08a506c04343c7c493d96c0f0e862924e3d892b6058ae1ce57fe38e6393b0f0d3f01e720e42c74398483c345583f0b07604e7a42e4ff7ca1973b492175) (b 83 (c 8 12 [4,4,8,2,4] 0xf06c249204ae69577188048d92808f802731147211046d209011b022132abe0c4167603ce5cc3985c58950b2100f01270142c7dd40baa4be620e40262e6349b435aa4bed31208aa40466c5e04695f1b02336368597dcc24693a817011b0f00b5cadba9a4311f01e160c53f326910c1e37362e21bcc23691151c00889b51236be9326084beda0f1fc3f9f811c95f6925cdd1eb38ab979f170917c0382d9cec9f058b836ff2a17e041b09729fc1d484ec3f5f874961) (c 8 8 [4,2,2,2,4] 0x8a37248b9fcea1d59c10c9b48973390e4c5cfe064d42e05e4cc42175370843fb09a80f1705efbfc0d8b8750d8bfdc08019b0f80abe00909d8b605a6c5d5e4d241c011a8366900a32890de34d5840da481c109c82137891d092420ec681d85d4173a8ea723aa8436922d8d235050ec491718485d44910c992b10e6f0ffc499531890dc37b90ca6e720bb5c350bab8958131498d14e388b8170f691b019373))))))) (b 92 (b 152 (b 95 (c 6 8 [4,2,2,2,3] 0x499781a212e564fc147fef8bc213f24cb23a86e84421e30846b27ada0aeb27e228d81b710248ec41483c6c4406b3c6c1e149d4264c1c20ca8042b0fc34444abd43301456147) (c 8 12 [4,4,8,2,4] 0x25984cc7a0f48cfeea3892afe12a5e5d930d5b112c249846020052f0b19614b0020b6179e1a3a94ffd090417a59c52e3086cfca80d259fceb2a25c341d8583c64ea6f9eb0ac84861186e7fc8205831e8110d4b80e3304a0ca962611884a00d8a4cc306147f84a5b2f090c31207d04470d828099a5a282208868d4b22c94ff806dcffed90574058da027a0f58845ec2512c6d410b0a47ebe174ac824bb100967411145b5)) (b 144 (c 8 12 [4,4,8,2,4] 0xe317bc90a5d6560b4752c509c99c044f81d4b892d03a5a028665aff820c964178755d2d9c186b46c05acba832623d0c3120c8082896713fcf893430c8b27a1e91969260880d265a1ae61200cb2ea0925d035700693172601c53fea11d4b09326258932762034445f593f2d5b000e2969c46c4200524c2118d357492d930492f5710c32470396984340342404932d0640d1b8db0a5b480882cec3384808c9ec2f8c9eeb42f8d8beb21ed642c039691948060d85619dec6faf6c00cc41716044c40e0b19a102cf6188f836059f83618b9d18e80b52bd819e868058cd09ec1d2d4bb5) (b 148 (c 8 12 [4,4,8,2,4] 0x12a1c231ba1c923217cc43101b6bd87b4b17c3f1f0d124033100cc9591f750dc1b57cc5eed46c4b1fcb40864c0c5a92d25a84996a4b68966212afe1a02e34861499da8254a57ccd2c7d14679a43633ca86821069264b90a4ab8ce0be4e5e540c1d076a562032452f0eb388a4fb0cbaf8852c7f24c030152ebffa1fc482169016d05ea62101ad215e6e5cfc0363d272ebf3e5a0eaa41d0c9154c2d0c8198594a2afda92e0f50cb5331865c2fcb9b4b63c5f25cfc3f1f0367c975a9d49616321d59c0b97955909) (c 7 8 [4,2,2,2,4] 0x7524c06b64500ed4032281a5901ad85866002361ac20f4ac821e80ac84935034840c06daf81fea63f0c292433e12a56a606856b27e00a9d2675210b0924c020d442360601da9b8d22340326e62064c34b103446d4068d81b422b16cea6a3f0331)))) (b 100 (b 122 (c 8 12 [4,4,8,2,4] 0x50ad83518c9a4818a9d7d245f05918579515c57f349938312abe03308062f8591819b1dc88c84b501984d418b5e543a80834e6ae01814620b4193c469326123a8319373062531f89a4ca705a047e6a062c4221a818dda8ae3d16c1b95310089f819846c2434036042dfe80cfc4d8eac4980fab90baa48091b0168908c98623e921a0dc6222030113b00a98fc7ed424c04650a526a76e6e108fcc4b4125f4856a1d8cd09212d064fa7e0c821191950c2410f88211fcd82eb52497250d6355) (b 134 (b 107 (c 8 8 [4,2,2,2,3] 0x58a64411af594e034441127819a83a05e07fa0a98bd8f03b1eb20b3d63e114467c20a1852661603530340d02c1a8659a90160d18949142906c7d38013102c1922b388835057d54b12e8be22588f808a0cc9d418a194958be750d09f5311350ba2f8f949d45d9f5907ca61ebc4ce2b2917ccd15c0ac8b210d9c53fe057d00868d40d9406a98e2028e907f83b23eb03b712d0523e711dbe8520a1d86967f85f0182cca23290ec3a0eb28ba32b2028030ba10da70f) (c 8 12 [4,4,8,2,4] 0xab2a8ce1a006cab6731cd843e8345b595305903b8ff00d6cfcaa1f8a606cafe6a0681a25d9654920627837560f73035034900895030d7f006b19702c07561e87803339f83c4c0cab624974312e864ae5819fc02c85044ba09fd8aab19892a27d64894a8564fca8169f0159036703e2b1dac82b594a81ad85903448b21a034eca618d381a7f562c8b34e15cad4d95cdd42c83fc0ff2aff165274e53730ac17cfc9ad87e29c9966c410420cfcbaf93ea632a64324c8665cfec55414f06c43d31884233ac98b2630d731641a7f0ad2659655b0f2d)) (c 8 12 [4,4,8,2,4] 0x2fda873755ac082d45194bf6a62034c4591f022630f062060ae647dd56c0f0982b291ec34158faccc8b11cc3c2cb10198d082d994081e0681ac40d1131065aa3e361584918ff41807021fab0adaa00616ca49a10f5bb501fb5168b10e434b12ea89583955136399453f0fe3e248683e3f9b8c40c2d09f9b0331224922b868faa8751d4e5245a8a0f859490d0ae920600e04033103439031f655b0066e124b60454d54ec22a98fcaa652b1fb535))) (b 96 (b 152 (b 95 (c 7 8 [4,2,2,2,3] 0x8a0d41035323f550aa222596aaa020966565c4234fb746627d043f556102cf986e840dc990b88783da64a4363f59009eb6824c24474a1f8f4121a5a96a128a8220c6c588dcf84a230db48b2013f710724c691a65e9c8a2d4446904ed4040d9a6264dc4c427b887ae6057321a2c84c13cb15b8ad82504b2caa5909b8da8b53f4502699c76963) (c 8 12 [4,4,8,2,4] 0x7f6307a7e0141ac2068713b633f090c46cd418838c2e602a5862c61f9741b61047db1fa0862e20d8f9ae0fab84ca86b48613d0690d099504a10f6c24352c472e5a4693107656133f6345012961b0985b351c46c262c88c595b0ec59a525072626313193f03662002e2620e69471010d3d07bd82d85898ac2b25f2d8c97219e8965b11c553f2b3303697aa9d856551f08832430d0945b5)) (b 148 (c 8 12 [4,4,8,2,4] 0x1241a1fdb424b6d08d40744cdc64357b0327e1edb43767a10065a6a7b6a16a7a0da4b685a4b19d8c3d2487ec76a6a0680d6d4900d4308892da219fda8f8c406b68a56d7f05a7e76c7328a0333e15c339606c16e5b4099f80cad49cfcb85a03fa7292d9731b10c603350436303316708dda208c44f0dc640d8f0b1d1f63d6506eda630e8440094988c8ad58ffccc79688f219d88f3b07f1d3c3b25cf91e3b444511f332945b509) (c 7 12 [4,4,8,2,4] 0xb12cff710b11b072ccc82b993f13ee204232e20c88e65cc06cc81495b28c658cfdcb8ad8496838e69682db896d08652906856b61b16237aa1966419c646dc684fc01a7732711d03b32167fbddc4b426d4611852c1b2b974c41b1b4fe976a3f08c920d8da00a326e59fe42038dd2c278d8515703a4c9b8968610bcffa714ff6500e5a61db0379a7ee21f0d69))) (b 88 (c 8 12 [4,4,8,2,4] 0x24b69ac0d249a8610f8673b6335076c6d68a08a9e1d4b0bd453563074341d972aeea066b27c95255f58c57030fcc6c424031152c0297d09193f2e825b9097f6005244b73c65e9da2b189f090053e6e15d264c3317e00e8a24ed258cb5a40fe7c733d630d6e660824c0782532cff0924dac63019fb8ad96801d59f8192a9f8d80d1b096b616b5ac8c21f73097500d4b57062c6ba03554fc550eeaee2046b9730db8800abb8a4c980d55632d690f) (c 7 8 [4,2,2,2,4] 0xf42b330cb192c1b730f61fc9dac6c59072aa2b6a81ad6367e00aae194b0d87e1d730963580a780a3b195909750137f6b1641b6b5d07aa97f0cab23294ae81640476fa3175ed81a7a07753be11051d0901a1b0118b54230cb59fda8c61d49d269e0921a5d935769))))))) (b 122 (b 144 (b 105 (b 83 (c 6 8 [4,2,2,2,4] 0xde810bc2319c6e06dc950b170174b4304e96721b285bca11c81b6d05c9ca84be72566d421d8d84af8720901204aaa1857231f81b78ceb9951262704b7812935f1b1f) (c 8 12 [4,4,8,2,4] 0x6f00c7c1c4b57c07e94e2de2f9bcb4470fa94e2022e360de461fd5606071b1f03ede3781c712d1b5f27046077505081db5c4b57c9516858dc8186523096f00c6d011b17931fc1bbf9382264cec0e37710f437918584e379dbf9c4146f0df42cd711bc1b6d1bf5cab1cccc7637de8cbf9faf87a24c24b47749b78b16f1ec6c054700426946d1f94d6e9a1bd6e0a102b709051f80bf8338dca87ede4a9bd1cad3786c0dcf9e9bb8802048284f8c849e85cd8828247f3f6f0b174b)) (b 93 (b 95 (c 8 8 [4,2,2,2,4] 0xe32a370c77a269266d446f388ae920a0920322a3124711c6a654c64e2a698a7fd4ac10929b0569cc8a210a8506d30571034494f08c1a4927155f03b62a48aa44e28008dd18bc558971b7370056f0122b12e26986d25b4b75896e17e574ea429d8828462a136a6b795296c4bc1c5c139c654630e3b32a1b97e8995d3a9063a61c6560d4449047361b15d24dc1400414ce9b699b813c1b88839b17952f85) (b 83 (c 6 8 [4,2,2,2,4] 0x6c295ec7d8c711c40906c04557c26cc416535b978b88913b5809031386c00efbfc12626f9b2f1f95) (b 131 (c 6 8 [4,2,2,2,4] 0x1f214e28307f078501c5ea45f42a884db91fe6c7e5442ac55c073884db91f02c710326c1c5e54bc851ec7b07175d13272310297c4f1b871f995852c43291ff824362f951701) (c 8 8 [4,2,2,2,4] 0x4b1712e167c635d12a2e852f5b1bab15704b2f397b0e492850103ea10e41c07319d803cf8e6152ef49b12c5c07852f2840b9b0e44f0a032aea0b90ab15701f637312cc64297a94e5ec01a482ae602248045f42e890aa25292431fe225c40117852f18c4d0309a07363f2a620dc5e0bd2bd9740ca074a6205d34a51ae0c2f4b859f950be85d70e70ada0bdec2a9517011b)))) (b 99 (c 8 12 [4,4,8,2,3] 0x17e7f0495dfbd10b32049d6f437d35116d32721d5249a006f4b655fe2a06866be808021a121752a623b751f015b516af8baab85064de3e976d400715edd47c2ec89827e2eda86f0671da6a21ee147cb5157d175d404deb4c04e28a969081cbde38be10d7c24545c8a8e61ccabfc4a27010657cdef63e1a4616a8c1a1bd7437ba96938126f0b66f291d89e09a9d31ece484379f97e10849d53c6f188861a397b1f55134620d0ad810489c557c19698e43fb1f0451ab5f04f7fbd0b67a0c8f48f5be71a38dff564e2a7e0aa16de1cad8aa014f2ae54397b854b) (b 102 (c 7 8 [4,2,4,2,4] 0x15c43f6a551c42d231bcaa1b0016f23751ced47c9c9503e57035d1c403b8954fc378d8390fb781ae83e036a420282cfe0fd440ae20fc2c15f4c0b393f712112bf65f80d34015ec0c02460de46397b0b174b) (c 8 12 [4,4,8,2,4] 0x2580aba9343b97b885e7b2b8542d2c5c57134e23e85a5801052d072de4b0e42aaeea42188570ec1c85d4189f8ea853f80da8f8011b0540666c6dec2520e865434210547ee67b07e0a01c047e01404fa364e1f5c54e426f6a054052a05c14dc1502a6e464e2642b4e0286e2ae24201c142a0aca869688506b3801153f9070aee3f8393f0bb78342c171c85a0b3fa16a42d059c4b57f15374b5f))))) (b 96 (b 135 (b 140 (c 8 12 [4,4,8,2,4] 0x986c1b2d9152c4912c245c18fa42e494506e964496c8ac6fa6a35cd4267f0da065393c128b891b4064cc409c1dc54e1949c4f71539b8da3bbe8b96d45035b9df71042fa0ccdd38485d210d75d7d350fbe6264f84f1326925a03b44dd7dc986ab606bf6325bdf06c355bab02ca740889f4fe3e9682d4493c9a48326ea3c8c4333b24236bbaff35c1854b79ff8a28dfd05b4bcff1a90624450d8c6fb45eb88d584112e0444812d08dc21f219b090d) (b 156 (c 7 8 [4,2,2,2,4] 0x65388970a18cd442c992e7d6c0dbf8b6230242efe0456e152c5b637d18c96026c69e6612c3b6335094508a039f0b77a8b8906c17850e51404137f0b614eb9ab1988059fc382d9f8dc18a20da4c7c3b5187c0b4b2964cd4192865dae50928936d1b61090d) (c 8 12 [4,4,8,2,4] 0x1b20c721a1c4b4d427d754a288b7060b9cde8382e6f0e514173101089353a60dc42e5a418e487418e5c42e1b26106a26224d440d833084c58277f04d8c08b628e8204b8a583613318229693850c6fa6a0d58cfa0064db4c449c28134909f0a0919092266fc1b68df832486a12fae269a0c49138b2d0d4261f1043e8b7290e37d0efc18db931b726e28b1fc7d24b91a984b91f5d7f8891f9b090d6b))) (b 129 (c 8 8 [4,2,2,2,4] 0xb42d55a2629af4e26a5a9e02e0a360360a5b260ffda361189f1044414c2361316ca06c1b93730326ac61846d2c14c4d3c318051b114f3f45832f76b560011b93730f62393031f409de98b180de0c4803131abd807232100e460c8d88da87fb93e95a11be8d9529900b119701699c14791bedaa58ca0db884f1b09fe626920c80b4a02bc4ad6306419a5ed1cff04eba930844e0b9e65232d15) (b 141 (c 8 12 [4,4,8,2,4] 0x1362d8315a9689a78c2030b61b215164dcc0c44d3c7e0161a13160d42514357bb501f8fbd8683226022123216c6574c2450a6814510c3e1af66ac75604507930c26ac645da848c60c6327e18c63ee0282cee2ed44c5a80a2c868f7304f844d71c1b7145b9835234d8490a1b7be4fc7990627e24a7b886210cec66c716265ad6116d449b9ad4c4b53996e0c5b88ed4f408e6c341b0020e325a1a8239b210f76e008886da848390fcb91426048b69904cb8b9991ea29a8f62d5a96a2d43236315) (c 6 8 [4,2,4,2,4] 0xb51312c7af756124276ad606c7ed606c25cc044147e129604968261bc2c8a6a2d6311408c0496636b6f08ac66a170de056ddecf415630d3961)))) (b 102 (c 8 8 [4,2,2,2,4] 0xa4ae2586c52577d18d744b049f83e4a2486318862a2bb323a8f9c89216928b7031bcb43f118de230b185c52cdc5cb505a6bb70092ab5311fc01196d4c5046c2d0a27e53b52d6acb5000a4e69296b589892115ac940929d54dc84950d6da920dea65a16b29b842051fedb2ad663260b4943911845952548dac2d9caa90835978882a9c9098c983e189094c31378ccfc66904c4413fab066192d06d45333919a5a31956b13638b) (b 105 (c 7 8 [4,2,2,2,4] 0xd024d41d86b187d354f063453d05a966e4e118e47f2351326229ab9806899508a29551d48a26229ab1812631c8832a1a3e0dcfc729ba98de3e0772a12018379b73036547c545c0fd02066e63089033731a7805a78487b033707b01d586b1a98750118cde13dbd54031b291bceb264680cd41fd0c04363d9bce426c2b6f0609950d1f8b) (b 129 (b 84 (c 7 12 [4,4,8,2,4] 0x18d6a09498d41fda8d8270127811eb810261b7f0c53cfc3aca86a89089d92647a49261b7fc90232a354986cc66c01ba831c5630c68b00a7da908a8268d8aede7f0847229a4ba818eaa50646fa54d00d1a0ce2a9524fec60466c6d08c58714f21b555037cdb18276a9e1bc323dc687b9b0dea69e86c623d3ed5540266316098c88931956306b1657b5ab85) (b 99 (c 7 8 [4,2,2,2,3] 0x1fd462a84d314b271374653938a713f293d548432d29fc6f19694fe04cc47f5746154b54e2cab0fc2378e64845d559a87e0b44c96760e5943b8caa9087e6b461aa4c555d534f0133125d5869925bd3c31065ca4f6f2d552785) (c 7 12 [4,4,8,2,4] 0xe20b4f01496f2a98b8960081696420b48557460452c3aa590938a8523510821c908554ca0fcd6ae8c0d41be5b75506b576a1abaa9c585713f28022496a79360c68d924b4f1502d0dab836f625d5a98b8421085e6d2d651a61b651d4cb57463a9bc652d538b0aa6986ded56a6268574d96aa93875ab378272f1d4052c69998360200a4912536f2d4f8593))) (b 99 (b 141 (c 8 12 [4,4,8,2,4] 0xb67b13d140d6ae8c4d9e9384ccda285ca2cc826f401006a49c845a87e21314d24dfc953987e21b9450093fab04213361a3e2a0b4553104d6a3faba324c132d0265a9e2d53d54418f796098486d5a996a0989eaa62204444d97988e6130a81356550124caaee1a3f160d401211d2426200484133b0d42663461aa9a789b87043d79b4f1f254951688a2116c9cd88a1147c5a8fe0ff90b04352d2316a191f2789b580fca888b7722191832b513174112da2822819535ab0218f988cdeca519a284f5325c265b272d5585) (c 8 12 [4,4,8,2,4] 0xc14f413d46601a22218717cd9124e1724252c9e0a78f813efc98d74f35394210b779fec1934f41650763e0f8685b369789e18de8fc985e9897a5841110323f1a75135ae620d1306ba54183276224309faeb95b35ab13c4dc984ca7178132d4f5311a2798c98217acd868fb58069789e3f262789d5c581ad5d184bab2493a2c05b4c257a2040473311d9390827a08d64e13a4898319b93124d43a8c524849b0d1f15)) (c 8 12 [4,4,8,2,4] 0x1bb8ff09530121098a7b2892058254c04868fb5c581f6b13c037066c423e12043363e25dae429e922a1349c6d14c82378c5af7a0e1afbf7244b8862cb8b2d14baec11d5aee26985fae820c74c31d78b014f3a4da7501ae206c59169ea61a91435e92784f89412706d738d11a9a75070bc347dac25818de8391ff9c8da1895ef41793a5cf8317308a5e97123aa3c2798c482e220e5142f1b6d0107c04c58bd4ce9270dab85))))))) (b 134 (b 96 (b 107 (b 123 (c 7 8 [4,2,2,2,4] 0x350701826cce827d852f1101119369f5c4fe850504d36a519df4345caa82f0a0bdac26c0cbd563c12b58137d0bddc4211046da850555078c822831a815b389444bc7d2c5b41594b40db7d042e388ce2633828780a4786c6f0a01a7aee7d63551d00d566b1567612b74ce2216d940c70b386c180601834a44c7f0f4340d36cdbed6501acf5a137d1f8b) (b 129 (c 8 12 [4,4,8,2,4] 0x748438ad0805117b9b5882d1d0287c0b8a8385e7f0e82c0af6f482a2e0387416fa225603a1662028046c052d1302d173d05a7b9b588280b8b0b99723152b00c00b8a146c192d130223600815237d0319ece1b014cc13028c96aa948157d014e84159cb41302c5d38261571152ce13284147484ab1ecaeaa1680108b441d2fa799086a41e808338e80bb811809e9482c5c54154bc89079125ea9156709bea590e00c4c332e0442e2a5e0731911710fa19111735655170b7b01171550675511852d35) (b 141 (c 8 12 [4,4,8,2,4] 0x56d60acce86b1ab03c86428bd5c6386c5962258342d1410d3c041585a2f68f805168d6825645868d697061040c8875a890b1d25e2c194bbdd585a430d8780071cc4b5ac4c478e9ec560f7520aa71145d2c54829088f428e8428a7b4108fab078e882f6450d051188158ef771208ca642e5b3600617560450aae5e558160897cca2831c450411716b2d3501723430c40a97168987b0126c446c4b8393667010140c470ee7c97030b00c452c229d8763217350ec05a71ac1d3b9b01c621100f490802058ada701470163a05862360346528311b01030d15) (b 138 (b 69 (c 7 8 [4,2,2,2,3] 0x58a08170d208b6554f063d3906ac1155518f1d0a2771063c9f8e290b3fd520716162ce3d12ece651f6e53eac5b0a445ac4f044a555140d08822a7034ed8c0d0881a4ba70bd01291701aa7293b23077c608c29b9171dde81781110315) (c 8 12 [4,4,8,2,4] 0x141a471147c450707d77028e83e8a075040ea0cc83a457d0c6a4291710c363c02b3b748b331e81aa74719dba331e8f906228a83918080e01d05fc1ad3cce026208a8268a8808d60efa2084541471168c34069f45e2a8b02b4e5a52c62b8b4147659c26310bc26ee10828e80a2919c0aa21d94c362c53b283402908e8ce131e8ce137d29c0e0a462a060753c25f3d5ddc350c71ca7290b6ee071e458b41aa7082835118e81412f1d670c40d00d94af020a06236030500e3c1705c7401c08686263a76715082c607d3bdb3520b1d3c0f815678123294511)) (c 6 8 [4,2,2,2,3] 0xa723152106723150d14a061b4a4b4de06a18982d45818261610b280a5704e2c132d23b1))))) (b 95 (b 92 (b 123 (c 7 8 [4,2,2,2,4] 0xa41c08ef57e523466e8c143f0ed847b1f828015191a54074fa98836e5ed673b4d367b28d6eca0bd5fc2948297438afc02cf5a328af4c49b98939524d959e6cbc260f66cd6730359d843c1f57e7653948291302d2b684794899d29b1eccace0b0a078cf36619f55) (c 8 12 [4,4,8,2,4] 0xd8bc49a1865360667d9c541fef9439624d266dac34e4f3c3604ffdb3020d839264b0dcf957f9265e14a240d8ac081b3ec32a498264bd0912460988f7c046069c08c0c296e9f066b5c66c5402b889f2927cee1c199beebfc6f47cd83396ceaa6e308b61b8285467611b08cda85132fcc24f8740585014b2b56e016de1420407dcab4ea506d4a859f9300e0a134a81b674fb0868789b18595321e6499437caff0cae606994e1236728d132f7bfe0a6f7fc7b722a1f83cdd7092e43fe5d15072b)) (b 102 (c 7 8 [4,2,2,2,4] 0x1645905763ff06a2158283f0acc4a70a51445042b1ec513f597104c561facc5b586d8b329174e4d8962b051b44dc43c7112417565c492a2619f29c92621dd644b1b96423248eeb2a3062c828328f1322492a5616d55) (b 137 (c 7 8 [4,2,2,2,3] 0x130368b653583c948b33cdfb96b0791e4999ebaff8f355595196ca47b7c99cb6b0271eaa02f99e1a34987ac806ed8ed4e1e08835ac28d381dcf89310cfa31fb883c1c0304e9c5551632b) (b 127 (c 7 8 [4,2,2,2,4] 0x560a1be7ab30a01bbe24e6dc5172a034f5648b08c67f308c77fe643f0d2b6b06c0ccd9b9a6068666c22a4d3ee65422b388b324ab440e22b186958a93256f0899591582306cccd8282dd9c35ac93108ae9c5499610f) (b 142 (c 7 8 [4,2,2,2,4] 0x1eff104ff7dac10b36de2a18406052921596df3b55370fa2a551577c30aaa985d1b64c540e540284dc430d084e643080c0a5209984ed543c26c16640ccc878c203028291330817ec3f3b5559) (b 152 (c 7 8 [4,2,2,2,4] 0x4915084c21e04d8c715084d0c994900e962258c4c6a324a0084214f4896fa0da311438a7b68364e54519f8338c978fd5465cf8662d640d03a04ac49a483c06a18da0d490974611808c9288a127cc491dff993e84983d1869585528afd262b290f61a4b17d1899073f5905) (c 8 12 [4,4,8,2,4] 0x284c13bcff0c63a0d864366409b88261b161e0de9eda064dc1b9bc65661428d38357122b68ee1a2c9bc0d2bad6308a5e2ca88d67d541c5bcdcd99512b3e6f4f2144b49b8893b75186878892cff1bc1a0e28c358cac54590ac5fa60682806cadc41b2c8ecc813bcff15e64138b0d0f0a34e0e92b4e254b34efbda159666415e9c133b716d254561aaa1b4e21d157ff683a762566c1e205f4ac424fba4db274e26e54d1344ec3c6f6e8f471632b0d1503))))))) (b 83 (b 135 (c 8 12 [4,4,8,2,4] 0x3f85c17df458c2289877c4998944933571126c205616c2ce2e16cce2e7f184c73f891f0ac8b16d60f8de1f19d845c1ac17679b1f850f35d4228a151c1845dac854b80e1cb79e0c5fc355b24e1c6c0d6e7ec0b8f9846bae185142e14d142f97fe823086a93310bcb8970acf5600b614b8b8770e5bcf05b9f931b12f260627cfa6a1127e3e969313e2ec2ceaa24c628973052cee30c23f1203702c2222e1f727fdc276448446d08a3822871b7f04493548112affd1a71b61c6a170315) (c 8 12 [4,4,8,2,4] 0x1e9aa84c5b738555307471153b67850ce961b610ffc21acb83b309aa180745eae64858711ca1cf6b490743d0106584088c95cab2ac6584d435e784d878cb3c28d68a963d8c430d09ec5c61671756c6c94358a9842bb1dcc1ff18440d260fd8dfcc45712603891ceb4222a3786d845c5b24842de0154cd191d8c8402b585445cd14ac132e9ec131cdee141d174d58c2ea95ed17260edac20a8ca41b01fe63d678114b2e1b9f176159)) (b 89 (c 7 8 [4,2,2,2,4] 0x254042c524ad44012c4062b49045512b1ac3dbc005e933e6c046cdc892ba2c570a80914adcc378b814d48e65e2e0210f7ab19f21dbc9f9725d240cd73787c9239c282e8b02e065e1160673ab2a9ac83fc3f2f132b2605b97950312ae6423f80c4c4ac482995033505552352892efe0790dcc29eaca72a907fcb8f428d39fc9589415b2b63) (b 92 (b 103 (c 8 8 [4,2,2,2,4] 0x7b24c3ec49195c8a5602af6198903d6e570f4067e07bdcf928579f3e8579f3d15dbcdc076c80e3a0067afa019fc2a8bc0fa3cf85057b5909f6f0b499121183dbd3e521bc7c361fa8d6efe4513e1e160ac237914064ee0ece457d09307859f0a1cf4db79142e5442878850f0377f0f3d9f030957f87b3846871b0b23a0ea143c0791c38b2d67afa0334a1e06c3dfc0d92c28321b23052c456954501) (c 8 8 [4,2,2,2,4] 0x2546c073706c1b41255f6569ae9503120dd041b2fcfeb41d640b63e5d17cfca85d6f7b00af6e61bcdc5b2541edf3e3d8560f1527e546c1ca7248552f5b12f2a6f8540f875d03d3e5ede295ec140c054ac6e137d229ffa995007520af48143c951ac3e7dbc038a895d3178567c8521694140541dceb46c064c13eb7559705029975535b7852cb829e8561937b980dc9878236f1e87636b22295a9f1b730161)) (b 104 (c 7 8 [4,2,2,2,4] 0x25426088238a39bd8fb2ab22280a2cf4eb8e7522cadc98b63716c4c5d0ec2c3f29be85b3b251ccdcd414ad83a7f7d596302cc1a388a0ccf8f84403e7c64fa7efe07b980f6f2280f671b965f4ec00eb8ce6b190ce1e33aa81f6b7b59050326b0792855559fac822e1955b4b) (c 7 12 [4,4,8,2,4] 0xec23996ca213632c45b2b086026318c5b27dcd5854941f1b454369f4053f562daacaa585d228946e44ca838f689590aade052d8180a39c481196415ac55acc38451573076105905a501911150444b2ae212b3e6f3b1bc57054ac4a0ad637c385825050565215559da2a580b3e9e89b3b2a84f3b6b6f0ece68a3892aaa2542cbaad14c06fa45ab5b6335))))))) (b 102 (b 100 (b 107 (c 7 8 [4,2,2,2,4] 0x6ea90ca22362981702a91b948812995a8806019aea43281a8ac8116722806160080c6201c6908031b00637c2154c4dc05988cb1a11416d752549ac1f22565202c0c5532aeac8f8411b007c237129088a2900d444d5498822291b80e0416560a27d646e2c8020642018baa60a50d2e1b29c0c86ac4f6b0531e0c7349438c89b53c430b355960aca4429a23030f13) (c 8 12 [4,4,8,2,4] 0x7df4fcd609878b2fe0b33ed6c202ac2d44ad8cfd145935807061301ede0a0b75d598d0ce7a73378923602014df021bc8401939f03611700400a89584c3780802b283e0476072649865374187d5432e28d75208aa27f0600d442a594d72e523e56082253fab3586d43198789b19881b29056c56535c98773f590ce3607c99d21158d34677d2b19d6401964fc2b175659433acb5c1a884a24852d6144fcc4ac01c9b843c14590ccdc331580236a8ac9f8289fac8941f965446d534f6b27c5136b180436046a2934f01b78da6a91806517f330f132d)) (b 92 (b 144 (c 7 8 [4,2,2,2,3] 0x1bc0c52b5036330f6461dcd132d05a0a354b44e4c1e8de167e4f8080b00bd89846148e8013d075bc2c7c2e4ae167e40934a36685bd82a58de075bc0c02c9856525a24e9c1602148df4a368067e9a1d13e326f0b4b61) (c 8 8 [4,2,2,2,4] 0x4b573296a02968573f4b37004298fe7c1fd285e085652258530b7b0ad941401076d4963eb2950b41496ca84202a95836e149584602b2076345953108fdbc1f02c1d05c492aee7e0590a5b080a42ed41f91a5a28029b0fcccb40537bff025a4b610b44b3f2534c18a58f84f9496819294b619533cea0a5053f1491ad52611babd8ea1f9512aeaba004fc6d14cf66581052d0fc4975086eb4a0ad947f8225d4d2a384fccabeff232961596b)) (c 8 12 [4,4,8,2,4] 0xdd40231e163b6a018c662b51bc1db5511307427b1ba95200c6d76d4a46156814a903295c122714190144b734a44bf8ae190b3f0de7e0c948de163a62224623b6a9631816c20771a147142d3eb207cec0c37cd81951132347d8dd4112e8044fac8dc149f02832411f9b17402276a12d5ca7059ba54c46984d8cc202c1f4ab0838e64f1bda616c60e895b92b2b81fb91547446de06ea07d346325859880600df42515c0c14741280c7d747101b50f21))) (b 144 (b 105 (b 92 (c 8 12 [4,4,8,2,4] 0xc805436b0152a336702c8c7fb3865d40cca64dbdcc1489b26876f031bc02de846a6420ecdf7a37a98de3a521d876530e94844530dedc15643a54cda52050660ab2199ee253f265a3f8643fc9b7832b7998323d0ffbfae863f96ac8936f730e6467f1b01077012d03df9017d1ad0f4a1bc0a3e9a087020ff06247c06c147d6e02fe0fe2416b387ca4740119c153e2dc14b79f192f7fd3ede169603e023f0cb6f3e36258434aa984ca1a5a547ca41f3f6b0963e1e818de3d3f13e33330e0b5652a16855128fa58c9ae4987cac963b1b670d) (c 7 8 [4,2,2,2,4] 0x4b31c0a8739908e71603b7e2582c381afe25b98da730ca1b0e063e0d8150d1c21b2a10b183eb27601c84071f02b58031d164559537a992a0701cec0a06818fc3801c9c583a0181c6789c5226853e4227c1d4a1d058fb9ba8731d18266571329a2c83ffec63a2a96e2a1a7613f322aa9868a125cc954761c5bcc855ac1573212d)) (b 99 (b 84 (c 8 12 [4,4,8,2,4] 0x3f80c56b78fe7312c26b73e2cbec28b25b056529373174026d174033e76328dea2389081ba81999e143a964984ce712174a9954d0e833130bd2e14ec130da5e3f4b7f04c1fbf9352c0cc4018ac01e28448c35be877520e976166c39cd846ce2a421778564010050c06264297459158da2716118a94da96a0eaaea6e65a846e6398036b63fe55fe3bac8feb52512c14f19b4c42177030d) (b 104 (c 7 8 [4,2,2,2,4] 0x258ab99220a25226436a04d6c9b26c55cc01b507513a70aace5b2f02c01a700d671fff2fc70ce2a55a93b1d12d4e130fdfc068e826436a4d855cc1c5466c38b396f4c2d130a8153f16dd45bcf1c59c34ee8c730eae667591cc03735c46f6baa8675519519b16c33aa868df260ce4f553b59d30b6663b80d8f3b2d1353) (c 8 8 [4,2,2,2,4] 0x1d02c7f032b0d0c52c39ba8a62919df4021db52d4d65a04b7fff6a321325a766b0b42d3b01c38592d5b12a570317a62b753a6003b5297b16c9fb54f0cdaa37c78b6278e7fdc87ba71ed4cb52de39498a9f6a93cecb44c11b380c0ee8d7a46608ec76d465076a5cc5484590b4ac158b56c01b39fd474c0d058745419cecfe2d819883309a52773b672d96862b88de9a23bd004746d53b5138b))) (b 123 (b 84 (b 107 (c 6 8 [4,2,4,2,4] 0x6d7f154191ecd82cd625b3ba88e19017bd2a82e6602caba19b2d323999e6c0b1d6441105004213b7d4f08e7501651d01772673287d35dc99c4c33ba9742b0be18b) (c 8 12 [4,4,8,2,4] 0xfc198702cfa259fa2f05fc4ac980a0d1793e0d8b0141a021bd3405192d834fc2da7bebfc28de27edc760ccd817a60e1f8680b6f27c34045d3d81b2b2637a54569482c0a32962e1df1c6f2ea982b0b7f0873705efa7c1405399941aded174bc2190dea67f950d152f695159720d43b789f953b0300cd370d28062d9ae953c0327ca4670b9501d10ffd28b8ec28d28fc1442bf8142c652c549b82c1921cf9924b0683a2e02c74ed9c3f9d89570f383b959b856b1372a32a5432aa3b870175)) (c 8 12 [4,4,8,2,4] 0x2e80a3a0ea5da84b7b4a975266983b4f13028eba806018063b4f130d6b9d325829680523a580d011fbf8762f077360a132d12caa1d9d496b6732f4260caf4aa0b6a3a1ff4c261ac6e5a010593850e600829684b0382cbe546f28d2dec688dd365a13110bcba03b9f5bbd1aece1956ccfa65f2a0cdbc6bd37b93096ce0382d6c2b258cab6328660382e5432cf360ad6c7567e12f0044cb737816027b26c6414745c850dc065a33a843aea016b6060189f9517428b41b2619c0d474c7f5a80c19c0dd4032154cb41db54f138b)) (b 93 (c 7 8 [4,2,2,2,4] 0x8b75007166203454574b00cbd018a8d8011502ae71ede2e32854318b00b7a03038b9682d430d821dcff8b6246782f363602e615e1dbcdc753587371850d667172f0a729ad9fe146b01ab65f1605606b6670041abd1981a7f0b01d48be986bae4d70d176705cfed6173ae622d00c35cc5402d2c05f2c2c9a073e35b782f030d1f95) (c 8 12 [4,4,8,2,4] 0x5cb4a42d21016e6210ea0b3b850732a59e24c40b00ba8f852070de5e15031d4047537858ba58108199ddc152510a19670b00673152d0e7360316c0aa582b424216ea1a0251729098e6425a108e70a19e24ad05894045d2c210ce1600c280392f0734a7014ed9c84541b13b51fc3ab98b931017721ea1c05d5fc07227646f2567c2c1ea1dd4045d2c42908072101d120b4b1d2941b10a422be109a8c582b5103885217313d3610b8f8253cd1b19cae36a7a580da8f8fa02f72966203fbab94b751bb121480a42025a12e1dbc230d8171d22c216501477040aa2c8c211d67b9b50337))))) (b 123 (b 104 (b 90 (c 7 8 [4,2,2,2,4] 0xee4126c1b9d54f7dcc0ddb9bc5a751706dbe0bccd3c27f09f5dc0f83b784a3b8d80da85a4db78753ea7a584b290d8931992e6d9c5c3b0d3894f4b5b0973601596266e1b0040177088021604677be33054fb555) (c 8 12 [4,4,8,2,4] 0xfec60d58c0685cbe4e540be4cc6759503435b531a4e2d4c015ac35d1ad968b6168332d5ba37f0aa5a8bb505a76bd2b455910ad553b2d53631fc535b934f22c679500a0dbfbb8ea02ca0eafeb58b096ce1dba8753b25deffcaaa8253580de38de9555fc71819e0aa9ae95fce6f649836fe2e4ceaa02c7f28aa8cb5bacacd80b0092c37777f0ed260346dfc9f3e8043efbdbda8017f1dbac5835d8c973ece3f9f86c7f1fc643b8b7595ab1d47524cea0ad61da4cea4b5b09305b796e7c1b2dd68020a00ba8de1906704b6016265df5fc110fa35db88b382c7f01b54f1f)) (b 100 (b 152 (c 6 8 [4,2,2,2,3] 0x18e5a949d46124cd56a7524d6a7524cb53c634095a984fbf9a816671443d17d29487aab27cfda815daa19cc6f00ca8464acfc68557f51751f) (c 8 12 [4,4,8,2,4] 0x16a211445e37ba86613b5530a6c6298c22eb50b2b2d415baad4c6a6211d07e670ed6dd44f0db81fea60044c86d47c755a8c20f4ded4177505d6b963a00e4c37a9bf8deea0d54cb41aa98ba0f734ce43fe07b9a0b33d4808fdaa785e3f06a5b0302c5a757f00ba900483fc7ed704058181afe409683e6e8821706019ada8161f75531845a9859c3530a1c08d3430b172b650a6b606b096e1f8f81a0680d6d4dfc610366a133f93e06e7c05854c5c0fc2cac15858773e4f8dab6739330a9802109d8fba818d057aca5602d3e6a09b19064b898650b02cecee6a06a61943dc8ffef0359c350b1fb5ab)) (b 92 (c 8 12 [4,4,8,2,4] 0xfc4f908fd8430adccc2d694533e02a6308148fe5d842cac00300e97049733dccdd48952b53184614b3f0b1d0464b92e3b1e12e5cce1be5d74b919c8d75c51d54c74641b02d9c9f75959b2d4b6970c28201d10346f00948b6df2d65c1b2d65f4697ecb5b96507f21ff6f1fc04148ea552cfc7c27cfc923d6124c149042c0d1d40604e14a8cee73ec2a60ea5f2a1104546225d6dc0b4459e0584ac0148d2c7532ae8a3871ebd8238d08d6f120a65c34674384b9b551908c56de7501a8611c692ccfa53d610961606e784b0b67001cb9f75951f6b) (c 6 8 [4,2,2,2,4] 0x4f0146b1fb90ca564fe30952b5b29184671d3b7513c7c8a276c63a5a0e8c61d02cd89e2eb18744c47ae41d59d369e8f3b1d1fb5)))) (b 105 (b 100 (c 6 8 [4,2,2,2,4] 0x18b8d4ea0d8832a1a01ad72a3ad58f803173a895670d1d049378184937818f9a8e6ea9e084bd0fc6b783e3a8188a75738901bb7173a80845916307efe0db38ea1f6b0d2b) (b 92 (c 7 8 [4,2,2,2,4] 0x3655ac0068c99d5657062495119b0fc11887fe0416259b02c6eaa3a0183a96259b8454b067411f0586bb3a092e7c3656ac831950c4639846df123980805b2cb8110f8da559c344ab382206b2896172eaa095a30d009081a221bceb4e12ce646114ad182208a568e042f12acf563e167fdbc4833deffd1811a3472d6b2b) (c 8 8 [4,2,2,2,4] 0x3704ae0b62402114b4eac60d3b0340605ac60dcb3b074de1c0295b586b350d66a9e009bc2d3380cfe16a25cc35a36319c067f0c6ff461a561fc44fe86dcd0463438de1b73291128a0c96a590e1a3a0edd4169d89245734f09e7655c389ee63a318340d10d8cec03654df8a056b08ac601732b21126061582831a7bf9cc290437f894b3f451bcc6359ce24490d8e68b322586f24b5a7b6892637d0761625bf8c9a823655ac22b1b39d80c1b15b9ba836a252cea87032541b2b7f0d1f15))) (b 129 (b 104 (c 7 8 [4,2,2,2,4] 0x2f2a53278a6570652e537f084ca10996f4a76a1cc77461da9d5b1837a7aa8aac61f6ad2c25cb8b863ab8737c1b17816ac10d58ab980cc45c2420a08c11ab1f53d2c543e82cec1086eac144ed4746f01b89937326d0e7f0eb36e6c63f85c0bcd93c54173ad5a580046c9783120d92c4406454047dab1f419014f21b51f) (b 100 (c 7 8 [4,2,2,2,4] 0x5a00dbc0ac0cc58c02ecae2565ace0d40cc62d112626316cbbf9260b9584f2b1504256170add6adcc0854d3c561094a6a1086aa69e3295665230a65b4a14c442cac0c0222eca1b41098021302908e95655f582b29652ac0040df48c051d211fb5) (b 140 (c 8 12 [4,4,8,2,4] 0x63f18c84630ed46429e0892a23328b8b523211121116b297a2545d9c017321931cd465187d03c521632b0168211d08975616b8256ca0325a822798ca4630b404973982ecf12967e2784b1db9ba83a897157a4fcd1f4c11da784b7dab67b5211d254e60bb78de07485cdd400b99bdfc3b439fc10989d5cd8c1fcfc423dd49b4c49b17305d52c355484736650fe822902e561b25e0c48fa25c08128b958a5944403008625480b884a4f1d21b51f) (c 6 8 [4,2,2,2,3] 0xeb186f574aa583a5a0af6e0e9d96818c63a92b363e1d870b41a84d4c0c3e1db502d672b05ab52b0326cb5232d42c2580bf8f8de031bd2c5ab51d17)))) (b 135 (b 90 (c 8 8 [4,2,2,2,4] 0x1d47553108290198842eaca05a36751703193171f89b9310bae593c1b0041bae0e747126263085d4730356c13d6e8c3bad9ccfe252eae1485178311716e160c25c2a1c4f5b3f81a4da58b8faa8038bc990a434b0620d9325888068f8ce29031c19b1b1728ce70b26114fc0a7066c3f0b0190a3f3b6710b42e69712033722b810171b291bc349625a78ea3ae8959f8674b27c2968ea016970a2d0a98d6305ba9d87521ff5580e1c2d09bb9ff3b75732115) (b 99 (c 7 8 [4,2,2,2,3] 0x2b0529b7d530ec063e112160b4340c2d1a8221b4656398ec114ee8d3c05b39cc2d3981959089391234326d00df4d4291950c4b4993c57821d909884210b980dd41081868f8a803498841a3e228520b2780cc4152d2b8b1d4256b12c66aa0ed9ceb3607d6c891d94c6bad81a7746ce10bad583525b3808382323e96fe1d83b9710a4d54c14b5b4f85) (c 8 12 [4,4,8,2,4] 0x2f13644b5e289f111a8be045411404627515210440d6256c1c7301004361427cbc5c019ac5844a0838ea023a86c2a983b1530476169d54e2c2354dfe153c549d454019683410bedd42c030eef4c62c44b597b0645af4d41882d945b18aa85ad65e0580721ff0840c176e4bde8a8b95837b29ac37819886f03758b0038d369a824ebc49b4c41081ba8a81881b282336188ac0319d8312119b1513ece756b170de15a905b2f9f4b1362f1a27d9c172d8d93e26141280e947b05c94170b0197853038b0d1f))) (b 138 (b 99 (c 7 12 [4,4,8,2,4] 0x8a3a1bd153d9cb61368a1d4fb50fc5a061cc0db5110fa6a54988fb6b1205a8c4367112960621bf80eb3a780c110b733f04a0e85b385a060740c45115bca906cbcdda8060b02e4dcc845410da8b410da8c4559081ad6cf8e1d8b40bb5291b62d531531a7d1690818165b05573fefe05b98caf7030068931228f8162d533f8b) (c 7 8 [4,2,2,2,4] 0xa9891ac342d3596c060b4ec2d02b583a017315211bc5a194b42f1bca4ea8ad62591a2d0742d6b750210b23296f0ea21430037a0b8f03b7a0085e7b984a54a066c423602db2e610cb88c0c545c01062367573016ea1a16c170a8d82e53025a0f8c10de2db717658105c840b4ce6f65351d2ca0b1753038b)) (c 6 8 [4,2,2,2,4] 0x3a0759c060eda908061369662fe06886d47c0347c84b5230b403b5138b0b50a8ee78b59b0b5159b1d034b6b5ab670ce5b3b0411f4b7f03e23099082301f5c44ba0b35b54f85))))))))) (b 104 (b 123 (b 84 (c 7 8 [4,2,2,2,4] 0x6325825cf8fc141afe1fce696ea1d45c26cd81fc8e08782698b227e35c14f7f6f0e6962345dd4f42b978e4657325c6487995cc13eee1f22105353f05fc016085dd46c1366c4fbf8e6ea1e0378f360b87a75730f2fc90ea1b7f028010b9f4eb75fe3adb87c880dba828361cff1d4fb828b7f4f6b) (c 8 12 [4,4,8,2,4] 0x7480414172f931b0ad028dbf8ae518052d531bb515abd91108debd7f630079f37bf8d60b269e001d7178020b3639014b46cd7269ac2d051cda86b17cd82db51363097a60b6ddac239cb780202e02e65e00828dc98781c8d872de09836971a2ad01672f2d03d2c0e46c05d45c1b06c3dcc038d89a2693c1f53a6069781a260981a3325a6802de161c8729a220787e374d7d194aa0f0ae6e9a0786fa600cd8d82da8e8258cb05b55511d79fe1e7a38854bfad51ccb5dffd0e085e2e2f3fd1c47c10b879546c5ab8e84930883605172f6b5f)) (b 129 (c 8 12 [4,4,8,2,4] 0xea3a912750bf1203c5c046e4dcc0046d4c0e7a6361501448e82621c5c6c73155f2d0c473150be2913108d4f58c1c8e81744989d47c05cbc3cbe008aa723a438e57f0b9cc3c0b9fe7d123a80cc8f8d8725f1558c4f21d54310f1f3d1a672b7318e639cd80092c88e65fca3e00239e550b98e8174f8d8b4fabe2a960993c551885c35258a805ca43cc41a92814446d7c4ca7822056e4571b0521051313f0a37a41144c4be0a2609801d30f07e364d550440b01154b1db5) (b 135 (c 7 8 [4,2,2,2,4] 0x1305dd4398f85c0c46c5cb6aa96279d47f6f0963e355b6304f315b26c66de35c31bddd07ccc6c1884b53e96e802663621ccdbc0f98b756d54116a69e16d3c7ccdac751fc2ede0bc5c6c3e4c11caa07cfc3d2c2cba3f85e4c2583e6ad62aeead843a864d4c2e002620dc17f1b5f) (c 7 8 [4,2,2,2,4] 0xb7a50f7edfc0ac9b981b198f55401a01c17f398d87a58730bcf87a1a4381b2f73012d0226a0d8cc7aaa150543ed43517dc4353f8f854148c496b64d198f5543f86b6a9e04ed474258d473455308b36557f1f9901f09b7825834fdbce54c3128e4c03b781c9e9f98a58a6179fa8c35fc3d07246420be6c9a5c8ac98236f0a5327a96e61c9540c6950ca32d13b50f63)))) (b 144 (b 107 (c 7 12 [4,4,8,2,4] 0xd1b98c53d190e3a1474ca705b16a9fa44d609d4e55a654d1c4b3713218dc8de5226c629eac7371b14d0fe7e913583789b183607e63aa27629b162c46c0284cdafed6be0e2310305d88366e339d416b20d8befecb16237aa6b096b225d8a69c8be1d1629a06262e08594c91d027c70d4580d3f13056caffa73590b180d1fdad1cd5275f15) (b 131 (b 92 (c 7 8 [4,2,2,2,3] 0x10ebe2381c33415c6fe62ba8f8474b18a3eea16b200c84268189a0ae0a7e4616976258814c0c845329470041a174e0048407c151d2c5f7fb248ca405e35fea70b290d6b2f4a6108089617868f802e56d1b61324178de37f8ffcaa301a035867e450e64978f8b111ffa8c2f29005d5ac43ac73c872c80105b199d334ce63a80834152c4bc0e9c2c5380a5562620f856b12f0793) (b 80 (c 7 8 [4,2,2,2,3] 0xbe16872ea003e0ffc88fd2a2dfd64016621748dd4e40c23059d5cc25cf896fa03d6896198998bfb19323a8981f099575401ba9ac8c3040dd5169a4e058c43181dc4aaea420144d311f4bb1) (c 8 12 [4,4,8,2,4] 0x8b268be31a2e9c541c585ad0e7324e2cbeda18dc458cf9c534632dd85b46b1524e2c6d8a86b7f21ce51b036d1f75013d88f9174e9a11e06c62a04d8db4c40282ae72639b18710361c147105b9b086371b1164c201b333e476300d87052241ae7261867c06b0e080a1b0054b4fc118c2accaccf80d2b47a527dcdfc4d18efc59053f80127b1750ea4991ffb081331631d6c4932c74c3ab0ac46c7f31990231b61318a8c1016c46c629a063e184c6fe1fe7ec41cd3b0499b1038b91))) (c 8 12 [4,4,8,2,4] 0x3986474275f002e65f11c5d84736304e9153b985e2f261096258ea9f9621cc584b55034ac7281ac7547e4458b8926318b0fe3086c88fb5962932c9844b030072f02c988e1f591c584045c60c5962731f0845c93589164e0e78a3993c88142cc8db8fb581a0fc9c0cc662358b21eb992206051f0ba5a682e12f94931083a7f0745d2ce4058f88403a24e64c44f293b99b8031b0ac36e6c218e7e56072567e3103631575))) (b 140 (b 129 (c 8 12 [4,4,8,2,4] 0x17ce487138acbee627c7cbe960f5cd8c7280846085c6dc3a72630350e64e6c7c18e1e6c21e527112363a2b730eea50b934730b0e47efe3e0fe243f011d4b7502e7f2b1cb123a43af85726cd8ac0d8087f123a32afb9864b415888ae0d49eac7f2b6302b4125c0a2c05a08aa9627026b94bab3f0fb4e0ac4d4ba7ab10e83be423a1c61c7d270faa9871423a2f0243b0bfedc191c4ab1d7d475fb5) (c 7 8 [4,2,2,2,4] 0x85a908fc743ec60d8e6421cc851c731cc04dec21cc7c2ae9ed4e6425a9bce67ec6562d406318105e963e4706a96009696e0d8391ed4941ad59cabe539fc2aa18e40c273592e4223af845b911d4e2f0d149fda95b181b1700c31b5a182301068d9580b9597cd4037539613d)) (b 100 (c 7 8 [4,2,2,2,4] 0x6a2c9e8f92a03a4d336f0e6d6c4c40dba81d0302e35cb3f8746c144cec43a9b6a6e162622c43e7f22de09ace190ae644c736a1fa2b192a254c4c6b60acc43f634504db1311358c131a8269a6f6b56114612c9a84f4aaf85ab5b131332c4c25a87d64f4158b42b0b33f6322de12228d89f95a282639b5636b) (b 96 (c 7 8 [4,2,2,2,4] 0x27f783420acbc262e0b834d40e4f45c3d319aad812a5ad4f4c68a1a82b6f5a9881b5a92964f42d8cc76e799cb5253d3563142171c4d40b917f8c56e3fb68dda9baa8963118c7f17168167f316f0b4c60b3fad82d0b42723b19f85cad143191cacb36a096b50b05a8ab50111c3e5a9ab19581a014d42ede0ba2b083186b78630db5593d6b) (b 92 (c 7 8 [4,2,2,2,4] 0x5890ecac232c9b7865611d564f47c1f8724362622b83e351b0ac53b12e441311db5370226447caccc3d59156008f400d3d195a38de11256de244ad14cc06c8cacf47d8425858236f6118964b50a68a961f254c4cc07d14ccb50b0043ec212c2cc272593db16b) (c 8 8 [4,2,2,2,4] 0x3a9e8f8c41e86a4b6a1cadb18dc1f18826d8da9b805b6e6a56072574eb1315b09afb131a8e6d42796a678ffedec652188dcb522b1862372c58c631bdabb8625a9b8063a8d6d41fb163f916c5b0301f6375b10dcc76a2d80c0e58dd6c4631bdaddff89ff8623731835631bda862372d58eeffc311b96ac627fe2d80d6a5ad89dc5b06eea35035a923638e2d80d6a5ad88b62d81ad5639a2d80d6a5ad88b6035aac7345b01ad431baad6c5deeffc4ffd74311b839b52d44a8ac7f3722d4dcb1310d58c351f16a6e22b186a3e27fe2d4dc45630d47fe4631b84e3eb118c6e1a8fac7e6e45b01ad5622d80d6ab1f9d14b57))))))))))))) (b 102 (b 124 (b 85 (b 123 (c 8 12 [4,4,8,2,3] 0x4f3d090a6f6360d803cf299e9589f3a11d6c1300cf65c2c1a86a5eb65d8d8bb2aa0c121cce8c81ba57b0c6129ff613c2441aa8980dc0ddff8374af69d9771132ae0915d6c1a90922a902d8107cfd91162902507375204bae040721b705c41cdd4a06ecf47b468cc5b2be7883193db86ec35636bb30e479570b54a18cce3c170b69463a7d923c2c2d355b2a4163d8254c0499dd9e8a7d91c54aa636ca1a8e42609807db7f6346d1a83ceb58ae2bc18d69ede3280746b0c38758d01aa870ceb593b2e9e1209d1f51dd7fb684fa53b21cd5e41b62f35071917a0e33571e53c09651b23) (b 143 (c 7 8 [4,2,2,2,4] 0x8517bff4a710f7b2b729aee14e4336682e8952948842b3c93918080173ffd0201a9230cb9e1e5948ce4490f29e4607a522e69650f1eeec0c5d918563533176661f684de27cf91e285dce95c9e0e9f0214f2b490912d9995881073965a709f3e27108cabb35713cc81071ec6d35bb8511) (b 153 (b 87 (c 7 8 [4,2,2,2,4] 0x2781a11ab0212f027a5215908b89f32c08728a6f350842715aee0413806cd0e27cbd4848359d07932bfff4bb3ffd96012109f32bfff4b81f9ffe24e5806a42a8ae5c2703b84e41a89d952605a4195a4e4348ac8a72023483c7b844498d692b8179) (c 8 8 [4,2,2,2,4] 0x3198675e29708a5615d28231a52013479e42a384bd484819b086412dad6854f270094f57458390c9849e0e8d9d2368c8d0780ec3aa0cd228a4b849590806775feda0cea547aac29e1c8cd2e56f259840838af4b479e0129257b30ccae64468ac8d5dd191b7ac2ea18625d21e856ae0bc4416ca17b08383674d942cc31b3a6a0561615b182763e1a50333a79032c64e32b55ee85350e4bd9d27872ae420e2cc44350b1522b0323e713935618d69)) (b 147 (c 8 12 [4,4,8,2,4] 0xa3125a403108b624b494aa8030067a522e234a6442a63446cb94ccb4958176109f4236b5a144edea15a41c4bb3e0432d08b8fa1565efffda40c4c2379ca4a14f94a53320c2260e8d9d0296370d290a0e03242231ad25e9946514ff04cd25bcb3d8a11a4bba765131a4a6040cd4fd5689d852abaca4ab1f6b705d4d84296397a50235a10a6622531a7eab44eb297b46260e0d234e0ffe5fe92e2614693423294ff8639769290379) (c 8 12 [4,4,8,2,4] 0x42892aa133c8c20c6d2921b40c9c348190aa81ee789219b761124071911093a65735c5232c66a0c8936e01e798c4ecc1e9a83d3549bb006aa130c2a134a4bc878d2610d31ed3631571e1e957f8d2571ec0818ae55c78ab8fb70527b9e1e87b6ec22a95d8e5cac4283d842103d6649295516e06276b443ceeb8b652221481c06c613ac2033dbb3501f450f7915a2909e521207bca48cab65980b29453d2b33))))) (b 125 (b 99 (c 7 8 [4,2,2,2,4] 0x4f21daa692321098d403106de4e2489866f21e0994fb921098066a1ad1c47872e4034704ced3de4e477018a57d1f01ca09dc0c447d1f00617231612e9e471327223693ac68ee0642023978d20e98e48309112220b35082064f913b2b) (b 153 (c 8 8 [4,2,2,2,4] 0xfa388522561581ece15a381e1995b480f690475c6930e85b415b38c30b4f79f12704c27ea8d44b0f802424688b4d990e0f0ed3e746419ce9864b04496c3350a2ae3ac390d98678d02d2c1457f0e5c10b491c65419499958482770c2c222580c38228b25c1813e1b089627488588320ccd2c0422562e1fa6656509e405666d2fa79eb273544b831ab2e48afbfc17a5f599958b827d4842021ec0d9883488590665332b0903) (c 8 12 [4,4,8,2,4] 0x86790cda228a984484240cfa4a242320858421b083d8f12ccc0c10b083d8f0d4cc0f7edc10b083d4b1099a8812a115c866a23662e4df08a4c78b728ae4f41e8485d25840107a520bf02691484e37fa894c5711332b015adc88f6f225b4998498f2844581bc99f8861330cde420c04cd2c641e84404f550c0e3c430cb084701806525600e0d2ccc5c3c13a388421172345370a342c69138690b1951c30291090c9c2fd213cd24ea227cd2159482fa2431a22044ac7b15bc808bcd08697d2d8a19f79eb27022563e9dc4c0f29170339))) (b 105 (b 92 (c 7 8 [4,2,2,2,4] 0x4689ce25a08cac06e7a563e822107b078ac2d1c0b3727c302307a39388642022368c219d1104c21d984213c591848921d4ac8de4b302bb75d83efdb37229c0f71bf1320440ecc68048cf40c02219a3a1390789219a5e1c5646218e53a11c385a1e496b0652b430465692121d6341583c9cb47ad98cfb3d9092b381bb3a5b246328b9b37b0f033d29) (b 134 (b 153 (c 8 8 [4,2,2,2,5] 0x1aca3fc40d5ed93aca0e0d2408286b3e13ed838f81482a89026d3e83829750a41694ed7c46948012cff0160abf4a12e0b4a34c68f85eb557e8436afb28d55f42e27f84113859d404276b07470eca929208762720c5946111da2e040c25cad442b36d02da521542c268236aa52e2b27c300286e913ea3c327c8e1ab5266520a755129ca3b3658040c40e2a1482275b6cd4f9f2041481a70721) (c 7 8 [4,2,2,2,3] 0x2fb0c977907d3b85064a25349130821f35b306b471d8920626075bd493b35bb0a95d845950c0fd98bf4eb9ff0f6b4692ec0e065c11044a428af957f847410fd68a90881c0a49580c949e8a63e0b4f64f853b590ac11044ad24550141d8fb460f9e2490c453e1410c440c57088381102ab801a93d51b321)) (c 8 12 [4,4,8,2,4] 0x11c38f83eb2205b46a692b10a11cac8d5c23870064611397928485217673c01b491942833dab8856f08de61c1a5bcf2461e08de411cbb49588587023972b69142723388e1de7c49c349680996b48f80f099bdb41304ccb020f69030d50a093026a853d049372d6b3b0297b6b0cd326f2cd2e336b6d0a61413bd826daf20f9020b2704dc5a70c59d08ea08b58067a6a7487aa30a092a30af242aa0ef0c4959908249d84f8742da21cbe2c969db0cd521850929d3b01c84d413248b21689b68593b23827860ec82054f218506e5a6ad62481fced52753c30ce42c930ef25986b3a0f83e9d07136919))) (b 95 (b 123 (c 8 8 [4,2,2,2,4] 0x91f018368e2b86c1c0c9ec9e7a07c24da17c260c1704a384ccea998d760ecb4e0dcbc7b81056023593809516d8b05cf66d4713c055705cf448904db067b1a8c838b60c9b5525d8b9e94d99e66523eb44f13122a2a9032cf5bc182f767aad0caaa4f1e899484ec6a04c72204a5cec31c88b61206ee0c8da369baa963fe120ae20ee1eca424f447570146c9e0e04d546b095081b7b06d3a5f0601426e2065467463a94f3b85) (b 129 (c 7 12 [4,4,8,2,4] 0x10a2b1e51a172aab8557949ad10fb21e65cdf5ace3c81e1b03fac9c1b33aa828171b4b8982b1994815d9a15b49c42cc966856d550377e03173d0ca851b3ca3c9d671e8711572c9e0a206dc4f511c58ca4288ec5371557d1319) (c 8 8 [4,2,2,2,4] 0xace2850567b6615813bb7142869132580b917fc18acd253671e349bc42dd8d832ee05338e22b0efaf679e2484929bb0d29616ca4496935b30d36634a495c7888ca6f8452427091278b2b1a84ecc1b04c24711c73cf6ec71758015b684d2e2aa1391ce21256c363d29170f031e42ddd9a80bda50cb6a765598692a93c4fad8f492b14c760ece29e6f2146a42acd050c32ee1e53c16e9ce2ca851aecd0c0f2a9ac9e9219291363))) (b 100 (b 69 (c 8 8 [4,2,2,2,4] 0x9f0c83422cc88c896138a754948184e59ebd909c640987a7456022e25c4cb209b18171308c3d3bd62c8462632d604117948b818911705eccac0300d95656c00ca9912b630cb48194b0ca864bbb14c430fa072e4ca484b6d3ea648d7c2307c178102a1b29587601bbaa44f9113b2306276447776144c415d4818fac848b23d93c192d92684e425d8ce4630a52463974328412630b9195872284ad2405218bea203230f79) (b 77 (c 6 8 [4,2,4,2,4] 0x3203490d3424b15d9998790d8c9b8294ade5d64e102be112e502078a01d2811f8544195a6040f5c2793b6d987dd5bb090f41091f547669490f4046911122a2a5371923) (b 81 (c 6 8 [4,2,2,2,4] 0x69eb04be879eb04ecb38a28dad0d2562348f1409146b63d2413c8e34960be281203e431a4bad8f16c194b05f144b8f77b3) (c 8 12 [4,4,8,2,4] 0x13c887a2e7db313a4ea948c2dc78170116e32a27b672252365448f0c9b804a88fbee1859a89b964a11b9676c3683d5197146cd64240117311671a1e4d23e017d10c79a512f4eb304d2544c43c9885cd21e4ae5c099dc24f229c85a54408f6cf2691f2cc92431a52c631812920e5a263d9671a5224118c5c4c47848a90f74fa22a6ce076454d9808b9e8521071e5259808494a1c8f41f1e0117311a4c30900923f9670461226fa274a44e00964f20496e95945b34824a137824204a76429013d17b37703)))) (b 130 (b 104 (c 7 8 [4,2,2,2,4] 0x108c66a1316c261bbb15c26014642e366e3e8263b4885851812a8022e621084252c60fa8151091811314de42c64149e42c5c7963070523205c046c44e4238c67d3b310335f8d8c842aa08e027d330853c24143913d5c051b0759) (b 92 (c 8 8 [4,2,2,2,4] 0xdb0ad772e1c8139f0d9b80eb2e204c0c07518c64e4f88b5d98961b66a5d957fc0838264bc30b01b372cb88130301d76636b0a40e194abb2067b660f4e20617cbb29ff29070b2f056590701e0ecb0b154d6bb07965c4556aa64557d9d44b136b09959bb0e43c2a81ca42614a5e79ed980966bb2ec4302652d766c6036cb9e6359aec1b0f030c4149c48e4ec60ca266f04c6fac77b2bc81813eb37825f39491dac00d1bc859c9222a9940c650759a5) (b 76 (c 7 8 [4,2,2,2,4] 0x234dcbc0d9bd2e1847fe1ad546313cbab87531fc8e46401872cd13b1898063635acd282703319d406440f0224e36032724e2606c72059786e4699bee18ea06aad2028a20200c4c5305a53e8480e12eae1b3701d640b039ca887dc306f86337602e942921630373e1cb481b372f1135) (c 8 12 [4,4,8,2,4] 0x82061586c732207382139881206828e0d8271b371ce184e0348839a50fa061181026d21104cf272a78604812828e3a8078a7909c00d2e6e46040241d1d86a63caf7fcc304e09510240ca73c571cb190cbd38d20d23272f204e4404865051c1e818b6663ade4e40f04ce4670d94912ec59812f9a8aa262b1f424105860e61b44ec8d033979970b006d21658602a5d2c886a1f49da57c5b16de24e2d8fb86aa18834859c8266e11c30e426694719410d669a45a55448ad872d2c667844cf29ff26429019100e526a288448e078441c3963691921b3)))) (b 75 (c 8 8 [4,2,2,2,4] 0x26a13786c0983ae476f20986c031090a76de1dbcaa90a1b1a4b93db31e421859d1f4e22313190360e1ed988510a7bbea242a9ac80e0383d83b35f17d52061047c668f8ec151c13029091848f23c9c8f2de349e40e0c9e50c4d8c591641b2cd38055dff9dc63072b2c802dc95964374a8e2cb8b2802849a469552101217470d31e3d212b02fbeb36600f1f5ab32749e8359850176c83842d901eb4459c68a38287907752357) (c 7 8 [4,2,2,2,4] 0x750c4e4510a228bebae191e750701c27f315544c41e77edca60646ffd7e06487cc8c14dc239541485315908537215a49c330daa9ae67191101f692b0232ba779166d279270bea16d124d4f22cdc7021f2cdc6427169550b32bcf1d48c5c0c42b659cb3165bddc2b7563)))))))) (b 128 (b 100 (b 99 (c 8 12 [4,4,8,2,4] 0x1763584a663e0881f517d3908a1e238c8564653a788a145143c07999c81e3206da95db30e42d3f9f1c572383696a7cc47c55bb0d262279a504e439174b45d6907efa5de90a27e6d310733e2d3480917f82b2303e56ae2e9442b1f4f1a4973484a8256738eca1748b5208ae6faa71144b1a3e14862a22522814d481ae9c90852a90524b849583c7c14a48b213762271489312502939a907641b92c97bfe0329bb0b43045331b959344509a76279b511a44e416886920dc90ff8158193fe85495c79486526c791544e42a9284a325cb13fcca72008444d3b43bb7707e39310a4766f154394f41030622913ddee423192d041bb290581632dd84852770f4313) (b 129 (c 8 12 [4,4,8,2,4] 0x1b42faa9b47617c4c9cb417a68cb4a1d0ec4c0df432b384103130ee7c2ec97d6241b6055412a26212eb417a684d0907d3a959c20818325a17cb65c4ca4297d409513109a1234aa8ec26aa92e4a7e27037709410594942092b9c5198905971c0c5359c2b5993494bc1bcc535df14177ce824a2090841252f3b8e8883edd8bc454a024c413a0e1a88172949e8f25e7094bc269626822775509a770c5959c2612479281858652303d3c52bba68116d1dd37acd303d9c26aa04cb4060e8aa5e13279946c94119946c3b04d7c2b81bbcb8481da6fa9ea5a085047677513d427fe4c9ebfa6277a51905) (b 139 (c 8 12 [4,4,8,2,4] 0x14a8d5d028da1868e820b7e13e420a39510a28dc32e8e68d25062a243014bccc288291858510d9386fa700b2be93f04db574a52882b081fc51b5ae36f481b8109734c41b34a08d2e9094c40b41c76502c4546c0816e6fe8287c45394302b990573237fe8a1d2111e23735980b2323d56ec722b5a4460b4e639a111e56736999252f11043092a9983355b30129a432b17413218b9543c13a56162e09aa856575d39069815d083a6162a97c34c0a082918310b0ee340a0147c843b2711a2205238c4650b412503) (b 144 (c 8 12 [4,4,8,2,4] 0xb47c44c210c4327470a47c0c056e84a33acc8bcf8e0040a8e5380a3adaee0060a3e43a2115858613484145d115fbce43006614509c2d3f4d7709a01a2bb81225430547004a230945142eb78169c4d518eb68da22dcff9bc2ed9914b40190803bf117d44d1dff43051f3300a3ea302754a56d04313d51d919d62ec0503430903e2261734509c3e5fb6803b919848c2e69b3e01b9cc905f9e8c12d2b68050172ddc860968c4c741cf726721e28744425034d31144394b39872061cbb42e9cbd88a5b006661f619284b17391428a4d19c70228199928e433fbce2840c554b01184ef81dc8989a17c0c4cb9ffbb007b6229367c7c233340c4d4b05430b) (b 134 (c 8 12 [4,4,8,2,4] 0x56c200766ae194ac9e3623482220d8280f90888171ffc9744bb08976b30308776b207444065d8092988b21363eec02a1d9cf8c2510eeecb72889b774e022b65228a38564d03b302976888f9840a40c291143bb450ee28829b612828fffce82882bba38023ba08773105031d331840610882ca33917774401404bb41653313409dd9dcf919760c96cbb25e70ac325b08386bb250ac8d9400e5c944c25a5ca7fdb69f0c44c0a4cc44811d94e52158ed042b6ae681dd8a5474f8a9cd0305430b) (b 159 (b 84 (c 7 8 [4,2,2,2,4] 0x3296e37acaa1ce7431652ed545dd98749b1e538759eb42b89fac325daa8284613c444dbbb309b774e002ca363aba136ec6db995a28556907406314d1b6fd391ccbccb3a5b15858234501474051552c5532d6dd94e1d691a446034d074034d007b776690b25) (c 8 8 [4,2,2,2,4] 0x2b48a01b0839450c9483a17138761713f885a3209c0c95dc5989fac323457e4659dd99a50a08e9282829b7648bbbbffc700a3a26ddbb8a3bb0147595746910cee9a0e90c4621b9958732f0fd9674208ead8549fa83363a2300a963f66d671b764a165d811c54d02208c7bb814015d005cd0325b31dc0aeec5cbbce28b290cb615acdcc0c88aec942c044beb4897e8593a3b0a272daee082ee7200dd929745d051d31)) (c 6 8 [4,2,2,2,4] 0xbb1c872730ef8ffe4ba206c72230e7ad74e73e4e83ab61b40b9aad30d041d5da59285873250ba722b0e6ec3988887764aca1c8366960822724a07d764b025d1d31))))))) (b 130 (b 104 (c 8 12 [4,4,8,2,4] 0x5f29905540ce085caaae8872c189791d8600b5d35c73b0037a420298405828470d0664029082abb9a9d8551b15665740282c74a611c3330d57a0584c5c820ecd461bd04506641c94050ce520ce341484553b06c05572648217671320a35250759007173100e6201df2340eae154ecba18e1c314d07dd04411154efe411c30420c88aa98ca40b12838268b832abd254c695a0eba667202b0c3371d4d742cff0c62631a8e38c3db413b066393088833e6b0808634f02fc266612908236510521018a98c677838e538b8e617128e617c3ff41070f) (b 144 (c 7 8 [4,2,2,2,3] 0x3125a98727e12ce45c2d064fcc318807099898c067e0178433670e6de2cffa721ab0cfa2130660f8605b08ba6803d680e9600e13814b3f01c84b3fc4b1704d04746718c641312a18baab17c0b68f58b80347413902d01a3a085c4b430068e3b2ee38c205213345) (b 99 (c 6 8 [4,2,2,2,3] 0x571dd4d6422d585d320ae7eba1be3cae0e3b590167602cfd744cac8d3ae0e4a6a0bb2c4c5705c76128ef4e1d13f728a425d2acad17073339) (b 134 (c 7 8 [4,2,2,2,4] 0x11c0e5f0373e420581d041d08d97028ed597c652dc3b039ad585a224cd8421c302cca980729ff168351129cf8b9822ff0c336199083fc1d995b8139703ab4125082360a69b3e0e8382cd4070ba6636c22a904ab209289a1d430559) (c 8 8 [4,2,2,2,4] 0x1d5900a3a4a11ea2b2176f7fc250b82f7bfe9b4e05c25cb4b0a25f865d0b134417303216254b2042e0e02b357474cc309581d3f1954c1941590028c40e3a452cff63a98bf536780231058ea0928ca17432251d094c28a04aa6178f321299e1765c5d5685e6177ef53a7096a639865442c1c8bc0f5a3f1845d6f029080a4b086b7bc76ac190665c87094a2ca160c9cc010285e41fe1845f331a4a3a158951504114165e0bc2f0c276153173347))))) (b 82 (b 125 (c 8 8 [4,2,4,2,4] 0x11846124911c73238e73a3e6611924230909232738499dd816110161f73231240c03086658e5da083990f38f998783203e1c9c09e08d34c8fc3ae9c8664b009b91ccf8ad60dd87ccc04063b93a4ccf8cc8c734f85e17cea485e9d33ad111046197e1c732fad1861e0921d7c5e96164a27c843b90d58198700daa3f0f21d02d5144fc874f990ee43578e21ce6f487004978d7509f0e223e018441621ce43913774163) (b 90 (c 8 12 [4,4,8,2,4] 0xab85204fc3f2a484319090a18d5c32424bc1ab05f5618fd43f0b43f18372f3b8651e9a1f87f1f76aa59fe0a213b218eb5d4a937003ed9bbe80e0a42249026e28b19fde8754d09b89feb8ff471344d579d04c374d5daa80b3ea686f0a35636a40cdf4040ca8828a29d3a8de3417b70e05b3aa66689afa59fe850144d04dcf3afbb64e80a3a831fcabecc690d4a78f95610a1c1b88c280587098259777471dc2617b61dd1c11851dd0e6e1dc9e5d8cc385c68288442503d5870ea427709956ac2a988448719bb8115409efc385dcbbbe281677396341) (b 104 (c 7 8 [4,2,2,2,3] 0xd965ea1c807ad251101cc62391a420fb1a78084e1380855db1388826c6156b4ce13d54bc2a9a85e3ed90aaa2ce1199c161c97204644cdc0147d342fa11553d6413e6e1c0fec89f5a0e13eb4bc20a78bcc43d507545520a7828135504d05dc94b4470d90e57390365e0dea92807aa967f90e3e03d548799c74f5d) (c 8 12 [4,4,8,2,4] 0x331b864090253d74288ea5d030f03f0e55090132902969b82d132e90e552bbab18053f01e266382f1f9d2a8880fc107e74aa0a5a10e3f3e10e3e22033321d8d7714992a85f1982404af93a347c041a9f90e3eba11cfc642c8c0aa6eae0c6840f05193f15455532b44abbff00cbd0e3e03205998979c26871f0907ae97a1baa8aa7e0ce741799aa8aa0f04c620537a504a062a4c58ca7fc7cb5349704d4c05082c7760c44c0a6e20929f80775029742b0235a4a5eae0183ec6318556fb18463eec2e84d8c13030f0ab5a05023c119133700c2f11252d49)))) (b 88 (b 90 (b 79 (c 7 8 [4,2,2,2,4] 0xf98426276fd747e2ec683e25de83f1e2dc44b7355d1bc4df4e3094721841925c12cffab1f6f4730fd4f0366ee2355dc2c30d24a1363c324f373513aee2618df4118d39ad156c3a110b7ab79d05) (c 8 12 [4,4,8,2,4] 0x187801391da0a4a0963e4a1e468118d5700c288d185044457050590ddeff828084e88010305512b484b469d11008256905852cc7e7d0185eba15fbc250958259ff561284b7268aba0857ab15d36cc151c26aa822468043bfeba050029fef3a23415a28e2b4440ad23e66235d48d5d15682538d2828d85274d23e2208f5223d5a0871dca2546dc15247d0184f67478036747aa8ae4a19110157f55edc0c2b848b7e35551050777d4f06b021f6cc78220504a2275028fab850aba08cc69b86f12e692b15d05d4ef1a0734f457d069398d770163)) (b 125 (c 8 12 [4,4,8,2,4] 0x1195849421e21804a2610031a97219290a73a20061411d98864a12128e401730f9f0a20f6102b9d1125144e40f0a23e20c09581a481acf8294407a387c0f01e8e85d5cd51805688f95808a3090a3025627c241584305846a81090e73e29105942b9d1f02561a31ac28882cd953a13021660a6123014521e8e3284b3a3e066609b727221444d4448f93e27ccc44d5cca21f851572720818492b1047cf900744b977398d63) (b 105 (b 104 (c 6 8 [4,2,2,2,4] 0x16e232f13ae94651907f825a39d2882fb7208d888825e9dc82a20a04a671b39cf90e6654854b9cfeae682b84a786639ea92d1808129995ddc773e8099a399b2baff25a34107) (c 8 12 [4,4,8,2,4] 0x62e5b8f93e5303814240701f0ce61e1343c12370ae12a273024ae39023091bcb928054d1907b300666158d59f68878a39f01814cd1c03047453e4e89a0895b2998480a2dc15445107819b9924e8caa126929982502a651c6e51934255c110248cacc9014ad6619a68783d382fe04fc07df938185e531ce24b79f5d01bb9ff276b69c44411a89a5095917f8be1051d02574e52194d451917f94653fe7e1d4ae9c1295a083828467fa29b703041db5eaf8381255510549)) (b 85 (c 8 12 [4,4,8,2,4] 0x31535bac80c7c11ac80c241e0d6f43ec63a473f52501d8c060e7ea4a6300a8d570322ff490d43e0d53c1a96e3e669ab2249bc31a7999c823474c824028184411654931805494b88c314f0c5947cac0291872324f0fa707dea9f008931a102ae922396e3e66060e433821a59604e602ab8382b290fa720e13c7c29357363b31a4ae0f04c5735250c403b4ab8690165392e407571661fdb4d195a477354f85) (c 8 12 [4,4,8,2,3] 0xa239d99880547330140522ff11a0a349347e9cdc0969c44344940c1524051d31a230a478940a0c48bfda46f709dc0718c78ae0a134f2a54606f3547aa598724ad21cae40757192aed2094e68d3e14042a98c0f73b30aa6e4715452730f04a723789b1d381881ce40b4e0940c0a02c080a8e39988392507b31d4371180e352505490b33514ea272eac6ae318394ba69a69c0d5dc1cc631b304d243113403b4d39b84a114905193f))))) (b 94 (b 90 (c 8 12 [4,4,8,2,4] 0xe57825d98c4a7e198675a029bca3fc3b9992cfd0a0e41c03c2d692f046507261770984a0ea64befab05133050eea20e2880803022b89a327304d2cfecc071035b1a13a53ff2e690b13c2fb8ff01d1a0b21ff6f01c5105274333ec390ea31b6e0178cdbf514aeaa25c7fa1c19abb29a2079dad0104329ffeb04c0f2e6f1f886878d4b1f344128eb03a2ca028190f0d8c6720ce34371982896330b25e710c02e048d243639092d7198282c624acbfa1b9424f19398bb59aac1494bc2f61812ebb2c08986e63005d40131294a98107dcd861616464010dcb3a2a5090af0a0c8cf0c94161c0a56531253f0183719294ad570911aaea525057741) (b 85 (b 159 (c 7 8 [4,2,2,2,4] 0x5f5a0ad249a2cffab304cb8e2eecc39d994865ab59939f99a9919459ff5602d36ce1415a988c0305e184d531475a4614fa5c6770f610bf873d49deb2f2901d86248db0ac25f93a024e927d4beb6ec5c4537adc5beae680717d690e5256b7a68293f08d3cb72f3ac5a01652b1f) (c 8 8 [4,2,2,2,4] 0x598faec2b81f1e3e06066dc562b94d3c558ddd807570d80e321ec2135760f194ac014f1f630646560a981e2e008f83e0cdd87a97a4a998eb401d5acc3e4e4a14c24b307d966564570cad215da47c7f32117543c32b58c4ae922b80614e40935ac20fb1db801b2a498c4297814691f07570925e135863caed527b780bc7c0d240307029d51f6329dc68d5485958290d9c79a02959a47c2e850123)) (b 80 (c 8 8 [4,2,2,2,3] 0xb6048d02d442d0de34bc4581f90a2e3b940bb85b4a3b82d2b1df17fd5c2d450ee4e158578bfe52c22e06e0a4601585247183887410525858c2130ee0fb65296b687714ff8386342099dcb43b938ee4bdb054d11a6e0282f82a882c8d240b3369190927d8f092c2ea450465608cac9a30c399924348f80ec21e16e60384107773d4026208c922b08da5044fc09dc0fa527258294a311041c0f2281e3296164a468047522be88220a28d241190b004820b105d42d132963) (b 105 (c 8 8 [4,2,2,2,4] 0x1b4bf560ac26168227c560bc3065091991c68a52307808b939b22ba944d77271140219bb9486d0f04825453309f666e00a4b9211aed9525040c208824e062f8492f09a0948140644786e6166a82c87d101016fde7134170e1070cbccc08cad0402ca5b94c329590e120ad141666471a3e3984efa0505e167fd28fb8b66da0bca12795f16cc4f17aacb3fc571b2af9a51c78531c2ba69b4d356a6027237d5f1d404dbb71f0921e39027b60593808925b9dc65ac52bb80c9194ff81499d7d9254107) (b 125 (c 7 8 [4,2,2,2,4] 0x4a30c5c9c117fdf8db410bc669616630cb76196ed0e319944387cdd518c12393985e6656023e1b49427124bb0499948b816270861696248cca47c5da1852720942f2b99230133900b8287aa1e03c2c66634f4103) (c 8 12 [4,4,8,2,4] 0x61851273108cb239a8afc1c08eac23b325050ee2e26b3c464a0601d042e1f0941263a503e7502d391869390f8bc3105b304a2f3129416143989ecca63182612331180a3909d9a0863b33282523d500a46563e094e4630a9e020cb838e4c80cd1804c4a30713d9c29761b89976132902f2903771700c4a0291986128249237050244b76ca15824df3701cca92098c603290134651ea8ac148f14139b9646d1469905d52527c284a01424e625e704d76da6195d9a0846b32dd342689a33b626893b7aa26a798a0165051f2d)))))) (b 70 (b 104 (c 7 8 [4,2,2,2,4] 0x1ced55f18504623e0be4155370c4824a0a208633a189061cd70dd9d54311a9049444572c85b19bb2780241264c4944f5d8ae721cd7c02c230a7c9e4b0e3089ab213464e49e0e9a46a4b3a0e03602720d92812634e5a4314c83a669eaa07332521b0d4461d4f8706f110cd840272063b23a69077343335259d5d) (b 129 (c 7 8 [4,2,2,2,4] 0xc4139880d04e31709c3115ecc3e4a2b8bc381903a4ab3322f8f87557284645e742515c5c188f8ae2f3a05fa4620b82632089283e811d416507d1f750c41402d28311f045b714b405938823ec207c35febb411d55c3166268747c94571708f4d57044111f1d554b) (c 8 12 [4,4,8,2,4] 0xe8bb1d61aa9cc0587565740cd995a41651543e411d2503a1127d7404bb0e8969a695509a1dad128194b0b03a02bb0e08b5c5f0b128235fc303a02bb3a17576398880b7351b30e8574d0eaa85d4d0ece8112504a2d1105e18bb015d6531330030505998172b610c2aa7207504056d0ea823e0b23046ad1ace9a45f045040c941705d5c991f8062fd2089886101959a50425168741f1b57d861c3903246d7259d0706b026d204ac811f8362fd2310362e148c47e1c34928e576aa1183e0761186ec61390acd20fe68d496742acac8ce92708c3691adf34522e1f035d49))) (b 136 (b 79 (c 8 12 [4,4,8,2,4] 0xfa141f4f0632b1f2684a921183eb21ddb43e4b0a5a63af402d24d45c32dd8154c6527805c3b276e0435e33257a19328669f9a3eba06a4aae1ba78d225c69dc642d18c4aae02cd4d21ba68cc083e31a6a9c920d5742f8cfc1a9346e1aa4a9811ae86524fc6d9496e6a2dcd78c11924ae0408df40b7a65032669f9a3ec209b0a4b0c70aa37a0e5345c052dcd4965113c56b70e426a75a3e6d932a1850e45c15984bb1999328029e3f9a4283185c10627785990d44d5d8c95c5c4d0d34f32651f0ac2b25308ee4b28856192bd6917f8612be3ab811d) (c 8 12 [4,4,8,2,3] 0x53428222e0880b2b61228747c4288805b9af8f813128f9681f5f45c70266e18929d28a0fb083e3b0202c8b8e0ec38438c8e81916a68ee3a6662228742407c753cdd2c1d0063e2ed143b32c602c94012309418e3b285a26a6094c44536874047c24170f83f9a204da1f2b0e4c71d240c474576d250df1a730a0c45c31530c47c1700c7f34228c4fc2785a98b74d1b6028a3e27c2e382d1f05fa4620fe69026d1b4a3fc00c7f6cac14ff8fa1404638eca0b8c4c65dc2bb82e05db61485058350ec682f8c350ec08161dcd1f87335d)) (b 142 (b 64 (c 7 8 [4,2,2,2,3] 0x7cb309a3517134c464fc00898d4b4089680d8442e681677350fd441a87cdeb474029b89422006da2b41451d4172b74b0811411dc3124662dccc7c1c94856290f02cccfc30a483c591cdcffba82b1a8f843fe15949f87664391248c0c47f150a1d331b5d) (c 8 12 [4,4,8,2,4] 0x7cb342ab83e230dd2425852d0ca3ec20f8e81f4507c752c1b89524029b8961408a08224a4291a2805888b84ebe369bc05ea9b57c7d840061622823b860d831a30903a36660f06e142d3080161005cd5416a48ccbb319893e8501651f5d1cc25570d43e31190c6734f07c4617ce43f6685570100c94c7896ec11350044cb45f0fabe66808fb081fb30086a1ccc46e9a03c642cfc1f454b0dc4a158948523450be3e2f938566f6d61c300f19dcff81866362482c63460d9529f0a1486f63353f0520b2b0a6dc6d059882b73011f5dc7)) (c 7 8 [4,2,2,2,4] 0x10a4aca12e3846260fa1416138820b1ffd0be6f1f136104c7424e182cc6399885c0c53cd2bb73e382d31650c4020194b0c4c7c07b4c2ae8252d1a58409594b71c064dcb43487504dec2261895c1ba6968bbbeff117f97777fe47a186e263a961a83ac2395d986bb1a5846a18b2e38120782aec3935771a45a308d8c64903135d81))))))))) (b 132 (b 88 (b 99 (b 75 (c 6 8 [4,2,2,2,3] 0x741e9f8a93d297b08e296b0522e7a0ba4429a9992b0ac133f1327213910728a3d2a9521d23854f0a4e3056e14f14d48f8492209fb851457d0eea23bc684a1343a969) (c 8 12 [4,4,8,2,3] 0x44750ee86f63bc59495a77075d7843aa08c4771d0993d2b1892e21dcffb85adec0bc44523bc69585e6228a35ae2f64230d25e1a5ecd4deee0e9edd5f403a2c3a94bdb58d21d4103d45a6875297b51310e4fa8126e7451b90e9e65146c5bb8c85e471340c019a85e2231250d45e28989e8268acb7353f5111baab80d53ea4354fb7856149a84827ea53c7c4fb88a4d437a788eae5e9ae63483b97a6d38b72f3f196992f149a8048527baa5b2b0f55c816f0812bd50a4d49a1a8499d4818778103f572de74d62485348d26afa0eba0d454d697b98ad5c89e17cc91b9888463e826bd77390ac472e2889d2f209a9024666060665e75410d951b9778d45)) (b 134 (b 105 (c 7 8 [4,2,2,2,4] 0xa39f464fa78820608c0c3d2495d44144909256a215292560643291cc0373e69a23d2b07b9e1e91d180859cf078912b36d7c8c7d110ea53fe0510df54f4228d7cd73e3e97c229f4107) (c 8 12 [4,4,8,2,4] 0x148d29f055109451330cb0246065cb744f9f086739f8f03e9e15e093eca66145a406398a41f65053538267b62213c5269112dc0c11ac96e060a00c8c11b46ae0e9f110ab7dff6e6aba0c4a4db3792e348d2449a6929c31f47d2053483fc668887ddb516b00c0300ee496220ae6606375112c35f39947c4d9f23a9058b174468f91dc41070e0421ccd461420ec8dcd23e2230e9c778d0af5afa0e11c9aa92b2e5bc20b893403a93300c690188ab828e8ae34947f8a45f668ac3a38b4852cd0a4acb9690ed48f99a2fb48747199be8668f8181db911b493ee14fa90501)) (b 104 (c 8 8 [4,2,2,2,4] 0x46813770711aba099ecae0bea4a39a34dc7b1b2f61d071ec0e8ca682ac877038609ba6988c83b8c828e8057d39837050386e873e83cc465ec8aa20ae5b35330ba722e23d0c6915d34cd544521a340e4a1190c458d1741c4ea2a88c8880a7308232a22684a57095addc820ec204ac3460953a665b1553a7a3a13bcf9a548ec38b9195193a552e8ea7832252c8339d557b01407f7155f4326748ea5a4a17301) (b 122 (c 7 8 [4,2,4,2,4] 0x3dec8a0e4f41e0de0693e2ba1445ca348f4b19be9b926044f1055c7d54208891a6e02316be0772504331e808f8331e8087525c6a8a38409f83dbd39510267e1d37026463e9c808ba220e3203c146207cbc44020c81fe622c7c446286079920fa91dd344100cc818008f856ccdca38e81e808f91c8e340d40a46ae1defc2201190725) (b 146 (c 8 12 [4,4,8,2,4] 0x2516ea2327e066dd74251d308055d0e8a27e610f0e6de3792c6a12d49e841fe12cc8035d0c81d590a48a22e60192d48875d2a9a998f86603b980a4a1ccf40f071640666ba0656405250e625076104b3d1939a89f811ae846065e0a40d845d1c730eee69e12dc3b219bebd87ac24590ec5ff171281d33558f1cc4a014cd555c2c838576483bb8220b98250e49f838649f9ac1c16dc64dc991b8e639ab9b2c51cc53feb3bf6e0f1542bacb98fb3d2c80ab73e9b8ca882a9bc5819051c9f873a72f1131) (b 158 (c 7 8 [4,2,2,2,4] 0x2e8088b95b0822411d0fc00ecadd743f1d0be32c22dd743a61491959230f38e63a1e0e4587e4a064250c9f85e2c4417073a30f13a9e6637fe0e7462e53fe0262398640303b08326f1d3703d611705c73cde704a7317e46518d3f2080161172b12c050101494e60280a4a73411d47) (c 8 12 [4,4,8,2,4] 0x1543cf43d023ab3d812b09e7a279bcdc550335da920a78f80e1157d0e3f79fe6a0644a3e1bcfc2e1e3a96d243096eba3e278c2eb221cc7b1907004c4fc1ec0c020e1cc04c45cf7541d0624b2c9ebd8de73031a93d2d929586f0c44a7a5601c03e7ec8060125879ebd8b9aa1e9585630ac825315b7b9104a5f8c96eba12b084a3a7a0c9b83a45094b63d2b1cd3c7cd664350c86e1bc091cba07e2cc2aa2388fea1f1852494ac99238441e19ae8cf372e43c64096fb02b737557b6b))))))) (b 103 (b 80 (b 94 (c 7 8 [4,2,2,2,4] 0x528a680a279cd09040594534517d2d95857692d802c691a68234df1271dd1a3bfa964453e9dc044d229ec2c5c20e1c627a134f42dcc01188147b22859284d3d1360c7d0f414040710e838f119ea8807b5bd91a1d6f83ca14d99a683933690cd1a9b20b154ae3830b19) (b 154 (c 7 8 [4,2,2,2,4] 0x742e0bb98138b07456064144e04112f1f04aee0a4f61c7d16899b8172a49ddc190ae4a1943086977b134b71e058c89c0855c08986403058b87a55bb92c584f0cec8195b513168c67ecd482d250c9cc44bcc4391dc0c3d010588177190645b2b0b6f619772507) (c 8 8 [4,2,2,2,4] 0x408bc459596c8a0742c25114d03272050642c9d275ac9a4a626602c640a4671e1c02a053a4a10253b21d177b09f3a8b4384d810500f3a8b31e1ca47c2b8b9cc7b25021a6ad85e6c26aa0f6b2395119313d08c4d770bc2697c59ed1e1619277116b251543b9a8aa5f77fe071dc9b27932f6530e7a1acc4fa266e094a12d8cce94604a63ce9b160ec382b998c8198f1e9c84a0a137b16ca11d3d8317d69550f))) (b 92 (c 8 8 [4,2,2,2,4] 0xd1c6e408378183568060f1b89838062380841147fbd8747b8106a7a1af0602333a0eee039891e3d2c8dc20764f4860f40c7237778b00e188564d2d83ecc78c58167aec1ed77701c8e0382f1a83ece783cf5ec05f06463e07ccc0d14a407818dc320ddc44e07b5886123889ca7013d8b01c1483b58020701f3c1e1d3d7b08c9d0105e46521ea0cde45a0d0c11dd8d43e2f3303450b) (b 84 (c 7 12 [4,4,8,2,4] 0x7a3503a665f0922dac1a9686a8a1d03a1291274d477fe64419e88a6a27495ac43a2887161352114a425115b0e29e11f6d1402d481e8ac2c53521e8164647914ceefff1c261495d1e4f438b09462228ab1e163a1146211812f4d116db4f1ac13061d13c9b2acea681d9d3519) (c 8 8 [4,2,2,2,4] 0x23804134d2068e8a0df0c0107025ad07112d00bfd2da08d2fa0941c8d6948ce8fa6900e44372da0c0804c19bd48e80e0241c09474f05d8481a3a28113720c817710306220e5a11c646a04465a40c83c8bd90623b5808d49f4dcd4bd7c09cdd529a0e26eaa19690951212828a409a69bc89860f65c11337104f72e75de3812dc956ec6b73c1bb8313e8649aa90543098b)))) (b 98 (b 76 (c 8 12 [4,4,8,2,4] 0xd65108bd9845a045145f2d091ea5a30af57e466193a095dbb1d475a91f8ae5fb7ce8e8051d1d70d44730a24f6b191943a2e8325a9e1216aa4551937116d1745d6b0fc3f6b4114461370bac2920e84b78a2a55f0b0231202a8828ff876f02204be96af8f805cfaae6f067b07a09410ea695728ff650d2ae288460c044660dedac370ee225a6120ded7c52858ae370de3a2383bf1cd44fc17128ba0babb78c23f1ec5ce616984957c2503a45fe508c84cdc1eb985c6b19033ae4b06ef3a0e2e8baea1485c9ea6ce85496ce93b8e28baab8ba2d6b771d58a049229b83a920cfc3b96b5a093a1fc8875576b6f63) (b 79 (c 8 12 [4,4,8,2,4] 0x63825e328ff3f28cde41851cc5725044657c12924255b04a46513d5f650412444aee7a6f3f1bc08bbb690614193e9845f8c9bcfd7c852fe690a412b4debe5f0e02f8328ff6b0a3fc41a7c2ec19ce3bb80682174ccd6359b82577159ce0c35947fb04f6dcfc55967f85f96b71acdc170679e11190956e0d7c1fbb87e0c97af822830af616cbce61745e9e7b094b22e8948d5e14b71bc34abae987347c2bdb89f5f947f883e3771eedd74145d4a3fc5b1e95edd8c3d9eb98b67b2b929f82f7b3345eae2e4d96cd78507450978b8bf5d0282c4d57107aed67f6e04ad733c735f8c12d08a21102533c71dd7850fc5ddc0fa8d8402cfb6e43a0eff8c7d05e39f90a873d9af06a12f5f199d) (c 8 12 [4,4,8,2,3] 0x3657605ce84606676dcbc1785a496e7b0fa563eab9bf1c35c189f5fbd60ca3fc2a969cedcbd8c5b9f8cff59d2773492091702928ff66c382637e683346959128d5737e3ce8f8f641a75dc46b08443f635718e779d1b61c732f6f1dc269f93d9aaa0fdddec1fbbc384dc703dc4dbe387eefce87022ee50db97ce99c28f61b978f62dcae5b9adecdcbd7c0771e74f620c388d370cc941ce76dd740ccb5744396928492d0d241fe9d3355112f85c3))) (b 133 (b 79 (c 8 8 [4,2,2,2,4] 0xb25a3597dec3f42ae832b6b5934944882d293f2b008f63b96b59058c008763c632e839835b0025d3b969eb28371646efa716b35d2e41e79ebd8b87b11e0dac3488306d63e3a86b83471b8b89118862f706e634302a2358b63dfbcd8638a004c684a423b49ec2d1298e0d04fc5b3d8376b50c18237bfd83983bb695f0be5e319f5ec1070f25068e87850be7a1aef4dc976bb3cd79b839d19) (b 87 (c 7 8 [4,2,2,2,4] 0x12e5a3d8abab2233d54bb4200843a16533cb967f5bd83967e3ff9163197d5170f403c5f554272434503c2e4786383b924ea9160f03c92aa67b545cb3c3e3c5c3d24aed0ad85f0951c62638325cdc3aaa8eb4222c7eaa5d97491aa61553d69102372b017298b314d) (c 8 12 [4,4,8,2,4] 0xba311a52418aec28dc5b18c18939ca6869418097c4d31190ee0a1e887ff0c06e7e328e1ba04ab16632ea20e85c6b1ac3c9235b1d280a0a4058c18da7346317bfec74a5263160280a27770c40a04a63416b0f5a47d139045c047ffd1d0c0c9484929bbff1284741122321729611ad0a11c9eba13db48e85293d590233d07c584a1e8b8651c046b0527a2378ac823270a45e5c55074c4be41193700220b8bb84d3f2e9dcb74296f17520fcda416b7129632d))) (b 123 (b 85 (c 8 12 [4,4,8,2,4] 0xae5b00e811bf145c37e29f86f1f63016ce97e285c3e63320fd6c1fadd08038e8f8193118c4eae7e9a45a455218f144e7ed7062a53c0b5b0c6567b0333a9116cfe0dac149768e2e4d8c48e0ec795c4eb18753c7c239188f762bb18322b189489cfd34cc26d481ca96d05ed640a68f86d6b8b15c552f038a9eb15e6e1c7b651710e5623a1d5c1f7345976f625db5f62ba680f9f06188aca401c18e49cfcf432a38ca0ed4c390e65170d6324f27cd60165711ac11b0aec2ba9658b09) (b 79 (c 8 8 [4,2,2,2,3] 0x2ee1c2f8316c333d652b47e2b51e140ba042594746b1ac7c41319ccfc04a3a76153c3d39823eba18da7a12c2178c417309e8c6ee0bd68155c874e83f4735e75344ea380a3e142ca2f4136a457c23947f93c0b2f8511cfb439376e7a11d45dc1626829fc1842a3a766c81a105c189dd1d3b0b9a05e75035a3a324883999bdd458a7e170c614630dd5a0b176b0e419f721534bb173d7b) (c 8 12 [4,4,8,2,4] 0x31dc0a5a3983b2241b58052d1d475347c0155e65421845b42de0153a5ad60180a5a39a041754a06b47534dc5dab40a772d1047581548e8486f751bc2c4d0b6446d0af3752cd208ebbb1841a113a3e9a056ca3e5f0907b4309b365f029d0c27b3d651708628939889a1d058507b29408f6e73230d0866723bab82e564393c9da141b7850a88e8ac63835b09c520658c2c2d1cd44c42bbc49c3119054d3f4703ded170c40b9885ada7b4207cb4170c989ae2b8ee5a7ac6d60c5af5a0095abdff5d8870652613d00441d498858da5107a07522460c3b766177098b))) (b 138 (b 73 (c 8 12 [4,4,8,2,4] 0x13a4727552655d0d22a9e8248c22c204806513d19a28463711ccc69f12a9cc01ca2c24547095f0c4153fa5e5ac63998c1c3706e37fec21987211998dff89be24e30ae89ae61353cf6c68e7e2687e24f8ae85b269f887220119769490b4dc7adaaa0f5ae5536b58a93d4d1f41f1cb68ba218fd4b4b186d5f17c83fc6516ddc61436b00aca08b6906c391a9098b0c71a071b80e920898d0c374d0c66631c1ad8436118440c8aa5962c240485e66468a54953d6011b886c23900ef6549685bdf9e0be068d2f0eb812d87039182f2a7862c2f7b633d17) (b 63 (c 7 12 [4,4,8,2,4] 0x2b93a3a398257c733f1021ece8e8b48a3485eda095fc318a12691a4e63084af87a37198ae469b8ae6626f893857378e5d58ce67e8e07cc6d26380b1ea0d8c6eef22248f552198d66efa0bc7c8e3d1ba69f942114cc7a22b2fe87e5f2f04563331b89d633d776d2a402c8db57d8e2fbb85f6d1dd8e61b48dcd703a965098b) (c 8 8 [4,2,2,2,4] 0xfc6d0b86e692db29782d3d871022ef61a6058e22c39ec1e819a405372fc30be0f9875cda0742d6c94457301cca5f0900e56e799246ca2e0ea727e00e02ea3e2f63470bc623d0bd25061e88c8717b18f8172f070440b9791e18723f0123dad0ef72adefcf1a42e22af80b177647c5e1369414fc8c103eafa3e2f634700c371e847011bf7e78651fae837fd17828468282f87b216461b4166e223e9dc3e2f638b27))) (b 78 (c 8 12 [4,4,8,2,4] 0xbe318bd5c48b1bd83e5a418245fe701f5f914f0446f633f1c4de5f328bc1777370046377038b0060a1c43c83269a58c7c1893ec67e16c297ae82e0bf390ee76d3d837114d0bc2f1f69c318a855d02d07838110a015d17f0e1c5480813ce1cf861287a305d422f87d52130616828ff836f4d05a3e1693cbf060b6a595a5c4269a47c690fcde9a1783094ae4f439522d5d852f1950e42a790a7530c5c17cd08abedbce1168420b2a04be122785e8b0b06228beca178ea0eaed26194485051d41602c7d740ade9a8e31b1c05430054728ff6390c419f97b781e0295d3c171ec182404025f79c18613cffada05109fd6d835f8b23) (c 7 8 [4,2,2,2,3] 0xd20b93cfc0b9b98dec1f9dd4400cf5b6ec0a5a06d3d370896e18723697c17369a48bfd9416b58c4020b5b57cbc0509a663de79ea180f048de3c092deb83791003762e2685c0cf5de2c7b358e6023198ae892078dda49a22dacbe1210c042d5f3d61)))))))) (b 130 (b 104 (b 123 (c 8 12 [4,4,8,2,4] 0xd3bbff1341c01485342683e0de9060c643be9ae21f46a0e26b06f40178582368220851191dcb4fc00a898c85c594311081c83af3fc65042d1f40e2d090840e2d1913a1614908b58dc5ac0147473314706d3a3998d5c57104c4941c00e8105cf19134eee62bb181d052521990eea2910cc0b5ddc41784f2edc6404ca40a5a0d813b72904d1ea2629a015dc4d2f0a2622d137d3b07751312347d510521550c6424c85339650bc41bb6b0717) (b 133 (c 7 8 [4,2,2,2,4] 0x1c839cdc1bd0945cc4bd095c41be68baf81739064dc4a8206cdc0a42c5cc6038c9cb58c65d1bc1c6112a080b5d0bb9a2114b1b882d7102c1c0db0948b8780db08780bc3144c4ba72269289b359685f191b3755) (b 98 (c 7 8 [4,2,2,2,4] 0x71048de1b55066ae3d0bc6d740c99a6c635b4e86eec032e29f3a18e655c0ae45fe19716b9b0d83d7315cbe320647a0a360c99c5a02cbf0c19113355370e29b6300711715d0b6160cc657554e4104ee5a2211aae227a8290806f65543b968be644416760bc6c410377e5e220bc30b90d99936af3219aaae820cc8573890666b75c991b0725) (c 8 12 [4,4,8,2,4] 0x10c08bfd0e66c27a1e0c8c23084a1cccdc5b391743b18cc8615d0de66f4732eb88723735d8554359e8cc18ae8f4e46e6381c3c5c148bd840b9cb3807173d03719f7548280a08e38e26501423325e046641c95046c0c27b3a13e355cdc2def8d62e72029745d1ccba55ff363190d3c31cc85ccc73610f1866118667e246a7cc9286e6b078826f358612e87e27fb8830ae878dc1058b2e6761259917439d90e4441044402c21e2e3633b4d860509a7d9b0e3365e0cdb2ce3dc306c14dc7109b360a0cc443b864a0deface252345eb95d39014370dc6fd437f10ee5d6f0da781b27eb9ac39071ed3d0f3329615521)))) (b 92 (b 144 (c 7 8 [4,2,2,2,4] 0x32dc4019c9853421006c330994f4a55419813a399d68661dccd1ca514ac5f1390c2393862538e0e4c49a0051dc48419807a272bb61838d84a47818bb071d0068e8a0e4f46f1d07e27e74d2285a581d3700e4ec60a46c712d610715ca1848e2361d18d14043d00e36679e82474634509d340c712e4a59a269bc1c3881d0407cd0bee2528623d348ad34b0b13) (b 129 (c 6 8 [4,2,2,2,4] 0xae14d060b0e959e9367416af44b12eec2dcb530a6978a9a0c52c7409e189a96162b809c08d8257dc55423f49dc8f4b0cc1c972582b09cb83858088df48b31a0d838b2132d716b) (c 8 12 [4,4,8,2,4] 0x6585ce84c360d4d63706088741325c183a7a620d67b9e06c26d6a68e1ac842635aab18359d04c0b4b1ab58330b01904966355bb0265fab0634e1b27c1663039a83a31013ce16973a2b8332665d3420cc8d9767a62aa4a2742c3a1ac2c3d258e8276042dad960c08ce85d3d0cdac2c35cca0d941fa58e98819867d6d6160e453336b4532a388a0a674f40a65c2c21456b632b0bb55358164e8e8164dbb330164dbb9931176339d470f40b265c5ad8c17d54d71e05b3cc653ab05dc16b3502c05a9874cc5dab610959))) (b 100 (c 8 12 [4,4,8,2,4] 0x9590c41296258ba6263ab032bb1ca5878d35da59645da5d58961f77fe318c377fe0e694a41d18d14ac1e878dc8d627f9c92209264069a4a960fe64d60959770129604a0a626355165ac308491402a5a687a186231aa86109ab00a123a4527c4b538114b81370a34e621ac1e72c69a42349347a090d2fa19269b8d226d364437a69fb189a09534c419189e8d2c61c56426ac2e9c8c47a0902c2d713708a5ac6d60677d09cb35c097d450ec59fea71c463188182e4425042766f633f4d0f13) (b 96 (c 7 8 [4,2,4,2,4] 0x1b81e0e359a51c094170c0d965041c24bd012264b0b3fc126b560c833560243226ca8204a5c09c325aa858414b0336935a0a382592d584a28aa078dc64078d9acfc0e6ca1e365589b4902094460c6b373506c26208d4942d3a8a60d88be9b8522d590971) (b 88 (c 8 12 [4,4,8,2,4] 0x23a453431318028aeba669ab20aeeeb24b0f69c3a6e31c0c82b0cc37b4e4b32128c66a6b061a72509ab036070019b072509012b218664951c6b5b9b8de134d673722b8bc04bb9bcd5658dc4538137153cfac8faa7104744b184cd4e3e9ac82e33e02832e20184461a24cc1536dcdc1fa8b7c4aa7311bc7e6906fa748ac8326ea20f4747137066ba4a6a2194e0626064cd9672c6aa2671c193998504051526f7d022df4e05205042441691d2ac01a3a0a283b5cb0986128280eb9612cff1bc6f02967f874031304a733f4bab4d08a665d008d66e01857250547004e630e184c1c0137ae4721363710f) (c 7 8 [4,2,2,2,4] 0x8e0711c028be641c0b2380b992683a8ac88a1b135645d552901651bbff05919129884a8e37770941d2c314bd746e094f46e058b3fe643bbbc76ac1cd4018779b470bd8d4e3180e23bba88a4fc145341e443a82f1c2d7703a0c064dc4aee3e838284ac8ee0b5dc9477370df8e37978ba1296bbb1825d735ceed6165352eae6f073571)))))) (b 122 (b 100 (b 88 (c 7 8 [4,2,2,2,4] 0x748a0187335d488a489262399ac19beaa8f8458d0ba9245e91027e22c6a681491ff8048a660e91636a423048ca2300c748a66fac6044ba3e310066b2b378062611a3fc2199d633911a00828f88a00ae94e3909bbb1808cca4934c49418a694e126b005571dff23d347719013ad4d1369c1f1d7d5537) (b 133 (c 7 8 [4,2,2,2,3] 0x967a4905ad66e1b886369195a7429a8483761882caeac376b090e4019ad24ac2b0ac733a6bcd5d046d608dad04946f1884b85b08190b230908cf42504bae4d034907d2d6b06cc4966eaa09b4a62189486218a0826d29894a1862124c544525a6690441290363) (b 103 (c 5 8 [4,2,2,2,3] 0x399d07a62732b0aa43bb090a6713b8464d2f5537) (c 8 12 [4,4,8,2,4] 0xcc877617666ca6e1cce8026ecc59420dda1a482e9cce8abbb091b86e190ddcc372519425046c61874140e9b804c42059424176cb4a1d8155030657a92604748a2230db4737d024c30c586e6cb8e770b00c00d9514e4264e596ec1d0197b197dfe0816549bb124dd546b01786007020b23bb1b416c2ca121743f4a13ea4b41f8d13a5e06c65207405978f9981f2f3d08cca6e23cbd24228166e22a48886e62e6115dc4100c1d11093ae0b025d988235fffd48a6fa1615222fdc317ceec2daca124781d0c48bfd94f52f670c4f48a4880ddc1e8c4fc06910b63512b)))) (b 88 (b 144 (c 7 8 [4,2,2,2,4] 0xf93c4e9cd5e1455379cc25072faaaae1567464fc1540c1429c0d5c7d74412a8ea2ed4e9803632e9c84111106140f8653904337d1f0650a231b80c0184998ae4a0a3a398021cc563e2263330e64ed0c28411c87c441f0fe0414cd44319c43faa09504291f33030033e474b45) (c 8 8 [4,2,2,2,4] 0x149514190e9326b57026ca4d065ace407f240122e0b592c28ae0cc7c0f99b1a2800c462b99bd38ae8baae17c8c1f9b193901f0123358c3c10f8e907c62565e07e3406071d99571321f9b19259d0742e8184524620055c1988804747c198071e3a03ebb4e718ea7b181385249c89e248cc176647dcd5c9424c089a231f42842abbe851850898c64fc8d019dca77b93432222b87c141f5e80a66037d1d3755)) (b 136 (c 8 8 [4,2,2,2,4] 0x1147c65470385a4284a5a324503e5a0304a39118c83b088a1e8c8ac193951130ac00ce44c56ba2f98c660cc6c3c072e9c8c8332b4510a360e23f5f1b0f06caa722f88a3e56c25200cfa494bc4614491567e559564a5f0a0644c7d741fd58ab3fc701d330fd7c646b92ab8f8383f5f0aeaa30c68aeba722f9140755ab92b89a805878e47447079f98e310e41d5c1f9183fe733454b) (c 8 12 [4,4,8,2,4] 0x1d45d076f710d843d519804eab086632360eb1c0e07e1dc5c1432b4702d279249dc55432b092c1f8d92cd630d58260084b2b880fb0848723204d044e4a0ad86ac0391896193f1944304f8e053f0e6560e46c200d2d143d1d7c2d2ad74312ad74559044d94bc35ae83f115f1ac270f2d0d4371b0bad65f1365710bcba04838e2026ac9c0dc1464070241585046c41072ca410644ae2d61c8941484a820ec356268e128242f1ab7872260f894ba61072270201b113514862266e099297e1825118457412ae8511361c30ad670284cdc13252d715585)))) (b 126 (b 100 (b 146 (c 7 8 [4,2,2,2,4] 0x3765167f80565a9196442063d54fc052a98c633b0326e391f63cc44c0121e261faa9d8030787ed765130cc321bc7aa98862171021e48b28489165552a405dca04fd8caca409d486e195502d711717e66449dc944503910f4b) (b 134 (c 8 8 [4,2,4,2,4] 0x2312fce4b89c184912c5216334214cac3b75a0d582635c437d13074170b4bcb0644b43451c57208a2085a5f3e384cd54c933ce86461e19a5c0ddc41623e71902fcb898be86531eaa00ca9010060219e077e83ae00f5d7c4c310c40319d39060c0f6a4c403411d59052a60a50c31970a416a40131dd2a9512a4a644471b80b9108948ce25004537ffe0e8534bae5b03412b65) (c 8 12 [4,4,8,2,4] 0x8a022360381490927a7d0e6cab66202541191b16d46b22496c363f58c5251452b041ab16c3c4c3d2bd500c0185a48591eb28829263427e132b6560cc774b0cdaf9b060dcc81296464c6867463398b6264b046732eea831e7191b0f064248cd08925915cc89236ab2210c3c832a8021e2639c0c7543c4e8c18898623706520eac86237074b6450f4b017988e9244907ea8d8025908c0b3080d24a4f44b096beff0b29452b17))) (b 104 (c 8 12 [4,4,8,2,4] 0xb885c19a0266ba3233974092e8022faa338cb095217094038d65e8e87051902181f543a1eab35a380a7111c1e0d85040e6741841e7706f42d039747c1b9697dc40b4ddac835f1888e710931a8862632e9140e2d77ac65a1c42ed636afb0949061d18d140c9b894c65a38825470761411307425032b62092b29788304a17313b8e8cce8094fd94259d2d7113ac255a74642d8c8824a1358462208e84b2a3ac8b625208121f92b597c0896932ab6108a838604b3e112d17d14c2e206dc4eebb0e22812af9dcb4c2e208c77252d0bf5f3b9685104a7b7ebe12bb9f8c8715f61072dcab775d9d35) (b 136 (b 125 (c 6 8 [4,2,2,2,4] 0x662e510465a194b898920c7325a033d07c773b0ca4ae2666a025721923064941283f1c12b881d251777334b) (c 8 12 [4,4,8,2,4] 0x6ab6090fc591a8f83584898256b35712d00af14fdac12b2009776b710f9aae818cecfc13ce1740e46491b037232d0dc37293f024744c71047331dd8c5f3583b8968059d9986b71833f05d073b80e6332198d8aa123ab229c8c36998220ee201c24091f01c620b171d4b07c3b710ca094441c7763710a2592319494df32998f9682a84a85c40382c2e1f094b1d0498d0b1d8926371074777108cb63657c767a160e7e6a3202cbd079101cd42a9480e6a124646c2a85b59f92216a8c76916b124d5c415948d435191761)) (b 96 (c 7 8 [4,2,2,2,3] 0xdb8968a505d243f711b610094321c652d1406e0dc41d918089f92b896847026948c0b898584ae2c22381226024a40292a3a5a2b58389e824369b8dae2ca1f86c3e310ec0556b89b8c96804b6a4829090b6182e3505a7a1b6d716155) (c 8 12 [4,4,8,2,3] 0x6604b288e5a4500c1ac94065a01a2e68983b2d11c748a82006caba01206568a520824a320e3aa4a5a094cc328a9630e1c454701dd7137121c6d6f8c210d144f6c7e8e712906407405c4b412a188e668a962289706114ac821590497065e038b436114b4ac45410db0b454b470264b8312cb23587716b1258609282013d7113492c31adc41f979c4b41bb892c763c310c5641ec09a86b86093360f3305a6ed6e24b195517))))) (b 123 (c 7 8 [4,2,2,2,3] 0x210137d1f03f3a0e04de13165470268fdf1549d19db04c1f9d1dc2313554f3b2d03bbb7a4324d074713ad61de8c044d052118e43df0772d5555ed81f9d2aa79db089a190ed7a1f4f0ef3a014cc8441476509eee21551d) (b 129 (c 7 8 [4,2,2,2,3] 0x3284dc313aa83236022bbff55c7439a8659703b51050769a9d7d1c420b59d948c89846aaa1c2094a244cec2886c4c4386033555121056103355352091c2a899d82a99888553305211d) (b 141 (c 7 8 [4,2,2,2,4] 0xe2ca2791c30b28d938d60ed749c1d8e8770761411301b4d5d2345708828e80bd1904440a0775702a328d041d844e93b721b1f27457d51db0809089e0ba76834fab1c42d10a785ace2f8db283bab0f8222d719d35) (c 8 12 [4,4,8,2,4] 0x35c706a09c1d5a74336b8ee3219beaa9d9560da0a38824e8f8d63b20806ac00a0aa9088e066220149df48c842621cec3889b181b3b112d0cc221484d8d7421668abaa3b0435266ea842763e10828088e0a9413b631303e554f023860533211d02e8e0332d3b295509817075051c63a8904ec6c154cc861b110a266430d82956410700e2aa89d948191b152cad5cd354a94f3b0121610f)))))))))) (b 126 (b 100 (b 124 (b 98 (c 8 12 [4,4,8,2,4] 0x1667ec907e1a5dab07a1a16aeb293a24a68b22a3282d4deb270363d595d020487fd9635647554875ad0159d953a16121b85ddb1eb243d65590863aacb28b6593f4e858c8f88d16a6a6c5d05d23155914e7a5b3a1dc9ca5170b574fc658b655feba096515615c0ff02a5e89d35ec1559eb1ec7a5b04643f3159b0231e8aac8a1095b658103054851fa680d5105c1b2e2e9980cf4058a47e1a0481a1b085d39048960b9f4ba720ba18a86533174e417991b81217674d10a4e1706623c5072830aba361c80a3607c2d9c07d96a41f9d09e14a41245714ca59ce9cec385a316666491442cfc67371911) (b 78 (c 8 12 [4,4,8,2,4] 0x830923342850ac59d0878b839830b8671119c9f059fac8927b3281d086783855b20c24a07c4334241864f62e851b00d4294d94f4360049ebe7608c2d59019e9d6ab1b8314cbe14d0c46ca56120180a6ceca970d430fe0186f981a2272560de5d0a960643e6e1dc340c37111b065438f072caba1963c7d8b864e4b6160061a85c9329eac8a729869f417a3037f1c1299f42e5606a6ca6036957cec8c5414d94ac33b1984973713258489b85a7e564b0df08265398c22724f0d84b8f088225a6ffa02273ce4f0222ece1b04c366efa2443c7e2799d841b1b889181e5329e047d3b8441f2d3f034d) (b 134 (c 7 8 [4,2,2,2,4] 0x7c02a1208224e98c077e11e9a83a932a747c8332a750a039a00702ca607faf958560058f346dd4b347c820d934172b534707d664ea1734118c21a0f80d64f4068185385111b8306c53bcff4d17c81007025fc7c0ff0b82201d485d4cacbc5923c8c018d89eb213d648e742cb3675b6415305906c1e28ac0ac342c511dff0328f51dba15f3b) (c 8 12 [4,4,8,2,4] 0x20c89c8c23086964f40ed64e43b23151843e9a1d8b2bf3f144162cc08a11c86856fe441b0bfcdd59128c762a0b44c969a3e06b09061954d669a1650263463b0351abf035040b5991111909a104e7c4ac104e40c4c509c9227a00ce47a231559051a4a081882209d90b222236ba158862bd50430b4115966450a0ce1a72058350c07c771e86b22a077331a42a180c292d089169f9d95a6b18865b2681606a689843155901a86175641597869e81a9ac2106dc11ac9d8491b06ca41b59a3113544d530a483220b4acbc111352c045c62a464941a30317)))) (b 99 (b 128 (b 151 (c 7 8 [4,2,2,2,4] 0xf83e02c0bcf3f01959381fad00d8fad7d0821a0185655fe4eee2f84e3f2b0b470168e29435a4bd031d0061615a0b492bb7044528214ab45694917f85226620b5c44e1688bbd185659a385a85a31059a47518e83ea30351cad1d690105a121fc4c4a34a6eb4a50b491fcee0b12804c7f0d6cb82d130d2f1c51ca8c2ded13bb91e160cda4334fad4d3b) (c 7 12 [4,4,8,2,4] 0x166ca5a0025d0eddd3cb44cb612ac869d3195545b16b4c2d8f834915447a792cb8271768c49d709404be4b9145dbbff3bc70525a2607a35c252cb899a328c4cb5dc6428c4e3f9dde80623be7192e13b288959c85b089c94ea32517a113903c94249143c9f77ff8e188d2552d89472821c4c45b0120917f8250109e4e838eca28822720883ca32d257733)) (b 138 (b 122 (c 6 8 [4,2,2,2,4] 0x17c9965195445212e08923303b9786b9b38520d3911045ad2f091a91fb2a69689b0d2aaac08812fa82088fca4090d6543) (c 8 12 [4,4,8,2,4] 0x2d3b99181ff332244954592acda747f0f1701faa07996656c20957fbb47607c887a07823328207938ba280b017239a489fc8a4e05ddc8a821e19d04971252381ff8e002823a911f58e0f27c165092ac0b8365cf40f1381e0ee34fc3d030d149c806a3f784a0a434f66c189492217470185825cb1fc2f0d3d3f4308ac4ffb92442f5a11589ff723d4748b5a8207839c76521897cf5bbb8225e1a218725b652967150cf820ba4417384eea417819b1823bdb0338f45b8a0a6e76f9c9c5c7685817e727910f2a52213a4483fd947387813f3878b852513b3f4d)) (b 123 (c 7 8 [4,2,2,2,4] 0x2e215ec17b30f26455972520c2e0ca6283a30ecc84f33855b0e242979880b2ccbcc4b353af8658f55a0c18710f6584f652ac787c7401af89f3a0672c3c7f078833b56761209e8ca31d208031d043e7c520d19887a478eaf8648c9280b3f0483d0c018eb2cc9973d3b15) (c 8 12 [4,4,8,2,4] 0x1787ffc0559d1e479eb99b87a113d8c286061d9f8921caebfc738f48889029b1fa1b48334b9e80f769e8b8762a0063a019d878869f1baf849349c09268b30941934bc395dff85a5e0a8250cec088b4bc2d275dc8676d2522688a1e7b077e31a048c409269d88a827b0e56c0cab1f88f4d0f0161a4bc3434d581e12534a6224424d2be1a5560f4942809035a75c695f65410cab60759424b332b480a183b0a7ff3482ee1e934a420ae8a341294914617fdc246541291a49aee860dc5f092094825e7194be124177192d13)))) (b 84 (b 123 (b 149 (c 5 8 [4,2,2,2,3] 0x2b0d2910c81011fb3e7ea896851a31f8c9881a9dd283602ea099946515194d42b3f5d) (c 8 12 [4,4,8,2,4] 0xb4834cc88d425939cc310592c28ba41903332235096146c8d3e844078ca3c6388b3d681b5575154311d8c8585b0dcf8a7fd6399ae8a71d858c495e409aa80ca5cc44c330ecc6b42ac7995d7bc7d0677475d1198864ba78532f098ca3cc4430cd2e9e1e5563e7c0dc1c2885010bcc597342f1222f01110773e332927d5a4fe393e2636d7cbdf59c42c18ea3a0e98885194b13a0fdb1e4b73e764b9585848626883f8956989282308f34241eea1f7342bdd4f8ab7f3298ae851b980cc421879d8751d095fa2fa508e75e7194b0e4120f2b0b15)) (b 103 (c 8 12 [4,4,8,2,4] 0xdc631e75028a629988664d05250e4a51e63c94a7190b0b666270549ae60b666674f0b48c2408ee8459d330542c64134cc440ac785928338d88a66120282a16e60cef20a33b03fe449421674cc8502858c8786e07b251bd6114cc4516918480a0b7323c452311e9a664a04b9222ce998158f0343c2c66efff1c15bc8631248812258506f1e468857b934f3b39bfece2a22042a6d69288968250310a6639ec853cd269b2ce4a22b65e2d80a02a78da5c0b191301d848aaf832028190bdb091144d20ff0748e134244a19e7c7136ce443c22998640f19aa8c909078c4664af20163311090c4a30b258543) (b 138 (c 8 8 [4,2,2,2,4] 0x1341edc7fb486a34c08fcbe8a06622d21a487125b0e616227f5612e4a8a04b328a5b3a09c83fc029d967f8a67e0863309c1910f14c1eddff88927049cc73bbff0fc714c2d189f97cbc1b8e61e4e03dcc35fc068f57c271cc343d0c540bc8f25063fafbfd74029fcdb2f3b0911ed2649d928122543790b64a2da5c245d1342a4a02203819116829913103391c70109c107e9a148a80580cbf6c242d355365) (b 98 (c 6 8 [4,2,2,2,3] 0x55b31761455ae84511095779f1c3c88a18ba893ebf811ab024ad46b24542a445fd554c4d136effc2d1314416fe018030902724661686f20f56ccd2d9d3b) (b 128 (c 7 8 [4,2,2,2,4] 0x89740b464a7251666647e7cd00885edd99134f06695f0121d51d98035b10aa31e01a1d384ad26209d4e0190c0533b3cd1ae33a71d6cc742d0677e86d2022387fcf00a868ea72711d740889534171a338cc16825fc0f05a5e67ceaa47823ae0585a5e43338312412a1858bc0b7fc9db3b) (c 8 12 [4,4,8,2,4] 0x123d09dcd69c9054cd41c882ad2be0243c0781e1215cd0110c5a0781f2215cd41af8648784854ec9c26a18ec4688979063b26938128304aa6b34d0862a3a10e3da4be054744369010d5517c3b1779f1c5e01a1869bd01894695f00f25ef1560404343f4299a835f00fd541e68084d0f3b271b05a6e264141605868194b96a89281e7d16818098334af82d6911a1607a880fb92281849d85fe687644549d8910f3396f34242d690113)))))) (b 104 (b 81 (b 103 (c 6 8 [4,2,2,2,4] 0x2d8339b8af893827e716c360ab3978ce07bcf2d5601430901433770e42c642768f0c008e89c2696d180377feee169479229b13fd9d065e02f1c79a34325) (c 8 12 [4,4,8,2,4] 0x4a5a08c690d71d945e9217944372d4b9281ae3b28bce409cb43c4a1a8358f0947f46ca3497a4eba081d0c8e5e41d4fac8081692ac98804bd2ee2e3b8e83728bb9384e8c3a1bbff25691deccbde4138b56d642e9c825bbffc70e44afe638925b12b2a085d5b012b69a25773533069250048c346913862691d0624a17a37905412b2094253377209aa19a24909c2f46688bb3f5668a7c049f248dc1d010953e3777c910c2d770a64a5e622e82e65ae81d01bbffc709402fe349787b338b832d25cff99f245d0177331b)) (c 8 12 [4,4,8,2,4] 0xd12e8c0d352440d8086c18ba1b868ba66021859ddf724342fd5be24a0d8ccdc14ba820fa6e10c72377d01339470e71c642c352c0eea26e23ac87937041feb319470b0d0437925052e9885e5d1a4461a0ee663ba1d688712f23cd0c0244a878e2f0b086fa3ec486e25ad774b18e9663be902431ccbcc440ad90c4a0d775910c27052e81799771b011d006fccd474141b5d122274366a44bc8e82836ba0d4e7795db73301e2e8df98518e82974f40f0bd245d069290c052ea8c1d3d9b8de48891d618f21b5d33410540950e8434048ccf5641992bc8ba1703c417bd70cd5dc1331b0161)) (b 89 (b 81 (c 8 12 [4,4,8,2,4] 0x388168991012a35912472250ca47f5943f41ba11d412c850b13fe04752c1cc79b6208b9a59c39b89da8df43892968377d1da44593cd18cbb8691d2484a36348680a92cd812b32687a5809d70649564194785c6954c08ec569dc5e8de50c2c9f87e364094c7625834dc922a1dacd340a2935bb624c0866e60692b489219544ac78c0a59e247a48689ecd05ac848095980b46bfe3c95a7f4b381792f) (b 87 (c 8 12 [4,4,8,2,4] 0xe45773fe07d29225a34922f62c8aed97a590a882917b8104cabd704c932e0261fff9e7a6b85615969e998b6ce17a9573fe3eb86ac32d480b02285942aa6562a4345354e69c617e5ace04050c2401005c42b5e92d4c3b959ed0400868eea5411d14a82296f4a68c017090cd910c045ebcf0856cf155b07a2ab25e2e12cf27229814923c85958ca01acbc68604e8c3c06a1bd9460f2d81a879bff4a388148252a8968d17940904d10d0125) (c 8 12 [4,4,8,2,4] 0x3c92c0d1e4695503c652c34aaa89c81a2951d4696034f68638a5819e2896c5cb1cb88c1fd0990e646fd47b51251944b553c82e06dc7f9fc26f6016941a14ddd2c6d9d8320a91510f0961b7d893705e512b01b5b2f1a50c34128d82e86261981e361a5670217437901053d9770eaa31906ce6bb1210c82f22e83c542b4784be84b39278e6ea20b6c1279473a68c2c91510f409f32882a2f1b0cc0b2f32b989b658d91d0c056439958a51ed4464e40d07b2b050686915969fa8929fa178d8aa5216898197a8d86812f26e1a43ae23f91e262f090862f2b7314e1244b4c080881010a2324080a3803223c8243f530127983a70f39a3fb32f595f))) (b 129 (b 95 (c 5 8 [4,2,2,2,4] 0x1343379ad0792f1e5feb41e4bdc4fe4b6e104149713030f456978277d13b75f) (b 81 (c 7 8 [4,2,2,2,4] 0x12c2dcc250a824c717ee82f85a04ac967997ad0d4d24d05213d20b89a4e11adcd5cc1d02c240b6926a58b75cff928d8364b79d91e43c8bdb825b9ff02c08091e38adc17398963919fe85f381a398564f3c84858f23ce6ffc09783c8fd04095f0b04e067381657d1440547eaa4ee60097e04e96181ea2670350d7925b719) (b 130 (c 6 8 [4,2,2,2,4] 0x26b6c3206b981d011703c9c1d12c2c009e86436effc5501ae60ae5c0c962a05c3b1fa457c343a3625a6bb8995517206973d006969a262a8549a1b7f) (c 8 12 [4,4,8,2,4] 0x650fe48e1999cd542b1f70c15b2868e80d092aaf83a2586bc81f95e187933398b8aa0bd2c54f2be02e124e0d25896f2638f2ff023a0b9860d9daf8f205cacf32e048552cc7005fe0477062405c4d473b1b0821a3f0f38625869382a790a4132301b4efe127606fb4093b915f0289d82ed8e6ad049e504099dc343cb44548203023c94423c8c344d2b7307312f38aa5858e83d390d84a028d8fa123db90ce013e86c24a71dbc9340117bd04a2a32804fa1b090ac969a17e3030f)))) (b 94 (b 75 (c 8 8 [4,2,2,2,4] 0xba26591596c5d1b911660603dc443231b05607ea856f6065996652c27a2e0e42543cb0e9944323056ca9104eee7e05646862e1e0b486361957d92b212959e8a8254316b481a03fcc33ad2c8e84a41acd98670f11e2dc9bbff0b4bc0f1303d0c8c0d05b726fa18983a41590878205948b4ad94241304eb4058eb8c198ed6ad966bbff27ddc9f2f05428ca7ff1d0595645a016cd3e1a49412170b4379) (b 87 (c 8 12 [4,4,8,2,4] 0x17c22a087815412704e03c5d068c0f391e6825b21d58d81e0788a8649c0ff1221e765f1308ab61956cabd741046f9d4a76acec2d8591405c12255377b333350822a0996c86268cf4a09be9143c5c11581fe1e8610f8c0fbdab092940299a292a5809a5024b40b9e9482eab16fcd4a161a8ec2db5d9505756420998db20858ba2edf907fac8820ee664b465af23c881351a4f2820ccb6a4232488267e2ba1682d3d150b5e424a0b29282d7900b2211915043c02a18cc92304d302050b65052162f03d154c242493a0f2fd7b8bfe093d290a5744309be8660f6f4341e99c8653fe9aee2d81fe646b2cbaa5591221e9dbd0b172b) (c 8 12 [4,4,8,2,4] 0x12c660b9d4f4a41a1048c1a655d034735d0b027410d2e82b051dc9661a0df9281a20879ed441e4ec0a878f28697b60d21a5610c352ea42b258260795849a4f28216104ee0b0d0562a790ca2a79415d591d14ab24b0261604efc12fa3c938ff0c1e44a3d87bc632737e1ea89a23d590648a1cc3c86463c89407a58c9c85868432304b1e516fd0cf64a0abe0acf41359995343343a820e65141271f95e182b1b1e4cc73074563682ba083562b1b050f0f46a1b0ba36ee0d89bd94a1b07a771a0548c8d190d8f5756462bd46c3b351f40f4d2b4361))) (b 134 (b 69 (b 87 (c 7 8 [4,2,2,2,3] 0x1a843a74b10c1e5916703fefc1d1d8963b5514c766a022963a2cb8cb66a0a62be67683560943cb62d998298112d021e14af9e50c5c92d923a3b59010d25e0d3823a157f8d37b02ca03bc73ea1debc87d112daf817b90360482259d84319e0c88786a1284a3bff822905eca1749532b) (c 8 12 [4,4,8,2,4] 0x6a221a9647459086a16103a864659ab1a63d0427684aa3cc786b5622197223c8b888b2baee329e410d55426a59ab41332effc66149d43c519d11a3fa8b082210c653ac3be274f2224eb099e28411d08866cb9d164664fa187f99d81d430ea1a293ce58261dbc8ea21b486c7af825270ec3a11cb0663a11ab4b01f85fe138430f328ee08112f1d8ca432779194c2298897da44b750ba66a502322a24b292b244ce293a80b9e999cc86c200d4369910ea0d034b653de3c8474e4e76be2f91af2a934882cd9d0b2e93303c0d5f433987d5f306a52f1c4b751d01)) (b 64 (c 8 12 [4,4,8,2,4] 0xf23c8d7d442e93846f9ba8eac8ba2e8ba66ee30d44691d412441d63e0ca1690d5f0142e9392215051b0146510c77fc35a445069495b0812c562991194289592c77fc771d3ece13433f1c5076ac2ebfb842a5636338656791083865ed222668a66a258d3424112c02d3a0f9d584a128883cb23086ac0ff34a2a181e593dbf021b3ee8f4340f608b6111dff10de474114900fa1334516c46331422292ca560601b615d0ac0c9c1105cf2292b34978d23a9ddd2cd1799b537bfe165df4463a09a4cc752247559a73d1d01) (c 7 8 [4,2,2,2,4] 0x2d2e97c2af0c9c1993ae85fad11b1f7b22c21c52c2f488e22fcbbf0825e2714cd4e3176f46712c57cceeac0c48866f33bcb20c9a10d04d47f3bab04d134abfd0c5f2327086a665350ede63c4465598065e2f9396655fe1382228ff54c8e68a9916904df67f09c1717c9d9c7fcd233b01))) (b 139 (c 8 12 [4,4,8,2,4] 0x10cc203353c8461c83a1eca00ff54a29430b61e444b67eca14a199a08430d09946f2274d4f2220a26afe0fd550c26c22e8940cec3a88c9c00c759403430d2644c018e83f89c4a73b676f2047ed83685e494e6d2be21899250bc5d1439b0922221281806ea9a00c43beff170fc5cff888192bc912432f80c732a88b4958360db08bf791a819a4754486a1d06ccd841b0a3ae3c99b4888450bb36d2c0ff111941e07999c83a3506cceac0d0428575a41f9e47b322e8db0820a29e6645d708d88a790a23a4165691119432f1a18821748878252ebc8ca8a32b488819581da7003a1754c86e44018e8a825891042b9111695f81) (c 7 8 [4,2,2,2,4] 0x1d2f8b2ffd61928856593c823272cf99863b31c742b9151330793b5f28c7419910742961135e6222e860fcea1a05c742a328756d641859d34b656e61e504099df5891453caa83bcb03404942b0ae441a3caeffc260a918668a822e061d4741d0776de4128a886460ca2a0845030a671031d174b)))))))))) (b 104 (b 124 (b 85 (c 6 8 [4,2,2,2,4] 0x1499846921488ce4d42d05ada82270f666039c9a8d86603898350719a4b08269c93a322d1363) (b 105 (c 7 8 [4,2,2,2,4] 0x545c1ee19fc248f68c5cc3087462e461a0a90c09a0e128e7ab2248862d3d01c170d2e450e18b464c67e2382f8f17274d1309c3211092463d09c43248f68c1c2771cd68719710d0f44e09d7e5a3207ab251a1848529d19074735) (c 8 12 [4,4,8,2,4] 0x9a4f3f9f88e1885e8c470ba68d4541484d6c00949e86cb4351781ac49b44ea0c1d642c98ed89c64fc2c988961606d646f020dc54051bbf029a12f177b0f419372d01b4ebbaca0423ac92c6d0dbf0965e6d17046168c8a9b5064e418480af81ab0c64fc12cfe17274d09e8c12c0e32fa6a2a12c4b8103696be0de186e7d1fa34713e8ff6cd4641b3e8bbd8ee04e36663705064090c9ac79688843038c80c73695c419077b1689101cfc5a9a0aa182ab6b2098540d7b1687e2d073563))) (b 103 (b 130 (c 7 8 [4,2,2,2,4] 0x644010d01ad6e6016440b0d0532202d7efa8e0e32148044e83b68bc5c01e323350a0d3a812507068738705c9b6692cc8081a409441cc45923c2a03ccd14046efa0dc3412ec8382501450640e2186404542c746b86dd9a7a663c644ed090437354397a0e947fb1cc32f468431d81992511) (b 90 (c 8 12 [4,4,8,2,4] 0x5b0e76617a30446c02c5c6692b3ece8e04164135105415e37abe84a377731270dc04ce421e0928c858684a05573fe3205b1d7e4b820641925b3830704b320824b5a6d0b01c81437d014704659059191339071880e12e38884f591b84b83969140701efc07a31925094150941d9c1559e680bb873128a807232e4951412bb8722c928384a261c87c12a280e38c85ce80644efc62721ce3cdc11464e79a064e6663777010ce32220b9cc08ef51c8f1184f1c642c4ca796c9a452740bc71b4620b47192587) (c 7 8 [4,2,2,2,4] 0x5ebe1b57d1c23938058f8461cbc5f1e51c39af91dab9a022a11e9a0f134551c02e1af828dc7360c251bc38f209e0bde6a6d0b2039282e6ce8f836250244ae223c644b0e0c832c3259d112d10e324e82ccc172882e2d36809193a4ee680b471b62dbf00ceb68d4940c8524625d3c961c1b42c8c0b259d1f45))) (b 75 (b 143 (c 8 8 [4,2,2,2,4] 0x944f7f16d745d05d86040aaf9de5a1d0545cfe077a41dcd5d9d0f4ee1dc9dfc115d870945d190ba25312fa781a1719de5842517464a31504a7e6766b0ce877730b9742d27877102b823b8da9e155f19ad121e9414ba4ebb8e859168c9e443d5841cd33e0b68ad4195b4633bb938bb0a38ee051043a5930b98e233e09ea1a0bdc4110741250757403a0807ad3d4345d41174a7a403d05c4290767177b) (b 123 (c 7 8 [4,2,2,2,4] 0x3a2d8941503b324aca5e07b322a257b0321d0bb38464b3a04e9e81833d87b6d17cebf94603d274f310f427252d8311e3d1512bdb882e1cd985a4f252741d25790ee3a6505fb2290742c9d7719166c1274f5b0c346169860c27d98e848c927053c9190f5cf340cafbd902638594a0a771d1547) (c 8 8 [4,2,2,2,4] 0x520e810742e5e16a0c1716c3b8835865ce1c2f468076d5fb301e3217250e61e12154713a7b7f0fec25f711fc8e510550c1d73230d0520e56e0cbccd519a45197dae2799adc1b8831710f82d690b42907cd409385217c44332d832f14a81076d0ec382da30c45a5e7f0741d8d5d0946688c1d18a8928c85d6d39079d06607007331d5b02435c9694750eb405d980e12a0af80725616d20c0e03b4433771d2d4779))) (b 85 (b 143 (c 6 8 [4,2,2,2,4] 0x105ea1f2504eb73305253cb304ef56d61efc43cd1ce21ea1ab4161027873d8713577330f63bb89ab58ab103b337e63921c1d21f0c7f3a1f334111) (c 8 12 [4,4,8,2,4] 0xb40d05b7e23d59a8c9cc24a3444736110e5a736302c25248f584255c86a92221687aab4e9a89d6d79630220e08c69ce4a08238b49c8c318e41c104658cb44c2d04ea0b1968611311838c8c21061d721061e6d8dcc8d022820e726ad631988090a56c8e2f482ca0a4456c3bdcd9bd97e089c8c611ab2dc7e74270e7aeee07cf4116bada0c39a86a21e64a47143a78826147186da389a8876d633090e310bd0e1cc6a08e82e871f9d7933)) (b 105 (b 68 (c 7 8 [4,2,2,2,4] 0xf61ec463d7c9d0cda39d3f2d0529289c357c7b9f968bf36e8e0cf62ee20945f9297b287e34978890d088e8712d09417c711a39d06e36f7861f81e1b0644c16899fe189d52bc94a362c9f82855e48986c14f268c94f611832261b6b0747) (b 96 (c 8 8 [4,2,2,2,4] 0x2e06d644e2236868970d9b4370c2ce06842399023c1112650e1cf6830c71d2ccbe7417889b61c2cce98237e7960cc9409c385e50ac7fc4be33a320d4b2522ce07f9e81796af6643d151bbf029b3266060c1506bd82a23064d62636afde61e3c1c1502fecdb4641c4c6d79083489b4641c1edf82ac83a4e8e295b59a3506869131244a0d352c815591a86a67668de5f98c31a43494173d186a2732758647071907ab27b0fdb46efc1496b0c2e0d3771) (c 8 12 [4,4,8,2,4] 0x813591025a3430d8682e48c09389d3509c4eacb18d6441288968383d099487b1b0dc300e6a0277a0e4e8e3891c7b38d08377123938169fa39a8c7912451d86138b8b2797133b70874e899642ac66746c0c8a62a6a0d8ff34b41c0a84c367e0d93a323c8d4941d1c170b4910b9489922b200e368e4e388e27e1281cbf719105a7e0d83a39ab582fd95c494735cff8e7af0e1c496749d5900e4af22387407bd066655613a0e4ae2171b3377))) (b 90 (b 94 (c 7 8 [4,2,2,2,4] 0x17344eb210e0bb37911a5ab26604e46fac301b8e43ffc642c2191be86823bf1b82af8a53e8684614ada2df1251e4c11b3713a73a35905410dc169b85a4a261b8218af18a25a4af25184a7251968059cfeb8532320136706818f5931) (c 8 8 [4,2,2,2,4] 0x509a84c16df8446c51bd8255ea068e756459a1c250dce9a843de85e75e40dbda7564cc63a060c4f0dbd902054d44e460e6649960e4899e4111b870fab20dd19c1bd0a8226312cc90e4ce38572f141186d4091f89a8322617bcdf8230b04df4e6757cbd0f24a34939c81ca3e05e4443994702f65eacc2f3ab2620359a2f0360674137b014162f40805c704c13c79959929ce1c2fc14fa6e08b48c70b06c441288969148108c24e6fb3a09bd80a81129cd77fe0986f2411d7064f21b338741c3)) (b 95 (c 8 12 [4,4,8,2,4] 0xd47b179b8282f590723c3505fd4ddc417848710502f51133c98928f27d3f86a5171370bc3eaf99a62e2b23e149dc09904c452e2c6083f629350412535c305c1286447d20e28fa4fe064daa341c3c79d00d99dfb2c6e6af6105b40b895044e99bc8ee3592acd18330d2d6ca1263079e1cf9457c3741275dc94d5c4274950429acc24650d3873a4af23b80e4ab25e220c40db5acc6b34b297f0e0e5e1071ea331471a4311f044822c94a4a6346046be3305dae1c1165377127) (b 130 (c 8 8 [4,2,2,2,4] 0x167118817861dd641c1ddb20eb2378106e1c9a836a5470d06539131a8bf0c183662672098f5641efc1c564c435c308e3f1911d0e71a50d02652acb88d41c940c9b8d401466fc068ac7acb98590707d59076d05267592f171f40665f8607191b17cfe1759066e2071866637db0e27e274cf6c951a6a2221829437105ebe0e3591e771f57c1c51b9fdca39b052d79ae2b20fd7c6b1f433115f713563) (c 8 12 [4,4,8,2,4] 0x1c40fb58148cb8af9a8370ddac6b87712723818c3755ac7913a6cb9d193564c47903d59731e757357cbc062b28e4e1a98647d906c3e59a5251c46a4eacb182facb98b21aec8b34a4a389658c5418b180d6d21c8711355f0da1a859126dbf1cf3a489b60d657c2facb18386d9d0c61c5f8bd94375fce84b0ebe1a90e36238620cc46d1b4b643132fc6c188160d657d1c64fc41011df4bd05db4a4e41efcc3334d2096b4d41c2c9d3f82319839fc7c0912e1a8af80ce745d860333adabef20678f3a05212096fe7425875f7135110320e2741c5f7179102be9d09d115f71356345))))))))) (b 96 (b 130 (b 92 (b 124 (c 7 8 [4,2,2,2,3] 0x29ad01c35030bd2c2ce433cba18ce0319c3503e319c14859584c1ceab60fe6e4e039a8529c9f80c34332443403138d58620f3d1e0f66168734b2e527a166943b7d008fa368ec05fc0f39c35cb55711b) (c 8 12 [4,4,8,2,4] 0xaa8d88214978364ed60a9541c4d4b3296b3363034550b3f83540aab884e623f836e200e86cc18b89fc0bc301aaa75b42cc0acc2ce98b5ac0d9d0704ee2312041ac08a88b3a20686cc1c1cb890f6603ce84343e590f1eaada527a04a0ed59d007a13db31fc620d8382b0d83836ffc20fe561b077d04c36e2d7061480ce62d34c321fdb4fc330ce18d86a0086ce85e17917f85e872841e0454098392c1b0983613977133d1e0dfd8c21dbecb8685e19c39c5fdacdc4102d2c2083a0644410968b0211505c5b42282d2c07058688a5205866d3ed553b0dafe4fe181dc1071d83a05bf9171cd571270f)) (b 140 (c 8 12 [4,4,8,2,4] 0x23d0c3a8a4d4642b32d6459069fc597114b1902128d8cab20e2ca39e8039cf88ea0d0ed0252c673192653d00495640386839071d3f8d8320290be7198f12a587882258ce7fbfffa909df44b0963a0dbf93ba852039f836c22586c3be9b9808aa2de84947a0cb824a7225ddca10767a50ee072731be81b871cc520f021a06d77fe4706c5dffe59ab8bb8bc3272cd41c64dced0edd43b0d16c471f86938864bb3b186a00e526a4b0b0766ae2678ce3d3925ca107370d19af) (b 152 (c 7 8 [4,2,2,2,4] 0x1c83c6a1c83c7a069b80d47bf410e1039c9e8b9390fb30cc758f0ff060eff999887fbf1fc6c7f4b169baa91e238260e7206cc48e6647acc8a1e328361a09b89b8c81eac9667133010f41e478f08f0d3faa836e26ee612f0e7f5505a26e209af413b31d4feab223881a06fa8a45aaa7e0681c1c9e8266e81713563) (c 8 12 [4,4,8,2,4] 0x15e360d8328a1b9147534dfcf55433154f6cc272a856b6009fc6ebcaf2cc8a96579fc6f56443d1b841712502507830da72165b5862c838c894f6cc5fdb97e8f71018663d310da36be9c467899dc345fb6bf8d9baa8aa0d8c836b7789541b19910357e0346c368ddfaa94ac3273fafa10e609e1d98eabf158eb1eaa04b43660e1c4ccb612e75cb55038aae27ac61c436a0434e236aa6e0e58c39190343347aa8a1329c8c9e832711baf35)))) (b 125 (b 94 (c 8 8 [4,2,2,2,4] 0x2584a0684b5805a044e41099e58ce47902787014b1904e56048644a96024a41dc156bc998787d0712c03bc882966602094ac66160ac9e6639035b1e42a308c8914b060878cc0406f385f187600704761e33ad79250232903e1772d21d055323ce49d84a1812270461235a64952c11f7f32321066406c600a3c244cbd20958319cafdc40283a942503b30030e18f0473fcc1b341796d) (b 82 (c 8 12 [4,4,8,2,4] 0x2f2b5521c2a0cce84795cb8668f1f553d21c2a0cce8a2030266a271487f11169b6daa32e0442c74eaaa92125e4038692c650228816960d250020b4b02c340701c2ca45c0701cac4b038087c9c3c150ce96433582ef2150113c23cb0d7b63d1f1423233019d25c861680286460080b099fe5d463c3fa880bc7148080882f1cfe1fff3e661981aa8486b0d6721e260c8ea059fb5839774f791b46d81178a51701aadc7990a8583ea25608a940b02c6bfc976d07a8822062e47a13772d5563) (b 136 (c 7 8 [4,2,2,2,4] 0x1f2d23093180daf107bf1b47c8c24c72e0acbc25328bdc44ba8bf87a0e9203f6dbf0087d86a2078952c49046da508961fe37e118bc6a3e128111d369180838c81f7918c168a71c7cd49136bf8013fb680e9b405dc243e9611afc3e07c64353692a5829b07c6fc6d010fbc8c12501f022f172b0733) (c 8 12 [4,4,8,2,4] 0x636b2b012da025b46927231a44c3d039993f6330c24631a42454d5c41b52c94368b9c80283bc8162312a58c82b1a8382d23158f8191315b69e81979490db821697e2f6da506a691315c092efe368da26409ab8b1c38129e8cc7cc640a443a8f8445a5e5607207860b5c58c750fb8607023a6190202e3c242d6305a119f044a47dc4d42f408030908c1f029601b4a7e024c233ed2904bf30cfb6fc0dc420a4843b0a49692c23144299927a48f65c3903c36d55)))) (b 95 (b 76 (c 8 12 [4,4,8,2,4] 0x4795ec23c9dc311301274af418dac83a35194ee1189a3db43511e3ef20fb5edaa80ac7a186c6914898f49c6103c993d591a4ee02e60883eac9dd798ada2e06d640f4540365590cab211c5cb08c03131e8f8293d0980821bb8883e9f3487631290107652b31e12012c5354306d2c8d7e4a435773d0199d01bb86dc5009489b18aa09118aa3205c36271a90eda527a0e9b45204bc81255350506c099701469195adf4c101e76b401291913370da0fa88a3f20f836c30725c326f5a2227c53fe2bfe1dff27c69f7ad310ddee7900e951251050233e089f8d21a7346d59258d72fcc2c8d41c0e88988799d63c5053fe0e63017725) (b 82 (c 7 8 [4,2,2,2,4] 0xa4263d540913c37193daf18c6e1b92829173d1500a3e019f40a6e07c6459048781ba784aa83d1f15a70150907c66741f1b81ef4b6a7c2557148c990b82f3a0dd1e2ef21283c123d15027122c9e5dd8c7422414fa6a0286efa4e2958c1563d8c1347b0e28ac4889814dca434c7826afc523cac051f5149) (c 8 12 [4,4,8,2,4] 0x599a87409948a7fc9fa50ee68b22c82659beffa50acb2e6159483f1b7ee942726565ccb3298707c137959c19780c89d98253cd68d43cde85734743eaf47407cfcd43b8e098265202a0ab4bc25cd239d0b27a0d8c626921e84c3d35b3af03f4e1d03a0e1f0de1f1c1d07ce61b44496773409a0c2425372f57a581fe76383e53b68987e270f94eda5f94e1d370fe3c3820839a8742a9e84c070f9b497367401cf584ad3081f7ca88135a220ac7efc94130e86d05230a426ca6e5e15449272b07a1b2aff5cb691e3735afc3))) (b 105 (b 79 (c 8 12 [4,4,8,2,4] 0x208ec1acc859831aa0ce89243af166cc8309674219587b4846014a5649713011b9cc948436308f2e4b8256d62484e4621898af4ec48afa16d3502f09af2b2cc0d5994ac9e81a1f7c4522210c43fdf11484309274491d4dcec644a1b42024d613d7e28048c3d3995e47432b08c7ab22a06664e20dc670404664ece21e04a1e11d51657e01199d0f4c90f2c8cec54e87d3ba1f311c293bbd088a8d89f2c812b392705b51c59088e29f02b6c3882631282259199d064b2890e3b6411103366716d8379) (b 143 (c 7 8 [4,2,2,2,4] 0xaa06d680d3b05dc43d3e005867f9d2a8aa3fd680d7f0f370ea1d82de845260405c3cec06e7ed70687711c4663aa48cd3054239fefe1bb8a7aab681c79c261f860666467c127c861eac8a8283d231b4273f7f0147) (b 151 (c 7 8 [4,2,2,2,3] 0x7a7e06a1da439948fcd2e204863290165212aa01ac72e06b6da431fa9f8090b25d8ca5ac1484d7863692bcfc048584bd6c7817a53d6329153b18c5207b8a7e11ace44040aac82a3f2b0547) (c 8 12 [4,4,8,2,4] 0x3d49095661d63d546d49029553b09029558f2c9244ac6068250d71094a1153b370c3796d2ca3814c78b847149d83424491e88c56be5e941598c4c0498e5c942b1d42b295523c56b2508af84f42acb857a791e3c2450ddffb27fc832b1b6fde525442c8880401472bc461eaa965fc56bce1846492911e921acac1c5b51de4942c8083faf2b3d510da6e239acd23d2b022e26a59f3330ac9d2309d860149c6a08ca3fd640b293b5503da40ad9c47ea4f11eaa352c8165652d60b844521959cac6a591573)))) (b 90 (b 140 (b 94 (c 6 8 [4,2,2,2,3] 0x962784b7111b39039220847e2631280e3382650f072564b5b3644b7708c960d0b23cee0485be81a00431992531e08fa775a004475a0a861dc1c41082eb02770102577010559) (c 8 8 [4,2,4,2,4] 0x17e18551b824d4399b93b88399b9d49c430d3b047962a8724b320f076aa9d094b0b25e00de452a089c6c7301acb898805966b40b27086161a761a806b2e2c60bc639987073fd0e3643c460d97d2cff0f271298c2f82761183bf1af45cc61b86fb20125990774259099d0730449551661c01096221a8389603b33a0adb216630831202158924622d2036f4073fc487d270681a17bea588896258eff8974e3f92c0f835a6e2c87a04554ad7fb22c808160782b11079bb3be8190e0023673277f0c155374b7581)) (b 155 (c 8 12 [4,4,8,2,4] 0x2616689dd021c8dc2c4452a08a51b00677dc593f312fc3cd29b82801248dc34222841e0dc255434011bbc8581a7507ef216c6761a4441e4930e2f116d0138e9d1cda473370bc321c4eb485843111a451fea7011553ada13a4a0216129609c2e761f82e370611c386ad921cfcd36650871199bc18d30ef260b34097c6fc23391b86881913697e0b174b10234b8ccafc7237350d332c12845c63306fc7237bd792440a07e53fedba148808e566741c416f8e4961f9a436a5965c429cc8240087b4a0ce84b0901e82d36602b04c1b3182fa3ecb81ed22feb4a20ae2167062fc94030eda1886e0a21e9406b40559417947) (b 165 (c 7 8 [4,2,2,2,3] 0x1cc3b172b0988e960762e5621e9434f4710ecac5e9d8692da4470904b0647348e60d1a964f4712384d981703886c61e03b0407179c694071a58cee1c071429737170ece21238b1c18d204896cc12c05f52e69710c70604a8782870c4c75a59a5414779096491b858c4c614ffa0586711d4c61d76c2cec24318c4da7e753d55) (c 8 12 [4,4,8,2,4] 0x86ab96371c8b307d91542ccc9fa4425a101035637d18ca7253980ad81e04e74fe09a3b19cda435208a20761c084607619796641470bc8e24b8d2846430effa9c23497d11c711c56438938e2b3e251fea701090b64a03888ea21e07fdf8f22586c3d824e866aae1a1370fe25708c781ff7e3c9c83c8f6e44b1b0f37a52cdd60c5e5542388f81ff7e5ca5cdc241bbcb1be8710d813660ec25549c63509a44309130dab669274aa129611ecc31712742418b8928cf0b18aa869436379014f)))) (b 140 (b 75 (c 8 12 [4,4,8,2,4] 0x7925978236b4708e4a238c82586a395406a392df886471b88f11acd78e21e4e4c83c8ee607bc49d1e41a234725034474b73d5cd066be912464f5e0a60eca08c1ebcbc40a194c436b0239925c1472b09d029d07c4ee225982650f00bc63ccf84a7204a5a1a3b48435504a3212a1a58961eacbedc4cd10c365927152170f04a5bf86d89ddc3713825f51c21fcdd43a8e7fa8566043b8250d8c732bc25579572c1286161a0362e19370864e8e275fc241eac8361a0146c9ebc2518a96291e6b45c7d4480fc1ad2707233b) (b 70 (c 8 8 [4,2,2,2,4] 0x3c95e961651c03ac9e8b7a1073993cec9f4a719113702292377891e21d2929cf573406c2452c7b1948377f0dd75fe92448448c9c1563d426e96578a1af230ea12feb27615a0efe21897297302f5e961607a075e6507b2e733844b03430b0dc43e14cbf825c7aa91c4499d2c4f5e47b2038a44b892be84578b9e50c4cbf995669400d2e1b230905997a7059121123af00e8908cb9b8b229637d2b) (c 8 12 [4,4,8,2,4] 0xf864d47f03e6852b0cac9c6b5e06e63cb0c6333202c7705d28cd79ab88691ccacb6056164a6343e306ef45315aca38730a764dc0657ac8430394b182b6316caf4335064342cec71204cd34b88ce551c463d2290520e575e4e438240693d795f860163fe39d0ade327af0c6370d16c2c894906f5a892381070b2120a49c2919af11f5e07348af112737064166763713501b7e270d7b7aa1fdce650f024c686d2578dc4309102725b0810b3943632b4703496138381e490250c8c125a63caf0391888120600f1f5e4784ac81a08c381b19af032160d07373b7d))) (b 80 (b 155 (c 8 8 [4,2,4,2,4] 0x112590f31241ac978af0d6d07cda07d6cb33a072b6599daf3506dcd9d0d4e36d8703edbd5369783d35afc30112cc19785909b6cf32e57a749dd506e0e84590aa83132cd29e90e9d32b4b68971eb182ad29eb6843d29ed79ab88690d37e4e808d9e4b6016f2c620f14950f8c0dea81ed37a0589c6b08766d2261b3cb681e6d264f306b28e0a47503dafd4dc0e6ee1bc6750380807351cd324e83c5d5e39aa86859b203898864e9a92ef2550b3ab188e0285ebc0e63593b) (c 6 8 [4,2,2,2,4] 0x358981d809fc3c6ef2730a276219b51c5b1a50c4d8c36e18bc2cf6f8cda8eaf2712eda3b0cd063b07742da36aa154ec08cc8c63d6d7135)) (c 7 8 [4,2,2,2,4] 0x1fcc12347579667913a4425d9897220061766f3b70635906271051de43592c8e46b391cd0ff9a1ccc43e03c3e624ee2d2019cd5789d987913918f3668e079553aaf4b01c348fe69d22ae6bc8db1f4b2bc9dfdb404c07418f494abb6730070f69155e49c551ce3d42579550c248c18f3496da3041c1ed231bc85b27087de0b4b097f3b)))))))) (b 98 (b 124 (b 105 (c 8 12 [4,4,8,2,4] 0x48189d6b0f40d1c0a80c8c9d493b03365599e89d2aff56a4ae876019e827a50678d218a9d8593da99b037277f2e837157aaa4ec7b147f94b58158d01ce8b8a51d8a80c99ca3fc55941bc38322a25d544dac118a8f675c403e59fc59db82d712aff2912e2d1305a518f493b031e5968988f2d49b910c1689a6a1d3ad61b8078f11a480b291da18a8760689ca4895183876062ca88fe2723c647f552d3d3f274432f45d6549090dca147a48a3670b80d0c546d1e666ba46a8c5c2adee5c7be128c7e861a24a84867b033d81) (b 95 (c 7 8 [4,2,2,2,4] 0x174fc47a4accc5478ddc41c4142b5d33124b71e7e22328fc0c62a7464d609892628cae9f81310fc714138f1bb8b18194d1e819a55c9fa742e9f8362209b18aa19376b1fc1eaca380c3d9d651f) (b 85 (c 7 12 [4,4,8,2,4] 0xcc0e325ec6c01ce45b0c99858c96b3267406dff24541c83382f1a51d6048d5fceb2ac8f805714c5811667464720e4e8b7d266c616e28ff99291fa749df3092529d8d08c2a118c8380e62bd8462a36222048c3d134cdec2d999661f2085b1ed282c1fa781396503) (c 8 12 [4,4,8,2,4] 0x21cd9641c8e0d632b57a89014eab23e30dac7161e2823070e46c973a2203f733a1dc9e040c10c2c07591f0ec0c670ec072194c7b191e2216c05d2ac80b59071f14a52890261686294a4164148ae56c268543bf50b596330c4464fc471ac6c7f3f0598cc72d62efa3fb0cfc446b05cfa134161bbad29dc0814b58c814b5bb8b6174a4f8b967157d710174a05b8862fa859d8160e4f94a0c859c966271714b6e1a527ec602cfc1d9f81702fa548767e2186c720d9bafc553d81a5037b)))) (b 84 (b 82 (c 7 8 [4,2,2,2,4] 0x6dbca74330939a0b9d4f15449191c438c39b6ab1e025fce29f9a27a69be04cc79a9f3a5a13c16de93c8f248cf6d550ef20324a2a99ef84484e096c5c8cf34b53e7514038598c220315592e7044b30e0dbfae8f2ef044795dcd26968460300cb2124905b0e07377d15) (c 8 12 [4,4,8,2,4] 0xfc2d22bc9542cc1c7f4f5d1fd16740aa05743faece8432d9f974152d476b051ff0e11582c919c1cc97f2183ebe6fffc7243feca2a8e0b42d6b6504425154cca3fd1674ac22845cd2d9d033b355054ab021e9243dd73590e6614ecab30216c0cb205cb60e59c39991a070be39d5d0d6159ad94541684a094565194cc09ad8b5aecc05ae80b5d22ad96654ae9f4b6751d0423e055402f1c66333a04381554e99a283c82a38f30e0ddc554230c8118484a660bde0cc941184887253305cd9d2d4b)) (b 92 (b 105 (c 7 8 [4,2,2,2,3] 0x10e098173a1243a48f605ce8373f817f06340cea0b881ebf94a16296b18e1de3db4b20aa1c69f81eae7fe3452d61e5b68c1e9985ae886068e04d36c61d6f6043181a6f7a7e04a1c0b3f0a5972185c08a829090524e2185a384a770f61c3f01656528613630361a0b376b07b330b9d3b) (c 8 12 [4,4,8,2,4] 0xf30e0ddc4751bc0aa80f42ced8ca101d25742a80e5d9d3305fcec0aea08079d4b1d19074811da489d1d2744406125e803beb58f276226e0cefae2224b21676c617a160ad6c77437d6319c865d0347150079d3880f02164e8339d09111c4764083f793b07a573a0ec6218c620c0c383311092823d6d9d066b63ca1a381a285d1d0183a208ac0c1c10eac563303470fed6159f876077d1340c2b1022a963a6e274cc472b07eaa9d3b14a1606826168e3eb881c08957f86e4ebd296b637b)) (b 128 (c 7 8 [4,2,2,2,4] 0xaa6e1ae7440addac56bac60b584b335865218a95b1a3956151b8875d1122aea10e5c92229985b19d8378103a7f772485a6f3a15609450302a1bbf968c50945113b0293b968182a275dcccd6c28ea6116748e274257451ce968ba0229da3632d0c6ba28c6ec65bd2d606e12222e98a372d633b055371d4b71) (b 132 (c 7 8 [4,2,2,2,4] 0x319cc529b18e741695444c2278a4b9471745b3ac6d6012ba221d0a48f363558e7423cda775c612748ec6d6824b03a6b0724824114cc96061ec5a269b41dad851d4c2ad8d1c2388e82c6d60509167475ddb441490457d2da0b1863bda745b416347333f) (c 8 12 [4,4,8,2,4] 0xb584064905a770b5fd542d8700e063f88bd9b873218325a59614711c7b0ce0e6521a39581a370b30396d61480616148b217ce5e85b36598714a168605839db18c205875b48e0b4ac07030b5842292074b47f11370b30e131243d2b3590e66ba0f67a566b0714492154ac51ab451ec7b390276e03892338b561676c609664da05848dc21db4cd045f8382c6e961741dae3b096463301fc419ae996ac24a91680e326e221b86e03a3a080b373b6105d5b14517050e1e915dc610882cec773ec7aca55095642d136b63719d)))))) (b 94 (b 124 (b 105 (c 7 8 [4,2,2,2,3] 0x8612218a82e6b0b486120b7142d0c85b2fce5c833cea22e4fe7f9a0325b1e3ae34062db908e5c9d344c194767a124b88c0b9da18a85d5309c5c7f0b3bf8d0ed66a3727e9ab204843150069b973d170162e339fc17b94d0f44643153f2b) (c 8 12 [4,4,8,2,4] 0xb974172d016beffa5149fc0296dc9fa685a1205c51fe1e1743ccb52014b46520aea99724f08d94fc541d848bd35734bd2ca68c9f8861e8564b0b3912c1b3e879b8276ae68ec048589cac040169b4a7e298ec652b0159150294d0f04c2c2b0d808650919454654d595d23c067d69a4e170c9b85614414655d4d592d1f023154105aeb1dc0a1df5a08a93809a99684859268b22d2b150ce1e4ca9bd8b81504a99b43317072ca013da0ae818218c9f9741701c867ef6135dc62a68174d491378a863593464a4b42d0483f2d4d006720fc2d0c54ac194b48f0c8b4fd34190aad80b3f435963)) (c 8 12 [4,4,8,2,4] 0x1f4b49c5fff8e4646c5d1cc2c0b510688f512d34cce4919a2958e6230d8c6860ae3c6343bd0464e5a3581e2d1b1cc0060bfde73fdc99c3c5a07a1958f8a83a3f036e341185c43e1e0f96ce803410863e021ad048302dc47e024e004651a8f18441008ca1862012d1303c195301a5d9812b88e833e7418190767610fc4b1d4317412b881992c661d04743361004c603c319925318ea1d687120b04860092c647110f4a05a8a08cc971e3a4384c2ec79286d85b427008c61280d984ac71244b660c9749d25155300200b08c98a0125710bafa41db8fa513b0473a83011f2d79)) (c 0 8 [] 0x0)))))) (b 122 (b 96 (b 141 (b 88 (c 8 12 [4,4,8,2,4] 0x2b9fc4771014c610c24920f0d43e66220ccf6ee0606bc6a7412747d66a2039fc150d43f9a2754e6c4401e454f360b7a8a02a822218a9849811d8a651a7052fca250fe98732236d8b18c199a8383945107bc03a2cd8186d897f0366e4903888a261b6866670666c1c14740eb18e20604d8c1c0fb18534959a8988067e94e1f03cd903877e07ccc6207ccd1292a20a5a1e504799908ecc27918f2822650ecefbfc23671cc27b98785b3a27a742784874821e0b3627862f27206cdc1201c646335a7cc8980f33b6a1c574703d0e4e3888cf20f4f1f0640668b8847bf1cc86c610c241f47819901cfe05231501) (b 100 (c 8 12 [4,4,8,2,4] 0x6088f364f187ae5084664c36d02de73feb8e616f3891e97f991dc4cb0bfb6a8958632b4c40416368497db6fb852b69880ef504312483db3b9c24937a2642c9276a2260b68cdaa71b411b753e48cb631ba788205368c68421d68161180826a2da8ef20d837120d8361dc948888026f44c126f44d465c06738f07a2aab41bd9566b1e6647a490c3d21dd8d9c130b0907763059dc1a188e218870600e9c242c0de1a64d1833110cf41fd465c064349a10d) (b 76 (c 8 12 [4,4,8,2,4] 0x2a611689d2b9f83fb37b0e51437107e22cedf041d844501c544e83b0918684703c0454c219c3dec23b082a610f27a089e418a8110f7b271b077fdee1458435860644616308fe143e221f8099d1d070a20a2888812ee5a6a092a23214464038f1d1446e1b6fcee0ec250906860207402121559bd80a18bb9689816e5ce851610090c14414623a61ad11e3a28b0b6a38321f8663b1e009dc49512d0191dc303e66c21e0c41e0ea1cca7c389e15a5147ab330bf47138a8b919dfe195633610f7b79) (b 94 (c 8 12 [4,4,8,2,4] 0x3514c20632e3c99a886c53071d0612b413049c3f22805b30a8e86846152298434404ce0ba514c1c76b50c0103e0b5a0fefc430156841248380e84344e8c81a2a3628b0c2fcfc4101c11500420b383b08820a80802c35af21e2cce4b36185185131c8fc64391f8d13b9c8eab9868a2b40a20839183b32c2da0c861c118544ac01c78993a1c8a2161cc78e95c9d152286de80617a0e1600f0506dcb3510821e068a8d819418a8971dff78d5898c60caac3cab33797b) (b 82 (c 8 12 [4,4,8,2,4] 0x1107719132d0d41b3a1ec4e361e3d8a25af2098d46d07bc835370326e4913034273a0f013876379c1bd0d404d8d3c8a08b084371868e802a78989e6a5b8e13ac21a790b4c2263c9adecc83a1f9a8c222a7874f64e18d0ca13c98661270f0d4350fedc35ec35110f6f2005ec8a1a068fcd42f1c130166313511ec04bd898a1073b9c90263610d00d7b0908a06331850d8cd6f6ac3ca183d825700f0527224d58447958226a8a01e4e24a8828a2225a3e02cdc07d6bc8a72301d143f0b35196321ac11193708c3c7b8211c1938033d1823981371dd8c2183d84a363070e6ee078387245430b0d15) (b 91 (c 7 8 [4,2,2,2,4] 0x9b2c130572e9c1d00966889a835140761a10794e5a09cdac208a822203f35b4fc4283c059a8ac471c0f03f048f0cf041106d3d5c08e83a3c89d338e098f96c386a04807f727150d4194289d9879b8ff0664f823c93f341381417b) (c 8 12 [4,4,8,2,3] 0x8506b0815271a9681a0683e442d3506b563a0b41e16bcea85a1d33270b48a850fcc24296bc861790fcd01faa06de80ce0d58ec0c3811d1a04d41d076dc0a8ec883a0e9a88831d1a04d4b4db823086c3c2d18434456d1845a3f3538d66099c6b735c71da19d083b7b30546cb31022b7a851305420c3686cc18cff8c1d81ab3521485330649e871387bcbd827231661a2cc376c2ac21cc7c088f864fc8a07de58406de91409d58ec0c388a229842288e38c2368ec0a088a0db086ce8ef4106c9c1a3cc38c2830661e36132ad0a0f79b77b7f))))))) (b 99 (b 138 (b 100 (c 7 8 [4,2,2,2,3] 0x77058667347026da709d8484901d67c1bffff9124453cc11f484456d088265a4600c1f33213d1f49e910172222798ee217d6d390f406ab51c0d91d50fe3e611c9981d89035dc0d0b3b43) (b 82 (c 7 8 [4,2,2,2,4] 0x391fc3a3f4f2bcb43787a644e919fc7c4362a742311ab0e4058365d0ebd840f0238f320b41c5101088f8721f918012128a7d78da11ab450110716b39cc1eb055f8a45b9324e4233c83aea0d4315) (c 8 12 [4,4,8,2,4] 0x13c8a3e2290c4511c71aac245811328a391e85a6d870da8a07b0c8ce83150c73c6811504584672d09c5a1145af08a3e07d843d4581066c236a2ce81e0891d7bf8ce3914ecfa23f922d1150104d99d446a66d199598547453b38ee8f339981d67d12d004fa00875db4109c021dc35044ea880e6a668fbe887fea8289e8e5dc2207c1c064ea8be998d65effb78227201df48f451484132cce4398f0b9397d2bc721f8f87826da8a039820ed699813905d4077de356a1956f72accdb584329c9cc11a28e439d1211d4677d0cfa2d539431547))) (b 144 (c 8 8 [4,2,2,2,4] 0x1ebfa78087d0d7b124b43d6984fdf151c8e861911847345873f8151d1cd151c45308bde7153b1561f875795efe3091422a08544339d6ea83e668e548548a1d0c1c70fabc2289a706b082a452d3b2719c0219df43e81ba8e8b40714fb6011121c33c14ebea290919060ecb47cc2771855e7b1ec5a1d2103a06398873e39d519a389e0748db277a903a72a21f3b8f09c1d2108c43d110423ad10eaa38391d3b7579) (c 7 12 [4,4,8,2,4] 0x133c8f2fe2acd426770e02d232702c0b0cd39a9d8a833bd82a9d3b3501de44c83ed686267219c54061ec5a52071248421b9350730ef23e4fe7a0b61c0719cb456b4108eba9185e8cbd87ba503052325a266e0550c4727045af233507316f216916ad36992157b16fb81d1393c1e144c09a46742d4935454b91b62c3a2284c04457d3921b3))) (b 127 (b 129 (c 7 8 [4,2,2,2,4] 0xca1486a1b7a25b6c795a1a82968712d076ac15c09c4540d88c3497162221c57ab0a61d5c9e8aa587a27a6c146dec090d4712d186fe0d8b00d9b053647c05ac388354c1945804443a2a421e8ac1f8b47c0d0ec9c148c68c1a586cb38083a760c8f4ea670f88753cd94e1d6705bd210f) (c 7 8 [4,2,2,2,4] 0x7c3d140f8588a12c748b5605c588a3e66024580e8a1147c1f3303808451f0b2301356168668a3e62ff95c512795c04232d990845447a482a0ac88ecab11f86cada1316221186c331f06c244587f0e220864f418b09114da43472b0190b03d590e3e014cf3e02838d89987123325382ca447419d2b066220cc9dec1f265c61c56ef8fe239f47790f61)) (b 134 (b 105 (c 7 8 [4,2,2,2,4] 0x786e4f0b4aba1279d9a80e151e86433ced0c7a9e2600eae3d0887aa32e03d1c32a8c5abccc0362c448b1d432b14b5e9d14604289589d1c0232e332b518b04327af32443af2b21c3cec5e9d2da8e1583ced3a03427895ea184e2225cadb6bc1c8c438a6aca165054ca561962d3c1970c85294700da7ab0fce8f69d3b0f1b) (b 129 (c 8 8 [4,2,2,2,4] 0x71e339943c088691f86672100e211f2781e1101b366721150103c151d82a4392558561cc3638c3a1473882a2e7470c859474c3108e2150a6acd4334b07b2e191310619151b7b032423883e435a4c8463e7994e2588bcdf4322ace138c9338c9a8b31c48e843291e290828461b1be2a32265a0b4a63688958c3110da08361a3ba583e329ac3fde0ab380decd3e1908837d14bdc993b25dad5665138b) (b 138 (c 8 12 [4,4,8,2,4] 0xb595ac3e77807876601c07bd0f7440c33a18ce36222a044230715114218187f05a1888ae49d81d0cd142c8f02b92368277aca3a07a2818268f07d14ae1a2ca468f150147046060ed0c441b0760a1f4304401f550c8c54118287d5c0433478108299a9844089a840be81cb84372468a22a3c6d1d8188a47a48896d78a16d7684c55e28af6d451f10c1d077b43e660f86daf3d12ca22dd1230114d7a11c88ec3a06508671e1947626258287d0c2c8101b021f2a456443f8f8fa1676278caaf0359f843e478365733c36d118b) (c 7 8 [4,2,4,2,3] 0xef1e3d030f40107a078643422b8ae06578afdac34199a5822af0afa2329983a22426a04e03060ca0651c514496350cbc2f11a90df816b2b24846490f08550603de0f8f455a0c3ea31601af0043a0551d144b8b0b23)))) (b 155 (b 129 (c 7 8 [4,2,2,2,4] 0x249e21e0e2fc1c152380e716501ebc9c8c0f0384e5a16c780e270ab3bc87ba502b5e5a13cce5aa13d839a87b19c741c670540e9d8799c14b4847b5fa04813b0a6144481f6ca181bd1b07d028509cec65f78a1cbb70428047f73ff5f42a655b04746c33c9d02f660b6c65bda8606f462c4884f63caae84a181084f64e760e38a9c153b4281df9be86f6ca1812d13) (c 8 12 [4,4,8,2,4] 0x54a13c998088e1087b179a4591cfc0f10842a18b1fd7810a59e88a1313c0f64a851f6d0257938380803a4c49b4072587859180da504c4586b0e85441303ebd2c19343a2a242109e44603d5e7df897e5129653ef2507420e72124d4490975e0739a107c0e2145bc8924b168579aa283918891e0bd130779a1020f6cec2d1cd78389a785a239433a3c81d39a1bf10a27020f6609c8c02838d8fe0757a1c1b19cbf6d0747790f61)) (b 183 (c 8 8 [4,2,2,2,3] 0x3b564923c5a15093aa249d8cd143c331424615011680ec3c2ce422034ec65332345af10c4900998920cc1c041d228542c8c23884137b7d01c3283859451419aa47413510139b304bd952d781e4f07366ca3a07b54834383697af4f15fdaca5a2861c3603a96cc1ef612e1c0e01f64438852c653383be829972d1ee97dc3a814745a1090667077d3b153721c83182e30ef221e14089cc1d581cbc88e1c0761607a1232baf0726e0680d43f7af1561) (c 7 8 [4,2,2,2,4] 0x7c850eb301d843c0715c758343878077d1112c36f63c969b811359c8fa0daf06c3c2283886164915c30a188efbfc43118ad7959d81e1c43c073979098611e4b5c408cfe1ebcdc5757d9c28ae1e4f636c23caac1fa38f80f11b081e3291a2d795807a295ebc0f3c8aeda8e7bb333))))))) (b 99 (b 100 (b 138 (b 151 (c 7 8 [4,2,2,2,4] 0x238ab2202c740db304d4c6b1f11d23363384c0d6101ace3ff2238aa06b2c8e2dfff8794132c341d2780d77912119492096cf2db4e405a78523930b68417f059d98a2100436444491169b47f1f7143a820c6b401d29378a5a0fb69488d1f5783ada0ed48af9b2bddc0957c799df4841faaaace76b2bd94af9b0d2f) (b 88 (c 7 8 [4,2,2,2,3] 0x1b5028aa21e8a81a3e8e9c94602aff461de34f2a43a6d091b4111324a53fe28bfd18770114637164447a48038a2b5243e8a3d55b1e1a08f5144a6e2834c44bb85451a22514cc46b6ba707fc0d18b33d31efe549529226e2834a4549da9b8a235b474f50d77057dd7f99a488cee01a28f5baff670e41d4f1dc0ce9077643377f58f7d2f) (c 8 12 [4,4,8,2,4] 0x7c493b9d8a23a11546441f488fc1d412f0823a1f08aa323820658d3fb0cb861970cc3e13bffff918426196454451118fc7d149708cee1cf38610d2fe103514130cc332361294e5977432bf4617f97187e4b8ff07d220d6b32a28036347e3ed6652f0cb2e03aa2fa66731eda2783f5a3f84a3945248c5912e81606468202d1a06521c90277911cc3bbe9865c39dd1240b12b9c79786888af1c75a5e33be8336f775119c2ed4e985477339794846090a5247709aeea229b9132d))) (b 132 (c 7 8 [4,2,2,2,4] 0x3f1ddb4189df5c7a5e08b6e0311218eedd089ec251ea1aa868b78d019b4390035a5e00c618daf18835dbc880e6831bd07eb4da52862d13000c08fcb51c3a1dc1f4912e493db5e40480877391c69a9e096d17409a6d78c4150999272ef4e468ee16dfaf409c5019104c451148dbc6210cf44a21898087227ab439d5b935575fe0313772f21) (c 7 8 [4,2,2,2,4] 0x1aa31e4263e1d0037b03f9a1ca0a1898f6f29e05474094f0e75a0aa9c3a0242b5a9e424610aac7719c853c3aaa0543a4f8f7904fa5311ec42062d133710c24445563e1790c75543b803ae55a3d4a01312adad0c5a266483109cb08f3b8d26c04ba4dbb8e85d41072a2620744ddc5cb98130a398e80a790835dbe5843471d01f97c90e6e4d7434f7925))) (b 104 (b 88 (c 7 8 [4,2,2,2,3] 0x154b43e09b96ee3a18804d93e8041d778d062ce132d4f08a22cd8f8559b00574740171946188f9d862518ec06e53c9451d389c16bb91427a9d309ce418974b4270893a73234519d72872aa78f878d62313592a77b1924611cb9926607d56e4c939451343b8ee48c8afe3548739213877b92f4d4fb3) (c 8 12 [4,4,8,2,4] 0x599a8fcb40113af213771d05f3a3e0c9b307b081e7e03d849c34cd044bc7dfc072947b07391541397a78023a39d599a2f1f2509dc13d83835bf0f96d9887791387ae90e08752aa120b4657207cbc9a86264e8cb27a1899c85a04cb47c3a30d581693aa8d4f2188f6bfff8d1689a79b8352092eaaa312eaa4e9e1e6b4797b002aa5a3a0cc44610c24e3cd68ea1d58312e9688279111f251fcab87608c21a13c7c1a00952fe30bb93aa81f27439061f4f790f3b)) (b 98 (b 132 (c 6 8 [4,2,2,2,3] 0x452085a7f5e7b0fc412f9d02daf1f0462217969ecfd74298fd844e9dcd6a6f6468779b77a98fcb51c37c6846bbfcdc8f65785e09c4ffa92902a65baff236478c299051caf2f9d21) (c 8 12 [4,4,8,2,4] 0x22f22ac9c03888fd793c1d0ec0681dac767e0750476422a1d89e42f223cc22d1f55d79b8193b034fc0ec447e747b1dd1cba0b54c3e76f21af4e454f09b2aa772466ee3a424a1d81a7e1680ecc9f4b47e74ab11d4c471d8fbc82ee0918ba198f8fc443391df4811fb0a183f2eaa8c51dc0a196d7862a4a9cb47d15e5d28d9df69c5d19df434541c71b922a1794e2feb05f03924687f93c6aa32ce8e87a3a811ad3b9f443fda23b1509933390cc8ebc3f0f8227d535545212b)) (b 138 (c 8 12 [4,4,8,2,4] 0x43078821790cc939b32101f39798f1d0411f0ccb960c6d987223af212bc721f49c06331f0f45023410ceb47c073f2cc3faf431667edac208c8a53184fecc672188613a69f81e4353af0051a5d08dad8f2e8afa9677d1f2d0ca727304fc623c175e7214ebcbd0c19df49c269f94ca4b4c9094744e018974447a6966463d1284a077648a7b2e09ca4e4251c827292f438d2115) (b 128 (c 7 8 [4,2,2,2,4] 0x2b6ad4c1d6d0845a6e2082a411d0b47c29bd886390fd85b6ac943f08323614115e7e578a810e3ebd35ed4c411d074578a833736113476b47d1f6a4b47c3c0ccff8c3307fa233e30f08232616d09a3215211bc02772db3) (c 8 12 [4,4,8,2,4] 0x4d8a84c808a9281cde8544d776b1743a823d8b6bc510f9fc3a021e064ba454102bc6020ab440ae4a749a5e16a8bbd9843b30451fde87d7810dd40445af0f1f0b48a20fa886ea03cecd63f15305061c904513f65b302a2e8835a2e8efcea46122f187d793822de8541f6f1741f450ea082a4ea2d782a91010f1740ea093a0964808c83e8a15b321230b43e4d9084e218f884953a3d82a0b4547d566f5e1684501908a6f610a18ee5bee2741c7b0313492149dc64b41dc0604af13aaca50ef426968d6f61adece4923296ed6af4302db76b33442023d846435e41198db313)))))) (b 105 (b 104 (b 90 (c 7 8 [4,2,2,2,4] 0x15a1a3d8225e82036d5a08d866f20a8e025333cbb837790da082804894bc25773504aee6e89e665ef22206e4b922b6343643570d8b036dd09cf55c059a887ab2a93b7836390e4de162ce5ce61e8df9a0ae8bf052ccd44e0e5746a27e91666a277707066222a95a44aea089809e095a11047be1eac3b9b97419b78886e5aaa4e01dec7b392acdc410f0d3b) (b 78 (c 7 8 [4,2,2,2,4] 0xdeacec3411044e40488a7ae95614423564a38abc3e0990c55182553346b7889da78aa06b88aa50b7ca3fc554f3b0f7f0553b1540e3b259b0ec4daf026ce4d57b8a785703b8879695e10ce4bd2192d58f211de8f282710f47) (c 8 12 [4,4,8,2,4] 0x94e9286bf83c8892e180495e2c766a026da6e25c304c1fd09b8138f2192a3a981e495c4b412a0845abc65444cf3861e4c95ca3cda8913c30764a1daa84a557104ebcb54d3c5b8af09dbc6b68da0bcfc2192b686bf87e2bce44a790ba469cd7898a228cbaab6e187e5a0383f8b2b96e2faf0d0bd74d42d1937a535d0645177208382d192e8a60e6a0e4ae2d077947b310e1a3b01ba99daa9e4b44390eaada3bc31c41cae94d6e822ebca3878260989e2f16f1a26876d012c11b111543f0c05eda111b411cd9a0780905e41b0090435fc2dcbcb7cd792d32d4e2de2c76121bd0ce22ac242d133b4f04f113b87351f))) (b 100 (b 138 (c 8 12 [4,4,8,2,4] 0xe8e60cf06dc0d48a8b583a0e858065d47650bde41985abc2e8ea3803105751d5f7b4201a3a6eaf0af8d19db8791d1cc676f1e3f123f8344882d5e476523194750c0bdcde40750ea410c2ea5ac06b28525e10c364604255e220f34b2e00d971f9ec68730b1ac36f7fedc07de73405aea080b5d292bc121a460e605a94084abc44650dde47411c946509c10e6161e4d65e6e074bc8a66359ec788109a1516d) (c 8 12 [4,4,8,2,4] 0xd51c353686a8e4a0d63c137b372bc3537a30e66e00cf2bb5e27c2413c32ea9a78010d2340c9a9ea385551019b8439100421dbaaa8434a92dcbc0353350912e25e373574a11f839a16d17868112f0231a7e6b5f662a94c13650051c99bca386dab5993c24015ecd40dab8685527b6bc9b8e8da044bc865e8398d6d130d94936550ab6eae046ccb33d1b8361202af0d155366b2dc0b22d6a181204d98869f120950c9d330fd5335a184abc44d4b308811831b91b5e338f791f)) (b 94 (b 144 (c 7 8 [4,2,2,2,4] 0xaf528709379cc7d5e05dbd2f50674fc3fb0ce24e03874fe823e3608215733f045e74eb988a0b6187d0775272a47321d6948f9595e1f38d0403b9895c433838972ffc003025a3e169f803f191a08237335c64b91b81c95c7547533864ad25d101c710fa68561f233379) (c 8 12 [4,4,8,2,4] 0x2bc7b0f64adaf2105e4209cd7814c4c46735e095ec059c895b5e6ac9c57a1838804cde4799b032fe4d372d1f0105b405ad573721cad390adab22ff1875a41992533791d1ac8626604b47e9d0741988c7cb4067563a82daf21748cb7118f829b72882db72893974febcac0d70303a092fb85a4eafc1c07004dc942081aede819b703fa119512bf34831a2e8a2077105a463e145437a7d3f0b4570901c94a54e82d0f91ab9be354cd40e902ad43168f8a27d145b4fcac0ec69a22b54e35b4251345157192d79b3)) (c 7 8 [4,2,2,2,4] 0x4f7907eaf664e819893dd99e8241c4b5e42ab8d99b887813890208e04a63bfe08e0437537d0ff92ab13dc464ea76b3011836f5bbc91a3301de0928accc440ecacccb6747c035442aab270f811846ac9c4302a0e223e722a5745d710642ed0db8222d2f3f067947fb5848fd985a1f0877bff6e2b8f5440fbf8a9814e8fcec791cae9180739112baf)))) (b 129 (b 90 (b 100 (c 8 8 [4,2,2,2,4] 0x3baa8166a0bd552c7b0ce5655110d7ae047384c4b155985e13558f096ee15703fc4ded4c9939c275611e225e69bb84d561439b04ac1cb68450439c78561b110d6513ccb278c9da1963d3d55e4b3054941cb6aa84bc31372e9c59aa8aa00b2df7f88f37ab554550186c9724bc65033c333e49580ce1e4d98483bbe9044451050083b51008f851051470c25c498393fe67016d4f21) (b 104 (c 8 12 [4,4,8,2,4] 0xa1106ab9bc7b2fcfa128897a083602ce4343bd9952ad41791668231134702236134c84e1e21c95e409d3e1c08d584e9e5e13c9da6ee0d8b44d54ec5583d1c0f7b26473ab8711ee7c731c4f3b873647a47859784c7b04e3ddd552c4b568273b2080f8f27a595202ce1d92c4c25bbc9b5a12c77fc5e89d444f4b7d12f6437c69fa6627a5d6b395a289d80494448d5f859d4c6a246a5ce1f982aa791b679282144944e157cd3cec09cece752020a288a2220d1ccb317f08734bd3017721) (c 8 8 [4,2,2,2,4] 0x41107457a068847c5e9387c158fbb2013f3244e050addd9c7725a6908a839651980aae0d142a626b24ca7e560c89807530afd64e094b019ef65019b97171d083200b1a77193fc90653486cc15dc5b4672d0cc8459b285f1e158a842188778d57304cdc7ac9c5c8cd2eae0ac7929c66f9d80aae33197907b0d3f07e1f710fdeecc711c61de433e493c12c393de56609f1bde08b380d8f81552135))) (b 84 (b 100 (c 8 12 [4,4,8,2,4] 0x1b643e81db8aa26cd99209ab2786bdf1795a881a1fcacf20c65c3544e606e0c481b59868a21b133c87f517c8f25e56da0ce5eaa014642f257914e71518295efa6a738247d97132d0a6aa2ad98c96c8a934a3b33244a732b2f15256121cc8c518f7f8aa732f53a88e6bdff3154c009680ce6471e048ac193dc14f211542b12e564c8aedf25224f250d65612128569297bc8feaf352d09f8bfe13f04946c085548f6b2b0c92f0dab0010d2f9b7311) (c 8 12 [4,4,8,2,4] 0x7c8bc54071cd77feaf038e6ae020ac547515abde87839a34adf4710101cd12f1c4055c841911accbf0ac54ae9a00945fc0f03c84360cf7dfe4e478cbc826d6c789ace56048c5c8ff598c89be9680628f64a6421d81c447e599c4067d415fc71324a92b279d88876af2948c9b49599c5f4b4d4036fe029e618855c649d856c7bf8bd54a90bc22238f07871db4f8708c2302402333611864ae1e15544029d918fa31db4f21087976a8a6324f3b132d85)) (c 7 8 [4,2,2,2,4] 0x16bc84f5e084bc2a14de24e1092bd826252db300521092e4943c0d0b4133b81dec03bd9fd985af205111c0f59385a2759aad78555708c54a703a7857252ad9909a811fd102bd11046dcac10a88457a098f6deccb723c51fffa2cf26054c298b3b729bbbd8b457479572e222125194212b0a92f1110d9810d9f885a216f53098b))) (b 90 (b 94 (c 8 12 [4,4,8,2,4] 0xae0f12cf4431e84e10ae85121098f0317410906e414174344e56327bce29d410552c2c15a489c570f52c6412a2064bb320a849a21e259e8091886d70f457bf8f0652e02cbd0eac08725047c2d10956123d2844255848f65c921ea1958163d0b42710838c83de30f80b8d150981f3686024a07ce20e01c6f0b9924c688f2b03de5441c6b5e41913410bb93fe21db82f03dbab8c40f1e808bd250c8f7e20f410fddc345c994f4925087938648681c644a0f4931a075d2111f322728592329672268041363cc30923c9544651f93958cab93068419136324b92003364b3a072ee4a9a421340ca6cd9783272c34b15a3293f58641355f9cc3c1257933) (b 104 (c 8 8 [4,2,2,2,3] 0x4cbac30de33c3034024788a59786e8987297920cd1412898cd0ce801ca63d251cd0868666a0384c0d55073420e684397d55810ee3d330f4e6352dec0ef1a66517901410e24ad2f33235bc517711350ee4357072a21ca19885e04a18086819064cc12221c80a5c589605174e477250cd46175bc7c649bd24c915534ce3c09725049672227784a1ceee893a0e1788afa050244aee66178660a5d3d0121) (c 7 8 [4,2,2,2,4] 0xe223cca537109072322516f3a9209071c4423e1fcd44f2112c9b3c929888627908335512988a10d09545b4f419d08176dcac2cd4508bcac03310d324da812120408aa988228d36a070c310b51490a6a9c314302530ad42ca1a3525832e27f855c3c9a921098b))) (b 94 (c 7 8 [4,2,2,2,4] 0x7909b7edc5751056a23e9aa9824bede854ae029681a8a4603ef47b2299813153d84d3345f12700a3d5715c0f453308b14a98aea2de0f8f1c53617c08da7d530781aa2854a464ab85414848c247b1ec1244d4e3c21238d0843e15e46fa6d2e5344c6b7aba0ac7b13811b674351ec4d4c1996bc8f21e0663ffed1010471aba3d9727a07a18574d33772125) (c 7 8 [4,2,2,2,4] 0xde921148c509c88c4ebc09db85e663d042663e11857811897a4525542115e434eba058423e3c834c4940697823520221b221597c081a0697a9992a93269c84245d0a3b912908538b0b091ec2e84908382d8b024847ca161842aa22ea445dc90848c33f270e5967b5daf35))))))) (b 104 (b 132 (b 90 (b 94 (b 75 (c 7 8 [4,2,2,2,4] 0x250552cb3320950ce13d234ba734201f92579b30454244ebe8861a069182f3b8682afa9656975ffde3bdb57de61c155f7f82119139f82f270bd2c2d3c03be9b4731cc864a390f48c341042db45a23d7cba0bd0c26b5e4ad0bc142f038586f09775910fa22f01df4190d1cdad25774b83) (c 8 12 [4,4,8,2,4] 0x2e86e0a0a2624e36ab574770b4bc330ccde1c860a288128e57efeb41de43b838c2ba15d844ea0f889ec91995eac2bc69b829084a3720825075f0a24a62260ee4e6217c9b062f51862720e3b89b1a3f5cc13460ab2058218afffa82eac050c7d417460651f9f7e0171ebe57230a3f22f7980a0b3980a1346b2268230908d37245f0e62b93426e2b8a221faa8cc4e43407068ab28fd4b2377731003a88c84ce413377d019064960c3d8cce83839c7be87b39190d0b4b)) (b 88 (c 8 12 [4,4,8,2,4] 0xef929a15dddec947303d2539d0bd986c109cf03355b7066cda10664a63c97b025bf094e45701c90c73212ef454df570e0284e7a324966534fc16502663b8ee5e0292c6351b7c94d0309e9ef5d0407745bf352502535771133007352508a58068411867c419118f9bb56259c8ae661c80c3ce8993d1cc5421e64f5ec15582664bab094b905c9091f4222b89cc90d08bb8661ccbd128d05e5a73b7165dd5c153400e482208a082202773311e4a00bb8558f7d4ba13711a22072e84c5d3901d84469b828bfd91ba8efbfc13bb84e5a275dc1c221dcf60e8d5d0049e99db8333777054d046cea0972ee4b190dd54c67e0dc66aa19e2261ad046e4270c1e9cafbfc150f6e4ae9d3f014f) (b 103 (c 8 8 [4,2,2,2,3] 0x3c2e0384c95ec10c572f098305ceef79e1420d8139986132504a2a02409cbd80b00e38039b0e7e0e56c1304edd3403bd8229b220888c4a45d5afc03422841c0442c02338e05805439b0f3a0c4e447839dc8b1798ac83d8c9555b1e558331eee2201026875f954138e0489d46c78b10612272f0b4f13cab11f121188a693e2c11e5ef29e47a6aa81cd08ee669a1785e6200bb9ebd83c999280231285dcf404a17878e06a34039a08d5d86732f8f8737) (c 8 12 [4,4,8,2,4] 0x6a123cc0e784a264944cb2f603436e39ac3859096fc0342397b3f0050e15cd5ed3c33464be311303be4e6a693d42b22787a7321cbfa12509f463da847b7e32be6f0cde212d1aaddcd674134d71c15c2f2da0ec87707c73509ceae8089b9782d97a781792afd0ce86e077b03f552fd5246be6f870120cb261d7c0906e470eae1a04a6e5e1bc666f0ef205aaa255f13c30f604e44312f4d066ee3100d0ce85116713fddc552f3d85e699e5dc269a6e00a348d0b235e4004bceef2135130cba46ab8bade14444335d7735022ee010bc117737274f8b)))) (b 94 (b 105 (c 8 12 [4,4,8,2,4] 0x2e8bb2e4309f352982d74412f82b981188ffe8ca40c949f814b41adea8c4d2846426792c8867910c9e21d09a966f7fedc16a44d4b2a62980263d42ba6b7aa3238d026593f0ee3b84948ab3d3b8290a887a4f0f76e0f0f54684e72302e2a0928c0f433d5914642f20204b46efcf0787b255107346095df479e3ba984aa26a2495c5739791ae4a2610dcc12b20968c2684d78a30928daca325411b57c252e80918118a3febc5750a75dd3467a082928b6bc8822fc157cdb50a75dd660c1368ebca34102bf7d1e7944575377351907) (c 7 8 [4,2,2,2,4] 0xa86a123ad92da9e52ae3fc53c90467305572942a296bc6405573f06b5a188996e579f8c4a557052d4d0c4ae06a510781f8ffe9a327e8b00e314d2d03c460306186150966f38133f27b68592b9785904ee84b9a12c2d3cdb09ddfba08f6c2c193989734540425017c66d23d7eb2327f0631d0406e7c085909e783efc00a0db7a14b099283259737b5f)) (b 98 (b 99 (c 7 8 [4,2,2,2,4] 0x2d873d922368b61cfc2fbda7861419ee44168c84e1c1f4f9d1550e134febc48a6a1c9f3a1989d2f770727f5ef6ba144fd22274aa1cff06f2e12cc97e677dfecbb72f03fb914d78734eaf4bddc2f36a24cb29b77b02b9e2b9b8495615f4c57ab15ccf64264e8cc3882175bc110cca6dc073fcbedc29bd774d2f451b73f4f21) (b 105 (c 7 8 [4,2,2,2,4] 0x39bd81f739d6b2448d116f036bc6f022ef220fe8412570fca11904d786c58024a6dcde3ffe0487c09a32d06e1f0514b987a048644a4ea09ddac872a826bcdea2421cc4abe1cf9c84668225ebf0e299cc4af633c64135e0f732a12521c9e2fd08cce83899bd01ddf9e2340941378f88773bd2315e524f708f61f0aada7b0b8d39db86f1ccf82cd707115d) (c 7 8 [4,2,2,2,4] 0x21c5afe0ae0a5a4209d3ca902c44262c27ce8131635c648b091105b5e0b63d3fa1418229f164eb21b87c2f0f828293f2d050e3a9bd8685a156241912bb9f87b2baa8ae12344fc1632252f110af43969ecdc3d9792834250b4137bbf3f2bc0c9fc3825bf13c24bc470c11144230e04d78593f168b2a12f6d9cc0bd168496744f274394fbf3997e9d257b075f))) (b 130 (c 8 12 [4,4,8,2,4] 0x176dc26590aa51d0e186825511ce8c8584398685113c309e260ebe3b8e4439c9855401cf5856410914d6ee5f136315410828c8b2098381c94d282255129ccfc669493c052d7c13ee48415590651a430389b18214f14842ae219ac0390abbb9425083af83d03ac884058644fb2a8252102242ae0bd78512145072264e8dd54e6d61470d221714484f584730a3861283898e6f51cc5419075909f223f09e3225114b5f07e2a35ce9e22defca5341ca6a783be2adc85540b01cf5642fee484ba0708642072913632f) (c 8 8 [4,2,4,2,4] 0xab182ab210ecd63d50b22a2d45c1e79482fc1a2c2c9a1660ebd3c870518f814b53484d50963e9b166e28c9e2a9bea8c2a32bd3e0c2e87e42c608c3c0da101c0242c208426c611b0ed846130bd2e0c17af826c61b8429ec2db0e2a8bc08a5c582209dfc27313f590c41e909f826099b822bd13a7c58390684e749ebac6144842e8a67414b994486dc59052a2072177614d91))))) (b 130 (b 96 (b 129 (c 8 12 [4,4,8,2,4] 0x2f090242f192d24429e197b9812439b5221d730d15c72028c81e1fced54247302aeeaf3b02542e27a0d35dffb9bb9fcedac26d5424391e8a13bc56683d3b29150fb8e3e8a85cfe716b2f5905e2a1dd5c2d0b4cc2554658c8f6bc18cec1a16888cb8815290361d5f866a12852121486b3b971f46329192d1334c008441130c16fffd55b41a9280a2632208b84a130716113ad1c4a5c3578296e1d08bb8686639869b43203cf4262e523602c17db949e83b3d0cefffea404c6c0106797da7aaada1adcc6b092e40ebbe9aa86813a10beebfca1e1075960f8717172aa0985dac33097d4b) (b 141 (c 8 12 [4,4,8,2,4] 0x7de87223dfa982e61318c3053341efe8c791f99c3b9d9fc15071b0534b154701007a323bc81207a3a5858f219d6497be2acd9793a4ea0811f1efc3f040d238169602c3405869d8a696ee0289616266687e965e2a245dc63c8bfb0c0d3fb1c26760978f965eab6e07aaa7e3ca3c383c84a1c3c0b130a3796fd0a1db4110466c11590c683130c662b39a4130d44bc0cc3de48741079bf0f0d37d82795147710e4ce03a7c7e1c4c107bf1b9b01d3e0ed860a0bf6444298bc541c6cbf3fcb35076557107655710ab6e6181dc44d44c738a1d0405aab050e962771c5e3b09df35f88b885e091ee19bec107354f) (b 123 (c 8 8 [4,2,2,2,4] 0x13a0b8d93a57df012aa5719c6c7b962a823bce5ab8d90700e636c9d85e6cefc8b9ca431e59f91c563c670fc4c55218071f8c652471319150ee053f15e765083b391d5c179cc12add7284072d06984bdff2901d8a22ce32ddee60268c030203df828dcd8ce130c84e838e84c5ce40ab183aa3170321db9e5db85100ece024dd19d84946391dc9630838097e098b94c883dbf048331e99eb4cb0573470f) (c 7 12 [4,4,8,2,4] 0x9ef21d93c7f05cece346069f87243b694898368ddf8171da4491675f9491e3c7911c6c040d8683d0d3c8369dd28260e52c60bde48204ccf469d0d8690e0de5a84a45ce4bcff579866bb6ced54133c87604aa9e63b7135634f61)))) (b 90 (b 129 (c 8 12 [4,4,8,2,4] 0xca4a61df2346985b9aa81e46cc8246fc68a815dfa104d3bdf0b55c393093dbe66aa4220a1c150673215b91be66aa42279562cd402cf6effc2af7a05dc32e38bc8d77470cda613da777feee0a874aa716dc8f7d552f3b044226a7bcd18d0514ee61a85635dc8564085a2c3112501a01308d495dc0c8a862ca30aa8aa9e6487828d97207e18aa28e08a332168b9154cc6ef81069494c7320fc93b05b1231d28a28e52c59889812a6d08ef3a0363d2f1706c6610a1cf496640954e843d1f486e4299a8e4cd540272e9b32698395904c427725a1150e5721e998260bd355df34c3c04e657e4a25df424558d4f4b) (b 123 (b 92 (c 5 8 [4,2,2,2,3] 0x2df19c16410fc70983615469b387e3a19be5e133b2752c0f0d8720f9d07) (c 8 12 [4,4,8,2,4] 0x1780205c55e88fbe192022a61084143c0dbb8312f45d1cd82205443960a25b440a15010147a3b804c400a5859282774ea40b3b8a80841772388415cfbc2d0e6741c868051c1f9898231454aa761a1449672221324be20aa668c77168459c072c02e249951a31680b4702e8c341dd1888a3a10bd534e0d8480cdc08722b8164a8f1ca380592cc8733a5b9f816baff00b15a1b74ca3e59323f02b6e0a936651e6c10b39b219ddc0405f3330ec26770b084ca7a9f1a0eecefa06c58d98d224c44f4ebb815a30b3b630ce3049604c732628e4631286312ab9bd9e647d31a0706f40c8983c2be5810e655f2e8cb1ff01251c8ae991f86f8d478f1507)) (c 8 12 [4,4,8,2,4] 0x211a9e44c9d8c44c2644cf34625d5421b99ddf0846a9e628f20218916f221a39b02883d1bc82a392107ede310fc289882e8cec4c3c4c99a3c134edf8262655de68cd7011029099db807210872423d4a2c6a039099bb83600e378a0ad19084cef2c0384c0721471860765998677e362641c03bc99d1cd8331b0ce421b4841aae0f6e4360f6e437e67796068215d478f0f0aa7622eb5e405e364e99e3ae8a75d8b350da058b0cd54843b10894bf46977c45d8f414f11b86086b43622066f35a130dae84e86f24ecae1a073961))) (b 144 (c 8 12 [4,4,8,2,4] 0xa5a17014168142b6e4a05484a7b6173b01701a904a0219512fc1644512c8a2260bade26da0266e121e54437134f03b9913dbc4db47f145641b22a61c9169122e0c5c9d8f4556404a649e76f23780f22172125a63839d89d1b180a3bb88b20248b68b203908ba04eebfd979e528e1e69c5d4f0ba0daaa786e12760a2feb20d14c88ee070e504092880e8226014cee617590e60e1be0cc7335d7947530857e1721b012106f0c94c3730661989ff8dae82606bfb0c590dd54b45712802120d66e02e64276008ba520d8691e2c99bf8420994e1c88023c867199490b98011b5d47b761) (c 8 12 [4,4,8,2,4] 0x4b58bc6233a9c2536c671e44314887237355305a2109083d72bb8a64968c0ec86bc28838ed0461bc8bdff4f888861b6d809320e424a1a8b2ae2198672260d48382af0ed5f16120443b07329a932f24a016fe76c314afec391550363b06d75fe8e820d94aea9b083b373c9221b839ef553b1223b37593ca88f21b898bca437154e3226a01c421ba8899b459014c7b5ac9097829212e9ade8622901c53ee1493a4cabf03fd7a57f39223b9bf7593c8af591c95e4cabd64f2c21284ab3362bcec2f291321a363)))) (b 134 (b 123 (b 90 (c 8 12 [4,4,8,2,4] 0x4265418ca2a916cb8ece0143d7715244311dc072e2c08805dc3b9d829081f65334659b15071b03c0abb84f0442047921f16014c20b72c4c64b91504c13cb458ee431eaa1444442ca6e30401df650c3828b0f3041e0368c23019b1547066250268fe49d91ef8071302c0bc20ec0e3ec21e06667e16108c541780884230765cb9d13a4b2f02a0e208282a028e1984dc1b929cd719e0ce90818e58ca6e178f88865c73b8844e3e84634062c4d0fab79d8d0d9129090c0e2203a24c477917f90df44d1371416a41560d19d6a32688d8b2db0425979d773b4f) (b 150 (c 8 12 [4,4,8,2,4] 0x3ece42afe70275e10b0a68059785a01af31830c2424d31ca628c64cfd245d496e0e44008020b31830af07a3614708e07e748584388887c1f212d053beff097a41646b388c59a810bbb6c04c216a34af26a0d1ac210883c12d15242416163a3004772d2b51628eb4ee5ac60df64ee0b15f524dad3eb0a9952099fc42fa109fe2c1bb895e9a0ad19689a11ebe8cfb1b9074656a38fa4356c20555f467154809395263004c31a4e9525b55ef0b452052a5859c227053ac29a308b716164fa8c522951a1667437d1f3b) (b 105 (c 8 12 [4,4,8,2,4] 0x6f1c58795ee7a306bab214d0af075f830de010f518429a839115e9d5f0be1a1f0d74643566a023a30d54c1eac1e41e0d7c012687a38150c6521b550ce74518acd8f8af05232aa5e478aa462a12e462a4e8666eaa149eef8552f154566d7c4ee586e55fe29f2c1f2aff5f298163d4199c70b19b8831547055166bbb8d9389a21ff07d5e5e64a0c568eac157f88e4e1bdbef8c9232188e661df5f8433b635ccdc2198b3043dc9151c2c8ffdb04277e18b670f3b) (c 8 12 [4,4,8,2,4] 0x1a84441947f906524f560882e3b28ff5382983d1946b73b295f235ee1d8b8347c3d0f829aff3d18475f8302e3e09444a61e8148d7c05ee7043dc90f3b0108447f3948dc28ff0f9a80a0dd7c8d038f898371f0dd7e3cedf40549c6087b922a761e418e26a16eaa5e773e87ddf1df6c1706ebcbc6411d68f42e0efdeaf051902646fa2a76be01fcf464d4187d5f418853a6a1557dfefa044fbf20519046beff7d153b1f2d1ac4e350137d5513afad67611c9c0a46437c2ff1341982295306e293ef799c163e7606f821a110ce220b1f35ab04c0cc88f82715017c2058c826117d1f3b0f8b)))) (b 129 (b 90 (b 88 (c 7 8 [4,2,2,2,3] 0x13876014f0771ac38f12c4c026fa77860d610010c7fa789c65bd7d00acba5beec84e307b4ca9f5a0df7b1a5699c78010ce495c664a221bcec511118f7a1a01772e4b90c21a4d1bc918460bbde83c1b4f57194bdc12a8362533d589a674f3305) (c 8 8 [4,2,2,2,4] 0x2216e68273a06841c7050838e230e06a3d12012e49a906fc14b40d768370e225e619561a3c81b77c18904c41c304c05008dbb878cdff2f1e419e08db288c5826730d8362ade4608a86d0d68876086de879410089cb51c64a742d50aa9795a30c4845dcab07c381f69686b4137065c60db8dc4851db9f7043660b2e5cb44cec2a97a1c13df59c55332d01323c95c878552f099570f423b8670e13c14b)) (b 105 (c 7 8 [4,2,2,2,4] 0x330cd5502169782e778b029c306e2c3e440793a385a6a05c9c3780aee4e9a350543e25c66d613807053c51aba321034ee4b898448a4157d19130d83e0c8ce8f7d5f27aa968178fcd8512751d58a29e4228ca7560cdf53c13036240dad5fa11cc191b0f3b) (b 96 (c 7 8 [4,2,2,2,4] 0x3b4b02e19a10d44418b0e844b11572f0bc0d8ad18271f06c969e0d81e962a7602087711105faa8c828192f0be1c470cd417d6805d9eb47a5e132904cf20a3ccbc67cd83e1c19137d3b2d) (c 8 8 [4,2,2,2,4] 0x1343e2c087340426909781f5ad834642712d032d5cd12d362c9c088975716109c4109c79d3cb4d408978217d0840454045376c648c9f454112f2d0fa4209c862eac0942b4611289687f0b388462c7f1080878558f2743c52826a2278b036134d2d08407053cec2101f0996b880fa696908227f02f462a95d3484bcab668269b164e157f8224e10ab821e1398081184eac9c514ba7c5826110552f079385e134f292d3b042572f0423b4f2d3563)))) (b 105 (b 144 (c 8 12 [4,4,8,2,4] 0x22c8b1b22ca7342786e2d348b004840b01b16022deb4a40101a023607eb4a75734270539b3a214d91004be439380200938262a49e3c03cf9a1bd4c77274d4708205212781df5c14841b3a18e8242298162c6c1301c4105ab0be0f1e8e3a0748c1a3e89855098f85521c74f1ae66a11963a461306ce802134714a4e2686743cb0aa4f578a17c17a92309d6e3b96816e62a49c7d4f5b99aa8080e52aa84c7ca45119f5c05f30df8220f9d5882291f04f4e0f55516a202b5d521777011b3b) (b 150 (b 88 (c 7 8 [4,2,2,2,4] 0x35a68ee009484d01d13e38aabd93b1526a2a504a9890b486fa763e02819e5c481ca222224ec0f862769d8e0393be66cd59dbb8e89b6b27579fe3e25dac549d32d5828a3b5886775e2b81f29d71068429218de5a5783898324d1bc1a3) (c 8 8 [4,2,2,2,4] 0x88b71c410747c21d5c19433a0f942bac3552f176bc088869a4e03622ba2dc447cd42f21942438910c1bc7111d8b0ba3a208464ead43023410826a4d53070e95e1d272d4703e6a0cdfc0e3609c482ae39aa263c4e9555e098d6246451a484df684132a8555f0d6746423d244df4af4d2d18c3660938d41b304d6ac1689d781f07df447b2352ac3e820b7142d010c6ce0b1f2955433b)) (c 7 12 [4,4,8,2,4] 0x133b0cb3642001c71f870f23eab2f61813a33b0d43b160047c1d27c7e6c4319d590b383e5f124c1304d4c135eac84cc767417085dc760b86404790cc76419b1d087bebe4b86b7a4300486ad1c4303a0e3310d7d9c3b0ec74210751c77361daebfc3b35abc11b))) (b 99 (c 8 8 [4,2,2,2,4] 0x1460a84ca5c44d03f4e17a321026531627434422189c88133bc58a927a75dc013bd1908e8aa279698e3a0ba52674daa89ef214852ba463e15013f053ae2232db900b4f1d13cb50c4cec41b890676075dc841f0a85a8b05918321da2d0c4c1d0e336772d35671160b704ec4cf20b4ba16c1b882dc13b3503aca1775c1d8d67c3ba3b909e090a7846790983e038bc3a5dab359d25) (c 7 8 [4,2,2,2,4] 0x868e0790b451e4051e8c272b84e022d830517900fad0b4b45022ae41a781e27068a8084e51029dcb4ec8705a273a0273b022f4b21f0c28eb42c072880444ec002835615ad5ea38e83a0a8142d85e18369d112f00f7e4f93c651b0822fdf9d112d35))))) (b 124 (c 8 12 [4,4,8,2,4] 0x16aae1c9e2a83b19152797a112794aae2a45e052718c67cb352d875f03415125b2234f0b42f97d09b93836918dc9c70918dd346f3c854531da684eba14243136d04d13272d1342482bc69d07a321194f4718c08c381924d0a1eac9c01c461c11a15f0a1ab270273ba15f373561011898c938262f631844e838eca61854c2e54d344c051b0a69a2a05a7626324e9e8e0c29a83270361ff88760b7673c5b510e444641563835f3559) (b 90 (b 129 (c 7 8 [4,2,2,2,4] 0x2908434211bdac121270ab2145f694c06a2d2c5cbc3be094d1ca1558277d02908fa4485898b21312f6e4a0f384a263ab19bb9da6829a5978271520a38c60449fb4011dc3c018fa78b00ac2771045a4b15c57113bc6f684b1100a824bc3a7210aa4791efbb6420e5f48d0b130aa4e8d31bb9da7846550aa664761855334bcb25c9719dd7f842059dc7a785a4b0f87) (c 8 8 [4,2,2,2,4] 0x13a9e4e8828f0e0ec83a34f039cb8722c2121a8c1e769e4ac605d0387a3c182f1b4e81553474d054998e72e748f0e13b428f2f0542d414718dda0ce841f4f163183e0e4ebb4c3a707e1ccc853d844e92d16308152723c65dc15050542d1e0c658d817cb9d025a3071027603a99884a0a8e9a274965e768034f1600ecf4e4222c9c0705872624a8e3b882162502d54832702c0fce99c680ba3633b4f59)) (b 94 (c 7 8 [4,2,2,2,3] 0x41906ae0105a8b830f1062a20c54b42aff1c4ec05169e0bd6400e168a3680a792af85a1bd350601d3507464193d5859071080e4a12b0cbaa60ae0e55fe534393a784f055641d7c4d0da0ebe0a8ba9ea66a82e3337a68025d104db710783270f61) (c 7 8 [4,2,2,2,4] 0xfe3396eda78278f87b189e13f5494011f4cf2731969baf8b71f0b236458ecdc9c1174e3e17af8ce558d93acc182d61036cecb4de6c7c179282d33928c261969be5afc38e2178b664094de33ed299682af694cb57cdc194b5164a0ec643b45928f8e21f05b068b3b27591c5160872712afb8a2c440ce7c3f1eba21610372d0f975c44d2106e5a5d3b634f35))))))) (b 124 (b 96 (b 134 (b 123 (c 7 8 [4,2,2,2,4] 0x8614898870e204765f94cd8d8ca022ca3e371611eb60dae31e26aa03517cdbdb882b67651b2d007b3014350d84508d864036c7fd0cac07796e2871e2a194bc2adc41a52f60ea0383b337c362c01d9936ca5a0840f6633d0c0e1ac27a1a94e7643808761d89e1df40d9387ada4187b5677162f4112f2a8f5441521b86940a7fe8c3b1f05076123) (b 132 (c 7 8 [4,2,2,2,4] 0x4f09e0502296512f2be11543a8a62c5a570610b9c008425fc20869d84ad1c238057d54a79585216a7c19380f4ad4415a8c78082d29110bc520d0029e2f21030278f822a12b518b14403e100ca3868a1e81b06024611d24552901c24d08eaaaa242508840e2054bef46290d616d02f0305e46264bccca51415f2c1d84430337e52032d35) (b 138 (c 8 12 [4,4,8,2,4] 0x8f0116c148a8b4172e368d5940c3f9143d19c7808668b2040a6d2d0b73c0c490f4662789f63fe938dfec2a20b4863f998082a2d2294e42124b433455122c8bcf0d035310c9232b3c6c25a1bb48b1b0348acf8e0350c36492903492450311014b5e3d3d24b60074f36518925e6a0888efa03bb9383ad39791544110d572941a328b77bfe8fc2ff12e0d1516fba1b194a02ab81b150112c08c881942a31613d0d84a1046e51410e962c8a06c45ba02e2d0c15421163bd5430046c559c0b821037d1515d1e36a9942630182cee2c058181d420a54406420a54491036d4518c2649f967f409d838a13b51619723) (c 6 8 [4,2,2,2,3] 0x4229c851c54a0d4d4e4e17e4e21531e4274eda3d9deda14f423ea1919388651249fc1128d38a27f24aa88f5103919081f454040e862d133b)))) (b 98 (b 99 (c 7 12 [4,4,8,2,4] 0x309665ade2cad91e0bcec222d37150ab5bb30ce1a6e1d806eea51e41c0ae5b24a4e5ec0fc9fad321908c8f16bc9bcdc11a2d9886233796c2315294ad071959871ec5a2ba445ab616c9c178117829a72102d7dfe3a872430bcb3b1508c674c9c843c0838bc8408978395b0b3b452b) (b 155 (c 7 8 [4,2,2,2,4] 0x5083846119e85a3d830e422f61f88c2900e167e720b40e7ac2479144686cc3d0ecb443ef87625c391829a2225981ab38306dec02e5835665685e81052387075905b661b1548f3048c223845e4736038b77cec5459838b5be5988c181a14d9801cec2f962a16117b37) (c 8 12 [4,4,8,2,4] 0xce1b046566101d6703fc59bd86e2b8d959987b1ec6d64150446cacec0dc6e94372d1bd84a1598ad14071d8c21a5b15f10b22cbe8a85bb30dd6616f6610da0607af6166e59142f6612dd98ae059b9677f64612ce0edc1590eb22a15a29848c9f0ac547e610ad14445c110a2060a8580190a28162a46059328a2b87c162a2256308b42dcf14451c30452cfcea0da7f862102f9e5e07665080601be9084b7d1104911a15730805e18373c1b117b33c67112d3755))) (b 130 (b 92 (c 8 12 [4,4,8,2,4] 0x2cc375986eb315fbd08112b0af0cc30e088319c984a41a23c543d50b0acc39d8072ce68021a298b377014b02ba929a8c04019596694a6442c8ddf4591b87d6307964073f9b8a801c3cc6ee02258520efa0794cc74a7255fe06fb6fa0b148071d8a5640b3715a901656364f45a6f8601f9e520543c76ce376127041949ed9829483fcaca42b1b89966961616ecc12c0c258a9b85803d0c380cb7679fb20cf5ba1b302cdcb3590068a1f8dccd12f3c0c2cad4c598980a41c2d6c8a5659632f) (b 99 (c 6 8 [4,2,2,2,4] 0x11cea032b5b0af564410c4c3c0bc5a32266e2459cfe3e938a611d9cec340d09c5e7e52560c832ea0cc7ac8a8320732e569e25d3c9c8710cac330c878329e1141c7e0d394779) (b 78 (c 7 8 [4,2,2,2,4] 0x28f0adf1cb7b3072a20587034a60deac570e2a8668a5bb31d6872cacd4437059121c5308a230fe2088227366034f5640d0346cdcfe843c784fa560c88e3f0d5907d53550532386ed9d9b8a82205f082229ff16c386d470df5851f76d9fc1ab215ccc438b7dc67e225c2cc39f556179) (c 8 8 [4,2,4,2,4] 0x1ba9ed8b2f234444c3cf30efcfc591b81a513f3c8b23754c09d8591b81c89a296ece8443df985e5b40761e025303444a20b107fdd7f9bc069bdb87208a960656069bc088ab31152c05b44a34aff7f221c84408d08277e7e08811a1399103606ed9f942068dc887140948842de04ec3454dc14684fc039f978f2da59c882f05015a10d0541f3c910f00ef21511db05e9115815919)))) (b 138 (b 78 (c 8 12 [4,4,8,2,4] 0x3d2d22807b3a28ae5b2286fac5c45014b627a288a5bbcff6d1b4618b5b514455b3f045330c416b67fd630d5cc22f421462c11fd846eb33610fd14063e2a22783d0863a502c4f63510bc1e5ca7fc8f19d846319c1d5ca731a789e8bb62848cc221a791445eb0509e8a5af21d94c430d8880d4301a772ec60dc16765308811059db1805591dc16c62d8fc442bff841fd654c3f2a96c442d0350dee5519d6d8ff43b0eefbfc2dec8473b0f08f580b1be7845542ac792ece4ba2b1be8029da186343ad14214a19dc4887d21b3dc0885aaa58adf72241a7d3b072315) (c 8 8 [4,2,2,2,4] 0x1686811515cb600d023105a98fe0d1107d020b2315066020b0880c7512755451644178a8a52925968054a4a7fc3c4608ca7acfe4b450fa2cec8a8b4114376ca30585b0e05d39f877bed3a44543c0ea61a10ba50041c48a2b680b1530c49185222762e0b91416a7bc9e625e6407da53964ed292f089a72114a78a8458a7fe5de406d48fc0a5f45e0602ce45b2f43a7154701aae068a84083908061a3a8465bd551459163)) (c 8 8 [4,2,2,2,4] 0x8a023f16bc82d1705af2c61f41eb8924b4549cdc2706e2e3f0dc55545281c548d84178b811ba8147b2e29c9c29038b82329638f1559045a12ad980d570960d11108a83d292d370b33f19034423b57034462ab32251879616d184c3309f8daf21d8a9382a0aac9461f9dbcb182a0f2da10ed89cdc0934242136d0a8876d7961190d521153b4009d4ec0f5a431b6faa72179634f47))))) (b 98 (b 132 (b 99 (c 8 12 [4,4,8,2,4] 0x23891438ac8512268c9f83f430fc820e2e4221d65d0d35c415c86ea6f4d0aeee750921610d64616c259427484225b07018cd5c26a0c879d0709ab25ba5195d066ba0fe44b90ce0c1282b603888238fd5c879d07018ee01f1be4879d51214501c1ba6a6cca11f0bfc52d6e20a28b4e2469ee41b9ae5ca48446a25d410cb74a8e5b83858191cd2ae81bcba696ca4fdec698126622dcaa90c3f2a57427718316e1b93c1825ac5d0bcd5292111d3a3771056ba7e9a134593f14a75744d13192d) (b 87 (c 7 8 [4,2,2,2,4] 0x3d83d8f7fb2e2d34a16f284572d9172c8315d344edba8c3d61a1b9045ec5c4b07c4d135ed436e42aa1ea1ca355d08394d2de58a92de78442f67847142a908267e268f6a6dded743d9d6cb8a229ec046e7fd14f73665a91429f770229f2f09af6454fbba5b0ca16596ef6ba7e4e329177245824a097cd821cfe5ae522cb5210caf9600bc28f8bb92109) (b 105 (c 8 12 [4,4,8,2,4] 0x1117a7e8e02cfca16b2dcf43423a6a1c7c5bea9526bbd10ea1bde10e49d25efbfdac51aa6fbfcf41cb70e44425d361c35cbb85d6f1a1238d5d0b71fa50ae436fdb887bbff178fc1a068587c8c6f118d1702105a527f0e0b73c23437a118f826e58a3427f6eaa23837970511cf4df089684edba8cbc2dcb8307b1a0f48544cf0888cb20e2d8706e9d1ec688b0d0f485443f0896828bfce904b751944fc420f423217a8c088f81941a300747ab51e2b28221745822518b40f9e3ed60b31aba234ba07751fa91b60e01dd54629512109) (c 7 8 [4,2,2,2,4] 0x4506574589a2693954325a45865095d134136e1350e320951364169bb5857371468eca51fe1bd48ee11c6414a5458fe4b190b0b574fc9c274ce3426996741c449f9171a26aef58ba0717049429909aa146aea2c5b3a37344fb0b3f191159)))) (b 138 (b 99 (c 8 12 [4,4,8,2,4] 0x8424755b1d4fcdb046432e19c2e219719504241f82f21a94483f990847eea53ff2e9ac2068852200b3fb9ffdb15c732ef2f60fc5b030f86e113b8bc784c1fe08872eea408fd9c1f09c3ef25282cfd1c30c098a7e760683eace98c2ce9a23211509234de49a5b39070842a2da081821571c88e5ceb6d824b64d09a7e9de9052412103335d0ab1eb9021489051c7e0e08c548141046440ce423479ec11b084606432e2e8bbd66b93b5a2307205ae2303091a31f8ee0642a2339233a289fc499a280a56e9d942184a485e17e28761bd38f867607f957f8ecfc01ae8a42927814d05fc097877334103066ba113f452d) (b 105 (b 81 (c 5 8 [4,2,2,2,4] 0x1faa8285af22180e722ab38a8ceeb1045c0319aaa2946115240c436709) (c 8 12 [4,4,8,2,4] 0x10a05ae05949e87ab20f7ac3d55b90f427073902e923333a0c1f99c669aae7585a02409a3baff75cbcd8b20494999e82a9b12e8e46baf5a183d5519c7ab21559c3386ab846f5cc9ecb94208a0743e61e6342c5fc69e83d5d07390758d0fc2e5c3f4d43dfb7012ae04b1bfd247f139548110849ea88549d848fe51868b8ce4e0b87e9d3b2383f994ebfc681213de876da0a45c843b0927a9e94b4486040c36819c2722057bfe3d05cccb8899922674cd74210fc4255fe7f03b096707613329d810723)) (c 8 8 [4,2,2,2,4] 0x25ca2459191e67110117d1545892272a968f871c0a6881c13c8585d4d1742ef40b016bb7b9e0b8865719cb5345d1770443790b0ba179f6e1e8254405ae82a458485c4d5db711612a23e11fac5eec82de40b3f07fd6a2018430b1727e7a8e67df02a5701df43f5d0d06dfc0fc799783150b0075d1b28b2e79385a57194652d759382a1222d9c8b0b17056b2d39fc1c390b5d1159))) (b 123 (c 8 12 [4,4,8,2,4] 0xba01a139e0491b0804e0812f232d3ae8880d6113419875d63134126b0fef65d022f6612eb8d481b1b8680c1b5d81057477b2e8065d81790f61a4b1c60a8e2942c1afe16dbeb71e48c8763a55d3f271fd4e913245a51b09522aff0568c23bbff5d8703d650543dbf195d0bbff87231eb08e25a12648ae1b2d9386309b081b272a4fe8eba9a0c6dec30e08991fe1edf8c84b91c38ce9a3d610ba3608c2c6b0d3d8b09ab11e18ef4633f19132f7fc1fa3b18e41f89918a8ba150613f4d07e462a260a8ba5ab70630854335707e0e2d19065020ac18335d5721ff2585a155b8706cca0ea470ec20d96a2c1d50e3c65231509cb1f) (c 7 8 [4,2,2,2,4] 0x4d04e8479f121c644d630934218c0d81bd08c38fa38bc835ec1ebda1cd6044fd34089fd081140bdbcd59393a248862a37d5a68f2ab06743151ecdc38f861630c65a06cb60c0360586840c8a86dec0fd35ec0d6c81a550ca8b08f6c7564e089847f5fff9f467792d0197f2d830c6c28bab1f37)))) (b 94 (b 99 (b 138 (b 140 (c 7 8 [4,2,2,2,4] 0x8c468b514f74d671356c5b5915c272397194138a595ec273dc679b0701878270ae8b371a42720b8ee5cffa5eb46088c9a52ce07c7e524175a50ee4200d68a6b729a71d43420bc8fcad458ad9b41a30835a4e3e841feada5530b43) (c 8 8 [4,2,2,2,4] 0x53801a71f0668a26b08b833453f03e0761042c200e42c3528b4d042c2121b31aa9214506121572184361092a45d1f15cb243614d0ae23214529ff970b29b510f84697612b4e406c5ad8868b15f1457172a4bc24195e4e4235e74e72231372e9e420cde5aa1e8a82458a6ba10848ba08635ff167b0b5b0720f4102c345183a3485164421a488612218874eb35b15c993ca7a286709b4ca45e0bc847f6e0bdf47c2ddeafa2e3f0eea49c7719eb43e177c74c7713534d2d)) (b 130 (c 7 8 [4,2,2,2,4] 0x51612ccbc3700584eba213566a20d09ff8b3571b89a73f2ee0a89a1539292e44d39134dc0ca2a6b23d34a50c6bb90f06b2694a1816a6bb86b5b2694dcd98981e091d4149082e4ec247816488b5dc2d29b9134d0ca1e2ab209d5c215595aab531f6fa8d27392ad6419b080ddb51036a447a69154c15a30f79) (b 146 (c 8 12 [4,4,8,2,4] 0x154f0b42a1e22d98150f10c10f8c0e2a1e4e13dd46f2e4543c452ed9852076121231722bc7a78ae5a23d845a6e185bc7d2b54c1d839395b462a172c2271f47e3cb43de400e3f8f4f23cdd66425b0de37072e40c3c03c9d850c1f1b829070f066ccb44c2882c0e138a5ad1f8d6101c62b891ea6ee09ae41da9d694968522f29c7c16d6a454d74195c8b9610644edc4f27c43577a0542cfe915311aea5d1f364ba0b273f59) (c 7 8 [4,2,2,2,4] 0x541d89d461ef23086415a31e42a76b2558af66120a8240481375ff4607ea8120ab379c1502b46c3aa464201375ff4666887463728c3f54248dcb43f430ea2a6b0f3b130ea2089cec55641ca99c63e0b46e22879c62dcd1fd514e07a2909668c22878198703f3a1597593b794f)))) (b 105 (b 138 (c 8 12 [4,4,8,2,4] 0x79b70a37a14535436e7e118f85091bc81f82e38ed3426db8f2462a136a43b4121cfc3d6deb270769a4b92fd6ae390dbd67a1e89a6611a7f43bf6e708cc3c1e9c87a661e5b4072197235d000a1b29e400d990918234129c85442402e84e4ce2682d0c4688617d67a00a3442134fa4e012d0ae9a16b38b2213d1350f7edc00969720626a189aeb330f1049d0790eb45189c41ff423d1e505b43d40ca4f501212317) (b 78 (c 7 8 [4,2,2,2,4] 0xda0af8815e7054ec6415518ecab6d871ac2e36c3c540badcfbcf234ae1553390cc3de5ec23438f221084b3fc3b410f2233346b68f62c9dd4a7848152308d640ffc6dc0987eb38e3bdf234590905a261dacd485a593f17f1a2c8b3d221ff336d530d6261d8a8d612469e108dc79098263ca99c83f79a88fea6b3be379648eac508760bd6170dc7949190f4d) (b 123 (c 7 8 [4,2,4,2,4] 0x7c11b462bce0471a2a761dc38051681c3c1f1440e460ef2c3f6c531e5a2291f8d4d1905436c6bc82a0fbcc382a29bcbd94a07ca752a30714e3535741ecd8469a28cf4f60599b1a9b661d9ec1985a6878b823210467a4d530ec42276347f211b49a3dd4838976f119da9a780e2190d983b26a98a907528b3ad8d231f09) (c 8 12 [4,4,8,2,4] 0x43168daba03eb7addf2848c175307837d4c653c53b307e6859d08b46545345d03c5dec2191b3c18ff0ed454c3e1214693aa078a20568cae9d0723872cc2603918b9cb0f4d027aa07c381336a7b7cb90f4dbf033a34f598521e1301de60ac380e9a46ba168b94d0314c3c5c511187c3f92544ab11cba9851a3051a3290055c8ecc2484a30f833f103eae330901c0729b686d53a1168ca78672d071cb4d03199aa335d00e514d190f79)))) (b 123 (b 78 (c 8 12 [4,4,8,2,4] 0x2b1ed4c32958785d536d0516dab0178cfc0f07e1c3d0be84ac5c0d9d8770e2e8dc02ab86872fe45859580f19294bc1b0143f4c7f01c2c05d294abb52299781e36b6fad44e5ede48b3dacc652b1b4f2a94f09053a90a6525e14cbc03cf4e5a75205a57b1e42ba91525205bdff05c1304f24322ba9530055304ca5d61b8cd487968521f14a7f3dd4a9ae862148997e2f28bb87fd9528594aba0b45cd9a1c64a429968678cae14f8d52c0ff046fb19f71ec5b1b4a0a7e9a0a65c9fa6a787e0580f3c10d737bfe9b6e3f80bf12deb4fe9aa65619265f705e84ac651976dec01694fc051496829655d4d0f15) (c 8 12 [4,4,8,2,4] 0x8a223bd4f144ad661da34098153cb51626aad1af615530901e02057640b46bfcf656265229804078f4ae2c3387bd858b80a0abfff63407b24ca26050a65626878ad184d0f0a6ca564fa95d1e41dbcae832a305cee1c51066f2ba2b878a9b2bc88629b28a8b9585a294ae7e2d1732cae1977e8d05059f80f052d19033be0f25c1514ff2329476217f234a9530a629650f00ef2475aba9a168158a808b51646852bfa95d05ca3bf17d2a983206414b42b8b510043fab68d528d5d23091f)) (c 7 8 [4,2,2,2,4] 0x573a3d9b49c04c04f610bae85b46d4d5d0b6759e9594245c882d2ba3e2ee5345361853a1390a7c603e3d9f8a26f62e4d84891ae3fd3656a615cbc054f2109005a509a0a5a3d937ac9c23d36cc32a6d86130b4162aa65604c045beabe878b83c878843c9d968c82f0e0a82d75bc93833be968b9587e131582e0d8c8785e4209c14078988f13ad7d2d4d1f37)))) (b 138 (b 99 (c 8 8 [4,2,2,2,3] 0x2302d0c54768a89ddb00c54032d4d2f2a47f7907e53fe108a8b5353c79083564d53093b051411689ee35183f932ef201a1729ff970a4b40341090dc09670f29e65e300d6736ce634455bc9234035b3e88a65dcffb4c8d9717a3150dc084fd3ca7fc03234e48619e365c54178b8227e5a9a4e00c347f59ad824288fa8c37089748177274d0234bd98ce7419bb81a283f271534603408a8243f1ec0d14431f9a2a5035b0b91) (c 8 8 [4,2,2,2,3] 0xf3f0a80a2d791340cdc068a8673705bcac83919c8de423150daf22884455fe7e9ac2072b6198d81e938adf7fac8a13b0cc410305411a7a6f893b0ae9222703605e2ffc89b80b91244441942c54262f27590451edb9d81eb687e1792046f217461b9b5349d845c9105b06328f821ab3b0377bfe331e852164e915907d6e25e94978d230a444215102e5205c8c22064e028a4ea033b6109)) (c 8 12 [4,4,8,2,4] 0x9c2948c0f271f3701a46051e7270f2e6cc4d8c26938a108f139f4d27b30177f00dc9396d2ce44446b078547909854abfc068f6cc0b016d679b702df465449d640792ef14f5d01b69427d2e09c8989eb2ba173b1acf257006f21e078a8370f27a693b084d3ca78262cd18269e098d76f6722308a44d0abb82ab2245ac2a219bc069a2600c3c25e9d853de49d8dec6d118516d130f2da3e368d6539089835b6dd7f8d69a4679270293b0ec7c032d906364f561b54cab4893891cd0d6bbffa93b1954a194f42cfeda3e9eb22596542210854239c7cb6b2da1653c4d0327b309))))) (b 100 (b 130 (b 99 (b 133 (c 7 8 [4,2,2,2,4] 0x326fa50fdb691b90e4393b2e4ac59598de152bf18d0f4676f234ba291bc7ffc03dbc9c8f91a53901edf310f42abe10766cb152bb90309eb31903b092687803661e9ac8a57725a519329e2457c345555a65363a0637a1ca3cec3d343f2ac0d36a7c3c240f45a761e9a158bf63fe2b9604e3f27d28c2268193ddcb70adce8e2729b907e8e919bb343) (b 138 (c 7 8 [4,2,2,2,4] 0xdc394f2380e8f5bd86641e89ed6727e079acc21ad0c0d7747170a24e26475bc5a2786d4f611ca0e5de40e8682121e5876dc5588d8177218681a06bb94a3865d18b8340bbb9fdf41e68c5d849c5435b081646d68a8d64e3082b6644a3514841536a044eb0c682c3433a287f6137cc8fe736b5191) (c 8 12 [4,4,8,2,4] 0x12a6914279e9ac279d829a703c9d22ee9ac23584e910f53d34e43726c13bba36ac5a4a0ed343a1e48d98a8061fbf8763f43148b327c885427b6a45844f03c9f2272421dcfa0337054d6720de4506359ca889e37b6a4414878bb093aa8d604966d659a193a6f35bfc188621b784f6d13e4457276b01de710998078bd38a50cf58406af83c46d9c885fe710e6d1c53a98c5778d058e87e1482c5c77058691efa1eb0938aac80ac7af8151d9b32cc2218ce6c94218a8fe835103a66c21e128434bacc189a2eab895853c20c9c294f610a24e0a3ceee43470f3979))) (b 129 (b 90 (c 8 8 [4,2,2,2,4] 0x408aa99910650675d580b4b551ce74d41fe9f2c0f03e47b45c17029229e0b878d86a1a8360ac4ff7705135330cd6436fe155567a40a0814848f2e43c058f65eac4c241dc9cf52219a440a7f01485543625d2c4d34590d97e1713f3832d56056429819a855bf0b82208aac0868533b19702aa4eee7f017b94b818994e1384fa661d3db909560b89f9c7d1329cd3b72109c2747607f8a601d111f96aaee004f41713f38aaee130b4b15) (b 78 (c 7 8 [4,2,4,2,4] 0x1353352a9ab661ff543c7f078d8535f1724a109fd56ac6112c4c197f0f090a7ee01b4c12f8c221b5619bbff044060b85817d50a777fe772e01b56cc058886bb8972b016b2961f52d7c4c206ac3dfbb3211cdfc543a9c8158625ce496260445b663b84c34059abfac81cc2c5dfc1ac2d61f44c0f4712ca5779f136a60f614d) (c 8 8 [4,2,2,2,4] 0x1222a0925338130b8170485bf9d81e0f546ce4413546cc51b682a9e9adb6ddfc14c155c674e420d86b080f6df2c9e6a5984e440794c344b869e81a360cecc4f110788ea69a4a4895659bb89a1e8e2e1083c3526813ab97530903154363691dac09db80d250644d1c54108aa27660d89433550276e32fe02ecc222a86c09d98a8e6d76e1b222ddac0d4702109db869fc1676068841b7f12ff24b136d095f))) (b 105 (b 94 (c 7 8 [4,2,2,2,4] 0x14299a8186a415d02e163586d349cb3059ad56144d4b21b3d0748a6777fe02409e7570b34a0f39128564f02f961ed14f8d88af11349415c6f084a45bbff337700a6a27164053516453351ac1e4e45ff4a2c8a66a3583c9ddc229982c078b81e1245fe528613c1b49f2c3c6c07a0a7c014fafcf40c4d7881e1225510396b3cacf7c05d5acd4c3d1d8d13) (c 8 8 [4,2,2,2,3] 0x5d0b89e19d38e83ab88745c137926938e614a1c882b55364a7164269ea629c8544390ac269e3b565b93dc214a1d982e08aaaea11554a50c14a28f29a661ac9a9e751149acee60679acaff7f2685f9f0e22e7b96361eda4787a335f1fcbe3393d59566d250596773052da1650252168617d8ace011b06c9a2fca4f28a0dbf998781accc9c0d998f54c19ecafbf82fd5f987a33bf1d08f1993a681b48afbfcf886130b4f09)) (b 123 (b 134 (c 6 8 [4,2,2,2,4] 0x794c350bf53354f07888d619c4c3cdd04d9c0a4ec544f3525c962617564e0c44c648a31fd2670d27dfd7c332382a19e2e582b1e275fc1e878a8670f13011d) (c 8 12 [4,4,8,2,4] 0x29de413171d0542651271464406d58a1b70ee7e6b660a434a1b35f0a17527d98e827359e5a27259966421c895fd4499379ac4c3db42508825390ff42beda088e67f5f9100fa71705fb33da105e6441bf8baeef2286dcd3910f5326887d38a8e988ba430985653990159759a99e82eb30f00d353d0d6cc53153c82ab30f270e6620ad99a20a9e944b30f0d5f039a721bc8625d082ba277726c00a5d38bb52160f6a43dd18d151d47)) (c 8 12 [4,4,8,2,4] 0x2d4410a7684044b135b43c245dd2cea4f3112c4ed0b6a38170264b22621a86b77fe0084a1a05288252ac5d4cd5dc299aa189a534d817cf3d12c3c4d1c0c0a8586a879c8cd1c315501666e648805a0554e722620e6d6660f0e4f5b4337881fbb90d2c26327347b302a1a014ede43f1fc72c3b7388f21eda1674279b71e47459db80e44c403cff5402ca27e6db3a102c4e4103c34540c858ee66f28e0598ebf30c44176e7131ca63b0309255f))))) (b 138 (b 99 (c 8 8 [4,2,2,2,4] 0xa217e5d842d1f05c97018486db34f1d0fe3e1190c7f218a7fdb88d9717e0c243b8e91a417f1042d3cec6d134a42da085801a32cdb4c54102ca341145b7f594e75695a5d05ad816b26dc711ab21d96851411683adedaee2b5f406d4bb82a16868e20c762252ab4ee2e25f2c9403451cc8616149f41620ba54a0377390daba469485fb317cb27304b5be8f8ca3b9bd1c9e0453dcc65a50ee22061653e35840b0848320ff378b7e43bb68ee4272455127) (b 90 (c 7 8 [4,2,2,2,3] 0x239b584472cc054d2f84e88066d2cc763e00966ba0790c151ccc472f9461f2388eda3682b0a4801a4824018299d982e252eac9887331164b6129d1dc172fa31cc491184ba8768e02f0911b3095640c0299806920901f46b2398257d0c2c0be957c654d25c820cd3414244d598ec949d0489ca32f1737) (b 78 (c 7 8 [4,2,2,2,4] 0x12c22397c9a1651cb70eff8fd980781b088ebe8a6607c6bfc11a3144061b005730f1f238a2470db6b080da88f836dabe921446692391fc8c2f1d5fc05435f3c46621b8d92120f590b06c0dd2e7806460d80c3c5910842ad2cdfff8de412c97a882f33be85e0a12965fcb40d01a04da0b1137) (c 8 12 [4,4,8,2,4] 0x97bdff419b805528b4decc7c0b0681602e3a78a497373046d840501a4505948ddac0b1b8165366be0bcda0b37005db928b72f093703023c9b704b6e5e0285cdc179b65c0a12c27686e9e39896dc469681416123e6a0b47f52ed8484d09031fc0fcb85ac8920289eda2193c5e16e63380d676d01a069b9d407b61612be762cc16b209412d1d99681a2095241fe16b206083ce0fd6878bab20168db58402aa4bc0594415b4bf4108646015b4b2a24a00814430b735f47)))) (b 90 (b 150 (c 8 8 [4,2,2,2,4] 0xe600426356423564c23e2c91aee8f8ffe0043c611f17443052c80568d3b0a3999663b08608b98780601095f01e0959026cd2c5d3094205b3330b004fd0cdccbab21743c12175bc430533b3310043e4b8016f10e5effffe41dc6aa52e51805bc04f03fc2d077d3a19a3cb64339630149ac30192c6511027a630acee4ce1e319da99698a8c633f5a0825cd3384e172eb219851310087d212c8197897510eefa06224b8f37) (c 8 8 [4,2,2,2,4] 0x1656609eccdc0082ecc2fb18dc00a8c435f192e98eceb404c86c61eb36d064771982c9c776306dce54bbaeaca3c1823b78783787a3b18620c43dd456c1847b68c75bce668f660172c25e591f665e028cf5a59b6a380dbbacd5cde4e08fd7b66f02999ba686099b7d84be11c9a5f610f1540f0c72c318fc525c7c83015908405e7df8042f5f87ca101470054250c7bad987d0308883328ca6773fe258ed066597db01355df08c3d04044c56626efe0832670f053709)) (b 134 (c 8 12 [4,4,8,2,4] 0x9575feda35590263e0166a4e1a8ad2d02218ffad9fcd02216d699b38962dcfa5c2c7d6401bb88e3e4b8ca63018463c6b59273729c59004fe97baffef719346d185fe7f9f1ae5edc7d853c1c4ec3b7f268f8e16d1dac871269d80271e1035b88f86b2aff6093dc89b199208f27349a470ae67730d81f45336d610f05e71319871483008f8ee1707f6c9a06fdf9a3b85816e24d832700483593181b8595edc577727c0585b405a5964085455d842f1986e09d34cddc27dc84211334b0335b32cc6e471664f06068946e61802008bffd080b1f61cf80fe70ce1ec23705a70664f6111c9406f499d642d02e5cddac61418e6510b0df0ecdb4590163e1e1ffa40f0b373b5f) (b 98 (c 7 8 [4,2,2,2,4] 0x610441981d98119b1f3701da3acb2c7c2dd647c51610aa5a06518bc4e23670602d6423efbfda2dec22a8b75d59309980b01805ae9993ac819aeacb0a386147aa8c2112505a118f1fc11775927374f) (c 8 12 [4,4,8,2,4] 0x2b98cdc25ac81b599b1f07763595f04cb209b09ce4300c712d13630f17c0b590b811f8d1ae86121878ae18ac8af95ff9e322f81605907fac8bf5a2d17db58ecc5173805270144bad168f9b8770f610772d21d986e0b4df47ce1ec69a20c736d0a2da0f255f05a4a16939b81cc663e41ad0f04e1edac2015a716d19297451aeb087602d77b48d15a66bb4e3e1d9b49d644107c835a05ab50cb35b0ec3b56f683e05d1d3ac8777159934b4059397c765d6d634f)))))) (b 129 (b 95 (c 8 12 [4,4,8,2,4] 0xfe4a130fe4a13c5ff1dff046e7fcb300e4a562adb8ec14155ac32198198ecc7d2dc1474842388e56076329a1382529ff244f9d0562a064bece0cb327aaa98de13c8457598ac9e3fc1a3db8cd114b003a682e2a94117f3b1f1460a1570c1b61c9d4f1d211dbe966520a9558a12a48aa3a08e1c8f5541d997af847270bf96471fcce1327830aabe2fc78071388ab848275f04a676618c7d520899c1125279b87184461d014595984eaf5aa60c83ea622634f71) (b 90 (c 7 8 [4,2,2,2,4] 0x97117888ab090e2b29f3a479024b205fc2595d4c27b371590bc2f8c89dc4460c60888716719ac8fe378445e1bd66041c0465d5c666f718f870deed2f12f6e3325e58acdb182ae0a1219c5433571bc26056341107d98f87186aa9d0b97d9d5912e6f578f4f21) (c 8 8 [4,2,2,2,4] 0x258277100e4e76b203f3a0e7106407273b112ccb34d324ac0fc698d3c840b938b22c8b8052b5990818221654c21b7368180559075f05bc7819082fe5b249d641901c9c4454bc1198e1c8741ac82b632109c7fc91100ab221eccc642109c4455c109dc441dde88441cb9bc463c251d58d653c6308a0c9e0896507b620d641464fc028a20d028df1afe0700ec651716d0143bc6b880afe058320a0eb2148343bd593c77530ac9f6e062f4ac6f0155ecd446b1dc0a4a0900a9a4f19072161))) (b 99 (b 138 (c 8 12 [4,4,8,2,3] 0xfc770542c8a16a661e0416c0adc3f157f83f0fc73a639b42dc371cfc52e3a9875a7177b0b77b4ee39470e4e9030e3eba3d9f4529dc9d8454858ad07453ea98b23e0c912ff6985b78c7e3153f2cc599660eeea609634ba7d1f2d4701644823d24385eda29746f22454fc230a87cb4ec1cec80d5721e481d098913ca28120764091151ea416a2e4f78665d228a62d991845c23e0813b66fab32444a9e58af483a13a295d29ff970b3335d0eb789e2a5bb7c2ab32d4d28c0b855f4a3d92cea455a48ab8145c9b73f21) (b 150 (c 8 8 [4,2,2,2,4] 0xf81128cb57f1cbaff63ce9ec59e697b8e0073599b7e68fae85961168fa2d032fcda2d3f2b452c6974fa5a568cdbc7d1c57049566607f349b4e2ad5df219ce80e25391d1720933665dc3300f9abec28a268861f731dcbf72114b43e3932ead5ecc84b3039a55d74b5872e9144b2eeae2d8089ae1e3c337b6102c957c3081d61772e99b78ee1f8957c3eaf8f81909bb9641972ddc968cb5c4390f8242e82507561f593b) (c 8 12 [4,4,8,2,4] 0x4e998de1183057072709d1dec0f8ee3aae6f02a0ebf0e20c20edc76bb363e13abaae3a048773b2b41e0c0672c84763b83c3af857076ea2b06090baaef756b211ead3200c74042a76e67565fcb0423b031dc923d8b4cd1d340fce9744ed59091c2d059740ed185d9dab77710bb56761216b03fd9e1f0108a7fe5c5aeeae3a0e396ee0385afc3928475711ccc710324d2bdf8cb56424709012277104357b70ba4ede29bba3c18145c4e42d337715a45fe1747c9dbc0ee68133f0fcabfc4ae23ebbc1dcd215f87b3))) (b 105 (b 94 (c 7 8 [4,2,2,2,3] 0x14a732b8b3fd4c2a2989dc53c03ab8598d07b25053377378de03ac94e7121a31bc1299bd853775927ab13c6fa6ccd060ccb43329635653edc7c255b84fb687e1f2d8d5737d98e6250483359169464235efdb85a126cc85440387ca3030154484a31f8fa8d1f2d232b) (c 8 12 [4,4,8,2,4] 0x86dc64909582d668b2bb3a7114ebe0c9549d73b7214f0423a6f0160ebf0e3a86bfc115f1bd6eba04c05a78d7fb79036efe2ad6e6659b58f60c9f81d13bbb887d5c40adc7cac4f0becc4f59ed846b3730b4f65903e665636844e49d7c1e0c09c443797d9c18111688425075f8701fc99d21cfe0f83c08998f169790e25225745d0bb690e5d2dd4e4a0e5e85fde64ee96e7f024256920276e3e07dac56fe63aad6659af93a3e0e5585fab2500e32cfabd985f5187d8fff3e4e9acd157074f05ba2bd15c0767c102e4792560f8be6095a495611995825673bb49d534f450aa0fcea9a1c2bc11d332109)) (b 123 (c 8 12 [4,4,8,2,4] 0x647e1d05058651b4e93a564e8ed3d0eba2cce63a28c746f075dc9dc4538bc7405978ee3a2d27532cccbdb11f0e2f73156ce4ebe2f81676065fcfcb702d2c744e93d1e064459eb411838296844a34163321ff6f00b4f113b0d68107b75d1f831d40be30660a5a0ec8d7416929745d83031745d071bc5d2b0b0b4b30fae9993a38035313807715f2dc3b23017b60ed3e7c4574b33880cb3389388f715f047be06c1c6438c1a753cca3e5a102dd65212f83e9602974ccd96d946d92d17c141c2b0b1d09) (c 8 12 [4,4,8,2,4] 0x165e2e088c77b0b270ec45331f0228f88b98162e922288a4205cda0b2f830921c0304507db1c43e072d0e28b3e2201cb48619eadec144ea289d01f1eac9f717b0b09274121fc389d2b0661c1443a285a4928214f0e6970e0fc1e0c75490840b044b47105278426d038e2179f46750921c0a8b61d242883216178883c18a2278bc4430c525e87450b095f05a3e3681f5d55cd0652b49106be125e1290e922b86da8adf1ffc8bfc249489f720bd7c9aafb20ba0f2e0c39725459fa909210a7462b94db45bd185246bba9969564d214703b3))))))))))))
end OMA.W315RedEndpoint121H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1.H3 :=
  OMA.W315RedEndpoint121H3.closed_to_H1
    OMA.W315RedEndpoint121H3.init_r_bits
    OMA.W315RedEndpoint121H3.init_b_bits
    OMA.W315RedEndpoint121H3.main_closed
