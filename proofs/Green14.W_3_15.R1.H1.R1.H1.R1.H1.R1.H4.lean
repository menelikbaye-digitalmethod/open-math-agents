import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H1.R1.H4`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
closing the entire 228k-split H4 case directly without needing a further reduction, verified
by `decide +kernel`.
-/

namespace OMA.W315R1H1R1H1R1H1R1H4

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

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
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

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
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
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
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
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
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
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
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
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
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
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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

private def force15 (M d b : Nat) : Nat :=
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

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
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
  | n + 1, s => advance M n (step M s)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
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
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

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
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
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

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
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
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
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
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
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
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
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
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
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

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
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
      let p := Nat.land (Nat.shiftRight code 1) 255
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
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

private lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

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



private def rootR : Nat :=
  Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 120) (Nat.shiftLeft 1 217))

private def rootB : Nat :=
  Nat.lor (Nat.shiftLeft 1 91)
    (Nat.lor (Nat.shiftLeft 1 93)
      (Nat.lor (Nat.shiftLeft 1 95) (Nat.shiftLeft (low 11) 109)))

private lemma bit_shl_one {p x : Nat} (hx : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp hx
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega

private lemma bit_shl_low {k s x : Nat} (hx : Bit (Nat.shiftLeft (low k) s) x) : s ≤ x ∧ x < s + k := by
  obtain ⟨hle, hb⟩ := bit_up.mp hx
  have hlt := bit_low.mp hb
  omega

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma closed_to_case (hclosed : ClosedState 218 (rootR, rootB)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro c h108 h120 h217 hgap hcol
  rcases hcol with ⟨h91, h93, h95⟩
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h1 | hrest
    · rw [bit_shl_one h1]; exact h108
    · rcases bit_or.mp hrest with h2 | h3
      · rw [bit_shl_one h2]; exact h120
      · rw [bit_shl_one h3]; exact h217
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with h1 | hrest
    · rw [bit_shl_one h1]; exact h91
    · rcases bit_or.mp hrest with h2 | hrest
      · rw [bit_shl_one h2]; exact h93
      · rcases bit_or.mp hrest with h3 | h4
        · rw [bit_shl_one h3]; exact h95
        · have h := bit_shl_low h4
          exact hgap x (by omega) (by omega)

private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 107
   (br 103
    (br 126
     (chk 9 4 2 2 5 17 0x04361f1b11766bec8d91746d0a2529ac0c9f4351711a3cc74f94153a4cd351c44a4f93ca0a9d5583e8d64bcbc2365b2ad0aa326a21a7d7c84594a2287548a940c40c649794951881a8c36c164a809f414e41cce2e13351d2e06f552b0c5cde668a2e13ecd2360623653bcc47de687a1c22c9f4f5e72f1f7173347d8fb65a364f95624cab45a566a116548ba850774f956958888d24a83a7d1709329c9f92c0c24b0f8daae0a11f495e6559117d846d16f3222fb30e6aa912f255f622d5717111439354452a29f2582c0d4ab927a9292a254558992ace6254459439792b3f49907170a997ca5f654d3b252fb50d96519253ec9526425f354aaa429c999ea4af979abc3e676324a52930545ca4a2f4b8d8f909fca64a274a56184ec94a525426b6392ca6a64963a434894dc958bc6c8b9a33b87905444f907d92b24b90799485b194797c81bcca40c960a9d092be5114750aa9027d471744420d471d4291f4d42ea6a6514b8ea7a949e53a99089669114392582841a240f31d1c9f5252525ee3a6551a942665220e195532545df22e4a54960a88a560605b54a4cd2e7f1d24a98c9c93852e7f2927f1d4d64a1bc4492aa598c6c24ea4a8d4b1909d6584fe0a9d13a4fa54a52655e27e363443e94b5f24e8351c7c27ca52563605293e839dc9c4749f9ac6d4623b6545cdde6b3 (by decide +kernel))
     (br 134
      (br 129
       (chk 8 3 3 2 5 14 0x04647f4ad6661c1c4c9629a89d61c6c0fa9d4953e1667f4a84f4654e4b8872548dd65572c49d9ab2ccba6a9d9a22c4f23245aa76b1255254d636a307bcad3d4d454ccc2baf795a4e4f666275634d1ea5aa6b39658c3132b32a28b0cd37844a164645a9c54ee653e46a305391eb522f0f358d89aad44cb34479a2a32a2b192c7442962519321f49f29ca32c446e4622e76958cb22e669faa47b892b0c9fb084793e7d58c9c7b8f72c53d8e99a5ccd56a19a5c96b2713e5c9273524a4bacaa907d544fe9a9524bac52b11037a469d0fa9f255664583ea54c324c95a6aa726a8b8892727e95c951b2c51e1633d2468faa28d09d2c67a9293916240cf56a1517ace491cf54f2709d599595a96254cc322d73356595109d65c9d1f2c4539869291735059dce367ace54705 (by decide +kernel))
       (chk 9 5 4 2 6 18 0x02a29593c44ae91d5aa4af70b58ec3c83892ae5264750f16a92a0a2a5f29aa1ecb44492a0a88a2f075988ba0a97c3d872b04cc75117b8b13e47909d13ac355847a7488a55625c87723c8b4756a23ab12e4b595bdd1f6582d5971183a2f330a924e4dd953a22d974dc558a927d468f5a9479282a666478a992aad379a8ad93d266a6ab162ac96ac3152214899aacc9790a9299a4ca6e1e54ca98aca161eab13a2052a13e3d9568541ca79389f2545650b0f9a90f21536b310a459621bd272b287cd53a2749f23d6ac3095a89369aa0ea3828b31bc204b159854b1f2b558c32cd330f8b8b3096ad3654d66e2648b2a55695196194812543da7c8b519374d566b51561966e9ab0e231b2ae2a499157a8d6c8e9622a532b314ec5b0e362665e15e3fa34990aa494fe9515e9723ec3a4e9aa4a9d1275453153a667965849d2a5493a215624caccb096a589274648d6584c96327465660d18dad552a32361f46551a56c33024ed6257a9e152a3998a961a6e0f230af4ca0e058a65567330e364d65e21e99c1ccb15e99c95f22bcb12e424b639ba5e9f95e2a49b8da5415e41a7f35b184fbdc7ba5d86b5099215625c89b136b12e52a2a29eaa44fa5f355acce2226ecb057aae2e26b599789b9b8a8d668e5469f1b0cb4bccc10e4dc6cfe1372f4ccfe46fb (by decide +kernel))
      )
      (br 122
       (chk 8 3 2 3 5 16 0x0829ff230fe27a8fca5052971d5a9864ed170313528e4695859a573550c8b09aa745abdd299d8811435a9c47f1ee9623b4f0c39a8b5a1c5d16a31165881ae7e4fe571d1352d4d71761a3e060fe30ccd2bcb14dc8c4d5631d8791740c30c7f8ba1f3526c162a1c0e2e8f7dc9445df62570f14d4d62efb4c9472f1295189f0954dbed6222c8ba0622ca52c6568d08b90a6d864852b296a8c5c4dc8d5e092ca4f72b48c9d8af0ff3b9185367b2595c9c495299592b30e469b59c1c13b05475195a84156a9a95e10b0558c3c48c9392a670745449d6a20ef74cd2713b0f58c852a12b91c1d3e20487a3a4844b9471da191d8c892a7b054a51d93ad48793514727918959089d1de328e83cc8d1d4fac6064045563a9488327e4627d2149d233f89492923a7633031294ed2393c1c50d2503e9acacfe939359189d24c998ec3d66cb (by decide +kernel))
       (br 138
        (chk 8 4 3 3 6 15 0x0029d172b65c3c598822bd1b5389acad16f322f0711668a6c1744ac3cb130d424ad728ba0e8d1161952b79a5e88a4a68a322a4414646d28434b441d642b9a694d13e97b24254d2b121e9a887cad073fc144a8b954a6b119e8a341d2f09527e5628e2eb11625dd2f3884fcff3d93c145764a133b1a369faa67b113e88d93d79c0445d21cea1f311112a5732b3463a05ccd4a68cbcc27a8ccd572958faa925517252a6a62256570746ad42e526418af12a43c6d662cc4ae7e8ec849545841c0420d5e4b84f98d1646a84466929292746566405527d08dc948b59a54ba11622c54cae3a2a51ab90fe9591a3ec9f24eb38da848794b8d9172509320cce4591b0708db0d2550a6c26d662cd1625e8b26d527d083a5f1ba6b450a1fc54a5c9f10782a2c4596232556954784d90232967011e641d258b9f445e36d107d59a5546a5 (by decide +kernel))
        (br 130
         (br 129
          (chk 8 4 3 2 5 14 0x08bd3c48e9e2cda33f12b3d2d60ee71c5ac645c519634b32e9f3511e8d9960fe5bc88d94cab329ca35469e5a48e9fe7a2d6b523ab5a36a568d0c11e32b2d6ba791b5ae7a68c9c22d3a51ce21114bddc5392f1d5a82971b3dddc494a790be48d94a49c75662cd621970f3dd4f51c8dae45a9865c8a3c6c9d58cf66a4f4b92d446e7a4f64ab313d9294e9311e5392e4fb2c4d4932b2b59fd3ac39393d48c61c6c4e4fa112b5284b19e89522c9f5cb2d1b2b05b29c9720c1ec8327e4ea1acde613a5891aa714e4bad414e6593c959616a89345471f (by decide +kernel))
          (chk 9 4 3 2 6 17 0x04844fc5aa3b2179cbc146b5359366184dbcd66559972309aa7a53cb68ea434b798f365c9d0f0fe4da4e26cff0acd856a4acf4a9cb5a214a87d0c9590c6c1a4ab272ff8dc5c1969b475e60d127e7cc7696b5bce4e50c598389453e589864de87352872113653e4e4a8a89fc9b68a929086266ec32965866e9f9abce364d44fea73d484d113650d66cb87a2e53c5893e388852bca34da3a4d69eb345c1c49bb1a3ad191c9455c57cb44d8f73f49de614655936d126a135a9a161eb30a32be6aa7a7e9f8d8a9a752d09acf61eb33e48d27d971f04b6db1b187234d9294b6865b42cd635b56a26d874329691a872790807ba5c9e4af37c9274947d13e9392b2d08db0e5a8d6882548d518ff9ca871b8bc1c3d9162a67b46d6646c9743d964f58622d4b21ea5ac68dacc578a1a48b35cb2c87aacc31ff1d388658a5c5d871b12d5789bb0d2f8dbcc6567a2ccc38887b27a950c3aca75970f29e2d67a16252accab27c93928f34b5a2f79a8b322cc31423e93e2cd1620e4295f43cf637acc59a2d3a2154b2520e798929ed673d0b69fc3e93a38abe4a2bd4e45a541f50a4ab4536344a72d45ca2cb6c6c3191eab0f348cfa9e93a29d62116955c90f3cc55c8d6acb20e0ab7fc6d0768a2e87b0d1a15ea753cafad32509f345729313e3d95527ab526a9eabea3ad72514ad107b57a9de68793d04ed367b253460eb311159aac7b90f5384acf56a20451f02b5a7451d355ad62a9a5483a7e4acb11b43d079eb0e4f2b (by decide +kernel))
         )
         (br 142
          (chk 9 4 3 3 6 17 0x1031819985d57303aacac43d7259cc51914e8bc04349622475d324b143d3a32f0350933251fe87a7e8ba062421871b9eaa42d2899e846bcd4346d730345c978a91a4899ec46564845188f4a53f8d932a908b54846db44fd17b9a57358da72112a3a1c0c9092126b1b59a0627a44b2c9954c3e6225650e06cb1352467d2eaa6aa491ac54381bcc549129f87d1164491ea98188923e57118c8b309979cd499cac2c4f79a87bcfc8f54888972a94d4a12667a32ca30da4fe6a8f22c8891ea98c91148d3595c0c54a6a8189ab2e330f9290350c318f74f9664584f676f7819954f64215eaaa7a459fbcc7ba4e1064cbdd3d81a2e9fc9479a429fa2f2f051d475523d52a18ab2ce7e8b94390c6e020f69092e46921819fef308d94745a3606a368ad4225664b859ced063450129d254989746d2d4589347c5c9432a607312064b9265790359895bdd2f45c64d1121b688324c9722eeb010a981a6a163038c9a21270395c94ba2aa25d5546e0688ae45cc7c4ac8927d865388d2a55629ca6c0d664ccff4d830e6a5494f0379cc4664fe21ea19a895bdc459f552285372509711a8b5c936112b31feab26e370142880accd1206689fc080a2e36774bda2202b33eaa40a790c6d0f4ad25405863dd669b4c9354fccd444ff09a89395aa5e6f745c4b8930da5b5c99a6196303478a90b5235070308988a2e81c644f89f90a2e236a1ad60659c042a60245d038c9014dc94a5a4e45a362f74f27298a4aa1d2d1f81b4546a5 (by decide +kernel))
          (chk 9 4 4 2 6 16 0x0a92ca97b2426721127a5a6645cae0e8d9071036d3241f64e548b1a1a96074d06553d2b8196d09d4fa952f8ccd4095d469aa9838b2d461e8184ed4b4d8c9632068089987a9479ae66a43d030b3254fe9d98c8c4feda4ec479475727b3f27e9dc6451c7e06263350b14aaa5192661e2065994b1913b5991b5191e4594d52aa41174d295532b83ca45294e19532839294d4994aa5e2bcc32ad622332311f9a89da0d4ba691b52e530351c5c2a57238a3222e59cfd0321e5892b2b464fa0ab211b42a53f7b9f48b963819f695a941755226aa52a642b9a684088469161549f4548952eae5199ec44918ff1f641de67fb2448e4e4dac6429783cd2b21093ad60eb31630394857c1c2cca383c7c4ce0f0f7c87b5442655e59a6cb98885365288ad63227b210b5ca4fb8dc0c484b38dc3c16a59c6e63172e405aab649025a9324ac1d10b6d2553d5cc442e6220715ad6a88c0d47199a90740cb116a2cc3ec0d620b181c9c9b52d345ca5735052c1d3f4d56643e5630a95cd51981c8c5c893cfd23598fb4cc83c9c59c3e5643c4eec69fa4ef31724fd2afb9093f14f41a2c9f926fb13d5992645cac2e53e589673b81c44838af3dc8da57072570f5981ed66519fc51c660729087cad4fa68fb4ac58947433f8fb4ad4f28e6a23c2c606a38ca4f1792b34808fb2652b4d44ac444467af945d5e1429f588fb0957d9ed720a4bcd2383d3c2944ae9b07798f348e232545d672d (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 97
     (br 90
      (br 134
       (chk 8 3 3 2 6 16 0x02ce364d44d3f24a45891a8e369f93329e4fc6d2f4fdee32d1b2672f27f2323e1e46c7f13251a4aa957c4fcd654cbe271d0fe4966e93a7e43c11e7f9cd3d272db370f72f0ff3f8d81fcf7274dd3f4952f8985ae367f25f5b95843d962ce367f56e464ad2383c149587f11eb111e829630f8d91b2665e32e2051547c6d2f247135193f83c5c226871370303dbdc92970f68b082a5d0a2a5354c8f65f9f93727f130a326df69bc6c26e7f2311b9fcac1ef4f51c9d173f8a322c1fa6c4167e939337ba5e5e48d0320e97a372b4f84b947070979fc4c21e7f0312b448f71b22683a2d1f11 (by decide +kernel))
       (br 139
        (chk 8 4 3 2 6 15 0x01468948d3116f81a1e14b5d888fb11f03052edf03a6c6cee2c488854a96da7d1131c51659a74ca252a513a59e0c9fd1e320e651bed5b2471b8391b95c94908519636d4c5218d89923d21107a688152ac4a6a82a39290f46e5ef5103358226a548cb392d2cfe44eb6166ad9fe3683a570508f878f344499c1c79a3516027df74d939173f3f882a2c79a5e8710a7f10542a7c45a0a3fa3e364cc8090799a2c94907152409f69a22d072251b1b51c542963298881a4ea1a6701166a6c65e640d13929595451343e5e95887d0d3725ea1a6f014942daa990a5e9acc47fcae371d (by decide +kernel))
        (br 89
         (chk 8 3 2 3 7 14 0x043e7b1b4552544c3dc40932cb1ef1b8187f3de1e1964ccf52b466271d1363dd3e1fca103f4944a61e95a267b3fa7412e7fafc9d960e33520687a369b49d330507f4da4e21c9b81a2a112494fe4f53f27082439274fc6e024f4358fe93c165614b0345481c75298c88912f3d07f4a67b274652b89bcc27f2579891bdc7bc9d434ae0b07083a0a8ecfd0f49c9f4d57211341d164c88b4da073f49c918cb4acff0f1ee81a7e4a0bf3f43c9f091cfc9f7ba2687c763311 (by decide +kernel))
         (chk 9 4 2 2 6 16 0x04be370513f8da5646e3b0f26246c8da8d2f4da32ff23b1326a44a564053626b158cbcc9289b7f8529fe9b50e0b0722a14a7f5c87f26e4a43c83a1f3d62a6b1127a7a899c3d0744e4a4fe2a11b90b2490bd440cd44592f22e3622e421163fc6e7f157f89788b908fb44c7f9f93f1bc7f95c54405135287f4062a12137a7f4d83c95e60ba4085d9fa6a95cf43ce7e27f1b7d9214f52f95c544d92f5185f41d1644cfe9389b13287087b1a2e1f258894b4cc49646f72220c701ada2af30a591c3c266631b2228d97510271266021fea7a1e4cc6d2f9891b50d2f1c4997ac848ca2622c9b1fe364c8b9c4de73f0889e73f223331564dc6dff2b8eaa446e6a5349d9291920e12b3ed35295291b9fc95e612b8dcd448d962aa9eca4991474d8dbd5fe5341ed2e478a69748d48d461a5373d132605361534d528fb3cd1f258884dbdd2724b1b152afc4c8dcac7ba5c136cb9e93d49e564ae3217e4b4d16d4669a92a722aeff53e373111b52c8c0f69b1628f9294b4ac9726de623e364ad1b89cfe3a48d3712362c6d3f0fe0995056ba6a7e919fe7b2b13f62a4f132fe959351ee7e2927b9429b5283f8de9b13f7b8fe7791c960b031352961464c9ac7ba6d2b92a37038e8a1086909317bc6c2963691a8dfe10352c9440d722964a4d49b25e031d29a4d52b8e92f197984bbcc79a2c3ec9b9aa571b8a8f32376d315270a3918f348e4b3512392c0c4fcd63f83fbce4e14a8a9fe372b8287fa2a97b144f66e5ccac14b3748e0610391d049ac75ee3de4f250ba46b0a102a525cfb1988851c95410c92664248656ff1eb231414ad4f49e4a18a8b8ac441ad2795c160e9f (by decide +kernel))
        )
       )
      )
      (br 122
       (br 139
        (chk 8 4 3 3 5 15 0x06750c0a5a5b1df63eca52c6068f0a5a589d07f47a95f6a314e297354387dcd498a869bc764209f4dd4a7f2ac9b844dbd5b9aa9e0a071908b343cd41f43ea347143aa452843a3479539fd3211aa7284a8a06b30ee59a656227f05116ab14e25b4f3fa9429502b14796f0a91fca7a7cc414f4d7dcdd354cc02ca54d4ff5b29e1167f4cdff4351c6ca7a2a46d4a265435994b29c7dc5421636b34384310296a8694a6a0e666a551bf4296de13f31296369f8a8beca8caca48a798c6c24d4a47a2e1f2f09fc0c48446ac4d6c77d9164ce561625716643c8e3707 (by decide +kernel))
        (chk 9 3 4 3 6 17 0x081a6b1b2570716626af74fd530f20e519329fc343247ea945594b291a2991014c8d155a533d3c88ca2a878d18dd352926418f4d4a4f2a70fd32e9a94932a9978294c998826d524f94f3540d331b11214f98c6e06cb7b8a925a468a57e8a92953f1b31c9194b2529ec8e3703518afc1d2f13697a642665e27b5b29e3626597350e2296721069d1f533299081e52991b2c215531b08554c1c9958bfc4694e639014dc4c8d6a797846cf2a79e84c9972f548a72a422c4cceeab0abadaa53253c6ccb90896a6650e367eaa434e5e9c94f8dc8499b1d460974caa5622aca548c4d9359193526b01435332f26b252424be1acb04ccc66a2d74f26b2f2cc9f86c6dee146fd29f2509f54962cb1fa2c64b2b1fe4c5392ce9e2574d296b3a3c6c27c29d3295d3e4a24a9d658d34d637232464d67aa591e7e846a9d6d2a33d8d85b48caf87f919532558cfe0650454bdcb11628f09b2ce06fd22aa689b91cbc5993148e1a4ce0655450e7aa92c642cb14e5289194aa9cd55214aa9588a9262ab2a6a72964262d4f50d5359c6e1f1d0ff50e5e27d4b4fc4b9255394628d3e59bde469588b1294d5a24f9627f10a4fa9c529214d52526b3729da286842a953ef72ce3614f449624d52b529671b052c6e9b370a76995f4781e536589667f13621c63698b6a74de373f06d3f93e4d49e9a6858d89f5180fe79af98b3d4a59723818479970309fa6e9a9fd4a1a24291ea545c6c29da245cac5381694ccf54e8568c8c4d824b3d4e9fd9609aab29d3f87f4d88753a14998dace1e12697136c743c92b4c7bc6c27d36629a72311649d0e0f05 (by decide +kernel))
       )
       (br 82
        (br 126
         (chk 9 4 2 4 5 15 0x024a4ce025cc0c6394723b3f81bcc29cb995846a9cb981bfc49485a791d2ec5c988b0c5d0392be48c8ee1f27d1dd0a9f28251c9fd7c1333181dccb89394088554c6445525504bb2b8e91d1274968e4e53f8eb1cb323b2b7982ed7cf32f2990f3988758389325d7b4e47f95b1452d472da85f20f9bcb1422ca73ceee9f96647c662220e50c94c5465330a3bcc42c1ca14594e4f0b9526669588b31e5aff1f262a021068b4ea3c8084ecfc5ca0262d2e72959fe2f130d346d4b12b69a964f23d0f458969f42e4cb311293ea9240c6445a264dc0435926539372563842ae4af8ffa5a1e37a2c314219f4ba9726d521f43ee3295a0e3b9744588b479ad3f2f1162bb4f10334ce4daa4889cfcadc5d2741df25bd3e44d0712b898d325e0e4ae1ef914f92a570312b47a7d8a25c59c4c17e56838b096e269313989a564952b8194f8d93ea75089ccad2f4944549d95a0e14428d6e4a49492ce52f0ed2453d5b92cd57305206636924a5524087f7c93e3ec0b60e5f14f14e2e839071e5f325052b6a6283c4d8a4a447c5c22b49a6a22496527d1298194b3ee2e658c82063b030ea27e663ee5e0a7412828192a73171f681937358084bcb71341cfb2662988b1fcca0a7dc6968b46da617d257d9571724a93a662671d98c0c49517348c21149d32cd572a3 (by decide +kernel))
         (br 142
          (chk 9 4 3 2 7 16 0x008e2a5124bee6b925e4bd464dca1cbc828545167f2a497b6cfde6d11fe3fc8f5c899688ff414b144c82a26d111a9a9a6548894cd1625d3eb979826dff559787b88cac46a6e3f9172ae9c9f33f50d3790852d2b7fb1c45aca7ccfe264fd214dc4fe97030a19fc4dee01fd6cb929dfe5961f211a23b9122255247c4c54a42157412866af78d9350d6a950c4d9a654a6453c6c8d9530f26a87bde5e24254bfc8da724e4cb0304ccd52129aa97f8f37c92381a249ba6c25c8d2a49b81a5ed151cc45e532c2899cac368a33c906ba0834f16969cadf240895de55244488bdc6469e57c2d9a7919f88da149928e47034d840d3654b224187881aa5352061ee6d4d4fe43d534f1694ce0691cad7210543d033dd0b2720689b4c1bc8f8188f31c8b87a6d4210f34c7f4cc4c26e45a6682266a305102a368c9458a26306c7296a740c93a5ef74cde610b1323c7bd341edeeab26aa1a66f388891bfc47a5f1313748dff353449cc5cb5a964ea464dc0d47191318b8175524da9f334de9a147370ff1749d3256ca687fb453353116938d126537212b248d33350a33594b45a27179791303f54a872114f98a4f03051aa543a68a31fc8b4c8ab4dd1f178d81e69651c5d3514e99bdc4cc9b7b9324793345d2351c0e4b01 (by decide +kernel))
          (br 138
           (chk 9 4 2 3 5 16 0x0405319a94d90bfd1717228d217d8538093549d2b4b63228c53e9b2712f6288f27c8b5ccac5848e44c4cb0912284897dcc427e9a9a9ff192488d49c8988b27e56c5127a4a5e0be45a8caccbe6a143a6a2643012b29a935b0cc497843a3a67192e94d09a8d0fba7912b926a7fc6450cc50af313f7f94b214f23ed62166f323e2611342b444fde6b327e0a112ff27c3e9124dd3e50d1640c5c89b45471b14d979462674d9089727c4fcd6c72cc8993e97cac948fb266b949c3ea8e9b2179895b1c2932b37a2cb327c62a26959ae0a1f6c74cd1b34c468a7beda6a18d38da66a38bc1c13fb6a4f2128e9a15f4b4d7079783ec1e52534478ca95bed0f1264193e47c1e2e919131172d94726d4faea5a93bcc26cfaa37cc9432a5a28cc727f2687854c3c8b27d2f9592d25b6d8392b4852f1169089f64df67ca8d8a0d35d4fab10f34f96350e7ea7a1f214be4b11 (by decide +kernel))
           (chk 9 4 3 2 5 17 0x022e3211a22c9f4ec65eef30f74dd33798ad872f350c809f7398b9194de36a313b211751b521a6c445362223613f36d360e0db4d88bdc41d2b4593f2f05f46d167b92b3fc4de641d0f08b3e53b1347822f5d7c8b67d041df28ba2cd29d2447c9e547251215191941d2b25f13798ab232908faa312151a7dfe09f0ae3fc6c49cbc91ce5f61f6d305b1b838fb92a8c8f8b80fa44d123faa54647a5f1704fa8df697cd52b09f22d293e8f72188cb42da9968a924444d4fe55c6c69939525354dc5269f2d8d89f88bceb606d93bcc95a9f0308b27d4349d2b79a072126e5467e948679a94f2df3781890d3c9f7bc6c4dcae98a50d469e29d5168c5c26c9f7b95da7c8c10a7f5998e1fd16047c0cda909f4a14d83f9275d2765623da30f92857d27b0a567f18e45a56d308f20659ab75d18ae4459f23e52995b149391aa120622cb320659d24627ca249ba5e07f25d5bafbcc50d469bcbe5a48e521672d92b46262c6236532b252d312595a6c116d39f93f8985b67ed34a65648513518c728e4e097b449fada8e466b46c09f4d9173f49d437989b91862c8636f783891a644b6269184c9172d496a6d1063cb6260ff2d4dcb38d841da29ca8e474925e929499c89d93c5c41e4692ada2469ca8d8a1fd2f43e8693c8426e5e93a8609f7b8fea391cd60305 (by decide +kernel))
          )
         )
        )
        (br 98
         (br 124
          (chk 8 3 3 3 5 14 0x0409b4fd08993f0512795c5c877e87bc4de69d27a868fa10e21d171314dc0a623ec950d08727e8b929c60e163a686b43cc694c8443d161d52f13089a866390a6a868459bc8392bdd964a5271174992e21e99d7c752831745c4c3394b89a1dfa13f0716369b1192bdc9fc4de6a90416a23cc3cf70d322e5689a2ef31f691a2e7b8f354c9492a7a44c44da2da81226a97e8cb2247b23e1a1033f0d298c3cff0f789a0af34eaac44c329131748d275491e4f50720e8ba470d1f4fd1f68ba46ab4f898cf515094cf5527d152fd275fea3 (by decide +kernel))
          (chk 9 5 3 3 6 18 0x00fb8ba265ccb44f91683c5446ca79080bf0790cf48d88350e272d2428da5e51c555281889a5efd11e468da42cc41fa6d23e9e95c548912f485f6958fb8dc1e2e25a22e2a26ca383aa5037990d1964951383aa444d5281a9c5351354a8c9f91b244e9ee8da7e23290a0447842c65ee90c6ca37f88191240e631910a518fe549171579840c8487202545154053143bcc8f0be4481a5312faad1aa38bcd41fe5092e9fa47031fa47c5d024b43f8ea4552d7fb2c21e2efd136458fb1c50e49e26f3548733fccb23c9722c8bbf556087194e2a92740fa45d232d0ff81bf552755193114f79a7317079c0d399ea2aa746ca410e1a95a4221e6a25e8d8b8439ee8b79832c1c8914d45d0790a5e29a857b9e69f0d614d83a46697ba6c409299ea2645e5e534ba930cb3de9a94a5c10b2f698fe215ee464892463607f3de4a854d8974584bbed1941c1b50a9b2261e87548fb2271b4ac21d0a9b11e8d10e1ee43cf50d44c812350b23042a1df695a4315089a450229af746a5c819ed4e11234c344289797d264392f918585f692c5d358a85d4b92f21d12a908daa45ca24ba1f50a9f032c1c8954a2c8d518699237b9235184390a69205364592ea90ba96a32486564b6261ee9f23e1a8904f8761a8aa1e4b9464652b43d168d55c445092f48e1a20e819f4839127520646a0e44a74a125d1612b79c5497049c9e568dc1d234f81e646cb1c49311a8f1427b22a918f3468f650b4440d1e8aa469f53844a8c46a26972464b9129d22d5705 (by decide +kernel))
         )
         (br 78
          (chk 9 4 3 3 6 17 0x07b133314642a6831322696a628cbfc505198983ad54a9897c3c40926a0c4e7f256893f099aacc44fe2651c96060ea40a5e89d543dc96571d08754ca425f314fcb927c98bfe360ff43e6292a032f8ecd44960f17022e87b46271d92889c75174ca6ab308ec4eca0fe54e7e22ca728e8e47c4c10ef3a593e4794655c5c1bd6651c1e4a9abe4264a39a913929034cc754ac114812c444936ab15646a650a4c52326cea28c98bde6b1b16b8da7e8991b9ace42c44399926538854d48da653f7b83a932a934e272f1324fd515894647a5e4bda244e56272b114d65bdca32ad37258e82150f1b14e4f90e45cbc3f9168f07f1948544a4689a8c92c1e2e1ec8f17f1ec8f89bf47da2691a8c598992148f58947077cc34539fa257257991e34c3da6e0e284479970d06532e4648cdf250990df253e942b18184ad0d9f9047ea5c256d390c1c891eeab4584d8f63f14e2ee9589c3f1ece27e80b97ecf65667498974dc3ca19355c91346c4aebf0f45dfa5f1170ba1747ecb03f2ebccd20cb5f0891e45ca1a65af97454d97233d82e8fb25095c3c49471c2c4ebecb499fc9a88dd3ca7a57277992746ca7a1f2b0cb137e92748d1b839bd6632c434fa8521a7123c8da5e9f9fe26b257994c49e429aa468ba1a8909abccff9ecac46e4e1fb855cc1d3f05 (by decide +kernel))
          (chk 9 4 2 2 6 18 0x01352f6a5bfe5e26b5143d238da9d071ee2232b236d15391640cf323d3e24e0eb91463d91b369ee4991283a844994236888a0e9aae58e21e2a31124e7e7b256971961de37232568dc1e1ab10715983e47b3c8ca115064ad2e44d0f45c53c6d66d14c8a59fc45d0e4c65e1653586c5d21cab9f99c28ca0c4e4a8ca624d5fe4d443c962e466224963b1b077329134bd1b45cff2d9563fd2f37883be51187a3a21b134186727c873ea2d52083d1e4a51e2a8bbe497a2f35151409f29885b256b3898a72665e40d171a6f951c7453c154217c9ea5f35156519261672b4ba0f050f631c8b4ba5e25f2b8a8689572b49507829a5722228ca3a194ea86a0f6514224d175c87fa2286cbd1735886c45174c50e23a9715331285473522e22f010fb195481951143cd432a031d13e32a0f175c88ba1ca34c43e90f2912998a9b1d508c92e61b1512e5c8934554215b4ba2ab914ea19589f83c151afd (by decide +kernel))
         )
        )
       )
      )
     )
     (br 88
      (br 92
       (chk 8 4 3 3 5 18 0x00f61960e5290318d494863240c93255a61f747166930aa3688590c459b2524a40da612e40c9f529b6321f51a46e2f1d0c7a693e2548f27cfa0fb4d2551a8e825c956991e43b1c1e4c68ca7d5b15052a1c214fa935987d4a821d671b8b89d14e13e55c446f9284fcad3a5907d4965a07d92cae7a9529e29d0faa843d264fb2c31c9f6693af32ae4b210b32964a24e7a91c0c12a930934292a632ae4a53c341acab92a1b1793883a569321c3eacc852468187b59a7441d2537853e0f232bcfa07d3d90b074991b8ba55a62cc46d667f02aacd2366a7a4ec0e6a07b57903499f5172aca746c144b8da147351e690c7491a262c68d95a0f0563935475054f9071a67d45d2a0ad1a755a086995a46a1e5a2345ba489390a6a2b5358cb1c8ca7e2aff (by decide +kernel))
       (br 122
        (chk 8 4 2 3 5 14 0x01970f09dc94cb4fc0c15efb25c7da8e1a26c9729e060fe9b4d4531f4a75981fd434dab44d64a85096aa61a9a88d9fe06a3206cb439070a68ff0d3ea5b2710aa921b354f8f743d5723079518929268f2b49395ea37d8a4a4a9a8fefb2b4a78d89549c545271534d92a3a9aa1481a8d6645447c3d57170929328bc1c8ba4b2359823a7f4d50ab320e4fa8c26a8526d6645d46cd8d8668c6a326c66c8c23a8559936136b366c6e064344ed7163c3c1273b87acc9d92543c93cad2621b274ad1b4fc1c2ce8f0324e49e061fca74d61f2365c144184dc6d5614f1b5191b8191b41d9a1470740d8e4848d890cf5295493e81c8c2bb2d63c5596ff (by decide +kernel))
        (br 140
         (chk 6 3 2 1 5 11 0x013e9e9178e842a9d179ab34b50286fb43ab58e5ac5423b03454b35684850a9f23c4291a479374cca69669bd2c81ced4b1d14d3e8b324d423fd4e56c558e40d6af3 (by decide +kernel))
         (br 134
          (chk 9 3 3 2 5 16 0x03a9fc166c4d849b92a6acd2345593f7d8999ef0723c7b3ea549f89fe065e11e7d4f956b51f61062a2a52d4a8cb1fcfa534a6c456a2a49b5954d92857becb0ccd2504e995f6a39ac8c1a6499ecb348cca32ca32ad6b1d0fb44cfa1643a9f427265aaa6c24ccb27065beceb35668b324c0c6fb519660f31343d57272463dd9629df627755a8a6c4be2a8d568fb4448f2b444d076984d50e912927d7b889c9455a46fb5792f48e1ecb4abe45189559a0e1fca331cb3659256991321c44cf6a310f3990e9aa369b0959294ed39787f44c26cd39296b0707b4e87f12aaf5ab2c25596a70a73ea14136939f5965992a9924a5aa06538a88ef254be264954f0ff032971343a8e462cc8d8cb3fc1c32ca33e8cb31c0c599ee1967d23e069b24a40d2ad34f8899332d5584ec8d87b2cd327e4a84fe4b473f91b1309f8894647c0c26c49d964acacd392c1d270509ab252632483a2a569157cbec92a4713518952b48d55854c1c89a8d662148a8fa8eab5a717 (by decide +kernel))
          (br 86
           (chk 9 4 3 3 6 18 0x07cd552314b113fc59c4c93c5c3e6ca0ab274450b3d1560fa52bed3e43d664844fcee064a8b309b43c0c2767d8183ea6e0e9f2564633465c84b387fae94d90a7ec70fe93a544ad213f84aa867f93acca489f31c23ace4e16665bdca34d89b31da70746c4f8a1aa35f2523091b52cdcfe2cc9ba964e5063e26c931ec4d90ec99f84dd7c9f47d3f6984ec9e9b14f3e9fca7a9ca7c7e470318e0fa49d96b3166c73fc4de628d1b206f32063698e10a4aacc40e9695db4fb64d44a79114f9562145b52352a5483a4d92d311b5189f3f98e46d0f4849512ab364c9e2e3ed3f0f765c4c2d8879dc0d171f65389f5992d529560fb96a8cb32ad1363c9c1be061e649bdd233f94607d1d67e4ec0ca364a6df32505d2a94a08d538dec99594d0ff213fc7d9fec94f853bcc9fc4c49cfe51bec1223fc3ca3a1b2df232c958f33e6861e621dff43a4a343cc7cbed2347e5b2705392efb798972362264483d25211f5fed36383f92726cc23ebcd0f59883b4c8d49c1fc4fb4ca1a4ea352c941cd1a5196624a6d2928d16655a55a6c78bc54b28b34847cb2e2a24e63a3f111a6ff43c599a713aa9031238194b5d09b918639f5662d33d4a4da4fc65c0cc7081994feb3aebcc1932750c9381a26f992895a36b328c87d452734e2f1d (by decide +kernel))
           (br 74
            (chk 8 3 2 2 6 15 0x00ba09b81c1eda91b243ea0e27b27798f31fd1e1f50a2cd3512b79c9d8e13f270369bcaa06a88904fa7f16693881cf47d14ec2cd527c0c8c5787d4b4fef9149599f21e73d4b64f0765825b4991b1c8986f1f56618c2764b819181f5e6af06f1fe4a9383b2c4960e32c659267729e49527073e9ec6493a44c44c613267b23127073e864c949d8ba14214c71b4fa2563e4527d9ea65a60fa5a90346e2213ab51a63991b339f5e6c92723cd1b9284ec94b59587d43c96abdf22bc7f1253e888e147d9e93b8191b2c2c33d1a41bcaa349f596994d883b1c9cb2c049d8e0f2b3e5973d46c14214fa968a91f72d07dd7482cb5e68dcac659a63250596c1e921f4c915e64ad64a25a4949536069a151153a82cb07fc3d1b2bd96b59e8cb41c24a6c82cf51b15 (by decide +kernel))
            (chk 9 6 2 3 5 18 0x011aff8ea15350a8c1d2b5547b668354693557489b1c40d5d1b5f28d4c836c4c3fd1328cff4927a8d53883b362f050ff4153566883b1eaaa50b6bed0752c548ea421470523a7fcf40de9b36b2e068bad48e823d36f92049f0a391843d267f34d662432734d034fb2cfa12b34e0689bcc83a521a6b6d85f31514f4aca341da62147ccb64f050872cc4f8fe937991ea10c65489d1ec7ca3c7c87f90a160ac952851c8d03083acc83cad37299f681bcc8190379d0c27e0e8192b40c3cd4a81c860a8ec9c4fa061b4518deb30264da679193e49c0e0a9b21e4ee0626c9f28e4735123559665190379a0f170b2ae821c9f82bce9e166f3898b328e2e28c59c4e4610e6484996d2b79acd23a1881a7ca8a8214790d85515067e4869a2053b13e5791e51d360ef307993f0590cbc7984fbcc9328e061468798d671107f27c6f43d671793890bcc3d90509fd7e0e3da6ef3a695f23e5193758ea30591c0c1ee87c14f615448d463d93f0579acd367d6687993e91c0d171e6cb0817987b9181fe0f4d1370518d79c447db253e0a579847a6d0e4fb25523eccd8b9f56b25 (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 124
       (br 89
        (chk 9 3 3 3 5 19 0x049443a2ecd20e89a3e87892a1c8290ea79183ed0c37d3c1bc8b9e92596c15e64362e952068783fa4e7ecf52d45425527378839fd1f43c95e69189520687895a5a1e2ead0ad41da2888a7b4c81cd5439294e1a292c1492ab4de115a7a2c123af9ec6f81a4e578911bc8b63c942258e95a9c4ac44d1daf9ecfe18c3d9fc50a6e3e214892748b26cded17982b676889033de47250f34454b91a771f22a4955a2771f7ec4c4ee0a3464a40dfb070ad898ad91c3d0e14340e4afd06f45863a4e57c969695bcc4950a19dfb0713b3190ea311da8a2a18c87112959bdfa4ae1e4752593ab62ea521e8f8ad91869a2e2e23b231a696c5da21050cf5f32e061fa7920b4f638fd44d2e6f13640ca317e463792b4b8ad65c7c92a263e8ad65abde69913181a0e8b893c4c79c0c0b7139cc5c93c1d4a07ba3c4c5692a92bcc414fd5292b070a5c1e267992b1757843d04a4a6244ebaa514395c5e1e93045c952b379054563e49c0f34b63c7e2618c65a65257b92709991d0c4985b5393a474a7458a722ecd13ad195bf43267b1110d4a848d4e956689956b2e1eab22247c345ef2b0cd25aa568c9d1126a4bc55e629e3f63e7d25612b0565a9c99052d54fa4cab42b5964ec960629e7d34466a6c92a5681bf4334d1b289da0c958299152895b464b2783895d2c52d4649d3166bcc66a770334e2e9f (by decide +kernel))
        (br 85
         (br 101
          (chk 8 3 3 2 5 13 0x056c94a59a699cac5691558d5f1f08f86862a4a4f2670d1324a8a39d91b058f890b15250569bd614ee3f0d95bdc4ad8a23d2b868ad8e8c52b64a28c4ca4a63d2ca8cce3f1322a45666fb0ad4c9f60434b9bc37b1e660855698aa7264fb0fb629fa19e6a8ed0c5555a58d3d4d58a2a61a31c66cad0d21ccc3ba7a95a6713af82867953b1462a2a4c93d8eab50d91c3c224957e99a31d5a2b5320cd2c6bccf53587cac87a571315150e1f235393b43d234b5f6ff (by decide +kernel))
          (chk 9 5 3 2 7 18 0x02a7130d152c744788f93c14afa2623dee8ba3f0d04962a7e15f4f484539a24cc7c1be4e8fc4e0a0af93a562e14f5288d89b1e3a2268f9952268fdb42f91ea546b1422d1f15e45a358b3d8abcc45d1d0af28d33628c564c7d31798954353d093a3e819c93b1a2a0cc48bc9c9890a8ba8247d4647ccd1222d539e90f29c556833395b142668b91689042a4d179ccad8a2731786b24688859c9328e8d129624e76ff50553276a99a2a0cfc9daa71f988a0abe4ec789bf41f69b22caf2359a44853cf43094ef312366a4243cff9ecac2551a4ce6a08b9fa1e851ee7a45d46fb1120cd7b91aa74cc9fa2e7b136284fd4e999331315e478969ec8f9fbec9fab64cc99c7e271786c4450d1162911968a1cc4c98e84a94695d0e2a27b1f45d1d08ba7a7e14a8b628c528e3e63c55e6868255370f3141542254ea59092a51a7b1522b2d25a15938b14959cc35f60c936942594f33c9124c51a4e46f3cd1688b149c92e519112630f45d1627a8912e51917396489fce442912a0cc52763bf47e83d96c2da66976289194d8e18a7b45d1645d4622e45b151f0d21e909931d12e62879cfd8e3454609e8e333475fac9315171589ab4247054a8a347d3f5691f29e91a3e939235288b569471527b1129e29ed32be9612d4717628a78ee68a94829177eb148b94690ab58e0cec523c15afd2a49d0f34788f2b53db4b167e8b07b9f91e27f2b4f58ad30b4a8d2b4f58aaf09cbf4d1528fd2958a264458964c9233f49d5ac78985693d4d58a09d79b155f3f0a5568519a4a562c9c62927264a344d5ac77d8ad13d9d852c466695856c452b79852ab5115052b8991191b15ef25 (by decide +kernel))
         )
         (br 82
          (chk 9 4 3 3 5 16 0x1031fe9b0fb699261fd3653d164ebcc40dfa40d133dcc72269d22de67b0ff45e0625645cdc87275e68f1fa05b47c54b0a0e4fa8c9b928632268745c25e9f4ae2e2760e89a6a88823ea5c950e89d762af315d92a8cb0a5298a0689889a0683a2d46fd62aa493866a0ec5494d1498c5344833d84c947171eca592f498a59ee464ae2f076982ea7247c4a6db2b7e8ae91f4adfb498a92b9ab14454fd62a843d8f2459271134bca6fd6483ba761de9f5d06729bf40ef61348f240a758a4a84acb6c550c95e64d4888584d23c9029d92b1449a224ad2d92c55f6af048a3d8e2648d1f4fb5791d454fd4b9152bd1d40d4e0b6b1e871509dc5d8e26e796293f251114759a8991345d07454a7a18979932508963c4ca74cdfa4751522ac94683cc948989a97c551162bcc1ecf26290e4fc0d16264fb10ac915e50b152647515113314b67d2268b3ec31e6214118993134cdfa8a822c62fd1fe4a2762990345c9445c558a03fb164a96db5f67908d63a454621cf70fa4ddf6c724a8a9292464fc943ac760613c6f24a8ab15e67912581a6536ad (by decide +kernel))
          (br 76
           (chk 7 3 2 2 4 12 0x07d846b2c20e454852acd79abc24645c94494713ac0d8e3ec18e0f233fc4ac0d9655437a543a849a23558e84da2664e22f7152a1a969ba4703152af92b2c4b4fd113a3a23553a844cdea910e919eca1a228b92b1de6ad (by decide +kernel))
           (br 87
            (chk 8 4 3 2 5 14 0x032cd30a7496269320a8a9111154693b1f41c4e9154688b53c4d8a31489a3f155691311324cfaad107534d256840c15131e4fa9d2464af324212fa49d61a3150d24cf39a849a2686a740fef324cfaad928959274f55af38abec2b2c52b5e607b4467ac53e87b4d5157d81e67b3ea7426cfaad92c8c7d8635192b11b15798f324c8f0ce479469d928469254543ea3516f31bc1f51d92a2a9356c5c28292a0d2b48e0e222c50f31523e286564ec1441a22951072468fa2a7d629113f5150ba7e9bd2a4451556d042974f95a2c1527d0718abf58a61462a6c9524d1d569074ec94126c5959074accd45c5de612635cbc65a0f210faa30939f98151a34888969d61a3cca348d278a88a92f9bb152606b28a6c3ea4c509d64aad028e4b1724a90c1d8a9d092c5c755188d1f49d7990d4552365a55f69f (by decide +kernel))
            (br 86
             (chk 9 4 3 3 5 16 0x022a4b8928fe8aa3d16f32068a889a2af312f3cdf68745a9c798f33dcfe1529537899a2d0e3cc13e6681a1d2ecb11e3f83fa2cfb799fe13192c4c44dfe194433fa2c19516a71fe86a4a8a91e3fbed0e1fd6b20689a2c81927b79fe97becf6a322a968538c71fe8accc6b21ea728bec92c0d0e1fe92a4697bec48e4a0fb238ec0cf64cc87a2afb1fe8ec0cde25c8f22a75045d662a6f08745cfc1bd1f4fe4b0379a6c3583e835c962ec5459113fc63afe4f60f234d91741c91c9492c44b5c5408b37c960e4962e1762a24a8b88b15e61d4a724f1524e51a4725091a5e9b28d27929258ab240818ff3f929553651d171119b8eaf3458446668b25e5e2b23ea2d46c57d89b892d8c7991b1c4aeb29188b8896b1e4fd839551e5f73312d1e5f67fa8c14e51629fa47c9ecdd2392845944754963b0365a7c197312561a7ea5a44c558a831c563a45c65c343ed9715136115169e5962aa540fafb3cd0345911435eec54fa34a5a4e06545ccd27379ee9f89b9370341d271e7174fcfe24a2dc45150ce9fa2afb0ea3bc4cf74781edf63dc951fd973b45e1e44451c544b886a2a8ba2c9d2e946fb2221d6424962f032768b835b144fe623ec95157db2483907518fe25e7da0f334bb2d3e93 (by decide +kernel))
             (chk 8 4 2 2 5 16 0x027288904db3d4344f5fe1b47922d0e0caa38b91127288cf438c55e68d08b7991e5192310395916f33da742224126e0634ca10fe8d11a8b0f645a75e622a8894748e06d31e68b65879a5ed322c9d7da7c428813fc22c8207d92a2af33f4dea725c3f5fe455e69b21aa3090a5ecb7d812531975972181a2e2a2cb1cc81a2e0e22a8b1ade612569c450708b838a6c9622f37b9074f47d9170d20efd0972e9253a9f5469f14e0fa8523cfd4d84d8e2755184ee4b113fc267258889b47e2af341c445e68386351bed3e8712725e0e8a9fa89a2e44cbe9f90349d3f3f88aa0e8bbcd134789b29b2f45e1e1548b1e69d10765869a66cb27b077da0645d15799746982d97516a34fa4d8aa9 (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 127
        (br 85
         (br 142
          (chk 8 3 3 2 5 13 0x0172d34ac325a6146b99a8ad3f43b1235c9972d95a7c0cb7ba15ea23cf30f748490a8c9a8b11345bf5721925cc84115ef2b4fc7512165a256aa92867e8c2a96a551850d264ae6651ae5e6286f540490cc63611345ae5a71714a1214b86d45a949a8eacd7988d7e81c516752355a4accd0cd999554f52b44e362665b45bcc8991aad5ab446694a0a94494ef315250bf66222698a3444ceea911afd68a0213989a964482dc4dfa88946a533632324a69464fdef3104dd36967bcad190db130791d5a721568d350deac7 (by decide +kernel))
          (br 136
           (chk 7 3 3 3 5 13 0x09da668da7e6b14645d9b4312db393f90d54112cb87a5a3145068e4169ef329b438d8a0d6d511057ed552d9f86293f96a6acd99cac4858a8b95a41521276ad8ac7c6282555b417e8ad554c596c4c64a2627c18a9f43bee6a08aa5567a093ec518acd9090f4cd4d13f3f95cf45758e44e563eccd9a93f6249f8b85c89f66cd56b19 (by decide +kernel))
           (br 79
            (chk 7 3 2 2 5 15 0x016d34b14f528c47b2ccd3f4519ee3f49894e5c96b358d8659a3354b4fd8f828cb5335e68d91f353d49fbf62e1a663b14ad3d4fd4f41e66596c8f28d8a2e5fb358aa347a9fa9912d4853f8da2e2971732e2a46d1547dfac92423dd4b4fd4f31ccb28e46137218d84d69b1b13980a5b237a868bcd3b27696c55233f63e16fa7ab71b3d51f8b8f32472d45e5705 (by decide +kernel))
            (chk 9 3 3 3 6 18 0x0c9314a945c52b356526a4a9524d5059589d18acd8ba144869a29ac512962b365a314c99e8a70979eb449094ec722e0a2d45ca7a8b334459155aaa448d358098a3151231632c727ad1b2bcc22e3648d334d48ca6a22eef39638c90634aae42e4959aad48daa642083a6cb51b50c82ce62ea318e1ea54a753d3364231cb595b2c89889929b2b1d4e116a99992d4a482ae4f54662e2568facb0568bf4829317e895b2d6a9925a828a96285d5a99a2d49ec54cd192c54281752a4b55229a5d4490ac50814158a9d2364d95245ad4cd7985cc6c829ead31171238bc6d2ac525a27ac526b158daa54641466ad4f54c87aa0a951232258aa915263c5596196f512a45b2445521639a245a94455684ceef2d18a82862c4d2e1395698b1352cac87a2ef514a08752c4d0f63997317ed0425af313f31d0cb98da468987e9366750e1e112b527a7da369b0fb29e36c534c2e66a899a68b90845d0c4a96a27b1b6299af32b4990955cbf5a241491a328abcca312128e2aad10182a642963287a3efd639ec316527a9fa16b1b48e6a2369cad48b8283cd4e45c6444cd645cb49894b1509b53c14f512a3cd1353bf47e86122ca78aab499638f522c7aad4fd2655227b33172d31199e935668a746d1319b8dcad1f82bcc992b48fa3221f355cbf5a225219a4563b1452d1b2324aa8d8a4a51966cd42d636f523269a267a9355cbf4449ea7e851b1c9496a9556c545c8a78d92b9cc162e8d (by decide +kernel))
           )
          )
         )
         (br 100
          (chk 9 4 2 3 5 15 0x00cb3ce7a9507b2365298c0d1709d65c84484f6a312b87845c0e365563e31c8b94894a8e2e4eccd1467ab1c65a272b14669c5e5a16d4ecfa98c84cd9e8526831327247e53030853d51612945ddd0751c5c1a7179692f47e229f4f5fa25aa1cc44c5164a9314fe5ed348c99a461e691a86959fbec4c51634c7ea2e93131f6538a4b4d8e44d1630ad34f95d98c842554650c33458a30c2278b3cc4be8b46898b4d3f178a82fa26d314634e6214731a18a332c9b8f86d89c0c1ee25d4e89a2e0665cac22c25d4a999884c8f242cc5372109f6991b5188da8deb178eab4263216589b10788a7df6518f332c89a566f45c41a8e5a13245a2f4d237650ad46a5f291a665cb53d7a92111e4d91b4fbec31cfb518c72b53f170da46d3f568ad46a9c27f1b4be624bdea8b8a883a3e9994b8d916a314979cbc28d8b1327f3d7e8f512e46da62064ca7d961ad3609f084be8d51ab63aa90f34da3a474799f76d25498888c4d1b8eaa428e7a26d1b28d2ac590836aa498a9a82a467d9e6a725c2352a25e9582a3a9b9584fe2a51bed3e4548322699898d351d8da8cf38b9290cb46e52f513950deb1d07bc6ef646e86236b6aa5438ecc606b5 (by decide +kernel))
          (br 76
           (chk 5 3 2 1 4 10 0x11d10152911475211317ea5411345b4c9b8e88726dfaa556b1c9e93e6594ab5 (by decide +kernel))
           (br 82
            (br 90
             (chk 6 3 2 1 4 14 0x005b0cd8cc46068b0f621d16f322a404fb08eb44b995a0e4d51580a2c9a9ec68c65e648505336069f11d9a88d9f7351f7213f88d9171d5489ac659aa309aa528ec15e69b (by decide +kernel))
             (br 86
              (chk 8 3 3 3 5 16 0x0474de4b9ee3ca7ca7484908a6899215c85347b4841b63ad715143468a5b1e331d08763bf5e62431d81a2c68889846c7254de1f4d1485030de953dd133d8d1255f6485131e71d3f52d115476422e48cd265e475ee1ec36ca52a48626c7458d14787f0b4a2cbec72553ed31038e9fa474fd1fd3e485a640d8a930576393e2069f9d85ca7e36484c72e4f64548ec0c8cc842534917d3b69a86242d389b1d1611444d8e8c98b217d88bc549491546b1d2aa313e1f431a9c5048b4cc4da4b4cfb6391d688f521d2a9b (by decide +kernel))
              (chk 9 3 3 2 6 16 0x1033dd1b44c8f081a673518f1546cce2068d31cf65362206b354ebcc59536444f61ed3efd08ba3af34452609f968f59d9f43e9eafb5191128d3645c4a8673ea8c9b7e9130d20ce694d9114fbcc41a0689bf435a362ba7ed0497ca48d91796a2b113e8f50922663f8d74f50e232d7da8d8aa904ed2e3288a362268b27222d1b9aa42f312112f49b1e0e40c6b8fb4e0a25ca6bec338f63c88c87b90d342558d4693f3524836d348d2a50af323e7d841d172131da71146e2a115458a5a46c783b4c4fa3e5a34c27cd610a3ca351905d2158ea949840cc7190f28d2a516256c740c24e5e95a268b3d88b0d1ad9169769bcc22de669c6e3a13e8b29622f4d958b616c6f19d162566f3db1c29d8e99a5c476320a789c6672a491b47e6a98c0c23283a268b1171763b4dfa26b3b079818a0b1d039d9f48b85f49a462b8418f2f34f8898c590a068c9f491c5e766b2420a91f93f213e89527c989ae2f1b1a634e42818c740e827b11369a6a46c8944489a3642a227d8a9192628ca6ef32331350d0346e3a25ef344c99aa64fa3b1746c26f778ca6303237357ea2ca0a9a48d8e27c9d51e2e27c4acb49d9a820ec727c934d2431122e9aa9b2d8abed46b9 (by decide +kernel))
             )
            )
            (chk 8 4 2 2 5 13 0x11523491a2b054444651525c38a2d1b9a88fcd431ca39ab149fbf515888446567ecd5158e87b274a32064b946458a74ecd48fbf60ab908522ab97e87d9b49d2ce9b9ef1162aa42e62a7e9150b932e628f8b98c9d63a1213ab4c7b92a8d17266a5e22ad2224866a4441ee228ccd58a051ae66b2348491c7d0713d0a3353dcac3d9a29b8292325d1f0a94bcac9aa567b0f668c649b8e96d4d51908ccd5178db162ab5 (by decide +kernel))
           )
          )
         )
        )
        (br 130
         (br 85
          (chk 9 4 3 3 5 17 0x06297265a3f3b0954b912498a1598b392caca994653c8f93e47d6c4ccad1211721528a0cd418e6a4da7d671b1114fa7e8fa560f68eb1d2b23ea3a7eb392c8c9fa9e23a35cfcb6d1c9f8f759d3e4a1a29ea873f1a24b58e9fd3ca384fb44c750d354fe9e34d438ec964653d2316b3f25a8da3ad1484295a24d53f5993f908b7cd42d4db3f2cd3f259386f2da7b8f61a262d64f79f93f2535948d154b69f770a6c6e9e2b2b69fa62d1e7f410389a4a5116b94a92d48da28d27f1d18a24e9731cd6115a7d654e12362973597ba7e56137775052b0d328eee46a82254a527e4ba828ea7a8d5c91d28d1b49d6ad12824d52b4b6b6314b90f64d95eb5172973364c95b5064b119f869925bdcfe469f2ee26e8249c9b7b838cfc7ea7c2d4999fa871d5052eb38fbcc638adc7e8632c65a371f5984a96647532cb22d263267e99c4e71f4311f31a860b9399dc6fad8996883799c5a92a4e9324f4fd274cf1f3dd661326f53c6ea654492a7a9593d8f88e9bd4ecb2a229e6b1b25711132b295329d662cda28ed0e470f1231119eb15275a94e1a67792849cfd0f4598527e890f6a09419fbf486c9ca08a7869329fb4d66091669c4a11a628d1692a82776383b22a9322b272ba92b1e29eee51e833f15349a4f0f95871254a51171b234644a4a263e166c722caf25ea62ce44cfc8aabc97a3bf44b89321c2da5ca389e8b9fbcc918b5334a507e4396e3ea368c4c4acc58da86478a1a571b15342c8d4e4989da7e63dfcaf27e69a4e6709357d0c918add2c529fb2d8fa8c9f94193a3e2717 (by decide +kernel))
          (br 100
           (chk 9 4 3 3 6 19 0x032c8989b28ea70d40c44ea607f51c1c899033fc3cf6b30cb14625537574556a28c9553847e06a311f13c869fc9d4aa6c5290f47c9b5a86b2221fc7e9e27a9fa5aa8c7c819466b928a51ee4a93652ad4feb322644cee4344c9363ead4910faa55998eaf15f4fd1f59843ace1e4353f4ae262a34f17d0f1471f8184aacd8ea73dc8c9287b6388b5942ee7d929120d67d0d66f2247f22d2a7b5993d2548fa7a9b27b65125839124fc894aa7a0fa2253a954d9ed6a24a6f13995a0226d2b4864a9eddc958951f56624f258198e1fc97459ed4ef32068784ed473dd944aaa66f07b24f070f703929fc65a230f59879a26c70c49ede689acc436267ba1e8b57a4c26d4359a029e8ac90fa6b2e1a21b0f16b0331e4a040e4f4743d32b349c742272b4a90f48d1386832d1334cf649c355e029e1e733d90f21e46cb051c9e1b133cd6a14af344d8f2f1665793a5391e22d1f236635183788534acc488d269abca716634d5e930fe41d5e1fd0e49a8ea634e5e29d13049ace4b03166d38ec5c1872956ab38d87b9ac712d48f2549287b24b273f63614f3fa2f5149e46b324e4c81f53b2557b2e0e27612b4f494265eb178dacc4591d47d36b50775aa8c918494fa9559b2e069f (by decide +kernel))
           (br 76
            (chk 6 3 2 2 5 9 0x013a4948966a7c950a51ec9ac8e4a80b1c1ed1f27da231d2a23b270fa3dbf48eb454a20c9f1c53ab327a46ada09b2bd274acf4d224b034863a1634dc0c93a7d9ab5 (by decide +kernel))
            (chk 9 5 4 3 5 15 0x03dd0346c20cd28b1161174f4051349d1f4691b44d279799c21e9a4e9ec4ee4a2563e3e93a6895d1ec22e568fb4c4a939494f6fdbb8c718f252ba3d93a7ea2c63a9c2ba693eb465e29c8a9019aa2c8fa3645b451a34434e57218eae4246539432b44c53c044587d48cf62063b256389325e0a34596d1ac74aabc0fe93a864a0de951f58e1038fa7efd49d7253d3f47da20b4946d13f5433d9fc3da6eee2841fa93a864a80b1c89242b90773f8af9fe4e49d46d18eacc1424491ecd3f90393a560bed111e689eeee1a37f0a368d44495a3278e927978599ed2f1254ad7747cf64a436c965e5ee3ad14d8959168ea52d146ad460c3899a65c7e5618e418dec50fa44a741bd8a95a087d1c44098e91102a109b83a541f4f68da56a59285091283b1444906a520e8d45813a6f3dcac2aa7a3786f629114691f46e6b4123a4467e0d68fcd64624e0e274a352c942568dc9cc63891f7e91ad10931bd3a3f54a1c4a54051a3160e8b5c881a7f1f1732b07f19af72989fc9e0e13a40d733d26af79587921537250fa32d3a4a83366a635cd040c64dbdc48a8c7f6682e8fa852369ba56939fca352b456640438ae493cf4c508d18471b0a9e48c53cf71b13d4466a90c9e4a46cc58f94c8da469aa423dc711233db142ea827f9292123a5987fadcfc4fe7b1b2363e47ca0c964ed10cd9f8cd49d4168a430714b614b2ac89d1fe4e34416e36579597b93ac512529c9cf6292712e4344ff3d3dd172b07d30837985113a8689854a254853491a1f48d38a6d6a56c49c9d23459c96967101e64a7bcbc90c9e967b24659b2c62a6c3f972246979ec9b235ee3153a32c7169cac1ed8a5c87e9fcb949d671b2561731d978a7cae2a29e0fd2d378da2d4e9f (by decide +kernel))
           )
          )
         )
         (br 85
          (br 136
           (chk 9 4 3 3 5 18 0x02a68eacd2b2a425656c50cd9ea3af709b669127e9522a49ec844acad8a43c8f0aa9f56bec246cd4f4ad26649cee7e4fd3d32cb3504295f7530b5167434a953234761f2526a565559f91b9e9554f6424fc0d38e9b67ef729a334b30ee348a79b19a27e9e56dad439f8aaa7d7f4cd4390c9ca191d3ee7f2392899cd63234ca0941b6abc29c99a2b5f4f8992d58f57c9c27e4a4b53dac838c9446cf63b3f22aac8af254b32669f66d3e5627ec527ecd16a3885292ecd4acac5aa2a4767e95aa44f56a2e54a4a93f5699a4fcad92acc1d55a166ad2964a66c863ef324e9f8e225a8ecfd5249ca9908ad24aaf6393f31c49de623e5a9ea547ea3aa9648549fa3f4bef31fa9291b79c7d67130a5b68f313f79d3c48c714a9932b47c96a5713628f31e7434ac9691f13090c55e71f5690f25a3cd9b411354fc62b35e69f21e3ce822429fbcd3ead9288d25b138cc5c23e6651d4f8d95e1068b2bc939f834d3e4b67f3311259c6c54c7dee0c79fa7b6514657d4e26152b544e3b0d (by decide +kernel))
           (chk 9 4 3 3 5 19 0x014f8d88d8f30d5198e9f4fc93ab6af3dc19a9521d6a4c89ea528aa55216592b4f429e8715568792549ac6e1a315436bc8715acd13a8695a9504d98d6662cf4a992c3c454a93167a55e1a96854c3d0d92c4c14d5a95acb08f5aa6a54c6e1a1ef3524ac7236a94848d89d54c361e24b3f1fac748480a56a902cad5530d89c74538a0aa67311d4953553d0c4749953acc4aeb244cce3615e3ba6495a82ad91852bf44f94ead13256ace950a0a652a3f5415689347b34282a592a2b211153d44ea244091efd1faada083597c9ca2456a4b150ad8abf53ea37d93f49c92bf44fc62dceef2d14b4fea70d20286a4b1d89c5c7e891b26ee27ec53f4994f91a314cd136b3a08a52cc5364b3f4849fa82689293253527f4195941173354f85d22d66fd8d8214c728caf91a6252c04cd18a6694a18b412b49f7dc9448d9a6284d59a8d52cb452a9a3465a94a4a0df391639a98a89a084d5730147c9f94b27468892cd3efd8b8a5a56fd3dc969172cdfb2913e29f2327afb4c58b358c8fb07b629211ed652426d7dd342b2fb52cb413f439a55259a3e95894ddd2a2674d4a62efd10a113171fa816296b410fd486833d0f6a0a2e485412427b7dab43ed8a7ea7c2b5f6808fb958a0cc5190e65785345c069618ebabed014c51f5182d4b94fcd67a8d8a87ed1c4c62a9ea423f4cb9293d49646c907bd955e8fca44fd1663c5c7ba2a45d29629522ccaf166524933143f9f952c97ed04254c5969fa31e2a4f51594a362616aa94642e4939168db444f5a33f1a31727b215a8428ba409128aaa422d728d26d4a26d272354166c044fc9f5c98e0b39fc6c95c5d1f668598a92cd72639a33f47e261128aa2692c5c545731f51bf63af3 (by decide +kernel))
          )
          (br 139
           (br 79
            (chk 9 4 2 3 5 19 0x0c52a49523cfd0e623d072bd0621d2112556a5424a8bb7cbda625f3f1e434d5a9541c8f498fd16a8f0a918e0e91b148d8ae1ac932fbd41066b1dca962a947e9223f50152935545ea890be9526246e2a41dfa24ea8a25ea929214949552ab546fb11224d5a06b1e55a4aa952323a8951890ab4336a262a6a8b0a55694d47512a38d8ad24a4e8f24e5faa31528383c0ca5a625183fc94f58d881a566b46c4ee4a95a36fd83acc6285d215232d4ad8a9fa40499cac93a571923f592b20fb41eb2a30fb69cbc956299a59cb4b6a4e2db07404b94596d7da3640da64bd4e9594b46d21adc9483a027e8a92b52ba68fd2b451a5e95d358a28c51dad7228d6b1552828cd6235162475129e95c543f92a97cfc51a375b7d8a381b14b317252c8d3eda2404d13163295ad44ad5e46d2b22c8d5c966fd14f9291b4acaf2e5facd9a87ea6ac72ccb54c827e9cd3c96cdd356296a48572fb47c2cd2b2b1374fed613fb794f637dab633657252ea53df7198885c91298a2a13d9b6b1661355ca94b38ca2a1035c9a256a94334fe5195eb392d2c14ab92ccb5808598f34b3364b1b26a2d4cd3fa7e6391b57d6c31ccd52a2a59cae3af3 (by decide +kernel))
            (br 73
             (chk 8 4 2 2 5 14 0x019c2a48b7d90f81a26ad23c95a26c70fb44cbe29c5296cfb4782068b52ab4fea308aa1a569ad25a5844cbc8aa1aa320e44a04a97d8a541e26af2620cf2f52852912fd2563f8a522e5ea0b148d5488f13a5cd194adfa8acbd7211e3f87f52a8d5a07928d8a4e88b56b2422d46129629a52a92a422a27d0a6892b49597a949595a14cfb40512cd57844a4a08a688ee4e9534b22c53cad72202c757a963af32a60a8c3e87411fb1d23aad8193f286af898af1fe0e15e9c84967244bf533410c7a5a4e22e7e1174b297393f95e958c74cc75e6b3 (by decide +kernel))
             (chk 9 5 3 2 6 17 0x0673cc3791e4bd1d12544c9523df6525314952f79b255a8b06762854a348aa2486a4a951131f67f43d4a4bd0343a2d5a4784193145b148aad4951fa315014c62a8d2249791a4bc8d45ab444c9518d16418d322d1a3ec3395a47a2a34c9e8b97a942e5a616a6345c75e6a720e8a87d8d6ad2a54a3f506458c611b15123251f68315a80a7e2b48d8aa2c3f85d2352f18c6f4589512a8d4188b34e3aa579abc3599756d153f88d9ac7f2bcc64384696a44d167f236235073347eee22c80c6cb53ec3e98a3b95e5a835d34fd2757208a68a4a6b47d5a3923e879786b0a947ae411f4b53e02b547c809fcaf23e3fab63a2a49d2d48925441e024a91281152458ee4a8c5254628e65ea504b528cd4b496c8d3144a0e8d0be449150e65e0e54a4544a916a546ab42826b818a5314838a698a35f62a69dab5a61f70349ebe2365664efb12d46c4c46a4e99a275f4783f6273b8f93b46c8b5798c89a5e1077ea4a48e1b130ff039d87f29ca5cbdf623c8918a568b52b48d53aa6360fb8d899ab54a8acbc529fd16870a5899131d64a8c66a5a0d65a48095a6b1bcfe57d2c454de8b24a98a6f1b16d46e9693cae3a20e46d9a95c952d23651a5af54341f495b364a8aa5a08b3790f2514b15568a524452c0408a6f5292544d0ead7e845a1c98ced2320f2b7ad0424a869fb1b4ac4a9bcaf8388886f21d5b25236fd4361f53053528819fc54c6d1651c7592b31e629df606f23df63f51d79a2c09552b264aa7568122a992a02d328ca0892cbc897e92f5059a3363af357812b253d50d47592a35a86f43c0de43ab64a10b017e837a76fd48d2b7ad049f9468791337c7415e37bf4b5a08a331c8b8ebcd6699 (by decide +kernel))
            )
           )
           (br 136
            (br 82
             (chk 8 4 3 3 4 20 0x0226fd23a89d544b6429a83d92afb9592d89a06c51a6161256772131ca97da1e28cc7242fb898b331c3eca343d2a7b9187b0cd3dc8c938182555a34c7f2bcfafb12a3ec0d3f2519a29d8a1b4fd5c9352ce3227f21314484b95a94d62c942272b62cb48992afd18acdbb87d9fb2d45490d542273f3dd030f35149c7ba6cd3568fb252d4819255792b4d54ec523e314c77ba271904f9f8b38f91eb93d88fbf420c959fc543de7e29a9fab57581c94accac59d467ba3292cd42b64a5cc84aa9214ac7ba7e95d764ab5092d3c795692acd4f82272d95a0614f619ab147ba26b91fa19ba6b166b1946859c4c13f23d6b13aaae404136b1d5a34ca94ad355cc9449e069aa3e31dee11ec789c663af3 (by decide +kernel))
             (br 76
              (chk 7 3 4 3 5 14 0x03247d66892c1cfd4aabc7eacc4fe5e43863a3f1d798cd554aabccea1f6aba7c9344cd31f68792181a267b19669a0689c8c8eaccae86d638f754831cda31d13549956611f369e53e1fc66cfcb327e42f392840d3649b3426c3d93e79669fa46bcd2aad036bcc3688d247434d5e6959e83cef2206f344cf63a2548b27c81c74348712b4b2a6d9a40ccd8e93549d3ef3928512de4fc761ab5 (by decide +kernel))
              (chk 9 4 4 4 6 18 0x08aa550d08b4dc0c1ed1622e1a81845bed8ead1134ba2a2069b83aa41fa96cfe264fd0383a1eb304dab44554e3ea567a26d0319a5a9235d256252cd6389b81a564a2558a14e51d3492cb49f98a69cf61a095668fb9fcf45695d1f4b21370331d2a54c9454b141e69e29cad9fa3f0d43c8c1362549b3daccaf6685193543aa50362844acc9a89a90acd598b5314f6959e8a32544d91e4a95c9f98e8712b4d8f7639258192d5853d5b48fa4e9fc96422472509b66cf52d4a9ed5a3148da7f3d46bcc4550e5bc51d7c8716a2894e5190e8b8698e33421d356599ab510ea727a91a8d2a226a320ed313653bed532f12f43d164a90f44c22cfe87c0c17c89a2e5e478fe41e4b0d21a29e7e44a2a95568489fd1323c0d25f48cbd0f31cad1251c55b1d5488b2a50d09bcee1a8a8f754bed5e494a0886b347d92a2aad1253fa143e8cd1f4fe9543d669313346d1f048cf5398689e9ae561527d226429abec3e9334fdf7070894d643036284858a56bee2a3f47d22c838717dab4b3428ad24e99b2c3e9221f55afb2422469dab59b0392821b1b7bacc20cfa26e1a9aa2a92bec243614d49b86a0e95851c366e4fc8b92c0d6a236b307baccfb070a786899ced2392c0c4d56a24a5556bed2a044bed2ab927a1c47d0aa799292a0aa8ea4a7bb1caa9278aa4ab93a93d3dc9546ab429f199e9234de4a0fb22d524ad642a4ad92bdd3d9f85794e95958b391aa30a78fa6e9fcf52d15253bde6ac520e3dd279fa5646c4bc9e421767a9a9274a91a3dc41d234fe7b03045d667b2b0b9a689ba77812e67b3562ad41f57212b1b67a4855e599f52a5686292b4687f40cf495cd56a04dc856a2dd7c2056a83172569373724e254fe4dacc2553f629372392b35e69f (by decide +kernel))
             )
            )
            (br 142
             (chk 9 5 3 4 7 18 0x0d343d1304bd5b0d32cb37b865aa52f15280bf49fa1f25032ab5530d898b3226ad0b39fc944e54356d1c45a8e069302b5364c89953ace1e4362646c5ab2c2caa8a6d9a51c96072309cab5352cc4d5671b86845a8c22d46fd15a3d69e29e622b49995c6c56b2c5455a5289da4e91ab59a1dc9d29454a4e8fab5472581a7c639252248d5c9662cc234eab907f3dcaf15e9d40c959a32c0fa45ae4cb819d55a1965c95afd8a89f2622626d04da875d2060640e6a95a864a61602b304be57197e8284a9479264f87951c9456a9e06464f71faa7056e3e7e97c96261666b125579ec57a2e02c70929166b24e5e7b91544cb99ee89aa492916b39f95144c92cbcf79588d0d649cfc539264793e5991627c8f22d52f70938c69f229528fa8e064943d9170105d9290345a8e6a34c99aa642b924a95859c943fa8ca7a78a38fa7e28c3d916908a91264ecbd3749d1f51ae455c7b6691f51ace0289b454a4ac95a950114e8992526291c0d96ad12189890b1e02af24a9a98e40480b454a04dcf606899ef251a2a556acd3209b9f8b324ad19a88526e43010cd3f8de5392e478bdb353610b010ff2547d4703092904ad4f48d08b54c65724f45291ab9093a0c38a8d3a25e7e13aa31fcf68d92f45b441ed514859a9b80a2a9f1662cd2381a2624b0366a656af3 (by decide +kernel))
             (br 121
              (br 76
               (chk 7 3 2 3 5 13 0x06452b25e24ca468a7f412832110e296a1ca49ea429fd0413d363fc8cf64fc0c64a824fdf62baa91fe4713121639364fa7a4a64a31e260a09bd233d93f25818c73ec96a4292c1d5ecd19214b3f4e5254c58e27e57d049f94164c6d1f4a566fd02249527d671b7ecd481929506429a8909521ee076520e81ca44848dd9607350adb0a034127e4ab5 (by decide +kernel))
               (br 79
                (chk 8 4 2 2 6 19 0x09f8aecfe0248e36245238cb1410e49d3f2ebed8b1522afd0b522606cd121839076281f9162db519592da49314ac979ef27908bbc852b999513dcc72be7f0746c46e7e90c0441946668795696b0392921ac9334bc9dc04f713b4ec7d1b07b5392a51c0c4044ec0d72b516acd9a89992f53d352d1335ccd453c949ac7c8194f49d4622d4997a57197e92b1f7351f696a8c808a15796b568fd4d52a52c814864a53b1c4ad35b5ae4b3107a6a6ab58aa94316027e8fd8ad042067ba03193366a4fca52b4cd9691f50463c65fa0fac720ec520ead2e501202539fa14ec5528af4a832dfb3d18a87255722e56b3513529d8a31d5a20ec74d5725ad062a8d (by decide +kernel))
                (chk 9 5 3 4 6 20 0x02d67e41e52b31071334ac9ecaa0c84c50839075a94e959082b47f4d95e51c1d5203da3ca383ab58e0be49d3f24d1f3dab451916b50f647e46a781883a076d12249d2a123654ac4fe0e7b46d36cd0953790e49849a3e7b81ab567251526392a0b383c9422c6f59a559a256a962cb4236c508b4a84dc956a44b36073518e23e9754848c9535092cfe831347d66fd024b2f9590e9f94645aa58a20f4d0d33d5a852521b69544fd217dcc4566423f53159883aba9fdad8f4125615e6f3f566494a7638fb2d5167b16a5486f639fb2f56c542543b9467daa58a103aeb14166d13fb3483a567d8b529e074d92890a47591319fa9e83ca42e64263d362a2368fa5b592328ad35251466399b297e853c0c538bad12333511944d532d1074a4b9368b94ead4166d12564a62a6acd107598956396a5cc548d8a3cfe268cbf6ca41d2726c56b144a8ad2428198eca0cda4893aeeaf958b2b1e7f07243012deaf87bced2b50e9e46e7f03a6895c1c5be7695a96a1a3f032571394c943145ab3492a86a7d960623f892d603351a60c54dcad2a41cb95989da55211f7231f72b0d29294e24b3fb2c9d8e3ee6b15166c4a560feb32bc37a9e3652e3214f598fa26fd3d8ad22631e9218f139fb145dcaf1ee3590249b1c5aaa454a6c548ad63b243ee7f291f72b8394d8092989c942869a48d317da3e8dcd49a89f946c52e5524940294f29e9b1963bf4438ba26c99b1e7e24b4d137019095d0b98cd352541e562e4ac936a7a3f019ac565ea50d1569072be9a669191ee5cc0ccd2d66a15a126539f69ac744dfa2927ea0e1f7354a90e2565e2554e89b1c63834a566ab92d62a1f7154d52d0b52544bab62a7eaa42b422d5b318ab1c7ec0d928d (by decide +kernel))
               )
              )
              (chk 9 4 2 2 5 16 0x013b3e9ec3e9035a90e54b2c40d966984a90d49606cb3da9c3fa5e1a70d8384ea7e8dad4ad818b52b4a78790f21ad304aa64fe8fc0c254fefb04f8190f3ec8fc0c8d9fd2ab5039d3ccd2971f81a1ea73da6c8aa5a9a8b54ccfb47d138691b2b6062b58e25b074551312f89c3429e953fa3f031f6c73da8c2d49943cc0a7efb0ee92c4e1aaf09f95b1b4344d89b32e831f8192589834c9457e4a86a5b4f24a96a1b1f8391b1a61e15b0f16b071031333156929404a7a6aba2667af50a78799a80cd483cb41fcafa48af9591f8193d1364892a7f29e1f2524b1302b6872529e1f15125b29a629c5aa664e4fd0f9ac34f6b32427da4a8f866a3f310cb6299b3519a1373fc19358fc9606265350becb15a65947251615695e8d8794fe5e4be4afb868c5264fb4cc569525789b28ca9cbc945690a29aa08b396c9c9b7a856d464a792d498a5a12b51314a992a960e0bf1b28e9fc962a9f (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
     )
    )
   )
   (br 103
    (br 101
     (br 122
      (br 133
       (chk 8 4 2 4 5 16 0x00f741a3c4691eb5266b91292e56a99a4eab083a1abc82a5e1625c93b5acac47c75ee12a4f5188e9033715d9bc8d2f10661cac95578a6956b52649a8ab6493395a564f0d20a8e87ba5e4c89994a3a9d1fa828107519ca06521f6564ca555e2756a23487a4e95559014e4af24493ace4f51b444c891a752b618ab16795a3af723a25775b3a744753b0f5a9391564ec15355c84e932771fa94a54a314f95a3a7fa3d2f29e4ac9c8758c0c9385565e8e9f63e87d82a7430e5e51a649aa555e2072f43d270c34692d4ec151d5c9270fb41a4e87c8c95ccc3e9329aa8c4164f0358a7c4a4b3c8d46959392d4d11a2275325ad9e4e544ab12d93b245450649d572b475ee12a3bd5c5ac9c95bde1eb3 (by decide +kernel))
       (chk 9 4 3 3 6 18 0x012aaf24215e5a8c359840d753558c861e9389cc850f9992f2752712eb526e2d49d486a6af11e86aac23c9ba1a4e9aac493a6a22d62b395c149ca57290b50b924cab2d51f332769993347a2e1a24b2746535265671d26a51e6616a59947559634311661cd4a7958588fb33344485ee10247ce53ab509d3393940992a713b3593893a744f94f0f928a71314f6cf470a7588b1a388ca6a8f7bccca895124a2fcd5ef2b2ae4b8ab25c2d53a4bc143b916b1a3d0c8684e96b05272f729cb1a38b32c4a79ac9e3a485190a6bdd6a50d624654f4712161817e33777bcacb59a327948c327298bf430ec3538c3abcd443ace30c8753dfa163878cd1c9e89e9f5312ce9e5253d097b1ce42c6c74db3c9e4613e9d13549d3e4751e0c727122b0a354eb123ab3a1e474a325d0fa188ea74f79388e8e69743c8745ad44e5770b29aaef1d12f234e88d184a8a2d3e27d62b997c0c5895e1224fa5aa343c9b1394c60614799ac61afd0c95a90d4b562324b1355662ccb14844fc354f279189b0a78694d68c9c9288daf857d4c9329e4e54d6b599172b1214952d5453628a9c93f0d2ab214ae4f33828534af938b546b4429e470325613b27aac8424afd91a7695ace530708ccd5622072145459c665229c974d45585c963077ea329ac0c3261aafa6aaf91bec8ca4e46531878938d7674c4fb13591a762aa98ce61e7da2e42061abe470545450e7a2bc4ad1a4a8eeab29e6b0f10f2449b5c8fa234a724d215a93b1d688339129d324558fa50d2747ac41231d5586b23d8627247a7516b9026294d0cee9d3dd5620ca18d193c751eb523aa326a958b52764e414954d4b187a9e06ff (by decide +kernel))
      )
      (br 134
       (chk 9 5 2 2 6 16 0x028e9bc6c4de370b1234694727e3697c1c4e5061d63696a5e9abdc9c83aad65e2472f9ac0c50e0a41d3591a5f0f15e2bd3a4160685cac041923bccad6b575792d4bcb99985a8a755c9f9195348d0b12b6395abc48c9f2224fa5e91ae517338389acdd337d82f23ebe65685ad49296250d0b1f73541a545ab0c0576b283a19372b82851d069588ae5ee1475aa6645a470516b350354ac4413e8b97a0e7bb0e074515946e6e13a7ec948599288ad48d83888cf52506591c1df6879533e51149442d072b7b90b0579170791a1e7bac48390b41e668d9ef115ccec50e225560e12a4beab078590b0b385c465628f2b50c95c1c4ee0f1192840cd430e4cc2e6a9d689234ad4e2670743d2b13e95c0c40a029c89d4553e13a57c143f95e83ac6570b13e59e068384bd9d0787c8c20c9f207518289f4ad4792a6a41cf75ac458612f2b0bad105d1a28d26f532c656f713943c9f49c1c30eb2588b511ad19ac2c414b1abc8c61a4a157254a8755ac45732716a2ea464d8ab93303132808f795c2e6a2d50f4ac9b7c9933111e2c458a3d3a1f44eb44ab4693e1a29d4b839a5d164cc57cb9a75674b93553cbc5893b4704ecbd39b9899a7a9ca76cf2761973065b9c9c5aa4b1b4ec9eccc24ecbad48b3195d4953557cac30e6a18c935ac641d56a0ef2b46a328f12618d2b1dc9aa2d3a9b7b829ac3186af959355653968c9c16b45579995e64e28e3611667370c3c091e4dbde171d (by decide +kernel))
       (br 126
        (chk 8 3 3 3 5 15 0x013a8940481a4a7d8d15392711d4652581a162360ea307d2764b0554b0c2a602929f23ed1d68abc18685414a3549194c4494af40a8c92c153ab309d0c648a7248e168792383b4468c649da463e49d79c9421ea2a048d9aa22fb57a5485832c550f46df62b2954f5038f91b25ad110f689032766625c68a349d4fc7c51e0e21e069c96124d472073593c960a8e895266fb23f3588ae479887b0d2724654a76060a77fc0d073ec1073b3cd3557c952a4949292a9e8ee09141ce60f035c87fa4e9547632b1 (by decide +kernel))
        (br 142
         (chk 8 4 2 2 5 14 0x0711592e5524597422e064f449cd3217f95e85ad490a7442d5e7f9362d47ca842bd52ff123039e8b52ce621bc9d206b55c8339fe5190b25d5eb5275a31f09ac088b15245b0caf29e5614d5cbfd0b688b322c0c721242a354bfc5192759c2c9a86323c7d5492746d66f708f468aa91f2f4ac3f92e47a572761c0c2a4ba15193a7b057f92e5190b57b456a50c9b08f22d6a5194248c0c9f15eb36ac048895e87897cd4d193861cbc4e92297848b54cf5729c53d3d9a993278190112782acc88c0c99be418c59abd6b357bc9442d0f2c66a1464eb0e0620685a8c35cbc548a92be6a1334591a4b91ea981bdc50ac56b19 (by decide +kernel))
         (br 130
          (chk 9 4 2 2 6 16 0x01ee247033de8a3dc4693f3d93846bde5ab906f48e064b616c309323d523dd3646c536c727558a1ad54eff12e7fa164a53d4b52aaf26e95a461f22a4548a9ada741527d95a36b24cc42d5f2ba2a858652454a372b7f82aa74a68578af50b0e7b2b9394d29aaf25416d43e42a961a345351b2d6893329f494e49992a5481753e4acb5a27d18649e6656445d849f90a84a7a162745acacd193acd7307095cf4d12925384ad256a68d155e444b0a2249ca943d6b3d0b5b08a7a0f6d4f55240c79cf50f688d14fa343ea7499a172d5c921083142a757cac29d625ac0c4d4a95aae481846c9d1b5a87557b45ff1f1669089f1595093625c47d0f42a6da241c972bc83a2d3eb913d49d355152d6881a9ac854587749cf741ca59438d91b7ba1e3ed35860cd5ea946843d1f5c85157257cad1fb6a34939f4838accad2f878ff26b279184adfed149e373d5ac0416a4ea6a8b2cdee2a60e654f781841ed290a92a926c4ea07355c82856a40d3b810a11a51b13a4f52b2bc0abc484ab23d0a50a7a4a8b32a49f29a9e9212a4954993e888f7a3cac61a5e4fcd46193f034eae43452b2d07f30caf8394d7b94d819f64f25 (by decide +kernel))
          (chk 9 6 3 3 5 20 0x088cd4b6c647d232889f3451f281854c64f94a6da534f94468ac326a0fa7b4ae225147d2551157c9c7ccc43a9555152f4d527818939a4a9908819747595ae4196061952a26b112853143c2cc2933d5991654a865288881acc9f27a5353aa942c4593e53a364224295a8427e36b396c1c245ee3dc88c9e0628a811d49125e7ba2481a4295c9e0e4853187c9441e4227b0329e5e27a8d50d3528d27918b385c042673d52eda1039ee064e2a493a16a320e81a1721a2851d3a2760e85943212533598c65864ec9ec94f71529392a4a51f2572396893cacf992891a572790c1c24e9583c4412195d152d25a5652f486ab0750c2cc0a769a94525e91c860e13b212a49585c6441c4ca7d1a27a95accfb01578f741c16b92cac496572324a95a473b8389f80a16af20f314d89b232af2329885ad5e953de56a90af8fbe45154251453a563e0699ee0445d163222ca1256622624d542b580c840a9a3a2c4590eb58cc0dfed51162bc45be4121464ba9abcd5e9f5085d2343cd0f4ac850ba7b1d542c354893a8490aa44ec7d49de68593254abd662847d588ff42c8791f5198c61acc589732b21e266a983843d2ef30eb115c9070a74067a50d4d8cc3dfe8b0e2688991112ea54d19e895accd13e4fa2e5071e6bc90795a54f946abc64a0295c6d6b15 (by decide +kernel))
         )
        )
       )
      )
     )
     (br 92
      (br 136
       (br 131
        (chk 8 3 3 2 5 15 0x04aaf453986266bdb6c14598fb5b68acd4b479915619a73d0a5419a693c945eac25294d30c29b3361db60a0bd3fd87052567a12a9f8a859c9d3b92cac5787920c8aabdf64544ad7ac7618bd24a854ada7170a70915393f4512a5393f2566c0c698bd25691a76b292b9287b22e0a9d13a93105216569b4181ed3b4ea4c4ce569b3a84e95e3f9166324e85a3c7da164d9e53e2c49310b95a3c639ec27c6d348ea4d9e52b0d0e21ec8b54a4e85893953251873d95a2e4f48ca4f2581845903499d61ab5 (by decide +kernel))
        (chk 9 4 3 3 5 20 0x12f4848bdb43dc6415299a1ca751d1b2331729f2ba588f2c2aed0d175894310b79d855513f4f90899d3e5e51d2b3cc95a6e4de149310b6d075589454e54f3dc641e6323aa559a5acd4145a3a7f19998a519b45466461192568a9c879966589a73baacfe3e23e66d15559b8a51862553f458b85e8bd81d5517978a3ac44be9f559abf4548b19a8835288334cea4d8b1958974a92b2c3332662a6574709faacbcf6294aaa545152a528cf1714faacd5fa2f4c72cc58cac9b059c668e21695959ed9b2d11f17b4d4b5559f9450f72d4d52ba5826b4d36a14674a6bd588564cea529e5e8f64fe8b554a8b090aa50531eca2a152bb092abd90c54a296125e7bd754d04a9f6bb455a8a1994b1caca2c649b66c9430c82ac51e645231dc7b5389d0f73525e857d855a1616162972ac9b4a88f05ed3c1633fa8a672b26d0a4b458c642b3519f9a699cad1efb022c823b94eb12ac15a4d0a15c2568b20a32b147c0c2aa958eeb12ac34a6d0a0bab12acf721d1e5ac2c3e96a4ac46438cad2e2558f477da3e3ecb5859ed0607920d7a12e8b0f6c34e952499563dc694d94e8513b4e9ef25096498833dad63a10324afb42d3a1ee7da0d0b3e96a40d2b3ed2a8f11612e3bcac3b912a78194f5dc99b1ca71634714e499372f7d9ed3e1570b1162d48b95c0c4e895a7c932acd347822d3e87152a3b1cf6fb2f24792521c851ec2157a4ab1df6494857ba6ceb0d (by decide +kernel))
       )
       (br 131
        (br 82
         (chk 8 4 2 4 5 14 0x091d352112734e560c759c2cba10f61c6c46a2c4197a46a6c45966b6c2d0a22e18d342e8b33d50b2125419c83525a6a1a4e85af673051164ce7629afb908b59585e8b1a6a0b4929b170925892b2b47841a2ca910e5896d469b411695ac692689527d079a7af50b150f72c4c1a56909272a52b5abcc69c5e9a27427692909524dd3d2782c94858d31169cc2cff4be9234c30b0c639a627d170b162ff9588dacc8cb0c41c2e2f2d08b41a0263899a5e8b4ecfb1631dd16c733882ce433a7d0fa48fb12519da68321649637010c7468fb33a7e2e5649d9064592542c8e06fd (by decide +kernel))
         (chk 9 5 3 4 6 15 0x085a468bd148528a1454a88f9c93f5985830eb32b29e470d28a0ba9f85a4613e5d22e3dd365a1ee42f508f48cf3a6c9415995c2deb15087c8e1a12d4550d45d1d390db598b859a7517818456b30d0b32ec5d234f848d17599a65d2352afd09527c57a6e425146164648d0ba2885d152b39015363a9d169b317e87da665788569d144fc2c13675a28b329c9b42c8e1a3cc34d0b0d9e8aca549780eb4d63d162e8f1f6699ee5a2c4aca544fcacbdacaac93e4992b2110661966255a609f34eb279255271728e9da5a98931908793cd3d4869aff42e2abd1fa1fb532c6960f648ca9a393e9cd3c48e1b278d83d891abe8a712a44996b564f7279590f56c9293e9ca1e4e4852724e50b7b91a2c59a022473d4de1e1fa21d653e50c526be8f9c84fc364f1b13e6391647838a2e86565450f6c709e59a8a3ba2d521bc4ec3d4531e4f2b61843c768b47d2b1212428d13390dad1652cf71073395d0c9585793a7b28a8b90a4aa92862bc5655e7b95c9de624a8fd248faf52112792acd0d15225e96c5d253e8428f74b5991e86a2c47a1a27293c95671b13a63842c3493a752604b8b9c55e18d9324d252ee8b5388559849c768d4bcc347cada61a73330c63863a349d2c84e964b347d7a5484593e3ca34cd166bd9089ecac61c3cc49a7330c739869c44ad8634e1a22c2028d69a9c1c85f348ea43b0e46524c74852b7f87a964b30d395a370d49a142f63697a3e455e611b69cce56186932566f86a3c2d74f4e99a53d2a7ec95361bc61d65490f34acdf1512f2b2a4ccde60ea2d4b32ee6e561753f2109d25469976d622e4acac254969fac8f72d22e45d3311747c3521acce4488a6c86569c8c3256b313961a669b42c8e1705 (by decide +kernel))
        )
        (br 121
         (chk 9 4 2 3 6 15 0x040d232ce23b6723deea3cad370834f83dcad5e4ac63a3d162c654cfc573dc3b9ee4690e854dd3c459fa1279aa7c9726d7a1072b08dcacee419743593582a3d4ac308fcd44f895c6d17054692702aa147d249034589ba2e366b5e845b1d272369392f2b1799790f03236235655e50b2152a9c428852573912b46913211894aadb352569acf60a22b6d528750a74595259a14548f759897429763ab524e66936152b5335358e88ad34fd256c28211164d9a5524de6b1d52c9446d0f4be3247e0240527486162944b922206774854a27238c0d0b5a9ac909062cc9ba4d6a5d1e63a1371f11947c9b9789f26d2abd25e4bccb1d7e92f2161a57997c7452d4e599372311e2da172746c12e9b42d7a0d767069a1d151a93a6a1bc8b48e7a31c14a8ba6a9d2729a38a4e9726e3b2b12e4f93d21e9f4756625d0f4dc7e0a5344a8389a69a29e6952434a55fb05036a941a6a25d97a0b1d92b444bca98f8518d843e6b1f13522e631b4654a25e4c63691bf44bd4aa293b4a93b3fd4753d2f2566b195e92f232584bb672150f25e87a9c9fa1ec74de422e32112346dfa2c33590af59a256a708511e4fd654a8710a1c44b9aca51e495a157a1a51b2107ed651e42caca5d475e8693f51a958a829e7faf66691a4229e4b48ca595c55624852f13b7ecd414b159dac64afb (by decide +kernel))
         (br 146
          (chk 8 3 3 2 5 14 0x01564bccd499353a849a3c4f6469a94f4f11d3d5262670d9ad0c919a621e8e9752355c7c16b68cf51f2b8284d602fd02d9748b34e3a3460a8f5282450a4aacc23e859aa9c123358ba5654445ea3358ea3c2a31d9aa470d58c0c4e49b30e0a06d52acc9b4363a5881572b2569f59a06979a7051ea5282ba54a4cd2156534db0152cad660a526e02b38d93b2ce071d1168187f26e1ab147bdc4652f479211466a1fb35276b18731ea958eac71fe6a8f58897bf48dac646fb (by decide +kernel))
          (chk 9 4 3 3 5 18 0x01664dc15150f75596647447526f74d869cad4e09382a6e1f0d22e6984f64f0522aa506f24d2b8bc756623a52c0cd353885b448729d37011278e822e7a8ec15fe167057b834e0b0b0c37f9a72b082c2e3a8ac5c214cd11ab525ea58ec0e0213eb307bce6561d68620ad1126b5143a38752350a7729ef729e3a589439ac0c3789d1664f9370522ab1ac89f4766b0b8692f2c4f70c3cd5a258bfe328f07527cd181901434ab26c26e37acce669a3e16345ff1f0bd669621864bcb186cd44d563158b8808b18bc347f8a7d1d17ac89158c550afb29e8f915214cd13e42a552f7da1e12fa2bec40e8a8ad662e4e5452541a30147cfb42c8e161868fd2dfe21e47e5e0ce9f918d15852f8bbec052cd4bd0a1074f26d2b0d02aa44aca165e45c4ec4110c2d2b0108b91e8fbd51b7f846cc768a6c405a28f22e699071f85886a9c29d571f8184b98e69c7d2f13e1eb6723d2a1a34553cf5978f566c5c14f9fa069999efe2cf01a190197a37237da366a48c47c7b4561e4888f4fc2c13eb38b855c5e3e0a39851f17a1a3303151117698f6298ef3926c22c7d47a7e1687c34ac8639a7358fa5e4d65a3d44a9233526b150ab43c919a814c91b0cd672858b9474e646fb5890310e33ce485a7c45d668f9233fccf0f13958825507174791546c5662e95339399791725e6787bec8f90a26aaca552f215f623f3512a5365efb8b8874bc4590e4aa3e1701528a50b34291f0317a46b448f936818acd5d4e5988d47bd43d44994f4347e072f049a9c6581b3442d034e859468610250ab18e91d16743d1aab2ce0afd (by decide +kernel))
         )
        )
       )
      )
      (br 104
       (br 90
        (chk 8 4 2 4 5 13 0x020a7c8a58ec0c8a8b382a4a5387da4dfe22d0524af70ab829eeff47c6c42e96235154950a45c579670b4bc3dc357a4852f020e067f4992159bd459c96527c842dea4ad23594a695f372574593ace0b0708b2a60e9c9561953e9019da5307202535154160ea58d83d4e28129486a3e4d4839d882a0d4a7aa7c0fa83869eb3921a4d67620505529eb0185939216a5406062951f11f08b379cc2e3aa304ea7d2f92825721a6c1429c4fcae9b259385391e8f853cad1f3490747cf7057f8808c1a565d92c9c9583f974a323cdc41a5c828cea712e25d1e53bfe3af3 (by decide +kernel))
        (br 89
         (chk 9 4 3 2 5 17 0x00d68584d4ca8706b93a373d61827e62794da644ee368fa3252451a0e0e8185b46dee13f63878829e61640cf3083c14e21c5fa10f9abccb60bb350fb2da171b3f50742a7c8d8834288dcd4e221515858877ea658610b48c6c519261c428e2a10e0a8348c1c9a891c1e4e19616990659190b5182465b0782bf55e4dcaf1353f51b3c9463f60a918e828e6ef3082a9f1b61bdc799bd36bd020caa48a630b1e693c3e6a4d49b0fb9acf49aa8dfa12361a141869f7b94735869310917cbf64a0e257af449bf41e6655e9fb35207258ea744a47d8385360f0b24a9b22e4da6afd0558592345d1d155fa4d9f53228d2508351ca483849d471d7e8f728e16994ebd48d946939ee94883c9e468b9194a451a7e93a0e161066187f2428385bcc87a171b9a88f0fe85c1c83893a3f398588b9fe06a37a808b42d364220d470746e2a10395a032713795a1e23e85cb49b94f4d93bcca986f2572761841c9d3e4b4f51159bc9c93cae170706d24446d1e2781ac9c214f3369fcba69a68939a65a4b53f258281757980bcc2875192a160459766e93d351f1634fea32579c1447e0246d392648b2366524e9ca0e1615c6722c92c6d1f81a8e3aa5 (by decide +kernel))
         (br 85
          (chk 5 4 2 2 4 9 0x086c85251673ec91bfc48d038fc152a0fb4e9e50561bf452a3c42e3ea3 (by decide +kernel))
          (br 87
           (chk 7 3 4 2 5 13 0x02f4990434e2454654caf44852f2647b868997aa7497942a583848e5e1ae0b077eb0c4ad0f7a89aa770b26d7a22ac38d81c586f51861174a6867114b41c2d7b1513a274935ec360e13b351061c5454a94597af5fafb15b8384ec9d9aca75ec1e361ea8ed2cbd0992f4a5ad8bd0dea535c1c5ea6c9b893a952383a0e16a3 (by decide +kernel))
           (chk 9 4 3 4 6 19 0x010b1b25c799f5f612b49e6af341845cdc4d48b9bc2c3cbed1e3dc8b12d829378a9e48383b0c4ac47a451f79c742566a2387f3b84c616fd4385b3edee9b08fbcd1740d1e40c7cc6e0e41d1f859052151508a9374a60b1b3ce0e818ada6293cde168f6189b90548a3e3a0459b90b45d0393a450620b3711d9ba3f0b3dd36a301ae168f619267d90f4551d2f53625a2968390cac85a0229b892063249cfb24f0b9693726c91a172b82897a5e3ebd061cbe024066e0d65ec04639163f92e5ec1425d8665cbd82a0e562665ec14994da3f1d7987d91e931157d8fb12b9bc151ec30de4049b96e5a30e0a8aa3a9b8d89f10642c1072942bdd217a821507218a885a2c46a1424e99c2d2b638738d9168f82b0e0e10579a0d071160ccd62373741d0382a3c3b9ee9b9281961642c9aa2b3b0fb1d8085e90217d3e45c2d8737046c16b611b058d844c8d2926e37c1515858f324e6f5ec1c3191d85c7c3f89bce422f3b49e5a82c1e1641606830c38085ec0483858bd47de69b51a941068b08ea2cd2f37f826a6345bcd4a119998a322e364648b87bcd3620e041ca4d7077aa3440d1a4350743d1b0f335a1a8da15fa990f282840ccf2b087c6c7b1accf074288290b0341d46bd0854d5fa2f52b8e840a8e4a28e1a40d077aa748392b1428527e8da3e0a12395c0d0735a9586a7083b0cff7e87fbf44c8539f65b2748d94e8d7eb0e6a9482347b79bfca326c14343e924ad0f2f94d80c1c7990d429faa746b0e0a0fac307d938288853b846a8c6f214fb0761880a8cc74d89ba4b4d47c154a1014151e40d0b51a949b09d4d89d53b0e3aa9 (by decide +kernel))
          )
         )
        )
       )
       (br 122
        (br 89
         (br 81
          (chk 8 3 2 2 5 13 0x04b50192c8c121b2962969fa25a3c9fe766b1fa58a2c9b91c1c0f3179d84ccec9da46949358e9e44ee468e93b8ba741e6962b7e833cec7b3f84eccf170ac8b83365d8ec5e767f45c0c3dd4b4ed2323e2934d93a4694a3a4e5ee7da79354e486a1c1fa96d166a86c9c91bdd074c94f47c91a1a94c1d6a0ff2d4c42bd4f9494b9aa4e96bf43f66a98a4f0124e9aa7c5284cd2e6a4eca7e6c4d69e8fd2c4d697437ec762f0b (by decide +kernel))
          (chk 9 5 3 2 6 17 0x01358ec0c40e3ad309aa7f2387a6c14b1d2973516229b274f8d329b278ec16561873f47d170934e94a24d3529f177b95d4d5629dc76060b18ccad1f095d363207358d2c3993ef79ac5df68f14f31e3a544476baa7b4e5611e95a76a1c767e26a94b4e3e51c255a63fd5e4653c95a9a2849aac53d8ec964e2d6a12744791c28f35a79fc55c9c1952722caa14f45db4653fd0e2e2af2b09d34eae4395e9904ad5c87a788321d8621d333f26a9889ad0c8f2650526ab18ea57172568e91d4ae2e4cc9e1630c82a472508ba1c5c4e8c721d1614ac721d862571911995cd5318bc2e1e0a6d2e571913f9c89fb1e560733987c2c23e969593e5fe1f1748df6d51219386394d57e4a9b14e5364b2724ad395820695485a6fb04aa92a8bec9cd7d364f490a752569cad43207279484cbdd432ca6a94b1ab2b92a9ed349e4649c9b0b593937299d813a8591a7653e4f49099aa820507274ed234f93b4b44a96a8f265930d0afab8af12a9b7b9a6083bdad64f2b8594b296fb4aca5d0ca594b57c2e2f070af13a6493f4d54afb1599ca5a988879aa642666a96ac63e8a8a5a9e99938b10c39fa1c9f8a6a714b53d3b818c327f4f85d5c42e9f272af432622567224e87ac4c986c1e461f63da970324629693072062774940d4348e0e26616c90996a8566af4f29666c7d278584ac0e0f39948fb093c0cfb94ac442d9a5283ea447da3c8558932c9085a2a852169552922255330129ea4a32928955790b93a7c9289dbed4b07322617439ac3e2e55c8f31d2713a50d0a479294cc5c1ec8f81a9c8b95147e1e63a4e4d452e9f3b49c9ac94a781ac63afd (by decide +kernel))
         )
         (br 77
          (chk 7 3 3 3 6 14 0x09d12f3f49f858c77da1e06a9333390a2c96925828f290b1c919330f83883892d5265ee41c7508ac2cf73a88ec2e6e83b1d46a5086b260e2849510d4ad9ab5a661607946b2491a52fd04fcfb238692366a65f6af1634cdf6061b1e16fd879fe13263cadeeab1327da3a87899c2cfd2168ea3c3251d85a8c9588385a3a9986810caf07526a5c418de8b95b54fd0755e45287a652a3ec21a7d2553247c2d3eb1 (by decide +kernel))
          (chk 9 4 3 4 5 21 0x013e87bec4de168b89716a9f7d8972168b47b0c19d275aa4cd320645a2e8591710f90cad064dc837d91e24285a1f2b22e4fbec43d1641a2e42e3e47c96c5d29465f6c75592b2acd3069a548395895b0e2f0b578830c7256164ac4181aac0ab2ac2e5a20c319064aa2c9d25e32fb58b542c4ab0ab5884ca4d6a4d5872b47e064a42950a4eb0c4cad44788b13a3349da3a3e3227cfeb125245e6aaf7d9034847d91ec769c9421e052a2e5b0b4fac44193220cf6af7d9051297da56af15e31d2923c563dcd63d8296671743c4e6b680d0d168d1334f8b104492cee41916af4ce5609957d548f22e1b0b40d860feb54982f99c83092b558eaf69c1c5aa2e698204838b91d63c2c58c0e3e2c4b518ec301fdab0b8ba068b478416730d45c82a428b92981ad4b183a8c3f4959467eb1c31e5621b2ba89fb076188f19c9f0b19386d19d1eab0b147810220d8d514291a4d52ab132464a949d7ec7c97a3e47c9da5a8c518a5a8f1748d1d7ea2c2758612f8ea3e4b2b2564acf61fa95ac517078184be56c30494e32b6381acce63a0a86cad8645c1da640cc70b19ac5c45c8b9272f9a9a69911f81a5e30d4b1474dd3f47ac49a9932f8b8954be46fd21e22f29436a240c30c8b8195f2325f177e895906c369c1c94887a469f45d8621f351071958b55f6a7 (by decide +kernel))
         )
        )
        (br 125
         (br 80
          (chk 9 4 2 3 5 19 0x01194c616b305d90b0ca498e4bac41fd1922d628f05d4048d79883c849a07f58d24fa851e683a42991219d84ad4e52618f323d632513640c43df24653741d0342c52e6292c3d528725a7912527d176994f405178d82a50f31879252a6072f27a4894796a4a4954af76187ba943590343c3bc5d0b7bb0d564d43fa5421da62632d43d073fcec42d0a464f24eb0c13f45bcc3ec050e9b5981fcfb1508326c873c92f191153e8fe41c9418e41a965a9ebfd62d5054cf62a22f153e4fa10e9726a8cc0c25e6743c6c94bdc7c9321eed5534f9a2c9421ec627a79cfd2e18e37156187f41c9926a8ca8b25579034844945da6cd4989fe7b8ab19177a4919838619667d6ac2d4ab50919e63dd8e4a2935922e87a373923e98d1426e373d072409894c53b9a89daccab3f883acd372518e45d0b59cb4236b345a062561e4b841aac8763c65aa22f254b497c84929256a9174b51e799253ccff350b50e4556ac646a90679a5e9b12a4081175959cc5e683c2d4a10719079c85196390781b0caf4688527b2d08325d0f6a88347c644d65626ec72525a92bcd6225a79a7b2112b4869a45c779a91720cf340d0f3f937254cb34819032d92e4793a10b22cb39f8532cd2a995790723d3611e41a04a3c3c4193592ac59b0d (by decide +kernel))
          (br 83
           (chk 9 3 2 3 5 16 0x00f912b0f398649c47320c97bcc096f327cc98dc8d164850f4bd234baf42f60e48dfa6ab1c3f445bcd660f348d66fdaca429791912e3c891cbccafd5ea9426aa946854a1daa153151154d552242c725e8b1918e43c057a21e979e43ca8b192244bd153ca4301528fd14b45928b1088c852f2a89f21443cc6364baf61a1bc8ccd442c8c7e9e5214eb0c04999eb3014657a121a1d1497bf42d69b251924c9734a8d530c992351295cd4097595e907225fa2c66b0d14d6a8bd27ed54d68b198b883897cf61e2362e26e373123625f311aa4ca561f3525612b9a9c49b8d89b97c35f212abd07364c1c8d94a5891a85044a94c92f5fa232bd8399c839174667e99851d495ea2e9fc04918db54869253e9124aa66462f4b50e26acd4fd07325d7a9b16a6182d5aa4c9c66a4d89ba2c94515929ca567e826e9fd0d17b19de6a2544acdc55cfd1b56464d15370d09fb0d224aa731988b344ad2fa2846a6acd254a2cbdfa0a97e88fa5ef35e8833cd6b450a1c35195e8878891a7c88d12b23445facd3890122a3f64a3f60217ac986d14878649cd3625526cd4c88d17a25e9fa1d6b4512f4652588b34f6af1061e5e624cf34452a52e020f35ea6c1f254d0d352369b5ecf45253d4ac1c16a1c57b0f12ac72c5e6296bd8da7f198a81cc8b5ea1c12e9b13d33a2d7a9510f4fc838cac5aa48423419c91889ab359ea540ce8b24c29b2b4d5235ea0daa0ce8b254f6236bd16a58a2d1f19192514236399a57b3d6ac059aff (by decide +kernel))
           (chk 9 5 2 3 5 18 0x009d8f285c1d927ea5441d2a0578da0e8b43af42557a9d1523f83cc5937a2c731fcc74ab54f70a96a8494aa7307d4f9fc46e7a675a9222169921a852457a232bd1199e8fd98a74f20e2499121c4894c93ab510f4d4e2bd9088894592ad48ca1e48a02bd7b887c352558b0c26d071524d9a6b19d90b0c77ebcc115fa69845a1f4b85952873de623dcd513b2c4878798ef31e6fd08f3ce76354f21a634d068792b79ced627b9f6321e73b106989e443bdd2144844a76f3077ac90f9da1c96913213de025fc43d1d1712b564ce3cd1141e2a3cdfac71e66a91919dfa83c3c41d4f7ec0c22f2511f196a9197eb4c8a90b266b22468d90b18ef346e2b59968995e879ca50729e2468dd3e6e216f343d8e48d3943e0f597e9ef314aa9449895a4b034e8b2c451725a91b54f94a81ab6d1ed313b93b95a749112b8d9e640cb1c3d1b3de220d518ec72b92a543f8d52c69dbce1e4b4918ba24126718881cd1ec98dc366a12392a1b111239ba0e39c6c123258888191b1c88bdc4ad3d839e61ed2588c3d3626f1b21f1f20e2ca39cde37231aa86c4486a6a92c5dfa12a2554ac70f39a9fb0f1317e88fb1e8a96c04f711141c88bdd2a4ec361629aa510f4e92b43d2ad506f295ab0b23723063ce50f46dab3524a495225a89d24c31cd33907bb693f9dcad0f4a94528a559063ca554b111069a92520e76b18cb34277155e93a255254356a222954949cc659a33452a2ac71195dd6a0ff3542d9a870f94a53d4a92d486324ae4b07799014f427d595e81e53e406b26752a544492308138c2d2acd7e84d4e25a9fa951fa294b5a2c944f56a4f5fb01222909ee21f3b1ef4583a370d4c9451324ee33071454ca0eb533466a7452e225165292bdcf6af (by decide +kernel))
          )
         )
         (br 89
          (br 134
           (chk 9 5 3 3 6 18 0x03f445d7a4e8938cb55225195aa8c484ee95a642162217a40a54897e88ccdc22636abc5d2751b343269e4c5329b10a49d3e11f277e89ba7e36c3047cb5aaabc243555a9864cc9e1669a462d4c71555a8935e93a4aabcd39589908924e764cad4448479131b42d461fc91c9c408f637c2d2acd2623f64624695929329b64838866b24b519a3c96b238d9cc1e53a4a9425a8f62ee4dcdd234cabc47e362d61616b1b42d9aa34fc1c18705047c5c93c95074dd9a1379ad652726f0726586335362725abe6629f05ac9c47cd59ac98d8a2889938c345e729f07b66b26164943ca6416a434f90a5ae0e28e9ac164acd26e56f723e53e0e92a5649d352ef2b09aa56929c52ac90fa9f88844b243fa7c9aa3692cae0a13f4f22251d0d2b8585ea0a95c6d0723d0161c0c5653110a65d6af78d8cd09cd0d9b078282167a6684daf4c998c1e4646e2e061a9aaf9ec150348e4e48d039dc3c4790319253d3c27d0ac312b2b33729e5091339828bd2c66b1726a4ea646684ad869f429462bd32b58d8464e2cd18e1875b938acd3e6e484a323d6b0b047d6c4dcfc28e9e47cde165e54f8dbde2207149d9b0309aa8f3753e3663ca8d1d3595bde4b1d (by decide +kernel))
           (br 131
            (br 139
             (chk 7 4 2 2 5 11 0x0914049ca6e96c2d2314b4154d3e8a5a4ad5968949c57b2b2023f6329687ea564a535111239cbf495a3680c552d1167ea332552cec4ec8b91a564a49527301a189ba77254e5fa0a5508df39859294eca796755e77232724fc2e32cd09f8da1617a8593f153552a46c96c2e424ed2b46d0b66cc415363959433f422c9f24c67378da06c3 (by decide +kernel))
             (br 97
              (chk 8 3 2 3 6 17 0x02f68b087cdd169b49c8c9fa1ee63ded372301e60349080cc5639e937216aa5a4664a7e8273531372329d24a1c860a2325653187d25219492d0f47e96b3113934a8f257cc6c1fb232473d4e5478dc0c02ea472150912d5242b518e87a37055484a5236692382b1d36103afa6e24b3d7cd3426e29a8aa19e93d5152d8093d92c151193cac25a39bdd068d8abce64614349938a2cc48a9595160b499b85ea4f218082af0157a637b22e570b (by decide +kernel))
              (chk 9 4 3 3 5 17 0x13140412934d2aaf9e93d8092113e9b98b5459e620a598a55169d896a9543152629ea52fd0cd969aa4a5fa48e0a4ee2a242cd4ec82c8d162463e676951223e51b40d2310388a362f6468b4ab3440cf9224fb279e89e88b1293e67a7d6a93aaf09b9694994a42cd26e66a5a26cd342c93a5a7da4a954226c4da42552468589ea8af948ca2ca47cc2cfacd052c9de6a393ed52a642e9a47e7652a4694bf4859e7159893b40c3cdaa3cca49f62b0b1e6a9ca429681bcdaa7ec8c91c46334f2964c51649d11698889c4fd818911a690d3c7ea4f05262f98d8fd3544154a7e8cd1fa82a441e4e69f8dd3e464544151152c9c52889b597a535155ae4eaf2d6203054464ecd95a9c4a59a10b40a521a93aa190921041d9e5214329a48f92572998a0242d2944632cda291f4851b48c93cac536422878153e460ff2794a320b2d0ce28ca5622cd9e92712b66ce428b4366d24a1a4f3d8291b2564ad3d9d9010fb4d4f64e2052111d298c8a5d25214ae16af8aad482849d5e669f2a4d2c9b79aa62721fb3d948a598a4f4914d20a9193a8ef98d9111318dca60629696d7c12b5fa49fb6315214a9b669496a9fb311493f697459189514d9193d3de521375166d14334a5afaceb593d5549ed360aa98917c8a6aa33788c9e563241654a51767afa946694a88c9c529e69496528b29af9fa0f6af93d25532923f55e4dbe458d3627aaf222cd222a593cae7725 (by decide +kernel))
             )
            )
            (chk 9 4 4 2 7 17 0x066d748cb55372969dcfc9b2ae455053358e30ca8a6b4b9b84758eaf4ec4766e9b9fcac335314ec4fe4a7ec766e4dd2ba3c6c44a328e919233672d9199d8f62d5498d93d33416d5e4ccec9ec152520b2d1516864a528bdacc74b5a3a92cd6572704a95e562d4f64d87b4744756b192ae9b51893d1d3127e90cee371f12728e468c84cb0c246cd9ead453657258d826aababc9baecac61c9c4ac995a89ac8c112ab5488f545779acad4b25095ad6f251e4b1b8ebdc3344d452a66571d9284964f052962a6631d8dc5c334998dc3c30e8e4ae4e8d9278ca3e232cd1aa7eb0d2791849daaa50d53f5121124592ad52f632cd296c38b89fd9c52e863da369adcc8ba7e9391749d4722f97a194b8fa76891868d9271f5aa1874749cf33554a1529aa94a894acd92cac5289f93f45b5452c959a28af37b93b51c64958cd92cf63b0309fa6d2b988bd9389559c8ca3a4757b3743c22d2a0fad52f55e0da57b563a99ae840a7652a4ed50a31b5211129bc6d4b1d26a98a3a93af43b83fa428110245912a5255aa51b345199a2252afd8b88e9faa51318b9579ba4e0daa526d2195b5452826eaed59090f3523693887aad2721daa46d1f0524ebd6189ba3e93a565199252b344aca54c5275ecd49587da292b93c141beae529192248b79a364793251c756b0b (by decide +kernel))
           )
          )
          (chk 8 4 2 2 6 14 0x017acd4152195946c308f5a898d4d1f50c5497a8fc849ca8717518a7a56bd2a5871b17a27305494fd8b83eb16c71522bca35e8a34de2f1b1aa15ed5668c72360a286af5e9532b61c1c30daa82b4c24aa4a6a4fc9d2f08eaa2c72a8f2699ae964bd3109ea629ad2e469bbfc48c57a432fa5c75162bd364dc4922c0cf4f45cc44753d9bc863629457ad457a4e8daf44bd4f63897aba362f64e5a9ac415357f93617a635788b52a54132a5619e656f3050e3664ad423ea1a152b8e91b20e8b4ae46bd668cd14b4ae6abd6189c92398bf52517a50dfb3508d428194dacd47822696fd4c89990c754b03 (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 101
     (br 127
      (br 124
       (chk 9 4 3 4 5 17 0x014e8faac55a341dd3d68827a43d5e3e95b455695089c0d0f53847d2b29a0e8510e4193e87cf542b1050a7c28e362633d7ba56a76181d50761889cf50712a4ccad4ea157b54265356891f29c48da29f13e30da2995791f4ac21c8f3aa4424643b453d8f86743d2b899f69555962cd2523ec9891328c5049989abc87a9c5791322d46819034da1ebe47c3de2731a1cf5aa58c9348c21c1c522af27d331f18e8dbec3ec9f85b365a47c16355958518aa57d563f3923f2d12b29075aa92b31139688912154e96aadfa0b145b1c4598ea725f1b2bc1f5529194d948c79690b578a72a636fb0993f55e539418d9234bd41638c7a1c7e2a4f4c911553aac4c8f72bd4f1f27a46b463aad13e5488110f3ea3422536c92464ed238fa7c4088f6492647d3e3f4812ee8fa7cfaa911f4456d3ea624c421d367d648af46c91c7d3ead0c73f52b89aae8211a339526343cad090cdc9ea9aa2cac8ac8ca6cc4c6c9089bdc456a71b64a1c9308dcd53d3de565690f2b51b28b2b89aac40e3e9f53813d8fa1e2aad14d21e36a715e22b1b53b242769babe4213d4d55ea38fa464bd358da7c2b58e878a78daadf64a52346c0ce8798d294aca1538a14795f132370761b14909f622628e7d7bcc4cda2855b153112b629431f2368fa56d19a887a2c9aabd1b0ad5855e4a6371315ea0a6b1f8a842ac4ad0a3558559328f2b42b556a789cc446b463ab5 (by decide +kernel))
       (br 131
        (chk 9 4 3 4 5 16 0x006644a4c3f93a668ad32636a728c1a8f3505aa1aaad4cabc3cca32764e13294cf54d41636355050fa4492a330de4f4920de33266827d86b20d4761d9c4152961a855ea91063cc26ea78cb5499246c3579051eaad0cd56a5a2b662a0b54c38d824de6b169a2c569724e941246c318a7abed5e29ea73ec992bc1e69e57a8ec30c5c9d06361928718a66d3491c147a92a9951891abc30ca96aa0aa0c6d169f2ce62aaa7e854c85235389f1069585891e1c8327e3e2d4b395259ea2629538fd069615a1fa7d589734108fc15214f48fd2e825a90b61abc22282a54e652d5ea79385892a6f22c1ab4131986af01bd6262a4e8266d869f8dcac3162a4854f29e0a888939f4832263d6824bea62bf4190a568b0f245a6ca929291a5622e428fabc15f419386f28b23978899ac959888d534a11bd5195a9daa1a6918fab1d4c4a5164fc8421715569fb4125a94bec5260a15b218a9faa70a385a26a9a4229c8395bd5622c4958cc62889a42a96a896ae4d512b0fb0b9691af5256fd58d052612166890dac8957842d2750642d54555b55056c85ab0104d92aad6acc532c7063a7e0a20a415522529199d4f1b1ea4ca2a7e8cd82abd86d1 (by decide +kernel))
        (br 138
         (chk 9 5 3 3 5 16 0x049cd522c9912ab10c38ca3e4c9f6af27a30d464aa0a4c962a713d7d8af808fd9888fc157214e7ec7d2a2c6320d3939478da6e4dcc6fb28e93a6e82b0c46ccea762a7c27b631fc7a87f264c70f28d4e2c463264a9a255e1f606731a561e3ed4763051569ea4d942448ab2252a2c2ad404f54cabd523ecc33d41e64e49c9b3f8a3b0c64becce3ee6f0f10e2175749c9d89993cdec658d0b2cf2349ccea303cb54fa2c50e162fb0ad469ea999383e992ad07d569424aac66ed304cc05aa2247d284449368d6292a30e3248dea2771f14d64bec80a1e50a655aaf12387a9d3e4ec2b6323e9eb37232585354666eaf15a388fa2fac66987b57a1c58d4d8794b4deda2bcfb9a850b54b18ca9d172115a2249dc45f68c81bd23412d64588c965465765e25e98891a0a1e262ba8b50642ad1f6a9262878a34595ea76a8ad14715a7ad0535468ad88bec4aa9d5629236a84b92425590e53ab44b53e44d55a094f1f12156bec7e92d35443ca55b1916d486523eca79388b978fb083569f48b292b0a365af558848d438f9534862644eaaad08756c0421c43d4d2156cc532c7015efd4fc7e0a9492911b53a655a2bd1b5a85490a53bd586d1 (by decide +kernel))
         (br 152
          (chk 9 4 3 3 6 17 0x0042d5713a2bf4b51861f6793dcc387bd42551f688d10a73dd5654b0dea0f348c19c8fa7c0d4355a36a70d228d214fb0d8a5acd49a81d55614552c37a8750eaab5695f1d43ba3c44d4d54881bdca31d51e3dd4eab5ac7412aa746895a368d18e4aab5ea29dfa2a4d12b4c78e8628a72d6321531d7ac0d2b34587290a727c951520c68daa53e47835cd54ec37a8831522258647c756a9910f44ca0a5421e3687a7d8a0f64fa9c8c91d534f390a56c311d3cd135389f7db1c995488b13e85a8c53bdc952648ca1c22d320df2d43c4c1468d538aa9f49b4f90e27c89b1c37a9ca6a1d0b49d33211162554e23b212553f2b5683dd37134d443c645391ea95ab544a8a6a9e1e5043ead45a98a7aa9cab1567aa52957b92d5554d93889afa49e7a43e9ad50bea655a62cb46a96a5388b89c764229f1b25e4a85f151a69b48b25636a715d09556a64a997a7c5aa86870a327c54552a77a854a9d435ac7606c9 (by decide +kernel))
          (br 145
           (chk 9 4 3 2 6 19 0x0894dd191fa568b13e8890ee9bc849bcad863d48923337458f50ee7b4c9213d5f6a907755a544589ba74997a9fa82833d9c772552b47d56d109930e6a5e49abf49aa1631d26ae938d349cc530a27a9d358c37a9aa3554262cd60209aae51b052b419eae42c6b55bd5a20f367314fd42cd19b862c3c2434153d354e61ef52c73795861b54b119a9a92a6a962a131632233274ddf650457b447ea0a68cde3e9f23a79a1e465014750f619321331d43d62405190fd4a9428cac4c522d3e43cad0c694aa49f22c9c95f49e7aa7c0462a6afb44c4f9012b4f327daa3cc9f58c664230c50a862dc3caf22da21164e943051e4cd254464a2b10a95892b630cd809513e8fd3554d5085b20a4f9458a15155b46870f95951058c9ece4a4a6a52fd3e84fc14c94a58af507ea55625a929568ab3258b1f156618c3948cd28e3a47450a3eab4a5631981a9c2c4f54c9f65398a232f3162ad1ea53a0a62a7c1e53e569e68b14f82b26421294155eab688526736713eb1252c90cd9493d828b52e66b1f0a73d5625ac66068707ecd51d41556524969fa62d043164222c9996b544b4b1a4ca4524fe4e54e62c151d899350a9b55332d4a49692d95c151d8f8c54d496a6aab2644167250e3a2271da0a6ad58091d15a4aa6a18b352271d53aacb7942214954d54eb129a284a7a7b563226a8caac9aac458c8d4a556c510b96b55f6c7 (by decide +kernel))
           (chk 9 4 4 3 5 17 0x11b1869b1ea88aac3cd2b8ea222569508d9abd4fd4755664868c7490bd532af20a2d5aa16aab68a3c618f316e1e0997a98ac33cd5e4dd196990f24282b4c82aaf1b338fb3446a99a0ff2b82b0e4e9f04fcd6328888cb0cf78e82659ac33ccc99091f3d60aa723a119469fb351eea1c75561194753ead29daa2031d4cb1c8e8cd61905275565a85559a82c75213dcf62567bca4939ee4f823deea8cac5acf543818a9132af2ada22ad8f1d16a5c853ab69f448b4b0f3d54881ad4a7939fa061cf54382c0e3b0f2e6a18ab30c7bd3c4f9522a51ea795a6a2ae53c1453aada31b7a8d102a6ceaf44cac59c7b5798b3b42c0c35399b674f98e3249f286c730cf6234cd354c590c3c54827ca9a7c164211a66c14ab689ab1b033512c711ef79592b3463618e2be0b2ba192b224a5d44a5d0e5f1d8091d314479520af66c753531da2206cd3dd0f1474ae06bcc9ca11a26395b4323a8953aac2448d314ee47868a7446aa4a15389f16a810cd95c743dd8b1144b0c4f95261856cad0f5383353ead146c315aa7448cd20687040a3e06895ab563211949d0f46d8a6a92f49cf627b2729e429f3442eaab2659a4650f4451212d62a4eab90b1df74d (by decide +kernel))
          )
         )
        )
       )
      )
      (br 131
       (br 97
        (br 79
         (chk 8 4 3 2 5 16 0x007acf61a92bf45792b7e887cac92c0e5ed50afc3d26538a09735f09d234a111aa322ebe9306f235524288d508c94ea9e3643486a6e4192f530de87cbe6656c93835d6d3368d5d2b0a18da9e47052428a8a924254a4e86a5c3a837a42d143552a30755095221b614e91aaf8289d3f479224856484baa411aa1908b090f5586abd330b1034ac87a664cc5d93c85aa668c58a93321e43d332ed660af315251850912a913d50bf5aa21e2a4a18d99c1be0a90a2c4090e44abc82a5c48d1b54a8d8a29c993159af903f3cc45a1c4392f5511a6362899a1daa4ac53cce0a26c5392ec54659a12f031464b88d25c87274ce1b11 (by decide +kernel))
         (chk 9 4 3 3 5 17 0x04f22c3dd92459a22a5f297097203233ba9c53a4a2834729e463262279c0c4b9052029745a162d4369366299a11321d22d533636a707ecc4245534599a5df21e6a76896608790a4af93ce0641440de68ca523f4f34b5058986ac0e4627a48dea7ea1b4795a5c1ef131fb1b7c89ca1b1b828599471b919e61aaf94148d95a9ebe6f111819393261a68859d8a98a2ac91ee4ebcc99a2c82896aa49d649170d0f382b446aa2286c0c175520dcad2e29af724a9d34492899bdc9d64c344969a43491889e7032232b53cbc6a9e6828214cea94d86aaa4cd44849d1154cad26152d524ecd4c83f4ca88932cd31491c340c6fd7cb55220f6d50fd81b24990ca3cc450d1323d967054e82a6563d60667469673cc2ccdf47163b889e59c8c888d194aa291cac354cd79a5282a464151148e567c891c15153f5a2414a8c8e1a690289bcce6a9ea44dfa4f62286c0c79a23190499653a2742ca2e4235606688a4c161b2f4bc3c2d4cd798a7918a18591b48e0a489194e849d1919b0b5aa5c42d276aa0aa10f6a3a7485a6425c832348982846a85aa0f640a5c89629237aaa4418356334779a2e422feb1a22a949c37a4609162a227d25e9d20afd23552a7237470fa8098a5091213ab1418a6992949335759c2e5625a9ebf424e54cac77324ea438649224090f554cc2c9b95585a469591b112a649e46958aa91a77179b7cde1705868f51d486a2a9909966c15a20ba27b294b5237e95585a84869facd12e21c8b50864a1f2148d1b28a66cad12c52aa089a2a5ca16284ae176386ad5f2af (by decide +kernel))
        )
        (br 100
         (chk 9 4 4 3 5 15 0x043a9c3f54eb127625e1e92acc919aa96a2a86a162433d07779a432508d24aadba96af945410f5f91c354e9b0977ca062430b3cc9d9e75f37864ccef348c828958aa5e1e20a9713d4bcad034b65f130b5499662d43dd6a99aa49996b0d14f85a46b3247034b92b20a4ae5e93206938ce4bc8d4e12734c9791c0c8da6625e470d43bd440c628319f52b0d888c59190d4b49985843c6c4360a91a5e4150d4ae3624c86c8d2f879fd330fa48d274cd059593386a5c2661aa314f17c28dfb254ce47037a8315014ce470310f3f92381cc5369f10b489aa1f5255683dc9c4bc2d6a296f31330b14ba3aa64b50545525799418590f52c9ec565ea92961f5629794782a7e5631480c144fc553d04ebcf2b250d24b53d4955313909233f5054bc2b64697c9482a5a1bd2da09557d9055a827cfac515afd2a49192cedf224e43c8c27e4e0871fe7aa4c9d3b91bec49e169d92791ad4978939fa7d10691aa52f9dc961aaf (by decide +kernel))
         (br 79
          (chk 9 5 3 4 6 18 0x0cd236f5056e4b3b8889d27a92bd52653a662667991c9ca99259187999890df49348dea4aa6c3e925318af4eaa48fa4624aaf18592b3499ae656fd12398849e573d8294749e4a314ada669ec9e422c448e362666693c84c740cbe495230fa4b52150c9cfd2471908ca4f034ac639187f46622ad24a24f2524aa78287f88acd9a2065392ac512d7a92ab148899c8456856b362259c0d0e25e919233cb1c91a8295c6c495337a856942cd47e470315b114d841b1d212a72b256315674708fced2595c4492cbc95a4e4ee3225725319fb2357b543ed33056b1e67452161a0a33cae62a43559505fa4cd490fd4eae44ec360a0c77eae407e7d10d06af4a886a8c8ab1c91abd1b09382f91e66a31fe1a3ed8e24cb348e56790fb868af95a66837ac2c2bdaa4be4a4960a18d0f4959a092b364e7f24e1fd5ed52170559823458c955a0c231c9e0ab923e454a0b548fc964eaf24a55666cd90824aaf4eef6c70add155f4b09964cafd2e829294f2705ca5e4e1e58f4dcce56222b9026d33a6c95621fd338891acd093c952166b54c581818e7925c8b5cc15a2f307f31d0314e99a2d5a548859fb33123458459e445bf6660f24594f3fa6d0b4c8fd4b5a2ad1237ea36859a2b31379192333a36415113c86946a9d9a1a2955148d12b3d12aa287568c3442d2a5491b0523e2ce2290a3612aa09e646d50cd0d590d16aa2228d514c691b1425aa2b45412833d9190b51e563463e1a2a0cee36fd18a54850b168a1222ca8f3b7ec955ef9 (by decide +kernel))
          (br 73
           (chk 7 4 2 3 5 11 0x09dd7c29694b1ebf2b24e89a8e1727ab1e770f20c13348b1e5f0b12f3f880cbd4e4b913878315ea89cbc2a5ea97958975989d9fc2c65ab195995a032f2430f63b54688244fe87bdc62882ac4c53eb1c978984a98b314d81f51ac75cbcc18ea5cbdaa0d53167a4ecb17ec3c87cbe26f9 (by decide +kernel))
           (br 88
            (chk 8 4 3 3 5 14 0x09592b244de21e899bd8e21f211513f4df2b57c8c872a654e5629e66899a621e53d721fe266f0fd95927908b586abc44cde227498793d1ed4595a1a0ce93c3deaa791841c34b343c1431e0a5684954f237e89b4f4fd095a1ea791a5f0d668b50b58693734c5160afd4a82441aa05fa9592c8c1d43a9661a509134aa1d5ef910e0ff036682859a5455a7f598569424a9fc2359a8ca2d8e206ad27a4695556c4d4e31ca93e44ad219ea5a293054693a43a54257274a8950c68319a8d63916a10b527643195788ca2a8b21c4152a45abd72f304bcee87518fb5980fc1a9be569512a41692f918f3baa69ba7607d41d552b51d235ac355e0de953d44892afb10d39a643d8deb3122435153d54197a8d8f0b (by decide +kernel))
            (chk 9 4 3 2 6 17 0x063d0444d36f92bc979132be822469b7c9246390e21646a849d579370512a549294bd5a08d51d0b4bc8b578af4dab643150819fd364b93d28a7dc852b4955ecd1134d8cd4052e2de599172124af957ad444de64644cc4e4604a5e6859bd32ad00faad4ae63233db1d361bcf31233db142850f3da5e4646f1fc9087f7ca648b6683dccd40cde7b4d895c2d2304c9be47217aab52e1ed11056be59a81a4e975a83fd2494a5a92be42b5a68cc84a3a3f2b0fa4586f5051a2a4a0a544e94b545032523f27958a128aa6869cf4a14cca52d0fa4a94211533257c892b4c40c6418d024bd332790bcc7c896a2a406426f0ad90d3d325ac2c3dd223351f4c837a472524a35a655224696ab490a5296a8437a8e91c95f225af94ad19484314fd3fc8d167b57857a266692b859bc0827f2559a4ec3ea549d1528b578fb282af4bbcc3cd0b3d52a1a6670de6b1a6610958d2813e8811f4695aa742a4fe8b579ec7a88f8d680b4d273cc8092b0b57a6566092be4c75684cace0211b854861e1ead331d0f2527eabca5abf1395893accc719a22c95909f2ad022e7aa6d7e430f1ea2968b8999a44ccd57cacf72312209e6f4c8994a9192552e242954687c9bc9513246917219892f11b494ac919390f121a0bdc24e7d408f613d90a551aaf03dc854246a742564613d023da2e26f35384bab4af22c0fe6f0539bd363fa22cd14f135684aa0cf32b479a2c9150456922991e6a71e65692f69c955e28f3144caf5abe412950ad480a655e12d56a4a174811fe924cabe7624a8f8859fe9290abc52d5ea4c9de6b315a799274bc0d0ed5 (by decide +kernel))
           )
          )
         )
        )
       )
       (br 123
        (br 124
         (chk 9 4 3 3 5 16 0x062959324fa354c93167a5690f2b4b515ad52c49a9354451a9c895cd44ee6b0f0a79ec452a56a5aab66c7c42cab9584d87d9595ab53467625e2b67624e567f10e4ac5acd65e9b15e37c2c9d86f4ed598f857e72714ce5a47caf23ca795aad9b0d03ce6b0f8fa1a2b2276ab9a8a0aa6ab81c7c47c359b310ad559358692614720c43c452b6a8955890d445573b57c9490895a4885a3d5f51e62095a4ca455cc59a15a952144d91aab1e6136f324d5a2bcad55b5422d5a15b31799452773144556c59e94513b57d45998af21d6ac9064d7d0f9893d4e63e57d0f9990f2be56ab8685895a5794f95cec1f56a504ab6283facc872bd2156bcc2d4ad459622a4c5799274792c4c2ae1a15649ac4992259a04bd36b14989355c356a3cc89a5e930a9abea74296aab568798895593549a6caf2d62c4ab8895249ab64b1d26262ada147afcc59a14e596628528654b5422592879533cc54d1e62c59e8b58e8911d4c521eb52929c99208b3fa6e1e48c6c9a95f4d8afa6d6b1d4b61a26ca716a539bc1564f6bf13799fc3782a4a3afc4cff47226af26e57c764ac3 (by decide +kernel))
         (br 89
          (chk 9 4 2 3 5 15 0x11b4ac43dea236f58e91d89b242463a1728ec7c24e812e4872651e87d1e0aab12ba6a1a4c8568299f4ff4f12a21d0d4dcfa7da3c8cc3d6209996a3a264b586a3c2d4fb0fb4f7a9fc4d51b475eb0f0ad3d53221e733dabd930b11f0ba8f5a895a5c8f07747c959a489191fc88c7d0b2231343856a6b250d23ea8b05125569255ac75320c52b55e98c7c96c4d9223eb908f053509fd0f9287f8fb3422287929899fe4a8eab51958bcc8e91d8989c9928ea0a978592949492c1493bcc7ac2c94c7442e7279a3b1324a6484e9131b8082cafb6b4a486a6e98a4a9a9271b163138e88ec9d1379d7cfe0f510f354192281264628874f442e9f199a8918689192c44888c94862646616f310e485e629e9bb263685c144a4998d9218990d266171d5783f87f66c944666ac52362d262d7e869bc1490a522be330b14f9ac447a885bd5199a81fe274786c761ec3 (by decide +kernel))
          (br 152
           (chk 8 3 3 2 5 13 0x08ccbc48a821fd33474e5291530f04da4b13afa5e12ea8cbe06046cc69954bd4b515fc0cbe4246c2665eafe066b1d0c72555623443d0392a1640d218ea655a08ca9e6aab62bcc968548f22b652f54b41e65f0d0de3d5565aa3e16020aa526f542c5aa6a2d4853f84ccd6f553b0c21ea97a8b586aac207297aab63ac915d475ea18af51065392e45912c38798112522d870f056536a98ec4d0b90847c2c87c4e5618155a5f1d0cd79a5e2a5270f1eb0b15351e3a85c4d8ed5 (by decide +kernel))
           (chk 9 4 3 3 5 18 0x015a4aabcb50b9a2a3a2a60aab15209b55c750f42d8ed5242c915e2031d42cf314f05216888d5938af8ecd55242da2c31115158649a3a232c3474f60fa56c850f47411e49a5f050a8a0d1e94a1f0b95bd4909e623d218ec04475e685c648e86323e0a4747acd5864adaa8954845952c326c8ca4a56a1c4e43ec7511619e6a71253f9f6ab25e314fb26d2b50cfe03fb15574f4bd1d539ec6a835513257984695244aad8a0a2f5465628f819254ec80b3442d9aad0d53e8ab4be031d179828932ae3a10f49ac4af2a4ab85bd519054a171d6aa258e2163db0da22bc49bd44765e9b11e4ee1eab25e23e4e25f2b4ed5e0ee56c9e2225e55a76f52be3ac907aa3a8f26c7d8e6af58c2ca287593a4a88a3a22d1d87b0e1b4d25a4ad528090f8694f819118f84ee1a156a982a16af139979569d8af95a1e4ad0d21b6985a52f5097cac2d36ba7c0dea1568f86a3f1d15e81a5694a3b136482663b0112b8e92a68c7d1944de647c13d1d43dea8f823d330b4bd0f21f1f95aa48f857c7d2a45a9b211ea15af58ea3f036a9295bd19111629aa7aa3a8281e66701465162e4a9464fba6c844f4b926a528994f8c91123af540519a6c0c489924843bb250f8293313b4d8e882cbe222232789c3408d90c050f82b458697 (by decide +kernel))
          )
         )
        )
        (br 99
         (br 121
          (chk 9 5 3 4 5 15 0x0202d51aa56c948ca232d29697c548589925e1e2662212195b44fb494908a12449924e4b0f5590542c49e4b0f0fe0c5a39272587aad662b4829278892787c9562cd15a25e87ab519588a8c9d2f0b1bf61e2b65e1675193c94143514b64f0166c745bd1615a47a32b1a88a5ddd3196853e4acd414115acdbe932d9389090c5994f245563f455a35192b4f37515a58925475228b5461e0f2968a8a6516ad1aaa725a43e46495f2b197c4c2327ec3c87cbd161ec8cc3d2612ab3455194784655a4ac8d151f68ca349da669ba4e4cd2b91a2b110ea928369d48b5691946c744ba4624e7b92a03054fae494822499a3b351d92955292b12644c9632507750d15a3aae2629c992b4cd242828fa8794e4488723a99599218ac94234992c62a85bec4c8486d65d8a896d2647139392730ead13e919f30545453e4685a2a9aa3b0113982a3a9292b8a8ad475257c90b4ad13139792726a9f24a5392ad512ab111a56c7632af (by decide +kernel))
          (chk 8 4 2 2 5 14 0x0d11ea9f23c3f90e4fcdc44d1915a996a86f2bc56c3489c65632f20a68848d5e89912d54153298c7c4ae9e4fa4a434f519b2544e1e053a66a12652566c8e3e1f49b25ed313551d27558a8cce16021dea97a3ab65f4d24aa393285acc4da324944cc7d191298fa32ad24ab366a4f236a85e5438e93385bd5190797aa170d1323d60a26616b32924164a222798690b8c93313f055c86ac95198e9334664f23588fd091315565893e56b342b55616d3f1d11d4dc9423a8155c4df30315a4f9ea4e491122f527cad939238f8ad0733cacd158791f11393a1eab1274795b143312b698a2519113aeab63e0732cd9a1e5633587c2c12a4b55ab366c44232465fa9aa4a96aad3749d9a4e53749e27236a8b124b1f43c87844ced234f892a8d2356abc21d5a435622242ae732d8f8435324891aab87b35f2fb (by decide +kernel))
         )
         (br 135
          (br 87
           (chk 8 3 3 2 5 14 0x01664fb0c18aa6cde7627c7f29d8697be42ace64dd3e3249959c2c4b94e12a978a79e99b3509f8ac864e2a412a6766be453851df2cd49ece6318a568508631bd2b3d2b5aa1e4954cacc64e82282cd4ed2e2d71593a7e3e0f4c32920ae8b298fd2351d449361675708b62d1e7a08b5392e97c551d5683aab44a6aa953bbe4136f928693c8e7a50c56c9c599173d8ac86260fac927c2e93e30a7924e6a93ecd2556691cd4255aa6493e1664fc9e9a1324a93f278aab7219284ed2a97cd40b34ee7b816a89f9ac8632f3 (by decide +kernel))
           (br 75
            (chk 9 4 4 3 5 16 0x04ed9aab03153f2f9a8cd456420cda7cd622314cd1e5f2c31113d5664aa5e4459a335f2d50434f597ab4f6132f53f50547616435214751323e8ea2648be42164e9085f49e163464623b2344d363446899d73055590b4442e5eb1d0f92047d629ea26ac510b0d26af52ec8408ba3cf58a4cc3f9292ac752f9313f4bb474be3b1329a9ba5e9e9fa7aa227911a13a99cad2f0b39aa73234f5377a87f4dcb4a9d2f276262d49d54448d374e9fc4ea9e1b05618b306f8292aab2b52127a9aa7299a832315b2f121256b32a5ea166794be0248632c30f2916a8c942c1e56654c147ca224d4d54750d3d537908958f29bbd60a22e5ec327a97a4441586b94fc0c1214eab458c9d5590b1bcd14facd9a44433c74ad2344d51a8e9752760a8aa7d724c51d40cc94d8a1b0cad08d5c93a954bd212ce4e8ee2c71f4ec6ac9c9359b35f6459294553512198b551d8c8c90937eacd19484255fa8c91a67192132438e8bdad48d82d448eace90a0a9d13261a2e26f3 (by decide +kernel))
            (chk 9 5 2 2 6 18 0x04b0b9a5f5191a6c7ca5629280b34b93d53191866c7c7d8599c163a6a423f64698bd519a78a7932cd2e63f4721651d0ba794733f0b59a629780fafd7ad3e472720a3d5254c6469e80e56d7a8cd8c99c9191d48dea19a9099e334fa38598ff4f20a2cc9e8f93b0c2234742d6698931979f33726a30c2dac616137a7b0e227cbec1fa5492a5b04e91b1f33d5c2429ac7458a0b4f1bcdd7223b314e45ccd53d4dc3384c66a88d3e6f2566858e3e8ccde7616cb189e8cd5c2426f22572588f956cdd36044aa4b3929211e633376185c9638acd52113327a5e9e84899a988f74d2ce6a16658a069230c59e9b6f29b3d909218ac94c284ccd6620959aa462a4455b1f206909871913219b354156691b464ef307f1625c95c989f337819350ad3ca43313e5e68b19a28e932ac4bd262553d2b556cd19a4f58ac37c81cd4730ec6cd8892543426ab1255362ac5fa7bd47e9ea86a4ac312f7aa1b2712358a26252b144e5e19246cc4a687aacd63472fe4489e91a9d98cbc1fab17a84cac64b2361c741ea95ac65e23a93cbd863d512534f52729f5982ad8af513a3382369f3558b344d5eaac9252eaa89be9ec349e470511218b19a3a5e30cc591c446689199e3a326261fa55d9a8ec7d5626acd31586f98184d556fd3151524c9f19240a5481ac51d16292a3224a64a3a7c91aad0f94ab16629b1426287932912314d12a249ca69e56705484b192846a22792c632c309bbe5213c9214e8c309d6198c4853a7b2c5661f23175727a4ed1d66688ee316b31df26433389e95a97a62f94844a922d50773e9364855ab145c4de6a7 (by decide +kernel))
           )
          )
          (chk 9 5 3 4 5 18 0x07c83fd4e271b49c4cdf23dcbc9f48c22651cc5238e862891a9aacc90c94be4a7ec4c2b52b919623f53515a953153ecd04fab494b34cf1d7c88727c5463af924a9e8ab09b8698a4ea4a9f6690f2382c0c0c92352ac5818ad4d5fa8a8a3ab4c91357eacd15938819f2ad24a8cac49b8e95113b211213ea5e26f315b908b18e896b1505a09012b4954c9a20a190a574f202569134d5ea993464e2ae9704ac4d1d2b457e2663abbe41334f1462a4b912273134753d15608791cf49b2b4c7637c8469124ac54336c6f990d9c4bc8d2c4958a897bd84cc15212c491a2a9513d8ebe6af2b29e9ea323d97b4393d12e48c4d924047cc4d1d4f532514b52b4478a94b89743b54a38a94b8d54d68a8ea66c6b32463e5214f6825151d4f45692ad31424755a66a652e1059e95a8ad8c53ec67d439355de4a9f125828a3c552d4945562aa6a4b052c6564551d5344169b259086acacb3905446569ac55234a84116a8f1dc97464549214d53a7b13553e964ba1c8095f11c832029728656202d52270ba493d11d80d7e4244d4948632c31124b91321d2256b243e9014756a495014e84392588a168ec855a4f48742d2a9959882acd231333522a243111fedf254643e932526ee565114d62b1f4fc9de613e5380c5b3c552143a7c4cacec6f309ac450b59a462a48d12362a7cad8ab246295a66a5a2ae364be962249baab3d26f4b22a92937a5ab53ef907786890a6b3d3f50d2b5661ea7f3f53e0c554a1a771fa8688d8aa7c89a424c99ab32c256a269792345642c913e4347aa7c9591a2ab1858205225ab24094a65664fab62a66c84166952d5214be169e862a7c9512b3d8a99b3579c9df6af (by decide +kernel))
         )
        )
       )
      )
     )
     (br 97
      (br 127
       (br 125
        (chk 9 4 3 2 5 19 0x035a0e7ca04a922a6a8d57a9157c894c1c51b54f354a5c4d59a28dea22646a8daac711b52a7a20f153d642354d6102753cc9997a7c202bd5188b9fde6081489ac1c65693838d5444f3237210f3939ac0939ea5a7157a370703bcd63605fa4a9445692a7cd62e14a8acb449c866e2965e17780a95374548dbe64e4bd1b9189bc9c4b6db1b83a8d3e27cd32743baac7c9ec66a5e9083e642714fc1c1e65ed528e909451fe6e17e5e25e41e6e4be027793a8d2ec519a1acaf51c6adb65a4f5f22d53e8f03fa173f4b93e1fc9727e1e152d509cd0d46f52f58e27e369b13f2be422963242caab34294975e99af308f6697a97a431b9a85598af326a23e8f1b9e90f13ea3c6c2942755f2990c1dea44c4fc1e2ad10f328d523cc8f115a5893a36c50fb155287f7aa8d3e41ca31212c60e46bd58e10724e934f8629f4654ba8c4ad3f45cea8f069a6e9399c52a8d1e28d116380a69e85242f31213ca8d2f350a39aa4e909852434d8388f8d92d484418f33588c557ab925e90825cf2f346e3280897405461e41e60e798798dcf45e9f2a3628c522e62a629aa4217b6393a7a57bcc2f431264af90a7b0713e5e9f2899631b0f35ea8e2a2f5234dc5ea373d03fcf64e6b246938978ef7b45e3624ef9233174ea8daa46cd5534589326a8b183aa41fe369f058d1b2183b1c1318ba3592a37a88d90ac524606752c65aa4660e88b1c32a0e5290a91846e7a4bb56029aaf59aa7 (by decide +kernel))
        (br 131
         (br 83
          (chk 8 3 2 2 5 14 0x0a8d14336433f121629fa37a7eaf0b1a899ac7062b36432709d91a561ea83242484853789341cad8e0a93543e07673418df2b091266c723579ac4ae462c52e398793f48d274cd2733f12bb1abda206364b15f235499bd5053f48cb345c898dee5723639ec1b67e4e93f5e9f220d29253050bd1fcbc20e6695c852363a6c7c88d63a8c1535f8297a2f4f93c9624fc9f6683464e933987718d4628d5e29a7ea7a5e99a672bc3d6a68ba8e471b (by decide +kernel))
          (chk 9 4 3 3 5 17 0x029a98a5b2b4051717252829053552ea913949883458712bc82a9a8b9581bc9794cae16c70813a9328b8a8aa60a90a7c16282cfc4ce572128d5247835c4ca3253214148a8a0b4d29899139593990a958e485232471b31d3e9b0488ecee0bd3ba448135889a026b3e4f625649e026b498969dd3f27ebd3e40759099b454bc851d93f49ca72b121808777c9ec9787b808434ce5603e92547014ad7a7ca6d2e46c8d92b1acf357946bd111668c99ebe51e1cc164d6123379ace228a9ea9b219396d4de7e4dc9799cac95a422159b0b12d5b6429ba8d1b26d3ec52321acc546527528c523c712655e294152972be2666ca491cc45287520ca92be53217a8a4cbc8d8cd1131ad0248af4999cabca97e8534857aa642675313e49e1721a6a944f91ebd8a88d24c50aa41ed8a468459dc8324d4a2a5429711b52a3c18a31cd721958fd48523459238da7c4ad23359268dabe0ad12668d837cb4a6c5505136339432c5051e5173f45c4e5172b5e845c15a22a27b274388f53f450cac50a0cf6a92f41ed4a54d2d2733f4852b5ea6c4852b5ec2c48482af6b651d5b11a5ead2adccc50d2f829628896656808a511542af45eac50541890ccc97c55e68b4b824d37870fd99c8c85a5c2f4713c8525fb3324e0a8b12185a8d3e26d651c4529e7151069593efd143a0a9af508b21859eb61d6672b03f348be41a2cfa5095b285334dc158eb9 (by decide +kernel))
         )
         (br 104
          (chk 9 4 3 4 6 16 0x027c2966e8f0ad99e6aa709ba7a8611663a6e4685c0412357a9d3725cc78ea428585e94366a9e1f2b20a949059e848ea280b1e3a9889b29e2b132027b887a021de2c9b464828a14c89aa2a858cd6d4e22e939359e97a465016688bbd52782a3c1ed15a791e1e48f45602a7a18f50ce4762e93b352f24f3d0e293c1462846c75357a8f943cab26a7aa6485668469c450d2766a6437a1e8582a9c9b958f541531454415314554e8589c6c9b9434dc9bd6e3a4d4a584ba3eb71d8b84f6934f8d90526c82a9c53ace9b8a520d8e415512964e31d1bad93d59cc74de7e0baa598c740fea525d9b1724e25d36414a553c86562f47b0ab4783dbdd4e8d87ba947ba56975ecd424e6b52c763214b45090a2d4a0fea54b835a954f1d314296a24b8714dd4f0589bcc1e445d565c92e8fa194b46c99a375b5383731c3da46a72163e4b0c8c87a5e6a194a114e50d563acd15146caf43d4e0b9a8c752f2f14e9889ac9c4c4cd9a99b50df2a787cf499a7a29a8ea1ea73d8af53c9f4b857a9d5b91c16560eb2f3348b926a189b29c979799abd8c848c7550aac2831d2667e98aa429eada629b5c8692349948d522633955a5c51cf39794f9589fa341b8e82358f1d12b9ea830f91923989453d67213946d04f91431d4e87cd3e36a70f920ece46d4e2a4bd244993babe26fd (by decide +kernel))
          (br 128
           (chk 9 4 3 3 5 15 0x031a2e46a944b93e9922ea308b908a34b9374f84ae3a90a26d563a6c4ad5e46420d4b2b4f81227d35abc8aaf4232f34ad069f6a8bd5191b01450b5ecbd46971aa9f4db144f82a27799a4f2b4b92b0f290a56971ed364547f24212f2d4157a7711b3b84d4b88b1253963a6d46b91029aa4252d3a1ad7a4846b2f6564652f11509d2d9b57a48c6b63d0c29523669274c452c8cd72b1133f9224b8f74ea6c319327b6a831662792962f8672654a6b2624749952aac5ea5c639eca59571511350dee9b79898b549913254a27210f266cac7b8f21e4d5a1a5666c5e3607b4091a5493a09ece627234557b4b18a8a84cb1c318cebd3e8634693a9b1155e9438bc6d46a72664de4e87a160a5a3c6d0f0e7279588ca8d0544c82c6c9ac549ba4e294974554646e56b91153595645636a75e90f2bcf315e519ac28ccd79aac8b06688d55a963a49e2a29e7298c6e2e8f (by decide +kernel))
           (br 122
            (chk 9 4 3 3 5 20 0x012e25c8d1ed5ed546c18d2e23b436386731caf0ea971ece24be6ea108b0b29727dfab9058bf4b231cd62a444c5c22aab24e3a295aa51a52c71462e254c75fa975089712b579ad8b1315240e72878a946d3943e26a18b140c81992474f712b3ac8552d523a81a86a34b8189e41d6e255c4c95a32908898994ad51392539b27297a5e160fa2a6d2a545626a36383dd0529aa56acdd1b4fa6c578af25d524ad3e2a49f25717152c750819a8689a56a94d858a6a9727c2c4ab26cb9958752ae26c716248d3389c5dfa83098a2a6b648a92664d8a995a7e6a4a455a9f1d43c55c4c4c887a7a3599a5899c1f63ac995819d4aab272998989ecae47030c919241a64d64a562a905599b2bbfc5c4bccd48e569f7e835a0b2b44c4c54f3d89d2860a18e95cc43265f2335899a1e7b4be26a9105bfc5c4cd364150f95a7daa1231d93f4e6262ae57032621be5658aa427f8b44ca69632b4c5530f0998188d54b24214790a142aaeb610f2ad0a4c9e65648c892567ea659a9f8d89bdac45e9f1b18f391522358e8ba3644902c951a9c2d42acce50d1c8296297097cfdfab99587728e99a726d4a47ea5c3b8b946539a3851dfb2b4bcfe2628d2f4c66e15646c6b3699d4e29c52e86899132669795bf41728ba188b95a631b8b93713f40e3a87cad1545c1574795c6c8195612b3c99a678da9d3e8f (by decide +kernel))
            (chk 9 5 3 2 6 17 0x02949108352a3c10a47d3eaa14662232aaa62854ba4629caa8833dc448b95631ceaa31164b94ef309d1270b5ea2e8f52c744e6329ea924e41f6721ad7a5491f19047a8f7528cc441d254a0b8c44d28509ca5d3142af6aafd2221e6a940d2e478f38bad423d2e22c47aaa50cfca54dcee25696a5c51c8d7a5262e12b9e946889e6975492b4b496a952363c1414647a5d3711e51a36a75e897a62fd13f22e62f363a43150ee4f92e879ee45c57d6c7ea230309fb1c8c9fa424f8a64d47933442c86b71b5384d5ee51a9c28cf346d1e48d1b28d4e48d2e7baf447c5e86083858d64db5413f6335a164dc44135479ee53d35311a68bd6cd64d50328d36f39b8af14e4b94d6a84b93e4dc3e6b2f07b5389aa95114fb345352d29dab2195879cf52d1ee26663b5a564cd034c5237e848a57033de2220695a52679789b24c82af72b13d4eb2440a46360febd799212f51548cf951a9c53a429591248d155e8534ac8946df2af046e7e6728e660bafd46e622ae229491b4ac579473723657946a75e87ea232b46c9fcbd291fb3181a3c0a3a7a9c8f648a54fd3179a57170a720c9b14f2b15f48cab98be498c0c55c5c8ca6291a5a4c52d95af5fa45c7c95296b24912a24f5059f85aea33d99a5b2b88a5e26c5 (by decide +kernel))
           )
          )
         )
        )
       )
       (br 123
        (br 89
         (br 131
          (chk 7 3 2 2 5 14 0x0fb0fb44d2e4b61747216c910b26d2ef310144d6b459050c9245253d9164cc8e360719ba4b117d90520c34a52c9122998588728e8312da4a428b49d251ede6af0693164606e7b13c50e0a7ca1ca08f92cabe3623221a1c22d5791a8624e364f4d9f70f1257c8a78290538816ac5a2c45f620a852e4628d14fe1a829c40985921482b44a539a0e164fc5ae5b37798f34dcabc6c10a439bc2c52c8d369f (by decide +kernel))
          (chk 9 4 3 3 6 21 0x08ea9c8e9065f2bcfb4044c686899f70f09b918677da7c439133d48953d1712944d6a5ea1e1e2e21269d1952264c344962efb11da5c4c8ea1a2d45b012169abd55e0d118cb70d0f2bd3d443ad53e1ea829fc8ba0aa7a1a9b9f689a322749b2d42be5b55dea9e97c949360cef552d3cfb44d373f8afbe47aa62529271748d4f0f20a8b9194382ae1abd314fe910b8aa61e09326c9187c3453e7253e7a98a6af53fc7444dea3fb24829059b8370af9dcb6d10ba6317c9b0632d9a24d93d57c564c73526e3a82a17378690542dea1354c61a0ef27929eb177da329f42c6c4e4919f9455ad1b4f94f878833d843e7a4fcb5c851ba78a7c6d233db14b912d1469ea289c97cc093546e9f0f27d0b1921e5789f27f47a2c95f64f42f4909fc3eea6bb992a3cfcaf9eb144fcf664cb466a7aa795f2527f1d8996b32483147494b59627b489067f2865d5470f6a39fd22122531ee3a24499225933f22628f133dabc2d47d29936448a74dc495f61131d85dfc93a6e26f6bbfc6d0a9f86c443f87f26e9f82a4209f4ebe62e3349d1693fa961e4a488b1431d4a14f889fcaf62cb4089a3b15f20fe57b168227ac58889d94888b14874dc9487c7626096c5e222b74f4c66ac512e4dd274f8899ed5ebd4763224a49535274bd476b71728e4766f1b2d72712152c4c8e823a712dd2e2e1ee4e5242dd6e36af09a81de6b5bafc5e962bf4b9384094d52a3b378da7e02f3 (by decide +kernel))
         )
         (br 125
          (chk 9 4 3 2 6 15 0x02bd0d2629f202adc5c8693e4062ea10b0c345158d98a1ef58ba9c4366e9b0c5284739a8869de8e21ac5649351234a616f509f64b144066a42deaa59ca8c28d4e80810aa8a9e634d2520a4a7d2f53bd663350913466a2469a29c50e1f35326630d29e14b4f4c5332d8bc6c434869528710d3babc25c91a3af4245429fb1c7a90a6296a2154a4b496973455ea7e17070a7528b118aa5518a526af52853216aa194c9413ea543e6a41d174e49fa0e9f969031522967752c5c8bcd64a34c7b0be94cc44f52d54c1c4288bd1d0f5491781a5c52a0e87b1c87a462d48925c92906a58ba7d424d53f04fe4b0f5497b2f07798931a29312966a2a49f13a66cd4a2a0419d122246b4f902a59293f27f0f2362a5924fe1f317ac5c8ba1e4f5253d5525eca54e12381ce52f1038dc044d6369f4db5443d2f6691258e4a1459fcd52528a64cbc9f86897136929394b9223254e192a929464a9cbf3f12e51952489175290d32452953479f9fcc1a2e5ecbc8981dd927b54a2e5eabc4852f8694b26e5a46d239e83ba34911f48948c978c69f94e9bc1c91a8f2509bcd546a5a2a7c4f69f0f6285ea8c48a5e4fc3431e8a87c957311 (by decide +kernel))
          (br 92
           (chk 8 4 3 3 5 15 0x01eaa52f48724a2260a8e8f552a9c98c4c2242363a9b28683868a1a5ca521a8ea4a7f89a1f112b6476be2b6a557cd6125528ef1d378414df2325e378bd2dc6d4e43491091c860286c14918de4c54b1d0ff114d93ea3050e43058084da9511928a72429b8e82a63aa59892521e9f93f98c7626f3052ce60a7989f43c9ca0248d3f0511138a86bdbccbe0fa8510b5b418273333cd0f1e69f90854a764a4e50f21f4927e4705043bce7e979598793f110b5a4e6627e230d4d854c9f0f0c645845c3c918697a8705326ce293a7e360ee2167e4b50da3a1c9fab293bcc1c49b45a444167e43a0c1c58a4857f4fc1f6434526e0dc9e0a7a9112f4a386a7e1707 (by decide +kernel))
           (br 104
            (chk 8 5 3 3 5 15 0x0435012b643e0aa709f1438bce5012970f538a70a187a94f94d91789c949b89e5493e4e486a630f40426a5b4de1a50a7d4e8985ea7d4353c26f4d2461a0a5c353f5b50e2e8281fe873126af987a9c86c4d0b1b14e5e9ea2feaf1dc8da9c9b48846c6c99a3691a6d178093ea309fa59528591b50c18aa19fd4b25465364b52522ec52a44b54abd898495f213b255290344cf6c50529b64b0553bcc4368a145adc8e5a2b645b164a17a62cb429aa55058b257984bccc359215383a943214b8a8a8b234fd6c25aacc8d338086b4957b7988387a2e0a0a1628c592c352d21e2a6532ef43578a722c9b94d3f058d824e7ea520a629ea5ea1c11b42c14990f396a0aa52f4be388f510aa541a7c485394c862c341c4ef054885ede4a10e26f0bf374f90541abe1707 (by decide +kernel))
            (br 122
             (chk 8 3 3 2 5 14 0x020a8593348c22e7f0b50b5414a57c7452c5d291528bc8daa4752328f179291d8d82a6464b62ed546d8b1302d66f90ccc4f91621c9f86c6e0a20b2191a161332310729125ada8a56e4614e370542d430720640456cce419ed522475b4f89bd2d5b0c953e670d27e5e4cc9f247052470f45c27e7b5491d8bc4daa246532068b8a74f0a54f8c927c4fa161b5b44e3648c21b5b99a26919ec0de7b22552225024762e91c6d4612182a4686d6c9c90f27e1a918c994c6e0ea7083b1ca79f881a953f42cfe0b9c0cbf3729e5e14d52cbd351215498f058095f09ccfe262d6a6aa4c79bb543fa6a4fe0663c9444d373fc6c9098e8690d31e6f2f8e88b10e50c7d5491b86a6413e3697a4621d170731e1e48c91891cbc989431b435322a5ab3706f24d1b82a1691c1c20ea110336a427d42a953e9b (by decide +kernel))
             (chk 9 5 3 2 6 18 0x0a6aa47993e9d036a64a11367d6389b48d1b4fb544d444d34a34ec34cd113919134baf45ad36534a14c63640cf6089a24fe4db1c8da7daa1943f9dcbd07d3fa6d32a5013f214dc8d2f6a85b47d50e429b17b1b8292192c1c26ca32470390a1e53d0549413ed590853dab4d81a6e360d552d3e2e08d648f90974893f114288d2149151a9c1ddf225e9f8889142cf9445469b8685193e9b45c515129882366a3da9d4a29d7af310f1e687a1c9f4d85e9568548c17a9d5166aa51e6549ed4f118c84bccd0313f4be6679a4617a112379dd4b23578828c953ccc5ec8d2e4dcf306f51c8d3f5b12f4f97b2b6972b6378d682a7e662023ba5e8646435c957b799334c61e1aca513d4b55e28d3ea2d6e468b10520b019094d40c4ddf240bccb1ad640a1e4a4fc40e732f8888ca233714288a42d51333ce6e854f84967ef38782630190cbd0f27e469b26254d39869479283ca1caf039d4c8b26e9f0f26e299369f8287ca42af1369f40e471b1925294d4353754852ce4915e87913786cbcb6a6f3f43864adb210a2a47030d5793f434528859f97c25d379f9c53f0b8385592d5ea7ed549421f5f21c9b2f4ab9e8cd0d514f0faf9573d98a1a8d92351e4af927e08b2fd3c5c6964dcfd0e29e91992a3cfd565e890cf52d28f0d2a69114b3da0d5f1119a27f39968a386c2c27b3108757c45abe825b55d4f68f257c8bda6cab12744552879fbcc448f329d9a5e939272a30a32acfe57bce5a4e533272a3868a597c1e689458f329e835586b519fc52a728ca9c282f388946af92c5e26c5 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 135
         (br 121
          (chk 9 4 3 2 6 17 0x033445a942e44da966e2367f59a7c9884f52a9c1313ca9c3ca5d7a4854a2cc2cd0e9f2364d94a43a9d8b192969085bc18a5a4298c5c2cd0e68913274bc88cde16284b91425706a99aa12bd3c42e427eb446a99a890d53ca4258c640aba3a84af2563885a7ea3d64448895c8a3cd5a3271aa6684dc2e433105793c641a2a11493cace8e9fcf4335219aa7b371a25485cdcc89466172f4b892b141c493b352f62a330b5786aa2a4de7a8949453e2e49d3ec51fa3f4a54bb44fe2c53118a4ea1d2f18a6a9f22849d4f97aaca633d28e439628ba420f6319e49f5284f4f2bd234a598c644de629b10e8953bec12751cfeb325f3f13d9487dace4ef9628215a2555155c95c59505295a27f4b82cdfa52a0ad10a95ea0a52ae58e0faa520afd2628aaf4166675cc849e8ab1671b26d8af90989f33d62a4a8e84690a6f8285c91b1d08527c954ad10897da5ec753c4c0ed6f0d141ccc2e68e22ab9314af6b4588aa5c4953d508834f98a5705c94aa1c564297a9df625d251039280762ccc31852a7cce81a9d3707 (by decide +kernel))
          (chk 9 4 3 3 5 17 0x0f51057a92ea6a632b14b3d91e9b92f4151195a9c4764a7ea0248d51869ea9b24a8089599d2f7e91e6ac4c24d174784da3c7b7e88f1ec3d91ef56aa22b3123446563f50d3d53707166a58a919249acc7f3150e17a54cf51941d4e4f62649c9713e5289754a841b4b6399652641424496e7e83a1d5212f3f4d57a95a9e5e26ab929c21d4e1549d22a1fd66792951f4b0a5959499ab345465615147cd5ea14a8f8cac410aa7a58f552ca3b35322745a93af5132939e452849e96a5a68c724e6acd4789909aa9d6614ec72054a8f58c94344b33f8b34980feb3aca1d214953e14d928a5963519aa42f52254e0b3429fc934d466a9e631b13e23c47bd54e10e47a8451d423fa5c1fe629a84d49ca151f478ca9d9ad50bbd742264abbd36a224aa55344bd464e1727f2567aa9eb22847f25c668857a9355e94a21daaa798cbe2e1369f07f4298aa713a5898a26d9aa3cd428466889539434d9898a0cd53a2493a8443b149398b3909d53d0e7ad52620a798b349399294b14af9e8852d4c514e49d4d4786c1df209b3889e9ce32a704697d4e57b140cdb6c668e1fc4e51ba3cf41fc3fa5d0b211025994a5595ecd629352aab14841fc7b90a6b155cd3c4fe2b59888a13d43d5525c84da1c9391e4d88f26cf29fa59350c74d657316692b26c9abd5621ea4e6564da5ca49ea95936a513f3197bf452d21565721fb4f62c4466937978cd21c8f1ea66a96b363b5616fb (by decide +kernel))
         )
         (br 131
          (br 87
           (chk 9 4 4 4 5 18 0x04bc325323b9232320a29435aa523434997a8730f982881258f2a705ea9526409ac8908d538d6449dc40a3d8a2b289c5c4a52653c15a218af945c97886a9e2e6b50cac0ea770d68f20c935e8869d4f54e86b20a8f20d4a1cc51c5d3f01bceb2b45d2651922439aca0a7e25e42439467709f9c57a3b9028f628c51f28b9ead512b6353a256f5469fb292c4990e6478d141a95430b25eb58404bd909f286b1489b46467b0d13d52623489344a612cee2a421d8af948c5658b171470d538730b15392d0b2947b5091f1b2462df23204a54562e3e475147171f2811924fa1c22e4d3a8e292a458a1024fa944e52b6296a52be5422f42b355869d44e896d8532f54542454647906a51457e84fe5f2b7a99a2049f5a9598a868a932b2449f20d2152a844fccdad89f037a250e6b29a949cce2122772c7170909c64e9f51b1616314284e2cd1112f67e3993321598bd0eaa525648c5cf92569f8d38892524e9fcf5f234d1b8bb148887b1bdf28b8a53e5a28920c8f2cd26236f51eb250f53350d455214bd923352f959251fa94d1673170c52f68a4aca54954566c4425c9321d8a4954af953bec2d62a0ef174fc0f2d39f9ec10280d65a693cac2167737a2c93a7efb62821d1c1bd475b4d2a2a2620c3d50890a5b5749e022d4bd51692243578cc2d660f246966096d36297b5ecac8aa868ba5697bed4ef3 (by decide +kernel))
           (br 79
            (chk 8 4 3 3 6 16 0x07ca229b092a754e18b3735a5a14f64e0b378582f4a55c88d538d72b105529155cc2d8e14193c949bc46063443595b9bc2d462941b4541c67eb34b86b46525095cde6623c0b24a6f9fb148a847cae66b920a1c572834588d256223379fb14204a592a3219e23034dbcc1722954214d8b0b24e42314a13ce7a02b85dee5e0832e50d9084b97c2c939385a98b4d0d63554f230a553bcc4290d90c2d2f3990d44464a22152c935511a8911a3cbc7c93729cb5496233d3062154e44526444a748e7b218193f14ebd3d58e22aa522b270ce928674b4649f2714964ec51278591742d235e90388ae546fb02ba168e40d4e25af91f23d54f5b90a7a085acd1c27a4cf948d471b (by decide +kernel))
            (br 99
             (chk 9 4 2 3 5 15 0x05448d53bec8b0a6be5297d8f9adc9c1a29324a86a9c8b828bd22d4124f0579cac252a74e5f63555b95c8c1a3333cc998d1799aeb648c3f5465f1e6509adf61bc37ccc99bcd163e529173054dd3c40d5b50cf61055ee72b5cccbda32f345d16222b940d3634468b34bd2c44696fa192993a9df63cd0d22e94b3424aa524aa769c16561ea415a280a94b1115a4ae51722a8baf4519630d85a3c444579584a5eb05afa2e17297859052949588585ae44952995a9cde0ba436bf2b1730b44d1e24af90334cea79c8285626b47c5c58cc945d19538a747c444ad424d829a5cde5651f0b7d83794c334d68f12946a160d637a2c8f82a4a54b442944ba84deb30a558829517672cca182a4ab979cfc0d64e60aa5272a169895a34498f33590522a929accd9586f0768f08b3791ef385a95a240c42d4a8aa4af311e565e640d272b09369a6d721ea7ea1ad30d535a0aa8a4a1638ba84bdc952340dfa4961a5e99b2b2224ade67b2220279ae0af569a6d4f2f (by decide +kernel))
             (br 83
              (chk 8 4 3 3 5 14 0x02a6afa466f2d689cfc3b9464390343448be4de314992467f1b262415119f91181854a47054461a102c97ca6c4960a919256884e90ac57c87c9c61a13962be4448a9346bf054443162208537a4e0a416bf0d9fcac549a218a264fa48aa5034d86493d62b551114daf83fb1c5c4fe4b0522258c36572f1f268868c1457df288905869ae5618af98da3c3e59a18f7ca53273982161aa2a42f969818b3d908a2b164a18ad351e1af90ce5149f110ce4b90d18a92ce49f179f81a685868b192be41458cc0cd39fc4439a07174783b8c6f91025ea3d4610da2aa44969a889398bc0c4888b9326aaa5a63391781cfd27206bd97bec7d82752118b3d37d7e564bc4f58a88be482b443565697c8497c5da605f5ec540d35f4be564bd37054b83e91ec545426e6693af5175189784dd3d2f9eb1606f3 (by decide +kernel))
              (chk 9 4 3 3 6 18 0x05f15277080d44755ac4fc5f388ef0b2028b0e20e26f3bcad520a9649165f52b140e26f62a2405f4e9625995845a174f8090b48ae413e7e51c38cac4ad0a5f5ca0c2c4a5858f9172529630b117179f8670fc858d52c6565f97a841ea898e2c920c4aed65f9f8b94fcf915cde152c912bad9ea4397a6c88897a2d4a0be8bdf423a2d7a27e4327499a16bd07d44ca1d167e4ce5e8b828cd0a599c15a209bc195d4717a669154c5730b09b22cae2e6166f59bcc167278593740cbe21c2d4a52f6422f59a2849958c2c1430b93a5290be420cc52792b17d7311098a159a9088558c5c0de53509a2484b15cbce7e42c34e2e1368185ce45ee7e6891181d1c888f540d3f49817ca950b4e1617b0b445732b216f397bec7ca2e3469e9782ce4a899bc830d12850644d1537a5f0b9f827f0b8aaf44d93185accd14b90b1ec73939493e5170d627c9d4626d2b27e99a6e51657258189fb06572c70b45c42e7f2f27a979cc1de167ca8c26c91465aa888fd1ac938bc0c5e94786a4a33448992a30574959a5914246ac62f1b7d90d12d85a1a82a2a3e636d11e688a560a3379e64e52949d2582b15f23cc2566b928bd3d52b456172f02f986164ae3692c15a23e5113ce06a512d454a55e89386851c5525798a527e8a8a585a3695af446e7226e570d828189ec92c0c24a91c1c352b88ae5a68f (by decide +kernel))
             )
            )
           )
          )
          (br 99
           (br 125
            (chk 9 4 3 3 5 17 0x02bc98a84a78b8af9189928616cd3d48683aa3c9f05ca951f63166af0c3a72754ac9f508ab2969f23da2324675982f50e9f5ccfe1611e991474e562234cd9a852e8ef594a84438a35e88358ae41fc9f1b6464ac6d8a92ea710212e8f58932b30c947832c6447bd54e44c8999d0127d4227d72a58bbf493a7e525212171349d4210a7d2357244d4e2cc98a84b94a52b0b94d50a404958a39aae54b1706551a5293a6295c542952d2be4f1927e9694198c4dfa032a8e2e90a568ccd423e4e3389f9fc549aa564d51593a6ea75e88313547a2685a944890b52a42263179aacc4c485cb54a147b697c2965b494c457c2e6aa166bcc3252b85893834e27172fd3c4b90e42cee4184d956cd28f134acbf3f2969f09189a3d42038d1e7e8b95c33c2c85a3c08989cc4794054a7f59833a3c2de3f99c7aa333f8bb3445da62731748e7f1353b540ff4779a56232cd139c9c4e4628c8f16fa5a26fd25a142aecfd2d89b546a840a9c51e26a54793e51bd411ed550844a9d325054a4ac48d6caf88f1fe7f479ab362e1aa28e8f28deb1759c7ac841fe2ecd22f0d9b8799f52d27e3c844e83174d54afd25a5994ed50af284448af52a9e2ecd93c9411f139f8354cd9fd1e4a86848d32cd2249a93f3b93633547959130d15e44c919f93f19539234acb89e68ba568d0f626c8723ca727e7e919554ae2abd27212f3f225e61fc894f91e92a957311 (by decide +kernel))
            (chk 9 4 3 2 5 17 0x11308710f296acdc47cbc14a97c4d4644dfad11fa03bc75fa8528e261473d66ea3226a547ae44c5723450d85897a6291d2c88aac8ba233753817afd2665f1d1aa11d4154a98a3c58a629729e5ef51258ea161fb4d48d274154ed1086af50549dfa88ae656156519f24bd3c95a3c2e4d125ed298cbe2624686c9452b551120a8e9fa0b71d9286a94a4b853aa27f23e9f1d808d38690d053c750da6a632b7a8bb89795a953189cbd3653c8f0d595a1a0de7bb1c9c4064a1fdaa86cdd670311d14b2523b3749d1e20afd1164ba94bd076359164551d85a3e7e2b2fd085ce54b054951d978a327c8991d3f44baf489a2a929b51ea502f9ad424141b51e488fa6b132495273d9e54a1c51311e6b28d7aa7044a567f23d4a184afaaf2b668af9fc66a3c0f6791bd4a66abe4e23c7f044dbcfe4749cc151ea504ad12a53f91ecd9bace024ad3f4dc29c1ad1f5b80cbca329e9b899594f925e7e97c4c0a53facd2b8192722ea1a4ea58089face160fe98a0345052cdcfe294f99fa5f1d49626cd059b349acbe564d49926a7ca164a8c84c5328514fa0a344bcbe26fd08ea5b27529874b452a5b270a6a16a5479290bb0b59cfc8e94e9acbe562cc95a6ea509fb364f219294f12da7c9cac8a8c754b3f06b29d4b2f89c15a2f3 (by decide +kernel))
           )
           (br 87
            (br 121
             (chk 8 3 2 2 5 17 0x045c9f1dc2e31740dbc5299a5a87ed264e49d198ac2ca4841a949abe52b85a4a21ca38a866cad3580a3223c95aa4bd8983352f28cee2b8519f2449dc2245b4097cfe42c3f94d0e1c4a5a1c7f41bec1e47da94f93b94b479011fd072b12d4969612dacd3e7e23c534adf208340917251172d44c4e2ec512b8886690e4a626c50ff257d91d0accac8966ce44ad4166c953526a8780826b45858bd4a6268ed2d2114b85a1e325250b0b64123685a247c9233d0b32b0c5102a1a49174d64a283834a6261f29d3349eca4fe52ccd21ca185bec4ac225f695adf1712b52f071d4d4ae2f51d13b355dd433f890b354322b13a391b438b4cad472274b85c0480c664eb32568887b8993546c1ecf32b808d320289cae2e14a90accf91fa9aa2abd1396291a5e9355292b8a9131717a294898bcbdf6a7 (by decide +kernel))
             (chk 9 4 2 3 5 17 0x044c6a9a32b0b14be561fa51a7e97b1627171fa1130d539664344d515688a55089f1dd8a4554f1b1355a98a52c95f23444b58a9f43427e65a78ee5091e68889a3d6695bf6162843bdbc59a4c7f066b25eaa711543c04486364354e2d4a534d4266c942ce6a538a6c65254e4a8ab62948d53cd59a1619fd0e2658bf425ca56685868b278988ca04a1588b30f252b4453a848a94a9cc04538b329e56f58d8811c4a713a528a566a26b392a3c0ee4d67292a941222d52bf53e40480c6d7a14a9f4e5f2123634048abf4448ab3e4cd52a4739689391013fa951e22424672f95090d13a7aa04bd53a8e2e21aa6a9c225465bc86a64fd68852b450d0779ac05423451f0b11a408813451e256cd2d4f54c8a5a6acd3d449449e6a92c053951b149589923c479ad024fa84809015ea9d4a1428c9a262bf52b26b0123d2f1797844d1464a572507d529471925e9ca5625ce214a9f1dc52a4452a9e89a2546c51128f1514649fc951e8dace22fb (by decide +kernel))
            )
            (chk 9 5 3 3 5 22 0x097b0e2f4c580892c6da2344c541815952c059a88b14a5ae656f3025e6af346d7a0ea42a5dfa8a9354fdea22a7aa5e9ca8c9a8d6f352842bf43fbcc3bc6c8dd2c0ee358fed54451b9a94b46d373e67208d3e8ee3fa94970d546d39528a588a24719696356c35d644e5a27e9c452a2b019389d565030fd3fc6e464b47ea5a3f8faa548c296cf2792a8c496365bc9ac6d392be2964f2551c842b67f27442cfa3f8eea311a6b52893d355b4b96f42d5b25e7f2f628428bf1b14b8da164492e871322d5e7211fa4b96a2b23c8d6f32154a4c9036acbd4242c8aa5d1b0bea5a5e5282f9eb2f4bbf45a93a25d7a0fa972254aa35c94b4bc50a9424ce619e5f1b16a5291a224a55cc0c5e94a2d4a53d572a347bec8d87f9592e14b95c9ca5c0cad892a3aa59bc6e0225e323cd1b16a3e9fc3f89a8e6164fe92c6c8f3cd2c88897799353d637217dacc53d56405378d80cd6ac9d395fcd3b799c3d50e909631b12e464f549451cfe892422c69766ce4ce2b2872c41fd227724e8910e5899af58dcfc1e5322f5155644fc42bd6b28710b218da7c46c9a9b44fb56622649f52887355121fb4958531435199c89913b2725d1b80898a6b1b25e572f1664fd020d52f493afd2d2f3986699c3f8d90116610a6752c648925ef5819134bcb1226979eb3f1eb034ba3c4097a7a8288ee23512c911a4093a6a91f01112f53f89d204468ee4493ac914d40ce65ea37d92f12f819fa52c942acfe2a2474ae5e31444a3446cab33a94f211a4eaac98a4a1ab4d9bc6d0e4b91b51c0469a2253c6b819464bc643153a4b947130a31ce4e8d9350fc54a737314a469dc58cacafcc4fe2f48d97aa513a69a5e5e09d5194589b5512484294c6d30978ecee730d6959127f4fbede6a7 (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 89
       (br 121
        (br 142
         (chk 8 5 2 3 6 14 0x033422d19378959bd1e22d1987a94958fa5789ba4f2b5ac9aaa293b0a57caf95c5c44a4e1536907957d4466a0b2795c954a0fe0ff2b50912a5045cfc893fa45562840de47a94ba579ef2b0a52e946894c857d1e2a53557a948ba6ed58c818cfe5784737a6e47a4aa50a989852c84f2579ee9956c0426a7f1b5220c27f23ca32564592d3f92d85cdc478fe0ba4cc4e173f099809468c90528e4b2714e85c3d4a07b48887c2c6b4593b4851349cfea50914962652a655ad1 (by decide +kernel))
         (br 87
          (chk 8 4 2 3 6 13 0x0a5a572724e49e57051454594549e571724f0b125529723243fa9445d1293a58ad4c85cd0c7c9aac513b24e7e87bf51606145d2762b565627e4c91ca0a2e939be17132560dea1a951622d3225a4b0fa8b498a512549d3b52b14cd2b41be5a1bd5a06f4ee4aa5669fcf626425b4b4acdf1785c1c22a929ec875687b41d1345d27090cfe8a899079d83b92c7b21e4e4ee570b07b3ea9d4a12afd1fa45616ad4cbec3dca73d89dcb515859fa20f2526b4f1134591e42ca322d0243c5dab19 (by decide +kernel))
          (br 92
           (chk 6 5 2 2 5 8 0x04557725687a0e27efd939ec3ed4345505a68308de8791efb7ec2c318fb85a322149512a87c4dfab1 (by decide +kernel))
           (br 102
            (chk 8 4 4 2 5 19 0x0256951264491e45a4aa501760b0b508414ba7f43c5860b0b48885ddc45a9e9fc4d0f21f2552b449f96f53c9fcec1fd04fe27f25a387f504156528ff499398b2d4845464f311aa52c94225926aa9f3503fab52b92ac62e14ac513b3fc962249c2c5412f74596a42326625ed21958c588cfe164d5272430b87bec44c9592a56c2daa21691828a390f0b3452545d4a156254f7770ad224f748e7e871aa96a0a52c9c20aa59fc4cfe0d151c64a5b419fc4d250d598a8292c5c3da832328a96a0a92a8327378a0b542b52b6ac5c7b47c0448d2a1fc954089524a7d9ed920fb1ec8b56889a05427f5886b1279292b8b9167d9fd4a12593b544588b3fa94de121939a28bcfe1707 (by decide +kernel))
            (chk 9 5 4 4 6 20 0x0ad2542849540850cfc8b4995ad520e8a8953e5fa0d29582880bf5276a8379dc930dea59268f85a6424cfe8782b6a2584ad9fc942b67f154b5f6b10f93ee2e25691b147f83854c953587896d9451a42d58c90f09528dab7785841ecb4f8a851b54f9044dddf70b7e894a4a22e5a4b5377d82b65291cdc1f72d6a92d7ea4b1726f473fdbc0b63ca2d8a7e8ee314fb4782534b3f8d692a565ec7745b543155a7ebe4de4946acb4f755d3c12b4e6b35d37862cb47dbf62e92868c2e0a31525888809f67f9192526292ab488a7292d768f3f28e919474a454ac64a0fac5829fb0f89889d3d25216d11fa88a161fd0bb6a56fb29e9289583f1be267f116284df0b7d885c152568cfc23c6f499133ecfe27e6f85c1c10e9e1191bcad225170b7d90568c3e761f683a4a794147ea6a92a0a2966f414ab4f0fb539253ecf70f20a8f103839a253468c951356d447d9a23455a11e3fbec8aa5701495fa42c7f4954f3dcfc53e0e7d869808929fcfb45d0b07f7dd652a11e3fbed6234468c0488c960a1fc85a249927e931f68f8994f0868f42d472d93a9409dc3e167bb16324ed270aaaca9c913311a244cee7e4e4894ed2787c2df622b3f20b278093749c1fd4a504a528ad53144dcfefb4455a0ad37d04fb3b892b543566e7f448a568cfc2b8a512737b14d6a387d3ec4583b7db54b1116ab3f9ef4f11704b37c06167da3c499ef0f89a1c24a459965a5083fa5496a2485a85f68088c9197dac41b507858f67ca9480a644c91340489c654a44d47147a59fe4f255687c8f644d2785b4501045cb60e958290f1a4494da569e58a91 (by decide +kernel))
           )
          )
         )
        )
        (br 99
         (br 85
          (chk 8 5 2 3 5 16 0x06890e48cfc2462e4cc7d112a2264f63f94f334de21a991f2d114349c94a78784399c3d4bf0f0d57aa334f03167667a7c4e2e1ab1d4144049b4cc2c324c2bf97fa1c5d3115a2b53562be48e93147477abc8e3f0328e93a2a8ca1e19e2647c47d9ad515a2837f7e91f15a7f23ea7a5b136a99e2e3553f47e4608992aa50ce3d92acd26c335172b9f839dfe3e1622c59b4d87b548fa6293a7e47cf65fcbf9cccefd8592d22666b5408b3fa955a5891f89c95f24fc5f24a7f12b0f0fe3550b18a86a4a7f9f93b4ad4f87862a4a5324b6b8fb341173f33c4e22fb03fb24f94955a23f0d495191578690d62a4b1347622f7 (by decide +kernel))
          (br 73
           (chk 6 3 2 2 5 9 0x15125c649ab37047bd6830f1416ad1c2ff374794187c2caf8d587c1c44cb643e7683a17170953261a3e64a3d60ef7 (by decide +kernel))
           (br 133
            (chk 9 4 2 3 6 16 0x03f5051a250a443dcfd96a2aad43c44c879f83d50f1f1bd3715e257075290143b4e2e2264ae2ea112b8ba5480a562869a6f15a808be27e4792aad4052b37a94808a5ced2a4ed464fd9a7b1939f8651ec3f0ca8a8f73f1128f5693f47d3549e028708f5293f4dc47ea77f06552a3c7aa2d0e202a52a444a52953dc3df622ead03e92aaf21da7010ca4c44a91ead24f010f30f52931045ce5fb0111ead89bed32d51163ed2a2249ca864aab466a26fd15ea341e2e1aa7ea0f174081c55a24bec7d03fa084a94656ce51107efd7d8fb86a0f3b414f60fda0a4e8bb4c276895287ec4d1e4a88f51bec899138b88f28c4eece957dc1cde1faad11d28daa28d137e92a96a0b0111380a7698c1ca2a2a4ac3532c907a95a9114a569728f0329ea3f9da55f623c7d82547efb9dcfd074593214189cfc24e89ab54a27ead66bec214c940d9a4ac34b91358b87d948734a5275693f9588f81bd4de09db347ea2a9fc4d2756bec0fb89ce51f56c343ec971bd5af54387e91956ced272864d5037ebd61eb1 (by decide +kernel))
            (chk 9 4 3 2 5 21 0x0af083bd5220fecd6a87c833a25aa839fc6a8bea343c338ad1952d27e93a971328daa4b5f28f52852a8c8f4c839c7c839fc830816488fbe65a2aa3d0f58beca59f6f7090a5b1322e969582b54a7f4ae46224950ae990b13f54e8f14a4292aa314b4fdea5795166a770710723dea045b24ad20e529aa4a20c8f96bd5623d5461469cc9d3124a98a33350b156cb59a13994a6e4e6636f49c47cfc3fcb6264aca7a8d1391b5433f2128d4a14b25356262956241cd56684e4fe53c1e46f97d85512c4dd398394f519ac28e820ff4b26acd49d136a925335f214a574c9130aaf511ecd58bec3d464bec833394647a0f3b0a15890728c95b550552c8e066f0af3f882d2e3e15a92a9422b598f93b3367e4564ec90fe57483d8c8390151cc63e3349b9f8cd4fe4ed57d8a8bec6a84c53b92a1ac9202d53fc1c8e9926a8b982c7e0629c53dfa56c7cd541e1e494b120ec919b05475ee7b04359245d0f6a9f33b1363f89b8fc8e06494a943415e8e2a644bf63e24ead16244952fd3fc5c9fa3e15e571fa56c7d47230ad6698a14aad316222268f15a62c7c49d13569fe4af9044c8369a3e8e07b24b4b88cfcf94563e2e6569ea8cc7e1e26e2f8ae8791f470c6988ad1954166847d2dea3f52d89c7e2e15b1527e66c451327e669313d492a627aa54a9648898095b173fb55f632452e268b3ec5899282c8dee87 (by decide +kernel))
           )
          )
         )
         (chk 9 6 3 3 6 20 0x020b233ec56c979d90d93889a569aa42994144a87d265463ecd17e8fb266228daf44cb545ea0a8ea1a7a886974a32f55a132c90a34fd2c8fc144fa54878d9132662240410ea6b14fb4f6ac9e16af0b1294b97e932272ab2663a8d8c9226d50de992c5f626b1b4452510e3250b51b150513b85817ca695cec208fda48d595a4e954c4a118a51e57251fa0ced52ba92a3ea31472762a240533b6490a24ea341898a4293b264a2f52aad7d8bd8c85e95a8dc2da2a517a345fa434d1829425295a81c753e1f48987ea1a8951b142e2a694aa34843fa0d3e47d32ad14643a2647e228daf427c9d6297a4a88a9fd4a4cbe46293710e7cc4d1f5e84964844ed63395353d46bd0a362b2444ca362a95fa0a3256729f21a7eb255a345012553225c89a566f2328723e10ebd9cc05aa19227e6f0d8dc2d5f171f61ea2d63faf50f4f0a5b58bd43a3e1691927474f53ed3e8f91d0f6559323d53f0b13f175691f43423c55cf58a15b1786c4c11e8fa457a2149155ae486c762211eb92c427d8af992bdc31e6b47c7f57897256a7af453849ece1e513a7abd7ad506795be4de0bd358bd3fa450114e7aa4a14f4b57b250e28f4f226324b937a5c828a53ed0564864d3daa51ca5a26575e9273d43e69637c4c4fcde954ca3c948f95e88f245926a9454c8d51324bb24deaf18a5e96211ebd35506089b44957c916bd2c5221275791e45af602878586f22d2b256b10c985a563fc4c1ab212e54a3552b22c1926a93a6ba59be26a72368587d96763e5629694ce54743af42052a4386b21d7ad5a2864cb50120c2457a5284cb24a537c2d2b89abe2f07 (by decide +kernel))
        )
       )
       (br 121
        (br 99
         (br 125
          (br 83
           (chk 7 3 2 2 5 13 0x0c51aaab26ad31faa59159088d3f47e9e61e43c90a6a4d5253c9ec6295ad393a9428c9aa4f215e8215fa92ad69b925909e54a45562b91215e848c2b6468b49d4658c65aa28d0f1354669657e462c6868b8abfc0a5a8e4e95c5414647355e87ea8d325888b529254844652593a8c4964eb13dabc9ba4e28e9ba2cfe0ce3ca0c4968ea0a6e8b87845c55fe22d2720d5f13 (by decide +kernel))
           (br 92
            (chk 8 4 2 2 5 14 0x024aad12a246952ebf44aa42485168d093c653148dfa25c25c8b236c26b0b68593388a4291a541351657c4c52e623fe6615e3993a46a38a89083a9ed2a9f0489ec8f85a46af0ca45e3291a8e6abd14613ea5c6511232b2c844fa1e9fc2d7a49c858d62db595688b88a551304f9ac9f95b0bb6a1c24288ccd3b699333385e9a64e9aa8e2a28c8ba4e236266b11598823f0a7b93a570b7e845cd68b0a323c36359ee4aa525648e721ad478c8551fe4bb4caf2668c91390a568b8a893a26ad3349fbf64ab1 (by decide +kernel))
            (br 87
             (chk 7 3 2 2 4 13 0x0f9225131ec80a26ad26a7ca849519a1566f226455258b9468b62847568c517cf76f13e5891a7e90149535668669ed1322e89aac9f29e876291716c7ca2ec18a53e4a683a2ca791e839ec449113e4794fa0c264a641c4d5a7f2327e99a096dbccda5c5d0f12a6690f3f19b2b2aaa4a572725293c4d8a4fd1725acd08b28c9a47cec66cad13226a6c9d5b0b (by decide +kernel))
             (chk 9 5 2 3 5 19 0x0b0a02106519624acb62a2ce8392ab44ee5a1562abd03cd3c9f51b1413e26ab62a6aa6a4fdfa4a5153f50e1159fc2d0746421c9f568ad45c3e9645c8aab6456169acfd3743e42216acc5d213e4d1518a12245aedaad1a212a439355b0b15a3164b112de2169f1fc3e65a90a8aad88cdd19062a56b2526961195691a3fa541fd5ab1459254b5470704fd1e4d568ad225170f9d84b52aad1425685095b0b4f9254648747b4c3f52a90a4a0b1bf4a69515b219f8a7a565aab08f8585eb14ad69855d3c90ab4f2a393a945086b11548d0796a8d8a24628c6bb3b15564544ae3221e2a12b154c5194453f4b22a8c8a59ae2ea326613146935169d8b6a94879fa8321568b3a629523291841e5b4b8ba8c4f91a4596b96c842ad2a4544886b52a0f2d14b352233348d46c55e8116a596b54699168c83ac84874189124243a0e5aad58bfc1fd279f9358790111b214b62e43d113e5211ac8b8a8cb59388a4a4fe427f04ac5e5a80a4220ca592c9c5064a4ae22fd0ab0ab93852cb6426f9f8fd87c2d5a22c5fd259f94125a8d3e62e49d2b8592587aad8a26491a4a90a9417da22b52b6a9214961e2429fcc52b85aac4b6925350743e4ab150b341fccd2448756856ac4bd4b89b86b51d0b9f82b3174454748ca63ba9452a34fe3e43b87f0b4787f09b197f8872461ead0a596a4a7fa2a0a520d559fa472d454615513fa1f2556ac5160cd3fa429287f91cfc24f3f8ad3c1733b87fd0d067f42e7e2461e8b558b124e4b54749c96cdedead017caf6f918ad9ad4a8ad3c14726c655a4b52362bfd4713 (by decide +kernel))
            )
           )
          )
          (br 104
           (chk 9 4 3 2 5 16 0x0ad1258084fe972f14b97c0e3a8b821cf7258791d85a9421cb949852c66764744754b198588791d85a9466a7c52ae516153250cda59169f41cdc4b95a1fa8e91956bfc1c60ab94f89da4e49e0a4944991b2f8ea948291d52ae4097c74f696c054a1fd3745d324691d85ab51f2b04993e51a4b2d52842e5629483a6c9c2649f90bfe0a041a36429294549d0b4954b055c87b946a514a4c842d163da965acd08b1141bf127b27d293e54a295332556c1c3ea0a06550a2d5a0ba4b58a8eaa423435c744fe3b0b56a2c474d62f8859166b97a8d4b131053f51a56882a363a2b4914c8474e649505474d6d313744d8a56844cd6ad8ea2c82a3a7b52a9c939224a99a24ecd9088ea46ff49e0a4a5013e44c5f2fd10fa08917c94b2524e5150f49e5292c149381258b055067e27f05a7cb44c4912859a216a1026c867e879dc4fcee449ad4a9292102ea967f0b56c76261357ea551d14b2112149e5692c149287149e0a8ec4d4eab (by decide +kernel))
           (br 131
            (br 92
             (chk 7 4 2 2 6 14 0x048410b4592627c4c5064285a5444d4b45a7685a8d7a50c7d23c7fab5624853b4ae220a4a8e9a0bf6190ccc9f851d342b6db318bc2c458f6a752c544ad3929ab6c8423cf625eb39f48f69a17499994d11745273490ff49cfb21539274acb5c2d212e2a488d62d34516436da0c144a8cd1e6220fa47ab4cd5888aa425487b314ba454db4d03b4ad13458a7115213dab54b25 (by decide +kernel))
             (chk 9 4 2 3 6 17 0x012d3287b3e477378f28b24c26eadc4d158b9fea307b529fe3fd1a45a7c17b2728d4a7f92b44cffa080df2d35a8e2e146a50519bd4b4d929270f623d4aa30d651a7cfaa927e4fca6cad0ba0814fb79fe4637a2c8591ea324e2e29a7ba9450a7c29a769392abc1f45292f7fb54d609593a951e18a7357899a62790de6b088a5acd998cd35a5c0dad8ccd4a66a3c3e83ce1682af3d8af17a66a767f891546823fd4f504fa44c9556c6688f15c6f89a630b8bcb54648430a547b85f53cfe486325652b2d2522233f4ae5a8ccec2325f968471bd23a2abc46a322368658a5e45c1ada72129f196abfc48e5290a3212e3523d172df4f5065b1325a10b4cd4a4ccc62e0d6465350b316528895552d455343bd0e42cd458b1283131164aa4422cfeaf25a90a3222c479f6260ff4145d1957b544587199896d5532cd4193f27e13fad962979ad2e4b5462554d4bc3ec8516ff2d64784cd1e4d3d90b4593f2653349e42090ccd1769a5a4d51a94122486836b53d1651c4ca09322868b1ecfe1163d9749528e16af8a8a316291893ac622649274cb34184d6324f67c96d6149ba32950cda6d25213e51618a6149d3e18b3149c37ced46a5132478a52c547130699fd4a1fd9222c7b4c87ca4e88a0d3eaf92ab4569f2958a4a56ad949178c83fcaf29516ad908f748480a528cabc3d98b27242ffa687b0a1a5ead7f95e89a2c4bd2949d4a49d5e89cae2a1527d2f52708b89a56c58287b0f956a9ac52564ad4a20d5b2718a295112655a4ae4eaf0b12949956c4e4aa7 (by decide +kernel))
            )
            (br 137
             (chk 9 4 3 3 5 19 0x0a312da0a5caf12e7d25a8aa3c12e47c54fa116a09bd22bd1aa871164c47e8a88fd4353e3a8b8ba941e52e50d0b14352a2aa123d16991156a8a2c5e1626218477a1a9e7f8e94f3fe82ab126454a53588a8ff98af4ad11d8c9faa54588ad0d193f490c752755a9c21d521527d5e8bd4ad5e454f907e4891ea52da25af743c9ba3c6b26292a2af90d72f12f466ba88c2d4a03f97cb2910f21e4d6a546ab44b5154452215a8ca443091b153e55e16cf94bd374450b52af51642c8a9f493a3285abc1bc7b97e4620a7d7c856d048b8aaf41f676859168705b9d8d61ac94a330b8b87b96f8ba3c48cde43d3d2f458d53e64aa515224b3b1526b42c8b52a25461f2af2f42f495a324491a88a3d4b172560b635aa54b2522d264ac892b457a7e4acad668a0a4e5f7e90b22457a7ea7b55412828d96c5c21daa21d238291240a22528fd10ead7cc94578bd50489216a791241cfd0f2fa2d563dc93052cfabd519266b0318fb234c5155e9054551a43cbd49a2c358359948d1faa29194151b371e516a51192b5791e48d52aad4ec511d458931bc5468b1722d2e28c51a2c6d25e4611d2312356d042b51651d3e2a48448e331d12e91bf5051fa8c88ba0849f4a5b14645a1e9f155890514b7fa5e6b2569792b9ba3c8ca3aa487ea3c8ea5e1ad1a6f1fa8aa1d174f25e5151e53c85a3c47a33458ec5d4a12e8abf505042c766218a82a2e4625e95a2e2abd0ff43c47a1f3748516a553857c8ca0c5443d6209f9929d798ea964ab9 (by decide +kernel))
             (chk 9 4 3 2 5 16 0x098cbd271271721f5b4ec8bc2c9d8f7318f68b06abfc93c94819ff4da58b942cff7b84a87ed3573314ecff97cac24aa51a74f096a964b3b276a5c9caea2e9acc41aa954bc9dc2cf752a2d1e17a46ae5073712f5c92f7f84550e4e2b74d041bfeb63fdee453d887d8c2e48b4b27c57d0d1612722a54f712a7bbfd565c5110a54c4a5bfe5e3fd257bd365629a9ad2c53e5e0ce6b4f91ab9257279ba9ca594b9386a906ad08734ae62e45d355355b8c8a514aad8e9194761611557c9ccd1278ba0a3bbfc3fd2f8ca1622e5b42d1ea502faad279f845c769e9794f0aec65161fd571d7f81bc6a66a2c669ec955791d0d58eb341eed54f97a64abc50d278ea32ff4187b33427d253da941e55e0daf75293e66d342be2ac915e93a3b0b47ab4246c52560a2bc9724c5adfe9fa42832f2a6a168f5e87fa2c970a94c581a6a3a45e168f52ae65612547a944b4a593af42b31d23a4750b45a945186d8eb3487478514d58eb348741ab43a84ba6a83828568da22d2e8f0d224e3a45a0c4fc8b41a7d7a22c1fb4f8c85ecd62e0d4ad1f453ceebd4ae3a4764a8f52ae66e17b1d26ea5454106bd5c9152468e92d5e1ac35a4dfe11c6f27c7bddd270d6ff24e25abd4b2b22e28d4f25ea55c8358f290a94bda04938e820e2e97d151d5787ba9e5ae56bd254238fe31a94ad7f8569e44d4715ee9eff4fa2c11d3c92aff3dd271234d6322be2a0453bd8e3b4fa594f05faba94415725781fea3794963b2f49c356322b63aff959ec1e63a48495bdd2752845490a147134af4ad0ad50cff1d7faad4f01 (by decide +kernel))
            )
           )
          )
         )
         (br 92
          (chk 8 4 3 3 5 16 0x02668704da5d7a62856e3a9780cdc2f51d9894a4d62a2827745c41536415564154ad14bc7c4bd2e6284ed3f2b6429722e8712ebd10ea0ac62afb068a5e47cae0a2f63a4ac47a94b1928a52ad1d28a2f60a295a2978fbdc4d80af155ed24819054ad7a9b47847c5691b3390a94267454c4b0c9df608d27c85364fd2f858a0cfd334bd16bd216a0845ccd6297c5c458735297b2b10b59d7a54967958b1a08a4a5733459a3054bc1c23ec54551a1a31f8290720e0c59aa2b2f8ba428b34490a0b1d5284bd167d47cfb58a9c2563e22f1f5e80df1fa08958baf60213f0e7158f8536325694f95a7f15938254bb35127158baf5f607b48d2b2566fa093f4adf68baf60eaf (by decide +kernel))
          (chk 9 6 3 3 5 18 0x0ff11f8e86b23c8ec7dfe4dc9714f4fe3a8fbdd36bd12b26b318c840d3731136446664464aa58f823e95a4e9f41a962e415154dc1369f4bc5453a30cd6662a6831f2071945dfec50a54184ad3e4da3ea524aad23e8191e14a8ca3d1f93af5ee236296329b0416b64dc8d314f94b1f2ae7b81069f458f74dc666e14a26f230c2a54fa3a9b20a4d6429ea624cd3d8eaae3ebd7fb448f9f256842e5a62af45865a568951069362a964e11543852a8d5ac5049c9c52c6d1f0ad9bc4456c542958a1274d5692b174f9112769f841c454d96c8490c5d2f09520d3e97b452ebd115122975eac5fefb1460e63ecc48f4da4a11ea904994a8f3fd529b6288aa4e7fa3c58e5a0bead07ea5938fb2468b345fe972463fa5e4bc7ca8d1e2233f0b11bc572432f99a5dfe9b5ec1c22a8d8f8f924c87838959530140c4aa063e50362c1d9222e1234522f254560e2544a9e63ec5116fb5287d907415aa4fb142b5f61056892b8193e2067da566d3cd344ad1e9d125368f2ad62a964e8ea9c47cac91e955e92b12b27cce42d273b88948d15a0893cd64b1f12342e8a404954bd2795c5d8a2f4484aca552f4bc7c29b0b455014f5252a49f8ca8c8eebd09fcf54f8abe414a4747d0b4acad8a4ac5ec852514a9556c9c254a50eb155e84a97c28c954fa2442c41a7d4642c674e52a43a4aa52560fb4592be429cbd8a294528af2750c5df60bb2127ea0896925320393acb424e5b194f5f68baf525136859f610ba2d041bd263dbed7a4949ea4b277c941494859f692d1656071318bd49d162ec524ea18382b62efb2567d95b2711548e2e4ae0e41df222e52bec8292b2b93b154eaf (by decide +kernel))
         )
        )
        (br 85
         (br 99
          (br 83
           (chk 8 4 3 3 4 15 0x012519e467a862bf60a14a62ab5237c8d31fa53ce6494fd8999c7e82fa266756d0e2e2948cc5d0f88c0c416a68b88bab60627e8fc06463e51d0f569891d158ad5496262731388bdc919ee49443daaf73f54a07b2fab30f21e95cfd1f27ea1a3f230e681a4643d3fa1c5c9fa2e8fbe59a27f172872393953031ce51933c5c9fc8c08b3fd0e7e8fc46261ab177abec44e3a3ed137a8918cd80a271d12a58c568614258bd4c547c5958b431438f8959896f12b4362c8c3d6729884a98b4391c4dfa4541c66b1929ea68957d838ab52b89b1622ff (by decide +kernel))
           (br 77
            (chk 7 4 2 1 7 13 0x0689324ee2615b252647e8fd4951d7cb463f0311127e663f82447e4f94e164ce2611544daa2b51392be49d99a3355a89c442f4e70b48e3e22a1cdfb0b15b110e72544e1efb0569858a7a83fb55f6f71052343d88d9a91f44e0a952161d6428a84c626f94ad1d7eab5a2085b44f28ad0c5691f4abf53288899c85130e64e6422733389ab5f6ff (by decide +kernel))
            (br 104
             (chk 7 4 2 3 4 10 0x023a3f456c96270311f23ea311366bf60705011b0b52c4e3a1018f83ba96271d2d28fc56865352326a8e9f22555a206f948cef1f23e26662506561ea4ca363a262875051d56c4dfaff1394b5150a7c4e2aff569fafb (by decide +kernel))
             (chk 9 4 3 3 6 17 0x03351d45c8b9233dd438ec7c4c4f74362e8ec4c4acee05f9cc4da70b0a16689c91396b3413f458fe7748d4b9587f89c7489c5686ff2067b906334263237ba07250f651a068342e3e1316a85328df214e2221c44a1e56be506f707f1192b62e929125f52c0c17d5a4395e8f9ef0b8991725647c56a57138bbf444d2b8bc45fec526618a7b4187fab48e94ad50ff62bf62642c5320c3f5435a43f5fe5f5283cbf52f138b82c47f2355aff059d0fa194399ab5fe69823a94d0dfead899dc2b5157fa0d161ee81a9489414227033de3a22637c0e2ead92bd428e168985f0414f92320e76af107138888ca2a4cd133f25680a1e358ee44a9445d1246a1e43d4a89bd5aa19a8f9ec89b54435251e64e4963ea37c84a99c4fa564ad9a7b095234ce9994d96a8c96c4dfe12552c3d1945449d1952a2b130893dca18fe49d4343b25ea2873f23e3fa5d9a1fc8925e260d562927239bc7f47d4b170453246f1fd4a3543ca8e4e5448fa8e2619a439aa7fa1c8c9f86b21d3e09cb24877a9339394e1e2629093ea348e3e1fd1f89c2c3f92a24a419fc92a9b0f27f1f66822daa7f2671f89c4412d38c5c0ff3196c9d0f47d9a09145ce448c56260a7134b54a14a4fe87132272792be49089fc2cf996a32235214a5137a894962a39634a5230cd2c4a73f859334fd41899f32d24e99a5a98bd4438f943eea5bcf9969132c67f15a1961464bf9139f9f32d2da4ac5622ff5689f96f45d2366849e5a6694c8d48929565ea10e3f1bc244f2338f53997c3387e379ac43e86772022f8393b9fd4a174a542c9944b5444d2d6a892a944e64b135691f11aaf51be4449f21299f91a589f34356bfd42fb (by decide +kernel))
            )
           )
          )
          (chk 8 5 2 2 5 16 0x0d14ac24652af5a24cc7c8da022b51b3f4c50f9184ee21cfd4444ba2237b145eab67f3317223d5a206b97e847cfe228b1ea990ad2625ec75fa8db46262e480af4d10675289f1414fc9e6213f278ac6c4d6660679a92ebd1224fc14989729ac75a2fd18b118fbfc25dfe27256a62ff1feb93b87c9faa3264d5105122fd5c95a21d472b58a4fcb988bfe263149f95c5c1ea52b14fe222c5438c98f87fb147fab4ee06f44d194954a43b1422d8af54780df236aa0a7f82b6266188b15362c51d11ea513b7fc7c45c8b7fa163f881bfd1ead08f45a3f110ba3d54b255cbdc8995a14ab9056bd6ae8db263e1aa86bd43d51345c33a95aa56b14b923deea7 (by decide +kernel))
         )
         (br 87
          (br 123
           (chk 7 5 2 2 4 11 0x03d5168d22e2471721daa495f27fb14adc646887cb55fe9b09991856a948e9ab233790e314953460e4790d35491a7d134d8b9345270b10d45c50d1328d4a2872d91c4428e17075e88890b90a5291ab592fb (by decide +kernel))
           (br 125
            (chk 9 5 3 3 7 16 0x026e1ecad5ea7c56c1c4352f93886a42a983897a5c4fc9c49cee4867e4854554d2643a5e49e57075e8aa9ec95285630b03ba8ca7a6a0e07ea8d1240952c58a82765317d12a32a54a14d1f53e8941c92906a55696b126a6cbc519a2253191072d56a94a79a25c95a9589bd86228dc542b48710d49cae8b075e8a526563170444a69ba7d465696246ca912146d3e5488fa369f56c5494bd59227b111135691e12d5691f5597a5c359322523b46c22a3b44cfa4892b2d5690647a94948b2d567e4fe6e4dea62b456d554996862d967b075ebfc2360952747d68a7c4fa964e25e9ca4a9f24aa58ba8c7f94b07629374bc4be5b0712f49d1b5193d83a56c55ebe4518a35088f9ec54d515bcd610669947154d63e9f0d3b5a8647946202a31faa1ab48f29d4a4ac51a7e0f1709b27647b4e2245d37a193749d1f518ad2eea327e0e89c2c3f53e0f6fd4562220ca2c454e4ac5dc9f83a7e9bd151349e17235e852a2a928459ac7f43cec518cd4950d3d451a4e3f9a646a945193f0724211aa3a6c555b1713788a0215e1a8aa4a8991f03341ec2cd22a41c9d4f23252242d324e86a42a318151c5480a6f230869de468a8df1356c2d9226ac54342965aad112528f60fe8328d23335135694f1106f6683f8c5516172745c96a8a9dc8e1b070838a38ba469f628419473b48c52c4d5b257c8952531312b2326ca31235294641a1c5294e7b14a1f32d28cc95681ec8ca428b28d5aa57ace45e8a50994faf45eb165a0f645946a52c5ea292a329c28d3ebd2c4c98ac1cb0a3e31451a26a5968b92f66a27f552aa4da6b1f25b438ac45fec7 (by decide +kernel))
            (chk 9 5 3 3 6 19 0x014ad128268901345329b0ee48c998f8b983a8c68850e2a7c92d22e0f4b10741cec53a764598b2306f0b91c9de824cc2d460faad29c9d848d213ed04a731b54454f941c5753af43554e68a4c2b489809a2994dc4c315f25157a649ea5693f0fa92be47cb46261724ada2bd141496561f495a0244d2756d057a63b5446d2b5e895a1a929367562be43e9321f4354eb415e880d058e92893b25f286889c041f57af9689ee4604318c7acfca635d2c3b8bd324d629c93b24f98dc8d0e514ad3d50d21c15b5335b544f60a18a736a8d5265eb2b1059f8f9414f595d1d1b4986325a80e6c272916284cae2d556a034528e405514b4d60419c4d643526bd18a31b54b1a2cad1b8b8a91f23bb14b921a41df22470708f8fa0f475ea5e7b083a0c9e404ee8724e1471f3ba7c8880ea41a572d5ea2a7d8391107544b1c2448d9d57a4b592958f937c1d1f6285cc4c5e927070a9839bd5a15abd809eb4113b518d51de560de834ee3e28c245aa6f838833f4a341e2620d2b24244c045ec1c41a5e83c4d5a02fa4e0ebd5cc5c1acf54047a8de2f4f7132555a9908ac4d2b5292b06b52a471f2fa3aa2a2cb0552d0d4bc20c8652a1e4f070ee1464c90ca54387747cf7135eb46160d63e90baab1c455aa88a361bcf9122954de0e3547e88326cfa9ebe43eaa4c718ead89b14418a50d6ad26e268f93e4abd483889a46c76ac04b906b254f517a6392a202c7a0c1d5a99119979197e84bc8d1546c4555a47a963e09b28932fd0eead46c25d5a41a96262445269ac72b48309fa5f15a5824d533ac56160d73f8d90b47e72bd83b4420e268f84b6de4b541b1b144c94137926ad8391f4dcd19d92d4e45c943498dc5dfed3 (by decide +kernel))
           )
          )
          (br 83
           (chk 9 6 4 3 6 16 0x022d230b62342f4d519e466324d16ff08115aa525ea8864ab5162050651af40f594ab54a235aa20c35ab4a35e98c5185e95b01344c6990e29788383a4dfe9b058bd5fe1ec91bfe963d51125693a270541c83be483a27170ba8bda8a52fd26656ff4984059282c7d0f20a48c4b8668fe47013d5927ca1f2f1078891119a07930cbe3b013d59248d077ca7c13189a1a83af4f997a4c14b135c8a32b4256fd3395aa527d8a14b7ea95eaff4dc0c0cd363f8405ee519f26497252cc63e28cde083a268f7ab2419c6f89b5441d72bd058b547f9fa1e20429626b147858b560e8b11a1eed5226c98f8f91f35f226673dcdea38b8a9a0e7320e5ca0c494d52f492a1b073f66293c8c90be4388f3114f8544e695031cfe8633c4c791153560e2b466b54bd338cd15b154ca0c31915246d5145253155698e862426a97a63073a988cc84c69f28b2383a2c458f53c9061eaa6c1d112664248c835888cc8c31a0c99669ec2355a272ad2df474cdaa4c8a1c8d634cd7a3c891a34455355e98c6a9ed16a37fbec6389510716e56c76a9f23141129f9bd2f7db5464c7420e6f2358a41c4c8975692b839bcfa15ac720e95a0a41c914ad02c509183907959314fdf66f6ac4c256f99c833bec6b20c4ae26636a87d8c6c703c9bc7f4bdf63271549492c4e0ec956a943242b592a510d64c4df6b12e62e2572f20a889f20899587390b5462a4ef928a2729193c14b997c1c485194451d4358e12b8ebd4fb64bdc939378e97317498a31929183dd0d484f99788d9c646c9838fb146838f928b074c5ab138b88dc5c5323d4ac510ab943845937031eed51aa1317dab4315f6d552c5c045bdd5af564c7440e4f111ea4fc8f62a07053e463ac53ed3 (by decide +kernel))
           (br 105
            (br 92
             (chk 9 4 4 3 5 16 0x011643c4c22d1e97ccd1f40c4ac10e8f9fa3f1185bec144a31f64355b2f8589f90f130a556a1afb47e22f722a88a6243489a833d09b48a57059784b91e8b0fe478ee1fd16a312e0a53ab1d1e7b0f61fd2f22d468705f4b88797843d04fe47a4e16085d6cf65054f45b1c22eb695a2285a5c4ba1c5166688a6e470706b85885a8d117d88fa5ca312b7dcbd117b88b29a89a5c4cc7f4592e6f037aaf634ba4c406167d9068783c5c1acf76891b80847880a2d0b4b856b4537199b8c7043a14ad1bd366d1368894618d2142d5a9710e23aad28e5e8dc541bd2e5262a8f8992f19ca342d1b23c23d3337a6e3e15b154b45188ad96624cc9747a2d1b08523c97ab482ce6669b838a6a5c629654ac1c22ea3242ad83856dee2315010a6d48dee228dcd5f61f64553547a8c83a6a4843ed1f51cb5ea11733c4ca491f0782899c1c88c4c9dc5dfb3920a5e847bec96c4c4b91f1f8887d8f645a8d392730583845af5177ea0c3ed1347e5e12e47bee1644c98a4296c1d1b2768bd040fb491e60e90d344788b4ba0f118a92d53c8b20e97b1d0320f4d7a847d95117eab414f56a2297136c7121a7a8c81a3c45c5e262729fc4cd145e6e3d4d145e3f1d52bfc0ee43c4d1f85815a7b459470b7d90b4bc8b86f1fe0a44e168b24c3ee2e2549cbf45e917a290e4ac341bd2f51d5a95c561612295c34378f71f82a5e0e28d0b147b3c4442820d0a9710aa385856cfe2f0d085a5e1b1d09711686a3ea383c1483c95ee3f4ad15556895555fa22d1182a5c25d5a9b043c164652a8c909ec9f9fa8dc549083eaf50e1ec9cccc9ca2b4163856cb51524d1b8bc1c12f3f568859a8595061169756c451b8abedfeb1 (by decide +kernel))
             (br 88
              (chk 7 4 3 3 4 13 0x07d51ca512d6abfc4b890a2a4a8dd273dc8aa4a9db1d4a4d885b1e260bd9fcb431c5ecde228dc55fe2444ccbe1ecc94554a9708ba168b63864a952e4dc4c489924a422caf170911ccde3d92125b334bd29459464cd414a50755090a2daa146c942e2b4963bfe0ead (by decide +kernel))
              (br 94
               (br 131
                (chk 8 3 3 3 5 15 0x024c3ee1aa30489ed2e23c809f49151c4c2168d9233323717122fb51bfc4bdf285a26d104b9e47d1fd460d698a26971fcf624451c4d161eca34384b97c95498931ec3fe4e6f22d1e23c255223a91e215069768a94126978f70b48cbe25c3d8aaa2a971ecfb0b0de25cfb2312e1f4df17898a318c12f138b9bc2f9ec4b91145e267f051c546f4ba4c89a3e8305724e168f5286a92b2d21697a944b5227d1223e93344c7d4581f4ae46c844866f2f122957d89920c2654a8b85a5c3ea5e0d65745a16485f6242fb4ba8c1ad0b998837da4c859164e54f51a3dfead15a3e46f21c56b1e4613f6490e95b14a7c8e260671fa4fc366f999f6c9099d4d47011553553944c90c8cfb4b854e8a909394f65f3326e38becae49ab5fe9b (by decide +kernel))
                (chk 9 5 3 4 5 17 0x03ea060fa8f12f2b7b89f8b85193e97b551b7d897bdda228c8f4bc22f2b276fb47d2ef756847bdcd18ea443de16418838f841c44fd49c6392f0c25325488a0d3e47ab5f61278d906fb08fa3e76f768a948b89f08f6aab6024551d3163e4641f47951c5427e2a8fcf421e7a27a87428135554b9f432a32a5245471113e27daa09faaa5cf951cbc1c4a390e531f277254a54fc6c2d6979e92a1e4915184b92696c844bad73d12e4889f52a8e22295218d9372944aa6e90a5e5ead0f2529228f7d847616ad4040f3154853d8d92efb09d919f642c82a2b1b4fc7da2ff11947c48cdf4f4bc17ca7c549ebe5237f9393edee8706b7b9fd461114bdf653e16a31ed2e11f48a8da20f2a507fc2cae316d63fc808d53ec8d151f6a551a5ec708ebdcfd8b93f14c9ba028b3edfe08b3edff379789785f7f8fe8f90657859233da5d5a42cc7266ff07da5dfe3dab51f1315a7d86f0996acdd1f12f1323289a3e909139784a90f578d890c6d371aa7e91e4dd3e63c7c3f52f4450f1399b1410efd4f89bc6490c7c90c4d5a27e36d10938ca3e31c87898a327e479264fab62210e88cdc56a5e5e8dbedfe20b1f15afb08791c4c576471d11f6a880ccd8a68bfdee9b (by decide +kernel))
               )
               (br 86
                (chk 9 4 3 3 6 19 0x11347425d166387bc7c4b98f0744cf620e9b1073ec4d93230f541d2e4ccfb08f1966644df66f01f67ef57d8acbd63e7b6388f116970a331d165f25e25e261eac79d9f5930b091933458fac789837a1a8ea5d9317042ca4a2ec7070d71f1464192afb26d8e40c3e921839361365192b4b7db1cf60de2a48b1bc206f589a027b3e8e64bc89b1c9545e0e9728c4a58e2a48b3a8f5404639f4f62729dc850344cde9b11f1e52115d134d8a59ed2151bec4d9f68f64bfc1930b7a91e7b87d9bc8f40dfe93097c0dea107959dc41deaa93e9074d88e88b10cf29103ec1daa97a261f6d524516ff0d5278839ab310fb6aa76ff4bcf69b63a6422e4222e45c9b3fa2dee345fe22c7aa0e476263d5164aa5d9242cd121642d1622dea64c4c2530b45cd62166b5188b9ac7b22e45d232fa2dab070a492f2564333359232234b12d42d3390894d265e4a9ad16141a5a17492554612985a2e6b0d6689414a51183a2c2f86342cd6a38991305742cd61acf6a38fbfc24e89b54de25c25daa7f859391161bc751ad471303f8392e29879185460a68b4ec753da55fefb2661ea8b242369f6264ce3e689321b5f602fc7c3ec1dfe610d53fe0e993ecf69b63825441c953ec074a2d5c189fbed326f85b1c85c0cff3451ea52068c851a4a41c5d2f255f6113171fa8a9064aa4206214e429392b1792bed9211f0b1031334191ec98ea464e49ca6616f77a851a0c80b249d87d07d629d53b3da364c9a28bc7c8b8519f58e46c1fe2b174bc909aa7a9f592484c52424458a83112308ea9552bedfe1233c9f4c9444fb0fa4c8e29b88fa37013ec909fa97a22c73c87db54c94abfc6392323f032029bc75116abdd369f (by decide +kernel))
                (chk 8 3 2 3 5 14 0x12b1116287b28cc7a389b8ebfc10e46bed4209196a8c1de0e9320c1d6564184465afb48a5c41836c2d228f1f6227477ba0e8711f969f64cc1dd461d52efba3bfc41cda1fefb47d0744e8e95c5d8ad503ddf6d5508a30fb9688f26283528fb7ab548591120c37b563e21d6b0ee28e3221c911f67b1146d2f7dbfd8a037c7d8af722263becf91f64c8fa0da6f1f7114058aff4da7c1ff073e9f63ed07001daa359bc7d4dbfc88a5e89847daa6f1f5fe1226b1dc18a1a9b22685a57411ea3991142d2344d033d9f485c5e0e972165184fe2695cbc3ec2e0e1f49b226f97fa3c6aa22106a58b88bc7c46e7a4ebedfe20a7d4da7d8ac9 (by decide +kernel))
               )
              )
             )
            )
            (br 125
             (br 127
              (chk 9 5 4 2 5 19 0x096ab41fd1956b543d95a548feb118ab1afe222558f83cab431623212c4f6142d53d4464b956af60e9f0f5354cd0516863fa1eda06b96af642445193259a71087d0d0e1ab194b59a90c044cc96c8e168c8f543d171aa5ec6496c8c14a5e90f65096d4d4b41b3c56860e74327f198883791a28298a663f6a9ce0e950575e86698c8da1a0c8590bbf85062b234c48aca443929529454c8875ecb6862433f27ebfcb623135683fa2ad52641ea9544e1650c41c8d41a272d28683c563248d1320cfead58868c554d24621d4d8aaf44551996a46b14e40c6a58a8238958aab57a4fc443d4318e2bd96a2b075ca2c85841d0e7e4b496a3f118aa0e25aad41d3991843c5452c6464ce44b4f98f92d22e2ad508308396a3295569152f5731111a419925e88cab4f307a583d42b54ac50ad96af66691c1c4fc4cd7b2d56842af5731190896d9c21e5b4f48c64ce417f8aa632d2873f2733348d5a13196a7e91ab57ad504ccfe5b1189a6c1224fc44d59685ae5b475092d193077a8246472d454998911c65b1112196c1d7a235624b4b8d3427e5b1125b390a6a9429c553e0a641a2a9f83af4b15c9315150707aa354a649f3393072928b2350c8fa4694d8d330ce4562217321838914849b2548d2254a44433c4c91a5498a2a91a9b176a88d588830e3557ccb4246bd2c65a8b87ac860e2962248c88d75aa7c9e4809f22247b3e4e23188a8a58c9ac954684aa9483c84f94da2d5aa3 (by decide +kernel))
              (br 77
               (chk 8 5 3 3 5 15 0x04c53f26f1515a4ce1e7ba1a25c41cfd156a8a54547f64c443fa7e4963e87be419a39c0cfe99880ccc7f9f838993598f84f1fdee47c5697af927e495158fb250f2307f5692b10e8985290f131ec730f7233f814e7e8fa1d1ead6a848ae42b50e8f0e6918fd43c7d7a0fe23d3f3dab59213b888737eaf456b261f0b064c9495568950f6a2a772111b1f3dd721d4a509598b5498b26460e6ad09dc44e6bd858aca42ad2f417d25439253ca95f29f (by decide +kernel))
               (chk 9 5 3 2 6 16 0x027ccd0e62ca521074fa1e7385bd51322a10f39c2ca9c5c1bd2b236a9257c8c550d191fd0b107319ac254f739a3e763e50b0dea7887298439acc67f23d9a0e6a194323d931710e0630f27ce70b7a8a193f18c6f0da876a84de87150ef257c9fd0f0a5859f21fcc68f89ab43da2623c7ecc437c4d5abd07b87a0e134ad1f47547883bd4a691a2642c35a86899138582fcfe46fd21e1ed3f1113e1cc7527d1385a3c27e2248e17075eae4456260a09b67e8aab622127b8a06ad345f209e7b4b843ab423d5b1308d0951f4db1347b24899f223c7ca446f1f24b8da8756ac412f1356af4478de83ae62e1ecd50a7c1cde8b918b12628aa4a93b2483847d2b464f73f0f699c55232330788ae4f94fa0c8a94f47e222668f0d31f7c817d166b51d2705645852ab48315b070794ba2a2b54ad514ac937d3c46844d1aad6a97a2265ea34a97c80db5466b2456be46335a3c6489dcd45ecb525528d598bdc5289da26ad6a9920d596c54b125af943c7e2e47c8fc44548bd6287b2266f49d5ad527283a4a314ad8fbe466b26461721955ab132414b173e55ad50a96a97a404674654a295ee871075ea46409326494a1a2a52b42bbd44b57ab93d8a53e4a2a6f2343c7e161074657a9390b464fd494f907692a168c91942cfd4acec3f51f3cc9d5a68a942472d22c7942cb187985c1c4669a294959194f29f2d8394f8a91f9ac457ab9137495275692549d922b4c985bd53ea3 (by decide +kernel))
              )
             )
             (br 129
              (chk 8 6 2 3 5 16 0x00ee12a3f9851e4bac420c92cad133797ac534414b177ea22b90ba469fa869625e9730702e4f29f9d87ca0c7f88098a83919f34b8f87cc5c35bfc345f217cce7bcee263e53103ea0af57b92e3d69a989f268ced1e45c9f1ed2309f568a57e99a253753dd7a0c2379acf764cee0e504244a5379ac13a7643d0cd108b9a26b98a471f85a8c23a86a42c956862a0e86a0246af45eab5ee3fd3327cbd3d407f9793e7942daa7c88ea0e7ca7d0b64853d0166b54fd434a7c76461ee4ad13a0bd5fead3e92323a91a3e9f3e411d4f9e42764b4fc8c29b234753e153331ad1f484f6c920ef9569f64a23f1d03cc8d3e89b544be630b2224c51f0f25ec36463e5314fc1cff4c856bfda29b (by decide +kernel))
              (chk 9 6 4 3 6 18 0x13110d8fbe42e65b9d88f16cc60c59ccec496b74f37c5c9348c589073dc41cf34b0f54687aa345297a6321e327ea2d5a117231171541c8b9527ea944b456b15c93b20c998a53555a4ed170d537ccc93a59ad8aff27e8793f3e46a8f95ece50f43a462e47b8bdcfcc6ad1aa325ea28241a1c1f279438919e53331a947b87121e9ebd1ea8e94f4ce5ac9569f40a152bd4bd20291b24838a31acbe3398c50696324d57aa46875686722a8ea227e97a570ce5097a875ca2c50a42d10833441aa54f71929098c1de028756a65fe9b1075884f90a5ec1d726884fccc91a5e47a1e4fb14d1266f513345ae53610d04fdfe66a0bd4d19ba3c5291e2e53b4f9eb0751891cfc5e9aa871624d9a244572930bd5bd079ba8e2641c3b8fac520e1625ec1e66b910752b4440452c4d5a256ad15b0744c41d2b3dd1356986660d62352a2846552d235060e282a58093e14af543ab5164b51d10125647074c82355aa5688750752b90ead1a27b116bd5ca6c50494e6e962832380a324c8438f52e51628f412dd2c569336289da95726f1114e547998933ba5ca097262c8c99898cd474f52663e01ad3ebd56897d34bd62cb49da52a6aa6f525b150951925727c6f56854a958a808b15cd049983a8dff0b (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
     )
    )
   )
  )


theorem solution_aux : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1.H4 :=
  closed_to_case closed_root

end OMA.W315R1H1R1H1R1H1R1H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1.H4 :=
  OMA.W315R1H1R1H1R1H1R1H4.solution_aux
