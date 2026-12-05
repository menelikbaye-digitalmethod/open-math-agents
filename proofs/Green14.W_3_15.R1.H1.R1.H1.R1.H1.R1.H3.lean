import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H1.R1.H3`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R1H1R1H1R1H1R1H3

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



private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 95) (Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 120) (Nat.shiftLeft 1 217)))

private def rootB : Nat := Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.shiftLeft (low 11) 109))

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
    OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro c h108 h120 h217 hgap hcol
  rcases hcol with ⟨h91, h93, h95⟩
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h1 | hrest
    · rw [bit_shl_one h1]; exact h95
    · rcases bit_or.mp hrest with h2 | hrest
      · rw [bit_shl_one h2]; exact h108
      · rcases bit_or.mp hrest with h3 | h4
        · rw [bit_shl_one h3]; exact h120
        · rw [bit_shl_one h4]; exact h217
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with h1 | hrest
    · rw [bit_shl_one h1]; exact h91
    · rcases bit_or.mp hrest with h2 | h3
      · rw [bit_shl_one h2]; exact h93
      · have h := bit_shl_low h3
        exact hgap x (by omega) (by omega)

private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 127
   (br 129
    (chk 9 3 3 3 5 17 0x0314ab222d7324d503aab63a6291d6184ea7d1d11740a844dd2721d96b5126ad6ac6488a3a4449ba569aa7a4ae3ad511d95aca50e529ebf632232fd688d522e93bf51d7a9110b145ab429d3645926fd898c327c9318a29dfa18a8ec44fd5e833e0c9328c831469f22ead2d5ab190c37eb4499a764751930e1635536f5a6a5c3f5279a90b286cb9493312765cf432ea3438e8d3908bd116b525429d6a4aa8c669af1b24efd2aa4a5fa50d278eb2c9d9358788bcd63ad58c90b12949e16a311994a669e8a79aaac9ea6b1b1324899229e3acb8f893464828d18ea6b1b24e5391f82b2c47c4ed9d278cb5656cf1278e9fa15a49cbd2b18a3167b2127b2916a286adaaa7b1d89813ea17e95b2b6b8315fb291aa1414acf59a6b96a62cd40eb4326cb5aaa6b1d8fbe432eaa628c77e8fd3d4b56182746daaa8af51133d587410d743deb4d10f12aa114f574e29d7acd467ad42f9faad4c829c8733d566b93e9506bd35297e93e3f556c50a0aadfaad2d5f20cf2ad3b554d426d1b4bd4320efe13e9946c33cbd4e1d4ab10f4eb3d96f5196499193e58646d3e2370b50d32b502fa3f0b1971907363bf556ad8e889a8c8e92b8f94f0c395ca55310b1d8c95347626fd055c74f2116fd69ab447d13aaa568ea2f1b5e850d0b42ab42a2a1c7527255962accb22c28cbe45c2d5a08b56d24a6aa45590e53871459b4958dbd59331 (by decide +kernel))
    (br 105
     (br 86
      (chk 8 4 2 2 6 13 0x0405194451d11d658e71f11d456668f87d5245f93919445159d9ec8ea2a1971f11713aea641cc288c67d1d5164a83d4a27d2667b46c999ee8b4f9335052623a9893e7d2548b4cc84458fb46d3f172424c63a9ea2a13b37aba8b45e3242d3b8fa2624f1545e364052d13d88a369889323cdb1525a25a939cc7d6a94d4865e977d85d0fa3a9312447d45ccc9788aa2e621f642fb057a99271783af4899f6484d713745c6445c4c88a36fb8a84ca2c88a3290a92c70de49af60e3ed15106459270746e2eb1 (by decide +kernel))
      (chk 9 4 3 2 5 19 0x009ea8d8afb20a535059088ea422162a89bd53220b490817d8a97a93a98933351332109362c5cf98d84a5ea82d349d0a0a75324ce0b2145cf98382a5ae2a522146fb4fb14b98889aa6244d194c63ad110744d3af910745a37177eb0c0be7d4f89ba029f48826c74f509327e627d202894c820e2e894e93b45c9d2652a2649d22e9ea54b783ea649da3c4df2174fd4744aa64a487da7e329887dd4e5a3f66a4c5354ca3ac7145268a6a7cfa4e91525cf544d318ec848088748a3a0fa45a5d3e8d9012460f1725a3ed13263174891b11ba3c5d3ef95094125cc723651e26f923a48a768dc5d5ed509713f154763225df68988fb45134c91d49d174642053527e328bbed1f05d41889c051d2f84aa8f1746499c753f310fa0e2fb1f53e4d91728d0240533156a88a972fb1867da2f1944e2226f3111525d3685c7c5249922e2a98c4dfa55d1722f3b0c321c7d2553e54c87101ad9f68fa7e8e14c958bc56361318ba2ad544496a631b0fa3f511419228ec4df2085a2a8c9724c872548b0fb0d9167d25ab91268d936458a98b9295153d06f5192645d1cba9121645a8e52c51aa70b1468b26eca832669893326549969535967b0183af446d075e8fd17b1b08ba2d21a3c1d3a2242a685a557b3345c12f4f48a422768daf68e0fabd8ec648ea0ef523a2449b22c34ced0b41d1b5ec054629a9691748a02d53d48dc754228e80af4a3a030547552cf11b1064fc54995e89f24222e8327e329503cc553ea16a88ab5c45d2a07b22eaa5cd253d99c1c21cbda4a2f138284eae425dab198e88bc1c8bc4c20f4b8bc65fab1 (by decide +kernel))
     )
     (br 125
      (br 106
       (chk 9 3 3 2 5 16 0x045ccc8ca5e536630f22a96c9c9d8792649531a8c1469a4c893d56631b0ad8aa2622a98e1d351164653567d1c4d898d4c9345c1e3614f155189e9371526b114b92f14b8c9194b9338a91924d4398cd61e45480cc425d3e13a9746d264553151d264ebd089b168e09ba1cb4555373113651d3f358d92e4bd3187851d8d1b06052363a4ac33503cd8e932d11e318a34fcc64ef907b4648397a9b0e64db0c8398741eaa938d831c44934b8932c68b12f4988b53d9c618e699926978788ca9c3dd1d0b14d87a0e4652e8da4e4f2b093a7c49cc6a739853c9d2d4b84c68653c3ca1c6d134591525c8a9f24b64e6351c5c56a6a24e8739831a1e861cd434aca1a6a95a9c4553538ccc0e3432e8f70b4593314313517154642853f2d29699cad361173114945ccc56cb62625b1747d134442b47da6c642465b1510a4893231cc43ea6d46c7 (by decide +kernel))
       (chk 9 3 3 3 6 17 0x043c975ecd490bd52d04fa32bda68232bda5cd66249df2a319233d7a5a9317a84f916bd29a27c8b5ecd62a2a427e2b277c819e7338b0c454f538a4e2e33c44b149a992cd0c998bd451d275e89f17b4735e6a2024aaf454a2e2f15428530ce26acd2d4f53885b1ed52c30a9d0c9f3e4a68b16a9b12a22a7cabc8b38936934c8549329f28e9aaf453c8427d418a9414d663171315ea6a8a9524d93562be5471b12926267cd52112d58a62a6b1dea23661963155a8ab11b4b490c3d56f966b2c054c5e531b33c8b92d63ac4c97a8a322c9f099a6963155a93d1d4f927c9ea2ac922f2d628969f2c33259a0d12e4a950cc599846d3ea330e4e0ba9151e5228f653266315049ccd2e0d6c324d5e18a9f519173d0b951aaa29b4b4bd3b4ccc312e934f8255f28ba8c972668ba38b9254c595cb57b0704fa6c83c6467a0eb921e2e66613318d0a51ae52f355e8518f938cd419f6d9aae45e8a5cd65663c659a4d5552d450c48cd57a44cf62a0a8b0cab87a666729687abc6693e5e94d9e95345e2b1b0fa95a0e4b9f2224a32466a9d02553e44d22a35e9572d62c449093d49e2a9681c67acd29a2a943a2894c5d2198c5445a2e94bd59222b110c5889198dc841ccf698cac6293f171216684f69a918aa5af9559071218c89128683a2c9785c55622148a9f291099989f28387ca86a9163190a70b8aa2c8d83e8a321838968f29f242634b9431718aa5a7d4c4917ca8c7c8af49c38c6e2a0538aada8b36885a4f854ba4d7aad (by decide +kernel))
      )
      (br 101
       (chk 9 5 3 4 5 18 0x023a8fa02b5274fd04cb0e62f522a10f67a2e0225f158f858a3eb58c840532a343cc9988cf1933141c41ca721d3658d012b6328b1ea94a62a98d8ad0a0a8e0e9585854d5c2c55a64c1c22daa156a98ecc62721156498a9618b195b1f6a8a3c64568ab8caa69a16af7116355ef1b49e624645aaa48ca559e1070b1534b058a2d520ae89d4c2be6754b0d3622d271b09d828b1c15fa1cca0a4d2b2783cac0aec341a3695893a6e4c656157314d5274ad078db0cce4ac41e8e49c6d162a48ccec8ac2c8c84c9aa5f988d52562b3551a7c4161e4ac8dc74ea082a3a8b7aaa4912563d8eaa109899d3749e3a9d618a13d446e0a4eb3d0243850b0c53a2c67bdd26225074c454c54cf13a834c882a373d152fd33443d317a9fa9d55822a83a631b33916c34fb4409f53c64a0c9d0b5695109189a8ca1a16ad2623695b014c94f4c4408814d5328914f075084cb34414994452b152247ecc43a932ad5587ea9e7d29c8b25a49917132271f1553f55d45c6496883569fb0758b1c256d129d564f5624f853a249521e11f3ea8e62990fd47c21dfb1b43e6290a6a30d1f968912870f27e7aa16aa3a0309d5564fb4427a8da3f3568a64538af43e7a51851c7d0f24313558a34fa559a14eab27a51c7c519624991f4ad3e558a727cb14abf4a9163419158992627cab51c2d5a4551d4d48da1e8ecc4d12b56af9 (by decide +kernel))
       (br 137
        (chk 9 4 3 2 5 18 0x0a110a4cac46aa22f7099c1c99bf5a24c5297c96b1527e9a208f41d2f5b8b90790cccaf0b988a62f745862a244557a50df23e62ed52928a8bd9173187bf69625a629452625052f7b53dfa6a93d31623331417ea5f0f95897834a2e422f501475a228f07444d595ccc5151d4b5aaf7859071d453927054c498d4c22e0e8a931a9af44a52d8388b98cac5897a23ab52f55262c8498898d54b58ea2af98db0c4ac3e60e53854c1e571b33813a6ac8448af6670743d1617a889fb334b8f53f4a790a4c532bd1164c92d10290c754222d4ed56388b2c4bd2624c6568eb547cc45ee9b12983a224559222c4cb0d156a853917150ea1d45da4aa707266973dd7a07e9dcd74a6964c636c304dc85aa8ea36f77c826d4e3e8de22a751bd16bd14e15a8b224c64c4fd37b2407d4d9fad52f6622f4d580a6444a7651c85c051d5ea4d8e292f94c4989fa186bd83a2e2ea322e474f522a476637514998cb58e0476668b6bb4496b1c31d132b45c18f314ad12f97e88ea0b2b23b2123a5ecc5151eef98d92b45c3167a95be622ab (by decide +kernel))
        (br 133
         (chk 8 3 3 3 5 14 0x033d1b3dc839ee09f83af4d563ccc41d727ba0c888f53449933e868d8f540666ab1336a93e13eb1142588794fcce0e8c899b560268901345322d4f5345ee9308eb3cc78c898a2a2ad1fa08f799b1ccf7a91f33d1b808c94a49915a27d7b3314925b2199b3e0ea30a32f44ba7e2226a96d1e3643c8da1e5792ebd6a84bbf51b28c97a369f33c94a36d17a94d2f45a898cd57a9912e988675093a263214cd275eb5493c6e0251c11548c6d015e9aa267010b298d1e421231b7ca2d671638aa229394749d5b8da7e0e5dd0705a8b534a2d4583ccc5060e4bc9c88a860975ec65aa7ec3e56c3 (by decide +kernel))
         (br 97
          (chk 9 5 3 3 6 16 0x1354845ea430111d18b1522ad780a8c4f95b8b88ed6c8aaf41ac9b4f96b4d517212b71780b542a71d4d433c97a1c5deafd4442028b26262d4e2a1465e93e9b0c5318c5969ec25e022a4a6c06da8b9088b11721688ada2e2f071fa13335153174556a6290f1ae8eb44c386ac843dd5335ada9231468ac2a94d62e14c4753f5b3254f3111da99294b454cc62f157a83d8ecaf127a4a3d3124e4f64224c7b50e63531434c4e61728f315311dc5ca39260549ceb7330e2449732d4c49ea63271da7c0e694bf53d2a5314893e50c236ba2c252a9326427c88b4fa6e0e4b48f12daaa86a9c1c22e925c94f154c417a852228fad88527f0f3514393a62b88bd4f65213a853366ad1041d3f5b29daa588a3c1d7b218c8969074da4ea498a2a69122e622049d4c51ebd13d6a89d264bd2d5365488b5b4a9989072058b2124f1780c6c9a8a6ccd4b49c99cc63a1f3354c61e1358eccc4c666499730f6b894a5c11685549ee320fc7326a549357e93d62d1c4c4e7170f933e6a82a632723a23e0a62c044c5fa17b479ac649888f26d6a29ecf828891ed8ad78d8af43d2104654f318792efd0c52d43a93289a39476bc6e5e15f4d474a6c3c4ba63270d68d8f6c52369b04f8f6972764e045af4429169fa8d35358789f22e361029aa5d5f196a88ead44f6a28da5ac515187816aa8d1cf74d33e364744dd8b2d5564f198892d13d62c844a531172a3cb5166282e51654aef6d3164220ab9316233327a6ba5a2e44cd1649a84a728e9f7e839917052d552152539cd8a2b63899c0d5054b4cf5f4d87e9652d0e280a4c82a8ea757c6c536629e95b133aaa83050cd59e9b3d90a2224d119694da2c9e0f2b (by decide +kernel))
          (chk 7 3 2 2 6 11 0x095a2f5b1ad1f0ad449f2f7202cf23a7e88bcc5157a95b3149b10a23e3a4cb5e0222273262f733e3e1ae8933caacc48f9aec595ccc9994111545cd5a251d319592b267318b899cd4f945d2b67d0c4759e7ca4c26753153a3c642648ba9c059e464475ae5ecc50723a989053551d4d8d58cb3e424651f4cd419a854ca9252c54d5af310a7ae7494c55262c0427c81359214c59f078b9f2a3 (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 133
    (br 103
     (br 136
      (chk 8 4 2 2 5 14 0x043d2b619a67bbed070b9b367612da2ccece8f93b565454cca334e6e49d37a789ba4e9fb0cb916a4fd862d44bb0e4e83aa8971729bb173f186d34cc5c8418fe4561c9e5612e2553222d46cd6485f48fa7ccd3b2fe18655936851ed733f47c61c9c175465bd27045c3cfd456184ed36673716232912668659d47b5cad63b0d2665a8b566881a67351355cd5412f0d9f89781cae9e4fe8a13e3a8f73d946bd13751b343e912d51722e5123ead63b19 (by decide +kernel))
      (br 100
       (chk 6 3 2 2 4 11 0x11d09ba8c559471b3f61a27c972560210d8ba8c8d9f6b383b3428d32999014b898a8e0e9b26e81ac21324f827a45471725c51cdc1f53e19d67277e8cb0958b8854f916a39783fc344b53351c5e0ef5 (by decide +kernel))
       (chk 9 4 4 3 6 18 0x02ce4b9125ac64fd4dc26d325ac7c2566a40e9a12a992c486af5fb271a621a99102cd17a9b51c1c4c828e6afd24f056889fa2eaaa5ec32cdf619a4a9128b0a30df0f170d1378d140d560e22c204f7519564fd171715645898c9d9703040a75464d48fca60641d67557a8cb41e32910d12d662aa9f68fa1a23ef54345249593d55375189a8c34e8c35a92a22c9bb0c9b4284d8fd3251c349bc663621c8aa5c2e4cd86a3e58d692c5eb1714621c9728e1a2c5eb2720a22cd39acddfa26e939ea971867aa8c2464f036593b4cc10661a06668b0c393a767a89b19ec6f70cdbe8cd3d6b2a383a7c5148dcdc939872f2433f8288bcc41ed9b216a86acc4a4cbd2d21a96c9c5352d66a4e815e85a9b42631761af4cb0874c9724d848a645eb0cb98bbf42e4b5186bd81a7f2f05eb0c5e896af5227aa8e5e6a813ea34c966912e458d7ac37ec9e6b0103366a5acc5ea2f6021873119a0bd9acc53761c0413a71224959aa771908ca628b20ca1aae2e11d4359bd5aa4548abd4a6c9d96414cd8d8a189b8fbd47ab34598d18fc9c2ce3e534b393cc4989eb1504dbee63297ec3c16a3de9f055c9376189d0c35ad364e2068b1199aaac81acc5dd3f4b9358b9199bb0c80c9c7ba6daa1967f19d3f102405672e52f0334e5e2cc418aca1ac30bb31102cd45ccc598b33fc9c26250a1a8b20d8620c829bc8aa0b595cb4e0f2b20290927057376581ec8a6196b1956447d2e9bb2e860ea5eb445891f5585f5993e13f9ad3ca7932a329e9f8b82c5864dcd52e4d64e10652d4669cd66ef51354b95b4fe2e4b46195bace4e4e13268d666f017e8a1a6ab932c0b334ca326ede3f50eb33703facc06371d (by decide +kernel))
      )
     )
     (br 105
      (br 88
       (chk 8 3 2 3 5 13 0x095c4d1d1fac31aa12ed510a1f5aa65c4c6aabd2b491f68b87da289692b51ca1a2b551189849c55861aa7d8ec644ce0e65a222452b578910ca83618bb9ed2b32c95c46261864de368532e3b0d09720dfa21a831fa918389124e3610e950874ac559643451e0e55622bd04ac3522fd08b5ec74f6b90f6458d528b0d20e2f50d3dc4c2161b1d4889520e8aa2c276fb10a8b4b88b1746f4a9ec1ad0a3d8fe215163b9714aa4d72ad (by decide +kernel))
       (br 79
        (chk 6 3 2 2 5 10 0x011747dfa8889f964754bd119391b445f2910715ea0a4c814e6f0d4063625717405fa1f221d130d23b1988b0c23a4ccde36f5 (by decide +kernel))
        (chk 9 6 4 3 5 16 0x01021d4de992427b0474faa12b58e2842863a8123a418fa9959bd48b8f547d27096116c740cda9924d5a4cd031ed4291089a660213b1324e89c048187b45a4542870875995d0ad899ea80acc954c8a79bc41e8e80a1c998babc446763a8971069928e9f96683a46262a441d0aa30a38a945839d5721174091b11ead40532b31023e86723d1d35a5d5e5ac8ea3e93a1b112ab071172f1ee25d2f10d88bdd078990d354ad2929894f869f483a5efb2664e9108e8d9fa0ad9fd1cba28e6a30f2f47d0749e22b922241cfa6893f49d074891149d071aa839f52e4053297abcf646ca321a80823cec5f56c9c98a3a1ed1549e2228cad978511ee36121242adb8d141eeee97c9e0eb92323449983927868b8c1d3b49df628c4ee572f46c82c1e2e435178eabd262bc7ec4c45dfa8892711649a8e5d83911274af8c88cd1d118996b3f449e0f554461a9126e1d517838af6a87d8893283117578a3c4dfa2a47b15eb38d8a5a7e99c4d2783c050ebd049a85f6146950379f546991faa127626133135789118a93c1c24d2748c353112f48531a3c4c868918993b4352749cad7af90e24e98a22f07224b1c3438a1af94885f040a75aa8941e0222c8ca1b178e890c1c97a365950583af4245015ea8c28e371d1fa2f53b115c90717c9720ea30812f60e435f2911023d4bd45d0d838c5435f29d105455355ea0220e757aa647c8772760a88932895787aa648708151c835e8bd8a90152555828f77a881414a386c1c45c8951849e2e3b94d0f1b0a362a6a8a8834ac8928e1a8ec45520968fa818b897a5e06d522e898d54360e2463645dfaf91aa7e935047bda4c8195ca4237176a8d124dfb1d1074c51d6a9ea80a6542c3 (by decide +kernel))
       )
      )
      (br 129
       (chk 8 3 3 2 7 13 0x0bd2849929ab117a6aa6cf90d1a19198ba3e93aac52dfa3d51da188cd0e2e262878f86ab366e45e4e4de22b30d57a9724d84fcdcce8f8b993a8c7a8f56497a0ad4a5933112759a630d263198d8536528ea5daa2671d1224d93750d6644a7e2e5374fd870d88bdc938c34066a888990ce475ee93a6ec30ce9f4bc87086cbc4ecdcf72572761d352e434f512f2947443e3a4bd274de1a0fb4156b266213566c7df2cb (by decide +kernel))
       (br 123
        (chk 9 5 3 3 6 16 0x007b6695f0d13389cb41673f9487b9893396bd4899722cc9fc4cb996af40b3949edeab129a474485328e92277619212630d4ac15a4acc61b616490d21a63bd4ad5890d21b137cb2c0b1a4cb4a1ca430e87355989f26a94c742b71d8ba6ac998848932c314fa49ec2e34d2b66e5255950e5a244c927e6af925a93861a4f374f94f4dd924b5375681fad3378eacc0c34893f637ca3a26e5f32c9ba5593318681eac359ac4bd4c6331b1362cd9a13ab91338292b0d21ab514586a5a94bd45c949565297aab5625151b4a52711359859a04f65854d07f051730d49caca284868a935c99a89d1c4de8aa48b949d1396ab44983c8ea9322d72669369f5e83389c908b52f4832e64e484359073321b27b1a7ca696221b214c88ccb57b476189db142cd5ab68b330c61d265af512b485f627731526661d5870d21a3d4cd9992d49d214a5870564c1c17b1312125d7ab90a0c4c9b5e8bd61956c59684a9ec499465c9274b522bd14d2cd7aab083cfd325592d48b0c173452557a2e556ad12a999864b53b4dc4cc9c9fcccc3a2abac926626545669724d842ad63710b3f61a7e1a15a99d3c08f8b2e4af26f135e93f61d16325b52d132579868d84fd9c4fcde4ea7c348785eb0e8b199a89a9924dd7a27cc31ec48a269a53d3730e7e26a55d3ca296b3759c34a689b2b67b2cd351453ead57a5582f68b371133517aa6cfd87198ec44989316692b4d986485294c40bfccd22ad4ae7e50d2b98cb51d898a4cb499a4e7dca4579372115a7d88b5a9373108122df25eb0e0e13689946117075349b99ca494cc44c69b1d048aaca3988c34bc5dead5 (by decide +kernel))
        (br 125
         (br 97
          (chk 8 3 2 2 5 15 0x01dc8696294bf499262d525a0562dcb43ba2e75a384ed24b932d3e13a990939791ebd356029589796d0702b556f62da44aa8997ea0e88a7c15cae7e09bc7c1c4f8f92f5aa13e5383c9ec697080d3c4fd244bc9e6a58e5649d2b12ebd988a7cc652263170b39ac6480c9caaa322622f6333fb6ca458d014bcadaa24294d9c9f658276dac5256b9566220b99f9128726c7aa7ca889896d3a5267e7aa5c2a5fa6a9ea7f13f0bdaaa7cd53d4b66797c3c9590f4ad2e4ac5f2f6b306793a1e95a5c5ea1a95cbdfa24e7765843a5f7788821c4b1be7f633244792637cae0eaf08922a7cc5e963548ba429aa1a9713e3395f153e64e08f4fc9e0ea3 (by decide +kernel))
          (br 81
           (chk 8 4 2 2 5 13 0x0f909b3db1d2f29a4c93519a48be4f7270313784895d031712e3344bbf4ad8b933979472060e3f4aa8b3a3903071172f3d85d245070ba40b564ebd266669ea23ec7275365789d12f8695af91357ea1ab315e9aa4f151fa2757186c1cde41c48c9c4db1c488929993b47d8e670be4a60e2b63e97892af22cf6c914d9983c85f4e9de4e22cc983889c9ca3a4e57b262e930f52bec60af8a8f664912fd18e0f6915eb54f99386aa24f94463eab13a1ac3924c3f5e9f249d1f0759aad72f30b0729f115c89117dea9f (by decide +kernel))
           (chk 9 4 3 3 5 20 0x0096c348b4890d8bb1c2b90e21ec614f2c5731156cfc13543d3d722e531325370f063aaa232b67e3d4b906ad3e2f314861eab05088daa336220872da771533531324cb3561e1167b1aa2f572669964da5e5e0ce8710d5ea4431dea5ea7cc9838bf8d565b1c9793ccc1f23b438f58b84fcda879f287021e873f568226873f7ec5c9996222f3f355eb074590750c4d90f0f3f8a887d10f56a0e475eae413f3343cad1fd62f54b86a9fd07045c9f4ecbcfd2da5c14d97a0e95a752f339384bddc1eb0f7e95a43c44d0d1f170ad4bcc9486970714997a0f2757a4c4783f499444a77f046c999d0e286d54442be5afd5593627ea5a6cab8f84c67e7eab44b516d58b845c3e952c9282b110ebd4595e1475ea4d2e244ad0add1c51ca6ad40516bd324f64dcfe5e4cc57992fd354ad95b505fa99aac64b2e4f1312e8b93187a9619e4e33466cd45ed4b7aca41fe7e578cf276482ab1f96a521ec955354193bd412aad96c4d620326c2b5cc52d4a67e8b8a6a2e8e4fe7695b1c33a5c226ad4049b63d2c9aa528aa563d6a22b65a043d2cf6ad404fe4b8cf2713598931a69352b74d7ac3daa254af44c2262b9f93f2be971f19b0f888bd843b34914ad173f10226d924c93b58b1c43a964ed92af043a555aa4a56099a59bd924fc9e0eb3 (by decide +kernel))
          )
         )
         (chk 7 4 2 2 5 13 0x00ae111b3a6d2761aa44bd33215869f3e4959a27f18613b0d0c9b38991d5054fb0e66a303265753419461527b30d2b93abc44c3795b336a829ccc5c93e48a4d62c71461f2869a2931ea45682a3a99213e443527485867ca8d3f1b (by decide +kernel))
        )
       )
      )
     )
    )
    (br 125
     (br 136
      (br 137
       (chk 7 3 2 3 5 12 0x0c325aa5c5c23d1b559264f44dc35922a5860f75eab43dd7a86d1c578af8f9eec9186d73dcfc325ee8f8c91928f28e2e24a8fd2cf715f544d392a333f46c61c368eb327e4bc4996687569792cc874892f4b49161a5c9e8bd98eb2ab69ecfca588730c939fd1e4a2b429d5b51e4a1524d9a7619ecfd1b54464a8ec6ac24dd165e4fcab4f63ef9 (by decide +kernel))
       (br 92
        (chk 8 4 2 2 5 15 0x08527492a1ab51551990d9d9562753675095c353ab110f2452b8c8cb24cfe275fa4da540ea1d50e95869fa53d3aa904ad1f3b4e886ccc935aa7c3f5854a8cf4bc4be5b3baa89f8cd83d1c678a3cfe0e51e2f2d0adaa53f2147caa8a32fa28b110347a7c04d67a2c9334ca3a384fcfd8e539ec0ce8548849cee1e4fa5e6a51c22e8e51d3c51a8a4ad2d9dd562abd1358d88510faac548194787cd40cd23455e843af42aa1e9f4e8a327d251756ac3 (by decide +kernel))
        (chk 9 3 2 2 6 17 0x028ab4c91711eeb8a4d93170a1c955a126ad28c7b3dd8a21d3f868a590f4d62e4b9ee930939fa32b6859a4d1f4a9a6875e864a569fc3495464d358cec47d92274c51eea39daac8fa5687847d570f15643e772b09aaac4fe6b3b878ab25b3b95c6451e77250ab1ec9338896893389573d4968610e498f6958cab5aa0b33e55649c3c5590e910933d8a33a8ab27aada9b3b87896aa73b95a5f1913327e839f259d1d2a53c357a515214bc4edf229eab1f33b4bd074acf49e92f4ce8a0b2959ac34598b341e7725649351fc8fa3650e769ac3c7c967470e29dcac4a8ea5361e16d59d3e5719055b249a936754a94f0d09b648c94ae772567b345a93f07e9aa5aca4e30f28e51c94cd6db2b08538a44898c896c6c23729b6c3c4fe6a2a36d94a5b174ad2f629473de1a14e852441532d05ed1d2f2f12653cad3e22aa719a7148b16b2062c0d0d2f6cf2f1195850d8b8cd97d1c83856e6b478b8c54f55119653d1e5e9f094b162e97b268a27c69952146c52d53f4729697a8ec992b0c22e1e8d8b8a4e7e4ec8ba8e9dc950d838fd435122449a92a48db62a22e4fe5696d0c1369aa567acd1534ac344d92a518712553e28d56c528e286ad13ec59dc95f22a421a9554bf427a95a1a66cd12a86a3240e4ab567833aa4a3897ad92d3891248b14adad44ad433dd4754c9586d7 (by decide +kernel))
       )
      )
      (br 124
       (chk 9 4 4 3 5 16 0x089d1c90a6a0f72786b2422f0d6ba7c2f59a96845a629544e1a9928e27c8f93845eea95126b59889951ca692a5393281c9e6a4a49ad6464959134a7619232724f138a893c3461a6266c5e5b1b24212b0f4842d67161a52c59e9310ba549a6c493d4fc43d2b4b2bcf622c53a5caf4ccac256631b28a5a9452652a4bd4f278681eccf27eea22caf28d32a3a545155e4ad864be4e46e8ebd28e6786f26d86cd96c1c46c87c556a21eab66b2c4ba4e24f3581860ebf350d2b78fe4c65a94a4f078d8286534f09d2266a3fcc44c48fa36959ab344bd3a29d5ba68c39ec9e1e30c93a366993f58cd3a2cc449d2a49e632d8b89ea8445c96c9c2464e87cf5421132743d8ac38a824ecd64a8e51da73121e49cc943e633d24f1589b545944c91f3f45c6b95f2f276b7acb274d4488d749e63471ae35eca0c324ce72722e8e2bd3218c4fb4d434d49b51a761a29c930e681926ab28c143278a83269b2783851c9ca2b4c7f8bb0c24cc998a6c1324bd3a46e8693a468e4f49d64c4daa1ae939ec9f089a29273db0c1424fc9d8613ac989b5428f453a844b0cba0c689b24c34e8fa13ad74fa8d8a2c498a8ac314da2947454cf2b25e4c41dc9d3561a7d6b250cd6594613f9ec36265aa4a62a4e43d0323f2710f41cfe8b32c8994ba1866a0e819fc51d0f46e2681a9d172f438c91bc6322640d92589fc3351343a9c96a623564e8989192acc379135ea8e2e0a949e4a8aa8d3e40d0f46d2707f49e629090d96b3432686d70818e6519be4e915594346c3167a92cbc1f54392c5c4e84eb550d25ea3c95153ec9c8690350c1cc0d4ec9ca39289fd0d278ab5c16d0d46c93c3d1798a4296b34164e222eb5a8f2530b1593a449d92f5451644c8ba5f275eabd26ad (by decide +kernel))
       (br 139
        (br 106
         (chk 9 4 2 2 6 15 0x07e9cc35c0c7f13e62956a328a4c53f51e4a3de5a52652d3064a8f4392a5a8c89708748993439a864c95358188b1fc3de4a67d358c94323d1b989b44d491458fe2369139b3d5608749d0f929fcfd16d92a6287a4e95c64879933507f24e8756cb5664d4b34c4536629d46c56cb546cd19e2c8fd1f53e4884f9354be1ecf25d6251d0725d5a1cd4e2524a6367350c8f2865f11ea181dce74387b3d5611b3fa54991995764a24f414aab44d64a8c91b98c3ca092581a4e87a369f5984facc4fa5d46f51428c8b394927516569894b1ee93946a5a7e4a28e5a1b4629221fa9123e02bd07f25d1e2630f8dacc494a1315225050e036bd5893894e39428679cca34784e9749944a7e6a0a2d364e3d65e56cadcfe6b191eaa382e0b37aa74cd9a8a73f92251c944066a9594592c542747923d3e48cb5020fe9915698a4498a8c49e4a94a629d64b0c59a5e27e59d1c59916c9928ad948a3c9c6695a5997a2f56169d155d98898dacb5dc65b13 (by decide +kernel))
         (br 103
          (chk 8 3 2 2 5 15 0x03d5014352d0fe931437aa5a86a028b34ca18c30ab3f93f45d0e9a21ad70714ebd49111624586cd9a89abd44eb0e52698b327c588e694bdc103354f9630330d1f250a7ac4c926495869292c4093479fd86995a88f53c4550a47b0d7a1872566c6c13d523f854686f5193258189169c1c27c27d0a4792280b0ccd0f54fb24404716199a1c5ea990a7245ea21572b19a8f52ee0e6b134ec7359289709734eb2999683e88581b24c343c4cb5e52fd (by decide +kernel))
          (chk 9 4 3 3 6 17 0x028e95ac6b356d1519a4ba8c50844c950125d6a8f013f2d68bf5ea3f5256682064acd12b92a1ab50ff1524af525a29e1a80bf69a14e92bf44889706b32cc61a2b6a3cc4b325dea44a7413b275b4a3a1e3fcc64a49602b524aa395b3a922cd9aa648195228ef54e8a95a8246364ea145a93aa307d5aa3d022364b9aef50d77abf44ead5332921a4bd9a4e845b349d5188d87f29b350a484c50934bd454c945569470d13a5361afd11e255262748f3158725448499173505354e54cc5ea2661b1b129283317aab47aa1a435019a853cd512fd3690d21a66ab735057a4ead2987922c6695aaf478ad24ecd8d94118c9f51c9492847922429fc93948859aa3efd59844a8c628f536827d52f50aa91152c37ea1486a543a8b335e4a11341a1898a7d418d94157ab62a2542829523cfef503cd441fea71b7aa4c7a8f594a5e276625449d9d99aa314e50d4681a7ec30871fd6661926af83b2423e6a09742a048ab5c97c3dea0b30f1253e93a911ea757e91b22a9941d6a10d4aacd150a91f5fa8507ea4eb30757ea4f157aa26ad64ac4504b18a9351160a68561857479275194d56c9ad0c45ad6a1a1e5324ea349a5ca58af43c57d7d263363e93acc09328d3f355c8a192e932cca39389351ca70a5d34875c8a926603354a425d1f2b61c55fa4d409fa4cd50d10ac5405860914fbdc254b69393acc146b9504b19388095c5ca4ca761c5459a5a1d48b29e2b318d92d0654c88b28cbf311328790d2b735135adcfe0228a62a269356a5e5e43519091439274514615998d1d2b49ae443b34ac93e4c52da38af95b0e0ebd (by decide +kernel))
         )
        )
        (chk 8 4 3 3 5 16 0x024a1269ac9586b511f81a2a40e0e137072332f6b992f506ba5552206f551d0f58847e06f564bf422e0e978b3a443f6630f61af41c5265598e8187b8f7558f749cacc94d94747c5acab24d5b190b355c6dea0f7a9af42cd56c740e2616a6d26241e561f455b14126718ccc61e48af483898b3c4ba4c19d3a7f87992b36187a92798c6c7a84892f4d9380c69d2154ec398c3c33d3f535ea98c6480825e4ec33344f67e34cc5358c85684da2f0f3129f470e669927278d85ab3426b191f55d98b0c8b8788b2626d89af44b889cfc2668727a99a4c9f93a8a32677071a6cf928939870725ccf9492746d1f9ac0c46d4e4b88d92e936685eb4d2520227e630f28f1b61cae5ed5 (by decide +kernel))
       )
      )
     )
     (br 137
      (br 139
       (chk 8 4 2 2 5 13 0x0932cc4753111149956a33b1312b51d158a9c74a33caac649f215a2acc3156b386d1443461956c564cb62224448acc5698aab29615ba3aad4b8eb0e4a3148e8dea314345b0c2251e496622253162aadaaf741c568a1b1caf1268b49d663e507116891034b53345a4e635185a9054950b3f10d2c9112d6677b18a13aa392d2c838ff2b6185691e5b589253f417489a191f3f0af122a349c9c50d1162ccd56d708b8390e204af0a741e564595e6f28e876a88b2aeb325cf906f15a6345c1d62092d1e0f2b12545d2d86d3 (by decide +kernel))
       (br 85
        (chk 8 3 3 2 6 14 0x0bb9775389143be453c3d2708e95a2743d277ca76c74fc09d86cc42b698c6d0ab32f4a3cfcc93563a4accb13149c9126dab3d2370d28b1d15b257c86191e474cd324ad244f73f21a4f63a9295af92328692a3e64a1fd5a324ad62ace22f70fd42a4a868458de1750afd6193f264868ad9f8c57b95393c94b7a3e28d26fd7c886a244ca4ab308962b0c5052a92a4e24ac747d8af9888b33e4952749291e22622c5044c6c93a99254ae8efd0b3a38c79fc9e0ad7 (by decide +kernel))
        (chk 9 4 3 2 6 21 0x0d148425ca3245faf9043566bd49622514cb22265a370d475257c8f949c3e4faa36abdc8282be4b276481ddfa8b51b5c43d4262a2a5e84acdea124e06598fd494a2a4a549fb0713164849c9b98887a8652d52f46aa62c59e8b526e98c6e1a28c274eab5286d52bec592bdc4c52595828a8b51b54516624ac8b92c1e8e4544e9ef2594b4c28e3ec95fa07145bf4a38fd3aa849d1fa2764aa324b2962b5df21332bc0c16af940e6210ab33e40fe90a2d532cebf318d8994c451e630d09b5abe469eb73f92850cfd316abdc2648f28e4a1ed2b2cc265531b50d6a0f93a933652662cb3f4acba857eb5e3a4dd270a16892b4f5f30709994f2b2b33f83b4c4967e20e92cfd374588f1270710a1665d4ebf6561fe36d78284c84c9ee9686833519a2a7abd4a5222642163292acc69a7e4dc363a314994a592f72ee6585718b77266cb958cb64894b14cd1eebda3c1c549051330d5a85dd474a516a32041170794aa58ad788b0c3e4fe4b9ae3e52720a7cc0c51e7e4588b40606d32960de7f24e0a2d68b1671b88b5d8687047d92b36b99607faacdc4eb5da620a6a9fd192a287a0f030bd7c8d507128cc7a3be4c9a18bd13f7cb55114dbdc28d8a40d1958b5d273b2f63e4509633b2a26acad26518f949d3331c618d583a62325f3036593f05ecce921ee7f4714ea3cacad17a082a6d4f2b13153c758656c0da60fd63a2c7b10eb11112651618a93475a2266b5a2c4c9471b8684bc44d116a9490d8ed1c9395b0daf2f (by decide +kernel))
       )
      )
      (br 131
       (br 139
        (chk 8 4 3 2 5 12 0x015ed70a37e97221d410fecf27c7ea0a41427b253ea31252b4feb16bc6c7a8498d7519d92509fa29fa58d3b92b34459439dbd59e50cc907ca2e9a22e7e2a6829dc94a09f219f1b94a66fd6bc0c14727ab73345882a2a80d65318d8275524f95805f49d6e668b266046fd3168e28eada2e7e163294c6871b0c58aa1a7e8fd2a463eb240a2e372b6bb0c679475e882ac445af656404264935e84c9bdab2b5790125a868bd499912cf7b55e8e2f4c5436b32b0e643a1b1b61849cad1b08dc150a56ac5ae09321d168d92b46d86bd35662d3 (by decide +kernel))
        (br 136
         (chk 8 5 2 2 6 13 0x051c9f2d487b3c136c7669ae93864b5cb91ae7b864c96669f9d8939793b438a92d4958b5494fe27c958cb344aa4a9594f2709627d0d4954545ae59f0310e33d7209b4393e40e32d566867c34193718698f3309f9d99f2b0c9978b967c0e4ecb12f579550b995b3e4e6bb4c438e248543518a8cad430d7999334a52f818d795b142b72b25696af60a8aae6b24cc7b13ebb9032d6d367cac9585493f2581899a569d2d61acb938cb09f4588b419974713f27eab0350e8ac3 (by decide +kernel))
         (br 124
          (chk 8 4 2 2 5 18 0x01255893ed71a25a893a1ad792b3c67a5e60c93a524b24d2f95866a1e92b3d2f45813f273164ad7336764bc1ae933264b3b4dc0c51a8e2772726d261ab310a4bf56651c941aa4ed8e4a495469b16acd67c6c24ac9868a16a86d5a8a89533b578a8a432f27d9acb095d155e1cd214ad3149cd79788dac6914ac5ae4b2767b4c929254a66e93824eb5a6a8b0d5052d069a9cc590a1a34d4543e0a486820935ada72143ea614149b5d535164a0d5acc3c49dab2567cf43153d69a7e4f64e524af22d3f2d6d392d6c27b45b5a1e18a5ad164b290a12f46ab143168b2569d1e5612b968d53166e4acd14852da0d6434ca3a6869daeae33d032d7299587e953634aea664cc495cfc96a8224aadb3c4c50567a7ec64c5414b59256e5727039cb521316b292d1e3628e4353167c6e86c3 (by decide +kernel))
          (chk 9 4 2 3 5 18 0x012654e6618f279095195b2c568bd484ad99857c84cf30c61c9656d30326a263a6cc515a61b4c6993e18e6b9dc9e4a31469936f53344393f2790c0c34cb30c78197a59ced262064ad26cb0f59993195b4e5e10f50887a84c590a2cbd2cd8632466ad4b1354d324a589aac311f1a725284a91eb554884c6ae496a71b099379633b6b8934ee1e3d49dc953364c0c4ce360e31961843ed68b4ee06bd1ae35d4214345ccca1d1cd77ac8423f4349dea5362a3d65a187155eb446a85aaa4d313646d952628b50b545ac95860a992ad5ae5449b66cad9f290f645ab24958a4da4e56c345fa8b26d9e2550d31c9f28a1866f325eaa910a4e9465c9860c9428ee5e5458e4bcd14fc9c49bf596112484bd8092224e9186b0c94a8212586daeab2f69869bd4cda387e84993ecf93ae4af13ecd093bdd474f83f9ad3d514a926d9eb32daa2a4e1232767b4c549fa13f3329c932be4e2b32714554a1e8b67824cb294a2c49c3c12e9f9ea83276b8d111690af42eaa44288f99c35a6c39584db3cc906bad59e17c4f61ecf61cae8624ecb35c4f9165655250dee4acf56993f3ddae5064e4dd272de6f101a992795a7ed335ed61469f14e44aa48b0735993e40516f72020eb5995b4ebec304fa141a516915e85ca2cb327d3a26d424dd2b2566f5487ea7c7ea86b32a630d33ac93ea36687ea1a96d252b27ac1d0dae4f4565839ecad4354e4ecf1464f9ea699591a3433f49f6bd1e3627cc935c10e5449522d270d09393b1ca928299a7d624ac86c953364b2c4ae4a58ace7705 (by decide +kernel))
         )
        )
       )
       (br 135
        (chk 9 7 2 3 5 18 0x07e849bf60a888c7c467616b1167a2ed723e45d53ad87f9591f56c5ccae6614f99ced36232cd26d2627c8ca6e4992924b5b55d1c334f55593f1719a4db3d660fd39c140fd42aa4d1678c1a769d45c7499c442266682899a2c47491429cd9f170c78fe0a9d8929a21edfb0526492c744456b3b679251256789ac95fa4cc144a95a8cc450e23a3fa6a58b3c878bacdaf1b0abad48f92845d527f1f259a4cb97e85aa6447953296a9b3dfa52e5f1d08f50d2b7ec5e6616d4f4dc8b4bd534148293f4347e96b358eb3c1332fa2c871fd0a26280a2d3247c5c19f353250a4c83fc963a948a1a2c7f8bace362e45ca3224f2b92ad454956c58889b50c8cc44a1b544a566c5925167294ce9e22c88a3ab39b9118c91798953444f92624d5312661a51c49d364b17a188ea229f4dc6deec306ba4e2e6798623a94992fd2ae2af3553841a4b274cc7c7c8d1a99518b8f54cd0c49a3e0ba4cbd686d544450df2141345eb518bb1c8f5596b4ccc304a6d6fd3387a9178ea62fda183d6d66709721deb436a91988b3d160b97ea4b6b066a6519889aacf958c931c8c9194ad0167b542b52633e33119d850d494c5ea80a1a3f4d50ed43a5a2d3b09729d872b286959f2c7979053e5111114acce22267a9a76d74dc0c9888698f4d4c6767ca324d831cf94352b4cced564c45ae4299bd499a771d67828482c355268ccc90d0c34850a1b478d87ab3d113e531a19118ca2c92a329898d8625d313e49b9199394e4cd774452f053d651d86a327ad352e14f2f989f2c309f53a4eab1772163a203276a90d21a8cc748696b3127a988a6cbd494f531b391195c9d8626b2723e2d66a45c7449e4b115c84bd0c52eeea1c742d52e4f88ecd54f2f7ab3e06cb (by decide +kernel))
        (br 139
         (chk 9 6 3 3 5 21 0x019e55a3e4e5684293ecf6695f2519e35662629811fc9887f569cd33868d57a91d202713147cabcb912964bd54620a09d7cc9455a561a5253180c9c49d35558714987cb153ecd20292abc64935122c9558c54fbd5671b0316b6a38094356e221230551cf54c4244c9a1c3498a67018db0c1514ea4cc78e88ea8cc70b167a524f87bacc50d35a5a76cf0cfa5b0e3a64c943981165d94a44996494b0e61cd57438e93e09fa74a38ed2e9e63bf40e69db3c2459ea14588eb3d461bc47cd49ad0d5649d3b4a4c759b54157312cd9212ed57bab49a89a92ac998c6dea2ccab4c43353f25daaf714624e9abd4cd9292549cb9cd5aa26b257eb3c2a34b978a1116b52f66a989577bb0c98931a79254c54d11d98dcd9f1b80811f4b4ec62d26fd8eb3c52d9e7ea22c309aa7f01a7a86167834cd8ed58c8cf0a313f6796c96b309fb55ee1aa73679720e6cfa18f9354cf21d1e0474eb3cf951aae3f031578c83563a912e48db0e022e63e33c28c9fad71d80b55112e4c37bb4c33e664754d23e8cca537051b26929bcd6965448f3e419e9bcfcf9478f933d474b0b351826a8b8ea3ca367cee4a26b252673b88864a4c499254a533b58930f594a669adad9e8b17556cee862cc9f28c3fb0c4ee3a4fd3b2a34f50e4a4a4cd98b3c7a95a94ac636d7 (by decide +kernel))
         (br 129
          (br 136
           (chk 8 3 3 3 6 14 0x02d4f9095a8ab914f1d9786aa74b52564ecf093a6e9fbdd8632d1d24c49ae49b09193a1c479ee65b0d2e4ecc359853e4e4bd3f11eb9aaa769f132c929ea1849916b928c999d829d0a4cb355624eb965c7461a7613e2557261d464e97cad9f0d2765993f6a94f1275cd545e96a3e8a5d3e7e939279dc746a85c94f5193cad9e13f4f2971d13f28ccb8ebdc2d6cf55997272a21aacf9fcac95cdd87190b524ac909f13ead92be6760bec969f3f05ccd49f2c56a28c8b868b58ccec53d3f86c6c4c88dad4a8d3d1649cad9e2e45c8b3929539ba4eb513786a5692b1586d7 (by decide +kernel))
           (br 124
            (chk 7 4 2 1 5 14 0x02d4514b59bb0d1d24a30ccf32d258eb44978659fa555464c95a264c5346beab028e6a9f65cbd9a678ab4acc593815aab6696acb8ec7c0892866295bf53a2749990895b3e3e0a194693929438eced5ad7 (by decide +kernel))
            (br 151
             (chk 7 4 2 3 6 13 0x09332464c74d5095c360a2a2939a6c31a6938e90db4a5c658cd099c1cd425dea5eb4d873110d9597314f2b829ab3f0a1a4e2648b29e6acb1733b8e8cb131545973524d3b4864a32cc908593a4a5384e9699ea6735325971d868a7c9c50c845a8d12e85a9776ab2cbd9a99249c760232cd38f977152c32869334c9ea03353541dca7618975cb2e56cf (by decide +kernel))
             (chk 9 4 3 3 6 17 0x0098a64a35a8b128e323d4d78fc94cb1ae1ccc9132d732e3e8cbf4132d78da3e658cb9284dc049ac34abc9498bd5564042cdaf2550e7619249a6af52d450a1acd0d349e76558d74cca7a873b14f7ba4f2b2ae6a3dc50b5c21676bea6b2749a3c49cf7344a99d85d47e96a3047b5ca79f8a78f81ceaf1f23e47b1727085aba86a755bf44e96a5399a3f4bd24eb5808916889f28653dfa9aa2c2ea6aa36bc6c5a8969a96309a99e3e9d4889ac9d437ab2d9e136f70712e5ae156672d652d9e8f92cfc2d43256b9fbf5af2b3367e88f334b53f657270a69327f1135333c27c8f2baa6678894dcfdae29eafacc9b7b859d3c67cae4f1b0bfa52cf25d31998a6a5c5aaa65cd2b9ab3e4ecb61c747a861cdd278c87aa4ecf8f93319f3b09b999679dcf41433567c949a9972b19611b4ad8646d6acf808b3053c8f515566acf92c9c6199ea187bcec11691509665ab3c2b29167aac9b80cfc13a67ab92e334c32d6cb93c645592b28cab2972513ecb67c7e3ad51256486bc6e7e4b8b314fa6ccc26e3a8dcfc4956621b4d65c9c5363665cdc46dae13d93d35972b618475430938ea14a3868479467f153a7c95436b835f0aa334e3f1b1338e9353249aa7aa7a7e4e26ab98fb2c8e87ba2cd31a29327e94b0e3623a4fd65352c45ae7ac3659ab2b67841b3c868a7a8a9ec745393592c359e33d67270b37b93567c6c3d59f4303451e65c9cd567cac4cc7a927489bcb1a56d111b429faa767c7c49ca723cd167cfd5635d1d25c34e4e9b9127b84f50e69ace366ad345895623e1a09f58b5e366acfe7705 (by decide +kernel))
            )
           )
          )
          (chk 9 4 3 2 6 20 0x0c313386b3c16b2b4ccc91524db0e1b4d2561a73308f599a72b8681eca332e1b3361c942693626ca79ec2666eb34c44d8acaa49b4e8b35ab3c93b261a14d92c34b5326560c367c34b35e89932465a6e5464acf193319ac6c33c8e9014749f4cb0e660ab8684fb5cab4cace562567619a628addac8f44aac49cd112768d4c9b4f89953c3891e6b94f35d1611634b5c4ea45334755acc5488b268d7688435164d3449f4489b1eb3521a689ea16b9ac96b68559b0c5266e5365a9389ea14ab039acd5393a867f0d161aa49ba7aa1a662675f8ea6e1a4dc51d1d431aea7d2521928d726f2733429a589cd436ba4f259a93313d2a535b59a24d89b47ace56cf8d94d05ca5512ab0c999814da99632786ae65612b93ae63609b99a4f0d24e4dcae3acf10190854ed6a922e1a929a28da86c365c148090151cc550dea2f54d93a56050a7da6558abd6d4d61c0434d8f310d363c9412569c053f2705153e4d8a167b4cab80cae3a20a9f8f84059e98c8418a4d8f2ab80cad358db5412199a56cf658cf2cd1f928ab2bec326a35e56cf8dca4051c3677256984353e67c9427cd14364ad32422accf86b2e5651c2ce5661b444f946658950ad4ed2325264a75592b27ca34d88b50c9127c9b0ea345314893e9932d870d8d833453a4b0d65892c3636ab8fbe4435a6242a929a67c35964849d8cf26d961452d69b5333c122cb50ed74709d1f69ac9137b5a7ca1cfd870d0a349586d7998ab12a658d751b3c2e5464da7c4de3a2d6b56b98ba384ddad3ec304f535b5b5d9e2a4995584dad53e048a16d73761ace361275e9964d427d9e94ad4cd31413e4da152e136adc74f6bd61ccc59859b0c27d6acf86a6b1b8c91d26cd71669dc6c2b6427c8b38daae3f11 (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
  )


theorem solution_aux : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1.H3 :=
  closed_to_case closed_root

end OMA.W315R1H1R1H1R1H1R1H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1.H3 :=
  OMA.W315R1H1R1H1R1H1R1H3.solution_aux
