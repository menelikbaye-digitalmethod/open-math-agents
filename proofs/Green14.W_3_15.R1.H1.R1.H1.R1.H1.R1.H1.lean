import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H1.R1.H1`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R1H1R1H1R1H1R1H1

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



private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 120) (Nat.shiftLeft 1 217)))

private def rootB : Nat := Nat.shiftLeft (low 11) 109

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
    OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c h108 h120 h217 hgap h91
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h1 | hrest
    · rw [bit_shl_one h1]; exact h91
    · rcases bit_or.mp hrest with h2 | hrest
      · rw [bit_shl_one h2]; exact h108
      · rcases bit_or.mp hrest with h3 | h4
        · rw [bit_shl_one h3]; exact h120
        · rw [bit_shl_one h4]; exact h217
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    have h := bit_shl_low hbit
    exact hgap x (by omega) (by omega)

private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 121
   (br 98
    (br 124
     (chk 9 4 3 3 5 17 0x020a1373f8a8f79e848d47bf946fd143879659196563e8e9fcf66253caf19a468e22354f5062a5d443abe7a4ec3e521559cc14f78d94903c9ad4a499465785929dfb454142bd3f46e931515628ca724cf64f132524d94645d29b68566832719a4eca60a5044c68244d4f234dc30e1ea2a7f290d79899a45ccd279ec1c14a7766a269385099d461dca3579134e84490a3fa8c9f23c9b113aca8ea74ce625562228ca79490f49c44d3628daea7066ca531818bb89b441eeb0d654198a23339e8a727489ad424ea7accf53327e93aeb418293327b1314955c9e2b1f13a4dd1bb69074cc1e6c70320aaf0d2a36b853c2edb5ef3916da78932755f4b1122bcb54996d5096d56857aac8b4e8af2ec8b4dcfc9fc6e2627a99a9a9d2c2a494b4cd3751dfa41e9a112fd26ea19ef4d34e064e46c8bbdc4fa3e4da8c2bb7f9f9298d94b93c4e6209f618cb57974b5a291f262f744c8b8a38f8bba249b89bf4226554489bc5cf2ad2261bd120c67f1ac9b224f240a754b25 (by decide +kernel))
     (br 94
      (chk 8 3 3 2 5 14 0x131137154b49698e93c1448e0af7045c465a15e8b26e2a4c41c53751cb62f0722a48c4fcc52d4f511107155185ca3459d050b828a0c144d9668bcb5ef1f1155ca4e29dfe5787eb448b0d28aa9d4647d0f0b93cc1c3c83c9474d53bfd112be7a23ea750cb341d2d7b824e7fa8e9a7bcb62f191929b93a598bb3dd3609182aee3493da0c8d1b13fa0cc4638a5574639fcb5165049b2954e176459264188351a4459a169b25aa5689411114c51aa0cb62f13 (by decide +kernel))
      (chk 9 4 3 3 5 16 0x098c3ca69071371387840c444fa22537b8818dc940d38124a96bde261a50b2534183a2c82893d6489529360dea2a2e0ec318685823727a09469126c4db0d920c389c3c539471f8291b27d0b43d1f52d2423f0123f0727f139688da469fcf40da8d9e9670f41c41d1b0b9489f42c2ce164f89f41cea911079fa46a124a494a31069f6689b48a248f9125365a9489b46c8f9b52212d4fcfe0e8d8291320283a272d0b0c7d0749d1396c1483a3602aa0451668ba9f82866c3ca31a6532552b449194a4fc46ab48929e5691253c56c2d4a294ad46a2c968912960ad189905113688a5598914992d4548d2bc9691b1345cfe0e574d13dcae9a221f4b99ca5118c848a7d29227112964ac70f717502599073688fa6259a0f2d4544c69325228d14c65211fb0b0a6d08a81889190a1275ee519ac41d1340aecad9ae405669bc6c80a3225b3f89a2a83a2d8614a98ca4a68cd94bf42633f2bca3838af14b3f898bb2be3f2d29651c56160be89ca51101ff37a59ef4d56e3250488a9468cfc5587f5d98e68c8c8b4c62622643aec9308a1fc7168a8c9b92989a828b838f73463f2d10745a971546883cb5150de3f86b469373fd0608b9bc1d0121f25668b37b8fd20e41cb531456b2a5066a360e5c4f78ca3f114fc5c48c68c7e528881fe7794899a95372cd4719133166c329d4b310d142c9f51c7dfa43ca7151669760db0750c837b94f6510749d9a519eec310720d9a7ba7c4fcee1dc83aee3458641a3ea56691f51ca441dae47d46c90a88e2cd15166e6503119291941c1b69a6690746b0c41e66928a5b0c5364acd4091b119e8a72d53d091b1a4e9d89fb5d2761c960b03 (by decide +kernel))
     )
    )
    (br 107
     (br 90
      (chk 7 3 2 2 5 12 0x02b4a695b254744969a56a3a22461c05191072bab45693f4ed3d50e031d458a108b56b353f212022c469504588d36d15a4d93ea0b3422e0e4da964a136a12260a4fc56937254651f8ec0c236a5b0ccd504ad928a799b014663b1725222c4dc0c9f8539366981ca64a2529ea34a0a7e41d169ea7e0a46c20e7f032067f1514191a40912a31194053752853c6d334dd9e44a2c45c4e3ad1 (by decide +kernel))
      (br 138
       (chk 7 4 2 3 4 12 0x08294127c899facc50a4af927e47d1317112186a4c6c8b28d6628c9f1471d23e83ac62e225250b9a69b51d909f2a5116405318b9f28d11d30a8e9369f13e4da3a8b90845b25664748d2c62e44c89a2c4948b57b2df2ad (by decide +kernel))
       (br 130
        (chk 8 4 2 2 5 14 0x089a8e26e9e5063f1b1439283fb0e364043fc4d0745cfc27ec389a3e11f51a440f244cfd234cc744593f8da7d9a48c26e7f1b2cf2723651c4c2473d507031f41c83a2d1a2372d25b2949cb390196a34288ba30a354965a9f1066991fae91b44d37459471d52b445051258883b453241c9bc6d27085688d3929364594e9f2c49fa771d528b92ba24f5561c04619164ec6d4fc953b21052c9468c8e0e9b89fa2c45abe262ac44a82af8f9254f45b23e274a592aae4ef90fe4f9f2918c326d4a272a1a474b46c68cec9b9f85994a4fceccb9394113a5ccf4a0a24469664fa831b11aaba7aa1a829fa6e3f03 (by decide +kernel))
        (chk 9 4 2 2 6 18 0x040da2a3059e668fc0d47310a1116d126e0688c9434e2e8888bd2c9b4ee07191338b93b81c0446c699375b52dfe8191726645cfd374ed4380c84092d13f91f51892cfe3657c4c11a859e8b345c81c65623fe4207caa2d14f67e8b2be260f2266425714a9f2c427e828e836861599fc3fa7c8da9c2da4c8f26d630309f3453f45d1616d8bd2d3350d371371f2973f81a4e57be43e6062bb0345cf958841da6b6954b929643110ab4588b24d5e8dc4e4aad1166893156a5a0cb81c7d1327ea09a32111b01113b2c44506067ca2e406cb1d4293350480a0e9f2cc0da752048fa663b0315a9493283b448fa3a838ad89be6aa22e45be44dd1689ab422e0e8da26d106b011655e5a2206d18f8a34cd039891705da6b46031d5284ec748da3aa5122324814e93e5684fd239e89323d5a61589232b4714c847e369dacc4fe3a4fa2c8e93e8f1a2835291b4fc8ec7d370344c485621a456ac4a526c8ba698745e530711628c8b27ca5908af49e2e13e9b29b3b2bb3f81c464acd03349b9fcc49fc960647496a3acf2cc9fa5aa509fc76aa4fd4952a533126e1a69bd2d3d9f8a5a4c96368892919eba852a4b29476969ec0cd18c88d27c4cc45292065792540d471d13342a4a4d9462b622f98f85c939526022ac5b69a93a6694d2e32a51677c93e8e8ada087cd3d3f4391d274f910ea5518ccc754166c962e28e9e8c92cd069b9568b296a3089116b33467f1b1f252abe26fd (by decide +kernel))
       )
      )
     )
     (br 131
      (br 138
       (chk 8 3 2 3 5 13 0x010e8d2b4514b56589f22d055c827a35132bcb90d699a8698a2c57a7d5b21023e0a8d5c88b2833f24a1170b61692b1035dad4a5c88b57c855ac714b0b152d4127e92ff4c55a1a6ad5cc5c31d224d8b8a24a11726d12563925a4a2f2d2b54ab302fa648b29208b85976269126622c98a6616a50d60633f89a6c3fe9298c5d5a26d4e4c52710b3c947330459b68299a7b3f165566664f683212629093185c5d72bd (by decide +kernel))
       (chk 9 4 3 2 5 18 0x08bc642934529f552a94544c22c6f2a9ac22cafa2bdd3644cf74893345c20cf29f3e54aad042e268b25c89a0c3b906a352b4452845d22f9a299628ab38086154391a2f310862dea52654745c842268b52946214754c89da956729051af4ca0feb311f858d6a31468325c1ac4d1a50b3792144cfe4f91e8b52cb5a213152be499aab49131bf83d99c84216911854ad108f47cb3a4a63172daaca164c90b9484a65a90d256288d155a122f94044fa06116857cab461ace7a4cc2c4d19091788d1572cd11340ca93e5966892144cc92644d972570288b345d258e52428c9d3b8185dc4e2e0a53fa1f1349e42b10cb5894a242cb579369f2064d8afa7a52a634b1769e9373f89a4ef9568810834588b20cd6d1072ad12d45e9290851d4d0ed1785485175cac426d66c90819b45893f21569210768b5c84fab4b98bc4422eb1a48a5264a345da32966c9416a61a672180889928276830119a2254b2520292b0d6622430c8fa868d90c04bd5381866d90a9430cacaab0b5294623d554c89bd6c9988b9fa929f92841a644c9470b0bb20e7e45a7e42cd089db4b6d0e520a6cfd4124f4535d9c9388b66d0e420a58799b2947a3e8d0c344d3211a9f10623c831e93f48a659a2266b3e53b10645b0c1fe860de7f599274ed1e8fc2c2446a9290645a769f52cb45849966a2627d4a2349f2964249c8f47e82bd68890a4a42c831fc42cfeb396a953d14d68899cb4a748a7a8d2b259a7e7ca75421612f67f4132c56d33b699a1953a15f0b0af4699a4ea2e8633432a75663fc3fe9b3329d43212921668b26d4550e43230a74ce421334daf49da0c7c22d7b3d029c853a21d5b1169f66c957305 (by decide +kernel))
      )
      (br 101
       (chk 9 3 3 2 6 15 0x027d2582a268e91f44df2a118689aa44960ab90496073d46542b127a58a02344f9899458f91331e2a1dc50b1c8b1a293ae450853a46ff1371d818a126d3e1238193d4fb45731f22691a4e0aaa956d434cc4fc7d2790c060a8d09189903889922351f949035895522675226d10a97bc0c89a63218e93152491b4498a3b0315ea6a6258c84292b1163271ef1d48ace4a22629c9b8ea144cd032be3a4c52150d1f89c95f2264b92bc7fa3447d5e9f2de87a2c8092792850abc8b89b1c48acc12257c3e26f98aab46893791896a3468c7529988a791ef720a2c69249c3d664c4911438788548b4422d0aad7c857aaa65216422533128a87c8c9704fc3d334294182be44f9f298c842b65221448b44ad7c8a3cf49ea3b55516630315a27a855151d415a2b38f8911ee49da24c493c8e0659a431d24eaea3a6388b22643058091f10a4cc1459c4c3290f489024c8811231aa65a35d04fc9d0f59a6291830ddd29283234c63f0310320643d5ab358d2427d624091298c864acd15b44d312ce4a0c392acc8b669272cd1f1274ed6667c960a47c29d334de328fbf48fb3414f274dd6619b0f9899e9188eab456a9e3f25066972b333d2392c16069d232465fe21e43e2b131ee99c05194589e91a45c152529a4859e9192e43d1345c75a21fe9199b1f46429e4e9b99e91c96061174323ca13dc689334dd398ea2b1f090a8af78992357c95f2b5 (by decide +kernel))
       (br 128
        (br 89
         (chk 8 3 2 2 6 16 0x0264c90449760a11740a1424e5193ed1224bb0548b348daeeaca2a123254848ca6e66c5ca711e20d222aecd485133f91f1fd4627ecf45b463a0a6cb60a4ed3f277274de3ad111349e3a225397ec5c8e90548a2e1624e358d1226be7f23d8646d0302faef2768a8c17eb64dbdd3ea50a322e3a44da2344a08ef1d9e8918c88b4d90b1a29e9368528296a3a4f49759e4e45a442463e93a660a23e9b45e2a2450311d27d1f68a8c44d2796a3a539fc8ea168b23a8ac5c96bdd4abd0bd45e3a2f6aa127909858b9179fc752d52840a831d24ec392842a4e928714c9173f30e0a9d10a9290e4da2a1164864a55455321ee915e88f1fc8b10a1dd224586b7b8f31d10a3ca7d4aad (by decide +kernel))
         (chk 9 4 3 3 5 19 0x027d9b1d085aaaf499a7f0524281a9466a0a5288aa2e8b5e8592a445a2ebd08b82a966e8f0a92ac42d7a2f53a3f54a8b9f91d30e420fd8e94b452f62f13015641d3d7b3f48666515158b8275524fc74a592c7c27eff13f55c9e3a858529274bc744baf62e24e81cec67c2ca509d9171d2931b8290b4391b66a3e6e2d4a08a312eab66a5b050eea09227ea5abd0918284897305468972259a112cd5ac748290596a4a3352d8e8892b6919378e9dd46a58f945043a25764b9468d9170512e23e9151b344f682850834baf44fd2e47c9721d12b525a8293f0779f9468da663aa589b4441515468a6a4b2152a848aa2e2f468b363a8583994b211fe85a1c344a58ea06cd27a13b46e3ad166a3e6e27c64aa4a094ad113f2122a7baf63e063bdd3f8ea839324c4999324cd73b1262f52e24d5e63c2c8e93250aac55c6c639524697a3b91752aec14a42e873f46cee27685cfd1b35897454a51179fc2d1e8b89ab41dc6f042c75fe37cfe6612e6b3dd5a3fd1f3dc504a58fdec17a46c148fad57614309e3aff282829138ec7d2e47c6923e3489def3f2ae48cce12591c7d76519dda22267bc7467c6d234543592d7bab447a7e9184967eb91059fc759e475fed127e7ba8646c9fbfe6f214583c8d182d3c4847fb44ce578bb35c7c0e3236897a52bdd3e1faa0a4a55c56bde3b1f81a6c92a2e2650a113454699e4744cc955a11b1d5a85154d49e427bc74fd5285493e45c862a14ad11678ea4693a3646d1650e428d29a9d828a1c553d09b33d378e8ff2e62aa308faee468a94f8d92193c142fa2a45c4c9388dc76262431d82a9452bdd7aa7 (by decide +kernel))
        )
        (br 104
         (br 140
          (chk 6 3 2 1 4 8 0x013b44d4b0b0ad94c945981a5724da15461676589bf4468bd51a7a5a82ce973747c8fc0d4a22f4f296ff14e5dc3e271d (by decide +kernel))
          (br 146
           (chk 8 4 3 3 6 16 0x04890e4dacc8b9ac61a6246c8b1fe268f91326d42f909b21e2643d27619730501b57f3fcb54d61893a3f2d4f903137cc91f4eeba0c759a3f3f2c743a8c1443d1747d67138ea94a0a3a428850b350d3d56cbac7e8294a631d1415593e0b322d049f40c15221cd290ab1d1368f8fd46d0f45d1e11e4dd04554ef1d989b48290a22687d050689047caa4295c9f4d90324507234c893c150345d0f21e8f8f723c83a69a4276531672347e0a9f2a247d278189b8791f43e2f1d52b3444e3a226598909b4b3878cd81d0428255668b327b0f89c753222e8fa4e87a271d5291752c2ad1b47d23274742955f9f9ee8d93645c4df2ad2520baa5829f22048920a8788ba0d399ba3e53a9482a7a51a6e3a15af947626b5 (by decide +kernel))
           (chk 9 5 2 3 6 18 0x04dbe53f0d28b25375252b51374fd297ca434514b4e5fe2f44dab61e22d3f52e6e45c2ac8b63bfc216ab2cc559ac59a2d8e4852f3f1564d8b329d16a8c3c9089899d8587c6d4a2f4ad27294af2a527ef9a291b43c50a173f2cb3709b87de42867f3d5ac743aa6e93a8a283459881febbabb0a9fd163afd27e2a28d87887cecaca173713f4ccf63a14a4bbfc236a245c3e5212956d3d59c3e365453f2ce52e7eab1619f94694c2d1b93c14c891a5e832af5ee0c78eab30b5285294246cfcacc9e0b2d0b5949f220689ca68a236acb343367f0b30aa3a353b1f24dc5a923496689fa4545286cd46ca42451a53d134dc999ef5b2262642399c974d8b5245573f13f3defeb3668478974d88159b34ae8b31dc9a915e851a24972f44ba3573412365591a13f237f846cfe26215733d828aad445d557879fe85d6c196aab92764dcdc2647f3b85d264be4fd6611e59b3491388912954e9b9415c8790e24c99c4b9ad37052060d626d1a99828cf26f3f5acf45559a13733b349b2360a4e5332e53734d4a2949b5aa8c9ea725461e26c4d8d655a5ca2aee7f138e84fd642f49baaa72f926e8982c7395d9970a13f9b972cdaac741a67729cb9999559fa769bc1427ca28915089b145729da360b3d7e9450bd2463a63c44af67715625d373f05e923851aa7c48acd9b050a3525562349f2f230c75375260a12766a6228e3a4985a947b89b13f4c922cd2360a0a324c2d1b52c4e5b1f (by decide +kernel))
          )
         )
         (chk 8 4 2 4 5 14 0x03340f75de4698a2d1a277054dd31a0a16bd1054c5155e8a7a828d9378e9595955d9e94198af51649d3147452c548ea2aa961cfc43ca33dd4e21e8b116a78a852c75861174166c841ad7a4695a28c23d4a7ed2c294a0a3e7f0b6182ab41859271d1198ea4647452d7662fd11a2b4bd90a3a51e46a7c550545b1c43c45aa67e90826d62414de45acd9a08f6695ab1445051628ea958f2509ba3e22e7f457e9318e86559a5594b112827ec764b17 (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 107
    (br 129
     (br 130
      (chk 9 4 2 3 5 20 0x14327ea397119652d0e3b390b6d0e7e14e5ce92a1cfd478dca49d8b9c6d4e33d9632e872725293a77211859c91b9494d1325399c27e8e9fd667b2319e1a2b313a45b3ca514a67dae865945ae2ca1849acc5a9678b50ebf1d099275164988b2876f284344f645a4ca78edac19ebe9b11dafad6b1aee7e186b326d438d813eb33e6df411064593ebfaa33f058d2ce6a0ad7438b90f2871b2becb9391713a19e9dc291d0cf7fb2aa33f316a5833c75632ee7f3d9186887f5fd342ba5b27d6717083284b37a91d1eda224d67111bfacd7e4d83d94a8326d773f1299fc8e772511b9f9214a5475289fa9d479191b2be5fa7a335a24daccf914168936a514b3b14ea8c8e4b370c52765292a4e1f21fd773dc9418765bba8f1b23a274b11ee4b3b10e92aee7e284b91175088d9fc931ec7722d725449fcf4770e2bf92a741fd475c912cd5985ce6ec5292b94948d95192a3ad152c4c2c35fa58a8c76d65d9514d95923a8dd1e722d65acfd1b9e91b16a4cb2c3d89d598b12359f391a6b99478dcfe4e1a641a4b2743c8e8b5938526cabf27c9b92cfe762de5fc6c46d274953a9dacc92abf3f9b84dd7d4b17611da8acea74da4b3f0832cc9f2e49baca4b3b0cbafa7e545373791c346882fcd1b5ca43693a274f62ef518e89d7cc968649458a3ac2b3c92932a893af99e8b312551df2cb46e6e24a7b0916693a4c87bbbacc5452568be68246c4f8a529cf62c54127e36b30b5509252354e3453244aee7e1f259d7d3f4d9611612fa5da3b895467e2bf49585519ec96471f (by decide +kernel))
      (br 124
       (chk 8 4 3 3 5 15 0x029c8b089c86ca89344fd0ad908ca0caa1c9944d4d42cc5fb55089c5e729884e9433147e520cd90a46635344ce433102da9c794688d45840b0c8b4eca67ac51174a69223f832652998a94568fd2b6ca19a8513147d3250e5242ab6aa2b51f2528bcc422ca3a1b454b1d11d45d421ec9b4e82c513af89326cc9a5cfd270990919ed8d96132b1d7d760cf5327d371f08fb2ebf3707f24c8ba583791e6d5dc5c4fd2298a3b2307f0b33f9274b45afd5a22c79214a687f28e52a129a44e529d48c2df6d13e962635350cad4fd7717628fd18b0723ad11134886d4c913484794dd1622d1359ab4afa468f8cea1a6d4b25 (by decide +kernel))
       (br 136
        (chk 8 3 3 3 5 13 0x004dcce1a4ce3246d0746499a7f0d42d9446489549722429ec755b5527626c8b868e25c86d4c93b1629b27c2ee7e99a770727e27e767b08b49acc4c8f623b0f4d93f2356c9410689a6f3b19a9fc9c45a7e1d47726ce3598689ecfc9da6626e7f191338ca7b138e8869c4ad0e21164d9c69acd1132c4bf4f67f1d92ad42249bddc9b8c89dd545d9339dc663a137a8a662669faec4dd4eca26c9dd76464fab4b992a94534818c9211ed0718699cfe1a46499cfc9490246c1e7a27707176106cd2fe773f9284f95149536cd28e462731328c50d3b6694641c954ac5 (by decide +kernel))
        (br 127
         (chk 8 4 3 1 5 14 0x028cb129aa19495cd438d8a09874d8bca4536a6a0822e9a8d2754622f4d46d7f31129a1a731f13994a8321282a688fd04a1a3f29252a0c85ea29cd126ca5b0d8b3d14d27b1398853cde325053b4653d27e9da673123224e96659319dcde524a63efd17ea5a7250c93123a5a661de864da8c5ee9a536ca99c844ce968dafe6211aa1a7eb529a8da469fbd67a287314e422e869cc5c4e56266cfc2a6a29ec8e322aa8b932ad176a5a66b522e5967299cfccb88ba2d4e999215da96260f6a31579caec5ab2c5fa6e3f1d (by decide +kernel))
         (chk 9 5 3 2 6 17 0x047e4af504ec94997ab3422ca3548b13d5421c4a14c53210245947254ead447cd17aa34929a2508a5a8cb1485eaa513b5693b9fa62267011134586d99ab50a08b3890abf14eb17a8a1a2d1b47c899373f1554ce1a98d356a1273f10a47d5a26c2667e8baf84355a4c9533f9dacc26cc67b9282ee633f2869fc9c5a93a28f31529468c963390bf3d47aa95160a3b69c445a0d015a851a3451a95a33b11ba385361e8b46c5dcfd6a11ab568cf41a33b2daa5a2d06a197621ab165ccc3d8418f7434e57665c7c458b399a53a2c7b9fa3e2759610647ac5761625fd0d278d93d59c654012157e58cfe77256794d4c4a6ccc8c94a9e859d2d1b24a9b5f826cda26d663dc94b95884cabf4b2ed3389cfc8d99727173a6a6257e26598b11a6afc4e7f4761c7449ebe173a6cf61e1e64a2c67e4c5295751f13bafa1e9fa3e1e53f99c346293a868539ec792c55a43c4fa3e9b46c7b1375f668ad20c4fcce77252624fe4a8fc759224a4e4d123e9fc9696b30a5335671b0a52c5ea11299869018e84ed4a8392aec1669d86963275ea23e691eab192b2d9f23162618a3a765dd366216343909432ec14b3750e96545774d949494c462e5298b0e3614b39504175ea234c38ca3e9bca5fa3144fab5432a7670a724c8b4f88562c8313a8db2490946a5678bb4fd4b618f52b5634d236116bf294cd08f5dac59e46c89d2d87290ad59827d676f9d8a72b6362b5163d4598f552bf4bb61d064a4c4f54944998628e3e2c467c7c67d9e4aa1894a724e54d61c64f51665456f649434e59f2545d2c5a9ea2ce4a051a94b52c6db4d4e4b6a733116d45d0c22f2222edf2567cec9884c57ea5b3e871b058db5061be028f8b1928b161aee3b17 (by decide +kernel))
        )
       )
      )
     )
     (br 137
      (br 89
       (chk 8 4 2 3 5 14 0x0a5455250f665c143d8ad65c45171423e5324b4446be8ba3efd4754a2248b9fcbf06b5386f264ee3f8f7054e88b9331156b4c2b5326181fe8f490fe12d5293b412c6931f041a389b9fd873f8290d3344667ea52b6231b10a4e852b4c9d3d95125a7ea9435b341ee0a9d0d14351182a531b8f844636cd2757ea30f95fa0a4ec828495295a7f09d3fafda620b478d84f30c09e992155a6690752c442459a2bf2541d611723bd9d3a4c93b25a4952c149288582905334493fc5e7e8b0868d926296f9414334ad7c8a4a74932860acb068cee0b1b3f90d0997e8f956a7652c74295fa4ec15170f (by decide +kernel))
       (br 139
        (chk 8 4 3 2 5 15 0x034cd100d17c9fe3e315fe5e491c955e2be0f4b107275187c9fa4495aa54144293ac595b25699ac496961075a973253150dad88321a7ed8486d2e8e20d375282754afd4b50d998b523a86a1449507579075f8a52d5057fd2d4643456a321ff192b63aa509d7e86d568ad5287f53c94a8925a394a53a5f0569a2c7fa3e4144a51f9cbe55e0d649d2c1b63a214af3fd2651d314852553a2c3bc7e7e24c86a4aaf938a53e4628ad23ab94454a7ca2e660f97ea94a394e8fc148e9f32569aac6291152c466f24e5194b50ea57e9218e8a0aa6ff5a898a67394452f222b5869392b72d0cd4e6977925e47ca596a1e0a10f054a5112c466c1cad08756be42b50ea50ad7cc864abb (by decide +kernel))
        (br 124
         (chk 8 2 3 2 5 14 0x0224c092298b4443a84434a122e2a264a11414c8abb3b448b82a3486845a8cab4289922c488e29bb460acd04f18c8b5188f28caf26290a2d560cebb0671e57642aaca321e9f94655a0e8b116af4683c9059faec5d9fc3ca8c8d24aaf50b1450d32559fa34cbb24269aad4208733a247ec1d256289bc7494a3b15495a2a524a4a5164c8a722c45517292661e09957e1e08cde8b9989994438a64870d122d0e94b141bd0e267214a63aa5252344978de8b43845d0e4315054a667e45a6619479129328f21fa583ca1e462648f22cdf255d9330de1e515688ee2649323e4abb272af915a1a664c5114852524299a4b5f9f9157fa2d56ad0891dda6518838cac31424494e811dcf6296af132a324ad31128694a62a4b3355849ab497a670d23aa515694b14698ab9fa5e4fc47d7d2f99c9462c15169d (by decide +kernel))
         (chk 9 4 2 4 6 15 0x020e4fe7acd45428f015a8ff568a5bfd4a43c87b0e8616a4c54aff9cc744f67e52892a7aad3360f110266631b22c1d4997fab45ca02a58e864ab62a9282353d7fc541875f4ecab5a95a143b89564cbfd4b1d23b250b59ea5a83c4418c9d21d725096522556fd9faa411a4c9fc8b4054a173150a556a7a66ca43f5153a92911644aad6a52c45b4c90aad4a34c90dd5331d7f94122a565879fcf44ee82acc74c0a0f2519b2d27a91a5a22b5752d2d49ca1aaecf7912f529329e88b28c92a2a57d2f34e7e857e8a19fb2f27f3d292b3ca51a0f697a943fa365a870245467b668cd96a3a4c84cd4483ca52d24ca3469c42651646d1548d473782b442b64a14644ad42acf725146928712253214645912994eb0e3a4e44e9a72f4b497a5a8b11d495162aa875d85c91a8b1258db4676af89cc6c45d7d8656c53b4c69aee5f3f14996ace28c3b5d8776584e8a3850ef2d28e4b238295d30c45ccc24ca74cd164cd2569869c6c8b6181d556ad23444916c515a538f647512b55dcfc2ba2664abb34cc39fa4e24aa996c8e230d (by decide +kernel))
        )
       )
      )
      (br 127
       (chk 9 4 4 2 5 16 0x1151a691bd49191b22da62ec7ab4e7a871163588b10ef52b71d698a7405114f52d119a5c75772f14e2edeab111d2654a0bb3f09998c756a2655a13d8dc74274e256933297a84c94a6b2d49987f26e36c30b67ab2c2655a52b4d3e334ad0f5b1c3c53d5b2e65e4a66e275050b916a9676d305f93f4f4bd41177533983cd4d0729d461eacb13b0105d5a86d4e9c482ae5871b05697229cad52d35398ea2a20cb983852c751580ccd1721014b15b0c8516a588cd2ca087ad0502ab9184867e96bd49ca3b0117e96cc4629154760208935cb5ea63e861eb4d505292871d45662a31338e9ea4848b98aae36112a54b4106a3a6bd48dc7420d46fd2428eab483949629054753980a32810c354e3699a2d7611951a945689f8fa0298c548a91952c74236196769d80c15a7170f52943fa344294a538ff0527a46ca4414fe2874b26d4b1d8d88388ea2e42a54f48ebf66614348d773d88fc14ad2873d3f68222e734689fd0d238e87316a80ccd171b5584c646f53f4a695a7a91a9e91f3d59b2908da35ea99131406a62975b16a4dc051f9985aa34a126cad266471d0c38d92f4fc1ae7f3d91c15762368fbd40d71b47dea8d2b5152968f93290a7a3d51b1d25e9085cd34ad8a88b10698c851f8ea9447d1d23e854c92341d1f52c15a6d113147ccb568cb334fd429330d390a86979468fc748e91d5095b2d5288baeca38a8115b1a7b1f5dccc30d1543d3f9ec8d8af9 (by decide +kernel))
       (br 135
        (chk 9 5 3 3 6 15 0x09d29a4e9721eab5274ad8e8ad266234323a94a224f4ad474c71b11d8db0c474f59d9258d91b6188d9eb1d45646058cce22bb23646e3ac3236294ad3d57655c8e7ea90a51e646242468f31d5d94311b4963a4688ec9499235772382890a9446a7a0852ee4b3f91c1586d11961512aeb71b17733678bf4bd5313b33618772148326c346b254a4b1d0995dac40f29921ca749556c92a69f936548998eb0e465cc26d171b14d52d3b25ebb30ef614e4ca4abb30e7f2382c3498a2219e53d0c6794e734ccad925a1a6698aee361068524a7ad4c3d51288d04829ea86a4aa7a62bb9194b0899f847d0d4a50e631b07f7aa1a29e5b8d9254c50d5dc8d871711d9886727a8b11621e1b4b04cc7529569314f52f62a2a21d4abb1554555a6299acb99850d8b3d4550518a82aec4f5770714abd8c59ecc430c43cbc995d9570d32e46f9045a3a88c84f9af95b58cd109e8cf4f294fec309cc343359f2514a66a86a78ed4c8fc449c9fa5bd5356ca6d3cad928a730c9cd4c4e95ab186852c750d336620fe9fc95317ac5e3605ca74504d15ca94ff05444436ea8287f7ac5c1e50545932cb9d887187051322eac4416370d0a78d89b2667f1d06899ccf0ce20a58a1a738da9d222c4cf4db342e531173253f858cce911fd3122a7a9734d369014959a27e8dbd47ccc454686549a3258ea94265178691b40486a3e37a9d172660a4051d528a7ac70520ecd32c0813796cee3dac49b928cb294b10e6997aa74398cb3390e1f915379113e48a9bca53fab646b3 (by decide +kernel))
        (chk 9 5 4 2 4 16 0x090c6d33236d11259f8968f6a5235a22bf258692d0de4583dacc81a3a76421170d13b21978a3cb52930c34e9e27cb15068eb30c3ac8b3a3c349cb065ecd3a39872111a8683f91641599873f8d8d128e58a8261c853fa18579170d0b99170d5184e9fc8b0bfa38d18fd25661067f1b9dc144190d114c9504274a5284ad3fac43fa7c54d9e4f825cb54329eb6ce4a7cee9612534a8ecf18a82d0451c9e9f5fa8c33d46bb8d81dd068b2ec0852193e8e99c6d8646c92859c9636c911a0b135dbe9e11b412c68e1629d2943443fa3e49ae65a8d4be970569c5c0f7054f892a66cb24ad320a4caec417025db0e1a252bb17930e362cea5698a3284992ce8d5dc15a219e4fc6c295a24ee4a4e93e8fa8c1847b46e4a7f0d110d92ac60ad35983f87f51858acd9e57c6cc320a8db4c20d9e52c40c14fe10539a355ea0aee2f2327622e35aeca30cb33516518a55de1c22d225aafe662ec4d90d45d77330af86a5b27919054944955a86ccda711045d4d86c9447913054e9054692552890b0e8b20ca7a929287ea952541aec2b48515b2531516cb1177eb4e661274ccd3b2c3415ecb9ea2ec529468cb4434d196a529ca7a1ae4f05117b1869a74a52b4afa58a50d126576ad968ad99c964613d4b57693c8e86f9 (by decide +kernel))
       )
      )
     )
    )
    (br 105
     (br 134
      (chk 9 5 3 3 6 19 0x0204085c5e9b395cac4206835cc4424e839dd721eeb92cc474b327e0a889f29787cdad2f48e0e5392881afccb1f2495664760b1321c8e89cc76162148ec96224cd0b40d1382ae5074590311647c4d07083c6d1382a227c9114944b927270eb374be3abf619012171d089a2dee25aa4a9b0b2b30782ae44163a4448e839d3e4e5867689c1522b38b8aa9029124ac91016197225f3f89c14f91f2496961f3258991347ccf81c754e9d11d2168b1864588bc4c37c7e167707782a2442a222bc479dc9fa2e0b075c88b29d9610721c912e90a475075cc15a28d11f47a0e4192349c2464f0b579038e8838988340c828f68aa4697c4c68c7c89847e7345456171704450aa3a288ba460b075c881ae485a227ca445954d85a0b0127c3a88b1bd0a2151148c757e04bb4480a3b1742ae42023fc2d0a828688d14768a85273058b90545a4566bd20e4048523a42af45162e45ac616162a745c83a268bc962241d152aa8a9132fd0745a2e06d9f913919d5178e83791685455630b05fbde6683842a354e24422cda851ee839d64a8bc457244497a9a83a2a2e4910eb1d68c2d5ead061a367254848ce49f30c4fa9d3a4bd3701dce61697d3c4e53185b448199ea7103978a698e759bb0e3a2355a0cd9770791a9c3fa4645ab592f5 (by decide +kernel))
      (br 122
       (br 89
        (chk 8 4 2 2 6 14 0x01aa29c9f82a3a5fc9c4fc55c9ececf24a67a3a4949ec6e0a496471f023c411fc74874a489a530523a52932cf9f85295b4d2745155b2370144e7e991474c5394284150aa3a44da51d3996a3ad1938aea2682cfc9c90ad1132ae947418fc2c8e8558f72747e0632505092a74a582a335b16382c7e462b62629f1d2b4a793f89ce45354a53e52d1052a8b4f4199689a6616f70a3c4c56c6daa242ad3251f33e46534871399f85293a6fa08a568ca45293a56a66161b5234f4d51413687f1b65a1fd06a507b48a760b07 (by decide +kernel))
        (chk 9 3 2 3 6 16 0x030d251258392589ab40ac9d63b1328e5dc1d86a1013e6d4ca9b1d23b29858929b483a4a9d82afc89a4611f0583a9c48e4a4a60e85c7c49c761878b8c822e7f1d49c98c6ee611f4d036aba998592f8ecc4416cf23658265964194e872328da4abf9b84be4ad515a33e6250c8e0e12556d7ca541494bfc9f94a355475694f2f25e3dd2f47c746183db0dfea1898f72fd134144fe265f973412be91aa697c9444d564fe365da9e3f03098cec50b0c5fa0e22d5a2b5972f1135099723045c1e46a76a86b15aa51129947c13e5956902d5a087fab456afca714a56d5444daa5388329e06a147e52226a14c44f542989324f9394bd16ff13165a27038e84e93ecb276bf25e9f853c8d166b20e81d542748d538a95cc7e0b211136a91d23441436a3e2683a95720d70b48421697246aa47c4c1ce6e1ac5fe168f8992153e0e8b1032cf136ac955a1aaad14e3e0db29226530949297fa5f13358b890e94c4d0785b0d42c72268f91540483a686b13f32e728a9074d85810f5548c2c5097420d333d949251fe91a268f93f3d828cb099286470720f1b06ba09431313da0c7c26e89cb40ee35d35962074d41cc5322ec5354339948506cf2d8fc2c1330724244c9fc8ecf013588393f1b478974f63f0546850a5b1329c4b60e41d42539051053de9a6d2168dcb51e9124a12546d1e21d4235c1e9a750f74151e9f094a634d0879fcb4a5cde1613f85c1e0a28626835282626b6591eff40c2764ccfd43133027f898976071f1224b850bfd1f359274191e53a963ad1 (by decide +kernel))
       )
       (br 146
        (chk 8 4 2 3 6 15 0x003f85393ace0e80a4480c7459996484808f6a92ce0e44e06b917e32d3a244c917e9d898bf6191d415721328ba44c920659a2e9d10e6493ac32bc2cc8520e0ab983bf424424ea9405225782e906f95093b070a14752748c0d9640cf920e8189f50b0c276064188b3de8f132071d5f966d510144e0645d2783903206bf12945c9989c1e223dd0747c3fa3c83a068fac5720c7488c2d5444a2a271757ab445e3a2b6228291f2b4476269b855c763f0368882a24a124ed10a136947444f9227179689cacdfa8327218705689d444d12488f24bd1349cda22e42155899b622ad11145aee0ea5 (by decide +kernel))
        (br 128
         (chk 8 4 2 2 5 13 0x05341ee9a59d151b1172cd528526e98a368f842d964631cbf11ad140e3a172468c956d162efd1234b42151f1d4c6ca3fc10a918591d7fafc24ebf44d1f8588dc75feb9aa9134751759af49989d458911229f29a7f9038e91d29b318ba744754d4c62ea15f90711f18d7b3318e4fa9a17a9125e3b17045cdf3148a2d5a41d4e45d66d52622e6662848b87323d166887927c734cab44786b27a7356845e36735f8ad0395fa269ea148d5caf5ff1511320e41d1b48cfd7a1ad1f8b8ff13ac39084553eff2443d927a0c1c08f4c954918391b8fa35a20af54a3445a759641c83ce441d399f9398ba142a454c4cd620ed147896b452145e3e8d1415491641d1f9086b47e2e9d5c847a3e4585caa48b4ec1d4e21642932bd13f45e4e8e90747d4924e8ec5d3a911164762e45d0a29c8b4844749b174eae56705 (by decide +kernel))
         (br 140
          (chk 8 3 2 2 5 13 0x05f8c345dff1110a56967290ff888ad2ce0ea510345cb342859ac425e89bfda22e606750752ce8b175686392f54cfc53c0d1715b89a3e1674d44e1681b454b1d13942caea47114bc2e65b0719e89a0e379111ff1d42afc2170744e9eb3458349d48526e8fa7c9ba265fc7447d4a44e3a42c2da22e46520e5f93e59a26fd17e89c74535a25c95a7e8d18ea962ebd0cb1a4877f890ab54a0afa28a598ab48e90e56afe2e32c98a8aa59988e9431740c90a069f6186b2ecad53b54041c1e9ad129c27e16b352894c1c752ec65a7daa0b394a942aaa6b454a2c5730b2429897241d4a295a2ff5684bd314dd1f7fa26d115d344877fafc52acc0fd45ab5fe83822d374be9f0b08b1455affa6ae57b15 (by decide +kernel))
          (br 131
           (chk 9 3 2 3 5 16 0x054a4490a3e81922cb00ff054ea4626b30f915263b2cb36aa2a3f49152cc4469323aa2e29ca3c5daa2ee2a4b49152a8417717a288983fc4a654c9313fc5dc5d1f48d7b451132ab3145d228504da2aaa757e88f91e0aa47a3ebb245328d059d1e267f88fa44a4a3c8357af60a2645550623d76bd8a805e161962e8323e47966539214a51349d33419213ac142f52d2173110a5ea5b5541c554ad129e63822eaa98c84fd4c92346d318b8993f5a2345171bc4b62644c4b517494c58e1bc89a468b5e91344606293138bb54345178581dc85a2af4a2c5dfefd48931047ccc996396622c5f1fc8f68c5444e5a2f91ebd08b35a4222c9917c8f132835e96f68bfc0f26ba4a621172d0db291172163a062268b59b54a0c440d67f20c8ba48d54be621434912d6acc418cfeb389c5d4a11a48b550b0291c57a548bd9ea649792f12647c2e2a96b442f46f4a68a8a85ed151568c5d5ead032c2e8a0eaad2228352859a2c85a951b8b848d2d4c57b4522e45d06a57e8529655ea9b0b28b1111f5e9d4116c5d1cb2cc6164c62e88ab62a5048b23d1f2cc2474f96a424bd1e504b6d163e2456620d3f9ed1c485162f51e33c45a2e9159ce60ab9 (by decide +kernel))
           (chk 9 4 2 2 5 16 0x02071d3f4b92bc8aa0aff122a386aa46622068bc749150828a9985cfc6ac0c7e88b6aa3b175689d2bc9113a7ea2a4ccc453932a10c74c8d540cb348ab5962ca8b25f0b2ab1128b1708b7f897c46065992d25e25b497fccd315e8a55262efd04bcb345af6aa29c639524cd315057a59cfd0a2b4ea2f490ab45e98e8596581d554a8bc745288b5e9528b8bd2a45065e96a3f492ce9fc5e1628e8f94f3f2960645d1f08b48a3b0b59c143f52f569068e848516ad0bf4bd16bd7fc5573130a1439862728ea85fe1669923a5d9957a23aff56850c74ea3fc97d95314289cc2c9093f30b1740c6391750a62ff9c93797c754a25e475febd294508a585ab62a043a351d7f9acb3828859febd09ec8dfe4c50baac742ccfd4bd22166911cd321ff491c4994f89123ab94685e9fa911fe9f42c141ac8f8592d05b478d653cbe0a26eff30b0b28ca9a072f8ea942f4a54f89bd055a14b318ec563ed1 (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 103
      (br 129
       (br 101
        (chk 7 3 2 2 5 13 0x008d539a2928b18e84e94325405276aa4410e21dee97116a75a848a148d588bf2c450e1692a3af72428e90e8b4c82ea4a9c8db1d11d9798582a5243a468b0aa91e4b2463a91a529920a2663aa74ebd445aaa399fa27a9d6a88ea1f4302ca756a23d3253c9c98c8dea3f48eb544e8e7058fbfc2c5fa0ca4bc748ec14873fd3a4cc23ea982b451ab9 (by decide +kernel))
        (br 131
         (chk 7 3 2 3 5 11 0x12f35450a8c346528bacc275669996a688f5539727b24a5397a6a8bf24a8bacd9a1221dacd4a2c51724d731b1fa52c89404d19d894d5449522b322e5f94f01668809224057e53c5c7e8355fab39dc8dea273590a75897b2321b115ca2c22deabb (by decide +kernel))
         (chk 9 4 2 3 6 20 0x0ab2ec265ea465fe438f74747ac1492aad4ad10d1558831ea86c14cd1e486ac516b902d68611743286c98bca46883993bae9228b264d12d6871d02d61e8ea2caba1c840ee5ad0d5d484a1a0efe326933116f5ac73252a5cc48ea3d16286a9c5c50e3b275584751658d0e77257a8b52e48897a9117245cb53468b1d8b1245071d17a49522133bfb552587887d9422f2545b34d51aabd24a418beb58ed0e320de9d264f5089928b993b9fa5e8b5cc74476870f1438e956858a1cec7343d16838692708592aaf3b26293c2c465259d94d98c5c17b611dcbc2448b08548aae3a8585a94d20d0a5ecc62f7380afc4c5338ba7e20e4e19e5e404f5048c0636a313f45d2f98a2ee623aa523a0b2b55fc64445728ea5f0d24a19aab8ea5f01a1a9c28694845d9d471d5289fc7517131859318e84eccf399082bebf8ecfc8ec9e4a09dd8e4a85a451d4c62f6713b8e85cc749dc95160f70529a484a38ea95a22144ee3b254c93b42cd510b2ace62acbe938899dc762f437a8878cd8ec944754ad11478ba4651e520daa527439a7641972165628b8e858a451d53bd6323242fdfb1d0489a63acd13f22c92cee3a121b1cee2e8583d6174d15729e4251c7686a510e485192af434954ad513d4750a52af60223b3f087a7499ae8bd475a25ad4e23a88a76cd92d0e1ab306f26482a9dea11e4492e48c147968847c9c2599c29c714e912731a2449911ce86ff5f86694b1d1334fd3da1a4a4bc157223a8090648afc274f6a75184c4c74fd397ad8c1eb670d12260aa533448a763a7c8274de80c95aaab14a43529b5a2e262bd27298dd45ecfda30b1a27a9aa5e853bd53a7b59882b450143455ae494c96362948d0ff47b45771f (by decide +kernel))
        )
       )
       (br 101
        (chk 8 4 3 3 6 14 0x01267329c992bcb9097a185fd0e1e465258da663d53723a7aa325908ca74a96aa3b317f8bb1016aa0a5c9eb234cc9d83a2c2172346823532f59485acbc5ca0e8fa4e485237aa347ac2e0a0758292134bfc87916416868da168d8eb4449e6606545c3c87c9d3316abb29e4624e9d888b528699c1426e671d54dee15eb52a48eb444ca5e5da367723b3385c3498a3a25b1b12d4f6a6a1c7dfef90912647f22d0a2453a13a998590b47445a75eeb3 (by decide +kernel))
        (br 89
         (chk 8 3 3 2 6 17 0x04c5052ca54d7b011eb191ea9890f58c951d2024060a21acd9288ec054b1b07bb269620c7e94945d9a4e97a914581934ba4a1b254d8fd4344c9623359325202d50a714f7166a4f0509294f4914ad148993291aa2f64e21aa766be4b19aa648cd1fc39ced3148c5e370711511baac1e9e04eeb71d48d4b3f14b0f139a4a747b836c75230b98ea7291a767f4f7a822a754f32483868bd80828d9a0a551ced431069dcfc536bb3149e3a0e73149e1ef541c152692f4838e9930d10a6689da8d2141490c7459eaf27528669170548845a95275ec062e3d496896a7f3994a2a4b60a29a5d08348912a3113218ea944151d4881965a82a3a42a0d4a4daf5a2474419230711790898a15fa2157b010bd4dc340a7795191d7b92940531116fd0db1d13f41c350a3dc5f4ebd5330b (by decide +kernel))
         (chk 9 4 2 2 6 17 0x04151714f91bfc12548be4a9a6317838204915e82635334d3d168bc0480c65febf080a2d3617a8295e912960e8eb4411753d0cbf26e028f829686d106882f1b08d82a2f43809eaa709eb463b1f9188c845b361abf48deeab11720ec75189d2d68ea6425922c74d88b11a5291e48c7c215ea1161ef4d42bd5324053711db2a0a8d08d82a0d7a22a82c3d1d25a82a3b0110542a0d4a9b0b68b8a7ccd1611aa117a22d2d45dea4e55552a4e83107018392318e6b2863e048a651f7aa3441a028503d8088b41a9536a36882459b194050d106f51194351617a3de1a8b41847af441841a2e3b0d998911068568a6cc59422448bc76328f816a5990a2d170918bc9e0220a93af49b6889d4744293240483409374cd16cd8684b3dc4893a811170d12942b45eaa35f886a2f052fc1cda24bc7c8aa0e1052cc86021231ccea41af515868bd18e525219cc1c105aaa0c3ac75170d9987a94f08b31e9b1d4ce0a8d08b3de1a8a9013d60a8511a1d4834591542a95a29b5cc2c9196a63845c2d363d441482c3d2f46a9e9b2628ec7c7e91d3f51b8fbfc7ea0a0835188b91a35ea2447757c1da2bb (by decide +kernel))
        )
       )
      )
      (br 127
       (br 101
        (br 124
         (chk 7 4 3 3 4 12 0x02ab0323af746d1508dc555a9907ea16aa25e50e7a9bab62ad120691b143495550e3ab5262558a142842b459a24c8723a94a2c991fa11a55a9e3a8556898d7c871434c516ad285aa2522bd42132ad989a31d5a8a12345584c916af9ba5ea0ab4a99173d8a93d234bb11a4793d4993d3f5370f2b58b1313189a5e1aa62cf4a8916fd918d12658e14b89c852347c5aca55e15598bf63648c6ac6e5b07 (by decide +kernel))
         (chk 9 4 2 3 6 16 0x08ea03674c46aa0a94a849883b95a592251a355054a542b521e0c6a147d318d91b43cbb89a9c808e215f153d55a2b63e23a7198a643146324e9bc16461aa4dc051918c7aa4683c15869d907404a14c48aab42ec8335a62f54ca7c4064689856a02d5132f50f557e470583856abe2a4046690157abe2cc8c41c6b5d9ef13b391956c9ea52a0c1c52e0f13aa81c56a123afd34f50e3194e8715487ba46899455ad522aa6a642b6a7c6d234ca9b1d98a2c9e889d9d3d2cf217aa622b53946dfa041876634d29a54e6290a34a6b3446e9a2454d56c553248c91d1459d324e459d16bb46bd444c57887989d55b159492f29a5a82ecd68d7aa268fa2466913a28459adea11a11acd53937432856a54cb58fc8c22c35a0c406267556c5491a262fd134861e3d489d4e37318e88da5ea6a245dc8c24d4397a4e484b3cf6470105dc8646506370721e1326b28577130c71f1129188aa5f4327b2380a2613d5a98e3f1d1268d822d1a6b286462be3e9f82b44a7a0e8c90743e261134d089a448756963154a68644d1d137439182ba5120e89d051a8e8a791548d2652ad988fd055a459a8aca4a19219193189c7427d1a20e91a355223543056895548d3108b20cba5888343c548fa0ecd11f44da280c1532c713d23b439390f97a6e2ab1d28653c9cf6062bdd39b1dfc0cd3da9cf793d0c22cb5446f28594f378c84f60a94b145aa3a62c644151d5e54e2756a20a4dc75a2a0c7e4621e2fcf716a8764a825acbb5fc9d15b551773d94bd423652fd1132eeae9184cafcf7a58bf9784ead63e16aa7a1c766303 (by decide +kernel))
        )
        (br 99
         (chk 9 4 3 4 5 18 0x0475a32325e295864852f2670591c046892323b2f3de0214a48d7446a3a47606d112d7b946bab0deb4322e439324d887a67435584a5868d12d32b0682a5250d16a509b0b2ab25d16ad027e7525e3b3908acfe3b2db8897cfe0a9491d4b62ea17a92910b17c975155a262a1aac559ac8b11690a6d4b1d2524fca913611b3955a963af513623aa529eada1c545064610b46a863a47662fd06b2ee5f05688a324c28e4687a2ca592e519ac17aa345a0c90a2a1d63a21e4692e41a2d7a12e3f67e8b8892d4752382a6d725ad4326d2f44494a6220a9b9793124d057eb4426696dfd015594f3f5115dc5d8b1309b6297218abbb19634e48eaac2ee26f5202202ab2ed3124506c52e62e455321e4cd485051ac3ba86a5a671322a468798ea0a4e51d415fa9b1fa7aa2a82aeda31f14b6893223491a6623f334c5061cc83358aaa5c8b2628389ab46692225d1752896ccd3e44d1a49b144cd236295a7e8999688324d1aa15d88bb148322eb910b329068b518a18d62350b7a93349d2382a2a263237eb447a9fa82ae58616d1ae2682cfc8a9fa42cfd2166b0f235c4d5a829137aa2c829fa44deac32653707 (by decide +kernel))
         (br 97
          (chk 9 4 3 3 6 16 0x12123a4e9ab3145c275f246e068ba844162694882a3694a853153850a62a71425d917132625fa871b8b84be96ada9d3714a508999cc4c14298d6d4e286265fc6e4222e52ee73108f5285450b1d4be7f13098a9c934da173781bd426e0a53e36102a715b4fc6e2e21694cde0612f9fcf529485311119087b1ac9b1154dc3cbbafa52f912325b514cd294c5771789b1453829eb65fc6e4246e2e2469ccde061d42e29ecfe3aa90526669ec165e908a52cf3f8ec0c4151650e3b178994198ae49ba3a13f5d85dd8d39ada9d379191517f29476164e51d0f74dc8e861394c6b68ea9c4153e8eafc5fd0e362473d0a14293645c55214c52913d3d60a94a4298aec2cf21a284b94b297a86b3e5fb39121505399f87aa65059192e9889ea6497668a1a3645d2c4b9329b52c7626d123a0a18ec4c98a525da9dea237714c529058bd4d54d85296d4f3726e4b92998afe0613a26eb64dd036289d5fb544b4eab19084e67f1309f53c8c4fa275b0c553aee2e11ac515594a728aa944692342ca71169b52c75a3190a14c517999173249f8d8b1a848993157cbf8dc840ee3613ea15d917177a8bb0eb0b46c9b26249d1ba691b3193d94be448d332057618c778dc5d8a2a445505459469f5c90b2669726e898aac151515585bf6668b10b52849eb72342d9a7eabc82a52116bfaa95b22d234fa731b20a948b4a659a22646e42f53f497a669fc151abb68c1c2651aa68994153a529332ed0b1615fc6c4696a9b4f93716a669072253abf13a46ae5164f42e98a504a6c8490a7b1b46c14a092146e0a99046e9290c159a1eb4d29290c151a4da9449d3346e0a6694b1d689072629caec8b1767bc4d33161a183b9172383905479315fc6e2f01 (by decide +kernel))
          (chk 6 4 2 2 5 8 0x08b07945e627ca8c26eb645cd19884dcf51d7cc4c7c94d7aa328f864a82f5476630325a4c4d17a845a8cad476270b (by decide +kernel))
         )
        )
       )
       (br 123
        (br 101
         (chk 9 3 3 3 7 17 0x13b24a8ca02c32e46aa4b1329a89c7494bd4133132e4f58e91385cc44485cc16028c9ea4ce0e4063a4462615f4e6267ac76628b2228288ca3cb98ea5e4a51b47497a3a3dc948ec048ec669a8f849586a147c509062b51692ca44bd8a92c460e2ae17f61aa5519791e8fc7663030bf619367a93d2675b8e84797f274ee2223ab58583da051323a88a0a11e89c750f325024f1114164e2fcb98e83295b274765e604791328fa6c0c514f24ed1e8991127664a3d138e847ccd0308fa1cbe0a8b4b8c308ba2ccc22e8b3b2d49dc94306939d96721e8b99c145253927c2e0e2a424552c90f542cc354846ebea3b0d16236c397a4b1d98c3404e52720e9b0398a64263034e523297a856cc61a1ec8324a41a2d03276838f6a1897c851b45c047a99a46c3e0ad124a90a1e1254cd5b0743e5209180ccd0344e3a50455ca441e8a66a6457c750f85853e669dc950d099a292192a5a4ce1b0788881bd4d126c9d8b99992641c1e0ac718198a529e8cd4f60a2468a285312b65a3352d25a54c8d98c6e1a27240e7a82a5acd2be3e32491122cd071428a3cc4a3a844893145ab5aa11ac92630f51cad13143a2d8b3d15316a56d1e628fc362627ac520c4b5429128e98ab64a41446e72978cd2b49b99c3456830eaf1308d4dc356b311424484be068da44af44d5b258ebe451e4a23e15a9194891a291b47e1a854b59a12e896291b1f256c4c8f11e5592f4f21a334ad3d62692c3c64c7e3a2e51f116ad11f668474cb5f56a1f2504395713a791e87a3e43e4ac58886891e23c536434fa1a972705b53cfe53d1f1b1722bf4f6199a4947a99b47a1c3caf90e5cc7e0a097345ea292f582a3b4f23c7ac3e16b3 (by decide +kernel))
         (br 97
          (br 89
           (chk 9 4 2 3 5 15 0x021e86c5c92a73050a120cdb290671fc974091948d1b4956245c2740c4b20d331d1239e9398eb240436897c834ca7c1024b9370d32892a15ea2730d1295fc1d1920e44a328e917236f94451d86a148e90d88c9449d0346e1a80c1522cd12992a0e05f8e92c9f09f7c9131135b53d4d26e3a47623258690b216b10818991b8b885204894cc742072529f1b8eca5ea15b53d231d43c9f2168d9234e54f46e3a46d258793ef5246a78a7078291d07fa19495842e9649b91c16029d02ed052e11b5347f22e2f0d488969026910e818a7d363617e9127e2f0d24e96a47071364ec4cb1a1f258889b49486a7c8793e9d7c85d1c50122c7b1e48792e3d9365053e8903dc9d2d86896a4b0d24b0128a460ac50f58e9221ec1ec4b7ac7450a0cbe1064e58b1306b22d06f505b42c837ac74fe262859064c4a6a0b2548686f546482a4641c1c2e63b13878f52b6206228ec6439907074f84fd6cb4a4e0ff4391c142d93e4dc7602a5 (by decide +kernel))
           (br 83
            (chk 8 3 3 2 5 13 0x08bce48bc3c2feb64d89b1ee464c55327d3d8d826c7ba6b16070727e948c5649294961e8bc4c29ac5818a5b362f191a2818b0d0e2f0127e9490f6891346e2e1ec9b818416b7232b71b4fbd4356625c8484f6a927c2a6266b4c44fa63037a8a5c5ca98c91b26e031d15b9891241c891ed0309b8391727eb6a1c6e0a20cc92668da7e223d503136890854c8f546cc4818c67b8e9274951d12213e9d62ccc64862ce53187a3a4fc6df30d (by decide +kernel))
            (chk 9 4 2 2 6 19 0x01027b46c325f2446068bb143db4413e5e9f8918deb94f92956d233d8314ea20a52ae437a7ec54f9430b18a405427b2fc1c27e462b651b248b0de24b4191a7d016289f50837c752345c674a422ca36491780b1433a0294b462614b3924b1d445726b0d54a5526387b22c436730b6894b42c5284b97e171706b1bd4a2bd2e8b628859164bbd41b51685a95721ec416b615e8b1ea86a7e16d1046c1516b983a0c1ea6d1eb31464536670d4b525086cc62692be452cc989a3213d44d2e1b1110d4052599c14354c952e861f34b98ca498a26494a6dae1b1d4584f9162826d41c85274a496c4c131a6c5e5a94bd494a231928e11798a5a90b268688890a4f47a6c34509334461a436631d859010daa5c35111170716d8692716db8c34f54fa3243519267318ec2cd62324c6034f08990a2e7c92142cf99889896d435b03fd7e6288a52475f31310f13850513212230d22692be51649498a4b0d8bd0e362529284f50d64d7d2989be47c8b53d6421d61b1d2362a483d34c694c446894545a37053dafc24a8ccfd7e1f24fe06c53442170744e7ef513f82a230d2228690d31d0383cbe721f29298f074640c582d0da263bd50d21b138787ca628cafc46e0613f50c0cc789bd44e5ea40d1128ab5c951b5fa5f0d8e8818bf2f0bf48d1663c148194f2d64bafd2f4598f1d8091140c25b3f4ce9b0b1f31b0acc15414450d5ad2f998b1afc834be165de3691c1d3e9b (by decide +kernel))
           )
          )
          (br 95
           (chk 9 4 3 3 5 17 0x008ba9848a262e7324cf913e0d59897e2e0f70545dea415115c9318e8bd475f24da8c809018b8a3c34f99294f34480c5d25668f998848c063a25296c5c688268e74f4585f4cc15ea23b0544536b31064348bb34f54995350d254f51d20ef5125669317aa4c49ad65ac49d0e2e27b6b8eace3646414f2788a0b0d1f212580a331759b353110559bd5562625ae873f1334c488c1d9a41d310c9a1e7dea734589710d8e845cfd9a834c41eb0d4969a98d0c88c1e761122e28b83c449fc15724cc8fa324fd8c122b9d9e4a99a3e8dc750122229b0d8ea633b4dc0c4c50a1251c532ad07545902c507145af408192a2d4159b3441d1651956b98888e92983c0c41d22bd6a91d27e98a2c1eac9a0a3a6a916a30fe92acc245316a86aa229144966ab8b84593d8e91ba3ab54526251d45c0b54558ab3567aa2a528eb35f227e98c748ebe422d3a8f91f4367659c4537131663d9066689f4d881ab48bd251d10abb96622c9941d4341b3416a838ea6e1a0b1a4c349f822e83688e34d0cd41d05326acc44c89328cb38b917a09a2a1cb4a7853eff4d98c746891d9f8c92b49f9c41b606599a36da1828c83549a37f988c911748ab693297a85ea52cd26628b17252b5a6c7498903048aa481a6c5c53d06b394bd632315314642cd5b2d0a3a4e6296a230d232988ad969314b496c461a4c48bcb5aa910992a48bab65a2b652f511988c7488a6e2628b2d20f0d21ab11218383ad1e1b050a0d165a4ce1b110a6c5c22e9f3386a3289c74a6cc5730b (by decide +kernel))
           (chk 8 4 3 3 6 13 0x03d9368f1f31f1264449920d370711f1922bdf28e8a54c5079d9ac20d5e8b51880b1429a66ad22e88a027aa0d563e456a3a6aa1f3b4dc4c2e5262632d2730d3d50f4d89fd2c6f2ae261329985e912b93d5274b226cd9be0f0b027e0a8ea6c06192a6d8aab8f84ca6d0b8388342d1f23e92a3a87a6c21c9b62aae27231058f8ab8b939474988a392e4a4953151e1a879398ebe44a52547696116c555c4626107a2a4acd08b66a26495f2c51074959b054764614b2fcfc4c513a5a3c2adea86c74262f5adc3e16b3 (by decide +kernel))
          )
         )
        )
        (br 101
         (br 129
          (br 143
           (chk 7 2 3 2 4 12 0x04950b09f669730524f07097a8b0556468ca492cf4a2a174166c8c9e9fa41450b547eab4b543922264c53f41a24cd8e533d668a9ab42b4b543dd64af91512349993343bf44a54ec515a4888de5537252d5f226d2364cc4a899a58a0a2470a4c866c1427a67538ad99a142724dd8d5b252d5f20d54d973671512acbd391634124a6aa0b3d918546265fab4cd19ab5988992d53b1d (by decide +kernel))
           (chk 9 4 3 3 6 17 0x0abbe5112b2898a721a828f92ce27471f2b5abf438ece41434f5f31329b0d8eccc51ee6324354c538be452eaeb389ca41febe11d3d6bf43a6a67251362ff3319b4761861e3b4323a94932cd486165453d314fd7ccc4243499c83ba6c61d1e7a30d57989574cc99cc6ff230a3b0cb98688dbd47a8a1bd60b2543447947a188b18630d3a7b8695550c4e922971ee0215f45da429cbbb39935104e942a72eee67b92c769a4f43458617379a2c34b3a8b2514d4f61a0a726e9a9ed9e4b1d1495161a92a7a18d8af591816a62ccd865c90e8b8988b20a6a81c686d1669294f55a29c9b62856d548b92c4df21769494d3355111aa761c74628a1dbe4af911b7a8c946e1a346530b98cbc92a0a48c91b0eb24652524b63a28b11671124b055c897c150b46490a5c8698ab1c8dea07ac6d3294a830b3e6623f4285aa3459a7e887a6d8a56be4296a1d1e1eb34c627370d54150d34499a8891077619eca8a36f5087906cd82842d44a74ce3a30c918888ea5ead4f4f53dc946194329e3a88c669a0a6d1e228e8af9fe0ac33444168e99089d1d3782886d1e22a71ea82afeabace9bc2d66252f51eb3d0f54e93d689862929dbfacf0d46414e61c34f54fcde46046dea4e99a915053264848b46530b98c9c30d318691b7a8b315b31929253342cd9a90b0c99c9c43c87a4f6b6184ebd6822a7234de4a43e67291425142a6be8088e11d5b55314a690ea1929255354519a4e95a93d54c528642147a4a4a51527aa964c5286532f6a93d3f46a96ac30d14f652cd0a8ab5453f50a5acc4908c64ce52c525e5f8a5d7d2f898bf27d3361c95f249411356c94b35509f66acc2b246b345465f134ce7aa28811d4c992b1449551a28a9a9d3393c362307 (by decide +kernel))
          )
          (br 124
           (chk 8 4 3 2 5 16 0x0314a12344f52591ab499056a2d0e5fad46a96a5fc6c264e65d84f848b449963d8c6896a4cd2e4631c9715a6f12256a7a8690d96cbc9188b908912b65a9f25b1f9984a53d4c6c7338784e55a272a786a629126c8d264bb22c45a7e36cd08b3784f0d2974f83557e912d29f8d84991686a631b06945c8e1ec3159509592258a5a868ab4b523482a659a4852f4a446a1a6689f6296b23a2abc97a4a1774f2fc59e8ea7abe9641453d699eca466c84a59fb31878a0c1428e7f56c963631c8b1053352f2f1fa9ec3e6713 (by decide +kernel))
           (chk 9 4 3 3 6 17 0x012e49c9794b5403cae53b2314ecd878732e4cd30c9f8dc150b0870bb9ea5a318a7a66cd49ca0abc3cb0e9b231133351659923237552cdea0e28b629422a667296a85caccc30fe29e8b8794f4b89f5794d9387b27e8a5dc8cac8832ec5da7d9a0f37b5b57227e4f338282356166a8ac52b5272e4ac89f66a4e1e4875cccc57a4e99c4e2246c2662aaf20ab912e2655e8d9052e4cd999769f1328dace17212269993b4cea6908a4a2c93a1f1326e87cce5253499d8c4c4af4585a59b6392d2425d9a4dc86460de2c53f338584cc93a2a2a8b18522d5a6148166aab25099ab4cd45a4b2188837aa459a3eb908592a849182ed3ecd99c860a445054cb1c499425691333466bd53218e5da36f53f51a152fd0bb20c1fc774f97641c8532cd08b1bc5d5484fa64d68fa346195ea112e2ecd68f942b582b442df3d7a99346d864c5275a84fa5e669292721ec1a4c5893eb31ea638af5169615ef54ee1e344b519aa793c8c9d972938d124ea74f8934695f56d871b172a8a7248e8a514cd13ab993cce0a29b272ec09f46cb60ad109f4b89f56d5e26e39abe36c316f5794d1de365dad4b3aa62eefe13b275165e27d7f338582bf4b133279dc94a5a4eb509daaa46c312e4f83ca658e13e33676794593b5dcce230d (by decide +kernel))
          )
         )
         (chk 8 6 3 2 5 15 0x042d6322e4750d4961e1331d4944987aa4d012d901474f55dc5c1ee77274790d223254d8f54344359abb202345ea86a6e5f431ea434f2314d123ca31118ca1ab39d82aa0a2361a6ab0c43505336a2b385859a627ca4c8690d26486a0ad1a8c2c42e1aac90fa8ccd37370832cd265181fd662e5272534449cccc33d93911f2f45d3350d3b1a27aa0d760f93cc9491a66c307924acd56a6537070795d93624c4e68e416763e686494f2bb098d1ceeab29641676476a69b8785691e62aec1c43b9e47ca4e1e9983c90d2e9b97c4c7c859a46d518af91eb05b1a6607aa1d670b11ebb0ad3387a97d0617d660f2b1ab452b14c2ab8b929474988ad58e4a4963af911d245f22164db351d91c15a20bb7c852aacee478f941536d109b56c1c649018e89b295fa2b61a82acd331f (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )


theorem solution_aux : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1.H1 :=
  closed_to_case closed_root

end OMA.W315R1H1R1H1R1H1R1H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.W315R1H1R1H1R1H1R1H1.solution_aux
