import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H1.R1.H2`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R1H1R1H1R1H1R1H2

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



private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 120) (Nat.shiftLeft 1 217)))

private def rootB : Nat := Nat.lor (Nat.shiftLeft 1 91) (Nat.shiftLeft (low 11) 109)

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
    OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro c h108 h120 h217 hgap hcol
  rcases hcol with ⟨h91, h93⟩
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h1 | hrest
    · rw [bit_shl_one h1]; exact h93
    · rcases bit_or.mp hrest with h2 | hrest
      · rw [bit_shl_one h2]; exact h108
      · rcases bit_or.mp hrest with h3 | h4
        · rw [bit_shl_one h3]; exact h120
        · rw [bit_shl_one h4]; exact h217
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with h1 | h2
    · rw [bit_shl_one h1]; exact h91
    · have h := bit_shl_low h2
      exact hgap x (by omega) (by omega)

private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 107
   (br 97
    (chk 9 5 3 4 5 16 0x04341471b7fa224063a868a7cbe2f35067638fb41d2b8ba1b1502074d3da85fa4451e13f1434d68a9d3222ca122427b7921d3228546d18983f46d50b1c44d2950b460e12f4b5354cb46024449907758c1c58a8e1b051053a88da3c68a8d1a45c829a2a108bbf43391e3fc6d0f14707689168d4c88e9d4484a37fa644388951a355223d07434c72a441d069909a11747d24831dc7faa60e8d58bd488a5e96a52329295091712f1120e44cce1c542f9143057e9053e453c448293148df3073d9034d487a0e41e1a81c14539399487aa84892ae0a21d259ac5c81c4444c82d354243be51e1137faa444da281c1454c4441c7f8ba468d2c63c85099dfa86be546c507f8b8b64acc711717978c740c81c4c8a94d9cc1c2dc960a48d0f2acc520b1324697a1f2546443e9a9285b898ff97bf46985fb08b93f52548d8e819f3073d82299425f214da2648433a6e0a7ea848191d41521928548fe67c7505809f44847f2e88b82a244960a32a92a0f2145cfd4587d54bd5321363e91aff1ff231fefb0fa4488d97c4c1f6266266717cfa445132da5f448ee1258b994fea9080a4a673e9128106762be453d13496663d5054964644505494f30324a2925ca0292c5d2154a071b51a943fd134c8a12949926e0e4447fa3a475258d846bfe6aa32024950741a65520a5449150fb1b4692540a8c16d92d347d235194d492a331d40a3c20f01202814788e9c5422631d449ea998b84750545d1f2512b465724fe261333f22e4b1127a44517459179fc1c8ba229a89b918df1b8189928c236a3588894cc5c8d84dcbc8946d3251c7445d2f4788b4ca0f0509726d1e5191d4c892c0d1b2a3133dc461ab5 (by decide +kernel))
    (br 103
     (br 82
      (chk 7 3 3 2 5 12 0x023b3b47c47d35418df170df1b22efb08fa0e95acccc46e2f2f10f41c9526c89669250db3520e9b7a87fd4c54e6280a4b031534ac5dfa2b62cd13313d501494a98e88bbf65e9909b1f55211196c84989eb174a87aa4ab126629658a36462344accd07172363d64721838951f4989358086520e4a5d1e49ac6e06a3 (by decide +kernel))
      (br 126
       (chk 7 3 2 2 5 10 0x0519571b08d8b91740e524cdf288917206f90ffb1a070568a544962e1468d6888d206062bc51bfc81be498ca45fc452a59a6482a3a414af4682acb38da07050f697c452ab9081cc6521328b8cd0f2fc7faadf21a4ab889151f68a8fb35cbc3ea8c478ee3ea1c8b83fd0f319a9317ca551aa9 (by decide +kernel))
       (chk 9 3 3 3 5 19 0x032a2e8883890efb43df2a910346e2291a2e5647d5483ea65369aac47c925048c664b073d84ac3458c5cf9143034791b1f49aa1a8cc5c888810fa40ac51b81c954620e951235091748d2b2513124697a2f0d9a843d03a1a6b1721e81c464a711167c92a9b4cb3450a4a56c1c607254cc7443df3150b188aa22c632265294648cc466a07d3354255897d8d6d5492340d462d25d4f4cd9aa043893d3366a0db6110f257175f836aa60e71a6a6408f2ac0d420a394c0c103a6aa51f173e9294d52ab10a311699668b18d33d26acd4a8951d57223c951eca33ec464a20f290464fa8f549354aac41f69a50e4a0fa5caa67a9ac462a26b2f12b4be6b232064653597c448d88f48d11549118ca6ab18687d0ea58b2c284a981a3c47a06a324a2867f8d886a028902ecc54217f03929433fe024d61a714583dd0c5fc3d6643487a1a1c6028b23d52998ead4928a3102958d917496464ac255970f12b5ac1d1719a3e96b592071da191749443e4a68a2e951fe625113fc448ff033d881cf450b356297ad66a0fa51a548f4dc141f60611d50c0ca311d19b3581a1e093bb9634d475358ba664a11d45a641fd47818489dc954d61e26dfeb165896a4ab120a52e2e5964638d0c34895435629b83bd410343e529508bbe52b2d0a4cb62e87a32466073566851cd49ac5c54be48394632c9928e46b586822dfe868a381ad63a41c979464aa0eb58a881a1e95886a5562cb133949296892981a1b0726691a96a8c5dea10f50887a5d6acb13981a8c23e2e4a496a52a368c1e0a8d (by decide +kernel))
      )
     )
     (br 85
      (chk 9 4 3 4 6 15 0x0566229192b3157e37ab4a308ad0e2e8f11d8f89eb148e93f8ad0d5a27f3d4762211e51b151d23aa52464988b24c8f62ab64a435254e53321a18a8f2be7223f392964b177ec4c62a3a12652c544694b1da193b2a34324c4a88745ccc0deaf92a7121d161bd5f137e8fd08aa355b3d11ec588c3c5292a2556a7a8f5091c754a58c64d3568b53ec9919c45447cd5a254cfc7aa5a4cc8f9acac0a394a35ea11b295062a3d48f4c52b9a8f558c5c4ca661534189a2c1ea8d23cad6888f28d522a5171d8d851a6ac52375518a4cd5a8ec7c1ed8b2b44c2a5139f8ad44d16334ad1f2c595cf42d51e44d8e8bc66224ed17096daca317e518cf178f845d2e629eccc506624e63a99a5a0a59cccd1d4b62f1326a56e2f1b11219df24687ca5447b354b0e6bf9984aa3d2622c6714198cb51b89cadfaff12b7fa2611687869232871b236ff0226953d99c3da9c898da3489b4d322867fcac3e50f1328e7fb4d1e47cc745c8da3444e2eff51822e772b22e8da56ff016d2d44d6ca0c55a219c996389dc7df23e421d1e898bc4dfb05 (by decide +kernel))
      (br 88
       (chk 8 4 2 3 7 14 0x04d4651f6207254c836c962e1d6a24bd2d5441d4de09f254ca1c97a4d3644d1aad08a85317544379f69b22a8d56a940555691e877d9321330d8ba549f83ea554334c8d8982553247c6e1e434f9839471970f1a64ae7646c1c41e4a24b47a186f46c4d262573b0a19268d9584ccada70746c2552669a1b139788f99c529573ea8c3e9ec1f5461ea8d12a7f3dad40fe957a8c0a549ac342352af543a6424b0f4d887a26a1434f54c9be4641cb5069368fa9511a9ac34f51033187d2049198c933fa5ea30873d51a8f8bc1416d212359a16b0311f17829178a8486073d8e81ed1ac75c827b1145cfb0527ab5091a573d82a652a26cc710e95568b5083c55f6c70da5aa3b178c9521495451b070931ce0e2b4994daa29aa544c896c8d9683aa5eaff (by decide +kernel))
       (chk 9 5 3 3 5 16 0x02272f0832260e2bc894991337c5c26e0e44d074a86f44a1c62821d2597c4c4ae5f0f7e8fd4b54f25b25839ec21f1d9792d47411fa786530a550efd988498f63c9949b41d210a0c1c837ea564a990fd2f87ea553218a874bc3c98a98a5a7f8b8b79fdf60fb968f29592a8c45c45d233fbee8644e5e2646f28e1be1e9320e08baecc6272f21e37a27177e8fd3ee5a1668b29c9928646c5d558e94b26c6f0aa3288f994819bdfa910ba24d1790a8443a4648d8a07f83a1d367992ab44653181a5e0df0341d2f9590334e36998931078bde45b107a0a2e22e66878994131c4694b69a9e8b2d42f92a5390629c9520d0547e0629d4189bf440c939595589921838a762845b1e33113d8b4cad131a689cbd0708dc764212f90c74fd4480f4c26520d2b3112a255a622c18cd396a563621e45e96957e89ad4d1d54bd44853654897d4e3a136a99ac053218c137074be2a8ea26d34640c59098c8fcbe664764644496c651d3f626c7113484fe4386324c47642d323b1345c5c8e8a0bf59a21d1d89c0c8aa3a11499a1c21c8945c4dfaf92728aa22505154d8a0c847da2f156986129e9ca52651298bb4c30a5dfa955692d11196b149b07d4d899898279f4679986307da0a1c8d266677db1c4d50619d6a484633e9114bdf6a90ce4c9157dbe405b89cb696069a09d4f919df60d72d12d46a6a8cce64612a2a6967f20415cea40a1d07171214bd8a8e80ecfb4946880d2536484a8c5d2f4452a22315475f2409e49891f3e8838b93b918f518a899f499a88f303123a984d647535492326afb8b94f81c6d46ff (by decide +kernel))
      )
     )
    )
   )
   (br 121
    (br 131
     (br 146
      (chk 8 3 3 2 5 15 0x0650f668852d667d32ca13469ecd1925254b3108756932162b352c4c44e5a1672d6a91330c9f09fa43115cd356a4c5294ec1f8f932cb54d29a32ae54a2655aa9163a78cd4c67e3e4cf14a9f9da2615a52a6266cfd2f7d8ad3345a95a66d3c9fa4313878afcb54543c116b54fc0c29ebef991a6c3458631c8729a54653170f653c0d4a2b5454f5f24ecc30cd40ca44a4818ba06a515a9ebe54213d3367e8b93f829f29f5a8a9152af0499f62698c5c29a8f2ebe50364b144a56a51491a973ba6861c0d219e8c514a276b332b565a48d1124c23cf2b925e9091353a9452a2e90abd5b1918a5c84fd171f55ed5a28c9136d59885158aaf29aa752931136991724855ea52c55ad3 (by decide +kernel))
      (br 130
       (chk 7 3 3 2 5 14 0x0516872147ca4c8c63c4c406429d94d20250c85fe27af9898a166b2c25d4b48c2f6833b579296682a54f234b4a4cfe26b318643d2313d87cbe263fd332d4c316da0a5f139fb149fa5e2ce3e919414cc999455ad34506ce50a8651533b6a344fe66cd90a7ab90506da5ebfc5eb0c0ff4f9433fb088d4cb36423fc4cb3652133298993350d2991847a8c2ea7c5091e9915990b0c4bc4e5a0ff2851a66c869ad1 (by decide +kernel))
       (br 138
        (chk 8 3 2 3 4 18 0x00fa7923442d16972bc98a9ca089dd8d0f948a50e2bd29ead98845c4e5ab30ff10b99ac51345822e9f1330e5ac70365483ed31a5885b1d4a4d8a957a5431d1a5acbc7da1c46c4c89cf58a22643a2c80aaa9914d7fa2606b0b4b94f3ed1f4bd5ebd14d7fa26c71017fad55a2b32908f57cec1fc2b5f695ac8fb52a7b3113125a7b135989ec44b12daa695aa55ccfc3ee7e97a8216653dac0ee7ea5bec85d055e58c535f63ed7250cfc1f6b92869aa3ccc55667292672f05cab5a7417f84bc048892f4fd4ab92858615a57e7a5cd062614e952b45ed645eb245e95a9eb56632114994a5e6b69640412e5890e8b29e92ad28496a82c57f897b144069a96a85861165f48db697aa7284b315952a82ad9894d090d356b11010a5f4d444cea5146b114e58ab57317 (by decide +kernel))
        (chk 9 4 3 2 5 16 0x01664fc5c5992f4b8c54fc8c2cd3f989a2579722c55b21059c5e9b01242236da45c7d2d58a56c44262b34a88b93648616a52655a48d8a68ca4a593ba288bb4c971f25ecbd4b20246b3445a7f130cd4ce2ea4d3662234b144c4be624fd1757a26ad1662552e54646cd29230d319796229291ab59b4d948b505e96a9766acc5ea9c98a7e22caf34e2e06145a3452b4d4e22d6aad504438a92d59625c4fc5d41598b3aaaff334564c33156d3642d524604ad16469f98689be662247454fcb39494b4ce32818515335694eff30ca0a7f130c3bacc6421f6b31aaad2345ec04baa7e2869540e471109f1119fa469baf84bd7c33d6a98d354748e872128729668b3064a3479539455799a29d3f89986f91195e911669235c90f61c0d8b3d0f9267214f84fa2e952c566254995089927da211ecd27d1315e8584ba553680807e968f12a97899134ee32b35e9493e432c85170973a83dc2d174aa644793d4654945d2f4ed5e48c9b898a6d2425c7f4dc84a6c5dfebd568a79f6a892112e9545e163ed36ad1365250b8b89b7dacc80a32117216793e1332f9433fc2c69a667b4bd5abd52848d3e57be49ea628cc8418e57c8d194fc7fa832113713459132529897b91be46694b214c84c63f3f7d8a795f45046a2ccd3591f4923e3b99b3144e2ead066bee3e12f8f2a22bd1749918975064228b494c62e4c53b8c894a7ea0a2d1789acdaa2b29e98666c449899b1f0acd3cfa688529f48f1316fa5a5e09fac9c58629650a55fe1c66227d3166821c465788d23c8723d2c2bd672389c5d8b2d (by decide +kernel))
       )
      )
     )
     (br 139
      (br 137
       (chk 8 4 2 3 6 15 0x02f6fb9f9fc0ac97b519cd2f2e24a3170a6f5841fd9a4cb467e47129ad9253787f9692d4967e2534514a9187f5be7f2d7d8b112d32a4a8715743916345326f59d3d2f0951ab19405665c81be9e87234bd628fb1bc1126f3e96c4cacc3c862c967e3165a8756a3c66847968a795ba0cfd313583a9fa6aa7e6b43896cfd1eff12323c1dd4a919f2fb568f94fc5588d7ca3d8a53cad3549cbf43ecfb2d49519475662c572af1666882c55b456688fce52f1a32d7e87fb44b98e87e8fd23602ad2e54a5aa5cb697a56957234ce4055e16fae8918a75757ce52f7e8629ab5d16f7c8a8d2e82fd2227cab64a2de4beae6f14a5696a972ae45aac92d2e3aa7 (by decide +kernel))
       (br 89
        (chk 7 3 2 1 6 14 0x029efb4646a9f2a7095a790e9f028aad928a598862cb5354c69ec77d86f24ad18f88f27e02cd092a95354459a1f34f14f21e9653d2ac52424ac942294f85ab4a4a4acd7d889564449fa3149cb54fdb095b454d6023546a87da22955e95b4b12d5e95b218cabc6288a9fa9f42d4a58ae43369e5e93258d4329caf19a8ca7e031d (by decide +kernel))
        (chk 9 4 2 3 5 20 0x08e9721448925d5f0112e98c64a89319f91604d23a9ead15a5fc8e28a62cb4a2a5b311a250a6335a786a933314d51e162ad92b34519fa19a8f25d42c36395914b25aa31132f4958a3f51549542c34f94f26a5aa7ca08225194aa7c35a1ccd9a9199494b3348929e7109f21e9e8ca565ac526ad118fa7a32988a94653143ab4a3a5c4c55a8f7f8ff044d3e9292b34a5a5e3344f8ae95a78a592b453342259a2f52a44529494baa53e5233bb148f08d3e52fad915809194b52a5164aad5784bd8a4b91e4bc919874f7e99b35282909864653e92c4421d8e4fd4f4fa5e59cfd4ba9492ac572fb18b6296321c0de9e439dc42d234aa8a9a9fa92b459a334f925e3a234cd22325246fd22220c54858cd68a2a9f92f1d5c88ea94ad091b34ad2628746a3a2f51d4fb44a2aea24363ada5a0d75b4b90efb22a81a668f7f84f92f4fcfec50dead15b5652f0b1a1667529f2cd62892bec52c0452b351d569dc22a44aad8a4b8992348756a3c23444b14ee58ae55f1f12f242ada283fd2a2250e51a9b35173234be9e48d354852f145619dc5362a7ea5e535fe8914ba1ab5f650c7dd6d15283232462be2a2eb1551a42ff08d4f8ad52ae63e4d4909731f68901242bd2021f2a6a6a87a965e3fd4690b5453cad2f602112a52f4a0ab5f715988a51fe9528d2f04494b45619fed50ff2bd1a0cea56286abfc90a5ca55ecd45e8a6cbcc56acc63225ea53542952afd0a53e8a5a7b0c52ae490a9a1f6d514da7b14fb3113223f2f4454a315f2ad9293149425e5e1fcaf90853e2a6b51c063aa7 (by decide +kernel))
       )
      )
      (br 137
       (br 127
        (chk 7 3 2 2 4 13 0x0972627da9c82a8a415419186aa24ad988ad9491529f2315255d8a56d052f969192a5310d538a9c8aa32919392734f8ea62b92824a69e8cb14558e26150eadaeb1cb6a5a8e896a1d5a5e92e2b48a8fb4465a97a62c563cfc4b8ad5388a97a45aae9721ca74d88715ac714b51d16a7548bd0cbbcb552d8cc8446a528287f22e3a498c725290a2c90cfd2e4148b5392927f0514e56a650ed1 (by decide +kernel))
        (chk 9 5 3 3 5 17 0x03445aacca52f44d83b93767a1a32416a246495599e4589f28e97a11a4ddd45cc764216b1d415a28b1f616b1d415a33f0ad4f5f22427ea2d965c91925455ae4fb27e51e424a54b253b8ad15a9ea928cacc7dbe521438991298abecb915a4aa32b34b862cfc2353d2e4de55d5ca0892cfcab7d9727712a59a5c172a99f89eb15f21f28f568f93b86f25caba8e3b1ed66878fabc5456aa78a8923b3d6e729e923a1843ace13d4391b7b628eef90e243b448ac8437929b7aceae0c3e4cdeb38d87b1394c456c8d8abd14718b239e9414144dcf4a594a3a08745b5421e7ac5254a598be462a528e8a196699829671dc8b2ce4ad10ab5a94a26cb32bc2955a8b8aa4a6ac861e07cb14b93441a2bda49deaf7b07ea5f162aa8ece545b7d9c529f62ae790864dd9c659ddf23143cd9c7768c3c2f462a62c921ca57c9a28b97a9c1dd1a2832509ca1e8f311a33b7e9395048acc52914b2562892d1d3b4763223492b15193c97914aaccc5412aa52c7468c1458a3aa0c96a25042a46aac94aad0a96a92d5459a14a4791315222aca832d165506db21054d1edb250ee37c8d5a10b52c5491c9542fb0ad8a8a92363a4760a2a64ab925a5163a92885a84b382b44a09a2282fb2348f1f65a17c2f4ab2f9c452acc8791a222a4ad24cab4447ca964ac59f814f517c87cd1539b795d272a8aaf3129e5ed8a6895af9c3847a2e2a6f216a18d1131808fa9da2dfa8287cb445b8ea2a972de4e54528268d5cee0a26f0a5a8dec294c9a892c8b53c8c8c9190a5aeae4d111ec5458a4c14ad2f4a5316a30f14a9186898b5b0ef23a4cb449505475726888f62cfe5ec7 (by decide +kernel))
       )
       (br 127
        (chk 9 4 3 2 5 15 0x0d11234f53fabc044c49a93546d6d7a48c1ee469aa7c9ac0c1166a4d5a35b6294b29b1d4bc0a99ae1e972313f1b80a9c21ca5a9cc79193b4bc4bd4e5acd4c78a94f26c35a9c9ab1c1ad4f2f8e94f09f2c495a7b1cd10b1a3ad4485aaa78cb2c4d52119a94cfc4dcbe1e30e4d4c59fc564611598cfcbd3468e4fd2f2a215a4d97b154466697a477717b474b89fb15291422355a62c5421c8b8a854cfe430f14228d8a56c8c1aa8b21e96354b191a5b196393d4c48ab1c518ada369612a715e8255167127e7b351196a8a5a73199acbc5164652a6259caf16757d41b1c8cb1cce2b2153bec2bc8f26ece234fd1361d65ac543831aa2d5538b7a249b18a65d5c4a919ae9fa8ea0a1c43703899e2a7ea3b63b3a9c3ed72974f87dae4a0a8e43b2c8c8634b952ad0fb3189aa67154c55259d3d4fa9e4213d255219a9492433580a9ca3897a626327d3553b157a11eb393c28b2382846c15fa9909782b3c0c77b4b8a2a626353af43794e415774b84be033528aa494ea8c14b3a333d5064698a7c25e66c8d314f97b26a9f4f52e1e53d4154f1d68848d969f06f2ad1f470ad4656791a622634168a1c9aa828e91d28b634cd4f919054d54aa720a29e3a4da5e071f (by decide +kernel))
        (br 99
         (chk 7 4 2 2 5 12 0x0b340c53a3a59c3ca8a424760a8a8cd87b2c0a787a958a045ac61eb965c642871d23b23598ad0a6c751548e9ea70cd21d3e56932cb97c045ca328887eae4cd91843b1e58ae4118caa097a4c44b6628910ead8a856a96530b0d23895b2314f5caaa92c467e09724246a2c9f1665c8ad9fa1c7952cc43c93f90a4ac312e26b3f92b361efb (by decide +kernel))
         (chk 9 5 3 3 7 16 0x032c0fb4165844d049948d6757088d3cfa3e56792827e7e2b4df4124325809dc7c8549f2c527eb93b8222634067e7d264809326f5992116f9dbe596870b99e92a568bd2b495808ad0b343c05329723211e259673f4bc2ce6a9488a8ee7f67439774fd2f1563790e97b352efb1434791d11a8e91eb5087b3c963e2aeb3a1c59e4a7710e3bc7d662631509785b340cd98c2e7e216cdb3919a3acc9789abf4ba22a66cd51a5893525e2219b3f4bc66d9c8aa5e42b97d91b4642e66b1f11f26e5f1d08d25e6a9504bbed864d92abd123a191d8fa4b05047d2f1d23e92c1572b56891f3ed192764ac9447cb1469115a8235a299c7e0ab94c45aa4a8c84fa5e3f1d65b3c32e3208f4a89f668cd98c7c26aaf0af1e4959aa7d2129f4792b2c2363a3343ed3c175723892b67465254fb44a78733368efb3b847cd411b3d0facd4c53e9dc7ca38af53d9a3358a2a490a6a9f22ca7962b32957256bec5a890a0a7ec7d1913298c953ed1438a89e4af262abc649a89aa7ecd1fb3127e4d4f31d8fb44a3a62a893d242cd10e456ef319f9163355efb4bc3c474c3688c32545366a4aa425e9aa52cc51d8c84f845d1d0e2b4f214a9590cc5f64a52f1017e97b351666a8fb4455a5ec85050929f2ad2427cb5532354c54f89f3446abe4405ab214688d3559212f7d9c48ab2497c857a1f3671f72f206870fd22a9aa1eb2b313580c854b3109aa7a88a429f4687b0679acbc59a03215288d4060ab909f2f65e6589927cb5414bd68837996710be494b54da9f23819f22f56652c763ea7 (by decide +kernel))
        )
       )
      )
     )
    )
    (br 103
     (br 101
      (chk 8 4 3 3 5 14 0x0254d5123649fa6ac1c3f4b585846a1a7d90d4d616955893547c458823ca770d0ea9a85360ea992a1ab5888b52db2b21a95ccc4be1a8fc0c8396a8fc2e0ab913211bacbf52fa7886cac1a2837ecec3f54592c8c3e5074f12b2428392932d5121a7a360e046c7e8afd7dabc4351991921243198184dccc9089b95ca443a764d86492a51c0c5892b0d7ec8e0e1a33313b68ca468a66a7c8c99cae1640c2c55f83c8c2bd2f0b87bd48c92e8f847d4f1ba3411a9f2668ef506d3e9524ba46071d027b192fea64f5f71b4ec12a5ad4e3654e761312e52b2134647573387aa64fb11ba3a2c7dbe4232834a9364cb450e1168751ca3c646889943c7e061055494303959052364584abd42be8ba7b564721049a62a96a96af910bb188d345263464696cae0eff (by decide +kernel))
      (br 125
       (chk 9 4 3 3 6 18 0x0048d928883fcad02b34a92246942cd0ff4a8c34f94246ad44ad2948ccd4c485a5291a6d66bd1212bd424d89b64bd4579150fa85abc9b20e41e62b35e820ce2c35a84a92590c5441c5742e62b3528254a6710958baac2728b90883c867a25f35869354a94d4d49a9263fc5e4aa16692326b1712a58a061432d236426896350e4628aa791721345fe40d4b8b896c34a294f94a5ab7c5c4acad4b85c1dea99262838a2a9f3552d398f833a97539682957f419722659a4a8b3588b39ec1c5cd1e462e44e5665e8b311ab9122f59aa54b104b33532bf8b84662f1f4b5334d53d8884c4fa5e9ea59d4b0cb534a962b3262bf948cd14d8ba2238ae40712a5724d9228d9a83bb0caf5eb465efd0359153caf4ab0d658a8586236b315612b408816191b352c54259c5c5587c8d29526d1959c459a19a7ec5c256a2974754a92f2566966c4412b3acd52545d9a26a8abf52ab15c91947c8fbf48d2062c657071334a417d632b47e0e9fc2c4694f8591540e86a58c1a97354a5fa27c7330e4b177a81cd9a43c6c336565ec1c5e935669eb177fa3c94818e9529a961691863cad238384c8a39114d62e85a549955b34588990e6b18b8994fbd48b869c5d62ff5f90748c948fd4d54b4aa9453d124c4ca106a520463063329027f22285a1d2a08f408ee43c7d1b48c4ae2292a47074d90f28b1149b3407f20e2e3c92d4c52983a5483a1d4a4a44fc5d3523e9593f85a2e9548d622168741d174cbd566d5 (by decide +kernel))
       (br 127
        (chk 8 3 2 4 5 13 0x020a91899c14b51c642107051c482a3e2e15247c16570710345c50936c78f8c79588fa472b099a85a630c22da7334dc842523fa86a31783bd435642334fd1625ab56069584a96ad528e2e0b14ac0c3e89b4a946d57a85ab56022d46996a292aaa7a95152b533667210356931b96847a2ca31a68324e669d8d598c5c419272b83afc2fd6a82815e4bd5e468d882c0ca9478874dc7c054cccf634c14f94aafdfa132f53f411e5d94c160ed1 (by decide +kernel))
        (br 135
         (chk 7 3 2 3 5 11 0x00996a9fab31352771f7eb444c9aa4c5fa8eafc2644cacd17a19354c57e2663e13225698a94998bacdaaf51726892b13b22ef56a8874cd0c6890e928344f2c7959ed663d49735459a663e2544aa2c7aa644953d4d5ea8eb546a9ea95ced7f032662e49b61899986f916668ca44c9ab239883cb34b903fc6d51c3acc22abd57b46760af469ab2b30e264d5162a5bf51657c8deb07 (by decide +kernel))
         (br 131
          (br 92
           (chk 7 5 2 2 5 13 0x04352107ea1b59479744187aa4a5d47c5d2315e48533548549ed425151b3f4d32966995333a388d3f447c5c4e6570d4848b9333dbd5265142968dcb52b47c5c4e52146b0c958d12a69a45dfa9c93990cceb212b1791c141e48f4f8714d88742c4852b998f21f4b3419ed2a3352b19b03117210a93ac356b11013eb34ad652f8b891d160aa5 (by decide +kernel))
           (chk 9 4 3 3 5 17 0x09ea55030a569c843b89969845c86862b74386c8c518fea584ad64b148499d2d23a1c5c46a470508382a5220cb892b2b1866994f265070dac895529332f32b91c2c9285a55f4aca50b1864ac8e560d399ca4b793e99c8e4234cb78990aba7d336399c8e1a9b042d4b3169894cc506868a5c2dea4c53909998c349cc84a58cd9089dabd32f94445091b4ee92264f590ca414a652f5aa354e20a53d692a312a7113d4c529a4b54fa1aa7ac84399eabfc353323a7848e32fd4552d14b858a587e56918419fa8aa5a86a5676af22a6acc496a32194a1a8c51c64fd1c646cd27681a560a3529332d4ae9625a94bf646f58b8f914745d9b1b08fb1ad69ca368bc0c25b49af8256be9bb19497a866c5d49a2965356623353186c8c94a4607c0fbd52357891a6d9b2b2da08ba4a5ab39f35f4d9650b181ca4f97e89529494d25178ccee4a1ec1aa86d4646959fc48e1a27e630b17a2562319262a891b5195214580c852b5261633521236a38ca94a88a5a1b1f48d2b85bd56ab31aa40c95c944653f172362331142d3e20695c464a1fc46d46811fa9f8ba54408f9167114a90b4fad426d0b24b0540a847ca66446064cc8909fb5a67312864216af908fa4295d852b114be1a40d0d4864a2550d4962e9966810f1f4ee064ce4329131a19319d84abf6671704f1fe2f0b7aafc24d7a132bd9189194b48cf241af67620220d430510b57c8e0714f9de4641af58625a98c5d2b087aca97230b0c8d46286968d08f858fa13249a46a3242a146ca44cd1a4a44ad66165248d91c15ead1 (by decide +kernel))
          )
          (chk 9 4 2 2 5 17 0x023b4347831cd4d38fc949f8a313dabcfe3a58d6750e2e2c44a847cce43b4d4a254a58bb543fa3ea311f494ce43a6492a868ea4653ca79019dc8d438bbf5ea04ad1e22cd1467ac761ab30e2474828fb254cc469ea418e3178f87a96b1d24a469eb05479852c53f4bc12ab1a7acc20cee6392e2d4b12551f2b88ae445dea3d60a43a5e172929471d21c929faf58f8b52f5664947aa6656d113e3284abf443c348b8ea1bd358e89f2d49145e231966858c94aba2f111174f92afd5c84cc740cf578ec941f43e9dc972585aca50f1f0994d4969d82659b356a9352524b7ec5deabf11d23b3f06acfe636b4c833b551b14a8ecfd6a1fa892bc44b3447d131d0cd44cc4255ab194ae2e0a366a1cc70b588cfd1786895e449a9fa9c99359d3b52d0e992d44ad1607f3ed3d2a21d333f1624c852a0d2a25444823a0d2aa51064aa65ab1712e63a84639668fa6dea43486d5ca1c5c1052c6868f8b8475354151f172963efd047a2d2a11f575ac45721ea8ec7c14b47d0e2e8fc6c549565984da8d050989dd5691a563efd14347e9629e98a6e4695cbda21037aa64b509ac0d0e2652ea5bf51b444668b94b90d8c89b0b5b3c644a84a9328759bd5aa8dcfc4650166858bf48cc45732f0d50fea32659a2973526a9692c4a93b589354cb55ea1fa8f5cc5d7f0b (by decide +kernel))
         )
        )
       )
      )
     )
     (br 105
      (br 139
       (chk 9 4 3 3 5 18 0x00714bc9ec318682ae45298a8295b1347c8988cb55668da5e0cf573551b3b9574bcab8f838932bd1aa43925618a5a1e26c50996a96917a52d2c5ec8d0e2f495294a7b5626b30c561962a124cb98389544c6197a4a892b0c93839c444d7a808f944ca192a65f642c91c1c9356abc41e0a25c2867291a346f2ae264a84be1ac3043c346d649027c8874551afd254e20fafb11a4abf480a4a8fa07054753210e61cc497c4c9191a4392353d862572f98894a5e98a1d2589c1d1d6a90756a9c8c8a10c2c523ab97e8b98895a2f41ad050e3134b8a52548d43926c50e2b916214a6357ab60e1a29722a4ba0c9192f078f896b149917a254bd44cb14bab45292ed5237357dbfc8184a8ee61bf4a5a5ed57d9031fa132a7dadf6af4c51d59846d2f224a57db0d1d53a7c2c52a040c4d354c50e7fa5453a4448a7c4fa323fd2ab12268e8ff2be0244c488faff98a65aa1164abfc24d72899aa22c957fac55abf (by decide +kernel))
       (br 131
        (chk 9 5 3 3 5 18 0x0b90bf415aaf50d1958d57aabc9282e235114950e126bd7d93d3ee564845bd4ec924ca5989335c8d560c29d6762a7e45be5031169faf4d10f958838ab57a2eec5649ee272f25ea09014ad327d85ea2c993e458afc3ba5c479926a95c2fc99a3e8e4fe5e11ebd354ae7d25e5053268abc28e88accd15e91958a1e261d4930934aa1c99a27055c896a52a4acd2b08f549664cb25ea2e4a10fe43a54b147c17a7ba79f608789acd3295abd4b0b08b1ac773d8a52c50e2427b2928724297835b250f4f1f295a64435223e9323e50d43c94264f61324abe68ad1578468923d4e24cb254f23123af90e58862a9438ae47ca867e09b45ae4a13465e3e450ca481a942f9327c89ebe5aa2660b3f11a4460668a1b2f538a91524092e469c48921c6b125489dc469f286a9c13f3dc152962882a457a20a7d4cb444c9f2a15791125e29e0ad10a162be47ca223148d4be0b0d2269f9a22caf51ec30a1619f61ec315aafb22d0e4c95a31445b551e30c1ed964da64fb1f64ca1cbf10e0b99f9ecf535431cf6822ce9f9f53153d41285320fa9724cc78e26a8713093287998a5325f695099529ea828ad6a8cb2e50e4cc9920a4cac57e8b9083ed5e710549c49b4392e3f91f3f1f624333136fb24c7d98d2e3ec9347ab57a3d4fd15f051221faaaa8aa4cbd2925f234e55ebd68895354a52f44c5fa2672144d239eb15f2ff (by decide +kernel))
        (chk 9 4 2 3 6 16 0x05c8811ee261729756ac47d885be50389b54099a38deb312b2307ad068e68956244de7706f3e8bd4c9f6972472f1237e85eacd329792365a7e1608ec0d3b6aa7c4a81dd674725daa4fc2d7e04760a9f2ad930353c7c8c8549f25697a8f8987132c689422f55a8f7d890b54f944d7e0d14fa068f24264a323563e3260a58b2c57c4c1427914a7ca2a9532d3e89bec80897a7c2ae628f8f88f1aa7a8f53c92a8fa7d052c5960cb7ca3e2757081a64f92424fd1daa267213e562bf3390361c61b450104848323e66c55e87aa827d266061ac8f18c4f5faab6893f1f09f90a067c962bf07aa2cbd3452f568bf156d123e98c0c68af5fa27ef940cbf13f81ae6231322225ebd2c55a2332f17b1f6abed2e34427eaf011520a99fb547cbf44ce7f11629115c89b459322f49968c4c2028ca7daa58afc649362067d3453e1aa4edea9f4c83e52a8b46562cb08999c8997f2f6a9150c597963476584fcb69f4793f8dbed0eff (by decide +kernel))
       )
      )
      (br 101
       (br 127
        (chk 9 4 3 3 5 20 0x011f43a632368a546885193591a5b1f07991c1d2acd08da8d237db145492a1f53e1ed2b24c7da26458af46e56571469fa3882c4d2319a455233354622a8d569f42328d56a2c4b6628989f28e029921e4c62618e3e4b54d4648ca7296d8e46fb6388cab4459f64c521455322655249b1c254f948682af07d92b4ca36469f8383e6a72b16a1aca3468a33780fd8d2344cf61547c99a5192a4755d90c8c2567290a972b43c5192a4ad1b1b31d7c2fcf619b2b08d61c4fb34c71ba9862c84cd918f9205474d1399191327a2ce8ba5a8b23958b52a49590c143188ed4e5633457a564654d23909464ae264d49a837cc5f35323e98cae369953898a2a4c6429911580a0e8ca2c7cad454cb1b1c9f0c6a38fbec3ed317c81f2a3a3bed8f0b056a8e53d4c51ea649946fb41df228d3f1b27a2328b98a2a4f42568b214bd3146c8b7c8458cc3ca5a4ca8d8f134388ecad1b4643a90e4c84ccf63ef90994658f2381b5440932468408fb0fb074c51218c8746b153e18b3d4541254e4f90f6346c4ccb52a3ed134581e505a98f515262c151d3f646262a9898f54a491c152aa704cd04a69fa82a9d520c5a59fb414f96b079594512d10f3d46b543f62628c91a7df618c9ea9a9591348d0e8d53b143ee8a21c43bec8b9ea5a9523ab57c84fb149594f91bd451c877acc606c916189a3e7da3246cfb4666a141859171347d190a942e5a9abed8e27d192ce898b0acf038fa32870a156a922663e8cb1c1aa96d8d8efb91845a3e42df6ad7c84ee52f515f42ece1134697f5f46516548a7c4d2f48d8e354f53353f2110616d82a54ad13ef51292b4b22b6f2aabf6824f56b2b0877ebe60eb1 (by decide +kernel))
        (chk 9 5 2 3 6 15 0x021c48d5e9f1632265fb550e4fc2c7c92e4f87aa624f9e4af85c3c5c9478992e10d49d1c9727e1e2268727d4e48c9f57cbc2559a8e91d6493119a8ea4a58858d9a9f6ac8c13f2366a3a98c2c62a4a23f231254fc75136a92323b254ac91c351358cbd8e0cd7cc2c12a9f0b13f93713475f24752e98cbd7e122c923e47d193d69e4c51d97a7c63aea314aeaeb35a78a7abe9f4d8324b9a79369713ea7458b9a8c8c5c84acfac92c5ea2021de9ecd1239aa32f54c4f30b87c0c54a262bcf5918fd2be97b1d262bd0e266a125449a46f54f92125c4ce0a9f40c9498e10f4958e5f92e9395cec486664992b21e2627d1381cbc24295b3495bd54e4892e4ac8cc855e29acd2cc3d531a087d92cad031ea669195784dd3d33214fc8daa14e5a96658b344968e28562af2272f22657892abcb39d8af58a1c254c59189e86d1d52289122d10a722d1ac514e21da2484874ca559a24afd3144688d336372357a7c2c626937c8ad2cc7db1c1ec8712a9356afc2cc874cabc1fc7aa4d7e4394f21c993ed5eb117e7da465790d13b86a56797a99a2bc4c532255a2cd315f29f85881a1c1f5aa9f434498994fc2c2a50d13f2b8284e5fb03026d4dafc953f2b12d7ec364653c9d85f4ee1a95a7cbf85bd424e1e4692a96a5e4bd4e42c9321d7f130fd9187b2661624a398a97cb14266568d1530d9d87942d2f0f99da5e8789abd9307 (by decide +kernel))
       )
       (br 125
        (br 95
         (chk 9 4 2 2 6 20 0x012afd0957a93f45626ad13f89cbca1a668ba3e24e53071fa262f53360e434fd12a536630704f9f5672520e2551e12cab4c946cd062a4d1223c9959a0eaf24a519fb138b862c4ccd88b2416b0747e1697810f43051a2459a7e719ad8e4a80a3210f35464999683fa329aa1c96a66631725e9313533f3136aac47e624c65a8b8878c84396b199ac2d9a314ab2369684fc0d439f821f129528c9f2656621d251672d4c5438389f206a1a1d2f17156518951314d52a9959815d2ab328e2f0b7a8ab0ab2665a9892d8fc2d2f023f133f2ce4a948a4cfe622265b1789b546aa1a1469510343d1b23693979318582b50e4c92b318bb544b52b8b8a191f3f879114b63e18b178daad9a12e354c54350f2f23e97c2c2c55aa28b186c5c43c6723d1b439456690f86a4a113254362eab89844e1a95156cd2b55ef91f249a2e336222247a99b1b4bd320cd99b247aac60e19ac90f96299aab5189ec551947d0f46c19ca39a8a4a44b1255132665a2652d98b1c47e7a17495988a396be4a089fa99073190725d272b031cd4e689947176a87ca2641d2f31a1c7ca4c24315859f28daac85ac55aff (by decide +kernel))
         (br 99
          (br 127
           (chk 8 4 2 4 5 16 0x042c4650b44d4af51190b3c8e328fa56a766a2698a663344d94d3315a9cc4efe4ac569363392b2d4c6d6d51136293247c3c94e29ec67306294eff3311f33a0c9fa5b1356973110a5b14f2083a7c5d1f26c8fab5132565a5d444d5b2d9893112d62d3e4629b4b44e662b4a7a46cd22699bd42f898d3e2e8fa2691cb67226622e456db4f44e5ac50a59699ab90f25351596ab622a30c54f94e26c8fa7c7307aa6c38b16426698e661528c98c54aa3334185e9624b59b3f16266cad8611966d145698b2d919293154b12d31c7d2310b2da6327cc59684fcb51f338cda8ccd4707 (by decide +kernel))
           (chk 9 4 3 3 7 17 0x0bd09959c2c4cb0c2ac6f859862226a9e6d615af905997c6f1867f5adab0b0f2559864fc467e085bd513a3aac98a7e3e58c378fe58d3f7f04fd8ce659d3cc303fd4d47b786fa7837ab4378ab62b567f138b94c11d4f669034389aa634f15629d2161dbcfe4f8a78c1d3eff6f8988bb34ac9174ad236690b262bfc5d2389b549295644d2321daa21cbd2264396cdead24a8c85f29e2661973119f89fac687226b59151fe2e44d158895f21df2ab48c2736d6a97ab19570b2467ca229f8f99c61abe5394f81822ead6ac4c08e26ab18c870cd92889a9daac31255388cc2c14a9b25616f51139185633586a76a97e7e27e61c4455858dfca761916a790f17098aac87398d561c2e1f430e65385b0598638f6acb479a78b91aaf54f8c909e2468343c5c89a622b646649138b88aab6224b4af97df2ab0b99185c97ec64c4f9a5898d8d570b1729f8fa8c4d5aa7ea4a1cdea5c8d53f43e49725898166fd58946f528e15ad59fc4e163f40673f89855066671cc4b59b54bd3e4a194b17b313e63e1e61e2b46aa22b32f67f0b438f54f8791fa6ac5c53cfc1133540e2e7cc948c9125cc45868f1638fa7e1aa519cd030bd35663234453e26c9f9fca30b152ce65fd4b51a7e162c681a3c5c95f5bd1e87d0c87cac495f22e62227e2e26c4ca7c8f85cfc32a825e9254fc8d8707 (by decide +kernel))
          )
          (chk 9 5 3 3 7 19 0x03f5153d48d89aa9e9cc6c9a88938cb5461f31b4e6422b2a7d34a7d6d3f97851a242da964ac50b5a78971ac89528a57eae47a9357ea8423572928b5509ea8f0cd44daa1ab3f24a6a9fa6710e90c6cfe21d211ea674f84bb548dcad1919a86a265e46c48cb2a5dbc355132f518bd4ac66a251913ef547a9c48ece1621f93677b1879818968998697b0b4441c53658ca458c5e7e2b6c5344b997917111a3c0c4852528f0d7c9592244acaa4cc344aec34788890d862e1514cd14ada731710ed597cfd4e17a790bd38a352f2b69fa5e4bd232731b09fa5e8db0cb42f97a7cc84e2c54948594a7ca840898ba8d4a2d4a388ae427f6121e7a166421ab3f978f2a71214b525a694f06707ebeb3a9f3d48646495234ae228594f2325ae2285cfe5e9b4f82057aa72e4a112b85a227ca6c19a92a05425cac51f071135292e25d353889f344959127aa9d3219ad112ebd3e51e26490af4cd12521a1ac938b90f1122e88af43c92ef94a4e2c50e24c84cd352920cb18b9f2a10813e4bd3885ed8532a7040c5d1166a5e58a3e0eaf12e22e7d20c4f9173f4794ba849b2567a9f2a74c829e873d6966692e4d525979631716af947823d734f888973d51309f46d17989ea4c4f966a26a76a898a5290be4a7c460f0f1422421ae5ac53d53e334f55852e1e4cd152f5539361ea9f19a51e3622b6183b449b0bd8a9ea66a9d3212f4fb1495a5e234f96693f46e26a76a88122f474bc51e2e4bcf24c636a725e4bd2345d079685f8d8c526aa55ca7d4619aa116a29cf59aa2e9f142f911966b448da0e22a8d4d54e4daf51eff (by decide +kernel))
         )
        )
        (br 127
         (br 99
          (br 131
           (chk 8 3 2 3 6 15 0x017947dfa27d8a8889f4689b223513f4889527e9ed0617f6315ba0c8511498bcd8d2d094cfebf21445872b2828aa562832d909219f896afc5163e2e4569334b162bf96a7f6d54852e2ef523e3e9424d91b05172cda887b1023d87b29e96a514d4b57e0fa408c52e9f0a731a968d11a888ce9325a3ca96bd62ccc58e569d8a318a5c94c619469b4b84a93e27ca7330f2509324da4ca3a594d1ab491626a9327ea4c64a8d7f0b00ccd6ad4b8469faad2a4a141853daa5e9f53645d464bd291297ae0d4e15a6abd4a092e50c2d1615a50cb45191b1554445bf5323f47e936a51164cb54bd49894a7ea113211a8354b447e9294cc1f4fd06a71fab961c4c56a3e4654114561b44b97e890931a2ab5aa1368d2e65a01ec336396a42b93460a29c4154a5e9e46aa0b514b58b23 (by decide +kernel))
           (chk 9 3 2 3 5 18 0x0d14040d6a725b1f13f85a3246c4d4af50809bc4650ea58991d1013e916bd4d88aaf54e589195fcbc80840632628872363ead418934bc378872f8531bc8741ab6260ce5a65e45497c4c43c651ac52568990548666f530ca992144dea8b4d917474c79eb4f2a31f0bf8f701669014a94d9798a2a5013160b2b23a829054a90562c8c97c4d4e122a72b52d04c522c526e6685bd44a8954f95a85c0429a5195a2e2b51720d4f19162539264dc4d7ed510b6a8c32b5a21538e9154aa9cbf17a27d7ed5043b552f474614d94d4b51d85ab6029923a918a113635a628d6189b45c4aa9ca2b442c656bf8c86696252d372b1174a481a5656a72fdea40c2349797e4ccc606346a65cd442ac83add8d2d22e539a3238f8a4cbd2b505234c429e7213653a94f948cce11ad14c846be663510a0c3e5613137afca7978ce8b1322f8c591a632d89bf40a791d3c8a8419e64696841c5dfa10e7d13ebf9784baf54f1f628999fabf1fa9ca2b1f266a77a826e3a8fccc978d54d89b0994dcbd398fc8e024a5150baf92333123285ce45cc8c5f98a2fca9218f94c498a6c9da636f0bf979199da62437e88eae4f59cd442f94118a9db55399889daa72f8a8b925ec591cb4919f248cf997a627989a8c25e9fcad4e1134d5f87c973551f253a669fa5ac58984ce6ac54563f11 (by decide +kernel))
          )
          (chk 9 4 3 2 6 15 0x081946c5344ab9ac6a837a56c5344ce22289b14b915ed14ba0c4fa2e4ba263f47aa2f1b12f2f4441fb31445297c8a5992818b8715ec4d8a22c8ba7d7219a6709aa259b1708bbe49766bf43f4a14bcbd0568a3c1bc1bd2380a7e9e202899fac506d81bd4d14ba6c7e9520d6fd44491b5498a464a52b888a92f529978a7cfd034ac9b8dc4d8a2327105e93566cae3699046b350512e25e0b17246a995854cad178986b98bf5a226ab3c8c7922e66a66465174845eb3505958bd89b546682a60b4d0cda6c753d4c65689c6e0219b510de91c6c368cd4c88d7eb4411f0f95a4640e36335fa9f22644dfa8daa5ea40c5ea2f0111a1e57a40c4c1ed1a44a26f551a9c57df25e88368851af49e96d103134f68af93d4b90b2d14b811a7d80a64979c4216712665f4b897038cb51a6b91b144053238a8428d4a28e0a2569729ae48f29a8297a4ca6d3e2a52107c93e44cac8f4b89158646c51399586194a42978a0d8430a0e46d1579392534f1314bac24d9525ecfcafa220d35f908c518a54d8462a0a5ea6e7f2b0629e5a25e9360791f8bd2cd843ca6d073346c2a4fd2f4cda2833a8e9a8283cde425e42c5958990f26699d054fc8d4f07 (by decide +kernel))
         )
         (chk 9 4 3 2 5 14 0x047b0c98afc3f443b55ea8cacc29ef55f85e9f28747d0c3e53130c2256698dbd1e1698ececa8c969e14394dd4c4c9499a4a98d457f130b12e482a6c5c95287256c328f13478b3222435632b3d89da232b1fb3122f250ad3557f1d1f313a18f9266a1a0a8ba47250c5958893e57e2027b1328bd0d2559a26d5444f30f10514ecd95853a942b59a2b5438eb544754a669315fb244ad4f4d91e13647994ad8eaf602246334a35fb243caf4c3868568c35c98aa50c92f63b31087569a224c7162be6272f29e9c94a858f626a92b1440a4ad17c89aaaca52f44cb26623f525131354a089fa9c96ae21c9f29e5e51b3428c9b4be0268c74b991c7c8797e92a224a5257c93e1137ea4af90fd3153ed59793b1f28698a29e7f59b34b918a5ca7e4625c2e52e51932bf29c2e676831925297a9309dafca5192f535a7e2e4449792f170a72e5317e9aa3364a86c8d8707 (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )


theorem solution_aux : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1.H2 :=
  closed_to_case closed_root

end OMA.W315R1H1R1H1R1H1R1H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.W315R1H1R1H1R1H1R1H2.solution_aux
