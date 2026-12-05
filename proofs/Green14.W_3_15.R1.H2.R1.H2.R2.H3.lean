import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H2_R2

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H2.R2.H3`

We prove that no 2-coloring of `{0, ..., 216}` avoiding red 3-term arithmetic progressions
and blue 15-term arithmetic progressions can satisfy `r 108 = true`, `r 122 = true`,
`r i = false` for `108 < i < 122`, `r 107 = false`, and `r 105 = false`, unless some
blue 14-term arithmetic progression ends at `216` (`217` forced blue).

Verification uses 512-bit-lane SIMD unit propagation (`step` / `advance`) with 3 stages
of bit-parallel `2`-AP auto-splitting (`splitLanes`) on collected subtrees, checked by
`decide +kernel`.
-/

namespace OMA.W315Endpoint122H3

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

private lemma closed_to_H3 {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = 122)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < 122) ∨ x.val = 107 ∨ x.val = 105 ∨ x.val = 217)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H2_R2.H3 := by
  intro r hr108 hr122 hmid hr107 hr105 h3 h15
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      have hne217 : a + 2 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hbd' : a + 2 * d < 217 := by omega
      apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hbd'
      intro t
      have ht : t.val ≤ 2 := by omega
      have hct := hap ⟨t.val, by omega⟩ ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | h122
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at h122; subst h122; exact hr122
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | h107 | h105 | h217
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at h107; subst h107; exact hr107
    · dsimp only at h105; subst h105; exact hr105
    · dsimp only at h217; subst h217; simp [c]

private def rootR : Nat := 0x4001000000000000000000000000000
private def rootB : Nat := 0x2000000000000000000000003ffea00000000000000000000000000

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 108 ∨ x.val = 122 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → (108 < x.val ∧ x.val < 122) ∨ x.val = 107 ∨ x.val = 105 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
(br 123 (br 89 (br 103 (br 142 (br 90 
(chk 6 3 3 3 5 11 0x042d0f52c544a18c8c399a0691cbc3265686841a972b93a46544a1296170708691e61216634d0b927f01aea52a4c94215254c4a14361699 (by decide +kernel)) (br 145 
(chk 7 2 2 2 4 12 0x0504fd20e8327e465064fd43252331329243d32618fd232c345a575314a48a164ea26938418a11429cc4d0a24d3a9918bb3a2d6e49459d4b311414954b010c320d0ab17e8aea4a48a655aab216a0a4e4588522c9d5b9fab9 (by decide +kernel)) (br 149 
(chk 7 3 2 2 6 12 0x027486b24ab53c994b4938c994856932838697249d191fd562942fa9e93c649918ea9a1ac9052d050a53d1656894d052d4caad6f4d02db24a129eab4594b8b9332f20250932a88c931ca14a4429428b27464a64b9a0c1c5897251c934ea6a66d8e15a49906c72e5295092714b814042de0642a4eb129693abaa1829272828532cad10a4e94c50a2c45ac423e4e94a655725 (by decide +kernel)) (br 137 
(chk 7 3 2 3 5 14 0x031cb92acb12762e618ab23d334b17e64823d32619634b55cd45ca833330290a82574c95250d3e84e91ebf3249b285322924da45212855661ce440ca1a090b26d3261c1c3d9292e42e6829d0f651ac6324c81b53341132b123d56253412b44d6de94ac57e2dcab4d47b28c99157414a54325 (by decide +kernel)) 
(chk 8 4 2 2 5 16 0x04feb6b74bd2732c1733f49c5b91f4b92a722b47b275971922e45e529aa4e1f61ac90b72e729a5afc5693265892aae50d2d6e32cb72665e58c9993aac96a6a2be8343e7e25a30e97174fc87aa73110a4a5934f7e8cb162479724c94f5f82655a9155adc4a4b941956a5a68c0a9f4909dc9a9f412c453d5b52d6f4d5464e5060e4c452d052e67e55d3c4fe62c30a5245354e929648b7214ab5cd067214f8693a618a7c9cbe5cce5422ad511565f9434b4c45255dadacf0f0156a5b7d3d4ba0c9c93a9e528b7d2e3287893dbca15fcd64b0b2725c808b41a960b03928ae90babb2c294b181a7f2515d2ad8f398c8cb4e52554e4e15dadb2ca0cfd317e8bf4d823aa6cb29f3956cfd0a163962a8c966a26aad993391629a93264b2e1a2732726e4333 (by decide +kernel)))))) (br 130 (br 91 
(chk 7 3 2 3 5 14 0x011649d014850a424494ca3692b45d4f12ba7c2d2345b3522ab28c1cc8548cfa4dac440e822e529859034acfa174a5a2f7d48d1612f95a1691a2d56a507f68842556949292f9066d4289293c106c7aec0c42d8e85404fa45c40d067d86a844948b9183e9173943e1610b1eca645a040ca44c95169155843cfe498814d9123d94c9110342e4a429f5429d (by decide +kernel)) (br 81 
(chk 7 3 2 2 4 12 0x011d1720c2bc83b9c9d391398cccc32507418c94281f6aa64d7cbf93885142a494a7d9c8915049aa84a592c2ca492a192812c5216592f07b5094a7d9c84ed852992c0c4e525938be4d93921aa2a73271fd5323866d0d428a11f6730b0a52e93a3ec64859925284bb9aa72727286cd5072b09127533486b68089b22e0e92850a5e9d26642a6a919c8af26e5723 (by decide +kernel)) 
(chk 8 4 2 3 5 15 0x13927c948fe639a29a9162e5291fd6a24eb52c49122c7f558534dcac26aaecbc5892333055b36ef2b27f398c89ad8cfe244489023ec65214dbec2c6ba93a5a50d2753d5d9cc2c95a4a0a8d264a13f3390beca581d47928922fbb6cad360a542d5486a92c94e525085948839c96b4d95f2b52e16554a532539286b790d496e6a5cae4e09f48a4250a0295a6c2469295a970b49e470702328134ad48905ac9d0b1d5728f558909534e5212be57270e6102851cd2d4790e9cc2d1922d4a1a50f4d4a51923ecfe5787919c8543d6a3ea052a0fa3d90e1f5274ad253fa54a522d6249c45d25299163e81ce4b191632741d1c4944292992a6a45a0519a0927525434653522d6249c8390caca1839d0cfe286734ad3385c3c938811f52741ce53acb (by decide +kernel)))) (br 145 (br 86 
(chk 7 3 3 3 5 14 0x1572449b0a348a565b8b755d2ba590e2549121d9a26692932a1255219c8a1938911f5360a53ee325f8f24ca449b484e729094942419f4928734a90689bed621e4b51fa83485329d0ee4184dc24993982d65b2f3f82641fc999a96f63119cc52a524ca6eae24b130b63fa6e560e6425253f91420c8ab11133386b26ce63ca6522ab (by decide +kernel)) (br 81 
(chk 6 3 2 2 4 12 0x01cc9d04d9063e9168127245a653abf095ac5013e90a5052d948b126c91042cad62754ea84458bea5132848994252d95839a56164588122d29404a57eb2483a329290b465279493ab5 (by decide +kernel)) (br 91 
(chk 7 3 2 4 5 12 0x007e8e7294190e851294890a45a9442916930e62c46994a6c1f46d5286d1f5294283eca522a12125c912049e9a9aa462e455290906384a7a8550844ca539867418d2854c8c5a176745aac2c4693989b859321cd1624aa4c251710a44a648597e8b5582f9365309b589f5429d (by decide +kernel)) 
(chk 8 4 3 3 5 16 0x0a1cac858fe4d9422da7c910b91e49d4da4e4e52b85a944ae1693ac442e52c9055a0c7949c3ca153a1394e99d2a3288322c9ca4e9d0cab924e43d3912b019aaac27502989f641880cd445c8a895597285528832fcaaa2c5b13a4aaac0ce83a0d1305fb44a3254e9025c8831069f245562ac814aa156220cb92944fe8245d0748d8ca1a0f399484662e3e844c839aaad0a9111642a94a1a332964bf4a59565353954c95a4b29192879cc30c9192a5693a26ab0792f895da52d504b592a0e9d8581e4ea85324950ad94b413c8ca4192aa2a0428248d8df61076f879161452f907359ca744c5f664ca4ad9392049192a7a4a4a088f2549e2e2960227491202489626789aadfa1432914a48aad3699 (by decide +kernel))))) (br 148 (br 149 
(chk 7 3 2 2 6 11 0x0832ad0d207135344d543392a28599a4f54d6484954ab75350b55d0456992a68c95356ea1a6b4b2ca52a9a9b1074095a64842ddcaf53ca7ce61620f6d29b0b4342a285a864aad4d859ed2a3c95559abec16592adb034e9451f74b24ab59565a9f703568a1b1703869251412fb1703a6892a9289ab4b715a47a264ab259b19 (by decide +kernel)) (br 156 
(chk 7 3 2 2 5 12 0x0254812963f92b1341c3f9fa9f9354fe161367b2943f936ad27e52a6a569369950bec0fad1a090a4aa425099109acb522a0c4c66a55252264a99a3e93ea140afca78aa90250aa2fb09930e6b2d506261964f89941aae812b61a25efb50642ab27ea7933196b692b4f3ee6a15b031327dcd6261574d6c29509392b0b99a9e899357da861ac9 (by decide +kernel)) (br 100 
(chk 8 3 2 3 6 19 0x0569023ec5c8bc3422e1b3304893283a787d2b69226a83528fd2b53345cb55049919a5694252a825a932265452fdb41fa85bb95e5a8732655b49a190d2bea094b296a2dcd33a7d265e2e6214cda7a972f4a82647f419f4b52b493922952aa40a15970b14b32d278b8286aaa592aad266160fa912b481284a3294b525456b2e321174312a3eb2cb71429986c0c435536582569f0d0fa4ca664ad26170704362f4d2b6323f891858868859fa970b095294ad65c665e296912c465a669fa5ea52b49fa96979625254b51616857e93309599c2e0efb12ab69229e855a9f2796a82a59712b6320fa855b93352d0d1421f53251adc14242cccf65a932ada184ad2465c0e0f13 (by decide +kernel)) (br 79 
(chk 6 2 3 2 5 11 0x05aa32039b8a64815fa4b0b2669b2ce4961681aac204b12962e58e664fe3228e992b65e13542ccc4fdfa4fe6b172a30b4664a4cc5452528666852a347838569fe06fb (by decide +kernel)) 
(chk 8 4 3 2 5 17 0x04da65093f422eb7a58ab26cc68992c64b4b89a66bf13517253d6252d4afd8b925898cb81a0efb2843da824653589a8616b270b12e93a92c647f65a0e4c9135b852a32465964cbec4659697c0c2965594aa8d04fb4d452c64a1928fb07f7da747d65c4d0748d1c89881a4e833360e2aca126a42d072dd4a8342851956b11568ca94b5a690b97d544cd0d85899426269084ca0f135085bc4d3307f1dd223c8fa3dc2c8590b4b522995f89a96e50865a0ca12ae8f172927d08348942308faa5496321fc8526c8713c7b16f8586659d45465fa83a5e9116352d0624cc42173526a5d4893628f192152b5127ea3a33251369ac8426c7f42e4a97a85f62b30b4856aad (by decide +kernel)))))) (br 133 (br 100 
(chk 8 3 2 2 5 15 0x0157270a1a9eb8d050f29215b7129626a7d2e2e09fa14a589a934156d5593cd41f495639560612aeee2b49957d262e294a32548f2ac55a64b5898aea834941d2b2d64e49c479569922e732d0a7bf66a0fdaad064e0fa40932fd96a56145a5957174ad2d97c244a85ab2d399696e668fa0a4cbd1eb12843d9069556c6447927209220e6ad16ecd2832da18c71323da564291939ab4cd97a0e3ec6391648d9559116cd2b32d9ccc43ec7d2652a5a89f23c3da4eb2a9e9ca548b15e458a2992eeb54d66207f44d5a8f0e63ea548b28d621f657a2e83254a32647d8fb1322d430d (by decide +kernel)) (br 82 
(chk 7 3 2 3 5 15 0x05067e2066a48ce423ee72b2b4466aa9292f49441a1656465314952b9cbec418c74cc96d4cce0f241a75322660813cd04d12df3539a729d6595a1cc875bc3c29687adc2bc852b29b26a81a1e4a3ee26ad63972a112d65a5e197193f44669f134b52f49e72495172c2a8a632d1359cc65275681ce2f2f039d9cce3b9373354e1e4b53325a92d047dcc44dcbd39206a9a6442a2e56ab083494fb2ae5632e1eb5 (by decide +kernel)) 
(chk 8 4 3 2 6 16 0x003f6fb494b52b4661e19ca9a9692c3c9f4ac9102a8b5593943d271254645d3990f68b2c7b28d0624ab75fa7455a1e4192a4492d43c835bb34879065192aa117e509f613541c41d3f4d5f8fd55c9eaa4d414d099aaac99955938a6cb62ebf25a98a5efb5681ad5420d2f26d6e52c9f93a8314327507559aab6321572d26aa1928116b78ca0d3514192a6a4949556beca692744c8f92a5e4cd3645aae56262a8a5a28735a0c94a487321c9b9aab410b3312fac841d0d339a9cd3a4ab2c2850e39936b787ac44e53a2750a4acf2214ca4c50710a4948516192a5b354ece448ab57e10632a754b2b495a7222c73489742453ab71359c92295a05562ac9ac34ad50857cacad5a94b21432d2d3c9cca0a5b3920cb72965bd4b399365ba56ab25a95d4e1e99 (by decide +kernel)))) (br 91 
(chk 6 3 2 2 4 12 0x041c650f52c9392721563418426c7414b52755a962ac9d0f63787cac50a9622d7e2c693d047b4bd562ac8b64c0c2c4a35f8093bf48341529141ce8299558a19687e8854c9434128cb1649192ae5713 (by decide +kernel)) (br 126 
(chk 7 4 2 3 5 16 0x0a513509529502465622168333659330f1270a593c068296865c3d2715c7723c9f2b54b4b4a0c6666ab13e5144ea03414b4b189afc2448f2aec64f89a8ab54e1e4fd054a65c9ac3c274569f4c95a25f2528230a972d0aed8682a5cd562fb1412c69649c4ca3d564b53f4f5434cc55903411224593342ac59697863a8a4c9574127c8ca6aa596242cbdf6c9 (by decide +kernel)) 
(chk 8 5 2 2 5 17 0x0fb15695044e56838c8a2d8d7e2152755ac42945468f617d8a5335561f7615fcd461956226a5d1df641885648c95784195e2448ea50475289122d2ac904a8be5d48ac50d02f9165d5894aa0820df6739282ea4a7387a569d8c820d620c645528ae47aaca6925534c6b50a54792a578951f52250d4d1550a10a6717d26c993b2c968cb4952125624596466874da3889996a3a66959071925f2d2570f1253fa9642bee6a25743ac8ab1cc9f18e3987323c64359567da4e39a06a19fd9231c47822cbd21559fd4aad26a256b15087f20d195a8832047325a86a66958cb939542d98c851fd925fa8c4d5255369628ea2d2d014be8299 (by decide +kernel))))))))) (br 97 (br 142 (br 101 
(chk 8 3 2 3 5 13 0x15b46487082c6d2952abc8ca0a9d0263989342d4713a58c16367f0a724ca5a5e994d498849d2d0e3fa140cb5b4d55ea58d83f90a9325e99296522167d86b2414b3fa053a13d0b4c90a5294d46d2522d52b51519f8c52a66685a6a899514b53924b4128232c15722d419cb5409928511940a744e9d442a66529713a44a360813aa75358586487f3a9029716240a743aa64a59789ed7d474bc4084b4c919448fea728ea791799a1697a5e1eab (by decide +kernel)) (br 141 (br 154 
(chk 7 2 2 2 5 11 0x04c452ca614b87a9d569921e55992c14e458aa20a187a15822172398c9442c9f55a424e4c1648af98b514e5214c4546a67b5fa5b5b1534cc9c94290aa347878c1648909024dd7c242a3d6d0aab24250a657f13 (by decide +kernel)) 
(chk 8 3 3 3 5 15 0x010ac92654b1518b8c1a48a194852c3d5b9090f2bca4a42b728eadb16473d15f2755329f555f82a6be62a174f52c0ca509869eb78789f15b296df2157c215522158a6093a5ad2646132b73150b2a48564cc42fd3a4d8fd16280a65520a9226adafcb74c9fb492b7172b698d3e972d09baf97e91886a42853f55613690a15833310a43cafaf852c3d6e3f90f4d845aa49b2647f5f9314858a2a70f0a9c3d6e4fa5aa109954a1e3f94a52d8ac918aab2bea598a54c8d4e10a7529290c3ca54b6db39182988b9a5a5a264c15585bc142db242654a29d396493996aac48692526027ec8c5ca02416925ba1a64d2eb72f (by decide +kernel))) (br 131 
(chk 5 3 2 2 5 10 0x04fd7f034bc25f2125e9d4593622d732311320ab94b90645947172a0a5d3e579475fa470b (by decide +kernel)) (br 151 
(chk 6 4 2 1 4 15 0x0ae91fc0957554d44da1f514e55908baa69ad6ea2a7a72fd265291332102ad32a91824cd2c97adc042dd0d555292d5312e6960a762a669f03296a6a628c9729c852d33490a952cf7013f6b723 (by decide +kernel)) (br 91 
(chk 8 4 3 2 5 16 0x0b94a49d2731f1415442c973399fc149f1728b91f949295353945e0a9707d9c98e4591f4e652c9296ad95b14145dae7e4962ebf147879429688bc583fd2c8b26d0f63a1a5f9692845fa5b3994c4c297174c539948a3c65724153a2273922c17c3ea1534868a6ca6cea7a265ca5c839f8a524c418b920456970c2c93f89d4a4b920d3e4fe1e133410b7c953a41ac4253413ea84852057f0b07b8788cd2d1622cfe10250ce57f532024fed29ea0a1fca127c22d32bf2e224d424ca76a627c8cc7c2825b1cd214b4ea43a842de87a0a5d7323 (by decide +kernel)) 
(chk 8 5 3 2 5 16 0x02730b44c85c0c2d53619c9f25e1609b3140552ab206b69034c5522fd0550617292b629e50a633f9498e55d565c85fa963f87f40d4cab8ce87b1c9c90f26cceb9042d5d352a67ba59574e63eab898a8a8225d6d3109aaae3e98a9e4d4872049aabeb7530a99f95729054a5b3f43cceb9998328eb7157ca0aae2d74121f57b7aaca089f1fd5780a3e55e635311f1fea6465733f91bf443d3a24c5090249b1cb90859cc349f25c408ea4ba742733325e1e919398faae3226a5aa749325c2af539ac8cfe24649923399422ad2e9d7e89348cb11f411f42aad3e9907b1fd195593a4b8fa814d89f4154b43d4f04f8fe9db4aaca58fa4e95619e1ec710352523a08859ca66b90c99cc3616c1 (by decide +kernel))))))) (br 133 (br 135 
(chk 7 4 3 3 6 16 0x017eb70e6fb3043f8833399625d820ea328e7495bac46596ea50795796e338b792c9999c631cc814b89792d163ec7dcd53e41a6416e4b589425f583051f6a792e3edfa21c9760a5e65aacb394d29a588fd4ecd56d4645b84099243e2cb754cb54fa49434cd35a88614d54d989499cc6cb694346d3f4bc5894a5599dfa0ce9321d822856ec713a7ea5a106b727d4a26692d049d4b60ab9 (by decide +kernel)) (br 79 
(chk 8 3 2 3 5 15 0x02545ba0f054947d8793f64692a648ba728ca4a8110621549255fa3f44192a98b25394c8b7cd64a102a1106a55bca49689aa66d22dc42906992057e5aa321419cb060a0833aca52541442bf4c12469290a82a521ce729a906997da7425b29325fa214993260e20ca15b919408c919240c65830d12e50892ce52360ae426b67409921d4a0a6a9cc9441a853224a919390bd0daddfd674cd82ab12a28b292d549326ae16fa19cc308ee852dc27ab699105a4c1d062d485274815f9250c19aa4a96d6d56556622fd192ae731b (by decide +kernel)) (br 100 
(chk 7 3 2 2 5 17 0x00fa9919a3ea5c851fc951494e52f7ea32197419692a810852c440a0d497e8731068992e4990aa925ea15b8fd25d9610a7f5285250afd25a819f5314c8fb4aca4508af1fd264592ac70cb3f52e4a8c13f8675faacb8a669487f1dd3360c869a92a3067d41c95508b71f49558825a5eb7254cb4e5079887dcbd314d5830d039a0d2f5b89924c8b5793510b995f82d4ca93294853f92b1b (by decide +kernel)) 
(chk 8 3 2 2 5 16 0x0126bf17e98c6d352941fd262bd024cd4d2166a2c67e4d54acb09ac6c43c8d62fd145435314d51b58840a82979493f2e51b8294252adc46441becab6585fdfd6e6084d9fc872143ed2f4ea5a86a0e9710aa127e8d87d2747546c633fa0c0fb4eb04cb4b4feab149466361d54d5bafd6246446506cb41c41add4a1253acb5091f6212655054592897d05715165a41a745f906ab0ab96c6c2c65b0d0abb7cc53347032e0d41969195264625e9fb2c857d97ea68bf558832fca1254ab0b750a664adb4508832557e7da473f40c409a22fd3f2551329640d3cfb50cd6521cc6708b32ada33812d169d20729a092abf1359294194897cd53f91a5c9488da1a674292aa112d48c9d9f881254852757e8da0c19d1b5faad32264b70fe9fa5ec124b418281fb3f4d4fe4d55e8da0c4fd8e57a843faad4b39 (by decide +kernel))))) (br 130 (br 91 
(chk 7 3 3 2 5 13 0x090c34a521e4bae48ba752925e8f8ca60942486724fc0c5092e4c93e448a4cf53a14b41d0c53ce52527e521066b2726522d732312d4a5393e86d5293a21ead93e4ca0c539928793e4e906a109a9750664a5e9c9324eb04a4a5f019e88512d2ea1a4fa0d731b (by decide +kernel)) (br 96 
(chk 7 3 3 3 4 13 0x049539ada8733434287398693e9e89f4293d4ec6c9292f4850d495397d92511724d0a90cd4256a2a1927398d89ca369d2541ed3a5ca369cd0e467f25e172959ca6a07f17539224976485d4fa54145064fa161a4d53353d3f246a7a7f394bca19128da7d014ec649fa5e435391271b243238783da749580849556852553e9b (by decide +kernel)) 
(chk 8 4 2 3 5 14 0x03fa96b7cd4bf24c3fc8c5d562536a290c3c4e92a29ca550ce4297324a93a1fca153a7c668835093e3fb24b5a527da861569f28aa9c05393ee5e16290c3d390dac98d8c911655ce4969354ec044d52d9089d80c6d8a11b879041f692b134447e3647d3b015490143c33a1c9f4da640f69d505398097212f6b09929493878995784a52b495fc6c9c992fb096ac501a4a7a9c89d29e43235489985ca1e464bc3c4e9324bc049f4dc1c9c9928b8539269a9165484ecd52f0123258b265e2728ba0c45d334e92f8dc048db255e324afc053919249cbcfe2a4832249518a5490aa720254a429725a9c9269790d2c4b94bd21a19fe1ecb (by decide +kernel)))) (br 139 (br 79 
(chk 7 2 3 4 5 12 0x03ecad9037db15252322af3599a067db0419c55ecf8b9984c9929a896aa74927f2533dfc9f8e65b6a69acbdf6fd50cb72aead9f61925aa14fe2653548d2d2958a2a33548cc94b4fb7e9351920687ea159a5f89498b231dd5e860feabb250f2fd6f1b (by decide +kernel)) (br 128 
(chk 7 3 2 2 4 12 0x056c4e8b39074b2aca1529ec0e6fd2fcb5a28a9a8afd4bcb54e84b8bcbf55a641ee965593ac104cb24a18fa5e4e87b2857e4badc5a9922649d57856667612e61e29d56cb0f216139a9650e9b0f284b5529530af1feceaba86a5cf5931b (by decide +kernel)) (br 100 
(chk 8 3 3 3 5 16 0x02053112953a6245a5a55aa49794a3f95624df610e7324cc72ac972046392e55c4d49428409574110286a527d956a14cbf44b92d4bd310fa7eca44c6c25889797c34be12f3350e1e0459250298aa487264892955ecb14d435354be3204ad5d2f8cbed434d4fe143197eb0420d4929e4656ca5c4c7f358a5a0c3597f13458850878e699a0a5d96b702650285a494a5094d3f55153c284a57ecf45493250d0e5205894a853f98a4c96e54d355f3348195266a9e6229cc12c458983354cc6695331869511164c942fd19a5498a5b9063fa9cb7aaea8cc65b1b (by decide +kernel)) 
(chk 8 4 2 2 5 15 0x0a906526aa6b152ecb232c125a91adc25c8365a4a5ba5aa1a374f10616553632a1a6a8da1ab16088322d1b5b9fc4a513295964c8b58dabc549135b9294b50d20e36bf07b92a5a53497d054a10b4f25e63d2e6a1853dd9e664d4ab26aa0cbd2125e55c944d64b314cd3224c9d25c92a6533608bfa97679190d564c72e523a196e106a952c20e6b0d093a58ab435312a51999a9c629528ca867d94d314ab4ca5c8690d2e52eb7658a73f4c116f310655bd514849dbea5a214b750d42246d13043ccc521284a4cb5333514d4366a496923347f275515366290863544fd1fcb796ac429b3db3a9e5968650ca74f64221457aa4c51fcb798a96370f (by decide +kernel))))) 
(chk 7 5 3 2 5 15 0x00c11bc64fd09ac7c5e41d7e5787d9fb414f8fe4d549215138c92a2bc671fd4e27335425035244fe9a7ec668a8102c69b314e45b92a4ca972d29a85a48cd0a79ec3d2d9a8952d74d296327ec6c04192a4bafe93073ed1f44d52293074f48fc4d6e226b78c8a747c3f97329c858ccfdfb2929a41a7a174a914e4fc6d32608b11eca122685294c1405faab (by decide +kernel)))))) (br 91 (br 145 
(chk 8 4 2 3 5 18 0x056c4a6127b12245c5895a9cca626809328b1220ca9140481314852b51650891848834caac499164a494cc5018bc6c89a4aa38999384593313466a60fa45ac451e27710a3244be89916994e896d24a69499ab45258d93f29a56d25134965224a99425131fc8b55c2c55845e364593684a4a4965255a44c125239ac4a4a5255a645253f929328ba76d22750b27c8dc747b5189f1223d9527d0caa49225750680a648b45c27e365268ad19e94328668d6c13b3d8da73014264f05 (by decide +kernel)) (br 130 (br 95 
(chk 7 4 3 2 5 13 0x050ce69cdac93a868fa6cab10684a2e09d25d251796841ab7395063a042dfd06a4933434e65251d3950d299285369e83a0d5b28e9cc964f0b13da484da74a92c5472864a90851d2250a7ca7a8f0b2c4b5a1727688cd274850dc3d9cc9b2c51650c345359ed1c858858ea4258d3c26b5b9ca4a80c9d3228c39a9f3d28e1f4f62d73d8e89328562125cfa453e4794580c9e2f1b (by decide +kernel)) 
(chk 8 4 3 2 6 15 0x020e8f4f13d28ca14869e7d142d125a9ac5ca59631f04da79a2519732f152519161832f9fc732447d24d422848f0faa907f5494292d1d062733f43d364bd171fc8324b090fe8529439a2d572b092a7b6326e3e1fd1f9791f0314613643d2d0f50821e9124c85bf8fe458d5570b040481479f5524488508b1ce5e8ec05321a2368fa20636b45528f1a2588fa9308552a248185f4350a993068b0c60398eac526459127f4193a43c7f12f42ca69d2948f04e9fd02a7085c3ce64191e995596b202909932f283170929d65f0328217c93875506d6571cd1e3f88bb1a2fdfd3d1cc80ae65f2b0962c72f95c3c40a4aa0890ca6571d0671d4854ea5253cb940c2d2ecb (by decide +kernel))) (br 133 (br 95 (br 146 
(chk 6 2 2 3 4 11 0x04b4a1c3cad09946e968ccd43e89945d3aa2d044652d1d4994784ccb51940a834d142274ad28532ab292818a3a4f6f55a371d11d524284a2ada5a3329 (by decide +kernel)) 
(chk 8 3 2 2 6 17 0x047468ca42124b9474394a3a8ca0d5b19ad1a86a6a625188b96255902838c939102912c4992aa9c90d48932ad29b49948b9ca5532527d13255a52a5ce49fd363a4c48ea6294d249904899a839891d4a672378dd3c1fd4d2993268a12314ad3d8368ea3394ca31ec7f1acfa2fe8dd2d470cd2b46b3f92e408ce42556156674cd3c2c5a24c90307418c947503adc9c0ea812ad292c45051d3ea5242a66929b09aa630d09aa665aa0ce54d9389d206322969c90a40a64b9c363a53d6d08bd3ca2a66964fe83492974d0a352e9f3929eb6a2ea0a924dd0e5251ca5a8f2750c68a2e4cd3e365f12d45a4e689410a2b2696a0d0e2e52c83c9d3912752e8a4088b206b72d4c93955886957711394b6a6991f5178e84cd2d4515b174b452d353469f3941e5313 (by decide +kernel))) 
(chk 7 4 2 3 6 13 0x0084a832945d26479321cd1b4fc30a3c2b612949fe328314f8e90922ea0ca51d968c188f4be2f4543456ca59247401594f276f2f93f4794149e5f2d4ca5c4c89925d1e204feab117548734b919528734c92d475174ac975c839cc4814e94f1314b62e4ca6a838d8c1a634f55c3c44c7321d1d46517a5854e3a8724e1e0e7174248b4a51364823b5b52d25bfc3d131fd56c7 (by decide +kernel))) 
(chk 8 4 3 3 5 17 0x0872640f645cfed729116bf31c0ca914c94eab25e86a52a798f2b21a638195229929d562ad1994c4c40f0260a4e808bf11665a1c7e94245a5f292ac65a5697a669e264a79f54f1b10d93a6a9891943c49d2e5ea9893a3d29a08891aca321ea0a3b01042ab4a92451e3fa0c0d683509464897c515532ae9e87a5ecb9594f4f52f25a9ac3d2725a659354ad2d8e94f32ca349c5f97831cb49691651c3563490cd49ebe1973d87cc49696297ca4afc0443cfaa78d894d2ccb31c475315fa5f1b1273fa3eab818a19534752d39a2c2f91ec729e39941474b147b2c4788f65cae26073478beab926418fa35c6d3f17 (by decide +kernel))))) (br 79 
(chk 8 4 2 2 4 14 0x0102852167dce44e89d4c91f2504d64a4a94cfb2664e1ece662842c9499255371b08f4aa0609ad1df72550d0712a8cc6e4e20efb1ecc61033ea45361f6ad8837e8d18d923254a8a0e0e1334eab622e6955a8a8dd1c40d7da0c764b2708148a6e16b11395584654531502949ecfd0a6849064a932ab9192728d073147d24e39942518bf231231714923c7d8bbf5f626498b14fd24e1352fa458a2166705149405334cc752910a6698a51842bf4c51f46b56c9548c5e360ab7d932409464799a3e88323dfa5260e2447b8dc9e16c9 (by decide +kernel)) (br 95 (br 85 
(chk 8 4 3 2 6 14 0x02546f1b0a93bc948d9414764b270ad4766b1316992883205478d8831d51b254fd2127f1414b68e296538ec964e15a8ec948b89a448d92a4c91e3da6c7e88b07542c4d42236ad236694983b42d1722e41a12854883f52748848bf6263348340637171828d91d48c2d1e0857d8a98b893c5e171b4a932c908348d1926d01429013ee723149526445d06216694a89ca530b2dac546485932951bd3c4a47dc647f45d0a730854cab62548f20c9ec062f2712a24301204914ca6e3656c53e7a9ac6c8b8a4aa51926d274d5218dd1c11bbfa168e244a4ca48f28495a793926b472864f0b16b9a84da66921836b058ad749b3c6d2999917a3c8e4b05 (by decide +kernel)) (br 100 
(chk 8 3 3 2 5 16 0x04cc6c8dc750708f436320c73a88f25485949327b5685093193d743ec34204c723cfb1d0574891e1323dc348b4a87b42a8c1ecc70c28f3a9314cab4428a156ca6722653f5055f43ca491347a8327474868994cd414189150693297e8a4a96a98a4bec255493ea66bf2713250c7496a3a52653138392957c2167257e623f6534f1394a5311ee9e57a642669f278dc2c9699a20caf15ec11fca3a991603e90a7533693072667da32ad3f6521f4ad22cc11223052a4a51735398af24d0b12aadcd55f13d4c41f553489262452a9898258d24f6fb0fb24ec6579350b51d51e4e998dc8c5688323c48a8250a6a997e880a6425d0ab112a26293a549928df68592ec131881895859f6c12daad1fa2b43ebf616226fd255f68f4984192b694c441842ac4990853e8da8348a024aa4e3717 (by decide +kernel)) 
(chk 8 4 3 4 6 15 0x00a3a6aa949e36236929f51d919ec11f253e82fa4a914292a1f5069321a98a6a9183ee672746523a6a1e11e409367d8e847a1e9d25a20d0f4e98c7b0a4d1c9689b1c8bd14a592663c744c69699ca64a24422f4f26d1e17d8f0f0999a89da987b24d8f1d153297e899a0c247494da1a89d1ca4927a0a4b1d83857d17988d19285350a7f9492b4f08190d07271329b0409525f244409f495a784c97c911f495939367b8d877236949fc7d23c23cc74a47f574c20be94d3cc744d0a939ed5b0b (by decide +kernel)))) (br 85 (br 101 
(chk 8 4 3 2 5 17 0x02035121c73066a5c5b258f625ce611252b150f0516264c2ca895232458cb4a54ac4392e4c9130112ea914a31a4e0a264a5326164f11321d6a4ca5e54e9e12a3aa44b50da7da3a5aa154b4bd4f099488ee408d2a925c214815a9fa7da1e2e24c2e9625531497833a14952a98a31a9ca0a5ea78448f2574bc2d9027b0c62ac764e0cd2e8da33a3a43a048962ad499095a047b4856a58932a9828fd5352d043488f23250a52bec40992b525c4b9229985a3c4892e25c73a3a5e1cca7a668f11e95a5e2e58c19b4f25e2e25763978e6c509723e0290962a98288d8dc970c92452e4c9ce170f16a0ca450e648b24245274b48fa385d4b55a8788564becb585840a434f20264cbd0f1479392746d2d4869e114c997bec95a5e64a1f0912e7316aa59268729e24ea9c065e44a1e43a9e0a7f (by decide +kernel)) 
(chk 7 4 3 3 6 11 0x01fd2f0fe97a1d131fa97a363f94e3f4632a429e3699a5e95c3c95a96818a890f4f8d9fe2e254c13f51385b247d8a987a328f88797916858fb4d82353829c9d97c64399fc3fa1cc526c4d8fe43c2d8305 (by decide +kernel))) (br 99 (br 133 
(chk 7 3 2 3 6 14 0x09143c2bb4747a6b251474eb04a34ac95c1c8e967a3a5651cad27e3fcadf64981224590b772f8b2479ec475fa0be3956a1c43a4e1e7914b8ea1e43c4d51d87bf4a31f687ab50e49a84518f615a519cc3041da3cfaaf15e8ba488f14242b04ad1f6a32b71b2f9263ec7f04ae0b3941d297d9ec83a4d2a0fd4791649c5d2926694bee26c9 (by decide +kernel)) 
(chk 8 3 2 3 5 14 0x00a699a812964a0c68f1fcc1a3bed330fb4784790a8354860d7cfe2a69f1b07f304a39aa3252cac274853d90e8794254cbc1068f4bd1b8c917548528faa5c6cfe3048543d0e9323a8d85b3ec16c8b24e9614b3510a47ca44a48358a1df621656fd0490a68528d522a647953577e87d97c48c3c7d94a8f28ca72bcc6095a79fc08e9e43a3c47a9caf49c6c15f533594625916878fe46d317dab62e2574f14e81d35330a149d7d0f0fe8190a3e91b28d523050749c143fa564ac9657c5c46e9687a1e5ec9 (by decide +kernel))) (br 100 (br 133 
(chk 7 4 3 2 5 16 0x01f6252a2becf69920c418f691061264b5938961327524479578e62142152a349827d1d454922610c13e94ab50ea991cd062c2978fb5d1334c539073293e8752452b0d10afd7da3c07e930e7411269fc24b5418a4a729ac350521a56c643f6929a8d1a4e7ea9ca5f67f14f49a62186325dd179691729e938dc3c3e8691f491868991f4949fa4bd3998881a8cac3f68a2549994d04ae97 (by decide +kernel)) 
(chk 8 4 2 3 6 17 0x05a932428fa8f25c428fa7f43c44e1aa99073f94f4cd0f4d6371d26a4a86d16b0d8c853a058a4b89541d293f80ba4a9525ad351e94c652d1f44a982588fa54c342867f86c3cf60a98d9b47d49c2547d478f30d21f074994b4aca4a6222e5699c3454a4ea791953e6698ca453d334d5271b43e3b2f0c490c8b2a4be0da3a90a5f1f52e097aa4da5f1d47d10a5292a3a87ed0d1b419f667478519230d25c4b9f6c546c5a8fa429fa0ba5895b193f54b948b147430a964bcbe1a24cfd8d97c7d87da3a6105923a15463f47539a968f4384350ea327e2054649e364389fa8d1b54df649d062c51da585a8b10ccfa4cc9c9396f2c51da5c4cb61a499474e68f3187d907272442e8ea56a1a4091648b14fd15a7325c3ea6a2df4b1d51e09919d2d0e50447c75222950663578958bea5ddc47a82af1334ad1b52d1e14f1ba7a4e1f17 (by decide +kernel))) 
(chk 7 4 2 2 5 12 0x0254c24ea3c4253f499fc478fa3283e8e6871fd06133498969954d20ce68f07532906a69fe8e56bec4b49d1cec251d1706549c6c734187b1ccf21447b1cc633fc3c92982549321328f1fcf22d849a167f2149929ca595818da24c8fa2a46321c8ccae2e0e7470864e8e72b28e39cb6168f127bfa6a1f52b14f7d8fb47499fd06217031fc872648b8e87f0a94ac73858933fa0e1f05 (by decide +kernel)))))))))) (br 97 (br 142 (br 99 (br 77 
(chk 8 3 3 2 5 15 0x0808da90a94b9121428dac112f4654a0b28fa1572172810b2a51f5830f13d8294692a5e99a7616f4b297198993b2af1b4bc8fa429fa5f2d8384ed3f5299e40c4ca0c1e1e2d23b8caa90ce29a5e8d95d4860e41d0285035a147d52b04a39ba8417275428a129daa408b9608f64dd1310242a0b3b83843cec8cc4d6e8304d66e89a945090287a5e81c1c3ca5efd4650a4bc8347d4b40d1914a8391987c4d6e29c82a94f61024ec64a151a344483fcea51405524844c51f28a02d53f54a10aa53fc52bf54212d05033964a147c7b42a9489608a13f51a3f4144b24495547e32c128502ab (by decide +kernel)) (br 92 
(chk 6 2 2 2 5 10 0x03591651a8424c8528c8b50c4c4990a4e8fe44a9c8785f5b8a15488b0a33793e45a1aa185c1c10750add192a4fd42a0c12641dfe0e8c8466731325b075b86d41c14f719ca5f0f52452c65fa8d (by decide +kernel)) (br 83 
(chk 8 3 2 2 6 14 0x054c614ec736aa240da4ea25aa831eca310a32512588811e53a7f04c4826d102650f68920e44a85aa2c5172430520414e36a14288551aa443e625285b20d421846b2a49d8d68544d038382a4819d9398da0707061829ec40d928951a34989421935ba590a2a4d528c50a8254a529c8a9a4b253128298a925c4c160d17a782860f713063f0f9d88315b339466090a3f9073b45e2645d1b10b1355bf455d254e43e9562053a2050b3344d821ed4719 (by decide +kernel)) 
(chk 8 4 2 2 5 16 0x015289294772762075b4ee629fa8c23b0487bf423a1eb71562249342daa5b828e728daaca9495192dc2ad4b7ea365ba96b606752a2c930d649adca39f8308ce6b0ea87887add5735a1c354a51d51b9a9fa7710f3fcd6936083bdfc338bea352c87a9649c959f132269d95244c89c658244dfa0c19cd044fc6f2bcc1a5c4d6e192c14b498983378da0c28d2d4e443d5735c4c24e72aea5a58a0d254dc9b906a99d8aba0d2d4e454cdcc1a6e4196e36214adbf52f45828c8b9ccfc33cdeafcec9fc4d3127e9caba06b4fcfe83374961707 (by decide +kernel))))) (br 79 (br 143 
(chk 7 3 3 2 5 12 0x04d52f2468197ed51514e4e23fb04a3247072dc2e5fa5196e2dcfd4957e282a8c0e0e28c55d7d81add2f41eb68b063ad897c65393f5829895b4b8993543cb05253f53991891931509acc516b91afc60a9e06ab0fd304a52dcd59a85fa629ad5cafc8d3f0bf5ba0e869ab5b246ab818b5cbe669b13a989aa9485361f395461a21f3928cfd4c5259a9518081acab64d462e2dcab496833b (by decide +kernel)) (br 131 
(chk 8 3 2 2 6 14 0x052529193514c415db8cdd02a88a1545729893b0b0afd6d374c450b067ea3898cfd392a4a390351304a3262ae9319fa5232672999d9514dca126f312a260943398dc3417161ea70f9e953988a494783968185362bd5262dae6e4de73211494daa6628b92b6b3b16ae46c9b538a79c8c5a0c8c1bcc59d8b4cee7e1424495b554d73b2b71b102a76491b0c598ab692a929cd5ca72e64629cb72e6824fd411aa46d4246a83230998da7e38ad50d2e53703 (by decide +kernel)) 
(chk 8 3 3 3 6 15 0x011b4e66b234cd3f45d19052a162e90a47051829fa7646d6e4c4c164a330d0c1359362465b8dc0c208ff389025c91913281404a9a773110f54d3a7f9652057286a53395b8a121448eb61432325ed6710a3214519192ec516b56d174c53a25d42b7132262a142a6daa28250a770310b1713f4e845b546d50cd440d0bad842a65564edaa94cc64a4cc91a633545c3893f50ae65cc2dfa24aa1404a48f2aab33210bead95140c656b735aa82175b2fa15033ca52265fb318dafc1fe54a6d3517e5594e3fd36a0b5426e6a9cb0642414c14d5199f9394846b2a44c4ce9b08699d36c14966643c48583574354d26225ca533cc190cbd259d94121ac1858c510b98a8240ce53b26b25518852be628992154f2321f31262c11825c97e3254d3053153c3421aa7496623056b90cd63737 (by decide +kernel)))) (br 134 (br 96 
(chk 6 3 3 2 6 12 0x05b94e49c1453b2410b05264b11f53664a6a0de3e96a4d963338c9dc544ab055d25512e536518783fd44b75aa720fa57e72a74d592196b520c9d1f43e9064ea6e3281 (by decide +kernel)) (br 131 
(chk 7 3 3 2 6 13 0x1310c1a1c9756e7f37053aa3538787722cbf2be6e20a469426498e7253d5398c6c2bb0fa8a524c4a993651d4497548a14595322d4fad9519f9874c5719ccec98a5257cc55c56d9ccbc409420c0d6e72a15559303 (by decide +kernel)) (br 141 
(chk 6 3 2 2 5 12 0x0add4405bc8411b5f54a975153c1450855a9e4337326b689302a795924c5661e50cd66e0fb751968b2347b224819b5925f96b31 (by decide +kernel)) 
(chk 8 4 3 3 6 18 0x027a7e5ba8420b039fa764eeb75104ce7f05adc8485a665b94f51935216b70a8ccd4f0510b509473708b31b244d66685a76325375196e9744eb611b0f1971928c62c145b85bc0d7e14e4dc0e0a878bfaf95f8595b9b864a8e32a113789abf219f843c64bf09b94efe17e44e0d466596f0b0c618d4665ccc8795f27e8d28d933b988566ff0b4d49b17257932cb17e4da8d9f3918a5256a0cb47d3b28d3f2dd5246c151908fcee1e519292e4a78ca0425c8d0f64ba05968fad6a24c843d968d12965c6432ca399a76c92762d57e4dadc2669dd2d928ca9e6229664aab3327f3b43d371061ed968f97247d361ed4eb758d349c99226aa18c898a0b5f554ab9d89dd344659eb112e67c8457e769aa33316594b415554669e15d54cc498d34cf9b9194ec8cd363f2f (by decide +kernel))))) (br 139 (br 143 
(chk 7 2 3 1 5 13 0x014eff4a4505352fcabad82a6a2a0cce9a98b544d6a22975146666fd14ba89299fa620bf29e06b72ae829ac9412ea5bf4a9a8a6a2b751a6a0698cbc464ee1b54e5c8c92e502c12a25ba7e6087e98351a5a62496833b (by decide +kernel)) (br 137 
(chk 7 3 2 2 4 12 0x04fcbf0a7284a9648a0a95565fb548c956578fe41b04368a1528a14b92d2fd7225d5659cab12e4654a3f95e55b1496ae445946578b71eca34ba8502404bf2c4a154bf46596e4d632296ab4a4d5a0854a857f25 (by decide +kernel)) (br 95 
(chk 7 3 1 2 5 12 0x026acf4c49fa6240a6a51cc92053599a76cb26b4b167358fa59e524b51957d0b9892942d3b2e56e0a728d8a991f5316ad34548ae9531999bf4bc9429a9569892951c5a5434b85967214b14d4a94c677250853e98a43d5b4b6631b (by decide +kernel)) 
(chk 8 4 2 2 5 16 0x04f4ff4c443daa4143dc3d6e499925343d9fc974bcab3055b40cec92a96465825194badc0ca6a069698a988a696282a0ca13254b548af08954a635f25aa4d2cabadc6c4954958a423258229e1e678152409671a9aced331524ec0c8799e852b646901504852c5925fc9d53e1e7dbc8226963dbfc931fe64a9cab14b16636af216359462351649a6acf21699c3ece132812a48b10e579528911940916a69464f552a516e4e94a3b94e519533f6293b4d496d6d2f464468a7c6d5e53a5e998932348564a321256a2749923556a916e9f811557578cc0e622629da972f3f43f682a8a4214b4ed0242d45014d4215029a8ef414858a42e62d524a7e840cfd4d4bd4162ae442d33b390398ca52ecb (by decide +kernel))))) (br 144 (br 129 
(chk 7 3 2 2 4 12 0x0237313549741c65a9e1831326ca75584d672cf5f8bf83d0497a825c99e6653b55d334c42356b2e46f395049ccd57e1fe5f9369da0e674bcab53c8c9d853946abafe4667a5e2b68d314992a4a525ca72fe9f05 (by decide +kernel)) (br 84 
(chk 8 3 2 3 5 14 0x0a7c14d520aff0b7829fe42882b2c9b52c6c09782b2ca129e5e6acec7fafc294d596c4c54e9e21eff54c1fe1ed54dccda6f39898b5b566697cfc469422a6a12e56e4142bece26aaa9aafcaf97e57cdca18d9050af25c8b26e0b3744ca1226ab6a817c67379624c92f052ae5097d2855353cde5f23055a1ecb246a74dcbf8d811a997fcdcb52accb43e5e48c9723697a469bc3daa17e43d435f9ccc49c95b4c55306adc49987cf40f6bf398d88dabc53e375f54e6e21e5fc6d3726496a6e89d6e8e51d532fd379f9475253d28e9ec6d3917e989164d98a99918a7354a12e65f07 (by decide +kernel)) 
(chk 7 5 2 2 5 16 0x0247073fc43c6c3397e4db545a9feb717228cb95f89dafccf50ce49da262af3b06762936abd6daa17e5794a4b97182a1ec50a589cd6724c49cab7131ab235b8196bf4dea77151c62c8e0e1365fcc4b915e2157f5b8d89c6792e0d533e0a4ee1e5965a0f2f27697905308bf17252a6e8d09fa47972958b059c9fc215064d442c6d39262c55fa5eab (by decide +kernel)))) (br 129 (br 83 
(chk 8 3 2 2 5 15 0x011aa93149929411a87266468ca745291ab912349454d34995fc6c8d880902509366f83a9a4d44ca6e823fc4dcfc54aa260ced1b8289f93a529830527f29536324d42dc8daa6b6ff26a135adc6dff6f4fd07919059799c65932838879198248c814fd3314a82933390a8b2cb7a691f4ccbdfe12f41d537505540d35391b45ba64a5949512a49929691a34a53145fa5f358db244b93a4d42058ac94c89720440a75823fc6f205234bd0aab (by decide +kernel)) (br 131 
(chk 7 3 3 3 6 12 0x02022dd421c485356a33b47d3f11ba8cc44ba622527b1ad1b50897a5d8a20494a5c44d5540a4d7ec909b19955e0258afccf9da7a98a732327e9c8bfa884b932bf2e4369ec98a2c14a97274994c67ecb5b8948ef5f47c5f433e65319da3ebf48d3741 (by decide +kernel)) (br 95 
(chk 8 3 2 2 5 13 0x11f44d534a4b920412f29274ea559414086d2a40d64d99d0aab263294cc9491845c8d3a265464b902146815c88b42d3550445b3c8590b48d4126d0245a5d42d51524094b24a935084e6b71f136172a0a2ed73f2cf0b2ce9ca4aa6ced2e4d4a6d05390971b502589329b27e36a028b918aaa3eff4a436a532598adc19242937334d52e2d4a91029d2667e588a92d4b12753f265353fe62cb09ec05592c6ce9a8a19c8a92dc928f29a9b4315353cc8ca688dba96a4e90acad541c551aa98a54d3e631b (by decide +kernel)) 
(chk 8 3 2 2 5 16 0x067aac97234b711b2f8de46d295b9160f7192a45f22d2e5593928d9ea10319ed6e5592ec50fa469194153a4c9465884647d4696a8b6787d234448ff4bc6f45a94297555aa5e82a743fa656e1f48d2745b946994388ca83310b1162ff4d4a5202b5469320e280a34994d4dacf0de97a1d565353549462ce47d2cea688b6785ad9e7f2913f94cc4545054a69a9f98252d2998cbd2ecb2364b8973055b9992914d2cad67e1f5014165e1fcff30460a7ea0ad4306be15660ce5fe94c662691a6c2acee4c93f6a9196087f8e2979ec8b4b96e57c3072b23048e7297a5cb15b8fe51bfc2c4815b947290754b8a92de0ad51359195250880a1d824caad361372f2e22ac9ba8b5539628ab1569c8892ad0e3169b4fd2ea3040a1d36c108d2046d4dadd731f (by decide +kernel))))) (br 159 
(chk 8 5 2 3 5 15 0x02329ba0e44a34b526c3da0ebf0fd4e51932d068397e5ab144647b266469da531f05b97ea5c2eb69792f4963241e5247ca5c4d3b42c9d8bf44e167fa8c94894a36eafd2169d89bd3d3b94c1c83cbc3fd0b1d6268fa764ee52d5b8a8429662ce5078993d47e1e42d4d026b1502cb28c51e27254bc22e27075c8a7c2d2f41d494951f9491307589ce4a75352f7f82860b5b03d5089b8fcec83c2dab51065a3e612861e94887b2cbf4a4197599b8ad96ecb7fce41432d6a97e949924ec1e163f52599cc41f64a0be4ba75fa25c7b22e0e41d372744a6628cbf4994d83fa7494a6e3f9f5962621fcfacb4bdfe13297a463f5027f9f54eb1 (by decide +kernel)) 
(chk 7 4 2 2 6 13 0x0125a5aa68ca7b234dc6a91a7e88d9c92350a33712261ff5b4952f5125e54c48e5a994e91b011329290ab11514092f233252dcfd8092521562a51fe32ca714f2329611b4b91afca17e937978555672361ecb10a2748d285fabf21e5f94253cde361045fac49b97e8fda43d2864b31 (by decide +kernel))))))))) (br 100 (br 145 (br 129 
(chk 7 2 2 3 5 12 0x0354a3102fb2dc5b99aa11424c5294c92612aab4dcb1a68a09b426a5f66a85aa4b87fa824bd354646c3eab68b5bafca683fb348d9a9522a413f319aa52cd8d83fd1b4d5183f95240bfc9f2fc3dc7d6e149a6a3e9f93f192dd82a714d4e5520e6bf5b98b07 (by decide +kernel)) (br 139 
(chk 8 4 2 3 5 15 0x0534ab9461f67f2ae952044ba8d4e2027dd5d433515d9aa8a96a7a55ca3a4a62c5046a2cc55794a4a8199033d26294b349750d0c1436150e5247cfb50e62a928a9e899a087fa5caf2ac9aa3294a5a9ec7c57946fb508abb0a51a2c9f3ec55d3e4594251aad7e3ec71284559f6811f69daa49692e40a8d4efd0309428129e3e26afd4f52d0fe499424f946bf046a05293f931465354a55251a9c539464a553133589ea3298a527e8fa1fe7120d2e264dabf45adc4a87ea62a4b547d25455c64b753b0427d420b128efeb0d0c29b294b6c24a52d589474905b966cf011813352dc2953315f8c13ec7f07d94a02810a59fca33066a950fd7daa54f1b (by decide +kernel)) 
(chk 8 4 2 3 5 16 0x03ed136a8a77fa3e9bce45893785ca4575fe8283e94afd948ffa6a6f191393f652214a3558972adaa8d93f9b84b56b0ff395ba9b292ad3713166a5b1b25280bf57e2c280cb4854f58a1139cca4fd04aa7f6189a62d54dcada1e7d90f969fa9bc6d4e46c1aca0aacb750a771f0252a95b9466b22c98c6c50aacfdab8aba0afc4c9aa7e8fda0bec66a360a584a1e8d9fca96a880c7cfb46ca57e91f46d5b2256e0d655a1e5ba369c9026d60a9d3f35 (by decide +kernel)))) (br 139 (br 96 
(chk 7 3 2 2 5 10 0x0fd4650d1062de969a8fd20d571f46c9e9fa86bec4bc9a96f3b44cb64cd132951955827ce7313f42965f197d85bc147e92b0d4c533207358da9c4ba1629caf9a88525d3f8c9fa16a812644ba5487cd61acb (by decide +kernel)) (br 141 
(chk 7 4 2 1 4 12 0x04bd354352d05f439065793e16e992aca32bc2355e5191649aa4956584ed2a4f96ecd40c2891a9494641aa54f3109f5088b26445a0d352259626294b54994d4fd20d4ea504294695c09358186d24d9a458cd4f54d54a5abf (by decide +kernel)) (br 82 
(chk 6 3 3 2 5 13 0x04ec9ac4cfb0a1bed3e579164b89a8ce8b13e4192f1f465292acfb7e8fb2165ea108ca0d2f43d16448771f43e91b292ac954bb2c12a7f224830899a9cc976a88325c997e996a7 (by decide +kernel)) (br 68 
(chk 6 3 3 2 5 11 0x016e51d45413ec46687134c497827cc23990a989ad6ea12549a8ab4ec308e6fb44daa1aa40bed468c96ea70975395e29d564c5fecb (by decide +kernel)) 
(chk 8 4 4 3 5 15 0x09f086a6441aa56ebf4bc9d9f649862a0471469411aa814ca9c29daa951525855153b2c29cce0cea7ada5e24ca72174340d2f5b93245a848f886a8afb1473b5387da76a750d0b3680d4e645a8c50aa4af18a549b423552518e64fc8d9d83fd44692648d1f610e41bee7e46aa4daa76a850e1681afc25b0d9da9d6e2341f4854c94d4051a49aa41ccaf2a6868b11643c0c2a43b91aa79f8f26d65cc44ee865b9565192a14ba6adc15ccd0b28c2934d56d6e988f33b5f850bf43f516ff0c5235fa2fe930d28d29254ab89850ccc959781f502428dab71dca327e5b61a2142056e389f652b521a9490d4ec94b553127aa457a34282bf5195246a1a95102435325492a98aad96077979465b0796288cb14948d27d5483ea5234a050d468692052acb1023f9624aaad4e97 (by decide +kernel)))))) (br 133 
(chk 8 3 2 3 5 15 0x0fb41d135046085f27c8313e5794a51ca5f60cb370a68328c9726e4192e97cfd1b5060e1472d17196aa4429524b983350c14fe730d89a06a10234bea95190a559164f8a34ba544b902252b728c6aa5e7e12951d5f071294c94649cc4c1254608c1b6a769786850652971294bade06cb096adc50d37b8a854125652254c1a04d5207413fc3fc9ba7e4a947294654258c352e2a50d11a4b8dacb15f5963339306d59884ca6acd4b50d8d8418fa469032927227c814cd3912f3f94c360ebf (by decide +kernel)) (br 127 
(chk 7 3 3 2 4 15 0x0a33f53121aa0a631f26ea1c3c5f8286b6a69833916f2916f4116e60cc498b163e4fc9fadd3729ac18cc0c2ab5b86aa652a821d53f0b8d2e7f5927f41969378c956608b740ca594c4c2dc831de32898992340e4f6b1254a3305138682966f1907b4667e9b94b294be06cb0609f4952a53111a54d4d4e14d52ca45385191aa7a6cc43f9195454f390a9a6afe071b (by decide +kernel)) (br 130 
(chk 7 3 2 2 6 15 0x0d521b3b21acb0d553b1c0952858f519e85b9b4cd9a9354fe5a86c7c0da628faa931c28ea258a0295539554357e40c9f4484aac49f0a925543391429ca5a4a9464990a5bb1e0e12a9ccd50312a5bc35821969ccd49cc0d4b1b0a14bd432c42767ddb5436ac7e7e65a362a29dcfc2c5435496f0d27a4296f1b8387f2a54b2902c4f644c35464d5294bd6e12f0d6585353f1fd4325d2b0d2158319 (by decide +kernel)) 
(chk 8 4 3 2 6 17 0x00d654c1c27f6186b2c868639b4a325ca9538a70a7256730d9d9f6077a6aaca1506071f05f5084f9396084a8fa46e06630d10f4694a3f9fac70952349aa9538a540c8965c6c27e3da9d8e96a12254a1818a12966a2a48b1529713b25d3354a9c7d206951f641824df63d91a4192aa92be0e4587d22d37254a74ba84468508dafb4ee7e097bacbe960a99ba54ab99cc61a02192637c1d8e81a845494242cc6360a140d1a54a962729 (by decide +kernel))))))) (br 128 (br 130 (br 99 
(chk 6 3 1 2 4 9 0x0a726ca115b38a3207a9d255214db0460b5443d1f4bd370711926d8226ca3529498396e0de49c1ca526cab285531b (by decide +kernel)) (br 154 
(chk 7 2 2 2 5 11 0x08f93a8914eb0a6f2326e5094a29d3b2512e4d94e47d3729e461764a48d439c84f937232948b4ea8c29c6d4f52a25536558a726d3ac10bf26d3a4f52d0975f94e4da7646b70832fd3a628ff688ab25aff54d52cb (by decide +kernel)) 
(chk 8 5 3 3 5 16 0x04bcb92dd5312a4c9365ba8662d67545532a64dd0cc596c6ca2a5e4dcb929676a591b2e4b796c7cb39363ea86264b75249b29cbf136b996c8c2e49bd0c994a8a94f537264b914ab750ecf2525a09fafc1e6e60a8a27c959c8ad86f5491a4d8a997c1c92932a524a32cb93565e974e4c1998c14dcd506093d3ea9ab31b2a6978cf4592f26d52cba193924a9c852cbd966a8cb1724e93f1f5b97f5b13a5b92ec19d8c550ca9272a19f45f9722dc9928d163d94e5752a2e4b7265529d2729b9528d107a48bbd848da6e872d91c84548a98d84ca344badc4c9464e93b4f54a0b952d0d2e2be668b0214494a55899a9690aa2a54baa5969189192ea8ced4550465ccd7e354c104fe5cd12a56e50ca95454b3b48e3f17 (by decide +kernel)))) (br 106 
(chk 8 3 2 2 6 16 0x01424585091341558a12248d53937232ae9c88d1fd4f3b09a93f338f9963f62613d4bcccb74d52518d274a19aa3e92a374b4c57e262a506398a4abf07d9ea4a53d254c516cb14a4496e5c8b74e8b733d03438794929625eb64acd4518f63596f3d4945066a40a853126a536624d682496971f11a52d495866a9ec4c52d418f93529651a0626a4a9e471714d41e6e44c9a92e5bafe2e20f994e47b272a4a7a9b116a088113daaa74a14e57e27e3eb707b8fb1445c95285465b9575066e56c9b2ae3f3591c0c1faa18b8a747d138784dc0e6ec711646c974c48d931276871713165a0f2f8788193b7d25cff9b83ecf4a127413b55256fa9c9395ae7a8d07d556bac522e29d0726d3e45adc2853b468552649dbe850a76ba0f653942abaa9619ecd44e9395749d25d425c87b4dd0e4721 (by decide +kernel)) 
(chk 8 3 3 3 5 15 0x0287412948cc0d210132b7a0a9b230bfa6c6c2dd1aaec7da290bfc3e8c53c9315151a0bba067a5ba6246b2c29e4a90a7a8dc8c50cb58f99650d2c0db25658a1c7e474d4654a2645b5331f4948984e92e995fbf42d5234ed5d3463e5388d4c57eb71324694e2655e5f96153462aac9923545979432664a22e62cba0c5c4951355a6e26689e2c2b71f52d332f2b61433926c4e89d5fa2e46b713250b042a626cb7f93b3f4919fa4cd233f5569dc7c90a8a609fb130af99a0608d7fd0d3387851a74a914a54a3632cb0a92756165813daec8ec29d928ab1428d7eafe2f35 (by decide +kernel)))) (br 79 (br 83 (br 131 
(chk 6 3 2 3 6 11 0x023e92cec9b21afb484908852dd4212a857d90d46c49bed5329236234a14ca5287c8c998c72767231d236684ab049929523335361f68da4d23484995488d62890d6c86a7254cec57e469dc6d6f05 (by decide +kernel)) (br 96 
(chk 7 2 2 3 5 18 0x09ba3e87aacff13a3c92a06f4d4da2ea14992544d906a52743990691a064eade3f0545c18c1760a2370545e3eb79ea843fd3b9b85fd0a4ac6cb796e9bce4a8a8a9faa69da732182a2f0d20a8b902086d7e37054da46fb24648df6fd050944958693a13b0daa90245d4b19 (by decide +kernel)) (br 82 
(chk 6 3 2 2 5 10 0x082c7c7d08d8bbed192849a83ee1f392151a1b49aa24814188550b549d90f8da2e48c9d92145c838dc16b607fc8e368f96c9b81adc9da468b82865e8dc5df6fd (by decide +kernel)) (br 91 
(chk 6 2 2 3 5 11 0x0aaa72508fa4cc148694247e1e2fca11425b43e2e14243da290c8e0b3b40c315fe82a6c2a6ff45d7e87a320ec828c51059ea84b6265375b91c6c5c93a4ed030ff1f4691b4194289 (by decide +kernel)) 
(chk 8 3 3 3 6 16 0x04a4988da94c5c5493a0954ec84a10b6d191c143162e8113643d1f45df626a46a7408da158b0f3ed1a61085234517daa443e5e8b9fea19891b47c4e90d5490a20e2efb41442aac21cfb45d1a42a85120da8522e3990a17e6a46a74b92549aa2447d2543e2e81090b150aa109bc860a3fe2e87aa646d51313688fa63094e50f10aa19189ba773148d0543e5e247051370f2864a4d4a0b54812848b8d54be6b3113526cce9788d4852d1cd53237d9351f696c5cff1fe87abe10f6ac8439b447f6290f4e4fa1cc9b16c831e5f6214c557d43238d84351f879f73509ace5aa26a82c6c40e6afb4ea348126a4c5aaab285129908bc8d5629b238d89893545e4648e76509b51b8f886a1f2f26a509531b0a9204a19ac8c36a5e8dc5df6fd (by decide +kernel)))))) (br 127 
(chk 8 5 3 3 5 16 0x0264a32dc4ce5e2996f5b3592340c2463b1ff16a3132609466b14c99a0d5626a29aac46450902a5254ab265319aa9a4c6a6838dc7c3ea0a10f9aa94b5a184de1e50ad450a3eab2871b4c92302468150ca5520bf0f48c8552933437e891a8448d53056a856e6a8196b2346c2725253942a364620a86895065ad0d0f5b836c14852849920686ad426a8d9b50aab60a6c4ca4256c834843e8e24c90690945168589913250a14b54d94954c059429329cd260a4d6335b18d948592b761284959a8336e32968d0e3625a4867250add434d49aa65aa4cc5090f9ca834347d197e9432871b42d465c50f42c10699b8d0c526168fa8ea9a66fd07117eaa8b89d23f554ce522149d2548343d2d4cc6d3915b4593645e36d598815359a1bf420e46b70aaa62a4ca541a1a8e91ab69bc2d2ebf (by decide +kernel)) (br 139 (br 143 
(chk 6 3 2 2 4 11 0x15b4bc13ac5ad94d4d532282a56a9234d5fa60bed432629185fc26833b24648d56146fb2dcbf1572350c7363 (by decide +kernel)) 
(chk 8 4 2 2 6 17 0x00ce25d2357929549720a0c9632464cea12e49552bf43894248d5224a96d1d235c8496874152846a9497072a998b549a92a5094a294b9285aa314a12245f254734c82d502994d4a51ccb92a29aa62d587cbc283718290225e91ae5aa2163b8fe4853d575067ed054ac118a5c82a66a6acc547224a3a9706486db1b12e29523628a0a5ca548d7248ca54486297292d06c6a328a548fb42e5214ca155885204972a5461317ddec4684fd2e3ca52fb48c6b28a8b50d0c1cc832e456116a1a1d5cb8a4640a8daa14655935859f6cf092a524993d41a190b51a5ca091655947237e94556c7340c346469fa5a4d61a56e6292cec38a824fcd625d2540a1a5cc2d6e2437105bd9e9214329a1d5c8784ea646d9a8fb948147352dcbf816acc636bf (by decide +kernel))) (br 130 (br 160 
(chk 7 2 3 2 4 11 0x00a16a90a8d143419fc97a871910a9b1554e64220e37ceca1d557f8f9213449cced4347e4b5918e85a524e89b42d214649d6091942c46a1692b4490b1546a5272928ab2751f4c899a16a19b49d60cd44960e5f90f49492b1d210c2879a290c7e7627e8fafe06b7 (by decide +kernel)) (br 96 
(chk 6 3 2 3 6 13 0x06d2864acf45088540c81a8413d4ad104fb8a567b51036d5e6e23e1371f2567b57a8cd4aba069ace45bc844ac642dd534ee428ca6a2549912a4cc6d194d51f27c347da3e8c91f20eae9d (by decide +kernel)) (br 76 
(chk 6 2 2 2 5 13 0x09741c9aafc9b25491a36b18fa9c89fc8c5d0c3352ad8a4a9124e491945351853613aadafc9b5bc849f83ca7f5791a522464b93e6a1cd6ea104ac6c9e48ec6d1 (by decide +kernel)) 
(chk 8 4 4 3 6 17 0x0bf1a250d5cfb0ae0af1f279063b9f6a52243e97e0a5bf926d154827985364486f07390c8c13d3646a95424e8b54a85ca345792e39890ce473aba848924257a74850c2a92522e35d556429cc8c9338c1c2a4c5839122428db1423642b91529b13356e0e2346291a42c1c38a5cbaa1226b221ea114220ea1548fe4d93d260c52e48d2a49b9090325a46c85435791b54214e2309722349d1f58a1f48d688d1528ac93525d8a4a9c4d111a8c4ea4205cd0d5b496168193d2e49448483ad86d4594357918a19435720e364ed210a1a7eaaa8a9cc2e5292ab650e361857790852ca5219193e0e12fadd5d3b8f841c6d1849e8d0ae8524624292e0e0ea111631d0a3e906a522536b7 (by decide +kernel))))) (br 133 (br 82 
(chk 6 2 2 1 6 11 0x00a0cc52d68c8c142c73ec9daec943ed3763c64a6c6c50ac67d923464919f65092b399fca460a52106852dc41b05374d94128df73510b03 (by decide +kernel)) 
(chk 8 4 2 2 6 15 0x05f906b73f50704f98912123495425493afb21a8da86bf7e85057e4492a8d5184e87540afd6e60cd40d157d04839b8a4cd440e123ea7296cdd02215030b70e525246928f29b9ad7e4489741cd53a24abf2b651d234b66e495454dd2f7dcd5562064f0a94dd365f93713e63358da1a991235f92f55c2fcea9d2b28d254b525d230c1becb52352354925508b54aa160e152710cea114338ce454972103434fd424fe6afb1579aa6323505fa20eb6902395048692eb909546b45462fcfb04b5f902418af50b444e66f031365a85096b0740c345f9f698a46aba6f354c88d10aa12d41312849f3511698c36863069cadab0ac7434c5419fafca1886afcb92e6a1b444ff06a196a8291c1d6f29 (by decide +kernel))) 
(chk 8 4 3 3 5 16 0x04cbecbf212a317e5cbf42fca12e51a38c1c2ad32529822ae1e8c95983a6c50c9b7da4a284852d4509728d2945c94a9b838bf4cd23505fa4363213b83a4a494fa7ea1a8cafd472927624b0747c8690781cdd4227698c7d5649539435f629b3756d3110d60a6252bee364cd2512f5091617e50cb44bc73379dc344d57f1f09b2dd355fa3f0310d99a064b90d98a3e137b6c3542ab13a4b9465c8369c420c6f38a6d520fa398c1c1cde4992f0d47c4dca986cd5421fa3f28ca94d4989432552bec2fc9518e52bee0e26afb98c6e525454149521050956972a51b3061a929392266a988494bea5a0bee1e0bf26eaea09828da3f35252a48a2c24c14a48d286aea0c0c236aea0c1cab8ab2dd7e5753650446a6a55d8a5bafe0625aa1234abd7cb7314a0a5c4caa60f210a196f259a8abd7c8b839358fc3e46d5 (by decide +kernel))))))) (br 135 (br 139 (br 83 
(chk 8 4 2 2 5 16 0x0205aacb0a0aa33f08d3595641a95aa1b45599c54b15961f551435822a3357ed3c4c8465624cbf486a8258b2c9a9625cc967e12b0d54cb931e9a29725484b2c654a27f354b44d64b416a86a858552d59da5f3524ca526ac79884a93a42c95214c45354b1960bec7dace44963a8935608a13154a90842a9465cd4a6abe5888525a54a7b1c55d3b9a96253e9aa998c6c8d84ea04a9344c1060d9ea30d5245495662cc4afae71965ccc496cf23 (by decide +kernel)) (br 95 
(chk 8 3 2 3 6 16 0x0264b1564b9a1ccc505575895225d42558ab3dcd412b41a1c8c58a667f8a1a1a8cccc4368643517356789aa324f04991a7b58c34b99f90b2a44a903334644ed5154cd52e26b431724ccfe4219eb1093564a95893b9ac344695e49916ff9893b4b5330952650aa5b3d3123556cb14f658b92adf626646a1c9412b41545214c55e0754aa5c8b5085367a92b3d3148d0b22d56d514d9daa63d90d14386aa499274a19a8cb909432864a25c9d21b3b58d0b494d598898a2ca59812973f459253dd0e46b708558aa25493d5644868749919351aa4ca5442a2c9aaa6631b (by decide +kernel)) (br 101 
(chk 8 3 3 2 5 17 0x02628c810a831b66a495faa507141a7499085529328da181e4be715be7624a9a9065fa5a2c59e669da96ab052932794a9022ac814489517c814685c66a9d11b3569e1ba5411a5f988544bf314642fc854aa914a8c9828141854a624c91a44d0c2f8a92acc1b3cccf611a8ca94990ea41984449021ec8146aa516af1522058a28290a94fa4b5693892a828b4d3d2f4ec40bed4bb788b4bd21255310fb4aa4a3ea629091aa508d9887b90aa5aa1257e95296a42536324bd194858aa50a9a198b0516f25473466828d5c8a94c5051529f9833516a990992366ad18694f09aa04773352d3b55a5c4f4184732154a8d4581369a894fcb122c96a4a90a323543388b34a32739890aa523640912994187ed3d26126448af468b52bc8541d0cf613ca3d0ca18fa9da5a908a0b54d198d3c68a7ea88a52a5aa5cdfd2eb7 (by decide +kernel)) 
(chk 7 4 2 2 4 14 0x0a4a04a514ad14c4a12544b87b4bd625498a5593f508a152bf434662a6c6c7e93231d4a4b953250854b94aa0ae4344b92554a58a9ac10c721c7f25d564fd5212d49556a111ab9a0831c879aaac9729662d5 (by decide +kernel))))) (br 133 
(chk 8 4 3 3 5 16 0x11b098abcc6b382593d2ecb12e43a6cb3a7259c6d0c28d2368b9884b235373fc814bafca3a868ca4a17e654666252bec214d5496624b96ea1139a187da04a122cbf16282d246597e9b96ea1cc65a0a525e9acb8ccfc4d90e45833d9638a5eb1266c25285894a57b2e6e136cb5c96e1328b59c057a2dff7fa1972117435bafe462dc5ed96af13598a72bf8d94f060d069d9acdc679374cafc9b97ea1237430279fccf4dd9c59d6252ae64ad109297d0e6a9825295650c2a66a19d4afd050cd54a82b049fadd36c7 (by decide +kernel)) (br 145 
(chk 8 4 3 2 5 13 0x01167f25c7e8acdfc95a1a0a92afc98c7c52cab7fa93131fe1ab132fc50c7e733f25a0954ebf4afa094a27450afe6a304994d815343a59131435896f4ba094f3512a419495f94f317f93d8282657f3127b058db449ca629e84acd5aab985c9424a94e234a72855259ca72a556d527a4d52ac1898cf12f82d245760b394f54183827692898a94fc6ad05728b05ba85aa3557e355733b1822760a4ca6caba92b3aa66aa7a5cc6e8721 (by decide +kernel)) (br 130 
(chk 8 4 3 3 5 14 0x1434e5510cf4eed69fa668b1422a2b4dae1a9faa4679322c2b94de764de66d110d6ad4c4d66619f432e49b285a325054b54ab136c14d6a2a08aea6f411830d4fd359dc7c4352a2d4af4d4b113aa567952272bf26d1f4dccb50e772113759d5368a7247e425395314390a72691435255390aa2a91622c6a250d5390a72950a72e94a379535796ed183951162539522c6a22a6730da68a8936a1c3414ea1c36a2d160c6c5393b83820eb249aa3072963604ee7ed5539ec1ee361ec4aaa642c6d4e4ed1b49c1ca55489ba3e20cc6c19a8286661c4a19dc1c9993b839594d63ec14d850c7c47c936091f52d3697c6d6ec7 (by decide +kernel)) 
(chk 8 4 2 2 5 14 0x0a6d4432d3722e37311f6a150ca888b96cfc256c20b0a867efb9c87db04566f73122e370d13127e25c8b27a834346d9683c841533b83b1c11b358ca9a6094d4c5512c4234bf9aa9b19549a20a15866aa907edecab152cb9a8aba0cb426f392b29aa72a0cfd97212824fc9ab3e42d504e4b69d90a1ac1898a18d561c954593655a5f2d99826d8f353441aa4cd1d5389c84a71215254331d6297857b062a69767296bf08d5497e4dd0cc79acc44d9a227642c11965391a4c48da194929cb963d3636ff (by decide +kernel)))))) (br 156 (br 130 (br 96 
(chk 6 3 2 2 4 12 0x012653912438ea5bc0cc714e7d8ea41c8cbec839d499a0e7da0d8e0a3ae9d53529d2a9d0da1b49b63d3463a364acf42dd36a18a74dc778c87b29d352dd070d (by decide +kernel)) (br 144 
(chk 8 3 2 2 5 15 0x02849b2ac5860e831255098a658ea46ca132cc5419ec5b91248d075487b639064aa9c418a7c6556ff053cffada9c67a6a4cafc67b2e664ccff0cb8cb3e6e5660e54d6b33c41e8b2f7d82159ca726e29c83a9a948c9725091662a6b55116b3ade4614f62a6a4197f5b48e761531ed165799e4aa74a9a8337266d512ab9a1d7420d4e14e634b854d7c14f37afa87594be0e2bcd532ca32b27b6788316b979ec56ebf3b2567e1ec7520ca1c1d3f5b856e675f2dccb4fdff0d (by decide +kernel)) 
(chk 8 5 2 2 6 16 0x041c6d1f52d4a44651a2869bc8d25464ff9fa844cd3f3d94e7f8979c5965b8979733f146cf2a24a91605350972fb27f0b22d3bacc1c97916b794853a9f5120cb722c7f0a927450d548bac96f071524692b4d8dc342744ea64771b49510d3a98b51388a51524a92e5299efb0ff3392a12e7551a36bf17e56e6a4f64a4aa6436adc3153217e6d5b94aa750c0c678d528ca57d8b74193f2954e11b49936a1294175422a52652d444d8ce5292a49c2c2770d948f6b783b1c2de3283a4a19733197375360741 (by decide +kernel)))) (br 148 
(chk 8 3 2 2 5 18 0x1131675462644d0648c50c4dfed142c58c6896d7d8b8cb4955b54337033537232feca60cd155e5ab69f626e839f6a163d0c3ed41284b752da34f85cfc32b23a18b4a94d508368b3c2bdaaaaaa668c8e2627e285579196b52d5732ca596d0d552974f3ec25aa5a1aaaa793f7db444fd427db1e17350a2c7d0714325af8c095737858a19a867c4d1f113a0a0e8fafc67bec9fa8e4ea0f37b684ddfe4c94a7db441a2a59b9974106b3563e839f69529e9a5b52357e7b0314213a4c9d5377f92a40c7b29daa4687b29c5b52f2dc6753ec2539a32d172285aa3d90653bec57d6b4bcde7e558d1a693f31caf2dca1afc4c95e5bdb49583828d13b68f6a1196ab1aa4b5feb91fe579424c88b55a0d9f0d13350c83678a9b3e6e9f8a9abf3d4dd4341e4619e9fbfd43a0899197430a1d4e0e8310346cd5f721 (by decide +kernel)) (br 145 
(chk 7 5 2 3 5 13 0x025e50b554d4649689d98ab8cb5194091a3fc55b5543354c450d36469462960e13f5c53267cd5317f89ba9a991429fa9455d167fa373585b4419f3550e2630eff8c9327d8c52df43142a0cd419e5f94f354ec66ba02ad1a83c4c4e7a5060f212162beabafc5b97f256a919a6852c6525a089d534fb17f1f9a9194d54f03 (by decide +kernel)) 
(chk 8 5 2 3 5 14 0x13340c5c54d14dafcc4c186c6c40e6f2110d4c4a698298cdd418f84ecd46acdc226ab9a96e11a750cf5fa6e9fc4edb4190827ea9a85aa0cfb8d2ccb9a935558ab4fe83139689ba7eaec84236beaec0d4327e13aa523626518aac4d4365840a7583350a752d36320ab81846db4c1534bf9a99b190831aa98a84ab63cb636ff26e1a21b6db25638fb25e7e8d925818225425f9831b18225b13508b6a93257db1c92c0c18e3eeb6a1ac97f3f6a85299f4352d5b1525f8ff5fcbfb09a33f14b1b0c751df7253066a1fe83afe9a196abc0cc7065dc47fa5c4d996cf4082acc74e943615287520d83358c828d4ac72e4ff2acb09a3250c150c6499a6e92c0e830b (by decide +kernel))))) (br 163 (br 127 
(chk 7 3 2 2 5 13 0x026aa1a6e949ab1315e4d93a5355220686a5f194a44a55f174b556cb0859aa5296a6285898d453744d0b659aa90afc0bf9ac4d317ea168c88cb3d4d4c5354dd2d42d3f48596830659faa55363222ecb2c5212854f96842aa499254835f9831b (by decide +kernel)) (br 145 
(chk 8 3 2 2 5 14 0x058a330b162ab949576829f88dd665aa6943109504975895efd26d9e3db4450542142fd5264a143418c850acf4b948a0a7afd62811c269eceafd28250a62d51fa2a48b41a62b75f843868bf4c5a08f77f0776789fbf50f570952a4f6bf7d894906bf8d9814945754d5fc25290589427dafe531ba1c5ca1862afd372ae2548b2be861ed53136a845c4c9b5ba5e4a4c557cb72a42baada2eaecf83857cb47b8dc8435652a0a32989419b9828396f03 (by decide +kernel)) (br 139 (br 95 
(chk 7 3 2 2 5 15 0x0811dcaf22c9315296a829725a4654d50e1a83156549354a52d2869721a549567b589414a47d4c9192962c29d2ae82a1a93350a1c4cb45496250a7f293abf425ca97d8cf5090b98a861f4a0cc507251214ba6233c7dcc5565c8af25d42d50fd4b5254a5434852e26529a6a62116b12341fd1a45aa41943ea052e9941adc969071b (by decide +kernel)) 
(chk 8 4 4 3 5 14 0x019ea131462850c9696b526614b7ea87330ee6797325a0841adcc59aa53192b6628a52a54d495313a83b266831074f08344d3152a1a58b3c41aa694a9a1a89aa9a8362a622867786abe3213394a9b0d5a931434434ce8318a4b61a92a6253d06af55b2c295fa98a9a3d98221cb120d964c4c1a18878d850aa4b10b64ca96830be29854a0d963da5c0a77b10ecb1ecbe939f8a9314d52e4a52aea1a0c44c6d2514ac14c4fe4d4a500ea8141bf52e4683d8ce972067708133a0d5650d6a58b2c1cd4d21563355254b54b41ae43b8c6a1a859efb (by decide +kernel))) 
(chk 8 4 3 2 6 16 0x0434659192e5fa90ccd130b52dafb2861a90c1c26e423063620c5f898a65565b84c4eafb4b551549724cd3f52cfb01bd2efb4dd5252c7b3b9d51350c342acfe11b54bed13419133ed312dd3f46c7550b1c267072668da0e5a89a6e22683a0c845593f25d425bc0e52d529241d4d2965a26eab9a845951b6c357e89949142d117f35928d131e620abdc5022c292906654bcd53116e41a94c18c9250c12dd2d92b1c65c0e830b (by decide +kernel))))) (br 99 
(chk 6 4 3 2 4 10 0x00de33d319a926d5464b723e909424cd3b6094913542a3290b06361211dd526f26c21636938391f2769ea6b1b5bc148d894c6d4d8ca0a26244c6d56ff (by decide +kernel)) (br 104 
(chk 7 4 2 2 4 15 0x008b5f95f434f60b2317f0b26e9997b8594a14a56e67053fe42cb0812dc8b54d338694a1425b94b059092913a5094acf42c45ade470712943442cd57e5096e5285496e29d6183afca153c7f0cd83abc2347d42a954d82890929a1c8c54d0aa50855fcc4a7d35ff1b098ac57e7fa762a73551456cfb1ed633129d07033d5b589433585d0646fd090c360ac1 (by decide +kernel)) 
(chk 8 4 2 3 5 15 0x01632d465312264c425e5298a7ecb17e50c6c48e62fd2de1646ccb13a369c54d82cd413a54bf5619a9aa194588b1a8c1e368f89a9074d6375182820a9785b2cfd46d4d8c91f42cff1334eec2285aacf2c34d1514096e2a26928516a9a6707949830d0a18392e9988122d9e19ea9ccc0e242bed335491707266d513a6586f24e0e2154b1b3048dade0a41cb72f682a3683a7ed509d284a90a9bdc4c5eeaeab46daa17eaf2a60e4156e8b306464144293a52a9e50c6ccb2ac97435ff21 (by decide +kernel))))))))))) (br 103 (br 77 (br 79 
(chk 8 6 3 3 7 16 0x14349441e72235724a87b5783d8c7334293231d5a10d41a54ad5890915983c84855292f256418e76f8cca42447b254b1839256a80f25f4be1a36a5582428c12428552c149290541d624146d3f582354fd5c873568568e6b9234814a4fd8cc8c5c8b983858a0c87a951d285824285891a5313586a0c73568c126a7305f50982814c839942fb066a055e5690a833d84285356a847306316c8563a351e1328b2447b3048f21a855fc2c5f859d574b4732b4be6630441a65024ac8147883242735ad3b085409ec8f1825790b2f7d8b394c334a1182ad8490947493c053337027ab66e4250f4cc849abec3190f1024290c5b29cae46ab (by decide +kernel)) (br 99 
(chk 8 5 2 3 5 14 0x060c741469194a3a8d26a204752dca595857a34b7489254dca55689bcd4a52de3aa1146284b7489378e899a355b1928647582294534755a1cd6f0f296346724255a478d15195992a3a6a8569472947535043c2e66d59b82b54a5051b0b1339ca4b1d26692ca63216f3950c7d4ccad16e50a4a56a671d87c4c476269b889c2e12ab102204d52848f1563c827468e6ad9a88f41d2b5284b60e7ea04272833d8e610613cd51a90ab4a19fa3f502af04eb54f640aac08d214ad5aa594824a90ccd2b40c1c4368ed5095a054792a3290b0495a960afb (by decide +kernel)) (br 104 
(chk 8 4 3 3 5 16 0x015599afc4cd7f0d4acff127958a512f5292a6d097ae50a96a3642484234c1428da3ea0c7586c144a57e4bc8290697c9eaa094a6e812648b518952343e90a46a65063aafe72435374a45666e94a1b0595c2ca181ccb71ec99a1c2e5a0b9286860bfbe943439bc2e4a0a65c91b0b4365e099aeb2c829629ac94ff9985bc2cff1fe2de9d2e52d85d0d3395c3c106a54158227f4d575394b47359cbf5b94322c4e932915187fd749d4b657231fa858a17f8e613f48d7e810d64ea5a4cabc752844c942b79a93f2849c8ff1cd32b7272b94681fe96adca391a5c3fd6e4e9468d2854a48d0f4952d4ad621022de465f942914ae531325689820d4ac191886a0c9182a52fb (by decide +kernel)) (br 134 
(chk 8 4 3 2 6 16 0x10544c3ba769fa6a89919096abcde429de1683226217054d4a1304eeb3ce46a9213fe8e41519948609866aa68c1355572b23249895cb4de0fa25d62499572953432d2f96cd4ee6aab44ae6a82a76a6a5f0f06f2ad9642d130ad2ad97679c88d2c50ba6a5f1d07f589824089c99a429dc811aab5a6695cb5564fd1d5f8b15ad334761e99020d032965c242c6426a841a73194858205cd656b9c96298a6b2b25719858579d4486872b978952c4d504ba54b96a8f6429328394841a26b128689ca52f24c4d61649896ac6529556bec1212760a25b05589322de5f5da18b151a3a2e5352bcaeac66604a56250dad35999464ccad192bab72524cafc5193250821b56671d85895ca4415295653526656205331bd3526ad52650687ac487afc7ea6a4cabdf68b (by decide +kernel)) 
(chk 8 4 3 2 5 18 0x02c53b082e0d3b2cccc2e4af2fcb12760b430612cc3c5ca724bc2c4e32383932fb11332ca3b38cb44c4a62682986664164a0d71343d3221e59459054d52926a2a289ac652ad43df6354ff0cb40891a0b0b24daa468fb42c934a532af1070a70b485aa9489292e85a536765842d9a8142ae43a825df6831d4a61aa83becde25c6f4582470b41c7b7db543fd06cb96885a5a7fa520c64f3da0d193e899b2d231ec97468458ff2d1f5294cac458a1e162b909785b54a8a03359682e5f685a66b10a1bed3358ca63242c6abec993c87da5d1aad20a4650565a8c28b413e9aa43c4ba5339354466de528d63ea5b25b3c4c2c481b3898b2c7b1c4ad37a5e4b493216d57d889abc854caae5695 (by decide +kernel)))))) (br 125 (br 86 (br 145 
(chk 6 3 3 2 5 11 0x02bcab4ec27f433f9fa4ac915595e49c5c94c842766a8c9562ae4226a8ca0cab958e69f2aa5552b1264f8a158c966a1ce3303 (by decide +kernel)) (br 144 
(chk 6 2 2 2 5 12 0x00a1a18de46d6423296ac44f98e8d39cd4818499fc46a510a8192f4e459e72509ed1a0cb2ed6493a181064c9fc8d3995f431035551b399a94a10397a8657d465729 (by decide +kernel)) (br 73 
(chk 7 3 2 2 5 13 0x0b90e2509222267b21c7308d1fe2639a4b032452b3b9311c4b9494544e241a6a92c64a14f8d5214af0a8c3606a590a92cc52b290731514be5250e4a6d81864c65292323995f314a87f0fe732bd3e20d1b17 (by decide +kernel)) (br 79 
(chk 7 3 2 2 5 11 0x0649a519117a8a3292c0d350859a8fe4c829a147f2788514c7f3d91a732e2aa9563f4af3d8a1cecaf23535958fd4d5439289294b334ae321ec2a292d8c9657cad351ce161fa8194aa1a6a4b2bc2c4ee279ce2e83 (by decide +kernel)) 
(chk 8 3 2 3 5 14 0x015643ccc4b88d5792943a0c2bd0645d332bc9e731512c51796a66162429ee531301d56319858494ecc913b4b90a7b4e6522951314c8d24a46919234fda98a8ac49189aac8f0e64291e1233512948a952e8313252abe2e12c9483f8a54a4b5199a9195595e6491a8395a5412b31235538b8b7c5e529b969928734eca794f3d8a79cefe8cca66622e9494a852248d2447f8986acb53550c58c949aa4b1913550cafae91b310915890e468873d854c7ba1a0e4aa355e13bc999c7b55ca506c71358c91a151aba86a6ac431c955891b3532463a96622344ed173fa32970732945291a954bb2c99ac24cdaa28f139ca4a12e56584236d647ce5259daae5249494a2e92aae5f03 (by decide +kernel)))))) (br 101 
(chk 8 3 2 3 6 17 0x02bca5488aaa7f6f0a5579324697f3985ca50f01ce671944d3b1924eca49dcbd5614794a16833256a28e64a3c466ba42a26ab10a8711e8b58827497256171944c38a72459924aca464cbd5f0d0c5dcd4b498a88935765a9ee7d312f74fa99739d858d04a0c65514a626091574ab58c4e6a2bb5125e860bf3981f1314e92a5c91a732955f4316a4ca4cab8781cc8b47906b124c0c65aa2d3147a9410246a1e7352d3220d22af0e6429fa28a859aaad9317156649625a94a9288d09147ac4c909741ad44ba94a8939534a6a735f4956799aae52979514a4419173506d8ca6a46b262f031265588d528af54e5226aab294af14a55a6a21b3333c167250e1f21 (by decide +kernel)) (br 95 
(chk 7 3 3 3 5 15 0x083a7d473247ed3c4a4d5a7ccc998b17ed4c21b071fd354965287a2e64cec27d179489183a4a64c0c9dc8c4693e10343daa714648d0a1dd62e91bf47e91b07589cc41d22878d5234fd4f9254a53523489a1a87b549927692a43075090f5aa4c4f9359189f4d62e8792912287cd626858731168793e39c5c0e63fa82919a93b9cc0d219290b4cd2348439c65822127343513129b192da9853918c989c5dfaab (by decide +kernel)) (br 92 
(chk 8 3 4 2 6 14 0x00a3c6506b11194094a45a5c44d038caac52a0a40a4c22d334e5031ce329f22e6052d276570b03464640a0c735788d13a3690346a0d3e13a82a0c859169f47894a0a8b4287f11a9d27c40d1a409c44168685286a549c1c4892e8689f4e8a795f214954113aa0c6526215565341b682254419b69a40c64535070b52b0425b1740c4b5630d4191a48c52a4646a54236528ba5691a4b0355892a530312d50c35264a52548c2a32986a2e919fc48e06418e69ca353ed5096c5d3e9184188bd45aa91cb4acc94a6a4562498274952156249db4814e45ac8f4bd565791623526919492929a94927174e54afd (by decide +kernel)) 
(chk 8 4 3 3 5 16 0x024642d290276870d94a5a85a0c27d2d85c8c8d8392305b41d434b4972be465062e8325a8f7eac4932424c885a0d4ac102c8fe83294408fe3da153e4a494c8523499514848f29582b508d3092e10b0d29440e0e7d4f9924ec3f97c8743d2344d0b09f2f90e528fb2505f2965291a1643c1d0608d44c7f20c42cce910eea563b5458a65564989327d0b2061fd0649c1c17d3e49a656a25283286949ec6495689a655e126a520a52abc2953d3693a86aad82a1 (by decide +kernel)))))) (br 85 (br 101 (br 134 
(chk 7 3 2 2 5 16 0x01dcb12529aa0a388713aa7687a5496a1e43d0a810754a90297867ce6ad2044671657a6220a6593d1d1d0e657c3e662749728c87a144669b2795898cb6762c52b89c5c4a86949a3a8981ed3741a5e47a5681938810e24a9a51d428b91a51d234a325293253134b8ac9a606b513344c95a1e818b8b14ac41a5642a049d94842ca677090369d50f2152a214a98de95a67350ea429070b3ba0699 (by decide +kernel)) 
(chk 8 4 2 2 4 16 0x0529272d244852744ed3549e9a89a668d10f428a0ced353252d43ece5051343d1a6b12e0da82c2cb14290b10685a956a216a54ca3c40844ad64e506564ac6f4766613b414ce4a9c83b9024494b3309724e95c2cda94c249d2342dcd24bd4ab5aa897205671223b902528859b6ab091bc40ad42d539b3a34d649c1b64f674c8529b4162914294a1b56e8c9bc8d20225e8d8e8369648320492c054ab50489b68246a651e48497c2d174944b91e4696a4ec66630312d4a62e90a7227305929171058b9c49693a639a9291229da572d20695a6a52c961628c7b25caf4e51a4d456a1f6712d85a32469fa8119287a727110f40e2e9135896c2d0f24e5054da992b9993b7fa1f174944ee1f212825cd3352d41379325aa4b033f66229a96c2d211c41b6071925c9dbf42ce25a0656b52651e95 (by decide +kernel))) (br 137 
(chk 8 4 2 2 5 14 0x058a5ab90da9693a66a84fd0b5a3d7e2d7353b852d23632565f86d56ca44d6322a329a093529ea5c64a8d04ef1d9283b90250afcc917e50a667303085a6a99236726a86a9374cce6521de3a13558b54818b96b0d10d2657e32499569394ad2325aa08a2a96b0a866b171428691e711328d0ad4e6c30b6a86b13a19c7b4893242946a10b1a0a324b946466524ad35504a5859325aa3e4a4b4b14650d505fa9510b9c8fd84a2e25a6b9283fc94a31465b9bc355221ab4f28cb737a0c94c247708322672494d56694d42c7 (by decide +kernel)) (br 95 
(chk 8 4 2 2 6 14 0x049d3b4dc1ad4691081324b74c64e20e7608b11d369e53c1fec727929411024fc9d471703d88141b353249d4f4ee2e4cc832dcfd4588b204c151c3422cc128d253994218292c250f9d8aaa6250c264e4052552c98962a599a92d6c4b6ce418bdcc52545942b71021cd8292c645093e98895a6c9cfd8b89aa7c4191a5c9174ab55392dc16e58965aa50a2c9990c8c93a329a92220d274d50a11e4190319266ae22e8d2470b14b8ba6690cd45364623ed69a93e2826f2652b276a9274c422c6f4a676938eca593d5148b91a6293dcd6e1228359c4764f73083a7a034127699ae6474d5a7a2c9e8d686a628091d4c522999c91d24e6b2662d74193a477324e9c84cd9e0245d1956836a6a8ca3e3a23a8f11f4198d3e4b03 (by decide +kernel)) 
(chk 8 4 2 2 5 14 0x03552591a84a32ae9cc8408ea8516d52b499306ae5196b0d31c2d6064c92315e9dc2c8d2ddaa5550d49c27d825b98eada68d52e45cd045ba9231d428b2b415aa550a1a999c8cb94a4724e8191616eaf948812548b52a864a22c3d8a556c0c4650b8188d2b4692e50bb18dc4d51956a464b182ff17285abcef2b099ae61a0c1495395ca04299325aa7c1e927568ce41541429464c96a951728b14a7f82991a955694645a5e5612f82a5285ae4ad16e589273fd292dd5a6f08e90225a77252dcff5ca2c8c9294764a46a5e56ad4a0a66068f (by decide +kernel))))) (br 101 (br 69 (br 129 
(chk 7 3 2 2 5 14 0x00ff1cd1eb1294b71065b8d68692a5ca344e8631bc79589172752f5b91d51c143e92a52b244acb2648494c9b7cad1714a4e9931d405338ca8614f8ba5629b19436863ebfc5f41ad41ce52131468da3eb249d8b89d265351394d6a73f4ce3a2346d1f4319464cc75febf0b9336331ece6064cbd1d17e5d0e97 (by decide +kernel)) (br 75 
(chk 7 3 2 2 5 11 0x02dcb3a6e87832c3517b9a4c234b73990d4850f080966427397852adc4161e4ed4ab910111ad4264663dabca094a46b262f43069234a55c8874748d5a84c9ec2d4f68ca434347464a6286a428d57ccc2e42e526b71191a057999ed5f2b (by decide +kernel)) 
(chk 8 4 3 2 6 17 0x02bc2dcb17f8489bc98a1a6aa0d5f53043d32b7398b113aa8a6abf29442ad6a73b26e0a3c5cff58a548ba42a50e69d418528b11cd1e5ba0c4b521a3a733782813257398734692218d06af4ee1e106051529cd5e2656f174359212aaf2642656e855a88d1fe8318c7f88ca62a0a970f8ba747f8be995fd0c0ceb917490875a192220a48a53435cafd3a64883a3a8ba34fd52881294c919c46a156a931193265620f3b5f90d2547f8572bc5f41d0d3b286bf3094308346ad49aa863aafc184b1205058bb250aa30be435075551d11a8e94b0521ac908e9c6ba46c6421a159cd3b2362e8ec3d621054748d49a744691ea55c8713f48d21e22e909851a64907435791902b97c8746a156b33 (by decide +kernel)))) (br 129 
(chk 8 3 2 3 5 15 0x02320fa872256aa51024196a991322b56a9d1194191a4883450a22e6337c1416c83688de8d5293a1294654a5b252a6d2c6f0b64e8fe4a9195048192a0c8c8484b641a94db1d4056a2546d4ca3c1fc45cfa8c91ac9435064e43a91a8b9177f902834d44749136add3a23c6b20c5888f20e3a9ca0341325321324891a39a1a3690d4aa0d5abf094a5680ad68214b2b82882a747d083075aa9f53a4ca02bf234bd8a523632b1020cfa8f1fc6f95a02b514d434b5469123ab25022823e91a4c8eabf23246a1ac920b2b256b508d2946f8cab52aa310e1d51d3e88123c8d1b49d4750d4c8c92651d30546102570819590d64c2c64a0a7b47489a028ea349490b495174193164a3a690812346d64a1680a3a875a846a551d1b41d8e64cc344ca74d5569053548d11a815c8ad0e68b8d6b908120e52b73554a97 (by decide +kernel)) (br 104 
(chk 8 5 2 2 6 16 0x00ef134251721a898fe858436527fa168d4e848a34951a49fa644283589e6a24495469330b45d464a4fd3fc418834e8fe89d1d62bf0f61fc6f5188d498a6a154b2765225e92ca54d4b810a92a3ee65192f413392d1f48d50c958ff0d45d4124298a1aff2529b92712742a949d4b6ab0b41811b3d8bd0602b51623a8831bc1f4fe42a3e5623c90d0c0faa6a5a8f4a65643c2ca1a5694a5eb724e18c34a0d0a3095b5b8e68d5282d64239a352610620c9395a66b5294958ea438e68d4b89aa864d4a52f92e50e4b2b0b52be2e9295395c0547050858fe92ac48ba353a4887f4c8358fa8107d1c6ba7eac485917a5a729d2444e52b85a944aa655e057cad214e506a5085418fe9914ab94356e14ab94342d4955794a46c152f0f (by decide +kernel)) (br 74 (br 144 
(chk 6 2 2 3 5 12 0x0a524e2a29294b05a1a764ee728305aac4a3294af1be0a24b058c8528de57c15134bcac4b652929321c56a8ba32ad082a4c970ad8b9624c9cc12e0a166829a932afa18b14d4a59d8992c4bf2d6270f (by decide +kernel)) (br 134 
(chk 7 3 4 3 5 11 0x03eb043898230ab49d20a4b66a87abc7e91a3251e879294650f57ac4248d29da562349743c695697218d0b4ec42a3d624143191a8325d0f57c5c8795a57a642156246899ca4929d88cca49941656568bea53312533b2c5196482be2f4d25c5792e49c161eb5 (by decide +kernel)) 
(chk 8 4 3 3 6 15 0x024505a493b18d0646ac4a50c152a5c7f92eb510620cb2af277311229891a58849a9498a34b18c84a6269720c9351e96ad20a8c8730e64292d4a4fa8f5896a56905499194d4834ed0b2349891a6f1828f25215d065f91f272154614a56c2c3e8e6712352ec90e69d91a0ad39a76b91029d4b83e9312648d399064bd0d33578b92948d49c3c2bcb1266822d70b9288552c932bc7fd0e525054b9889c90b0b12d85a8c9344d9212551d04b9294c126612c8549e16b10496f2833e8deaf82925274a32d42c4c25a93a56883518b557d0c29b17545397fa524ecc6322e47d2953507f8dc7f44cc63fd174d506af8783e95a57972530c92b5352be163fa0ca50694b47d1bca585a8c4a4a592c4d2f2b (by decide +kernel)))) (br 134 
(chk 8 4 2 4 4 18 0x0398fa87ac4752353916abf0388fac92d48d5790e9910a399328f2121fc9923ac91fe4c90e831bc8d5684e9335d5aa4c3f91d45d3589841c2c37932649ec38a355e39a5c2e42dc7f0d23e9c4f621e7b1272b9793320e164a62646ad52e1274650b25c8d648b8a52a69a52f1f50595ad4d54e4752154621cd524e39a3475256399f48558887c5c20d62949f424294ab32b43c9782ad53a2bcbf2dc44d2957b244be4e4b8f68590687ad53281 (by decide +kernel)) 
(chk 8 5 2 2 5 15 0x091122991ec5b8731e51a20c37c643e8c235c3d2243c50d0687ad53a0551c4773eb250f4cabc2d41ce8693a748d41afc2d93a468f6298b52dc9d1192654a5a8da164994ea0c8d0251854a4c93a73a1896a1eb51014a686298731ee26b721e4ea0a710c9a8a025fa34fa97064c2c8d4bcfa4149386d4be5680ad489a6685244898404fb7d41a5697528b74ca3c1227d2293a4191a2963491a8ca5c995a88d5ca4c5a84895e4b91e8d1d48288d4151e38a159223246a3d4324a091a9a774341c9c5a8e2850695aa5e56252b52de4bc15012fcfaa3 (by decide +kernel))))))) (br 69 
(chk 8 5 4 2 5 15 0x011a5292b050de4a841ca5255a91a91a153910a17cff418911ac124c2835796aa1011c36722730d64939495353253e22e86942858e8653552227264ca51d7fafc48d725a87fa8491ae5193242e932b5418419194bae44ee5642c9f4765eb5478859ff192aaa0ca485c8c9da831d085a776b24d359494126a59d5baaccc9ccee42284b12aa9ccd50b8e8509633591b54a79450ea53eb291c749f858a14c4a0a0b4f9a94f135284b1a7a3e324a53ba1c957e0b9bbdfc46834c74814056a47562252a0ce49c9794c53592c753a13a194473143532bf14a829322568c8da975c8489254e53f5ce3a9d2644cc057e8f5b8aa9412dd558eafc5f91a43c8e0f03 (by decide +kernel)) (br 81 (br 95 
(chk 8 4 2 2 6 15 0x09f12791a2e8122e23502d54742844e65355404c98195532537868a12d49146889a049ca35a21393268291c0d0d4d49aa06d54a8adc8c4c9924091e7110791a2e86a353e56cc98ecec45d1a4c8a0c0d1725881aa69fce541324d212cfa1d5222349d12999c3525086a3296bfd419c9f5170d64789d419394aa4a8ba450211b292748f04e819235505265a912850217d1a31ce5a21928f2742349d49682811a30d08f13292a06827d03ca549d475251d51e3e8d69112242835164d11f53a10ad18697d3f0b16a509328b856c5ca11f49cc34c90ad8bc2d2a43489a4a94c2da222e9aa1b3b4946b2153e7b (by decide +kernel)) (br 71 
(chk 7 3 1 2 5 13 0x09532442a06b12d485a044ac959be26212928fb3785860c6430616c9226b54a80e5923e91a5ac2d3ead252828434fa46a5b07494c125660a844a5af50492cb5060963191b2b1744fa1ca54966eb54e616d1 (by decide +kernel)) 
(chk 8 4 3 3 6 14 0x01ecb53248d08d2d90a3543ea3485358aeb5450617392166ec7057b1e728190a46992810994147b1bd82579924682d5ff0d25245c84cad6e589f49c92a8babd0207d3045b9d93595a4b1363a0c9c90a48cb1326060409266b1ee56b53252a23a2dc4c2147d37a664b64b0b63c1c4860a9182848d9da5658c8e0e2c416446a7c913e92b0505f2565648a8494a4a2c49f91a5a4349d41415ea14a53aa9c8e564acfd4941f656c14e66e8313a13b2594a1a4966e0d624f2d408835ba472b0fa25b272150d4950635a7e0eb585894a469684ca864a9acac282b54de470118243481508b3a7f2346ce626d11fe2271741d9218434b256a40c466524ef0e4389cb2492c64de05f99c2c84cee6f132568b90d26e96a8495a4b192774389a0d8e17c8689cc653a39c2c91884b24b581c1d3ead (by decide +kernel)))) 
(chk 8 5 2 2 6 16 0x04847f83fab62f4b0a3a0c7f2354b5c91d1f49d5b9254bd4b0d217d42b75a95a272b72b5920a0ae4a582a3a9ab054d29a05fa1dde527fab424a8ea8447ab506b78c8b794d7fadd350c19a9de472b04aab5720a523e4b1d205820ad479034b4ad6e1ec80cec8ec956a0f6b70399ed17a1ab5931327695a4aa69328e86da58b72b5920b941adc5686b2dd4259d733b13b2f97241cae47071414c99248daa2b66a25286c1e3a09d2b60e2ddab2945d2516f1d081264ad4791d4fd175ba0f4b2d89291b1748d1d3545a91a56a3b3b15b073588d50d3ebf (by decide +kernel)))))))) (br 101 (br 100 (br 129 (br 85 
(chk 7 2 2 1 6 12 0x04aa44871fc1fd224a87da44ff4389529e87989ec5a96e5388ba3a8742cb7988fe89086a8d0e3690a4c87121d22c12128c897c9e1a9886b8b8f28983fa649509b9b5124a9bca745ce61ac86a3a369bc7f488b71fc2c8d64a9bd0e9706d318809313cb14954b90ea5 (by decide +kernel)) (br 91 
(chk 7 4 2 3 4 10 0x00fa2147f244da21d16990fa4887d4485b21d1a3d846c1c7b225025553f07fa59ec8945a9c1ed4e3f8a74c90611b318b86f45aa42350222ca96aa622d41f4858e87d46a053125e9fa268b94816b27389524cd85312461a97 (by decide +kernel)) 
(chk 8 4 2 2 5 17 0x01168392f2b4756094a1648144a1c86932949274d50e24e1f5613daa34d2960a0a98c919a8d3460ce42a65647555a88a98c71b2a73f8ccc42a63a86a621124cc74f643cbc1f54918ee6a68f7272265363297cdc24f4d235394de3216b4d8e9334114a9fa4e474b1a0ca5fe46d294c47307d40a362a4e61cc8e6f129474c54098c4c529b9a96ff8ba9c253075448b53e3a2d4d5234a7c750e0b5a1a62519c48d027ab5aa949be2e9726a5491a26b1b98a5228d314a4c628c244b129e32549322a46d13246a8c8ba18469326393cc5fe4bafc45d332c4990dead091429824a91aa35f9123d94a17ea930494a1a4c8732526f1fc993da2ead252a503ea050d97ad52f0b (by decide +kernel)))) (br 74 (br 75 
(chk 7 5 1 1 5 12 0x099ad40fe37a53095695286894cad0d1a56b0b0fa5291a40871434586173b146568e660ccc5ac4cdf170518d239c5ce2415521c481146918586b08ba447338a533b4ac47c2e1a0e29cda626ab037c4ce2468fe87 (by decide +kernel)) 
(chk 8 4 3 2 6 19 0x005391e693562e1ce1623ca722dfe3a8e33106f54a447fa3223c2340f9f51ea91fc46a2c855880c67158a3d6a0bf499cd5a0de0e2b197c144c4e6ff538ff899ec8682786393a9c31a8e2e3da1621a9312b44d4e4cbfc13d41499065049aac437cbd4e2c51f170518de4ca3e1a56c2ce613186893d350d8b9feb111793a9cfac110d4ac3061b0549895ca44ad627d28c1f491122a386afe1707093a769a91afb53a241bd523e9160f649e166d1f431a9a2835d3ea7b176081a4e635c5c0bb171f562632354ea515223c8591f3320d22398a90838684318d1e9121a539cd133d837932a921637a44a7528fb44aac2d4e24889dad49122cf620a9aced1960854cf691558559c4910c646a9497a824891a89024cdaa547882c356211e9da867397b062e87 (by decide +kernel))) (br 84 (br 82 
(chk 7 3 2 3 6 16 0x03fc3ecff0d5063b8f645a447da2e30a3426a6487a2e2344663a854b4959f6858f67fcc442c043f4ca0f4821f64336a44de0b297a32166028d2026d1956a3f516195314c87b2168ea72c50fd22f4d8cac497a7e4662f0130a3c4c898aacd5156348c2979328f95885a3e7e45851a26399bcab04f55a4e2e2446941a5c4c9162b6ff8b8f641810b31588c2809a442d1739a7f2f47a524052e7d (by decide +kernel)) (br 131 
(chk 7 3 3 3 5 13 0x04e51b4cd5112295cc4b5a2699aa25acb429f315452e5f95e21aa9cec632a6995b84c9fd0d0ff2b49c7480a7286c142aa9d9fe4eb58a325b719fa5699ca442d2995951436a61aa98a5285cfc7321a94cad53252fb499270eea9ca53f998a9c744bc2d472f (by decide +kernel)) (br 75 
(chk 7 3 2 2 6 14 0x013f87a4e5ba4d2925e5b89dc35374cd299893fa8a031d21a94c144fec212caf1cc8f378c52b46d2353225299aa29bcad3f3e8695ac2c958ea2b89d91e399be660e66f2454607d1d48d4a4e635ade864c45691a3a8e7292452717122a8a3a435294762e42d1d4353b9fc4c4783d926713a8531cd8a8996aab (by decide +kernel)) (br 159 
(chk 7 4 2 3 5 16 0x01f68f2dc7d9ec8b05a91a3ea3dfe264b585810cda8f8bd0c5a81b4ff2b8e8998591d948ff1a6327d821d0c2dd2229a8ea6b19479b62e45a0c15a6d9784c6770d8ea028c85692299286b58588b11e11ea5d84be489b62e9312625e5fc2cd53dccc3582151d3562e469f65a9323e98d1e3b847a1b17498ff2331d23d3b264f7130fb2fc4291a8f8b92b8591d45d3b42dfea3 (by decide +kernel)) 
(chk 8 3 3 3 4 13 0x029701a987320dfe5591d11eff2ae3224e1e86cac6aa1a8cd0c52e5697ca482a3a94ccc0da468de8f22e1a4ed010a34d6770d135a9856ebb4b86cac215569dcce3a3ec8d24418a6d4651f332d43ee4e97a868dcd423d325a90d50e672b858b5097a648b1a51f434ec264be5394614e6d2d4418d2319f485234a347cadfe1518ca972b15a1ab2786a328dbec86cce52202af2fd0b2328f4ec11f199586353df623d93858913aa76a31226a891578349aa634588d51831ac4b72651f4311a568ea9311b3eea6498a6d4d434cd2f24d1e469b62f31 (by decide +kernel)))))) (br 69 
(chk 8 3 2 3 5 18 0x12f11d97a760e7434e53b7f89911d3fd6217d5a4c9867e7b14b3da5e574734e63a13343464a3234b57fcc4234a79783dd860a8ea269711d4bd335395a429431f6438b13195aa30fa5a91a9310a6d98857a64a324c21f4b5ba329aa9c2267329d6e46d262bab51214e418fa4798c1fe9dd4cc75d047a8cfd3790e1a626a1a52146ff4a63221d1a23647b15431652915f19319842a6af23c697e8af3191a732149788d4a54e93528b715ca516a53ccca18d283094cbc8d568ad538b71a48d5a8b552a4c141a29cc8fb493b9f90286c4d2f17 (by decide +kernel)) (br 134 
(chk 8 3 3 2 5 16 0x09d8ef5344d3316e9aa16992b447a662d5561f684abd221f48d19c731fc7129d26314b54c84a533612c493244ee07f07f1fa4d624ca067e7b046d4d4e0fab11498ea52a74884c91b0b2dc8720d5e4750b5a849d6256a4d33106318b549c2cee2444ce165aa048751c1c0871bc631ece29910631a2e91578792448f58843a4d6a2a7173fd335383fd0b3c9b47355862a449321d0751cc421e4e25f274ca328e80aedf4cb171ee4f49087479271942d0249d3112fa48a7264b1a6a63174e44ecaf1de931d09397d5e5aa730b3e88ca628ea6a3fa4d5ac123a85a26958831f43da655e55946465290d27b1f56a4cca344cab24c7d5388b96a94dc51a2bca312313094a272b56845d5a715391a44c8d5aa4c50d635a94e03ad8d5f99c2d5e42e267b0d23a94621f2b398b589aacee97 (by decide +kernel)) 
(chk 7 4 2 3 4 12 0x0b50c6498b0c4cfb5aa66a7093a686d4c94e49cfa469131cc832355e1f6b52ad4689214498e68ea261cc2dd228344d5e28a94a168310b94a4d135a8499f4c544d4e2fc6f23c91518c52451355a5c42912538a690b1936897a83279e94d4f4a9a9cfa2368f2bca325c9ea83271134cd0b198e8af25d097ea6ac1 (by decide +kernel))))))) (br 127 (br 85 (br 96 
(chk 7 3 2 2 5 12 0x0a30c642c0c499412731d4ecb1898859891d4bc9344e1a0a52c64e8f27493a444663aad81a9c40927518c54348f8988e922a6cd49d2b493cc6071711e8992b51825eb94994681868479245063aa6964ad81ad4478479d48ea46062461a99 (by decide +kernel)) 
(chk 8 3 2 2 5 16 0x04ad4b4eee61be0647c5c1068cc5d024aa06b529c80a645392a8690d4c95216aa0cacc741853a048d26491506067b09129f011014a51eb55494e4d52b08144946c518a9d86b498912242455da5a5295dde26a76389da9f2b0c523e569ddcca096126a94d2d2bbbc4e2e52c7520ca3c5c9914e3788ec5c99554a74ad372d69a8114e4c91e9181a42a522e2a54162aaa6384494a3153b53b1c5aaa6c686d6c53e1e1dc218feb52c49aa6656090aa56b798d8a52828591a832c41bcb71fc95a0d6a29a2f31b8e9632d8baa4295298b86d53962c7b9895a7647c5c9913b2566f8ba165a932a551919474339228d2c49ba644ad4a2334b8ea5258ad42aea8c769e2af7353d61a39631724e51e328b94b8ed060731 (by decide +kernel))) (br 95 
(chk 7 4 2 2 7 15 0x049d1d10f459438b8a92d61a68adc345295048795b172830346883344569b5321b50b236a5c0e3a45cfd49d0b24c2a4b78b9264d894c5d17432c2ab81330d8bc3cad52d2d10b27a19ed035891d4352126541276a1947176acc49aa3a4ed8e233430952b52650c8f89cd53b23282a829aa3b278b9192649b49e4226a9ba3d2726e06c1 (by decide +kernel)) (br 90 (br 82 
(chk 8 3 2 2 4 14 0x0790b795a524690f431195463ab0a871311e2768646a0c46a32a1906a31438c9132352923aa6c650a2628544e428b21e978428f697aa70114d93a1e97d060a25685c9c25741a1c3d1b988405264192b93a633b46d3d9084193b7142e524a626d10633e84699c7d4ac6d1128b41849a0a909b4429379093729b1933a271d1054c50b0120a474474b1b899d2645a270f08ed2e2e476e24b51d53632832651ea907d2d8459f49b8e971485311ec6f121829b48c83dc5c7d2d88b1b4df1d4791d163190856896329085b44b1478ee438a94ccc498c850703 (by decide +kernel)) 
(chk 7 3 2 2 6 13 0x041c5c2167f2140c4088b26d0b40c43cbe7e1035110341a6c74a1a5e504d158c54a5f0325645e1e89a6c14568814191d15a839fca4548819b426e5687b442b4851a63a36aa51b3110696841d0c8f2051226247c754d504da9913a4c90e2a4771f499499164ed4643c54dc487a18a1a32834a52b20697c744a906a1a64b0887dc442a0e8646607313d82b2bc6713b0f21b1d1318ec0d82b1 (by decide +kernel))) (br 140 
(chk 8 4 2 3 5 18 0x089a06a1a348ba868314340e2e2068d4588d53843a2c23c46aa6871729cbf31024cde858292ac110f98a421dc46a4ca36389bb06062354310287019e1ea8d0d8e9305c9834d5ad0344cde8f21e44cdeaf8b94304e46f8799c30a42ad2446d4695582b1c50ce689946af40c8f0da42a42818959bd3f40d621bd5e834588d53d212aa4798b2b1354e51b130de46d3946c0d4ea50f617c87184e62991d818ad4c5262a51e1434c4359851aa908f98ac42295236ab450d5281a950609152a6245d5b4b13fa1a270f0235534340d4a256a5205050b8d4d4a8ea0b4f44a0d160db0324c8b92687a268b2a54eb7 (by decide +kernel)) (br 130 
(chk 8 4 2 4 5 16 0x0af2a246aa434440e2e68a0d52b72545c81a2a995a2e731529309d52c67031364c91740d16835ba24096d3d529ec05413465619c405524696ea8d3c4ad2f2bc5b95ea9d467ad18d9012874153443d0128e8649a07352d25ba6a2dcb4aea5bd0e832b4b62e041a151a97b465214696c5c52e9a9e9321062fa04c7a0a532b0a8cf52b4a502a0c0e3a19cb922ca92dc22d6e8390a94a1921ad88da0ca326a8bd0ca1d6d0ab0ac4a893a8e85754e6d4842068f21d8a4991d4d9bd4ac1 (by decide +kernel)) 
(chk 8 4 2 2 6 18 0x0932644ca3cb91419592ba1a5a11a4cd0e62af2264ca2ea7262a193112f39cb58e1fa938b93531642172a794e49b1c2b4e6498c6952a4ce92aa084acc535a1c5cd14687d0deb92648b095cd5a2458548c7438babd06a52428e8b49fcaba3626a1813246aa51e3b98e60d168315245a4c97a9c344e652ca92150622cad2147f3c9ee6250c11e458de53cee5615a8d8bcc463952093a8e0e2f2d08ba4e6285a271d093989319da5689c854a60ac429ec7434e62989b1fc8f689132951627f3b53844a62479b53256c8f8b90d2a46d22445a9ca1c5d260a1a42614747b1f552234931ed5b175049b26ad1286b1020245a1aa62e4d45f687314e52168a942833d2054a3f952990a91b5aa262d55291a4c9622268296a2d06b7 (by decide +kernel))))))) (br 130 (br 91 
(chk 8 4 3 2 5 14 0x0c513657a2c9da560e695ced161f445c35330723c9088ecf4a0c2c2fb4f55cee2e2bc478fa5f95916a528220da25165634483c191629e41cacf61fc87916b52ce0e73b45afc63a0e0e0fa90a1e8baab3b4ba4c4c88398e4223d552367d95887a3663252a6a8a8dcac25e572f68820d2b47aa4a09a28ca34a787f49937072749581e976d2558d11ac7d46a958f6325645d0f45932a083d8faa92248d265a211ba3a5e80a8ad12a28c83d4be1e26602a2c5ca295253e372b095ad48b2a6324c9a2a8c369a13a4c98ca387387c5c43e2e97a2eb623297cac46d0fb8ab697b44546163d962a0a5611a7397c5c469068dc854b4313906d4764e9714742e4e29cd1958998ed348ec5c127a6d1d2b52dbd1e0898da726f50ebe23a9ca82a1c9d175f92550d39504524d12c54195858d25518ed365f03 (by decide +kernel)) (br 85 (br 82 
(chk 7 3 2 2 5 15 0x009a811b5211dc891211e8daa920c95256bf9064b92b5191999831c748c8b28e9b449cc623ac162a04a39029b236060da6f18a5ac04995490329f1d9092a8f09326d8e47431d0345d2b3a8c526d038e9bc3aa648ba9d021528bc75339088f3148d16a958c52d49947aa43b94e95b1e032f0c6629f64698e1066f107015492a90abc404933793213397a9c6f2358e59d2a083add8e4259cc156ca0b162f0f (by decide +kernel)) 
(chk 8 3 3 3 5 17 0x03347310f469063a8de42ac440ad42c61a9927221b338791e9514924a394646f5888319c992148d40aa44752b4e541a7a5f0308d549330101350e3148d1355e0dab528d0147a062e22e37aa23aa050156d522a49529e422060689216a090d958a90beb15025494d47c5c5796b0d25f21998651215663a468ea4aa1b2b0df17518a9204b54985aa834d81a5c9aa669e8c527656232aca42a8a3c5792e4eb163a87821442a1c9b264da2d4a71d44298a3a9334f8ea3d2f22e9d1324e936bf818858fea68e2850fe7da1643a748185942a6d8e1173eea34704097e8f24caf99a7b1d4ac2fd0b394ec8ba744ed272f106498da8ba64499474be668bc3e1ac1 (by decide +kernel))) (br 88 
(chk 8 4 2 4 5 16 0x12717e2fc960d5214afa1c5cc711f0341d1cb5917a4935515538ca1b2b099c2d3b638c7958c79a9494694986c3c8b88f24d336392f525514ce1a4be065fd4fa9c744795e4285362e819168f14d8b8faaf4849a8fa45a43554191728292a325752d8592db4a9a8f29a23d5b536ea3acbc8ba9c1bc7d41abe562742d4852751e255270b26ca914da0a35218788ca82810638c8851cc7d46b1c24b1b8baa694a56215258caa4479418b95197c0c54936a8c863aa510f99aa68ea564342a3533fd1c4367690c7486a430f0a59665e93cad2626e99ca5455041264ad461a92d1c579331d137a0b1c133aad25415792997cae164349b28e834842048b52e1b1d43c1c2f83ed2a8fa889590aaa25e934653595a1e0be92a4e818bf23cc740c7f90a823ad1c23d072b2830f4e89313a535418c8a7d9ea290a3d550e2429324ec363ac1 (by decide +kernel)) 
(chk 7 5 2 2 6 12 0x0a8a049912157a1c818ee4592a22e870e70b20d5e10e8ba04bf51a5c4d91a37a244c8992762e7b0c5133a69ee2e43912a70de22e6f32a6323d390c622d25479135140a5290aa41129b5c84b53825e6f4ec8383b1d5293 (by decide +kernel))))) (br 91 (br 133 
(chk 8 4 3 3 6 15 0x09314a4ba0ca984ae9b27409370308394b4495953ada262632f818af4bc8d63aac5a92b56d3f44e2e11e831439f94397a5c8b96a92a5eab548af4bd8e28252a0d2968cb44c889c762e475314a5351174183dcfd292ac8f54d4389cb55221404e8ba0d134691ea906d9fa6c4794344d5396a65a24d51d262aaa3a92a7259d31a1d0606bf0b545e3a2129296a8b9228f528a53149d234b518aa18a1a9f474ae9a4767e16ac54ec5c3995e5ac350211f2b11e5fa9e97a8615e8f2fd2f53e6244c9320e7f1704bca4d25891e23c40a0d4ab55492f0ce23c934be2e8d4fd8f19083236869f9260296624792e83b984791a4b9ce87170a8d8d4a4d6864c4a8c95ab2b099b1cfd5222e13154535a1c5ce68d6389aa34b1096c5d2b41a948da65a30f (by decide +kernel)) 
(chk 7 4 2 2 5 14 0x010949cbd1d4ac95c5c22ca758e76a0863d04a184f49a5c639793b1524b11eaf25c5791e116a5116a914aad14f39a250653caf12c238a94bd1e734bd0e2e89c3d0325e4b50f95a3654c8d8b887a248d2162643c54c8f44e5b175485929a8f81aac1ec978b92d43d1b44c9492ea1c845393a4bc5d162744ec1c3aa5d2909d4bc5e06bf (by decide +kernel))) (br 106 (br 85 
(chk 8 3 2 3 4 19 0x0fb1256393249e1a2bc256124cc3e570b14e929331d5044d51f171f626afb989314ae128e94f10d93a4aa78e4bfcae1604a91a7318f3385cd61e21e2570f4066b338b84791a952e831ce6579364b64a8e9533348485cac264951dc8f85c3c418af23e671737a267b05d44d2f24c6f24a41a267f6384d922c75491e890af48a421361cc854488923662510f32126687937011124e5372161646a4445ce6a7a1efb6384790a4ca2e7d9440f66f4191247a442651787c8552a512151849cacfb12d4c9f70d0e649c3c23d315841cece47c3e671721e8bc855221b2b3ec9588f85a12979298b8b987891a0a433315aa34aa5ca0a3a314890975686fa891a0e2468fead48962fb5069a11e91405215297f03 (by decide +kernel)) (br 95 
(chk 7 3 3 2 6 13 0x02627b41c1ed078698f471169718e434c749e771d09124e89a655a5c95e2452a12eaf28d023ed2d41c96cc56204a9eeba4291eb12b4a363a070b0a9a649a9024aac439a4e46ab499a9c459229390a418419c48d49d5a2150153cfcf60e642a4f4718c282b18795b3511aa39882b666419ed0328d2f17 (by decide +kernel)) (br 135 
(chk 8 3 3 3 5 17 0x02763b98e4b8814849d8f2b121a90ae44ad0d485529704caa29acb52e4ad354851aad97a4c26b315453757972588831948d1323d8b97d91a8f1351ce5a92862cc551496569713154656af54839aa446a62af24d8f0b08358849531484f631d0c98a863cccc2947b14a4293a4a8da4ccf731485064851aa910b31733504deb947837d6c8f1224c953430c6a0a663d8734191a5494390a949a83693aa952823e66a93d84792a52aa4cd13241cd51b31578812a53112a54890ab743579ec3da5680a829e941536626f4b9831ed3b15e9da354f17 (by decide +kernel)) 
(chk 8 4 3 2 5 14 0x043490cec51a4220e1c61aad49cbd1d4ac4c9339fa4a2661a029aa53284cfca3a6641abe570b10e2634747457cae6610b8ea56a79bc8751c5c4c61a1060f64b9fd5b4721a8991e08d1961a8da267fa38a3c352ea94984187b47946b11264bab424a6f20d26126418348a29156ca5254b832a44b94951ea906f4893f5291207994a452506f48a4aa947b1e1642c25251a45725382ab298392e9156856a4d622c6630d10d494a35696303978419414b4a0a9531588a5505728f25c9289aa8e972965211b2f26a6f12f4798ab62efb (by decide +kernel))))) (br 131 
(chk 6 4 2 3 5 12 0x12d51c2a648d544aab65292bec4993a4d8634a84a6aa96a4e836893f275470a6aab3386a4552bf28e96d042d61aa0c7449837a8df6c715f2b (by decide +kernel)) (br 82 
(chk 7 4 2 3 5 13 0x05d4a9172852b422e734a90a0de8f27606092c5c631451e6f54a0c11737a3d22499063449aa4517578c756bec29a92aa632474834dd198194d97840d1940c750e4ac4790e94b451d57ad40e695a0c7d5492a2765798ca91cca3a0c102aca9b73418b616a46d0cc6584f7174780fa3a8caa423c771bd1ac7499370f (by decide +kernel)) (br 96 
(chk 7 4 2 2 5 11 0x02048f23a86a0612a63d1c3e9031da0afc41a62868534e89556823d5641a149d4c63b1912b8688708f3e95e43c5e828c94140c51e9b2b4aad498a1a2544ac342751ec7a38c756bec4a98e07d49b1c2751e9520d0b0f (by decide +kernel)) 
(chk 8 5 2 3 5 15 0x0fb4b44a6f68da7e25a9da386f87a56d101ca3d062144acb28d4989107d4191a8f3788326d7ea928228e917d88f8797ec710a4191e0de9123424e7746a26af24c45d1e2635557a0cad7d88ea6c7da3c7719c47a1c4c5068e902af5a88f2644092a1f48d54a44850a6c349593886d5525465521950a83047d35255488563a1b1d2b57e2144da043b8e2c70b52caa49790e2157e54a5441922235523aa3c5aa5a338410b2468e47123c429bd520e46f4bd8e2fd2b53d274bc106374896a8f4acc55625447847a0c77256629d12211a73479174ed26c718e958fb53c638ef314ae66ab87898aac4da9e29aab47c66067b (by decide +kernel)))))))))) (br 91 (br 95 (br 85 
(chk 8 4 2 3 5 18 0x020ac142c24b131464991f1b20d821264c9224191a80d3459cc920cc5a4a0294c6d2591c5c10d418de16909fe3d88ccc48d47c62a3e92a633b25a8d88d504a78fa6241bfc1b53a4195a165724cc864618a4cc86268b2ba84a528ba8252e4a2cea69150b4941d94b8f9921492cd9daa85a2c11748994a7122712e4a147d251d8488c6a7264489bd36534593152520a7f93692c7d066d91847536244de64a149d24c75155489263aa0c16cde8f018cce9b42a64378ca24c760e637a45369291e41a0582474c91d442a648189c0c8da0692813331286bb35193170d3214948288294c831be2e4c9b6460e241c8c478e28b123858eb2522e92c4cf6a9 (by decide +kernel)) (br 77 (br 133 
(chk 8 4 2 3 5 17 0x12548c9320c126419b50ac106da1a2c5352d52d5b4e6466085acb539a191b23e6209320e365ca7e4a1312f8f69f52c29771a1cfc9fce6525cca49b5162732922d4689b4468a829896a135b1d344baab4307fa36aaa193b3129a56d43a0c651b4884c653434ecadc8d272e51b4f8d14c6724a53946e3a53493cd48108f36b4450523b7a7d3911e4c94252e5223d031d92c0c40da224e96ad6991624cad69229a83a8698a52b524481049a1b22d1418d122d465c8c1cfe270d (by decide +kernel)) 
(chk 8 3 2 3 6 17 0x01f5273186d2828b496762c48ea3e80d043e851a3a81509172513b5c8fa5893a505355351a2754d1f52309919551732314950d1f1f52258d045c9624ec94a19483064f7356d354849fc9494ab74309f938b3a464a9ca424e6b73b2822d2a6a5cc156e771d143498d19dc6cc192f1f2b653535a4a7a27cd5236728e8992c49e9229aa853f9293f4f51d8fc8e0a10ab0ae4b5149143294c5a253682911414594e4c91a235a298ce45051a589325055d2b68b2d6462650d60a7ca682335ba0abaafce4b5132afd36465064e8dc75ff032864ed1d81899434b12071d60a4623e94a34752c51d12126672a1a3b234580db4181907435171d2072916262c8dab13 (by decide +kernel))) (br 81 
(chk 8 3 2 3 6 18 0x03562e13b91bfd527b3444250d1f5014e64e282c19093992a523145a982818ea622647f23490a2e92a3a6a9f4751a2c14c49683a47032a61061f4ff2db060621494a6281a6a4cbfd05548c10fa82ad482a43254f8c51ac991f496cc41c52241b044896a7b2868ea1a3e8f696a528108d2147b918c998aa62e2028d1224c9023d8813ea7d0368c6c1174253a42a4a9116aff3884e97c973e907418915c8f62b6a19fe50d1960c0d071ec304fa2d5065cc349fc4c4f9422747d4750d6092f174093f07d968e232a0a99083488813d92d98c5c0c240a0d131c4d2b526a9da62a1a5b2554854a069c8e3295051319491a8296a049493faa8b94fc14548854f87d40a65a30b0e220a23aa4853e87d4884747b9da270b83a068b (by decide +kernel)) (br 129 (br 69 
(chk 8 4 3 2 5 17 0x05547d4c4466ce9a935988fb8b47c1f4d19c939a0a7a5066a1a35b2169ad3539989414f5314d49ace63eff059326ce9a8fb3b22ea081ccff649c522928811c56a48d724ec8f96a3ebfca6a3a46b2424593311933f5387f8c6398de9f19c9aa7a8ea0a911d438a8292a773f11a928eb314e848ca2d50733fe6230b255a13a409c50d23c654c9b42834b6ac4cc58230b925d6c92d0e761258e992918cf3b50cada9632c5d1f3981aaa0dde4615b4d8fd6cbba2f434edfe2d2ff1777fce53f496269714b1f6823294146d3f948a0e264707 (by decide +kernel)) 
(chk 7 3 3 3 5 13 0x007611e5360a633b0c123a539b4b694e773f025c9c8bc9492ca5214c67743212928539324f9033b040d2e4ad58ec1c3fcdb1312545e866891d49e26988539aa5ac760f1b036c5d0729c8334477230ad0ae9a29b172d5411d810268d8ca6912b64a0a490691a5ca48bc64237179ab0413f092d5412065212e2e97252a08d1466ff3109d36942689414fa7256c96870b (by decide +kernel))) 
(chk 7 4 3 2 5 13 0x14d2d427a64b9042d34a13d892a4e7d1c4b96094d50d2e89c5c48ec69da4e23d291034328523928851f43e99a8124436902278d63ea7433502970814bae62e25c811ec6d2147d20c204c141ad61a9f0974ee2e8697283a464344d5438ba724ccfd2341e268b22692850a4441a14711f43e8e28b4f85f48c2f8f74707d1c50a9f5887f2148305b329029122d32d1 (by decide +kernel)))))) 
(chk 8 4 3 3 6 15 0x08e8daa1324689252e54264c1c1234b50993131fe314c12941be9e4e677078291f496326485789d94595d8d5b82e1cc98591910637a12c989a8c41482a0cc995a2683895860cae0a8341d470311306c849d444d4a83ca52521c83a8e166aa3a22645d04496524a4872267d4251b0b8c8872353b2764394d2929a93552d0c0e68f84a4c8746c2e1e09283ea3b8795a1e730f6294e69ca0e8db19470b1aa528ea3e8d14251a418a514a8d494185827fa0e3f0382a6c22e85a4aa128c8d15a808a12150b37a12a5212c1898302852a62ea3a534f14245bfd1f23e37c0c2b59222d1747daa92829a858246c4d064bc43caf47e5689c2536ab (by decide +kernel))) (br 85 (br 95 (br 96 (br 133 
(chk 7 3 2 3 6 14 0x020e9289a64b9464fb07149a668998a4e947171365c93b4e4a14c9497d8a2a932354d4149493ccc99a12a0a4aa34e66a4c5252e491192a38ba7c46457d25254dc3564a8da3a9b99892a2f1b498930694d99e2620546c706520cf215a1c9e44d1c43790283489095c893a148313b1b205360851e4a11d4da409bc10c9a41922992b51f03 (by decide +kernel)) (br 127 
(chk 7 4 2 2 5 13 0x024e10c9f99926a72661036731692a7a631723e6288511b18d4e7ecd44c5414d50a47cc5409fb174fc8d0d0539ad3a2849f429261ac53a2f1914e8b9c5224786746c8f4dc0c3990a3192624cee3d8fd8bc4c4e4a30f6489367e943234fa268691324442a6e0699 (by decide +kernel)) (br 130 
(chk 8 3 3 2 6 14 0x04951f1534fc85272665cc345364e9096392c5c62947102a3b1454c9353d44215024fa8e9bc661a4e4929334711f3b9093309f1ba9d259a828a9e927274950b514d5333162f1b053c9d351cd3a18cb91cd0a10a40a7c9d4188545c9d20d261b5322835345c830a7268da4193a8bc64269c52206fc9a14651d46d0de409aa910ce48a651e4e51b4951d4dc0c214da46d394ea4a1749d9e85093339475251559bcd53d8188cd15354953d8b93b4dc992844f8ea24c7f349369d4764323 (by decide +kernel)) 
(chk 8 4 2 2 4 15 0x0435214e49ab266692a7c12250b554e92b1c18ed55393313122a094b92891505923253220d4f031223fa363ba4e4f89f24f2528f317d94b13593d06062b4934648508328c9363c4c2148f20d3f1b1462bf278dc0d931728298a4a12728d3784cec39c953943c2ea1e7ea72a19a8752850943e421cc7720c4f477429fa41933356486d26a9f09d9b51d33a369b0fb1b64e9aa4c26cde26d32a0a0c26c7136a44498934651d4291d509321b51d48b26072307136a7a227172663a81 (by decide +kernel))))) (br 145 (br 144 
(chk 7 3 2 2 5 15 0x010a7b31445d1a5c9359e85263aa2d7d354f43cb1532ff01bd0b352848d4f89928539458a14d896a349691a9ca06a0933350794eb14b9368628da8b2549b0c53992a8d3d89f2843c9395aeba8e9b44aa26469ee4ed50a9ab9fe4f6721cc696aa8c226989ce6a1b4516287f9389aa32b14a4c54748e94339265fead (by decide +kernel)) (br 129 
(chk 7 4 3 2 4 14 0x021650c14538ce1b5254053224a994d849d336b22ca6a7b17496e6284938a6d8c9f42b24b17da6f1b28292942172809ac9b495221f68d27c993b93742d164d52511f3ed494953533a45391328e91622e6a92c048fa6e4756b93d04dad511b4950b4191a3b88dbfcd542d163550b488ff52d1d4ed354dc64a3b39494494e280b543fccf0b36ab4a3 (by decide +kernel)) (br 84 
(chk 6 2 2 1 5 12 0x15b026d26ce62a653112982bed3725a3ee5258a024a4939430142a631727258a6222694b25f68094b4f5191194b53536b262efd13a7d93582c947fa3a236727e8fd8ba4aa3 (by decide +kernel)) 
(chk 8 3 2 2 5 19 0x009a71285291338f9162633b49ccd848aba9d6787b54262a78788ea3e7349cc926e0284821327bfcde167dbf45253d99881284c55388ca852a5aeb626d5b988af9cc48c9c9b22df69bc6c14273389360a136a660a85c9456932325222547139a8c605614ed0f284536ba50c0411a7ba6cc429367b5d2d411f6616628fd5e6a27d8a0ee50dfc3b9ec1cc77bf8f6959383991920d1f3694c9a87dd5c569ea02a084f91a6a94d4136a2c3fca695202878489bc48a1e854a90647d3e14545ab50f27dfe7b7e812aa1a593ed592902192a3cf409f35d9c4693efb9a8fb13e7dca64f493141494fd9c8193a4b0114d336524a53b3fcc9c298b318d8c52b4a113e50c9c732054717 (by decide +kernel))))) 
(chk 8 4 2 2 5 16 0x04ec9994f054a4ff26d2526654d4e2b6afccdfe6aa4b350399469520ca782c3486ab658d06163a7c15463152d99c5c4254122ea0d3d25418691356a9fe9120541518aac36670b04aa461aa9a3610d39c6c63c9486a8e0a19a94a9e938c792903331aaa38580dea091b636a9cc6aa8e2efb027ca393c342527b39947176a89f26aa7a4221f3536a1a4353564c7441883cd92da9a3a6a8f7178d81069154e2e20d37256671b12a46932192954888b418999277f46d25638a4ccc838bb5445daa1474a4c94aa3b0d1ab174966649d172bc868b18bd3d067b10a41aaa4e592a385863a6afd1eca329e8e96215f999331d90896dcc7b8ba6a51c6dfe24eff0ad7f90b10b235164cbfe9e7da2f1b4960731 (by decide +kernel)))) (br 137 
(chk 7 4 2 2 6 15 0x045d0b1fa62936245522a62e85b541931b1faad8ea1646a6a1dcc9a0bfc9a9523f4ad14e458fe6294129dfa54b549b8e89091f33b562e4d49b14e23aa1256aed04cefd1393f9367e89cc851aad7f81fa8b7f99e160d6c551a941fb4123ec94662e09ac3d198e96ba0962a77f83ed426b26c7f3fe16c1 (by decide +kernel)) (br 133 
(chk 6 4 2 3 7 11 0x0089b1c248b978fe7328299bfcaf052b554227c7f21e239ec3da9422495cc4a58794d4fccd5a2141cc5319cd6a10e648a4a52ab5820c560a7ca1224509124aabd46fb1aa2629494ad52b612415f69b (by decide +kernel)) 
(chk 8 4 2 3 5 16 0x05794a56cac5194a498cd41a2c4eca582c942a69e2bcc944a6252d831711a6293a11a4ecd4c59c89313b1fdaa82ce49e13d7fa0c932350a20c25a767f8c141673354646a8fe4984b8ca148d4884698a9b863829928cccd4b2324692b7ea4c7e91a85528b12544d4fd6acc59aa720a4f8fe1fd1b28c569dca537841983178f8628de7720c06f50a0c7760c166e2561dd8214a58de637190449fca9a2e52c655ac909d29452b15830553c0c8284fc752d1fc3047b97c144ad0547d2d99926ff53886a4a8fb54978b3a669db04ad7fa9e069b08d1fd5a51d3628f0d47ca9c6e6226d4a46d4207f4b6a246ab4c550409fb1cd6a2a09495069a890a1a88ad284cd9a94654cc498a4ac11293994681a944192a9494a26b190f33112aa54a55a2a64199d0346d4ec98b82058a8d2c4912945089d294a78c8a562947204a54db060afb (by decide +kernel))))) (br 95 (br 100 (br 125 
(chk 8 4 3 2 5 15 0x007f22c9586a3689a0693262a30f649d1f51846e1a7b09da561ac113993c1d27050c14c49520e41e528ca62a12b4af86862e1a4fc9c4a8c727c95434be56ca44344aa44af94c1c09f9cc9e1ac107156849e0e9ca769586cc5462862727b1b4ad27e7f2944d170b1aa8d8539cd5a244a77e84fc6d1f55c811fa1ee3640a8c28c8194cfd522774d2b4339468da2c354a68d92783895518d529d5a9381c8c29ca2a7e9f918da50c4fc8dfa1bd5a1bc9f4789f8d84794efd0a77ec8d310992b6522b49923e631b4991913f29046a453e13f272148d265ab315193127c2633d2e89f86a16952b429e9a3695a9e9fa14340d25318688692253cc4fd8da4d8317 (by decide +kernel)) (br 129 
(chk 8 3 3 3 5 15 0x0971354dd0b4583ea4d2ea11174f88ca2e9dcc5fe1bc9f858315aa8c9fe85a7e461236aa2e8594c7350d26ad0369bc85a4e9e8b885a7c53a6e9391c6c13b459334f45e3642d4d4753b9c89c856e371729d414251b4d09f8ba124994e50ab46aa371d918505296aa72899294c61a3563b3b0956a93350d3153d1d7fa830b4ba8c8589dd3d13b588ba84ada190b465354dd4344e361279d84ac9c4aa66170d4747508bced1b4f9261a4ea85ab546c104cced2346d3e2da1f46d146a72663b3b14193c8d2707 (by decide +kernel)) 
(chk 8 4 2 2 6 16 0x010a27a3c8146c8b27e095285174f4cdaa8d91e8384c5163ea261ed2ea14c9072555a15e7d142952b49f60c3446e7625582253334b60e41c8b898c146c3f4da45c4d4213736b5507122c157b1c2148f305fa4a89110b318d95b171268b8c1869521270d3d83fc8154c8d16204c14c48f094a667e56894cfc8f7ea0ea927226a3297d0a4aa264dd1320e60986661ed1345a12c7048a5d19309292560e255824e66226ea2cc47f284813043d898ce45654a553208ece4bf3144d170d1aa4ba82194912553125d4160c5e1654c9522c38b1c31c4ac1cc122e664cc2c0dc7399a7c14e4ad4d432a7313d982ff0fd3d93b4fc8c22c9548a02508831a44a47993a7cc722ca99883fa5441a9a9e87920d3e47949475032760c5e36a3 (by decide +kernel)))) (br 127 
(chk 8 4 2 2 5 13 0x0133949fb0d3448d932689fa7b09f68c8c50e1a971162328b8dc0c68817c7b98b450d7e92e20c6f2651b89a069b276232ad26b1d8d89985839a7d36c1149255228089b4086393f559891707b26d2b6750e4622e99a7ca8a04954853926d82277353145ad353da869dc5c204e69cb0418d2a63a4645a6e2652d2346c4e5324e64291a268b8c14d636a311f505221b53e1f450a663a15b47e722433d8eccd419192e9b26a4da6e91a868b8192724ea8d352d1469c936133375363b3109193a3ac11311ee66c713929f338ec0e16d5 (by decide +kernel)) (br 130 (br 88 
(chk 8 3 2 2 5 13 0x046d2534420e0e24f336a9494cc3483a4a9aa464ca7c2675186b046a87d9284ac367e9192522c244c727ec69da1427c7f68c9e0e266329326ac35174b8a09229d12a20491a8c35829313f998d19190d09e6f48d225741ecfaa916c20f0d489ccc14f87b41c8cc8c2a50b26c4ec8e0e6a87326e369f2463d9524ca4516117073051b1831714d8d9aa2752d83890a548527471608851c52e9f49bec8e91d14948a3b1b22d3226c8b6a91d13e48b549b4b89317149a7c24c9b4fc348ca824dc758303 (by decide +kernel)) 
(chk 8 3 2 3 6 13 0x01833b2872324e62a871728ea99393041733f3049550d1c4d85cd1ca393a369f869470f65453ea38ba46fb0fb46d8209b60c852949d1b474265465092120d1b4951d608da939d825d0245c74245464ba7e2e0a14fa6c4f846a4a9f9c9278e936a33029082e6aafb1397dc6d1d93850c6d369322e47031724a8914c8409fc9525a8e9ec23a8b94c1d421724a94339608495024694c8b23c204954baa21273960a8c4e5824d91691a86061829320ea112560a8d8e22c939498ea8e2f0b (by decide +kernel))) (br 139 
(chk 8 3 2 3 4 14 0x012607d2e9d09344cf68f081a7c74a393e44c835349111a87a3a9749bf44b88f31cf6ad0a59ed271b02566a92c3c38a1a46cbe9f12744cf6a0c74ad13e63a4526c102868e2ee9d94d454fd3e4c52956d0ca4c4c3f54931531a3c8c5c84d5f69f4b89ea830191c0d163ed1b14d18df73522644e4e1168549e821326f1748d2b44ca7df61f4a1409ec81898a7df685a6ac104aab48112240a7c637d83d8eead2051d85a5c4685048d9890292bed3e1ac8b24e9ec4c1afadcf64f1b0853da36fd8087b40c973129492e9f56c8d46d5 (by decide +kernel)) (br 106 (br 133 
(chk 8 3 4 2 6 17 0x006d988f64b87d264a1408509023d9d4ad4a8545027928582931621d522535614e493bec9940a6c284ad9a84dd5a5794283972914993624539284ad26e361624c95a50a4e3a5750623a7b89a2c4888b9f84aa44419ee621f48d1dd2e1ed024e51d60a8c41c7b122c11334963a19522b112224582a1498c10fa7b12640a8536568489395692a7b20420672c151b1c56926162569432915a9bc951d4b84b1329c88f8ea369b4dd8223a94a8c48ab43eac4aaa7337272b7ace52ca350c964703 (by decide +kernel)) 
(chk 8 3 2 3 5 17 0x05555a9c949254ad2e49ba3898c9c4992e25d872549b99c350746c24f074fe1a9acec99a368fd4c86a8d3efb0504e68d83a6a9385ad554dd41495262aa9facc1d35027e72fb86a4a4966b3f9dc0ca3c4c809274f8c728c8b899412a254492a9e89d0555409163684dd053f3b81c742b75524ca326c57e631b7da829ca3e8ea02878506725689cd0d364a53b50c50eae7b18a9b45c4c9f908509224c8da4aa6c4884ac9d3520d0211a952fa8c10a3e98c554be8d11d1d521ada367db1546334751f43ec7d426fe4a8e24ca448e9b42f8713e9f6854da7c848992549f2355546c6d4d89bd545066e6b14513eaacee0e9b46e4e46e6a555254e5f69313b53555142aaa7757ad95d285255066e2644cab4a109cced429f62a2e0723 (by decide +kernel))) 
(chk 8 4 2 2 6 16 0x041d23133a38de89a469143c1f4f691ab492a7c13c9722cfb4e91e22c7b0be5691e44c951f4f6fd0fb4ce53071071d08b9884f9ed6a57d3b99c6c23a5f3ba264192a99122568fa4a83e9234d8cb061a12928c1c5f0f2289ec83a369911f250691f50a388853da7da23f44fc1c4961e8e922c163a4c21a971bcce4984ac34f611b1d68e7b1bd1e4a51d122a3a3b0d8384761a91a6aa93448691e8b4c8219ec670a983a3c994f827d6a3e9339aa3b0d60a6c2371d27d32a692e1f4712548ea6d822448b25d5b03 (by decide +kernel))))))) (br 77 
(chk 7 5 2 3 5 12 0x02a4c1266ad0a7505fa2828ec3d8221d354a55b1314f0305b60c144ae0aa304693e7fab5164988129492a66a0a068724c3ea7e6e41cc1182a32a4a7829032a5052049d8819c4a1086cfd068da0e52aa6529f0f65087f568a560c2df6d5 (by decide +kernel)) (br 125 (br 133 
(chk 7 4 2 2 5 14 0x00a73311e7321c9f91f130529ccdea493f10b0f4ec9f9983dbf55e03ea5a734f92256a7f294960e4fcaf89ac44dc7b08258a544a4df1356b242467e3054210e9a9bca15688d1cc853047b2444d51321c7337ab4214be5c8c141d5a29a7c7eaa5622c427737256530709137b04892bc9b8a5255454fe5289a324a5358bab592a3 (by decide +kernel)) 
(chk 8 6 2 2 5 16 0x010a51cc4a529c52912518892954efd106107439888cd44a9887a194f314491328ca752ab41d6624a91b3f53e3189f18d46c1086cfca51fd5a1fcad21a3da068da0e14d1b0c99dc1d4241d1b1ed4e8328d3e15d4907b4a4a52368689ab4c527e27cb1225420e6348a943a5b31244891ed5a0c68112c8d27c46cc456a24349ed4e19240a9d828303190ea922662958f66093e528549eca556a8e2ed504fa9daa09f53ac46ab24f654c8b12d9d946a9234c5838831fc232a141b24b16088da0eb117264a8d4b05 (by decide +kernel))) 
(chk 8 5 2 2 7 17 0x0414c90a7648a57fb0429ca5a69828f14ad52522a63b070a8ac4c5153073060a2e54a8c88eab497a9d9214e52c14648f6448c941656a1aa62e09f608539ed621dd4b0512f4ed0956a2e1268b9bd1f17d4ec9818a720c54a868bb249ca871908908d3da9d922a4a492a47d2b54a86c929e94c6662464c94e58252c6dfe060a1d931d0c14fc852946f2a5931711a284c918d2921ee6234de41bfe26a31726a9633fd462e4a3458379d5051ed5e344a130460b543049545c7139b2412ac952892a8417246c154a50982b127c2f93b56b266ea31ec1433b9ba2d1e2a425a6f4ada2468851cd4209d46cde46a3c8543495a4ad107722ce6a149ac42bcde1cc4ad052627e979bd5ac98386a88ec1d62a111ec909bac4ff30542305071bc41cde9ba12ad64a8e270b (by decide +kernel))))))))))) (br 125 (br 103 (br 126 (br 148 (br 99 
(chk 7 2 4 2 5 13 0x02344ad654b455624dae411a42a3d62a70799e81ec7940a557229c85454af2e503528832941cc85b1a069fa9d629f13a22b7121d4a52e83390954d4711f48d588b352aec5284190d40cfab12954e29536c904dd4c8d3896620c9fa62a54a83ca34a5a594129d2d0e6598f6590e638839a9e6f2291a52a544554f4b6768ba7e9ba870d28645d094b54b41cd562ad (by decide +kernel)) (br 93 
(chk 8 4 2 3 6 14 0x0244469924c9512a3331514652a42db42148d45c55630d14f544c358a8a5167a15eb156423c832352aad26a91a820dc7f2448f559874f95a48d32bfb1c5c122954f49684ad06c6b18ba3e9990eb328a4e45894a56c56865fd23998872acc322b5922a22d51baace61ac491cf68e27c58a54ad294911435f92cc34f62e2e4b32945fab4a3ac63f030a526416348975624b54a49a542c4913249347996b330e2f4b (by decide +kernel)) (br 87 
(chk 6 3 2 2 5 10 0x13766c254a55047b4fd8c173634a992254b19931758c544e9729704a9c517ac92297ab48a93f4cd374be1a21b599aa8339 (by decide +kernel)) (br 75 
(chk 7 3 2 2 7 11 0x12f206b12fc9b22ea5a6614b9dae6068308d2749520c8fade4bc9181dc5722448d5f87127e91a9e40e8e20e66b958a7c2468324c2c6474728ea7a5f3386a2ea594b0b14e8cb48e7f71162a5d1c58956a291b1f4be06ad0a8a36069693f4cd3d2fd2f86a8339 (by decide +kernel)) (br 153 
(chk 6 2 2 2 4 10 0x0454c928e08dc0ac5924ac353552c3261b3908d83a7e9a92f41c5449120e0f7f6492f9c8b91735952d2f262aca6ab6aee26b615b5679dac68f03 (by decide +kernel)) 
(chk 8 4 4 3 6 15 0x014745c9158c554b0b18aafc86b2452d232fe2a4bd0b45c8cc5458a1592b3166a0ce41c497a451a4c85f9731725ea74e915528419f49d2956228b3d2e446932a0afc92a8639a6aa087f8394eb114b3c8cb0993ea9d6214b4113a4c8b6d054a7914b8bac56616246a2c992ac83acd7e91b18a7294992cea58914365eb90834f956079baa7a9f658ab2a29f90e832a2419329153ac68e10e2452f5c8ab0c248a9d7e4aa34296cea3a7e97d067228a8d2641cc6509f5f925979023d9f522b310257c814ec733e8978f67d2454eb122e8faac4bc794896255a95920a743cfd1722e1574745d6205937a8ea092ab14edd42869d8da735588bd05514fd676723223c9d9f8b324ca72c68f8b8b38fd2c92a3ea3a6286cbd5b03 (by decide +kernel))))))) (br 145 (br 104 
(chk 7 2 3 2 5 10 0x09ea5e9b9535153f4de722bc972ec20d1359a14579769ba0a644f52f2555e4fd41256664fd0b9c820d1238a553312a5fa1a9ea26995dcd44295998a828a9414567e22a2553238a7d5e234712545067e854b93181846a6445a140d62fd5d574142576b1 (by decide +kernel)) 
(chk 8 3 3 2 7 16 0x02b2a2d5ca7274b911945b5432516b104e67f0b4586499a81272914c4b9579762125dd9c566133729d3f351aa2bac9a289fac66a1ab2d4dd355d832ca72768f334ed3f0c951c959f9774d516320d5566de60e8e5166e25a4dade59845a369ab115659b56ae56e6abb29c065a12bb5895e8da6cce630d14d3567ea3a8a454b0a33472c707a0a5e9a93f0d5a0a549d0c914eb3a445c93b07b18d59fafc4ecf42753db8a832f9c89923e51c9729e1ab12b48ca949d1575163f3598c0c0d5ba99a5ccfcbba6a8a2045593aa299b712541235759883569455395763233471564b93e44d3226e2c55695568d544d96135b1b5566bb0b119b71ab8952ac9d44d3729cb1b1abc6688cdc49544d3a6a8af9bcfe8317 (by decide +kernel))) (br 139 (br 140 
(chk 7 2 2 2 4 11 0x0cd19259d2c2acaf4a82da814ad05625f49f2b4b164c9429cb92cc2e6eea52ba59ac61e56a9616656c3d3f52c8f64cbc4bedea59762eea795f6f52d472ed6216641c3c61a5c30d074b1865896689aedab2d (by decide +kernel)) (br 150 
(chk 8 3 2 3 5 17 0x0b1a5e61d249ea5e56932106a0ced62ac93d2c45c94b4717252a7c2c682ad6395e7302e5511f4d197906545414ec834ac3c3c93b1cd2a9f2fc5461e3aac5865045461e4ccbc87afcad2bd2689a5c29a9712e63d068e1515889aac506c724d5aa4d2c27c916895e5686895e95a084a9454de6a478fad1059d2d2a5fa2629f459ad05321565fa9689ae4992cdaa021ae6b26aa549112a8995663d054a0bad505ca54691d47d2e95b5914f172c31f50747073244c34195f350b19cc8330e8e2b4b320d4a1874f9ad0562bb (by decide +kernel)) (br 151 
(chk 6 2 4 4 6 10 0x02a2a094e9f95f351579a89bcd6a25bd37286a5cd6830f10f21e9f95e9bcd682ad13b538ab2c535435664ed5a505514d6064d50d9f8b32ad5ec9 (by decide +kernel)) (br 143 
(chk 5 3 1 2 5 12 0x020d67334bfa396659d3d4f8832355a578256c6619a289a34b15d8832b456abd9335 (by decide +kernel)) (br 154 
(chk 8 4 2 3 7 17 0x02945ca7aa595150479539325054a53c9faa34158a0c4593ab08b3688586936318f4b2c64e91232c955894b434fd37a08a5a9cd112a53a962fd3ab92cc4f5064aa6eb1a8c3c4995623444e06ab2757252c5468363265662c3415284594e6594f59d05629116617351aca06544a55767a103a0d0d4f25d7e2068321ea890f9ba9f41589419fa7c4b98e514ab43d371124792a46906c7b18b131d3a0975750352d62831b6a2ad0a3c0c9f22c8f558bf4c8915391a5284990741568459044f27e831235158b242449952ca525516688b3224cd1060c3a2a6e992c49168d8e822ac9f12212ab94fa344fb244aab414bb19cd1330d06b1a8aec068d06870f3255d3989f2c4a1838a048d4a9630f4b848aa23891a9544ca7a82b15d899234a72c59aaf (by decide +kernel)) 
(chk 7 3 2 2 4 14 0x0055d24935f95e5995a14ec12b4af4a90244cad11e9b9764b8ad2ec9f638912bd569552d055102b497529560b23aa94924e87f25d0295a0ac42ccaf489320fb41539495295a4f8215565393f495f962c9 (by decide +kernel))))))) (br 133 
(chk 8 3 3 3 5 16 0x0103414ea6496a2a1be7298cfc22a97a269bd0532226a58952648f5d93b2d1074de3f31057cce831558b442c62b0d1435d92e12f3f2bd4f2ee261630f2bcbb26420e1e4e47b2655e55d76b31229f186978f9695052f058c3d33b3a7e4a43d3f33492d0d1352e6f3509ccd4d52ed2a568972bd622ac98ac46697613e5dd65725693a27d63358f815aa9a553737ac62a2ecad2c4356731f8994112a2b481a093eae8af9aac64ac710fa092205ca1c952c64a8fa5a98c3c5848343a5e83ce44ea5eaf2625caed661314ad64c105d93e9cd652b1521ea596626f4113ec14ac9460e6260c7c4ed3f1e53559ac49c92e5da4a8fc4d8ea526e9797e43d1f4fc33925979635741d6615a40963354e458a82294b127c8f9aa932563a1ac9 (by decide +kernel)) 
(chk 6 4 2 2 6 13 0x13947c25d720a72ae330f26d829892d2a69994f194c5630d1194b53d4e55129d0d09da0a72a9a5b354c61e46516b31552fd5659a7251cc12c62703 (by decide +kernel)))))) (br 140 (br 96 (br 130 
(chk 7 3 2 2 6 11 0x095c0c1cca5254d5819394bd439092f29e4dd4e664ad391395290333639b42fb3f9088b4e52b999430d599d1c2e6ba53caca3ce60627f5713344e8f25133a3a7f3963a749faa29ca4225664977572baa1a8a23cbb35673479993f2aa9ccce5f0d (by decide +kernel)) 
(chk 8 4 2 3 6 15 0x0485173fc9cac32f12145d2a8183fa429b63ab42570b3fd174beba7d2748592e26c458e70b63a2e91a06256a1bfc2572d40c5d03a590f4ae5f4d1439da562ae95c34ad102a3c0c4ed5b218b8aba8f314953b50e4643d239792f9990345c8b89595a1e9d31c26cab91890d762e6382ba55feada08c728e2ae1e8194f2555a86c5c2042ec832b4a79fc561a21a559dca725d3b81a2f23a6ac40e6956384a98c737f93340c1f48186afc09545c34ee53ac6462969318e5595d18e55d3563035162e1174aab6260aaccd3f86c8d1797b242173f1264b98641c3d2a998a526c53936ff2c58e17e23d1c418da52d3a1069596c3e2e43d3927e24d1787afc4592e3983992e9f99a732f13626d2e87ac61a2c49f03ba6d624fc34224a596a27175d85dc9427d7e58c8e06d5 (by decide +kernel))) (br 106 (br 93 
(chk 7 3 2 2 6 16 0x044a2c9b2cc7f9364692611a28c4c8726d7542682868499c6a2ad0259fead1f4c39faea4391a15b473fce296a545592d17f0d2133512d30a555b311054692a9f0978589b25ed643d314aca8a524accc33693091372da384d9164f9e45ad4f96a566a40d339182af5344d2a63cb49748dfeb12ea9c9165d46d23445a674b133bac4cc284896a54cb4d66222e25c5f1dc6121c7f4a93e255172d1f562a5 (by decide +kernel)) (br 129 
(chk 8 4 2 2 5 15 0x02ac51d2b20ce24480ef3f5f90645e263ca052959a7413a3fd1d35639164ad170de43b354b44c92a7291a267f5993945c9ac3d7ea11054f8e24a94248efa28f294e5234d61a1c495116a124c8766ae443a6a2c2a6d2ca113b13a39358f941545254ed352862e4d439a5646ad012dd46da08ad143292069615b1789889d053aa5157a383353a568ad27ed3358b89a935296e2ad1619f8adb496da8a9b47948a392c6393a4fe77294d6561974725e46b1 (by decide +kernel)) (br 153 
(chk 7 3 2 2 5 14 0x02c30d19d352554ba3a0c5c8a7b7a7cb6a82435352968f3916517745cd65e9fc3c5850ea08f650495287029c820ab1a3a0ca3a5ead1421c5629f2eea3c3ca3ce61a9715355d3f435558284368f295684aa0b47205354f8b32ae1e9cb1c4a562a5a0a9aa829c94124d9b2b (by decide +kernel)) (br 99 
(chk 7 4 2 2 5 13 0x055e570517512ba1a5d623fd355254720d9a1b416317a383dd4dfe834ad3525743a58832848189cb410b9aa853151c7fd059a5891712a588e6a722c598e6ada58ab0ff4190eada1a270f19a89866a26a726ca0a5a50936ad7fa0b39 (by decide +kernel)) 
(chk 8 3 2 3 5 19 0x004d506c38bcb441a564f84a61b4327243656c315a9318658a7e5a2c45893a309264094e43acca527c0a197ace725890d2cd06a192f4fa572d45cfc20cb12e52e2a650aaca719a50d314b53551ca54bb0c7f20c3fac413aa8a5a976190658a062e498a9afc96a7e3f9422fea23ca5420d2e8105d5069fd0d2e5390eb186852c5faba1c59e6a5299cb39cc0db473f92629436a74933b812b5715836d1e967f1cc89a7ea54384e9cc8153cbc4d69626295668b10e697d2c9ab353b17598bf25cb14d5434fc16c739c8f2389624e4732c4fe30c930416196ca09ccb14bcbd3e0e66d1724e94b4324c830a554eea1ff4329d06b10bf1e495368b1254cb41acd170f (by decide +kernel)))))) (br 101 
(chk 8 4 2 2 6 16 0x015e96cbd3f43c09d94cfd1627264cbd5e1b5764fd5a1de1eb3123414949632f4e46497e97a6a9ccfd163249f41484a869692d9ccbd5e4fd2f4d5054b84fcc50512948e8eb15d89aac61f0d1335f94ea381025ab250e5c52f77266a8a96a6d1e5216a53a47611535153aa8a1b395360b0319212ac95a94a27ea6d248352cb1544479564fdd51a50535545253693f2c482a829196120d6298d1d254e84edd46d56856b249d052dd53b51ecaa08b3a6ac42ac8b2754aa59622df0d64cbc529724e8ad58c9458a7615f5d4fe5e3fe973587947147a5a5c2551a5293e58abca38b1a6c3c54d1aa596289aee5b170af98a969d9769993927c7fc3cbb2b44ee1e4f89d56976b12869fa968181cd1a9293f175dd6d339a8aeadaa527491ce5252c4558b18b9577f8ff4eab68208d5dc5d334be0b21 (by decide +kernel)) (br 86 
(chk 8 4 2 2 6 16 0x015ea6a552145490889a86ff6393f81ce442f0289a5aa291790a0699855121a1926af2452d9ccd463a063c887a67611669aa068ba674189825cce57d04a09e52d2164b450e831340efa914a8968f257c5c638c757a7eff90a94435365fa263993f918c77f89320d252bc8f8b88bd452ac922a8793e18e9d45421e9531d072d4fdfe0ff1ccf24ea0cbb8b8b0dd42758f3581a422433f91935506665353550d4112144cbb9f94107341cd53a4ee5b171359fa2f2392ac46384ba2a5daceb12fd4b0b9276ef039f8aaccd154b68e107458b854666324128b35f906a1ac67e5162e57a5451e66a5cd64b2913386a5613e90cfc8695f339183694a7314a3255e938b81ce2e43a270f2bd660b3436c33f038d84b186cce532f (by decide +kernel)) 
(chk 6 5 2 3 5 12 0x040cc75bc5fea73318e4f84fe044febab154c9f8a9aef5d3358f5199d1c276664cd032ee7f2942c0b1bfc4c66c852d5d94aa399317116486564cd921f4539cd3f2f (by decide +kernel)))))) (br 154 (br 146 (br 144 
(chk 6 3 2 1 4 10 0x09ec0d532a77d27341063ab4bb89cfd2f15b3717d4e8bf1fccb544a187899294cb5d85293ea12ae296c644e7f41544af56c5c5da7305 (by decide +kernel)) (br 156 
(chk 5 3 2 1 4 6 0x03e4d55451f0a7898abe0d598fc0c66953a597f0f (by decide +kernel)) (br 153 
(chk 7 4 2 3 4 12 0x17d284ad0f99fa1e95da495d655d1691095a25eb931d47508b4ab49d58d2b51df22134743e92063c4edaa6d1e538125e58d4731ccb828275472b65e4da85aa94d44546268596542e1e0c7be99aaeaa264c4e8f61 (by decide +kernel)) 
(chk 8 4 2 4 5 15 0x0589fc3fcc52f16248cb14153e153b1a7cbf2cd234599a64cfc5692b335664fabc9193ea3a569baec4e99aa38cd6a9130cdb1d655ac7262a089f505518babe2c49fa7c27542d52663e4c5172c53f2cca72659a1fcb11c4b928455d179ea646a932cd5d9834a45a6ca53517949733f163a9844c4e7f1f0a11b62f510632c4cd5462f415684ba847352ca7978ab0851fd5645c9f63ab59230cd595c0c606165847f42cc922e64ad2b1a96cba485593a66d945753e45966b1a970b061cbcbb3362e26566a5b54ac8a5ab616c79889f9634bdaa5895ecd27e4fac663ab4669622be7a2da4c99a9d85da682504508da083ae88744a85414eb5421d425793689a82ad326a30f (by decide +kernel))))) (br 101 (br 139 
(chk 7 4 2 2 5 16 0x048962bfab44bd1c91a26bb08d2bd5a2349913257ac431932a511e9f5dc8427a86dcd6b60d93429315ceba12a5ca140f33113b21c39ce8650cb34ed162e661a355d5784088d4a9a22354ac311a9312f4f4bf98d0ca1973214b9432cd7650e970f094afd212a3054e9aa4c962528a0c14b122e8e0a0d853a52cc4b98794d53d135d9924bc2c4e652c84a8ca55b03 (by decide +kernel)) 
(chk 8 3 3 3 6 18 0x042c344b1868bb4e4afb3cfc177294e67e97c8c689669fc4d4b09714f0af5d99367296534d4f52f44e7ea5886a5cc9216af0928294a7a8988d29c8692268a5c5552eaea7323978416725d8b3a5e269fca52da3ccc2b543a3959538fe4b8aa971586c658867523854e6a3132b2569724ecfe524253d13a4b92256a732f91c0c29d5648a6e122ad4b937578f942539275aa276a3a66d528343255131624fcdca893f613442b43fd765e1fca52352a899a2971fe9ba8689aec5c88d6892256848bfd2a30e5e89ce65a98c3c13b37828b32944fec299c4cff56899ac3054fd3e4dca54153308995b299bd0c5466f575d9872b543818968a89cd5b372769f95a10b63ab976a5bfd2f50e1e2ed052072f0af7fa76a9cfc0ef137fc3e7321 (by decide +kernel))) (br 106 (br 156 
(chk 7 3 2 2 6 13 0x0bb31c5da35292462cc50b1cb92eeb25fa9697a670b0c39faa22a29d95a5e584586176d51c66aab3b19ab3d0ca8cbe5b0f282b1a7e5d90f2ce5e103b6d1e5223e286c2a0b1d0f96c4c106b0b1d0325b0f161b1ccd42252a14fea30d (by decide +kernel)) (br 129 
(chk 6 4 2 2 6 11 0x01560f3615455a2acbf50c7cb30e2618c3a3a56a8a3e59cbc1438113b4313b6189a7ea88c3cfd518fca49fa5e426af23296b0aa317 (by decide +kernel)) 
(chk 8 4 3 3 6 19 0x1295041b5492c61630c738bb1c94ac28b89187f18ccd2af678bd2562435172551f246a259d61a0aec8bcbc5ee6e1874914fb5d45418ba5f4b14966943a582651eb124494a7f435da5f13063d0e8e5742ecb32aec24892a12aaecfe831f4ac4688d55e3e97cb5f207356967672ceb0885daeba5dcb51711fab88fd5eb258cdcae976489632b4f54b1555665b2fa894d13b8f95f4ee9b7f039aacc324d9a589175f9776b2c627415c4b4b90e418fe5da55861fc9959d5c47ca6abcdc216c7bf8aee0d3d8bd0d4b0abcfd5d5462f2f98c3c42c85a972b878b15654b948a09233f91a26061dc66e57457567652462655e56a8a630f1874b97c2487a468f85dc4c31dff2d21b232c7290bb89d1ec2085d8e7f290c7a3a7f1307cd065a5c97f0fa192347eae2175547d1351c14e4eace26a8c3e5f33 (by decide +kernel)))) (br 86 
(chk 8 5 3 3 6 17 0x00b12ed8e59d3f4126625c59efec755cb987cac4cdff1321a52d45639635667e0f957f0313a3859d8e7caed4b96ca4a0c8c2742eeff59334bf98c5c0f2bb2743db1c9f13e63abd3f04cdb51a3d9422ed5f298ba6687c8430f474fe521725d94a8324c50ca50f90c0c44d42388b6c4c4ccabac97e4e9c6c2489fe4a866d8442ec2a8c3d4b0284892448d9fb1e17139689d4351f21aff2af0b958639513e68f132bd0b14b8591f53d5389cb45449da3a970394844d664fcb503918a5d9c99966639771f1f259aa62b2a1be58f3f252a0c0c4ea7ea994b297137fa870f90ce412b2bea75150d33879438589f9184e8932aea30f2b26495f338989fc253943c44df22c2a19ccce1a5955152cab44e2e10e1264c9dc9121e270f1134ea1a45d2aaf5989529c7f50d2313aa2aa3172670912e8b8735391764972932ce072f (by decide +kernel)) 
(chk 7 4 1 3 4 14 0x043491c251748496a7289a430f19a5395e42c86c5c950715093a53a7c8f61866abd3627c9312b234590b45d673f216869815850b54e1e48d922c68e9ca433322f4b2928ba26434a3aad4224c33a7e9c89f8bb0c55b254e5285392a89aad0d1cc9d5896703 (by decide +kernel)))))) (br 133 (br 135 (br 146 
(chk 7 3 2 3 5 15 0x013aa99dc87292566824e8b5284a99729bcb44deb35d3344b4e6ad275622bcb92b45d0456a66f52e8215637d6662952742e5965693ab1529516a82c67356aacbb2bcb322d93170af2b4bb2ce821822ad374e68295528ab2e49d2056219a992b592545396acac4e47d19d4a5889552c14d2ac9166b156855916a117f529424eacdaac7 (by decide +kernel)) 
(chk 8 3 2 3 6 18 0x0acbe52b27e1924194aab274bb2be2e95cc44ae9a2c42c6cea555e82b0aa32d0c74a838a5c9126c7fa1c48aa638a55f2255324f830a554b5284aa6d9212ac7275665fce4345318a84d992c74dc536b32b0bb7c84bd054a4cd1f12e9ba3e4dd5c30e6f3931eb32d09ca954b6393b314a88326d620ab98c5d7ec1102528305555f65a3055599a87592621ccbe6095a4aa94c95593b2bc8ba56c39b92d5ccbc4f9a255c99d653b0ee4b84cc9f4a91a56d653b9bbe65a0f99bcb6625993725e5e26f2d15e4b839d0d56598a54ecc62ecb15658ad62ecab7c861cdd618b8a1638aa916398ff3b4fca54bd661dc950bf2ee9aa1cb42ad2a459766197f1715a5dcac22d42c72b231d174ae9a97a96b398819b2b4fd2ac74dc5c902598a130430d574acacb3142c7aca5e5fcb672d5 (by decide +kernel))) (br 99 (br 146 
(chk 8 3 3 2 6 15 0x05f50266cb5332c56b294a1a669f115ac9333882e8dea121c14232a54ba3eac51e6a8d55054abb09bdfd0e899137c8a194823c9d37ab32d2849f589311430952931156b12952a54c12a89a96a58b9f32da0ab45699a2b32d3366e4b4ad7c93b048a860a66866a6cad2be6f33aea9339056d64c35ad63968c31765895e4f9672d83a6e2b4bb08eb127c4d97655cdc47a0eb3a96672b060a54b1998ab1669544d5a12a3f90a44ab49122d9ac9 (by decide +kernel)) 
(chk 8 3 3 2 5 15 0x12b4a48b866a6d139f95f15094a544aa6dfe9b93152cb496a6657a5295863254b30c659cb67e4fc9d4b4af9b8969dc4e95f3708fa0cfe261cca11419fc4e3f390bb29491324a111a5793e5d94a64a54458a12e4b3428f62551eb111a58942a2ab6521394dae495accb127c2cc734893e12a9b9435952e720ca5993e50975768f0cd255361bd66ad9688d2cc4c656a5a94af0dead3249892250b34469423d8a14595e4f98d1bc8d4295ab18ac1c03cace9f969169987d47d36a54a847ce654d3e95cb5394ce0a4cd155885050596a3f3989b0413650d6652898a52ec14c8d1e52a23e734ed375593689ab445cde528952ec8b4ad6240acc1e44ab3656a592e9b95a89a865a2441ce3e245455ae2695ab444d2b9f902b3848c12448f91326cab48ab48127eb31134aa86a125289cce72d5 (by decide +kernel))) (br 153 (br 149 
(chk 7 4 2 1 4 15 0x01bc8b27292a3c2ccc14142ceb2cd2c5362c53e17c21ab19491eff0c15052ac927c20a951ba95770709b2b2a894aa0a2e0e9bd9c5889b4fd66648a526e8a9076494a955d88b5590d2b247aed83570a55d96655e7e7f99c1329519c6f20c7b8389ca4b052c582106955684c8f70759abc60929ac8949f359a69052c5839ba4a4142ecaf9bd64a5ab929496ce97 (by decide +kernel)) (br 75 
(chk 6 3 2 1 4 10 0x0ff252a8aaead27c94929a6d552f4e465aceab9aa53c777f8abab4d5aa8ff4a5139c95d929594e65ef9 (by decide +kernel)) 
(chk 8 4 3 2 5 19 0x0116344ce3bd5c58a6291aa29c99256539a282c6b12669aa2aa614d58a8a60aee92aac8ca7a465792a29e6512a2c6eaff5d8952bd5a26cb32b6ab292533907a2c52a60a724e52957b261a2738123cad162bb324416aa9c97656acf297c8af0ce12a8357a7c4197e0e24890729c3838a0d4b57d542c49994ab25355d2525a92b2d23646bb2c2aca973968c1c3fc8f20e4393247a2c9f5d894aacad546aa30460a8a9893eaf22d9244e721298395932492a9e55a7d96af7c95d61c9f132c14b54323ccb04f976b19499613a81415575516d5752a89ce5a33709cd2494be4142c994c360eab868a1a64973554e4f9141aaa7323495172f0bb089dfd76c12b4af15e21c8f27efecb9b81328727ca56593660aed43b39495046095e4791623eb2524af59c56ae55e5f3f (by decide +kernel)))) (br 165 
(chk 7 4 2 1 5 15 0x01255896a97a5c41e7212ec14bd074dabc57b240b5cde4a83a535341a262bc6d2264deb24b5fe834bab44b929a188b47856c7eae23e4a47e0ebb23e18f7ca64ad4a55e3552f9facc5d82ce3f2d83a5e94b44102b94b95e11eb0982a0c9416349265416351e11e95608b1dadaa1cc57ace0e52cb5764b4a514aaf24a494545292e94a9544e5abb094cb54550576b35699317 (by decide +kernel)) (br 159 (br 151 
(chk 4 2 1 2 3 7 0x19348d131232ccadb88f9aaa732d (by decide +kernel)) 
(chk 8 4 2 3 6 18 0x014a3888f5cb04aa8b6a54f94348107f0ef0d22f6d96b545b65b39b18416532da18aba550d919173e62683086ae4a510d95ac65a4e4959f36329582182950f9aca4648d2a52a0c6d56a6c4a4b56196341a269194acb1824c91e2b4d52653723cff9689508794ab4c126426c8f25562509824ccb61a1537fab4b1284c30c350d2e9b1574e6a6a1a1d137c825d0c8323cc31872d44e2e2461f43fcb5314aac42267f20c8f50b05a225452ae48f17229b2d3ebb050e5ab90df0d2c50625b43898b93d84ba0d131ed36286953352310d9cc4d5a2e449274c348c949574de4630e2f590c95066e8b9f31365abc8990914b2d2ceb0ca5315d84aa6252cb5234ad576a865d64d59cacc21a8b90eb9095868bab1286bf2569cacc5f9672396812f5959d2a5fc551f25a4260a869625fc8c162832fe5a64c5d828b (by decide +kernel))) (br 93 
(chk 8 5 2 3 6 18 0x012ab3d64c994a7268d0c17f592c4cd2b541a1ac2a985897e4794156d0e52284bf0c95f8ad58d0ca9b364b17125c8939162b3ca44aad7452e60f2b48c32ca099b438b949514336b2a4c1e5691d5c2c69a43672a0cdc26cc35160e14ac31492c6b2a684d9636f9194b0759d1f0ada292ea4962a0bfec6047ace73b18acc96265bd5e282a4d8caf44ccb52c5cffa985ca8b491630d162ff1f2b8a72a2c7c23e58d65230c16aa960f2b1f259932b08566c657d4e922c759a091f618b1304b1d054b17ab827ec7292ba5cc8d572968624a899ab595357b5ad432944e525356b32b0cb26cffa9a8aa1d5e6f2d0c344c8b5266f09 (by decide +kernel)) 
(chk 7 4 3 1 5 14 0x02c5430ff60972829632b21a4aab6a1b3420d166893e25233502a29728395c54970a4a62a0c1cc15899a5692b54c20e56a9b0489ab65b171a2564b14343063ef996864cde4a4562e23f2d04e60a58b065a52a0ca2a6ec395854d06f91072b107175691f11f9c95a95192cd59856aaa3f89b4c94ab34dcc3978a9917374bc5265eb33461357 (by decide +kernel)))))))) (br 77 (br 135 
(chk 8 3 3 2 5 16 0x01ec4b58e99db48aaa24cd2b988a5a7e9dc4d5390a5af91332552b15dbfcc58e3261a25695588554fd5912a9bcb44bcad137ca434321a12b2b44d9290886d0d6212a588fa56d0c24c7d8a8812ae72a1cac1ad8ea9a6e84c7c26f4da88bb2b6872d0ada1a5b2112d4852e48533143659c90a9d7c92d3452b4c4b11632152b0414d8ea99824aa72214bb284b2b0440ac44aab49baa6a6a7257b34a596266a76562b4b58994e4ad284beb068f0d1833731e5a29cc74dc5466e9ea722553930502274a72bc8d2b47349d4e430707190839ac6862556642a664346695653a047324d320c99c92ea6c34931b486a8696aa27d214ab047bea7249a7582274932ac733249756cbd25 (by decide +kernel)) (br 151 
(chk 7 3 2 2 5 14 0x02b88759a866481724f83a7d092444fea27cd1c51d214fc3486b266691a2c9ca56648914e492b2666918734e4cd1433e90922d9ac94c8c94ac9560891a64f9234930733b93e434f999b255aaf28610995c950d3a909488212817cb06264355a1d4ad52a4697 (by decide +kernel)) (br 145 
(chk 6 4 3 2 5 12 0x024b1548427a265829527e4307354909a2829071132122a86a7282a4268d5d76149486ce4e886c566e485055952ec124289929435213252a4fab4d59fd0d33 (by decide +kernel)) (br 127 
(chk 8 3 2 3 7 12 0x0356df5150cad54ca89aa58a0b330bf9994356ca43e9766494a12b0d5882be869528658be420ca1ccd2ac7568af266bb0c94a94ac783c5463a0e354554a9caea3072b66618ec15b62a9cc7c9688f5d894be53f094b1e669fa5b43568142ad244bb63cb5ab1310d25a4ba1b575d93955c2df2ba9b1c588c722d51958a59cccc2df2b4dd8611663aa35999aee0e2df134cd3f57c15eafd2ea654c7331d2999c1ca0d5d5b21 (by decide +kernel)) (br 130 
(chk 8 3 3 3 6 15 0x13327f392672918e304d14fe5b132be5468e1496394f5f14bb692f47958851f35f5466e2747d1cca5ab95f68463aa33308557c8984a92a0aa29ca873f89c942ecbf9ea5a0a5639cd2bab93a224969ccabccc40a7daa28f630a53993f2d2a73304a9432db6be46392aa8885267514f9133f92c7c51e3e868c34949f436564a6862565dc7d2949458ea629aa9b1e4aa3a5286d454399c1c52a3e4f93a1c48529421b592958e3349550d5f2b116428da398fe5791a9f10a499624a94abb8394328699c1e7257cbb24d435449f9f9332ec9f435391b424e1a850739689faaea1cb6669ca94116812950649a758321 (by decide +kernel)) (br 137 
(chk 7 3 2 2 5 12 0x026e9fc84c15444fcbb90d0c272a1cfd334b88f5d8ad5789d2053f50d8f2526ea38a3ccea224ca531cc954cf9086ccd1e9cd1cafa18f905ddf5f22758f4792ca44ccbb504a192a6e9c81de8e9baec4cce25294248b1e52d5 (by decide +kernel)) (br 144 
(chk 7 4 2 2 4 12 0x02a67b15b6d0da1273750d3f31d5a5059a46c5431e6ea193750e6619a2755a09db2cacadb6abcc74e543a9c1c86849c36868f84ad6271264ad4e44b446a849d4094ac72865652625b5952aec5b65656aa25d82b32b4a94b6da9cce0f29 (by decide +kernel)) 
(chk 8 4 3 3 5 14 0x05b448a6240a5a60b545953a568c71cc5da3cbfafc9451df2599626389d2b440ac421d8f5f18e95d464b2914b57a5a9c931674954e4bb3052d998c728a5d9629d98f2d4ce4a2bcc703252b2bb697f334b65307099a68a6cad2d31e0e0aa98922951423491ac70da324794aacd5a0755892a488a19cab43d89556a5ac11291cd5e2b58e1335dd1cc74dd1f5f12ea392931ccd0b1bba533f2ae662cf3352cc73366f437cc5415aafd0e663555122d432873341c8386a95b2d12b334fe8ea992ebb20eaf9584b56758927334e4a1a5a54451d67a1a6f151432d4e576638544deb12fe670727e4cd2d4a84aaeca1a5c9d58ab6530d (by decide +kernel))))))))) (br 70 (br 86 (br 99 
(chk 7 3 2 2 5 13 0x0b1139439631f10aa1c545797641cdf2113f21b519c89bcec872664568f4fa187f1094b4915887390a0e0e52c3fc849557ca414f214ac953551f41d0658d5625458aae86ff0154bb214b4bb8391540d4552c29f59b6a8a4a50752a8321242afa1c5c4cd2d2bc91948f928e2ae663fe2b2928a4794b214b48babe8713 (by decide +kernel)) 
(chk 8 4 3 3 5 15 0x10f10639abc4be6225e71b090a4547b2bd2b908794b49758d0c21c730deaf94d4415189906a70fe0c74339922ab21e1e2448f2ac730fe419432c50e6344d760c66f162ff4b8971fc89a444ccee734990d1cc418e6ff57be4479560ba4b9220ba2c8aab12453f3fca494a1a95b5447a8a909312272923ea31712655997233bc0ca18ff48e820ff5da1cab2a248d0e9724ca791f40c93339cc1ff1f559e45d92339926af38881a2687aec41926978e6af0832191e528fe52ce60aebb4b8bb21a930867320d5f433087f8aa2a2554b471398c2bb039cb5569758a543092e428972147f5587f25c854987f2150e1039d94b2121c8541841c7c30c24853985ca4c5ca0c419cd5e9f (by decide +kernel))) (br 106 
(chk 7 3 3 2 5 15 0x013b0324c8ba1a91a2c819269191f43eaea394748d2d8b9170658da714e92a275430361aac09d255864bc3c8b244834cea2a72948792a51513415234a5398190343e2e2a28125a42a861ab911325494a1a4a974a55588ba1e5d2944092ac344d4ec71f28688b435724c52a24471246994f9034b4b94c54abb (by decide +kernel)) (br 76 
(chk 7 3 2 2 5 15 0x00675f891cbd57031964fa5f0f226879230731fd3f634260ebb0ab1ed4243d2127d96af22a65a562ed0345e521f30f2bc4fe2e86a8a27e50be6424ed479692d5153f52e537112f5596257a442ecaf94ce4ba12d2be0e89aed1725296a273f0bb58c5646117559170f2bd077f8bb04338ad48b93e50abd9343 (by decide +kernel)) (br 101 (br 175 
(chk 6 3 2 2 4 10 0x0ab4bc86c4c9f4fd23226bb13927d4b44d5e20e89a7e9524c9f5dc84419924f9434bd3f89a4213a8720cab27c9191c0c2829d976ff27e430f (by decide +kernel)) 
(chk 8 3 3 3 5 15 0x0436469786d8b9fe4188aa7248ca5133e5174bcfc486524fd4f9192948c869233f3e5478994b4fc44d4b2127e2ebb1375893e2f2814ed562f32105e4e75790cec274e6484cec38b9172742c5f32d7fc3c2fc9fa8a64d3e2e51443cfd4794a0a14f5d93f1790864d153f43d2197c0c177291639493b13a3a7e90864a7f1327c8b4865e2c4bb87ccc58a621872996a6697a1e21e722532328b375052f43e424c4a2a52a0a9715141879455dc862eaf26e9d89c95e672c53f2ec9f998ab29cbb27e060972bcee86ccc2c4c92ee53034fe2602ea549327ea689aec44cc32ee522c53d27663038b841926324e6819864ecc5130b93fcbba6ac29ccb61e1175885b7ca070f0b92c683bfcaf5892e49aec2e6c242a7e4351 (by decide +kernel))) 
(chk 8 4 3 3 5 19 0x10d4843fd0648a9c9310d9c9729f1214ac9f5c94f535474bc832556a5894b430458cb2924ce247812293174834e87f4fca5235c99220c3fa7cc95a8870b930c87256528f22d4a5885c9864acca4892b293e448ac4c953c0c30d174185d4e53a10a3fcad626488527448ac51630c3e8d281a0d171094ed1541d7c3fd7245a44c95381872194a0ab93248b4f895415172428aa148b52b1c10aa72851649c3c0c31fea25d16449184399f2551c51e45a462e45d24c68b1c2569a9ea9e499f27121439b253e1068bb340ceff418a645ae42e4cec327cac8498dcc324652173032554322e46192677f9f271030a5467618851fc6d5c867418243174352b517fa3d4214f45a12a152aec555069c9f297a2e45a523fc8b2e576498e602c8aca4bb087a7283a988122d2691ae6861069c93994ae49c99a8ba9cf6af (by decide +kernel)))))) (br 161 (br 145 
(chk 7 3 2 2 4 12 0x04ad4130d1326e8295aa0a9f210958b9a28694f30c7190a5a1828b2ec832e48a8bb90b2c909c44aab55f570b2ab2b117ec92940af869927165ca62a335051152957729908c94a5059c85790f2914a4b56264a54bda569f569ab3f (by decide +kernel)) (br 144 
(chk 8 3 2 3 5 17 0x0a1142ad2044c9565893e1270f4e53a11475174838febea752d5084bad458cf52d658a11e44dcfe31c8f284bb5910720d374ec8f3490e4c9422aaab274a138a4d5af90a13aa962753708549a9650ab5f26396341107be8aa8b92c6066395e24cff0713386a2e81b2d3e0fecac1e72434aa8bb07958ac9270d1fc9ba2ecb5d8509c52d03d9c4a149825d656213e9740cbb4c87f24d5e28499a0df55b2911741a561263fa572f81866d655f4be664cd512724b96299b067e1424a9334f926589c44f9124992a4bb042c742cb5789f2acaf3048395e93126a12c5770514b2c4c7a08c123ca9a5f2d2760a9485c98e55d04a0c5418e4f95e36a86da41e5aaaca55aa5 (by decide +kernel)) (br 150 
(chk 7 4 3 1 4 14 0x063be42b5625260ea5ca5412533b02c68f2b4fcc77c8a3d8c5d98f074fd5394883d1daa4a4d59dc349fc9458a561fec132c98ab420d3b30cc12c6ada3aa654dfeb17cc3c43ea69da822826abfd8e9fc4c89a1ea3a972f (by decide +kernel)) (br 138 
(chk 8 4 2 2 5 15 0x052443d4758887ac5a2a598e14256ac4c738cc42aeb1304a5928af334434cdbad1cff27a8699a56d6412acb8699a5695e15a756384acf4af336fac915a9e9a2a59885f95ead2653d334a5ac6594af6695b25a0c5c2147131c45ac54b8b9399f94b9b8c10b15668ecb24aa68c73fc95acab666182a121aa9ab656f90a1142995d9722ed6a22c27aecc7176639fd6213250972b10b5284e295578b39172c6b257d364a132b52e451e06ab21a45d4727e7f5dac45661a8b992af65831caf83d354a2c445e8ef92945fa262843e50da3992795894b0314781a5628e49d85f3331763e52b40cf34b0873fb1c3fd590e27c90eb131d42528c764cfc89a9663abd5b29 (by decide +kernel)) (br 135 
(chk 7 4 2 2 5 17 0x015eb2c5e932f4ad390a4c1cd57c8ad7f85097e4e8e218d62c11922656a0ee5595e9527d6240d3acb09d8e6b12e95d7f9265d592157034c94a5d95ead07f5587f5883fd3b5d568c35d94ad509d8fe412ec992bc93569476ab362f310a12e4ad186d5095524815889952592143516a9c62f25 (by decide +kernel)) 
(chk 8 4 3 2 5 17 0x028e8b9930510a1fea28684e8e22c7691c51e5b683132b22744edd45894264ab62751a387b2b228e9f0febb5897f51838a693b6332cd5163a6a7a2ed63bed14a552c41ccb2d4b158e9ac90833f889d1c93326a231c953268aad8b93908765b24ad1fc22cbb3545fab36332c97179fca45260e5de7e2c6a4c1c25483506ea52a5ead20e65982264c7568435a85da9ab0a5256975625754d2b592718bcc42c53f51d2f94a0b2b20a545495647f97a82638992b252d8ca8a82ad1725f9225949f13ea12e4b52c4d55d9515d4266fe93569c49495a2b4b12ad513fb262f250babe68e82a722e67f84a924a122d92204c92beceb108192f515895e64a730519b64a8eaacbe52434c92bc5550e2e4ab23cb52c68e0b11dab2ad4b8771f347345762b55e0f97fa8e64ab48f63ca6262ff2f1834731e4b33 (by decide +kernel))))))) (br 106 
(chk 6 4 3 1 5 12 0x01599dc0d3712f2b6132515981837a5ef996c3c29ebb9690533433483ac46fb1aec47d2d0f40e8e0c796d1c9143d03170b943e5aff (by decide +kernel)) 
(chk 8 4 4 4 5 18 0x048496ab290a26ad09ba5640d6491293474793e4b458ce64b6269bd655a57c942b4af2ec9f96a0618d4f40c7b54d3ba3c1c4fa1e56cbca3897305399d85be778397aa6304ad272839394fe76a38acab69b0d95852e562eeaf2d0a5d65474ed66498b12b6070729698cbe2e22ead16154e6e81b2c9b849cde2eaf88f24cafa9c1c9d95e9f92e2b55581cbe424be26f91099b8589023ec4e8e969139c881ab456c4d2d97a9a8b884a2e8151e4a54d3b0a3c5ec628e56ac677032bc4ac4b5893e50926bb83ca45da7253513a39479b8578b15dc5d132aea5c858215790a52a3a7292cdd9616a58cdcac9272d4a49bd1d534e60e206aaa7d3952d4797c144b60a58886a76a9a96b0a9b2d05dcdd3babc859620c9308bac4f918d0649aa72183bfc849314a492a52ad8ba720e7173fe1ec9 (by decide +kernel)))))))))) (br 99 (br 127 (br 97 (br 106 
(chk 7 3 3 2 5 15 0x041a7495414a512a9f25aa3142534cd1429f94b2b8c820ccd236725d93e6345e6a9e895988a1585310a95daab512a6a5a7f3509f20e3e9fc648bd1e5a282cd4651b237134c48da561ea70549d52a205468991f44d3f828a6a553d0e3310ce3a976a315250c16369b (by decide +kernel)) (br 96 
(chk 6 3 2 2 5 12 0x04b41f54aa323252e164d84f2150f455171d5929512d9cc4c9684fa6df23ac84b109d214959c8286324d92a9d90a5b05 (by decide +kernel)) (br 131 
(chk 8 4 2 3 6 20 0x0285510255475f9c8a35dca53d146af963311635da82aa8c1ca65603590a669073f47ca39c8839592aa70a14194642aeebf2108da154e51c54aba9a95cb44fabe9e85dd148a90a1aca78e2835d8a34fcfe524f5158f88daec2162ac9988b6c850516d21726a7838a9d3da9c6c53e531f9c92919aafc14a115146921669512867b1b958508bb82963591764aa72a7ca65aa91428da5a5cd0c28e5212951a5413e8122546b996c2c68d76484c946d0b2420e3294a829cbf1b8285dc6d0b33947939fa3e2db595054d42c5293a25d7c4b485275219c82867298c6ebf83959394c49591b9cc841ac9542c56a64e55525a50c552b46e869b (by decide +kernel)) 
(chk 7 3 3 2 4 13 0x00751748d50a0c58a54a522a275f252912ab14d95a7a9aa2a7c89e974f9534cd25672988a944a9c828449f252c85051b54214b051e54e2252a9f20a3694e4a88293c64a54a59c89544a6c4b5215291a649213393a4c444d0242be42ee5a972254220496a9485275721128aa348299cc9538f92248d07b4c515468c94a93a42a9c5290a3c9922eca54693a15d429b14a44a2ab927e36a3 (by decide +kernel))))) (br 106 (br 137 
(chk 6 3 3 2 5 12 0x04cc82c6c9da945285281f6729d40dc4b18dc646289da448b2254e56936508a926cbbbb9592df192a6b6a0aaca6b39153b8d0ca4ac5419fcb45090b465462444b676a543536c1 (by decide +kernel)) (br 153 
(chk 7 3 3 2 4 14 0x0131baa837f0ea41d0c25b4d459061469e963314d4535351fce61b2b10d9e84d90e3c9624aaec86a8ea24e9314e4525392561aa360c9ca69069d9512a65b1f19a508a6963513065a9e8afa73592b2a997ea4d353d98c6c8f93f5355d9ea4e868a89631ba4860c6d272a6720ca9b162592868305 (by decide +kernel)) (br 81 
(chk 8 3 3 3 6 17 0x0a12c4c150d350835249fa96a75494154453b058a5366b17117a683ca7e419033b22e41a934db7c640bbaba9b492573d968bf13b3d988a894929ee24a8f69115a64cc4438f2a12c43d9624f92ac18694d112306cac91425892aad18244d442fe926592a9f21c31a62b2aa258aee3229c629625492a9714e4ab060b2727e4b5350971f4891d582409634932c608a4aa34d4ee5a950a292a43d7f0665cc64e29b2b21cad2ee330b0829834d8c9f298a6a15a9895c9f5b415a57a6a62a7314a69f23e6c68396c7c4890229d42112a79f8b15295150ca8942a1cd5f20c6bb47ca5a7e8b90aa702f912575251a43962255495293f8305695c9f4e707439894d13662cb5831b (by decide +kernel)) (br 65 
(chk 7 3 3 2 6 12 0x08121d0f0e627a7143a3246e0a9f25421c43c7c9550e368c847d434392b2d22a6c95a62286a0a2f4747e5a0a1d650f31464cd8dab44b62e1ec3d83dcb49aa5b1b47cc6a9668a94b60aa70a72b4954682b50e82aa41bd1aa720a9b0ad44a56a6bb13fa182b4794b93a7b389521ed0720e7f54c2b52e3da7e3fa0f4396854a87070f627c87a9cc636b1 (by decide +kernel)) 
(chk 8 3 3 3 5 15 0x032c56cec9f052952bb658a52247b2054e5f94256c5c2a4da0a93890d771f27a5349f96866aa67225a915295a509822b252a7a50a1e631b07129d769ec3c8b8bfa2e569889f29c3daf631a0e2c54985a2c3d92a8cb2ca4aae0d646ab4a527ca72c5760ad8c9531742d975396841d3e5694a3c89f58a0abb25e4e17f1941536730bf439525894a10742d7ea12368ba561c51b4b4da2ba0e0ae468e2839cd2aad1314b6363aa2e15c8390e3acb4e6b145895a77194f4bf15a60965506965fa8e9ec9c568ada386b31c6d3743 (by decide +kernel)))))) (br 96 (br 88 
(chk 6 2 2 2 5 12 0x04b44e95aab1411f64e8f90b4651f51e5a22ea6958ab49d2b22a7ccb6867313b85856d0d1b5594f3307f42d16237195392e10b99ab557130710ea975694ea3 (by decide +kernel)) 
(chk 8 3 3 4 5 15 0x047d2b46e6625b4189a74898a710d486aa9ca569b99a14a1a42244815193344c5fa668990b0d1435f9434cd5a3f9372d085629369ca4f2155be4a18a1a175d5265a998a0d7549989f209da930b9693b8c9cc42c7f459374b4a83ea1663096d05223eb148da2e8c916ad11640ae4952ce2555a95a6d4614339137554b49c84a8fead26ce626d464566696d06422825054255ab4a0a665058b2123e4ee672d0fa2af390eaa4aae5b0b466262a626d471f44c46c9f96c8493ce428e4e90c660aa521a0d239a140eb4398a66466368b0813ea6d7e50c8522a730962947e9b4a8711eca50a74592a22c4da2e9529e6245e32ad1360bf3d8fd174ac35460a309551c9e9b192330d2729b8281d41125672a0a32ad43626c9 (by decide +kernel))) (br 131 (br 100 
(chk 7 4 2 2 4 13 0x00a1095949c53f3320a668c65d8ea468bb2c50a27c91334892347b5389f4aa0c3890a267874691545c4ccce93ca4790663da2f1b4a841b348d0de9518d4244837a44890d28d152a09021526f1ed1a9553a8c3d9f20f6914a94a2871b4cc39902953e82db3328c7b870a6cc4e2954692729c998d28d09f48a54a186a6c4f9524692a0753491a8311aa710b0e67198a55460c650a82a307e3aa5536ad (by decide +kernel)) 
(chk 8 4 2 3 5 16 0x09dccca950ca1a36bf08b1275694283b18969532999c846590a4691227ea1a669da358a07118d419cafd3a4193f4cd2720d4356a8c13654cfe422a66242d314553d9c81969593a529ecb50545caf8fe54c840f29b22e43533984ec9d0b09f4d9ec4aa42ad998954f44aa7a9ba184695e243054a5528590b9db2c5d9029b09b4865a4eae42554130863255223146390ab546a505d11a4aa0a969c47521439ae24a4509ce163fa7c32cb9254f691458a892b6309f4ea14a98a719a4a5429ea5a4ec7f4b53b639389fa75153348525a75a19c45790a2ab5b1fd4e215424aa341ee564283a8a2348e6712153ea941849d3f0b08b858e73308d428a138a66835d8506c699c9c0de8b25c9f39c2c3984b6e329505068aa63435691b1439d8912ac9c25e5a8aa1a2766f65897569430b171378f6a90a79095285a3546b1 (by decide +kernel))) (br 101 (br 82 
(chk 8 3 4 2 5 14 0x012d4d4f2a192d46d35157439e98c163438a825b3d559174387857d0e2e2c5314e61615a3dabcb1119a5a7b63939cc1cea70527e938bb49d438b9432633b49c98ce62a1bc234c66b2e2f910a46ac42a519c1a0418ca94e7073108d48a62ab8d93f4c42c6865fc959d91998a732d252a4c9e16a32765583148d21cbb2aca9a3a7b358d82c6ab2ee164558b412773596846be54908d2aca9a394e53d76a5c6ca590254a772d1522ad1aa092a85ce653130a34a4ab8da7a9da1e15a9cced1b275312733f4b63229d530a38d92989a2ead2270f27c4c4aebb4b66a45c7ca82b0ab50f1771b11b51a7d2d2758a2728daaca30de42aec428fa9f54857956a32764f21 (by decide +kernel)) 
(chk 8 4 3 2 6 17 0x02fe7a46cbf4b55b430a945e5a909438da8c548a94a95a4e8399069c9a244d3421b274b539a1cc449ec698c8421c9550687150894e6625051b8aa8c4b683134692d4649aa9a96a25022f657c5455468923439a81fe86ad2a6522347f4d4a998c6c4d4d6538fe10616091a1d0531568712728d54cb443ce23c9121128d4b55258c44c8346d3d2d46d5b217caad0509dd54bb42d460ab275070f49d2da189395e4652741a5b432af531073f3d8236873111a5595214655a34439223fab66a20c3fab6631b0a9153530e2a5a8e3656a165c428cd6a38ff1b43e872d11a15aa5a7e5da35465493b4fc85f211aa344d4310e5590644c83b08ab1fc8327e860fa5f244832328d51cb4aa8a0a5a9eab34387abc4eeae948d14fd2d4a6868b07ccb6a6469569e9272145d9f254a349f2b49519c6e2ab1 (by decide +kernel))) (br 81 (br 88 
(chk 6 3 2 2 5 11 0x10b4c4f949c98cccbf9f2a09568cc54176f9465354c4be2869aa427115698a2a8d27f1956840c54a55c89127e9aab485539531b (by decide +kernel)) 
(chk 8 4 3 2 7 15 0x00712047d47e729d08aa349d38a42c52aa50d1b47d33bf91f46d2741ab41128d988a18a84fa7413f514693a4ce42c5122a17c9152fe54be438a4289a3e9d4c44a62a988164ea448d68d24e8da3e85a269d7ca867225d315052128409e711e4591acf6237311ad154492e8d18a4894346890a668da4f3924e8aa3699d0ce208d3393b3946e26f956aac99a2a49df21f293dfd3f9882255e4648950e7e85c9cf91427c88ca4446be55ea494f9fc549f93e09fa54e30b3e55a2675946893ab6ca9e857c9e9b319c8a74e453d344d8cd4f6e250c544894246885254ab8ca246691af90832fcc3d247c9528ba9c50a551b3114b22c53a673f45e6250893a96a1cc5f2ad8db242323bd85228982ad3920a451b13931c848d11a955691b4b4899521d55a4a98536408a7a6aad133bb93e9cc84a689b2c3499ca0572a5 (by decide +kernel))) (br 86 (br 88 
(chk 7 3 2 2 4 13 0x04647f227154c48ca1a4c494aaa98b0a418aa1f750e22276d4552aadccc12b2d4a6ea4c50f436662668b8a8f989a4eab07f4593a9f8d25590e0cc15df22192e7113e7f2982324f4b93e309c48d3da0c4ce620fe3890a539564fcd44293f4314341c9df21769a90a8b528a191a50e5af925298a562b1b (by decide +kernel)) (br 82 
(chk 7 3 2 2 5 13 0x0379cc2ae8691143185725396f4b44e5174346d2b4b0459bd3fa9a665089ca9d350a9aeeb65592a9ccce372110e18cc9c645fe8250c2c538a7c9a35164548c98c33a352d1fd5622c55e433f4b53609599c2c8d1fc948eb2d465711359988b8a8fe2565aab0a13aa6e8621c9691ad3a2c4d52990a6c5c66a29f2990aae3713 (by decide +kernel)) 
(chk 8 3 2 3 6 15 0x011b45533a19c44fe86832fc27f358dc8499a5a508715f899b34bf0c53349126e671b1398da2a99896a6a915059a25296a724a6168a9c57f437c84d6b7330ce832661c6868dafd1a03ad0ce248ca52a09b8accc4e5f24d494d3c9b99c6e422d6ab84dcd50bbfbe43e4ce8d4652d14199899dd62a96d0c4681434fa1aaa48ca521266a1923357cc6e26ab09f2241446d5f99a448f919a2ce20af4fe87150db1b16b4fd2949d1950d2c43542cd1e50646cac943b687941a1d364c4895054e0fe45a16549752369fccc7338cc52a07ca7ea9a173950543152a7194a626c9 (by decide +kernel)))) 
(chk 7 4 3 2 4 14 0x0909064edf54d19a11b77988a12562a1364393a48df54d13562922cd7c89d44aad051361066d17c8944c953e426e669f5d8bf20c893e49b5582ecab509363dcf552c90ab89898a434927290c4d36689134857253a9446513458f6418fe454f9558438febb2ac3611a8b29c7b20cab2e84e8fa4a8f63fd0c2fa0d3eb1 (by decide +kernel))))))))) (br 97 (br 130 (br 154 
(chk 6 4 2 1 4 9 0x1092752127c8f852c0d3f4853e8f13717664a273f8693710b3f4f89d295538fc6c544336b254a14a32b6a8aa67b8da1739 (by decide +kernel)) (br 100 
(chk 6 2 4 2 5 11 0x0a8c9426ccd92a5612a589422146d54d467b1b19aa284aa6e7b0911b526562133f92c6486ca410a36a84a51429527a1d4951b48550aa63739 (by decide +kernel)) 
(chk 8 4 3 4 6 17 0x02e4c120e9fa326f11b839aaa6819e832d858af53c83a7f5f42d524d85d617414842a60e9fc6c4a50b50b554d09b50a4220e6f1fd53251095353f4a90a4db06b32b1424da5a2a4a17c858c952e08d47a8411fa8cb4afc851a5d83aec3054e10b07494d554a328590713642c8d9682ee0e8d8d89b929aaa1136c111ab91aa428a78da4a1f31b25aa6b29f08f027ea78da575f4b60e89a354212e4a896a71f246e7e46e0ea10852347b2cc9537c8552042c861aa6d7d7210a4dd45821374ae7ead93ea106d2ec9f50a5457a3cb91254ac9f4ab06162424dd7c2531b4f6be1424aa9ea33f304284c1aca7f0bb5ce4839250ce4bcb485536165ed368c907215255492d1374fca34865654c94b68a996c1c81952136854b53d53c6d3e4649b236855d89094260d7d191374fd4b5251e51c2e72a5 (by decide +kernel)))) (br 133 (br 131 
(chk 7 3 3 2 6 15 0x0085aca049d3e42849b94a3444a521bd1e08d2253f2d6888f4da9427e8f47dfa8688d50b24060942a52a65b593a857ca425e5a94a2aa54f9293546a9745193ea55d89f89da2aa1050c556d9fa04d1948af0af3aa3d4a60d667264a544b4c98f925378f957b3445541b59295046088f295771bd3f2bcc12a65b593a88aaa2a164811f95a6f5996a3d1510a25c7996cfd76b1 (by decide +kernel)) (br 106 
(chk 7 3 2 2 6 14 0x00694a90ea99fa3e479c4a52047ea5a9c956c125a2628b9b4c98f91f4641d6732d4a5319f84ac7d3f95acc9ca5251e6247a260ae15d138f91f8b96a8414a9555a7e2952e9ba964784ad354fd2d1e49ad2d1e95102afc95670f (by decide +kernel)) 
(chk 8 4 3 2 6 17 0x1291f49d3e450a264ea94c909da9a578aa952e90a3e8a0c3d2b4eac425c2ce1e851425ca3c4790fa495e8d9a9252844aa56b34540e66f4ae1e9fcc487cd445662af588accfc8f91f9acacbb948771fc9b0509d5174aa268f5287f089a351e42a8438a6d9222a952953e1139f90e94a62a126c44d42b313f9aa74a533bf44799257a564f93a08d21d4d50abca6ae294cb6724544a4a5506d72b4d452b244b5f217ca0ae4d15282962646cb66a2045495ea13f5922049d2826891aa54d48ab2653399f85c94a57cb48d1f29f94a43a6abb1357ecac14ab97ea4a9f3263e13f2d25aa13249594a4a592fd8ba8c24aa57ea5a4340ff431fa96a3c14d67378f29f25cea55cc1a3c8ca5b4b8b936a54a819e560f2b94f8eaa5325464e5374b62627e4b8de952143aa7423c3d62c1 (by decide +kernel)))) (br 124 
(chk 8 3 2 3 6 17 0x02721669c94f4727e369d25a89a42c109f2ae362c65211ec927d472ed421564fc6cff430a39d5291433927c874e92d52855a742ea72558e251cab868daa127ca51424e8fe4fa9d0a4f52d12d2054e9ca7443d3a8689d4c4718da5aa16a93d52c9fc4c4e51f210bb47ac64a277134dc9f13a4fa5b1f51cd4909214fa1a46c12e3694a147d20444d563e9b5421d52d06b6090e42c3ca34d446e1e1e54e43d1d3a13747e4a90a5a4fb04d524a3393a42a5a9ca5290c1c6a8fa3f9824287d4f9e4a352a6c4c51729cb18684e898c3d1753b348710e66a1a9b44c4b51346e1a21e6b1d441a1d3aa16a8a127c9b324a509e539363d8ea428de52c84556429da2ecd2c60e334a7284850ce7d27d46a9 (by decide +kernel)) (br 139 (br 100 
(chk 8 3 2 3 6 14 0x0454549298a88f2151352bf4225564f91e41b5411b297ea8c0868fa34892f89e9ad3e11afd5785325506106fd2551f070bb4193110c89439460cebb47c6c89946c11190ced587a2a29666a34a927c2528f46c54284d6588f2a57e8b12953127c0968f27cfe958d86b1e47322a8da7c0b194bf551b8a3c8906b46a560e0791b51e4f902fd227196088aa3c79094c6d0383a2a8d115468e68ca2546a724a9489e99e1e9f819d0e4195ea17e8fd608a8953250855494f3103f62a85a7ca5358da0e1fa9a902b1294852545292b1b4551eb3 (by decide +kernel)) (br 154 
(chk 8 3 2 2 5 16 0x04a95e66a049d21ea3976b121e9086d50a9453972578a754427a8f3d953479f88128411f7b52e8e9fa0ca6a7e13a8f53c3d2e08166d8d3d2af4b43d6643c4099c2146a9495ea152843294675d8972942854aa892f3d4fbf452d3f538b1acd3fa385399ab34c6562c4852249523ca12cb2152844a34b1295760a7a6a549fa62adcf444c844850a4792aa54fc6c143833aa3e295762428dae53ea308714a972248f152b313da0a62b0a9aa888fa5a36a78785453f879fa4ba3e47a84598fe47d2ca7418a92957646c226a29f9fa8d92ea14fa26d5 (by decide +kernel)) (br 82 
(chk 7 4 4 2 5 14 0x027d21242b91152153e5d83fa3c2c51e858d894d7daa4ad468d4b45392528d13408494b12552b879765653ea7a094b08f4aa04a32c652494928cf0f2ec46cac5d8cf292524aa7d42fd16240d2a345466aaa44c54787a26968ce909764953e27d4719 (by decide +kernel)) 
(chk 8 5 2 2 5 18 0x012db1d652b09d6894295bf47e91aa1a6e8d88f234a90a741a6254c6c46c5411f2d7e847a9e3660c3c0959cd1a8f21885234a14ba2abbac88c97698cb51504ae3f4d8ca822833f4564a12a5d14b2a5067b1d65afd12d8c8852554e3aa86c1286929529ea1a9fa5a4353fa8c6e8eb1042d8e0e9e813ebb11b4fd5150a9c972be0e3da35252a4fd1fa5190aa6a4a0fe42c6e5681ac812a815c875509154fd62fd29e5384ac553e479671ba3ca45590e4b91e2346d2a4891fc2a61e7b46c5da363f93e955394b465294c4a112a2590ea959a260fe96a32b329c4f65a8cc3d2b28c1cc6b53a7d02d5 (by decide +kernel))))) 
(chk 7 3 2 2 4 16 0x03f50d4b5524b93a710426623792e3d9c4691852a4c546a712a4c63613d98aa49d8facc30827f1b4a946fd42662a513d7e843c6c4ea6a1934f41c7d0d59a6e27d2e2328d9e54aa114a3c85393e6f08d9894296a9429ce250b252b0723f13 (by decide +kernel)))))) (br 133 (br 79 (br 81 
(chk 8 3 3 3 6 14 0x03041032d3891a23517455962344690a6f27335628af15e2fe6a4483eafd029bce53a1a2c522a8bb2c8f528458f63a90299a75822a4c1093ce53abf928cb4d5271bc1eed649d254de6a8a8de7124a47b055af905d4965a7e839cb4fd49c4d47810748ae4de3c903274e845d27464e28ab2d0a22a7e99358d33659bcfa25c851cd334543f707270f32521c99cd449cf237c1d5ab124e3c92707193a2b0747d172551a9288d7e89b8dd2707ecee3e83a2e8aa6e45e4e6922a8ba4e732bd5ac9 (by decide +kernel)) 
(chk 8 5 2 2 5 17 0x043c56a4af91499fac458993071073e9076494a9b21c9f81bc5092c9783956a3d8d3715660a8f275893749cab64ccc4cd5a65843c7d2ea2aad41cc149426d0a284ad49cfa1b45f46b257e4ecad8f64ee2b253f45250f9da6ec1020a930f3f51621375092a5a52c3d9660d26c643d0f431768ac1c928c19fa6e83ccc55c9d626314a60a7e9ca0e1f23d94c18e4e1564ec9e4a4ac938c7379cb045488f5d863cbe57a768b5886364c1c92b169b892aaca593b2e670508b5686d215172b48f21ac14a8a10f64294a22e2a4bbf40ab253f4a61053345ab4155423c899a84971bd170710a3593341c6f1e516c15887d4649511e4a94a2564a49c959cb049396264a8a495494e5412352d5fe66a9c1e0a73 (by decide +kernel))) (br 100 (br 85 
(chk 7 4 2 3 5 17 0x007198a7292b3513435aa9118285051c559a49c8ab3522408ea368fd42a84a511f43c7326636a15423d922b3089bf50d50a2493a667e9828691252a6c44ce61cc795191f43c73459121fd1f44d36ad05dcc48fa8d9a4e54386849e6638cc439ac55a95 (by decide +kernel)) (br 61 
(chk 8 4 4 4 6 15 0x020e66895869faa90711fd9a43d3f41d1f4aab4839fabf15a408da548f2294c10c260a3ead4d8609f4a53352233512415294e44669699cfc4ee730f10f4e6971f26620b2754d339fa72338f3074aacc294fd598715684e4b19da552587a3e8b19a6091624a7e95abf294cd598cd4a5272c4e626707304a582abc12b334557e958139d5055789ca87310ad31a73191fa3795a455393acad0520e9c8712c5fa26d5a86ca67e2c418aa489105599bc9892a415295250d8384acfe727ea4a496124ed82bf1074690282a4aaf9382fcaf56c9c44a4a9abf63ea3 (by decide +kernel)) (br 77 
(chk 7 3 3 4 6 15 0x0cd294388224852fcfd1f5193f47d7e56857c9d1f898712b52a929d422a8d1f4ad15a952167e4e64e17ea320440accad8389552ca4518a10816692aa35990a4ce0e6094b0505167ea3668fa21542226cd1fa7d215520912ba6692a0ecd11e489f4894090f1e428df28a9277e851dc60ebf4687d4648d528a344c8b1134666683a3d0f1e55a28d0f17c812fd054358263 (by decide +kernel)) (br 81 
(chk 8 3 3 2 6 16 0x01399f9bc8f11af90de478b14692a429fa5f02f9626f23d1a429334ac1c8908f22cfd37b0429485479023f4a92948c99a950f2850951d4a52167e8b37acc3a83a8a71341cd24291541ce64d48b23c8513f4666260a549da528bc4c4289a9351e469ccdead0a1c56621be6611a3797e5212b315243791a334910953791a439fce44291afd15dafa82a4c94244dec193848cec4550d4c491414df2711a4a92240ca4244de40c960e116634d48d2864c6771510d524914ecdf278bafc58ca52cebe45d3f83c7c4554222e7eafd1a5281d51738a2d5a59abc5696622e94ab4b309122cfd5094a4291a4497e7e244a1234ad2252745d5e25292a6afd49e3e3343a902951f28ba2a999314ce0e8fa342fa157e57 (by decide +kernel)) 
(chk 8 4 3 3 5 15 0x020ea123c3783ac4ca51e512488608de304e644a8430481938ce4242995a9c98242c9c7337a54913f8d5495130819fbf40c6b13989389a6f89ab44e4fd4167e41612a52123c8731f58215a2ec9d0743d092156240a551eb311e2843391ead898fd1334a5aa44e724adfb3f59899cdce61424a87356a3e1e1155f9824950f99a841bd4a3983689d450731f6261747ab4c6414bb07ec7e26b323ea1a4a3fa1e39ab4ae8b0ad30507448488fd434591eaf (by decide +kernel)))))) (br 85 (br 135 
(chk 7 3 2 3 5 14 0x0564bf50c205356694acb13ac114d668734cd3928553304b317f31a395117e4aa44536a28928418e66b319b319a832a554309525d434ad5a549c43e4f244a84c1ac843912509835952b549292a1669525f22a483f52a48acce625c7e95a73a18ad2046f16648a2a578ee950be40a741dd4d399338aa3596b1 (by decide +kernel)) 
(chk 8 4 2 4 6 17 0x01aa163274dd5a2b26c96a2a4a66e4d99c1ce522c6a4d1e4ecb28e4dd0c7e854e12609cc9b9b8589aab39394a454a32ae95aa64ae67372fa66ace18a429024adf4a54e5463984a94aad59c9cdf5f0d5304fdb186a997355547c8feb2a1a32cfd5346d44d25505339aab451aec96837a8df259ce4504aac166689d1e4ebf113334c10ce48912a314648a9a60c1672294b19583e4894e92a5299660a452b93817f2551c9c4954660cae2eaf013d824494a535bc3554a51cb1609f3571ec11335295aa569823367217d531276a9fb3512d42525305ab454e6af63398abb55093f47cce455ce69b1173b28ec18b1ab967244ad3dc9d660cf354e53b51d4128228327a38bb3e67357898c1225390f9b1862b552544ce625a9dbe6722e92e44cd47c92e609124aa0456a95471f (by decide +kernel))) (br 88 (br 135 
(chk 7 4 4 2 5 12 0x03e4e68f0a8a1ce7431255ec60a32929426399a86438a114a4b942fd26637ab499b54e68b06f4a89a92aad07343a9aaf93a505358ca3e4a12a4ee4c27f314ad254aa3d357e84ee44a9abe17eb20c349bda3d82b303dccc9d49c861eca5234f912a34a2b5939892a3c479ec2744f3d91e792542a495479bd6614a408de7b1cd5ecb (by decide +kernel)) (br 149 
(chk 7 3 2 2 5 16 0x04fd1f1fc4789e3f8951826a952929d4cab31a25ca6a17e7e56a8c518ca46abc5266e22c969fa83acc11d07434be399faa3b795745509af87e90722e41e82a34ecfdb7a3d5f2ed09b188ad7d4d0b5ace83074c54993860a3ca3a6b27129acc1e661d4472b4acc34ac959524ba82a1aa6acc86a53339f88ca8c953055e6f (by decide +kernel)) (br 93 
(chk 8 5 2 2 5 17 0x1290de7c949a5a8e52cb447917150b1d1ca528e5b311ab351478b90e4a897534851f459a548d2969211f4b131a38deb3af8afa6aa69bd47270869bd494790945527afcdc4891649c56354fd08273294a343a6b1f06555d275985f2b5464a88726a94acc2950f5311951d8d2765887232d50a5b09ab4989cfc122cb4dcbe398a54d50f43095478465965f44c14a4aacc8c866a36585fa1a1c639f87393ccc22ea53f92e0bb4345a6707 (by decide +kernel)) (br 86 
(chk 8 3 2 2 5 16 0x008f96acc479435f8a3cc52954c454b3a394b4120dd459a2a98d7ca09462087116651b2c959882ceeb3113b59aa77f58d4d94a8689cfc51837aaaa30de8b20cdc4fd3b57d662947b51c7ca8a627ca8224aa092a65acc494de47982a3afc9c0e6959293f286522b252cec9d91f32ec67350e5a22c50aaab38a83fa82256e2aaace4e25a94a2a92929504a5939bd1f1ed47070f60c637c9c7b45c735991f23c7b51cd446676948cb438d58989fa552544cbfcdc4ac9d0d24ea6d1c9fcd451a4e874792526e93a8c929668faf8871bcb332d1349cacc1d7f33 (by decide +kernel)) 
(chk 7 3 3 4 5 12 0x008d33596478fb4d0651f596d5214495464297e2669aa5a66a273f0f657c9d97631826a9227e915127a4cb43ac25330ba9d4644953a398f637b045253396a3e277494ce4a98b55662744b62e9392789a662147f8a845d13378f27318c89a75228f0866093a998874cd2210f3f23cf237acd9747 (by decide +kernel)))))) (br 106 (br 82 
(chk 7 3 2 2 5 13 0x13b032a32b343c3c2b69611aa32ed13252ad23c7fb0a4495252438b326c3091648a56964a448cfd2b0f6959231f13b272d6a6c5d473127e5fe1e9589b24a8713323ec31356a8445d2a4ac9523c915193989a1ec1 (by decide +kernel)) (br 64 
(chk 7 3 2 2 6 13 0x099c3c9b44c1f5424fd3b23e5a9992506f255433909b968c11848b9c994ea0f63ba74cb25c8f0733d90e958784153a953344aa8656b3066cfe5aafa669b90e1429714232accc121cea0de9291eb395a8c0f68bafd2a65a44518ca3da56284658d6519bc873a8878788999acb0ca9b23522a9 (by decide +kernel)) 
(chk 8 3 2 3 6 17 0x02fe663990f23c24666951bc2561e73458910c6bf0e69523d1a1fc8f4d84a8fe39a3e879ec6f4c44789994c7349d9643c7345a450e0f99f8fe8f91246a448f89ab41ccf647a0a8982455a87255761c48724536a90a92b41bd294a9ec9d98acc2b4872344390a3a865a3487309be6232c5f17e6295a6f18a32cd4398ad2e8ad314de7b0629525f25cde8fa1d22a301ccac9d8fa752723a8fb0f4a93a2444ad6427656489bd46c115a2fd164781bd5256be489255460ad7c92e4b1f24ba2c891cc56a3ea324e99a7e9891f44cc5abe674ce7205137a3f5756acc12b7f4956647c3d0ea1 (by decide +kernel)))) 
(chk 7 4 2 1 4 12 0x0438deb32849fa5a44d5b5791e87b2c2ba96ce55510abb82c1c4fd3b4de5a8fa6225ab32bc9d3a85d2bca91669d235224c48d5da8c52cf232d275186f1e53928ca1a2f1348896a66579372512d52d332be4a47a1c22f254a5393f91e57c4d42ad13744d1e4891f4951725a7927292c15160de8f81bcfacb3a89d48ce437ab546276ad4da1ec1 (by decide +kernel))))))) (br 130 (br 85 
(chk 8 4 3 3 6 16 0x012258c7d4f090974a9a9a4e49d4f4aca78bacc8b93e93be419cbaa7936a516226d224698a2749395241936912343791a8f992a17c91947c2a52a3fc9ca8a3295842b345d26e3e10a5393a72a1598a726cb34bb54629a22832747d37234c54edf24b94a9ca8c495214b95e27c832cc13a4aacd4d1ee9e29d3e5fd1e4e25b4d46d5314d81a5a4184e97d668dd1e2e102752bd4acb0e689a424288be4e369c864cf5215052b041a04a14f8aaccd6b1fd7e29c7f215920bb6b3263f3b0bf44ca71fd2219650d3ca747c3fafc20d4e5fa7d3a5050b472964e4ac4f53946d212e84f974da8308327cba20d392768bde50224e20a3e9f3493995a741fe569ca958a21a36a8449e1a850c9204da86a448f8aaa053e95a72a08a3ac541205229d09da8f4d2763e8ba72a58c851d22d528e51cf91a48136a1a8523e9d29536c1 (by decide +kernel)) (br 79 
(chk 8 3 2 3 6 15 0x07d2748c936a51b499a06f912199a323f8c62549d315062143ca942952a42b2536c12a640d3b4b44db04978f953136306a66314e839f89b085539533f3d87b083629532d8b8a904be0e8e3e51ebb93b5460ca7418b92c4a693a469525d89b20cbb9bccc136a914246aecb17c94a29cb927a9b60c0e8e214c545c5499223e4daa4af0d541ce4f73f2944da328194f9c95e96b06a71b2a62c6839da3625c20506305412968eb1939252a72d1f32114a41c9d3b107358bb2c15954a8246992832eec60e69c8509825ca0d4132ca593d8c648ac94b418fa7292881295392a2c993cce761634109da8c9529036cf49d235531b09ea6e3739486a70708b8c95249d497ca4a20437902f9bea562428db16b22947125e6a106c126a8ba3e90a4aa90689ec97306fa4966a40d192a54ab110262952d59d92712a35ced92a3 (by decide +kernel)) 
(chk 8 3 3 2 5 18 0x0232b12324a95247d46c908141a4e10655ea2a92c43dace8e2842c52759a8c4aa6ca964b5435421a9151cfc59cb64f3904eac68e52a72cb1495188154a8229c494a146d493f9068c98ab304792f2d4fd1b4184190e8159aa68e0a948a828d255764b5195065618ca88815491b6b04ea0c599f2739387b1523fa7e832448b6a81eca6a447559c9c2ce4f2d60896881a3e4e836589bc94536a254553b4a932d4f637470e64888f12532c9d664ba6e2a437acc97a3a0ebb0a6a82b393a362bf1bb5cac4a8bb6693a2cc2448759d457b8d893a5a8d837a3d76b365cd56218292d0462952f9166469272a5f29103e9be4a83a363f907236969bc7f285f2bb08cc9e4a60a372b5289293d4954554a571b058a4a8f5987d3e5064f6360816ac644f525af906f95195e3e51b528952944f545af94a4aa8d83270a558cd59317 (by decide +kernel)))) (br 139 (br 100 (br 85 
(chk 8 4 2 2 5 16 0x01cec731294a72cc89066a85665291294c0c29866cc4b30aea1226a253c9c5fa7a8b10653844cce3fa856644889a854afd0cea194a448a527dfa27ca5254890ae8b29e1e6451329c83939290571fc8345d0d278aab414c7f49d5a539034547f4951f49d7e14332c9c5f942851b4fd9e94a10727116bf2bd1f89b0493a2a215127c8756095e3048b3f4855f88947c6094afd4552756a8c988da1946dba9122a67a10e4fa06bf28c832240ff279ea6a7eacd0a2fc892cd2a0ff3d28c955289128c48a2c81214a112a48916b36692b13153e87154d44a916a7b35275684b20c41c9d4e2855f1b (by decide +kernel)) (br 79 
(chk 7 4 2 2 6 14 0x0b11034886d3eafca722483a541fa63a1a368723c7ea2a939cc47a362bc588a51f50e5fd4cbb0da454c15f9155698e8623c3594e5fbf45ec8da194f1539a2c2068da4ead182939cc8d9167d2bc5f5891a1748a9523c8e658ab46d4392a831f21acbe4a982939414a53524aa50d70346c8692a7c9531549d5aa3 (by decide +kernel)) (br 67 
(chk 8 3 3 3 5 14 0x001d46aa4368e63cab411ef923446a255aaf0f94d5424a952244a947d1e4952949c8f4fca3c3daa0a65794154cce4190aa123dfa127a391254c949eca50d24e21aa63fcc5358dacc4951b5487ca1e92a3ed50fe42a549124a8f3f566bb1425795318c712546d0a5234d62b9cd1356850bf50f1fa9ac6d668b22a2bdf24485288f58a7efd176a913f2f91e634ec47a142c5fa429529dc7d661fa9d95238c7d5aa3 (by decide +kernel)) (br 81 
(chk 8 3 2 3 6 17 0x00091cd4eb1c9c93d3d354dd1b29f2b08f254852348393a0611b93c35252b5377c89512a5690aa95989ec9c39c962a52441acdfa234b35283891e4192b2760dac8d90a8188f2548522d6624f1b8a8a78ac1e69e1b8388cb54ad608ad22c8d52883a34a52b47157e0c3f64a86a62a896f53d034c53f8c8fd9a84191aa793cec538be38826ada5497ca11cd1a5290a5696614e9144ca52cc0e2458d28d538f2429665f9f91219a4491a56a9c5091a6b08d1a52753c4c339cd1e0f293a7e7ea2a8d23c8b3057e2769ba6a52d8c8b44e3e63 (by decide +kernel)) 
(chk 8 4 4 3 5 16 0x019e4a38a8431a063f626a71f28aa268da3c950e60e68d98c811e44951f31ab4204851f4de10d621625f8daa4588ce8da951e1e453902a1262a5060a3d1f31c4d12182a703ea1ab147aa45524e354adb6aa68d9fd2a01990d62838698da3c7930447c4d22b3042ac47d4786f167130b33e8e6b13054210331942c13f4898a931a3c589428db54890fd899628d538a723cc110a5091a39ac4795681dc6c6728e359828f4aa0c2b4c141abc568951154a9fd6614215d5a5797efd398a12be26182a10b147a9c5391e98ab4205425391a49562494a129c23d4e9bc4d4afd149a98a10bfabcee8653c5417d626094e56c6cc68b (by decide +kernel)))))) (br 106 (br 137 
(chk 6 3 2 3 5 11 0x00c1a3d247ca8251ca3d249ea8e55d04c193c94282ad3064f1928aa58ad93a7f3526aa08b14d54156935282a55d92760cb42ce962cca32949aa86a0d8e4e24eb59525da965b29 (by decide +kernel)) (br 82 
(chk 8 3 2 2 5 14 0x00bba0bf487cc52915f94a631b2921fcbb22d672d10f4b5498c9194a49f2edfa4b5537509f3990f46d25a1a4e43c2c53e87b2e0626b4110ea6cc52546d660c6871cd274b4c5046c6e652147943916b32a6a75d8a1162a0a529895650acd4395cf44587922d1b2832d4d4458f2a094319569354dd3d0da8c953258787b1674795845acd3729c3f92e5994e6326ea7a3e875dd2c48a5249c576592a598c51f5250deb3255763e4914948b2548da4e9f23c7ca7692c7d5aa3 (by decide +kernel)) (br 64 
(chk 7 2 4 2 6 14 0x00a718c7f59c9c20d6343256a319aa919629cb158d060bf33495ad94f7d0fe8790654487548bf62d1c53549b5cad665248327d2b51cb41ed6225d3f5494e27c894ad4627a41cad0f59cd447c54a3e96538a6acd430c69f4872a747a5953254d45fcb61e4f94628f4b28e5719 (by decide +kernel)) (br 154 
(chk 8 4 2 2 6 14 0x014e3f91a2acb15dcc41258cacd31b1a074713753ebe95d449891258967490db1f065afca4858d26b6a350c8b4b829d5bafa920f6569bc9f2ec878da8e621ed4346c9721d06152872244a87f588952248b43ab4a125a8305390eb1b0c3d67832ae256fda885da56a3274b3938b3276a7d45438789d0b3b0a870f9894d2cd3150d578d97143c87a8f73263439fcf4a39665d859a86e221b0f173b1973a39772527f3724e30b63afcad4f05fdc6ee3dac6a7d6ea225a872525da7e5365ab18c85dd6d2b176b3a48106ad254a192aae4eacc2b6075b2b6912af2d093acca392cfe834b (by decide +kernel)) (br 163 
(chk 8 3 2 2 6 17 0x07ca62ad2fca727ca12c48cb04fd43c5ac8f2a6624656b1192bb3ea4b34a95d65a253757e82548d3daad4923e4e22e976310e53cf99e9622849f2c67e988479eca70fd478713da3654ac6c68325a5088f224872864e08fb1a9e43a76a5d4412a4ecec85224f64395650c9c93a7b1b3f825a92a1ecd989ec17c8f12eae3da1cb488546c9d37ac552282874a58ab326e94ac627a66cc49ec961eaba4e4dd294953d8dd0c29acd3064e67c7ca4e59cf459ac65303 (by decide +kernel)) 
(chk 8 4 2 3 6 17 0x04f53758ca9847d4541584a8dc52756893dbca8d6ca8d8537b189ed4c832ccc18795158cc58e6a7ac68928c972cd772d0bb669823065b192a29f85199abb5c4a8d8e36232b34f61e23cbb15a5da8c4e94d66d8e4f312969e976a493154a332504695f9597727a889ec9c4af0633676177712d32b9e8b0d8d7147e97519694b4f40db5d2549f4f64e5153d4ad6554d464a0e61744f946558ba91304b131cb454c945be5b2ba489109d1bce21e48d274c548851a465abf16113f96a8b7156896a4ea1ab4955d87b2555254491539674b027f2746d2d4fa46e33d0a7b192e5d95a4893d93ac458a7a438ad5193d2155659a842c6a25ce372b948bf2b52d43c3365a9ea7e21ebe87aa415a959761cd4e29ca1255835f518954aca759c9e636b (by decide +kernel))))))) (br 82 
(chk 7 4 2 2 5 15 0x05d95639a26ad3447d2248f04fec2a0ab64a578a36082b5465dd2e37272361595052750cf250ab4b58fa4fcf49d908ad26ea194b145850f112bb2164250e620a1dd6529ba436d4c63629c8f4f4858385894248db53156a3449566235472d18ab49462151a28e4852759c965aa9 (by decide +kernel)) (br 85 
(chk 6 5 2 2 5 15 0x08147c1bd5b2d2b32121e568a92452d37902cb1512a4335452849d5495a6f989022eca996945524819388513e56c0ca39bc6c9e93a274bb24289ab53d93c940cb90d6e1f43 (by decide +kernel)) 
(chk 8 5 3 2 5 13 0x060a9cb317e47831a0d4e49ccb0f6834688fa1ab4544a98da8650d970f12e49c54a4e9124e7337aec4b51b21d13568b7cc53d243370975d87f20d131755b514681fc9756977214968646cbb495535922a9394314f2eca422e2b37159b1aa654cb63646c2b48f50c569ecff272a64a292a7cb44b53a4ec6f0e27b41c9c56d0d8223446898a5296a34dea921d974716653a9a4291a116419e40b34eb064e54cb4a12344b55243b2e8e50c96b2d1b87a0423446aa60e8d8a3a43272a5622c49d3142faa09be42ad24ec11314f69ea396243b2c4492243a4e92aee0649c20f6341aa481a34e62ba58a0c22aad908ad92d648aa6260a4a24a3dac4bf8d93d93d1c2a506608a965a0418cba938e692aee8612d9d8a1a5ed78325a6896212db8c9c56a34c5b59ac46c7cbb12724e46a3763314d65d9bc5f90646a05469f (by decide +kernel)))))) (br 85 (br 124 (br 147 
(chk 8 5 3 2 4 15 0x1214249d086afea290ce44f66a09ed8d399ad461a4e89e9227b87839a448d274cd2261252b54b69573567a2b49d5f88535440afc9ba7ab1a6b0413856c264a9ca1a0714e57e9295a9122a56a148337844ab4a92fc83648689c48340884b5549455254e54aa324aa2952a48a9588c93049cab43786b1c51a6489d40a8cb35f9311655355a68977354e59b1b0bf8687f535412fd2d2964a4f4bf0da4ea5a811625fb243ca958227a71524868a187a73610454cca7489525090a44b24a56a86b1fc20cfec927aa5a18314d54b4d19a90264a7c356131f1399a9024563e64afd473b (by decide +kernel)) (br 143 
(chk 8 4 3 2 4 15 0x0bfa1f512ff634a448a53094b531242354472145693a54a5aa6a24af9aa521915350a53c0e631b0e618fb193b034ce6a54c944dd3d6293692b042c51a294a74e93543ca766915136a784eb1892a7244c854f81cd44394233536448f2c9242a556887cc5254f4489429e84dea2712849181cd49ea128da95aa06d429ab3d0a688b5925ab49d0794da9582234a532494d8d3551d7c33a2a19e264eac627a5f99a4e5519ac3c6494b096a826d5b15485516088accd6d58d352a64a152a5324a8cd5473b (by decide +kernel)) 
(chk 8 4 2 2 4 16 0x04dab46d4f412ead27ca540d960a5afab49a90a99a7e8616354e06ad92a73214344f4d6588cd4b55a4ed96033d7cdec52a54624ac929687151532a721a7a6657c4c1bd9aac87f81946a18b1434c1ab224266e0ec6519a3512ab5b29e6b1b0afa4248a63753393a9aaa2137bfd4e5a04d5fc7b26e4298a5a48a96865044852d4ce6a103434cd13468206869c90b21629214cd392732d5483155a46c85152a52d52ced962b29a8b32fca7a9cb5aa14b3d2c457e722949ba1c852d6084d949a1cc456667391622aaa1ac4b09a248b366735484596aa14ebc936ad227519a856cd6662ed3953c9b2a4a796d4e370f (by decide +kernel)))) 
(chk 7 4 3 2 4 14 0x02762c66250c34a5169a7c4c2c60651a669e8c917f2c547834f66229abf1315fd0d9140d3d2868e2129f9d8a78feb3a36b10fd4a8fe4dafc538fea14f56646d3b4f54a29627271424e5134e9397e95953e36464fd5155110a4a9fa4b54b53ad8a3ac22b49748a8249d625094a07b2953dafc9ed703151324a3296c6a3a9f2b032537033d93d52d4e9a42452a9eacc6d3d49e631f (by decide +kernel))) (br 79 (br 124 
(chk 8 4 3 3 6 15 0x0c141cb119215a6b9ba0e3fa4b4308ae4e3e9b894b160e4789b9ac5741d4fa19cc5bd6349cd627a83b05359988d1e43e91abf1832114aad3981f57f254550f484c12b6069b1aa11e34ccd5a18c4b4816aa4a42aa67a10392881a1e5d23c7b45686ad2864eb06420e3072a43c9524ec0c3260e7f30562832ee11aa54d61e267211fc388feb10634853f454d658aa506cb22a50ca4a7a92c250d0a556c54c99382361286a9a96a2a929926b9b815aa5326132715a1ad5299c960e49cc529a5fa4a64a7a5058a46c244e58a5491b154d63ea324a41896c3d1f05dc367299a5b1b49465c0c1ccbb6a9973d4392722a2157620e4e54843a0e071b15a49e2b2503f9cd06c1054cb53587a4a20e2a81b2d621376b1525d9163d99692d0d7f47 (by decide +kernel)) 
(chk 7 4 2 3 5 14 0x04dd5341c8c90d46d191ee8e93cccac94a9a95999a3e4650905f9b5371f4dc46cb15497f07a998ca9a32277334b60e0a5a3a6e4e7309b2a4738394a508a52868e29495245479dc0c25ce230942071ac8c287548428f6fd4644297c870be971fc83a66732a5620f6b11b54e830589225d4b81f562ad2a4c52554a4ce62a3 (by decide +kernel))) 
(chk 7 3 2 3 5 14 0x00c9424a159a7251c9d31086aa6673f084b25fa4264e9cc7c89a0623c44c4e81a6c898e699a2d5a4351310f96a269290f8fa0d52262ad204a90cea15984d8fe45ab456942b31426aa869893f92aa592043cf284c7d274b5aab321e8f844cd4c559a064782ca8536ad52820e4e47a86ad5889cd7c44cbe24ac9556673f4dc22a3d52962425931f51858ab5251633315a51cdd96f9 (by decide +kernel))))))))) (br 97 (br 135 (br 133 (br 67 
(chk 6 2 3 2 4 12 0x0af27c4a8b92a49d0da9895e4e9428d9a85590a9745442acd62fd096cd4d14fe6e525374953a59a64f910218a5c93d524b5390da9512a754d4674c52520d6610aa127496a7298972929957ed5 (by decide +kernel)) (br 95 
(chk 7 3 2 2 6 14 0x098a2a673e4b305991e7ecd4b15bcf94e9355c9fe9712d12ecb0994e91ea5cbec2103354bc4b962fd5cc5c25d3e12fa5d862e1329d14bb0c5ca399d6725098a5c675082052ea12ae2e2844ba542650250c9566d5 (by decide +kernel)) (br 79 
(chk 6 3 2 2 5 11 0x0a1a4b4702db2c8fc195da1cdc9ac5c0eb4345c9d608ff11d3257427a5c9d214ab65d9c4dc5b659fa4c9472baa89329ccd4a0a6a4cc5d2ba68a3decd14ad17608b92f7471731723e7f2f (by decide +kernel)) 
(chk 8 3 2 2 5 17 0x04a95c6704c9825f528b93049d2d432cbea54fe5e3f49d30562668b7bf40c6a550956d50631d54a58b04284816aa8246941284c1528831fab930563174a82ec715096a4e956953345594acb13ab17c86720ca0b2c95a3c45d3f12a4bea32b408107593aa54814958220d4220d1722f834ae62d512a50823f2d6aa558265be417cab99c6a91e8124ca0931b09765e9925a45d3a2b240a546f1e441a15fa25a419f29d2558227532b1598b091598b2cfd083658fa99494a111a7ea54b154a5c978ff4b8d112ecb9b89f97625d4fc1cde561facd19698a9a96a4b6128737016cbe971cca9346c29bcbc2664a60d2e2e29639a9b2f33566af (by decide +kernel))))) (br 127 (br 96 
(chk 7 2 2 2 5 11 0x04ad93314840ea971bd2a89a5f2d2c452d2f98a2a968af58d0c25e98d1c9e958c629af9095a436d4ca554e14d50d32954f890be4b14ba6ca692d5362e1764b98c7551c58926578fe53c5d2a4bd174853f19 (by decide +kernel)) (br 106 
(chk 7 3 2 2 4 14 0x012ba6a2e9aae40ff414c87f25d024f89f9789f8c896d055125d2aa704ccd5f28ba744a91226aa77c93e17253c5cf925a869729f0711d4ae954ba849584fa869ad0431a865a5348bd1e32a512d46c1fd9a4aaa33f538954baa442895a36266b2950c64ccbd4b5388509d2152a4fa9d4229d434dd4b09d2652d4fc8545d4e9554849dfc5568ea5a9d7f31 (by decide +kernel)) 
(chk 8 4 2 3 5 16 0x0162932642acc69f89d08d4d4934b5622354a8c9ce2e8f0a1c5d3f358feaf05566b217c89fa8e64a655250454be4a51564ccd672a68a95c48d4652d52c8ca6e98d362ea71415344acd65a29b3f53c14a5f92a5b2be63438b9158c9352a3174e6429f1626681368fb29333f4e422f3f2654eabcd6425a427e6b3f8c83471729e7e55cd67a28eaaa924da6a16347a1be65a54429d2b194f45bee2b0aa32da6849844a357650d3e579523f97f1727ea5a9e631b0ce29d5150d3751e6219c4d54e26b2d50531a3a667e232852bc4ccad0da6cbc534b196a72a09a298a4297 (by decide +kernel)))) (br 124 (br 96 
(chk 6 4 2 2 6 10 0x1394ac4293b4b9772134aa6847a56725dcb4558bb4f91726e65a7cff4306b1e4ce38976242a89f43d9023ca548510a4aa754e14aa1cf426502954f8a51bc5b53a9ea5a86cec8fa5b4d1623caad2e9b (by decide +kernel)) (br 131 
(chk 7 4 2 1 6 14 0x04eaa73d1474e91f31149588254b5a6c34436769d54d362a2a0cf58a5789dc35532b04aaa2578cd254bf2a68ea6ce61a2869b98c6c47c6f2c55216a4a99a52963714d84a96a58d44d526e529ab439d8a4a6f43a6a832d26e1394aafca913a428694d92a19c9d54a9c549324aabea721 (by decide +kernel)) (br 106 
(chk 7 4 2 3 5 16 0x018a4aa5709062a66561324ec7d1b01b69a7f9fa568d93aa712e4aa95033504a97e1e53b519a9c42f255cd6820e2bfa8cb43f84259b35539560e3355d92e9689ea973524cb34c9434d53a12b3552cc44b57e1c44bc34551a114e8357cc62aa752d9a88dcd58aa125a8b8da32d9a4a91f0cd256bf2b45c5093a9899b1b10e4ca2e9aa772d539432da53a1d3ea9 (by decide +kernel)) 
(chk 8 3 3 2 6 15 0x013f5495f3116a282994ee6e4dc9da5c9da9d5615e53cdc8f8bc844dd395494d9a8b1a1cb4544a89832542a58532ceabf0c52ea9e8e28551a6ce61a5455553c4ece54326ea1c5e4202d6b3513fc34cd10aa909ba8942a1d36622724ca541535153a145a552256969c854a14ab50a7414eabaa895649534fcaace63ea3b3498aa2254bb21562564bf14bc0d1d434d9a829533471214c4a54caa42ed394793654d44659374d2a64fa722eccba89395468ea6cd426d355fd0e5b1b (by decide +kernel))))) (br 139 (br 96 
(chk 6 4 3 2 4 10 0x09512e81166b126259b2427d929088aae5214f4fe58d0c1024f8aba0a94d53c8a0a9497282d54a89525c9d12a4ed0562fd040d2c8f4aa5e255652752d5289564a425352d12e5da9b0d2756319 (by decide +kernel)) (br 106 
(chk 8 4 3 3 5 14 0x02756735534b0a8653569303619a89adc65b4701ccd53e25d2a2259227f350975c92ab31122fd2e4292aa7095a4b194d56696a750209559912a708346463599128518a4192da3847a049f14e634be6a975080b63da1d4f3f27e9754d4412e2aa86d29f85365e8151d3f4d63219a810cd31a849ead29d9289aa054796d041033d25535969359292f255474b632a50ae5087f0692193a5da37355389d25cbb1fc9aa7ea892f2f4f84f897a94cd274ff352a25359b195989ad446588d285473254e5292f3d26a53b355227cb329c5d68f8506d9a87f234a764d457f31 (by decide +kernel)) (br 141 
(chk 8 3 2 2 6 14 0x12f0b1d35026896335052ca77ed8c52ec74d2eca5cfe6b5113f40a9a26ab3588a1095a687f3f4a159952c91632fc9d59ac6a32526a4c8b15469b2d25a4a9a24b562a50b39f817e4f9fd1a5094e66853a25773f9a83f98b652ec596b29f0859fa9d4b212ca32d4d0bb5097e66d96861276f2ec2344f9eb26a218d1b4c9264fe21b832c33d42e04284da52aec9d12a59b366a1594c90a14e8d4f9433513d9fa4ac92955331 (by decide +kernel)) (br 101 
(chk 8 3 2 2 5 15 0x02749904ad1ce6ab09d86902931314dc8d3144b19c994283691246cdd525293f224205312a4ce8d2649a90a40a96a54ea9c5c9026892a18a49accab13aa727ea914e0f2a7275024a95268a366a23448502c525aa94c93725ab7a42810ae10d1e95344a952a5c4c91a5394a2865b14e5c853a8331bdc0c4c93d3a11b354c489454a524d521195295c5ca4c994ba7c225419f921528f68a847a94c904b9125ba1a964095f065b49fa74a088d64d2d4eaf (by decide +kernel)) 
(chk 8 4 2 3 5 15 0x1612c42754e29e1a1533d5beaf310a54fd3526b31b2c84a6cb43da9a5a90620c5924d664085796ab3225921635313758992a12e4a5a189d29aa5a8e276a2545632bc993349d50cdc64932264a14e88f58d4b612e66a135316b35368e49ac410c672bd66c91664a9024b942a3a5aa58c8ab485311632d275532525a2853f4541d64a5be5a99a082b1ec8310697a9c41abc4bea2a09515052d277429316f96a1a11b2d2c2409d683591524fe5aa6d1d625445ce065f696a0cfc435624ad72206934d12a669521e4955454b4e9415890d4cace6a15e4f89953acca4c559213eb329c2ad2f2754e5c8a727cb93ca040f33d4be829aa8429d0250542951614793a5cac54afd (by decide +kernel)))))) 
(chk 8 5 3 3 5 20 0x028e96d04434c5a3c649ad44b685c8c662932b0a3281285664e5195861a81a82044d45412050aa725e574d04e9424cd1c9359859a8281d1d3e4349309d2253b3facc206874368eb94b8a116ca08872668e9e9fc4ca368c8a19ea1410f1b59a5614242acd3da9d449daa2346634aa5d4f3f1414e66e10250cfd4e4949f07f9fa5a84902954ba9428673a09615055196a4b0724a96a1a9c853a552b435478cb043f9fa3f67a17f1b52d5128446ea29f9a8a6a96a74dd1986aba2748557535109465512754e1194d4c655a9d2e95053cf5fa8c94bc1ace57311512952e28e49a1c950634ee72a890e4ca9c5392e509129f9f94b125a8cd421d3b264852364999d4e4fcfc2157b5393f2b988aca4b314b60ea9 (by decide +kernel)))))) (br 127 (br 141 (br 79 
(chk 8 6 2 3 6 17 0x04ad824fe430729c83a2a7c94a6727e3a9a2908a3cb5f27f0838da85538e632d5e2e4539b5762bc3ca0a4aaed122567ca7ea714e5c9ab1704e94d1cfe21429e7ea9a8ebb10a7f0bb96b0537510d14a60a4fc42a753d2964225690c14bf96a2ac505f295310ff234b44b68e9b4a907345178288523d2d4c50707cca52da399d7f43075389324690a8b847e0e3f9c4d51a2909424493a8513699142a893aa7828949928509d2154e4699d1f5faa415f4d18150a953114ec195854976a74e4c190c64254fe57885264bf548ad967a8a7a4da14a909921495b39ccbb089294f911a4ca5479b39fc4e6aab89525dcfd4e4ac548ff434fe2e0bba69fc96be465a953f272969524ccbc529533d2fe8f350896058a5289322552608855bd152a48d0e25c9fcbb8b84695282a4cbb47e0ea3 (by decide +kernel)) (br 83 
(chk 7 3 2 3 5 12 0x027496b34a120a2be775f87d14244a3546414d53e49966aa409db1a8c85335f227b3f20f633350554cac27242c842766acd2c5f2264f94ac3491a6aa6a4cb34b154a0c28d3d948b113246cf41851746932cd549f2c91151cd19a683fcc67a2859a9525a1219aa659a15652c646325631a422b8fa9b132259fc262613f94247a352a1a4a325498a42991321bd4642a3552bb (by decide +kernel)) 
(chk 8 4 2 4 6 14 0x0bb20c66a5a5491a33a56ab9dc0b33947cbb548d1a18a9498733252b62c1cb6a0e1fd76468714199620c7f648c51fcef17054da2bb33894b442c49d294fe176b19a8790eeb14dbe68e2e41dd422eda251a34519769b839512849e9cc5794a509465cd2c49b342c54b94a5a9ea6b470fec91625ca5a4a4b1047545212647136a551a2266abb8ba3c559522a49b3382a5437ca9aa32148d0d14687628d530726d4703dd6c9b838d13e68e679c8399471726d92bf (by decide +kernel)))) (br 93 
(chk 8 4 2 2 6 21 0x02354e1c47526c7f2947d2352e9511aa90ba9f095859a23e58a10a38a54b14d854c8426e9ea8242c84ce252714dd4196b149b8e23ca8422546b907985a5409494a8d1f6c242b14a92e49590894adac542e5a25505095b5973934dcfd3e3152d13642a54314ce10ac55467e9f17d349214c8998283592b294151aa9538b11292358a4a96254c84995789f09bc5ec613e855567e95c844fd2b5f0142959fca61a0c2952865b0b090e3d7b4faae9b47c1c2562c52e9512d83a9af943482aa2b7a7d364c49589b0c64d8fe957c9632d85890a5a958cb0426c7f3184ba8c46a6aa726c34932714a84d91b5108bd060a51b15354653e12a82a2622f3151a9d52d5 (by decide +kernel)) (br 144 
(chk 7 3 3 2 5 15 0x026e83abc1a25ee0f3f1679495f52e0a50abc1055254f3f33a8d5227e264a51d56d2748d55ccea34d8ada7f058c8b3b2ca325d571471f9ace4234c12660e5182666e9abe5960f94366e8bb2c9c93307304305263fa5c9b87797a2e838b94d5199ca8e7e9f1522a4a2a6ec529c99838a7a0aa3464214b5a658a52496adb5954aa24e6bf072b2b390d334a7aaaa32f9f851cdd67262bbaa25966f2f29e972b (by decide +kernel)) (br 150 
(chk 8 4 2 3 6 17 0x038952d53043160e6a9833f0f9ab8304ee83be51e22a85a6ea1be43889954a2652a929a9834b04ac1d521466aa0aa94dcfd2e4dc9709d94c1c2ae771315099b3f858fef9040aa2989dc91a5f0765942a9578286a394a0a9acfc354978a11eca751ca5059f90b51e6aa88d598aa42aca75197e25266cfd2354cde9a898a8d36f933ce43150b2660e60838a84c13aa86295521847325ca94a885905bba5ca713148d474cc35199f9371825cd3543a5cac7c8958ca1a2970b435059f93f8b8b12549b8388593f9bce4285052574db18a6c2e7ea1a530745d5e830e2216a1c1d174d54222b3748d962ce85b2c979270712f4de163fa32c10d5828a12a5354665e4a92f46582970a537a86468814c5524a51512985c1c9750572628978c8b1d862e585419aa8e7e9f (by decide +kernel)) 
(chk 6 3 3 2 4 11 0x0549a23452b230eb3126f291531727a9f098ac49faca7a6689f93f2918b1f57c1c46a9a4a846cc51f8388d3348f95ef9050cfcaf94a630d9c8153316597240cfd3ea30d145e9a22e57b261a5653ec1 (by decide +kernel)))))) (br 95 (br 79 
(chk 8 3 2 2 5 14 0x01f3472427c902a71312054f2f45447e5e5381e48757df297cfe0e0ae4994e852a49f9269d8b87c8fd57d3b91c1c5aa36499923cc5c9e3543f54ea0c8c41d3a4154f2f33c0c978549ac42a4c6290246c7e0e3f54e45cf909e4160e3f4a94b48d4d62e97db498a3e214d551e0e0a9839c5f21c4858ba9c14794a624994e858b9f3158d9cc2832347d2f25249a0a15996ce4a98586315d3b8f82f85e2b3f20a1ca2a24e471b8385f0f2c90c92b8c52a5f224c7d234d52fcfc2068a97cf9204c949c6e2ea309d8b83c93a39d6d258f8468c7419788bd1c3bc7c42a4c90a4a1aa92a04638f907234fd1f4933562e41c5ce0e5ba3a464f10a518c518c91a4aa1464956a858cc67918a7d1a4754e850cb5024683c8da4aa3573412c650ab62350d8b9f25cc567e97 (by decide +kernel)) (br 163 
(chk 7 3 2 3 5 15 0x12d3e5291aa94cbc8b82c4a11c6166287154cb60e15291c5dfa45d965065e504c518a8ba32a13f5aa1a28f1aa3f5614951347c5c8690d6acbccba59d4869194e65e04ccbd024bc97a6d42b36a89522a64ac4b52a4a71cc439264e94e478b50a74d93a4caa4cf077c866a542392a8d10a9aaa44c88d2662a265527f0955491a9a93d0b18a85153967291524ac953524b513fb262f1b (by decide +kernel)) (br 100 
(chk 8 3 2 2 6 14 0x0156538ff570fd498fd35531ab9971714e5087f598e613550612a49fd399191798cbc504a1918205332353a626712a246854d94e24729435524e5270714e4fe0a7ca6a2b6b31513daa41667f33d5c95091a04fe0e64aadf23818659fa39c8d52a797898a7a49c8d434fc2855239c142548f66be60e10a3889e915429fd2ab126423cfeab0e6a1099144fea707d2048d39898a64fea98bc6c45491c6d310f6819f84692ab7c8c54c1c8181850a9c81082ca67e8dc1e1a1290e68d24cbf030931fd292f8989fd5247c6c21b29508a92351b1e66315252818b82e8f63353d8b89b838814d53986a5441d2a40aa5f2a30813e48f1b54249840c3485acd32102988fa99549070ef0d1530b21a8da0e46d0239c5d1aaf (by decide +kernel)) 
(chk 7 4 3 2 5 12 0x094a5aa32748742c3e67e4a5232e606d516b94a331b094c2eda3d877132972b64ca82670ad99e37231664fd2e1673f40d413390391b56ce23f034d44fd2d5493f60e0705ab8819333f0a89ee7e4b9333509954c8c4c67ed553cbc28d439095ea883acfd3b09d46eaa94c8d522367559891a8c48d4648d2e9b146c50a34092e91aa4af0a1a9a7608653aa49b9199df2172254a92ccd194850ca48f33cfe1707 (by decide +kernel))))) (br 87 (br 139 (br 100 
(chk 7 3 2 2 4 14 0x03053f0735091e4c91a6698a812c69fa7ca504ca6b5739acc0a72cccb9fca51910e3e91b61409294d54258aa42528d49497bf5351fcc5335020c36f2ed3e314fd3356628493162fd16698a64cb54c6c334a3a4851a4b294f5425dd4b47d25a087ec3450a04a9588b3284891d4816084fa347f2cca94966315 (by decide +kernel)) 
(chk 8 5 4 3 5 17 0x014b6d7ea820b0d6e5b6d50521658b52853260856d732dc1e2a51a041ad9625f6d505fa51a74548874d45724c9e2a62b1b047e1646953074d4c19668ac6d3223e9529582455fa4d4a53154763151a58b7d450bab8a9294a2d054d4de0e0b150c2d192a64a9a84cac54d4a42a5432552c85b062a5343368b23292a519aae9533526b577ea5e25b514c45dd47291526291aa8a535929651a867e94a3f54254ac41527eac506a72a2948a9528a759a63358dcac284a748c93468a9285f225ca1588a942c158ff1b071296863592ea111a83a9d320898e32350a349a94e50a3e991429aac450962a57e890a3642df24ca54b114e8ca94936089523458825683cb542958591b3f895469fa5d0a1224d12c6364b945345fb350fe4b52138a6a7ea4d1ebb (by decide +kernel))) (br 131 
(chk 8 4 2 3 6 17 0x10d4e449acc86aa69c8a5514952344f6465bd4f54d3f90a36a2dec64921baa4b512a739548a90754c89338b46864a5434fc86a7e4ec853746d8b0512e2469727cfa2cd4a29c9f1d4874e840ca49d21d424a9324349d1764f92627d451d50228a9fca4874ec842a7394a6b6a2c6d8af9086cad29a1a6e5054347c4e61aa68fd3168a94cac4ac95c7d4396a7ec64e4fd47d4328b2b4deae0b1ac9472908f8f8caa82a6ce44994abb2c6532d9f98f0bb5899a4086f2654d21e1a1335954cfc9f2cc256b2a694d9ba8a2c4346c6a394cae2b0b09318aa1a748f90992a881bd3e9ca8695ca6172f (by decide +kernel)) 
(chk 7 3 2 2 5 15 0x0a70a721d766493f1b2ccf92be92889c6d399a91a2ce328f1a218a753242747d4e58a9f7ca8c2ecc94660ac116b959929a9532f26a3e4d127d469fa3260c8c9a93efd1467ea5e9a868b04fd2a67e0fd9c99357097ab90e99305664dd3e5144796d97a5e570b (by decide +kernel)))) (br 131 (br 141 (br 71 
(chk 7 4 2 3 4 14 0x0585311424a8a72b29ea85764e85099d025a8ac8868151ca4498e61fa9491a3a9ce8e2542a34d4352d6892a8d09594a4a96bf576b12942545199aa746929495fac9079588671e5464dcbb5085299cb114258aec528589c69aa34d94ef90a34e4852e49f19d264ac285a2544509b52abb29c29d769f095afaa33946849a3ea9be45daa69f2cd3705 (by decide +kernel)) 
(chk 8 4 2 3 5 16 0x00cd28cce19b4729576254a32059206f66a525199cbb13986b25524e49c97664cfd8af9139a9a56093224855491a4ed7c46939152c927d4c17f2654aeca39f8a8cfd538fc142a4cd2b681a8d9212a3ba34a920d77171521524093c54accce51c8c21d31aca7a509524544f286a8cfc4a68e5d94740cbb9f8949929897685aca1c2c8acbf4c942a540be939488d4ad4a2049564a8ca7a7eb28499c499295631264c94abb0bb9fa9e53218b8079388c2bb2052a90a6c9d3140ce813250ea918a4492aa37c859952930f26296746942bb09517721278f933a7aa791826d264eaa43c92a4695f91aed3906728d2645ca6d7d764fe3f2b08f93d522144292620aa4ce272a8d7d375d837992a92bebb9fa9e0a9f (by decide +kernel))) (br 93 (br 71 
(chk 7 3 2 2 5 16 0x014e954f4a38a8ac498a6e4a52d5e541a8d66c651d1595806196a4ab13368f6325a3baaf2b7e84aac547a18fd11b4349850c555164c5c4951f2db4348536f9025e5a42a852a564c9126f95192b11b7122a609174a51f9684bcb67e950959f84ac622549921e7f59969830d3e5630b047e7e5d050dae7e932c49f85885a4e864d8afa55652a24ad6425a4c25a6e4305 (by decide +kernel)) 
(chk 8 3 3 3 5 17 0x10d3e503455211214960a4a525485f214a2798af9a3852ca44ac561612c938bcfc344a118c838b90e1071712b055c84aa94876ac7c57e46252fd8b8b9818d5548874a5397c8a94ae0a2e64225492a528690e62be5210b990c14434b9256b6545638fc5c21b17649aa90a0aa99fa9c2a4854251a25a68aa33f215234858a304895392a10ef912a438fac94141933f4c92e508fd19d211b4a74150a3244cc14fa3a8a32554a29cf3292b93d41424282a148d1c542234856294e67254e628c8723409390a3495948792354b170c19691b055c84252d9f92f1f0794dc944a90a4b90e0714dc0d2d3cca5170f24ac8c9fc15aa9f (by decide +kernel))) (br 129 
(chk 8 5 3 2 5 14 0x021a8aaa42e8e260a54b14bc7ca5e8f0a592942868a52765218a4daa32f1d51f4b95207594c7c5199a4e96a9da8e8f7ccaca72c64b829e8f3d5084ea9c90ae4a146851943294858a2e49d29c4e9ac46a8ca55488fcbc91c351712624d724e850cfd4b29494a96a93d2a2852d42d49d90b142967a4eaa5f29f0673049d51d3ea7aa29f8a3abea8ca63e47ce4092d462e9ccbc6f9ba3e27e8fc5e5286843a1492a62949179fa1a9ccbca8a7e2047343aa44098a44a1a4aa8d3ec9 (by decide +kernel)) 
(chk 8 5 2 3 6 19 0x11514382c85232431f0a1c14a1c2d174794f2b32466a5a256722528105995b444547595a5616243434ed0b7c8773e495649158b82e93af92348145c1dd42455524dd9a4a912479021031546b254e18ac92543c852c2c852a48d65a046295c2161682a2e9d23c38847c14de21715414f2b94f81bcea4fa548708696b47b68a5628a3cec58947bdaa65aa1be4159b1cee5a64c1ab914e52a54ab61536321d062753f2d8f8256b9aca942630d2e6b2b8ac5418a9392c6958a92952baca5410ea9aca56102b93148d4fa8cb194c2c4265696aaa2a64a27295ca6172f1415c5498598a42ef62530b9c85c6b6b188fd8e570b5ed3e27329a1c145ed4324e0aa8a824f95b29d5197c84498b92b249db4d527973a0a2a1030b47ec610ebd92d5eec7591faa8b353da3c5d2f3f (by decide +kernel))))) (br 83 (br 151 
(chk 7 3 4 3 4 14 0x010244b54a995a46a30fd91c0c18aa54d60a9895226a54d9cd53f8c127a91aa70581a7c970e6508a154898a9a52a34a1306061669894a204a34d5319f98303135514fd2f982668a6a7b05306a216250acca3296522935117d57e7e51aa2a94d6631b64857e52a48afd6458b24a54d662536971b9592f17 (by decide +kernel)) (br 139 (br 79 
(chk 7 5 2 2 4 14 0x0c127f7f3f44fcd68fa3c4795202f9c4819ea429d2a54d4959660847e8e9fcf5fb0328e60942a885ed4298a142a49d20417b090a50cf50e0b3ca542851fd2a5253d15242d460a2a250a54a8c153d15b9e8852eea33f29a2167a4ecc66a4fc296c69fa7a8519f1fe6e264bb9fcd6431b (by decide +kernel)) 
(chk 8 5 2 2 6 15 0x08f08f4d4a5235627f2962156289a5c6285491a40c54c17e8a3132cd2947d10255a5211b2951bf451b2c8fb060621c5499cb792aa31473520c4566e929faa8892d467a21d4b294952c4a394895236629a9fc9ea964699a4a5fa9aa3e36c913547aae1297e9831526a67518a34d4831f252a0a4999c4285894ab3419514a54d11ab16490557e6a294c94d6627f8dcac5182a50e41a6a998d898cb5aa60887264ab2e4a5152a59469ab544c9467c9214a82ec848728c95428f952c6c52bf42152a7cb04fe2a29ab54a8bf496972c11cc9ba525c9aa7e982a38f84690d253f4c102b8e6711fd25354fd3692e19582953e51ebb (by decide +kernel))) 
(chk 8 4 3 3 6 15 0x058a6aa6be49bc14225f2c90478ff154d5f2829cc828608fc7f23df220ad554905a59fa970c12860a305259086ad5c25b214c5324d5314e462d350a50c6c25b1b4db04254fe8f7c88da2af9234429330548c91bf552bb1f25494a26a892949923c2649523d9af98da4646d19609fa3f436b05930318224731305aa28489254992a5237c91b48ccd4e5150c5336470324682aa41c52a448ba62902f964a8c40df219359142950953169a9693a90a6af90bb429450d55dddc5cd7eb225a54a666a2a5925295f2a2afa6d1927583058d9191195dc15033e51e9f (by decide +kernel)))) (br 141 
(chk 7 4 3 2 5 16 0x129264d512520c9523642688f24289548542a507e98a81344a194a42978a19aacc389528694292a5af91024e8ae28657518931e4770da0fa3c875d8b93fe0c50ada545834c43fdc5525c8239726d12af95d8f921583a380fe594a90783274856093c0cea12ed4aa88a1314a97c8bb2a2fd6093527a97a84a99893559882a15353fcac102a3284284b32ecc92350e4aa6260a16b249454cc67b15 (by decide +kernel)) 
(chk 8 5 2 2 5 15 0x04d45ec939092acb26aa0a3efd2427eb049aa3ed54549ed1d630a9b78a4932813548fa4238ae52e25b2f5a8818a8315ab41455433f521496c631460bf48164a8c4d5aa5c813d236ac14fdbf85c91a9d2d51e20aa5081505315467a9d20aa929e9fa5d961564094a2bb2cb91fa46a7e1c58ac95182fa349749642196499725091e8fbf521608a5544a8d345b67aa0a6b3f4c45994a989414c67ec93065f0306d224174da8c9128f25d425290d1724ca1a47a3264a540f23fa5572a56092d16f5850596ae54323daa344952e4a5494a123c33d444ab05fabb (by decide +kernel))))))))) (br 93 (br 85 (br 127 
(chk 6 3 2 3 5 12 0x1632170d24689a1693be44692d4c438be64ea3123123909f2874593e2668b53a8e28e4e21429c952188d27d0a24f3156c8ca38bc6c0c645be55a2c50b24286a7d0ac1 (by decide +kernel)) (br 135 
(chk 6 3 1 2 5 10 0x01ccaf15e8992b57089cd55a46d2d6aa1ca71258a98228698a4ac14b5aa3542c6631b7ca6b1728e26b4f8b90e4ce4f0b (by decide +kernel)) (br 139 
(chk 8 5 3 3 5 14 0x0a71352363696b54506ae0da7129c4fa5636928a4c6e0a09115d5c98c6c45a860e3318d945aa4c48d9455a51c8c51e8628647d0494a629389558c6ca490b4a9532528d931512722d2691a2a4a4af287271163f92637a641cce2a314e4a521a1ab458d4656cb6362c62a2911e54164a47272631b2472d6a82a5279688f36a5436a46ad92be411e1cc969c53136896bf50b458fe9108b328d2996a94348c127aed44da9ec0d1524a82c6d0d4850a07324d27a0be55ac1 (by decide +kernel)) 
(chk 8 4 2 2 4 17 0x0103ab92a51812a4babc0daa68c8c465476090e9ac148d9462730344c578773994189d4c9a9354b4ef23ab95746c2ab414e6af132be919cd4e46c929318da72ad23d2343be50b09f1454e69aa088da9f834f521242a0c966a1354ab3593034542c54f9a99246c4df211b34963032650d20686a7cc10a48867119a4fa1a96a65398d9390c7435689324582f9060a826d81849a648d305f2488912c52a06e53a45194e4854fb56462428da8c4a962d52144893e4353d42b060a20a2c54f3b8d518242c153f0d4d68e14628cce2a260a8ece6321c7c90a7723c17ca6234912154647a7e1727 (by decide +kernel))))) (br 127 (br 82 
(chk 8 4 2 3 5 15 0x024210691d6d0e9ca35314b49342c3ca4209990b15355c52d43982630588da0b139d4d2330a344898d0b4388ca6a1f98c30a354e95058a550e27f7929d0f3182b7129fa1ca74b4448ae4395f178ca2c123358da2a8c93f4d64227e6f08543a529ca0a8d26b19182c48236c3211d64e4aa168c88d8b69c944914b4959a98e461f46d19c3691242cfa7912a226f28d49817d35174c6792146f1f4309228d51a7c9c9321b475414850c6519f53ea9 (by decide +kernel)) (br 88 
(chk 8 3 3 3 5 19 0x0919239a92d11a9927df28715f2be9346a469ac5c1bd264f64624d3f27045a3df29884c86fb08af159b81bea649a351526a8cc8e2e4853f24c2f8fa8b04cc6d154fc8346a1696a550e2a51b10f1793927464952364aa4d3ecb10e459520fa794f846ae690a4c96c8d2711a09345a353d4b64214c9586ccd7f0710d1f53ea312a9388390c9aa1699a0e8b49d7ead24e839272553f4664605f9891991c3483c5d7ed510b4652a3f90b1fc4ca2e4997e951c61a11949d7e3fa54fa23293afd5a0fb0749d36c110791a261170749849e0e9348d3e97 (by decide +kernel)) (br 100 
(chk 7 3 2 3 5 14 0x023651a47314648dca4919460e72328d8327053a8e7260923117a888d8da8e62f91aa89a529183190f2751e0e0794a8fb2760c343689f254878394649d83331192a5394f64611aa9466628784f6a6b295329d17a68146a995e7146be4a9afcc5198d898c351727b1b948a320c319314a90e28c952453e60c344fc5e4ecb (by decide +kernel)) 
(chk 8 5 3 3 5 16 0x0284c52a425a754ab049923c1c51aa327e8b88db164611b0721c9551895a3b2d33098a5af98da4e031b35318dd4c9e8db2344c319322832344d1a95135464ad46a2d4e24618e36f951882cb52714632828cc441d3135a451a82a9d5213598c6d1925a938f29c8994aa3282c8c82a4c2262e9b87993a8d3e4c447c38d463627c48ab4a3283239692d46d5322c87a4ead98be498858d331e4954fa453112a1e4498e7474fb064e25ac14c5358ca26133a4a62c1466470d06098a4ccb53da9a262ca9e93f2722c98a7b1b9189f0c64fc9d1b51c5d7ed5 (by decide +kernel))))) (br 106 (br 95 (br 139 
(chk 8 3 2 2 5 16 0x11328c4fd32b308b0ba9712f27588cd2147f22d3226a96a624b49d1a24e9f917235382e4772751820eb1609fca322ca73998c11af91b55a12791a26f921473538819fa429dc995192528c9691699599bc10b23288879fb415990f46d51494da1446d458994b9235387149436cd425ea27ca7a45a0a06d37c9e4a0ba979ac0c378d64d45865271496064ac8c6291a4a8faa34886325c8d51c4bcd445c8c939bd7226aa18dc1b9253f48d4d68653c6c5b566a19055064653c9c59a36a9c3ce69f2a627ca77ca0e4b46492e9ad0cc6504f941d3502710e6a31a5e063e47ca9cb14b62612547ab4116c91952d589352c4c2950fd49e8242d2798a644c52a4fc6d6687 (by decide +kernel)) (br 133 
(chk 7 4 2 2 5 11 0x04cc8b2672327e525313190e488a4ac4a33bc9c1fc8b07a8744c9548824c994a95a4687748c9d46f910e21c6f9fa6a4cc0f0cf5f1621f4854c9bcb686eb586d26c6547a4c32a1e4e13fbfb073147c8713643a7e57c7d21e4f4908749e932583843a3e1eb3 (by decide +kernel)) 
(chk 8 4 2 3 5 16 0x024e9490f046954ee3a9332746d257ca6a60d534d66616b2fc9d5343d331637cc1ce62c525058db61a36a6443936398f230a545060a87a367d59848cd47129a4caef2d4c44b8da11f3f46df216d4b8db0d46c25d3f46edb051224abe53e254a88617c962829828f077b6c6d67271332673f949290e298ab5f29292543d1b59c1d27471434cd2a819f21fa92a6d6612afd1f35f27a99c0d4150d3e09931be4772c428d32b3149819624695a4c4c1077608bf034a88d244a0ab5f2505191c4da1496be36653054159a4c96a72a49074352d26b313e5392547c92b054884693238be54ea0a7e4e1354cd5c7729c25ca764cce59d4683a7e3f23 (by decide +kernel)))) 
(chk 7 4 2 2 5 14 0x09993d2c6369291b82a7c254488e24a90a3ca5ab1505054fc8c9895a52c2c46d2344c59a465184d50e899bd314665b3f08796a3c89c9d4e18cb350d052a228cb396a864f51981846a554328c4b8dd3c54ca54d444a8cb38d89fca52514f9e8db3581a1c4896653a8252a4650d2d5042446b23b394182c9d3f17143544a99694e8988192746d669f29e2e256170f (by decide +kernel))) (br 100 (br 133 
(chk 7 3 3 2 5 11 0x00de4c91e9393eaf11705f3ea7e4692b0d4fc1c4f92b0f09f8f8aece52526afd938cb24f2526afd8b8f92a5178382cdfb271fa93a7f171668bc1e523f5350c17ea624fcf9305319cc9c58d430999faab298a94b9384ad2529999714cd2927d279cc1e1abf (by decide +kernel)) (br 145 
(chk 8 4 3 3 5 13 0x07c92786a6e9f10e49c7ea82aea2a45a9e4a4339395d3f170835987d23543459f22648d4fabc505fa9a91a27cf928e4e4cd434f44a96627aa92cc59ac50e4d53e7cc9c50d3d49e9227d3d98857ac75b9ac5e3633eb5c5c8da0f274e44654349c734a96341d3349e9229ca4a2e57c1cda9ad345360e8f843969a794eb1c6c586a658ac6af49e2e2c48d9abf65212a8cb2c4fa8ca14c420a9f3e52250c9c235225089321c914a903255434fc1c3e9163c8ea3f90eb110593a323eb061abf (by decide +kernel)) (br 139 
(chk 8 4 2 3 6 15 0x0236819463e49e8744e7e1fa8747a4e1bd0387a9c20652ca45dcb343a86a7c6c4c48d8dc54bbc3cae1f46d1fab311b1ba8d1e46ca0d0d29057a1d9c40d4f0593a7c58a0a399668988b20c4c922b33e50e0aeb34fabc1f485938a949dfa49d1a9a8cb4944686692c551f0a992bf4505667c93e4683ea7ca9234f9b0a2b27166a2cd51e09f09f48e1cb1a4a7b15162b1a4e4f9274a84fcf5527cc94a69f256563534399464ad7d1a0e6a78da57a4ca6ac69fa18a6ac49f3e64e09946cf5533109ea7e6213e47dac9359cd636234fd24aa126435a9c50d1a47aa4a32bc512a607338a7e9a538a77e9b43f4af928af2547eac49f8dacc40ea221e360a98192659a1e7e24d5f0794806e931b0b33e63650a8ccb13e99167351964a94659a7f2941c4a94e2a64ca547d49d9650e0e27d47312321f46f93b061abf (by decide +kernel)) 
(chk 6 3 4 2 5 12 0x026b1b41d254f91f4944a91aa1c6c8694d41c878da6292a4d7e13d50e362c4f908f1cc934894e9f93a3ebf82816683cf50d4fafe5347 (by decide +kernel))))) (br 82 
(chk 6 4 2 2 5 9 0x042c2e6821be169f12d9495e23496898a352d8dabe2e12e8d42d2d057e428d94a5b174f896c5e1ef9 (by decide +kernel)) (br 88 (br 130 
(chk 7 3 2 1 5 14 0x049c1f323305358babc2649f91a8f0701bcfab324c9747892c5c46a6410a871fc9326443927278baccb1a5a9e843a649f2e64f238d896be4931264a93f27659434a533046c6e5296a2e92a424fe4e93085ab74999a86939439096349e5b238390d23605996d45192472186a5582bf (by decide +kernel)) 
(chk 8 5 3 3 6 14 0x0048cde8d8babc9f09321d1e07f86c8c931753218c3898224e732ef172ea4c0be8b9c49b8da7c46d3596c8c6593226517195830d4a9130e68da5a6f50d0718c65838a3687838e7230219ccaf22f0747846d0f8ba0e7348d969346831cc5250df2911b2d10f270e245517234713987748a4c575074b6869aa4f2356afc2a49921d2757883c347d1d4479726f49d3e166918a999c1d250938ba4a2b52549df222e93a5487a2e93c95660fa34a4c6f13f276092e14c9321e0e8f252969512bdfa09a97ec2a693ea8b2ca6b064e166a1a9b151435fd639fca5274cc99a9a93c8e0f0d1fa49e461fb174ba4a22a9345c126ac90f4394a4e99c3486c8e0e4fae57f0b (by decide +kernel))) 
(chk 7 4 2 3 5 13 0x051d2324c9b1371b28e91926939cc8d88da1c951d491918de28e58e4686c1d0f22e488de9ac6cae991163a93211f244e64c8eb2742c9b4ab0412a489748d3992327f1786a8c1764a14271468939d46926a469cc874aa3c99a1691a1e8b92a48d0b217332364a90e57c5ca7a870f2b89e97f470a1a4c912ce9f1721d1ecb (by decide +kernel)))))))) (br 89 (br 95 (br 85 (br 139 
(chk 7 3 2 1 5 11 0x14f29e9351c3f6c6a39cc2a5924e8f94891e4555a7f1520a158d0a60b244290f472188f10a46d4247b249d1624150a334f6324d147a448d925509263e52247ab4ff2703f8e685304996488b1fc992449524d5a4fc0c85891192fd354ad23c2ec951b3f83195a4ab242f92a92b54e70f (by decide +kernel)) (br 135 
(chk 6 3 2 2 5 11 0x00c14294218b474592a9899c49c852c4aa62a1c459fc1dc3f98a9acbeae26ca9438930c5193493f93249cbe4ef903566aa4d1d5333819f27274cc8b54d4f3b8fd4944966a4ab545d2050f0b (by decide +kernel)) (br 163 
(chk 7 4 2 2 4 15 0x01824cc9ccd1830d1526899a19c42a725491e2a4a1344c554491a6d1333adf1b9796527cc511386b048da67252664f0510e142a89832f113254a1428a143c9ce62b4a110a56942136366f3f833cccc51fd16d50a921513338292c12b4d197dec7b23e4f0b (by decide +kernel)) 
(chk 8 3 3 2 5 16 0x0067438734e47ca826a86a99d2b23ab91f0324a20a7cd4d0eabc6c3b90e568a1142876a92524a7e8eea4899a3e9192a67495aa09d4caa4ad7cd5c13f7726daa56a1e062a49999c9b04a99d4f56d92899357cd5e3614264b54ad23c2f95a89c6cff2f064c0d135253b4350a1734299c871828480e13e8521ce73397810e672f10d42899cbd827346e0a2132f064a828d99c20477b19cc4ace6bf1f7c82f9ccad0e61b9184a5516ad7c8f499492b44e8932be915691ef918264889ac55a0ea9cc4d2550b546098a549426491e48c14ff2716743857d36c912f9c9fa9112292a26ad0ad489ec68a3e4f0b (by decide +kernel))))) (br 79 (br 133 
(chk 5 4 2 2 4 10 0x05264e7ca3c9d04ca047dbda1e03ccbcfda0a0e9d20562970fa3c91e40a4623c8117d92a3 (by decide +kernel)) (br 124 
(chk 7 3 2 2 4 12 0x01024392216a18cee7319c97a39074d4c924a4e91e4a9548d9aa4e92a3192f478f84e91f0318c9749c9c17d02146278ce5f1f53221d5a0a2909f4818e633a3e87a0e811031b4eb1491a3e16a4892b470378fc9ce61f60623e1e9b (by decide +kernel)) 
(chk 8 4 3 3 6 20 0x01028da4e67083cee929292a7312a42902a313a21b071dca392b2f21c1826799a8e3b8a143a3f2739895494338e69e83993c679185b1ce5e3264b270ce878191f1234d48199a3f275181712f92a9ca6b418ca0624e1a92cbc93c8c464812530d62d1c4fd2a81a4b1f12a92c1d2e12e398971ce4a1b036d05251f52e932835b87b544791b49881818a3c9d0f46cfd3991f518439fa972141cc8fa38f651c9c255258fc0ca3c6c8dc3dab1710a6a93a9392f23e9198b0745c25517275aa1ee3647a0e10f471b447cd52192c9ce603398292ccefe325295565e8d84296d264ec9347c9c649aa39c5e062642465593a042b98ac95184298c204992c4be103194a8fa50b552f05 (by decide +kernel)))) (br 88 (br 133 
(chk 7 4 2 2 5 10 0x0439223dd1d0709586a4a7eb247ea5e21d2a92a0ead25e4b5158b8d543949838871364395aaac1cc999a2c10a60c349d3568e26a4b24c872451556a5c22c97254874784d11e3d9164ba549ac95aa24c45cbd3b0f (by decide +kernel)) (br 135 
(chk 6 4 2 1 5 10 0x05f1f4772642590221ba14c4ca2168287107a989321cfa09586c9d355693a15324d0f2f8dbe43552e4e8a3d2473479322b44d482d52648f4389292ad53d8872a4fd8d92f292c94951b3f52717 (by decide +kernel)) 
(chk 8 3 2 2 6 18 0x045c3d9826aa473f0239fcde478f612e428f6d543c9c92c5483a9a6084da2c976accc91a4e24e7f10aa94d62e24ed52148f43c6c24c7f3e93a2145487d398fe7b0fa3d87d42a4e0a9111721d2522ed507b4bd2a0ea3e8ba3da55aa435298385d92849a551e7f938931f443449174fed581887127454f7232461fc8786a4c5453524cfe4891f172a63647c3ec5c55d1786a1d1612ad523c25295a4a068ac5c1f50e21e2f1b08d9527f8b92791c1c83a4d0a1fc930a1398f649917231524888549c5dfac910a1cc3fa4e874a87f4992f45929434a8a2a49c6e2e1548b9cc9a87b46d2f8986f1ec574a8a12550e7f22c43926976a881a4294a262072f9a9fc3f84722a3dc5d233992e4890d46d234384e9f49149c9df2ad (by decide +kernel)))) (br 106 (br 86 
(chk 6 3 3 2 4 12 0x024b274d5328c849d198ba3c97264950fe4ba4cc34109742d35274a224e858d2c9264614652b31117938458584cc9df21e4999a83ea4c991353fa1e26a1 (by decide +kernel)) (br 135 
(chk 7 4 3 2 6 14 0x0409932f24e0aa6718c4d5fa938c6431d42fa4a89a6a7f97a840769722cadbf451ccf3197a6447a0e44e362647f1133f9dc409423fa1c4f53193a4b070eaada4a9797a4c50932499ec2665e478b6cbc954988ca844c931205514a9166523d0e24e42a5447d2d33a64f62649d92c2c21c609ec814a896c65310f7755092f4e92d4953542c4ecc53317 (by decide +kernel)) (br 139 
(chk 6 3 3 2 5 11 0x012a610a143a5c3f9424e9324bc9c214fe4e93262c6c21c8b50840a6a7f1463982c6811b9fcc643c9d2a24aa12563622d311f47ea1d32c9 (by decide +kernel)) 
(chk 8 4 2 3 5 16 0x0415130239fd339398a4d9162367f19c8ba39d428d1b22e72990956484a936c93780c137a54a10c692a92812659327518b6d1d07458329d4634bc2c1929d9fd2a2668526c7750899a1aa351d320eea38f849d92952648b8388f03793b525295453164aab8b93a8c8b859ec182204c146d923086e950161bc8e9d082a19383048e2148d93c7f2859327819162149284352340d1b3ea5450c94fec983828319435032f92792cbd074ba4c1d51b10d46cfe46ce6c9408c210a7f2062563e5ae3618e6667073429162369390b3f3f4fec92328987f64a3e1d42be7f9fb264f3b0fe92a370715324e361254365e9b9995f4cd1b9389b0fa7f22e274712e45c2d420c20cb0d2546d6489a85a0e8b18a8fa4a31a5d3287 (by decide +kernel))))) (br 133 
(chk 7 4 2 2 4 14 0x086b0486bf4ad494499363d92a48a3c6081d4f70d4c95a9291e23d265260e49d1541d258babc2144c92a48c344359a814941a4de8f938a4ca449d2b0d838fd49d4b8ba8c4cd1fa389fbf62e8b04d22f252551f0f (by decide +kernel)) (br 139 
(chk 7 4 2 3 4 13 0x01432921aad2541269540848c9d1986b045695f071354a9521f2730d27f07f4aa4e4e1fca9579168f08e478c63784350f2f1148f4589388a7d4555e40cae9907394a1a0ff27132fd31a8c4a898a53512648f5492f7ea4e2b72f284ad23c99438ae11e42933272b42465e92bf44c95ac549a6b1b (by decide +kernel)) 
(chk 8 6 3 3 5 14 0x01cc8b40c0a52283916478a922caf4c8a38912564a8f0af9395242916990a13faba99a1aa30c549e67073d885435832f10a45a065792f10a7f10eaf938af83a4c20f27399168185095a4352a83c9c4364f0f47c629425692b1b0955689b47a1e5e3043fa3c9295e45ab526f91454366651e363f4ad2bd3f2925092b0d4a41fe6a3340fa49424ac6e4e28d298f83fa6cc53f43fa93278382869a9ecbc0fe959395e42c1c44d420faa154a3efd09aca51349d1b5092aad07b269162b87d4d55e9943821cad8da067f2bc46cad3f4fe57c9c10a56c6cfd3fa6657c1d2723 (by decide +kernel)))))))) (br 87 
(chk 7 4 3 2 5 13 0x11743c94a2e87c2c42d0f45cdea913346d0287a2e9f12f48c91629fa5492f183058584f913a484c9f48727e1a29e6a54c8caf899225352b9491323d93f0d4d4a9979454d60b0b93a1e2647ea628ca6a97a4e870ae9f1414c49f93a1e8a9230b2a62ec9 (by decide +kernel)) (br 135 
(chk 7 4 2 3 5 13 0x09a93254a5c8f12a4e9354ba06ab12e2ee4b2ae664994e318fe9da7c2949927645a4c224914d4fe62aad4e2762b66a4bc896292a54aad2e4bd3b236979fcc54fbe44ed569796245a3649ca8a62730814a99c9d22daa57d51315f20c993a9c934ed3e13155b549f24d2f1709545d2f559724e898b34950cd1e49540a6255932d527d2f0b (by decide +kernel)) 
(chk 8 4 2 2 5 13 0x010e7f12f64922236c93fbe449d930504ed0f273fb5449e1a4bcb921d3b18a3f87f4ce46a3c0d1b6a858d3986a43278288706f81a36c54edf25ecaa90637a2a7c90d64a8e169f081434919989fd1c1852685ca52720693c8c48d3b93929629fa9f6aa5c27e1173f7ea5e0c649aa427b772fb1439836fd8d81aa63479cc4c50ea39388719c7349cab81b254e034b264e953e521414871224e8d52c491486324158a7e893a9c8733c0c192b5c9d3bb793b15164c9d4f85a8c5045064e51a06c53f5aa49a167ca5d3f17 (by decide +kernel))))) (br 87 (br 95 (br 100 
(chk 8 3 2 3 5 15 0x009926cfa2c29928cb19f89fc9e0e60cbc4c6ae46577b78568e64c99aa732e661ed3f21c999460fa7e43956779394321e0f231333d8a78398223c990e68d3b9194cc9b45bfc3067e27237cfcee24d23839170b11e11a812454611e7d3348d4d8ff1233fcf6a742d160e72f3fc4bd238da2acb49d0e2470711e2347540c9c1171b5690247a1d2655be48989fccd131cd1b23693be48d8ce26e4e8f90d83c8c26e7e25f3383c2cf64bd2325f071394bd313aa7af97f838ab4fd438a14c491cd4f931556a91278989923527918a7185204cb918ad234e68723c6f44d0b45829a269923cc5558ab0a12ad0b37a2c9908b37a448d0f946a054646d1510d48e363148d1c4ad8a90d878e68b13251a0e60a052717 (by decide +kernel)) 
(chk 8 3 2 2 5 14 0x048c6723eb1be458e3e46bfc8713248e6a11b1f43448e3e97c4df248c90a9a91cbcc182d5c46a529a8a93da821ac93435137c890c8cb3be4c18288299c7724e172720a24ea34cece3fc273238fa377b54c4696782833a748d27b2324d137cc9c9e45a443e62a93c5c153434ce628a982116a9a052724e8b916931cdf30f26a83a0a7f9073044b845c8e0f0b099aa982ff86829363409569393b237c87b2acfd8b8c1264fd4982ad2797c4c3992e9aa4e9326644c8f54c9924d277c8d144e2a4b9274cd82ff04ea9e3f6a7174952749c2e1eb1 (by decide +kernel))) (br 139 
(chk 7 4 3 2 7 16 0x0f926a91845aa67e43551495294c5352974348cab0d653a5e46aa63624427f412c48d45bf4a68b194a834311b3111aa942e2a12c872ac2590643956812a4899070b93b24054ac6a68348d437f84083b8aa5e6b648c90914c4b120d931507c9ad05b8aa63650c8348424323b7c142b8fa41b264e1035928d2f49e169f09d0ee9b9cc162ab1eeb61274dd635b60d064fbfc4591e46b26870f (by decide +kernel)) (br 100 
(chk 8 4 3 2 5 16 0x003b9ecc193cbc2872f4e64e14b2c4ee5367f278c87b16315948558f74398aa6ff03bd0c7d4883b82aa04fb274d5322c45892298c9c4a4a393a051b2301d66f494c494ce53f4be0e0fb2323ca307d3d957132730593c2c92a360572aeae62a37154bdfe226ff2ad0b87be44643047b21e87153e5fe8b08325e9ba531349dfe046ca52583ac52709fa6a7793a6f138581951a7b22e4614a8f22e0a29556a9054a0cc5235024f4b14c47cc6d197fa1e1070d0a615c66558bf2342c52c164e9f (by decide +kernel)) (br 130 
(chk 7 5 2 2 5 9 0x055854aac7b3bc9c3faa652bfc7fa2c9092130424735548c14be1b275590b4bdf3391334bd2340a36588a52c61c4b927646831469294d979211067b34646ab9393750c4e4a99190e83c6c2c48d868a3909069ac9dfe9f (by decide +kernel)) (br 124 
(chk 7 5 2 2 5 14 0x0ff11aa91020ba40a349520dfe43a44919294bd2d4fe161359c95a48a2a8d4b494aa64c897aab3f54e5b0b04c4df2d23672a97fa941470b18b2340a362173f4bd1b096ce66a859532327e90a3643a0dfe9f2462536309f85c8e2a90937246269787f5dd3924497a7e36ab0a58982666b1326e831524ca95fe20d3e4dd5f0ee97c4c4b65f3325d561159bccc734be170f (by decide +kernel)) 
(chk 8 4 2 2 6 16 0x025b234cd3f14d86a4441a7c4bca920eaa2ad3f271431a29acdd274191539c3c21c8343d1a459136892d2347b07b42d2f9cca5520ea7128ca50ea8b1329a89954a449f9325662a60875398234ea3f92a7722d070f58860c3497a7a48ecf272ce272772c5a3151225891b1b11a5293941c8468c95216589cd2f14d133bc3d56156469273146f0bc57234ea3fa324582ba3493c64a92aa93ac4672327a07728d0d6290854ac60e4d52150e4e2950b2c50e830c1588b129529266421aca59aa8d3eff (by decide +kernel))))))) (br 85 (br 75 
(chk 5 4 2 3 6 9 0x020a56a8d033e50b29c8f10d27e5e8b91781873206a19032a6272f4ec49a0696c5df30f (by decide +kernel)) (br 95 (br 81 (br 139 
(chk 7 3 2 4 6 13 0x022cf91f2468dc7c9aa6b15c9ac2c454a996c7ca091b24e3ccc4a0a37152f902075488e29dcc5152048dc35f246d0360b24122469032723862b2616428ae81a3e9f12245a367f813c0d2d22b1b18a49c9c917c83164e8187f39be48b24582ad (by decide +kernel)) (br 127 
(chk 7 2 2 3 5 10 0x02a444df21ee6b1f10da1ccc2f9497c902205822a49d8cd31c2d3323660c7cce3e49921a98a2b3342d1f11e469023048d20666428dd3f2715a668c52b48b23e9527493a4df213993c2c932f88b25af918a49c358277 (by decide +kernel)) 
(chk 8 3 2 2 4 15 0x01237c9cc609f29095a998f68dcbc1ece61224692a6744e4646d0327689a1af935460a627ca473907f48d357cab44a9134253340d1640d33304eec997d5d0b20627303488914853e4c408e6b48a7daa4350324c86cc49f6491b0ee489930d10d268916a8c543485828c9215029f484f612247a7c2448f4fc150b2b45693ec921a4ca05824a54d8a83a9495050210d2a1a51e3349d205322066f49840e464099d1a127671bc8fc0d23390811fece0ee3d902952448f1fd9a62b24498f24791a0691cebe414a922ad091304813a8a4a47394ea4a23cad2624d46323a344ea04d62748d2b525324958fa7df327 (by decide +kernel)))) (br 129 (br 130 
(chk 7 3 2 3 5 12 0x04c91f2514e4f67249ca74f8d564cbc4cac64793e64c7cac91fb192664c5c9a8996286f27c9caab2f28a94a729eb54909428509f4f4dacb93a2e4f54d51436b563f2318aa188123c1b49d979d4436fe4e65e4f64691121aa9559d95553e469f12242b264e29c9f325278f8c947c8f24e2ec1 (by decide +kernel)) (br 106 
(chk 7 2 2 3 6 15 0x049415a489fe6a648329fd412453b49c9d0f26a4f6269c8a09fe4a226929b52203a434e52b1f45c55549aba829c91b1498c90d489f361266a12c48487fb192b411334fcf49ece64e2c6aaa829cd5e3e2379747d3d5062f230c94e6ae92864ccc6b2723a9cd251269ca7af91222e6829ea7323938494cf2f8784d8ee47d5d278fa2ec1 (by decide +kernel)) 
(chk 8 4 2 2 5 17 0x098a64852b4c1157a7a6309494fd505390cd538fe2832f84a929c8549324ad94b127e36214a752583270519294e60c7c92a724f8a98cfd5e36a7cd5414e5235689b6091e32c9a94e9930422d324e9833908b53a7c4d53932d2325513496ae273350dab39fd232350e099aa8899b6a3353148d53ab4116399c429cda7f56982c99792548c9ea9a4f54d48ce4275223ca7c60e36545292567224c7f32525236b0cd65e325359d93991ab49ca3e19c8615b353f8ad49a3c409229e881be873499924f646c1939352764c6869386d24cc95be5ead09d2b642c1242cb87be44c91f2648d4f996478c132e1e23f215352924e46cc4bec942aa2a4aa4b435680daa756a4aa499731036ab6632913197c7ca1858ca5318d997151233991f42b059317 (by decide +kernel)))) (br 153 
(chk 7 3 4 2 6 15 0x10b2a4246674f8c928f571aab990a82b048dd3414f0553583393032945cbc18c97a76a394e9f6a85698c9f7f848b04cb828ef2708b15a60b24b17fc3c938829cd3e2af2f4e4ff46c82c9e4735091a2ca3c6d31305fe3988b1cd2713ec182b444e516a7a4e1271d5027322c45a4f39608c12b51b10d56c9dff21 (by decide +kernel)) (br 135 
(chk 8 3 3 3 5 18 0x042a630d0e697839a86a4d4d2f2424365e8fc4eae15a7323c47daa8dc4c93438a99027308dc8539a9863979160a99feb3879ac4c22e5ea9936935380e686d9caa4fd0d3b44e4ef902aa8e92cc5aa7c846ce63f9b4a0c54c126a2b665954954966260b546a95a4c84ab2481398431fd16f9a18a098297b249da361cd4ef9a9865a2a7323c7f46d5307332d1b23e86f949c5c254ce5393a3b92d465214f6361dc9f254852c62190a6313a488912355a429cc4355a16485338ee8b0469224aa8ecb22cbaab662479824cc5c4c68f35a189d0e28bab4850ad306868b2648f4984852faba2c9311747242a74d626ff1362633525af9165496c61aa31a14a94551717a182ec5c7f23d270b (by decide +kernel)) (br 69 
(chk 7 3 2 3 6 12 0x0304abbe49198224daa649f20cd516a6f91457cd5d47214a989cbc15a6744eae15989d5e3e286ad47c862b487498d1a38c3c8446be54753bfc7c9151b8870bd923fc6f5693e1ccc1197a19931525262c8e8e135b19cc4f538fe1fc8d28e62ab491bf52717 (by decide +kernel)) (br 63 
(chk 7 2 2 2 5 12 0x00ef5320a7ca6b1327289cbc354e68a8d5a392609342a042450a4c91ea96491556c5c285393a95a2b6161326324c736488ca530542c64a7367048d1e0a0e247b0593174088a90d45e4685b248bc15523064268839a26a1c5c9192647a8689ce44ed399195ba19262872324e26ad1aa568ad498c647b25f327 (by decide +kernel)) 
(chk 8 4 2 3 5 16 0x028eff02449d93a7c873582fa38ae0415326495a4abe4a1345479393c87231f31322660a461fa9b4f8c92b48724c569824990a7713ea77f856cef630ff3149f5691af903bc4df2d51f29ac163e23e6750cd13050d2a51548e8e3041d567244c9658539630d0db2156826e1ab160bfc60860c344fc8448b44a936886a758b0521227c771b429d3e910d63b926c186b541c53e4996714e9f44d220a747d3e3aa741b5aa3aa443ba4d8225471495413048d2451356be64e125a3b55053e42152a4fb2481344932524f90268cd420522989f24f95a8d2c660992fd20a48d31649f2a915a438d51bc829f247105659fa929826a882a452343d1c0da854ab24863fd05204f9236135b3c6c85b1a7c06d174e2916ab24489823d90aad538ad354568ff65d1a429036335905324fd3e44a86d7c91aad49c9e2e73 (by decide +kernel)))))))) 
(chk 8 4 2 3 5 14 0x044c2a72f39c6c0be55315356491f030a63194e13cb917c24445339ac33a4ea706643a2a98d1e0648c5f454f94ec11cb8c0cbe9d9232064e6b42d469f01ce37330b5c4cc51fce68191b2f4edf2544f98b885244a727481895485f28599c4188385a5e819fd3f0f086ad51331906608431175a9f31b49a1619a772367ca4d1320cfe4dc9323296a7297c4d1707f1351fcc7237c9238bc6c03b9561b6339a461223bc8d2f2c4ff27538344b10ee6b1fe867312a5291a24cc52353929df224c64a8f17338ff1b4384e90a54c8c02cee939214f424521b3c6e4649c8d8f2589a506439fd3e1314b51b3bd5d272f72120d1703fa924ca2ec117c224c1b3c2e4e9f077235f28b891c2d1b4fa1d46ff (by decide +kernel)))) (br 95 (br 100 (br 81 (br 139 
(chk 8 3 3 2 5 15 0x008d9499b3124a98be44993e42c9327ca73fe6218a9327c4f61a46a624fb54ad15a4093e49c95f32727f071264f82fa7e0efd28291a3e93902143272061a49dfe2849f1e44a93e4695245a4473206521228f4a4ff2af0d98c549493145497aa48b2047f2d6f93792f2042064ef9498731265f3fd274fc6c93a368c9fe8f809a6393b567a42ca746c09ef913f3d9392785a55198691f3a9197e91549c9323c9f1a55ac1 (by decide +kernel)) (br 127 
(chk 6 2 3 1 6 12 0x047e729ea775729d1b149a6a36a1c9c13c9f8dcc40812454e85d8e4e244a199a622ab630f7334f8ab94f154584cc9d190b39bc991ec9f93a1649d3322d36952b5830d (by decide +kernel)) 
(chk 8 3 3 4 5 16 0x0204fd1cc53a4f1b41e462724ce533f2ae8b226999360eea72553f938a4a7b678391723868afc9d1f20aa8882a9d278d92786cbdf27b12353846d294ac8e4e60860a7e1ed02a725e848f213191a763497c7b4a89fa9c774082c8f29560c9e1a0c582a9c1d50d97a762049110248c3438a369262c9df221a21a9ca62a0a7b2750d2b23040a472786a36f983a4c9fa663f48123c12b314ed356a95f47a9292be45491e4a83aa524cc4ccb2551540894a723dcfd4214bb18f73f988810f649a54ad60c364e17523dfa56ca41bd4b1d42fa85491e43cb043aa452a12a7b305030d1492048f86be60f0b06e978be39886a54ad1c44a9cd0b071415268597c06f82a1691a54ad86b0446846a37494995a62be64e11e2fa072911a3991e568811cc8d2452b0d2669ca7a42c6e0e9f (by decide +kernel)))) (br 129 
(chk 8 4 3 3 5 14 0x04a9323191b17099568409fd4e870a9234a740827a14ae9f0989632f2ee7ea3f2343887354730a63987ea650e378878da8426b1b204821fe92b11155b51a66919525fa56aa62e12a36b2cad304178369cd0d5690d46dfa875384fd0e21d1517c7335c5c15b2f3991a7ea36a71173894f1f4fa2c7c9023052a356ba388609168aa5465868929f5fa4688a9b48da5f231fa4891b071f2438919fe0ed524683a1a7e8da8a822c5d1699036a1a739390d83a2ec1508254f93f90a60c9c86a828aa1c21e2a46d51305315052f39c5c0da953f90b0756845c8c97816cda28cbd16ad41c41d2f4161a49c98c5d058db044ed2727a654e9302853f1b1251265f4c9fb2f47c4385f2652a33873204954f90a0e69f4e55307918952452524aa112547d3e4ac8daa1253eb55f20f248cf93ea4c488f29f215829b (by decide +kernel)) (br 139 
(chk 8 3 2 2 5 14 0x12714e1528f29e4e879cc20582929fa5687c92f8693ec1086a55828f234fd2145051560ab4e615a8f25e56c342b525479fc7e95a738783f9829526292be4468fe4288a9fc854a9fab106d3052aad1273f4e6a70852b48d39a7e36930935095a5393e11f36c4d1e54854b2c811825895a4fd0c8f8a8a591e18c9f23d0a3e5528a8692a5ff4310a509521ad5a4f94e731158690a938792929c1462a7c854a14fd26494ab6465385090c6d29ce6872b614c73359351b42b53a7ca99bca5a2a2c5fa29d156099a429434d47e8fe9a9b55a2b5324548562a4e368b (by decide +kernel)) (br 69 
(chk 7 3 2 2 6 16 0x02048f4cd1b1236a91e48d053983390e1ed4e569633f2aa9fa9a7e94f26c87336124c899a4c8c6a9324aa724d93e56a16c112329e37318687710a23c546cacd99c1421a339ee664d4ad0673f3f637234a531548c50a755e6a2b58a4d8ad23d531b7ccbc305311ce1a1524dc353547d310875365e4d4874bd3f1b7c8479ab4785c3c50c91a87318d94d30531056aa50b26d2a8998253cce1aff (by decide +kernel)) 
(chk 8 5 3 3 6 16 0x029a7cff21c1ec6f3fd524fa6c4f86744dfe8582c52ac105498e0e27d82f90a97ea5e92a4f0b4dc3c46dfe06b54bfd1e2150e3e42561a9790a46a7cff02675f9198ece35421ac11c54e953f429df27d2148d4fc9c4f9ff0f4d9cc10e46478e649d0e0f90ce5e2782189f3f93c8c734d9fc2447986891304ad7ca1609f1ba9c8709f91aa64a9f294c1c4690a56853b551b03da85499189ca560a9d95ac1868a113f0713b3e855368ea1c55ac17cc9c868ad136917cc3ce620404f1eb561260a541552a255823da12a12b421d2a508da56c6d0f07b23d250fa46ac4ad9385367e4391ea123443a2aad8dbe4fe93 (by decide +kernel)))))) (br 88 (br 127 
(chk 8 4 3 2 6 16 0x009d4fc1c2444565299839236aaa2989830d48490ab53504e93254ca52d45936456669a89eb0e8b08b46a62f9116a94885be86839c443a6a8ca2c1d4e643a6c21c9b23c9d39aa53e2529888aca62f4348422e467ccd422e431956c6c234f926ca9488c13548f4cd071aa9b4f84fa2e3ba4d5b270addd45727cf6554991167b49a664b429ce64f87149b2c49a6439ab5f21f28b075234e656ca727c932349945b2e2a1328b90b45a4d3349d830f021c767b42d3599853c4c7342e1e133acd0c3e49a714851942d5a10b1ce6a909c4a943d3e232214e2c126648c1c86b5438b0a90ab456a352643d3697 (by decide +kernel)) (br 133 
(chk 8 4 3 2 5 12 0x04bc2f982184a94be5b171326aa8656a1c409731522a159b1e3e864ed27071079f9135692f41d3e41c9fa453611a77087458eead27d26970c64b84f45c7722e65aaa838973ba4d2212a4b8973ba4d5a16d3f27043c4d299f89b5be466088721a9105f9d93643a7cad8388a8f70d0ad27cf72f21a48a6c97846a0442a7c3bab61a934bccc2869d23c4392e40a4a9b32cd53188f09d50c8da4932a9c5c47aa665be5270f (by decide +kernel)) (br 130 
(chk 7 3 2 3 6 12 0x00f68ba2c8754c6c2467b0871ed5307459833304ccfd3660c9c99a4e971271cca99183e91a7b132874589d3e5173040fa7f86a2e469dc46a2d2608d8ba2e06910d523c7b41e4e09e93c1cd5236c14d84c8c73f47d1b08597a9c96926214a98dc5c0c46f99a5a2a49b8da4649c1d16246cb3544e8eaa0b048bd8e0647c6b18c97a8f3340c3d8e242a4d2e9f (by decide +kernel)) (br 124 
(chk 8 3 2 3 6 17 0x04388745845c8c734dc6c9727f2713645a2e47a4e11e4690239a2d2725cf60ca8d2750e0ca7f26c8d5552691136399352649789a4e41c96a5e6086383c343e8e64860e8f12b3520e9dc9c83a7424e7f8692e459221c5354ea644cc6d26116498938192c24d32398e247c1c4be9654c6d0e12ec11968d0cb98a428dd0ca949e2f0f09116b0f16e0649c7107b23e0e12a4d60a6ce62a440ce286996479f5164b94712596aa5351076091b38a6a934ea7c2a29322c4bc9fa8a864952d8b9cc0ce87158d898d2c48a968ad0d2f08d499ce1e1bc1c51349491a191a9348e0621f4b21e919cc5390e47c0e6a4349aa467310e932452e25ca6a7691c1c3ea648d2464ead (by decide +kernel)) 
(chk 7 5 2 2 5 12 0x12346c26c9784c9d1f4640c6934bc3c84a66968972553527f47938731fc8b25227e4f0712222c9b4fb04998438c6812b5264da5e5e13e3b95b271d41dc95488ea7f1024d8ea9714e50e0e8b91c344593a28845936488ff079d824e132746d1f20ead9792746409f83a4536505164bd8e4650445cd61f0312743ce681a4611318dfb3f0e64a53548dfa3fc6c1799ad8e470343d1717 (by decide +kernel)))))) (br 106 (br 129 
(chk 8 3 2 2 5 15 0x026ac18fe99ab4122a10f99aab65e83a2c4fcf997a6c21a5ca272f51853c9b8d913304a12e64e4bcbe723e44d5f24ba4b2f5684aa3692ab60e10d4d5519384d64f5192cbe1e931f28f8f92fac124a5ca6a409366591b53c7912a39a4ac11b5261ce672f9386b13a3c94238a4d0f0a3212a0a4e4e0c70f92cbd1f4b9514fd330971cd264cd972746c4da53251731f83a7c83a4e0c193ce5462925ca8c5048ca84b993ce50749817d226092a272a48ea915c939509194f6832747c245415caab074f92f28d271165091f41e829f0b9939558392a9356c8c4b8872449aa1e6b5690f0979a88d91ab49a92335a7d16097b8a7d233054717 (by decide +kernel)) (br 139 
(chk 7 4 2 2 5 14 0x062a84a70859bcff3b89fbf43788547e467f9dc973d91a24f0b2349740a8c538284a739a869aa7e9145d1c22691a8e8b9f8972ea629ed461cc254f662a8e4e0e691a628b1fca38dab41fabda6a8cc8d43458244fd1eec69dc7c3fd224089d206c727518e60239032735a8e369f04c86321d5a5c8974fd0c2b47eaa6a7369cd170f (by decide +kernel)) (br 81 
(chk 8 5 3 2 6 13 0x03fccf271354084aa84813aa5c29b0b9393f22e5e9dcc442d337fb044e526899559189348e5e154997f90b1bc4da5c9f8fa7b235020ea7f9ed2a3fd169116b48e7e1ff272d69fc2cc53b885a464a90260c9c92c7d2e24e8da3f2306f1ee4f0b0a4a9c4ac2e4e8da26ff3390b0c129d02469166f24e44dfe7b2161550b44e4e9348be42548b3d80ef2789a847907722e1646a45f2ad25e7f84e8f7234bc1f86b4cc6d1f20448c95488999885540c3415522308208c23c9ad1f2553240be4254b230932408f2255332053b2661ac1938979f24cc9caac8c4ca462465f0d0c248a1b051419ac649a9731f11a81042c9e1a8cbfd2e9f (by decide +kernel)) (br 79 
(chk 7 4 2 2 5 13 0x0246531ec869723e52353850c8cff46c46be4919f24aa6335939353fc918c11b4a78692350c8f2b5f23dc9c42a4e92c1d26730b91d4c12748549c3c14f238684298d3948c939f8a73e4938d8539271b7f84c98b234fc91a8f1b3e60e46460a62a18e72f2664c86d97cd50725e50c9921e5af987a2c5c9332672f3fc7fc3d164243a95a25240c25730d214b5848cbd231b5194ec7e284713190994cd52697 (by decide +kernel)) 
(chk 8 5 2 2 6 13 0x03fea27509722e167f87f4987391a443da0e4b897489194e536304ff11e4be36899fe91a4516a10ff21c4ba4c978fd235267fa2d22a727e31a3610f2710e7341c17d2585a1a83a5c9392e914989110724d231b25d1610250c6c1be467fc9c4587343a7e939272349b49a454ef90912649741d31498974c44b90283a4d424c47b2624ba2c4b92222d8298a9dfe4b40c32f3fc4d0b05741e869a90725499939354fd2f4c63649d3d2764ccd6269309abfc38a1d16236c52352641d3b93a9df30f0f6398911dd0e21c8d1dd2e039bfd0e91c6c91a5df21fc3fa451307f98a54a107123487504a1244fe1c49109d31a36a139824a64489b45098d2ef94986592324d298ca6a6142c0a65a3c8a246a455128492a46899474bcff8d850cb5134bc508e27387be516ad (by decide +kernel)))))) (br 81 
(chk 8 5 3 3 6 19 0x11f4349d23e90a2e9295f91a2a03e1a9a92941d1781cec1e48ac34ae45d3a5f1234bd1f24e0e4ee2e730625495a46a929a89323539a28a4dbd1f0ea68873388f29309c93ce23ca3498a3e92860c2d094d69283a4409aa3e859c6724f1551a3b8123239ad0b37954279a51f3e8f2994e8849ac9c8ee931220c63c9ad834921646932958692330438c9442d2a2a329389234d60a5151a4f61b394085a48d176bf6b5249c95ac1a4c27b5fb5a0413cd51f270e628a9ad6c2653ac187549d24ad0d295938a49492b73953469489513dc9e5e046a4ee32758ca98ba3f1b094d85314d4a9a188d2623167a712629ea869523685818e725f20423e5ac11e53a62d244ea921c5318592a9929a5449d4ac7e4eff (by decide +kernel)) 
(chk 8 4 3 2 7 16 0x01174bd7740a6a8b2922d92a3fc4568e8ba6b0b459970f06b47d0b304ad434a732d172326a4d88b8a4b149ba3a2ca791c6c51e1e91c9c4e9024888d1c4750c16291a38a049d2b516122a11f49d32c8d2b52e9322e20eff28f17a18848de3ac6c3f06e53ab48f1ed07938a71c4952344ab04236868f4d843a3e49d1cb9a3e51c564da9c54a5e53c5d1615a715249ac952e0939ee1a8dc1c2993ba188f41d2f46d1749ab61e730ad8ba4610756676811bd1b48c56cd4d6247074bd1b8f87327491b04ad4d51b5391e286a113ac10713492529c94c1c8d39ab41b52a38a3d262a41f5029930446a3d361528123d9703 (by decide +kernel)))))) (br 75 
(chk 7 5 3 3 5 12 0x037a521be1620c9154c1c24c97c2e6f0f02ba0690ca55a548a98b83e9530d87a7c51d2f99854cce1615aa9928569334fc364e2a4ad2e6460a94fc35252825cc8e0624c93a061724094f0d2a4f949cbc276f9569730b879051bd2308ca952d87a4620b0320d3eb912949519818de91906ad1274fee2a329e2ed5 (by decide +kernel)) (br 79 (br 135 
(chk 7 4 2 2 5 14 0x049c45a369313b45ccc5453f92c0c57485454a919c9523d2681892a330329dab17049b154e29445cbd215689aa42569ad2d54824d167d10331cd42c33d47a1a8da5aa91432449386902819fd62f909acbc85569529e8951e44f0ee4fd431e4cf1b15a5c94e4f68654a2c22e6f45ac5260578bac42c4ae8b22a2c4ae3b9fc3fc9d06ff1fe47a5e4e97207f9b88f8ba4e8324d630b (by decide +kernel)) (br 127 
(chk 8 5 2 3 5 15 0x041d3b1218caa29ad4c4563323031c550e97a328bd0c8a8978daf90858ba6a97cc44d4a542a728cc855a2b4a56093510a378f29353852c8462c153d54814d0e8392671106a929c2a5238394e439fd631b056985398584e90e9cd9e464a54923494b154103f933677c8c920c99549dc1fcc923553070b3c2df2878a852962a8ca49921d394ed3590a32173318fa935ac83325438b8439536741c24e7e9a97132687178da8c415726495a1e43045386b24b10b13ca4d210b1c1e763a992833f84494a41ae498906ad15b210a517cd6859263fac4648798ba424cb054727 (by decide +kernel)) 
(chk 8 5 3 3 5 16 0x060963272a4282fd92a4f0309fc3487458b12a42fc8d41153258189e953030bf238d859cfe4a607234ee4ed5236908a8ce5034851a60881c8c40c8446c6d8a51d3b58892ccd2340d2146c8d54be446923518c5126a78d8aaaa29cc352193c142c64649806f2a8f32950493cb52558a0486a7493ae5470b082aa5924855a5c858c544bd51ada863f5430de93a797c53e2a5c94e8711e549022a41f51e5690a40ac4874bd9254d4351ca76acfd160fab110a4ab248d276811930d274b921cd50a9235150e26098a46b24be43c6d4612f4f5056a857106479223e8dc9d21d637108aa33234c69e9ad1c56852a1d51588a7ac4c1234ae304a32c48740b260613a2788d2a5aa5698253860d452f64a4303056b5493b896b48c568795448d2b88d479029356d9285a8e4f17 (by decide +kernel)))) (br 83 (br 135 
(chk 7 4 3 3 4 13 0x0036b1266270d10d44d354582132f89a9a6313545854a6a8b31cec31547899529d8f2997ca4c648c552a42588814647b50426a637ca9497b24b124246d219aa7296a2a1926354a662618c31a9b730c53194a67498c924ca54d4b145bfc13531b24e69387c9cc8b0616494a7f95383499ab17 (by decide +kernel)) 
(chk 8 5 3 2 6 15 0x024b2f1921933f4cd0343a3657e4624a90a373f49be42b52545a364be4e46d2791b541fc9cc9d930508d589aa93846ac494b14204d521c891359da2e7e39bf414b31a8c94c8c4bbb90e62cfd4d4e71b0a93f4e60ec8f21c3992a408956090f735184a8e6c12962605f49a76a391c9c5190e26a8189a4e1cc2c64e9aa1e5f03649031cc3f46f9fa5e818a928c43cfc9aa532f8d88d87e94cbe4ec90de22546d556c5c628b1a8c7f08b4689ad1d3154a2e8cc6d624d4b13542c5f23e4e68b9162347324c8b54c6c1dd62a35682b331145178dab48126a11a429168cab4c58da94ce1533918a4e552a314694a46153317c8a948c247739fa96a31ce2f1b6490d28d17146a0ab409139b052aa50e68b95ab116251835696952c44a9632321c3b8c13196243a8e1a1524aa82a890260a62a38bb264eff (by decide +kernel))) 
(chk 8 5 3 2 5 17 0x014a648419bd622625492f4854ab520c52a42b9115464333b87f465165484c9dd0b3982ba2d06b104c9dd620eeb139890a94ce930459754d4e6b12e4c1a180b343589cd2717878a399cb8a3297ad49130439a0a3a87c8e660a2a3a926774fe8e24c918bac4a394354e2ec98d8484ce4856a60a944f4f641a161dc4cabe7320d26b11624fd5252882d0e2ec99380ce631de16a52c4435299bb251b06498cfe41a172704699d4a93094e0cae93c5d460d1a1a3635a167315a46c7f17d6218b1b2554a232ad2d438ac516931925289e319024582446131a94712c527205260be2b4c6f920456a24fe0812d65af985a8d0eff (by decide +kernel))))))))))))) (br 127 (br 99 (br 101 (br 130 (br 96 
(chk 6 3 2 2 5 12 0x0476aa86a9d170e25052f40d4e3aa748ba4e2331b1519aa5f0f11995c9d39a689b45ca74e46f8e9174e8504de1cd4ec522d3926c54d4f2796a9445d352549d869414b63ab1 (by decide +kernel)) 
(chk 8 4 3 3 6 17 0x01572b2572d4e52725b5312a6889553c0c4f6f2688a7d153d9496753e76237515045c87d469164eadca597695ac65a53cbca9f2d54c506be14158a4c9b2a49d5b85bd058b2b90858a9c5489f1cc1e61a8ea4d415892ad19389d9cc1c87a329488d1269d9089524287a2c41e42a6a5b5321e175a0d9d2d49c8b839412352d465273469a939588b4ed3d11a4d94ed127696c5c2e5352562e539a22156254a4e3610295a769a98aa7c6c8bc9c95c85461bd4b1534f11ad14d44ae82b0a025897654cb44d636bbc3e264a53549c8b89b68a9f1b29e53cbc9a92b2de82a8941546334d818b9464592547d2a43e94b28c408c26f25a909f6822bd4e8d9c8812149521e8e91a4ac5c1a54d4992d49d0290a9c1dd264a90e19c5946b4556a5 (by decide +kernel))) (br 85 (br 83 
(chk 8 3 2 3 6 15 0x0f9474952248b86b1bc4494b6387890c3d394657333a2a4a42352242a943590a9898af90917ca2ab18d86d4bd2120433a341cd2752974953350d2c6562c40673ba94c5216c644c6e3a9308d97a4e45e9614f476f6476973126b21182a3ce43b91a9ecbcb1a8f270812366a58ab32b87897a5293a2e6b4ac08d274b1b3bf61e97a2e45e4f31a084c69666a433524eaaa72a3a57414a51d23a4891ab18cc0c4092648962073238c66b25ec552858a428d254918a92f21f3b21f1b7c91313 (by decide +kernel)) 
(chk 8 5 2 3 4 17 0x046496a430f12db19470b1211e4b1b19472b10b1fe5e146ad959124bd2b52c0c429126282bcd64090a6311c2d2891aa0290902c55286d0fead42df3130d62c8da10c6d40d0b23a541358dbe5294ad2748894c55520eec1282504146823bc7582810fd2fac5294e824c83a5a82908a38a92c686fd878519ccc443a2654a2458a3af94693d24e9ca56a1c2d130874da7a44923151278e8ce46c84226a1a7b394489d48844ce45d46c3d4a29490a1e6b1fa0dafd46a721acf331044abe83154ab44499352c5313e435a8ca5a4c969271b052b15fa8dcaee651cab95e60c55510529133d6898327073488bf33479106b1469125292a5a452a62a93351517f9ec9da24f48e94b75305270f11d4a4a528eeb1911b2bcd6475a23e423b05274ba1853f2e6b059a0a3253d41466621bd8aa5d1e0650c49a577720690926c13e62717 (by decide +kernel))) (br 95 
(chk 8 3 2 2 6 17 0x04d50b45d43469829123622e71115388f28ba1a16ad2c68d8b1ceca350e5aa90a790a5eaaa5a5264e8391926a8ca2ec6585454c48bc1d194548ac9d0622eafe0c236aa8bc1d4f2a68cc549abe6360c14aabc48a1c8b92752cf6969170f6af4b62a2352d7c91683a1a1646c41a9643be41fb414650ec11354648d8ba4ea7818a1a169125245a54a722e4894e45a16c111643be45391707899513f535135475828a9f34321aa1af71321e9691b4b62a43d154b48325a7d46df2455274b60e2747d60ceca193b4852d45e0e60d7c4b4e27e9190fa41923454681e683071167b4283daec834a89ed05174eca48d88525471609f28749ac449d1d4b50b5689ac8454ca3a7c64a79271b49d0b08b46e9f4324f412329aa369391b49e8651c5e621c50b45c8192144d1b9a88da2d17a1a16ad26df225b134851b45e0ed5 (by decide +kernel)) (br 135 (br 65 
(chk 7 4 2 2 4 15 0x00d6b71525699a5ba4420717549725787d4d4d1668ad11753e362371796aa4af90921458b93ca7c9b1169d0b78b8fa4d93a9313e2a48d3aa5449c854f81d5fa54a4e9ea7e8646896dccb9cac3aa2f4312d45e762967d346860f24893b1781cc4f60accc6ea57a7e968eb4340e2a3441eae29aa5b434ec932629ac0df2b1 (by decide +kernel)) 
(chk 8 3 3 2 5 15 0x01f5432b44985b4ae0625433a4c0c519a6c0d21a084b53da0cee2612b0b24e8629ac5a7836c649a92b466bafd26d162372117633b1498c0c49a7a989f3438ba9415a97c0d3b4f856a949127c852ed1629526d50ae22e3e8eea5304f94989894a3ea4c2aa454e57895a4cbcced1622ceab115e1accd1e49553c8b15f170eea7ac44593654b46862873b0571dca27d16e4ed622c48aa9a8ba1d045898a408792a40be36b128a9c276824a9d4294f9b0853cc57f8d8b19582a53ef9294952b68cac24aac6e656ccd464792545c8fa4aac687174993b15e45d0c54916578a949c5cd119a1ad523ca9cc62a47712f2569a2d74f49d438ba7c9d23a4bc955288ccc46292a54963518b93aa726e0622caf15595a6a28268a94d52c67e4852f7c9414b5218acee268d (by decide +kernel))) 
(chk 8 4 3 2 6 13 0x015e61205310892b4c24095ea5276438beb122625651a266faa8fd98915a189321caac4d4328e9e8b0c54992a519128986b1e5410d66286f94c4c9340d4a4ed62a726a9690295895b35135b8a595b4340c912568e947274b54a0fda1a950358896ac66214ac52e681cc6431705121c8d5895e0f721112a3274af09fd850390adc4ed431773f3dac62e24246ab4952045688d6693648adc4ec8d2562a8bac51683 (by decide +kernel)))))) (br 95 (br 85 (br 96 
(chk 7 5 3 2 5 13 0x04d8e29d21452e2e275a3430ee3793618a9aa0a4d94d2142a2b3311649a8c1ac1d9154769f3324cde275a20e72706b4893639a149d1dc42a4c4d5194e84e8153c0c34485439161a287071ac9fa8b4e88b0e6855383993aa113a711dd261f234a5b3525ea0c65222747929c912153622a3aa2d47130be99a365189d20434a15154585090f505f240a75a30b (by decide +kernel)) 
(chk 8 4 2 2 5 15 0x1494f5174d453c748c91699894d2e2f152864d98a45ca7419ec9aa4e18a9abe43143e5228d53dcc22ca394d278bd0c554b13269290a6b338d9332751f0c9539f246a2b2f0be4d5f28ac6d1750e064cd154b53946c17c508f27708a90e668da1a2e161623aa849524453a428d12f46e6a47d17a1a16f989ab425b178d88b8584ce37172348b08ecce369c917312f81533325636859bd43081246168b3d93920ca192189a2d1746df2a322a25498d04a127298b46861c546455310d18aa62830858aa4c50a8e3650c68c6c2854e3a9a2a196331818b150626fd (by decide +kernel))) (br 88 
(chk 7 3 2 3 6 13 0x035ced291f4948fa42c744560e276369684a8e3073f6529f1aa8dc3c8713199a264648d22e93ab49991d4294f5691b313e63610d25527331423ec4d5f26727226a914994899a1a8e9ed2689c2e0e131a9a2e94a6b1b25c9ac4dfabb22644d1da1887a3a9710e8bb05fa4cd1d25daa2148eb04f98d88cc6c973e57703 (by decide +kernel)) (br 73 
(chk 6 3 2 2 4 13 0x03047b236a31f226286a029ca3b33858a18c190a3b331b4f981a82266a32e30b26c8dbe4a1cec9dc1e2613691255763e43e53b89a8d4ed5 (by decide +kernel)) (br 129 
(chk 6 3 3 4 5 13 0x0282a326c45e6211d3594e4fc6c2634145d1af925d462843ca5dfa46d0b10a9b6087c9e43cb04a494f1b56b24284811428eda50b122408fa4aa16c126af95188ea1b51484c11434127d36d5 (by decide +kernel)) (br 137 
(chk 7 3 2 1 5 11 0x1333f4950fac1152850c660915458de2830747cc1a984e523153061a5051b7ca8c519fa4392e7c83ad260ebb20e50c20e8d96bf5471708d53942909827c87d3e50e26b2111942d02c151829e768ba348712146c1d76d5 (by decide +kernel)) 
(chk 8 5 2 3 5 16 0x02555b5b55293aa20a32aaa62f0713e26aa743521468629ec4b4613da5c8b22e86a352756848a0298c7d1d11b1748546235214d8988a67126d2a19262c5d2715b2183b543153e9a9924ccf945ca72e2234d29c88d539164a936d54193914925522808c521517256627b2044750299b048ba86f900b51a409ac304a141e0a9891b535388faaa989ed0730441ea260a87499981fcedf22357b53ca7a669e902a129f3149d438bb2448a0225a7545e62409824cc98a0b17649317ca7d471b018cfb073548b21e661c4a90634584b55d3ec1cc143666c911d99b553629280d048d1224692a4751f19a277438a9fb5d4a5164ed2d4a50d2544e55d3892b4399b2499b55470b (by decide +kernel))))))) (br 131 (br 130 (br 97 
(chk 8 3 3 2 5 16 0x02db3f55d4f08ba84a74e682227395154954841abea15b9362149ca925bcacaaa5092ab2cfd491424ace51b5f12e20d4557d42505494e572b704194260e0ebe9b90cac47441aed1a27d5254d492931d95842d145c976215611c5433f9485d94eafd165a2dd519e8a1051542a79092d4a8a7085ada849528d535f08350add519c8bda14831526091c23b2140471284c12552dafce5371b0cdaa92e142538d28325d769c85c9bc5361a4aa3e80945256a29ca0c5d8ee51a72bda846a951405393d9429754955284596a32147d3f242509830d2024a895436a29ca0d3733 (by decide +kernel)) 
(chk 8 3 2 2 4 15 0x014ea90e2509524297293ac49f29450adc9b314049adca3509367da0815f33a15625bc85a228d4e45a720835b96252a84c50d541a9c50962d127d398d85149541a849f2949729c4fca352992216a26aa6c52d1a4d8c924c8d2c50650aa4ad91a2832b2a858c352135455a8c9c46a4249952202489ed294854a50b1666bb133428a5c5d3b4fd1b22d6e285530fa46926a929445d1b50add465445dace50a2c3ea9d1b07d519824bcd5aa943334d84891a9496ea31333e94a5ba6d8b13 (by decide +kernel))) (br 100 (br 77 
(chk 7 3 2 2 5 12 0x0969e55313f96a531349c952ec15b791d62a20e52549822c28d868a8c7d274a41e52f0b46c4ee5a4ae529cc4cfb3326620c6728d762049114a46de4469524092a7d4a626a713f9493f4a6264fe36a984ad434351a42a8c4694a3e9e41d438ca50d96a552e1e50611b2d25b1b4ac4ae5a28c858da1a954f6bec3 (by decide +kernel)) 
(chk 8 4 3 2 5 15 0x06f50d1709dcb62e99a84285fa285524aa9c263154a543c18418c14ae0d4299891069c3a347b22434a042a51a938f69553c6c4a84a97c96c055a08d21495404de6b038cbcc12550137a86670b0831b495a093e3192d46c0a64aa0c9796c4e2e20c9749e6616c832357328c0c68d41c6c319299381428d96d2d533304b20d1b1353aec27f2d4a5762265da348520c972029c9528992a518954b87128d772d9587144c971124692e89a5e1d67f2d03ac4d319fc541d41c4ea409829727e5a958583898233a7c6f1dc9712a96a0e660dea312aafa0e362ed2f12a9e94612b1746879334a917b4bc5c25eb6a0ca4837ecad5323e8b87b1bc8354ccc418a996c8345d315251a4495f4ac6d4ec3 (by decide +kernel))) (br 97 
(chk 8 5 3 3 5 17 0x09faecb7027d2a669be7e5153f5ce5e8087589c2d1b21a5d955404df3322ea69521d54d23aa937cac9b50c29ca35c4471aa95306562732b8d8b940686484a31e5375f04692a5897e565da1613a4aa7c8d2c6868684fedf1d354146754aa021413acfe270b13e8b0f93887d5b9fabb5085552b44ea2bb256fd2a54e27e97e0c4e57b2433fc1cac4ae9a94ccd430a31c4ea94c4d3697152589724a88d1b5152a4cd4e42de8254a7a50555af95f9fa7266a9b2b117a7a7f132274313f3e50d45e8b332554283 (by decide +kernel)) 
(chk 8 4 3 2 6 15 0x05bd04b9113959f2555014ae66a111385a4e08389d04f9277175b867cec9322c1d4968b9171b0be67c2d624744ec93a0a948bac52915a5c9421fb1327d493e92a1131f55b554052b99c2d2ea315a2e62e45a163166622ead08b56a94b1898b72529fa771327c586262549da8c9327c51a3656256434113e52ccc2832b4cd064a94a295720909f51ab72e24a92eb129627171fa389264b8b141a2d4244ca11ccd520c9f53aec18293484ad5855714a7ecfca5a2cd5898909f2a53549f998a6a767ca53330954cd4a294b745c2c8e95a5188b5bc4d2e9b (by decide +kernel))))) (br 83 (br 81 (br 130 
(chk 7 2 2 2 4 11 0x02a51f12abb242808e2c309b465274353f4ab242f74f8dac432656136b4c7c9ca7e97cad868185765a326733f898c93ca5c4653995936187394ce2693a06cf24e28493c7c4da4f2d1926192689c352a1026f4e98ac1 (by decide +kernel)) 
(chk 8 3 2 3 5 14 0x0224832051308946c8144d1a44d07190862365a9708d568a107d9c8836aa524e63b1989b3c1c9155da3a25b4d45c6323244a044ac6b33a34bb3e54223450aec2ec043e91d2352995a07194bb0c9589789895c0c96a3b1312989cbcd58c8a120d178dac43782352e6f11a7b95846a2e31c7c469123c933948235fa974c4898bcad8647d3949c4652a93b04a5a569d89794cbd178188108d4d94b7eb3ca89528c84091b75969062a446cb51f7e9ab3b08d2850d4ed1f7ea67172a32906f9dcbe261ec5f224234651fa6d1704aa3489388f223e3f18cf65b1fa8c9731ecc10a14acaebe45e4e319bc4ae2e3da0e36c9 (by decide +kernel))) (br 106 
(chk 8 3 2 3 6 16 0x03250f0c641c6c25d5a1c49146b3420c66c652b4692e99c846493639a3646a544a88cd4d334ae7e47d2f05051414f61215498250c16b620a414c946a6a7b8fa5e1926b19227e0a41c7d363244b992951175069a9ca0286b342393612e46d34f63f59b7f11a6792a9ea3b6b12d136cfb5a33211674d942485528cc141aca98792182cbe5625b2113a3e880a263e13e9ac652d50b340da7d47d92309428ba1e950469f51f3d98254943058db0c5ed2f95a9626b4b142cd4148d8d8409224491a54b24834d82964282c6d7713 (by decide +kernel)) (br 86 
(chk 8 4 2 2 5 13 0x021ea511f4ee5ec90fd3ca368d1929513566a629091a58c8d58897a6cc54d4b12149ab35219987b254cd08fe16828c91b2112a46ac460866d554552e3e64d1fb7a4f2f058e6c8d8ca2f1b81aac25b2f46c86a5a9ca3efd08d8dc643e497b491ac5558959ac97a56794b51b035d64fd3e6d62e236a028ca5a779793947636ab15633c728d4dc4c4645d8d88d4a93340cf289890a944b636f9025637211e4d248a34464898dc4d56bb (by decide +kernel)) (br 96 (br 137 
(chk 7 4 2 2 5 12 0x026c26d4b2f21e9c89b97a5ca122c40c9b52a4c528a550c6ca085447e6bb599928287a14529de5e26b050a5a5a2b2d8d92f25f41476324752d4bd8a20433a94897eaac52a5a216367e92a3eac40f27d039a065a95435362051624556c9 (by decide +kernel)) 
(chk 8 3 2 2 5 13 0x04053943c6323a8a9392a21cb249f8fa1e9b0f62970f4a842a6d19828c933d212ac4da33051fe722ad1d04da95052169a55c3e5e2ad17126a125e589f49d255fb2b07b82a2e319fa1927b19c5347d3dcae321ec91484952c52f28293a3a2967218b2b97c15263240d72b47d3a810a50ee9d33a4e5a5271ed3e8504294b2b33a4c42a2493a32915584ad572f052cae1e488854f9e42ac9f4286d1e54a4892f4ec143eb2425d4a24e9d8fd0564a5537031054f89f13e429f2a104ec65422863f05618618f5032564565a8ca4f2f2321e65a81c840da85232c5a69279692f4b5274cd398ec15562631d4b4951f56207f4ab0cab22d931b (by decide +kernel))) 
(chk 8 4 3 2 6 17 0x0469f24da6ac309346a94468bab12560f3311ad134693613ef962aac1621748350cfd1f619562acc311655a2e49a343c93e9b52c141b5268294d52962224a527c8a94aa11627d1633161c6433992284951e4cd25c8306b3d8f2c99493125c4bc74a12955687897504cd43d7f8b8c30d120d1d2851a19d021ee3eab1025082ad4d2865e4ac3d193392b4653ea511722e938792e4184bcad56b113929b2b45d1a1ed2e558a54db26064650f14240a5a9492f4b63a8aaac2acf68a84fc5606b108552d8627e06a513f4551a1b5425594a449164db263603dcad8655a3433a5606d8ca24974551acd07161a544b6d68d881a84891852aa55d9172b68a8972263aab2768b88b55b24559761933b18a8f92b234954d542ab45ccea5042a5d56b109b4b541b5b3e26fd (by decide +kernel)))))) (br 77 (br 104 
(chk 7 3 2 3 5 15 0x06d2428d2264aa4e8abf4226814ea421133b8d2674854ac1052850a9481234ab8ece44692e50cbe262277f12f239ae56135529029d4344d4f25044394aa110248aac7989c75824aca12569c92b50d3f9aa3452d2f559724f98633c46942b789c75fa2ac8130489c7421626f91358993b468b75592aa58dc3c5291340c81d344fc6d6e0a0cac39c4d4b1d2150d2558305 (by decide +kernel)) (br 85 
(chk 7 4 4 2 5 13 0x02429894a5093c792249504351a71474815053a5494a067528be389ac79508a92946d20d2afd06d408691b4fe3c89086b9c9131d1f30d4283e4fe38903131ec0d29ada48189a5e6b4e8529fd331e44fa1a8fa160ac1 (by decide +kernel)) (br 97 (br 130 
(chk 7 3 2 2 4 12 0x00e250aa42953f9686d27490a5a50a96564ad2f81adc2853f9ca5e52c974fd2d12e50c352f9592f8fa8c27d4a8094214228501529073989a3f1b05ec8ea5214f24b93a1b49d508a5a949d2559110a4a9263f8db398991d23a96a669f8f85ca1425ca29d10a6d2561ac1 (by decide +kernel)) (br 135 
(chk 6 2 2 1 5 12 0x01e51325459d3d95828ae53d4c4f214a4193c338e275898a54a99efd01e91c293014d52ba6cbc678da95484b98d60faa11e59f1352b0425632626cb91cd6b7 (by decide +kernel)) 
(chk 8 3 3 2 5 16 0x090a166b297130a6a3a6d29a671c52935bf427b54404f93e912c102d9f4ea33d0233d1546a8c1d47a5d9e43aa02b9a5e5b828ca54a96e3c9d6861aa754351f2ee6613952c0460875225471d435219581f5524e54a5091aa314a3189eb7202c189a5c224935b93e3c89f1e4fd2151d408969fb1323a7925b215287ea0642a42a515f9c99caf8679584a6cf498986b4aaec526e69f085a5a2644d6e2848151c751a1419ca42a514a8d2a451a862947d236271d23a52a2a909ab0108d51a2644dfa47daabb4bc6499a52182a5234851c43a95301978891ec8d214408813053195d245251f2ec67469c42668dd354a3ac054616c9c87d2249796852d250d3adc425d6e8d8fa5290b298985291b1d46c9e92b47d475f1d51305952ca4f225aa31d45186a9d5523d9c48520452b052ac9067bf4d5898f2152d52151b4a96e83 (by decide +kernel)))) (br 69 
(chk 8 4 2 2 6 16 0x10f414534cf0f32f12e8715e5290e95a192b12e8a9fa12e534384fab45690afd3c814c672ba94872352b43a0c2c23a82a5633a1ea56083326a972352d43c47ee294a760c23597d1f4ba1ec95688d25c43c43469823252e874156e15b2d1d50f414358416aea5a5e56cb63eb712e8790e79ae84852d416834b6ac4c8996e830673249f97a8a3252a14d829590d25cf90ea9592b96a4287a944acb2568ce8785155a3ea1d0543592c1899761772b44c89a3a43b25056accc0ee948e22fb24a147e9623e5de66c91026aa843248da096e2616e0a2dd0541a8c4fa0a42c56aee1f1b (by decide +kernel)) (br 153 
(chk 8 4 2 2 5 14 0x010b406868f941404832851f1430d89ab4a1abe9ec6c1e55a86b044ad1f0f94194a4ba7e80c4d5a47d1d42d2b21b13255822553d8d9f444d5f528a5226cf5187b33c97285aa14a42a72be9431d4349f60c1467890a84899139790e8db2483226cf27d5a1f297151286268fa36c960cb4235315299214aa93e87912a6140ca5cac529611d59e324a1b3cc3135695927cc94bc9ca3a7d115af97997ab24ac0c14b4da5cac22a95a94fa19e878ec4c89c15830f (by decide +kernel)) 
(chk 8 4 2 3 5 19 0x042c1e4ee51c0c6083fab464b0446c0cf251d0c0cea51d43aa05213e494a0a678d6909f243a34298e6975b8cf3e4a516c97518b724236a844ad3b50e5a970756792b4bd2d4851a1d5534ed4b0f242f9568338ad4b87987a3aa53e4816085295e43dc4238c14b4b3490975ba04f96483f5213c944a14e51d2044be328eb25056ac4c2872f85a0a17550c3c858e6978984b539a1c2c25d4a7c99313569aa10b40a840ef2d85a5d47010fd5295e05952a5cc960a546a86ac4c7927d21568ce3d850c4d6e33c679ab1340cf91ed4683 (by decide +kernel))))))) (br 65 (br 97 
(chk 7 3 2 3 5 13 0x05492a448ab1632b87915225358ca0aa114347cf68a912b902147b98a7f0f25219c6d146620a6511d52ea1162408a2b995857a84b9162459922e50a97454ab21e8ca5acf2369589bf44cc45d0d9e46c4bcac879131341552d511d5492b828b11b425b3d4492d4b91736cac10a6ba593f5d9291b52d8dc4c9fc1542464288d68a9623fa350525d72b7 (by decide +kernel)) (br 85 
(chk 7 3 2 3 6 14 0x16b52d2b14cad0891ccf9a0889a842c67cc4d3133ab60687d0c89a5644d8a50bf43252d448969166214d6282c6c519fa24e8cc6c98bf55a282ad11550bf4455431b89851cad8a6f07cc6c895188928dfa16325b338fc6c47c912850d0be7e92a8d8a8104ce2fd0cb71fdf31356a2c43d054699a43ccf21e46be4a0a3b1589833a2b4110318b13a0cadfad1 (by decide +kernel)) 
(chk 8 5 3 2 5 17 0x105028cad62fd3548badc46a2e3a82ea847d4ad3147d6221e45898cada24550f4b49750ac4668fa468c6c97e819c5339a3644c899d42834d95a268dc148d2c4faa12721d6361528d25e5629a4bcae0ad122d6e24e7d4ccfd0698e91a4b4875351b8b88d45adc4a92e4553145889d25213e4954cd178dac55a244122b7484c52a495878b18c91a465338f9354752d504a92551989ab5aabb18a9c9052534b18abf92a569f5334e42b4fa9d8181f54280cb44146f1d58ad50509f46f1c59e6496f3925afd112989392dd9f03958a9a2f194ee860de751920bf1744a851941446662829628a90527e671f8d88f96e4ab25194151622c64a733b07ea867521c45a859222d6f150fd8b8a13ea5c64a32cb93ba19194d53304aa3440a1ab73ea673916f9dd0d42cf26622f4356be626a3 (by decide +kernel)))) (br 143 (br 85 
(chk 7 3 2 2 5 13 0x04cd0305692a29d06864d4b17ec4c609454d48d42d5a7e8b13e5191fc8d42cfd282989fa12e75899138d897a6a46c4e66ad3ba2c02065a4f17e726b1dd4622a36cc4a57e838a149d3f582c32867eb1446e2626a90a9582157579169091b1340c28491224c589b06824a9fad1 (by decide +kernel)) 
(chk 8 4 2 2 5 17 0x015a4aa2f0346cd11aa64ccc4ba0a64c4c42d2e8b85b25e0a64840e2e3ea1625b171f6269707cb3cb13e8572d889adc631e4b142d2ea10978bae4d612ec144d1b0872dd5f5092e4a9f4eea31625288718d332dc9735885a8482858bf51b42c8133d422b42f96e4a9ad1b4b51a2c4692e6093e12a2beb7449dc4c4cf11a893e4c10e280a264a9022b96cd617c1aa5564cea898beafa242fa54eea310b4565a828354ea589fb2d304ee9714b0ef1b42877113a5ac5464b88d91d0b44d0560a2c16cb73f479112c1b9a7d42116c12dc8aa8c147013ba5c4f93a13eb74688d12b52c04ee8dc6460852a34975b8778dc1572c3 (by decide +kernel))) (br 137 (br 86 
(chk 8 3 3 3 6 14 0x00791f6825dc5f998359f59e464504bec90d68590b64a944ce16f92c20afa09ae7223ac97eb3cde14a3e9d5171fa8ea5a46b3c8ba660df41858fa5f0529626b379dd2ea31168b8892a5173783fa94b714a5b97ccf16e294b1378cf2fc65424b422d4a4691d5045f96ce52e27643c6e1ebb04e98e82338fe1dd0b1fd199798a144674b5fa2863614439b048925c3aa6af929452a34b725a454a54b666224792c48aa8459a0c2c7f0c67e8fe64a1a23b4346c7f3f562216411fdf21cc90c54f925d1a5f458628b12350d7e97c141aea8a67306060871cc8b234bf4199d0e2eab (by decide +kernel)) (br 98 
(chk 6 2 2 3 5 10 0x00a0a35aa7ea94a114a9703eb04d51bd4a85a4c5b85f45c35a52a54b82fa5c2dcd68d4a63225c8da5e37a94d582a8c4ce3a304d14b686978938d8972045f295faab (by decide +kernel)) (br 104 
(chk 7 3 2 1 6 11 0x023b434552f4ac484895283ba4235a35427eadc55d398e8f90fe7ea66409dd3a44b041fa7517c7ea5d1b2dd860e24094b3526a588225829d8ebf467833a5e8da349735add5615645adc45c6d770f02ac6b5b926a58d92e14ab74d58305 (by decide +kernel)) (br 80 
(chk 8 4 4 3 5 17 0x00ea4491b4b10b5287545c777e90b2056e9716254885d2d0f25d4f09e3b92ec35b835d04414710eab735a16c36084bcd61d6167d25a3bb0dfa30e36182549ad1b998fd8ba4c2a4c3998232634350ac324d0b1fd8210ac310d61c548930460c5dfa14c8d5baac7e9aa8c85f03598c8d52a0ad508bc650b52b0419e2efd6182149d3bb048d07f3391260a2afd55a2c5ba36354c92da6619246d2cab2ea4fd218ea665f8a9054cd0b089619265b12ac90d685aad822341de668d88d8eb25f24b5191563e88d6186fa787d4ec6f2fa6739033ce51755d0d9e2dcb10d66196e1d616999625f18649962774ba8c2359e7c92e558649d4ab3e4be11d0db2d3e8c4675b9160a23a9574f0fe4597e360ce5ba36a5454970fe9d852a2c895597dfabb (by decide +kernel)) 
(chk 6 4 2 1 5 12 0x010b18cd6a525d8245dfa9303ba0a4ba3586b70b7304829dc9761a2c9684cd0aa58daec528a914a772dd2ea3 (by decide +kernel)))))) 
(chk 7 4 3 3 5 13 0x014a549725b9414ce168da4c314de4a889204b75084e6666f22d92304a0c2d2ea31395184aab60642c38a16ad316660cd2c45891a7328c5894666ccd5b0b45aac4363a57c79234b78292e10b2391aa50e22f92afd064d0e9685093202a58c8957eb043695eb708e8769322d336094b44a8c7e99e4494660aac588e25489351a5d42c3 (by decide +kernel)))))))))) (br 103 (br 129 (br 83 (br 126 
(chk 8 4 2 2 6 17 0x0183489826d28cd11a2348c641845345721ac35a8268906ab32d2219d4156946196ad3452a8d18248835a44c1369132fc49a44836892a9919649906305562348f1f51f20cda304c30e48d4aa940f2ab10a8d46446a5cce4886741833b0c8520da221e5591e358f64bd048d4aac491a325182546b2c4ceab25d222ac9728c9d4193349c65cd4a8ac51987a0423eb72c52307d5bc3d1a4cc2de9699a6b0f5f9564795b47c6351423a695b93346afc972acce0cf1f53d3f25c47563192ac3443158c3c43d1a1f562bf41a2c3591240853e469387d94a45960c7234a4672041623dd6e324769e7d4cd1623481519613044fd4794a66b186852c747b2c48127299a2c45a8e3ec9 (by decide +kernel)) (br 101 
(chk 7 5 3 2 5 15 0x06724448ac48ea56c90879f48f4c6964154d2c6564a464d467e43646b713a247394fd1d15b553588b254792c48d224914849d9889ccad5348d3f2761a1825899d1f1910f4a90f4152b5294b5689111a4cab6c22b48128e674ad0f48c919233f9ccd448d198e992a0842aa35b8288595895c166a2ac8f2348ca449891ac92d44c91aadb090d2a31d2730543c188e64ca6b5b0ce87cae9a264b397e814ad4727 (by decide +kernel)) 
(chk 8 4 2 3 6 17 0x019718d16bf49c45a4e4ead44e4a6916951f5925754d528a5cad414fc8f1924591e52ce4a38e96221e414ba4c9f295294bf88999d5624516479462450f434bf2652a30cf94750a24d4b399a87b23c33a0a5f92b2fe9a8e962ab2562fd239c93a8ea8e4ec12960bf414ce8b2ad4b8f8a2a968ca3a8b2ae462466a56e1e56d1f28e4e2aa244c945d6e7622c2aeba87a4f052469da8d4b9589ec14464fa86a8e7e10a5a91a5b0834299c8f8ce2cf139d82e93a9aa82674154b95aac19e762328e9f4429070d4d6b6415359581f57e6752e3e8b08352c419ed0219c3ecac9147d16a39cadc1ecce4b8bf16333adc952324648d358a5add198983b90a468c6675f89d2452b3955852d199ca5546ad (by decide +kernel)))) (br 101 (br 147 
(chk 8 3 3 3 6 15 0x024687a62d145cb558a544192aa505a9245f3250e41a6456e426485aa760aa1856ad4c908d4ec16ceb703e9fa4f19d3a4a8c92b4688e65aa74914385549dc39828750d32bf1820a59ea447f1e4419829d2c4988d6956896b2429d304792fc954c8c1215211e4b12556aab21611db9a169cd053a16d3258cc1068a0cc142a949d82885255562958d484855849917695a3ab15a858ad6328f0c98b9565a9322d42d6cec12acbf544a1c5d02a3 (by decide +kernel)) (br 81 
(chk 6 3 2 3 5 10 0x022d194d4bf9164c69eb3c8c45d0c5a8c94087d2d54345a1c8c91e3f67a9f91d9a82528edfd17191768ed466222cc92b4b120405cb18ca7b3115b35a1c5d2b (by decide +kernel)) (br 85 
(chk 8 4 2 3 5 15 0x042a349512a90ad4a890b20e52909215466a53d6317eb1d9e46959e44cb044a531a18abac61644c2fd1b212af236884f1cd0d11c5b4ca7423e8e959410276871d2561f312825062729087a368f211414e531abc8d2b6883f68282a155728e958d698a4648d2b21e95ac4fe8d0e29d6199c50c8f3c89114b1d326a20b52649e33d0d3a0cea5a3c529334308e9d9a935466424d42d23a9c48d546870f0b1baa42a3c666226aa7a7b3159e471712948d2b4e4a56888f4c8479756a059a5c8487a52814c448d2b50cee40a653ab7 (by decide +kernel)) (br 86 
(chk 5 2 2 2 5 7 0x00795a8fa8745c91a868b8b52747d2650ebf1172fd220db3f4c889cfd6a07f264878ead53ab7 (by decide +kernel)) (br 82 
(chk 7 3 2 2 7 13 0x023a468eb1711a671dc0fa674a85704e95a347d21e8cbf5164c5214e53d4d44553146a6a8ccfd4744d0ebb1a22468ba56829dd4320a7d43d16139484b28b5a85a8fab122c45a2e3ec14458db2141adcab86745c612751a5b81633f45a0c9d2363244d4327f2b10e8342d6a8f (by decide +kernel)) 
(chk 8 3 3 3 6 15 0x0a1c3cc942caba8f1945c465763f5223251651cc98bca4948838bcd41768d8b94787c8419d7615c619dd1607d5dd5cfe08cd849ebf5769ae350f232872b0654691e6183aafc48d435fa34874585fa2c45a3e2e48c3ea6246c5c82a328f2324684c5353a922419dcaba86675fa2c22c775fa1d6213187a0aa0a2c26a98a332350c4c646a1d049aa6294c5d1647afd6e2dc466832310d8eaaa91ca40e28d8c963311415ba8e4191707721e96d1506522c487476634310543d1d5b91e1651a4190f395aa7445cc3216a194345afc1de6a8588ba1c3d624fd0f4ad2317f4310f0b11f175a8811b48f11a8982a96c534385b1fd0616d1f3f25295a869a91e8b08b5fa5691a1e90a756e99 (by decide +kernel))))))) (br 149 
(chk 8 3 2 3 5 18 0x048d4725cb112343d16a38909c48d23246d1d2e93ae4294ab2c51e26aab2740ce932ac8b8ca6aa13b8771395cc6420ab9254ef4342c286321c519a1d1d2e176529565a9628f93b041214baedaa4843066a94c4c8cd9e72058e73212c4cda0a3ca0a0e4e334558b9b2a534b232972c686ad12a4182d52a40a3c40a0c14a469aa95a0992ad93a8c4d45d44120c8f4fe7313a0a62274a0a524690699294d59096211336a0c812c47702cc148148c5b20cbb28cbe5894ab513d4d626589469950972434b111fa1a7286a0c55a3d162e54d524458cea6a0c41c84a59414194b132c5a2b7 (by decide +kernel)) (br 137 
(chk 8 3 3 2 6 15 0x117284d11425289723d5ac11179dafc3d982b523a9a9aa3f8bf7eb0c5a88b92e2791a3fa64b5a1935135466ba2bb358e843cad9c9dd6a6891e4cd0d8251c15b41a1c5d394644c84cd0e961324ed0e72089a09519cd0e671d47c8ca3dfaab23243c90c655a28f41305054fd5113f2555a60c66722b423e8243afc3dc3cc9465fabb23246a7e7e8bfbb9431194157664a54818b90ea31aa509a220b1743c3b902b520c82b44973d94627b4314319cee4191e8f85f23c775683697d429913a9dad42948da588d19e5290a3e9db45562d50f2ac4ed1fa0a849fb4576b7 (by decide +kernel)) (br 161 (br 81 
(chk 6 3 2 2 5 11 0x019c9d1e48b1ac4091655a3c2746496a712a24ea4e8ba0d020c6c12648d22a2d671067b7a0e168fadc135a49434b8e96b1745afc5aab45f8ab232af92ea5a8285afe7245c4bad55a95 (by decide +kernel)) 
(chk 8 3 3 2 6 21 0x0468d69710620cb72248d1ad2e9c96ab92844a53d5c88d20a7ea0cb1285165a9320c11acfd5cc74914e5a24aaac3060a11d1b52eb95b94b49860c14792c4951052c5722dd9a5292a8b2655610545a0cab2841e69643962c15aa3c9a9aa938d60674d63ac1234564e221656d4fa0c756926299c3cc9465fa47505435196aac421cc9aca164c91d45daaa12d423ab13042ea44814e88ea1e2891a82a728caaa94a74d123ab53889aa529ca3e86a757210c6a90ab12e50616a9cc2c5ac5c9cc7d0f23b0d4cadd165444e50d5c9928b34442a848ba829d02e4a86732499949a0d5c235064891e64c5d1611620d3a47c74950e24792ab168bf43987117c348ba3a9dd1617285a2d0ac10ce2dd174197b4744699b0d4e6924aa6556bf0f6358609ad7e19cc11825bafc3c8fe398bf47cda4aa64304ee47ad556ad (by decide +kernel))) (br 71 
(chk 8 3 3 2 5 13 0x046c84356429ac64b74a411aa5a0b4f9aa3223256c8676116fd948a6932c120e6317018e1aababa2e22c82a97572ae9e85ccc0b9569b41f47919ca6952d5761acd1056a469299558e620495518a9ab4b91c4952d4a32925c92aab16355a1683b9c9c6196a4582fc9d2d6da710ea48946265769512a5a93a52ae5822c4b90b94aaedaa11d2ec95589460cf572332745d56bf7e85ca5c62d055c85885e5c94b5741a2c50aed6e090afebb41a966d1dc465764c9415596a9512a5aae55b1f (by decide +kernel)) (br 95 (br 91 
(chk 7 3 2 2 5 13 0x01aa6d1174c6b6355299d96c8313b23f0b40a8c21481246ce41a3e077495cd1f20d3268aac2ad0b91931485299d82d8e65a96539a5858a5c91a5216aa0c8d299c9299da6a98a74a6a66b6164515315053a0d5335b14daa8a3265316492e2656a58a0c7e89d9cae63e8b (by decide +kernel)) 
(chk 8 4 2 3 5 17 0x02a2970c6a1cce952d4a1216c31cc3a902588a1204992c66a23e8e8c697859211768ea1e8ba1b3511d50c6491a670b6a861a3e86a349aa5299a7a4a5352164c93b31464e219c915c8fa47cb5c2c534aac5fa8b07104a8575733815d5c2711d4e99c9745bf52758a725aa0c61d2e8b9327ea4c0992549d418ea64c7c436e613a4accc8d264d18f8d667ab8c98b86f26441b448ca82959389d45d82ab04ca54ce106951b4991f52e046a55323799d0e1b4951c459d1f20e8250c9c771068f8779ca651755926ad23e1767d2645d993172720fa4c99d769dc9c4e4cf0b0bb46a5d2a0ce2352f394086b20c674e516a3 (by decide +kernel))) 
(chk 7 4 2 3 4 12 0x02e45597319162528a5559ac9c9395c9398c992fd2524e63283020d4b1730d72d52ea2ea8325cda20cb159e465a8992d44a5fb172541077f4c9753799d56ad2b6829395c83168babae5565a9925095a0db172d49914233aacb922d06b7093adaa5ce52a1765a917394195145d6e09741a555aa3 (by decide +kernel))))))))) (br 104 (br 126 (br 88 
(chk 8 3 2 2 6 14 0x0bc855aed3346cd4266bb9ac7c0f23fa6cfa5392a132852557e2ed134b83ad0c8f22d5650cbf43cbb042d0e1e10a8326c955dc8c85c9e6b410659874318733879568f90b9380ab99d17995f94e5b84a94e8b2bd970f918a0ccc8354cada6e4a9968395f235dcc426e1665a462164c936751c47923ce61362ca3f1323d2e1664e226a594e9bc3d3f22647a5d271233591ebb0b3d2e1e2468b5daa6999439fcc4278713989b5d85591c734bd451a07abf2345791679136235961169d2ed7e20ccb5764689d04879365dd44fb1d (by decide +kernel)) 
(chk 8 3 3 2 6 13 0x0578c33c89cd0e269d12342c22e6b57d0c8fa0a5420caf17e4aaae160979c937232831717f0f47d8623eab2fd765250f0b78792e48c951ad560fab3c8d335dd062699098b0e1e4592344d1f22c0cf0f4e91f45afd5643c9722c4fe868fc8d7242d2344c9708b55a656e2649510b48c8b5f8d624645cd63eab05054b8baac9b9ac4d768d04b936995785599cbb4fc7916e539568b1fc4fe26971169fa872317626693a2ebf2669cc4d5643d4e99468cb22c2b3394592e3fae4af1431431ac3d1711f39c9d7e1cd3925d1f89aad3b1d (by decide +kernel))) (br 131 
(chk 7 4 2 2 4 10 0x042c932842d616bb16e26e8ea849926f1312b235dc844352148c2148f50aed1a22d2b04aa2d7e5a85fc354295aee1733095abca70e693414bf20b23658418fe4692a4849595a844a9424cabc265064aac57727 (by decide +kernel)) (br 91 
(chk 8 3 3 3 6 17 0x05788ece64282a942728b87a4e8d020e2aa524d6a1fd05143486576348d3f9389da469fa569ca34ad8d2448fa5393f4c9368516252833c8d4e20c39a351d4ca2c959fc39a461e1dc730b241a2c0fb235aa1c9b2449957b2c20a27e872850541cdc0d643a3532cb136b147e46253211f4b5534b195aec8796a5088d08d8796acb285625582468ea6d170f5fc2c106a5559264d891cfcab4b89f95f39908a72bc7f2644fc8eb052e2c5372655e9b09bd0d8f3baac4d90655cae1e234a084ca842863b0f3e8a107f1ed430f469565ace57713 (by decide +kernel)) (br 101 (br 147 
(chk 8 3 2 2 5 16 0x0545614c41f62a98a7a29459d4b894c498a773d5b6c3411314ea1a9e89dac73d436c3350af91ca42bcab91c7487a1a48e3a9ece4b1855c8e7a59d314ee9648cab29c995fd3490a522c67a8ea9b05057ad482d8e9b2b08e91ee69b91da584a91c8b93a46a3a58d0537558a52c51d9185291a58d0458c761e06723d6aab2c41c4952248f55855a0d1d58d449b0ab8eb044a90e52a52af828475055591e23d624190e4d9cd7f43 (by decide +kernel)) 
(chk 8 3 2 3 5 18 0x04a8951fc8992a9b5896abb09ca0b3522e4695abc2824698213a59d32609dd4798842d625c97e5596b5d9bd0c2fca52d686234b589ce63a2ce9b9359cc4e42106634fca1a2c2d9362349b45845d9e7e07b4b5789b2ac4dd9c8d9c9de464865614b91cd52b2629a93526aa0abe9642d0e2e091469ac91a770d247310469acb54ae262bc8b91ce54f0f2528e8588b198a3b0f2ac2c4fe8ead4a5a1858abcbf131ae899294918ec3e1715 (by decide +kernel))) 
(chk 7 3 2 2 4 13 0x00a58ecd49b266242a5cd54391a0a14399a569b87b0c0a58edb53623e1fc9b50a750d9a8578274ef1d879352fe66ab11da585793a52aa31d878acc75055dd4799a6e87130f94154d5092a3ea3abb16b5397e0da47a54a69f51d5dc9c4d88744e3a9897e08b50cdc872d4bf4ae6626ebf4ae1e26cab2fe4f0b (by decide +kernel)))))) (br 69 (br 133 
(chk 8 3 2 2 4 16 0x050d0d372ec41c83519764b96ea99071ad5350ec620e60d2cbb25eaf1f4cc3048d50a9e2ed7f150b71374396c3c25d7655907272649762ee0f2d50827f433f50758a724aa0c5890e83942bb4741dc9528ebac94d92354d375f94348c58992609aa4a6722c63b371392e4a1354c12ec519623bc766e9b17566652a2858afc66a849b5d8b78a19b92b299cc1e670d0b13052e4fcb95b9465655d9b820d776328e0e18258cdc26ecd50c1e662561f2b (by decide +kernel)) (br 153 
(chk 8 3 2 2 5 14 0x02fca719a436720aa86a8415542bf5dc1cab28c8ea728786f15c875d89cc35aa18247aec5dafe0e25b1d43c2b97e43aec1d52e2569721d76d513941a56234588ae43c34f94ad7707a8816475254de5751a6c146bda1abfa782ed234db063e30460c3cab414415833928e5735067388ee2950610d45eb6838388f20a38b0438a6f072c5724e547475175f90521a4aa5cbf4d85fa54c187d0c47d5687a46a184dcc3bdac4a32ac9ac7c2c6822b6b12e6b251d0d7e538526aac3162468b15f93755536bb26f3926e53c3c264895db261afd (by decide +kernel)) (br 149 
(chk 8 3 2 2 5 15 0x011a4bb0cb92dc3096ecb29c182589971929d234a96e30ccb8b92383d2c2c48f6a9192c523658974d96e1425bd8d2383aec16b6352d371767f838528a557b2ca728d6e48c970a0a36464b9874b4d85b953a5ce633211494b632a8865987192332d9c830e8f19a68b75351d25e873f0bb2c5064dd6326e4ecd44df07192c59632cd5538a74d85d0a7295965dc146b1235da0a9b2c56e4342944c93a52b0caf65943172ac27e831fd1958956b725e870f (by decide +kernel)) (br 161 
(chk 8 4 3 4 5 16 0x010f25cc347556182589fa61c3e2e9f93723137192a34e51dab94d0a364dac64c8d1d9f8812342ba9b3a986b107730ebaaf186b51924c882b787848c8dab957404c12555f151150e27ea6a4688d41ac52a2c4832d45aa34b74c9265acb5d75314e8b73f4794649552c3c18d91a96c94062a22b234c498cf51d0b730e6e43646b14d61f3f8b9150af37297170a5c566f3f16e4d88326c954549aa8f2d58c3df2cb (by decide +kernel)) 
(chk 8 4 3 4 5 17 0x00b796a530d02dd775328cfd96c5c8bcd44c65a16b574fe1b1904d94a4cd5c9fa6e21b7faba0c8ad8c935d92d5184ec650d9cc845294e4b47f3f5152dec70f16e6a94e14f9aaed96988ab136bb29335868b932ca71374a6af0d0cb306af198a8147014757e5d96ed5046a1a4c983375da6ca7083225762c6bb17641499aaa63579a851a035511a98a1abb2834b27632cb9082dd773716190a1a10d5dc851d55632cb10d8aa6aa79f858a962749b428a55d94ecb13b86a96aaa6a5e555474525970d5eeb6b78796729c359125c94f7b2baa08a766c642bacb2fe33359c855b244f6520fd7e9b88c92aa5a94af65aec5e5933f196adc3c9b95e9f855ccb26d62bb28cc34fe524a66287c35fa21a24c99434a5a6e42bb5ec32c9b0aba2eb186afd7651a72a5bf60f23 (by decide +kernel)))))) (br 59 (br 153 
(chk 7 3 2 2 5 13 0x0af07d4b95e25d8225df34326afd41c9a84ca5d0d2ea3393a9ac5e865089b05695f1738937436085699257a3b177e8fd4e646ab12e214435574b98e6a2147d25536137474e51d2bdfa1433da84fd83b0c57a720e258a5d5619255a6dfa5f9863e4952644aa6e0f0b (by decide +kernel)) (br 135 
(chk 8 5 2 2 5 16 0x0b73f53913214e469629d39afc9ca8658cac4c94e5a9358692a132ad3045abe6867ec4c1274d4d6c61f5470b7546428e8b3ce66af923a9ea5a25b5d9f93995a6b0d898988e657a642debe4cdac0feb74c92a1f4951823ca65264c52d2549955be424d6bb39624acac22a9518491275351024aa0d5e464af099244825293b310a52655f353989d26a569ccc12952717a1835c84236be5ba869ac345795729b4b9aa7e283932968aabe862bdfb1791b2c5047d0fa4a84ab2d4e305354cce4fd21a95ade2632c7d02754e5b658735baaf0d918f913f659938692a578e699a1a6c4d89597e39d0c2fe86cb272264b7a1a6df30b (by decide +kernel)) 
(chk 8 3 2 3 6 17 0x01827b53ce4fd136475434643da874b0b1daca59fc86562543d890d2e56631c47f27e4aa6d82435fac322e7c8f948d827eaac6195a2b6970b035d8e56a58bfcad4b5384354396a84449024cb04f62360e21ad5456167e8299f418cc32347320e5a4ac5c1294e4ad96ad5194152a0a7409632d48d3a216c92343ac55330d2162732b96be48c9324688692a8cad6262dc9d2648d4e64721659174552117416a8bcb4e68a9329ca34a521a9d0a64c982a10c14362eb909e908e62d46f9c93238a2a95091c5d1365bf5561f485a26f90862acc939a643e626576464a906a5a9d36af (by decide +kernel)))) (br 124 (br 101 
(chk 7 4 2 3 5 13 0x056c4c44c89a3aa32bc42d451a23d6eb515eabaac4e67e5897626f0b948bb90a968e8a5cacb78bcb49f8af5b8954fc9b96248a832d85c545953d5466e5867e09326cb367a38c916eb52448d8e817e58b0e6f2d85a764e56b22641962b70b54d4c32c6ce4e4b657a9e562de2f0f1264dd3630d5656cab26c991fcb15ba5625425662738b85ac748a9869b8b59fa968ecb54743 (by decide +kernel)) (br 97 
(chk 6 3 3 3 6 12 0x01379aa17130671c51751a3c40616388da971373191385a0c25a97518975884ea5d569b025d132751da5ce546bf12b07b4a91e4093ac13184bcb5469f8255829728d36a7085a8666216a15d95f07 (by decide +kernel)) 
(chk 8 4 2 3 5 16 0x052d3f45ca0c553310750d1a29d6eb50a1a3666c913990a869aafc0dac199883ccd922647d25d7e1338693a3ea3ac113253adc99d0e1e9b0a12b5672553243d6a4ad4e59e862b62eab095a0c4bccd131cd5a5f842a041f56e23d1f60a274112d5895652d1360ccc29a2e879438fa8aa05063189fa051eb513f4ad1fa088323d6a1ad2b44c478bf331f446ad4c6ad0992d4839693920c2549d9ca64808c6b593afd4615a49e0ec927439946c12b2509928789ca8c975f9f412a93d4d2b4fd46578e620c7387a6412e5692a51cdd2721d825885195e96b260f334dc2c509179989ca8c16aad26493a8e726aa0c5596a2d48d4a84a97d428f9582de1e4056a4a8b72d5433989899a3c93a4c98a0295020caf4aa65179684acad6aa18388321c6320f1345d7e11e6d17e4aa6411a95326726a90e478c983ccd36bb (by decide +kernel)))) (br 139 (br 93 
(chk 8 5 2 2 6 13 0x04ccc92c4990ea4c9628f44c1630d235063d91e16220c9946c8c8991396c652743d5a1c4830f66346451d44adc9d7ed50e2588a323cb18c85fa8e6a4b64e2a74d43e5614993a6a6727e93a0c2cf274d4ce932be4626e57a34bf0b1184af46cb626cb12dc38389633344d7e1473323d3b9b8a324caf23e9625a30656a13fc1c5886b32e822c51f2bc58a96a8a26838ca1e2946b1ec8d23c41a824651ead4b91950513163a8a3248ae556282a5933352964ccb5190b1a8805562468d24ca3d5ba0a53331679689360c8d7efd (by decide +kernel)) 
(chk 8 4 3 2 5 16 0x01468312da6afcc13f43f61e4ba9cba85891a51ab50f7e95e95101a59aa9aa32a18c97e9191fd0715b433f52a4cc12a60d465b07958ad474af232a08a34a95e64a3afd55c4c52c4de9733a3855e6b23456020aba1a6f338788525a8f50c11ea72952e5195e21ea1a1b5499c1e56c3147324b50c1b0afee632501a192b4fd35085648c159ca795c9d2110afd5192316ea69072b51c534404e651d0ece53967918d641c9ca188d28d92fd4855e4acc98b624ea75793a59dfb2306b9aa56c313a931cc0beab468398c2832fc7d48839c15190e7352153a4c9354fcc126527438795b20ca0a33730994795641d0c6a91550efe11b1513b50d4b23e924c90727648569832795a8c295264191a24c2c4992948d988b1296a29ad0ca739c3c24f4352e8e29c1ad314dce7438783ea874b1072795abd2acb (by decide +kernel))) (br 144 (br 74 
(chk 8 4 3 3 5 14 0x13717ea32bc16793a6abf0af374caec296bf14f2343e6a14247a9e325a826d4ea343c2fd0f9aaedab1313f2ee6e538b526a53a8c3f9365db5626c317615ebb9c8bf273059a8af354c19385698d5651c5ee3e8698282ce5373317625cbba884fd9ac32ee3229c974da4e0979fb0cbb2bca0a7e15f4b4fd865585acdd771910d4ccae4ccc328d2e539829b1325ac9e732b157338506ae53a34a55684a5414547346ab4835789aafca09195893282ad5762821650d9b94f1315e29e6a5d8fe4dc8e1e4f50d4e51943cae8af43d4e4c56a13d35d9e83239389b49c8f21ebb08fa08afd9cae2bd4e3389920cb593ce656cb16a0afad6cebb2bd1a4d8b50bba098657a349b958c34ac4c4a12d54f30d1abb9192b17ebb1515d95a9595e91a6e66099b3ce52b163284c61434195aee4f07 (by decide +kernel)) 
(chk 6 3 3 2 5 11 0x03542761ecb058c3d96ab054ca395c152965a26b52525ba642a2d54e67e8c8b5caccb2c49b87b0c6a8ad9ec9ca6cc16195733 (by decide +kernel))) (br 134 (br 64 
(chk 8 4 2 2 5 18 0x050a8c85929658b72ceab083276163d9aabf2864e4b8b725e7e1370b48d1357a6494a8e4ec2fe530b1069fc4e722542a743829629ea532764ad424e59c5251921c71939faa391b2596418cb0b5304a19ca473f89a9c9ca869f80af28e0b392c5515a93d4cb2e4f2b0fd2569aa653615657a5457d5982a749309cc4caf95a32a729a9a9aa5ba659616365a9e470f0c65465612d466730b32ca748d2b9f8a19ab13464465aa609632b48e1ec3135325826a93751a52354b14a4a356c4d5393548f2fd2e51a529b6189bce417e9f96aa32be5260b261616a17f0f32582635594d3553511387b0425aa143daa9ad4442e0e55ca65733 (by decide +kernel)) (br 97 
(chk 6 2 2 4 4 10 0x01fcea4189b878835d8ae93660c3d3323cdc988e22b2d51c54258982970d52c48d4b8e6a72522850557a462850548d7707 (by decide +kernel)) 
(chk 8 4 2 3 5 17 0x013f4b662bb085a35274fe468790ab1304a108d33aac176d598889ce54224ebb95a7e26d82a30e2136c1182bf51931579563552712396a573158d7449e7242d2d44d234ae5249c25a93d4d2365a1632e0f3116748d1317d46c164a0a4a41ec8f1cc87659c51a0338fb3f49d2d5d95e565514661ecb0e6ab58ad41833f51891aaf672273f5d9564fe574f131544c12c4d526218cfd94cb49a90b98a53231aa49d354caa258c3c50b245096260c15763544c88d94aec5dce45dc1430616468e250b244ca6a3a9aa4699256cad460c6a9a269cafc5dc152317682c3c1bd3951962c94d8bf1c4b128557330b14b95e2b49b3254611a64932234d52667ea311a4c962af2569a8b1d2646498e70f658b1214971cd56a7 (by decide +kernel)))) 
(chk 8 4 3 3 6 15 0x02328f186506268f8a12b50b9b9333920a8989728caf8cb541aac347d2e9b1861825ace446672c347d46339392724cb0d5ea70ad9b823ca194ce626988d58fccc4d8619ec8e4e46a8a14bdae6e338619ec932ac6753c3cb594d4e63e54e32132ad4156a1aa66d342b50141ce53385c9c85a8e93d0c4666e0faaf5384295c3e90aa750e1e534a1ad69cc3ca714da5c664ecb051a861646885a7aa8d052315f1f1675155f91dbd7608da893657a3ea1a4741a584c507731672c56a0dea3a0c2e4e26c1072726d4b5dc7c5bd3726e5296c2e6707 (by decide +kernel)))))))))) (br 95 (br 97 (br 129 (br 75 
(chk 8 3 3 2 5 15 0x01f475354b72a48f91f7e9aa97a74a30c90ee5eafa6628d1948d1d23e9e52c952e63e162264d523d511d99c4f9e446a766e2476b050653399ba3e8eadc9bb56b70b0593891e3a9623e952234272d118572649428511a7d152979d4ce0ea6d0ea46962fd3553a2dd2f4087d47d311aa52e5f1d43cf29b23e6a81c49b2545958972fd3547e48d3726e38cc44681db36718e992899722b35b4fc7d6e136899731d10f3accd1e26d134dcad86cce13e8ed6d2f4993726c13323b58a6cdd1f4756e6ad6e168b (by decide +kernel)) (br 124 
(chk 7 2 2 3 5 14 0x15119d3716a8b2421f53d98a9a94843d324ab354d9a9512d63acb274459465091e4c8a329d2a4745b9268b5a86729c4866e91a169891647a268fadd3b3914b62936142b79c94d9ab5413e9d52d5598824ece8fadca79c9132b75729c2b69f4cc7e6b1b (by decide +kernel)) (br 138 
(chk 8 3 2 2 4 14 0x026f7b629758599c8b064ab6994588fa2c8f4bec64f9330aaccd175b3389991f414a62e13e991cc9799d4efd11a4c93e478b13248d264f22628d1f446ac48f33835aa4674dc7ec5c9945b2c4dd1f2d91e137ad9969f14246a3a64a6cce4747d0cd4c851549d4ad99cad9965ca7c2151f32b2423d0a468fab145adc3e88d3c91745a8c3393619cae8f93113f5757d13293394bc64c7d6e19a8ce1c252854670e9f146c95393d4c62f1b (by decide +kernel)) (br 145 
(chk 8 4 3 3 5 20 0x04d4368d73122c4d8d52a4994f87d1729f21d6c3f6b655ccc8586d4292a3991b054d5d2f7ea366a957265971d1960b1abaa499285fac919c3a8d6a0992979ab0b4586b2accb47d3e499dc236369a21c47d4e99d363b85f498e60ce3249f21d6cb393f0b09fada4c33a64398693b92642d366d0991cce24f9731f45adc283294c533458ab32cadc6d3e4ce1f1709ccc4ce0f2a1275aa0993ba2c8599d6e42cada2d973716e46c59cb7468fa42b2c4bcd62748eab11b27d0a3ea6ccea70712851a27cf24d92a26e8b96e9f4e8b745ca724e3619d1d1dd16a3 (by decide +kernel)) 
(chk 8 4 2 3 8 14 0x02d71d42c2756e539174b50426cb54e6ce14f1da5853c749fa7857ab8a92548b64c6c4754b53d4f0f0468ee51c75fb331a2549165ba3717086ca65e2524e99c46d5d6f3711f575214c853916adc7d2132eaa16f17878a4bf424e932f0674ca9c8ba5e539324596acb8e822c9d29e971d4de7216a5485670f5b32d6e53c743b95611d428714ed6d6e1c51d5a89d2d5964e45096e9f53d563646c4a4ce8d91b55a147916e50a2d926d (by decide +kernel)))))) (br 75 (br 133 
(chk 7 3 3 2 5 15 0x089cb531162469424cbf4b712da5a8c234835b9374753148d324758799a5251a7c031c1d1f714a65a4c9132529ace42c5614c65a3548f45851cb52ac904b2e56e8311657d369614d3f4a39cca44d67241a64d51164a54226662c926ab199a3a10afd0a1b0a6a994dca34fc34a384a8fa48daa22d6f2da593e26ea1cb426f2da6ade1ef9 (by decide +kernel)) 
(chk 8 3 2 3 5 15 0x028d214550f09d7ea5b131fb172dc45dfabd94608ed466afd4e52d2be96143578a1d2d466a935435fa7722b17918475fad14352111d57da257e424754b8698c5aca895e4a9d67251d5b41e0264decb99137ea86354a91526ac76b7179986351c545fa8c9525ba5f4b879ec9f23a8a96e23a80d2d0f499152de3e11f45eb34b43dfa8390f024d1f9cd6483a5a5eb70acd2d0f688a4a661a135acd2e2efd41e2644d2156ca189f47d47549630714d6887556d1d8b94320d3e56d92fd26ad50ce6a9623a88d2b6d59a8339921730d3451ab127c8b93ea1106957e886a3f072468ea1efd548ee668b2964e4d5204c999a8687894c3535484d5a390f1fa87a9c254a34764268907354815cca386cccc62b247d6e566474b41cd51a24160e6a8d586ccd169b (by decide +kernel))) (br 135 
(chk 8 4 3 2 6 17 0x050e3650d0152667172670d1524a9329695e45a6a688a1a971d1965bb461652409bc9aa29f52d4f358d92d3451b9982aecea79082f8a92be8e4991618dc0932932a637431ab338bcc4358851ad364191606baba169f20c7b13e73054d3c694bcd64bd1349a163da2d6e4a95609b4f89b54d9c4f956732bd4e296abcd4c514e49adcfd116296373f527434ce2f230a14c5924644cadd621564cd2f2bd33411525098b1d6884c96291b2d2f90857893a1a5b23293338b85ba6f4125455d26171525a2d4a91e8d227d354a88f254a91d4a3a6a9947626024ee28b5b8af5392a99049a2e8717918cd2a44da9a44d525394d2856f3916e53936a59533129a51f0e4a95353cd6360af2c4a9b4cb5354c45a46ad9c9f22e5b3707d4dd3e458b51524ca2e9ab785841936cb22c8f42d56f9 (by decide +kernel)) (br 153 
(chk 8 4 3 3 5 16 0x03aa024551347c2160e26ca98aa3f4d459012a7558da648387ed0531a3ac491a83050a69d68e41d234553f291fa55c8b51d37a9c7453a6e5ee0e1557ec55314dca4a624bc9bd1d3925f559481be8f29589392c60b073551629c1ee72a127c83d453151855cc5238ec3457daa5595f2be4fb2ea78d8c529c55cde46156a926c51a832f8a84594755141256533904fb54856693694a8f510a491b012a7398295151ca34e652a914608da89330580a82a3b160f211478da1a8090127d9746c505fa5188295e4dd6cce8dd5e47352464a92d1331548dfa2827b3260e1ec2b64ad049f8aa5a91bf5311012784e4052950cfdadc1d165ed4b51898a0d472028e8989aa429cc8b64d6d4328e3717 (by decide +kernel)) (br 141 (br 139 
(chk 6 6 2 2 5 14 0x028c4795e51c54566b65c95b6494ea3d2d23286ad94e9f23a8a894b25211430191a0b3d028d53671e4fd23d4b3169251d57a794748d155467b2d04f55e468ecd42ae80a7cc991a5a53a6b31 (by decide +kernel)) (br 154 
(chk 7 3 2 2 5 12 0x02aa7320d392a45194e2c52114368ce44584f499325087324ca33b86753a7ece32b5babc8ca5a9a28f1f4e543968c0b34654b4a12c6aa08f4ca763af9045add57036a651a1cc8b508851b53a9faa87516f4b1554fa1452dfaa90a94ca9e3b31 (by decide +kernel)) (br 124 
(chk 7 3 2 2 5 13 0x00eecdaad1c1e4b0ad4a1aaa7c4fa74aa87727c8ba1c748e8a924c3bd1c549424eade9628561524b5d9cb3d0e46334af19aa6ad6ab392aa4a96a2dc8b2d557a58a32d44cb163a4e49952d3a54cc4b38b103ba2e3e99a3883a92b393a8fd1c51a9d36162a5d9c52ee29c93f1f5b8992c4a12769e264a1099a3a7255875284a327e531f4c5521364e96a54d444e9564a952a9ac45496eabcc6872d (by decide +kernel)) 
(chk 8 4 2 4 5 15 0x04042a51a5a56d2a62b3901f4ce4199685aa85550a5499caf9ccc4264b922c732bc6690a5ca76aaafa964e507275312bcb4af69ea865ae7257c8c9c96f4bb3ca408b94aa6834f515aaac45bcb798a2a51c9308d45adca7a58b7849d9cb7276965bd4f3116fc4a873d09924d5f2ad1a4e94f3991c74157b3a87074f83156ea1c8e7a246a98ec1480a3aa594f1295396f4996a8a4145556ecd475299c89cca4c59e8aba469f51d1d1555268f2d1aa51d23556533d2f2a9923556be8fa8f3983827eab2d4f445ac5391164f94b54c766321 (by decide +kernel))))) 
(chk 8 5 3 3 4 19 0x024213e5b9f2839aedf2345d1f2424863e8bc4c3d89bc547b1379685b9dd3750902c94761a22d371e419a95216548e28e9d5013b96f2d7c8b74542de755bc8e4248d4e455231ed2122b018bd2c54a0e969350d54bd930d41c53c5c9c8add5c8ecbd399a826aa74693a4192a45b2c9cc1d5213a46926d52aca3628cb24c9c9527b8cc86462af234c507a18cb41d2f1968b93323041aa5a232e2e2352b438a84748324ca7255a286894d5d418bc8c48e828bc4dfa12f4b4ef1525296845cb68e2ab0d978f98fa47070f9147159bd2e16af (by decide +kernel))))))) (br 81 
(chk 8 5 2 3 5 17 0x02468ea2aa1d5c9190b9bc0c81a471746c4562e9c9171954e0de33a450123c594c5520184af572f9231749c994f81bc6e339aca745896a72a0be50349d0245c1ce2e858631bc9922d1742e1ac111653be52a14e86898a038329d278ba3439a5422e6b29cbe8b5688b22aa8a6260d43819314ed3d50c8f22cbd9769f2563693c5c8142b243b83ba65439394e1926b29e2e2428da769f22c8d94f17988227414693653c852d08146c6ca8a031742df2d5182254498d6609dd320f904cee938b8ceab (by decide +kernel)) (br 129 (br 96 
(chk 7 3 2 2 5 14 0x087119569021031910f274aa9c4a87d5d843a546f4788ba5e470957e8e28745886a37194749109543bf4439f5275381028b3e96a4ea1c8ea87054dac482a5e2b5162048553881938b149d3523d438b88b4ea7c21ca74d84dac64e27cb58593a9908293e3ba1434a74632054e205a28b8378c64da14774c91eab (by decide +kernel)) (br 138 
(chk 8 3 3 2 6 15 0x0a924410d224d91e5a8915488b45c54c74ea15945d04a9098d6d171746830f5527cb71b22c8d50532b722e94ae257446a9d1798856a864c90a610ca4292a4fa4682c926291a5e4c63a237314bd19b889f26d2fa084195a7e885d0e3b419488d8f25d9f4952d43cab541234a1a2d3222c44d2f10a46dd47d26543458f22174f8d9450e23b3d4dc22c91255fb414c454c7321eb7438bac420cf9474b1688794c91a8b8912148d2654eab (by decide +kernel)) (br 124 
(chk 8 3 3 2 5 15 0x09114366a648f1f435aac9513248ac43c835d3d41086b726a9cd0d16475134a51b45d22ad099122b1ad8ae9b03743d064d91e4f82a35b41c5c8f3989f48c4c47d8badc2b62f37458cea915a4c48f21c46aacb12b52254c2c4f9625484d64689d5d0e544a98baec1b6aa5486b47535071a8a6b312a51a22c992448d045cd662b72a55a26a6d2464746d2a46c4a95246d1748963513ea9c20cad8d8568b24329c814591d1f562b5 (by decide +kernel)) 
(chk 8 5 3 2 6 15 0x01dc8d8ee21a994e92aab0574eac4b713a3ca6cb505b8da4d9f4b1a089b09d4e5378592aab2c5a2204912a48512a46a6ea7aac2ad22c92c54e67132369224a9362ab37237174f90e1f48d53aec0d6670fb174f92a4d93a4c939272a0a2e9bc65924f4a92536726b0d2527d5884843a95447506b6192569b54f5506d4a54f0d1f56e8b073469163e94111a36a2d5a17ca0a1653c7450517458e68d4e88b27450c868594f1d5a8b50be2791e9d20c36a2d3225243c85a831d4a53a4ab45171454692aa713a4284e9b4b6995588b264214bb49c539e5324d916489f41c4750ab4345a16ad0a7264a69b4e28d152558a92354e4c91695648fd2174f4d51713e27e167e9365a94f469537507d459564d90633848a2d0e2ba756331 (by decide +kernel))))) (br 147 
(chk 8 6 3 4 6 18 0x0262bb0bb4cb24b72aaaba76a6a6229b63a48d158eb6136475625c4b3d341e53e4355b46362c4465312c55d5396b0d14e07b3b90d62a9344ab578649630d0b14c9452661a306429f12258aa4b5095214b94f90ed15dc8c2d43bb453b264b7326a64fa0c34562930356a62ac64a04d531a9e1a19258a9d52305a2152588c14c556d18d9cc536922334dad961b9898a4caf15ba488324e63538d8b1102c907764a9c438a4a7a98cb4c14f864a1d061ed26bb91c5c5796a26414d21d9d535be362deb157c8c730e65591d2c49f2663657c54c168843abc9d27d51192192a6c3cd598a968ca52455514663a8291559d3f5b1568aa822be63470aa1ce8e4fb062e0da8ea0b1712a4696e58b452743 (by decide +kernel)) (br 141 (br 139 
(chk 7 4 3 3 5 12 0x0a5e0d3d15957f073113135ced350fda3a96adabe9aa624d53b4053d4c42ddf30fb9a4c5253d969496085daa4951925b9aa58a7a8a9832d98d4c53662969264c545578aba5ab4d9cb3cf4355855d953319a84d4a5452cf355b93d2bc648afac4955d95e55d9dfb2307c9934b94858d2e6a073c09530f988c90c9c0a524a55a48adc4c529ad9829f21e569fa9391845907231931551c39b055f43 (by decide +kernel)) (br 154 
(chk 6 3 3 2 5 10 0x060a2c918e6549f26b0793e4e654977311262f27729c19b5733aac46936488cd3f516b79185d95e9929c489762dca72c51639a341568d19b2352c86957c83baad82d1 (by decide +kernel)) 
(chk 8 5 2 2 7 14 0x02645393254de49f25226c8e956a92debe139aade6332313b57c95b291957d5a53d3b57daa57e3a559333117656a3a55b048e8cbadd51aa952919219d8a3abf5596a6222d5f2b49f11a459322648d58d0c244ce4cc2cab0ce22d624f956a913e498949ac5895a9345956126418ca47a2d32b70388c28b589024c9130a2934693148d52a7a78872c3552653143c98a5abb1824cc74469364788f458875348f4089394932b75abe409f22c4f926513b94f230aad1d459492947663070a49f63b151294684ca3445d0e3af95882a46d214d64da2cb3931aba8a978ce4311d14fadd656f45a0d130a2368ee27c9e48a4c22c8f5489b22d4e489cd6e5ecb7123469324192a47926770aba872333a7d56d1 (by decide +kernel)))) (br 93 
(chk 8 5 2 2 5 15 0x02c6234d590a6b0d2ae10745906b127d53151270f0a689ecb57b546aea9a9a6b171165a8c9539538bc6455e2e26c45d1a9524cabace55c938bac6422b6828b18bd5c5054fab94e8bcb459562608d553c3d4d035a9dab399a853c342be82d129627ca712abcdd42567b2d162c12be83177e814fb0c850d4596b5726ea721a4c643178cc8c2ae5691e3ea0e8b58845ac5234d5512bac186836c851d2a2afa35294d5f21fb0d6894f03da5a6745a0e7eac552304f92f30713b9698291a327ed5e2f13246a3947968a492d8ea334748ec687a6f0b (by decide +kernel)) (br 135 (br 133 
(chk 5 3 2 2 5 9 0x015257a6455b44b50ee47442a649d4fa0c0a0d8da25ad9cee57c8c93 (by decide +kernel)) (br 145 
(chk 7 4 2 2 4 14 0x058c7eace54a875b26ca71f24e835de62e13e5693a7d90a1a1a2ab9dc21662265f2265a2b7131a0a7b17a187725a42a72b710b179a85ba7c95434256b3177e8564755bd6d3616e2aa0c5b98c58876fd548549f28b9f555434609614e54d54cd4a090a54a72fd53a2c115abacf432acee4588bd0c9bad9173f54eaf (by decide +kernel)) 
(chk 8 4 2 2 5 17 0x02dc6709d2348f155ada6a9ba2ce64fd8c9b8b53194d8b93a434f94dd170a7bca1a9bd8d1693096a64b5989655362a608479074f25aa39068ea6426cb12363a2c4aa8b25a4096220d32b57c9411f32f2ce4596e4f8b57c8b58a9831d6887c98257cb460a2cd19a93713a4c8f25449d31864aa4ab15a79274e62a4d52b4b52549d2c43496b546b64ad651623441ac54d2b49d354c92655f31054b06af98cd45593a4ca6ac18b826d6e58956f90fd2756256957171621f3174f88ebe5314556e53d1522b172aa2d2743099132ab1329dac642475a22549308d2b4a9979d535162a19524d96e50d2699053a2e5f3b2adf243486a424c936b10eeab24d8313 (by decide +kernel)))) 
(chk 7 7 2 2 4 14 0x0265354bd214e4909faaac1c58be4235627ea331522aab1579095d55d4116355c8dad94f219aa2a29d218c90d29d4111d58a72d17e9014b464bf5158bc8caba5a2c4c98aa6aa08b10ea4a4b52554158c55a24744c592a3c562f431a27caf64d6a62735351d2d4be0f0b (by decide +kernel))))))))) (br 93 (br 101 (br 79 (br 135 
(chk 8 4 2 3 4 16 0x09ba4eb122e9b8c61ac8b266424852a4652b66a341ab199b88cd354e90890a34cd4d47d4f62e4f52145e4e7926e0b1add464e6095b95c1428367486b695a9e4ff2e5242951b4f4ae6a10a8d7e83599a8d0a5a4a7b05214a78e290a726692a4ed1b294f282cd49d92a66bf54e8599729d4f0c4d6d4f358fe8d5b83c90c9cdacd11710ed33734ec2c33d98a9257a722e5835b93c8ca087d15b2e99a4a8710e2954fe471719a4ad051a2468cc5d4129e9592b8dae69195cf293 (by decide +kernel)) (br 130 
(chk 7 2 3 3 5 12 0x024f3b25668a2f372566894d068cae4f073ca2e276b7c851737a4c4ae828b8b6294dea30c396e4e09cd7642a59b88693262d752b1332747582135a6cdd278bc0c0c666d4d3bb99a28b9471b08d1e53949e4214b274d4c5609391e5213146f0de80cd49b8795392b19ae89aa6f212069ba9b192329ec9e2e2dda323 (by decide +kernel)) 
(chk 8 4 2 2 5 19 0x009536b55154a53512622d0e40c938bc8452a8c439223c8a521c14501164fe1a487308da0519eb550d1d46d48b142426d33a2e3792152ae4d60c24c60290c5c1847f1b45566a625790e80a643ca9d121334129c52932874d86aa8c5ba1652d240ba616293321434a93e9352629095ec5116b921ca3388611f44ecc2a53e4714a9350a9358b6388ceb768c8c46e569fa4e55d3f49e6e256828b88565c86bf45865a3f6c69c8fd8da7e46d3f49c892c30d3e50e4c4693ccf40ad9e6628aa1a9ec5d394a6ce859f28ca544a48749cfa1297ea7e7d2551949e2eb1919234dd0d4c49ba5423aa51ecfa4aa1ab18180ce6b448f231531428de4ed1b4790f171224390a4aa6546c9 (by decide +kernel)))) (br 91 (br 104 
(chk 7 4 2 2 5 12 0x045857418fa992a49312611693264fab107128a6c16c7b0fe7e33a1c334731f51d4c9224d93f47466c0c29e7e1acb1459372310d1f47b26e7e0d286e1e471346c3c44a9a25291a26a724633a269b46891b351310e9b7c87d20d1d23c8d0fa83a4e23b238da4c9b58ad49da362771b13241927278389bc0c175131ba68a926c9909b3e8da44a9ab5132498993e93643a364705 (by decide +kernel)) (br 130 
(chk 6 4 2 2 5 10 0x0504a52649086b309921ad034348f4c8469d46491a7d2646b23c8358a2c264a722cd613245a068ba0e1a184890b28d2643dac4fa4051ea9 (by decide +kernel)) (br 84 
(chk 7 4 2 2 5 11 0x0f9224a523c47a64529f29491e23d33130851c4fa1ed1e0e68f4c88549ac44591e4c9012447b4a4820fa8b0fa39a2e8f58b24308695a88b528ea134754c87b2945f1d4993ea0c988572c9321ccca45c734551e3f4993ea34a7a7eb9a321f480a14b164917117459a4991f458a32879cc8b8458b321349622a8fb23468991ec2669e4653f23d238ba36266b (by decide +kernel)) 
(chk 8 3 3 3 5 17 0x025a9926c1a4731fd3252843cc512b524429c912150ec911e4995a0d629a354e15a48e732109b23e43412969188d90cc52d0b2a55a847a468692198ad53214a43a9c9b2b47d051a0a6252a42b50a0a633f46d215aa6443b26066d09ac844da7eb19191e2c4893348f8c8439634125aa093590a068b964a2a962af1753e427ecc43d8ae3490e3394a7ea067d06940532529ac44d5a45d034fd6290c344fe82a7826c7191906b152e622f2a5359174861b1914a8991944c3dc0c7f588a535c3d1a12152a067d20c28a6c809068686d478d298a6452889a94fa4793298a24474694c8f621d0d469c42c22ca4e4281a1a418494d93221a98a647b3891eb15a88bc4c488711f51a44a9c9b214454f94dac440c894062643a65928b (by decide +kernel))))) (br 83 
(chk 8 3 2 2 5 19 0x009086b4d59a63918ad21d054586d1f2612468c9c4389ec894a80a323464d6829a491a455207f318d64492af951a348293206989903438d68d22437a441e446e8a8191b34a8c38a1d1a5450f28d22146354498df246c488d23da0298c8c732024888ea648d35c4c4c87c9bd1aa303ea660305548415527b2444383c90e63388f63ea348945895a068ba372746409198e1a9b22c6b23c7d1b51a439034492340d133d9c415d3611657136f9438731f4f6c11274642e89a06914ab244890a4d86521d1a18a8d0a0a6b2340d1a4d5123250f40e7a637c85152c9143c44e9687ada9b48c4b50f46cd41cd0e22691c867e44c6481bf51608dcc4c72726c184c626a634666218cfa7904a6623e923464af8d98c6aa2e7ca068730a352aa5 (by decide +kernel)) (br 71 
(chk 7 4 3 2 5 14 0x040c07b41ac4c9414fa11b41a0ab132532264154f612d4552b43ce68d1fdf2b15aa5451a265890387846e2a898da6f255922341ece24750a1ee2e46ac56a45c7b46d0f2268bb24fa0626aa0d1305a2685546ad489a621c52ac94ca0aa909ba0a6e939034553749ec28d85453f98a6e93c0d2b46e1e82b441f4432d48a8be831e56205558a0aa9378b5324f606f54c5d0f15ca9a0c82c0d328b (by decide +kernel)) (br 67 
(chk 8 3 3 3 5 15 0x01323e87d5aa945292298b24648ada06a5083529463098ac98b93228e9b1062350b98a950d2c56af9162354a58c8b1105528a558a1a6116299105308f67d468c12265760641ac44da64f94359225a48d131f4833da068dac56a9514a295363e8a50c69b40c993792d46ca59138ba6e86c64199f21629522f191f4fd52a1a4cc8c1ed05588271f54a4cc0d1a46c60a7f1348d0d26c44ea291be43d9362628ccdc6f52933036484710d9b98c2c53652a331324c8cc0c1ed6252c8d6a8b11642a4e2148d0f6955a881a4f23829fad1 (by decide +kernel)) 
(chk 7 3 2 2 7 12 0x07ca460e239a263ea562e8d11a3887d2353611a3da2cf94887cc5c4b20d2ab1093a0e9ba324ac8c4ac4e2e119239e441e7e48d198b8de8d06f9ba0e8345a9419a3e81a90c6f58a36461ac7d20eb12947b2260a991224d91226289a6552119aea833746d1310509d19234c63f4a92bc5d16c9 (by decide +kernel))))))) (br 131 (br 145 
(chk 8 5 3 3 6 17 0x0519f2a497286896a1a66a2e670b256fd484d109093d168d31494c5c9094624235cb49b2151b6292a2e6959365c9465f8592b26c6b7ea7c16f5493ea196982458ada2d36262d117c9f242afa6e36b7025dec1567afd315423c8b10511d48e1f8f2249168ba849541abc236d162894a637b15f214b51b54895505fa5b9394842a4959ed7c0a6a56bf1f5154260a822a4957e8629528590d8e562c67d224850fdbd99d1b1e53ea7 (by decide +kernel)) (br 141 
(chk 6 4 1 2 6 13 0x01529328c9b234515424fda28314208d95a852a9f9a21f290a7e8291aa112b46a7ed1419368f1f24aa0a9f9a264abc6495268a9c9f (by decide +kernel)) (br 133 
(chk 6 3 3 2 6 13 0x045ac427e8faaf2d5090d649579ba545ca8c47cb9284b101c67f2996c352a0a34dcb5f2971a245a6eb7030a852a4683a8c64aa8506af0b94dca647850cb4c94dd2a4dc6497d9a4dd369f (by decide +kernel)) (br 153 
(chk 8 4 2 2 5 17 0x00499b5428f13f4ac5a8fa9c47d0d4154e972b65d4d590a923548f868adc5d4d436c225e3e20aa742a7c8b08f368a727c972c60ad11051394060a3ac8482ada25b293261a9521af94b895a1a47d214150da8a554e21a6099214321326a3374fa6c06d469325094e4790b378b9314b4a8c161a4b8d526485908c3b25214a5f244c5063f0568b144a93e8688bca51f22c9f5354226cc164bf42850602d9690a8d10626e6ec9050cad394293620e3f055380fac99e9ac16d3294c142d91a8528d3ea9 (by decide +kernel)) 
(chk 8 5 2 1 6 16 0x0fd4a422c9526e7e12a254a950cfe6f211424d8974dc4b94f5f3f49b4a85867ea720cb126c8b2dd532d18a5053d9faa2548265a253982b72b24a68aa4aa44caca25f069b2822a67ec5828a2cfd5d0c52353341095a0a8b055a84de2e9cd648fd351d5044f63e5392f5f23e5894eb717250a3e41962a90699b92ea2a9aa0b14578b741abe4b84192a4bc7d4e29d726283c92a8691697264b74ddbc9888292a9720c9092a509529cd7d4d4d8b72a5633f9682729ed8d424bcb5fb2b (by decide +kernel)))))) (br 126 
(chk 8 5 3 2 5 16 0x036a8433982969164aa5c2856e5c82851a3f90a45ade266b08ba5c2dd1589aa5422b3175c8266268bc8caf08b91a5da210a3da5d2a8322e22f3340d2e142418992352ecd4c420e62b12e49f304a31428b9820beb13548d1a52e9595850a2cc114181c56268f16e1a23a906b78992e1d446c34992464692ed12a562518214751c47e1d546974aa6c87a82284c12149945e26236a8a859a0f6a54a44e4fe334e28d11b3e91b429173d87b5287b45d1aa112e3990aab4a9411943d86746d0aa120c2bd9a9724643d23a0a351d68846992899aca325425432a8d1a89a855224687add3323c43d428ca3655a46951421429599d1b91b353ea7 (by decide +kernel)) (br 141 (br 139 
(chk 7 3 2 2 5 12 0x020258adc8796a508b922ca144850a54b12aca39883263b4b334a32552d7c8c9414ab60a3c9f1929aa0a4b47f1cc1fe0a47a584c52d4f7262313557cae1e07f11d6d2b55813e54d9cce2547312cff5b91822a146d234f90a1adaa506a7 (by decide +kernel)) 
(chk 8 5 2 4 5 15 0x009f2d4954651f2b08b2329547c4c4a916830f92bca93462623ca6cb656670931b542688d14d4344bf3f1325094a9692d4d5525889f943054c5a32b2268b418a113f3060ad122c49a7d1e0fa368be279830508345ac447ace369a296c4ca34dadc3693568952136f9344a9a5896936f92a5071f0ab828b7918918b796a84ab19313055c8532cd28df21239aa6448c7f43d32c521e948b748c9b82a1414995a3e9ad341bd352ecfc85828418df5b91a35a24652d0ca3e8d24cc14508e622a8d2150537a46a354847e56c923495a8425aa19a8d50d28f8c91a1ccfe2353613246c14398c6a1a591c4ae0a31c3c23505286b72311e3990aab4a842b3423e0a6690b8720a4492a428958caad2343d3ea7 (by decide +kernel))) (br 96 
(chk 7 5 3 3 5 14 0x050adc05bc0e3e99c14509e4b14284153eb923282a84c9162974a8fa8f06928d1e1374aa3c2fa5c4b52a85d5cb7508509573968c4c2950d0d63ca147d4587d415a222682a5ab7368a107944845cdd1f1fd4a42c153e1f52a9b1534d4972ad199c848e9a27e728ca668513ea5828f20b71fc9b36ce6263e94644c14663508528db2d3ccd43c90a3f8da3ea6c5349f6494a82c652aa7 (by decide +kernel)) (br 106 
(chk 7 5 2 2 6 12 0x014a4ca0d132a4b927c2662f8e2891334fc6d44ae53e4153245a3c3c93e47a543252146495090c066f054f890a34831c56e3e5050f282a2c47c7d808e2954ba6c4c844c3cc619282a42992148905143e6290a35521ec8f1f46d25a7f0fe478649c505404f68d07b1fe2e828c6974a846c3c6f4841bd219fc1496a2e2a844c14ce8fa433313546a0a8c866a4282a356e4ac8d3ea7 (by decide +kernel)) 
(chk 8 4 3 2 5 16 0x00e28d1f52a9b1921421f463464922a9ec4152daca251a21a710fe4b5034fd213da2a8d031174633da8418d923ea5c1ec9750c152a1928694295215f2a705f1988d1d52e7c95682a3c9f099898c91b4d65181b51d81d0495c852313f0182895c1482a53130c695c7c4865642d2356e3e15e6d89be44a6562473f23d1f90847cae0a9f033a5cda3d8a34d85547a3f03508c94b4631120aa34a0d0a4a46b25a90c151aa910f3e4a54d71e8f9213348d4a4adc16469f09f1ec8f5081c4da5d1eca346c0d4e12e9927a4749ba26993ea844ae7e98889c76468fa6e66a35a210f4fd1a6250f11acd4153ea720a8325a9b20a8b34482a8220aa123d5ea891623e38a7c6d22c2354e82aa65b2b1a251c2c8c8a10cd16a360a10aa95187122d360e28d050956564fe6e2d5170547c0e9ab7 (by decide +kernel)))))))) (br 91 (br 101 (br 85 (br 129 
(chk 7 3 2 2 6 12 0x09115242e467ca628d2947ca429191211d479fc8cc2e36282a2a7a9c90f2311a8ecc53ab502ea6268c6c91aba9d263413f9295049ba6aa0b36169945c4491b2247f5691b1327f64913334870cd28a2f1b489234c53a22e56a3491274a54c4cea7 (by decide +kernel)) (br 139 
(chk 7 3 2 3 4 12 0x004c97c85358ce47895cb50549c6c14a8d3e602648772445261a9894a4894e6787c8ca889d5460a2759a152c921c1266791b342951b058d88d99e2a544cd19bb39ac4e95a414ce9393d0c59e4647a6e1ed1b0cd469220d6734cd6e8695abd13 (by decide +kernel)) 
(chk 8 4 2 2 5 15 0x14d2952311f2123b3107790a3a9691a9891e24c3b8c54691ecd4c63643847a4243a0489a9a8957be41fe8691854902931c49d23c8d87846a9a8157c34a790f9588352a2a9889344d2320c8d9092b28695cb490a26668cd5ac6c2592246abdf248d3143c87a629d16a48a42af86a64476861ac7fb1a46257512f64163a1fe5e90a5763135545153f8cf1348e1e1644e63a2ea2421ec18fe63a1a168f26c918771cd4a9910689a455e4748d20c890adc754a19b354752f7ca630f14b4692f52c141364699ecf238db444ace625a4e8ee428cf2b9190d3e6264364e19c7f1cc878853589123c8548d9a43be636a7 (by decide +kernel)))) (br 100 (br 129 
(chk 7 3 3 2 5 12 0x026248e05511d4869318aa3a994a4234fe488731027f2441f4a2368f68b53a1c1f49186a5246e6212394d9ca496b94c35430ad2893e42cc4f61518bcc5f24a48715b31116539524f9230d8aac42a5164c8872646745d2953c4c204895a9515491b22d324a56305 (by decide +kernel)) (br 147 
(chk 6 2 2 2 5 10 0x04fa0b2b162439020fe87273054c8589328290e87c8c7353c3410643a44994149f13e8293243ad8b148d4f17 (by decide +kernel)) 
(chk 8 4 2 2 7 16 0x002b48d9ba0e2a21b290ad8aae3434742a62b1991a569dac4306b888f4391cbc538c64ca1cc1895dc53b48d1945d2f53c4c2349f61a820b144e7ea92462ba94c8d07b0a622d47d589230d25e43be65a23425f5da196248c3443922f98a854a829ec8d2b04cc8cd72d2ae7ea6e2b6b152e8647c562eaf029cc28b1cd1a4c83e85d521cca923d0a0b2429f32b186539329dc34448ea26291c35329d9ae5e4ec456862774991c34a1be49f03e5524f9ae862a421a7ca4a62a791c5d62256a922e9ca248ba5a2a49b22cb128685a4a7323828a794f3f11553a730d12bafa5ef989c3c8296222620d627d4c48b23c2667a12b94bf53d4756289cfd5214ba9cbcb129e22d2353a1df211615b46a0c3ea2d6282aa48711657a0a43a64b085690a3ec8d62303232260a9f10a45a3c1cc8f549224387ec8c7345a9e2f1b (by decide +kernel)))) (br 90 (br 86 
(chk 7 3 2 2 5 12 0x026245e43032a4388a20ff3f27498a426d8183b8ba4515d0d1366d45845c35014c5529908b08a5a42a522642bd031cca242916879884990e892a45926c1dc8b2e9313484736a66422628921c9917602f90997c899458731fd0e2c9528d (by decide +kernel)) (br 129 
(chk 7 5 2 3 6 14 0x021c1ed630b1527f13652846d04b124729253314e89b13a7f23d0b8e9649090b14e588712c5327f9f83f8e6812720ff2b4f64652c85312c4994ec3c15d4a3d9f214b05368294a9adc5c9ca87055361e11a40c14b11747f8ea2c45d6222e0a10f66c548114366be4894c47cac4589130b4c84fc875b42d4a22d361cd0e83 (by decide +kernel)) (br 69 
(chk 7 3 2 3 4 13 0x046c3d234c48704f90a362949d2e91a6693b4b51727e2dc6c2a4732a6a1c5d23bac756223b212de3f8b72b45e0a1c51d24c5d53424d1d5888982a9a2ea26770ba8d879644ec824e91348d4e29a77214894985293a5393658c8c478d93b45c538fa9d8e2b144c48ef286a87052874d8799c2c4454a19033f589236684cd0cba43ad8589a36f1130f2b88911e2aa64fe83 (by decide +kernel)) 
(chk 8 4 2 3 5 14 0x0126a92c499162348c62e896aa532832741649b2c4992a886965014e8a6cad433392b1fd1741a167312966a3a27aa2c0447c860a2645291e4ccad624752398887081ba932b12e6a7cbc1fc6321d074b1629490e9c8874a53914ecd33c8df21067f15995a7658a3aa6a5f0514a4994e4da8a9cc8da24845464f1d10b2b4b411d2641d2c9ea63238bc6c48d62408a71629b7c94a23c7ca9c9b274898ba47a94c611a732569f90652aa441c36762a50da688f143ada46d153491aa30d828349dc6d1c489a25010b17ca1a47a0c41877256837c92b20e1a4e9cd3229c9d26266a868288dcfd629303ba1a988fa6323d26539ce2f0f11e43845c8643d6d0b418439f339448165030d4e83e652b144c634153621e2246d7c92d32af (by decide +kernel))))) (br 130 (br 65 
(chk 7 4 2 2 5 14 0x00adb4636a526c990d647ab6a9057528a8d6c95b3e8b8d71b1f5524d99c15e3626452a0e46c8647aa62e5be567311b225a2225520ef235887d265272e43090a890fa5cc1c6d4f9fc14b4346d3e246839ae2e95abc9699a429362a8fa588266ab1b83866a64a926c59448da52a2c918be22d4a21b23224a508d549364c93e0b2891b4a54590eb62648d23c7d344a92c4ff03 (by decide +kernel)) 
(chk 8 4 3 2 7 18 0x030c6b23c3694a40a746191e3baa427cadaa477294d11f49b91a868995522513498225869d1847d14aa90a726c9342b442028568a8a44861d6d4b178d99c878c31f4995490f6890f41c5564240a3693c8d3e7f068aa49b265123450d45e0e2a54a730339ec8f29d4a4d93e4c83463a431f41dcb69f1623e912a729a8f5481ec9fadb0ca72653a15ce626e1ee868da725069a8948cb13fc0c465351014865ed11b517086a872f428c229d530f05ae4258d6c7f6194e8b9a23ec0e464bc8c9234fa563394e3b45c50c770343d4a0992c46f451267f83a2c23d521233fb0d3e86a2eaf (by decide +kernel))) (br 140 
(chk 8 3 3 3 7 14 0x024213e678da1b2344ca0866a26a5dae530321c588d643e1a08e9dd52b1336062829ab353e19a35b554190b0c1313dac521878cd50d31262b11cc8721e8f818618e643a435b57c5c86a6a90a2626aa94351345c9ba268bc84d6123032bca9554850e2539ec53a3a358549aca79fa944355a38c556240521243352c54145c2cca59a24286a3b230cf131b4af46c73117a5a469bc0d0e8b04292b46ac521548cd4f9411aaad2445c9aa47a2a2065253e76b10a79ad31436772105d909028945822ca987a352d0d6ad2bc9312317d5210d224793e11a4fd6c6b23d5e11d35a0656a951649ac62e102af40d0e83 (by decide +kernel)) (br 70 (br 67 
(chk 6 4 2 2 5 9 0x021a3f8671fc4290d48a02a79f87c9ad178da2c23b0d538fa33847164671f6828bc0c488a740d16d1 (by decide +kernel)) (br 129 
(chk 7 4 2 2 6 11 0x05107f9f93a45a6498a6e47917171021f4d14c82da748b474992b47f90c8c274a71fd225047d45d3e4848b958f925e8b95315133212761ecd1351d6be22d414741fd6b9f916f94c94e0675b1faa723e2e2be94b44b5a9d4121f17264949fe46b1 (by decide +kernel)) (br 87 
(chk 6 3 2 3 5 12 0x019a94a2cb110126a90a7c8b1c59a869295889f26e479fd2187b0c434f922ce629a26274434ee458e2b13364699021ac4cd0aba830f5884366c8eb717 (by decide +kernel)) (br 69 
(chk 8 3 3 2 4 15 0x04fae4a526469334b14bd451529c99b35106555392b652f927280932266f28e9319a95b2124266c5c4b6268ea2e86894d3d6122666c04a2b4494ac517a192b504d122b39475fb3f0a28a94aa69318b8711dd32021c553eb92748b8a2a91d42a48591a2a991523a95a9793a7312f45e86c314e568994362a549f313186989a290a5e9da26a5358a4a2a1ce5e1f4fe41a6b3b0718a9f21cd1dad8fe9905520c9350686564fd91c5d630f (by decide +kernel)) 
(chk 8 4 2 2 6 17 0x029c9b27c4d93e668694ca0cc301eac5065393e3da44538f63b89183eb1256968eecd418694bca71ed86a905399a58c5e4629c7b619329d0a9688fa29c2eca453cee426189f0d6a720c7d66857eb6511d53b5895b29c938b8294a28522e21b23456421a252a149dad8a66b1221a49ac5cd11f55248d414ed2b4d54e45ca74eb34958a70f621b4948446ecaaccc541919434353150527171d53badac4276a7c38eb138799c49e466182191d58c6ccd1323ec3d520588ae832453294d3c53869244cd44ca91b53249c3df218a35a5258c8cc3505021f44e8c299098a647d2e6464192142d866b0751f515484f92661e94b353e2a4a72c4f918689a65a27f29a61932a089b295a2204912c50d2a48993a4490b8da648d93285b44ee3347708dd6d52286c39a51e6b1524095a4ea4e2e73 (by decide +kernel)))))) 
(chk 8 3 2 3 5 16 0x015a7f22c8525aa0a6498a942a5aa3e90a3e55a5287f1cc8b295321f445da245d1231842a9a96d0d232253b45a949308aa95354595e3fa7c319024d45d2242ba15164fa667a6b1f233a822a41fcea9f26da24ac4d9d5860fd434875b1ac6a90a8f24e2e0fa2e95a513e4294ad214d6818289d4ff3f458912a47cc6c2a4fb2d10a3aa5a8b4cac43e8c63b8a91f4d115e812c53b4f8a927d03478499f5221fc911cc535f21ce369f945410a63f9122c48939cb532cd (by decide +kernel)))))))) (br 83 
(chk 8 5 3 3 6 17 0x022f4b27c2944492c82952669ed1a0ab4b4184b5884fc568d1171ee6a132fd58d8cce335232941550a82a5aa1324b1274e72b10526656318fe4e697130850fe83095a0e3e50aa43f87f41a7e0a09ccbc26b2f42975420faa9589364199c469fe460fa83234b1105274ba66a7e3219b1707f2c4fa98a3ea913e4d91e448fef96481fd525b1cc4fe2f4b1272b18c4fe56318233fc4e1f1b020a852e9cc632c40bb6743d1342905589ec1059c9ed0b1b3393e0653dc14334d53710a9f2c50f2d8205051b4f66716d3a042c14cd2c41630591cbd1320b0f45cf60a14296266c8d1944d2b8d99c2da7d1a46c3696c7b06d2d8f68d649370325648e3681a964288926cf946c8ba04a96487f0b13e99c0b667324ca3e9ec10a3dc8e56196966b11daca250106499d0116a051aa3 (by decide +kernel)) (br 77 
(chk 8 5 2 3 4 16 0x0486ae2266895e7e247214ba2d0f12325eb52464996a24d824e8e30511a509261a293204993248d23c4e0644c714042951d2644341eb685a3442d2389b2516226a191327c9982a4d0b8788b41c2428ca0f2b40f065742d2e4f10320d6a3e43f6521260a8793238a0e8d252878d24c90738ad43f4c28345881a0a3aa2d3a21a7523e710ea8134415c6945903034bac450e560fcea33871265074f8852359218c9f023a6e89cbd1946a2e1e6b03d9d467509922147d2d467326060ae8e964670ce38a3446b25014583a90ac923501408592268f9f47b2141646731902a1247010428e2408b4c6c97c82d12b40e3e80a046742d2ea3 (by decide +kernel)) (br 65 
(chk 8 5 2 3 6 18 0x023e25cac4ac3f1742c1fd2d19cfd958b644ccd27e173f09e8f763ada969f8cd47c52d0535962a106b2d48d1fc3598b1f414b1b191f3469721058a84d1b1bf65623e498d135d2e262c69fa7cf93443e542b144e16af0a6cd48526a96a32cd282549a3054845784ca5ac52a59a4e485909695be0a731053f8a12046d1eca92a926344a157d2c68972968a54c4a97eac6561274b899194fcf913995b44295a27cac6170f20a4f99a34493056671cc7c84f95289152a5828b9589fe5610b57a7ea12e60e1527c8ee9329449abc13242c15a2474b57c91e7f8982e49ae6e0a66a7c66a5a58be63f1b10b46d1a162358fe7506b42d0a991328d87860cae47c6c2ec3c528da7f82845d194680a69b2b48513879ac0d6a521507469130525c7e94a3aac5728b (by decide +kernel)) (br 71 
(chk 7 5 2 3 5 15 0x01934b047a5a7e688af26517294c114b1cc9321542f93449f87cac6888d0ba9f3e61f0b0c925658a2642a85f25c823a1e50a35a24fc6c6892b274509ccb21c52b13a8593c8e4f81cd26858cbcfd31534b53fcae1e1fc454c197c2e6f0322c40cd18f8af4b44b4645c8d1259fca5a06809a31f9590f47c8f8dab9459131728122e1697 (by decide +kernel)) (br 131 
(chk 7 4 2 2 4 13 0x00d61a3219b9164725a49a5c978689c4a2a929c9a24bdee427ec8d4342c1dc42d42318d65ca8e6e2d8f6172509fa9697c6311328c812c5424b5730b1ed2e2e5173f0629a29320aa3af90112658b445790517ca32a602a12e64664858a35171b (by decide +kernel)) 
(chk 8 6 2 3 5 16 0x0409930328c7ca5c9f9fa096972734b19d2651847d5291a8c673d8a92061619c49a8e36a112625705818fe4bb44116595284f54a0220a7f4f91d46c9f11b4060b136891b14b2b6295e2369f237010aa28e5a90a3680cad6a305232345aa4c11b2c4664b49a169b99c9191f1c44ba5a6e85abc404969b8b152e167310b46d214dd015796c11f91cacea858752d891a4c853d95746e02a3508a3264449324690b2b11f04f2c65b2b4dd0b578ce40cb642d03398892167ea1546a122d9277246414998993e5184065a7ed8d4b16285891c0656a58f71f01b4ea774ae97131123d87b4050224713123abc05f2057918b248d127c9548999d0154a8d4228c28d021b4674492b4f9fa8a952468e63e50aa122d920a5cacfe4149945a3449a861e6b (by decide +kernel)))))))) (br 101 (br 67 (br 69 
(chk 8 3 2 2 6 14 0x026e631cca1c4c4f95b0328c172791aca22c92230946a50e62b546819034363ab1286578a9ab44fd3eb915e91184d152891274cd4550334563230b91bc8d5294e14a4290346d2d46c756240ca32353e27c751628d1bd5f0509790b2340d5a22e9fc8c54d5a3ea1b035886344c3ea629793714d621fc7556858a9458ab6830346d3622e8ea5e8cc4c7ec8c48e2f1b2964d9fa1748d1f46d568a52347d24694bf56303236735388ac8c8d44c8ca628aa8622afd29d1991c5cf9578ad304206795691a329fc2b61aa711aa521546c908e9188ca9c7f2864654381a2e472861941d4d8539c51b0d09e8190a7d648b148d1b28c933388aa062382b1cd172b90b434655ab5 (by decide +kernel)) (br 81 
(chk 7 4 2 3 4 15 0x09ca2e19d6aa524646c8da5b6f8ba6e81856ad4fe454c546d0353b24538b53561a7c85a9332d15a4cb0450e2e96be42cc0c2622f9f32340e1aa76491713745e9638be45a8e293a0286c2d567716a192b516512038a163d8e829c7a71194f986ad582414fa0fa7cc2d4a81232a1a6a4182362a66a6b238da069b810a616490d4690723b78c9234834ca163e87d3f9569f (by decide +kernel)) (br 129 
(chk 8 3 3 2 5 13 0x027c42b441bc9b27e322960ab109b37a72c10fa4cab446a9c5895a2c4fa4c82466716d823fd05362629b9fa93886a549b1f4fd4bcb6c1051205627f53b2485936358fe4a8792c4c116246a74275627f688c9274344272945c83ab451e6717d1e2e3248925493a449d24e732344f9925693a7f53aac11e7720492558be3f9f211e368f23e90285a948eac24693238ac5061314dec2a0a528e88697e32a70955382f278fe9b649274348d26c4d91a4aaac9d2655ab5 (by decide +kernel)) 
(chk 8 4 3 2 5 17 0x0a711952ad50510d96a728a9f2c91828a8d63faac25b4b3349929df24aa7252c8694b90d7c9f6285694e8bd2c4c94e86a2f2d9a92127e3222a9c9a25b7ec8c2661a0e68aaaca5415a2246ab464c92b691a7e32697158bd0c5051a2c56a55c2c1ae969b86b52d065581d60317264a7344b5117ad8d653ac4538a71d61a4fb24a5aae464be1627c4fb2405b5393f236498d4324cd104f68aacfe2d45aab412b0d4e50753b248310697aac0eeab2c4835a857a0c35d2cab20a5894a938b8a5a528294a46aacb168d0c2c52f5ac2ce72716a558339064089b588feb509b5a9233149b53b24314e6a794eab7c88aa0c50cc1588d673098be59250c954d60aaf0d61475a8bc6ba1aac9888139a9c40962529f2294f933a4c24c6b558813e4b157c8e2e0c929c8c3248d2e6460a9d9d9282a6b2357c5c91a9cab20d3f1b (by decide +kernel))))) (br 83 (br 85 (br 147 
(chk 7 3 2 2 4 13 0x03446892a979cc869a2908474ab0d4bc4561a9539d8c9f0b16885254db3cc53b8b83da7c4897c772743f54d5055fb389ed242dcc539ad99e1e25e82a7a43405310d69d99a6293658c844b67a8292990a5e669630d3fc8ca093d25505465215291229a4aa1b670b5d9e1f2f484b146e620cf050ceb14bd824f4a4a832111acd11ba4ac45cd6b98cbd459189cac298d053d2c29ca7b2314b29182a8d366f03 (by decide +kernel)) (br 129 
(chk 8 3 2 3 5 16 0x06d2549ca749b2c47c8c51c49b4c91a4488d1e4894e92a1a4fd1e5629f32404efe38a7a8c91a9109b42899274a54093d4a9124f4fd465227305146a9aa891219b4f4dc234cd62962512253e2d489649221e441244b156843ccd4f922514e9fc0b1b891a4aca5398aa6a52919474b123d214e5820b1bdc3e6259c47962476634114a58a62a6c649cc16562343051e536628ecd447c649aa629eb169e5ccc90eec126a82a3298a42a529b2927294be4254cd3b9223151a58c546294d4e5f28acf66e1b51d21b35525192c2b9a72b3cdc35d3e4667 (by decide +kernel)) 
(chk 8 4 3 2 5 14 0x04c48510d57c7718e6a4c52b27d0d7e8854d83ba158b23058c348d316571314d17c33495a694a58d8e569c98f1dc22b0d256cf4753d3b2732b89858a1466a9a5366a7ec348ba723b9ae46254911ac5294d4d5f28526a4d65acd0471ad17428aa91d9b231a3158d99c26df22662a1f2688ef83988d6102428eef962a2e1a211d87311fa6b45c42992c58d9cc0ed0a9c8e648c732c4ee1124d902334c723256c3132489124291b131624688d89c6df222639be51d4553111e98a2b1b688853346689d1c4812158a9c862cadfb2322aa791561c6d3e7f (by decide +kernel)))) (br 90 
(chk 8 5 3 3 5 17 0x05491a7c902a314645c951ee96548639fcac4a953130815192a62c8c27691cfdf222691cfd528bc544a8f208b54cfc9dbe4b0c36263e50d4c446b148b9188b8bc3c9482086f2054645cfd520f353254a3277132268a98cafc8df21bd4b22c5149546902a348c409ce2f1b0e6518a34fd521e439a4694a54a38682d48ca31124a8da8d8bc9c98a4e409273e919459274487d1ed1d4d9294e43ed048bcc51b0327e21b1321b2b48c94a2f156488522c94cbe3a1528f23425ca447c140ce73236a7170df3b17147c648ba7e8cc8e3611764a3b531023ba8c2527786a2e4163b2393845a573b246a0c14a5917178784a61a3e91ac981ac441c8dc74ce0ee25636678790d11d169310a9c89352c33a1539af86d22d3608299e428b8c8478ce87a46d1938c923e06a5 (by decide +kernel)) (br 100 (br 129 
(chk 7 3 2 2 5 14 0x09b9ac8928c868c522c23b5d98d44bfc9c1fa4645aa65e256a95451b48c30541b3c9c98c652a4352722444a3431ab446b15474d08d316463e8a9234244de46a8cb198a3a4c64f171394687da093e0fab144d524c5232c4814592f44cb1488a6d2458a2d4a518459ec7d2952b291294551d25f3128d8a131a6a728ea52a0cbc98a52a393a6448ec258aa24591252886a558305 (by decide +kernel)) (br 147 
(chk 6 2 3 4 5 12 0x016cfe9541425e989e43f8b69527698ac5054a61a20a58abc59cce9f8bc8c318a5de6a6588952c4828954169641d63539582bd2d312c62e7315a46883a350216f265830d23d2aa3 (by decide +kernel)) (br 81 
(chk 7 2 2 2 7 14 0x022a8d2443f91e5688f4353122a8b89ec552b4c4be7c9bd1aa918a3f95a770ee8908b9c45f1946b15d1a8b10d45cf92251a8108cc3517609124a44360ea99f8304df3b1ac60a3e361f28d9bc9945d232362a95 (by decide +kernel)) 
(chk 8 4 3 2 5 15 0x012a5884a952829627f61cac2c61a4aa722451a1324692a98b0d521e4358f231a96829fd8a45d397ec8c2548699d823e44ca7697cfd5154c4ca5923878e67e84ca6c38a3458a449c92f4a62629b0f4a4c53f51991a061a1293eac448cd68aa629906b8987d58a449fa628aa3c8d54854a5a58a732b4544f55296a2a9cc8d2f7cabc43c8c9522570f9d98d054a49fc5e2643445d194a4c29c8b12b552fd918b098d4b15a58a0a8bc3ce68b119918c589a624a962a7895618879fd3916282aa43f87d23ce61b5529ea5454a9e8b95858a631d5352f5153b4552d27615aa9314e74f0634a962c318b237c837abd31254569cc549624ab0c8b15e5893e4aa6245c8e2f1b (by decide +kernel))))) (br 130 
(chk 8 4 3 4 5 18 0x0246c31512a55e1394690a4c9f4d123d864ac6c2564644854a2e3c89568c8d870f12a4eb0448d5f2712183a362471b49e3a1a23f8ee8d293352a49549c268f2c187ac4338b18782c46933a34c149caf68939304919830f4aa9419d1a8b0a52a49d619515898224644aa49d304469824d98a45a9460ac4cf0318a46867618b64e458cbd3b53c3fb16462a27d23c9194ab10d647b04c58d83fac48d9395123c13946a76432312ac10fa2758aa512a1be1a478fa52ac606206b1235169f (by decide +kernel)) (br 70 (br 81 
(chk 5 3 2 3 4 11 0x0892a4811f23ea4e448c25790212945d1d33a02a9255866287e95a938b4994756323 (by decide +kernel)) (br 87 
(chk 6 3 2 2 5 11 0x117226918facd093c8d1930917389029524627f2344d164084648b918fa47984814aa94409522724792d2ac324648cce265178788148916b1 (by decide +kernel)) 
(chk 8 4 2 2 5 16 0x048463335131e41ad5222f234f83d4a86946495454f2c31862b64b4c88dc8e2e4aac45492a58866d9ca92b4950359dca29da2e4aac646314cd0858b952214cd2a65691b0c34a3229677132542a6762056311b3462e9dc8eb68c92ab18799c4558a2e8f24a99a2970f49c4f8919a5f22eab4cd255aa1e49534448c994553e1ad52184814a86313e47a029968c3d8643d0d2a47b204951524ab0cd1589fc3f82a4d71d5044f862a7e464aa728eca48e88ea149526aa92761e91c5d8618a6743c408f2855287f19a3f8711fe1ec350532488a55691907eb461e56c5c991329158c0c6a94a2e89fa1ea53c84acf235922a58192a23681ab51d103568ad41dfa8ca3b2311348c5133a2a8ba070f245628b (by decide +kernel)))) 
(chk 7 4 2 2 4 12 0x0256779aab4a69fa8b8fa9392144c3b8c2248ae8b1cd5a22d17578a6a5f033e49362a942767a60895315f20c6f92464da049ea5e9f2554a0859ecd532c312323291a6a8b204d19d840e828aa1a96bf44d52d506c3274662e1039aa7c42b4532b1 (by decide +kernel))))))) (br 79 (br 85 (br 139 
(chk 6 3 3 2 7 12 0x12330c1231b06b8d92a4391866a37471ad8667256a3a6e0d63b9070f49e86246419aca1d1e36af0c12751b0ee3323c18a7530c669892a23c952199e8e29f6f35c0c29e7765cd6a3 (by decide +kernel)) 
(chk 8 3 3 4 5 16 0x01fb23484506476350c5790a0f2af33448c379a9fc3fa145320d3219a4862a60d8d8677038a74858e28d29ea1a6e85a570f6199c1fc4091e46a2ac3ab8abcdc454a9abc8c17515485327f056be515abc2d2b3ba8c28c853b8fe23c9b3385bccd33c8c3f84c6b2792a4c13b8cd304cf370ee90864a149d3c99a4ad1d862747cb041fccd288da358a32f86d4e982774cc0c51a1e3f866a0a4aabcaba9ea3121414ba519f23c9fc2148d4d87f3b91ea399d871b21a8e8338f2958aa429588ed0c16cd63cc8c476862349d15e951de469599e1e13aaf20a7f149475214c4859de46a3a0a678db441124a8dc6b0cd35a16af3021b8ee7f919930cd8ad8d068d83b9e448c8e82a751b224b7b060620c632543c92a4299a775184a8b12761e2255f230512e8e2828ee83099419129893a7f305a327 (by decide +kernel))) (br 100 
(chk 8 3 2 3 5 16 0x07ea866b2832f2c505286a9a469925211e3c9029b92b294158623483b14950bf154ca8c50c9ea833f22a2be1a9595e6e28cce256af82a2c50d194164622b2350d4622b3756c28e5b3b4f4286af2a4b7b071935c8e7f1715e1faaf2a445d5e54d0d3735a761394cc8cc34ee5e30c994a8a55448512d80aa2a98287e92a21c5d0558c3c4edf2829464ca5641c672a505618a921420d5211a409122d41c6f20d5f3d010caeadd0e4615caf4191eb12545ec54a0b432b857b7a8e2f1b045cdc771fc5491660a6529978accdc2f98640ca4995192f58852b041f516b14a60a08d98898d3c814dd5935a86a3038a14ad546622a51d3eac5058bc0c31a0621e43c7986abc8340ca92544ec5f91906a34c8ad2470f20a58abc8340c2faa260a8e2f27 (by decide +kernel)) (br 130 (br 147 
(chk 6 3 2 2 5 11 0x0485031210f323589829906720d7212d41c8d1b265620af6f24c8d518a548d5e60c5c2e4af418794a64652982d1 (by decide +kernel)) 
(chk 8 3 4 2 5 15 0x014a8308b45d1222ca952ae44052f4e48ba6e9cd0d4ac32c4315263cb042af17265865256260a7211780b0cb1344c1a19171fcc162c8c11ad126b2142a728c87711241d0c379f47f5487f1166199c19d52a190717153075c83f8faa92658a2144d917a1a33231fc48d524dc1d624d51945c429e5831b07f61906a3ade1415469a9c9830fa180c39ad8cef6f45c4d706b7a2f210a548539c1c3e461dd071473790683b442a56f96a6a95906a38a9a1c5e36af20ea1826f35aa8fa54a1a968468e244933213058a4d6732308d6196260a1b43ab837cd48329e95c1c4691e378a541983178da8c8b92954586504c3046c85863162f235c89cc842b73761936a3d045366e9aa431706f3ea2e47a154a4347d082a5588a526c9ac5c47b14869e58303 (by decide +kernel))) (br 140 
(chk 7 4 2 3 5 15 0x019c2e5166190f15a61a2c50672af454a928d1b2f20c15b034d6821e4952a586cd0a59ba8e0b96aa828b9dc844ed162072928d3b0a343c9b09894543a091e6e8b41ac52714a408a912240a951a608930a55d68628691cfd164fd4657822d523ca1ea581a0d621868d668af28d232c64e295313044593f305473b1718189d5195e405412bd1a66c8e4317 (by decide +kernel)) (br 70 
(chk 8 4 2 2 6 13 0x022f1b12933a2f0319d40d2b50e2e97c3c951394e99a16ccd4548ba461e22a90b0cfe4851b24315335161872916b90ac2ac91691c5e06b90ce81a1e12191a2daa22f1b2647f40c83a2e6b0b2418fa287174bcd70f61aa40a1cde8281c3d07458819323c91719e462ea2c7c9fe424aab43e499a092b19d8621a90c543090238ce4a907cca6824cb3450533279192b15c256b695a024059b238babc282af294a9aba0618657ca53b0ea334a940e529dcdcce42d57334a946d21839032664e4044d543404af574fc808ad49c9d031528a9ae2ea3 (by decide +kernel)) 
(chk 8 5 3 4 6 15 0x009d858e24dac4b9093ac4ea0e24dac4954c89b95d86242c32549693ab18b96c0d6c39b8ee19ad5568d55c915136a8a86f958915939fc2e4145624a9dd273a94d4ad27484a1ac682618431ad278babc9d8578b93230d234ec612b4b99094340c52a2a4ec57a1a073728296c5d628b0678ba5e908a8a431750495a4e81a2e90a95724ec6aa9e909f40c7273f535339071726e90a2e8b5687e972570813f98222c4ad313fa0e6e33a463464f3b08693847cd5434c498a6b2781903282fd418571c48b49c5d62344a0d352705756e4641c5d5e25537095529734d052c0c853366a57515336871761893c843bbe44d89b4191548d211ed172472781ac4c12bc1b6c29ab0d3279 (by decide +kernel))))))) (br 87 (br 85 (br 139 
(chk 7 3 3 4 4 13 0x030d2728c51d8651c6c1b941129a5c5458441932b198c3c6091235c6c1dcd641c9ca096295ad819c3c4321e733341624ac3e6294c551b27b27a3d0c1ac359bcc908d58a424a89d2c495359deb69bc8c4868f13 (by decide +kernel)) 
(chk 8 4 3 2 5 19 0x094b44b3c8c0fe63415a211ef92556b1b22a0ab8e66b414b18eb441fda2b50fe838784750fa5d6c21ed1436974328c4c90f2c54319d2a0f931ad54130cff679187b12952e2a55d937c8b530d4191957979fe261f2d10b57c9a2475467f24639a266b8d89492991b44247138aa6af91a27ec357b859dc318363e5862648939cac475290c6619fda230d1d868454c7be7267f89a421413b9fd5b139add8e4660d231a20a92ccbe4287d6e5621b5d334fd43d875ed2b85cdc8e90f5761a414fd4a5a202198da3678a8435877b85897b443b9153fd9e261de96456420979630f4a4ee2946782b441869ca6a33de6b7218d9210cf1b336574707f95a1635820aa54c6563bb4521419461dcb50299dcd685b4646246774ae8727 (by decide +kernel))) (br 100 
(chk 8 5 2 3 6 15 0x01f4719f8772c6ba8b27e1f483cbd1335a641f46d13e0258a0e93c141bd36469023688161915549292ba48e0e4e4b528e4e4e61f6115251cc51503f8750f26c6f3bb05320f67d42ca3488911321bd226d29a82932c115d4ad1328677a39ed170d10b91a3a978458e6b14f52f25f131224d95245c8e1e1d62a25a61d2d392a69a29b2d52d15152c38dbe49f899a5a3260a56256b3d7c8b91a8e48c294b8c4cb1235533f7e89e96282d0c50e7aadc8e1e28c990a546922f92867ea2c50e9694a628f08f58a0aa2aa6360c69bc8c4687152c8d4595215d63438a87723c169a9d2e8e91c14b128e4f17 (by decide +kernel)) (br 130 
(chk 7 3 3 2 4 12 0x01538da4f071324052b8bc8c2648d4492a121133673ba2f6f4de4683b0c235524d9323d94b1293a906a95443fa8f1b12b2783ac443d194a896c3d1d22c7558b04204358ce951f434519a3a3c1bd0283318c162810a249922c2269a37a724592a835491943c8ba54a922d1aa5 (by decide +kernel)) (br 90 
(chk 7 3 3 2 6 14 0x12120287c5c22e8151c7420d3a4aca442c8b2250220440c2d2af924222e86c3d1d48487be496991a220e8da8691cad272971d9482ba0e8790f91a863da2a8d4643dc9e2e43c954cac411ed190946978586b71725f29455274e54d46823d03178c8f94bd4d26616a5 (by decide +kernel)) 
(chk 8 4 2 3 5 16 0x1271dc0ee43549164aac41f3295293258a4293d042a4548869cd9cee4866e10d7ed6e0e4ad5710d9fcde16c311549ca33360258c5c4e92a09d68d7c8b588f94854a12a3dd043c94746d234ae7a18e42a50756891695ac50629444e42951f34d2c51a2048f0c627b4d9ba544fcb14acce83282162a933a3586254619fc7c8f6919931ece7351237ca570b26c90a0298921a08735049548d6261a3532282434f29920c41932d19389bcac15e36c312a255864f5356a96229473334952c4c346823e7a6b098cf54a8aa4e950868d0f6b141d0c2948d1acee485671fb4127a49ca998a8290a94468f2a095f37ac6b7238bc3c066963374a53a2c48946aa49b8a52251a11c89418a594a558614a7728263152408c386d34a0ca5162a4a3274c4a544b48fa5a4289a94a3aae96a4241a1ec321e89889a9693d0d4a9898291ac62f19 (by decide +kernel)))))) (br 69 
(chk 8 4 2 3 5 14 0x045cc64da9460ac4a30b2a906326ca9529aa6706f4d8ae519e42423692b194154a40c1354a21a768d8d719414a18c1a0aa352851c662a454fe2a5f2575884aa3282ac451e7ea561a0c4d90623a6f1747b1fc5493657073a399c1f552408ba3885d3fa0d624141f4ae378da224b1206321f51d54964829622e99c818b120632835287f07fa18ca38a0d32b5119218d62ba36020cb2b144dfb173e54a4c886d1d3621a4087d25562c31ec633f8571fc811ec3f4de3dac55246c3b95709e98cac7ec6caf831fd46c9 (by decide +kernel)) (br 81 
(chk 8 4 3 2 6 14 0x01f290a56b512b37a2a31b0c41c0c8da568186b1d46316a46d2920cab7c8812ae1b57040b0d5703858b530d26670c1d5cde4486f40431975052023390b7ca06a520ab15a8287150cd873716c25b0b7c9826f64862a24953043390aa50f9305022c526528bab510b304a5ab9bd5677086aac8310a4085f8692a9340c40c52cad0db3c2d6b27162618648c959e366aa066f30c8d9124b49d1024ac6d4a5c52b4048db25f26094b8a9354c60657c19561195a8cc6f10a37a96ab20a6085593e96262ab2964f2b081296962046f55c052717 (by decide +kernel)) (br 147 
(chk 8 3 2 2 5 16 0x0009333a350b0568ae4c111b338e62e8689829099d2615e0685ad420da209f3b4a51d14b2b4c56a10f549268582947105a19cc5292a8da0a2d51546d3139a4e2e21e82aa47721e41a4c1d4833da55322f298d1c546628c8f243d1d5aa0a7b8181f5024a84ca54e681ad582b13543fa160834092a5892f85ad61a0c639ad55211d2556a638bb2420ccd504fe23b1521ea522ab1305a20f22a8d16092b18c436870f46c9533a4c24c7f2c6568342d6a27a8dae6678b8c10fe58982992d606ab (by decide +kernel)) (br 129 
(chk 8 5 3 3 5 18 0x04db0418d1942cce8d20c90a6a19c8d1dcea217372741757c92cf23d93a7708346a54c14c84ea349abf62e4553142cc10a52049546b0c1ee7e60a63178c8254dec120c7f82ac42751a6a887c55628284fda28d52ae44c47b18c99a38fe8583da2b171f44fc9685a64b946894a9e854e5171034d8286f8caa40ea46cee513f9823c85c94a40982304815899b470ee46c2cce11566a62b1254a9294910eec168840a26219524aa16671acde46cc11e483245324d51d46c1b91d2342a4824aa9421cc4911fa548a246ac498962c133d1e2eab064cf28e87f8d98277558574c49ea2a98c3c3e4fe1373f46cf93049d3bc756250d2b2b321147a1cc4a922b0b0c1274ef1d4c82da32879642c95c58c2d4a2c45295d0643c5b1139f9190b241ac42c906a539d1e2eb5 (by decide +kernel)) (br 57 
(chk 7 4 2 2 5 12 0x014b2b54d2118e8eb530c52b4424d6a24c5b588b52c5867708d5295250c254ce935a81c51a950dea91ad93170f94c87c9a3674ad624e90b24c95528932d55210b24d2ab10f94aad4c30c331a16d133852ad40698a92d3252a0ab1344ee2144688d4aa323bac413249a55154694a25632b50528f67ca4d155899235aa62f0f (by decide +kernel)) 
(chk 8 5 3 3 5 18 0x0294ab3443e68212ab12a53255c4c15c7b42d625ca0c4692a668a18b7174187cd04b5898cd15f7cc4d8611953552409f23192ab520a4a8fd4ac4f4955ad0d631730d2609382851d0b0568ae4499064dae2b5041a3c64950cd498312a93362e9387a0a8a84ad1e32b101f3214e50a66d1e1e8ca0a5c53ac305718df28b986c98d814a8ead4c6335874344c8aa431b4ac475058d91729458be4432428ed8d132624a902908851ddf31b5a9a2935582c4c38bc3cd12acd62d4559263452b618d18dac5138599c0f94c902265a2204953451b0f415621328291a40c3c1dd3b414991ee1eb15a816a9387a0ab154833cfc2c5f20d128a0ab133c6d060fab512a4db0c7c8cf1b6484150b44d86634ac2c4813045d26526770c62d461be45aa1e3a986d13bc6d567f (by decide +kernel))))))))))) (br 131 (br 141 
(chk 8 4 3 3 5 15 0x09cbe414351aca3a3369a5b551378832c49b142a77c854a6c475295854fa8932a113ec59085891e838bcb44d82149b50a3ea927a9fb153e3446893e3459ab7d0c9515ea90a927c73a8a9c2568ba848eb468653e6c9b4184a8a147d535126c26ca754e1cdf050d1314838299225af92e4d13391708d9cc147cb254622e95aa4f925424289143394b5492734547d524ac1426df21bc9b4c4a31cc46a0d5228d2ac953d7c172509375b8299a5186892a4da4e86345fa24ca326d8a1a2cd4e54928e161fa5ee6685a84933155e0a9336be7e99c4aabc8ba8d4f23 (by decide +kernel)) (br 77 
(chk 8 5 3 2 6 17 0x0812345090a5abe50500b9faae2d5051d4de8b15b5bd6b2d63e29b2d414d512b47616999154a9620fac925a97c74b18991d82cfd5291814194ad454cb42a7070595cfc51d2b4e6526a84a9832b4053982ccc99c8e424dd212fa4e6532d4142c4a14b52f25ec99492b555514e4c182ccc94a9b238688ea9b2b0b52beb6cb657210a99696a4a68a4b4a54a4b54a929589833348df29712a0b6cce1a8fa544552a8d6492d255050798fa2a96a52909392a46d255014ae0b3312a7cc4d2e1f29791a9c429322533322a1f50a795a9299183090a529533348e0a9f (by decide +kernel)) (br 69 
(chk 7 5 2 2 6 14 0x0564fd4baa4b10e241abc95901106af14a60a7e67050e24490b3f4a9234b28085485d3b964d62c495c1430a0ad5419330419c46386a267cc2c41aa44aa468bbf52e2d48d0e242aa499a7e2659b0b02a68b2341bf53ea112d50cfd95905898fd419054842fa5b2b20c46a17019983ccb537133a1c152320c82a8d3eb9129509014e60a1f24ba865a21a8122aa125e8997297858959335ca5dfa8f (by decide +kernel)) (br 81 
(chk 7 5 2 3 5 12 0x0129969922ca3a5886789a5c949294f89b88f4aa85928e93391c349192d44d3f4a542f906b29f0e828c548462a9e46315399b94125b370c94a9419b952a1137948eab90679684698c9964a9ca08c532aa990a87059f81dd0ac52c44faa50b2523a89ba5a3aa54c15088f1dca95a8a1829bc8290a629514a5720c694a0a54d15422a48d5050b3f52a60a5e672b (by decide +kernel)) (br 133 
(chk 7 3 2 2 6 14 0x05150d4bc89858a8b2995a1aa111395962b9141898f944c95096a6ea697c83334e26aa3aa95082532f4f90658cb44fd05733f13f334ee8984a673611ab37091a827720d2a4a51d54cac369121c65e12e9b9dc834a89958c3495aae9ba7e9989958a26f9508a6a553720da20cab46954de1a8981c52eb144df2a13451eaf (by decide +kernel)) (br 149 
(chk 8 4 2 2 5 14 0x0066c5d4f2d1234168ab6a7aa888948ca12965aa919a4bd4533462653232e32d504b52830590b1462d0c548cd2a592139ad906a134408e6b50a549ca9e46fd0732a542628c5285134791a3f4b150cc92d458c1506334a920cb19b8629527eca54d30450a5505378c92e539334b134423eb946d0c68a7a53aca09f9089fa09deb6969414a68ac514d264b196a0a948951bcb12b3053daa45365a94bf52f332da9984b6ba53b1482a7296aa4fd3788ecb521504a6a0aa1ccd064742c572a89051d52a4f93368a348984c97253c16421be5ac5071378b2989264cc669924aa9cf6419214c81ee1aa758aa4afa825054d96bf52f3f (by decide +kernel)) 
(chk 7 5 2 3 4 13 0x02a462a727ea87230a19987ea853244906c919282825f294c495869f2c91414167e832a231833a02649def6325219fd6c3ba271799868ccca6a5ea28572350d3f050c354164852666a1a8a3f543236737b91d6d5e7b (by decide +kernel)))))))) (br 83 (br 81 
(chk 8 5 3 4 5 16 0x1190fd5091b1748c1f4814b949225314dd3913191bf5194693f4ac5550aa425e72f9082c0e2620497234234a6cfe4650aa425dfaa6c6426b4d9695f170cd3e4a14b98c18d2e4e91a3d9bc5892126aa15355260c165611231a5c8d4d99c33532508cd4484ba0640cc68d4089c824ccd370d047a7f4d95c6426e6f15105a8a33034a85512d139b0c34e213386cfd2d98a2a950328c67b50a3422a6346a05521fc9b2a4435034b51d95936637c8c1224811aa548a97ecae2ec9099416729982e8d30523439a66428a92b09b4551da6ccdf248d351372f0c69590511b359cd2d52135306674d8bc044d5175492a2a4b14d5298c831889a56679faa495828479423999a81a2a950732f8f6a912ba5c5d9225a62a3a66b25f214e471b (by decide +kernel)) (br 141 (br 143 
(chk 6 3 2 2 4 11 0x1054c4992328299b2b2acd13e4a90fd578fe2260a4c8b1335f2830fe26a9092a7f8c81bdbca89fc8382a7c7e9524c5194e42c5fa7f8195e15f2d335f2c9 (by decide +kernel)) (br 137 
(chk 6 4 1 3 5 13 0x0044caebe94aa495405390de1aaa12c50154885689824ac152d08d9f982628829333f4a863414234fa9954866cfd2b52450ce466933357cc3c8a92a296067caac319298191e959f2c9 (by decide +kernel)) (br 173 
(chk 7 3 2 2 5 14 0x13532e272a6a7b6733898a65531d051a9a968ba0c9507ccc4a19a98a1353391d9a9f1522642850a58aa4d10de66cac284cd26553392acce0cd54a849b1f43eb147f305514f895a728b99c529fd07050fe52d2948d3981a625453e414b154531549f212352e9a4fcc5294153d4ab244099227e91a9a9a9facd2c5526252a2a4cd4d46292350a14ab3053f19 (by decide +kernel)) 
(chk 8 3 3 2 5 14 0x00c5aa60a3fe1c2648529881a65297ec8c0ee3a9c8ff5f05380d2c1318bd7d1a45dfa0934f93f7c94d8a27e19c763fe2d530f20a414a694c64669514a84ca726d0fe81256060ec7b1fd52254cd7cb243053e8b9f2ab058aa50a3f48110a7eaa417a2e77338772049f398d12a49f3f8162a93fcfc3f94248d3f87c5e968312152ede9c8a5893429f27913a96a7a55c861e0f290a7e322067c9e592285351429fa9b0318a29681a3cfe4d4a142b448ca06c1828a11f450cfd5245c8526487a341fc73305032151f0510f2027b39a8481b24ab4a882b4464c0c9894a64a5482956c112d3f93642be42648d3eaa5621524aa964715210aa144a0ca5b249aa0242c3cab21e94a32339933f14d2ae1e64be59b2b (by decide +kernel))))) (br 106 
(chk 8 5 2 3 5 18 0x01ad328bd6c2bd671fcee8bd2ca5cfc5acf70f19a48ca97ea2e4652d504b5d7c999092a11e27cc923485979ac31a3246933214144653ecd10a7e8258f6634152e4e445c96971bd5e22eaf4149946a5419cf666a0a4a921544b5cc65ea9878835349c8a54ac844abf411eaf4c52a97c3c2752ea9a588cce52f097d2c9f8c9215461acd09608f65c7b8798d2e9509512e33a855262a33059fcac5155e3984ad173daa49f66823497216564acf70f27c54a2ec94a8a120c1ed02669524aa5e421392bd0f4acf6a927e0a4351711711d454855e6b2564fc14ce52d3f27e5f330a17c91a4a8c9549194ae7e0f6814e44191aa92569630418cb68291a9526af90b8a85614b45091b21464953da5ea987843d1a41d2cff1302666380a552e9b (by decide +kernel)) (br 126 (br 79 
(chk 6 3 1 2 5 11 0x09791e5284c5321e4da52cbc91b34ce60cac2644c9cc27485334ceab9587947d37030319566494b0f3065e7f (by decide +kernel)) (br 74 
(chk 5 4 1 1 4 9 0x011a234c145e566310323656ab07f21656a5936558c629a60cae2e4b (by decide +kernel)) 
(chk 8 5 4 3 6 15 0x01825d4c90a46864a3562970b11f5422c51a4b5234cabc23e6a2ac9d4b54997a3291839c3c45542af20cd60fe57a348509999d0aab5890f15ba8a833314d9592d12b47b250f99cf53f07b958649e52e39d2c19c8328423e66c925b1948d3f4b95f138ba046092b3188f8b88e89d9cc4c94a3a4be7266c8c2154260830cad02304814d49aa9a40cad5658a2f0f1564a4ab2356266c642962651d3f0f32b878818c99a633391f4e43e94a5096297132588e240a6c2046d28471949328ba35930306799a0640c972362620d332733f45c5899b0309d4ca2eaf9194b1473190a46a469fc4c48ede07f4692e60dbe621ed3125cc19a833a344c4ce9958cac3052395c5e1ed12328b9321ec17e063454b5346345e1e8ca34465391f63a9a90f46a8446932c9358974ac2bc9599d428d2659a26498a328d08333a1562a9 (by decide +kernel)))) 
(chk 8 6 3 2 6 13 0x12b1ad2d0cd4b9dc20b334fd2e4c61e91b445860a1e4671f48d1fd930310f55842c3e569f21e23b33ada7ea59013449d435319593744c98a732b4fe0640d0f131504ce21a80c8d3187cad5b4fd3f3513f44d23b0a568089598827b239593e64c0c80a62af13952d214fe570f468cd43c91a069fd2c668b14de1f2b4baa41e4652acce5492b44cab0c564a0a55c0cfe9b087a549f3e4ba27c77349622aaab40896a5c1847a39a3c8127c81850c0c979786b40a7436a0616c7b87812e1f2b1ed2e953183ea9b032bca6a068ba040fa25a5d922947b3251787a5481a7e3211597a664be270f07d6486b206428fb2f3c962670429e4b18ea1a4e84ae3e89cb4259930d4a82547f4d3ea5d3605145d0a21e974a8fa4b03ccae1e6712f95b24214ab95a7cfec1 (by decide +kernel)))))) (br 141 (br 139 
(chk 7 4 2 2 4 12 0x05590a669dc4143f4cd4d4a99694b82ab6a13babc415424150a2a34d135a8a92c118af9a5882a1e96a9280d359a43d3d9884a946a114226a5ca92b12550a66c3ca6a3aa483fb24ab94a6b4b14d9e99a99a929ac16868f (by decide +kernel)) (br 87 
(chk 7 4 2 2 5 15 0x06ad1c4f91a4648d20c90a0a5286d0972b454ea41a544ce6a33466c650595a7c226d54b4f6369124aa0aa910b9695289be5423048368a46771925592b0368c2754a9f27719d420cdab99c3bc151f4ada24ac95be5068f (by decide +kernel)) 
(chk 8 5 3 2 5 16 0x00c528eae56cfe7c83728c429fc671826692b4795aad231054acce20a2067f559e4ee2d43f9dd2a9b0a596a1e8c8f99083e687574ad050f2828d54a9fcee8316a64936589a24a9432d44a5424da96455071f4585acac7527e060b1335f216347335a282d0c284b52ae8e4ccc92ad294e5357cc4c41627030af906a6a963255cacce07321542a520a4dac4ab8f9254fe33ad4aba8c4688b5084151642a854a2848d26d623e54644cb905948531819f31d254908c526df3015ad2c12d0123f0523e75459bc0ea2a93cf93f5194050b45957518295312c4a3033e4d13f93e206a52c5353352d414f933aacee8f (by decide +kernel)))) (br 65 
(chk 8 4 2 3 5 17 0x0095c3df282a740798ba5c7340a94464d682937499214baa44850595a7c45c4e5179591635be419cd6a5102548ce484cd3b9ed5e13595ccc0ea90d2d330ee561dcf71f13d484ae4aa9466a0a1218f93cea08a309d52aa94b819df25292aaf1524b4f24aa5c57a267785a8408bcce3e7b12a2554a54cad0b0da8b4b8970da8b1fd3eb911f1e64218d2a3a84ae663fa3ea98293e9b1154585ca2c87b44ce52868a3d2b1134ad427722c9557842875a3ac494a642e28127e95b24a54d49989962a915e4668e284b15494153414b4d2c5291aaa096347a595f1948d0f95a544cc8b55e46d14b92b2648f266ab4f8a127d332968fa3c8ca5a2bd5691c4c0b149e9c96dccf64583d8e63f9169727e1e12d4b9174b56e6650d2357cae2efd (by decide +kernel)) (br 77 (br 79 
(chk 6 4 2 2 5 12 0x026737358f20c199cde0a8b079a3a0a15723d163fb54ab304295aa47d82799b805c99304ef2f4ac0c4f495a3a0a42c8193382a424ab066e12d5290a4ab06570f (by decide +kernel)) (br 75 (br 81 
(chk 8 4 3 2 5 15 0x023f01064ca537a8a0a484eb2b16f1349ca633f09b2b968891d4818e9398a895ca5874551947450e73137e91d2df2b3e86accc3f9aa9ca5b2b44e4248452e5b2b8faa4324c14a83ac4d1e2474b485298f89f8772533f96a3a95c2d1f0956a8ea324759ca53339bc345a98244d1f23f2d272608e24092a42cde1a4051d26729133549aa753ebe489854965721f4f22662c9dc95224814dc7d60886993372727ecac1f66e97aaf0b234cf03 (by decide +kernel)) 
(chk 8 6 3 3 5 15 0x0852d41a48181a747c89d409930d1f52d15552a6a2ad3995a3e7cc841f2ab224a58e94d3e9e481a26216aa4494240e3ea1a5a22422cd2851961a1bc7119d434ec14908ee8684b40ac43b8c25c86143cc91654a40877185629510252a3e6483f92c67325564f49e99c7d0c991c7d1309d23f2355b44f223c4d51a77204504ea98a3e05070f1d91aad1ad112d4a495aff194eaa494a324a51b0d5883054a4095658c3cb78f6754abf431a668f81b4ce64c0cf93c854b25214a9034b47f232a1a2c95142648cea982877254ead5 (by decide +kernel))) 
(chk 7 4 3 2 7 12 0x0608ae4cd2b06389962f933c3c3b83ac84c9ab8898ea771bc588a5215926acde7e1bcce2d42d6ae992c4755344c9e43066f0587a2c339293c8ea46844a848d0ce4f528c13f48d5883c9dc14475234d6588f26755827b056b0321a50890d5d0d204de5a8591d437a670d22699be437c0cee10322b3345cdccea3 (by decide +kernel)))) (br 71 (br 126 
(chk 8 5 2 4 5 15 0x022f0f3249aa5a8788e93f4143cc18baac8e91764a1f4b26a3461e9fa5a64a96518c94bc2c12a5ce5e3296a96474254b13360657c652da3886cb428e064ac652e02fa5eda6093ea152592282d117258956951630b878ab2bc2c4958795e1da94a314264956c13060b93cd34c1344950fea3a5864a5b4d0d14ad0464ca4969934999a5e2f2b1461298ba1aa13a93e071254814bd2c9494595a7255c0cc52e49f8c84b98228cbea164c7c4e61a1478ea1b4b4ae1e2e41834750657038c9920a152da48692a58a8315305560a5a66c196a7f1d46418389a5cac4fc815f53350b262f13 (by decide +kernel)) (br 106 
(chk 7 4 2 2 6 13 0x10f0b98bccc52c0c40cc952919182a50a54a9027cabd4218aa31bc45d82a10cf0f235732b1031cd4a2055e7b14a5ca064dc47cc719075484f64a9c490a5e4854a82946c505d31502878e23692a1ed1ab995a5c3c92e25a66a071719c971724e9c460c8bd1ccd9590f8993b19508fe8b113475420c1579730d23ef99682349d50a561e47d0f14b19476070b (by decide +kernel)) (br 96 
(chk 8 4 2 3 5 17 0x00758ea7295c14813e4b132421b4b50cb419d1745a5626f3324e9658c3c649f21a333829621a31d4352d8fa5c0ea82ae50aab097284ea409625588ba3a5191751e568191751e2622c6b9ba84a194344d1617289ccca395a5c2063a368d642aacc73511d408813c8a237847502852955622695d1d1f4b815f2b4aa3a908f50d27543190ab878ab0a23c95642cac4e92a274952ca5d727f0255f295cb50d2751d0ab45a3b130eaa35088b21a8195d724749d0b54094a4aae52f0b (by decide +kernel)) 
(chk 7 5 2 2 6 12 0x1154848590b95c3c8fa26434792c51355ccf334fc55e964f8752ac9f1dc98a2ca59b88a94aab2c4cf0321a80a423a9152d47716a4fcef03628ab2573507199d0c4769a90a2b0168a5c2070b22e6e26e4853340d568912d558de62a94ee055408ba38ad433aac9b8ce40c2e4de8ecde1655a848d9c85350b50a040c72b5ca54f9273034ba2ea3 (by decide +kernel))))) (br 79 
(chk 7 3 1 2 5 13 0x099abd032e423c5ca32061fa60946af04bbf4c12142e314c151ccc28cd703559030979c55e5cbf47ea8e163f43191a3386760897264c190829a55177ea8451d2e9bcfc9f92a2a46b6a88c973477e9193f47eae58303117484ce25b17335fa9bccc9fa062543b294d54b9332d46b1bc7eaad0162a8e5677 (by decide +kernel)) (br 75 
(chk 8 4 2 4 6 15 0x03f4c12160c6a51c58225445a56545a28692ab17e86754812b45e5a9fa42753eaa546a1152558ab28dfa42b14578f920317a5880982ab0f75b4dc304f651c5e663f43d956324e2c10fd28cc1c59e606286d10e23ab04388595c9a23a92afd458af4346a932f91425c947038592127e5093f90a02c527e23e9ba8672a3152818f95294680880b146342c242718fa16af0a33a8ce66aa5424a841606908c68b9166740572d50b52152f4849586a3e3f84351d9998c354f63a9267148542c115e66aa219a5890a71509510d529526a122cb1293335c92afd9588e9650d4e4a1a3e3f92a4750586b0496a32fd05f47e6622e4ad1796a3f339a9268c8146991d6730d3e61647c9342d5212aa52642950d2a4953da56256167512a4cac452a4dfaa1152a0a6a9fa464347d6087f273237eb462677 (by decide +kernel)) 
(chk 7 5 3 2 5 12 0x00c148d4337344509fb17242999521eca53f62e68c7c46889a670d21a3e4891d672a307b89a6e7c828e6f2b11b1390b5422e3238b049ca668b9522a626fd5084cb04d5234368c2608e2185aa519d52a48d0b0a18ac4c2862691b0491bf5a277 (by decide +kernel)))))))))))))))) (br 103 (br 131 (br 129 (br 100 (br 134 
(chk 6 4 2 2 5 11 0x018db1983272dc2c48d27c5352a4fb2e4e95a773116e538b32fca725502988b70cd4f91a53c9c952135f588236be93c24952873324ea750ca4a794e5a9463c8b7264afce4a1cc582235631d (by decide +kernel)) 
(chk 8 4 2 4 4 15 0x0a122e9ca467ea8c92a669c9fa93b2c488915292613b599f48d2a28a8a6a4b51a0a8698c5c51a271d508368fe35a847b080c9c8d3788eced33495318b88ba3612a3568b124c8ec9c2064a18258cec8d8ea72fd539314ab1c5f90a528b75a93b1ed5a0819dafc9d902a1106284469658ead518669fb27126b7284213155ba4e4e5575463a7e8506c6fd92ced661474d2c44ca122a33b3facc5ba9c235465393ead9585290a8727c93226912643699a92a841267f265662be89d0caebf5d8a5264a71223facca311a93a7c1f69a45c7d469fa816585adacb15452508bd4527a68a1196b12651a2c55b414a8a12b4cb4e49cadc32c93286ce2ab3b524a76695b27058567579da72a38b8d8525a0bf64729 (by decide +kernel))) (br 145 (br 147 
(chk 8 3 2 2 6 15 0x129354b125339514426825ca8a5282844cac66b5fe445249535d9cb5a833d94a3a2fcb72e44993aa48fe52612b36a8ad47435a12b358cec265414f89d5393d418588369fd6e41a744cab443a543c867aba8248a7c27cd643a9c1fd328e8eaa35f8539725bd8ca3028cced15f93e5b8b753a751a4e441a0256a643f94e4392a51a34a52c51d5ab2ca48b155e9a9e9498e84853d2d6d62545092a57a09a36313f09948aea3a50d05394f572a28bf2549f0955facdaabb (by decide +kernel)) 
(chk 8 4 2 2 6 19 0x0569a24aad4bf0a13589395b0c4f90613b84d551d2b49535a56a313e53cce3f895c85454a546cb27aa4a8a8484f49547d49b1dad870d13299a56a9b0994961484c36aaeca9ac22d4cb30f0f390b903ce0daab328ca79ea4a14eabc34468264cb29ca346ac61b4d2de65c74a598812556e1eb124ca728da240868c751a4aa745f9762b6952664a40d14528bf8e962d5a08c3186a71229ea8ab9282ad1311764592295a291f2cd319e861a8a9515b71a0afe52103631415f8bf4692a9d0bf21c9546ae672fd0a39d840a651d274d54ac50cec8493ab3094c25a24e966a32d813a569224697cff630b54e90687658439dc3eb2c8fa1ab9094a8a917ea1aa70e2519325894e0ca66acd220de438ea9d28c9906d4ea526a97291122a77eafc2fccb2cad4294fd39946834582c6536308d4cb44ad212a316394a8576b7 (by decide +kernel))) (br 135 
(chk 8 3 2 3 7 18 0x04593261a1b3d1662bb4345987211664ac8b50c942ccd129c5ba868ba585a9ecc329c2e641d2d434ed7e5094e61a2ea66589f30cb5284a716229da2a0a34166d110650a2cc34e94e1751b591065051a508bb22cfea51394f5434596650adc5a93a3c846d0cb73f5164f96f59a4d721a2346864698653d1ca186f4694f592ba544ae9e6765bd765e54e46a4c4e88b344c14c9421673b32c9da2c8d53ade1a4ed2126427a83599161164ca4c39add7e49d425c9974114216f85a0a7b2530daa24c29cb94993e2c4ad27d06fd153344b9285868d13b5091ab70b12a8d130cf2bb63c749e8a72c4a130e422fc398a13fad43fa76b329cc30b33fa2c53a345097e4396653916b74e94130cb71962ecb34c859d0cb745987216a8932ecad2cc49add8ef9 (by decide +kernel)) (br 95 (br 165 
(chk 7 3 2 3 5 13 0x02dd5a80c5c92a4280a2f3d4c53311f4556eaa8a09725994f512646abf6022dc2ccb69316ecb28d5b2f0b1c5d6ea8a6698cec9292547d6f391492d4a79782c94355549b694e48cbd16a083f8d650a4cac96e8b0fd1b4b7498aca0d160e643add969da981653a3a9624891e5091a8b32d72564b30874e9428b264544a15bcedab1d (by decide +kernel)) 
(chk 8 3 2 3 6 18 0x08b09d285022ecc64e5511063792249ceccb2ecad2751a4351f4ed160bb236d6992d49d4cc5096a46a2e8650d511592867709204912b4fe15b6b0da409aa46c244195acb2764893a6aa2d6f2908b54d1a32e5e56c11ab5b6c8513a192923676f927614d9392726652869ab3b2ef2f49894aa2869ab3b1492165ecb5b95d3449dade86acc74a1a4a4e63e494426d6f928d1d0ad5b5f294a3a0d125a4c81beab27f22e42525356521b63a2525b474475254e4b69d599454a49d51adc939aa56a728ea36762428e915474d59dd0c9daaa9ca3a14637206868d2761cd5547d22274a7234b54c63a1468d266024ed1d4be72b71434ceb6fd459254a4ac89f4684c9227f29c8b5bcbd3117d9488e9f5534c56e5193f2727333659433f4519324248d1d49f10ef94751e2b54327d336a88d214ad5ca4d7741 (by decide +kernel))) 
(chk 7 4 2 3 5 13 0x0931cd2f0f2d127a8eae468a7490a3acb0a557e7624ca55da564589308aa4cad2eebe791a29d22d1b430aa9d9459597623415521b18a18491352aed3b32e528ec9c5093246909518a15d87d1b596083408e68d1b48f1f51617345ca63a4e9090da49a755ab717d8e84c5f252c045cc74ad5ae861173fa0c32c8fa9c744e92b11e6d49ab56f4b (by decide +kernel)))))) (br 135 (br 145 (br 134 
(chk 8 3 2 2 5 15 0x0fd2dc425332beabd76621e6922aab73f49545ceccc8b716299bd95a57d334a9729b09b5b93da1cac4ed0a0f2ad254b92c5365980ff6f58cc5fa0bfaeced6e5786495e5a91a58cc4ad91a5a8a723667494ec998c92345b2bcb15396b3d93b2c2d67a98865cc55b7e8988969d48baea64d12d6865653d56c9894268d7676095a6cc53d326660b9a1dbd5b4ec52566659384d9a331075a1a9b274eeae15d98972acd0e56bb0a74d96a4a966958468e7312cb492e68651c2ee5a2fc42a35aaa6cc5fac3 (by decide +kernel)) 
(chk 8 3 3 2 5 18 0x020a85244b72c56526484927a588b11d9396f4b4ed4c4d852a0d6e93a66b9084932d52c6474ad5064e5b0875ba2ca09054292a569329b59828363256de5794e4f5416ac9cb726ca085ac9d66b922d9626cb9284952cc0776f55d410851c5724ea6d174361861a7c4b46a8b284b306b27cb34c8a0d64b745986d55dc84142b75998615da0d0c4a845b0e869db7826d39599875f22c6354d5758743a9830d7695071458ad5dd0cb72cdab2b13913a8d4b44ebf516576562743f5725793b4b4ed2b5989f22c4facc4b64e2c5fa8e9169d6591d23576d1 (by decide +kernel))) (br 142 
(chk 7 3 3 2 5 16 0x04344dbe5512c4d10b322d26bf0a163a1a2bac73454b2f15d275365d9512444296e53c842a725484f9576969d96a4ee5e9d355661fa53dc52f0b72b4c1296765e54e2a650d2e4a9b14a0b97e937539db0ca898692aed8e31c1533fa74f65b94a4cacc50932bb68c4c5d8bb2c51613e58a0cc36883265e325630d35566324932cd377c8b31a33735626cb (by decide +kernel)) (br 130 
(chk 8 3 2 3 5 16 0x009d5b94e5898299be5252722dcfaa98a9926aca864a53b1c5044e9621fcd13d9aa5bc96960d0d0521b1886a5a63b249d504f72709da9a1a638f218e7d4348b42a6c63d26d510a488fe294b126c915365a4e94e45ade56b324e52852916b93568649d2649d664d8b1284a50a1a8962a094b27172a89427c8a18692a48a6c2e50d4db06661419396e4dcacf91419bb444d941c1b1c68d1e26bb1664d93a162d513a93cdc4ea6c5b926539370d1164e94d93ace5626c68c9c9cace66cb0c727d392ee56a89412ba9c9775114a4699a5d9820854994a60a72c7af8df2b085639f259c4d362ecaf2748b0855093b6b0b242a4c216726895924e42712942152d57d375da6e86c3 (by decide +kernel)) 
(chk 8 4 2 3 5 18 0x0c323498c352117219ac34696e59cac66a9a334a74bc9526e1a50d2726ca72dd3a22daa2dc5b95393d05474e53313a9396f2b151aca573b24e959326095a050ded53102cd84abb2f1324296e60a032b9e841cf5472a69908d10a9d2b6a660d04c729e4254c90a7697d7672274c7304ad99a6e264ec59cac8b4cc50ccd26c939d8b119249ced4799c3426d3e5894256a26c75d8469aa9bd449b26e6acccb70b1b1a662735126c99d352f2de1a265ab2b12659c84243559ba73136585da849d2fc214a74e9426092a5890d5da6d86f9 (by decide +kernel))))) (br 99 (br 100 (br 133 
(chk 8 3 2 3 7 13 0x011f3344c1bd2a4491749d154cd1a428892145090a23496a7295a09bc9ba96868891be5a1d48d1c4852562b1709537ccd5aa304b67695d5cde11344836c4d2539cb4254df154e696226254a12c53944e5a6f0aaa587328ca12465b259387b52c96aa289a1b8722e0fa812c42a8db2d284de95998ad28c7b2455eb3096a4f4b4de262bafd4b491304f24a8ad19a5192a1f495a5a2727296fd16652e264a8a72d11e4147d33495a9a5b379290d25439b043ea3c66a0a9c89c87cfa4ad2e669b (by decide +kernel)) 
(chk 8 3 2 3 5 14 0x12525a3e87f92a2a53c752f4a496c5d3325297a4b0935a45d27b89f28e94f50d2f12d378fd4ce2f4b1fa96a66a1ced2b569273f4815392a09ed2e2e5ee572d277090f9a5c9c52e5a8ebf52f255665252949cf92528ea5e9da5b2512b94a5f331024691d3e5793e92aa728256a76929251c45092353294ad94c25371312d475515053b92a524b62e24e96a772516e4797159c5e261845ac79959372561a96ca45455b255370514350c5e664ed294dc544fa26d1a529378bcac20ea2436528bcce12bb (by decide +kernel))) (br 130 (br 153 
(chk 7 3 2 2 5 13 0x04e513090b0d7248582528c12944e50d554cd9bb0cb3a8a6c2453929451cae272709b2cca1aa8de10a8f0853799a8b26ea31ecb32b252a6e561592948b50abc86ae45ccdea5acc50b06720c14d94654c8f374fc2c23542042a14e44a86d1f49f22c8d50c2c5092a9bac8a126cb1ad7274983c8da3391a90a154abb (by decide +kernel)) 
(chk 8 3 3 2 5 16 0x04bc4696f4b0b72c54224e96bb1413e9869b94e9b047a84a5898809234b2ed134dc899132799a48976a15191d234bb11a50a7c4deb252a3c55d2f50ce48ea726f6189f1ccbb2968b4dc7cc9497a6ec34d95f22622c9b244e69cd2d670b202a0893136a51415097b4dadd762bf495659a2dc9ba58859372529c29b0b306b2c32c7419ccac575655ae8249672a2a96a98a5a826b4ac2d741a5acc9c88d20d4e20e4a9b898b71395b92b412022354a1227d5bb445b92a27e4a9b08ecb69625aae94242c041bce71d276829586fa2863ebe6f9cace162d65bd053942c1f5426892713295772708b2956e9384e9164b141afa972726d662736355d2d33412a2752660d7ec62736352a6d8721 (by decide +kernel))) (br 133 
(chk 8 4 2 3 5 16 0x02e71301b54a588f35f4784697576c32be8992ab30a5afa6c4490223481afa8c5d9673322c4551e0566697c954049db0f1319ac3a1b33518951fd664e5166f11d51a266194a4bd1d4598227266976c350c28cbbaea2e68c4e5a3348aa8ab115a95a8c307594785f518eebb1023a94a9b075479464a4f94d95d5dc4e660fb132265895a80a3aa327c3462699aee4f3722611e5bc953345539565465d8d547424501359fc4aab211a37c756e40a8c564b73f91ebb1768b1129b4e65b4b (by decide +kernel)) 
(chk 8 5 2 3 5 16 0x0a1c545d99a4e4752ed466a879334a34dcb41470946a2e8e94a16b90af69ca2b29177172ab1d618a1dbd37276b71375d8fe5996f1796cac59c9c2df515ed4630d094da764853b05bd8e431747576126bb04aeb339518476b25d4a541295768d08361a529b1514a5762731d4a41f57717bdadc9095d41d0e5a2ed2d212f94be4f1323a282b345e5a05dd46826acb4a19362fa9dd454326e5b1d49c93be6274b1295da262568bcdc4850620e2e54441c5e6e7caed1a14654c52d0e6f294ed2f4d85dca64f33 (by decide +kernel))))) (br 147 (br 149 
(chk 8 4 2 2 5 15 0x14552d4d2eca68b5acd4d2ee822ee96b531650cdcb3913a094aa69aa50496c4cb5b366e25a8699a25b4152844e6e2c61ad12756ea30b76892a4f94abb29a44e82b35ac2c9b842da2a32ecb30555d96693137435a2b75ac742555e139a0cdd452835351860a4aa0ad65babca9a82a2aaa5049b5289bb449d5ba8e164dd4d24c304d12c61a2749e939a6a055f8f5ac68add9609cae280d8d2d40e3c4365a4eadc27682a1a1aa29414956ea99fcc792621b392a725092d050249b56e6af52d66534a0a9aad896d054daf84dcd5a0a9b5fc7892cb4c1136afb5a4c25b37514c124caf68936b70c15ca95770511e3fa12579414e6262b4aab355d8585a94e6091f398283face3a20aa315e2549696a8f5549f51c2ccb09f4cd4147499a6d0947aee6e29ccb2ec53976f91059ca630b4761ac9 (by decide +kernel)) (br 124 
(chk 8 4 2 4 5 14 0x02be0a632fcb5a96b320a90836d753da0c0452ca5a02b528e829b936ad266ad966a0ce49c84dacc54e96a3478a34e4af9bb2454d5e5f962568aecc456c950d4b5924f93913982992a5abe6627d014e49b20258a844956a60863569254fdf4125a9a3d5a46a5a19e1a27d6ac9080ad5a25f896a83393454b2793ab7518284dead2a219b45578b3a5e4cad4a196c0429f512760a96ce456a5a4eadc262a0d44afa9a1a92a5ac959c2c20d015993e64a825b94d4953d5154152e66192a2ace26bb (by decide +kernel)) (br 144 
(chk 7 4 3 2 5 14 0x02fc4fc152f25f39082abc7f6a962a093d5046b8e91d414a1133012b53654cb39a339404266ce282494696aad272a0c7420d5e2f94e9f08e8cd6a5bacd97230b5943299995d19cd5112af02bdaa8d2853e59a644692ad113e58ad42c4d5234cb090ad3193e2e5666aa8b4191aec59a72aa97627256ca459b54a285c4cb26d66ad4e6ca9ed0459aee4713 (by decide +kernel)) (br 134 (br 93 
(chk 7 3 2 3 5 14 0x0059e1d929bccc0e28d224b1284b50a4a7d325aa9e952cd925bc2c85c7485894dacc92c4c199c146484d94230d8cc616c8d2fca117e82d5d3e42cbf27cd503cd8e664b532b11322c52a5ca85662ae9f2aeb15a82bee34d12650841266af29515a22c49f234d1166a49961323 (by decide +kernel)) 
(chk 8 4 2 3 5 16 0x059c556a29cc1482cbc0b56493f094cc9eaccd1546533b2525fa0a1294b60a5aa925fa053e25ab59bd5a15e27967059c8a992941567392b56e2549f065906a9ce5494c4ce96898ccd495fa8cb2ad6149579f4bf2736199a6c2d65a2855eb364c2c6892a56a5aa497e2ab495ac4faaa4c56164ccd3620a416ae9f2d4a729a5395da4a5a9e88d29d3e0d25aa8cb14ab2428c4c96a95b392f53ab5964f4cb414a48aba7b2952676285366594e9f2ae53963a4a625093b84895588992bd36c90955259a12a96ac4a1c1ab5672309f5f99259aa22d4b314659b46162ce471d (by decide +kernel))) 
(chk 8 4 3 3 6 16 0x0a69aa4cc2c25a4ed2d3b2ee8299897b561323123aa90b2753ba0ca4a0ae2506471d08e85b93f415c65a8f2be169189ea5b232869196e56a77412aa97cce52c9039919924a525408c9474bea52a2cb41026f48f5e48e5e47696af2528ea7616b5050a05464c91327d2d1074d2854a17e9f5883f6cecb52c235fb3909cd9ede5ca8b2d15340a6e5cd3428d3eb1919234ed332cc859975305fadc5fa7cb385a7249891a7296ad65bafcb565d9c27d969ccbc59865cb5455b673139494d27d012ba0b7ae9667d23616204b92949f555974111332ec29ba86216b332c9fb3a472d2cf298295315320b372371e94ad49ba73232fc9badc829425fa964ea46b324c282a58297e16ebf4b5379da962bd372e646cb8e8b14a53b20a8ea4c27d052866e107432cd722125794228ca10734fa665b6794c8c31add76d1 (by decide +kernel)))))) (br 153 (br 145 
(chk 7 4 3 2 5 14 0x017b6195559a2c58e2e3554d4a61abb14d988c394a6ca39960b29ed9d1f5d8a68bb2b652b117656cc61a262cb26e86972bb68a3459a7a15b58ca61ac915346ce416a64cc6fe3265ea2a722aaa5cc4aad045ccb496ca4a0a533968895167a7aecad554514ad55d6260d241625adfcc10cb4f0a14ad35455d95b31262a785da54c12be92c986c2d21 (by decide +kernel)) (br 100 
(chk 8 3 3 3 6 14 0x015e255767eca42532d2ec914a95f0b27654c599422ce5b292264f91f3785859ca53b4c5376590b32d5e1432d4c423e16a184f4f95f370bf4fab65448f11b41058d44912e9332d4aca577171438ba3e92a5a0cb26e1737579255dbe4a8a16026ebb8b60c2e6e27c29491b699a9594cac12ab194856e9a1625f9477559e5282a2e60aee86252b13052f7e89926c508e63893619d62953044a70ea492a6093b96a622caa9a6d4f9ba8c589314e4a16089b97abe170d (by decide +kernel)) (br 95 
(chk 8 4 3 3 6 17 0x045d2f89a967b12944d2f3f51746b2c8ba1b3b21a59a6c2a29f908595545650d4d926318e29f14390aa686ce4fd9493950c9b829294bc147291029f1d61a9b25afd6580fd9693e8ec38b9668b23e898a8c850d24d36414b1286d108f4693658c344b6b2194b3264ad49c865206ad465a828fd41537acd8c9d8e6abd1c283634148e15a8d2649e938baec31936489394144a5254fa7248a05a20810df0f638b863c9b4095b292661a12245491aaa72d117d27d3994c3517458256528752c96d8c45d0a1325cb465a9cd65770b (by decide +kernel)) (br 90 
(chk 7 3 2 2 4 13 0x030ca3a96bb1468295a47d2b9c99a44d174ae9620d4b4142b0ad1cd1c4294628a4ca55d820d37a388991c834994abb4ac0e28345b0e868d049506a340886a84274a137accd127eaa54549415414b461a6e14182d75151624ab355f6b958a5932b328d5a4a455e5289c15419c850c153752d7612941aaa9cb451711a96ad611d832b045962b19a62e95aed4b0b (by decide +kernel)) (br 130 
(chk 8 4 2 2 6 14 0x028d173452b2722aa9f1ec15e83ac92652cacbbce6864ac294963799a9ca1a8b4db0ca593e9c8591830d090a1ab1295064fd4536cb12b22e9615e7537acc2053652849529aba0ca1574cd4f8b12949b10a4dacc6888359852e3d62a321a286baaf25a42885a0b0494ab2cd95894a82a3252af252b30b3a29222d745959bc94d645f652a5aa812aa0caeb252abc97a4a94acc95ae450a26c115395c36730b1454a53750a9608541a541b51e5c9292e4f6a11424aa7eb258889a84d114268d444f9225192918657c34b91a28f06e57c85425d468a11f4950635889648a4a5084b60d1d36296a127caf2144894260a6d261372145ca1095b065a4b6164591ab908d90a5650ca54abb (by decide +kernel)) 
(chk 8 3 3 3 6 15 0x14b1174865286a8256aec2ed1394a6c242599468394a5e89d0c344f95d8a32ec20d776144c810b0aeeb24094ad13e6c6346aa064513b9d646f4a903452942cd5e4db565612966a0cb92ee1b0b08b618176b24294a4995a5191f175d8711622c6522c690c5d0d46aee86544a31519092652a5651aed134d8a37c8bdce40dcad1727c4e517556b28b21a4356221b455798252a6c4a59a434aa945accad622658256a8c12b592952d506565fc8f8b8cd86aee1737 (by decide +kernel))))))) (br 165 (br 133 
(chk 7 4 2 3 4 14 0x0c913992a0258a822b291aed7e1737d514995a9932d2a65ca8b1502148d4e91ebf2b2107591837d4e88ed75599bcb44dd418e8a1cdd6f15519052345096a8291d416933712ab912b235db442cc9b96ea32ecc992be4504b1928a3648524fe4cc75612444ddf2529225988b4de3aa30a123ec61669511ebf264a114337ac8d55254128d4a142835baec16650d851ec9968c94dc25abbb1a3a64d062b17 (by decide +kernel)) (br 93 
(chk 8 3 2 3 4 15 0x028a5a85c9fe3a9dc4ca1c8cfd02352aacc4e5a51d371624c9464989546c8cc97ea865bc5c45c9b2a2958990550426d1a5f95d53d175052a57d0559b5417e4694238a2cb5a1ae6472125a90a0a2d7161178bac91716282a566e2dc9345e8a117212cdaa2df430b7909414251ad591cac0e323246a358845e5a45add3282882d553111749d0e6e163433f51d235725452b50d4220a17d6f6347b440b790c4d431372ba284862696afdaaf9 (by decide +kernel)) 
(chk 8 3 2 2 5 16 0x00a19bc249548c55531419376485bd04f947440b250589864a04b927646cb50c13af92956a6aa0a0d7234ac959ee866486a9f32d0379ee5691c14992564cb2536b322e7e82b25bcdd2550539a9c853b0a1c85f25894a5b85bd1e5bcb593172865088d3f5434e84796b53598b57cc745e48eaeeb350692474c98bc1626515372bf0550c25a9ea3b17508d182850cb51320d66b70cd4f5178492a9c896c5ccb9bb26560d668a7290a042868a143894ea3a64acc9092b485661968d475a35f113a2d0c46992058a75968d68bf646a3 (by decide +kernel)))) (br 93 (br 144 
(chk 8 3 4 2 6 16 0x00b78285cdbcd54a68205bb188db7c142360a5b93729356be159508a513693828d12d63b631512dec64da8c4a5052d6dec30a12d68ed8ebf579bcac4a517588a1c5cd14766e095b7cdc469f2932943e4feb75a8a3acc4dd2d3fc5d7f132ae0b530d1b31132a14a88ea537d59ca16896628250dd4a2a1abeb04af53c2c4b928ca12bd1ac312a5f9424c95ba0a523351d1424add4949632d142c161a6c619752c56aa79a230c28b7b2cd3256cb48b2be5282856ae4a34de8226c99504b36adbe8617935a1a44884a828d4da2c0e69928cc1b795ed116aad1a24da856f23 (by decide +kernel)) (br 138 
(chk 6 3 2 3 5 13 0x02c659a2e21a4da85873b22e5b94aa196a05991e4d9433b96c35922d5173457e1930d9bc2c15fa4ca56713064cb6165ac49509b1d7e525ca8a4a457c5c94d5e6f2b (by decide +kernel)) (br 132 
(chk 6 4 3 2 4 9 0x12909b94a5ab334494cdc496522d5873b1412dc6893e52ca66e15aafa3423ec6b7252a55a9714dc5bc35932b0b75890d17e86bf4a14593e598509fa4fac5a323 (by decide +kernel)) (br 126 
(chk 7 3 3 2 4 13 0x0568a3a8256ca65a095b8a8729a29a31726245d31ab8b168a8b0d05eda3378582ceb0ca46ad0537b1c5cab822d635713268d8e630d09bcc5329b91896a47172ce26bf06594358d67174ee529b9172661ac9 (by decide +kernel)) 
(chk 8 4 2 3 6 16 0x064a0ca50c3868c1b0e2f3711d45c2ae5d2d62ec3a88c929427d465891625227c8b58975426494b638590d475252cd574d96f3b16a17e4fd8c4c96ac90af58ca359da286adc47a6f572961743058d154f949726aac60a3a1abe952becb02561763b3966a1d2460ae446d15a21834914f94ab65ca93430ca32e62b786858b44d52b4a18bc8c2c6ae61a0a416e64d85052a68a0caba8723106919376f5c8f9324325458590b9ddcc50883609369cc14b1aaf23868b32d4d1af9412825994158c15aa0a2c2d43254ec535625a992a4c5d1d9bcaca2a6e2b264c2d23356de59c1b56150a7656a344dedf0b8b936a19174ad230b935656a7a876f5989326f0b0ee0caa1b7a3458a52959439badda313 (by decide +kernel)))))) (br 87 
(chk 8 3 3 3 6 16 0x0252848c345e5a50e0a9b89cd4515038b0d1741d0c455214c506b7b1cac28b5709db7a1a5ccac12951dd4cd43507430d1434b92dcbc2af390acc36aecd0f85ce8b6324a528cda2dbd4195895b3686202869724d96e5ea19684fc552d15a20542a3256a1a6c37a5a1bd9ab321ab9cbd92514186de66a724e61b2b0b668a1b2f10d41d0cb38295d4755953c5895950a0ad13e4c9aa72b9bc2c859428293728c9325a9ba849b90b4aedf056893614649ad5f21455052996a42a1a6ea38b89b50cfd59c4c4d9963549d3452d1aa95936b3a19591312cd5550edf2b11d2653a94b44a1c361684865d5c66a34d14e5fb23 (by decide +kernel)) 
(chk 7 4 2 2 4 15 0x025292a2e8a89b61cecafa7247545535179684dd7d438284261a9b2345091ac39bcac27c959592d4ed964a4476ba61c85094d9454745f94280a3a8b4ac80a3a9b16f68a56485372d2ce87232ce2566f5554133717648c19b88b8b145d4259d84083c7a05f256a928bca4a18f966d1420c9b5f502286b30d22e2b3395261a4351794b249c959b0a52a2a1b232ba9289b2c4ad2d4d195cde5b0b (by decide +kernel)))))))))) (br 135 (br 133 (br 101 (br 155 
(chk 8 3 3 2 4 13 0x045d513e42c4b5294b72bda27c93f314ac0d69f52956588de1f4472c4fe4e51557892a3a2949f474fb6725f554c52e18c08d5293a954b95e58c5c4bbe4e6c3095244818ba6a34468aed06978bb4145d98d360ae959d8104eeb1414793e44e89d588579d6ba0ea97abd05a8c5d673987f25c25c2babcb18b9f27361d0c30e826a9154b5f204f96cc52b4e525ac82ad2b17136558ab57b4457be422aaf41a4e9f5895152445d0a4d9f29c92da4d0c7cd3495a3a4ed560a20d2726d7f33 (by decide +kernel)) (br 106 
(chk 7 3 2 3 6 13 0x0af4fc970978cd0c2352f568914e53a4094a4bc2fe6a9cc04814c87d46563034c4415025892b968de9fa6a4952b49e7222e9dd0e3259d2711a5da7e9693a6195f1798a5484a664a8814cbe420a8324e794e83395f1749d2a162379cd272ee772bd32b3 (by decide +kernel)) (br 92 
(chk 8 3 2 2 5 15 0x030c29481234a661d9c41d0cba8d682a5e2949d16273b38a55b823d9c27c8f4117f1d4164ed1092d0e0a97ace99a6a4148d29535081b3b0d2e3456e1024ed053593c0c40ceeb387725e872b097204afb985265f0309acbd052c69333b389fc74810afacac2b12668acbc276d305a1c5c8b92d48d25ad840d234d4ef5728260841ac53a9faa257c5e869584d96b4307381a5c25ce7172a32bb3925163a0a9a29499cd57153523a4d9d2b93a541069d1bce64f85f578a55dcaf3b89aa025a91c295012d48f2f25705938912756eb3 (by decide +kernel)) (br 85 
(chk 8 4 2 2 5 19 0x026a16b336892a4cf16730e691a6cb38addf6920b79dc3bd9ce68aa72d10b1b456f92a6b032c6f9a184dd9e5e4d6775709db39677c816586a1d9e069714348c9d3b87381a76b7030c8aa5b614c4b33355ece9d839a765955d670be33b0c0c398a5e9a93a73b3a776125c0ee739aabe861a282931b0a3a73adc5c8b85f4c9296820729598c0c358975a94926da3230a4d8525544b333b3c9c5752da0861cbeaa9da669c8576ce8b96f2f989572dc97a1cac06ec34ed2b4e9221cd2a9184e97d2f0b3ac4a525686ada5616f1cac676678b82548512a53162d12d4cf674be4e2744e9338b3b8938e72f2456eb3 (by decide +kernel)) 
(chk 7 4 3 2 5 16 0x1034652510358a0b1749c9aa4655c2ccb14095f172620e72f8ccd48ba6b05ae8cf9cc9f30d234660656c5883d99c7f1cd664dd9d05939e493a7281a34067938ee831fc9b58afc3198645c58c9d064681c8c6671052669599e2e93a0c49e06399fc2ae9ccaeee7759840d063fc9d7e14155d2b58b45376f1352953e39852d9c778b8204c12354b1740ec297143465254c45f9fa92a876f81966b7 (by decide +kernel)))))) (br 89 (br 91 
(chk 7 3 2 3 5 12 0x008a688e645aac1cc8b5c839a2d27414874192755a948e8855597e378c91bd1695a6c23aa592892c746d5c92721d06a10a620d2f49c9b1cd5699272272918ea5a988e62ac458fa3b936bfa48a52fc55cae4a5c9429d (by decide +kernel)) (br 106 
(chk 8 4 2 3 5 14 0x04088b2048521e027922e55d0e830831f4f245ac4369769f88ba0c812147f219354c452c953f4ccce10e17e2e835790120ab1458814041bd3580903193ca54584f29ca3222d7e257171dd064ac8bc65095889512abf20e6292a7447d1d15e9690633cd50e4ac4395e950af43ae48399899a3a4199c4192a97abe2e4d51d4c52d3f80cb354392a21c9552abc9d9282a9065790e3d9f49893f9ca4a3dc749d45a8420d0e8ba4e978bf4be021164eafd020e68bcc5621597ec052d2c51d3c89f9f43d92aaf22d4299 (by decide +kernel)) (br 76 
(chk 7 3 2 3 6 13 0x028696a4e9595b49492cac97d0d5301cd252b9792a8fd5c1fb2db395b97c9cce62c9b3baac2fd3150c56d625fd4dfa156d11273aafca592a7207d3c96a1d8a62fcb1458b14e5313e4e6671352fc8ea1a6219ca592d844e447bb95e7797a7487 (by decide +kernel)) 
(chk 8 4 3 3 5 14 0x01ce2e7b2fc5c896ae52a2de63a9679254a5d0d1f4953a810a1cd62e08555c94b94f8fa4592d425172e455aae99c944ecce1ee2e83283274e93654445ea32d08349d3a13f1748d275598f414aac44268231cb9283013c82c5412ac918bd0d060d69512ac7274ac93a832029290a4587518d2aab33a942bd224d8915248b29489558978b142a958ec90c9668f23b96241893a2e855092f449171bc33a2f012c4a54a8774d81ba6b094892f1099a8f2910cd1e4fa48a6c0aa738b992184f257a5414c364d922870979ac794d8ba5887d4250ea12562ad2b338f66f63935106a124437a4b1d0957ea8697ac53aad (by decide +kernel))))) (br 77 
(chk 8 3 3 2 5 16 0x021cc32546190e4a97e852c44954215c775589539962990f23692a42956c10e67b0951e52f2466a1cd62428578e646cdcab2953215e7ea049390e4163aa514a7d2149d608f6d1035aad9a5097658a5e49d2f26e4e8f69760cac40854d3950e5a36a04852ac9ca7582f924a9986f5593a4c88d2ac8fa6e7321d3e13a4ace52f50c877cab40caa0cd47b408af648c35288ed0c7b09f1e54a7c81e69236a958699cbc12e3c8b653528f68701aca67d204795287d648f6952d6979332047b95a3a8fc15823e48d2862564b87b399f485668406827d424f24ab240f3439783c94d0e9592aa556b1c5d85091a5899a812ad0654c8b39822d0e4696353214458914683f6468d42ae4ab08d589cda212e873342df79a188d4259a829cd8eb7 (by decide +kernel)) (br 95 
(chk 8 3 3 3 5 15 0x0a1246105392656a5dd6f1254c6ee874ed6e50a7426b438e9fa469022756eb91332652350923588aaa756ed50995096a24a96a12b10f6c113581a46ad05d82a857221d590f93d8ee4393335286b148daabb018cfe5d27e864cd43116a5ab622c22efb6527e87172fa6e1350ae9fa18f7174e67650cce91899a463fab68f99c7b20e4e22e8324a8fc0d2306e1fe4ed15baac8b8359069ca344ea14955c94355841ac4ab143acad69a89f21c2847d8ba5e5f374c84a9f245d35474a193d2e4746748d16a11179aa4633aadaac3 (by decide +kernel)) 
(chk 8 4 2 3 6 15 0x008b98f015681fd1731d5a6ad8cbeab2dcaf15a2b55e5baec4f8ee19cc71dc28277398532d686918992d606ad26a45ae42549110358a964c9ddfa60b441dce691a062e59ab75589f254b5294b717255aa7772bc15ab7c59cd235dc7c4c8b7127ab96f0316e52cb749e06ad559161164ec94b55c82beaeab4f84b2bc2c4b52bcd15599c2f95e0eeaf5dc5c172af5bd764093a9715727096939625699ab7958a599b3b16a68932589cd271436aabc68942b70c150873058a567657d0e2e5b8ab18295264a168aee6e830a1ae5423996a4c8a1294fd26516304994f8296c7609aaa15793755d5647c7ed5c2ad424e8bb26427d7268c148152cb16082adf2a16acdcb79aa254ab00af074b454b1609056ad0e6f1702849d688af1b5154fb066e6aa1c2aeae239aa6699d06c3 (by decide +kernel)))))) (br 101 (br 134 
(chk 8 3 2 2 5 16 0x08b2dc28f215dd4d4e65e9e93995aa228e2749723672b527c4e65ea3a9e4e04092ac19391b39526670512fa191a2b44b9324fd0c2e4bb2b4ba8d13a234b53b93eb14668e264de464995389727c9905eb12aca7938994c4b12359208d4ead4852c490a629fa644c93aa722d6f1d14749e66163134752b53905071b5a3a9fa9d4761a63351865889ecc43c96a9998d53d254d93895a9d5749d339a893986b17e96f23 (by decide +kernel)) (br 92 
(chk 8 4 2 3 5 14 0x02428b4cd254f49ea669fa32929432dc90a4ab1ac89ea2aa1a3413a529ce86b7a0811c835992f7350c8d9ac5c4f5862144e67ad52c5fa163aba7ab325d552de8d9aa825b93593c8c1e4ba2d48b4e52526a459c49cc9caed044badd3a286ad8aca1495dd561a0a6b6d2933d13b3946c145885a8eab34e85d0d1bed1d234d52e25e90ab49d1fcc32c53e1471c93591a74974594a2a3253441ece648a2d6e1474f5393394a4eb448993ab51674bafac327c8289f25cd6a19228b1162748ba1ac51b1d (by decide +kernel)) (br 106 
(chk 7 6 2 2 6 16 0x01193cc5d664bb0c8b116b724427a1b64abf5b8f27d1764189a92299cf539475197e91a27e4e4b89720d6ea5093add3348d355f8bf26a2e8d69723479978a0c95194a91d899171fc9d49642ad1054850a24a7d3f8428f2419f53e4fc474fb511e52227c831e53a0f343494379063c9cd2b4589d8cac415656c851da195524292a3b4348cfe1e49ca429f204952ce4e4d52117c771566d2548b2751a99 (by decide +kernel)) 
(chk 8 5 3 3 5 18 0x0ba83895b27538de7ea549f234234f240afaa50fda88964694ac308d324aa990b399cb7b1a4e50d671bcb3a969ea87518b8a72dd3145df2262a199c68d463a9108d24562568919e5327f2628e8771053ba2e52d0ca714d1ccaa46ac727464f2b52862346b30cce3c84ab24992d498a6a8b92291ab6c2970a730d3e0d6a71bd131357cab52220c6f5293249cc34bb043f6de0633c96ea517e7ea368250d193f44094a0ee8b5be2c4094a5ba8327232c358841dcc236a211a41d5edebfa7f3150e6a14a18646ac4a598a72fd15725ec64c47f61cd4b7161224b1a0a724f66b27918ab22c5854e14ac32dcb35527222cc33f8815bacc20ec228f21504b259a721667345d0c5464e494855b88524e92a06c2388811035d9c9f60a2ccc30753f91a38b4491091598ee38a9c5ba663a9d (by decide +kernel))))) (br 149 
(chk 7 5 3 3 7 14 0x02ac8d2e48b2dc495271330c55acc86a82ab93950429e734d9387129b27a190d2acb90c7435425c916830851fd42489260f658c953a0b1bbdbd0d45acc1f61a93916a75b88d11620cab50adc45a42b322624d665bc9dab050a1a75821265a92f538deab568a72756e14da0acc3e916b730daaf9132689864e4405aa86967579a9054ed6f23 (by decide +kernel)) (br 83 
(chk 8 4 2 2 6 15 0x010ab93598f5b5fc3f6272f2261728c88b9f33b49d3fb5d6cd66723a1e61a828714648d3f6267b07cc4e6a4c9fa46a5e10544c7a7b4be961fb1d9db0c07256c8963a949510a912641ec813ca75fab30489b481338ee4986b399314942952244932cba4e1225d1549d8e8851224e92a6791bf56617cc318c6089d1c60a283254e63b274648d26299a72fd2c631c8e3e07b82a3ac108913a52cd58256cbc8ec9456c644e5494565ea3a76fd89aac898e61b4b613b3b0734293b16c734e9ed661535f99c7c8918ea0a732a61436b58e5e2d72f2344bec71da3882d1e969dc4d56b723223419c7b17d668faac871664753523456b91630d7e8a5c7c91d6d2f1f420a40afcf94e96a5283ea0c91294b55882c61b5b64a5e731f25c898d6e1a4ea1d6e45c19d0a5356264adca0a2e8ebf6768b (by decide +kernel)) (br 89 (br 91 
(chk 7 3 2 2 5 12 0x00832585c9225b9d88687c7f244f6a10fa56a4c2d90e48a949909296cfa1f542162449ec3da853b3793b4ca74274a189981294898b82fcce398ef630929d4c83f99da2ab083529322642246d20a9491558ad9352507326a4aab1bd3a2fc52ac24eaac82ae4874363e8b (by decide +kernel)) (br 140 
(chk 7 5 2 2 6 10 0x1571ec1ed8e48a7e2c4914ea1aad09343a8e9a93a5f87b24ca1899414d55158b544fd3a4995652890a7f472044a943239439fa7462d3ba1cd49fa869aa76a56a94349c594b12ae87334fc2c4c9adcedfb17 (by decide +kernel)) 
(chk 8 4 3 4 6 14 0x01ec37a265aaac8743437a42978a0d0d350874ee869aa831d4593561a464fd2f4d5439289ec85254bd350ab1eec613f214bd359dd0e2ed524645c6f4955612a7b4bcab1bd8e1ecab24d232c5351bd254e881214930871bcf2a12269d2869e855d0e3aa6a6a0fb431bd132ee825449d2ae4a7f6a8a6b5497a4a6ad8c92a269d1aabb4cc9c0ee9955a96a89164ec50efa2869ddf6ae93aac87059d0f13a0962d508b2156249922b903ca1c8952889d04d107d41ac53ac78e8979cc8706ad06b6345566190e21e775713bb195697c9e461752a280cbec7430a4cce5eab8bf99c992249f081a0ac26896277a1e2c12cc712f5593a3d9cc276c6b097e874b2ec97a3a9aac33b0992fcc9928b18ed6e2efd (by decide +kernel)))) (br 137 
(chk 8 4 2 3 6 14 0x00d64954125cf956932c103598f1d4be4ab90979dafc07d32467929dcf64cadc0f71d569820f705938509ed6eb516e23e99ce43f89d5bc755a0e66489d5b9dc1fcee9396ea123a93afc812553230447d1a4892e37bf44187720d0d2851f46adda2036ab4c1a1a327715a6091a9709d56add6aab055aa21f58f438e83ecccd12ac99608ad2c43e8df412945692a996a81b6664c9a2c17e87f02b4ee4b94367a19a263c764a1bd0d354286a6a3a76c7142869565a8ab689dd6ebb10e21d421423f9264c9765aa1cab3594b5f92ec3 (by decide +kernel)) (br 95 (br 97 
(chk 5 5 2 1 5 7 0x0142d51fa9908bab8d51ae5f4b4ec0cefd46481aba3eab (by decide +kernel)) (br 85 
(chk 7 4 2 2 6 13 0x00d122cee339cd3349c3c8d60f3356a82b1fd355698255c6a983172ce6745957262a4c5d3222e374ec736887718c3fa0c2691a418832aa2c9da92990e6d15b8359ab1755c13a8b1a93250adcd1928811aa372dcc109ca149f20c952064a9911a9292ad193d0c0b93b8ce8baba862dc3171dab96e8b39883254b73464f1f (by decide +kernel)) 
(chk 8 5 3 2 6 15 0x045d67121466d61aa6d5ba62264d525cb7a1cec45eb60f99dd0d17354772792e1e4b5399ac4ec5f0bf3523a43c653a205728689dd5d174bc8d14258cd4174913f93e0feb13ad0c9a858a04a14d62f196a94b4ec47d3a6aa1a46d0d3227c4394145ec28c9196a97286ac5fa1aa3991a4ed6a970ca2461f6728cd6c9a4646500eac692244da7d2064a23a8291b1f1950d5c88ea5e9addcb51cce228298c752348426d0d0d9da740d53a4191d86a656e8b1234755a2a2b17e8a19271d23e8ecd53323b3b26b1748c928928fb432b526589329aa47276a83464ec123449a6a99c75234ee1abb (by decide +kernel)))) 
(chk 7 6 2 2 5 13 0x0285352649f2b4950ad938f24ab1c8eb545063a6896ab948c1dd5a20c8d1923b92ead4c83bab56a2344abf5a233441506a1344b95baac415725092a5893246855c742c6b2295194e48d8eae5fa2aca0852a0d624393ab95ba2c6a8a63d98ec3 (by decide +kernel))))))))) (br 137 (br 129 (br 151 (br 95 
(chk 8 3 2 1 5 14 0x027228e02a1d051d16b5510d9aab41f6aa56a1aa707f1b4814e8ad344752052e5393213a3ed0522b70953991a4a52e8687351b24244ada095f5059224c8528c81135369fc3f92659a5355325322d741688a0a02912b448b244690a16594d04fe51a648ea8284b456e0dc64c9c7f165187229cc7fb1a9f418b87e99c4a90a731428692a56a4c7ea0a8d53aac4756e46856a7351073b8a029c9654e48f1cd56b715180a728da085a90ab7234204fe519662d8a755ddeab3b (by decide +kernel)) (br 100 
(chk 7 3 2 2 6 12 0x011a519fa5ba5c286974696eaa8b12b4b7afcec2aa8d2dd2e15b29afcac4692a08f7353894ab494ad44aa1a5a9028d4b95f25d6ecb1967e8239ecfd24ab7afa56b30931cc7b2649529d5a143293061a215552b50957c66a644b9554e64eb53888ea14499324bab43b902b51125090248a9d6e2649ac5dfaab (by decide +kernel)) 
(chk 8 4 2 2 5 18 0x033539b0be4b92949919611b3b498975bab42de532b0a2aa3294d54e6a93d14e3c9624a9aa9d1aa4cb344c96e8db187f2349514e8a932a5151b1ae33508a53932469254a4a72651f4548f28942b7569271965091e6a92aa88cb2d55b294d68e56411d6594d4424e526aa6b4557656354469094555a5b8d52dd9b6316f751f236d46023e475294a15442ee93949aa60db55d9c9632c69ec0480962d57eaac5391e3048f4b9394696e23437182d1142344d64a8855991e2cca73468e14b3d3349d236aa9112611a369225299d6e619aa5ace45a8fe4686894a47d45392d4a4a8ea75bc755625cc12744b96e60ce41632954ea260c75961675768a5b6aa27692a3a7e4f4a32cd29afadcb7a8eaaa929ccd65705 (by decide +kernel)))) (br 139 (br 126 
(chk 8 3 2 2 6 13 0x09eac252e86a8cd42b49123ecb254eca5a764ecb14d6a31d16150e6b47059b455d3563ab0ccc8e9512c66a99a7a2c456b2c63cad2551e26b634768650e66ab145305514cc92d4d1e2c76530556bba0afca290214a5597727162528cb5dcce82157012eca3ccdaa544b12a64bcfd4116e638c75c94e4fd4b2a2ab59cecaeaa25ccce3b190b12256611f53a8c9302b52962b3638a2acd024ed1f515334d42952648912a296240c6432c832249126481a18992249dd453359d0556c9 (by decide +kernel)) (br 100 
(chk 6 3 3 1 4 11 0x127235294d42446588255db652828a5d8ccb3053f9a85058e55af35158d3f1569495b4b8ed0c0ce5dadd2725343b1894a825ba6acd26aa0942ad18e94aa71da89275445456f55a771d60a7f25 (by decide +kernel)) (br 146 
(chk 8 3 2 4 6 13 0x05753f515512a329119566860e28cadf8134456d6757686b7b0696141adc64a4d0e7e2ba56d8319564b4d066a2959b0479fe97590b9276325a556b716ecb4d6a31d053efb655455a26b518e93520499668ad122cd2756e544a1a6b4909366d04564b1296865bc760a23e509870994e9fe863051eab5f9410a19437da0be44a6871d5ad8ca88939394a5b8b15266a26b512d49a9591565f933350cea53f8a12b4ab3356f63a085a98250c7529354b1252558fe60a949fcd632bb (by decide +kernel)) (br 161 
(chk 8 3 2 2 5 17 0x0568f923ca31fc3a9659adde3aab0aca937d8e88f94ad4cda6a2654a4693a58c6893246963b2942672756e14fb3ac6aec75654d48908d3c8aa4e91299568234cf75027add329d545964841467559d6f1d32c8f0c6ad6091d2ec831264e96ead196479069723a9395ac15a91d5444855a9485be1cac9634f8eaac23c9728e3acb1269aaed7f410be85be4e5258d455a1aa5895648ab54b4e860a42a5b1a5a67ead334ab0f69d9a9334a494997514fd3526a9da28a0982b14fc2c5829f99a4ecd6ba2ea58855e4c638db3b5699660d445070b33297352823049d9aaa75d26b3f8ec64142b75d8cb2a33d18251d63aeaa3415164e1416ad1e662325c9ab338e93f274c132e6b05 (by decide +kernel)) 
(chk 7 3 2 2 6 13 0x04252993a674108d479662ee5256c642025da3cb32b63335135a3c1417f4b94a92a2a7e90a7616332d56a3943419384851ead14156a342ad665055a9d28aa14a63258d3f27e608ad4ecc34ec666a4ec50cd53326629735b8927809870b75991e65a74c1a3c653d127a3c16d6d5 (by decide +kernel)))))) (br 147 (br 148 
(chk 7 2 3 2 5 14 0x015164aab47133354f5412aa27b63a09418481cc8d23d56659434113345109265562557e65a46d6d50ad4197e25cbf186665589e956b293a65d0532192ab25c2ad5a8f5156a2accb275a34313aa89920cb4ea7a5aa9c28ea333829a22862d459556bf04e94a40d94955597eb3b586aac6ab32e8e64db68339 (by decide +kernel)) 
(chk 8 4 3 3 5 16 0x02b406f4cd5a5091a4c899284b7225015992b6b55965101b08bba3aa36d1565aaa75d157459c8b52ba9ea8f213268629f390bed8d57652ed2b06a93aabb1cf64b410972aca7a39929a93a2c6a399741147a0d153d1550b92cd126586fb2cac2e56966aba4ad1e8217e919e8ab25799a2dadaa151a0acaa999a4eaad5b26a6694a57e7a4f458cd4a52beb7b1aec53eba53e6a53e832b0a8cd59ac992855b25552a3470d5b5aaa65976a984eb0432eba60d84d5a3d068654c63966a72d49aaca1ecb52acbb5b89d4ccb5295462ac95a9cbf16a559469d6084ecd499d1cb7295960b35553a6d183336ad745deb69f88d5de6615659997773568e1775b546a70d14e659826acf67305 (by decide +kernel))) (br 159 
(chk 8 3 2 3 5 16 0x04e45fa6a64c945bb543266b4310d6596649861cd4934352e3f4b94354e13a4c9224b91ecb5b8cb1665891a4bcec13b775997651981504bb5754229cb732ca323d7e24d2f25282489471263ba745b98653ae6a62765dadc509874728dab398c8a4a944eadd394356a2eea5aa6bf2ee2856e5f95f4b9965ac668664c741726aac35f50457e3a648293a7afa82d595976b72c35154c5d9924ecd64a1532ee1b1d05bb5553ada8f192a61766daea1b354ae721ab2552cd14cca49aa9aa675f54e8705 (by decide +kernel)) (br 163 
(chk 8 3 2 3 5 16 0x02ae663256e9aaa28cca5052528e8f94a56a2528e9836d095326daa9d4535a08a0ca486a3a4ab2c53cd4c182824e6b5d0f6575565d9971d8cce48286f47494a56b6a129cc156e9a94b5ad212560be3b9064ad05564758665894a72b330cb732f0e9d30499c2632d50874196e658cb20d2e608ad1ccd54e458b2d510b52656e3f89e609626a8f71d558bb2b4b30a8ca52ecb08eadd32ab648b5ca468ad6b321a47aecab16ac14cc3e956d50c15067214a4e96a9794a6acb82860aec599822731d4a5767d4ec274c13d9665dad44a56acb1538ea52ab8cd0c197354e51ea194e2a333504506a7398c853aad924e5a2fd (by decide +kernel)) 
(chk 7 5 3 2 5 13 0x04f46a95613d4e4cea592eab2726aaed6f41282125afd4541998a9d0e7a2358352e731d151a085adac1729d54697253442acbb2d56f41a18bf6a8b5b24a893a558adaded7412a34b9cca4182a884e48f8b8ed055615b3954d5118ea8a731d5152964cd450696324b7274bb9a8710ab4bb0428c9d3392e5588691e55a8576b7a18a1a34a2a9655a865daddab05 (by decide +kernel))))))) (br 99 (br 85 
(chk 8 5 2 3 5 14 0x02833906b518ee608c114d36c33f40a69b60946d11fb0914ab715a958b194699a85492ce121379ca576f618999469bce51568cbc0a597cb792a5f2d50a1a282ada1839d0e6612f3990b6f50d4b2dd67170669774550d3909c9ad22d196aaa31e648d15bab2282d12cc95c295b2d4e6971f0891fc8d5686f52d421428921497212ad358a112552b44af2c7094d9662444a95a7319a8691a50492a1349569254e5a26b51868d9cb35565f27 (by decide +kernel)) (br 89 
(chk 6 4 2 3 5 12 0x050b548f3f4142d5969fb4b0519aa5bcb672479fa0d123cc39c9ab2d14647936fda5cfc929aa286727ec7c9286d7ec9d2f (by decide +kernel)) (br 97 
(chk 7 3 2 3 4 17 0x04bc428a52051f2973f4bd36338ee4ccbb1594252d454ea4094a294da5dcdc10152b04da4e5258e89c9d53b4b4789296b4152d9c9d484c046743a84284d19c857a84bb6a9fa8d05da8337509aa929fa6f2728e81f52d4750152a6d46294a12048e9029b608a52ecb92c5fa97 (by decide +kernel)) (br 77 
(chk 8 4 3 2 6 14 0x0358d2284a64699208e8d25ce6b712e096ce54b5d3e542164f952592ad097b253f96a324b63ac127e49d2f4dd1d64bf44dd5e4dd2f4e55a11e43a9481608ad03c8ed5a6aa94813245290295992c13eccc51493a7ea4a5d6e1f49d2843eb25829b89aa2ac95255a414ad295aa2b4bb15ec97ec24979824bc819688582b44a592b58cd50734e52f0514b57a669aa924ab264e0a8c15236314aa4a5ac920a8acae5f25 (by decide +kernel)) 
(chk 8 5 2 2 5 14 0x01392551ead414c90589394965aad47a5c4dcbe4b837a1248ab4952351ea11094e66a37844a1afd49c2dc95334243591e9290a4aa026f6481bcea42912634648d2447d048cb4fd50e2e1bc7545d271f64a4b55550489466126b4b875204b1234569bc9792e93c5c14b3e8deaf96a3b251124091b091124292a46a1233a660fb3716d0e09593c950d057cce6f393797c4392a4686a97638ccd1d49495379028f5089525e12a489ae5a9ba85a2a3 (by decide +kernel)))))) (br 89 (br 91 
(chk 7 4 3 2 5 11 0x04751f4e49ca5a8c8fd4b68a414c948e1a528a54e4a16a89c9bd2b48d3b3f11f54d4f9c9fa414c914f64a0f0e142c988c0ff2fc5aa62663ea35f8119cca391812267b3955a78594e9cd56524c7d0545274d54969727 (by decide +kernel)) (br 147 
(chk 8 5 2 3 6 17 0x09d09da0ac426442d15020e72d4fd355151e86b24ab1924e8a0d4e5a0faa311fb594ab5073568672825acb546c9c395355464837b25463f96a8f25a508fe8f8ea3ea041333547d469d5f8a7d04a7ab63ea0cbf828192ad3d9cd56282a391ce45f92950a4620b615d850cd6029589d0bf3ec14ab4b5239cb54a28586932d2855159535649412d32d56ca49935f2ae5609da7aa30528ab59af2b6a7419cc94648665056ab58b59182449d344b54e4ce7355b2c14b010b5a2a5286b248e284c9524b59180c99fa6aa4e2c266aa7b3391e3fa8d7e0fe339cd572f (by decide +kernel)) 
(chk 7 4 2 3 5 14 0x009cc64b59fa8c4e67ebb2b2a19fb4b06acfcfd5d9333548148c9fad547670a4d4d3b5865a7e87f1fa0f9352d4fe8f26a9494292a3a2744252da291e44b25faa350e9621a65cb41228f20d0d64bf5432772f9f87eade97afe86b251d0ada1987264a5255fa6aaed2b99c5c1773f4cec2265fa928b5a86d5494fd41850902d549696af (by decide +kernel)))) (br 104 
(chk 8 4 3 3 6 17 0x04b496c5d1518223ea526d6e17e4e98257c5c8b841aac872dd377ea4b1d04aaac817ec053951d2c9b8b73f4994d9376585b8a1cd5419bc047ec748ea752f4352b13a4b51d9ba1b3951cfc0b7d9cc39aa3eb1d0d1723e4cc965a2e4994342666a10d8ba0c772dd1aab26f2326f417e8b78a877153a5a83379c94343425b434348765ae67ebb0a38b87ea86a594250eb3175da6e57429682c14d4fd4963a9588691d505595771e0fa4da8caf95cde73331414de0a5f8b3c05564e951868a9ca4a52bb41086cad53558a15fa5254e832d0a196a53239c84b17e5c95f0125b3911a4aaec55d04b17e8a0a0a5dd8d2b4e44e52ba09772d928ab1ac609726326d3f086afe7e5a9573907e94767558fa4dc065f27 (by decide +kernel)) (br 134 
(chk 8 4 2 2 5 15 0x03f52f96c5c5552f0cb57936c94769245464cb5052b28ecde72a8cfc26f395867e1399fb0cb51dca9a77179692d48d637eaec163293049ba7f495468612d9ad44c97e84d5764b99250c5ec226a155a1a5caf53e52a4b265e3052f585519cccc2653748cb54a89b4d432cab4092f4a8cb5a9374914997ca5922925ab26aa11753cc94cec2955da56a8895a8c0bf51dae5a26b61aaa6455542aea9eb0aa33312f5460a2865264ad67327 (by decide +kernel)) (br 124 
(chk 7 4 2 3 5 13 0x09ad2cbb495154bc17e235934508fa2c565e9aa873f12f9fce4a186096a50855b255a4ea72970eeaf979298b96b1ab553052b286c90af5459aaece66f3326a4d4a2afed60bb82993354ad4513a5697741928aec953353ca795d9f847d74cda9d046085fadaa35b88fa8ed664cde724fd41283012c2a093655ce4ad0a126e8a55b265f27 (by decide +kernel)) 
(chk 8 5 2 4 5 17 0x014154673330cb2bca12d4ad0ad3ad14b9276829a8a9da60a266b594b5d0aba788f2b6a65cd04286a72d0a33060a4ccdc4084c96b2d478fac99c851b1696ce5496ac9c9ba822858b829aa5059291cfd2f0cda8aba575355d905b1a5616250a344a546ad2accd648c90ba509922e54abb146af0ad518ab1cd5e13f47a3f615db544797e9b850ccd5661cbc4ad469f846a5d534957657b2e5a4b5052856b296414c9a889aafb631423eb26832517e5281232da8a8363324a5284af55cbc2ee6a5284b957259584c97e8f11e94a5cab64b2e4e2a2558912acaf9bcd44880f7631233529576b1a8cb40919a95a51a3c9d5f94a1acbb23d57417e850549959923265f2752c47ccd433f49f8c92d51ea188f1ecfa0a9d064b274cc66b24979ab01509faa3256c30b0de65a2ac8f11e7d93a6614992c9e560b9a096b2780b2d0317 (by decide +kernel)))))))) (br 139 (br 129 (br 145 (br 101 
(chk 7 4 1 1 4 12 0x04d4915693a2cc35afcc925dfa3893d468fa0ad9aa755398d3c9fa7a414fa5f53d1d4b1119b0a9b052dd662fab992a5891aab075b0a76622dd214c5334a53d276cf271314e94a468fa23531a3846bf5354c602c3 (by decide +kernel)) (br 91 
(chk 7 2 2 2 4 12 0x0141526c61cece6a9060a558946a132676b30ce4e8896a9574f4215822b53b675faac9d8734ec9d988fa4148cd1c2776755c044c962c95985992e46d9d721f5010cf631626494a9091a988b1326cf3b53a2c264912cd161664b97e53a2cb18c63392eab398b1aacbe51c7cbb (by decide +kernel)) 
(chk 8 4 3 3 5 15 0x03ea05292ac59a7ead2742555a405424ea7e4ec426829fc05472756627f4d1752c29d4ad163ed5156575314fd412757e262a0d363ec12961fca3559724e84ececbb52d412ad5a2745595a4ea84274adb0c7d8258c51a84808bfab455eb7012ecfeb33069ea831f6acd44cd29506ce5093a9f8352766a2ecab202a0cd63e8d094946b14593b58c51d3cc33595658d3f1728093e4c9468b0991f4b9a7acebb2ad7e354c32ecab29a5d9571917e4f828a15deec7575594661977291773d8f94152c0e6b19489f6a93abf0b1d3d25a089f94b24a58b5a333b4cd4147cceab59bf43e93a9e94e2fcab2cea7ab6b37e8bb1464f8bb8281aced424e95755acdab27 (by decide +kernel)))) (br 130 (br 101 
(chk 7 3 2 2 5 15 0x08505d9a902a1a748d24e7d2945469e9e84eb3e9f03cac4b727ec2a6a0c1b49da1a7ac12862e4b529cb719a5e4f472a62b6aeaa2a52c686a5847d0d4d998a9a367a978a8d0cb15344293aa69824ba964e13a97a42a89cc4ec9d6f1d047d1d352dca593aec50d338ca4a3066a2963ac9 (by decide +kernel)) (br 83 
(chk 6 3 3 2 5 9 0x0a5a5e4692764a8ca3a9a23d47324c39a83397eab28c55a3e4ec10c94bc4f63e979929ae2ce6474ab23e4eb7 (by decide +kernel)) 
(chk 8 4 2 3 5 16 0x0ab09f90a85a5d723048d0855c8ba8b2c4b5559532854652d271d13f4188e8da2ea2d5649a7c93ad69ad1c3557d24e4a9a9062ac8d2d4b727e4ebb0ab5052f8591a4742171d2ed1f251562acc736a3a4ea7ac128e51986d550845a3a9eb048ea7ad52357224a46922ab28c2aec6a11a24b91d20d16b95bc7c0a2b72e53a5082de87414954924aa8cd51f558c1275264f5271612e583352af591aa06e47a2d8363116934f95924c2e51622c49a1556c14bcd516345848a149d23556b78e91916b53d095250a4aaac2dca16692b451f59213d50cb127d3593a3c2e4839392ac10de4fb5576bf1924aa3a244c92ec48828d4ad1244b18e9768f9284764f472eca39769f6a84ec74c920c2c4a1294909ab434fe4a28741534b19a84769a9fc94b997d8ca1a6a9785291f432972f39e2c23b41b3a7e8ca7aa3ab62ad5ba1c9d6eb3 (by decide +kernel)))) (br 140 (br 144 
(chk 7 4 2 2 4 12 0x02b427d3a56b2d252fa53cc309f4e95b61658a7b2ccd2c24eab4a516252b06862764b350325094a1673516650d1d3a0b33d88fbeced254cc9d88d8487b1bd3b352eaa5568c493b4551d712e24acd59ad519ab28cb50d5a53e8ebaa4b41 (by decide +kernel)) (br 102 
(chk 7 3 2 3 5 12 0x02c49fb24504a72e51a0cf2913ba8aac8d0e655ab59212953a2c8d2e48f58bf48f854522ab649272cd622c48d24ea72e4ad27652b729613b9f13a55ab48fa1cd4489510ad4a943411224a943294d5924ec941628092ab326b1f5589f202ad22c9d255355f8b5c05472b542d5 (by decide +kernel)) (br 95 
(chk 8 4 2 2 5 15 0x02ac3b92a6591655b54354735693a8d11b29262535565d93bb88304a151917015c49fa666f6a967274b6dc4bb94dac7ea022849d24aa1d4c4795ab98e89d494ad9496750d4b60a4c50d29235310bfa754594e2ce62ae4e4249d039a74b92d63a8b1532863a6d9dadc23cad267616582751da7a3f574cc61cfdaa2ba58d3d3f928d54a501182569815a5ab1da5cd44589d6588d284b58098281212a489dd452a4266a1827d2344688b3ed1502146932548122d560fda2a347d2b652c9 (by decide +kernel)) 
(chk 8 3 3 3 6 16 0x023aa7266a391e47586cb16b53aae65d3c51916971fb1f1564e9825088edddaa4a53bb58a74991f2124592a47b2cb319647967714054a5b9014cd3b4095b22c5588d4a91640b2c9494240acd9211659d0d1f143649aa4fccc50c8f4c5336585ba4b4359e2c2ac9d459422bb435064b4f1565091d23c5691f4f598ad5348d3f51d53cec5db0d63750a3354fd59986c596e1ccc315b39986b307328e3a2f90648a3d969d864c946a8b39298247cd69e11d39b54c90f24eab417eee4ea8cb74fc519454045592e5be2ce6cb20249a3c6352aae8c14fd5d9ad3e8614e4a9ccc34ce3f4b0b72ed2e294b52b52755a9604799d624e84a96aab2534ba1ab44abf4589014a89550976d51292e9025a992a32dd661ccc34c5338f933283014a4609624ec743f5294588d224735192a60956c904a98298d3d5651ab54f67 (by decide +kernel))))) (br 100 (br 165 
(chk 8 4 2 2 6 16 0x092a7eb7062e82bbca5337e894817c2c39add16a8ace4b6707eddd664d41672931ec7255b85397d475b0e6a4cbc2cd457e94592a3a3f4992d6a11f455a9c5156185aa263ace5f4f14e60897bf5563f56609129cb594a5f635b92f51c7c8e859bf51da0ae28095a22d4260aa226ab3604b1dc68ab08389423fac2992eea30b33e942b72b445ac64a95b45948ab15a5196e49accc163d0c5be5250d562ad454a42de4a2ce6a99a5e2ac8d1575598cb7a1e2ce64d5414fd513f5254769ecb (by decide +kernel)) 
(chk 8 3 2 2 7 15 0x010aab20c55a949a906adac42ad3e1cd122ac6f4a8fd498fd41ab42ac352565e9905f59f3642d8e94a8c4feb66387394822ce69155adc3364a16f5b4ec92a068a132a48da56cbc8e86356c941947720d0ac10652659a56a76b712f4ce9292bf5560a355dfa568b8dce5f490abb98e6adc947e95a3696f4394afc7e863902fd49e765b85994694bf42c6b6b730535458992dc5bafc97d3d56a705693546a4e7926263494a7a4afd0fd3e91a81a28302c12691c93a3a488da9a98cb714a44bf54f5584fe92fd0e6b7545270a364cb1236eaa8d0c7e94346a0493a8e952e6b8916a8a872f94b2c9290b2355a6096f1f (by decide +kernel))) (br 90 
(chk 8 4 2 2 6 14 0x0beafc5684ec956660aacb1aec20d4aa39474c51acb23ab191d24abf608a4a9a92c750165963145469330197847df2ab23c8d56c2c2ae025c82c51f634764a1624ba95012ec8b65845a368e0ab1d51cb8847a963b0b609272345de422ac774e9824b9069356d0c568991169dc74ad5f88f2c54716209976a3d9d5b6585691641b2c8eafe86106ad95a738fadc2964a4954d8e851dad5a3348d2fa5f64b4129447cf4599f25c9292e43f94646a9446a4d1f1d252234c149ab68650cada8655d8d1f4ec217295f84193a7365a5e055d8d212845f94a3e86106732aca38fa771d5b91f32e8f4b (by decide +kernel)) (br 160 (br 163 
(chk 5 3 2 2 5 10 0x0d529e1fcc1234b72b51e2dd67430b15864eb38392041c91e409e4954696ecb1679e893b2e86fd (by decide +kernel)) (br 101 
(chk 7 3 3 2 5 14 0x04c83f5623a93246d3d1e9884598e87351fa18e6a859bc80a04484fd9a8a52433553c8d56819ca31cab43693550d5a6312752bf4409274d6a28d80835946a5287352a26f0a352d3e3aab14325d3f08f1f53a45a7f1d27e45c057eb7 (by decide +kernel)) (br 95 (br 91 
(chk 7 3 2 3 4 15 0x02ace6b32caa681cd66ab42ca1928ab2349d98dcc1ce4a98d6c1cd568580fc8f929cc994587341d0cb992523d268f82dace768584c91e4190a512848d47d56ad04996d0a3e91a4b946274b10929a4fd3553a3e8a74889d2147d58a2c2451e68cec21572568c08a4a74eaac2e5166891e8d39c744791f29d724ecab569422ad3301 (by decide +kernel)) 
(chk 8 4 2 2 5 17 0x13f27455c2c2ae16c10ab3a8474cbf4b3a3492880ac72f4945964abb474bda3a494a35dd3e4e5451a2351d63dfa3f48dad97d2e52909d56a522351e6082f91d33630d12864a4c9731da1a4c929fa3f4932353e25efd2e6023f4850fd4793a3f52753182b92363b5911a2ee4e7eb54162632f64753d4069e286b64748d4063ed5ab852d1e51d24a5a165dd3c59d6dfa1474f0a318dab4b0c63547f619475b9293f58c266129fc0442cfdb18d522e034f14e80c7e5e5dd4f182b90b9b2ab62ecab6ad8c55a9f1d0ab6a88f4696273a1cd433466a3c859290b609aa468d5304992b69fa87351253061646d8d3e1aa6d24e42a4acd2360281 (by decide +kernel))) 
(chk 8 4 3 3 5 17 0x02c4c11019a9025289f09689295727ea2c5c9fa60962d12dc50e6a334b15683364a6a9736524343253672873b12550d2f2c55a7f07f489254d65eac99a58852a9244a46cefdb1859cb13fb554d13550d2758c94a1962fd8e8215fb2f5444751f4b2c6a8c9c295fa479aa568fd4a967938d56695d9ad0e0208b23ec6914056eb306792852c95012c51d7e89d1719aa7cad1831d2369e5ba9c494ad28ccd808b18e8814751a615312b31d15197c066a62d6f1f (by decide +kernel))))) 
(chk 8 5 2 2 5 15 0x02434f50d492d2469433513b2904bd6ea1c95f2a8a9229e42948b2db54f25c7329e6a142a2c952f28b09544b4d24524fe2e34316220d6e5397473285160a4adcfeab598b30fd2748256d0ca159d272912547a9a97a1612e8f4fe9ead8409625a56eb891a499432925e873548d8c4cdfaab897d3d4956ca7b2d2504590642aaefa5c8b95091b43ac8ad234fd2a22091e11e9d2b652234ad5c97d50d0d265453f13a4c9a2646421cd62650e62fa342cc93b1a8490ced6e4f5251aab32a2a10d54595a4c8b8df4b9a4943439ac7424a816aa5e32c8fcbd1a2b249cbd3d7e8b397d97c951d85847840b548f256fb7927a15a97a7ab6a115a50ace6b01 (by decide +kernel)))))))) (br 147 (br 149 
(chk 6 3 2 2 4 11 0x055acccb29b3120d4928a999aa59a9a92c1427ea6a7ac64e96a12d5595aa32ec97b3a0a668b3ade9b41 (by decide +kernel)) (br 101 
(chk 7 4 1 1 6 16 0x064864dc6928e85185923d925baac51afea6344b504d2559d9d2f2d29d8ab2d413495669795e4b97f7305369353b3ae7312e60c955accb5234810c9b8a54bb064a028ed4d56a3064d4d46bf25ece08f7397d0464d664045793f51b9aa62deb0dcd53a0c1533 (by decide +kernel)) 
(chk 8 4 4 2 6 19 0x029ad15ba0d2f1926aa5226a9527c4fa029299a4ea0427c8192b2682829838e9494742652a689354f87d4096f410b74ca3a6bb384caacbca4a649432d41492a9a6ac745693e64cc6b6a314951935a7906bb04795b2248151d2ccd29eb114b57827d2b7d96c94ada9e56e972f64832f93b8a3b2d04ca44e656c4bcd5264b796d26e2546028ea662de976723c4a48e99b41b9d3d562a34b5051d3342d69928ee252e032f5a8ada9a41add0108328cbb53d1da893a57c945da9ed58281ecb7559029116e832549d13e23c41d4d1da7ab6a31351ec6f47ad6141c1ad623a7aed7eb3 (by decide +kernel)))) (br 153 
(chk 8 5 3 3 5 19 0x04788359859e2ce657d0cbf0fd558ab46455aee9da322333b86a62aeb2496a76355674170ebb65855906669629ab168c91e735dc156735dc1482b0e8620c8f31c15aa311ebb31c977730e6e0a6cd5764588364cecc35fdfc2e6cb8c8869aa182d15b6975117ea595e34652ac972ae98f411855454a5faca9a8c7aea9719a18aeace64ab3439881a34160d646195f5d2b34d3f4564af5dd65a1a9acb9bc745fc8b5183328eb225cab2ecc9b38952e53531e5e1a3515060a1151be1ca1b0c0c3a7c6f41a1a8c192b2d0686bb08f244bb30e86b9a5d7f6315154cb996a0a2f349544bb2a297658bb9637559c546eaacaceaed047ca92a0c16865ad592b2a4c148294341a68b3dad4d0c12c6ea176c3b3c6405f58942a6e86d7056a8b58c1acd366e2ecaf3553728d9b2b (by decide +kernel)) (br 95 
(chk 8 6 2 2 6 17 0x0255011fa6ab0c5692a4096a2b522354fa4ecfd2794d41529355372bafd42856922d53f52f66a864a4b0cb53129e64903374bd438a8478ae9f618ada9e47de42565292a828ad0c0de5a8493fa7c7c4552a59ab44c9664d4ad284992ce1292c044691e9b8b34ca9253d2d928ab23ca791eb37e894d3d15a1b24344b37e847b04a12ccd18ac7696a309508f2873f20d022565286b24669fb0100fd6d154952d25a831f50220d2a86d8d1d11f50d029ba7d4664d4358d1d25e7ea3b4b61a5c4ed4f27c9da9ecb2dab389f4d69f6352d462547724a326a6b1ced0626a8ea6e948c641d2c14f41a459315a187f12d2d4eca7a3c6acfd66bb (by decide +kernel)) (br 101 
(chk 7 5 2 2 4 14 0x0068cb54641cec28e77672125aa334f4152b25a970a893e68b273b96cdca09254b519588436572d4d54382a5e4ad290c19bf3624b67558abaecb4b3a1297336277675593b5fe824bc548aa6b4f11d5592f4351892c54b529295ace4bcb4bfc65055dd5c56e5a7ea8605dabb2d47a8c51d6d43ba95d28c3f54661dfd43c38454bb58abc4555f4308fa793e435434555ea330e6e26e3570661a86a34ba5f3f (by decide +kernel)) (br 89 
(chk 8 4 3 2 6 17 0x00c2a331caf3352f14d8ed2cbb212106fd5d884a566f6395e4a5879f81cd065d86f6395f254fe5a9781cd1d51c948ea131f18f5b2ee8ad0c0d4be96ca40833fab64cca49ad15fa14545bf64a1fe5f4f0cd2b4332523ba665ea1abe96c9064d2e5e2c52b2edaa20c9f29692b24508a16ac742bccdabcac95aee5b19095abc1079b575155199aa5839a573b5dcb64a9f88094a64d2e5eb51aa17652cc347c953f142d52de5b0504acbce622d412445b95a97a3a73ab92d1ee965050a4ae2aab (by decide +kernel)) (br 65 
(chk 7 4 2 3 5 17 0x06acac4b95d25c81509a209e56d7497579453547d434b90b7b188c2b4eeaf24a6ab0c2b55e135abd8d8651c7d772d0e613596a3d8737092cb5421724795b4d55c143632bd460caaf5d9872d8fd2cb19aa9b94658cb793eaf2a69baed3b969372c4d526f2d61cfc92a9a16f4b4966f1519252902469765d66e2c664ca51d23a64cde974302b5771f4dd5628d92fd (by decide +kernel)) 
(chk 8 4 3 3 5 16 0x009f96abc6895a489ac414a6bb05696e7306bab96eaf23c9b91ea5aee3f5323a25b253557697a02304bb3546a88f4f8a5a3d772d8f897345fac3101979634765a4b8ab4dd4b1f2d50612fa6e285224692e4acb53f192fd5689f4051d3f5a20baa565a7e9029715a3f63b4b0611bc96e0c2858e4b4fc9f2d55a284454fdb7aa6c71427ecfca73747a8c10252d051e0c751a3c776492947464aecc7056d06c664a3b4b4dc326973f8ad0c25cd520aa0a3d37518b94dcd5619762ac0d23eaec2452a3e9429747a8ca6a6e2e5aa0d15da3e4ac39684954d12a50a5d464954d61a3c63cde2b2b (by decide +kernel))))))))) (br 129 (br 145 (br 147 (br 83 
(chk 7 3 2 3 4 15 0x04e4fd1fa9cd6c9f04fb05572aa9ca3aa3ad9ad2f1fa175053356e5549ea84b74c40d64690c63338ad2c49539d9d7e09269294cd1cc9d2ce4a99a4fab4b1a7a80dac1ce5e4096f4f531406d64fb069eab0bf324b52b65204aa1d9242a3a40d9c9f86a8a19d05033afcb3be8b69f2b4be9671d4e82fa4416ec68d10aad25453d3a9f558c90926d1f455a4424a0416e52a54b90d05bb3c249d2cd6ecb (by decide +kernel)) (br 101 
(chk 8 4 2 2 5 17 0x02ac8120a9e9f49ec3425e8e4e83e94ad50ce1f5629d30420caab94f82aad49126566262b52645d9f48104aaecad4390a3f8fa4093280acc937d068d263a86a623f931a09494c6122fd094051da7939829d42fcb327a3ab447d4153a4f4264ff2f416c64f56a101a496a64cbd058482ce128ecbd3d233052ae55cd7210266829dbe99331a782656646df4908919ea8b6fad97c16a64a1e5e4193d8285aa76b60c694a7a7d27ea2a7b0d13b5b4c57eb70674e95a5aa124c9220c69516a94a124fe1a875d90d13252c2433a7427e7e94cda4c962489fd6e4a49516a649fc9159929264754744767e2c53a8d0fe43902b509586a728eb254655c68895535929c95b2923a9d12a56a944a90252b54253494e501aba7a4e5614f6828eae440a126aa3a5ca452e4343f9b4b12cc952c26352e58b44608c92c495b1ad55767 (by decide +kernel)) 
(chk 8 4 3 3 5 18 0x04ce9251a024c53d23a58d57ae99a99d24954c8fd4bcb7305a22c6abd2612ab20a9e90951aec20260b54d14a51d0ad326928094d8ec2d460ce871fc9328d764e51d404a4ccc4089d1b6924aa646096ed15593f58c9d0ad2c49d265ab4913250c0426468ade9258e02ab1fab959d9c206028e8d62d755202a493a56abb2f11d9789f1fc8180a646f141a9d349525ed155d560b3b56025cdac609aa9aa8b575d885d2485957a4ad6d53f4849fab959d3c27480b54fd0fa6ace51d5186a8dec1425763056e272ab9fa9d1ab631264e93e82a8f0914285add675b1fa64d054f672212ab5b9632aea6a62c113afd2dc4e93d7e96eb3ad85d95757132c999a9ebf69e83 (by decide +kernel)))) (br 163 
(chk 8 3 2 2 5 13 0x04acced503c92aab61ac6a7a72cb0c329ea729ab7cad8230ca7cadaa0fed521ca7599011624aa42c31215756282a9b4f65c645c9562328b34487599671674b56c59a3e8bb188b4a4476424669a6a8d5b3ace765d9a754d672bf634c596262a2d3656b717b32ec695cbc2dd722ecab68a9e6190d30c9d1dc9f2c483141476b6a7a2c4bce641986ab5390d2ce568a72ad875523a948b129e1b31145a0a629ed3d96fd (by decide +kernel)) (br 91 
(chk 8 5 3 3 5 19 0x022cab58c20b6b5067209eded66ab42ec7670a2e2d6743880ace7f0dec6cb0ab97ec72b0a2966948a72cd7282d5d1628a8d2acb19634e4ce4ba0255afca303558291559620ce529624ba2d72832ea1b91d354a52c505b1932b309891a5a9336319d564bab42ad05b3894afccd2c4b5aba9ce60b320d053446755d8ca32f856c94e2d7e8089d1dd7253a2c1935745acd0e0ab2fd8d771f155658538fa56539421fcbf59926232a5e2d7324c3f50d0b24e8c640a1a649253250d33e2ececb15fb3972b329c830775c8ce53946419671f21abb43cfc458556ceb355d5f29e564a50d2e57f3b (by decide +kernel)) (br 83 
(chk 7 3 4 2 5 13 0x02c6ab04d558596fb4b19256d172f4f08e31a1acb2cca5ad69c96f2cd01abcac435964354b61892e5e7659cfc53d560ad55d8cc3306ae45c7c6191f28d5726a9c963a2a632f276962972f27e39ac64bcceab98d16215314e41acce8e916bf4344a53dbda96a292fc59871f5590d6594f9dbf42cf2e519254d54b29647a7a5627596304fd28d3947586256a330e3f19 (by decide +kernel)) (br 143 (br 89 
(chk 6 3 1 1 4 12 0x023b25354950854c8aa24a6ad5e9e7725e11699116951628ea749fab8339632e5250b942b0eae7755857e4b5753d92fd29e6a97214d51535504956ad5ccf1916b85a8c494fd4e50286a52b397287 (by decide +kernel)) 
(chk 8 3 2 2 6 18 0x062c671fa5c95a0959c9938b1dcbc7e9166a8bb354ad08d39aacce6b1165312a509a246a8c2054645a0c495625296a0e29f4a456ec68e9a24a5724aac4a5325fa21a7112f0b6089917229499354774f58d76568b5264b13046b0859ab09a28d12d45fc96722536b9889cad7259ad8c569aa3392a494b99a860ae4ad256334f0cf9ace64950ba7a5d562fcc117e41a161356aa1b6b2d70b33d3c87518bb10b9295f60855962b927dfa29495234a16a9dca304e72e8bb5a96adafd875705fa5d1d85a56359292452f4341590d85b048e91d254975889752992fd4595a3f49c91a929397eae49fa7b0d355761a26b17c30e5e53c97a16c31ceae339dc0d1339ace60b280ae586975588592e9f9acc321d4767 (by decide +kernel))) (br 151 
(chk 7 3 3 2 5 15 0x021b351635769f0b196a48b1b2e6a859214c4a5c053312158cc12b6aaa2b2d0d101aac2e9f572ea5d59684a7e0673269e8b25cc328c2f92e518ad275314350ecb85d9c2174f17b5e5aab7a62c33b9464e4434d52e4ef0bb3cac9597ea783b8ff2b21ab08c9284ad2e6e2959aaaad3e16524c929a56a0253d3a5c9aa7721eceb312e52e9e1628b2aeab28ece2fc6a85c9dd01186b15599243d9d66fd (by decide +kernel)) 
(chk 8 3 2 3 4 15 0x10b57c47086cd4fd466d63f436c649d060e334f4d41d5726a8ed455fd544d57ebfc359629f191925fbf4354fda7c2d665f51d5350d5c5351fa3face775713b339aa16bc598c28446d510f0b0b14350efd4597f55c7ece586498c35189d8eed530c61c2c2752a519926aa025cbf56613afd094962b92750d7e929434a4c750185a1c6aa72c365d9c8586a98265b0cee515394a50d0eeb3080b550da691d9da52b8c644a50d2ccee51d7eaf2b (by decide +kernel)))))))) (br 140 (br 147 (br 148 
(chk 6 2 2 1 4 12 0x047d4928e950be4a8738f91f2557e9d9bc2925c9624ab54fd59893554813257f330b3ab4aba1ad4ad83248151d9cbf2adfaa709d82a7ecb (by decide +kernel)) 
(chk 8 3 3 2 5 15 0x08f06f56a9c64accab1729285095647c95665388f182a72dd430ab23e4a53aceceb12765094150c912aca329d2608f4fe76a1d9d5b5b992bf32c30447adcd59596b24cb5ad4b1324b7518c125539495761aa4a9bc2750995c95562ecab204142932ad1ed504ea4ca54751e40c94b75c820d026aa3aa31254786f6a982bb1024a94184a86ab2dd7e2eca0a9b2b50cab172508af9fc6d4a9255ac92cacab4eb544951dad881274a110295244b1b599252a8c2d76750c23e7ea1a9b2b2ae4a24b2b84add664ac5e6b695a3a1028ea749323ca555b048e9260df393249321b1d3d84ab052527656a323e08386ce545ad93a66c93958b5234a527556b75381cd825997255a8258a542ac9723cb1475828496eb52829292b5047b2c4b74756a2045d23c92a7d1d2dd4e9d1412c53a2c6a28d16a58a12538ab5b91a4ea959705 (by decide +kernel))) (br 163 
(chk 8 3 2 3 5 13 0x05bcabbbdac66a96a4a662d745554b0d9d4ba0b5452c932acc35391efd08fc3acea8d0ca8a9a61b2c8fa56a1a72273332831f50c31d664b9572b10995a734f6a90d4acc72acd51569d27222d3ab923e99a56274a555926a7608a1a9ea0a9ac109f29cb322c97bb90ea7a873365c14614d565a7632cd5a695d7e828677509c54908fa1ae4a6a9ca1acece2cc65b0d4118735576964e54129a9c939a1b0458a72435425cb542a34399b2e0b1d (by decide +kernel)) (br 143 
(chk 8 4 2 3 5 16 0x05fadc5ba56b10aeade629ca949c982c909750d45a6810e4bdae9a4eb0e72d513f504a0d0d82267552d72b2eca0addaa5dcc10b33e98660b569b051fa15a5cbf4a73053907236b554a2b5532ba1f582c7143608bf9cc35922e5392fd4b50c9ca9663956459734129c9cad453d4d6f1d05c93b052ad1d2c4a56084aa43394cd5a6393928a668a52e4b1476ba8b5b852b051d4e54e202c12fd863351d485ab3514a4fcb552c5095b410b5a0973435b864cfd4b7e8a5254b96a895294814d58729 (by decide +kernel)) (br 83 
(chk 6 4 2 2 4 13 0x01262a725a59629aa72b928c5f836a1d96599469d272ada5665c34ad85996b6710210ec947464c36b6fd27e762fd7765a57290adb0516bb9462cd6b23d4ba7a570511d3b9029a84eafd3ec3 (by decide +kernel)) (br 101 
(chk 7 4 3 3 4 12 0x17115599b54abd054d0975fcd453c8f2e843a344693b7530cb558851d5c912aeb92d49d5f8bf4b89a986d554e971d0a1e2c97ba83b95b5f91e32571bbdd50e2565fdd51d618b9a1e972918b50d7e0bf56a5ca51168496a9d23d0eb7 (by decide +kernel)) (br 97 
(chk 6 3 2 2 4 9 0x01ab5b1ab0b4a41269aa96a16a9471d12e304d53b84348f82a9658a5d732b0a1274a5255aa4a5fab3 (by decide +kernel)) 
(chk 8 4 3 4 5 15 0x14b4ccb565c2c47f11d4b0935094b676a8adb55675682064b2920dfa244b3a130b22d6e87126b5902928c5a0a948d54a501b5a2c59d438ed2c5c9025b966569ab0b15a50daabb43afc06b37aec858f6b3b3849aed4ba1a3ca9ad60c928d176b09ab548f458d551c2c85a96ad842d169da1946abc745ad17535f8bba1c55e6aa69730b12524ca52854b4d5aa1075786843aaed53f5731d59d3c28d2e091274eeb30a5a0ceeb95b8a6849c14b128e3a97a7cac6a90e27cb51532e69e5aacf391674e973252aed58e82e96a5199240c965213a48a2d391b422e3a9309d5ad6d6e2121fd7e7e8d532f1d2e69f57192172878e96b6a9297ea7367047204c9225392e6ceb75992916259d1e9716640a1a5a8b3acd4666ade573b (by decide +kernel)))))))) (br 130 (br 101 
(chk 8 4 2 2 5 17 0x02d60feabab9160ba1d51b6b4d52e05f5a8fa4ba744b8faa68eb6322d6e53cac9294e2c725435439a9214954a9f12113b294f5391a253d456e60c741f64a4a61a0fe5bac4c18e94ac912eb1a565594e30442525be838a4a9d3e9565391a9f0c15397259867558c12756b392829094184cad024a42d4aa84aad5105597c8f95a3a9d2c4a75b894c754d4f48ea7aab0b49d1e49714e9e8fa8d25261125a995694a42955285c93a52c24aa94a9ca56a72570d2366a2d4a5255431f5454a4306730d64c9c8ea42a8894c7412cf64fc8541a1a6a0b513eb13d957432422ef4353e3a8d99899c345be868ed3d359585a8fa5296e4b88ed0cd1254a527c9797d8c4752b5aa74a1a9e295a35104ea54ab479765293e4bb049592b868a7a74b13063a4ba9e4f47 (by decide +kernel)) (br 83 
(chk 7 3 2 3 6 14 0x013f214344beaa648c71f23e31d1c86a7292cac4e5565ae560831c4f68ed6c18d2f2b2564788124c409550a18ca39a441912814749ea72a0a3a92cad3a52aad8220443672648c72763a7b29aa08c79293f9ccad47272568f97e30d2720c919ca34434ab5fa961b54728e43a0c25341bba5f1d15743b263e16c8b9f95b324ada0c474c98fa5ea3aae4e1ec48aaca32722aca36093a496132722e56b7 (by decide +kernel)) (br 89 (br 91 
(chk 8 3 2 2 4 13 0x0536d6a1dd5091929ca1a4e6421b4c9928244a545aac325174b8e8771ec7d24c3b9928b23c5584e8faa12124ea44a3bb97e572f19f225460be5199c2250b630f6871633ea450950925474558de41a972922d4a24a5c99d3b1f0654894a5090a0faa36aa1a0858ec951f4e88b5c894a831d47c49542528dca1ce6c61a24897250a831d2b6a5c7c56e3a64c950f3f14d50d065293a5c89d13f8ea84c920d4325f0b14a4ea7f2b2ae4a27f2b2ad6568891325474ae1327 (by decide +kernel)) 
(chk 7 3 2 2 5 13 0x10b0935da3a4e616484912c441ae54d9589ca3a851fcd107fb1ad5572707d09d58902529be4e97b1c43a8e157439789f25655a749295624b5b3fa8484ae49593849d3a0de9d959168120cab0c7948c34cc93a747f4948b9c9598e906a185b5497a9e4e44a63f1d8598e2675b254a14746694a13b994fe568e9932514116a7b4089f9749d1f54248a57390afa730ba7cbc20cf63fd0e4ea3 (by decide +kernel))) (br 95 
(chk 8 4 3 2 6 14 0x03554128259d2664ce42d6adc2d436aca5352869ac94304a34595614fa8a83258584ea2d0b2ac56c97b19932530e6a28c812ad1b1f10b4966a49851a2c73494ab24d22485359ca3a12ea364cbc4f8a6d548349539474aa9062d74f9ca4a8ec2d461464192e3551a438a32348337dac47909255462149543582930956088f92cd5760d72509db2a0c9ca5427cda99907093454355824d4241b34954351d21ac11f59327064aaa9c8c992c2c85a5f1d4352113b1f4588ea4a8691e8b05f8eb4410725b9a864ec9c4189164c7d56b7 (by decide +kernel)) (br 91 
(chk 7 4 2 3 5 14 0x0489571d484871cd2727e1f50d93825d16a2a5e2fd8c50d572724d1f2b023aa594c951623b2523491559471f07117cbb1be560df2b50d5643893cac958d13faac214be46aed1e0c168a12ab1aa528fa46a1a5ac7d3f18e86a72a291e27e94a8a5d224b54363e1f5252ae87270818fa1d06a113a234478ee106678fc25564ac19a4b558e68f19a46a0d16b9 (by decide +kernel)) 
(chk 8 4 3 4 5 14 0x0b92163998c9f23a5353f95b0c930afae65727216a188b172915d46d20cb52171d8f88eae450ec6b593aac55d4d50c7d9394327c50d425c9225896aa0c2c7d8faec958c322d4355892cfd4712e8b0ab2e9262e3431430b9f845d0e8f2b1868590655a871f09325d1e55c9d72d50b923d2e12e2eae4d14e55623c8325d2612f45c850d1724ac7e6a21c97434a0c742ae4a31d422e53a9ca1a31d2b4fd398ea3c21e3e838585bd395ca1a4e58e47cac1eed69a94a19cc747d06344b52951eab10d47d061a2852551ebb93b044d47d0ba8d2058e354b54951d9392e30c5f2545da72c70e29708e93ac12ecb52fc9c85a1c3a90e669168ea451e11a5f0ea5591a649032725c0ec7d9391a9cb1c8fa1d062ed1d2344ad6a4883fc754a4a895244fa18f2b2551a8f24e2953f95831e572792a0da2a3 (by decide +kernel))))))) (br 100 (br 134 
(chk 7 4 2 2 4 11 0x04c96a59aab2719623f61285465f92a60ce4baa1216a46b2ca728e4be3ea19c6c2272ad2fca72dc9995b2f508bf2cccb2dc61ec258ad45197eb3a5665ccc978812c49f65c26bf292aa32cbf57c5fa668fb0339608b558c7531 (by decide +kernel)) (br 142 
(chk 7 4 2 3 6 15 0x014a51c7d2b2727e96eb332c1ccee2b4cb368284ce3ca15669903fcbca152a2ca196e939964bd6658ad497a4e8f8da5a9624b932459424894aa72668fa4a9f851caba9b3fb3a974115f9f9fb2514a0fa53966912c71a56d469217f4114ba0d252f368ab22c6d50ca4569464947d8f83f94b505faa52163696ea10fa912a248a8d661f449e3e95ab444a8c49a354ec7 (by decide +kernel)) (br 143 
(chk 7 4 3 3 5 13 0x0a128c29683518b7598fa53b1c49cb74d55a2b429d2245add9aab1421fb254d68a9c82b4afa6aa099eae2b56e5f25c7ea8a9cc9d562cd8f0b0bf4682e9674d2833914ba6956a72d56e2125adb4992545b9564ca9e5e1f4132a12cd9b0b0cc9434b29d4140add359285fc949ca4b4b7e89a92a254be52aad5b29 (by decide +kernel)) 
(chk 8 3 2 2 5 17 0x014f154d45b8cd4ed4619aa30cd8aa16b759814b3bb3acd430b3a1c2dfa2dca333412d3b5bace56568871fa46a9499254b720596059e83497ec554f2905baae169884a98f0b4c5660a0bf6ce5b949a2889254911f58e2acb725d7f0b929414c44ac941223eadc97255162dd570b2630924a4aaaa1417e95a5ad243e8ada4c949585a12b39490b2945561615b0b2dd57150fe0e6ad858ad5b81cd2e999464fc2d1b29658555294c56f1553856c945562b45166c70a4ab556458b74947d26549255662b47d658b7538b1a6ca6572f1969593b16eb329ccb3f65347060d3d2ba09554d6524e5495154f0812ae4a255339494598d9c2e367554b8aaa6fb986f4e529af93fa79514950955acc83133a49394a52540853e5f0920c6f4e459c9459bf556bf0c75164a9ccae1727 (by decide +kernel))))) (br 90 (br 147 
(chk 7 3 2 3 5 13 0x01965ba132947453d665f93351e865d94351656066aed1f3f24a9d3063e2b5472ed2b8485f55b434e4b395b0916e9cc7e521565996765d348095b2f4ac959622aed2a2c944a5255fce616304b3858a3cb32a6cb90aba5fd0c5894e599965fd342168653a3e5fce43dc963b41 (by decide +kernel)) (br 133 
(chk 7 3 2 2 5 12 0x0f94a51d1398ea5298a5628a9c94a4ec9443b0446afaad8f85ca5cb31330132c2ccacad97d0429420d62275464cc74c1106a2ce63e47e5e1476b56d2c0ee5095b418f93b04b23ce256d06808878fa5e8b5f92f47497a4aa1d05962c4cd47e56b7 (by decide +kernel)) 
(chk 8 4 2 3 5 18 0x03dcfca32748f9f215b1fa58815fcbc3e65e4b8809873f2aabed1e3a86b2c10f292ce5657d4a56fbbc7696474ad196971664581975f2aefb1d4848b4ad0109d22d1b874bd2c554cb94901304ad8ad065e2528e97dabd2d412963e16f90cac4759656a368f4314d253414353b95810f29204ad4ee96a0c541975f29ca6adb4194822c976f4e92b9dc750d9f886a4299156f92a69d84a4ab47d0c4a4ab2cb2e9653c742feaa929568ec0415a53dde422c68f09d4248f56aaca322c2b48b2c6eecb29e969da1b2b97841d2c9d4ac23a732c9068b0bebb03bd0ce628e824baae3eb7 (by decide +kernel)))) (br 95 (br 147 
(chk 8 4 2 3 5 16 0x00ab4cc8416f39425aa122999ac2c56c4fa9d311314eb2d3259ca493ad52e72f50c40b2e662dccb08d50d444bccbb5a75a232cd54ee13291fa1fa50b44a7265260cb4c98250b4436a9d6e1332f3f66b1d2929c9255c539a19391f2aaa734f1a34355951304a14a57630b294d5962b4835ac20df34f4055513db1aaa80cec6aaecb8a9e94b2e124e4418c6469426f0479ca865baac1bcb755ca63e3f5252e6a78c15149d646736b1015199658e4a10997a14c140525bea041bd7d5cc59a74ab7e8b1205519285899c58d4f20532ab12ea39792526483668c15c898aaa9d1b42653b4f235973507d4089d4051e23c6f558246ca4ed9d6611a98e45060c52551a724e63eb78592529ea1a72929fa53ca7a7efa931fa9c9725394f29eb1c95392e6173532c13a4693260963677eade3b41 (by decide +kernel)) (br 143 
(chk 8 3 4 3 5 15 0x018256cd53d4c5390c36a95b2926a46c7437a6afd0992acfd4c6d72f1325d9065c8b94e95a09d2399430c9932923351064593a814b94d4fecf0b25e2ee7e4e91628c21cde8ea525caec8b4bc2051dabaad1a22cc328c24a51c05036785d042173f478ab045957598ea52fdaba860813191a8b4b87118c40a351d51d2c18297d566a7e8be93958d2f94bf696a704b51935273293e51d2aa979294bca72e6720734e9a2652363b4b0b92751d43939404a5c74e7414588b19c21475355224a50219d5a494a72053a22cd1469cd56b7 (by decide +kernel)) (br 151 
(chk 8 3 3 4 5 16 0x015a2c680c2e4a9c9598adcc42d2eab82b602f9908f98a94f4f16d4851556d0cb2a6232d5a4f85c8975699653d8c50cb929d3db1ade2a9a9431435bca45b92e19647add5a4fc2e4a235494949291ab8a9ea4ab64254515356029cd042dc81a097d564b732cc12b4a77c9310a5add63b28b74cd965693e9cc2ca713e5395b0d948a89264ca344bd0cad29c4c6c6a5a86b7908cb30432e9e8096ed59ad54b389621a39e6c46a9d6e0b9619824c95a2648d53cd4ae9a2b7659432869729caea86b79d8a78a1235728b26acb2cc6aa861429332ca3ac88b9a8cb1c4a161a5c5de6a61935a7d5cac84ea648b9a91aa71434c4b13294212651a34a1688b1344c8cc5512864a116cb53ade971d (by decide +kernel)) 
(chk 8 4 3 3 5 19 0x05051f31205393e47e83453b31534bbacf3928d57ac88f28d2625c2a2d5234ad2649dc18aadcd5b5668298d5c12e8f2cca1a0ce66a26a49ae54e09d43d4c9c942d508f459a2b916d57ecf3b5ba1a1a22728b5cd2d33a1c742dcb328d3948a2a5389d32e3a6183f563b3c2c5baaf1d02756ecb27dfb314e683290fdb1a72129bebf42c4d13297228d42b78e95f7ca76142ad404a99aa59986539731d9a9493453128494c56860d124cb17e868ce41b6e6cb2c75b2733b5b9570bba1ea66a93253b2c9ca9e619734b9ac768325 (by decide +kernel))))) (br 143 
(chk 7 5 2 2 5 13 0x03bb1c8eae4ad11d92a5ea72124e82392b6d494aa6694e1724ab54a6ce65253468a9aa1ac44f66aa32963b2712a2b65209e6a14ead3554a40a34133252b450e4ac599eae4b851b0cd11dcb32b58e1464ad9ccd93c2c3794e252a74c91647a4e51a3ab7 (by decide +kernel)) 
(chk 8 5 2 3 5 15 0x019a4c5fb152029296f0b080c2d21b394e9a96e494a5264b716f094f52193b2c5693e92a6a31cb72aa8093e8f32e2a0b72355a993464211e9993d0c14a8d08b33566215672b54e47996b7908b70a5334b1a8c96169a9254e545545430cd92a730b4264f2b25e9594e658b1c94c14e54329c126cd6acbe4211a56d0e2a14558eceabc9459859c96ce4065e66c9e174f24a55e6a5ba86658b34e5434ac3dadc9ab2e420d147caccb51834acc0f783929427ecd54358c7416f2b50c9532e424f4a8cac7e8cb97c5497c26520b322daa5692b5bd0d393f43fa4e46b2e3b47 (by decide +kernel))))))))) (br 99 (br 89 
(chk 8 5 2 2 7 14 0x012ad51021743e9d4b120281a58afa968eb0c8b4cd276a93305d2946d3ecb5095683ea3a9fd2d6ea1097922af23d1f052cb65e4794e4a202a32dc8f2145f202928cd1628481246122dc8f0a12be4a5d4e5333e880ab48b1f52ac908552d924260a4b43549543c14c9b38bb464c941656147253553904a91295cb5092be4a9cb244a89d285aa139959a35f405465bc164e6f1364ea029589ca573b459a21cd3b4ae12404952152b618688d152d3661cb4aba77098f8b39bc911e48fb45091ab3306acccf65bcae4eab (by decide +kernel)) (br 153 
(chk 8 4 3 4 7 18 0x08cb547723264896cad1d0714d9868f1dd2f4309290b052c45bc1b60902a35092b305722841bca51d6561bd198e93ec34588d39850ddc73568b582eb0e568ec948d4e4d55d977284bb6488ed94574f950ce450a7c958a323c7308747a363249447b060a2b48f50a948a8a3356564893e2569760a042bd254b4a5255460ea398e234a5aa333495568794347d0e69560b25362b4d55592b4743990ebb3249b20a9d09521ca54d956ad3bcdc8e95a64a7220b3909cc7582a52b44a99a51b253642576414c90d550a6a52992a3014a40e1486c128cd5829929b9587b29466a1a6acdd572715a58cc34ba6a09ba4973558c8a5558335411e4955687d435829b2ad932f (by decide +kernel)) (br 97 
(chk 8 3 2 3 6 15 0x0465150c196cfc2ed126093e2ec8094240a8cc1968a34762b370bb25c466032f9688d2745763a4f96b9c9763e4b127cbb92cb457d1d1b54246c566e8f14a4e91a6a8814d4a52ba4ba7c4bc745747d47aec8d3565a7e8529825c897b04d50f94fd0d4d4953a902a3508d12e51b2d9c83f546951014a91a8493ea121477182849027e90a9b55c7c24a8f4e9466691a414ab6a91f4dc4167223c811d46f4b962c110212e752948119d42d50bb47b4725968b92c460ab2a12ac4da362b2b (by decide +kernel)) (br 161 
(chk 7 4 2 2 6 13 0x023c8e94b8f94b97a6c4dd3645aac978c164946334972ed42101a5adb1f2ae825d54b2a6a0c7cb7aba136c9a4cbe4b2d2961b44a9573248dba942a3165aed2ccd4d8aa88b64a6cab1374b1472b97c542965a14aa34bccd2559215f2d50cfc4d95e2568ea8cbb9682963b87739d8e5b1f073a5a2a4aa6d56d1 (by decide +kernel)) (br 149 
(chk 7 4 2 2 5 11 0x0b8ab294a82509030922c14d56d104792a121f4858287526e34525426be5f205422b4d14687d494a14ba3c4e52582a324252d648d10fa80d0444c2457a3a52c966e4152d1766095b0911d938b3c9ec696c952e9b (by decide +kernel)) 
(chk 8 5 2 4 6 13 0x02dd3529451612254c12dda245aac57492b44b996a124268b0504fae4ad478fd2bcad14b50850b04af354bb829933708d8290514cc90c18295a8f2de6e734d9572dc47496ab4893989b244a1226124dcc12dda245c7d57530ab50519325018492a097256c72d1124a90ac99292525c2ae4b271125b91a40a0309508954948092a92c1424b2d5294227224539afcb4fd4aaada22ecc925b054fc40a0a8c91d64d2c5294240a72929935f0c93f52d928a53242b4a5236c65784a5c4aa028e9fa15ea9b24a122b4145839a32ad40444a842bce6c9848814b431992af24f1d92840a84a568cdd36255252129c92ac91166894a468a53248b205364ad2c1f4fd4b64a84a5c509621f43ec9d01136fda087ed4c3eb048b1429d0c193c752d9283a8f2c9234a120a9b8490d4747d234afa3aa168cdd1ea3 (by decide +kernel))))))) (br 147 (br 149 (br 89 
(chk 6 3 2 2 4 12 0x01332524a8e93252ad40434a9628f92a72c9033a7f5f2bf5b4045ab2e7215eb92764b05060d47af41adc2e258a036b2de0ad50de53ef6ab (by decide +kernel)) 
(chk 8 4 3 4 6 16 0x0b50af68adcab11e26aab514b5a095d648a35e65a26c50a549f4b8345025ca82835bc942a3374ab5416acb354ab5d89f204cb1329ba82137379a902a129a9ba820de6894a40a3d2d92aac689254088f32ed6b50a14dadc8e850602ad4b48192a1ac9519512956b24a3e946c94c54199d9c1964d947094066a26ec196901a2933097b5d041d567b5b2e9a14252aec4a89b99b0420546b512eb90af324fa282955ab2e7217311ec5cdc96aaeba2baa132d3a5cce427e3a2d2b5d4e5b410a99736ba0d364a49421aa3608955c9625ddadaa5154158d4d09fbe5064da4aa094d495a2a35bc144d506505353252a4d84d946c950535569722044d9465052ac9083a0a6f35928266af2c5029b6a8f92e56ecd (by decide +kernel))) (br 89 (br 87 
(chk 6 3 3 2 5 11 0x02056a64a8d233f4d54944269ea094f5a85f0fb4f64cbc5aa9e64a5e405ab4b2722764a274b52249511d68d3d968f892a3ea1405ab05 (by decide +kernel)) (br 93 
(chk 6 3 3 2 6 13 0x08688f9a946bf47d05292a8868dac5249996a3ac921335479732548c68a9226a8f19486b265afd04a91d236490d82b2c4051e5190a4b52a434a2cd53291886a46b18294ad5 (by decide +kernel)) (br 57 
(chk 7 3 2 2 4 13 0x06f26412a4c9a267b3809d3b3592ac43d9074b2dc2742b996794ca122650980cbc1f65e283254e52fa88a30991bd31b3d0412a51df539a4c965a2ce97cd47d4961228cb72554f56e96c925e435966aa4a8e81bc7d3da8281246724d60247455b2c8e90b2568c14828be95a5593268c051d2764a29e459c8c92049912552e5a84d25234365eb5 (by decide +kernel)) 
(chk 8 5 3 3 6 16 0x0688ad5095f6491ca78b7354a5bd8cb08f97a95a2ab2e6649023d86d1f56e17397a9b093441a6e615a74951f4cebf05bded9a1a33529eadadd2582868aac21a3c952757e830ce08e5599ece5050555e9e6f02b64815906956591e52ad4979095b9ab2310a68a9e4a83796aab5689b254a153daa244a124b1d3256e0fd3269e8f29e5fadd074b13b3f52320d7e2fd235a8a0a84b55688112f4ea64ad0bea12d4cb25e53d9705356aa47d2f25a24b3511f1fa0afc5048fcb6d652ad4418a19292257eb665c15239c9414e413ad12857e91d3ca6a730d1a3492d491a0acb0bf2d6a3258e865cd45c65b4927e9a92a6524a0c725969967ea049f8bf216125aa3c2632f26d325ac35922644cb24a5ad452d07050834959aa4afcb3c8c2fece82a3c5548148d7e82b5602a3 (by decide +kernel))))) (br 124 
(chk 8 5 2 3 5 18 0x01cc3d96e831068f2a6bf1256886327d5a5ba724fc4a8e2a9840aa6919ba4aa4ce42651a6696a92c04a0a4a4e88f9bcb54352aad24a4955a86b241e53a3e8829c446c050264a7d7e4149ca049c8faad272d108fa04a9aac9d9c93ebf26f254185aa549f15a5091a4bd6a2b47d60c04c1a6a03754d7f6b9bce41a49bacf2d92a125ab251ea329a9293f20d7e9796b0b7a9c94cd4be022c6a4a8c9ba823fd4d2f11fa0b340c1b596f419bab7059c84e4df2d26b372dd5a096b04fa5691e51c952f6493e9b24a648b528d1e056a3c3b9296f5318d060a0ab6a68fa7f3935423c8326a87a9c949f5f81415fd4c7683a7aec494518c14d82bd376b66ce66f33 (by decide +kernel)) (br 104 (br 151 
(chk 6 2 1 2 4 11 0x0096d9d5699a8c28d5646c8cb50274ce9f4fd2909d919332066a0ce9f4ca525bd9d0d51afc282b5a4682a52bf4353f4f (by decide +kernel)) (br 156 
(chk 5 5 2 1 4 7 0x02524c8bea3282b70cb505472323e18e5a91ad611a428fa86a8d6f83 (by decide +kernel)) 
(chk 8 4 3 2 6 16 0x02fc9695e9b0bf4da448f1025592d0399574ba9a0b559b8bfada0c4b505142b52ac8f9ba3ebb0b8cd50d504416831d9b828e968eaa32d23b411533794255cd63e2645f91e5090a9f2d4ab0991774f2ad0d4c55b5f84fa8e3f6316e20a5fcdd4fa0a931da6b044a93a28ed65b84aaec9d10d25240a8e462932d4366a18c7f102a3a6a3a5bafc2354618d2a12aa34f8b72963a14b2d80aac48d462474d8ea02b5b38af53caba549496796a3b3723aa6ccca694f4dd4a9a96f4182b2c4d99632d375d82ba8c9b12a8f2dc235228ea02cb26a5bc7d5620c25646b5a825591ebb04197d3a275534dd0d4c8b3d04276cf358ea8c2ad46b75fbf49a8bf16f6596b2dd7e5ad052d0c65d93e11e5ca166b05b193728c0e651c7c54ed65bd9e5b414d602073b3858d44a54e9675ad046054bb3d263b25 (by decide +kernel)))) (br 134 
(chk 8 4 2 2 5 15 0x0069272819f93ea315e1063b5d9465085fdae722b4ab1c427b0447906a16492f28c91a6e9ca9a96cc49a99291b049192e5fac4a14f8c92725bad6cb20c1374b6729526c7d1954641afc09f3951906a140a6427e5ea889b0634faed515f8586c6bf4ec19723b1d24c14c551b38419314faa2a3a7949254a130531040abcbf5082fc1583390669473940d466f3323a6489905fdad468132672272a15b864d25515353913982ace816592953c59c994fc8f64b2e5eb5 (by decide +kernel)) 
(chk 7 6 3 2 6 14 0x16315abf2844066f5727423c9d5f956fd17e5899206baba949d23e0acb02e6cea7b2cbf9188f51cbc0872f2c5965097e5d906478b123d2f3987512b6710638897b35024eafd469905192a7e93b674bccd558831068e95a4793aa35f8ab16914b09b1d34a33342fca69ca760a404bf19647a0c406ce5fa0a6693aa39bc9425f5548ece4e551928aaa8c82a4664b2e9f33 (by decide +kernel))))))) (br 89 (br 91 
(chk 6 3 2 2 5 11 0x023a8fa5a47409a4f4ea4692bf32464c04b914a83084ac494a967e27e8327e97cb60a204408e691224204737ea3a854359224acd21a3ea657e1f420d014951d3ecb509508bf2853aa3 (by decide +kernel)) (br 143 
(chk 7 3 2 1 7 15 0x01a27ea1c52d4597a822d541192949612c2c1a8cb9aca973921a52c9b4c89540480ad4c951cbc2ecad285f2a2993250a319d2550976d59689acbcbb52dfa55d5c5f95e82a96918cd2ec2b3575197f392ae2853261b556752e5a59cc920ca32bdfb3f (by decide +kernel)) 
(chk 8 4 2 3 6 14 0x04e8fe3984ec252b3b856ac273a79aa2bd4f2029ca1d47232ac46672324a3b39390993569eababccc2b529508ad23d6a5f8b5324c3084cd4f95095664d3eaf4b23a7ea969c88b415191fa998ad419322e4d55ae96afa18aea731965891899c75016a887405fa64a2c4152329499255aabb043ad576cb02ed9656903295aa46a3b392d3f53929296ca416a87c1a671d0d5a7acf192672b0acd0cce50c8ea8699ad45896b66c650e50ca1a83292864a53535467a786ab348b3bc670e8317508f51a04c9566875f0c95e477354d115eb51aac3a181aa8b979de5630cd5b38949724eb2c50b54fda7c8eaf3f (by decide +kernel)))) (br 153 (br 151 
(chk 6 3 2 3 4 11 0x012eaa8a321a9b5682930d4da5d9343057a34b5438b3c8d25129b3873a1a9eaa9299cbe45555a9c9191b55e60c352ecb0912df39439920a14da730d4b946bf (by decide +kernel)) (br 155 (br 149 
(chk 8 4 3 2 5 15 0x010d284c141959324c1479369511e609969f34427cf92d49d295826a84dd9d0d0afd9c7d56536c129b410d529442a0c7761a852a26c4dc94d558a5c4a8a1344285865d96a64a549b22ab1478b16a841942c31624e94a9b1f5828b12e23c89ac9923e9594b48d275024648a8b53255a8f2a2a0d9c5d982648b53049741a852a4e4658c11bd36968af6b25ac9273518689b4583ed3ccb4f83067e55d34b7929acce4968a55595da2a30974d8c1b594512982a9a9caa30d6595a434a15645f21a24a8127539354ab4187c92b59325364751abc5d959518ad28ca8a564a565aacd (by decide +kernel)) 
(chk 8 4 3 3 5 16 0x016acb0d522e92988fd32e9ab10bf918de82b05512841dd624c946579576aab44a562a8d54519fa659763ca5a579164a5424b4b2d25696095f574578e77f22e62c90a1949828a8a9a2ac14c6d615d50a530564ce45895a4a6ae60a9a2fe731d25213d3f2bd2a608a332cc14164620b234b529aa8a0b2cfd2fc98996398a3918cb26d4aab2b25a84da9682c18e8b514d476a74b48d5923a94a464082f9c546bf9cb446a85ae4b0533672146285376b5686090b5dac845d0d3918254d599685192a8f1ccaf56c9592f9 (by decide +kernel))) 
(chk 7 5 2 2 6 12 0x0087ababe30cf94b90511d86c6412b0d4bb2537430d507743d0e1a68845d9c8148c48d7664a3a974d8d5618c39070d51afc55efeb38c9296aaaca822ce37a8b2d5057f94894b44971930d8e828eceaab445251db3c364623a9a861eeb57bfc3632cb232525194b6864b50da6896a329565905554305ab2d18211e976a99719ab8304cb2951e3b8c117252b54cb4da5ecf2b (by decide +kernel)))) (br 165 
(chk 8 5 2 3 5 16 0x02fca36a9933126e2fccd6aca464aa69da6f250c923d472f08ba19439f89b20c4a67ea309b21d46a9d9c5197757176568a9abc971294da2d0622d46b78f822d06a32b42b69a97a729b50c0d584a44adbba73292026489895b7fac856b12b6d6673259b9291065db54c12aa495299ccdc4de725da533f61cb494826d5f5327294a4a2555aa350c9cb0e6e4dc9fd0d4f97c544a6860474317efdb3840ca45ca6c8f5b84d97e239318ac7498841a6353156bb25b439494354c57687494c428ca9cc5595769aa1cb63ab7212368a8a565a9aa024ea3b2523a1475550d714c56d15392d651d96ce4518a355bf66e29a4ec942ed634e55992861976579468760cb455a6e2aeaefd0434d956212af3988b51ade3e48cc317e80a8ca1cfe5ed1 (by decide +kernel)) (br 159 (br 104 
(chk 8 5 2 4 6 17 0x08a96ebf2844c9420a7375f85fa0a754a4914750d5bc8c5b9fa5fa0c5fa564794241a0a4166ec3085588b15083711d4e48f42515215968fa1c8a841a1d2b6588b565159ccdd6a10e585599ba5f2d2160a15141d3c2790a4aa2a91a6cc35f92347c1057e8fca52b20a91c3422a162a094b15c1a474f21d06142812728d20aa5142854dcdd6ea3060cb6b29789b93765a3ea3425154bd6a5749ba1a4aedf2d82abc255823b8589828328d7e10e46a72a35aa0a4b50d08d2557286b2d399192308350a46b125b0526e10d4695d368fa8d6ebb (by decide +kernel)) (br 124 
(chk 8 4 2 2 5 14 0x0a12fc25cbf2c56e9b21a94b2ca093732ca0a3f63948b5d5ca4ca4438d5305014bc7c20e3e65afc55506b7094a5d59c98ad6696b9cabb3796895d540b5c8d5cb786cb4bf25341193b5a72b0aba59e83378aa8c4de5a304d52b25689b66cb451afcbb8f93753e2b532aa9b8b1a2a26ea3146bf2ec97b5a642fccb129bb96e4b21d4623d76b596a9f430bb2c65a255151398fa2a9ab042ba8357b55420ada85414c65b395f8952bcbf12b5192eb52c596c3 (by decide +kernel)) 
(chk 8 5 2 3 5 16 0x0254bf96ae49d081649725f89b2fd86fd17f2f172ad0c3187375fa8c9b81d6cf234c5194be12157a1a6f23464bf2e586cb1092b4fd22e6e8f065b0d2e2849d2b45699684ca48f10991a5a82ae6ae0b3dae9ab8abb19252b3c8c82ab259ede2ce25e3ec3265236aa832d4a830e5b4d066dae2b393543aace618b3c552acb9b96f2b10a5f820d053e92d6aa3a9b215622c4a33241aabb58afd2a4153a2b2829ab2d5089892b96a3e4ae6f595351d162b0c8c2ed7e4b8bf25c8710ebb4185d9824b56e9b25a87518b1584589618a9834991dad320a1ac69b1919647b241634da4a53231629499298931becdc4e4b12b7224158298cb56a0b7a1c645fc8c3048f95841add7ea3149a6a722934d4e6eb3713748d7efda7820ec2a12ecb126a9ca0ac14c44e6b32b1292c54660c542aa979696291bf5870d (by decide +kernel)))) (br 151 
(chk 7 4 2 2 5 12 0x032c7c937152dd2b1961a286a571f26e68a1aa49094e4d12de569b22a4aec6cb9188fa2ad10cb8acad86285413452b0ce4b9354355a6896f2d22a454ce439154ad094ba3c495637c85591b3724501688972d4ad4561a11e86a5e56cb091a661a2347968a6d4757 (by decide +kernel)) (br 155 (br 171 
(chk 8 4 2 2 5 15 0x03347e3ba6c4cb2c4559647d2d456baa7c3441882d4d596595af911f9690e16a9190ecb2dcfd5886596f2d82b44a98b72b4cb84a2a22d9b2b015cb5157ca56688ee4b5154ad96c309923cab7e8cd0fa9513e23d872d53e5625b194e4a104a90e9bb5a64b55441631541d3e1a24ab14742dd62558cb50d6b2d04ed1e91a5556fd1594d98660c15a2bb07d4a88cd74994e529119c1d3e1a1f5437c89d937675d5a23e55d4ac2dc8350a5621ab54ad96af15935450a64ad86a6c4049f7ca56c30af26cb7a996919695907597cc9447ab28f9365d89b2ed0e20caf2248f30c9b16a8765901928c1a86835b91f9cb465a3245ba84cd2b49a92b6092d25c7d65a7c4f9159692b3ea0246b4612a3 (by decide +kernel)) 
(chk 6 5 2 1 4 14 0x03450d11d4c9860b52b4b7a8aaa566d7295761a0fafd3053916f2932da20b3d64ba95929393441a256d46b282c96572d246a492b30c8d48da309 (by decide +kernel))) 
(chk 7 5 3 3 6 14 0x048c2adf228b2b26b434965a97153969234b5a2b70b92b49b2a6949a2b796abca084db04608d55145ad652b2b2a654d764b9aa087668d54a4834ba8ca0aed5af916aaec344d8ab5ba4a2eaa8a83255db465a26b0d3e4869f2435a21777395d667230c4daec48d2d5d9570d12325ab155b45fb57 (by decide +kernel))))))))))))))) (br 97 (br 101 (br 131 (br 135 (br 130 
(chk 7 3 3 3 5 13 0x097a753709bcb5f21732fa49514b53986cecaf9269e8a714e499cc8b9dc6d210a94f453c34b94f8a759858e5e8b27ca75b890ce54d4f58b2312e4a93d1e48522c5489eb166e869829712f45abeb1a36b74995e21462cdd0d46d4e2cc8b2929ca7a4eaa4852344b93a49a5e45adc275525ba8262a9edf2b05cc04b110d96ced2f48d5934552a0853a571b274b92a30d4d939505514bd8b33 (by decide +kernel)) 
(chk 8 3 2 3 6 15 0x04c9315491a19caf588989352b0d14d0a74ad7c999884acc4b7d065627b018185392e25d335f5064226741544a94c45753d6291a254af989532b10292c0c98c3431532af92b2e6832197b5440a9ab6a6227c85262a78d8952644b916b52c61a2720af4ac3537a6cac4c43ac34d59d94d256672d14e4993e136399173b5fc6c2565a8da73231139ea3627c9791c85522269727c4590291abc8da8e4de83216286aa832b44c9ba7e5f9694b68f1b236435394ad414cc8d6ef904ee8e49a5e264fa425f8bf5884fcc12754f2f0a719c8b58d1c61c8b5f982978b8983639ecec51e4214f5f314a96067a51cc198a7723868afc849e97f3b44c4b97f036a8a3a2cd126260a833b9b823473485524ea9caf22c46a7c27d4ea38e649916bf306371d (by decide +kernel))) (br 130 
(chk 8 3 2 3 6 17 0x0f95e495b1429ebe31647212569189d4ad8a42c436172b4dec60dea748e42af10190a1a8ba7224637afd2b10a3e91a9f101379554e5014ad3e8b04ac850d3799291abc434b3a8a569754837be5174ad0d08921df24e92a404c1599a28b92b4e55186abc3790e4992ebf0b9434c14b84ea8cc15050a57a7e1609590992bf14a9f4ad362571348d174bd0d04371e9f5bcaf53cdf2162ccc918435524494a4a91a29495236561126759d7cde14e6f5b916146459bc792749520c14a8d2be6f339166296f2b09b5288d2147d10ac9274835498a1bd9b5706f5498a64a9d3e0f944cce3246f429324681cc9f5541aa44990a53932d10fa042852349d2e48733a7c39a5454cde9196f49891d6d3b5bd6e8b5f83799291aa4c13142ae7d434b3a29824aa730b24662a9d5f1b (by decide +kernel)) (br 145 
(chk 8 4 2 3 5 18 0x00ea6f4749f29e3248d4fb145153f0b1479782534721ca3af9bcc4cbd2e5047910efd2a4b1a8a476ae98a829ca3451a5ec94f88ea1a8d4a4629fa94b254e28c874e451bf41967a9b85892afda0aaf5b1365193a45dbc21dfaa75fc0c28caba82c785609ef9cba5d3e14e9797a7228c86cbd92435310a0cf4cd4b94628c874a5937f21a539465496264afd3953dfa149949f286a7c871f28697e9785ccc06d2148d339024a939475464390649d7c1b606173574353a22f294753154926665464abf427c2d7e3e51d264951e4549464a906438f260b247e98a998c9ad8a933617574f95f27c51b247e917519291524693f5f33afd4f1b0a51e49d4b90e4850d468c912e178df47158c934495234b1cac2af174352b4e68e2b7e8fd4ad1b5b84ca378f21a9f0a4cbc32c3666b3066a36c63550d96cae16af (by decide +kernel)) (br 95 
(chk 8 3 2 2 6 17 0x03f52d4dca323a7c9ab3f15ec90549171d9fa5f55192949f22dc9b25aa928e1f26aa3b2db6a2c8e9294c59249a8caad467f3b15b2a298d5537039a3553589474ee5a9bb441533fafa8e96a6f2126ea3c363a22c4b49f45adc51c75339064083e99d3e4c90d4c47d4588b51d2aa97c8989cc58ac264a1a98cb486a62afcde2f1b17209f90a4b3727226c9526487afc6df21464b95f0bc4e9324f9aca72e68286a62aacfc2daa8a9c8baacbe3a13f29e3a808b125593414c498cde2f030b990a060589cc8396aa4252fd4c6822a65a64d1c3f51b018bccc26c815493a2053e19c564c99690a4f57d174dc1c5313a932499292e53e344b92a63a19495435921ac3540cfc1029f9490d64a828bccd462ab2945c1f65aaa91d329378a8c9a0cfc4dbe52e2648720c8d094cfd1746aa45490246a5c27f2d20d41ac883a3a555f0b (by decide +kernel)) (br 90 
(chk 8 3 3 2 5 13 0x01166f1073f4bc4d93f4be829bc0c90a2657d4d4ee6e4b65214d95cfe1a097cce524fe1ac9099cbe83014ae2e28228d2b486524ae6e86cfca0a1a9793b038e8649f29cc4ccd2548720c545319f9f24a43f4a90e1928ecfd6619a43a9a8ecfe1a6f099c347364a572f85a5c2368b909664353732483236b711625d0221a9764b162e1331b24243a52899468db15f23149720c44d2e4cbe44b94a4ea36b311a4b91d4e9330d85837c2c85a0d2aaf (by decide +kernel)) 
(chk 8 4 4 3 7 15 0x04844353e4dcbd3b4ac4a5029893313a4e6526acfd662b2a0a9499356562672986c2c21681294d59f90995a8f170e20a29d5469092a6f5481d4815498252cfd362956ef910b4996e6a92121d2f1527c98a59a43293042433f62ae485b54de22685cfd371d1324da6e4dca94354e06acce5e4aa14a919d0d4dd3e29d3314a4a54f033e46a8f243a7c4bd1d62a5289acc94aa4539664fd529508d4384c67ea913f989670b4a89560c352e2648d204951032553f94a5c4a90246a7c4388127d1a45c42d0246a5c9f4a8eb0d5188725423495549466f4dc529822154654a7c4fade36097ccd136aa6f1715b2a49799a4a89be46a8b128d17266571d14658a6297897cb51d4c5ab0b08d3e98a0fa6b0b298a34975483e91a814f89959ca40ba992353797946438969fa8aa35630d3362b6b7314a913f0b9bc6d5ec9 (by decide +kernel))))))) (br 95 (br 139 
(chk 7 4 3 3 4 13 0x02a4b121654916991192a6469d07316a812dc9d4ba4648cd7671524088bc58a92d44ba74b18e923354206cf37878b1116a94a4a71cc6a8e640a5d927d04c91b15ac8b57c96e2e66a2d5352dd0b2752e8f1612149f274b18595226f5123a46c2d921cca0a1e9d23d6e918469c41cd1a45c3d4128b0147442a3a46a7ec92c66a2668d2c446b245ba9aa9c763331 (by decide +kernel)) 
(chk 8 5 2 2 5 18 0x04944594f1d42c9295152d333263a8594e545132ab33504a742d2f3f2ce45864a737722d674384053a4c843459fd6e55d412dc59e830b4352e0a3aa92e86cd54f2311b19341858214e2a714e2acc91d6aa58d463b310972dcb1858216ab6d2c5318ec54949231f48142daa48d4d829f225e974c4f927f1522a98c8cea04d643054a533504a7aaa1b2310b3ea1a97283312625cc5423c7d25d322528aa4a7d22d52f94f91922a4251b4569a6d22ab3a628d25289a167d12398885c55630d64cdc4b9972dd3303aa669727c9929cb19f93598a2b2f8e96b53535485378292f5cc8acdc5c93a9887d195159ba5e16475f226cb7a7c5a9575ca5c869faa72ae4b88d274993f9361054e9327f45ade470f (by decide +kernel))) (br 135 (br 83 
(chk 8 4 2 2 5 15 0x01621ed82628f94b91b1726a97983052644d93d3f4429376f5287ea149b5893e324854c912334974a84d98a4ccf63a19c338b1a8a471713f1d46aac2e26699cc914a589f26295351066a6b7333cfcc110227a671cc4747a5e2e544c12a2609532f82cdc2353f59e92264c91f4a91514669ab10fac18e94d305234dd2f82c340c65b98aa5282999e862c8c4fd575866b3146a322468d27c2468d559330d8e860c8c5be429ca360a9d (by decide +kernel)) (br 91 
(chk 7 4 2 2 5 14 0x0f9274246a5a5f79115a5a567c89ca42a0a7647971793f4ac6aa0b2f479fc4588e534472649f276464788f3fdbd17292a69579ca82988a893b2f4788f9fc2c4c4972d64208e47a353f668274f659d84b9435623e627471214c5f214d46b343393ab18584954b775360a1313e54d454e68f25e2f37 (by decide +kernel)) (br 75 
(chk 8 4 4 3 5 18 0x09aa829ed2c9aa83172c33126b2b1192a4c58bcdc4344be02d54c541918a8c34c5829317c81253cc05416ac8c62c8d89a7a4dc7491a3af918a549a29189560c16ce1592051e8d166a5cd44a8faa9314a8cfcb3a6b494c4c7c662e24b05262a6a33179bccc4d51a62a323565e036c52462f717356ce9aaaca504066b3d4855953cb0d9e2e97ae4f213559d4f2a62e64d848baac4e6429a95f9eb55194a891a561a2ac97c34f98988ca2a98a6aa6952456f7174be6f4711a5c8b52e49910d2663b139f9132052310d289742ea3246b553a152752752a2a29d828c5b548f09d6a9f24c836b551a40992ab24690a0ab93c9fcb09aa9b972354a50be39aacb93c8b52a4ab2e45cb045ca752a4e43393b41544b3a6e95b060b0b (by decide +kernel)) 
(chk 7 4 2 2 5 12 0x0909732313d3c99a4a83cc84cd2569f474152f26697846cf68e9f88da78b32353a2748d4789acf48b2747109d456e647a35720cd4799c3c91b2355c5c0cd31b7cac2ad9a90a7a828c19783ea344093a97a948f060a3c7133aac62a2a97ae62f37 (by decide +kernel))))) (br 139 
(chk 8 4 3 2 5 16 0x011e58a631904ba3e26989621655346d6a82c752f097ad68291c045890b97b2408547aac97a7a7e234fd135a7c65238087d0c52a65e9fa5ca3224870da3ea54195524092e8d64a9c23ca519a90cc44091529ca362829ce280cd48728e632311e2a33752a462963b05468a7cd51d26a20489236028e8aca6a8da7d05192524091aa097f53e628c9fa204892353150603232de3e48148d1533cdc918506df61989668c88cacd3753d3122a60859206828c8cd230722da1ccf475583890a4691240b1495116409527d06721d0ab31378dcc4628c1314891c50a4a881549faab64851b2422b59a48c54d67aa0a4a98a9f2314f5598a40c6455d4fafa4b2120264cbc0e28b628fa3c94b051152058a3e93a9297197cdd2e9f (by decide +kernel)) 
(chk 7 3 2 2 4 15 0x01314059b0b22d1d2c453a168708d47501354a52e4ba475372650e972528087d48d318ead4458da809663e909405414c48726294c750b4c80da1d3607d4ca053e2648d5395211aa91029b58b2427cde4b88b25d4a2a26ac752b4e541a68538dcb13443249fa4a730b0a790a9b6f4f64705 (by decide +kernel)))))) (br 131 
(chk 8 5 3 2 5 15 0x04ad3b4345296f291632dca94a53e1ac1ad1a8f5dc5c27d4d4da76f90572f8d61266f25e9e1378bb351d4f835a3695a8c978f892c744f8deafcee5e47497a6e4b92aa9282fd5380f35f15f959de5e932245b952972556623a6692aa9c7c1e64a8f9528692e999875743c894d469246a775f4e63b2f4db243aa9a59a7a9d92f2e423c8d62ca6a9c9397a6cafaec29365545532a49b539722ccb92aaa1151aaa34b72a4bc9429b8988117250a3449adcd50d6a99e8b90d6a716653aa5633b8e91f4cd3709b23ca18ecedf30f (by decide +kernel)) (br 135 (br 106 
(chk 6 4 2 1 5 11 0x00c6308ca38956c106b4849544d1e49a9489be412d6e9716e494953d85493b5f35a2e1527b5591923c3da545b91f139da5609da5ce5352a32b4ee162acacaaa282954069b2b152a3c4e5eb3 (by decide +kernel)) 
(chk 8 5 3 2 5 16 0x02ec4094a89a6c27d364ec144e8b4d749d4d541959694e5312963e9b8afa3a4b58e9b0b07942c972ec9d9b9671724a90a3e7ca2e112a708f53c4cc6959661478fa746d5341e502649254be2652c4d55992d4d478fc74358699a9263c9920db3947c7b52c1452a55365343c925588a9ce6271d8c83e8a51e47d2c51f371054e8b4cde9a58caca5a9b1d27223ca527cab2c69b1f85b048d17212f4d91f3509b97b244c682b1282a4d3656295474d5254e63e2a71f29e4d8a78f8b343d2c5064a5ad4753ac453e6a5ac9b2cc50aaaa7976a3a3e769cc4cb3a9a98cbe3a26b3b2ec24d1e2c45f6a3359dace2efd09d2354d8597611a82982509927ca1d3620a43c2c42c3e6be85d2d534150e9b8f81f91e438e74b1ed6609d2ea3c9b1268f8671eccd4d91f059589d90e8fa6cbb25f0511f4dbe626b7 (by decide +kernel))) (br 155 
(chk 8 5 2 2 5 15 0x02ac416369c983132be3550b28cb7378f93053545c8acbcb7899751b4ab4cc51aa62f0db2f44c17d46439ae3e4fa8447c9f5087747c9f8285b9dc6b46ae46489d1f5823a91a4154a4ba628a852d7c6d015d5d41a6cbc295466084a90f1b0bcb736c2c518ea4cd9255be4869f252983058f9052947c83ccbd212546d52b5414b05254da86b04b74f85486493a79254811b54ad53fa6c254b185a2e4ec0ee8f1b22a5baec98a2a8d9620db2529a5892b1b5293a60c2c42d0d45d8252b554223f0b45c42c9d2593645d76a14b884aed392e24da5646e72a51363cac285a362750d536562949b2dc86ac30b9cb060a060a36a53697f27280d7c6d4ea85f28f202649565d86d324ab8d8a308f47e36a52324d83cc649b4f89b64b060a27c4d8fac128c8da3df2a7 (by decide +kernel)) (br 151 
(chk 8 4 2 4 6 17 0x00ee6a9831f22f131aa85acc2432b2571347c896aa6ca713e5190b2dc506168eaab2b3b8471dc9da02929ec7f06b21a3f8ee4693352d7c8091b1da6a628ac7d362248da16a7a9695a4c2e8f29724a95a3e9b16e7b1fc6093652810b513069a98c75335064a142d51eca92dc44b0602772556627652c750d4e49ca53770ab529828bd051589811b5553e9afd28c28e971753b241432b4e4ee4d94e096438ee908fea0b547b09b95a26b7598a4c74322c909b52a7ea31f23b4f29f41236a8ce4baa7247e832ba6895a72711266494a4fa3e9b1265363e89adc2de9f8fa569cc2d8305 (by decide +kernel)) (br 143 
(chk 8 4 3 2 5 18 0x01129b2548d284c142c14a5f8589c97cc150a8c33442e4a8e956a221d0b0ee35a8d822361208d4493ed510e46adca6c34fd4e454e2651b0536284790f284a8294b553908ed5d367eb044d89743adc4d9ed665054b1369ca8c28e16c11ed2a22efd11a9ca8d4e08555b164d539436be9b2be26e164aa52b329e36c9182a096e52e7251e629a8aba9b3552e2e14259b551b52c25ca52cebea5b26522ccc12ee661824e97d012e44c68e79266988a560a6a9c93a55a8c5cac63b190e25466aa0a560a3a5ab642c2ca909da0adcab26c69d3325cbabb4d45094aa09564ba7c42666c99290d5049f0f24e9f2a11414cd425055b5365664acdaa256b315b2953ea9cd436cf6363249d295190b72164a5349d9592b41042a568d8f26d2ac9d25d3e64a1b3509b4fa3a5288f27d2b21c9593e975bcf58305 (by decide +kernel)) 
(chk 6 5 2 3 6 11 0x09d92e55a84358f655a9c4ba96b34c482a631b03ed3dfa09330b249720a485aaab5986a92f4f899fca588d29719a7a3c55ab69f (by decide +kernel)))))))) (br 133 (br 129 (br 99 (br 100 (br 77 
(chk 7 3 3 3 4 15 0x0b30f266ab4b7304bf2544f95f5057e334ab16f05878a8d045f92a66a82519835f2ad058f8a52928fab4a32fc4c51594b3455bf65e19a7d9bc944955a3d879254c14161e21f255055509f949574397861518b34c5150a13eb057f3311a11abf47c7b2954647d6e4f9823e4c145419b4397ccd5b09 (by decide +kernel)) 
(chk 8 3 3 2 6 18 0x01aa455312a956848a3294ab8f893c7c17c731fe12ab569dc50d334a6be9d955504fd012a499e4ded53d9469c89528d8218da2aa2adc95398dd7c979381ce4a95abaa1a735f5554b15fbfa861bc37929294fda0aab3bb3a8c5064a809dc182a2d7d4192a529894184c9e5e037aaea2a11ec910f29713993a7693151959822b4c193a561e414ab4263eb31fa1faa1254fe4b89113b49d3938a35252b4a186f92a722350d9d9314ed438b95b9397c29838a348184a5c2450d3c902c151849d171fd2a6f59860a140ce3b1aa5f1c4de84a443c94642a2a59a5556454475664ba8646e72d50da3e92ac11830d22a60bf41c51a2152e869824aa8d26bf (by decide +kernel))) (br 95 
(chk 8 3 2 2 5 16 0x1170639a89d92885a091f8ea72c108110e6f4d53a2729d0e22fa3546122cd65854d27488cb9a9bc8d568a6a448f29a46aa428ce248c25414941c5014e5251f5469d2844eb04518714551a4790ead4fbe450a9a408c24e92f2e64ec9d664e5354651d6084a90140a8c10279274c13e5260fb394da8443899d464e97a1eb31425992aab0912cd0ead928b3202c110e1c49746ab6121827c91aa326a37aec4a93a4b91e2b4a143acc9a92a46aae2ed5049a37375da5e56a1e8e84c49193a7c568fa8ea1c3e92a4383e9ad2286a4c4f86f488651c50e49aad8224c4f926872927d21ecb7c88f3f44e8ca8691a934b8a0ab72750d1f4bc1dd2643c3d66b1 (by decide +kernel)) (br 85 
(chk 8 3 2 3 5 15 0x02c52f1055065f0913e0734952baf9bc84a7e6e345251633b92a4e91b410739593f059789f163411a3052964e24a95b444892e2628ea72d1468ee7326695a62a197c274c168c9e1ecb19a4ac668712049d284ee2b51b379793e4a92b27e0a25ec149c36887a459ab70c12965f05255a29b12a43a8ea5a761cc779790110f4e9827b282b710f3dcad1b9389d0b7529624ec953b4ad390ef2f16e8d98232e0b276890f039a766890f0fb4a5f438b81de832f84acc35982234cd4d84dcdd19234a32c46b5555a4a531628ad2952a255660be3d9414956621d36b709b529124893ac10d6a3255a211aad344a32ce2f1f (by decide +kernel)) (br 135 
(chk 8 2 2 3 6 16 0x12b097589aa7ca3c10e3eac51e4f9e48a8544dea912f56952976a84de4e389e40dea5c59254d52f262a6caec623a8d3064e8f5888f08f5899a23c9f82a349d20a4ea5d6ecb056902609ec873c95221d2e0f29d9ec974e850cf27ea1d421513ea3c9d13a7925c3f50ea158858a1c298c22c50e629e50518a8f528870fd6091d1b5053449d3ba84378e63050e975bacc5b92a3c93a8294a6a882c9d3b45c185424e91b4314d5896e2949d82a772b1f51e13abd88f2eac495a72ada869db5450add6693080a955a6594109d50c94928ad14ad12751a50a1c68b356e9b (by decide +kernel)) (br 140 
(chk 7 3 2 2 5 12 0x013e5b90547b2c4cd292c48fafacc5088124d2e146972854a08151a3d82047b2c4fa6d4a23d830511acd28d6e2128d94a4b9828f2624fb2d633716684846a8ccd415170a15193782c256e11e8d25ca515a50a8cc12cd631f (by decide +kernel)) 
(chk 8 3 3 3 7 16 0x021292cbd3e9b28c9d8e63e8c55190eb70a92b4a526ebe24e4da3e6623e2ed506f9da2e7c895a1aa6a3c95a8c3baeebe23e66b11253064e09b4fa73493052525e5e27cd52dc479094f9529b32c4893e9728e8da942951ba6aed2524e49e828d88f92ce44da8e267270b724d1f259ca1ac19b9415353914a47cdc2c5964da9a9ca832f282a6a724d541535399b8a0c965ec19585064b6f51d391414e64a95d7c49a5c68a5286a5629b4992cbc92947ada5f17598b7304a528b2b0b93464a5bc742a53e2969ba8c8727d6e2dd25475aa9b058d352e28325235f226d4abb2964943ea4a95adcb14bace3f05 (by decide +kernel))))))) (br 91 (br 95 
(chk 8 5 3 3 5 16 0x068d049f145555225a9524fbe42ce5a96eab1b2632504ca45a25a85b4fe83150535dcbe43c8c275029893e92821a5f21ece53918b92a49f8aa5c4c8ce4693a494929b52e0de1f46533a44b52744096a974d91e27f39122ad1199fa74369fc4ea725699c2d672569224c9029743cdc4c93a0eab9354ab09d98a4a5de5e4bb18b9264278ce9125cb507d36a75370f23a84a6aa08506cf092d4830da50529426927d1325ac3646099424c955a4484d040da42d05325891a5a9369d27e622825b20d374c50547840a74ad0ca479411948f4ea643e91f250814c53ab50814a6ce5cd255355523e6f094bc9c1333f2744ee7c2771640a6e9743882a753114198cbd534fe4f17 (by decide +kernel)) (br 67 
(chk 6 3 2 2 4 8 0x01375a92f3f4142ad9a4789926e8f2760b2713a86941274d14690920341275561b49f88d9f647015aa0b2f (by decide +kernel)) 
(chk 8 5 2 3 5 14 0x04a4c921246aacb916a9d143534688fa47d44b52a9639f89923cb54ec3c0b67f4c8a5504d1559272e52e3451a15da091a994e9271f56b230d13f8c5a3c3ea04773993f37282688d1979090be3686e9911b4893248d3a3451746cbd565053515731494992761e45e32112512528ca828d1068793fa0902995ab3429abfa829ba3ca091a9f25e4e4e52926c3e4b34c91a4bd8442656d10a52e53f4112e46892a7d5264d465e33f49282b199c2fe8bcdd4a4751a4dd461e1c48ba828123438966a08fe991375064e7d12740ad48f4ec14046c8d37b3a0a4c9fc26f9f82a7c2568382a6e8f93827cfa869364ad412651b050964dad41fd1a4d93ec997850d065ca349f4c42351d27caa9fa3c4fc674197247a6cb513f47a642047b5aa761eb1 (by decide +kernel)))) (br 95 
(chk 8 4 2 2 5 17 0x1631564697c13a995591f0f0992748d2450626546182335f24e91aab07d60a12c935419a46be5564347d2349d588fd2349cc34ab425926a99d3624aa915256891c54f90ea8299d3eb12467cb544d54126515aaa6251b24264a9324b125662478c92352260931324c123c46aba7cdc569771fd23235565893e01d6637191ac4d512a4d55a245625abe4988ab9c976c19ba1c5195a28daa4e88f2040de34d64b94d46eb13544fa62c928c204832549e4686f2b4c9474ac95a648e5352a48d1baae9e0af4f122549024e91aab10246a7e5c93a9f2f8305029aac4d52ac58a6e36a6a6aaed0f170478ce856094146d2f53421c8f3192f4151d4353e11e4720c92a3a3e9566740b0562051a64ca2450955c8daa27c476ba56a1a3ea6684c8c869564fb045692a2ad233164c9c5c93a20499649520da912050e15281434b92753e97 (by decide +kernel)) 
(chk 8 4 2 2 5 17 0x00ad2cc834746e43947938a0d3c817caac8d0a693a46aae9e2c4cd3e5519b8a1d1e6614f2c66b4d97a4a2c5518e8a528292aae4f0507ca7e5892a2c4fa46a0417c9756a3a48aae9e4164ec9039b266e5c86f099254a51bcee5c91a4d8ad2346db19e55118a7e936c114a4ca75560b940c140f29945e5f350ad294ab2a505a893b25475196a8b11363c87d20d1949d0507d3c90693cdd1d58a3c162370d491a798a9b89945d9a4a8cd2545f26cee4683ca569b9828ea664eab24e16698b1b2747411e4e415593ca3a7d5891a9d0524f2614749d5892e46ae53f0f (by decide +kernel))))) (br 100 (br 79 
(chk 7 4 3 3 5 13 0x058cab97c9b49c2f93693c6c09159ca4954b859aa62c5067d2355e2553724529264af5188528c953145192a918da044bd059382f9f55e609765192a2ec95b5a364a44b8b14e4c140a633b99852502ab9773b25ead91a51906a9abe2f0d (by decide +kernel)) 
(chk 8 5 2 2 5 16 0x0146b50de8aa6697a4e9faa499a7e6abe497a3a98a7e96881264790de7d4fc9194acc2d4fe2d65e16761998b32b4b526240922a39f83eacd830d262999332644b6672f9fa4a089378f69925c915992d0c71b7c837a7f2f28c2629ce0cea8289cd5653332524cad61a20c506a696a668d0de39c4c994148d88d204dea30a396a672f2264ce0a978babc57a5e25e58c9e1a7ca2e0b51f55240a0d2f1172655e4bc4e7e25a92933275990d3e496c5c39acc9b0fe57937058dadc8b871246521c4916aa7e0433ead4b34093b205294cc37c5e1a952ba989294b52f4c6663042dc9b9397657d74a346c1d52a97a0a9d8c1a769598aaa4bcaf54d5594a7333868b39aa9bcb5417c89da7e24e36a326697091379464babe2ebf (by decide +kernel))) (br 90 
(chk 7 5 2 2 6 12 0x1334fd2926e4be5241636af23a24c9b2548121c21d06678d80a294cfda27ca4c1ed2a87227175d96f3351521a7cd544ea461414165a4cdbd1537cac1ed2b93a2b1d57ac4949a20af52926d112d3f95e97c3497a764e0fe8313b139f82c52396a7e2532d4fe1a7f5d8868eea99fd1722ea9abd3f0d2499024e93243afe36b7 (by decide +kernel)) (br 95 
(chk 8 5 3 3 6 18 0x028d033f2b24092249b1d23306488ad499364390613e471b093a52af0f6959983faed1b2bc1f63a0ff0d3f48d0863ca3a7d5da4c3ea5410ea8c764e9d68868c351b4cc3d87f86a372308d68a4a246af999bc2be469d0f692a055249417ca64dcccbb4f91b24aa921a68a4abb7c896aa43da2b1d1472be6689aee2e58c2d3271bd3b4fccd1307ea5a7d1ed252553393a2a49d374fc49cf34144d17495335d8a8ad74d22a96d051716bb1c95220fa3290a37a4b6313f3ec4e3a9363ac410eaf25ca4a06664b424d624ea0225d5b336388d92e997c866abc25666bb25e2ed515224d136884fd5349b46361261f27d89cfd2eb7 (by decide +kernel)) (br 75 
(chk 7 4 2 2 5 13 0x057ca416681434de42983050af3061a2a48d40cb49990651cfc102a324cc196b1c416ba569314a448a6260a2ec796a949592999a8a1336345d3f0de9fccc930a9378feb30af4895156a2f2f96896ccc770ad2bd330d0af99acd2b91b544ac994e95e868c72bc2c686a765e43a4d172563353e86a2e8304c8c32797a8e9facc31d1797863932b1d05179fc4e5a256af15f272ce46b7 (by decide +kernel)) 
(chk 8 5 3 3 6 15 0x00a2ca6369cbe50d162868b13b84caecaf5153f3310d2dd3ed125646a7208d49ac49b3f8b112fb1a4cb32031b127334e4de26c9521c9d11d80a5a990fa525294de5a4698ea514a2467d0faa5469521f2a09f5361f43ed1cbb1831d4c93a4a896c5c2568e5da573386ac55e21aa30878dacca916625e6f2cc51495304df3327251c6d02af12a254ae5284dca50d46aec1c48524cde2a47146b1c668a51f493938931c66620463176930faa59b8a4cdc5169294ccca2cb527918519f463b348693b2bc932cc9526c9f1b0fa09db1e530d4295e494992149b66a83333782399a3894d1852554a0499a4aa0a2e9d0e28541ac53e1f4c50af4753927d1ac72de4f82be1b6f41aec8693e436461453ecad0d2cd072715e49a2e45cb1a2f6da79664fc6d6f05 (by decide +kernel))))))) (br 99 (br 129 (br 130 (br 91 (br 143 
(chk 7 3 3 2 5 14 0x011b4ad42772560c59391a4b2f8f683093992a34bc8f2949d3d92f9590934636b30c5235464f95210a48a82f92347d5087752aec2fa1a0da5e24541274b36690e4253e9b1222851a28448942b38b877234972440baa59292eb326da2ab (by decide +kernel)) 
(chk 8 3 2 2 6 15 0x01ed1b13d276d1afd6c55d4d928b311ec124a9da09574953d506132b2ac95a6d13097276be46d09274a393a9747b2c4793656c8f51d969f29a8d98223655be44ea7ac111e1f25299a9f4dd341bd4a4eb2e1256c65977570f9306bf3927632d3b8cd368226c4193647aec9328223ecf3b92cdc3b97647ab65986765895a0c9d1371332d373e9a203ea3d272b2ec4b93acb14d959976b4de4b0f086958f62746d2351347884d24558f72524ab1926479252e460c267639cac7c8fe479095068e49c4d661f4c927c4dcab25d2b8490d68d1c44d421933744d2b8484f68a4c47a6e7c93b254d852a348726c974949f5049d11e95c25972f2763da3613ea1122c5234bb1768f2966e23c84a5c56e4e9f10e9d2ed9632cbb474934be2717 (by decide +kernel))) (br 85 (br 81 
(chk 6 2 2 3 5 13 0x08da3a9ca4a494934eafc3ba6e62cbc5498acb122688bf1f0835092f47d8a4082f906bf4ad3ac11ec62a5c4bd9609337b0495b45176292a4ae3ea5 (by decide +kernel)) 
(chk 8 3 3 3 5 16 0x04dc4deb24892624d4aa72fc0f9938feb3a797e4fc5c1c4811a54e1bc8d3449b25d521a2a94a90d3e4b35888b99d3a3e48d06753a041ad1a4a90e4db454acb0974acde23642a08975895547d224d86f1264a8694eac56608ec6e4e418fe6f11af950b5447d2259838a6e959bd420c638afd2b2cc4990d505212049f2aa9d1742892a6e41aaa86afd2b2cc388be1c4854f92246d06a74e839a9c631bc319741553953c345fa56598812448353a766a1aa5f2855327c64a76bf09d508a786cdc5f9424fc5c2aaa74293b1f8c82e92f50a32a732d4a1cd2b47c930134694fa9d1f44d2b4090649a74565174b8a749a958a3540d66d1950234a3a869268525e8fa944092241a7536c1 (by decide +kernel))) (br 100 
(chk 7 3 3 2 5 12 0x048a769288ed3e2eb327c23b518ba5ebf26c2ed2e508f625e24e7f4a92eb112aa907f3e95146d0e8ba85662849f1ec9d8f921c9f97c9448c2536d512a439663d89b24ca72545994e7b978a147c970a9464deb329c958b93e4754aa32322942aaccda18d19294a78e8a7868614bca743536c1 (by decide +kernel)) (br 82 
(chk 7 3 2 2 4 11 0x01665093e4d9a224cb347c6c2ea5e929369c93e9ba8c25d8a2840c26b5391f2726e8da72c54993927d36c126e9784ba3d758b8813451a214972352554b2c4989f08d49a3e364acb92cd46019ebe853eaa5191e421e3dc5d1e3ea359632d82b1 (by decide +kernel)) (br 88 
(chk 8 3 3 2 5 16 0x02a28baa51e23c950de939f50d4fb2c9793e93893b2e1e41a9d1f0a709f2369e8f8d97623f1d4dc9f518a713d4947b4798b46c5c870a7a4a7d54a6a9f65be412a4ea8ea91fcde4890f20c29c66aa41ee4e7d1d51e508fe1f52a1412d8f641c9ca34e9be2e6351f0d68d9066587f37c7432e2e97d1c54c3d0e1723291c7d0954347da7849e9b0d42c6c51e4e97b5526b310d1c5aa21a4fa8c38b54f284843b553a46a5c4292a1969f51c6f4e8959bca7868bf29c90a826595442c663ac1 (by decide +kernel)) 
(chk 8 3 2 2 5 15 0x0093d3ccd244a18da4a3ea9cbf18246a6c47e36bb11a488e29289d22ea93e89dcdc93c7d8aa311753a6607ba794e4dcbc9ba7b174955260b2c49d268fa2e4b82362e06f2fa453ec55d92a0f6a325c54446be44ea5e2ecb1229326d522744d952f945d4246c9b12262a322769320d424a936a360850897a38c52a52587a4c1fd42608de5494d24a9b46ca5d3c54cac37c4d272f0419ed3a27a93a767b628439bc4792e4ea05521ad1b11b8e906879528750c5d66d5 (by decide +kernel))))))) (br 100 (br 139 (br 89 
(chk 7 3 2 4 5 14 0x01ac20e76472249d8d67f49c4b8348f28520d46bb0378975107f6ac24d697a4e518a79127f2a4fd0dea343d768724e548fe4b86f44899c9c37a5e7f56889c9d824bd1f25dfa3054eab079112a7906677e8553f58293097a5c8321d139d889906451bd564986f44946b72765ba529aa5e2a3254a5354bebf1b (by decide +kernel)) (br 83 
(chk 6 3 1 2 4 11 0x01f51a4f9265591224cab33bf497a268d9568fb044492e3f91b93ab4419021f28d2248320542126319773749d1998a3ea3 (by decide +kernel)) 
(chk 8 3 2 3 5 16 0x007148883a2a714c51a1f45346d0a9f10aa90975f82c4e29f25e0e8996ea102c4d67152e0e8d96e60839a344551a3ebf41947d58a142825b2451b3eb057e930428d60e4b88f90e9daa4be608f909f3597c469e453cbb4ec9bcc43597d1b0927693c6cc15fa8c304fa468935d8bb4ccc128698a7d1f5191b1ac3ea4c3eaed428318246c8328d768903ea1d7e4182fd1a42c1d262fd1f5183eafca360a54368a3354fd0da8e9267eb057e53c5f25e3e23ac125e2644d4a05f89c74899bd122fd1f44d2aab0710368304583a24790474292e4a8f9419073c9bc34a0e2fc7946879429126344cd61093598c878f86d2554b1fc518c1456663f92abf0be4490617e864bc4c51a62529124a92e60c7d56ad (by decide +kernel)))) (br 83 
(chk 7 3 2 2 5 14 0x0038ab4a5235369f127234e224e7d60846a4f3b51a4c24e9da5c89a6c8956aac9d860cec7b8797e4f9465692b3f5270f74b43c59a2624e4697e5195b51aaa960a9499664da575198cec54527aaca65e2844da4e8fb041e51347d2e25e86a4e7944c6d44889a02794dab5571d (by decide +kernel)) (br 142 
(chk 8 3 3 3 5 15 0x0106b117693a36bf23ead08dc957e9b060d7c9bb393359d4346d7e284a928c7f26c494fa46946bf0adba892d057e4da7e0e1829307d1be2650c7b2a50eb327cad2269b0c12cc932aafe1f3b16649d264f95a43c9f13b87ccd368dd1c18d068f8930fe8fa4e87accad928136c192c7d0e27d1f235461bc871371f89adc2dcb389846d6651d9cbf20e4eab17e57d13598296ada8aa42b4c13ea6cbf2ac5567655c4e66322baa03590b7d755760d24536565f8932dc871ecfb510c6d26a3290a14994347d0e15d3cd469a98a764c42456656943511e65253d574b2920734983a86294a95269a988b355c3e4b2f (by decide +kernel)) 
(chk 8 4 3 3 7 16 0x04ad1321a7d0a5d261b3326c55a76505825287944ca559c240deab4ec7f599362b44aaccafa6ca55269a16f5d60c942cc27cad1fa6e8213e9b52ca6a4c49a673b5064b0718213b89cd460c553137a3613e97824d4698ced7e8d2c44f90e5ba84a52cc5092e2849720d1f5588faad2f5183366e8347ca34f89f4692f1fc8725e9f0a6794dab612334bf4bd13514448b74d8a3a5e9b2fe4e8d8aaa6cb39dcc48da67393e8b74bc9f12750d13559368f9754f87113e7f2a484a6e5e4bd135bab43f897a1c2965e9f4d89da5f4d49847c93b5d34874bd135b9f64af90aa2966e20f2f89897d463e05da7e0f3b2ac4ba5e36a0ead0952acad20e9712f51388ab44ca3255229b2942c495a0ace1244d371419dc1c2ce1a898aacee0f2f99819a7f5b93f07152ac8ad2cc7d5b9571f16624e0e52cbe4b29 (by decide +kernel))))) (br 91 
(chk 8 4 2 4 7 14 0x04ec6f12149a3e95947251472945c41844e5e938d92111a5693a8728c9f4dbe4bb24241996849438b88498377899178f892a032f20c65c5c9c95b1322e569a2928ad546029c93b1f7c865c5c305068988949517659bc54eaa484cd44d5a15158e3e8332e2e23ea52344da450133483688489067f37be66eab067166c11bd066595628459a1d132ae4a12b89acccb0eeab059a852655c965e49d1321cab2ec318cea6aa25352f4858221ca14e9967d08eabe9b3191a14a305429b2ed0e2949791b1333556d17c8c13e44ed375da3cad9562775b2ac7b6aacccb8bc3c3ea4a2ae4e28d4b8f87d5246d496522426688fa593ab328cbb44c4191ea8b2e2e3151332cb347e1319 (by decide +kernel)) (br 85 (br 124 (br 83 
(chk 7 2 3 2 5 15 0x056cbc5f5015369e8f94a8aa4a9a889a368b9b42d94a40a75820ce1be5e46a264be373545c1e5364891f4491746a955a27b352fcb788927cde408ad6294a46cbd1765cdc8a92f52a2e0ff2726e8f86f47e5f3524e292929e4851b4fea514a9b2355a49c15a6b97a3e4fa6d834129a4e89f978f61ed360f73945c9ba272f568c509b9a88bb04796289f46cbd970f (by decide +kernel)) 
(chk 8 3 3 2 7 14 0x0a310f8eb040e74353d3187a6ea0b2ca09424491aad14a2869ec9c4514f8bc4c60cbc48b2ec68f88d06b97848d748a57cbf53d2f12f358dc104912c4cd3fdfe6aad27e6e4d51b564a53046081bc6d5a52d7c56d4c56c7eab091261023d944755053a3154147c369029b5288d1013bcdc4e8470e33917c7346afc83518cd10e46a9596d10ce8d8acd7d4643c2fa84ab94114144a2e6b978cead28c97c6e2628c91354ad21d4f15cbb13a8d94225e5dcd55a7f13a508438d29d1b48360891284939ad46935f92f55420cfe9cd04898f633c3d660ad9ba1e6326ec52a4572be8b8cd44c7987ccd41090a3b635bd4b97937a992f8d9fd966f (by decide +kernel))) 
(chk 8 5 3 2 5 13 0x0658393d91250a834d05d4047b46c794a8fe152871fc8950acc4bc5f44d3d25602909221fd42a5027ca399cd57e25d66c12821b4379b94a534c12cc0d6ad899964a966a51968997e598de2e32c469134d2fa44b04a686522582404954ad668fd065f09090d7c896588dacc4949135966bf938bf2be1fd4b3794862b2d132fcb4a4e3f527a0a665fa1eb38b937254a9142774ac5498acb2825f5555059650d3449e82b30fe42a4e2869a4aafc0e2872457e448fd5052559b065e6f (by decide +kernel))) (br 82 
(chk 7 4 3 2 4 13 0x09f12f4fab44f49b1f582932669292b5889795a949f536d545cbb0a129d265d93329d3614e9b569333149da9c1951f43832ce49327d4229c7d3ca6d823047914331a7d9632c544469e59660927438b88ed1c658ad24cb321e832f0b33ecec979532508d0f2469524ea5c8f65967176ac3c4fa4a1130f9d889d1c9f13e9da4b3747e5225c4690247a9658a42cb44c51c7cb32862f19 (by decide +kernel)) (br 88 
(chk 8 4 3 2 5 14 0x11707f47c9d8baccc124c10692a4c6f5999632e5e106cb30410e7b41ace2f0f122ac902379063991d46d25283214344349a2e2451b27693c75822ec4a8fe8723a8ca1e4965e9359afc5686b20c714393e41d2b3791728cf62cc651c526971268b82d23a8c8359561e8718335a369dc5d6610d3c8fe4ec6b39a4e0e27635a37074fa84659269a897a7c93285479b8a90fa4e93329a31a9c9d83a4c83aec0f74f8ba6a1e5354fb2e1ef9 (by decide +kernel)) (br 106 (br 139 
(chk 7 3 3 3 6 14 0x048444c64235f2bf13538a8e3798a1ad1a97135438de1219a8de978c8439e61e2540de8d5fa42c54faec4b812eada1a9b092766a609021766f20413ead2466a40a5c8fb057ea30952759614b41d34978caa42052a2a6d223d1f5193a23cbb4ed2e1828da1d7e1067e9521e53a1e51e7b1524ba1e1eb30ad7c9128d91f6086b43c8346c2035143ca935a36875993ea1 (by decide +kernel)) 
(chk 8 4 2 2 5 14 0x00de8f84d95b4183afc49a0e41c3c11b2a526a183ca48c899a82b32861e4752921ca924c65aec9b4fa134723a13e8108ec9495a0dad355f8bb4944252594a1a0ab418ea4e0e50492c1c5553e5685f95a94a8e7d50be66e1f410e4e8f6b32eca3ab423d665d95b133ec761f3b15a608c13e492c1c1ad133ecec4f890a1a7ca4c38a04fa9b46c7c8b6929254251d9d8f98d892be4c14fa8c3e90e51ab435a361f5094d89d3051b4744da370149acd7e4ec92aee1f6767c93b1fb414956649552930de54b2e1f2f (by decide +kernel))) 
(chk 7 4 2 2 5 16 0x05491f073044d55a3c9829b1275098247814d84a628aa36e211a834dd3149682aacec495179bc6d461f56f29c871719bc5d96504a95d8a74944951f3b30536bf2766087d18256a9d363153506f46ab422ebfa8aa5960de79285770f (by decide +kernel))))))))) (br 91 
(chk 7 4 2 2 5 15 0x022d2b484f90ea6691a899137ca3a20c4991a39cbe770f02c6bf2d14a8b27c930be3891a9db19634d8935ccb35ae4e5791d4acbb12e9f0fa59a1a831261272f598b92c48b41c3c0caaed452541a8225c3f93e83b19664ec9e7645c68a2e05cd7d627f4995e24f5f4f9368312637ace362e29dc3d2f03acb65e7f282578930ff414590f68a2e8d0a5cb48b4b9be2705 (by decide +kernel)) (br 139 
(chk 6 5 1 3 4 10 0x05496660cec4ee6640966d544c54d13468146a9acced3e2368d44daa99926bf16210a632053e27c9525d4a0deb127d2629690ac52b4ccbb14a9f4691d4f48da7a9f07b4e91a4fb558b05 (by decide +kernel)) 
(chk 8 4 3 3 5 15 0x02cd531532b14954a4f330a7d455f8ea669691b4b57623a5d94f5f93a560a92361b515052b879514b5132925466689c3c236bf2b97a4c1771b9d8caa141c6aa92a04932955220c7913b46d2d4acfa4a87d4ea4ca593a7c8e86295554a4f334ae0a25c49afcac84ea4d7e52ca45487f5888d254b120ca94fc167618a4ee4e548bf29937334ac5498a2564f1bc7f21eb126cf23148293aa94b848aa51a24eb15fa4e5ed5116a59519990f25c92929a898b3352853a5e90a4aa925e1831313d60cee1e549362a51aa514f9d854cbe1eb113b58afd2643ca926c58898c955223492aa487b152623509504c55190543c1764b9832d87d44c599ced3ef9 (by decide +kernel))))) (br 131 (br 130 (br 91 (br 147 
(chk 6 3 3 1 6 14 0x014ab95149da364ee3a5d93b4fa476709f20e7659a470d1669ba7227cb3a289f2cd4f212429c93e5154d52cb196807f3ed7d6b27ec689a5ca72d53a8d95f2b (by decide +kernel)) 
(chk 8 4 3 2 5 19 0x050539434409a3231372b2a31312d20e3a9c83dd8c8395c849283fd1c576832f495394f516a88d1968d19d858d24d19193a26ca4ac32d4e642116484b1d053b62cdc4594196a424855258b544d95224d3e59a765612e6251658a6c731633b242d108db98d196d461b0f0d12ce0faa48b4365a34521242d5023507739da464dc361e21ab1c8d3ebb14b43d63418bb4ac3565e68a570f898b1404b94a50f25a97a7253e52a2a6f2121f0d06590972d191abc0653fa8abd9f4c5b193e53a564944dcfad14acbf8989ccac86a5668a4c2aa62cad325293a1a32b499364a53f63514345274f2ce7c88ed252d4a55595c4ebe29d252bc96d3caaa9337514bc89fa795f2118957d4f0d2bed1918a761c0c2a59fcbb27ece86b467624c8b2ec13abd2b4ecafd162e0fe3794e8b0833fa4ca52649d27d671b (by decide +kernel))) (br 147 
(chk 7 4 2 3 5 14 0x15125e4dc5dccd4591c848e9762fd26266bf2bca9d452f8689b8af29e8a5566723909664a5234b4126d129ea30d09da28832fe6721267414fac42a694ced339cb249c941354c94e4a7c780bbc79064698a51a7c974994b414e6772b (by decide +kernel)) (br 98 
(chk 8 4 2 3 6 17 0x09348c1be6e94ccd0f11b1b1334bd0f24d1a12f1bd272b12f90a1e95ccc5393a1267d59c8c96a67174b84bd2125d1a4ec5c4051a4ec8d5e2969348c4ce42a89bd52d52024cc9bce51d0a78ec6df21394cd861a2bd3325c46d0251cb62ec905d94a5ccec9d53e1e21b0f21f2b599469482761f5d53d299190f51c2bdaa9ba732390aa68b845ca4af54c48d215d92e5792954b5428e8da89330d102c1102448e2b9276664749ec5c994352b246518bb498936aa36369f (by decide +kernel)) (br 77 
(chk 7 3 2 3 5 14 0x048c21a49ceea695c6cbb08751cbc4e8931632386c3c8d91b2ed0d49a5e9082056264c366654916494a72eca391afc324d53d828e5f3348d1343a5c12c751513eb25233dabc9d93b46c429530f498554c19babc8b43c8d89ed44c986a4b3b12157a1e5c92652a532f99841ac4a517e64853ebd163fc6c2c4c901e663fabea629cb902c4fb7953c6c90aee469f (by decide +kernel)) 
(chk 8 5 2 3 5 15 0x09d10e8788b49a42b110f9684f29cbb4e63657a7c8794f27c933e636c90b18d91d101b799b1b4e54b5392e44c31a2eb12957609da372344d625da9e1e0a38daed0d2045db553e25d0f2ecaf10a5384368f1757a1e0fa9314aaf5dac4d50a55d95ea9a7ea28d046abc972ee2e9190f2748111653831c6d2110da3ccd5e518635dc5c0cf0f53947235889901c4fa86ac52a40a9c3da5c1ed2eaf6483e9bcb9064cce524e806cde46a671b4dc9d8ba46af5288d9bd01236c910d2356219d670f0ea4694a972752622c672eca32369ec8c4be66959259190d46da3630bb8d9922eea255c2f9069494b1b10d9494a5dccc24e6641c3d6221e6f24ca568cec17d538da465ecc9999218793a5cd3c51c0de6490cf72f9986f0a549506b1326a691abd3ea9 (by decide +kernel)))))) (br 139 (br 100 (br 87 
(chk 7 3 3 2 6 13 0x0456975320c22b4ba9ac452d4ea32a6b727c8acbc3588127d462a54b59aa71b15395a4a27a46b55415465a9795794c4c63d0127eb64190e54d4160856daa94a7ef697ccc8495b8d92d27a46a5b1b5b92d0bba0d5d374f404fcf6e32954a6f1b7ea6723 (by decide +kernel)) 
(chk 8 4 3 3 7 18 0x024c15259d3cde7348c4092a9d898aa481254b34344391ac53784ee7f0d48cbea310151cccbb0de15340c4c5f1377ea1e7f03086cee7e998c51f47321e072f2064096610e48c341272f9f92f99a050362873226770de9512628d3340c935aa051a44c0d9475f0869354a5c28e3681821a54852446d1468125ea27e82a33f51ced1308151a066325d52bf1232b9094ad3b51aa6102a32ee7e2153727660bf45997651b14a999859e048d04ba890e2145291a428fa872253b7eaed150bb2167a51902c50bea98d8c5ca5334dca7aa48d4c49b85f53d46c581a7ca7840a4d535f9664bcfd4ad2344c89cfd2e1cd2f0b609f2f3991aa72b69727e0640d3b44c9727d76b7 (by decide +kernel))) 
(chk 8 5 2 3 6 14 0x021abb2bd5f15e52aa54b2dc2bd663792b2bd474bc6f99b551313e818aba7d8a22d6e18a8695d761526692a9f2dc5bb0e4aaedaa176d503eb35aab7282fd57881adc434a94b53ea5896d2d035bd7c4cd4b1581ad5f4b40d6e11d3d3349ec054b7e84049d9ea974fafb552f230732ee9681abe2052d25a8dd1cbb48d5240c4ba075f27691aa53e14e56a2c40666af0ba4faeca39029740c91a275f0955c8955388b2bc43aed1d5885d48d3a10f3340c2fc8d3efd6a913226419273f106918737cc6c1f48d1cd4e4e92f035bafc52ea25492b48d4e4ac835792d2a54a15a41d2c1169329ee6a9a4657a571b26241c0cbb5b94548d0914b89c0d1b2bd8ab5 (by decide +kernel))) (br 100 (br 145 (br 134 
(chk 8 4 2 2 5 20 0x00934d9530f29258c9d1b0912c662a4851d4b306621fc9123495a4c3c58c6ebe5195e63136b1a365796229618d370f0c0a6e5e9ea9658c9e634d0f2574a946ebe7e95d93a9651cec23493a772d574fe81976b724ea590216eba25576518b78195e870ad96f89ae8ad6356bb8813cf25bc3ca346c2be9a15f3cd756bb2a7a5dd4da5c9e620a79395e7d60a64288a349859a067f4389925a81a1d2e43c87c6d2f5b89957ad49792fb797e579715667602b9e424cb76c54f6f177672c64e51d353b21e4bd2e630912740c974f83a96e4fcdc59e4f3b84ca47c82fd53a690eb2d84c12c69256c952fcaf948b3a7b6514b2fe1e57d366333 (by decide +kernel)) 
(chk 8 4 2 3 5 15 0x0970af29daa968a78d83fd9d3b94c9c49c29d4f4a5629ec6cfe87a5eb70aeaaad54de4e15dafcbd37504a0bf64a9c858d8c4fb042c4ced51831b8ea622c5412122836793d3413e67a0a8e9c8bf99bf6530309ce36be6aa824e484a6e9ca1e51d7eba46862a726056598c6c4953f378e9314ce7a2922de4a5aa9f5f14ea0b565af915714e3c93e589529892b0f4bc84c0ca6932af6a93955cc59b881947574e4af4f6532b (by decide +kernel))) (br 148 
(chk 7 6 2 2 5 13 0x12514d5563699a5a7e91b9facc12558aed3e54a6627d2a9792f2b21212ea70b35864f099d8952bd2f99c34425334f93f1656e44cfda08b3cbcb32dca992c0c2eb518d853e9249ca34f6767f2772f5991546d2f959490b3a4d44992d4a8d540c4bf9f93f49d3f4181a1b1d (by decide +kernel)) (br 142 
(chk 8 4 2 3 7 17 0x04967e2b33f4e5513065f0312b4f93b3065e53853c0d7e4ae97272bc0b19f9fd2d59a2615eb125d2f958244a954e7e10d53a0adc4fd1c16654d464a4ccbe06d50e64397e09cd4c9340a1c9298c44c93318bf44d2b4caa40fb5f9294e5fa630306321d2221d264cacd6e03fa4cfa4890a1ab2541902b129a57e4abf28c8717e51a653e2dca3058a7ab73faccbf05fd7cbb24ca953be428d029ea7e771b0c17c897cacc8b02aebe6aa628f998a833729246e724bc8728c97a375f98851d7c9d93f276092715b79234a4ad5630d (by decide +kernel)) 
(chk 8 4 2 2 4 16 0x0a484994e7f4052d4f56654aa32743c9f94986ccd132829eaba5493115325a895e16e972be132b0bf2cc3f87f4da7c4b922b72a64a86c0c54454cedaa5b92f2bcb74de5654ca35b4a90a0b5498cde0696adc4fcce4a09bcf65f091aaa0c9539898b34cc988a9cc6125a8b54ee5a9ca672b21e1a314bf1526290e9b909494a95fcec53d4e99a4a103392a484a4abb26692a8e769f272162a597f539884894e49d4e12162549227d1132c6bead9282fcff632cc5fa4b4796ade36f9 (by decide +kernel))))) (br 106 (br 95 
(chk 8 4 3 3 5 13 0x0545318ea12968a8cb5274fe533b2362634d4a5faaf93254ca7244a4a04539325da7e4f2328e28e9596aaa4a458a7a9512a57c9e4629294c9c8d97ccc49a2613f339484fc9e5e0354faec9d25cb5a342b50f4a8972ed3f272dc8b91c844ed0e545264f88da364621ea709f22c8d8da1e4bab56ef916b94a4a474ad254992449d2c499a1e93aaa9f97848a6cad266a08d1a6c8daf846c9d2c4d631a65095064e9f9192148c4a67e1f51627a939f53b4101f55a80d049f979215154d5064627e53090fe48c956f03 (by decide +kernel)) (br 135 
(chk 8 4 3 2 5 16 0x08dc8429e36934f53144c4ad9a0e75f90a26b71a7ae9f296a1a98a4a4c4629525b9894355f2b40e9a2633d44d324f5414b49ea83899092124292c0c989625d892cf5314b8fe25d2b2c54e5f09553c4ebe11a58cc52d504a59652bf5d9ea832193c8c0d75f4b91657893c8c24f212e68249ca9929170312d628b15490d93ccd3e15a549725993d5053393a5d261d43a99a57cac10c9d22cbb0312753a06898e6458ea8d5bcbc91a8213d91a7e9f2449d8193214e4f52d13caf4c96f21027533232de4297c0d2f1d0c5499234bd270f99e90a93a5e548b966a342c4fe834753e13e5455b0d18af91091f53e9512a978813f926b309516aa52e4748d13797cac46c356f3b (by decide +kernel)) 
(chk 8 4 3 4 5 15 0x045ab52b2ec5699a42881a1a2aea2d7e42352557633552434336c64ec864e9f12d3f84a6424893f4f8d90d93a06b70795d99a4a9527e94d25541938506429f1dd32af14d5b9368e827f6b2dcb394c352521292936f94748ecae765452113ba8be42b5525c9664858a4dcbe664352140c8193d4352b40cf20a94f96556e242f94a9990a5ec5051487634f8ee5992a4d849d9c11acc37cae960d646a7c7b2cca916e5f16e9b81d7c5d9554f666a595752e5626e06fd1293f9524c89e92a9f2632f129a4aaa97dce1a05493c792ed265788157cbb4fa64b71665492a4cd3d29f455053f2990817d41be8ea9f212b781c9e4697 (by decide +kernel)))) (br 79 
(chk 7 4 3 3 5 14 0x00ad869028d086ab4dea92dc2050d628af54840d7651d7cc518a81434af46846a0667232762c52699a061063167a46cec18258a6ca9236be62c8ca8932a6a5f3386c3c9c96e489a20639092a66a9cd1244a3af858aa4cd1164aa049990253e42498572052a8d27691a427987c6c346529ba1a84893878b5936549475f9189308324da28d24aa92de36129afc8d2f0a23ca8246a0606bf (by decide +kernel)) (br 91 
(chk 8 4 3 3 6 14 0x04bc7f09490f4f3fc6ca094e86aeca7abc12344cff294fc9fc35761bc371fc2b47d97a2c5d9062b4e640c2440a4a98a3b3f818bb22c7f11320cff83092cfe969ba4d2911321cfe9f93649d4c2b531948831dc8b439324dc8e362a71b1324de53131028dc8d5eb5073b1926869664dd294252f8984c868cb61b4b14740abe464dd2381a5c212819fa46398264fe9fd54549330124698a4a910fe94c744c5259bab60610694e0c59e729889b20268ce53121d29aad4c1172dbc88b92d1c3f85920c7d4a4914595a54c8e36bf13225e9984a9a27a998ea5a9896353d1326cb30a789a72a7a6e24e5a59d1cc4abf238d8b324c499672b095a6712af92e57c8e1b0f (by decide +kernel)) 
(chk 7 4 3 3 4 11 0x043ca5afc29696ced7e8714d4ee1e2342791628f0f4bce625296ced77515fa4c2a66f8d89b21e0623459c6c9e96626c868dc3d4f2310f4bd6a0d643923392470324687a14bb4686291a931034ccdf231025d95a1848148d365498b294b853a34c548d5ea5 (by decide +kernel)))))))) (br 95 (br 91 
(chk 8 5 4 3 6 17 0x04a4ab53cbca0c9c971163e9365584ca2c9119c9723446a6e6e879374a43f90d5392f3f46c4292f0993c8c3f92f212b3a1a928fa97a6c7f1565f1093fab72791894a47250fe94c2491a2d2ed516a4c81959a264fa469fd22132b5234ab8e88d6493e0c64c956469fd5a2d48d264ad23691a825acc44751ba89f54e26b510faa1ca53907d97c54586aa9caa69795323541264a756c8413abf1b2123ea83231433ec9494a47310fe8f9b93f0b8a2d515366e6a89b2348f55cbc4dc8e1ef91520a745a7c3eb265e484589525a9324dcbe1e2745365f8305993a6e3ed6d2e58d5f5bd3d13a4dac684a4b3726e86a724e4fa9e8319f54f270b28689d3ec3e47051164e8aca2d2e2628b43a7e04e90d2f434c64e3e8c92148d1163247ca452739a1e4f9f49d5391f17 (by decide +kernel)) (br 85 
(chk 8 5 2 3 6 13 0x09f2640771ae66458b93737823a6235c746d4ca1414f2336a54408d129d174686724240a653a133552348ba122648db0a045493a4cc84d13695521c8f2644c94e9b1324190e9d60c1419c772744ca129993a48a4a6d9ba1e4353329a57c9f246aa4ac264e1466b8bb545691a4a8e626c952350e09f2453254b349509f2449584a4a1fd32ad0a39a9a240a366e1379aa64911cd238789113744c872466aad2041226d9aa549a8a2cdcce8d5384f234a929e2ef9 (by decide +kernel)) (br 106 
(chk 7 5 3 2 6 16 0x056cbc998c9505355d8a8923435693b1704d4c93fa1ca326e5e1215195a94a362ef918323471569211c53e234712748c85d916246d7434698328691204e29f8b936970b12b66e12e87909575414366f3514daba6e94bf41225899e6e9b4f9338c8fd4d5198b851852501358c236949404c62ece24da653309dafa9a94a0a99c26aa575214253386a7e4f23 (by decide +kernel)) 
(chk 8 5 3 3 6 14 0x0234752149f1f412d274f90e9d10d49d2f4f8814d62e1ad0d4f646c103ea54ad2649b2344a8a25686d2054f2725c8694e489234a856a2c6d4687d2148d4d92f2f438c10c60e6631f516a921c49cfd3e86b46a9c4386f1d4870428beb653a548d39ab4458571acc62558240a8c358da978b8469363ecbc25c952350e2f85f8dc5c46c3c26d298e90d4a8da48c9726cfa4a51725c6d46a053ec90818eab29a88b4dcad91840a971d2b5238ba1e046d1a39a9c97236ad97a1c9ba62488a8cc49bc551a4c4a8a626354c5d924bd431531714f91c6c12e339f55228c6725d1a4da040fa379174f8ba3d3ef9 (by decide +kernel))))) (br 135 (br 91 
(chk 8 5 2 3 5 17 0x0244166b1a69564cc345348358a4255824a7f9fa3a751634d18cab97b54a3a6e2ce424956b29d474dc3fd8cce1124b91a4ad41494fa5c94b6b2c652aef2f08358eb72126d161253eaa4628ba8d26c978a727d664dac453ade24aa6cbe6ea5a888b2d4994944e63a95a6e1f64a12ea8df64f5b0e655acca74ec142d516227052665e9895120a31d0d394c43068d5754d2b53d45818ebaa0c154da8cbe6e4849094b416a8d126420ad433a9d56f91aa5596a3e9325384153545c353f24a58ae45396a92a75364e4c93554193c8ca194e494b34c4cd1164ea9f1620a5dd0d734c55b12f82a824b91e98a764f17 (by decide +kernel)) (br 83 
(chk 8 5 3 4 4 16 0x12f2049124e4d91a2c4915593f0d26e4e93911b214f4154ce4e69ea6c9d375589f2729bb24a517f93aae5f050a7a3c9b4f823c7f3c8ad60cd4bf9026494ac517962a6c58881294f248a3556f926a4d6624a93e53c9529458bf44c4f2c525e4ac9d56524a7936629474e64eab13993a760a0d659d8cc126c4f4f2c57cc8c262f913f3708da89051059ea04972151d4d48d62a32aba786f1922628b2eb8b31933371ec9aaace618a24a99d460aab9397b2a3271cd3b17 (by decide +kernel)) (br 79 
(chk 8 4 2 3 5 16 0x0163470a3d06325066a2353529f5126a5c966add067a4d420cf6598dc464f2a8c9d6249d4f5042a35793a9ea0a6f5b90c5c9e87ea5735a080774cd5c4ec5e9f3551d3d9098b9c93d0bb335329ec854d133395064f232ee17d2e8b817d33239393fa18979594d9bcbc15193d1d7622e975c94745d2759a46224952a413741608e290a64609524853237c5ca793693c8d5622cd52ad0d0de9a93ac10fe37acc4d693235888b1e46f52c1445d354169e4d93d0ad3d8669fe834f27a9c88b4fd8a2666aa0c8c56a7a59cbc2474f9ea83176a917234ad9b879155172deaf8c63f9366f55be458891a2e9bac492a3a9ca6f2f49c54963056a8a4a629bcbc99ac4999339cc161a2449b1272fa569b93637cbc4daa30511926cde4ca5556c9 (by decide +kernel)) 
(chk 8 5 2 3 6 14 0x0059d456ba78e654a7ed501662b9e4bf5f6ac8c9b0c1414939029a95248860cbd3598c8d9207d1dab4b94149d14f49d5a478ad1ad524ec5daa7b2ae36aa29192a2a62e2ea59b446f0e2689414952148eea79033a6ca937d44918e2485411d5329d16a379a245d3322eb92946f62936c182868c74b5534950fead1a28d13d235152a65e4d5414f4a991a6290d84544c14f6833718a33982a8953177c8232794858a488e24a9526f166236ea86a64918e652a75aaab (by decide +kernel))))) (br 91 (br 139 
(chk 7 4 2 2 4 13 0x00c6bbb3966c5956871734dcce5dc4c73053e2c4ecc4b350d0e4f64e4d44ea9c972ed3789cfc13a98a7f7350c2748645a7e55c4e8e539194dc89a4e3d9530525d768f0ab5448b16b374741224f9b91a5fd16c94154f2f03ec8c972c52f11a17d2f0525e53b264e9f (by decide +kernel)) (br 151 
(chk 8 5 3 3 5 16 0x027a811a2a0a344560290a12534a3c769613180c6c999194d9b84dea62891a734055ab512b0ff234de36346a2a08908e2ad2453d84aac2be5d4b95150422491a0c249d23556d510d91925af8ea0b67f2cc2f9dcafc748b1cd32264851dca722442a455627ed54dd419489b0bcb346c1797c127849c61a2c8fa45966469fc22d5a22cfa1b51a59a9d0e1292ae824cd1c8e95245a52a78987329d1314e911f23d8514a47b27a6c37a342bf236aa6e94a7d62c913e4c9164e84b49c872e52e166a914e44ca79b9f5435bc9ba731b5288b1fccd25c4b91ba391b2ad435449725c743d890c252e4593646a7c8da4ac97c83563a8dd24a4d848da6b3949d514942cd4323d3f095069a2bf613443194eaa9a29b189557076321c3249f5554db190f6f51d272ba92cf64705 (by decide +kernel)) 
(chk 7 5 2 4 5 15 0x0247212ac8d0fe89b243248326541448992349d9184a63684b465891aa0a6491a744e952a89a2972cebe29abfd1c3f8b32949d5068f6f1624baeca7478909334105997d37274fa47c944bc24a713784c8d3f05 (by decide +kernel)))) (br 79 
(chk 8 6 2 2 5 16 0x01234d0b37e91b410ab2348114ab1ba8b9166ab4d59a2052e0f612f27bed6ccd90c645992e28e6693ab38c95246822e9f214f4916284f52eb3234c593c8c5c66e1f48d13d334a346b1646f92b25f63a4de8e938819a93a4d53d9192e25d232ad7212e36837a3d0a28e994eaad820ceab13a09da795557190ab4e9464bb1566127a3a46d55d9191f4712a423ca922d06154f28119a19ebe3e9bd6249437952b152c1497a6aa1a6210f8329d47163159b81f54a4a9664692e8749c4690a4597e5250d4f266a1c053726e43857d0eb31c47d4df06b129e53d2721ed6a98b19ba832f0e254c15aa166388b28510a6d254a71667d2a422d3f97b148d409333e5251ac51d2fb58f34f24b270d65b68e5f21ca70e254a4556c9 (by decide +kernel)) 
(chk 6 5 2 2 5 11 0x048d413165069e5dc144dc9bd4d1b37846d46a797c3e91a9ba628712ea9a6f1349e7e3147d1cc3991c4d51aa9a1d27978439124897c3889762cbd56c9 (by decide +kernel))))))))))))))

end OMA.W315Endpoint122H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H2_R2.H3 :=
  OMA.W315Endpoint122H3.closed_to_H3
    OMA.W315Endpoint122H3.init_r_bits
    OMA.W315Endpoint122H3.init_b_bits
    OMA.W315Endpoint122H3.main_closed
