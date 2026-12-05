import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H1`

We prove that no 2-coloring of `{0, ..., 216}` avoiding red 3-term arithmetic progressions
and blue 15-term arithmetic progressions can satisfy `r 108 = true`, `r 120 = true`,
and `r i = false` for `108 < i < 120`, unless some red 2-term arithmetic progression
completes a red 3-term arithmetic progression at `217`.

Verification uses 512-bit-lane SIMD unit propagation (`step` / `advance`) with 3 stages
of bit-parallel `2`-AP auto-splitting (`splitLanes`) on collected subtrees, checked by
`decide +kernel`.
-/

namespace OMA.W315RedEndpoint120H1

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


private lemma closed_to_H1 {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = 120 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → 108 < x.val ∧ x.val < 120)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1.H1 := by
  intro r hr108 hr120 hmid h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | h120 | h217
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at h120; subst h120; exact hr120
    · dsimp only at h217; subst h217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩
    dsimp only at hlo hhi
    simp only [c, show x < 217 by omega, dite_true]
    exact hmid ⟨x, by omega⟩ hlo hhi

private def rootR : Nat := 0x2000000000000000000000001001000000000000000000000000000
private def rootB : Nat := 0xffe000000000000000000000000000

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 108 ∨ x.val = 120 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → 108 < x.val ∧ x.val < 120 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
(br 121 (br 137 (br 139 (br 142 
(chk 8 4 2 3 5 15 0x02bc4c8a5a2ca3515215288953e6e29e7f55b1c04852ea5accc67ea0a6eb706396e5dda54a98a9caba62a194b9b8a895ac79f815a50cfd57bacc5454dd6eb3256a18aca9ea530cb79ba5e14b5154a5ace451697374be3210bacabb3f988f728cc32bc59b1c52912bb92ae4059bf4a53e6969ba62b75184497ab72b4b52cd250b95aa4a98a9d763e53f334ad1662648d22539558339ac994992e5194ea515a335fb2563b440f99ca5a59dbcb52d240aeaff1755bd4a92b1cafa58295124795b4b2ac5595aaf2d4ac901a5a2e7ed7 (by decide +kernel))
(br 146 
(chk 9 3 2 4 5 19 0x01ae2bc8f5c8b7a9ea18919fb1cb70fe5baed5a5aac493a969fb0c8396645df4272a4abac52dd5e1394eaba56a56c57b829cafb0d1d459387d88b2ac77346bec30c5a3adc2beae93d8a7d8b756abe7e3454f1faadabac5058696add1cab9fa62ad638fd2bc9887723e7e57ab576f9292b4ac22ed61514a349df32f0b35a856adcb90ada8a9d762eca716e5d9675ba78518ada25235f5072cd3a96b142a576629475456e5cab4cd579613ec314b35b9af510d7a8a3e629667dabeaf1875b2960fac52b55e2b4cd5baee7e16a59d854f14b2acfb59d464e256d12a489254b116e93844a64ab2dcb12e6a2ad0d12e6a2ada9ecd1f2c5638ab0c32dd125983f90e5396e9d7ca56c57bd045ad2fa28c514f3e99abb25e6190766d16de53c575437c962ad272a787cb5cc32cd5e9d336960b7a7d2def29262a08a4a82ad7c8a714a45912f76197627452d47b7a862bb479f94ec77d853d5b29e8a98ac2a4a82c714b4790e5394b57aec1174162cfe0ed5 (by decide +kernel))
(chk 9 4 3 2 5 22 0x083c04bd25230e564488d8397a24e53df632c5112838c5958952c632939194c53f5eacc3154f48d313de52908af2c28b8c8a7a2d073fd2329caf5dab49896e224914ad07808f71aaa0c84992c42de93294455a1397ccc47ca4652a56989238395b294458a16e5597659cc52116f2ccb72aea32901fdf2a52f566f76894144572cd12349d3f6285dc8c639865d916b95b68a28215e9fb56ba0aca96d2afa2c049fada1f251abd3f2748ba784fe8f6d4492f2bcab95b14576b288ae4d19c9115154b062d4622525aaa2cac2c55f270a2d2e23374be32fd02edab9da4a62149b0ab30b1765ec655f17ab7263515982951956a9250b1c98b3417697a5ca513f48d8f3156a32bd13f53d4148c56d3f244ff48d43494c4a7c658ed515950b0df6272a505f0ff6f529fe5267e83a4614b494feb656e62d5131beaf46454a9f95698847a0e9fa5656a96175917a55a7eacc445991615a7d5e9263f4ad55d049bcbc296ad956519fdee1fd0b08fa79135b29e47a5645acd5e83b0c3585b6df3f03fbecfb5b48d8e2253f57857a24ff478579f566223515643ed6d39087a5db60e1675b8c95955d5156d5f98aec57e2241d6bc48a356d3115a98aecab22e8220cbb27e8b4dd862332914a50903592f451d0616b7628949464392ef70a7926c594a7e2b54f316821ae5ec7095315296397abb0bd33682948a0a34bd5658a234972ad4ab768861a5ea5504156bba34b14bd4acd107564c72bd414a523a5a4e5655b4451f9fb15af2d (by decide +kernel))))
(br 149 (br 99 
(chk 9 3 2 3 5 18 0x05168ef712da8c9c1bd234ec2964a94a334755d7f7ba9622b472cd41938c35060eaf052aee8b8e8d52b4a9314b9546b260c995464648e8e556224143f52a2ad9a6a92d4744b52abd2acd556c0496a0ad707d4b566569375e95688b148e931315555eae682414fd1272a4fd6b973413145a58ad54764a1fa82a3ad71fa8e947494deb9618a298b4110bac8acdee82a3a4705283250aeab24bdd54a2b68a92c75a33f2961bc599867f2b24047f91a238313b5656664d6e7e4fcc911d37956a54a4476ee64ab2a098ab37b9014564e49d454568f4f0a756c9322238d2d3f325fa19656d15314fd4b8e97b284fd82898b2cad4fdaa4fd3b5ad5554465d3e5a1a294a2296aaca2a9d8aff024a8a8ef366f25cd129ef69b8d10d17e97a8ecfcb635c2e5955868a24741314bd476a2acd9d4f282aea2a92aa2aca3b3f4587e9aa5ea3a6f2168e8fe53a5d3761892a3a8aded972f (by decide +kernel))
(chk 9 3 3 2 6 17 0x17b0ed2d4f4bda8ec304b9ed4e5a956d753c4ba8e285a25798a17a4554551d6668a5cc52be0e24a5b1ec46aba8b2d41fa96d047b2d59252962b31a2578a94548d112234be7fa4c8aa7a7ed1d16ab11e2f91a9b8fe1ec2cdfa5a952434bb0daf3f07cd1c8aa7b1d1053f68f412a3596b853b2c4f451d5f62a3b257cb5d4f0a3bfd96acc1d5f4b03f8fca92f4af538458a72ae8eff2ccbb9831575ba0854aacc32cd51a3ab33f4dc45a6e61cbdaf1b10b9fabe659070f6858de4bacc4f4fd4151518b253da9c105b4d2c2a51e4ab5456b24990b69759a0e2cd252544ad662acb578c3544ac941334c51f249a42af34551af9059fcf4282afaf941a895f3e53fa3c94495f2564c382c541664b95f5f4fe832d6bc9c4a59a232b98e855cfe4a4b4a094b256293d4752d13d3151d495f24b956a58c959abc5064a968998e9925b4ad475f34f23aa8bfd96f7 (by decide +kernel)))
(br 104 (br 94 
(chk 8 3 3 2 6 15 0x023a9e92f82c3d0749d2d15a4c9fe4160e2065abb12d485464b69e0912967685cb452c167e1434c53745cfc91a4298aedfe2ac24556155369692ebb25a98a8aa38f8559667f0ab599069709925e6e59a428b0ab22e3aa527e485169b8789129485a5aa3146979393f08b24e82b320af9484a54752d8dadca58f65d8aa9b8a317b98b0c7faed373c891a630f136bb458a51e64223b0f28d3a10ab93e5394bca54745463a9ecc63652d1b93a9c5065a9092e2827ccf49f98a4b94b2d03f0b14b215b94ef7 (by decide +kernel))
(br 142 
(chk 9 3 2 2 6 18 0x17b61d3728a8faecb513a618cd829665a94b0f049af68b56e7e1376727ea14c576285318d841532548a95a95a4b9259894220c8b528a525d667f08a9088e50a624baee1e20a5a94a9b1acab1965ed363b9570f0ee1c51a5155a5a92ebb27298a7aa38fadca89162a9233e47122d3782a36243234950f46cf9569664e84dadcb35a91b172a191b0f4dc46c9b1668b87add4aa7018a865b1865996b5b4ec2343f87fb7d2d3d618529fc932b48d0feb51673d27b375b9568b9f89d9ecab52d462aeff14b599561fc8b5bcfd2f8db5c3e53fa293b4b5372772f5044cb0b3f828a327291145a194698a64a16687faac50e464fd67455683fa1eb325c52d372cd2f3f840551a592f3f4bcd68b06b9fa5e22dfe9329c4e52155d4b7f9a32ce7e87aac4665ea306196e37a2c4e6bab31662648d37a4c468eeabaae7f0b52866aa252c3c4e54a568ab2b4a924cb3a95673f28aa8cbe4ac7 (by decide +kernel))
(br 150 
(chk 8 3 2 4 6 14 0x031ca3bb92ea50c725d4b0749c52cbba49417b88dc166e93d7c55a46528c7505275b9ee1fcf748ebb4f18e6196e124970b35d89dc2c97235595bc1cb08c5ac91a919619db1c2b2ad92ec35284bd65565bb5e0a19a929668298ac73dc9189730ecaadb5c829665689b62ade833f0ab505664b92918a4892e56d048d13655cfc24c2d6e3dd056593f5dc7c639419f8a9618525464bb5c4b8fe54a7615b4994acaacb1d4b2f (by decide +kernel))
(chk 9 4 3 4 6 17 0x00ff9fc84f74c47b9375b9565da7e97be44b96e25cb77fa5e8fa96938b3524b747d317bca411a9d22e4259a6248d434c4b394a7e30cbb2acd71755155122d3f42adc12e8561976559ae2156f297c82cebb2913a6ba4e3dc56c9c2856e55c3d1f4be62f94fd8b3d21e4d9ae6685b93231d4b4f0a76190e5d854d04c3264a56385a95a66a635d56d6f0f35c6397631e1ea4c1c5b94a53d437bc7c1869ea9e1f2f94859d0ea5032a050eb516ea18a3a82b723ebb0915b94a55b1e7e23eb78da4ead0ba4995616ef70933f29d2756cf4528a561a75f325147a296d1d5459ca7a52d0f49cbba1e17daf3f928a2abb39145bacc4b2c8d2746c2268a9ccfd1a49492a8ab323e4aaec32e1e315454958e939aeab13f98a3692b0c87a4ea791aa282861e93b154518a2268a4dcfe621464db163e8d93f47e4ab77cbf45767e518aeade6e5753f26ec39785dcfc2ee7e53aa30f35c43d6e558a3ab2b735e7f1f053bfd872f9e8b30872ce82ab156a525ec313222d1a5999ab723e5d9662ecffb6d14879fea7aa221ea7d770b4b4f6520995d98652c3c2948b87add072bed7156528fe618bb5bcfc7e9860a359b34a9256822965ec792866d042668292a7b511fa07f51d9b4b9294b9ea8a4bcfe4e1575b2cc5594b3f06695249d064a4967646a529b8b34fe7ab71666191a4ddf252a9e3705 (by decide +kernel)))))
(br 144 (br 146 
(chk 8 3 3 2 5 17 0x0056be5975f7bd0c54d2c3368b2714b2acbb5b98e52e4e2e45b95657b5cbbafcfc659112dd653e55a0ad5899220eb36ad94f99e83e5965b972f72cb0f1af4bae86b9965d91663c44c4c1d9b470bb27a93b2c83b5d6a57c9e9f5aa1f41fcf64392a7c932af26c6a9322655ebb054c1c82b7292d716d87a7ec756857c9c9b2dcd76685b8baad0bacd0c722c9b6682ec3d5ab15cd04a3856aa5196b96e0ad7cb2ca52ddee16f3f3dcd54658f3b (by decide +kernel))
(chk 9 5 3 4 5 20 0x0176325973b0b2d2d174719729058ae55556a7b411492833d4642655e26531b287d4c541469625bab5960b756d05730f157a3a9694a7a2bf3da0c1c20f4550d5a9896d1730f17a87c66760ffa4ab682c714a9d8ad94a829eb5c9d865c3e8e15f3da0c7c2b4bd3f92e2947da86a0852955b5b24b7c69f2ad15a59af4504f92f5673d57c9c235925e8ff2c261459e8a5d48d5a44b1cd74f5f60b95e91a50c1cd74f5862e430cc75caf48da0cfc1864ca156e4a8996b883a5461acc5593646be55e41c41c3b1fe935ba869bd2d1616ab78d85da22fb9f82ad5e954c49898e8f96eb3095b0c043ee4e7fa0e41d3f20e8b858bb3d93f58a82ad17a5b962a0ae68acd2be41e029f98650845952a0c1c4597654cc4f910fba9312aca77b89b48d5e4c4afa1891a6e8b8c883d064f3d11987a3e93c55961199ec3d1f2832746c27b0f65a7e2d5492864dcf53f5060e0ee9925487232c393abd664053f116a0a7ead141568a715e37916ad3fd316592750d3f80d151963b541428b2cd8e356822173f57d862ba61af6024454150cbd3fd3747df62dd0725d3747cafa6291a3ed5658a5554b76bcb4a2a760bba5a8aa77fa7e2f6adcfd4342cafa86a717a29d4b4c49fa72a092f7b7fa6e14eb324c7705294c8e599868b87adc29d167f952bb1ee5396a59abd720af8aa634b4dc9b856c56625c828397baa975f15e4ed5d379ec3c98966f76589bab47fcc47b8ad9bc053f27e85ae58e1129fa9444ad5412b446dfe30d4156e7e57adc9f95f430a5bfd3f2b4af5bcf5af1d (by decide +kernel)))
(br 159 (br 107 
(chk 8 4 2 2 5 16 0x013d64c94992f692a3a8b0936499afb1924c92e7d92547516ab25e8e845a94b6919f64187da4a8b5c85cd04a5a77253ed1d588c92832d0f913341b6a23254bc9bc755a1fefd3147dcb4a0c9d231413b95b2547556c72220c596a6297bec44d05fa3e4c922cad1f4b18a89313a50a46af2ae4a0a53bae4892b63aa915e47516495150fd23b2545ae552b727a282fd9888b504ab9292725c898a93d2de3a234a591e4ba6ea524aab6387707d9288b21d255c92efd045ae4cb15284c51170722a3fa2552c324a8895a8ead42b4b78ea0a9ea761933b48c9da462ef5f51d165b957052a2ada7655c443e8ab48cc756a7b1d928a911b3ec9c24592fd1471fc8145ade8211657c95314f47ea3a57b1d3241c2b5073dc95154753d1fd6a0faa54b42be3fc15475296b6116e1ad117e96a3fcf50722586b3 (by decide +kernel))
(br 99 
(chk 9 4 2 2 6 20 0x050456a82d53e44eefaac9651f4a567489568ad5e965ae8fb2e4bd618569677b22683151392e5470a55cd84adac9f2112b32f4992acada0bf485a9e88a764c6822b34f5683561654cc4099b29130b529fe4ee220bb0b2a4832bc9122337aca82ad1596a93b2175956a92a17d856d743255a5e9f741296023ec56a9e7dcec2350e5e96e569574128256d64b2a171162cb42cc2e4954b98a56dec2cd73809152cd726157362d2c2b58aaba0a9e1fc508c8dec5ecee4b90e4b599570b297477dc9c0b3b7d3e5aa3a2aa892da495d1673953d2d1f60fefd334d559d0602222fd162a097b15415724dd4f2b52d15d2ce2aa28fb96d258b232e6b093221cc52b682153053f5872f2de5d8fda3a76a88d51aa890d5bda8e2a4899d8a9a0d85115987ea4f472c323287112db4128244a4751568a95452f504499ee5dadea8ace0e0fa5290649a8e24646d528e5296e498ad8a956f90d548cbca7aa241d6656d044b50e6692311628fd1273f56261c14245626194b1150573250d544aba529371669ba650b10691a6e35adc48a9eab26ea5568a5976a188d2961644ab785282ad2ab4f1064592214b5b59c95731d (by decide +kernel))
(chk 9 4 3 2 6 20 0x01429ea1eaf3fc1495654157d669ea8e5ec9cff4bd5e03ec465a92acc4952dbda6e9b2b2a0aac55952877bb14479525e95e4444b4bd5066250c2d4759c1c1fe52cc5374bd2742d2e1155ec2d5b4960e25ca52f5eeb9166549f66297235515234ad3ed2d4f456c950e2bac54f68e2a4c526c3ed0f1514a21c7b35567254745ca5e1e2e40fe5a4c8b6cb46acc58a33b151666291a54cb55a5cd044b95a9ead54f0ad548f92394218ac91024aac49925a56aa4f947c960e10efb28482ae46aab51147483936bd25dfebb091a365293a46ce5154454522b274c53d29655926578af4d91f5da37252864f6628d90792a2a8b62896a6f4115e4294f1c62a52c0496846a6d3a9b84ea3c6b20c4ea6e85a6c4dcc288a9516c52d57a10ea7b24bb2d4262c2d062a5aa4b0754866c14bd26c4b4c54057a88a0a41d0152a2cb10aeaf6029908188a0a5281b6cb11505474ee0f2517b6694a41449eb244a0ea521e7ba6d8a50b0c1be827b9171d5988d91e8b574618c34b9170508b349871d0fd619168aac43dd86a508ed654198a4e28a8b92a36a913a9b9ee48d31262b09673b1ee91a6e8dd3c499229893a9bd050b45af572b7 (by decide +kernel))))
(br 124 (br 107 
(chk 7 2 2 2 5 14 0x045cbc2728ad765e8e9474bd4392dbc47d2f0f661c55464e8979bcb12dc772549913d7ea2a629ed5e55d5c5855f18aae952af929895453d948b7abf258387ea7b4798a6e8ed2c4695630cab628ab18e5290e5892655ab64a52d3911b3d4963af70a09f6cd30cc59e8648b361aa33d828a0abe2a0f72bebf4150c7dd1c31f47afd2e4b27 (by decide +kernel))
(chk 9 4 3 4 6 20 0x021d5f392164e5294c53d5d8a72722ae7a94abd97570ab5bc6c8a832566bacf53754453ce41229cdd462d797eabd519ec8c26e9bb6aa3291374ecaf568ad4de7b1d15a4699a3f52a15256bf51d53cc5964ec7ece423516569372919661926abcf448e722354f2749b94830cb3a3ca5438a859ca55148c9d196a1a2d379e86113a4daa33d98a9d8a2148d22cb513657ab4a5917310a5b0a5124d4fbd8872945399c9b24d6615a46ca54348c21c939ecc4a545b156f0f24a0a7abd9c8f09b53c3d8a4b82be735716a549921f45895a6a9233d4551d5395123aa8cf547192c557c3d972f1f649429892a75121f67ac557856a7a92acd6709eaf5bc9c2de625a8892dc4c90aad15a5595ed59e898ab4b58e89b2a43e8b7a5ad42cc8b5bab64a0fa61cf41febe538ad2ac30a85a0a8eb710f52caba0942c39ecc44453928d860afb3d04b6d1c33a86b74e947ae8a708b4e942c32daa2adcab9e891a8eb756c958af718a569498a821c8d4dd8b4f2d6117555054956c55459482258b0f5166221ead4c4af8e853cfe55ab4a795e55a72a2a82c5929052829295a8594e495f6af938ad49423d16ba90e4495e22e9e568294df4f2b52792b165ec7046c14cd658b74dc468e20e28d06f2cb368a4edb5230bdaacbd276283f95157b14a7c14a189d2dcc362ca45061f2f49e7a057ace0a62cf555508f733428ac555cc3bca82a595fb5cf6622d73153cabca52f49d5a314b331ca296f3d274ad06a99243ab6da53caf23c56d9d8a14156e9e52a62ad5b852ab47daf93b4b49e4b07 (by decide +kernel)))
(br 99 
(chk 9 4 3 4 6 21 0x020e93ca53748d3b3fd2f4c40b75698b4f94a62cd246bd0af53e5e25ed5596321ab593fc8d2f662354bda0bf40a787a9f415688394f3550b3ea94c521618b4f50d4142d16ad948a588d30cc92f61e8b55e620fb4f30ca73ee4f1512a6295a1155691556d1a6ad3c285aa66b0e52116ac9f6add3e461928395b5715a3f4b75983ab54bd2347d3348b56d8b4fa09072b45eeb74f30e5f2d057a550f546da6698a216c353d29504a7b165e166468d52c59655ab74f12ea0cbe5a2f41fe5b4f91c1487a9e1aecd2b4b112766b568e2c456b56762443260e87ab652544fd4b60a1fb4b56d2725a2b56e62a4e7ed3d47a09870b93157665c3d4549c6b98aa099691cb65f250a1a1e6ba963229f559d858672a0a8aff3dd0f282c52b51153d1d14a7e92a62c664615142d966a94aad15a859ab4916652a2a7f91a14a45a171556b14f715ea3a3b199489d85f91dbc2dca0d0d198a8b7544b7d0e466288aab676ff0918fa8e94aad0a5469f66ab15ff4f96859dbc88a529192a4c94a2c55a29f394ee3a6a98af71966294748cc535672356862e63b0f92847541a591d504f7a1a76ff0a8a3a2dd96ad464f7a191905dab6ee8cdd44951dbbd4415b7792bde961ee8f9dc3c8eacaa0d5e621167bc742163fdad4bbbcb45163a6297aa3c6487cc44a54f47519b7c8e6e544ad50d190fd4653943d4a43ea22ecf215924ef6fd50cbdc651622d5eb90bb29e98ced9b3788729e1e0f245aecd7919319bb14b7892c3e8662887d0cc58a8cd3566243d2e8cb2c4583c95e9965c2e5f5d (by decide +kernel))
(chk 8 5 3 3 5 19 0x0971dc3ba362469894ac5879313edfea711656c1c46d4e55d2e4c4a74561e938a749d5e2e5274b60e7bb0c2353652919314454d696a6262a35162e4c54b44d88b4c55a53b248dcde828596ab715a25b0b4a5862bcab0a721cf64ba16bb8f9629b8971fa56b2c2b5967b14e3daac3daf4a528e4a5273f53953a4a49d4749493ca67a51d054493629d154a632c315ab187848abc972c48294f94a624a65a4a5054b6820af529ec56ac496d064abb14349d2551d5e47a1e45b0e0e2f4b10a542d412c4bd3fc9c62941669625e94aa31869722c6299a56845ab5625282258a669fd862b57b0f5b8cd30c2c5053f9175f0eebb905a095a58c7c24a45ab4b52a4a564abdae14526cb794a62cd29e4a9235058b2d0a191e4da52a0b3563257b864e3691aec21d7652d0b48e4eaf4dc25a8fa5a464a54b505254ed4748d5e93c1daab3 (by decide +kernel)))))))))
(br 131 (br 138 (br 139 
(chk 9 4 3 2 7 17 0x0ad4a459ed67dab72552cbd4ac2c2bd564a3628b556cbc52e024cc53926519a617ab731c94d0d1627e99a2ca75dd255a354b715aa1ca542176d305d96f4bb0a832d4a58aff25a5190e928fb2f54e1472d50d3f4cd2b49429da72f6292b59b0c294ad63a662c4ac9464fa94b5314192ad3165a8d1a65196b2fa594b51d334fd43495114a5410acac2a5a5cbd1629b3f50492ab48d051a7d8a295872d08b9fd0df628f251669522c27caf22d8b5995b5c13eb5a695a4a834c7a88d65252b242cb327e421163ad655221c4949f2f23cdb4d21697ab54a2874d5047fa8a2db114accd2b2824acbd1a49422c95699f4a6a3429cff459265192e4790e4f96e859255dab562584b350d3347ca2cac6195f2f1174f5eae425d766b966047c2d2aa5504314ad4aa7cb72169929ea093ebd30eb242cc71764fd8c5dccd575194309f96656db54a2b49550d7b599096353c2e5a663986afd15432fa56ab26bcfe5f31 (by decide +kernel))
(br 149 
(chk 8 4 2 3 5 18 0x01029f93334d4a548b32c55596a7aa127eaba665ed7ab913f45b1427e69c948d17267a2e9a2bc9eb4e2222ca52349f116c3828d34fe520c74aab4c514d5295a58ae48f8b918ead589165353f3309f5ca669698ac3acb5ca68a592aa523eb1136bd6988923e7e32cb9534b34fcd3314a722d4b03fb1e7ea5bec0f2d52c69a27ed394c955e51c485724be4b4d1a73d13ebd27e9eb158745053abcd3166c39ea5a1559fcb6162ce29d43398a749696b5abc50a4b2d19ed32ceb09256397b6190bb599130cc52e5a73fa68a7314a6ae42c33f52d6959e9b258889f0d5c94fb9fb1ccf29c494cf4992e2954ed30979fb0ebf27121619666a831ccf52a54c38594b4fe5e052b1c9b29ccb5698a59a5653310c3a54b32f56a2d45ab2c64d5eafb3e4e3ed250af7d932b14152f639161f7250b39628b7da4a97b1e7f3b (by decide +kernel))
(br 159 
(chk 9 4 3 3 5 18 0x01354abd2844bd3d279161f4234b90e508c923c8798a6c2a49508d54a1c43b15fe5089792a9887f9372142d7aad4baec2b52e12abb1471ecad34d16975295214d18921255f6a0a7a975eae4a09f697a4a22d294bd25629425c84b47d9282ec849556942a92e4556ca174ad23d3d7d8faa7932bd69abc1fe98af52521d8a266a0c140fb6d338e3214f5729f26269927262a2a83214f57a549622bd3e09b4b89b379314152145af5722028b62adc61d4a0a0c852f3e92aff149b586d25d0b4aa5e90a4ea514592a5e22d574aabd5a66c34dff331ff4114b253ec8b0ba45a167dabd8a4ed495047da8249c9c49d6299a83212b246a83312632f494a7a4e928837dd3572c708f27ca54f6620ada4885a1ca99097a9ea2d2511f3b5784aa4ea7a941274b22d0b37abd8e1624fa1641a94495169b5b8a52c490890aecfa1f5634d1633d116bd5cacc4d926579164f81fd0e9f12a8d0b92d54a64cbcb15481ad264f8b125cb93da94534f64fb14315f6978c599a8298a3457a2c1f4d65894f50525254f64f916ad638a5ab45318e7d22c9713d64ad49f59b5c5890e54a7a13350a4aa5054a852eb56b86bd2490cc45acf45acfba6a7a58c9566484a95b4534b08436d50e4293a5e98a4aa5111506422864e1f64a97ad53d5c88b2bc82aa58a20cb089f90a4e50e5e0f2859892750e7ab909b214be23d7298b157ac3 (by decide +kernel))
(chk 9 3 3 3 6 18 0x042d3b27c4ed33a69728595aa50b94954a56853572a530aad85992b10a76493e579162350b52a5434ca199a5b052c6294b553cc3356524a4d598a9650d2516b27a683ca6cb549426d0ed527692a4e4fa944d9ae93ac55a12758ab449d5e61916d5137059e8c31637da16afc9d4b24f4396acc579169893d49e0216e4aa17274b452a8242d414dcc493a62c3598176663ebfc4b80aea347ccda64f96e9b09f2de66a5127a0916af24e4fa9d5a2bcb7504d3216565419e869ac4a3a6ccc5192b310a32c493255f685c9d72bd28224e6992726894aceaaa535452cfb32e4f1914a598a53eccb2ce4e0a52d69727a2c944ccb750c9996ea72cd4b010752c69f2bcfa134b31278ca668588b2ed5225e7322ca9699f54ab9232116b5504117112c6c2a0a927d5c9332854550e028da692552c51cbc5065e2934d99bfc25e5b85d4fabd9632cfb42ca36387da5cb718e4aabca569c9c0c7999bcb53ed256493e27cc725d624cc9f52b5c9394550d9d1174d5656227e222868b31c9f52ae55a0699164fab4b97f94d5649f14a8b4a5af3314935cb55798699d0eda2864ac9ca5a66a1c042947d99a8aa0a8634ca4af6a52be4ead03dd84620a4d35fefb47e66a3a5e49e82a1ae4a1a825bacd7a32445ad408ba6b4d4199abea3bfcb096b27cbdc08619ae5b96324ab32f495579a781a08d3af8bd5cc9c3036ba1a8f459e8a2a86a5c2c514c9be95aaca872f2b24cc61d957a9ed1e6321 (by decide +kernel)))))
(br 146 (br 102 
(chk 9 4 2 3 5 18 0x04c57747c61597374a52f131a59f650a06638a6d2cfb57daf3f1231c47ba06874c5424a547518a340cc7648a7acc3db5d4a595054fd24529324f9422cc992848727d763ed4b6bc5c4f87b31d4ad10689674da2cac48ebeb5a761af5f15e9b93e37dad3b9f82e46391a229f15110311294994f992bb12357d29a8a7ed730e06040b269a4de5288db44ee7f5f959450c3a7e669fa1f4d25e88a6e17645a229f9fa575f90a6c638295ab3bb284facc8f3ec20566285976b2b413aa120d02b128c90a921aeb330cc72bd4220d5a31cc368a969a2ccc30c7359873f1ecb594a4f8f72106595ef7a6aab2b28e0a2bd030895252b1f69a1ab499dacca6a92ad051ceeca956494b2664e92a5468a9095ecb4ec1036b52d5fa8cae23270da4455a9d90216288a2c9f08bb5a6d3b5995114a569634d13d4cd4d5170a40a7e5dc453b818b12948129ea3a1ea2a4f6f1632da492735cb905c8e6c64ce62a2a4f4d027d355b52d2d27499569731106545d1e42083458d66930c204992147ba1e90a4e9ba664f2453f0568858d2426457b2899618ad5d946d19486b2ec45972b14a4c38badc1a6c250a6212b80b33514090345c9dcfca14ada229a4794257a56c325e639663d986336773c89b9dd4222cbb8ba56a5948b730c31cd15296e1a28b1ecbb619373f1872b82840a579925622c5 (by decide +kernel))
(br 152 
(chk 8 5 2 3 5 16 0x014f15253cbc54a8cde508f30325f1728e69a969f93f49d331674b4e92f49c5bd2e9af909d28a99a1f4d5296f2909d4a89d4cc6bd2d277c8a92dcbb2ce7e8bb244fd932d06396665936459f691b5c909367ba4eb72edf224248d416392759b5c1ddf290a6cb72ed3211651a426394926d215465e5109b34cf65bca44fd8a485334fcf75ba4ef95281fd3647b5c21e69a432f4da9c4c936b70feb30fb6b94e59a8c51a5e2772f3e54ac764ab45152d4da4e2a4a5618bb27c4bd8ac39f84fdee4b5494aa94c3638ad2752727ea4d2d6628a96aa2a58b8b32eca9196c326e9fa6e42d5 (by decide +kernel))
(br 92 
(chk 8 3 3 2 5 17 0x02568bb0a09f2cd3a5394649c9e4219e4994e4fc852b5489e9752ab50d723d161f4a91d53ead16a1ed454855a13ef74bc87cfc8745c398873785d1ecbb5aaa4a315156b44144ad97d242cc9328e4e549765395a5b9366994321a6a944594e2dd8e4f8b78b888c9cb72ec8b26cda5349b29a7d10e8f10ed747e9213f2734ca731cb72ec8b26e4226c9f2ec8f4aac4254a99fa421334ee561ee7e5d942a9024e56d752943210a554d244849f91e53976a95a9a616a9f21ca5629f69a49cb5936629a72b9e89513ba6aa49f8a5a544ce9aafaa4a593caca084f94259d35392962cacb4ae9b4193c853b05 (by decide +kernel))
(br 147 
(chk 9 3 2 2 6 17 0x0274d518ead2dcb529467a8a52d9df22b4b519e69a964214b2f2de9216e62b5c52a7a5090ed314ac79f86ba8b7d2957b0ad97a8a59a823267b210c75cd5a2d683490c294b65544ad63cfcf74b29a4a9454e537504d57b85ad067a5ad3e314b5324d3979334dd3919547eaaa58d3414f43e8d514e49ad4adc0d3457d16421234d4bcc92bc1f6825997b4ce9ad529a59a82b5a49a2cb06b94ac529cb528257b0cb37c8b114ac95144f8b327e9ab590869abcc32ce7e3142bc91b5992ad0a55467eb394e998af296434d63bec15ac913ec5294c7514cf7c8b514b57b54a5a493d0f6529aacf31cb7818314b34f95e64d951f1923594a8fadc12252d2ed6c79fcec354b52944cd9f6b2bc30cd39e98e7bcfc61d83a8951a29616567b67a68639a77f18e0adb39a3516b9873fa096b19779404a6ad73d9d8ad30ca50a49f4b558853a225aac54a61d4432cc56b99e5a94e3554129cc92c4b5618cf69cf6bf2b (by decide +kernel))
(br 157 
(chk 7 5 3 2 5 14 0x04e5334fd0302eac49f536da31d1128cc956aa4588b15ac6481a562a47ba6681ad481a8d3ec50c52b606968b2d2c839fadc62a5e7b8c54f849c0d6640d495182c73327d2d8cab46b9f6a90c54a526b363854c0cd54ac9b5259e0b34a48f3f40d492b5762c4f713f012a43dd3e589532d5ba942b6969c8833ec5eccfa5a8aa927a28f4b4e6f6272a5db682c57c818ec5a2a72f795850b1c47aec54ade7eaf (by decide +kernel))
(chk 9 5 3 3 5 19 0x03d93e5787b9a65295e5dcfca6a7b337c9113dca381a5e8bb140f740e7f6b45936b31519696b27e8b93e51d6cbb62b447c9374be0668b2c18e579524f96f4945d6b48e5a81a722b7491a34159cbe94aa894145c5c2a4b5a49838bcbd3da594919d5ec8b2dc9f62be45455ac713d9197ba6c0e665ad5b151506b6d3191c4aa29eacb4b9f81f5a6f922c69cfc9f063ac5a69522e27c933246490e45d2ca31364795e459264fa7448a232d5488b28d035bb143448b2ddf28893258862bdcb305d3d926af28c3db1c8b1325894649916d33e8f919663ac49948ab490a7e484d145d034cc3448f3fc0ad44a5a69193e34ccf0fe962ccb530c9f33c59ddd2945862d6c90a06a498b4b12969cfcf640d3f20645b4d36a514b4f99e2d67e57beec64e427e832151d0328e3e45496e5788b5a9a62057762d045a95a68d36971714726cd3b58a38f99e94ad327cb5ad95127cb71a66493e52ab43d916b513e52b169629421da6c527cc32d5477dcfc9fab6a38c93ec4fcfccfa58a5b1d3d2d49fc0ebe2b4a512a26d5ab130da72b2a2a78a92dcd14aca327c26d4ab519252ab42a49f2b4fa69ac69a59cb131d4f4acb5cfe524fd2b28e8f33b6b5c52952204b3a5e3c9ee7d15295cb47c9233d628c50a57b962519f44d9464fa573d5a841822cad213e92148d3254b2c4664225aa9a5a469eacc4da7e5bad45052ba59467ba2207bcad2f44be41765ea90d595ac65dcfe9a2a4959eebfa7ed54465a4a52b2f227d2af99eb14638cb47cf7123a4947909527b296418de8724daa08969a545d9a6949253214ba0c44995b9214bd4d232485a6bb314b752ab55f45 (by decide +kernel)))))))
(br 130 (br 158 
(chk 7 3 3 2 5 12 0x023e42ae4b1ad6a08a7d44b7918d796a5261acc21e91a4f3b5155e25a99504c548c8b6b986f904a98a94accb988869a6cbb8fa4f3f14512f11ab8f750696254bd69a7e998659925e98a5cd65410b95aef75f34e4e2b3334fcc534d872b (by decide +kernel))
(br 92 
(chk 8 3 3 2 5 18 0x00c793a7f2b12a2fa80b0d334e8a1b0d7a3459a0619375f9fa968fa576d03ed852f6192728cd32dda2bd13e68936cda281a70b1ecbb6196b3f216698b12870f2f13f34d01b586193e7d68cac68d6c1ee8b61a024fd27b593f565632dd2768d0c16fa2ab2c3286b735c85a7cb19fdb47fab25092fa1cce9b2114d85a3e08d274d185d84bd47d2f9f91153442e9aacabf274cd4b9588d09f24c952c4d33e9452669fd6d3747d434696f6d10a4688fd15431f6dabd27643410a194550cbbb0b0c336c2b529b335064220290d35452765068abd334a6ccc9595ce4095ab6a1a66c32c69aa52d545282a1a9a8d282bd908b54cca69672de665ace54f918bd2d48d4cc27cb72f6db418f8acc859b49 (by decide +kernel))
(br 98 
(chk 7 3 1 2 5 13 0x0534955544de7f3943ccb0b6cfe7699a4f1f48c4ec236db3f504a7ba96d389aa9cca45a9868fa5299917110a52beda34d4130c61cde4e2dcb32ee3e5bcc35055b88cb47b89f93a664fcaf4a51148d8e2bca76985a9a245a7ca56b8af13747c9c4dd3e4795f1129d872b (by decide +kernel))
(chk 9 4 2 3 6 21 0x0486db4129c4b562af2d40d5b69f55eb3123505213e9162356ad72f496a6649d8622d6a49c1328d54916af33428a8b90ad65663852d5f2104db34afc9c9f90ad5411431bc9f4aca1c9e42c348d661394fe42b553c93b0d416b897a6ea18ff4dd164cd435bc84526f2a7a66a8a872317a63a865ba8b270c77f986a0a4f2b53c042b2cd2352d18653d36422434d4b53b49e562463fcd72d48d90d3431dae45846c854f61a672d29e6194fa8a8623f5150c90b0d66cda488510b9382ab0e4299a9407b50d2b29acd86a7a66cd0cf90a669f8b32a5864856e9daaa842944ed4b0b27ea1a6e14a8da28999ac54a6e5a93e7d7f9af2109f28222d5f7fa36432bb681f6da508a11f56a1464b9065566620e7e93a8653942c324eb5143b6aaa50adc93acd4a25693a95af21a686193f43d4549d66a52ec2ccc31163fc2d4a51adc37a1e2176720c8b4dd2baaa6406b2853e4192ec352885a949f599321f4a111a995d822d12a50bb9f8d720d16990b320e7e9b9169f266a35bc859a18653c9c95a160839f916b76688b214991a69729c8d618b716ed30fa4faedff215e8a6d14a125e9fb4c459495193f0b13e8f8c335c4187a47a3e48b35325089f30c44a468b49c93a3ea1a930b4ed4ab714247cc327c8f9fd2b4ec4eeb30b25651c9d4ab31869d8359132149d3b52aa447d4323cb32845091e9966aec45a162648f5d8b350d869d87f24cb71223fa6491a5ca393af428ccb939ae5da565ad1 (by decide +kernel)))))
(br 150 (br 98 
(chk 8 3 3 3 5 16 0x019b6d0a513efb5058e5056e2bc9f4dc8f61c9c9b8b72ccc727dee2be7a13d9bacc9f6683eaf4c92cd2b111f61369569c7c095c8c2cbbac95b29eadd2d5957816e7d976a8d86da9bd2dfe3ec4fa83590a553edb4b04fa8cd75b6b89f274a10be478afac93ea36185da32950fb61d6d3797888a528fdb43454a8897661d6c1ad4645a7c5c50b10e8b5b96661cdc235592ceda954c59b1714157842d33aca467fa8288a54f7638a5504c96b8a8abd274ed663dc6f15ed522c9f4cd966184f91699b1cc31179bd344dd4a1c4cb46c459b2b (by decide +kernel))
(br 106 
(chk 8 3 3 3 6 17 0x04843fc9b4aaa47fac41a691c7d3245abc2bd315e9162648fa46cd11f4cabcfb22c8fa82999172b6589889b53d419fc7d4913b2bdf254c8d7627e5791755524524954acf798c8d8e33531294ff098aed2f4b9fe4c52f698ff3358e4fccca2d0642ad0cd3fe42439f219b21588458b17d9f295c8c999972149d8e12753d96995255ea1098a96fb265215d93b9f9234858e29e99578af25d3107f2848f2958efb938a4abe82b314912e5990e47c9c5649d4c48b25c9f59a5e7fc8542c314f2f5fe579864ce431919a98885b34ff20c1ad9a3b91e2974f53411a47a2cd7494c5febb1194c490a5dfed31a65ae8aa899a11f4553e32af568af13e8c95ebb30d6717 (by decide +kernel))
(chk 9 3 2 3 6 18 0x00ca23d1f1bd4ab332df2649323ecc4b8829e9927e462b66593f1faa9d42663e7d91f20d2398a95f2554a59589eadc3eb1c3594abb05b9d6aa2dc834c54b330b1aaa8a4dc8352bee421172323e3e4c752a8a295454bd3f33a4ab42434d4acb352c04534b34ad1f2ab0b12945966449024dc834c91b2152a843789b32cc7a789b42df688857e7a98a92cb5d85da5642d2763a940de91b2cbb49df294a644cc4451b255a32c229f42b2a585a4e88bed66950ca2452349c27d1691a4e9d89f4fe168fadc5b883089909424191639a7e1647b0c5ba462db3f27e168facd4a132bb4ab442c531569a215b372840892c46127d3345976adadd5a469434907da8c97618fe2dd0b59b454a1315dc2cd72bcb34ac5c5292e2929b42d312464b90b53df6bb49d174a8a7a2e8b2dd274ee3228293a54c380897a5cc729246a5ebb13d09f3ee427b9676ba2813f6ba28ca790faa34beaa4ed1726541232b8a9220a834524f594aabc2555e0ea614b8a92644866691bfd2b4c5a64cc6b3dd6e9b020d16ff63879579ee598f745d6e1fe8b2bcaca826f3e5172cd2a911234470a9da324d8c7515494fcbb45e5e26df25ac31e42a5a9b313dd2f4ed278584f4f86b2cc8ba663c8ff2bd064dc84f75ba955a12e6793e952ccb708f4a93ea1a16146655bb34858fe93a5e9d89742c4bc9da62867f204419ee479030b25c25a3291a2d3b5ba944788cd14ca11ea322c6f20c8cb4c93a329752b0da2bd (by decide +kernel))))
(br 158 
(chk 9 4 3 2 5 16 0x0cb264bb2344aaf42648b42adc5d96f4530c5ea5701176939639985ad6a61add43a3865bec50b0c4f95a5cad69b212062d5452c49f90a5622df24acb55c9214ac2d5322653e40d7c959457caca57d0caf99657a867d8b92bdae51a352b111425689b25c4babcbb4c8b149d4328a93be69e040c9d66a16187cd3cb55bca45153fa19a640cf94fe4e6187cb2c15b234fd36bb30c0fe4b97645b349b7ca7eb3051646bb4da4e619a6bd9885dc0d2b2ce0250c50d47a29fea719aa2853d36be09727d974d938af3fda76b0b3a18cb28529939a6c327e6793e33cbb91ccd41909454cc52dfe93a9cc3048e9f4549d5e61accb196a3fe8e51ed621e5dd1d8699c8424e9bacd87038cb544696e2ecb3196b74fcd34d84cd964a9bc8b6b843ec66493b2350d2b34d6b5398613ecd29cd74fcd30bb578af6b94e0bb4fb34d781c8c4f8c38195e3fcaf9fa9669cae224dcfb25457a4e4fd275156e61be44fdaa599872b16b619ab0394834a6c999a6b928e9bb0ca7987114a461b5632c5 (by decide +kernel))
(chk 9 4 3 3 6 16 0x01bd37629671749d4d524568b7688b7a4e2dd27acb44af26cb95e9172e5620fb6d2c420d4a4fab6d12b46895a4dc069b213e49083164690a169f26c33c9f4892ab3127619364a8975da9491923689371c58a65addf22148ba5493a42d12e57a16e2ee462dd96f94ccc42cd2a48ca4b1d210a5a4a42b12649096a4cadd5a2b4a508d52b0cb311e659062956656adda20bf6d32c9548d8b29093c0cfa7da420f69f5a88b9f6da26657c5d2918e32a5a8faf991a3f61628b956c4487a4e334ad0b31aa4666c9e92b692f628d331d0312753d6b2d5175698645cb31e41ecf252a548d66d24aca5ec5a28f922f6d2a42562e958f721ca914a7bdb652ad14b4aacc18e5da924dca55a3e52959b34335669794ebd21e599421ed0b2b2c7cdca7938f72cca0a532349e564a485c9cb3a49338bd366229c6192b20d9b490468d64eac849d867f9f45996a99916cdaab2c528a5524b32d64e196a4a864d9773345d9aad2664f92f4cca1d8d9a34d337fc0421d16508bb2a59630d1743d6649c63c5cf74cd5b310bb2a45e94a4aace6209597a9c27c9b5992acd0b342cfb4d808af57d3f4c4ff27c9895e5553193a864bc5965f313fd47bca9c548ff5d93eb50832e8ff48ca6cc57612eff292af69c5c93afabcd055b4590852cecff097a9693274c49781bc9b599c4ad2866321093ab44c5275995a18ead34e5295b385ed951753503a5834d4ead52c954dc69c9caf90d1632d5 (by decide +kernel)))))))
(br 125 (br 107 (br 140 
(chk 7 2 2 2 4 16 0x028d2fb7a8f1725a139a5c5d3b4acd653b1c97b444095e5698e8aa5b21117538a55495e5696a2ac1027da4a4aa525a92c5cb5345463f4ad494b597ca462cf46394f6296a0a3a958b4d4c53b48d1b123a7ccd462d5179093346caf9e8a7a4699b165f352369d9334ed25b3a469ec4434e2a88a5a4a55224f152a52d908af4b4ad63a2eb1 (by decide +kernel))
(br 138 
(chk 9 4 3 3 5 21 0x0314c3284b914af90b952a7c7c8f94f94aad14a4fa823d9f26496a15ea5324b53281ed4a49ddc3154a88a7ccf0fd1f54a3aae4b5252b3a34f932656282fd4b5314482db14c94d8751164d8f6c927c8d14b3d95e2e53ea524e57be55a950f99f8f9528a93e6960d69f1fccf14aa091ab90b98bb0caba78a529cca13e549263f98653d2d12116c509fccd1b27d8a61d65361174f07d30e7e46912a9113175a84ce9ef913345835b1d2e3f9273f0a5a8649cfd1717027a2e2f1b56a1c5a92a405312e45ca0d4a3f46391a57972a52d445d275492763b0cca22ec54ed3308da68b927dfb3514b2d14331449361eca52c298931534a252c5d5a2249b24eaaab5f2a318e3c8f932a564d8531f52726c1ec93959372550895d252526d2a31c9f28d7211a4dc6caf5a84ba7e47a5a9287f43b1c9391a4d87f2147b6992e950c79f8f296996f956ac41734d9f87d26d5e9387d27e988a6cfe869a95d4d4cb6108b2567e9b0b93eaaa8909dc94b9a6a632b05aa7e5644c9d4a0c79fa829da4e9f50c7fa8292b243f87dc2936b118558ae46993e939552e49a4da94accc55b210a72bd3f1165184fc9d4e57be4458955783dc9d4f2b6284a85866ac54f9a47d5a89f5889f2c464adaf91f264962a0c855b3d (by decide +kernel))
(chk 9 4 3 2 6 15 0x04aaab2b19a554954ac9fb34a362cb42ad9a5ccd52118a9682eea8d65819bcfcd32be569a8569625594657b36433d18e2566998f479982d53ea1a94cf9095e09ead3149ab34b085b19a5a93f33459a65795b639fc9416da4a632949511505fa262fd14d62cb49695ecd14b259582e5fa5796b4b1554c5fab096b2f564444fd4fcf4cd9a8969fa0ab5cbf66a8d264a52d5296884de6a58a5ecd496431b0b3e6cc3529122bd3f46e4627ea59799a98895a5e4fa952353414b3f4387f27d23519519792727d2f95b141fd8e2c74b28f2708f63cfcaf7ca5e3e6824fab4a0a5e5895e0a158a5f4d4d54acd9294d51d4156d510af2c525938ab9ab342be464489fc453e33457ddd59041d6d469f51d4a15949a965ec503a8ee44a4aa55190e97b0e5a10ec322c4789e45aac9327cad4bc5c93f234a7bb8408fe2fa8d869c8a19952b03f51d3e5e26a92c053e4a55aa504f92f56c9546ae4cd9aa5a88a25fb17 (by decide +kernel))))
(br 99 (br 102 
(chk 8 4 3 2 5 16 0x01ec951bc971fc96ac5664dd860a5629a2568ff554ad573f1325693f95abc29ad1098a86adaacb36893150cd452a62add147cab2a096232541a2ab458ae67f210d550899689726290b166d55060215ba8a84a4a9a85aa2d11595254ac5968506be9fa9e2ac93acdf345151a78aeab30b9fcb6620a5505a25697257d164202996a84508a1558c342d215283f53d66d110b52a6ec52e5319a822566c926449d5a4d52b59946116474ad56d514a4ad42c30599fe4eb192c5c9a95e14a5097259cd4292ab9abe4af938594ee9fcc49f966d12e64216db2957355054d0c34cd1e59a6a077a3bf55662d8c59957272be4b0f04fcf69bd14ea1fd4a958679ec872c48d26a95d8572234954fd2313f96a4695a958a0ff4332cb32e438a77353164b11 (by decide +kernel))
(br 144 
(chk 8 3 2 2 4 16 0x09fa66ff4ac2c6333b4945d91b3149c1a6c214643d8525214fab9232938fe808a948c894c51949cfab31272163295912a716222ed34650f49d4a45d3b444a53e55e27e9dc452727e48d5993a769911641b248d29c2176d4ee7e87a4ea50b1b0ae44f8abaaa329da82ff0b5a96b3318aab44ee7e9ba632d12e2c6564291a3fd23294858c9464a893c8d2b53895a7745505314cc2c2975c94a989565dcfc41a2c459064aabd5a4048ba86a2a4699c649196510653b0885c3c1ce87172548548d338cae66a2776b4de5abd (by decide +kernel))
(br 88 
(chk 7 3 2 2 4 13 0x0454af2f408a2be9aa8c9d4e9d89da9496aa32759c644cd3b4a49dcaeda174858ca4e22b49273270a51fe5aff6a85295f2748d3b7ea8425b154456146527528aaa332d7fab4959239c93b8c856ccca6a932704799e69a6caca6c662ab9054cfe2a8c856cfd512bc3f682a4a54b2a5a57c644669a8792a7ed9e4f25 (by decide +kernel))
(br 81 
(chk 8 4 2 3 5 13 0x026a5c987114c54f48c5ea4aaca2a1e4a1294d1618a7888bf4bda5cd49ac553149573171591fa9f858fd5463245d679285cd348aaf48bab525465a642c8ad3c988d52b4c585a2b594665b2716f23ca756d2548e8a2cc8d60e9e29d250f6c1a960ca568f691d7d4f1512d5569656c2c53c64a593abcbda922b4a14e531a791525aa397ca7a585f29c29b498ad9cad93896a3294a22c526ab92333122aad9d8b3cd429d499aa9e9dc552d918a794f154c666ff (by decide +kernel))
(chk 9 4 3 3 6 19 0x05267e56c55114949f464888a0a233f8aa3215b1192ae445646af2330f26a929258c852c54876983f62a5995a5e95d5e19235dbe7e454b385c9c4ad279aa460af9da872926aa4a8256c8ca4c9e2aff08714ed52355a5e8a7bf45995b254b52b10b5995a2b49f4ac544d61f1909ac466e8aa7e8c894a32950cfb9d254f4de1f3b2164f8f65981ee7f0b27cf243c9c9b87957c9f34e4ea75280aed542d32b314f969fa35566a1166468652cd4a14252a4a3facdaa79232bd6193f45d2711921c897e9e4a688953d2b7e8875262a256fd26295a9ea4c551b3550418b6d5566a9fa6e929374fd5a95c442168ba2d4a4f852a2d3f889194c443e3293a2f353caf57235407f21e9f1711196ccd295d8f6c50f627d8ab923227c53d163d906878a94f22ad5264a596ab462852a229f4aaf407e8d1ed163ca9dfe2cc8f11a88a54438f64ed271ec3c90e7f29d4ac522a1fe222540bb454ac553221d924953b49d4a859f2ad0a529e329688ba16a0a2d27444834aaf55f4b0fd988a13f5865255e3e443b545252a4acaf2849f629a32d0b35293e5255e68972fd2b64e254b929e2bd5a68853e6aa55cbf494857c2c93a7d395292d5e9f2c58b880acc9f898a676d52a4ea10a5938a79fc6542d5ec52daa2ae49694a42d5e5cab4085caeea4c9fb3f04b5330b95a9e3d93e7ecc47ec9d4a14a7d29efd2f55e12b9fa94a7bf4855c80f7319fa4e4fa9416d47c2d4a4393eb92bd5a958a829c6552cc4d12e42952728662d512a4c572bd1faad0a7cc4fa5690b2a5724c42ed4a57d3c4c54a57ab5274ac561e2ab3f12b12aad52cec99a56b930e2359 (by decide +kernel))))))
(br 103 
(chk 9 4 4 3 6 19 0x04852b256b110b43a1eb317ad114211b6a97a90cdc9d5984dd3d45c6d1512b0f538a4a6a5490b1fa8acfd352372b4a82a50ed50ca4fc5494a2b0b4652ba5acd2108b9b87e99c992154ebd216d152cc469868d663616722b3185a6a9ea3692a84d19f8d128e9fa571b4d43393598c6496c85259791b485254466e153294bd211fad10f2a5a8627a97cd4f9a3a7e9bcc61ec314f5142c73b8fa3297a1f674392f0b3cee2aa14b897d150f53abc1aa952c5522669f942116a74fd4b159084d632790af468972bd360e28d1a5193551145a54b15e88d30d1b68bfc85a5e4f9112b9590b3c2e7e9ba1e2a63f21262a2cbd2e52e8e10b2128b2f53817180cd44d97b594aa5f1f04bd4e4acd6631b04bd4b49514955ec645551b48eb2a594b9ac45fa5896a2c2b513ea5052a8b3543d2c5e8fd1a51a88a5425d2b2b07fd84872154a4cc4a8f642a5d7a5ec6946c840a799a46bda48a59093b53e56b18a9214bd352544dd3ea2c44b192ae425445937119096227488a6aaf10f445234ba369b5e93f07e9233f1de236726a4446f3f5358dcdc4a9734726e7f2761223da2458d12779a87b4dc3c121b3cfd0e9b92187c2d6628f1b4d40f692cd4b159c3c25c954d64295c2d42cd (by decide +kernel))
(br 83 
(chk 9 4 2 2 5 16 0x02352f2b4d304bada563d90e97abc25ea3aecb32e66a2e656909f212b594f52f4857b31062cac9f8a85ccd52f4e5fa10f6334c569325292a3149911aa54bc62af4254bda094397ab5195dabc24251d7cee51e3221ca544a5e15f4b95b0e8a176a50a6c6d4597b5469a3715186bd98c5c5691512a56a958a5c8bd4ad354845997b1517af922a2244694252b549793e51b169a25e518a33fb553a0f258a94b313a977e8af465454c49aa2a730e69f5ec5d86043a9715465663b92a58abd972709b5ca7a09952c8b1e48b9f2ad529874daec4ea7a8a8fd14b8ca7abd3e4c93c89aaf6421fb1926c8952b0e625796308527d2a46a5f35162af162438c53549d3e4bd13a9f4867a14abd27c12e812969b174863244b0cad93c3c087a8a8dc64f251af66a17a54a8d0f6a8a39091b26290c5d3d27e2a27b194548acc43551a4f5332332f2cf4b4f84a9c57b3528aa58a2a9299a3ea0d8d4b43e2b21242a582c2a6c866b5b51d4b8c9152634d448a0a34d552d5b175d85d9169f26a2a49f2bc8b56c8596ff (by decide +kernel))
(br 87 
(chk 9 4 3 4 5 17 0x019a9793569c7d2b48c8fbfc8597692854a1623cb73f4bccb8f890a4a97aec49856a46475dbfc91a7e59a5e7c9353e44f827d8af9598e73b65c7ece87090af52fc3a469588aa5e1cc7b4bd72bd172569f25eaec9a9f266b2c2a53227c875dace3e2ed2f4654313d9fc7d3b87a5c9aa3e9e9128c8892a4958a91542d1f464955294d42e561469e92b157c8f94bd35928bd2a45ec84a549452a7a955688147c43a95420a6c64ad29f2b4fe2a3daf5720895bc8ec51dc8f1212862ab305320d3e3e4ee21ec52952121ccd599fc5a8832a4bd106a4be466acd2b628a12cd3580c2d196184f5618a8aca7b158fa5e1fa952d52f8599b3509959a4613264a52ad8ac8597271161faa56193a4aa4a5a84d5125701dccf494954a4baed9a295233e51f11624ca52248b2e9252243b0a56987649a0c5d916499c50f4b0fd175394954a4d51224b154a5f20ee59d233e69f45465769529ead84f9749521c9322d4a7ccbca6a4a23489a28fe29e3fa3f4549d063b9f2216771fd8691a8c19d255283ba949d21d867cb358a052976964993ec53f496887a792e32a4a9546419d2a27e32bd14280a4acd18a5e88caf4b52764205b3fa94a125d9a14c8343b0d6622497295254bc8ca549098a38a5e8092a8c852d164abb5684fe6a24e2abd135b393e889624796656aed7317 (by decide +kernel))
(chk 9 4 3 3 6 17 0x020cf92b515085cb4c55e8ad2545192a43b154b272c48c8b0d654258d4b4bc68cfc47d237ea7e4d4b18ad3d315caec97844cbd8a59a428c9a2455254c45dae418ad38597c5352d628c54e9728927e5095b97a5c2b6979fa3646e96b39a8a12e449d02689355c86b628bb1fe4b2f1278c8ee449a32107d22a891fc776291e22572a3528534ac15e6a68966bd06d3e50e294f951b1495ad45998a3154a5cbf6b226ab918b374652b16b2588b0c629624944d51b275c89ac5cb12946acc5760f34b08aab3179aa424d662928fe8705bc183f5153cd2d218583cd3cff271124d859b54c53f88785cdc45e629ea4a9ba4e449192249b52cbd861215692751cd559b349f2e48b1627ea6a4dd364487eb35216882793559d1d3f4de7a0af278c93f09bb99128cc2e5e1668926c7e90a52b44fec326a2871751e62a89114854930c6a95a8a93652cc48aae67e156a526d16bb4bc3c1ad0e14aa35684fd2193a6e15b378894d525358a8a51269bab4d12551f8ba7c8891f25420e22a6cb6424862e9784a9069f4bda2975e99222a2452ebd58897a5cc5088a3e9d95a5948d4fd7b214b91743a8245d4158c55722424a67e26e5f0f0b926a62cfe2b2347c549162b8456633f232d143d1c254a512a8c9ad8a25b1548d3f4c46ad355a242cd6882d573152f448e6a0a77b9fb14151a7d2d8a98a332d4f82b6966d345194c49699a4fa251f1716d5e9a217a4aa828fb4d234b4cd9081ae3f5b4fc4b59a58a3e2e975d81ad52d5202cd4f4529764853d4ba3623d1b66b4497a2224e9ba22a551b1446851a368ba4e8f25e90a5d7ab909f1fd464b9622f67a90c558618a45572439565d8875a99b3517234d0e9ba5a3bc8596ff (by decide +kernel)))))))
(br 140 (br 107 (br 88 
(chk 6 3 2 2 4 14 0x047b1d1707752a468b91e59c0c95a06929668b8889672b11a499364b93a9dc0c446564949f81a040fb0324e4a41aa44f9fe57a571752c7420ca71524ea3c9f818ff3dc9f13b038ea2eb515a4f96b15 (by decide +kernel))
(chk 9 5 3 3 5 19 0x0fd05b9530331d2b45e6291a5ec5123494cf81ad430d8e59c5452d2b3de9a63a0245c2bea7986f752d5d9ba8624e763dd9e33e53039285998e5d166872a481a2e4183b20d5240966a318e6795e53936076a92ecbcb8aba6790245d0e263034dd2726e93a52a7a8f174ed4614e5e47da5d74ca93927ca962caca5a571797d35fa0ff5b54648eba99b1c29d3b4a52597cac80a4a57a5693c862aa50a513ac333d3d8188d27409b52d8e5e22ea5117699465a94e30cb529def4b14a5c96a53c6dfe2445391a458a951a9606296774d29a51a5e3fd034ea36578a4a976350dee27e7b2314d29b5d4f69652c5354af74f60731628618a5a796b2f15d50d722e54e09f2f6192f29cc7628c3c6d6aff8acd498966918a6a2eb930cb32dc4f85b9947d7fd7430b174ad726391a499b4815285ba952b6795e0a513afdb3a3ed13fc678a5a966627cb5919397f867a764e8fc0c2df394a42df85a5cdc4de973347d4a206a59884f95f4b59c5c2474f819237fa6e8f8ff1377fda51f15f235acd5464ec9b0ff29a9bb1cafa59965ad7417254a4aa514a6992ec37e96b2b17253a3e5aade52d2380a6735027ea3255345454d2be97015296a98c5e5e27c2663dd2c8b26e069b9331855cbfe56a514f81a6eb51334dd6b6195e23f03599331536948d6b357b87f899b0ccf08d67c8c45ade0652c7fda66ab59ec742074f9da468f94f8b84dc0c4cd2552a4659c5c8ecec99cd6ce0a5a1c0c81a725aa6f1d4b42d63aa689bd358b357b829d8a5aa4b4d13753d3f2333c99cd67b11 (by decide +kernel)))
(br 88 
(chk 7 3 3 3 4 14 0x0b948c40d1f2bd2b496462552549d9e2e566fd24e10fa6c852b31d5b1512529d4548d5e4548a91697a46a77fb5448d273fccf3de564cc8b47ca781842ae4a759c74285fac329a3fcf79594d81847943032be3ab5 (by decide +kernel))
(br 101 
(chk 8 4 2 3 6 17 0x021e6796a95c4429e95ca5fa9a9358a96a2ec43a9cb56abfc4f93a5396e8890ec30a730cb57f89d3546394e9587abc7e9456aa5a2544a99e5ac465668c9c6a829d5661a34cf494a79ff110cf27d376189f30c957fb5531819a221e575fec54549da3e7fb54539168a9ab319acf4ab8cf81a6f1d11f0c36296aff4c66a639356a85acd63a4ed3106acd696ff474d395cbc156b930d4d4a606a4a569a93d234a288929eb32358614eab98cd58a495114c55a25c81adc932cc4d5521a4812bc9359ad63af711f2056a091c9c91ab6ff9e84a9ff3d34e0456d147f843d27b5af29d4b48d2858699cc5ab21 (by decide +kernel))
(br 104 
(chk 8 3 2 3 5 17 0x026cc343c52d51a689b29c9d2548391bfc81a1e2364ebfd0f46ca43fd3b52a621fea71ee1ec857fa1ec30f6bb468989391754ac34e89d598bb46d0f2ce7a34d3b23e5593e26ca520c4dd4a8f699214f52e0cf38c7c9e91a45a62a75dbfc9893167c2c98a9f0f13e6794e2949f1434ba9cb361bdd7b3525e19ebd4ad456183dcbd33d4b4d98a4f2d13b43d4a29aa2a95031670f618b55dcc393c94988a76789f5985c9871733c9b47d463148799e9394f659789748d2afd0b72cca2cdc715357a48d312cd5a15d2d535a5c2ca594e0ce96a94b527567170cf3f44ececabb3c9c9a96a4d94a4e9452d5390cf52cd53bbac7d4612b4d60287af427dfe53b4c43d362f48d2954e95b0c87ad45554d5e96a8b95abb1371ed0f29d3b4ad4a043478d651a955ac797881af4819feb543d254d67b1d (by decide +kernel))
(br 98 
(chk 9 3 3 3 6 18 0x087a6c99c7d371fe49d0f61a6ea70af46d4ea185e93e8f04794a792a487a1b0e1e13e5ea8aa72d63e0a35293e53853d2e1e9eb0e6f350bb2554e11b98a46a74ec0d74b61a773750dfe04553a62bb8fc0c4f842e9a9f61830e9a8fa1a3e0a34be3ebbad84ad6cd349cc317693cbd4e1471f4dc4f89f53aee4653451a5f354b6631715e45d274a885c7e5e0e6ff17aaf22c8da2e69cbd872b14e5a93b8784fd2cb94c62e04890f4585a2221e4eaf27d3d11b53a6e43c3d86b3098cd49aa9d4a4d62245c8b5e89b02069d4093ea2cd4bd53a94539ec495271ed5e4d5372929b907274f88787acc22ea1a366b3161bdc05b52bde8a20653e6a8ba96629d9174cd3b9387f8ffb8a2257cffa6d2c1734da2935989fef714d0fda6ae6629d9ff2f9584d52a3c91487bdc8aa6a0f32f3dd4a46a22b9019a6abc2528aa6a454a86b2ec5454a7b2365e11a457b94b51bfc24b634aa5e51c9d4e2968ba6a92a951142c8d12f5293e4391b4f10345ca7528bd11653a966b3125e25ea592cec9dc9e6e2545794e2248b5193b4aa5a28c6d2075d2032d348f64c53b85a9414f4b93aac534da96a4a55bdd66c724a28b2581a92186234a39ea4b0313745a4ac79488d5943c9467ba2c2476527e7a2154529692a75e8f7888fd4b49b840a94b3a2b0c96bfc4a52da5c9c7bcc62eb7 (by decide +kernel))
(chk 9 5 3 2 5 17 0x0959fa9aa3ea523e1515149752b3cab2bcd39592b50d374be2e5c497a94af9a87b92b47a958f1d14ba68a57e92a9e8a1bfc47b1c63abc25516cf9a826d1690d0eaa554fa12f2566a4dd0c4acae2a1bc7d4563ebd2927e82ed4a6998e61c566a22ec309f22c8752aec950c33e8954dd4ac76a88d9772f17663a36ff27a4bc9ca79151fe8534915214fa18e3da147d5ca8cf7135303157f92752a557a0d29b95661a94cf234af2ec9a99e2964bb1e562ed4d274f32f18e9ba6a5b8a54d57a5abdc7ba5e9bcf410a9ad3d375e891a3e714dd6a4d5aa4ea8e3aa724a8b845c5cd327c494dac72a63a22e8fa06bb12b7f91e9390e9b8979b63ac76a848e9e9788ea7a852554f65246d517623d8e5396e8fc557aad26e2945f62eaf6a9ee8f92d9a80afb3989adc5d2333e97354b54312d5184dabacf48def3715151c7d3d8e92d45c919458bb5414a812a4ada2a5aa1aaa9ec764e24e8e852af51d5ab3c90ade76b3 (by decide +kernel)))))))
(br 107 (br 152 (br 138 
(chk 7 2 3 3 6 16 0x12d09f4fcc39a99280a352915d3293696869b0a428084d42a4aa54f46393609f1949546a368b28c4fb1c5c946508a352b0e6a07fa1e9f3f16b52b1c529872b9482551aa9a089f59bf463a52aca5e528b5a6697b1c51c5d217fab42e65e51851cbd8e5985c94f63cbc3293644a8c3feea99a57215292f28cff45d212cd5b1d (by decide +kernel))
(chk 9 3 2 2 5 19 0x02a2f74fd8b352cccd2b29485556e5555a29c9b27d8af99e8a52e48d14ac52666a4d68219735325414a56b92c0c1034fda24a992c52ce521034ad2fa6a941376892b554cd045292a59ca5fa14ab328264ab32b96847d9253d4ba6a53032d2a8ab68092927d9b3f9291f27c92b34b90a76894a92946264a359a821532f61bf46192a62a82ff9ac6ca694d1252e66b03669ff2107568a4a5c90a4688dd3c9abfc99c7d462aa4288553b0c11735469264fae5259794b4ac234b75c9429f0429dc6528c8b225724caa4235355c932449522252b29e422e546c729a9c9322e85f22c834dca7054d3742b907fada56c70d65d4992eade42d10c706750b0ca912b69952b97b96e1525bae49b07fa8b451f51889a193b52d4390c0c575724486394e8d995259786192f1951f1c912b951bf44be7e13645a76f750d1f4fd2f548619669dbdca5aae4e966a39a8c30992dc9bc2cce4301528b3041a84895284ecfd6e16e4fa2cd1495730308d5c94a55a4a59a8301668a51a2598fe54cfc1d5a2549469083cb44a95b99628d214b4a950d8eff15729454d2c934cd437f89e9eed32a543a780ea52a2d3eb9344992de7e53d6b544a92de3f0323e2a53e4694aa19265ba7ef956c745b50aa68c3948b966893a07674bd5b46c40d277cab480a6a4c9032668297b364a958baa4e4ab34ff5665a29eb3abe8fab6a54cc2b6459573f50d4b212372f2ea40e4a9ab363b17 (by decide +kernel)))
(br 128 (br 139 
(chk 8 3 2 2 5 18 0x014fa692aa55042e5120ab46a1d59296214a331d5657c8d8a0fe57d2c53539a59164fdfa9f5287e87fada94876194b1516398a57d6ca198b3f9795b30d6648c8b2356b3548427eada7d2f13b239a85aace822c34b27f2f5069b2504be9ac52d69e4492a2d489255921e49528ca7a4a93a6a9f1129aa9e93a4ac30a794caf28c89a6a3f2f52845a8c2468253d432be6a2269b4b28211363a6cbd1b1514a1224fa9e97a964acd0854548d7e95131d37534b9234af5292529e11252d2eb656d673553452eb7331124d53346d4b375189f95f3514b370ab2ed0d5d07f2bca352d3642236a515b534a752a2ac34fc1ac8b52b1c5cabc4f9595458668a7eb59782bd1e2851649a948914b4d266ab504494b5a0acd9b1d (by decide +kernel))
(br 138 
(chk 7 3 3 2 5 15 0x141324954bd1d0ba99cd32bd1db3a7e61916116c314b619785394a5794645b145792a51ae451a5e93b0c4f52e4594657ad53f3527e27e3a30c9f25e5ba7e8b26d255292a9ec849e936205fa8e93d1027d1031d26d6a30d214d4204fe5794645a249b4fd2552acc414c9266a549541476464fca34b51d939354fc8b0cf614741a6b2b0d3e5ec7 (by decide +kernel))
(br 144 
(chk 8 2 2 2 5 16 0x013e61a7f355952f192638fa579722ccaf31c2cd36a6ddc9f5289faee7b27cb94e96e50c8b4d53f13a9f5a891a7d3f93925344b59793526f1b04ed8d4b9acbd4349d870526e5ba76a1a7e4fd4b04ddfe9a4ccccbc8619564bd46a926c51ade675b2969a88da66aa2dd373727e3fa96819552ae4e9995f435289b2673f1373727e9bd542e956579324dd0d6b1d1333463a64cf49d87b4cebea69651130513e4591232a956e1ee8616a9b9785864a68c153d9395909fccf3b5526655d0d5d2b63fd6e556874d08599cf63acd (by decide +kernel))
(chk 9 3 3 2 5 18 0x014e5796a4d946c532c3153a4694eb907b4f946135235ee93a7ca5a4ea326d6a5394b27b27558a59692726d3f5bb4427ea5b44af1f499488fe156f728c7f3d89f1ee4e53acc3dc7f53e966589ab452528f4f49d564954ec712f2ad725b84fe9a4cc14a32742352728c9d5cb349ba5e9d916116b79fa9497897999160d6710a52365e55a2cb71fe7e4fe4eb56882e6a257cbc5d4f7319169fa5e2aa414f49b4f840a5e6b15646a8da2b51162978f27496cdc8b5195e2a2c37ba966a24a4b9a2a0cfd3709d4f99e4f56b345419f8f74f66b275985594e06b54b465e4d53f93a6626a9fd2c8b9b94ba1a941a33f52a6655b358e136136a5a944dc8e9f331972729e4f92e33cf72756a5ba9a59cec4f96e4682ced291bdc9d5acf44f92e52d254f5662649f25d6a19a8b5b8cd4dcfc4fe9626649a9452b3c9b66d0e071d105969fa23a96a7c96a828ec8c9933eba3151d2ac2e53e8ececc90634fb2c4d8993b88ea5a4ea8c99172ab688ac94ac532c99ae53f5b0afab91d4164ecf9a82ad1a4d94ac52e423a9b5a90511d5aa5d565bb4462a3aa99f849d514b60b3f52539564689fa15e93c14a33dd3f3512d49e0a4ee4a4166b410cf2dcab2644b956cd9fa6a19a4ccfdef1d59814a9b4fd8b3504fbde6b25504cd0b52668216e9b99a869fc76071f0a6b165ab69fa27aa0adca7a3ea3aacc3828a6a8e97cb54a28ea0a3f0549c61a9b2d3f56612a528a52358aab1160a68b5055648ca54dad45069a5d445ad63a1128b668b53367ab704ed4468c9cb7829fa6484db349d1f527254c9a0856ea325136b52b62756e55d063a3f49550532b325e4aaa67e02559b414ed9229ea5a6c94264b3a0cf41673b5064e27acf30d4da794a2d49b2ccb79fc76071b (by decide +kernel)))))
(br 146 (br 138 
(chk 8 3 3 3 5 15 0x14f08fd752d2b4b558cfc55ab69fc5c4f98e9382d9b47d2e49b29ab52b44db4d632b12b26e9a2db2b23e9b52855d0d3327d3b5044993e4dcfd5b211365c92a22c955698b3d25e519369e92a146a94f4fa0c722e5e3cb14654840c597a475db092f30d36959f453e932d49d4a0b6b267e8b18a1e56e648ea489265292aaf1214384f9795658b1c4be7651eda8f956a3162499925b94a48c9d5af90afa8f4b28cb3a973b4f5f24ed1bb289ebe565978a4cfca7c5d2b1525a54b2bebb2f948b0a7ac5122ad25682fd (by decide +kernel))
(br 139 
(chk 8 4 3 4 5 15 0x014ac50a79de52b08b31fd0e2528f1fd3551b0c28caf4ad669fa7c297699a8cd9c893d2e86307511699b956cd9fc7429607d519aeb74f0c730c9fa5cad4b2f15a4e93e1f4ad5199a4ad0416b6f3fa8626b4b26b511be9e2b53e8f89aa9b5147d2926b3714fa8a3f43528a8a6ab085287f59e0c5994b6fa794d4a6874b056a9e8ba5859a2e36cd9fc0c27ed6a18b329556ad8296a32734e571100dd37c8cfcaf59ccb997656934f05190afd59937283675255a5b6c24b5295a69f6f1673168b536da93d1e961274b2c4a32bc59c96d3caf28e9690dbd1f55897b1c2c479316c6968b73147f5195f4b4840f34b2c5212b58f3fad8c511da5a5ad349e56f9056d5e69d2df281a3629e4fd2d5b46ec723 (by decide +kernel))
(br 136 
(chk 9 3 3 2 5 17 0x020d4f13e4d8f915b4d27ccfae9674a67e136834f69f3b2a2b1a76a7a7f370c59a8834de06908549b43693eb506953d3b36b1454ab49d987039f89f9ee5596ead13d2b5ee52b15f227ab526ccd14f4f67665c0d9f3329ea192d7c93726f51504334c52a6a22a279315969dd3e06474af1fca7aba69a525768eafcec59d47c2a5a5684ce163aab50e7f230a9a384de9f514f60618566aba5744fabecd2a63b512bb4756ca8cf67e5b54715619b4d9f9f34f16acf9989dc8c8e8aecfd72a520ac569cac9e856acca57b87bcd666a885989f629525cbdc14e764dabc5c94f628cd4755eab9f93f4849aa7da71f14d28e53f3631d9a96831d4f299b6d6a192b3f04f94e9b213e41dce24aacc4cd439098e31c9128d2d7cab55650d214d4b513e908959aacccf6584f96a3d9f259d34a39952d0f79f94d9089923c9328df2ad9d8d30b130cb5a6a5a5059a69d1d675a45a95224cb32ce9f66d465727 (by decide +kernel))
(br 141 
(chk 9 4 3 2 5 15 0x12d505471412c59aa892ab31518ea823d8b52dccf4d8b52acd32dd234f8a5618a52744593e27586b70799b95691a6c950eea8a823da8e5592b2759cfc8fa4e2972747c8fcfc8fadb5b053dbec2b1cdc9b4f86693a4a932b3a09272deaaab6a0963a8cdcb6cfd873519713f4f629a609f9ed3541939379a9412c4d32ae8f2b29a1a3414ed4d5b826d3ea0b354d9a93f51da72117f58e4e2ce96bb98f26ca903facca5a898b4b14ad3a78b6965152a0d44c5a7a6a5bd2c0ff8f6193e6490e5bb4e7e27c9fd05298f82a56229658da56553d4a64d3458d6f4127eb1ad22ccc92969b359b8596a34f91c0c2de7e5287b64a8e0b2cf69e2a2b4ab74b2ae7eb340d47948b4a92ad8cd56e7e4aace821a6a58c2d2cab5995a68937669533f8e9510326b74f4fd67412945a69f2951e5652ccf0a8a7d1d505673704dd669fc2c7d4723f5b296586768ecfe6afd (by decide +kernel))
(br 126 
(chk 6 3 2 2 4 11 0x02a22ae7eaf2769fc9cd309ab3cb727d964d94394a7f031277c893d3d8e5c814b4b94d7541959a22a2b4a834f2731f0d12b6a2a096e14a679a2b3142b72e60a2cc8366cfe071d (by decide +kernel))
(chk 9 4 3 3 5 18 0x04dc9e9a26794b4f2be57e76678cd4ecb70c2da5a657cf535a7961a382798eb2d3e5f4b2764ed4f2e66a26d8a5b8b726da6639475786755cfc33caf2ac9eaf73f1a6c2d1ece9b87d56d479dce42d56797a8e9babe6795e2ba28d9b854f49f9f69f5127e9dd0c7b9497c93f53d779593f146a515651b158e2945118a5bd85a253ea32d066b44af9a8a1bdcaf4d8b12e4af69827d6257b4d439d82969af732aa184dac4af27da73b95859ecb4b50c5caaa4dd3bc68cb52d3ba685993e7d284a52659b610da50855cfd9ad1167a68679f379a3cae4e4ed2b50c2ce6aa087f27e773725613f3b59d434ae9a7cc9c50d6a4ed2b93b3e072129250d3b90aa214b4f0ab5aa465296351283217b85a9629b27c7b18a5caac9db0e5ad5691abe7e4845cb45a626acf09f51d41558cd9dcfc53ec2a0be64e19433d4e59cd47cd04bb9f2ad079a7a83234a44dc58666a8d3e46a18cb949232a4b52cccd9a8a8acd23a0a7e9b127a0a529a94f7c9294d49f67dae071f16a529421aba5c9d232ac8fa6dee2055e45861a75f22873f172d3166b494b27958a15458e2dcd30b74c9274bd4322d2328d4a28d6b51505a215b5f2cf3313da58a9b399f3b2a32b2969ea4652da64cd35a8923536822673b2d6734f0d3294a1a6aaa256b5cf4a54d6a29c85694eb3a0c9c4f9624ec546bf2b9394f9a8b52b4b1549a603facc5723f06b7acf4b4ad865ac24cada5893106cd2b47945d9d6e2dcf915f669872b2d5373f29e2734f16b332dd3629eb3b5a7f1f03363f8741abea587f2c4a9264a58b2d2ea29cadc9b9f8832d4cca56a50a6d76a2cd14ab167d0e071d (by decide +kernel)))))))
(br 138 
(chk 9 4 3 4 6 16 0x1594bc29ca9294af28d8a4145ad8a50c6d6a5ca7cafa5a4f855ccd4613dbdb24b73164e4f4714ed4157be427e0a0959ea9d410faad295f2294b55066a16aa0c14a0cd4ad8dacc152a0b14b92ccfa1354fcf4b11365049b59c156b3f27e1727dae85cd8cff9e8b12dc9f0f9378fa5aa7e7512a5993ea556c84314b91a6a1a7ead55c5c29cc331c3ea560a7e96a0c730e7e8d87ed3e970514b82ac5210f927c2154eb10a1296c28d82882a5246b1dfa952965889f2351b4aad69227c889f24f87ed2d1a95052b1d554fe23210d331d3fb09f2b14bcb55692f08b25d4a49893a9566234b55652711b354fc14234b59ac448284cd3bc4bf56d16b119aa54939275a92a1795aabb5530d6d88c845993e4a89f2cc9588ac57215e49be4a515e1fcb91ad3e4d85ccfc5c992379574f458ab14a3ebe44d69e93a7d4e284509169f61838a9b3f49d6b0516a4da523e8c9ae82ae0a94d25fa4165a9507cda53b5669a94cbd8a4bc2ced393a362bd1b34c8bb5a96564ad236baa71626496622d5d4f93f46e22b506791a58c1542315f21f2aca3a46cfd1697b0c5c9114d58a27cf9568f9649625a9213249545cce7b2b (by decide +kernel))
(br 139 
(chk 7 3 2 3 4 13 0x09a96b332721fb5996a429a8fd12db6a82c52e55e2c52169a3aab18a5c87ca82c523e959c8a5d26524e65e2e456e934b315230fd27e926891291966cd4be6a52459a5449d333fe92cd30c7f93e5791166891a56b2c52c65a3463b2b (by decide +kernel))
(br 142 
(chk 8 4 2 3 5 15 0x1034d49385cc14cd2d67e99943334ad4ccb55053f81d5416a979993b4fc9b2cc9fae4b582838a6e06d11213dc446b35d12181a237552855aa52140d6a7e8a0a34fd34c8b82a6a31d270a724f3734d4a4e9e44ca6e99b34b51fe5a9f2b120632cc7485fe529f288865c44f958ab452a42829fe9a9521a5fa88962b9aa87f972499667cab43ab3481a943e53f1562354b5b619665055947c8b5cc14909362976d828a92349b81a4ea8ad53568cac2ea9cd7c36d0d5765ad6414ad2a3554ccd17c881c8cf93466a5ed6b4ccd14de7e1f2ad1627f9722659b5530c264898891a29d434fe065c57232cb94fe4eb52864daa281b442d28ba0a66247034456a68cd46195619c7d50d574fd6a55d4b4fd4211b4d5c9a646cd34fc9968c16573d (by decide +kernel))
(br 136 
(chk 8 4 2 3 5 13 0x01325acf5412a45f56a13e7d82c841754ab367af90cd16b7baae558a7999339fcf5f2c512a2659a5a80f69f9fad4a508d4fa9d8a13f5b11ab55ccd4534cf4584f9f4c30fa46ad45b4fa9522cada3ed3829052a29f2ac4fa9cc37e822d7264a7e951564684aa7cb6b0d72fd27e5988d55a6611a954d572cd11a2768d0b982a67434d52a4ed12b59e846932951d4a5026d5149e5b614f70acd2d55a0ab504b64fbf42d95626e8b2d66acd56455845a95235389f2ad6aa0c14549562a682294cd99cb40d69f255124ccab7ca460abaccce7f3d172539565494a7cb0d8b2b (by decide +kernel))
(chk 9 4 3 2 6 19 0x0b52b73553cd115da4ca434d2f50eba6895e5767ea5cf440d8a3fe6a598a6b155b29a30cab44967412b2b5aaeada8f35175186559c4b3b68993153566ca4ab9474be6a27cb1504c39385aa829f30cab29d8a25e4fe4da73d82c6c264b18184edfea0a9a56c9f3dc939fabe578cd67db41fe067ba9697a7e5cd0c57c5ccbc99aea9a4eb4ca3c9e0b2126a0ad5a8f9aaca4c51295a814af71ef3d28df2a72d58a5ccd606192710c52cf124ea9c62ad499156599855a93224ecd2351b34d3f5bb44316ba27427d8a8d3890a2357213f53f369f4bd6a4c85aa5c56d3f5a89f59972cd68cd4216aaa4aba10ab14bc9f2dcb95a95d4c9432e67e12fa193e699f4ab264b712b28c9b4f9565b932cd68c845a89a9a73f0c6b32dd721f25d6282ea34ab2dcb31f293a7e28c734f92e46d2755b35a22cd334116a4c94750d411665ba642ddf24dd5c1a93351819851924e9622c4ab4296ea8932f9939778d85890aa896f6b16a5c96616d6e5acb942b454f1935b9925aa667f3d82c7c95845d3d412c4c304fb3cc348cd325cc72354a2368d5592ad1046d3d373fd478db146898a2ce373d49c3e4a55099258a7a628c5a092b3e5322ac3f93251a95271c48da4e9f94ab72344d956c5255a31f82cb4b5a8e4c93e9799256caf51e824f4951fe64a8f41968ad2db494f4b3948c349e6a059abca3a49322cda213eb30af29d964d9564cbe52b132344b9266b33f4ec7ccbe7b0512f668a14ce921224a93299942f94fe7a19a55c9c4f99b1b688a3214a719a46e929ea3497946a55ccd5390cf57a3651852c0c9ecac4aacd4e4cca63efd (by decide +kernel)))))))))
(br 104 (br 146 
(chk 9 4 3 3 5 19 0x027ca5264a14bd8e2cdeecd04fb34952958f3b33c57d2f25ecf5283de9a9f9673b06d52852cfcb766c9c3de566594ecf82c84af82ce0b4d4f67e7c8a753547a794f13626e294a95993b4f3f94e24f374fa62c37b85c96e13f36b0c9f4b64ea514a7cad49d1665c93653d86fd26b3167c6c8295a7c8978ad94a824ec0d365057234c9d2acb32dc9f4b4ad3e54a1764d8519324fc168216334c0e52b766c7c7ca5e31c147a5be55a62adc5693a4be9a9aa964e2032f0da53bdca30a352a752d16ea394e9a94697bf5865d9721fa569746396e2876d4ae034d18e5b9869bca44c98f3566c5c6293a26ac52754759845d37274c74f93f6188faacb5b1cd44d8b4acc3fd3cb54fc1427d565da6448ca4a834f4f9564fd2327e8bd3d32204994fe52b76699e1415698632c4faacbb22e8fa52b766a666226ca096655891a7d6e61d3d7204161ca49d1054f91e4a56e3d9562ac7b63b34ad528b3b2d4b4d45a6c6505555a5518293256840cd53ab309165b3c3366aa593c3c16c4e95b3749d965d87ecd480a5e95a94a30b366aecd38b8b90f27c94649ab4b5414a55384f5327910528c5d4ba414db414e5314893624698a444c47748a8244c3d27113174c883262919555acd1d4919124f9367cad48f9064da4e46c9b87a0250c8fa4ea6d460a24eb34c469c7c9b51a956e132979e4b928c4a6560e482946328ee4793e81489724495a21f3145d274fd2326291a7f374ad32cd095d44d3478a749cd34acd69b9512dd2708f22c9f2ad03014dd0f669374acd329c49d67518293749cd351a958e08f63a6e53a4e879360e79913fb6d7450d66539368fd460a4dd1f26d46a53f40c34cbf4a526d4687a759f1d (by decide +kernel))
(br 149 
(chk 9 4 3 2 6 15 0x015a4148f14a8fc9d7af724ea74742954eb90ab27dfe2cdeecb09729c9fc9e0a4fd2f20c296064ba9ca2a969acdca8a7a4f67f278e84d68e82a3c234852f4f2a78d8f90fe4b89759b343f54f2f8bb0c106a97f966528a14a54e5c8ff234cd0cd2ce6afd4b62e1052cd4a569727e9868f18641482ace4f3f2532f85830cab2851a9399a5292714d2ecfd6705054a960b2d9092f0ba28297bc94291c14284995591e46972cd20269a4e46972536062e53b8588593280cfca8c9c544fe85c5d6611727cd6a8a4f4d2654ea52b27fa46598ff2e6aa544264ff0142cff52ab63ac716d2473d4d54f08f9a51a0d28d9ea6a485355a853a6a8da357a63bfc31d3729e4226f5953e3650ca14bb0c46e6a14e509871b9ec9e0a27c9306f14b0333833bfd16a713222eda9aa17371fe26cff358f214a5ad347182a5c9e9599faa25e8bd9a93a4c93f2755152c9c1673f25ca711a8b14f5152a6ac78e88fa3a85af431d665e88da16b6a6b376184985f5e996639864bd84a993c165acf (by decide +kernel))
(br 152 
(chk 7 3 2 2 7 15 0x0cb25429df259b140975d94a5cb361e8b9fe13f0b3fca75ecd419b0394d14919234fa5e26c21ca7234974daecab0adaca4666b2c42912479324693648addf2a2887a364b94ebb14ed30bb87b2c4297a66ace6afd14a0a55bb355916f41859ee42dfb2d1035294e9a86587f224975b9d412f75ada06a504cb2e1f35668a52eccf32d3597a7b1d (by decide +kernel))
(br 143 (br 142 
(chk 8 3 2 3 5 19 0x0652e4ad2d49b137859364ba060bb012e50b25b374ed6e69a944ca167f899d65414887fa660226c5b95669a44e25c84dade6e4dd4e12228d36b709980aec28d6ea2cdccb0bd38a6ea7026d6f3f4cd04b94684b936519a6b713f5bc04b94dc5b8f6b329d4a067936973edd56b0509aa5e1e13546a5d237f89f038a36b656a3c7706b2b6993b87125c3f92eff4b5395051e2b41d48aac56ece9b12da8894d6d23a2a829ca76a324624e96a52a0c15225694a9cacca08b35e68aaa946b9051d6d369dcdd6e1374e5f291a5a24566b71355d8fe43d3a56a7c4153e282a1aac9927c8d87a5c5bc9d96cd26681880a34b51554bbfc5e8715553ea70a7a7eb7175da7620aa74dd962b755206a745da72f0a72dcad818ff26ebd9a85b94f0327f0f5a92909b2456e2ecd35ea660b3d (by decide +kernel))
(chk 9 4 2 3 5 17 0x048481ca442c9f5b8b0a34bd27ed32dc9fcec3e8a7a76b75ed0572149556b72f4dcb70b7c4cec48cb5294b733ebb29505fe2dc55d14cf9389911eff2364dd3b25eb62349727e7e27d662a35b136429324b9459bcfc9d85d27ca33defeb3a096f50c8d2b653df25992f5594adc2ddf24b9429196611a994853e93b2d9b05176598cf2e42ecb52968a9fd860a3dc4bc9f4ba6e91bfd0b146878f685a5ecf21eb324267aed7a27c993fcf718513faca5e1e25d237faed9b3509f09f4d956b732cbb16ab090ab90b9659764d94649e36a8b3c27cbd215729dacc56561215733f828b34fd8a272819779f967296686289faee6acd7ccf45da7e4f59e55869cd57a34d3d11a4f54f4512f3b2de0a555454f41729f2ee1f356682e33548acd4527aa2adc172cf2aca79ab2e4e099214c5a8c8cbd082a5e66a257665855d3ebb2f40a733a3577510a75dc5e4611b0567cd5fefd0bd514c526ea4a956e20a3492a85a8d9e6590b0b30a5246ea4ca6ef927e8d0bab091a919324ba6e93a7e0a25d3753e2e23693a7e495055985adc13f0542d275bb2d9b2d (by decide +kernel)))
(chk 9 5 3 3 6 18 0x015b4cd2f33d9626c8b4ecb79ba7e28a9d97653cbe869389ba86bd5984fd7227b4327cc55b956699769b0b72429eaedfe6792d9398ecb0a7d9cc54dd437f8ab32e4ea714393a76b391c1467882acca51972d4d45c9375e93796b3e4f0b097a5cb76792f7f93f33d4b30e4e29e5492661a6b2f0b72742d8e2464e96a47a6aff2dd271527e8975a9224cb3d9605bd0e6697a42ff20a2473f1774f5e89952946cf4d85a9ac24d1a5acbc8b1435e96a56c8c9d1534d14d48cb735a954e1fe4dadca31fa25d4a5e84fcb48b5196acf34c4585e616a53f4a925ead47b1c67a9a52a9e6e0d65296a3ca773f1239ba6ac728a9a8fa0de4794e99528a1946a55693a5ac9d671d27a8e99e3fd2d5b85bd25ee30cd317a82a428e84da2e7e5ab3e6e414a547521538f74fc19abd264a5aaa3a96893c1496a3aa52d59e14ac37bcdd671b14a186c5515fa4fe42246ab14f85cdc25cf761d0c53aec14b7b92f5961a4eb39a94d15ac72ec93adc9a96e5aa8b3729c4dca349d4a14b2128e6a5aace3b17 (by decide +kernel))))))
(br 101 (br 143 (br 124 
(chk 7 3 2 2 5 17 0x029315919614f68e166994bd8d0f20a26c64922b3cf4c656a56f7133161215394456a9eaac4f66a9c89cd053346a7d8a057cd53e559370f40c7b888abe827d4ccb54a843d57484874aabcb12dd3229258e4288cf55a96b3411aa716e4fa0643cf58a4cca72dd357e8a79364c95a9f0ad4d67a59bdc2826f2667ab76686192a5b3120a2659a16e554b4a72bcf75688aac4ad4456a137633dd3d2be4b1d (by decide +kernel))
(chk 9 3 4 3 5 18 0x0a72bc7f936448bb6792529c9957d9c9399e2bc63468559bd730515e989722357699cbc9897297262f712e99891abc19a8957a5d3292a6e115494cd29abe4e2c6ff4748706d489368290ec553825512974dd729f092b3d152b44489d4b53d6794151d2f2c5358aa546aa4e9e95b4e8a093b88a5f1556a7d5e5ad4125e27e762a66aa4a822acad27e7b150af339aa969764b5524db3dfe4cd2509eab2dcb11155693a9f5c84956e9f0a0a24ad445354fa5d9a2b49da7ad522b590bb6acd44fb366321147564aaca461d4f3548cb5a2923668b92b5013353d8e82c44c962951329f57c545a94e2751d4b52ecf939014f4264eb15123c3cecaaa7b1d49d312e5a64750533ccd9985ca5d3112e957bcac2527e95a87505fe27a94b34b95b93d4e5412929bcd54e4b882962a755c14f5199a72a2ac6a0aaeb78e9252dc2f69992a7b4111a4ccd44f4b75689f66c74c998816b054a51e5396eff49453d2582a6ab94c45a94e5b93d494b729d631d67c0c0814aa7a4ad62fd1415393ec53dc88ab47bc752226e9da4e8899c5aa5c40a228ea4a1fd1123d62f708ea7c30ab5119293a4badd9a276a4c3d110a74794233d3a3552f0510b43c6f495aa88a5415e4e4ba7c1234ecd60a4aa6482865416169189eb5523314b59aa1c96a7a4f67693892a829ec9d3b2129249c2a532979092a282974953e22b214452343ab44151149535a2bdc5aa82a4a0292985255354390f42c93c15114fb3457ccd939ee678de4f8f79ac755e06793c149512782a229f2229a8de8725c4f52eab15b5abdc474deb70f7194873eac572b3 (by decide +kernel)))
(br 146 
(chk 9 3 3 3 5 17 0x009b1d40c7ca6a26c6c69a7ca3e234f16753e06cf999052a2b59a640e6b4f33d2195bdc95c8c2b495266229a848d3f11415724463a04ca3e9eafc0c3fc8531475ee25690ccd353f59f370cd29d8e18f4d33cf94c64226aa73e537040d538fa699e989f240e6af720648ea240cd541552415a649a6ac78ecbc22457cae222bccd2d44f98e53c1642112ab156a72c4ad11253b1c4fade062caf757c5369e63cd52b1872126a2569adae9e5454f6396f1d206a4a7c4e8a1a692a3352b48622445358e9fa4fabd664ad3526a5aa74954b422289be9432cf2b40e9aa2a7b2127a24e565785997257ad66b1d26afd67a63271025894b20a58b34504ba4f962b9a7866ac64e9882ce52a49726ad35231aa3d859d5f81244b95989109f4bc9582ae59f2706aa24fd618fd4d973311ee5ca7a59c74939aa4a8777b9264cc98c9c5056698cdd3ecd9a8599365cd3d3126e989672748c415121e4b12556613a9b9189530e62a72869b927334b9598cd26e6291adc53a7aa1a6a5b95513b515254d1225aa6a5c96f3d93a62cf8184aa7cb10afa68912dec64a85b8fab1355663d9124c8ab1fb4f2666acd26656e863de6e4ce0644a6a97c74a3a8253aa25793552444d9cad5449aabe9b2709396e9966973316394d26d5b2dc6197227d5e568b7a7a59d8d6b14f67a693d67c9c27cc36acc6430f17228f433f59e5b9491373187864962b30ad5869a0b7b1c3e7b2105ad34954b6226acae4f15 (by decide +kernel))
(chk 8 4 2 3 7 17 0x014f2d5ff352cca794e4cb1d3329f2714d81a6a98847d3cb92d4972bcb315e4db3e569d82cdee5393f3d50d4f33caf95e4f857efe8f102af27d6667cac7bcd64e12d545ee2a58e93cac93a47357f8c72d427d525a93b03176579595acd65f1d1fe3de56a1a8e998c34ce5e9384594ea3aaaff4bd2724eb34e82467d509324ea3aaf2ecab0c393acdaa09b7b9454bdfe9395f1d5692b48c2360a0c72b5553d8eb3caf1eeb35a891a632716e93bfd9b210af1865aa82b34c54f23a7ea5acf9386a96a9731c5799e96c9e5f0b12b4d4a957825daa64a3a7e98aaf4b457ab42bd425c89aa1cb7628af56a7c6791e57aa64e49c43a9653a4e9f27a4c53d0a9468a3b4cafaea64b59d94e2b46194e9f554b593c85fe4d54320a96c9d8e2bc62ab699a7c33d334593e56c852b15e96b1e5f15 (by decide +kernel))))
(br 128 (br 89 (br 77 
(chk 6 3 2 2 4 12 0x06f26490a92495412f6068e9414151d5192eb72d4ab8c3354bd24a8d8d52b90a4a90e8b28e6e11d9ba2d6ecf04963acf2d541918a4c8d378d852a8b2522e5619a90c963ef7 (by decide +kernel))
(chk 9 3 3 3 6 17 0x13f55c9925491a1ca0a6a4aa5c9897a8ea9c8e8bd2e4a11aa51a9487262354998ea270a4e4fd2e499b092356c5c8a857a3687246a2d1d3726a5a9332717a9a932f724e8ecf4a61394f59b571ed3507b2959249e0a2e4a54c66a6ac943f54a3ea649bc751223648d1bab99c8dcdc1ee865482f55e52c766af714550e3a4148f27d0b4d48aa6a99b58b4c14afaa31d4d64b279586aa84a91aa9927ea3a3e9b93751e3626b1d95c94ee4ac17b2795a3691a3aaf1fa5ec0ca323b3722d4ecf2429892b8a8d50439fdaa4791257e56cd2e4a09aa2732b2259aaf8b93f13f9895e95c5e161336b45d255044aca58bb34a0a4b2d22a41ab64e1ee4492150d6b5392349c7ba4e82cae4a2248f28e2ea524244946d52820a52acfe5f49d1722e562832744b342568b9123d9e4a352891a959aaf07f55a6e0c67f2bc8f49d2552845c6f9f95f213dd32ad8eb1c4557a8293a62829a432522c8ea4e4fc5c8291648a243f92e8f91ead668cd0226826f22e7e90c145047745d0a48af57223cf728c8e95117c893dd0340a4256c949388d9ee51d8d278ea17170a1cfd374ee3a7ba168b2427b916a75283348921683052648ba0a96a950eb702971d95a16c79b81127f6794959d5f4b2ac9a97a4e89fb395f0b23a9692d6793a334909eca3c2d5f2b9381ecf266d2c159a5c9e562923c9fd219b90ecf2de3629653a365ba24970bfcdd1293dbc4388db35123ba3ca588ecdd318d92e93a7c10e93d0e96ada36af15e4f831e967f2bc9722d1b66cae2e49c928c59a97a49e3b171394b5314f69622ea39fd56414c540ca54851d9bc6deec3 (by decide +kernel)))
(br 83 (br 143 
(chk 7 3 2 2 5 16 0x011b8aaf490c141315194a9b81c7499a5e48e72988d55064a4c6062625cbf47fa6258e5ea8a343151a791fa5ca8e6a07d25c8d4d94aa0cc57a22a38cd5171e42a2bd38a8e3a28b35829314e53525e81d14ad15f4390aec26a9b98a461568d5c8b72ee3ad324682895649728ecac18d8f27d3620a97a42bd8da068e83c92aaf40c57aa327172d347656cf (by decide +kernel))
(chk 9 4 2 3 6 19 0x05ba2cc750c29667cd4c741463d0dfe98c8ca18a1c8c9d9a9ef1d14b2ec5d99e2bd4d63d3e2a928c733c639e4679c4f7152638f3432763aa4cbc5584758e5e93a2c6c723a3babca53dc9d3dd2cab9a8c7a1c9c0f6a5618b1cbd8e2474b679365d825d8f2fa1c0c8a82ac8b2e69659cc52f5462952b159a852cd6722ac1e5a657c564e52c10d766f9796340c40dee4aa3a5eaacb1a0669aee62534fd1726395e1ad773549493b3731918b497293d2ca5aac55adc102790be6ba5b0c6393a56c74619172f0ad4551da5abc4d4a525d2357a3a97aee8717186938ff6288b2de627b82de4f151872f282bea9a34e3b310d3a4ce5258b8a5c742f50a4c54a4a96a9ca4acf3de071b0f78bade5151d49cf726d5e48c91aec9b9784f51d93d2c9b67c843551d53e2e7f99e08b67c14518fe7b8f7638c73fd1669c74095b4a9ac752c5e965ac22e425bc75034d8c3067c7525af9a72124a5bc0c34cb58ec5e3737095579365ca3a0c58ba421566b50c7907997bf5374d5218ea940f2fd5281ace72f23af75e8a990ae414b458b81154a798ea428a92134d2aaf15a4755ea8c9c6a89cc8d27828a6a42a52b4b5aa490c9e3aff6384bd3763a4f1d45c63c544847ba6a4e4c5fa2962a40d8a7914d90a368aa4e1e54231e4b056182a6366717a54abc9734c0f6afa5a3669a2c638972d52181a4e22e36699ac17a63579222f53622d4a95085454a69864c95e63c754a4a9e59f2b (by decide +kernel)))
(br 77 
(chk 7 3 3 2 5 12 0x025c9f31427e9721e66b922c53d3f47e3a13598a4b1f6288d1054baf572f705cc152125ca38fabc1df3e9092e13f570bd4b90e173574fc7c8b7faec4de428a98a8d869c854f206c550deec308b264d63363e5192323a8fcfdee4dc9f47d250bd8fab6421fa92a825e856bde3b1f81adc479ee4ad1d4543b9ee4690e8548450d31a7a4690add1608554a42a5334954d64acf (by decide +kernel))
(br 143 
(chk 7 4 2 2 5 15 0x0475fe122954755ebd4942673545dfe1413ea4b1545d2357b1446851a2e90abc283054bbdd7ab90ff2be2e33424aa5a2abcee112ff09aa3a579dd154851a2be0a9f0873b91d7fa95721aa47a54bd22e4391eff56aec8ea2a82a425284fe9f1d48437c15155e9212429f2828eaa490a2abd5688314a8108b9dd467baf498a4b0362adc5a89ac152f5491d4d4b525e06908af09740d06b59591523d7acf (by decide +kernel))
(chk 9 4 3 2 6 16 0x0a909f95eb92b57aff27f2718a4ce7e8e84956b8ea934b93b1c638a567c0cf70a244a724b8294bd458c643a3a93ab422d4a43ae58e475155b8bd127a7b149761c5c82852a62c52b51d8bc2c23aff5e8ff628975c82a63b3f037b14ad5ea072709325d9a1fea341c5c4f845a771d4b52556943215b890a0ab948c284a9a793e498b72655b1d23b27051ab59a2f57217ab99a852d7a4f96eb2d3c891fa4f9a6939525bab63a3f5174b452a0b1d22e168f6395b18f1d1171722f0b22e63a0645d1d4f51b5ea3c21e2e1fe6d0cd4962e8da951ec56184f9872127e9d9167b9a71d42c4f452d31a7a4b3f5763a8da3d9f370b927dee2b4a13144092b175790b4c48a9fa96c9ccd1278bbfc54a165591d20c8f1aa9f6683f8df1d42c8ea2a4a92f3da168f5283c9a63dc742963a8aa168f0f74f9925ea0d5e4b51d4552113e8e932839383ba4e9094554c75fead08f829fa26b1d0858ea6b0525f0b2672127ea784596d1f155e88b25d0b0de4ba2a85a3a8f52ae58e52c20aa534d1e41b1c4f52149d2e6388f8dbfc66823906a54d5150cd20d4aaf8b85365a98c6dfec56188323d37052a4e9f2b2af8e91da288f2562a52d379ad3c8584fa360a12f1d4d48349d1b5288349e2ac320a46a6a8592e528a94d48ecdd0b47ad40d31d528694782a5795451f1d939a69ac959f2b (by decide +kernel))))))
(chk 8 5 3 3 5 16 0x1412a36719a2e9aa988e2874ec3390e5c8cd5248597a27c6f42e7f4f3e887a0a88acc9d99b3527af992abc4d93143bfc9789aa464454192a5acd2e52fa783b2cd0e33485a6a88a4aa548c5b672f91254459a5c9224aacc4548955a3d2f5791540d337fc5c48d0f1e46490e56a9662235055c93113e5ea633525282c0c51c5dfea7097a7e6613f339aa0624e5c94b0513599c45ee2770542c2567e91a2b415793529305505111059aabe4a0d2ff2e4859ee838b89f4c482a232b17298c5c11f3149cad5291a82c0d4ed322a9894a4d9ee8582ad7298907339f8a321e26dee3263651c94a742d6649492a66a516182a66585295ab341373d87a1692cc5f24c491cdcbb51d4320b6b0abc8e6249e0b3320aa2ad45164694c960628298a4a96b343ba8c335254b4ee53aec33424ce5faa0a621265b0b24a96bde2eb7 (by decide +kernel))))))))))
(br 107 (br 91 (br 124 (br 129 
(chk 8 4 3 3 6 18 0x0a722c44d3150d27b2a24d13f4214cd0872650a66a831f9889990a53550909173d318469424ecf6521428fbf47198899c851149e9a226bb8bb1447d2949e9223f832ba9949d2998a943f51256866a1499a3e989439490aadaa8ad47c94a2f3114b26ca3a1b454b1d0a1344bf94a7e938539ec29e86bb2429926c1335168d044ca82cb8fc144748123a9945d421ec9b06f30e964da465352738c153a01fd62bb26ebe22c5b26cc9a593f3f0990919ed8d96132b1d7d762449d27d371f49c23ecbafcdc2448ba583791e6d5dc5c2463e9f93e98a3b2307f1139fa6e8bd2d168fafd5a41d2147c9f9fca32fc40cf49b21427c6f459364788f144f245d0aad0f622729415169192147d0548d369d628fd1438288b8eb450727499a7e91a8644d211e5374588b44d66ad28647a3e4fa6d4b25 (by decide +kernel))
(br 137 
(chk 9 4 3 2 5 18 0x0449933d4c525264c092298b44559528ba84284b3941157671fd32d122e0a27f3350450c148b8aa34344cb2ae1e928ab4bc1c5964bd0a90a524cd214a52f8ac3c21c714e64a4490b3f458435331d4c49111e3b92733504244fe558f64991609123c6649994339bcab4393190c940a28b94956468d12a48d051328d68b43a43155d8d11225d91f2524d5ead091569122cca322c1fd5a51916632644cd1651aac86c5d0a116489473949ca0a524a532d18295ecd1328b9175d95621ca97e87ea2e8eb4c8e91a7eaed424a52f4dc359564dd2f578b345c748523b1508b8e95f25688cd4842250e22f218ea2a1168792aec87916b356a9432e1e9986d1e44991e68ab4478c2338f24e5115395a8d252828fd8b91aa110e4188d44a95760ab52a248f11744a4c8d5785d09e45cba31a24a5142852354615687a4cb28ba792146f05195f0d8b9214cd1121b1755a0a891334fc8741dfa8aa422873392a9445e5e888872ad119ea0a8aa3516c501dd1f0d20a8969810b173ba0a89315464987755d1f5980e38592b4ca3102838ca448829fd66c329cf6296af112414853ba8c929fed35589fb34fd434112ab1c51798a4294a5ec518aa515a97854b4c47d7d4752cab99c94b0c15169d (by decide +kernel))
(chk 8 5 3 2 5 16 0x00a697f0d2ce4a9082c916a8c362e50a7482a3492a944f5214590647d170fd52a1a92a0d761214a55a6698a8b65845d0a4694a50bf4cb69ccca889ea4aaf5d868a824b4a99292d4950d8baec4b54a4eace9624b4b14b05698a7aecd3998112d32b4d75b3164f230c549e474311d98a2a2aa8aa14a5b14a511d4bd29569174bd8a8a88752aec555155698a66b2e66344286ab8fa6265b14566864f60e97a730510a6894a25ea598c7427ea75694a629a31529eada9299aae97a7f0d91c3c2628fab4c3999a632ccd28cfd34d0a1a651a2ea1a5e8fc74508a756bf54a26233aec30e0e87cf58a266bb32e2aff (by decide +kernel))))
(br 127 (br 129 
(chk 8 3 2 3 7 18 0x0f5143a597614f3f525438d8cf13d5acfd434ee332913f09322eda65a96f55568627ef59e8a30cf58c66731d1eb21286949293f6d202760a5acf63b399fc4c948a32fd438da1ea08b397f4d8ba422e4b6ad49929cabc4ca894d87a2649acf4b1464d94e659575455da596fb5d0c8d977172273f8e8c928d214f58a2374d44ca88998da7e276271d27e9dca5fb31027693394fd4114d506929da73297aa3a314549622a5964194ef55067a09d4a5469ea96f52ae9eaa2a5c76632327e5883f69aa7529190f53f6969da94cb94a4245d413f5219883fa9c8298c8310553a6d3b91cdc4591d4d93da8a6ea193f21c2d67ec766223b31524d15554a8b89ccc26e869ca6e998949a24ca3b3d2528ece533678a59365ae7265c7529506621858ece6471f (by decide +kernel))
(br 104 
(chk 8 4 2 2 5 15 0x00c6914853f3d88fc14ad2873d3f68220a9e9cd1a11a39c053d8e8a19cc5a9fa66ccc8d45c6c4c5ea4849e94256a2b234bd3394854ce69488d91bd5324045696a8099a8fccc6695a4cc8e3a25e419364c91a4bd1b9e93f8ec8e0abb11b7a9fa8a929215210859fa87234de0a2ec45e0b1b4ce3a4744590b210a722e37052426b1fd4ac31167e84e4e290a2d561169eca4fd11722e7297c74992829f94143a529e917055d89faecc7aac8ea527123b218dc4c46d1f7a835c6d4147c8dbf51744d1a2355a8a88fa6e752363a4bd210b9a692156c5454845e727f89a5e63d171d528891230ba3a8f91f42a429924683a3e89a960ad3 (by decide +kernel))
(chk 9 3 3 2 5 17 0x0080a2e5e899290c64c957138ea9444d72508a155912fd08eb4c8745932ad17661a26157138ead434d1b9e9294bd0ef514e24deab102ecfd6a569a626444898c6d2f80ad49d2365d9a6ad8ea5a13f8da6e52a5f1d09d3895a4cca5ea132529ac9987f8db0c7b20c9326c2d9eacb15a9898699a2a52b4d3e1969b972808ad2245aa667a8cb345c95a9c85fd6e366982b55f9e9733f1329ccc45c95aa58985594b1b44d374be031d13199a262025d8cb3334d1352894a3ad32accb20f134455b151294eda60bf4c9574f2b7298dbd47a8a3294a712fa7a7f0129e83adab98d8f5274b99da6f0545c845091580a3a08935cb4a77a8f548e862871d315159894b0bf4752d3f516a5ccc82a3a0b1a4aa2a6cfdea48e0e2b71d4566296c6d86454f50f5316828ca044ce3a7a975486631b55835b152615b493149492d51a4258916a0bd519242a0a730147c9fa031d115a498a4552d8fa028eccc20d47315d84093e9ba3ea515a27e3e80a6315202296331d0a0a3a8fa760252c15a6153505fa948a1a2ca5dd63aa5272b53148e91696c162717 (by decide +kernel))))
(br 136 
(chk 9 4 3 4 6 17 0x01ec22d229191a24f815a94b33086b34a59990d4856391aec24b3b2473386b2cb320a9280b32145a2ead43666d32ca44a0e4943367e99a2e42574c34ec45ccc24d3329c8d45933495a61a63dc6c8b61824c8d3a932ad1164c94ecd08941956b508940b15773f0ab2ba928eebb30e7e1573f96a4f23868234454dd4a62bf45ca4f0512d334ad2ae7e93c9415a559a66d9f89fd6e5a99a730d8b886912a92e428d419391650636cd0d392a2e10d92cfc7f215168dab4186fd4757241d255690751e32a559c4c8aa4a30d7e5891b48d2559854c7c8b3146299a4cc96428bc3c43489549722772510a4952245c34929c44588553ae41b64a82a659a276b9465232ea82c35074688b29c44d3f26e66a09d45da764f93d26d334ee0e49c4fcecf624d3f26c9f598991ec3da6c9f91c942875f92a3a34c8f4de269e88e93f3b46d7f555692527f1d08f8d84541d164fd370d0864d85d9173f4e5332473726e1a4349db3426e7f1d1ee4a7108bc093644c9b8ea0a8924a469254f59a2329eb35132fe3aad5a88d9165d9370d24eaf9ed1722e569192b4895d93e44e760869b523250f6cd224bf4dcfc4693b4f85fa43254d947070a8ccd9a2249182a2e45e4a51c8d8a13b8ed54429369da9a26ca78ec644e6264d94682a42c513357676116ad20d763153708166a0b0f16a8f4849f4dc954b03 (by decide +kernel))
(br 139 (br 137 
(chk 7 3 2 3 5 14 0x02745da0297c752d05cb4c772848f20d4a22d66fd0bb24a9d8ec3422c28e72b58690121a56a06b58e8899685797e8ea8c56b4d2740c8b92b245064a17f252b6b94063a6051a56e5e14a91d2d5e20eaf0b3c09631f518545479fa772548c23e6ba59169dcb44748d274b19fce52f69897cfd0724644de496a3e4fe5e4bd4a58a1d764951f818a5c952f4e5412ae4f05 (by decide +kernel))
(chk 9 5 3 2 5 18 0x0324a54a44095250a34066468d74b82d04b10753269e9f06951d9ea08a393d3ebf0b52969a948a13d5622928d23c3451a9da869cc8e0a97a82bb0c94a4294a12b4fe1fd468aac4274a58295b410fe9f8dacc930bf4597608521d1d3331f3f21e3691b0c13a99a5ec97e8589869d2728d0b14e85ccb51a2e65f4b25b23828d10feb922c45b0d4a4953156b4c33ca7a186794f432634139a6621ca91dc86a4acf41646484cd4bcb1125ad94356d2591a5f055d93b4e4ad504a0aac4950da68ad64a5220a52db498ae452cdc828cb251313c99a7aa9e3a2723349d92c14a54c4ada0829e0af52e448c34ad58c6d66499255350d2627aa1abb08723c8b1d9055451da193114e9d092d2cfea559c6c9308386a3298ccd870f16261a6e458a3a765dd366229aa1aa2bb0a59ba82a1d2e52129b6d0e421873f50c336de5fcc5218d827d5ab333cc3162668a0db696b1898adb4d9baa6a1c6c8d8b36186694a5ad34a5ca59e8b1425a9623349d09f5999f6f64cec4869a5699abb9285054b4fdea234c38cca51f4dc4e5375265219a5d4fc8d98707294bba0c95fa028d4a5a9633bb694eb9d3458ce49c97699b0c5a8897a94e2322daf546676539728b46cbb67d0c3d4b68b6a2e869cb3e7615367dce365dcc49d851bd4cd126548f24cab566139b3d2d5361859d53a8adf4b15dc888bb7a733b67856ac4cd5dc9433c9f599771f8e9212db1d09f5985094a40932bb22c9f9f9672ce82294b39b93750459ad652d0c8d916cf286bba8a472513f59a464fd415dc7e0b03 (by decide +kernel)))
(br 130 (br 129 
(chk 9 3 2 2 5 24 0x010f9e8f54f486c3e771d14649a1a4f53b3da87272772113d26e864ed4357e4f2519630e36a0cdc899474f56b5cd43151868a1dad5f9ec7672186509622c5764d93f5f14e13ba320ca78ea8616b3d2fd636b16220edf3b14e488b53d5421b47129cb9204774e8835bca19d9364f9ee4a5052557e6e047a0d733da876b2722aa3da4e4b3b93853c6d4352457d36284a1a749b2eca78e8b5589434ecf7254de533f113af86893725486869d8f543489cec7a93a05b22cca7aa74a12649faf84f53a539424cc76d613b651ecb12849f9d93725089c96965cc7fb5a769ec6c15f459872529d3b299f87f0434894eb0cd11bcfe49daca6a824c9a33b938b9050525c19fd96435375f4ee6e49ca6a369ba863448baf9fc9391d9ca525de373f2369fa3acca4a6e8784de36a1a76420be838e9491379cb14a4ae49fa36d18983f94e9c906a6d2c475ea68aa229edf3f237272bf370b13fcec7aa76bb26c9f92a945a88392a6e4d892a824ca74509a24c912a52869b88965937775983da1a4e9124ca8229487a6541225776b27c9b9fc7c51e3a90829d3acb9388dce465a7e3dc9e1a0a72d4f658ca42d55d275633d11a93a7b1d8f9432531f49c2c70f546869ca7e8d93f50e4eb113f4e6864e543afc764acf1859ca522b246e933f8694752c2cf5153cfc9fc6c9f96b612beaea1e2965d936a720d5d9f84dcfd3ef52e67a57d5758c8d8f64193619d3d5daa33f928cb0fe9dd7ca74fc9fa6e6e2a223b895467e26c9f9bc963f23 (by decide +kernel))
(chk 9 4 4 4 6 18 0x049c9fa4e46b4457e4b0d1161bc8b07b59903474ec8422e1a2949390cbc4354669a824b42965ab5d048d6884863e5fa8d3e5343f94a5fa2c96b440991b50da3de64ab127ca3a43415988d43422ca12c49f20acc9b9f9871b0b19088ba39869fd0c2bc8b86853c8b86a8c4c9165f85fd1c68c7e92b30833f8dcec264cb869a62760f2529474b46e932549d6621b5b6197628c4ed3e67c6caf0879691a42b4c8f95e97aeda32325e8e97230d1d50e369d9434748d4bc46d258e91a2352f5dc8c46a869e8214bb92cfe463fb0da214d52d3b27aa494ebb4952fbd85393292aee7f2322c3f94e4fe46c324e1a08b90a3b5f2c66884f467a794a7f61c6c4c89fa42869fd1f23ad1266373b08f9ed0d37893a3a9d2e491122b124aa553885294916887aa14910b6a550c0a30d1c489404f54e94a7f26d8647d332359c3c5193a19a9934c9d3b8934b49d458bb0d397d74699265dc941129d45b0e7e494559a6619465d9de460da44a6441986a1316a712f5da4c9699a46a1aa328293a4a96aac24ca14b489236924752fb3de4449022056a429324756724ca3469c412245a35325a9422ec8b34d562d48d51a1c47e5a34d1aa50fe4991b4554691cdda229c1767e9cb0d41474214fd49682589860f27f29c6f1dc8b878b09334107b284b9c0c94b114e22c7bafa46c39f939265611327711b22ccabf2261a9d0a724e1e8d83ba0eb084ec744fb3cfd1652d2751962cd23e618891dc8b8794149499236c31495ca2d019f88910f1fd9a4fe5a7b236c30893f9171d68a956713 (by decide +kernel)))
(br 103 
(chk 8 4 3 2 5 17 0x02431b4cc8db4432cbb8688dc956615ef5435a3231a23ca1a1a35b2cc98ccd3750c869a3258d899ac4116f5a1c8596475150a72648d558995d93192c3422b5d5384db3499274a527f1d92acc2b69ec84798ea2a92b46460a15299ab34842ad4a46b46530f162519315f8688aa50db53b9e822d3f5aa4b190f65dc7c68c85ea11f9294e4cbd59a29447e4af57e8a324c929a25a9ec2d899345262a4d1518b53dcecb6a029e8a34188559d5f2fe867ea722fe4a27f4d4ed334c453cf5431ea51ce4b296a4f454db57e87c96968b1064ce8e9f8418f65ad0d398f9621633f47d3b92aec2d49d2e8f558b2cb9a8624acd2c450d3b45afca59773d9fa8f1b8e892939344145ea5199ab3c9696b30d14955759c6c4a56a2c5ea529018e850a0ca392aec1669d86963275297a84e9a4b123f1d92b2e4703 (by decide +kernel))
(chk 9 4 3 4 6 16 0x02a449d336598669c3466acc4d9252655665892aacee14ec32ad521331f122a759c3c15a87c961a59c4c98a52aea3e2775f43d332673f47e1a23f313d429cf63c93e58ab499a3e26d4dafa524cb345690627e673b92c0c1fc9329d6607b55c8d332249312556ace1a46d2343642494a70ad59956a92d4af8899995e045a26833d87c844ca7628c894e56a08b5696b3109356ce64b0d89886cfd311338093326662851124fe6243d5f898994ec9b80ad422ce24296251bd498a725ac7c24e7e21494ab44d85699b3f45d7c17ead2a5132c4cd9fced6613e63274f7252624fe4a8fc8e064852f0d19fbf492871224bf4c83691291a647b2cd3b0d1ea5c8b52748b29418e36528bb44cfd5222c2664fa6abf3f1313294e891ec419363d91323868f52264a6424da95a214f50c89a9444d4b298dd4c3f9372359c3ca6a62536664653d0b3a593644a36bf09329c8d9fc8f1ee4a5cac42bf254e6965da67139f8fd4e51b29b3326234d5f89cfe8e27f734956793887cc432c9b4ccf5670f3251633f91c0d871d (by decide +kernel))))))))
(br 103 (br 126 (br 125 
(chk 7 5 2 1 4 15 0x02e54d96a328aa4aa51ea2c69b9eb892aca74a8f553d519793e4046b61cd422cbb1fe6abf21a8a89924ca19269ccbd5e4d55641b249e8ab2a5724e42ad0ab92453d668429363dddc436aa9acbc9f4aa3225f194d49552c444e843a9e060fa9d4d552177314446f0594d5768d2752a21ca594e4dcbc97a554b29 (by decide +kernel))
(chk 9 5 3 4 7 20 0x01531d0838f973170aca5288a54f545c3c254672a50f7ca530704d5ea3ba5497ae5198ba948784ca55a286888a5487abe2e5284450a53254ff09aa7a73a991a8ea669d84c66a954749d7fb444d64b17435562fd3b4a4ff435464f809153e4b539ea5b4912a5297f2926494c5c688a9c94f69b93f07bb1d4ca594a229da2e1324e953253463b0f59c6c8e8bf4f4a37aa2213aab22cbb28653936a9222b90a997a961e1293e5528b2eca32960e13f98a4b1d4a51102cc9fa4a760f0517298a1a7fcd4829469aa5e4fa9636c327612992a66a97ca0a13b052550d3e488a4aa987851a1e8daa5fecb2364651d21ca34e842a8c88a1d52828329394a4faa34154a24a8fa2e152a38ea22851329e9f224a3e9ec1c8fa38a644a4f91c8fe8151a7406538903254ec147c94e82a224990245d251f53ecd14621c47472a3414fa4645767682c951f4d44d4a98ecc4ca2031d4450544a949491f53c839532545df227e0a8893252a556622e9ecd4276aa46a6a9294b1d11d59830cba459269d29c9f29ea592c148694b115c8b92651d1534a844a6acd1064692e88a54ce82a944a8956885d52a8c99832a54438df3345aa51b5d850d358b9f3254353d445194c445d469f9522652b2902da92a2e66a355d438e9257c899c95012e66a13a51acca994887ca52b4b0aacc5258e8a193f2582a2245c9923ea1c966a10e9d09d92a665222c9f4ac6c1331f46d46999293e51154aed7f03 (by decide +kernel)))
(br 136 
(chk 9 5 2 3 5 20 0x12d2569195d81ac44ad1b5994e9a8429f5633d0f69aa4eb90959667d0997b9f63da6d62103a7a7f611c51710a389211c48723d3221cab25d03459a45f9965da46819543292ea713721d7e4b9f55241c4ca4b0348d3345ca7938549566a23c851ecb307f7dcd43ec9c3490e498eaa95cc3441e568da4715155a6a0a0f754a76819f454ae449cba50d3b2190a2c493a045f88b7b9468baa4fa04fa3cba90aa5734d928205624ca54b92575112b215720fa277815cd0d611735192aa4899e91b4952b07bcfd3b2769fd7eb2ae855996519d64a2668fd8ea29e8750ea5194f6120e9da6e959c43dcd2b92269aa911b4fe065793346def27868959753d5548912f7da061b5870d27a2e93e4aae66a3fc2a67a4f6072b13327ab998e365993b4fd334f489162acc9caaa7b3581c3432cab99a468796950c2baa197676bf4f60695c963ab516681a3a0a7c0cf7a6ddc45ebb2f0a381d9481a551d928bb43c9493f92895a545894725a1c0c518bba1c8c5c95e4992afb3f8fb14f0317ea30a381acc3248181855afdf643e5695038aac932bc47ac4a77d8b328cb129e070d01cc82459223f946c90f920a0481a652b3d08695e7545a06215664f92ab99a93524d2d11724d662a265539570d087cad665195725938fb1f48b17636a64a31023aa363d94e518af2ed323ec7d264a758c345d95e4ce1e7b87b4bcb17dc9536cd1167d9764993628c51c0c9f4881d4e2919a83dcbcbf3dc3dd2f3aa3c1f6c28fa6aa30834dcfab124e9da7b2506d4f50d3eb341d5123d8ff40d461d51e23d620fa38c0d3f1d5ac64879ee3dc99599f65d946179ae9fca981881a8cbb22aab4a88abecc320b030a922d3546cfba692b8ea15724749b3348b8fa494838192f4da8e32a5 (by decide +kernel))
(br 101 (br 130 
(chk 8 3 3 2 6 17 0x03dc9a9fe7b8ab2e64a53a4c87b0c5745c93b2587a5a8facc5085666e96a4b0d53ea254c1c50f86b0c2a9732527e6b1b05da6c974d656a8896d4430ca7af8b530c959ac3e1a1124acd5664fc8c495661732f4ae4213b21136b29864865eb5d8c256b2abe7b0631e4bac35992b591ea4adb48d474f98790f24d237fd0c1950748ca78684953aa6d0e4225454cf6b31eeab23c9716655a4ca721ec39592530d3f2728690a6a1464a93f3d4d4a791a5229c11e7ba19619ead64e2bb3d48d1d27c4e53d4756a4f6ba2427ba7ad743252aead6a7cd44d586a3ad7279592316b9acac28f2b0f640cf56a4f52b61c9e1a2528ea4e58a9c598949c53a8d91b93ad63e0a1b6954f528c9f2e4a7853f0b2b9a9535ad77474a3a19fc4aebe478f55194e4fc9e4b03 (by decide +kernel))
(chk 9 4 3 4 5 18 0x04c61f354ac2766b03464285494ec3e9436d4c552285319a81433d40db63329027ab32c607274b52b26e460b34d5924e89a98c9b275632387828e93ca606879fe9d4bc16d4e91a58ca606b58c8993fc1e49526d3a969feb12869389d26e0e96ca642f521e41e56908752c52f12a45a5321057a56472b2cd6b151764d9ea27aa4a7692c3ca340d334b4a696559e4b5116a53a6727173195884e92a4bc3ca340c3cccd2d14d4f56a20e6727648c3495332745652a4ec3c46e6e5da66fb9ac341532583a1e14f6b1ee5dc96562c5359990f7dbe41369291e11a635ac6c5aa6a92cac30cb14e96a1267722d1f33869330be8f147554944a55554a8650e9e938a34e94750d3529f334ad1626a8f4cd2912f2b49c54c65257bad451c93a4a4bbdd6a16aa1ccc5ac9d25167234e84e90ab327d62f58188c91259ad413ab1918b39d9262ed5599c34f913b03155c397250854ad493868b508b4e97659a64598b2b124deb2187845ad62a11f4dd19519ee958252a98da32f781850912a990ad42d4a728cb181bd5ff1d (by decide +kernel)))
(br 131 
(chk 9 3 3 3 6 25 0x00b130c7f519332d1394b56299c3481c9459a665d9861467d2548f1fcbbbd82776d92a634d5a93a2ccaf24cbb22c324958da8d3386aa423490a5f4d2024ab24524b9a6ac62a9cd0c81c6449e424049b2cc98a7a90d0c4c53b59c9dea8c8b32eca926c2b2abd25464c92746506215663d5365c8a8a4f594aac443ebe57a6616b1b93b261a45cc3344a9165166c986a2e54858aecc32ce56999683dd6b4d21a5da569b14f5890d59c14a6b2ec995a90d4dd8e9b51050d35631992c8c59a562574d4ecb594da98a3589876d2bf31295524f54d117b6ac4a58c89328c0958fa92a8a354381a66bb2bc8b0af295764991699cac5194399c5c6196d9ec84b31394ce5690a6c9dab6a6c9dea24a5ac6c46cb328c8b5aa6692c0c2cd0348e4a99caca789b7ac848cc5d9a4848cc5c91826536fb30d33909669da4e8bbd65a0b5a694a97b445898616a529634da1c5d21054ad4a5a69372b11ba186252b6d95a362b29091a2ebb28d217a921254a99685194d5aa6652e871713d99c862aff26259851a54852ce7a24a87acc4aec62561efb28cc30c3a8a4e51cce1af92862fc8d2d48b8692d2fd438b9434b5a20fa37a6d2750c96a729ea4625252ad4d145e8653d2350d3627292c364f1b0b53d96b344e24f55f48ca54d89ec964f2b59846a8c9b2cc9ca7a48536484d145e8693c6c4984696a52c3d172b6194322e8d26c2bd1a9294b3d51f2b22e8688768c8d7705 (by decide +kernel))
(br 81 
(chk 9 4 3 3 5 23 0x02d539013eb11d4712351e59ad49b8685a986459370d21a52b449bc854312aa4a869093652c945296286cd60a4d54394c6c8e9212cd39136b19568ec960b232969d8bb919161a24c5194f53545ad43451f1f6daa514abb8e8bb868f5828a18a8afd39a99394f9529ac5d5f3e47b05894a83b785ab2a4c967353244fac4a926a54a94d18e9f294ced1f05493aa5344ba8289cc65512323eaa25089adbd3b4f23a489f3438ba3f4b0a945cf79dc8c20499669353e5054a9521754abb9289e816d526694a9adcd4b98c7468a7b05020a7fa8a774f47c53eef434d697251534d557b9c344c63a4aa0a27aa49629dc9d478692745d3d9a94f92c8c66866922b12953591c64336526489f47e0a86850d27aca4a5d19b358eafe3703047c8fd2d4344a33234cd1d8b9f222c5da3af54160626b034b49b2a5150a92963a8acc427b1d5493129ea1c762f01090ad59a8ac6636ff13e4da6645882a3b011358ec36372f (by decide +kernel))
(br 151 
(chk 6 2 3 2 5 12 0x00f64397e4dcd61a8ec3c8689b3d52b2463da570d8788b8ba648f1ee2670d485290e62bca9499871748d320c386c8d29058a661b2d8dbec1339ac3486c949a90d4c52566a3a21d6a1f49b52c3d32bb (by decide +kernel))
(br 141 
(chk 9 4 2 2 5 20 0x1292951727c9b0cd7f8ff8ea1a8b8469631723a549620b2690ef1d45bfe86ab0cd399fe8ea1a82aec16cf616b1d0b538c14a54f882a7d291bc815f866a2f2517f1d435055dc0c1168ca4f032ad0d27d6a1f6733449f26a8c9057fa2d3a40d054dd4ac327a14a5397e58d362e22e5993e2475338cd427e2f276684f9c44949d13a274f7433f86894e4e9eca527c31ac66a4f50126ab29a252c9427a61e4ab1596d691c0e4eb303de4aa1254b91c66a4ae4eab13e4d5274e94a688819a24f9173d95b0e0a5345295723186ff2ce2a2ccc345c22c1fcf645a744ddee9f59824f514d56645a75861ef5945c9296a47c9d57052a481a6a12a9193e8baccfe1572354ac61a12b5593e6893d2ac9f61c141354a82c549185c9163bb0c47aae0a2e5630d4684ad3e5b1bc54a6abf0ea4691e5894e435034f8172a927ca7909ef3129e95c954ac31fe80a4223d2b2245c8ff80a4a47a95155489d2348f11a275125397f0f86925225014faac24e8bc353112786c953a21a4960680c9d3e5095224254a75629a880912b5648284b9818a787cc48bc0443cee95a032552ace3a2cd154341a4a527e4a1a5a2458a53452b4358653c141dc8b4e91a549215294e11aa12a4a57bc748283894ec38ebfd36850b398a0629c8f2ac8b26e022028b1fda2167034ae4a03dcc4e34d4f42a4714860213538b0c45aed421fe38a2d1240d671d5a92a4d48d2c4256b2a697efb192618a91fd7e9a979588bf484713dcb15ac742a5662d5862547d5dc8c9ba7e2c61e9b869250ff45c7453c34819763e912226628d49c9193348cb186a6d9a99 (by decide +kernel))
(chk 8 5 2 2 5 17 0x02cc436d2a8d8cbb4c4cd152a8a5633c0c4d95268a56f73ec2fc4ecc4cd26cd187ca426ccd919a227e80c8d0d7ba561673b0afa4e9ad5d435992361cac256b37b9626899a7b25612654a6abfa18f68b2464599a498fa52aee071d2567d9768fa4ef91a250d3530e562d4a8a6a950f54d4a13fac445976bf1169ab35f61eb6b4748fa424a96253d0d5105fd46f2cd819033364f170a98a89482ad0d6261aee2e7c852ad4133354ac7aa4d7e4fd9a4d4a95894b1d0b5cd43fc767f053e45da0a7c935b18c5a73192928ecd4a9a5847519a599b353e4b15345faee9e23ab5254cd2ba4f9276f9d9512c4f9a1c5c475051ed727c987278184ac142bf9a9533b8e9f258c0dee8f (by decide +kernel)))))))))
(br 97 (br 136 (br 82 
(chk 8 3 3 2 6 16 0x028cc727f2687c54fd23a43c3dc752d90a0a7e91797cac1571daaa0b130a6a5b6d8aa0b07256409334a4fa40c36a0e8f22a9aa8e9a0f72145c489124d4774f8f6fb4ae5a4ac814bdfa0fe3da7e95cb4bcbf48107b23e5a25697de5fa4389b140ee5d455264587b3693e1b51e4152b50c81a4247a5e4fa6c9593e8ab4cf9204484f7a694694932a9087cac5a9ee9b273e89f0db213e5351363faa436a44816292b2f240c81bdc8127ca3a69527d8ec9427c9aaa65a4085569a10cb1409f56a4ad3350c9f28c8f43c1133f81a56a1a1f4d21eab4be3a12b45eee47c4d3f2a32f12fa7ca54d2cdfb19 (by decide +kernel))
(br 90 
(chk 8 3 3 2 5 18 0x0b090744d2b43c8b9f912a929b034a41525d204fa5c9372122695883d358a40d435467b0508d3e9211172b08ba6c5d8a08b4b88b9f48b5193e691524fa357315085369723da2a13ec51542ae0a8a9664fae657350a6a53034d67b1922a8385f8fe8aaa48aa0e8b04f1ff0281518da40d1e03f8791f814d899c0ca31fc38bdd274f8b18db4d4cc9416ab29ea9a4481fd0ab92251a085236b2b0cfcb8ac3332569bd344090b210764ad2faca2f3929b25629374952329e91cccb1a9f2ba8899cfd2f27c08d42ae537439568bd3e322073f4dc5ca9f251337bcbc81cad1b45e6a25c5192e7f2364ca66bf4bc5192e8f27e4f0d09ac0d574bd3744e7a56d4f5349fa5e4fab73327e4593e4797e4dc0d1386891bdd134ac91c0e4a4fcb350c9590a4d9634d13e899fe87aae331d (by decide +kernel))
(chk 9 3 4 3 6 21 0x0489f44ad8e8787745893b2c8f46c8b4fae44bcab958da89a7a548a909ac3e7a89accba44c4f956b188b89a2b3d4692f22699a5e22f3f534b35ca161a2ca59952858cbf52504fa474d24c9095997c344993e6492f2d12b117139e8692362f8e23ea7c2da2c35a4c8ca1a7fa0e9a1123fafd2f44e2e1f5373dc7ba6efb21b1b22c8dc4d0e8512b9ea5a1fe8da1e91c84225064bbde9a94a2697b2c9597e3892e45e5e25e96bed0e8c84be7a96a1d1750626fd5483e5fa8688722c853f4e269045c5e0e1074dd4346cd24fa4717484be1f7153f5f21752e7d0bb348a93e5051f7153ea5a099a365fb6a266986a242324d969fa2a4bf44d1b8691e3dc93818f60fd34afd164f9033ea454627c811c49311911343cd25b42a1c3f5153484da32693ea8c9722692887879ee38892cfd2f16392c3c9f41646256a927e2a43d054ba454e246979fe770e6878fe4287ea6afb46d0e21c8aa4c6d20cd2a908917e6e43a1e2d8da41a2c28dee3fd0799a4e81a468da562365d9aa2e9f5c87ea5a9aa5613e7fbe50f429023dcda46c1a50af71ee91c3c814d92ea90ba969214148b2fe568ca1a4e447a573d4b62689558478f64d842cf50d45d028aa9c2450a20695b2cf75c91e9f21a7ba2687916ab28d1ac5 (by decide +kernel))))
(br 124 
(chk 9 5 3 3 6 22 0x02262627fc4c95c5d4e51a64ab24a8391d2648751e2629e0a4151d8ba844c48ecd52b5085967f1310f0745ca392887a7e8b86aa49aa4e1ed234cc8f1a214d7e4da8e4a4b52728d471629ecac4b64b3329e4fa1e51c8e0e25a94a3b652721f4b329c8728c8f28e3eafcab8984fd7f0351cd30de4793f2728d33838a1d2c3fd6d2b2ae2f2513187a1a92cd5fa1263abf491829c9fabcac8b1ecfd2849b28c8f81a2e4fd432729ea832728e272511392c3489045a73258986f2c494ace5653d0f9193f0782a7413aa1898fa1747d20686a269e9421e45f9a49b4e85faa49b3ec94ff5184587b21d4e204bf1bd5624e9c95454cbb3145d4222c98a833f45c8b9569fc9d3317e9fcad531304e976be55a2e8abfc29c455392aa84a99590d4e53d9396d4f65210a43aa4792574d29e43ca6630f7e89ea9aa9415152067fc8d332062a546999171310a49912549170f242092ae263549573d89bdc899f691a1e95c359626290a2c86a2444e624c53d92a52a1043c4e6244c18d9660e272149d234a67a55c8b3dcc891694cfd4f09f959f72714769ccd239292b4f44ae9b2748e1aa9065388fd4154251aee0ec523a8282fa84d126c0d64d9f4ff050899ee93a47613e9a24dd361f4d14fa8c0db132c49b4ea6e1f5f68f9289d0da2c23cb14894e95153d3f50e5b05839174ac1eca323ec295c4d0710720e2e8aa1e4c44ccdf071495ecba9ccae26c524a1672b8288b13149ec25b89a85faa5 (by decide +kernel))
(br 139 (br 131 
(chk 7 4 3 2 5 15 0x046c1420cf552ccc25a90a4b3f4a5165188b09345afd0d99d6d2340c252c50c554c942349362c545490241a95a64c44f94647c960627c09b491c5466b63bec3f505b182f97e9351da62fe672b0817f869cfd0e14a4f4fd3e598468b2a32c51e4a4b52c4c3a3d3f21d7e1254b50d21a65164fd2382c6c21d3221c7713e5e0a996a9a45bd4afc54fd13f33c15fe07758bd492a2ab5107053151ebb (by decide +kernel))
(br 126 
(chk 8 3 2 2 5 16 0x0a5ca52f5652d4d49aa5a4a692a1bd44bdf699ab70d0b7d2e6aada8e2fe5297c951325a9ca4b0508127ca34148b628fb1f699916a320c4750a3eafd2b4bd5223ca30fa80a5e41a56a94690f17f291465fcd52f4154210e8ea35055cc5452636408a7c6d322565d29c2e94e47bec9f9783ed33455294d5eb4914fa59357dc0450539205294d52f7dc944b527a6a5e94a671909f7dae54608ba791f032368a93f2b828504a9b0c945864b2718a5c9432d1853bccc3ba7f2f4ac2767e47c6626a516342aa208564c95294d445a9636053d05294d6965fc6e06273434ae26b3 (by decide +kernel))
(chk 9 4 3 3 5 18 0x00294bf354dd237da2698b149889ba271917681cc4d152c7448e26a7a87050c598a670d17640d0f3ed2b338c70a71f54abb27ead97f27a187da260b935d2c4d529a5bed139f9b4155f68ea1e9693a0d7038289d89a9449df715479430ab4787aa7c810fe8f7d81fd13546d34b3ee065da944fa9f231a696c5547251162ac43aa42350f352cc328fa59afc5489d59ac5ea0d191912a7096589fc8b2cc46aec2fd1291d6e0a17705112871ea98a3a7f2c44c501225054d50d45afd6a22c7d1fca75285357e0fb9aa7642f527e819f63c94a4dd4f51d5b326421665094ef55887f56d475fc940fea929a46a7ca52ac58902a77dc540a746cdd439a86893ea705461eb33fdbe4a8aa561fd5150eb70526e53d6f2964f97f0356e4a2acbf9595b1a63fafe631d13f9a97e454ab29d6253c45c1499afca8a6ab187c350a15b0506fa89ad94b4f3f9152d52526e54aa2f54fa6afb0f52994d7d862d24b91fd01474f5a78398fe45c54f54147ac768608eaa6869aa9ab7dd662ff1f61fe2a98a669b89a9feb6bf13e939625bd4f64a6a1fd7f0d518894545086d45439d2d6a4e98a8711d448c52362a454f54950226ab52761aa306d3891556d8a16b7116a6d454febf24a869434050d4ad124aeb68ac14b107aa4a63235f61170f1168191a51cdd2b56e0a1f68143d62a547c6c26b0d4c91334e4a7a88794642c3499133051464ccb489a571d27e2661ef5448fb43c9ac6d2b13527e3614f1b22d2b87bd45d93eb5256c59884c9a6959770507acb51b0fa3b9ead120546fb1330f29c4ac9645a267da3c3d5469f52a2b2f (by decide +kernel))))
(br 142 (br 126 
(chk 8 3 3 3 6 15 0x0054e37319aa7c237319aa7ea90a2b923622d1ba1897a668d98b44ad94e3d54a5c8a512e9fa9cb997a0a2e57f2b0c7274469732f2fe57190f649499c054a4fd1b5997228f3157c53e971b49d46284b913a808be9588546d2b4ccc495936970499176b4cacd7e15d5290b3f5052b82c0c68a3622cb32849323cb946d434cd2f3c94146d433460a1ec8b24cab2cc4d53f429064b91654cfea92e57f0f092d95399f842a66624c426662aaa832b4b52f0774592e566ca8ccfd52172ff51cab4ac28557196390524a9d132a9cc497455a20bf3451925ebf3f4ad6713 (by decide +kernel))
(br 101 
(chk 8 3 2 3 5 16 0x02863d636ff2470f236a684c5ea4c5171b7f82d49d4ccc61e1533189c842a5ff2b09ea5658bd51940525a68a792ea3a1ea910f5492b51e6a94a32b59885392e5193647031362574d02c49a6d9ec8e070504ad27afd353181935979314be2626689a5d4b045ccebe97cc61e26b2f8d92504d9569db3951c0c3ca5c4e470d0a9416363d52712f0548e069f04a68e93a7494a5e0640cde1624b8de4cc0e9e13a44d5249a329ad2d4349c57d3a1029d25cb13fc8e1e4facc89a5715 (by decide +kernel))
(br 146 
(chk 8 3 2 2 5 18 0x0ab1633f29cb30a53dcb1a6c0c276d65f9630d0bf55c4c2749b86c1448d339a863c8e0a8d82ced71b4bc9b8689ac8cd322c771ea5e5013454a9884da949d1c436a9ca99196a7f0a94d67e5f1ea5a94249d669f1364992746d665ac9b2d662bf8180da25988e2f51f4a509b9191649acc28536c7116598790f2a52d5365fc0c1ec7d5f9370d2629194e3d8fe52b461e1c497c34818fe69881cacfa50a94206b4a66bf38942b589a64344da528d1296362969f2e42d4b9a5d7c4ae7a9f9ec4aebe57d4d27562a54c60613b0d31e268f21a434d148d2f89826d1349d4b5f2fc0ef4f2a4fe4fc8e06a3 (by decide +kernel))
(chk 9 3 2 3 5 18 0x053e429aa86919319bbfd0d0f5a693a988a591a4f032064654a82a1a68c4c3d6ba1a699dee429a8a750c9a8998e2d34fd4bad94ef526a55d3352e47011a7374c84eb4468cfe261439f853a958eff95854a65398684bc350118e8ca7a4fa6b2326a15323989359ea0a4d4c726e022249786a65ee29d3350d3718e6894b1387cbc3d536a594a89a1e132a189987bd44d94e7faa4b34dc0b59e912ff265526891f139f89903f529eaff26f0f21ea794a2b6ff808ff98a6f6d07d7a93a3d53151b4c9ba6343132bda861a24caa4d352c4e422a33914f3d26c4ca9aa094b012ae9f8d35469f311feab8b3a3869ce4b59fc4d278182fd162c4bfa88b6d2cb12fc89a5e5897e85548a3e0d53a1bfc2a2ff2ce8e0cd871474fb4cb59f8a8a9cb94169e29e4e5fc0e563dcbf4bd0f1394dedaa8a5e93a566484f66e9c95653aa2f727c8fada2420a8f5c9765494e4f9561ec995892f4dd034dcfc43c9f55a5e28c4fed6a7d44ea54d374bc5d4c8d364cc49384e93e4118d02589362a32726d3f4dc8b43d32b31763793e13ea8c167e1635187a6eadc8e1a0b353ab69913faaab70d1535fa5e3065fd5d595452f7b816b954c899a0bfeb7310ff7a966a3d0c169cacbdfe59a2b2b0b8a7f0fb5a46ada8e8acde6b1b (by decide +kernel)))))
(br 127 
(chk 9 4 3 3 6 19 0x01460bf074fb2440d9651a0f2918e1970f1034ae9a40eca4ec6e621a2123c5cf531818b195c6cc794834cc58399697d0432c45a8d3a34cc52a67b299094923ca32c4cb20663a7f298cbd4958274c597c654611b3122d0f1eb2120694881a758b23658c50d14ea9a10a4794f4d24494a758a811565f85d2fe622aca728c8f2fd3a991ea132a9314a77b899aa6a5a86f551a34b109d518a4a8d5b0bef729cb12b653c85eaa58d91948451a43295acd417663c06464f6269589c98e9bc8d13519394a423c999eb4521246448a7c38a5274892c6933508d9ea429cc0468c4c2d516509416286899cbf9acae3626a55c6c8d91b27d5b24e569bd34538ee1e53f23658a708f529425593553a471ba191b29a9ca53230c5276428da732b50d3d83c148da56464a35489ac6c2a4a194abe58c1ccb9090763828e92a799723052db5369ac6d3d4dd4344d2b8288283aa248ccd5318da8d2b23691b2c90a0a9fc1c0fa3fa94c91c44a63735518c965aa58b2d089c6531529ea117610a5b4e9b194c66a34c5d4c537908c726c9f4f4a907b23e7f1311e5d946242c727d3614b4d45a53330f55358e5353d4167f4383941534a6a7ad128ea1a969f84b54b492e48d29e3263e63358d88d414b11172165c54818bb0d182a9c3ccc482ae43ca0aa52a44c5352e66649afe562532b4d4415a27b09f4b6924152995a86a50a73c9524bd4a518a39a879314a928e8256c715f851aa4a594cc636344a94a4a383854cfcc711b63cb7358a941274a51a339192a09564c8a1d05532d18f154c626152a494f2f28c4f49751ca3a8ca581a7e454a563ca632fd (by decide +kernel))
(br 130 (br 129 
(chk 8 3 3 3 6 18 0x027e49d664f9169d050cd702b506d4d9a69aa9a4ea9426b4baf93f3d92b49d1352a6e8f27e0da68cfc8927da62257e59854eb33f899254ad13528a896fa0a7a95d3c2eeb334c52aca9ea6cfe5454e62e6b3f49ca9936bf4286f1fcbb47846d449b2a2999bc6c53c8f2fc9f8da2693a8c4fa9e53d0f485252d72ba68274ce38cd41fc9fafc9d66cb24e8d853a149d43c939f8a0c6d4a2d73d53ca59589f94b2527f272d6a0cae26fd0aba1e4d4fe4fa1a9b136a39293749c9ea92c5a6f3f10a3d9464f4a54dcb33fd3e362c72528d7655e562b2a71975467a95d3c3ccdc27f032712759ca59723 (by decide +kernel))
(chk 9 4 3 3 7 19 0x053d165393668a5e29a4be1a8b17e37b449f4492727d3759890d3c4dda32f27d4b1b4fc9789b5285f518a9c05494de36236929a2991ea699224d64aa34f89f26f1b5988d63c8c1324dd4cb98d9964fcbb2ac994ac938680b4d35254e4fe31a532baf87100fa76967f26646cb043a6dee29e9d4dd43256a532c913f88753c6d6648cbb14e599351f52b4a57d52886a16471b0859ea1b256889ac6c538a9a52934e8b952cac428859591ad17e92523452942468b6ac7254bc8d94cad8f0f11617e8b344b30de9f49dee5d8b531c2e53f629a64dd6458c767e89f458b34349b2361e2c6a527ca122a86942389fa8d1669b63868a4236a94b14353d6989fa9a8ad7c4f966b5cf5535064e9317e5a823da2a56984d9fa46a94b127d8e0b5afd6cb31c64e6b03b3d51e4c8be235154f4ba5a887a5e90b1d4abb95868ab259c55274f45fc6e8627c242a8a4ea4d6d4ad11eeb31eec70d72b50caca5e9eaee470704ccfc37c6d6a1bc97a4ab524cab1a6a34dd1611afd264850317e93292a9c3f51aab1260ee45a4e5e3fa6ea302ee5a8d97a4a9fc8c236a397a4e9f91b9ba95a249c93850cff0f13d4acff274eb2c1432953a43922853f86f93c6c4fe4f0714b9593f93a363f87d1264e4deb9050cf52d5c94992974994e857d173f43d2752bf56625f2710d524a597a0e8d0a9c94a19fa4e958a4a34a597bf58f13 (by decide +kernel)))
(chk 6 3 3 3 5 16 0x040d0f4f41526d2cd5d4f4a7879034d52f80a529fbd45360613aa931cb31673d878b331e0f2520f2d24a96a7f1313f31df687c548da4a83893a974d1de5e41eb243c26c1f028983fc6e7f0d (by decide +kernel))))))))
(br 124 (br 85 (br 125 
(chk 7 2 2 2 6 14 0x011e42c35173fc485273159a89a5a0bbb69549148c4b5fe4491ea58a844e677f30a969ec8f28e1aad09528d1a2772128d3348d5a0af4da5446c548904fd9b0f4293f3d946c59e8668f651b166a334892965a11f2b27f2d4d53328e1b110ad28d8a47a862153d2649d0a562936ad14a56a3e7e31439a26a194649ab496a964f2512962890b15239a90f1e489286ad8aa5a92a1acb (by decide +kernel))
(br 146 
(chk 7 3 2 2 4 16 0x04f6764ec6f29666c514657e66cb4ad2315f2756fa58909fb5718b3921a3baae5f850b14a56390d5d9e53316299a763e3f4a9274afa2e9eaa649b14bf1524449323d8a2a54abb0fd48d5a5498a5fb1e7e3f44adfa9e91ec54744e5faa51fa9f9329d57868854c36be9ea468bcfda643423d119da8295a465194a4eb145b4a537a2291ab5ee15a629a25fd7d434e457a829ca7f534f64f13 (by decide +kernel))
(chk 9 4 2 3 6 19 0x10d08f9ea3e47c57c5d2754e1a2963b1319aff23a4363ed124e50ca1c8d8a14a1fe51cc53da1c8d2b8ea2e48c5291b2b3fe2a24644a72c52ca9190a539a22947146c744a4a3224e24688d28e4693c56260c55dc3c4fc8f4cd1f45d8a93c4e1aad13568885539438b94a4b4cd4f5312869ea3f0f23a9e8b6d4c8f2a34312b3387cad766987fa3a86a72264d14e48b116638c568c3cb39d93b0679db1d412fe7ea9cc415144d04a78791d4553d9fcac86a7e9c8bb31caf4fca30894567b0d4e5a253c7ca08d14f6763ba5611d4f55ac9315fe3fe3e43422565564c2c55853d9fccc5fa6228ea69cc9c13a9f95e5b27ea1d752b23c62cce7293893b144fc8f62ce61a8ec5e26fd27a87a3a0a7e2cf7539333d476462ec90a46c519a336829991b3d12a5693324d8aff9582365693a244aeab391fa256a722d3f62cf44f55b1d8988fa7e9395f9995154d3f8bc4e1b110998fa3a08ea773337c7caf23e1a2671f88833433bf4c52354e4cd8c3f4314cdbacd54e8ed0c4a888cae7a18a66cae6a8e88ed34a986ccc2a5662cd43284892b5320434b9bc6295a8ab1e673b1436691d4555156850cf2a762a6686c8e1e28d33050d51af96d4ea59264c93b99c3cd312b62899c7d2b86a3af712a448a122532af8987ecad13454cd47c56a64918c50e649bf48d163359589596e2644d8e23b2b7ba9dfecb (by decide +kernel))))
(br 79 
(chk 9 4 2 4 6 17 0x0d113d88a4b230af10e768b91722e4da4ecd0d6d149647070b3256bf9282fe76a386892a46c5889fe8bb4c3de4a7e89d92d262472b59859a7afd2465adff1129695a7a4e8a7dbd3d9dc94f612a45b14bf0b2aec945f8e22fc9d92c7492c5d1e0ad4e4c5a5c7c5f95b2505f9c8c52fd174ce4a8b518629324597f3d15a9e8a93149322c28c8b56966599da2f2583c0c58e3e146c92cca992a5618b25282929e64615b6b1e44ed5afd9987ea6a5498b1f484162b1cf5355063f0515a2c6568fc746696292858cfb254755a5498b238184760622d4691ab43e94ec5455fecb0ea65a464987551899a4697b253609d5f95e9393849d5a51c9424b2726d5a69a5434d6252d5acb24692a4e53b1c34e4a5192a4c92556afe1a12fac84ec9d234cd4648d970d24648e1a31c8b24c7f28d2727445a063fcfc9fa46af92c1c9c89dc853948d2f14f332bc9194e97cfe7a56d3f4cd2f9284a9465797e699ac4428cad29e72a4907126ad0c69c95aa392c5d8a284791119295ac552845ca951b1448d3315ea362890cdca75558ead12b62afc31d4a27aa3628934cd2714a93a8d23568ad12a93a8d7f2525a146ad9b82b495aad1c8f1e66691b2e2afb (by decide +kernel))
(br 88 
(chk 9 4 3 3 5 17 0x04391ebf48c08ad862681a8d073ed8ea5065a64fa4984cc8d2b24c44527274bc49a463ee5e889329b0b09d5f653cd59a3347da3c8526424cee3ea8cb34ec34061319027d475965d9265293aa112f24d23444bb29c3fa3e4bdee8785d57b2c5f89321d965da3c31891a0ed343a161a2cc87b2d0323c4e90a2467f44caf65a065d90347c94206879ee579f596a78296d0aaa8a5a5f9f442c353295146659764a6a21323ec351d14e4c9767dd0e4640d3f27ea8bec20725a1a65260872a92248ca53e8df074541be664353212b2353c3c4be4a869238a92f87bec1fca32ee4a11f2ecde9fc951d91c0c4fcfe47a1e7da5e934d843d965d923276937dc551a23a8692a28e39a5ebf928b38aa4c5993237c8e4ead083b1d4a17e69a748533428d2766accbb869255085da068f2652a43ca58bb9fc94cd2731d12aa6a3b5123a86a2a207254751549a5a25a6351c9c8aa3a8d56c5c14365a2699d555a0c74fd17a191f4dab62a28d9aff (by decide +kernel))
(br 76 
(chk 7 4 2 2 5 13 0x01a64d9f64a68acc96aec1668b2244951f50c93599ec9b6384c64292a85771d1762ccf740d369383caec9310e9787924c6f5d86f59a6d2792ab41433b8188b34e260a4bca26950b38ba5ea15d892a27034bcd328c061449071312e41c1d0f43aee62fd09b1849511287989234cd1145c3cc75273f55acd (by decide +kernel))
(br 82 
(chk 9 4 3 3 5 17 0x01fe3fd361ff033dbf48f10efb040cb6871be4a222d340d1709b81bf444d039284bd1692c4dfaa307f92bed8aa90fb3c92662921444287173fc943fcff2d6391f4c51d0fe48c9431cfa458fe3fc7f9f47fa2c7f1ecf268923130fe4891e44a5e96bed46091b1e4a8ec0c21c6f92a2a49492c8c8ebfe06794dab49387ea2a83b1448ab5253452648cd120cf6296649ed2b0f66f07b82a2e959fb076991703e9ed172b58b254d41929348e4b157dabc4e60e2547526cc51364198d3122dfe4bcff1063bc5d263fd133786f448831fe89a0e951a62f88337a250e10f958a71148789a3efd12a44a5aa7c1c24c8750d037ea3a96c94f645c445fe254937d9234ed2f89c54226b2ce4aa44e6216c299165544942fd112486631d0c526e429183fa4e2644c89bf52f4888fa1cc526cf325568794b51d44c4a9fa56a2a8ea6209ca564644d265a10eff41c5cb1a3a568f296c9425b4b49abe8aa46455fe4b52597bed46bb2221fa7f89911879294960e96856c95513463e3443e90e96c9440d1392a5aad20a34ca992c1c5864b119183ea0648ab5071478994b49e0eaf0cacc47d45505a0c3d2628c28e7215d9dce5fb6f52d1150c28e4b2703bc94ce2462a9bd4324d5a8887f51c0c10ea382a4a4a52d0df2b7ec1ca19a298c3e2eb3 (by decide +kernel))
(chk 9 4 3 3 6 18 0x0037cf5157f89b438877d91621e939bc8b0d690936fb40c45c4d2622683a467da1d1f3fd460ff0d454fd23e2e10565832d0e82cf52b89843c4d277dcbc89a7e7ba1e2347d274f72310f6591343d2b4ce229fa2a7ebfc4584693a6551a5647c5d4ec50954552f5388ea2aff097ccd1540d0e97658a1c3d331154e5317fa5efb07f1be4a7fc0d364cd2513303e31bfc7b4588792c4c8e90e92c0c15552d2544c9f2f43a4e7fbed4622aa3089cc58a4693f86a2aa74b51d1f41fd1d4d92d4bd1d51c964623c3de5e1bd2f87b2c668a31fd278693f1fe4a1562afb0fb26d3f3fa1f034984992f116937da9c436b29890a4aa9a2428192693cc64a4963a96a2aa38bab4819f6117a19fd134bc3f8e29291593a4c494fd49c0d5a22c98c5d1f3fc98a5e24c9d9289dc0d4b485278bc4c868931ee4a93a6a97862a5e934ebed46bf1964d9a6334757d853a0a2764b1318a66a2a2570d15b25454eafb498629f49aa2afb123259188d49c18a54c948945526fb0a96293ad38babc0feb7c96068aa1a8f8519a72589a1e2fd1312b4c6830f24a42c1c4162683a0642d1d260d344d0343cf7439054348753a54ad9189cab42268190a931e4a356c950545493a0a8799a8aa1a51a562eb3 (by decide +kernel)))))))
(br 127 (br 88 
(chk 8 3 3 3 4 17 0x11b2225691524d969b06f3ed5a82a5a9e932d30a1a3448d964ca6ca1a4e0a32cab24c48ebe49aa2bb14b1b7a843d97232951b9acac246738d89b25c7f7d99651855ab53547490c15a69f2aa3e93243ca19a82e60e5188d4ae9e7d19651a9c99828a741d13111214a31f57250a962a0ff552663a191525a65590e3ed331f643150d3aac755a4d41437da1ca756c5453c763232d334bca1c1c8392d8aa8deac72365197223612abb46ca383ca5217a828d76c708f829eb519684a55d2b5f655927438a9398e8a3237493d66a094d3e362b60f15475a614669a952341e33170cb28e0a1395292e91c15722573f48ccd9e87b46d23296321965ccf488a7f198e89ec74955685393652a7e5dc6c3ca7a94b2c977ac0c0fb19232a58a91132e3a26a8d0a88a7a4a36522963a26a65cb6c24919683a14475964ba0e94a65eaa9 (by decide +kernel))
(br 100 
(chk 9 3 4 2 5 18 0x088a261367d22d5ad31ea10e9f26c4fa82ad8abec8e91688932969faab10f658ad7da36262b52b444c9d659568dc752d548296629eab41bd114f5314754d4bca956c5505699114bc27d37659470514d2369da7cfb3d282558ab999472d23646d4e99a5a4f69b3162c84534445419ea5a8eccd431111ed8a7ec4d235584f66283a5a9508d0da8f4b49b22e62a91528eaac18cfe549572327d9621e55b1494bd5f72b143568569574f246a4a2b1f02fab63b3107d569464566691c1d016988d044a96622b6ab1d12f50d5a55c55052825390e50556fd8984c67ea08ad83a23157db1c9c8c596a0a989318e8c52c26b2922a644917492555196a528ebd48aa428ec04baa5aa1a3a8acc6364e462952294f52b62a454c59684fcadfb1b13950e83132622a5438dc755614ba6ca450523a1a92989294c637157d91b41c6293e2a49527d5a45957150ab5693efd029672ad98c7427d8a4aa728ec15a71723e2b450d465f9371b32c336565fa3efd9487aad4bf27e0a1974dcacad888c59092132c90c4d1f1968d8aea4645a8d5a535515497ef58e91b34d5122f43050516ada1936bf090916d308b42aa517146a594f4356851936b6aa5435a91b5fc74236a8d354e8bb166303 (by decide +kernel))
(br 85 (br 136 
(chk 8 4 2 3 4 15 0x05ec5062e506431522a52820d4ac5b0cd499cfc2c6c59aa364d62e9fd0c4b58e90d542a48b215263d94d4fd214b58a5693e5049f2fd2199846d16b94fcb58ecac4ad556295a4ae3a8b94313f1b5562b1f04095b412a5fa13254d865a90a3b1311b4f82ab14cd9096527e7e21c69c86264ccd38f9634cc5493e99d348e93e5dcfe573d2ba3148b9689fb166a8e91b4ad3e176a53ed522a56a2273f28c9f5362f19 (by decide +kernel))
(chk 9 4 3 4 5 18 0x08ec5c469ea232a53d63a3d60ac711d5293e1a7054aae44151d9a91d4c62eb514e51ca73195219d1a4a45a9768d256a527a96b366620a96cae2618f9ea0ad127da6454b527acd22a10f153366a7aa345fa465ca2669c1445572a5429294154d22c9f029cc5195a91651df64b53d23687352828a9f641529295ea22b0120af54a69ea1929455414d54398c5d46254829412353d12a7348ca34c66a3d5a612af554aeca6a62bf4c8216da5cc84282a9adc5d351732311e42b4c5494f8b916177319aa8c989312a67e29c98d6e2f43069aa6431310a5c97e11e4caa626344a9a1cae3b1b1a68c895b1cd14fd17a192b07dd0d2163d34d10969a343628c74dd054a4f89494ac50a763a37150a38b941a49434abd51a1a67b27c8d4c842a7ed325a69a329fc8d1313e4dc6d2b14a8a9eaae9152264791ab5688a6c8d8f438eab498a328fa3a2d2a54ec9dc7d3f8b84f91aa0cd41733550505475a2d328d178d8a5a34a526b1f26a8fcf48ea9aa4cc53f998b9264bba3aa0b4517a18878ce82ddd412671d1ec5f8505329acf547294cd999474cca728e53d0444a351da19339fc6e562573d4e52d1a20a96398a5fa26621768298e8995898cad3f9692d9cd044cd3968852aa4c795a7e4ec742353f968a54fc9d8e896a3a894fd39346831789bf446c6746477254f75a9f64c9294c51d48cad23a2051d2b48d1e6464151d89a9c9da2691bec89a6299639230cd4f646a6cd44a952994544ac142d49d5495a9ec764223454a25054b4638a798d0c2f91d2350544a4c8ea531314e63a3a96c8e561468ccec4052d4c4ad4658f2347456932d346c3ccad3ecb (by decide +kernel)))
(br 90 
(chk 6 3 2 2 4 11 0x02da9c5cc44991164553efb26c117509ea8b40d132a5014caec236b99a936898808bb9aa331d3d55226b014c5193d51d1727ac6e2e23b194c49b3d6061528fa323fc6cfb3353ea3 (by decide +kernel))
(br 93 
(chk 9 4 3 2 5 15 0x11b2069cc7cf5465311515051b819272b25653cbd3323aa0a922d94145d0743c4c8191547d2a4ad294e53147d4e418a0c0e2611a538fa62cac7e98b1308b63c66224acfd246c7121899a6a7a2e0e7b1a64d91397a0e081994834aa1c46ca990c76620a0a565b2145c4d5162a63dcb52b1b06520d2afd11b9aa528eaa5ea2429b2a44bea71d23b3580a64318889f7154751369a3211131896a5e634d91b3322b233f44451996a3a7ec4d8e226909fc872969088ec85a6476268b8b91d26c26e3b1b535111417eb348e88b43a428dc4e060d32349383a2e8dbd4889371510744d174568223622fd4aab448c9b4740ea344a50f193f42350f133e8bba663cd2d238b89b4c88921c791f51926c89a35f64b5353f41e4c67d0fe31a644e4c663a36fb0469e4ae3189a9fb411230c4c28d115a0a0a889e4fe1fc8d41c5d2a20d134751b0f52d8ba468fd46d114751917cc67d0fa4cd2341a64a094f466228da5efb54905236fd0b3cbe3a46a7266a2b010f68ba6a7dc6502a3 (by decide +kernel))
(chk 9 4 3 2 5 16 0x04bcf746d1312981bf48f2261415362aa3839328884b626a326dfa26c89a3c8d84d8b6632369f3ea8c7a8b0a871196bed8aa907b8d9fa88a423dc69a5c262a6a3f492fa6e7da8d3e245a211d484f27ba469b13b4591f3d91947d1514b4edea8ac86922623f4bf1d07ba5a4707ad91f3f43da4222e531545d2ad30a74b6421bd3948d2a438f551bec11721698a5c848725d2322afb51c4d8ead1f646c8b18efb56b34959171edfa5693522e43a969abf4889fa90a6b0507b23e3a82a7d164848514d8ea432f20644d034588b8ba66fd040c7b4851654a5e268fc444982ba2699b1d17070c69da3282a2681a3d1b69943314fd0a5c55528e91341d4f4cd8e4f88dddd23466067d26e99a7616c87486262874b8d9352631d416068b222a6843d2d314ec829393f5058ec4c2334b8ea2282c0d169188b24701475314d637175184f98f1146ca0a9a48d8e5049f8b89f12b2d2766aa31468d90a3455a46ca4a8e9a90a6a22e9aa8ca093e3695b2188c55f6b9 (by decide +kernel)))))))
(br 88 (br 130 (br 139 
(chk 7 4 2 3 4 16 0x02e49543410ebf2e4fe21a3793a8e8c67f8795646c6c55a3cbb10d5d956508bb50e4649d669901fcfa41c943bae54a21d6611a651dd27292932ae268aa8c48d395d85fc6c8da26a309d9fd2f5191ebb27293a8848e969faed1ba1c1c41d2a4e887236955f94e257074993e558ab41d46055368fa9547532d3 (by decide +kernel))
(chk 9 4 3 4 5 19 0x08897e3d492d3cbfa684ca9f1b4467f0312d14b2523e7f1314159a230f2371f45450566898a7a5ab343cbf32d3646a87071364f52a1f47f1a713868a75c8b526c544469bcf34f04aa9f6192c7c40c6f4d89c9bd0d4a93a46c3c4b4fe5783da9d1a31d0e21d3a93c4d961ec8734c3d87b8533f9ed2b598d35461a34d8f250f69095149e1ab58387aa352720e46c35a95130515393a899ec32d1b49cfa6f3f93531acc9711d244a59287d21d4e4bb4d0a197032229ca868da0e95136328ee639664f44f4c7d49f52d4ac942ec7f1f4a72bd2a0fabb59bd49395e5d9669a832cfa83d85370d4c8439f4a7a4e7718d1310e44cf74d63e07d439fd27a7acc44d0ec70811dcff0351c8c0c74c9024e942af23d4321b133d88d43863a1a8d5d8f7246839ef0d10d43aed361ec5da1c9703dc1d2a9b19643a9c1f52d4f52a996987d21c7ba26770d33dcf67ab1d472f039a7292a550d83886c1d47599ee1dc9db1c0ff4187acd151251bcfe97a1e46846d7d2795c1d9625f254ac0c74ac954943486a7b2b97c1da649c6591a93b1c3ea4e4cacc4fe4a4bd3f9391b0d89852a3c9ecec3d93f2cd322749b47c9447a8e06932969590d65a3646cd349c5fd1d6625b253d52b9192350c959333b08f37932f522292c9c48d0d24d965990d4c91e9b172869268d87825d23939a65fc344a9a646b1c4ca1a275a6b389aac266460c92fd0b1b265664794627b1104a8ff1b42acc9907f8d9eaa30ee26a93c8cc6478f52469ec9cf21fd3acb818a7a82cb4fc4954159c6c930fe4ed3f4ad235994f504812769348d9727839034ad1f0bf3e92a990a581a3d2f1330715e0f32381b2d361f49510a275960634fcfa954cc0da69f (by decide +kernel)))
(chk 9 6 2 2 5 19 0x024f034d5eb29256639a64fd4f139afaa22a29b2a53f072c71f8186707b3facd3526a4eb2ca913654aae1f250f53e92b9292b2d24b13196598ad7da261663ed4a4fab64b1509583a3697a7e12aad5393d1eaad99a5a2b2f53e8538daad2749e9f69a15e938fe43b2c54a26a35a93340c2bdf658666cb9a8b0b354d2b47d92c343e8eaae881967619090a2952a49c12387a7693c95668da267d83ca7e06ad6682a47b254af49cfb255a87d84aa94b392a7a90ab4b58aa6a0ea7f09b2ae4a9ab348d1569193f48df62cc351b48f1ecfa9511e2547d234f611e7d4f956b586c448194a4989298f0f0b3034855a19649c3c2769f2832392996a1c0dea17953bd5392261ee4655ad52586c742d49507f49c955994e0b3819f67f1cc9d14ed349956ad1568f05f3fa4e59a8e4a14a938b334d0f2ae92ad8aa6a8e83ca8c49c9347a6a1e54656bec335f653a3a9695b1b0faa0a6a8aa3a214951e5275690351acc5688f87aadea23491a9cb309d4991549cf54a90e17d1aad051c6df646e0e89a3e1b17 (by decide +kernel)))
(br 100 (br 139 (br 85 
(chk 8 3 2 2 5 18 0x101166712869504ab35f689d04d314a8a96617e44bed3f44d1f29d33a18629dcf533bf44a94a3f49562a1b1106fad889998fd5994e1126b1c4a921a9522ca77dc6c13ac53d4cd1025fbf6822fc890d32d3f50d89a8c87849e1ea548cb344cd3929392934129239c95fa96844bee2a8f91b24ea728cd386ab43f52b495f626692a8e260f52b4c63f6ea54bed331fa93a6296c4e828f286549254e5312b50d89c742bc792754629a56c5535496362569dc55fa9f91e9f (by decide +kernel))
(br 89 
(chk 8 4 2 2 5 17 0x02fd314b423f0743e4aaea5aa509522e56539a66f2560913f8df1b4ae0e5715a06f4a8674594643ab4a1a4ecd92a6a23689a569dab65a2644c94a44a6b011494551242932ad7e8a31ac6f2633b0c72309583cadeb4113b46c7f21a87518de1464aa1c43a363f9bd0a690ee8a837abc7f8384956f9c90afd1fa93c150d8983f5134181a4c07f9da3e672729893956a4e0634c4499c3f4ad49d0e26495311325690a45c3e3651a571d0b63d67698946405253d49528ead8d8a5a7e6b46d0513b92a568dbf60e9f (by decide +kernel))
(chk 9 3 2 3 5 21 0x047ad49518a7e91e9f14f4faa4bf0469b425c5489398ad23c3f91ec727c50cfebf3182b68214d1b6f1838d9fcbf098ab4c517e4297e2a4e8ad3571b2bc52e764aa760e3f8f52b42b4e22fa02534c51211646b148aa24aea428aab495528a518a46a24950f2ad91a7c2798e13756a7c5f2b891d3c44d2cfe46e5e1fd4e8751824eb54fa8c7a8677eb1c294b5274939ea7f518deaf41854916ad0f247a7c4aa4abf11654827c8da6932408cefd2b48f44521448ad23e2aaf0a9a5c1c4aa422b4792562a05145ab48f1dc952a54a448891524aa951593a8d26fb04598ea548e4a18e8b2be1a11e0637eab58e3ba3a4a92d47552a54349998a4964e96cc45f8d70729657c8d471309309305f4991a89a3a6756a2d4e22c0da93a1ab57e2625fa4d3e40423aad254833f83bab4892553e8fa9447c9da8653a828f97e4a47673312724eca792a3f23518ad092a635156a7c11abbcdc8753d233f85bcd63fab4a6a3a894fa8cc195251afe361335469a4e5fa52c4fc6d3b92a8c9893e7e8c728c5193efb4ee4a9383c0c16145a94ce4f94695828d0a96b151d4355218aa34853f4bca545441a7e3b91313578b0a0689a941bc574bc931217da7c9552a47254b489c344c60686c74b6a1a2964a49663155684e93246a2631a5e405252b526af1714cd26a321e0ed3 (by decide +kernel))))
(br 145 (br 85 
(chk 7 3 2 2 4 15 0x088a731f49d3f5046391f4fc9986c94ad18e24b5fd185aa54c72b90111d43536ad21a8eb2c3351d4dc463e2244da54cb24e4dab4a593a7b21d4e214ad62846f0a4cc366623e99b2d1b27b1121d530f2268791f8895b2b4af8dbdc8da229595a9f11b53c15d4656c9cc7222f74f91b435439f91146d27222f74fd5efb (by decide +kernel))
(chk 9 3 2 3 5 18 0x00533fa5e13242a36b52b6069b1ea92a263ed1347e1a46cad818ad63a8c1f49929d52d301fe0f4b3588692f1f0a32b95b034fd0f4d90d21a56a4b3f43cf78d94eb30a325d3534e1a1254ed7cad818a896a7f0fe8f95b0344d66cb094c0d6a23b03435a62b42795b03242616068688790f4963e2233f3fc0d1b5aa541fe063bbec814d840d2f4abec898fb44e1a8f9014954f46e06b55189fa56879969515a36a6a9f8be2b51d4e5258fa1f035390f4d53b28d073ec99494879464ca267d9dd5e2341f64a7b91d0a74d9472581a2a13f92a2a9b7dab58e24a95cfc658a5abe9928e4a56c7c13695cf495cb50d8fa4f071469f84a9332569a4f1311d2bea266a7e264954fd5af70ad4f4af4750d4da6a4d5ef0f0f719c634051242883a729a8e2cd4550d4452a0e307445154051d4353f40d1b4d8894454a1291e536ad08a9aa02a520438a4418d052c8e295929fc44d0f4447d335123dd0f46c92a1b114a94a224a50a39abd532a7599ec26653933014d63656a2247426c1e4fb4b2555a54c9420b4d869514ce4b110b34d5315a91da09475469e0995a829f0b51569529b2ce4b1b09d5a95256a3e2b4a992a8c2439356aa29a98a82852d5a792a64acb818c5254990fa5498e8192acbc95332a240d513ea820ff51928a3999e429eb33e8a92564aa507b3ead60e2569dc4446d6a5798a26e7f0d27e46e7a98a72f529446e1b350a94d5469ea7e97c9488a7e4fe364f53f92c55f69f (by decide +kernel)))
(br 151 
(chk 7 3 3 2 4 16 0x09988b498f6ad13b86c4505057c34952d4f64983dc363a56e2298952cb21a95a0a12b63abca921da70708b1219ba7c7b51a5699c6c20a56cace647479415270f093a9cb54e4a334d3307b4953351d6d154c61a9f8a48a92361a9290e56a8d8f1309353e564fe4241c496773f4e61a56e6afb (by decide +kernel))
(br 142 
(chk 8 3 3 3 5 14 0x12b25690892aa61a9fc4c0cd44ebf3f599123dd5a518b31b489275435f859ab456a9ca3a3c0c7aa7a8690d4d5970f08fc34b3225961530d22d35132b38d91b23d5a0a986ad4852962228624ab343486a4aa950ea71b8785acfc56a0292b1d2116a9e93a52a56a902cad5529cc3626ab26a82a2228d2113386cd63641551958a34e51b29c554a35a9474ee369cc349d8bf26d4f8dc04889053d54f2b2731f15a14e9929f3b8dcc452d5a52a0a5f9271f4b324e3eab4a94ac59afe77250a356b2e069f (by decide +kernel))
(chk 9 4 3 2 5 18 0x0cb08b4ce1a9ea7f1321af71ee89a7efb20e7d8c53ecff0311e63a1a46848606839fc8f3dd5a41cf757845a2afb31c506bf035f8a0bf50321a9ec1d665055f87822d1b3fa1e9fad4bf21eb31133ee7e8aa1e83a3e40cd3928659a67d98e599fc2ce7f1f2fd0fa99ec41e5a8aaaa8f91f928fb4567b4115a8a98a8d43cec535474ed354fc27e959ab361a4fc5692a3ea56a52fcb3928bf255330a8d1e9a9fc6c4fd3762a6a5353f9dc8525266929210c0b1495cdcd4aacfe771515a26a44cee424aa95f649c49a665192b4ce42fb07990a4aa8c0c93a0699b2e0e242cb8f89fa8e4de76c5254a54d44ee1b274b42a7274ee1b1b1a659c7dee9f18e9f92629e9ec5445a873f2966627c95d3d3f8d826d3b4a9fa8a98a54cf44868695a6614ab1a7e49bed33a9c961e11f62cf52d0ea2a49729d8a47d3f4a88f2a53f5ac35ee15aa0bf42d4c59fa573d494167256692a5498a54d6b0d89aac4359689a06227531468798e69838ad4fe459ed6644d035f8b1c94a9c3d3f51cd307f1bd2acb062c1c5198e9fd1e4b13087a7e7b59a8f0327e81a9d261a64598e9fcec4a92659cac3183dc369a2554a07b4c97e45d4d671b1664994314f23f253f5668689d4352a53c6ea70f27a96a4e6985ad25274fc5a92b25599011a58e4fc8913fa9c9cd386c4d560a55ac6c5acac1ee1a14ab52fc224f69dace367e8b52de49cecbf92853e370d47d25518b365c0c2d61a47cb50febbc9547599253f6564842755f2565c1d3f05 (by decide +kernel))))))
(chk 9 6 3 2 5 17 0x021a65a3f3b16612d4aa5c89112b323c9365cac314bfa9946435211332b2fd124854a27c4c96b471412d49f51d9a1c57f3526d671b1114fa7e8f863aa29ec052d23ea3a7eb327f1d92a5723049bf4b9a08939fb9327b43a994312e3794e50cf7535d89ea564d4c517f0da6856e1a639f8d1529771bc4a96a4c82fd373d3f4ce4ec7cf729d67538d91525d0d31c4b9ea1fb419591fa7912b3658951668695129f434764a9924a9ea86958c74ad578f88e9bd4ecb2869e91a62c46470f0a756e863989aa9d66059e3e8262c6d1523d43958a74445391a2357695a66471728e2e4bb32d2548e1e8da5a51d2546c7b5dd239f84ca257e21f5b08788abb3f24e69c9493a5a92c8e1a25d23176952948d28e8a91a52a4a43a8c8fa5a9385b12a469c4a9a8e8fa1e7e27a7b5051d8a8994bbf5a222292a3a25a889c52f3f1a662a4f230cb4a90a46c54519a243a958e46d4b224529324eb4c275a69395321d777ecfc688d11a295d4dfa93c3c93a227eafd6631cbf2ed6b1669f9a69399c56ca72ee7e93d0c918a52251150e3e5fa8c96a7e52a562953f93a3e2f13 (by decide +kernel)))))))))
(br 125 (br 127 (br 101 
(chk 9 3 3 3 6 19 0x02c6af34cbb0d531522176d5314f5a393b1b02d33d5768ea5c66864c63697c3c4890151cb1b0a5f2703d94293afcbba6a629186197257cbd2359cb12373d7a8888a3c6417e8f1ba6a4e87a252310e91aed8a30c9928451846ccea321cc624576c52c4958aa7ccd0c64c90611a40b144cbd53e9489c99a4ea52a089da6c9c93a9d1b558f54b4bb0a97a99b071617a93b4dd2756c55621a651a6f0748c4fc9d0f46c3ea1f4d14e12a46b14a99b9415260e28a891279da1e69ab69a45a63156490f4dc9da6eaf3d52d67c841a65d94e34cc32ee7b314d44d5771f4552308397f31a685aa35559ac6c21d075d88dd2531509074dc7754cb5aa2ad0f04ad45355da1e5795658cf59a043a468b98a9ad510e9b8fe4f54353a371516223743439572d21643a7caf568bd8ee0faad6aa8c952848da6a4852f87a52a709095240cf5924aabc8daac141b8cdd4d0a5ac29ac466f3b4be420b6cdd0751abcbb8fa464d5218da7d8af924e4dc8741d27908af24e8daaccf2ee521f2af24e3fa1eab6695a2aca690e9395a992868d9a6f94d62ad10899d9239a95a9ca62969134652727c8b11547d328ca4e4fa8c1236150cf95350796823f7faec550f10e3fc4e6227e324552d91a4ead08ad4e5a9893e5183e5463f92b4785a1e22ca38989527d1913e8cd8e46bb2869a99a51a465464e4aa2618ccd4ca9c89a4687a329a85d95aa3318f64faa5aa28aa34852d44c5d521266c6504466c7359188fb44ad4b5f2cd15e968871cd2d56c5494a322328d87a2a4e64289bd55620f553543552d49e47350aec645554396c2d2349c9dc855b15045ca4a3cb496c9e2a9abd562c7 (by decide +kernel))
(br 103 
(chk 9 3 3 4 5 16 0x03448cd1c872e49b12a8ca9ca485ed24a4d54d194a2e45d539882562e43936bd29e6a16abfa6853a8ebd9ec54246a75ea42116a714ef99a829cb19aaf6328bb342569add539534f9a388aa8427526b94c62e335332d18e1768d2fd3d27b3934d3394857d1a4e95e27aa1275a729908b8d4c41d1c236525eaec94a4452c5dc84c799a769bd346392ac90a75357b3d8a82ee42639172fe9af50ce4c97641af65a29cb942c5fcb51966c1c45c9b0f966a9ca96183488b4d49d8cb3420ce645a1c4d92e45a557a0419a6328b9f220d0ea75a841a1e21c754ba7a4da8420e32a758883a46955d84bc049111b9ac3d334b446d2298a3e5da1ef912e999674c61f2b097135a1a2e1e0e68b8d97641c9769c5d7ed509720e95ccc4ea4d2a2f46a91f172365d92f2b8c88722a5e9aa12255cd5213985e95e6749a540bf334952976d275ab35879359c8cd2949563844a7335959231953812e48b1cf64792a49cd45292a45c9350d1b1a68d8ea45a3c679aaf4b50fa4854a24247d55355ec557311 (by decide +kernel))
(br 99 (br 136 
(chk 8 4 3 2 5 17 0x0a520c4fe5ad529ea1c54489629f89b1c52a4fe2614d48a7e1470b52cb52147e2a0917ca7e52a272d6ad549fa9a29a52cb686cd16d2265a20c715e8ab27c26caa136554b6428356818643454684b55a184694690b6d518974fd9a488a32354a354bd2341cdaabb14a214915e99a46a8c832f2aaaac41cfd2a15656afc95156cd28d4e0892ba7e55cb626c51396682ec9f4a906d528cab14b899124f8c63d936253439fa0ead2fe5a058da54ea54fe6a20c62cd45e94e6295a52986cda6c640d2438f72d5191a554288f2a516d52a8c4a9070714b8c92a2948351cd57a4ec87484a18d323562556424a92d51a944cd43299554aa6abd17ac38a93507b9aac59ab9 (by decide +kernel))
(br 131 
(chk 8 4 2 3 6 16 0x0a14e4a35040ad26e832d4e6965185da34ad4b42b6da34e5b4190a94147672fe52a6b24a08ad234a19492750d4f544569432996ac452d5a3d8a698d4aab55527ebb90826d2aad5192d23499141858a097642ad5882ee9b212c499235863d54d14194a9aaaa425ee62ad64c544f838947192554e4fc8ca4294d5490aa731569722644aa669f4ac45ada1f24fd543c922a1c64b141921465234c52aad22a2b49b5292ab996af44b456c8448572949f2a30ba96a554a26ca32ec5b4e24b9365c8949c52b2d5eb1449d7e2849b08b8ba46950f645936bf968a2ab4a113b45e5a95098d4d3e5dafe321cc4da7cc9244bb8a88c95aa49432d15b1558b5415b4d2f68a16241932a112aad2e4c59689c9a345176d5176bd2c632cd (by decide +kernel))
(chk 9 4 3 3 6 17 0x0b129649d4b8b8b19fa2729117baaa69fcc4cd1179492998843d13b2d7445ca480c8eea4052949d5e535299fc5422a89a968214a469064bc644ac5428a98a2c8752d33b2c4d235e841aa7152a73f48d62949557ccb4a28a2cad23a1813fb89ed5a50b345dafc2967e5095b2328c5195b27a691f48c8ba3e95a8687a66292d393afc85a1e959168cd2c43cfc5ea3251ed6a9a7ea1c4e622f446a0299a8cb113f8cb3445d19224a75f94213f338f71966a462171949d3348d0151d34202838c91742e9620d013e53187a7e99a47439a851d53505a7334c45e946509633515b2714e50a2e30f4952e6691a4f4d2624c5a76b0ad2feea58a67430ad50e26538ad58cfe2a534438f76b2328ad0c45c5dd3426d2315293232258a2d74748d423e5434652356a8ccd22a9194a48d5ab10a4d3493cc62ea18ad4c6322453150e2abf1318b82b56f9fc668691a54568a9a82ad8a8506a6a1a76ad5566254e7e91c4e5ad5232465428097224f21464a0a9a4c92b2d3e55a4a54d10b94a9aa5324536328fa524a626a37a88f9424aa9425565536021328ba565a0a5448a25190e4ddc6322028ca47451364a8f53acb626ad20248d4315a7b8c9352652a465474cc8b49d465d4f589a9c23289ab52396ac5ab39 (by decide +kernel))))
(br 105 (br 122 
(chk 6 2 2 2 6 10 0x04fa8cad2429a95aa6ae441d2e439524faec2532183a268d85fd1d520e31b4fb0c43a269792f25a9ca7e4a9764f6369f9ab544d95a8994727e5ec9 (by decide +kernel))
(chk 9 5 2 4 6 18 0x0142505111d5734727cc92ec5c9354c84f53f151dc4fa2ea392d7cafc9b1534fd51a39358bae636176af266bf26c99a62b908b4884569ab2d1d724d9772d4f60e14714a4bdee6a2aa838aae53d27e22bd1199a9f2909924d44bd3e43926a92e43244d68e9e974915e8c920d52324913b896a669acf51f27a3e54d4b4ef370d29e8fa8ca3e99a0c23f3744a32a54fa8ca399251df22ef214b52f4cd1f4f9ee2213e17abf9a84d53e438eea396a7b471354f9f214a9ea9a9f51c9c25b154d547178d93f2545197e9faaa4a8a7af67a9115e21d7abb12a548bb09138abe7ac983b1408b4464289a5c8f27e2a226a54fc26f211219ba8d3e1d53f4ed2e5f91f1528e22d2e9f91f3d0d6b3a7e4591e3388b4c53723cae4689fc2c952354f9696522b539ec1c29b538aa5a4b6424b62f1b26e534b954caaa7ab0a273f96cbd7a09b88a7c549124853f23f1746c954f8a547c55920914bc1c22d2e14c7b4f8b925d171fe0e8dc5562ad22e4fc5f06b96a7b0720d5202799d76a9176bd404774d8a93e47b294895192f06d54a4453e8f17404bb4b87b4cca38fe5da673d4dc184fa7ca2a418835491252a8c8da543e53f26d35888958ccbd3e25d154c4274e3190e31f14738c6c8dc5c9892f0126649a3e9525a8aa621329f2566a28f1b4f511455137c8692447d28e3ecc49547e2ea30919aa2e25a6d4c8fabb1358cac57e4bc4f92261aa42e88dcb53d4c5137c8119a39d68a48cb5274d5318bafd014e44553eb150847d3b4cd3733897978ee2449b83a3626c36a5e9f25e4d92a48a5e7ebd0a51dd465892a98898a7258dd52e5d88992b2d22a8dcc5275fc5d5ad5 (by decide +kernel)))
(br 95 (br 106 
(chk 8 4 3 2 5 15 0x099a4e18a6da6a7a98c552f2971909d47853d3499978f64ac3c4ac441469a4c94b49e631b08b28c9b99a3e1268b2669aa9e3696851a374950e4e4cc45c6c9ac9c8c92b0f9889ec551f09f245312566b0f20253a624a87718c4aa7d43a4c9c9b4b8619271b2229704ba7e3298d260ebd03bc452a89a6210f2f47c52e3f154c5135d9318792d51d2f3143168f358d96346d4306052363a4ac33503cd8e932d11e318a34fcc64ef90464e64bd8d7627ab4c453542d4d9985e9cc8b24c4d5437cd1c26d4d96c1e360a8cd5f2a74c44ccc63992697878aa8c63da9c6b42c0a7a8d34978c89785a0e8da4e4f2b0638a9f229a62a272d146a692f354c57612e4fcd53122cbb87898cd4bb1465db1636232989cc53a5d2d2924a94e4b4c698a8e4f17 (by decide +kernel))
(chk 9 3 3 3 5 18 0x094cad17096c564e4b91687a62f926613a7393ac4568cd28d339e9322428caf4f947c43c87c8442e029747d7a999a8992b4c97a84c95a8caf4aabe65b2f22a90a522ee6a4d5f24d45ed34525355ec54f928f0e2ad5322a13f4d4558658cd44fa5b2b0a9a9d1649af418b4d3366a2a65af9a3827e2abd1a24f8399469f5ea633509f50e2a9886698b494c66af91f214ec32d457a4e9b2b9381f2a5d3541a1858d254130e525055398c548aa62a99862c3494c64e62cb4116bd50cbb8a95b98cd62f1b1214c52d5048b9225aa57291279ea5af96182b52b26e66b1a5c091479ad8649abc136a1d554d4f65aa28b3d1c63a4965908baa5a672748512796be452eef2128f1b06393a16794f8912b49f8ba8c0de548c7473a885cb55a10e5d24d224b50b4fa2d7a1294b57a7aa449084f8d92e93a7d2b1eabb2329391939ab56212b2113d6295b153348da9657bd59307232232bd4ad1b4cd210bd2ecaf1865dcae964b9434be1e2ae6653636c59e8558975192b2449f3db14b90a762972ad92abd9a8b92f4999762ee568bc1c27a9546d7af996850d3527d1b5ea541ed5e998f92a69a922a745e36554bb96b148b92d62a4224cbb2bca38593d2ec4fa8d52ad1624d51b5eae62b11 (by decide +kernel)))
(chk 9 4 3 3 5 17 0x04bb4444e5290bd485b352d05ea3c7f27e6a4a5477a9138a8429a27ca3c4bd177a93d8aa7d4262897a2658a3d724d88f3e44553e7c98a9e88aa14995e9e48a922b13354f1b0af2e489a9d7a284478ee53936bd17aa926296be63614ecd3d67223693af48dbd51525a49e32454f9246a7c5d3d49e369bb153ea312227ce60f99497a71578a2c85764854628cbd8d88da7ca90b128d5268ca4132af28c97549363153f217a89f2c4a90a352af413ebd25ce2518518b62ec596850c5c506c627e7e4fd7629aa157c845397250ac49f94d2f942a9cf62a49d0b1f25db15194b59b070294853993ebd8c895a525ecf4b0cb44853e2ac9f0fa9d4ba1453895cfd4b46df27b0a71dd7a7c94b4d53d05fa5cdd2f4fa8d8a27c7b2344b842a5ef68d93e51af428c975ecb4090c5cfaa34f8a346d7b155cc442a65e123494053751a2e24e9b9ad17101a5a464049d4de4e1de36a320d3e4ac3fc9c49e3288cbc05f918834bc65114d57acd11b7c8bb48d7a8bc4c4564e2f47cdec7ac5e3608940c5cf94ea8d4e0d695a9c8f46c7ca2a9191ea325d3628c971aca744c4c5355392e21e639ea5af90d6518a34baa43ca7d42d5 (by decide +kernel)))))))
(br 103 (br 101 
(chk 8 4 3 2 5 18 0x054cc50f26a979522031b26b114a519496069b92f4b90109f5f967318792d495037bb541d5318d9ee4b9234ea1f0d10f4dc975095246d6b15043c8d0b4453a58bf43de7687891cf47d42d194947ba3697a1f0d0f948e1a8d5a82cd353dd0f86ced3a27ca9094a23639da7441d0f9d91a9510d9da9e8cac5faaf20650d3790a6a8c89f2aca72bc4f5924a53a5790d9b84568e51e5b0d53d3758bf51950d359191915f0d4865e13f35879393243dd5e99b442c666bb43c879769f2ce16f526687a6e09f1ccbbb1c1d334dd0f3dd6212f2f4dc7e890d3e3612af55d9214355e21b594d606b19184d64a81ad4998aaac66afd083cccf79d895a2c3622b9 (by decide +kernel))
(br 136 (br 92 
(chk 9 5 4 3 8 17 0x0d30ea41a948b937450aacfe16498c69514f9f93fa3a0e51d3341e567b08558a6e858a64651f29699a3d3e4fd55214bf59cba955428f657d2c5567e42c869e0f69f0a75f89f4ad1e8a2674f97cd48f89ca149d8ca87a94a291f4dd1b4bc93aaa567e2974546d235542772a5ecbe0613e9514ab12fd2f8b85dd3c4f976bf25a58d3f52c97ac69f559abf4a685b4f695968911d49b21496a468fa5e9ba16954868a0c7488c7958c75d8a72fe07612cca389bd3e568ce144e91724d0b6d0f621e85a567bb688a959ab344292ab504d9264789ba2af422c439ec71aaa74ea08f4e9d44eafd6707b4eb352f9a8750eacaa67350ea31b42bd5148708799a362cc41cea9b3c9564bd4727d2e31c8ca564da4297419ed2a07b2be6a755a8932ac4993669ce453d5590a0e99a46830ab9f91b40caca773fa88a8cd68e29ab54d6672b42c34b6829f619fa56535eaba27d371479fadb3348e8a574952aa9592abd4ee421fcab17f452d56d9a9352c42173f256aabd96c544ae6a4d8cd1524d94a9f1167b8a5639a7470d3a3cac69947868a563a07559d812a7daead4429370d3368b25 (by decide +kernel))
(chk 9 3 3 3 6 16 0x00b54c9fa176578d58da1e3d9ee9b063339a96a8e249cd46abf59a9526a529fa6a96a237394ac4d9072d05721d5b4acd59a52c18f2d6a93943d4d7ea944fe5a2b6959a90787b349acf6761fa9fa945292abd2d4f701c5aa3da568e1f672cda2c648c936549222d55e13e1524db552a20d1540d6290a967625412ad52447b4ece33518e579767ba1e9b09fd149d2ee8e87a571966c94838f641e762047e91e3da547d12a9b2c43ea743ba0e3f9267ba159a2749931c7f23c4290b465355a9124ea7d870d10325d2b245458c89f86a4a13b432e287a5e95cd421eb38392e7ba6cfd13a07ba3a1eb321f034ad2a5ac64429351923a92e7b2ecbca64854ac34599562ed363252b9dc959abf08334d0a17b0d494a50832d61a9294a4aabe8a4e52b485232bc1ed926a9264c95e48a6c81bf47c9aa4c921b296b3516a579860b53b9c52b9a93618e8ba06714868b2524a9ca564d9fa9a9253f43bcd41c6869b12b456489d1f45ea14952cc359a3345799a52a0c52a7c27e9cb35864fa4632a7 (by decide +kernel)))
(br 106 (br 122 
(chk 8 3 2 3 5 17 0x12b167472ed3d1762c44a9fab31565daaabf81c7c24aa6d1e9629c22d66539364bac6562549b25c4da957719087a3eab638b1047d3f29a54875d922c74d97e18e2567ebb27e5dce412b3f63a0f2b1397e9938ca570f59c2c9590f53a062a28ca07355f9192872b12587c0d632f09fac4bb29e568190729d672307f66a5a41a521647d0fa4b93a830beab588a52748125d8623c4889f18d3f26a97c3d628b2863f89adb49187aac2c6735884b4caed7e032a5a8f41edb4b60c11896a7e92a629aa54895291e4a5254c532bb07f2eeda9f06699e4a98c3c87a8a9693ab19772b5993f52c66a6aa8a5f0f20d4f17 (by decide +kernel))
(chk 9 4 2 3 5 19 0x0f70813ead428eab9ea2e6392e4d50f0ab14efe8da871742dee0fa9f24b031254653e4789f40d2ea5979033e50b4384bd272b24a4b5ee438e235a7c4fa569711a42d1535a449b93d98a3292c3d52c322e18d2e49a4a4180ce53458d6418fe3bb1d56116810fe45c0c835ab341f516878974190f1fc7b2468366ac44a494a569221e4a81847ac420d1f4b31e3283a1e21e0252d0143caaca447a0e8d891c2c94a46fd29f35aca566221f3524a9892b254894b66a8088f20ea11f447916952249d4ad0f8c9394d5fb171358b8a62ed634ad2d8382952afd4654f2ae37233263d891a6f0127e9d8f72b639314d443902955d9312849d29b1987c2d9a4650142d371fd0f13a878ff3d09aa94478fe9d2862e1fe4627616cd1259a952284a91fe524fd4b85a1d86b311b465424e92517648a7640d675593296cd455d0cfd13a2548f5588b5088b4bc662e4d5174b487c7c9ac6df22ec5dacd3385894a5f1b09f23e5a9493598c5c988b345c9f0f99aa86a1b6c3c1a68d9234950c5497897a7da68184fe5e9f40d2e1c61f191f27b93e8794b2054323e2e4c65e21f319ac948da624d5191fe5e4d5314ae170161afc4bd3398a76176b34ce460bb599ee91cc42732d3a84a4e2c348966a120e1603f9774d98895cc65291c1e365153d11b59c8d2f3e64a12e63a4692b0c5f8bf85a6f318a827d39b3a1c9741c20d42c78c839c7c236b39b92f234bcf780a6c4b9160919c53e41a2c975e98e0e6b321d2f52a2e21e69a1d2b2fc8a85fa57318785fa6b318dbe4a2c5c4953a7e90a548934d57a46cbd2a6b245e8a2f52f2f48d8641d3327e59c6c03899c5198917014657b2f11a045cfec687cd64a113397e89fd16331711a379364985991a959abe59aa7 (by decide +kernel)))
(br 141 
(chk 9 4 2 2 5 15 0x04d4bb26e1a96af49abf4b50b350e8f151364f5fa96a6a1fb654d66e08580cf5214e52d1373dd3735acb34538fd52975594bb5e8a8acd92434fd97a6a335ee0995ed954d49464cd4fd9bcc48c9424c826d665caf61a2b3314f5474dd3f7e8999692d2e5378ad3c564b116b396192a5d59a7e87ea94cd96846a5b5914d2f65696a6ec38a85e96ab93446895ba4bf42a32b589ee4fd7f0d2a256eb20a16197258d8e920e30d254b92fedacd9a83b91e58cd64a2f45f93a5e972669930d14334e9b250b92fcc3acc541451a27d2f529321330d2a2bd4558648431ab644b0c8d66cd6631709520ebf4be1a14faa8b14293b0d4e5214d4142872fe1ab525a9a94e9bc542fd6b2561814e97d4d370d23423e6e40c4d9330d5397ea3cd59af914b8a8b5ac9fa9288ca9d172965fc942cd2a508a79fa2e2f57ea5c553d092d4d665f986a793f4d61e5dbf66329 (by decide +kernel))
(br 146 
(chk 8 3 3 2 6 18 0x04ca7f3b29cf5057d36992960e8cd3498881a7ecd539ea41e9ac913f29efe9ba86979ef351ea255665f88f0fe27e7f22cbb5f94e0a14caed0331cf72c51f4310331cc31869d93ab147c64d3a687e9474ca7e90bd45ad32af2e4484bf5a87f7a8bb1fd9a335fa2ecbf47b0c24572a18f53353204ebde961cea29f976f50de3ba32a18f739a065db34c347ac4535325448f265617a9a72f9ac5c176955496217e4c9f4954f49aa2e214c73dc3eabc7f40a8451dfa3f4f729a4d9ee7d4793222cfd42ac5ea26a4647bc5e8e2c4c32bc9995861c1e72f54e90743c17ef52be2f43095976f547c6498cd4a95a813959d4dfa23d432be96950fd5983f519479228b274bb26dea6995eb130c83a325492a4dbdc7ea568c9424d9525dcbd4b291314e5331764c94557a66958696af9 (by decide +kernel))
(br 126 
(chk 9 4 3 2 6 19 0x034425e6a5eae45ca953716612b0f638acac6a5c3e6a9bcc4b1a7e6982b18e4ed378792e7315e4ba0c4c4f52e6a2a2a9ebb17e57962d39a863d643358f3509b41eb2b1346731f4bc2ccb927eb1346b217a52ae4b19672c58e5dbd66b2d0a4d652a58a6e17268d6672405432e2b9202a5166f50b353d3b578a5045b391ea59128d5c8b313aa726447aec917aa544c901202ada65861bc9334d72bf0ab245ea53859c361643586cd05913cafc19222e54e54414e7250d22b92765d8a8e0dea8fb08b91722cd45391eb6186ac66a8c8c7294195ea34c8f5c92260c912cc4691eb99a813e49b1977595ea547a85654b9a94ab947ac461932bf968a52c44068a5894a9cd645154ec92922e4bf618bfa2869ae69e2bd4553da3351519a8a764bd65f1708fabc14d72689862ce1a7acfefe40cb9206a51a25cabe0e4068650d4e17ab913f4dacc8b8854057a23592a711242a943d48953a659a10781cc50145496a8a4c5334fd2d50d15acaf44dcac99a7acfd33053d8d038f959a7a629999efe2e301a1cd52a45535053d0e1a54b2464acc959e84b6f2f51f450d4e9c9075ca156221a8ca2c5161a9ca7a4c50d61c0c2ce52cd4b15caecaf09b27a8095e4d9935930e1a8ccfe5f2302ecae296169eacd2f5782c523524c38b92a2c49563a9cbb1925d84792e42ac49d8bafc21e1651539296a2c0e3e9e91f40e0e17e5895ec912abb8b84a88fa5a949da4acdea3d4a50c35fd1d3b43e3210383a6ea3a443991a979861f4872cd4b0f05297b0b5997e97aee6329 (by decide +kernel))
(chk 9 5 3 3 6 19 0x015524ca5689033dd0f17e45cc602216d196af450ca6275a25389f274204772da84bf29d0315e50aec4d6b30f619333dd0f2ec954dc3456d0d4f56a4d456cb15dc353d50890a4c8d26d4ecd10f5290345c8bc3c4fa1e8b16a9350887c2d7e2570b47d2143d3622f3543d4e485a6f516629b3129aa190972103a6a8a9994f2345c9d29a53a3e7b84ae9aa114d95ad44daee8a29cd11ee81d352f9c8d12d4bf48e66247332cd3945d3b2913a29c5293653ce57d02654b559596d286729d9499a4a62f217a90f2ec599765794391c84264b525e57ce5235245f9665888d26cb15dc8652f59e90f5153322e85c84b95ea322d495a4299ac45d90299af49ca42c909b235455788b2bcacd461e515a699be45a90a69840aecb1a5f5924c5eb4d47a2c5c5897a4ad8e264546c72b578b311657a8aa8a65761729f09b544a94caee6664c8e1a0f5336b2b1132a50254bb6b2caa6a3c99a294d4dd4b98a76bd0cd5297a0baf52f4a924d7625466d145dbd53269c5c1a6b33457a535472fd9af91a259a3e1335d96699908bb2662e2ccc32333b5ea732926250dea59a1a5497b23968c930d7b15e159bbcae97431455265617b5998a5ad32b228695aa62575999bd54f15e95ced37588599a29092b55242bb25a5993319e9a3f97657cad4a4dd2d4ccb94c57a234a526caf64c2c5e8bd599425f96a1a34d2349b29b332cc53d16c717ed37a93313345b1e762630f31c4854a5eb4d8611759ec664d0c2d49526553b1cad370a1346c73b578a3a9ea1bd53b96ca62b07 (by decide +kernel))))))))
(br 124 (br 101 
(chk 8 4 2 4 5 16 0x1232ad5122a28ad5434ad5451b97afc971aa15654c963e86b1c094a2e8ea74ec97499570f11107f5691b5392e51cbd0e44d0f4986f4d64631d3343caaa5ea6ab6160c743cff0d4d5623453d1114e63e4f6428dc3d2d55b34435255a99a47c8f2450d1f48d2723da769aa8b2f48c9bc2d9254c66b1d254b4a6a270f46d56af163ada464549aa34aacf411ac58a9112a64aad8fa5e1530d3148d838b34361e083c966e91a5ec5a2a7c24694b145a99b1b4b4252c542d2db1abe0e44c27a899aa16cd0ab4a52e539264fb1494a8ea1a7b150bf29c9f8dc361ec3 (by decide +kernel))
(br 97 (br 146 
(chk 8 5 2 2 6 13 0x1434851b13a3e90aa34ac4fd0d89a3cb1236a58b19a652d154647a569f13f27a51a7c9ea3e8a12249a4218b3d539625ad364f070a15a94e52a569e98a23ca52d4438a54fb162e1469490ec52a53d13d604915169b2783abc4ac9f47917518a2a9c7f5345093d89d1d350a393911698ff1728a2fa64ab649d364f076a84e850a8b0713ea3a690d9aa8f2709f6a92627d471762851c9d1b28e51e8b2b03b939369aa7d6abf24e52c156a79fa4f136aa1ac7 (by decide +kernel))
(chk 9 3 2 3 5 17 0x013744c6892253c353d93abc5785794f2786a5b1722614313989471424d25648a86a70fe4b9470b40c2cca3a3c4d7e17ec50bfa6ca53914e4f91e5097e2fd752869b31262296a19ccb62e04e9fd3f668baa58558ff3552d7e8989d151a6a873d3ecc413b4d5fa968989bc9c4d4c693d0d3912ea99ea844d57e9e8a78993950e4ec587b54539432eb17988c526c4e58aa327298a5611e858ba4ea7062c5d539c94eaf16a98a56bf868334c55394d9ba8f0f0fe6692648a565395f14e4cc355b5fc9e6a344a1314a714662a6e17d2b4dd3e53c5c47ab218a1fc9b4d07d23c93a3af448932a793afe2a159a7d2c29666b44a193abc8aad68baaabf96c6c1395150aa727e46d214f9374e55e95b152d8b97e9e82fe9ba169ec587c440cd6296b390cd9c857ac73f2ecd3a2caca294552485ac9322d5392b345a6c9c8d977238685f9764fc6c24d7e66c9c2b2bd3350a5f8a926c974fcbb5ac3424e2e91d166251652146af29c33cc4bf90945214d32629d10310b2128d232ed369395ecd28494a2227e465db54579761535988a1e25ca32ec3595e5dd3c2e36b54e23459092128d419385e90ebb9190f10f38abca128cbb94b167a55475264328eabd0eab12a49d1a2a52845553d5984ac91a4afc9f4f4c750b565b07 (by decide +kernel)))
(br 105 
(chk 8 4 2 2 5 16 0x012d4e851c2d1727e6251e4abf4f44ac344be8a27daabd092b14315668925546508a1428a368a0e166d541d1107d598b344a6293c958e25e93b548523d4ea51119f90d0bb92a1a64c1e629b13993a4225f0d8b9328a88ba4ec54bc9522ea523c99928c70fe1713fa7d3924d8a5397e4ca571788822b5fa4a4a4cc5e3618a97c353d49422ea9a4e95c353d5ed160eaf25e04893a876a97a2c61b2f5f84e616d544499c958e294a7939113454fd4e28c912ed7ed50c951c362f13 (by decide +kernel))
(br 95 
(chk 9 4 3 3 5 16 0x028d2b0d09d1fce62929d8189d9e8ab29d2651b54688d54552a86af46a93d8a851aae4a28f25564a749ab425b0724490a5b1122c649035393214e87a36d55dcbd0e13f98b550d10e29ca3a2a1b432628d83553a6351547273162e098a549d6a8975eacc4be42355434be2e8f87b93a8e162c29a98b1148462a9c95a423566b0f192b9a564be1a8189aa761f271273898b1b146379456495b174990b45d2d24e9e9179689ac3d1742d2ad513d87a2e4f63f110c58ba3e4364f1b55b344ee0e24c9f93a5194f1f46daa5a8d5274c9928b523c63a64a386895c361e29ca316a14ebb43e5e8725e3d8de9f90e87c2d1b0c54352d4ae228daac53a4d9a9b107435255165e2b62e15b17b18ad49c9122e10f0b83a36bd59862a164b94f2f21662c5c4fe1aa5a529692ba2c1d1b09fb149d64a8b2510d4b47383a3625ebd5684e95ac992c9d261c52721693a2e9112245d3a568ad92b2546092dcd1e9313a42d22a355abc35662888ab51e4a4545d946a3c963e8d856d0d1b878bd2d549264aa8af9775528e1a2b4a362829eaaa3cfca1c3ca36acf4206c92ed4e54c22d7b3f28e8f451032bca3192bb53a8f2597848ab4a34a4519669f92f4742ca295e929034346351cbe4e13f98b551125f0d20656e7ea58324fac550e8e15b47938bb57c962f13 (by decide +kernel))
(chk 9 5 4 4 6 17 0x027daa88a0ec53449bab4bd1a32d08fc2c15a55c2d4352b465aa2a6a053a953788cd58a1458394656a6b2386b34b18b39ca5252c838b38ba1655b368a14a9fc2c51d2e07f56b34a18ba46d503fab4b6a959a5ec1c91d0e5a48c10a9cab5565eb361a9acc427248c3686334b36a8a8acc9f8394645d0d0a56697b070a32ce62d5156529474396c9c45d9a86852cb55a055a2444a9546c512daa88d4358a4b54a66ab4a7888569625e93f2d12748d173ac34c583abc9199222d3f8a822c915695f0d9c85d6de9fcc4c553c21f4326d8a56c55aa0d5294a32bd8a47d1623130484ff3b2ad2356848d368bab423c9f3e8a3206792854323d5a21c1fd5b2128d3615a59db60e26e9b50e5b3b528ad1463da468390710e91942ad52b149b2ac0f69f2ad2362d155e2b41fd5a55abc8ba949dcb44b54b479383155aab0446867f56a465b67647cfc5694aa1829ebaa095ead62c5c45e7e27e875aca362a874749e2725 (by decide +kernel))))))
(br 136 (br 97 (br 99 
(chk 7 2 3 2 5 12 0x038a6acd07166c95153f50d05ecd523a28a29959a1214d532428ca52b3489929234ac1b532cd10695a6a1c53ebd2448986a9ca2a1e9592b428a2cb52b48ca793f355e90f27e87a56fd5284ad559fa5ab111a44c845290aa38aa4ab9 (by decide +kernel))
(br 135 
(chk 7 3 2 2 5 15 0x04850345d2b0854f465b156695c640b6cf50b2117e4ba7e4e62f294ac5fd1517f59a2a85296db3523690936a59ee66cdd8a1fa4d98b290bb7ecacb6cd6320cd8ccd462c859612f2b10a6591e9b919a3aa33505e9568ba5c9f576429ac54f75cd3c4fe2b5909b5989b53846566a74784eacd5f25 (by decide +kernel))
(br 95 
(chk 7 3 2 2 5 13 0x02a4bd8392e44cbd4f28a7b90d2f67e59a9641c38a26b36685990254d164b4713f2e55551e5a03cc662f479aa36a78ad8ac9733fa3a5ca741e5e51cd52d64a9f059cfa8ac85351524fa432f6292f4d61a2a52f4354744c9d92b245387b29671629155c8b925d2fa7a4b2b (by decide +kernel))
(chk 9 3 2 2 6 20 0x13528ca2a5e9ad852b236243619fa5e5852f17aa35784292f594842fa2a4d4854b94aa32c2a7cbd3e95b144bcaf146979dd4e12152a1a53a5f614fa57252269290624aa34bd3e27248ccf3f28d2f27d4f190b7a8d2f1159a90a41d3d3e3550d53a2495a4a528bd102a527e3244a2a8f0ce4793f2a29f81895a324fe4a8f578b54d41fd0e6695ec58dacc2167e47a3651a5e9592f079a5a5e4494a8f4844b96a23d4a8a84ed3d12a34953eb914a9484baccb9206a59c85990f7f29e9685399e7a869733910a6aa8e3d97292a467e25acd20d291621176299ab32c4d589a5252ce4b90b362a1a6a94a2448344e8e5ccfd253f853886b35225cce65e2467b14518b39b3a4a91578295175166a2a5214d67a97b14449669f94597c3592166146c5b094e215370d097a5cb346d2362cf44b6a21f483242b348d8a5390d4d891a2e97b15122fe53cfd2328e32122c52d64a4648c9124dc954b452e53ef70976285da6e95922972727b99a2a32b5155351d17869128ca9c20d2e81ace7e15b5da5648a5c869aaa8862a7aa18f28baec91a2a32a732e5e28b0d45410243aee1a126bb5497a488cd95b14cb052a2b635390d7b926b357885107190935494a4dc38cfc694684690e5f4e92225f614fc519022bca32ec9146d14b240c7328c59bdd0ac521a2a6068ab2c2158a2ed0d3dc831e68a8ca9c4696a3c862d1a3ca9d762173f4bdee9b4f90342caf11934e1a6aa2aa74784da7d2b13e95af421506489465d84db153e2349f5156b0d13f96a57155c8af3142447bcfd4e354832d53e11d1747848b144fad4cd57d164b07 (by decide +kernel)))))
(br 137 
(chk 8 3 3 2 5 18 0x01fe168fa5e0c952a1a9fa9c5eabc978bb4c59a3ecb0539ef0d3f4d5147aa96a10e9e92269a3f4728ef729d7a47daa1172f3dc4bd170d494af649ee7e51c4b67e2b556a3a4af74ed6643423ebb22c47aad2d9fb544995e126bb3dc8b2bc7f47946b38b88fd54b510d9f89345c8fa2e979f43e90ab925e8f9668756826e7f0b18a9321d1748af52ebf19211751e7f1f14aa7c8cc527f196a856cfc0bd53e8aadb0a7323465fa11747a9f772ba47819c8f5c6168b956adb0cfc9fa9f239689bcfcbd055cfd538fbf443817aaba9aef6f5967f2daa82c4bd9fa6f0b51d172f69fc8e1a12d5767e2ed478ba1c2467e59aac55c8c28f455699a2b54a50caf91b264ac7 (by decide +kernel))
(br 92 
(chk 8 4 3 3 5 19 0x027ea797e95ba8c753eab0d18e5fbf427ec743e76a793b5fcd45552b4fd3548677151ee59a2a4baac8c8a7aaa86a0c8b9f896d562a4d42988ca5683243333dcfc3ca9445a5c51ca6a29334ac540e33396a2aa9c1c4ce6e8fa0ea34f8b0c54a510741a0641d1551a7e2e13f4508aa2e76a2a3e7309f83a6e9aa3ea3859432674f28c1d4f6859ee9f10e41a56af09f51ca350e8aa728a5862b1f91840d4d569368718c9f28c4bc9142a4c4cd554ac2990e9acbd4f9f88caaa24e7f3587a3e7b13bba89f117a3a5ea32868690a9326e8b0728e51a1651e8a18d4342d2d24ca346eab155f9370a917c875f9214dd5e4d63f0b15e8fc5caa95f2f232aa81ee16c751d1747cf79f8bf3deb625b558acec8ba5f2b699174ed66bd (by decide +kernel))
(br 82 
(chk 8 5 2 2 5 16 0x00da5e92d908a0d153e31a2a13e859464b55f22b0b50ca340d3f4aceeaa2447348c87946489374f95a0ea54cdc95204915ececcd628b103dd15354b43d95a43b35aa0f6812b57a958c8bd1aa2f54d8c98acd27d4e2ac4a946ae936ad055d9c7956acc4da6a1e50f8cb345692122d3f0794ab35369a952c992b1c8f81129f51b1449ab62e9f8a99789bc1c1e4ea9fab4a5c652f5e9374940d543a5e51b14192af51a424965e449254fe3e0dd62ad4fc5c1aa89928bd6286a96325569192b51ec71925e9252f55af79d94ed3 (by decide +kernel))
(chk 9 5 3 3 5 19 0x09a90f1f00fb162a54a7e1154d58a92a7d67174350720e4962e9aa1abf043a2d964fbdc27e9a997374f8f64d50e146c512128d3ead4352f8b89fc5d0b4bd7e2ccbf27d237bd142fc21721a2c3515044a7cb31ee8a91c955ac71154f8f69f89fb15158b84be9651c1c8aa6b1720ef75f843b1409eaa1ed076290786dc427cbe950f64ac648fc8d8e21d0709dab483839192b55b8fa9e4d52d4edee9bc2c339463d8389ed0711f56a0c62c649563a7c66d6623e8c90643a0ed3b1c5c9e8554a74352cbfb4ed32f26e5854e4aa332322e8fa7a97aee8abd22e7b93a5a8484f73d946c70713dafd7aab12a69a2a92883c350b4549565ac4499561369dc1c7b48e0612a4661695a4a4989ea7692c3d56bf21ea759822d0e465664bafe2e0b3234dc9bcb427e919ec91a1e1ee7e96aac515354b4e3170715993656a5a874ac641c4084e2955583fab43889d9c52ab328d0e07b38aac874889540c958e126a68712550d4956683afc1ed37a2a9a13f4de47451399fa6f2112a9fcd61a09b1fd0e47ca322d5648532ad24416687a6d5683a2e23eb348d0e959291ac76489ab2c56a1a92a6ac75885592e8387ba6f0a0953d9c4ada7e910599c55b9aaa2a6a7a42c7b48cec59946498ab3a94f458c93512e599455660e9529e1abf20e41e324b85dd15355343da2f0d53b1d7acd (by decide +kernel))))))
(br 145 (br 101 
(chk 7 3 2 2 5 14 0x10d1fa9f09d4fa724aac4b31213b890a6ab39de1a4e54d3f4ad4353b59886bd5352749dacefd4fb2450529938869dc21af53c9fa9f589271eca8cbc2632581a7a28c5a64e7f2ed2586a7d2109ea9ab3c9d3b8690d90abd922ed036ac1c26aa76a992135b1b255f1f15e43a3e4f82be6fb188ca0256a4a96aae3e9b83cd253593b349daa69ba4f1327daac7 (by decide +kernel))
(br 99 
(chk 9 4 3 3 5 19 0x022a938869ed5ec90af2ae7e7bc2c58cb428e3e27d4e334835d83360241a26a12e47f2cc51a9d8626aa3c7ca18f64fcfd2730c56a564fac6162264da7ea7a9a9ac0413727d475926ecd27f13a28337124fa9e6b0d64bf47e8af256584d14652b8bbf5860dafd5253164ce45793e1faaf618a30bb9ec9fa2a4eaf5ea3e12d8fd8c8b2ec57b0e2e1435d52a57c35930728658946838272a74fd5e8fa8acd146838fd2a54356cec47d3566cc450e7ea38a38fc4d93251255998a4f84d92b255855a28c9f2b6321518ba87491179aa7ea1c94092c7c6f338f7639cc04139624d2955252b2f4ada2858cbf3f53d3b2b69a193b18b3d8e9a9dcfe4a1471f2733f9ac659a41caebf5434d4379172f5494b54f4ae0e55a864acf6cd10b294a2cd5494ce3e3362e0df174591f9693ea324a28e2ea1a162b52d83bde6245d07117a7cb44e5478ca163fcfca320e809074054ef7619631879341d430de4faa2a31222853e56cb64e2173f101139559fe7f4347c558aea3a8c94a4e96d3e26d5 (by decide +kernel))
(chk 9 4 3 2 5 16 0x05fcfd033b090242a8cb1b78795bcb128e36335211769cd0c287614dd49aca429299b1b9f85a98a5ea152110d9a98a4294efd3552522a4294a9c94f07c9c8fa9d4dc9ca6a9b94aad8fd294ff1b62a4a2f572a34f8529ea9f053bd53e13ef5335929ec6d3f2729f9014f5932f0a52653e2a47f50e7f2512e969464952d4f5524d897818489254fd8a1eb1b49d454fd4f174f97ad57b814ec981a429c9a24b57a958b79aaa721d772f25e37a4f4f1fa8682c8ed7a92a7a6a8a89ab2f28d2124b3d81862891504fd4962e6a97abb2bea78d8a492f86a430b3546aa9e4e354ada8e6acb5257ba7e0e14f270bb1fcb3ad90d53a03171392864e64cbc44ccd2ce2f2521a85850a6a3f91953966cd127a1c4cb18b94f324a797bf45493e52a2e4e4914aca52c64a5417a94b17689660d6bd4e49eca46f6290d4844850d4e6df175382a54e59bd54592c1c4ca6a909ee4352b0b2b3839ec3f54e29c629de1a26e9a9347122e97c04a75e82471e770ca7a98a8a94b176889a9220ef015ea2aa51ea52a2a314a541d39454fd8bb45254fa8d5ec3 (by decide +kernel))))
(br 139 (br 106 (br 137 
(chk 8 4 2 3 5 16 0x04bc5f9ee69893952c723e45afc2cd4e9fb4d92054d055d2fcd3bfcfd4b50d7656c5751f3f296939813367f41a3c94408a4cbcb34fda607ea1ab55d29c6991623ed35ad5392accae95645862d755350e4b3f638314a734e7f257bce424b5d4e58e69845c94a74e57617a53d144eabb254e567292baa18a1a02b5a8ec727ebf202a398e5e92f5fb4c31cbfa1a8eb0bde8a5fd4151cafa8eb5ac34593869ced5351673312a62c4c52ce7e14656d31b58b35acab23e44a8c4491a3fa3d4ac7569192cc59a045beb62e36f9fa9e51a95315d855916872fabb2457f2d (by decide +kernel))
(br 97 
(chk 9 4 2 3 5 16 0x01123f8faa50fa44c5546294b0a5620253a7aec5f17656d2d52a4e6b97a7c92c1c27d395294f4e49ca965a2aca32954592bdca29ea2964e50c8f113453d5190c946e62a2873275297aa0f2f4392f204a5132529522053b254a44fe1e13f60e6aa8a7c9aaa66294bd5ee13252c95013d492c1cb1a7f190a5d36329aaf59a10a44cd48f1fa7f1ea810ff1551a9c5199a2a52d27e8e25a55b1c2666a40a9c8f122428f29f4c512204a725e4be1ea927d2e11e3c9474b8aa0e1568097c1025f4bc3c8306b979317ba7c25a811dc7366a3d4aa123280a6296945233273d45191247a97254c52d4f8489b5011464792e4888f4caf4494a7314873d485368a31b49d1e52f4b8734785d265129f9a88a901989ea2629d928fa9f6482b73529d2f1908f27ca34d51248c95072025164b1526a48cb502bf20292873538a71fd1e23c8510ea124ebf9192f49d47a9c43cce478fe9746d0766849ce616c574bd1d0b13a4b9fd7eb3 (by decide +kernel))
(br 105 
(chk 7 3 2 1 6 10 0x025d312b4a495a4a8b1a556198cb5011314fd475f9525895b2512f9f94650828c9562a7d664b43cabb2513f4fa542553f195688712a254c97b8bb27e5ead2846495a4face621aca113eb32b41629f95a324492a12b3956a9e4ea5 (by decide +kernel))
(chk 9 4 3 2 5 19 0x021c4793e731ea1fd9a4398cbd119398b28a8859cc6356ac420ecd4c4c6a715a3994e378c72027f3dca73182fcc43193f072864fa5deabf13f92a32839077ac0c15acd3dc8905397d9a6739a0614a45a7e5694ecda189a8f792b342b4cd274914b4e63f87ad0cc64786464e9fa37432fcc5150fd4aa0696a257eab0ab2352280a2a3249119a4890e3ca5c85832a563292a4ea54555a1529f13e9bbd527628f549d4e09931a7c3fb347d51ca2ad696a441194c5169698d9a8919a3195a2053e974557ea308756898912a1ab4ab7b8974d562152469028925c6f518519cd4e8315a8ca5618e4a8788743c4ae5a8cdd44788f3fa562554e43d2c7e8b688d4156a8dea3d5195241a52d254794786f5190f4b93896a966213f8fbf50b49c0fe354e4a393c9449d4aa3a9a92a571910e22c9721c7f25556a0cc4b1853a247164833aae560cf0b29e1f352621e4952247156a572d6685368e37a4f1950464cd49aa4e23cfe5593a5751651c9428293a1d5a9a9032d28f1b08b46d2a4c8ccabb2524a8d927a0a555a23c43c6e1e5048fa4b0343d2746d3ef55facc21d2a95a620471c47f18c9aa3685a05669524418ca392a6428a62ab5f9454652d25a95143a3c955a13531a2ca310739b1cb353847ab45591aa7107469662cd0f4b27c12a7321d66b10b122543234e64f89f43a8cb184fc0d439f82c7129528c9f1314aa4a995988722c7f40c7e9cd438384b20ea1a1d2ebf7a8a5a7f1908ba5ca426cb443c953106f4492a47c514392512a44c655acd0731fd4366a9d4abb (by decide +kernel)))))
(br 94 
(chk 9 5 3 4 5 21 0x049cb156422d0e558934fcaf4a5275f97715172618406b2b99a99a12daca9ab933410ac54991e51afc49d034fc869a30f4066a8c8c5948c596847dee56c30ad19ca35c85fd1d2b4fd8689b4c6694e31e26bb4b89a9024a90b43a26af28285926939416694189afc95a7eac96396a8253e5253c4b8ceb90d1a8c355b4066ac3226bb59851926792b2026b37c1a8ecf6326a56ced2b699621274328ca0aa7455fabc419464687324ca35f9660534a9466f20287234932b5a6b91a212e8f28d7e2fc832c6a5acc4b9a6518ceb99a94e9494d11ebf4a4b195b0e2a18e939864b5194a44590ec730c7751b148f0cd61a26a70e68994628c674ad8669ae4a085aea6a0b1e5a94a32ad52bf48593e3786d1cc4c889a2d5a9715aaf4989751a5a2b64794f3514b49cc52e4a79aa9493cc42fcd19a94d29480a1a68d65fb0f09987cad86294295fb2b13f44e5a8694d98ab5a612a89abc28c994d48f29d2e28ca72647d52b0d772f26a98a5a1294993e58c9d311210f729c8738c353111eb99a8adcd5fa2e4659686721e33a158ac3598598ab254b3399472722c1166d5ccc43f4a95f8ce2cd5e1d54653b0e2a1f49327cb923c336563b91ea752853c55350a362a95762e44fa4c405865c9b4b322b3107d2553e98a95a71b1665048d21d5a20c69a4e565d93e0a3909a65fa3f631272b17e53d1c48acc4b91f63d3d7214324cd32ceb3155154d12d29d8ea59886898a5cd64a559c4dd4631eb29f25e1c4876290d4c54ebb1159487598a5b4717246d7e97cad862e425a3947ec6a340c50e2a8186f24d2b4655ebf9d8acc3519484a6cb59b07 (by decide +kernel))
(br 97 (br 131 
(chk 8 4 2 2 6 17 0x09f14657bd462c54fd085455257e8a326eaf25a90a75ea10afd14196a6295a5ef5485150bf86a428aad525a6a64509665f85fd1c2caedea4e8a3ded395654f29eaf628408db4d1ea9d2356b290fd216728aa5290a4a27eaca629ccbc7aa2a92a8d21274cd5391e286a340d3f15244a1a90a2aaf5f88f2149317e90a4a66abd0359b24929ea4b94e27c9742a5a1429927c852064fa9e5e1253f4ce11246b0f1bb090a9f26e8d89f4e5a292abd460be854b59a24acd28d1ea52b24dd3952a4a27c5053ef590896a32a53252566b1c52a5a2574d28e5dcb5217a82c906818aa4a435250e6519522948d2648541bd51953852a4ac75c8c71cd661924bbd57eb1 (by decide +kernel))
(br 81 
(chk 8 4 2 2 5 14 0x10151d394a425ef54697e5a93a47b245798e4f8c53d682538cd2d49f3d5322d4f54090d24a7aa7c4ea9cbf64a2466a5a314b59c9ea31c794e4a6a5ed319c5ca7dfa970c52e53e204c95f94e1d4972b24b91a5ccd42edea62ca5fa2c74513ef523657ad4c592c540769bcd52d077969eb1b0772266b394544b8fefd0a6a2c953e1157e8fa44a6a9f54863d3d2f1263f8fa1f4a6455129f23d724b52f26b392444793957b34f505f4fc55a2a5 (by decide +kernel))
(br 71 
(chk 8 3 4 2 6 17 0x04365e9f31c5397298829dfb354a52d4bc264c98dcc5ea142851329d0a79ab364a2849fafd6a6d236928a13249d08d4c992a76690a13e99325ea03fa066abf3256a892c419ac948842a5a669fc9a9cd624c8792fcb14e8931fc204992766a94a9b255aacc56e6a264b92844091a852269d12d7a8834293ab17ea5c46846b24a5a84b914d505ea2cd72b17e8b15a8325fa8524eb592c5442d3e40c812bcd668a5a494a726a96a6292a841ad4f2258f013449ac659a236734642464ac712241a04775888cbf46395e81c9466cb626a5 (by decide +kernel))
(chk 9 3 3 2 6 17 0x0c71dcaf27cd317f7a8c76689ab34448ca3ba9686a713e69843cf754cc43fc54af22686bf10e4f8f53dd133395eb304ba847f2e43facc50972a5638c52e53e0931fcb639c3c9f0914049f4ca5c27d32d35f829497638994a55ea10af274854ba2ad12e43b8af2752e8a86b21e854fd4aa713587a2a578994a53f4bafe862ccb909aabca74b8a1464c55289759b3492927a1c4ccefd053cc66a135509125397f0d0bb368ee95c959a5349f4ac80afd6a4c53f52c9fc3d2b7a88125ad14947aa02a7528bf3d50f4e4077409530b2ed4226a995f90a2fd2b464f55393f56d72215192e5624e58a970af408854f8f50ca7aa0442a7d4e29a675c94f29d8aa57ecbc4c66a10d539433509d5366b3117e4fc54b4a428913ab37a94d4541c55e4facc3aa024fafd6a07144a62bf13f1de06a76689b8be3f8eeaf0f2a73354a1674d49c9a97d2fc26f0f53a574d9892b29e52f50fe43d2b324915f864bd4893153e3d4b15389f29d4b251214c57e14ab353b34689665f8bf51ccd56c17f514cab7311eead94e2fc874cacc5397e899a9351d49158c343a99248843a6e3fd347d4f94a468f5294b153c550a24aa4d1d2956c5255186a9d4f13592972a7a7c1ea874f96213e64956855f842a1c21532bf2c54f15043d2562a459224c43a9d3229c9f5645fa766a6681f4fe53a9e8558acc4096615e669627353896cbd254fa95fb1b (by decide +kernel)))))
(br 100 
(chk 9 4 2 2 5 20 0x00feab28e62f508d44c3411e8b28cab7aa769388757c5433457a9a9fab61b39045a1ca32be2a272a2cdd4a15352cae873342b90a8fa8c4d5ea86ac56611acd27c235ea56ac459912a35390d89bf40ad22566cd1528fc4efe15eada183facca92bd1e23e632a4af5184ca1c4cbf543166a92d6a1abc5694aa7a988f28ca743495095598fd49d4aad588a511228d4aad4fc942c48d0e657ab5ea22a8d494950f54954a6692557ab5463f50b4c40e68f588a8a4a6f4a86f51bd490a6292b3444abd67071ea86a265144fd8a4fdea5264f2915b42a0286cd454a769a85d9f8fd4d59a16245a3e260fe49dfc2c4f239a3e4e21c935783ca7ef54f87f2448b2bd472512a5795312556e7e9a92a917a93566c6d6614d56a2651c342cd5a2cd324891e4e93f254484f9125992727d5a1e48b224a92751e3349d2454725089569133d53540d0f4590d225472f14d0a7a69b4b37a89a9c5535059b1b9886294efd28c9508b7e822d6649c951e1e47e95a39a2c93a188b519250fd4295ab127d3128e36f51465050b5691eaf8a9250872448f3f8e65783cd4492c6caf498c71fcaf46d46f526290a4acd83afc41cfd2946728ce68983347d47a272519a89bf5075988388dcc50d167253e91b4d5254abd44792f225322552583b343999aa324a7a98a7e947135faec2cc89868113211b69a3eacca71214bc0a7214f92b3b49e4aad051963255992556bf54a225272949784945f449063ba7d468db14125a28ca89043a24657ea95468d8fa4cacd0711551a9a94a4223e49d141fca73b92a1a294a997ab55e14159a629fc9429e5e92c3626d3 (by decide +kernel))
(chk 7 5 2 2 4 12 0x02b4cd11e4c89f56a2ce6558bb0fd52a2ab912e52a2a93ab5460b25d95afd41d662b45dada4b682fd89b1c86a2a24d0d53449c549f56b4c24e9334dfa24cd38384abd5275682eca647bd427e8796a53075987ea5ef52d626bf (by decide +kernel))))))
(br 151 
(chk 9 4 3 4 6 22 0x0aaa6b0d28e2b60e24e43cfd5e2e4af4c65611ea523eaf4c53ebd0358e55e07b1c93eaf4855ac927e22e669392121e993f44eab52b499a625aa0cfe2604da5e9ea2ccc43d355c84ea5e4e4d90749d5ea2a4c15b5551e7e4391626ab9516564fb4c4987b2bcee25c1c99c4b8f683ae53ea326215a4dd967f135e83d61e45a4d1326caf04fc9e62a31470764afc1127729542478a53f5a2284fd9f893a8e97031489adcd5494c521434c9939dc1553166a90a1b274ba7c51d7a949924f89aa435515ec92cb0d4ccfd7e59d3f27e9f292ad9a65ee7e3d6533951c94a42c98390d4641729f51a7e4cce529325ee1fa5ca5c434bd83b4e56202bd3d4a484fafe4e68a56fd87b0c5160e17c9b14a68d254514ab943d86265292c4875f858afe26bb027d3335ca89aa4541a6a521ddee87840a7c3d44fd64bb86c1d62272908994ee630d4d592cb0c94b60e1a70746c4b85b24af74654e629130f61821ea74b51943b0d76263652262609d4fcf725e1ec334c61c6461aec12798afe363d49287aa7a5b1ccc5bdca55398a06353d34975fb0cbb1227aa624bb2e1e09dafa9af517628987318ca7e6a1375293d24e9787b0cbb34c93a3644d6713549c9d299f91f4bafc9ea3e2b4a922c24e4e4593666afcd30a52864e4da8ac32ee4b078184658a1765393ead98a76d308ca7d4e8592e2069366afc284a94b94e2b31b43d2540d7e43c2a68a69c960ec395896c4d3b49cc319a4f84649d4fe4e4fa06bf43d8630d4e970da4ba562333f10126a49a9d8645c3c85a929fc9d1313593a8c539169ac6d7f312b46189f9895a7ba26d309892ea787aec939a65d8c52630f24e54e1f1961c1d7ad5 (by decide +kernel))
(br 133 (br 106 (br 123 
(chk 6 3 2 2 4 14 0x04b4ad08f1599fdc42b4b121cab9faa7395265a32455ce49b95d4de624c626ad94a1ec709514a56937296397e96cac12a66c9e5a89986bd (by decide +kernel))
(chk 9 4 3 3 6 21 0x04d58a5ad2a9126b01226ad03e9fc8f19c9721d5aa493526a7f34ca352602b30b324d2e3d9572b131406b2284b34057e2265ea9aac959224f5bfa3c2468e64afe92568bf30cab959152534b1662f8874ad1f3b0a1cb6e29d8bb4e4ada694317e43b4c378f643a7695a72b394bd494a562525e9565fd0e6220256a731910f154ad669b2860bb9aa569de4d66cd0a5629421ed5a9c84a91f3b4e498ca49921d015995727149b08fd9882b4a12249b294a659815b7bacdc4bd4ed1f619693b2f63212d56a2c2b28f3165abb11eb325a9b0b6cb6feab9c9191933125b3923e87130ab26c972452b23d424a5154652b59b0e7e10f13544c3564968a161dbc4e536698ad4556624e98a5295accde294b32852b61cfe6ec714651c7aa5c9b21c9aa93274b44fd0ebb59a5624f2919b191277ecd43992e3d9a62029ca1c692652b5992d4dc59d252b1a7535294554d923f539a38cd2fcac8cba299c5eb4e6b312da17b47669228994a14a4797f631472b52252c9caea8f4b3dd6c2ec954c50e9399a9d95612db093626e72872ae2615258899529eda73f63c7c4b92d47d3752d3b0874ed194542b4c97aca57e61cfc3798643a932759873131a494b330bb34dea2cd373f45498c6537149c7a8a2bc7c8f94b4b5673b0ad59865a44b3a4c9cc363927334c35e83d56656b1c23e1be7ec74b5ea9384ed8f2d98a548fb34c319a61afe570702329cb349529a2aad07352a2aa1225564793b23ca5a56f52c5165352b0a943cc49ca3225662f52fe2ad3b9587b8cb3527599310bb24cb39ac644c51959a6649bd41677f4066b275f8156cd4ed661565092e489325db3450ac58e5fcd59613f4acce4bafc32d9a5ed7ea5acca912e4391e23d4b59b1d870f (by decide +kernel)))
(br 101 
(chk 8 4 2 2 5 14 0x0091505154c84cacc8ab1f211028aafe6a26a50abcbf34653271355064e8ca5290bdc59a2a4f93950e430f07aa932723c56c3d8e21a9ac9d214f92954d1913925549aa9492d69a8cc3429b2786c860e2266695593a6a7ab1c96a329c95af71ea9f23294a430f598a349d474ec69976bf23d372769baa6a1a26a3a4e69b1c49dea5a92aaf09f3c95e63c3e2ab123e938b34c5159a9154c6420f2a32ec2ad3b47bdc51d534ed43988a4c9d2183afc4e53b4544ed32b393abe1ac9 (by decide +kernel))
(br 131 
(chk 9 4 3 2 5 20 0x086bd52724e49e568ca5290a4c47c94a4f497aacc3d8fd254ad23c4f91ef53982953f3b1d4a1127aca42ad5193b15a6f59b1c8695e7e8ad14d2455b0d93b4c175331d52947c51b1deabb0ad1bd1963b3425681599464f92b13f4ed5a95abc4dcc45c53e56a5727498615164ba4c8aa3ea314699b368e15a4fd1f4de8aaf093a4d5a43ae449d5e47a9452cc417e935c94a5155f2b08acc54f47d73476992b15a988aed3102a31469f638874c4c733576bd15b5285361aa4d8e6256cb9a29552925f97363316822934d172b1505299c8f5142992aaa48a6d561a18a5cd662a25b63a0c9c5045caf555564a54fae32112d4f923190a0af6c6accc45298a7b99a8c94d90ce420d3247aec7b8bd294c55dab61635b9cca67e63d672525289923d715d92d596ab3f13f68ce413247aec919f95ec7a183165b4d2c4bd5044e5ea62ca5159b80bb594a5ea49d722d6acd361b3f2bc9384b98f4d4a5715067e2655f210972bcb5316d64868294ab2bf14d4b94a5797ecd958bd2c49f9464c93e2fd59989669bc545f94d2ee1b2ba3b0c28dea62a920bb28cc36394109b4a8df3f4ed2727ebace56654bd4c52f456d5652252aa9533f4ad49988c7276b32fc954c42958e4d93e579465fab426d7e3155ebd8a8619a7312bc5553b9ca9217a4a9464ed257f2727e69a4e18a4a9a75954e732b869494c4c30bf4d8bf2cd9a61c3642c9 (by decide +kernel))
(chk 9 3 4 2 6 21 0x0b321a21a94bd5ee8fab4125662529394689bd493a6ea38b344e7f0d56b1cbb0cd639ee31c17289a6f595358f0d56ac45298f26e5ca7dee3d4cd63b0c15a5c9374b0978fa8c2b547273349fa3e47a63132568fa6e9385d93587bd4478f6b911e5da947a94aad599a62e51f2cc9ba4ead5182d64594647ab4bb96a4f5945456d0626b113b5999a44c8928d49167358fa2a4fc3793255ace4e09b8fa9293a6ef594b258e28c15e5ca5d67334878fa96998b987cd49a8ce2e47b07b4895e66cd5472744c28d275c99a4c6274712e13ea34fcaf93a4c4553f24c869679aace4e49d3f51e562ce3e23ef527e49c9e52c9021d0f4ac7c937aa662aa95a4c2f922435554aace4e04355b3faca832d53d474ce26b15f92d4d458cac98ca40ea539f8b13252b479464f88f1228093e33a569712ea35f8286d64793e972cca3146a557c9c264bd4397e52cb35342e66280d3c5c9664bd544d50e5f97a52d24a4d9e4e4c5352c6bf0975cac65614331316530f61bf4588c3252a5959921931356821caf49993152324c4c92c62ac7053d7ebd9895e588263633991e2bb1cbf95bf61e20256a1e28d0f5898664b1e6e11ec7146256a551d0d5e8519ed92253314ad2109da4d4796a52bd126b15fab5ef43 (by decide +kernel)))))
(chk 8 3 3 2 5 15 0x00cb2ccbf40deb074551943c87a07270bf5ea07132321035990363bd459c4c8c91396a953f8f89a94959a069fafc4c62a8ca26c79393d40c48a631312a49626a58790f44c89936a57baac52e6e93a564fe328f94f47e2649d1f44d7e08caccab23cc52b54a89b1cbf87898c4d0f7b89b17a59a5a45a4ccb31e0f3b0973aa0664942598c546d03166508b32f54e4bcf45e966bf8382fc874b8bf23262a5d134994e27497294feb323262813a718c98b6d5f89d2621cd0a4ea1d4e89af41048c9ed0727a9743aa61e1ea4d6328716693a1f1329c455427aa4a8ca8d8e31c286bf032fca3cfc4d5426397f0f2f5eec3 (by decide +kernel))))))))))
(br 127 (br 101 (br 124 (br 131 
(chk 7 3 4 2 5 16 0x0153368fa4fa56bf06193f1b988a3c6d4b95a832114d90a229184fb14d148d9b450a292ad1919558f891a36438955d9169f116b7226a728ccf30e6250462b0e52fd12352e62246959084e6c6a5c8c48d4f1f7e895246a727caf28cc3668a5d04c32764dd3b48d1fb1a96af246bb628a0c8c89a4697b54a0b15a73d1162568247c912774f2628fd044c4794ca83236a93d12a56d3ca366890a7aa1335872d (by decide +kernel))
(chk 9 4 4 3 5 20 0x087a36a189555cd457a8e539861519aa369555bf4ad514b51514d59a97a7a56a971d3dc5aada5093248816fbea1d923a92263976a3cc54946a565249531457c2cb74452166856d7c94d0c951474ee622b4a11ee5dcc5234ac9896e47c3ebe284992eda6141574ad7ba1f31a1b55510c316c9b2ae0608d51936a5d4d9254d03569535d853c0c7f2bc9bd2cab3de56c59e8286cad12549ba873d1a6459425f95760ca5aa35f5b8d1544a755851d7cab61cc451e96a2a72a894e21ea75595f2b0a798c6dfa28491a3697a522bcfac512ad115750ca7a4863a97431f652556422ae3697ab42af5362853a6efd91a5e4be8622da73d8a895a62a13445ba862247d4e66268ad41434cde68a5ab353d27a46a864dc3f8bb5f27a22eab290d698a656e6489cc6ca331cf755ab63b130855b9624faa21474b53ca703debe5bd2ea71317e5496f036a84c6a68893f4140cb72ac50cad7ba5650d518193ea76299546cc714388a4651e62576528da9c255565b89db0aab2de724fb45fa282cd0952459a29d765892188cf48dcc4a111146c8710e9f53b14a7a228dbf45d95e156952fdfa27e36d19a895946c5284d15a8264a5dc67b534bc15a999ea9268cec0a7b8bf67aabc8c6558b41187b1941526473550c4ed414d55ec72764fc6e2a14752e5295856abe6f554d44d533514e410a9944855947634e49f2bd5b3d206a8cc41f56a9ebde3a46d1504ded690d4d1b568d598a7a9911b48daa4f9563ea7a98d065b1f (by decide +kernel)))
(br 104 (br 138 
(chk 7 3 3 2 5 13 0x01f4aaace3ed3443c835494202bdfa9f50d571f41d2b050fb2913733d331d07b8289346e3a24c8724687a2caf46d6e2bd1b55ad4253131e56e4392a4f832a628b1fc91122831227921c94a9a8daad32ad (by decide +kernel))
(br 130 
(chk 8 3 2 2 5 15 0x0809dca734d1f10193a7653d019088ed0e6e4749f8fadc9aa564ae4e45a6e7bb0c4f97680a8219aa72fc53aacf795880987510af5398f2b2a3278e8b3a3493956aacae429bd3424e6b1f53e53a3a50c9f22cc70995b93e579ac50d6a4c92142a9e0214e33cf5295162629e6e29cab50caf95863d85574754323a81ade3e2529ed9c9ec7ca15dc8c2ee4694a4211a539263ead63a2d47d4d447686a2a6b278089a8a1cf5352bdee2554f1b48c5092aaac844050f9ea42a2c9c549425782bce2b553a6e4864f1d959274ad3d10ebb04399c754aabc0baa94f51a2d54e5093657c763ecf29a9ba4e949270d68faed5528446e428fa7d6e19aaf08da0c6d8707 (by decide +kernel))
(chk 9 4 2 4 5 19 0x0246b6891b351a93bd414387c8deb3d19a2caf54f6462de0f210b72ee4693cc45d9564e4bea43554e907b688d9772333e7a16e53bd55d273450995bc1d9b291ea9e82dcab48d2b2ee160fb554acbb8da66622352b139468fa174ea41a565da645595e8da0e50b36528c8999093b4d26287a42668f54851f46d5614e4a9432341c95a268da464e52b26267aed1af594ad491a5e49d234e53d0af91d0c48d332f87923224908b94692aab8d90b484232af29d0f31d2b47d565dc8c896696b350949d68aad113a29ea2b52a13b2349c959ca3648ca746c93a372b19e9e93f1f0bb91a868d8878c791aae564f63e8d9abf48097e2dd0197a42554b529cf595829d332b3d42bf1f46d9ab707731cd67eaac46ebe55ad405d9533d35a35ea5a93b4d4493915a4ed0c9ccdc2ad43568fa1d59b45050e7aab66cd42a48b359760d6a1a6ec34e8774dcfaf529a9c866a9c9ba19428f9674ad0346d56b5919350296b729cd6994685f24c468bac34ebd4ad069235215bad66249c224751f48323c932856a47d3749d2b46d3a4cafc22c9d4695e2629aa35374e56a50c859f1d (by decide +kernel))))
(br 99 
(chk 9 4 3 2 6 19 0x024298a763c91551aec27c792891543ab45fa848ea5234d2d50cf54a62a1214fc1490ca60eb125a45531226469bd461f4454fa8d2555e2bd9a20c699129f23e8d26d1321c919e40f70191a06316568990e6f56857c4d23548b90fead24c899297ea4ea1bd45690ea1c7c0fb2d47c855c9aa42c8d083969f5eaaa8519bc9f56889cadfb0715a1aa8fc54cd4d6932358d044ed2b43c80c8c254f7430713d5079dc4c8aa6227c7b524a3190798ca22875688941d42285433f44a686f52429aa5f1928a8a93910ead2852b486c25bc36a86332306f89a76525193f50591846ae4d52b5153d5231eafda0c1d628b2aa43d072ab199d85da3a94d2d0f8988ea228910f15297134a686405294745699b43918208d6438f2ad98adc9da1e8ea022250395895224c5898c59186292a7598aac8ca3e8a8930569527b1bc9139946562848d15a50a32cd256468986292a50cad154e52729280a4f23828f547d1348c7a90282a229522491474a145444dea8aab5564bd432b44869294855ab495285298cc8c5260a8c95a7ea2b0722af558a9c19b053560e8a847529486ab151435562a54d153353991c7c21693b564294a22a0a2b07568890fb074542050b51c8c54e3e50cd45fc9d43090d163a22543a6893d160e96a46534874862aad8084b48742d5a0f75690e5d894da5192a57c216ad809474d49e424b54d4550f54b552912142cd35f9425486ab4c8b216f756c74094da469424acd66299 (by decide +kernel))
(br 129 
(chk 9 4 2 2 6 18 0x007b9eaa214e54c15352d64f0f0b530cab95a86a79fb1b10559e8e53a5e49cb75cc4bd865b956899e92751c9ebdc7b95b4154656506871d286aaa16a4ca43dd1e08d95b14ad1428953857ed77f22c475792d64f434dd6e11f4721c205275f881479761768f43834a1cf6b56a854a4233d1ca3949478f3371119ba72b749cf729c538d6315ee7b61c6461a6aa0a1629b4194849cfa414912ed2962a9c58a1c82a52b79e9214bc7ea9c8709d53cd69e5949ca7b0542d299b89eb0cb12ecb721c628a1948a12b562156a18ea9e3218a8ca9e57231398784756a589324acf5494d64e475399589394e5b9fb3d1fb4f4ad3591947099a1a576b94864e7b674ac95d3d3590847a4ebf28c58a2cf7047a2d2929d3a1024adaca1c756a24e9592a5d58bd4a188f50ca74e9294e5234abf45a828cb2484e243ad45ab0d3a1174323d5222d3d2348720d4251d2ad58cb3c5396aa7a728c85251958a72a72666a2722ae32a755e3a52652a09051555163227b6182ad5291229a9924ae0a5aa9c992722d67a2d5531d67c7c46d0f54923ae816aadb2943a6c6d2b57422cc3b2c8d921325a93b270c397a96a196e5fa7b0fa09471862de1653dad414f65214e6d574678c350d5625ebf50d6e53a429d14d13b2951d8610b4d50d6e3dd4f51d562af4d4853d2d34b50d474caa4504a726c8b50d1f648ea29d1f5b85b93f7b2fd0b50d1f4cab42deba51d1945847aa6361418fd5d1b1175d1b5ee90ad63a132459524a42373a2fca946d329d61976f59a91f21e214f561abb29186558b72ac7d0b77aa3e755fc745b95b417e895a1ea1a9c19e32c32ec576325492b2911b2ad4e4f923aea52c962cc42acc92642dc6195a5baa6522a5564c8a957686b58e93d475fb13 (by decide +kernel))
(br 154 
(chk 9 3 3 3 7 18 0x043cbb1a75523a4ca7653c9d475aa61aab014dc164bb91a7687aaa8dbd4146d55f8d54056a509724c9475dcc44697233cb12ac9ec9c8d0ce46c6cf75a87b4ad2317e57b3cb1538a5a8c67c3cbb11a58c54245864994ec52748ea626790f52c834ad865788f0a7b1aae96a96bb43cd330e9ed58c8a1ad418d4382829e87978ab0ca19054f4f72056acf808fd274a753c46c8d3190f7ea0a94a56c323691a56ab2c5ea23a2aa5f3d1948d13432a741ae4610690b0cbb46e62f54caa45a94e4893b464996a882ac4992ad0f2bc879191f4644adea8f91947d2b5dd3c8dad59e5053b21cab4a4cf0bb6aa64b59885ad1cbb29c9ec842ed0f5ac662a951233390b8080eeab2eecf234bd057aa6e98885a3a5d9ac8f4c51b0958aa631f24e2ecaf6ac04a14c8bb2bc4555f3721ca1246b1458314955dc8c9346d4e4bc206333756c88a0a29e1f2b1eaadc6c6a9ea5098b23256518c3bd6362753d7ecc42acd58cc54284c591a628aa3a6ac9d869f (by decide +kernel))
(br 149 
(chk 9 4 3 4 6 18 0x10141c7d20e3fa853118667a62142d530c83b3d31afa6cf7033d31a5d1d376ac6442a0a62841a3d4343dea29ac511b5ac7453bd66206f2458b412d482a9e0e129a58330f70f2660aa79190f2d4bb49c990c643ca149d1b8293124d137ba9c8c88fa3251918a720e0e13d32af6a87f47487a364494219c149b94e29d233d942244992348b20ca14160e415112347544abc29d432860abf6181dd5ec3264b509323d6a4c532f748d5641d434651f23d620c71b2ec53e3620eb55d8a7878b57b89ea5b0193c14136a124cbb909627bb559ea915a23f5324d4e29d3d559924c86abf52721ef54a66224f053f47aa9c58c86af0a720ec646cc523eaf27b2754682d509ba08731fd273d50553b260e1ec324f61f1fc670fa89a86a8a530f06ad060eaf918a59ee939228d8f50f54ccb47ac66e288a46d52d5290a1abd6a5395f878a78da9e7b8afcf52d93c159e9524e1ed270bb1ed2753b569a2248b4182b4a94598a892ed272c5262fc7a91a6292716c3d5b127829ea7f21eada2c0dd9a3ca0a33abd8603f4fa8358d04a71864c92114141c2d1fb191613c63a5abc24e8266cbf2bcc561c6c3f916bb8394103cb0d4f0f29a83c6c6a88cb0e9b271aa8dc7662544fd4650b47c7e9aa4c8459f4c5b18d52651d4154ebb20a7e8fd58d5153c3e469f (by decide +kernel))
(br 152 
(chk 8 4 2 2 4 17 0x047e261b6366791b97a161769ca035f284a92545d94669a650f27e462d64e25a7ad748aad676d52368a9169681c6329d3241ee9b1bcc9288c2ad0c616e8b26e7667aa41774f9d94e61a7ca10a753cd2956ad9449c56c648091b43ebe53da613e5d95a718ca2c21ea39c632a913e93a85aa08d1c4a94ed0f28883c6d0f64a7d8b4d17548d6a8d9aa4f53751d792dd3246d4f5599ea68a7a971b34c69bd48d8ad4cc4d161537ac6d2342d3f1d (by decide +kernel))
(chk 9 5 3 3 7 17 0x05b9865d94f054748e887ac494a7aa9af93d10e94d3d4169a4e1578e8f294d9cd39b85da4e9ba7d8b230234994fd5e8215357949238ec5445a76aab3c938b725f4153d5a2559228555315761764ebd4a129625b795dd7c135414a83567b41284c34fc9c5ba82d314ea096e9498609d9ee5592c59196551d55534c309553cc327e0b394f430cd3a7ca4116b9829ab4119254926a096e6193d4fb16361278ad24c5282a4a8e968996a99a9514f439329f85c1c9693a12397d25454ed4f829053d47d4c869976d514d8d879919238392393a2ac307d7a94248d271b5076a8d343caf46d2324ef556a649ca7a625274e53d91a9d3e414d50619fe9f2d4bd3d167649aa22a6b5bcec5e6c2428619333919b3d0c33fcb6bf231aa5b88ad9c5bd3e46d3458cf4f5235150b49c176b7a7aab2f8ec0447696b78ad4b5390a74ca76d532537b0a1e282af256ae62845aaa4b45565a9ea64a4a8e9ed05aa1a68b58ab45b9624ace421ca9b385ad2cbd94b91d3c2d697411274745aec9ea82a48c54b52ac98384d93244abc448fad31535897534d92951615da3a879928b8ac4c8aa7a968cd29a67d543d99ea143c9ba1e9c867a9f3d4e6361eaa2de49f91a9c8d9524193e4e49f9199ec3041abd1b43d1656aaab56ac6416ed354ca782854e168328c59e825aabc57a1ca713296adc519069f8384cd04ab2dc2da6acf532254af5a949a0cec6285babd5269c4e2a0994ab55054b59f1f (by decide +kernel)))))))))
(br 131 (br 105 (br 139 
(chk 8 3 3 2 4 15 0x0a54548aa9aa089ba956e26ed54555e49ab4498fe5bc5166e96a83635790ec5093568d550602bf05056e8d829338a9424a89987189a5c5292a46a1c9362841a54715c852a8211b4b41c8441c4cb12549356889a6698b54ad5faec9983ec6531244a1a3899a628aa557629aa2b560225ab7d25010fd4b4d72306ad26964accc4b5336a9fb131335045fd35aa8acc55a2f415a41d2c953e94298c557208d96a824a90a51c519264391a58ce53f29333504853eae60a8b2724154d505725f95a115b0ccd2d2b539bc8bb4e5422423249396d85296285697ea0cb45fc56631b (by decide +kernel))
(br 104 
(chk 7 3 2 2 5 14 0x09c9776d2da4a85fb0d3b2914b2fcbb46e622453920cbb94d3452c7d4bcc524220e8ea5a681452990a264aa82a512f44d6e99568852644b875579334715e45c0442d5e4bab4b492abb5ec544c6464be2a25e9bc6420cd647aaa4aa3f3913b315e85b9064a93b317c820cd647ade8223291d953122697d055afd11a4897627e89a4694b155e29a4788f4c9228fa356e0bb46e4294abd7a22699a0d4b05 (by decide +kernel))
(br 124 
(chk 5 2 2 1 4 10 0x0d528e9d12abd29a888fd08722691a6d522427d57cf59294827f134cd234b91ec321d76c5 (by decide +kernel))
(chk 9 5 2 4 7 20 0x0c308b5b94a98ae49482926e82262a0a7ac93e8c951cbb26d86c50faa103ea5caf649264596e1f4bb2dd32ad152294a913224d1654a85765b88b11228eaaacb2d4f66635682950f5458d526506354536670580a757e51c955045b92a294c3404bb3e8958fc148f91fa0bd57215e4d97e9914a4d992358754a6662fd32951f42c666a79724c933535292657e13cbf1dc830b11d894ac506a52e56e8b56880976c321c5da9456d2e5190ec927a52a52146a964a558b2105052989a42a561a3e57896b544e5872922d424549124251bd4554b12349128cd617cf6418529226b1ec54deaa5a8c83999bc5299297a261d55e519627d0ee1349997c9544d4a5b8a49eb2120c99c55132551a2be7558a224cd234c6528b29607d97b2494a96661d47d354f69b242969fa4189515d36995688aa94b14444d8998fe49a2cfa8fc1453d1f25672fd5c84a932ad12d99a84282ad3a93294a0a7eac57e2543da5c56a6c2425f12935c4c9b56a94506421414ce42adb1a3452a4d8ac700fb21a3922a9c6586998458eb334a8a9b0c23ef7331865ee668b80891a5c8f11e8b46c4b54a46adc8587d4c5164c5154b51f20c419f4914b88b5147d0fa3a92145a8a9f9bd360faaacb4ee1f459245314997e1169124c775b88b1f53923637a5288cfd1f3314f0d6493e8632dd22498d54593116e8324c8f5289348d36995695308f61965998ec1f4c3968c59d4ad8ac2c23d3f378ea08f82a2690a7e529063ace5869b12a4462a2146782a4651c5692a80c553d10b4d9892d31315414a78f24aa0a9781699cfd1e8b5c89723c1d5365da1c5286f5688724c8f5d93d4c488ab501a993f043ae65b214a4eb3313f4893625c9b54c8f8088f5db0d8abd (by decide +kernel)))))
(br 97 (br 141 
(chk 8 4 3 3 5 16 0x0330e67720a68a2c4997210548a028b314a13badc94a7296842b448b8285caf62658a3c3e51e5b91633a6c22cb78b9f2a4a8ca715257946142cda7c2c49f3395e51a9c8f7a89f20a4fa2ca32c48f18b4ad1e06945d3662bd5c8cd455210735388b4fc1490abda26f073a49924868e4d9333e5431f268cc53d1314f476bda993104748a0298880cc6a6bd13d264a14c603213e51655cada429e8a322d7b3309b909f32d090972b69f2a4d3541abcc429ab7274f95150494a83054b44d9526296a13a5a972694b682556935f50c0a934a2c4649d1c4c53d4b4e7272a69693d3f52da3a4eaf95845d6d43505214ac7a94262adb2929222d725098b2d14645cc62ebf080d345bd2561908b92f4f59c939a1a823f6624849b2425ea86b90b990b165a46462af67b23 (by decide +kernel))
(br 93 
(chk 8 3 3 3 5 15 0x04c49094215ed1419365891e5ccfd2f1455251594a5aafa829e88d3444db14b94f423d726297b2d1aa9ecc67e4a4a2c5c8b17aaa98a5b53d98cfe8e16ed13149b31e5f1315b4b939af890d153d11a7ea9c10b66ca5417a82355321829fad107190905889fab9242949214a52e486bec5b1850b1c9f29aa912e5384b94f7b5e9524fb145054d7a97a4852982b4496a428898ab99fcac629a288a565c97a63818b14fd31d4e478a15885ca0a508fac72f4f94d905334bd151639132c53d54a42f513189a42152c782a2a7e97ad116a88a0a528b17eae5073327a8289f11a9eaa457e429b2629593ea77a82f3459ca62fd16553652a0bd45093294aa30568853542f52d42a4f67ea7b055c82af6135a7c95adea708135abc4fa5c29d2d959ec7c8f295a6d8b23 (by decide +kernel))
(br 77 
(chk 8 6 2 3 4 14 0x00d297a633f1c45352dbd9211ea6a9a43ed152d999fb2b243012562437d1d53aa989cae4911d67ebd0a65fbe47e93e142999097a082a76a69ec84bd80895a9aa9a430525691bf5155c8556da97c85ea153134452126690c151524216d95c853ef59fa2c1ea5edb6668588d1d4bd1724c97a46a0e264b47a9733313341abf2b828a4a5690bd448ae4bd9782852182ae646c712d8090119d1610b90a2b014e4858ce4e642a9ccd7a07d485ea7e91a5ea5c3f5055cc8d8e4cdf2a3 (by decide +kernel))
(chk 9 4 3 3 6 21 0x02429ba7a272a727e4648cf75b20a2b65fd3462cf545909fa96cac62c2c2a4a7629213f5a25893d3f52d53572344fd2a4bd17e62ac22d4c53d6269e96345998ada8a9ec84b94b64e1eb51314409aaa120ca70674b6567eafc294fd3343191a62ad695a1666d1053657456297e96be4f61532b038c9d6d406423c9f266a26c513e2032b485064ae4ebf12b4857ab985a5c27e4318a53890a8ad513af51921dcf59cbf42793f3d35c8eb62426b1eaa1a9ca295b5b4a2a533714eb697a91cf5419091748d4196b149689eb149990afc4e92162a869c891ce5fad1037a2653a6f3d505475452962854c8542419054a5a33f029d8b3da6a8288c9e562520e72b4fc770ea5ea7c913591ec51299c8997ea2a26642d105269aa0c9e56bf85abc22b331aeb64f94d09f25c8354a4f0533454bf6560c94e5013dccd2319a52a8649d4380aaa1214e51a7ede5557aa632b539331214a59a45dfa57e5b2b5092b4049f0de7e9328ab4616214a8bf4828ea8a9ea7b1ea8ac2d72c709f5fa4627cbd4a41653ebf25ab92864224e9ba52c57c85441ba4ae58ea310b44c97226834158e2043370a5927f714062e44d0528d52909291235bc85190cd44e529885490650ca642f50e2bd142a1a62133392f6268cbf44ce5691899906a9266b790c143d490c2e9a215fa20c8f5ec55a24848aa5e90d053d3f47ea429ea2abd0798ac44428d24ac80ccc4ad33a19a4834b98e126419c53e5bc148c9054550a284591f4917e96eb11155e9113c88aaf56216e6897a7e8df3382a3c44e6648616a35c9172569789928e430b19a4eaa62e4d1405134a57a2ab134f52d95882a2ab928ef54c5018b88a8bd32ae622264669ab0b202b790ccd7e8b (by decide +kernel)))))
(chk 9 4 3 4 6 20 0x00f599a2c732bc4691685890ccd362164c4f5336672110649cac54942989268cc5d7e20c71152b5854c166691cac2360a5291158c5d7225290a66991335ec544a97efd0a691aa9544fd998a995c15a2bb17a8b882826d2b335e9f224298d4d2d8bc6c4aa425ac2d7e2edeaa3262999262b4c99d9193f41bd1518d5a8d24cb7458fd4b48d0ad4b89cab4674a47590a948aa6696a462fc8315d2338af43e9fa5ad2396915414fd4b4c6c927e12e41a46ad3f5053d516b70fa4ac6753a4c19296cc4a14857e9192356a65362f28fbf44fb151113e8d136446a27e9112a4fd3d95167a0c5ca227e8832fe2e68a4c485ea5c9325e91f4ac2f65b21569173453119ab920a88a6ea23d423cb4a71aa909625ea0d523351523eaaa2a56d559089b97ab56e0cc891f46b22a6697246a6263242790a63e8f72d24c4b62e49a2a8896d1f47390d2d8a3d4cd0c69592a90a5a48536d524cb15fccc1064b936529ab3b3e835a5cbf2625097a838b9a24fc4a5eb8352d4e45d4615a68ced3215a6abd499459050fea5906adc5c9b2647aa0a94b4468a2d6e11ab7294991164cb5498a5efd2f5271320a242a2a82d511b2d3f55a51505255a23f499a43055057245d2b4cd414a5054852d62c8d7652c5d9468992f4853140456e26974590137a46ad06f535294054a5bb141bd924592627d62bf0c596a2ab90e62f462972972997e045af545569292dcbd62cb489a524f972a9bd45365b1515a1e57a3e916bf518b8b37151e47d073569aa5ba2c7a98a2dc7b5689691a8b5e93f4b1aabf25b234d89b2a43eb1496a2ab92fc1f57ebd49ccc12abd98a0244d232fc91a269b56a644ca464692929452c54993f4bf49b4616c7 (by decide +kernel))))
(br 104 (br 86 
(chk 8 4 2 4 5 15 0x011d55c8d0b11d52846aad4f191034e5237e848d9aab26e3a8ac7c7e83ab363a90847686ab42d4b2b12f8a9154c9397c91a1370b515218e8fd136a2c74438c315558508a290a1642c998ea6c5b44688b236870b8e9698aaad4b1309791ebd31c97a3aa527e32455414a49e8a2a2a639ac7b27c9b978a99ad4b1d8f88ad2d2f03eaf43ea94938ca2c4aa3a2554a9b9b82368a4284c906af8aadc316ca9ea3a515314bc7d46e2abd2360a14c4bea7a3e4d8972be6f390af90c6e3aa589b4cf7 (by decide +kernel))
(br 126 
(chk 9 4 3 2 6 19 0x12326c8e882c3d172631d95a3242cf9455318f84c54f35315051393b94ea1c7d19918a0a73234ac33a733111a7aa631d89aac59d3926426c9346a8487a0ac51769ca3b318985d93f3145497a631d4163eb708729737131429224bafc91a543593648d0b4ec9157976137151372325d3f1f09d21c952449957a625dc4d7a2651d042a7d7b190429ad3221c8550c4c9c89f2363a9e89f82c7d6e2671731d674fc8ea844aa828ecc4a3b149ca8a293158291501ed2b61919125c91f0525c46cf49d9a89ea56624c44e64698a35352763b1f55b4c22eab2e49723a9ca6d23a18a7c5d1526b1b0a7d349d97c754e2629d2369788343d1b21ea798a657e0dca731c8b91746e6a31c93943558eb349192e25d470f546aaa5cd463b2f23651d0f42c4c53b2725e6a8b8f926aa5cc47b8eafc98a4e4e44e91a6697e3e4974f855a9e473587cf499a7a23aa743d3d3da2e43d1d4b8539764595f3d91c16564bd232ed2b5049e9762dd4729c97999059797b1530a1eb3f3e523a88275eb23456831d15d5f5435b53209729e469f932f5247458e8855147d7c88525c53a87455ece42edf25ea8e9ca3b318994d0cd27f133aa5c1528da2c8d312568ea2629e463341148b95a86bf069a7a6c4ec4d2e46d2344d318aaf632c32629ca2e14f4b2ed3d2fe6a2e43eafe3a14ebd21cbf4f4958c85595e8aa7a2553d2fd76f90489f2952755648d1b4cd773509d48d56579771d8f91b48c23d565792e2de46bb26d1d828af47e6ecf (by decide +kernel))
(br 141 
(chk 9 4 3 2 5 18 0x012f1178791e1d9764fe2c46a7e2367a2158b5b61a9c2ac9fa4a6a8e88eb0e2abf0ab1ac8b2ec4f63a82847c15867ba6c5eb4e9e1134d4f4952144ea6469c744298645af4cf5fc042723cb0d4e21e5da6453c74955fcc4187296294d04beb7534c57e53af4a58a813f95538c334cf747d6e6b1905a92aab808829eab711680bdc989355c67a5e9293e51d66845e6af549e0a8f03db367e9aa2a475494e53d45602a76188aa7a9ab0d3125298a6b195fd0c3352f3387ab3438c162e202cd4164e2154d284c52f4f914a2951a7a9353d53242b34234e2508a1a4ecd4c8cd50d0f42c154e4d51949cbd067a4a2e9394e9eb14628673dc157e215367b8538a76193611aab30c9b117559365b47c140e33d82aaa9a97a4e94a4d4a54c9371d67cac0bbcf5565daa705274a9957156790509b5e97f3517a5ccf41c49b23d7b1569c7ca0a527a93f2944fe5e94a82c382853a6d311f2adabe3d4a55089b98adc2856e4da62d38e8bd2dc850bd5bb4e2b13 (by decide +kernel))
(chk 9 4 2 3 5 18 0x04fa1e14f239a923a19154d61622b4f50d0f117231eb0b808a714e9b92f1d1294c54f0f48443e6f0b9585061e95c149eca44fe87154e53114b1d22b0b89b0c1014d94ec30a724cb643a2b1342d1f528476f2958fac32fd1f66b1c2b6bf1474e69a9ea3b3761822a9f2453685af63e23a82b0cbd89b4c1ee2647829cd74f20b2b4c51323e98b4d7a30d9abb22a91a5285a328f93d186cd2f6aa4661e26c45b0d3d8985e99b1f18a9496a5e99a87c4ca75d830e0acd4f4bd8083d53252a6e9b52d194c42653689b1c9b94a5fb4c1ae3e89af63a4a53d4c51530d230854f59a8a97b1947c8a9f25e87f829571328211ac39ea165ec042d4e27a91617ef52645f8f31f81a1608b8991e6695e15e45c4c8f5294f4b1164b89752a6d8604c93c5d1564b9ae26a520c0eea551626cd63c768609f7bd6c4663a80a6d3723a91a428a89b62ccc5fa5298a3a4dd1d334bf8c85fc76030b16a85880c8d8e5fa66ab23a8c8aaca51d4c493aaa0c4c78ec66869bc0c8eaaa23e02455312f57e82b4c5a88ea2b234cd0553aee9a2ceaea3f2121650c978988fa26a1c0e7b2926f4d26e53a3ea1869c8d3f8994f1364c8b8916960f590aac6b11a4ba6c4b91a55a2d8e23e5c9164199da62ac9125e2f132328fa272f52c7420d313591e67af41858ea529ec4d1911394bd48f6186b5548f31d760ee4d3d5563e4bb8fb34253217aad672b7 (by decide +kernel)))))
(br 128 (br 105 
(chk 9 3 2 3 7 19 0x017b3d1154c57a8bafc29b335157e15b33098af55b37276264c5284ad99a62bf8a8458714c98e4094256d35458595723c2b6c7284218b8d34bba7c86669aafc27d214d57e1172156cde3a2b4a10bd9b9767d0509124ed2e6ec38c8bd1614c6664f51db5a82bf9384f92a9eab45e95e4fa7f379193315d4ca672111b3526abd15d4c891b1e8216ea4d053148c8eaf5214d667578f8bb2bc5696e17f31b5a2c116adb593621cb755d49988a7ab6462b67ebd22a2644d90f5798a7e91b1e2605ea8d9e439374597633d1510ab5aaf319d96b99afc2dc9f5da7650c7c516629fc4e2ed513a4854d4d54246482c4d4145d3747c2f51789a3e90add72132a6b5417699535ab2129b1729a96a3ebd56ce427d5a4552399898afd276188a91526d3261afca3a664dc7ea613e6199e4cd5c2269a678952f6622ae9f2f56ebf2631316ea3c7e421054f50f5709ea1cb7998b7a0c4e7e23a6aa833153e2f1b (by decide +kernel))
(br 103 
(chk 7 3 2 3 5 15 0x047ca7057cac8f618485233dd4ac34d8509365dcac5196b0b5f887a963344c9226b1ed5f2b53b54919725f91753adc1861ac8b519362b6b749e63535f851d3d4e29ca3a182fd4fa9a8cbb8f9315e41312549ba9a8c54a624db0d7e146a15551d055c76bf3153d3d1f90a7e14fa1aac5f8a95396b2a64ec39591512198a7e273054754d4c6862ac9595a9c8a86ad349598afe2f1b (by decide +kernel))
(br 97 
(chk 9 3 2 3 6 24 0x015318c9a42d7a970927ab1ca1a2a31cbd27646a723a8a94d2f616bf062cb5335ec4c1fd722f49d14363bd536204151a59772382902bd53ce4175212354a1ad0b13e0f6af49cef2b28c4555f13628899ac455314693abd27c52a2a44c5c28912a325e90a662be26bb091a0a87a628d224915d8529431963a864c64e18ea52355e3352e2bd3b2b0c67b5384ae3a90a261f54ea5244227233dc95a5d4e8aaf447519a89ee3ca7c4fa425da2d361364f5354dd172110f98a2abd45c989428b9123dc4c4c61e4d92e5ae4e578f72b29a10248a5d7b0b5fb544f90648497a7d3609b36b1c9f2f521284a7a632f07f50d275e9234f852977231432144d279785dd8caf8a9ac2766a9384dc758e79081485aa468670fa1f60a9aa872325d155e8814ea8d4e262bd1433513f2745cb58f64dcad1317b0b15b9a9525e8bd2745ec9d2d85a2652e572f5fa640db2b98822e1e939772b6a9463562a098b54b995c740514bb56570f0bf85a8695c9c95c4c6ac557a4d44b8f2578af1fcd621e4ba2a98afc7f4591314687b1576d58ba3c4d9232951553829d37155f845c551e3144da7a57c4ca698a2a4c52f662bf1362665e9ca7a2f66289a9e422bc8f1ea9eae452b143169abf20a479323f8a5414995e952a70b95294e98c9e562729895222a812f51d336864c656a7066a674d56e3a49e2a29e7298a3c8aa62bf8bc6ca68994153a528bf29d1b1763ca6d3e16a4c93abf13a46ae51629c2ef1ab0c4d33051a349d3354ead823ce645d6d7f1b8b835936a53358eb7 (by decide +kernel))
(chk 9 5 3 2 5 19 0x00999467ba693b53444d4d2b2a6a09ab1798c6c54e3a4aa2a5f8a710e4892a4b9263c906c514f2631fa9a6c3154e4c4893987b419260e6a752932267534dcac18aa8c148c8f6cd53c8daa12f1922c9502465ec5538634da946aa5e91a1c3552f185369914f47d2b6a94d4b51f979338eaf55a47c4e54e29c991f48753d3723518b4a6291d244157aa0ce42332f53852b154618c751b4a521c4ad7498a7299a46bd4db545d93622c9ca5ebb2e243a6d4a262d54bd2d475395e8a9141a194397897cc63a9b64ab4355154d898af5462f4d54b57e0618aa5a8ea6d5a9989821d2b4da26ad26abf12b4d88723abd8997f3311f7a99a097d255a9ba6993410a36a91325a8e91d506269b56a661610ba0a264d97a4c844dea9fa2ea545489a468acb4bd079a589fa2c7f47e160ee7f89936939471d26686ad558bb42d4313f97c4c09f9de86ab568bd3d54f21689ab5368b176272bb2ad312871d89c5c44c9b61489937458e8878aa656ec7 (by decide +kernel)))))
(br 98 (br 105 
(chk 8 3 2 2 5 19 0x014656c845fc548ac8c4d5035fc6c4dc479768daf483a68a6ced2f255310d65da6d376a8bb27c223478594b938bd4d636bf05ea0747858d64dcdd8617698afe2f191fa8da8e06399bf52f46d4717e10643d9ca32adfb3128b114a53d7c9714653d263474bc988b95ebf497a6696a831114726d3d53d0f1b9f82bc95648fea38106879fd5d765fb549e8974dd472fd864f56d56cbf99c46420633eb2497890a5d3199af55a4bc25e5e9889794a6e4dd314a68ec381898b54a51314852d6aa0d471412352935936ad2ad116387ed1c8c9fa5faec28c7f44aad2928a9fc445d956ad177318bc4c98aae2077d414c797913585234ec4846f6a9932fa0831ee25ed849a95ab0a8225c9b9098f2f9984b93698ccd297e95641557504a98ee98cce360418ee9f3e9419093d9a98f33888bf0d53f506bb52c88aae2f1f (by decide +kernel))
(br 99 
(chk 8 3 3 4 5 18 0x14f22a98a6a9691597a231f17e94a8629e98c5ca1a6a518f6a78c8ab26c53cd41564fa9dfa9acc63f032e21e4a340cab53a86135b1a0a968a74c5fa20aa797aecab8fc8c14a7d99a3e8cc2c24d055389b6a819d4e4da954117e4d9060c27345d334fd0f4152353b54538d54d632a0cbd768588fa32539eca52f46a97a96a529b5692d0f64f89f8ba8282bf5564d5174b51f88cac528bd14ed5978262873592ea525abd29dfa18c7f21cbd0ce5397afd153a0a662ed2b4151a53b55364ed0548d2d015aed334193687031989ee8a8979f69e12243ae2bb91af45d8b62ec677e844ab44ba44d60c6339f536a55184152b4c5213eb55331aa51a9c95c5d2629d194553f4c52d246969463e52b8b92353bf55626cad484bf8fd4a5315d92249c5d6e4a5334152b4fd2d25290d562313 (by decide +kernel))
(chk 9 4 3 3 5 20 0x01318bc0d1b1ed21464bd47cf91214b5176496e5ec4c81a6642d354461e13b89b5505536569b1313e5178d91388aac2054e48e068aa5a45d0f2429e82056e51a9e2e87c8c48e43032470b6a9034d44153f214545bc3e5e24699c5dfa102a71ec7714e4f94c2a42ee469f539215fd6e362fd294d446d7e82946a9a18cd43ca745c27b054c61e21e5493b5d4b53d90a2ed511e4f92d4a5318b88f2067933531539371b958a307ba5e6a1372f2fdaa1227751af428e5e4dc5ecd6229f13e5bc8414e448f66a97f354c69e08f29cb7a594f4dc444fa8ed59bc0c52d4e58cd53f52f28d3e25c5b9aa51a9d7723053b564226c4f91ea75e95523e7e0a5a4af6520f75397ebd1aa5ec8453cd6b653e871b04f9159a979521365dcbcbf5e92f334bf9489893e448f6bf15b49d3729c9bb5c8429d4b2fc974fd0f4de9b2f6a92912e3dafd2d12e96b36222e45269b5b14b27cbd478895fd1c6697ea78dcae324ad334bc15188ae33f9e9b52111152ca5310968d4a320695b24a77ea5e0c63a8f6af28c4acc651a9daa4dc4ea9c0be5d48c834b8a09a4931ed2353bf4a382881a571b949214f52d0975467b3f0aba8a5b2b88aa455c5b67b1190a561465794e47936d53f44dc3d1b12e4daec98caebe3f44f64295c45560a9a5d4726dfb313aa52f91238c88f98a5a2aeaf09d244934ae8e5726c91a5e98a6695976a76a896a4642e5e9729d462bc57a5295a668314e4b91e96aec19a46220b6499f252a2aa78d9eebd11950daa88941829197e82bd0647d2c5b92e47aee5a98824e228f95c5e26c3 (by decide +kernel))))
(br 92 (br 137 
(chk 9 4 3 4 5 19 0x09c9565d9872d096a5c7b485eab112122e95a43417aa948da5e5682a3318da5ec30ad9ca5ed3262bf27e2bec352a62b781827f75afa62c334c1568b69a17399084794ec34be5622c464b552ce62e14af545d311170a37ad0d0b52ab43d4ea1d5169986154a6b8badd2f63c745558e9684fe5699a72c310b3155496aa452b1c14b95a669f96e55d45eb178e92afd0b73f5864b5432baa78aad75439dd04fd4758e90c5422e061625196f39475418b9393f44b97e9b88d2956e22c9ca5e7ecfca4a94ef0323627b1d4b56e0fb0f2dc8ad25faa96182967291a3ed325a2155561833a54a7a5696a3f4952bf4aa8a535887a352d47536b763c1452ae2918978c35e64699d96725c52b2666181666663d553930ecb3f2e295a932396831d465bce4ad98863ce431e8647d941b58e5f8c2a8cb73f428ab54a5957542cc4428855396e6395a98823a14a3244ad4b9212365ba14ad52d563a5c4c32629caa2116b74852b4b99a852567a5244e50a26c8b20d6e51a5c20d1b28cb79ca3aa58282b435bf51653a6c22d055251da7a8c14799d26ca8e88ed765ed312f48d317eb0c999871b8aaf490a568b847d75411f51710a2a453d7b557ea5a5552b2a60a475555ab0c2d5864aaee7e206971414753721e7e90a2d1715241a5a909564b62e8288f5eb0c4394ebb52855697434144bcc396a0a8e8b7d754f10a52b0ca7aa955a1cfd8f11 (by decide +kernel))
(chk 8 4 3 2 6 16 0x02e92b4c57afd037d3d7a2f58655c742cabd7ea42b145c66881a56a1a5e8b30d178e9d41168bb3e22b2a6295061c2d7a2f6228dcd40fad346cab2363eb0d5d5e88db0d5d29e6b1507b1d5868da2ab51a65f81e50514982c5e565f935a1b0cd34785fb3c4f51f5a430e5653a3e459aa3445841b3cd331cbba589594e47b0d3b21cd397a95fa2e26393a07550e3a852760ac31a663a3e4788f47c8fb1e3a4f9065da95460c39ba8631e3f39a091d04cd368fc2c8ec0d8e4dca0c7c8f69a955a4dd4f2428dafc81a3c26e7e818bf9091ec347c46d419093781a9c22d868ea37175b8c7029f1d46516fd67c0c7ec8ca322e63aed1b11b4be563a84692447a5641a14164a7a47352362efd4592b63b0d62f5 (by decide +kernel)))
(br 86 
(chk 9 4 4 3 6 18 0x03786f85a8c1fa8745a5a28daabb08ac2d1da19faab04f5f298a2e06475462450b55a5af7116a483eb56425b88b18d7a4c4bb8191d8bb4c0a5a7696b4d3146ce643a2c39aacea22e3ac752d46ca28f24292a53a5d7a10ebb40d0b1319d89f18e7b3e9478bb4daa40c9121ca7588bd0a6a2daa42d1b5ed3d29085a44b1c187d44c872ae9ec729e2a5ac64476068595616f0342d2e3d8a91192acb141cacbf2c650e66378a32927bccd7e8fc2c2acbb9885d9bc7d2c47727e56475295063f030b10859acdea525d4610e3787f22cd6a52dd7611299d6c8ba661ad1f4b6824cd4185a943f5171508bd0ca145a3556294833567f1323e8992a64894c4cb4b24d548481a168993e90d04fa43c3ba5c0f8fe5d9064ee1e978774bc4c358974a9072b27d169b14a4191a2428fb55292ae665193153451936c923e939fa97a94b1819172ad294be26a76391b53c7d4bc2ae3e47d3647e270309ca5e263548d2be4254aec1763e2a6263582154b1345adc324a526c143394b54b71064a2cbe4dceca78a59cca4b714122d1d9caae264bc6494a456267d2ad298fb1c4c88c9ed1309998c85036aafda6f5 (by decide +kernel))
(br 122 (br 95 
(chk 8 4 3 3 6 17 0x04be16c3354c3c6c30d325da1e11b538eac309153906b3a3eb750e3a46c475ee85255930328661857d4eadc753554c0db1d1e50a4f91ec38d9aa5dc5c3f58630c97c2ca34fa765cd4f4650f2164dc754347e068993b44c2deb6c38b976970c336a3a1cdfa5d93e7b0fd28c8f2048fa62bb998c906d8ea753507194a629926a22d4eb11629511f163192866a9ea4e4d53350e3ad5252a191f9ea7645e6262c474c9266634345ade06cf0a4a524fa5a9891f1b61c54455316193513b415334e9328eb4c69aec9e9769dc0daa89955474b52a535254bb8dc84489154c48192a89b54fd64885a5d4225556152fd4b489c5562c7 (by decide +kernel))
(br 83 
(chk 8 4 2 2 5 20 0x02d68b7e8a3a664aaad4b4e63f034ac4cd1352dfa5b94627f4f4aca38d8a50fe8126eb7097a0491a1e35a7a6689758cac9cc4dfa5196e4fd4f142a899b2b48e366708d9fc977e96e51b26060d6c913a46a6229b1d4acd6d511d5888b99c83358419ad424ae62fd14b91a262972335adc4fe1e31af2067409054256e631b1234be269b88d6490aa35488bbdc16f23465ee87a069b1321fa99234a926e1e264ff2b2ac3f8fa549422149923c4ca0aa13c93f4653556d23668a11f5ef1b4fb0ca89238d96e1174851933a36d515b91a36b719afd20a8f4f84cd176a9ad13226fd1f51b22e89912a354aec41897ca455a9e4693f1d43d17618cd11794a824fa5495a3eb123f2f8188ea3f6b4be2641482a428319a57e433303de635b8ea2e45c50b350595b0c2948322ed697c4daa1398faec9792f4e63f0344d46c7 (by decide +kernel))
(chk 9 5 4 3 5 21 0x05a96e2dedb0304c946b72d6071f4dd2b0a346e322666b2ac2146b7ecad1b095a0d1323d4a21ea5caca323b137ea368b8b91712e46cd5b68999bcacb711d415179f92e2373f4a4975bc4e060f64f50f4b5295b92f130fd4bcad522068ba3c8e99a90a0a14b371dd3f97917156778dcad3ec314b42c90adc8f1295488f25e071361b4c09f45c9747b0e5605ba426d61c0d178991334c8f54aec13920d0f5b92f134cd1b4bd2b07bd2e7299a5e2cf4b60d1b4cd2f9f92f4b871121529137e9629746e560a30ee36a625099e7287992a52c485926b79bc0c59d315351b4be3a41858c8c829eed51f450e3aa34baa41aa5b9ac474a56abdc799ba7d8620655952294794fa36c32bc549164ba3e4faeda61aac34ad9e9b133699335d956858cd2c4335054858619e06d54be5625282ce52f45c09722cab24d869593f96dc4a98ebf4a31522668b99c9152b5626063134bc6528c579f4253134c56e95b0d1f14733121619ee89a8606723a8650d17135b8b70673dd87432ed4627298a6a95a5ec3176897ea3e16c474ac519d4c927d0f1136a899c4d46bb3ea941028b1f692912269aa5e6a806d9ca5a3ac76e294a0b135b94351a66a10909069fcac44a7e97a0b1316589bf494a86a361aa536c707ea4cab0af9ca8d8e698cf0c78fa2647bf51b5d96a256cf23e67946bb0a52bca93e8c2c72d53695 (by decide +kernel))))
(chk 9 5 3 2 6 19 0x0474556435b3544adaa8ebe4fd07cb55053f67a96a542068b9eeb53e63a4f51d6a9fa45cc782a5aa10d36a8a16396a5ea43150132f94ae3697a06c345d155a8950f734e7a8da1ef92ec4d94eaf9772b03ea3a995188ea654243b1c34d1695977176a854d331512229d2a87b54439164ac6cb75e8d540c274bac3069a253255b1cbd7ecc4aa8972a4d331d1706161a84b142861c0c485862068951a7d2b13ea7131698a38193189c5c878cf102216754b87725d2767b0e06538909f44ba3698b0ca74f843a0695a274f63867917034c451ced5b08925d1f2b113138ba84143173e9364b94eb16a8369d4c70a78891335053b55163e92e4f820695965354fb55129d1263d84bdc51b40d3ea1668b692b5352f44eaafd4d444d4e69b54b710a8ba6a6d46c1d5464741a63b0b4ed0346d0f458754d4d58ba564ad4ecf26245d034aca2a56cf888a706720d2b1b50253a5c9f0a234cc5aa33e367d5e8bd1aa7b4d49f445171aa8907b8897a2c4a32851b2567d0b15da571729daa34c2ee53037eb3c46c97bf57a28cbb6acc52a25d3122487a2c9b1ec23e4e3dc4467a421464b93e3d92b354ac89888102bd4b912c36a9214d49f97c2c9da3e93845b3c8f26e1e20d3e4a51f12945d0d278e88f11e8fb565698c0c23a95a5e22989aa97c4c30ca34f50327daa61e6b1b22251a068d92abb5a843c915b9fa8990b4a8d34a4fa53848d1c9f8d88994e4fc6d86bd14e29e53a1e813e89f31d421f562d510b13f1b61ad62b19 (by decide +kernel))))))))))
(br 103 (br 101 (br 129 (br 92 
(chk 8 3 3 3 5 18 0x08ca3f393d50d4947ac2c7a8aca46a3cad33a2a4e11bb4a156124e4fc7c4f95293c8ca3a46fd21e8fade7a24e9d2aa879764fc3497a664ec7c53cc3aca5e91a8e5864f2b90891a7527234b72b25ba3693c354f9c8a999cf721d2313ab792c144ccd12c6978f93d5164e4cd4b7a8f508d6893a99c14b1ac68e1a3592b3774e531978c4d1d274e56a12c1a30d82963474e5318d85acac51e1b1b4bd334e5ee3d5512c5193f53145a4a08ca635755a3491274878ce30e8e9f1621ac9d3ba2c85a32a89fa970855593e4ba33279180ca4ba748d39a2c82b456f1d2ae10ef54344ea028ea5e5e24a98a748d939212c68e0bba365e9710d82d1d1651c8b28e20d0e4b93d93c1449e364e92e4590e4aa356b3513526693a561a2574f28a50d3b0d92899a560e3dca190e939ef25054a2c9d21eee9aa4e4ac3486c1d6b11 (by decide +kernel))
(br 122 
(chk 9 3 3 3 6 16 0x028f330f751d4fa194f2b2dc2d4a79e8b11ee4e53ab53449f29e1a274b52c6432712750cb716b4d87c94b994e2c68e29b3d2449716347a187ed9d432862760a539634716223d1a5abde6650d19544f79593d544b120a2d5ee53aa229d5158d1c86b264f1d11a8c91d4868e242c302fc66eef7958b78384696283464c913d68c764f2916b94853eaf1d465399994f2ac979582c6871d55c58cae1e23a55a9abf2d6b3266a7ac49ca9a7bad486a929889ca65a2b793c2c3e92a4893a8e9164752742d010fe2c90246c3c51b248e9296490e8b5a95143c8e916a8a1e8d27c4f94647a3b2710e4fc2d6209f4a50247593275388f08d8ea52165292448745a742046d3890e478ee42c814a4773988745a644588b4cac486a026491d48a9d6f2f1754e49db38ab27ca386894a3a9d324ac8a74967a94ac5fa4c52f53e161164ea1d6e53c878c826495b18d1265474eaccb70991fe9e13f6328d4eb110f4e5314753d4ead64f23042a550d5890e4b9465987b90eb32eca389197a5691a1eb14588526687a5ebf21cbb28eb12cd322cc869ee4494621e673dd6647a5e9d0858ea5687ac5862fc8f29e476424aa16b321ab19388d10d40932122718e88146a748e91a86ac54f35 (by decide +kernel))
(chk 8 3 2 2 5 17 0x045897973a38a3cbc68ce6ce2867b1d0bf4ea8e939429f1399389ecbd3351e3a1599ecbd4d526470f2a211d9746c3dd8d515164e4d4b1a3cae1a21ca70a94d63af714f0f09f8295f54e3a4cc95d354f516232711d93bf64a49c91a2294835a2c9f5492946b5458a230d0d591a52fd8393d2cc7d097224651d63a2a8faa12349e8accd64685825d474594647cbcf726b278ead451bf60228a9592e58a1a9a93b2313a9ea6aa29625ac452909ec8c4eac68e9384591ab57bc763224b1d11a95a4e4ca8f35246928aba4b3542cf74663a949f2b523a21535469354ebf662c327a2fcf93387d469924a5231551b5893d4c494a7a58c9492cd53a4d5254452a1f49912f5894255952a696e9ac942fe02888a12747723c7d92b0c4d54349c4e942b7928bf2ecb780c75aa91 (by decide +kernel))))
(br 123 
(chk 9 4 3 3 6 19 0x0093a3446cb5729ea8b05139272a7b0d4549c57896b453d939164dcae0a245211870f49c98cadab072da93a5a4d4a316e9596b296883e93a96a0cab07b9c94d5ae572759939272b353453617318785f49ccce870514349e0b2b4bc0c5a2d3a4689aa36db052653da1c3d3b90bd451df2909669c894a6c536535149e5649cb304ec85ea9aa4f3914fa19520b15c95f4d93a5e9acae0a35424268d0cb31667d82a9af587c94142a29365cd0d2b08d4d92b4d5275ab445ca42484c349d352bd1aa911b49d6ab382c041670b7ac641165895e99d0d359582730fa1c845789b2be869a96655897534935a9632b7aa4a15e651ed334e499d4c5153d585355a8ab0a3dded29cae66651e4b2b938c4a9a8d4d44dd3daca5f0f4cc5ae86999333dce5860af3dd4cb30b57a9594e4b15c882b455e59cac5a898ad4b12ae562d55ec930e160b5236562d4a99dabcc37cc340afa3be5212e4b343e4a30c5c93695192b58689c84ad1e8b0d8cc4424c9ea8ea9a74b523c535474ec9451d5f59d37515173b04dcdcee47c2c509625490a2749b1b8b12a424cfa9d2d55b26ead8f68b47cce1a1165ac6d271168296a0dcb599c3445bd6421164cc3449aa416a932bd524da168ca6b5d53c15245a3e1a3130d8cccc808a12acaf2749b86a332595811f0d5aa4aa7c6d4b1329ba322751915ea5d5ebaa79275a5512c486cd5294664b2b5983ea4a4cd86b54f5f31d (by decide +kernel))
(br 133 
(chk 9 3 3 3 6 19 0x01eb3905dd5e4286d154f4c40deacd5da2a7cec20d237a9360b5434d14ed075754cb3153436af2357cac41cd1578af4f897958414fd4344355926a52aaad55f450b52c66a1664fd165668c76af1f0c34b89f0e6d19a27aa46a1883aaf0d0f24362af547d3f6357895354b55d883abe572f23e8c8a2c3646565a2434d18e868a0d3e1734190e56978f94ad865985993f4553d190af2752d279a23453ef52b24bc7454b0d473713757a62829074bd374c56a354b929268bf52127305a79574e54f4c52f2724153f37618a32fe3b1b0b3d161a25dea24637aa49f13927cb5518e641b0c415764fae44a505518794b45dc8c9d86bd60e13e8c947451555fcc55927268bd66e2322e5ea979590d27c96a8d1b8eccc0ec4ca7e0259cb123dea2c4b704fac4c9519569c87d5ca3b330e62553a55636b512aaf065b389d4553e40b0e1a56480a65054344199280a3ab529282832d6e1ac35985995ef512a469951961a98a025a82457e59bd5154347ec04b5b3896bd5012d65f350bf4bcaf2cdea8aca44a82be6b574553e80c1491a6e406b28f8b52fe6a9cc75a21a2aac14d513b1f4046889d61841c1cd12555e64c3459e1b1d9096b54c489ea971114352a4696b54c9eaf16a58932a7acc5a9aa5acaf4dd390a14693b358296790962c30834e9115c84e6c7057acce57270974dca6c9e0a1274aa0b1f7ea2a8c8d1465218e96b2ec994d4b6ccc58a6297986828206aa9d4c44be6299254b19aa7c5f9434de3a82b444d53b525624aacdeb0f (by decide +kernel))
(chk 9 5 2 2 5 21 0x027b532cc9f04f8eb374b539acb0c26e9f4e55386c9c47e8a618c32de4286890a6dea083326a64fc35592b2d193ccc27ca3a4ea2b0c7aa8b332552586893a66f590893c356a484abcb53913e116d1485729ed3c9998626c9cb0eae53d142eebe59bd49990d485634ceae53a1e80a7327828bb2dd272bcb10af4ea8a5d8f5254bb495630d05dc369ab54c8b513d4cdea1e49b9893196a4b0d4859224e4fabc3cb0c7a90f22d8615e9f1fe4f216ac8c58c9b14eaf54822e6692abe4ea6dea046c6ebe1666945d654513dacabd8658c3b46c57d53565727f1a226eb5cf69aa9abe4e2a492a6c4f53934b0c3552d5797261d46472b0af6a94d173655145d972b52bcb2a9b2586a5668cec43ef693a72a89766a9051422697682a8a2caa2df5ea2e4c396c844ce8e93845d7d27879254cd925dc36469d861a770f10f6ad445661e86dec988f5a6d2e572f0b5516767aa4e48d86246f54545b4fa96c15a213654b0ca4a669ec9c9392799bd6425b53d27a5a91a91d1443d1b6aa2a68a8a92b0c5adab3115e59bd4345454c5862edeb3395ca49e91f4f66624a25eb55ccec1fc9da96af2aaa8a564b279584a96b6313b48cb557c9c514b5275275cccc4ae4e5ab0e1b110fa4ed53869fa152a5db5512d4122345063ca1e46bf52a285256a96b3b579314cd0f2c455549153318da662a61ed525687ad586f9 (by decide +kernel)))))
(br 131 (br 92 (br 136 
(chk 8 2 3 2 5 14 0x0137214349f24a9d92593cac1c5362663c9067b45d2a52aec2c52123d163da4e8697695b4c1f48fbda86145a1af4a59082149d99a46838682ce7a9c88ba1c1515434a8c9e565db0c2ec8b868255164e90b0d99a5610b0d6194a4ae2b0b12a4f97611e9f29e8a2a28b2741ec8545d3d2b30c20d0aa786895a549d91620d76cd9294b030a5c9e562c333267214ac91c357648d274ad862552723293c9495c343ace6060ea47c3616b5 (by decide +kernel))
(br 130 
(chk 9 3 3 3 5 18 0x00e28796e488ce8b49c9f1623dab24f936348b11ec588f74727d391be9e2470d93c6c1ec48d5f453894a5895224ca6aa6ac9ee4e4dcac9289b4f9179ca1e10a3ca5a41b1c48a1e9c89eaf50a4ccce8b91a4e48c9f4053907e9369f96a4280a1e2f67a50e1a23e735909f86a7b278d845c3c9c92327d398789ea6e87943999a5175951422d63af833d8d2d54b1c4e95f2fe3663a8b2795b0c13b215264a9c92199a1a274a94f44f646929f44b47ba5acc8aa3d0d458b321a47ce5014d88fa2e9c91e2949ca456686d3d278d89349493a746391693a9c1e61a928b29b13aa92cc6188b549625287d434592a54e5992324ca54da4a93a140d377999494e53d27586a3a4a97a3e56d30d1969330b31ee5a9997425cdd232953e10a93c85375660215ef714ad32c6485169688b23da6c329a2d68b2726c565162148f4d88b12a8f69ccc7b9589b13eab916a4a2e9597a8f29291a4efd13e59a424a97aa59cc2c2bd2a4688f2cd4230d33548266f5a1a34d349490aa4fda38d323d172c27e87e91a8f8b89ccae1a34e434549852e2f0b46cc322e23586152c32cd0b254f72b15246e9a7e92a4d94d8accc29a86a35873d22e86ce44cc5320d1a66c86b25154a166a1c5e46bb (by decide +kernel))
(chk 8 4 3 2 5 17 0x04790a27d170d4845d93e909153d6b3332729590a90b0c40e8e2de664f8429ea8b53845a152d6194f2b6a4a9a86a2c954ee4a435365da57230bb21afd21646a1a90a5a95a285d95f4511e5bcb5217a84291e6f2dcbb8a895accc334e4b1723643486a5b2b46da65160623669d642069f2c51745618fd434434fd4ea8a45d2a4fa56b310d45a56d311614e8586a5ac310f869fa4aa5a9b919332bc8f13e95acc42a5641b0c4590659880a2d2d4dadc27d2ba2a5b2345616bd08aa5a692c49f8d820d173346d861eb598187e9869ca0c7546d254ada6107594bd76564bd1ea2728b46d0f255fa5e93eb30fd8d97a96b0c3ab4c4950a9b4ac28a92ac62ebb9184a9ee8310e3c92b0148425af547cac2c4b547c5445cc7399ee959169f2ee16a5 (by decide +kernel))))
(br 104 
(chk 9 4 3 3 7 16 0x096aaaa6a8a9490b8aa4a3e50b48e0aa31154157ab30a32cdfa9d083a29059384a62b3b8d897a8c1c56697946910fd49d6699918b30a5a0d033b8585ea0abb09da46bd51c2d2a1f44fced29276949262527195892a1a7191acc4a54622a90a52a34ad3993c2d6a1234a6361e676b31670b4eabc4155228d0510f9992d4c6362ed2f28d054c646fd1558d90641657270ea8a8754b51548c647b88348d3e4bd214e43c90727579470b5e89c88b46cf786a5abd4a45248da4d3e0ba7d25699a1e7b3f4855488323c855087946ca32454f054690f07b42e1b6517a37d552d11b4cd2b7cc95294eb0c42d035f91642d6e24685adc809f52b598a5a0298c5c85c8d2b043cb48b1e64695a3576216791bd275785a96e4cc0c4c8b748a724e49959c2c9c9675ba344e61646b0c4bd8659cac4790b3ea423f96e12342d3333a7696a92a30a33990e951432146aee524b49692991891d366695a4abb2165092296acc46a5292b0e0af5115a9a464f91a8292522b1b4b42ddea92a572309f4863695c5c49c8f95a36257274fc15662148ca2c4695e93cac26e92a160a10b278ac6c3791a1f48f4588d2146f494d6a36194d1264e91645d664ad862468b5bbd4bd81849c1f46951d36968305bcb50123e9a16e832548f9493925b014ad66272a33dd86f514693841a8c9124693c052b969554ae5305069418834fa9223c752842f90697a1412a64429324fc86aa49d334dd2d2be564ac5616a5 (by decide +kernel))
(br 83 
(chk 9 4 3 3 5 17 0x0a32a66aabc294c72c6f20cd34902712dd313d54f2a4fda5a2c48d4d2f50d3355e8795224aaf1531f24b16ad51ed5f051519ba72a5c464e7acac3d9ea7ca2e098b16c780a6e46578938f7632a5333d48aa0a4bccd1e505809ea5461a4850f4550d46894d4666c719a52a2a929054490f868a949e027aabe56c31ea459011424ebd4a5908938d5274fd91a234b5988b8b9f208948daa46d149d0a6cf5454e48d82c9c44a473120aa54544ce7222e0a978405aab330e46f59593908f6491a58cae1ad319a192952d48527e1a4c5fa9094d51e4a16b3148498a56a3c957e29f014349c8b73f69e95acc5e9664f8a511aada850dacb0c4f8d325672a1a7a52922435535fa022bc5dd5eb31259e94ad395c9e0a15ec94ad191527ea330f27295b4c61a664c491a9a5645afe52214952d4a50a361af427daa829867eacc2dd9a61c94162c927d9a61c364624b01434495437e96eb30acce52580a1a5657ec31666697e2f4b32fd87318bc6c94a4a2629ea4a94c6c8da4a8ba968889ea4b1b27d4591acc4f9067ca4a2fe225891a8b222a2a4a91cad9a22c116b7669274c5fab35289ea469cc6c6b4ad864ac95c8cc30c395afe1a1fb2354441a52878b1a5a2d27033b4d8693cac959edeb03 (by decide +kernel))
(br 95 
(chk 9 4 3 2 6 17 0x00b1accd37ca06446572507b6993e81ccc5ea4a4aa1a4f9f22d54354c2de4b293e5662c694a764eea6a327e2e4449493f250ff1709d9d8f98da66a310127e2e7c848d54a194a228b819430a1b593e9492792a2eb34ce5612b21087112845aa2e92845ad51713297a2e92d46567f13e4a89f4a532fd051cce23195d899a849f1768093e8292786820e1a4f1228b1069f99a8c98a324c6429496b95a22b310122d6327d465d8ff1785b343f50d5d92f69a1e243554acc92ec9f1155e93a7eca66609f325f31b4cd2f92848845adc813249127cf78592f4151120b0d5da57331531026aca6364a52f446572566a6c4a50544493ab298c8493a8a4f89f88c366612daca4f0d4841c4d52a4b5a6cc4a9a8f2507d2b6a1246b24f64f051428ca4a565314961e90ca63608356e668b09f8692292a631b8b899a2c44a2e3e51750a329108199ab6978f728e6e88a7e161a5314bc23d5982a5298c6c5493109f0d8584f4bb5924e0a92838ad65288838a53594c636524714c61e8b08b25a816a97a23e1ad3958549fa86a632f13d54d228bc6c4be9a2a65288a6286cae06136939522d4a9514d395c154708f5e9fb172928ba5e95c2e02c312785a7613222d3e5657624f331fd930b86869a8e4f8935dcce4222d2134cc312550d332d57661a77298184abf49da6299a42948d52c4935d93e4ec0c2459282a523244b1fd764b5670b11685b0e2ef5 (by decide +kernel))
(br 89 (br 97 
(chk 8 3 3 2 5 17 0x00c7466468b09f86a42969314b5fa51e4a4e5274dc92a4493a7e0a1ee414a523a735f14292a330f9489ca63494dc9f4652d434fd233259188921c8b2452526454c16022a49f3f62f1b0c743ec68d890a5a44b5515415254050d5492509babe7a4f5454b6024f4a592c1492c464f2b1224661e888bdc14994450d2950f08b3bc8d8e12329414a50f5a497a92c8dee9b26e151399432750c8b41841d0d1b2932748c4354914af741cdd57292f59c84864693d5cabc6c579397bcdd3e46c296728dd5c96cdd272f60205655cd52655f7b22e570b (by decide +kernel))
(br 139 
(chk 8 3 2 2 5 14 0x139494994044e49f1bd2a8c95986a030b12d27e9723101297253e8929324fb565a252715e89986cac1470d405195e8fd4e90d405195a9199284f87320d014ad2daa5351129248e3232bf446e93154b45850154a728c9fb2552cec9d89140496a1a6acec4aa5a58922bb0a38c9fa9f91921534fd495294b486ade361769ca5a4fc648da8aabc36165254d2967f42e56cd12b11b5bd2a90c2c9f8aa8aa6848552b527e4a485295353b4adaa1aa81a567f236b727d191392ecc927c918dc2d9b312529da6213b96a4a94bf4b79189d857d84c9a5a9a2de932d2865dca53185841a475752e56f5 (by decide +kernel))
(br 90 
(chk 8 3 3 3 4 14 0x004d3ea53271455ae862d7054ec0fb25aac464f2b28a3549a3565292c8d1920a5354248632555454ad3b86a030b21a90a4aa488127e562ed0d4ac6aa9f4349e462427f7c82564695a4a7f9490d49d2525671888d512b82aab011273de8b3115754d2b9ca4288a4698c361648d291034ac4632cd1428ca221f494a434d6aa024ac1a4faa948527928af4ad1b8a94527c93c9485a860aa516b3da969da462532b13e5d90a95c8cfe49d2324693a0b4945493cac5150652646f752e16f5 (by decide +kernel))
(chk 9 4 2 2 6 18 0x025b2740452d7a4564295cc42ed5e4b5420bb2b40e632904ab54fd5790648be511434a1a9627b2b2ed4710b95a0e52f528a25b1b7e891cb4fa0bb859f52d8a93982852e4648e76889f29524659c6f2f47b0c994a227c9f52acd2068d91b91c9e7a48ca542c1f506d508385a464f85d4889120d170514993a7696a7b155087d48d3b2464861646d2948d0b3eb342742ea55f25e94a918a4aee52fd08da4690906952647d5d93ea3b545eace85a43159885dc6ca4a429cc2c19b49485715d93d5168f23247118c88b40c2235522e16af26523091a559a57a4e5490b48d32c90952755e49d311054566f1b1577ec8cfa81a7c2bccd85a2211651532952c646bb868435fa5b896b4d294ecfd4a94b2de9293c8c91a4e4c48b4ed39a4c2deb4f1ea7ea5a4a85d94acda68afb34a52553d4b4529529dd35924c45291957e933b2632d515aa09dac59a98d954d86857dea3368b4d4ee560f70957ea325bb3636192afc6e77490f55d89ca46bb46eae0a54aac44e4fe64a3357554a2acf493546aaa677031aa2be91a6c6ab4dea26e761aa9b66cae5214cb7544fd0c3d250d2ecfdb1c8d2b06ad2e469093d0df5f34d4795bd42a7398da424f47a99a4894b4d54d5595c9e0a48c48e7a93c0c4a9164b49bd464ea3cac529369389393ecd81a1b3b888649fa4ec6c95a76af0c94e6364f6567e8a4ced0548c9df325 (by decide +kernel)))))
(chk 8 5 4 2 7 16 0x049d072929445ac43dadc02ececaf41a356220690a36528294a2568bd0c9f9196ebb2563dca31018ba1e4ae868b1ec8ba1e9988b57e46bb40d1ac31334f894a2a38a72c74ce5609957d548f22e1a020c9e8122eab0d518c30af8b8959596e52a0c9997995c8c96d2d770b094cad0b63a0617c8345899c849ecac4ac8d0b5da1ad314d99890a573394a1a918f754d4b2463dd0d2ee57332bcc78592512948e4286aeda623448d3e9925e4951542d296392948c368f24c9472d27642a5095a1e8b3dca386ac5869b (by decide +kernel)))))))
(br 123 (br 104 
(chk 8 3 2 2 5 14 0x014349d06b323616f51eb0d1177aa1a139a6ca49cc9c93cb5194361604cd34a6a5aa57aa0ab391adc45d0d81887d0d192170d405372f093c16029a84ea7a9784caccbf2f66a09f42af60ac309f9a936af2d429e9b27e0ab986c6c048a7cc393c144a96af94a63615b45d465bbd54591a762943dc149d14b0121b3981c944597e3d90641448a633509ac164e98a952913222e8f2060a1ea5acd49aa941698ba3e4f054f8f694a467cc956626e172b (by decide +kernel))
(br 92 
(chk 8 3 3 2 6 17 0x027e0a14b0558c5c14d80a96d252d0d2c6a22a6331d04ee56a58ec0c20aa54363ad3093c142a66293a7a9bc74bd5997e469254d811d55c9c93d8c9b95acd43234bd092cae3b034785e86f4596285afc5e8269fc7721e1e58acc8d11d4ed2f4991a9b08b2c54f81858cad0b55849ccd254d89f42d668f86a331b16791a1e9784e63a97c2c59c6e9e0b350e1a46a5f0511d59a9448d6642e8697bd62e11d43c835f859d170b4dc366626c82a464dac481a3613af54351b598b34dc7443d664d94d47602a592adca190345d1e17e8b08ecce6ed346c4e4d345c2cc321627506b312542aac0ea92a2cc38ea6c859362acea950ea1d4ab42ad42d61681a7e1b11 (by decide +kernel))
(chk 9 5 3 3 6 19 0x0083a7841d3d6f3f2d65b91f2723a27cb50a3a791f1d15ec988cdc132c338a321dd12478fa4a93617ac319a4ac944f66a85a6293a32b59b89bad45ae6f3529e9564c6c49e2292a370311b6488366a4a61937431361171726d25a18c31e66f0f05a90d3e49d0a4595e4da9e23a2d31d47b34af92cac3364a11e42c363646c69895abf25272a1c5d538d94727514c382849cc382a5b1b496464c4c32d54b4dd3d26c28c994d53f23d6a4ad2355c9b0a8cd6568f256449371b1239aa8d4b258e824b1d4151248d36a55bc0488899b0d1ba3a1e959452d440d355e96b11053e970366c952b8e84a84aaacb350d3785c44166559564e0f64fa55378584ed256f1b2332b08f829324ad1b4ee3a8896f2511b4959a26f0b49422e9e929331b8ea1e496569b1378e8f6a3a8626f594c429b812666f1d51c2ced62fa7e3628ea7c6d3350c5ad478dc3e4a2871141b0e1a06d1953245d355ec742ccb746636495311276aa371d2de06cd050b551b8ea6c938cd2f4a92d63640d1b2f62e82b0e02bf0d5619a620cab2d4af34e5625697c0c81ac4d32ad1e5b90f4344766a99a424853d4764e5ac8ec9d3b26250cd64a40493a7f735ba870309dc760682a6686b4c87a5a8e840a8c98a3a8cc0d0d5b93f0b5f92b29491a6e97962a1c1463c2ca184bd632b85a648f11642c572bd8ea3023a9961ac52b97c344ca46b74d894a3a4cc9c4d49b52c8c1279fd2c24d3a1222e9b54a58a6a405332b8e849c749f26a50c6982cac9928e2e11d2c6b694a8e461624f9232387c9449c4c5278ba7f67297431ee0604d26ece8b09b4b5624fe3b2529a22d62938bf179193953c29f3f5292283042a0c9d9fa1a9929a5366296a4f1713b4985add66f5 (by decide +kernel))))
(br 135 
(chk 9 6 2 3 8 20 0x00eef52ec8749c68a468ca4e672769391d2d4a88b71fd56938b19d977177aa1a414873e5a3432ce2dd17404266f58bd0d67043c949ac8519121a1addea4a4fd3e66286dad1693898a52fd24a49b55111518b95724d538ea6a9893322e2e56e8b265ea3e51d6891d86d0d562544aa2c7aa65111ea8ea5ed55d92116f314d47a9626ac650d9dafc2fc47523346ae5fbf41fabf8ca0286d0d115587e8a5ade3286c745fbd51623a88ae4cd404f6a7086a9d86669ea92a7693859bd4bf465aa88cac24b631ea489ed6eaba861254d566a196a16291bf482add4ef540448cb75396ab920a4ea4a5a92a414992554ad1266095ac9cda242893cd54e2a71d414f95b820e4ea1c75294c9aabf558bf4065607aa1d7e80b544bbf4b75dc7c4d4976a85aadcd58e84a4e33547481618852dc669315293230cb749e0a264af254a59a89ac5cc349dfab3081618c38282cc97244a16ab0cb926e6a53430cb39397245937357eafe0201cc898bd0e6a8a935545398e943a4a6293acc8e91d9aa4e27662bf1671f11663cdc1173b91652aacc39582c4671cd5c870958e58e43a2c4ea0aa5a7e9890ec349c4ae324ad519a8cd98c5d669b91f49c0ba8b5097650d57171179aa7693acd7ed504c49f9aa328ab0d491ed7e256994dcbc4c52f2ac9b5f9792644c5499da4f17598a1c0cc78fa6eb77a84663a8a9157aa7222a82a6e5eb723b1b0852349b2566a2cc9b96ebf1322051a9bcd4957a89b2f45984da54bbb397f354149fa869d9599ba6b1d2968ea6b398fbf5a30b (by decide +kernel))
(br 133 (br 104 
(chk 9 4 2 3 5 21 0x094c14871015c9214157a22d0152850c8c837aa6c14d8ec151923b0152a1a0caa526d7ab3080a6d7a5aafc3d63a12a5bbd50d91bf430cee59852d1f4348ca7acca7afd5b5bc6c2948ec6531435153d54623335156f54552a829191398ca1a2dd297a93946e62a326a8ca5a8ac84969eb055983f90ab92770124428cbb9a90d99bf4215ea96a665cadd7f1711d7ea0a9c82dd0620b1b4fd6e1a485054d451a0a8f17b67808bd2d427e1aa48c0cd54980a3afd20294a929aa631b5fc9c4765286a42101aec765a9d80955d96651a7f672fdeb35524585495665a28cbf9ac9c1875195f274fe6b3b063a7e9b7c828ec7274fe6b311052ed1a5e93a93a7657a6a2b69d2dcbd51c75fa12a5bbe4a54a5354844a5357a9fa8697aa32b6aba971d9c85ed54b54b4a5415572aa52a0a4b652173819aa73278dc7c43531a6a02294828f29b2bc20c9b2248b2bc41d0d4a20a41d351a5aa8c414bd294b50834dd0d47578e9270a34cbd413d46578b34fc7c5191657c04829665788d2f49d51c75fa41496a6a2fd058688fc14bf25447966a3b8a7c86ab301079aca7e136b728c994d61b1d8d90d0fea5bf47a9538e846bd4911eaa521a8ead6b2a30bd51a56733708f1dd762af235b95e2dd4622a5da3298d2c404b746531a585bc06469ba185ba8c9b46424ea37aa329f048a0a86c9d464d893cd48161c04bb5f84b505a597ea318e5dc8c51c0e3e18f2313a5297a2fd3e80894bd672a312d8090d9cb0e6f2f2469b9eb2b (by decide +kernel))
(br 92 
(chk 9 3 3 2 5 17 0x0bd2fc9b23a8f4b422e8b8e8808ee8b5e48d4d96604fdb4d3aca6b370ef5720a59962b98de5597630c619fd7f17186559672747c345261a08f82c356b1f14b190819674f8e94391a5e938474bb27d62bf29452848ac50a96ace2e9b8bd295234bd1b1f52730c5291a2552f4dcbf47c5e02127a781fe6a2e8de9512a7d23539478971dd2342ac44cc38b0c23d3e46c5e6a91af61a0528deb3276ab42858a3a82aed1f178fbf45e93a17a66cfc20a594dc860250d23454ab34c2f48d9fa0e1a5989da46b34dd2f7a9052f4535579ca929688f91d5fb4d4319a5eace8b0d0bd2a4eb1945449cab829faa5143558acc756697bd62e2f51511622c8dafd574dc1d5169b8e93750e730d99adc0f73525c955e96a177450588ea955dd3c26caba1a565166e9784f8f69710a8727295cbc9fa5e99cdc8e95659906b7a7a2c1365f8ee9731c275633749d2f21d0ac31065f883428ee2ec83242ab2bc9d3aad61b11 (by decide +kernel))
(br 95 
(chk 9 5 3 3 6 18 0x01925dcfd374ac21c859f96e7ea362228da564e4cc7ea562e28c8b10e3ddfd2b9793327e99bf464c445194f64c6d2b4be6ecd12734e2208522c999bc6c97bf42148f9ba7e97c453e23d2f95946c313f49c5fd9ab74194d13a53e7e5366711054a8c8f619371b2365194247b4e6f1d0264ab9abf5054b44d5aa4d57b1d4889bd3c9723a9896e22d664c51f61c459fd270fe8d916955192f1766851cdcb711b4856e8b4bc974d8339160ab354ca5abd053c6d4c943358b859af64e8eb548e8d55266e2f65b1b1358b93552d455264e96bf58649c86a972f46c50a6240d2752d514fd59979318db3430d3f24c756b010cd4c66a4092b1430322eab2ec9728c4fd374be5680b0c45976379029b6aa363554505dcd54da796aa2b3622354445225a93acd4556e2b64ba6f3502ad16c32b6979f93359461ad66f1104ecfd16122cd8b84d8e29d2c4a16a96ab78ec642635d4b54b4c84aac67e324b1274955244a8b125606335764b93e9fcd49f92f2d11d6192b338b8a334c959b82647d51a7cb114628d324ea92b316294a564e4d44bc74a4ca48cd0c2ed0143acc4389981c7c4d60222e3a11d58e9e9da87354a60611e8b50c97244c39f93512d3b5da671714628c81819672727e99cddaa45c28eb626d2aa4a6e9f206133174b49f5196b0109522e2e22e060a69586962c99788ec0c106859f93b0d2ba524834049b59a5e868d39ba2c40cb34c92e29693a454621459a44815082fa7693c74814ec5c2868b81a4e97ad56ef5 (by decide +kernel))
(br 122 
(chk 9 4 3 3 6 21 0x02569bb0caf34c25441c5d2723d564bd3f295032ac8f21c82a0d86d516a8b8bb2068ba048eb1e3e2c481274952d448a2d1ea31391a6778698e20a5894643c7e06b704ace4abcaf22ad8b3cd5434e4770a32be6a286fd4e6068752d326396a2069521ccd1064aac441b0c61b1c2924ad5c6991687a7825652874c8959348321d86d59f828cbba89164893257a7e53c91526964ecd44c88552452d22a32659329058d46762a34b9a83f962add2e7f1d0af52ca38f8bb56e932d04a95f4b9aa622a35d332162fda887957cd5294b53111e4ca0a58cfe3a26a5d1bc5894608e834aa9494a5a98a6576d51772b8b84a93a52a3afd23a95b542952a1e495276962059a589315252b6ac5c95a02101379076b53dfa9ca6482ad64e2bb1d48d01091a4a746688ea14915191e11236c754a1471d50837d6d3b1711751902116a34048717d0a3693a995bacc9192a97845a3b5d28cc34ce6e22a8ed0c2bca59ba8d330809e48ea8e6ec36382655e99bf53e2bc5d8af2ad8ed5958af31c4c98695a46d50a4a0291d7516b7598af05992b5786a8e3e9b (by decide +kernel))
(chk 8 4 3 4 5 17 0x010a3d94621caea573745a4e146c90a342a7d2b2ee2e12b1122243aae93a8d6acd0c729e8ccdd2708927e371751866a54a9275fa043d3e433f45c90c9d372552b4cabc3b90e5d9464c485475320bd2567e8db24bb45a6c03ba0d173731e7e23e4e7e9378db0c27e9b4ae62142d52f46acdcb706d4ad216a91f4dc4d912af4aa66ba2369f935485129889d91f4b4dca38ea0aa5122295572453744b349b8993babc242a56a9224aa6a5e85e91ed58ec652b8b8894ac2447ed9d1295c5e4e2bc98b353723e9aa46909318d9dc9ac64528fa9b89957a371d07b66a3b2719a22d5f2b5a94b4e52b4c425ab298a3a0ee3ca32a12648757cdc4aea257c9c9890d9ba4f1b3f58701 (by decide +kernel))))))
(br 149 
(chk 8 5 2 2 5 17 0x017e29da211e53b454a5ac745fc34cd0a72c5865abd42c551294cd8e85f9dca734e5e29d8e2fc9d2c4cd344a53e64e0cd9394e4bd3bd085494ba89a653cbccd529622e6b4c9e6b1d068a963b293e51f250bf8ea0a9aa4a29e61d6535295253b85f2a29a9a72f21a82a5266a329294b3f23a82a3292a9b4f5384058657da31d0d15a63a156b929e1a8cd3e8e172b497ea7494ac94b012aa5a94ad1172929861873d495a3053e64f1b18611950b0cb547d3f1f4992952514aacc9e3a14a90a5e9f92ec32c466a425888e4a90522c8092a99495a693acdea1354898653d252d49793c748fa7693c657ed509392951555aa9a8a8c9d2f27a31ca7a392593acc2ecd34793e3d9064b96711e10a58d3cef4745977236389528528f3549d6a27c3da6a8348d4eb913a5a84faad235992f5fb0e1b11 (by decide +kernel))
(br 143 
(chk 9 5 3 3 6 19 0x051b35232f43f4b7234b5559471d13166a6a574a1b34a38e90e93acd2f0a32c49949c6f5583b8de4caaca321d6e5a84793a3240d6671ed1d39ac5fa4156eab26aa5a8d4e24e92b542454e2c64a27f4b8e96b52c9f8b8b1a7e43d2e46fd336929054952948ca7a5b4c139539336b948b1264a38ea4623a58d8e2eb75981d4e269c94b713534e4a5b97c07d1b4ce9913258a544d54333a94917e87723da6b35dbd453976928b382859b363a97c3413f8b96c96275463d48f4bda60c992a1a30c142dd3239a4e8cca4324aba669f7aa0298c5c4c93a669190f233c0522106449526f39c7450c379cc957e96ea75586a9fa51932cd08f25c7ec5c949f44d62f2525bd494a5e4c85aca5ea875dafc5197a4ea4a2dc9296e275faab11a2356e7eaec5ba52b37a9054a44a93a94bd64e28caea3a5193aab4bd4ad11051571d2766a528a51624facc8b91723d6221535234a93463a52aac2549120d6211e37469594bcf55286743aeca5962539ec55977057e899d0d251664cc9ea669fd0d2525d569cc7419b1d414975596243c8d2f0f54963a8292f175bae413eb3869228094a2529ec9da2122d12ed731b (by decide +kernel))
(br 95 
(chk 9 4 3 3 6 22 0x01fa8ba44bb0b54ec7464976a58bb9aa769982daac8b24e978b758b24bb949290a32dd9a3eb24bb9883ba77253f414d23ce65aca686a794f9aa761ce6698c5ca19a6091a1a9f17a5cbc28c931468332696a725e1255b4b99fddd171cd169e9294c5564fd1734676b72869da6aa7c9e3a127a18a797c741c66a69a7c9aaee42f511b2ec83478975184cb2443aec9396a42ae4556d68da66c3889112ed1b1772f19d4288f2ae2246ca1cee4a419472725c50d328d946a78e8ab46c4c63b3b222274a71733b14f1b8ec9c445164c9ea8ecbd6f0d0d59f93b49eaa94a2e13b5ad43abc45175d9334c53b0a37e91e5a97a252a89cd3b5bd0d4f4d49d8bb284ab6aa967e93bb38ab53c8b92ed523e86538a897a8b2661bc473b5bcfc3a94266d3a6a854963254455750cd59dc9e3b1913b49daa19b256497a2f66254d4f24a6aa9a4795db3ced450939286696ab73554f9dcfc5393f8d82de7e54947259dc9e3a5cd2710624b1d535429887aacd3149d57b9c5e6a24a90b54429463f6971d033b363610b1d48498dcd0d45adc66a3ac90b19ae7693098c754fa5cd43f59a9a97243aee5f01 (by decide +kernel))
(chk 9 5 4 2 6 18 0x028c991ec8e91abb0f23daac58a3a329223d94a4ba2c928fa13a752356a23a414b13d8975ed1d162ecbd97852c7487808b1474a523a9292f5b91d52a2c82ad5eab923a4e91716b1d4152f2ddea1d49d21a92c1445d26bd5c8c725445cbc3d63a8dc154a43b4414aa3275398ea7a5a8b547490a742768dc752751a424752982a964a2869dc744eeaf231194751646487a1adc1071d9d9579185cc8d1d50c4754ad12656f4709d4a49f909434ee3a91c9c1549526a7f49e9e23b27464bb0bb9a91d5463293d3e4a4ec9191da59635d84d6971d2549f2eea34f4a5fa2971d039ac5fa6aca4bb1065dd1e86325273551d4c4244994eca38e87358d0d6f177a8c34643d519584d39dc5c28d5791c9d3f0b75468e3367e4fcab28e4f1d17a3d452dea66d5d272f5aa0d12156f3b151a5a369d957170afa2cbbb1cfc9293b66ace90ab3278ed0e0244448d39414c943c6c4467221eaf3f22269839c449955830c7d4653e738dc9c22d0651d76465272a32507d41ae6222dca346cb526405449eab25a9e77bbcfc92a9f278ed0e1ab31462734b51e2e22cc34467e3f4b1bd49fc064e1894bc20b254192ef58ba1a908f93ddac116fd061a9519cba3e3a91847c94a899223e03352028ece62e135809eac722ca334e5f4b08ec9dea8699a4e88294b1719a58c750d47aac19a46c74c904fa2d0a4aaf42ae4eb5046a2cfaa580851c7422e024f96651c8c93aac58b4c66b261a8cc6c4f90646c972ad7311a788ba52978a52763b250c9a2a4a3369a5e88b2ae6a11b22e2e1fa8b2d65e51d2c971213454a9aa4a9e823516cd5aaae3b01111419054449fa4ecd559013263697c3686a7 (by decide +kernel))))))))))
(br 101 (br 131 (br 97 (br 124 
(chk 8 4 2 3 5 17 0x00dea708b50a5c92a3651a7c50a625892f0f0d6878fa42c8dbf41f6427ea1e99933919233d23646d21aaa7a91cb5422844a6668d9334f236bf1524b9169f046dfa53508fa459330f9881ecde4193ea92649689e9756e4da847d92b5487c3446d234354e144874ad7e2527e8c6a710a9b8793e3a8bf29c5192e9f10d5bc3c8693e87a7aaf4c86f2b30f4cd62cd02426f4152e8d9134f21ca3648ea9589724695a368910d95a529ea855e4dd2325c22e0a3a90f33246a308122c8995a46af10a3e91221d431b4f8b327c44d0533845d3d3e5448b4452e7baa422e62a123691a525394295abe1ec507d4d96e2de8a548754ac94a7305629422fcaf266a295e2be574d9287bd151b4e45ae630f4ce1ab5 (by decide +kernel))
(chk 9 4 3 3 6 20 0x029a495fa94c0d2d12e13e4357a5b2b12921c9f62c844e94620c7d29d2e9689ea4afd5255f0d08312b5098a87aa642142b725d2b1170f0a148a56bf818549fa66cac89a4225d9b0f20d661524ca4e9f0b52850e3b858dee99adcbf4d850c853d4b8b751c6b4f8914949f1ad53030bf29e1e81cae5e2bc9f08b80992152972bca78788cd353f2121e279424a43cd1d2e3593f0304f90c8b57a1f2b91b549197b0c55397246926509469f29e34acc8b2835319296955a786f302c9978a953cb74bd16274794fccc2ce029ca1e24f5729d3f23908267554cb34143335052342bf499a4e8d92314f1b4fa349188b19b2f13e91d9e670f688af95e4fcdc9ed4c49d922a3273448b878f549c974fa72a2ccc2bf024cca78793ea2c8e1a284274b34989e93a3450d34d7d2353c3c5389d174675146f54926bf050d7ca78da6613a50d7d0f49837ccc34d7d2e91a7c5649346d7e24e1e91893afa2c8994f2f192918de7e98a46a1aaf95c14a68c99797e18a7757a2a28ca12743ba424cabda23dc82a5ca3a72c909e9ba8ebf068a648321c91234eeaf868a7a8e46692869014e547509474e9224cabd6604690b1b8295e93a2a59d242648d2760a20b5562810b162b211924692e2aa994148d57c353e20a6689f2a4b913f275fa5297a5c3a9214c89f3460a58a521013e98a509cc41a7c4cb44516b291ae2a6aa30db183f5dc9f93abe570b216918c920d255797e9785c98b330c5b0c9d554953e878c91232f0cd539164f52f0f19abf12518d2f628c566a7e0627cbf13e62ccc29d8a92a16af2b2a8aab0f057c158a2a30f2fd532bd5b92c9e5608b13d5543a452b2aaa39532732f51e5691abc1032751d3a22d6abf1035f9064691657a664ba7e1b11 (by decide +kernel)))
(br 100 
(chk 9 3 3 2 6 16 0x02425fa5e4acd34ce7a4bcbb34ca3929251d5338685d9473b968b75abe421ab54a9520ee4a8fe87539214b50d5b85399c62aec794353f234a4909f23b84acce1a2653f0b256818222b724c9f62a2a4aa9c998682c4653161a4352b1192c9c495294b60a938a92de4627d2d8589d85d967254cc974fc142aea0c3cf22c69f96a9669c8c4ca0b0b0b19e92945525549234fcbe562929ca9c46c794fa5e96ccc8dad29ca92b526e2a6bf1dc2ee769f99a725ac2c43a7aa487b8791b58d274f94b34d6325ca39785dc6d6a4bc5d9467ea7e6696c8e1a25f252629c91b5a94d4e682a7a6616e5194f4d3f64a94c8e06f505fc2c8748d2a928568fa9992f12f37d4d3b21e63629fb3d12f9ec141a74f5b87d5fa5f257c90f0bb85afc1794bd7e7a69cbe5625ca31475392f0f599254a531444274d328d5192cbe07132464ee165490b4887b5a888a263f52d919ec4b6828ac2c1be16b30f227679266468592782a5e9f9588296b234ad0b091b14994555243a4b13909233f52f414b516e48a5f2520a9686f4b6822c427cfaad13ea92464a28d2526c8d5acedf20f59ea9243c8c5ba5e07b49e22a4a4643a729d2b677252aa1ec8748e4e9dad61aaf (by decide +kernel))
(br 124 
(chk 9 3 4 2 5 17 0x013346cde5f9330b4ec42d7e4953d97a4c132ad2ed2b2303ca824ca4a45ab4a918a4a9aa4ca1a92aee46246bb2a4ad998c51837ec8e064952f42d269f13311246aec9f6289ea4b2324b035692f4c84495a41a1cf743cbf5aadc449032469b24294899a665b0b568988de7e8c72353863a1e9729d6612e894342da9ea35129911f1372b24243a9d1a3ca5441a06bf2461bd231234469e999e536246757e91b20ca385ab4a79224a94eb30fa99830a0a99a354e8db153e0a78793e8d25c8b26645a3668848ccaa74ce1a94a442464626224652439bc9f998856890325243ccc458de3fc8c9e90a890d1429e54ead12e469028789741a1a56ad44f5123893d8790520aa2b453e4192256a656e0de7d075aaccc246851f67aa72640834fc2c3ebf4b79992b28b23538b75ac3562cd066d1ca298a6f1a72591894a5a88a4a48ced0e14283244ad142b515a994b61643414582bf49d9a72542cde24b2342d0e95334508206f30b48c8786a4ab55886299a4695b2311f4b676859061fb3d2b4c5919f44e5237ea5aa2d04283239e94286a6420d2325a3ab352a48e8ad1246254c53549b2a677254f827e46c5434d1264b52366896a54d2343532cd5babc252bb4ac7db69312ccaf2dcc52c59a18a5896e43db4cd82899a54b70bb2be46439262856ed5162cd10e4994b4cc3f95e459270f5bb167a2dc7d26491a5e52d214c4a75bb54439262634129d6ec525f3356923504874c5332728d8a8a8ea59775f98a66b714f91a669cac5fa2fc5682bd2afd2b5632317e9310e62a6656cbc3167a355221bcbf0de9197e81a1c9b0feaf4cd2f56ade4b13 (by decide +kernel))
(br 106 (br 129 
(chk 7 3 2 2 5 13 0x049428e9bab54989d052710f459533317e90921495514f925485295b826c8b5064292a7c495552c98ab77a824ad3a297b99ade26245332b49716ab724a31a7e4f2f1555f92e125489fd2f4cc59b345ac9d6e092de4fa59b353f11092a3288ab4b198cfd2eca7acd3e24b1f2cd6e0d326d33214952928259addea07ed3cfe99a7cb72d64f23 (by decide +kernel))
(chk 9 4 2 3 6 19 0x0b74ed1f2bc5063653a7c46d6e9391f57ca446c8b2dc976684ee96969167b2549f5789f93c8c15aa12749557a6244d6a96c2c99abe267254567612792a2a99a7ea643c4ed1637a662b5634ccf747ea6b79487accc5ba025dc4c24f3352d4513e49d8e4a496328a8b780a275397889b15190ad2559a49c945b93f558889f0de4fa52a713e57a52989fb1f2669389198a8289c0409f1be4a25351466665354ecd13e66a9b3149ec680d26461bc37a5f3385b1c09eaaa4dd7c43d1c8d56c4d335b93e4dca3ccd411335baa6cd49d458284698b134cc15e53d375051663966ad2850f898bf99ade5204ca4dea4dab40bf25d26ad0f29f7a8ad254c727d9a4b57733978177139eab35f2bd055144f94d4b53d1ec995796e4d93d4b5110af335163ed340fa4aa7ebe995d96517696a66265942dca756976b3d24b1adf3d94d3c61cb36689b465458995e2de4eb51a662a9a15b4993d04669ea93cce460579a6adaad3c66cbc24c87a2a9280c9c2a56a3354d2a4b34ccc42b6aa98cb4525054a898a6ccd63cce172117e263412d493afc5f9d8c7a76a397659bd4a3a76cd276a3a4e92abc0fa92ced5e9984cd3693d4d3b2cd9b114f82a45555b2109b2a6f3257a95f89a4e5e162f53f54d4c437c4c18ab3a5280a7aaf4c52fb191f1eb973f6962bcadbf61e4eea3411369698e29c4aa5aaf6282859b63a88b169c943792ea295eb59183d8de26d2a93afca947cb30f52ccdeaf15e54ad4568cd445274acce172b (by decide +kernel)))
(br 136 
(chk 8 4 3 3 5 14 0x005ac34f61f4794fabc494af95c4c13e599588b1368729c15192a66593ca7e1a46b3422e422ce9347c874a9662545f8ef33868435333e92b274fae40d34dcbfa2cce1a8a810f55579770d5ac2c144992a493554c592a2a1a691abc45ae44cc4c92b3413a974082272d24d1653aed2946b16421365c8afacd9b2526692b16065852d5545698b4549c9911613e8b2659a0794f9255fb36762664f331254ea46628911e4bf6691aa78691311aad20d550cd62c0c6059a579770d2a56ab7 (by decide +kernel))
(chk 9 5 2 4 7 18 0x01bc7ab452147c87054a66509bd8e4b4cd68967291a25993e4d98e5159a4e96a2634d4b47345469a367b95f537aa644e9367a95f0d0a4aaac72cc59a8eb1893a7e572d7a85693e4dd3ba4b1e2a2a49f1154fb1d2f99a9e22653573154b64219a599524e92b55052f54c94d12f5c87951523525517acce1a2551908351d2b48d5e5dc356ab115395a662a576939a6898b913366a8aa78959fe266f21a63a564ecf52d54f484deaf0a4a566f89889c959a86897a7b0f7aa4ea79180d4fd4a98186abc25502276af44cf537afc999424ca46c72ce161b48b2aa2fcaf22e8e4d8af48d065dc34b34385da36908a795a5e2a32f2352727a59cee1ef513b1ed2a2347d494853f58e2548b2361a59ae422ca719e564ac6743d8f134988da4642e4296a4e18595bf49b4852792891c953351c969370b86b343c8b8c8d5149cafa4ea8c94813e8929f50d3a86f1d5320c66f48c79293330f3271050af50459e44ccfd49646379f4999d59ab90c63f5275c93648c51d4195bf55e950c6919fa9997e12cf248d3220d169d092c9cfd22d3a127254c685a36998f2857a86d4da4d3e2d4af4b441b342037b4cd4b8992d91a4e50a3e8d23e669ea9195e9f2024e5728fa4a2354214d4b4d6f5284af3343aae5a214ecd2856647c4594f0f27d3b4904c9a28d2d49d08327d5f2717624e9f41966cd858499a68d42c9f1624facd418d8a4a969c9acc52cc2ca724f98a59b346893ab9273270af509725999b45918b3a3e22d8a589324e889345272753ecd12f8089d4fa72b999c8493a1e3345da1e4fa35a2176f5246cd5388da4ca28837a95f23273275a85c936579773b34d239284b936589324e8852748b4fb34a289d4fa72b999c356f05 (by decide +kernel)))))))
(br 123 (br 89 
(chk 9 3 3 4 6 18 0x12523695c148da5647626c90918e85c9328ec7c173411ec872651f4743e0a21a20b2b2b59a96a3b1f19a568912b4fe1231b87d7df2ab091928a3c95f211346e4af98e82b63f3d23b0d514489161235f43c8192c459a21a90d7d0f4e8a721f253e58a7a83fd7c2651e3d69e68c9ca38f5336870f11d669731f82adc82a228c8c916e8cc76264189b906224856484ea731b80c14495014a6be25aa0a629ad6d372534f244938dc7511131489853e47aac63a2d623133f8bbaa70546529091868275226388a324154180c6c449ea94a5a809224e8a94663b135794f3e53523b370c54a67a0f543491224b93fd1d198ea4b13090cf62618b25565394860a8cd0d1187b0c30cb72c48e9a31923b131eb2b0938c92b6732946d1d7a88eca4ab899fe9e3d50d252c90b14e92a992ac3e90eb53451e10d569ea9923a34a72a39291a53a5089d1f5321cd0e48b0c7b57858cd44666a26662f509964956a7cae1f0b (by decide +kernel))
(br 124 
(chk 9 3 2 2 6 18 0x02570d42c6296ab73544ad5112b97a6c43cd424c6f97c2c2fc8f8da162fc8f95aac978918da6287ade1a15ab12d48796a9ca2296895a7b6354e1a4cd034ad53629114ad314e5294b55aab21e13943d0e1a96a0ab78fb343463626a66a722d61a6895a4350543e7b3b8f886ac468c2c86aae56af09ad7cb7868ab11b9ca22a390d9595b3b2dd5f2505aa836d5766216e55abf316684dcc52b62885051d7e43d0d265494e57898d7c872844c51699a42ad5bb5446a1e4895a47c8d2b59aab08b56a662628fa1c635b89c992a743d3355a56c59e9334e4ab57d531615a97e5386896b4754d6e3253943d57311339d852ea6ad3267a4ee731f2a628ac92ae762c4afa3cae1a12657cec2d4ad45962484a949845ab56f474ae4b1319a50826e9b5a99a93071668935a942ab1362659a5aade1a4d42dd3644ad4a11f6622c4752644c9262d53646922ab0c94a6ca4596ab756824e5e9b2bc226be57aac9795eb71564989b24d134bd6e262995495ead92c7462931668a3a72a127264a242166257956cd192879564e54798b167a16d1f56a9ccc63a2447521eb53149c93649a66989434de1e648b721d231b1352dd224c831c6d335ac743acb61a26a4f47d62a1b390992d4a18993151483868832858b4726e99c764ac3 (by decide +kernel))
(br 152 
(chk 8 3 2 2 5 14 0x00ad8692f53e06f50932acb75455f7aa42b54d41b4b554e3607f89d1d37929819784b8a9b9cbd1953e0604ca0713aba9a97ad44bd5fc0bd642137c0c6e6ac331c8c94d1ea99a3a5287a7243d4f8e903068c9deb410ad7aca423c9b8198f0d15346d5263a9f1d5b856a3a5492a36abb0312924d5a4796a55cac2fd3b9996a1bd3b489870d17ea09865ac4d930b097e063a9a899a5697c758e4bc7a98ea1cd497cac7aadd2112528721c0a52c3878a2cac54cb763a42136a9afc7626252c35745495b2b11e54b1c2fe66618a1afe8a8ec4e16d5 (by decide +kernel))
(chk 9 4 3 3 6 19 0x0172bf0fe47aa48da768fa4e25a4ebd4b99091a117018eadc558a9a571d4b53b63a6ad5068addea8cc2c24f214e60a203218ea320918caa616c3324618b73251d30e43111125a96e54a5a8d89a89dcf47d54cae1e4153742c23efeb392723d2f30e9f0329e9795e64849a5e55de4f72b8e847a8697c2e52112414892ad8e2e6430f12761a7643e4263c4444c749785cd4f6196e478b797a263b03050552ab82a1e1639795662c15033dcae4a0b71f49593b909ed5263c1459c8f55a5e40d215b92159d871d808c720644c2c88a3ac38c81ee0293c1446e0ac34a519688c34cd2525e5791e5fc9c5796e5392647bd44d9262be5f2b12b4993b2fc9b5596e15ef5274ad16e4595e9dad59215fadcccbf61c7423cbf9395e287279dc444da5e379874bd32578872bd6a15e4dad4d15b821c91478995fdfd570b86d3409e9930d1d859374a4a3a5e24f6b23d354be9f1d81a1e30cb7908af2b48e95e1eab52b6b70b24c87088a050f278991be0612f6690e57c450f458a911681a3e3ab72224795e87a16ab22249d0b4452d64911a389ba8a938eb4d15b99a6b2f8e93387b0e1a116604b91175b97877939530508f9993340d812a53521a81a3e5f1d15b829059dc3e0210d31606a7c4481a9e548c5334b543e2225e509363a94b0e3210190a1e8b40c2364287b0da22876b3445593e3e325530b096f452d44dd6aa2c761a4ac453b0b564a3aa1a670b898f547486a0a5a96d15f0d4a6d28ec2c94a1a48a4d13097a1ead152af8592680a3ed50858ea1e11da6a034f43ccd2be0a314af405aa2e51d8faae5697 (by decide +kernel)))))
(br 129 (br 143 
(chk 9 4 2 3 5 16 0x021c0a7959a243b34b982aac9284eb34b9829322449d2663ab70d127cb76685ca8ab7336ef0b099638a0b3458c75295b8b70654ac996394f5389929ea719c87252d121f2555897c95515bb342deae2c4b724b3da8c760a5050125d3d28c51a6c524282994dc95354658e505330b54dc9437a449d5bb35aa2832520a5692e51a6d93230d1a08a9aad472a26aade7a489fa57c54d5abaadd3d175aacbd399289490e99252c53f415aab1a22ac8d62d8e524fcf44aa660c54aaa6ab539625a895113634ccd59a1922fd6ead05b93f5556a0b3d11a568cd2b56ed14d41392fd236327d5b252d63af91fa0b3c1b342b5331d494c515348d3329dfa8e8a9966cd9a848d5a4a94efd9286129c48d4ecd6296aab11d669337e8ad0ad2a4998da3b539291b474cd5a8793344d91b2962addf20aba9a5e26aa72de4725136489465fc759331 (by decide +kernel))
(br 95 
(chk 8 3 2 3 6 15 0x024e80c3c4d59a93c2c49ed635453a672542d195bc7418658d6ecd2ac21ec3b59695056f1d92c148e88eb564a56b2430e4b11113438f54bc4be3a3e8dad525693bf423a9d22e1a1ab2f8091d7a93749e334d09da6a5f116187aa1b2f42c35505434fd4449d9989d85b0d3e2432f1274dd133fc148695a93a9b11101a68f54056965d133fc74b1a5e94a66a1a320c993c35294666f0b5ba5c869ea49d379482764ef54350f12f25deb295b81be82ad2869b95b0d6489994f61daca687aade870b0cd097ab94f356196ea19a72f8ecc416a98cdd2f474ad21e489aa50a625a8133554894e43a2d3156adcb5aae2630c2ba9ea1cc9898ad8ecbe4af9 (by decide +kernel))
(br 99 
(chk 8 3 3 2 5 17 0x04151316f2f14729d0b93a5e89b4c1419792f297aa1a8ea322168ebd4948a8b34a38ea4325465aa2dc1b46894e3eaa5ea978282664a8cade222b4379519990fa7a4a53bd453c6429deb0d58d3492a8e4c90d4ae0a4dd1d49c68c15112656e1bc23d6ed126616b329e88945525334d429ec7251ab2b4044fc644ad635464a6aa334f6689993f0d464a793899a5f254352b4663b230d146652435328ecc48e8ad13248838cbd3643a4ab72ae26f9 (by decide +kernel))
(br 135 
(chk 9 3 2 4 6 20 0x013da8a56151abc4e53050ab22c9f2ddea51d3389c742dc2dcb989a2c9f829ab2f4442dca92ee4a4b890d643d92e2663fcad86559435ba8ef524a27cab2dcb57ac9c938b71335b94e5da264acd828979493349c11eb72ecab829633d0a3adcbb82963432fe99a864d94e4f87aa2c9d28699a6d2e56c344bd2753d435392f2a3434cd6f2519a2c587198e8b115a16ac3475132588d34829724892b4dc44e3b47445862724e932c321a7ac144ec454e4942ee7f6190da392753a57051194368f1d4f8afa6ea19fca724e89d1c44d5d344c3a3a4a44d4f1d1aa23b578995f4de4b290cd2c68e92c456eb304e9fa970b782a6b2709d2a52ea194358c75ea29b213360216690b0c9badc978cc2c23ab1c96ae9393d0a0c7535255fa5dbd4a0c969e2ec8599e563d51d5447eaa2b109d2464a18a9b20a58d3c957ab242a442a7afd92a021f5ea545478694f58c6f4a58ac329286a032753848505aba9a1864f95705a4a56314fd9ebd49aa9a29af513564d265e2cca12467b0109d51d5161861a432f4d533475930d4b8415eb393352910d6195f4da4f3d14997aa29cc947aa665261aabdfd6f230cda382662747152a8cbd4f1fb334b833513aca3d335fd6e2748d494f55394f4dd2723a7ea5ca09fa8ea523ca42b78590d5354153d590a72dd37510bb97a42a5892d754da7cd42acb77ac2c5da431d4a451d4bb6a86a8c4d9331186668b519a628fda3a9c9ecbc8ea624c8949e59a0d55691a8b48aa215a6696a62cbcfd4dadc4cebe26c915b8792dd435454eab8993ef9 (by decide +kernel))
(chk 8 5 2 2 5 17 0x0bfa4a9b9eb4d48c918b389aff470b31ee1682a4a888bca8aa8a7a4cc3486c0646216d141dbc5352520ca7828a7494a6a4a4cb34b18e899a451d23289d1e2220b7f4061698a3c619ea26e86b0ca749486a4b112659a23aa0a6ec34967a2cc2da3ca1588772829bbd52582a7c8692112256a3680bd5251eb0d21a92c9c51e86aeaaa55c9134ca195a4d9ee1a59d43151a19ecd3928cd29e031da693d0f249d45a38f5649365d94d186829373d8ec343261a7aa729e9518ea830128a8e829e9ab1a7b1d21ece7ac94829595161a92cde46475294f4c523a62973058990d1ea050d234d68aba54bd4569ea5ac3532648a994c2d25252335512d446a9d871d989432871d23a4756a488a16a9373459a62831516d512e54c7487133439372556c4df32f (by decide +kernel))))))
(chk 8 5 2 3 5 15 0x0344994cc579ea9f18e5ba6a4fa1a435627cafc5b89aa652b5797e09f2553263c14bf2ddea2cc6ac842ad5e5fcae2626a5fac4c92de1a20a869054695ab768c9c7a9a21ea869a2b721ece2a4a11ead51f448a268ca82b1094c54f55ba2225daaad20a996387d344af5153110d5ba6af54653e162c724c9f3d6572f13b59a465fa62192c51f68209d95d664a891a5eaf4ed13639125f863c4e62a7b5457c1532246b74c5a31f (by decide +kernel)))))
(br 123 (br 97 (br 131 (br 133 
(chk 8 3 3 3 4 14 0x018a5c8c55161a6f086b44eeaf25298a1a43632bf20a18b619098ea49a27a89986893c14bd3445b97a52b14a0a9a4bbd67e28a629ea52abd67392625b5375249fcc65a4847ca5ac52e68a345317a891344a69333f8682461a969ea971324852d41afcaf5984b8972fceb0d0bf389722fcea62cb57b4721a7a9314367e25c9cc153f6298e3149fc3566c91277ca325e868af4a10a31c6425b67e4da6ec5968710f27d294b32c691a6697a6ed1292a12426896d9fa6ec5828714bcb912e9b9115c9635f93259cfc4c4834b5f246a0ad109fd14be3453951e6e4b8e2bd868998de4f55d311a3234fdea9f (by decide +kernel))
(chk 9 4 3 4 5 18 0x10143c5f8ee5c5071110687be45f9a22f4d12861f291114f9ac35cbc9ba8e314c0ab29ec16025c9313d61e1f2d12e519418a8cf4f5515314dd2d59c8c1f294cf52587c4c19286a4abf25ea717d0143e6610f7ca537b89933638a1314a725e065990550ca18f989a1b0f22268972b9a7c1f4a13150da28a2be519434ea1f31350d19879114fa02bf11199899cbe02a1a266b202b345dac0c5ac94f0debf80ac63148927d929cc852509f13f535dd8a3257f1109ba7d8af90a7284d12f4d645845a732117a5cc44d54bcbe66314b9264bd4944f64292be6261dc9916397b442655ef9122688774b94e5caf4404bd979596896e12280b14a1579068b20a538af45b1c4146aa958a44942418a7202a53e44cd4582a82d11a22958a8caf4d69f91d6c87933267254b50d50d0fa696b14599afd0f88835ebfa0d3e5f901b5a1ea2cce0a21f3340d434e4f59490d09ca5e438b4fcc727ca4a1b0f12117b01245114a6f69cc0c63a43439788191701243051212f50580882c867227cbcf931cb31ea6a8754154a5ea7cc78a4e3d254c6f6abc3e469b0bf9882861e4f8de852a69cb144c49ab5868d126cb39682cd3a4c49ba6a7d3914f629664f97f479288709ec3c9e51dec21cde7704d9a4a143a2c9ea6eb31578788b2ced6a1abc2be7b26c935993757d16bf27aad84e6b692cdcadd0549afa7c9e8c965c37942a59cd4e0a29b31062d34a190b54bd1593e4bd9cc1482a425e936414bd4855e3553e81cf4aca627c9053555fa4cb4819667cc96465250329232566f510f82b451927b311477ca7281c96531b (by decide +kernel)))
(br 89 (br 136 
(chk 8 4 3 3 5 16 0x03888ed157a850fa40912418f6b5494b89022724097a48cfcbf1259fa6a85a368b8fa5ea7d0a244833d94f87b1423a858c93f2dd2d5c8b588726ee253cbf5597b3d13d9f9925ecb58a22d2921c992444e94a48aac55c764b13092a14b72747d488b74196b2dc4cb2462952832f85a69e31626b9a6eada4489ae74758c12ca63d96f1d1125b932c99f93722683494b5a7e3da4e5ba371d3257e44c52e267b5788d94c7d2249b16b8594b0a3dfed631cde3692a2e852168dadd3f0d (by decide +kernel))
(chk 9 4 4 2 5 19 0x09aa1a53c751749d3722f0126e9f0a5419223d49b2963a2955e87c4c7a91d44e1e5789b4fc8c87853a74b524c9b21c8293a3e8ca1dd255f90e53a44c9868b5325292f4a5898a91258ba3a82abcbf26e0214ea926d0b0ca9ea3a53a5285a6ac97a8399130d202bd10eb526af54f83e58b1709166c150f02762e9e97c85a0abf22e82a1c9ca174f8790b129549394c6174f4d63a12749649494c53d4fbd48b9f2a38d1a7a6e4989326c5598a7f24a8ea1682afd221a2409dca70ba6326c5f0632d9a24d89d2d4bd8ea0a85cdd3f0d0a9c3e1a51ca0a622766ea907fafa6e3b131625297a94c650b1b044e731d2593e13ef90bf49e96a79624dc764a26281c5d0b4e5194a53d04dca499b38f68b899253398989493281ce61627e4fa664629f2145d3127e371d1318ea2f0d10b58a724e51b23698c5c428da449024fa663a1024cc76529d7a9253e5293d4215a296a3a0a720df28586a4a8ca029119287a4a4e51b4b5253d61ab1668085b38f71d42e7ead93d4953956c7b9184293a9cc8d21a1a9e272b914fa4cf49f8dbd49093993a06928a7a44c949c9f56e370d03fd0c489213d9324dc8d3b0182844e829702da9a3f9171786a445f8fe9293e4ebe42e8e245a023d8f2195411ed2526ca0a7d124b463145230562885a06f544c1fe26252f585a0a830d13fa444c4fe12342c4b42902449173f0b6859fc428fe837ac74045dc4a99f902f58e92241c644c50b20c9894d4164a90d0dea8c85cc76270f0d19295b8ca7c40d2327c909e4fe4193687c054ab7 (by decide +kernel)))
(br 95 
(chk 9 4 3 2 5 19 0x04fe3a9698a4a5ea939312454b49e1b0b25298a4f031a33310545e670125a90a329483d4b53154585cc54149d19485298b84f54598a4294c4df24352949e0b430c58090d56e3a20a5a98a93c35354651344a5221ef53243255b4069a29d5b9aa5b17504275ea86c74b5242a9c4c4762e9aca6622d4988994d52da184dd344fa62999b84ccdc8ecc6270d7cc6c8985089b5bcfd3181850ccd0346e6a2747b0f62756f3f1465ba8f318683596f031171316f5b50c21f4356e631b8b8adcd49329a8ea8cb715627f6b8ec0c53d5b44c6c8da1f438288d93e28e4da449f5b88b27d470d07b22d1b0b6a2c76264fad44593e41b15f32511799a36878818584da5e06262948649324d9573110f50ca67a2ba75286994a64af924a99a52989564b52964a3b17050c767f032f626117ad89ac5d428926650a5c4da2e9acc602d51434fcab929172ac916297a27a96b15925ca3a1029d2a4910d23e902a18bd48a8c476264fa369a9229913f9aa0a928b714d51956c927c27d6e42a458a4756a8911d324830b54cc4c8516b29a873f8586518d36972264189fccc2ae8ea9913138e8991f5927b86817a7d8ea2e854d4419164da870d10293a26a2b149a851aae489574743d8a2056a8927e8e91d226a1d15353157a869ee3311 (by decide +kernel))
(br 92 
(chk 7 3 3 2 5 15 0x01eaa52f48711d4151a5897a3d54aa70bd8d8f52440fe9192e44c86030510190a071d09737c35364fa8c8da1a1234fa1ef54050d8290d2c4a553e3a4354f1256898e81897214758693f050a5a7c7536b70adc7517a783fa471d9289c9ac1d54f9cc2c868c68b81fcd71792c756e87853a14b72f637131064f92512e44a4442d2f8ea6ca196e8326e9f868a396e8bd6c9e91d92a1a4f6864756f3f89a1f11 (by decide +kernel))
(br 104 
(chk 8 5 3 2 6 14 0x10d414869ea43e0a435051ad6f4b045cfe5b28c77a78f948d312984fa6e2969f8bc34224b786c16b645c7f10d98a0a1fdf291c3e871b091c3e0aad9ec2370d14a5bc2e7215f4dd4f1b242a7a3294add2326691c961e1524360a7c97b3726482add3e05bd3d3790a1f331251f54b1b48d4380a6c8294b8b92320b5b14382a6d6e53e168311796a1a7a8f504fe8294c2e732d4f42bc919cc356e252a3d2c22c9b28d8af99293d87854e7298c363713 (by decide +kernel))
(chk 9 4 3 4 5 20 0x013f9ca1e4fa6c27d0f5489f53e0626f4f27c9aa8aa75ec445ea6a51c5c1530523b0b6a89fc2d0520b2146c5498e85c741236acfe0a8596a0a6d5d0b1b52a7c2653f54a4263c3c4fd8e18aa931e1f434d84de462b653e5f3348e3aa9089ada465b94a9f24610aa54fc6ca7829b2f4fa43378da2e91c3c46d25828a346e9f0353bd44f90f5365e9ca862661933351a7e5bc740b1276b6a792e3a0da8d415924753f1b023b5f4d6631b4feb717539062727c92e978f98d9313e56e2349151840c534e90246b24f6a70a70be7520e7226e854fa1e9b62c344a5334f53f6a88ba52d5928a548d3f07b31e7e91c94978e85a6d77116e992ac4395686c2c52ca44fcf7239c891b54b78789fa06639571d27f2304fcd7258e957174354e10d85cfc4fd525b93f25e0663a1b1d1255bc3d364844d94ea58d8648879c9573d19a1573950d4151e7b3108750d6f0d112a3c9453c6c92a6c4ce7e07f7cd3ca9a8f3f26d0e1fc9726d561f48d224a5a0c9157c445593633455cf5257c86aa0c9e9eac954c8c9c8be116b7444ab9f886a5a8b57c2c3249fa96a7ce56e14b2acaf9ccb5aa4351916e6495255cb62214b6a95e5b9474792c5c1470d464a527ea49369129e72bd2362de7a4d8b726e4692c3d8b130c56a8a191d4c65e29f336a8d5496474b051c34d52f43cd3d1729887d4c5eac286c5e871b1aaab538d514590a7298a1b1716e98c7453c6e26242a7c0cbd1373fa5e26e89a1b5f24286a6f2f53c7429e9ba87211330d31e6614ea58dc1429e3a294c55e8a3242f5458f525cbd8187f63c8c4598e81adca6a465bc3c2629196a5eb54a59ba7d3701 (by decide +kernel)))))))
(br 95 (br 85 
(chk 8 3 3 2 6 16 0x0047c75ab014650d08b9368f315ab132e43d486cd52d31442a6b1d8da261364aa4e62c4dab310854d636253136a9ec3163611345add351424ea6daa8910d2e67e434c50246d69d86ab65ca263705192828255eb4f1277aa641cccd869314a5357ac5c22e7349e029a8e31d26e3626626054a549d27dea2859a51d178ec6c66cac9b92acc21f314d99a0914d49b4a91d2b52b9284c55b5324d4f1b86848cf49b46d1d23a13bb2cc5494f55b2589be498a9249e522e6912bd3b0b798d3d338d82b506912e49b2629da9a4c49b3e4b3a7c6e1a1ea5cd3c9b46d338c83dcc5aa958a2cc4893e6270b08eaccaf45a2e539120f64893657c2d170f92cd9a579369509181a9e1a4664a2ce3e2a44898a4349b2a45153d99a82913dcfc4348b6295a929258ebe445a4a26445a552548936b38997311 (by decide +kernel))
(br 133 
(chk 9 4 3 2 5 20 0x0256936695f0d0af1f61a99cb52908b8f6a7cfd3394a624ce5af503dbd526b115e999722ba99c4cb951d3b96af49696394a1e1471d1639fa92a2ca69e106a99377f56d49988b328c5f0535a23d94654d8c8b48841a923dacd5b294b68620c6290659c9c9388f98bd43464e90a669897ab90b920cb58ea6c2e662909374386896ac412f4d2b4b37aca4535eb3129e4c6b6598a2a634f4593609b3895b295ac76321470918bb26629da424dc34f50c9b2cb626b7096d6c9496296d0d4f59a6e5249dab6a1a9e99b266205bd25467b4dc96a6ea7a86f9296a1a6ea785aa9f378eacc206954dd925bcc4b905cd3d372ce3a4cd3e9b868bd53d318cc6ca592646d214d94625a66a429905cac69f93a430519b291f259ab56e4142660a9525a4349b99a8294bd499ab47aa2627d3694a32b5589271229d99a89d1c415a2a687b6281d56a4cd152d86847a4d732b0e24a87124ea326c8b5ca3266a7c23290ae51399ab57a166a3a26a1aa32d4a47a95a24ef544d215199b3304cbd4c596d05930725215db0ab65a8e842ab4952d43a96a4d9ec245135197259889d14952e55a4ec59933454d63a1671d11da2c4c955aaf422493a6f4f27f33a2841d1495ae8cd2be6ac9056a4d2e4e9324b5222d536214755cadc09793cde664a83da4cb3668cd20d331ed365ca7e1a18a336664ccb415a4fae49b336665ac360e2d4754a46285ca27335768a4cd5d56e3a24c9b9a838abd1326d6abd23a9f046d3689ccd29459295aade331124294a621499999a4dcfca1a573196a3a20649ab49b1022669bca51d81a5c25d4649937311edea1361429326d8e2b57a90ccc49ad60ed5 (by decide +kernel))
(chk 9 4 4 3 6 18 0x04950713d464b588a0e92c4c46501939254453d898b58e9eb1b08ea4af989a6283a8c4ce0a466227cb4c15b433f87c9fd074584769a88a5c9591f3f0c988c1d313e60628692892ac507355434dbe440d3f3f9371132626262d5445a73b131b3890a15038d820e7aab5164dc0cbd2853112544d1f8184ba37015ea631d6a87b49c4963e86cecad8fe4754112327335671b13693a3e506361eb1d324a6d0e7703828b94ec23d16116a0a4b3f4890d519214dc4c1728cd35471b06a9933b52d5a8ca4a21a9ecee3a8d8974dc0c44d0392840d3b255059a22d36b388826e4ab3236459370347422c7b56a8a4a5aa5157a2528b1ed9a16a5ec75371323a86b4df2b70a3a82a99732720ef582886a263a9889551d1d7c91b4c445c1c8dadc33497a69f24460e98a3b3b21a83cac9fa663e511476769b81893c1449df3250b76688f18a5bb360a88a621c4b78e9eb1b111afa3a9b11d49d314cc0d6647c4fd31285224d92f01090bd49dc7daa4ec9dbd5472cc4fe771d92a564dc1428cb786be453a8e8e9371169a7c23ab74d4f51ac9620c6b24b434983265290a32f5405354752553d16988f94c44c5eb4353e76324f9282434f545adc4368a116b396c451d12222d6623a8b5bc948e8c5122b72627cced46d58984164ab1324bd9594f50c7aa4c3249f8697a6aa02435358e8895797227cd57aa8c92a022f49292b0d17b019390d40462a7cb74959a2dc96a6249a524aa6a4d53ec97a9013d52557ace3624ab3ced2b0976a96e13ab72b61a8cc745aca3262636aa2222d6f1309da3b054c56e25d6295ae5a717 (by decide +kernel))))
(br 89 
(chk 9 4 3 3 6 19 0x020e3eb753c569ac1a31f5b9ec9b08b8896b1073d65243a2c8fa6d6e19a21d5a8ebe45161a7aa3ac98bc4c41d9a898139bec7caf56c952d4d5f22dcb120f45828cd649018ec8c49a2f2b08f1eb4145d62147222ad4a5319fd2d234756e29717296f5445076482be8aad4151d4c887098bd6b6b72651187c2c7ca0a918f956a56415321fd17266162949525b130c52562685c3622ab011da7a457a64a4f0d043a9e8f5ec64f585a4649d1d3d53e8f84663a07f47c9f8bc3453e1b4da2af44ea028fc1429d538e9058684c93f0b40d191a253a3b23a689f1ed4f132a48bf0b47d3af522611e338bf3927dea82a3ea55b92306497a588f529529a7ce516272bd6893e13ef54cc2c2956e295564fc5d5a2570d48d1d01eb5f8ea724fd2d6e16f4b8ba8e13d1fc9f4fc875bbd64695c164a47c56d37a5a168bc3422ead15a858693f29d176291d2b64b1388892d2c1ed1ef928f0516e5895a5e99252e3f234ac08f22e7f1349cd15e8b98683ec9e0a20c9693b392b4c97a84fdea98a568f4cc2e0ed3 (by decide +kernel))
(br 87 
(chk 7 4 2 2 5 11 0x015b8ba228ea944953762be49dc1c8e86acb52547517231a2444f92467c9aa713d56e9b1f24764625ac5254d18391e1aa44d6e4fa2c9916ed14d8d1136b949c2c5163e8586aa0c9b4ae2607752a4b1326deaab (by decide +kernel))
(br 85 
(chk 8 4 3 2 5 14 0x005e92aad6aa0a912724459280a2e4588f45c3565a3e64a8888b2f55b134654ac50e647a1a3551f27291c4d8a20a89a3ad523d4e28481a1aa75ba4af50a298a9729411e975e94a95c2d059c91f4764a2dd4e08f315169294a22d4f1347e22b903794ed52b489c458a415729b12344daa4753134c1cd9a14ed58ec8c91a1c6ac4c89a6d5a04d89b5bc8d9a0ad4d9854b1f1f23554a66a9c6acac15a80a56a548daa4948d3350d24aad28d0f7c844a0d1926c5322c91a9e2285c4d8a1ab2b47c81a9d170915049b0de538ee4da95ab1342deac7 (by decide +kernel))
(br 91 
(chk 8 4 3 4 6 15 0x03da0e9347c33622a09ea4c84351f2fa18f94c63e8ea6c2948341c20cd71f48d4611d88cecf924a6a97a80a3a27c8d3687c4c4987aa1a8f0bf3f48d0f4d86f24c919329b2b4f583826e9691cfe270b06b20c94a6296c2dea5ea1a1ec41890b5662a52164ca46f556868c2c993e54253d2111f1148d31045ac61a247474348f82886d3c931fd455ec2d721312230d4890b45c83cc54aad083a955a344d57aa8486a3a8891d5162e51d1d92911afa9eb909497ad51170b4455a22c4767e4461a51d7b0b5ca3e262769494c8394a0c2c72a52f40e4a64a228bab44bd0782a22b908f1ae0ad18f83550554810e5ccfe97058694a8b9f26b086a0291c15175ca3a20f4b48dea1234767e7a9fc8f89a2d4ed3 (by decide +kernel))
(chk 9 4 3 3 6 21 0x039a9cd1020e6ef514b0734676a30875693e8e87aa3a3d89f9188ea76a2c8c874cab5aa4757a9b04e63ef9344f501bd8aad1eaa96a8ad649624057b1748c935183e51156a1d0f475234dc4c13e86a6e6628c3552651ac426e8f44d46ad26dea2830721e83b54bd0ad4394713629a30b0a56289b204a509fbd60a9f21d1145c4ae2f1306f20a9f21e5ea3a7689a1612b13ea722c877ac1414e6f91c1d111170b45c3791ea3c4d8aa96a90108b45d136a91f44e220e6899ec6f21ca383880b55074448bc4d4ec56482a66692a26538a3038a6e3e7b63c8c4852e44c41e7e97ccc7b2658f0b047d4ac537c5c25ec77a91d49d3b80a228ba7c9327a88a763da1a8ea461269dc7411f3b266722069f24d3b8ecad294bc1172f8ea9c3ec7c26617070fa4cc4c9994e89c8dea44c23f5d8ea5223e164ad2389bd47a98e0998592691bd52b0752b255a09b82c7cad14a0bead11ea312328e5aa5838d52950795a3f270f96284b53da0b14d19191e14625c4f10e8f96b14d1858a31460fe35a8c42e729762cb62e3e4ad26d1186c4c4da2647a3f1d5e9194352558b4c117076984148583a4c83a2686a8c28a852561a41e0ad38593623e91a8c42d169b24c48d4185a0a37c1c4bc43a4f2383828e4f0713f4be670d46451d3c2948796c4c89c76161461fc8f45c1c4590f1326d1f8881de73131471f4be2ed325689a9d7ab9 (by decide +kernel))))))))
(br 105 (br 131 (br 122 
(chk 9 4 3 3 6 20 0x014e5f91e2bc8f4cc8b29cbf94b54ad859afd1392a42484b3539134fd165ac8b2ec172a5a09aa4e95251d3989c94a3ca52713a93c841ee8e9ec7c2ccde5391a24485235a24cc6d0d82adc5791b9f89b2a4a14fe064b58e15e9fa7aa127e9b29e425f93f2fc8f0bb68a7e9cc4c809769cc850d2669f899932bb54da2324852761a146b92ee731b14e4e94a2b30d5ec2a4d1ad9255384d94b5b63d7e7e1166f14e8694b5f2649d479453448f31d0d57cae0ac3121529474e448a4286a7253d2d6e2277b31d0d2559215224ca54b8935791e5c94ec395861937250619529b255921ad5ac708730cb792c0c504bf2dd5b2124a9e932145bc94325485872b6acbc47cbb6896686853a8a579172b2ed3961837c852b2bca72ec95a025d8bb5392b57b0c116ad286424954129d1f59addaa1f492abc1fd0e9792b03056add4e99843a66a726d870d4ad9323186648fa4c95a2528744d05a790544889ab49792f23d13948fac90a51ed5a499521f5933327ec36392948c7d324524872454a4a53a56893d253f64d04b0a9e274ad5b992995982167e9925e5f9472925a9994691a5f050ea41a0aa509120d01a6841d545d94a0a2628f91e41a64a311394a851a21d052a451c7f8290f2d2529c8d6752344169a0ff3f51e5a8352adda227f332bc5992a25a49a552fa0a66c91424ca5225a94cfcaf2760a0afa6b442369aa92e65ec39582be565d90651b0c951865692a59b261b0b (by decide +kernel))
(br 92 (br 136 
(chk 7 3 3 2 5 12 0x0a521a639667b2150b2c2b6a0a8aa7a21a9cc2d2b056c353923e8a91a2e668baf40e69cc34b323c8295a2b64b13458a0d1616b717624f4d21656514be2450b51caca1b2b14e3daee5e1230d40c81aed2b4788aaf43ea1a47cad7ec3 (by decide +kernel))
(chk 9 3 2 2 5 18 0x13351cbb14e9fc6c8a9fa86cac4eafc598a5d1c934ce5a15b454c54f8a9234ce1a45421abf2ce8a9894597d35419585b90f4f14b318daf42661874591c341fe472d13186a421a2951d65a53c872fc93a290d25a86a8d876503c91ead2bc95a7251a5a752ce8a27291a570d53d2f4289723caf62d340ba599ec934a91f1fd652cd23a289ca4d2362d04236ca53cfa4a8a7953673a89892c504f646adc5348f1f4729356a57155e8488fe459464a9f51f2cca783aa14a6a46348eabda288b90e3dd652b0d045e1a5e90e85a28a2a5b594abf42ec75a6a820de49c5c468ea3e8db4d5055b155881fc8f1bc92428ea9595a5dc5420e9aa0a6232a5f23d5a9588322f394fd2b05f63ab51f96af4569172cc87a497a4abf54b0b14748a5621a5987f43a2d1b8b848906478f7478588597c85a5c87202a3a5ea2a7a9cabcb392eb3091a7a5e338fe8b14599a6d2b918914e4868fb2b23c9b0d185c9d2610d51a56bd2348312f86a6c0f66f80922419334d84189d42cfe564ac9126e5e9712b3e92b86afc868ea10a934d88da56bd4ea3c2a58a2153a4ad014691b47a9c54aed8618e8691692a2e59c8c93a4a538639f4b3117174948d8f6af91ce4496462cc59c8d1f4350b2b15ebb0fa12e6f1ed258f845a156653d1c3e87b4ae1a24485cac6793a4d6256cb346c8f0853e91e59a668fcac5ea56539662f51e42e3e830c3639d4bb528a92745f8fe49a2c5e98e688a9274bd858528eb1345a4a04d47525398da3c11a4ecb522504a0a669fd3d45808a52752792a7a41c7c25d7a47d2727f014853a4953952accb3a4257d2fa79339388ba9785acc356f05 (by decide +kernel)))
(br 97 (br 95 
(chk 8 4 2 3 6 17 0x02247313f4cd3785c345ee0b530a18196349d2d7c846da27c97b5582a1a1522ecfc8b13345ca5191551667e45c361640cf92f481c36220a13168a98c2d258ba44252c56881c48537a74995385d24c99509293e4994588558842b1499548d54a46ac55024a51515e4793649b14accc57a3e50510b29d6229e0a858685494ec511693c94bdaf447a670d88cac23688a526745d2d222911d58a5dc0ea694ebe44298b177e849656a74b48ba5a810ea509328b6a84746c7ea2a4665a75047ded8b2b28a949a29ea0c95907315ed1c1532b22d7a09196b1449d529d4f49096593af54582a0631492a744cbf4ac91598af62f01 (by decide +kernel))
(chk 9 4 4 2 5 17 0x011e41a628d454a32bc22c854551e24c97041be60a3aa4482a2a415453ba6449d2b85a368f57af4358fa86aa4a1246aaa32988aa946bd86a52968adbe50d92a7420cfa4b8de478c724caf23d1728e2a1ac5f2aa9590a8326628d27236168da3e0aa505f2443b86f1de161dd16710ee7b10e3da6d523e5174bd761fa5f1bc13f2b9ee261ee0a97a6d4a17a3bc2c909054461a7ca6d464bc38a1c1dd2f218d6242389dd775b091decf697a7ea3859234875da2f1325e359214353728cee1463bcdc2cd1e2e1765f1ae7f0b0eea9a7e486527ca0a8b90b4deb293a2649c6c468de11280a4cd624297245051ac893ba272b578a52ec4e55f2b1425190a3794a28e0ad1236494294df473a99220aa52eeaf9589b5dbe425e409272b53d5e285770d12f4454a5dc0d1ec506491e9d535f213643a425188864c44519364291e43976f99e94a5ad1a0c92858af92352f1329992f2c6568dc5c8ba5e47a95fa12136d353d1024991e44d0a43be491a568dc5c242af8bc05aa4bc2c63697a57174462a2648d31c47892a72c94e8e21f52b244935491ac52242428d3591e29a8d6288d52b460a12121c8f28c85246224f4a3215f22ed2f4ae2e1927123c4ace247a729182b161aa7 (by decide +kernel)))
(br 77 
(chk 7 5 2 3 5 13 0x013f40d925697f134c44bcfa2b44ab5462be58e8989950525243135784965680b544acc50b0d14fd4055ed5a0a66bd37c8c326622c4a55393113f2ed670fe26c597a1c07d264e6d543486c16562f4bf17e5d97a48656d598a6693 (by decide +kernel))
(br 152 
(chk 8 3 3 3 6 17 0x097c3497b552b17a18b21ed65baf4c98693215b9d5352d6ac2c42c6b5e8b76a99259c8c1235f34427522bf7c85dbf4c54e4c92f65db552b9788d2b51517e10f6b4c96ed5068d952f1aa68a456e455914e565a3af448a572909996b261634541494c9918bf17e53a44872ec4695ab71752b2c557d455e96e57dab2d1aa2b577258bc4c255215381ac9585a463dab4246ad29cde49cad8e10b45d8ead20d66438b31fa9290ec520df20de3ea5c40c954ba4a4991ead0de8b8733f91e43acc09556c55258b88dc96467ca9d9222e9544cad32a0fc9943a9d7625a7e90b48acc8aa2e9086d18f2f143216aab481aed6e42cf945d2b12295b1c1be2e07f1ecbb28cae4997e16ad2468ba1637a1c85a0cd12168b82fc2d5ab711f4195ab30bbcb61623ea7c2c8b51a3d7aa5 (by decide +kernel))
(br 147 
(chk 8 4 3 2 6 17 0x053c6d3356c1671b9c992f914e344bf47cb31ed22578d152c1456c999294e2fea7111052a6d53e696314f9284f621abd15e5497a2f49549a06d55687b20a9ecce7252d5340cad64cbc1f566132b35085ece499a2a59b252d62853d3299d549f933a4d346397a599320c72cd335552495578bd2a437accfb15149a0cb55a27e90a8b050a2cfe832d8082be7e59ace5b93f52af416752cb5015556e16e49d952d2957b0517a5f8af08323d4a49add5b15688871494e5626496f3305b9c4ad4e4915eb461b0b0a2a5a9ea5cb3a82af6aa1a2f48ca7a968a599a829721ca587731cfaaf6284e5f25baf44065a99a9b055150d2b5a21aaad4041a2f953cd585a9664abd6616f5b18a2b61b1b53c8c4168268a3e5046897b3f5351e141c3e3c4c9a26f579771bd7f2b (by decide +kernel))
(br 137 
(chk 9 3 3 3 6 17 0x0a79474594ead285254cc5e892a457e68be44943da45664cc99a7e59a457e5794a0bbc5a64a949459a4a99a44af295a30517e24aa5569414cd052669fc968f1117a6285fa2c494d13dd6e8e0f6bd346721033daf440d16d55693f5acad40cb721ca7648d51ec177bdace87295f29fb1438ab438adcd15da572f08cac490adc3eaf6664c87eccd424b50105b9933f4ae034153d1929ea0ca5661927d2dca514546555295162fc8f4bc573eaf46a9494ad4a57ca46a9214ac6a97a7d0b78a97aa550511246aa99568bd07d23c8b5ed054f045af6aa22e52f90bd5fa9e4b55f211296497a4fcbf99cad8a122a321c518f694a56af22a968912bd2982adc2f65a82a95a30b0a3a23199b8b0afe66978a3c65492865295851d334597697b5495a5f397e8bd324b71392c458ace92ad055e17392ed2b5eb444ad7a5bafca10afa48ad2ed2b5997e056a26e34958542d510b9c976958af6a93f53c51abd92c59685294695a8e43acc9ca665fc04226669596696b449993f5054f969799cb160a1414e54e5b95ec92a257d3f5ae8e2df475ee728b0c56496212d4a5baec18d62314c72ed4a314ad2552f64cae4b1715aa4a562563e6b62c2f9b2993397e84a9ab49064d051711637b5692ad2566a92b64a02c5095abd175eb465a202b30a492f5da56bd2965ad125245e72c5828b32c4b7141a5d1c589aa5396ebb282525aaad15aa498e1a566c906295aa52c4df2b928a79aa64acc3e8bd578de52cbb4e58af90af6a9453258b211aa58cae7b23 (by decide +kernel))
(chk 8 4 2 2 5 15 0x00ad2641165a4caec8d6a92d4551f4e40e241dbe5a4995abb5ec5c17f494dc5dab5115e88b926bb6acbc52a1a253250fa1f499979cdaa4850d828990c5318379ced652a8ed518a8691a4e50d49a92bd8bcac14e639bdaa5e84ad7a52932296a0a2ebd569226f358a489992b557641456d7ad15042b6b6991f2a49a286c94f6525250b7b44688fa4ca7ab35eaeca743c8c6293f4bc5295a4891a4197e2fcc51ad0143c5daa4345197e2fd06358bf4bcf64e517499f57a14faaa02d52f5330b1174a8f64c8d5928871ed4286ac445d374bc48933235e86aa1b1713286c441ae2f2306b24c831de2e5e8a94053286c2d5ab7 (by decide +kernel)))))))))
(br 139 
(chk 9 3 2 2 5 19 0x05b9fc41551538a78c87eb0e0297d3c30cbd8092753e322b662bf0a54c56e9788093f258dcdc276418d667a792e1394ddfa56d3d4e98a7e1fd37494bb11d355665da625064b3f5b82657656a9cb79788e898a2ca15b9fca70b16a95abb5fc4c19d5615ac51357ec154e2953e2acbd5c844daabb5f88ea0a98b4482ae4bf5b93197c7c9c9aa28d6e0b9a6c85371729fcd414d51a852f1d04ca4e9130daa9acc57e1454d63a82a442f66eb911d514d59babd6627cb108eae68ab7101476363f50127c83475462f53120aa2c756e245451155cac48dc74af27d5abf01cd6f4f28c2c54628ab75ec74fd48823b4f5e93ab75c8ab5689aa3a648bd1be9ea30a364ab55eb386852adcd50a2c369e2c5354f92126e80b555eb30b9172ada284051d4c69ac32bdaabf0ad2dcd5b19772f8c82bcb382bf457b54bf1195693e4c9ab2f95898b54569aa3142fbf48726480b56af3f28c489056894a1563fda4b4bf5725691d0d18ea9459c14a109121d665094afd3567eb70b9284952aeae3391a528d105753d7ab325a8e9faa55185e546d128532264bd06b64cfd5a12eb92b4a55b8873e53f0ef016aabca2a5a98898d1d374b47cd2d4953ed60ad9fcb5474aca3ab3337eafc25abd3f6ea828ac8a34fd5e6b6292b2b5315c8bb28c98ab4b75fcbe260b3abcfca3052caea3aa6a319328cdf775986b344b320e7eaf08ea8d5e02b50659abeae52bf67e9f0d12cca59fadc6a8fd5bafc31cb7295394d67eb911d516725fcc498cbe3f0b (by decide +kernel))
(br 143 
(chk 8 4 3 2 6 15 0x17f14782a9c5f94a295ea2a6a72fe3a9f04a626f54049fc95aa13da5acc3f5a24fd734782adc2ed6e958f64dcbc16e9997a03310958094b19d2f538688c57ea9e0a6a8b312582aacbb5bc8c23abd9ca764ecb13791d414fd3d53e27e5e46d2f3f5314757e1472d3d46f0bf51a46989eb2f082abcfb1b1037a9038eadd11a08aebf458c44b74bc4883b93a4492b5d5796e243451b4a927cbd2555a16e89bf51b504af5fc04a50755694229eb35f88f20d452a45fa0aa0c0d6ef54c8255fa5290d4753510593a771b11324a6efd4bd7aaf0bd4a451c76aa30251a8297a528d7a8bd234fd4be0a25a94bd4a497227e5f05282ad4754ab713b49d3127c598f64fbf52f5eafda30b (by decide +kernel))
(br 133 (br 151 
(chk 8 3 2 2 7 16 0x01155b89ab0e1ad11925695d40d0d1a246a1c6b5bbd488a6a3d68eb92665782b572bd4a535a7a6230daa41511232172bda6a7e7e93f889f29109f51d8ca687d5ea6e57a22ad2ee1a22a99415292524c89127cfd6883b81a1ab712e25d8e98b55eabf0c722daa949322bc8f045add1f3b4a4995682f6664586f56b1d8a08f519d4ad15a7e899a834915596aa67e2229dab61a22d7ab7282af5c84fc6b5687aa84bd2b53143672a3adcc768899a833f31c9fc342f5169f932f90f94555baea922c4b766c5eaeb5b9fa63470992c549639412c42eaf67e4461aad10d3e562bb5fc4c1f4d5565165785ea7d412bcb90b950b0cd12651e24d112c4d55145e97615a45b550d3792f1327c52513414fd4b8aeaf7155166e4de1ac30de61ae57f2b (by decide +kernel))
(chk 9 4 2 4 5 18 0x01a3014344e61a4cd3c4d6b21a34b324c3869ea58cdc404c36a96288cac90a2a869212b6828884ae5ab32f4952853261886a8da3130c35c8a5af4a56895a5889cc14ad3544754927d462b73f14d5167f4f82bd428d7a56c35662e4b33d486b4626b70b9053519f6664593229488ae5863e451d0eb7264953f4ad688354fa7511e45a649caac6a94a9d96e55a52273414cc16e8f45a6f3b4a4ab56bd44fd2e4493f4151d4854a4fc52b0e227eae455cbe0ded52f51e1d4bd578999173f55b144754a4351d518a54355a4c84c92a56cfdfad1898ad56c7b434bfa2686a3c3444654d48a94ad5b894d04954050d6496244d0121daa44e2206aa1e2648856b555f014ccfca094a2b5a24c8c52446ac0458c350f37598abc9c458de3551d3f511559863444b51135626c324eae55c992bed73f1fa12a82cfc998f5264a9244a59fb54b9378b961a228f20a9f95b1c44e5a94a624fa56101aed6d2b464b0a67136a901464d104bc7486c551668ae4c32528e94b8695af513214f4c61ab9262515415ba564c68f135e93e3445ba6a4993ebd8e913565414d51d58a52fd02757ac34ed318c85967f2d2cb310c3aa932f92c3154a6264a499b1c997a859d3e3ad59b894a0ad140d31132ad5244749f6197a7a95b0d11340489d3c894c913474f5536662f50361b564e27f1d4b4c3525310ada667e81a922cdaa9abd44c69f0d2322cc5693f154c57aa08c3555f24cdaa465319a85896e5e95b0d8e93f4c84567e99042a2a758e87f26b314b5154cb0cd57acde3656c1ed7a5896ead1335e9374fc8961b149991d5148eb0e6f19044c874baf4b79983ecdc2264f5547424d1f2b61c3622bf (by decide +kernel)))
(chk 8 5 3 3 6 15 0x027d4f11d95a3c7b2de24b3b30e224f9f20fe53d5e47370b98ea227c90d0935449f95bd5362564ac53656f54363ac3324ad444f9539694c498cac4da1cf989cbc57c9f61e762ad6f29c9ea7737252888f503705a38ab53c4e4e3d4d11a26187f3d51e2446722cc92b54e20a9121d771397adc4bc9f5e89dc9d3727f2f44daa4345dc4e221332723d1d4a4d504fa748f889326aa241d65e6a8d51fc96444d54d8436572f45a5c25dea8997b31619372f44ecbdaa92b61a3b1327df212e59c45313e4f511bb984fd319d9f27f29d1b89cbc4dd4e499674367689c9d6ebf (by decide +kernel))))))
(br 131 
(chk 8 4 2 2 5 17 0x00a34d8a693294946ad16eb36685bacd339dc9419b252dd670d11e5f93250a1e5b8de485132569dc9427c9392a42bb0bb2664a2f4994996e9b979191362569d9372559b352791b541552965ea6aa69dcc42b683297e8bb4a539a28d52b64214f7514ea493f45918649267e93215a995ba6c3cc4c49cf65da464993e29f2324c8f5b49f9da964af91233149f16356966b7166939295119a529134dab4b34c89792691c94bd0bd66c354e435731104bcbd3643d667c85364a59b24d52f64686a22c314f51926146c97a87e9aa7ad45259d8b19519db34b912549c4c9d93350cb329d92f50d74f5d8689ad8717 (by decide +kernel))
(br 145 
(chk 8 4 3 2 5 14 0x0b74946484ccc47d4ae4a47c9b6aa4e1f49949c9097b2f8eab425f1d49d4a2b59a3f4cd6197a24a93b24fd4a946a71395292a3264a9a8a0ab2cd6aa4e335278e85f51acc0f255c949528d921273cb24a353851af52530cb75c83d8f2c92c4a324ab730d670d0f92e451a0e3e20a7cc946a9467d4d8f935426d6e3d9e5661ec5ecbca353882a9d2535656c5098852cf70f92b0cf9a789dd3e6e1ed379593147545058e97317ca83251f3398f93747c4dd86a723a82cae5ed1 (by decide +kernel))
(br 124 
(chk 7 4 2 2 4 13 0x098bf4a50ad52c7494a6a2f4ab2dd3598a7293b142f65e5091d5688ea763e942fd1768ecbd3916e97a942963aad688fd20cad18c4494e68a4c8791e9b1fa9ca224e55aab20a87a5e478d14dadd8b1309b24e867e8c9ba81e4870f3135ba4ead30c5588ec152fb1a95a247d2f29c5691f4dd364991ea51f493a7d8b25 (by decide +kernel))
(br 152 
(chk 7 4 2 2 7 14 0x0ad47c0973da6d5a2a2a1ab5ea5fa272f1667aa3eb708f899360794baed4b24a9b068a654e5ccac4dc4e5e59b0c9796e5e850d5a37d44bf99826d7e51af51d13659a6f0d4c8f54351d68868972fd2324797b3729a52d277eacd870b25e5e96e2dd660ad2cc8f6160268a963a62897a3ead29c97a3eb77a9013d66a2cca7202bf44c51a265baed3b9292528cb31673744d8717 (by decide +kernel))
(br 166 
(chk 8 4 2 3 5 17 0x020a7e96256c2e56286838e9434ae4a4754ef54344ad8666a67012768587a98a619a35195888b14b3bd4d1a19435bc1eaa7b5d1e9f270ab20d2724cbb21e1e33443e16f51aa5ea3a51c051e4054e6884e54f01166f503d501b5aacce47d8e9f1711d80a4a0f685ab41f4b74dbd480a170d3468626c4d8c3495055496256bd492b142654a7e952d1958568ad7a83ca5d4b61caca592743414a1c5d4f2f21a808999f5ea53a4a13f1d216899781cdea5ed0d4f8b8b3a4c1faaca74ad0b0bd324a7a1a5685d464ebf1625b8bd2dd8a276f52257e52d1149d4e68919444225ea79295460f594a1a8cc2d114d8d122e82a5694a224a525446a2cd13b8ca1b2759845c43e1682a6ca7a8bd419b0ba8acc405194952ba8b4488c358737 (by decide +kernel))
(chk 9 4 3 2 5 16 0x0b72028c97e2a5458eb544d98b11226516032f3f43f4d52652643d5612f50bd58618a06f33ac5ea93092cad195cb0d1e1f41f499858ad8ec044ad3785a3a8288296e4ce173725f43bbbd5362ac49c3c8e88bc95ea94880ab59262a0a88d442ead53396e9783b96e97bd55a147054457224a44aacbb6284e5252652950a8662cbd37778988f42cbb936097ca5376699d5192c144960b1d6890f4bd770ab568d14c8c347c5c479fb050bd62c454e8fa94404996a89923e265aa354a9a3c751122286c155629e9ca870f465254dd119d8499ab4313544daa8cd3c4c95a9c94b1f11e325261e4d74b0a8a6afd50dea2fe3292cec0ded507f92a3a37ab5ea1932549d292a31d4e6262d34380a321ab435063eab8b94728e88d0cb18f659e772727737087aae86277699bc5c24a4cd8e3a24ad1828a093248aae2f1f5b9194ec232bfa1c5c9dcad0d1514a59a9dcdc4e602a4a6e869a3271358b9a25059a2b49ac063a4ca4f1f858afc151d42d47444a791f17095c06c727066c164a45daa9aa233710b476a288c3586b3 (by decide +kernel)))))))))))))))

end OMA.W315RedEndpoint120H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1.H1 :=
  OMA.W315RedEndpoint120H1.closed_to_H1
    OMA.W315RedEndpoint120H1.init_r_bits
    OMA.W315RedEndpoint120H1.init_b_bits
    OMA.W315RedEndpoint120H1.main_closed
