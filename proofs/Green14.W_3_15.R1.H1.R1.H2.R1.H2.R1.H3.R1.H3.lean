import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`.  We add a red cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied from the merged proof of the
sibling step `Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert; the bridge lemma is
generalized to an arbitrary first red cell `p`, and the certificates below are new.
-/

namespace OMA.W315FirstRed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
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
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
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
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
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
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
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
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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
def force15 (M d b : Nat) : Nat :=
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
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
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
def two15At (M u b d : Nat) : Nat :=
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
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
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
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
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
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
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
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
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
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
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
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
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
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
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
lemma tiles_one_shl218_lt (n : Nat) :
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
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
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
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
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
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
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
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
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
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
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
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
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

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR114 : Nat := 0x2000000000000000000000000041000000000000000000000000000
def rootB114 : Nat := 0x3e820000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 108 ∨ x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 < x.val ∧ x.val < 114) ∨ x.val ∈ ([101, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 95
(br 117
(br 91
(br 131
(br 118
(k 9 16 0x1febd14ec123a1c4a788a7423d520f3112825113709f39d56622c2631ce511e418ce64fd5622714ec9423d6a1f4428732ccfa8f5496130654d4e714ec6445516455258188abfc8f274c62a697a561c4a798c4443a6e388874dc8f50692077371c663151419b83ba9c64aa95347a6325398a2c444c5419bc549bc644f91e1c53b2559ab45a89686395a669ba4a9b478a094f1907131c741fd663dcc7254e86328dfe03ad24fa2aab0cde121c4599034cd4331aa73729e63150714dcc64de6218249d4b4298c75a4c749993e599371c4a7a9c6443856cc72fa68e74dd459d93ba9c94e6a106923492d4ca25a87329c929a55a07393e799294e9d14ead0fa11aa72caa6222627923a98a341ae6e2f94ead10e469314753a4c5615654942995621f49ba3413e53d2e6226c9fa4a158249c43ccc40e4e9997c81a562b285305361fd6737095a148739846cc546a72b243a3aa6a772550c34263539288ad4d2e4544e953a6d044fa5699c151e1b4ad2a4973d8975184953a8f4d90d4b487a5a1cd03a0c941e47da086d58c549dc6516b9)
(br 130
(k 8 16 0x2428b10a48502486d67326e47676a327e23656d308d236bd28a48a760227ea310ab30f651a9d424ad2d4652725aa2a6e3794f1d7493729c9d1522053ae91d242a84fa0f6378c6851747492242af4194634591b4852737a742e9d234cde429f5734113f3d8712a5161176b39ce60e78ea5f454b454c6d3f51874cbd271454591f2b69ad41723ea74c621a404e9465454351a3e972a90b9434a69121a5ca14f6123154d88522286a32a911a3e97a588bd5cc5516304b52c486aa442a8aa11163e93d5350ab92566f2929e89d809d22149d5cd64e733)
(k 9 14 0x50d344091e3153a632f426e85304c65e9f48c9371c58b090e26281cd8a815093a28ca11029f2767627d7b2524e848518e6c53a642284c52b62a45499c849dc242e4ad908b91a639ab62b41589334545553d1df4d5091562c25924244c66629a6b10227cfa6384c5453a67215e856cc67d2d4274a131c24a78ebfc172389cc13a735cc84468632cd5b150a722cb39dc3562464909f414315464e7330735093d38c2427ca12767725648730a78ca9229e622d0fa62942286129298c3e942628c1146819c56a929d63a0a3a589f42c84409337fc544298b1d2662749b818712e47d51848a7567255eb9c588754756a3e91928299c051a11653ac499a128d568a9af44f93651aa67d092d4cfb1917b011624cca0d4d7ae94083a4eab51d256a9b332123a56a710ad9992d5ac043e95b25478999c4a1946ef29c4cce25388494e7334eaaad2824b56a2b4bd99c04a090929e865194d4b4bd99ba5fe51495c0428cbe7d1a68191939a9c4ba4e22e0623a4068b2f4aca2cc52739ad41a4aa98d5a0e73b0f23898dd3092765e8e94069b3325e16639d2d03259032f4aa9663ed1ce7318732cc3e8739787318d3f619d8b32967315a16a6938d34bda9c953a4cc458e64aca5ceef20f34b4fe66a7133a3aa613f4b9dc961b11)))
(br 119
(k 9 14 0x3d445c7455a3b2503ea6e4a22c45937338ec0c2458a4652550c24435621ea2f4fa8cc0c549821373358c347a9313ea1b09948999525aa4224b234cd4258c34434a18dc244b93a4690a50d25489622ad43038eb3c4cc98ad57a28c5be6673909232672986933266bd2672905098a914c47d468ad58d062a2f49ea42c9236485934d22a8d91599d042c4bd175720e28d2458a1634386ca61240c9b1928516a538a7a4a849ba670d10938a9a1f4a742b14a094e848a999ba63aff1d2465415692386896a8a989c56a46d2b538164e743256e9848b109b3c902b513e26ca76096a7d24695a5e538a6cad2f0d258cc56a59495ba6124bd5313e97c0e4a9d13a4b88b58ab49584bcadd2808b511b514e627dfe7d9892313e4dc0e4abd2087d12b4c56a4ae8228f0f929cc11a4890f4eba4849d286a4a7d1224251aad39d0c98855a449b2764a26d6b2307113a5ea9ca19f4e648c8ca4a98a1b3f26274cac958c67d4dc0c4bd094890346cfab32b941274ff1032a70f4e9533ec941f6a6a2c64919434ae127fba413f4ec94b591c363b11)
(br 128
(k 9 14 0x85ada571b2b698c548da4699a57091099ba362769f03890b318dd4c46d4e5a94984d942ab3b4dd2b53a66236134d7f90912242a5e918ada46832573af416b2f186968a70794eb0e574d8792b0df2f08162c962a055a2ce659ab4a282829b9466273a69372a52792a74534ada0a345a891a0834a749192af636f92565364646495c3d27146698509bd671ba082764e2748d95b4d4e4ad274bc23da71b48d6a21a7525a86a4495a3443e564dd2b8d8b924e9197a75861524e98c4e9aca69cc4e89d4794509f399525546922431424893a0e44fe37415496445846aa446a8439a7491959bc91a2a9b027dff154869a0e6b99787fa5e8b09146cdd2b8d92b86a166705056cc646274ad958b3c8d2f4acbd2b6820ea9d029c8ca9c3e8e9faf45792881cfc9faa71b4ec4e9555e8afa75a681c9c5e90d819a72b538a3a8a48d2f49c862574d2ca758610e468814ed144beb24be8a9890c308e21cd033ca6d6a2f4ad2a49d13a5909fa34bd5490d23d5a2c2f728b274e9ac5a8b529aa9468ab27c9b0ab9fa457a2448f22c45a155a10af728b274ed6c4697a234bd54839a1a855693622cc31ce734ecae6711)
(br 116
(k 9 13 0x2a42361a84ac40a19294f1d8784a64b0f7b85092513b375e94906b1c4e73758c8e12cf13a0e69d92839d0c4e95aab8782ba66710755a8574cd3a15d335ec949487393a9e062671909b9997c5aa662d499a7662276327128613a7330e4e1568d2328199a9c23d6a1029b5e899a6c598e74b4ec95ef11133a2a52a49095c8c34cc5454513b4d2695112f453eaab099b8618a758ca41b5631527719267231411525cb0c5c9424ec24fe99cbe064ad2f12258d24a1c7497a521f5721051d2e47d9bd040e27d94a1a1ce6eb50399c4b9a1a564766f090e669a52a7878478e66189d99d15290b1398735a8b161d6c3e96a5ae66598b112246aa587371862529127666b910d6998627c40a743e8c336a3a9139a9e4f050f756cfa539032834318699c8e0a48c30e4e91a5626e67050fa6196a1866d2347d5387d30d73298685a98699933a18b530d33959c498941116b5a19864ae675b09123529a1a62a7888f756c1cd524dccc1cd3a0e29b5e8735894126ea0ccd528b0a09d48d5487ba5d62c32669ba9e3a4bd234cc1c4b991a3b431338ecdc5ea0a88a6667cae12ff)
(br 122
(k 8 11 0x4dc9bd04a4a6ec34940da2851b4d9bc2492937848b52925366f095890d424a1c0e52cf26e43c94c0e8240e4a40c91304b1206a708b2361e12938d0e06b51224c53a5084c4d29d192912860725678a90ea819c4a095213b0f40cc640e5281103389434bd0a2349b8e29729e9ab161c7424b239b925978a09a6a711f2593856a4b3702ad4d39dbd159bc6e1216645447a8325a1cbd2724629a92a849b50e2b37818a4c6ca99568dd6c5a855a46924244eb0ce34319e2ad5a2d58211e5d142468a74255a29d8a7313146902b5a6cde1ef9)
(br 134
(k 9 15 0x50d366f09039a06a72468dc2676e7098a9c5cb0c5cc2686ff07d4e8595a881a9cc1468a74256240cc317229e07090f7488b927503257393726e4ad4e1a4c35cd34618b530cb13066e2444891a45ac484a054e4cc3c9630930d73437fca460a9a53586102ff998912848496a61ac692244b119ea11434d1822869aff9b88518b4d051d0d0a3fe9aa1050a06e73fe8625661964a1a6a04235862359eb1538792d4a906932a44194b5a8a04c119e7b95140a864b1d26e40e562164e4de524845697251304429033cac493a56a1a692724e94b04b11ce7b894a15fe5f129818a118258d25510a1478bf31183297fcdc08b56cc4a20a285608790ca852768d58839a148d50a9c262795894d5087d60ae68609bc0ccb31103989e4428f2ad2a4b909b27d0ac1296738e79d9515663aa192bb48d8ed30e5610b219986189d99a442868599a84368ea1033ac769a4749142ac6922c43b54258c8461c6c58aa22d4ed50d341daa146962c19b84ee9b274cc30e364751ba6cdc819a629a9161cac16a59409031cc2caa522214916088d12265588476324ce428550d0d4e17448686a69d44a521ba9f440d43538a1a44a1ac5862c666855cc1427ca9999270755a95ae714b99bde4a277270a29e53f7bccc2b8e73fe3a4644fcb30599d0c999fe26c40a4e7381cad4f11)
(k 9 13 0x9da5e4dc9d91b244de7655864a4464a859f1d0ab274b99d9372e65eed07d4ec92c8d920fa46b3c2569d928999f4a7a1b9e521ce678ab53d0c0e29d1824a522c5285ce1f48f2859f258e88d11d5a98653a74b693333e4a13681539f499ab623030b992a3a4965223aa910247ad49d14648e4a2048f2c29d9f9f4af8aba98ed4956691a66ad88bdc3b50a36840a9d8221552145469cc35909a1a044be3a8f5a853a7ce7222c326e1cd0373a5f09151a1c74818a730d094cc8d39a453a246ab073a74e22d4be39c8d4766e2ac8110a7353d0c5853a9bcbc4fd0a0de53a44da1ce712153a29c9bc251b1b5092f4dca1a222d6c2810715a9528f0a32d488902a9b689bd2450cfe7b1b091388a11450a206c20c34ce7f5b0c34ce7ea788a74fa091cfe661ac8f2ea1423c9f39c99cbce223cba42a742eac2428c339c214d72f3de92244852566f999f57305)))))))
(br 136
(br 85
(k 9 15 0x4a93b03099d6dfe0879da66ff186f74187fa068d53868a130f0be4189d20ceeff131878bd235fea7a1850d7b0f40c26d7a5f552f792ba4274ed938c329c50d4f0f1a253c9c0d2ad23e6634456a9e86e781859c9c5685490ae74a9360b274a75073312a92c8c504c38d9313042e91a4c4d2ad15a549928f3a6664c448a3cb393d6def19186538a7a3a06125429470373820d5a4e91a1ec8f4d92514d53337b9331ce53d0dfe07f215624eb0c9090e2b53aed344215864c5da95186275cf25133298850aa48ab49d41885304ad10a9da1a9e4f0d098bde468d91b39c8da4a6188b4fe66f7ad8a940ca9931a5c3c2a5ef332324c55323b38ad1825e95a2f4b211b3311ad130d1e494a7344c386a1c5395a9d18668ace4f010ad254a71de8e49457d2a9093a4350343bb4d12062c48d86a9e4e11a76a5449ddaad09d8089d3b52a275a24712556895232929a29da18952b481a1e62599744c6964268623c81d0e661662a6973120733ab8ed3464e4144e95b092ce8e89081a9eaea383fbb4d193c35ce4c50d21a3e4e730c94516aeaf846a14ada3a2ca727e5983dd2e1a26e62ed7bc4c568bd3d815d1d91d1d270e95ebdca655c44cef4719256bdd16143879252b627478489527449e86ff6891315b0308e9cc488e727a1bfc809255688d9cd0374af54eef)
(br 97
(k 9 14 0x274a6a53031622353a29a7b54bfc5487b9c53a234849469d53846d154d49d2b1f05d3b52a40c40bdd3b2513a9494623ab52569d4789d15246d6a4eb3c5a8a93e8a1bb52a50d1a4eca5ee24e7308d5aa3c4a922a292717d42cfcfa9d82c64549279685d2056a10ea6aa4a30875aa3d1a4bd1f21e978978f82ecce4e8f4e91b071979312463ea35ec040d34e95253cfca68d80be8d53a740c697418634a94eb114b465ee49d3382aa68612eb512e20a8d538959fd4310ebec9d2ab123e9388d07f97d1a590ba2a87f9ee5f2c8d295a692747d0ea93d8b527499c7cff044a344ba056a2fa8358c9d1e51c29e073f27f1f51c347f8878690521c43a04fa127869ff4d21d1a3fc29e530d0a71c60a49cf7a690d47d0e8d588791132d4347b9fe2ea0a7d0ffada0247cf73fd068d5a9273dd1f23e12ef7a18f7a9a04819257bca447ce2519015495553c6c519432628f87d21686714f89884d126869f28c98a86a74696b28b0554bfd7ae9)
(br 103
(k 9 16 0x11340cd32a43c8ed5355226725569ec1f4405a6b53464e28669ad63e9f146133929f552534ed24a7d5aa043eb2468ac493881c9c56bde324be020bd7bc8c27e863dc9c80cbdde2b4939de7baf4b17489b069a7d5b018f90146468a33432262ceef9287b28e327d2031f1621ef4347d7ae940874a4a8fa26a92c4929163e9a2952022333350c4bc4cf62031f13f2769ad4748512c476a1269a8889144699a64aad47d140f74aad5a27488cad65a34434ad46881ed5251c64d298a55da07b38ad49991976aa4fa0f73dc9451962e95eca480a5a3a63a1a2a32d43de668eaa4fa14ef93bc9896b011364f94628d4ee95e854be44a91e438d31cd3eb51a677c247bccd5b1b286254a19f51d2c6621527d0975895223d6b1d6881ee664ce3aa90a73bcf6ad256998a717a8ba1ac5d22d49da8cd380bfc3dcea52df223c9fa06a3928b156858d548487b9d49f51cc44f87328c8e2067b95c9f474fb257792f14ee727c39ac492a3c47d2540a8da213ead09fb9e06a38c8a30b168d0d330b168a66162d1a1865929451473f13f438cbdc958b14d9df0925697a129994f0574a7403bce695214f6a7039a9d2a9f6087393e40a14a1a361a67e27cef39a06a34e84f8f6a70d2d109534bb4518874794323ca373898a148f1f53e28689a9ca1a26d13dd7c48e8a9d839a7686226d11463da9c53a26ed9f95c4287d3d8ed344eb1d1024386921ca1a7d0a5f51e10ea6c14f7335489f1ce4fa3c3aac28fa8c21d524b889ddd2a2a4862551d21c551a47d8f9ed6a4cc6939c92a6612a41ad45a91f33349da7b14393a460f74320e663b50a8fa7d5a26c9512b82a5a99a2c2867f26d0689b44254f62547512aa947ad42b4f2266a19cc7b4a8653bcd342a9d630d)
(br 115
(k 8 14 0xb31079fc0d2307fab49d8087d2b6333323e4fd068390713b0115a4ec666611e4e899c05fe50e1a6921aed3184ec650107d3b662d116b0d3adc44a93a848a1cb447cc60e0e6409274cd434ebdd038c93308b99ab48fa4e9d808a740d1b47d2786d7c3b64e1f43ea76664ce0249e1b050a93e883a3d292764a2542a5ee7d27632c91da20c8b23c83a1d5a11e43bb44263e8994583a75a250d290f33128a346868f08b31ab61ab120e22c5abe5091db290ad3b4b57ca3c4385f1d686212ff0ad849db45afc1e6215e0fa7b23d524e88f56ccc4395a4ea9c5693aed8c8831cc81a1c7fa060f7458397c4cd0395a265160e8b1624f9524e9d5a213ec12b46896a7108fccdfe262a2ad51e870a72d451b4533a2a760214e51ad418ebead48414f3f51a7444e6249d1f10645ab4919ee8a122832147b9fa1e1a8d)
(k 9 15 0x4c498b44e94347695a689d32f2620a1a6e8af79290924af73bdd246e022bc4cd0745aa477a0e80a8c74a029797af44697a458fa1ee8b1527d8c847a44a32a64ac904bd274c68b073bd5a20659a7707688a9ccdd2254a747c254a793a5b073bc769df238688d2748b09b3bd66549f44bd2a5787d5493b250549668f3e93b196492f0faef41c1edde2760f25236ad0a72d637012063bce62671b548b124f3324e77a0f5320f034e92510554ccc35c0cb39790947c5ac05253be46e95ea1c29c83568a7868819de83748971cc8368886bbe52434778835aba4419ded13a877ab495a6228a98ca439ced1ad10b6234e2e90ef34cb614546b46430d3d85151ad128a93a5ae947c3bc99aa681ba408e61166bad1468ef2553a0e6a726683a2d5b31103938833bd0334e7699c350e2347d0faef648831c4a70a728cfaef10653aaa77ab45aa664ccaa8a72d6635343898cccb531c04538a90715aa35064a5554d846ad5464ecb14cd0320e98d4d0e3dc3dd37331df09133988fa4c5091f51a97ad4c6e95ebfc4eda212d41cec5a8714e89d83c15d216a53a670586856a2c47e76a708f4693a26a7956ad5f21fe3fc9d779f44793b2511623d1b3ec659210e829314953a4c5254ccb30f72fa29274c498d7c9392792a634d416a70704a9d6a613a495313ad4e0e48d274ce0b19092cce0e41e4e41d1f49e8e47e470d768539cd071333892750d334194e4e8399fe7d77cc43e93b2509114e5acc4e22ab1f24f318d91f4cc5aa67317fc044164e779ee8f83ed0c5724e2b7417b943a39ce363bca922429d2526292c25de7914e459c53a1ef4303c9ce8681a9c3892747d0609baa9c662b50a59c4579882bdae867d0731f687097fba57a9f)))))
(br 116
(br 103
(k 9 13 0x4248a9493be1a135236ae8311b568872161a4ed24515a60976994e9a2b414d1a979acde12b10a930e022349b0a39bcd612bd0b187851a344648d40a744b93a4d91a7787f27430d339ba35eab186ca42864a53846aac5891a9d688c126e53a8487a4eb11335093358bbe1a11ac1266a126661ac50f7b8689228d26e91a849baf4afa6a435a6779353bc22d2ed39bac6131d1012030946846cb477839c6e6b09588c308d538a961c047794d26f3546c257a23446a74bd2c65227450952618a9123a4a85a2752624884794552252ab2a5a228d8250a345388d28e42bd186688c3344a7a9883106d130e5620d237792d12eabc8cabcdc4294e4b52f4345ac63aff23a4dc8ed0e1e4dc9d0fa1f52238927a8aa42190a4dcde4da8443a4e24e8da1e6eb19980bb719b92349ea226f1b49e02a926e548958539bbfd2eb161869c6c4ec645089758cac2468d50891a5d63378489f91913b439488d2f66a2c48d30e6f1b08d1d842b04b1236a1af4e620cd34088d204399069f4ec9d4f05)
(br 127
(k 9 13 0x46d211372191b53c2490850d4e8d8dcd46293a0f729d230d46ca42069d4d91b548a1a6f3329d1b0526611a4ed7485a1868d0d333b899a0dee234c5266770a945bde6e3bca1b1419e868d53c741b4759a87d21527829050c23890580a356a0c690a1248509a0a35291225c4a1a448fa6e8d518a6a528d53810a779ba35571d628a6a350d04dca28d989710eb4528e7ba6eaba0c7423602a0c1552c313a46855a74ef23e46eaa8da0829c87b7c6e6a213234b481a662e4a7a1825d873729d1a09b20d22298f73377ca61a16a711272eceb2d1234d9b448d3654a4e9d107999530d026cb49b94f2948895c6d3584a360a1ec8b15246a0c20c9ba0826d051610649ce7492bf41689d424e9b9be8250e121b48d53c146891677ca47b94e1cca99b88b29e8677aac1453ad0d2e25e4e1454b9d55212b4b9c4949573746b0e3ab126ea1ac2a8846885a4c6c99c8c21d3646ca56224f0f08577a4f1b05a98e3f351022057222c9734cb40a325d86638f9555963687cc60213e8328c46ce7530c6236a73994b51bec54c8d539274e91b296aac1d373314629e36c39087bcdc98d0c4e95e558673dd36286ab26ca945ccc2152958a4243e62a709713e519e48d908ab0be9b9474dc8d38a8ca70e2a998894a3562c38e94d544ef23ac514d1473546934519de4cd364853146dac9a8a72aca31659da1f316291d779e443e6248e021e44493530851a5ca28d9089aa8c9b2428d4098e12bd)
(k 8 15 0x47cb11194081952f270539ba3562f70c6558319568523e14e4bd7d4d2ae6e8d58840d151b112588974085194e812c51b375ec244b61e20e732ccd38d8a727453c364e16a84d6c8dbec8ac1d49103a09035aa13370973891b4748d9b6925c9ee5e51c96c1c2d4fb424e269cbc20d6a0da81538b97dc9d3e4dc21e6f332925cbec8d97250d3a21c979bc26464a453c9c4dce659c6c3996649d3a13339c6d5222c87172973dcbc0e29d2e64e10ab328e939ce369f26ea8933172fb286216929bc256224efb80c8d7a29d331433b96747233030b12361323087ada6ea1851e871d48e124752953c3d5616a5ca7c5c90ea90a90e2b12e4fe970b18aa3228ca70711f5169f94e0de2ea6b6b3baa636122a312eb120258a66a991cdc538975a8a727d720eb59504a0c041966e86d455220c91a5ca758c9d8705)))
(br 96
(br 103
(k 8 16 0x46455e467fc34779cf031ee26a94c6455c76067f8245561bd43198284dd431d0852355613737a35430511d07f9852a32cc51a27c8b77894984bb4dac61b3310d948f51df0d588f524f010fa9b7c90112a40c6449caa4dc360aa71054366650cc623c40a9e2610d58a5486a7ca7418ff21a7788f8cc0d1621a40c4cff1ff4b40d4613782c647ca0b012522363a51d3714f2782c34e6b5232948b50a1899ea2ae06758e91340d9208393a6b010fa2b4a17b9355ac4df3250ff14655c051a1f50343440e3228e1a8d9490f43411e75558a32ad1b031424d8ab46bfe3ad111d7f925818a10f6a70e77c8e7819eea30a17c9ee9b1f249e0613650bde4aab8985387b5091f2153f270fa43d3316d99d5c539ef4342a6c26e6e4845593737a1a361aed)
(k 9 16 0x48d073ec49d2a4f89591c345c893ccc4dd474d929a186d93a9e1a09191cd446e668d49e0224646ccc2ea9c9988153c9c55e6653bde3248d1b464909662e69b277daac235f6808a1ae49ba361a13346c0499a4ea184a6873346c360a344a1a9e3a116779f6ad26e262874a89499482a52954d8a1ca5df0d58bfc29d5a49cff2b5f648c877a849e367fc040e7478d94318d217f90318c82a3673236b393bed3e29c87bd42b54f0118a93a063de27251fe2448d93bed56f9043bfd364850d56818e1e82bec1d4598e35313131bfe3a82c1c3c95f50cda4c50a48441cc51a414a3a4687089214b1a49726393c353e12750c26e8f2587bec91a8e3e66e1f3259392911b311369aa4f257bc4ca18539314a5ef4b40ca3a6e15c87a9e86854d894cdc9bd0d1a0fe8913e589e447921449426d0aa8526e24345a1a364f0d55bb43fe3a829019a882bec82c064e1b51d26a50cfb40c16321058dbed010c2428f9267053b64e06376a0282a242ce4af79a91d3e58b1310313d2ec166a4750523b033ed03195592141489ab5620e651c7c90a0afb018d46d18ec1c5089a9848540d162b5064154b40d46174890ed98bdd571320e47535818a37d855943333ee0b1907dc851982851cbe6b0146b9c4a8ed508af15f4162639a847da8c4595e255663b542879791941489a0b4520a28df7291ef1b15e46d42879183ed2a2564a7a9058ca043b61e838fb2667dc660a8f1664960e7d9193ee0b1b4f892be45189f284a38cc0c495298995f4ec51ca632fb24a4963a0a34093339ced1d0fb418cc1dce4cc7d4151d23aed09590893c8662fb12a50bbdfe24e7bbb4ef2423b64afb12790927928f9476263fddea11f61b60a40cf78ec643bd167d9f221e858ebd556c9))
(br 131
(br 115
(k 9 15 0x8ca14929d4215038ca741447538ad4348ea428a09f4d12e93138aa442a5a909192325d1c490a328599c145063e142216831f46450c76e21338cd050e22a92d1c98c748ca4b413a8282b98ccce0aed23298886cc6762861254438cc56a54428ce61cea2716888fa3aa109dc363b5116a21c7113786a154226f154355b3126e4e84ecfe3a1cc549615190a5455b0d2767719768216430d22b01042a9d33b5933545db1982a349781c4ada2bb63e1ce360ff46a16422346895f98bb498ab62a1314298c486a6ff041a366218c4c5068d56cee1a23696c35152363b62a17273909c4436428582ac42cd8a18d210a142c64fa142a0b1462c840faa927ca1276822767719998a312a8511a2153a5053b9ec649ec55f613b9ea54276aa0e689d7e7a1c63aa12828e937276771984898c5407131d7d431d1021434154d1e2153b197682768287102284e64e8a12758b3b92b2429e02425013fd5a2024920a8e9c481c944047f993219e8ff2e6622033d4947fcc45cd06da854d87f842a6ca332cc48488590ae4ada191b2823fe631507198c748ac055214f2124b012ca2ed058abd)
(k 9 16 0x23cbd424508e2214713e87d2f64a496369f14286837d2411b453da84b997893967012024ccfb5ccbd7a4bc4665efb64849e029d1f63e8e2b911e4cce2429021f6999c68eb11198d839c552127a4ec65f6c94fc144a8a9a569a23c96aaa82ac2416a6733884a88b38d0d275c84660b5364850552b95e9451258191959cdc939274288d2072756c3449d199987b18c8b89854c9454c56061533723d672f4388ea4b4523e8aa4ab926226ca999a4b0d2329284fe831914333c551e4745ec968a0ea829cc455528ca8c455529396327f438c98d732f21a173318a84e973411d48a85d1c48599a4f058c850a14989c63a49c50572bd92d4d3eed15a50952979494bd2d50531a18758e8a9142a09413ad0e3e20a730ea82a0ca8a62a098e4e0d12850a568e27320c2b6427b22a1a638b463a4ad332161a752364b541152428e2ed0efa09daad8a88d2147124e77ab6424cd5386a1c46a360ed428e2569cc4fa0e2a4c4ef13146bb61b3b2928697249c8d1724ab4ec22e4869a74911b214293d07b3993f492e4e305588a33bc51b147d2929888ad260a2164333062d05318a84f9368528e42fb050d262a524638e825431a850b1598bb43b54d1df3d4a8256aa8d11d399c442a6e474e24a98c39bbd42087509cc2351d5098c4851d31a8d8b09649214548522c50d534d94c438fb262b52153622b3345b4c242ad13f01a69318e84fc5676832ce2ca46c56762d4eda9884bbc8aa4353378a93bd3ea322a8485195ab88a32b5db154766227c851f6a31f645ab6421169f27a2369b098098d7aff))
(br 86
(k 9 14 0xb5061244599bc2427e024dd1b84af484ac440c8dbee3246c8dbec46d171384a0212397a3648c45cd627090fb42523a1c3562051d0636fb1139a91b090c54d5565c851ae65f015eb9c50df64c612909094cd4d8094314efb4068248414e739aa4f1b2134334c998ab21e829091b84bbc98c3562038d0df73111b7dc8428e97a87351a646d35f646ddf09135848a69cca37d8849f654d4e7328c8b8dc057aff048e6f0910efb97839cbd7a44d154244565e4066a8f21250df6b121292af5ce47c8f9358acbc8790943df63eca72d5418f91f1446980a753e20287847cd626b526e23c8d26e47cd627092864050311f139389d23c919ac959e29c7da1c3ee46315272a50ebd0a25890e22ca35eb9c1f7474688d4d62a2ce4e40439c7c21df73554a7c5192511f3513554a8e26cf8d83ee4f1b24e92c4c7d88989852def139292724efb24f138dcd444c7acde127d8c53de4b23558bd16a50637011234f873588a35e8a3a8ca39ce3649c9505118d3e0ae735888b5e9c42c4bd2ace6a7a1bedfef901c662ff8a8989625eb9c23df2cf28e0f99bcc5219a89b98c849f2672127c9de46ab8989ba84af90731020e6f314851acf24e142286e32739cc649d2367a7c262571de462364213e469cf314864eab031b9c91a4eab3f87fcc49b9cd1ab18693b23c425ce9f33c2a9722833739e12ab8c88a86790f0349e62f916214991ac50e2e57a1a68f67c248985ec4e6290bec21d3e4dd9e27df7199788739c7c88f8187b86b3c0895caf5f649d2386a7c184a13f8739f3311f721504a1938fb8caae4aed)
(br 81
(br 146
(k 8 14 0x1ee314df231525e93a4d4a98f91ba39ee9f26a5498a44deeab12f7da067b8a3bed033dd3e44d56ed2524d4a94f8849297d9ec5ea7e5e21281aae6ec92063b5f625309435011f276a52fb202a091d3e4eda6903436524057a771f276a52214815ea9e3e13b0913a5e95e2f44e97b0162be4346131d9b862c0476c35eec30815d8ef8a935464ef818d34b5094068e1925ec25010bd80be66e21a814749fbb42f6aa9bbe54e3e50d44deecf1191724251940d3b359d8ed4743b4e24250d26e9aa33034eca5862069d16a4e89d86ca45a9428489d286071d068a74a181bb440e862766af967876a843ed03a1a7440e3a76c6476847112fb4ecd5561424a93b0919e19e50a763303252769294ec81a12634ebed922047bae40c72f819ee71048902b94d881d0c81cd4e2fb08fd05234d842c7d039ac057ae7)
(br 141
(k 9 16 0x1053e43ed3ac92f430ccf4e868b3d36778c33258a2851b4d13a3d4c9255013451a30c80bfd8a5d11a3ee0a3459e4750561873bed924057a711f620ac39b877b3c315f2c3538c32acb3068cd4e24d51a9f3bdee4648ca0afb13782c35cf6f2027782034d46b3c27ccf46b2477a02bd849a26185e98b0109f7fbec324bd849863e5f66895e8e20a7caaccf18ac39b84a91a5eb3cc35388cb248c91aa134411ac984850d1df6689c5cf15156247015e98617b017f9010fb7fa0a30c80af5f277a3882b0c30df2579b81f4bd7cb0c7f8a1435194060a26f31263017cb3d4e3fcf921a17afb43693051de89c75ee26250a0a23b317cc4c82c649e91a2e57afb435cea91193edee7f901212404a77dbfd7a0819bc347dbfc539ee3ddf686c15862133723a7f90d4060aa712968bdd9e4dc091a4c15f6f764822e131308d3261282c6412f57d3b19a0a7a50e424bd470ea45d7e6a2849aa5264c65059fbec8492182c35ce85)
(k 8 13 0x2247113a9513af51f65ac04243057d8fb41632ed232466821ed133d51984884c65da2125260b477db24398ef7f876c4c535214bbed721f689be43b9de7dbfd8a113485f7051217d881214ef234c584bfe02bd09098d2e3b84f8bdb3a5c629de123b4c5819058c88ec0dea11b4d22a2448d25e3ebd416023fc2f52984d1c2f61290894c65da82a5df6c3044e0a80a12bb0c33b4d1a9a531508d8f9df03339011093462644dea80a328108e9da713d6068f22611af544e0677ca52e1deb5344468c677c24405a2234bd8495e6ecf04a53146c244697a17ab982c85f60cf2f662f94148520a5e9da849a3150bd2e5da688a13443eaf4fe1fc6899c9e8ea4b0e26367c0e2620a102b59ab3c57a344681fd3a48974468e671212859a91554af6024146789d6488acdd1b0913f5c93a1229d4692964bee32e7)))
(br 141
(k 9 16 0x12f1ee93aac438e65993e0deb355be4509522a5661273de33054f90547556c911f8a88abe48cc166e2322d49d80c1427602f993b0c30e2a34d52152399870516a34e02f99b8405a640587050b580a4af99384dc86a92a6589cdeecf0d3548a980868a02737b82c5a2809ccd31565889f5a93ac393bfc5590554846992a12c4a9898ab21a2c62a1f4899750d54a2c8c9f686a4b5329846a575f1fe23292a7d921921c53f5f25d0c2dec9454f9163057da1a92d4ce62350d1f64761a92aac20b2b93a7586e7162235ee21e9d2a450e1eb17a861bd49bc241fe4e7bbec44dee1eec37ac75921631d11d898a92c4a186bdc6891d869234d8d19a8a16993777c25016785cbec548fb2cd0e26ca73dc0450850a1c93c8cf77d8a4a1e1ab1093a1df607350966871ee32c921a808d316629ce72715327b2339bddf69f1ee2854e8692729c9bcce0211650a6684d1e2626b4749df6ab14e8494229e1a34e02cf13d7b93749ca727a469414ebde322925666e5ca44a4ac61ac3828bd30c29d8626b2b1a73d58b445099258a821728b9489b149509ccd3828559628b10ea18482f6929f4164e2c44c6a655af45498a4688d848c590a0ac353bec2aca6698fb4764e14c7353bbc7b849df6ab82898a7b6b09f28eab7d8a99cd4f555ec05fe1562a49d2ae333518a50c744a5a2ff26a5891a15551d17358988d276afb2633091358487313aab2341c53ac38cc146196d39850b24b14384ecd5413a9411216297335558aaa4a9d15658cf65215514f355053b191433d8283894f310a790b144dae46293f51d37255ebec84a46143098e9213ecc382c35ce85)
(k 8 11 0x40d011134764eab087bed039793749d56ed0f993a1e284a90735091354876aa566870a9399669f97b2416b5715727818192a0a758b1f1014e957277c8b924e4d52781a75dac30a9819137b992142f714303152693263a2a4a1226f77691540c54e4e7bc4c9ba3f017cb3c3155643440d0d5c96a81948912848144d0913e678d128557038e92726c36a3aa118667a7455b15f22e486a4e81a7486a261cc9ba6e06a176850c4c4a53589c24a092f49d0e94bed92e7)))))))))
(br 125
(br 106
(br 97
(br 92
(k 8 12 0x8193a6a6d06b368e20f719e466d7ea4453451e1e1b5eefd488913faac34e8e4a476cc481c8dee9b031cbd17415121a60bf2938cc48aa050a07314d3790ed3979b522a722a47c42a2b3f2b92f4fd4e1367ec8dee3f47ed3448a62455035f8ba8c42519a092f4d4fd8085e86da6c043fc31cbe3e534bd91c2494c3494a464a4bd97c647e8fd36c5ea248c8ccbc9890a4fe6b172f843a528b9fc2534d848ed8c9c43e8e253bf61e97)
(k 9 16 0x43d1b0da3dc9c43e8e21286cc64eb33f925464a5cc546950da4492a2554645446cfaf924e82a2a26e1a8953a440fa1a73144893c648ccc4e29f226ab0898c838c3e62a7428495a6891317c9c444c0449cf780aad222628c9f48c88aa3f31466928912f44c045251249d2f80acc25f0111a8ccc51246502a74b88ca627d26248d2540ba43e52248c8bc549740c0546bd09182a1200b633c9ea2894882ce4f5112e7bd24e30511781a1e584675264ef99e891226939f45464e84a248988bbe64e0a2a7849c64a25e28e2e28e464ba0449d4e91849c9d665ad612532f29d2e718c825e32691f2911924887ba8c7ca32a7289f41fe51849f221f352263b54e518ca2409f93946aa4688bb4c53a2f0f14e33c9cb893f94a2e978c9c6620f91f2a745e362ccf90b3a3a2f31879237b9cc7b9238bc0c48cce4789ac24546130343e5e9712e4d54145e621c43faae460e26723ca0c6df22244d54739a3c970e2931fd672780a744951942492a329d1ee9b212253474d5233b632973882f8714bc64849f24f844c5d4725408899f443e8e8b88f21e4e21b494ba243e92e899840bd34c6793a3c7f4e9362469a9db1921f094b9c6621e4812627126c3e5024348d44a8c2ccf9a292f1673548e1222e7310e5c4e32798a7493a6208f44902bd45e6a49c52e630f17b0997a5e02b5))
(br 127
(br 105
(k 8 13 0x11f2124f6031b49ca492786893d361246c8dd3602892028693b10da68b1a4c9e12972268b94d8784397ac7177178d863d351b14d2f53f27848c749d1711743d272eed697a1c2864f4d86cc4292b14a9415c87b18d1b49e1286c1c1558d9c4a327444cfab59892717b1b80845c8798c6c3b6629ec9c41e62a4cb542f907d9888928e025881e66b011de80d0420e93234e3311f55a1db490c68ba36a6a0e49c99a376d4395423c8398ce6434ed2828d43cc4a4a82989f542405615253108f22d420da3dd1d365193149d3b4b94c5093b4bd6d7315)
(k 9 15 0x9ac5450e630f2624c51a77a6b1b236454a1c3c38a031b39a27470b93188ad0d8e31c839cf231ce738d9ac8a897cd61e8d897a624c66b0f26a29687cc68715318a1cc51546e26a72124266a14e56c24539cf0118e8394f0d4685398f0d7787d1deb90e2123417791a43ab418e6a31ce718c877794152443cc51aa107b8990728298d0cc131a9e2b33131898e741e2a53447a871505aab51250c38a3cda534f709149424e30793842531b798480a147398315093c05053e6aa424f9404f229305739ce36425150733b94e8d14d808877c9014c62b35112536628a8892d9313a5011625396cdb2787883c5497a86234808b1989c4db0f1de56d615560238909a48714ae0f274ba4c5885324c4f8895398d7211b498c6875683ea7c538999c53e730734fc8c204875383ea12951123e8eab94f98c4f89f38886cbd0731a4e4e404388c14a9012550e3ea7c1f4c6a708b08738be6621a431a1e02ad46aec48e02404b9848a108176ae62a2f731203230c730489a1a91a4cb43d98289a473329248e12525f2808c745e631b1413e8c9988195223ed25011933160c551a14b98c6c29ac799c34a091ba491b988a72623e922c70ed508fa48b9e671577a8c8f8a78a847cc7154b91f44d235d84ac7d1343491c243ea1a8094344e631563913080ac2751eccf1521c4c62628c328fac18aa9c868871426098e2a51d4d20a51e1b515dc1c8487b3060217b0191a2630444d1a3a90ea18688987d31b04bd07d31a26a18ab1e6607383983411725060e5264621cbd98c245be9aa38bd63c042f4e65dbe480a620a1a697b691425cd94509725ed4ca60faa1262bdb890560c56369b))
(br 92
(br 67
(k 8 14 0x7ecc65ebb20e1318bc1d7639c98c5e36263174ee1e27c6341cab93897aec44a2a5243f9b66283c6c9da6b0fa99cc338e643d31454414ed8c9fb074584f9c48389f12756512a79798d7733036c6cfe4d90f4551614f2f45d77130bb9784d892cbcc6bb9f93b45e2a092d465e3b682bb26e0f0311643cbb9785dcbd4739e3640c8b83893a1e732ed12119a4cbc8ca4f074ba4c51c4bdac53c167620e9511621a8b839533685d1b48144a9c7e90d83a84868818ca5e5e1123689fcc60ea722a83a84435315893183a5e2ed3)
(br 73
(k 8 14 0x252f749c4b9054a5ef5310f4b876d241c4f75f93886a0b4328def3b23224f4328e1a2f4752147d17a718a8d32aab3c3c308e2a716253c9cf649d0f1c52e0fe4dc3487bf5821831b21aa694d99c9e0b4711b43d4e21b49938bd0bb16aada6c9c5ea9a17a7340a9d1210da6c9c9fa3687a4ea76090f0d352d3f9d97b190949c63286d252f2f21a56c215fa86d7e36504488e329414f64bc7511b9aaac96c1512252fd44c31929969fb1960b9c23275738928791ce4e3a88b5e9c492a4f4d97873232971fc9295f8a8978cbb6762ed192333b49e0b07)
(k 9 15 0x1137ba2c839ee9b1eea314212ed322d4e57c9dd3546262972ec3693183a2d62244bb11b569421cc8f7ba2ca6931b1915232c14c6bea337c5c22aef51899a2e0e939274b9ec2147327e91bdc9f8c61d646bb26a40876c960e21a752f647034d89aa5a8912d8cb049988cccece46ca5a6713778859f9ed46e722e978539ce36879178191525ea713b8c9fb079992548c3f647314edee41c51ce691898a467373c6c8290591bdc919237392383c0d361153ac9c23293a047da08899ab9c3988c9c4ea41c9749cc6424fd109436672724e63a6cbc47e5a978891f4a6a064f051273689ad8cc64c54324e98d8ce6515414d607171023e9278a840d35d2a0c8d7625c8905db9ec71911226b1f45c414ba4c4a22ac8d22fd2669786f4d6468bbbd469f28e305ee44c7eccc9ac6dce40e2e3de460db170daf71152530d778f74d85f24698995fa9106d30523aa894b047b86a145d8f74586f4d4939317bc8ced3993551a248a21ea714e20a892548f5d8ff271463f8a72ec7faf88522c9391ebb1fcdb1717613545e3693cc4e646cfee708591885609254c5122154648cfef7b1839c3c1ce1e1fa829ce361fcfd5d91b4fd471707e9cca38ba0a4ad0f45dda262589cc9b21646f7117378a79aa0a255da1cc3fbb68699891122672ec7f91c9e9aab)))
(br 132
(br 115
(k 8 12 0x13b12545af43e94e2467d29c4960e9d45956203232029109d919f5465111b3f91b45443c1e062068712a735581c52691cfc8ab1c26b259fa0e91c0d3628e3994749a471b0fd98919838b12b62b330a8ced4183c0d166d0955181354622d4e7d1166393f51c057a21a81404715a8710e2870c28aa4e91569ec2ed0e18d7a26e4631c8b1567313655c0c9192540a8e7617b1982853a742ed0343ab439863458a3c6d034daf66a890e20bb43ab4bd2763247d237e8bb11e3f52a4e9266d1624a8734ed264e254a38bd8fc044e9c45dac536b3)
(k 9 14 0x4a848ab4957cc9c29a7ec3e62286a744e1a26e4a43cad0db25388538918991aad24e398b13d9669555893c6493ba60a14d93cc42ce4e4d9a725252989255264e4960e937cd1c5389712e539ed5f22aa692e3f93a0e29c4552239b1c3f8e72755851c7cb0a632504aa8cd38f8398fae993c153e2cc34e528cc3c59c7c819262d4b129da619d4959c9c93c1d0f3b0bb519221c5014d84fa6c639ec5e89b9289ba69017ea8e3e13e0fe953dacc2ed2a2544ec0522ab9389d97a9f2069109dacd2a4b8de31892abe7d2b4af8e9a69c45da553e730b13197a9b83c8c2b49d459662f54640cd30978297b4f0b369c9c49d665185d205a73b1462249769a44535d2324fa3a4a734ce214ed3368ad275052f4808e2850e2308ae95598589024d15b01254599c4a3ab68fb4d2e734f8879a638a9d2715a2f54e89031ab4e2f913a436764969b0714d2f60229a94ab4e2971925991329d254089d252ad389f41dc568ef2729cda4483fcec92af60e29d01252714ba45264cd0325c3894e7c8ad44895404714baec40c3295a63116710a8c1e067f368b52ed1215b011c52e93022ce240a9d6a1c44352e9558b4c808715a871589011c55a4647e9a6b1232c94aacd0f2f))
(br 137
(k 9 14 0x4e8bb22c7cab4e36121a8a88aa7f0d059cbda695a4ac4274f945e4e40c8b15abb2ce5e29cb51033f9174bd761e516ad0d3448d37ca766b01031cbd17698f621481a4e650fe459ecac94776b4d6608d8295473d662a2968aa073524a9e9474be932726a274a5bb64ad37ca84a393a0a15aaccce167272a64552659c6cfe4cc4aacd8e2848792f8d94799a14a3c55161fd4716aa712f44a744bd179a8fda3893cbc42c5ddaa169847d1d1716a58853cfd2756cbd77311f24e9293e55a0bb22d4e51c650224c939ec2325b08597a2d26a708cb9cf649a8d8224f3d0d3afc949da5e8b8e745d23a287b1a68724e7b191ce3b48b08b34e5eb343851916e71ef233d9474ec81cbd274950850876a84c72f0ed51d0f170e721c739ed4e1ce7b21d428b0ad43aec07f22c42b4e5ea14392773acc14b4cddee73da8c939de7c90f1daf79d87f22c852ec2d977279792f0f76096622d5a5a9472973a4e627d14e0a12167eab638998a38abbc4cd56c7a387b51c4a582ab1429890b237b8b32368540c50a062858e15398d7c50d1e371573a6c29ca1439172364c4c2818a78ab9c7c8ad8aa1d161038ab9d3610a8ac8c234579da46e75187bc8c868f7568ef51b9cf63dc9398228c51c34ad8aa0a49df3472627c90a16e4e24ef981cbc9a8ea2b50d9491582b9d264fd0f4cc87a663f4ef326de61146879298da66851ce0ff43638a346ddf1528e919de8b8872367f63c9c4a5822669ab9e2a0ff277cc0d5691)
(k 8 15 0x9f9f2a71ec435621127ca1a434db1753a1c29e2e27602868893a49ec050d828a4a4a80d1c2e85d2d8ce16e36a77ca7c495019789295580cbcda15a1c52e7b50c27ca6a1cece78a81ec591b5de5694f29414284ad448ad3692e60cbe1a0a1449f260cbce70f9698aca9aaa96e5e739b4809ce9490182d7e3621b0521a21ad39f8734fa072f83a4c39e6619cc79191b1fd262371731c1b49f80a342254e48e0239d1748d2afd2c639d17a18b1c6c21b59554dafd91bbce629a8924a4a61a80b04405498dc8c92a02f981aac1159fb1cf755899c6476c551f1ee2ee6647df307a38779ef0d0ed99a7f194544ccf776c1e7651c7ea1a8d9018fb1c5be36216665355f5dc1c41dfa80bde462f4fd1429f977191437b9762ee470d14148d770717628e3e83c544552258942126fd948fd2f66a91c6dce9b))))))
(br 115
(br 126
(k 9 14 0x55bb438ac448d464658e8192322636bd0c12c4e64e91f025a3cea48d354153e4a505434f6f712986a4d6622ea3af52921ab10958cc14449673555c9c24d3382864b0652868bb11a738b88cc14bd8391907d1d48d2763286b2462a4a24632bd918c11cc11f1760a4d230a12450d648915ea0ab393abc44a0e60951284c110f3113149e323062e932adda2532341c214be21cab26cda2ee0f315889aa253120e40e622247b2628591a6c8393148c853da8d7ab90718ba362c5728691904892b412ec6d0d3d84d51aa90738da0651af41c47b8e65f8da1ab1988a90ce9d1ee81a6c4a8674eabc2e57a2f492a029d2e4a2a39193524eaf13a49c0c4ea1a2527b8fa46f759b0c83a62598b128459a1d92495014c57a266c91925ec6c9896727a09330932ad4259c9c92a622f5131b9a8c324c4993345cc42e57a649ec478bb9797a64ace52284509ec8fa4e8da248f8a193ace0a405291414385dd0c92c6e52b10e24a64ac904da264a10a9b28d72274c780af64709)
(br 131
(k 8 14 0x10312643c6cfa46be43e4e2b1053a4aa386b245d90d49606ed0a348e36bd13a4fe1a22e45d8af91368cc147c90d4660a8d0c592a32bda2abc26e1a4cc519762ed27458284ae8a98c34277034dc945dc65da24226d03262858ca8d7ab90b946c9dc356224a9d236ad123a2a35f246c28e7a92a7491851a9e7692c35920af2b49d29d161027d2bcb951c642154e5c92392a6d7b090f911a4dc14e654d2324c282a4c5553334589b08d999cc8aa4d5e26c86949968ed296f99895f52e425262a8d0a0c6e0a868829db495062aa95189310d9191548526751da4b5217c9232428accd926325e4be6610b5191a1c5494946c1576ff)
(br 96
(k 8 14 0x1627316264926b31f21fec659aac454f93b5463e42347f1c55a46cf7539434654729498a129d920f6a3166b10a346b2428c7bab6521f502931059695a26696d0d7946aad23130ef51976938a34168614594a34a0856a447d94c549695a25255d251a2ad8af941636ff1270939ec5e4211b2911ac98c88d2c60a25a49e7a80c5c5891b052524a51a49d931997889a4cf90e2b112745d133eb2424e4e225deed92abc51a5e4665a5695649e0a494ab2624a62649d1392a4ddab9)
(br 141
(k 9 14 0x24cc3192468bd224b9b085eaacb12a4ba4a4b1324bd38a4b3111238956235621cd0d235423fc45c4d53151622354217a719891309d49c9c4eb0c4e9475ea6e4af91866491a4957a3fc509f492a4446b0e2a2748d1171d5867fb2445626456127fc15121d5292f4779cc5e8b944cea4fe0a86aa42a4a1828a14688d64919262715ec54f608d50d2446a5a1c57b310bd8984d53a5e9c586274bd4dc95f2a326a84882c344988943587271564983d92705146bd4d90e4346d22587099f8ff10e5ec26460b14a85594ec51625ec96b2c326a2f653133fc27b052354264839cf50d589412257b098a822ca136843a2e8b285933d0d114b39a866a8d0a12a4898be8dacc345c84d9c47fa9d1619291a6e4abd98a14145222628b4387b9481fd5643cc421d17230bb22c9a9b50f155888724a9128c4c62626b157fa2d7a4d4932869aa4e2ab0324e9343c2429926554a926aa19c546ff24a98894a4493aac879ac4df2ad)
(k 9 13 0x1ec3d9317685c9b5630d07b4887b578448f6b90f6af76844cf6a35ec64244a2aaa719487f24d6228d7b0921231c4a5270349e26f91012e57a214a952c464548eb0d61cfcf6274ff1fe8d2323fe42ed0b999a129fc1486b25122bc4895ebd598389cc4989348c4caf296ff7c893c6440e262c3278bbe47f9da4c6523fc38923297ca341f303458b95d8bb59ac44cd034587b1fef92cd46bd56cbc2f4ed89831af6123244daf444dee45e4e998509b606ed988870ed50b24b124e47d474daf62a4d4c705ed1e26f7113afa5f0313aaf8af648631c57b2759889b1c4dc0c5748fd7c1c53b613998e2c4ab3f88bb0cb32128ba4d5f277c88490389a4e932262464eab1034387b5c86157bb449d2649c7f559275983fc0c59c2459c9d0e1b572b110e48848c4c38abd1612755a4447abd66bd56844a74435724e89d1727b40ca48a93657986224a59ed72ed21215a4ec2461c0e6a4dbe430d2a30c4da85da28e9da464a67e9b8681cc9b50be4894eb245c81729d28c8c3e923152ce321159dabcc31667c8918ac4ce212313122af7795f1ef4747c59cec8aa073f23e7ba065167f234daf54725)))))
(br 118
(br 131
(k 8 11 0x23f0331c435767bd1c8698f3b0e24a9034e9038698f232a23248d8c858c34c73d90e494a8c35194984be1a939388b861204c192a4e8aaf13649c45c5cc6116ad4392f26693c8cf62a4fd4649994f310989c47b91a6c378f6a35e891cb491c3450a827e937250718c8bb2072f0f640d7b237e85d8757bd1c5dc8d37310e621cb131a47274f8495fa8c93f2336743492c0e4f2f263171513f8713053643525938ad1164b9c6333b49ae42569b2a61a042a7cc60b92ed442e90a60d25270d9386096254943492aaa4a62952e65a0b1a1cb4162713053622d3b54d5333127271734114b0e353193334d8a308d31b1e8693cc62aff)
(br 126
(k 8 16 0x26747246f70a3a3cc74fc7c11ac18b89314146646ab93abc2bc87978c14662e52497aa258c944392719028cbd0f314e92345d2724e8ba8e2632791a1ca39ee9b55c4ca889b28c7b4be621052f6922f662878a7d2e329726250982a713181c9c54cae979124a5831749896c5c87d2491a4f1912f1ef238ccc53e465230bb2b88f8b8c14c5ef5311236a7c8787f48e4e7b5592306d4b52e3dc4c48c7b89cc562b90ab588b09c4558e2b192838a74b12529516225c97c0c2892f270ce51bdd3b13988612522a294a5d3a710f749d3b318c84aa3c93aac12e938a37bc4e6249d318ca75a221e5f27e87a4e7b21e11f3f24f31819b48f9033de2625f4b0f24a4fa38cfd278c92d4d52987a5d72c3)
(k 9 14 0x1ec9313389a4286bfc39abc8c92e1773f40e2e4149745d3e2073125d7ab9044d194350a54cfc86c0cee21b3f23286c854e1c4d148468a42415292e4e3494bb0c4987b0f7293e4a0a624c5413ec55fe2ac9309f24cab98a249fa1e49c63bfe667b5c87b0c249d1545e42935782ecae932321c65286a1c86877c3642ff0714990f3da1a21e9fa4e4ba4c22ce2bd8cae430a424857aaf97ab48f85ea2ea926c8197669a1e261632724f2f1525096317578ab2c498a2426d274f95324f41559b49398e7b5c94715e0b9a09453a15e39dbcb943563276187b1ee8ba4c9b12a448c922abd40942af06f919233d8f70892bc5d26558714c53eb92065388aa9e3e45442a2a54cfe8e1135ea1489aa5037bb0d4607f2ecae930f9498890fea1558a8c356287162439564989aa4f314493f4cd0f31d273dae4439122825125e3da826149abd5b251170f653cbd262525393b9292377c343dd263dd57134d88d18e7b9de93927979ec97886cbe4e1fc8d8ba4c1d54249d1228b0d46aad5e0aa9316a14f0d42a6c2669f86bbc689de2aa86a4e4f2f117a5898a97156390d09f33c5428cab8ab1e664b61e23486a0a73117414e257a4e4f437f9310758abbc40c9c5aa6c81a7e879ee8b897c5cfe4d88bc944a65e7103f8ab0d5a95b4d93a4c15cea49c9b22837c9c9b9289b21e8abbc27cdf27a6aad72c1)))
(br 124
(br 131
(k 9 14 0x24a8f46cc7127271259fa42938bb40d27a282a65b478d94324f3b63bd41cc9d38873628284e7450e69d15ac73187151491a4a93b1e762cd032372343c24b18bb9181527151c7ca5a3ec722e91aee5a1474b90854cb63625a9ec8c5da4e4eff27a4789ecc4e227b092a645e37312425265a45c69a4e879ebfd2a13b311a70913a9dc9e4a46d2518e479231c6428d26251c499c64a9d1fe24c8ba3d3b3d2468b9176388b90e71136c17fcb5ea0633990f0911b43853cc463cb52539bd44c52d2628d49ce6ff56ac45b5eaa68c59096d11b146ff4a87faecda12ab128451976714684da8d3b4d989313d509176ff1ff279e8a697447a36639f4939469d92b2445c9348e8a29c448c254a0725093a592354923819c662274b324e4e0d344d244495a62a9c185034d98a51da7258493d4b428d8a4f55b2115a1474b49cd338cc5febd)
(br 96
(k 7 11 0x4f62693a54ad09156bfc287214955a46c3abfc49c5e5af514249e7a0b324e9b277a88b9f64ac90738d98e49d450a38bb1c4552da398e22b4d4b64e49cc58bc6dea48d271010e6c5a6c8426dea26d278088d12275a4cb5fe9f2263d61e2bc1b68662bd62e102c50c528b018b92d2b4c563a35fe07a9b526a12b43687f56a447fa2a5698a80a364eab)
(k 9 15 0xb1048d3563270d37f98e3fcab9390922a968d324e4eff38a842f4e21c434dfe95a698e08d7f9874d126619c62f310c92ad2218e93935624a5358989697421c73468932ce4e69d352a24c4b68ed3324c30e661ac4e2f522613a5e95691938931619397ad37f849d22bd27587010bb46cd3a398e2c484966bd15f5988a8bd84d1da69f0734ea12274bda39092f4da4255e930815a8712bd7a5894d0db4705d144e61fc96424c75f4eb0c2f6beab938c322657aa440d761fd8630cab368388fec324d5f278bc9430e8e25a4057b4718a649564557ac77f890a02c33d47f9032a587318b8ab0f54f84fe5215e374709f98d3a5ea9d871f1034894b31ca97a8932ad5e0a931457a39922a50249d2d1f61c5e4a18a7313f46e2ef52128dbfc236f53fd3d4a952628a7263174688d212c54eb241cd8a29c93093819c42ba462657890b15017faf65ea318e24ac73190e14324f2538a749390e8bc6c45d46c77a8a34850f49c93a1e1c4518a893cc62f430e65052d4c62e43c6dfe50d1b2532f21e9387b29e5e1bc938bbd49395b29e6a9783d9267123686ff22e3d9fe22f1b49a4423cc79393f1133fd2e39c3cbb2524e9ff2711e94c0e5e123638849ce8f3516649c9e36875891349c2bc7d898c511ab1849134952329286c718a28e48a4e2624e4f1b10f46d524c49898e8646d2628f1b14e4891b454e34351bfd7a23648c4c63a370f20617681895494e68ad0deb170918a8539ce1e14f5f0a7a08a79ab1636ff24a50dfe1fc5058a2ec671febf1b43898d3480d044a94f430de9a9266293b4f5414d6bf253986d0fe29e375f48c9d56ad)))
(br 127
(br 131
(k 8 12 0x10a54a2c4590ebb26613b058d91a5d8af25cbb4d94c4ec87388bb4693b4d8a91ea4aa347491560a6e821ec8530449e7a5265ae925a46d279e9c60a730bb4d93b25a45637174151a1cc9f4ac39a564fd04a0aa30593a4c4b4ea4388d12a5d214ada089521ab9344a0a7a8525a9e9c60ad312d1171ba4858ae42987d2b445946699c6e3318a9314f4a592f4515a749734d84863a4618b5518e669b18a93a4c4d98aa317228c9b24e933889356b4e42bd1053986084d3dccd5e4554348c8690560912434f6224c65eccd8e27c31642730a9438a69cd3e5353723044ccd3648c90942a8ccca0a9b274f98d762350543498a7a86c2418333a488fa36822f4b2a366315266525314689562c8546c9)
(br 116
(k 8 12 0x5dc8c2e46991885608f72918e48e124c4c14a61e3052d4a453953358da348d8a927499a3647050be25cea1218bd2c84c9c98c6c4b953414691b9484b95f2782b0c609239489388b5398f1b16539c3e6225ac11279e8b996c8e0a11ab2a6b3120a2b66b2384ac48da8699863538a394f0f31d3649cb889ba6c3d2613e53c9d8643cbe0d21f545adc8490a027782be4e930af93b0eb7091168789b2ace643d1b49987314489ec6d2713e4cd564cd3610a5151b1e4616331d3461c9d050c628e2f21146535864ad2f90a46939170909b31862cbc5349c3d2ebd)
(k 9 15 0xc584a42c92f494a0a53509485a629aa5c2469c857a9703da46521ed15a083db1c848718aa2c469094a4e27310f49d2e5d9a72f58838cc458c2458a6221f4d808af22ca312ed390cbd7aad1215e9219a9271099ea160a2e434869af55a30cc951c8424c56b4d7a49d87090ef25ad35ec0449ca73994649ca761895314a7212a118ea3649ee9a282214a3a68a72255a10a51c5ca761a341269d22f3d4292718e7b34d5ab11279e89524ea124e539ccc311746a8e9ac90b92a6a6c050a22cd356853a9a9aa14698a945ab512bd9885586b45a14a3146bb1561acad3995f56c9f5dc9c4050a5db1e4617a559866708d2f4a69d46497a6d4fc9c3891a54c5c324bd235164d53e2b94e28253d5f9893e2e234c911abd63a8c29e0a27a814155624e4c62f3d648870d31c4db1758850a62c91eab118a4d5412027ad3542ab469295244697244d844d55345cc48293146c057a85252a089a91a8b5e9412846388d3bd0e8b58ab62b1b0914c62a1de4dae45c98a7521a690911a55a629a28d948c721aa6c9c86927266c76892780a360a11a2368690cc4262713986990ab413677ca448d244d91b31a1c344dbd5620a2a851a3ec840632569a48d251b151272369a8acc40bb93d3662f525263898a53435381ee86c722e63a8cbb4684bc7b5387b63ccdde29cbb93c3592c1)))
(br 130
(k 9 16 0xd12547122ae91d23789549b043a5a64987b10a60c345992634c9a4f49353ba523270873d90d608a13448f26ac77ec4ca3a4610a8731c43887a3cf5426889351c51e36a1345fa49c27aaa9c64e51d0e51d4f1b0469ee761ee46c774c2424f0d3d92d283278393b0d324ec32724e49d2e9d74842c243da47297eae489a12808975c838851934a784848cbe271908789c044991548d16b98d8a289393c648c8970baa91c68a93ae60e49c47c4c2464e2a32f48e26710f61272f11991a0e9f20e466467b48962b97e88389397a2eaf0b316323269274bd4f09096c5d2e515278390112d4592eb191ae5d2bd27a8687b27e3229c3f5078c9c52645c8a8639ee3293c1cfd0a9998a4a850da281c4c149a9e4f2f57854a069107b21e5f1b13686b040b343aa2588f6a19e9230914793b2f8cbf62613e3da85230f61c56646e332f12f2a323488399ec59a332f48d42fd84b247ba2e12285939132327bae4536664f52d534da5794d29a855cc9d8212342c4c91972f70c15792d48e2717109589124254251cc11229528aa0a863212313255a20a1919ecc15cc9dfa42457c5dd2ab20640c869733f53824e7e252919c607494b91513a8913a3facc5996a2cd3f4e895a69b4399153fc5c2be9aa24afc8dee8ba8c55494d8535535411a26d938d15053d8b93d1124a9722e5a34d27b237ba163613a5d12691ac48d8b325e3e7bd243dc47a5cb312b23488919cc8f16624d2e9d38c649185f4bae4558f78d88f588ab1ee7b25c515ef234a9231232fa5d72d17e881c8d1b1032bd0e5392328a730ba8f2e52f1f1034fd1e8d9154fc975c856ca78d8975ccd6b3171622bc1b6b71b16329388b52a6025387b5cc9dd2c3)
(br 100
(k 9 13 0xc71eaf70e6244a12ed0e618a15589f254a6a84f7272121259fc4c92c24c3a3884a3f25639033d5eea302ad23278a8af15e4f9573d8c8f713155c9d197a9471572707b77a4ec786b04639ee1c5253dd861421ccab1568548c664e1424890e55c64a2a5271495ea49d4518e5dd462621c8d8a15197747142c7122244e2535432784bf413693ace361fc84a8caf49e1a212a32de9b638bd31d0d49c929256389586c244c5258da1af54f8939317a8a1496131b0fe57c350f070b149898c5498c95862c436a9b317a886b0c388958abd42bcc344c951e44c46ce247a4c47b0c2ad1b6191b7a89f13ec338c8c23d5e0bba8a3e26897e81cc8798886aed0346d26f583854a07253f4514e6a5a2aaf1fa868a68e2951faa121a7ea4494a366393126315509314a4e28d2fbd442925489215041652a46d0a46cc4be2631b8a890c6ca8a4298c9512c35186d27a7ea1a4f50d36aac5387ea1a9348c4c244a323d562348c9f50d49abc17c951c6620ff4d0fb25a889f10a47aac434da939390d8c85465e4f87d49682a108f2ae82917ebd58317)
(k 9 14 0xa913a853a44ba3c8a82ca5438a149191848dfa86b152ea309d9484bae45792eb54789716a4e92f35518a907d4b8a6a9cdab974a043152e08197d1562a8c2a5ea6882fc558a858d8d1152579446895e971ea689b5fa28d1b2028f26246e6aa90a728e5228e3646caf21480a8d56c574a34868958a89529ca0ad2389a646a4cbe0ca4a8e293234da25d1e12646a8285049bd6524b5355ca1a21b594d51e97091504a6282731fe37237e88d11b2310a15f2922a98c6d1a5f094c55266d07129e525ca5dd2b115a4788f2b55618afd25e55a36ad498ab0874592655ab497a8c4d6022ad22fd899071bcd311347aac1c491949fa74a0e28a7147a4c55a0e8aa8d5e46ce9246fd41ca39ee6f08f3a4fd39935818e93f6469f04bbf50743b4c398fd3a4a610a7322e3644d0347aac4491b8a8731d27ea5cd32b92f3f4e922a8f578fd34e0e932465590724e5e455073bd230aeab1a677a4e824545f25c8c8bf074fa8d72315150c51c527250579c64a8f202929312f862c962a4ba8c6288f5c8809ccaf10a48a02a3918a8ae5014bbf43691227ca929e4e0e6a724c8f818429129f24dee11e895793f10b235188f0be53ca4b94bba586bd))))))))
(br 129
(br 97
(br 141
(k 9 16 0x262ff49d170e98ba0a7c8629fb317fa9c8e92526288a54a786893c15118c8889aa47a1b2f1fb3180b3c74a323e64a46488b4662f704296e8723c7ba2d3a0d145a1552518852dca35385195c8b8a373a9c761aa4c4c57bc8c29cf78c898c461ae74d83460a8559cdc14e92b3e5233cb3137379924923294a8233d373de9275166b78282dd461cd4e3b2628aa6dfe2dc8f28c3b09d5bacc9b7cc7c4d8afc9d261f36b5385bcc4f97f90d2525597b3110d588ab29d0a2c4a929d6f153e5ce08b88aa5014648c87f23c67afc9c345194e90d42b9d9f2b23a82a220bf111357b87e97eaeff0bd5596a5889ed5c36d4c4a58a3de6b4b42946e798853bfc588a9225461594767b5726b5318a9ad2d0ae78a911598b52c473a6ebd0c573a74829313163a57c38cd4c54e9014c4c55ea8c80b54fd7c85b19c4fcb68528c4f555368f928b294d6bf27296f70a997a4e24a86ac48526aa3afb9d9f13)
(br 149
(k 8 14 0x67b9c498d6a725c5399e4a4ab73d5c98859a74bd8c83fe9aa927ea699e9d689156299c2a5a26293f86cbc589664b891b9c73ca48ea0a94a46b9ab8a711f1da5e5e29cb325c4750548d7294d5c445ce4b8bd129869b49753cbd0a0b94d9564053ae70a6a9c2354e9768bfccefd29a2c44bae60a13667071588bd5c8ce977fba433eae25e5e136b9274ced50d54093a5a9313e4534f98fa5dfe202355118cd5c8ca22275ab276789345494be4589354653acf22a7c893598b126a9d67c4486893599f2fd73a3c0ea4090a39a5e3e29a812448d5384290d368e6b11f29d09d32839ca54d38a5d260fe9d07d8fa5c4fd0d4053a494749c4b958a4c962cc80a7533071979ce1d2712e5fe9345898931534da7c91f4bbfd36b7)
(k 9 15 0x29d9e4b966fd3a4749524c46a93acf25cb37ecbc9994e8f91967854b3ee645ce7117499311f59f1135413aa7678ff4bbf626a304451d86875496529ba4492a6e8fa7566b70e98f8fd13ee9232489014eb56ae0e65ca4453a74548874e94e8508d0da912154ee93565e27c98a7e405f29d478f543491ba488a6a3e5fae72321c440c057a4950129d52cf519ac3e66a224868d544632cf99886acc475ce4384bb4e5239d7b311fa7a85ec460222258bf44bb4e1acf9788f28c479466b16e87acc749aa978fd444d54a8d528c8f8092f3592f59d3c147011ee23d9f258b86b0977a8a317a7eb5602cf97dcc1aa6b978d526711479465bcdc3fdfa2cdaa4794713a5a2c2cdda2cca5cc6262da8ea629d8c92339c4bbfc5c9ce7fa15fa3dc8fa46ff74874a02f726e8f8fdaa2631313b191ce44dfefd1fee9048ce2e926f015e9013a572d53386aa23372664466e1d27ec7d2eff059c466ee74791119c449f2a713753a3e9707fa36224b875415124fdf217ae924a74dee46f7105889f2e75188c86d1ef7386a6215f8ebde4b3f2523a925464929d5057bc8c0db29988e94964733040c369a43622282752632992cdc7c8da54d234b837ca4630752d84bcc5153e4c6ffa5c7d6e9b24e8991748d1944eae1fa22c7f44cc459b14474bd4481ac77abbdd671924f0d888892347fa147b88d22e6e3f748e90fdaa226c523299901919194064e0cb2789bf427602d513d2f48d919fee9338fd3a48ea6a76a2a315f259886ac41fd1ac5889fae70fd1cf2558b3d1e434fd22e26e6b91ba47c9354c486cdd1223a8ca6a89929fae72022f5d24049292ac57c89ba63112324de2244444e231998a1480953316273544bdc3d51943473c4d3a22efd22f2554b3d46ab)))
(br 103
(br 122
(k 9 14 0x2148f1fec1252589357cab44691e3e5022d4ad9487ec5ca77fa8c2ce5e464fd478f924b1d4bc8e89d94acd6e4d4fd29c979fa971257ca3a2d6527fadd465b21a2aaa1be55a0e63fbe51d838648d246ca4949a31d5b9a62527cab448942474b14eadd6613a50d6b2913a2d4a8a74d31d0adaabe486b242d4d1a1a0e8d51cec26b198b88d2c5334be520e6b14d45b90220e5bac53b2311741e4af908f3f4a8a6307096b74ec7451851b24b17e8a1c5c05d92a74b525cbd6f2928622f352871d608a1c75faffa58a7287173dc4363a7cc1c7f9dec108d94848ca446b463a3452958ade768b107588c18e84aac4a32b65216329474469a6f94793515a21d62fd7faec4e9925091e26aa1ac492be55a45ca19134948ea9cab270752463b193bd8248c68bfc9188b7f9a233d5c479a3271318ea9c19319346864651f177e9171253463a3451b2327a29d25b3c9c94846b463b3b0912864a475253248eb051668d0d6eab)
(br 127
(k 8 11 0x304fd23a14f1d60905122498751a5571d5b85b9f6232b11b49898bf51b5184c5fa3ea5c875d856a3423e2efd22e689a557131338a85b9aaa13463a06976ab42ad824756ed1948aa9431b849431ab552aad18894b08b53c6c548a755962fd1625d88d55b0452d4e4ba8ca6a528aa2246c95a7711aa8fd91ade62ef13a54962444b17e9433b51110eb1568ab22d5707355917436084aac4ad285aa2531f4cd2b15a588bb2ad2aa4c9d1e55d3b276a73dd4620c34cac1f46a9967695a2c326863451a48c83424d134aad6f0d)
(br 132
(br 72
(k 8 13 0x735ea8c6885b3e89d9f4e6b7222ad0b7258b3958bd45a3c28e4a6888f0e6ef56ca48c9de5b8ad2dc1fc735bacc49632a39d8b720e1de5b5ba4e5616e88bbcaa8b7a5a468cc1d169d1622aa9312669c4d5a2569dab602d5119479aa2329d5b81f53ab716ea1232778f9838f94a65608da5cc4a11aa7cd5626ad49846a84589aaad698c923c20e734f94285162ad1274e93b4bce6b759883a0289a3491a6a82c6457ce6b70aad7e5288a3aef51c6c7791e3bd01428a109d73a8c939ce8f92a2211aa15b9aa46493a2e2347f73c4c88bbd5aab)
(k 9 13 0x22686a52ef1de274c986adc7ca52ad1928e8ef949f3250a37696a5e8ad4784293b56bb4c986851cec769f28b4ec1c778a39288f5a889a3d5a16f2b13b52dde5b13b77a2d3b110a12d89d27d6611aa11929f5d8ef45ca72333b04b7391b13518b746464a22ef4588ec94a716e53a4f2b23b0723a88bbc469f257d4b73c4d271b1138c89dc951124a4b9c56a12628c8b40c653a1274ee4a89c444f873c4d07499c55ad51de47cef5b88c9dea323c77cbc499625693146c1cd64cc80cbc9791e3bd6e29c68ac43294e27a760f4b4586a8a720d6f0d0811c5ab1905196eb511a4996ead6ac044e95a14eb52f4ad1669d5bbbc28ca75a8a758858d14d5568afa0c5b91933a2d3b079d8ad3548ba8cb73bd561de1de53d3491d264f6325e4d4b1a4a8b5f01c5f33183898cbddf4b09393abe2f45b8bd59a74ad77cec2333b538932f447b4ca793d3e36730b72d9a60ce97ab480a26d51deb71262b49d39c1e7623280b548692f77adc52e5e9189d232d5436770745847ad4b121a4bdaa47ab5761deb513a569053e5431316a588f950b4c24c8d56aec86a9e25eb7779233e60e8b1013bc5a9c53e354f92c55a414f950ace3687))
(k 9 14 0x2232520e88902495ab01222949024ec648888cc168a2222864a936acac929a24f892adcc13554224b5522319569055391749482a9da6494d159c6c8887eb243054f0514f118c88bb55118090568aac1fb1b98a2e354329428b11e6acac2868a6acec2c4ca648b322c93508fd34e631b9284995645b553d14f8d91b91cc43e931156a92c4ca4a52b1671b2ad92324d550c95de28c838b329d6e4a54649507444c19d9cc5b85194f119d8939582ce4ab741ca29cf1120e5bbf5169d08b45d2525925446568f2222864aab8c8a911eb31824ed1b51a3427546932964785d2365208bb9adb051172320e779ce36b71194c5fa4647511b19e568d6088c8a1929de7526252e9a8d5baada31d12f41e7629c5aacc508c12b56a53a4e3646c345625a868a15521aa86bb55b2f1da5a9a68f05ad565e9dc1d76107354674e91eb309d3560e1fd1e0fead0593fa76369315f4bdce2743e4e74e90271102a91ce45dab199da8c4e91e2369d2228f6992f0e7958e752d5a8f1423e51d7b87cab5ce53c6d261ab191198b9ce7e91739e223f4e76ad2c3e5264a5ee1275f73c6d465b08f435da285193263a304ad28e523f60a1525720424e5669a3e2209388ab5aabb3e856a4c1f5021a2714ea8c51b544988f59cac24d5a40824e22ad4e8936a8d3478d129ce70a1929aa7ec5c223194e87d409ab3b5196c5381dc8f21df28ec94d15987b85b73c94a734546146354f95689abe473c7543250e78ea0ad10c92d902a749c6c5688f7e8de39c50bde4a182e7688c11f2ad2365b24e469fa67538234ba6aa0c569fc2f931418dea30ad3f4b68f8baad2313))))
(br 115
(br 77
(k 9 17 0x23a5991d10b2998c34425665051d2f6631922a7c946454f95b877c8d153e4468ea2c517312528e9378a9317ca3ca324898ad48a9f24163277c248aa0a48e3ad13888e85ecc633410a1262bd3691291c248a8ea46a0ad142c6c3a891c7502649154c57a474b13b4bd17a76c542f6522f63a3de6a768b149acc1565ed3d5f89be51e3b50d2020de2b9c566bd5180c92d4eb29869da5ecc42f653090ea435624c57a76876bdcbe1f5673b12268942389415453a07136ca4ab17b1b0bf3b988f72f64624cf717a71344434ea2827555a85667cc756f25125848ab24c9aa4af98992911e870b5ae9d4898c9aea34468b34794616a5f5bc3416eef5abb6622274b50d2b21b3f10d4e98a2dc715a9a27513a68aae3b11246435fe14150c944a67e50647198e8948b9439566922294941549427523491a1ab10a391bb48da028caf662fd022325449f4b58e89ac6488c944ec5bca61a809b61221a8cc74869418c92580cec84ca41ad418ca02bd9184a5230d23280af42126586ac41f4ed89a3aa18a8bd43491c0417b193890d3bc3a9572550c742b9271359b5446e622f64a237091929e8b17e9da1f4652e57b31a092513b090ea469da494ed86cc6220fda08fd0f97e9d64a10b51172fd769253f4b95ecc43b5722150e5ec26460a16aa1b2b0853554238dc41c6624c5da2bf495464a2d49d262356922748dd7e4aa12569196ab9a09d492a7a494b998848c94b9a0af63a474ed2127694e1bc31a9e4ac9172808a792af4929315849fc954eb717a6496a3251d8491d929314551d26325769c40b9a0a063a0ff0929d7a4259226325435da8516a61c6722cd62f476a4a7521cfe2d4c90b98ea4aed5db567707)
(br 92
(k 8 12 0xa5adc8ec6c4790547636892264643ac742b63329233059583e95b193f51d8db0413a512a2758e892a2e3ac7637070929fa204916aa7c8caf4d62f41d526081849fd7b1b838829da6b0fd1c63a0eb1d416369310280b55124a424e271d13e1f56f3b1fa075499c4b78ec6d82a32126890523284cd51d4ed4626aad06748b546a9fa29e368510d48adcda4749a9da3b61a8cab45886d5e8d18ec6c5657a8e8a376844c4e6a3b51d5bc94539dafd9892922e2163245dfad50853f6330514e16e7568c74779273be26ed60aac4d54656840d0c7d40458aa30d6a89f1d4ed2c6620b17e8bcc050d6aa7e4607d3a87d4084d6869f28c7d6ac64ef60841ac49f119a0898a4aed8b8a32163a9310d6a92576a1e0ebb)
(br 127
(k 8 12 0x16e126a72ad831d0ab60c44314b68d86497b311f45ac6d462b4a1088ab4fa455424d6628d0f98d93188aa51615a468be7cc44284d14698ac155c4c5b86d2f4abc7636163412831d7e8ab10e55a26221ac8b9192918a688a32ae63116085e9ac8b2acbb13d5261224cab689314f6831b8abbc6488b2ac5597d6e4a4a1bb55a7e8519d48729eab1574b176458bb42853aad6e5f888fd0fd35a8c6a9fabb9193116f293562b0d)
(br 132
(k 9 15 0xed324bd17a8f12938942b72227697a891196a96e13a5e91a6b2254723077c6c8f35458add16558a111a8951c54f90b7202d59d8b755acc8d95f45d161aca716e2549d6485146a8c35ace770708d2dd262dc932525e8bd779ad4627c2756e4691913ab72d88d2044697a205ab1935a8e76234a711a4f86a97b199d9ac4a505a188a9f32941626938d856be49bc1c57d3b2f60eb70bd838c9282bd4163613a810c240d05ab19111318b311b079d8b394bbd161dea31da468a340a84c910d7692946ab42774383a32d55d9f411a3bd7a6b51892a27294980fa59adcb6234649255ec64d6a39d8a708d20b199d9ac45d294168615b2941626938d845cbd838bd98a1b2f20f33202202d52bf07469de5bd2c41cfe5389bdbd630e25b9df4b3984690d5897a7f29c9389c6c13b192354621b2517a1f53b072cd6e2f4b12355a22b014344cd6f076aced162b4d52dc928bd5b889cd55b3117a6aa22890ef2769ac4e3692a2220d6f1507f56be456a2217b255bacd56911a2598989428694453926559b6361a2ab2cd1e46cf911e949f297858a2c938d9b4769f288a2445976b3569674645597641c342b6331524e15b354ee32b36a813ba2a6286a36a2565413b5117789db56328b11a8caee0e87)
(k 9 15 0xd5304ad21a929a2b71a238a4a4c5df1b07527c933e9a2b312524a88cc488accf9308c168aac3dd6e4f9a241d0d2871b21a25319166b792ced461ac8bc1c92c345b94216e60ca54f2b0a17790d53943928a3256c168c6d262dcc149494a36519494ed6e285aaef0d546e8225657ce725a286b29c8ba4e9629cd59dc1c2dd07a29024ed2341d3a47c644ed6e52e226ac351611653c6453c349291924a3aadc8d60b45571d0a718298ad6362a56623c7693130666671aa2255a7f558304712b636931aa4c50d569fc67458f717a5b23213b7b92d1a3e4814c57aa3111628d53050713a8f0afca4f94796e5620aa13e494c948ea526889d21d6a4b24eaf96e369322240840cce3220462a33315e8f9222ad0ca40c1c8ab54c146853b05922b4c1354a313a465ab07060d7e5623ac1979059e907a2894b16971b49a2cfa23c7d3442f4b63447c98234636f725a8c5192f41e5623a2b6532520ad18da4c519072ba9abe55a608c1648a31f2ad499073e462b05022c4933e48ea23074e8ad2664d4fe7baf51e2850d0a18acd450a1aef6aa2c23ca3928bd4a459a2b3528629e6af956823535594bead2cc11aa756be6223bd356a88ec64ef116475a28d60aad2313)))))
(br 105
(k 9 16 0x7aa3c285fa478ff56850bf4ad111478ff56c353eed10d8d85cb45fa29c15736cf63709246b9748fd2b5da09b2128738c1df243421e631b2528990d919f221a89a1e62fd09f91a2a4bab5feb11234d9727f8ed13e670d6989668713f171259185ca4e2f073889b2e498bfc495194050e4f9ff1112626d3e1b4b34389f8bc6c4d92622e2f074289b20e899732f3fd1e4249f3b44f883ae52717226ff56af4488a08bd84c1d3621a4ac245d8d6b90a4a7b07458b15dc4c8987696b374d8b3494274b3286272f46cfe26d773b438a69f32723a2c61225d7215b0922ab97488aae5de2e42f6570983cbd26142435231d25e0fb3b26e6e48e3f094f883a367f0ad849726b47c25d72bb8b850be48ea2a88bbc9188fa5c7e4dd1e14258d265f0d7fb5408ec466224e2a5b2624c522454979ba0c1da6ac266eb39d9731373f87ca454e3b07abe54e4447abe66e3fe3e5b24c4dcfe8face3610749a3e7d127253447ca9c769f225cf9978bd838a1096978f8928e32f07d5ec1d261cd3b53c244b90721297498a725e0ab9958f52e42626d2ce769d20e9d838a0f0912e82ae656931093d4b98aa0e404f57ca9d16b7)
(br 119
(br 127
(k 8 15 0x10d4750926f1121a4a6228e82de571147450d0d7e8bb5694624d6f29b4a5c5d87e2ecce504458bf571625ea9e3629cb123aed0b1459762c4a0aac7e506368505d937415897a677e810f415897b1b0c5468d129d3a5897b11748ab12ebd51858d2c11ad12fc451d16a26da226c2c4a1a0a4cdb1b5bcc41fb1b9891b949274c49788b26d6229d5629d335bca61a4ad4118b354a421a8b589561f4bb2b98b3188b040fd4dccd6e1ad468dc8c5da6e2acbb568bb136b12ad821269714e4daf4ab5185597aa78d82c4a14da364dd174909321d7222c9b24c632368750d05aa29c49c6c2e488ab4c64c494d0e368b28291a6eab262918d19b828682d507550d34bd99a6d6f15)
(k 9 17 0x1091299da368723646c4ec1e769320e41e4641d261cd3e9b1360e92bcdc74a1e1213643a254eab13a275622d47d0fb410c12bb451a1412b9f43e8e2b50b52349f38a9d7a4acab131495ef3b04e9f6624ee1a435312ce4a68a6e3a09b8acdc4d9272b0bd4a4e643cbc4b8b159cee12b725e1ea9b91894a232f136252f545c8c92a222631b8ec1ce23f44d91655bd4a9a5229298a829f8d87bc6d571d11621c4c5369f3e89327cab84c450a27cab1360fa9b2368b2adeb23609330fb2509d5394154c9329cfb1103ea6e4a45bd41cc9d494fa4ecaaa8a7362c24948738d84f1cc979d93b5987ad342cce7290f74b9673b458f50ca21542915591b48c276b33ea4c9da9d334dc756ec90a32b6aa214ad9d816a86d565e8b2ad0e15a11daf9cc8783cec5052624ce62cc838b356a2d0f2f21a28288ab48ea84e6222ad25643676a1274fab78480ab44967254342bcc622853049199c8e83f8e64350a939d843442a750e4fcc6470728c4ce628e860ca488c7409e9d0e6a183966214b160c9676b74d85048aac65ead1362ed3e50527072521573191bf486a2a2628928d56c1045cbe2a0fb154c445b06520fb418eadd72ed07d9da4648d5641c4460f3b0b322e5e870f792a2276aae260b73e94248d4620e9313b83a7cb745864c3491a82a155a44869072cc9da4aa1a0899adc9dc1e322922374950bdc2c67a28683072825a8a17ba66b791a6e3a16b1b0b74b8a0c751983cec4f91d3b56ea32464752948dda9b182031d05271d83883a2a8724e5e2335f4ee4648c9492986a333b2831d5ba2c2de4645523112c176aad72d5))
(br 127
(k 8 13 0x1310bd38ca6974313152e86b708f50e966b11d435826a9d220b0d5bcac7aa271b131889ea1ae1a898f544e36a3226869133d6361933143622435aa434a1a6e98c45d248c7c94b98d0c25e1b2b5ba2c74a222dc8ea2289a6894a228e82f91d5c9d48898e82b79890d4448690d588539730d5bca44a61a88a3a6316e468a1ca61b05608c122206350cd5ab137c84a56ef53a6469b131889114d49898b1d6091b053d25318eb05ea23b11137378b75391d0dab9535dac1869232530d445d2ab)
(k 9 14 0x1317c9d23d5829b136bd050c9549404e94db546a8f58d8f51136a98d171720e41d417c9130c14d9254757307769134348da0ef56491341c1425cc760f4121a30626494459413b4b54dc760f5f6a86a8b960c360a0c9518ed32447be4fb133d4494e95e9dab90f5a1c6e2e9320e479aa29d2545e365982772529cd645c1e3a4051941493b54ed5c93b3048bc6dea19c7697b0746c8eb547c9436a8494e2f91252d63ad583ced369f2468ca0a49496416568d92534566276a32cc29e1a8c8932ce4a5b21a46d4b4ac6acee0e8b8e88ea533b46c9194394a2dea2873b20b1b1da3060b2b28641d3148e36a32769884ee4a8ebb60e35505074a02d5b3cee468b5c8f501c57a9318a6392894bb5411f3258fa3699c7446431a36a68912057b258e894a349494b31a74f9989eb230609f492a850d8e92518283c35da09d16246c36cf3116757e4b078884752e60c360b3b4dadc494a78d92529e22214ad2dc8f8b8c9415118c82dd4f05868a7445250c13551141a4a232c1182b753c363a11d60b246096711182d51824c6226aa4af98986f11d48daa2ddf3251825ba9c4796e30626ed4d88511798a46b7048a9e3a44e2ec17a82823ac6583051823a646d50d50dac186bb572ab)))))))
(br 105
(br 127
(br 141
(k 9 15 0x1334241d53e28ceec31524f83393e639ed6214d509ec3da7d6ed11295a846ca5a24c43acd43bca586098d6d6eb516ec37cbd41ed1545d6e3451516b3108d5493a8bb0c56b3e2228c8f11f23c8fa35524eadc4f56acf82898c5c49e8a2366296ad49693ac37c933292a0a8aa119e8a863cce9b1f11a4ed545093a144cf45cbb568ad22ea10ee4fa2e8d2ee9b3110e33d493b8a14c53e2862f3d6a84ce9a96b142d65a8f048a7ca36196b550a305bad8a69f26ed6354b730c27ce2b5aa8f947cc57b010f92627c9ec3d9f3473b8a326d8f130a18a82850e853f66207d8ad54405114253e45546c51264dcc57a2433d22a454fb490b5aa91550c04998bd10ea13e9275a89f28e2f316a87d1dd2726249c5d9eef06aa0a5e8bd142d5a6c5521998bd354b12d517968b135482d4c2c44990ed52f642b542447450ac5262c450b550f179e834adc1f4d6bd2ca3463ab10b54d94d16b534995345d0ed516a8bbe6621429312a50a1c23c76404d61ae2eb70a49d53626345079164de308fa95498b91dea12aa989429543b568307)
(br 131
(k 9 16 0x162d112f090ad88a0a22aa16a887588c5242ad4057b3307da0a1223aa96889d284ad8b87ca84ad6788bc04498849a47d5bab421d123bd01a08878ba85aa4244b6224b537a8c5c45d0943a844f5418bab44b9262828543b45624550114721444224f99ea031715e315015184b8f248d153d11b4d56c257b4b1110b1356aa82c9c2c622a9998424a4b45632f4f4589ab410a6c455267893a2aad285aa20aa0c7c68d54a158cceb607518cfb4142447552d10869d49eb516a688d13a8d121268bbd0eb11724a95a1faa13e8b12b4a199a1224ca15ab54888a1848690fa1f5424a93d6acfa59ec91880817ce34b98af413e96d55a8cf11d9baf46797b238481d51521cf6414e2b106f7798e284cf2790a0eab92862ad5162848b91f64288834d4e024052118b113aaf6669b17a1430967833c9390cf4679272d8b88aac450a1ad521b4d262bd9785a96218d7b47899411630928256952284ad6a8d158898a03095e9ac8b858cc612cf9186a97b01444888ad4456233c56942449f4692e5aa26309485115e850b5456af4b130d2c5060a8487eb5423602bd9884c542d52c61a436228516e1723ea85aa2b57a28563151015250d829314362243486c459e5891544501223315eaa6668b1172233354889a2ef95089356898b451710e5a887689161724995b2d8bd2c849a221e2e2e49ea62712b51723136498a12e4ad4590f335889322ea0a549b296a489b24c8b5c88b45d2ab10874dad4246cfb387d12709318978b8899ec9345ab5aabb)
(br 106
(k 9 14 0x6b1f67b214c45254210b3398c741f55a2c43cc84134d63ed05721db49508a5a86631505a9f663110b119e9898450a145888750c5516214a6c553645c875d9494dcaba6c5c92abb918a4a432314297c541433731893ad5334bd1143cc49b9334dea2908b5144a198d369654493c25212432315a255621f542cf29290c54438e60d236a2c73126831b8b9126b50f6a1318b12e577319dc34679098a93d0d633d43358b9154440c68927e134d2224269b318f89d2843f2128f5ac5aaec848875a9ee4e234a11725dc8452cbb908cf3e64eb50a6cc467c364227ccf13f4d8fc244f96e518cf4588314d77179d91f0bb8f91147eb68903dab4a1308b731d174286b0a1b89ee4e2b5773108b4795a2b49b28d7221ab950c566614cb733d5b15e4252e2cf4b5195b5b9ac3398e9b18684884ab56e47d8e7b2ec5d86f4d84c6965d9ac84a6cd220a8b136b530c619362b4d615b4d3dc26b75791c044e94245546254854550e0b5989dd47142873d88aaae3b4ae43bbcc74d88731c485f221443d2e622e4b12b4a18ad1c14228562850c75694261988ad0f643a862b334585895a2af312550e8b45d7713)
(k 9 14 0x6b1ec35a66b5856a0d3723ab9a58ed9dc34ada76186a09a31547696f517a22eb622c4291a7b2f66610a8fc1484a3ebd9dc041de86d2d3b4f88ac4c89a5d863bd135e886a7c45898a2a8b2267b9dac445af55a2848f27c475055c8d6970a92b6527c845ca63af5266b5937474ed26f4d26e345724dd1729a5894c55319dc356f2f03dd6d8607b588975bd6da22f4cf17a2f52d9dcc5de13799d349d8b12de673109b9b84d916b19db3e1a0bd33d872d1865d8c33dc9c62829c5cb55e8b56788a8b3310f71f5bcec8f852d871f048af51f5b4488d8a83da342253a46b0c2f88f44af663338085a95a4c5a27b099a2e627caf43e417a8999cc5162a486ca5053db0c3ea024ee1a56b3e271111f3bcf62626721d3608baba6e5bcc41370d58b3eba2c458b3d764dc2c67a67c5c67bd4569726184bcdcc388897a6f2958c348ea2294a9a172c32c4bd12e3dade6267c7e961625ba5c5085eae52f4b8ef5182f52eb95bd2c2e63e1deb11eab7ad9ec475ea2dccf15794ac61a8b0ce4b98e779ea86a6c2553e25c3dc3562bb9184ba74b923e2e8f688a1a06745aec7b918a17c833a2c7b15776a1a8798ac496a925698a18e9b1128b98af44e87b5690d58b3e26fd))))
(br 119
(k 9 15 0x97404a30a398a031b0b93598afd2362bcd7071028d93149c4990e48d37079296a2be2e27ca29f444c9459ab4244599ccf62bd0e15b3b4991b4fb16131121221a284e709569272b4a3032a1d627b09f44d2b56c262248caf1631d0a1978b12862f0910f137ebb410f4b12649c50cc50f1b97893a274b16b98c6e2e22c9b1364fc6c63a4e7b919310b32982dcfd319793126cb38da1c48d369f13f10e4dcc636930c749e4a4c523998589425721dda7b9d857cec4d9255789b1167b5cc8c28d5e5346f236875cc5e0227c142875c88589cbc5193626d3e4744dcc5133dc8c146b944e464752f177e839c742e6562268b43cbc17b4b4d84bae45ea6caf0afa5c9457cccf7230e64b807a87a592e6b5788b98a3a1174b89c5e0ed522245daa4460e147232224394f1b1aa3564a88c1d3614f1b0539ce36912c41ce3613128637254dc1c162a78d892c6e0f0d8e91d28b110f62971148d36d5076a229b4e8b31f5316abf4495da6a87b8891b1da7b4386aa9d370d8988121aed146b525224a7b27c4ae4a13f559d9a6221cddaad1660fb1b4f88d9f5461f446ce69156af426e8dba522252889c4e94dac61215b2920e5a90750c75eacf)
(br 131
(k 9 15 0x2e491923939418eba40e725424f648c46e1224673929ed422853109b9192648c7343c945da3657c5c1ce5e918738b90f0938be42e60a46df2071498af44cc73dbe65e54c7b4141f682194c58489b274a992be64613a831728b040abd132e6968da8c45a1c406124ad5e1fb2b46d72938baf495a4a485722f4f99885ebe6124ac8494ee98e90952c84a268b26689aec849165d88484bba57243a2c8e887848e9579ae962e4af0e62bd7b0995a4e5e1225ca2c5a972588ea3f5015e875414e69b2262c4b34a8912e54217ab908b56c252e18e9125d5e2d41ce4a5a9d50510a4baf5367b9183996309097918a740ae429c2054e979588d5dabc15ab945839a44b944d4e11d244d74b579bc406124cd0929713459098d85ca9c89a5576878bb5488825cae0a0e725236a77c83a97a8bd2c2f896344a5bf4e61a29329e4f2b24e45ce71b8e85a8a59cd5b110871cd6a122e958825e2e7322e9156b5429cbd3e81ce4a9bd2c27b1739cac8b90f1b50be612504fd12e425265388ba5c9645ca124e3648cf622e91ab44ace6a745b545153345a365042c53a4b9534527aa6a8aa0c9e57055c88b1255096a4ed2c4e8a1a693f2cd0f1b7aadc928e9495622c5256a8b12f6222a71b0d254e37257c81672d285f3251254151195a9e4e24e399fb252363a51b39c5c58858bf64a9b8e83e4d55aacc59a2e9114b1edf27d095be64a9b89895a9c48ab44d8a107174a6d6210a3a5629b6ac8c58839a9dab17048936e95888d50c74354516967356c44449622627d5a85b9271b23c9ea0542f9848a722ca1176b517644d2527490a3a2864ab5a5be5eacf)
(k 9 16 0xe91db0d404f50a961a0d7319e6ac4c5b8e9408912bd13426522dd723b58e24eb70b92bd0980c8c15e429dcb3a3c4dab5b0c344a6221a74c24f5678619ea61ae843c241edaa5bae4f516ec3428f554882ae4c33d62a2033124a80a1a399254050d42c24f510974909809eb5b9182150efd2f4454f943b54275fa6ab0e268b00c791af6630188876a7c368b93d9f2c3088a153a58b3c9488697285438ce63c8dfa10e53b3dd29b058c35da059a861b094045abd56e0cf2de6e2dd3b018883f2b72f13e6713ea390e639ec0a758a45092e60ab70a7285eacf7484ac344ac6417248ac67a122b78fc14262871ed42f90539354fa2f274888d0a19a9668724c5a9ed5e2d4a716f170a742a2d7227ca68cfaec5e13016acec57884a9daa22e80af4f9212ed07e4265ed54982751f110f953bf44e92f53b5586202ad13684ba425ea78488549d2261b559e414f91aa35459a1527488b33e4e7090d13689d7cb0c405aa2760ab95bcac3d5864251330d016a90930d134059e29c61a7e0a4c44dc046196ef57c86a91145e6227d86356130115b988e98e95b19eadd1e12fd3e47cbd474a027a8f930c74b3e6e354f92022c5d2cf538c3404f9246679f2244a159c247cbd56f6f3984f612b110974a2645d7a1663990f092e56e2e50944daa0b1439370914f136789f2c45cadc9899ea761bf445d7a4259e2e5096ac04f54282267b5e99e61c0498bd47abe5531b))))
(br 115
(br 97
(k 9 15 0x45a2b1323e33d1589c1498a2a2a61aff045516bd91891aa51599a97011fe80a0a42495a33050599ce4e7bc3686b702acaf93838d2d47137c92724ef90a59372351af60219e98a1a852ddef25101112989f2404cf13a54be69713519153fc7ca03230629ecf9309523e47c9fe7ba5c4d5e20a1ed572b105959567f1137c8599f3133dabe4e089558894e857946952864acfa8faa5a305089688a32ae62ff1525a98a2bca32628b262ab4688f48d3b0199828d568933c2ae3256e028f9ec46652136a367c8c0c591a62a92cd1618ccf4d886b3c98a3262acd561568933c45956a9518a5c3486b3c4c525a5ca451c4591b4b62aacf7137bc447ba3e11151c7c22d5246556f798845956a967880a1a2acb14444aaccf939c9caf958f70a309b2baa652214a2aa5274e8ed146bd5cc64578c951c344a8874e91a2b2a08a39aa757b0191bf48e854c766214e51cc439c563e0ab5494626d352a517311525593151898aa5171589851b3c892e48a846adc85548a9116a350e262247328e3ed10a94483eb4448af62a28cbd24e9d222a967c645651d42888aa5461a2a3214a1c459f0d82882c648cc45232268c8a32161acf135476264b51d8891d296a9c461b317b88e97b311472517a4e88f89b15f24442a662f905d548bd08d175531198851833a1c629d6b6a92f646122988951f622a967c6433d3188c35fb1b)
(br 93
(k 9 15 0x3f4d5076ac4b56ac1c28ac17e9f2304d58084a4ab60bf5de18a928e68122e9343418c934a8a2c5d1ad583abc356021daab2c43062e937e89b12a4d88326ddab10b58e91d76896bb51d8b8fd82a4e0eb90ad1ee224c5aa4451f435fa2027324d8229caf242a29daa0a0c8296a435da9383bfc35410b1d5cb060a2e41be8a8e972c133c5cc7dfa2e433d5a7ec25de08956b54559aaaf13108756c7c8bbf5aab9808fd0ad9ed3f1120a11b05608c508b43ab422e628d8888aa4ead2628a89f60a35ab0122a23b317e87d60bbdfe23462a4a235aa182932228d24ab139d145a8ed284b13984aa32ed3f5ab090fd6aa822a2a93f60a4c464b1476bbe2a315059081f662a90ea27d0ec588bfc7e843a2efd6a91f10b193f60a4253149484c65dab983ccc7f84ab543a99246846abe523258e304956a8d55cbf6324bc254831ee86d51516abfc15a8d35662588d52c52a928c912ab18488509558b5572fd8688d1fef94442128d5793628c9b12a9f5cb560227c212957eac4768a184a3457a128105452aed84c344f9454255e1dab12d536d516226c9f6a84dac47ea1c9f76ae4969410e26aad48691b091094a97286bb6a22d58a27a2aea5dc662ed15152e630910f417ebfe0f2310d3e43a91a6a962fd1212047e8c992a84718385a9933124a7ea850d77c753611749c750d1194c5aa58bf4214a0adad53e9fa869822c43e8a926d029f21c4d9fa26e3a9383c15720853f47ea3543051930d1314695a33c8745dfb0715a2054220e67a7ca1649072c5724d851b3cb913546a8450b24e6ef8487313615b414c5524cd0915a21d2a13f0550d05fa4752124298a82f962c1ca4a7a8a846d2582282754ee0e3245888e9cd9333094ac4afc24e2930eaa398bbdff1b)
(br 137
(br 81
(k 9 13 0x8c9fe77898a3519262ef84d5c6aa222331182ccc7c8809f2af9a83dabc7d4682d9bc355114a4fa579edde0f6ff4045a8b976a4b074d87caf4245f27fcd43e87b21a8b0f67d7f856a4444662a19f5f28d05b3784460e60a34ab4587510d33129444facf3dbbc9f4b1314585ecc5da46c83a2c232d5509ec908ff98af4fa1df4b3dc779ec3be12ab09333cb6125a5bbcf71b489052ad070fe8c8a1779ed7248cb333d0715f11b07318f65e87b0bd838ae63abc24678f71b17a67bdd36850c64da76448451c4c93d9661db070862b99f11a581f5ff11224cf082bfcb93dc1e661ec4687d3d93655c45ee4147b855c75ff311decf0b53463a524d182c1c17ab5988b54a53556be636a908d28481319263d8d54d450a1a8d9d8c1495564d4408ea5588d224a13dbbe960ff999ec27c6c389423fcf960a2c204d118e6a8671be36a182c649987b8393334636a91aa3b5293551633d292f4d5a591d4a636ef3e85697b1b0aba998e4c498a1b5f45a3407d2667145af60b191163da668393334636a90ea23b1b678759490d6a97a4252555bbd2242496a62ed192324bd849a31b1921c57b25122465015e94f494ed50b553715)
(k 9 16 0x20e608a947892a3c47ab57a23c871ec8b6a8aea2a8b056c247ca0ab53dc9c80894a3df283d2d26af1f2849624390507d7cd2d262af1524d16c711e608931112f56a7694b2c43e9dabd92a3cb62c4bd16249c4516252ed252c12522459e11e915ec943e9da2a61a12254d2e53113dbdc4a5f22a438a4b1525a8ea4a474c93b4bd0915ec94f63e51d2f4e34b838a90f94788d1d5293dd2e2241cb317a489623b48b508bd24486ac4a1a5c55aa4448483eaf4233053ea4aa18ab558e17258ca458b3c42af42c5661668f1ecea0f6612a485318a907d3b51e3dacd9f112622d4f66793133c67a634b42b55ee31c3e51e22e0e610b133916478b1285ab150f65a9a2a90d1828bd24d124161a11b3133dee858da6c7c8ff212f9639293b458c249392756be47c9da2f4b124436ae4b6245662e55af792845b144cd166889576aa4679662bd8a548a945a3c4598e166a5a6c917ba14458b33e58e24e3f91a917bab622414ff49c11676a3d022e501345224049988ba5b151a3e4a7bb54207b99cd54b44abc344a1828315274f7c88b23a46b45fec708d8885313d4d4c28f8b94e314a12e456a464a2e5daf76094b15f2711709088c6666233092329ecce4f050c7a59192366645c9ac264f01095bb536297254c44da866a11f173b64ef76a9112529a8ad88c24689163459e23c99a12a13462a4ccd160c144594e305a2ff11e6095a23c84ab512f923222d5249c8c982b926e4a3547b3048553bde36ab))
(k 9 14 0x29e6268a4b074341be0e868afcc4a1c1d0d39bbc1268b2453b428b72771917aef276918a91524667bf4f919212a9f45df30720e284bd8a96324b4b67bbce70910a41552109779ec8c9fac10bd7ea13230ea2de0b0739905153079dae417b257e8f941c8390967bbce621a7ecc477c744764a2f6830720e4167e2f5df09428d13248c9233f662bd54807d67a850264882a851a5ec262a9b0a97c8a7648f928825683492e4ea26284ab4b95e860ccd210a95cd060a2674312646cc4456921431d3f4499f4b523b33989d4608304fab7236632907d2667598af5deff24e4d972304e69288ecc45b4738eb05fe49c44439d066293bf4224c15cc143984994650d6d4382c263224a2e62e67bdc6899f058688bc9c629431d09b92cc48ba228ec34262609cd4e0e6b7305a2ff08aab4854984296ebd17b152aacf3987fa14679cc39c55470977aac16e49916fd0b786c95ee1f282905435ee7d3464e31c3b43a97a76c75faf74d8c922abd24c948fd8290d648ad3f57af7578869ee6393b52cc73de4a688f74590d3464e911071930d55c7ea1b1d5198e04e9d4bd8ebf4969fa2c5da8ec45ee9b1420871d5fb191ab07122355430d64848bf4a5c1c6ac057aaf0a115abd12ad55788cd5c928abc05ab3b1aa6499e2457a9b0fd808b73f61b4b5187b26d8e1a48721a838d580d2ccf45c2646b3))))
(br 119
(br 93
(k 9 14 0x1fa1a47b88c4c689264754128e2e15a696387353c6c74a0e1ec476c707498c7283078d85f23a33a4efd23ae910d2855b1509b98a1ac12764ec49c5e8307999294c47b46c3dc1c3069e305079996b5589ac4569821ee1224c9f45dfa45498bf44f8b198a2e22e9f86b05fe45c979157fa2e932121d5175c87545dfe9f838b907b5c8b949c1c0b15cab463973074987b55c241ed317e98223a96a4e0eff9581370d609fa4c60eff1113f52e15a285fa51a5e2e276b9262ff83a4c608c15caae26ed0898af8bc35822267b08d9f4f7098889f23689aac3a8a6a86132f086956af3d583177e8426768890d76a4c8da7c0e6938dc5e0e26689cc486a6289c4444d2e266a144512fd10645ced1ee2626c5098c0cf3b3988531a7c4f92a4c5127b99c1c8391729e364a5213d48da0f3107b5393e41d370d9989b2ac285da7b89b05fec92367e860bb4c90f71186846d46b52364452646ab4568c93b5427d84889a5c46e3a304a1435db074d8c947444cb156ca5ea1271124ee91270725aa592d4c5fa4843dd2e0f131175187d43531136b17e8b1475d21430914331324b183ccc1f5464760e34493938a32632d8bc6dfecf)
(br 89
(k 9 13 0x5e96256c241fb31284fa9296a2c61216ea120e4256e9109f2ac7b48c9c2dcfaa91294c64a0fa9128682286128564c74678b78e8f72f42ba3acf2824c50d8eadcfa5a848b149daf44ed8a56adc74a62cf84c440a0adcfa5ac4498a1a2151583c7536d50f68d8f7559251263e8a5d1e4a2f6131164888a0f1b20ea32524a48d9363dc44fa4456af767894a6c49956254a125e8525f1543a2c2ad8e4bd0e4be0f2519e4450eb56a89307b4be1a43daa8703da6deecf10e7baaddb130fa4953a275624948b1257ba44b18e90f52cf70e68d9f44dad57a46c26e37111ee2c51d8dc945ead4949ea2dc4e8ea55bde3a3dd628b678a5c44fd1371b222838639ec7aa6dfa18e7b26e37410c12de1e2c44396eaeb061a2970d888b723b5d1eb417ea2c1ecfd1fa83dbd8e4a4c72ae1e2bca3b1e9620ecf0f55b88ea629b83dbe37256488b12e9f8494fa7b6383e8b145adcc719e28331b7c1e369b142af6a84587b9467b22cfb132227e8f7518a2bdd0f0c70f6f798d2e0e9b20e2f4ad2a4869aaa13dabddb23)
(br 85
(br 141
(k 8 14 0x952e662fd1fa84b3c26c7bae4c9a082dce686b54f592893bf5a3231ea62942244a95b8fd262f54250a44c1374150bf50d6a81d264bf5223a56250c94989d2d14259f1d18a86a2613648a4c5ea4e2463a7313622d2313539a228d13225150e94e95acf84c4433d160f7458feb93d64616e56c5449d225c91543a15261528ac74f50f76aa3ab951884b3c1465bc266274af4849eac9098bdc86a626d5cb546aa628a874a459f1d39c5c33e2e53a4610a8aa9e263a4ad1128515b154983da45131a32314142a4d8e10264d051d15a4754e2b48ea86121431d2be5051db7a35a2b70346526d4686095a455426da0931214e98ec5c283614762e1ed555054e52c314a14288d56d561229a8d68c9ce608a8b9ab9ae12b731c67c5d46ff)
(k 9 15 0x60abc8bc3c8691a888c93b4af7e8af6ac9c6a8c54c5fa4653188a4af70c7a58345fec70ff7690d608ed6aa22283177ec9c649da22e9128290ae5ab0f3987e860c55fec70af63c3d174321e3fd8e7b87bb54878ff639ee8ba087ac3c6a8ee43abc6495e8eb1c2bc9b6abde4a6883b90eaf0778ec3c21ce657c9c2bc9b869fec714247425623314dbddda7b07ac94d11728b87925101459fa92bd4b90d51aa9d2f4a192a6deeb71ee4450d4755e1168b9eed51fa7bbb5723ddea22f4b31dfea319e918ed988f722e2222276bdc88b1c76a2d5a14e68c4464a2c579eeed60841abc5b2629194b869317ba2daa31cad0af5891ac115e7bb5498a2233d5a609311264a90a48c3498bddaa5b0b1568f717331455aa21ab114786b55828b2988899291262ed0f776a22142ed6aabca582e54ed514e2850eed8782bdaa285faed4464e26250a45ee5b21e1da6ac3d0e172d5538d57ba2cf61117f9da8e94b1dafd6ad1c608c1224cfa5c5c454a3c95aa455fec70cf3b51154bdd4713))
(k 9 15 0x262509c498a1b1109798bf486b044c60e7e87d18f3188af4869ee1315ec8c98bfdfa2f499a1c9314298bfe0e0f70d60bb44362221526434c744463bf50791890c1d1113350a22fd14e4a50d99931435dac17fb241ecfd4b846e3a889633143483a36a17bb3c1ed5e29c876393f4ccc73dc7ba0e31dfe67d2c9e29c3d9f45cc34459daa14281db4950a62ff0ffaba370d8ab54215154584c5fe9b10298892a06227b5e8f745c428c117b31a5829e96638abfc8aa4c52cf7918a5a9dfe7b6a875204690fd3eb546a8a741e667b87fa2294a9c97a59ec2f4d52050d929114ba0e4c4a1434d57ba6d9e30460a85010e68ab14919418a8979d45490a6998c7460853aa5ea1d491a2a609f5720fa2ca358b290ea3150d3463a849010fa24445c9e8d2158b317fc444256e22b0922a1be0eb98b88492d809332de63070fa1f4ea1f56f157faf4379114a56e3f45b92250a15158e88acbd2313637894bf6964292f4062ab72968ac5d728987b31c486929ea62b745ca71313e87b5393d4c62e7309ea0317918b729d1798a142e47d5b87d63850d34bd539014f5318bc55fed50fd3ddaa3de52356221ef11898f7117497026890a8a8851bc379a27354a443a91a0e248c957a17a3aa4731445522dd4268a6e3a26c2de6e7307b1ce2294d2c475425ec5612254a916a84a3b071312a65a41e971711650a9c94a226a8698e85ecc52d8092d47542b77fb3e36a3))))
(br 123
(br 97
(br 141
(k 9 17 0x15301105869eb4347c6290154882c351f4d868c1486c46861d31d18a8093722f2d748a2af6331120213f1f68c16b68901528bad871a9bf4192850c955d2d160c9428e2a91d6a7138e8b7a2cb711655a26221264f14e51854a8cea254891128d559dc3f53547480d04ea55a7c2a4e23f5721c47ea55ea8084d9fa46a14888898eaa6268b7f8531ea74a1b430e93c91168d6e2f3106ac06626289f74882c648c9013c9a213c770734e9725890a54a2dfb312023c9116882449d80c44c92f5fac511a1fd1245d464d88d314fd224a326c4463a6885f7eaa5160e24d9e4d14fba6b609b27dfb191fe1c5fae900ea40bfd169d2a65227d9213a4aa2c9b58bd687231a224688aa4a38c91134488c64fa25227623192a7131ab01988549631d0d1549aa42c144b47722e9ea184d952859bc461a2141c6229f136b124a968ff5e898bf66a2c417c7198bf63a1c44f9173788aa5d2cf0ee2634d4d4fd4f845c944ea3a1174b7ecc42f516c589893d0454cb424eb74e953311255353a5eb1602f90c5488895485d4a892a4c22d629512a558e21c433dbcc22ae4e1c4e69124e11f4d53e730bd4f85b49c9ce29d1562e89b1234d4ce8b3a81764a9124688a54f6a97e929091588245fa7554c742029ba257b1174830925328e69107d19516a91f2406229490182a756e131465257ec8c0a258d05d24de1a2c5212be64cc6271d1194e97a0bd89cd6ea1444366e89aac3893589af58a0ab9bba50d8ec444f5278c93786c150ab3)
(br 137
(k 9 13 0x3b5231da869239493155aa45394359852c6798aa44e9525eacd1626259ca4cf18a1c4638caf53646422633314340fd1219d66c55587f92d4dcca40aa48698a25e52152636784ba04408fa635ea6c9898a434c542aad4618a96bfc4c6970d12d7f8a986b3c8087d8c98abd08ba18bd0ae7d2ce3252e1a48ca5ace4a4348d3b6632917a4a8952366252e1a49ca921413d0a45d2d8aab3dc4429cb34284d68697166854e911067548674b9234c50a9d23a17b230ce51cc5dab913d919f216928ac4a928e62ff45911262ed3e47cbfc8688b7f9d451b3c80a327f972bd4d8cf0958fa1a628b1988c92c53112af9af896aa59eff3d8888b176a548e9dab912d4c6230d1314e8f94a9114c50ac51114a92233898c7498c8c98c450ab355bf42bca724e860fa64a445ea9ca33d83da449527498a8d1613b2709121572fd1128d1227e91b0d5589887c94c7ba593c5ca1a98a1536d5)
(br 145
(k 9 16 0x1f25ec0445dea8c85cc660a1fef513a46c069a14545c5d2992adc12a628c54ec95a20f655d742aebb3126e1ecc555c744b88d1369d5b9052ac38af4f7458c93749c5353b3180c449a88d98a4e2e49391a6b47c9a24e6b47cf2d50b13fcb9445a2254b9988d1928ab24b411fe255562a4b108bada741455258aae3b317a8ada44950f55492b290af2dc515413aaccbd28eb611d67a53310bd2de964bd15164c5454da7498892a158a314b34aaac4a93a42916488915eae632314bd13188a74b923e1569d98b5602fd0ff4687f972409a2a90fd46511a1840aa56f4b4f89f1ab17518b128ca93d8852b6354b9a196f4b28c2cd7a5a881588fd5ca5c80a6e5c95b2b71d7faa5161aa1f48d2f52594c4501053662fd8ebfd36122404c515141ac51a7311aad8f648d2c8e91d889252e5fa8504d8ea0223b254c44fe3b37889254c50107523683197eaa556e9)
(k 8 13 0x20a9b2ac749aa23a9f5b946444ff10b173586aa742829d7eac488aa48c89bc4552a3458ed0a93ac75110ce5b9462de9628c8cadd0a54ca5363b458ba4359164d956d521a3590d458ff43536b736cc41314ec6482c3486aac4144e957194288b26c9baad52a38885ebfc5e9531d16a2355229c8b26d7a2f557117484f9165593651c342ad1a4d83fa5a4f016aa247aa4a8ca1a3550d2ad0a24a7aca50d548869aa495571d136a5957119890d35486aa435d347f901a6d2c6a8ffa6a7e9b8f91125288a0b0d1fe4a623311054288ca1b2954cfe861ab0514d2f5024c556405ab1120211682c4512ffad9ec2c498aa498a762215226ea951c442ad5222c9b1566728d3afd8c82868558bf5ea1374316a445527b3544d8888ea40a6d52a386846936b1086c5d1d25a194819bc4488903194591d44556475194daa5d2cf))))
(br 137
(br 85
(k 8 12 0x4748eb24f903dd2d36ed0cf8e93126c98aa4c57f9f31b18a4a448936b10b32a5222a49b50c759e284b130423aa160a6cb97685684da84c560d2df32511e117489eb1d67850c742866a8ed445385ca2ca78ecc5fe29c50848c651f1764826d42c50a750cd531122284a2cc647257c849e8a8ea84304b19894748c2dcad4259a6c6086d5086d474b198ae5dafd262434c54c62e12a44cc516254894343d87ca3cc23e516c55788933cc11f267982434bd30c942c58252cf6a70b19887b1d48559bb5360ad309528b1f2a72622a5463e51f1725a5e95a98a1a22d672548c4452e1a3e52a1ec76a6a46b041ee4e9a91af950886a3453a2efd24a1928f8bc9d223b5230a18ea4652c8548c4a942ed98bf5724c446b0432a84304da3c93a5083b5830d18225b254893b310ed3c8f6a127d2caf886b0452cc6a176a1536d5)
(k 9 14 0xbd33c6497a5b1222f4fa7b1235e83dc8daa142f52459246c7b67a1422e2e7f8f6236ff0ed7f9ed9246c7b67aa46488887d8caf48887d8db25261ec3e636479a29111e838f93f5112d8519d47ca3a938d854c7492be428ce249553291225190a52d53113d9f59eb3063768a3125949ed7a05a9424f3dc943dbb4284bd27d74856a8b34043ec6424abda5be42160e15d82ed0c721a5087d1b47b9893c1e4a1929351b44f5ad1e96d549828729a5b04889fa60ac43d898ad4b90f64d5824444456b31262f927d2c99898a85da85318853ab546a880b5646315f2bd7f88524a68cfc304c24352d929a2b111a5891b4963a495f210b07257257689d0a598dda8509d929da4f6aa848d850bb60e1daa1428b12046916263478ff204bd4fd4621a94c9488b447fa1aed3daa48891115250c7450be430af447ac64a44488ac5a220e8528c5ea3ca3a967b76acd9e9b))
(k 9 15 0x7eabe9a898adeb63d687170f9929a22629ac5c6a9f325347029f09dc1d7a3a4b922e949fb316a8f564901283311ea80c8dfe474ff67a14405fe13eb93fd7a20ab93fcf55b8ff13e45a2ef56484dc748ea224b602ff67aa456c9529ce6314468f962d147c91150462abf4d46cc422d6e4c55214731629a6020e64d29c3f426aa59ee914e10ab708999aa602ff082d4d17809252625cd831786823b2b86a9c6099e7cc05272748853a4a9f0854958e4947fa9e56931017fa3a22474b3d53334d828582a7263172624049aa62a760bfdea3f5172dcff08f24f0d829014c5aa8910d82917093a5a4e4151742c35aac15c850c948bc9c284c57ea223b6629b14518b1d888c55143dc9dfaaf13176842b060ab91256087b888a16a8fd088bf6664f62e91938b7314a0c6dfe494fd29b050855ba4ed55c91b3f492be44dc447e899bf5723f536d598c0443c2356f17a6898c5e36083254b17f98a504c950a2c4a5418cc5dfa474b192bd42a5069b8fd92933222589aa3f5118ec95363f46094258c9458c5dea355724051d4dc409624dd670a17e93756cb954a2e3a1eb4920d374051b4109f1a498a34b1419724d603177fba646ab1f2828749fb1d3b55626c5e8fd8283992943552914592976c756e24b1d1da2a2285db078ea6d9e16e58c44f91055b99e29aafc1e4a415a3270b72ad52399362dc5bc34fa5a8b7065839422c4a14db3e4b1d3d6364645b97b2713e5b97a1cd9e55c94d11254e868c4492ac59e4445b9572516e4f956fd7c91119f07769412d44f99e44467956fd8cbb45b87558848a751b5e883a329d46d9e3b557258ea6c1f4ed8c97aaf23a116d120f25588949574164bd646b3)))
(br 127
(br 97
(br 141
(k 8 13 0x5499d1749c39a9c5395226ca72a662b70f94f8f9274d15b8b71027c97ac55383b9ed3116f1514e4a52af951c7c3b8cf3e464c54ce1fa519313e552770a982855a1488aa6627c8a9314c98a99eae0f93ba8d4f1314e19ca74d855af4b50e29d938d511ab50f9ada4e9d5b85b8bd234b751c7d525348b846a567ba6c440e74d4ebe4399153e546bd62c042355234652808a928c4299c42947171214a6b6b791847ac5010a4972b745845947438bca62a1528b0a6aaa85ad99c5189556d0b170a319cbe87a9c2c52653a3ea188baf68ea347e91a4ea3ab115242b26b6b79889d04a95d5253a2ea3152103294eaddf2f50a739854c14ce09b429526728626cfd3386754a2c5051a54c5c4fc9c2fa9e6213626d0a23a7ed6d52671565187e9535b45c5d279191711aa714e4891745ac45393619ca745d460e2671fb1745aa59ee9)
(br 149
(k 8 15 0x23a88b44e2fd354a497238ba46a9d23a50d7ecbc5a9622d4b13893609e2bac5fa8f054a2cf98885c95258d447574894ac45396351162f90a2589d5fa7b0b93445cc35268fadc478f6339aa749fa0f6fd0ce8bba5525bccc426964b820253b169b4b3d8c57c86887b3e553637e84bc345a89746c05aa2d4a915b6295289121b187156d169774abc889111ee9a434d53a5110f6b798888c05f226eaac4421a88d45d23dd3480be55e21ad50914251a3aba4534e649adc2d5aa2d4b1749f25b9ed2f270a79899e23e0245c43526970ce29b0d3da9dfa4049d21a52d5153602af0f6a76a93125c53b44888c5274a9a6c056f0f)
(k 9 16 0xa3358a34d916978a5c34f521f01a6adca59362bca31ec5a86b56d1a5ba2c9b80b543d946578add0487cc5ea4c4a1a972986bf41c6865b9363d85e91d47d72234bd80d2d4627c9793ba41ed5e1ec9b5188ba6e8b11667a3c9394e7b162478a73dbf4458735395e4db54398b9222a945adc4c4ee0854499e54c466e50e2e26d4e1722fcc4539727b1225cc556ea38682631d3b898c74ce43d4e162cf8bbf5ea2a5150a3a691556c4693b4d82adc47c52d2747d6d1208f5ea462a27428d5228d8a5d0a355a3447af6631109d11746a8caf358633d91722a8d2dd160bd45c5536d580848a9c224d63daa42b68da88a8d2cab2228bd6d12af09b9ad43a585499ca72dd3612342912772871755a8c558369129b11a42aacce2366e2bcab0b522686a38b8a32c56e43419e625b971247419bc7467a625b8cf9bc4419e44aae862deb71754a2dd3330a9455162632d12933cf63e55e33cf94c5474b22e14b2fcc54614b2168628c7b54cc51733888af28c5195e7b131468b99aa2c454ce19ca751a6daa19ca71f2af22e9887729d17a5a8c2634b55cee8ba2c48d164b53125a98a6c49a2e1e0f567cb42e51f350b91625ca46713d8b48ca5d2d95f51c932f51731a5a5dfb13)))
(br 93
(k 9 14 0x839fa508989494353191c1d721fb2362a7c7e895a4689bf5421f2fd2268d56821df2ad2563e627112563e626fd11d44ba58aab0e225e4e4387343443c4d1ad50d5222a386883a62717a90714e1db311cd468d1aa27e0e9b4a846937072464b626fd50b243d53e1da7b4a883a55261154c60eed4b46a8a1569d3353882547149c1c44d5a8746898a0e831064a90738a4c41d2a41ce31b106214a15c9314352b2311796a6a246d198c4dfab111e83907b187494d4455a8320e931d220a8ea4e0e2b456a4e227d939171d215b2780d4c2b5d22568bc9e0222ead11ab583a4c4062ea38d850936c14444a90e4dc7c4da4e12aa926e2226daa163557ec34649622b4c923a8bac5faf5152a38a9438a193ba45694214245d4751468ad1314aac5fa06956c4458cb4a4c155215269234d5116b14dc1e661357aa024d90d4c5fa6a8a126c45d3c509524750d58b45d3572021f52e3d5018ba8c93a031b1da0d17ea0c8b589422931d0e2b10e9434d158a1d5221276876cc4d23ea354622c58c241c542ed4dc1e460469531b3f4cf470d17ea5c2a49b95c1c4f5fa2a4fd3ec5e26cf)
(k 9 14 0x53bf4889fa971073066653853cc43e8a798c1c9991b41d4e855e843a844cc99a869290a627d09dd2cc64c498d557a82a9daac711607d60c551a7e8538c19998d3611a7ea2c53a6d920fb4b12398898cd62a8b081538fa9b5e87b26c25dfa1317ea0eed27809744cc4a176a6c7d318fd8bd2d9e1f5171018b8bd3554e3d05f1ee62919335060e851921f57a3d51a1eac92f5360fabd62c5441c5b9f45b8e640552b50e6429014c62a3a5014c552a7a985bc044291d2f48d8a9014151d3e553074593109ad2ce246952e9153018bb3e36a31ea324688d1a6a347a9a31d5b822e3af515e938eda49730d40582068c7662f521264858b3e530d7e858c5d372dc21357339512034d2c62e2528d4756f0f11746a3aa308d23afd2867ec5c505317eb4439c26b656e66c774863a4c7315746846b455217cee1cc4751a5497e2e162fd2354e56ca70c14c54e8563ba4499464c50a24e4e14f5518b293462af520a469177c8852f427526518695e9317cb158f018d8fd0ee53c6c11b5d2a4a188f7ed2e2ea3062c5489428853e6221a4a194e8d0a7469f2c55688910a9b068a24858e9f2c510e8b8ad2851657494a3a88d2da28d6091118b1d4b43e54335112474b16894f317eb1e26ab)))
(k 8 13 0x50bb42a5f31b4cc5ed534d89ba58c91363f50a64c251741414264d4e4a4962626cfd15a7384be445e6226ca99291734468a34a92129b7488ba1260ba5310e62268d54b45fb1d8da8c26cf54269621276a6c7b8987aa12424b1869aa8b1da3b52586a6c26e132b13a21dab1387839b444349d356770944c3f9232b9389b1923f56227c58a6dab09227051131232724e739289b1cd274dc2dc7392d1d3b84be42449b1cc98bf64a247273f6121f43a8d29168c7636b30d11aaed1aa1668f088a4c8d56b55da7d8984c4e29f0ed4688d1f4769c53eb50e93f4e2b11f2768f93b5112c51e0e2f9112308731fce2d5498f907198bb51aad10d76a86123e4509fb1d1926aa0a88ccc868f950963092662362630449502a1a2933869aaed4d8194e9919f3450c912ab191c35eabb)))))))))
(br 119
(br 105
(br 121
(br 92
(k 9 15 0x3f47eca44ba622433f4bd2b83c743469a24284a52e71d22ed04879418aa134d1ce31652fd408c526e8ba8c50c841dca787ba63aab1a23f66212f4d90898a427908768890b1c9721e6b190fa7ea84f62323a4acbf54d28cc4a69317ea842d61242632d10a70ba974e8a72b297568849f67928453ad69b219789acc487c642b5a298c2521738a321e83ba4a106d4592f28e3231c9727687a9cf21ad43312324f49ea3cba42546d11422869a285d3218ea9423e323ed2e3fd0912f2f3589306b8b93b849f69722e52e12ab3c91907198a83151198bbf44cd2f8cbec4c50a4b8818ac2546bd10e51883d055a4bca35e90720f4120f319e91f2066b14f2f28228662a30ee5794e4c43d9374183ba63a4f45ea7a810851f5d25187d43cc4116973c9464f47d43d048b9165387928c873ea862a47d192441f73b8cd8410243c5e72295238ca844395617c8b285463ed2e174a32668da1e8753cc5fa21c4aabc45a9c475154d8509ed5e45d2eff12e498973d85290243a9d162831525d370790b54116ad4f5fe879414c498a860e45c1ae2e8f9177dca41dc8708736a9e3614e7734491a6e1f317e887a4c9b1262852f1720e91907639175052e8b126639311023dc7d2ed10da22e0e204850ba7952a9e3a136284f6af12e43c5c4c52b4f54f3695a8b087a78975e89756bec22c814294a2044dada8709612e9e8b3688b56a9e2a1ec7729a8717a0f438944839363ba84db650964094a277494de3a4c57a2f45392e6d14e35a967a2943ba4d5a470539368122c9321e2a0ee9323a29cda8b26e0e29c498a1459366708e298d68752d3c7d94d1264bd05d224c0f34d42a9c979897612b1)
(br 88
(k 9 15 0x354af28a8ea12194d519e9d98a6c4748d4895e204d55289da6311424839075dc7536e91fa8a8a2abc8b833ad4aaff2964222a83abe4a14b15748539766a91541d8ea504ec1e42769fa8a9aa9b22e2362a7e8fd0ce4b98f1576bfe622bca5116b39ac52ab2fb252838c7a6c94528ff46d3626c769948bbfcab648a7a0e9363cc45051a115a7a0ec7a6ba612950e9496223540f7214543d91711aa9f6c75293b4ac2958efb18ee9848c71da4587b0bb909a48f551461ed76355371f2424a5414f48b8abedfead11fa28fb47e8212149ab4fd3b6aa2566216b094381dd766d1ec974d840cf5212baa6c4453c74236421fc7b56888a1287a2c8ea12889ad4ec752b440bb83c8483c95155783564f215291f056d554b21272a09495055a76c55fe3f47e8fd7f8fd638fd6aa94a6a2a40d15769fa6aa6e6210645d25314ac988c7356930734483a56af1317fa061866e4b89949492ad60e9b8e853c6ca4bfc5362a56b1c7e9da8713b49d2b63abc475154edfe55e3640c979ba6e12a1)
(br 98
(k 8 13 0x9f74c44358a7748a951c7427c8731e368b82b68255a3499262bd8a9494c44f976265573d8e868a62ab2364c696a388bfc88821d568d156c927a4f946bd989672828893228cc75e9f45093e558ab63838a654e7311a55a1e2a11e7f98f4127a53b2411f4b51af60f0916a439464248ad0445682409a32927b1d5587fa06849ec89283150bba0c1d3227a4250eab20ea764bd42128aa36822ae5243d07425920aba5a2507889294a9094751108d2262250c554608988a1e8baadd2af)
(br 94
(k 6 9 0x464a0c54ff24b1d262a0c2419e3dcc5111c64a4c5091033d8ca8c426821571944488a9488bfcb3a2225e9748c24f246511222ff12548c2546ad)
(br 90
(k 8 13 0x3d450c74569a274c442b4a123a55b45fe0fa50a7dea254a15788739ca0a427f8e988887819b5372310f24a74c455e445fe7a88d2571112f3990eed069235574d84a24848d12863a3fc749423fc8f56c244951e50bd4569d3111431d4c87aa9c7faec7fa6d921d2af2429b6ac1c4748ca3b037a92144425eed8c9ea81222ad08dbb50ea18482ee421a622ad23aa17fb3c9089eb546ac85118c853c85ea1274e9574d354516ba29c8fa6c45d208fa4c751911d4cc84e912d476324ed4b25635c9e42d550827b1d479ac4269a8723a23e12a309ec7632909748c893d3612e90ba1ac8f1f50e5189da349f74c45a2a5)
(k 9 14 0x13129c53bd45947b3566289049d3176a127b3550ea11ea819217fa122330343d093d9036aa543549b3e9453fd12508fb0b623284d2c84a428cd6cf61ed567da850eaf1ea74887244992128894ea56891b06aa96630f23687bd4ff0d1aaa6274c252a3d51d23a7ac3c8aa3aff42542274a528c55915295f641c55c5546a10f5469097390713b52a0f196aa54455074c9aae95787fbb4849fe245daab115485117f9ea3a47d84a34889d222a8393b3dc8488ba55e4551119e509f63ec85fe0fb2f19e4bc8441e820e6cf4566ae984a641ed07578a3485fed525284851a3cfb8c942147190e71eeb2979470968845a8e221ec2c8d53cd54258973d861459f4a114e3f8f6fb90a955ac70f510341dead14c888a3ae954897c24f50f63887d4c87d3265eff097bfe3a4244769298bfdda7915e849078eba5420faed107849ea296732247d7fa647a8970fb077fa343461224cab0fa99236425d15622290bfc4b99f09282f54c890bfc524fb0907d90bd51a7908dc2532e9569093d47a8ff1fef58a890bfe0e99156408f53451a3d51533d33291155793d143317f83b9ec4fa5e12ed1217f88ca630341dea41c93a5e9784b252a1e481236225fe3d5332123ae91198d8176433d13b8d95731449217a84863640a7c90a2240c75d2a713b7488ba0f4513b2354f1b07b578fe0f6794bbfc2c9d2ab90ab47a99246ce63d42349f30d34c97f8a755874d35021cf0945c39d178da8a73073cf6124247d83a0493aac8b89f2387b4bc1e69a9f234ce174ad4bbfe429522e938425ce7f1ea4a9d29f1124be32485eaa78d898a5447692326632f212768d6525475854d3391d4c95b217fa854abb))))))
(br 106
(br 92
(k 9 14 0xad8aa32fb40c81a0f1d15e3ed2e47458c6d4e262599f6fd2d70d43cec435164ec91236fd538a72268dc34899625ac0e3aab116142a727298c4d197e88b2d5330b39ea3244a9e1a10d53d2d134ce0e44c59a6244c3429535508bda0845a9c5295e63197d9194344565703087292978c89786bec45521959d70749cbc25cfa41c770ae974587e8ee83a6c2f507a0a5cde49c5187b28cee1ed2e8b11640512b555c8c2590d48523474d613d909218ec1ca592b43d1f48d073ec068240483abe6626c8f41d2106f4390249c344855643c056a43d1f11b9783e8da871744da06770d13b8fa1e22443a9636fd0c643c1d4ee711241d1622d6220e7ea2d4a1ac8b3ec3ed1252c6c45c1d0e3ac839d69121d5e0638fbec47e7610f3b8092f2a6a7ba5f6670d64ed4b80840d2e1a14a5895df65311629c6375c1d2e089a1e668b06ba790f1b0deeb06f21d4efb518989d301036d2d4f0d0d63a53d3f8912254f1b21a80a8d5717075ce4a926e4dd1f1533837c6c7b738448f74b16a8bc6ceb3b899a268b1ed1b0586665321a3e9fe2afb439410c62992152cd71712310f2f8aa3a908531ae2e8b12f86815c7b50d2e2afb4b83e85328e2e6b142504fa7b03ed062a24c9790bad5e2ba8710e4551d3ad0444d210eab12b84bc84a08db154350e8b2360fe5725c3697a878aa1afb121498ea21b2143ad536ff)
(br 94
(k 7 10 0x21e2216b113ecc439d2383a062a5150fb0388c9441e6241cfb439463eca3a46712045ac4627190ff43846e468abfd47010889f6621c4b11363e9131192844cc45a9251e4fb11073c4c874d9c63228c9dabe02b303e87d3cbae823fd621c632103488a319f133ec95178891b3ee02ad)
(br 90
(k 8 16 0x4c4a78b883a9cb3738814c51167845d477da84989192c30d15986cc5114484f6372f4ed9e4bd1183a9c236ed9da6a26a83a1b319790788acd0f130a5ace0e13d30a1ccf22e45df6a78c883cc511449212bb1174876c648ca0f1d50a9455a4621d66276b348e0224c087a2d2cd6e783abc8b88714f178c92f04f6671953c5e0e14247b3c9ea7c5894293051ce4a740c5c50c8c5390e588ab33cada1e7e22f1f9c851a1c3c9469f23e971186bac146eb88a0222e4207e478eb518872c6630d0cf2d94b1cd172114b4394b51c0542ff23a10f1b40d3e29c46e2281a7c89a068da1e7623a4de231b4048ec0d5640447533079189cc4d1d22610f318dced2323e4ec9991c04439213991d54c1c25692c46268ec0dce2630d0eb114041dc570ae37c1e9616469284759cc8425b0d888434a18393d3990a1dfe9b)
(k 9 15 0x8eba4494cb0d11d7489b86a9c27aff9088da27317e8eb26c899d67fd561a9509b8387b28c8aa6dfe0f29b86ab48384dab5157f8ff8e87fa1c9b86a842a4a71fa9915250bb48387b2b6222764b20f23206ed509f6261472310f1b10e53dcf132464963b074d823689945133122230c6450a228cc0c8891d8d8994d92345c1d4ab307b41c4e5fe7586841d230d539133fc25e7a25e0f21045a5dfe12f31489233fc3da0e48d2f314dc352a41ceb29476a6d422548ea841da8b94f1350bf44594253889a24a1252954888ec6c7694f1348d370d5592339c83c64768fb0d092b9c92c5e0e4ee1aa71238991d0eb338f7217f8999234cc7390f3b769ee1a39c4ce42ff0d675c5e0ea157843c4c3b50e1da8797c641f473a6e4a8c89b495198ec0c13b30d04898c897c651d10f1350bf40fb41495d69184f52d89d2c98a3a9b73c1c538a94384bc8c43cec2a62621e76e74d83b4f6a157c3566c9086a9c67886a5cf6ad13a568a786aac50a0f1d4889d2848da1c29ced8daac5093255c753633c99045cbd424ca1c12f5092b0d43ac47389126d9ead27629d3610b3b48d227eaae2653c67c1c14489aadfa890fb28e91a5e9dbb491a5e9da4225f3ba09f56719039c3d1341dfa41c9893ba0bf6329512314f67c760e44c539f63ecc443957197ea8491911679f6ad5283dcec568a34dc8c4c9234a942ab23215b2748e022469dc9491bb61ae75790d2649520ea113908764cc61a3f51d43542b1226295f628cb1a48b14e61a28e024ee220be9d9ec435da09e574ca6ca28fa12e8ad254a8b90ab5fec7))))
(br 115
(br 131
(k 8 15 0x1314545cc8509212868bb5c91b485fe344b93f50d919254c4a1344ad4347ea1ab9acac489a121ed721acbb8b857b14b30f6b916a92a6e4648c98c5426e4701425febd11b8c8b5495362751b8984acf49ea1b2f8485d89b27abb4cc8490c25fec9109568ff7e85992a175212be8bc25733d4b4ad2368bbf54a047a36959e8a17ec24909faff648fd1f4a12b4569431b2462b4a13162a344c590bfd3246447cc43e95b0923226e12b95ed041ac9b9188f0b167a6e62494d113792ab6122d435b144baedfe25b4b4e4344ad5a8a762d1627110b931682172a5988c917a9b2ccc53585dc0d2b9782e5262d4c5469c48d9a262a66421255e99e9b1524957a5cc6d464e45998a3157a2f53745142629a2ff0b54d84d94ab553c6c4d90a5eae6271d)
(br 126
(k 8 13 0x32484a64b91125ca94648b352856662a55c846e62a51925ec244355a6297aff14a425315eae696790b33e8c92f491acd126290f48d1b45d72166c93142b33152ae67a1ec8f17a6290929d731ba5a1c46e621ecb323246d76a5a08bb314b30f64bae65228298b1c8b9318daedda9505e99f0918e5ebfd5a2b4a10974c542ff14298a95764648ca9439c25664744ec8798a94bd5ccbc9184c54a57c8ca5c6d8e23280a6c246127fab57a246814045290945d7b6728572a315e4c5362bcb31312524c6770938a6e1a5048f94a59c245299e558a563cc52a4e492c2431d1b25667529373150827e3e598cf86c242ee3e86bfd5a2362ce52a714a28e471726a2ce5207726cf32998c2572b1)
(br 136
(k 8 12 0x47a1d12688b51525aa1ca32c5373112f24a4cd2d66156ad588449a34b484b1578d152c9c5998a68a422d5471d1665a94b2d5121f458c0e4a23ab5688cf59c8b07b23e971f0cfa5c955b0916a58a022d61a264b56290d1332f28cb1568568439ec6b2ad8a295312b56b4b2c5a2ff14e2accf5a8ad4c8b34c55bab8529662b59f6b1a21ed5b5f1564dd5c6885991eb531467ab61a84d6e8a1164db44449a2224b556c24344ad315564d88f2ad6703a38c92d45a9f45888f5a92d26d672516a538872248fa6d670d16ad1156539322ad1e344f6c50ab1eeb69194a26ca323c7b6788f22c7b59ab69713)
(k 9 14 0x22aff1730d1fe86c4c5c82e6528ec4e1a156a116255ab43b512b520256af4868ab8eae5fea322a8e858c4cb91da2e562ad86862c551d11547542bb172a305d926ed2c61a282bb8aab5fe2d71306317a5c9ee275b16a5c835ae57a86d2c31cff8e85da54448fab39ea648ca1a898992f445a5ca518e47a1a7bad886aee2a284912c59e1ec3d91ea50bd266827d59ab6132f0912863a242b328489ab5da52d9226c45626a358843946bd8085e9db1306789159ca62626e3a99099474ed5991d123132269b5ea3e062531513258891264a30de8f5e94b2c29964acc6497a2c4bd51850b2529475322f49d95647d36b156b3e132509b98a2644d31948a5282bd2af138c82f50aa525f138a9313445c868a63574dcf455d4e55d37138e89b2e4c91225c9252d4a34dc7416b318992210a51c7536ed868d12b4898c53467b1d0b14a83e9c55a2644cb1d42285412658a31cb168c545a9395c85da9533217f935162648b50e242a85da24a2250a9b5ecc45889b56858932a12b576162ad5ec548a87697a2d67a873251e2242c576a12e4d10812c57268cf50a285324f44dcdd5aa50735a96232498af4b14d899132b5136bb2c542244a113550a1ab156b3e131b))))
(br 103
(br 88
(k 8 12 0x194a7123329929b111538ff48c88c6c2a64707222839ec4e925444ca4744ba0eff48d1aa34dc34869214c47fc360e3fcac9ff3108d9890d7fca5fa9522e5388784892c248ebfd321d46545d234248e89b9cbfd4626d0d45c4ea128a89b86bfc265371d83a84889334448dc75234d8a129c94a6691a6dd644c8da2ea511b91a6dfa26d0d45d1114a4dc760e2448691b55a14a529e83a3421522528cab310e4754aa10bb8da229b84ba47e917495278892314e92c45364a51117717528b349423d550d09d91c9faa893a57552ab3b195d311123178489eba446dd31111791a230d758a30ee9b23e50a643ad465d90d55c5c8f94286c25fead)
(br 89
(k 8 12 0x40424a9b83b247e845cc5212d60ea511390a027aa6446452cc5fa264912960610352a9d25242997a8bd294266420e67948ab61329091a5e25ea58dcc5fa1fb318189a94f1b0ad9488786cbc4bd4efd8989dc6c1fc85508993993d4c5194882bcc4fa2d4a524499236a143cbe12ed0ed25e2332f3e8898188b83a966241c809d24ed4e3a52f92a464e15a2b4fb4b4fc8c95a86a0e69122434fa4c93f51dda7b1524c8ed29c7495a99488a2a24ad5291b434fb2f898a5276bd2968d92f9b9f42257b253a428b1352e5e52e6e9289114a4ccbc74a7e76ad84c441f56a26d523d49b4e91b41c184fafd3a54a137250a94dc3456e271913a52ba6221ea9d10974a94849ea999090341c838651930735854c6d472525e41e2651c6429dfa83bd483a12e9489131367aa643a932a33a44d9096489b4c8c752c1d431d)
(k 9 15 0x5094f1b1124a942990978992a46d427b2228d8f24a929122ed21b1128f1d89a3c3d932748993a54e21b293b44cbfd2a089c7636993a4a3508ff4247fa1a5389184ca44861244c4dc85fe992125090790a9443486c85fe4bd2184bb4424f64852f44c89a12e94c848d13348f255d9d3b2772f52c455ac71362023260eff11d3ba0e9b549070949db317ea5483ba54a1fe938a58bc6c2434d7f88dc842669f138ec1c8688dc25072653652ba5420aaa1b0990ca43d6524a501284554d3217fa6445c83bfe42a521225f13508ff43642ed1322ab2115647c4c84ba4d224a9dc243ec4cf6424a597c455abb1114754e1ff21404969da8ea85323b44c9da1d4998ea8476a228ea9d4643421c7397c248dbfc9287fbac89a95431d13e8e8872965f11478849214d5fe990699084ed1b909ce12ed0ab28c51a4cd29787325eeb4fc455ab50ff4760e1fe84a22988a980c6c4c5017fc1d0e444fd23a88c1e2641d110e248a232520e476231911b7f8991328d91c05463fc23e2625cf23fd0951a4423e2646c8f28d3e2951328a92c24eb97c4446dfe75c055abd)))
(br 118
(k 9 17 0x51c5d0311751c3486886ad52a4345186958c548f9f624e1a3ec855aff11717b137d8c7848c77f82ccb184a54485fe2ecb384a841213ebfd76d14c88ca06a525286c4c31d122ed2e2ed4a2f4c73d8639ed6709086a2d8e11e5714a8a99c52941484fa975dbfd5b2f176589136489b0ad28e2eaf0bd97963137d855c4c59c74ad1135ea3e072508749c1671943c4e5e262a58b84a913569a3290ae2ecb32ac9f29c873689b16a5ecbd1f310a79894268c76062768718e9115691a769b868ab4ecc722a4488952a9c649765a9629518e29d3e264879789914e4ca1e76b3156598a32656a2943d8fa52c9c264e652c5d76a10c74492731cf614ebb31d4a12f4f99c5731d66ad849310a55d84f94abb2d4b198a5411ebb98a844c93e4c53d4798ed1047aee5214b3d84a4247c9b2ad8ead7fc6c5e84daf51226c276874daf64a49c2cd5713569a217a5aa240f64fc7cb39094689895a26ab27eaaad8484daaca92c42255e4d88747ad457a26ad86c44224149439ee26a127a8987b50abc50ac444c9292f4ee32874891310f2f50962b36482c66291a6c51a261c56719109167138c8bba1c43ace62892127f8ff5189144626424ff58ab57a4ac5294f1b029e37314654b2f1571302c4a198c6d133392eff1134653d578d14f4fa4f450c654b175d8ab2f407d3da1c954be3210f1146d2f25e7d2369598a942c67691abc9796268c7423298a54b19d931464ad97c242c52a5691b68bfd8efd)
(br 100
(k 9 15 0x3fd431d0a72cceb62c2489a127fbd4919418e91347c9413ec52863a2271d266ff7a91714226d3d7fa2e9f0a15593659a1e1218a50bfc4851350c744a98a475430923a21dfef54c90944c5361a84cbc5067a4c43ad6a529573d849294cc49c8798ad5eaff47c6c588eb1427b97846d666b07d21ab5989ea9b2366387aabe663d53221a639525e9629b2be4a7b9192b0a962bac359d662abc8690995898a1a9ec2636a714e2be1abb8b8508f6425d6970995092175884a84f6af1324b81d6127b4a87f2426325a868fa4ca127b50aec8d9419693d84871868b144e3a0eaaf1429990a6dff0715e7f83fe26af2ac8ba9cb0b15022aca706b21d5ec504b90f1991acd2229c91acc4394e25255c8d66f50873fd32408af2cd22c5a08ff45c7f8436b6b343cbc4e5569191d09957957397f8af2ecab8bc4d420a725291a6ce30d11347445bfe723fe12a158bf423d6a5385ea1c47a9c4bd3e23d0eb33e88727cb129c83acc4f8bd3d94e41d667d043d4d2f83a264a1ecfd41c21d4f2f16a8b8872ad4f138c83fe0e9b20ea70911f44e8fa9b929ec24eab4bcffa58ff2ae268f86841d4e4fc244b93eff0895787d17655bfd332115e17b318490d4c5fe1fe2bcf74b83a1c538977f8972bcf62bd5616655a241edff0743c4d8b11)
(br 127
(br 94
(k 8 13 0x1fa8890710f113ecc42972327b1b4450e21c972369c9a547010874d91e5854923a4c51525ceb84cbc08729937159991d8bce54612f2c5262630951bac84a6e0e22658a6c35c5c97891a596298c25fab90fb2c2eb519614c44793251c063647435846cc52d51c0446c98bad4709839094c5fa55451a271729651c2622c50b98a929075957373cc252223eaa9f71513d7dc25623acfb46e0216297cec47d6289c5c9bc2622ad)
(k 9 16 0x4851324289a645096a4a54109789c7572a31ea68942988696283aca442c757218a4ccf64e53462cf5318b9412d44d54d504ba4f50942b150e344629429963c6c2af3b84a4621cc78d83db46262e494b162e11750a624e53168c4e3afd043a3d6a4345aa8d2144d5a4dd3148498c4da21a28f4849ba36a322e1eda31362c4410ea31ea8f8d8a0a124c63a90a6e0e061439f497b462220e892427e9215060ef525e4c5418387ad04a0cc5fa9512e29a85484f58d884899a127b90d351d8389544dfaa111b4aa5e508a0a2f1b1420c6a48827d16452c9ea1a0c1e4226490a5f1f44e22ad5d84c5fa95132a109b88b448a84594697c5682344f5948a34be122964dc7e221ecab0b23cd543f8f2a147cfb20e8d9f642ad6381ae8298c550948498c7422e2a849a231c8fa5e42ad1ea47a4e8b8a32150e28268a4c23f413aa8d8f1b2129887b2864248491a37318e890a467f11e50c6e830709ed861257d374b45191e519894f4c50950bf572a51fa51838ad60e27b1b26286c1c8691723731a0bf52a4351d10e475332f13a265318ec6c4ea1a45c998ec1c98931838994258efd5088a99c5054b1741c15e524ecd22133b45d292767da2f2152a5c7d85f21b3b3d890a52a545956c75691d1362aa2a97ab48b8ee4f98f1b2aa0f69b8f87b9891f56c44568bb274adb2a12556228a8a18ec1c45d1d47d2e9194123b398389b2468798bf5a221ca58977d9d7290eb8684d9bc91a2e3b390f61567f1ec8b8a87f1ee1a14621a973d90d459272997ab40eeab28e7a45c7731d5a22ea18ec6ca0a128a88b2863a4cc97a3b0945e1b0726a14448d168ba86721a32311655c766245d1f16984cc4574f30d94bf572b1))
(k 8 13 0x4bc83a8c4d90226d1e8712f9d9d6556264eceb28e0210f1362a64938ab7594613e9126c4c87b23d3687818489d63ad0f2f0874dc8e0f2511e839075982247198a6ca380ad44d9134bd1223c1ec8f4393e21e5e89928a344c27c93399d72f11f2ce5e89cec479262cd560e6794fc955a27d1328c32a0e2bc9f1133daad128762c243ae0e25c932adfa2027ea62ab3acfb518809acfb3acb92ec83abc43a7c21e36ab17227c878d9157d9091730155849c1c989230975a8d8a202589fc7d97697172a31f61d6fb51962930f23ae369f2ad5b17))))))))
(br 93
(br 115
(br 92
(k 8 14 0x21a931e62249751879c843fceaa34f8f31e67926241c2d60ef3909743e87d2d66241c2d86f38cc4ea50a8d271d09ebcd2e3f4fb28d82304799833d3f66a3f49ebcc1d5124ba8c07d2d672a3b8a8225675287173ce421e7210eaa34fc1e3a810fd4a898bf44a8953a9394c5338bc1cc14f81760e56cbc45e0e9512f4ba621443b9d499c5e0ea349bb42771f26a9e9fb178093d4c47e95b352368386156d06121fa1673b83a3679cf47989318273b19672f1e61dc6fb1935504c185a8e3241cf3081ace632f107a08b398a8e3a47447636a322f0710941e3af309f2869796a7ac190a942830790879a0e853b450d2e83ab61212ead22f078684aa8436a623b5178394a7f2049ca6294a15fab1)
(br 127
(k 9 14 0x455371b0a1316364b60e7320f331012257a22501528a0a658a22445532c52b44991d95a67073ccf41cca0a22934c88d2f431a069929488a5293568a0a644c8e61327d819ad4215280a648893380a94292989745e9326b818c94a4bd2a63da64e60e256a34bd2825b94299319f54f2f089529323044cc1d8a41d4218b1125707418838839f6568d9f6c516e4ae0e3b636a149844a945ba0e4c9827d0c14f860941839f532c51824d51a8e93176a86672113240d6e8391541c2631583bb50d262fd5081bd0d4dc0c8f88aa0f55349094551152a0c21288a53553494a9356ac4848c19088da0f090aaa7a994ce0e4cd83216491b484839fb31768455332f14a0fac1908ad4f62b1b04cccd0b8a84ccf643071074c636fda08ad2631b0b198bf4c19480ea7d9fd74a0bf4a5cb44ad8a1cc93aa87524e631b14b96a530b21a98c0e229517a2645ba02bd3e84a49986c2c44c6d364c44c8993f54a60d0498c45294a91f4444b983291014e62a949247da5e8f860c0d0b94d9d5a11b3512f8aa622373183bb499c74293152932f4c44be9f217684e4ea31933494c63a7d20e988c64ca6d42a3)
(br 87
(k 7 13 0x2569993659a64a510762846c1d42445073cd4a29450a35822dcc19486092b5b9e6a15582cd330b41e1b211da109a1ca55a0a5a2c5d0142c85ca58243452c5d097e9254a484d0c55cae220e7414450d8394114a4950255c44599564c8c1468c140ca5e6951078684a612f322efd41c8a98283c9483c352a3cc8bbf50743542b1)
(k 9 15 0x9f2f4992222dcf32628d27a99649311019791949546812624c5931b5ea9c3cc4f9ec79acc86c1d92950bd2668288ab42cd8e20486a6486a0f21119436c631e9ea38e85ba3679a0f211e683a55920ad2665f0d1218684fd06321dd0798c6ddaa120e0e2812256a133152257a25e4961699599072cc4360e59b252a324505591db4b8d88d475e62665f1512f4cacc435924cddb07509cc162fd41e562770d819e6284bd1e6c916a4450d649e427a76a830764a54444a14697aa313e4456a4ee1ab18d84a64b3f0f390a522b4bd92c2c949fa88c7c193259dc1c509624c53b838569e45e942a321ab1678bd44c6e122642f499819e66b12b839e64c41c56a4cc34a4a62a18dc8481919494679330d8590d17b3111a4c99ea18da8e3a9b25e79931839fa889821823d9f49b2ce0223b0710790b04fd508f3216838f38ca02c1282fd1e7114a83f6133d25a5196e255fa88c049e839a9e5e51c64518fd26e0223290c1cf3232c123e8cbf5114a88ca428eadcfd50d15020e679c84398c1216771927698a6c9096123a9dc867a424fb326628913d11798a768d9088ca232d23284cf592951199d8b184ab458cc9979194a87695b093f5620c13cdf76d3b498c7642a18d88ba57011e680c8450c85adc849f649c6c8ebce42a121651ab48d9fa79881cc52b88a1621299444f390a5556236a31fa448fd13b44bce3280acc475324250b5b9194551d798f32c5faa1132455091431979845d744ccb4ed8893128ea2a76a0c65fa950f32ce4e46d1f11651ccd27266799672f84ab58ea5))))
(br 100
(br 74
(k 9 13 0x12127b0943442c7d899d67aa12216f516185bad1f25067c4c49cc73dc25da1eac78585398f2107d9e94b0925298bd5fe3d48933ca58bc6c67a264bc31d273b848eb12d7ac6c4b5eb0d8b84958f133ac50a82f5859414c44c6670d27a4ad0613f4b99c24848fa297333d94b21a85a0d33217fc1c119529d6fb4348d89f86bd62e14a75c643ec341f6321324fa3c83acea59ce5a4e61af5859131cc7d4c43e96744e5af514e7da5a8b899c1cfb0d7fb044ecc14c54a5b485cb6262d5170e64788f55c95d61f492d7492d36124ed2f2ab0311796c4cb6854a2f4ba690744e5ac57f867d3c14d073ebfc60853c4d329b86c44408a7a32572065223ca78d90711b196387dca51b237134d89ebec63957112c21ed421ee221f67360c654a157311173eced988571da7b22eb19ec8441d1e5388b29c7d98c45fe3fcc7052ddaa741ce63e9ec15c38a3c8c94f7db1cfab32321f62ecc69a2c67aa5076cfe624be3225e8b1033b9ea5e12156691ec3d91a989c43e931468839391ce174b44e5aa12364b5fec120e98846a2e522ad1b4a4c784ac5eaf3)
(br 88
(k 7 11 0x20e8da163a4361623c9779bd41d419efd41e6684a3446e3a79ad5ea3fc42d2e67a3c98b043fe97072664ce96b786a6c3f682758fd1fe8b9dab710b45e1a7fc1c84a4292bcd5e3ac5bb3c868fd7f8fb799d5363d484a3b070c73fe42f33f54aa1)
(br 137
(k 9 14 0x3ea64a50f649abc22479a2d4ac7038abc609f4f54c879a227d54a3c304609330d3d61631de69708d7987a974ff3d8c14451711a31d4b4c931378993dbfc264ae41d31468f546445cc498c94f6f33e91130460cc4f507b55a254aa7083cc63a51e223ac8691f1117a9489986b04929da63c1e16222608c17a8c18695dfe23d1b096a4298bfd1142e9641c1d9e214989f4445214c5fe8d9a44fd57a2a530b11b8c9ea8d79a6c445524c5561027f9f52e2429887b88bfc98bcd4e484839074688baad131157b141d64a4347d474ed1fe31e3b1b21a84cbd3222f2d24a98bb47f98f1d8392f2ac499571d12e52a0e25d079cbfc4ba0e52c5dfa23c47bfc41b3c47aac7b60849499156c185cb44c8f70d2a625c8b23c7b9787b23c3eb06177d1073f5fe272fd1fe2658e7d79d943d936264264f3239ecfaed11e3f5253d86392e7d4cc74822ac41ddacf21a47957170fd30507107769ee761fb39a990d97a3aff07d3d93b4d51a46ca597bccd6a1)
(k 9 14 0x4350915e136264fb1b84bb484a0f1d15e41cfa528f5112af3ad8b172368ea821524cadc5396f1ba991713f0720ea721a62ade66ff07d8d8d242453bfcf60973ec2445d1f4cbd446cfa9ba0bcc11d3d54e62c6c505eaf37f9254760e3fc8da6e1a3149b2947da0e5b9e73118b4184885a0e9b0a78d9178394130616f51ea26307266c17fc340a53da9e364347d1d6c55b90d2831718aff8389708d3ea9c1ec8d53b15e70914e33cb73fcf33e8eb136538f34793e7d9289b86c46967909953838a656650847a5c8ca223ce62a707123d6a50532b324a2ce322dc7b2661a399e6a13e8890994a511869033ce627d266798b74c9414c4839ad3e204992627d5392ec512e7991d39a85fe424b0a64a910942d0747acc39a3a7fa85d63cc79cc488a62b323288a248ea32a152cbc1fe8914b83c353242cff6090b1334693332c344b9d642cff609f56e2344c5824b9f43edfe897982dd1a4cc347fa247f9f6a522241d6e3fd820ffa59f70d4c9f4235124652511b313ebcd4e20e85853c6cc7799f48d90b63a242166525e476167d4cc356646c59a0e7313e225074c85ba0e9f20e9939bfc2acff4cbac448ff8396eaf628ff08bc6e1231c8ec6e164761a7f863a1b1d106ff83a6459b041f612758731d646a6e66b708ba648e88576ade1245df6838c10e69920e41ce6850838396e60ccdfe0e70914ba6a5a41eaaff799ad4321))))
(br 125
(br 121
(k 9 13 0x68a5436ae44f4ba2e4c5a68af2e6822e4af859092d4c50ba7eae53e81097849157f89092134bfc4aabd568d22e4c45095b15938af15aff27eb94b8af216b9558688a18abfc4cd3149e2a49e32b94fbb4254e98a90b234ab15b291154a68e9b121344c1949f6263444f555349413ec84525da94890ab47da0c55fe14290a24638ad94acc3ea5e129923229cb39894546ca2a37134d89ac6449e32e9579fe25cb308d44a04a68974d96692cc612bd0ed4f52a3b5a21fd5a44c772527fa5d363a49392727b171099ea5e527fa547fa855e1154f856c551f270ed2b62b171164551ec70769c45d3690a22d5a975cac48ba264a463858a8450ace37317e9271722e5623fd1349d43491721f5d22c55b2914231d67318a89eba44f8d22249546cc47495ab12669aa62a1848899464aa3428ce99aa7c60893a9d672f14260c2e321562173f26b1f4bd7217dfe971334d5fe4d456ca51a1ccff97a9c98a862e519a58952e4ada28af27cb19ec5c4a94256919769354a67a1dd3d11a89142ada6c9c284ee235128c90944c8ac9c18c6f1ceaaff56b1e42a5)
(k 9 14 0x899414055aa522658abc51bac2b486a8d2e15b2115e5cc3463c562612b74a5e9731e122324652974c4c25e5e9284099c7725e9774c257b0b242898c75185323c758ad17d8e45d2ea358828d5ab11014a82b4a6a59090b17a4fc7cb1a971751d35825350b10156c245389729d5b2124e28c934bac45692780af65e14b3d12a58a4c54e7a14b3d80a4317090b0490ab497a422667a505014855a7344d4a4057aa705698e42588bd17a55cd45894a55ca62611a2b4de2547d224bea52c546c78d84d54d8fa36a5025e9b2d8fa36bd18e14689a5c267418da5ea752c848d96214f3d079909422425098caba0ab4538978f89393d354a2634d46c405319aa9b275ec25d2ff095232a12428cab445d425192f465fa242a160cc54a1fa127215698317578a50bd2652e528a58ba4c90a5e3064b0b182242ad52aae261830b22eb12328d8fd3064e4662e9f028cad94cbd2e2942c55a51a5e2e9315a6089751aad7225c2b45f8a92ea30ad9090b45d464ccb122ea39cb041825729c142993ea5e1b2f2aa2c672117589c6620c1568ab24d7268d34479364c926469c65214aa714ac790c6dfeed))
(br 140
(br 118
(k 8 12 0x5a8b750c6c28e719985bd0637071471d10742cf34aabc9385692a4bbcc52e771b83859a84a32c659a55fa2422b52b3b85a944c4fd798a32b4f3858952362670779a16a34990746c51c2c2849728c798389525dfaf34f898bf4799470b55ae42ce1611539a856e484a15688ba0e0e20ea112b2b7e890b3c5692a90a948399e1c56eb516e27c48682b7af849ade764bca367a842b4a15b98e93aae3620495242ad13b63a5c40ad4569314aaac4bd274ed2e4c556b914619f354c6969091b14ab9978792544a89751a4cab20eb7a0a85e70911e2052e1030b4d90b09528502284975cbcd4a57c859dc79c9c2e54b170b923907070fd2b4569c572974984a936fd4a483c6c2396a8f678a1146568f350a9442de67eae55713)
(k 9 15 0x9dd15d27d15674ab450875ab4f21ea75a849b51a343ad82568ad3a54b291421563aceaa1295d31d216528ad758eb978a508d53bad4607575ad475ab42b616574ad81a95d31118220e95498519f4a112e9540851a366a146b5146b98ea222127ac844da8c57c45291431d5b8f52bc368f52bd1b3512a5c9eb2944498a4f1d558c725435a9ca10a78d92114f116396a18f133a51d5091c11aa78d9025c8a163850b1e3a306526f1354757229d0963a5c56853c4d27424f62b4952851a8e8a7ca4a5a9e8bcd4509d296d1e16ab52bcc3cd425a83cab411f09569cc518899dc9779a6d1a15a21689a6d823ac89c2da28d948b511e5587ea3552d108f8988f2ad4623c9b74863a8c41d469b46a863a2b4b5102970972ad2a1d2ab568ad23d0d5abac568ad4ba6e22142f3142c114618f0b45cf2ad3a43a5431d1020973e95a25d2b0b60ca44a52e3a5168b96b1152b3c2ade629c972965e3ccb32b4839e68896630497c455aa53c879a6c42d371d16698892c2e022169b40c2546097799091e67d858f353a043cd6626ce331216c114e29d5e2d53646c53a04679e685a3cfb118986f41d0916a0ab53a945b93e7d81c4488911204a0b1d2e44d56f31072dc948813068a973e9135a8b312e8184c2dd2bd))
(br 150
(br 85
(k 8 13 0x44488cac2e5db1b052dd71186867a55fa3d4eb51c5c15b119da2e0b774c749086974c46564f517142b7056ade4274a4c3b58e2856ea38dbfc8b9312b4a1528d145dea4f517262909d218ab79ec6dfef30a62dd06798f5088ab4a15bbae863b48b98e992b4759ff111eaf34a8529d69928641b0450dd65c94aad18a1ccaf295423ac8ba955ab715ef390888c344c8b93ad6a768eb68d2451dd72505bd9dea2ddd74351c2c8b8a5678254bab97688bb149528456942a579847a351d0c5254b92d8f32227498a5c95b5790a5c47532c77f92947460bfc9aa522863af37a88895aa52225a9da9724a68b1c52d46928a323d8279c5e1713)
(br 75
(k 8 13 0x7b41d3d0a0cae0f2115b2f23e47e16a3129609fa88c4c63886ab5d64f488c848eba4519324451d5aa2eeb7f81267d628eb294bb211d618ead529367904cbd4fa508a12d536a385adc1ee268b92f28c31623138592f216a323a75ba43a4b631617137faf4474e91d3117f90d090ab62eff758f53ac88a422952a831ea2d5fe50dd64da8e162d47fa22ad04ca84d18ea5242e227d182889a29b111223174a8c1508ff31d5aa589b3c485fe2e52f45c5cbf45c8c13f50750bfe26097a2651bfe92a1182b985bb47485ac4444e7e9b22674abc42d134cbd51e344899177aab4a5948d13d456942a5638aaa3f2f14188a3a8fba4a0cf53b26288a2e45c468f54cd0450bb60f4b088ab53252e2e23b214456a136a176c4dfef3)
(k 9 16 0x992951d23a26483529e44c9ea50e3aa322e4848ba8cfa3a54f1d33345e3a12f21680a8ce93e8a37ad04909d297c753241c8389f8d8f65bd2c808ada0cbc5b93313383a374128317568a58df336085b9072dec67310763a4c834cc844ca2f1352bfc3fdea18eff3d66a23663c2c20e9624c60cce4289bfd4a13652c1c90bfc23e262347d51ce48d868c1d8e44d217fa644d8997fba63acf22644c8d7a8468b74cbd6362644851346bd58e14b486828d22657c89d5e62a4840ba69f1d107296f5a094953e3a997f91716e5691d48532c725e8994b1bca5c5e42ff52bcc7996eb394697a2e8991d2e51385816e73a5a27450a5a5a271b0f622647498954fae60e20e42d469782654d85adcf390897abe23c1e274911b41c8aade963044dbcc959064dade4245d0789cc5feed1425183a52f80c444da030b2228091b41c4793f1174bfd7a08da8e62ff13150851a4c9f5cc1dda2267a94b0b08ba3e2652c4447c1c8991d4851144833a854a48446a3c9f83bfde611f1109950a944460286bac8ebd41a50b8888f1daa31218ea65422651156bfd9e4c42863b0720242d42a5121798a585bd41e44da8e1621a9b1d28f88bac49838a34529f536484ba11e41a8488ab44c50715b4d90911a5a6cf21f48313241a848d9014866629b21446969b51826dd61a6571174bfd6eb5)))
(br 90
(k 9 15 0x10108da8cfa23c7d24cab74898c0d1b20274a945687d74c243a4fa56bad6f111363a54a0d13d63a8f75875ba57a284d1424f50e950a943d4c58e84991e4dd164aeb5bc2c85a0e16ea12b61228d0b1470723683c2572ed12e838b325e1213225d628f2adea24eed0970972ec1d3e55c7572f31e647452c7c8da67311318e8eb8fd9d461391963ad104c9e693c1e3af558899c750924e14b1799c1c1f63af30de55c6e7a1bc971330118a3e95b119789ea944b9621073d1f54b0912b49e9a2dd5a1e75d3ec45d229c41936b7142535724ad3d74a944c9d21f4e90fb635b8b7093a6ba616519e6971734984c92e4fd6e939584ca5e162de665cc1f43e976b69779c1e42ff20223e9ed36125e9093d44ba0f0d2024961229642cf12e5064a14ae980af41ce363ae1a33ca0bae4a29642b785823d62f50b98389aa5e272117a539662de0e1cc7d678bd1633d5289ac5c5cc849ec9d2f097989cc344c57a2b43a5621063eba54b3da092f22f1b9a85bc7d275bceb21a504d19ec5e9b091354c846e7ae95288ba36a327a9aba57b010749336d132ad0e952862a660f3da08d13142949979cf467ab66a2123a4d2991421b5d2a5236518a5798cf8384d8d2992956f6f0992967b17a6c85fe14228e62ff1e628e622369b1325b9cd422cccf56827b1749de69f5cc247f88596f2116f1b4d851a7d730d7685ea0e598ad678b733c27e4abd3ec245ba6c46cab74a942356e34525408cf24a569d2b74787723d1345d27558b786bac20ed1aa98a29531ae85bc7c34d542de3e95ba4c514731a690110647912e95e8b7262aaaf428cb798d74fa33c34aac25697d54f21066974add5a136b10753e9d6b786bfe234b)
(k 9 13 0x3acc53f50118a5689092b74ab54a31495578e93442c64ead75c44286361215b95aa515a508ad15aa1529731b84851a54ad18229e36b981bb42b4c52864e22a9518a50c5d5e131584ea56c9c8a93150d3d8ec0d722864bc2424d63150a250d2e7ec5deaf32429393d47517b1874c74a58c5908b774c44314e92991e4848eba56f63958d12b4a116ec525454a0260ba42958e5ba4c17d8e5ba8e3622b4b0f5a5cc4314952b62b3d1d290972536622de7b1b09718b5b9ea6317799314ad6724e14aa72de373d3a606ff0f5948eb929294ad254a83ae2f352871d292a1ca475c954614268abceb25694a3a4564af52528a88f50e3ab95884c8eb4692ad10d28482dcb35550d4a4954375ab4aa84b94aada1ae45ba122dcf35794d305720ef1b106a1add4a0735bd0dd6a11fe49543758b757972c5909214ad251fe5c850e42b75294375ab484af49f8b94b8a1529250ee509a34375c75d30b)))))))
(br 89
(br 100
(br 122
(k 8 12 0x12258c0c2c56e5060e2644c8b15bca4ab818a110ab1898a10f7af8f787cc442ac6371d1fa091a0962fd948a1b044b9eefd21e265eeb755825e8697b0421e9707097a5848a5d32244b145ade1a1164a5325a96f92a1c92885244874c8b145adcf78dc8c475294c92d2825d212851612e8fb2522646d294365e23b417ba6522214429eeb723625e1a995082ae82854356209718f3b2665e0733aa3c0e7413ab1d2a31e272d096a669244e730d60c2c83a268790744d0fa590f12d4bd2e164bc58c4c52e4f0942c504b17ec0e521631342c89a13271fb030b192941939419688710e8b2324b519a0a5c7fb7c3d564242132f2c4ff2708b489093da1c4388522d62b7212878b10c11760687a1e9a1f47b4bcb17ea9e360a1849b487925859f48785052f2f0a1a0d2e1689cb46083590f2f508754952958bf58ef3)
(br 117
(k 8 11 0x7d8a0cf44f50efb97c6427e365b892a32d52de0626f1b4bc8cade121cc4f8915bc6c7ba5e2656e8f1319287d28682d583c742ad6a10eb54485ba6d073e86528e5ba6c8941e4a23ab513e5b9f42ad6a27cb73ebde331112d42444c55bdd331d50883d042f6c3090974cc858a26e5725226cea13e7d475325e99c5e8ca48536b706ad2e5a8e97b07928284952464a1c4c15acb51d0c1245414789741cd52de7625f371aa972dc306baf7949f6330b)
(br 137
(br 77
(k 6 10 0x11b1ce8f33c3c46d0e73a2c1626acedda43494b55cf0301ee9657a3a0e07d889ab4b1325e943392a5ceaf21a558f342d1e971258584e6172596a3a48dfa1cf5746c1f4754ca3e1ac7)
(k 9 15 0x7e87d4c9822427d6aa8421e3655b1425c6f3e8e72ad2220645cbc48c6d0f0d12114ec14c9114988b5086710646d2655916a721ac74888322c7991693578ed3f5490bd889fac517a7e8672bddb2523631c8b97c350e0fb97c0c40dda6731c6a8ed7390397a2c14e43c6c73c0cf7768ab4bce731c97a1c73a168f86a441330b11ee7212549ee1a21c42e1a7b50abec26509162884ac4c12452a46cf34c4264ae2bcf6911e6979cec1262264a760b54fa264911823ccc1356627d13248b148d8e76090f22c97799aa95208911e6fb0c1538a74890f0f1da8ebdc2ad2225f1b3dd0e8b1521e61f5ab213053248abccb3d15e14b43cd41ecd59abcc8192e63cbdfa1fa216366aa863a304609234bd8e4ba1c7e90b60abc60a461a2bc92a1a4395ea1216c19c855c0c3b58222cc76ac348d9ab1d9885798ee742c7384babe16c146c5592d63bce4223aa711e55b1423d6a2bd324ed4e45c342bc48b1e9693a072588a240fa32a4443a55821f72743de61227b09348845bcc3cd2f459ecfaa707b79a5e878d84587997522a70f68da0625a7e94752dda7b45a1c42a5d5610b9da5e1f65af312f4754252bf58e4242732f18f4779cc4254a51168da967d5390b4756b1110e42cfac111d558a4cbc53d2ca5d1de63edce31d9e33dee4b53f24b4b85a451e23cc718e45a9c8d8fd818fb638608e29514938aa43ea851687093ad4ce29c50c3c73c0d1629c7ebed8ea5121528539c55222c8750abdab1914b5792d297258584950f031522664a1ed421427b1da35a1e96af6a853cfa465fa8ea133b24b0b6389321c24b5f67c763707))
(br 132
(k 8 14 0x10b1d125435622445b90e8516e739e8889ce975318a1ecb11bc90962b70fd2168221562877692113e132489cd6f3d8ecec1cc854c4919e8a12164228485588444fa73a5b3c10aed98a1a49c739e8858ccbc2f4b0a664a27a58c9d2f7ebec435ce10d76c6c495cf074450e44488a52e74a8ed4943889b5bc35620e721d0a08786a4b614c9941ac7b86c1e5f030af097a5d324bd215bd3c04ca5ce72f5ed858a23663cbe32057d2e2231e427d2f64b0b29e1f421636ed039c9f298783d9f7294dcab938850ff278dcf52a2ad3118f2104dd36631b5089121caea5493a372f05396e9110a878d8872bc438f69193cf58a3f4bd2628896a7d9284f636979ac195223b5425aa1c2463631cfa11e8525cc776a5632f3)
(k 9 16 0x1330d09986c442661a8cbf50722292a0e8ca1a434f655c0c25efd4f4c79d8f64451955bcc0b12d956f3283237e8a721b2f10d4cbde231b10f799ce5853d9491b39d2f0ce63bce3239d2f86bec4947d5b8d543c3e9dac7838609aa7d494b516b110b739bb41ac7f33cfa5a833ce74b76c1e362528dc3de60d586b1d0f18f1b7d9111cf292f41ecb7918b773c346090a21b074a962ed81a6c4f5e68592346d27838a17e88b1168911b79a067b9f62241c83c6c4f5aafb1aa8d8a5c3d162158ef322279c0c21d52428a74595646d0710e97bf4e62365b5413ee1e3f60687116a76a8a0a5efd63cec83a060f6c7798fd0285413ed95fb2f3dd3d8d863bccd527a979eefd7dc9e32a507ea1e764a521465ce0a5244a2bde32fd4442966ba184cc84f70d297079192941c6a90f24efba5c641f63292c441da92a24a163925465076ac85e625c07b86a4a7d6ab9c5094a2247d4cb1c1d44b9f5826a8a5225e7451194792960bde16af090a644d8f6d527e87ade1a31c63ac41fe1e9b8385b9ccc711963a2c7e96eab7b84c4c59093b33c2467648d9e7f27612323679ce7b0707b2d499909622644ccbcb148c34869419888941e92504a0a642ae1e859e8cf2dc42aae9e53c43d133d52bde362148da64a79dad53144cc3492ac42658a2661a07333cfa45c4632f785894cc4948b72661a8da44436228384cd254f8d9194c42169f1b5591952bdc4dac6071d)))))
(br 106
(br 117
(k 7 11 0x21e4b9075ac445a9f72f10d7d8fb97888ad498a230f3ed7a932322228cc0c4651197c1d6a3a45396b11879197da7c162b98aa323a5198187d94eb986a3a053d2d130d88aac21ac14c8ab0998783eab28750850a1d56c19284e50e8cb04494a5c343e9d2bd43c456b0b12947525050c967719818b94b429e3aa1838568871f543258591d0a18ea52a72321431d83d044e8f250c961eb7)
(br 92
(k 9 15 0x85c844ecbd9192185a5c4b8f3435033592185b9c919e62271d10335c65219d91d3cd238d91d484498a32bd0f1985a842950e5b90b14b2c56f234b887a4c819e643616875088ec2d030a65bc355644c25c58ade07230b18ec3eba8b0209bc951e48e9f67a22c6f24e321369ec8e0225c8c89387a2c4589722e97231431b8386d1462ad631d22a0e728cf63a10e5b926972849db9e327d81d04476325590f738fd474ab8d87e95641d2f1939c578ab4b8b107d1b69e8745c3de6a709dd2c9dc3de6918c12c61612b0307f8dcc489a5ac12c55641ca0c3c87c4c8cc2c8e87d1949b94c0dce22a86a06751f44fd038ea5a48e2a6520683d0426e368683fc6e0f311e64ee160fa9711b43a2e5e42d2f10f25de683a5f4b4a92342c919e6859f475518a322c3d8eaaf89c6542ed107a489ec0d07a0a624d53d50445a369193d49de70703ed067a5063b0312d3b50e60c2e3212e45cf4919e7071260cb2d4392f0b9084f9ce55c7481845a1e372f087a39132368776931485273b08ccfd1b4e52d43825f4ba4a5a9ca1d822b28724e430b1d32386843c6c86c2c1f53e25d572380ad48194f8789485588b329428729e631b43c2866a29e7229d2798c4dfa14544c7c97c6c4d5132780851bb4a5a8ef30749fe6e4a4f342d0e42d234bd3c948bd262eda39354a54f130e99187499ca4a5de7278a8b110a379821e562532024b4b598a249184fd03589e6528da6e1a25c42ce642d163cd2e870f6878fd819233ce4e3b4f312f0ba5a5423ca72d91b40cce2368729d171310e1273b9f822d0e89a9e3628e2b94e49d5429ce615ca724d2f6593cbc4f90e2164fe8e2853176a1ce73a8216267b29618e7e8753a8e32fb)
(br 87
(k 7 11 0x284b52764b521a589986b9c28d7a0574c8d62f5367d22dce116305014cb9c4da32a13dc8c30493a86324b51d49451e5a93c65218394122650697191da92a2a9392f213a61ef31823052e10ead0ca992f492932c17388b1f43ea643e8ea1ce7d90bb44385722c874cb1d422b2485daa108786a648ca0274af56b0b)
(k 9 15 0x91828df687a9cf61fca31f6a75e852e22b524640e32a16784c91e37d2d2743c8aa3a456728c87b8894760c0dce1ce90841e468329ea350a647388ec654293638519da06f3e9daa38ca8429d118da06216a3a5ad48582592976cec446967b81b9c43cfe2c45ac4546bd09ac64ed50881d7c42d4645d2d6a40c8b55892c2d270ba9aa224a5db037392905acf5e74729f353b61ec1073cbd4221ab1089868faa1216284faad9288ca84ad4590b1e70f39d320ca4a5394555ab11e6466163f48cab66aa17db1d0f1311514663c7df643443542b716e2dc752f60e9712e5583aa8d42c79188731c3b50e5b98eab0a32c64615c42a1cb71630776a84b58d90705bc34fd51886a6483a858f230a19b9ce242a1638508639cea14c96aa39fc2c6396a41c49b1c48d413e88576add431b14150850c8d63038e843a8c3ed0e83c6c21d57031353b511439154850d37aae81b9c91892a1aa17395648cab08ece54290b9d3228450982992adf6c789a6c21680ad491a2685b9d4620e80ad4ab93931117114052729c3b4fe4044565b0745a8498a428893d80ad6360e78ea845ac04519354f5165093d5ac660628c2b5013a61e8b1197694611d74a028cc3d170b0ad558ed48476cc51d50c6c506223a6528c8a18ec0d6e2831940422662808f342e32404f2fb07d0a2899895a3cd0b0a230bee3224efb80b9c11713988879cc6d0f21b64e398c3194a9114855a2827dc9e02ab22a3cd2f8c8fb9684594143c64a0c8439a271556897c6d134047994191cc491a5e48e83197e891c1c8787d83cc421627198ea858ea5))))
(br 103
(k 9 16 0x913d47d42428e26ed07d8894b1cca5a45da9d09d81829e274b2130b51af4519039d90985853d4b7bc2c2de770345a9442d1b1ee51a6c3dd373720651c664a4de121472346c26e3b37226849232469b8eb1d3226c3cd370921a22d361169d7ac8d6229c859238aa334f4244cc744de3629715424b12329bc75e62642b66f0985a46c752886a8c2972541e26f740c48e1a4350326c1ee8591c1e6220f3144e324bd354de131b76a844451d264094c9511489ee96ed7b98e3f50914e4ca1311142465313dd4a07ba5bde264de12ed0fd929213dca17684cc84b128452ba612294a13a65b1d8d8a74944796f1d1165394b11818e90e92de9ea53d42848dba63a226c73de5a99050c663a7ac942c406539d64ad47636e99bc261618f4318e23b252644c5eeed488c71317bbb54b1b1220c7749431d1eef54c8f529516b791aac3dd1b2f4868afa96f729e371121a25eed446368789876a23371e72740c5e842c8792a24ad15a7d888459461c4992b6368776d2e121214cc75ea40480a648ca3a13b4b91a170711d28c76a3b079888b50a031b12790bcc838aba8d122067b9469ba367d8c88daf6031152ad44584dc74a583e90f4b97c2483a3b2327e23a92a151524b4b4fe130b2229283e9bd3a4251147c4d460fd52a2c9b127889150b121c7b9dc9e12f31258e9374ed25446130b11115a2b522b19281d9370b1370d4c84e95af3446131363885a5f1d13b86a52146bd056c35daa1129a5c44fa0f68f0993b4f69d22213e4aab48c4c27b1d4a5e626448af4196b29aac64a24a56d1410ea176c344e932589613295b299784ec94948b121e4aad88c24202fd0a5c1cfa80c447ea23192b68a232fd15b1155a9606e7)
(br 94
(br 115
(k 8 14 0x1fa97bec42e1210191bf484bccb75c92f25efd44c84bcc2e5e697bee4e0488fa8f89a63150b991c047e8f341d0a4c9295691f5bc2696970b979a162e50b43931217091e67eae562172f324a7996e270f0fd41cfb24b0b43828a5a1f50711f258ca4494b0626af2123f5019184c63309131496134b89884a26a717250529a5c7df64a50912d89c64479134269725404a79f67688584ae616a309725297a3c2d51e5baac1e5224053a7b1629b04898313479254388726cce2dce76f2b82acfb2d45b47c4c424993d87b2acfb479e45cac44da8e8e1373709932a32495372918a8c897c26029d1e6ab1dab93582273d466527d09aab32584a1c80a9444e5210f3f44c8396f3b8c87b5063ab9538b90a5cd64b091258cc761703)
(br 133
(k 8 12 0x2e4495ee74c7421c9327e4aeb088ba4ce232733a56e445253a50f091095b90e5892524b09749133b4929d3098ca0c1cce9438671017490921325a5a1d463a4495d337578a2a5f19227257bbec5b90943815a795bc245bba4e644c43c296373784ba4fe21cad0879bba4b71d24dc53438e95bc95d60918e848adc5375c95eeab18223c3e88726e8a710e6818af28a87a5a262208f3e889a3d1221ca2abce3110a34387357b0632505194249ba36297258487114a399d67914a4d8e67595e89a2c45d23a446d0eeb42602b51ee748ab4a496c44609223ec66264b52925a992d5d6265411ee89c4424c7d88c64e98e87950497a22c54049ba5ee9161979d3198483c8fa3b47d43a8c8e82ea4632f33a441d19a09414661276add7297)
(k 9 13 0x1ec94c0c84c6c41d264f9314956eeb08ccee0623f4b919d6832762dd3626519898b727c9ba52999190f75a5c8d87bc6e4646c4da3723a990323e80c6ceb979033ac74c6d26136759c4466367d09b818a526e3675ba53eb51137b89f0f6872de063dcb714dd63ac4c512113031ce32a553889112c107952a261e5d6e95a85698a819d74b2c513103a3ba612ab10e2e52e2969d2e60e445ee2e54b2c44290e58c24f72321ce12b58d91120e5596b3116b09246122b725298bf556b9819231079191997a5c21e221c632b521e232fd44452d23257ba0611944a9c8cbde36ab8982bc97c4e52ad1298d9fab90f728caf89c9451a2a3f5258183296a92a1ca78dcc428d133ddfa3de360b94bcfc3994f1b3de5f197dbb407d1fe828ea8cb14d8b115c7b26e58874c456a9b22a8489789a1e504a5244af93bed1e0e988ad458a2298c3c43e6249458c9e12fb05126e621ec938f6af26e2249d0348c653a2df0944c2464e53bec5394a4dad6360f6a71630911b49d04a08b116c37a6e1e276979da91041428f3418ca5c43e6246ca0c9e121629726a98a82798a8af28ca5a5e978cbed72122b716a5b94e24f472dcb70321258a26749fc4fe264748ec8dd25890921289ab5220ba2996e79282855ca5d56f3)))
(br 118
(k 8 11 0x2d450adcb12067baac738e73e92150885ad4509f61a4353eaf11e8d8e746d125085096a871f65092e7d86821ccb0d12e73ab56239cf710aa722a3dd0a7f25c7b92e9b11b428a5d652d4494205d459ed5a8755c4c5096a284ea42ce722a9691b98a856e10f46d0e7b94b40e266d21e21e267b9d556b914b87a4611984858c3d195cbcc2b5198487d0fa8724cb15cc2d2e50d2f2c452962fd23a849094393214a58adc9ca3292ab4c19dc2dce1831b4748d92a5690b22a4850b1b3ce32a5232466168dc25560e790abc799fab922a908f33f66246cf38ca95f6c7)
(br 115
(k 8 14 0xfd25e899213ac748e843c2cf35788b49d032ae27112067d911a586b97a3a4a52124e81c4626990a35b840e26ab8887eb1488a52af0fa41c55a24c588c4d320fb49d5a9158b044da22136758e96211615e82fd5284050d3dc9c4861b1d4c822d5ab12724a51d9288b978ab26e2299045cbd3226aa525e94a6ab156855ab6230989894a832f1724c87ecc5194854a1232558850d3d218ec3c48889aad3228f1345c44ada7656d3b9789d132495295894aad8985894b3b08756aae4f0979856d052528292cec79a7288856ac64a21b210ad348fb392232d4cc4c466822864a48492a6d331d0fa25d3a4963a2648aa944590eb156c2616089b150da79362455a4268299125869fa22b394255a10956c952223efd5cac4486164651f7ea95f6c7)
(k 9 14 0xa54750923a84aac55c0c1f582588b1264c58e856aad4b230fa26556eb18a2e5822e49089748b1492a863a31455bac62874aad5b09889192b55d4247a8f52b68215b2184aac1f50e21e12a152886a84f529e439297a8a0bacf596856c245055aeb3d61e2b4f52423d48e994ada0bad56c5028c734da863a484ab28612c74c855bac1be4a4364624aaba0bd42451d4248eae4ca8384e5f71314255a2a4b90f0956884a3a21e4b0f7ab1d630b074adc2e682ab8e84395eb5116ab8881f6127ad051110e42c5bc7447a97413c87e94e65275f6914c848aac49d1355c443ecaf939112ac62ca62612e43c4bc9e82ab7aa6432a1e15b1526df62b55624e10e8b91aadeab16084e8975c9431d1227a856c2449d3a44d0956a4622274a12463aab24a3edd22831542ca157843a2490ab42447dc855b2915a2b55711898748a3ba4f6486170f15a2b66afb1fa29ea13e8a4dec93a2b4f56d06123a4c5029c93a4d3cf25195ea18ea6422e3a2975d3d909858909ec9fc2c2b5193d921859e5f60969ed1d98a247ea3a1ed2b190f642616ad25a43d1d98a42f55591526f092128c8454dead90c2c22d0a4c853a14f24dcd71d50a948590b10f4f84856c951d44c3a69e56c24f555848c4d1d20e8b12325918ab21c832ba8e9943d94d475170724a49522529294944ba1ca584ab49094d1fb41928a7a2c9da9e3af5878a522b2712910e3fc9e128ad3c65048ca62653d478494aad7dac58ef3)))))))
(br 103
(br 85
(br 117
(k 8 14 0x3a612529329b20640d3aa7121529aa24a4cbdc91ba4969e622ad14a21b176a8f723291ba4848de4ca8e3aa1091c3496a42a14c8409321330d6aa6c42daaa12b64a2948d14a4650d6aa844654a88ab62e4a489c44d55388c8ff42e42a52027f88cba47491f1785cd45288f13785ba51b2925a3688f56c45a2c123a8a88aa3aff14623a94bdd070d4c91d1470b688831425353941a8e2e01963aa347906e9848952b4a313d8d90d3a55a4c4f550c5c569d220d46d191ac44688ba0d462dcd55384461a994a89935427d0b354a59a68686c455a1aa58c35091aa53c4440da31d135689113294b0b202859628ebfd1eb50a3c4e4a84885c944c8b545d194951f114a88cc5d2542444cf78d8f75bc7542c9)
(k 9 15 0x1933d254b122301142f70d17ec74948c92c4d1888d524cfd126f776864c363a9b15a509d24c495286ad22ee97e85a9376ac4602a50c939d213a5263249b34486ab4e9398854547351c24254e623d461cd3d48463a8ce99693d15f98a54a164bfc589d27a874a2cc75287a94a2dd36f74189b8951114aa42d1a1b1c90a1a28721688424b2869e55a4a9d31b23a305eaf73988ca844b5190de39cdd4ad10d12b54a2b4e70914b968689cc52e4a9c97e6e52c344e72da1bd44a51d9bbfd470b024e7fa64ed569a27363839c9c4dbdc589d21aa9552b1ca6254b11631713168b1c2152a11a76b048e9da855085f18eff56a44609d231d2a31cf7508771a2c756a94609627b87924af7254929a2e963a6e3614ac718e830837b8749213a5a2c77f9eaad0a57ba843a58e13ae923a6abde4a242a59d29724274b1da29b5b885a848592a56a945892e5b9eef50ed638c756858c5ced50bfd47230f6478919398e0ed4b51e9125a47a6dee1dc9284a9255095a91769ec495225aa3c344ad48868ce4e94d90b16260bd4889fac947a5c3bad6c7a58928c97696af713f53e228e92d7fb1e3623c4a942990be238b527a0c3a8ed1d6969739c48bdc2b5228493221694a3a91112a568b1d47131a256888ab4d103dc45929522256923689a5fe23b190a15bc8c6096ec97a8f728c262ed89b9c94a231912a4243fc952356ac45686ac95421431d8cadc465825b8c12dd424452ac9488d11ea5095a28da2252a72b4a123e32c11824a942c90a128cf78cadd4b03))
(br 117
(k 9 15 0x88ab488c5c56adc5e89bc6d3610d60a6cad15b17121476168190160b45464049993274c34ad5b8d526cad10d28d5b171d256946d111756af45296245d5ab74bc8c7fa1a40448dff215287fcb49ba470d6a8d542d1d1aa1f5091bc998ea8c529336a8a38ecb4265ea475154346ac9451a6537235b86311d47a0c426167f95921b4d8b89b3d4d18ea8c42cff9088d13268ab4f58a84d8cad54cc51b463a28cb786c8d62a123a6aa225494a0e985ccd0925c4ce163a64688a95364754e5692f3dc84a1ae922e28e1681b554208f85a944791713741b4546216d145d5a8d14e22e42d0368a8d1a23503136478e941c2d4b2914a1f48d5187d508a786a06d510b21d46434d553c4583191114a850d2f88ab52e4456e444d53fd1e355111115bd2d4e25c1ab1954ccc346667304bb55424ac8c91c0d1621a53b0444c9f4c8aaa649f88ab48894253b54a591a589aa355fe162d58e8653fe1628a9fc64589aa85d2e228f4190d4041f55a2568f68c442de3a0d2ad23a8f889ab194990b1424e523589170fa98c8dab0d0bd9193585c044bd2e4bc68c9697091065288329d02040a0d430b6ac642564629c5395a344a73ea1c8fa590d4b88fab489a628fb45191aa58c36be435322173f4b4538d589a2e8f88ca5e174b0f7a29aa86c8d07110339d4a4994f527224dab1950891c0c8f2751b4dda31d51ad446442d1f115a909495112c47fb047f92585add3630448d36267217fa0618c97c0c9384add42c9)
(br 77
(k 9 16 0x13983858cc5ee13d8e404809f50d3456f230ed354b1918ed08d4c8b76a96276c8dfe04ca15159191596ade3aa110d589255ea3a122989cd1584b9c639ee2dd2e7391b64822c74c256e9716ef7418c73dc35516b14b4528a5608e95e8734251d5bc6441d824856e2dd6252d8ec9998f70509eeb18ec6c3de4a15552c84f599c1c21b3314d5951ad19090d25dd23444bac41f63292bdc7b92ee98e894bddeab7919153d509474265ea13268ade3a4bcb4a4a42748d51d3298689ad3e022c45b9630d16ee949463b463a142d124ab1305eb2321214a35542b7222bd8ec6424abd84b9d470b11d4c622858749625b7f8e73261220e85a128aba519216c9085ca4d58c8ff8ab048a94264ac6664251d20e85cb4858bd2161ce3ab799c6442d7ae708e8a17fadd0799c8d462dc3456f231623fd0925b1d5ba841f4735b8a958b24212a35e90958b9e36f313b738b109286b050711a29daa10b4093a6aa1ca714e8d5ec64769aa58a849c95224b07426962628492d0f46592d2d7ae7518a544479946b110b44632bd212c907a8c1444fac93467217a813fd464451f4b4b81dad5838ed49529274d551c8c0fb294687d528975ec65ee12ea51294689752c64294d51a28d51c8c48d4ac9246425ce6484460ea71352052346906a325e32bd1323452e0e9469ab351424ba95118c846b452524b079190d424a594a4e5331173ab58f13)
(br 81
(k 9 14 0xd1073d2e0e8b24644491a6f07adc742d52383bd4999337395b9b93711e5097a1f56b2fa5c2422aa1242b520f23a5bfc7a9ce39d161ce8c96ad112912956af5ce47c9ac9492c456b091628c8b52dcb191a52f50972de46ffa5c0c5e98e31e3235646738970f7949aa29d7b192061f4ad5eb9cf61d468907358754bc8c889aa234d56081f48f43ab44a5113ea9d7b1907fa34ed1193e90ed560962a107d68909444438fb25568ed294889f4b12f4d624a56af4f6e71ce4454e479aa10e47bcc1f53a47c44d53fcb6b5a5c4c3a55a0fd40d6f1d688952dc9a903949db1326b098c881a22d14746887d5e88526a94c0c58c955b0921a3e92a2c4c15687d6885ed7e4a3ac4dce40d1120e81c741f5cea58870faa72223aa4ae78191154c4c9a95a538234b1a5a9c4fd0e4455a68b9e07092628092a1a4d52028d56bfd6a22aff3b45a96f1d10daca9a9a9da0e786a32d523273bb43b6323b50973cd6264e5354c52307d4c9316a9db2d7fa1c22ac176896bfdaa0d191a6eb78ea45431b086a4a25dfe7ab04234fa92ab4252b77a847ce6b70fac78eb464644d0923ab71a24894a294d512f113e9eac122684843a0c9713548c255abd8c846929237351071117b2556c246895a162d113a6a8c12c51ead9981be4a99ab452cd6d163c4dce0697fc446aa22ad13a26e7324b038492d7a87d0fa9d1ce8f11b39cde3ad15a8c1102b522aacac4464655ab54639aa9122a31e327d0b59a93758c244566e20c9122a7d9183ead65aff0b74c93758bd43fd6a1fe9ba322665a7d25a1be6e6888d8ca456e58c75430b)
(br 121
(k 9 16 0xb529c0d184ad53f4b1fc2d89d9294646496a73a59ad4e4750b27685a1c284b6b15bc0c8985096dfe2c4849fea19392712358bfe063fc58c444f56a58c2444cff2dcfc8e8b1949239e86acf633039d85696a5b9a42b4d18892984ac4d515a5e8b5252ad3493e6a8b50a1acc24d15896c5a97a304d12dcb53493e19493a268f1a25ebfd626a9ae9644d1d3d4899197aad44dd422527d56c26169712144ce92125b56834b45622b48ca3aa15b86a91b19538898994bab48ca9cb70e7324d232522b195896a32ad232a7076c655a6916e5689153a347fb541a5fe488c97aac696c718e2b4d14b9070ff4bc4c4bc4488c6d6a276970bd3567b030915e8344e7094456b1b0e95eb1e3225c4ac0c5bb1c469114a90950c6d9211b88840c73689431b84ad5ce930d1569423b476c24f51113554ec10c725d5a53af63242453b0453af5ce09731cfa424f539a9d927b0f512e649ce1fe6aa5c445159888d8cb1d2a42c8ca348ca5c8ca22e768883a2a25b3b8cb543d62ac712390bfd42a56084cd4b19091294874688d64a9c40d4a0ff919a51d4b852c641654b212167fa12e946b456e12e41a94f52064bbfc3d51a9512a22243c25a2e712a7ab248a9157f8a58489d7a842a947fc8e3aa158850c642366b1f5a311088c6c46cbb0368c7446606f508d8a713e96d13992b4b8389ac7d0d6444fad128439a3e070911d84a2212ed1254a190bfd6a8b)
(k 7 14 0x24511226a75e91b0d523e27115a87acbc40a1a8d8f713464a1255921aa5293544468c7489a7a4c95b098dad5ce2967ab24688d546d423d5924c5ce4a46ad2c9dcf632a511a4c87720d4a2948ea9e324bc92a327ad2d92b71ea25da25087aa1a95285924c468c25ceb10515a31114268c74223455b91e8d9ab195284edcea7264a59a2b70fa39a3e124645bc8c8691f1d7a9091631d297117fad51703))))))
(br 99
(br 121
(br 85
(br 80
(k 8 14 0x64a2468c8caf8988d2c5fe29afb34485ab54b21043a1481324a395ed5898fb28f1342d4b192627f93548d3129626fd236235412c61e11b35899412273985bd4264ad5289993890a94e7091271d251a15221332328d5e28c2b7237f92387ba4e61aa429ac42c4d4b1d1325284d50e48c4c35a95aa3689ac4cff1ff310fb519d2910d6a529a4c9d30910b49e82f5468a31aa8710eb1568b129ea33a4a0bd63b15)
(k 9 14 0x910a59088ecc49189a246489aa966b21f3152962f509d48ba443d1542d5e2246aabc9189858d36123b4c915ed526e3b4fba38d514f113f4fba2a963229b25504a09ac325418488aac517437a86a92358c4c88bfc2c53a46c25d212250c92cb484bb4f6c91ce768a1a9ced3da943d8f51da91a1926b11197e890a961e0daa589b5662951ea14b212c6120d2b17f890bfc2c682f5424948a7b292591c4c528578894142dea7f92989d9cb244490a9488bfc87a2a92bd41a5622947390c243b9062d88aa44a545c4e86465211418a88dd5642ff10e1834551e3228a6929643131594888925ca590963097d8fb222911414c84ccb622ff12b4ba2b0974ab446a52a684b9a48d56890cad091d31d13188a121328d1324bab6425063a697f888a52359f6988b127e96a35d31307b4a897569130943896ca443a74c12624bac5ea464304e9468e956cd43d4a72b51a96ca47fbb48989d74c752221e446272d0fead22284a1e43e5a8c9ec8c921848954861e15b298988992a6d88a344266a49d2d0db3188b9c4b5ea0369ae5b4b89c2c44899398ba35943266261ad471d52b445190f7492b4251547468a1288a624451559c264858eba682697f82b683154448aa524949692da5b46231309d226223a56f46c250e213113049d1d281123456229524a609091ce96c962289578a09a31d05d28d1368a34a0a05eac5))
(br 81
(k 8 15 0x9988b147fa26ad23a89b442f4d5a58c10889648f1827d569a2a51095694ebd14ab746c642323447b8ec1d1348eb629c3d60e7fa266ba587693784c66169710b7aa1222b1b2329bc2e3a20e8ad051342457c7532216f5475091fa8ea2b235888ca471323691bfdaaa12368895b0ad43c6e1206b52b444b9478ac262607d8cae48c8a568c744b8a0a8f198ac2468a8f1385b9c48d0b5792942c2f4b1a7c549187b39e66858a7ccd315ec657214a58c8453a463b4892b42b5aa58d3e67157f89ba667327e972361ad0b9f88d06958ab48caf667158489a9297fd2c688d74f0d6224ad486173f1259f858bf67218a8d252ad0debd8ad1e26fb)
(br 69
(br 138
(k 7 11 0x629722352aaf29c10a1f582975c825b4b50d829713160a352aa50876a896a447dbfca0c253239c44e9644e8697528871f6849ea95242a487d296a1a0e529ac4c91a6a84ba51aad11d4691d12f7490ead4c8e90ff56a1daa1ac9521611ac13594d4a86a91a96a6a97d3d0f6d52a847a92a56836ae4f525697a46a0ab52e29284ab5ce1ea9512f4a6267aab51a41cf511d959b452ab542b1)
(k 9 14 0x7dac4ad192890fb39c8d0daa158cc410646a55622555e474b91fa8eac542254b93fc9093258c4d5b2315a264b7ac44754db79e61e12ab129c8cab51a23ab150c1c3f5117f8354c93ec655e5c8c97ab04212fb43e522863a44e3241c7dd348caab239087dc6489a2244e32fd192739f64c6330914991858a9a6acce630fae9310f23d4d11f6ad46993290f22b51a64c44468fb2855a234a1324fba6856a35db21266858edb78b9a3476c2cfa21cfd3b4ad6ac6696a508ec1dd262942354c953850a1c419423051a951067d90787ba55e234445fe84a64839fed5568ad28494887ca6123248d889555749da17458ca548ca132f12987850a1c3051a50a545b9ac7e95a7694e798c88d1e6234b10b1e6863eec643d191cf0b1fe53beede3b49a8a183ccc5c9a2508f70b10721d825b9ac50a9e9721529cc246ad1f626284c90b190bedfe3044c460d061eb1325ea1f69188ec8d0750ac5724748da2629e1f310795c95a7a9a32915a21e8d68c448d9fa11a50a1c76aba79a591b55c7ed2d5d89c64879f639c53a35a25c88d3ed5a0fb9aab51d1834d50c854a851079d8b12de5652e260f54a942b11ea84ab4b91725896e6bc1895a2687ae526226c91133e97252c6457e770f539072869b85364343525199dc3c5cc8c2c5110374e95b294d52da58f52e4ad0961bb067713b78b1162a1242899ea5254550ca1d3612ad0a6c254a475624651d76ae61697))
(k 9 15 0x2bc64962a72dc2dd5a5895e2b4af2c4fe42666538af1135698a74913425436f15e3a4b184a0f330bd18248b54c98991974962a79d92c5895e212ad2c4af9d96c42484b243fe671d5b83d696c9538849eac939d626b044cacaab094ba6474af4875688abfc9112f095885ec248a9827d1aa58a454e1d28d0952862a45612b119258a1d5efb24e2e54a3d4e72127ac9421ce9849eb0f5687aa3449d5a689ea791159392784bec849eac958887b443eced4a92310f0f68ac43ed62464d612185a946894976ac61eb91094650b2394b4ec9dd6c7aa770b87ab52e24a7d31448bec858fb3d62a888c992a334b09da1e8d09e52bed5b212c44695923a84a361e2128aac4997dba55e25e425d26a897a429752cec485fe3fe2a14b278c92714a4c9ce122f4b12be4a12a909cc749aa4854b199dbec2564e1f4739891b7a884cc44ac6446531528faf59d8af92b2425666a1864bd6961eab111ae952d5e5bd4351c589d27a9192c5724c490a626f52d2e4e29446531529ea951ea3d662b1165ad8ada6a632108d57972e99dc3d4e7b0e9508b708392e7d106af74af42f4ed9dae414f3b4ba948e94a6aa8632485132c47a94a95162a164907173550b12554f3110e4a962a1314e912e4496c398e9578b116295172e99d9ec3d91252c6c2e52a2e6422e52523a92bd5630b87822a52c450b4aabc50888a95a2b1094a761229298a572144e3a163097eae5ce93))))
(br 125
(br 127
(k 9 17 0x2263452176a6490a26ab0ab22ca62e4f6b1084a2aa52ad2a15729898830718aa2c84a1a22e2a7b58d0c8986497a9b226ab2991314a64c844c5554ce4289a2cce22a1e6674b2c42ac4aa969a53464a6e67213d92943485c551313986a2ab1226aba1b04405214554a4543ca157226494852d5553caea0c850a8aa955a2432315b1558891c8426485528a52f62b134d884a2b430ff2102b69f298ac4d571b14e589422c5135689ca62b186846d5a8715a9580b544b63625a8daf426c7b46d5ad580841ac44c5124baf612e92c25ca624e45e9396ac7c5297a4e5ab1b80852c2ce9156769633923e538b127876a64ab2c6722c4ed17256a950b1b9087325e121572913330642ed034ab652173299cac491b561a2972d4fc2951b3311a3d9562acbd2c55b43050982ad739562e434ab5633914f1da58d7e6657e3e2f4b153c6c2628d6093153829b494c51ac1508a6c054156b562aa3)
(k 9 13 0x11b55a8443513609fa8da6c2955a23256a949b14a4d92a56c4d562545588aa4547132028c8ab5090156a942bea3a8cbd9891b55a6e46d50ce2b4d520cf60f6af15e2c5728b236484f73da6c5890ea28b198a8e462465308cbdea6919ec579214554b4313693c6ca355bb415b09298c1232d515a48455d1582af2e50939860b245891556b540a143c54bd305aa9b0d52b686ab8988ca4abd35456923868ad8a97a30460c642ad421bd5b156ac4c5ea4b0951c2c4cc7322a2b64a455aa435237e8b9266ad8dd650e2bc8da9446e469b15e831fa42daa42e868daad2a264469da5c94ac19091b424ab2462be2a494fd84a0d620bd60abc2da66ad0b1163395698208f8aab5aa8da2c2f64a8d9152f5aa9b1358daae2621b2342c354fd0d142a2b1b52cc4246fd5288cbf51b5eae426aa0c6e2a4bc243197a558970ad55b065225c8ca42a5252c12964e68f158592522b3991c4d46e7))
(br 85
(br 137
(k 8 13 0x449fc44a4c649cf6b0ad30616739aa0a1529dc748c12261a9b4c8d553888b9c50d5a60c2da34b0894c8a1254896a90d1aafd60890a955a1a41fad55095aa5428ff18256b9c56b562a8b262264d54492e1aa9b344996086ac3c93b9ed612e6909344abe8619234963113fc688c192c2c609a24b4ad2230d4cb9c859254d486ca531b5b56961628ebfc608a556c2c609112955ae71234a8912955ad54594c3262229d2513253cedaa425ce29c68b9c8acb5ff1b1471fa7bc8daa454994248a887246472534616142997f91522b252649892e8ac245292e8a82965b4b4e4294d71585b45cea3)
(k 9 16 0x749ee91131448a17ba94355d29b0a12b493a9c7394d2210b211da73a554a1a26b0c648a9c4a94eb128248ba5ff4307fa5462a1c4ca6e72428871d29b49c32536854484c52144a154a25450ac4e98aa4c42622425da425ce3b49ca2a937fa8c1e4d12554a7a92d4a45055ab110a069174b1a09b55a5348ad0494a9532957f94712a629ec2868e14d6895b2114319496763de560d6c51eea1a9adc284d104cc75a2a514243d5b099087fa127b1157f92584a644a5154b5fe4b5294854aad3552b43398ed254c50ed4dc6c298a121252a56862949b8da64485da4a942d522a6884bc858a45542b7498ff424f50ed868eda19257a839d0e12ad1fe7a9158e91584a84287417f9ea4553784b149b8e68a92d4ddea22457ce4529cc62c563ad151c2c3b61a3b495889018d8c91d27bb54d10f788a1a1eed58dbb5361016aa546898a7b18a509a2b72163b61aa3579314044c87ecc5da2027e9db316aa54ad1fa858b70f7a0c6daaa13454a11b6a8a5106f73a56e42d46a10b114a50d5e284c539a8e16d11a28686acc4a17b843532d574a6e3a3a439ab44a96274b445095a749a2b729e80c6ca1a362b4d17490c8d96246dd27f15a62a1a808a1292a1ab4c514a2955b01a08a4a42ad15b0d768284ad90add3946c4a9634368c2dff23))
(k 9 17 0x11948c49a46c90c949a46d512e132d541e461aa35583330fd1832d4754286a6452982264c1356964ba9d92ff12345532455aa5c892933095e84ba2a8d2f43fe2a9921288a955ae724648daa25d237f86b26c23aa110ead8aa2c2b51a2b5aa22d624cc344b85697b2f8ac25ce354bd1294dadc354ed4da3a7fc8c8e923475325885bc744c62a91bfdaaa1172264ed8691f7f87b0c1475424cd5a23b333b572ff9c90d475132aa12aed98bfd0a2264390d4dc245e92a5691d2b542ff8ab9e36a316e2dd0f4687bc3cd5508c164897324878d52f52e295927b39c4666622292932c15349d9323ac1e5a0a1529d49914a60ced33908a143deeb739895142f71dab92363c92a14286d6c14a6a9936f998a5688b705750a95335559e42ff075266928687d092a656ea17bc764648c1f6322469950b544baf43055e4957ac913215a992f64a296222945295a26543156ab9e2622ab709950972970a1142975b97b1914244a0e5292ec91424a88aabca52e642284b9232a57b88dae492bd5630f22612aaf12eb91a2b19489fb551b438972264aabc455a250a1ab14cb9d263147fa26ad0fa7687d3b692264d53b61a9b3443456e2dcd54391d44d095ec64455ea8486f344758e891d05090e637923344bf1d4c9254748ec54898d18ec8d62037c650f133fc9ba468cc748ea65aaa11621acc52856e10e3d652b723abd3e88ea85321495ec66121494754586c8d1976a5c89a125788e9f50950941424ed5c8b72e4a54d8a09dab908aab4a6ff24b09292a2a72183253469699c4c3d8ed4252e529729b43846582950c199a12b91334251a44cff42562ad22a84a3ad194889b04a10c189b4444a6d3222b25232849dab91da849134264aad5eb9d470b))))
(br 91
(br 117
(br 100
(k 8 11 0x10b3592343c6448c798890b9291148e3223aff9e9254c6427d12916b1d58bd4879414961608d47cb43ecc62e07d3587d85cbc859395162ef78c84cce68bc1c2aeab0b0e618caa9ce66ff9084ba4c97a9a730e699bfc4863292c2e1242445e63211ea958998389cc5cab8cbdc84a2eb18ea844c61e14347bdd29859314a62e41c4892eff20e81cbc4f52b41e8298bde3a24b4b10a4e8931cd233d0e20e7414c9314e88e9cd432f8488e8ee3ea641f50a1f52e2173309920c24e69d246318974987fa17334944ea3b0939a8642c5)
(br 106
(k 9 13 0x975293b190a0d4ca0d2ce649c3c5051752aac869418c92d5153f52e22b521a48c60c2c60d0632058c8dd3414b83a523255591d21719131389393fc98c8d8248d630d1ee52e321c47d92892d2ca3c8e1a2072b27e96a8b2374c456a9b0929d31122f0d5a8e91d27321a234b574a4e1e1d2b511d5ac3632a722e1078a883cf633410e651c5d2e2074121ea71312461b1755ae445d41398a1a471540d16444a0a2f21242505d286c8c48666a08738bc651a25b110fb41123464e7174b9255048bc8453a2e1ee9111e7992c45562334110d348e21cd030e64dd2cf2127257b9415152d74c456aad03e9dc9b85896a2eff24b0b12639c1e423fd2b26d07136959174c60e8d0a0c8d367d1d23c9623eab62a5152d1272f40c3789d92896a8a738b92d5a9173ec2e3251c51cdd331f42075992a5a8cad4ff0fa26e66565315ac8c266e92734b3988cce53151c5e1a4ed172b2a0aac436424dc86dcd4642dd2770e97fa072b1252ae16819413e90d40d6a9b1318784ba4c7340e830712d85a5e217451171d47d85ce54174c663aa1)
(k 9 14 0x1251031cd2952c6425b4155ae42949955896a9486a656a0fa94c6494ba494c351a9b01ccdf451f63229b251eb2d435323d5212bb1952a845587d234a6a654280829d572986bfc3e87d469564050d07f9850e7d5a886aac2061a3ead54f1128a41e2a48e022b6124b4aac8dea25b072b44952d8092352e1a48d0f2ae427724648e1a23e2a96bd43b94658451cdcde0d63ba347d4284988f39ab613414c8991ea8d2c20b2a37aa5c266426092540aae52077ac91a1dd32a11422669241e82f7123489070e684a6682e9292a194911a50957433ba0f218e90d455212428a82ace6ad84852cfa84c848387324d5b1546d04518e911b17424994b88d424a72129955ca483a5e2d67a102a1282a6a342ac97a4a6642132ab0b284a5dd31d7fb14809d214701629114055a2030b15b1115b170569370ba0a2f234b8ad3143e911569095c873629e4444fa62bdc5c8b92b4a739853d4c8bae453ca5264a484a5d36e98790b40446c248bae4102206172548dd29b0919287324e2ead0e9888e98e917a0a9d5645c23487988871f64b110fb1d1113e90b4460224b0b10b9292591a571174a6d6abd)))
(br 121
(br 81
(k 8 13 0xff30425ce7988989c4910fa8112240cf63228a7fc8c97748446468d3a4f517a06546e8294cc51b1960a6c7a91a76a844da16a589b9194217b4117a76c2c1be831d55885af521252fd0fa98a831d2328ea630973ae48ea0e4c5417a8266b31d50909474609093fd1d83c456a23aa144488943150d22863a46cc44c91ac155b1440d114686b2221ad1b1b2ad4a41c9712e9b10b1ace646c9740d0255a963a46c475418fc0ca5c1c9493f14b4b96c2dea07d9ba3223b1b73956a525e1252c35c8cab0a58eb9d72d1)
(br 116
(k 8 11 0x83a1684b44c11822530b52c6414a73849097fad43fd0942d564450b2d49891d7fb45094d8b90ab2e49645d0b39c2468a1288bfe9697256839fe42ca2c45090a5cad2d88bfd6a13641af632424a0a3b1711d306828cc2d56af0235a31149492d05561ff114956a1728b2ac98a2a92a6e462f494929988d1a2a942057b098cc0c4d81ce130b0e73b20e4ba3a08d8eb454a8b9b90b14b3b24c11ad1528a58ea2c5292e60a6e5211aa524298898a3c9b4bc2426d2e29c4b93750ce6d152c7556455214a43c92e4d91625ca555c75730f)
(k 9 16 0x324b509b6496a17262a0485559cc1a2a573868c256a4c4c164a2c3898222f4b5c8a5265a297068c26362e49b87840c977ea2aff0ab5698b09131818bd4b88b262ab26e1eb9a091b40c971724c5370f4f826e1e819fab919268c25ce08555ae481a1e4593155b140dab92d499818994bb463a42c4b90f2169739c24ff081a3c832949712e73848692350325dfe40c2f522730a6262bd478d6975caac45507628b56894a222d17f875216a50e64fbb5728ba59e46291b3fd323448cae5da304346829910f25da2ed12e2830962b247a95a46d8a16b0313655c3da243d7359064b15162e43695a88b44c55585aa2c5ca5cd74b348879ccaf087bd5096292325c98c3da2ab0359ccab21f293fda241c55c54c162a2d1a1f4a110355823652a539894a9516d107acb525a090910268982ab948af88b145c94240c94a4b0f688ab22caf62d6616870ed989ea3d54e4c4f528276bfd421164ba95721fe7d0970ff98b04fa9b2122bc4fcd6977fa85921ce9196a9b046bfe462154a3fc46a6d8273156215364c507294e70f04c9565cc3cff9187fa660e2e43e9565abfd822ac2347fad4e799a1e7311a851565c92b13c73a9c6b399ff4b52a2c1ccb983855d2e121cc9b4a452ae4569314daae1e262ab1ac234d74b7fa5da321041cc140c5aa5d36f513a4252e4248357a85922469ca6c4dc3c4394a4986d4dc0c87881a6cb93fe463fcb983888a42e71028d24240e3ab552a2c4ad2639d2352cd63fc91c0c5cc3d163fd1f2468fc0cada3f0f4da5da2b1)))
(br 129
(br 77
(k 9 15 0x3b4c9092cc592731da22276cc5a23b54286d640c6ff60876cc4970c61a48d98b05927d12916b19435259d949435117fb5473931305da46449b9cab182b56acf48f9fe47d31768d12861622292ad48bb78f53fc608f64bbb416d4f111830b3e82d63292cec8abfdaa17ab52825abb47fb567a1a2495424354798bb40fa68a3434ad6631107ab066e8aa5292a1b0b07d3466226250bd5924361723aca1c859aa14798c446a8f5476523a9095ec2e320d55063eff444a0c744b9830b5a85acc4a08fd99bfc689014957b0b115435fe504b50eaa18eb56462f4a51315ea9c949255ec2dcea30ed16aff869ea3b50f25292a2a98b9c8f84b9d46d1e47fa36623fd43232228e911475feb56884ba84949fa2d63af523a3c922274f6235824a51f4bc359212573ab4b905ad263a92a847391d64891c756b0d6aac40fb3188898c6cd524a88a3a44662aba088ec2e32465250fa11a3eb4663112020488f7495654192a863ad591bdc08d4596b3b918aecac95c243e84ba1e8f16aab468715ecc62225292868d56333b233098584fe22b50d586c8dfee9)
(k 9 16 0x11d23a24a8ec1cf56489ec761e3a6333b232314a1648792c5cf1b0f564929879ce8c90fa68e78a91d15b294652f0b0593c9ee5884a562c97a9193261243c8ca5c8e8f258b9d720fa970f258b9dff2b1da39c97849ea47ca77f8d11ab1917229dfee73d8ed314a71a23fd8ab51a218298cbc98bfd4ee723a6a9094c5da4e5317fa86361eac12d450c64e70992d5ea2d4e768d0c13294bd58a4952929a94c2494c75a28385a8c3b4e753858a0d5a20cb50e68d3b4e70e7538fa445194a5073b6893b5348789973992c50f2518b152b463a22229a5366f1168ad45a94a39b9c39e624c58ac98488ea52c511a2956ad113b53b25ea27b1d3b50b246163418e9297691921d2985a5d722b43f51d46b445698214d95c4491c75a2b5115569154748ea22792624454ab168b9c2534b8694b7ab25fe8b2325688f1dc85a0e125bc86a228a8ad94d0dfe3b4d521694d0d7229473c2494a3a4251d435da3b5aab91414754e50526ff9e8495daa11aa76ae476a22d11da6acf498a4a122ad2e45691a368911fe84ab26d47a62d1948d1918ec28616834388ea0c475297a9fec514111b09859417f9aa76842e829197e3aa11aa8ea126893176ae546464b914e1653b2b5a24ae13112325c92584c2c91bfdd21d25095a8ca9448daa5391d76ae4122a764bd5eeab))
(br 133
(br 81
(k 9 14 0xb1294b52523a49712d86ad5fe265eac12825a87d08525cfa25def1d426328084192f190978ec8dd2bd0f54c925242ff7692118291c9519115a79215a9daff0e748e9e535368cc75aaa109b4648ea5b171178c9f5aa0ca3acb5da25a3ea94ed22e465dad50ed9682fc7c6b1228ea0e7d8caf52e504215152963b1726e8cc244665aed558d5474ed1daab183292027688525e12bd73ae42bc4cc744cbfe4604f14d2eff426c208d2f51d55d0450894bfcb9608b94251d4bcdc8888ad0450ce93eca5fe1d29109748a42798e8bd5cc8e9e14b88ad4b9222a09111424bd35414c96aff0379d4995092f1d838732ac2362a4dd2386a5a25aff2ae8299099508733fcb92ae831d03aa5d23297ab14235154942369cc8d1b2914b5588d2ad32143a0ab2ab5287311a52aae532d7a84a6ba2ae9aa54561223496a322966f17050c8ce78d81f4ad995425f2966e994a4468f68a809a691ce86831dc6b52aae3ad1)
(br 73
(k 7 12 0x849ea5cc3c64a323fc9b738569727aac521879192e487bd5ee1a2b12869cc855f3f0e99ca42173218d8d17b823296d8d33308d154abd062bc3fd1657a65cf070838c82e64274abd5615eb1738c51424dba49096274ae4f587c54425d2484f73a4ff6a83ebd4d55081f4b540993210b53d5099790921c8ea12505fe7d90cfd0f628969f456a323e832cb52f21eb176b544a61e3b65a8caf57297)
(k 9 16 0x13b11525daa689d4992f494a5a57a1e2f52f530d13a932306761d4991831b43cf3212322d497a592b4ed2987ba48ea4a0fabd8cbdc1aa3aa5e9617a52daa974387a9a250a1aaf15a7a8b586a5d0f58890a4b4b17a2f6969fc641ce530f74894b0496b55ee831aa5e982354c12f4873dc6094a6a97ae941896d342655f15121968af8cb5419c73529aa76932c150823290d2dab072027489bd35a2a50afa5919309213a4e6c15a84855f072321ce1ac1648306b2872128ea2a454c192ac492bdc11b4d3d94a60a2ae987ccc6a84356ad511ad19088d7494d434e915a3557274d14689d2ff1a2f5948f73a4b90faa11424bac4368e94bad4435627f9eac90ff3d69a15e8dac4e98eb44ea20286bfc2372d52bd47fb450e4844691b8e890d34e946dfed11a280a1a435eac14c83e9194963af70b54bba57b2321e284c58d84b5a249612af41868ae4f591896a52ad2847715a6294c50925629a26b0d549450b14a6a5a295dad157a0c4461a7a911688f592c8c7f97222cd13fe464183165aff25a45e52b90c594a4b09399e6962b41e462a052eb90b26882574daaa95725555a43c68abd4215ec125d8a15ea1212ad0ad4bae686730a54584558a8d286a50c20fcdaa157a0c80a1a5095a132a792eff2bd8a0ada7a2d7202eabe9aff1162655f1d68c8e4215a5c9293989b2e6469709b399155c82bb2b484e6a525690a5e12344b926c68a94970a5418ee4ed36738ec3c509366894b4fc4697ac11a2a51a284c5506af7486089735ae4769ea52ab492a3252a84a0a3292a6c9f94a21a92a32af3d582830a1928b913292a843a4a192a6e3a505257ac8deeab)))
(k 9 17 0x888ff262bd262868bd3eb56469b2521329b91b440fa839ea6b7fb1426dfe18affa58c1182a723a30622c5344e654ad49694ba0a46235822be5c931485fec17695f1fb2314f8a8876087d91a2e76ae44c5fa48e1b1d26226e5a45d3391bfdaaa1131848bd7f9092421ed15a4a623b582ff5088ea530968860a9ced4342f68214ebd8ec1c294e642c243591da09294754e849daff5c8a134498a12bd41c5c9a2a5142689311c57b154db9c4d916294f510ab97b8459ef31455261aaa71ea849ac3554e1dc9b14d88a2a92a52444ed1da5eb9e62a73c91114b1718a68bfcd74b1364253b45ca0bfc7fb9d1d5386aa9d0e17268bb4e717268c5c5398a68bfcd73d0d51a250bb51d98816516d1528f514262bfd8321142294c52e4d63b47b262d50c99894b1d53898c44ed4dbdce61fe53cd18ea847ea2e739fe21a750be9176848cc4a1504d18eae4888b5264771326b7fb154607fc047fb450d3a5365c9313d44456a445a29b1fead0a52f5fe6aae6969708b916d55c823ac54c9adfea3172508d1358c52e4a12189ca8c295a3212c88148536242314a129ad18abfc49592889ab0da5abc15c9b064a65423fd8a5c88d689ace62e4a11a2629726b51c6c5293610d40516d55c8c532511438a126d11172d590821a1e55a8b6aae51d74c3c579ea3f48b8af92b554222ed53d55a22c4c5ab175c9194c498a3b251119296ad54dbde46ab)))))
(br 87
(br 117
(k 9 13 0x3d4469235ac341379ca0e47c756ad102c5d3094744ae97115a9214a468c758a404e92d4a10fb2d61ab12524362e9090d91aad82ff1823ed468389d28c7da5aa0a5293146ab74851c94b9146c5172ad09bc76122264a5a849ca61ee98585ac1cc1202406722028d2ae2aa32729687dc7e128eba5fe136b52ac9194653c043fd6a26c41ca61e55ba4ad88af42d54e222b524a87a9dd2283150e987c455a12a52c9b5a9572511a558ff48c43a9d6b0d11a559175390b45c859458ba352b190ff41e9648e323fc8cc8e1aa16083dc8c8ca569323222d17968318f73345e1aa103ba8c8f8baac4092342e32b55cb547f8264fa4f25c7fc1e42057ab83e97b25a39194b52583c2c479f6ab899621f4ab23c23e2e232f7859fec10998589d8b841c85ff0716241dee0773dc973dc2c338f6ff1fe8bc1e422270b8cb554242c485fe4752149c1d8ac9)
(k 9 14 0xc5889aa0d74b609250494f70d64c44d510f4849dcb53924296a4b4b649094552d24a8c9acb114792d2d7b074d8c104daf60e60ce45c97a15b11485824347b4b15a92822d5a4d542ff60c554713076a8489b15820b928462a2462b4697133d860a2aa5c4d1e1aa95246b108b9cad2324bd83a2a2251523c6a911495925e9ed07a5c4d3623c2431d83843c1daab932444c8f889135688723b1783b15262c51129424a8955c7483855c76726aae448d075c95a4548aab64abd04796c7b252929ae960755c943394fc3b5724b4ed6886b92d2c9e1da3466b331a250a4a2e525346874b3987f9f48f1da1f5196aa862ac151c2c44d26519132468aa8e721134792345546bd11ec9928b940519424b1246a317ac521a205419e962c97e93b454950ab2994b3da87211162ca9713133398ed9ca2a2c92149446ca696a31254aac582fb2e210238c56c229c53c948a9aaad5196207d6ac64485aa3ee524443e9f72911642cfad58ca540bb1328cfa28df6ad232909fa464fd6aa858214b3dc949d93b3ee42242a2a727b22e27191123e9629b07b4e82764284a327b22d0e4252558a85920a38e9278487d9eca38caf4479421ecfa2043d9f6420fa50c84a38e828cfb1945dfad55c860c5d0b41c94c5441e971114b2ac60a0f4588a542e91d11a40ca62a24c929ec306722528da5a2cab88c4d8af3))
(k 9 16 0xa52228e90e52a3c88ab48e91d46c8ec454aa31da8e946146a55681754b3d2b49c94628ca92ec75e64045387d9da8781849c6c5a93d2c5db033f9473f0769270d1dafd0933b61a3b5fa7f8d9133ce1e1db133ed47310485e70f40c21e6290c6ce611d81cf513484fe4c50148546a522e50d318788ebb60614b9ac5ced8583cca385cfd277da5daab909729d0229e623548f28e0211e872366a93179cf4799220b642c6c8dbccd598c4d1216c7f13d849138ea14a18a73b6627d91d46458cc498bb4fb81bf48da2644d4e25df6d52064c4e62831d2629ec252ef310b44c8ec5d2e3f51b52a8d724049116248c0c4562611f15589fc42e864ed2723e0679884a2ab189a5c45d134b8791a492a462a28250e026952a8d5abd23621e40cd529799fa0f6978888991381c4453bf44a54121d212b6abc4cfe454e71b7f88ea145ea3afd10f44e3af35cb14569a21a2f3a59033ed6249c5092f0b29e94c3c3b542359354a494bb51153c0c344a79aa227d94b858ad3440bb11569294c5daa781a462626280a2a8c8fb216ed90a26a121e8ca364660621e4e4651189ab414b98c0c4c622f34391b0e64bd0cf390903518ed2173526a9695b1189b454a2870b0c5908a7344ed2c6871b094ab61652476a8636a3252314d1889294dc62cc62b0315a1ada2628a15183090a8a9fe364452981c4dfe4f436c64fd27a7e87dcb4eb2927a9690344ca38c8a1a5d3d908fb45dfaa51034067a968fb27b177eb548d8439471b10e87c0d1394bb572c1))))))))
(br 125
(br 99
(br 127
(br 116
(k 9 14 0x1572d11b3523625ab961ca456965468ad236521134bcd65ab104e95a9b3145095b355584b502b96187a8693d6824e4979aaac2bd82c3468ad29d2325c3f91b072aa96ca46291a12f1356cd54d4c85f14e8925c41d3e61c9c4187d53a345187d448a34b846a8e0ec5083194449828d338fa11260a0f4b14683a5c4ba0ebb96a6d7b210ea55856cd4879874d4c933534226aa26ecaa6cc45d92e3169b2d0975ca624b53e204896182629b25e2743042a3e9b4ba8cd3355e8195369aaf43490e49e6228c7b10651c5d139aab5ab0113a5555a30c48d2eab4682b4fe2b48fa575d46d056218b455e95d1621cc9b21d5b4117a0f24ba6d5b456a84db541ccc398a668d17a3cc5e9ccc346c841fe86354bd4d8ab083ad92ead46c8c5693211aad5e848ab5ab27a68970fe2f4ad5dc8c44c6c29d1a5ea022b5ab279ac2491883a865a1871f29c68ca53925a9191f48cee4b60e68d451a12e30d832d20f1f0da839831b17a2f577234d82c54230d732d1626d14248d628d2462029b4baf66a29c5882e69b074faec2748d4b5625ea0c2c4af4a8975c94d53b0e4f05)
(br 131
(k 9 17 0x32456be46294220d5a5ccb50d2a29c8a6c7d278485369234cbba0c9e2a0e669bd4ed3565a34ca0cb4c90d10531ec99859a741529411c50b76993151924c5ab0da5a54529921428d2b44fd4b56af5f2282a50bd20d5af99689da831f1772384923246c98693129223662c92624d9314694985bb440909489434d07aa16950ad1f5a6b95288d648ad2e5db418aa8c2b5ea12734e82ad84820da25cbb42e5da56d042e5da2e50b56ce4388bd698a129d1b318a84ee4e286b991d242e67657e2f392e2b29233f839d951a69cc61a099a59cc9c8f5a0a547a87f49cd33494148a0c3894a1c5eaa10714585e9c50611629c2d4669ae65ab11a2568a129aad22ea6b15f22b45b576d115a0faa362be53215a53a2cbb28c2b54d3c8634687923415a5cd34f3330f246a8eda9b1762e456aee9b270ad2e69a29a954cc2c25a955692d25a2ed0572d3528d12e43cdea2caf55082ebd479d95a28d0f9aa853d54f52e682ad0a30d13234d5a5ccb5623cca6cc50d131a689986a85921f4858839690b7c8d313693be662ad0d342c9796ae46992d4d9554fd2d07148d1b4551b157b2111a4ce1a26c8d1ab0d508284955da7c69a94a48eda0ac5a2294bd0f6585072705da6a929c87d2747fa090d4b5625eb4d7305)
(br 121
(k 9 14 0x254b911a8da1ead087d5452a352ad106194b4b2c6522c52d8792914e34c53a354a29d934b25296ac636068cd48d52ca626f51314488d7a858cb47d26a44a343565a46cc4588a6ce54146bd5421dab117b351da4a9632714a5e962d35c8a52648d28669ac4a690e7ad0414f3534d4635626234871a61eebea19c56331568bd11b2911a29ea32b5334162c54314bb918569a34d93a5218b231423555a2f58a53c55462b434d4356850d5b5568ca4568ad6acc45c95556c5563090a0a64b1688b1509655054d07f55899a2cee41ab45296255976d114d44895d354a8a861d3662a71ea224c1508bb0f64bac5a35146852bd446a842953a5eae415b4ca35565c8998d68d52b444f8bb1ad1a131554a28d26ab66a2634d29a4c54976b44a289fa684694b554a8a6cc499d5506ad03ca969a5eae44544ad36924544ad36aa1635f52e62a7938a513196ac458b445354a224975eae45288b5e9621f52daaab5a72112d25b352468a94a8d5084ad61aac9cb0a9ed35c8a51b412b418da42ed091a6450b05561ed095888b292a10ba33a554a8d1325c8c3529f5a305)
(br 106
(k 8 12 0x8dc14235465888d2f44697af989cc46182f63e9b518650999ca634317b358988aa6c61c9e0b010952c68630c93c14b13d860a6d3151c3418cfa4688aa5b134d83ea649b0911f62a988571f46b1be1a8d5189894b2d1a634c69a1e630d58a8458887a0848a0c8b28c3895f4d5068713543c4e625044ba2a98a8c1c4d398ac6121c48ba2a8fa0c8f94ea304c90f619a8bd2349aa1e63137c850ce4534f643838d0cd35889529d4611b4321e2731869414e434e82287353c88f9ed1b43d2ca1a960f2a51ec874d91746c4f8c63dc7da62731f85a8c21e62264879c8bd264879ac4e02ad)
(br 141
(k 9 14 0x29ac30bd318f94554d61c0414b2d2355625a9b20a7d5d89b136ab80a840ff2149d155587d30c9b5db444d94e5581f642635db144d8bb319a626ca76188aa84b9344f55887cce45ecc418abd8a87aa6cc57cca4509a23e53a5ecd626284a72be2daa52f4fa3e4bd80a6c7a89b688bb2ad422f5733517626d7a154f555b16420faa10f634d4a4dae44d9415253ed11565ec060a851724a5151db3916282c9d4e17b132c43b9a28d459053b48d20a8990544d1aa124ea7315561295398c94894a9cf2c30a761a722f50142c84485397ca525ec4c2f603054db04aaa86a79764d89a8bd62c843d66aa1ac4a629c53d0c53a6a5593952d362244dbe414e794d89bb68a79aa9577213185ea6da610ebb0bd3195318e6a8b0997c86321d4a1948d5ea6c14f4e5f3439495b51c4e4897c89cbe5eb439aaae26ad0854557a17d722c54245461ce54e13aa12c24b49d3b5122c4a57aae453843ac4bd38ab66a156448ab7a97c9aab49895a30dea30d12a74692d0852f9864b5624557ab908552942ad698a72634f26296a6a89182448897c93c3ea02850d32354a6491f03d19ceab90ed3291aa761ce4809122648123582234ed2f9472c34b57cafa263e2345730e9e17ac92354f1514d4d512234a14b5017c8993b4bebb4d811a5f8a85f5daac80a424041f6ab217caf58aa3)
(br 96
(k 9 14 0x17280b0c30e027b101859154d89b648a726c4d94c4054a43501539ed86950ee4d834aac7b26cc614b0b15a8598aab0674064625433a147999a6ca61a30b25a2f6029188d2547999a6c1a64e406464046b99aace62243da545789552b44b961c844ad862ad425c8ab029a54b993b0da24852d187014dc1407399c85232031f08d33a5a80c55364a42948d4dd241734b96c7e1611246aad8aa3058ab51a14aad2e4952c433c4e16284a72b46895a8d1a256c2cb141446a1713558a508955a351315e950954153eb92262c5210f70593a9d86252c332461ada54ca5b0e17212030521642d56415861f50d64c4d3617c7d2b41f51a5c846c7d5b0b0811f48d5288d6482665a951f48d61a6d47390c98690d948808a12362aa522a86b2445d4a4353229d9219246c3652c34a8245870d1314a52d3c91a29d56ad589014a49f8952b4c5236530d27253c5cb394198a52133019186b42ca79f85f4c45c94f29a586523446956a199c554604dce61ac905291a4cd56ad9cbe44e55a55446d862a324ab1326491ac386ca62743)
(k 9 15 0x40a9486b244c446a24f56181ed36952627aa359223562a721a469313d50d6488a9f2d34c56242c7ca469885f7aa3556a11da225863d54a20ac3115a7ac4a7912ed38881086c569eb1186a09121874f299eaa5698ed1da75204808408f65a76a9536b90ab2c4e6898a52c5a64841163994642f909b44df2ab10b3e6424aa26990d34a92726c289430b34e4226c2894255c2c94a16d389a9420e4e2ae1622c97295a6b1298d31da2669f2adf242caac8c2551a85ccd4a295a7211564c839d56484f5508d146cd44d95694c2c4db4d4a09b50a94404a19aa16ab7cc4cce47c68a029508746828aac99234d376885aac8d34d4a42d017cc849aa1a85811e7715435a6b13d88f9c50b2ac69956ed1f222a98bb4f938855d55411f331289428d0d31a6468c6422e4a242c9b80a942951a44cb98589da0c7b2944590a3dae5a6b151831a168b26c4b529b394e7b1564688ab45014c83c94c2ae027322a8ba174b52a5438a1a2030b918a78b88d2941a50646af441a02ab8aa8c2d2aacd4a24c4d215729156f9469014a49abe5324042ae027c8d194c2c9ca52f5529613e438cc498a5b015ec4c2f47f2e43f9a53e1cc5ea468b94c768fe574587705cce52913e2bcc4a215d2e712468d518831fc3b90620cfe6910642d2a539cd562529ac241fe530d0a3b387353841956537ac54115a0a55564c8771fe530b3dac686ad)))))))
(br 97
(br 116
(k 8 13 0x55967230bb91af434e2a28e3fa363617b35899350b14684d51a895ec266e1355e877224d1a6c246a97b190a7609721594acb48d14f4a91b4d58c564ef311a578892548aabca74c85794e8108faf9565655e8d6085186d06d7aa5e6a815c83d62a36d3449cd34a84b9753547cb40b79ce5a9560a46214951354292a5f11e754bbf44a8ca688534bf1525dea8d5889f25c93a6a305fa27e328f0814d632a75ec5c8d91b9b92b183390af47cb62e3443052aaf2cca79391b4ad370b93f94f171726887f598955794f2726e1fca722aaf938a78fdacba2531b4ac25d153051b3715e2c4b90c12c52ab33f9764e51953c9cde47c7f2ecb929e468da1b62eb10a7368b14052ebd9a89f068a6e7ebb04aacd82588fd5c9fc534256a2fd51c7e4705)
(br 104
(k 9 14 0x11922b294d48c91b23099448aca648d2f849112428fa4697d4b0b0fa1c438a1562535194550248c6b23c5f4686b1f48f1124291a34cfa5f52c5c4663e85bb4294994f94628ca522a52ac51e11558a3c8aaaca3738b32c45da8c58a1447d66588fe17d769911e5190a468857b92711a853fa960a0fe939770509bc154a20a8f58a144a84a95c9c93142a2a5dd7cbea376c6c4668212796d042554a46d362e4b49691b411154b52152852c851b4d858368994a94b2d2270d0d64a913558378be4d51a3652051c851b5f23e91d450b09126495294a62951f271ee8f852c9cff1b82846a2a85a8cf710a26d4a28c85aad1b2111f4da162bcb92964e57d278dc15dac1048d27acce56227f230c14ac9e82132b39a851a544192a20c48cbe60a56829912e5667225682b10b12e43d5628f4bcd62e095a0c9c49cde097a7c5d27accb44c973350958481a52b458cc8e0a0c193c2c93c64a589f23e4e53d317bc6c9c8a3a46b98c8b198c7c25e5a2e66b0f76bf425b4f8995f8d91342418252c16425be267f0f5426530b9b852a7c4492e08382aad822c50559d44608995988f1fd4a491137e8fd53612304b329aa5829d64e26417c8fa39032912e44cd447a62b10a69fe4217c8f8ca962e1fd2b25676c9c26a71534fd93c2410a7f2ee0a4d5477ec6c294b1469350fea5052a36da6997e424e5357ec5c7ea8e8289d12d3fa9452a366b130fe20b274b4b3c853e2aca51fc6094a9f359662cca53b814a6d82c9c6991b2947844e725dcb42748d7aca42943f8f295266b3212fc2e7e12aab2624bac425556529294b5193b5664c52d58d1c2ad8227c8f52894a328f1328759c2e1ef3)
(br 92
(k 9 15 0x9d26caca2681216ac89b89af42ce1673ac442c58c9c58c3eb2ed0a57383cac5da13b3f4542e8deb32960a4343f91e53c5c588b34e94e4d9212c54b0542c6c1775f829da20294d1d1f28e8fc549a936bb3a8b8a9a94cfc968f5a6c7c80a1a8cb9c8ca9e112d319519afc5c9b90b292d326d199f91922ed3a7891c66bf0529e9fa46859198fbb6721448113ab10ca4d9238caf448dee9fa3eed92a8c4d8a33a92725b1939c4a65a11f2b26cf5a6c2d4a2168ca5453d3e519d496a960a4a50b216a321a14a9b94bdc49c9b52c15dac10f747d7a21c4063ebd9a8a3256b11464baf6522943d50eb1146588c128c8f52ca4438a34b858a5d1ebd858a312f3513a4f94628d2ebd24648d394d42551f2d4bac4564b128d0f4b828e525f3ca962e4944392a589eeafcc428e3e93c2c2b29796a6a526530f127949519181465f1450e41bde6319768b30ba972524ad4f9cac48c92ac182bf424282a9e4e1314ea1c456268d8bea3a7885a5489a0a486169d294a3090a5ca38b8d38a86b2ee0a1eb294844ea1c7aa8e165f9f8496163f4a58b8bd8ad2c8b85eb4e2a24a93bb4a585d644564e1c4798590b45dfab12529a9155e8bd4d5fb1301d6c3299fa6e9387595c14a39053b4a5938a58bc651e1130b20a85cdc25c409e66a1e54b1710b455da5052a3c8bd90a324660b274f89d1da1e66a9f0d3478714bd1c4a8f24d529485194b919254b1478b1232ed43c2c7aa324a535898a6a948caf64258a9e1ef3)
(br 89
(k 9 14 0x44cf93b4898714ab24738f527616565dab12020714e8faf99393621cb59cc67162564ba64a3e169916252cb14e891294b123293a760a2c5da0b14ebe48ca1b051314d89523e7bcc632ed4281c47d405f282c9c64a6d331b232869ce1361ea754ab2492a1a4b5eab107d92a0223e1a998587acb426e3690a267d7c891136954645bd0a174859bd2b0d8283ec3492c2c82892995ee9b76b0460a3242e024384a50a9b2948092342e1a9920223e329d8990d13f49e1a9913f388a0c9e029d8290507f91a0b2709cc6cfe405058fa6c1db1b94a0b19212ac91fb59394ad1947c2d2ad514d4b62a242894ae1609d9aa24539c449e2a899fe623b47d26422626226429d1924ad2185a543f87f859473b4e2b19284ecd4a58a525ab19fc2dea244649da9521653a8ea521e2964e1aa9544e8e9d8cbcc226d53b41bce3054e8f70f331226f50f301528c11c485a470d21691c053229298b0460c1498bb44a4e248ca4923989d44667e4164e1fe9e6f60b5426d4faca46992321866248d0b80a952a4ac91c34506624c6569523689a1e52d3f85bd562fd)
(k 9 16 0xc91417ea94c114a25aa560be4928c10a346b261a274a38c88788da4bf44dc3452c652a042d7def31058c6c3eb04d598848a6c895652792c542246092a44d664b0f1315884a922d50fac194c341ab294aa4205fafc6cfd23eafb56631976844ca344c6c1f49d2f626d524e274898482249ba9cfc5ed1e272509d24ebd9089928e9aa74bd89c042c64a2763660bd5f223ed53f4acc6c26e6e57e364fe563544a522c193c3446e6e4d63e3549cb064f01060d163e46c38bf4c1192d59f8529835f93c660a103394d49cc348a94117b5960913565f3251625e9924351b311598686a94a95416022c6632b19228e2a7c8bd3546aa04a54d602354c9869350ca811aac992a2419339519fa10297226896a88088f40bf54a2043eb24ae9faa522682946d560c64589824c4294b142cd6363249aac4c108f94a95faf58b9214c444c942748d84bd4305fa90a128a88954489be66217a588f731224f9113159289092a2960b5f182af8cc9c294c9909f21f26513a5ea264a17a89304a5a42a58c8236433707f1cd634708d57d2deb17262494234f24acc5122872144c3562a52982294c912ad598d2e324c49ad2c2974d469a7377ac3de6a7)))))
(br 121
(br 87
(k 9 18 0x22a485058cccc8c909247192322558b152b85698b1507d5d546294c182c66674f21608d9a8ae2acb33a4ff132429585096290996264a5eb0b9c891ade1ee6709046d6e6b130f59483dae4ad90c2cc211b350d3315463d95c748e9419462b4e93d51a1ec56942749eb6f0f6611b5a6254e911a5ea8d8b33135898b6699fc959555851228d1356864acc7b28deb0b8acfc9aa4a948e94d485962a0c9453a172129e56a33293092d485332433b13552a4a90a534b398b112d4a5194a8a12e562466422c5d33b25229e6b13141968b11634199bd62b0f0b19283dd0e4248c2550591c644a96f3b563252472d2864cd43b7c84e62771913e4a8d358c9521a58649da58c94a090513a46b24a59dc65219c834d4199c2428d0b5290b2356223592f50529933329e322f58a85cee2b0726a5e9155892146525044c857ab905f51b168a1462c4f941cfc464892f8c13e51641d2c2ac6495e327cd3e261624688f85d2c5894a4fd0c454ff4f19252a7e3248d2b91ea31424aaac4f9622b51a234c92c4fe837a89aa728d50d2b53c5c132e9398c555843b256609956973212c4425154cba4f611a2558aab1255698a1ce911628f5c9ec8ca2a284adac84fab4a19088d3b52a17ab9828b9588acac5d2839988716252a5449696730ee62aac414b123d727b0adac892ab6962854a64ace1615a2cd2b212c5050a15596713162e93f87ca64a512ab114ab30f93797a1744b468e9494f51435958a0c52846c660a2529929a9aa35d22648d589ed4f27)
(br 92
(k 9 14 0x11e87a5c8c9bc17d464b9154650547b4c47a0e1e468c167e4646988e539e61e7b0f63d4d1438bb2cc7b25255642a33787912a90a2c9724287878d31094151969b44a147c2c90a0a23e3210e3d97c8f7eb9c3790f1bd3a266791ad0b529133a4a50f644cc6415a69d479132a3270f6485a73f2170f4b88c98a31d0420a8f939213a61e7b53829e0f4122a8ca0e8f24a9da264788aa43072fcfc46515a09ce233152bd3d46bd20a34e2a4e5317e8831fa8710a484ba17723174ed38a5c3b61620c79215faa39f843acc731a64a5fa831da3f515a78ad252fd3b4e68b25229ce64a5252e9ee1e174ed0f63885d3190576c9c84a0a41e4a8a9db0b1139c88394a62fd47ac43c8e9369fa24e9ac249ca62fd1431511751c6456a6a20e792869b215288148c505254e8835683d5073c9ec83a6c9c1a256a0f4d90907928ad8ac2c9ca62fd58898bf44b9235892774c243e8d23892258c5485a4ea093505d41c9c9ac2cf32110745d4626a9197c87a2e919cd3b24641c9e43195e9394c41e907a088941cf32529e5064f1508ba8c7920e9e50492a2f4b93c65da1dad153c3450790c2c91bf49d9334ee0f190a72ab338c8a72b23ed860e0fb611757614e53cbb190fb6141c9e0a9f)
(br 122
(k 9 15 0x2b425d5b350bb5098a144a10e260a8c49c39d0d512e90f49e6b2156be41667f4e98a29b354092743c8782eb44a12fd1ca6a048b8e9a6a6287cd51a2ccc1113859133f91aa110b49cde227272270f9aab4519294d626c57caac5d95a17d665388bbe48b94985cfd0f10b34d4242da35943848cdcb3216d151827e5a46a84938feb313b4f93b3f8d39bab47c93b4f82b53e6b1751aa790890b4c8bbf496c2c6989f7e850ce6163453146d347e8f6184813451a85ca52a242b3344478a118250c55359fc2c2b4d123e528d14e4855a4d539508a146be626a50fd5588f28c46a55761f4a524e3da5489a4e8d538939b4256167d0a321d42fd59b244793e648be2b4e62948aa5a6897490a742e94aad039c860e4fd47898bb4852d8bd44fe1a25392b094544ac94419293c8771fca722653a3e8e44ca71fd4aad07fa0a5292a744a8bb479060fe94a550212ead2848f0feaea9aa4a568e292899fd4b2d938d12529d24e8a95921f419289f9fe52ad08110f4fd253d983594a8493054a27e4b2955a23c839fc3d916478feb3344bb2d85847d1c40847cb4969714747a7e23ca7879ec45e2a282a6b465a4a4535a32d14f15a3931455925f21e344afab4fe286969ed1ea546821f4159c9425e2e8790fa0cb429429ce74787cc49f91741ca5fab1)
(br 82
(k 9 14 0x4ec9c7f3f43f8797e9f4908c22451344c6427cf21f24f88d3f61e79448d523c8ba4e9da7c3da42356270f8ca9c34d623f58229b2734c87a0e8d909171a646c1c469fb0f98860b24469db218c8589fd0b3f439cb17ecc4b29ce2edaa908c248c6566950b12ce2a9092d216fd454a6c864e1634d234fd8484b521245159fd84890d57ed3e2618c89a129092d8a9fcd32264394d4a88f58a3443d6289bf6624846aa545d8de8791f1314f7388f4693f058ca8458a42465219d9194fc5894643c5d0f98850963090fd34d621a6b126cc43f87f69c866e2530924f2111e3f87e9bc7f459159da1f3110b48983194a887cc5192629510f9488f27c39c3e62b1039cdd274ecfe22e7349d3b4f8732126387c854e45494b041fe7e87c849f8a3a6ea7ca49b9159fc84fe4a51f61286a38a14ec3fbe67e16645d1ca787cc44794729e1f1989ab42561e1fcd341d0f051a369287cec959a7270fe27f35b6c4e420bb5d24e9b89a2352b4d11a28c959a6b19b83fa16185a7552aa1869a8d4a9454d626ad849231ce9bc844de9b0944c2350b2f8fe42c7f599a7278288793e4d1666097c47a424388f21e8e4ecd685a54558de87c4e32d1)
(br 132
(k 9 14 0x2644c8993254220b274faec28437b1532119aea5592b30ba4a4f9468f9284e90fe92891d552e5dc853213e611c5aaad1465d8a3629411764bc844f9855a4ed2724e8f27693a7c419170f53af49187b2ce1e074ab68aa6c8d251f22c4ad3d9675d30891dbc3a5499193589cfc8cc3d2e11f470ad8cd3c9dc1c6287142d5a59cfe2a1061d29947ab420d5ab129c44942688b11063fc4d5aab0e94c80ff25acab56264ace4e910448baad28e5dace4e284c534459cf641ab4448b168836c9c9756cdd3e18a56be4b30ad99c54bb0d1418f9568369f2ad5597629aaed1cbb0a67f59c9e9e11aa112ad11d2c5051454975086d25c7b68ac43690620d253d8a09b47f106a38a8834bab411f273168e858d5246b1324feb31a22268d62891ac49916238b555abb9f8d131468ac429a89106f928e7b9392ead0c5a388985ace1e870c51fa9555942254830d54ad3d5a264bd325071327b10593be4d55386898a74aac4a94225da2b11217c87ca4e83c84e94c8873a5aa49d3724e9ba4a5d24f471253a6df2358ab4fe2f4356b22f4d574ab4257078a907928aaa4a5e9fb591a274974c993ac51e3442b5f22b456be6423443fab647370b1414c53a69e18a74af63225da2246b13a44794e7b1355bd069712590962f956c9c2848d5d8d128562535412666f48d5b074f89092a235d2ab24a234a0b552a0c3417493590ab4649aa132ad2f64215a44a32bd232d574a9c50883d3525749255692968ac61e73)
(k 9 15 0x47ab4b329c32499598ed3549b876c3e4b5956a1c29a8cacd926a892a322b4d1acaadda950acace4a1f3314b5150fe1eddb2556ac45993e6a81fcca4191b1558ba420c955585865ab1748ab2cc4fa9e330528e2b4b1224509294d55b1513556be4284b19693526af94655a2c5fab3a79590ad98cd43f663472930b07caac42dfab3508f96290520a4c5fab1688b1354f956db442c8d5098a3555b1503466aab4690558850cd5aae99f89dab4570ad22556162ad59d1e1e115304f9539463145718ae724a62be447c2d6634468c15769914e1fa995991528446cc55ad504ac64fd598379170f53b2425c314dea31768f5688c88cced170f53af4fa494a3c552d24e232ad2268e8f24e34582599f20b393b9c2ad828d8c8b3142568a12b6322cd8ae78ad3c26ae93460a24aab24aad7c8b118aa308d50aac58acc42d1ead8acfc16256a2c46aacae25315495192333553c3d2313))))))
(br 115
(br 92
(k 8 14 0x3fa47294c61a84ac489897518f74daf4506128ca948c91352886aed62232ed10d414e225c9dace16b1276504a0cee3225a80d048f4da95473911952b045655f296306b3177685dab459a8d6227c8f2963d91e9b11926cf6a35ec9420aa59c8bd42852ab57610a21d773546452a6d471b091c2c3de4719232a8983177687b3060a48c7311f4650eb310b48d0e8b93146676a30c151967055288f22ea314a4152948d17a794c0e287214795184bc5d2341ab44b9054188f59cad6208121646f7414479594256282a0c2631f3d9315289fa631f48c85a3f3b4ba8d7afd)
(br 137
(k 8 12 0x14ad51563454ac11562644067296a2aa54d9150fa52ce516ad02b62a5988d52a8e722ad8228c51acc4d9665f6ad3c22a9193926b1b7c93946d4aad4d86725a9b07cc953252ab464b0443936d559818e8e3567691a6c929aa509a2122b12f48d2955b350b31f487296730b51c7c264bd22e3186342d7a22d32911397c9468726c858992f53651a955a26456a168ca9442d474cc9493a3247e6a30496a726516260c5616d559a3c5e94a48c4ed667cdb45091b151f22cd324650111b1552ab6721f259a8c869664da6426c919f2715eab64a20c94aac64c94479664187d2b48d518c555ce582af)
(k 9 13 0x14358ab4609aa6895aab1f264ab2b307ca34d55086aacd922469a9f28d236a588f9edeeed13e43876c7d460f70d7bb555a28d7a9b08d11aab609aa24e988f74163273203237e91b15651b05a223295404589174a90e9394c4649bc55167c8fd2731512b199da8d5a42d190d18aa0285a32a313110f278aa32d503d90147c9e16525014c63e41451cee32fd59a949188d2f50651885c850117a5299319608419f48d2cc42ddad131441966465017bab44555a0fa52c55a24561a1a47d1a259a9632217211f31748c52a4719a2a8e722cc6289559b0441966ad0ad2ce16324bd8c8994da8c28e462b5827c885a6567451062169959c9e4a2cc48d062854628d0559ce42cd23b79ee7314659892a46a3608a148c42d4682852cad237bace72216b322ec11ef2339d14598b34a96282c9dfaaf21a8c8992c4a3918b193846976a3264d112a4dd435891f1371551ab6362c47ca8c86a6423d6242d274cacc28d7a2ccaca1d62ad92893c04a0897949064ec9991a544b94ab11762771f4b8b111a85a462aa324e2ed0b9f858a0b274787b2466494aa32c5058facdaa28264a8c92a62a0ac50512352893a4701ac8a551891946a558ab427ea3919051ec85a3e4e354a532498ac5058facdfb09)))
(br 133
(br 81
(k 9 14 0x4248ba6ef526ea3992528ad6ac4ca39152f48aa12d52966e872326884baf48391941d7b3b5c92584860c94496770724b3716f9da6f177aa7c1927a9ce864a41925f9cc8450c967625a94b0451509918f594bf43d65291ce4569565897a64c940df13b7892cecf5a5c566e29464a245ca2a8c864a85122c4c9295ea225a25f23e2e3d53b27c516de4b539a588bbd66e5fe766f83abc4d86b2f8fd354b65d8284be17c924647b3903d9ca0f150958c8955686b1bc9c97da2a502fa1c853f437c1d6241d7ab99d8bd2ac4d450cb6c20faa18cb549a8a4a949796bf46494a0772d8d12b4a6b115a50b550e1a48aae456b54c90b1569a2a5378d12b4c518a68abca555ce6263f4d52ec6ac5612304ad182a50a69bc7b21e5a0f6fd94ac48b8fd94b25eb3f06ac8cc9849ea2e44bc268e101568256433b76a942e90944d5a535075caf444d095093952deac90ad8984052ead84b54ae4b5232f4ed032c4d62295452e5db3915a688a57a8b94057a76bf427f01848a189b550e12e4e5dab91923454a3f44baf5733b42414c71315f264bd53f1f)
(k 9 17 0x83abcbb0af8388f9ee129b0f583864bd61e43d0e424648839fa5f58bd447c9d7634421e1ead2943f64e43c2493a1ef55582f64a7e9236ac2425592f54d94c6a8c9578ad47821d4339304c911556b549f9824784bcfca6bd4d8a19625eab4fd09926c879fa3ed50fd508b12f55a8f5d833ab456829d84ad6a9fa1fe873f0d14c982af55c4c3248bac5ea8489bab5090a12b562f50793b4bd569237e98283ae53e2b412ad53e55a2b4d158c24f50ed2955a2f494a95fab9878992b4c11ec8f20a1a265235da2e4a158c1d5e11ef513e3e51f272467c94b1f2422e44cd62f54fc1d76294bd43d071aa64a54f70f71e5012554a3255e2f5727b1721e5057c97a43d0764a7d360c15092a4d814d62f54255a9f1273ddfa49cf760abc3d55a6a8a51ed537e8588ad90c2458bd6870f559cc0f6a5588b12bc2655e2bc57a7d7a27c7b58ab4649135ea3e4a344c90975caf48489723e7b5cac44a9620f6b15c942a57e88a839c261e4252e2950944d1ead6a88f29422c8f5eae4f5192588bd265052c4f6af83b4c4391f3d895839212b47bc968a1bc43a84fd10537c1d4a182295fb3f43d562127a8f59fa1c7e8c127efd7a87e9326f21e4e530ad528ad15aa52e64e04ac3d1f39bf612494fd7a9ec0def56086f15a76a1c84a664a1bdfa8f041423ca34d565726f939274fc9f9bdeb075884347d50abc4abd43e95e47875434ed4cc944a9229d90d7ac1c435325287b95c899bd42fd6484392a5889521e02a5043c7c9ca322b4a18acfcce23e194d39fa1d1f130ad246379929538893a648f95992a329527e34e4e878092510e21e4aad58c25aab3))
(br 139
(br 85
(k 7 11 0x264c12361fe86ad4149f8c5299464fc7f22c2167ea348c4c3563211ac13f4d5508a368890a2727464fd43c899fd5aa518222651a85fa314a728cc112546cde0ff4352ab5f2f50d119dfa1ee82a84c5608bd7482fbf48d31546af)
(k 9 15 0x2bc5683094d5e0a6b113ebd5cc8c154fd2355a41c8f57856a343dca77eb25ea3f4588794fbb446543569d254c9f2c5fabd5c9cc30662809195387cc8453ac42692153ced5a286b1325ea1e49f0ad76ac572630de2c430b54fe578fd1aa5898d1f131925e892a86ad3a562048a347ca1d5ad5047a1d5abd11e1f2ad48ac6261432eab2ad20e1755ab11fa1ee89962c153b25ea20b0723c3de32ad30420f397e850ca2ad2a238c1c23c9dc1e72fd76ac441d4e29c875690720e43bf562286ad3a4478a6fd2322c5fb074faf5722c474992670a75e88d13a7112db7a72fd58c1c7e9d2454f947a1c7c9fa609d232434582eda18ad3a49ca2b3f3443b672fd83a7d5e8320e7e8951f3015687353883a7c47843ab44aa3ddab15c856ac41cd4ea507eac542c97a8b117aad14afd14a2627ca3d0e53b5626bb1625691b538d52f443ac626354a734444d162553e484b1232d553ab54a3f4e941c7ea0e4baf57217aad0c94494afd3a50757b4c529ea5c8d52c428592f51dab90d556a963e2e429d92f544d1e14a8d1135698a3dd235c82458aaf0a691ae68214eaf46af42355e7a82a8857abf48d50b247a9a662be45288d284d157883b4c91a0efd0a3b4cfda7c149294f7ebb572284f97aac4809312c2a795a911a6a589b54de0df4f1627cabc508f93555a62c7c2ecde5785c98a971f26aa263e830ca1fac97a9a262831682bd1a614a42d3dfab15c97c3b5625e9312362a449f2464fd2354a8f438d522cf912a3f51935cecd1182769073e58a20cd3688389f2ad08d7cb14d19dabc7e92318b1522b07294629fa975e882cd48fa4a25d39a7bf498c65dab911a4858a64bd53ea3))
(br 145
(k 9 14 0xa19cb04344a193c6c4fcaf68bf41a48d9f89d84ba45d8e924f07136fd5caf42461a46d0750891051439664ac25d241cfd6891b24ee941c41e72fd5cac492a36286c124aa32124164f1b508c146c89a124957aa362851c4c16289aacfe1559bc253f43055a8ca1ac61217a55cfe27251012c64f1b568a512d4fa8427c4f9325ec844ed4384ac6aa92ab4519215eb160ef915e0fd4ac654a10741ac427dee9b083cc66e4553113e50d23194aa944891949546465ee90abd5a26c147199ca868da0ea527249c573de864660e4e505465faaf688ad304a0a8c51927829ec7e9ee23e7b50546bd0fd26319518aec65ee273073f4c182a7c8d92547d435194349e0e20f3920f317eac572ed24a4e44da3325519278d813b86c9d2a7f24eaf83889a1a99294b17e8a6b0498a331b13b2517707182518bb83c3489a1a4251392bf542c91461273f52a1017ea64fab31068994629a953a44fc1c2354674c7ce6ad84849d56a107f458b13a556518a389a4ead4883f52b3129a28dfb01162599191fb133dd56a10b184a264dc84a5513989138c94d80ab54a5bcf72133f0e9988a341456ba6131f0fe3a5139f87f7baac38a0a4c5ee2f45e9770974a7d36d5)
(k 9 14 0x284b94645c9274b5a28cbf422a969948aa4e96b4562e917211b1f49d0d4655a0b356ac64a1a659c3c6988f9ed6651c65faed0a13163e28d13568b31093dab49f8ed8fa8e4af909b0ed8fa1e83076a0e3ea3569274fca3c3c1da64a54a53d850a6d19232fd51c7d66d51469991947c3449b28cd38ac6e1234e4e236839fab90e98f84d9a29ac563709a989b34c538c11aa74c7d36689ec5c9a2a30a58f8b9938a514ec98cc1e7622a8c883d2d214dcc47ea2a8c88cc1d1b82ae426e2a8c8d39388ca3e8da4e631195690f7e9827305f8d882bf5198fa8d73477689b15a870f5508f54255ab112746d4305038c255aa32126a84da84c53d58250c6aa870f07b92887c8687095682266e3892584ab54614682c7c7ac9c589472583cedf29f098bf49fa6d194a859c4dd223225513939bc8aa1a8da267f08d49d224654b0f5683a62a86a333b12a7e9196a84bc651574c24455d27ea36354749fa6714268a8c9aa724e6a71b9fc4c4350159846b04d55082354ac168c9e0a4242b613150a784c6c0fead316362b44958aa39dc4c09156a432584851bd62a898a38dcdc7a86aa7566508c16291b12550e12b11258494b2144d5b2713389921528968f590d0d8210128480ab66b136a853c4e370f7c860c848dbdc4c62a4ee323451987a94609faaf105609aa2554a305a221a87d648aa1ab11a24aa42a556c9ddaab))))))))
(br 115
(br 97
(br 126
(k 9 13 0x5195e54c6494c346d202425018f9298684a67f458ca5c8084ad1632a523694a0222e8d9ccf7237599292b4fd1f8cb041ef298c87bca63e2c61a4fc58c945292b4fd625f8dcc412b27849051054aa0297202f78f92f053c15299fabc9789382c9c24e0b031414a55e919298f8952765ef78c8a90e291a6497ac45892f48b261ab30ab4ba3615e59a4425cb3498b391a645494e5790d4b83dabe4681948f729c48abc0be875495f2309186acd9240caf3dcb32329710197959233457bc8d7ac507bc650d4b83da8e46465821e5552b3611366d9a9174d54a23c9723653e064ba1c4391e5391947c8ca9d2f2f11747d2e5286b91a8c26e5a46e522942fa5e32f75e8b092b26e631b25e4bc4bc9d317bc65da17d171298688f135a89352fa5e2f4f13f8da3e91a6c9ca5298cad6224eb314f52d3f174be9724494a72b10a58cb060ab9)
(br 121
(k 8 11 0x82a132f23e425a223f05425733f25e8b91345d7244d176888fc15092e67ea312f45d4e253174651562abc8ca3e4c5198b92946414f1740c558a47c8cc5d72bb08f2763e255195783fa2a89be58a2ac8925c3fb0482acc4e94a4926a42505ae9d5a22744baf5732708f2953a23d7a26ca314a8f2121573f3049fa960a7f68817d571511f438fef962925152f918a8c9ccbb22a608c57c93c529314693a5bc52cd4c59e9fd4f1b)
(br 96
(k 7 12 0x82cf4ed02067f1746e7a225da1f2206533d3b444af49ec14e3430a29760a6494a4a43dce657976c93e85792e81214895ec64416024065e3e4bd9292f4144792f94b2447a5ebd8cacc146969d6324851952927828b0c4d2523693c15dab9117908a54549ec668225a994545592f578eb19236521564654b3d2862964f2d11e519568d8285792e5191b131572145446890a94af938a528cafa1c15dad1)
(br 141
(k 8 13 0x1fc434fe9b21a5f23221b3f4d91f1bc449367f92a8c21a930a097e327ca1d521fcff4d8204fe9b1dd565842fd0489be42ed233e56a1f27f3fd57214cb142beb1294be2e4a54d849aa4ab13626d624844dc154a0be9b559fd32152eb2941c4957594a6f1593b53544871255d6529fd46d1232465d64489aa742253ac92c48f9299f889afbb44fd02bd9287d136a4a74bd7c921315314348fa5e4867f1913527eed4388d152ed9493d4362e14b215045cac60a5f26a1fd623acb1769313149b5ec944e97a9898af942882a2b3d090c167e2265f0d05d324ff2508f9ff21759418a9f2c54ca9c2254612b7c9c475a628d278b11f292cac92a628924b3d3f88a9d64f8c876baca510575cac768a4a44bd82a243b4bd98a6c9894a275d7195c828dda82ae48a89bc5509435d6b1135425059b9194ea95a28f)
(k 9 14 0x464ed1da649630d252829da4851747df27d10132912326328d27e405f29d27e918ed54844cfb294c9131c56226f4148c80c5d4ad123294a0a4fd234ea5a2bf0586821e7f1f48ddab92028c88cd46624a5052c4bd4b890bb484c144c62ec9449234c417b514b94a45c5ec85d761076a0a714bd3c9a9da4052182a2423dd621c6f29e7f195c9053b4465daeb29421d299f88745dd767076ae495274f6414ed448ed758478ff1752924589da1daeb4e91b516893d40452d09ad8891c4b125644c867f0d1278293d84927808730e28092956562a986acc8f8ff908932942c52e57bfe0a52c4b89748ceea912954accb685facac61ad11233ae021fcb31229716690b261ac54ccbc5052f2be4e3e4eb1022e9927f0fe9b538bb3ac434ee50d4e4f0734387b9cd665d94f2f0f94a43bacca7759771f0f95a9153e4eb5385d559fd8a4349fa1a76b24849124fdf22332945dd69d0f91039abace22073f4da32bd0fe8c9030bd4dcfcf6206ed4489a9da7f25f1975ae5463e4599f2af1351628f9cd672712776a2a7c92b4dd2f26a49c9d67031da47d272332f59886a3329232ed5cbad1f25)))))
(br 93
(br 92
(k 9 15 0x3aa8c91bf4518a33052611960cb50d12e25582fd40ca42cceb1fe2053f075188da0f0d42893ada9313e956084b97d07102a1102c17ec143ad461c41c62eeb5694124a8ccbc3f95f17142a0c160e0dea320a75146ad6088292afd2322044b525a59c60ea310782b053e2b445dd6a320ac155bb442c1be83190409d6c2504ff9ccb41be32ed51890db5e620b2724296883cb60b0b46582135b3c0519569194c53526241d1b45e5b590be50983057ea941d61a495da10583c350a1d525087838ff4d90b0d3b5467989b27298a84a52541fc9795a15fa252830638f91f42d444286d419bc45e3eb387ea5c9b3694a839232870d759fc3c897a0f514b94a09f4f1ff0d36a1d5ab110d283254f92e11252c6c7ebcca0c1c8393f41e3759438ab129859fc868b3929599890745e5a48e3226d19a0a7c4c49e404564c331329fe4951b41d19a0a1d2a22e7f11226691d9e329f26a54a164c56729e324353645d1975cfc8c8398d7194f894c2c79c8d1737d3c2948151e3214a8756a5a5448ba534b13e45d0243d9dfb1f21aff518970e2a7166a50be2a479388869bd669312e52881aa481a94be294a9cc499c1c92aa2999473f539094350724f1959a1e5e0c27f1c47924eed12d8382fa5c839fe864ae4e147232573f41e160e2368eb2d252794dc34a793645d3183893a5e56fd589270818cdb49c9625152960bf44e52958a030d13624c41a92979587922481b094183cb60ad5)
(br 127
(k 8 14 0xd5304c72f05ecc46a9333da9898b54c131c6c43932829054188920a8aa42988d59ea550d31c1c9f8892428fd4480be4c6a311f48d1a868fa4144860a49e7a86a665e414266928d1362ad0aed09f294ab4283994a918bf274ccf63622a7ca0a8d3b5823b482921afcf44ad234c5da1c5924ca0b0d83a84435323053d17af90be9196d7c9451f583218d90d3e44c97a2f68a2f5413ec860ec50a76088329d0b2364ce0e874a41c50e1c4a15190b0da279164d6da7158ce421e7e508a5887a9c6d17318a8b14c5298689aa952f41ca0a62d584853a8d2f0c691c1c1fc9b3894e2c49fa96a9cc50f1b7c88728cb592351b54a092d4d57a43cbe02ad)
(br 117
(k 8 13 0x48c53c5c94c7c1fe2e0a38bbb61a0af76c3686ad0a0c64c59096211b1982853c5d1f4654625282c6686c118a53876aad42325294a843aad5a24e62a1c76a5295062d4e2f214c88695694cfd1f51c941dd26469321da994088cca566252931258ba02996295b2f142a0919829da4645ec9476a84c54092513f76c5c95c161b0712949451c667e5ae4e1419ec663e4944a94b19978466828ba0b071198fa8d4e1c4a724a87038a1e3221e4b2f087a0a128c883496471f24645d23868718a89921c71929fd5ad5)
(k 9 15 0xfd3cc76c1c40e4a799fb2915983992768a394c344f93554e3e13e8d162ad2f44f8beedaf87ca3456ac4bd21a5eb267f1b12938864a971f2a69fc6d0e47c86cfd1b4a859c7c64cfd461fb0745494c3562d51e6609197e8c127af33f4ad087304e64bde6a78d82b636870ff21558ad14e4ac64fd12f599172372f43a2c465e6465665f6a8fd097a1e02d5182415fa1e67f5584a9dc769fa5f8da8420d566aab64ea50f34a8953f446b058a27a8310695568c13cc79b1556324b124659a64ad868b32465390d59cbc50819e2e85a854a2864649d2f59bf44652e59a1aad046c858a1cc834a94e31492a52958585ec84958c8951fa7691aa182b042544f4ba39a9e2e8290508d20582958cbcc828a529c953145291a137234ca84e61cc4662ef310b137234ca845eb150307a2abc5e9fa25e91bf5321624abf6523244bdfab10fd97a661a26297db497c345892a93a3e2948797bf420e32928a34be02bd6a90d3f48726c3cd074688d435aab5131103193e92f80831936438e71b08797b5512bd0715a91a28cf33552a24b074cb2427a738d93246d1979879c6dfa2631b47d2f6aa954e237051624f94af30f364897a833d4c8f311252c6e0a7d13279a0e5b6368d19224f2f4cc3449497d153d648ab9a9272032314b1ba0853a94b382bf5420e280a5ca0a6430a02bd14649e5ed5129469294c8a35e832c951b435621330112a710de3f9234bac5aa9b1413cdaa55a9416729236f915f9a93597b54e223e294b397b560212379a5f2946c91a5f0d23e9792e52b55628704cacce286abd5b09))))
(br 89
(br 87
(k 8 12 0x1e683be45292726c76c2d3211ea51054364e999792f2330520b0b83b4442ced5c885bb4232939d573050755c91911979c4cfa5692b29499051275165a3452576c2c92a464164efd4cb04939277e8fd12792c5497c649389ac9e4a4bc5d4d5e7132b883b14fd07d274899fc654e173054843ce4282c9c90a0e3b64b4b85893c6426f4549e16515278cc940ca38c2d19a283dc664efd7baf4839277e8a742e4a4bc83a5ea71470b232f7398488bd38884c9d0b3ec949392797c651e244859f41fa651ee7d48c647eb165249c3dd2f4892f50bf421e770728c4a5254bc97c9ec256492a72979f54242c9b90a661ac9)
(br 117
(k 8 13 0x9f47c5293258a3c4cb142529aa1562485154653b5293264a8c23e26828996289332632c117a26c5e9dac91414a63ec54c8f9315196082031f9aaf44667e26b298fb25461414d63ec947c94435199f93e21a8acac53cdc8aa6aa085ca4e0b274789da6a49c9b2a683154245ae7a13128cd5291933b51c663ed512682a8e455523258a485054ee321da27b196acec4f6764d915548b962d063f071aa274b9354ad5e8b1354c9146bd388264c62f460be4ae304d12b52713938c934480c7d52324bd20213b0790a658a1832908f5ca945052949982d50c128e5214a3ecf454a72ed6ab26332f)
(br 147
(k 8 12 0x3bcbcc13546aa3c33816d327721e5e354fd1aa5e8de58b051e571225c862c4cb99787eae51e27c8f2d93d24a6aa74354f989ab4fd33a4c2e5820cebd9287b294871352953a5ca7c529055c99dfa2750d29486972879792f23282b0416c4b5ec94564b92957a28b0d64bf51ef712f3cd263ccc5305325e9aa15a86cbcfd156f33550e24c4c95a5723d0d2628c95a5588fc15a25ebcc4c9628298a23d7afd4887eb04b10c647cac85d3386f478634297dfabd0f323e9642d092570d5886f828b0a1a8c95c86a4e5ed55ca5c5e992162465ee85af51e21759324b960892af4a52162031f42e9642d1f82ae5aa058a0a534f91f0b27694a6a2e4c182c7c4d63e19253283194f8c947bddfa182bd21a991321326fb795c91bde5e73)
(k 9 15 0x4551e5727707121435724943249efd84cbc51d291729ca4a6acd51f1313a86972344b994913478b94fc2c0df255e9256482f66309405156a89da94c93546aae552484438deb9273131ab09859051295c9bc27c875cbb44057aa5212c97ec7c2f480b563e23cf389841d36406167eaf61244c6a9fb4f41c90cbc58898a0296bf57a217093b494a76fd6ac7d729704a9631f6a8f341c4293256858a6daa2b519405fabd848ed414bd09b42d7af3080a157afd1dac109395a4652cb11fb058f894bcd07859072d683c1443cbe32d55c8bd17a86b241bda26aa9426d625284b90a652757a2f4214cafd4359246501325ab0910a15c635e87b53919107464ba465daa70ba76c2c2f66a1fabd9185715267528d53f5db1f4387e8bd414754ee331f10f0b4f84dd1c356324a53b7e952354bd4dc7ca709b53dab0b37ae5473f1623554a848c50b1839ab0d13982c65724be26494d52e45f0d5848952c45ea8d3641cd53f54a6f24a2e6562529ab54c189a3c17a58ae5fa62cbcae41c8394a49482c65733f212316272f5387ea0e9b1da4a42f90f2f868a7c1632b924a97c24a791e2e44caa47cb165f1349c0c979826484c50f1914b3909b2328f5ec9476b042530b4657a47d1982bf57223c17b4747c9626f7))))
(br 87
(br 96
(k 9 17 0x999ee359a26294e732322e4952b64a24f170f794c646897321a192183a4c91a4a344e68aa8c4855618b15998204ed5c88d50aac99a2e2611ac5344a139838b443b4ea204ed3eae448496a7a8123652c5252ad4990b1a27317256942324e246840ae4ad2861739455476122644d1624a68c2c46b14e62b42b6522e60a711da4552d3b4479730511f296895b0b2347c91544c96d0d2f94b152612705127291174a51556a342b53e2e4d1968d12e6422b449b46522b4a192c2d474b22a514ab8c893c65fa49c55b15f212168c2cfd0ea2b4d12e62e9312789868c852585aadda4949dc640737ed14ea52a859214540c64ad5e96420e4745895314e629c950956895b290c590a0aff1da2560ab94988d0a182883a952a7b9cc628f768a043b4fd82ae5063248d11542d19949fead1291ae16415298cb4428b177e864ca632a72522560a8b88cc153eb9519bc9e9fa0e31392ac4102bd326325698a315561931908d8988c8e2934ab142551aad9489341572f3)
(k 9 15 0x4c94a2c485a94869621031945ddab951ce44c846572ad49871465472f12182824e32ed090c2d1951885c851949c1573071e6809070ba514e2f31025288184871a2bf6323f45189f995329b0faa29c64a0eb51c944d91912f214950651c1c07b97a0b3349e3205fb0c2d2341e421c49b92bcc4b83dbcc20491829628328e7e1628328e0e3dcb128e46fd5c897a2c7ba6c8c90e3f519359ee53075cbd17132262267b5cbcc5c9258086523e7a1d7433ce26831194890124471a58479fe911fe718aa8d5abd2428a9fa455075151320e38c264a136991023889144a8cfd22e1cca39dc1e1a12f9fbf497a770710e8987b1cc8b2ebcc8388d2462a44a8e321d67504d9f4ed92a644d8e64950d0fa52cf507070a614a872c491bdd06212b1246f739bf45164a27e4f28b177e9178689ccfc514ff1713d3a485154644bcf70d46a8c7e89b1ec84a8d3af350b24495f21cc936485c94d7a28697ca48ba4a2765e8390123626f9091948837faf55a0ce4bcf68125e48deebd08948c7b41d0e20e93979237bb25fa24d074643262e4cd278ca2a455f287115948a2c5d157ca544a5277cc4de6c5))
(k 9 15 0x4d484ca5052b42949b3f93e7f8a54795b1b12784bcc52882a1a1fca376a3e363aca325c529fd3946d5a799031ee13ca55188bc0c85c9d2e119a9c5c2a5463b5352a49f3775a3c81a3649eb62a71b1ef17988afc6cafc5c538898190345d065190d4d4ed31cddd67f1529391b49cfe49d2e49c51c6c8bbde621371b45c9994f1975a7c4f9333dc4190aa721c9e1ee87338a710e42cf25f4b899a168705d448f23aa7d4620a8ba168322e4365292c0c43c6c44a8cff3f6aae49f8fd80826d0b1b3cc98b5484a62fd4492113e7311e23e4a19c9f23dfa21dab031aa47bdc20a9f6abac4867e42d196a879a073f7ea5c7f8834f8a547a8d724dc4bae49126629e062353351a1c51884a27158d88726f13818b19392744ca57ba3c589365c94349451c6dd69f22644ca38dbfd5abd092a42eb768a5176027e8eb296323f48d2a289a62ed20a76bfc3567a4651a4949394342c85daeb27e7f91e484f71dc4292779cf4fea550913076c95ee2367f8991b44dfe912023e444cfeed92a32eb1197b88d42e2644dfe3ccfea556875a7cad20a8f2423fe0a41452c85da59017e5b278290552bcda2232a53549396185c1489a369381fc9f7bc9616ed1197ba0a415e6fd5cb04046df3034d9fe260fe4b9832912ebd5c8c112192a86242938d93c4d8f95687cc4d8215b350ad89be6367f7583048590c6dfec5)))))
(br 97
(br 123
(br 106
(k 8 15 0x24685a6c5354a27d034dc044a67e89840a5e2e28ca50da870e22732f22f2d14b292f92941894c2d0f45ca697a788d9fa46ddaab1312f9d660a8c215468704a6cea7c2d1743c85a468b97dfa093a797e0a97328ed4148289f214979be1a912f51246d4142d05086cfd033f90b47d2f2920a8185e9fb1b4153f234dae48da4a86824aed9898313037cdd27af89b1dc6523460b267f0d15f9ec3e5246c92a022ba9e9948998c3c2a4993289724ec19e9311932744c365e07d2e6730d4049ebf480cd49a91a4f5faa5054922469133186b262e252172c19c96b1bea327273172b31b0899e8c9a2c7e0aa7)
(br 118
(k 9 13 0x414c915f3f9945492a12ac94fc6452966294b34153ed121e5064a4e61a1364697c26ebf259887594a98d7e32a715eafa3e282a6a52afc967e1530d4665e29c17e168ca5c57e364665e8f98c8da3e292a0a731f8ca7c4a5318d91f48e724fd2392c0d722742163281ca42a4bf0d27e435194b90d81ae48c82c65e5f2e61b3915f27cbf1b68a8c9ea4a0922fc6e6225e97296324944a51ba791b98a54308a9274e24a51b4bd2298c65661372524a46e5361237311312f94a598914c4a7a7ea309e82a5220a9493d3a714bc65721671b2929c8b38c889ace629d0be369664c50f12343c648cc152eb968bf43f662136659287d24a97c2c3da369b8688985f8dcc41cc813e9120732150348ca52f32c942448993832a147d948651132797c354e46c4bd3c4b99482a2492a0a1e48125c7f94a6d7228c3f5664a5055295151a5c8688d9275cd060a9f21a9488982abda2c1)
(br 130
(k 8 13 0x13d09ec9d3b011521c50193c3486a024f87113e9529286a325f42c6c8fa364a91b27b27808bd8c9214dd2715f3fc6c49cbe1ac123646e9217c951264e9c632fd27a86848501a2a253a24f3d4050d3293f27f1712e325132f518ab47c8f93d93c0423f4539957192322464e264c9a2c358249c3993a558388a548865255832747e8b197e880a74c13ac448cb598da9c27e361669f12e13295518a1a54835292750d5ec10be5985263e992568afd3994510117d2e4355e9946c57966fd1462555ec132b440cab33f94e13759295232f92329f2f2322065f8d8659cd7c47cba1272f4b919758bd1230327e47495184992e52a73612368fd2448c6428a978cb45fa4e468d0424c6f42c3494bf582b9)
(br 133
(k 8 13 0x314d1252f512112664ca56668c34628651cd0f0f53ca7c39abd672521a17a739085f45c9f5c890a9486aa5a20c990b143d519a08a58b93eb91122354ad19c88992a8c0a5a6ae4d1908bd4a6324a54d13ebd928b3344b13242bda24bcc959ca61ac1162608ce2533f51857a9697c9491a4a13258a765e4fd4f2932f94bd44a52f4c92f58848cbd930d5989cb24968b392d058a0bf39435a24e4a524abd16613fa197c329ea87d9d2e4bc2fcfd673f81952e8112ebd2969f295cbf42e5622ad4a9a839af41de7ea7aacb99089a8afa2af6321fa2ae9a99166b11524f8b357af64a29e971721fcaf60817d2aaf29e7f52c5c9192f529dc418a52f841a95a22c4ab0fea54a8bd0befd5ccfc5c8e6172294f232d3dfa19c935eace52e9)
(k 9 15 0x8dc6428a918cbf428e32123197eb14304a58d9563d4aba68b51fa1fc977aac440abca6abaa5948505fa74a347590d2752e991d260877252654d44a53532cbd32af041c35322344bcb5d21dc8313a86a5dfab102fa5d32283192358207f4191b2946dd2a51294352e304b128a24a94fe2953e24739578fd4d4b1294af9414d5324a50d46cca4ea34bea3688254eeab08710a9f156975ebf42f53e4091b55ba48d8eb5482fa7468c6c894f886aa474ad52e25d569903faac8da0880aac344bf1b9a8eb25d7a43442c8592a3628a31d2519d417d46871fa971fa518e93f42fa8cfe1394b5064b4befd4bac4274be449461e53e242e92524b4b0ca4befd4baf48787ec3d0646496a327abf4be304e93f53e1eaa31eac11eae93f4fea55c87e98226b25ada7c8c9d353282a6a6a3d525465822325364a81749fb3f10d12a42ca4b915994a6a972024a6325ca95fa2e5d22c4bd15e418ca3f6b2811298ca94204738c8952261ac960d0c7a91913a8d1eab123256dea814b9192528cbd54a294585ea812e5d219480a1a435019ea5c4067aa50a580a1a892c2a0a42f54c8930fd9e8f232a327aa047aa32a51ea8c8771fc94afa7386b25832f0ee448a6cc5ea234a50cb6126a89046d3662f50a51fac9b7cf4be05ecd4f29f929314d53d3d61f1b17a5889910d4ccfcaf4989d2c44baf48d9a875d7caf4088d2728921ac164a8d4f17)))))
(br 127
(br 83
(br 141
(k 8 13 0xb1099234b61e4e677090cd57a485da20279a6a243f9213a4ce9b0672366a4c69af518a13ad52f4a692a51a360224294af48d7484fd1b217adf498846c0446c85053b82e98b4d0b13f9468d172edb089f13b3f4d901101a6c14ed9593f51c95a2e4a67f4312152890a95d3351178aa024fd5b82aa4264c990b167a534469522058b290f248532409622c51b357a97c1e4952c44a98b3d848a5cc53d80899304629124d8c59ea164229b317ac3c50e02629ea5893f17b534d45d94617b5542b16420f54ece43197b314a47acd626f9)
(k 9 15 0x2423161286a5c5461222642bb0c59085d484b186cfc4043995ba8cf6120ca3d92f612261b272127aa1a3150db490d25701224f5a6c3c0c53bd2e422a305048b154394c34629ea4d513219f91f1d690a3e899dc2428fd353145696631622a305899318a87d1127aa353590cfc4a8fa225922a49d4344a505a5cf4ca2251b179ca8c4a895216428292143e5e45d132527696282c367208987cc427e6586ca4252af20aeb8690d87cae864341eea2a1d2c9087d9c90d9fa8c3b4519f672bb131a1c3d3617a76cc4909da82ae501132768956489158833091329135182c364ec109c921b1c7c90cbd764244c48bbd51b2113d8bc56960a5a5cf45cc14a4a7a1022a33d28a269a1266309073a5c564e4553126c526422f452e434d98a245353184818c95b1c9c2569b4b9089f297178acf452e62f587bcc8b85497687cc6262e4a314d8f879d754d93a561227ea5cc40bd44c3e63130c9989273ecf62a4551712a8ba5c4e5358fa564d51397aec979174ac9c4c431cd62612e2d8cb3d4ac3e0249d13064cf64e4c656951332f22ea38688aa2e454c15d92f4b2573f3ac1730d9ca824e51580848932894050da8c9e0ad513593a72224778282260b3f898a52349aa7b272a29c8a0a9b430a5a191f3d93c14f58b93118b3d27aeb1354c51a5e8a52f69a17b35535122cea52f67b278494d29a992969f875976799a83ca253d93a947a8939449aa9a8152a34226aa07775b141ccee44c9cf212e8946af642e9))
(br 75
(k 9 17 0xaf3713f899212c61ef329a535f258b0453c655e8ed9c8ed60909485e60a09b469a6a2e9517a4263e8ba8daa43458d2482a1b3f20a5ec842c4524ff052e83fc161a3e9db390a6c2d4a2172f7694382b041c62e45e4245e2af322a979395060ad52f92909b52d34ed09b2bbcc21a80a62894ae5ed587ae49083ec860a2ec5d93cb18690d0bb90a343cbb4938bb2bea305609133d42b74111b3511a52d362e26e9f9fe1f2111a52838d956309075939275d9278fc15e6d107a8ef293a9014857a4a54d2d484d450f20284a1e530e2536027713580929868a6ad6425f4cb1489a2e44c94a6b179f88bcb56229a9922ed511f96af602304d13143e9a299113448894d972bd908c5534a6b549eac448d56254d126d621369a8d10a1351a18b3711f0144af6122544d977230bb9fc4c47927172c64b69656e4f1f8289a8589c49aaa27f3148d42e533f03169a236c34b8bcb42642057252d34bd8fa264d62f0113f898938b94b8fc14535720ba3eb1532216ab26aa6ad51a1724dcd4a6c2d4a25e1f546c5046c2e7ea5a6d7b212f8adc24f523e8b84dcd6436d11e26c93cd6122969fa6e42bd20248d1f14b2782852a545a882c526e4249c9524e4aa24d126e134d29a5e8bb2a2b6a4f1f8285356151b148f8b849d2c9faa6bb89cb4eae9)
(k 9 17 0x3cd1b11546cce8b890c5c2ed13277984b51548616939374d22a93bb44da4f0560882c9c45cfe4550533d3c20e5a28ca24d4f249e0a8926daab91272ec894c85dc843e5769512a90a141f3618ba8e3624f09455e6c51daa69218b8775260a4052117693c14829772f4c849d4b090ed448939fcd352c8493c15e64341349509993d36428d08d90bb44364f0560b443acbb82a121dcbb3ae3e4de424d52d8d8c527a3165a828c5224b99ac6c9aa0aeb8b85a8832554a5cd34bd14a9a9aa5ec042e4da3454a2f4bb44c243b9322e452b45070593ba42f4ee09593c2515798671dc90835c9c4c9de5e2260a535054ab05a244c18b4da58992f5d71f09f10b2a54a609de964a5219f84d4a33bc7dd73717aa6a023054d82836a449926a8d25456e6a892943452b4d84c9c8289cc152d0fe14c799dd1b4d4a890a24eb62c5dd2af236a58c18991b2ed620ee9fa8e6e2eca5a7ea3226d325e8999c4fd462252b7581f62a94ce4f322a4553f51936d569cdc97a0a58886cbd0544833c1657270f2162bb0e2a3a589aaee2624e46cff4107f80ce60b175c8991a6a51768d1e44553252cf43b53a5d887a347aa12d35295f2f093c25e61ea8d274ed8dac48b86d1514ca24534eaa521a3b4ea436a2c193c15a22ec7ac6c10b234ef4b2173f579d7371059f9d64c457a0b390f59f844ce55e75d451a15f4b2b71b2b6294fe28caf295eb3f27aeb9ac5c4d4d5182bd4f95e4f4755282ecda609d69f18275ac460abc304b1344923aa960a2d4af08d579ec5356a5355e891414f6fa534eaa584c9dd28f)))
(br 135
(br 83
(k 9 16 0x434f527e44a5e22444a14ce264bd262c90fe8aac51f251324850a4c5eb1b1014649ed642e66af54b8566033d3d51952bf47ea32a1a36294c91e51e232a6a94c92c8671c44c94a7f14a5ec650a0654acf47ebd464c3562c108f4a9ea27a4dc0686152bd4d4628854d93144d349abd636f913a4a9722f438a748cae6a2224b33ad220cb59588153411135992a1a2beeb8ca16364949a87994ae446e5e94c65fa2523e82acbd3cd651325252b924e97a530d60bb42f6b22333f2f6122249d2342967a5145c42912bd9890125f311f221b2f9892f80cf44f5317c9010c65ecc65e890632f65e51d4b306531989898cbc989014c65e8909d698ed398c93b4f610ad33f4a98d88915264cc65f3d0e234d724bc97cc5524c53b19438ae9fb310759ce4a297290d331cbd1798cac4beb28491798a24a09f20e2d33f47e9ed1b9492710b318b94112260ca489a4f0119221d0a21d2957cdf3197cf4a0898a1e5e2947e94786cc6521d74b2162f194ab545466a22b2509631d265211b291472ea96d59888a821e8e52992d5989f46a84b1ec4b98c4b8f2649ce4e2825d262737e87ca2a631f27369929504c10fd6acc4ca950c984a2a1f5097cb167a4a46312510b219ba7d360d59ec5525097d467a1034d92c242b284d364a09d2ae4ea50bd2969b099e8bd5cc844f484d354a11a790a9339757a455925351b7c84ad353d6acc51250d2f28ea5c6c608a3a96b3306261f49d2948d98ca4a0a8625c73a392fa8873a5b56325bc60a6b1b24a9aa634b11ba6a632f0e6318b19fc738b87c94ad316b7c94a734fcddeaf3)
(k 9 14 0x225193d43d566c50b33fb4435517498d53f96ab90d18b9174c897acc8b9dad12e58226eb31824e94ad114d2eae5e72126e3549bc6d0b26e225196acbc6a90b9bbcd66166f33b5a23f4a6b043f6964bcfd9ac5c7e91550582ed14a4657a49ddaf31354be32d55c9e47c9da0c53d636f90576abb48aa5e3d55992c2c698fe3e4ed2bbce6e3e4929fb0b29a2e5da0feb36acbc3f8b92bbce4e24c355734b2144094af38ba542b2ed4790b21699978232c942bb4629eaf98d9311dab37e8993e48d87cb14d19bcd444a2a7ca04ed0da4651576ae5e616a7116b1f1313e92a7f0712a68e8f8893fae5aa870f34aa1a2172f9b84de17253f4f34384392a0e28725652f3628859dac122e76bf5a2af21a80893628f526e94b161611e769013d616b321676ae48b9f3430ed598ed5ccbd8229f292f42c5022c6b29ab444354f949019aae4558959495914f438f253cf558cd5295cc2c2ada225f490d1a4cd51929f295cbb5fa2ad370ed8c96a9b87e9eab1478b1d1d563d4a3cc53ab3147558b113529642991dac19b84c9823114a5991c7394b44206523f66a769154c41a349769fb2926a3b4fd94c668e45529484f5466161443f652a09f4388baa98fae5e640498a02870fe949daa3a16950a3a566251e32f321a1c49598871256322131980cbc7e9294d5418c96b232f31314487eca50ba7d650e252fd119949e71f14f94a2e7f23296c2d2a4053120298a252b0831997ae5aa97))
(br 87
(br 139
(k 9 15 0x44c9f99343064a264a80889404b1869217acbc2c61a7a8bd2c438b264a8f24a869ea1ea991a6811eab14b840c64f552bf4649022c56319271a19454a52540464c364e20451502bd296322c42e89539d1458ca4649630d7eb04609d68a881274b19c9fa1029d699922251546a8c698ca0d364c8469be512144653264a17a97252c10e6a58c96308d90d2deaf3097a0523949922049110297338ab4a48945413a5d25502f9798f93ac275f34b1121c5d6275f33911248c5546c51d6485a624ca934d2e06522ad34c9621023eb4d4b39518950fe991224ac1493a168ca95825051f09d4bcd44a9562551f050a391840a3d2eb17eb4490a5a92892ac432cd4536028a93590a941a32d28321978c529c5908aa367f353386523546819b89923446cd46288d4a94e9314e17e2a48451ce5d65345e99c994b8aca548ca9d82810fa4e473539191828d4aa96522253d058ceb30cd51a1fc6727ef340b14798a33cd0229a593cd4a955585d1828109382a2a9a9fa4056a9926a454ba7eac44d4811c67e25dfa0c12ad864ebd1614de82a687d2f6fa5054d22b4b232eb4984b5ea8aac6b20b132d656d3d66a8d1194a64e10258bf6724d50b4a51910146a33392163d51b15272fd2fa951ee9)
(k 9 13 0x628e6f313228d8a265a228c69bcd2b291e6689d2598e975854bf44093547ba67e34462a8c415a258c7359bf462bcc82a7e75ba6ce8710b60868b4c3460a3d91f3f7e9637989aa3c465154fd1ef314a0ba52ddd1f050be12b05b3ca5d29708921c773465e2cc85c951e4e49f93e1cceec55190b216d1608a5d3484a7c84cfc0fa656893f47c15d33711e13b3932546608fd465da424c112ba2a7efd28a4fd1ee9828a2b4d6379a9c5897a16251325f23245a992f95989507385c0485c341c4a0994c985c9484a02869f2a721ad14c88cc14244ce4b8c991b144888f44d2f85812665488e31982acc478ea44d45768952ac8f82b45fa099868994ac2c4abe4434654888f43512174931bd2b0511286925405f2254891124a9cc44a028c9942a9230d82a9c4c94a43513768194ea9110647a9450e6e1d51e9582b4582464325222f499324e3610a514b3d4652b290712545d92a329d2120ba60d460a1fd457c92902e8df057ccf52a0f93253b094564a4bd412834514a25583298ca9c8992984a9a12b2959a2a27513255f2c5798992949088992af492852d3492af4cf370ca688673b8bd59ca42569a296524057a1828d2f484a9492426a22f64a8f2328a90b4668a2048aa3424a9652f30972ccc14a9153043face6e12ab312a304a5bba9b450a7b5a1737398c116260cfc32acc4986899d4a491822965d9f84a9225d24d675147c15d327))
(br 83
(br 139
(br 71
(k 8 15 0x529fc2c4a53f97675a0c7ca5c1fcfa3e4e2c917a2f4992c66a3e458cd5592e8b12f5021fa971f27f5288d9fcfd1f32764904a894b5d860c94f98d9253e64e1e505235d72b1512b33982943273277c8c17e8b12342e9aa5ebe66209ed7d5d28e9e963615664ef9182fd928829f29d3046092ebd80854502d52b282ac46088d98b261a6512e4fd1b0ba40993513f818cba651e41cd2652c143fb264e1933149474c15019a93126252c045192e3fc351a89162409922949d9a88dca409f4d8dcc48d9d31528a9fa97351e674d451a40c7f16240a5ca0a94c17ebd4758a2305024d51a4d425c8360a05aa2247492628d02c125d7a1768917651b059225d4b19)
(br 151
(k 8 14 0x28cd30a981af4d5206195a6519aa8d08d5188d6ab2492925436c254486d667a26a7f215ea126d32f4aca6a8d354c9989b42751a8288d96c732ed7a0ca4351a8ca05aa4d48d34d321fcbb1cc4e8f54c51aa32429923298b55928915916c732e94d49832a64b12c2274d59e9eb3517293206a21aa8d2c47aa6446886975620ba731630d4cd642c652869729307aba4fd2523d5fa71214a29ea99a5a064850d464749614cbd67e812fa5c5e962099399e52621a654650210d39c9c5d87393c64465224cbf4264812c67e8d873939fd92c11a627afd818b92748c9ce4e3f49fa4f190a6c6d3f3fbd4921fb3d3d5191eb4b04e90af54693d7ec6c808accf5fb0326274a322149d354819eb4cbea5)
(br 79
(k 7 11 0x55a14731127e893a6295415aa21582bb27e6a9fa1c493b04fd3c844cd4c190842a6b3d1ab19829273d4505023ad566aa14699d6172791aa8d9fcd5d2671d2988873a50523429602749e6c24550d4941e64a98a1474cd5121445e9e4c9079429214c5599f97e7a234c93e474a43357ac6c2ed7a46df23f47ed643cbe50246d2717d151a65da266a27a8cc9c3e4f2bb26252e7a8cb4d4af3)
(k 9 15 0x4846ac951b0e990945928d5989dc8299225dab190fd8dbd4b0860c4e4a988324fb254c4ee3e4388d53e944304a37c9aa654141c546c99e88d324206a2d58cce44ba361eb292b3310d5324cb2551c344a5fa2e48174919609aa3f455902e940ceb3388504990285438a9264852350d3bd84434e9b0a628928a98885accf4214cef58d9190fa46ce4504b19288d988b14842156246cc6b25d12e9c858a14589e4ba468992351335065236361f4895c905234b186a4c4352a43895274f24688d27512c95197c2c88924298a4e5d42881324c521a9e94128ac992a634751947534a6925a3d84a6a2498a6ef52b2204c91635992cf6360f9a0c95274dde61465153179b4c58455cf72628b614f5e7271aa7489c9748151bac13240b04f91d2a53b90521ab19589d20298d350d449475354529b311d290cd5eb1baf8325826a9946494a408c96a88127498a6ad52e88132460df61b3d1821f313415aa74a241c67a7a9121033d609aa4953d3d5fa294b9354174f246a05d2671214289923458a0a65b09254c50d3a5124c458d64be8899a993259e82b33146a1490cd44c85d434b6b17ac6c98a4a4c55921a5cac4ba354b113a99234899a93d4344693a86cc45891a86982f513a896484693a6713c3a482448c97aa6502a39f9fc9ca7a486c6052c868b63699453f5191aa46ce44b9d73507f9b972264bda288d6a8eb25c469aa4ca266a5d0ee494b93288d7a8c18c89e9eaeb1127aa64fe811453d5312e9319c89d2347f44b25471f))))
(k 9 14 0x4aa4b0912751d35294e7191fa1fb094669612e52913096984d663198dcbc51d15b185c93d3a5ab151414a4e719938d52529aa8ea51ab1569890a327adf494a82a6a6aa397c2c4c959c9636f327a2e83cea33d203354483a6a73f203351123f4d530632c90998d8d3799fa7498280a968a46c52bf45e88f52ba464b5612166528e944a3c225723d8d31cde7670a6b248ca7b6b6a88f1ab6b748304e76b79d464f051212c4829297ea433d4a8770a2892be9a92f354f36987d7e97e62182799416ac548d98293c14829364c53932bf57227ea334c57cbf1b1a65192ed51e68d8b3d05ab2712957e3610f414a5aaeb8c851e4e52d3f519a7130a6c9cd3449371526aa6893d3454936bda08fd34e530392bb449d8208914b3d3fc9ceb6a87f0b0cf64a12280c15ab2747884a069fc947a9da51d293e9034ece41367d2267ed55186aa261cca50fe7d82c9de6415352821927db0a022f662a910992a023b476db46acd6629b2da9aa9af50ba898c990b1636f9))
(k 9 17 0xb51e6ab14f242f59b88d3f636a514ad508d609053543687175cd56a2241451a38cc4ac926c15e8fd20c3388924a354a8f0e9969fa5a83cba4fd3684b6b2a0a724569aa3232536428abcc7aa32c1232fd1271fe9a7e9217aba54a304305123f6323a56b5f20e0a46cf33a43cce93f52e532244b947195e83ea5c8309a9b52e419614e55120b4120d3c86a5a3ca0a890a32b8f24b82ea5ce2102974394b3ad07196aae47ea5a4692d2028d5d9215a85dc8c3e9017ea5c28ce93cd568da088abcc2ae7ee925a4ea648d8a31124bba5568d9a90148480a422e5458ccd48a8b93a4fd4b8a391d04448ee22490a155625c3a8faa35cd657a4844bd1b9f892a2576993f42f912a36494319c9092142c6c0e3613d636a30512d502f37cb1440915484e95592145446c048aa55760c591c842f9064a91b3ec548a92f010834bbf45d94628cbe1f451a552e20dd6102205769560a36822749ea5a7e9013d53a9912e1eae9448a31fa2add28daa4be8d9a85cc8c6997c8d9d2890ab748b97ea5c4291f2ee4649b060a2141fc9790a32255a6f30ba232972352ac115f4689517da6a329a1526997e7a2365f46ba54ad1))))))
(br 105
(br 127
(br 79
(k 7 13 0x3556214d7c9da3d5014cc6c9f94a849eaf313d80858cc61ad55a82b94d0ea8f2664e8bc6c163492564e8bbcd76a12360baa512752c2493c144151247c5f4baede6d12424249e8731f642f94c90948490a02bd24e97a6a90be636535090a311a95a0c55e6c5117485da425016a98a162519c53714d4dcf24c5630911645d273893b52d5b419172b72f9bc8451c057aad)
(br 75
(k 8 12 0x3cc3cd62d10fa2c60e2942fac5e6a112f25f2144d4a05735a26a52c542ad3149094f26cf59c851c55134848493b90cbd5a45456a9b211a30579909142a0c545688b15a2e8fe9b2128290c160e0a31ec8b94e7643486cee5ead25a8b90d4b60b072422b62a4562ef35891f45d0913122ca1a58ad58c549da4e8ba5f0d24e5854996c15aab924222b314860e1631529a534bb217990920298c55aa28c2e49990c1d8a425012c2988a679c844c62a2c6128093b4bc9ba5f0790a2d5abd)
(k 9 14 0x18aa92d45ea144856a5c93f45562f32127ca0a16a5cce642162b90855caf62b07051e63135a886cc496c6c59c9e21a851e46d21a369fe7e2f517155cb5483876c549cc344c486ce5622630d1179cc05aab550890952c9071405f2242f997852ce32183af58a4c43ea048a87d9cc844167220e52ce65a22a9fce442c1e1ab10be4851583af44fe5a436628d85f8b92d4d531202989a41947a868fa7f8ab5572a31724d92f4c8848958bb44c52e5e625486aa444a12a52369b6a8714844cb14d11054296216282cb44b6a298c35aab983aec1aaa105295d4646d0e828f94e480a62d589a6d6a1658a9154a5094091b13f8ac1e82a310e9384593b4183c1452a6218e3e5348151c4347d9fa1e2a10f4b4151f27f134db557229f151318d9156aa6c96a630711343e6280ab57a24c7ca2a2b6265715a2b4af2709b1f2a99fa1c459051ab0d0a16497a6aa7a82c567f075da3c4354223e9ba2ea16497245c992955a27a7a88968a64529215eab65e4842e67f151dc848c93d94a9f8b925421c952c4a1a4cfe2b270b19ec5de629a1de7b09087535930d41454d410f74d849413460b1f0a0c14f996c5c143334de9a2c4d10c9a6a86922945cac450b26723245c9d42e4f64e49943a8683150d1528d11058683d9b4bb96ae56210e4c84d3dcf50d0f6c5648499c437926ad1464d926b95ec860eaf)))
(br 131
(k 9 14 0xbd8aa32b90f58d88f92be42cc648912c61aa7939d649c4852626649c850ebd5c92712759a3c64a9c24a8f5990928b2753a1c5094ea9966315263d5451ea9ea4ac917ac52ccf6af7c80b138c154d5ca5c24f0524f4d5ca9c0bb4ac256649c4950d5d9251030d5ac254e0e7472ec28531504205fb518ca5c92925a69fa4c55986a9d72876acbc2f5d60de4b5274f12f17d26bd145409455292d5148acc50e22c96a627337b557228a8ab5411539ac44367e8720b456aae41d282ae5aaeb538bd324588ad2e57a649bc172bd325d6172bda2a4d5f1710d648d15285ea952e4150d4552121a1666f24e9a4b60b270a8acd0e828a4c55191058fa4f2d4bb548c88ad3e8202fc9e830514193c55194852ebd5c859b25ea284688519bc931261750d3dc9c3dd6572b118a56897c948ca42ad13a4991948502c5a28504baa29ec455194869ea2a4d72bd24a11f594161a43486cbdeac957c2c4256a26d7a24e97c2464bd57622b4d4144552556b54263155194913b4182af57214a26d0956b546aaf42b62a4be0a2430b2122845f90cbe9a41456c556242493a63156a89b49c8b22a9097d7ab94b9452122569387397c25f2c512f3e56aa514d84ac44c4f516a2c4e7099b93ac90a55da4e0e65290f2f25e58b2495a4aa692721c409ce5eb584b544869a828a6a1c4c62ae9415aa212929cc92974535418aa4aad58ae54e294bd12f92a32c92428c8bd25ec9929ea9d11720576102bb52851b157b45109494da4953a4248aa8cb11364b9454fd272128aaca83055eae55ef3)
(br 87
(k 9 14 0xb9939253f5da7ccec3d91e192a33a4325469f9b8fd3a61e484127215e8ad17a64acd32226bd3251f250f6e993c2c329421ec74a5d7221da22cc4cc9d9210e6519289464c5146b9090d85259389f9bab57a0f69704eae5d3278284b9948919252c64519fa4cacc3d90e519fa26f254ca8426566d10b34c8f6498994f9274dd7aad7689513a893d49ba84a728c43e7a928c97a9428f7ccbc648c9176ed50854513053e5250ed92a8476b465e345250a55dcbc19d264f8730de499ae5ebd5685e92f0cec528592891da226ad2e57a970c95095aa57e92f25e29ae5d20a192be49b850c968a21b3b14f6b9fbac6489f759f23a4325d67cc947b4b13f10ea128a46a9d925282358ac975864a8464b15f33919294a1a2f5731551c5c2f490962b94b8c92c4a54554e29cb98790522a52ba43e64a878e982a329d242629d282a3345038a1d8a56856aecc54a9153e44694a7c8ec7753ca425c2ea4e4227f618285d0ca9358ae64e4851927e29df32518a264a5568a53e51953ca46494a7c8bd17a972955a3e58b45093909464951558ae62ef3)
(k 9 14 0xf5494fd6492f314ad5e8344ad97badda3d426290ad5eb1b7c8a3bac4c51b59be45088710e759fd662cc732948ca4aeb56cbdaa4dc3e66f09137529f2f50d1528f57cc9c938a59baf44249abe66ec5798bd0d5041c65aab52ed426892120d5aa506aad542688833b48d9aa2431b3564abd56bae2e9f064c24a53adaa3251e8d9da16a5ca4c4f9aaf928e9dbb61e212429ea242f54cbe42ce262ecad52bb484852ac44c67a8ca1c4a5314654a18c73849312c48cc250eb50e252a762aaa8a831943ae61ed59789b26a4c91564bd48ca2a20562b90737aa629d8bb46874c544ed0250c65aa4ac6a95a63589191aabb4fa942967a46c71356623544f6128c8a697642a51eaf95a84f6127abe58a2533108b439d2d515ab15cc3de607398b54c50e95889f922a33f59228af9122438c951cfdab131aa4851913d8cb546aba56a0f997a64fd1f2226628cbcc79ab48c9154fc8b112f998b5576a5058ce44fab5da0caa343c988ed9ea329f6a98aeb093ab56218c3f9744292f489bc4d539328fd43501415121473f3ae32811138ca94988a58c92f28d12876aae62ea7))))
(br 93
(br 121
(br 127
(k 9 14 0x898234aea18acfc8a8b11f6922acd52c5732727a8f85c9433f8ac1c2c4a12e62a264c92268d2c5eb1729a2562a4f4b914a448b18ad267e142b1136c920a2b642505215252a8d2828aa4293838569eb132829527a5cac62eaf1213a69a1d2c53448a94d29612a1a48a1224485415360ad13d52a20a36d34ed5c85c868a352b4d096d354182c7c2e54905f50d460a14246d36132311a20a4a98b4d50c54254b92864e4d84aa843e8e6d146c860e26ab93149a8b9a0bd43e9ea4a935ad87d689355cc862e9f1521f5a244c90a62715694141c268e3094558a27c35552ed1f422e62ad5c895162d109593ab431ae48ab1451e661c4486da951aab944e7e9b36854ae458ab4a391311a952e67e9b528c91922e4d182cbc09a4ab44b982a7c5458a26b21569a28d2121d6621c4b9a8b55121733528e4b67e9b12a27aa6c15a214a635cc9c133418ab14be8727e0fad10faa11139fa6cb9a888991e2fcfc1a5a25cc5e6a344b903ed25a24c5494a9d44a8e23b572a10e24553e2846a9dab93197e4e9710927b15939158f84cd04848ad909090fb215e92152cbc15aa590921a88a550a34a89278493d8ab54c62352f1aa46c54a5c4c5297a6a91b1b45899182c9242505ea98a349ea62d58b93522f4b0a8c163e505358a89b5053590ccc84a432f0a18a94a22a8298d1211b4d7a88d13d3b68219e9aa183c9d3ea7)
(k 9 16 0x74cfcb32f459b24b11d24852a2ce4a1d27ca06268c84089560ba60b4503bc4d5a21c2c4a574cfc774a8775383787143ab4a5132c959ca4588a09dd2a18250c4c3e6829562aac608871db3f5583ec14ed4f8971b562b90c9439271bc569668794840a5c5291a2364e4b9bc4a9029f1925296687a281c45d4bac5723d41fab38997a1517ec4d3164850a62fd4654b2f262325ea52be41f62653497a28c926e6251d41325ea52a3429a7ccc545529414d5ea29aa524f055ca7c828878c8a0a9b051154667a74a964e2e4464be7ca96624a47ecbcadcd42ce4f4789b554f1f029e9ea84e71b18a5092aab23dea1196a9f42c2a7c54f5a69b49ca32fd115a79a24c632ed5c86491a305316a9f49083f65e4f9421fca17cc9e7a27c8d22ad524ef99889f24ed58ca944649f529254c5150cafd24f196aae46489921ca57c91f469274fbd54e2c452889a64a594ab41c50e89b1493a9e504ee12e60d068a315193d47794a54254b150a3c7c91a296f59484b9823f52152cbc8d3e68aa708f94865285197687e94d62b957c5c928a12c4e993892b244daf48aa3297a36122822ea649692d494712eac48d07d92b25ea45ced29415b414c8c52551aaf12a528f9294ed5a860b14d146a7c5a91a494f9415327684dcc4579c57a8f0f953853a94bd84825616e9090cbd0b5e99462a355e81a2874c7d1513f3324b3f1d24654e25c454f946a9e62a50e94f8569d34d939318a89f4be3205e9965ea71312c51ead92c25aa20aa512a4650ed51252bd424b893c5521529156a885a944951e49d2eb12ed3418d2e26c3ca3d621169722a8ca4a8716249a3daaad03ca7c874c427c87b2c9e3227c4793f31262a4c9e2a162af1625389fd053e7913ea192bb57307))
(k 9 15 0x8727df26ac7c131869ab15495da15a5089f5c81c526b98cbb42a64a25e32464ad2121c6321c64ab34390946438a9ab914b8cacd3ed597c1c868b15c8b96a8d51199799221b5158a4d1e21b07126464e68f10d464e24ab4446447c1dda4550707938c65aab94f8d103e906937697aad093298ab41b042ad0612f68bb4c92c5268f08f49c1d5e23c41d1a40d3eed0315474127e4abd0e61cd1e27e8751be447906898b911b190899889fc65028751b554f170a0c851a23f0114245d1b21529672cf1528259d1b21768a52ac8fc5498c5df20f98ba3d620c64fc7c86a7a294ed262f92c55a27d7253c5d464348b94f211724dc1428d4e12a8f12a5c94f518b9212c453c164f3960849d730511e5698b09979170e297083a0a6286a121c5317ca1c4152628e2e45d0526d3e41445e1b514bae441898c5d46a76a83193f4d25e4faf49e92e26d0f0514a29d7a28ad513f41534638f8ad25e470974899826cb5a36433f24296c5d0e8312f47d174393ea30a8ccd1f43826d7250ccd3e6301425ca7e4e6ad361a49e2a2842988e952e43891a4dac44d98abd90a4e0eff))
(k 9 14 0x494e93550f10d769ab0717a769aa3b4d5839192f482a368c97a1c4a911b3892b1964bb5ef2f1d246d4e479da29daa1724bc642e50d5887f6a91e2e65f0512511e6a9731997bb60e119649012e57b2f236929259a9522e48d91ec98cbb5ee9311b7c83fa32a76a82267f6087f51d5f8dbb5eeab092c1c92cd61214541326323052f17a465931b2364fd2f9093b93893126c98cc1e0a08f6a81fd359eb565e8dc3df24651f24a1ef5351e370f0869aa4c57292a6e8f071923796290a1e17268c3e6a13a5cb446aa0ac98ccbdda9f0e92e62e48c74c5d561d2b123e11b39909212c61a0c27f13350a349b82b0445dd2c57f87f88d11ac58bb05f21ee8ba8c4be422e632ad152126b98cc1c27cb1a18b13092320a4e642ff4d92121aad46b05da137251616282458b1792a8cc11175c8439464d65f0125f217fab454a2a242b9828c58b90909362c85ff07028c9390b145064aa98b88fc05094a446883a4ca320e9611a934bc85fee95e90724a838929c4a910549a531997acc829ea4653951905465824bc47947179291522a8cc144e9471722a26c8328c849c67aff83a844e6467ba5e7f94b13b2513746ce62e28c90a2aff83b1592af))))))
(br 131
(br 105
(br 103
(br 89
(k 9 17 0x39d2d2f4ac255f2808e61cd77212427c89bba62225b0b446032712d85890a5f3d7c897a4f4528aa5cb6231325a7cbd449d11a5898be448c763626488a3a912bc82a96563544f64f050fa95917112425353d93a36f9b5a9c44d7615ed5a592746c3ec4e0a24e90c4c98c6df214a3a53237977130c7354d6354de244a1264529327312f45a745b8ba748a12627d42932c713a5293250b54974b13d4c6a71b8e85dd445e9921c63a6acc4142b8ba4f58e91d3d642990fd5294b4dc489c63a7aa2e463a4f54747d21a296432f22a16e50916e98ecdc7a8f54c951284fb3985d3c2849d23cea51c47d2cf64c423e0a7c9ab0137882c6c829f288a3c4f68e88b550e09d9ca4f0b4ac264e64e880a65ab4b57931224a1528529331d12d4751e4c452cf7214ebe5eab506946df244432692a68a7aca7af9938aca46d544439a561324a9ce16121256d6acc2e4ef9579232f4c93544ec449785ec6e8ef98988f216c911e2858e1d45d4ebe5ea22cbb4ac4c8c94886acf5426b151a789d26c4c93a48976bf1321613248bf69624636a30fd4dac63b2514a6483a4969915aa56a92510d5096303032a6432a449b5892b2dd422c4912854ae98e8b117a893d4488bd989f4474ca1f58ea17c83ed2d0317b311aaad23a28ea2c4c6acad5ae9889451626acc44754a4c97a43456a1ae95888b26c996ad246ac4c264d643885518a158c94b7845dbcd574cdc6ac064709)
(br 86
(k 9 14 0xaf1373597691a5f0908f85bd40f34b4f6020695da0c9b08d5b9ac4da8642ff2628a92f244a18491b08384a2e4cbfcc79088f46c8daec7991548616c7aca945d94e26e46cc7a6c25222126b2ec44e2e84a8c8318e45ce6a7529fe132928378e63b2de770e62788d3bd6613230ee434deff4dac45793624ca326e36465091e7314051e22e85c042966253612f3639152a64ceca7ecc458c248991742547011061768307f5d95e6b4c86b5192625a990d68d4dc85febd0798e74b132bb908732ec8aa4a1f6469b9888f29c91126398f635abe4e29c42d2380abc4848352aec9b8984dc944dc844dcac1ae4e9289b90d345783faec734dc8c5794b53977171765445296e5794e479274d08d74d64d72f8483e9631507d8acc42629b58c24988992d5179ec044187b1326b5794b46d262549316735a6576071aa91a3cc248f93db384f50a6537217fb5490a5e4bd3716eb39525dccdd223c8345ca724a9b98925264932dca50d6265d2af256a79394d354748b1aa8b129aa896ee9359373704f1d273a58795d92f81d161231c6391f4b49484a075509d31d464789956d4e5d896a429189d99ba5374589826e66b12664dc49d330baac84aac4c4b56a8b9092d66226f091321dcd2b5aad2dff11)
(k 8 14 0xb722211f138293d6aad41331311aa364976204a5096c4e669293d43612c91027fa641f3253d8a385880a647cc240faf94758f2535adc25a6d528a58e92d0db4d1271d7cad44761a18c8ea2dfebb5094d11546a5ec9256508a5264c90d6a15b92b14a8b5ac746494222c4ecad6e2428b11f2b5abe54ef51363544e50305475114e80d72f45daa8150845c751123aa9264959338588e9318ad3c7345a941334b528a5a9516a7091a2e6b42d4a217276a831d0918f1735d2c1075984cac8bc2e3aa15b92d4749515e4151d3e936a91028d91d255aaa514a22c4c94b098ea857613982a165d9324b62eaf063d65175791752a1a45c45a963a21c20c8d8eabe12a123a93893c151127b1712246c769622e2848d97c241cd4b1d459051231d8da9c4c50d07186c264627296c4e0a2750d8888b29d098ea6d62e9)))
(br 91
(br 92
(br 130
(k 9 17 0x27247c8324cba214a5274e64e44192e499748f926733ed04a2a4ea712e3991e25c933ea1ad11a2a087352c9115e930f22c71f3ea5e8a4b14a1cd3a0fa8f97d4611d1ce9d2f9f526354e728290c74535225053b1f272a2921acc354e1a31d39d1e0c6a759c6ca4a4220327a293f0a2772ce722948514b2d14a4d23a9697426a7474a4e144619c92710629cfc772ce9e474ba12231cc31d1012ecb4e67da083b8be9314c2a4a53791e57a0e6602f9f526418e745073282a294e5e0760fa97274a6e99cd3e2e1529110aa302fabcfa86a4c1cd1ea568c2c8f85d276162ce3651c97a4c39c7d1b11f475272c8c72cce70b3e83ed14519225053a23cc35b1522a5224e94e665254107da487da0bfc7e8a925c733ed15a27b24687a5e9c92f4ac9623d0f4bce64cc91d7c5393d586c6438e72fa28f3039acc8f97c2c1fe5b231212791e37cce9e0ff2311e86ccdfe8b13f938d52c6564841225358cb42bf3958cad2f8b83da4453a4c8b2028f9988b274268b3d353d2e85d4ea3c4f4ba49d3ae92569785d5388b2744f53a7927a8537accb092125e73b68599ce7a2c25d4e4e9969f682eb)
(k 9 15 0x2743a6826898c5491b42d464853b17242748831f4d122d46f31d211fa5ab68d916ff31856539505d30b8b8e9141749470b22de68109d2864223cb348492885a0e2ea13c91750448a82a903fc5e16a17488b46c458749bc7da0a4a0bee98bc2d467524245e5a739157988b9172d0f6a13cc285173465a286430ba68519d2750689ec8b7fd7c96d3445bcc459213a617178e92110e53e2e8eba428ce93a90ef521625a90c2ceb3f87b28e36ff12d3ab9e82a50a51765a8e8b3286722cc59c545662f0d759174342b69b15282075508cb3914a9fd062f1d748a0c6d0b21a84badce21c29a3675c2449b4421e6215fa49e52d86a2c75917177f94127aa127aa6c24859172510b419414b9162168322d5b1515e8f820e72a0ba525346163fd171d79ac4b0a821eceb98813d5e9309e9d16620c81062309f4ba979083fd1742d06971168f106a50a69d1d685accf222cff1fa80c2d0e1fe8b46c8f9664751948501203413ec2c9092f848e79288594e2eeb51af44590b2828bbad2e212a0a2e97131b4a828593123cb375cbcba2125c5598688fa0d2e425010bd3dd051ead1063e87d2cd16a508e9d64a504fa216833ae2ea13c8a10fe39a9c8b2072f0f645bfc4b6427ea030b4391722c25e3f090a0c24f613396cc496c3516ff0b396942848a198bf445d2e2ce2a848a8c5e1aeb5890914d84bac2b64257c84d362a86a2c3d83bd351723109958a59b4af98c7545c744591514245c36670b216245d629c6f29e7f45c5dd2d5))
(br 104
(k 9 15 0x2962a86ba410f2d5288a85d0e68d9c828a345d1b65b4d26e4bd1f414cbd484b9c5142347f2fb1d1952863a8ab10d658d361225b4d25a31e4211f2d4cd05eaf306b31c73a5a5620c730e64191e29d5b35a174d4b64e25a2d4ad2969ae90d615b4d266961014c9f4ad5dd155e1f4a288fa6a344698e53446cdd4539ab613111425a854bd4914694a2a4b1294c629426ea9244a574c2c97b9cea21a20e6ee98b8f512b57847d0423e4e23e973785ba53214e1ace647a943f8734589ca7ee985cdc3a5321ea3e9ad422848f27ea7a964feb66b52b1de71d10d0e67d2926ba58995d886a0c4c90d739f656106a52443e8506030b4894b2d1230d9391b0651da5c9594546e92730ca8d829cbb5986aa4526968581c6934543656af14e52d2b4794b56c8fcace62168f63a36a58ec144c91a132fd45682264b51327d10b54c348ba362208d88ab48ea64f211f4d0a699115a085da167d88a1c4450e2a4ad152a5a688e9c5326b9784994146ab45051aa110e56d2e06b4b9167d1d835d2d0b41a94399161415d9f4a6266bb42d065155516d41d042bca51a55a48c6946d34adc74d6999084d1ac7ea3a5f09a3885da5c79a2e932fab48884cc455a263417e8a924e1a296ada4c998e9dc849554c62245479c8517569fa08745e234b8682b73986a634b8e9154451d85a0d621ad41176434d623420cd6a507d35a66433f21aa485d8d61ad1fa4d2c264a62a4d6282a92fd6cfb2f0992a8a92368a292a0aa4993e92223c3e9ac8352cce0aff)
(br 86
(k 9 14 0x4247da0bfc22e4b533417fa945062e798a9c05febd1d622f3150421c05fed5080d05fe083a0bfd4a1ce79c24eb3fd7a06380bfdaa42c3ce6288a948b8a6a3de623e2247dab0915f88823e4b119fbac534d58494d9885f22a98a0e8226f550d61a5073188bfe96790f5356a24944c9fef5466822947faf42cdd6d5988a52226ac245e8beff0be17ae73551159bacf228284bfc849d6d5098b55d7171373fe8288a643fceb98824c8d1c5aaeb88af4d72f21622eaf6a87318ea508d42cbba2abde626e31d1b417a828a6b2cd325ec2c0e7419bbcc4e8a786c445557aafa16534bd978a71ae2ed5758931ec3b1264594d077414cd6c4692e11a5ed2c5ed6c5d4997c6a880c2452dab174b8bd212d5498799f44069b0945d1a2346ac04145aa469c51608da0d2488955a69c5014c9ac998f6358a09aeb65d869126d5234a5264348f66a9e4889176a8573548d1a57a535414c9ae96266bd0868fa6616837fc8445d4a515154c8f5424185eac712d7a875a5673514c784a6485a8a47a95e60e61ce4ea2a94405322656a2d435a668aaf26e6394529695cdce70929a264a75353a2b68496a6914e99a293329e1aeb88848ccd091154454a1e493a461214f1175d7c4590991915486174d0245174d8487f17ca775c5daae92167989929e2208345c44f30be41c5c399aaa714f27528e745c458d6f310349c8348b54978e9888e98b9e6738481ae1248d16f31765c55329741358529ac8345c5c1c4d61a49141a65fe4dc4c8389fe2f3f1324de2f2f1414c89bd4e2eff12f45acc24e2e5f116398f30e7173fa9dd6b1)
(br 89
(k 8 14 0x5bd1f1f246e0aa7082c04e947c2c2ea0a1769e2174f459323245e9327928cb19291b53c743e47c9fa6aa6e52d07410f93ca9e6221d371aa85a0c991f20d6856aa9d4242c42e9e8b2169929dd2a50fa12b6aba5620ea488fa43b24f9508fd214749b47d4c86ac640d6997ca846aba54a355015ec245083a90f415284ed05014c89948c4cc2d920873eaa414e9298cfaa111b23cfa9910e4ca94539014ca75f2f52122864a534bd2643e8a58489d2864a53b563a2849fa1e7d21e2449929e7f1d07da08bd848992f64b2f7384ec042768f2510d4388f4ca9e22404475d246c9d80d0421a8ccfe9643656a7828475d2714044e91e4bce6475193a66e17a4ecfe03411424e91e264bd97c9616eb)
(k 9 15 0x23ad5415115041d6228291d3adaa7d1d68b07d82875ccc445d68ed051a244af3adaaa9038a02eb82854bacaf6a838952eb2be22b523284a3a204918288d475e62329123a2060b418588b26f092d622a52562ee4e8e92f475d65049b922a0c75e6474eb1d7010d645cde2249d1145424e831e737a0c7616990718e94a4c863265f2141979d424af98496b4d2b61413ec74a0c866e3e64af31f28e91d505fe15f2323af30813f91e2055ef90e241a02ff9e89729ea09fc90ac2714965e99358929ec6b09964a82ff3cc40532496b24b525a0c2c4e52d485253581c642849ac4ec96962034f4244ec96364b52585be50e27ef30c72f8c74127e1f5f264c941f5f3091f2b50770e24f8591d75a65462128d13784ac47588d84831d069ba35eb4122e1ad8e1ea528fa6b11e4e4feeb9bc743d4fd4c8eb5894d3f54a26ef328a1f4eb9ba64435061fca5ab25f106af296739bc5e3b0b07d48c86c2e4e10695a17178e897cccb503f9ae6f1775b55d2a112b82a1244439cfa23d1a234e74ec15d61aa39c240e6791029da5a947994b45d113ce12296a58ea2c88a3a444f3528a56aaec08fa9c9d3316a86cfe2249d338292708b8ecdde626e7f13a869ab3f8bbadd22829914d468c91d290a36821425188b748a590cde3af31165d839cbc1cd3279c8656143254c4afa7ea313a1cd322750f218dbe5eaa7)))))
(br 115
(br 92
(k 9 15 0x1ec4d9023a9e4958a23aa2e4fd2f4ade65d2168da8c45d214e89d23a9592b3ace213cf6af1393aa8c1c485959d6a73e83ae671946d1d1d68ecad1e4e4910ba38c841d68ad186c144e95a10e8bc25199ea5a0fa59cb53145dfa2568f28c4d966479467545c262853c946345312ebce3a11f39256206f24792db389d42e3e1d68f59d0447c9d23f2db0a7321073a090a1763a112b325e5ad182a941c5a2928f35067a9692f0ba42d049ea3ead8489292398d65fa48c346468582ebae2f59868850d23a8e32d02ce7271214de9d3f422e859cc360ab1176475095296244cf6212ff12639d0424e4a24cb18494f5f31890cb44852d7fa5f0d142499134dc74ea2441ce16951d61cd4a3ad62a71458f945858ad4f48fcb49ec35d69712e2548694e57a5d02106971fd4abb8b88ca4aad136505d65d88faec5792eeb90cf45a92e2624bc84ba1429726cf31d79919127251fea083e8bb418c91780cf52d25e2862efd2b28ba167fc350e4cd450a71f52258d2424d339ec04435264d8a794e7d4bc844cd2b5794e4396643e7a23c4b9371f0eab39688f47cb38ed060ad50f61ed524e90b1ed1e11fa09ec4388fa47413dd9c42ceba090b8b97d2e10e42a9475a740bb0b242eba0a12975994b4cca5c252546c929211dc8e921a2c5d4f4948ea9f413ec2c8fa424162e2161292bad4652d230b18fce42c68e21e464e4a0984df250b2c8e6248490c7d23a0c2536bd)
(br 98
(k 8 12 0x1e6af0bb999216896aff12513b174855e46d217fbe45484e91e5d1ad5e0f3255a88f1e6759754f1d0b516a877f8af117a2a9e263cc7fa1c5a843937135388bc452157d15f2136b522e2eabc31890d15512162e79a9e3a8d0a73f89687d56d2d1e4d88d2741ed667d11a9b7c8a5c049b93a53c85d64545dc8501177110fd4f576f97f91324289ad4bb1d64e6260f3250de47c4e8a23e6eb312244c39c85d64dc1fd0f39c8536a78ea6479857c5c539214da663a2bc8f26c3d9369d46e26474b513a505154951d47abc42c92d051d47acdd6264475329b10e47532b508a9ae6621e82af0fa5a8954caedfec90ad27626275d67f84cbfd7607b1228b42d1f133ad66246a09fe6b0eba0a467fa1d360f635936813fc38933494f69d0ff2825d3ea3d5ebd)
(k 9 15 0x41488a0a8d11741457a7e87a5b540e6af4c884a65aabb0799fe86a343593699888eb0d61ae96af2269b6a8a54344d91f4be1257b54212d531884a2a48e034144532ff5d891a6caf0eb51909505371b2622bd09a090b80a3c4bd2e8990975913212b14d9412270157b548a88aa2e624b491cf6024c447d6298d153d84bfd7aad10e23a8f5288723a6f14a8f758416268710d08b97d1b458888d8ebac4750547a954e21ab10938b88f2750d43c4449c74398933ea1a4b51d4ad1f0557b441cc91c36124349d21dd61d64f2bc1a31d3ac8ea569190185abe8a731d68e88ebacba2b51d12f75b46228f11d246261aca5a167b57897c4439c851d0e72575a75320fd50896a3a9968d14445191331d68a74448a321d0568a3d4a1d6871d64f10e4cabc899134da568584bd1db795d1f42dd68f23a4be130d64885a1caf14789a9651d16958571474720b1f4d91d44e168f0b7ab2af3ae4a26c8b8c8504d2eb80a757a40495c145e94b311424c95e12b38c15371d050c6521a7a4a538a2c0488c0d6b130953a9411165dcbd0e48c5dcbd321172f1212c537235ec244953249486c450e2d5091424ac948ea65922b42826f4c93b255ebadaab3)))
(br 127
(br 104
(k 7 11 0x82a3abb20a07d43a0a7b578af24c8b1115055a6b63a94829064c5fa10a93868eb21a8b13f568fd4350e4c482c3572bb4b8a12543590e45d05499c4990416433f4cd063b8fd475427b578a891f3a9ec3dabc1330b91895284799ae5e45505436668b172254d610d4c4d34b41a4d8eb1)
(br 92
(k 9 14 0xc70f596a2a84a3c4e62a45dfa11f3d84a845092346dfb311165aa5a25a978f87b50c849091722e6217717508909f445cc449916a126d8e44c98a8d1f1d10e07bb09f51f90c142429347d234d8875da1624c29a6250a1c51a0a8f8d88dcf451c7446d0b5190f152722e95b2108f47e3705216f53fd0451890cce1641449c8484a5dd644c87484a9c15094d880a4297272c713352d4625cf25950f310f282a268ea3d16bd17a6390d4381c4bb216929cc360a0ea43a0a6fa0850506243414152eeb266284af21e961e69729aee2e043a5f4986a7a434bd98d94434a19ec74214799767a56d061250443cb44e9fa2565b0525a7e917126f38ea844552db2915a08712143693a42b1e3b312469687545e3a5253982c3516b12665a9311f6824b5331419fcc5062844cd168493d4b56a2146da0cc499c35364751521c96a670525a98c4c2d497c2541b3886a3ab59f87b45aed1e4052129226e42969d5510f6a1177170279ed42485264dad421c95a689199451a4c243e85d21d1e1f542455217586f4d88f2544990e7d5dd055e136758fb4113697831c7e821d64dd4ea3090ae2853147cc6296535dc5ca585758a624c5410af379088bd2d0b9688aa3c90a130d9790b91a2d2ed5)
(k 9 14 0x11d1422863abb09913341095a08954c889a652ea15d9131414c52143a6d6aa506b1ed412655e2664cc4c955d844ceaaf1774125a8ea82991514c4e2b54db24255766392188931285110999f92345a2f4108350a2220e82af10b519134592142445c4428cbe4ad04d626536c75281ec27a6e42af0fa1f68218e122362e1ad3245c5f09b90a5e8b4b884a034d212f32029947aec3d8909434b1ed0b4b8952b685a672144c8a9e72f4580e65790a6536c76a88b45c358f645d4626490a2af311398c5d16c75881ad2e184714dc8447828cf4fb010af28c930fe3e91a9b908a326c449266b1323ea128f80924485110d7014ca2e51452e9b314f61367242136c7998eb8b97caa9013e890a26790bf2f9892d1f44ce4288d5489a9699cc58e10b89c04a5a2697c451e8b5eab48ea220fa4ca6ca0941379133e9328f07da0a2e1138ed45329704f4388f5483aa8d132424b496c4e22874dad41332f54899898691f5094a92e12a9b1314465e4c53d7c83e97c95a0aa50ebb26684a4222b2f486821ac879b9154b442453438d72f23a96a2aa30f67ccf4e2485112d435c5e26af6487582fab4d6971d6445213e4a2a7ab0c5d0935abc4c8934b8f94389345d0957aec88a42898639b9314b6021317c9c4b29f3018d94f2661611b21425d6a3202909013e53240421d1b1148419246a1e6290be6665153d84a6d7ac5)))
(br 121
(br 99
(k 8 13 0x88ab495a9c53c745e84192a539cc4acfed1589451163dd044ba4e5ad5b4ace6b124e565413eaf43d9162469749d2256ca0cace6d556c24f511d212952224c69a4e45d8ea9da222c458f685a3c49d1e9fa9e45d4f344adc265e6b0a5cc5334ac39cbd1653d2f35a9d5aa50f685946538a717c8ac3d162752622b5926250d341ed0b3ec144b91649898a7297a2d4e28d0547c754a13158a4c85a8c2fa9e8b1161e5053d897d06168f5eae41fc52a9cde31447ba526162a131449ba496296979ce16484a309124cfa4151e58ae451b1426509ad8a6ab35b99ba4f6af)
(br 92
(k 9 14 0x11546468c1451c748ca1620c74a848597e3a11f2f47612415a297105258a11e55941516535055d850a62790a148531bdba45d8ea9c4c5a21165dcc4e922e84a844762e4c5a25f9791d23ad18f895cbc759170f0a7a56759b69a12f52a2e3aa109792fa69b62a0da8b8eba44d921505d71f539094942ecf445d3d50850d3474d65418aa122864a6d24a9d14e8b881509595049d74c755eb10935688ccf48aba50520a74c753623aa11154865e8b0814d9bc4c53d516424f5414c62a0f2a10bab10e62fa963b170eb2ec8b978812951f094b8a2a828114197a569311e2670974d34485d23a43ec8526ad122126439846f4a88c97502126eb126bb246a09ecfb3d1024989124c8f2e8508bba0a0493748a0922e9285631d578e913d476565d0fa11f1d1167d8288ca433d2e9152e2a0c752174a040fa5d908a174a94508737591f4d850cbd4f45ac48ba5e4d86d1f5168753b540de9b26685a2d4649c49bac9b09b3790b242eb8b97c9791e8b4b825cfb212824794f504fb0518a3e91e1267d206722062aa31178fac55ebd)
(k 8 13 0x3a4ad3445688e9454aa70957495a11f49dd2b153ad47ca223a52f8eb145e8c5578a51eab53154e810f94752f3a4a0a4a8884acfe4b2723998e3ac51d2b108d849364ad257ab254f370e923a2831d75b14c95388292788ba451992c557a74498e93d94141511475360e64451d359d6a76291149c93a4b090a7494344a192a4e82f51a31d5d91d14d88ba488a3ad15291f0955d92f5ac95370578875dc9ceb3d44685d49e7b09b0875a8c9b9bb159226f311230910951c44578af0df1d0852464a9bc2546c55ea3c5382784fa289393c855e1414c4458bf217588b84a5c25c9926e42af5e92108fc854ea504cd1642af1314bcfe47892aab2157c257604be968b84a9c516329092f4ae1229e4eaf2124251e121475329b242ad2424861295578992048ca6220642a553aedd2d5)))
(br 133
(k 9 14 0x568812b572494b9264549115a9328729566d5132628a516b05097c95d6505ea9959b2421c919291380880c4d8a44d5a14649c0572bd0bd3e9052f572354bd1ea455212f497b55728b43859b24438b3829392730558ae4de0e911d74c1572b11d67ab242428fbad8a56897a3eeb22d72bda0844ceb5eab48992f759eab31d6898eb28b135eb15322b43ad7ac51fa8690520b0d06da6c542f9271d749133ac5f10a8725e4bcbe935e90148490a3b514b421cfa8f87d37d15aab98ba5c132c92f45ea46265288bce449cf649af572325eac710d2844e893274a18688ece58ed11173461a434a10a14153b397e8a09bc86a2a24e3b1774ae5622649296a37a0a4cacc9b91e8689328e2ec5648992a243542b516a8b892c0532ad0879289d24e8f142875a8e922a8ea847492b2116ba2c04254de43c9532b3099a4a832cd2a488479232512247cccf64852d4948f26696a4a496b28316a92acd0e202750b59fa1c27f4f3e8815ac1526b96a86ac044e5274e832a649143c942f8c792890b5526ad0c223c4798e7b11e4058e933eb141ec933082e9ec4fdd6933eae57aaf)
(br 139
(k 8 14 0x11d455d6c52267595abd1aabb1265d8e94582fa4dd60b12fa4c17d268b07f4bd26eb5e8528a525c7c8b21a9890ebb11f4091f5285337badaab91223456211689b555a5289307f53dd28b11649af572c70f90e945ae4eb5887d22691294529d644c9fbad0eb514a43aec22ca11cc9597d134094a2452b27a5894d4f54aeb3785f494a114a8b2ed0eb96a84ec4ca7a1a9121d92a7037ab5aa325f2102528ded57484a9d24b17a648e92b5aa6b053a05aa6498c8292a58864b14d12b4d674a4e562c4bd434b90fa56886a0440a5486a1d72d55d89d09d74ae428c9362841a4d72bd10e4093ac90a14195a254174a8c3502635cb55d6af)
(k 9 14 0xc50c528636a717a8183aae5d2d50b13a4a76ac442d44a94eb17487d266539334adaae913323b2b6aa3d7305176538f526caf236871362128f57af58af90bb31cb318ea774852b1da2504d121c4add286a4c45a9d722b44251ec50eb5cc157a29c099a9bad1e54d2b538af0af264bda9a3cf629e22c51767588f31cf6b3648c707b5794ec90bb93a2623c9d5798e226bb1ea1f6122be4b4b43acc3a88f0eaaf3d8f5424af52c579134e9ecbb43889a1c42622638448e27b4eabd7ac57c8eb0d62d51e1171353aec3f54e29d76b910957829d734b44d1614afd40c4c51112ef7135d9152d54117b09038a64952855f2575acc8492b57845a9d6a16a8f5d8bd11ebb0579ad7aeb5681f5d2a711ebb15e20a5aaed1e53cac5794d0ba7147bad72936acbc5e9aa5c8c92f426e3eb9849a22e4f92f4568534ac59a2c1e49a5ea0a9b5cb54de1f22cdaa8b109345625295a5c92f1fd1f5988f89956b54c920abd4d9ed8e2e4d118a18abd4dbe435880acc7eae536d50b3315f2404ad1254e9254058ec52e57a21ac53d592202992b4415224bae5aa7b578d12e45998af904053af962972bd13626509084a4b0d3d976af62892a130d59b250f23))))))))
(br 103
(br 89
(br 90
(k 9 14 0x23c82a1a2972390939101a5d162252e3aaf17621ef9325ea4e55e404f52846abcd4a15f39226434d591aeea27f113828617686894339143258e82855f4b46c89a02bb40daa3547b14a398d557a1e81cec89a76bb20b1b2386a91e41511236ed176d543c4c2074748daa648bb2367376c2491822e96d579abce3191928890152882c343d90e3e50533c6c4a9014c9cc82849cc5017c94a8f242988a521caf50891cf602d52a8672ec730ce398a5c45235da1c3ce76223133d91195abce2254a53547b2226494b2b23a9190182c6c3e4d549a2252895648a58290d35646bb3fc9c3b488a0a46dda8f0ed50a6288b548d85db251e7d89931444889f48888f8eb4488c054aa90829f288a3cd524e5d8c9445ee7d8981ce91a7673213dc8e880d14e6284d109293c73a2c84aac453a10ea1265ab4b21a265aa544d1485114e90139c9d5e4446aa844ea3647b44479ab015289286f96be452e3aa5325eb0b)
(br 100
(k 8 12 0x1e69b49c76932f71224d94b84a8c9294649532af13626525859cc958f50b1254e7258590b518993b5ee1da52cfb13216f5425768f119489421eef99891d4c8f94754e17a93a26f926258c764a48c98942f98483ec650909ec253b8ca448ca3a46612a11424a90a07b4aa8c50a153628c4291538d0ca59eeb70e691c65233176c6c0952eca398bb536264a77a8712429925649616a157826ceab115e5d946a184c341c52a414f9475420bb2d475222550d4c87aa3a86c9d193f54e132af1324aa6c93a5a8ea442e95142e2642d2a7d9284dcdc868b17ecee120f691a544ee321c47d2149598a45dac7)
(br 115
(k 8 12 0x4dc8c8c93654cec3463b0b0fd1367ea764648ced2a492a1276a6e261a292c4c929a31d85d2c84a269d90926e1a4ec732128b6ac3c98850a463a0714e94a5e88b6acee324651d7e88e9ec8c8a38ea2d530314a1da9b4261a0ed988f29b07d25483a79daa50fd978588f29b9dc25aabb076a6ca942e961faa5136991330b39885c1484bb61a1c452e267b212768de9b20a4d87b345532b132929a30b4e84d8c213725424e2ad0e29d202388c29508ed44e2908919460299222a9152a590b8aa85aaaf)
(br 80
(k 9 17 0x38c4c244af1265ba469b7b8632ed462071943e272526e819d3091069ba4a1ee2646cc774b44405363d6162dca3246bb2165bb1c63abc89a4a86a6e4958e9b8ea644345bc6e468593742c9b93b1d0bb8487f2ee4b234dac449c4e98f133e8af18e4ec4d4e474af18e96c4da30516e24b2d24e968929329b8e95b373292726cb74b44996e49499969f45b93249d0b37ab58e24ea71253a89b3789b5bcdc49e130f4ebe484a0a859094050b13774c74ae34499127116b179a174d07f26e4685ab42666e214998994f1d63a9426dee578a321c91a6caf86854c4c38a1224c7b89a4487294929133de6e0e33191925262712624c5257cc4cca9b2121ed5389c66360519ef4b43cf71322681a443dabc519317b90f07b7b9474b89a6d3aed21e8190b638fe1fc548feed4384c626ed1da8b132c74d90325aa794ec722a7f1234667a96874d3e3a8b11b3f916ed52830c2d4723a24ef94762649de64b537092a1e6f2726e96d2e166f1e62647d85a9492c8c9181ee334b89bb55ed5)
(k 8 15 0x48d0b15e528af08b4ec264685b54a597613a638a56ad2e76ed0af44d312263990b57b4452dda914e94b3dd031dabb206399d29114674b454b1d1034e90e0ed344d2434d53eab468a755e1da1ed3a5ed2c9294f270bda2c0d221ee59697371a3453554b11073918d531c2bde62dc639aafd91a2e9618e6ac44f9226ed958712dd190735b8528c72750d58d564e7e8a58cc242329d35626ed09d31e26475d21cc8729562d19d8b12364d89b3f50a26d3b1fa8e9317cc6ce62471b354919ce964ed2b93c24848fdaca222b246cc7a4a643da763ad13cc3c5497a8892216215e711d2b137891a44a541c75160afa5c752711d0f727a5c4c5787cabe4f2b1222dd4a294df1b5385da1e8dc4dda15ea92449b9624aca4c6e3a14d8ea5b378590b24e8f41a95a305)))))
(br 93
(k 9 15 0x86838c3612b124a162ff07d7fd2c86c8e6648e12c9015d071d7f8f94750d0ea4987d5b94ac72167ca028994d2be9388b85a6506ff9681f65a297138eb1c998838bbfc41c359226418d2ab126290a348e8954689b17d62651062c52a572165351a4c56253e3aff91a8452831cd54daf484a944da2242d82529133fd4529563054181b537231ea848af3fcf596ac453646a50b724d8e3ce9289a3202fa6d8e9913252a2e4614a4d8ff31d072384c745794a42cfb0550ba480a1a90880cc4fa21a1866290a6c186624c4f5908989eab186a0e663d47fc062e0acc85ab5526280d34988d5388872b29b58d16124340ae3ba6ce24350f3176917424405133ea2e45d2f48e12d524e89852d234d9c51398bb41850b14b176a9133a62209b639aa71445da838c8ff0c77a9feb11fef918ea54647f884a6d8e1ac1fd8e9b20d324bc9921a8d76884906a5109869fe9b58c8d420710e287769f3093d420e420b795d2e227692110b8fa0c39853662a9126b72f9390d32d11b3141d2df2ff14b43813e967321e122968f20dfed55a891bb498a943b90e48d37090af425db0d1da40430cc54a4055e4bd1925e43a349b84b55cead15a15a3e84c8e2b1435ea3b50d438951da8723a3b55a4748758a0dff234683b502af23af51db191fe0be31d06993b4fa1630d106ff57c8d4212d47a1af53fc8688309334ab5ff1107144cfa7a84991e41d2dff1d5a84991a285022858e43c4c2c52a20542af1e624e54d16562a446a54a11628399bfe0ad1)
(br 77
(k 9 15 0x2463b542495093b5cead23a2c484a3a8d91854cb437ce448d163794f1d82ba49b87fcb562829ce1d2bd2468a952b18787691aad23a76a84bd1ea74942b17b89929c53923415d3391cf152a4828ed265423b51ac113b27aa62132346899ba60a0ca8dab5cebd24a848ff99b25464852b1da4e9fe39daaad1f28e899bfd92f51118ca1e1aa7fcce0ae9578f947420a8126482a355e20b3320a91a357ae908ea62f98793982992a72222128d26646ad63c4c8aa4a28c2658f13968485ff331626ac9646222f78c9ce21b33050c767235441af66719057c4e670574844d3748e4a455234b666a107ea5aa331e4a13cc7182af99b25eb0b23291a0a4148ca0c6097a235626ac8dd2324273199da0ce71ff232133723282905465063d66e274570c12f5fe569ea8d152b191ccd4623a4cdab193250522a29e723246ac647fc16668311a6a9eb2339d5e48c76c6447632e97b82c64a84cf43a623330909627356cde1ef3)
(br 81
(k 9 16 0x48e72812667b11d41672c709d8c9ce7b88c91b394558f3b1fa638849935315a32543170af50857c5d4e4b5a28111da985e992913d62e8f08bba60a64845caa4889e8d2a542ff23a25a8ea862e928fd47482a3a8d5391d4450568b1cd62d55315a688c62d49e9d16aff3dd2c3d67239e8a639454dc979099bb1cd623b191524151d16b118cd146496a54bfc8cb1c3453e1a321474b723b19639ae9616e548569a3458cd9c2d55a232c12d5a29f11d5092347515468bd11a889daad23a528e69cb4632c79d8a1133828295073b8c8a120e46e92325b890a3a8ca94f59c8b742952d145bcc073a293aad0d68c8b17394d29a4ec444ec756ad108d2dd6a64bd69645d151cf254648c9ce29ca6a2250e3ad15a9434508cad5a2444b15688eb9c8ec654e9d0b11daad232a7849eb0d9dc0c7f9f22353711aff8282a63aa1054a2c58ccd17478c12c5421231d3fd4f0574821276cecd7231daa1212098d2dfe84a34a97cad47c931768bd2c6121ad4ae756905424142c12dcfa304143494c522b74683ec0d6b1d1ce4748b0c12991935cecb7469094145b512525393ec756aa568c6c09f2da5a2a23b5322cc79c85ec6445a2e44e67051628289ca6f178ea85d20a163ccc2c54273c94ac94b172267fa22b5568495154b506b116b11232a5096c5c92a2a9cd4d024e8a125b0563c4c588b19192d4e56af51199d82fd2452d1ac79691b01bcfaa5a4c5447949565074b9b8e7284b51ea23d4a8d9cc75a30b)
(k 9 15 0x3e51d5a886b251943ce75391d39c0e74b8ead5a216f093d420e2319222869ab0f0b589b9d5a39d0916214b1d5a88d2d51942441a1e8c853a956b1d5bb445b8b114eb7878f9474b75abd517031aa2858e20a6f0a7578d1324a163d2c4760657b9e5607316ad5a5bdc4669673c0c5294e1bd4b50b1cd616f030b16885e9ab197487923ae915eb150b1c5b83456b45356067b8b12b482a9c56942b7638c73fc455aaad20ae957cac18229d6a9f3982956ad113e6aab5ee1195ad14d58188ca9c488faa114b96848cee32ad639ac0e69f9384151952b45ee3a46aab55f0b418bd1fe40da243d037aad4508ad5e8d13d56a9f052e06b539a9c58846bd54e1eb0f56b1c6484ea0c31e1e8d748a5bfd423b4d520c52c74cec8d63c3ca11114e9fe071a6a8f21285aab51aae756abcf616a46c3c40d6248d37a192d23b3785a844a887a9cf21feb111d87a9d1a2dc8e85b91b3b8787314b3b8ca9c9d9aa4ce0a4746acee32af419194748eb048a8a58eac542e91fe5385091aa53d4ff5891129b093d4516071d3fd6a0d258a3a46d14848692c48d073a5c761f3724682bfd6e035c75421ad1aa514ab71065089c90aa51cd1ab163b4516f3)))))
(br 99
(br 121
(br 93
(k 8 13 0x1fed12e48d1ea5c86b17dfe29c9f52a840e29523c8d7ab245694a0957fb448c8ed93ae60a2648e9723ea4c17deab713217d6289844e3a469f4b982bfc9092a89a0a8ca95422272d2cd924703ea8450a94fe1324ab448cae4c91324654a5c92d414adc75fea12f82854a7f59c8c68896a825f56917162d1325ea283274bd3b3252311764bd468a0a5e9931303dab4a7938a7468d12b56eff3e884a4298a5a8cab54a424ed47476a4f0514a23c9f76c657297)
(br 133
(k 8 13 0x15f3b44c44d5ec523ad123227cb74cced0fa0ba3e93ab7a091949dda6f5c859a445b87d4fae42dc9f23d4a8d093acd4a48459c9d726f68c1427d161f47aa272d4984c96ea30b94092f27d4a8b11311ef596a3a93a58a549c2952a518d589c547323b1915e529136891d5cc14de49c82c4c5891639a4af50812946f27d1651c766ea106f28e5a49452a64a093705d57d2e4a7d3b566c90ed48913568295823896e56cb42b4be2c4c94ad05ea2c4a09db190b74e97a0b39fadcfa4652776c157297)
(br 69
(k 8 14 0x5f44c7a94a4754d5cd2c1aaad296325b98a731ea5b91d628b914ea58ca144f93315a47572f75b856adc3b5729f07944d7274af6328307fa3ad103b507338aa42256f78eae56e17b1312aaf294418a5478ed59ae6330510548c91c754a13ef925a3d5094569ab122ad52723a5138a9fe86414d50ad6a8f7244879ee9ca96a78ea96322658aa112153919475ee28aaf3d488a42ff9988cccc2f91989cdc41c8ede20c3d542254b113eb76898a119a29eeaf3fcf556d2ce61d30523290911484519ee538d71956a9487bd50a44cff0fa50c7444d5ec511d7f92314f1952b44f59c884a3a7aa8444e1e8cab4748d64aa26c52324c52f87a9e2a8d0569ce127a92d7f891d35720ff35ab4a7468a53d4ff20ab95b8ad15b0914ea523a8297a76ae63297)
(k 9 16 0x1193145098a688f73ea34326321f51aa7074a34c587a4c2dda25c8f7568af3444b562f5aa868ac456a345cc645897256ade623543f87fafac48292d4751558add421ea7f1195396f0f0a15bcfc8ea5a93a32af74a0c294de264a53e8b14184bcbcaf03c964951423c9c43c9f483b2a9f0f49acc648af20aa7468ae15a6497a1227a9fd6229d1b5f2bc962c4b90ff4cb4491ab42e4af58a856e2849396e2dd721632723a5cadda30514ec9498afa3c6f2bcb7315672b01456e7d5688996ead8b9da2c42272fa8a9452adda21eb2108da0a9b09127588f95bc949398a15b90a96749f56f1d1aa08d68bd56223a7d0de2b68d68825eb71d2b6f93e823506d139bd56e23ad152cb5422842447d93ba446a262363a3fc52c756e2dcb1166a593b460a2267d294a18a7468a15bbd5923242b57a6493e9122e8e8d1127a4acca197a9413f414be12126bd2dc4ba963b5b029d2691126a5378bd3249315a53966a5978d547474af4569cc5ea4456a953f3b8c9ac3555a5e8ed13e47af5723b456b54909d2bd578a58e99dc640af56973331d2474ed5ca4c74962a7a5c9c5c9ea4753b17252d2e322cc999dab90715c94aa7939e61e14b192664ec2f4df2753ba4d1141b09272674510659cee32b9829092f487a32a70969ce86d11fe4b4fe3b4a79385e9ab0929632ad0ed1db05388ed0d13b63aa0c3c53cee32b94b83fd3284ac487abc57b1423c90a554a43dead10ff041a8eaaaf91888a5ea51555164697a82af12f3a55f3b8c8749eeaf87ab44bd3b5288ed2c74ced5e2960a11549dd2af3d48c92f4eeaa23e92a1a62a587a9d1a49c7d22a8d2127a852cee321232524a7a92b4d93acd927b))))
(k 9 16 0xc91730548c6485ccee0a2e49b27e468521e64a471307a9ed92326463b48ec14285f2648a7ae60b1b137235bacc4d98a6888b8c852b444d8734f92f27e97d2d260b72c4e65321a76a4cdeb9828b716eb324c48d6e9b13649cec5292d89a3a990930fa99add7305508a31134cacd930b1d2629362c54216e4dae60a1faa76489748c1392729358ba5fb0522e53b246a8bd4ba462e44e51a4b9aae9829929b8981826ad2e669328ca5a2c9905ca4c4ecfa4ca8e8276a5c76942282c52e458932a12f8ed31458932a1298ed2829098a8d0ea4ca8537232824cd36c985921132e9172930ed51c2c3162e4cc4c1d2b7a0818d1356a9444e76b1458952e458a0d138b87328c531d251a6c62c4c3a682589f28ea0d32a109956972628b9132ad316824c458ae5da2c5a22dc31916a5116b1080cb54d3e4adc74e60f9adc84e931a65421aab71464849098d5aa52f41da71988632f486a664262a341f56e44d4a18b2128ce944ca6c0532a14d823642d52f434972b109923a7d508434bb213a4b1568a6a3a990d2b168add072317a2f4b11fa282999f56ea174899106b126623a833e83e97c234fa8350adda21da9327c9b272a4bf573050a30fa9522f135083dd2d1353b2576ff))
(br 115
(br 89
(br 117
(k 9 15 0x2dc2e96e2dddaa723b0b043dbc9f2f0998ea0a85854d1c4c8c55edbe5e6f1a22659231492c2d7aaf062dbc9e314de16e21d7662cbc21cd1528859f51118a68c74ed4cc7c3e888d0c92ced2a25582465a29fa29cc0fa56d16222663a4b51d4660a42dda0fa3c8bb010ba5392644d331d628969751523296a949795a96c4418a794cc7426ea91c65eed145455da96ac5a22732521246525a0cf488a4a9bcb4495331d04b24e5e46525a9a16ed64a3c5155127e3a475218591d5492f2429f10a2ea9632113505218ea658a4944ae7a14f0590a4b01242c55ea744f52da096214741085a0c850916e3149bacc957a2428c9f4126b790a32a72d60a25b0528224e5e9da0b1925e9d848a8d7b2576ae4849a2344932dc51853b1485b4642998e8752c429e7e8fa4a990754f90b2a51f4388fa1c75588a924b0b4cb462221caf24a9f1254c89fc2d0e2a51f4c562d176890a569982c34435054751153898c75115a911326121dc4ca3c96a7dda22a88caca0a232d26250c741f48b5785ec25414fc8488888a5487a8c94768798e895496222b4a1494b9a0c7d36263111db1523e98c351d54897bb4932a49fa5e9da9492824cbb3da092f4eddab9282888a74f9414bd26c113d3e8a12564a84889a844385da1e769576b26324fc86cb486c844465ab509596bb40a143d6443d2d2157c96161f42b5163ecdc8ca42b90b92f6422e4ad2f65f0904655a5c9765e22c98a1562ed02161b2b58842af64223c8b23a2e6428ca14215427d82a9c4e8bd3cc956ed5)
(br 93
(k 8 13 0x246a17e88729e3ea523a24a99256469f14252825646a14cabc0ed389329f4d88cced1d4bc5893213d3f23849053b41ec7550b2492a56918a1546768ea129957c3424a448b538a629f4d9191e7312322553e5391f27e033b5288c9fb2f12f1f11d798891f47ea56462c4959da7e1210e38ab443aa43890b92a029923292941969414968a84a555ed502ebcd5e1f4b5126754f884a428ccf52d05d79c74fd529593f50958886a3a92c0c4667a1744f9e63af314e84bf5aa10e5793f0b29c5063e42e420bb418ead60a21c4992343cbc43abc496161d48791a7ddab9)
(br 129
(k 8 13 0x13f1d0d58ebf413e918eb14a1a7e0c527c4c54a1c649ce5e2e48705a9328f62c4c89a1a5ca8c848a78e9ce967b0b784829496264e72f8e9190915eb16268b0d11330d3563a354ed2f43f4c509eb73cc75720bda2972c589cac16f2f3d87b03dae61b0f0fa5154a6f119474e69fa384fc6452bf4c5358a29cc4894a9d10964c34b953cec3c931588a313150592952c45e90e244715192558a3cae4349d3549f359269b)
(k 9 16 0x8fb545063eb94d8324d55aa6c2d536b9958909054768210ed55a90521ddab9858bd11f7691f91b54346928683b5ab494dc744d96e7e9e70923a9088598abd3251f1306a97b23276c5256b72581bdaa5e9db1f4d92123b4112d6aad410f398fa3a17b4996bb616b9a5a5c1015ea750d0ed2f63eb9a5854d2c8493b3b1524e91e9b053c75199d936b97984da3c26d1f4b89847c4c8c84f8bd47d2e4a264a5275a23261b1d24a2f63a0a527cbd9cc745ec9521a790547496843d8672ed8f83b57a8f0879ca7eae4651d48482a3290a5a1be3b412d48293b8eb449ca8a96a3aed9fae616a32125c88e9aaf324a4e9ab13458b93cd134d88fc342dc9b4b8b139ae425e3e538733d8a745b567635414f3b6acc5132b2a09da525415660ab995c3c13b394ec2f5364058b4b3589ca74d51ec479aa8b0d5359269b0c910135af5363455262d2e261924951d62d2c29e323e5114758a9d20a1ec9b5eae43d88b8c9524db55e652c1757a529322434518a7e9525d3da9c4c90d64862a029d5e91552daa6b13252d45475e61fab93460a939584c9e68a8f32652a1da6ac952d43d6480a924b8d15491d9c88f3562b131aa2e5e72111dac8a2c641826f5c90d2e5a31d8284bd14868755cc76433f088d14478bd5c9ab139684c9aa5ed1642354a0992bd192354ea44c954c8d1354b94389d2e57aed92876ae424d729bb44689db0d0bda29a26086a982751a29976d25258ed2e16af))))
(br 93
(br 92
(k 9 16 0xb521263182519092145d3f95f1725e519d42f85d57bcc608e2246752164dbce420a27d2d5469f05da19e653828cfb598b94321620686a33cd6a4b47f8ba7d3f66623b0b10b191193e9fb3321a1fe8650853759fa608eb42c5ca0ac24750d9c890a3b432ead527050a38ea5e4951d3fc23a5d2fcbcc60eea307f38cbcea4bc8d9d68595f9595f4be867f2be2e21a2bd2fa29ff39233411faa13060a22e97c0c98ccc435313067f1b4387d48c9888738ad4988e2609e48b8ea42d2a4660aa14fbb44b6420fb2345dfa23e84a32ad22e45e129093b45c878ccf48588fa1e032da085194426e427503ea8dfb1707717e1654936f38e8c12327e95a85a544f851304fa98a8c96a128c91998a1dda23e9b4645d22e28c5d5acb41dd0a5a94f1d042d063250501549395845f47c9f2c2a32c28097485859f4b0a321f440d0e7260bb4b09825248bce542fd82a94538fd21a634b8753cd262bc50e2e79a5ca1a7c3e94a4f89e90b3ebcd2e4f908970fa9089097e869f282809092d6429b3c9090c68bbf43e89f8fc64a8a630d0a1bb65a2be4b0b1e68ba8214d17968b89d61b214a8a70b54b9794854e4853681266405215aa4c5063e141b1a86b596a4247c7e9f6669f829250a78c9f43f47eaa4839991979cc441841bf441506a999921415e71f13f85a070d43b544b6164c5fa4b5052b30d25a82ab2fd8b8fd92941282ad2864ed234dc34fd8492312384a0b432846a91748ce210643c8dfb3113649879438879886d50c941b5364e616123a49e4a138c35dab1)
(k 9 15 0x888eb8285b9cd4a7d15e52bf48b9f288a0a8d09eced4a5788711a7ea947e91aaf99b542f53d95831932829f4bd1053e97aa925e7ca222a36d82a3666ff06321df25e9da254a717cafa327ecc54a1f2a0c7c7694a58ac6388b1439fe122128bbac21c92a651775c444ed1748d2f8484ca2e43cfdd648d5eed868712c4872828c91f808f31e68798a942c67729e5e16e4051a8cd15555287f4d9191fd1f06ba8a332f43c24a0a0244452e6701a28871c612af0ed8c92547c35cbe128687d2647921e822544aa5e7112676a1e62263152128bc35621fc43d64319274b0a1a5c8d318aac0d0e49cbe22eb6a91f25b0b034a64ed58cac8592d4f5318d8a0a66569323e20ca79d88729e3685a8c4f4b1418fd1419ea5eb7319112ab0b3f50f330aac25015b8b3c061616211b5576ce458c247c84697a7121ddb310594c47d43933417ec8dfead03a91a43be4bd326368684c9e5218e87c91a5eccc4dc8c46bcc475424a933469cd0d579212f42664a1cd2153c74469264cc35d612d9da7c2bd2a2829ea3a9953caca087521d6a4750b2431b4ad32931214fa8212a9f26d6a545214043f52a80d0533231262555e264234c9318ea4b5154f532952da222a0db4fb214f8b52644f9ad0e1ec7308d989418a88d8896d1f6426353ccdfec5))
(br 91
(k 9 14 0x109294829fe4744ebb50510abd5386f4dae490825c8eb4642ff4c88d8a1cfd2b578478faaf99ae60a484b922c629729fa5c82abd364150120c76a5a86abc2947120e0b1d1628e9da24a41bb4ea3b452ca93e90ad182852ca67d12247d25a0bb57ab951c2c1e5a2518ad16251b454a097b5516ad1625192f458b1398839db46122124adda4ac758e9e48dac429e76a35c8b931493132a72c4a34dc0c9b881a6caf6290528c90a0a40c8b28e3aa5026e8d39d2e22295378ec25a22bd2b15f0b057cae3a93119485251071d85a8c51a6d72f320a485051259f9fea35e8988f679282809ac4588b26e064993b504a0a967906b45a132f07f7687145ac4c6d55694128c51bb41daa0c6509277253c895a5b0d5881f6826390b54929253ca424d8a0c844fc9546bd0a312bb6a4cfa1cd0d1464e5271b4643ea1a28c731ee8721538432152b14c4e8fa931594793e7399839a731b465db055c89fbcc25e7679b24a0af4318a0a75e6648972757a17aa0c5423e832524a29d25a0c76967922a26499c65256484ec957a132b54963b2f07529e3a4cd256492525a4ed0414e73a19271d4c89d04ecbe668b2a69b5ec858aeb)
(k 9 14 0xb93446897299cec689727b1a28b15a68c546897246d2c4852b23280ab57a0eda1af5720c6494eac927256a4abd62a6c439fe2751d2568ea42ff689212669fa1c23ddb170ed2f871256d53e92d3561a4b4abcad1f055c8474d72121d176288f1fe22d1ebd20a76876d0c76a3d7ab91da8294a5889d434d64751ed1519130ed3aa0a5eae489913254ea44d7ac54dc2c5e9aa266a5a328885d8ea741ec931265d8e82d5024ec95f22728d254458f68788d158a11328e321070b26e42bd13d8c89726d3d90b54908859453dcce33052162430b3d8c52430b4984fc2c2a27142ca96a9ec9592185a4cba4e49b42d471d5cbcc2a495d0d7a2945291a7fc44ed2027f9aabd56885d2c1f543409fe28c8ba328747ce44451d85ad5a225a928979d50513985a331749bb486ac48c921859624f90b4b90d548549d4f325a86c153612f2123223e5a4850b464fa86c14f646476a1a751414be32f30fa86c1526d50f64144152141c2cfa4ac3e9db2d136505064bc8686bd5c818c7b898f32e88f4848b8ea6b0a5a3e2e79975271d102a09138084e9415c9ee42bd22e1768244e3245e3a9088ea3c9d92b258aeb))))
(br 117
(br 91
(br 100
(k 8 13 0x1c4a088f8b88d8491d45d0951cdc399468e8733ec94147259b92d858b557c998ea6c42d154651d07b9f63b1b0fad5a088aa32d57684769246e622da3eaa4918cbb4e24841f5520fb0b48c644f41f4de4cc76824761210a488fe6510ed523a21562859cddaa19b89b2649128c509227f25e2663a859cc1433743e7a27ea310a3e9233d76a171b10e1f4f28f076a1cfe21d52d592acc8ca3a465211328dc74f3132ff0ff4ec998ead446cff51c5cbe263150b598899146ffa8c749ea3b0938884a848ea1290a74a591d4265e90a643ce7a13299bfe429b12247532b323a8aa42475214c91d5a8ff1331d8487f42cada167713a4c90a469ae2ea39b887a5e7307d25e6b4c91d5091d4da040bb4179a16127172663a8f0691e485a5a4e28e0621e47d4d0342cf339a764ac5)
(br 90
(k 8 13 0x127051328283ed6e22bb26e219118192f52487d6ce649b542664a475e620b2b46495a661772d38a031174a6c798b121a43577050fa1f61a56d378cb55d2a11274ad26398444ed869ab3f3fe9628c8f3fe6e414ed2f4d5378f31023ea4c8b2f4d587a9c799da888a5bb61a3b4a59d3117f81e53f4b125a092588c0c4652faf92e0e292cbca787838a341469a8ba3c3594e87a59cc494c2495422850e936aab4465251d21bd33013fc84a3292bce823dc266969794b4dd46ff14e13a35a067a52d370be35cfd467bbce3ac5)
(br 80
(k 9 13 0x4b54a46d043991e13739c5d1a45ca7529331d13736873528489b4a52e65a08f1ce2e53ba63a29c852661a4cc4dd464dce71746c14215253286d194858689f4bce61f4519d424e963dcdb0d41572ed0a093301494ed1011ccfa53c168a4161a29c265333b69280cb5febb26e7f8f77988d28a7fa6f0b11ea28a31cd1a2167356d053256c424e645d0951cdd250a38b94e8d06b8b89bbce4a1eef353a04ada1e242979cc318ff1967ea39ba663ac52661dd2f92a2e4dd1521f2525e1cd0e3cc65da464998e70526624c7392a2f2d22e24c73829f41bcff14d9086fa4c16661f64a8bc348c831995624b5eeed5c8388ff2bc8f5ca6e4652f21a39c14df330498e7274ce0a1ce3aa714b8ca5b17749054743e8ff3720a414fab909d1f48796b3793e8582a9c3f93b1d4f21523f86f39cbd0f251159792d215621374be631514f191593f83acbce72543bb566d5)
(k 9 15 0x15b4dcc126c6aa9c4461a40c93071a59cdaaad0fa489014de8a51537798f314674a97171473729e3ac518a3cd1e5982b4c52fa034515a62bfc2cd6256b547fa16b9a0879ab47f848bfd46c50bd51926b98b858ae5da14562a34f318b1d444ed22e4d8769c4a9598ed26c8ba5f095690b1263b5672f45d72d58ca5c49509568a69cc935c8e94647d1264bae50915a4ec9566504a7282464e9505253cace3a166568a774d4c4956616725568e953b562229d21494568a7748e9629212c5361254857b4102ea9cf31d2c5662828eba4e7371215e96248424c50e428b5e9e682b979897a5a714648d84451938acc1cd0e8d0ee796aab47b8b358886b0430526399033cd1e45687413cae5db0f03eaf51a29c53b54428b1329ab0d17b01598933cc9b81cd52d537ccc15b8ea1f2d0be80cae821be669b01bd6254b5682b30a56091d49d7a2831d12699b551a24e8eacc8ebcd3337a9dd24b50d3b4a48b39085190a7d10b430ba42acca5a4ee9a0af44cd3e4cd36d50879957a17a9328c29bcc2eaccfa28c2fa4e2e0f3a09f4b376a5c14c9fa6e66798a7434e9518853b43a89d3c89d2f48da4e95cf50a144fb41599bd7305))))
(br 93
(k 9 14 0x931e68f1274fd0b47a1c79a1a3b4b516ae96a8f33b45a9db055ca7c21c9f7983a65ab51730549bfc769aa23c4788cae53eed3fd421aa45c50bb5729f04f962b976a3c4f9fea782821daa7fa9c3988cbb572136e923282ae5aa9f222444ff58889a4daa2e5da8f5a8ff282629667f8c58ba3d935f045d72b12651e0fae922e3e8c176ae53e3fc9f26d4e23ced1114794ed54151a10249a3c45d1e4fc144091a2c49f5cbcc172869ed5e1670d18238ae53eed07b4788d538b90b929e4f054fbfd42344c526c8b8877fa9c8b917346221c495345fe172ff6aa3c6897253838bfd3608738b55663cd0d1dab916624d72d507b4992d4752779bfc8e9f5a88bbd485a2ec515e2542d5094965e4bdda714fb54133214250eff64d2c8c88cc14ed0af76c34415520ed9fa9e32d5438c915e3251e8d11e64a0aa90a76ac662e3b458c3482962b90c29291976a2ed51179985cac32d465059f85acb42e52676c15622333316a4c8b55c95b2d6a9253d5928f8588bac4ed1aa588e94c874a94bd5382f60286c9d2d10d68c5d0eb512b45d21163275c92b47458c9dd305325fe8312d464ed6884d8d12fbcdd2628ed324649db0b20659a2e1672d4c8b364bcd1e4b505232ed868f3163052be578389f4b397850cbd4a1c44be1693c156242d191e7274fbb572262891da4c9055ac3421ce31912d465da9525e42cf32d479c5e5a42d3b10e52c5c598a5799272f8cab449831a3341424b59792d2d452c65e685ba43b5179690b4ec3194a4fc5c599e6204ed319272f8c83ed051782ae5aa4ad1708bcb5055c82e64f2b45d061052c64f2b2fa4c3b4c64f88d3162ea30d13193e8bbcdfe97)
(br 89
(br 100
(k 8 14 0x1622a51997bb4768fef312e57c2c3f9254144aa4aed1592650537c2d3f1b20a7687b9c63a929053b49f212928a9465da3b525b0a4e5e07d4189192d04a085492238c65da4661292cbcb10d24ae5e589251ef19a0cdde618b2d2a31d0c14465a5463ab523b41048c1454522758cbb47989526f2f4cc96168f099389253b5521fca91c52642497c65311522569b25505e61db1907da5c96162d44f51d5a93176a244bd052333d5a9f4768ed3ea84a689da5f1976a552e2648e8baa91265494b19113769e64947d3b50ea15788c851484a18ea0a7d22a8cbb41f6328316a4661227a22a8798d1c98a2a52e332f769c4465da9524e4c9424492f2653b3e9114ac953ed5)
(k 9 14 0x3f93ed106f748a786c1482a3a23ad15888ead45a91d4c90f5888ead54ad14784c962464b552b453a2c48ca9572f31e6434b98285ca4c20a755ca7d420714fa6c10f4b86c2d6a25af31377993b4994b4fc648ea5a5492f25e9f8ca5c4f90da895210f378587325e9327e32a168bb43b5723b43b47bd052e494a0a12e93153a4844fc9462d0572f38784ebcc4fa2274a030b5a83e9da5aa7c265d26501c64e9f42e0212e4fd0d0b13e53c9dd29d1261c53e05d85a4e9327c2164e6fa090b1c5dab982af41f5094b8495093fc3ca0c653e1194bcbc96a329f7688cbb6160ed388ed54c3c4944f8932ed067a25ddb197988ca4c4f92741828b901e4fa7f4f92525e4f0f14e49c3cae683055e89da4c53a7c769197989f3cc3c1271924e8c9bd4f0510e3cc93539052832d43420e829294f1d4f89f21ddaa160887a3f272a48c95238cbc5c94e14f0f2bc25d732f8c9363b50554a4c2e60a07597a0ab98c94b4d9054bced125a5c4443d1ce29f14193a120e33d8ea4a14b3d3b4a093e49d2f49b0632f304652543d2c499328f60874af48788c2d6ad5))
(k 9 16 0x11143452c9bce5071d85ac408349c65da143152a448497c65e69706322a90c15fe859194149779a6c3e87d3b54211e4dd2d6a14190bcd2e7b05d1526f2329f8b8495530f41490c65e6455210ff2d115a1c15fe24b3716a8a92f2d07d90c1422f0d226ed40c6616830a98796a42e0a3cd3b11f2f21b058ca4daab909326c4d88385d056a474a0c2e0a1e649b563216a10d354d6b5498a5354769aab51da74c15070b17227c3ea4dab190ff16a9327e0a9b1da4148ea82ff3cdd28da585abfc7f972f311a5cbb410b4192a46ac447a95d25cc1672c13147f8b525c8d3fc8e83fe731d82aa420a87a744852ed579a1612f2d415fe9b748ff136d5090bcd116ac3d5a0a0c5525485e70f083858485e685a0e8645dd3055c88b9fe9762af48b88321679a6d0225a92bcd17125799328bc2d1e44d531251c6a6931133d94649c2c4789d08d9c93a47cdd4717125a59254ebcca0a2a1c61290bfd8ac9))))
(br 121
(br 93
(br 75
(k 8 14 0x2f9f43e92a425362f4a553ba4324b793a263b5094c5364255e05d96ac496adc9894145e5ac97a8f502e97e5a5787696b2d4dac444626579112c4814daf4568f52f84456ae938ade8a8f2828b92d1f5d245d4e688ad0d2414fad1468298d6950689da5f5692a5398c4251d3d54212a7d17da29f938b504f9acfa504ed2fa84474be475053eb441c4d6344ed504bead5b89da469698c9d95791a2c84874c851d5acfd36ff14e09f21d6b19389094a9210af3fe424c4579ff5584c8c7c8ff9091798cb4294a22bca5308af38c655a15e3e937411217fad490a4ea712f8c89b91c25d2d50a0b564223c1753e715063a3546a9da3b4c727109589096aa6e46344ed0a58e9da9b141484fa5063a76c2e0a1030513eed27a28d0b8e89f76a94243455688fcec499034145e7a282798e8b323d3176b5632b9)
(k 9 15 0x1fed114e3b53e31ae46294e44443add1e295aa14eff82a343d65a46876a7d722dc4b4a635a7dfea115e17a46b16121747d1623dcb496a35ea2bdaa29c538a743b15fec915e255132b4d147843a42af6a83fe82e90b72428ea264852a8d7fb444781763ad14f9dab98283d65ab11ea8d3b42c51e294308ce3ca0aed4fae44745793e95a5a262b71d23ad12e60aff50874b54828519f4798e91d465215292776ae490a5aa588722c9b5b9274752d484629734b4fbfc126b98e82ddeb41929051da7f8ed43d064e3fcf527f139682e63b391ea89c947a8b1446272d49ebe444c51f51d14d92a4e50438c44fa45d114952739c248e892d1d62163255bbd41d63a24daab90f5968b9938d13d4b98ebfe968f5a884acc1f64a96bd4d52264d93d2631362bfd92471a22b40fa3892a734fb44388af4aa26c5468c52b45f26c6898a4d87d315029f5a8711ec535a276845c74829f4ed5083b4e26297c38a6d6a9f5c8b507d5aacc2425f26d6ab912146abdaa0c72731462a7c6295a50adc1525b84c9f44d1c4954fa35a2242b756868c9c8b9491fd3eb750864c258a6b141968b58e8e9828b9314e98482e6a33390a6dff23))
(k 9 15 0x42c8ca0a8b2bc3792e9b0d1418831d8d625c68a0e172727a116c534696465d30924a11b4112e45ac65a52d92f50b329c82a468792e9b749921928c9bc14b7cc96124645ad2c45c8c7b9170f8edbd8a9d0918c83ca427bc655a11e8b2bc20d5f0511147ad45288357936977488c8978e9f4f5073829213d56aa72cd8215f4b29c56d467bc8c57946458e614e92d04f91ef1d3783ca6e4613ea324a53a2c45abe96b56291f0e72b0a5519232563dd3e833987f2969f23d2e6b11a3ea3a12320e667ba7ce64651d47a2da34510b93a0610b47ba4ad3452e32435a84ad085c9d3ee90286bf279584fc9e16d1398c9256859fc42d2243a5d6618af51eb4b2073b050cfe3a1431d495eb0b5188f09f4f02d51f6f84ccc3a63208f74ad612495eb0308f29dd2162f5244a5688e96288329d09162f5474c539846b44c543c3d1628c485ea5aa1223ac542d473f079428e64152115d2f0f1254654658c0d37370e615a8357882a0c7f0c9509114855a1210fb1d9fc15a29714b5098aa33593326691abc8496a974d8107335eba43a52146ab4444a0a9b2122290c1666d145bfc52ca5a8cf78e8a33ddda2bc4ed0b9989f2be96a35e89b16f8e9ee505628b1263b51d1cd36282bd3b48aa434d143b7850d02a72de93a5c7516798785ec251d0b38e8ed4d8a0c847bc75170f11727a516164d8793dd17415e885d2ca33de3a26259d2cf776c652e1ee3dca5204f25889b42d3f51c74ed5084bc7cb11a31d0a5a6683578b14752e474e72b1ee43d4e2f66676a6c1763a4e8bd998a325c1755e51a0cfa47d1949dda5048ca42f72328ea42a368c2c60a5691823c6f8593f338c87d90818c6fa098268d2c5bca660c3c3c8def78ea2e0ab9))
(k 0 0 0x0)))))))
(br 89
(br 115
(br 128
(br 106
(k 9 14 0x10324a49482cad5f0b05b93f258185a9769f9185ba5c4faecd38f8b72d4a787885a8c2b4fd8faec8aa33030b7a0c3d4a10595a425664b0b0751367d519254ac8d5f3b09b8f8b5504255730f9584ac3ca523e9b91cc4858ab09595b1c4caee825a92b087caeba43d239e9f4255a627d772520a224accae1a2ad5f4167ab55c84ac8d0b0d61f4991bd2b2b57c9c16f3b8f85b9599ac952716f2f8183cd649dc7c9b8cf4fe6b190e64383ccd69627443cf2adacc94399355ec8616233570e657cbc4da7610b34eb2a0ab49b4c92f679e45a93a25c3e95a44a7caf9d97a2f444ab59e2249b4ca8c9d8791fb414ca5647091a60d2bd4d863c342be1631d3669ce4858829bda64e63e0af9cc2e4e272d30faaf26e475d4c845632af43c21572d353821c6f26e3e42d9f4b09b9cabc6795e47c9912b3a86f3eabe72d314b5766a69c3c1d48f21c569ed5e26485a222b49d9aa3da72726a0f7359383790e7197c0d6a15e31cafa1c8c8784d90ed3679234655f3b24e8ccbc2257a1e4b556cd61313)
(br 136
(k 9 15 0x9f93fa1a6f0b19e0cf2ae4aad348c53a8755a8c752cc440d2b1d42b6168718ecf0a6ab9290b1053d8d6859dc33cc785885b1cd3a5a5e7bab52b4c863a6f23112568faada964ac2c4ca0b2b5785d92b63a64b51525bb454b27047c14ab1594c94a4e8fd4ab1e1e52c26cc7aca644cb3e4610d4ccbd0f156a2a1acf81b0c978998f88730ca50d39687da0a869912d87a5e1869134c7bd0e4e1e49526461c1657530d393a5e34c69ab63f4547892ab49fc2c1e55a304d14f8ad50d1f271439696712b4356c3d5647d2b0b782c9c93a5e8f90595b0c9a94649dee2665e49d2f47e8ad14e896c2ca196e34cb710ad14f882b4d1f270954c88f82cac689860d339515331f86bac515a261862c0d2786899638c31a23dd870d132c78f8d130c991863a81f46d96b45330d1862573949c388da3acb532c7578628ba52a9c1d58a69ad46398a49c56ce485cb5a69909b6391fa58ab4ae4e26e06c347856c0cf716a4b532d30c32d5ee69aac3da060f7277b8b569c342b52d4c92d29452d0ead68b1d9f13)
(k 9 16 0x48d1f51442eb223ea1d2cf74bd23271434ae1e8fb0c8f81a65d47ab4175a29d02eab51e8713aa33de4a43d2d0baad2765eeb031d5b237e8fd97c240fa9d909239e87bcb487cf6822ac4266aa0b1d5a16f231a30b13a6895b3518e47dee48c75a771f51d067218ead28233c84a82c756c64688873ad3b09d68a6682a90eba092d3aa7631c63d0532b79790b48c48e1261cd448c4da5655c3d8642c439094cc8d8f417ea94758cf2bcd6216c13f50e2130311f4cbae5e49ceb7b90b0de97bad461099bc0c619ef2b08fa4aa384c2c96a720d3399a881cac8c98a8b97c4d1e44c939d684adc48e320e327464b79e8eb9acbc2464e245d61ef0fac8a384c94938f7618a384bf53a42c426063ad0985a7c7b83de6ac189a3c568c32e8f721e4a7ec3d5640c85a1cf723e4654e2271997869a324dc8d0313e57c2e4aa31194288fa8cf725675cbe828484ecbc6b10af725ea392adc4ed4e27497a45864bd1984bf572bd055cec97bac27c8f92c9e2a4ac1215bbacc34e8ad2555630d8f4313a63cbe1e4ad3b49c49c9795b0c5e8c130d1e4953aeb8f83eb3cbd1154f5332f17a2f4ab9eb049c899ae931157355aab626f924e24e8f57847ad49975896ad57247c4bc3d276185cc3cc31a24c9872712d8789993bad6e08f5bbac2568f75c9c4ad5e4fe767588691e5295e9993c2c2e4c7578cf51c4e7214a43d6e2a425c737bade8b2b1352a4d18789993c4c276c25a90f4668223c90a7493b041bcfa4ad3ab761bae5f05)))
(br 134
(br 126
(k 7 11 0x4c4914244e9522dd22c30c348a640eb2384881cbd0b0958498630d7323ac861cb434e120a3ac8a75bb4d727994ac494a5e7ba4a4c851a5e42dee9121691a855e24697a44b16188fcec51942071a29d5632384b2458891a855e4ec2de473112f4a49da52b195a9d7247c26d632384b5448e9e4bcf71ee0cb5962a664e48c42d2b4cc9d5e12f2beb68f99f23099a7c0d8711)
(br 130
(k 8 14 0x1d61374ca863a5cc2c1bd622859f1322644d622bc49b0c4751368aa489c9d332f1d642d0327ea7abf2b5c857d632b6182660616cab93a4424f293a893ca52142ae412e47c3dd6c3a1899345271da122a769881ca4489d44ee528568ae44ae06c397adc5a85ac74eba890b3ac38ad4959a634d2b5a94eb9908485395c93918e4b95f3f8e8b92be4f0b0b55cc0c2bcc749e731316eeb509133acb958b5405bcfe562dc8f9bc0d8616e2f93e30d1f2714e578a75b92747cadd640ceb18e75a069b19e68aa497b4c4c8d35a8cf2648f15e7b6189968c9e2711)
(br 123
(k 8 15 0x4c99f2b1330b19e1368596313689da075689dab930ceb5bca46797221cb9688af64875c2dda1621f5326798628da264c4c68bac53d2b5bae652216cf32453e16b78ece4679131d633e26a11d655875b44872aeb30b7680f313a383d91f1340d2676a6c2e56253d270b12b5c98675ade521724c8c5195225ad4489cc431d325ba863b2524e30d2794a3a2dc990a7ca56eb9132af95cbc2acc98e91d4d91949d2f4dd86495370f648c9c9386799339a7a7e19263a644db3e6f1d8590b13285d0c296c30d699a19365195d545395154b3dc7c21635937434c8c951853929496bf4b26cf6af09b4c8a9129a7c2d9210e4da658a8f24e131a39ed524dc21d474f85842952651ed36cf89816b434cc7ca1a7e17c9f23e4e286998984cce5458fb45d711)
(k 9 16 0x519325bca48fc74a1a26137478fb545b91f0afa186795f3b69c4c4c44cc84b14d8a3136c72bc254eabba1c8daa43c39b1cbb050b3e47192dc21542649625b823e26cf2c55a254b16ab4e5e24b150b93ad1d6a8eb88cfcac8346863469f1d0d175c7d4658ce434e2607564a8c1d542d503f28e9e0ca509f489296731ee86995782f8ef3f47dd72185bb4226d1426522632b19f29768d14a4c928c94ac56e276b73242c656ed0ed388a344da21a261994c958ca426c4dd3c67c4d471d9c8b716f2342c2de7685b241bd366996e918eb85bb44ca1613751262122ab33c9957ea28f898c92a268a64cf51c74a19615b90f57d1e34487adc3466ea1a3eb233d4619f5f8989b50c4da8c4da3c4d986b758ca64a18668adc30d2249c32c4da2991461d56e272d14cc7430c9128443a52d1549a630d6eed04ad865a62649e13614c895ac2915bb2430d526989107568ae432656c35bac65e12f16b29899292532f848b923b3da89c419f3b10f2f899d62469cad44dc944be92ed5c8794bc67a8c878de67c4e3aa1097b4c9b8992b4a5d625ed32dc94a4a9b8483cc24ed5cac5aa0b7759864388713e954dd647695f14f3f1474f8e93f618d111f2b75d2c93847b452b7588f61ac42663a09749d32a906b4cb14b761cbca1899314699f4c31a687978c314b61936c547855a5693aa4d367c4e2303))))
(br 104
(br 130
(k 8 13 0x42c5297249d1f0305ca8e171f13f9490f5591d49d1e0ea9125c855ccac81a4e1272b5790347c579565bcad722bd0f6190f2be26c109db4e3e2bc40d1e63b0c4c91e63c741ef6d1524892eed4f51d5bae65625299182b9085528936083eb4d32c789cbc4de061b436a947d16e54d65279592d1624cd1467aacc789c444fcc725303619215c8ab31c8f27ab993855cfd271495ca530304bcfd6e93b1e3a28af714595a6f030cf9b849c7573278c8c347493a3c87a4e4fe7a25ca4c3d278eae63e25c55c9c175521373d5c8a949d570f21e968529332d93b1e26f3)
(k 9 16 0x49447e422949ca8e3292cec265471d146173394463e264a326e8792bac8f89d2e55f1324a5689d42c97c4ca2a531f88c2428cc744d2711f27d3aeb90889b1c89bac5489d4c91952a8e3a274266531f162948a59ac4c2b45c96f899754b1918248c6f4c85594a31cab4cc4c9e2e4a0abb251a442d1363a64f214b2f47c244c7274b9a5875a665f251194e956528c54c953132ec761e27449c349e4a392c7449cd6438855192713a56cd626a5093cf50a4a55a1942149d87a4f5992ac61209fb0e5630d1d8fa5c85a3ea3085cdd4a4fccf61b1c639094c6530f2569ba4b2709493b0f49e4a23e56275290b14ed163eeb0992958e28aeb8f80ca3ca1e96c767c4e22f31197982dd7329958265db254a5d604dde6a575c64132eb76c961625ab1079ab58e3cc79c653b35069799823ce332914b94982172264679ed3b4b1324ea164aed8982768b191373103dab29d6185693b594dc9423d369393731c8fa7586f342ca28ad12985a4e99127a2a764a4d5252bb2915a0e2994ed163eeb132548a93e90b26d5a1330b1328b1625692742d324b55329329374a4f347c4c8a5518f6af2721ee96cf23e24e9914aa32967b578a59ec9b67d153a2bc2be6a62d2c22d2d4c99f0b26d8f1388bdc25eed163298a87d157314dd298882668a7903cd25322d6525ccbe3a454ed1434bddb2913260c749ca8a2752997821e8aa967c462622651c749c8a379a945299e14b457b85153acf89c463213a4c682b115a4253b290ab13675a3d5a10b4cbacc32164dc253b11093122ab3488f13b2f183133a8899469ed1411e79488c52dd862dc6f39936a890f1bc8f1aca3a0dbc34cb732ca5331d11da89727582c51eb9858b930d6e226916986f43c519628f4dbb64b03))
(k 9 15 0xf72627bc747baf4b109b81bb49096208575c25030f74147bc654f390857b88f81c957aa30932ac8cc0e3a24e24e7ab526a93a32c382881cd50b76b047584d912bd14657bb61228434e7287a9c4f54249d82b54260a21c8cc3c3e96a4a5da8f81b54829058c9050de43e0ac329426d86b14e8b114f8cb54285d6938c187c167a28c3a9216aabcc70c123d2652bdc49a32549370f8e90f06f4d98653c8428c853290b3cc2475a1e93c149395e23dee2149125e1f195ebcc1831d172bd32487192950506b693325d72f87a223251117b3d818618eb114f42dcc39488729cc38885397331246915e8c34749164cbdfa24a495374fbcc48adc30e6e5589f0fab730d727510a9084597cc32065064f251fa5bae522bd075a3de6256917eb2440d2398879c94ab9390342cf32ae3a13af321eab61c45ee13d9491d5cc3c4d92722279c3d8611f1575be494a224d972132c14c52f8e8a5a5c4a6570f61bf45e9924c479c749abae1e3cc274f6c324a475457989d61a6e22f78f855c74bd0dead097d463a99044aae3a47532c11299792926cab30c8e9369947c4411e996081a45147aac47a6447af64a29e8f30c4e98e8f8859174f2b49b47a64ab88bdc18f214c89283caad6b315689ca8a8f11e638c74c88f55c745591f1f5329d1254c956ad8887d2ac8e86523cc73ea64948b555ab582f9087b04c99498e0879ee8f48af423e6248b26320bb0f10f98982ab30c7b95ebd1298788f7b8932458e998e887264a723a475354eb0c548f743d1663cc4639564747d4cb05f210e4e956264ab47bdc938b530d3a4b44b69f4b1872794abc23d32c788bce26c5))))
(br 123
(br 97
(br 85
(k 9 14 0x3f44d53ef3053c750a262858788ea153f1124a43c9ba5a92c2ca63d83b98242a7c2692acf0914f87f60832c75051528cbb467c450b3720a76a2226d3e370d0304ff4f8d8fd46c92b0616163250fe8789ac1131304b1b3bf646f520a43e2226f0519e2666f118d867a640fe915eb04fd91c044643fcde223cd1d054b3e6e0a99bc74bd4b69f118d80f29f53e4b410bd4fd3e67c649484454b4f8e833c4492d642e8eb1d4f90d16252c759f378584967e7f22210ac51d63a214895e91d7ea7c859fa4644abf5015293d4b4fd08b1d49a92c7552cf91ba43a6168e9da4b429442b14ce3dc66224b5e62d6c51da889f31b222f31da86a02c12528894f8eba5230ed4fdfa79854c45d32d3f829c7f609db252be7c8c176c6c0cb5f8e83dcf646fd24a8ca528e864cc58af387852d193dc444c91142c6c7a8993287b4abf4429354451d5486752ba59f13)
(br 100
(k 7 11 0xfd11979cdc58622444a78984fcb4fd8cc6c6382c49985adc53d4985bf6522144750ab10a714e998eb0636f51371ee226096e0949774cd0e9653d1615f4b3dc46262dc24489af9214cc744bd1f53e969b913110a94c895225821f44c922655bc163612a94b0454897a534f48adc4b9069b8af27c4fcbea7adc60a2294cbe9625f4b0ef3763a66170d)
(br 90
(k 8 13 0x17a112af4ec04a5c3488a267a8713145e8bd40d274f854cb53d67c6e0242d1d20a8ec6c80cbc0ee69254712794b3d89709e4592e42d5f4b2b28ecdccb1186a647692e3e51911347e364653b1162bcc5e91d7a92947505089348654cc44ed869053b572c12828c832cd5298985c94a7aca44963629652bd09994c361627c2be8642e9e8d92d2f66e5705d96844d374c92e57d157a6505a46453d2f5793f4b27e9b34c3622e9)
(k 9 16 0x9f1729b0e629cb78d8968fb1b63a643f5731919e23e97a64c12dce609d4fbac96a7b1b93c045c98e3f4689ea9923eb71eb0b1ea5bbace626f0b0e6b1bac10cbe278cf1b21621c5f13e36fd119859d658e37211d6898993f5056888dc750b7adbc2dca991dafa9e361a27ac6ce63d58e2f5055ce050a3f4b71fb133cc639728989d2e5e69b0c77ac2eba1ea80a641eda29d0d1798529331b4d84eb44f53d8930c13494a4c8f69b27b1c4c9d623b1b4bd263d5133da9c4454e2e43eb05360fb013d532870b9275a29f23216288c95a2b7a5c3c7e9113f4b7919e633c2e4c791d0c3b61a3f53a639ec7aadc0a92829d76c95a2f3a58a1b05110ed68bcdd60e7594a4b92749aa4a4b572f585852c74ed15e2759f111da14ae96794b0a567a2eae13ac73d96f2309f43d1f88bac749822a4a54a56f0b09d9a92931c9d8889ba742534b3ae1e85ae5da42c68ae54af38c84fbcd0b1d7012224fd4f5bc360a832262ef1123e3a6523f57323a184e8fd5cc8e5e3a42b93a5cc65e60b1a4ca50d1ea9d10d465da82ae56e44c749322664679abc48d437e96e274b979c3c0e99b9947a9a29d2e64679cbd160870ce7591bf489a862e646c122691ba4274b991adc4e9d21da34c3d72f34d8869118ca7c88a0a1e688a7476ae6332f1e688c7c4156e252d18889d2e5e70f758b90b762c644752d58850e83234b532162fd0b12e67e264b1a1a9eb794bd4a1a529b91d2f57227e7526ebd8cba45b9294c832a66220b7a7ca6321c44be8625265a7adc4a4cac182c361697))))
(br 103
(k 9 14 0xf30f4144de4a76a863a24b1d9593785a6c4445096a4cb2616af0f9294b5988a12469908f52ad64f01091a1e57632a59890b1432b052c6c2966f0b55d3e3a054a4432936b18eaac2c63aa192842d0620c26d6242e232555887a6ca550c7532e9056947199182c6369bc44a12324456a2231941a966229485a8423d4ab513723c8340447cad4a46cfd48c164ed10b12455626cb13e542222c93e8790a97495a152e95284465b1b4daac91a167c90b24a9b8ea8485a22c94c8a1850a6e370f325da04ebb4f624c48bb41f62252dda9d10b4ea96328315a42d4a42c51a4b235887b28f253cca3aa71b76a85a24947ca3b1b07b938559ee328587b548862966a46c579ec8fa5c4424c9d8894af35ac4c818b532626233031d27e8b12d455a864b138e85aca4929a2136b15096a9d1014c96a12250c74b192aae461a28314f458496464965ab14caac929255893252a8452ad45b93222c997eb2616f5)
(k 9 14 0x23a793243264e505720fa41ae4ab8ec648591d8c8495371d24ab987ba4948a18d905106a59383b64b0f14a42c9776c649393f53e5625e3f055cb447a9f229480be4b90731329b929731d5b8e915d23aaea15171379891adc748b189a32f34184ad72b740421658906b75cb460a1133d50f0b3e48d8a79331b23a4ccacd182892bd616b70872bc85972b129626f350846d0b3a63a7a86129d234b6267f1f27984dc34e98ea26495eb0f5584ad6f1d08ea655f0b44c53e3689a16f564b1c5a9e64156210f4153e10f37416170d768429330d14e92c3c7c84cc360a43ddaa15b88e9d5113e486a648290593a325b8f32030536a9c3e5361d5058c93f27c8f8589f23e4eb51052530f2173786bb55611f254748ec3c43c26e5d3fc4e3a2270f7caac4961613a5392e4cc3c4e932ab8e90f7cadd8a21aa112624b0f4653e27c43c64868872664aa185bb476962494b58584953eb5888276229f13e4794241a9632172ed2364ea22948651528f2764a99142888b59488f2849aa52838ca9425e5ab187bcda221e5a8f3314ad55c4c9696a4dd210851e683258781e64b0f03bd2d3757ad61643c4fad496c4c5a90f55c9622e916a2831b43d562d493a1eab888b7236b5236ab82c057a1e713047aae16505e7190ab8992d46c47a368ea648daac266872985bd592eb)))
(br 117
(br 135
(br 91
(k 8 14 0x25f1d324506b6929723e6423e50e08f64d24a72e562f505055a992f65e2f64204eb0cf33d187210ba3ccbdf225e79888a1a235d2869b91b0f229c6f2eae657410535724e9e44e9be56c382c042c458c75aa4a450c84426561c6428eac5da2c55d3b45894ed5037d3656a1b0e0b0d2525589d2b5096980fe3cd0e824fc53d0e3aab24b2924292a52b92ca266825887f0baa78ecdde64bd1d264a1a561fc8b4ae6f411624de8294858879a0cf63aa725709829292028cd042e65e90d0c9491e2ac5e9724e9e687250ca84a5228465928a0c76324655b378584f52b82d05250daa70734e89d8c95a95c25aae9)
(k 9 16 0x6ab0c2e4d52e8d54a8bd355d2324c31868f1e6b93562a670d5799dc649da828e92665232474a263ce3f290ed85cdd1e3b61a6aa1c3565e23aa0c648ccec6a8d569cbc8ca024be4b0bab90b1aa8691c8da1a77a38ab9aa88a5e74ad5253464e42c859dc8d9721928517a6a9e486c1442484aacb55e8856aba4ef47192354ee1aa79c94869ea99344861923ca0a74a5e689e6773fc9e8642d053b4c916a3b8c321679b464e9d286928b530e223e449d8292c2c93bcdea24b0b24aed24a80c448ca4a93bcda2414f31a31174aac748771ea68c9de6b91e634d1984b56ce2168f3cc216366a99c7991b42c68bccf27716a64a1a6aa1e3e9f1a21a29d808c37a821cab62be4ed568ab30c4a58640556d188850d56157430ff2f8292f50d3785af5d205d58a744a89a89b244c5135587f42e6ee91622c65247874a644dd13b293eb14e85696254d1c569fd56d1162212e95eae5e6414ed30c4a6165c8b9a090b3cd6a28f434649bc2e12e96aa5c7c9aa2c47abe4d58d8ed236bd21a8cb55263a411ea1c9dd286c14f91a2ed050e4f0574a32d54f834e0286844cecd374c14869a28cbb462be41fcd386882b4dd28cb55563b47a8f57c9da82c6c3d5f2769434060ac112b466a62648768c444ad4382b55862ac9aa8e0e35f9ea4c8c8af9e9bcb1162089559fc4f973275e9272a48906f3f8e33d465aae91724755651d86f50f55591d3a4499e57a282f54cb1417437a645587f37a963a13a5d132791da876191d2748cbb53e0bb3d3b51d58b45e6a7))
(k 8 15 0x1928f7c9aa464d32e50d3553e17ab51374c9aa4bca35eb4c518997ab243b4c94c9aa6f0d38692e9f0d17697a6aa1e16304d52226aa5c4aa5e435826a8951da88a1d1eb51eac9618b51137ab2488c65e63e4d523269a7c88b0c5aa32f353c7c40dd2050b4e2af90c934caba08e992c2dea42d1186874d04bd142504795589f23da6f901d53a56b4dd311808711824f8b91b465588b9172b12a4afa85aaa71725493a1c495ae52ec310b9b88ea74509b423b1969a448e89da09e54e0eaa92945c92e916193743532e928207f959f450656a70fa5293ac3af8478de774ad3301828928d3848c322c4e8ca990de4ca2b3711d61a133d0da4ec64aea2284cae0ae90b98591d8c9421734124b2924a991524c9421432585a12f969894c0d092764b532266530b64bd4889421bd4114a1bcfa4653d4ad3ac382c065eb7))
(br 121
(br 99
(k 9 16 0xab0913060a43c53d198ea854a1fb051fb0f58891224ad1f2ab62c4c474ab8581fd3aab2962248e121230916e85a945894a12f3f5bae42de964fd4f4293f4bb0c8e8a5968b9498a1264a533cfb27828488fd42d86ab0b7a64f25c85d13a42d3279618ed2650e1da55b0cb958c3e4a18625efd43d72ed07d5c92221d430510a4750550882d3d0f55a963242c889fa1763a7f26a7e8a58ea844bdfa529625599f230ad888888df3f12f2f33d324446d194c3588858feab52cb4678ab52c642ae3a1fac34a40de4b9f5fa62c75322ad4a49cfd58c3c26493a443f89993a965a4fd0b4663a264b110f4fd2f4cb0cb97e8a10fe5090aa513f30d2f545fa85a64fb0589b4430e4e30d2e27f1330d5616e4c96216f1d55cdc2865e2acb1162873f99f230af275ab198484ec4c2665e2449961cd423ab9132c395adc8ea768d82ed3268cb49d8989924484ae44cc5657270914ec660a414b13541e4972229924eb13555b0922282892a74ad24f2d4c962464c526eada9eb78ea4450850c9d32285aaaf14f8e92721245add62b987ba453e969087f588284b193c544aa4a2c45249517562c34b9570b0ab2863a4bd1d2ad4a12ec3345631396829e5e4bd138e91d55a963225b271253ec2411592cbcc396c4c494fa12f49d2b411623052ac325f2596c2c85a3642d3589913212b193821c8f25cea42ac4a0aa2538b2c653912f5189a865efd64830cf250b3cb724274a26ab11334556690ba53d0e49ca4c2cc53c833d5b3589be4489a29088522ca7a1c955084a91949cfd53cc5213ca949d8f6558346932d474689421751d3cc9616215254b429d4a1e5273129e494ba49d05fa1d4a1296ad8d122e76835bac492931369253e92f2c461c4e5a304a124ab17eb261ef5)
(br 103
(k 8 15 0xa540d271325494a18646d2989a64ca30c3dc4cb1131588c38892740e3a794ec3c549275292b23a1172b529bc93a0d1e2a4cb0520a859628e889bb4b14e8ed07b89c1476a444c9da828b758a6c4590544cfea58da844164e89894c4d0e2248b14e93a7420693c16568f52ad484884a94c3a5a4e23b370a59bc25421a284a3b3725697abca3aec2dd3a6aa6e619a33f03a94309a394e11d52b4442d0b0930e6f1b09d898d59b84a90b46c5b9b9067f2bd8607f489948f6894f27828b123a89a6416c8b48cdc215362169126cca475531b0264f220c79529375d2790a5487b42e4e9d121125aca855e5290b49d1984b561ee9089a3ebb0b15dc9d9224ea5127909a2b50849ec3f6972f25a1dcb7a5c2d224f52d3f562c994893a16b51462be969389528e07192164596e53c3d3af5)
(k 9 15 0x46c315930325c356321f2a0bd592828b94baec2448f648b532444972bb89889b25ea1ab1922285ad442d1e6a86f28577057484456a64b1414b192d5864a592f58fabc2334b46e8e8f83dc6cab5384391b53c6453c4d8a09b9e53a5cc2c216799bc6c3faac214a90fd429e6360794899c58a267f55a9c51d164d91355a5da212f8ea429aa5c51c2c521a492b4344d2e51d4b53aac5382eac52eb9062a5e98a6a793254f1b7ac3c25c8893d8e8505231d92aac8ea23190a55587f25c5b4782fa4c8f25d724749f8cc15a21423e55664cf521142424a764ac5ea2170526e11f2b21737829fc47a6e5c8912748f2e6562563295b3785a5dd23249bc142c5a264885186a982c6c50841b2562216a0975451731d82c0c07d27ea7a157305688a1325eaa308f649865c882994415628f0359f60ab968a5e3e21223c9d48986282bd5c9e42e68264a3a13a5ccec619931b8fcf4415114769620c489e61647485b0cca25c414b161996522844893647d86798d84895a52c2452cc420a751752252c75560479d4f31d24aed0b64bc144bac572d11f225af9a7861b24f98d9721a2ab46c1763ab99082928564c6c22d064bae562f524a125a7c2452bd4529361dc9ba1891294245163fdbe9f1d558344539574f8ea448ea6c55a965212585a1209d3c8cac5156574cad18ea4442d1622d0b0a98eaada2a59b91d121504f2bd5cba61eb7)))
(br 105
(br 135
(k 9 15 0x264d50274bb5b27ad5919279d9ec354b24be121ec3db56768720a4a9d23b4bd3550f0b11f3d89b0ed91d6c91a8f1b21a649f2435da3a5ab3b438414ed7e9d2294876a876a1e375b1aa22705748f58dd1d561092e562236a5475dad101e53251d4d4ac25ab01192f585b1c0f99b8e9215172f10d44c8b97b5676356363f47e913091a3c75d3050fd68bb442a227ebe444d0e529055cb5556a71aa4d9254dd235589b90553bf4e92028f92f345013a66f111d247d0980b567626b093d48749c494e993a74809d27aaac406b258a5e74cde161d258a4474a6c404e9849ea870ee3d484d3d0e20274c252f4ec74c2e6e13d464d19dc24f5539cc3e6628e89b1d34f47c809d223cdc3a5054d9dca9a76a72329e90da792f1f33b42e6e878484a90ec97aa16369f13d212ad24250b55da26221c9b84ac5fa17afd22609943af6131b20b110a110e99276955784c9e48784b56020ab4cc9429cc75293224592fd7a8f51aa43a6ea52027aa643d6768da9c6a91d7e91d7ac94474d54c93d26d622c5113555a0a74dce71b14eab3554b0974b3c6a850b2428572d57ea0a0875088558c25da444424b958a22fd0912e5fb052328fa3aed6885cc8484a1c5cc160212b889114961653d2b8281ce6f0b29f058ea444de226a90b7e84ececab4ae0aa524aa79016a8959412c69e8b29e0ab907e8da5295b378587e95b0b33e57097483a54a4c9431d0999782e6134109da0a642649da0c75d30b13243b248d8a0d6ca797be5eab7)
(br 129
(k 8 13 0x589d23a6de1d282a3e8e444f9257055390143486ac486c144c887245a24f925424d12651ee98590905d5388b29d7284cac5c9093567a222994255a0d541516b91326aa0b0995ba4439054888f11f2b217375282ea1b055cb44a0894d254a11f254c89921d922643ea1df2f5978d13d46a909859e4535234a61242da2b102e93291236a51224bae5a3058fadc444f6538d52b464a84b18492f3544464e25498a22a92c4a197c4d0e46d1117a21dab0907d49daa29c5564e9988c4e020f9478c92847cc0533251014c90e538c9264a78fbf494adc3e4c9296622b48f0b77c9614ca7444d3253ca52250cbdeacf)
(k 9 15 0x1464bd32f509f9b8994bbf46293244d0980af428c8f27c4764a899139ba65a2ed0a1768a309da39ec6f0ae37a6602d5132569d252888c057a132f564823c6f4c856a64f643c05ab270fd748479aae9848d116282a12e95c94927468c6c6892da0ae4c910ef914a4e8478b943a94c249509488a568ca42752923e4a997a84163a2c612d120a2f4d584c04a699218491346524c89ca74b9344a53252910680a6546f58f83451e48a1ae9242265d2264d182c042526d03ea5aa543d249997850c7468a9420e52a0a65d2f593adc898649ab138685cadc25f134389d5cac5a27c88fa6e4bc2fc651f528b12663ad17682650593a12b70874c81be7223f391ce8a2b64e995788fd54ad84b56020a59f8d147d460a6a5b41345724254125ad1a4a9450be65eb72824a855c95221fa929d4ab50b25eac71113255e23a475134c8912c64afd0a59381dcad39ac66f097491f088a64e9a2899accdc9b847a1e224dc876a8c718f1f2ba4465b374cc4c568bd2b5223546aabd6a4acbd2272d0969ed5e4d52d48ab5332703cab54d9b847ab42b64e4d5239ba65aa26b2714689cdd7b098087e8fa4a52d4c84bdfac9928529932f8484a53284cbc84ba464c964e910b77c94a64932a124e7cc05eacf)))
(br 103
(br 129
(k 8 14 0x132af8a11ab270f6a78287b8795f15f8dc150f43c4c5b897c9cb791a33090a9589aa07b93aa482ac556354a3c456ac31aa558a530d1343461b561e106294c355c442b61261b5632132a52f43e986f90fa43d4b23c996194b11097b0c9ac4cee42c88c650e0ff1307b87a1e4ed55ac044451d5488785897c2451c74979625190ea93f527156b791841adc49d06ad1fa5b9471d09d8994b118c87ec7519494889255887ec7626ab1da8ec3430d13928a597ca61e14f1b3f411e559754ab72324ac39c7d6f0910e3f54ec30915b9fa0c337c6cab53c9c2163628f29888ab7ec4e0ad1064a1e2d4c997c2d32216b525286b24529931951897a64b124b0f2167cad51956852c743452585a1b0f0992c4ee53880a64d12c64eab021e4a53ca52229d62c97e8b12ac58a840a797ca4ab4894258b256ef5)
(k 9 15 0x12761c444b586b1029f2f4cc455e18e9989962c916213b113c89393749e4ab124f13558b144e0ad108494b1b9b8d10b184832d65a3374a4136ab8ec961e0a1244af9bc7421cb79f8a197a4e08f2dd594ea4455906274a332ac4328da4ea866f09058c6caf9b8a51bc8393b0c87a524fd0e5b8852848eaa452d0f46e3aa52be6e0af328a52a4e647cdd0d93b460ae9099132c70c23eb554214b6ad5c6acdd6a14228d6b372224c9aa2d4ab68a96762ae3a66f1b31c31c245565ac6e6e26e63a64d587d65864bc11e6aa1d6a68cfc6a8b551cdc09168cfd563549bce52f50b1e2629aa12d446d4291a1e9a9fa46d2343e9aa50e91e61e528a32ac8ca46879e55a0a5a6e87cd50e1cd32ad5ab542656abd848529e4c73542f5d26a9a30518611196cad4a494fd20ad123688a4aad48aac295326a9253a457b565624af9212a53555aa10a5c44bd2951e434bd4ad3221a5e94a896a87315f113e44794b43b555ab593c0425e872de962b4fd09964cbce90a58c9924349d91a8c588ce43aeeae3a4b70de9187d5b8b14ea844a54a4cad4519fa5bb267e46468a4b4b2ac47e4ac9638b748c494d1968c7a5aac52d5a40532b516e091254b147cb64a44cb17eb264e4944a962fd24a8eba449562749dcb71d24752542935163253b8749fb4926b259396e9d24a2c56e324b17eb1e1ef5))
(k 0 0 0x0)))))))
(br 137
(br 103
(br 104
(br 77
(k 9 15 0x46cfd3cc415ce29473aa61e7f10f7e81c60b4b7490f79a5c444ed4b8993a54af70f33dd1a4360a2751b3ddcea31058692921e7e9357bc65054082061ea728cf221e7b15a6929479a967b874a86a587a052e21c7b0fa36a643b44bc75fea55082ba1aeb1350ef292b88552bdc8690f7f834bfc8152a5c2b91948dee4ba8d1a1fcaf14a43d1a9714e23af5a391d3b66eeb55b040f5ee75905548569e6a11d67bcb423a98d0dfe1fe94d74a979c3c8dc14256f75687bcade6e73f882c4482bf496a0ae9578456464566e48deea14147ba0a2354e2b62ae7518435ee27e86d0dfead1d64b5ef110a5d0c87ab47b7fbf42994647529878f79693f82ba44f47ece5291d32d408515d32343d3a26e82cfdfef34bac4799053cd0e3cd2e11af34648dc168e10f057faec829ce1ef2d464e74949f8e7a3c447fbf49687bc45ce4360b6b298a12ac5091d4a51a15a8318e962344cc761eff14246bdc2955a11aad7bb9e862848e84291e0aff0a52355ae78d88d1424a52346bdc7b9228ab9d46c7)
(br 93
(k 7 12 0x10ea315a45d46eb3fcf311a4a5ea28ca10fd8ba4eab8589716256942c779cb42acee9398e21c972aca1a0cb3a8e8ba8dd63f5fe23446ca44bbfc3bb1de7230c72ad2a5a8ab31d5a8e8ea2ad2914679ad4a1409da4e475a5276ab4c13f463bcd1b1911a222a94492a444fd12ea33e87711d23542c77988d2a44992a4bbf5fe1fb171d27712a50946c7858c11fefd09558952e9046a556254bcc41a8d0f05)
(br 85
(k 8 14 0x5aa5c7592e9523273a747a8b1818a5bfd03206b11fec7888ff434b131e369911a29d3a4a9320da3aa5c4c5fe8d1033f95e8315e9529d621fe9963bf43491a3ad620fea53f47e83bd0cfd91bfd8ead0d25688c9dc7f52850ceea514aad4b8fd29c831ce6b435323b440a9c49d0b1ea93bad03a1a0d2228675287053b40ff51829da889643f63ac70af25dfa5acd5120f53ac75051223acfeed23a3b90342d063ad1b4e4fea55088d8ee4bd2c878ff8d86b4b9d73511d415fec746b04415375790f22e9b90f52ceeaf2422d87ba59214c52929e1e9723a948476868d3f6463f494a6a8d82b1dfe4d42bc7f41ac5d6e910581a6e52ceb233038b90b0811328da591981c5ca5a0652d03a7b9cd64fc4f272eb2164688e294eb9c91981c5cc71d64158e81b9d06a3)
(br 97
(k 8 12 0x63c14638778db9c1dde695a5c11a7f31d2a2163da0d3a25a7b13150de64b5d225a7b7ea0d2eb1052e227b7389d4688da070509d88a36e74983a9ed2ea91d213afd09ac65ee63b045294b42e0ae94181d4ee7b4b87ba643d90518ef735b05ceaf13a63a4645c4ab1e0a31c63c14979393deb60e246a048093582b1e96e735a8c94a2246c46b1de61827e9e67b11b1b87891254254f6971fa8da341ed827e90f7990d43e366514a46c35bcd1ac7828f307691a8127696a30f6af1e70f088aa4f70314681c6dcea7)
(k 9 13 0x3fceeb12d40fd4cb1d5a2943895a692056a48c7ebfc4c5fa8713aa558a0c2c696878f663a9c4093a08138a0de65687994b50e224b50f0a6a19e73774a0d620f340b9cb52c4799823cc54a33115a9ed4e1ce4de16c110f58ba44b91d3b54214b4ec456a0993eca488a750d739ed5eeb063bcc63c643fc46b1d4a57c14528eb2bd0211a6b63b9d8213aeb1fca906988ab48c8a54692926a8175b042049d3fe961ce9d52e4e2227d295ee142a50fe7d8d89c911939531b4a42fa75d6f35aa4c5290b408768ed40d2c8cced2e2171d3b54242ca5828f710b3ae2e7b8f709f0b3ae6e83272a59058197d1a0994a91a40d0b3eca42be0a42c6b529da1ad1a2350b464fa8114e29e071b738ad0fd05f74a350723042c2e6e8b94f051d610d7bc2ca1bad062bc56a1a46bad4ee70ad274fe2744ea06162467a97c9ca068746a856252ceb40c40a5a91bdc1ee72204eb27a06e721a9710d85a062052e2229cc2c9cbae6e4e5031398591aeb8b9037ba0c51c46cdd177591b7b9051114ea37198197c4155e46de6232878189d152b126a8ca048d75a9d6a035d460a8d07d91a0afd14a468a52355b1926a236468cbdc7b93515a52c64528f748a34d6e70fd4e51a0de3ece542234810f746c649fa9705276a187d9ca96e735c2d8ea3)))))
(br 116
(br 105
(k 6 9 0x16c9b2b4538ee47536ab13252877569420faa92b4a147aec6a9215289fa6e93a951ec30979594e4d81b66e9729d5a08d859dca72b49b7e92b1dc2bca59cc5c55b0c3ba6ca78ee4da9e0ab1)
(br 130
(k 9 14 0x14627e9731d36bd14619c7731d562ac835d857aaca3304c724e8ca16bb508a3162eb12775a162c50ebb31d1e3ac86a72af2ec51875aa4a3589823fc479473f5da1c509513eb1d373317a106f33ad6210243a8e4d52ebd26a3b895bad2eb131d36216bb0eb26d1a4eac5430909aa726b22414c899c85ea3e6b0b5184798e8d26a9cac51d18257c2d562bca3106b127211aab60a842967228c9aa72ab60a3dd71718e2bc973889728e6e1dc5da1c7fa5cc77985489758c34d51764b946ab858112691d52ec11feab0fe4dd4627ea5c2d2ea524e468a32ec977f88d11d4b9bc1dd2ea585ac51e2ec870a31c5fe159478b186c2cff9fa5c2669ca8d1a1828d5eb1d36c306b2669f9ec63c6d8643c94a3a9711ac755899abc9ca7e9743c499023551ac74d8af49d0f46c46527a58a123636c77990d4744fd36b111a879114e89b20c8d6aaf5d6a7)
(k 9 15 0x11d212f31aa15e489ea84a366a0eb42d62f58ea8c212a5a3cc34b9335793323a52e6b175184f186972bc5888f6195e30d1751cfc57ccdfe4a51d1fb59354a9152418ee63a644a51ac37b961424ad2528ea2ef514ec175aac4446091d4457aff4d8bd5d8758ff3f576ad4c8f70f558bae2e0f53d976b1058bd5768f0bd2a47aac5fe0f659ca6b17ba6d8645c5684a9371115e26d2e26d5253589351221fd629b16288aa5aaf712a0fe4bac55a18658a8caf136c72a29729976ff55855c743acab588ab2c63af70c78e9aaf311746932589aa132ab11746b04b118ebb8ebfd432d0b17580a70b588fd52a5d8630cad24a409623fcc725c834c94aa15d86090b61a341ee435d68d8b85898e8d84ab4468c718f4f234998e9aa2b4f558a854631c2edea75ac428d1a7eb0c5d98e4b5257b90975a845d98e54458cd458bf62e3ae12ad5583d56230d0946a1cbb13f51e12eb13f7f8ff618eb13af384a5c11a9951846a8d86c70c75181b49d58a864af74dc8c618c15195e5d8408a52ae3ac11ab097585784d697094baf4579374ba4e8db0c8e9094baec2f5465784baf48d5386aa0c8d5691d35542c7798a109b46ab444434c753a5691aab11a0faa507daea36521468d2aca58eb041f48f518974daf41835d52a222f451a94a94db0def190a98d8c71625696d0625caf1fe8d94b3ba9cf6106af17a931aa50d373d63a94a9dd615ab131c4cd257b84cbfd8e831258e852ab65277129475fea7558b1236f314e4857aff21a2c6ba7995d495ef291433cca1a37473b92e1fe29a373316250c95ee3ccff30446ac54e304bd2429963c75370f)))
(br 122
(k 9 15 0x1252acc30f35d8970c740b4c80bf487bcd86a50c738891558913cc63a8c3ba655ec90e26188d4c851b24f79292503da5e1ec3425fab10ff31d4a4dcf731d062c491a6a1e63aa54b83e50a52b0c879d67ba655643c474ae4391d3fcee1f58f3328e63c9592c108d31d5e31d7623af95a8af24c57b4c6383ae6e91c24995884cc756aa39783eb246489d31da6f90b14794745cf7558a363c764a25e1365d9b496d6616a5099c2cea2172d36a1a26c7b4bc4dc2cfac91173687b3e8a1c5c63c94639f4ea22e5ad0d4a1d64dcf7859373dd37394cc74272a1aac3ae6e751375598e26f397f9b4b58e8ff3ebe58219246aecb50f95aa742656223aa35acdc475324756aff0b14188e9f5464248e9f576c779a843fc8198e75a3e3a3e46094264c7464bfd46253193248e9f2d39290f34e5e156c94744e592ff7e84f26e7fa5c9493a7fabc3587ca52b5324f7270a5b0d3a7fc3c4ddf28e9624a51d5abac8c942648c935b1de6a72128b879c245097655c5d8e1e6611e6286ff5a8d3639c428caba19e6919484b8f3919a6ff1272faac34e421e7215dca5321427e917a1aac509fa79bfc859fe4d4a755b044688d28536464a15d88cd0d5642cfd1432f69b1d4a3cc45d2f2d1e625d363cd7651c8c3ad4e3fd370f22e45d097e92392aad622ac8591a8f3fc4266a9c8a35a8ff16b4355cdc4c96a978c779c3df2ad)
(k 9 15 0x31c4b9cf111cef91234d9a634d76d51119690b8c88f354c727296a8dce69af44988d1aae74d8939ce9b9ac9b25c7f92d85a3da61aa7fc8cd31119694391d75762228aa724465ae7041d2e868d8711846d9ca84bb0fe86942ab0fa5090b47b4d8e990c7046ce5ce23c7d8caf54624439e6aa505f2854a50d22c7558d5041b554b195d8639fa51af51107d5d95e08d348fb3951b55a71718e11afd9a8c723cfd46d7a26c57b4ca315648d3569b1c919a6bb6ac247f85da1d1e2ac8f50c47cbd321f47f91e872b211e87a2a662226f3926e2edff311462eca5a6eeb479567fcd5f224c519768709969946af6aad488a0a20ac118711a58d526d5e11135696b54154626d8e8789cc163650d112863d9aaaf0819ca2245c45e6a636aa8c6ac3dce2f414b88a3c7cc6cb6b5232304bd73a8c4bc86c45cec31f2528fd30586ab818fd4148dbe43e95a21d6b111861f48da1d6ad5698c123626a939ec8cb9d830516a2b6724e5822d4bd8dbe40e25487d8cad4f67c92b73c45d6a7))))
(br 99
(br 121
(br 98
(k 7 13 0xa32ec24d4f0f28429d161131d262f92ca2bd0f8ec650620c53cbea315a499170f11157841ab5231946af41827c8be4c8915ea2d5a22a7ca4c2f97a609f22f62a8b57b9c11351969114c9a2345150811a63ac11823f8de87be5ea42c8486b17da28d102235a260ca40689165f46b069e7f92525a46a16d19fc44224ad9fa1e28485304888a19aab69ef94387f22c52c8b4091d4fcf9889422348b60a0d5eab)
(br 104
(k 9 13 0xb912e848974c4a31828394a22ad146116975681f52f05143235da6425c6b11a4fe0a5f5188d43d0553b0c5d9064983f5170f9885f1394c5faff28cbb919234b496c9c3fca7618be8d11d828c33d65a7f05f3fe46fd4bac4569120619ca2d8223a2fc8c51d11469053fb069e186fd42c2865a2860a7f131285fa4c4e9888a111ae98297e7e26250bf491a6a20a94ba531a395b51cee15d064c54e8d878183318ea6a9491d91a0a8d20a4c646fd7faac8e98610b35a8c5bc8e85a2c37a4c459fdce29c6b0b6359fc23a1f194b87d0ad23ac13ea2c9891d3ea8c25c85459dc259264150f45a9c6095a1bd2f8c86090b4f24e3fe965d8289aa3b4f4bdce6b4688d4b47391a85b041ae6aad06b42d831d1194151d60a4d42474ad11a3fcc43d51d414fe20b3f85a848ca4e3f88d1fc50c2e7e28e8d87882a35fe7723a2b45d46a9c464e749e9e1430b217059f9357f9ad56a5)
(k 9 15 0xf930460837a5e6b23a7d23d4b1911b49986234b1459570f04bca51525e9dc64584e3351153892f9cdb51a224a526ac17eb244b8912128bc851a45c469070f5890b1228d0fe879feb129e87be556ad1153063a23a42e73377c95922c8ba124b6b30b2342b66a9cbe45654e858fe1fd565d8a7a96932acbb3c8a7b053914f55cdc1be9f1935c754a49442cfd9bc752d5889aa728d11a9292725c47aee2f2d24a96a6a25ea79cbf592a10af25cc18e88c93b292331d12e60c1586126619169d12ead09748d3a56c9c23d2f0b07f95e839181ddff391238ecc52efd588738e7a4c64414c69d12e73ab485897284a70f750a626f23c45c3e331d1232a28791f194b9490de6b1f48f828b142c0fa774589cbd54e47c7542fd52823a794993b41898bf5170f10651b9ca48a521638c56c30522a23cf208f52a8dce48d154186b22c2da1645a3c45c3d2f195eae42b65a246ad4b5564b54229ca18282c5164bd76971254b51d589aaa125aaba18b9156182c382af44c8994b4d555ab44c9aaa19a8b111582a4c29e0ac325a508a182aee4e2b48babc8a912a70c123d5e43d4e931822b4c19aa8c29e84ab64615b0f8a8ad4b9828b0b129e0ac31423fd164fcaf3fe9648d1d87894a22ad262a7a88449823d4bea12464569e9f9fead9aaad1a47414f1d878c157a345395ec315a2bd42d50c1569313054e29d862acc157af632e9)))
(br 115
(k 9 14 0x11526c85936a5246888f945536991168c88b3892d858a323c23d5e23ca33ece5a6133392124cd0d36bd050ce5433f89ad0e1e44533265feab04491d4154ac34d8a547847af4a526d5a23a8904da17394bd7a7fa0a970bd8c89caf6024651b13669ce60a34c416729b7fa95461293ea0a11f0b8ea4c9aa3a8287fc750552b0d82b90c1578af1015eab5a62e4bd09cc05255eab440480c5480a22f956a653618311099445122bd82f7182237354455a21e3fa653657be41f29b4cbfd56c5096a8cc1143559434dab54a13657c8c56b045686b96a96221315894a4c8af60b0c44488a655a10ead2654a9b123304a55791f42a8dee4448885292e8aaae3a990a545911264a54d9354a51155ab49aa3a9489aabd8611a236bb111213b91b3598a2366b56cd4235122258a292a8a730b50c7556c17f83594a8aa8c2648552c6c2352d52c4430c49abcab28cd621646a8e3e2328d50b060ad1)
(br 127
(br 105
(k 8 12 0x139518a57eb0c55a8453c9b519113f49955b146191525c0df4f8a92ebd10b18e724da948aa361eaa52244b9dc2f4d247d0d3a8aaaf5029b9cb0d4626a2867298936a504ba734f2627745ac44d88b26d4a26d2e1464daf662c37eae44849088b94bd54a45c9c9392ba2d621ac9716b35a16a326c989314b6028b5e891a6d324e5172648d069296730b2c48598a98c4556ad1fa5787e8852b6628aa2c35a5d6244499050c85164dab54a264234fd46e6a9493188ab556d1)
(k 9 15 0x569329b15a4caec51a2a1b45f29576b13544ec3e916c15c885887a7a2d17568c53a445ab57a2b4e915aa31d256a2d62315323f4c10bd4d92958ba44d9fa2f5d20eea560ae5869718a45a1613268ab4a11aa4ca8c314508bd569a2fdab8c522e4cbf546835d880ab453d5a748e946af4d51d215d42991424688d2855ad14d8b111a9b0c13a6522a298bf4e95eae44d8b1265fa2651ad161c8c7e9065c8d5262fd0fd4291b1b538c1264b923a3e55a4749926aad24298a024691d50a1636285317ea941f33156931315fa8d88e94c53a5c989828d74af5370f25e30e6a0c145532c3355363047eaec4b9824e4c17e85da5c4bb054ec32464b885235826a84baf44cd1ac161a6dd214a5556126d7a61a8cc117ae90975894952825c839cac4c161bf57209346b0448dfab10e9306a23a66a52545183357eb0da30513908161a6c46a9d4630c96a3a9b608bb23b3913952a6c9ca9dfac9044af5827c8a1cd448e6af91434465b0b568a128c4a51a455627cab4588a54e542fd1f20da42a2e3a56885225364d54ec17a856cd44d91b1d23a9ac6c8ea62fd28626d0b6091d1433923b317ec8c4749aaa28d60891a85fb05689293e44692d949f248d2d8e896c74f9abb044753223a990cea74291596c6c4b5318e9317cbf41fcc125d3311628d10ad316cb2d25a28cbb9a8c38882989da1cc45da632d8ea24459864c8d126e0a26294a9e1e9708b30e6a4b6521a3491432d8e93511aa129c30d1d42894a3ad146a6e0ac10d28e8a8a0c568ce51848d45068d05f41ac62e50c98bf5391fabb6889508d6097a9b61c8dd2ab))
(k 8 13 0x3a60a7c9aa870f98d8f97e9d26aaac3e6366a8b92949a8d19fa62611a2857eb0c404b12f428d7a25d6252bf572146af15651af58a088a2515619624e54aa315e55821cbf2358bf5a235428e02bd1019faad5a0b952880b157a871fa4554652b0d1f0b093508a1315f209ca224dc8d4648dd28d5e891ba5aa2168ba8d92136e91823454a222a72e428da2a52f67e344e957c645c87cc6d4e3e5370f325861fa2866ad51369abe43f54a30cc960bd4029a6e3a91af41fe6ad5448c360ba49189b44843cce51a0c8794c3f61e9b146af7cb1556f7))))
(br 115
(br 98
(br 85
(k 9 12 0x98bfc0ba5ec066aeb0a71feb598be47ba0240445cfea17cce4878993f92913675c74205d7354788f4c423e3a9abadee2b408aa1569fcaf0bd26cad98a3df32509b9888ecc51e09abad4f0f1318ea3dee0d181c55217f8619fc879fea709b3f9217fa648e89cc74bd98a3c539165a92550ab5f31b0857f82ea04758f746d0e3dd4357a366a23c47840a3d720d647a055ef70af40d12958af68bfe3a26b3d1d657c74272af95827916aba1c9aabe9e8d135758933fc92a3645cd50ead7cb044589708d98b4d1e272d33f83a91a8f3055e0c18b9368f08b4b844d9c8b3d841a3582af7b88f11dbca9e23e629b8189712e5550a1a2af25e9681b04344b59a8852e881d9c8197d1a136b52064bb44eb317f8a7937451164cdb44ca742144291e8110a99619034d92b26c52cf68957c744d84ce4a4f45c8b43ab5f311043cd52926a3ad4e8b8784cc3c4751127a62205117cbdc494b59a85a93e3a12640be62eeb0612848175a2d1e22261c6cf745c4790e8b04e66ef98bbacfe0bb1d04f1763aeb4541433940be48e9f25a9293e4224bb1d45b0408946ce5f21168960c455ef3)
(k 8 14 0x444ad0d17fb043dcf90f9a59ee7b8883fe02bd56a6c11af92f55a26a80a340b547d2c40ce526f960bac1ee2226df27584e51940bac8eb04465831101f656931049b4092b26d3af9a28f90ca20a324da0492a4511085c5d064594914f3e91653c6526c194848e32bd5cbcc7c8468877ca9e362a4224d17f89b7cabc8188d21df2a7889010d17fca4819ff111fe80af55a1fe7c8d188aa488ab488a067f91d222a92f5f29b202758888de7d2369b7ca9d32d309b989f21ee7fa6c9497aa70bd989fe8f15217a8553be6361f31b2027cad4344ff4062a46df2a74c89b0f94394b4b87f4da642652e7fa06475f28f1164d82fa652e0f6f72364ebe50ea9040d0a5f4683dc0c3dbdd2e2651d192514ca9d7ca9c7f8ff3d9f2af888f72bc2365cbdd4e54cc445c544da221ee87a6d521024ea36f75383da569d57be5e6c3))
(br 92
(br 105
(k 7 10 0xbd1561a3053fd3640d0553840c145ecc482bac4c60682a951f1b1624957a22ebeaf6020fa5a8bd4a498c7587397f95b3ac529d71b12e2c54a75ce60aa30d18484b94a4bdd7095882633575c245191f015eab429d027f89aa3c9b28e0216b353fe621fea326e4640d4a554850de2455e47d2c94a6a9783f95e331d66f5d1462455e4d8815388147c15d6d5)
(k 9 15 0xbd569466a840a6c892127b79d6ca19aa1ee7f9175ece54626de7232163d93546476c2d4620b4b3cc3ccfa474ed414d64747d2b4ed47c2d26c10464fac194a0a216c1769620fb01272a315590a0af35e8831ec2b613351264195b0b0f6515269cc6440853a06729b21a76aa5aaeb24a579e612e75bb43fa955a424a73cc50e02ad28c8f0971fd5a2bde65188dc252523692bb43fa9d1f5b20640ced478f3878a73b5ff3114e3b8ad3f95eeb5e8a343c809fc768ed7b9013dcfe16aa91fe1f311422a61e42490a02b5262ed101879eea73fa94284a93b84d87730c243b936ed10f41686a73f8b5424ed1dab3a2e8357893233170bb0509194bb484cd492a124d62e2a52776c2d1eeb6a87fa7a20281cf4da0ff0156cd4a18ff3591e3aca43dc3fc05199ea5ad523250cba1a27f1a30b96c149e9fe3dd038c88bbdcaf85868bfc85bdcff1d044c0d1b7f905939053dcfe47449d1e3fc9616ed60aac49d3526e060febd4145ea3b3110f538eea514a0e2ff0b59aa330398a3e3621420a80aa6664c6067b1335e8a54c60629c52a46bd7b83d9d60a4149a9534b26aab0329d63a94a0a25d7a9b7fce4478b14854a4d4ed476631b1ee4d607255191d46cf723a28d7b311468784dc75eea51364bc8f3dea287a5de61ef19146754d480896c05199aa948787111e419fe5b050a728ce243cf740e3246d053dcff1d1463f92e2ad1d495ee8285594e23d6b3581bb582c3))
(k 9 17 0x11e55be44ad1e55c449c8c2d509d4144ebe5461f27d2341f52e81a9425d035292b7ca7622c307fc54f93ac8acbd46455aabd1aa23cab368f9354fa0a5479fec307f4494aab5eb04136ab15e998885793723137316a8f906345d1e8d22e7fa943ac91a1847917a1cd54a0fe7fce421d6b357c822e96ff1d6429fc1a4c62d51a8f88aad823aca1936ff11926e2ad5216319368f11e28c8f7f931246af122a36ab4c7f87fce66224434ce51e23d0f28c43e128ba5c84a2e7fa1aad7aad10e5694e405055189b2b475834e2e9d52a8d5e57c52a3a868a71a65f21c9b98bfc4dabc2255ea310f529d6f3262758691ff313ae22ad559434a4ff0991f652287053dd02a30859f6522324a5daf740bac819e61d701414445d6f33f93120aa120a5911a3fbce1e26aa520282a249293582a855e4743b94225c94a3b0335a350b0a152e724cc3bc3e862867f8dcd5feab608ed4143bac482a9494a0aa712308386a5d6210d235ff315494a25cab031d0cd34655e55a744693a414fa2e92d5152a23f4523f4b43aa41472fa35fe3fd4582a94f71110d5143f95f2d8881454a7d4360623e1ac7b57c45ee4348dc744b94b117f886a4cada2aff15269a940feab9687d2968b11089558ee4354f1b82a6411a52cd42648d2469d296721fcaf96c460256c48d0b251351ec9b8f89d2955f1126252c6dee2629b925af9fc8aa632f81852c4445c6e0aa31ee8d8a195c879628116252d4e9d21eab4b888aa488ac66226ca723a47c7f88a0422e1eab06b84a3a47e2229e329d52bcc458ff4b83bc6cfe23e3f9dd4607d3d92935bdd0526aff57840cf482a0652c7421686ed5383fd0c912323ccfea52243fe623fcd68d55b0586d1)))
(br 105
(br 127
(k 9 16 0x18af91a33f12d515354e48315a889fa6aa6ece671063f45e9326a95d37370ad5d8abc8c4f5faf935c5c142c97e85ebf4d55c8b127499059d574c963239cbf5a235444a46bd569dc2edaa116d542d7a0a152ad48d9fac31fa22c9950b25ea16b112367e8992d622c92f4406367e8ab26e9b17681a2622c3629290f7052367ec747e8818e91594a0ac3112988578a8fd2251561af409894516a330c45cbcfd2b8b5a2c9b23aab2367eb0ccea50ea82a2a5083a8f6912869280861944bd98b55728f0f95a91b3f4a16492941485a9485af445a2eb14bc8282d4f68f5285191f335e9631b045a2ea14c54a4b5315e85dcb50d14b394c562fd0909130b1ee7e1de6223e2a1ed1557890a62a522e6b23d761fa36a2c98ad536d55c89910a13651af4fa3256a3e5331b12f545927cbf4156b5264515f31744854cfcf9264a5a7e235f2b54dc458a2ec5a93f62931588ae9f54b110989ed561769cc8d3158bf5a2871861571717a8eb0d72294435a2b113753d1780af55a1514cb14d12524c8b9588ed5eab65e22ebd0f98b8ab05f55a2455a6d86c508d6294a2b56217c5da2d86d188852b0cc914229498af44e52da7ac516142a8ac62e4e42c67298a2c102f58e91726c775888f5ed4586b91114c8649238ed44f94447c97b3161b144c50d315562e4bb2ad8623e50c8d0d4442363e50ce42888d5590f3158b45fa97)
(k 8 14 0x1d23e636202b52e5aa0d55c96c7c87eae5aa8b978ed1fa16329475d30510a7ebe44056a41572d5559050a91f2858d9594c4a53e5fa1f3016ac3d8617274a942c4c94597655d5c5297261874d3d56670b132516294c32e5772f1aa2e60a7cbae2ea70ed1eac93564604c9bc8f1ed2e30cd13b4af3f04c9ab234a6ae3b4eb17a4ca8c758c926647572b830d1275a8ca29722e5aa7ba39de16132569ac831da7b0e94c8d53a5115a8e9619da8f1062f4c324a88aad1f2b1f2889aa2f55a0f705749de4e0ab30d2ee90b934672569aa415d2978a51ac749dc629d25f51cfcf90d55c864956f92b58a3542ad730574bae2e494fd0b93d94755ba411e7b13547aad720eeab74b561eaf))
(br 97
(br 123
(br 83
(k 7 14 0xe9354abad679a367f06762982749e6ff086a527f9ec4a6be7fa6c4d64aab608ab1564c5731d262ff7e89a9ecab6a89ad4e3626a94b45e70f03a4c54697a304e931502f39a84690f2bd4af39485c95698bf49898af312e9f89155ba43e8e940956c18e88d93194b45da25c3a4c5408c54e9573f1533dabe231923645c9cbfdfa1fb356091b23a8bbf44b8f711222f312a3f5114ebe58ac9)
(k 9 15 0x13f3045a9563f52e2ad831d23625cab294b17e85ac7582ff24608d58c8c46b0446a32a59488d26e3293748c654395eb510b2f86545a5c2955eab888ab6a9112231948c4fc8996888aa46ac8d6a7f14a5e9194b45896a652329695e524b61a4d43d8a72911d3a9215ec8c234755a89fbcc755892114d7b2d7f89fc64a5a7f2d27f2355a5d36e913a07b4eaa43d94a4d582af8c89b2947692979aa479952872be1e232888e93f4777fd0c7f962f327e204748757ebfcee7b131768fd748ff8887faa44e9fea579a2c0eafd9a8e9948ff7687fca44ea1e2228f290a540cb487c65e69b4bb445490322240aa454a8c3a9234ca6d6a3a4f3444519e6f91132d48c7ca2279a0c16e7e81a6d5648c4093a22c7b46d92a91e6648f3495f22043dc342647ba5a7622b51e67490242d235e8fd64886afa92cfe22247250fe5ec44fd7caad0e434bd2ac989317c88f9fe836497a3e4bd20556fd12d4091d2f5fe234bd47556e907b17a9b1929ba1a5f09b96bfd522644597c9b5a87b55c452e3a5110ab749e652c96a96ab888f3648fd3a52f5b15625cc91567b7e947231fa1929d2ade632546f957b143b52317a6a9db3f55860bb4548c14db556a26e1e26c8d9d24750b6a929474ed60860a6e1e3f4e955ca3918a53a44488948936d528e5aab24a7492760893a941131d98aa481a6daab53f81de4696a32bd10d9490b4663a76b0445a1642c4b5fe8b21aab3b83fe62ed13155c748ca5abd4dbf49192d5892d949231372d5e90b10aa5aac5e8bd96a6c8b8eba41fe5ec8485c766e4c6320e29eca4459371d87bcd2eb9))
(br 127
(br 83
(k 8 15 0xa1a2222351749351e688d4488b1543a5a5c748c508d6299e230313526cfd4ba6644426cab4bba67e292294c1749a2fd818a526c52bf5764fc9ca7ebb1397ec0ece081a7ebd9ac441dd2e1468d136972ae7eb10bb26d2e55b04999764e52b8dc04444fd11aa98191b3f8952657652c4bdd33f4bb44be4ccc111a26a94d3c7b2ec9b4b8bb47956e9074cfd2e45d3f5d91f252e91772f81b46a3050f3305364bd1b3cd52253393ccc1a888eb05514e5fa26490a627cc6cf33f42ee624ac3da6d2f1162b24404f626a7b0f61a263558634dd0d822863da57016a9e61a27acd44bd2b4b92220b3f6893560d24f90d52f4b15c8b168cc5fa1821314498cfe6123a829357ca521f2c5908c5346628508d98aa6370f)
(br 75
(k 9 14 0x192750ae8eca45d89acb4c99fa1ef30e224664ce50258bf4969f23f66a1432ca947d8eb045e9292f491c7672474ed20a1c4f58ed0c76cd50b10d9490d828a1a963a4a5314b5da9b6088ea42b54144dc3de64c48b97a0cabd4d855c2cef5103b91f4b45855a2ebb23e45cee47d2ea32d1160b247ac673050559fc98d1d1f0f7eae4474bb0ab4db043ea1a4d63e47e722ee62fd91898bcc5591d3b4a523536c1262fd8787d162549766521ac127ef326b112868f91f91bf60ad12065e880aed32247514c498af4246a2c912398be5fa23c5591d4c97c157312f8992aeaac92164d8ab9fd57370bba88ab2ed4b26cbf2d88b1448531889219a8f55744daf446c365247d2b22d0b05f23e7e22e8f8182263b3f85aae6e272137212731d3f6aebb08b47d3647c4e535bbc2cee4745e947210b13467298bf4bf4b2aa2aa5f9ca1a136bd90853d36751626897e3b3f918bda6c26cab3fadf3f136137298f9274b0e20f53a92ab12f5fa252752f58a1e6b112134902bd17a16cf5589d536bb9691f45c2f937034fc24cb61a2753d893459574fc1f4d23a9fcaba071f4d9c440d568fcde0ae9)
(k 8 13 0x8d11b3fa025886760aac3063a2c652475f2b50b130516518712c4c15db2407533a6cf2183371aa5da6a7e9bc52a0e0a5449c9833522a5453560bd421e7f4d5833742c9ca0a182f5339398bbf5564a440d4443dab012526acc476a0a21ea5d463a9a84dcdd0b94b056ab91ea5d8c111a85a8c9f9fc294c146c0e6e44480cd485ca51713952ce27a9772d10b519164d607375a9170b128e7e609c460a7f3782ba41e53664822546222c95dc5c236628a8fd7c99d561e674aed014c44b5175d93781c456ac51825292a0ef3f1832d4493f3044d53f969379c90ba5a3d6a0ee1c53747b044796f4cd513bcfe0a11774a2422546c91e67e88ba25d28308e993514467e7ca2a8f6288ba6e3a4c11fb233baac27ee9419334fd4b3bc15a2af)))
(k 7 12 0x2ad37162328b1408894e956d10f65593628e9b11c7e8e28f45ae48d97646c94aedea172bb46e0a146c924eab11ea59ea8caee2e262a5aad1b2366387a9c2ed928789fc140a5a5a0c978c88f5a9190ff2d55c5c8c8d523e0b277483db24297115a841cfd9209d93b25f3451f32909f9f317409194b52788aad8aaf)))
(k 9 14 0x6aa84769aa3dad428d8ac90b95e925304a1212c5649ab2318a1dd7a4b8991aa875086a9bc4d67e3ba1d6a0f615d3699315930b18a3165a23d2931592f30ed9295a077a394e7b24a9310e3baad8215697af5d20a12a4f649956b96a8e926a8e88b94b145e9624d4a5c648caa5aab979c3c3e4d55a9920d576ae46aba4c5558f9172ed324d59184793c1435792a86444614e65a8c8ad3545eba66e8b055b55725e9927785835529a1a972d464c119222d56c5123908ed94a32b979bdc7988cb05253cd920a8a6a24e728f82ac412d4e53547c151aab09d3560abd748e9156ed68823e16ab2c4558e982af44596a4654246458616548a18c9bc8c98d062549ea44a11427710b465da9aa3d56d55c92923294a34304a111e81a5c7414339519e660be44b8f355af406550ce5461433914b515398589cd15f2831529c894a34f9a5a3de6c962c5c355191ab058b8c917a649ab2315a94972559aa09341b04ad356ae1de5e21c64a4c494d55c98aab47c5d5e1154d529469f2f517268c148e9aa1f2f56488f474d54be33170b9918b98292910e53b159220af91d2628f541462b251f3f2523e55615650c8d72749de4e192a72ac1428d64a3c47811b4b759f28f64846a3a893acf955b1423aab35632b98babc7685a9db3f478c9252b50fd82ae44b5235aba454511649115ab1426a7e9368d919234fe0ad143823af526a4dba56a7685f68cfc7487ed5c7ed2dea2349b3f5050fd2fd2da28b4b8749a30515246d2d4e3244c58b2d097689357a98b238bbfde6bb))))))
(br 83
(br 117
(br 143
(k 9 15 0xd551c5c51bfc0f546a8d62cf10131506518e93548711aa38b8999ec3a57a830d52f672a37f8c5798f91d2bd0ff74b547a91174bcd76276a33cc8e9eb3d0a19cca3889ea446034b67ad41aa949dde616a730c17a92974a0c8ea53031622d4468f23d91d39ac5a217a792843566294a35d2f36783cc74ed0c57c9db1b1ea404f53cb04d50792528d68c449e894bb5111631d68898d3535505eaf361c3c6a88894a6aaede61daad1da3d63aa311d68bcc28aad28e031135440a52406221eaa58e9aac167862bcc9d0e9819ee86ca4425d279c748793a8ba523a63aa53544b8a525dd280c4421ef368bb48ba3626ea343c7bb144d51d87b45e66a89743caea1aa2bdd0188886c752908f81cd446de71174a35871916214729768a36a8948b188bcc6089511ab1949114351d4c911849354a51709d9aa87117b81e53a5551a51632a1c45e6c368828cc19ca4af90996197b411ee2345caf547351462be1ed334b5d8869dd2b61c460250cf30f9282f74c85ebe6363e4f779b0d8ae70b96a8d54f8b92230173888ac59e31488b44a09aa529258e94188ba48ebd4274519d29988c058613e812946aa52954848eac41eb414c9aa5889f52ba414b2161929515621a228aa58cb0c5153eb574c45e6d3)
(br 149
(k 9 16 0x1ceb70c16193339c244dec35bc1443d055b90561bb469882a156e56ac416ee77b8a12d49db9dfe1365bb0529464619a6266855bc860ad516a11b4d879862dc5bca48ea65ce45ce711a7bbce32c5013d3c9ef535b8485327961c3df20c187b0c132d39f8a10de3f9f48f1870daf9ee34c2cb0e1eb78285aa5469a1ef922224cd35b8bd575823048f61c159e23652e22b50a6c84a0a9af75b879222956789522252e9a7961c3c5d97a444c16783d9cca0abe935b85054d87c443cb042ecfa4e94d46add87057f86797b432827c9214c9215e90d10f399874382adc7c97a2f60ac11323dd7b25132678cf4a8ff2750d82c45cf0110f12926642d35b8a6c6c23446ac47987c5d860f95ac948ca1e86b04819a6b767861c5c948c33e4b19bb3de6f50b17f9e634c46e2e7687fa652988c3d8611b3064258bfd3b1ee3de362c6223fc4ab0d8329127171012db111ff1d1630d61a64f37391b0f311222445e6e71e688c642221e5da7b30e1e29632465cec10953d935445023cd1a52ad473a3639c3dad6222d4e779ac59ed1)
(br 155
(br 116
(k 9 13 0x1eed510f5b83ba32911e48c8ee8d61c1416b82af4d54185ec1546698474e628c234fed36ac24a091b031398ea061ab1999c156e236146d35791947c24468fe0baab2328d47c0c5491a28c46a3d1b9a87f08d47d454a23c47a356f0561c5c819ee0b7545867f2325ba3d038b846c0c770ba3c96a46a2c15abda0a3a589cc0ad5ba66821eb414a51a204458e6b78e845ad5aa47562d387bcc16f0f03c9cd6e34e37098e88e96246adc46a3215ab1698a30b1458eed31cd6f098b8469825885ec74b13991d35494ac48d45c3de64745b8b111ac39ac5c5891d2c4e61bc1bd52608ed872717a0a354cf56261c6c8b9e66086f234c1182a561c660acf2825060a2c4d50b19eb0e1a4365211b4d4d50d27a27ea5aa2c39ac162e33cab0e65594246adc628d126a7746b0e420a139adc5baac23556c3182415868917a629862aca15bcf45582eb143f8ee8d61b463aff)
(k 8 14 0x7bc745ba6a7bb9c2dc5bc748eb0e1e40cf71ef0f46bcc4156e1aca33b42456e60c158626c852b5621ef291335b86f1dd870511982c5c41586ff6a846ca37bc7427a51d356eff2365b8b7948ff4cb9d8b0d07bbb41032581c5d8646d9e0a52366a8e9631b3dc2963223caca6461bb64b03738b1186c17f90f264cf21e3b606c3052c0d1e22e81b0e1e23a609870f67c65e6d1046c3d6e46d9e0da5ea1a5bc9d0f46d8621ec324230e0a414b5c861eb720a304b7878bd1468d48461c1636cf7c88c8f9264bd92c0dce50c50e0ab730c519055bc542ddf22dcc382c85ff0115616aa340c87b4d6e11e608c1558f7485330f236f916e43cab92a37176191d3e430d820d3a6be56f0f24a0815091aa35bc5d9e1463f91e0fe8ca3d871733c2668216f218e94b4851a1833d0a160c85f210e4a959534f317077036192758c3de6f5))
(br 161
(k 9 13 0x15674c1480a0a07b41957114151d8cc0ca5a320c34fc041869f2dba60a20b0d20b015587493d81a03190bd30c55b04da2f4c14187318647186970e64093a8374c159f270b788a1a30c46d275b91b61c060a20ab713f949e62e60ac38cbdc475d24a48dc0449e228dba56a187290c12dc0bd2c9de22c3938cf30c9faae37010c38688b4fe3a8d85b106cf23aa588914d1a27c8d4192ec393ba60aff21233e063dc6798b038c8928c5162d194c0c76a3a445ee82c6e1a3fc8889ecd5118cc0e02e711d235ce13d8e8c33de6a81798c30a255b9c88b3c2552155972f323a444445ee997399e30c6297261a0461a65e613ef333c79aaddb25688d50b193bfc33cb73c9631d12168bb490c161a49c7b8992f64a4d642e718607b56a9acf30d2a24ab726ac37bc444a9ee182cf0e6b730e42f90c12de4227ac12de4f0580824292a2c909edaaf30ab156d58881e4e7277f839c9e0a11a2e4f28b09f474f27307920682468778eaade6b7098c75fe8291d23aff2629093147562d579b3dd30f)
(k 9 15 0x1091cef704cb9c9f79c3c73a2e11a2853e23e3a11b4588c5c9dc3de60d698b0dee22e39c9dc749da361ef362c643561e3562e222c31464451b61b9dee186c122e9391799adc4861e8b93393b54879ce2dda661a671b82841582889276a94c4a62e9990593a3c414e720a90a970f4990599986b77fc3469a0a30cd333c30e7a698c32c4619633d1828967c3430cd34fa7e0e641b044694ac367c664e27ec31275a89fb0e33117b92543479a4a4f6134110d61846b0de613d4754ac3186d584c64174930795e8b923cbb350fea50b130e4e54b3c11f4b102ab99ade7a47499b5447582cf08f99a7e9ab0e33058b8345868d22e8dcf424eb7889274a61ab526617661a264e47411f356196f1746c4993f2c31727d87279ec15fe23d1b2224c5fe82adc7f86767a0c0ad5bcc53d7f845d6f3d82a4c0499026746d625bcf60ad31671264756f172429f9e8b72f41cd6f1d27cd59284faf446da6b10b969b546297a5ba3662f387ba42dc5bc74f9938628e9619e65bd04435862529aba59f198b8b11d23a4b15bc74989824c636f91254c5565c9318dbce1ef5)))))
(br 121
(br 122
(br 135
(k 9 14 0x58b1c30e6634e7a34c54a96c398c6c649724947fcc56e294953a44c5fab163a2c8aa7a0a1a0c564a11a748f962b1c7cb4e6610ef99a8f93a4c334c4a9d2588952c4e946b1e62ab18e4c439a94548e690be46394b2a4c13188f4c4a64c4f930476c38d85ca94c914a588b7cec2fa149d9cd3ec70b12351d528c9609217cadc3a56e47481324f92c482cf45860d04a6a3474c74f91fa46858bf48d509d262b1c4754a2dca5326624f51b475217cb4c6991a34c7f478f962b0d563e4b12a4338c62147f254794fa06c34dcdc29a3e67a588c390cdc8ea9a3a52152962b94d8f9536371f09b279d226d621d290aacfe3249f0e952c744754ab13e4e64dc1ee3aff679372e47c91d3e53f1b2827c8e98eaada620c7308549c6c234c523a46ba6662147311ae93166e3e4b111533a3662ab1d211c5f1f66207952963317e8c98c9ed8f5b)
(k 9 15 0x46d0318222f1b7ca8c7c94a14afd58b1c45a12cf090c258e0b724258b1e571d455fe31c7faec11a3f562ff63cac4d60652ce9638a110e3cb14b72648d5dd3e2e25cc506b14ae9316067f13581bfc3e6363a606b718a7e85691b212c4e984b1e6eab14d84a3681852dff1d6090349df229447ca18bbe57622c959174b40c9b93793c259eb50ab638fd4d460c75862d53567856e2e2de3ebb23e224978bb0c25e6a285fac7053d5afd94a3acf46897b1ccf40c6798652cc31872f7eca430c50b1e5e74c754b1924e57e369283691b1b12f46b1e2a46c3faacbb2dc4ad1b619771f23294b3e0612a5298a294974687cd3d77171374adf22c64eb70da3e8a322e93ac4939415362a1752f2f46b1c22c972bcc7959199792b93b3e1205da8d353114a16f2b2bf4d98c6c98c5c6292f3686322c49e83179e939524a7a3f414c51b157f867c9c52d3763c6c28d9e0a160b1ccf97c64448b1528c13e8b15098a186a535c5c5da069c8cf949294ed2f8cc7dfac9212243092570367898a94988a152c6c469927c89ac654b0914a64a827cc5464a0622c63a966b28a63a532b848c74ae2acf9791b2ad414ac1dcc74691b4f91b7c8cf1569f9b88d3e6570940e4e4c44bd4a64c64a08a5324d609acc6ae1aeaaa519214a79255874d8d93d3a5762949514ae94dc0e3ed3))
(br 116
(br 105
(k 8 13 0xc767cbc2949f355768dc9c528ab46e631725e93c142e62a30d314551952c0c163054a4939a31d4654a28494ac62a4745b98e8d17263a3655ac446c28a2cab5cb56630f011a408e6235866b63c265e21c7310e6793e9b23a11546a3a7928e7398aae1f5b23a2c57208b5b88b5c91755c754a4660627d1d09f4756e5aa948191e2ad3e0fb1b67b0e222c4d508d2ad8e61a24970aeb55115344fc761e52c9ec6e2ea52b613d58a2e760e6476e2b18db3e133720a14a5c98e7608d88a06c316a5c90361a9636234b123a81132469630311a2e4de40c146196233d322d51a4fc448c96a87a0a30e06a54d8529864fc44354b9102a5a6c15771f)
(k 9 15 0x67c742c59f0914346dfe2dc50d2e60b0e2e1fc3ba66ff11a628ff27e22f714a5e91a62c0c2628d6187325e12c70ff81ade6eab093c251152890a3eff5dad410645d7ac311b618a5b0d8e31d0645cf755cc47ba4e46c55bdcaf61976a525c276c79392ecf88827d4ab702962eaba78978fb0e060ab8bb0c8a94ab723a47461cd51a15e61275aa156734c4ada5d7ac708d6394b4b8d54764e354bd8db3e131911b08b57986c79780cf45d0e671d26b1b7f8c746c7f99e618f65dd0e4e40cc12ac30e4e47582b711d2e48db0d82c724e4751626a46b0c46a2e36cf9b92740c1aa7fa6e6693a36cf24e26e668188d1be36c314a2768717252d34f2264a55086aac2a4c543fcda2054a6ad34de294d54baee3f050b91e57a5889b4685c9371d8a89b22a23aff23ab9a1868a32732d48e9e48d9ba2c19e622634f0e73750e3aab528476529b04094b1d2f4f25aa2c5e8a50de9129e9ba063aab6085ec648cc6c589aa262795e8bd1e58a2f63217c9729f1546a2c2829d91aaf8c9192e44e912af25c5c9e44555e8da19ec6288d48aad8e20c3c91b1b08ed0dfe27a4ee32d54a450d0646b1d5e7b0b11e48d5b91d8c93114a4e98e6ac74ffa1a2c8e85891b31476528d9437fa6d9f0f))
(br 104
(br 143
(k 7 12 0xa50f25ab043c96a73182a314628c9743d36cf1035184293aa57b95b4ad2e4dc95a369ba349584294ab78d9bc4da56978288ea629b2631b8791b28a276baf71ee8dc150f73b0c25c30c8798a3632474b91728eb048e972475826f25e0abb0a2c15865c85da5641511476b6c34b814586ed10f445868d12b46d865cac6622429b23b0311a2356311039d1461c6c42a42b9a6c154ad3)
(k 9 15 0x10f639a6738d339d0f61a245d843d3a4aaad8622eab0915b986d376863aac97a2ed339c505fa8ec3d633116263839c256a46cb1445037389130c9b87b3c31d2643d5607b97d6d86236c318e1465f5b90f085879fa27ca5c3c5194b46cf34f8897d868d1ee18727236f71872f7ebb6620855c893975868ec141ce979ad726188796b433163a816088121c4756e205829126c26e7925dda2048dbb53a31d2740d0f21f1b46b0d9e12639c6c7390f11b1b4bee68b1ce30d2a49e0aab127829ee83095879317ba6c9da3620d294764e31d1b97863d2e2e6b0e78d8d3978f731e2e4ed1d15d476533187d6c43d5643d3630c8ea2c73986ab47830def11574ed4766223ac150cdc8790343c94bdd6e25ef743d8613b0f40d9e4eca125c234f70f12aab63d0d4b1911d818b917244562a5172243054454ae7698912e43dd225f1225c9ce53e3ac123a588b14760a8b88ca3a90c1511739eea55b8b108eb060a91098b4d62b91a60ad58a3ad3848b11a72f2348c9a693c760aa56388cc9c8cc5c81b9c2de4f0522e29469ac61223ae749e0b5f1fa2ace78885f24eb782d3c12f0963a0a40dce20a892947ecc5a72f6183ca42ab14ab516a509568e8a6c754b0524e818972cf03a08a5304a6c0c40cce4b97cb782b0c88a3a908a50932ad822354b671da0b235a951a0e6937ed548ea42a182b1dfe21288a06b518630e22e7129818c388c645b89740d1b49d4a4d90322c977f85f618a52cec363c159f2b))
(k 7 11 0x61b2439cd361839def11468e75e8f764cc421f1d5b91d73b04445a646dce25e4c67aff64c5439c64cc5365789b2365d91b7bb9c2634d1033d4a828cc53ac961be46193544430e6a246535d0c77ba231d468b9186795e830cbe0f6c38fc0d0f1865ec45924d49892284a349892f40af484b262a18e5056e27a9aae5ce4f52f156f78ea058319))))
(br 129
(br 103
(k 7 11 0x25ee75ec2460a1e4d5118c9ce444e755a9434e368f91910d88b9cd395b0c47e0a2dcb18491f438559ff051571d2320ab939ff2b82add224148d1831921e82a3255add4a2a48dc14a5a3a2ad1b82c64476321fefd46e0b1f2222a5ce2a60a44488c16332b61b44304a33f59229697c75a63251d8c88c9176498669d2e3e232324d32f987291825bbfe56f5)
(br 105
(k 8 13 0x1253a424ac368899236f98081315299d5614b4141636c374c5c465fa314b92b46898a9923e4a4548ac365ee71113a52f9d8ed3e5564449b618d11870115627b598dba62e404e90a56888a94b3b2add311058c6d8652bb461897c6deaf95b888c348d846c44ed9884796e4cb0e2a52b449a9f230e223e511478f95bc05cf371f282a2261882932c3978ed3e4b113f68c144356282c3c2e49da9449b0da23e5eb2f5b9292c5051365c87111a8f2ac9961b145b936474b1415723b51d4449891e5bca45bc144762a996191d4448dc154ad10445868f2dd564cc05cf2b1da828bb8b89894aed1a25c8d152c156e23c749329b1057e96f2b22e16ed182aec50451a68a59485296ed182c6d871f)
(k 9 15 0x4da374f88a2e0b73051b8f89b86b460a14b88c35190c135a36f56488ca03113049ba2ee9558f70f72f46cfd20a1fa2665e5b93751b258b0d1119b8b107b949fa4c6232b8791114d5ba367ec7c3f6d20f6b70e2fd9f9416096707b46ade9b2b82b449a9fa8d81334112b4d95bf4536572f8792f129868536a31f4688d62a8cc107d4c8a32c51ab714612f292665e58bf592f50670c6358c53f87aa34cf179b91b16e3585466a46c5d57371416094b26c52aee9b1f82ba5fec31116192947498af67a4d51118295c75ee287292a228cb794a0a545da58cfc76cc45c92f50dfe11a956185bbfc4cb0d9225c5bcc63a4bc4d8ac9254acad873f0a7a35864dcc622c586852d0c294ed56ae4445fec50a541632c1105444e65c94a7f851cfd363fc36a6c488f65588d1b5373130482a96861573f4bc9b26260ae45593b1ce0aa509fc6e0a1232905d2c65331868991e49fc163a414b120aa588bfe56b725e8c89b9284951eab0b6565051dc6c265058d929444ed92a6e6e23cc12221ad158ea64234ed4a90d58ca48d91988982182529cd6f0595b0da2234bd17a4ed822333b5b8ab5da9414b2f5d9194bc9ac957b091190bb7ec5d4a50d253f4b728d7ab911e9783e64a993048f26a88a2ea310d5dcbe9e44447d3d0f17b2f95b0e02e7)))
(br 105
(k 9 15 0x95c5d1b4748bac44096e4ed1d8d8818bb542573947daa8dc144c63623a81264c98f9f2c5061a2a88c7c23c6194ab795852ced098fc6e0ad10a6569fa296c3888af13f4090eb96a89dabc6aae467b0d464d42de1228cb75cb5461c45058fc048b90e5b99e39cb7a790d16e67ba4f5ad8b93d4e917261a3c2e6027a8d553dd25310568a1a415d27ad6d561863f4e95599d364040a68705343ae602d50d55c8f962882ae4c54290d0d55c98b3d414a6404f533bf40d57ed6e1a33cf97acbc3f5a233e02485eab70a522aadaac27cb147d4ab7829154f48916f016a81ce5e33ac452a3a58a027aadd9ee99d894ac41b562d5414c51090a576c460a7eb4439cf9444f230ce73e43e586d54a91115e275865cb560b0116ef5959013d482d6ca51ce6a888c04f561cc43a602cf098cbdeaf90f5529f245e6230c58cc474a9474b3c16f2f7abe66e1cf318f92fad8c3324cf090a65eaf926267c7c7c8f984880d7e627acac7c8d13a63a1aab9314cf848f97ad6f027312f6aa0a3e58a3b452987056888eac4212cf295625cc15d20876aae6020a53ccc42de5ef97aa14416027a842a5ef57caa6370f)
(br 115
(k 9 15 0x1ef311365c9fec5095ccc9350c30686738294324c5b8a1bb582737fb44425a2a31212631b6a88f8b98dbf4264ad1154c9f25e9ce364bc7913231a5488a1e664461aff628304e644abc6a92f8a92f88bfc7e9020a68d0daad3f5aa2f4a0a2a448ad3f54ad5848468a53057b6117a2db1125ed546a24ad7f828dfad55cc7c2ac1fa738fd144ee3ed5528d51827c94b45578569faa515e4163ed55c9050b782c84415ab0d1334fe0b117fcae02bb0b17ea0a3b444c16364cd1b05d92f3f88c3421a7f8d929475414455143d2e2f662fd1113d8889ee3207742a3636f71fe5d87ea56568dbe58a08d51c7cff22211a4ec448fc14d64451909da2c7cf6f723a4bcc187850e7eaf0a5aea630f888a5a7e99c444fecec12dc5b8ed609293fe230f82cac27431bb4319fc9c91d548ed474e72b7f854a2a2dd0f39cac425459e94576c7caca8b0d8289aa7aa2c7d0d0b7a988d8bcc5ef1b6891f04c94a5eb047ba19314548f9fec135d2ca19eeab08a9f2810ca44bfcb98faec305113f52e254529fa4c9ac88bfd5e25e991565cb044168b1f222ff5d87ea94bd41420a9d889325b85ea5d83534346095d41622ff87cae02c3)
(br 123
(k 8 15 0x2e4ff20a85136529017f91d3f49ca96ff7aaac16ea5306963a474bf4749fa29582838e9370852dd4a2bcf74b10e8b8c1296968388943286c11a2b71a27a88cb1c7fb46867b16e609f2466227fa6e1e10ac11825294518e1edfe8d8f8b7444a2a361ad1286294889eca1b5441897c9d19358a51e47ba1b0696183190c1a59531f4dc060a1114761a8c9ec5188e8ff8f9edfa434ff45d82f5648434ff45d82f51aa46582a7c043d8fd4450ac511145e324ddfee955817da331294c53b450d4a7f94d889f24d5113b5316891f163317a8f96294309b809eb4d14f7f9438bcc51b0f085608a693d5146f6094b1f435a2136a54346089b7ccdc609417c854a6e9b1f14a1834b49cf34380c1462860c34c53a5361326a89b57d830d314e99b90d1f2c52227fba6b6ab08bc35199894d7c917262531fa8b9ff5b7ab2636c3)
(k 9 16 0x4047eb24298a54982968343485058092152dea24c225275b28248d0dd2ab12782a3e2342dcbd82a8e0216c2352639a9e47505a1aadd2cf2027a9d2648518d199c7c142993560268cae0abb03cb44304f301a183cb444a8d14f4f3013d4f62c4954d8c118e5d8bb4685da361ad11aa60946354a3294c1358f6534b711ad15d8bb4dd1f0c18798f154dc0446ab64fd3626d8e5d89b2bcc726e26e3e6f17683a88bb5bba60a1ac950f6a30954bd761ed471f23e43e5e6091f43dfaf56489b18b113f4608e663d0c9b8f229a8ad0d4f829210bda1c1583011367ebd417a1ec6746d6c8ed0d8ee9558909ea80d0424f67688638f34b80c44888b18ea2e11f177abf4436227e8bb5b9394bc8baa24bd8258bf5eac92424a9622624ccbc98bf5ea4344ccbc768c19aa8298bf4b6abaaa8b152e6311688b488da6cbc888d5a094d46a54314c12de9a5741ec8fa5d36227980c3c2c672356420bd60c9c2ecc7a5a665f0a6a9576b71aa6798250c4b8e6a5a3d0da6c3e0227e5364f1127e2646f132ab93b04fd0c72ec974d5828894b4cd3f7e97c6088d888a4a833f7ec3c3f8e623576b768c165613a2752a9ec04ad8a530686e908e4796e3f55f10aaf91ab78f94f2a495d7c55d0c4e85b46ade0218e6f2ac8d1c48e93f9e8a57e93f4696dd3052963f9464bca32c44c5635f25298d2deac9143073a59532b809310f99a8f990a632b7ac3e36c3)))))))
(br 77
(br 116
(br 123
(k 8 13 0x42c94a8217b1f96896d0e1eff11196a3250e1ef30b548d0f8888ca2c9f4fc92c3e1643d237f8919295354187bfe5623a92c2c92957112232d2828184bc7e2323129388eb9291d1d7255cc3c6091111b29989d614a60d3d2b8ec65e6b71aa3fc7fc8d56c711d959e62ae364ad1b08d9a8f53ae525ea3b0b8c896bfc7fbcc92c2c94a172b87847556475432508d29582444ff42d6e25ca12352b58b4646cf080a963624b0b092c0e9f1b23681c7c4ce2212eff16f4f496168d8a0a52ff4463f4b5a91119eab47c548cf55c6e5a2169f216cf2525586094b0b378c740d1b10d4a52f0b2f91b1530b67d3c94a3a23479a0c9788c7e3217c7f1322d57a9f0d54b885bd51acf11a26a8d7e84fa3636ff22281a525c98e405aa14946c75017fc7e46c3)
(br 127
(br 99
(k 7 10 0x52433a5456e82849a32b15b5263a475a25be1343132264bd84c0467a0a53e461334312644686951325ec05571b04cc759e2dd2e266cf16e0eaa167cae0a20284af4d5202255a3050838e99e1f5014091d1b420e3acf4ca8646bb0c12f48e9825ecac5ec6d562ac6788d60c7c8fc6c25d723056f2b8285d95699094d249546b0455860a369250d0680af45e87582ae646c3)
(k 9 14 0x23f23091a1e3eb513e14ab51bd2343c1431a069711d6092b47d2e3049712f119684bcac176a5286c199c742ee6625e071f828a325c47e92adaec4163f039192d0e25cc7460d3e1eb7031d1c978790f31446956c13463a25e522e452e22b5284799dc3cd7a97958bd44529203411015a92f2d8f9052d41c5622d57a9716a4052d48d0e1e72d11d2c4d5afaaf234bc7d7643c2f90f38c74265568296b292821c44bae50184c8c5052e12e5dc264623b410b9afccc5cc260a21293878446b67120aa0a23015acad6eeb0bb28d1e4b4fe40d1b4b44b636b541446a0a80a87233390312d8d9fc85a6652e3681ad447e0647eaf0548cee304a32930314a60860d3d1f48d46106a55d91f81c1427838a033352c80c8d46256989b4a51063ec8d7681ad56e09fd0e530b09aa970581c7c5a8b2c75119687182842a4275202a197c4b5768fade961112fad438c16072b05f5b83f6ef0b07522e17574fe864b5572b621a752f576252fd85d2c435762e54985cfc86c0e9e52c38d5c4a5054a905a4973038fc8d2ec31018d879d24838e8c32dd5630c459872b4b8eb14f458c175d5c2aeeb28d1a8709fa8e9e344475a284c7c2ee023b97d5c4bb45d3eae9714f2854675868a12812c4524fb1d5d88fb444fcfa3a8e255c5e8fb3f80d3d2eb79184ad1f57ccc30656eb2af1b058aa63623699aee3e87084c7c14eaf4f918799873f3ae56970bb3ae5613c4add67120e664cd09176d191ade0a071278d14badc08d58a2c8ea6448e0a88a625263ad13b898a3ad14b81ce5a8ea653320a889494c63ad15bd0e1ecf))
(k 9 17 0x85bac8c9191624fb4e2225c5c9bc4a96a5cb4e0af318252a5a20e329192e25c52c648a9764bc8e2224af51417ac8c4c68294c66060bb9fa07290bb5298211ec34bd145066661ae60ab731c828772136724a80adc92838ac612525011ab255b86aa84d1a1d1e4648d01046af441a92b191c263e11d91a5c51d6230e3ed30b195a322366ad3e470929e8d869d9c84d1c9fa5c5155e75ade562664b9295bc744392ec38fc15e62367714f6190184a5c3d4e24250680adc94a3a91a021f4d130c4a52361a5c3463ab7a18bb0a51bc756188384a5c4252e5dade57050bb30cee28d235b92e25d2a16f1d3d52b41c645b97626b677586a87e9968ac328b094b8831d65da1cb7212978c8af344514875d814a3b479aa2c61b3f4bb0c4e8b16aa570982c7e16cf07724b4f5591d24a68cc452845c55834f9484b982304df1f22b4f5c8ab15695c150b17294bcc858404714596a92af53a494809dd5686892bcd055c95b41656b77598e2ac9f2e468b1c9f8eb3b93ef36992b1eb4321c84a5c23b43b290924af5918496a74339adc8ea0a84888ab58ed310d4a52e1631d46d298f846d7a771a297a190d4a44ca4b435bbac5b9318d8d1494398991cd635d94bcd9f0f)))
(br 122
(br 123
(k 8 14 0xea4ca52284ab43e56b714d50e1e55bfc8d84c9831b87860c0c5cc8e3e2944ba8c3f91b4fa648e8fa86b044f8fd2de1e14617d6f3f9484fad48dc3d334385816e518e32d4bc2c94c6c2c5fa4c9358dc3c7e96e8d84b962b7162fd3a88d405332312e1323ec75833705ba36460c6b73044f96e995ac7dfec313743e3a4658623258bf4ad0b129899294b130e86c1232a32de464642dd072d125345295bc8c508fd5895a264b1608c10e6b1478b13048b142c751cdc9682dda32991925878c32b4c115b298cd0e16cf)
(br 127
(k 9 14 0x1ac8e91d68c84304992d63ea31325a88ead48e9fa9768ac44b84aa34a0ac64647491ac56a64aec162772dd32304b7688c91465bc8d76097609e4325829507725c4590f68ade8647499ca5fab125296a464ba3e4746090e5ba6460963339ba8e16133a1b244de4251890a932358c749089688b988d122e3b4358c3de6cf0fd2de564cd923248ea524a52a3263f4b12e64a8e1634636c705ab24cf5191d7e83ea431d798970de68ae4b531c5a98e8d9fac933ca093e3592a1dd4690bce3ed3206698b76490f1378ea2a87bcc4c50187899294ef1b18e0b991a5c52972c77e87704748d4a9710f52956c760d2cf223b572dc8fc6c3593721e973cbce42264c713212f239490fa0bf42464865a97528b54c8b3cb50d64b042b8ee4550f4852ef34a881254792250d4f48ea36b510d63929858c78db242356e4fd2f231a615738b256e297034b8296964a636d30e24a52ac963c7c1c44ba069a34c38ad45bb2491a964761681a5e7212e99c75e61322663ab521686a3ac960cdd463cd1b16b1f16a19e1f434dc87b3c474e24ad4347d0d14b1d6090f4342ae8294c8dfa97038a74b09fa754b90f0713f6524cc8d1a3f4f311bb092b7e9d592584f326425e52715aadd62c3)
(k 9 17 0x15d470b64bac4a8c9518c9589210b581a1c25b3f8588ec64a6cdc7cc8c8e91a4e8c13ed0606a31375044bcb6168a894cdc98c8c569834181ac56ef3137216871378e9f24de16b15b85592a43b2490be5a62c44a90ed310e254608f930502879b8ab2e42c5731f064dad0e14ac14a88eb0563374bb0c3066e3e48dab75948496a4b0b2827c94190c7d0e1731f1d6528ad3f52e60cdd62b779c3cc71fa2b4c1162b750c1630d608c9474b14942369a2848d58c256f370a35d9623e55a435831f1253e41de8692c8d82286b10b1a1be450d63235bc3dd618297266c94642dda323086cb52358cac18e9516eb1a1c3c20d6e18ec13c8f9294c94a8971824b93c8e92e8c992c75190f146872462be5a87adc84a5d631f15a1328f60863ab4285d64b906b7438992b45654a64b052a0e64b8a6fd0fe3992ead12ec11d64cce64ba3c435060fd84a5ceb9184cbac8aa3a92c3ce6b7588a13048aac492a12c91a21628d1f29c93940a84c98a8b742860b0d2f3f0c907d4ca8450b456e1a2a514a7d608849fa8d5893c294656090e21268a34c95ba2c4b8f9475424950964b1d473785894c2464c2c1e43ae46b184d1c8a91985c7c5bc3c43d862b2465470b1214654b0f6090912184bac4690f0f09ca2c8ecfe16a35b87325c4959225ca6bacfd91c240cb5d2792e264e70f58cdde6cf)))
(br 104
(br 115
(k 9 15 0x10f3dc3fe5221aff40533230af82861214da1ff29266461eec728c9092182a154b0b2324fe528e8b128cf798c0c1ff2913323156a533e16232ab33dd6435191623dd6f2981ab47690b40d0e0cf8cc2d037b90d58812eb161bfc2948d7f9da58c2c4561b03094cad198190d85bdd6e03ea66820c74cc7e470110d47dda33c63a66030b40d4739091b0ceb4d60213267bac679d70b7b85196e4758e75c2dda2b421d5661886cfd3128d6f290672dcdab1085adcf251c74569865bbb6072510f8294b4fd0f7f90125247d3267bde463fc3fd01a5a0b1f20b2b69855a568fad5d642443cf75b89fcad5e12b4363bfc5abae162567b0b192a3cc516a58b4c98a4a19ca316252a3e6e1ec58a0a7f14a58a3e56c30ff94a4a9887911eb128e6e1fe791feb195ade07111ee3dd054f8a34145cbdd1e6787718e6199e710879dc8f76a0ab986875bb443d8e4f99ef711e5bc0e4a19f0912a518266b30d58c0c26586222c367bdc4367e8a99f059b93f1e461a5498ac4f727e454cf11e8919f0d618711864fd6e9933e3b050f75b8a912b430ad2dcbe93559110ed0be8d9cac4449e41fd130561bfe564a4ed04693279132952c5a6294a92c47961bfc518446626331d86f701cc8552a2ab733d4614ab514ab96989131ca30fa85454a961c163f1b19e2c63633cd3888eb8586d2245599e7b96343878b127ea7a87111471d818ab0da56847c0d0f69ae47ba464b86b28cf752adc8da1ec333e323dc0b59f9ae3b031867599e33d2a4fd4f2373115d4b59eeb58c4411ed323288c0cf75292e11d8192eb730cb99f8b167c165634cc32e5411ee90963294748e9d70b0b57589d21e6989d7bd758616f3f8ec442956a256a523a975b84ba3d864fd1d5cc163ef3)
(br 123
(k 8 13 0x11112e2654242e32ed088841c463345233290af97d1a4961f1b9882b50b529db1907ecfd4f95a3f055c82347d90c149184f91ac12932325e0b1f7fadc1da82c7d6e28487a1aff85b1c82882cac94c6482a32c12c5e643cff859230f25093546a1b0f11a2948d94a231907fcde1ab175b3c44480a36464442e4f32543448e02ff1e688cc4609e7370ce24b295ba168d842cc5e74f15d8893f4c5e71f878f3216275e7351e64b8b718e86b051b291062052e13a835284a58ea514f7998eb746c446396e5c879a94cfa7bb632137528fac72e48d8ffa1c044cd37888b723497a188d8dc3437846adca56386f10a975c83eadc63a347e9826f206977fc7e0ac3)
(br 127
(k 9 17 0x222cf2464461ec71765a8f369c7c678cf3b887a2a88b3c7ea22c34b91b11b1ed57110fd69c7ca0895aae2301638cf186679dc6791d3f51161a5c264a4834aae62c18e860bb61a80895aae22c71317689194395d247e8b51d48da6cc63a19f0f2d622b73c8c7222d3247010eb2ed9e3f58f1f43d2c1faab3b45aa94996999e34c6992e950fd409da2ad3279618ab0993cb0c132798ebcd6f3d123639d6234a5265a6284ab246cf0a167956eb21e12e8d55b0d822accf3ac4ad56c30c38fb4e2209969c7ccf0a58fb1e3643c23479a6a0253657230a52645361a8d40646cf12e256993c886ca486a641a49986a034d2170f46b0d6e23a99a36b71a71f79c842b5a6479235b84bb0c5696e4c61ecfa188ec2c4ba22c334ceb9b8bb0fd3cd2ec31113ce6e21f113cd2ecf21e4b881ad4977999eb7958cf16e12ecf7e88eaede7232224748eadde6b509f338ee4443abf4f34bb4e3eb103ec4440d0f3f9769761879a5d9e3051b0c149c0c97079818a53051629b23305764bb0c4b976cf5b85290a5db0c9085296e8d889fa11e369317630d6e7e9f58e08d294c133c0c971234f89948cc1438c15b92ebb176cf16ec70ee5b87d6394b1e67ec0d2ec314a589232d53e2d479c8cee162fd162f34b8a52e58ed38f89309761d0c4984bb0e86c104bcfd0316e63ccd8669c461a0bb91a66c318e5d92b0bb46ccd86c11415743396e63ccd8669c446199e11ac35b87d63c6e0305)
(k 8 12 0x3ac44642589415d85ab045aa954611a58cc448d6248d471d8188e9b42063ac1206a514ab98284de7f11414233412c6624a452ae63b034bbcc4388929442b066e4dc44c7d2e47d3f24258cc48fa9440e3ec12424dcb98fa5d6e758ed1fac30892966ef369c3c76852c44fd82b1c2c5059ba1a4742eca3146c78ea3484c163e16e519768d26eab1431f6b30f4160211158c249b8435324dcab52b06462ac9788c05d60b112558c25433712b88812eeb95ac613232668d8a33acbb25e3e2dd1b3ac21288d5cebb3a8e6f1911b9b897958bb25c4bc763f050468712c4954bca63e2a44bb0439adc8eaaeb19bc3de6cf))))
(br 98
(br 123
(k 8 12 0xf32f43a97a759233ade63ad1b2221fc8f92c0c75bcd56e71195e9237387fc041f33385a47252029955b1c39ceb8e881b9e2212b75bcc48d72bd0ab2f616102c179c7485a461d4f3988f3a7c46322831b29b2314317b2375a06e7444286eb87a46f980840e3a88911369111fe5cc75824c5f2f38fadc3ce6a1470b3cd235e879adc225e7378e85e854a1cbda797c4bc3c9f8885ba371d1325185a9ce5f25d6e3fc99a189912ea39bc461a3fc2ac8d9892f110b58dbe43b93e9b9ff2380879b9c23622b50e754a1454886c444fbfd6a9911140d6a1fe5cc8d2ea309912e818e8e7132b5234978884ba747f93ab57cade3ec3)
(k 9 15 0x146216a364bac3254623b031f287131818c32d6224c5f260a8d6ef326e4450e1b4c1182875b83ca7a3e642b7758c9444f909f21e7af369c3cc72068a8c1518c92dc64a1d762bdd62f48aa643c92a0c1a4a6547236382d4f24a82795c7725d46c92361bd46bd698819a6571dc5a8eea305f5d89bad546b70a32574b40e9a07598c8dfa28c4ad2e2297619090a348646292c14849555a64252b50be29a94d2d219ba656eeb0b588b4c3b9923252e146978884bc844689164a8d6ec38688fb4c1957b23043c45a623ca325d86222ab2f45e848d1b2f9e5569963d2c4c9863e5822f45b93363be6372180bfc40a36172812f6063fd29474b98687c8ff4cc06421330d3e50116b0310d40532ad1867f9f31b13216e2dd0329264c92631d8190140df3251a6619562524ca3eb72068591e879feaba5bf443d0243cf98fbccf2222172d32edfb230675dc2cf3132569fa34dfe858d330e3679cdc1d66746cf35d85dbcd871f438c93e44358612e81b0cf7111027c8619eceafd061a0652649f288bcc7e9112230386923808f921afd17680a1b117f90d75a652ae7))
(br 128
(k 9 13 0x1764848750d6e11b91bdc5bc3c16ef7469094bbfcab5ebac91885a94992169743c264f2294d52f52e2947ba65432317a849213dd32ab7fb1c31c5d98ed526e236421bd46bd7fb4c88898c8dee43d251a647e4b110bd176999291b84c8dd648c31daad31568785da34d5918c769a6431cbd8d81e642d36ac25fe1471914b4847387890bfe46991424ddd7252329b9373988726b219189bb1d470985b3c7b899206d56999e0a54c99e919470b1aa4cb4d8e40c26492b3e870b2766793219ec73fc2347967932d5a7c8c33c7fa64f2294a1a1a994acac52843a648d2942767951b56971f5d88cc0d2320631e46872164c4928696a9f4354ff31cfb4391837c95410eba0dd63ea31d681bdd7ae71ee8585056eeb0b7758b7354c121b1b1831f2872361bde0a0975d8972858e29aa32dc2ae5ac161a948d863a95825b84dcc799a8c52adc134d286b05870514625d055b8974158e28d1f18e84c6da61a64ba8d86bd0bd0ea3c9eeb51339b96e7b8694ad2f0561891a5c36a2a2f46d8da1c186979088b102c321e2b3706f4b86f14b4bb0cef1f69b55fe246fd16a619395b81e66b09569faa51466191f1238fb0e7242c51c8c8f88fa8e46c37e9031a619c8f11f4f81a1c919d6f723e15f3747dd6a392af45bc140df1f6988faec774ac90a133f8592581881c34486125acec102a0a8e12bd91b55ceb9)
(k 8 13 0x16251c8daa42cb127dda8796eeb10b6a9053b56e3b58e16a8cbb48c8d55ac743565a29e9fb54c15a8c18cc2c24546245aa5b89ca52d550d830561bdc0ab76b04b77598e1297eac5a612eb5252d34144b5054badc4a8f7558ed5a834ce60ac10f72565a34c972ad62fd6181e69a968ed5087babd6a4e52182bac0eaa30eaf75a8c14860ac30ae3b91f4ed054b8b5aae16b6b9bc850ed36abfc0db3949421d2e4a88736bf5860f761adcea0f31b2dc1d586a311b61bde3a1a681cc481c8c40d2e919d70905b9b65ac3588a18898db0e0a27a8ca631b16e4c4eb51ce4989d7252622c64675ab5da2bcd32ec949bd032364a64626e48676d37f8a1c8d29758ff2c4948de070913985a4648d1f4add64e5318d894a56eb48e06ed1ee98a421d41d5fed350ad5aae7))))))
(br 143
(br 65
(br 98
(k 8 14 0x1fe9921c11a9156860c2d3e4cba42649f8891d3e656f7081b0616a35bbcc45d463fd0f7489ca8c45d15519eef364bac9194614674c8d6e325d63fc50c844ca55cebb12128e163f4a37f83ad46af07b519faff6488b91764abc1d28110288a755e7fa7de648479a55ced30fd15ee98584b976991ec1768f1ed6a950d34abf42164b976993cadc57976918b70eab50eb0b17a5dc8d2ee97f8a92dc90952bb7392b21e42da63e51157a5444519578af69ba5e622eaf16a4387ca555ef304ca5d6a23c23e3280a045abfd5ee9758b721a7f93aaf0e92e53e5788ca7c7ca656e474f915e5bc44ff3dd2c3fdd21feaf79badeec3)
(br 116
(k 9 15 0x1177a856c26468ca0acf142828b11fa990fa56ade46162529430521223ab748d3396850cce0aff67aec28b0b4788123a476168f529fe12585c3ca0c15723d51d23aa085d82ae58225c82a3285a8c948e65192eb7232878ff82a4aaf67bcc43de612d31bfc5052987bcdaa21679c3d7a1094b52e25ca0a1d6aff5d88ea12b12027fcb48490b508a346c8c6a92e42d0957c3c5dc659eeb03dabe160b527dd71706f57c2daa276a53ac5894aaf0812c55eb9798858a5799d6b10a584aed9e22282cec2e60b031ea41511505454a4b995851622ad2e676f31094897256840d05ea11e568ad284997a973411225cc5e7e4147aa65171ea56c252e212ad075234d52663aa16780fb458295d476832b4648493ead2521d4b694499a0bd54b0b5bb4c2c447a952e12b0520aa55d95e15e67d5c3d54a8f12e0b982cad1929a4ad3fa0bd54ab7698752dc1fcaf2c6a5a5e5615ea5282a5a5e1624e85a5cb75dad45b8ee448bb2bcc725c2bcbb529634bade570510b2dd2e12eb763977237f85b8f72309f2de474b7b8465ee27eb769d6c2de0a16182c9ce62bc972dd1169cac1ce0a49d2e4155e26e3d6af4d09752b3d5b08f5060a7aa3b3f69c2de645d2321679886bd6462d5ff4d14a578b12be1a2d5ff2922e948ffa6846d36461e7458cc440ee2fbfd2e2f45ecb4b54fae458842e1250622a56985d26b17283111624c91a282a6caceaff5a888ad425deaa58ca3dd6c3)
(k 9 14 0x12a4253e17b0981b3c2946ac25036792d2ae55cb76ac8cc77f8d53fca51aa529ff6773aec16f0904ab3daa5eabe167394153431cb7a6a645d946bd1471117651a422f4c72ee96d57fb4c5d851bfd7a2f5092641ec9f296998884e696ff7cad59eeb08b9fe5bd2c84896be446d34479ff1da5c2d9e2160a3a6addfecf5d8bb0f95a8b52ee4a43582cf7585b946cf13f5bc2c28d6e2dc997ebfda634c4ea6e2d4b17fb3c42e6e28cd340dfeb77983cd6ed331c42517a58bb4c8ff9a881871246174b486521d7211d61dc6f858bb7f96f4b7c8eb216799d72d0a32ee532310975c3d62cf56bd413e7bc8d1742c4f8c6ff3cdaa424ed3cd6e638589aaff0ad3f54a1d6b114358a5c75a8c5287d1bd47016ab9d760ff1d6e751af4859ce3f5feb1037c2cf35788b8eeaf25c1ed2f017f9090f6bb2161f67675a8dced516242d091633b6aa064548bd35fe82885a8c45d2e4ed0b51b544b90ba6c16024842961679a8deab769885a7c959762c4d385a5c294b14ba14739ec39d4a1daeb4fb040d390a0a977f87fbadeed507ea5cd37f869d6d2b738d52c5d68f0b14152e257057382c61697295a62954b7badc698eb484b14bbcd86b9)))
(br 71
(br 105
(k 9 15 0x578cf849d70b1418491175b9c4a88daf546ff04aa644c94ab57999e099a6c2cf35b90b3cc57cbc4a94c42cff57a6592534ff16ef312594b3d5af50b57f81ed5f0b3cc5aa12536a24153d3d877224829ee02ff12e529d6e76a88dbfd055e8d50d73d1aa14a63a574d3fdeb2f14d80c156e1ea75a3a5e8a6c060a9d1fe39e36858409aaff75a8c95a36475290a34d5061675a9586b90674dc61a5dfe1fac33fdce186ff39dd63fcf339c75873ad4bd4eb0cf23cce71e61d6c3949153ad32ff11b7fb252a46cf31866492f0b0777f90b212ff64bad46c505ca95fe0eb5a9769f79875b1426a28e229f7590552ad4798f382ae5ce1fe75ae439d02a3088d2dfe20a89858ff3b51175abc7f9e61ce6ba59113ce5639e3628d0531e1628c51cdc7fae44269a94a55d6a56190b3fc8e9da13246d4aff3ccd73d052b0e06035d35eaa58589487ba6974549adff2f06d115398b62bcd67112f014c88a85d3dbfd525c87f96c8ec2c216a68ec8212b8ebcc8ea130b35d243e93d2ea9ab952c156ed10eb4f91141482cac8490982c0d6e099296565dc144263a40622eb6190167851cf6af111469024ad3f4c86b13294a0b2b52b0c829272831d4c8996188ed04991eb291a2264b53455e61973059f94f1eb4128261937848534087aa65529716a68877344ad84846a84ad2a5ea7ba69112645063a88839cde134d0916196a53d413690268ca44249a585022e42fa068268c154ab7099528997a89149c971ce1214256c25761ea9393f4ad2ea561b3e1614ab505ad1cf6408bb4c9115284094b0b1d695ab71161abc24e3ad2ea561b3c30cb98285b0c32e60a6b9584450345532c35d81a240a96baa2ca43d52f4120a14ac388a4b4d141282549ae7f1d85adde6e9)
(br 97
(k 9 16 0x2edfe3ae1e790b12dd0b415fe7986ac350f75a5c879d62367f202eb2ec4aa0a9713575a16a37fad44b852b1c7ea8c82cae0226b0175b9c28ca581851a95e62949ba2ea3759033cc868a344632eb4b858bcc5794a58bae1e16225d4b030bb67848a956e1ec5caed2ef32363f8b11494dd1aa58195e11c6f45c4cadd7649c819ecbb4bbfe0a20282b1c1c60aa32b6f31155b888bfd010fe4b98e446c705528528714b99f053cd632b13a25505528a531c8a94a679cd62425471b09aa05113b48d518519545ca024a9fc4aa354a234ff2230943562eb73b445195e444f95a99246e1e1470b12e1f2993c89929a4bc44f94a931216973e546b50b74b95e2557646d46c97f812f2f081949f29512ea37fad44d4ff2056a4b8234e248a8d92af758b512b52d1b7ca743f61e2d47cade96970f94056aeb73b1439976a585bd36c679858bfdd614657bcc0e7375288714a9acdd5eeb1037984452aaf09a514eaa575a5e322ec9ba8c52a5d03127528a39b8de2bcbb5b8a5256af06d85976b74bbcc5196e052c9d032be568d91c2c4a52dce65195f4b20737468a32ecde16f2b4bbfe0a505191297aa828cc2c294975bc149b92f112065790325b634b837a960a32b3fc9caf40ca58b781a5cf655c39c9e361334d132b70b725a7195a06975d9392063bca4a587393a0737182a6d0616ff10b2033521280a948ca9711578470df4110baba2e4051193d2c4c4e2a6a5288a5aa0a5c2c4a5264e629852cf4c6202a51d5290e629a64ef377fbad6ae9)
(k 9 13 0x16a738f54bb3c3b47aa729f1a2e70ed5c90968c2d8e16af516a41562d13cc40e1220ae97fc6c14a9f84884c1460a13197493714b1d68858a8458a5cc9296b57ac2d9ea31aa3159285864a5dfe315e60ff9b9379c868ac45cb5696b51092d58ac95185894a9a87f8999aa22b580ab429673c44971cd6a1ce7358b44e90a5c456a304c90cab57a846cb509305d2234e7111455ceb1103409034054a26a8126a88ac4cab568a8d9eeb10925a4763264bd4415a27ac0c284b5325ea1cc998b12a47ea560705688284a92de670574bfd9e3545184b5d2b10a92067142dd2d55abfc42d4234468c051a3d48ea6a7fa22d15a8e9474d51d33544632cf18ac9758a12225b8f53a5feb513d7ab24508b95a8b968c148c8ff5a8ff648475fea115b3adfeb5748eb15b82bfda21fea11fe3e56eb5325ea1a3055c96c22ac97f8ff688ff748a11f2b527ac97a919414d55c9bc4c96a264b11325a9c464a55ea3ac82bfda25ca5de6bb)))
(br 53
(br 104
(k 9 15 0x48c9752827d3f82a5d722dd8e3d48ca0a4a69717246b720ac710594a36f316225d6b036790b20a798ed41463c761680a948598e4056f0913b8590525c82a156eb973a8c284e7608279cc88bcd6a39d2d0f388ad52e246b111952d238b92943480c452eb521680884ca5114d494c2d6a58b9d4628412352d02a367ad55eeb074a5c4f92f057f843c8d05101969294463216246c3646eb0fd4b88e962975b89712ea115e9582bfd9e1fa88a0acf2dcb916e474fd2dd421731d23afd4b82e49554a1cb70b94489560a469f12a5ca5e0aff79aec21af74f875a7ca36798e14af35b851b3c274ff4fbdc4a5eeb791842d8e5ba8c7b85baedfe638b73dc5bbcd729f079aec86a8d9e28c9f2ddee1ee264c15da7ca58bb91addfe27cf742d8e8d1e62bdfe16f4b7b9be0a13279ac44cadc1dca89fc4c50ab7ad9432de9659d5b2b73519e3bd0c46d45d6a373b0c295d63ac79a0aa55c905404f30f33bd6c40696adbad8630c52d86e7638990ff1fe82bcd72a50f373819d72fd4bc4a94a5c9ecf37fac52e1328bb0c1ed6208963a8d870b0b17e95a0eec34cbfd5e1fea53b4849ea213055c882ae54aa31057f8f53fd4230d461298ec2d051214e4feff20a4a490d35057fd254a8d1ea1b55e5283f9c491c05fe991724146383e8ee92294a69a5734b7f8ad9ccadbfcb979a5d6ed3)
(br 92
(k 8 12 0x3fd0b13f1fec785b9c4bbcc1fea1246976abac25dd61626ac8ca1415fe27c7fa5de615a51ac43f64650ca375b54828a32b4fd529230fd4fccdab0173aec1474b2edfe63860a7ca37b96e082b043fb54f34f946f75a848cf34ea1c4acfeb71fa4a5d64d5052f602a373b0c58942528c314a11298a2b4b61bfc216464494a4a44e57b0175b9d46282ff0eb4bdce35451c5dfeb10e72969cbfd46bd2952e42c51bfc51af44b8f614723758eb2543e8f6977fb555e2948bb54b11157f853667058091d7aa8c8094a42cff3d88dbfc4752950505428a59cc2cfe9d0809eb0b1f6820bd91880ab4f5a6c2e121a4f30fda7ada41545b092b2b69b0b8ba5d6ed3)
(k 9 14 0x476964b440d2e2e305399f87d638b581b3c9b99267bcc23a40a1aa367bac246b716e51b1dfe09cc8d414f96e5052eff79aec79825e99858a0a65feaf648648ff4cabd9e1334129a4759e4c84cd0452d365f0b23aa0bcd6ed307f846af6130b40d9e1ab2308d16ed591bfc283236a92328cc752843ccd2328dfee75d825dfe3fdcebb0e792846af61226f35297115ab3dd62643fd763fd8e57b543fdaa888d55787fb548d51b3c7f8e73acff51af4b76987fb1c5a8ff4b88d63a0628de62d50d75b3c678b7798b70e280a84977faec639e628ca515e996784cbfcf35bb4deaad19e638c72d4425fe79a5d760e66aaa49f1176789f7b98ea315e819e61769f2bdff051d6297115792929a3ae1b117bad586294bb2c4c722e30c58b3ca585abda610946616cf3cc22ea3202406a29767bac16f237f9e65aaec1d6972bd9e264a511a4cc24f51eaf35bb4d5a058902f5102af3fc7a9fef312e48e2eeb51b3cc719e0b725e46cf19ec77f827e5a13e7d82bfde6bb0972ecaf678732bca51414693252bd4f35bb4d42e9)))
(br 93
(k 8 12 0x42484b4491ba44347391bd40fc9694d2e5a8255fa8d68b0c2856e212e912af567b4c5b886bd494a3a82b459f030e6508970d54b882abda695285d2142b70d34aabd8a13e2de0a6992ec31a6f568882abd72f30f36888cbccd55c85e8e96a9862e5e697284c957886846a5652d123247542e967bac266a5638a56a894b54589aafd1ab0512f21ca35054a27c698c69521ca36a8d582c05722e4444f954b0c79bad8ae7)
(br 97
(k 9 17 0x40c14dee14c549faa37f87b9fe973dd2c40d270a92c4ea7b7f8f357cac13eff8296a69c6c252294b5a6a5dfe0becfde6d3578528d3415629720a69abd9f0b1294455e08da6a32a54b9a63fc7fca45161a13f4bae8ff48e9b115abac548d32956e2367996e5b11b7b9d6b54f880b9c7f923405ce7b1e67b94d7f96a262ff699cf1b18e5a9a70b057409a6494ed17b0173bad464a50528c3f5ce7f9e72b07197962969a6829aa3fdd27995b51c2c7f94a42494c35aa79886ca426d344069aa514d4a61ad52f54951bac2c5fe7b4bae475886badee3244050d75b9d520f6ff1fa950ff3dbdc7fba4758a5bfcf7888252711451a3ac5f4c87b3abfdd2b54b8ff1113f4e94b8953a5a70b0ff5a9a71b4f85a8b574a7d6e10d3dbdc7488d5b8911d2973dbfc1ecb57fbac649a6f35788912ac925c7b83e52f4b7f9ec69c6c3fd922bda60fd7cbfd2f0b0f94b95e264d31325e91d4b4752f5d2977f88e9e6ff64bad46c512f91a0a28cb781857c142c4a6972ddfe2a4972dc82a02a3738f340c639035ba343aa963fdee3dde64154b81a5c2ddfe2bcb73ceb6d30975496e20b4b1ee80a122de0a4749986d6d46e73d879adc182f70f72dbfd3e0996094af311aff5bc1428c995bb4c82905529324350542546e78d8798af67c141d2a94f95e10276a2546d385888b9c3dde64c8ff435d297132465d2a5246548f32652e69a7c4c919748e969abc8c98a444ed7b83b52a4cabda6494ed23af34244cc04549330d73a8dd6d1)
(k 9 14 0x970ff509d2af16a3fc4057a73568ad16ad13a4202bd749cd3e18a5ca5c3552f21222315017fbdc508ff5aa1e25e85af4cf4bba47c9923a50d678b5325ff331a25c90143876b44c57bc8c6291943d72f357bac6288ec15a229616131304f950bfc4b8b917a4cb16470b638ff0c785ae44c5098da16d173885cdd231173fd0b9b8b9344c591ce48598b4b085ae5aaa108ba24912758ac975a8c798cf3ce162b462af4425aab9758bd2127a9d6255fead2c43fd626aae4f61d2c517a2d5d26898b0917a6889562bfc5a992f50ad3443d532953a56a5ebad3e09f1d2cf33c2c33cbd569aa3552a33dd2eb1621a2b10d1889ab4b7f8ff3a5d6314d11a2b11a30517212eb96a99ee9859ec4442c57267c2ceb74bcd5e1e62bc9fd051d1224050d3f55e7ad3616e91323c96214557a12265eb0b74ab40917692146963318d848abc2bd62282f574a0b2385857a0482bfca1234913db444146a94d85ba4b110b749627b4887b4eae56e1a2109adb55721eaaf798f51fac51624c54d6aae5fe7b1ce18a7b18b317fc6c7aa9a314d14245bbd4325ea2f58aff29862c2453dce5bae4344995bbd4629a27a96e2e464b1476b44f53dabeb70b216445e61aab9315fe17aad3453e344799024957ab973bad46d3))))))
(br 71
(br 149
(br 116
(br 105
(k 8 12 0x24e0a888a535616f310b2adab0f04555ed530de6c715f888ad9275f829052222949961cbe064bc84c443694a35484a4dd70587888a824ca0b271524c8de41613151055c8997a98684888a3a99202a0c164e970d594909828f52bb098786f2228ea645647db0c164ea58589fc45152828e8832e60a2d622474972228ea951585c9de6b702960b270be93bd44769e4764f095b849e0aa561842d1d4269e29b0b415114764eb724e4bb0de64144169b1120a4450979addd6cf)
(k 9 16 0x49c5cd50c1354c63547b4190f2d526ff3cc57847612888b182a2a2d45867ea6c161683939197b8a0c243688d2d446aad4a1ad5b4bc444154a56cf74bc75fe4745056af321a8e903266730da4696a9382b04415fe21ef7109414ff5acccc63fc9394b7fccc87bdce61ff33818a11097fc1492a130f15f2fad526d575adc16b11127051aa82cbd6e16b050e2971115a8a982b542647d4260a535090a24c8eb115aaddfebb01625bc7612a107aa128d4756f191720f73f143155791525d6f0579b1c2a4939524451d5ba0abb7f8848bb7a9feab1ee5da0e16424889117fcb44252e24e973dd6e2dc7aa12ad63c643fc41c9d6231c93a5c8b5bc15e61762228b91179a5d6222e8ea856f2d0631ee84a4c8ea22f35b9771922e5d884a5d6222e84a4c46962f35bc15d6cf2322c4419564587549d2ea582a0625c4696b091359bc144b911213175a91112e4c8990e2b1afc9c389729bc5e0ab712724e83234978284464e9ac1562cf758b523285a5c316968aaac454976ac9c475273ad2e49c45a5e0a12782a5d62cf20a58b1c3acb54c905222b55293749c88a133f22ceb27f0b4badde6222a39115dabc8ea22b116252d5e4dc20d4a57c5c8ba5e6a14b1725dfa4f4af0de1fd06a51fa25e9a589d64e11ab12644dcfe2bc939fd06a525d6f052063d460c2d2da3860a969cabc33c0e6e14b3f5171b18244abe2e25b4b40c7f0fe3aaa28d3f43ab148193fa0c2d2eab25aa582dd4aaf99856e9b05938289633d759278d9018588920217682992c4938715bc149baf6120e260963293542c56e4056193c161a2eceb1019a98a56c75a9a959396f4b14b4fd6e1eceb2964e8322eab14d5ba161f50938a5c424ab4492e5354b3788ad5fec3))
(br 104
(br 123
(k 6 8 0x435ceeb1e6c7105738ff8190523282ae442e32a53fde6b70e74644a5ff05818a53fde643460c65d6cf)
(k 9 14 0x9792f82820aaf29586c707aa662a529152960ab785852b0c979152960ab787b4c1115783fc45630f61bac4b81fcd33692e790b5529114252eb11862e52e52c164e2b4b70d384885c6493842d5b5984b4d2aa50a550ac425d6e5884cd873729e42d873f27ea6c9d4b0563bcc888a525e3a504a09425ac767a2d562292445625263aa50d697828bb7584aa7a80c9c88a5c4e55e4b8c15dc5c8e982254b188cdc1fa88aacf23b529157114a84ccbd1b2bb111694ba62fd58c3c9a90f2bc60aee2e1568910155b0488911a6a964e49c7f2ed2e264578fe0a22e9fd1aa525d6f0561bfc618b14ddea2131147488a3b198183cadc49d1196ac410693ac54ab5162c37991d2c47989761cddfe17658cb461879255771923a4bc954692f8886b52962b5758c312e2956e848b7444959389749d870318e27ea7a956e25cb107fa7ade1216a58a0e4e11ac725cb161bcc93888ac4c1818b179846b049392ea524e4bac58624f1b153115d84592ef30e24a51141a93032ed6eff82b3c4760645e0246dfe294cf3cc8095eeb34c5791d4f54ac30eb7f9e630e066b978cf07fa660679adc4556ec30ed5c903618a5c6c61c45feab3c9414a4579fe2bdd611aab26ea561c442ad86ed4a822286cc4cf455870316e638a533d86f31564450d61bfc6784e90f46c450d61bad6211d1b582af1fe498a2a959f030b9529272956e2959ef318226f1b0ba5a983275291b305fe3055e0b552c6cf314a3ab0572ab0b51e68d95b93a16b75295e1e64f636a55cb4c25582234609d55633d620fe46a32c13cc96a1f11528c125c2ea956e0c724e7f52d6c8d8abadb048c8fe5bc5422c939fd4a44562cf9b860abcb138b0e0ae7))
(k 9 15 0x3054a7faacc714a7f8ff55b3c7faec5d96e1cf254247ca22b567bac85888badced30b1638ab73856482a4dce2a5fed50d57faec12d7ba5c8ba84e76a8b182addd621e3ad6ed520ae76988e9da9d1feab16e60c147fa5a2de0a4c49ca36eb73ac58630c75b9c3dd6e6385a92eff21e8bb9d86a51fe698d3087ab69d97b0dce7baf45a9ee2bcab73885b9da6d50af266ab7387f183272dc4b582e76187f9cec326625c9d61addd616f0b16f0f1aae769c1602b90c37f8ff7388a8f375adc79b1c34cab5c9d61567ec0586e7053696eb3cd6e5d986ff3c85c9fee70bd63bcc649761ce535f3015bbac15ef3638b91e6af3adced321e738ff0eb80b9d6a25c4bb9ceb5b8eb222ff3cc73c055ec3978d331c3cd5e25b112827c846d352d88c05fec3086bacf91d679a355e2227cad494a227cabd86187113e556e74a917324f317ac71e645c43df2631fe7ca3a733cdd6b72020816097ae75c8f357aadeec510f18e142a0932174912e652b797c2da61771730c1927f24c8b9ae5e21ef907f2ece6499865cc5d62b7759170c958adc6996e648d3284b9131699429552812f518ba168aa12a11fac958b1de620221f414c67a2bc98a02b5978b5182ab10252a5c3f52eb15cb0dfe40d173ccff206698b775cbc79885a6582791fe859a65285dc2d922ecb57ca5485a062ddd63fcc779ac475a06699e63cceb20618ea5859d6d39792d1327cad519216d34a87f9d642de72d1fe81aad62ad678215274188ea53198190d75b3deef5)))
(br 155
(br 117
(br 116
(k 9 13 0xab3ddaa0632ad83058b818a6897556830d58ba8cd3858a31aa6307f4ce2e948449a2c58eaadfeaf11a4b8a52ac9723452ad6162ac85a5c5886124a34b5848b52345d0ee2c6728a92ea58289aa9a2353582c5c4688d94a4f0d0609632782868a344088d68b15571d0d1948a5a72d18ec2dfec30ff4c9174748ec2c80a34d32361dd23051a241439c7523195293d151469dd1923245e0aa323a8288cc162e475fe1648b20616ab6090d45c11b098b91511b291a31d85854a7a0fe8d68c75feab11786a2a84846b463aa122e30d17b088baa53549e7b0558b3c2d5fe23214e17059990b818972d5e621285929475ff331aa252f5464ad85c0c4c86146902f35591d1094751af3030d051a1dd330b2324141bcdb0b50b043cd2e4ce0acf3982448b2354a4cc148c9174cad44550d20b17466b613258d84f546616976181fd5b87bcc0997a95b150a17ac969a464ad6a919a085a932f5948a0942772831912250a82f58ec2da6b7)
(k 9 15 0x22ee713d31bfc5c499a134d7fb4cb1162829da39c42e4a84a2e5d1bc588b1739eeed6aaac0d37fcf5aa588ed40d3382adc519aa588952c5da2de0a3b4b127305355fec308188b7baadce4a484c7415e9185cd4816184f5e72927a4be131d5b84bd6f093dd92304474a6a65feb739c94a3a7fb0e1ac516e295fe295ce2acb71fe7396ec382897adc9a8eeff1864bd6ef90ee8cb9d8a1a63e53555b9c8592f7cadc529324948dad5f2cf56c043e44bd2564c5c609a6588589eeab64c2d5e43d86324c334c870649fce661ac43ccc38b9ac298e6619a630cd3ac831652175327340c4e82ea2d325cb0c45b4e5e1ccc358c2d6e163171a622b4d528ac9b48d6491558c2c10e51c961608769ade2a28cb78bbe4609625bc74455f216af90775ba6484a94b1858b14562ead67bd4808acca4ed818f34954b08118a5d3b64b59858c17f855bfc404476961db25acc2cff55b9da608334e16ed3fc564b128e16465eee7578f32162ac978babc26a8ec96124d6022b2ab28cb1232a53b606e73fd864a51d42c94a3a653fc10252c2d46c1119528c12548b8a585a8d56c32168a93946cff86ac59ed1))
(br 105
(k 9 14 0xe70b74bd0b81b544e4fd558a3618ab2de3a14d849866b1028b087a4aa30b6abfc73a064248889acbd7a64cc5e639c7e843ad4c388bfe1ac505caadce1565eabd0930c5785d2dccf84ab449daa28d7ab9858bd22ad542c5c86b08b5cc55aa1326b16aad88d2dff0102d65f1b7c8b7819030cfa5c242553d55c3c5a96e266611f50930d8f1b798f31fa456064c51d79aac16e3e93261ce435cbe2a116619326b8ed2dfe30ccf3fc1e6a5639fe132ad67a5425af95b8b730d8e2528ece4fd7f8b514a4cab59f4b125438c92dc52b0d8e08792a859f5918e458d616aa50c752b0c4b50952ade9a16f09325290c32de9aaed062a2d44fb14b77c8ad67cbe16f511b619da0c376ade060a561861c54a544557037388b0b54f9865b89518ea352c6c88909445ce4f49587aade612f5b8a561a2c4a5154767a2a488c0696ab7f8ab0ab2648343adc7f84cbd5013f66a3fcc3888c376a242ddea1294767288d2d2f7f861cbddb151da475e63fc12ac379b1c29b294b52f43addeaa585b446a82ae22b78183d64e07a95b09a694d47533274b8369528e8ad94bd62a212d14648ebf43462a8ca3a11a8eb4652f552adc8e88b2528ea4a997a8a524ead848a561b3e162131129452ad45c86aab61288b1c2961e1863ec74972323d6528ea9616b72365696e30e2224af5223091171d222c385b3de6e9)
(br 97
(k 9 12 0x52a3a5884bc2e82f30b540d16558b52ae1642e0216a8b2ac4a56a559292c52f0b7abfc1db318d8305570380b9c40e323d61e5b82be222bd0f40e5e2031151c2c0a3a5c0622ab7f87cabcff3cd1b0f955c0dcec5082addfe3fc4b91952c3de639e062bc11b0560bfc233111db2511ac173c0c40dce222978791d7fbcd56052c651a82956f311d445e60ee064360ae78d82ad124649152bcc4ca2260956ff08d52846d2780a960a1fc55deaa355b3e16d10a311a25c8b37ac43f916379271fca346853584774652ea58291d2348b27e8d9fc468b1305118ea5d568190b22d1b157030fe4583d67f0b4badc2f49788a0ac722211623636a524e88ac60a2c44191aa528c529629785b3de60af5bccc8bc0c2d66681a2c475173f897316962bcc59990d0d64cd1a4c44c6674d628ff1781aac5ea1a40cbd3388b1dc9ca5c3467e9999e3a49c528fa535eb295ac2dfee9)
(k 9 15 0x4bc64a0a7ca148e8e955b3c415a20fd5cb14d155b9c5c8af182f762845482b064e8310560ccda224e7fb440a945ccdfee90ff99a4e7bbd59e344f523a0c75ca945c9fec18091d425a2e70695e9fe20aa503ea9583193fc5697b09748e93f43a56263c25a2142ad050c74ea4092d4654a1d592c118e8b91742450c94a6285162ada2b1096438e67fad5eacf51c2c14ad184885c55fe17aa5424b9172c5162889da8a94a1dab949cff60b45570317217331295a22160799894b031fc9755916d122e8d8ab46cf91f220e0639c2d0e1928b58bd443c730d697a589388bc3ce63fa94978590f07f52c0c8194142cb1c762e4b517475fe97558819192331d0e70b87a9452dfe85a5d16e95b8468a35ecc414b1b14b0b5185b9630916e58ae4a545b44415721cc8925c8b46e12e906b16e62be62e8790916e529630f458a132499a8e36192529627316252992a385bd58e42c8da16a30b7489fe8b1625aa1252e3225c9f22c5896aa385bd43dc68a129731e9627e162131b42d4612e50ac425e12475febd23a4ce16b745ba59ef3))))
(br 122
(k 8 15 0x8ba584bc751545d56146ab12d9fa5cab96e4742946916a815cca52f4b12a58a5f0f858c912a58c3c4f4ce52e2eab8dbfc2dcc985bdc2c4f92dc8d16e7fc7494a3b198191d1a3291ef2523a92b24618977fa5e7bcb4528f72f8a556c6616cf0a5c5dfe156671571715642d355ca5e1e2c42ac952e6828c993175d91545c3262e25cc922abb938b987ac56e1feb51931512f0b0c94aa5f1967897c2c2952a234a597c642352a1fb1745562c90c23e9a2294b124cf615a7914a952c5162b4b91e452a54619154b51d494e6b185c3d8ef30b11f2324b51012e5869785cbd6e42c455034bcbc8aa1a5a9928cc9d9e3cc4bd2ec318a5c8b958ade1e116c912d4a52539adc4b51985b3deeeb)
(k 9 15 0x139545318e8609dcad94a5a878c182bfcf708590f7688b82addee084b54ed8795682adc4b9565a92782b0dfeeb2163b505619293fc92c2c7f8b182b0dd6e712912b1121652e232d43c848af28e96c97f9ee0991eeb55b986ff758819feab30c0819e56f295a93261badce18681b9cf71ce4258e7b8bb2125c8b97badc4697ac717687b0e6243cb731e2af308192aab30dce4a449d0f9ea5f1d5b84ac3c7996ef764bae32c50ff678b952c52b3c528b55caac63a0a0fe4bae4ff2bd563fc84a2e92ae5470b7390f2ac82c6c4bc2c45d3ae71064b8a355a1e28c97a59cec5618b70ab43d3561bfc49c61c654ae70e75592743ce761897a2c4eb0d6f051f224eab7f9cec503190f4ccbcf75b8b712585a064a946ab7387ca0cab39c73a647c84b54b39e165d055a5a6622b567ab5d7011864652729606207052362c48ac061e2e45b92e7115e459568dc060ac37f84660685b3dee33c829feab2968d8a5678a514f49cb6b93fd570314623a55a8cf741496c054a3b451a0b1d3fd8267c2c7f91722ea522ec180886c1636c37382c61e73b1ccf16e55a441ecf25896e5a887add562adceb91ce55b0c6398631cc32dcab5c8475055cadcc34b905127829eeb724e87b0c3dd7242d2ac7528c367c65e604bbcd0b61c3c12780c3d86ff097c2e5a2970b12f2f2068e9da2ae23278cb3c7f84456b2d0758894a445831967bdc319325889525b0121f632064452a5896c43e4a4b5291db254a94658c2d560e71143449e23012168191180b0488a16b167857e3687c24ff21e7fc3443e6a43e230161b9dd6d1))))
(br 149
(br 65
(br 116
(k 9 15 0x14a2f8939dd3717685a2c42e8624cbb3d87f799d475a7e8597d86ff3dc415124154a25d167b9052166ac3c61c5da617a1093dd72636a987170a92edaa19d435e90561bfdd65148aae46a9292e4d575875ca4b9355a7173dc62893ccc7f61bfde6af0a912739a94b982885c9c5dcfc9bd2d2e0de57c2c8ac5d0f699ee0829fd0b9b9727bcfc5ca2e465eeaf1ee3dc4c9433f2f4be23aa13690916b1147449c7f68c154a22282a3ad10d28eaf52eff79adc6a96e7b9274550524e7f0c317261ade0a16ec3888ab04b5896e559867f84cfc60a2a8b911267059f9eeaf7988287e9ee46b115a48d322c5414143ac7542b70f725c25e3ab7918af4d527036c75424bade0af30bb2de46234fd12e712bc5cade0ac313a2b51a56c62cccf72ecf62ed0f448b72c67f0d25362ef70995baee46ab7fb1c2c55e5b92716e559275dc243396e699762ecb793a9455976f51a62131749e0a1a6b79babc4a886c1562204d55288e8af46d5d56c3858528b757aadee1ee2bd1a3f88d638615baac63a4e21296ab42969a82a3aa15baec4a896a5562093055287745c6731d56c37f86a9febd116244a58b8d3849233fca568ac46a9fe26e7fa5d62c3119ab905939febb2524651d7b88c90969d5e2e11b514d44bd0dfeaf7587725c94adc7aa126190557b1c4153a4648cc44688b150c158f273dc2c58e42458c9ceb30d2e212d3212c72129749d6f3710991852d6f1d508bd18e4ba4eb110950abc998a52c5a2b782bfde6cf)
(br 104
(k 9 14 0x829057e9e6ff61a5c162ad304f35581fe0a12eb17fc445c95682b041fe0af361b9c699d645ceb1faff618ad14a7b8a150cc382b05ceaf1ee34c4ca0ac3738b1105589057eb0c5694b26291ac43dc15faab7f821297589fc589091830555d3c30cb9828b184cfc2228eac52148c49d2d56126b12ae0aff79b1c30d565d81fe9961aac4caecaf0ff4bad4286c342dfe29606434ff75ac6220c77faac7faec46976294bb58bad5a15611aab82b0c559ea294c314286abe0b0b04786bac24e6755c0c252af75bdd82082bfe4e7bad42529b9a4a50d2ff5a8eb4dc813fca558a5c4b882a5d62c31fe3fcc358b1de6cf1152947aa0acf8590543c2960a58b3e060b958c0c2e4af50e16304a52e607057385290552d9e272cf63aac8e8a54460a1a4b929562475112c4a6a230567c0c29b212c64682911069a6c8d0567aec3c82ea9488a9a999083fa5ca5222e72169c9fb23588b1176990bb3daa42ee7e972c62b741888939ae9aa582b0dfe1114164e7f22242d2731c529fd620b930d82c706b42cc72167f60c9e0b4f0be14a5097da6445054b9373f899424378b9aa9430563cfc48d0594882962979b90563b3c44428497a5c74f218e4bcfd3318e4bd2e424251d12e6791152ad49fa0723588cf25d3340c2c59f27126294a119d9e2c4992858e16d033f852ac45c9ad2f3f82bfde607aca50d6790d415ff03232828734a54a4142960b4f5c81f643057fbcdeeb7)
(k 9 13 0x2f42f5d6af17a73b4c7f8eb1aaaf3fdcebb1a67badc2bdce132b716eab7fb1c6395684873aec5b9175daad4a2ec6ab4d5e2ac86a4288a46a5aedfe2230d1115abfdd6cf1a62c58e1dab1162fd738b13058634c24d173fdd67babc2a49712eb15d8bb5595124b211d66f1238bac55ee76a8e740c828a910558a5dfec30a6a530b58a062c60ad35b8216af6998ebd30c5e9fa1765594343d870560b9c699ee0e6ab0de7faec698a0a5576af73b5469852b0dfe354bd1aa5ec85ce7b899c2cc334e0ab780ae43fd76052bdd56c10b17fbcd9e3fc3fd563f562f3638a598eff18e18f1d7fbcc3fd9e3fc7eb1de6b10a555bdd6e094ac5fec318ef30f33fcd60fd4bb0cf3589eeb75c8d32dc2128b9feb179b1c3e686799291fef94a9291fef990929295ee3cc63adc3fe46bb0ff45e86ab58b3d5af507ebfd863acf35789714b7c92e993cd6e12155bfc4abcd8e2dc5c95e61992fd0af60860ca4f97e8c32be22222af79a5415ef9809ff21738c90eb64bccc707988d60abcff73aac3fc46abd5623aaf79addeec5)))
(br 98
(k 8 12 0x4056a16a55a54f9889fa2d4ab3ac919015a9567574b0c5c976202691ee7f929475fa7991d60ae5562029904cb261a3ae02324f90f64bc452aa90fe12b117faad86e70d32edce2f493798f5060a4699809115052a13295404e6ff55b1c202ab1f2c37f8b9156ff30dce1e430556e9798f93cc80b9c4dcb5284c98485eb9e032f0f9818e73985cca5270f0a12d69a21242cbe0224c9ba028d2d5d2ff75adc5d8e93248b9fe244c6b775885af4ab698eb0957e96e2ac9774bfd863dc224c1558ab235a6e90d361a55e6af)
(br 116
(k 9 13 0x3f8ab8590b22c5e886588fe49893d34bd85d4572c301bd17052ac558b52aea25361905216971feab798ff172f312e415fec37591716255c2cc30b15cbcda6af17648da64dcbb3cc8ea82ff28e3fd26d57584a537354da3cd172fb4c7f8ff3ce6e80bad5a29422d563060af31263554230c8b27487a4e0aeb0be244da0935493b0575b4d72b71ee16f011fa950971fb05589233f55620a975cb0dfe30c69abc6195e508d32dd730524e49d2f1873f4bc2455871508a115f052ad2a16f055cbfde6c70eb608d3588d357885bd448d62ff559761115494b0511182bcc579760a73f4b8bb558a92c5a70b0589532d4b858a34a9558b11561c52f4320288aa60aff618f31d693216bb1ea13269295feab1371ab01849ea355d6d35685d85bbd5a70b14a579ea2c4b72be12f304e4854694b8ea9556237052931d20a9a8b78ec25e6ff126414869ff1d3556e5dbad42cf)
(k 9 14 0x33c212cf528cf24648d4a2dc90c2ce6c77faac678d573aec7399e21ed51aacf8495ed317a7f9ce1ce7faf56e1a72511b7cad50967bac649a65d83265e7f9acb11fe58bcc90b4d6e156ff14a216a53c885a952a3fd0b42562f3638af2ac5d9d681b0475a0669886bacd640d62b716e579096391d7fbcd9e34c1cd337f8b71378492f85a943fd56b179b1c434ff4990d31d7621729698b1163293e481a16a52065f21e7ba96998c12c606ff55b3d5af5061bfc3f5861fb175d96e2dcad3f556e752861b9c35b4d7a0bb7395661b0430dce69887d04c32bc7fccdd6b78285589724d76e716e142977395ed36a857858a84d363bcc799a6b707ea5dfec37a87f9ecc705092eb11033f4eb94a0a9373aec20ae7588af6ab4c214ad117262ed4a9263b52ed573aac4b56241582415aa34d8e252fd73b0c2acc373858a0a5f1aa42d2945d03589b5a63b449942d51424e95f0575ade1ab9))))
(br 116
(br 117
(k 8 12 0x4647f858ab0fe7ba16977fb0c355ee21c6a986f7859331055890542d7a415ab6b06097a7f82a16a38b9174846334428309468d18eb143591d425173fa6685af4949174844bc758a4851d68b0dfeaf21645d1a295051a51d14a295a256c2c8b9a28d558d1129475a30b20a85c5d462162169791c257a22a8294c85a2ef51174267a48d1d45deaa110d45532147238481cd1a328d2a38bab44748ebfd0ba1885aac919fe97299097990908d84c5c426468ec2d46d15888a8c182a32a51052990b7aac4589195282963a46c2c578fe1fd1aff55b4586cf)
(k 9 17 0x529ea2c5fe1fe8b21e733dc52852b45eac12bc3f8ff29516122a5234a157adc4493b475098c858a85ea4247ac5d5a16e7ec748b96f0908d5b88d58bd5a2a385b3c2c4a5458a52c52e414f557858a2caf6889722cab08b5b88b156672dd5f330cf9992957844ad64e2533f49d2f0b7f82ad9f11156ff067c451618b11465572314549e2208da6bd65233c9f928448a633aae3a28a8ea7c52b3e330b7bb0c85845a5dfe2aca591627d57111194fc2dee0e65ca5c7f4cc859873f2de4f8fe5350985c0c4f8296129f40cfea58304e615a68a94fe4ba7c25ed6a5cfe17270e65093e1728b42d2e13b131476668b2528ec2ce611a859cc39c7556d152885a1d2760c3c81868a9468a5e9628c9735882a3abd222ad0a599b45162f4d1207231a2111b6ccc7f468d18ea9556ff5b84f956c309f93c142acde2dc39aacfe246ab4ec91d6d3f090f79d85c9eb4b1ef3b458a5c650918a5891af555c3d8e068a12b114a9f93851ac5fe12ea52c58612e39c9c4754268bfd6f4b093c24848b168c3d3e1a30f119569430963cec8c9825e8f521e7f21e476128d588879cc87cecff5ba2c7aa5213a9f93a3a3452914b19475824257a28c9722c43d275295a735b825e32a561c2d9ef316e2c49dadd9e27688ade0652cb7212c713b2953e276a55bc3c2b6122c4b787b3de616a589869f1aa61abc2863a2849f9391d2e42664ead4b88ea52f58a8fd4644651d50bd493a2ead09f2bd0223a8a9fcaf2230f39b454ab72c25688ca94b1618f51ea35612ad5bb3e16d3))
(br 104
(k 9 17 0x8b2bca331c5b905608c10ab528c182adc82abd461eab12b482b04b7157529fa7ba3a3f6124544e54250c7d286662849cc36af590b7a189d205434b16af77aa8d9f0b15a1fd460b2876088a94a7f3fd6f032029188b2ac4cd16b77f82a4aca8b2388a2dee0a526562b70b14c8a53d493c1582cf14a4c982f785b0c2233b5b876ade0640dce3f4588b145addfe18658a7caf28c508509e4a31095093986ac62a146f552ade16d304fc65ee6389f26632862ca43063a79415230f2528ebfd6e2dcb528484a1ef511a8e93e61c659e058c3d3ecf2ce4f87f81adc16309679ee13e5bd6cf7162cf87b1e763fc7bb0c186c116331879feb705b9ee58cc461b061ec70c1528b18485b9630f7a91921eb16188ec3dfecf4589f0c1879eec30a33d58228c8ea52b114682c654ab71271cd6a5883e96309073609631d3d5461fc7322ca35b8f72c586cf858989830f3fc52850a1d058190f1ff03399313fd163f88597c7f51adc27e661fe4e17284c2c7f81b9c488ada668714d99c9c449ce124cc7f618475830f7ab1d56f310b738a32b43fbcc81a02c15587bb0443dee7fbcd860f7619cec157812f4358ab44350b5794b2032155b0458a323053946a2e4e4a5b04b1272f785a8c08b0fa4f85a8d6a4250b588b161bcd9eeb)
(k 9 17 0x5b9cc1f5095ea8d9f0b17a5bc0c6390b5e9ce42d9e45d0b5b8cf0d61f546bd242b77fb4c39d82146e71feaf5e850ca1a4b0b5abe442546bd67bac42d170c6ff6a88bbac769d6252ed81aadce63812e51ca5faff1ce1629712e45d6243a8dfed569894a0a76bdc7f84fd0deed561851ccd0b2b50321681b9c8590b8191d14b3591645616d522e61916b17fb4d6e08ca5aa5304414bd9cabe1627ea31176a93d28d7b0355b9c528e7608973ddaac30e73f47f9ce85adc42dfea35e8b716f0b216e7028cd69790845a8e2aff6ab4c2bd7a5598630420685c957aa373bae02b91822971742c55a16c15b84fbccc90a59adfe5648ea8e16b7698264851034d3045ace47951c2c3fd463fc0fa8151c2d6ed30b124b0b45d460792963a7caad82eb1f25b927588b716eb18784094ab5146b724a8eac6161631d7fbcd9e0a30f98b9ad6e3f5564fd334245bc3c8bbf562f3638ff10b69adc42d6ec304fc3c4bbfd861431d0ff35a94b15b88ea7c87ac58ef35c88785bc5d0f7c82856f1743d62c70c72dde6d3117589ee162733dc2c53ea38590b698a53e4b17584693b4f9f228563091212ddf24ed6275c3c3b93f0b79b3d5af51f245ca35e9921823dde6b9132ff0f756901609e6eb080b05d6af73885abc25480a8e169f080c4546ff10b2b55ee70f54fbcda617a5594b23af74f823a9ac3e96ab7abcd8e21e739fe2d4ab156857bc447b8f74f9eaf36194b28d01296f540ce71823067a0be4fcc4c15188798e871f245d82a37abcd6ec5))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [] [101, 107] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
