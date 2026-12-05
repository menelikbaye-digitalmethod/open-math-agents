import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H1`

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
    (hk : reject3 218 g 4 3 3 6 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR115 : Nat := 0x2000000000000000000000000081000020000000000000000000000
def rootB115 : Nat := 0x7e000000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([89] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 106
(br 117
(br 134
(br 93
(br 131
(k 7 12 0x772b276a228714e172accb431c252e119425519da04858959dd649fc450f1f0ee4252e109ac9db3b43c3c51e127693f4d9434fd3b8ca7c24b593888ba3a212959d98ca1a766b408794b62228f2542642af)
(k 7 13 0x12b1578cc5c1e45c95547270933b94e1c45b256630715e92b5c9dd3e07d58932539365324e2a47d2e5f6a33789942ca1c0cb5becbf3f1da8babc5460aab8a88b990963052b2a38b19ac2418d2a4c90eeda1c3c4ee322434708712ce231d66871f))
(br 79
(k 6 11 0x147271629b0875a8f2579c4838fb3c9078489a92b889079e9e493c156a41d5e0892ac9c8ba4e8fc6546b924e9593b8fb4c87a0627ea725e0eb7)
(br 135
(k 6 11 0xa1d1c16f2995a4c21c97ad92b5392b49858ce51e0b195a9d255b9252d48e95192a42a7a1c148c9a65b89aae44bade8709043b14b79d882d456a4a45bcee1252e4a2c5db07)
(br 86
(k 5 7 0x8717c2de62889628f1115455983a131f049c1ce250a22af)
(br 58
(k 7 13 0x14226493909460ed9b9f7394388524c549628b5b85ac145aa6cb116e4c93649a14be15269a56476d6531424dadc509722dcd3b99368ca8c85a3a525514c521a38850aa5caa6530737cfc4456a44c4cc158a2d47928d7258a3c6995524a4c96b518391d51e131f0ed4da324e5198b888a434789a562924ad1d256b9a8a234b28e84c860eaf)
(k 7 12 0x1173f10aa12d44b9055495ec51125192ebd14e14ea32129721253ac453aae3e4fca928cde40c8fc648c9a73916249cad1e41d2b20e9357841d1629d0a51cfc4ba131f083a5d024aabd7a11f4cd0c4c88182a3d8a83))))))
(br 125
(br 140
(k 7 12 0x2769389ca2a82cad27afa3c29e762728ad7e5613b0593a7c9c9522b905499055d94e04f88a5282a4ca7088a52874a90544853cf53ebb838569dabb29d473f28a9aa5a4d44fcc19ccec3b6929add5463b49acb5620a788cfd3b9ec7c12d5b502498eab99c876ae53f958ed305270ae49cfd096487d2b4a8a7eed2b65b6a627cb5772f)
(br 136
(k 6 9 0x4f49d10ead256b90a35691f4bd7625f2d5c98c12a6723e56126673245c8bebb9789515a4a8f24ecd63e494b924a5452595aee7e9b053cf453a6b312e67ea9)
(k 7 11 0x27ea90a154c5c5159313206176ad2e49d9ac945488bcfc49837c5d772f62913284c52e4a3a564fc949309f92aee4f05047caebe8f8a0c7c5ecc41c4798fab66a2b48b5489f23c4495b2d938968f214b2da0c7d8b1526e4167e15a648bd5dc965e283498f85dcbe6b09)))
(br 131
(br 118
(br 74
(k 5 7 0x8cabca912f2d25242e4a4fe322924f21e579952b96aec0bb9fc64ce29295a5e5a46612c9)
(k 7 11 0x9f2bd1f0714650212eb7324bba491909d25e92b711da48889c67a11ec98c9195caa4bb2f17685a325493d42ca98b929496064bc8c92c1cca96492f5d9dc177638ccf6928709b2dd2d454a997856c0c3a96f2b1823c53a45d24a9479294ae1e050c55925cd255f1308ad255a1764596422c73389153ed246d989724bd3b10e2e93f3f45e32b1))
(br 132
(k 7 10 0x27488ab45dcb51d12a52e4a5684ac94ad648ad13e37cc5255e8bb10abd5ca6c2257a274bd928bd4b57225ca49e55ab7064d2e5a8e9254750f5e897d2457c5d5ad325e4ecf34e88aac55a4ee5a09d40d463b19)
(br 138
(k 7 10 0x90cc44b692730a15ba326992162a9c4467a2a50b2a6d398931284a942c9888750b4e92b513d466060a79eb15199091f116a90ad4793eb708f56a3ed313747e7b19a4d042be160de8927aa12b5a60bb4511e64cf45791f37282a762c5c18b3d2b4bd458c54acacd265a10ea5284992b44daf5a61a6a52d4a1242c50da34d19a4ab485af55f25)
(br 130
(k 7 12 0x5098b212565242e8df3f8e862af45b98b1d90a9c4ae1e9681bca75bc754223b3f8c80df2ba5c4c43e5690a7ea76293f2973d12e53af443d2f2d5cd0487a3a5089f92b4a61f3d2932d5cad423262a044f6a26f8e8972bd764fc5c2d48eb04da2bd0f27cf22f4a734cc5254909f53a16a22289609b42d53223ac14993e792790f3982758a6921e9f9a67d78897a7627e8f2d136126af62d2c628814dcfd7725)
(k 7 12 0x1a67d11e57c4c9eae44646527e519e9218ea9c4394e8989f4a52d5cad44a85dcfd034389d94c942b68a52cbb9695323e57b4c544af5d992a99ec5c8c8c54a422d2b315e95a23e94ad494a43419e862d044a95a2b5a62549da963212a8962c5e5a34c2947da090fa9a227910e1f69223f3b3cd033d14151e1e2054957c4c4d92914a793258a69a5418aa52665a4ec864af1)))))
(br 98
(k 7 10 0x47ca0c4c22e27031e69fa2e4b61627b25878892973926a4f68225494a764b0f8f8a2a731722f0308b1f44ec96524ae830f89bc4409e6204fa3cd3a1512a94e49d3a818e84591757ce49395222c9d22aaf11e22c6f97aa503411362bc8f9587d44bc45754195a32448999cb062705)
(k 6 13 0x23c4ada616a53a3c2732f20da66f18269c3c1aca79c926af9e8a31e4af5e840a8caf12b49ad65b0508926cda9689b10a895ec2484a06a38aba3e564261eed)))))
(br 87
(br 137
(br 120
(br 133
(k 6 12 0x2b4a58aceca10ce8e9d22475d8091d4a52d4e55a990bd474ada287999256d152d474ba2568ca0455d4b4786f519f6731723a3e9d25094956ad48b8f3ae89cd755a164c925aada5a2ced)
(k 7 12 0x1273392b26ca5b152779c14958c929ef64ac19cfa9b2189b12335cada61ec933cc2928b9ac939694992ab42b65a2945a9f64ac9a5c1c9083e9579ecad21242aec8d3648d394858a4ad178c9210de29d024ccac2f5024acfb3909b4093d4c8993dc8da6256b52574145e4f010a5315194587b0f68b4ad4e10790d2c828c5a0cad270f))
(br 147
(k 7 9 0x930ad2c2f392a1e8f08f5ac5a92547c14504ea92bcd272b12b8288723256a5693809acb0a5618250ce4ea4150917a56ba5e617abf28a9a935aeab6030b14b4c849616e9425e62d44e9427d264444eb0d8283e8c669d7451535569455fad44654595d049ac26027b)
(br 138
(br 165
(k 7 10 0x79ce50d3a4434ea7995b610ef56840bcd8b4119221a7577a0e3bc5aba5e7211de62b043586f3b4569f5360ad3c8ef30a64f61de9a9ec798ed56c2d0e1de83ab4f345a844f5412d6be282ad14a616289b23a919ac91a427b698a50f2ad0f238ad456a866b01)
(br 135
(k 5 7 0xed29d1e4d4f73b0f72b1de29c936285297aa724e328b)
(k 7 11 0x42c4ca029b14a1f5424055a8b1054067653e162028f959470fa40891c05333d202cf4d8a3a6e9c90d9dac28121683a849187b16a4c8f69b9dc06ded31424c88ccad0b308994ac479264c9430b0933a8b5284fa325029b218ef2029b1d28c919909823b5430b5181430d64bb4569295048cd1ceaef15a748c15058a184a34f632f32da324569e58a2b4bd8cc051757)))
(br 135
(k 6 9 0xc50ad45bbc9ac0424c5064a8f2d880cd4ef3d880cd480b141ee1aef30d2c2421ed430d7784ad02d3828ad4ac9ac66033921a14137cae0a41ddaa9)
(k 7 12 0x17339232ed22f0d0c9869398290538d842049382d043160ac12164167222d522b685bbd0506b8bc1e9711099284a964876c8c28f4b48cea55ca59367b64c35de799191a4751f4aeade2727ba58a5aba95919860222c648f37493d80d2c3a63a45aa60f2126a3b4ad8c88b8590169874a0256c2c9b28e8095ad3ae8888e2ad2429a95ac926a53cad85bcc0c2ad9ac069709)))))
(br 133
(br 116
(br 132
(k 5 9 0xbf4094b0109576a7f2117f270b5ad8bd2b4b5a18ad256333513a4d4815ec948ea021855b37)
(br 147
(k 6 9 0x4344e54940cac82a2a4dd2b53e3a86a644e92b4057a4ae1a28b0156ad424c7b1328f958509515555d5653224c814ec057f25)
(k 7 13 0xf64c85696a4cca525ac8459ec8c92a3c4ba879a89945d254091515d90c954a45423232aed4b2176cec4c919133215e9291164cc555a28692c85db45028cde4e48f30a062e25ca3082b1502a90f2ad15a40a84798f328d0767a95162e290a0440c5dda2850f26e95bc4a2c85331d)))
(br 128
(k 7 11 0x17e82cad192bb212bb251fa1469d90d1415a8ca8c95c14bf789432fcaac1c18a35d5ebb2b90c7423eba9286997b259b8b521b25ac84355d1ad6a1e43ca564b211450d62f9f6ba57437c96b305958a323c5a91d435254c9ed7f2724a9082d64f350a5d0c30cdcf31d1599ac949ac8d5a8c8bb1255e9845e8993dc9d7f09)
(br 134
(k 6 10 0x378ea5dc84414e214715409424fc20c7ba383f2647b64bbc51cea5d8519d4991424c9ed92ed90cec9da861c4a1a78ef1c4b934832a64a176c745f850c943e97695d860b27)
(k 7 13 0x53c3e915a7a3b050a18a8bb455da23aed1431ee7f4f78afc4b515a494f1728ebb67e096a52f14568a8ecfd7e24b152932da591d3c4a4c54929732d2522863a8c9733f82879a4a254b94965a254b94957b45182aa98a12f495cc76430702af1990bb67624b1107d28672799112855b150833e97a648439c41ed16792527d56bc417e4dd74fa76c868a444f111978afcaa97245c8b62c863aef))))
(br 121
(br 131
(k 7 10 0xef18b2b152b19ec486c62436367a6c4753d18abd5392b4991923aa967a2c2131d3d84769290b3cb95491d4952b45d8a455df4b10996a520f3018e8791453cb164a48d2511692cb49da33150ad3c8ad4752d38a3309a48172634b93e7925a84a548aa4a9ea5a878b892cb48c9f425632bd28a4665b091324d8b954c7642bb)
(br 128
(k 7 11 0x1373592a330918a7e8b59ac548c9372115a9e9164f5395dc5c908fd232a38a91926c67976798e91926c568bb8c8cf2ed36790bb9a8bb7ea561323049d2cb652cf6243192428bcf43d90ead5d85b1eddf271578a9211d23f4f315a284dbc48a9e2798e85aa4c8f15d408fa24a4ca05d20fa92a4cf215c934a96c24e0a50525749ee4f2b)
(k 6 10 0x27a12ac12828197bf493c148a9259391d1325aa4b279591d23a1c4c5a7c9490a4e62cf51987853ce24dd0c93a2f1984ba456d4b14e90a333b7491714187a2f3d05729e4693c65faef)))
(br 145
(br 128
(br 132
(k 6 9 0x50d0713226d0215b5752d172f1328c91d3f60e20f4b56875264cf4d9e422cfa1f49d8c95a4da8c34e4a9a883bf68220ebb3c89aaf632951364a92709b40af53a3f532bf)
(k 7 11 0x14b119abc8487892c1e9655c2744d9f6bb43909e48aafc9e8a1cf535879172af5d9093d22f35505fa950619ea1a7883ec662a4fd177ea8c4a96a408a314ba0a54b622e952642fe2e5a9328127a90ab6a59f4d62865697e995d8568419e8695fa64f72722a9392797957576422b49b2973b16acf27a4aca649d0d56a0e4da64f226c9d22c93a657e4ec830fa992328b0fa34a6d471d))
(br 131
(k 7 10 0x18a698efa59ec4a8f6254bd45a9c41878ced4b4a8794d8a912afd45b3c7ea1234d2e426de25745789093c6966b25a24a45d2b2d13d496561e494a5693457893d434b913d8ba1a957e8256a30d8489531642bb)
(k 6 10 0x4acbb4aa5e2557efd04ad8502256422844a5427d151a790288d6453ae440c25fb0d0b917ec506b29d471910fad90f9dcf5fa1328b0b61ae974306b93a3aa32229093b509612c24f993214c9ee1aef)))
(br 149
(br 131
(k 7 11 0x62972205d278cb46485dcf54afd1fa628b5495371504faedfa405e208ba5295629a6f1928cf4f474a0b2d1e2bd908ad2a4c520a494a19e8b55697ad3202fd8ad147485d9536b1d34190853b1450b4e2a544ab94ea12a2b9405fb1d)
(k 7 11 0x13a52ab2e916b9391d8a921127ac8935cba61f0522e97a0a2ed7e49c4be2eb986bf44bdfa4d62a17efd27a1023ca7cb59ac563a4d4d30d3828bf8e89556bc44a97efda281ae7a829f41ae7a0d65f829d281018cf2cf4f8e6952fc2ba3e4e24b5924b1127b170f3350f61e49549d049acee1f01))
(k 7 13 0x1ad0d212778c92b4bb8689e95a6b80c5c20278c942ee2f2d2021cc24a5c795dc868a4b6125253d0d67d04c98d76264a135a048f1ee3b071d28ca1a14233c64a3a9ba9d030d10643c04ef20243440c066e7796c25e8186a02bb8b8e9109adc3486bbc9ac061f3b))))))
(br 92
(br 93
(br 125
(br 147
(k 6 9 0x65294970ca8c8a7a5efd43462c152e5f1e69792d3f497c352621d05232868c58297c86d452e081969fa65519bc36a124adfa4ae1a74896d060a9f)
(k 7 13 0x136ed1da8c92b4be1b4f06f29f2313e524df1f5188fa574514682d8cce08ba3f354bd02a32c4518a7a065e67a892912b454c582fd22e47d114d90595840a7c972964967e8783a3213e7545c4ab3c4667e8798895a5f1927f110cf95c344393e1c4c54bc5e9f2d25e858814449fc2d194d65a23225c871bd372f868b147c102654d8e643cbdfb09))
(br 131
(k 7 12 0x3cc4bcec90a5a3ce4a849da87136538a78ed4da76814b8a71a6b5152ed438930d33f60679a1c9f2f12d3cd0e21d4e0ce9d8fc8498cb11457ea5a79a1d2f1f1265392e40d3b43c3c42c40da72f4ed0e1a7250cf1725aed4a819e5f034ad2624286c24ed4db3c448e94150210f3f424fa0ce811da6d10e7118a7e9f52e26d6a1f4b542443612309230c73b3ec645aa6cf29f)
(br 128
(br 149
(k 6 8 0x1269b16a43e2e49a5c20a974094aa722e25e9724c9b829bc34d2a4db3c8c8e925682224951f60a2056a24e6326cf29f)
(k 7 14 0x9a85465efd8bbcc8490967a1a8bc8c224ee2129729d024392140c26d6a53cfcbe29c878788ca0492a2e84a4e8ea2444a326d24e2fa127d0891de4e8c936794f91713eb567d0c4be3243c69c5c69c8eba46491a1ed39e8c542c8ca170919f038e9092729aa7a28c958cc5dfb6712721d464f882ac62fa4e814b884c74fd8c9274245293e53954d34488ec25371f))
(br 116
(k 6 9 0x50c9b2130b0b595a170508ea7b218794f26e12f312a4f81e62234e433d1264fa9f0d5a89dd3e122571149529425db03)
(k 7 11 0x7d23a13e6f13e7d242a78fc1440d232932f2569e29487a1c439bc8292a9f8b88ca1c95256a709f8289f4a8a8bcd3b43c5e3efd12f848d324669a9c4eea253c4fcae5a25e2c69e97255a71725e28c952c647097e92109f889624fc7990cac9096288b4e0a1123b89f4dad4ed25f091264f936769114856b2b0be5887d1e4849ed3e28c90a7cea4949dc852f4383ca7c698f29567d3e070d)))))
(br 105
(br 128
(k 7 12 0x87428f309075869124750d3c92b36ad410e73448829033b0e647aac8742a9c33cf20cf3bad44095717156a7428a09074f6b25d27685a0457d0a21e89a073d2ecd50ea106741a4a2128ba150e49483a33094788488fc9d0fa0a14414f67937a5492842b3d1f8488f27e8f9ec89a1d6a9b11e21629e771921a7ea2437a6e3e475dea32561ae0623f3b2ad4e23f3b4ac2063f0b2ae2e2829dc7e1297)
(br 126
(k 6 10 0x13b8fce44651f9da170f14251c7458a0b2b0ef41e3a11e43cee1e1032f12eb141656a70839d88ccee1e27697a969728e3a12a6f10f42a9c97a3e9795c5c4ee1f09)
(k 7 11 0x10d13695cb495885509362dd2f1d23a047936b59c9d44794f0f86bbc86843e7ae98b89714242d2f0d3e841d1f1d10e4451ee9087a1d421d5370d5a94747613031079690342c3e92153ced063a410ab14869f0d13626e5e26d9e4354947c4e7228286a068f24240a6c86a3e83a5e3a0889d56aab0de9510d2a4de5aa6c8f84b3ea2e9729e561115050a39cac4356a2d5524ad4e8f24a83a561f05)))
(br 129
(br 90
(k 7 11 0x3a486c148089aa7e1a2ac868d69f38867c361622280cf4809074fc3447c75de4046d2024fc344793f1d4d9e42850e4f90d4452610540a7cb640455d1c49d1d77a4c86a0274c2d2e15c77a1a80c2d473f0ed38a16404ed77b044f89f4764e19f018588ea3c3ca7d3709)
(br 118
(k 7 14 0x875112b3f2528e8556232f7d929475de4a62648d2b7499c95a0e1f6839d2a920e713bcb72570b9f8ef222fb2528e937073390784a5c7d929476263eea251d0b9f90d129a3c4e12a310e7d850ca5de146b73be26c1)
(br 132
(k 6 9 0xbd4351d079a5ce25b91d21486a3a974dcbc5ea4e0ea36d1e324748cc34c24644992eb742cfa8f2429b9d22254f26c51c661a49c937d89383a7c5554acf)
(br 125
(k 6 9 0xc54655d0b5c1632bd0970aa4da3cf30d0671d47e9e51e608a2c44fd4341b537014b95c8292b14f4fe0b197e8851e49786a4c405de4e5017e952cf)
(k 7 10 0x13f42cc11016789f1019dd44d608f27ccf6f33d5612e51c04e985c5c5b93b778ef3f49da5719a788c92a33d426725697b18a524c3da8412e5653e1697077d3e16a39f867c04809de9f16c3898a5bcec7e98a24d6f2b24a1070da7c2cf23bc146b792c0427b19a7bf5827d)))))
(br 135
(br 133
(k 5 8 0xfd3b48e9fa791da5acb44ac24829de404e95a8fd4748ccb5358b8e9849193a5da97)
(k 7 12 0x14e4f9cc50d07779521e58a58a5c22495399ec4a84bcf467a26963b486a0277a26765b1de62952479353bcf65590529c86c244a92653b04a92dc4c5491e2d55b3d91355877aad2e3a5194948cc24b6f3096aa5da0ab2712e1f63e4994eb720e8687524e5aa909329d5223e7d29c6f4bb160a0939ec9c24e7a9287353adc26a975e897869051e6bac58084bc5ced2762ac5b25d6282a9dfb2b))
(br 81
(br 125
(k 7 11 0x1173cc9f0a793f355ea1a47dfb0914f26cde4fcb48589b10142c657a868a93bd0b1df4f0549bcea9b0871bd061bcea4fc665a4450125e91c64195194090b5109ac7d0b98837bce9ea111f40854939224c71f4394e4fcedfb3f119969017ea1a0794fc36be21223c6f869d442e12285faf321a8c9198fa7e9242519202bd119285e622602fd06f3ac34af27)
(br 133
(k 7 12 0x12d023c8584ba63a3a5e74f10d8e85ec26031f25aef0969d50147876a3b2d77d5c7ea1a4063e1d51f271062d4ea7e9da23b093b5d2424b58084b56a76a1dde21276d84849db190759c84292c758e8e979d3c86a3a84a6cdf3f)
(k 7 9 0x9f47486a33091defd10945e4e3bd17212bda591d11f84af5361068ea3e9f9dc044b4ea475278294b49e1225ea5c252780c4c464ef26c5e91f8ec9e0209b80a331d24e215278c936bd8489fc251714e8bbbdfaf3)))
(br 75
(br 147
(k 6 9 0x9f3bc0fa5ac7e0b2b42c5e8b7212bd359052d435c5e5642617012123160a3a50519d3e20a67296829d28f17b2f80bec828ef27ab52171780a124250511f31af42d909a5bf5f6f3)
(br 159
(k 7 13 0x4249d936fd05b9dc047ea0226e0f2b20a809fa26c48d36e91370784bcc4163a4752b7e817c6f829d31d3cc9ac062e414f34056a20dda0df0184c2c51c93889d2829191054ed02c54f867153074183e8f340879a052ac12562572f809e67922283a5e1429dc7e0a677e822291a76fd8fa7c97c0491bce12fb)
(k 6 9 0xe91fa82c7c22f2f959214b6170711f7ea0e2dd0723efd95826295c7dfb077da7c3c8779f5820fac123a9d9f6797e89f4bc48dfa2f5371f84c0480a0e4f5de3ed177e897c04fb41e12f3)))
(k 6 9 0x21aef40416b1f82811e4fc156b1f80cac869d24ae030b20a4050e2a482c7c808eb0b47882c7d3efb)))))))
(br 82
(br 128
(br 93
(k 7 13 0x42c27f1f4d87962cec0873cc9cda4ed275262a2568a2244a98421e4e9d9e66aad01e7173ecb5afa924cc9caa24281ced373d1361e4e91e72f2f92745cf31172658a4dcbcde27e84cec9da7e93bcc8c98b174f86f4bc49caa1bd36a38f892a25192427488951c2c9b67c742f90747d6712a9797c45d9f3bb18a0a6495a9c448358ce899dc5ea222ecf43c3793b2765d21ca32f458439467d0b630a5612fd)
(br 99
(k 7 10 0x8728c4be2b131034e43c91335898fb45d414d48c91295c964e9d12736811cf295a28891848b0614590e6d20621e4e799a88b226439b62aad091a3e957d895d05170a39f8f24ebee4e2467349e12fd1e64ae3e678f326c92a2f2b9796b26d2b90837c2c2471f4da64918abc252585b3c56a3293bcd4650445c5e271d)
(br 81
(k 7 10 0x4dc552713e46447c2e2e4cc7449e6a40d274aab49a90922c4253e47cecb2fd1034f81fcfe3eb713622b2344d0324a9dc9e7a49442e2e84a249da4a84917192129b8e83e8f33b495095691509ea32399dc5c8cc25facf)
(br 69
(k 7 11 0x6296e6f3bc79a6c247153c63a5f1de2568c97c30bbd4f3b22a79a168727a42c9b8e8793c5197eb3c7e87ecbcbe2b49b379de46447c4c2e8f31d62884a26ab0b2748f33b5b90b1199ea3aef1199dbf59f0319e3f65621e164d495a32fd0fd67cf67642e122de270f)
(k 7 11 0x12b3f47dcf44c92b5ba744d62622693a74b59584ec961609ecec9d2554f2b1fb0b3985bcf4fd13595a7689892cad6e9d2dc3c265178e92f21dfa2ad095b8a1aa284c74fd24e2a33b8b8ef7dcf59e1ace91e474c5c44d5533bec3ba6492a12b74e91d4f50b27a4ebbc8ea6d6b03)))))
(br 116
(br 93
(k 7 10 0x24e3ce6292c2c93bec93c0c0be8cc9df629295c55218384cc941a7212c64b3b81cf4459f6888fb8a8b184ab44fe162430b24b039d92334c98c2d1984bb4264cf858a7109a4b3e0e4fd0743c90c25e71d)
(br 105
(k 7 10 0x9593a56841b3e3a21c8f4fd21119486770f76c2c9e8ad8a8990df171428788b90b3e3b0715a769472585ad1e224552524a9d2b490a4aed23290a4b3d9d93b16a4ccac92c2e4f0315a8e92f43c2164689b3ddb09)
(k 7 13 0xfb2763eced9ca567995a444b78ec2c425f60cf1d8588ec2d0979b3c8590924a5692129ef18ec2d9ea32167d8848ad85b3d472703dbb5092168b9d88b3b4f14255627f1d1562da7429e0e799314ede28b629252564acf32d95645c644e92b45c2c8b9daa967c3c4ed3d2b516276f1133214453a09e95d0b9da2c56c245591516250c95219dbb56f03)))
(br 125
(br 132
(k 6 9 0x9549458ab44955b270b128cfa18e8f33e4a23d2a2ec88962c756c2c26ab156879b1c5892a97aee5b1904aaee6231ca4aee32fd)
(br 136
(k 6 7 0x19e3f4ce96aec255fa96b1c4392d49576495461fa5f3bc5d8ce41b3d173f067ab58e31c49a8e6733e0713)
(br 126
(k 6 9 0xa14f43cd8ec52062544792ab163c6443a7a0876297681286921925dcf45dcbe3327085bcd8e106891167d24e4592b96a557731)
(k 7 10 0x3bd03177190878c8ad638c762889a4f25227190c72ed0e2ecf2c54090322c22e26c75090331c2b546818478ad45c658f3b07d9292d8c836a1d5b27588c71163249fbcd8e1b4a95da1c639761de7d2b516b10fa3bc55b1916524ef968779ec4d95277a1c9f0fa6f9fa8e6315))))
(br 119
(br 129
(k 7 9 0x45a4f110a7d758a76a7b211426292116a3c8cf45a86920ab5bd0521157119ec74485da15b3b2271d78885a1c8e95aab15a42e3acf88c94858fd4f6761fa79a3acf458872ac9e9173ba0867b4c8ea2c3ea764b19)
(k 7 11 0xa38e8c764bf4264f645c3c22a2832578a2e1f1321e2973163863a4f1914645517317ebcc554c93ce6253e3a3ccad12167822c6fa7b3e7f1d5188ebc456c544c62a990f38ac94ed6389dc644665a445173187c2c1454b5e24bd478ac4c7895b4b8389899f1d1194f62e1633187cedfad3))
(br 131
(br 93
(k 7 9 0x831e7250957e88b6288ba56fd69a9c45de652c76cfe1634cfd849034fc4667e4f2070f24a5262a849fb1f9da1c449093b52a1e64a2772529c3ca56327e89562a7c3f67a90889212ad2129dc669242c95a429b34e4a20719095a2f2d789da7ecc52acf)
(k 7 10 0x53ced0b3cc08aa9e767395878c4c3b4a262a9c95b3d170f09b2a63a7e82bced6e26517243251e222290c4cca3c4f28b6288b3f445aa59f0322229e3a424fd262f14c92b06b42d166f8b84f6264452fa5b250f4381434b8ea2c9b42c78cad9ed3))
(k 7 9 0x1136397645cc48987922d1990845c4c2268b55c951788c0c0d38bc2c53a4b0f8f879b1ca7a2ed324b0312b4e8a0c95170f89bc47996f9d89dc0c9dc5e7a48d2b4ed1717698bce5e2ec830f2952a22ee629912b5da9c698955dc5e3efd))))))
(br 77
(br 132
(br 129
(br 95
(k 6 8 0x12523292838ba5da4ed3f07958cbe1abb2324464b1d0b1264fa8c894a769586b245a9322ad3a1124095c979254d66e6b42d7b01)
(k 7 12 0xad3ec0ca6499cfb5dc942edda5e88756ba42c55a1943b9c57648438d85930d1325e8ad26593010f39a8f319ca39b907464b09630d3a474962498b15dc943a64692c067e3ec359262edf7252da7997656ba48e95a648ad53d770d0c97993228cfb5ec065e6f21a8c9e61470d8e8e91e492a1ab1568a1c9449cbe028f23a908b7919199b85bcd649ad44ee9e9faee4a9f))
(br 93
(br 131
(k 6 10 0xa5cbd434ec67897a592d3b6c72303ce1c974945f93e9591a770d09933c67af6462f49f33de72125e88a52204c927de73f)
(br 143
(k 6 10 0x1fa9509591a770d098a652a254bd928992c40e6b15065a7ea549289719d2abda4bec21d6a56886b24254cf2328243521979bd321464ac8c4ba04a08fb979bd7b01)
(k 7 11 0x1354fd431dc33c6f5e90156ba453ca786f1deb72f0bf3297b4386892af4ad0993889f4abb5d206f204695e86f2fd332f80c8c3b52a5bd3f74a030b17e4c52912b2d9f8bf2920ce9f4ad3c495462b4bd748672fd2b3f91880a5ca4a022f50d42cfc8c8b126458af64a46692149589dc266dabf86dbe5efb)))
(br 105
(k 6 9 0x5ecbc9f33c67ba467c041932f76852d472319e4a864a5d473b80c7c9095a648a0a771f079216769ab3e031304bcbcde44d1e13225d7b4b8f9012b59f07)
(br 99
(k 5 8 0x9909980c7cbf202cf11f1ce030b0c956c4c808e928c975689526592fb)
(k 7 14 0x2fc86a02cf074c2cde5f90116274a02f367c549797e324b18f9d28585fb262621ac97d92f17a1dc871bc6f1f809150de13a102429ad7b015f91917a56c059f232030b17e204b125f018ac4eae3cd1d2468f8778ec043ccad06f56b25f60ae8f99f2380c567ea3246858fb41c7dcbc2b5f686891af6031fa58e941c2568e80bec7d9d21de03232030b0ad7d851bec1d5464a97b2380c7e7e97)))))
(br 137
(br 105
(k 7 10 0x4456aa941c8ea73050a98e9922a60e47c9cb3e032115a3bc37b3e0e2c433e5681828574b5b7a3c1bd471f2bacf80c543789595d1e27a96b25de15d4cc063ef10ef4bcd6297354bd3bb783aa768f1be8f03)
(br 129
(k 7 11 0x9ea3a9915afb29e143472dcc99d9f425290ced92ed0933e9054c92f7d886b256a4f44996e809927d24a8a96aad06f3585a97c6fa3c370e791625e877d1e9618a5b95e768b06f359011024596a379db1db787696a5f3bc5890112cea3da3c518ce6fa38bf23c6731d269d)
(k 7 9 0x23a64bb467c047da023250145c546483cc7e02f123a648fb3c55b2d1154b496c2dde798a0a5f1580877c2de35708b86886a3a998083261a992730514b889319cbee5a2027d28efb20a0e2ad7dcb4568ad325321928715a9950a2e2a126790ad474f22b65a9929e77a2de2c7)))
(br 142
(br 129
(br 128
(k 6 10 0x9dbbc4e95192cbc1075aa7ca196f92a3e962dcab8b4d7e7f259e8acad2a8c965e7927e51ddea317a4ec752f5164c84ed5c51cfd6abf)
(k 7 11 0x8b1f69ebf13e378d62857e0de1bcd74f13d5fbb4e3071da5a8b525eed50888d3ced3892f50d0713d2fca3416a241d2f90d3e930d151978a8c34f22854655c83a7424e52b7cfc1c53a4c89d2f51227543515fc949d825a865e43492cbd3d3c92f0cf3f125788a1275db3b5f92351ca3c2d46ef))
(br 105
(k 6 9 0x12524a9da8e02205254350182c7c284c57e879484e91de679258fa8e032312e4788fd2501494de678b54965626490af492b3e4707)
(br 133
(k 7 11 0x3bcbf09ba66024b53751ddea31254057e485d2bb1d2404a3bbd47570974860e868a792183a2ced495d223f5d496034b0f25d8ef519012fc795ac7499ebb06f7796b80a8d3210d314f23bd46454f15f877c845b97a4cbc5d34f0f13bdd217e3cbc6035d458bb414a30ce379465dafd6b3f)
(k 7 10 0x3f45d886a658f050995d98f010b51d2ed4b94115aed0cf16abf769c44c96b0149577072c69f8bb8385f9df19315fa1471f3f41e434a8ebb1548492abb3f80c8c808e9678e94b816b1f33e7f01518e925e28c794fe3f0127e90c1d76f3))))
(br 105
(k 6 7 0x13eef1df0d04864a9517a48d32a38fc045699247e8288864a64a09be560ad4c8f15e9bc37b3e4707)
(br 93
(br 125
(k 7 9 0x2fe570721a4650db7cbc54c519624ad8d4b5ec7c2fcb19589ad8e3e1123ea7c808bf38a144f8715fc1e7f1508ccfcbe27eb19291f23e9fac44651195a7ee9132bf3892342c91a1a95c1c88cfc91c7d2b2d)
(k 7 10 0x1330104ac650d7e92f1fb1f80c8c47e02f310da7a3e1facf1da789fa96afc7e8bd80c7ede17a4cba474bcc5ac067f0b1da7ea2a48e5a4552d868fd4b45f99e992d42fccf3892d4abb65642d23908992d44c96a9f25a86afe7f07))
(br 99
(k 6 8 0xbf4042fe56324fd868fd33c7ea6603231de3bc869fb014c84ccb501928bf132ef76c2c19276a651626486a84ad17ec99f8a1265fa146749d476a6474a4688ab65afb)
(k 7 11 0xb18a92f67bec33e2af31fa434fd54864a5495afce978888ce4f33a451cea64afc50992b18ac2c3ec56c1c83c04ef4590b10b48e921bced4ac1c64bbc77bee5a16b0722a83bcc2b4c920277d75165ac2c254ef4051258bee7e9713547e0223eabc064622a8c992a3cfc80a5a193151fb119fc7df63f4f123f011fa8a90178a2c265df2d0c97d86f17b393cdde80cfe16a3)))))))
(br 132
(br 67
(br 105
(k 6 11 0xb12569ec91769f2b70f21e255931326e33e7697c0c96a1a27cbb0999dc3ddae92164f8465033b17b356793b87c0424a86cbd7625ec94069707)
(br 133
(k 6 11 0x45a06ad2ec4fde649c8c92b3f5d8b106f515159f8bb25e6a714455afb09f89925686bb7690f5e828c8eb14455ae90fa225fa2d525113355684fd578ccd57b01)
(br 126
(k 5 8 0x49c4b90d192a325e7e20264c7d8e4a52f5d9194349d97b49176954064efb)
(br 140
(k 6 9 0x31c4d61e8b25e67a8c195622ed2a3e92f45d3556bcca0850d6280ab44fd9ebd9a8ad2f408f015ea04c99dc0c18e5dcb40e2bb97c35624bc97cd55a5052f25f3527e9792f5da057afb)
(k 7 10 0x79b1c3a5da86c0c568e9969da4be1abb0ad748e925f0d81856c0c56b1d0f8993f18f371772f7dcd415a6497671869434de020a7aee5a2ec9ac055ae9798c712a4c9467b21a2d55aab89857202569931f24ca0a5e3aaedf727)))))
(br 57
(br 125
(k 7 11 0x202fd2030b07ea8d0791899254859fb498f89997aec91a762644edfa958fb1c33c23e8e67cee330321a4d427d770d4a93b08f27cbf86d1e4a21a992f49552c5eba486a6b2f17647cdabf8084fcec277618fd2c206764968e5dafc25c9923c955e93ae92025dcbe9327)
(br 128
(k 7 11 0x43c2f4cf9aa4e2f51f33cbf7ed2c83a3e878a32659e49d7f3b16a27c4650aa35e9074c8bd17efd4aaec13b3ea64f22d5d243d070fd9dc7d2ad313b49e8e4f84c9c4b7978ab09d254af3b5f8d3146bd1a69967c0c46676a184c93ae92561e2659e274791325a93a5ea8c8ca563f0b)
(k 7 10 0x28c9d2765da542f51d9d855c74bda1c0c524fd5d9a60b14ecec9dc948c9a676a5607070bb4c86313e715889ab252a2629909f29ce2b113b29e1e27cbf5da55fa12e2774f4fac45da3e83a55a629f3550c3a9932f0d311e4f89f679c69e464b733e0f3b81c348791d83834e0f4b17e6793f3b13e5892a3b5325eaee4625f4720e9f818952628ea3ccf43e16e9)))
(br 137
(k 7 12 0x10331c5f83cd6256c558e8793717e67cee0719202ab856c558f0b18e1268b8784157e9381adc434b60f651d1e49bee062649323d8e1ec405326f4944799e4344a96349264de75202b751c9c978ad869414ed0f132cf2162b5199da3e02d3)
(br 147
(k 7 11 0x10312a4ec1c686bb81c349788f25c931769f0d33b90d56a64f2504d34652a2dc8f9bc5dab69b93b8fa7c9d8bd85a3c5256a4cb3d47011018a84a92e51bf6aa2f64a12b3114701496ba4960611f3b4a45192e1bd772f8688ca54a094137837b06b2a309f92ac451976bf202798bf5dcbe92fb)
(br 157
(k 7 15 0x2ec8089f86c0c4e85f9ec5f90347a054619e40a8cbb5382c4bd8aa8c338f635c0cbb4f87b05fb3e069d1165da9c81a3c25502972065da7ce21015262aa314e3253ebb31c64818815189731c49502a37d88fa5c55d468f80c2c325f62044a9472332602176b13261afd0bf4592e40546147018590d4050781adc5192a28c53a2c31a7d6223e8ca5448d9e27c8f19c978fa8e02d3)
(br 167
(k 7 10 0x2ed0b17649617031e611719818818b1255e7193f5761254c9474ac0da7070bb8c9fa4c52f69891c64d381c342fca325646978bb1763cd16232814446f51cfe1633c9710b9fa8c8f8f391b1c97aedfafb)
(k 7 13 0x9bb4c85d5d034fd4648d25a58d30ef0b46643010fd50e462534381c3469a065d88b1fabb34e970718ea5a7e8c91f4dd4b0ea3cd173f7ebec819764056e40458a630d246f37e887bcd030519bc9f2fe46bb8c867cdd2308b9bc342ed2b076982fd075e9e72326e31cbb8f8c728cbb91bf5f763)))))))
(br 137
(br 62
(br 105
(br 128
(k 6 10 0x99226c245c4cd755b1f2561768a204bd9c94752d3b14f2b8a91d4ae0616a7b4ad0b93a3c2b52b28d6a509328185aa3c45e924ca8e4ecf1239ea8e15d9ea14aece6764ae830f)
(k 7 13 0x45422d4b8a90f324162a325ead8f6a19cd3c41a1e255933d11647ab61aef25611f2b938b12574187c143b477a849d2b8770b68f22c49d1ea5a767ba38771bc4b141a7a967b35825cac47cec93a969d9ed9f030c9a793a53883324ad47892cf495a3e0e0f69dd1c45c1ddef1))
(br 69
(k 7 11 0x454f15fc2cb716e8a8ad3ccf1a5bbc17eb12b45fa1615a873cddea18a90b314ef78b1c478aba4d7e0569824f5fa4d6e07541526bf0ea21a3d8a27a9cc451d30649cbc27275b5d1c94d2c4a52176a1b3b77c0c1158093978af4c9539261028f21c799da3c592a724dde20a588593249ea75b843a4c418ca64a9d8b0f)
(br 81
(k 7 10 0x216f115a4cc5485d5c7796f032428a8871be06404fb938871be161e2ad3cd1d779015b9e481a160f7033c5de1f663202789bc7b939015ba7414f8aa33397791979831a96ef49df651e0616f1f2168ca3e02c1)
(br 99
(k 6 11 0x25485a64a105b5754b87a4e10e5ba84952642de56938184b2849526492a4de279085906ef3ed4225495a6602c12728e88cc0d2716e62ce60a9d)
(k 7 13 0x23c7b4ac498ef316ea60823d26c54e96c4c8b750821e80b3d0e5ba849526423cb6933c876bbcc50e27796ea12029518a314b69360876a64b70b7316567da4c5b86f628551c59e7b0d620e7633df6314cf3d99c33e322fccf2d4e21da8f1bc9319e7b778931127b6296d3b03)))))
(br 105
(k 6 8 0x42c78a073b20a9e97a2a4518b5509d61b392b640d053b6770f1e27688b1ec45c0e1ac9105147355e8b52845aa261a23d0f15b52d3b5ab3e7b01)
(br 69
(k 6 10 0xef1399685fc04c9868628e226b4f4bddf151def156b1c5f90d6495a2f4a78bf53d392aab6325482df4556b25df0309abcd2f10d97d6c79a0f4b49879952771e6549de62cf476c647797a76c1d4f0f)
(k 7 11 0x1de9a9ecab2324ec56b255233d01324ad3c8bd0a177bb58303152404f11f71556887c347d932ad3c9016082548a9e2ad859526f079a5879d2d2a52d52fb0897995a7da665ac711540d5a40486b248a8fb93ab4f22c50d19ee90769d5525a992890b5859117dab65a0bd9cc2c5ec0582a3))))
(k 0 0 0x0))))))))
(br 126
(br 125
(br 147
(br 82
(br 99
(k 5 6 0x47d04406168fd2c969015793f4d53b8fd6456e4a959617997705)
(k 7 12 0x829e66f13539a3c10248c65014e8953a50147abcb09e646522494e946451a16ada082ba8e624c549159929452d0f74ed04a4c6602bd1ee4054116182a0227e829d1457b85f3bcca4ea44ce41485d044ec042990b47cce913989d13b0107b4ea4456505859053da055ec51ee2bca32167b9ce6e4241cc6d28e02af2324d602f747b243984f99c73579051d29f13132a1d72bb))
(br 100
(k 7 11 0x54c64339eea10bf4cb1421b55494fa2773521b2521a47a4b15ac850a1c38a4c7b9d68a15b4521a56913595e929434811ee9f62abc216aa574bd2770d9281c55ead07342a866b0924a4a4f78c919051d862e226b25fc357a115436b2874bc39afc43473a2bdd8a91)
(br 94
(br 92
(k 5 7 0x10511e33cac28d629f23e28e16f30be95912205238ca4426b4b1ef5944a3301)
(br 72
(k 6 12 0x92a03411563991f24af730d1e202bf21a892ed6411e971ce165d880c7eb256e5e829632b42fc3525283017bcd49795b585554ec8c86857cac7ba0a979dd8a3dc77808ef17c97b0e3281)
(k 7 8 0x10115a80a5ca32ec4a97652d415244497f35809cc11e734a8734c88f4e9012567994b809d52ec30814d69223281a0853d7681292a0a6b01848991c41bd2ac11e65da068a2b501202f7112808711bd5a571322650244aeeb2af)))
(br 88
(k 7 9 0x6d56b1c86aec5d9552ab41639f44f976731de25509868ad255821cc4966a8f5fa443884350a8f419093dc4d51e9d928914bc8fbcc296574b8e68f4ab0c92905aaa6a176532568ca3d2a20cf32ed0ab9)
(br 130
(k 7 10 0x24e32910ab24d22638712c28ca45869d0934898e424af5d8f726b1f13a9361a8424d86495554884f926af24449b0d2ac113e4984d6c29115d4d6c28ca84127194ab04ba24d2555449c648540ae41ecf34089d4dd266181e6af4989dc653e815c8aa8ac94d194fa04465372f937329554e92527294a325f5ca4d22c5)
(k 7 13 0x12a3de4612af73a66ac30f360891629092bd76930918c9423ccbb5c87bb0d3a09342d15a7a7a8cbccbb4a8873a44bd5ebb14f1ec53465d297a444653d57bcd8a1424a8f747d3ac30f212ba59d3714052ab99aa0457d5992901a2824cbb4ab062a24ac18583bd495f9d24ad561214274a1a852929e976950a157922ad1710ee5fd250d48b165299))))))
(br 132
(br 93
(k 6 9 0x2a686a6b4f12da9a464f6220ca5e923494f60a3bd5394c7c414bd294529535e9ce925161a17239c045ec36972f)
(br 123
(k 7 11 0x88a531f48c54d118f85ccfc44d4e469f092ac475948758884d90eb19a92520c9ab1d4a4bd2948c92cd57aad19e5ea3e29452a6abd979411259fa82bd17b3591c04137406ba869d486af68a2b66a23f014f5195293d46439c050ac9)
(br 99
(k 5 8 0x19eb785292b6f25e7f230e615ab1414e967cdc56923948ad88a0a1cd4a295931f)
(k 7 12 0x13729f0b2032f2924057a64c7c2b482d55018fa5c568951d465488fa17e9121c67a949b308f34bc808cf79c9479ca45e9930da58bf3246492380b3d0a2f432a447d2e46494a48c8112329202b95e9843e97e5c97a64894c2c5ca531f30d2c289198097e2531f42d92855181d56295246c31722ac9b1238f92385a1d5a7993580af52f3f0c13a875648b95e84ab0c91af52eaf))))
(br 97
(br 123
(k 6 11 0x1934f19e4d69e672623dc8c4e6229a84c53539a72911353150ec926a5ec04a64d53932431d459ac04f71f14540949399194e90519d7226a7586919435922e50d4c44dd16032f)
(br 129
(k 6 9 0x2228ba474f0bf48cfc2450128ac997a9c20a679f864a03114365e11e254b93d93c1c482ae69e6795a4c10ab93393a53c3d892c14cf3f2ab2f0cf234883ccbe02cf)
(br 99
(k 6 9 0x4391f17111a7a468b95c4e51e91b3c1d4c940480a54a62570522291a564453580a54f64141750a2023aa54e69cd8c3aa0264d2d1f1f)
(k 7 12 0x43523ac92320a49cacf3a2dec9189d9c9e65b10113b0d97895a9f2f29e406b28f8b9054452b13b39223018fd2ca2a5a9ca6a41e464541cd2aa7958c52542843aa462a4b89554a72651299e891748f34451541eb20ba74aa474c568a810f3a2911465529ca7450a22565114d52264c367eaf))))
(br 92
(br 157
(k 7 10 0x2c4404f35ed2c23e9f3cd015e8489e61bd198093ebd9fa8c9aa0a7689712b40a03635eabc3cd2a76882cac85bcd4a3cd2b58b1c435195e9624054a2252b41c8296319538871128395532a54949e51909293e0e8cac59f03)
(br 162
(br 94
(k 6 10 0x3dd0a7112e27cf351cc4918a592d19e7e17dee9712eaf958af79a041e696256790f233cfd2e0ce9757883a32cf81894a336312e42cadee91)
(br 82
(k 5 9 0x1cc6728cf71ee2229ac7d17808cf42de641656c710a41887968414cb1f11f82cac43cbccebb)
(k 7 12 0x4ac4bbccbb29e95a320cebb83a142ed032bd26c5142257013c91f3a50d257014acd43c9ee14c57a6c6527f194a98a18a5310e9c9e66523e5193f7bc64bb1113e3dd034982fa4449a844ab04a791fb0a33112e845d1f4f9e6959344faec5da4cb1a7e7ba1503051224f9053dd26177071950e47d2f105819ee9327d3aed)))
(br 152
(k 6 9 0xa5a7e9526a2ed2d3dd2ab11034fe4a40cc719e43aed2aed0b625679a6a79a591f4fd462572f2a32381af433e7e33cce7b94b4fd46445014ac85bcd8e2c6674b576a5)
(br 136
(k 6 8 0x799ad2c9aa533f0cfaa8a5a4e565dcb42760a274f74294a2b67bc1449974a562ce4588810f2b14284f9271721ca5a065db3d2a3dc499758b51)
(k 7 12 0x48d059fc6414aed8b8a4c5d2b82cb445d4a295da08724d225090b0caf74085f58c5e0b3904ed2d3f8ba3e47c057a459f053a6c69fc5ec21431720467a2eb127ea5a06bda8cd42323da45da1767ba14544835da55022bcf7296bb498af3dc7bcad7a12af725679b1c4aaed6329)))))
(br 87
(br 162
(br 123
(k 6 10 0xfa3ab04a113a48d1715b35648388eaad1012da9427a758e294c962ce424c819598a1e4979d57a972a69ba5e26440a6abd32450a02a59592f4de4673)
(br 159
(k 7 12 0x111232889950d18a3049125679a057a9721644485a958a42d8e2fd2f648910fa4a8ca2548738c442dc059ea90569e51918a56b24a13a464c34ae314c1122cf27ac93285714645c2c808e2cf639073cc5b20f592233d2330518ae914a609925ea8d0315)
(k 6 11 0x25486cbc5fa5f2326e20b1719f370a551c8edec70bb50529095a4a1b350bba48bb96d4d3b8b82a539aca0b174566e12aa712a82aee5613741d8a86d645dafc83cf64763)))
(k 7 12 0x1e656a649ca94c910d1d32985864c354e45432aa59e17a5295ca733cb618f3917a64a1a324a563c55473f146295d28285ec044657a62828e6b174351964a9c7492acf39886b3d5218a5e95c64919435015e84aaf4a562a9c3a52280b3e2b63))
(br 82
(br 152
(k 7 11 0xa322a8c90153c0c4bcab819eecf05092b233392fb7aec889118f851194ad0aa40cce89ac9030f679d2cf244488c7c858f3918ad2ee3f594a8bb42c264ca928ea9dc7d462ed2b3cca12544391e4aab56227f0b4444aab52b405eec7)
(k 6 10 0xdf0b10aa722a8c8ab80b3c569d28c93f8088f64a8c455198098a2330132480b154e525014659f031416292b2c2518c582905509633992847c5ca086750c5450c7e9228c8fc1447ac632c7))
(k 6 9 0x19e5f9ee31cf756c44638cf31c91aee523dc7bab49588a644357633c4b61abb4aac47b99e133295d8cf2658eed0ed8f90b47d2e42ca321a979f876a46064bc264cb2920e97c3576bd)))))))
(br 133
(br 107
(br 95
(k 5 8 0x2bc4c89924ea59752a2661abb11616f3752d4394a1a4dd4b49d3b03)
(br 116
(k 7 10 0xa52744a53252aecc1176262a569ae46084cc9d2e3048bae6064951711256cdd2b69a7c949a62644de3a9489b92af6ae294bd14a6f17a9993abc958c12f64a4ac95c953a17b254c52b5591d29f254c52b5c8952961d69f250b95bcae530f24a29f25133295d8a1c95314a61e14c4093a671324e9ee4ecf)
(br 130
(k 7 10 0x83b4c95c3c47d02bb33c4a576a1019d7695408a9a4e41d9e954892740c2ad22bd38883a7495a0e9560833a52bb50c948ba6a25cbb34e9214f8197653da624d5f6192852e932d1a73983824cbd57ce656b9)
(k 7 12 0x4ea527510a92a644355ac91729889f8683bc3c69a7e4abd10f4584fc945ccc5a6a510a56892972bb34d4a34c86a52495295cd3c94b3c2acb99292594c3c2f4a55d8ed4bc7e968712967a06698278be2133539d0e1e172608ca888419aa04889414b4ba993b422e6e55972a5ac8304d313f099aa0447e52991a6a53b42ecd325e3e262650e6970ca5f878d325d3ebd1165e89d22e6a24a989947994b3e9695))))
(br 116
(br 132
(k 7 10 0x4dc448e701143a29459f8871625690152b3c5da02bd9ac8c988a7ae4aaa03379ac9c9da4e59e7e27f4527eb9a1893b04b91a6a511e4f99e730caaf9bc745461e8090521e59d4f5da9440af6922c458a545da9480af66b25)
(br 142
(br 92
(k 5 8 0xa52f5494ac4f92615e4e52ec54097a28cd352c5ced)
(k 7 13 0xc5274409353aa2c498934d4ea40c5c5b8f149c1265b996934b4e89f9dc9fc9c4de4e5c4ef4b6290a991a660bb425e9619ebbaba1e17b2528b2b7b851a6440856a64bd789494068a8b9fa6c4993a22ec5409da19e9d4c851932815eabca0a02768698bd5786567d6ced9b8cf1a6a11379fd04928ea4c99f01a287708b4966280b3d560bd33e7e33e9e8b2569915e4f95967c5de2a5))
(br 92
(k 6 9 0x5d9bcaf1ee87a4e77176579ee87a6c989512c67229329879774f156588f72bd7a2865249e0b2b25220b59928d32bd27122304af4fd3e6b1724648d2b9a93b17b4f928bb304f74fe62ed)
(br 87
(k 6 9 0x18a812f492a644d541958adce5014ae4aa513992bb417a8b10299958bd17b394042f6532b92d143394613a4ac146798aa537941414a2af4496b2a0a94a0a0a529bd3327)
(k 7 11 0x1051024960a4d52558c5c5765282a6458891d0487977294c90f16e9924681a7e2de1e8b5e9032ecf776a6c679a640c7894162c3cbb22ed3958c528ca7aec13a9f23e56d3202cf928cf494558f121e656793223cab1766592d6427e4695a7e0eef187d049f9a65dbb66214195c5c7b86f4ec94ac925a0a664ea5)))))
(br 134
(br 92
(k 6 8 0x12ab10bb949010a380d2cf75e8a7d445dca4aad65632518a9a85dd645d8bbaccd5622024fcd57b17)
(k 7 12 0x589923dd7b251924f8a35f8b12f4ad9eec947c5c1013ca5cbba5946588c97b8f728cbb5fa642fcbb3de9e53e222b4a7aeca788b28e7e7bc4532255622ec9917e2fe9e9fa2d7a9b192a2a9e1f49904cbc43ac05921167526623455f8991927d1176492788d15ee18a810889955a4aa6480917788458df1762b26b2af))
(br 128
(br 95
(k 6 8 0x52d034fd0909d3a97a27533270bd84a1c48d114c88b5e85198f4b4fe3a2f6129b0f19f8c92f44ea664eaf)
(br 81
(k 7 11 0x6389f428c131c136c756b3ceb1d1164a88b3ac448495e41c9b2a50a4aa6426d0ac90b9929232e66241c9b2b63a93881494569d48525612bd12540e8640ca0aa67e4ec8fa2ec740c8484ac266e19f09adc9c45d8e64a833fac863a6464a3c224ad41ca29f0d64950939873112c91e4aecf22e9b91d3263e839be962772d11e21d3b4f8571cd9f4b40c8fb1c84cfecea5)
(br 74
(k 6 9 0x116579764c50949d8ea528a5ca121164258e5dd9d4b351255c92552a4e11f419889acb48ba4e27caf91d0612bd052a2c4da666293c448885d4c82bd76639574122ef10ad19c7b0f71f639e54b59)
(k 7 11 0x1927318a9113267863ab5923249962a6c31502b921e678cf4588b91f4c94cf31ed8ea510a62a6a3162222c47e8abb282c75289a94aab2125ca5d7a4444298a990e64d5255791681892a3f455d9251f48911252d273cab58e31c8b0be45cfcaf62a96b287))))
(br 131
(k 7 13 0x3b476a464baf476aec28d325897b3f064c954633cf15d8a4a7ea31e2bb11e21ccfacb4e62a5069c960a5f824b45a5d242f4c92dc9fa79db3f51892a8d4a12d275465dd24459473f4dc743149594a4a2b4c5253492b325a289fafc9fc163aaf23a2f4a2ac42ed4a5ecb459cbd2c68b292769cc1451a0b1d8b89d474af17a8ea56d323a21ccf5296282aee4a23a2f53e4767ea324a8eabc57aeddab9)
(k 6 11 0x25e7f11222a532425e53052b29482fe3a93a448eb0692888b5c750f1762958e8722252a545dafe629904c94b3163848c3c29662c725abb23ac112a82b4e93250829a65da463a4154b31cbb34d7317))))))
(br 149
(br 107
(br 92
(k 7 11 0x61a54a8a6a8885d445354aa0469a5e74869c5d0f9a8951e5032ecd388a948ea5234caf25e5e23f354a52a13a8525dd2bd052ba424cce4a4f69587bb44b8ab1ee1e09f3ec0caf35833888b0ce70f34c1758676a5e3e47cd340c1ecfb3f0e63c4de214f70f538855d89489db293f032ec3795f54d357896d53e530f1e24aabd2705)
(br 74
(br 82
(k 4 5 0x13721e69aac5785f878678f8f6f1)
(k 7 13 0x24f1743c5d8608f1194a15d97527290ea4353221a992e8bb23e2e93ec1408bb24eaf05d948671bea70f49be4938f14c91f558bb4088b2bcc30cebb3052705142489053cc9f2ac608bac37c84bb0d313a8a730cbb09761a4503351223e89f2ac2eb0c94a1a9998c444a61e6990f22e88a1e995dbb421f354550d0bb94a1b6d2a9411868114130a4f352a6ed4892943662bd))
(br 83
(k 6 9 0x47499324bd117a0a3aa501cd3a3ec965217b314461b2f0a922ea1428f9444c93b4fa45d3752cf44e97a17a718c852cf51216e9d3e852cf54305)
(br 146
(k 7 10 0x2fd3b032bc81a2c5789d17ec91e2a581860a645ba749115ea5939ac4341843c9dd223eca4f187d6c2d8853043060a1f57e9d81817460c167e5f0bf0f12947606bf459272b4c93055e931515095a10d5fab478bb53220a915e874bc54abb)
(br 155
(k 5 9 0x4d8793a516570f3819ac1323aca50520b4f23341818e94155e93)
(k 7 11 0x2fd5a74cd5151430504e50255c161e22a82a849aa72ad21ee99493d2fce913b057889d2f61b5b14217e8b5691f24f174e93d4c4e913a5095a414fb490a12b62a2860b6d948569153ecf45dc14bf1024c94ae97893d22298cbce91319797f6d8697c465114c53522b2919288a630d97919475352ac769558ea229abc43b62a9aca57e05dc3ea6ed7488fb0c93304748c3a4a74359da74af60a71))))))
(br 92
(br 118
(k 5 7 0x1425892b0313b8292a971054faec91a3a31c4b69ef78b892c5ca4c15292725dcee1ee9)
(br 94
(k 7 10 0xaf25243da657d6c948a8c063af721e43c96aa34b4b86b578414cf1f698514a29852e81295ef17047c3ce62975b11d48e971f4bb0c399354161e0f2b10f2814b9ee3c4828e64ba055e2a2972bcf78b8a8bde02a7)
(br 82
(k 6 11 0x4148f977111010bb80cbce92a2f78e8bb3dca12c4f182c94829a641576a721e474f32ad05818f363b0c19e1e7b87ba3d8e1bda60de2c5054f99d7717)
(br 88
(k 6 9 0x82a1a9ac9469c5c4a53586b0c0de8cca505928d32ee2e1cc368e6c725a9761a541a7358b8a730c49565949f494a4c92a8a5da6b17869052ee0e85)
(k 7 12 0x18a254c54f9571718aa718a2ad2ac32024467a30e5e18e69c5c4fd8729475d2475ee53cc344418e57a4d1f2ee2e25d87354a853a2e619e497c64a7c44479018f8af15e4b974466a2809e65e29317748b8c64496962de8b0122e53d45ef1d62a045b92643d862149d0c749c5c4ab0dd227c7b98230e22b70c14469e9318278a225d16e8f83dd3f8cd3d4e4f5494e62e17657d848ca52c192a058b05)))))
(br 97
(br 134
(k 7 10 0x3a8819a9f2a12068789345ac4122c9978910819ad16995fb144465e3e488a02995f8b2a4a3a9f492a449ad15629d0ea12f2714e49c3caf7c899262969762212e58d2757a04359d4aaa5ab19aa544d64e43d164bce94b8515d2812455ebd)
(br 116
(k 6 10 0x4a9272057a2bd4b414a51d076afe0628495638a29e2a5579ac4b8812955e23a45d6254a149563d6c254a55798e3b535504639e30524a4aca60693)
(br 128
(k 6 9 0x10f2231f23c9a90f28aaf52cf41cc819746ba29450a2508f21bcaf35a958f2f12715f45a088f9ce6a31d2788a544d5114e899254bd23aa2a76065155ebf)
(k 7 11 0x4ac9c2a4ea5e92aaf0d62752624d2b03049d23051e2414bd48afe4a53893d051141491a23294a891882d84bb4b105938f9445054a61e738fb148e871255161299ea0aa712a934755e0e72987809e33cbcbf4c97b45282f10768eb4910aa750945929514f4bf629234aca60707))))
(br 87
(br 147
(k 6 8 0x3247c93264c342651ebf414324fa28b1d45e024d61af70de24e0a1763d9bd7a1027891e5ec5d4a41492a3aa28bb52d0532e9)
(br 142
(k 6 8 0x4dca892594c1c638f3014143790141d263c57a4cafc5e840d1537628aecdc4bd1602f70c54097a514f1528f724a45a4c5152e78af45ea8a78a9496e9)
(k 7 12 0x20a415350fa814aaec7898e12b3d91a64839414d6024565e829d2bd2024061a26ea99bd8a3147d9eb2497a0a29cbb8392f4f6021ccf1137282f137b144d5e2bb74a948c8244a72b5924c97b0d9190550494977251325297a82a9e0e41d012032f4144797a4c8bb3c526bf0815daaf3d8b91714a54d92252a092d535ec645e91764864c5cbd9ac35ef45)))
(br 82
(br 116
(k 6 9 0x2030310a78c3c3c6b7271418ea02f71058186f28293126f18783c4df3f1270f4588bd041174580c75eec510fad9ee3dcce8bb4c2022069e6f0d340a7e8a27c9dc3de2bb)
(k 7 10 0x1111252558f2f24f0509e45d41479419b9279284b1847353bdc584f182898d4dee4449945d2a514f153c7c3c6068791f22ea76991f27c9dbc5770713a43ce65d84c9cd8e0814faec819455d84c47e7363cbcd61bc43ce72f0e6c921e8f86f97b1cf221e93d044ed16bd08ba7e8a78aec5064ec74a8a0a2f2728211f4b49cc9a291f2825050a54a3e5f28212e2e8f63c75ef01))
(br 77
(br 142
(k 7 11 0x1bc496529bb144ec04c704cc05926391f24a98a032f629e4928915058b050929d4996397a1032504cd156f0162bdc24e064a4f12657632488a658e465017bafc7898e3b5018386293a5ec94a2c05eee9)
(k 7 10 0x2b49508ac50932de5231622751761292acce45afd2ab110f3de1a17e8fc8c3a98ab79489543e820bf2558f0143622991125d8405a63c50d1bd77232dd320de952c42ee4687ba5012fd16bd12a748bd17e4faee0eed))
(br 147
(k 7 10 0x8888f8bc3440a224c97b010955dac4479374fa3f0513245d415e93545cc98688f20a9f3248ea0ab762bdc2822de3a889d424c4953ab78cc14fa27c931ee8f8b9011f288c3532bf082a4c60a04b18b932e9)
(k 7 11 0x8f91ec5096324e6808bd204c91cc2049647ce67962cbc1265bca58b05132609415e949504206034562bdc4448293294956405e293818f15d901092a03455b9cc852a5eebf0c54b9a64a4f15d929515eee9))))))))
(br 129
(br 107
(br 157
(k 7 11 0x24a4c892a2eb95288b10d4ca1c529321bd3ae90ce37916955e95c4e93224a8ba957224b2924a8ca744cc348bae57a22e92bc50d28d926b24a5661a0be8121a6f4c87d0be53cdef152aec5c886984a3262b9329171731d44843e0ab725299172a59e882a045caf4c9172a58ca9c296620a545c950e13a8126429d72a59e8bd3e43291778cd41e61b294a864c3452bc419432bc64a8ca7546cf)
(br 93
(k 5 7 0x1352e42e4ce3d9492e5832723a888cf8291d415175289526a92a95e245e5343)
(br 165
(k 7 11 0x8790f7883daf4a18f70f9a8772e4f182c94519e25c94317f374f60234c2657ea30ad15aa5789433cc67a8d3a5b27e9b8a319f0778a2e4b171491435117f01146264ef41928284ee4d97e24d5b2517f0178830d4b3112624cee83c95731d11743dd2256621dc9b2fc2f4e7311361269d5f95b1d928c3098922bf9bc961b29)
(k 6 9 0x1418c905928b94163b3f1d22667a17c6f829114159f271e24944d505928bf8ebc50d9fa2ca185724e6e9b))))
(br 97
(k 6 10 0x12525e64c3419d220ea4ea1b2f45c0488a828ea5291891a45d248d2f80d9c11e918296b1234e99c8f5f91922f3974891a5e9143cc986d3c404c94545cc750d9788ea1b2f45835c8d3707)
(br 92
(br 118
(k 5 9 0x45d0f0949962291865294a38ebbc4951d3d93619d2511d4944f6a298c8ccea512533a557707)
(br 83
(k 7 11 0x4350111d809046520a5894a13e80a257a5b11d9f90197887a027928c52a0a5e96e967b22243e521352ec062e4163aab1051a68752aec8c9291b51d4650720ac5409622250702da1563191128cc057a0bb43e7ae90a11e67b0141c58c654b3b)
(k 7 10 0x10130441cce21da634d0ab10cf1a6bb8387b55d5980a9483a022dc9fb799ebd08cced59588a3284b19488141e3a2460a41c4eecab114b1d296679771127705a79f44760214acf1d2294bd809ae764145ec0423c9f9eba55607759d0259d4b0114a58c1d7717)))
(br 82
(br 128
(k 7 11 0x92cd42acbb31e2b410c73ca83111417898f2318a6399e33d434fd46067c1c9b39d14c797c74275de4f5565dc9c26d07464ae232f105937a74d64654e20e8cc5cb2ab32529d8a29d450d6f16489f22e92bc5761e4ad41d190f24aaac8c92583bc59f3b)
(k 7 10 0x27e53e4e9dc1433d378c94519ef19292f48c9dcdc9d8a72eccf91bc66218b515048c8a1a48a0dbc5d99f5192d163b070f192831e82b126ea2a833d8c925464a0cf64e19e5da8e3a58cf327679cdc87a3af10d6314f64db1c8c887d654b44a7aab11278aee62ef27628d2721e8123293bc428edf315e893a448ca4a93bc4accc58a48c24b4f91bc576e9))
(br 77
(k 7 11 0x62ade523148b889d419cbb4aac48885724d6e99028e766f4d444adcae08b9d9bd351e29cc8cd64d421d164cc8c1c49928e764365e6f5daf49791148dde2ee0eed17e0a32fddb490de24cf22f48f5197f25838c71e49fa8c91afdde28c2667ebf102649325ecbe031d)
(k 7 11 0x868cf80899778c1324cf4dc2c4c992932ef9d8b14144062e4cafd561330d1dec15d92917650d56bf039c96962a32f2fca48d392d2e8a17e97aec51cee530722224b072b6522ed462ad7eef19e20e732765e17a9d3c5461568b246995fc063a91))))))
(br 145
(br 93
(br 134
(k 7 10 0x28c7d2669f2d0ea495624bc3792d308cb255e92f55d329b22212f41d0ad358ae44a95a2249164883d1441ce2954bd7a4f52f254222954d8bd37d1532af0f94c9434bc35951554b2d14c707588991223889b2464ab15687ca642665e2aa7583ac52a2449910a26d024cba4ad1d24065e891124c92f1324dba4a2936a340994309354085518457a065a8c861204af32a557b09)
(br 131
(k 6 9 0x27acf0cf1f19e4fbc42df3da2abd091da0cf59528679594fd1562b914a29d8a4a93d0a15797f6f928bf12a92c24af94821c8329c8fa5662a512a929459eabde2f9)
(k 7 10 0x6392578a62a5474b925e2f52a4252709558b1d7f190ee2f612084a566a812124d62ea55c88ca1ca314a4c57a95788c92828ea12991314250e59ccf47d461331f2852aa563c0476a4e528ed5c89529e5152540af6120a74954b1d143a284aac58e0caa55cc266ae9)))
(br 157
(br 116
(k 7 11 0x16ca31de2c61ad3136c718e34cc728cb91734f9f88b34cc77795c265de185164fc295729f519ac52929434b98793f518b90a65ba95a6a72121cc5b8798e27433a945b0869ceae9b6984ec2443d1d406ae83a6c4ea449ba8a53d0778a95162f49d17a56a1c8ca2e2b4b19aa44639259fa6c84a7e24a9d26af18ba9546cf)
(br 134
(k 7 11 0x3989f2d9471719e5ba6c648a76297a204990f129a0ebd4a8f9264358a762b267a33c78880b3c6bac94ebd1325388b56b2546af21e9a92525487a156214635d6480c944b946a75eae45ca3e838c928aa5af50e20e23e35a4501acaf52a3e456a02bd0af21d5ac9518cf2f438a4aad15a6999e851195ea54358ae31cd32aaa2a8e3e1c49b679d56309)
(br 119
(k 6 11 0x20f314052521e8b8c5608c554893b1452ae4ad41e8aa5a1c15ac93155e5c8af34d4b3d1360d64054ebd578acaf4ed5c90f0d662abc67a2c788f6d3232c752a544d8d331d4a10a9731c5b34d72b1)
(k 7 10 0x4a51714e3e52a3985eae52e1327b2dd8e14af112a7b69c7c5c8b951963578a316353abc78c3df3070bd5192a29492af57224b1f788cf0bd57972a70d38fc944e94b5cc266a4d49ac246483c6b29528d7aaf13a52c9aa55e2324cf51a945295926aa35eae62f01))))
(br 165
(br 131
(k 6 10 0x52bb435be41e480b4c8b5e8bd7cbc50d474a29173e53a2fc5863e9294ebd0a392b261b090a719ed325d7ab9)
(br 119
(k 6 8 0xed1d486ac4879a663a648092e879a6bd21ea50573d84f9627d17e993586b52c9c948f333e2212f110b70f538a38b89143ddab9)
(br 128
(k 6 10 0x2e50d43c7887763b3c30d3abf26a12f098688ecfcbe24e2f6130d1ee53ae53e18e5cbdca78787928cc767d0c3c4b90c35fa763a14a1dc895eae41dd7a5fa7613672722f66225abd848f131e3b1f)
(k 7 10 0x913b92ec32dc4c6ba618994a8bd5c91d92a6c7b1724d66223b6726a8ea1f4f9291d0bd5ca6b0921317a1ba45f95a6485fa8c9719217a9f4a89f5cd3cd61334f27c6185cd3d7b0f3254e4bc93a12ad10997b242f57284c3eb62b30f0b727e22136915885bb4c9727d0f5eae443cad12a75948c37c84ca7cad43d7a64c263f0d))))
(br 173
(br 69
(k 6 9 0x19f0925ec7232869313a47898f011930d67d8c808c774867c24af86d5c8699f0f11d31d7e4251d43dd22129d10a9cb1e02f7)
(br 77
(k 7 12 0x2e49719e262bd4a884c35622748533dd25b192102952fd7a4359eaf080a1a999797e265d20f6790ea18532952fe3e21b573a59ec7061a76027c9193a43168233ca59ac058ef710d679013a457c54929da25e12435014cc7c74b3d8e3a49ac05eea3076bbce94650da2887a9486a1ebd21e999884c8ea80a8cf71329aba63a26ae9162648975ec3612d3)
(k 7 11 0xa52fc8ec044c94b1f1278488ec943a97ac342603353e42e51f6991d17252cc61e13a9993bbc5c89963927518bd425a65653d192a757c34426028688c8992f46797aad869394d53d80abc435324062e4350184a8e4e2bc7485b28caf80a044264e579869d1015eae5ee102529725f25e9ca1c778ad14e84b261a80abda66b)))
(br 77
(k 7 11 0x11d424a9574579461d325404ef639a76f1321d52e475092dd161018ea12bd5184257a4c94577dbd3f699ac1474f41c21d465160f6f6986490980a2cd3212a39f907212e987b3c4767e2133f7495d4fe02f720283886cdcef1a667c1d1fa288ca026b0a0bbe32506024fe4aa3202f713f92ba63a34cc72024066f5d2de67a3e15e5f9ad1f146cf9b9cc26f017b90d4059e8fa16137b)
(k 6 8 0x67c349bc650704aa8b074059ec324a3be328387ba64538af7baf474a02cf9bc74a089ad5c39d45559b833e6f01436bb09))))))
(br 121
(br 119
(br 135
(k 6 9 0x1292e44894a4a5734b18a558ad52d8e222c5295728715631440aee5217709222a563898a7b114d42eca572952324f531465258494a4ed364f44dcc5194a572b1)
(k 7 11 0x51d2cc72ec2ed4231cbb80c7414ab95d8b9292a563c649498f1525e52cbb2029988863ac6bb1254894a4a4fb4b8a82c5769d9f5258c8ac8c73599f3b13db58a563aac4a59e0895e9ad2f4b18e29572bb84c9c5ac94d6d462e5771f24e172a3089848bd5ca5e9613e910dea52bc4894357ca44089a9bd4a58ae57717))
(br 128
(br 139
(k 6 10 0xa3112c710e61bdc26e78b5e7e8b18e47deeab09722cee9e8c335e7214a5c9ae6f24e8f44835a8d3e17c4951d5ca7c24ea52d9168f7bd2c31c1bd4ab9979274f8a528a93a555e2e63ebb)
(k 7 9 0x52c849094568228cf78ed248493728c55bde3a26e9988cfc92986296aca24b5bde13350bd2063a31d45848296131da494b49c42512568894ec75159acbc13a1431d92cfd463c4b95d8928c5a4c74274ab61cd5ef1f))
(k 7 11 0x1052940b9489831d0b95dcee5e3de4f490f1578f7558955d8bb28a4bcab8ebdeb71725224b1d30d569d82968b1d30c494b98ea2212240c7442c44b69b092a6e3a8b88761aadee475174a4f120a41433c5d4ab95dc7c19e5ca8caf92a3213ea32be2e30c41529444fa26c9d4a532a38f8ab46455c7c4ee4aaf2524093a1331f6484aa7c2787b4fa9572265092972567a8e4ed7)))
(br 105
(br 157
(br 143
(br 107
(k 7 10 0x1ec970bd8a89913248af478b264a4bd594f54a7912e2f4993b4ce264ed3da544f5192323ed850248894a549d609e21f46f29d730523a2e47d829da4c8852b5921ec40972455e2675286324a4c9ec4093a7889d9296d3ea3)
(k 7 10 0x79414a319276a0a2c4954041857a64c35222f50510ab11da9539c2418a6f3253217a589bcc9928bd1015e9bc4057a81326122c5da9b06713d849ecf24f51921e5dcc4f14a8675883d8ce790f1aca5423d22495e30562a943151d12b354150212a519844052a5189528c964d9bd7a2eca319c42add6245d090ce47b154ab9))
(br 139
(k 7 12 0x15e14b2f6b84b8a52ad0f6f7795c434ca3248b16d579e8c922c529625b23b578c858a14c50b974a94a64dcb94365e1bcaf51a9c428bd112c914681579720cf6f14b3d778af26a76a44b9065464e64e5354096213e9ccd51d78a95d212abd32602cf02950ed78c878a3295172b112a52a8a5ccf5de078a066a95808870817c97a952c61abb)
(k 7 10 0x52cc6baa48b931c8e8b794d269ee9404648b117a58cc69e3a4b12545890264d6e130d14180a1a4c5014348613329434b95d85ca1b2f0deb753b5c43852984853d93916274a14864a4326528ca3d4e109869732d4a40df294c93152ba45cac576ef)))
(br 139
(k 7 11 0x2c4bd2ac4d5030116252aec5c8ada4a7a748b116256cd44f8debd3261a2ecc98382e4871cdde2e47367cd603090a54ddd213f378084e9029114e514dea513a529ccb983c7477a5e5194e1e28528c1950e214debd078c953252946c9358870b95290115b254f5326f5d956d7)
(k 7 10 0x1930d0bb406826b86bd0505176435921bc5eae50d6bcbe4a4944d8e74514ab919f37073928cf9bbe435d3a5ccfe3b0725240622769534454a4151122282aed015c8869932f0e686ca6120994dc04405220f74f5c95d495373f0a14968a11ea55c98a80d263a324ed0b93d953434b94baf45189d2acb9a4c7415a51488811bc7b4aca49e855a44c13c64a5253f5cc15af1f)))
(k 0 0 0x0))))))))
(br 118
(br 116
(br 129
(br 132
(k 7 13 0x26e9f1379aa162dc3998e339d433aae8e31c69a3cbf9d93b2760eaab2e68eef8984fc2e2f3126a8a945416221454554b3a9ec9ba38992948718e9b56875414b545443c35772f25e18e757792f5d943157374fc844f9761bc399729f2fd3610e4ccbc9f698b90bd33cde1723)
(br 92
(k 7 11 0x2a460cd657130c19ac5c2ae83d464613b454d41d49d8296b390ea289435195c340ea675d8671d55151646095126755499c9d4f6561de9528a7598c442fa6a0513a96a8f43d3627486a0aa29d56e2544ea0e7513a60995df290a1274ee24493274ca4ac7b93a60d3e16216774f442d222269d49cad6e2c436a8421d7625eaf9d523513dc2f91e87a753725)
(br 97
(k 7 10 0x1169b2dc2168aa913755854a95f62a4bd0ab54a96566716a5092f12e638a133cac37843478a133d1d36294a15b89c8d12068b150a8cae8b0d2565168f21549d454844cea4a67e95adc9e256b726d1e91)
(br 137
(k 7 10 0x304ad2770f08f5592f13b2b12f86956ad129a3c3da225d2b21aad43c47bdd7a9b2622de422ac45adc87aa5a209d3796e4b25e23e6f1169a94a3a5e87825e564168f2f14752e530f6885bc15150d155a53250ef55cd58291)
(k 7 10 0x92af434e2a92a3c23d5a5e9435b4d35aca4a88ce7b9a6ab15ac700eb4954b44d38a85ba16d113968b4cbb928ef16a1bcef32a744f61e77aaca3cde4217b2f4ac5e899699cc19c8f689de13b2f6168b5b93b445a7372162456e0f73f23da677aae62a5)))))
(br 123
(br 137
(k 7 12 0x970ee43cdc9289b94a324c49a96a26d0aa2ca55a8e9192e4a0d152d95a3c3da3a4d52956abc5168e8e8ad2744aa8eba50c15735488d34e9ee960ad475366509121e6a21da650d36a1428546332b243354b552cf0b943455d064a959419692b12e9b09ba0a145bd2e530f)
(k 7 12 0x10945c52e622a50f8e91923217e8131e6b5b2874b12a5ca929b84c8c4948ca463a435732b2220ab52cc632fb24a25643d4b22ea4ce69f255c827c8f68a94b9989454845fa333526a8ccdc4f97f3184895a44a50733a956c114552d0a5495ebf12b3aae63b0b))
(br 135
(br 133
(k 6 10 0x2126bc849c9199dc74688756bc9428227687254adae849190e660d0c244a5275a3258eaac8a8af90939445194840ead14888b2bd024acacce53b256b8734861353212958a58e853d82bb2be4ab9)
(br 137
(k 7 11 0x4952d256c12562bd3650c97c24b6465168112f12667cb6122a60a4b4459372f1195399f3bb7a742164a26c919688c9a64999f2d84aac33d3624d162446899e9b0853b99ed382ca44b8a919e9ba485b95305958a0cb52977ae494850e0a5b4e92f8487b19e9b578b7345160c267ceda70d)
(k 7 10 0x4bc9791e52447bbd564658f0911d4794e5b96267c345c85dae443576d721a77c760e4344d8b931c439370d5dd0cd384c8c5d99e0cf2ee8669c144a8b7176d382ca44aa4b0d6b92d43424ccf2ed361d44b8ea935b8932eccf54c15732b)))
(br 132
(br 133
(k 7 9 0x17a5ccd4609215eabc7797e4c4ef4b85ecd53757d2c5f93a5c887458b94b8a1c845ec648ea333757cfc5269e2f5de50cef123a18ef8ccfd020eb1d5caec9a855a7c8f9888c9cc3990e6745c8f2be6ed3)
(br 145
(k 7 9 0x464a5a322f5369727e1c5194f84cb5c9b5f8734d48ac659ea32324d8ad15a9b67b1c97a0e07ba7c352f9a90d13e254b94ddbc21ce33fa19431065389f4ac34c78caec4c9762422ee9299978bb4f8912149ba9448ab59ed3)
(k 6 10 0x9ea1a2be6e1de5729c52886a0d5acf9db4c35e5a4649b5784895a6bbbccf0d777a5c569aeafa59314b45799f3725e26d3b47a6e26a9155d1c55b5c678994eccf4793119f355592f86ab5a713)))
(br 138
(k 7 10 0x48d130b728ccf1aeaf129a39ae33e56d389c1425c54aee561deaf89c1c30d2e33c2ad52c39f9295d86084ab3d52c36393744c2b59e29c40b3d528cced5efb0a360860d150d5d8ab13b5da967e1831722f352423454b3b28a86cfc8ccdd5e0de1bc879f8814f91147a94435374fb5c4091e9babda70b)
(k 7 12 0xd30b72ded36bc4c26c67aa4ef918970cf8e8b96bd2e2625e562e433d732b5dc1c45d134b9190ef51ae67e2a488bbd195780eacf549df1145d19638af0ef888a983ae576fb22613b5798f1944cbb7d8475464c5769b2568e93f5188108133d3cef28b3f5d89d17c378a92ecbf3f27da6a50bf4357627da6d724a4ed3a4ee1a2d4a397665a289d4351d0cb459fabe1721))))))
(br 131
(br 117
(br 133
(br 159
(k 6 9 0x5644e61b1f0957885256151ce4bb5ccb452aea20c3a9c43c67695aaa0b190d14e8b72661a1d4a2a6e86a657f1d)
(k 7 11 0x5f983491375fc363a9882b4a186afc5793e5faf64b452762629d9454766ebf4588ccdc28d0247a1b2557c5447a3e2c50522e9fa8852d4954d47254158210da5c948691717540d4d0d92a8c2f4b93064b0557ce42fe6e4144aaf5e2414bd5c9571252e63f4b8b829572a32c45ca6f4b26f150998a89f23c9952bc5a32d))
(br 140
(k 7 11 0x4a494c7c5797e82cdc24cbb87838aee5a9ccbc29cbb87a2a2e6733b0b9a18b99d9292732f14658cee924ecaacbc53c3c2e65f39a9b443c4bb9684bd4a82d8c5ccec92d4e731723e17f1d4a505a19059b91f43cb79dc34aaa4a2c4ad2941d4a551ae672494a5255e218664a5451a95055487529495094a1d0d27d2a7121aad5d89b9054f54f5f25292d5c538c994832a4ca79ed4d0b3f)
(br 91
(br 134
(k 5 7 0x6f9f93ea32c487a7e4ee4a11649cfe57052522b66e1e29d10a4ea864abf)
(k 7 12 0x24b3b0b9899d45fca422e7f050751927d989423c55a414a51d5737122a8ea52252a19e91598894a72acaa2c1142505514eafe4a495726d13a56895c151d4a67a41572a91454566225d7214545994b910a81a764abd078cb6265142e60b0f9489915a609d4a507350d163a0e67d2248f0bf56a2e2a224a8b048196f43ce64a53b78a743888195a71a898278a2e4b49))
(br 84
(k 7 11 0x43d3f9ea732b1a224d7211f550c3789733d959458fc4422d1fa48a0a3c95bc5a315126619920fa489c48550847a4d722fc2150644ceb451271568ca413a712154256893295a31d2a23c562545115f9114e60a1d49ca649fc5c9ca8a3ac44689633b8f844532bf8e84fd0aa117eb5075244bb9f8bb87c16530d)
(br 77
(k 7 12 0x1310ea87ca52540c5f89f41482ac45b662bf388bd2fe2627c4fb24bd1514c97abf9285a9326f27c2ec992bafd2a5ccac2068a830ca56a995f8ad0ea37a544aa5c4a4eaaf15a4aad5921c4ad4544b9293ac7c8fc3d255e8285031d4bcf12e443cbf3890f16abf2bd33295dd2411da1c3c4cabd762c49b88b95a657e43d2b4c52524b0523e5f90587ca57b0d)
(k 7 11 0x1111322ed0f294741a2992f4ee4450f2f16210a48c350e21a8710f4b25a9527c7c4148353882af482a64ee43c3c1a24a95c634c97a2649d41850ca44ac450ebf129474ae2543a96a4ad250d8f8c353a3c14e5cad62282a3a9f))))))
(br 129
(br 119
(k 7 10 0x22a88d8d37312625149d9289d30460a2c9b94c4c13acf2fe7633d16435763249dafd371d28e89a2228b110912ee631515a5dc365e0995fcee3a276a110e47276732b22fcc9ab93baac365309136194a13d88e99c849ed76b9)
(br 91
(k 6 10 0x23c89a5c7324c17a9d898bd519ec2fe3a2fe124a45f9d5864bc24cbf32a8b2b21f4b89a2c26562518935fa6c09e8f1465ccfc94c3e8e0a232a2c519ed4f3b)
(br 84
(k 7 9 0xa28cf95c4c978952d67ab90c395867d1467d46470d1a24bd8689c542d59e16a71214950cebf61833cce7b17e455925aa6c5f91568a2e272910d619722e468973512aa9d22e261a26f116cf51845b0d7f1d)
(k 7 12 0x13117e67ca44ed2b0eabba296ab92765dc24344899d4853e868d1452d4689d55221d4b55cc7419cde8789d2d4b921c22e4ab147884a1a8aa4a5713e6b5e95104552b2f43e527899c8690d3793f096492912f0d2e443c3c5ca7d762628e95c4289d92873204f1274e26b24c16a573888495d32428f133aed7e9b))))
(br 135
(k 7 11 0x1633b39821e130d5d85ca4ab113b679492a30d5da55362525ccf45ccb51d0b5a493da8c3552172a5916a777c8c4b94b3d833ca4931323db3d363c42967d5b8a9c657a2a5a2a724d17131057890d1829c977055c88510d3197ab10e645a5413a7322d6e22d5219d3705618f116225278d260a7116f2509724cbb33d3611639ca4a8c3552950e25bae5ae16e4a4a953a2e272b)
(br 93
(k 7 11 0xef2fc579944d95e84a84a48a5928a942cef2bca4c2542730d74a86b8cf2fd372b8a8aaa5613292c66b95e25425471a5d0c4bec71984c348584d9532342e92038cc50e9dc2e7e27ccf959de1624ad2438c3612b9232464a2aa451a6c22e934b679452555e12ad71722fdaea9071678715fa6e560954f97f3110521d3eb90b996abe16f1)
(br 87
(k 7 11 0xa99d85192acf4d8264ada4b3ca928a5cbbe97230f6277153bca94588a9e2c922a78af5363247b264ad05c9a27b96aa496bbe971319e455528cbec0a1306922fda31d2b2898a2a0468c3697258a945474a4d648b8479e2c9a4c4c929595151da481f58264c94b977d2c68a3228c7b5ccfe5b0b)
(k 7 12 0x5f9962a35c49b0d532b13b8cbec1bcf15290f0b061972b7958b97d882ae61622cc11a24ecb45b9df09182257055ba12b9a5a5c2fc54b3e76109a4b3d361e2d72925ca1b09064c257e1e34967a6c2e65aa93be9608aa9d1e5fcec3be4a4c61233e5a1aebf78d2e2617e9b232b97d89d9831513e77cb46085cc7d317885ccc51d27cbf172ef96d2c8e8875ccfe16a3))))))
(br 146
(br 129
(br 119
(k 6 11 0x176d315a9089b2ee62a50d330522a79365f894a22cf569298789130429e76a5a2d93130a795a9126e5e22ccf28aaba9ed38984eb1ccf5184ea6d7f1d)
(br 104
(k 7 12 0xa3055d4626911222f4932c53ab910f53bac13a67978de5f851c76de2144299c5fa75264e52b7ba6c6093a7b8ce379432a2accdc75a3b5714a163395ca3b4f4791d5f89d3051d286eb87c2c4294642d1625ead4adee2c442a85865c842d0a4dd134593c45ac485a8c9ca56f75288b09e87c4c4fe7689c149fa8c95a26f748adc25e87c4d2225e6b3dd3606727a1e3c4c737a64ad0b19da26b720a7ba3d4ad3)
(br 125
(k 5 7 0x48d2cc313f5dbac4eae44784ccbd9211e9d19d264bd764adee9b)
(br 134
(k 7 12 0x2f4b912b4ed9e75a74a312275ab42b4c933e261464e9dc4ea257213ebb75d0c23d724ddd70b09f23d22429461925dcbc4c946bf10b5ea3d1628c8f2b50f4e94f4ac2857f1d7ba6c8790fa1a569b8c320a4ed62911d6a39f875922bd226ad0c93e95ab14585fc749fb0c11693afa5e87c4cab8a34167e2b30587bad3a23b132265ccadeeb729e3de3a15a4790f19ead4293a7d16e47a4626d3)
(k 6 7 0x95d454b0b6559d74309d0fa8b499eeb71ee3dc4994b7ba763a28d929b14650c50d45822a3354e82c53a7ba3d3657c4ac9e33cbc127514ec3d6eb9)))))
(br 125
(br 117
(k 5 8 0xa320a44d9271067a38bf95864abe6e1770517711979214d63e9b057aee2e4865e28e7f19)
(k 7 11 0xa389b5f8916085fa6d925c8b99fa8c5182b62b45778ef2b47d0ef8ad54648ef6095a51ce696af1194168e216914ae962333b4c67226c85a952b09957885a6536c99088fa167795f42c51c6676a52162b68aaf30e2ac70ef17f0b5785ea4697a6e62bb05a65f0d1174dd5f0ba284be1a9b28e4f97f0b988a5d1e26f7))
(br 133
(br 117
(k 7 10 0x15f4714b8f85ea74aba3a32bf1612929b2fd3213b4913b215b842916ab2755ad71434f85ea8c8f2b55e8f8a321442a743b861a2aa28aab44595e4dc3bd1deea15fc3427c876090a30513133211154cafcea51c42d0c27cbf4e95f4b88899272ad2fc4e6862f68e9f0ee5cc3dee1ef7f2fd1f087214835ea2e9f51852ce41b672852764e62ea32fc21c99a1bdd1ed1)
(br 123
(k 6 8 0x17e578a7ce447cad7244432ab4b909b5fa863b0d0a49ce1ea58bd45e722923a9328bce662d128e23a2bd5abfa582f68a4dafd0b13)
(br 135
(k 5 8 0x2bd1d1320ce911a28b122d355856562d12dd3a2dd72d7)
(k 7 11 0x344ef22668abc34672c715e98a265bdaed309f688a509f609113dabc98a8dde344af6bd2c255debb17a6490d5d98e0c75dbbd4a192d3898415330d0a5add3ad36b85be8631d45a38a5a86d7bba643aa7264a8c63b055f2114a2fc47d5e26434d75d864afcef1dea5639130ab4fb5da62b4a117a2fd5a50bbc2861a23da33b35c649822f4c95191e86c4d5f15))))
(br 123
(br 137
(k 7 10 0x2334747423d1660c3c1a675245321562fd3b3534d8219e9b0f667b4d5a24c24c7b27a742f9263da448b5bd2c95a1e4ad0f409474ad0f4e8ad26b1d16e3e833ca5372b5f895a3a5455a879942fa1e26d7e34c87a6d9ea186a1469857ab42529b4c88b5bc3da21294dcad1d23257ab57ef1)
(k 6 10 0x3ac2233191894a6d05464c12de56444a192b949730f75b4454433d514da84f11e25bae656136699431f2b651e870f11e274ad264915b921828b750cadd70d))
(br 130
(k 7 10 0x51d2c484f1a5c7daed34ac689365b845d64d16186989b34d3211642a9c935bcadaf0f0d36b84d977432868f15995a86a3adc34c5da6d3210b3f13b4b50c539272b5bb5e1eeb02fb4caf488b76b8b716ed70b734daef1968d130460916b70489372968868d461a851495bbc61f13)
(br 124
(k 7 10 0x17678c8ceb16e35da61af2377c5491923699d70d08e95e4bca375b448ebbc4e497d2d3251b5da7170b778860bbe2a35cc91831517ef1a585195a52ddf153c55e0de5791ef108f3c68e64842b45ae294479f46795c55a614af121478c8426a4d96e9d5f831a8d5f4b129a388b5b92f69c55d713)
(k 7 10 0xeb0cf4d89a9369513233ac6562b4992ddd6d7172286992dda3131ae87856b5d3b48da63242855e2b5a71511694a430f898a324251887d0dd6899c42c48fa8e46324eb2be26254b144e1e9b10f28e87bae26b723a146d79d9d62c410ec99da8e46162ad0c92c6763ad4f35e96a38b8192a32dc64a3e3f3b89b4de30d)))))))
(br 136
(br 134
(br 123
(k 7 11 0x3ac94c4d4528b311d65cce442ceb909133ae5298885a3f451f675c167283075c1652988eb18675c167230cb9a2a449885ac7dd69f26e4a95e47dd65141a6695aca4a296b3189ab497a6e34cb71c55a1c49bab4b93a8eb40c53e7e9bc2c98a6f13428eb2269b34c9bc2d6b1d)
(br 129
(k 7 12 0xb921433e26ad19e30ceb475522fe16778755b849aec9123a20b2b75aa50b3bc215d6b721cfc82a8a2dd864a4a394597a56cf898cf216778ab4d96e6522626e5e751de4dad63a0b794cfdd69d12b8e8bf8988f2fd364bcbf5b8bf8591377a2c8e92f33e26d3)
(k 7 9 0x2262763a6b994698a930df7051ae4b94642d5e216d75d9a6b523e31c8b34e562e455c761635c28d6b1d10a2ed6a56d1646136a5abcd389bc44862615f474c498a433f8589fc64d38b9191230b16a4a8eaa928c9fa8a9d34e3eeb)))
(br 104
(br 130
(k 5 9 0xeb454b5f64b656b913f31d0316e54c3e56c305cc3c4fd32d395b5c0d3aecae0713)
(br 82
(k 7 12 0x1397d9d6f70f64dd0e4ad314dd134c93f55c2c89851bed0b6392f47dd622c4e89d9797c8f81a1e5045148f3a95a87945ee9b1374393f43d0623e8744d56106af3aca37d8cf4ad138193943c4652d9b91e837baa489889a64ab858b144e0644deeb723231c6b2c65654d451d6a78f9033de6e25b372067bd1626d3)
(k 7 11 0x34c27eb175bec57a1e47dd70b09d5f9f703056c4d6e10356c4da7450d395a06858a97d85051e7d1c421e166556c548e822d7f0b988759728718e578fb42dd63ae06bfaa8eb14f819ef130b93acaf54bee8a7511f4add66ba264f5398c96d4ad1935c8cbac90c4c81cc6ca35ceb4c62a3dc41b0c1a6f78fbac7587533e067b8f756c4e8a85)))
(br 140
(k 6 10 0x17e51ddf2d085255d73f18e2e4a59f93917e5d9733f75bec85c3c27ec32fd0a28e9fae4c33ad134a89ca7efb52bdc9c9721733909597a565ccfdd705)
(br 92
(k 7 10 0x608eb26d2b47833aa59f0316a548eb5ba16d72c2449059588fbdc96cac3d91f034d851cfcf785bec5198e5d8aba6c5dd861625c5792f4b14b988bb96c2e122468ea5b0b878a32ac26eaa95145a084e8ce9baa9d45196e878cf4a6be0f7553687b28e3a6511e60ad606ef)
(br 86
(k 6 9 0x98a56eb262f715621d523dd6f0315e698b594885a3eeb34d5612a5f9a72b44de2d70f74d93757867c0e2675bec47e1248e8a4565248cd7253090756397f1d44eaa14b89c244a6128ec0e7aef)
(k 7 11 0x4147788eaac6bbc552851a62a5f634ddea509b7d884b4dae4750f35ddeb51ee81903958bb1769b7d878aa5ae425de95075778d31472071d77b1d4a0f785bec85b5c4555d40cea8e9aeef5a8459eeafa16fb16234cbb52bbcfa35c849ee81a6c23cab5f93f63c2c9f93f858bb31e5a18f0b84851e12c710963aecb581bbd2b31))))))
(br 151
(br 134
(br 86
(k 7 10 0x69c0c25656f71325b8f74dc745253127467b4e061268b34e1f1317644d162c5a613a45b461ed7226329a625632455424dc8ac4da2af058af4cf9a858a56321769933ce2169a1a6cb71621ed224d90eef818ef0c933ed30326b0f898cf0fb3107b6796ea124445ac5a709)
(br 76
(k 7 10 0x11352c849230308784aec25464c84d15790343e266baa4819312c51621f135790f2ed1340e123ec98cadee9b1ae1930926e0642445c0c45c3e26b723a6b9138a96344c4dc76060952d5922449b5dc0e12ef)
(k 7 12 0x68a7442a84b5038c264681a26750b543aec2047591b5c8991984a4226e629c8af58d554e5221034d9df095daf45c842c257634daeb1226849221a64d22b13091849096b9c4ea22484a62715a88ac4c2053638c2469b5d2ac90275af0f23a2529cc1572f7959090a787b5da6424d307b698d145c3e264544a54248a143290a5112948c1415d22bd1869d8d12863a898c98483890aa1989d606b7)))
(br 125
(k 6 10 0xeb3444d9df310ad57868c85d65c9de9ac5c264c994a5a4d4a394564854d14b556ca60713075972bb4e62e1d72b2ee421230389c149f8b9325ee325d63ad5b19)
(br 119
(k 6 10 0x1151a71313d4c95a4c4ada583daf49935c56a8a2b652d389c246495a252ad14a489365dcc62a1761d4c928c63a6537319088b1ec98a6c26662912ecc919e8aab6122925c94994a852118e5ccc63b03)
(br 137
(k 7 11 0x4a5a315145958c14b5722e5156bbac5084cc75a228ceb34c75ab47588ea57454a5a6d18abe45b89b3044c89b2445d42ca5a22a433a5cc15c89aa7468ca5f30f192465ae698c90855b8b2cc5322755ad7758ad2e61f0919e13aa13063a2648519ea33059219e6716c8b3ad5a454699418aa3a8128a9d13a4889d1827521e852384895269c543e923052eca5a20758e86782a12b71055bb057303)
(k 7 11 0x919d7091d61d63ae57150f74a5d70f7c88fb4c2658e618c13dd732b8282dd8675c84549314d98675c541374929d321325691c5d9498f1d2e606d11d6699378a82652b29878d3129878275730f5bcac9096e8cbae0a15b1f0712e6321495aa663eeb1a6988bb8cc8e12d7)))))
(br 156
(br 134
(br 81
(k 7 10 0x11d3ac67a7e48467c769f3b13b4c4a1a7eeb8c8419deaf27eeb908c913e7529e77a663b0b23a6b8af33e7623caf083578bd5cd3cef858ef2e5f627c4fd76fb75c5c35e76858bd0ca5ecfc3297af716a588812767d0ae915eb4dd71f)
(k 7 10 0x8ec0c578af85a0626aa5a6f171a31f75a1c077488f142b4dae1069121438a2c48878a7d0ad375ac4859d69a8eb45d1f4768af7087b5ceb1d7450c954aa7159093b3ad451224588b116d33ec54699864fcd375a15623ac95a3f457b86b88921e7775c840b948d6dd63ae072910f6b8a91a67ba443eac5d63dcb15ccae0ab7))
(br 125
(k 6 10 0x589ee42c7bc654a1a3154655e08f58c5447c65d6ad099639de10b98a32c721642d199db454a42d19579170a2c55a31f465d64144153b4e8ea22f4f3ad3b52c6572a3)
(k 7 11 0x1d71f45cf7276304f73c5d68c875bde570f2422c62b032625c8a33ad214763e3ac4193775bdc22d4a589eeb709fd6c529ef4f418ba9eea55ca8e330b16e47c9895b1715b0f7c92b8284ec846997305162ad85b5c2b64622ab12628e972a3233218591d2e606ef)))
(br 161
(br 96
(k 7 10 0x2bc2159256bdc448772ac87508ab474f91573556bac75c0c2ddd67b935879054750f81ae487a0a3ae1642c5cc0d05958af2427cbacf740c274b92ae6a82c3e26d121e858874c4b92b43aa961ec56d2d5e52e1f13849292629ec8606ef)
(br 86
(br 132
(k 6 10 0x388c72acc2952064c5357586157c4c44d5e4650f2629ac4d1f75976d715d51843a8cafa588f136f71925fa8c4dabe262f5d617f294760615e5fc8d0f5dc345794631ca385976089a448786ca606ef)
(k 7 12 0x42c0bf9fc75198593f8fc34466162ecc723a4c626959454fe3eeb23a52c41889a64f643d1646af86bc41629d6b89d8989d3c63a8c83463e8ebac57c4e1b0f043e6aeb8c93126a8f89520e56eb8693526e98a6b1926a1d6bf33e630d08724c5f99e2a55e7ba5ca626f723a7783c6a22a2cf4ec745a9ef29899473dc75cac1235189ca427d465f85f99f5189c761b03))
(br 66
(k 6 8 0x10f3bc81909759297bc4c859033de27311d63ae163ae121d7138790b4ad137bc648793185a0643c94bde26d12264ad8e44e1e44c50c7509819134adee2129fc747bcac90c3dd70d)
(k 7 12 0x12d424f107d1d4c63591f3dd2c23ed13be5a2e67f0b12d42477c8616c723213b1d4861a2a49d13a8923e26eb0b91055c9d70d9590d12b82c661632626f725a898ea11368a654a17278b5c78a2695b443ae430d82c3c989728e8bf8992917f1d485de2768e9f4519224753a6509fa465290c144c52951827ca626909ee829d61b03))))
(k 6 10 0x3dd0b0bf818eb42430bde8a40cd1428a32062ae1ed18a90f6991d346171322e486064b521858244a79f6aa40d0f5c85d56ca45ccb45a9151f4b981cc626ef))))))))
(br 94
(br 146
(br 134
(br 91
(br 72
(k 7 11 0x85c0c8788941d0b4fbac69a072f20675c4c0e64d95d0b8196f51c45c2dd6bf11f918ef89a161de5fc2e062fdd6a306bd2c73699138793f43dd65640e5a61ccc575d840c6777590b68d464e2a22fc2e070520695a5e8592f2892f42e5a23a75da4b923b272162528ed2e567323b033c881a571d12b2d92b318d12fc9c4f97e2fbae0af7)
(k 7 12 0x9f1d6265ae11240895361d66ba12a70d67b97e9b3ea2c3ac1e84568f65474ea64a6d023ac9b1f532a3206b087524e81b5d020eb0990884c9d030959364257e51aca3a2e60a7380a748284d9d66bd94f99890f0b953c0c27e0ad31724da8c94a0a29e1e4fbac8ebdce214eb90e25cb5d022fc81cbc979465fd546b97275c160220c7ba0a424f728a6c87a06459a626e12d71ee3dd3651ae5a285))
(br 81
(br 77
(k 7 12 0x7107a691ee8194415f4b23b573de1645447ce4ab9ef47476262fe064b10e2457e28e80cb51557c8c1f65b144a2a1265a388f2bc3aeb282d1c81d5522226f73ad038e89dbed031094a91d4149abf1f6518083b995768120e8184567efb23e83bae8e8e8eb07384a2b2328efb0ae8ec0e0240c615687d06584a05766f1224248a9773f7d8712b484a56021bc45afe06c9)
(br 105
(k 6 14 0x873ad4b19e27e3f3b1052b69d9d64f95a41cef47d0548d66723ae025d1137b89f47dd73520e2e63e9d83e9a339474ad899072529dc7dd66f1f256a02406124062b23122c9)
(br 119
(k 5 7 0x4744e4ad439231322624f477dc24a3a027d96140616af)
(k 7 11 0xd24f8f749d7e910d22de695fbac299a21e53eb9087308c93c8a29ac65408811cc875848092768cd4d2af2965d9f67b91347dd623e378ad3453e5fbac3297efb9398ca199227c8f3263a0759c961648fb40cf756a1c47a46261dd071ee81b4572122d12b5233ec91a8e649279a8d12b507326970b5793f23e939bc8585ace66aaf2169aa86568f747da283a7dd671))))
(br 71
(br 105
(k 6 9 0x829ee45a447b92782c0449e0a7bb4457901244fa4584bd3ab92bda25d0b926ce2415a2416026f0799892748a02c9)
(br 129
(k 6 10 0x4097c7924423a792742e9ee91ac8f71e49d2466a4f0ad77868a75722136f3dd2226a40bdd365b0e2628de33c62a3af7ac85ca12a730c808e2b59a9cc62935858573dc9ac2d368b)
(k 7 11 0xfb20b0b12277916414a795c3c3bc4d9c43bcb6459154da46261734b43d1549e5649df652d152a21a60a1a6032785abc26cc55c862a6b4b10a39d463a4753507316d22399388b2d4a3d844284b45a0445ac43ca5a918981ce8e9b0b90b6911ce8e80c9df64e545256a3a731328e57886344e72705791681a8c7616f7)))
(br 86
(k 7 14 0xf74386bb4cf7131344f2849a67bbad3e212eb0d6d33dd36851ae438874a85898536bb1d63acc542d0e17f0b34dae4b48710f0f17c424922c49541c80a5b2f309bd368b0650f4797b8979ee691f6c21f4c22132d10e5fb260226c9968abc968f21e8629e68e9a8792e89a8f72ea1c77afd5691)
(br 76
(br 77
(k 7 12 0x5b10f96a12731d63ad0f8487727c817ba147580f5034307a3990b2f27dee3dd7e91081afc6f6ba2c1094a98c7a3283d378404d74b1df1591abc328e23e858996462bc5790e6540877d5ca99f64052d30cbcdebb04a90f095d903458514c28aafd5ec9)
(br 98
(k 6 8 0x13e49c8ebdcee5fa442fd3a1dcbf48916c30d12f91d0ef47878244ee839e63e20d012ecde47547117012457eeb)
(k 7 13 0x4acf7123032ec8793e184778fbac204c948e96af1d62fcaf324f62bd3b1ef2b2ec0f3473b93e5fbae863ecbb978d115f2b1ee4ace62d87727dd65d95f4321e399772f15e648de7b38c9c3d896b5d762565fb5e0627cbf7580e57e917b94722aa5c8c80b255f0b21e35c911cc4896e0635c48c25761a509244585125fc055eef)))
(br 116
(k 7 10 0x2be564f9055653b2721e27c9d93857cae024742749f57cadee30cd72e6067109d9384fb5e067b84052b352055f0b1098197657bbc212852567322e1e1de89216815791d23b2b19e57c4dee5151d425762e45f93e2e4be8505f42d0c809772f1ee069b)
(k 7 12 0x8b21652dde4553910248d2d8aaf0af62aec4d8d14e8af48b4c2b281a75d626c9113e795d8cf1bcc542d162ec7d879326965d91d2b27975b14ef29690c2d5e1d657a5457845d65232726f6b9d69d064a466b578ee22d0e2628e984de9b699c430d8a21e6797e9b458d7084a1cca9b5d8bf51c3cb1421d7e4fc2dd60ded73ac879768707143a6da685)))))))
(br 132
(br 91
(br 123
(k 5 6 0x28f13182e92523cd0b4784fc2c9b5cb449189b3ae8701)
(k 7 14 0x5f9d24ec8c3460a74c9c296ab7983ea9e26484a19a3053a6170f080bbe1626cf39f88397e77a44839d51d32468972f3a58f342e4ea30b92ac85a3da244df280b4c4ed2f1d21564d9019da457e35d3b3cdbcae1af4b2ac8ea0264ced4e4dc74a3c51bbc2b943514cebf85c0c87897a8e022170f4bc9f6b86f0c95189f2f2a62e6970f1729f83873224ad20685c057eeb))
(br 105
(k 7 10 0x15f471dec94744cb5c344954f8ef193014c9cc32992305ae838ef5689168ca44488913ed1488428d13ca7d5aab09b428af4750151ae4879921051cd1ca5325220aba3bbd820f21ee75488e49da066f14743e0a28f0b7ba95a2207351354a90f0b2068592a51cee028f)
(br 119
(k 7 12 0x51c539e63a44a9d27385c3c4a9d21ee960f351d03610d63db06263cc9ac04a77d9151cc1ce024d4ad11e6560d2e16af05ad2e8e16132d2de624f477d90128e8ea035785a8c9785719e1630458ac281a28734bc64c2e52bb25e232a50fa32df4c9192a1c2d2fb2848bccc905b4c8f647937274cf0119280cbeb240479a02ab1e62b95752e17379a9018e8d72b456a3a52dae6512260b265303)
(br 77
(br 129
(k 6 11 0x202c913274894b251d40546252a3274d65d9bc429324de02122a32663a09519502a326592bf26e2b5595587b5ca7c8e93b50cb58090120535859594d43dcbdee8f)
(br 93
(k 4 6 0x80ba47492341ce940d1447c5a9932f7da0f29)
(br 57
(k 5 7 0x4055724628ce985abc202a38fbac8592d466468e93548e02f70b147898c2dd30f)
(k 7 11 0x1a29aa3d22f73ac3d91e6888f488e92a69923d02af0ad19dee17e67758e92b419d7e87c2d160f6b90f6815791d25b013244052d4092d5c91d3ccca64d75466113f5195e17eeb85c545f99e23ccf2fc5fd5c4399e5fcfd461dc85a3c7996c3a6463a616678785aa3e879dc8fa1e8726a64afc8fa7dd63445118481102908b96889bcd6026d1029908f3ad2380c75ee85))))
(br 49
(k 7 10 0x55d1e0b1316147a6e9d976f314664881978ab4deb22fc39a3cb920aa4828d1ec17cd868efb20a798f79195624e9fa8c79abe7651c9fa8ca3bddf620577190a5a8cbb3de4649d0f21ef7898d14dca595b51ae5e60eef304ed0da26bc3c6095a2fd47137589fa4ea33ac4de02f72edf735)
(br 133
(br 28
(k 7 11 0x10ebb0eeeb1d693a8a4050ea313207374a74993b874a0b534a53543c3c3a5162b52219d3a4c8653450151b3c289013a4ee25632688773453a1d21d2756895b3555828a8d729f0568caa1a9e6781891265d64a42d5d64d64e40607375187d0aba3a45eebf17e79a3a64873ab87d2d4d11d2689ce4e29e8b202738794728f491d22446921c9bc9c7368cd5ee1e68eb44a1c06068f)
(br 154
(k 6 9 0x1dc871224e90151b3c608f7568871a28ca048c9a26951abc225193453a28d729f252bf226204c12c5d23dd277d8a3254e92fe0255caf06982c3cf716934c9da28f)
(k 7 12 0x34abcbf27c3995e0af34c16a616273a4a3c4e9328e8d743e53230ee4389d28d9e039d1d2ac12648ea3268a8d5e35c458eb33d1d7e22caba4ea328e51ea668abd0347a043cd477d8817484c9462330f49d1f53808871ee3dd46cf27c1a546af069519d27b893a04512260a8f68a9415e47c054689a4223d7ec9)))
(k 5 8 0x7b93587c4c9f91d7bc8c42a1e93bcc5195e11f477b94793becbb246586762033f53c9dd5e6b03)))))))
(br 128
(br 92
(br 81
(k 6 11 0x10b4149fc74819d693d047ba06939033ad2742cf74f8eb49c8312ad38f8eb49d5f7d1ee93a0620e6f75cbc8c88fa7e572bd36fb)
(k 7 11 0x34c19dd6206677bbcc87a0641495698ab029cae9681c75ee8f10f3acd38289b3adeeb72564661e81a7e3ec95c3c67c0c4aa0aeb3384d92b5bc148ec6447aadee20a7ba6c83a55a6850de3ed0b4796e49e1e0b7a093d8c96c51818b723c4796eac88f8e96dee40c62974852ddd61bcb712737a3da69d095798817490f3dc959f668c9d1eaf))
(br 85
(k 7 10 0x77c0c52e1e2b60627f0334d373108f9b9ee23e1ec30b7879a6d717e3cc4dcad037bc7423d8619cb5274f7528871a74b1122dc8f68c14479035bafc7991e23cb75fbdd232707bc9ca3c2d3e28759087a1cd47bab4b787860a1c95282f78f885a4445add7eeb)
(br 78
(br 142
(k 6 12 0x26cbfa5bdc1d6859dc5ba260a749ee16eeb42d7e3ae5f2716a8ca5e7b8478de9b519234fd2f4ec51d2d7f030b4d2dee1ac5655b9ebdd0b0bf75ab6634664f37)
(br 147
(k 7 10 0x2045f0713b9613db5c4de56af0894c86d314de1dcbf6b8992566f5787b11f39a3d86691a22fcf741468d64963dc7ba0a5fa645fa8d02224d120b1911ebf2e8bf5ba448ba0a4161612b4cadc95b145e0c57dc1632a5)
(k 7 8 0x296f71370f08f2fd8a2fc8f4dc0c2dc83a6d462b36f819230a5969cd5f3b10b578254d32169874c2e1e2fc5fa164b0699dab33d81b5c518a34d89b224de564ee4bd0b13251c7c9796f0f3990f107aba7a6916ea54292f29c37a7617ea39aa836f13e5fc2e06eb)))
(br 71
(k 7 13 0x458cf0309b96a064e4734555f3b21683aae69a1e1376f29d0b81cc469c74344b525aa316af75284ab0586414416162db44c33ec3ed0b399472d20a51b044ae0ad32567dbdd223dc9ac2c9d8f77d8f79590585d855f27)
(br 155
(k 7 13 0x6727e264a517e9133bac215d69389b8ebdc6791917e9193a3a17f2d4fcf775a8c818eb3dc628ae539ef03ac8f78ea2cac91d295d242d272b28ea6d324551d26a4da16eb49d46af20642e4e47dd617f0345885cc48fbac47d0542d325b90b51c9e5a40c8f89f85c9c8fbad821326b1328711f27ccf4ca55a63ec5194b2d147155651d1f61d32b3461727578fb16b7dc9c1463e5fbaca5c75ee73)
(k 6 9 0xbb19ea330cd704be5a7319cbb4c94727107978b705dd44339175997a661e1472727ea5a2b0742d7eeb))))))
(br 130
(br 92
(br 66
(k 6 9 0xeb16f0349c3456f0f21e33e067599c9386f9090f49d629d14621ccf232a72de0635d0775cfc3787d14d2258851c9d0f68b4c15979d7da2f7)
(br 78
(k 6 11 0x20c83b147990f4fd2b40d6e49d063dca5c3c7dc9d0347d0440ceb233277d88f61a4428e6a34d2737ac420c6f79a0e06f38a0c7321)
(k 7 11 0x23c0f51225a893887112af3909a20f4a726d02af25a40d3924e81bcd020a71ea06823acfb9092740c35a95a21a6833cc9f58a8c1a75d4b4b251c28ca2813e91f3dcaed1c8a40d35464578eb7b8d196c2c35d2b51cf38c8af68c9c3451e4e60ed32e875a1e7b94c87a069395d0872d2eb456e91)))
(br 85
(k 7 11 0x9b21eeb10243d2738b5c43e26759ae11ed13690f40c87a2ceb4189d204d1629a4609a23456e49c8797eeb26d031d2068f8c53a61e20687a2d1e40d2734c9f93f818799a45ba261e8b68a948196e6b9033ac44c9df61ae89b4c3cc8f2de964ace70f217031e623e735b84347c9da291)
(br 78
(br 142
(k 5 9 0x3dd0f05fd44e3031072fd8a0bf38b5c819d6c5a8893c649fb1503a0907224e960dbc4664f37)
(k 7 11 0x1e687a4eaf14b83bac2052a40d2738b5c5852121f13242389032757887c4c3d8fb47c9c79d65860ce4fbecc510b0775895136e910222d071c9c5ae691074494b11f276284cb164206f93a1ee906f93a06c540a94273071d68186393bed121cc83d2d030af23d867dc9d2a40d592073b025a3cb787a07131e64c96eeb2c2c08b78cc9d8a91))
(br 71
(k 6 8 0x1e7132bcd33dc42e3a13c8518a22caf4dd4e270f159618cf898c5136a5b463b03068bde56346167d8a3ab72b0fa244a568c2ea6186579a45895e7d10b4ada2a52566290b688897da46c327)
(br 64
(k 7 11 0x1f45bd644adaf0b10b133dc7b907879079fbac879d61464db463a2169926c53addaf031ee21653b5e062942dd7e135a2911614d616af1e6859f6a3938a73dd2f10b6bafc9cabdd737139578af216d75d89b15e33c2c27307458b713878879ae710fb5da6c8797f0b0bb4cb15d629416ceb3b97e57848c2ceb33a5e992725da8e4f53)
(k 7 11 0xa325442ceb87a7216ed7819769907d87a3a618c175a14758eb4e503459273ad1d5186bd2c85ce451c9d5e06b29daf0327e29d82eb1d68ebdd0b3712f8185bb5ce90b748b461e216af068a94a32de172714e85c0c93a3af73ae6e73))))))
(br 124
(br 129
(k 7 11 0xd113ad732421582345ee5f53b27276a190a5d85d9bcb7a3c47d7d1619c6b8a38edbd3a345ee9b25e324d75f88eb44d7b78d7539137badc474de5bd1e2459e1bc8eade7ba3da227daed317e758c990883936d322cbb9889d1d68e9e5a2c5)
(br 138
(k 6 8 0x11f132ec23d8a48c47c4ddeaf0f2324bf4595e157135bbac7d84fb04b795868cb47da56c118268abd1e305572712744dde4a4ab6b92744c2655e75d1447a95a2d3)
(br 131
(k 4 6 0x1de4b5374b296af2ec35d3a4ac6bd2e5ad3)
(k 7 13 0x3aede9d6b8bb7dc9c14b79a7456abdd60a568bcc95a3cab7bb145d8f393bbc0a357a3b6f3dda252cbb2764be976f6bb4c579a613a2dd7e2755f4515f39758ad474912dc7996e9d2ac62a3d211224788595a3a315e74512234d3a62ce5ee304be96aa0bdc48982af256d30a5245ee23da6ab15e6b8c32be8a3044498b4134889146d1528c09a2791a34148a764f13))))
(br 116
(br 129
(k 7 10 0x4e50f08f7b833aad2998a6c19e5623de6c31275b9414eeb21de8c9ac8ca9c98c2e6e1324f53a20536691373194b5c9b90f2633712ba0d14a221e28d6e5bd3741408673dc6bdbc51adc4eb144ed2747c2da2a509d9590b2dcca1ee8527536b9)
(k 7 10 0xd123a9b11d52aac4e95e274af4dae4344b92eca0abe4e294af2e61e4753177c2c242f3579199f9762e51314a15e8b190f326b2b57c2cbb93bec09ba0bcc91c761e0a330d049595f451413454a145732708f2897229462a055e1853660c7616137594749592379a3b4505b22d1eab11e958aca6e1e8eca423cee2bd3695ae626f7))
(br 125
(k 6 10 0x4c42fe161831377a7ea32ec44dde44d8a4acc92ed370310b1e6c53be96232629193bcc5a2a067eaf0f2484ce2457e57bac3cd5e2fd462243c9624ab04a33995609151cb451b042ba8285abd1f27)
(br 129
(k 7 10 0x14f4fc73182314ef4092f504959af3b2b8b73154e27cef2fca385cdc85a763cd6f1dea742e822dcd3314efaca3c8c96e3ad318584d9de812945fa26b7a08efacaac35c6b9f46ba46761f460a46264fcd3a2852e16b7326621c43eadc6bb4ca5bbc48b16b329)
(k 6 11 0xa5cc46baeca588f89a8c0f651a04a3a3e26af10f47877c3d56f31532fdd6037d5e26a32ec8ca1642ca5c4ddeaf1164b4c912279628a4aa633a45452a6a2abe16eb40885a8c7794b85abc4db4d1f07)))))))))
(br 116
(br 142
(br 133
(br 69
(k 7 10 0x4dca2a1a7890d27ef19a88f2fd6e23c4b97cbf40a6c87b5c28c51d14ca4ad4f28e0a628479464ba066aaf1a26795647868d74f79b88f2bc5799f21a28a2939a7bdc3dd1e4dd5e1a47967d2c1e5652f95e2ba691e59f3f2b68cc3de2a5)
(k 7 10 0x9728c7b95e5192f3509d788e67b95e14d46a509b35e8e20a4168aaf0af93a1ed74096e505371ee33caf90d142874114731328bb28ecef152a641e239a761e13aa5518415029a8479a42fa054af157b444b8204d152a0b494e825e8741525724647798290d0e8a0e6f7296938d13984797f4142a8c9aabe6f09))
(br 145
(k 6 10 0x12e5d916f11364b9770704e9732727e77bc68261c044d89b689de13aa75c8ef3461a28677a95e30f09f2fd1318b0fa084bc0586f712e5d8399ee4bd14a55ba4e8c8734dd0d2e66b09)
(br 137
(k 7 11 0x40447b16df2d1364799e29496a6eaea31012065a788809bc8120f21136f1a5abc6089928677a9cd114353bc53a2e468a6d2e0d182c344d94af15785ba9d170f14578a5aa0a320f6af1165ca3d8a28c9b25c8f15e4054147a2e6a22d6ef7)
(k 7 11 0x1e22b29abc4869e301938af16e9721abb8388b45ca09e3017bcac3c6563464e177451364fd6e20462a2cb796dbe0e4bc9bcb49b8975cc9c57a2e14a9f93bc6022e4a1a77451df170efa29732f4dc5ca6f27849274dc93a5608b9acade2116c59bc05ee2422329d68a947b921506deb91721ee814d96e4645d94f4352bc61ef3))))
(br 130
(br 147
(k 7 12 0x1134ec2be265ccac52972fb09d2d92e10152972fb51d6c42676344999582e4c347caeb64312f2dca32be261af3b8183997c80abcb79585cc25e66b15e5189bc24d179868abe56cf0fbaa84e92e4cb5ca39029aabcd21327d97eafa283995efb5c87343ca0bec80ad4a89134de82d152889a6f3584c2c3ece614a519bc4055e878be9940a1abb)
(k 7 11 0x44c85c5c14789abe9642e7f2b0af25cbb9584ad7257b162e15e6b33e272d13785a268bc242e428a5ca5e8f1395862a173935e2e42c419af1394841c4c95a6ec32529bb5ca3a9e9bc248498614f3d6bcfe330304d9173989854cb92199f13968d742c5c96e274af0b5219175b33d371394867c4ca1a164a543ac96ed70deb9101314aea730ba98c52830b78a96570f))
(br 134
(br 132
(k 6 10 0x4bd0f3bcb796a4e35d013dc518f7279ac4c8ca5e177270a358c666b0316a12e8789696b015dd0d362ca755b9458c8b15445265a5ac066b23)
(br 92
(k 4 6 0x13510f77a142162be56f19ac5c26e067b92ec3)
(br 97
(k 5 6 0x9fa5c40656af12e4055f27202f71324d89b35d0a4b84066a7535d1703)
(k 7 12 0x1ee3bc77c2d2e1de7b0ad7bc2d46404ad43d161deaba8c4e91703094ad51e67bdc3c5a21167bd656b0f4dc4c93a8a12a80a6c2d62f27ac84ed2af116af79a8ad22ef11e2ef16a2d66b01898952d42d68f4522e689015acd616af24e1cc972ee4649e160733dc9c91c3dde42e0e091a76aa51d235a8b594a6a691272de76a3899919194f6ca948a79a954429554e9294d5161c47b5ad6606d7))))
(br 150
(br 132
(k 7 12 0x951bc5da04318635ac9c1768197a32879013cc33cde40c3e265bd4b2ec4b8e65dd96469b21ea0895ac89749c79c3cbb37941202fb09da555ef32ed02ef113136918a9a5e27653aadc176812a8939769f0ef464e653d72a311e225de970b9918f789a6cea24efb35c4b936f31f677aecca0ea8f1eeab568bb2863dd6fa49842ed032126e77b047b976b12825685cc8d134dc052b35)
(k 7 12 0x2b9ee976193b5155e93c6419e1ed5f2b1a22bde2ad19e61935282ac9168157bcdef1312948e265bd312bde70f1165789b51a7228cafa58812e45cadc20572c54652e1234d972a319e4ed2b35abde210278abcd75dc1c35cc32e64612b5cd061e102af4bc5cc8c2bc9712e579462ac9d2a5a898972970b940abd8b4124e16a8f7b8af5ccd62701))
(br 154
(br 132
(k 7 10 0x9b26efb40c988ab2e6870b29e3bd2e5796f3be067bc4c25caf7988b25c39ae457a7e0ce9f2fe073785c5ca197620353409039b84fa8c85936975cc8c2168f80857a5442cce9f10e4292aa32767d8d12b4f3406168f9b88508342cf47712e3cd46655cc9c42d2e2460e6ef85d5d4612a971cd5e44c4aa7c609a2ad1569bbcdee0efaba8e8314741d14a193dab95745885d5d473781840d2340d157719)
(br 128
(k 6 8 0x8925e9b2fc2d4fb908af2d64f0b042d7327a088f2067baad6a12aaf12b42ae4579eea578c5c23e0628c972d4c11125aabe4e08ba09275aa3def13)
(k 7 11 0x14557c2c5c9e61e6f7898a2abcd72e425cbb1768b78cc51327e4f93f799275dbee162ec4b9366713625d732f0f1a79bc4d9729f13e6bafe072109fa2caf789f630c1d52b1a245bce8a1e6af2ac54d168f9cc4dee1eea31f644d169b06f9085da9ca791e8b9888b1bca7408a7a2ca778a944dd16d7067a789b99e7e5fb0e0719)))
(k 5 6 0x43c3c61e30cb9838a513eb981c84187039b89dc0caf30d4f19))))))
(br 131
(br 134
(br 117
(k 7 12 0x21e8313b8fa1e8723e879dc8fa8e9f23a94a8eaf0fb318fb12a5c8ca8ec25021167128cde9b0e25683c9dc8ba385795b594a4ba21c4ca5c21c7753c3caf2fd0229648529a98c33468f0f1d4dec5016a71409ad5e54d2b1293acfcde8792921268d663ed30b53445783f5fa2e8e485394b53b514418d7474d6af0d747532bf40c2c9090f27d4e1d42e6528545612b7)
(br 105
(k 7 13 0x19e5dc8c5d992b51212d5371d2468588e9c56a584f18b86b42da2af2168b92b42da2b90953586125c91215365da162ed0b45837a55158b84e9c45253138a556a2749768b5c53e5e26ca4aee463244bddf6113d6ba3a852b69709)
(br 129
(k 7 10 0x193659889baccac9c86b5f9314267b190325373119309b2835a44bb326b32f045b0cb9629de48490d3d575553d11635977458cc8c7d97216ed16b94718b59618b7276ef84ca416e9d3d91612e4b1227b2ec53a2cf25f94b4246f22c8c96f3b26d4629c4f8de3a916711224dbbcd71d)
(k 7 12 0x53bec8ec2c26d9e53c3c26c8b1df4b9185cb149b9589b315f62e44a97277d2e16970a7137433be9651ca72128a922569929b7d8344fba38d19cae51d85a8c25d4b12d232cf9d8912b68af1918f10e29b0d135895204793254ec5959197d8d128b150b0cb676a2bc445c8435e428ed2e16af043a64950fb2d4ee22d9e10e554f9c4ef4d88ca174f1e317246fb5790b6b894a469525f193be12bb))))
(br 138
(br 120
(k 7 10 0x22c95a164a5a6992d42ee1611f0b69867aec5dc3e76a5094a2e16958bb18a4feaaa4c2c68c6676af10f31656c308b1a32d51853a2e1e174ef27719121a5c2d5e2174b51c324d685d3c57cada71308b5a8ad5b8ad16a2553f312765f9314fb46162ceaf2831f698ad15a4d8a525516470954b9758aeb)
(br 71
(k 7 12 0x1de1df3185c4c779f60fb314b616911094b5314062658a6c424f34d9f64745a916688fb3155e16a309b2a68b89a570f1e69593b3ee3277889a3b4b85abc2d48b808504a745c4c795b89b7784d99c8b27a79629374a43ee533b8cc0c57916475053bc51ddf1340c98d4d3616a9b9591347616d3)
(br 64
(br 98
(k 6 8 0x488f2eb0eb43d0ed307953aec3789b5fa2c4e4f62e8e2af0ba42d133ee9e19c3acc380d649ca46a60ef33d3d391768a97)
(k 7 11 0xb734cef16743da67787595f0b21e43dd6d3a4a5428d6e77857c75a644c504c95bbacd3a9c049588b1ee0628caf2c24757eeb85843bac898d644cde43a9475a8c35e5675a5c52d2b35a16af69b441f6c3a789fa6eafa292f848519a657a6c579a668c2c2fd0fbdaa68b8994915e87d4c7dcfc94c0e7719))
(k 5 6 0xa32ecd30b76889b16e91628d744c679833b8cc0c3165e16e9128d7eeb))))
(br 130
(br 120
(k 6 12 0xa32ed0f25648468a772ba198a4ada651616af2422bd0f9592d25caf858a7c2c2ecada6b92564ae1ec315e202a7cb457cada64ae1f13031abc9ec3e56316523162e187010e2c507d858b753ae642eb)
(br 135
(k 6 9 0x14b3ac314cf95a3e4ac3154eeb90d4c698a71d6a7a5cbb6289768ca45789b05d3454f37add2e53cc312ea79c81bdd6b726c4ae8268b4d0ab9)
(br 117
(k 6 8 0x40ce442e5a42e5225c94aee429525a8e8a790853987214ec048ea52404972ee5a2ee4215e37a0672c50a78990b8b94722f0b29e42b9)
(k 7 12 0x8b42c4ad8a85abc85b4c226d140485ae5462269b3140d717b0c2d5e35ca4c745791e67c4c8ec045193a2dd22b969d2c1aed34a889b4da22760244d8a314d342c4acde4ada2b75ca5c7d902bb23a6b84b977194741bda6256d342d2e5db5d023150b26cc335ca30c561a5ca59192652eaf23a405aed34e89b3ed0b21642e72af0c31bd36176161bd6e971ae42e724bb4d7321))))
(br 142
(k 7 10 0xc14dc9b8efa2ab4a2c645a88cd155ad114640ca334cf64dae44b4a5ce5a218a47b468a18aaf18a68b4e6e2b4c51a681b4481a56b794be41ad2e25f555053d8193d5050a15e33c8f6994645d2c425466986f2fdd6859b8a0a8d7301)
(br 150
(br 120
(br 98
(k 6 10 0x4d92a47abc972028b2168b8d32ec8b2de476108b1ec8f89857a3d0f391d61a28bced5e0de95275167114a5788745dd63ac47b4c9706f30a2e26ad)
(br 82
(k 6 9 0x1de5b93633cef2775785a8c778ad4ed1385abc8f96e2bc9f85bac28c87172eb283132b843916953087d19295a5441b4457ab4d6d30994a9414ee022bcef56a32bb)
(k 7 11 0x57a274f344c313e035b44b9579c5224c821d761bc861a66f48cd6af13245bad5a1722e5465d1c468a64519a64d94742d235784c9165d2ddd6ad32d144d88b859a644c9f48c899722966b2c26157c2c35976ef2262be46d3a082466f4da8c48cd6af2328b15ebb0bb91b4e9e216a334c5da16af2e485bae2e95)))
(k 7 12 0xaf22cd30ad75851d72eb5b9132bdde3bc6bae5a74b05c92b612b5362b56e69889a6c6b77a5c1dec14a84c95a69a54ef94aec34e2644e9644d2e4e44be26619b93912a974e8a315e3449f9df4151d2c34547390d337a126198a975cc042530f9c891a6d092be96404ad2dc91bbd2e2752b0d74ed2da648d76f9))
(k 6 9 0x17609b429163ca3e07310ca4ec846992e1ad5e5d91345898c3c5cc868222cb913995a46af3ad4e256673cc53c3d86f1))))))
(br 121
(br 120
(br 128
(br 130
(k 6 9 0x27eeb0d19fc7422e7e579ee1ac62a9dd72b15f131724ed76545ef1f0c33b95912e57cec3e9322bd6a5f958a325da327)
(k 7 12 0x8c8eb1169b2bd3249c57c4e8215f13226f7628c31ee51b454b2d2622941c49995abe76758eb18a8cabe265653d232959664f15085689726194a1d69d14a8b0d15c93675a143ad0b3d3589b16a68cec2d4d18fbad275191729c2055e47dd6b51d68b4a88fa57277bcd447c759764b9166f1764fd16cf15a2dcb54ca7cd62d45296a9913a33d168514aad5194127ea513d4fd36b511730cb538cd5ef1d))
(k 7 11 0x7b4a936bb12aeb3dc4d461c0e7a515357bc64215ee15f2b82837bac96bdc11f2d7ba1e8b127828ab9d72b49e2a4e4711eead96abd8b130388f31d818f78584752d51c2c13675a166a8ec3e3e18a42c0c9ac8481a8c96a8a9abde3222c758b587c741164b97def2d89867a164bcfd0349c27e4ef71722e5ee10ab91ee9b4b92751c7c9392787c4e0ad1))
(br 92
(br 130
(k 7 13 0x11f0891f52f210a2c7dee1474b26a4da165ba5e422569ba7719818af27e57a133b0fa51922b70f2484d13e86f18d124993d848f93d0d15bd064e49d038c89d0c380a327da5e425d07d9a3278c87da76427104ec0cf710b3e94eaf8c92149e020ba538eb37abe27392424863e899f64ad033de3249d0f4649fc848cc24486568cbdda21f668c9c538deeb24e8ebde0285)
(k 7 12 0x40c972bca30d651a16aa40c25cba274973592a3454727a09038c8eb48480c8c7d8959884da8c958086f9e875a1f133ec43e8298bbcca43ceb3ecef3c9032de85c3e328584cd493a06519417b81bcb71aca3a0bbc4654625f197bc06131d))
(br 85
(br 130
(k 5 8 0x8fa4e953ed1927e7b9d614ab530e4f0112e8788ecae0625e4ed11f6618c33ad16c5)
(br 138
(k 6 8 0xef44c475317793f80c0c80a7e87a2c4d90b6b9134f49513f49e12ad778449226b25602972028989b3163eeb)
(k 7 11 0x2b64e296168c8d15b840a5dde2dc529df177c84aa5c8fbac8fa8ef780cb4569277da263dc90a270f8c84f5194298256a5dde27e9716352ddf271868c93d93a4303242899132563eeb22e22e26938eb4f8c33ae3ef780cd42dd033585bb44c53bd093c90f21eeb89847a7e93a3e27c2d9168f9bc05ef1d)))
(br 78
(br 128
(br 142
(k 6 8 0x25c27dd64bd3d8189b4b9ac5b9414da3222cb79ebdca096a8c9360e2b568a8c2dc6f2d5d613e47c9c16e7a5058a857b9272154737)
(br 130
(k 5 8 0x15f1309757c84f712b90bac2bb2b4f5322bdf62953d2256a1126f23d8727)
(k 7 11 0xee9c91316157a543454a5aa8c2dd4a6296af793884ad430612954bcb444d467b8f73ac4a9a52e27ad73ae061064bb4447b0c3163e6f1ae7595e52ad64e28c849097b9d6852427b8c33ad099e8eb51c0c859d63ec6f2d4d1518c32d5ef279b8f740c972963acaf90a2623caf7b92c44dd6226f73ad094b917466073d15e8991f75a8c379863ac8f1ed6a4eceb448eb68c9edf35)))
(k 6 10 0x44e0a84adc49e0a49e12fb212ef113828ef84a5449c879d693c4cfb82b148787947c51cdd138e927087b066b1384b448e921204d11aec19a92719e62c0e0b19))
(br 71
(br 162
(k 6 10 0x44c8a93d292ad84bbc4550977a5c82a128c8fb3bd198aabc779f685848bed463bc42cad8aa0afb4655f270f220ad18c88cc25df03105425a2f7)
(k 7 11 0x203134748ec2482868cee02405057d8d18590b84c9c849058cc0c3460a80a320b52d93545c062626b1313542c661205b93845d2d0b018ebdc44c136979abdd030912bc44d5eb59a87babca31229796c9e023dc688cf77c9e123dd0318a47d2b147376885aabc4896e85a5e032782877a5c42e96af213031de858911f5f63ed0b4b92b3ed0b57c9e2b61))
(br 155
(k 7 12 0x7bc4d0314642845b5c9e22ca3378a3678214dea377c244c92a3ad193450a29c4f1bccf45852b4547051a28c919379356788ca8dde25a9a9354296aeb23a9a84d94f354750a5abdc2f84d94a6b3799e8b09da94b5b887710aa526c37bae6a16a990ee858ea8e0229d1f029d0b01758eb7b8eb93a065f13f51a4e81901759bc51b3e0a81)
(k 6 8 0x4dd24a4c15093bc5d8a73c9161755ec5226938678eb97c4e12d10bb24ea337a3e678939f428e9e9dc25de24efb183093dc93c155f19)))))))
(br 151
(br 134
(br 91
(k 7 10 0xef22d230305ca5e9644e4e699ef4f04e90b015c88b6ba9c1a66b4b842a5d7240cf702bc4d467b22d2221e8b6b84064689a5d0f1170312242bdd36d1192568b0d94ea1ac992031d0d73cdd48e95b454293134477a4449e2681c062b09)
(br 86
(k 7 12 0x4a451a06699361f2bb22dae3ed5e4d4819f65d1357d95d23611034b44da2cd389869bbdae5154906f77d653584ac442686628c50fb4f24e69a6b09819277dcc4848a23ed0996887a2a81a6c4da8c1d5369726a62abd93011ee35c49df6af388fb2bcd340cf79b8acc3d273ec37c0e2626a62cb602d1)
(br 76
(k 7 15 0x2bcf743c57d2d032ec1cc68a029135cd61c4d71eec9193212073115e8788939c04f62535528e7bc045a8f739b25f6213010bea7c0cfb5dc9c579ee246a313f4b4f751905578f437a46b58090f3dcbf22b2d14444d0340c15222bdae1f68148c195f66f5d85dad51527e5dbed0364a6c1367322c978089b64864bdc974884ba4437a6d76c5091518919acfb4b89b24425e62c9819091224dc0d76ef)
(k 7 12 0x48cf701beae9b89a46ef0e277898ad5094dc0c426c298bec48d5e2e4af9a8b52fcd12127b95efb938fb7781bd6b031a226a7584c8c2b9eefb4dc04849a245842c24d19188b4ec7da1268a144ee2e68ce5021ec8b13b69c5c4b97e80bec82a6ad12ea4448881244465277d98c48bbe1240cb53ec90a020ca81b0877a5d0b094daec26d0140922464b0a440af095f92e40cde9b4a87dabc7da6c7da44e2c9))))
(br 130
(br 91
(k 6 9 0xf74642944286b3dd2eb995b442e5a675b5c5c891818489ee4e344b987845b1484895d04deb975c4c8e9728981bd3a5cd05d701)
(br 96
(k 6 8 0x1a649c42532d34ab5c4b93a5387ba4484aedf719063257351866f478af09a9125669b5d02d11ee759131bd3549d1e24f3d4d4759bd3b01)
(k 7 12 0xb9176fb0bb7dc64379021f647626812e522d12260c71312740ad4fb75c0424ebb7d8959cc9389544da73d6b86724ed70819ee9b34e568f113879033dcd349d13489276ba05a22446991d5dc7c4892149d76fb12313628730a3c3cf7479371d687d4d029b1768ea2625c4b8de730ee9d75b144795b585551f73d4ec9e0299)))
(br 128
(br 92
(k 5 9 0x4bcb51d1a22544d9d5f63be8224e96c4c1be1319113a0a5b750d129e464e5d6af9aa3aa3)
(br 78
(k 7 10 0x24e5b85fa658a3ad277ccb413b939373d5a92144c3796eeb0e25b93703aa89962890d566f1d206848adc8cfb938adc9e2610ad112740845c74e2b5206428e66f7591335c8192e93b0c2d4ee1dc8937bad8335)
(k 7 11 0x3ac77c244592f13b2cb4629de93c5422c97969133ae2ab7127455358491549e2621296c4c96a4f1575a8c45462cb5d6475ee4b515578eb5b890a125abac89cb481a768988495f3575c54898f72d5d71d5188aa6261860cd6130322a4b5358fbac4c91960abc9a8c58ebdce73713144c52df681c25279a852e1293bec9395b4bc4e5a3de3a05b06f87a2ea7130a78795f2b0b726e2619c8b28ca79bc0e2a8f)))
(br 124
(k 6 9 0x15b132270f060c25de2ec939df097dcb49895a44d8a22c3296a5bca48f0c5378999194a9d68c74899de1df414858a0af95a3da315)
(k 7 12 0x4dd2903cb456e6283eb45a71309b8987b26cbb98bbc2b5d615a25da71f6ba323244c5321a335608892e56e56bae2649d192ec93ab45c8c92ed0a1ef3756cd5f658549075a3a92912ed1d11d81adc1a6d732494aee7a98a644d66234cc90e6bb9e8d32ecfb8cb04948fb40cd347ab5df09)))))
(br 156
(br 81
(br 134
(br 117
(k 6 9 0x44ca727e4fdac1030b5795b0f742a6b274f88340d2737b449bc5c4d94e42c4f8ded38b88aa045ca14aa9f44ba4545688851a67d2056b1f)
(br 137
(k 7 12 0x2b67d08b38922217175c8911d4fa770aa698ea22d921de53da68307cc7ec2a79de753e8f73c478d6d5e651ee26440cea16d227da78710fb010ef389d4c95aa6c207612c49dbc4fa4d49adbca5dd4a288f488f743dae2ead11d7891d1e291514adbde3e26d9e3c4f92d5154d55ed1)
(k 6 11 0x1bd722455e6b23b1f0f18fcec16f1d4285cc5c5cb466a0faaf5aa024ed1d49c48a3a1a67d5cd3e0a53c389729bab72729e1f6b71d7b931475df0b11929cd15c8d11a2b9938ef10a4d8de56d3e3b03)))
(k 7 13 0x52c741f4a74795f05113529192d63a9a9137b91581878a2b137cb44464ad8a92d47447a3245d5b1585856c4df2ef1238fa1611967d4d41899232325797278c5c78c7c4ed0b68c9c90a3eeb2323449b068a336f91abd3a22d1926c45ab51e0eaaf5cc4e6a4eceb19e5791947c4e2a0ad91f0b3ba332724e4655e26c8f67c4e0b01))
(br 91
(br 130
(k 7 9 0x14eb90f7859372e46ba9e0719127489ae10b0335c45bad4e1ef2b12e7b9163dc48b4cfb0ba7c349582fcfd0f8588694390c3d2b7581ae567592b85a664f0112707d5cb4e9e2e4991f4ada2c45a9e1f13)
(k 7 10 0x1d70d12791c0422b19819f21d71580903116eb86c84264809827d17296982d14b86f182a77590112e7d2643e51f4bb45a640d4f101a98d18690d475e23aca5252869f54f0f45c4c18a4b5a2f18991d8c875a272d80878c4ceb1e31d12b7c91f53e3b450d18590b44ceb8eb161af7))
(br 96
(k 6 9 0x1130d3899376b894c4ddf0311f44da2f911d246330506bbbcd344e2a564f744c618d130d22ab1ae618d343c8f89a766a3ad0b18624f1730d22ab2261ecd342dae61a74618912bc8789a3e0b01)
(br 123
(k 6 9 0x22f2d89bc403dd6457a96272d78b4496845aae6b011e245dd60e2f18e899344acc5c23e3a8ba28992b2d115957923174758a2bc47a448e9d623e268b09b8988b7595e48b466b0d)
(k 7 11 0xd18ba1af911d7892986c0c91a2f0112d455f24b5e21594d5a2565358bbad0386878a1b3b49c93a3eeb80a1c789157c89112234d0ad71a28bbae1ab108f33e0623c47c0ceb4890d3c44888f8083eb15e32d4b88f07d7891e97057869e247a45a60f6d33e50343c0bb0b315e2246028f4588bc348691ef940428e68a2f0da289e8c27d2458a0d70b1851d52bc55f13)))))
(br 161
(br 96
(br 128
(k 7 13 0x18684a549da8e3261691ad45b85bd54b54e8a3478eb2bca39bc744f95e7b94642ceb4a83db5ceb0d72168fbad3e87b447587b6bad487b0d3a44c89c24618b589c3cf716b03478ef4fc899870f14e5ac0c898b543bad57351d621ed716e5a90f53bac87b0d3a0d148987271870f21eeb55861c3c61c9d1f05)
(k 6 9 0x23a9abac44c89bde6ad1113568ad15b1396bbc7783a96b1d68be444cc6448c30cb0929e3211d35c9181c644793e49cc324eaf41887abd4f2b1275782dd2eab87c4da305))
(br 86
(br 134
(br 132
(k 5 8 0x3bc6526240e529699225caf91a548ba3a91d14918eb202af1929b30887bada335)
(k 7 10 0x1031227114578c4c78bbc818b73bcc54b8875d8f1579273ad0316e21c9162a5c3bd2e43aeed6990ef42d2e49d465d85188f2dc4dee2569abdc9ac04a2bc55f1712e49d46476067b821c7787a4443881a1d9ea31ee4b61e978990f47d350918f891879dc4d50a9f21e475354063e97758ac9011c66af7123a295962bc55ed1))
(k 7 10 0x11322e1e5a31d4b49aa3a25c7b95e4ba64d19690312ed155c0425d9291923a28f73e5013bd4a404a51de68d163a44c30bbc0c30f55c0444deed19ac2487a323dcd18992315e75c2c4c8af688948a557b45ef13968518b781d148ba142be26344ef51a963af1))
(br 130
(k 7 11 0x5ca5d0f172f705ca8e430b44c8f8d7a588fae6ea49c80cb6c23dc6b42d043dc9bc0d138c89f44d7309039cae1e2e4d7818897594607b6bc0c87bad0aa71136289b244eb8686bc3d2727e25a778789f17e4eeb80a64809722e52e8782d90a4bae5ee172f727e7ba8e1643e260259e51f4723a849af0b3dc6b90f39a9e06d1)
(br 134
(k 7 10 0xf7226779e27b927226f723a85c0c8093eebb5a640f187a067ba157275a9c48a1e1e487c4d2e23ef122727518429230f0831cd22bf1473f12285a3a798185192e48c4deed111d819133dd0312e81dd4ea48c8ec6440d75a3a1e8e90f759e50b09)
(k 6 9 0x75c3c2743ea5e26f92167c8a3093bdd8a9907d4b946d1808809d4406c2a5266132d10328d4e40ca36883c61e4660628e02a709ebbd728ca030942875c4d093c43acd651c05331d)))))
(k 7 11 0x23275c248a95a9ebe489a168c8eb465138491522b3d3dd137cb4415a6bc2c94ab29690b3ec4e2a4d5174ec13e56cee328ac0c2c4a38cc2c9895a8c88111ec92de5b1384bbc22a9aabcef359357b91d12b358589bc0c5794e7bcac8e9198ac4c5a9094aa3a0e23aa8c959ac2d1e2d4aa893cf5375ac7413e42dde738490f6190342d3d21e85a55ae49d0f75cd53b01))))))))
(br 86
(br 142
(br 82
(br 120
(k 6 9 0x404e91468990b22ed3749133a5df5d2021dec734e26495ee216879debb749b444ddef907734d223cd0f458859a661578d324e8cabc1dc870f749433cc79a4546d1)
(br 99
(k 7 11 0x4bcf708b88c4c79a063cd4626c9122e26d121240e22030932673ca6c5062a8b899410ce3d9171151bbc92917495e615e7b26e8609b67c8c57a4ef324e4dc0e5e127929a2cf19f231df0311e4587ca148b3791949da2f35191519e97c0e263cd4b2568ba1495c0def01)
(k 7 11 0xd3075c1d0b49abc33d22a3068c465a9ca1206f68c1c85bbe2a8b21222d8af71131d30b5789690b84b3c49e16d1518265930111f42d46d175884a9667a17076987cb1462c05ee0a322dde22e07111929ac047b8996989967a442768bbac93bcc67c0d46d1a2a3c0ca448c21deb73ca2d8a21689bdd0311ed3678e922da2ab)))
(br 76
(br 116
(k 7 12 0x87a12f325a84a6f071e30b1e685bbc63a132311335de284c343be1e848c72a48698ebb4d9d442cf75b877548789ee93dad4f217092a8651ec79c9cd30553d9170b578af1eec72a4bb0d1898caf14dd1445877bc57622c919ed8e1a278b4cbb22691b1d36217374a480b1c9ba5654bc485b455f151ee4e91e0f6f7a58f743c45adc8f79911404f763863c043c98f1515663c3c54bdd36c5)
(br 123
(k 7 10 0x1f281c445598e1e6979168a34c3da56af26d6a2fc9b2dc4d9d6d392c04978eb18e9b1e253d3788c2c89ade8a137115a9033ac9b19e63c2c4898eb792c3498a221d69d136ab0f63e92d4db1e02217112dc23e269b2725bbae1ac5)
(br 95
(k 7 11 0x3c6230b35c42de244c45c8c928939ee230b48b1c41d0d1113db1cf1488f16baec40552939de21a93a971185abc2ecab21aa5c2e222169d31e465b8774984ad3a931ad0b18e49aecfa2750d28649cb792bc5af031e286969206859dc1e325868632ac8f4be03272e8f16490d41c93a0678c949390d3bd2c40e1b095b849607450b792bc4aea8a5a89d2dd0b92c3622eb)
(br 137
(k 7 12 0x11510d7889ebc5a21a31513950e1a50da2f1a5abc808f94062a22c859f49b0f2af78b1c297114560278b4c639de868cf53c2ae2ad17c90d24ac724ad12acd778c3c579f222b0120345479114e9013e55611ec5868d310f3bb45e2eb11e26d8e18b1121ac91a66f35854923511228b0446965f13c6f62a75262ac9d2a24eaa4ef0c73eb4d9f03)
(br 151
(k 7 13 0x212eb2121debb315f21164b95ef940da329045a44af26ca4bae0e445de40c3e4f2eb8088abac799d6819e5a28f22218af9688c580a7440da2445de2ec7b2bc81a6e02c70bb1de80c9c80c26461ac406127d26e070d)
(br 158
(k 6 10 0xbb0f169a061bd769b0bb778bb838bb86925454f168abc84a067c9a221ed1789034356ad724e78843492b455e6bbc64625c78aede669869b5c3c50d37a6e066b)
(k 7 10 0x1e2d10af78a062ddd70d08f759033ad922be47011a21a32718ecf31602f321a08f4d95eb54560311068d268a34c85abceb9b93786c1c75a06434c243c6bbc50316a4358aeb3b9071d70d1d6d1888f31a288be4a8bc44889f2a28f7595b57c064f25)))))))
(br 100
(br 120
(k 6 10 0x9734c34d1e7b1ee933ac4542247186ad49390d69c96b63bd011399d838ce5438bc368aaf10d3c9463e49296b0d21b451270389a6c554fa45881a8d135a9438b88b14b3c9469b24e4ad7)
(k 7 12 0x9b22c759ee931073be122bca46990f22ef7898879e4a34d8ef4055e16b014ec83c5dd68f1164d8611b4551955e216b79464965267c0cf7988929170324a23c57a4d6acf889251094b9a6819eeb52069b1252571793a12af80c345087ba84f989a022248f21677a2d5e1e43c9ed36c7))
(br 58
(br 85
(k 6 11 0x101202445a30316a68c4c879a2e911142895c04c2406124456af7069a3e0234e1a24e85cd48fc44976891f116404c134d6a8f89847a02d31170972547b15ee1828f22d7eeb16e43e265f9d2d7)
(br 103
(k 6 10 0x8f808ef88a8c34d1e5488f518d32a58e345114ec4c1769328e1a40d3ad7051a249386889638a1444d14eabc519ee10130bde4a28caf1d2c7214bb21a47901639861231da29b)
(br 91
(k 6 10 0x2228b08b6b93684ca44b8f74d8bf75a3c808eb5fa743acf70f250b4e4a1c5012966b93711458a184c34184a1406262032f20680c4c80bdc84ba536c710397886c0c4b9164db1e2610f45b5dd2d1)
(k 7 11 0x9728cd31465fbac3a45abdd36304bf345d68f074b5d823a5a29d18a5f8d72bda23dceb1a2af9b88997f030eb68976444d15797e65868eb22674b5c49de6819d606f4dc0e2674b44939ee35e06bf4e860bdc9b2267b97eaf16a144b53dd8268bad1e93))))
(br 52
(br 85
(k 7 11 0x17eeb04051eeb42843616bf48bdc8984fbad0d3c8aec043cc35ee611ee699ae759030bf48bde6a23c9718e4792e912e8bf35ceb49c5c3c834c4592c05ee34c4dda70b748eb232809de1164b035fc24779aeb512e33ce948840d275b99e91017d2dd68f28a444b78aa5cf2d1)
(br 91
(k 6 10 0x1d289b1c80b4c92a12eb10334d1e24a62c053a26280c94759a7098690963869a3c9731da33b10740e8240cf7928869ef0342e121d29125da3291221ee5b1bd3a40c9768885a458ef3)
(br 73
(k 7 11 0xf71a2af1033de6238909488af6887c9e685abc7caecf72bca4306067b862b04d1758c125693afcd157a3c6ba027496a2172743c89c0ceb62885c9c95a16f722e94c0d7e3a4f71ef134ad0367a74758b557889a16f7253035f9033ac899d6af6892b40d9f0d)
(k 6 9 0x1370d091849a2c721224486c464a5aa74698d12169dc258e8f15e698a59e4bf34dd622ebf0eb5fc94c525c305ae24abf75a153a42c7ba6c514a368bad1e9f))))
(br 124
(br 85
(k 6 10 0xf73cd130b59389762bac7b91618a7926d6a12747dd67944da3350d122e267b97e931d6458796889b5ac441225b9270f137031268fbae26314b733dee0eb92a2c40d2792a457e45)
(br 91
(k 5 6 0x25cc73ac4ae9e40e4a20689a45a3290d67b868a44eb35cbaf3)
(k 7 12 0x4950324a5a9a31324e81a262d5253468f2910f89c3477a06c71d643e261524899481a759e3dc7bcdc7ba74f179860d2d2b0bb2be5675c5c7b8f7898a92d49d81b3c388c1244af35e523ae6e78bccba49cf710f979eef30d7949e30313797bac7b94f182b58786293729818d178c4ca2930eb35c6b881a4f25758d79b9453a4ac1e5a2eb86879b45e29f)))
(k 6 7 0xd12d47598c47a6e78bcc958b5758f179a7c8a9a22464a5ab3c5a8479e5a225c79a2dae0ef638ef22b0b5fa2d22ab)))))))
(br 134
(br 100
(br 87
(br 120
(k 6 7 0x5a8878b8f22d5154cd643d8a1c5d2538943494f34514f28717a287b90f275a92334cbf2de34c9badc4e4a7d)
(br 128
(k 6 10 0x12711342e4f45091a4e23e57875a9454d49a8f7a2cae2e1d53584d0c4af0e8b935849457dcbca28d3848872fc34a8e4f25)
(k 7 11 0x2161ed2789bbcfb1137792f7dc2489a167d845bee5e26a7b4aca7c2e86f7041d25acbee2a43c7dc562610b3ed3d171df253ee4e0cf0f657146979d672fb07b959f685bde8a185354544590e6528626cd3979d612a1052cfa1f5ef2d8984b926b516a929f64e22e92c4d0b3ec3d9164dd2f7d87529eada6e8b85bde8b11)))
(br 107
(k 6 9 0x212a32129721e8b1134584592f2f227112c5a6ef109589071464d50b45c966210b45afca3c4e23030b5818b54b879519034593b12a45c5da6f1)
(br 77
(k 7 11 0x3ec95a5c859f6a32167db1c33e570f11641d432dcf25890b519434d65f031e281a0e67b4c8a86f3be064961e25caba8c1e532c7968a7a4b151de97b1d5740d0f458f10de405113aad4819e32569c4c43d16639155188f95d2f41da64d52909392a6a1df61576532f8188f06115ceb2f41d2f09)
(k 7 10 0x455031ecfb06b2658e51cb45a9f6f725e8782b9d55243d8a77a2c87a064b83bd6a971e2c7968975144788fa1ad5ee1d45f87bd151f0b21e81bbc8890392add1616e8b22297a5c929115aa3da67d0ef2dd160b73be26754b84bcbd3b6983d9f727075519171912e4bd16ef11651a5e27703a1cd50f09))))
(br 88
(br 117
(k 6 10 0x10b3ed17087216b2d116b5da1251c1e50e42d65a34301ae2f0bacc1c45a12b714544da22fc4dd1e43b46873505f47d762dc95a2c8ca26fb5f87117c4b87943c7c45d0a3aa7c0eb2741a3da311)
(br 107
(k 6 10 0x89a5c8990744da2a30931dd6e274a3678711272568c0c389de1e52742cef4c8ef8b89f994f14b44886f4d9e64a41c9ac0e12bb1594250a24a774889f26cfad3)
(br 132
(k 7 11 0x24a97bbc97bed23037c967633e5ed30bb4392f938bb4d8cf2ecac9e4456b2a128683d55de0b7035b9232dc9192f41cde9b69ca44964e22cfb7796e31cef2dd2213bacc954325e7dbbd0e2ed36f90c6778ef1f663638ef5f92f69851d0d2f0c643d4b77c4c67c0c5f99e97beca1a5ebb438fb44c879debb33d3735)
(k 7 12 0x49492adc4956ef706b81a162b3257db1c819f612e7977aec8b877276b792b4c22b37495a224b0312afb5d8f741da69b206494b77b9033dc7ba8d9e22ca32dc2067b9c52e4587151a1c8786f8185b15c5f7ba6da21b52d24a9aa8a79216f721677a2c3ec9d93825bdcf185837a7497a2dde1e481a748b5b9f4789f63c6161e28b7788b5ba458e1eed10f12dd168ba443beb23bcf19c96e978cf889f5a713))))
(br 124
(br 117
(k 7 11 0x24e2466ad113255d0e45d5e2651ec5159479475653e5d95951d7e9a8bf2bc4c8f2344d28f62c9495a2e4e63e0a34f91ed116a4cafe4f111275a86b0f25d0fa359c4750ea696890f09a9e5a31f55893a3e48dac2d4a95fc4533430c54ca1212245afe4ab7)
(br 137
(k 7 11 0x91939deaf0711a55ec507b4bd5ed11275787b2a5ee12e57c9c78a2a9b6888b1ee9b62893c944dd0c98c444d9172f63a643164e8789aa22c57b94363aac0de424f6a31252d4f6af939512864ae4b2714392a6b397b8b550c578b72f87b3c296559e5096881e5a2849329b1a284aad8e3149493255c95ee1de97b1c5fbdc9485197c3d16b7)
(k 7 10 0x344bf095878cf7ba6c4d59e3dd1111e4d5ee27ccfacc964eaf068c3e5e9b893c5d2a92b5c3152e35d4649cacb155e27b0717731176d7296a1a5f271432872f5d97f094c9270c74dc24d75bc8c33d5e4be1228c2fd2224d5957c945d89357cbe4efb)))
(br 136
(br 117
(k 7 11 0x2bc8f0b5346be34e2e9f05f495a28710b3ed7e1e5a2ab2dc689174f8d14388b345565d04f2bc9895b4951fa29e5a289847a7c4fa3ed37b86342c45aacb75f9d413d0e5663e4aca1a172557945079a29d457c95a22dd2d0a93a92a116a95acc48588b5bc957e99)
(br 107
(k 5 9 0x21689a4eef17691a2669bc46897e4f96e438b71a2e944cea4fcbb2fd3227b3f1e59f03)
(br 137
(br 76
(k 6 9 0x4da9678abc679578594578b1c6386b1ed5f271263584e9f59f0319e31c98afccf858b55488f47c92b4492b3d360d6458eb4513645c956e12e45a1cbe96596a458af7)
(k 7 11 0x3e8c5344cf57a4c45aac68a4a344c545a1c52c68c9d5e819ee1df2710a24c875a94792bdc43c0d9e25ac719e4ec0c26df662a4a5abdc6896ad35580852fa6deed15b9a44b98e818fb18ab5345ee458c734c49c0c3151e8f9253459ef74d8d106568d149c84dbdcfba2b3d5e0b557b4445adc26ca97ba06cf09ba288b5bb4cfa75))
(k 7 10 0xfb08ba789e97e7e2665f0303a9332f53e0633df623c9f33e16f7069aae2e21681afcb71ee639a6ab92885a07251de819eec54cc9c176679745c6967525ef77d8cf4b47bc961631cef0c74cbc64606b1ed323ac8c1d6032b125438929a59e15b5a9a2f73a82f8ae7b4cc2e4eaf))))
(br 76
(k 7 11 0x27a24e5f031256896ef72067da2a52cbf4bd8b271237792f455f63ee4eaf19e2bc8b508c7489277d826e4b471256889b2a59e932ddee12f50cb74dcc4911f6688b7929f607130bb778d11de5bc9606d724e12703a186392f7d97681d845d8bb49a85de40d6f09)
(k 6 11 0x22cd116a68a629b35ca1c247d8d16b857b462608b9296a7d92f68c0c26da2f79882be26d184a4c4b9160f27bcc444deed14d8346068b6b881cbc6887d50c4c89bde12b7))))))
(br 138
(br 82
(br 99
(br 137
(k 6 10 0x3e99c3386742a6c3ed921f4ca1e6679847999e7d264b68f0da4c8a13e94115f394bda28718a2726d478ef34d466f1de2adf2233013e6721def910e4cc065e1ad0b2dde68b)
(k 7 10 0x21c7c8d342606d11034ae6214643c8e124ae4f012463ce4e25f0326f0b84bbc338ca314de244da24ef94444d98b39216629def3a5880a63592629da3f41262f30674b5de4dc452a2729b0ea43a3c939bcef0ae444d185abd4623c8b0aa77a1d62fb))
(br 120
(k 6 11 0x87a2caf1d277aec2ecfa5743d90f0f3cd243ac83a2264c3d1641da61d2799bc8598a6ba32875d9b485907698438ef8b9e68b26576951365b9de1171324a7962be45190b2dc998991328df2d1)
(br 85
(k 5 7 0xd10b7688ef67c0c2728768bac5b9133a61644c871e58a8b0d144606d3)
(k 7 11 0x3150eeb34c6296e2f8629415bc0cde77a2c438876890b67a8c444d1838cf0a385b44a0a22c57dabc758e926280a83134587d2241b516911e66157840d019d9091df2d85a8d9e22caf42c28ce957bec8486722d09a2c0c5884394658cdcca28cb141bada2162eb1f6a32028c91362a168b1137da2280abd920a9d060e6120e779d31116f74b45a68f))))
(br 58
(br 99
(k 7 11 0x12d29e96becd121677a2c699161463bd16b1a08ef48cb7949f27d0f98987796f4f48d623ec4b8db2742c55622ef43c248189528ce97d87da465bca5353e4c9898a344c7793580cbce984a6c9797e1de85a2e262fe221f6f91f71167849e4afb21226af34be26a2c0592af)
(br 85
(k 5 9 0x45a22ef44cbf22221f3589b44819134252e40474c2535445a69b1e6d71392968fc45a24457eeb)
(br 71
(k 7 11 0x3ec60ad422d627c9f47c96233d4642c64a8d0f092268181be06b132516202c94b880b254628d2f3a4809931369a6c809a234e22344859f6bf4988cbeca2c0592af222216a2c457e20f3120eb125e9ac047d9115053183897d6c9380d4c445f680d15920b549cbc4be6a88ac5a2eb)
(k 7 12 0x10935c4d9ae3ec7799ef943a8c1468784849d7daf03136d31073465e41d7eeb0fb648a5bee22af0930d145ade2619c9728c324e2609a28b21677c250e34c48d62bb4d8378fa2dd16689041f4b581d7c89952505174254f4a89722da3076b90b192f31a22970b64888a0ebf34526fb5789722291992871f668976699de9b10e1bcef45b5c7d8fb688fb64abcaf29))))
(br 46
(br 117
(k 7 11 0x17eb110ec923e4957ef916e6998a4bda207962c0462b45f213221c99a9b44d38889922cd15893110f53045a55063cd15928f08bc1d6245d2b22f074959247c6296f257c92b1a71f49622f117e588d134e22ab)
(br 107
(k 6 12 0x4592643c0c45be42bde622c459a24126e8992bb6a775f8187d22c45b445bc95f2254a93460e41c4994645bcc92895a4d5e5d91393be4af291e6ab069c1d923cc549a72b88893c9445bcdf2f1)
(br 87
(k 7 9 0x1070d185bec42c8b63bbc749de3c60e2a5f63eda3291de42c92bce0e4dc195268b495f64acef1e72593c44798f183892a235d11ea97db24176f3778c7141b0a7a92c9df633cc13448f19222d32c724e79bc626f9)
(k 7 13 0xab48e23011de748ef9285dbbd62404ef4cbcc31e0268be449562495f2fb0b768863a2d621e463cb442d8e8b4c90f21645b1c858c740df645ca440df63c982157949e61965e9345be4304f940d6a7d8c740ca931516c9438970a994c0ca08a996b1c54b4c40ca322cc131cd3ae8a331cc125279a2e924a4c768ac44b879add1660be4fb13))))
(br 154
(k 7 11 0xaf0ca5aca4689828f21275a7c8098268880d2c849ae75cf46bba622ab1ae25f1322675b45f244d170eb55a2e063bd111038b88f21d9f2f08521e9e2153e91ba6120c79bc24eb067b1cbb4393731e1245ba5397dac43ee223e503978d715e2bc6f1167b21daef31114395efb948f32264bdd61a47979c04939d657bed1e0895790f011168493657bed8ec9)
(br 178
(br 100
(k 7 11 0x206fb49c459f6a925e1e4992d60e42ca340cc77d87da07291493e4f28f21ef131e269b0f183849de6f10de4ca26c7516024a45f90e9392789b1c8cd15f6af1323ed0e404a9cc47dd151e41de2eb20622c4990e45c0e5241d31495e2d7)
(br 88
(k 6 11 0x1a7071a303176fb1df2721e818bf12948d2f77b1d1631e5a69c4c1bc931de68a1c6997657949561a72578b5c34ca4d060e7d897a4c69c45a2eb)
(k 7 11 0x83a5483cbc2dcca3cba448e0277c9c3ecd31e30b37a46404859a707252fba29013ec77a0226f01888953464b4b2fd2f93abc698859531120eb75f92f68bac77a063c5a22bc30a6c7d698ef34d0b63891ce5257c8458d157a4c4d8fab721e3cd5e2dc45bcd8e69c8e5313)))
(br 100
(k 6 8 0xeb98c1d250f3450e21f67154ca44d90115288a4afb43b1c3ce022bd25898eb24aaf21e0e41d3d20f31495aef1)
(k 7 10 0xcf2dc5bb4c4996f450f25aca4c716a2c9a2ab2224f9564f56ef90a93452624ac79184ade2a91d6d188883abc7da1ca096a78c4c7492389b465224a7892f63c8c97a7ab7445f2990ca3c8f131cfa1a47109368a14ac8d1888d15b9e48e1f6ef26c22d0e34c8b5b927130d3559e2d7a787910aab3c53eb1)))))))
(br 146
(br 124
(br 147
(br 137
(k 7 12 0xb5214b107518cfa5ab0475d4c57622378d717e91588993dceb1223898a68abd262443391f2b2de7b6796e9d165758499a2910bf499f53a3141ecfabf7b856cfa48a4c49b24a557bc456cd651df6c714f4999e11f418d6916385ac7dd62fdeeab)
(k 7 12 0x31df691282ac93a56556eb1761e4679de912be963de069584ca745faacf175c442b67bb451e4f8ac9269d6b824caafb126ac9e247cad5e12f2034b3de229908f20cbab11eeab0ba559e2934885d98f2d18a639e2af18af752c5c6b8c72ec55b5c21c919d956d179831cbb79d6463d1df709))
(br 129
(k 6 10 0x44c4eb5cabc24126bf13acf89867ca4f11269d6b89f84d0c788936898e5d8a791ed17ba6c0d745afc4ccbd2642494abf137badc1e54a1e44798e789f4a58988f2fdd6c5)
(br 132
(k 6 12 0xc7246af112eb1d6b71133ed8eef1352ddd63bd5e0d17595e19f292ac57a74e3352dc3255eef27d2c83aae47dd67ba14918efa598ebb)
(k 7 12 0x6b9d7170ef579af071de28ebf18b1f758ab638ef4581c4228ba7d4994ac53bd5f13117445d6126d150c78a6c639e255b14798d194956b789bdc2add635ceb8b8d783845b1c1f4a562abc3051e57baca19365b855bc58af789ce477863aed3617683bbd5e2bcbb6b89b2ddd72d))))
(br 120
(br 82
(k 7 10 0xef83cec3be1e40c69c1e923bca30d62b9e52ac927675a2e81877aec5dc0ceb162d3838d11b443843369e477a4e952c61e34c49c0c24d2a2ae9210da30f89d04759627b91989869ac5133beba26c5dbbd2b11)
(br 100
(k 6 11 0x1130937790331c87a2d0e1270f22e49c0dae45dd6952021270389d148191643d0314707207134d816a871e693414ed177584ab4c75c3c35927036bcc41d681a1cb1127132c844d26af22c8a7d)
(k 7 10 0x8097f2720e5fbad131166393641d5e17669cc5ae9510341c5ba4f0f3ca7a2bd0f89b44069d152b0757891c3d036b849c0cf731cd312257b46272912a3e8bf2ad220955fc4c5f8d33eb5d3311011693819eebf8989334c438874889b3bcd33eaedaeb1)))
(br 136
(br 129
(k 7 12 0x1363ed073bd0f090bf498779a74b67c4cab893546869fb5c93877a1cbf8485fa4d0b6bcdc8496a609273ae163044cafc4db4468b15ee264f72170924e89b4d9e8f15d4c8f720e931325754b3eb3e2633c990efae9f49b848931a29975a74609a249c498bf7b86734d9f134885ab45363447b9a3455286897f0b75aac588831ed3217e859df094387521cab2653642ca5aa2a795fa2bdd4ac7)
(br 147
(k 7 11 0x226ef0795786794a57a54bf958aea64ab33ca513a63abe1621c990bf345329d0d14392a5faadd70110b3ad3545d1e44d0b0d14cbad3a26b133ad56f70f72bc68a8ceb478a2b453a345563bcd11de3454a57d2c2be8e85c4d8ef3)
(br 93
(k 3 4 0xb50fb9684dbbe12c7)
(br 165
(k 7 10 0x28cd31f685b1d0f16e698d14d58a202c74d46987963b4536f71de68917345eeaf1de69867bcd5e42d8e3453519e23d8af37bc4c7d85fbee6a3dcd341c38abda20ae85a2ca328e85abc28e8f8995ed377c249a869a9475265a23cc932dc68a653a21f3534cbf08f3cb4556eb)
(k 7 12 0x1e67dcfcd3216849af0f0fb9f8d1a293526cd18489a91e5598f5151626f71575145fcfd56eb146579016998e48c19f0baba8c8590b77abc449e67d95785b1cd3849011364390b77c2455b5e1e3ec9188f31da27da6c4da16af1a651d43859f709067d1c63b453669c4dee54c8bd149d1a66891f5faadd75d)))))
(br 132
(br 148
(k 7 11 0x34c4d5035ac4ca3bdc42d8240cf768a4c3c9423dda2b71de142ef30849a4648cc2955d87b96a932dc21d9e5fc8e06991a67790f31cd32baf72ae5b9ee91c0cda3bc7ba066988748d76654a9233de6a1944dbdc378cb0368ac44fdae27ea32bcc77d95d15e47778d726c77a6a8731e06c9)
(br 154
(k 6 9 0x488f33dda28f0f767aac5660224e910c2f768b1c638bf27481a3c478634890ec79d8f72068f1229d0834890ec7678d33ed031f6f755ac44195e304348c301478fb53c81c8d8ec9)
(k 7 11 0x3ed490f749cc7195e6d10c77d9a63085b3ec69aae4e5dbbc34cbb7787bc2cd30f767a761a46d18493995e68f2ada22ed5d49d011a693885a4ef330b4421c6f1ee4e1bd762c4a130bbd8ea513b4bebaac8c12c51e13b23a475d40d8ec9)))
(k 7 10 0x4fd032bc9797e688d157c9c42d7e12f93a065d68bac3de6a26af728d9e3ad2721c75bdc308eb40d2734a8da21eecf116d155887a067b881c2d2a29681bde6b3125eacc9d8ea51a657a1e4d5d62bd352564e0a5c3d034dcc457c9d8ec9)))))
(br 98
(br 150
(br 136
(k 7 13 0x1a42c88768a9430952751233cd0e405d2345ee18f4b2ecf752cc43490117eef3a899488ef4bcf752c9c21dde1e2c92944e91e838ea2b68f3c59223cf152d2d5e1e66494a1e66523ceaaf93855c04f13bda61de99132459d4a51ac19d32264a545c2d8e4d4d10af5291e55c5def13)
(k 7 10 0x7492f939d623cab246c7899133dc30aac4e62650c4391f134be4ec752875cbcbf1e6f71451f56b1364c048394f8990744e2e10f0b10e21e2e68c1cf710729ef34594341e822b2f70f7acbcc69917078b8839e621e829168c4d4af1))
(br 154
(k 7 11 0x24606a50438f2b5758eb1e68b45dee2bc44cf730a2c7b8f2ab15e7b8c2489173cd433cb1d4b012164044596b0314af7988ef0ea34c04911a2a59382bd6b01016d26b557bcc5288b2d5270311e1168f31d4a29556f789c4493927888693dc7920295abc1a6024e91f55bac459a2a5878272989d56a8f0d2a1893abde6932521d6b54798e871d66881e51eeb11f759ee875a89c9ee8745aac3c8d145a9626f9)
(k 7 12 0x44d07464938c1156d11821f55f2740c689163ebc62621f1f41c264851e6067590f40c8f3c43caad2e45cd17b88f272ab1e6f145c4e62f92065288bbdd5e0f9a5abcd30ab8b84ccdcab3c5f2f70f93048b4993224c3dcd2ab2653652c0e2711)))
(k 7 12 0x2bc69bac42d5e4d49ac7d0b7589b34d350613eaa626c9069977414c81e6021d5de8f64c24839097d8fb1262a4d367c4c22d320faaf49827d2d2743cdcca0d33be96af15e67ce4970931ed5e3ec9d3a21caf3ac3ea0e425dec915e1eed34da64368e9405099a857d1509779d51e3449b06968bac799ded755c443ee228390f3450120327579070d19aa4efb10e25e22ef8481e556d121e8fc05d6f9))))))
(br 98
(br 142
(br 116
(br 123
(k 7 11 0x9b49e028b8525375b08147877558ab45d2e1ef314e1729f29479a6e4a242a51014958e9b4c89961c8c4f94a14d56294ab45a2e2949b4ccac1329b638b9132c7136ab878810f6a55789b2e42568129d72ab2942a5369947c4ca49e626c53558a514af32ad1613e47aaca58b9414c41374195a4226e934510252cdd330b)
(br 121
(k 7 11 0x132c708b3bd02af132bb2ba61911a7a52559295d834a9432a0529578a7a64af63c544ad2624c99488b95d84e93e4650252c94c357c9c24d222dc5da6d3224c2da2e295a36f4e84e9394c516a5558bb116af6389d494a745c9892240d75730f)
(br 130
(k 6 8 0x4ac95c5d131a62be6e09a919484cc4d8f150205374918e29556d18994934445e734385c3c56da631e5626e9945c14c6f5ccac9bb461727)
(k 7 11 0x43c4c94f529733f09f2962eaf05d8e699548a0caca0bbd174089734c94a76af68899344579a73704b40933298a85d9a6a5116af102579765b8eab990889ca44ed4eb93461f0713a528919dd321369930eaa1323d132559e62a2047522c2ecc74da6457b0e5a2fca08ea4c8c78bcae4f01))))
(br 136
(br 123
(k 7 12 0x1570b3cc1573fb38f324a53aae9f0309bcfe462fe070104ca6e464d44e5515150a9b0779f8c3ad8a730cb5b1aade71f23e5797e294b714f7cbcc5fa653a29f353e51e3cc5fa647ca3e6e5c88b11653d1f2fd36996387cd3ca8a8a23e971f0a92428561afd571309b9293f07b23d564cd3e062dc752965f8b547aac1ee3e5f92247c5de96bf23d36998985aaac5f8b54da66170d)
(br 95
(k 6 8 0x115226c72ec26475968af7cd2c264af85885a469b2be033f123809de2be172703ea752616e9b3a91340468c950d31d3213a9fb0d5703)
(k 7 11 0x41c30c5f9f93f3044654e9d2d53e4fddf030d15292b12621a68a4ca535c0ebe3bcf943441c9b3460263a1b034ccbc27d2f868a7435372e60e18e5cc0c266862be9f0b77c84a59e641d4f778c718eaf1a663bbe422944e9829316e305267509b9791e8689b63a644e98251c26d324596b5f1834f478d377aae0713)))
(br 96
(br 130
(k 7 10 0x8f44aac1551e558e6990ee4f49fc66060df199392541c4ad332f39a7427d122973731c9f40abc1273ab451e12b1cd37689350224a932029909a5b926d1638932649290349e32814ea44102972b29f2b2aea4e2e27c971e641e1649e569d378aea5c732448196e9d538971029f10b24f2b5792e81a4d6ab9)
(k 7 11 0x4c9571320e1564cb1e26f30c72e5264f956574759eea70ba5fa4c9f17eab18ed13485fa921dc35c9da29117e1dcbfa48938733bdae420de7368bad3301052e530317ec743d2634c3d91ef725d3223d133cc9f5782d51e2fd3aab047cad135a92b3453a93125959015f87968a65d6f9))
(br 121
(br 130
(k 7 12 0x13a63a64548a95589ebe53a710af26e8b2750721e6395f139c8bb41c7598f134c9272ec9f8c79397681d464a81063c667223f494c9395452b40c5c98f492335d92a44274ab38847bdc8c95908f4e95f5d95c9e4a0a97b98e77257274cc0416e912a452aae1e10247a44b52569faae0610f40cee93a658ed1)
(br 123
(k 7 12 0x4e5570f0854e52b4f6a210aab31e63130619dce227493c64244b92951e4f95f2b27e81a6e4a14b1374140a3c95a7e4ae82b727d0a14547bac47c9c5591e9b14b4b44e93e47d766e0c326ceb3ca068a639dd3301)
(k 7 12 0x41c4a5164ec0c3be4e544d1878a7346062ae2a40d0f41c688a518e99378c74792557c06967926220f511162942ebad3ad17c8b931c9d132b50346a30349e4a4288f274c74c9e431ceb498b5458eb4e8c730ceb4c976032f05d8a8295164cc558e29ec70f245aac2bcc326ea22748b68be61e282812ac4c88b274bb0121ea284cad4a9a890f4e88157be5d713)))
(br 131
(br 76
(k 7 10 0x489370b12261a5c4dc3c8089b94a1abb14a3e5213986f1f28f8992121ef94db4c80853c8429e4268be423cc21372f3bc068a45d253465286c0c44cbf54941409a24de420e277204948679bc860a2748f8de73035d1502479844866e4868a77808774943bcc505262a8afc8296b3cc861aeb)
(br 66
(k 6 10 0x90a5c40a5286972bb34c26cc37cc3c3a91e29c9b30d024053a4947cb0e520eac38685a8f281186755cc0c54a425051722ea726ea2c05024f4bf4861aeb)
(br 56
(k 6 10 0x2bc4b9514e52157c3430d2e4fad47591e15eeb4992b1268b11641526eb61aa45f8ea4a43ae730d829929116a3ca0ab925e908698090f187037c8c3242eb0eb499a60a9d)
(k 7 11 0x12945494c0c529034e89d2e52eb71a222e1e404d1818d1405d68f10243443662409742be969d9d6d19788b3e47513ab7909290d32bc8b262b5478d14ebe6262e48997234ceb53a0486a460b3913f3444996f0d758478792fd03451a63453af90ea27ea5cc65e5fc360725))))
(br 91
(br 146
(k 7 10 0x10141422d0b82c3c2750227e8797f0d489f211f274bc1f295a1a9d93afe02eb192116a7898852449d5f89b24c28abf80885a6cc768a64989a280aacf227486cfc245262454f510919fb460b0321a26e0624681a57010eb3cc3532204f913f81a570155895a06812570121a85a5681a460af7)
(br 156
(k 6 8 0x2270b21a27627032067588527626f913629eab899131330b13226522eb86bdc458c34e8a71d64db0c85d3d2222c81a74758f74fe16918c95127440a2c5ca462705)
(k 7 10 0x82a0261a5c61a74619054885e606a730d3a71055c0c409012ebad4e43d86850918188689789d449d21e819d6797c8ef44e0221b0f49c3ba4eeb24268c0e0a99082a95162e52e4053a10545a444158668a5c86a023ae0a9d3883aa2cc329d0a1ee6b20240d228990d405868b1054058e40606435017ba6c80bad332f)))
(br 146
(br 76
(k 7 10 0x792d50217662f71237b87949c3cc0da2f91024fd0f2068222675a074920681436a242c2ae7f030c769aa32768c1482a5e296775f8771a32f2a29f8c33aceebf818d320aeb15d82cac31cd3828eb3cb4420576819862d50d75afe4e48ceb12f23dd691a069b20691afc9788f758479dd362fc8f93cadef01)
(k 7 10 0xf912b2acf22bd7f01216958a569c14112205371342c282a585b460b0f07945da21e4bf8090f1a624d3b2782bac5594a404d14e85caac68a95a6126bf14e29d563ac28a6d267914e49c16a303016d02b524656416164153645c40c154a1a44296a4b16a9b07986ae4459013ad6a8129556f7))
(k 6 10 0xd115189889ca489b1da3051d67793d13675d46262943ca6c4e8f2eb68be440da29092b7bc341cc97819ee638d1758c71ee75d147598e23dee9b30a4e1163998f23116959370312ba2bacef01))))))))
(br 134
(br 91
(br 117
(k 6 8 0x132752265fa447b97e1334387be44ac90c3c4bc05324e89594e43e4a9d5c8a730c14e5a839271de72992de17e7e51e1e5fc952305)
(k 7 9 0x32422c649e60610b117ba6443da2325160f2c71928b4cc4c4c97e29f0b7b90512582b4482a16999387ba6ca720ad120a88a2e269122224487a569d82848c154eb911652d134b8f98785fa448997e751324057f110912265fa6516c98184e90a4cbe4244c94cc45ee08b95a5c990e280a7425c8f9cc8b95a460ac3))
(br 131
(k 7 13 0x47bac2fd22c30af5c9d628f033ad86750970711753ebb34d720ba3ec7dc2ceb455793f40d871121e276f157986f91e23881bd5e5d92e9f5c98643c3789724492c3d267175c14255258197625d0343d862ec5d922bf48443cbba895990892d85230575a642ecd3929321c492bc4478f6915785667f032bd86c9)
(br 136
(br 76
(k 7 9 0x2fc45c0c50cf64f87527e16f72169797e7b90382c9c47d2e6388b8088b64822d2d3ab1c98a7280bdd36216c712f2740c8588f1ec824d89b1ed7ef748c4c4bd3f4b855a5697938c9246060f51f2fc831f62a4733d916c904f97a3e5fa45eec3)
(br 71
(k 6 10 0x47c18ef15c95e15f172fd0593cac788b53464e24e9f325ef0b03aafd360eab55cc0c2bd6a16af734c8b5584da4ea5abc538875a916f716ad364c4c156972be4e24606c3)
(k 7 10 0x5f9d44fbdc34cf78bc9c558699ee754050f1313a3dcd355ae47b90310e40bdd22c31ee1a6874164e17ef734e262d427e0663a74d35c88b0a5afe02648872fd22f76194b12225afb2d5734f2161d6474513617e911d444922c9a5c4c2749f5a89161c9d5e7b)))
(br 76
(k 7 13 0x27240927050c981a6c648c720b0f32536415231324e8788997f2941606415477bb0c3791e5f8ee7d96125680a3c58656809315dafdf243c102bb4aca66f256a7176bf12b49e028f1a44e87726e1e5f91e9182bac246809cdf643cf9193033dd3621e63a6c81916918990321e809230512e7d80bb313ba2c45a5e061ecfb7bb25872f)
(k 7 10 0x113123030f2eb22caf122f7091186499d60729226618af44cf71272b13a8f9ef0175be41e48908b7595e812a88b126af274d21d614e4f2b13a274ba34bc5721a32708b3acd228b0d230521e4589169878a455ec9)))))
(br 150
(br 130
(br 137
(br 135
(k 6 10 0xb95b8a0c944098e9918ed15290c798f3495571f29e11e4cb1eb63a6a6559161835375847d4e5693)
(k 7 11 0x5b91f4b11f2714a49bc5070934789357ba493a971120e5f8a568823e9693c44a5c1c63cbc8e3acab1f41268f95ae56b0106f938c12525c9e26f6986f2dd8e09740972eb34c45936c797885c9c97bac4d6ded30b6458a595936c74789798223d07304ea41c36ba48f304d29309342d1ea557ce452cf15bd5e0c1aecdcafbc5d6045a943ea4cda1ac8b43d3d8ef3))
(br 117
(k 6 9 0x12f24e97a1e77115799255b9534ca6cbf1822e56e79cac5f9219789915e97a4d82fb1729b9e22ecf19f89b973392ec47bc62e2747516e810e65da6478a9425d0252ae64307)
(br 147
(br 82
(k 6 9 0x256b71a227f613452b80bcc16e47b465711047de7619fa2e246ba58423d2a31d03695765621695abc47a45a325)
(k 7 16 0x12b1d279bec4e92a688f340c942de5679b0c3ec4fcade62225bcad867d0f38f8c1093b0bcdf62225b829cfc24cb785d7532619f7612fc6195d103614c829d756f2b04990b5bd8532d1808b0cacfb74895a3c959f69d1325bb1c4f9265b849d8532584b2ac32b2fd027d92a44ae9024ae224ad1f126fb608444a21f5032b5b84f917378951d4935a9872b3edd2b9))
(k 7 9 0x43dd32b20e7491f24d82fb0af3de7247d0f958af43cf7798579ef3915f2b15e7bbceb2c313a41de245cfb0d3073ccc1408959f6c121ee91770721eb75c84c9e701217250c779bec42d5e878b95dc1d4b3b))))
(br 136
(br 137
(k 7 12 0x12264bbc42e0e3460242c9b7888bbc5e6127073048f2527b044c5d0749bce96af2027790107d2d52685bcd5f2708f2bca7bbde63ec9914ad1808af2fcef85b1c4acaf8088f7894b77b4c21c8b4d5e61e27b5793514a459571747878b257ef7)
(br 147
(k 6 9 0x2563bcd143a5e4add242d7f01068d6da685bdc77ab24acb0912ef177594a8123619f9a301465ee0d2af245d2f3)
(br 97
(k 5 8 0x4ccfdf69708bcae0e24df645d2b79abd0f28a9892556d0f79939405f6f7)
(k 7 10 0xbb83c8c4056a92c2c1ecfa27c873485d8c1a5a4cea52bec29707778873a67e3ed4b2ed5b27aada54f78bbcc2ecea5592b8b9172574f3e8f7216809ee8129e755a83aabcc73dc83a5ebb0a5a4d5e638c13a5767bd3df6b92162fe56839e627d3f7b87d1deb545c5d9ee755c92318f2b08785bbc5d8779a34b63bcc9fa2e2a4c768bdd4b31))))
(br 100
(k 6 11 0x2322460ef31457985d92e7d4c892a5e83a64e61d72f41c22a93ad5d6579197bbcc3ad2b2547c042456e1ef0113614aaf9592b2262f13798619b47d08a91186a922675a54a09868b92192a960ef1)
(br 82
(k 7 10 0x3ec9bc1c75a6a2268b558fb44c914c58ef310b5b9593dc3de56a7a73137993b3ccc3226d145c44e722bcd33ad2b2ee4b4183bc43dd6e3dde64bcf744c3dd6f419c8579773b10718f2b4a9ee8f1eeb79290712b4a9a22eceb83d2c939d663cbc8792f63c4c3ae7e44da295bdd3301)
(br 76
(k 7 10 0x4bb0d0f41c879e694c4c31de6839252ac89b1df6226f31d689c1c748eb8381f69ec779bee53151563a6a6638d13cc5bbdd2f25ebf93898bdc3de3f2743d8610f1f1a32f2fc8fbddd651487939959a25fd4c4d92f4ac9b3eb1e2701)
(k 6 9 0x1277b945246264bc31df75918f138a91f465013dde2f3089b0e02177152b2489726d7dba444ca5a26fb798c33ac77c4e0e226f31d63ad8707788d11369d977070af2b9265dbedd2187073eceb29))))))
(br 158
(br 130
(br 62
(k 7 13 0x878f993c9430d1387a4e9920e712265d92740ceb44d6e43e0e22b617990f40c2768327928799f72720e2bde65bbac22d6f139ca045b9e6d12569c849c4ceb8787591628f3957c4de61c5390af3e6963ae7f2583bc41e619c8b95915a7cfd4b1f68fa576361a2711)
(br 78
(br 92
(k 6 10 0x959e72716b032570f21e1e3257990f83982eb13b81874a4b2795a7c88a949392b87860cadd653adc38907495e240d3f43e22c3)
(k 7 11 0x40d0f21e256e916a1c5f6f3938e941c93bcc7bbed3eaf0b73ce4e1ec23e4f2b20f0f0719aa22f33490320693cac93a06f3acb0c43d2643e0e1592ec94b52acc3799255b90f21e478839a4de932dd82eb10f49e4a49d0f4c844e7292bcc49d0392adc24a9bab66f93ba417e1e43e2620d0f3ce4e994090344e22a5))
(br 54
(k 7 11 0xe949aa41e6ab87895a3d5e50483bc4b718279aadd61d68f10f889e6ab152f161974578d343c9b21eaf898b72b2f31e65bce44994ec175a0418279c9d5e40c8b3047991eaf89878956f3156c1758ab1d2f10af44a3d86690e9479173eca749c4651713494e94093744e2225687c949fa1f1120693a1ee93cda2a5)
(br 92
(k 6 10 0x1171c415ef33a4b7938812dcf341c45ca740ba61f412729fc442d4c395820eaf49a564a2d63ef10f221e953787325d4e27c43cf2932556ac1)
(k 7 12 0x34cf3078a4d163cd570f137305f63ede61830f045a55e2f38983cd2b44bc4798e941cf39da053eaf15239849d0f1ed5f2b22d1e3a487c44f35585792e892a5e2c327287847a4e0e15653a0489049ad48b78a55e65b829d2b40a4c9560bac2a51e2bc8b44e2210f9d93b4ae4e8f0f381a4e87aada2a5)))))
(br 124
(br 78
(k 7 11 0x3c4c140c81c4430c3898313329e3391278ba22838609a36924f418991110361c1de32b078c1d5e9f14e16ec33ae3e778c107d94ade261363e94b13256c383c3c47d8604f3eca43ebc62614f92a56c3818538f147c4dee11ec32c268a964e296f74e41c627271862547983bc55e1750f0f187c7c304d14286f3464e78c4dd6f3)
(br 62
(k 7 12 0x5b983151df3916e83a2260c3cc9222608a264824efb4cc55110bf2be564fc1ce7451a6978d3226f72be2260889c0ceb5b83393f03839033ac88bdde73715e44cf3939d611360cbcbf818b73cc8995e61c1cc187ca4698f345e4e7b93b87861c1e061831f75892d04699ee9ccc410b39515ef1112643c674cb06268f0c98982bcc652d0f138891321ec3226d310e94a76af8388b2229c92a83abde6f1)
(k 7 9 0x1170f1ee45bcc7b8a7699164bb24516226090f276f1838f11e29579abc2dc87c1ebe41c45a3e2e4ac7ba0d0f4c853c0c78bdc8b2bde6c3040c5d825b878a55e6eb20e888b73ce6e2768b9e6af116650f388b251ea5)))
(br 136
(br 137
(k 6 9 0x1e6f1078b2449bcd5f4b07d78b4c1e32123e5791f179c88b52ca5cd5e623cf164bdc22d7e136992ad2b3384c9f4a528eabcc50703)
(br 97
(k 6 9 0x3c51657cac19e7e2536352d5efb12b3c55ef31e70f11f649390e6c97d8a5c5c5ad0b1f79bdc26e992ac5c9e32b3388ca54559761e27ef72d49d12a35a8e7ba2de703)
(k 7 9 0x2067ba547b8f3458f711703a290f3dd0355a943de464dc8bd2c4f9925dcfc4f992f77d892cfd2312a7bc5de6af12b8792b78843a2f237b83ecfc91a56af156a58874c5770f16a8bbdde62ec8b85dbce9e7d0ab398abb184291936aae9ea7176799561b47d22e53de65d4fad606b9)))
(br 120
(k 7 10 0xe93cc899d630d6e7485d1134994e9515e175d661a75e70f2066981664b2b579257592b27e57bcc959d70f61c1c30ceb87861c0dd21d68c8eb92c3de735075adc89bce1e12e3acc35492a5d27e176421d695929f60ec9)
(k 6 10 0x4645cc0c838b987853ae4c381ca441d8699083d06423ed038ca943edd208b8988b6191f75aade620efb156f34c890a63350d174bec2ec794082ebae830715640bcd4a08175852bae6f073cd9315)))))
(br 78
(br 130
(br 174
(br 116
(k 6 8 0x22e92a942573b87ae42949114a48becb98189124aa52e61f1310224cb75c89306749bec994881f7394954137a054b27)
(br 121
(k 6 8 0x57bec87a4f131ef1f1e221e7bbc5034d848c9ceb3bc94286eb8185d10248ce437b044086b51d2275c964f19)
(k 7 10 0x126619a444a944ae2675ae42e4a224cc334c046186d52a4412b808772fd232792a6487a562664e30cb94064244ceb49e324644a61f139791907b1be4e1f48b1726f87c4e7218675c84939d70113e87a56a52062fdd62252b2fd1993a44224ba3ac81bc50128ae64ab71f60f635a6440926fb938809a44956e91758f73ed030fb819d6930eb37add72c1)))
(br 190
(k 7 11 0x46444523130f39490327c75c044d5e281bce4b4b13e24af19d8916189dc95e6494f375cfc44d07948a4d3e4b0f0f77d9033ed8620f1720f25173199d829491a7c0c52c94d3d270f89ce4748e93cdf63cc3ed22e90fa1ed871113f7db06321871111f619617dbce6a46561564acc5c87a035323279cfcf9222b4848bcec335929132ad3b29f0b09fc2eaa3cce92167113291172c1a7bee7327)
(br 146
(k 7 11 0xf72570f40c9aa42b917278a073b2566992b8795181c4c4856e4488937935479213b895c3ce64850f789611235181bac61847bac3ad1ec3348b71ac8323c798f6204de1345d4c9dc7da254a09f30e6a8f1019aa427b2dd723ec5b91ec32652327)
(k 7 11 0x43c87c7c444a52e61f2b1014c92b8892b264fb74c9c818e94464f1929e466764bc2a69387cae260af23c5b9be57134645297248bee4f390eb20e49d6ec32a8992dc75c1d4a41c49b0453986b75cc848fa560f727898a1bac87a0643d26b960893c4d1f23e95a4f01465e735))))
(br 154
(k 7 10 0xf73e42adf2c10f792a3230d2716a7bbac8992f44cba465277ba960243c558f7618fb49cd20cad152c4df2f32067d9e62d4fb1e67dabe8a1177bbec2fd57031eef36185cad4d11e6c39385a9a22d4d179c9c5ac0c93a0645dee3dde6c317e4d8d2ab12779a962711)
(br 124
(k 7 10 0xf34ac4e4ce79a6c49e5649de641c7bbcd3eaf29679879abe4e4048f95ef37b845d5fa2a9701296f381b0c0939751f1795a0228aa5c5c789a31379bac889a249cab27295a0299a09172ac49deef3788909e32b20f0120278bccf2a5)
(k 7 11 0x1031861e65b92b33c3c33c0e263cdd6f124e24ec313f52d272e9277bbada274a643ad277b9132430778849e2ef71ee93bed0174844d1768bdd0324e8188bbdda290c06b2a51e281a4229679bdd03a28af43c8b9f64fde6f714bac90127ef3a2c0d8614b79bdc699217bbc503899192fc8b956295332107ba64f323d4ad1132559173bd3f79df64f11))))
(br 62
(br 130
(br 174
(k 7 10 0x1032442443c9164b14795ae626f1049cae4e75c048fa261d701047d84c793a464a9925230ceb44d1623289ce481a4e23dd725489271171363847d2e4899c929e4959d6f75cadc959278c8b516b619491910f5ca4f41127292e89b98e94c9d320af93c64458b957c4e723ac57c9c4797263a44244c72be4f011723bbc64af3)
(k 7 12 0x10f454176fb75c84948b9908619215ccad033ad1397adc8f8f11f73f9492b13f94bee2af327e17278cac99878eb28e9dc3c5c9d73f94838ae49b972388734cbae4307078cae968a82be56c390c444045c98f411f2f740c4acf62bde6254813e51ef1a583cdd681a04f19f881b0d3b1325bbae4325))
(br 138
(k 7 11 0x101204819f6809e6c71e6f10c18982e99461ad60e44de62bcc13cdf63acf31d6fb4cca41e6021d669cbd323ad6e093264bb136083c6268b3049498efb79be44c832a2cd3528fb3cd5e21e1960679a2c79abd871114a27d017c875be56e3e5821f3254bc4bdf3274c8928ba60c4c57bec94a643bcfb4969626e2697be478a95e75d)
(k 7 11 0x242a51d68188190b2445d0752857917130d34fe0e9522675c8592f1079abcd3a59ee3dc95a561e0bfab8f7a590b22cf7a2a56061ef45206a0ae47bbc643111136382be73177583ad1f1744463c4dee12b4789b79c4c69c1de22dc478935fa2c3c54ad316e79bdcc181be44595e1a6993991e1d689a0679ca5e23dd03079528f3579d7170f3789475fc4df35d)))
(br 130
(br 82
(k 7 8 0x8ca44f10d34ae4ed125e18e43d17139c8eb2ac75bc422e26c792adc78a2a3ad278c878c4c49d03199c8c720449d8ed1136959a23bbc64af321e9384965685c9d1e11e4088b68c0c4ad1957847abda3279b9251872b44de2e9)
(k 7 11 0x1390a92ea72f315e75b041869395e935491244d02e91e24482bd2647aa45598e78a5431e265791975a05e61012031549c9c2031557c4c78b0dd22bceb609a44644f8eb7891e63c95e60e6c318e9310f1ee260cefb14cd193a05d205f14e4e63a4d8208123cf18198f1324aeb49d6e91))
(k 7 10 0x2321ef2b464c980bcc4062e49e16406268c90b40cf12063dd0389c654ae924e758f7798912e5d23ade2226f1949211ee81d64748f37b8f73ce1ef152c945b8465f678a0335749193a4246321e34f74ca5e61f678bcd921377d90f78ba44c58e78bcd4b15))))))))
(br 90
(br 134
(br 76
(br 100
(k 7 11 0x14b4852f1eec324a43e5f1320278b5c81a4a3dcef484939de4dc065f5915e92a5e0f7328e2c30fb38a16af20657a6e23452fa1ef270eaa96188b49c45bbc93a070b6b90f40c9793e43aec42cdea34dcc44964e207434d8819764b8e72f77c24519ee28cf74b8859deaf15e9b4487bc4451bc4cb1d)
(br 93
(k 7 10 0x49cef21c819074bd0f7ca2248d298492f27cbf8ea6c8f90528c9f21c1bcaa859474dafe4a47435c160e41d1f216389369f0794d90ebf88bac4c6061c6125660a4bd078e90b3bc3be7e2d0bf859df311161c4ef9fc7622d7)
(br 97
(k 6 9 0x1ee82c944dc1c9386d829274be3a5443a47b7bd0c2fd3a2fdee52d2b57c9e2301212545214063a3e44ae4f1d4092f3a6462a49b499d487a4e26e06d7)
(k 7 13 0x1273ad0515e4dc744d95f2f3a43dd3652c85c9d5e4add7111468188ec45ee28e9b137071574ad371175830a167787b93d1ca2a5f012964ad0b93c748591da590b93c455e75088bdd3623a5526d0b41c4ad3685c45d69f24641d1175a0640c88bad52222eb939273ad0385b5c4450f27d0e49c4755988c2d5e42c3be471d2161ce4e4fc8b81c45aecf))))
(br 116
(k 7 8 0x68c4cd730c558f72ed26b924e4fcd349c21d3f036b843c4c93a06d70bb3dd3e41d26b93ac445c8b94f8d7618939a69f1a6858d343d5640d86d734869c4c93a0655b5c4ba4e81b0c34e021a74588ae4eb05)
(br 136
(br 61
(k 7 12 0x44c89bdc95901324a32be2727079276067b8619934b5788f33caf1ef4b2271f938325ef131ae5c9864c51d2e59f039a9c428c8e992f789867c0ca32ed7240dae404348eab91133dd9e7157c2c5d94628cbb968c3458c947480992c37baa43c9467b87527cc957a6c47d3649d075791f206cf5c885a7dae1d51f2b6cf11f4db2626d3)
(br 81
(k 6 9 0x81b5c40dae42d5e7510185976872266b8895784d9944da2419f033ee6a711524d945699d50ec90eb38875858a5c8cbb20e17f2731bac5c8eb83834a1da30bab849eb68fbada69f)
(br 71
(k 7 12 0x4dbdceb4987955c04819ee698791ee7d1a70575a7c3e893bdcd35c98651495c9cd357869c9d1f758af3acc31eeab8e8eb11f75b4d3e8108757885abe4e69885abdeec9085d14b957873216af938b926e063ec89a069b28e64a3b0b7b8a29e4f72fdd614b55ae45c95f452967bc7426cb955c4c8f91f55bada675)
(k 7 13 0x811d46b992870d64d92e26c875d90b5790575a7c5d85fa6cd730c5da168781881a3e85a0e8722e95a0f052fdd627c8e89f93aec21d260eabf2ad36216d74fc0c49c68d0d074fbacf233c8190243956d72ec6b9d675458b90cf8997275c0467c7414eabb45d69f7b835d4e43aac3ad0e828eb7ba7da685))))
(br 131
(br 100
(k 6 9 0xa5abc9b12aa912ad315e10f3169a3c4a9522be1669a8ca5ac2789863c5ae1864d92f7d146759897d1d6121364b99e51c0e3a71)
(k 7 11 0x849d6bb35c2155212f21389093ac97ae5267506b4f9522fe166990b4edde2146886b28ce29f0a313e7181b3cd2081afd1e51c944d942778d328d7285042916cf908bb33d46713ac742ed36779a6f91863ad262e50f2eceb548cf30ce213eaf0e31d172bb097a5b5c4fbae16205a705))
(br 81
(br 100
(k 7 9 0x95404438ea309021d60361206848cf21c819ee75988cf08b9aa1c75809c435c7dabd0222c57becf138849d0b57bec45c0cf144ce4127b0a04ca22c8f1099aa1ce24a8f12bd122bc6f11287262809d53725)
(k 7 11 0x21c81b5c21e26f9216899ae690fa1cd2584905123ada76346173557976207356ba044e5094392f6b95e11e71131a797e44c95398e8d72731382893a4a9cc4df2750eb388d234e0a7c9012e43ae6a8e9c47dbbc2e51d68c2c47e768591f75b4d022e4690d12e4a23c4d134c146992a21ceb1a5a2f91de0bb93a167b8287121675b4468ae66a2ecbf216d18ea064a9f))
(k 7 11 0x4041e4bf759a63acd326def1d1861a3033ad263acb94fc144591d23ab97b82ae1e3dcbf4fcd5051a25fc75d640475a16d126ac357a0444cbf758eb7b8b95788997eeb127033de521a2af0af6897eeb1d6f70f768b4df20a8d2da2791d681afc4099e69bde3a15f273ac44b4c57a048e9c469ae48e87bca572d1829d4878871e55e1df3110e4ac05a6c9))))))
(br 142
(br 104
(br 96
(k 6 8 0xaf24eeb1174a45cc155f0b080a0eeb4790549cd326f0b408d7051c9502eb4ea7c8f8970e30334d723e423da70111649c4dd6ab)
(br 121
(k 7 10 0x1ac2add63dc4c2e4d626cf289c441e5033ae160f28f938eb43c47c0d37250d745834cd434c4435a055626ceb25d3e7115614a8f152938188f21654a4dd608f5299f0b19ea94597423e938b985a044ee167d4f89b33c1ae169f125859164d9bc26d0b49cfa37a3d4aa3)
(k 7 13 0x40c1a655c9ceb808699d7277ca06791d681afc14b4b69852c2e1e34e4e1a6a581c144d9a634e02514ab33e0634d0b23e55bac26cf25fc0d1f110b923d5e2fdd62e44154a8f5488f6988b12e75a7ce307206274f1858405079d99e7111e4eb4c809254463e8ba0eeb0ba4e5052733b20b2540c2d3e41c33e0e8b17242d3b33e273910b67c448191733d058593669c954aa3)))
(br 128
(br 146
(k 7 12 0x424f70eb34d5678cfc698ef449053dd0b0b9429323dd1ed39590528c81a56f74d8895fd744add68194645d030de4f91e578c32bd7f2b93895c0c57afe1640cbb2fdde811d62e481a4e9d0f34e8f375cf4d613b2713a5bd1f033c869a74eb15f2b26dee1ae771124dcec4dbcccf5187593a7513e24d1250a057f35047b4d457b85f9457ba6e0608fac86795e47bde8b2b13a44afe4ef9)
(br 96
(k 6 10 0x30c9f2647d18642d324fcdc24c99578933249975986324fa8f0388eaeb478939f5264c895c9d869d24e9589f859a6b90d37598634d72ab)
(br 136
(k 6 9 0x47d271034fd35b58619a681146a924ef93ed148a9ee938992aed6619273dd1234d3f1a693cac939a6f93ecdc97a265192f28d2b939ee27606b9)
(k 7 12 0xbb22ec933c758eb4792b3ace62bcf71f295bae6e2fd3a99172102c338893b0ccf4c833bac8b11f2ea5caf1ee2bc7d78972cf958994d85ca9477a041eec3409c49384bb0ce22e5de5d0af33d86999ebcc34c779a68119ea93e88f13e5f99e699cd0a204e21c42ea3c6985d389cd32216a3102216734cabcd31523893234e569fbae6e24c991d681b0cd34e819d7681a94518ef1df215da06699757307))))
(br 92
(k 7 9 0x3dc558ea34d9f030d3a08d360c14879eef109f33e22445e212b24b0b4fb060a27c4fc0ca312b4f93f55a5de6d7141294811c5e61474f26c81cc433c9faae062ae1f3d88bbc818ea1a7036787b3bc9b495e62069b0671c576ef08f52b4e1234c34cbb41304a0a930f1522ed3669871174a5a7f6d85c860b07)
(br 146
(k 7 9 0x3dc11e934dc0c2653649bc4416927ca16524608af33d42f969c1c20479cd54918294c0e12102712524093aa1828829059589ac0d7e710bf818a582a6de2d71038890b40ca184833e7a2657e51c0de2ef)
(k 7 12 0x82a2240de3132424d911484a99bc1c84879cde22445e2ef051c2cf911783bacf79b9e223cf13bc519a675a53073ecc48198212960c0c51a7b0513d94a6ef319e2273d79bc5ae0f14ca8c147099bbcdde34ca71d65798671146aabbc13f4940932539de732aa1873920a679c4c1a4a744c8c34094e1869d24c69a0627291865190b3bd5e264a56993f1a65f9834975cde0ea1)))))
(br 150
(br 116
(k 7 12 0x3dcfb127071564f8ef4a9292e4da4e87993eaf156d712a54b0c38a4e779a65d8ab1ae5da1c9354ae4ba424d7152b93ac442ed2a478fb5c92734d3a25caf49d8612f3f34c4268e888d72e4bb0f558af2ed0f15e4e81e4952a6565d974755cc9d2705101579ae4449b12e7baa43ccfb948e64ad1f276189b2ad2b2127512b829ee9f20e87a2691a0a88c04808ab1ce0ad76986bca57699)
(br 128
(br 136
(k 7 12 0x8f95936859a6eb12b9b882cac40cfec32744c11e9b7589b2a62626e5592b47aa64ea52be2167334e6e21669a574b089a646d69a6d573124e3bd2779a268587797f0b1a313a089faa4bb17f273d90b15e3e9a32744da74509abad0ba091349c9b2a6560daab6987509f2be4f2b34d822a48f3bc9f5187312b9398c9b19ed308f176932eaa4f6b9)
(br 100
(k 6 9 0xc325eeb4244bcf3759874505da54a925697799f49794642d82839cc8995398935848992a54a3cd07212c1368859a6eb152a52e9131c47ca6cef20ed32270b0f779aa4fa8f)
(br 124
(k 5 8 0x2943454b270609f64e3cc994d9a6eb0ef26e4a83cc4958d31de69c960f45)
(k 7 11 0x15e2a5761748747c1c4ed761753b68a8c49cd34e8d314a34d528f2ac9a5152a99044a56c3345e60ba9d91367ce45196f898baf352cd44bdd621e69c4c40aa6eb479562742e8d134ca28f24e34e2675a04fa24ec127a4d9a2264af11e40a5ca995bcc26d2e5d8c354857a0439a65a707a2893927689455dc2c5da6c4c88f2eaa54a25e57a8c859a6c105d9545d92e5da59362565d9755269c1d7305))))
(br 136
(br 104
(k 7 11 0x4ad071f6212ab2949b41e1e2bcb9294cf172ab9599c174f22e5021a6814e9372e4fa1ee4d20e6b2167ba74e29f055cacd382b5c899254ae4e4953735c69296164e4974d88f226970fa4ea7ce244d52f3)
(br 92
(k 6 8 0x1134acd382b5c3a93e3ae565dbec28cbb7da16ef0e6958af3ad3e2067226d2e26cd33bd764ac7543cd7262b0aed5307)
(k 7 12 0x9bc1cfb13669953130bb264c94d952952266b8bb848a59a7131770944bbc6b84dcfdf62548f4de0e42cd335c919f641d0f859cc609a6ab10f8591369a3ddf310c6698bf2ed364252743cc93ccbb778d71e684c2c64a6c799ae648815dbbd2a35c2be613a986649769b0f983b4c4d869a7cc9a59f6858815d851d2d27324bb79bbcfa34cf327c77b24779a7150956b9df270eb40aece325)))
(br 130
(br 104
(k 6 9 0x10f14a93cad1f2512b938e24961669b042bca544cd7859520ce43ae48f69c1c4f9464b892c2454a951e2a454c3d2725d56f3)
(k 7 10 0xf30d340c1c3ecd7979e611369a04619c60e44c6ba54409c4d360cf4449a634c699ccab908bf2ed024241a50944c2cd360834ec260a3c6b8d734d3e49d869d1aeab17e8138c94a08d751889cd4899f62be5798e57272570b34d821d612aa4a425d5dc2c17576a9043c848152b4e0eb9))
(k 7 12 0x4943454692bec558fb94bcc7799294c1c2e4d11e660cd5023cc77c1d2524a24b2779b454a11321e6b9e65dbbe82890ef7993e6b976954c84853669c1c798956087d20e9547bbd9309060c9e4a15e8a8f3306132511e51cc5de34c2e9329bcc45d8519e74b2edde2ecc948d2b69c960e22f3905794b2b9388ba95a72541c43dd669b044d9372132593bcda2f9)))))
(br 158
(br 130
(br 105
(k 6 10 0x13943c11ea59593ed10b92665e92844a64b960881156891f421c7b52ae622d72221749992c045592f17252cae1e1ae9922268a9606e90d79592b898b94944097247cadd707)
(br 147
(k 7 12 0xa3ad9d67d89fa66032f1ae5289f5c95e40de2404d10813e8f7274af5c8d152cad1e4acd721e809aec32ed33250fb4f8d1878934547b808819aceb6b8551a53715f45139af95eb995b04958bb7d8c10af409e2cf1023d92b31ae5ae3c42962b3519e33d5f2b809414ada2f3172ad8b940cf3358af3c4b91e26d1729d49976e9)
(br 84
(k 5 7 0x2024ccbc5c9d689c4430cb9958c32e62e87ba49f97644e1e2edd707)
(k 7 11 0x4951f9fbcd133ac899d3031026895e61883a229f75cac8795e3ce12758eb40c89c3d720f78091347de611f0187975861e687b0c959e69fa1ed7055b061f132264bdf70912f7d83061f2b45602eb31cd41e33f3dc83bac6bc0d7e1e64bcfc799af033dc274b93c6267b9074463f0f618a520eb90d24cbc5764acf32ac7b8f381a4c2e61e2e5ee23d2f0db2581a95a29b))))
(br 138
(br 82
(k 6 10 0xd111e88bec2665e0fa8723e2301222688bb7da02e92769f880b3d17070e63241b50ed1479569b0939cca322e023cd76ef0a0c9468c445591147ba6060eb47d0453912296a9a1ccf3ec460ed3)
(k 7 11 0x18634a12f30d3838d380879c4d0977a6421299079b5cfa817787d21257a65a6186759aea91ae1cc8184bbc40b4c8a0eb55986156953a4da699a87120275875a1cab6baa440cf32adaeef1ae75b4cbb110f3788a934e0e49c4de23351525d7d89aa3cf10d3839e6889b46089941d11549076997602c9))
(br 82
(k 7 10 0xef24250cd479b443ce12505211aed18182e60741156d187ba468917a08a323e6a57c819b5213441e53a3ccab36cd53614693a06cf2eddf010f7ae8eb3dd0fa5a065d87ba075f206ab206f368884d2d0f40cbb77875c1c87bdc5d8b96bc0da711)
(br 100
(k 5 7 0x1450d787a2683bc443c6bb4ceb12b273ec041c447c066a49d213bcfb09)
(k 7 11 0x1091d66ba063ad590c623cdab9808cf30449d5ef30eb879ae40e02142c32e5e66d84cd435e0635e1e41c61c3d030899ae6d4dca5e2808d384a6427cab4d89f2adde2bc2ecfaef40884935321a621e6b9768177c24779f6ca0f357879d2d0336c2440e2645cab1ae68bcdd63ce12699a85c9863de262ac9f759c46bbbc27cfa5cb4cbb11)))))
(br 78
(br 130
(br 146
(k 7 11 0x811dd2b2fc206d73b97e958b942495bacc7351076092b41d9e1af035fc2c43cf740d869b09320499608990af3db0ccf448c329447a6a4aae46087d2e4c75d95847cacacc0428d023eb5d7f2715e8989941dd6265ae5c893ba4d71d66bc1d4ad3)
(k 7 12 0x34dae87c1c79a5634c3051195c9c8192b1ee4f355262649d35525f627c7b26d0b14ad383ae461a562fc7990f3ad832b9a91f43c714e5114d8bf3061630cbf15d4d5127b0c32e5832b93893a571128b0769c042e5459593643c4c92729859294ada64e54512635d3252d764ee9))
(br 82
(k 6 11 0x11e23d36c31e2112ef88b3c479d21d681a4ea31e70944444ba6163dce928d36d10a3688d1749133ac47c9d2b27c93c3e22d3)
(br 124
(k 6 11 0x1131e70922684bac4ad7e2fe026887993301be82657e60bec75a12d10bf6195f0131c9c5590361a6c578af93bbc344ea4f8af3ae02d3)
(k 7 11 0x79bac5fb5cc33c468956518cf345e70906b98335344ea34467b5e0624dd235d1341de3290d774a12990779f5025150912684a8b0302ea4d73276889792f93a26b94266a2bd0949ceb26a6989ad2dd65160626abf93c04ac959759358490b3ae4f0f2264d53f49d5e5c93549c9b618b926da2f3be8809a2eb10f449d26910b408ea7d13e30c9b345e61a6eb1a21d57f2780d1440495bce4e698c34dae6bb11))))
(br 62
(br 130
(k 7 12 0x35c80ce43ec5ccac93c4da20d347cac5191e549a72780c447d83de56a95c89b24e49d872b808f12a489c2c5c91f2768bcc2fc7991f2b578bf8588f2563dbc53669c946b915486023ec4792b78c042a50b95ae444e52216b990b45e605d1c48195d242c72b52de29f91f1a72b87d045c9a3291a6619ae4aca90759fc2cd35cc860e4acbf2ba2e6430b11e2949378a6c5cb4e4b6d)
(br 138
(k 6 9 0x7d88f7790b9489b3bcd37cc947cb042a49b3bdf242c50a4afb94bcc859ae515de11eef989a20eb93a568f0af939a68180c4497a4a256f179892a0e799830b12675948d30d19c8d392a8cf3305f36d)
(k 7 10 0xf120e7793678a944a9823bd023ed0b3ce42486020f39092a9b226ef78b2441ceb3988f819e23c478abdde22f0119f0769be443ceb479e244c81a6c2be4eef08f80b4df240495bcc80c2c1ef0347a5235de29b057202afa29e2ef03cd151e1eea55cb4e235d)))
(br 130
(k 7 11 0x4abcc18247bad0b1429b7d8f10c64da85af250c13cc9b91e55c9c799272bceb60c2cd326eb3010a1b5d138892726cd7295e62ac4d9a44790f3dd3669a964ad11a681a1e9391349cc31a668a951e21f1310f4db5c81b0de2e9)
(k 7 12 0x284d11727483a517033dde33509b78ca478880a6469937291d61870f40ceba1aaeb20d71a30f4dca426d86225a668aae623c4d15283dcf34793f27089a56ab4788f52b4c9a8ea1ee8f52a6d7311129928255f677cc41a759a9c04989f680b4622444f128501798619e26909b79a22990bb2230f78a95d315))))))))
(br 82
(br 142
(br 116
(br 120
(br 104
(k 6 11 0x2bd3f22695b4d270f317c4dd4f2f9dc33b3d1622c9d51841b3c9d99f5722e67d6c67c655e1bc9f23c4191ea32ab2769c2c4654e13652d16f367856c4d45cc467c66170f)
(k 7 12 0x4eda71743c4c850eb2cf8bc2c6795e47bcc87a4e4050f91a2619f5d28717859dc918ef8589b932575358bc2d9e2bcf749d868910b9f9de1170b262d38b92344c79aed0bb3d3c1df2588925808f70995dcfe162ecb93bc91c961e89a6c08b54abd862bb0b2bc28a99145aea2e16f76784cc2d7626453d9e8b4951769cac7b867d3d3f07b9b67317858cf45e1f19))
(br 92
(k 6 9 0x21285c3ca3082a173f3794e0a70b10aef84aec8b842a6d86f714e2162e216120a750a144d52ba0a3c5ed3)
(br 162
(k 7 12 0x2832b256f712137a1307088bcc45c2c42d2b45bdeba22ca11ef1108b85c869e1ef114064a48c5252191b4c8094f90c2e12cf20e41c92c2d3e41e4640480a9253a130713b85bbce6bb1e69385391ef35784da3267c8c4dc4deec30a928d27798a5a76a3152af29695b4e0ed1)
(br 155
(k 7 11 0x67bcc67c2c90a7e84a163cc52e12274659fc2da2a3107549de11f092221cda228e12cf85abc276cf7990910551955102478e62ed755ed185c9c26b4f1435d8593284855aa586f712b52d0b14b84b3e0e425eed3)
(k 6 10 0x2170541c3bd19b88f3137132ab0b90b3c89a3269a1628d272aa22c5b8cc3de6d105f0cecf858859522168b274a979b461e1474e54b8981369e6723e16cf7b895a44d13bc42d2b92a2653bdda6ab)))))
(br 104
(br 81
(br 146
(k 6 10 0xcf414f31099b89b106d3a2bac33c84cede6404f37595550537416172708f1bd3611e37c9cb726ede2122e9e68ba0a8f85863c2d9f0315122d6e27536415a6f1)
(k 7 10 0x5c9e30520281889b1cb982cbc33e6e5cc1c40d7244d196394b23289a3f3b78bcc8f91340c89c144e84dc8d8f01978b733c4093a4058e47de26f79873217372760e9920623e6520c8b9e7371a7137c9032330b2168f90b57c4de3392064051347d3711f80b1d3256c27e6f0b47de626d0b22d9f11))
(br 46
(br 91
(k 6 9 0x494f3559e30f11e3c523030f148b4c4167e24b0314e85bcd564944fe16f378a2c9d87722d3240d01559137988f22c4ad1e45cbc478731ed2245c960ac7)
(k 7 11 0x2bc8b87885abe4e42e0640d2769c1482893c161618f05699370ee45b1e5e9926e25aa0aa4f940d8f111a68c8d33ae6e206a934d7307093c155644de21e28c9553a3c49b93f53de30b459250f145c6422e0a89c2d8e0ea37a4c639ec3acc7499dc8f13f9b91378a2d52f3))
(br 130
(k 7 9 0x43d031274091e2267749d8f2f1524f5162a50b2572763bcd0724e49cd322d56545e222c939a65ba458e0c79f88f0e6b7849a69113242d1eaf1e8ab11669bc413e1e78a0623e4ec71323d91e359ccdb25)
(k 7 10 0x1070c7798a934c45ade0f110f3789372760e9910b4990b459d6878d30a778bcc57c44f62ac55c0cd331c97a1e8b5b8eb34ca922c9d19e888b742ca940ceec713a21ef3558859dd8e2a4b77893d33130d388826cce75a744e9e28b2163db1de63c4559e6c75b885897be5a69d2022bc7789bc5326b))))
(br 128
(br 146
(k 7 11 0x18e4653b27073a290349d3a2ed7224ef3638eb1e7271724ec0e7a6b05dbce4e0ab5bae606176f31e65bbac799d72717263c0e5e18ef31e644a0f0b13e3d8c74ca6e96790b73ae7e42c545e73f3e4accae4f050c79fa0609f8b89b9f8f377aec79a06c740878b24b945c5c98ef324e2258e2968978b3e6a18f037ca8c67893bcd2340c67cae32256c7256cf4d9034ad6ef7)
(br 136
(k 5 7 0xc91de4db1d336b18e3a8c74c877b1d57410f75490319ef74d8c73cd6ec3)
(br 76
(k 7 11 0x11328d3695b1c2bd8630c5b93626cfb45399033acf7479274e90944d03206b596e54cad8f2f08f2bd86679372173f49c859de5ba240de47974f7b59273de2f2b63bcc28c85abceb9b8af15ebb10b39b3e8b07)
(k 7 9 0x95a870561adc33e8a3ad1e40d3a40cbb5cc1c5d895adca96188c86f23ca995b1e2ef321219f0945e5e2ecf70b95d88f1ef2b2a31963c5c5c8b967c25e620640ce6cf09f33ce6bb08b99d095dae60e85))))
(br 92
(k 7 11 0x22e0df1382ce455a1240ca32432f4e431cd39cc4e0ab7051942592060a1035b92b26c95a3da71378c9450a4208f6388f7bc4de284bcc4284f819a6215765185d9a74143c5d89faee1669c860b0714e1ee28cbb779f4ea3bc779e4f12267ba3d9e0a789c0cf7558f72dc51976ef49477c24639eec31ee5da9de711)
(br 131
(k 6 9 0x10333c48a832519f1922220648dde89c4433e22658c8af34c338eebb0b77589b3bd764f5a67350d14324cf57877a42cf518a927b191428cb25d64c51916ea133da737)
(k 7 12 0x4951927e9384cb4df228cb782cdc5b8b7829e6ab1e6206f39890344e32105699f4a8a2682a864af1212a78485274c58e994248493303979092ec98a1222b31a7a32c77989f9a622d8f311e2879458194e1e74519ef13ec6622222f343c9e98f031e69e89918ef33c903176f319e63c2d47090a7c0d0f89bc64aef))))))
(br 130
(br 78
(br 116
(k 6 9 0x49c5790b9f92b4961e2162c4f1959be4ecf08599e8b26517958b7c0c8bbc64a20495a4af12664ed3)
(br 92
(k 7 12 0xd74041a66f8986f7dce44ad8635d01979011e3139cadc4d602788d73ee42f329235d465256e42ca32de4249d034e440d2747946fb146d75892713593a0e021a6a4c4c69b5de3250a9618c31a6a78986791e9b11ea97dc445246194e37c84a975895a3ca721e6b8b19e9bda707)
(k 7 12 0x69c7d135bb5c3ac87a727ca2e95c4da7071527dc442c59e3dc7b946cf31d36162d75b8eb162d769843e26d319efb44c947999e1462451f253cd8e186eb838eb16e61c9c67c0daf1910f0fb398987d26492bed1916e92cae4e26444a568f0f79ca4f191ee9b132a91278992f49dd643d2795add8701)))
(br 150
(br 104
(br 146
(k 7 11 0x1133cc4c96947cac398d7a58a323e4e212808a331de66bd2c639e62bd1e31d47272ac2c3dde22566d638798f5469b0f11ae5d45840bcd4610c399741dc7b639e2399352222c8788b79a56c736adc419ae1e8ba09a8b23cd243d1249cf11cd221223db1c6bbc493a3cdad3)
(k 7 11 0xf72a4a3202899a621f135b863c3cd72269391e63c05332f09fced46579ae22ca35b85d26552256d706b78c4cb969c1c44c89ade963dc89b1c89a8de22442dec2a3938f731d1f18f130fa49a6552f322a39863c4d2b5b92b44da63cc448af49becada9e93cac2bd2667c4d5311))
(br 128
(k 7 11 0xf324a7da8c9598e992262ecc708f93cae4a31cbb7989daee0f0b09789928e7313638929f6a30be4fd0f379e23998e995da6c5198e4ad130c7174733eaed3249d134bc5d98ef30c789c45f64450712b63bcd86a912b28313638f7122eb15f95b1d86b7)
(k 7 10 0xfb0bb7dbcc26ca9678733c576265a70706797707408b734ca988823da707153114acf431cbb85833e569cb1cbb4d85da6cb734e0e2dcab136698d33ebc5af251f6444a9478d31a6419e26f35c9c91f24e4dc9576fb5190f4ac1f546d75b8a31464d952bb21643c859d5525db4e0eb9)))
(br 158
(br 92
(k 7 12 0x12b5b9370f27f030a72dc6f6ba0eeb3dc2dc9b8793f20e064adeed1093bcc9fc0da2a3136bb1116191168861c45013467e345eea927228cb1928a714643c53cfd0ad78890f14b4ed2b42c5dd229c75a570f8388fa5711495a2d3)
(br 85
(k 5 7 0xf743d3654b0c23e2274b3c43e2274895c0c95cfc1b4d392c3d16d1)
(br 71
(k 6 8 0x40d0f3ac8b232af2067b92b93b3c9590f4add2d315e698d3849097b9253cd2b8192b25e92b4e1e11f2dcec584b72b3ee4ed1)
(k 7 12 0xf70f341cb737a2caf1e63cd46cf0a13ae0e49dd23ac5496f2b22e95c9e0249d2b68880a6493ba5071d6b733c7d8f795a06d19b9cc7491141ce924e88a0e74a7c698d395a4f390d74c94643dd3535d90106f89a8c24b27959f6e92323dd36f3678f740c1cc9f749e65789d955472721e7b8879ef2f3cd1640cf751a6c819ee44d0351916b717f95a221ef2b97b4da281))))
(br 62
(br 174
(k 7 10 0xc72a44ae223c64a2b6a321672d30cf928c779890bcd11549110f76797663c9536fb09b2dcd34092512b92b4de213f8fa8c44d1f51b4d72d712743cce849ee28cc73dc95aa435d2b44d32d30c71ae2634e3e4adeeb79784f9ef211ef197991f24f132a65ccae22d1)
(br 146
(k 5 9 0x18f210c790843d1e8b3de96204c71aef19fa6c87a7ea5a0663adc9fa4235de2d3)
(k 7 12 0xf313b8a8c734cf7a29073ce7f1f1ee34c699d7454fd0f15269845d24d36885bd16031583863c543394f33d16579ef457985cc3d1588caca492b3dc8ccfc95a0e63c3e828a9111eed109596ceb548eb3dd6f01a2cbc1a33b79883aecf75487327cc3344c74d91f2651128a5cc1da6404d14dc80b1c518e617449baa223ad0719d3f256f742ae56f21)))
(br 116
(k 6 9 0xaf2170f49c4ae1e44d2593b3c93aecd310b93a1e4ada68f216216d133d5e0eeb78183990b57b44cf93cdc40c87a6c8ba26d392867a168b2ec678cf47b4e56f1)
(k 7 12 0x1e65ba845d98e4d85bcdcab16e69bc5af25093bcd8e4dc69aadaf1924e7b895a26c725689a665e127639ef197991315f2b23cc78892b0f79b956276f36389150d474ec558732747c2c8790f4ad8e7ba6c3c61e42e0643d167b889c3d0349c48c24f763adc4ede2164992458e276a3a572747b4e4ad1))))))
(br 150
(br 104
(k 6 10 0x69a167ca1cb11f297a644d8fb548f969c442bceb8595223da7072824bd134c91355adc2170720efb27693c06824e66a277391a63ae4f257c880a0eeb42c85bee22a3)
(br 128
(k 6 10 0x45a3c44d52af12526c4caa51e495e2c913248d1351b3c9da5e54a4e7794628c9dc1cf378aec79a56848f34be4e26af389b1c758a344d8eb7)
(k 7 11 0x16e79aac79bc444cb0a830b929231ae4fcbb0ab21d12c798c2e222ac27ea7c464a42c226971198a32c779bbc2a51963877aecc715e678912568cac58e8f11963a8e4a33c27f0b3be62c78883be6258888d3d2a42ca93bd128cb1de6fb1d6679a64466e1928894945d46506268917677952699f4519a628d115d90b4ad3b67a55e307)))
(br 158
(br 85
(k 5 7 0x14e45bcc8f10f748fb40e22cf0b745b44749033e56ed3)
(br 71
(k 6 9 0x22c79a32af2061bc7d425462071945b3c5b8a32bc7a27684bacfb40e32d11d220e814459e3e49dc0da2d31e6928a98889b2a4d38382eaa602c9)
(br 155
(k 6 11 0x57a64758b745858e828c9bd465787494763223091f6af39b442de0628cb77ca0ed31014c888bed01518af3acd383b2434e2215e93c04fb748d38390727689c0546cf)
(k 7 10 0x344679a707176549de69a6484a76e91f2466025d99ea32269dadc74a022bca3678a90f37dc9cef5d880adcf37ca223bcb720ed31a24e5a6f916e698cb113e850bec34d43070ca50ba45b9de4ae4f013242de0228df677be44d96e778d169c44e745))))
(br 62
(k 7 14 0x4bcfb16e33da69dc1c3398ef310183a4a077cc50167a2caf20ed34783bc50a6e4a3bd0b79bec5bc058e276958bb176d398c1de3591011a6d1978c7798b734e4af913115f4515f37aa8819f65bb44ca4dcf23bde25153125698a6ed169c44262ef818d17c891bbcfb12b26df623c87b1ddf591aef9928a2bbcf11a67dcc41e945328fb41b4622495190ef928a322e628ca3cf104bd4298d3d1977b1de75d)
(k 6 11 0x63c4421677b1e62f304c5dec779a84a79113c65669888d3dde3cd3650c945b8c779c642de06928fb31e22d10af2edf69b885aec95a230f19e88b4de2e9))))))
(br 78
(br 130
(br 97
(br 91
(k 7 12 0x7ba6c8b08b8789ca1e9b63c4c9ba4e1ec9b9f93f8c848cdc9fb5e1a21f4b89c0c2871d14f0f86823d232780835d0c37cfe0eeb18e93897758eb49cd649c2fd3f8c9ae0bf3f86c0ceb027ca64a8089499d72174899724f86c3d265650310f39bad4e4054b24e41d11879cc86b1e3f2b)
(br 136
(k 7 11 0x41a562bde6fb10f4a9530718e8192b93875a06aacd5f643e0eb9113226719aa4e3dd0f40d37251433889918e7b548eb1732b9387b23c9b0c72791e49d51579c5230d0eb86a565143de5e87bae6a31cf743d3620f453ad5223caf15f2b2fe4f011e6256489e74f4fe0645d2b4bc418cf3f7591f33cbf1d68f2be4f19)
(br 121
(k 7 12 0x2021f33d49493c04a27b11f485721ee9b1c64a47c47c9e02691d65792e4847dcf45791f254064e549038c974548fb25701938b5c9d038c9bc0c11c63e9723caf1bcd244c89c95194067247d277b84e551224e3250fb318e33d23f0120618265a2c64bb35)
(br 131
(k 5 8 0xfb08b5488ca5df73f024d360e6b9255535995c3c5386f12e938c829d2b389bd52eb)
(k 7 12 0x10105f38a02930434ca38a4e4e1f663d2c4d6564dc3c959f619d364753753e330312b4050f9aa32eb20633c7896238a02939582033539c7c57a4df6202432029375c9d1f251ae4ae0240d0f12b9292b5cb5c879d62730f95c066a1ec3d86f95b5c4988337bec1bcf61bc49a3e57019393f4bc9392f1f20675cd417e7e979033ad1e931038e9be32c1)))))
(br 91
(br 92
(k 7 11 0x90bcce91d26bbc474d2495869a172da4a430721a87875c860e059ad9aed3788d343ceb226932512b28939899396b895a16d33ae0e272d30d61633969c4c6993987b5c69c1e9e434839c4338e644cd727a8495881d26268390f40c37b4daeb1113aea1a4360e44ceb40cd7a49464a7d2ba40ce98e83ad0b6bc94e9a4c24318eb378f607395bdc4f4b63d89d9ae5b1ce570f0f70310f9495d95a4292bacbaa7)
(br 107
(k 7 11 0x13f0df2721695c3c9e93f8c8a78082fcfd0f1bc7327e4aeb0899e90929e32424a77489fa9d0b0be9392c0c0d70742c244b09f64b27758991f495a5293ba422d2649e172581afc8e90b45848c94378d7012164fcd6e94c8429124b28c809163a50244cf54e484a5cb4486325852186cbc80a32466de06b37a04b186ce4244ea20f0d2886b4c93b1ad0b58c94fad3)
(br 117
(k 7 10 0x92cfc92c84acaba489254f47353c049592743d3f9292b13f93a572580880d049fa56a728e9f93f11d37cbe972583b4c95a5e4ac9112748c053252450c4c37885444fb19222978de445274cc06824dd1384881a4f2b24e550f79f90117c959be4f1d4243de562073f2575d5063a585414f9f48187d93a464abf)
(k 7 12 0x24af73cc9f9ee8798f0b0a729f390fb258690f42dd280b4c17f2586c0c496562173944456d0b69c961a12595b4e024ac1dcbf92c2c2fe16e907316e57014cc9c81881c94e963a6c639272aca71e22fe0687a2d221170327253d2f09b48a572586b1c4e60257c92c7d4f0ea4894f2f2730f86b4cfb131ee1c52581a264952712726d8f1342c938f392c0dd309))))
(br 103
(br 116
(k 6 8 0xfb15ea9226d312b6b869c5c8bc2e3af121634d0b8e83da9e270f1398590b4ac44cf61ee562c6172537c9c4fe321379fbce4e0735195f3749e1709)
(br 121
(k 6 10 0x37c9d0f12792a12c71215792587c1c25692a174b57909137259f88cc240ca7ba5a1695c964e29c4ace285c941be4f1981b5c44a4a0e34b27a92cfd5e2e5134258efb)
(k 7 12 0x47481c24698912c607131e2588b937c9c4760623b0b868194713da97256b835e4e1436ba967b81c9414e893d9373989a8c1030f7275ccae1a0869ee4e4e5a64ac7b819f4a718e8183dae64f09898464ce4fd033d8a926c81c668ab90672447d81c4c15f252aab99ac25f7110fb07b958717d921496174b579138792b256b912290c748ba5687c4da707)))
(br 96
(br 92
(k 6 8 0x1092428c9039aa9c88bec3ad1d93a328590b839bc17cea3acee44c22c661224f2b42c8c91983bacde25c53dee819d71912e19ebe41c9df693)
(br 107
(k 7 10 0x42495901495d66f202991073794e1bd6242475a0725499c44ae4e14e9f0de51d3f4f5169381853a7c4be7e4f92f37a4dd719041e4a9f758a7c9606256e94961e11d37ba45fc964f0b1254f837c0532d3)
(k 7 12 0x27d4324e85ba4a392f51e3285bec45c9980aaa40e4a31c3b91ed343c1dda623cbf8cc0e2621725216e918e399474dd631f73f81c66120e719216e913f010ab8c89f24d0b74c24990258c65593f5da389540926fb93a443ee7a122fb41e4a12748afc2452b5f8deb10de47a4c929117da0e9f8c8fb21e83a9c43d4eab2b2459f69306f69a6602eb)))
(br 99
(k 7 11 0x1d2fb21a74a8c8888f9292734dd20de42d1f253ccfb1309192847c9dd3091e692a1228c4e6328f7d84191f259a8fb88847c94e937ae426d097491979aac404b13e895ac5015ca224950f42493a2657c05e643cf340c4da331312b2bcdf2724e79a070974a4c8995e14793becfa2c438a22af29681a724bd1193a461a17e3bc9c17c77938fb1303dc9e56af809271521bc7b2569393abdd299)
(br 95
(k 7 16 0x21a80a643edee819d63ec859f6f71370349848c9d622130b3eceb5183acd781c2c488ca2bd123ac13f6133a044acfb3aec26f24c19d02379270b1f651dd6633e86ba4c95a04b4909b0be52138c9d33252062ad038990d464ab24e3ee569f1278690d2a6029975c442be7e232853ec42e4a7da7c859529975c1c2130b9f8265470b15efb938fb26420493489254fc244ed6b358a193c6749e1649b5e06e9)
(k 6 8 0x10b095bacde7115e256af0baeb37bcc3cd034ae4e2be16e905d799d21d719518e915990a6af341ce29f1463889f9a82fa1427cfa71499073791128c7d1139c917748eb29f0b839bda6b1)))))))
(br 136
(br 58
(k 7 11 0xeb0f628e267587b28d72fb1ee8186b16e4e2ab1349d8e0fb32a56c72fd5e40ca975a6433d360bf5ba6e2675a2c29644d63255b82dc0caf3ac75a0693a3c3ad3ea305b93a2675add7e44c7da1689bdd030f744cf727679f42147b475362aa7d2263ddf7454755e0bf5727ea28aa9f4afa1a644feaaa2c1c3de8617e58c9e8a8f75847d1475a5e0fb3ad1f457bc6458d5572d1)
(br 142
(k 7 10 0x22c75b44699a29f0b7538eb27da26198c40da2458a722cd112b78a07253d857cad0b4f8710f13dd03464ba7b61b3c2fdd65387b689432067b9ed86ab21616f4b75818d7eeb93a06788eb0bf75c9d033c48a3ac7b98ec316e3bd7e63a44ca3dc928beeb30d0a99)
(br 72
(k 6 10 0x1867b0714c8b9288619ee6a18669cad0713277afcba18e4fa8c7b226b707d5fa648b251175895622693b1d3244c92bac40d273ad33655b893a0675a3c266cab76199423d6255875a0693a3d8695)
(k 7 11 0x1ecafadc2de8a9909975927255865d0eb2e5a28b9561567b61cd45159e26442a6a2668ad1759271ef194d4388eb0f6f732d15862642fd620a95fbad323acf717e47c9d863dd03103958f72767d94fa3ec68a4cc305d8b8fb41c7d9d68f3190342cfb67ac572832167d925689251258187b93b3d72125319f492a6492b4c9288c92747e8a5f42b45d69f))))
(br 142
(br 146
(br 120
(k 5 6 0x52c89ce45ba044ac5bd457e28ce9679a46199e18663938bf7796e99)
(k 7 12 0x74afc758fa1d58e1d4ab5fadc478655bb0c5f867a8c2dd024cafc5197e650ea29d564c9e6075117e1d5d21367551844d2baf902631d640aac2fd39425293e90337986755ba84156d33b92f3a4f795895bdc7b947034d90b0c661956204795b88540c3aeab274c934978f242ceb40eaa8913b5ba857f010e919ea391a1e2645fa3c4ca8dd654475afd2f3a474a5e8f09975a8e4e23ca326606d1))
(br 116
(k 6 8 0x424938d7909a278a6453a12345024850134449d22654cd1422eaa2ae0229d177888b40932850ef909328ba1234c730d3aab5da275)
(br 131
(k 6 9 0x1033ad3b1d71733c68a6433cd233cc32e8759af2128ad14c994186a1979095197e4bda21a261ce4555a2619c44b861c0d0b146ebaaa6642750619c60621e81b3c75b0d420eb4cafccf14275b0e4285)
(k 7 12 0x9f0a1428ea9ab3c509a2284ea3bc2feab011f224606d14ccbc2acba22c7ba06a730e721e33920420586632ad0a3dc196728b4244a65e40e72c33a895a02489863ad7e4065f5505fc050a790eb35e422fcc74899432bc532b7))))
(br 124
(k 7 15 0x1321ec9b67c4c489ae424d767868a021a32748d15332f1d63ac51c9189a562fdd7431ed2f93880b1dde1d4911ee3ed2b93ac43dc7bc9e563ddd6d1186265d7012764ae4e30cd3899d6f1478bf24ed11226bac4758d33ada29f1274e4d789b3d4725146424f15784ab0e1e69c1c619aeb2848a5f131324fc8c558eb4ccae8a44d273ac89ce4758b193cac9f1ee4ae4e75c042ada675b5e4ab7)
(br 154
(k 6 10 0xd11d681b0c2e4911ce4e879ee818c378ac46b9d635d256889f206d70de849d59e3ac3793e4e4d341ae44958e9121268b5d62a3)
(br 148
(br 58
(k 7 9 0xcac32fc40eaad10ca31ce2688f71a29347c945f8c758a8c24c9b899ae5c893a069168ba47585fbada23ac25da2d70deb95890940ceb498af40ceb61c1c3e8eb44d16172ef3de9e40c7ba0713206d720650bae4a40cd7848f701949f1324ebfaa89797f5526e17cbfa5abf2550c0d86b7)
(k 7 11 0x6895e5cba440e4ab70eb58c1c1cc75c0e4a40ca33a440cd35c9860ba8575c1d6224a39c2468bacc34ca0c5185fa4d322656e163073a52a26452dee2dc7387d94879d65d132264b1b285f9a3133acbb0392a445196e3a52f41cb74c92a3bceb132126b1328993cc0e4ad7))
(k 7 12 0x3f4bc34ceb8bc1c35e1677a6442cd342a4aa31326193942a4ab7122618b91d661d150a22e61c1d2a20683ae430cca91206d7929744ca121732b748fb40e4a4b52b0cf81c960e2121ded792a8c35d0392adc5c9ae25c5f9df0343e761df0343cd367c1e4630c45936cf2432b11e232849d5255b88b748ef49d329118684c3c698d377b5e5f65)))))))
(br 134
(br 136
(br 100
(k 7 10 0x81b5cc30fa4ca4e28dae132c728e2631d872d13281a4e28c4dc0e2628c77a164dc0dae792464fe16619ae1535717e77d2e26217452969a9ec899356ba8e068b09722c910bf859f62622c45952819ed86f7)
(br 92
(k 6 10 0x2a48593f2bcf73ad37251565d8828799ac9c47cb6560c6a323dd717067b1c7b28e5a176cf3c95e2a49b28f197bbec3ac1ed52c713647a5e5a3a5eec3)
(k 7 12 0x3ec7ba2c51dd626ceb2bcea4c6023acaf22dae991567d89b2bd32c715e4b425a7d5fb5ceb0faaf4caec3de265785d9472d2bc81a2daecf26a8290a3dcf620e8b1057b8bf96c0481b5cba5552d1ee83206d74cb0c7598e1f57635cc37492b42ceb28e970fb42d22c7095a16d73ad32bb9692d17f1330ceb458c33ac899d661d1deeb1)))
(br 116
(k 7 11 0x11757b3c57b0c4b49b80ae42655e4889161895a0f1730d732904dc4caf4986ba4e995d885c9cd724e87c4d9e0a12be572714303618d326c7894c24f354b65683c5c4ae4e4fe06c35cc148b88b9169126e2634dae41c45c0c67922f7618f70bb4aca64ad078bb4d7226d071071952d4665e21e4b9166989f5dc1e47650d335cbb329368ccd612b1)
(br 131
(br 100
(k 6 9 0x1a67117651bec5d9a651c9433cfb5d9469913f81b0c5189928d5285842ce26f69b5c09e7181881936714b91926d461314c88727ce29b0e319252ef5d8bb1f23a92f4393d8bd2da709)
(k 7 12 0x5da15251065da845d88f12e71619d45f9066b83ad0957a8576991763ac970eb4caee5a123033ac3ad86970e63bd0a21e27a1c91a5ce2bb8488c9d6c333c464ef84aed1610ebb176849ae75a15a6b10af15f235d8af30c4c8d758aee5a13677aee1215284aec95b0e1e33da6f919e5157624abb5c9ae2bd0f61892ae442b5da6216bf10a242a918d32bb23221e9354b0dd705))
(br 146
(k 7 10 0x15ebb13e3ad776118e619774f0bb31d5e49d872b13e2bd76bf18e17e9b458d7247095dac48489b3c87d9e43ed37095d8849aeef26d16c91a64a42bcd3809e3059582fe1273122f721e9587bc2d22c722d620913ca12c722c3c522d364a3c33c75aec5dafd3249c698c65fa4469ac2213275fb5c44d9e1ec631a48495d7e3ed0140cf137a6d92a3)
(k 7 12 0x404bb35c3de2e7d8fb4d93b136758491729d096bb248495e1f729619312c5360af908f798aa6564ac9b33c7ba0ac3878bf18e61c160212d7caa4ef6b8f941425af954a4e77b5c48501549214dabc57a4e4d8a777c2576212732ed03042606c73d9f65dc9c7b8f798a425153180aa41776584bbc42606212fb908ef40e622276b3ed0980a6d9299)))))
(br 150
(br 92
(k 7 11 0x24e56859a651c9495823e572726ca9898a97dc441d45d975521471720245ec25d1772585917495a70712b405133ee4e0df07859a6c125644cfb0ba4096214cbb31cae4e1d552176754d89594c679bda6e9)
(k 7 11 0xfb242f3227110c32ed2624d130ba49b0e93070c379a0e28a75186934c863c4e23010c7618c349878a247567976e91f66ba22524d77988b3acbb34c30ce24cd260e0bf93a3c8b34c2464e69b1c6baee4a49c51c89c3cf3a78c395b1c49d8e4591369b3c84aedd2b122e89a56809133ec849232512239c044489151656e9938752c492a12619ac31caf93a4ce2102914250185884a26e91d70735da6c1))
(br 158
(br 96
(k 6 10 0x37a647595e6b97281083a05ae5cb4c84829dd65da1c35e1273589b443e2629dd643dae35ceb30d1949e6e21e93abceb35e5223293abc39b0c4987361bae8a1bc758e64bb0d725d)
(k 7 11 0xd71275d8c3809ae99057b0cbb938cf5188b34cbb588a35cc94425f6898856b9133ac8794580b0d523acd744d73111ae578ab2c5865d93f4249b10a92892bc5012ec9c81c6572f327e8994b4fe5615ecf30c6baee2a1aebb13623e56c3136b987892a2ebb0e22a4bac3758992c458ae5a707))
(br 62
(k 7 11 0x2edf66ba646b894a5715137217da32f3233110b94ed3710b5fdbe4234c9ba584db5e7f2519e2ec5fbacd3588eb2a44855e9fc2cd35cc1c4c9093dc5f88f8c98c9b34e4a0f72bd732b10163c2c33e56a926c4798e256f72bd73197981e4af5ccacbf1ef1926c8093f8caa6235d)
(k 6 9 0x1094cc94405863c59e22693c051963bcc15f2b808cf31e33110911af099288f31e023ed13122eb0c758c2632c11821e29f30c49cc325ac52231cd21833716249b1e12e9))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [89] [] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
