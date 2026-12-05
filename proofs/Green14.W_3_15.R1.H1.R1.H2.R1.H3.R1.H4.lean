import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H4`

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
    (hk : reject3 218 g 4 3 3 6 h c s = true := by as_aux_lemma => decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR115 : Nat := 0x2000000000000000000000000081000000000000000000000000000
def rootB115 : Nat := 0x7e800820000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val ∈ ([89, 107, 95] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

/- The tree is partitioned into blocks of at most 64 terminal colourings.
The kernel checks each bit-parallel contradiction in a separate auxiliary lemma. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 119
(br 93
(br 102
(br 121
(br 92
(k 6 8 0xfb40cd499a1e83c749496224c8d2063a4c44ba045b52e3da342851a284e940b3e6b0904d6129733d0245d09474579432926b3146962fd)
(br 99
(br 86
(k 5 9 0x8a922f911d4badc1f2c58e894a5a93d262a4548b1ee4a9910950a948a87f22e4ab1)
(k 6 8 0x29f150999887ba7c241964226414d33093f662a5112133313f4f952b14112998e874cd41959e52c961224f091131b7e8b14754111a529214ca244583895c6749d3e2aa1))
(br 141
(br 77
(k 6 10 0x13f1333124acf24a90a94528abd259e58ca0d5e62fd2b656d4a4bd9e2d4494653389ed855b37a267f090a0cd65e4c4224ad286825ad26ae263354750b9fc54a48650ae4fa5662f9)
(br 86
(k 5 9 0x28250c74b733c1b6823d9169929422e2ab123e24692f9)
(br 80
(k 6 9 0x7ea2b491626494b251fa234b12962b611493a61240e4a5263a525417e88d0da9924a2bd63a4a062a8914a2c51d11b3524aa4a96121635b295fa77)
(k 6 8 0xa090914b15b0c941dd4a4fcc4206827e8a584cf44489557846cc42891b154f84d62a7ed85315283ed0238d844fcc5f2c5))))
(br 148
(k 6 11 0x4251510224b0f40d2145532e912646867c94e9409322644cba55e953142dc57488f924aaac2562ad10753e2a24b09296a7c5616212cf41c83c56420656787741cf7253f592a1)
(k 6 9 0x2c71514ae91f252b1445df27e8790e2af8aa542f4a57482be83253f4f922ae94a85053f153e47ca958a81)))))
(br 129
(br 131
(br 148
(k 4 7 0x21321076a127f508652554e43536c9)
(k 6 10 0x90972495e226c4daf4c986cbc84a1a3263221b59236ed21a78b264b3b1420894d90950d252107727d42539574ed37318d89114ebd11248942c91428108526e6222d0990a661a234b542498bb5731d))
(br 103
(k 6 10 0xb0cf63648561252f192a648c93efd1154650d9f9278da8c2f91d4a48ea264a4fc26a8192c254642490a62b0bb49aa3a76a8c94a3a44a6636a11fab9041ac66a132a18e842546b126652ad)
(br 138
(br 141
(k 6 9 0x7f937532821c68b5f0aaac26f2653617cff17a9aa3a9b38cfc358be4f5fe15b1d2829924b0b1da9aa3a714dd5c378be4c43e92741136499e43896e5055a4f5328bab895a7c2828997a6ccf63)
(k 6 8 0x137290a7b1d29959293fe66fd0c7768819a89b13656adc4da6652e91325055a24286a65422524ca8494ab4be1413ebfd4e3a41c612c74a45e9294cc35372f))
(br 152
(br 76
(k 6 8 0x11b31cf116512b3d8d9650f74f638c52845097e1a4111d638c92d31d86892d051d78a243f52523a92a258e47487bf5257892523a368bf2f86886cfcaaa835708931d4e369b)
(br 94
(k 6 7 0x14aa3163308f23c51b38912a70ce4bc677494623b6324b3f24b095b8428b5389b42dcc63794133a26369b)
(k 6 11 0x5cbb47ed048d9fb1d11d3b44d9d6361729f435fa2e4a574dc4295360b98e8ed8da344dac4a57e8a5748a71da58892b2512224e952a6d6f3b0fd468a721a9b5b9622dd9329)))
(br 82
(k 6 10 0x8598e1fa74d063725046cc7a4a65431d1d2286a18ea362864b091fa4d54174c648d8a1c6dd3210ad8ea423f429e6ae98c943242a0a664af1)
(k 6 10 0x50932e914f22e3a4cab4468a12b63a254a1768a75e9254353271142c924a4a5d21d4c92644a55a5b932b186858ab49ea1a9926ae9495e26d26a8ca4a2f61a2850d16e49532f18e853a4a4cc359289))))))
(br 153
(br 86
(br 124
(k 6 8 0x8d9fe9318e7fa6424e2a7111f8a88ebfcb18ca37c6eaa9122a5866a9e91522aff4a51baaac445a369e837c6d1796838d563af1)
(br 88
(k 5 6 0x12512641d168dbf44b86d499061f6ff45c5431c9733e6b09)
(k 6 10 0x1fe911fe112631b6829333c454b7a0893789d4848de12b0b9483692b154a48fc75fe24b090f641917156392d16b1d495e2990ca639fe20d4231c7ea128abfe8224a28d8e8fc75e2a5)))
(br 92
(k 6 8 0x2529899ee915e49909588ed2c66267bf44688558858a5c9f76c1c1dd1216b2d4252e4c4ff424fd41d3e10b0941d62a3)
(br 98
(br 124
(k 6 8 0xa0a6290a7c204f14f94afd0afa294a237314853f0714e20489318af94adc5ba0e4a5023f5077f8894558e5544fc7cc75863699)
(k 6 10 0x4a423652b70b741e5247e36638b0c6d077fa648592983bc45796e204c713d8ebfd3209985a04a0a431b26a8ebfc92bc54ae90818e88b09f50c6d3246ca0d8d4afd))
(br 80
(br 131
(k 6 9 0x125455091178a8778d9e27fac4c91621ff154953255525408fd64ca48ba767f88b99f1519f25a2892b2652ed)
(br 81
(k 5 6 0x1152167fcfc3d8994499f1b1fe46e2e24b4f9487b23a894c91b0de41b1d9f09)
(br 126
(k 5 7 0x13584a366f18c45a121ec9923a718dcc44ca361fe8da66c615e8d232b1264e315)
(k 6 7 0xcf19e39c2446dda1131b8a8949db0b4264a991298a91576884cd4ed6788c8a33b236cf529292172524a3fe9e95c748d98e94c5532e9))))
(br 74
(br 116
(k 6 7 0x2bccf12b41e522bdda99077102975191b20ef13fd4e41d5ebd1fe3fd1b4883ccd450e13414850249485cd5e2a5)
(br 126
(k 5 8 0x3c452a2c2954e23298a7d1b1b14a2f48d2954e4b8814fc243e4e2af)
(br 131
(k 5 8 0x11922a928c9948ed3263361253210c992bc445d5914e4fcee362f492932a512d4ca4ac978a5331)
(k 6 9 0x849f29f22a8484fbb5150ff78a2a84cf63642c4c61694c5464a53093c64a9923233d153e43e4a7398ef633fe3625267c2c94c264aa3))))
(br 116
(k 5 7 0x892447f94676a52527f8a578a6494a367f9e2bd)
(k 6 10 0x1074244c9075ec54fd0916497a529291c53278c94649353251a1c4855e94b1913b8f87c9fb3b989464ecc626438af4a5324e61fb4120f217f8f923492b24a5265e289)))))))
(br 141
(br 81
(br 177
(br 55
(k 5 8 0x40932a1162ad17a435329b2942448556be42149156936cf)
(k 6 11 0x29c5ca7c11a954f8991f2bd539cc5692a3b53527a1c49998a54a1468b92850245476b3cfa262f91325ac7498a2a7cd0467abe8b9f65acd5126720e3ec24ccb092d54a4344993531a5449ab5f277))
(br 77
(k 6 10 0x2245e9321f43e8e29a9da6346a9c1da632d486945f22d54a77119254a1468a526512671224350252884ca53555c84cfd9e25e9fc35f26f)
(br 127
(k 5 8 0x135504a69f20eb90a537ab4448dea1129468954c97aa7)
(br 147
(k 5 8 0x4749a9da7ca3acf12a991322c55a5c8cf509147c8769ecf93b91d264525f2ad2e4de71)
(k 6 8 0x14efd13e44c2456be42f54e7b1fa4f489848a7839ac5e97250891569bc4897a1f4894c97229426662f92964a687071da4d4ed3e56acf4a91541d4273)))))
(br 73
(br 103
(k 5 7 0xf91faa52647eae4295d217d0a4ca6c7489986a12a10f94890943542ad)
(br 76
(k 6 9 0x31c4f55e952845793d21a4e50d369f35537ab455e2a21a98d4df21f46d1c67e3ecbe284fb3391521af90899793d4c50dab90b9f9b4de9b)
(br 139
(k 4 5 0x314a11427112a44a148a94a525f2ad)
(br 148
(k 4 6 0x56c54f919325142ed1725694309)
(br 58
(k 5 8 0xfb2e49aa8274a5416b314356e4350a3ecb547498bb49894b4174a6c78a82ad)
(k 6 10 0x3fca0bf4fb4242b66b191358cc543b5fa849f6425373115b44909162fd989093ee2a10d3ec7495b099a8a1c263a891d23b4e256c544345ad0cfb56be6e263))))))
(br 57
(br 177
(br 76
(br 74
(k 5 7 0x14390ac32d22b410a77690d64cc425f0d425924c5da456833d)
(k 6 11 0xa236bb6627d090cf5dae91d2283153ea9c8686f2de62436924767a4365e4c68218d4e8920e4c54a1db314e52f5062aa10a78e8a4c568229df2c5))
(br 91
(k 5 8 0x1daa0c644eddaa087c97b09448c92f4fb3117a29632294bd44a9ca09f2c5)
(br 66
(k 5 8 0x14aa11f25e94a424ed67a6c748fa1dacf3e52a628649db311db0750a7c145f21454a4c57aa7)
(k 6 10 0x15e8d18a5289ea6a98a352a32536325422f457a34e2fd0a18e8839d5da27d9e2257a14f3b2f44db3d4ae9))))
(br 169
(br 124
(k 4 7 0x2661a890712149986a6c14f314ca54c5)
(k 6 9 0x26afd27b09216869fa2f49916e53b25121370b52cc4389d221638a6d6e28422542af0e2a707d2568238a169b4cc543c464cc52a14a1c5dae91da5be128526221286b24ed4fa6536cf))
(br 83
(k 5 6 0x2f4c91123da644c9da2d49ea5593071922149990a94295121ed2a3b532f9)
(k 6 10 0x468f95a867cd485bb572424cf21290c1c9a94a42dda2149964cc442932f94a8a5085cc5db0750a7c265422529512b093b60eaf))))
(br 49
(br 169
(br 77
(k 6 9 0x86cc43f45bc357a2f66a434fd64a2486886cd5f63f5da1e42ba1612cf081769322f4ed15b35506c63b45e90258cd4e31511f3ed5a2dcad16e852661af9)
(k 6 9 0x86be4c9488c94491a3e47fc54894ca9c648991330905ea268276bf6622249ac344cbfe2a4d4ed3259e9f))
(k 6 10 0x15e7b1224c876c1c994691241c46be4af3da9c42867a0ea10f99a8a14c521768f964a5490a24923f5351fa2349583bb5729f))
(k 6 7 0x14a4c93b468ee2f44cabcb7aaf3b3da9c4493b749314845a91a814a90d3f48b932f96287ed65353b5729f)))))
(br 133
(br 81
(br 132
(k 3 4 0x2b44d5fee925325)
(k 6 9 0x1314e51513141c4c99ee99084099d354c62b630758ea524c9da2952933c5550299748a10de3f8ce9b0ce76c1c948fb53d02e98acfc768a52f4ed928811db075c8a5569194343b57b3141c4cc95372d))
(br 116
(br 73
(k 3 4 0x454a0a629922b29)
(br 65
(k 6 8 0x244ad0ff849da484f116e813aa9424a84cd502514f152b3c78884a0536bd131a39099d909a18ff3c50d23a94a067e99)
(k 6 9 0x814c94a7f17a4ca5c84a7c4254a678949329b8a91d2630916e529314c99f2119e4cc56c6243631e452932af4268673)))
(br 131
(k 5 8 0x10d12e4cbc4265e276886b2486c74edb19cc4a92978a2a45490a2a96c3532929da83)
(br 86
(k 5 7 0x8aac49933c67c944a61a434949b62a4a64a931292961223a99295e343)
(k 6 9 0xa0c550919e254a18aca46294224d36c715e4c65a8ac341f57a78915769158c88ad4e1a2a7310bda9c564a4a49288986a658ab7)))))
(br 125
(br 81
(k 6 8 0x7f98ea525a9faf45e8ad7cc34639637f87f19e4f152821d2752f47fa664e2f47ca64b90ad7cbfe5f0925a21a7ca2b3922a52bf6c717)
(br 116
(k 5 7 0x7fa94988e2bd12125d322057a494ff52c240675286750a066b15)
(k 6 8 0xc743484849c9d2186cbc5885299f2f8483fec6b14962a3fd1743424e1b2f12786d0df2ad1358aa3e21a832bc20e830993909978a1abc318a539d8e2efd)))
(br 131
(k 5 7 0x11528b1d45c8abb43fcf1538f192874881509ff6376a0c8b9da3b572949174a5e343)
(br 126
(k 6 8 0x4548ca2f5722a23b5749a2c4a63250c5058a938b8f11f3298789345c26503534a62aaf292a08a08b976cc476a96321f3452e4f18b9173b4538a17697a8bd162b63)
(k 5 8 0x3a41292662ac55b9153c55af911d4865e29450bb40e33f1336b4192d2432f49c75d2ff)))))))))
(br 92
(br 118
(br 81
(br 82
(k 5 8 0x8da4eab0a1a6363999f612b314b6171706f9987718288cb44acc61675)
(k 6 11 0x45d274baac3ba4caf89308ddc60e634a46084ce12932c60f17a29f421b39445020a18ba4e0eb52664b88ba7e0e951273b96342c7727e0e27d8275))
(br 116
(br 73
(k 6 9 0x2d446c7b4a91d4450942ceb3111b558eaa52565063628432ab4a0a54c64bd1d15f8da67454b4ea1d445256530726625a1f4a5289073297c84a227510da2a8636cf)
(br 129
(k 4 5 0x26c9712eab16a4c4ea9f2121d622a5)
(k 6 10 0x20e75182ab22284a942549b8db3c136cf8d8c1222a533ce75310b3a8559546515642d354f9d52233c96a530714a3aa52678af5594c88a1a84a0e634ad0c18d2f33)))
(br 96
(k 4 5 0x28b1111a52cf44b9422851a1cd4b2f)
(br 86
(k 6 8 0x23488a829312e28b114699e529e4558a1a32a5a090907b1d6ab2788a544be1a45d114654a24c2cd14954360eb1)
(k 6 9 0x12b14a16d2b4312b0b0ea5284fd09aac9c67d3d2b030a53c85853b96c2d2a28446ad42628d5a9e4b138c1c1c53146850a365e4d5621cd3d23298ac54a25c31cc498c1c32b3c968ab28636849ed2afd)))))
(br 126
(br 82
(br 177
(k 6 9 0x73202989fc78a2250a629322e2ae224243c4a7179aa548c9114667a9883f944cf45e6ab106547c50c6e6a29d334263ae92cea3)
(k 6 10 0x26b1f12f79a5633e671d4441ce664f4c1799a71727a888f328c67ba63a0738ba13432671f3ec55ba66a4442c51b3520278c76f245))
(br 88
(k 6 9 0x33c67a342aa91678849a633a5c5593614c9b9db3d1b350fa368d30f32ec248b99d2e4a60e11b1b05346d8c8bb4d9e950699e699c252e25c8d6794526684d960e85)
(br 70
(k 6 9 0x284319a626b3179a9c1166a509ac2bccf3c4c18b9310c679a2ec18486714d0733ca1306523cd313048b8f384c3e2295)
(k 6 6 0x3148505d6290a45cfb0b6559752b112123a60e1ace96786b1078eba58a33c5b12e3ecb71112e6086567cd52a81))))
(br 134
(br 88
(k 4 6 0x1073a4425174b90945e0e254819a69726d9ead)
(k 6 11 0x56946b5084c1d272919e11b25e3ab551851ad48498b29839d28113d8e84d68626aacc04f1979e478a555a2627910b212132983a344a90233c7da2e8d248b52f90345c56946fb15a7490751ad4eb11))
(br 142
(br 82
(br 116
(k 6 8 0x10b4ec33d2e3cccf49ccc3a99e21f4f799f441ce6999076993346d0f79a9c4ccf35093e266859d44dcecab3cd0309)
(br 81
(k 5 8 0x109444ab056d0e171714341e362131b41d119083fd0d311dc9b859d4486124249ead622f3)
(k 6 8 0x107202f321f110ad0ad3c86d2a4baf380884b3e232f050eb25d7981e6beaaa12f34295519e55d0c7b109a1bce2321)))
(br 90
(k 6 10 0x1261124bcf55624d9f1108d24e5e24c7513e49b3e430711a404cf24e5ead13f47d1b43e2210301978a1a7a9727acf02fa7c17cba93a1c1e42f31562ac9f109b3942814b9171d4f30ea79a7e0ea3)
(k 6 7 0x2024459e1d53549cbc3ea863a956a320e504ea55884c459ee920e1e69f29e220fa9312e29cf383a7dd2c5)))
(k 6 11 0x12f56c04e90ab12a93568838ea9312eab748839d5471104bd1a0909dc958ba3583358092927aa5748f314e34e2f2f1f7210eaa7a2e3a56a29ec17dcb48184f95679ad4be1cd4f87cf622c5)))))
(br 77
(br 116
(br 82
(br 127
(k 5 6 0x10346c818fd47637792127691128e3b0b2568d92b27b1b4eddb21)
(br 120
(k 4 7 0x9da3b2107d8a9412f4cf19f3b2663b0b)
(br 141
(k 6 8 0x5e9db0b15a4d52f7e93127a90cbdda2057b090bd928b5262909cdda14128942737ececa087750a225252527f31858399de431d)
(k 6 9 0xed4948cbf48f90b92a5f091e64ada625efb23a7e97b2b23af311f84a0f3b067cee3a4edda5ec2ce745))))
(br 94
(br 152
(k 6 11 0x43c4b49fc65f679a06112fb3b4879327d9da511126f24ab58d9c4404fb40d8e788b5051429125acd42d6762d4eaed8dd8c8da4a4245ac6e6a46ddb0b)
(k 6 8 0x1252250721683d1457a7e3ee5a4fe0641c898dbfcb18f185a362171b79c744d50b9f91f20679cbd2e46e0e2c485a059f09))
(br 118
(br 103
(k 4 5 0x4ac9ea764455a4d5454ed431b)
(k 6 10 0x206ff0754f962277031b5331b5acc42632f8189985a564e45096b45262afa7cafac498a66371504b5319da64a08a1506c693132a38d92b2771b8589dc6c8dc260707))
(br 90
(k 5 7 0x25a9f1fe79adc2a6ff96a1a75054e22ff96a1a991153e89ac261ab1)
(k 6 9 0x10733e7684ac43fd3225241c97a091525ccf9aac52afd079ade3a42484c1c3ce3a84adc42622cf3a89a93586c256246d2933c8399f1d10b40e0e67c34216f131d1b8ec5532ad)))))
(br 81
(br 141
(br 142
(k 5 7 0x890b79ea4a7d14a18d6a5ecc4679324c4f95ec342d56e46932a1)
(br 132
(k 6 9 0x5e99ead8bd0b55ed2433e7a99a9c7c19d1a569354957a073a5cc5db5f05e9f662506322667a1f252bf6922f440b3c9986cbc14a7d2b433a34bd5a8f94d61b3f)
(br 152
(br 94
(k 5 7 0x3f50d25e2d52af9076a4a7f1de970b0b5259fe1fcb5145da144b55b8cf3e4de71)
(k 6 8 0x3a9622a4954c89946bf4a503ac35624b47d52863468889f32d0df0d4cad45a9625299e18e0e1f2630e65aa5532ed))
(k 5 7 0x2c55a5e85ecf56b1506fa5aa6fd1398c919529f24f60eed))))
(br 133
(k 6 10 0x14b22a4352d3b60e47498cb52525b0d4c9e60cf150f34e52598cb5095ed1c2d65a4a5112524c97aff0a52c92a6386731d7b318a863a94bd2d63a1f72933c7d96abd0fe37a661b3f)
(k 6 9 0x2f4fd09988c24ff2c66325a4c4f9406122d4bd06f4c97b0d9fcbc4551d97a3e94bcc405252863a9885296b1d20f0d21b153c90d23a92a953141c4496a2f49986c56122b51d2f4949325ec367f03)))
(br 88
(br 134
(br 91
(k 4 6 0x4c4da49c6c2a61f676b59888da5f1541e1303)
(k 6 8 0x11f4ec8486d69cbc84c6c4992f46da649488ad4ed2529dc260707049c1e164c4938d88dcc48dc548493f0781a6442e2a455a68184b99f2f41c24df267c6e12ad))
(br 86
(k 5 8 0x3c48dc2446dda2571947d1b7e82f5a6819f73942e2aff)
(br 126
(k 6 8 0xa295584a628d12533a9483a2a5288dcc532455071319d9e6a5339f44f8ff3c69e3fd314ca54848fb425028d93d0d34fcc4818959dc65fe71)
(k 6 7 0x508fab71fe468b73ccfa92ad45a8d3928ff237254c9e6bd23642431cc42d6633b1039dbfd6e4242556a32cc44c64225e25637318abfd32ed))))
(br 74
(br 121
(k 5 6 0x47d0b1f252cec8114f7eca43e6764953d848fd0ca64af6631b)
(br 76
(br 152
(br 141
(k 6 9 0x25ab5294c912fa58538d4419dbb44f8a51f8c92b8a7324c7530ae2d476a1ac931c0c4f8ced31da8696a93)
(k 6 9 0x3b677032a633c2c456563b50d85863bb50d81c4440d0976863c0e2a0c63f8ae2fc0e1b2f1da7f885c55e258d4b4fd0386c1c54d639588b58e063fda6fd))
(k 6 10 0x404ed23efd0ed85a0e81c950d2021fb1b0a53e5fb112060e3118dc567a0f9a9cb52140e1aff11192a1a25e88a373d40480a23255292f21b1b7c84f521aac6c81c360f09))
(br 86
(k 5 7 0x10914a498835ebfc4987fc452f7dd3c222ff3c51ab50831d57a565454251a425270d)
(k 6 10 0xa72d4819a725425930d1264c606ed1a6bd1f2499928683fd318da7c9333dda34c226120d27cad44fb26631b5ea144994a46d012a6819a6712369799d7afd))))
(br 60
(br 86
(k 6 8 0x45525206799f6a58f314a83a2b0397d3c264b77fad4206ed1d56e20f0323697b4d1a20c8ac0d330d)
(br 90
(br 134
(k 5 7 0x41d3e8507581876993039dadc4c6a64990720e8da5e18c5f5bcc60699)
(k 6 12 0x10b2dc29602f307d79c1c8ea124864a5083e63a76a14474ed3e47cd4ce649a06b71429998c6c88a0e25b5340d6e475322dc96a66021a70727631a06b72667aff))
(br 82
(k 6 8 0x1f43fe0e1f4a18dc74ed23685841e4aed9d8ed49606b723a1e34f23a92b1cfa474ed50a642227d39892c748ecf636f3)
(k 5 8 0x83c94131a5a0e9f42886a14859538da07255b895a5e4bd1b98c542fc9532a1))))
(br 121
(k 5 7 0x10139a94b52f52916a5e95b7e8b5908bd2d49093f88a967b1b)
(br 105
(k 5 6 0x2f4a516a5e9c4648cf5283ecbd7a85256425318d91f46c2061298cbea699)
(br 129
(k 6 8 0x294769925a89ec1d7a7119227a90ced4a4053d5ea1427a98d5e369f82951584cbea62031d2132516a554fa80c348394b3d4867699)
(k 6 8 0x55e232b2132f1095e91910a1b533317683ea85fa2d4c92f43ea5a98a661a1fe86a12bd028a661a84ad47fa128889964a967b1b)))))))))
(br 82
(br 98
(br 144
(br 142
(k 5 7 0x41c18f4f3a8b755c444bd1b4458e9921642d564cdfe1574126636e9)
(k 6 11 0x514f14548896e1f6ab60a345b87caacff6093574d748b850d825bbe4e9445564ee360f94cc1c4cc44a0ba5ff3d1322dde23ec8bc1ca794f4c8997dbfe232d))
(br 116
(k 6 9 0xf33fe4e99c7455c548da7627b117f8ff2231b8e9148d8f31e67dcd62a08b9aab4a0cf62220e1de0288d1499bfc3ce22a0c6e3b6303ecc62a5151b2ac98af64a1dd153fc3ce67451333bc6e3b0b)
(br 74
(br 126
(k 5 7 0x4b47fcf497933a0a2e506364f52d88de4399415082f941299cc7755833c7d0763)
(k 6 9 0x1e69a90792be48f98292892bccc12665b01097a37271f24f682ff4c8ff45d8213d7cc9c5598e85cc5e7150799f68a24b4330463a6426556f3969453fe7b11))
(br 151
(br 100
(k 4 6 0x1494f5fb1b1117e90144532ff2224edfaf1)
(k 6 10 0xf328a810f296b1c4cc9334d32ff0b4d3e02889118d83e4ff1b31e4e4051d9d880af48a9f28ea22997f9147fa62789358085e93279c551d7c8fd2631522e4cc443fc799f254d160298c74bb63))
(k 6 10 0x143569e7012032d0993ce0278c947f8bd20e993991b41da6205e7151e641c839ff1ba08f398982504c97e8839e67ecc47e8fdb0a04c17c8ff0997f9148db26233d)))))
(br 86
(br 133
(k 6 11 0x1352872d28679c941ff019a8a0a23553ee2a445da276c72ae4a950775591150d2563878af429a86c78e8ab0fe33af5fea322e8a89db1e4ab111b849da4d62a1dcff286a4c6c3b8da5ebc63ae9)
(br 177
(br 142
(k 6 9 0x18f0118e791e2638c7799550fe3bd0e36a312727a505693697b337f8770eea1287115063647de2e9)
(br 138
(k 5 8 0x11f49c4cd2f14335848a324e4f1b3c44bca645a368188f94cb128ca0cf66646df6ff)
(k 6 8 0xc12324651b74c248ba3e28e3301236244c18491925f1f8087728c83a0de32d23649e2249d1b8cbb496a7a3a511b28f13fe9e234ab23e830cea311ba091b9aba512fd)))
(br 34
(br 188
(k 6 10 0x4ec5d0ba449248ca028483bc9d464749dc6dd2ab133459119684a96251c9d3b8d89528cb184b1c41cf94b67628c99a36e98ebc42371976844c6c4d5131f257197e869a54a3968a30bd99ba63aff)
(k 6 8 0x23e4cd2f63a37091427c9094b58e20ca355c9c8ca228d93247d1b5584299c969fc835ebfc4c9e63c51b5185ecccf1109a1a92a0c6dd31d))
(k 6 9 0x84c7c4951d81cec23b033c888bce5a1e72f17a798fe51c9d3b84b1c9787f69a0647c4c8a320d7b151d31d9991f1da96c6676ff))))
(br 80
(br 126
(k 6 10 0x25450532ff31c1752aab047df33126219e3241d0419c5d80cd52a16e33d053158876d1423e3bcae931d1278e9078ca37410a722d124751f46cee32cd5d363236639197f863c94ba0f363c9562c9)
(br 118
(br 116
(k 6 8 0x14549c93a5f154948da0e49dff1d1fe0ff33d56762131b3fcaba0c648a93b8c8559de3a2ad3b92c2c819033ed562561ccef458d9273edff21)
(k 6 9 0x14914983c54a4c7460a0e41c4ac6e173107397c647da0e818839cc4ca54b185c941de06398a1a0669c9498ac31b4c9093ed0b0831ce86ab12b1de4b1b292a7a56ff60885a06ab11a3bc6c41bfd6f21))
(br 142
(br 116
(k 6 8 0x9990b92a24859e7192024cdff2b0997fc9c42de2425078db3c7884259e931ce3642d1b558a4c6de677)
(k 6 8 0x9913284aaca4a623fe571b26224e99a4884b1e86f3073429e70710a5b8428bac7799491034269ec7126ff0cf90bc5332f))
(k 6 8 0x15d0c779a4e257591e229ef363d74fa46497add070c7989074285db0bcc3fe421ff212787fc84d645cf34ab051b15))))
(br 74
(br 126
(br 177
(br 65
(k 5 9 0x153515f7352223ee2b3d3a5310736094633c64514fe514f94eccf1f)
(br 85
(k 5 7 0x17c3ece95792b4c54e4551946d1f2f9cc7494677)
(k 6 9 0x5324c7f13b8ca2e13b7894e3e50519959cc3b84ed458cc5ccf0e68dbcca68d28650493a2f010a3a0c65f629c772027f8f9412368fa1335748a75048fb1e6265)))
(k 6 9 0xb1504a29ff1121231cab93c049ea8a3ee831925e264aba0895a3eab9aba41ce2e8d91731cab2331b848c712230aae4e4f5197f8cf183173ccff31c8f8af95aac5f79))
(br 118
(br 116
(k 5 7 0x2766749492d043c96532c6c4850b98aac46caec9e3229e95d7642ff)
(k 6 8 0x4ecff18e2174329f0355c44237098c89886b7fc6ec24c6220ca639570b49e4aa3222065b0cf642485070e71b14eab11153cf24850b32b1e6299))
(br 138
(br 116
(k 2 3 0xa29e27d)
(br 121
(k 6 9 0x262a72bc425119ec6c1325f224a59ce6293892c25014c511a7b1c8c87cb051146883cc5195e8809835908199be457c467b45)
(br 96
(k 5 8 0x13d17a93c641f6cf11a9ec5c85a32bd39d148cac613e39cc6171b12d4c9014657aff)
(k 6 9 0x2071121280a063c509266ff838813c429a7a5d8d87d3ed3d88899c2499c9d2129f0b92a8c88a4e22297cb6022ac84a231b1f246e823ed0388bfe7a48452d3f8d8a5b3e0e2acc788c2e6299))))
(br 146
(k 5 6 0xf940d0125a8cc24969457486520d3584c2c608849fc738d98ec9)
(k 6 8 0x1093cc326624be3280b041e31f808a1c6d1984ba48490110b84d85462c309405e63e48587f83bc43f94641c05323fd3d3e47f92f40c643fc05832d)))))
(br 116
(br 144
(k 5 7 0xab4549993b26444aae362ad1b79c745593b0e6ab2663640dfeed)
(br 177
(k 6 7 0x13340c8dbb44ee32fd12f4d4d23683e9354467af339c5427aff99839d15e622c770ab459079d9ce371d)
(k 5 9 0x266ff0ff999e71d02f4ed40cbe121e33320f1b8e8a9c6c8eccdfe11981a03252128dc767779)))
(br 144
(k 5 8 0x2acb73cc2dc99788f3a29034cdff151e250c266373144855adc993ce031d13246e32ed)
(br 151
(k 5 9 0x9883ea3a7e9ce03450fa4ed1d4c5131b16e4c532f111226498af4fa23a9907399af602ff)
(k 6 9 0x1153b5011123e99325081444fa808ff0993ec6d92514ab222ff1418c844c6cff888a2c74ff809147f9118db24f33d))))))))
(br 87
(br 74
(br 121
(br 162
(k 5 7 0x4b9f223582fd088a358223488a2f3d7c894a360ec512e237090fb39c658224e8bcf439c95f2bd)
(k 6 7 0x39af47ca2a2f888b14a72715a22b418c93f11256be64a3f460c25119ec6c8891a4998a3052724a9ea333b1f260d3dfb29))
(br 131
(br 132
(k 4 9 0x1da5eccc1f29491afd998f94a5a6499c521)
(k 6 10 0xf15ecb48d9e3250bd234812c962fd24b0d04b532738da16ed1154f6664a5da2c49326682ff26615b2949899cec86c5d114a51a29f291271722f0d588389d3332666312e38b4c40a0d7b45))
(br 96
(br 94
(k 6 9 0x3f5154647da17090fb8a8fd3e62e84892ba61745266859f642dd221709a1ca48a8738cbfc3f89f319594653d25a92ba4e71b)
(k 5 9 0x3ec4090122e8dbe43ec451ac50848fa832568bd15022c28ca3441ac6527f83ea3636fd))
(br 116
(k 6 8 0x14f94c3486a644c88da1b594257a89129589435588cccd2b42d7a972227692b5894521ab1949093b556445294253315)
(br 86
(k 5 7 0x88853a1a5c31906f90c66991b45a6469a864b906bd22a3c5123fcf146df293)
(br 126
(k 6 8 0x445414d42c4a62c56933a5c5ad63939352529ad1656515293fe6650458d142ad624ccf6371521e8b840cf666554c51458b99e560ab389432543636f9)
(k 5 6 0x4341132d2133d86c6c46d0d4262a43527425f325)))))))
(br 98
(br 116
(k 6 10 0x7fa44569123e96e2247d4f82ea25571116e4f43ccfb2d888ff4b4919a88a92f2b0f3459224b995071562ade6898ea0413340c752ebd)
(br 144
(k 6 9 0x1f48d156890753e91b4ad431c63a24c53a2e8da2c1c3ea3a47556508831f429ccd1ab70fa1f51ac1)
(k 6 8 0x10120e80cb47cc944091b41c4d68af3468f341d255ec545ea0e5bc3422e88a3aab07c9faff99a7d12234bd4348394579be47fa1e8d8bd4ed2983bc4f33d)))
(br 86
(k 6 10 0x12ebd13334cf38aa347da1a3c64a9917a2f66a18c83a363db4c8dbce2a2f4458f6999287ca229a98c5eb4e1b4b1351e31588894a45da3b56e25d7a1ec2863a88a1a7890d94c5532e9)
(k 6 9 0x831253a53243485c9492c1c7ea0e41e4ab124a107255b8650cb2560c84928632645bca62ae950bb41c44064a991014c912c13ce7a225d2bd))))
(br 127
(br 98
(br 116
(k 6 9 0x4b4fd4d4538fd4cca48daf427f0313e2d5264cc6e7a1322ca7d3acac4bbee5b1112608925d6e99b1a1609f3ea4e36264930894cadca717a48a5e671d)
(br 144
(k 6 9 0x23a992567d9a71146c24d6a538a7911a5a836d2568dc75330711a2665ac10752de0e6089790b4ce0e5bc553253c2656f5528234e963069f6d13e5bcf6227d)
(br 151
(br 83
(k 5 7 0x9507b818c6990c69111d455118188d264c67d17a45533292a9c6d3273)
(k 6 9 0x15232542236732621ae2b0311d7ca221f62ad34c9fc358b72988ec0488c0cd33ea5c2d4fb8887d9c65221b2922a86be4a0a7a4ac44a4aba3cc753293))
(br 74
(k 6 7 0x1151338aa1afd01f67f039ec442d65a2632d4492d3f6563f44c8992fc467b1b1414fa5646d2669a6707)
(k 6 8 0x2de671522b0707f264a78ac6c07d8da354e4441f51246c6d3e2827ec6c81c45322f4993c4434f94c93353c1cf33d)))))
(br 86
(br 62
(br 88
(k 5 7 0x465da86c1c51b044587f5e836a0c8b0da933893327ea7a66a5ca61715)
(br 116
(k 5 9 0x4a54125711839d4ed1297692911d85d04a2c44eab726442de24b582bd)
(k 6 9 0x444318975b9261e2975ed14b50634c8975ec5431822e2a63468634c860d14609e3155e9e4318633b51118221a7538a1729469071e3150638ab057aa3)))
(br 72
(br 116
(k 4 5 0x4a5114d446d564cc744b9394a60e4a582ed)
(k 6 10 0x1151163d9013184c97b2d1325ec04a649cbc0fe6320d7a9507d94d2e24c7caf4de18d4ea306f1fca614d163b4fd217150459a73928c35063f4aa9f71543526b1))
(br 116
(k 5 7 0x93232889338e9013b51d85cfc2c511aa8a312a93a2c1c42d2ec1)
(k 6 12 0x58c645a9114a8419264758d540c14057a9718c7b99897a5da6418f942c609f33351c7c304f996919769111271b2964ce7288a8e2afb))))
(br 74
(br 126
(br 62
(k 5 7 0xa0a7c94a22446568c941839d49488d44450bb6623051541e8299)
(k 6 10 0x29c999daa0954458bd53d14142ed29e36698bd29e6731099a36a17ca0e0a69f29d83090506371541e322ac6996c4492e14d3e539c66211958cc451c1dd2690bd4f9562ad5291))
(br 118
(k 6 9 0x2f47ca628aa6414142c56329e87b0da324f627c932fa143d8be9585f9ea66631b0a352c8ccb61627a9327a98a8e3608d8acc6670710d4ac51c667e0d24cc8519989094b60ee9)
(br 134
(k 5 7 0x2069912f7d87d22c3ecfe07111039fba44a44fcfb214b61707)
(br 94
(k 6 8 0x22a7ca8c7cc6c46ca39687d14e7340453c662ac111b0a70b5189ea63330a641c2e2b070a78c91984909809194c4c141e5ae9)
(k 5 8 0x1112ac236629ea645191b0a70744498873aabe4838f98da225f4c888a65d32d)))))
(br 80
(br 118
(br 62
(k 6 11 0xc125f1521a28ae93f484b047ec569298994556528e91b30460ba6432b0858d8b17e9d31911b4ad2641a664cd4707)
(k 6 12 0x182a30a2cc6372110a5b561554ca95a2a5252b6088d2649398cbce925e425d24cd47070a924e5e519354a5d291))
(k 6 10 0x28df30d20e2665e51c74359460de53a8d2211b519d2734282931b519d31d147291198a92983ac458b24fafd))
(br 94
(br 62
(k 6 10 0x41c07310ce3313c67b1b10142831c55322331560cbc99880a331597a368388cc5582a30a341d1b183194296ae9)
(k 6 8 0x2149751c64839359791d4d547011195550a5a88ca148da266ae90f945532236f9519827488dba51273))
(k 5 7 0xa3214609924c9f42461a748c92644c9d2c13ebb455a3627673838630f2449cd6e18d463b5d2b5))))))
(br 132
(br 57
(br 74
(br 96
(k 5 7 0x53a6413253a9a369f0633b846d648ccd4c94f9192c66523692b254ebd)
(br 131
(k 5 8 0x236f94a50d12950446cee36ed09d9330d7ca2276ad4035aaa7b1b76a1ac9)
(k 6 9 0xfd23685bb49a9da236a764af44c9355ea2446dda2172546c59ca6f35e8991e64caf513150999685547798c6dda1944094345cf32e9ddfa244929fa76993315e92f3f4988389dcae4cc6e1af9)))
(br 80
(k 6 9 0x329dd0726a6b05b9adf28520e7c9350caf946a8ce904cbe61a46c90be49dc1e3ab528621a8ccbc97a66e98a898ac286cbc28c99b08853bc6df21dc8da1690a5e74995824ecac9d251cce0eed)
(k 6 11 0x42bb4324fa388ed3e4ab1113b60e7ca7d0a1f699a3679cf4f9202494fa86c1d021468144ad4454f93050a12f46e7b153a460995323ccb710a5aba512bd)))
(br 72
(br 86
(br 99
(k 6 9 0x12b0b1da53d0d9a8b128686af52a9703da557a890b19a8a32c64af92360f641cee8a2c52f3a66a28e4acf24e99a5e15646a8c9538a1715)
(br 85
(k 5 8 0x34cf350c3cc889f3434ba54a30feb123a9683fc6e6ae9)
(k 6 9 0x494952c45d25e5892b4f12a24eed7494322b49494bb1b20e8a879254b17cc34519622e8b11f24ba4ccfa78930de514fe5d8d8f91468d0929de0e7c93b4bac44ba661a65)))
(br 74
(k 6 8 0x16c3a51940ac44baac7c825a7707589930d1d2519294ee0e2acf6ed2828c93e24ac75183cd124ed273da7c79a5d56bd)
(k 5 9 0x869d2ed0609497c9947cc341bccaa34699241c3ba32214c13288586cbc6792655a8c86ba5daa1)))
(br 86
(k 6 8 0xb116460a4abd0b22349922ab1a48c12257b1b12e92a2a455d2234bd5181fe2a2664acf58b1c4bdda28e5226492af6021172f0fe4bd293bc1c4190351b3d630d)
(br 74
(k 6 9 0x3ce9e9dca494a771b0ee538a79dc345e87ea865229c76a847697a9f8d92f4a53b8698e7b1da22e94a770d64894a1b073cc40ba57a9729e236361d25d53d023251b0c99ea4a147658ca057ac1)
(br 80
(k 6 7 0x1031d505293242062a8685b94f41d46818ead44663646cfd28ae928294a8b074084ccbc429331b24e33e5e9dba498a529dc1e1aed)
(k 6 9 0x9960bb4469922dc41c972ebcca340851a04c986ad492a8a193259482149997a4a74c0e1a08974d053122ac113260b2636bd))))))
(br 142
(br 116
(k 6 10 0x1d4858dc1d0b2370d50bb422d5646cc7156a73491b21a63adc83b3c85aadda10ba3a9224cf3a7c5532ad09f408b794853a649f8d90f12b4cc058ec5)
(br 81
(k 6 8 0x83a36360ab3cc0d0b20e3bc6ddaa110d46df21bc774988aa34bd789251f23d9068d1f292af58e25d56ad)
(k 6 10 0x10d76b24648c914e5d4687e96e42ca51b16e42c35daa114e1c486a64f2c5083ad3038690d31c80a1a2fbc4baad)))
(br 98
(k 5 7 0x992f55a790c9444c12053e951114f896c4532e9)
(br 86
(br 85
(k 5 6 0x494ed12e5312e41a54a30be33d061e65f20cfeb1)
(k 6 8 0x155223433ece91e61f2b13a5271b1437c874a4e3625da70d146454cf748869f2a34687922ae94c91527e8a9f30d5899431899298533f8951e4e93d867c9492a92f9518b1ac44cba506c7))
(br 74
(k 6 11 0x465e6fb11b2ae4af915701055af65a286362f441ac49f60bf42066990651af4c992a2e17a58bf4a37dc345064a8690d8ca224b450c6dfa25ccf51886a76b133dd2ed)
(k 4 8 0x28ce9131495194365e464775189f33dd2ed))))))))))))
(br 105
(br 77
(br 90
(br 138
(br 121
(k 4 7 0x3ec8d2b1464ad3f47e02355431d14546e5f09)
(br 85
(k 6 8 0x135749ab134ac9590e1a311223253c8d5496264d487c45d28f2267fa564c42c8e3093fd3e424ff56a3b1b)
(br 94
(k 6 12 0x8721a202717fc1c3fe6280a644061a4c5017fa8c8da5e10a9293228cc43fe627140497b46d621ca326268cbea68f113928ff27e1a4344fbfe6228e02d5)
(br 76
(k 6 8 0x4251d2128ea2627c4bcdb09a9a3c4f4ad84a3b1b11d83a02d52622555a47d238089ca426715d42ff)
(br 67
(k 5 8 0x46c3b535749470d10d1426727e7244602ff0da4fa3c289425493e3fe02d5)
(k 6 10 0x769fe88d4c4b1aa33ac4a5236568ce3a51e93222749aa2c4e98da7c5688f889aa47479978839fe8eb5642356261493ea1ad55888f0fa86ac4a521a80b554611b9ac25d275))))))
(br 124
(br 66
(k 5 7 0x68c257b2514b8dbb49889f50a031d0aac749f8da1f0d)
(k 6 10 0xa29cc399531b00eac992d2cf246d0f438a910f3989a3c43626405fe2f63a4c4ed4750d54a8c41d1112b1b98828e23313fe0213f3176921272a18e91d12a909ce4a99))
(br 131
(br 142
(k 5 9 0x3cc990d579932247035e9ac98a232f09ec0ca96a8a14cc843a933130de529324057aa3)
(k 6 10 0x11104c9e67340ca99ec8448e02262749cc43aa6232d2628487d2626d88c94919aa2632364821e62c925aa29d6230d))
(br 82
(k 6 9 0x12150c6c81b541e6d50f33e9219e93b2581ba444e5a3463a17268c75e61ac92b549927a76ba498a3e0711132748e93993123b11284d1429254760709)
(br 145
(k 6 8 0x1212366ac0c81ba498a3a13f1d79c442e65a92890bce3a6ac048e90e5e8c92b53b4c4acab71d8d880a3a752f5470d)
(br 152
(br 54
(k 5 8 0x4cc945e9da3b50a4cc6c5590143d0e40533112229a9dae911d86a02d5)
(k 6 10 0xbd23a6488576c6c44c42c6e1a80b5476ba44984f9a28d5590313f1b43d0f1111a4e5da405aa10d47a226a944876490f404c946cd55e8bd3b53289))
(k 5 8 0x43479c0511202ff08540cd71d22222264c6d0f8689ea6a85849014450d11186bfe7e89)))))))
(br 94
(br 88
(br 134
(k 5 7 0x24b07125aa9253b672a30cf3786f488f13f894a3e97c252ead24ad5)
(k 6 10 0x2b5193e4929f2ed1728ca4a12e9598bf4689073e89ca8c99354354fe8f8789fcfaad898ad34491a5e15e51c64d19c9f5fe1fe7d1e66aa7e63151253ea3e4946b4c69e47d3f09))
(br 81
(br 145
(k 6 9 0x979aaf11fa7c8b90ead58086ac04f93ed0425af93f662474f980a644c6724c5f2869317ebb4455f2d121a8a90d898612163a26eb7c6e6325)
(br 134
(k 5 7 0x4bc2149748a030907f21cc29a90123f39454df25091979394c636ed)
(k 6 9 0x849e3130a5c265e29725838fd4263e0d58ebc456a4b09898f952c76aa4f18d8c4455414960e52e3e3fc3b66268be636204ff3441d60ef124a4bd4768be62739)))
(br 74
(br 143
(k 5 7 0x10d4048d9e71515998841cc5da0d54fcc532fd132928a5cc5fa45442b2637092366a9faf1)
(br 53
(k 5 7 0x21ad541c7c925839fb2b3246aa0f0111b4566246e12f3)
(br 103
(k 4 6 0x44c7d43423673929da0c27f1cd3331)
(k 6 9 0x15b2f849fa971fa84a1a851323cd5f150ce3795e354fa1cc4fa1663470fd76a4a848f1424789a315404a0a03253e86abc45cc1c308f13553e99988914c5013b483c261a7f))))
(br 67
(k 6 10 0x81a1e43d0940533251253c51e496aa152990ed9c93e8598843dda8586c6c294852e682203154ca1292c1c8c87121e8998a1a5c94b4ed2380bf4869e249602d5)
(br 53
(k 6 9 0x78c648e9e64252564cc479b443ce12b917241cf9958f94963a246d5496022132541c92c6d924549ba370979cf4455da1f50a2949d244859287d4246493b25838c94c9153c5ab13)
(k 6 10 0x76d54ad3c4d111556d046a925354fb4f1aa3c60f230859a91b8a87d47d3121e64a3e4a6aa2442a4a246913c55a555ab0d))))))
(br 92
(br 106
(k 5 7 0x1010e98388d80821e771b86858bcc8fa477d59c43cedfaa7)
(br 126
(k 6 10 0x67d1442c753529e812c4a284bab66a21c4ee3ae942a341e2e98ea1e7995aa50cf428955889a8d64d5d24a9cc9da5c67a0e8546887cd479a1f114754b09)
(k 6 8 0x25f1f1118fc4ca308d53a12e923628e1207335946d188883a1ea72369dc25d2a50854683ca34b1568e941c19f3558ab6130d)))
(br 100
(br 86
(br 88
(k 5 7 0x10778c94ed0a5123ae9d5fefd20e4b99f092364b9098399f0d)
(k 6 10 0x444528eaf112e2a59f0d23e40441e4af1a488093f1f9a847682fd4243567a4250392c44475aa92bc4b235491c0492875a2c443aa4af133e1a7921a84a0247d25435e295))
(k 6 8 0x3b44788d7e899494fd7690748c8387d80a1a791e283c4daaaf12e7687c9f43a9c5fa20f2515d3ec4490a06ed10325e32fd11b9192e2373183c35aab1))
(br 99
(br 86
(br 103
(k 4 6 0x518993b5d31d0889d64b131354462709)
(br 82
(k 5 7 0x47525254a344c4bd13338bf4f2229d83da226715d3323)
(k 6 9 0x1d27d2069dbb447c574b91d22c74b444a94674bb6464243dc3476a12e92562a8d086c7d2a899093b5d2ab1fe29ee98a81ee4a792543c5158eba64699)))
(k 6 10 0xed14b1114a5092afd2264aa647e93a275dae908ec0dda40532d51d24a93a3b5320758a9f4ed2023a62a996aabc888236a33e8a368a963a869aa3446ac64889ab0d13b8eba5daa9))
(k 6 8 0x3c60ed51e66a95b150d58c923294950974a93b454fad598bf46a9154e48aa72ad89c348688dba4fd52894d3c8da7c9491b9ac355b09))))))
(br 85
(br 92
(br 90
(br 142
(k 4 6 0x1112b4f324c6794a446268f11ea3)
(k 6 9 0xa51d309060ba4f39a91727b0f485ab0108088962a3489ab66a21ed59e851c0421ca65184f479d41b51ead96c447495a12780cd5aa2275b33c44a07012261b67e67ab6230d))
(br 104
(k 5 6 0x2269711e7989723ca388a9411d84a3e3612f35405e6bd)
(br 83
(br 106
(k 5 6 0x8d90c042766d87889a26370d0852446d5891746d0efd)
(k 6 10 0x3a4889e62147f1e47374a948891146e6b0d1634ec879a8e926ab156929475110e643cd467a044ed62439b50a3a48752bf421622748a57e8fd608a5305e6c5))
(k 6 8 0x74a7afd4347ea02a30c526ad5809457ebcc276a5c04fdb785694f6ac349dbf59e531d24844bba54a19ee98690f4749aa62f35e89a91d9ba7b1b0b13a4a73b15a142f38d8f34062e8fd2dfb09))))
(br 82
(br 86
(k 6 9 0x47c1ee133b126276534791628c4251d455a2e93fd8c31cf6213133a4fe450519d46d478a322a68ba4ff37)
(br 98
(k 6 10 0x4444d5254f6227c9fb2b095c8481c4e227e9d31d2364ec8b21ca621d1f0f23a474b193543cc62a4c5fa45df228a4563ae913f52e6293a1e22f3)
(br 80
(k 5 7 0xfd3547ea3af30f38a884a4490c3c3f91f2b7692b3a5fac1)
(k 6 8 0x3f4ed0eab51aa798593cdd23544f61e79ba582a7132519d22f5e63a48a90f76b054e10374cdc79a1e8747b44799aa47c439e7317e88f4949291f43e62fd21268bcd7a95))))
(br 87
(br 98
(k 6 8 0x53115a092b3cdf244e228923a7c8499c4f97988929c5c88a2a4451d7c9d2405113e5e6b5236889d2d1)
(k 6 11 0x4540e929a1c97ad827a95c54f979ad5264ac6a8fd356570135a54849326aa84768e911d8a91d7ca3d6a1158da3d7ad1))
(br 72
(br 94
(k 6 8 0x3551b1093d92f1f22e46dda84d7cf105f4b8fe226ed47ab4304752b68a1828f2b66a4a901263093e64ad1)
(k 6 11 0x952b40cf8e88986b55421d2ed21a435dad54a87f0a6ad9ec84b3c3b4be9756b1c284a72b5fa212e90e994832d561298853df31392a8449626d11fe849294d52589ab5da1da7ea85aac1))
(br 67
(k 6 9 0x11ed10c588a369f223011423cd2a28450bb58244487c6c68b0487ba424f159e847d2d5b96bcd6a21ed15ec24509a26283b5823b5d2434ed6acec53d3e1f13)
(k 6 10 0x953048d9d21033d798c13a5a246cf34aad43f4f34aaf4315fa4ec80d2d8218b1d27e36344a5a26c5115589111418fc5458a230d406964351516b2d89ab4d2ff))))))
(br 69
(br 82
(br 98
(k 6 9 0x20e87a1c3c657171fa31e221aa63a1e2af31d24c8749ab154ce2e4548acf487a2ae979c743a61e3a60627b177ecec305073a511a28ad7891122a81d1490a2ad51d26a95af15398f13)
(br 90
(k 6 12 0x18247a0e445e74592879c55aa3551243c4793a6abcdd2a7109928959e76d8a92b768d541cf30d590b3e3aa11372769d929454dcff8a8a38e896c2451c75e6d1)
(br 96
(br 138
(k 5 7 0x40c67cac6a98ef30f39796321e665ae6f090c79090f1313e11e4fcdd5aff)
(k 6 9 0x9dc24d514268931819fe3a4a12268bab612ed0e635662354a29f6325149da3dd21ff2345d0f1e621d17a0c652a31c8cbfd5a45ca2a6e63c943090e64c6542fd))
(k 6 9 0x4abf44a942d50a16a84794258c247fa271123a44e22f156b24465fa0f38cbf5426891143cff1259da664cd2e8ac24424f164c4d5ac7))))
(br 127
(k 6 9 0x10d44d1a4c83acbd1364ab48688cb558e2326ab25426890d0fd436468a9f55ab1048b5448a5546113648fd455627d56b045691522b2310f1310e3eccd46b5)
(br 132
(k 6 7 0x2542154e50bb44a9da2849586ac42c58e24ac164922ad1a24791540e6e474c9868d1284509a33720f0d4384fd2c538f367cece6b5)
(k 6 13 0x879e2ad0a974b146283560ea7878a764853b1486ad429d824544350241c9656a9d6ad515a304d523d4ec915a43460a0ed553ac4435622c486b255ac73e841d8a60a9c78b1d2313))))
(br 61
(br 92
(br 104
(k 5 5 0x9728de6a51e64760e46d07579092468ec0546bd)
(br 132
(k 5 7 0x40874abd1afd0933a91d183354451aad1e64f4e928d218ea94276ad4b907578491d546bd)
(br 62
(k 6 11 0x12f86af448e1a4ee324ee42d519e3567620f133a4bd3555e49889d6d471d1015e9012728cbf5aa1d251bf435546355d3018eccc3a98a52821e0e51c057a47443c4421d5e51c05ab41)
(k 6 9 0x294d50a380af4808cf498cf12780af4809e6492027eced2e51828e02bd0ad4f602d504b946d580c742852e51bf4c333))))
(br 87
(br 98
(br 104
(k 4 5 0x1f31b3a489c4494a3a12d78c4d7b07)
(br 62
(k 6 8 0x3f43f49dc6e7aff1d30124b1127a484e98e94b21cbd3ce8b072827f9d225a8ad0525788754962241d250f19ec45f313)
(k 6 9 0x45483be43fe2a8ec048695a4351d5090d444e944d07489075283c53e8914b3c6464e4f152e0e910f3a58f1486369da94a725)))
(br 94
(k 5 8 0x4248f1db0d28c78925424ed86c4c23e4a226f942636495152729488fa3a47454760ed1)
(k 6 8 0xd50ff7692552b4486946264d574ab4769074650d6a8ed21a83b56423b4d58988f21249509a5c3488a12495e22135b86c4d5ac9)))
(br 94
(br 81
(k 6 8 0x21a2972580c9ca78c793c243e50d3c523130c74351b84886c964e43626ad0f98e91b8490907d8ebe626d1)
(k 6 9 0x2b64ea522641cf33f44760e7eb146091d839e6d15284369f092972714a436133b0869f5e31356a5c46cd1439014354b11e8d9e2a521a47d5b8dc252a9f))
(br 86
(k 6 9 0x264c53043a9093b676c90e91daa0a8d8e28dfe132c51fe789114e61ac91fea3899f46786aced8a25ca363a446098e18250c243ca27110ea4cbc592a5)
(br 96
(k 6 13 0x7fbf47f9a2ed2261f44e5013e922a17fb54083848fa872644f612f33543cef24f50efd4a8fd3b47e9da9f508a7881cecf39ea7d8a13e79c443ea5b151217fbb5a2a5)
(k 6 9 0x6aa1a3fdda9523a76b443fd26434a520e88a02ff27241d931322674c752e0ff8aa1a88a1c8eba53ec5))))))
(br 53
(br 87
(br 149
(k 6 9 0x99132e9246284992f62ad5064b54bd318a51265ab540e2d178af68a16a50c563b071265e849b14b50c6bd478bd4cbe445cf1a29290b925563179e87d0fab12648ea95d2fd)
(br 141
(br 100
(k 5 7 0x1073e4a514b1913d36c34769aaa111244d1d83878a74892967ac5)
(k 6 8 0xd117a8698486c9c2958a5ea1af11da6a8a0c1cf95a8f93558a41cf911e895ece4126596285ca4cbd294999e8c52d45191ebd1d2a5265a31d))
(br 165
(k 6 8 0x10d44448d1196c1c6a9074357a4347cc4c68bfc8898a5ec1ceb392221331548d076a925246d51ff075ec0448daa3544867a9291196b160ec9)
(k 6 8 0x404ff03fd7b018ac1c4ca726491d1f293ce4c931c4c17267265fa49c3f6a9113f45ece5464cc4bcb4f116a62ce60f23))))
(br 83
(br 92
(k 5 9 0x1014ac3cd2b475265889319e856a88e8877ebcd4a491aa3561a354a514a877e88d2963aa1)
(br 137
(k 5 8 0x354830d52754a1aaa55ac7440cd56090d62a447896a3e5072d51e4c89d0faed6090d3c5aac9)
(br 132
(k 6 8 0x3cc768929f4a57eb2452c64c6dfa325dac12024bc92d2c9ec6de61314953d39c6c8689592d2d92b5)
(k 6 9 0x10346d2287236789aa90cac6a87d11b43bf4236877eb558206d8da1d8af30f94458a6ab247486ac5c9913af3528f3242a13456b1d))))
(br 81
(br 92
(k 5 7 0x49b54475e6a50454b94abd08124daaa110d4057a21ad5449824754a75)
(br 82
(k 5 6 0x7ec25e629e93bcd7a950bd8e884af45ac75e6d1)
(k 6 9 0x7c99e688ed44c80bfd82102f344c68c756a18e40bcc7fc048484b106f17cb457a7d04abfc68bb47ea2280b55821dc80a1a92d3c78c647fc1c928f12269d7cb457a91)))
(br 75
(br 92
(k 6 9 0x5e9ab39084b3cbd529431d17a6ac045e9a28094f143177ecac475095e9aa4651d0b1a2a971714b97c25faf3)
(k 6 10 0x296919921a2769d49933e56254d1798f3256fd12b8aa3227ac984b04475fac51828390979b457aa51da6a8fd3b54a19cc94acf314a7fb552a3b5a2b1))
(k 6 8 0x2843f6568e992424d179a9484a2a3ccd17c868bcd4a2128ea856a1fa3f5e6a51aa15b84c754a355115ab3d7293)))))
(br 45
(br 149
(br 87
(k 6 9 0x1117998a93095315e723222749fa891a2568f34a899254933e8b5226bd4788d24c9911b3554579ad5d2354bd43d8b151a217af33f52a22a5ea551e11a5e9268f1154abcd8af9)
(k 5 10 0x78ab419eaf932f98d9e26aa9c3a4b14f86a98b1353a4416acf4987ea34d52c54eb9))
(br 141
(br 173
(br 87
(k 5 9 0x17c0fa62a1a939f9b424cbe0fad13ac544c9094f90e21f09499e68918a3151228cb144da2f9)
(k 6 11 0x44d5a498b52b43a82d63ad17cc4d46539f42c53e0bd68be54653a445a89f4a8a92d58a3e50f1825a9930953a1c8485aa12cf4990d5183f4d543c3d4eb9))
(br 137
(k 5 7 0x3e66b490a797dac5790d3e4acdbd4f3b067ab5461db0f4746099ead0f144b254f5f)
(br 41
(k 6 9 0x29c21ab1102e99d93f4f42e646e9aa9374cc21d4e43486c253f3bacdbc8b8f9548b927c872bc62bfe9213e53a4453ae4848fd435728722a7cabeb215e7f15f33276a733eab6b)
(k 6 7 0x8c9a256abc8e9a22c4e91d33b56a9c67a3a33d5aa31262aab156424d7257ba6de172b114e49c8457ba6be3b))))
(br 83
(k 6 9 0x33cc12e467c34948e9868749fa8d5c90d10efd6a94c7e8951dae984a06172fd354c1182e98786a9933133c64be476b06268f1722e509568b98e91308f5a8c14ac25932f)
(br 87
(k 6 8 0x1e6830ad12ad53f4a6405e72321a23c999286294c8f7e8993b5d2425e6890fa4790d12ac57e89ea4abd315e6f9)
(k 5 12 0x769a2a92265cab410f3fd1ebd6883551213329bf4f37caf4b5047af612c14a874a44ff6295a9f)))))
(br 37
(br 157
(br 83
(br 57
(k 6 7 0xe9314c11095ab3c7e8ed60b243ce0226267c6e1a21dfad508eba61e3ccc11e6305da8eba61218a953a487325faa5)
(k 6 11 0x3e47cb142549162972fd10d2e56ae9112ad13f4c4da2e512d510e488fd409aa5cb04315825685cc34fd6aa5c869d22c5fa29582404fd6a8fd0b17eb55e683))
(br 87
(k 5 8 0x21295284c50958694212a5362bf446e1a2470d4aab44fc14d2b2380a1ad51063f54ae9)
(br 79
(k 5 8 0xe920286b551d060a557a5a95b0910946d826a90974874a3ec1284ad10e74b15faa5)
(k 6 9 0x13184af45c962fd162528fd202869847d14d72d50d53f5623e476c24fd52b04808b984a1a17309436c629592ad))))
(br 149
(br 87
(k 6 8 0x35468972b120e2f5f27ea54475e65691d6a8717ea84838fd1e6f99e8d5908bd2024f5f2f3202d53f52ac50d55c814d4b25629a21cc7f22a83a4d6ae9)
(br 92
(k 6 8 0x2840e658bf542a70e94458a4447999f016a878cbc7984bc05ab211073eba63a184799f458a9dfa93)
(k 6 10 0x789aaa715a2b5623a4ad2c52612abd2c53e18a43dab1353a4445cbd3982f60e79a0d2e1e6d53c43062e17495799cd4e14f1b3c4c71d46295a2d5d31715a83b3c398a78d8a72d5aa63bcd26a5)))
(br 73
(br 29
(k 5 8 0x18e539421758a56a94448e91c58a112e956abc5291d838ad67a62b9)
(k 6 9 0x10d3f4af21aa94547ca1b2713d5c8c52b4d157c74938b52b62b0914674862be5153f5e63547164841ca55cba63a28cb1282a4ba55b8b))
(br 81
(k 6 11 0x2247d0952348944e668f8956799c47ccf4a8a519f0944d5a18291539726f08eaf62617a9526e89ab54a52d3922e7994b4de128ec54bd578755c9fc1d5723549e9aa7ebcd4e87)
(br 83
(k 6 9 0xff13076c258222b095aa1cb91d24a8b55150eaf22621ad51aa64c96963f4c52b48eb54c2354ad78a444f91d3cc306bea5c854a2e5314250e21298a1c84a559273)
(k 6 9 0x952843a512509cc2b5222b54252d151f239a2b454a9fc33e4e8e8509cc7618a56d5c98a134b47d3333ca69f))))))
(br 149
(br 87
(k 6 11 0x734ec143213a4e6f31325a8a13143e515478ad3152f132e88d2646aa84c53c85aa3499748b91faa15898c2d51e41cf362883b549923a5cbce42344b958887c551b22af341dd293)
(br 92
(k 6 8 0x528fd5e88d354bd1fab131a5c354fd9d8a539a9c4049ec44e9629111d290c05aa4bc405ab2120ee98e8294a13a62e7353dfa93)
(k 6 8 0xc925c18ae94b8c518ae94f83f676c12761e5e6c5538b13a42c4e97ecec7ea2a515212c54ef3418509cc5f25e284c5909d31d24274c9d26a5)))
(br 81
(k 6 11 0x2d4444ea5e9264459ead11e56a941d51786a12b91f288a3a4455a20e755cc4c2d4a523c5e860d2460d54ea7d2855a25a41e3a755cbfc50a0e27cf34481f63ad12b54a06324e3a4fb45f2af)
(br 73
(k 6 9 0x13d3a4c53993d16ae993a940eacf3990d4f4e993ae490962ff0f36295718af94fe422e562212a51e656c548ec1dd2af)
(k 6 9 0xb929c5897a5a85a942569e5fe9f15a2b53a2727d285321a2f94f87cb248aba51eaf142628a13c8c1315d241ca557862a642748ea7b2179a94748b584a7c4c440cf4ba294c53cb254e73)))))))))))
(br 85
(br 137
(br 141
(br 86
(br 67
(br 96
(k 5 7 0x8b8aa9c7cc944551309125455f2b524a22c5b9a8aeed)
(k 6 8 0x84cd5413b5111113c4ba31ca31fd12a5052a8c7f5e91f0538fd058f1521a7687da83154949aa230d638f14445a91642a4a24ca58ad058af9))
(k 6 10 0x1dca30be8b0f13e50d3b4be10467ac5367f0c77c99e33d22434c11da84a1acf5c96c29c9b244b610d67a6d8e1dd464587ca223b5825ea4453ae467a6cfe711824947cb4493bb430516a7489369d))
(br 142
(br 171
(k 6 9 0x8698ea112152b147696a28c7f52ae48687f5aa6c5191629ca49fd724c5415e85aabc5a9fc52a2d8a4954163a24529498a8a0a929ea945297b1507f5291557b151228d6ad1)
(k 6 9 0x1f23e6ee556df43272346de87d6c29d424d99e2d4a75e867ad57214aa0cac2d95e50516896285298a5d0a3528e95e98a8916e51ad5a35f))
(br 121
(k 5 9 0x296adcd57b091a214a9d15b449a32d4f58b1108926aa2a758a5ebe4609aa4d49ed058a4d57b15)
(br 135
(k 5 8 0x853066abd1aa92bc44f582ed0d54d6630d1da4d45ace61af9)
(br 72
(k 6 7 0x4b43c64a445f6d50892564a2bc7f68af45149e459573f8a7284b90715ed96aaed0895c89526c6aa258e1f29b2257b0d)
(k 6 8 0x355151115a98b2d27426c895a89b68af4889352643fad63f0d1aa8a8d54e9254557a968b976888a94ababeed25a57ddaff0ed49be4b32b))))))
(br 129
(br 96
(br 118
(k 6 11 0x13d4952953c3cad12b20da24543dc85255095a2b52e5196aa5262949318a853adee99a86785b53d3ca0a264a910aa9d4ad9389eaab2b0db3188a52b9)
(k 6 7 0x53c458b353549e895c453a10ed114aa75e95b2514a1aaa13151a224a0b457a4a44798a74cd55b15))
(br 132
(k 5 8 0x2f4ed294cf4543a57a831da5ea4452a2a4459ead)
(br 78
(k 3 4 0x12547535122cf)
(br 69
(k 4 5 0x3a54a4551d5ab4492a3a3a4d52de42c5)
(br 186
(k 6 9 0x8a90d989d4354bd172ed3acac2964a282bd434ed748a56ac3c5a863a24a152867c44d55cc743562a3559ead)
(k 6 9 0x3148e88728cc7928ed90a948e9da51e1a4ad0f28623ca3abc756b311aa434ad26b1d88b3c959d22442d4914796dab15))))))
(br 165
(br 121
(br 138
(k 6 8 0x8b50b0422c19516c150b542bd2a44af41d28b6397a284e960ab43f98e2b5161fc85a2d4a284c15055ec5)
(k 6 10 0x1214b43056a0c71fc8b52cb58b11060cb56a344c110b569a274cb52513544cc57b0917a0fea52bd8af9))
(br 86
(br 132
(k 5 8 0x21a3b23c4b53544a1a4445ab06aa970e95e9354b5470a3cd56b556099ea324e94a1a9aa4b0f)
(k 6 9 0x2746793a2d582f9135286ed435f30f14a23f0d14b257cbc43f946749aa18b39244a5458acce49ca44a542cff60c541419cbfe2a1ff15295e242d5b33e2245d111e231cbd48c561b2d))
(br 135
(k 6 10 0x2530d3b45e8bd22c6297a76abe2a52c944a61a345dae90f99aa4a2845eb462a2849aae5dac10a7314a12262a5288b2be1ad5)
(br 72
(k 6 10 0x3a478a2ad504dbe64a848a368af415e45adc2bca350912c18a874bfe5a262e903aae4a7a85835584bb45c89b2558e354b924a9b2257b0d)
(k 6 10 0x3a5110b7578a131582f91da788a0c94d53a62a454bd3b6124c498b561a0c560be656304d516b15274bd24a5a9d2629732d18a5c93a458f957c367275)))))
(br 81
(br 147
(k 6 10 0xbd1a2a51823055e4a884af4ed434c15c9d43b525849f22e61a910d15a9aa424f95ebcc7c99e4446892315294cf968f933d3a24a5abe58228692d24608fe67a0e12ad)
(br 171
(br 92
(k 4 5 0x8ea1b2112976c2456871ad829ab6172d)
(k 6 9 0xad1211e72d4e5827c86aa849523ad18aabc6895e4ea1215ac734468af4569aac18a856b1cbd2b685b065a9102830b92af52a0969ad8f1d23a8aa0da24b55aa5))
(k 5 7 0x4953923b210ad6095f150cf2969e798fb56852ab5a32d)))
(br 69
(br 135
(k 6 8 0x15a912943a56ad10f930715a79152968e3cca149b1c4b8d529ef38a9f23a4d53cd0e3e492bc54ac51f2928e9969aa3a5da2b54f4ae2ac1)
(k 6 8 0x14a5ab445096a6a89176b044461a8a9f2455e6c508eb14ad0a556d1ca62122b62b47798a521b0914b2d14a2958a3a4f34a85054b0b56c56aec7))
(br 135
(k 6 10 0x354455a2494e94dab44b4a1c255a29daa4752d2133174857c549ac243fb45e6bd2727992d4c5d26aae45389aab5a25c95ec502248f84cb57a26af9629aa2b4f38a842d0d253a5dac1)
(k 6 10 0x17a9694c3153268c7496a12ad0f9929a284bcc1a25c98b11354ea344b9488488cf88cb448a744ebe47ca2233e4b095690945462be5e727)))))))
(br 121
(br 142
(br 116
(k 6 10 0x26c2057a62abc5c97a62cc407f8da6caf5e98a89068c3c42e7f095e85cc3daa9712b2b58e53d2b2031762c545784ca1268c2e7e0d188b14bd8d94f1aa25da33f0e7432229089768cf61ea5)
(br 81
(k 5 8 0x18ead07caf52227f0b40c358e71b09d9291f7cc9d4ad11fa8496a2d45ba95a2b9)
(k 6 11 0x1a25ca132713b0322214ad184c6c27eb5688a52b4d15e90943c80a7e98c0d722bcf9629e413295a958e25c1cc4fe1653a2c975b8a4a865d63a95a23557321)))
(br 132
(br 94
(br 116
(k 5 8 0xe737039d2d2e57c5ca09a26089b1cceb1b0af8b87387cb4449010fe39b454b25)
(k 6 11 0x5051949d3115a2566315093a8da228d5a14b35a631724e87d1ca394b0b4acb48dab2282b90a38ba4f01039a5e2e8da4ed11a22561f31a58a1a630f9ecd49fa6243cacc9e8e52e1725))
(k 6 10 0x7c90e52b1c1b49d529f20e6939274bb465ab503fa943a4a11667e93a1d5a2541f6509d33f53d0ead63c542255a0d7594a821d4ab90a5a5a8443ab582fd))
(br 92
(k 6 9 0x93c042d4af0735396b3d88b149893f2bd030e647d6a4f62f2780b54818399e61e26a738d8a34651128a94a6b1b7d857a5c9aa7aa50a5a5c7321ca3a2b062efd)
(br 147
(br 82
(k 6 8 0x6b284ad1fa56b0420d4645d2abd096a3d6a13b253e57ad10793f911359151116395e952222b62a87ac8812bcc13f42967f8bbe67ac5)
(k 6 8 0x11508f8a9f2bd1aaa11257ca028888bbe44392b1512d4ac46b21022f4d5a0c541836b2062ef99eb143e515568d122aad609171f3252b230c051922e565f6ad1257cb457a91))
(br 152
(br 82
(br 94
(k 5 6 0x4645192b1511b9bcd48d93d3a61f1722a4d5d30b)
(k 6 9 0x1aa7e8fd509a2c106b7e84b533150d6fd4a9a2c7043c561642c889fc27ad1889ce360e6950e73d1fa7ca22873a61e035d2e5b113f443c558e0c18a9d3351fa9ec4606c5))
(k 4 5 0x3a61e818952c492ba636bd))
(k 6 7 0x216e95ea6c4954a3e442e4b155ea5438911456163e4a5a569ec562e27b15282fd12af90959ec4636c5))))))
(br 129
(br 92
(br 96
(k 6 8 0x4051129c88cf480a7ad5135529f6fd2624f5278492708736cc62228c872568795b351d2519d44ad2287b5652ed)
(br 132
(k 5 6 0x15b1b3a48d9d30d24e33c6d8dbb48d96e888a551a431d)
(br 141
(k 6 9 0x1a33d3f47dc344351210f5536bb451c74222b5628fb3457a2d4d18e8fd475db31111569314f5218ea945690d3f5f6688889ab0d13b9ec756a4c494a62954f5dacf)
(br 159
(k 6 11 0xa71dc6aa1c3b4fb7e876c450d4755a3edaa749fc8ea1a4a51d768c53ecd110eed888fb3b5fa2528ebb5aa1db29749ec3b61a1224bbb5d2b70ed94a320a52cb463aa3)
(k 6 9 0x484889fa2f4fd3b5d33122290b3c93a323b6528e901445191ab2127a90c754a3b51117a76ba48e97a7d9dafd9890d4744756a76c4476bf44ae227d91176b559e79)))))
(br 82
(br 142
(k 6 8 0xb72364064a56af4d123688b1446c92c9da2a308db1d1207363add4228ca1adda214e45a22b72228da644cb558b21)
(br 144
(k 6 9 0x10f4049b2566096e51b4460c54d51163a511539a2354c1ae93a1d3354467ac50a1b054230662262b7305d212a68b1c98942165d2b70539cd42c195a1eed)
(br 146
(k 6 10 0x14f4645e959505dad1146286e92dca339a0c8ca4e44612ad1414467a4a9d32b28650511438bd8583453d43b0462a764f0f26a5e89d3053f9d8c12753d9387f42c5ea175914b5ecd61301)
(br 138
(k 6 9 0x3a456c6c74a37374ac4aeb2224951da43e7ad1316222849531462a25fa0ea39bb44594e68b0444535459a2c5748d14ae3731)
(k 6 8 0x4f498bf47ea132714195853d255a3b4ad84c6c95a4e4f44a8c74498afd1d24ad2a20da2ed98c448d8fb29dd23edaa17a63bedfb19)))))
(br 132
(br 94
(k 6 9 0xad0894fa3a56c6c286ad9a8ad8a8ad9eb0408f28e9735566028ec944f5124d55a0839887360cd632224c14fe4ae9)
(k 6 8 0x2228ead44e9da26f1556b1c5a95acf1354a5255689aa2a21eaaa123651e42e911b2534343ab5dac1))
(br 127
(br 96
(k 5 7 0x3a44d5294dd5b150c52b49153bf4908d12b4aa237439892945522ed)
(k 6 9 0x45490a2aed15a8ead48a9a20958dcc5dac711d1a31916f0d3a67e14efd232e91db1b98851cfcfd2631b8aaf446e2a4ad1d13e8ec6e624d51d13268ca44e93f4ac449493188ba4d2c5))
(k 6 10 0x222957689d434a16a90d3b5253457a3458225ccf11ead588c72b45e98ed18ea445e868ad4c73c88e888c756eb51fa2369976b1c3b5fa4fdd25b8b13a42464b590b136bb4b78daf6629b)))))
(br 141
(br 81
(br 86
(k 6 10 0x2f50e0cf9ad8cc233d0a11e3fd8c31cbda4a1e2b090c7529113c5731d1fa5048a9592c6b7358482991e91295f2295e223c47a94b98ec9c438ee294f95e884d2582ff)
(br 142
(k 5 8 0x18ea110d448b752ae43e57a2bd0915ef95a88f1644f5559389ba7a8f8ac242cc2d4ad1)
(k 6 8 0x3fc5aa1a5e8c176ae40ff7caf52a2f4af6890d2f460bb5729f1821ec8b232bd4a8fd354424af60bb542354bd11260bb57224a23df2bd1277cbb5a291)))
(br 73
(br 86
(k 4 5 0x10e8b1fe5c8cf749627f)
(br 142
(k 6 8 0xcf16ad116a529aab91fec511250898ad4a5688d55c93129442932f962c844d89b4482347576b3c3fa957215e89454548ff68a958ae9)
(k 6 8 0xb91d2af3e43a58a1b5daff1fe3fe561fec7314869dab9749d4548e6639362d57284c3c5c9621098a912c70fd67ae5d291)))
(br 57
(br 161
(br 96
(k 6 10 0x2e4a13145c942910ed508fd5c98a344f9256ed0a55098a45ced5cbf4f34b212345db211fa84cf4769f67f8bd3b61217a5798a9f26a52a45fae9)
(br 103
(k 5 6 0x1aa8e888b561a1f653a45fa43448bf48eba5dab9)
(br 124
(k 4 4 0x1a22152abd11d529fec5)
(k 6 10 0x2d422453cad3d6aae421c4fcf4e95c874a254e1dca714e7b4aaf429d72475fec51093f51d3a4955e8425fa76a7b0f27a29dd31d5c9113f50f1d31d6284748d90adc9917a768c58eba5a2a5))))
(br 169
(br 116
(k 5 6 0x11521ea51aa76b3c929da7d89f245fa2f4ed24612c1)
(k 6 9 0x14ab914ac50fd5c94262b048689b4f8a5878fd3e47ecc656790d536a2a2f4c57c94a67a547c915172cf0c543b053e344c12f46aae45c982870cf6aa552359084c54cf212c14fa1f3d))
(br 116
(k 6 9 0xb93144266a76af462c54475724c4769fb2b212539a31d5e8a0cac68c758aa511d7e9174254a3edaa1231d76b3c1fec5212fd9a848bf54a5e9dac1)
(br 74
(k 4 6 0xbd1f25e99e8518a991725299ed5)
(br 67
(k 5 6 0x1aa52ae45a8d5a09f6c50ed3f5723b54229c7ed058ac1)
(k 6 11 0x2950d16a52b4476a3a60a846aae452b148e8d1769aa8690d4758a22ad10ed2f5a25ccc4769aaa1256c518a5cc369614b0f21a62c743054e688d55ca7e7a79))))))
(br 49
(br 169
(k 5 7 0x2154b4544a963270e963a6c58ae4345450d1aac262a3a474c258208f68ac4868d147a55f2af)
(k 6 9 0x13d0bd2d494a6a8eb14fee912a538c13a4b13f8d1162424ff74ab58e9115a9e8fd3b4d5589093fc7fa1b3923a853c5d2304c535642b90a13d85e9db093f582af))
(k 6 10 0x2446090a6883050f354454e1836f76ae44a87691d90a248795a95528ad3a47fa552221a91314425274890aad43b1c0a5629ec8f2b8912545e98a89132314bd3f4ed448ed48b048ea94d6af)))))
(br 125
(br 81
(br 147
(k 5 8 0x1aa7e95a2bca1344d6c70a52be4a6895abd1aab91da6897220d5ac1)
(k 6 10 0x85cb52145484909213371093bd1e162c7093fe3ec718e455a2106d1216ad244455a25ea1e122b474af4c17f8bd0ed60a84d1578569247f9fc3d87615a3ac2ca6870b59cabd733f))
(br 99
(k 6 10 0x2a621a76c44d50cf4c48f9cd2afd212e9b194c7b0e996a4e106ed90815f117ea12953a452a1a76c84e743)
(k 6 10 0x121a194c8b08a98afd11918b1196a428aba496a2a3b51590b06c6af1262bc162c1419fec6354c11ec86a1218b0d17a60c267a90d0ce727)))
(br 81
(br 92
(k 6 9 0x3a612bd2126a8808ea56c456b2d1aa5ac345296a3a6122d4a568c74988b52549122298a32754765aed)
(br 132
(k 6 8 0x11b1547447ca160bb48ea4a203254aaf42951196840697255e8638c258ce6a58e91d2f62ad11224954a33d0a1434465a8e94d2e26ee94962aad)
(k 6 11 0x929da5ea548a91541b444a915328d51aac12f632af1a25e98e17aad25a8a8889d2771063bade7e088d0e5a7363b454a2845e96a8a83c6866b23c8aa0d4ad157c74435153b55a5e88aab582ff)))
(br 73
(k 6 8 0x18a972dc315d26a8a54551e344b922ac51128aba56eaf17224274cc4a19d31d62c3c4a98a21a76a3b434c8536a8af26d6ec7)
(br 65
(k 6 9 0xc53042448aa95d2b70e905e9ce8731528d13145e98ae98e84c52574af4c184c3c6a83dcfdd2444d508eb467e8aba58a354a511ac50d13b50952a2ae95b8d51a2909d2c52f46892574bb582af)
(br 57
(br 161
(k 6 10 0x25ab9424628c525a90b454a11a76c8582af12a47447642c50ff8690196a5532485da4b42654b1d0a590bb5a225612c725a5c92d49612355251d23a4f31d2232d0e95ec26630f)
(k 6 10 0xbd929830918e4262243daa6094c87adc579094951587ba43b65612ac72e44392d4ab14c1354e929888cb42862a344a1768a16a9154b51d62c84485317684dcc63a4c52b8aba56f63))
(k 6 11 0x3049123a475dab91723a4ad528e95e890ae5aa2e61a0ad445727fad65a2e45e87962972e98e8569d2bd84a5c11d344ef6352a122b4b1255fe344ed3fc56c250ec7))))))))))
(br 81
(br 103
(br 137
(br 141
(br 86
(k 6 11 0x565630d232ed1da284b11da9b3361a19c930b150d66133524a2861276ca468c744968633515a490d474a9c9672212b116a9cb0458a6c539da68a445ab366af916a475f311)
(k 6 10 0xb10a7285dac11f2bd1aa24a5094eb16683e437d4e4a9b3457a0839f54268be56b390cdadabe2d53d224d1a5bcc29c9b3457a1f2889f4a115f3eb456b1d))
(br 77
(k 5 7 0x4244953996a12bd0d196a12ad10d969114be12c7)
(br 133
(k 5 9 0x848a13467222a96a548aa12a1345e64255b4b1d23045eba6724d50911e639ab1556a3b33)
(br 165
(k 6 8 0x143391d2449a241d39358d1304f691222335f28a8cd1a2b52f612f31da24a871d62224a7d22a3064a5aa3df2274589255ea3e12182873349d354f6ad)
(k 4 6 0x12712a5689d688ed1da8117a40dda9d355827b)))))
(br 133
(br 102
(k 6 10 0x74907196628c896d154f58de2bd262869e2b50d54756a3cc928818a9aa8358a84265254257a4c49cc6479a73252730d58a6c528a16a8592370d42562ad)
(br 142
(k 6 8 0x9b14a4dab4569a21e29ba2c88a4a8913750c968f52ad44d8911a29b9a8ad10647b4492a3696a6d4abd)
(br 132
(k 6 9 0xd1088cb5a2b508f222598a8a54452923699a973592ab446da2568f39689b4a64a4048da4ad111755d3752d1ead11e41901438e64dba66abd)
(k 5 10 0x68ac427ea7bcd2a689aac122ab511b9289522a78b466abd0d543562264d10f38dc957a9b))))
(br 141
(br 102
(br 86
(k 5 9 0x24486a841bd0a29327478fd3e49ac947e9234d61a7ca9c94a6b094392542536b1)
(k 6 10 0x1333b441ce23cd027889ebc54e4649f3cd2a1e725037cc51948bb5094daf483a322324664a9124a84bcd361498abcd42b108f234e224d1226b0d41cf93cd2a212f347542b5))
(br 142
(k 6 7 0xd126c508d1528929ed224e536ad14e4955a123254d832a4af968af45254249da227a236aad1398491e28aa228b4954ab5)
(br 132
(br 86
(k 6 10 0x9e94b4f6520ca47a466a26a8526e9ea5e9ac56c64b05897b592444566aa5a4c9c86a2a435da7c85d94850865286b2c10f286ac66a26b5588a1c4d61a9b)
(k 5 6 0x285dac12f49a9624d57a22ab526abd68a7c305fa3456a29cd126d7af3))
(k 6 8 0x3f5824dd635ea544f9e6d110d588495fa1bdf2913cd7a9b12a68925345e61fb4956876c0c5892a56bf424b49568bd68be52327))))
(br 121
(br 77
(k 5 6 0x13f48e2acd1fa8a92966c248a91d07d6ac567e115b1cbe12bd)
(k 6 9 0x5e9ac4969668a4e31d16a50a5adc74588639ed5a14e47a2ca2a6e6b5a83e9ec4bd27689ad7b0915a047ad51715818bd2d60e1298a96aa12b612cd))
(k 6 8 0xed4455a24a86ab57b091195e95acd19a1da5ad544957b012224464a49652ad84d2c66880a1b093351d5a9828b)))))
(br 99
(br 133
(br 86
(br 94
(k 6 10 0x1f4304f212cfa304ea8f0aaa4b153043e8f2a5ba99c4b9013c54a7703c94d094b9255282ec24ed60a1c26cea9287d4963a11e127b)
(br 67
(k 6 9 0x7fa129aa23153b486a4a4352e6083eca3394347f9662ab108cbfccd9f89ca227f9648b8ab54768d1222a09662a56541444d1968d12cf493ce4a11e5d2266aa5)
(k 6 11 0xff86a2ad53b484a2b4125b111115053629c743b44b8ce3dc45364556247486c55ab7115e3ec3ed338ac4cff1a31d4251a18222e2b133fd632908f2595e45626f3)))
(br 104
(k 5 8 0x9b27ef352c7426522294af2629ca6e3aed22a4a476a4a8aa65221124d942998e88ecfde6cd)
(br 77
(br 94
(k 5 7 0x4747db544050d4c90d4c5db3913123a80a94ca22a47647411328ecc484c04a325)
(k 6 8 0x11119a4c5dab711d88a94929da3b55e3b552d5202871394959a4348694339475ab291aa334a93d8b744833a4b1d4054a99))
(br 92
(k 5 7 0x84bcd0d1093a8758e889475e6cd101466667d96184af44889ca3a89584eaed)
(k 6 8 0x1112bcc1212928eebd0ea495195ea444c9aa3fd09213255ec04449478c9aa24b094657a4951566bcc4543eb04ff232af475aa23b1921c990898abcd9aa1)))))
(br 125
(br 143
(br 61
(k 5 9 0xd53e41aa7ecc536750ff6a9a2c1136bd1015eae4848f993820e2a753e5fead)
(br 49
(k 5 7 0xb907ec8d3625d72bd08d9c8879191149458ce5f24b912ad)
(br 25
(k 5 8 0x2f46697226d7a3fd5a512245cb045c892af60219c770ca33a1d5aa5)
(k 6 10 0x404ad04ca2476265363b8b9132a512d4d97280af4c11323f57b6339c8c2b4b64fc9fc55064052d19b1544456c947699a4ece4a2bf64687))))
(br 53
(k 6 9 0x8698c45511a7a1a7b0d13da0c6a84e982274c18998d633908aa4b41267355ec046a8d533562232952e45ccd57a4454af3)
(br 153
(br 138
(k 6 9 0xed1e6950c13e857ce44c9aa58bcd9aa10b16694ad11230dea59b866ac4bd3889aa46e927eafaab1b49428309b3a7e4a535a7bcc57ce50ead)
(k 6 11 0x127566027ca9444d093a879ae48cab4465e7012323d8b991ba66a25484ab64abd17a2b492a6af384896ab5f2cd0cd8ca02d50831359c9d292a4493ab632ed))
(k 6 9 0x9aa1c33636898ad948ad2e4899a98c2e49ab363689bcc6694221caf568fd1faa525a8d9fabd5cc8c468489dc83588fd0e637bcd4a03394646144c69b5e8455235ea6d3347))))
(br 141
(br 86
(br 143
(k 6 9 0x14a7c8c11623abe43aa951e4b0bd21276a362a12266ac44da35f2632823e64a3351584915304a0aaaf976a1c93a123e5fe7b)
(br 153
(k 5 7 0xed292aac548e8631ec8a8b166d25fe23b5789be41751a448f614289438f92959b09)
(k 6 10 0x1274744551d68c4c6691976bf4a288d8ec348e850d666a2c54126c714dc235125093586a1c3a8de1d4aca6aa1438be2a26b5511e43c54aaa959b09)))
(br 121
(k 6 11 0x9519a7eae44a51d505faa114a7c852c9466c24d62862a5044c59b09ad909999947e97a92a6617b1584c6466a262af138a84c5fa9919b09ad80ed9b0999866ae4a5ab71335a2426b093e59ad1)
(br 142
(k 6 9 0xaaab6753d8889d54ab90ea4c899ac8a1a4c336127fccebe0eab915ea1ada2498a6e868fd42450c36b69b13a1424491b0916e4cbe59a455032654ad1)
(br 72
(k 6 9 0x669a31524aed22a9305ea6ca18a8e94c435c65daff1da8ac24145255e942335a2f91f28483aae45ea6caf769330d)
(k 6 8 0x669aa2e53176866a862aff0d17697a22ad166be40ff8ab550d50886bb57219a86a645ec9486a3e98bb53675)))))
(br 121
(k 6 10 0x11311907c99b3356c548e99a8ac26b67b2227e842cce3a8488ec8e2a48d334259a0f966a2a9389a2c8aa3a143158486897266d2e0618288d2e4e2135b52e266b)
(br 129
(k 5 9 0x1d5725e9ac0bd8ab04354bd3b5833917b0135d2c48c895b97a52884af4d69b)
(br 77
(k 6 10 0xf13e91d4cb545e9aa45933150ad22a8b4692316e51cea43c55aa22b255e88ea8f23225330d28a90851d7b258a8d1132cd27486a4a4eaf672f921a4b9476689a97a52ab62b09)
(k 6 12 0x1f2ad1aa8e8f94347ca3a7d424ea0d560ce4d12728ed6e52254b95e9ac11d8aa85aa2561a090ca499509a315224a53e59a45533234a50f999a1d5a8b)))))))
(br 91
(br 121
(br 102
(k 6 9 0x631ad1f14540cca28af90a2898dcc44568a81c942f492a968a40e52e91338e91b475fa50442ca51d84ae48192585913129a2c6df246c42e6e99c7442ca612d1)
(br 94
(k 6 8 0x11b21642636d1216455094092d4953a4b51d217099b8a09f519344ab8cb318da6c4b9094cd4a14b1d23a8cc8c42cc5fab9)
(k 5 7 0x4545cbf44d839c2e6e26d7242c399ae360971ce5b090fa4d89b9b95b294f98dc756ad1)))
(br 133
(br 94
(br 104
(k 5 8 0x3c5093b43b662848ca42503251094c4814189ca052946cfb1522a13946cfb153d86520d4b1d)
(br 92
(k 5 5 0x4b442c748692d809f4968a58ec241ec83907989d522ed)
(k 6 11 0x76ce476a3b1b3544e5da19b39354fb1912220465a08513546598c949f93f4952d27f31a38813c45a8fa76933319ca3a26496c94ed48c344266294a4a8ea72e906596a4a495d301)))
(br 76
(k 5 9 0x8192894a4a817491d86b3496a3a76892a3aed0834754af103e8d7414a5021066b39c559ad1)
(br 148
(k 6 8 0x43522435623a50221aaa9d484c757249446c7448c55a2cd098c94b2455161226f2267d0de3ec75424cd72d5)
(br 92
(k 4 5 0x1be3acd266d51492630d3b9334b552ed)
(br 80
(k 5 8 0x24a90a024550d3b5fe0fa869da9b988869daff44c869db31b8898a7f4f26e9fa6e3ad5)
(k 6 9 0x3b43c49d458ed4748a2cc650d13f8ea82e9092c8eaa4fe022c66223b394b486903151d33f1624551d5acc6e2d5))))))
(br 141
(br 142
(br 104
(k 5 8 0x2626548b34449717cad4468912359b290aac559a52a648384da34454d67d7ca12bd)
(br 80
(k 4 5 0x27e3b9367b09baf941524ea89)
(k 6 9 0x89099868b526512cd21a1ec4b3eaf4524652d5128681d49944cc46a8ea4cc359a0b516af93ecc4b78f9adc357a9b1094a50a1bcea4a475294a09da434f2896a933504a0c257ab9)))
(br 156
(k 6 11 0x9b2bda2b51722e5a2ed1722629b224b92848cd7dfe86b5444d192270d21a7c96a929db314d87cabd1368883bb50d5caf44548aaf4ed4a60e8688914f0d129a291f8ab45f2cd)
(br 79
(k 4 5 0xaf1157cb35090ea52898bb5aa5057ab9)
(br 170
(k 6 8 0x35499af460bb41ddda6aa847697a41c8abe59ad103e9a2c17690d6a894c1c869a31521a68be59aa71234c50d6a891bf5071a2f91f30d6690d10c86c7d7a9b)
(k 6 9 0xa1a0bf4a09a250c542f6322f5a3450ed5c91568cb43e59a6a97a0ed265fa195f2cd28a8aaf45eb553731)))))
(br 129
(k 6 8 0xb93a853c4d7a44cff29e967b0938992953a2c354f24e9314561209d4fd222663acd13a475019faf54e9b)
(br 165
(br 72
(k 6 9 0x24b0919a5ec54d505ea5e3f2d1a2282cd3b5293554e8b0d58a8d592a1a19b151fe1d572ed4344b61ad5b88b90ee355369d9483b61ab93457a7b)
(k 5 6 0xf1445152530d0ed4357243498c245ea1a6ac553747))
(k 6 10 0x11d0b93a8d129d7a0bd78b4453c36b67b1aa434f9669a28b22a53866a2b0da391522294cb6b69b076a3a6a98c47454bb572754a44a4f168972bd3d894b34d525278b451733))))))
(br 102
(br 121
(br 116
(k 5 9 0x46d0b0adc6e6a46e3a89242a511b4a51a4c94a19450cd51d13729409ab1523a2065307)
(k 6 9 0x4fd032512992a546aab41ed0b8d840c2e526aa844da4e2833348df63ee2e089409434915a4a94244d0636fd09520ea19484ac549aa7b5b15a4a89550cfe3623a8941d730909b0b6fb4a95af9))
(br 133
(br 77
(k 6 7 0x14274a348ea044550d588ed4550d6a9d499139494204fad58a86b1fc678391d25b471da68ce4f6bd)
(k 6 9 0x44c7444a7cad0f64c9726889944907224b923292a2ad14f94f2835b26444ae4a18e9ac22ab1294ed6886aab4ea35495344ad948a5125918f183a2a3a52552b457a83))
(br 125
(k 6 11 0x7b0d174a94f91195e9fb232820ea939a9353d83a90268d043acd449c5e2a2c4999190d22ed17cce4688613454aad)
(br 141
(br 86
(k 4 5 0x1d41c526f90a7434f6d505134526a5)
(br 142
(k 6 8 0x46a9c1654e890653da0e44ae43a51a4c86b40a6c3d89b22453c1d1a4ca84a2881266aa515552c88f555f22f42256a9306547a9612d1)
(k 5 8 0x1ec9a9da894550d0d63ac1c555a2f922a5288abe4fa2257216c449ad2a9f)))
(k 6 9 0x204ffb5c542b697231392b62a15a8b0eda5a6e0e1366895b397c98c45a4c17275a389b4ce3a1a25c943291a24da644c94e5c9a2bd9c878a2a86b555a7b)))))
(br 94
(br 133
(br 146
(k 6 8 0xa29139c84d8d6eda5c1c345019991d8d880a54ad11ed184a94a290151e12c113611f47848aba6cd110256b54a3a3e2715)
(k 6 10 0x13907978ab448e6a96c048c9334b539899193c68a1a256b061220f013c43d94ad18e84d9ec8492d80b0478a96fa4918248d075c9093c48f5682d4ed9ca372316a76c1c8c95a4e4fb2d4ed86c553675))
(br 125
(k 6 8 0x3dab4b908acd5e620e462b4b93dccc20e4645492c8e0211b68973234f82750191a6cf66b0f648d292032560899c95f23cc438f6ad4062aa7)
(br 141
(br 124
(k 5 7 0xed3ea6caaa5429d1e1fc8aa72a7aaab44751e52d15476aad112229d5a26ca7919db0d)
(k 6 8 0x29c84b44424fd56b048a8ad344fe35a944a876c1d7226c8f569173b61a7524e8a915538fd436aa153a2c1e727992341ca53463b25))
(k 6 9 0x56c54f91823462a9191d52cc66b20e7c81c55a18ceb4b8aa6c4b5da8a875788b924b47849273c426e4b15868454fa68bc50d7c9ec478a72e4f61fa8a8d53ec8d36f3))))
(br 96
(br 106
(k 5 6 0x111455192327ec6c8d9278c92780bcc768b9a783ce8a8a9f6330b)
(br 118
(k 6 10 0x1151d4ad31a2c3fd5a7b040ba4b9345224f87c87f9a98c3fa947ca1ca19d29f56c6c4e4d62b4d117268a06462b4662b4f62e53efb1425c89f569a30b)
(br 126
(k 5 7 0x1e61e656d162a053569fc4f9326b93c6c234a53988b9e6a58a82b54b414a64efb)
(br 86
(k 5 8 0x85a3d1b52c947d87d88b94a5446d0b47cd47d91ef9468a0bec438ff1b1f6ff23d4b15)
(k 6 9 0x42c7da1646de69507da0c8f969013eb443e868a948d9117dcf43cd2a8d8a87988d2053e2167dc25329534488ae65ab5)))))
(br 92
(k 5 5 0x4fc4441d6b1d22e1edf683bb4405e68584da044d9ee46d5)
(k 6 8 0x10120e46e2a41c3ec553f1107d8aac4516222b45692d3ea7e362b626f923696a02a51f2858f93c447c2c44e2a839177cc6d261258d92585c5d4b1d))))))))
(br 77
(br 99
(br 137
(br 86
(br 134
(k 6 10 0x1924bd1a8b3ed0921e495114be5b231091f684ca51a1d4876a8f15e92f4e494d1d33150f14564a23ea3a3cb79c915979354bc46cee36f912f848565558fcee36cf)
(br 145
(k 5 9 0x21e21e2b4f0b3ab7398ea4a42e2a444e996adc5062b2f)
(br 156
(k 5 7 0x45c752d33c9a8f192be41f2992f4e21d48d14b9691699858a114f7d9a33514268bfd0f15)
(k 6 9 0x8710910f1597a4aa13ec4397a678878aba44465a23625e5b1111f92a5af15291146d0967935495f21a33525e2366a7114192c2c496829a94197a1e2a31))))
(br 94
(k 6 10 0x1253ed0d2120fe892be4a8f08aabe4a326369912d4353284840e626d214818518a99a911f2849864ab712d9892d48886abe2a78b54b0a824b6624b5e243e12e9)
(br 106
(k 5 7 0x1231b8a9f48aa163261a8b22a96a3625a8eba48dc3532a921a0eaa114786a662aaf)
(br 102
(br 91
(k 6 11 0x8a8e91230d454ea3a51546ca4929d23451a3ac7484a1ac90d19ca52f908b44a4a1d5a2a523a8a8fa455a24564a24725455d23251d1de1a99)
(k 5 8 0x4699252a4a8f0cf409092bd1ae92467c947505398a824c518aa1b1b3a55299))
(k 5 8 0x752128d5c8fb54897a36a94c91111b1d252f924ac91d56f0d16e23c9dadc3ca663aa5)))))
(br 129
(br 82
(br 102
(k 5 8 0xd122a9910a4cc6cd5044bb44aa666251e32fd2764c91b4c57b252325bd15a09e268a12ad)
(k 6 10 0x3b4fd202bd1da263237e909929019783fab636871fa1217d8fd989948d338ad848bd2b4c98da54769fa1331d08998bb5255b9250874f0fe21c8d5a79))
(br 138
(k 6 9 0xcd1326a8e9768ed0a299282d566aa466ab466a82808b798af4235222457a2f4ff474265223463acd5491d3355b1b13751d9a51d7a3a43fcbd5b09)
(br 152
(br 94
(k 5 9 0x3a4b703ecedb1bf59a7499c74c243a6ca768ed336171b)
(k 6 9 0x8da64236954cbf43a4fd1931b4cb34668a3bf5093451a1b44ac444eccd33bf48dba43aa4ddab9132494e976884a34c910939912ed21a247555950d3a90b92a659ab7))
(k 6 11 0x2dd09074bb4fd4351d1d23a51b4c874a65aacd548fd3b497c351d03e9f67b64932cd5690d3f4d1095889394d54974bb47d8ed74af5723f50d355253a44c9a292b356f23))))
(br 125
(br 145
(k 5 7 0xed0d55654f66c5490a5a3c95e7b12a3b6427488a9639bb3d9b1b)
(k 6 12 0x889017eae49cab41f2cd56c6c444d53f52a06723e2a84af419e2ad50af8aa12fd6685ec7dd23b4d50674a898c7d9afd23ee9b19cc3a48fb355211f84d8d5a22a45444b55528719a425d2bd338f683))
(br 145
(k 6 9 0x4445e9db1b2b44c485768ed88a4a26456bb5256a9e44c6229290d17a43553318da543456e4c50d3b5aa264a3a967b102435325eade4a43636cd)
(k 6 9 0xed4954a295aa7904cbb6222bdaa950ed57876cc468c542f4998a94b255b925262ed6ab3426454b552a4950d46cb71dad5266422628687d34652b7354929420da44ade6286a659a93)))))
(br 87
(br 121
(br 102
(br 116
(k 5 8 0x46e135b12987a173f14790c1c1431b9aa524c9354a50224aa7c2dab15)
(k 6 12 0x4f4fa92ca49189abee7f1b21646eb625347838b914292ca43eca127a92ad4da44c6e7f09102589aa1254f6831b4a4d53e91e4fd1b7d842d3329226adc6c92b55431504e9c4992052a5055af9))
(k 6 9 0x2c4e9242b516a6a88d8e6b512efd354f23f4d558b248a8f911b7c9cc9aa46971593e637154a91911b95a471511b8ac956244d0943c9a9259fc6dd2bd))
(br 137
(br 141
(br 138
(k 5 7 0x2850d0569d56ad12ae16e50526ad476becd0ff18ce2bd)
(k 6 8 0x669da4d539869d466a644d61abd16a4a51d3b59a18c7f1d26b5e92d49492c24968b59e8cd92bb59307092bb50d649254357a2b49ac359af9))
(br 165
(br 100
(k 5 8 0xf91123d9f30d1da2b65b0712d2d61b112228692d83b5443e1a788ed2f60e3b4f12f5f325)
(br 94
(k 6 8 0x49492ba47c939494e9879643462a4b60e2de4a21b156a9d48388f2a67d9464a455aa911553ed0d3d9253e9074a9d2ad)
(k 6 11 0x5a9dab7076c1c94ba4a09f276a52b721a92a52998790d1db073a8f91f294a655acd1e23c56e0eb21838a1244ad0a156b362ad5)))
(br 135
(k 6 11 0x68ca48ebc4648b55bc3422abd15a478fa50b36525c8b5455e30722a94a1a334c978c944b51d4a6b647496a52ed8391d4a62ae9)
(k 6 10 0x1d4b5356731d42474a22282e9445132d0325115aa5e5a84da47684b5e2d525aed6488132496bb59a3a496a4a64c2496bc57b0716a42d16216ad2d5a24752942d9a11f252dcad119494fa86b557b15))))
(br 125
(k 6 8 0x58ad4ed24a4347fbb6367eb242c5fa255238d93f46dd2bd074c2e7e7c856cdc9acae2a21a324bd8cbf646192fd4d4505271509949be45e95a505594cc8e36cd)
(br 145
(k 6 10 0x2b61a90b248aa1ab10b52e64244562d50649f5ab2921a769aa2d4d58ea64838d558af4266c246cedaa91b356321413eaf43e94276a664a16b0716ad512d83a36994961acd)
(br 73
(k 5 6 0x86a36455aacd1a21f50d3a59b291a2648d1494e94359a99)
(k 6 9 0xe925ad516a5c992484b5265253b59b070b5688b7354a390d3456e4e53776a659a1253450d5b9aacd5ec543a476ac5aa2c5924fd0711b2916e6a90d3b60e7566892a0e6ab34345099fba57a83))))))
(br 103
(br 141
(br 57
(k 6 7 0x13d27af30f310ac998a54474ea55d3e425e6e913e4c6122dec97d915276afc950979b34669a21da911aa3a5da7511948b35f62f4d51f684bf42ab3584b35e6b9)
(k 6 11 0xfd3544cb34234fd4262a193252859af30f24a84a9d2f30a998aaa425d286c4d7a3f496aaa7ea1ad510d475270923ad13b57217a6a95a3567286c4c2a5fa17b3117b098abcd627f))
(br 75
(k 6 10 0x4bc8892f5e9cc4255a3d8e919ad52f480ae4918d5446c6ad29cfc66a220bd29cfd0974829cfdab0b2222128f74c4c6a88ab5419ad58aaf4b97d9a222612f3)
(k 4 5 0x1d26ac2c26429b559b2319a8a850c55aaf3)))
(br 129
(br 102
(br 51
(k 6 10 0x68a9446646244d151c9fa6f0b8a9f4265a28496117b093443ea662a224389575150a4cc6dda1123ed048dbb5fa4fd3b0892f5935392cc4789259f85cbb478a64bd296624a476b562a28ad149646e9)
(br 69
(br 133
(k 5 7 0x46525232929f49d9199fba44a62a9fc349f93279864a653b1934b929d331)
(br 83
(k 5 10 0x324ed4742c4c931ca42628ca1a4c64a516487d435623a51a1cd4b3b)
(k 6 11 0x5645761ad5086b551548923455e64650d21a896483ecc519344649ab0da391b11546525a0a524363b3f27e24a9198cec92a624962a8694174c8ede57)))
(br 57
(br 132
(k 5 8 0x1294752540a43070bd2653e3a95751de64352564cc4aba8e97a6f15)
(br 78
(k 3 5 0x10b1f49297a52a9ced)
(br 141
(k 6 10 0x5bc8f1413448ca9268a462a7d1aa8e9930d296a9ac609948992a71e6474ed3a8754c92264a4eae27c1f8ae5546e91326df31)
(k 6 9 0x76c851d262a09a3151da6891522b31324a510792a2a52a654e4552649494a4ae9434769e692cc61679))))
(k 6 10 0x264bd354da7d16a4a64b0d12928292b54f24eba446d094290d282949db45494f22de43612850914c97b253692546d6b3108d0bd8d9f56a1948f2530d1d2811da5ab54f315))))
(br 116
(k 6 9 0x5a95b15085a3c529ce62485feed2164956a3c5014eaf49289d7692144d3b5a8898b123290a02a59d95c9dc2d16d5)
(br 88
(k 5 8 0xfd3b45aa0e4bc340fab52b62a2731576b4488a2a1f6825a93b928634edda0ae89a2e1ad5)
(br 60
(br 106
(k 4 7 0x4753b5a9db471da4545b5aa4c4356a76a4b0b)
(k 6 9 0x49c9428b1d809072264a7d12576cc4849da23a9da462da764a48d070ea29cba90e764ccc56b0d22a2cf238e81d62b110e67f91f1d5a85691e39c55dad1))
(k 4 4 0x769aa6716a3b4a3c35928b)))))
(br 141
(br 102
(br 121
(k 5 7 0x24a116ad17a89a0bf49893f8ac24ada8a5685aaab1d515a2f9)
(k 6 10 0x10d068cc4ce931191da9dcc6c64949ca8aa0c650d0ed83cc6a673129475090faf923b0daf853c365e1aa64a3b0dab909272a2be4cf13))
(br 137
(k 5 7 0xd528ab54e46a87cc951d5abc42b47ca3ab568c545296a4c498c54f122b0d6a8ed43476be5928b)
(k 6 9 0x21a8b22a6a8d1768c9869cc8e9aa868d53b53b55ce649c8492a2a8689949ac43456a7e9314553f84852c24fd454f21a2b590962f3)))
(br 135
(br 137
(k 5 8 0xc93b464b343e59a9d2e45aa4af109d4b486282e919a9693b398fa5c435928b)
(k 6 9 0x4948a9dab123a768973b5255eba4989da4a62a4a64a0e675132a53b494c545e89d94c95d2cd2525c8fd455622f5d2425252e442d3b3993b2d8d1adca59af3))
(br 75
(k 6 9 0x3b4b510d588b54a5d225323a5b544188321a749ccea1027d22d0994b34869099f9d2bd1d23261a76856a2e2a32612075949dacd1d2bd212769115ab265b132524253a5c9091412d5d284c2d9af3)
(k 6 9 0x4751978b347499ad510d2c5aa252d57490d21a5552950632a2ba59b2311d3f4d685a2a74895d150928a359d3071318a94574c2d9af3))))))))
(br 121
(br 87
(br 69
(br 102
(br 116
(k 5 9 0x53ca51fc939ac546393f29637090a5a2850c5652194ad6ac2c8e91d485aa102508c246cce5307)
(k 6 11 0xf90fb264d58a9f3410f9a08d590a540ca7b23c712536140a8223a52a05fa4544788922b612e8797ea04469c5f2c513f848a5a7e56656c72972920ed58a84a62a993552aa1))
(br 98
(br 137
(k 6 10 0x3042a6ae41d0ba58c18dc44224ad8dbe47c853d2b8ea7a93408c15293923663cd4f92ba1c4a10ae85b069f294683c93953d1a911395251ac1272a114b83d05ab15)
(br 116
(k 5 8 0x4d5298aa234516e4091a548a2c05115290b065a294580a232b8a88d282d55160f1d)
(k 6 10 0x91a4a96c042b50746c5443df21f3458acf4809fa14a652028887d8ad3c54832a948d8aab48a91196c1c8a9f288cf68a87202295fa3547ca0288a3485a968a95)))
(br 106
(k 5 7 0x1f4ad11930626a11194a942fd11d5093b2b4a14388ca424668ac14ac042b62ae9)
(br 99
(k 5 7 0x2591a50c5424d154abf44c94a8e94b53c46a5438a1653d0f133a62aad)
(k 6 10 0x11b264ad040a373d2854a4a45151a234a59ec6d2a26a4f6228d294899d32956c5421d5a5091b236734abf4294f93e8888c3255685289756cf450ac5fac9)))))
(br 61
(br 102
(br 80
(k 6 9 0x6a9331d49494a36fd1351f7491f7395063641d4f266522927d50430ccc388ff256ac549491d4a535ad88f4a4ff09)
(k 6 10 0xfb4247d9fac51f684ba45c8f91f2fb629153e47cc24e36121e849153a446df26a9d25156840c548dbe43ec2c40a7d8a425734121321))
(br 116
(br 98
(k 5 7 0x266839274ce031d216234a599846cd5297dc5493a824fdf629cfb24c444462a455271e54b25)
(k 6 8 0x22aad14ac11015690f41d010a1504fa53c7572d514e809453565a40452c266a2253514e81202a58ea4abd))
(br 98
(k 6 9 0x24efd24b011f212246d1697151077ca022845294b93be62a4954f49e2287081a5a4e56ca73ee36494a09255694144c6df21f2294bd92a0429cfb46ca452d42d51f6a0c6e2b13)
(br 92
(k 3 4 0x10efd226bd1fad5)
(br 94
(k 5 7 0x12511e31d1b7dab4848813551b8a885a444d4a58ac6ca0b555b13)
(k 6 9 0x80a23252827ca02888fbaca1cae889be64e18f0111e4ebe6961f6ad26687a3656cf5fa10e28643016ab24285fa46cc75687ea85aac1))))))
(br 65
(br 125
(k 6 10 0x6698a931925e90b62cfcc707eb24c11d2bd8c88c8f992af49f94a7cb36124a4810a51949ea068ac528abd038a068acd15f25b1e2b33)
(br 133
(k 6 10 0x31408d8ad158a5e8ad2532508d94ba59a13383a7ee90cd508e962c55aa610c5a29aa47545748a2ab49fb1622314a7b346696b2dd143351ad58a9f444c92ba57a49456ca59b09)
(br 149
(k 6 10 0x1cd1729c2c4953a68a3a63a41d9b330f94999a334a739852ba4b12845e98af920ecd998ec058a9e9363c544798af9938c52227d9f862be6665b)
(k 6 9 0x2d63e46ac04c333074b561ea70ad648ad638e95e8e92849566c24809f2404c209530632fd404f93e8668f918ec15ea549f9f260ab6125b))))
(br 125
(k 6 9 0x93a26ad1177ea028888dc4df244c3e45fa7ca44692a3285d1c4e60be5d40d162ac50a0c6dfa4d4236894ad06120c540d1418a4aa066a112950a2ada0c6e2a0818ab14a0ab5f2cd)
(br 133
(k 5 7 0xad07d475aab922a899250733ec74444fb1574b145c95a5043eab4a0b162a2944a52a56c55d2cd)
(br 141
(k 6 10 0x3147e84d6b7093a59a2269ec458a890c9336124f622a5092a558e4a42667b412b4e96689ed051162c543355a1c54144408928cae82cd157a0c4d8af9)
(k 6 9 0x56b24c72e43e5154467ac518a5aba47c8e93162acd0d57495a5c87cc4ce96291507162be59a3b0c744862c467e31c3eb344464a4a59ac58a856b341f68a94b15f25b)))))))
(br 99
(br 69
(br 86
(br 102
(k 5 7 0x3f44d43dc967e7c88ea5ad152c244c9622dce24bcfb438a0c4e1715)
(br 82
(k 5 9 0x15d84a27253f489c744766685a5c46513929138ea145252d4d6264bd0f15)
(k 6 8 0x5261ee94543e61e9685891b0b11a42d627d135a5a9e878ac4c9291d494fa4b889c2c4691353d627d25e9f92f26b33a7a1e2b09)))
(k 6 9 0xfd07311e63151138a9354c5faa134488887256a7c4e2ac5013b137cb147cb459a1ad13334217158988abe59ac552adc11a53d42a58a91914331425fa257153459ab1))
(br 73
(br 92
(k 5 9 0x68a425d2430914344da31152c748e87529e4ecd612cd23a46e12fd)
(k 6 11 0x45626c507ca658a68b34968c5488fd12d47532c51138eb454a264fd11b8aa8453d414c91b7e91b7cb148aa3ae93459aa91423e9aa425fa236fd2360ff2595a9f1514a7cb459ab1))
(br 65
(k 6 9 0x2f4b13a45bc74958d60f94555a7d2d87d7dc4c5889da557a1d23d945494fa4950f3b10e99bed5b090fd2567dc5552454d1588fd3e42832d7dc5433e764d5f709569094ad6ecd)
(br 75
(k 6 10 0x33466a54d12028c90199a1268a94212a58e89dc25fa4259ab91414cce93ee4e9da3a56d434ee120e27da83154259aad)
(k 6 8 0x1a288b3c3165a8e9721a31d4559aa913a3a63a23acf5c842d233b0ba448918aa1e12324913459aad13b96a121a28d4391146c56c259240466b453aa5)))))
(br 91
(br 69
(br 102
(k 6 9 0x13340c424f9456523f515a291508fa0c7441e772981ab42963a83a062b49910baca962a26446eb2a57e829e8199c54a08a5a2c6df2c5056ca616818b12362ab1b8ea96124251b44df2d1)
(br 82
(k 6 9 0x13d0cafd226444d623cad92840e36a2c851328ae98eb448aa222028ad649bbe4f24449894580a1f1d28b1574a26c5)
(k 5 8 0x1125162ac50a75a87c92f2d12f1d6883e5927d56c2446d1562862c3c609f28ac6cfb13)))
(br 73
(k 6 8 0x568738dc251311d62ae423a8ac0e564744bc25158585051298bf4505324a54156c545058a68be636cd)
(k 6 8 0x4a42b4bd84868d154a4550b2530966ccc1d25b668c512ecd85c3c5285ec2e122133b2128ac2d9b03)))
(br 69
(br 90
(k 6 11 0x4b4809a21ab2150c748e84096264cec38a4258cce4a8d9034551d5082770346d4f2508f818e71d68c247c84ad076ac5542cd)
(k 5 8 0x8dbf453a3628b1946c957e9010398ca54a16aa9423cd58a84ac65fa236fd8499ab1))
(br 73
(br 92
(k 6 8 0x3ec39c6e6b0910349e02d507db56328885f252cd8dbf49989f8f24e99b0395889a7ab513d5ab443a94266c26371d)
(k 6 9 0x42513212cd049e0288a94cd959f62848999af91421cc4f64e39c75a309226475a24251d9ec4636b5))
(br 61
(k 6 10 0x4b84bbf4d553b0427691424d5569090738499b354f8326367353af41fa816aa3a1fa84c6d039a849d1b288f24abf6221e48daf4d553884af48ea6a3ee22465099dbf47e93584b343f6667db552eb9)
(k 6 9 0x848e7271822d86097a6b53c0c3ed0b2b43ed4afd355821199dbf4d5212cd5890b1099d9098593f7dd149d3557a97)))))))
(br 125
(br 99
(br 69
(br 86
(k 6 10 0x4a9d2246a58aabc96a2a3b5158dbfc21cb13a4838ac24464529aa47c544d6128a8aca5a9ad55f31b9994f1d27e9199c9ec2bc6e46cd0cd28ea7c54ce47a3713)
(k 6 8 0x62c848a9237ea5451e2b1312a628ed24689c54fd528991fac966abc4a8c90fd232d564a84d18d87691966ccc8ac4d1eb1))
(br 87
(k 4 6 0x21c60a2a8f1ec3a9fc568ed2f5822f5d333)
(br 71
(k 6 8 0x2c5dae90fd3456221c4550f5922ae956c242f632162609f49156c4c4650d3e44c97b155490958884a3286884ac66acf1139cbe55acd)
(k 5 7 0x2c4264fa489331e499c250e212b1109456829966ab43fc81a670919e4550999b355a7b))))
(br 87
(br 73
(br 102
(k 6 10 0x26afd10ee91350ea4cbe636233417e88bcd5d32b1021331568875266827c862a04408ead19a96339038c5c998db249a9f22370945451a09094544b5358dbe5a2ad)
(br 98
(k 6 9 0x27b1b44c99a4e444f98d9153e53313588a2a7cc6e26ad252a0a221931b115326c32919252c5c2b63711acbf445d294452e4952149c43a2f1b5291124e2b63735122468d156ca62ae9)
(k 5 6 0x444889153e55a16288c55d2b51da7e87c8f9acc9c5291b7cc4d5ac9)))
(br 65
(br 96
(k 6 9 0xed1da7e8e6938730f6812268f8aa944567a456264652574af48587556941325114a5fa103331d33742cc95ec24454fd4a8ed3f499a4e9cc551eb1)
(br 94
(k 6 8 0x26693c2445458be5019990956c94849014a99a58bf42333324a8ca6b2724f095284093b3342494c2e7ee9)
(br 102
(k 6 9 0x43a948490964ab46490d9a852b26124348f58bf49a89ac65091211cc819aa12511194266685a1d4ae9)
(k 6 7 0x212ad21a848ad4fca59e962fd10e4348acf43e6671356852a233d7e84d62a8d1fa889270e7159aa95d2c5))))
(br 137
(k 4 6 0x7698a9114b3d91e8dab49ca36c9)
(br 145
(k 6 7 0x22ac13f466ab46489ea434562886ab4fd669ec3159248495608c914a64cf55a18315182ed2b5fe3243454a4cab59b1b)
(k 6 11 0x10b0a5749926299a08aba54a58b041d62acd232c94783f44a96315a0a52c1314848ad769fac90ad326829ab363733)))))
(br 69
(k 6 9 0xd18dc546ac051111b8a9fa2368a9fb316aac49190b99a0648e36464fd40e76c11153a54a3f56226681c95111a264c6d6b090a732636285aa13b479196aa9d62cd)
(br 73
(br 92
(k 6 9 0x12f3f4d58ca1333089bb652465fa465aa13b391da1a29d4265f4512943cfe2303111868912b5fa3f5116a93315a4d65e74d1456c4dda19c810ad9ab548cbb59b1b)
(k 6 9 0x103088a76071320619e36cd0ad4550999848456c453b1315acd0c92b65f098187315a338ff1319221d5b09053b24e6284ad33b3636b5))
(k 6 9 0x15a5e8d55299a3a4fd1da3f61250cfd52b0447ac6669711535453bb456c24354cea560919425131facd5e86693c9f23d6303)))))
(br 129
(br 69
(br 103
(br 88
(k 5 6 0xfd1153f637310d18aa1b091194792546d072568cb5542cd)
(k 6 10 0x94a764f636ed0aca44c927e36405196aa9432447c048aa02485da1aa591ab218ea848eb454a474d11256088ecee0e32636a714a39a3e1209f53a0e851429926a76a3a8f1074fb559ab5))
(br 102
(br 83
(k 6 10 0x7eb244f64295bb51d05121290d654a49498a32fd4356215a68c250d8e890a4a83245da465254353164cec5be76908914e8654959329)
(br 86
(k 6 9 0x3c49292548e1ac909dd261a8a899cee32d5047c25a2515554f5e31d0fa748e942d4a3a646194d523e2b41216648da8687fc2e2a2669d83885bfe4729)
(k 6 9 0x25733089274a5112998e89994b14474479072922aed1dae95488311e3a52541cec858773b5d275528891dc1de3a7511e3ba4492a2a85a0d32d1)))
(br 82
(br 98
(k 4 6 0x1377ea3a89a648087992a42484809e63b3b)
(k 6 10 0xff1379ecec7e9daa71fe495199d91323280ced5ad50ea4067642d5a4dc20e23091113ed141755aff44e2a05d44642752663a1fe74a249893b749cddad1))
(br 72
(k 6 9 0x22a6aab48aa9c345da6a8ed3555a2658a7915ab10ed355fee91a23053a569aa3c51d444949ab1515a44c358b13)
(br 127
(k 6 8 0xe90e976b442aa4ee1ac9538aabb5a26907690d5ab254e4bd13126d544491a2ab15683ac742c62aad1622271556bb5a27d)
(k 5 8 0x60a742b6524e9ab3318a1924f1dd5a93222608ed434c164a9c7699268853bb4c92b456b44fb09))))))
(br 103
(br 141
(k 6 9 0x34404f4ec34ed8999aad07619295344e61118999aad2dad46686ac34215e31d21a4f63a56c456a2b5a2334a4a7b1d84888a53552529cd7d072be44c50a62cdaac75dab9)
(k 6 8 0x9d8989ac359aad1fa44dda6a85f49c6a9db1388ae4568475e26aa956a1aab52b59a16b112b4cd1115ab54142d58e844ceb5588bb5732b))
(br 99
(k 6 9 0x2e5090c5112cd4c972434fd132cd1a24cc6d523f4cd3b5633111b50895b3443876cad9b1b549090cd95c6d631510a478ff8d8769a3113f51b3a91b43932a5)
(br 133
(k 6 7 0x314b93a48aa62cd15a668ff42456b34fa2b49f8ad8ab35a32908eb15fe2b4988738ab4439a259a99)
(br 141
(k 6 8 0x344e7091aa76ae4959292667a90962ff1292f9fe1d4448be994a6622532b8ab342650a2849932522474ed4e8ed14262c54cf13)
(k 6 10 0x4249d3ac4c3987698a1edaa7903b27a76263143eb54888758e97744e52ed5c93113d3c9633f7f862c751928a5ca53310ad6aa3a29cad344b194c559b2b))))))
(br 99
(br 76
(k 5 8 0x14a508a562c84951da86ac43163a3562a86c4c548b70895bc558a19d42262ed24a8dc55a2cd)
(k 6 9 0x3155e5cc84889ab130ed3144e63a8ab456e6ab343b4858d8b914a8f888a92c480a95aa8721a4452523a5b95ed1628455a2b766850b35132bdab29))
(br 87
(br 102
(br 116
(k 5 7 0x23a45e6a94d6c47541095225e3358ba944c93562929266c2909394d44cca5a315)
(k 6 7 0xed3148ea2ad111568ca49291d494aac55a29914a5cb5443932456822948d87d316531568868cb51d4a48bc35e2ad))
(br 98
(k 6 10 0x1072226a81c4fb2d4345ac760f2114a4552522daa4852d49622870e9a79134588ec55a32912d4550d4760e44d5a11546c75d317)
(k 5 6 0x1d2ad20e25d0e4ce52b93243a62a454899d43aae5da11e56a1c74c5d6ad1)))
(br 76
(k 5 7 0x34489b144592e9f88b8a8b0c558a1da8ac6da2cd)
(k 6 8 0x18aff42439ae445c4c8e9da4761ee908b9f868c6ca9988a911d45ab62a4bb342c4e956913266b96a84b9f4d122d8a12eb912e4fd16ad22a9f9158db459b29))))))))))))
(br 104
(br 97
(br 118
(br 149
(br 91
(br 130
(br 131
(k 4 5 0x5049994f0f1528b0939f8ff2e66697)
(k 6 9 0x47c6b206a711fb188b29c8d9fe6e14e733fcc790a943fd1f12e8f999119389b29c45a3e375b0ff4185c9fc86b4d4f3f18eb0a364865e11b1ccfaa12a6522c4a92962315))
(br 58
(k 5 8 0x294a122a8f115a39269b074a848eb068aaa91d4854aff11e498e6459154352f07)
(br 148
(k 5 8 0x9128a2c274982a18a9f420ca754942850e686aaa3050341e8a8d)
(k 6 8 0x23c9b13981a3687c1c2156221542f91d21199cd950a46d2152bfc2862a2c48aaa59a434a926c46e0e5150d4ddf24c5217fa850a63))))
(br 96
(br 83
(k 5 6 0x4147fbac8d9d687cd4829fc89847aae0624c90a960ad3)
(k 6 9 0x44ca11378294948490b3c20e430546847bfc74bec4dd1e41c14fe1f35f10335af50569a941fcd631c971fdf622ac70c7678ff0f41881ba41c64e40cd3a795944c151eab))
(br 116
(br 85
(k 6 8 0x912628d1058f9fe950ff47d369714a454a54d9067f1fe698a533636818fb40cd38aa3c8d8b1b1c4ac6df6cf)
(br 84
(k 6 9 0x20eff13f454fe63d7c26e2a18f157d91d8391d7f89b869d446cd34991643438bfd2e20c733f83aa6c8363c1422e1a3ed8ecf)
(br 88
(k 5 8 0x131455070ce40d16639153f90d4bd7c4baf426ca126e47a2e2a8388b11e399fd4a0cf631c52f05)
(k 6 12 0x93a3ce62321076322b3793a3c9b338cf1fe9b13f7fc65160868f2069b4b84d91f0323aff1fe9b9378dc14fe1fc9b23c47c15a6a5))))
(br 131
(k 6 7 0xe675ac428a0a878cd255d6a710552842d7c47c156221e97252eb53a34828676790533d163349512a4b43ad160a714b8414e675a146692a829ed4ea9)
(br 136
(k 6 11 0x4949529c4a89782ae43e6861fcc782a946692a26c66a9c87a0e0aa914a26c82a0d5227e8d9a70553a14948a5678cd08b66a9495558b104cce63f95467b19a6465279ba960a8f)
(br 71
(k 6 11 0x2145c94e52cbc7f9f281a2a95038be5153ad4e2f54a174389173955b343fd0d759378a92d45455cd5f2b114542833a26b63c59e5162b0521a294cf82a1e4544eb3c93bae0725)
(k 6 8 0x2a42a5265f01fe0acf548cd4e54a9b105ac99e7c935565d6414cf4889319a7b17a829fc829ccb2a7)))))))
(br 135
(br 131
(k 6 8 0x88a4b592f71340c9188399a268b0892555e272a19cd4e4cd3954d1e44d171b25229e7229e3246c66ca52f5488f29e86eb)
(br 137
(k 5 7 0xa70c63d91625e94a15254dadc3e846aad422ad062ad1b0c642d0d4ec1)
(k 6 10 0x2072510348e4a9b08575882d64b786842bae4a2dc86a4a7b99ec74d8f906392a1aeb47d0c1ed43286c17596308510a549ec2160a7f9fd663614a4ab1c18f598da14b74d855ccd1b3ad1f1f)))
(br 142
(br 131
(k 6 9 0x28c57a7e7b22c9fa5e1d5170305788d5391ecd3a4b228c9fadc5195b74aa4df1b1521034e91b290e24693a63518a72aa3aaa59aeb)
(br 129
(k 5 7 0x24a9b14f5599e1bc92a6ccf5192f57d6e454a7a958313)
(br 127
(k 6 8 0x22a2365246cbac4ceab725e0ef334544d4ef1b89b045794e195425488da355614244d82ab1168da469faa4ea4cd1b13346cee46e4e75045a36668daad4ae9)
(k 6 8 0x14351c6c92c4c9184954ea333636444c12dc4e8a588a2aa38f8a3142c12dd153c4294fe578a167c6e26f9))))
(br 72
(br 156
(br 131
(k 6 9 0x107330831dc478e941a2c579ae675b15e81bec28aaa9c525ac87129dd22a4a329d9b1b24a2e65e1c525518a929d9aeb)
(k 6 8 0x47c29cb78c88dc65d2ff24b030712e63614a832e63213f74a0e2afb11e136f75b9d226c5cbec7c9d71f23675a9d470d))
(br 177
(br 131
(k 5 7 0x4fd0314e47a071b1199fa06fb15594a1a8a83890a638cbac3893333d068b)
(k 6 9 0x1054348fadc2166e20b0d47831c354e2148f29cc78f91f2bc850829752a1b4e28f7dc6c45423e37057db048d8a7435197f91f11f1b82a0619e4d5373f9358fc149f93f4b94b1923e9ba7e81c55f6e9))
(br 163
(br 131
(k 5 9 0x13340c99a0689a2c51a06fb086a5b45748519dc8f29d9a09538ca525ac915496271b11a4a552eb)
(br 125
(k 5 8 0x12911e112515f2a33882ba8d0b1b089a8e5296a2ac1156296324de2ae9)
(k 6 10 0x1f29ac7e3674bfd031ee2f54323f1b05ebe6b2918a775c954646cab74c342ad1b0f9436361d292b3dee9b318f13dc9b1257c8f986c6cee305160e9a2ca50d4560713)))
(br 116
(k 5 6 0x47cdc8dbfc156a79bc0c81882cdc539c637070949c63646d274fe324de2afb)
(k 6 9 0x4649fc34b723e28e1a19aab1d6449f2a37dc6c8c8515471b3ad0394c1c8689bc6e0a16ea70b79ba6e0625e9fbac818cd8dade0f252067d82072938a8e0e4dd0724efb11b4ceb2a1c7e0ac1)))))
(br 65
(br 131
(k 5 9 0x11957cfc2142cabcf616e47abc71274cf45ccc4b529a18ff998afa38a94667eeb)
(k 6 10 0x10d444f73fc2bccf888ff74c8c07fa5ca593c649f96b23e4f157484fcfe2759ec73dc9f8a95799f2388bec9989b6991713))
(br 58
(br 156
(k 6 9 0x74bfc2add3032063fd378da6c2a4b986874aac9723675a3c2e6369b7fc7c3351e4558228a8ca2aa9232a574bec99a067d8a97585ba9494a2aa9669191168daa5d307)
(br 131
(k 5 7 0x81a3c5491e7d9d697047b35133d9d6af129435522551e8b)
(k 6 8 0x10d0f94363681a3c3fe3681a6c818a12bcf65589722c8190360aacee434b70549ddee45606e94dc4c9aa1a3351e22729455822ac4bc645092a9b937529634fc4dc6d3754c55d2fb)))
(br 125
(k 6 8 0x46a8cab119579569d1199a87d8a84397d0aa9046e4240d3f8ad7c63a7f192fa9451a0e31c9b8889d3dc52a8e32b9)
(k 6 8 0xff40c3fe364de069b26608d358a945cceb62bc46a3c47b3452ba45152538a8e3611aa307d21632b1295d707))))))))
(br 102
(br 121
(br 130
(br 131
(k 4 6 0xfb519e33f0f65185f4bc8f45ccd0f)
(br 82
(k 6 9 0x14315b4794356cff3711e31d1badcac43c96bc51b31cb61fe6f13063cb51bad888cb527484fefb1273dc90a931b3ba5646c3faae7f1f)
(k 6 8 0x3c45b8a347c6c95a268fa5c2ad3644435ade562ae3e08951c6c5192e3faac3fb1df73f13f8f956588b123623e568fa656ef9)))
(br 136
(br 82
(br 150
(k 4 6 0xc718a7dcfd0f0c789a567d9fca7ade3160e8f)
(k 6 9 0x1372865bc943f93747a3f450e993889a6e959fc95a3e6a4fc4dbdc9d09d4190f4d9464b6911f5591e8d8b711ec59b9132e21fecb378e9334fc7f23d1fa283fa549b27e8f9dc832c64e91b9ba3e6a8d))
(br 84
(k 4 6 0x10720ec50f71d1d67d8fe3ae3f450d220d1b35)
(k 6 11 0x3fa4e4dc94759254da745964e035ccd02719a8974d83ca7e6b46a5422d1a17532132469fe7e1fc8b2543fa75f2c508323f450da9fa0f251457ca0ec54cadc4690747c3ae3e839968a1366d41e4ab1)))
(br 124
(br 91
(k 5 7 0x44c44d32c52954510752cb40f2c54c88dc4d1f4ad4b1d)
(k 6 9 0x515f72723e9b1221c52a51447e5a9523ac54084d8e29d2268791343ce2959aaac40a5a0ff13a2ac48ba7a0fb8b9fc9b9688f90f899fc8fa6c32b163a44e6aa5))
(br 132
(k 6 9 0x8f1133717a94a6b1317a12ebd9abec5bc1c429377481fdf7619684dcbc23e6e839374dd664a41e3a0ba42c4caa9432523623c558927f9bba66aa5)
(k 5 7 0x26a295ef130b72f4a592c0c22ca38ec1c9ba5626e1e2f4b7296262f445ca60ef1)))))
(br 131
(br 91
(br 141
(k 5 10 0x11242946528a748932f922a90ca454946539331d09fa44ee2bd1e28b2b28d4f05)
(k 6 10 0x1338289fa8c52abeb67b20641458d2594a0a47a447f90557a0e668b04794f0f39841cfc82ccd2e4cc35cfd1658c7ca22948b182ccc4c9ad5f2b))
(br 84
(br 130
(k 5 9 0x27eff4452e1ed5f2b11f9fbec99a2c1bd461c5162454f1b)
(k 6 11 0x1067b3a86f3fe2b2912d9592d8787dc547f95e7d91675d15071110629ca38d92b5245792e62c4c8356c4ca9cf61bc3a90d1628c56d167725c4ca9dd71d))
(br 98
(k 6 8 0x8d9d6415168f0ee47a5c1cc398f69795882932738d8245331d75a9c7c94a1ac432525995a1e274890d6812963a474a5254eaaf)
(br 140
(k 5 9 0x146578ff51d162149d8d8ff75ca492a8b110a548c143d903459d71d)
(k 6 11 0x3e50d4163675a3c7d9d69709e47a8c3d89795832c351d1ff058d91d75a9c1d61a0cb0d5ea228e8992c60aaf0f14454a294a74468a22ea5146819d6a78e887ac447a94a31464ae1e8da9e0a8d)))))
(br 116
(br 125
(k 6 10 0x4ac5791b13f8d9ec2133f3aa5c4e67e8dc5557352369a8558eb450758d9ef358c8554eb358488da7eab143178aa9484906232af95af44fd324fd4a5587f25ca522a9faac8aabe5711)
(br 129
(k 5 7 0x5494a1fd571312989a6c4551394a44454be17c529fd3616e88c551f2b)
(br 127
(k 6 10 0x44c89a329488caa425e26ab9aa1a7524626b3989a0c7ba368695629e52912424d63214b358889ac9e1b2b2568486b9385391eaf11e8b9988f29e3615263cac57a36a79f88329e471d)
(k 5 7 0x1224cc745392e91af40773dc4c31e268da6e8e0a59aa525ec4e72f7))))
(br 136
(br 65
(br 125
(k 4 7 0x47ac4a93acf70a907f95d0d323ad573f256af)
(k 6 10 0x2acf73fc495ef23087bdcffa1bac7b8fe1ecf94155e117333ddff1313f25a9ec3d3211f0f558954d4c527a9a93d4ca949aa1e93be486cfc4d6524cbadfe4cd5b15e4ceb6a54547f92986cfe0b2b))
(br 135
(k 6 7 0x1d71f0a542cac92a3e0ff0595a6c828ab4163e416563ac4ec943aebb1f11a4d5f24d5fe82cacb2a7)
(br 142
(k 5 9 0x2344e8f940cff28c3fe6e8f52889c0c95a263ad1eff46aac3fd034793699)
(br 149
(k 6 8 0x12efb15e6b12e4158e3fa6c4b93a4290327f0546a9c8aa4a829174154a234a54ea3c15e559c5f62ac4cabcd631d1b3e5052469fa9f034d9033e5052bc46aac928859ba951e67)
(k 5 7 0x15e3147f7b87d7fc4c2355644c47cdc3b91f17528af3155221463a7e9b31532fb)))))
(br 91
(br 130
(br 149
(k 5 7 0xff5a47fcfc3fa1ef927e2c24cca62b2f27e52c94264a54789347d361f28a9cd4f1b)
(k 6 8 0x35c7c87c95032668a94b4ce8692a1f1323e26c8f29e6e47ec611247d6c23c37a9eb70d0c5436b7138e91f44e1f1b))
(br 124
(k 6 8 0x10ab111b22a42cad6229c47e731521522630ca3e88342886a15232909b22e2643c49d0fa9c365643c35c35130f28692d4361f2ba188999c1e54e47a463699)
(k 6 9 0x47c6c48a6c87a3b1325214e4d8a74cca62b2b14a94a1af70758691347e82162315324dceb0d22715948752942aa2a998ebfc818a508da654e4dc961e23699869290ea0d7234c53252c7626f1)))
(br 141
(br 71
(br 155
(k 6 7 0x26a84a2afb08cd062b0312b25673529612662b0523a4750515735388792ad3629caf15e33aad8af9)
(br 56
(k 5 9 0x4250521aeb0a7146aba191d41482ac4790ffaaaae564b455cd49ac163e4b495c1455cd5f6f9)
(k 6 10 0x40c4d4a595bc509434fb20a988a3abe82cacfb8a91f3edd615e9518aa77c8bc5e892c254a435d62151f26afb435f29d)))
(br 83
(k 6 7 0x7f9cc4491a4cc743993611a7b0e2629cc9b42c3c7c88d26e0a23ef922a7cc154618c959fe3e5058f9cc7ca0a869dd3291)
(k 6 9 0x10537a45461053aa655efb0a94991f5592f3e42f4f941522fb0a582c7d46772629f8a38f8829f65f22a7ba0a7cc7c7c882a95ef0f638fb414f91f65747cde9b)))
(br 146
(k 6 10 0x998e8a50a54791d539369987bc457a8e878eb86bdc538bd4d852a6e1e2446722a8f95852a6ca713653a8c8f8ec0c539461571d24ca34ae7e4bd4328c95c8495cdd4b05)
(k 6 9 0x11d23b1311e53a267fc544887dd54f13ac3431d1543e267d95b14f3f2531595c143ee1a3ed638290940c8f92d45627058e8eb11514e4d4e2eb8f91f2be26f909ba7e678abee72a3))))))))
(br 94
(br 121
(br 154
(br 83
(k 6 8 0x48445e96a31094bccc3988b9fc7384c6c1e30526f09ad87b46d82f71568d9e30f0236427bc7e02eb)
(br 85
(k 5 7 0x12751c7c1dc74a25398fa5c959058f91b49d0f899fc1e3634dd4a43e6258489266e94e52e8f)
(k 6 9 0x67a3c415a64ba6c95a2620cd34b88b2748ca0a8513a5ca5c87bc53626f094044de12e924e8788b1fe6f0547a946790146d364fc3dd39ad87775c063e1fc974c446ceec111b4db3e2611ea525df6a3)))
(br 130
(br 82
(br 151
(k 5 7 0x678fe8b14f1b0ee5394f3dd36f11464bae47da56206a322e6e8f)
(br 175
(k 5 7 0x2e48f9f76321e8d8f146e267d96c3ee3625d724ade3210a322d9e28c67a2d1e40c8b4acff37)
(k 6 9 0x112e908ba784ad1f4dc96f9399136b11e20c8f26e4fe3f5127e95d0cfe53c893dd3623e9f85d9b9fc1fe6e8b62890cac99c1cb189790c7da759)))
(k 6 9 0x25c4d93749d1ea30974492b42a9c25d2225c7f23d12ab05cc7cee3e51e2e49ba37595383fa24488d329693a067f44d65565d093a3e9ba7f6b0d63b92747937595183de6f6b13662d654e6f))
(br 142
(br 82
(k 5 9 0x25c8993c1170120289cb6dea290144de26b07f3b883ce5250ff374791347d36a320ee9)
(k 6 8 0x4da8c2254e1943cc95466328a1d289928f91d28962aac24a9d234c55387c87132d1426c8f4ec95466f146749093a68a1d6ab29c53a74839d6a39298a81))
(br 146
(br 124
(k 6 8 0x14737274539746f14e49cadc6d1e23d560ba489434dcd216c4b146abaf9fd4b1711e8d9070ff099b893c4c5393647c253b47)
(k 6 9 0x4c93728a942ac1fe8647a7613470ca8191f20693cbc478939eea53fc5e023a5432864d96740e6e8f84d6440e0e759d341))
(k 6 10 0x44c5394b192027c8f9146e921245df265a284bc644791687c24a3a8245957011076989993be52a3a58a1f709117011e2226f1accbd1721e8d87f8bbe54b2d)))))
(br 116
(br 142
(k 6 9 0x4bcfccf48c2ad1246cde4cd273c444c6d4b0508f6092b44c754b897539271fc959369712b44d368b5296722d5eff15e518a322e3707)
(br 149
(k 6 10 0x7f20683a2c41441c36c6971053fd033f847e0a869ff634852eab24a24a670ce8b18a9726e7f82a9420e0a23286a3c837f8cf7da0eaf)
(k 6 9 0x4dc0c8dc1c3dd034d90d4b89b40c32a1222c90a6dfe7dcd54a1f73543556751fe22e0e0a59cabe2649c93abdf683)))
(br 131
(br 105
(br 81
(k 6 8 0x23c9fa3e45833ce51d22a9cc04d75b11f3b91f1b167a3a3e8d9674fd0dad89121b1f3b93f54cd6eb)
(k 6 8 0x872568da3c7589d26516434994bac4414b925490a0a834b895cbc95c151ea511e4163621c837587d2245f20c8da3cf611f15256f10a530aa6245d695ce4d6af))
(br 98
(k 6 8 0x8b13247a5c275d60f32b3ad2ea728a968879c835a45e225c9117c4e53a6b13aa73d91522b2b46d1eaf)
(br 140
(k 6 7 0x1331e29ca8c5792551a067b08f579471b15e5192e81bec23d224552a23c8d91d4a11e912067891f0151897455034e5628b)
(k 6 8 0x53bac48875c36725152d415e2af1e286a0a4e63aa31e28e84b90f42a9c4b90f42ac445a8e1a28e0a8d))))
(br 96
(br 83
(k 6 10 0x8dc142127f475f213a3acff25808892149597495a94ff82d0c10a8f91b112ab89c3c87cae0a09734a12652943fe0a52d2b3acca9510faaa7603351158790f476067b84bcae0a2760319)
(br 125
(k 5 6 0x25f0115e47c5412319127489c55e12241c654b05)
(br 71
(k 6 10 0x4662b0320646e3e1e4928a58aa5656f923207f48c6e6e46c519a71d43e3e49c1c66635cd4ff26e9291246aac9287f9ba965705051c7e6659d17a1a060aa57a543fd5e21e7f0e72752c165701)
(k 6 8 0x2bc82aac518ab20a808a1cd5feaf899ac458f94140cb358fc05463e4ff4047ca0a236031f559dc49c87a2b2b157137c832abc9d2568987f2be86ab8088990fa1aae0a83))))
(br 81
(br 128
(br 146
(k 6 7 0x40c48e964ddd6a706f434cf9191548d3781a6c24671998630f71e9ddd60c68f1dceb939150953bbada71f)
(k 6 9 0x1367dd6c7d87f26eb6a525a4a89b528f15866b2314b5391e4db3c4d63eeb14e4793623d171507cc7d13528cf23eeb11e4da966a244699f62b39))
(br 142
(k 5 8 0x10540c3e66e3e51e3e54e40d0d21af989c6c9a89b22b13818a57cce413a651e5f22960a26e0725)
(br 72
(br 146
(k 5 9 0x11f086a12eb8f9dc0a39c6372734df281a3c8286f7ca069b)
(k 6 9 0x1474a8fb9ac251523e47cfbaac143c503b391345c3452aa21c5f20aecf4d9094150d10d8fbe4ee33c434e2f947c6c44e2a22697454eb23e89be61b39))
(k 2 3 0x4dc0cf9))))
(br 76
(br 141
(k 5 10 0x7f15582a4a4155586a9c7ca3c4dcf13e5051377cac51e2c5367d99c4793691)
(br 146
(k 6 10 0x24469a1b03113a38af918629a71740cf744d4af9095cdd4b0518a4d875bdc819d69d5394323d5f01)
(k 5 9 0x8acac4dc4c2960a7d99c8aa0a86a448e862a5d272beb650d2726c17d2ec5919d614ec526e2b01)))
(br 141
(br 71
(k 6 9 0x78cd50d15e53c543e471558f94dd4e33cf94e9e4528fb8a9150d348c95f2951033ed378a8939372509ba3cdc5161a717cac45c92a08ea56a7acbe453b3ce207f5299c7ca4b1d15652a466f05)
(k 5 9 0x953f905434a53ba6c39878cd525073a19598fc14628893f83ddd66f1ed1a4dc361ea7))
(k 5 7 0x49d3334c4ae4e69be44ae4e87c144d9010ce3faac9b9b8a52765703))))))))
(br 98
(br 91
(br 130
(br 72
(k 5 7 0x1373f25c99a37070f64ba0e8d1d229cb61e239c9445ab2e99ba944b8738aa0e99)
(k 6 10 0x22c49cac1d52e9b11f3dd2e8d2564ad1e4192ea106ba5a5623c5b8d88fcad2e15483d640ee47975f28aa0f1d45a6444e9644e369588f26d2b4b91b11247cad5e20e89bc49988f3fcdd16a5))
(br 76
(k 6 8 0xa7113435ee6b0e947d2e35cac818ff435ee9b23a44cf788a1a3ddf31b10141e5a4690141c9f9137ca0ef38e9013de1a8b)
(k 6 13 0x929d34112550be41018a90346e0e818e8f709cc4d0f20687cae7a86a3aa17c98c40d010977fba63a750811d48d242a1898d641c81a35d3291114751a224f94d8f947542404f925a45c4474c754af3)))
(br 87
(br 116
(k 5 7 0x20f291f695c443fc41bee7aa50890839ea965611f2d295230514a22423d56a57f92b46e0f1d)
(br 71
(k 6 9 0x14b01093a972b8bbe505117809fe3fc2ad2af913752c16571121a4adfe12b2b12b377c88a8e32b0f9456568ecde0b1b1294465e21c864cc8ea5b2b46e0b07)
(br 131
(k 6 8 0xeb0d0873ee5b113e42e8f235c744591d4492a19496bc52305090c74ea44c4e9226b94911438911232d4343fe568dc760a7b)
(k 5 9 0x529124e8a52029d3585287bd6cf94ecd507130834053aa727e3e656fb))))
(br 83
(br 142
(br 116
(k 5 7 0x4cc83891a5dff3f20a83b4c14b053fcfe549231b)
(k 6 10 0x234a92744b89d2444e92e8d38c1c46e5e41d253c848c6e0a8f26283840e7a9d7c87975bcc478e6174fe26d1b3c93325f0312392a0ed324aeb809064bd1320e8dc15224c5070f24f53af93ade699))
(br 134
(k 5 8 0x4147b9f282c6c48656759f282c1c41a031120a1549d1d6f7808889d6f7418eb4152299)
(br 78
(k 6 7 0x3cd3520e7594b251d6564f752a6b0127a514a592be47c94a40c878f37b8f3819464a3dd033e459eee7cbce7b11)
(br 70
(k 6 8 0x1e674ca4819ee7993f08f3f90b3187c447b9013de22748f70fea53ade7350799d2a53f9074892b24483c3d2f05)
(k 6 10 0x3e474c54495e674c1442911414ff3dd0646c4c4a595a3675a3c959568da661e2228288f7c9fc3adf28520a254857c905529b5e73d)))))
(br 85
(br 116
(k 6 9 0x22ca910679a6420af320cfe3cd16a527e25df6112f382cb43fe5225c8b888fb3fe6a3ee5a4fc972960a8d2668da7e27e8a97423e368aa960a11f3346dff1d)
(br 121
(br 63
(k 6 9 0x44495d2c0798ea74a57ca233d2623c54a2949911243e729d7cc4c234992e9f25b42ed642ec75124d44944d968db594745263a49e6a4dd3fac9754b05)
(k 5 8 0x8289fc15a71f13a1134ebe50220335414ba4fd0f88a1c7ca0a8e881cdd168f))
(br 136
(k 5 8 0x4dc4d4f2061fdf73f1132029b3f92eff2031f097809061f76126cce9909ba960a45896a552e8f)
(k 6 8 0xeb2960220693c4df22960a7f23a4f44494b053f90f20b3745a3c3ecbe41536414ee254879378ec151f1b))))
(br 82
(br 71
(k 6 9 0x3ac82a328ed4479a0f2d0f34165683b4c25b014452a4451520f1d74834d2b2b82d8c8d9d626c4460682c6c4052aeb3f8445e69511179ba4222f31e71d99c15173712d495114065e9d)
(br 76
(k 6 9 0x1052371d24483a2ca08738284d8e63d9e94b3cd1f1058d9fe9b8e87ba047d89b1ce0b1b968834e9fc96820e22f723ae9a2895c1487cf4a5a3f1d7f93a97)
(k 6 10 0x474909117fa370512e3fe3a08d9dd277fc74ea1fc978b846a447f88b9ba7b2b1167f84d9fe371d82ba42049bbc4fe2066b3dd3a0bb3710744d3a3de6e6f1119b85f27420cbb37899fd16f3)))
(br 76
(k 6 10 0x8a9d6fb222869fe9b22a75a0c1e7114065a1fee98e8f7868ff43507829dc20d014e88386a1c8e93a1ee82cb482c3474c74ca1d2ff20b0d3a8e91d3232564b49d3ddf71104ae7ee98e93f82bfcfa97)
(k 6 8 0x10d026e7e8dbfdd31d11d2e89722c8ea5a9338871175e61266d47446e3a7508dc752645975d30509313a872e89b20a79a2c3ece686a1cd311)))))))
(br 130
(br 82
(br 155
(br 142
(br 116
(k 5 7 0x770fe54aac1bd5f2b07346877548a727e773fc6c99a36548b78a9e223e968b)
(br 96
(k 5 8 0xde46c8b3aadc4790727234aea8250d27ac974a194323556458a129c8f958a723e3673)
(k 6 8 0xb741c29d6e2da9ecad1f1b0f3849e20ee47aad2b938478ff4124e39d663725039c6e7a1e6c722c3f9531b3b88f8fe770ce9b518f31e72b46e4e99)))
(br 121
(br 150
(k 5 8 0x1fc5b9161fd32889f42acef1f146638774acc73fbec9587f4587d9cd8e8f)
(k 6 9 0x3f937090fe1fce67bc841fe4246c8b236733de8aae9f4516223a47db0460ab67bcbeba3c4f71ef6d9aa341dd461dc448ba7f5593346c95c9d03478ab22c9ac6cfb4ace73d))
(br 149
(k 6 9 0x1113044466646d07444b78a9f48aa4a4cd157488d60d7449c6d4188323d162ac93a3cfe444ab2e48da0693a3cce4551b39cf44d87f5b87f305f62dd5f2373549d1f2d)
(k 5 7 0xfb16e1dc8ca0d554688d91f1f02e9fd82fb96a4444cfb9e84d917131326093588bee5b01))))
(br 144
(br 142
(k 4 6 0x5d5b9320daa760cac95a3707)
(br 150
(k 5 7 0x47c3c60e7d8ab8fbcc8387b8f92f7dc049989b1fc839e6972de3f2b)
(k 6 8 0x11f3ec789ff2b1f63cd15958fb22b2b1a6498aabfe6707b69f479a3e25e93bcdf622377306562024bd3f79bec9f9013ce670710799caeda8d)))
(br 45
(br 125
(k 4 6 0x8d9fe91063cb6224b5830123649d8ef3)
(br 143
(k 6 11 0x3fcab153172559dcc796c04286a7559370f099304d32e4c797a4a26669aadd31d07bd6c9b5c899a4e7755bcc4d9222929f9dde71b)
(k 6 11 0x1e72f50c9291d7490f0e984c751ba1a9c79982266c108d264c197c744b69693bccd60c780a1e994444ca1f1b25af33e8ff1fcaf46c53c3e8649c99c75d313)))
(br 177
(br 23
(br 125
(k 4 5 0x7f8acac5ca7b2722e8fa4f2d)
(k 6 9 0x8d4b667070ef1f0d31fc799de3eab1019787bbce3e9b15e4b8972bce63fc7fc1c7fc447fba50631d3643d034548fab628a7d8ad74839d31d036ba5421756e87cf483cb51f2b))
(k 6 8 0x46d2b23629248c6e3e7712d99857a4c46b3c239d27f95a0c87a361fe56236809e67f1be3e9b0519be3e4ad2d1e61bc778dcd59e24493bcc96c0493a0cfefb))
(br 149
(k 6 9 0x29e63ccd0307f9e8c749d1ac10a92de6620c8ea3e4eaf1e68395f47d0747a064f51d27a41ce93ed162a20c4a9728f93b4c8392734d1e34d560ff115c8a7bcd8f2d)
(k 6 10 0x4cd270b71828d99a4e23e89a4e7729e26e5ec796c0428c69a067b26c9997a0e4cdd31d11334e5a7b88fae469aae663ee4e8192d49c93bed8ef3))))))
(br 70
(br 96
(br 85
(br 127
(k 5 6 0x5156521f2910199cd4aa901a291fa8aca46d43596531d)
(k 6 9 0xeecf1fd0f0ee3fa3e47ea31d16d9590f9690143e7a4ad1347e3a47cfb3a42863e87d0c975904bcac808975cc7c87c4e662671744d2743d07350fb47de649c47cce022567db1c8b41a1f11))
(k 5 7 0x23e7720c7f92b399ac8f0c7ad9068991b9ba8431e3e838c7285f64051ea3))
(br 131
(br 141
(k 5 8 0xbe5396e45aa44dd165196e53a4423ca7acc3c2a2749bd531d)
(k 6 10 0x4b48b0b729e562a4b97d94645cfc172458d713968f19f92d23e47d14869e33f95b4c465213da560ff39ac4979012f99e7faa516256b10e945aa445a56b796ccc99a7e14e29d5359959170f))
(br 103
(k 6 8 0x11d4048e9462569e9743a91687c350b1b1525194e2a43890a1c8bab99abcc4ac8dc755611b8ea57593795905d50a45099a829d220ee53ab31b8eaa526e9)
(br 159
(br 125
(k 4 4 0x1111d29123e445272b222f3)
(br 149
(k 5 7 0x7f1d279a0c37874a231f4ba6c284a9418c71ad1f4dadc564a18d85f43e221fc86b4d6ea7)
(k 6 8 0x7b9d258c8dc750f86a6c206b746c8dba63a46e1ea709b88855c75d221a849370f8d84dae417e222eaade71f)))
(br 75
(k 6 10 0x4050f25e9b21e2ad1e4dd0c5ba228785ba1f433a5e7131d2869362e4b74794f2b0b129d3244d2b5b823e669388f2de5b2b266969364794f1d74847ccc4c85f23e6701889134ac89cbd1f3dde75b)
(k 5 7 0x3cc78cac2a31b49d567f23a46e56798f32de22256d374aa423e3a11f1d5096ea3))))))
(br 150
(br 121
(k 5 8 0x3ed1f07db3e2246cc72e932a911e23e664fcd628c9fb4c44ab2978faac6792eb1)
(br 128
(k 5 8 0x991823ecc74c91eaf23e182c7899f6a31451accf88aac51883a8cbab9)
(k 6 9 0x46c74bed0715634847a8cab2ec7c24e8f88a0e608af34ca949dd21d2690c723d5e33c8f55975232b03fa64c195a2646cb9839078f8ab25683ac51f0f)))
(br 158
(k 6 9 0x95c44c11fe4ac55c7e2260867a6c9fa9e362371f22a7c982304f938cad1f0f1154c847c9e4a33d15888b960c044ad1b538b1478b15c8f90d38f90f3f25d56f3)
(br 62
(k 6 8 0x99c1c2ea4483c3ca2a42f309b1628f8d8d326667aa60e27f2179854a2c7f25caf88cac879331370f2264fe56838885891557cadd22233f23288b3de75d)
(k 5 6 0x4ad2512757b048aa1248ba41a65647c55d0e1e80c444dd4e5488fcfd56f3))))))
(br 134
(br 131
(k 6 9 0x1a6579ac2528546857ca4ea2bca74cc84488fb9ca1e870d37c853c0e3aa321e15e879a64a545759944a5d669a15061d7553e42367e879a6465d681d94eab1)
(br 136
(k 6 10 0x1628f09b29d13496067cc743ae8a23eeb3dd0349e4a25cf915643bae6b010639ee75d1525a18759ef4342857c8d1328ef73d8fb49c93bad1e83)
(br 141
(k 6 9 0x899ee518789eea74088f5889b1628f3acd412578a06a35391f1d1ee28a9aa3d621573513553c7546f9)
(k 6 9 0x4fccf1f65153589be44fd2333e3a13f3aca452d4f1d4ccbc1f2b1418879d67bd0d4e4748ec7c7c8f140c8ba06eb8ea9c7c9629b518cf3acf92c51f25))))
(br 138
(br 142
(k 6 10 0x2dc1fd4e4045b88b69cdd1e41c3f9365bc04d72f182958ff83c8433d034d8f94063e11eeb46e0ea309b5195f5b92f46ccf0d619d36a34c8b714222ca33eb4d83130516568db4e0ee9)
(br 150
(k 6 9 0x11e1f4559ac9ba3e5649cb726e3ef90939ae564bc63a8e3e24e992dcc189c04888d38bc1c8da0e31ca94d62249df2fb)
(br 158
(k 6 9 0x89be4fb047a8469c5c33aadf32b047c5cab7c9fe24e9fba5117da0c5591e23cab7c9137fc3c26e2260911aa911305f63ed2b2325188b2ecdd1f01)
(k 5 8 0x89d05252567dc44e912b3fd0f979d2889073fc898c12de56f90fb4ad37b488dcaccfaac46da7d))))
(br 116
(br 127
(k 6 9 0x12b46c8da6c25689a6cce2a48d2ca2c52d332271b3b91b4ae4e75045a36775491f52d6e47e4e1531b4da644fe561dc8d9991329e36ab)
(k 5 6 0x1334fc9b91f271364dd1e53c6ca19271ce6f090a91e6d3a28d30cf37aa63707))
(br 81
(k 6 10 0x1011177c92584893bce033723679901496069b0ee1de123cd177c8495563ade67745c1566b99b1e031f19e8f86b26e0652cf140c5b9dc9b8084dbc5f31319e3cd09ad9011dc9d4dc8ba6e8f75a3707)
(br 137
(k 6 9 0x16722cc1083a0a646093267c0c638cf8dbcc52d5e264c1638c790863adca592ec19990730607011e66988b3cd6e25c339e6b734c8dcdd42f914b46c8daa49b3b831cee995b8358fec708b98c3de6f1)
(br 53
(br 144
(k 4 7 0x18343078a64c1808f33fe232b11a4e9ff07)
(br 151
(k 6 10 0x31c809fc26d8e29cfe41d5e451e68194e3acc78f96c60a0e2027fa068f41cea8b93208d2067f2ec0492c25e69d)
(k 5 8 0x156f926675a4f0112b49cfe45bcc95c0c405114cbfc888ab609324ac75c7d2740de69d)))
(k 6 8 0x3ad2645c1c3b8f640cf33fa9c8d881cac9634d070fe69bccf63c5071e33745822e023c4769d20278cddd68f2861e653c0479c46562aa3ae87092568d8a7758cf459760f21))))))))))))
(br 105
(br 131
(br 94
(br 81
(br 117
(k 6 10 0x5cd2ca3a83012b21ac5c8fa7f4a87d1ad1f52bc44e5171d17247d0a4dd3f1731f80c94204f13e878a9480a04d615f3741c544084967329476b30d)
(br 87
(k 5 7 0xa2c8de26b0ad4048691f1d35d2c474d623a6347c6c8988323e3b0b)
(k 6 9 0x46c8f21a8ea2a23d230911d3e878d3cd642d0647a944fd0d52d0ba793f20c96b913185a1c0f1a79acde4c42c95a4dd4757c96859f4ff13)))
(br 87
(br 53
(br 169
(k 5 6 0x4948312f8aa1aad22a8689745438bc68b2b09723dfe25c9186a4b39)
(k 6 10 0x979c98ca4a832b4fc13b2525eacc3672254b3a568f8a89d3fd2e45495d15e36908ed55599f90ba78910e29d256964b0ad4b896bc5224ad2a61))
(k 6 9 0x25c8f11f1b0beeb0965550d23e1675a0c264913e91221a915c878a448ea1a9d2f90d41882ae51e7b))
(br 91
(k 6 8 0xb914589a4489a5c0d67d899551063ec5448c15fe9907fa2c3fa0e4222c5ca0e262e48b20e0a1fe6154cd6a5)
(k 6 10 0x10d1fe75972b12128984a9ed7223e8abc50d7590d3ac8b7fab417c8f20c7592f89a466b789237c8b98e84b0ff35d4e2a53e0aa5))))
(br 91
(br 86
(k 6 10 0x528792c57257a272512914b35a644192645ac5fe1d52911135a655e22c42d0635916750d645a654b1512b3a6522e4ff58c343586b3ea5e4c485a86264aca2a2b3715f29435d31d)
(br 90
(k 6 7 0x899337fc14828738495e41447bcd4b2d0934147557c3497a265188f25e90a4cea0e7210faa37983fd16499f495a3e0b1d)
(k 6 9 0x11b12d514fb1323aff02fa4c73958a98585d3dae496845ccc99c845ccac8d12b5c90b89cb60a10635c8422e6ee922251a64486968d87346cb99593f11eb985c144593f358e99b8a35cbce3aa5)))
(br 98
(br 87
(k 5 7 0x7592cf903ad2e8b114148292b25a231d12d43849ab62e4760aa5)
(k 6 9 0x244738e9d6991d61d70d1d71d4688abfceb4cab4789112b62a44e0a56c4ec4e3aa509c9d28d2663a116ad079a74d63cd16414e71d5290d08d89843ce69990c75d6a7))
(br 90
(br 87
(k 5 8 0x950d69d28c4e88f9688f8ea944795a2b62a15b174a65a3e456a57298692b8292b45c47c163a93)
(k 6 9 0x45cf344c23e0ab908f8e88f79a9480a1c4550d474de23aa547bac8aa0a2e488bae1a296eb047c1447cad7252dd69311622c6b7990547a963aa7))
(br 92
(k 6 7 0x111294b111a28d4b1d1293a95a29d1a28c429464bab5630d12b2c65a4ac4bcb44ad2e47c754a21a8e97c7b095d161a87a9d1b05)
(k 6 10 0x1fe758e91aad12d1fead8a9133a4909217f8993cd3a6b13224c749ce2e1d29d79a9c1bc37c6c9d3e84e9bd0647a8e3a3fc47c760aa5))))))
(br 137
(br 91
(br 82
(k 6 11 0xbd47485ab444874a3e7f56aac8f8f14dd16a722a5e8851170b5695f3fc23ea7a355682b1c8b8e855be45c95685c16566b23a2be6e40c85c1572789fe83)
(br 90
(k 4 7 0x23a829163e51d5091d21b01519f4af)
(br 94
(k 6 8 0x1155142b47fa0d3240483519f43f9464152eb913220c454759c9ad2eaf125558854145cc950628cee91)
(br 86
(k 5 8 0x4345894b8893176a144456986a6291d1491c9442d062c4ed4b9160d67d2bd3315)
(k 6 10 0x3a50d14e5492b4b88e9ad82b91464b9f27d15e12e8aaa44ad1da28838a860d14eaa10d63fd06993e8496627c9824b10f3b9ec60a2c53aad22ed)))))
(br 96
(br 83
(k 6 8 0x415da911daeb0895a93a5689176aac20b6f3f93921cb98787f43eae1ac9b9034ea2e5e105959fe36a5)
(br 85
(br 59
(k 5 7 0x494809f27faf4ed11f3a51b050e9879058f91d415feb5)
(k 6 9 0x20a8ea343b50587a02415228909cbe58a4543fcff1d5287f76a848091d3b5157fab41ed4a24a82c0d222035f3fa3e47501063a963a8ace5fe6b))
(k 6 8 0x8a9f282a943b4bd56921274ff20c7f9ee3dcf922aff9c9ad4a970b931c405322f4f6778f9054553920b1d0f75eab48fc04fea3)))
(br 116
(k 6 12 0x1560fab12ae2b0522aad03dd8e789329b56882a354e57853c144ae0af15282951a2963b0555b144d93a21a4ea6caf5889d5290529556b5)
(br 86
(br 82
(k 6 9 0x7f31ca31e2af29c4e4feab1ee29cab136c78186b1fca724af77896c31d364590614197a73154243a9034c90355c44ff370bd3f86b558ab28d8e31d5f0b)
(br 94
(k 6 11 0x759227f07791a2a0f748c9447e7292a5e7f75a8c8fa1e7fa4a8d87f94531486cbde32311715379010ab255d68acb48abc4fe9b1362569b8a8b3c25013c44e5230d75abc97)
(k 6 13 0x8ebfc4351d3c646758eb5392eb91233ad4e4a5114bb1488878a229b9190d4bb1c1d675174ff8e89726aeb469da26c3fcbe8d25c5abae22ab12e92a2a3fd0112f1162a6448c4e5fe973ae1a76a2ab1)))
(br 81
(k 6 8 0x1315ec9411f3bc957a910f98696a08586bc420e1af95ece44e94a5c84da944d8a746956f95a8a514a8ac1420d5e26cfe3bbe57b1d0f95a87cc342be462bd1f75cd4434fb155e857ad62301)
(br 76
(k 5 7 0x3ec144d8489ad5ebd088aa53611a3fa6d562ac9d4bd1b4454ec5)
(k 6 10 0xb529422a4b9590f3baf43e58a52962a716a29c974157225d622d4c75284bae44050eb503b9371d25a99a3f015a88097c9b62aac3e58a2cec552abcf711)))))))
(br 143
(br 77
(br 94
(br 121
(k 5 8 0x90a4a4949095126f25accd5d68ec0458d215291b2acb924238bc67f05)
(k 6 9 0x13580a1af709abae02a310d416572f21a146eb848951d691bdc23a779192375a8e024fe0b2521209f4abb5157f93f13ea54560b1b))
(br 92
(k 6 8 0xb5222ad11121ef38e92f46c3cc461a8d075c355ab1109928a38ea945a9623cd1146892cb51d23a9fbcd4b05)
(br 90
(k 6 9 0x3dcea475e71103ec462b0523a3cce9828691d622ab2124066a3ce3a828eb4c51d1d68ed750988a3479ac47b9fe445e61b52d4748d9617987d235d34910aa74960aa5)
(br 98
(k 6 9 0x10a8d23a9920a7493d4b51d22b054caa4748794690145532ad1e64aa0a3cd0574aac445e67f8a59e7117b83fba4f33fc74c760aa5)
(k 6 8 0x455da991fe8889546d1182a9476a0a889053b5d2ab1d2889da254e9558ed25e74c751a44474c7525455323fc92bdd4aad)))))
(br 83
(br 117
(k 5 8 0xc123c80a8c2768f52862c05332511e265471110d84c6c5a9016291128e3af3)
(k 6 9 0x4050520ac53045696a23ab523a48b060b091117985b445ee848ab1cc13e8f16e8d9ce762448d23e3a5b82a945288d2d4a58e85b9573f48e1a1e69fa3410a5b879e68ea960ab9))
(br 71
(br 117
(k 6 10 0x55c448ea9451bb4528ab86ae410d92c7479a5556c50fa21b29051ae6033524a51c74a58b951c455621a23603351e692c748090d1f45fad95b928f73ac453e4751509f92c454ab5)
(br 82
(br 130
(k 6 8 0x799ac56d3e7b163ada2aab1538d83a693159d8c71fe4b4f6476769fad93b5149dd2460a543ea5a8ea7ab99596c9388ec244ac9dd24d5498d93b4749dc242b6c7aec9e4b0b)
(k 5 9 0x93c9495c7622f307b88bdc475d24b51d78895093c9582e976c2d09172979117b92aff))
(br 92
(k 5 8 0x2230d2f4234bd55c142361a405094357a4460a9716a216f15ecc45a8ab2d63a2360ac1)
(br 127
(k 6 8 0x88a7c3dab4ab1058d90588956b525e8daf44bc516b6f7768918292f2024fc162ab70bd8a92f8e9da2369f2ae0ac1)
(k 6 8 0x16eed23692af44957b0520b1d17a76cc424b0b7689aaf51d808bd2ac5ec760ac104f8e6b511ac182882a4446cc14f9cd7b09)))))
(br 53
(br 91
(k 6 10 0x404768a10fa998e882a66020e29756bfc3060a5191d10abd09fbcd1b054bae4888639e31d8591d828ed4151d7f91d4248ebfc7991305a48852264a1e71d12e4fde68ec1572a5)
(br 85
(k 6 10 0x11b56876c8480c1582ff0859feed569d23cd7a2f47fbb50560a444761682a127f92e304a31fead63a9446c952449756846c1582223015188ec05111824bc15e6b9)
(br 81
(k 6 9 0x404608974957a910f131d5a42505a48ad20af34a92731e4aa5082a033f48c4067279a5d7a41425e0af352ae4529da2956a5c91b2162e61b393cc9fa73011014a90a2e49d48c957aeb)
(k 6 9 0xa5bfca508ebfd053cd4ac12c4808c11fead979e6bd1094365e4158241482ac4a58891d14aadc15e6b9))))
(br 117
(br 81
(k 5 8 0xed2e44050227e22b52120fa48c349ac06720b99ac05e6202b917286a1276a464abd)
(k 6 8 0x4445ebcc475115a8f7494908f14252b1b1e2f35ea7c3cd7a2658a16b1146cf33c8ed21276c6c629015ebcd2aab))
(br 85
(k 5 8 0xc113120b5b888c156e36ff0ad4b8b72b4c13cc25de64cd1b3cd8305469251015e95b82bcd2ab9)
(k 6 12 0x7392a22425d30b3cc8485ec145ecc5ff1b2127f9ec1edfe20aff8db04848ad305fe5ca5c3fc56d1260c163611d7fad4ed416160ed48ba454c14f6b711182882b04b71253daf5221253daf572a3)))))))
(br 149
(br 77
(br 121
(k 5 7 0x5654b2505abe4d71d06b8ec0427cb15a98a484e94fe3b110bd14ab58e897a7e970f752a3d7305)
(br 116
(k 4 6 0xa58e8a587c143f888c54ed98c0c87a1af7)
(br 86
(k 6 9 0x1d4ed0e2bd087a2a7988c049895f8e898a2a939791113188aac993c915262ed4a83f8df0d58c0c2633b26329129469625ecbe1af7)
(br 76
(k 5 7 0x52c14ed23a7ca0209f8dc760a88b148791d828678a83589f629cc8f9284c562f941636bd)
(k 6 10 0x27d6a794143ad8a5a9722549f5ea0b1b1f216a5ca4e060ea4451ab507cad4ed92881ad622ab3c9111f2494718ec6e0a2e4a52f5ee8f)))))
(br 83
(br 117
(k 5 8 0x45458c345288ec0533252523b5177c89980b047ca1a47c442beb17cc6c5a98a18b1d80a22f3)
(br 92
(k 6 9 0x1e2a52961e6a581a031d1114288f5a8f72dc3caac4a606789ee8d206b156c348688ea4d8221e8f1e697469112773d18247c754b05)
(k 6 9 0x316072f41488879be67a223038a903305da21e81bb51522a90c167625ef913d4c9564bde70318a5b983058ea9456932af)))
(br 71
(br 117
(k 5 7 0x12a9f5abe4929820754fad623010b588bcc87a1af7)
(br 87
(k 5 7 0x10105b24e475d30b5283ac6d0b8ac14888ab23b2f25424cb6156bd38c1636f9)
(br 92
(k 6 9 0x11d79c445a8c18e97b011e24b8b724cbd2d45ebc6627bc34444b52f5564452e11d46aad8205bdde667b8f746d0f49eb65b12d92c2d4b05)
(br 82
(br 130
(k 6 8 0x1cd3b12a928d7270c7af933a787f3de76444e920c74a544f6d3259396c8aa1e3c63a16a475825bba4b4c964f0b)
(k 6 8 0x24f032062f9159dcbc42dda7c903182f98aa5493a1e4951524e60bb4939e31d8592545606e924a87a32f7))
(k 5 8 0x16e55c14629841eeed5b95652cf75e8a92dc3e51b4957a216bd60aae0b27)))))
(br 87
(k 4 5 0x3c482adc454c528a78a960ae9)
(br 91
(k 5 7 0x8e90b43ddae910d93c143de1a5ea0ab90799d305a28b120679ba66e0fa4fd4f35c1572a5)
(k 6 9 0x7b87ba0aa560a221ee82a95d2295051f22e60282af5e6970f93dd05609115144750560a0485a229d3c5e6404f1434c13cdd69f))))))
(br 155
(br 77
(br 121
(k 5 7 0x1035a88f5ec2481c4440d7a4458b1916a5e98b01)
(br 141
(k 5 8 0x9f5ec242b64b030b9314b58e8474be8d5683baf5462b5630d)
(k 6 9 0x86bdca31fe1625ea2a91ab61b2f21a294bd2c4a322a99918bd2467694a2949397ab47c9da52a3e072515a3dd017f9091da62bde461e487264264f258ab45296a2e4b5438b92d4ad3ca3e0711)))
(br 65
(br 117
(k 5 7 0x10d42d7aa3202c1047a94bd5195f2515a22e7f5e98af3)
(br 133
(k 6 9 0x2f4c10ed9290f591156082e64af352a8c496623b54a14a295dab78aac4629253b582f703b51d4554a9f6084cbb449e4a4ee2a13e17e7ef38ea956e3b55ee9)
(k 5 8 0x4045296f033dcf30b781ba43e4f75196e79931455d24b0a514a294feb7819fe8b)))
(br 83
(br 117
(k 4 7 0x80ce48b9ef2511d848ad484a32c61b1b202f3)
(k 6 11 0x15a9dbce4b03125569db1108b2767f81c54af1115690111a58ab61ab9036bcd4a2c43fa955a404ad8a89f2b61b0925e519d20e99da2e46146f98d8c12d4c511174a95e71d))
(br 117
(k 5 8 0x3cdf2b511d5aa348ca94858638dabc9c88e94a76c2e4a23b3d8d8b51594651d80b15e6ab)
(br 85
(k 6 10 0x13593a3ac13b414aa3255f31b14a425f2f30b92952a43c0c47462c348acf622ff11d60a2a295e624a8aa9606e9)
(br 69
(k 5 8 0x42c5a96e27d7b091ee8187bc943b64a8aa3ae985a944bd6eff)
(br 133
(br 116
(k 5 7 0x7698a5acc457c542764a8a93b49dda1e63aa7e3aa514a76a3ac1)
(k 6 10 0x49460c744fa3a5697b1522218a5a94a76c96b2870992f4ed1e631ddaa592a5452a6a295da4461a27c0d25b1cd3ea592bdc8a901475823057a3cd4aa3))
(k 5 9 0x10321af711d2f61a26a3a63aa584a0609539ad4bd17a91146a512a518bd86abdf31b))))))))
(br 83
(br 167
(br 121
(k 6 8 0x4647c82e67a871729d52c942964a26681a9633050c52d4b9918c5275822d5f21ad0507387ba54b1d)
(br 129
(k 6 10 0x11d0ed264b12955b2511d4e9724c4abc7476c9556c115a3b50548ba447420d4b259da3c609254352245d5b2f)
(k 6 8 0x41456cbc15a6b868b9494c18085b182839dc5c3a44154a8b1d2ab479052ac295d33b5bc3c7495a5ba127c84cc960323)))
(br 134
(k 5 7 0x2b478a5f230b1569d22e56f0f09f4d9d62e4af3191d26c58bad564760b1b)
(k 6 8 0x2bc87a0b1d25e878af8dc2487a13311097b911426460b58ec163620b1d1624389ea1d4b0922276bae1f250a54951d8788aa9452c7612314ed7b84bde6f746e0b19)))
(br 121
(k 5 7 0x12f4ee4a4bc6b8ec0c7882d4df1d818b984c8c558b5949722e5ef0f)
(k 6 9 0x40c3b5ef0f1ee1397f9ee40cf748d72ad86cbc8787cd645e962ed15a3dd1ea511d97a4e0621b011624357aad2068098e78a66472510521a63bde1e91876cc47696a58c9606e9))))))))
(br 85
(br 137
(br 87
(br 116
(br 65
(k 5 7 0x9d3344254a42582295058ad5c3048b3099f0f1da4d50952861608a5334a3bb62a3b59f33)
(k 6 8 0x2944953a66886bfcb32b18e4d8c52f467a743fd12a52cc746282c9fde21135b20a76c54cf4dc3c4e94a91))
(br 96
(br 98
(k 5 5 0x93c14829397ccf420d4b2d0d620d4a415123e5431d)
(k 6 9 0x439064d5228ea845ba24858fb3b64e8a8fb9c83f91641c744194b8ea9eed50a944151d404d60eb0547512b50a1c9cfb489274e54a2026b3ed12bd))
(br 91
(br 124
(k 5 8 0x475250bca254a2256a6b0895e96b0d272a111d8891d92889113371c672c5)
(k 6 9 0xeacd2d49ca22c51015e83c63a895a87122278a258a76d6c41542202893596142506a523a9ca021e280af4ed868a5509254e58b15))
(br 81
(k 6 10 0x14a5a99b391e27c9053e63a2d4bd2941f3335a92a5289d4364f11809ac828eb869338e8952944754acd888759f2bd26a2ca967283)
(k 6 7 0xf94e94acd12b404d61d536b506b226b603d99a0d4a0892cccdf2c5047542a56390f0678aa847ca6d9a99)))))
(br 103
(br 96
(br 82
(k 5 7 0x20a8326a8e91d82c6428d070b23a768879dc81a0e0a8d0a11ae4e50e9621e775aa727f)
(k 6 10 0x5f1ac830ea87ae49d024672f99a824672f992a2aad26a28a9aa748d224aa454a7be4a893720d1b0524b03489055cbb4445124991a0fe9320a9710f82a3572b5))
(br 90
(k 5 7 0x254972022263aeb28c0d3114a9260bf352868dc751a2543fa4c4066a8ea3572ad)
(k 6 10 0x2741fe364d48dc55d6ad09b7492a4e88ea6a8321e9ca2aa58f9436369b5688ea8c17480ce4fead52b1c4a849606ed1da26c9ca368d869fc434ed38a5d5ab9)))
(br 135
(br 83
(br 96
(k 6 9 0x26a76ab4759052733543af48ea2a22d6e23a8ace4fea520a8e90120a3e63b433f96e47c4b916599aad422dd6125414da8b20c406727f52879a2d0ec5)
(br 91
(k 4 8 0x334b9244f2244a58da127f1223a54a8b)
(br 121
(k 4 5 0x1e48309abad7a770e95a8f93ad8a8b)
(k 6 12 0x8db14434c54593a474a53c4ed23e8698aeb9284d5d67c84f43876a6aeb3e4b67905d434b59ac249da18eb3e476a6b0d8dab48296a315054b9254754a18b1d988ed22e2ae9))))
(br 59
(br 116
(k 4 7 0x895e8a3d959a5acc482b04768c18ea0aa5)
(br 121
(k 5 8 0xa514b1d0eb1fe6a7c8a578af41fe6a14b1d789357cb34a18fe2e63f05)
(br 96
(k 5 7 0x2d44e54b1d13a5a9015ecd49ac949aa4aed142264a18d8a52347f17252a5e8705)
(k 6 11 0x19a52b1c2763a3b52a4752d528f95a85abe45abae6a1f2b50cd7ccd48ea5aa59c89a90d76bac458fea59287cce47cad49ac3636ad125136b5988b57c8ed49498c854ab7))))
(br 77
(br 63
(k 4 6 0x11b9592581ab43fd05958a54c51581ba4f3)
(k 6 9 0x2942f915294cec715a799294c5d2970ad3cce94b8991f2ad11556c3482ba58f5b1d24e96e09d9cab4f33a52e2b452a2ab722ae96395c2b4f312da9ba52e454a52dc8a9157cab482ba58f1f))
(br 65
(k 6 9 0x103314f33a481b0445adc13ae922a4d5f2ad10546b050e2748a9827cab5224549c9334d686f966b1c4d486c943e563395696e1f33960909749e67f)
(br 121
(k 3 5 0x9ab149722cada8ec7)
(br 116
(k 5 9 0x3b51d4151a2958a3fced38a5c4158a3b50546a1c5a952494ed414a5a886746d8a7f)
(k 6 9 0xc50f64590d4d49ab150e54450a1b35314fe294ed23a5054a76bc64a0f1629fe36ad26a988c78f8ed41512454ed415422367f1f282a1d8ac1)))))))
(br 127
(br 141
(br 142
(k 6 8 0x14e5b0d64d8ee67115272f90b5abcc60624c44aa6567f0e914a5acc4ee0b5afaa25953a2c17c7719a5694b39adaae31512c7)
(k 6 9 0x41460cd51505f3f9450fea91da932c82f974b533cac528f9668cd8ace43b66a26ac12260a8aa4431d111f2b54e66a4e62aad))
(br 129
(k 6 10 0x4648ea623385ac753b4302e99c718e8a5a66a545494a3b0d9cadc4ae0a8690d3166216e5a98b1d7cc44436562570552a62e91294ae0a4e62a20a6b46449adc5288d414d653d0c498d653b163ac1)
(br 99
(k 6 9 0x41462c7521045c754a6293966adc4e63a1f33513b1d99885a2e2aad095314cd2b49d4b912e9090a963a2360a2b62ac1)
(k 6 9 0x88875749153b51d315832113a4d58216e9898b110ed4151d5b8b72fba6564d4b707dc5672c120a66c44889da9aa0a24460965358eba51733))))
(br 143
(br 117
(br 59
(k 6 8 0x28cf308d86ab41f33912f0d569013e5e6bd15a1fd27235355e9dac123a1131d223015191d4048d6087ccd485a6a46c455ab5)
(k 5 9 0x23a1fd5a51896ab4a326ac19c89d15ac1889e76715a304970c5546d66728e72445e717))
(br 99
(br 86
(k 5 10 0x2033943480a953112d80b049ac548aa6a928182a5439232528248cd5159c88ad2c9ac6e1af9)
(k 6 7 0x4148ab348ac34628cd8a9e23148aa949ab35f3390cd295e230499adc6687752a8df31d04ce5aa55b8a5316223158301))
(br 141
(k 5 7 0x4883e61aada99fc3e6724343366a86be55a2947cb35e677)
(k 6 10 0xad304b73cc4745698288c043353a60ce6661f3430f94ea13113a47ca86c12de969715a8096e475394052e2947cab5013b81ddf31d0b74d5f3390b9294ef0199844603530cd7c982529de4ea3))))
(br 63
(br 175
(br 121
(k 6 10 0xa503bcb4538ef215285f1dd9b4b17a2f44d5257ca22c552852a6b094445abe59b2718a5a92d2a2a4c74b552c6c5e99a23a9abe58aeb)
(br 141
(k 6 7 0x454ed1230d22a869153b50d7ccac5a9351225926df22945926e071d22a305153e56a3c4f945453bae1aad)
(k 6 11 0x1091e22b5f2446034b0f99284355af921b0188c9c4768a84a5a3e501425821f6ed4347d8ad86b3622eb2121f3295689d334ad21a75294b51f22c936c588852bb50d253157488a9f32b09b7cc764b03)))
(br 156
(k 6 10 0x50d9a62c44336224a62afb14a96bc44d57a2228725aa562c043054a31ca1a4f254555a21c9b5a851a957a3cca36685394b35a949b1e68707179b358af9)
(br 90
(k 6 10 0xe93043c4f992a223e5831d12788c043c5094568e9a90140e3a1b497212c188925475357cab42966b29e2ef3)
(k 6 10 0x3e5013b4819e31d2032d20a40e3a56c94528eb213314759a14b0349d2d6283bc9c7dcb55b1112e3362a40d4ae913775835a958ef31825192218b113a45460ac18e911808bd24a9a8a596b15e689))))
(br 129
(k 6 8 0x1ed8b112221664a50a1a475254458aad1054946752a2ae924a8288aa0a91296321431d4151a31d8ac1)
(k 6 11 0x1278688b62886ab445b162252c3e5052ca9686cad6e14ac560816f2b4760b3374a5c7c88295a6294b3333820e0a474cd7cccd6e0f135d2c35c9de6c7))))))))
(br 125
(br 121
(br 102
(br 130
(k 6 8 0x13749c8f24f4f149529417cc7c1b4ce2e4714b87b1b436a1c38a5c9e47c528db21107273f91f46c2e9332112d62c44bf3f)
(k 6 9 0x10b9fcd411e3fc9e5af910b9693f49d1b9ac243b91e23d1647d2e4dd4f639351368f8d88fc8498a9e3d8b1ad54f74cd43150e4dcfe18f0b314bf2d09526c4b9c56a22c7f62cf67f11))
(k 6 8 0x93c2427f0b848a593893c048da4f099aaf44f5f2c52668d9371114fccd1b0c24bcfe12304bd18217cf95ea44b911e25cc72f9214b53d3fa964f05))
(br 116
(br 102
(br 138
(k 6 8 0x46d3f2bc8d93346e56b1819d42af316728116312a47d3e5647c8f2c67f56c4441883106992441ee9eaa85fa3a558eed)
(k 6 9 0x46d031da88b1ca789a90b76c849a841cd5db19256568a34a8c72bd07119f9ec2f499bb6328489fcae22970af95a062be3640d1b106af8c93f15e3fcac4fd5e83908998af8dcd612a5))
(br 132
(k 5 7 0x25e6abd25a52448ccc834691b20d7b0516a5289bcd55b15)
(br 127
(k 5 7 0xbd3b48293d416233326a2d4a5234bd8288929482b05db1b)
(k 6 10 0x254b508da069563bb481af4455461db194450518b159989ac563623c7f81a948b862cb632294ed908b526ac529448bb62a33d3f20a5292b5ec644e9db114568aaf))))
(br 136
(br 102
(br 86
(k 6 8 0x3148c98a8712e0e28751c7c40c974da3c20ca39f8b1cae067f062a5cc79989522c8f0e2938dbfc3893345d1e4cdfe45cfe28e3eeb)
(br 149
(k 6 8 0x50c57a7e6288ab1d2a6711563a0c818593887fa7ec74a881cfd724553f3fc99abd067b0970e29babe66172672be3653e068f)
(k 6 10 0x4c4999ec4c6068f0fe4c5156391e830932f8c523ca39b862be4eb0c54cc54e22357209ba6e8b41053a2a3450e362e6667b11f75a3657a3cea1473f15e63cdc4798e1531557ccd0739)))
(br 98
(k 4 5 0x9d1639093d9989fcf636ff)
(br 90
(k 6 12 0x98cb5732b05cd760a2068f869d422b090e6b93fe365794347dd61fe5793575a541365ab9998af3ac86ae5469f26626651cb5727f91f75c047f9034d8b3a8d7226c28cb9b3cd5d6ad)
(k 6 11 0xad10622aff11b094a93a13aaf7690922aff5684abb480933052b4a352b1c568af3adda2948d82b0433c54a943f92e60a360a1473f15e47d473328b1b263032c638baddab9))))
(br 141
(br 86
(k 6 9 0x7f4d845af44abb5d652cf43b50daaa6a3ac9b8aac42964e43486a6aed0ff1575a8c7f852cd51e47cff23df2cd)
(br 81
(k 6 9 0xed22a7cb34578bd0e2b517a95758ed5ca7c17a829da7ca553e41435c9c5e9c55e07193af475b351e91)
(br 96
(k 5 7 0x3b5211fe4dd4a0e29ba7d5e11a5f24f3711a714897305)
(br 76
(k 5 9 0x957692782b1c415fe75b147c8f95062a26d1f828aa89ba6e8315434a088f17e8f053a922cd)
(k 6 10 0x1d6cd41441475b35724ad8c829415262a22ab11414d62a7cb345c99a57c16c21f2cd9ccdc76881c156a455035e90315e9326a49bac579229cbe59a71)))))
(br 156
(br 81
(k 6 8 0x13eeb2bd6b0d0c74f4ad52c545558247dd65791f15a57b1d4a2327129572ed10628b371c5f22963208175cd4f98691f31c358e241cfc284a541abe2acd)
(k 6 9 0x8bbe4ed1d70daca1c2e61a8aac49a841a6f414d62a26b2745c438fe41a6e3fce3157cb341d652bb642c1))
(br 96
(k 6 7 0xbd3e6132d242ed0af908af3fe662e6061ac90d84528fe5993896a943689f9992740d068d0af41af61305)
(k 6 9 0x27a81c5c266973ae6a3ad2776c644d5293e65a3e53566c24424cd6393f518588cd7c9fc9728e4e33ced2629f99f298183fc9dd70d)))))))
(br 149
(br 121
(br 102
(br 124
(k 5 7 0x20cfe1c51f1d1324fce223e3646d272c2718fc144cd1b49d1f1718a8ea5a49c47c6e6b11)
(k 6 9 0x18ef11297893f2963b0323e47d4a0bea786d93a0c8190b3f92e9b9fc1449e4a31e5a4bab629f0349c9e846a7c8f9ac6c20d4a4acb66218e3164e832062d4fe4ba6e7f11))
(br 92
(k 6 9 0x2b480af4529014449b1c56a25cbd2d4f212e60ad4a590c7452a7e47c1c63f3f4b8a524e41a358305)
(br 82
(k 6 9 0x10b22ef925b110c74aa420fe832368f82c9c405112233f9083fc6c9398f4f127174fe1fc974dcfc9fa4f1f829331e24bcfc47c6dd31d)
(k 6 8 0x1d31d135405253e52abd083608a75b8b75e8832544191ebd93c14628b5054cfe0b1b05aa17059fc0e3a9b))))
(br 129
(br 71
(br 102
(k 6 7 0x4951121a8d9197494743c86d3e233129e57d2627aa7c4553150ad8e8ff49cb58d9593b5154f622f9)
(br 92
(k 5 8 0x10d24b051117683ca22b586cc45a8b52963a869da46e0acf0b58e9da3b49ea360ac1)
(k 6 9 0x18b313e4c10c1768e95688da4a3fd2760c157a9102d4f31d7ca2a1db4998a6c444b546cc12d8c54a845c951105b5ac6c4966e5656ac18284f60a92da531455d2a5)))
(br 77
(br 91
(k 4 6 0x14f0f0ed415113c9d2ff)
(br 116
(k 5 8 0x111669db316397c928a54559a334bd3b6627f0fe4b8a397b053b4ceff)
(k 6 10 0x6296a4e9ac5a9e4415fe9510f6393f3fb3421a495118e99a7f6287907fcc5da95087cc622cd63a643c92a66a1e06ba1a5c9e99dfe071a1bfc2371d7fa22769e4b10a5a18b588b34fead)))
(br 83
(k 6 9 0x2dc6087f43d8a5ba94222792c55a6093f5bae421ec54c83fd0d5a17d0f5bb343e462c459a3149fadd2633462a646296a8293f66adc59452cf4529f2cd2c4fead09182b0686ff)
(k 6 9 0x2c444543668b958ab462915668445fe6752ba45288e9da19e0ac15cb3c7f91566b1c20ab918a82bfc829d2a51163e4fecd2c8ff3358eb7))))
(br 141
(br 127
(br 73
(k 5 8 0xfe5f0b63e52a27aed335055c8ed334e28f19a3b4cd304e6a7)
(k 6 9 0x909627499b55078a3e6667074c750547aa47c8e94f474c74ed4153616a52a0a5b26216df2951f27147935414829fc8299a989f2609cd4f43))
(br 124
(k 6 9 0x25493c1449e0aa518a4a96227f058ea6c8e93321a4163a9347abc47c8fc3c19e3e39a7c4dd26af4d84fa2c2661e73539371267117c4dc7133a6c38c9c566661c55549abd1ecd)
(br 130
(k 6 9 0x2dcc121a5eabc33c5ea44a5126af47c9c30446b3d7233d4a24ec14555e538265273f33d371d26629d2626c39a9c8f5288fa6ca709357a3e2acd)
(k 5 7 0x13514e4c51ecd1da3a66a0935acc429d273f33e3b0d))))
(br 65
(br 87
(k 5 9 0x1054445299a82adc49c2965a8e96193b14a1af60ac10f13fd7a3c5158e8a54559ae9)
(k 6 8 0xff334b70cf5299a445ff3320a5899a1feb7304e72720a4d8e9414f1529053b5723b5fe2b5113a426cce454a539add9b0f))
(k 6 10 0x27e8a8e63b4f14542956e88c850523e9fb358e19c41476b356e4553188915749ce1e9b22a2bc2bd8305939058784164ea52e4ff14a7fa2c82893c15828aabe668f)))))
(br 143
(br 121
(br 117
(br 136
(k 5 7 0x4749fa8aaea4e26ca38ead42d68a9288d0f28f27847d14ca515354941e47547ae682cd)
(k 6 9 0x18b292f4336532518a5e87723d9b3507166c74628cd242bd9a83bb363b0b04094acd8e853b14953366a5444e67ac58bbe44d56a03ba766b59628968979aa54a35e8529de3b01))
(br 102
(br 124
(k 6 10 0x4f45a94b2d129968629dd3916a62d24718ea6b0f0c5aca7a9ac44a489ac6d27b092950532545594d4e305)
(br 130
(k 5 7 0x1331492668dc9499a375b3ba944394626cfe2369b1fcda1365f0d6b91c52f3f)
(k 6 9 0x256624d51d52bc46292e4754a26c8ea6b310b58e8719aa5c1de3aa578c3c8d8add749ad8d330f29ac9cafab71b9884ad8ca0a6c4dc6ca30d64d9fc358368e2b54da5e7f11)))
(br 142
(k 6 10 0x4450f0bd2d52e7c846ae58206b4bae42d52e9b9f87712d304ef0f49c2a4ee3f92f3f52c1499862a6c9fa961ee911e0e247ad5724fc93a3c939dd4aa3)
(br 92
(k 5 11 0x4fc51ab4859271473f80af45a9494fd4a56c27af12a5273392f3f15d99b051a56c4bcfd7b05)
(k 6 9 0x3c6164daf43a61e43d36c5035af60a2d49eb144d6027caf4194c53044b982bd3b8972f46b9fc154b27)))))
(br 117
(br 81
(br 59
(k 6 9 0x2d4bd0815a94a24a4a95ab976c2c4957a216b52f4a58ec244468623b1193a6af90b95682766a8ea056a49460c754a4749ccd440c957b01)
(k 5 7 0x2e5db0b24a4aa6e38be448911568b58ec24102b92956b01))
(br 161
(br 59
(k 6 9 0x56b342964a4f4cd8883e59aff56ad4a590e90b0417244541a5ab4f22649aab45ac452a4348895aff16a4c95af96698c3e490c058273)
(k 6 9 0x1114d488c355a974fc4c95a9f2221322d582734fa9c5696a6689a9f288ad4869dab1119475117fa1a7cb34c68f))
(k 6 9 0x18d1e19af9404a617b01608628ad23e6b01929214245888f66be636334a70cd8ea020972566ab55694c2c56a668b52b6cd218cd080d066ab529a3e2333)))
(br 141
(br 81
(k 6 7 0x2542548d56a944794a12a770e28f7cb34788c182ae42e53e3b4cd49d8e216ed0c15e99b053e51e91)
(br 57
(k 6 8 0x630cd3a4b74d866a454f531fe7c8f942531879dc768ed6786b1da5e99a9b8a8997c8b942476bfd829f)
(br 153
(k 5 9 0x33425a9aa3cc766be46397223d9b050918a88f3e59b09063478b94f8f93b8cd1dd8eff)
(k 6 10 0x48a127f8a503a903411ff354fbe59a670cd4d8cd3b5fec71057f8b96789b2444f89f3387163b35f20ff0d4243362a67c144152219c8f66be6a663))))
(br 81
(k 6 10 0xb91728915a25a9fa231d49602a52126690119a5c94af10aec760a66c267652ce629433ca5809db2514a80c464e6b1828ea12414f11e31d528829dac12964e8f)
(k 5 7 0x47482c24cd19a424c17fb1c93925444e9988e967876b1d8273)))))
(br 83
(br 129
(br 161
(br 146
(br 63
(k 6 9 0x23a474f34254a20b097c9d76f151988ed4751175c3c4051d2b6223a4529da88ab50e47466c45d73f)
(k 6 8 0x24494ab4244e275c74182719d9090ad84b050e75a3c6099a0e2c18e91d0f311988569da9b1da66c741c56b1175c3c5a9823ad3acf))
(br 134
(k 5 9 0x7fa1e3fe7eb73a462a023349d41c44769318883ad3f4da9679262cd8e8ff16b3f33e52ad)
(k 6 7 0x3ca431d14a7f890a959a21f217692982ba47f9d620c52ab545668c513aa509d888a556b363a1d29114a2957a8eb060b19)))
(br 155
(br 121
(k 4 6 0x18a13ceb47894c2462bacff250f93061305)
(k 6 9 0x222c5122e9304439d62f925444fead15b1b19a3a6121226697e7e14a6695b117fadc31519369193c8a53fceb3f88299ab7465221fe023e44951166c544451649612a53ac62b05068f))
(k 6 10 0x3cc90ba4889e63a64298a4a9b11190a628e84593aa52222963acd92b145291d2c46292652c955a2c62218a8aab491749112f51d23a48c158247531305e719)))
(br 141
(br 161
(k 6 8 0x911f2cd105609055c9fe7f0669dca6eb22e679fe3fd220cd86a647f98a67a62e9878cf3ac3a5fe3160ac112a66be53e73)
(k 6 8 0x26c7ca0a22dfe465d733062ba51622d5a414cd48a4c4264a98884a1f2575bcc5655a8e8b1335f22b31d3347324e0a4444d64a8ec241f29f39c15e737))
(br 121
(k 5 8 0x23a973ac2b61ce8698a963a4c4c50a574c76322945697a21d8b310bd3c511a1bae4b0f)
(k 6 10 0xc510d33ca6ad1f2c10c17ca128f0cd18321066cd55a60c64274c19aa223b51d788bd2b51d15a5ac461325a1c3c8c93d3344753566c66866085aa1a66d0e22ff))))
(br 77
(br 129
(br 167
(k 6 8 0x2829cc643c99b1d1318ebcc4fe320cf0b98c44444ed8a85f4e4889db0f90ba419e1631c8599cbe21e7919d1f25)
(br 155
(k 6 10 0x24a31622951e5050cecd18a6686297b2541482a2252b35e61da7924ab11112964acd569fc1fd5a5b8ceff2363ac2c4cdacc6c809e43350536ab2afc264a8f)
(br 71
(k 4 6 0x43e62b9465010f9af83cbae1f25)
(k 6 11 0x4fc9908ea62949d572ad24301242334ed98ba456a3aaf8528f28299b1d4467f251194450d988cd4363a28285a233111d528ad76a22eb92c3c8ea0a474274ea5b87f25d5b29869314a5d2ff))))
(br 141
(br 155
(k 5 7 0x4248a92a4556224d9af909f4fccfa18cd2451d49c144167e3e53ef3)
(k 6 9 0x2f49092aed1e284b3466c141e47cac447b3466c14e2334b716266a0a8f0fead5cc3443cc727dda4750f788952c5f227f1d23af13360b2509f4494a6789f2944fa24cf4a88933ce2e9))
(br 133
(br 117
(k 5 7 0x1253cc47466c655a2d4cd88827ce67915e1cd3e953364b43)
(k 6 11 0xcf4543362274a7c66901889d33f202749113a525a99e61629099b1909f19e778eba41d31d42531309316687739c96870f22a56a225b880b143fd8b0d14a3fe62ed10ead12576b3686c7))
(k 5 7 0x50c3363a2c4cd8ca22204a53b466c464b0f039cc68ead898a3ae90e63c4cd75c9686f3))))
(br 71
(br 155
(br 129
(br 117
(k 4 8 0x4346295a6683f98b3d2b4cd52879305db25)
(br 96
(k 5 8 0x43a955a424848eaa55ec943154a4f57b151194697b0510e495153fdd2ed)
(k 6 11 0x4641b4e9334eda8a3644613250cd44494c264a0795c96266c95da21ca32c41b47588b361b3108da945ec264af92c68d9fe445252236346d9a4644894a20cad66ade1315)))
(br 117
(k 6 10 0x304b13fc62a2ef916a15985c955b0923a2c4a39c828e3ab5314cd9292550c9cc5c3e5471b42cff56c3428e3a435159c8c111da591d436b30b92c0484a02f3)
(br 141
(k 6 10 0xe921a668295d3174363a33c8943522304cf4fc145190528d224e4295471d1270d5789366be43366222c475d317528c549df2f3)
(k 6 10 0xff49c30492a964e454939d2a51274697a8eb060aa31d2404ed12792c1476a3ae95288e97b013a445e3b053b5823b5053a62aaf10b848a53e48b998a522284be64ef3))))
(br 128
(k 6 8 0x14a245f32714625aa520ac1878c157c2c0ce21d82a514b099289110951a963b0308eb055a24f2d21638a4f254756a474872558aeb)
(br 146
(br 133
(k 6 10 0x43c4254b0321228e36244a523a56c26073b14a849314261e4243b61ec181a1c2b31776abc0f3968a38ec456a62881c455a869daeb)
(br 129
(k 5 8 0x13b14b2712a66bac414cf5a860af52266888a3ab53b476b35d67116a608c18c876b04e287)
(k 6 8 0x10910f6094b0514af921a848c133e0a2f5f27122e244cd1c466a1e1ef303c99b0d938889da62a1c8ea22769c61eeb)))
(br 134
(k 6 9 0x19f0303f9d59a62bac2be36818cd0cd88946b5315d67103acd4ed19f058d821cea2b4754456b3115acf8183ab3488ad488a6a85ab5d6b9)
(k 6 9 0x146a52167f9e630606bd2064452ac51fe296161fe85a54a315a4aac5d6ed14a086ff758b9294eb81b3499a4e24460a7e3625ccf1065cb060705)))))
(br 121
(k 6 9 0xcd49cc719a82c0c3358a7490318a74c2cbf3f073849031465ae0b275289fc9c111b2a964b0366909405d67f105304bd84972267113e59a9f)
(br 129
(br 127
(k 5 6 0x336870d0ad8698b1120a4359ab711241476c8466c454ae9)
(k 6 10 0x1113a492a23550ed85ce4638ad0cd62c449ea422e60ac13a4ce5b97c8690d9c8cd888cd19aad0f28284893252d559ab717a6694aa39283b62acd115494bd84a95d27f))
(k 6 10 0x33d470d0fe67c0492c5c668cd9cbfc16e41582739387f96e8b99852b3428493b160ac15782c67219f5933686ad305d614a5ea1b0118292c154642484cfc4755e7fccdd30b))))))))))
(br 91
(br 121
(br 102
(br 77
(br 129
(k 3 3 0x9fcdc5c91f2b)
(br 135
(k 5 8 0x9f0eea525c8fcfc9f94c5c90b1254767f1f7886d294f92d92f5b)
(k 6 8 0x2568591f4b9473f13f27f1195a260ce52a7f0506782be63f1b1e27ca164961244c59d3fa2c7e222372b27e494206b32dad92b4fca5a2c7e0af7)))
(br 65
(br 149
(k 6 8 0x4a51d1038ea26f929ea0a7a2964a18ac74f44f94b259f852cdcc796c4440d1651447c9cc7969ee2e42fb1e7f05)
(k 6 8 0x9fc1c7bc4c425039b887b1e264fc8ec0e0f3b07f8193311d38cee0e89a2c99a4e81a7e8984750551cfe0f0b))
(k 6 9 0x21288cc4f946c8891146df32b44c85a0e46e262663e6364450b9fc7c9fc1cd6a32363e50513739a9f1195921095c451f3707fa29e24751e7126e949e21c49dc0d1f2583a268b)))
(br 130
(br 77
(k 6 11 0x2147bc0d025c85ac75e33f21e399094291378a06f908f4dd16518f743ce6090cae8af743c3ec6d0a21e9fc7451cb5e24dc3de7f2b81a94898f79585cbdc5ccfe3e97)
(br 82
(k 6 8 0x9f93781cec93a069f9217bcac7b9379393781c2c4fe1618e6b8989fc2c6b838859278d9de3ea30a72368f9b8a723cc71ee63a7f3b959254651d83a268b)
(k 6 10 0x27d83371375ea9c31c8da4c839f2a321e8b899f445a4e41c418e620d8ec18e91329ca30f73065641cc185a0c4194e8390f89a2d1a22693a0c8fa8d7a9112e60a0e3050623e83a8d7ab9)))
(br 142
(br 82
(k 6 10 0x26693a3c939cc4bae51b0d60c735c465622e0f2110f45c4c39a3232899a2e6e22c9f91345c2de2e9093a7caa9d33f8590b1fe261ad372e60e2173f4d93f0b93c6167726e3ea3)
(br 98
(k 3 4 0x10b74a44899d29b)
(br 90
(k 5 6 0x2467ca9ca5c1c28e0e28d0f46e267d1e28d87340cf246e2647d469b)
(k 6 10 0x87c4c3f98e4bba444cfe4ba4c898e944d228b0749d4f94592e9b10b3c89735873748478fa791ace944d161ac4bba53620f4549546bd))))
(br 146
(br 94
(k 6 9 0xf928c9ba9c20d469108f3fa063a4e642c74cdd134591326e8351a9446cd674873212812128f7b840a94f951a6c87a0623242bdd3641c42a9546b9)
(k 6 9 0x1f29b0a71079da3d1623cf14da943dd134d845cf488cb54ac51137c8b110a935c81b652889f2f70f1369f28b4d87ba14789fc9b21631e6e89a2d4aad))
(k 6 10 0x10f1117b8f30323246e22a508b7c9e313089c268a22c25e0e13e6b3987347c249b5a848933131e288887a2e269b62883a8cf744c28c8f8090744de36522644e135923e83be444cd64d91e62c454b2d)))))
(br 129
(br 77
(br 137
(k 5 7 0x8d8ae5387919cbf2f14e15a4758a6749895bb5eeff18e949318694f0f)
(br 149
(br 102
(k 5 6 0x1262e4cf2f05b1e526233313e5ee8f2524354f0f)
(br 127
(k 6 8 0x3e51118b1d08b5a9d225f1d444f210a5754b5aca5ef0d0e91e4b2a82f7988f77cbb4499694fdef05)
(k 6 9 0x27e7bd14c70bd869da3dc7ba9486cfe0ab92525382d563292f62a2d4792c61a10d7b8b93ccbddb312be978b59f95f236869733f12653cbcf31d)))
(br 155
(k 6 10 0x4fc2b5018acec2b56221aa32c67e4365f3115a162a52b62a8697a4fe0b0900ea5186ab4b55890d0cf153cbfc8da22979064344fcdb254892f23c869bd5acd)
(k 6 7 0x12566a3a4745ec9453c36630f23280a4a475017c83c99ab92172598a3c8290b1c47ba9e1a4a5d2ff))))
(br 69
(br 137
(k 6 8 0x4a50d14b0f1f28a89dcdd4aff1da86a0a1da91334e22d48e9da7d334475fea5909dc2955a41522878cd29452964ad245fea7)
(br 131
(k 6 8 0x1e4a310d2768f2455a20c915ec24589d2454ed1153fcee6e2f51d90a940e61fe7737132714788f051c36767f419292f49f91d97ced4ecd)
(br 149
(k 6 9 0xa533490a1a3b4a5415d241452c2e22ff20a474203159bced4a2628aced9a294388a5419f486a0a98aa5fe8f25e8293b5293b4fd2f6691d13142aaa52bb43499a48c34294b248c15fea7)
(k 6 11 0xb13a53b22a5ea0a56c244ed2256b3456bfc2955a48a9c8499a06094b19456ae334406dea592a3c8a8aaa02a5929fe764445559a76a0a52ba5fe83))))
(br 81
(k 5 8 0x20b2f3dc4c3349b8a52f60e7f9d93f85a0c5c9221131d2459aa7)
(br 149
(br 127
(k 6 9 0x3e4445f2cd06294f3f9486694f3f88c34668a76291329d6b1d2aa434a2ca50a2829fd15553abb460866c4448a9e7f05)
(k 6 9 0x4296a60cbc53832bb446c14be9112986a3a27e65152757693f82ae44c95a0ff3f418435ee5f4fd4e4a4991d455549af8e63cc5493be51ecd))
(k 6 9 0xf956c2442d1b56b343fdd2669274260a8308ea36ff5388ebfc8db34f90b982b051f43074ab6122e490c7637070754165e475fe20a86a2a456728ecbc9c898d5d5f8ebfe3713)))))
(br 133
(br 77
(br 130
(k 6 9 0x95bdd0f2364adee638e949463cae1ea5057c748e9726121417b1d57bc4339464ad1957b36873f12b4a5d315)
(br 118
(k 6 8 0x44d7a4299b25089932f7428c746c4fbde4b312a695895bdd0a44d16256f73358e51a944ae1e4dd5e132cd639462be2715)
(br 138
(k 4 5 0x3a42b50d5885ed4c52b1e26ff)
(br 146
(k 5 10 0x17aa316a4a418e42d2e631156886a22996693b2654a48d7af7)
(k 6 9 0x44489c044697a4fc99146bd52bc490a262bdd24860222674ab450eaacd226b5226748c728d321d28b28d7aa578c742bdfe3a4cd2d49888eabe7ebd7889586f17e533f25228e7588cc5ef0d)))))
(br 81
(br 65
(k 6 9 0x26476a520aacfe0f154cb34769373c532a514f14aaf45915267074f80cb1d52ba486973079fc1410940a2d5e294c107d52ae53ebd)
(k 6 9 0x11f27c5e87d5287d1c59a5ccfc53e3a8087694a82b1c669724154a9f8f8a533466a1a8dc7478c060e6b17a8291d3b48e9dabd24e8ec154a3b4b94749f8e6cd8384154b271124890552c7e2677))
(br 130
(k 5 7 0x27eaf19a5c8c12c55f2b15e11ac15ca3c18ac157c4c8da265c83aae448b148ead55f07)
(br 76
(k 5 7 0xaf47457c94748af89c5444d0d0e663c75fec50e993a261138ad4dfe44d5eed15e9f85f98a2acd)
(k 6 8 0x3de628ac4483a26315d22bd2b44d9b1d127336aa33457c4e2aed0e90fb137f88f578af6283f91345bfc455d2af089cc61a92bdd5a2573f4559b29)))))
(br 81
(br 137
(br 128
(k 6 8 0x26d3b0c73c5331d14ab508b9b9727892d49e1a1f58f0522a9b8f72448fa94af789055c9233e41372dabc561abd)
(br 142
(k 6 10 0xcd2f44493657ad45ca370719a4cd375aa5246ccd1e2a54c9330f24595ef109baf9153ec6d7af9182839377495bab8c163889294f978826cc64dd175731e2a4dc57be6662a32f07f7c8f986d7e3705)
(k 6 10 0x19a5297aaf046e1a8abe59a1f32545478c357a46c789258dbe4f726223685495f28ac35da1dc8b19ac70f98dc360a91098c35e27b8b54344354523f154cb3448af5f339)))
(br 131
(k 5 8 0x2e5093342f4b55790552925669ac3b437b354e910fe9f8399ad3e49438d6d5f1d)
(k 6 10 0x33457af5f282cdc849f250e1a1434360acd48a9c335f23e493c142f53b4154a2259a5c9ad3e0a593c147699aa717a769f2424cd82a6d231f)))
(br 99
(k 6 10 0x7512f113e43c4eb1d1f3250517c8f14dcea4cc54879117b9157cb3444499809152431d7f9117b92910a338f2997cb1466a3a335324551d9da94968cd25e8d7c84cb162a4dd4b05)
(br 123
(k 6 10 0x589f30f4043fe227cb141d55e4a4f987b3443cff2be467c92ebd0854961eed21e2530d3b5fe4a491af486a4af957cac57890c35fe8b)
(br 87
(br 138
(k 5 6 0x431fe436028b1170f0ffad881a38912b5274b122568f995aa71b)
(k 6 8 0xb5314ed41487a722d4c5808cd23ab52f5e35b0b5316021d4cd11d3aad4c50d6bd78c8c78862ce61e2732f0c23159b470c649cde36f9))
(br 135
(k 6 8 0x1f31b2724150a8abfc76a0ab923ef1212968434f174c7cc695a5cad9d21e28ac354e1db0d0bd98a2a3fcf152a9e428b)
(k 5 9 0x20a84c7cff1fe12b829051e266c75f32f20a4e5f31f1da82a2a8e9159cbfccf1b)))))))))
(br 99
(br 125
(br 81
(br 82
(k 6 9 0x9108788ab484a22f311113b89ce65a0a933ce59a46443a6c89a230b56c54548af26972489174f9112171510e8ba771956bb449d3e8890b29e6b0fa49cd69f23693a3de705)
(br 102
(k 5 7 0x41bb50544499032be5159c87cd55351164190f155687cc15e6b1)
(k 6 11 0x93be4b10b9889f20d6f90971ee6a8890944c577ca345ca2ab156c3410b35b053e10648b051b05115415824d89f20c9d2b495578ad0ad9a92a82a7d72ed)))
(br 121
(k 6 8 0x11196a944d6122c5f2043cfe5a7f14a2968a9aa3e22cd09766846c247c92ecd5884f92e8d335724651b4850b2362768d90a5a66a2d4b05)
(br 65
(br 116
(k 6 9 0x454445154cb343692d3e91b0511125b15669feed20a415da4149dbb59eaf1091f48d82905454ff76ac48899a4443d99f1976929163351365799b1115e93bb62aad)
(br 136
(br 102
(k 4 7 0x568f94551eb104e8ea971ed524b5454555a99)
(k 6 9 0x44cff1fe45612b112d6292d3b52a1ed3aaf11e3d860a360a41433cf69513f829ee7576ae43fe2a26687ac8b9588cf4243a8a2bb52d67ae40919d68b4367abdee4b440e870d33e26ad))
(br 96
(k 3 4 0x2428abb505)
(k 6 10 0x26a33c7b948b1335137cc348b8b95887b13586a32cf7bbb44c96266c5484889b35f211a67c4cf70f746cd44d4ff4b89aae59eb126a968b121ccd3164ef9868f90f78c9ec256f7868f78cb3ddb43))))
(br 77
(br 86
(br 137
(k 5 6 0x1159a9d47f99e8d0cf3fe1a19ce946e2a9910946e6a1fccf9692d46e2aa5)
(k 6 8 0x3e4cf21a99294294cf8dbb447e22334e98aa863a4cd8d98c7b915668f7132cd889d23dc5ba18f733e372321a76a2a2368aa94ff03))
(br 116
(k 4 5 0x19a9925b053b467a26af)
(k 6 8 0x3b505334a51da4154a5ca144dc957699a3350d14b0519aed54a644e92a3b44a9393ab3532415130c589a1c969da950754cb35521d446c1452895414f64c4eaed0f647b357311)))
(k 6 11 0x13b227153b49ba268dc142649510b26e80ccd4a8f888cd315d23b4c533636af0cd478ed749392143ec54cd8dac4213153355e42dfe3fccd31880a2b39444579ff1b9184c94a579fe5346e26ad)))))
(br 77
(br 137
(br 86
(br 82
(k 6 9 0x40cf125c809ee78944a10ff3b1163dc8ea2aa13fa64cf081d047894442a864a12f2073933a862a87)
(k 6 10 0x3de224d5157c9d486878c341d5e31d9188ebc43161a8ebfd2e18b0d129488f746dff357c8f967a347f9033de220c596c04f712aa2a4af1919257c83de8b0d2227cc959e19f233fe2a99))
(k 6 9 0x21b1141486a0ab910567882a3a679d552e911aa31234558a4159a03abc6468a9f2cd57a6423a8ac7ccf5183ec1482b3487a032d0fe3ec7532a5))
(br 129
(br 86
(k 6 10 0xff2631121a4451b42e62ed1471d092bdc92c2e225450b768ff53e461ef257c91b8aa647692b213378a8a38e83de9e506868710ea110e7b9464aa5)
(k 6 10 0x8dc548e9da1453ac4474a1b232371566a648299a8e8ed4750526466c465680a9466895768ed4143366311468a3043d0e7ba3ca392bb492c154ab9))
(br 133
(br 86
(k 5 8 0x889113b662990854399aa533c424ff4391511b98bb52a213257b9112949966c8c21d1f5299ea3)
(k 6 8 0x1da414ed66a644154a3dddab9099768ed266464a486a650549c6c33d3a4a8953353221c950ed4cb3552434ed335731110152880a963e3355e4759ea3))
(k 4 5 0x86bdc22acf56be467a3b05))))
(br 121
(br 137
(br 81
(k 4 6 0xa51053e63623246a94d72f15a20e0acf)
(k 6 9 0x10f33c6098a2c59a256414f98dcbc829fd4a2361ae0aa567a4c468fe8586b23aa18290f628f910aa50a53fb3562314b125a8d1e2468fe858f129e6b62a955a8b))
(br 149
(k 6 8 0x8e88d82ae48293188b348ea164760211a96b36221173711bad9ee5b23a93c2e0aa523a8289f2c51d0c146c1572025aa67f052be49d334f923a785f2669f9fc459a83)
(k 6 10 0x24a66c250522c549727c98a33c8ebe55a223313e59a474494971b23b0b0b68d812eb71d85a8c8ea0a6691d8598a316328b52867a1c4394a7b05d3d82e9ed4b1d088a3a7b52b1452b36868f)))
(br 81
(br 137
(k 6 8 0x15e67a0c678af7c94a15ef966ce43060a0fb0552c042659a4688d20a67c2c42e0a7752c747c9064548fbe5622350b1dd4a2344688d529ad9ead)
(br 143
(k 6 9 0x3b446ab5222654a2b59af90ed1f48d528f94559a49cd62a5230516252876a0ac123a82b3c45ccf8e9174edda82a951e2e4b1304cf08ebb676678c182a94d70b)
(k 6 10 0x4350522ab12942964a76a1a19ea58ed0e762127cc947c99f0d206294cd2bdf214a4559a9f11b1d82cde3633d0d4548a867c063aa514a2948d60c14769826788713b92bb48b99f1d52d0e168f)))
(br 129
(k 6 11 0x52b04435051831d8d9dc33466ac4b9306568310152906334495dab910192a3aa5a18a9115475058d8cd88a4a454ed4151d60a943b5056089523aa51da9d67ae6568f)
(k 6 10 0x2a4a54c862a0aaf60c4c47449d1d76c95011374058242495c9e4b05528438f73abb4234a560c15724ad01424256c182c755e8f))))))
(br 103
(br 77
(br 94
(br 121
(br 130
(k 5 7 0x10f3dc8f21e73090a15eeb909b8a35942c6c2963af1)
(br 120
(k 5 8 0x10b23e23f213dce9858f723eeb80cd49fa16518a543dd31d)
(k 6 9 0x25a9d89bdd0f26a9283fcd62644e3b1b3e49f8a310a92ae5d644def010b095b2d528ad3a68a2b440a36e99a88b28c73928405028d26e8994428c950b09)))
(br 141
(br 81
(k 5 7 0xf9414f107cc966e4253f8f95389a447b925455f2ad)
(k 6 11 0x9f1f6eb1627b9053f95f4309127d0f8f89aa7c214ee214b23a93e51a189120aa38859aa7df67321a5690d4291d74915215f72307f0b2af748f710d37abc869fd5a26a8d4150b13))
(br 116
(k 5 8 0x86bdc4d42650651a963af11ee84bec4e89495186c161e12b2bca496a74257354693596c35ef13)
(br 81
(k 5 8 0x8586d0e032321a848f14fe031f09ba2e7223a4890d41a2e4b0b0f99c87ca34436032d759ef13)
(k 6 10 0x86c8c4361f1321e7b8f78990142c42c35d7250b90ff0d89886c3c44d2f9694b84bed2e3ec5ca1b135787dc8c2e64a4e61aa1c4dee11f928969ae6b014249a9da2164a1fc219ee851ee97a1c35d6ad)))))
(br 92
(br 86
(k 6 9 0x8588bac21622f709779c7446df62864b9e5112c5d64a4928eb117bc349c8af8d91323691a7c595258ccadeeed)
(k 6 9 0x1daeb14a21af7768a52360a0733dd1a86c150b1b08d93f759ee758688dc4e0a0a2baceafb1d68f76c4414a85474256f74290f4ba360af3))
(k 6 9 0x142f7899e67f28c4794644c9728c26a7f8dbad5b151d67494646c8dbec419463a48dcae26f713951622212711d66a8abad5b0d0e93ed1b26e3a51af384887a36e928e2705)))
(br 117
(br 94
(br 81
(br 83
(k 4 7 0x1010f186a0221b294951d81d0c8091b4e61a8d)
(k 6 9 0x717cc6c7992f80a049c8972355b0d04b55b434e61b6708d22a4222b1b3c44fc35013890d12ab3bc6171f28e40e8622e89be442e4b091153ec0422e45a167249d0b92c366e83))
(br 83
(k 5 9 0x101202f315e1e30f40d0143506475251db034350139d0c4250d44c8b8d880cd5e68d)
(k 6 10 0x4d5074386ab44063e2e49d89bcc869e24d48d9e64050da19cc304e604acd5e301799ae3e085454c626a7739c6df69f135b389d2f9f612f0d13580a12b930506af)))
(br 90
(br 81
(br 83
(k 4 6 0x11143480cd51d21a8eaa4568799a63a8d)
(k 6 10 0x3cca9ace86c044491b1d06388a6a3e51a1e31d13f0d389114a50d23af185c7c889112061a10b1c64a96c444694b1d80856be51d4343e4a592a2a2963b019b88ec0511101474c6651639ac563e8f))
(br 73
(k 6 9 0x435f24b50d88c4c56886ae65630435a1aad3ce2611f112b5f7351f680a1289853c0c97c05138e8f7214ad86a348688dc4e3a47443c3622a9)
(br 61
(br 136
(k 6 10 0x2744f8eb0d11f1d2568f8952e5f68987ba3c79cad1f172fb12f1338cd4809f68e9133de1aa91ee8fa270b)
(k 5 9 0x234f309f4b49d4350215b0d46cd425e3e4788d1e54e25e271d2564bc958f8ad7da2629d1af9))
(k 6 9 0x20288bccd67da7c1d6224548abec476028690b88d0d3e8f1e64450d4768654a9c46cf35391b3cc445528f95886a2b1b0c654c45f68b))))
(br 96
(br 118
(k 6 9 0x12651c4c23ca7958a38f89aa749aabca70ad9aa8e26f907b5383da9e5629ca389c0c2949f46a86fb)
(k 6 8 0x39a8d019ba0ca7103405468f21247d09ac89d13e49ae62246d112268dcd423d27277c91327442d033c88d206a551a3e3aad))
(br 92
(br 118
(k 6 8 0x2ab1912aa92321d61a928fb4ad4388a3c0f3119592513b1189854c444fd1b4e66b197d88c91388a4deead)
(k 6 8 0x1fc20d3e11f2b44d271122658a4a2569327cb10f65151e7588853c4c44cf63dd1349c441d62221535a1ac55b0d))
(k 6 10 0x3ee228f28c1f33751ab423ca3aaa1f6568388947565351574ad2e4794f1110a538694bd0c4d51e419158981e6228753a8d5b0d)))))
(br 81
(br 137
(br 53
(k 6 9 0xad15a7697a9114b49c7142d5aaf049d0b3ec056a40cf73cc969ef015ea044e57a4756a1ef4316b2742d5a202b52b55f0d0bd2d63a798851fc52a344ecf94696c4690a248af869c55b1b)
(k 6 11 0x11b1f2434ed7b9150febe91a4249d8caf476a4a8ab060620e829f2bd04689d8cced7b033d88127486a2a82ac4829054964ebd85a0c8c9528b854a33031034ed2cb613aaf203033da36a7))
(br 83
(k 5 6 0x2322d48caf5e6246370920a3a45e95b0d9aa32af)
(br 131
(br 87
(k 5 7 0x3b4ad474414eda285a9c63b4320a9da131924a868838a90d20e3b0b)
(k 6 9 0x799ac54e2b0b24a8a9db1b10b789199291b42e2a76cec5693a2068f5e89bc2c4ec0c11a7d23d825ac6d4b1d103868f35a88ed2c9d82f6768386c0d1a14581af63309))
(br 71
(br 133
(k 6 9 0x82af45ec742c55a22a438e7375a8408911ce6b375ec2488a2a829114550560879c9496c056a45525093a05e252d2780cd5055e81a66e60a0c4b50955d279bc063aa5)
(k 6 10 0x10523a49e128fad4939278ea0a13f2784af42951d9dc0c4f92708d608f327d6a1e48d27cf35e9ce6e1054263e21282c9e6ebd4892521282c7c8492724b1d82cdd4b1b))
(k 6 9 0x49c7894a84882ca50d3c64f0b20a42d055e892c2d05528ad84c6c609095e8a54140e6a58ea2a234a582b044747995792c26ce49d1d425d242454e4b2782af61683)))))
(br 121
(br 94
(k 6 9 0x1132e45ca7c25d72a70fe1279bc2cfb3994e22693ae47f4ba0c4781cd064653547a7c2049d8ca9e124644790541c2d4a8b)
(br 90
(br 73
(k 6 8 0x88893a360ab92362354e8381ce0a8d237357dc243fa02172670ba7f9590346d4e83c749386b7b83ecae3713)
(k 5 7 0x1f52f1313e4794f0920a0fb054753e276899ac3e91b054bae429e3a41c9692efb10146a9e128b))
(br 86
(k 4 6 0x819eeb913e2069d4992e40c89a5d731d)
(br 130
(k 6 9 0x1163ece61cc8ca3a8b9b889a4e36a50818488524e8f26e8b52ac44b91d2149724d4a14e7b0306be9aa7cea3ec7db047da36852fa4d1ab9)
(k 5 9 0x930ba89aa49708d9ac85ba4e610f49d0b74a0ca74e849a3572c1)))))
(br 125
(br 73
(br 92
(k 6 9 0x1339a899975531115a46e6a1d43dceaad2149aad6230d1521c5193e885868750bec141d1b05226869353de326093340e0e1cc7f4644a899d14eaa9888235ee82d149ac4e36ed)
(k 5 8 0x46a32a520a44ddaaf1378895e183394043e50e57ab6260ad9ba26809fc46ce689a3612b5))
(br 69
(k 6 8 0x11b2768f4144160e42e22b52f48ca16c120a1d29f58847a0e1ce369f5a823e369f5ec249ca020b538a7d013982f4e3192a4a618238c1d06af)
(k 6 8 0x1daa56083fc44c15cbdc8494a3b4a56097a13586d0cc107d829db115ca5c4cc71838465dab956850d4a5ec14ed608a51154cd4b053b48ca5a4d64284af5d2af)))
(br 129
(br 73
(br 92
(br 149
(k 6 8 0x4ec445a89d2d6230d11e44c46d2d5a3054a0d6ad3048f5ac740be35d2e3a2565255622ed0a714f1b42821636a9478ed2358305)
(k 6 9 0x389528ca270d222ed2270525e92925a1888a4a7b89850d6b1d3b60f4b20a8e94e14a5a8f31d839053b4a8925afc76271b))
(k 5 6 0x1da8eab48ea0aa52860fe8f9591d8388da14c113a43ab626b5))
(k 3 3 0x15230632a7))
(k 0 0 0x0)))))))
(br 125
(br 73
(br 98
(br 86
(k 6 10 0x8d88dd062a3fe02a50a2a274b13b33b3916514ea1d48a9a49692d289c59b1110d978511d626227334e527273154390d4551746d9af9)
(k 6 8 0x13d3352921a669d48a8ff9fc1428b113e50538c1c4a62a4ae2221c8ac5d4a24eff46d074560ae908dc5d299e848ca65a26e9e91b96c9c90bfe0ac1))
(br 102
(br 86
(k 5 8 0x2128ca943a93216b3d3687528a9a9c52e25a7f528a923cff0e31b8ac449aa4e4d9154d4e2f9)
(k 6 9 0x1150eaf909b7ca2a998d88da94f91333f45622232a5455d32b10e4d62e4c8874188aa648597247a6a4553f4dc44eb39))
(br 90
(k 6 9 0x15b292e50d21a8aa0a8f0ea45496b06523a60a4707560882c05463a4c14a8c15c91720e49df28acad1e1a48a9d41a64ef9569fc2b65211323e1b112b4ea3a60a9b)
(k 6 8 0x41ceb8895a7512d83c141d60e88911aa83ad46651d67245c8392f2909ac65d67556bb48c87d859170bb2911e755688f0fe9e9274ad0196a560a4145c906454fa569fddac1))))
(br 81
(br 79
(br 92
(k 4 6 0x1111115ac3486a6abd12a4666aed2228398305)
(k 6 9 0x10b96a044b5024b52a204349028382a94ad3b474907868939f435a545151591a6a718d93abd10d4450514a7cc9c9ba1b0b3e8f9415114d43060a88a052ab5))
(br 128
(k 4 6 0x8287d2756aa51234d67e8b89a98447c9e5ebd)
(br 86
(k 5 9 0x8bc54cd095296127c9197681854b099a9454d61a13545c6e2abd)
(k 6 8 0x2428cba59aa522a6092149dd2bd11522a996696a33466c5c49d1942d9a8352ce442c85bb54a1852745482a3249e1a24f1b8ad557a91))))
(br 65
(br 116
(k 6 11 0x889153fd2782b14b1121769194453526b156291546448519425fe4851942676511199fa4e87669154cc9e9db2782a944642249f29687273590926b27859350b22966a551c49a90552b1666bd)
(br 96
(k 6 9 0x314a198b050b93abb496847cf44ece72144e2a49c9da2f0b7690b49c6f4260aa50ed21305a1884c1616bd)
(k 6 8 0x8ca1a14b2d4d612bd4e45689d1337f9ed8a266ff2b4478479d55acd52895b3563110ea76a0a13338c648ac2d7a4b46b14a7f2729085ed8e5b0b2322c552414bd38ccd9b07)))
(br 57
(k 5 8 0x334c5276a526e4a9d420b07304e962a7c2d4c588c043353216a9f25699889d29b)
(br 77
(k 5 10 0x1625e8cd4ccfc5ebac3dc1c4b99791b42d2a2e5eebd568cd4cc8c749014c845af55b13)
(br 69
(k 6 10 0x2f45289c95aa5668715ec6456aa42f636c508ab15822555a80862b048598a42d2a80ab48e2a42b59a304ad5ec645291b41d7ac529c8c8699a315222645297ac18091b25e264bdb39359b94d5b13)
(k 4 4 0x1ee5f44c629323157a53)))))))
(br 117
(br 131
(br 98
(k 5 6 0x44e3a5322a44de25690121b4320278c4cf6bd22a4550d9489092e3a93)
(br 94
(k 6 7 0x11d0a386984869db3921af123a47529869c444cd622a8ea9492bb5463b45565af11031514790c35070b)
(k 6 9 0x85a951112611e9310247a8d4b1d4541d62258c34419465889524aa29d52618492c2d82ed21a8e88ba4c2b62a4461a28d138e9ae16b5)))
(br 137
(br 96
(k 5 7 0x23aa510b49ad48586b9a9f280af42f66a2e616ed09ca4df2c5)
(br 86
(k 6 10 0x3b41d53685ad41f288a6a755ac34274f17cb1452de2a52644d60284826df2c58d81e66b0926b015c93926d0b23b4310b10b35a965ac5788789253cd1c28af1a1c8c92bb42465a3ccd61abd)
(k 5 8 0x3590b3ea1ab511d4056a1f31d1063e4f148ce478a2a454a54d673015ea8c4d84553691a994699)))
(br 149
(br 65
(k 4 8 0x1eea51f2528f123a86a72ff5eab480b0511)
(k 6 9 0x7b9628f07baf54e7b07f9eebd569329b09d9ed4a4c8a198a7b21a3d87bab6469b5e94c2c49922a7889556af5366322a3fcf93dd5a3e5011d48aa229b5a9112b40ea8f2b536b58690108f8bbe58a93))
(br 155
(br 65
(k 5 10 0xa5080a1286a2e85c957aa314a4950d5eab4294bd84a02c1)
(k 6 10 0xbd0bd848bd80b046091726636931f284a32808b50febd86a8c588c611785a954621b3918b1d1154651d7fa366312f4963a3e45ac36731749a3c5892318c9c9398688192a8d7a435329b))
(k 6 10 0xbd9a9271b0ff9ca228dc6424e368ba1f2524a80a1a17b0907b52c646095a8e932485254757b010ad28d7b0d5381d48ca4aed5cab42d61ab12644755a518ad28e1a0a35ca1b01424ed92af53743)))))
(br 133
(br 77
(k 6 10 0x7524a9911d74af43355a24cb133499889052f5d2415473f078a1acd56962494a7a267b8c5255e2ad5e92521a92b3533231d2928992b45ea8e6e95886c9426481abba62715)
(br 81
(br 71
(k 6 13 0x1625ec547695a45d375eb044962e17a82a2c5663b179ba9410d4967278a2a35a04ed22ab122aa9a2ea59d882ad4a51394550252af63b07)
(br 65
(k 6 8 0x8a88160af44e9e2a519a829625e874af58221d172f460c145e8bd82ba54b3720a41562528a51da870655894b0566852a4b392aa86c549dbc4b0a7227494a7281aab357b07)
(k 6 8 0x11d1295a94a2f5222f4a556a2d171054f8bd1e2a556a022d4bd404ad8989f9ecad24a4aa7d9a1272916b0d46e3b07)))
(br 131
(k 5 7 0x76a1a90c1456a1a76bfc8a9052d4c5969db1314b45626908c5748b5096c52e60b1d)
(br 71
(k 5 7 0x76b048a8ed60d4c4051d5291d8a8ad3b4829d31d60c5c78962749ee4541b65a8eb060b2b)
(k 6 9 0x2567522b2966ab44a59ae91da41572c10ed74932264ad1324762e82ba54a20a94ba62a08eb160a76a0476a2aff20a76ae58313)))))
(br 137
(br 77
(br 76
(k 5 8 0x21b233e44a8917cbc48da1b151e286818e8619cad92bc6468a93946c9c9458d9f43ac35f2cd)
(k 6 12 0x1d4828789d4ed56c542d4c556be49c9d2b12729290d4062a4943ece5f24bc7f943435722548ea86869d4c578c8ca090d315e2f91fe7898a86c555a1f4812747fa25d2bd))
(br 65
(k 5 6 0x49cdebd17a1fd4b3b0f1528653c4815ea2c59ce27b)
(br 83
(k 5 8 0x20e7caf4910f9388868e28b1d2955eab42d61a26a7f20e8aa044c93a4d507455027b22d7b01)
(k 6 9 0x11946c335f21e27caf522274b526441522bd2963a1f2712943e4f138af55a16b0526478a94294f941e2e12b234d49ca2a83a04c645af6026b))))
(br 131
(k 5 8 0x10d414ed2b452c743c4cd4351d23a66c14e34313b768e913ecd5e8913360b19)
(k 6 9 0xc12942f62a2f5822d4cd2c431af5f23dcf94151752cdc4250d91a7e4148910d5ebe66e9b132414f95e9221c48690d7caf55aa7))))))))))))
(br 98
(br 125
(br 87
(br 121
(br 124
(br 138
(br 99
(k 3 4 0x41420d5a8711acd)
(k 6 10 0x4ad1b5f19b3f12b2912b8d9334a69e4ae4e7309511713414fa25493c15134688d4467a24c9b20d1119c419125d11a7166a0495a7e4469e204a5444f660844d3da2a34bd38899a57111c59aab))
(k 6 8 0x5164b0708d9e99b1104997e4a1fc496969389a0b2705555b133366a565139291324b2729238b360b1b))
(br 99
(br 65
(k 5 8 0x5d3355641511469fc0cd9aa34bd8a8e914f46b3622232a7c548c871a7b060b33)
(k 6 11 0x24466a9429f338288d748a56697c20288a0a619f882a358220b3342d4a1c45f12a74d151311a11e674f8a821759509fa82a22a566a2c445d24a83fc164e53e264149fc4449d3332a56a7c559aab))
(br 94
(k 6 9 0x9aa5aa2a04a0c9493a4a44e5b012328d919405414abf493a3683841c2d1b9fc143d8e22e838a54e627f412be9fa268b8d8891e495045a26825d1c55715)
(br 139
(br 138
(k 6 9 0x954997c45a9c2352b2911614546a54a2b35261174553906812ce514cd49cbe2548b1165f20e9eab)
(k 6 9 0x19a52c9440ca448e6b0106697ca79e8a920ce944c24cbba7a54cd96c4412a93a7a4625582224953362248c896482568a66c446694e2255620ca740d654afd))
(br 149
(k 6 9 0x3064e53e66b946c93a8a46d2685ba416d9fca493c6e0a23705295d214b154149f8e25cc459aa910799811e16a5a291522a45526c194888c5488a9449b063695)
(br 154
(k 6 8 0x11120288a9523055ccd9a2674f45c5425b4f888cd8aa033f2324a8a2ccd1b8891b7485864e8dcfe0a204ab15a93c6e2a9f)
(k 5 7 0x236fd095335fa3a455b365b110e933502254e933557152222674f8a94994a3705)))))))
(br 96
(br 124
(k 6 8 0x116418399d5267d2529c85d9054f92a538aa3444d2644e2aad09dc1d053988ba0b6b4bd0740888a72a5235573d)
(br 99
(k 5 7 0x88a0a8d27682a26a507b8288ac450546a0c5094a22a88a0a7320d1aab)
(br 79
(br 130
(k 6 8 0xff12a15681359cc2991b939417fa4c3dd0237a0c1fa96ae52641c5c7f829906a513b29a0e50ebab946826ae483bfe5b21)
(k 5 7 0x2433b12641c5c276fd484e67fd049e9ee909210ff969d40eb4549c5e9711))
(br 74
(k 6 8 0x9ecac40c5c2ed4b889d44062e2e42e4ea2ed2e57050bb8a8932ec4aceb4b888bb12b499065dae60a8d1055d829902889d49ba3624dff059589320e2ea5)
(k 6 8 0x27a8a9d2244b98294e9314a444e9414ce414fda1a0c20526838a2a4e3641488aac82a228d1053aa02418ab5da96428b)))))
(br 86
(br 73
(k 6 10 0xeb41c88c6c44ccd889930d117889d29f0873349a866946368a9748989f9959a758888764aa48688a91588bfc97c343fd13888e31b4390d1418aa4b1b8b8899c652f9)
(br 65
(k 6 7 0xf91ee43aa4439ee44488ba5fe324f94ea7c50e1a434fd202e932af47b9337c91522b113e51a455133a57ac7)
(br 41
(k 6 8 0x21a7c88745d4a46c89c35928b1fe9f08aa1ccd44d4ac722a21a91928f90eba8c351538897a3674a2c7ba6e261d74331c9abfe02bd)
(k 5 10 0x5e9f28b222358bd4dcdc324bd45852a2c9f2f4d62f5372517aa725f0112f14a53c6d162f53713))))
(br 116
(br 94
(k 6 10 0x93c2c529272173f1ed031927f212423991924f0b41a7c359ee99890a94e61ad864cc99a4e9fc2d072b07fc84418be818c8ff49d3f85889242a58d890b0e0ebb0b99a8939fe839f893a43354954b01)
(br 82
(br 139
(k 4 6 0x156532369312a1ad02c3055aa481338a683)
(br 144
(k 5 7 0xbbb344fa3683cf44193f2ec41a869f4385955c442ec8c9069f9e89f468832ed9b35)
(k 6 8 0xc322a283338ca0c23288a0e7a4459a49c29c6d3f3511b4990620e76505014455624c5324e8326e80906a92560b2b)))
(br 130
(k 6 9 0x7320c8aaacc324c22b014a88aa4c4e4898aa0d03171224988aa0e9340883a2a93aecbaa91fe55976455073992741927237152370749a7c9984fa029524499a362ac7)
(br 136
(k 6 10 0x96a2b1722ac71153699b351864a441c5e5a4852b27a96a2b173e8972ad3a097455572b66a049ea6a4d5761154991555b36565d25663a2e4ac9f9e93f172973366a12a41b362a8d)
(k 6 8 0x13f25661c1c48c548ca428a87b9688322a48a4cc33685dc559b35122909219e81cd3941a0463a462a40480919419873f13e584d2204b0cad9a31d2213f4ccd2ab80c566a8d)))))
(br 126
(br 61
(br 99
(k 3 4 0x14a7348c83)
(br 94
(k 5 8 0xe29f099c16aa3dec69125e7bb24244a5829ef2b21a979ef01)
(k 6 10 0xf71028d9115cc1410653c44c94399a24c4894ec32164da0e0a3dc4457305222cd95aa4409234bc2a50e66cfe220d67bcec750a92ca1d930d)))
(br 51
(br 99
(k 3 3 0x22a7317a83)
(br 94
(k 4 6 0x99c544dc6c41c5c61cbc4d89b1bd066197705)
(k 6 11 0x529924459a82a0c97a0a66a4c94a2282b0c3354a33622186499bc9b25449a7e0b2b095139404c993a365f1768d94d26222aca04c9222aca9437c15060fe5f20c20e9e58cbe83a058717)))
(br 94
(k 4 6 0xacaa28917680a532310629c5507)
(k 6 13 0x25e838a7c5c8bc1d7695a04499862aca648c0eb4f91a5e972261a5842998649d3e2e958ab63c4420e2e12ac324e560ab29cfc8dc55074f88363c147b89f126818b88b1b4912261a3dd52c9))))
(br 131
(br 56
(br 73
(k 6 10 0x243291764fd53759930d22e21a5c9febb9f93d4ad219980d6ff96945869d517a5c447f90d2748da2be44591b4f933152eb378eb12225b110a7214fbfe9705)
(k 6 10 0x2f499a2c5e9113fd3ebb11143443be576434f94153e649cc1ad2221c8d10e815d97a64840aec235772188a0a27aa2aeca2c6c4b8a143ce5f2c3))
(k 6 9 0x66c445cc14bd25288853aa4bd82cac948a74944fae6225e87fa7e0b21064a9e7a8284393a5ed164af9075ca4499d4bd958bd127054f91117156527054891b52d930d))
(br 99
(k 5 9 0x294a7431124894a4e91a66ccc66c8c2748d3366683)
(br 124
(k 5 5 0x20c669d4a7a7a44a1c336568d88d4f441b3666ab)
(br 134
(k 5 8 0x4bd6352c117134bdee8dd6d2324648443c8c43d8ccd418752b30549866aac9592264aa5873f)
(k 6 10 0x226c920a27a4ce0aff9a86d1727d1339fa469d90a7c53e0a7ba7a193331129f4e99a4549699a9ec8e4241443a0b2d1063254f3d3367e2e4539742acff4194e5cb3656a9))))))))))
(br 99
(br 127
(br 141
(k 6 7 0x8294c4391925a894f98c17cb931874aee4651cad89a6c829153e59a2b52d1324ab34a61127cab626ab)
(br 116
(k 5 7 0x4842acf2484cf35267052261565dc467e60a472d)
(k 6 11 0x10125b0d30489a569fa2a19c415569d2b4cd999133342a5362551315acd5587517ccd5da6489b0452c4fd56cda1a667b96c4496a2a41482a271120a89c553652c4b92d8ac1576d5)))
(br 102
(br 85
(br 159
(k 6 8 0x9b1765f10b11174aecbe530fe41482bf4e92f87f2665f88a0c938f94142ed33a7c544dd2d496c2a7c44bef3)
(k 5 7 0xbb22ae92222232d8abcc889277c88b8a9113e43395a79c56de7f0a0cb51b8a91127256c6df31f))
(br 82
(k 6 9 0x44cfe8b1611ee2219dfa22a889fd5a9b24a9c81ce2a890fe531fa256221cc671e64a9b4c843c955a14f9ac54a4c14f924aa7c45e6bb)
(k 5 9 0x105031cfd37112ec223153e4244752f8ff234d91512f1122af95691512f0521a7cab57699)))
(br 92
(k 6 9 0xfd465112369989d3064f051d227482bf429ba488a0af314f8887e94e0ac14fa0c1fa88a0af320ae94f843bcd4abb021e464b67e7b889050953de46bd222445053da95fa20a88cfc4691f5ec8dd29b)
(br 137
(k 6 8 0x122ad2f41e74f528f31fd5a8b0535688ab54ad3ce9e354f30ad8dc7c7f52aac455aa748992ac56a94fe15a2b4d53a4cf1512256899272ad7cc6e3e9b)
(br 82
(k 6 10 0xa7c147e95a254876a8878d9015650579aec8aa0290839a642f8fec10fef382aac55936207255681f6724ac549ca5a81c15826a88a9058c9cd037e88c98305232183058aa2de73b)
(k 5 7 0x414831e623715436b227c41a660a0f382a7c4cab5d2bb))))))
(br 97
(br 63
(br 124
(k 6 7 0x86cfc80a749f8675d89d19e0711136958c94e8bb226852271186c6c9f8952229b21c9d8d8a9202a52764ef3)
(br 84
(br 136
(k 6 10 0x958ff96aed0309b45481a2e95a96b22045d295131b1358fbdc4d9e60baab9e883244f37e8918683267a8714a9527a2759279974e9a282952a324bb3d25ae97f89120c673cd9b3f)
(k 6 9 0x12b7fc149185da57219fc344f682242c986895c7c9b82c6c4fe0a8abcc809358a88a99c559727fcb4a8a831b82ba48b840a1e5209b9fa1cf764a0a10129d025593b172569fc6e82fd))
(br 74
(k 6 11 0x754dae412186b25014c84caed01749030894caeca2b26224fd1579ad44ae0a1e50246875aecf34c879c5592a71014848dc5c9fa3705749411931125b0122a4467a2367faee5a66c853246de6a5)
(br 129
(k 6 9 0x4fc5387352cbc29556672464854b1b0a57e905202a5749374f52f2b33f889b497923456364550114e4553f55cd446ca5d20f329325fa51d3d4dc91cbc29d223a4cd5d8ab33cfe2281)
(k 6 9 0x14ef3404405ee4ae36335764fde71122a539153354ae90793254e5054afd1365391b1ee9f9ee224fd29325fa404a723696aec1ad76b502d5a89b53b253208daae2285202558f73ad1b53a64ef0d)))))
(br 75
(br 116
(br 123
(k 5 8 0xa2cd5025ec65211354b5231125a2ac52af66b01)
(k 6 11 0x1d45495681152992f4232819a899948bb4f4244bb40956cd888b93fe0a465215ecfc11a3a85dcd54b214a9054a60623e41d77215e9e43fd3f5488ccfd27177215e8a8cbc5dcfe0667))
(br 126
(br 94
(k 5 7 0xbb129a5c7c25505959233f256489764b49d80cbc246322a686cbe02f7)
(k 6 11 0x712742769650529122a0c14514f741922334cf119faa420241a7467272f75492752c4399b3f282ac91f4be02f740c5c4e92f25648cfc97bde230d1059f9111e45162280a765f03))
(br 131
(k 6 10 0x29cc77b28294a0a338ea222cd23f0548d8c47cffb1894cf5054367e45c6697a4acfe2a96aec4860a86bac4a67e2544ec365f03)
(br 136
(k 6 10 0xf94b43fe5b4b2322f8912ee1a2648fa1c5d548912ed2a7c88f93a832445499c4c90d2ace2bb66cfc9f89d97c0c8b85ca0c919f8b92449aa1b01978914063ef7)
(k 5 6 0x2f447d520bb90bfd7b0525a7b9224b5763de030d)))))
(br 93
(br 51
(k 5 10 0x5093240c10ea99e99b1b2fcfc528e93f5524d8a943cbc9f89b979bcff)
(br 83
(br 159
(k 6 8 0x1111024690f0d10e358878d8512ac8d88a149e99a1533d88890bfe0a10f1b0c64a4ff35c1e2a12f439947120e6b86a64668a526428a0606265055491b4857ae9)
(k 5 7 0x12f41ceb11517afd8fd8c3a49ea8b07909078a9e4958cd7c8a597819af9959cdff1b))
(br 67
(k 6 8 0x3a67e8daa47ca7e3f51141c44a0e7cc6d527110d548f217e362e45ca1aa92ae7e8512f8682067ecd7c8418e25125e445159f92f8681c61b3f8d97d5299)
(k 6 9 0x3e6363f4f31f31b55c7c749372f11b435112ad0a41455c45e6294ab74cfc17a82aa44867ea5749e66f))))
(br 117
(k 6 10 0x489928719a48a9c4bd1b3fe0a868673fd1f5587c99280ad464a5ea94389147c86c6d4e9913f868a982848992a94385ec3438c1482a454f07)
(br 123
(k 6 9 0x414bd07b54b25fa157352f5d22d4a90ceab29e233f0875a839a1d5222f11324326227ea0299539015ec8c819d20e6774c8cea5)
(k 6 10 0x1f277079be55620e7cc7d0e1f31f12264bfd4e2ac8705a9fecd7c8a505f66cfcff54a4ccf1b0749bcce4fd5609fbf4cd5499c4f0fd4a505549bd2641c5e8913260e4f09d6484f48cfd4f03))))))
(br 93
(br 127
(br 141
(br 124
(k 3 4 0x56cd4318992b50ecd)
(br 79
(k 6 7 0x27b35043cfe7b1117a4d622e9246264aba08a59a8c188c8418353399151328941cc131860cad354852705)
(k 6 8 0x60d4c5559a9ecfc24e0a20e6098d4f2b27a74a2a24e0a132635392114a8ad4d3f43aa4398893183a4db511cd4ebd)))
(br 131
(br 73
(k 5 9 0x12d2531541412b2d88cacf925b0d07d3884c8f24b5834b4fc5454fb6aab334a92d4357321)
(k 6 10 0x4844f94f2b13e484e645427aa720a9ea7e232b13e608cda8aab21053c467af931ccc14a3ecf4c14b64323))
(br 151
(k 6 8 0xeb3e4c1a99cc2f65a3acf9306423e521446666323224296a661b2312d548a927af98884ccfcf9306424b42fcfe1a93)
(br 116
(k 5 5 0x1211325ecb4968a52f642531119989fc465a30441cfe4267)
(k 6 8 0x1832b4f97b0522a8692b82dac13f41cae5a3053f9089692a7ca5c9e92d3064282a7ca619b354fc95cb4a99639e93d95a7f2125a82ccccf11)))))
(br 117
(br 96
(k 5 6 0xb9908938b92f29c6f81c1414b179e88d2ae0af9)
(k 6 11 0x10d0ab829211bc87256a786cfc7cc7c19a96c852982cbc5e91f7c815643d0df24957b3f86ab4a0a524860a0873190549cfe1b070bd8f82452a41d0f3f8695f4bc3086f24d2221a8caa4a740cfe0ad5))
(br 102
(br 124
(k 6 9 0x1071171103c89517d6b454ca042569ecfc58ccf1f8893f45c8ac9c4450e3bc7de6ab071569330d0ad132a7278ab29453a64bf1b)
(br 134
(k 5 7 0x4b84390b3f55c450525e2c6818385f0ff0705f45a5e2299)
(br 129
(k 5 6 0x40c55210ab74cd44cc1453c9e20f633f8a52649faacbf11)
(k 6 11 0x454fd23655c442648da95d214a812e40ce5f9faac52c6e2214f4095711156e912388a0b2f27f1b22282c1d172110e5c8f35589c8a5ac8aba0bcc29682fd14aa49724cc1445497558f352c450317))))
(br 92
(br 167
(k 6 10 0x1012071109540c9f6a93f889d33511727e2213f1174cb410ea96a896c5d4a4453efd0938389fa1c9f8884fc9e8727dab0d)
(br 147
(k 6 9 0x1d2a51aa3060a20aa17e8415fa5f818d586a0447e3295a5421a7f21daa3a4fd52aa47e94b6a8f305348a82d51fa96b060a415d29f)
(k 6 9 0x16312e52a1c6a9d30325e14a878bbf50d09321e0e3a433a1d4aa91218398225717528a52ad2e4648b90d9fc1d0e951aa608674649fa1b07438c1908fd22283cb5d29f)))
(br 82
(k 6 9 0x22efd2b43e5023e602f327ee92164f642c10f95691f7e90527b216085f22a7c9fde6ab0be206e941456be4fe45cf943941142f31413e52a82b04e94fc6c8aa0240c43a7e4ad5)
(k 6 7 0x23443436c95aa20d7aad0d5828d57493f43aa47e982748e913220583058da1a0c986a54e9202224c19290d2fc15aa9f))))))
(br 127
(k 6 9 0x24f0d3e486bacc113520b2b0b94fc84f925656b366711066cac95a02a92f666e917a1f266a9c7c9fc528cd7c99e5619af9568f91fca49827c9cd3f1b)
(br 117
(br 143
(k 4 6 0xad40466a2660901226ad928cd2b636f9)
(k 6 9 0xc114782b544158245866a069333ce50128e22d032a44c8a16ac3486a7a66be6724d466be55a4f21a236772268da6c81a2a4f4cd7c99e7226cc122a86b550630602207151ab0d24e8aa4a8dbe55a7f))
(br 102
(br 63
(k 5 9 0x8315a7ec9c82a1a4fe22f72221fb0d49495c467e1d28899cad8a9f303105153153e64ef3)
(k 6 11 0xe93cc20c8da4d033384cdf28b7991128646d268199c439fa7494f889d47494f21e2283087889117cab443849a66f945bcc9f3f052c6cce4acf7454e61e60eef339c6df23a4fd1ee99c452f1f))
(br 92
(br 75
(k 6 8 0x4448185f9fa3e672063f9031aa7497e7e8fc042868d82840c15fa74882c651f21a74cd5aa4644b66681d3e229f)
(k 6 9 0x7327e670673dc88ad67e11a671054084b65705469cd829f036c0c7eaa54a2c68324c136fd3560a74c0e7e10593a7d827f))
(k 6 10 0x8b999ee8d83fc6c2371511b3693a56be4ff034dc4c354f393880b54e94460640c8b25e7e07e9827c9de4e7312739a5e3e24303083548c12b5f28189ebe50579c9c22e364853581c4cfea5)))))))))
(br 131
(br 97
(br 94
(br 87
(k 6 9 0x469334e9ec79a2c3cd164baec23497244f62441ee56975d94c1c5d64b90e08d5dcfc3ca4b2b3da9c4a8f14e87b13a789c5226b22a4ad01246c220254d23332728a89e9c5e32b21895bc5e68f)
(br 83
(k 6 10 0x3c487c350a1ec7f9ad3aeb13695887caceb3c84b26ceb1f27b4ea5c24238c34f121a7891d74a044c9023890aff9f83da64851948d21e3648491ca487c6c38bc40e26b9fbfcf2bb)
(br 82
(k 6 8 0x4eb4cbb0797888795c6b37a2c5d9d622cbe3ac1e5e2bb3b88f9ec90ba536972064e9a62450106fa9c548c8cb033c516257632752e8f)
(k 6 8 0x11e3388742b4c9f8678192121da697069a1f2b28278c6d1e21c3da5c674da741bdd65d8699dc2e4ee7b3ad2e4bc74a5e1c5226f0655d97d1613237c144b8dee91a680a1e5da1d36a9))))
(br 124
(br 93
(br 102
(k 5 7 0x26c4d94a20433a2d325f13271132a70e23c843d156a95)
(br 158
(k 6 11 0x284509c486a5443a9c9192390a1a21de294892bc50d2064096f299f97d1f0873892a1e48753c3c28495a2a1a1ad332532b3cd024ade2af1424c94e4852a254a79fa4612e53a6666ff)
(k 5 7 0x14fa29361e50b2107125ca14a8f182bf4428a143d1b4a93f50e0b0d)))
(br 141
(k 6 10 0x43415257c35928712b3253a1fe7713a4c90aa78ec844e95e06342a3caf15e8b8ec4c94a829cab213aa72b6a15463b0510e21c262674ca3d6a23d4a26c995b8879cd4e14e595855ecd)
(br 69
(k 6 10 0xa52c9e6771013ce66164f39f97c89a064f4fd3366619c549d49ea3af39f9bc4ae0616f52bccfd33479a029d99a3c2567a8285494b3d476270f0fd336661c4753591e4cde6af)
(br 77
(k 6 8 0xfd3c92a44d2b33c3c3c866aa4cf0321e4c9033c482a74975284ea3b035a93f252339bcff10a33c3d52d3)
(br 149
(br 87
(k 6 8 0x95869e2930e2174789e4cd414f6a70fd3366687a3c1facd3c44792739ab84ab34f19f8fd336666b)
(k 6 9 0x66a9c6693a8f04f43d262530f5389d47c0c13a4c90b3f10b0f539034e50f47b4c2567e0b79eca50d8790533501254ee21f1340495478792148789d4792c949ec4764266a644e9a69fc154e97))
(k 5 9 0x27266ccc42a722bde2d31230fd4f4cdadccd5e4cc918fd4f6675b6989fc76067b))))))
(br 134
(br 130
(br 117
(k 6 9 0xb94994f530f121e7195cf411739479512735357cdcb08ff2cd0c90891ac9392a4912eea23fc2a4e2932dcb214e5ba443baeec2544538a94991659045d44e2751295448ea575938a44df3f)
(k 5 10 0x95579a6053a5cbb7fd844587b5dd667e87cac11647d463a11e8f95e9107b9faeeb31b))
(br 100
(k 6 11 0x34c2a52e57899538753d917265762ecd309953c0cd72f24a40d6e40cbb14e974cc8450d760bb8bd66368714e25da6133310719493359818ff12d4fd1bb0937315657695)
(br 142
(br 102
(k 5 7 0x15e288bb5088f25d6a8115e1c552750bb29e061441dea2b5285d699)
(k 6 9 0x2849d42a042754f030754ac8b2ec5d89d539ae072f071174850d6b54085c94e4f16e2754e6b468389dc8d4dc49936b93a85da9d3321))
(br 136
(k 5 6 0x4b95e21da614ecd81a4496866c5c87789290d653d3f2fa6606bb)
(br 117
(k 6 8 0x1c4a12ec234a1a7ebbaca1c5da1e11abbaca542ed424c91a3ac845a96e5d8ea16e53a442f8d6bb1d532cd)
(k 6 10 0x43c2545b932254e32d43d2191aec7f8cd579a63346692e5dbfe7e87cac4d947566562c7474fd7703))))))
(br 129
(br 142
(k 6 10 0xa76684ea951659226808ef21097a7e5f5b85d97d2e13f5b97c5b9bd3646c5cd8c5a9c51e13a6b1e694cbca7c4c87a9f2153a041d6972be2e65e770bb4ca9cba29d9aa9)
(br 136
(br 158
(k 6 7 0x19e7e47cac254a7959370f116334951ad3634c9d53bcc58c538b52fd150226c66a9ca97889726d72bb)
(k 6 7 0x34c4aa745395252869a9c7492a8f46c544d96a29c45a3e2a26c459362551ef31224592a1dc9b40aee8acd))
(br 148
(k 6 10 0x274cd0a72c8ce798715d8712dcbb0852c976a746cf426ca72667ae916a2dc8f1215ba659a12e47ad4408da2fadc2424f9ca9d1b151764ad594e92b2eec619c912ed3212aa93a992fd)
(k 4 5 0xce9945c2764a8abcc2553a8a9254e5fac9))))
(br 139
(br 69
(k 6 10 0x153110f33ba9423478ad4adaa478a94ee4f26649a028e9e647499c0552475013cd4a5f202798409c4d6af0752451d3cd022228ea056a3cd4a8f)
(br 93
(k 5 8 0x415528712a13c953ba5c4a88aa7a4bdfa8e93d02a70871ad02af)
(k 6 9 0x810c623ea76982592a8f145585026b57cac539262951e12a8f1928ea4d5f1b1524b94e57864cf4cd2551e25a66a82811e6a524a96b25e21529323e0aeb)))
(br 144
(br 69
(k 6 10 0x141078aed0e2ed331115e2d4ce879764c86728a66964bb46874cb4eb29057cdc5bca51b749371334580c74498d61e24ea4cbb95a3613a669be6705)
(br 84
(br 93
(k 5 8 0x4147885d296822e487bc4ff888f194cf44a90543936414ef2d1fe29d0a19d371d)
(br 117
(k 5 6 0x49a15933d1322e53a25ca766c144b92626e80a4cee2654f1d)
(k 6 10 0x4ccd314e47449c148eba43b87d53a652e578ff17253cfc3350553abcf72b099a0a5264a3a29c9382c6c8d8e94b92344c8eba40ef2d474c233a65a69b)))
(k 6 8 0x828a79588729e2ad310e4a44ec154eeb0d34d9291d47fc16564a50575a5c40475829d2af2823fe224ad1525a66ba6522660abb)))
(br 149
(br 84
(br 130
(k 6 8 0x25c57838bc487ae4de9311f37a6c3fc7fcccbb47ec627f1d499dc12671264e69c8acce487d04baa7)
(k 6 9 0x454264e996887a65fb4125a8a9fac921e8a875142cd7eca499a1e3362a96c44a8a8a46e261fe972bca7668b922cbb34caf46dd31d))
(k 6 10 0x14b412ee5b01057bce7a878993ce5b111321d652fd19223caf88866a3653152824cd1b43e7a13d8fccd0f3f443d732d4b88f4de2a15f1b12eb93fd7705))
(k 6 10 0x46dfb4122a46dfac927a3362a22d1b7eca422c3fcf12e67abb99822dd32d116cd79c44758eb6685cbcc98a831b74c747993645843ae4ff5d9393fc4dc76364641c4de1c4ee53c75d705))))))))
(br 105
(br 83
(br 117
(br 134
(k 5 7 0x8d14b485271d25252e2ed50789529315248b567e204912367305)
(k 6 10 0x4f6528c8938ec1411b3d94a024a62a8e878cf4a982cac0972b20287db60a2649322e3b2124a08da5a7af32b2a5c74ad8a84e9ab1d13d40ce60b17))
(br 142
(br 84
(k 5 7 0x5d82aecf32365d936c906f4da641ccaf958af8d93693)
(br 124
(k 5 8 0x4e98c8b11b0e2bb4686b2ec8f3cd02af1262ed329b132515e6a5)
(k 6 11 0x8d0b2a5139a58af4565617c499d2af8da045c852a2cb22532f1722c9764dcf44593631c4d030311b1ac405514f6964b2ec9b4084da34a545c844988d0e248a4e0b0d)))
(br 137
(k 6 10 0x40c46be4959f24b101416563546491af120a9ea062e8184ea7ac97c9ac6a8a94ca069b2420f156c5d4a203174842b5e33d2531522e7cc151a8b)
(br 152
(k 6 9 0x152d512b0da31aee1a8d0f37c8f31931b0878baec1f33d3f4e72b4a85da9687111818d58b9f2f345a948687ca1a8d32652234c93e52b799213e46ac350e1aa39a549eaa5329b)
(k 6 9 0x43aec489adab170f3528f34a5210d64f577176aa5421daaa92025d93d79be486a06484a523486a1d762429e9177ea1a810ba6aaa68ab9)))))
(br 87
(br 94
(br 139
(k 5 8 0x1fc55d4fa0945ac86ad056124a86d64c2504a2d867a4e49cd16a66b)
(br 146
(k 5 9 0x28a7590135976950d69d21a406961ae725da444aca68f0fa48d21324ea3d86a93a6b484de9b)
(k 6 9 0x909ec6b11e25c8f2e880bc55a1ac4b975236a87b26c4adaa6b37d04274913d87b4782e45db56cf211762e4f73f11f2b2989709d64a564889727491809bc82a027c984d733)))
(br 139
(k 6 8 0xeb0b94092a8d9d6930916484a9d67f4684a9fd76530a1274545456aa4438a02934083a656a527a75901a2b552a6b)
(br 124
(k 5 9 0x909ec4850f9e9fb4105da1d053ce7a7eccc5161a23e3ab513a0ea2ea54b5475263cd4b25)
(k 6 9 0x1c464a3c8287527abb6a90516a2d60a8d20aa517644e8292b565624b051d6d586a543264242cb39d27d1012e4f626ceb42cdf3f0df2ba087b14c3d8d529c84324c649cae66a9))))
(br 77
(br 90
(k 6 10 0x2430d21a54c451d10d47553051058ebe44c511476062431d41443c461a4a898c3545475f28d2420de3bc75f22b51d54880bfd2a9913186886a1d5225b014352ac9)
(br 146
(k 6 10 0x484354c9568d55cc345293243be443882a94d55ca542ed2a82a42648c9478919921854a6b0615c9921854a953f923294c9438611727f19291274debd)
(br 160
(br 94
(k 6 8 0x852b4d50899fece19e1e7ca643c6464088f528612052e8b12a43a3a758f915a6acae264e490b55726f)
(k 6 10 0x8a8f3969154a92d475d24b49d13b1d82880a5496a3ae90de49c1656a912a0fac9474e911337b5474a6552355732110f9e9faf9))
(k 6 10 0x12b213e490889c848acc512bd23a8889539aa45ea427c880c76060ff80aa6bd07754c845dbe44aa2644e3b034c85eab41f8be43aed174f))))
(br 93
(br 127
(k 5 10 0x2d43f9332650ebd10e10e82a54a93e8955a85290e954cc8443c344f44a90e9ebf53221d6af9)
(k 6 9 0x90a2c3e4bd43c948b9aa12b39a646a9e3173f89fa2e6b43a545e942549251165f52c744748d508e921d521053ec8492c0c4b94d4ab9))
(br 92
(k 5 6 0x819ec9591d908eb5ed0435495c15523ac7b5eccc4994f17e1624dd717)
(br 82
(k 6 8 0x23a4e60abd2164597c8187f891788b2bd3589d3c485a3d17131924587fc1447af66648447af43c6272ba0a2e95)
(k 6 10 0x216959d217c48a3e2607d3b9edfe20b2b0ee389aa4cc842f8a717435d6a9078c5c325e2bd898992f5221e31705f78a02bd435d6ad)))))))
(br 93
(br 129
(br 77
(k 6 10 0x9f4bce9334649e44f9114a51d4985f5b93247592b525e918b90f22e59b1d228792559221a8e9aa752f49990d3c3ca42545212769523a869e59325)
(br 117
(k 5 6 0x978b5499dc8a917264f29713f928f18b9fc879290cd86c767ea7)
(br 102
(k 6 8 0x79a9452916b70f152881435327f14a4ed1a23686a5532a70997ca422b29986850c94508a25f40890be42367a92c45e21ec670ce79c75729f)
(k 6 9 0xd54347891b0d6d52c8f10d68eb55e6a50fa5a8fd2863cc7488a3ab5b184b1ec9f1213e96a93a78d50f35293e7d10d94a3a4fad4be0f28d2954eb9))))
(br 121
(br 124
(k 5 7 0x11d1324ab342355e66d1443d4e9294a4f525579332d438c5d9af1)
(br 139
(k 6 9 0x8d14502cd19ab94042bd4e21c66a7cd6334af9488b1e46b11a872633d6ac544a8a5438a2a82eb4c62a52cad92812a7f52bacaf968812229514b2d4959af1)
(k 5 7 0x872553657cb4949aa5cc74748eb2bc8ea2a92a6daa4b44dc55e2bd)))
(br 153
(br 124
(k 6 10 0x1051fa4ee4af113b45e7a4bdfa5e84f43d1494892cf42867afd2f68aaf09921c5e90e4ca5427ca6398af1e4c6a79ebfc4590e4c9454f53e0997fcf52a41421de33d14a1c51a4c84f94c7342d154ecd)
(br 144
(br 102
(k 5 9 0x6113e734acb5fe0c24fcb5e31102fa665b290b93fd3e494a75b93305)
(br 92
(k 5 9 0x60c1488cf403ca4ca6955785f12e535295207529c44d54153f2d)
(k 6 8 0x2b2f135482a5a4fd2d7889529daaeb1294151a41446d557a4043aa54296c253c1cd3e99b6c465a17c5ea9ca09512646388a567aff)))
(br 139
(k 6 7 0x3ac1ddd65ccbc18d2e43c7c789aa1fa874157246cb93c59a9f08d28a8131865204b09d644501a2b54d61525e994255264153eb91054fb54a6af)
(br 149
(k 6 8 0x1cc3b94e4fae4949054fb34eb2225e8b93560a33652af13e505fa80a520ea4ca544ccf6222969ec44aaca4b195256d634ad060aff)
(k 5 7 0x11510e355d32d25e2e4ff88cf4749aa8fc14b0925759157f8329616aabc78bac4fbfca6bd)))))
(br 145
(br 139
(k 5 7 0x4386a98cfe304d54fae429cfe4fb343f90e3548d318c92f4ad27a1c521a2b54d6af)
(br 124
(k 6 11 0xf13f4789292f6427ed3c5289ec8435bf5fe21d012553622d9a9928a4063a66ad47f84dcc61a294ff14a43cc5fa10abd0f29929490bfc1c57aafa288d9ff218e94553d9aa711b4d91b529594055f25)
(br 134
(k 6 11 0xa895b2565a9f19a0e2af21ccdad8af4aa2c137217f99a5cad413243caa9f22e9e2e51d0439329f8d9163ccc45ed16f2a71e325)
(k 6 11 0xfd47496c041aaf19e8d52665a7ea54b919a3fe5a8ead47885ecbc95335faa713b1aa31abd2a5ec946694f14f78a54669fea72e67a173412525e895405334f968182511e5d2a70bda7c063b21))))
(br 73
(br 117
(k 5 7 0x4164b21082c952b2b20a05f9fc156a4ad3f4cc345c882ae55e07178871869fcef17)
(br 149
(k 6 8 0x8da1a39c7445cb53bae44756a1fa86a553249482ad53e9b1724a5059287121b1d2e62eaf20a4a8954c90513219e0a9510d1d50529ae56aff)
(k 6 10 0x41427b417f9418285f2e63b211258ec347e9323fd6a4764af90389fc9f8e8a0a528ea0a7f27d7220ab957c5c96a3a8290513e579ff2d0be808b55cc76420855cad47fa65258688e9729f2be2f0b)))
(br 161
(br 49
(k 6 8 0x4451d0cd8dbe44159a58caf46e3b211aa2bd2a2bd1d5392d27d723f5f22e4eb90d04408a727d9a2348720a88a7d723244754e8127d5f17)
(br 57
(br 124
(k 4 5 0x26446dfaa547428a955a87946d4ecd)
(k 6 8 0x1324456ae90a09157305082a7d6a4154ea912d8792d2842665ac9a09114156a9514a439324f45a9332d4152a44480c742e4d58ec153f211524f8eb21c66a7d2a13264a5488a7d6a4ac82a7d4f0d))
(br 139
(k 4 7 0x25c47e76259fc46cd55290d46d9a5ca7caf)
(br 90
(k 5 8 0x26475c152b2b19b2119a2ddd70d19af921a4359a415729f)
(k 6 10 0x4f93b4a89da7d732b29e4153f2121a27e4220aeb9f8579ec87cee56a721a2f4a9216a5102cd0bd85a6c8292186bae7e4045290d669d69511f43e763acf6a7958d5434869aa326369b23686b353e99)))))
(br 149
(k 6 9 0x27d010ff9ea8a3fccd4fa548e9722433d09f4ccb4fd4ad040ff4aa644ab24fe5b84b53282a5441622b94fad44a642242ff4c8f9434f218c529fe994a8b72944aa659aa7)
(k 6 8 0x1295044cc7496a72a0c143b8a0abd164c5411055aa832d4fc2c25a9f5a932265058dc344c898ad5414a84a94a4cb354ef9))))))))
(br 87
(br 117
(br 134
(k 5 7 0x4edaa5ea0a8b98c29e0a4a478c164a1230511a4887140c762e93)
(br 94
(k 6 9 0xd72b2568aa033312b4893b2529c355220d6913562a44e020df13788d5256f179a2c2726ac1456d4b95a86456a66ba09414841aa64a062b533ce4a9b)
(br 139
(k 6 8 0xf123a569e65d1e63c54e29a343c5e6a50e25491e1928ea3c649c5023245055a5151b154b5e21531d1e21949714e47a350254ce60a93)
(k 6 9 0x8ca7b050d524e0b1d22a8e8a094e938283c516f318c3c6524960a934acac4a453c15260d58994e999ec53a4d52504d54a50547421daa8ea525925a8e9d51721))))
(br 121
(br 124
(k 6 8 0x2725499a9b0e654a2c668bd11192cf4cda2ccc2da66ca60a0f64d9f449a2ca2a9e7a5143e8f649d2e4af1)
(br 139
(k 6 10 0x78d151d08aba4952fc2c539114f47499a8aa3652478a2a9f156a8236272d12a53829d1b1111ad52f4e285d15e28b)
(k 6 9 0x336228e9255e9ec152d53c4a68b11196a528ea4a9b0e9a28e96a88e97b4524b293562a52c234934aad44ac94a2a9de22528b1298ad16672b)))
(br 77
(br 137
(k 6 9 0x4151520a8abc41ed9249878b552a4948d8c943e97415ecaca0874a3478952d532652354ea494d53257b211257888299b392b61e474508c278c9636f9)
(k 6 7 0x94c34bd1ab21075459054f8d513eb54961a27c9520a4ac943552b63959cc2564212b2194854c760a93))
(k 6 11 0x94a0b2b0609d52d475161d52a20a9f22cbf2120a4156a92c34195161214348aa06b31d5151a414e95c9533584aad51f17))))
(br 117
(br 94
(k 6 8 0x12e48a9481a74a70d64fc864152229d3a4ba6c15af12032f998a9cbc90915a9c3e268184e67f053c5e68b)
(br 134
(k 6 10 0xcd16a4ec94272a8a056a53853c0d171d12153b54495313b91d908399dc81a2d9a990879cd6a4fc3ba64a723ab522d2705)
(k 6 8 0x414a529c6aa524ce0a590e66687344d4a54d36751299e840cec66ca64a2526a8a726d0279091949aa8b8a92127a0b54ca4b4580a063b03)))
(br 129
(br 77
(k 5 6 0x23a7909f4cb348b1d2898459e63a14e8b66ad421ea73c90f1e68b10c4ca9d9b25)
(k 6 8 0x23aa75c89d09740ad4a7266269313252d4e1e274a3c1e676a75287f1339b93b92a3c9488d9da9d9a51c3e6d73312987a9e268b))
(k 6 8 0x173054fa5c8b0bd2427cc4d2e2a67c9293c6428b87843e268b8da6c0a520a74a6e7e8b5e90f27a8ea2666a2df2f3)))))))
(br 137
(br 99
(br 77
(br 76
(br 124
(k 6 10 0x3fe36889118691a66aac69a36434cd88aa4206929e5060f31d234cd33adcae99a8691b8aa4a33622ad)
(br 138
(k 5 6 0x29e671fc9c94f4e683051315065e15b418dbfc15a8b34cc301)
(k 6 8 0x1033dc8fadc81c444451d7b8d54461aff0b73c854cb5d247525445ee1851180c8c3fe1a88a24969ee81887d048ea1f514442a4ea33ce60a1ee81c7454cb602a5)))
(br 146
(k 6 11 0x1152946a85ba226aa255648d7a52bdc3aa221f4ad6a92b43c1e50ead52bc41e48b1f56f0517a4788f95e83474bd5b9033c42951543a855af9)
(br 69
(k 6 7 0x8d8ab54749aabd22a1857a222f13e51a3e488a5ef10f30152ab41acf742d1e22480c5456be55e17b013e5053de1eb7)
(br 167
(k 5 7 0x2027ca0b3908778854e5abd80ab412eb78e92d5e85bc560ae914a2be2ad5)
(k 6 10 0x1053e47ca0ab716e2dd7a8508f2bd7a404f74156ee91f205bd4e5a8ac04f95e88a8bd96c04f93c54aad0b72960278a0a20282ade2ad5)))))
(br 85
(br 47
(k 6 11 0xa788d5699cf306aa566614a792a50e4043cab52e5311d3348d8c8cd2bcc114a60a1c97a78c13551d20c8ebcd1225d5a610fe1f2831117cab59a12d569fc74a22837fa64419e651e1e3ce9e8b)
(k 6 11 0x1e7173fc4a8f9475123e62e2548930abc448f9225320989b4896a8f93fd5a60ccd0e4444c91715088a669e2229956be59a3a4f30e93566645c544cd1279be40bb1d5088eccc8b46b055e83))
(br 105
(br 69
(k 5 7 0x17a809e23c501234faad047a1ec17c82750b47b060a11e85ab5e2a5)
(k 6 11 0x5697a2b54a6b20a2955a1e2a56aabc3e43a9230552887294c210b6aaa4ad09d16e4aa5378408ad3787cb04d5277251e2ad5296c579522f55a633e83b42c4055a3e511222ad5296d328f))
(br 73
(k 6 11 0xff1828aabc305723cd4a378a57f91535480a0ac1579ac2255e528529f34b8b860a96161ab0b334b91e6a5378c1046bcd018a9827cabc0eaaf78a0260a94fa3347caa43a9314450154a95328f)
(br 69
(br 82
(k 6 8 0x4542d0f13b7bd3c194fe276432324b7ba168f0f12bb159784555a872023c5f21ab713c5018a9be9e6b)
(k 6 8 0x22a6693ab70a18a9824556e12b153e57a3e4c110b8c97d1aaf1ee3c5114490f2bc7ba1e5f91982335f2122bd264a7a362aad))
(k 5 7 0x879eead15b150f756be4488b950932b708d21cb6af))))))
(br 97
(br 124
(br 121
(br 87
(k 5 7 0x1ec8baac8b09cc962e4d5168914b3d95645cf415f3dc6d4f2b)
(k 6 10 0x2ac4ecac22d1e22c9b26e4ea2a08525a6ca7afcacff1b1568d88ea6a5727b4727a7f45c3c2ae9e9e91b26cc613d3faae2e29e9b9bc9b9fc4d56a5297d16f7))
(br 136
(br 85
(k 5 8 0x4595e3342ccf4cf394ac11f2786c043d854a7489214a210a4799447ad50219d331d)
(k 6 9 0x2569d3da9c27aff47d3ab707b23e963c656af0c98694e1933d1930d54864cf55e8712b538af15f2b22d1f171ee136f78689d22cd323e4dbdd061173d13d7fa149ea3a66a6cce99))
(br 141
(k 6 10 0x1842acc645a3c4c8f6214993f8992ac3394f3714ea89e2509c44950d7885150a74c947cac458ce1394c61b0f3fc254bd959fd0a19d3222c2f4fe459d445b24368a56699d1e9b)
(br 91
(k 6 8 0x95937251252892b26d03291039c89ca7657050f7359369926615e6ba58af09d8795f399593943d0324af74d98c4e89d9493243d4f15f37828af53c8f26e4a8b)
(k 5 7 0x27a40d36959fc276061e29d325160ce64a8452992f1699413c55e8f)))))
(br 129
(br 138
(k 6 9 0x64a6c94c943d8794d89b45adc08d33a02ab9a853a0448a365282ba44d848a6cfe07f4d8f72f3fd4e2451f1b)
(br 152
(k 6 9 0x12f45a365b9113a5565f1561523cb24f68da9c64864c450a43cff2227f4c91122d6e4bcff74a6c9aa521231b122d38888dc35194452a4d50d0ea4c9c5163a49bc6d7a8f)
(k 6 10 0x1162f936b713982ba49a94f2a32b868992ae3b111055b932415d241422ca955c748e86795b36224e422280901909ec405214d99dd33526a2760a88c96eea5)))
(br 94
(br 121
(k 4 7 0x2460a49e02415e2a54c487a3646d161755f15)
(k 6 8 0x48a947b852d049182a029921e264fe4ad4e14a8a8a548c148aa1a45656f147c6c4852e578971e2a58284ae5a972668b26a96abe022954728291c7422e9e4dc05eee9))
(br 84
(br 121
(k 5 7 0x237357ba1f3112b2569b3f8f157a948d9161167f2be5715)
(br 116
(k 6 9 0x26a4ae232d12e4585f6995f1d11b2ae6a14a4daacb946e3af712b968811d4ab9a8f746d214ae3aff069bc422e567dae83fcae5a3fcb946e3b05)
(k 6 10 0x404869054cc6c26ca70c94397dee09786bdc4bbfc86a57014c8ab10e55c0443956f70834053a66c152115b318f7b39170d11b7f8a757cacf711)))
(br 69
(k 6 9 0x4ba2b0522b010f1748a54788f80857c4455ba5ee79c5c3a457c45ee0ab8eba603210f13de4a11ec92acaf8889b222f111f058d90123687c1488bdd6f0d)
(br 74
(k 6 9 0x972be42e912d4b95f110ab14ec988bdc46ce915e4bc4657050f72bc4b4f786a5e2220b1726c4b9a657cadd30111557855bde2ef3)
(k 6 9 0x25aaf0af5292e8ec04889d27983f95e6bad8f355bdc978d3888b712f11808b71a64b89157c45e2192b70ab26c2aca65b8f75b88a5def0d)))))))
(br 105
(br 83
(br 124
(k 6 10 0x46cab222529015591b088a4a7d31cac8b64a3c21d0a37936990fa21e8755855c3c8308b9791b879654ac1)
(br 129
(k 6 10 0x11d13264cbc2b4e90db114693264cc4205322ac994dc544cb0420532116338291b05b60c144d95ae99d90f2b556a5)
(br 134
(k 5 7 0x1ee4ade255c443c5928f0913ad1a64ab4879ee9188b8a89ca973545c9cc15d6d5)
(k 6 9 0x6ac0440532609ab051aa78846a3ae90ab26a8723516d580c8482888bc5016483ae0b2b4caa4495aa4d4d52b4305031d74a223546ab06023046abae0b17))))
(br 77
(br 129
(k 6 8 0x17a52ab414a6f6a9d34f0de2b4abaea643a4de133314051147ad4368a5264c92f662294c98a89923df325)
(k 6 10 0x20aa90d582af50d24a88be4748f76a83aa0aa90f1569aabd3e8529aa951aa47af64a1f2ab5a846cfebd0d537aa5332b1323a423daaf7548993557a20278af464c355a8b))
(br 87
(br 124
(k 4 6 0x92a1a9ea24234ab9592b4f4b588a4a8f)
(k 6 11 0x1aa444e9354ad1d26a9be6aa908f2b56b0d0fa4049ca1af15687b0ad46c54eb6aaf44a8f13557a1e2bd3a475b5506102318a5455566108abc5015e9f455ad51f2b0a4a829c88d78b55d717))
(br 85
(br 71
(k 6 9 0x3e44ad525753d475f23e49592984818eb295f29921a7c90f43888c352b40d72b51f24de6a15d92a7288cd4752b54a8b)
(k 5 9 0x23a958bd56a9440cf94cbfc87a4a11a67475018b88ba1d6a474a7c050f45852a2d5a5f))
(k 6 8 0x153053e423e9914a4ca3d5311117254f911e8b52b045c9214ad17133031054e9e28b52ba44c88ba067d6490352864bc42947d78cbd7aad)))))
(br 85
(br 69
(br 87
(k 6 8 0xf1445013e460a23352027c964748b7295aa889f2404e9304999ee3ae168f9aa0c8a94f9a8eb8ba561134b2ae7bcac7bd3df2f3)
(br 71
(br 102
(k 5 9 0x105075c363a4966a45d3588bdc294b7c46624d62a75c0c9595a2b5371c67288be4759113e5eef3)
(k 6 9 0x43456be43551d8193d4a4d5868ad7ca147cbcc46438a6f3d21e2e8ea79a24d33523a1033533919808891b55a7989cbe43a95b4b2068d8e9445ef351529c9eef39b94b266759ef353ce16a5))
(br 135
(k 6 10 0x21b1b3cd1934a9c237353ce8e5f1d63e5821ab414a5053e4f31aa798f956cd4be8713540c6088756be46ac84be0f9ab8f98db0480adc16642d523aa0a6a7cab47cbcd4ea5)
(k 6 8 0x13582a0224ac127292ab5117cccc66c0c3dcf3528609ab351013e66ef375856c0c3e55b1b3ccbe404f30b2419e73d4ac3e5ee7587594b03272f9b7ab54e7f))))
(br 129
(br 83
(br 135
(k 5 8 0x3ac850c616d5a7489b4549aa94eb929e475a743e5053686317d02c1)
(k 6 8 0x854047c982888529b4b6ad1118ea024445d2955a7f0e98a8ad7c8e914aad4b8812e5834f18224e224463a50d0650cf130436c455aff))
(br 90
(k 5 8 0x24c9b136970ad334be1b5367f2022b47f8d8404ad88cc48e99af97b88eae5828f)
(br 76
(k 5 8 0x931fc6b0449d4ad2f8a90fe4b9d4ad47d2c7588366a142a4fe9b)
(k 6 10 0x15a7f09b17d2e2b45e95a3e54246cf74dc94fe47479304335f288a3a8514a354e93c9ee23a8115a6d60cd43c9353e5ee15b3d4747bcd583171f21fe363c8f97b8810b66d60c951e61))))
(br 139
(br 117
(k 6 10 0xf9040a3e9725354338fe3e4d55786083ab06df052a460be51f391e20fe1b4c147ce447c95f2ad08f96815e899cc752508f7b94b9ccf5f2f3)
(br 87
(k 6 8 0x8f3c4475d26ac04969ee14cf11e223c5388cb512f30b5479062228ea3dee79b048891d6088f47493c947bcf5e6f9)
(br 123
(k 6 9 0x830cd13da590653a95e67f22244879a05117c88160888a2497305721d288a5c88be59a23a8095b4b0fef320c369013cc994096d4a8f)
(k 6 7 0x105183012226095af905bd4b3d7cbcc15b338f880ba4c1127223337cab4be183054047cb346090b9ca951e97))))
(br 149
(br 87
(k 6 8 0x952247c8a918288be66a8f22260a0c4543cca6a54a8614557a5648ea1a937cc94478971e7154a82cadcc124a79a229b1114691d60a3df2b5)
(br 63
(k 6 8 0x1e63356a92a3c494f37cbdc1529b4c94f0f092be4a94c87baa423d9a4dbe56a24a79af54f4b14a17af94d854a9454a6d322e4454f93fd529b5a88a94abd13652be54f1b)
(br 75
(k 5 7 0x1113dc808e97bd2c3c59a5cccc2e429d02a59c852c15d30f2961728f998a552e22ff)
(k 6 9 0x10519a26ecd5abe419af95abfc529f2338bd19a52be4b6296f911e33ba5fef7049c6c454f942899549828f2d852aa48dbe4cf0f))))
(br 169
(br 124
(k 6 9 0x1ee19dd626cfe30444ad55f391d7011219c83acaba72a553cf58226e370f1d610a4393c7f8d93246d1524e7ba1e23dd68dcd56a052a9cff1b3ae4aad)
(k 6 8 0x10f262f740453bac749054051e4caa41fcaf44a2a14f114b90f2b44051eb511e991354a61ea775c3422b0f20b1b14af70f156bad4ebd))
(br 179
(br 124
(br 86
(k 5 9 0x88ccc304f33fe52274c18ea6b0f060ce63a92a6aeb26af7)
(k 6 8 0xeb1ee2246157ce443d1da7b043dc30abe7223eeb2be3b2512e23a92d2c2263b335784189b319531d405ef11125335ee47c4493dd613729093a5c955ef3))
(br 94
(k 6 10 0x1d68a94aaf1ee3cd5e1d256a5caf9998415a295d2799e49d87843e0a80ba52e295ee1e27bab5d6a7)
(k 6 9 0x7b9014b95ee9355111aa8889723c74a02af3dcb59aaa4101a5c448ac955e2b4d587925354a59394b52e52e63117b91d2b499354a3a1e5463a56c95d70d)))
(k 5 8 0x10147ad4579d721105928f753af419a7f13aa787853c44897b95e0ad47ad42bd3656c95d70d)))))))
(br 91
(br 69
(br 129
(k 5 7 0xa543c87a6c3e8fe3044dbe4a53ae1ea712fae875a64e224478be44c93331bad3a8f)
(br 124
(br 121
(k 5 7 0x8d9e246e6e7f1d67ba3c949e247abc9893178a530f)
(k 6 10 0x192af06357c6c5791ef7202788853c63620a4121af79cc3caf894a0a59324ad9786495aaf0573c65e104f79cc3d362369cc3d4e132ad3251eeb))
(br 134
(k 5 7 0x12941446de24560223c4babdee12f0187a6c2bb3751d5e356be23c1e57a82a9e1eeb)
(k 6 8 0x1231521ef1404f7246528f146e2af30f32460a0ff37808c93cc97ab44e61ea715e97a1e9b78bac6a9d62bd0f788475d26aa6e0321))))
(br 94
(k 6 10 0x978975293a2745f5794eeb1220c70f758f70a9ce4e996887a02e94e8e97bd052e1f2359ee236569d2613ed043692320aeb4552246cb930c955e9b)
(br 124
(br 77
(br 49
(k 6 8 0x2765e3713a3cc3c4856a4850a4ebdc4e87d20881a4a9d3c89d6699c9c8f728a9d5aa5c568792227d5a8a11844ebc64aaf)
(k 6 10 0x85274f725c414f3444fa1847d2764aaf12f46d0a56903888af929434e51b4965221e19e372b27292c0e0a3dceb46de66d))
(k 6 9 0x9913a608ad8d9f45a94e46d32cd10f236af49bcc4356a5393d1421b53a53cae523047120214e8195a760a16a9d15a8f3182ccac44a961f4b3050ce99256f30ad578a9ad61e164859798d26eb))
(k 6 10 0xaf15e4ba6c43d3605982a4d6a4154e1229b4cbac09182cac53c658214e7b14f1b8a82fad4a7368414da8f29c4f4ad97882ad4994794e9375806387a5f253cbac97078a23055a92f43cf7929b53703))))
(br 77
(br 94
(br 116
(k 3 4 0x3c42066af71fe89)
(k 6 10 0x1153e47cc9478a723e51592bcc8a9f23fc46c36020754587b18cfb2326e6f1453a92d3eb25e2ad1398093d788246730506f1233982bc5d60829bea69127a1223f22ca71bea6812362ad5))
(br 124
(k 6 7 0x7513a4698c3e96a4451a64a3c3e99a46d394e8f14e511468a29f48d27592f31524683c4ea8b13946e829298d92ad)
(k 6 9 0xf320a40c547995aeb11112e908f18aba52a2b5168d045a3c1d5e2ad86880ab49abcd52c91521ec95117217884894290c3490bc5d62030d2a61ed4e45aa62ad5)))
(br 121
(br 69
(br 124
(k 6 8 0x27aa71928f11b290c95391222b414955b1b02b9f4a6234bd336564485d2f48d1927d9e85d2948d4946694b3ecf55af1)
(k 6 11 0x1ab1d334455926aab4529923ae5218252a2a64a9e362a5156a8a5c544794ea528eafbade32b12d788d54044ae0a9ea5af175848a02d5256f18aaf4889aa14f4b78911609d717))
(br 61
(k 6 9 0x95d048a8d532656a70f19589d23e82274919291522a545e32b53af4a293a7889e912813c431a74be184469392b6ba7d256408c6b54788a88d2768a16b4755c8ad7e361e44178cad4ef9)
(br 65
(k 6 7 0x2f4f914a608abbc5f23c4f72dcac294c1456563062f0b1255e878d1df23e4bd17a4e5f341496563c62eeb)
(k 6 11 0x454eb1e214e81609d71708ebad4ea90f14a69615b293c48b91522292d04fa454f15aa3c788f194cacb624aad1413e85b5a94f2b8d88d24a9aab445d1a1e48d53cac4793a1f4a74092b78cf5d6f9))))
(br 117
(br 106
(k 6 10 0x244a11174891750ce521115a0829d0249caca9aaf179c886a4e960919cc5d0d14e9c849ce6832b37c1494a8282828eafcf5170f90837a2c82a9d7a41442d025ece62ef1)
(br 96
(k 5 8 0x2964754b11e11e9320d03398bc144991a5754b0a54788d40ce67a2969aa3d5af9)
(k 6 8 0x2d52645c1444a82f9040ce4f18ba1a3c478a4cc97cc9426a8d86878a2ec95489d22e92c3450c6c2832f8a88f24ca592bc5f23e50d4044bd168b92353bc57aad)))
(k 5 8 0x8f3543aa02183051d656951d2a922c23c47c058317)))))))))
(br 143
(br 97
(br 124
(br 141
(br 59
(k 5 8 0x335050a186a0a7e9d41cccd3ddfa2a4cd82bcc2de0a08543d64cd4161a25482a85fabb)
(k 6 10 0xc91935308299a99274b187127a54e6414ff2b0c9a9886a54938e30513acd95a3c7b89f97c4350a875d8649e7590f24392b530b54acacfe9b))
(br 121
(br 123
(k 5 8 0x1dc42a6c4193f4da7420511438fe1324f1634c9fc2d6adac77d88a14eeab)
(k 6 8 0x959fd572709e93d3f55c3c2673d3c93349c88a0b3f3b8fd33652bb13a4552a12aa72943ca849d9e9151dc2a2815594a4ea3d9aeb))
(br 91
(k 5 6 0x3dd4b1ee9b099669253ca0abb11d3f4f21fc970634caed9a27466dd44ebf60b2b)
(br 126
(k 6 12 0x418cd4154f2b0a720d0a08393a1e7325ce2ab142bb1767b9329b0973dd3610d4d9fc4aaec324f2979594c1069d256794b8529557620c559dd237b9ec4ea4e2229d8789d0f22553a55a5e668f)
(k 6 9 0xf7079202f73bbac4367ebb1d68f22e4384ed0d560f44b93655a0c8ea1a50d9abb4c90d11d99aac4a90e9d13a86956f73d93309799a751f11)))))
(br 94
(br 126
(br 77
(k 5 12 0xf67f2149d91b4c52aec9741458d1b5dba491a1c0851fde71d9fa46f7)
(k 6 10 0x9d399a6a521ea713a9711e4ad4f1b08f5284ea5c80bdd4e7b12a4e8d3478754ad014baac528aa698a9294ee254b190e38d4495c6d4ebb))
(br 121
(k 5 9 0x5d87f34cbb26a96bad2a2edd20ab3bbadef011761dd2b52a2a2ac5da6e7f05)
(k 6 9 0x11582aec7b9d61552d5dc042742ada68f80849d1ed32ee0b251fe2ec8f82c6c25e564c63a4852d46d762ee0a12b2e499aae5a9725abb3de02e9)))
(br 84
(br 121
(k 6 8 0x1d6871119f874b4cf73792b3fa6c8e9fa8a9d6a70f78e99a3dceb808f74fdfa2948d85d5c9112925d55cfe0a77)
(br 126
(k 5 8 0xbb25c88a3a7b88355cfc1ec949329b9fa2f2312e4165a223054ecac20aa7958829fe7f1b)
(br 116
(k 6 8 0x55c749a895cf5358892d3de3aff135968ab45d2b8ec042ad2e1733f5d8bb1fc96a5e562ada64fc914ae3705)
(k 6 9 0x10d075936f78ec048ac142960b1b1331331b4a8ba4ad9a2ec86a5486a1e0210f959c5012428685ca1abb9fa567b828ab13f4ca6c4767e414ab46e6a869edef11))))
(br 74
(br 149
(k 5 8 0xe92371112d74c0429c8f8d90f889d30511b399a64b5d6f312e3a8975562225c5251139a960afd)
(k 6 10 0x1014145dc4480ba47f84caee0b1b1fa808529a6f355891bf43f4eef35d9d7171fa14e4a475265365dbf64627f058d9d70d))
(br 134
(k 6 10 0x69cbd1110f0112e136bb46d0e2859afd1d6f705dc6e0a7b92d34cf74b891236992dcf709907bbea462264bf67e9182d5ee8da65d677)
(k 5 7 0xbb0f355bdc2adee23c47556e94b8f35dc0426669a5e5608f9ca5c106a579bdd5625ccd21d76fd))))))
(br 105
(br 77
(br 74
(br 121
(k 5 7 0x7727c879313acee4fcd44c8fe4f84eaf46aaa4df3f202295fa3262b2b)
(k 6 8 0x40419d9282cbc415331b0fa868ff8292580b547b892b542d51b358083c54a8acee0ae90a76a89920b2b5293120298c957afd))
(br 116
(k 6 8 0xa52d4830a236c047ba0282cd452c84475117b88ea660209d9fced1d82aa4809014c882a02995492555972c7)
(br 60
(k 4 5 0x2ac82a964a24652bf532c7)
(br 123
(k 6 8 0x4352f20a86b542658e4057afd2971113b48d3e264ab276a548d8e14b5b48ceb5ec948e94a49452a62a72d66a23a9ac051106f9fc15520f19fc141be7e75c04788eb0df3f809057af3)
(k 5 7 0x9296a8f23a991158e972d50bd5c8fd4b87e9255c9ee7e27c3eaf4998a8a726463c954a41)))))
(br 83
(k 6 10 0x10d1ee74aa495a0a2edd29f0f3416568d97614f6aa370d46860a0556b91762ede641495bf52a3f41831b0b68f9dc145dbcd3ea520223455b561aeb)
(br 71
(br 117
(k 4 6 0x202203332d66aa926a2056b0d)
(k 6 10 0x132c70d53247ba6662a9262bd088bdc8d983052d53e868ab5ebfc3d91a5e98e43486ad556b912b132ab548fd2ad7a1ec828e9a09bc959f48297b254f853d2afd0f6f7216494b62451d3dc158ea5))
(br 65
(k 6 9 0x10512d4b2b42c435aaeb05ea95323e9ec3f505105858ff3f474983059d9ec88a5624f59859259dbcd4a9f0a9444fd7f9722647fa0a45dfb3b20a749bd4a3550d1e2a50d53a552b93fcf6bb)
(br 85
(k 5 11 0xfd46c79824a9abce7e98a54973091b2556ab905ec944abce022029ac961aeb)
(k 6 9 0x2167f9725d886b55d624e7fa44435aaeb2e4f69710d445ee7486a93292cfcc1828869ec4adab051aa5dba63a1fb0b2b64a932829ec82c6dfe9f))))))
(br 93
(br 83
(br 121
(k 6 9 0x952c664a94eb17a22a98c6c4f5055ca3ac14fcd40ff6352972444b9439d71708dcc54a8e9152668aa5458cf243cf5d6f9)
(br 141
(k 6 7 0x25686bf42964266c1427d315284698c4c9cc4c95a8766be4304f995890a6b3d4ae6617a7c8f9319fea6ff)
(br 96
(k 5 7 0x8ca0afd1fa758415fb2b7fa542871d829fe20b2b7ea7c55a3a27aab7591d3f5fef9)
(br 60
(k 5 8 0x10d3e43353d7cab41ce2a1325ec5646415011fef999cbc436028293327e99a42eb7cc943fd7ae9)
(br 42
(k 6 9 0x1314fc444fd4a8a566d8c8b97a8a841c5c648e9b190ebd5285ea3b010cd43c167f3321a2f50d4760217b2f3a5fe254336a30d45dfb230bd569aaeb)
(k 6 9 0x1213341ecad4399a19b0d3e5177ea1f2315a6abac2dd9a988d5759118683ae86872545ea3ae9808eb0ab8896ecd7ca0b3f))))))
(br 77
(br 121
(k 6 10 0x254e90cecd16a25488a2a968b98eba5059faa442d017492abd095878b50ad9fc95e209f5ab3636f9)
(br 145
(k 6 8 0x3f4ad3545aba431cfd3e50d43a6431d5a505255e86f21cc74ccbc869f2132c728292af5d23c44cbe59ab7)
(br 161
(k 5 8 0x990635bc760b3f20a9292b31d32a50b72569966be4404c6eb)
(br 169
(k 6 9 0xb71fa74c3c8092d14b0514b013e532414f95ad8c928f1132fd24a7ecb662354e99fc2c4c88abfc6a88929533053e6823f5053e64b1b)
(k 6 11 0xeb42c8599c87a7e85adc8ea228592b31c31d9a2952a82888b1e0246df2732027598d3220b151325bbe56b63)))))
(br 65
(br 76
(br 117
(k 3 3 0x12b0119af9)
(br 127
(k 5 8 0x889d21fa88a94f9b1cac749fb2320a3e5fa47505748a8a244158e7c9562333)
(k 6 8 0x8eb1dd24ac63c9e0a911525e85665a957e8ab828fd2adf2a510586911257056391126620656b72525599c95d0df2cd)))
(br 139
(k 4 6 0x6a9fab910e568ab2e5823f5aaa51f2eb)
(br 146
(k 5 7 0x334eb2b42059a7596e64a848287ea04ab5e8ab3c5f2a5)
(br 153
(k 6 8 0x234bd20a0cee92dd7aa50fd444ad43aa45e94219c7b1aa87548cd19ac71d67f99c3d8f933a1d5628482a44cd5b9841fa74a957a20afd20ad506752ba5526f)
(k 5 6 0x5ea94a11056a8ff4050574aa44697a3052b1d2bd5287e9d256a1d527d)))))
(br 121
(k 6 9 0x21d050f192ba488892cfe0acd1d28284068287379053eaa482882a03334954a405d6bd149404954954a405d61bd9af90951e28752852a22f114a60bf57215652c44559e2f966855be5d717)
(br 117
(k 4 6 0xbd12f5ebc43e4a6ab1f2c1216d5)
(br 153
(k 6 9 0x131222cd053528e9305724bce98ec048e91d8b8a54757afd0c117a255215594d4a2b4b70733f6365b94129aad9af9222749fa2acb96085331cb98e99b05)
(k 6 9 0xcd256404fd16b0b9898246df2732024960a3e492c154a20241616a58e8635c8b712f1129445d4afd09f2956f050b75abe59b430fa92a2e8e874bc48bbf57323)))))))
(br 85
(br 121
(br 117
(k 6 9 0x16b350f78090153af42568a9699a8ac5c1de6a8a91722a4562e799e93522f3d4a8a0c944f5515290140c742827780cd5ee50414e7b17081a0c559af9)
(br 102
(br 124
(k 6 9 0x11e2a506f71cc14c30a3def172825291d45494c153d505020f79ea354188a64a785b939114393544536b5)
(k 5 9 0x56541828b5888234c24cc466216b358aa7c82882a229952888ad44da662aa911105b3ba95ef17))
(br 92
(k 5 7 0x304b520a7e94e5ac6c5497b0f10516a54c765629d7a11e4b2227ea1e2ef7)
(br 82
(k 6 9 0x7f53af424f050733b8c213c959cd4ef78ebe44a8f747849cf795a3c475d27ba0a774caa41dc54a3c8321def17)
(k 6 10 0xf23984fa2440a022d622f97b8f92a479152e92543e4bd2a52a74c3c4453e0a73b9255053e4aa15f254bde629b)))))
(br 117
(br 161
(k 6 9 0x3fc29c8f3566b0f243012baac8429dca63544d4ff3bab54e23cad5a9330d0992d487a024195aa79f91d15a6096b3523b01135569330d26a8ebfceef9)
(k 5 7 0x17a7c8f9609aa17b010f647c3447be64a83125808cd22ef73040eead80c943dccd56c6df333))
(br 141
(br 153
(br 127
(k 5 7 0x183353e47cd547cab43e4ce1f2cd2987c9c47ca54e65047c99d1e1cd4f2b)
(k 6 8 0x5498e5325673096d05117b9fa82ae4445ee257117e89f11e39cae0a21c56a568f1dc3b91e3f5612b50e5309f3b899254a7959cdf2cd))
(k 6 9 0xff14a10533ad5f2cd0f97f8a72d5724c482c5423c9929e82f96698c4d87727ca612b4aa9466be44a93e7ca6d324144d53e95bfc7f84c9dd9af95a8f90ff2ccac7fa2a44662132cd7ca7d4e73))
(k 6 10 0xa533445d4a204a0a2f5b1c49566a5c7f89724aa566b1c152a54ca0c255014853224a7ec9c5ac3c4b6022a6797ea4ac79898273))))
(k 6 10 0x9f17b0f1055ea5c4055a0cd7e9cc808797ec8d320bd7ec8e4ac724e8d941475057b9053a47489d7ba6d7a1eecd10f6689f18d1d10547541adb35ee9b7cbcceb)))))
(br 83
(br 134
(br 117
(br 106
(k 6 9 0x25521048c6c48a432b498476a290c3d1ba190f1272b69c1425717419214947fcae8645c43c8f40cada6f7)
(br 141
(k 6 7 0x1dc9b24469ab443cad9291d20a9161d0c2b66a8e8cd2630f126ad7c91d43e0b5b17a335f234c5bb0c8795e47a4e0b2b)
(br 146
(k 6 9 0x4760ab79f89fa664623a82d0cb787a6c4c8f77c8f71ee819e57aad03e51f1715f0549866ca49fa1f055b8828f2b75e8f7242809e490a03050aa2ed2a3ba85332b)
(k 6 10 0x4750345c469325ecac879fe475560ff3bc75325ed0c3e44fe0661c165611a48c1428656f913f3fe5221ecd485324fc8ea56ff43e0a7713a474f24764240d2b829ee810f290af686b7))))
(br 129
(br 97
(k 6 9 0x5ba6c64c6c27e97aecd64dd3c1ad325b888aac4796f29414da265352b2bd1594c91e5bca62a324bb1fe48e5e7f192155773f3d89791ea8c452f2b)
(br 102
(k 5 9 0x5b84e8852744e8daad34cfd57110915bc141dcad55850e62511e5054d97699)
(br 92
(k 6 8 0xbd276498975597a8508d2acbd98a3c7fa9e414799f8812228d415767b0ab3b9438c8889b47b958829e536b7)
(br 127
(k 5 8 0x9b0794daec4a42f4f27bcc56f4315112a3ccc57a64bf47ba62095dacd2ab2ee7f11)
(k 6 10 0x14f97c8c5da5c80a224bd114b92f16e2032f4c9e64611a5ea1434a5e25e8d324f2222ab7bab4474c93cadc3252a0be773ca66629b)))))
(br 105
(br 141
(k 4 6 0x193311aafd41420ac326eb630d2f41656f9)
(k 6 10 0xad3251d09b6a9933b22a3547cbf677171fa17243cc5156a8fd10264b56b70f0c38a8d50956a992fd414f9878569aa9b040a5daab97bcac568956a897b0c61b244ab55fb23))
(br 97
(br 141
(k 6 10 0x1171927e9ef310854399a325fa4760b3f13f10ec9b090f1fd36f91ee7c8f74152226d933720a7b8f74152210e4a9fcf76484399af90f7055dd6c78a0a415f32b)
(k 6 9 0xf117687a6426576b7094c3cc9a5843e87512bd76fd09d7e87fc4464bf67e3fc2544cb35fb634fd764442f52a1e2f966bf55e2627fa0a7ca64649f2fd0cd7cade1f2b))
(br 93
(br 145
(k 6 8 0xd517298c3c5b8b96ac8446d362b55e2369966be42f55a5bbc44c945579723e49966bf4354b77e83e4f29fa6498af65eff)
(k 5 7 0x296af15e3557266c3c90a22485aa7ebfc828cd7c8af0af335f273959054c421c9966be6871b))
(k 5 7 0x9aa229f0859ac3c3ddf31d0f13de62b913f88a0a2575350c87a4df2cd))))))
(br 116
(br 129
(br 167
(br 130
(k 4 8 0x1564597261c5c2754a60c94489831918715)
(br 136
(k 5 7 0x9b404f31e25c932bb066c967e15a6691735988c326c45b362aab)
(k 6 11 0x49455c545c8c32e67a3c43ccee484c12067b19528c317234c8b4fc841e48b5598666937150793355645c651b35061917358b8b940531928a530c9b0f198a46bb9085da945dbfc5db0e32bd)))
(br 161
(br 127
(k 3 5 0x444294c125d5719)
(k 6 10 0x4d51111b9a96ebd0f15d87f05f9a9e5562ace6495362b498a433d21f199da949d9112949aa522d48d88cc4ee4fc5291a5ecc536b90bb26e2226a8d156999888c9e290cd455c454acd))
(k 5 8 0x2ac669871b2767f8b9334ff4f89dc8de73d09f9d99a619ff192364d5564d676222ab669fead)))
(br 121
(k 6 7 0x2622963b0f26682827e631b8891b22c8da7e2b35045a94a7b4e6226a9ea9457a9f1561880a945590f45b0480c563b17)
(br 105
(k 5 9 0x21f1d7b8266471d8091b82aa42471d80c84475fa25e354f12e4ab29d2c22aa5458b929cee9f17)
(br 97
(k 6 8 0x1212423b94f9fc7517117808bd8ebdc23aff4052e2a47faf57645c80af5ef2317a26d521fa82c5d222f482d0d771b)
(k 6 9 0x3f4f72b43f6869f2620e6a5a1c3c0c19aa7e86ff078a957a4754f7f87fcfd3509a97a637fd4c829fb438d817ad58ec04fd11d5493d476422dd1b5ebfe46bb)))))
(br 128
(br 149
(br 130
(k 6 8 0x6a8d5699e73b14a7c8b78a9112de1ec309fb551130576ff16e92982454ff34daa1f257ccd1579c7443d1e0ff39af56e0e6aea751d60847478c56be8f17278abde6eb)
(br 123
(k 6 9 0x1a62bde675cd4354bd5c9d725119799a6fd05c94aab819d6133253f44fb55a63044e9827584eda5f34515e2be96d51f275cdde71d)
(br 74
(k 5 7 0xd50af3ade61ff0f6ad743ce2a30ceb92af418655a968228b196aa22fd)
(br 144
(k 5 8 0x11af90eb5baf4649f25ec94ae97ad503ca46ff5d9033ad6e4dc75a74ab3fcb9608bb34dab1d)
(k 6 8 0x7eb0c9a8f38ec0c45cbd2468aabc5497b0f618993e457987171aa789fe3fcbabd5d8a2a94b4c74b922a4749d4c89d5eb0e072f)))))
(br 167
(br 129
(br 142
(k 5 9 0x4c9175750c8f10245bcc609153e68b2f0b960c843ce8a5c956f7)
(k 6 10 0x4695a7ea64bd3c42b4bd92a22ab0f344488c545e93b2555a943ce6a889255eae417a4ea664a2762245d191f2275ef2525f15799172545d89b4bcbdfac3))
(br 121
(k 5 7 0x7bc75150af8a9334564735057cbe2a475eef929610e9f1726f5d821a1c8b578ab22def17)
(k 6 11 0x1114bdfe22a2e64a7ea1c3c64a6a9fa954bc6a97a17b2f8ec8646bb0f73b8991fabd918fd1fabb8bb0c1ab213e61e484485aa53918c12e4172835d91635d5c60840c75fa2bc43ced236a94e2ed3)))
(br 155
(k 6 11 0x3e5eef322e23dee23af979b4c2f4fd2b5562b6761fa5eaad72444ad3f497c54264fd156ad2f6624bcf79dc953611eab26d870323a4151d6096e1353e5564c8ad5ec0e4a475e6eb)
(k 6 10 0x23291b0c45d5e465177bbcc3f4136d590c76461fc9f4fc60a46af8b84dcc61ebb176558ab569199d81e4f792cc53618335444bd5c9211764dcbe3b0311d9182b57b2509b92c161e4652147606eb))))
(br 129
(br 130
(k 6 12 0xa53ac9f92b445fe3cc95c469e7b2562569d9f93f9d9397593f4dd437fadc2d93b3fe2a2a2f375a3c09ba86b4a7e7a7ea9676244bb7f8ff2453d1e69d7589d14f3fceb4ea063ac1)
(br 102
(k 5 9 0x2b5290ab52c745b89e96e47a36622349f2de464a49faacf60ad9a87b2caad4b11)
(k 6 11 0x111222fd14a21e4fcc53612eab7f9d64743c55a79af43cd7655c469e30c52cecff3ae6f3d1922dd7b210f39a94f4942b55653de73d88a3af7)))
(br 130
(k 6 9 0xc145656f30c146d7645da64d48a8a5455a72b79cec6a9824adee79c7430c95aee36ff24223c3ceba8eabd3f3fe564e427a819c84ea063ac12565d8999a6818eb562eeb)
(br 126
(br 139
(k 5 8 0x3dd4a22d5ef30af14acd9189494a6aa1d82bb2466094f4749eced4ad30814b94ac3)
(k 6 10 0x46c798f3979eebd0ab30e223cd4a50d7a1febb34cf36a86aa54294c9578d569bcc61972bd9786195711156a56682a63af32f5ef2b))
(k 6 9 0x4c435662bb17ac308f286d59abac8a89ec54eb9aa2e0af29ebb8bcf622f30f39a8c31a68d9e735186262f355c5e22f718625f231ab2b5d85dcd4bd09f30e6b4319b2b8d895c6c4ab55d6ff)))))))
(br 77
(br 116
(br 149
(br 128
(br 142
(k 5 7 0xa525c29552454a54fd148a8d37bb5426646c7176619eeff)
(k 6 11 0x11192ae4ff21e4b623312227b03fe5abd4161e4b62261a5c25c829ce1e79a0655892af4fd5d986a50bd92892a62bd7e8bd4465b230d5446623cd5e1bc7f23d8715))
(br 146
(k 6 9 0x10f42d113c4879413c60a2de06476233f2168790fa8903889e323079b36226ac5421e27e36fd1a6f7a0a4240e223f4cd275e2a5)
(br 92
(k 5 7 0x10523b0b25a82c3c9493d4b62282ad482890aec2f4ce484ff1b7f8fd48d1148606c3)
(br 74
(k 6 11 0x34de315176bd1e2a0bf481a1e85911969035e8a52f5fb310992957655b343f44bad55629452a64b55dbfc445054490b4b9114162aaf0de1fb1b3f88da227f25dfec3)
(br 65
(k 6 10 0x5d96f0316e4f93f57c2c4a6630f10b5ae7e42d033dd3e22294cc61e10587aed037fa648285d8b73cd5f3f85857c2dee16e55bddfe294cd2522f4a578cc4112fd4ca0a2ed4aff87d049f9fec3)
(k 6 8 0xc313f2063b0516a4552161c0c476ae1fb312bc91c767f0b22a4a59a2f52998c3c5494a31c52aed322ed86ff))))))
(br 167
(br 129
(k 6 9 0x48490d244ec5e8ab66cd6324d4bd0ab66c46629524630e42b90bd4d64611a5ecd64211b35355118ac04889aa2656a18711414d55c89d558d31aabb2754a247014845598e5da1628cc57b25)
(br 133
(k 6 10 0x335e2bb2bc3ce3a476462be6aa92524c5018e95b405319288b11d9f916bb91af44f8879ee264bd5d91d5bcc515398af4990125c8b19a22d7a5baee4721)
(k 6 9 0x484c787b4c82a2a24a98af61ef310122d8611d90c05a63fd014d43fcf18787fc3e02bd0b77f8bd80c85761fa23a997f85baf4444be9980aed8f23)))
(br 97
(k 4 6 0x1762f5ef2304760b3f3f91d2f5ff1b)
(br 90
(k 4 7 0x1a62282c6ca909f85c844967e0ea4cc966303)
(k 6 9 0x46d0b2a678c3d2131c4f887aacaf21e41aed7a3f47ec8d8e14a5ecc607251218788793e27d9b258180becd92c0d6e246a92168790143e46bd0d59192328a7c98c0d763f4ff1fb2311192c0d8e99)))))
(br 128
(br 149
(br 123
(k 6 10 0x1252648b1f26321a7faf56eeb03d9fc8f929252658e14a7cc944ed3f92c756f030f92963a23c9f5b9191ab1d57bcc2acbd2664a0978eaf5fa13e2f49ba7ca31d7986d25daad3)
(br 130
(k 6 8 0x1326a888c3d86ff21e21ea5272975b93f6ac2c1aa78abe7e1ab1569bcc3fcd34c88f24a9cabde650c933cd6eeb)
(br 74
(k 5 6 0x10d1d7250f696c44698eb57bcc21ea5a0a22fd1a63fd7610ba7a5d5ed5)
(br 60
(k 6 9 0x1dc558774c8eb47c9431e3afd2067fb547c8f94747cc956e2bcff6ac841154cbe56e6188aa3a3e61a995d84caec8ea4ab716e7e932c3819152bde72f)
(k 6 9 0x4cb257b2330cf317aeb0d52f4c92657617a6727587031d62ee5e31cbb3ad6e1a66f27caf3fdab21)))))
(br 167
(br 129
(br 123
(k 5 5 0x464529f32515661c4479956496764449931e5f1d)
(k 6 8 0x91b548a8ce63837a2c37933515dcbc475fa6a85f1bc8a9f28f92837b56423f49931c569e64caee5e79156495e6444bd7e87ecc47b295322e5aa95))
(br 133
(k 5 6 0x1574fc9283dabe474b4145d89f2f48b5b8af12357a2dab21)
(k 6 9 0x486763f61ed30bb4566a7cbcc6180f6955ebf44aa42d53cda606956932871aa17d329510d7ea5a2a6bd17a4cc351663cbc5b85ba2c5baf4996ac857723)))
(br 155
(br 97
(k 4 5 0x8ec8d32f712f4c96e1e51f03)
(br 117
(k 4 5 0xf3494d307baf55aaf17a49642132ff42e0ab7)
(k 6 9 0x15e24b4b4158f0b3cc27dee5693b0d6bd6a93211d4fbdde62644cb55fed311186a2a1ee8aa4331ae85b9a73b12a2dcf22ac56a64bd6989911eab7bcc64b03)))
(br 97
(k 2 3 0x1233dd0f)
(br 90
(k 5 8 0x3b90f4fa7f0b16e16e4ccc51d5dc8c2de1a48df2eb0c91564ebe64a0993b9e63b03)
(br 76
(k 6 10 0x3dc25492a3a43cff919e52185b1c0bf3f858b2cc61e21a90a5e222c787cc51d91aec0f27bc966225e9f94a7c9e63b0320a908a9a0487c35762068120a7baf44360a40d0d3c9dd6eeb)
(k 6 10 0x355533e447616c70af10e18e869857abb91890b1caf43e164bc5d95695262529f27913b5bbde060bd87aac648ad5eabc7c9054bcf75eaddd725)))))))
(br 134
(br 97
(br 141
(k 5 9 0x10f23c9f905254ee7f11e1fa7ca0a953fcac2f91d3e4752f4fe17c82922649fd325b8cd4151f37)
(k 6 10 0x3fc4c87faed0f5b8d343cbb177437ec8c4bdfa2edfe1fc98a648f20ab787cac5e8f71319b9fd3234c970444d6b9254ff2b3d89743d2b22b37478cd11166cdd6f03))
(br 146
(br 117
(k 6 9 0xb72ec4754740d565d891a065f5bcfc5e8b72b66e3e52941482af656af1568ea524c97a264a1ade0b0f)
(br 129
(k 6 8 0x12688aacbb0f27b93766adc264b73c92a2229966c8d15129444c92f41e56e8883caed9299a1875222ab1565da64c90a264af69f31)
(k 6 9 0x4a47c8f90f98ec152623b3f4c498be6871b1315e9922dd2f7c864adde3231766395e828a1cc5ef0b0accddf282864bf4f191a1e4adeed3)))
(br 90
(br 91
(k 6 9 0x11b2530324646d0f40c50a7c819d677a1d2417c9f1de8646d0f3fc66bc6475b15e416363350575888b360737)
(br 136
(k 5 8 0x1ee3e63626f3107b5c92b4f81aac27e5640e9e7faec21c5688f4fbde6ed3)
(k 6 10 0xff40c48d0366897c0c75a07432f9032bc97b4e6ead26278a3a0eaeb8289baac4fb4df2649313c51d2b69bbe50a15669cdd5a24c24df22faed331b)))
(br 76
(br 93
(k 6 9 0x3c99a831d64fa549193e9f903979310f31d8790f4bcbe43ed743131858cd2564625f237c90b25f237f92f256074f)
(br 85
(k 5 7 0x3fcf746c1ff31a19319b89fc469f0321681905879fe27f033dd1b3fe6eeb)
(k 6 8 0x48c8f24688a7c3de86ff0f24451548e9f03105458ff639437b81e663430f266cde0605f428669dc5f48d0c4fd9a458ffb5cddd6b7)))
(k 6 8 0x7ba5e8d1a6c93f4918af85a062bdd6d5048c1506335053ac82c0e6eb70b73544392afd9191115efd15ed51053dd06b7858f73f47bb55a615a6aaee074f)))))
(br 97
(k 6 9 0x8f1524bd7a4ae36fd17a69a36f3066cadfa79c3c8792b5d9a62f4958dbfc11b9ac44fd3cd523f452bcd7af712a6688519ab720a66a3e6e20a7b20afd1053dccef31025ea3e9f03)
(br 146
(br 117
(k 3 4 0x2bd210cd4156f03)
(k 6 9 0x48c95bcd0b3dd030c725ebd7e93f82866bc5234553f81cec17af769852b1cbd918f7858829ef2b21e7baf5e6484b920acd81d3c246bd335fa82829656f317b237b82de7f0511152b3495bde071d))
(br 167
(br 69
(k 6 7 0xd591bf417af77eb4c26f055b92111557c15ab0b1fa6a8d55dc0c7ea062562a2dcbb9881be067bb4c6a9e24aaed4af3)
(k 6 10 0x7baf5fad31fa8abcc12b237e89548dfe1ef1120ad51aabb04fabe0a7bade161217fb544158efd698698b77bcade63f4d51fa1e2a5799aad319a444d54aaee067d))
(br 160
(k 6 8 0xc71053de163dcff69905759e737066c6c5b9ab3f16e6abae0a3fc7fc14cd17a2f4a59b8ab41bdc559315e85dd15316a833aec184ced352a55fb2b)
(k 5 6 0x206b70f769a464153781bf46995e7b9d63dd313ae6ef3))))))))
(br 149
(br 71
(br 97
(br 116
(br 82
(k 6 8 0x2f48199c3f5154a97aaf34c5062e829fe44515818bd47603630af7f893c760217aaf1e28b8291181888c0e2b37)
(k 5 8 0xbd08b40d573117a2f51d3f5058ba06971562055e2d488902ab8183ce2282abd2b15))
(br 134
(br 130
(k 5 7 0x3c6367f34c5b9272234bada5c8dbe45a94224d5e24e3652d6eeb)
(k 6 9 0x1d68322269b2456d3a2371d325424555e34d0335cbc8d8da8a85ebf52e15e69c9d0f46df24a51b75a547e9e2456062ddd63c49bad5f2cd))
(br 128
(br 74
(k 5 8 0x20aeb8ca2af315e7ca2a4d487c15d72514a8a92f110a5a0857a9622fd)
(k 6 9 0x22c6d2042764af91038e91d28a3ad3a8b9a9033688ec0c8795f153ad0222c9d15e6b5ecbc8a91d23a9d7c89d13349de692a957b05))
(k 6 8 0x4b96352bf47e852bf52a14afd5ecbc296062952acd1d645450baca5275161d69d12e52bf52a092ccd5b52a457b05))))
(br 105
(br 117
(k 4 6 0x52c143cd2a7b89924e0b011270d)
(br 87
(k 6 9 0xbd2944057ac908eaae2a4154a7c9844152e254e91270552882a4ca90a524e0a9509580af62a24a95415f27d11d435f2b5)
(br 92
(k 5 8 0x22424f0549b04798fd3ce5e3cdee82a94528a52f6169714a608c1294c2223313056aab)
(k 6 11 0x20abd0bd4fcc497304819e64edfa3f4f39785ec75277b92522b3b0fa5764b278288d0a98e9cc8788ea4b5743e167b88b2a5573b21620a929bc7d4fc9dd2a5))))
(br 85
(br 87
(k 6 10 0x17a7cc9445cc6418ff1524ac15013e66661266304a541a2c2061a4a9f2b508b1854a2f4950cd5492a6129e8b2d62a475f2f3)
(br 102
(k 5 10 0x294f9127273fc459294745cc456a4c8991199da9e8b52892cec74a234f8a9f30322af3)
(br 92
(k 6 7 0x10f11222e8160bdc971e6989053552e25c7ba02a95289f1057ea3b036098411ae920281c466220a8ec0d82b5)
(k 6 8 0x15260a645492e1830520679bdc7992a3cdef013087bbe47b89774a04951417ea3a4152d3de02a94c96320a40dd21e280ab5ef4f04f5d33581ced16a5))))
(br 99
(br 121
(k 6 10 0x3f44459a4748d20274af57331022e9f1166854912931ec5b8f66108d498cd3d9f45ea2d5f1525e4cd4f22e0a28aa7a2dee1ac9523b050829ee5b929ec39a2e02a5)
(k 4 5 0xaf1823057257c1420aa53e93303))
(br 87
(br 121
(k 6 11 0x9317a8b8c24147b3c5111524ac04faa51063a4cd548809f57a4448d14599926a54ac54a2be425602eb20a88a02405923de1653c80d1464c6c88a034b8a9f214a64c05d68b)
(k 6 8 0x92c5c495154762ee90c15ac143d87b299013e50d21a5b9928b3189290d6aa54435ab0522e609aa92bdd06255171014a9f42049580ad526eb))
(k 6 9 0x43c6096a3fd32414f723282a76a5276cd45c0c2785e9f3273f8f97b86d27cbd3e4e63343f9017ba9516f3202475057c84e9bc49a644989339ad481a2e1aeb))))))
(br 65
(br 116
(br 97
(k 5 8 0x1fa22c7f82cfc41478c451579abc4b905444cd14a82aa4bd578af1123d8cea92f576ff)
(br 87
(br 121
(k 6 9 0x6094552c748ec14585013c54a4151d60893c151d9fc2c99a5a8e8a593c4435493c464a8b9453366715)
(k 6 8 0x10545c8a88d30916ab06f9d85b9568b1453c54abd858954cdfebb27614b3b85852c3c52c960a23a9dc562ed3))
(br 127
(k 5 8 0x40cc70731eecd29532ab14a1525596e5291e660de5b8ce7318e5bc8c8ea0a96a2532bb)
(br 79
(k 5 8 0x137354f327682a2e2988aa4b3b49de6d30888f78ebcd8e55ae43dc88b1de645556cd)
(k 6 9 0xcd8ac0c474cd63bcc0cd4c93752bcd6e49ccd2e42e64ea55d89da95573f0bb2de0a13b789aabb2ad4a34c20b274ed4abb2ad722ac55b1d9b0f)))))
(br 128
(br 123
(k 5 9 0x4fae5e6b7182135a2a9f190f9a2c5c63c75e6af060ae42962e8eabde6ab)
(br 130
(k 6 10 0x5da94eb0ff5d987111762bd5663b042ed727f90b12abb17669a5cc14555ed506f578a52bcff5d986b70b9638c79f91d49ceb30cfe18eb94f8c70f9294eb928a5a79aa60a555ef3)
(br 144
(k 6 8 0x176a50bd579723e5864b51d17b2552adc7c8b9132c750e3ac109f5c9fe494ff51486ae43cc755ed5)
(k 6 9 0x304f31866f1729f1352662964f2517b1579abc758af30e222ecc72bd8217669ae4ff10d5dabdaa156d5294c31456aabdfa27c4668a8aabde767))))
(br 134
(br 97
(k 5 8 0x2edfe3350557c4457850be493a7e57c452a2aca91f288abd9afd15e9089966a0ab7)
(br 91
(k 5 7 0x4fb34af082aed5e40d9a8b1ee1ad051e4f77f83ca143fd761e4f781b1d9a99)
(k 6 10 0x27c2e5a6c718e399724542b53e8a9f28b04f9ee064558e9966aac7590548888bf4d55c845aac4b90f3fd8e9966aec3ad5a4754f3adaa324f72b47b9d6d58b87b90575b545d8f7759ee4aaf)))
(br 130
(k 6 8 0xbb2acc3172355766185ca956e6f0bb27ec37e8bb6a8c35bbfc8195614f99b04a5799a69f1fa2f46f31d6e4cd3f454eb6a8206bb1d2ecaebad8223a93b0493c544ebade6af)
(k 6 10 0xd53cc5e8bb6a8ab2ed4a7f85db5451666f35789761bf442d033fdab2105d95661c74a0a95fa40cbb095234c240d16ab055aa5fa0f6a97fb0e22cd04f91d3255ef32adfaf7)))))
(br 97
(br 127
(k 6 9 0x6715252bf45aa029907554833c0d1b52ba490a02324671f22d59a7b888c9435fa0867b74a5c808ce19dfa0cf0325dd217267224f91fe36ab2064050d758eb294feb7)
(br 151
(k 6 11 0xfd078a2dfa82a1b3f1fabb04aa95fa3f50586c6c27e93405422524c9927f48c5c8e264cfd52264e91014cc352e48482c448ec054b0303cc99a2c7602eb)
(k 6 10 0x10520682ba42ad322656e2dc2d52a9949c3482903748a55b89fa2de66f0a57ea0a0fd4754ae92dc5594af3808255f31b2de1a223033f45ba2252c144c9fa255058d8715bc367e7f)))
(br 93
(br 117
(k 5 7 0x5b9ab0517a82c0424e4b0d093609056a9055bc3d2f)
(br 102
(k 6 8 0xa7c4449623032224949552bf446d3e5bc143f50227c4fe06b58884596ab78282b5264fc5c2052ab57cc3452a16295fa2229f29606e9)
(br 92
(k 6 10 0x4456b0d3c44a9354451d608ab27dab0112922ed54a823a938ba965efd08da7daa1cd82434fd1254fb54c193c143052625d56474fd21e8ec154a4b48792d4750f80d0455c94b5092a94c193c153ee9)
(k 6 9 0xfd3a5050b7639ab011013f52a1fa757484953ed51ec4fb044053eb782c9c18e957e892c9e0a23afd4149508dc164f257488bcbc969fa2acc7206d58ed3c97a1e730ab1ee96909d22acc782c9e02a5))))
(br 85
(br 127
(k 6 8 0x414b94bba481874a5cf966882c0d01528f914a7ca544754b0139a6427f0388a02183292625ca5a9ac445cc15d2b5)
(br 102
(k 5 9 0x24c929d288a4f0321688bcc799fc368990b581c46621cd2e7ca7c82a220e7434b925529f30f)
(br 92
(k 6 11 0x24f0f27c3dce99894a6092e4f827deec125c8b17206798a545cfe18252c144094a5bd0460cd61e1d26aa5c8e9352060ac14f9841ee226089a92da7a35d2b5)
(k 5 7 0x40cf349c2428ec9492a2ef3809fc4a92d1ab3580a4f0f))))
(br 105
(k 5 8 0x182b915a7586f5ca5c1016a9831d7b9253051d829d29f)
(br 91
(k 6 9 0x49d3f43c7fb1c1cc82c9e4a5a8ff4c8a525e9fb3517031d25c99a45bcc474bd17a21e734cc84879ff05808414fea11bc8b25282ad4818e649a661aeb)
(k 6 8 0x668a7c054a8b0ea4ca0a06f8ec05e63a4f310b7f99a4154a99548e93050b060c148e9fa2948cb060b4f37bcd7293))))))))
(br 71
(br 155
(br 97
(br 129
(k 6 9 0x14a8aa4452bcc7ca2b0111552a1a80a2c3a6724c51979925444e980aac3cc771b1e64e61a46602eb)
(k 6 8 0x8b23675c1452a2a4555f01127798a58d9fe11799a951580af41de4e75be44e48bc95d632466be48e8eb48c16370d))
(br 105
(br 134
(k 5 7 0x192af2b49f0eb8e95aab22c7f9723e55e2b5d6b5)
(k 6 10 0x4ed4ac72167ba063dd8e7d1033dd4a75a2c3fcc13ae3226b251f311476b24d49a97b254447fc551da5856c4455b04f93adef01116444f746d8e2e445a9606e9))
(br 85
(br 69
(k 6 8 0x13346c8d9eef31114d5d246677030455d2414f78ca0e16af05285f88cc44455b153e606cd20a3360640c3dd5a83869053de02eb)
(br 90
(k 5 8 0x4062eaf0af7cc6c82898a4e3a5694380bacf310d3ac80b05721d48aba59b03)
(k 6 8 0x1828321a8babc3e6671b21a18c9ca0cf98bbac3ae2ef311960866ba62e14acd26a2b54a75b064b030f940c3de02a9528f314a8a9f303668668f254c35d699)))
(br 117
(k 5 9 0x3e408d2950649ce60b171398b9252b56a45c34117058c9f22028e95ab50809dce69922e1ab7)
(k 6 9 0x86895182b58babc80a0ac72168d8cd5a93221688ba44164b3b2c629676cd459192e4cd63c0c236a5458cd116a5819f212633517313e43287d8c91d25e829ef1945a958ef3)))))
(br 97
(k 5 8 0x10110f79a362a72743d1780af4f91e2828931fdf24b49d20a8ec6c8ea0a9ac3dd70d)
(br 85
(br 134
(k 5 8 0x78a0a475318b9055a8cd7cc6c0becd4c9310eacd5ac0c568a62a4951e4cd4c887d6c56c2d6aeb)
(k 6 9 0xbd0af79c5c828f38b83cd4a75cf42e5830526275b36066122e2e4a51175ca5caf858b98188ebe44ac0dd701))
(k 6 10 0x236992024cb1c5790163c2c0fabd45d5e0c23e93b42cf75ccc43dcf6a56388babc35a1625f1d42cf6c780bcc808b58683ec15013e4122809dd3218d03216735ac356eeb))))
(br 97
(k 5 10 0x1fca54595657c4445adc2bd7a3dd163dcff55ba47c87f8bbcceb)
(br 85
(br 121
(k 5 8 0x4c89f97c7f45a947b86098606b9206cd11d1fe02eb)
(k 6 10 0x8b13ef722e304e921ab745abc7496e1d3170e92b66b253f83396e609857226445c6490a66e94959a22274a65ff031eea188b4058222f0d6a90320a416027ba073f23260abe4aeb))
(br 91
(k 4 5 0x27e7c98ef31331d2c18593b0fe4fb351703)
(k 6 8 0x1aa6090342dd2a50f724a8bba54af311d2e5a645c416333b19a8b79b1c8699a49d157493f3060a414e98b88bcec45dd30b69886bdc8ba02c11178291786b55d6af))))))))))))
(br 116
(br 77
(br 99
(br 125
(br 145
(br 94
(k 5 8 0x13f2367b94346d095da7c84a36ff26a40561968952e496a6b017ea4b1f0f78c83bd1e36cf)
(k 6 10 0x3f4ed1434cb34222cf23e678fe99669112748f8fe67b35aa3fd4912d8f99e7fa55daa926a4681d622cf66896a8b1176ae4808b9254ff4686aa2b012553227f430c2952e46ac053e2ec5cc6d9ead))
(br 138
(k 6 12 0x2ec3b5112649f8ed4d511339478da455657b347e867aec57a359a335aaa11fa6a8cf1fc408eb3523e20e5711668a3c6c4b59b2b4eddaa911f4192d4d6024a41434f43cd626ad)
(br 103
(br 137
(k 6 11 0x28ebd252a38a988b5452e5a9cc14469aa1478d9ee41a048d12d5c952756687bc057a0eb014251b11a43bdd5b35)
(br 141
(k 6 9 0xbb5e95a8484897656cd45d95b116690517a66cd4ed09ab3623435c98c7e9116697a0e24aaa4afae5dac3)
(k 5 8 0x1db1908330e5b11080cb509479212032d42480a0a84d8ce64247b418cd2f4ed12da7c15871f)))
(br 152
(br 118
(k 5 6 0x3de5719444254b97fc6c46d9a46d7a20d5a4d5731f)
(br 106
(k 5 7 0x89d1c8489f47e373502ee36bd8c8bb84bfc1ee915584fceb2d5490144c7ba0d5b11)
(k 6 9 0x1728d9abf42e66a12a5f1728d28a92a6622cd1258f8fd4b525a384faec89a134705d99d0190a371f9a88d976510bb8dcd5febd)))
(k 6 10 0x7fa232b0cd8891b0da44c7d43319113fc4f88899c5c9eec71f4184b8cd44c7cff5188d8b9415358fbf447e6a4d423e5f55a552588b34495054d63e7faf5873f)))))
(br 137
(br 103
(br 130
(k 4 5 0x54cb4878bd9cc94968b94691b5eb0c96a6b09)
(k 6 10 0x4444451d4cab492a3a52d4351e2230e6acd1214a61a2052396a4a8e861a12752b66abd142474fa2434726290c753284b5423a8aa655a22a99425aa4741024cd96472d0891d481969ee84cd57b01))
(br 138
(k 5 9 0x13246c141025babcfa1fc80abd3243552d51aa9ab344c9234d50ead)
(br 145
(br 94
(k 6 10 0x43cc3061a5c8790d1f0ee5c9fe5b0111f43c862872d544fef125a9ac24495358f9354051d7fa1ef7)
(k 6 8 0x3aadc8d2644251a2a4f125a78a130d4cab4618b74091a43cf74cb34334f14c8f754939334f14256ed5))
(br 152
(k 6 8 0x99186848c34251a40c49a225bbdd32cd1393dd5a3dd52d5135496061173580a121129926a0eb1d96b0dfebd)
(k 6 10 0x468ea4cb345b952d523a9a91d7f89a98602bd07518684a361a6682dc2e5873596c0445a5af126b095e884a7443d7a459391725ecb58684d6e0a97)))))
(br 149
(br 97
(br 94
(k 6 9 0x12f13f4c63e91bf49f8e278c14173359691f91c043b48ccd66291c0c2328dcc48916597c8ce246e42ff)
(k 6 10 0x9911ab911b444b99691b8691512e67ae51b050ea4c9024751a265055488d11b055cbf455a0a6791522a8ebf4ff414ea4c43ac8c8db3d72ed08daa48faac8fa46997e8ab099204752f8fea92de06cd))
(br 118
(k 6 9 0x19e9324687a0a4c42665f237faec1333119ef756952d31765488d7f89a9446727cbd5ca2a13eab2dc2652a41ab425636bd2e66303)
(br 76
(k 6 11 0x1fa66a4c7ebfc48e3a24acd878d50ad356471d80a0a4553111d30c8dfa0d544a4c44d4c7ec8dfebb115829fa11d80c8c456031156b4c53c5bc959a8a91511ba0bf66303)
(br 146
(k 4 8 0x33e1a7eae49d206cd23a40d9ad510191a06bd)
(k 6 9 0x13f233f46a91d5ec048e97a6abfc33e02405aa82b4c829055ec0c2ddfa0eafd8e9034051d6a9035e89782d04102fd668ff1fe53dfa47603235e87ba35a68b)))))
(br 143
(br 105
(k 6 8 0x212ed1aaa12746aa0a48d0576aa44063a6a9154c92345417c957ecc5da0ea972031584ab484846bf446c1586b9)
(br 97
(k 6 9 0x408a93a93246bf41d48d265facd12a424ea54bb4474bb7ea122a72525b3580af43fe7241433d72ed48886c15771b)
(k 6 8 0xff3f46ac0480d045ec944961a4b5fe4c48ac760225a6717ca8c95fa9923a25532146996a9012544ad15255ec24355767687eaee4a5c8ff4253f1dacfa185da24829da84c54768bb84b3d471b)))
(br 161
(br 129
(k 5 7 0x8d265fa234a2a4a996693516f255e9114847fc6ddb31)
(br 141
(k 6 11 0x3b467c350f2929a85059a8119a5da6491902bd9285da3acf6189f43c4c53e4c59f3576bf42bf3148caf2470f4fd9b092124748eaf58612a894c42e4ea2e4a92fcd5daff)
(k 6 12 0x24a495324744cc961e4c44957a485331d808997e9da17a76c3e123fd0915223572fd07b9d5fe3f976678cf54bb42ed327b8bb7ea12cd1fe51d1d8691d8487b96ca352e021e30d405095daf58723)))
(br 145
(br 103
(k 5 6 0x4745eaed091762ecad9789549546fd15a6a9254b484a3afd4d57b01)
(k 6 10 0x69d6c8190d58d0fad90c4c8ed5c84757280bfd8657096bb4c3264be21cc310eff1aa7697a9f33887978409325721d4602fbf532cd202ad20292af56ebb))
(k 5 8 0x1722b59e17240bf5053b61ed3088b349aa4abd242ed9884c9db3b34c4953e97c262b03)))))))
(br 94
(br 103
(br 137
(br 123
(k 6 8 0x50c8ea6b4b11f470fe4951d9c90f2b652474a1c8e5a1fc58a5c76a32a99a9dc8c91d5152d4c9514b5199292d465db2b)
(k 6 9 0x90a0a80cb456a03091052a65cc065a2b50184a5c8095aaf076c1cada98f34e50d20b2b3f8a3bcd2b57c6c80a3a4b4af86a1246e4a4a41c53a8dce5254260a4a551485db0f))
(br 125
(br 123
(k 4 5 0x92c2c92c241c68b1924701)
(br 141
(k 5 7 0x135a3bcc9f13e4fde68b24210f314a8378cb3138aec9a8e64bc9fcd5e6af)
(k 6 10 0xd584bcc9084d65f0184841c64859e680c84356027987995b452033591c267e9708ba2a524fe4213266a04d596892a028124680a4ad584aec8ca4a969258489fa0c9abce42af)))
(br 121
(br 132
(k 4 7 0x25c9a931495358589aaee474f24648e4307)
(k 6 10 0x4d40fa4cbc54b1d2364d5ef2525a2eca2a3aaf90c1c9a88b2be4223af19688ea3e23a8ba7bc67e7bc042baf18e9314764b0f11d9691d4967e8781c656c34963705))
(br 133
(k 6 10 0x5dcfcaf3dcab88ea02a320252d3f7891d405fb23a7a2c516429484048378c754a22d3f91a644588b5d8589035757a368784fd0c91cadef252628092149502919234066b09)
(br 97
(k 6 10 0x404bb0f1abc1c50d761065dc35fa0fd45a5abb83845a8c295e2bb8089728cbb849ef230fd28e45c1d093a822e0f213c63a23efd42478c149490e3bc1d771b)
(k 6 9 0x994050520a43505789db0f25a76c1c4aa0e21a8b7e91d8090d1ab0192886c1dda53d3f24a4d4d580cbd0784c8c9293541438c1dda1cd234961213fa193f8fbf5050ada9c1c8e95a54d3f5dc25471b))))))
(br 93
(br 131
(br 144
(br 106
(k 5 7 0x48c5a923349024b0a0c741fd030991909799dc819e653e473d)
(k 6 9 0x12906791a3648e520a28b2bd03452465168248e5248dff2d05f6190b4a4a7c8d9a25b237f92384c34a0aaa4348114f1b186ff23640d050a3fd1b5290b48d431094093246d4b49404cb1d))
(br 129
(k 5 11 0xa0a9ea2bf5e26a93d5161a84c8c848951c53f1b030d8c76a1c71204be3b4ff29)
(br 134
(k 5 8 0x9188b2bd1b388ed85a04769fe4b53f46d86292a2c8e12b1051a64b59d98622cb530e46f1)
(br 149
(k 6 10 0x129354f11da3e9024a52d4a8d580929354f1418ed31d0c4f5e21fc32a8b293c4ff7e8f1354ff96c8c788f12f9fec3)
(k 6 10 0x829fa848811aa40bce5b1f1fe425ab1d2172921e28a8111661bc4d523aff968d53fe13231163b91d35485c8d3f1b10525b197d91f1ab1d798870c38e9c6364a505476173f)))))
(br 145
(br 127
(br 125
(k 4 4 0x4b5212133f0ce4d67f1b)
(br 167
(k 6 10 0x26a610a4a4280a2cde5450915b2d4bcbc908fd4849fab9019f8958199c4767e84a5a4252d3e9010b51f9c5162923f17d02b7206a3)
(k 5 6 0x15143c9ac251b1015b96519d865446776cac3f6a296945526131f)))
(br 132
(br 106
(k 5 6 0x2043296b01162195024d52d474d297106485415391d4d60251)
(k 6 9 0x14ea494425549495f6475252427f4fd0fa1c6c58901448486868329c5b9359789aa16870128c34328ee5392e25c96a4a25e8a3f8f8a72dc5b9de1e24afd464a7cd4de1471f0ee9fd0cfe81))
(br 142
(k 5 7 0x40a36fd14f2370d43eb60e30d53bc46a854994909699fb549094f9fa95e301)
(br 152
(k 6 10 0x14f47d0343c07a328a2fd85a1e730fb3f65e87c6ca2a5a0d24ca9418499a0a55fa1520be614a99c719abc40bf4f3ed2585a02d5)
(br 102
(k 6 8 0x8ca4b0b3ec4f9255b9f6354979470da7c0c43c27ea71b308e21fc8b0df1b40bf41c61a0a797c358642d0fa08950de7d0de2fa069ef1)
(k 5 8 0x10346c7ebc45151b7e84ca574553e063c6022064bdfa4fd2f78d6420c997e92f78d161ac3))))))
(br 152
(br 127
(k 6 9 0x1db2b2328f88fa7e67858225f6710e6a78dd4c8d9f6a308ecfe5629c47512718db0c61a6a4851b7689ac8419ca39ac669f03)
(br 141
(k 5 9 0x103081ad4fe2d53f3513eed1f640d0e6f0a727e6a1c4de89028c25033ee4247e16a5)
(k 6 9 0x10905fa7a3f0b21687847194b581ca426a79c7e02878fd14f9ac6412f45d3e6b218182663aa50f3a791f5acd616f10f38fa1223f097d878a131f0fb2d66a5bcfe16d5)))
(br 82
(br 120
(k 5 9 0x23e4ee32fd10b95a3f0512b29e53c0d0b8c8a73fe362d63f350859de7e1de571d)
(k 6 10 0x14f1b1033ee363ed1b4adfe2567dbfe7f211219aa3b0123e8190b09ec0dff0f4592556e1211f49429c85f6496075323a4acfb90bfe7e27ea7194909be3681))
(br 159
(br 68
(k 6 9 0x84bed0308ec06568590981c34288a7378951c4ca29d031b119496068e8814049aa5a92bee12d511d95841c25f6ff)
(br 75
(k 6 8 0xf12560b59ac85f6ff2068691d7892b29e95c2dfe611fe848a79f6ff25a8fc252ab118647de642606095a7c65217d88b3eca7c261681)
(k 5 7 0x3ccc31e6859f64652581b3446cf1828f3808833ce171d0c395a9e30df6ff)))
(k 5 7 0x3f5093cd0f3fc66a3a54d35848c37fc6c87903978f123ad521e85a04ff9583fea661caeb697))))))
(br 87
(br 131
(k 6 11 0x11d14653bec43e520ff0f4065a274718e887ca6a69594790c4c4ae5a8ca3a1fd4790bcc405418e91b54d3f948fd95812ca9459ab1d1023ed16430b)
(br 159
(k 5 7 0x20a84a8c959470b2368ca4a5393526aa385bec494a1c86123ee368792147616f3)
(k 6 9 0x95c2c9a866cad1a43ea6504c210d95986031311923a92c6e56f315b43d2b798aba1f2b8588118c9d1170b21a97a523de6a0c25396a54879e680ad62697)))
(br 97
(br 123
(k 6 8 0x3fc3f9ff1b1170d25a3fe6a56e5e8fa5c8ca0278a4246d2f81a949ca3a3fe0245a07232728e9e73f)
(br 129
(k 6 10 0x97a0e1fe26232fb11f0711e4b8ff13a39d44852e49448d2542ae4ce44d252e42a6a24c63648ec65924a5c99cff2b10549656f31319a9471fe5617278cc507979091fc458ce7e90da8d3e4701)
(br 141
(br 63
(k 5 8 0xb548c3fe42a50a58e93179a2c3fd051fe829e31da18f38fcfc2b33f2960a7e8529d5ff2b)
(k 6 8 0x83a3c3abfc9c90579c7c3b91f41cde20e6f8e91f79cfc2df073a9e68b0fd3ed07378fb0e307478a910ab90da44857839c5fe67))
(br 159
(k 6 10 0x21a8fbf48ebfc25e3f0903f9c4830e2677f9070b9838b97fc852f2b041ec74729e3290a1247cff51bec908b98e8f1828b941e12f3)
(k 6 9 0x11f80cb447e030911d8489acc52380c8415b83cb41d5ff211215289cbfe634b89840613318f94b1fc80c7cabbfe46a3)))))
(br 91
(br 129
(k 6 10 0x2749fa625721e4045cd04b59f93f7fc2c8092f4fe4af712125e2fc954a425259f9453b45196b2598d0c9288b98c4c4ea12519163b48b0be38a02b52194f07)
(br 121
(k 6 9 0x25683a1641d1f5188ec1d0b415094bcfc44e5a12f45242809e2a58e8a523eb7c8d3f92bdc5589d25d7227e4b94b1d13f8fc15e30f)
(br 137
(k 5 8 0x295ff5710911f3fceb21a5a5c4ac634e89d1c4a745c3c5192e294ed25a86ad65648d16f7)
(k 6 11 0x3c501918ff2a71f0b941dfe2fcfd2e25c3fd1683078c051622e3a92c8c76a4a22e923f525a984eae4cd1daff4c656738792b2429489f92d0c8e89f92c8dee0b53b67212f3f8e93f80bfd470b))))
(br 75
(k 6 8 0x12b1fe43d3f84d0c2c6639fbec16b1f9fa56f32127b876a74478a6f742697130a78ca42b4829dff299f89fbecb5227093b66303)
(br 82
(k 6 8 0x7f99c4ae267f11b0b7133ccee24ab510290bb6570f2568993f79bdc2d8ce16c879cd4e47853c852516b2b44cff03)
(k 6 8 0x10b0947479bdc4263a7f0f3213032d8fb2d4ce21295a4b03212f33fcfc1fe6a57dda7f8899e64b0b589bfe1e51c4f8b52f8ff3516a84bfc5a90a338833fbb60731))))))))
(br 129
(br 97
(br 149
(br 63
(k 6 9 0x135928acc967ab50fb051624ca0a4d5293a8b527f054ac345c9054a90552bf44a5059792f51c2e6a3677f9254844a92189c56beed16a52956cd)
(br 93
(k 6 10 0x3b451294589da52a5c828a553dfa4144cd654f4fe1a2dd9a2b30d204b910d3ad3dda5f29e1da715a94a6f1fa1625494a5c99ddaff)
(k 6 9 0xed5496a6f23c9f8a535a2c12938bf421c3469bb68e9711b0ff9ec154a2a4b91235ca344169eb1a95fa156485fea50da45ac4415fea90da54ae5da2dd9a67)))
(br 137
(k 6 12 0x38a3c3faac8aa066a94b3494c34908b598a52ed252829354c494a63477692f495114a53566a444556a8291586ce44be1b01)
(br 131
(k 6 9 0x11f2f445290a297c8f888204bebb94b344be224fe530d159978404be999184292a710bb2f91f6394bf447a4625c5c8bebb0755c99e5eed)
(k 6 9 0x4c44051e86c548c879cd51192cfc8090e3fd33232be4e515a392953e4611f110eb1b08f2e5da7ecc45da024cc8e5e24ab51770504cc8d2219e72fd26a4889924a815db367efb))))
(br 93
(br 131
(br 118
(k 6 13 0x194671aa971111026ac550d9797c849230754a4999195c4b25694a5e93b189dac4284b52ba644265e933891b4ed2322a86a132f439fc5cc3c2e6568da469f)
(k 6 9 0x12929494ab484c3446d323ee5248d3b5054afd08110278a1a998891b3c478c454acd27a21ab55c897ab44865f0d8491148488a1c6716a5f25e7d921849fc90a7d9ad5))
(br 167
(br 106
(k 6 8 0x8c93b42e4a90a944ee3226a9da228792cfc92a024b897b34be4bc90b34de4ed3f1513e378cd19e76798859bd3323)
(br 118
(k 5 7 0x91a2acd42491c345292598a46b92425450d2a32142646ff)
(k 6 9 0x27e8ab3427d0d5a95a27c8166c448696a3fcb92470d4555ab1092a22cd78911869fe9910e78a2a45421d0b9dbc4b9232ff7e827c6f92d4c90a324452192bc59aa5)))
(br 125
(k 6 9 0xfd246ed16d4d56a5692f7e821d732f76cc452a0a495aa246d556c2417c815282fcfc814c92f15f408ea4c9254551143cfdaacd)
(br 149
(br 127
(k 5 8 0xad28eb3bf44a9fa829055290d485ab5d21ab524648662ed)
(k 6 9 0x3f4ed3c4d50a55a9dab911b5a85891b4c94b417e82565f1b13eb976cc43b47f49888c34f1205321dd4a4fc86c3d6e16e813c43b52a57d3f92b5476ae53ecd))
(k 6 10 0x5aa4a495da29c5f4642e43cb553f259d9211e240c959a27c6aa4b2f84a944959a4144459b3510252c96133f0da2d492a6478a959a2c48d94ea5265fa16b2f27ddb31)))))
(br 91
(br 102
(k 6 12 0x87c944fcc49492992cfc14aa2d05323dc9d2167ba64d52964a1e53f3dd6a25e4fcc4339aa3553f15768f745cac97a1f13116218d58496f43dda444ed4a54f07)
(k 5 9 0x3fc4264b3f1165aa4a769722168b2d4ed7fcac5a9297692184c1c33916495ef13))
(br 105
(br 92
(k 6 8 0x4953148e9e4360f090fd4150a528b1235352955aa706d88a0a445054683fc8c9ec1daa0f3929b54ab5)
(k 6 10 0x48490c944be2a13f0d0de4fb56470926a2c53592915485db3124a23c9791e4fbb6632b10d35613071da1b4808975911a56cd5470ea56a1eed8a87543d4a3560f13))
(k 6 10 0x12576a94959f684a4b3f256408b59aa2216a8d26412233d3cbe0ea5ad0c445732b4fbb6622569f1fe2a24b0f2a54acd)))))
(br 134
(br 97
(br 141
(br 93
(k 5 9 0xbf1595cbc1fd47958ed25505474214ef4783b3c33e6a88883a560b1f19e4c8aca1e0b3f)
(k 6 10 0x1fc2c4a90cd67bdcf19a8cf1fd3f828b5272b92a5da7510541e3e4fd4e4d44d63eed27f053791e3b4953fa444584e4eab92a5da3dd9b1d))
(br 123
(k 4 9 0x13f0eb2f26a1fe3a90e55cd5294b94750d9f13)
(br 105
(k 6 9 0x82cfc47cac1fb358f90e9491d4aca367c8c4065a4066a416729788f4be57130b1252755da3a2551d20b454fe5707)
(br 159
(k 6 8 0x1d458e529147424a5aa65e2bb16a4a8409c45aae4860a97fcbd072dd160994a4bf0712aff415772b)
(br 93
(k 6 9 0x4bbfc3f50225d1f33e0f63162455214b502254b13b50e334953b4b16787fa13354743f69e7fca484bb4ea0fecd2a41fe5a84a5497a2d3323)
(k 5 6 0x117150fd8f9fe0ee753fc8c96a121172991888a0b2d22e5697))))))
(br 93
(br 131
(br 118
(k 4 5 0x2470f28b090cf9d8b99c8cf476571b)
(br 132
(k 5 8 0x12b230909d59b1d25e8d9439d87f1dc9f4ec9908b1fd2d58b3e46d5)
(k 6 13 0x2c471222589aa950cd0e2752c4d5256468b04eca31b173216aa9c48dfe242d58e86303cdac63a194641a04b7217111164fc8d9a991323a866a647f972758889f3fe0a22291b34222794fae5aab5)))
(br 145
(k 6 10 0x7fb542c4d57fad4589aa668f18ec948899e222b55b8255e2cd4084a96aff58890bfdaa3f4116ad78c746abfd334f16213f3b264cf6ac2427e3aa792f28ca8c3dfe46c679332f50e12ed)
(k 6 10 0x11f20c4753282d0c82b4c444ea8290f23b1b1095a99b3f4c91b1ff3f6aa242dc7fac6564fe16972562652b47e364fc2dd5e499474f85c542650f9593f2575724a445334328e1620b25424a1bb636cf)))
(br 105
(br 90
(k 5 8 0x1da88c4d092227b90f47e0b3f1aa76c544f88d276d580c8ca2a1307)
(k 6 10 0x21e7bc4c569ab090cf4e9aa35458c8c58a0278b3d2a2724bc14b3a7e852429c8cf9d93b9fb54415aaa922691a36215053560e775391d2473512341ea63bb5612b9))
(br 103
(k 6 9 0x24b0b44c8ea1689a648592b89b544ae1684851d4346cee43d2d95bde26b110a53a122a5da12ba1bde16414a8bb42164a76c6c3ba568492b76bde26b9)
(k 6 9 0x20eaf08b22aaf1173f116f7858abc5480a96af3de26b71aa42d320af4cc74f71259488b2d4ea3ddaa2bcf711651cfd330b5b91508189a5d56cd)))))
(br 84
(br 97
(br 159
(k 6 9 0x11b36bed070b946e0e257217fc7441e2ab51e27f93d47637052361d499919ee4152a4ac3a91b98a8278c7491d8d4afd22247511838fb3dd5641c839f679a8c264a57e9f68399e36cd)
(br 149
(k 6 9 0x14b013f505242ff1da7e8ed414fd5c91d3f4b5789febb1074159e20a8e9fa41d5b76bfcce4b51d09596a3b053f482a2a4159eed3fc6c20ea58a9078e85f23aa79bd1f14acf829dad3)
(br 144
(k 5 11 0x4064683a268d91b7f88dd0d1378c742665ab520e799563ed078db3444e362ecab7d889c8dfeed)
(k 6 8 0x111475151fe439011eefd67c8c3fccf969a61daff7bc4c968f325b05699ef1f0b596a3a20458a541de868fa95fa2947ba059a3fc7fc8c8fc547d9137bb3ddb1b))))
(br 93
(br 118
(k 6 8 0x829f71b1f7151fa465ff23033c8dfe06746e46ff7dc84409aa8e8498b54fc1c8ea2282a9482b3d7246c6723b0748dff2b)
(br 106
(k 6 9 0x48dfe990cf5c91998bec3ee2a0b95ac1ca9a46ff13f989237fbee5a6d20e4c4753c63221c16a7dd167e75888438fb42d323eceb318aab495a0a45890c1ca333d323fc90c1d4f1d)
(br 126
(k 5 7 0x11f16222d4b2308fcc5f71b20a3fd624c51d23a82bfd321f64cd8c43e168b46d4b2b)
(k 6 9 0xb11ff1116246ca2a36445e27d5289956c54256f13fd3242cff4048b0ca9920e8d8997f9e23fc9fbc6027d52c7423646cfaa59d852a7f1b0fa9e86796cadfe50478cae3b05))))
(br 103
(k 6 9 0x13523a99226ed216485e6d5078d25133e84ec4e0a1b49d6a8fb48d357eac4415aa07596c44fd12b4fe5ad509d3f637057d882c6c8da1e7bcaddab9)
(br 102
(k 6 8 0x88cfced0a53b616242f38a819e36fb3dc9587f9fbce22b521689935455e64451526a8abcdf62adda41c88a43154c8f321679c1daaaf)
(k 6 8 0x2c63f0502655ad58391180cc447895bb55641d056ac4c7d9da226a73b55e14b1d1ee23b2183b542963a4ec15a6b9)))))
(br 79
(br 144
(br 102
(k 6 9 0x1118fc6d23247090b98e92d474d542647070f15b88146cf15d907578ed2bd5616a57a35730b10f5596e43ca0a231f23a6ac1d762d49fc2c88cac5aa3a6ac1d5ef3)
(br 90
(k 6 10 0x295e27f972444fa3fcb99687f9b41467a7d6a8d511b98a46ff76aec799da4d5113b5564048fc25aad3)
(k 6 11 0x7d788f13fc83a367fd243ec0479a9e3a28a7dc54cf102424fb8da942f92b3ec8752bfdda1bc6d27679c74ed087144f33e9da7908fb3e127f9433cd2383a65aabb17607a3fd0736aedaab9)))
(br 149
(br 93
(br 92
(k 5 8 0x7ea9412a36bee5ad533442c8ea5b073a896c1d0f67833a960aed19a4465a76a0ab5)
(br 106
(k 5 8 0x47505095968ed8dbec2146d1f4a2334a0a031d2292d3b51d38c1c9f85f2544c9c636ff)
(br 127
(k 4 5 0x222b52a70512afd0718da1eed)
(k 6 11 0x1fb232942bc997e8ed7d91f2560a80c54808a520a3abb6924ac1c828a57e8fd668ed23a769faa520ecda2a04222b53f4ed988a58e8fd66c6c20b0b276fd24b1d5288ac2d3d5a9074449ac2d9af1))))
(k 6 10 0xb70ed7ea1e7b885bdd6e12540956455330b22a4fd1b88bcd5ecd0d545892a3a76bdc769fd72254ad3548e9076a8f388b355ecf1aa8286ac0452c156ad3))
(br 93
(br 141
(k 5 7 0x11d3b4cd262848ed829fb430da19f097e898d7c91bfddafb098ad4da24a7da95fa222f33f59b1f)
(k 6 9 0x7d91d335e627e8123ab9a1c2c0fd5cd8df6a19a61e2a52d4d509fbc622cd79c7c7f8a1145fa80909a184a9fe789095cdc47ea123f5ff3b338b533484b55e723))
(k 6 9 0xe71b08ac7d438d879a870b57b347b8ed3ed1f1fc255fa56ac6362b42b5f71b57b3c8d81a46d84c6c8290198c7d6ad3))))
(br 144
(br 74
(br 102
(br 93
(k 6 8 0x10252932204af265db0b13f85a1227f0b2369fc463ef313252833ea6af409728dbec1332d8894f4b5ab07)
(k 6 10 0x9f99e4ac5abcd2e132889da4bad61eab11b7da0e2ad1b79b0c4fd2b85833e232b7d88d35499839454fd295053514344e6a8d19e83a6483b55e6af))
(k 6 9 0x156c307faed864552d4c894b4d1546ad46991a3fd074265a3cd0b3fc972167f9b484cb576d50ff1ff2b61898bec29647091329192b52bfd76ed))
(br 90
(k 6 10 0x3fc529f452b4c8d9114d47d235e27fb0c2de563ec94c1d76444fb44c27e9994c1de6cd17642d0f3fe5689bb44ad011fe57c4d6e44d0769866c8c7fcac66c1d76d5)
(br 93
(k 6 9 0x36b5426afb41d022570b3ec3a9ab074cb34789aa3e880bc491bfc7fa032b0ef078e8f316f97a36fb1ab076684f4beff25e7fbeddaa5)
(k 6 10 0x26a8d20ed520e990ff1e3134e857c2cf366adc3dd010bf073cccf0cf83c6c404afc4e3a66bc4958998992b76bfd4ac3))))
(br 97
(k 6 10 0x7ebfc444b12d4b9969fa9719a768ff9687f25dfabb20a204ab8a894933237eb4c769fa33d163b5051dd763cc8ac1457e2a7f8a54560aed3f4ff1b)
(br 93
(br 103
(k 5 7 0x3c4d541441498bedab2d1157dab485a0e3551b7db3487a36ed)
(br 82
(k 5 6 0x19a505fa769d47f87fc45e29913b3fdfa3fddb05)
(k 6 11 0x3547f9faed1db151db07948989fcff3aa0a9320a8a95a277073fc9d9ff05969152830748c977e93b3fddab11fa46dda4a4f1668fd262ed7f9151ab2d2b4fd22a4550788b355e99)))
(br 103
(k 6 8 0x1e3353549924a811331120a5690b1a71543cf7ae8a2c143ed2ed596ac457a367b8cd928973dddab9)
(k 6 10 0x25c878ed2d52ecd24a135389357892d1e71588a348120e8a91541e229966abc8088d2c62a1c50122ab1829057683f54b252d572d3)))))))))))
(br 83
(br 129
(br 93
(br 161
(br 82
(k 5 7 0x21d050449fd0f250899d935157093fc840d62f9ed3b3fc6c9a93b878fda793f19)
(k 6 9 0x4148da42ed121869024647f43af44093f3060a16a92a7ddab913e2e50e12b3f5592920f114c91b088c955694cfd077691909555cc478a53072257acd))
(br 125
(k 6 11 0xb94fd1c6688730dda828ed414b954815a9e944a98da1c44b0e6a29461af42ad7acd8ccfc334b94250e1da46dfa812e5872f)
(br 131
(k 6 8 0x3f47e8fd2dd9a990b728b1966c449ea36669faa5232232cd30e1a7eaf42e50d978b921aa93f6462a4fd8d8b930e52ed)
(k 6 10 0x14556cd2761dd56ed112bd1324357a1fe5ca1b2376a2aa92464362afd055c545c9e3255290d2addad30cd888cd3f47d528428e222caa54cf47fa8d7b19))))
(br 97
(k 6 10 0x147131ac19a5b89c6c4aaac14b1b465077e93f2248aa530776892bb51127f3566bec29e8d7e8b722efd529250fb448553069f355ec04156d3a788ad3e0a4648da9f354957af3)
(br 105
(br 92
(k 5 8 0xa513f48cee4a52356a0f0d24a948a7a34ad9a8ad52bf505)
(br 137
(k 4 6 0x4690e5594ab520a1dddac1)
(k 6 8 0x439e68b1e641d0e5ac6c489e65692aab27a3cc879e6c1a785b4555a4644d632c141cec7695a22c76cecab5284f62aa54144f8aba7bb5822b49f0f345a76295574f41d6b09)))
(br 102
(k 6 11 0x1434ec7b14a253152952220f3b4f95a8b24a8c83b511a1a7c446870f12a5a88d08da19e53e4895a5f98a2a2f4910b73ba330f2b54aab)
(br 94
(k 6 10 0xf39d84193e56a0f3b848ad7f8ad89a2c608ad4044f9ce121836f11b9a9448da3294d0dfe21442cc41fcfd42a5d72224ad089a264ab720246d5afd1e63c55a22c7341c654aab)
(k 6 9 0x14a7fc660a9d2b45a90f27cff4284fa267fa14ad9abb41a47f9dc8152bf426f3d3cc9e9faab528849fe89a749e93b8ca960a2430920f3b3fc87c4ddab7))))))
(br 94
(br 93
(br 125
(br 132
(k 5 7 0x1fe97a36890c1828519a892a6a89205ab1910255a36fd)
(k 6 9 0x11b3f48ca0eaf11f41d197e88cd4c2246f25892a24c73f8db0c2ac1cca2529131b2361c67ed58cb34829358d9359093d4c431cfc38cd49ac8632ff))
(br 131
(br 144
(k 5 7 0x4a523237450c33350991c34204e25487fadd4b1d2660d28b3348cc26462bde6d5)
(k 6 8 0x20a415fb1f4747f91d54909a1c8c549fb1b1054a48293d6ac66661e43b63230e3a718dcfc10943c8cc340861c8de30d))
(br 145
(br 127
(k 5 9 0xb71da868ed0895ba37719ed4446d1256cd45161afd0f146e6a4fd1b9e94f4fd4719)
(k 6 9 0x61c348e8f161c048d8cd86bf43f69e8c890d0e3650ca1a9f3529efd28b1940879286812b4a19fa9aa251986839d0d35112b7465ab09))
(br 141
(k 6 9 0x7e8c326a44cf5197f9c4464c3829fa26244982637fa1c829fa3f61226b537fc7c14a60a7f2184884a24a52a69fb060a27dfb43)
(k 5 9 0x4760230d1d828b784882d4d293548ebc61e05ba2e3b4f47dff3313578a3e82a123561ef3)))))
(br 97
(br 121
(k 6 9 0x107214a523a8fa668dc148c8f746cff2522e89889a2f4b518f157909999373c43faadee44cfb2b2549dc7dc5e3735)
(br 128
(k 6 8 0x7e9eeab1ee8f9054d4a58b9050973b85596d13358987f0f69702a9dd2aa391d2c4b95e11246cd5eefb)
(k 6 9 0x2348910a469aca5a669f9137b9ec3fe663fd1744deeab10a448fd3c59b1b13384a7e578449831327f237b88910a41d1a44b36364b1f63366641d133ed5e83)))
(br 121
(br 87
(k 6 9 0xcf41c485257da0c90a1e237054752520f2111b89cd4c67b24a8e9258b82a5ab07908236fb679c66a8b)
(k 6 9 0x22c5b82259f3513567c64b739c244d62e43ce64b878cd44745889cd43de6b173f887aac87a428b5ba942a61e7b9214d4ab4b946b9))
(br 125
(k 6 11 0x25d9e7fd5451cfc26a52cce3241e42af09ea32738d9ee9f0ff2be320c335848af7eab44d6127e91313324a91cfe6a7ec2516519137b8419471744d5f01)
(br 85
(br 137
(k 6 8 0x40480c8482a027f87fa352f331167f87f3fd5b1b21a9a8c12963a14b3580bdc5695344a3248492a0b536087fc76630f)
(k 5 8 0x8f8892b43f50f0f0c645bfeb73309f8f9cc7f8c1438fe3fc45e630f27ce743))
(k 6 8 0x838ff41e73331fe839e27bc746099e83c047fa12789eead067c14ff9e8cd8384ab04869fa84b3d5b1b))))))
(br 134
(br 105
(br 137
(k 5 8 0x4b99f1722c4a96a67d842034b43e4643d1b679dc22d6e4056a891725596248d155b99ead)
(br 97
(k 5 7 0x245622e4a140952850919dcaba5a368d23683a0246d2341d7695)
(br 92
(k 6 8 0x10f45c355032312e21f1b678f191cf49fa3e8d8bb919dc5892e6788d91ab46aa0a41449b563a21d7707)
(k 6 8 0x48d070ab56a0ebb1179d9078dabc246bb768915693b10f429aa56b3d622c491a0ed508791bb56b09))))
(br 97
(k 6 11 0x26b1525c4a87b44abc4a93544bdc04692b093c4b691406963b440ca44aa6577230855488550857a851a668919dc28c644a99a8919b074884155250bb4cd20a83a55771b)
(br 93
(k 6 10 0xa34545790e51d6c23a9941484a1e7f431da82a3b070954088776845828a24915b9022d5194fcedaa1da6abfc4a95a6ac245b9fa6a878d0cfd4ab353323)
(k 5 7 0x2127badc6a932cd33c67c6c5c95b50d9a1354bb348db3e26ab))))
(br 139
(br 97
(k 6 11 0x8d8f33ed1b9a8af26af34aa3479b4c7b9a63dcd3559078dc744552b050f77d82052b291f7354e5221567da347da96022ac83c6e3afd1078a88dbecf79aa3acd)
(br 105
(br 92
(k 5 7 0x41c14d1a4754afd20e5291b05046c066a41e3a53d3b9eb5420f1b6aa0aa9)
(k 6 11 0x89c144d612fd1021354abf42ad1b42bb44ac1612416261033b11541cfd9b9073f489c153a8b27a475fa83c6c829fa7985340aad4ac113b4f95e13e83c6c8aaac8395a4fb561240626b5))
(br 85
(k 6 10 0x10b1b6792eb908da27054e89ac156a5695b50cfb44dda3cd193f47991d8c8737ea054ac113d2b636cd)
(k 5 10 0xc133c6799a3063a33d5b1b11d60bcc5781e695588fd528ed3f502af609720f715f1b49ab59afb))))
(br 144
(br 106
(br 93
(k 6 10 0x3351d0a59ea628ebcc9ea3b0102dd4a5ad0cee48e9e8cc249e88b48e9e8cbfc2dcd3529724cd237f899132a98e8a527c992559b07)
(k 5 8 0x48d1533d1b17216e8b89aac20ea95cbcc20e8b52909404f32a484a7d6a41d72d3))
(br 118
(k 6 9 0x14a43e26d330c8ea1e50c8db4d3e0a2a06872314a4ac6d770909f60986153235dbfc4f91b152ff13f7fc6576fb)
(k 6 9 0x5caec7d8f35d9a6a50fb4454b150b716ebb29e898f333e0ed3083bcd7669a7d4b1d11b4fc61977237f91d30c2dd6a78a528eaee0e2a45594a4caedf6cd)))
(br 84
(br 159
(br 97
(k 5 7 0x23aff08ec1c8cbfe36ed2462e5f68dbf4789fe4e4bb4763705)
(k 6 10 0x3ec1fe998e89e91d83a32ff8291b2e4ff7690541c82ae483abc2b4318878dcf6224cd238e87da1e32ff6aaec415076a883b55763550720f1b578d513b8f9078dc1572d3))
(k 6 10 0x22acd23611b56bcd5ecf10111b055cb4c22af12e51b4691b7e8fd3dc7bbec224cf48c6dda3fc7691b1b66b0c5a9da414ed618999338ea32225198dbfdaabb))
(br 105
(k 5 6 0x3f676a505320479b56132320a183377ea3a08727a7360cde131b)
(k 6 12 0x1e61cc67ae43fe863b56a50d5ac10e6a1b35571b1e63f452bec1a4cd3b56a3b52a225aa631f6829fb433ce363b45299a7e9da870a17ecec8ebce46bb))))))))
(br 71
(br 97
(br 94
(br 56
(br 85
(k 5 8 0x2363b444cd4fd09e33c660731101a59fa4e4fd40495bfe663ed2b8d92b4044ad478c99e06c1)
(k 6 8 0x24f013cc8391b22d9e60ac460a0eaf08cccd167d846ce51d8d88b1138ca0f1b6791f41c9388b9cc4d0323b1b20680bed82a3))
(br 155
(br 63
(k 5 7 0x2ac44a2c45e9693bcc788c120aa593cac26af384858b3cc182c6c2266303)
(br 70
(k 5 6 0x2c45599c1cd9e60b1c4249ac6d9e26b0147582a30fb46d3360a0eaf)
(k 6 9 0x8d880c0d82a32bc236a36788ea8d824151d11d5195f010f340546cf20a4ad019a91b4ae3ac12ac9c304e6458c157879a36cf2728eb054622481b0556236c121260a36a322caf25699a368199d4b19)))
(br 67
(k 3 4 0x40d573915649df701)
(br 177
(br 125
(k 5 8 0x237352564a52d4d62e146c78fbf4106c78fc64ad8b922f0120cae1015acb53d41480cd63f27)
(k 6 10 0x4baac2ae02f3212869fa79c6c579164648ebf6370719e83a0623af123ac17f8b112ac11e260a95fa14b2723afd14a5ccd60215e5891d60bfd0540c2558219caf1fd4afd0e63f88d4b98e57c045f2b))
(k 6 10 0x12b12b51e5afb10115e7b898b121a80d4452abc7fb065611a97212a528e80a56c17dc9c28d2b2acc642483c04959093fd56c146ccc839394048ccad8303)))))
(br 134
(br 149
(k 6 8 0x12eab1024cabc2552eb91166992e33cb763840a548d57a8493a963c6c61164ad8e2a40c9712aaf8399eb10f1469da1f5622646995e8d8090325cd31da9aa2ceab5)
(k 6 10 0xab4544590133c57a24579ee4e31c2ac8b38a5d15a58ab284b569c4c97845957378a92983c0c7691d679052463e4d4ed18ecf8987f31d39464891131d1da44a46b63b5054760f1b))
(br 99
(br 102
(k 3 4 0x4ac4447da862aaf)
(br 118
(k 5 6 0x292fb2bc7dae48d860c165625c92a2a82b05f6b1)
(k 6 9 0x5c893cad632d095c74cf5089c9f50925c4266acf5882e66b2b4745ca3b3960a348d8af182a12e451d353aac5f611aaf23a23a8d60a2aa11319a8974289ab04974aac656fd)))
(br 129
(br 131
(k 6 7 0x16e69a944dd025b52a8d16e11b1152b3422b5f958ea22c2ccad6eed09cc5df651e3628eed50438ca656fd)
(br 138
(k 6 11 0xa12942dd9a52a04808c195a54a7929af9114d6024a9470a58092a7f7dd8c469f68726a3e82e99d011a67d5299a4ad357687d2346096252bb45bb350216ea116e9a9a6a536851a34529fcd34652b37)
(br 96
(k 5 7 0x1012c4750a536c14a389529656fd036bec498db2b8d9294c5352534716a9294f82cae26ed)
(k 6 9 0x12b256fd226ed07f338fb849a627a9aa0b274aec64d46d13588a124d632cd21288bb66ea50ab2642466ea5668296571b7e91b15648c4c1b636fb2220b29a92aab38caddb31))))
(br 139
(br 74
(k 6 9 0x4b47da6a296a7bcd0146c5448a0e14f8a92e53d4b3579b3441e364d5f649c244b99aa4f2d9589ac547dc9e03052b68d867cd5f626afb80857a4c4b8b960cd423735b1a9656fd)
(k 6 8 0x588eb350759ab3433466cd66e4248ecce32a53f49a8b12e50a3f4971facf20e41cfb3ce2aaf6688aabc8cccc47602335f72715efd2368c857d2d1b9acdd4a81))
(br 126
(k 5 9 0x20ac14551b0b126aa5939166991526aa0a0aa53f882b050726b1557d8c578c125d6271)
(k 6 10 0xaf46860abe326993793c142bdf680857cde0b1504bcd52758911414990718296288bcd6b2d0af9388aabc57c6df6295fe83b34414ff9391533c529cc7f8d9a6ed)))))))
(br 105
(br 99
(br 137
(k 6 9 0xcf19e9d02da34cf549823043eb3d3b05212454755b87d4251a33c2dc5532ad152132ad9884055ea12a4849323eab62a2a59ed5)
(k 6 10 0xb91aaf340c2649ac75fa28a48ab4af76c6c1daa9080c9d3b6aab4f6236474d53b676ad8487d10967ab5731f16e11b3120ac112586837a760acf5c8308fa21e5b96c934cc555f2b))
(br 129
(br 92
(k 4 6 0xd5222529aa2960a7d262b5)
(br 96
(k 5 8 0x2128d41446c4fc56122dcab89bb48ca564dc872ae623b50784827e4aed4164e3b626a5)
(k 6 8 0x12b22a83c24769aa13a56a2c4e9ecfb1324e45a0e24a76c9e5620a7b2ac8b89a941ee7b3e83989f43c55078490713ea121e4fcc427e6e89c454ab5)))
(br 134
(k 6 10 0x889016aa0a7d15e89a2aed1da4edab0909cc2e0a84882a3b013c44ec946ac259e4260eb90d521257bb62a4260eb5)
(br 149
(br 92
(k 6 11 0x24ad502762692ccd2743eba25ccf3065b05097304a582bf41f54a42d07445aa09d4b99e5054a6f19e3c54a7d8296aa9)
(k 6 9 0x3dd16a50af8a9da82883c75052bdaa11179c750520a48a22ed52aa4414ed488fd4144edfa1bc85bb48b82a7d4ac1115579054448aa2224e49e4ac182a7d4ab5))
(k 5 7 0x4145c8f352ad48488b529da3b437a963e21715304609cc42d058fa956a9f)))))
(br 85
(br 94
(br 96
(br 129
(k 4 6 0x135495131daff15a9592b5b9fa22e32a5)
(k 6 9 0xa31fe57cac7ea133726629441abea626e80bfcaf2024e51d8ba3ea551c2c3f54a57bec3dc1d4b59ca8d0e3dcb72664e5464d525475ef0b032ce5165a9fd4a272a33ec9a909829015aa355f13))
(br 82
(br 152
(k 6 8 0x22622c79c26174b1fa4761621717519370d30b45ccc95c3c33946458fe5a9172d4fb54c6c848998ff3742d162a56b03)
(br 128
(k 5 8 0x16f094ba1e1fb2b5794c4483fa266a40e4ab51358ba4a8ea268b)
(k 6 9 0x1093f451c2c84c4c7ea12fb24b0310951a1e272a321e33aa6363cd131fe899133ccfe7bcdc46e0a272838c8fba0c2d1681099c151d898972bc54a168b2d656f1)))
(k 6 10 0x54a1c459095aabc8b84ad151d334b99583363e8bbec57c2c9aa5a959019987f2a48d2d89aa3af74261713ada5c42d167d8a310b5ac0d0e3ec21695216854b94d721167910422f032f9c59b31)))
(br 96
(br 129
(k 6 8 0x29427c8182a34ad1fe295167dbf49894f5c91b456127f9f63fc528ea5aae6562042cadc2d57248cd626ed)
(k 6 12 0x234b53dc51c6d2b0752bdda07576c2cfd5288dcd428d72ed4f9132e410b9cc153546829ea329c2e3aa514afd1f62920caa52e6733b424a7c761689bb50317))
(br 103
(k 5 7 0x2b456c4c10599c4d2e45c7daa41db0d899fe362172b10d858ed54c4deeb9)
(br 102
(br 82
(k 5 8 0x8ea2a811db1154cac2a4fe3cd025ac5c5488aa333723288cad162a56b03)
(br 138
(k 5 6 0xfd22e2be56f32224455e4acaf54a2efb15244d161c42352a54c456b03)
(k 6 8 0x1ee87cac5a8a7c4553030fd4d47dc5e36878234759aad6065f2562232b45df6254a90fe468b55496c4ae22768b59a9c62697)))
(k 5 7 0xaf3dc89c3444d4b031177d885a5438aa65642c9f11d7baa6620f788aa492c0d4ab9)))))
(br 99
(br 125
(br 81
(k 6 9 0x469fa76ac4a91358995ead1aa3c92753d1f84a5c19b35469da11b35226a96aa242b5624151a125a39279dc24af5e81f5025ec9ddac1)
(br 65
(br 86
(k 6 9 0xd52329395d4d63e7b17a2f6262f64e9722228a9ac459a26e8ccd61219b3589b3c2c4bd7e9dac1226488993559a578912a4889b50f15)
(k 6 11 0x2e5da6697b3522aa922efd49c0c193c1457c55624c466c5552651624c482b0482b3d7211b1557857c5454c459b2b051cfb1326a254911f68f09588469aa5ec4c5eb35523055f19))
(k 6 10 0x115054a6acd888a98aa333315a5e9114d59a2e454b368f1b09ac26622a4ad8ac9c2b5159d8e626aad8983f532ad66858c555e8b)))
(br 121
(br 149
(k 6 9 0x8e97266a5c2659a6a8cd38cc449a02152cd88854a448d83ea764eb982b3c5887d5495a0931ecfa8d24e5491ad52b55e125a58b72a48da7c459b15)
(br 137
(k 6 9 0x84b3c33d3566a4c41884d3c97212cf5192c8a99e10c97224848facf51854963151528933d265b16e16f5d4d64a4ec93d245e95b3584a2e6b1625e96e8b)
(k 5 7 0x1091095e893c25aa26b090a92dd331166cc4236b98290557456cd612cf)))
(br 129
(k 5 7 0xfd2a4ad22426abd41612c112e46d098a915414bd60c4c2e4a9668cd4262a3f424e9d95bb58293)
(k 6 9 0x2828ba6a8ebf44759e60c14309053e8cd76856c56131f2022e47d82a12355121356ac041f5622767d54c162a1eebd17a46c15821aa912327d11d27522464fb050fb0117a56c259f13))))
(br 103
(br 81
(br 94
(k 6 8 0x10541c93c24526124951726a8bc266e42476a2ecd83c6c849091f48ec5c8ca0ea7a2d4b0b1ee378cd848752b5da1498d98c404b685d4cfa4743dcfb391273ec062f13)
(k 6 9 0x83c5d0d0918b9522951642482a6aa54fc2cf321a1f553130ad116a585884a3a455354151d52c2c4ac4e2ec1))
(k 6 10 0x24c7ec5d4a13ef72128b5888bbdc2549f20aa98d9177ba4d7213346e6280a1266a2d7afb1162369f25c2a60a66842d2782ccd2e7bcad7249cf72267d8fb44d2795a5c4d4e64259a4651b52a2d7af3))
(br 91
(br 129
(br 69
(k 6 10 0x495190a592a324651166cc4464ad84821ced9b151199d8a52f4ed416127fb044cd2f8493b4cd9b07145162d59d83f9ef3b6687d222a54c4c17fcac999153f8bd132cd388495da82b053b13)
(k 5 8 0x11595b3430616839051074e95b4b8980faed60bfc0b2ed60ae45a932768798ab365693))
(k 5 7 0x1052a47bc348a852ccc8ac9e2243c83abc25e4e57cac4760e4ccf795a2d7af3))
(br 94
(br 121
(k 5 8 0x1018ea172b04760285cacf75b2324145151719b0a0223a82a172b78a949687b22e3a8ca1707)
(k 6 10 0x45c1a5164051d8bc2d1308b859394740c6b522e6b0108b9a9daad89b048d8ed0ed1f673530ed9ca3b17065408d28b85c1c46513568c1183015188ba570b1018ba572715a8c9199591983ccd06fb))
(br 96
(k 6 10 0x8d20aa50ad3f6523ee0a930fa3f5054a907041a3483a95024ac2c4a917135184e4f741946811ee205463f516a512d455054aa4df717)
(k 6 8 0x23b0b1e70714a838a58991521c52915445332b040a9546455392b527177d88a93549e2222a52c45532b0a9223151e2a54988aa0e990fea545c5de6cd)))))))))
(br 92
(br 131
(br 93
(br 134
(k 6 9 0x85c4469ac4699d481a16485a6d50794b4d3277516ac249492d445294152ac313e24e5212f3ba4c8727688a7e0a097a534f3ba4ca1aa29f6aad420e462d65621c425425a9c68644491d45524e616ed)
(br 129
(k 6 11 0x25242443c455a6687d13e54ad67ad504bd2b50ec6439fca98886a9fe52ed12352898a8b23768c33b652fd)
(br 144
(k 4 5 0x754a51d11d4fb349685ad0d3e2d552d5)
(br 149
(k 6 9 0xed1a72d25a286525160afd1f65a9da2d4e285882bb5fa9f1aa0fa0fe9342cf47d96a24d2b2d82a3a1453a9424456a9320a5aa7c8ea5a82a0ddaa9)
(k 5 9 0xd53b414a43cccc39e89ca7b1b7689f21e5663e8796c14769871d)))))
(br 105
(br 61
(k 5 9 0xd523e8d93396c14a09871d1523ce3a14196a7a8eaa5ab211aa8296a46d8684c347e9ab03)
(br 133
(k 5 6 0x13954c14a08d52962f1d11d8bbf441672414d58b96b0d)
(br 141
(k 6 8 0x10d4aa0a6a8e6af10d5893f52a8c3548525282a56564a54145c54c74764343aa1e3b1aa82a3a61cacee93)
(k 6 8 0x2d526215053552e7712e57a0412f05969057e94586a54102955784ac142560b3320a6a94b1712a8291d4154ac34b93d27b0520a8bcb4fd43454c75263b))))
(br 97
(br 141
(k 6 8 0x20aa921a829da910819dc9546903255fa0cf052061be56ed47552931fa2448690d829da7547552a3)
(k 6 12 0x79cfc8f96e56d1f548b5388bd90823f2d54c14bd16e41552ed3f6672b1527ebec7da8c2f89f90dafbb4fd10d49911434fd4b97e5644449bf5f703))
(br 81
(k 5 7 0x27c951f63edfa2761db4566a0e16bd1033d866c850d26676af616b7)
(k 6 8 0x76a0b1b7da4c12976a12d58191d17b0579adc8b882a3b2b1339591d85a0c35505549214757a7b7987e8bda29172f60a831177e91782a4df6af)))))
(br 125
(br 86
(br 126
(k 6 7 0x18eb122e40cc798bb4246a32ae62bd06088367bdc5dc8d2b292065e8a3638792353e4e48bd3d230da9f2990b18e31d9f172724fc7c47d8e2ecc767c8d0735)
(br 118
(k 4 6 0x25ccf12ebd11ac72364aa066387b33d5311)
(br 150
(k 5 7 0x19f1119f17088b3daa9f26ac70bb126cf88aa457899a35562467b25d46bd)
(k 6 8 0x40cc707f2a5762a59ed52062acc726693a8caf5e90314f81aeccf12e2367967b36222ec9f31c579235195649d0646af61335))))
(br 149
(br 65
(k 6 9 0x2a5033dd2d12e24a9f6395ebd0bd908ab2bccf88b344fc67ccc98c0e22ed0a95d8a9639439f91f15e63bfe668182f942970ed5da9431ddac193c1427eaf859278b8c72ee3efd)
(br 41
(br 87
(k 4 8 0x1272d4a91b0520afd0cf88b34bd)
(k 6 9 0x7b8cd8da4cc72363b5051278bbf52ec31522c4cf4a882a554a33c5299ea94990b4b9051aa82cb449e0aed3f53ebb0c15d83a902ed334f71524faed9e222678bd7fcccf72423b4fd85cfd2eab))
(br 47
(br 85
(k 6 8 0xa9969fabb0bd578952f4673cd2f330ed3f48d4f88d262fd4a8cd3b4fd54c6ca39764852e2222ccfcff03)
(br 93
(k 5 8 0x2c5222c52a529fc31a5c818e63b4fd1aa7e9db4331a7c484ce414548c14c6beed33498bf63693)
(k 6 8 0x17aaf04692b0560866c6c8bbdc66abc579ee334ed8daa59e930fd3b55281905242bd0ceed3f52ec3)))
(k 5 8 0x24cc730c5292e20b2d20aed3f53ebb1763fcbd4b8cd294fe46cbb183034faac33526af))))
(br 167
(br 41
(br 99
(k 4 7 0x12712d41552bd33488bb491a2efd)
(k 6 12 0x7baaca319a1fb013ce2e951276199e5d91157a422ed05266619466795e5dc467e4147baac4bb3c67a0aaf8baa4266ab4b89aa34f357891a2e9fc0546bd19e26b1748527579769f))
(br 50
(k 6 11 0xab24c35a8c12ec32acaf28e2e9519e4155e33cab30cbb2faa425d8625d5622e1ae7f0151af45d849c5d23242ab2ecbf031424b9763d8bd222ed3f546c7)
(k 6 9 0x5193e49db4548cf9a97a2f6435515e1dac71da9f2f4e21e6bd859032f421546c77e9ac639035592140d76085272a57ea5d8627d2140c79c5d265f)))
(br 50
(br 176
(br 99
(k 5 7 0x4044052f3517a51622cd0bd938af25d1b0508d88bb4678834689d768cf8289ac057afd)
(k 6 8 0xd53b433e6a52bf49185f4b9830319a4b4cf6a88d91b67a34a57eaa455841b3d5e2bca5518af33c33e6a84a0af309399caf9a8ff22693cd52396c052ebd))
(br 35
(k 5 7 0x3b4bd0a93faac54aec2f546c711b559265db3c4d52567982af)
(k 6 9 0x1532f457c5c305464bb1c484c7608c7918bb67892c251117b219fd9c8197a4c4cf638ab28c9540c5195ebd0cf4392e578fd51b1efe146799769515651af451b1e3e6b)))
(k 6 11 0x4992ecf25e12e5f1fac32ee7e5784694afd354ed67aa42360a13f96c45176a91b45dda26a8d295fa9f15e51890bcc4fe6a96c052e1f48d4faf482851952757699a0ea9f25d7ac7)))))
(br 137
(br 59
(br 85
(br 103
(k 6 7 0xd33b4cd12e699253b5ee95052c75ee2371d4b60a76aa4849da7b89ca6a8d21e956988530d093b6370d)
(k 6 9 0x5ea8cd33fd0f1fe878bd3b45ea1476a54969dab598a5c99a367b9314b91d23aed7f8a9878b5206495ee8db0cfea51da046926752b66a87bb606c1))
(br 81
(k 6 10 0x69a5ca523a829dac1096a1297152a5305865b25a5b9a6246bd4363e21b4b10560c0dfe7b17a4754a414ed475831b21a5e94a2b491c35a70b)
(br 97
(k 6 9 0x8727bb582414ed67a845ea4620b1b1da9367aa4278a9338fe5ba9417acf79905254b5284f6304d321b5116a710cf86c865697)
(k 5 8 0x11d4d59acf49b1c2a4415dac149adc6a891568c14e833d2b0d09d67c152ed3))))
(br 65
(br 86
(k 5 7 0xed6790d69a543556e69aa41fd4657af4798c133e763ce56c7)
(br 149
(k 5 8 0x40c6198eff0a5699570f24e878f37b905698d33cd8ecf04a99aab09582b4cf367982af)
(k 6 10 0x1335e98eff12a5e98ecf1522bca334e2e186972bc1ee4ea35e93524acd4158e2ae062bc25ccf80cb496b544b99ecd0c133d8e81c1481bb6c265)))
(br 86
(k 5 7 0xcf55857b5467c35a69507f0fe5ba5d5625d46bd146c7)
(br 149
(k 5 7 0xa5274af04ac345bc15a69719e15ec119acf63a4c3b52e294bd3f8bd3055e0ed7ba559eab)
(br 167
(k 5 8 0xd512e67c3416ea525d46bd19e4b95e25d4633c9aa5da7171a64bc0c2f5466988d6089334d9ec7)
(k 6 8 0x76c5c33e0279af45e99ac71e633c829e6958b84baac5283eadd2ea35e8334ed989fe060d382a5cc10cd49b3d8e65))))))
(br 143
(br 59
(br 93
(br 134
(k 5 8 0x5a986ab1495651161c142564a848fd6196a6ac8c6a942414d54b869d3c82b0d2acf)
(k 6 10 0x23a79c3c4859a9a852aa63a4864b0b4241531d5288ea7dab01092986c794a3a4cc6f12ac39a861cd54afd05a8a4bf5872b5289f186a931d9e31c9f0de3e986254a55aaa67f05))
(br 85
(br 152
(k 5 9 0x51c5c668975e8976a90b34cfd4d52a610a346e16ed26a54a1669ad47e8ed3f52a46d7ac3)
(k 6 8 0x61ccc5a9871b0d38bb04878ed212769ccc38d861a3461a55a6cf052c2d4612e61798612d5a60a58ec148ebf482bcd873f))
(br 97
(k 6 11 0x20a9731c5285a94a82d0c215052963a436027b4b8529ac3b505489052f6027b51d2c548f34c43aa94c151c6c8294a3f42ec150117a7e93f2860a7992c5a905434fd509ed2f2b)
(k 6 8 0x43c972dc8d93f29616a31fa4350a4352a152f3828849ecf36a841523869ec4bac5460f660a7486c950524654b556ed3))))
(br 65
(br 86
(k 5 6 0x27d46ab0bd99a2ef3212518b75488ea12b763b4c5498ebb)
(br 149
(k 6 9 0x20ab71623cd4a354a55bb4cab1aa5292a1fed5334fd0fd4ac1666bb0bd7f84baf6020e2972ddfa18e4bd8d3f34e1a12f2d18e12a5e9752f3309ed8d4a678a2a5a9560c9c4a9111435986cfe0ac3)
(k 6 10 0x9728c34e2e950ab8b8fd61aa455986bd176c71464b86998655c5d2a26afd25ad5548a31e699aac4bb0d7a1fa82aed8f611a66185ebcd5610552aa5773d)))
(br 86
(k 5 6 0xf779aac5a93363aec4f97a46d8ea32127e8cf25e1a2dd8ed3)
(br 50
(k 5 9 0xa309769986799095d8bb12eab95a540fea51e697558ab28d86bd13513b0569860a8d86c7)
(k 6 10 0x79af4918b5415e69f0435054aa5da620a9727d76294b7618bd08d79a7c61c34678d34ba55572b0c32ed42518a35289712ea35e8c328d8e1236a94a5aaec85a8c37a2e5abcd3e41)))))
(br 149
(br 65
(br 97
(k 5 7 0xfd13334e0a86cfc18e69c5e0a86b3c4b9050f763638ed4149fc3576ff)
(br 93
(k 6 9 0xd5054a94fb05082abccf858d53f49ec161e2942aa167e9525f7fccc499423053f2bc86a0a85b3d2a52c9424f0315682c2e7e678549424fd2d4acec5298267c9e1e4c52325c54a95feed)
(br 105
(k 5 7 0x86a2ecf0b12967e67a5c1b497568a925daa52adc929aa1f5174b82758e4ac14414f18bc359eaf)
(br 85
(k 5 7 0x10f2bcc133c57a1e7b8c181c946099f170c18790b2953130606ed)
(k 6 10 0x30441582af1821db311dac163c0c40d7a24a9f668973060a3344f8a2ab56e88c749fc158e24ec720b336785e9ab1d19a928bd3563b0b19b110bd4964e17b1d99c155ef3)))))
(br 97
(br 75
(k 6 8 0x1011a7114349698269c148ba3afd2225ea3a254b58690d45c8bd9ca182d8c8290a4150d5a9c42027fa963a2d61b21)
(k 6 9 0xa50a94151a52adc4456a3b47fc15822ec7f9fb1b0ea82c0d4a07691aa98dc159e93040cceff0ce69cfc46d4a609fc46e0a34e1acf468a51773f33d2aab))
(br 93
(br 130
(k 5 6 0x46d2f33c85cfc2a5aa52c742850f4b84aa7d822169f21e60a4d4b27)
(k 6 10 0x3a9630d23b0b2225696a4754a19f0b34dab0119a6a8cd13ed53e84993f1112ed527aa55ac0c2ac9f8e9235894afd2628789fd1531028526752ace34f0ea24b1b446bf278187904b92a5355cfe16ed))
(br 85
(k 6 9 0x1828517a9719e9519e60c944a9aa21e534b90f1fd4a4158211d335e31b1aa82b4d9f1721e7b8979f849aa47f1cc60952ff8d93f4c4c181bb481876c0c819ee624b90352876c0d82b5)
(k 6 9 0x9720ac7206608769e6c163863a370567a4c828d52a482a7486ab59e17c6d20ac15b90d22efd13f53d1a5899f0528242ccf8bb552ed3)))))
(br 133
(k 6 8 0xf72dccf22eaf19ed30bd17afd99867af612769358bd8416f3f548a32bd7a2131d0edaaa6b274f933424ed818d32be2ead)
(k 5 9 0xf731cd322ef31824144f89aab58f0924b03799a73b0f7798ad21276a9476b0606ab)))))))
(br 86
(br 125
(br 99
(br 102
(k 6 9 0x45444d561233541b3c48dfa15345456229926a4b4a9097438f620d9f358889520ccf09aa0d9eab0a10a1ada266a878c919106a9087448834888750cd62ad5)
(br 87
(k 5 8 0x11a93b0501203351069abf42554611267c6506ed0839aa2228c9da0ddb15)
(br 127
(k 6 8 0xc14049192e98a024050f35111464f6445194b9112629fa1c9196846a8c20ebe9da444ce221075b8492780a1e6ad50912369520e32ed)
(br 137
(k 5 6 0x67a1c67cd4369354493567b5451916489234a50e22c46a9e67a1e6b15)
(k 6 10 0x80b54255464651541bb45045897b237ea2a48d1924f2d24e8cc55aa13b3fb5441b3c1fcf649d03202bb44891a673f53d2e2cf3f4dc46d3e2a11a8367a1e6b09)))))
(br 93
(k 6 9 0x85a4ea515633c96c45aacd0cd3fbfc24d32af0ed7f911245aaa92361fd5612a12a80a1e6b0903fc452acd6ac0c609fa80852aad35044cd50ed58495e4d443a542c63284a0c96c05febd)
(br 103
(k 5 7 0x4ba94cd2a484a7c3552ebd0a92552626a952f506af)
(k 6 9 0x10313525622cd11f44d2e08799a5dfe25cff52af45288aa94ed8b84aa648d9454d52aa56688c92d4d62679a2c8394a1fe8d60a8c4d45d32a0d7aaf))))
(br 137
(br 99
(br 85
(k 6 10 0x1114d6120fed54541fe6ac133d0626a40dab171153fa643fa2cbe9122a4b99ecd26a22d094693522cfe87)
(br 69
(k 6 8 0x3fd625ec648d0bd355158c87ba2a8d9a9454556ef3162455232ddaa234b12644dcc2d521a6abc522d3)
(k 5 7 0x679ad2b15e5b1064b8469331533d5ed323e7f86aa6b09678ee19e7fac4bd06f488ff3ea34d6a3)))
(br 105
(k 5 6 0xc133c6793a972ac46abc4e8af6a9150eeed81841aa47716248a2e1ab7)
(br 85
(k 6 9 0x304cd4346099a8b2544b83de6a96c043fe5a9a9db3108b9a9dac1438971fe8b1fc3f83c9fd171d3b54abd)
(br 91
(k 5 10 0x7fc7496c44d522b0d22a425156a84ca2252a2b372743bb5517030af29516bd)
(k 6 10 0x8a9129308ba1b0b4c91752a2ca912ac1116418809e3071da20e6ac151af420d5e498a9086a6b093b4939ef1735876c353341af546cf)))))
(br 131
(br 93
(br 134
(k 6 9 0xcd2bc87206498872f51648c9340d325a8ff7697c769fe2659a2c6129523a3fdda1453e92243c8e1283)
(br 129
(k 5 6 0x10e3f8bf1b099095a2c459af12324551912b116688acbe12d5)
(br 94
(k 6 9 0x3fcaf20c6a9ff6325a76a1c8ec2c3c45bc268a6a86aa5c950ca6aa655e48d1b3c54a3f4ed4250f4911d579331da99a0dff2b)
(k 6 8 0x1facd132af1daff0f13559a578a2bf5ff0b091a663a769e24444cc7495bb5fe1dc8321c41abdaaa9))))
(k 6 8 0x182af0d51aaa52224cdaacd45c0c20645b356e1ec6aa2c78af47897a1e2bd6aa0d5ef319a12b1b0ed309e30b5e91546c8dc3442636bd67a8c5b8d540c33d630d8488b22a955295ed3))
(br 65
(br 149
(br 87
(k 6 8 0x5290b12a54bfdaa434d53c4ff5eaec3550d5b99e63a2ed322a4e8bd78866c2d156a86ac751519e8ac458ef3)
(br 127
(k 6 10 0x10331c2957a63aac8ea2217a54c75119994122c5b93276c8c8e8b78891d4464e122ed8ccfc8ca224a97aa522880af45493551499dd57a59d5345cc4a2ac7232aa1525eadcc21335588cfe16bb)
(br 102
(k 5 6 0x40c27e22f31158184f99f1179b1c87895858a518e997e87d22c63a6606bb)
(k 6 8 0x21a47cf76aadc86aec133015d8b769888cfccf79b1c4356e2657613276aecf363c9c1fa8eaede2206b721681aedaa07f6090f5da2c42d7681a1e3faf556a5))))
(br 143
(k 6 9 0x33c84a4ebd51c2c5b99a5ebcc22b3b63886adc1ab099db1d22084cedaa9f52b4c3fdaa1e2a542491891a5b5399bfd7a0bd3564709868ff0878092d7fccc7f88791c258ebb)
(br 133
(k 6 10 0x4fb047f8ff1fd4abd34c3fd162944f9419fb344edab09116849aaff8190d4fc9f69adc4553f6698226ac15eabc45d3e212a32bd7acf)
(k 6 10 0x9f6099f179db4c156c717aa58e8cd88893af467a7643a4e0eb1d3542acfe67cd59ac784bcc09a9aa8ac253ec726252a2ab79d8bd17a5288bcd58213ec12de2b0922acd3fd5703))))
(br 143
(br 53
(k 6 9 0x17a4a8ff63a8c294cd3fd4618f091825e9093b58eff8d8cd79aac3fc7ea02a5202875e880ccc2f60309638a521a7eb344cbfc529238693363c2421b09319e6874aaec1568ba952a404ed4258ed3)
(k 6 9 0xa310d216d5808a30f66aadd22d30c7305fe25ccf66876821672a325ca6bd52aac638fd1230d426922d5094a91d2f443612d529602bb))
(br 127
(k 4 6 0x889aa8b81adc60847666bd528972959aab)
(k 6 9 0x991aaf345b1c475a66aadc40d016a9dabb0d55b878af4769fa8eb05561db0b3f478956769ab031aa8ec0576a51e619f370d24b94a67a547984ccc6065f5590b3f4889aa52c0d76cd)))))))
(br 80
(br 125
(br 99
(br 102
(k 6 8 0x177252565dbf4558ab958ab33d0642495a9f15798ab212cf5d8a311941abc20d9eab46cd48a8a385f33c7f9ac5556d5)
(br 126
(k 5 8 0x224c1147151053e85d92b2920a949f69e0eb290eb3523e5dc168ac3095a08c1828972366b09)
(k 6 12 0x19ea922a67abb193e86191657a12b6c542465224672c112b23684cd53961b3d1a25cc122684b3d3b050891223ec54cf899fed5)))
(br 93
(br 102
(k 5 7 0x3399ea50cf55bb48aa641fd4a254a794f4aa066a2acff46c8d9197fa2ddb21063408814c95703)
(br 118
(k 6 8 0x4844f882a7d5e27d1b52c9c9fa36908710e26f14f7e97e060afa2a04ab20e2f8953bc6d52c32569aa524d495c9e320da7d17c264fb2309fa2b0485a9642ff)
(k 6 8 0xacc2c46e7b3526a7f9864943fd3f3552ad430cff206a59e849e0654d8c93a130b3ec145782fc0c4b93557a5586848a2a829511b4fcd427c7fb1c0d4afd)))
(br 97
(br 84
(k 6 8 0x45479c848aa428166cd428e364fc51c6e3e20f1b49855abc2aeb20f637a355f1b67c1446433c568e25c6799e56ed)
(k 6 10 0x3dd0e5192e5794afd1399a857cd5e6cd20a2966a3f602455e613566bce421fa970d667abe569501da9ad1c3dbdce33f3b83a90efd0eaed10e76ca505378769fa971265599c7ec04bf03))
(k 6 10 0x105122ed07f45a9413e4ac151a23479c2cfd1e6515069508d3f4e69f5289f76abc4d52b0a5204ab9a8ab95a0c92a2a56ca513f53e2aab9abcd5ecd08b2ad4a0d545a9562414ed13579b355ecf))))
(br 131
(br 93
(br 134
(k 6 10 0x11b4aab2c34242bd2a6696a58c831c481a2a9fa429561ca44cc745a987050a19528c97c8187f84a0ec615191c2484a36c338a16ed)
(k 6 12 0x619feed0a53fca9828a51294152ac31294abfdfa0fd4cca59a19f15187293fdda2a47ea05293fd1b8ecac7e99a2371505f61ca5db0308d9de3a0fe994759b21))
(br 97
(br 69
(k 6 9 0x7e92b76ccc37848c6dfe930a98d9a6cf23a162930a98db3cce7997c66905474fd40c8ec84ce23476a3aa5489ac2b905334829fefd152ed9993334d9e83)
(k 6 9 0x2bd0d20a8ea42868ed506067b04993d6e24da63f44754ad316e27f0510d9fbb5527b4b8fd20aa921a7ea555f2b0ed0ed48c151d54857a452a24caf2f8338b544c95519ecef1b))
(k 6 10 0xf3045d1b292428ab5494885a2dab1d79b34518a3588812548a8d547642f357b3c81876c0daab715286915898fd4361221254ade3ad3)))
(br 137
(br 99
(br 102
(k 4 5 0x8d3548a8f367abc8c9099a91d0ce41cd59eab)
(br 106
(k 6 9 0xb72ac45c8c43d018688b488d32dcfa24e8c957050fb0111641bcd5f151461ad5e2328320a80a4556cf)
(k 6 10 0x33d1a4c90f20d6233c3ac7467ac53b0d030c938c9f41165f32a328d8a85ba748ba1211548cd5162575d26f1d091a7cd53961a358203ea34d6a32568d91b1466b46b0c2450930d1a425194eaad9f05)))
(br 97
(br 134
(k 6 7 0x25643ab697212425464591f69c8c81a364d5162025f698834055f1508357a361da7520dee3b5a6cf)
(br 118
(k 6 7 0x46e3af71561eeab418cf3fe3b210cf8d93346dff2b1562acee1297f9dd2217c9abfc25c672fc565703)
(k 6 9 0xf120211a5f81c5422e6e788fa236a922a8b05f3fd828ac0d1b050af46d522bc78a428b52c74485fe47445957177b86745606cd)))
(k 6 10 0x2bc22aab11555a0c8eab68abcd5ecd0a557826b054681de431d5290f4adda8b55b042550679905608d32ad171470d58b3c769aa2bc6a96a768eed386834cbf1503e9dddac10ed55a9606b7)))
(br 143
(br 97
(br 59
(k 6 10 0x80880c8491c34f74b18e0c79fc149f9a70d1a638bf52f2b0ed244f3305471b18211b82b1d9e34cc71daa39faac25323295fa27ea931c8dc360abb)
(k 6 8 0x3dcd32ec4fe4667a2ea310e951463350ec71ee2a50d12a86cad2e1fa86cada62a44ac35762acbb21a1c49a96f637e9274fcb782cad8e83))
(br 93
(k 6 10 0x42482899932fd7f90584a54b526a829fa14cf13cc73202829fe799fa909ad3ea51e6559356789531c84a17410f18698f1d4c9092569919e79a7d4acd)
(k 6 8 0x23a66a5cb70a95b98ea3086b54ed5b8b12dcb516a5bbb612304b712b5ba7d4ad316e23469bb58223a82a2b096399aab)))
(br 149
(br 65
(br 97
(k 6 10 0x4748bbf414aaf8b93f11acf63c149f99e57c342a44a6c6957e93f7682366a3a90aa92c62659ac78e93f8285dcfe1aff)
(br 102
(k 5 9 0xab0f6458455254094a6ac2de6af2168e8cf9a8fd40cff1fe7eb1d321e3033fd4a42d033fddabb)
(k 6 9 0x16e5dc145dbb45d85bb558f1d1a62ad8227d6e0cfa2a0476a3aab21e7ea3af15da946088e9faa55d86ac048bbf5a60c793c148ab544e94a6ac75e6af04c92afd23a7ea9416f3f3e92152bb576ff)))
(br 97
(br 103
(k 4 6 0x7898ef39991d176a2bb63705)
(br 127
(k 5 8 0x2944abb449c146392e7519a768c78ea0a1db039b860a4ce26721b01)
(k 6 9 0x798cf0352881c14fd609031295dbf6474f11b7ea1a91cbc4659a7682adda94a3a717e9293b61a22c2de06638a98dccc4aaee0b3f)))
(k 6 10 0x6a9da34e3ab71dabb1565b885bb440a370513f494f185a031d5da9463956ff09aa16cf1fa81a948593f81bb576cd)))
(k 6 9 0xf319ed3052adde623a84b1da620a79b1d866b1e631cc1698ff19f233cd868b20a7b9fe7983b612c133606ab08ba1a44abd9e294818af54b556e14a8b11a7691952a7c57a55830b))))))
(br 131
(br 93
(br 134
(k 6 12 0xed0b53ea5a7ebfc519164c88592d51687112f56acd2564ae366991f1daa92361c65a9fac4ee24688d154f2374316a69cbc76a233f43891ab2d34b894a224b54582cad5ec30b1918b1978d52c67709)
(br 144
(k 5 7 0x30cff4ccb45495e84b54212af4665abd0fb85a5a16b0b9482656b451433fcb62208357cb5aacd)
(br 129
(k 5 7 0x11507f8889f8ca2acd11b84a2a94bb446e2a768c3a0a52fd)
(br 149
(k 6 9 0xfd3b442e8a34d3b969457eabc20b1b969da4a54525caf7eb0c20a7695e354ed41aa65a1624f92e617ebfc4551138945456164a5facd)
(k 6 8 0x28b090c3969c4a2c2c38894906af2e93efd20a3fc4188757b565a76898a530b20a3565a14a5191c9fa2c657b3f)))))
(br 97
(br 87
(k 5 9 0x17a7ec066679a2c489e6fb46c454acaa65a544d320aa98692925b1166882a53453fdfb2b)
(br 75
(k 6 7 0xa52d469aa44a4ff99a2c2d6527fa06fb252334bd3f68a10554cfc20b4558b4e1a0b1389527eccdff2b)
(br 81
(k 5 6 0xf30918dc7c48a02ff33c7d90d48a02505054a5e66f)
(k 6 9 0x549d48710f03095c14de20aa967886aa4b543b4c3348d3f45ea0a6f5296f21c868d33f6566f5885f21a76926999dd52464fd22ad346c8a9fa86ac482a668d88d2faa59e8b))))
(br 87
(br 105
(k 3 4 0x8a92b82a1ab5)
(k 6 9 0x4149097a304bd334918d89f4048a99a267455ea0e16a31fa6692210b5ea7d464ad261fa5160ac112ebd24288b3506fb115415826a90b46490d14419172d5e9333ec51622a92521f74590c2d9af3))
(k 5 7 0x14a2944193e79b357aa30b111a829faa56096ad3))))
(br 125
(br 93
(br 140
(br 102
(k 5 10 0x1c57aaf0769ab4f988a32863549fa5a99bb4e34f4b838bb511075a7cd59eab122a5)
(br 94
(k 6 9 0xc10cf4192e5185f25d3f55b0c448634b982ff1fa2a84fc6c2f99e4fd14ff60a9440962388a0d14ff12b54ce641a0582af)
(k 6 11 0x7f93f18e4fdff5d3ec1427eff96b5409733d236195f2958857983274260a5154152bf463a7e162a5988d531e4e09f9f97c96a5c90a95feed)))
(br 149
(br 102
(k 6 9 0xd546cbe7f99e3fa9490a368a8cf88abc67892a5b110cf88a2b353891f7e88aa7e6715e9fd0e16ab)
(br 127
(k 4 5 0x41482af45ea0b2d0fa52a0a0bf3129636ed)
(k 6 9 0xb1354768ab46dfa2f4d546e4ea5096c144154afd0c120e16bda2abc8aa0a2aca28a963c165a4157a4a454b1dda14a5530482a52af7e89311f828a57e8654c447769fc47e0a5e9da294ab7e9de36c3)))
(br 68
(k 6 8 0x3541fea9829096acb46a9fe13f091319abfcc62bcff1ff3138af4528bd31e12fd1324854a1c4fd5e9aacd)
(br 59
(br 102
(k 5 8 0x88d3c6d08190881133a7a3eab88a5c88b3c88a42a5)
(k 6 8 0xb127e60c1496b5482bb47691b7e8fd414d51fa82c6e4ea517a8189fbb62247e0a2f46795f98bb455bf636c31fa5e87e93ebd608bd0815ebf54b09))
(br 50
(k 6 10 0x59c3392e438ff1f0a53f9271e73f5799e4717a96a42304bd336120cf202a59aaf4cd0be52bb61633485bb62a212948afa9af50331dfb4f)
(k 5 7 0x4b4fd42493a530b26a2a65b111292ae6a3f52763c545e9da2ad9a3b43b52e67b34e23b55321))))))
(br 97
(br 149
(k 6 9 0x11b40c14a758d9fc1158f9ec47ce65497c7691b66b3d8eab18247e5a3341d65aed3f4e2334ed90a5c829258a849829aa59f059686b33d7a58d1b455fa464a0c849f99f114559aaf)
(br 140
(k 5 8 0x10313f4b9ee57867d0d8e8315625d625295f1ee835491757a445798e19ec72bd7af3)
(br 68
(k 6 9 0x11513f49d5e3b50554a0c15f2d8299a25aa976a4426a57a362a1ff2782a5a31c972bd7b0102be22b5968af5e857c6ca08a0a42af9ab1d9af3)
(br 59
(k 6 8 0x40d1b17b0913f21327aaa0c828fd588fd528fd3b467c15529125a9a8c714a60c9e0a2127ba5ca35e8c72adfb0123633d8e23e9aa8c975e88dc850919e9fc459af3)
(br 50
(k 6 7 0x425150537e91166a4449457cd57a1fcaf26b1f7ec043f95e49d8ef30c78a8ed3345495efd4884158f2d18f1579863cb457a0a25d3196af4578af63bf6034f)
(k 5 7 0x202970bd80bdc15717809e6af1da828cd96860abe4e222ed19f0554857c05fac7))))))
(br 99
(br 87
(k 6 8 0x14d62831e6418833ccbf1511a58820cfe8d8291922c8ca0d7ac1088b35e614d56334514cda19e71941b3c2059a202ab3cc835e8a30d266a0c8ca45da89)
(br 85
(k 6 10 0x4569e5f33c13a4bc64894fc244b8979aa0a2368ca45daff1fe0a71f0a6ff4b8889fe8fcac4450648873a3c6414399cc62224632444f38ad3cbe22e20e32ed2568ccd4a394320e568cc459ecd)
(k 5 7 0x2568c91b232f345ac441aa446932232cd25d7a20a8d1238f9057f9193eaf582a3)))
(br 103
(k 6 8 0x1eeb12ac414fd6097aa53343986694d5613566cad014984ae22cd0cd232bda2a368b799133345ea2a4459b2b0f3a2c6506af)
(br 87
(br 96
(k 6 7 0x16294c5429449906b18bbf485926294a2a0c7f8fda2a4e570514579894d3d19518652326b14532c2d06bd)
(br 102
(k 5 9 0x1212f5190a526a88c549aa22535591549852aac85af5072b22a426822173f456424ae22f3)
(k 6 9 0x733cc831567e94c14e02799061fb013cd1346eb208ef31359b9357fc061289083959e62323ce17779089aa4b0b3f602a5)))
(k 5 6 0x4491f4bc2499912287334bbfc4cdfe8185f3f52ea51fe528be24288ad52ecd))))))
(br 137
(br 97
(br 149
(br 87
(k 5 8 0x4cd2755d070520a1830519ebd96935117058aa1b012365591648506f3)
(k 6 10 0xed435058d9fc54b1c48cc140c31e6f15588771fc8b9328297d521fd1b0feff52a2c54905608b1435a625b053b4b521a96ac4e21daa91fea590a5c14d2e31c977f8d346d9eab))
(br 121
(k 6 8 0x8b88d9aad50507baae2e22d1b2be42cd1357b8cf22e6e2bd5622c7f3de36bd12f4b98267857a249715ec1236cf5e844abcab2a59ac7)
(br 128
(k 6 11 0x99222ab4548b92d63c141fccf31ca59dd460636099e6b22d5e22caf55825ceea31feaf2624baae5a18f2718f2d82af44b4992362249e0a4151122b59246995a94b49d2325a9733d7b0d)
(k 6 10 0x4a606cd3b454c342acc715f0d829337fa0c1eecd435524b8305fe7b1831b5184b90d549dd561630d07b51bb5220a97baad0747))))
(br 85
(br 103
(k 4 6 0x82b1c49517829daaf04d4ee41b1deecd)
(k 6 9 0x10f2bc122d544854cb49d25a45a130d4b90d8ab1c43871578af1334b51a5f4b88cc3c76bfe622029726aaf52af42f8af8a83dd06af5290922ced12b38ad52ecd))
(br 87
(k 6 10 0x33c20a5ab04226422d48d22a5b95b35e693082b0463c55e68b18e34e5618245d9ea334e026b22a28c6a92b52bcd9a5e86b2668bc2d9e18f050c779af58283)
(k 6 8 0xa551b0420a86ac5a6498419e680af546cf115305263dd0543c976988799a9354867af45eb0546c7))))
(br 143
(br 97
(br 65
(k 6 8 0x31d527b0f369869c14ed5492158cd352cac50e0a183437e84367f055489abf50520aff52aec07b99ac72b638808bd82ccc82d0c95bf576ab)
(br 59
(br 93
(k 6 8 0x4352d267355ec04435239491b19e60cb66afd145b1a3615663ccd456792d2f56d14b492b26d9f8b12958305)
(k 6 11 0x3f4ed1630d414a3488b5294869ec3a94a8297aa380d2c18252a8d2227f0579c6c296c6999a63a863a1aa92c49614a753dcac7ea0a699ee435464ad2e3dc99a5cd3808bd335e6ab))
(k 6 9 0xc68b98ea318eab16256d4655bcc1cccd63cac17a66cccfd28d8e21b3f31c869fa66cacfe11267983531e73f31d0ebb)))
(br 93
(br 59
(k 6 8 0x10d4143eb545e8fd414faa521a2d616103352f4a57e92124b0b0793c66b1179b341fb235e93310ec110b5ecfe0b09)
(br 65
(k 6 9 0xb12022567d8290124f055e9354adfaa525a295234c8bd3f666ff19e26a7eb3d562569952b34294ff2a69fc2c3f4ca8cc8d7a17a58c8e1a0bd8cc8d8f09)
(k 6 9 0x7eac4808bd256699f60a4adfaa52225e932798265571b7eb344ccfd464fa20a86c9c32bf5234cbfc4f889304a5a1889242a5518bd31e663f4589330d919a709)))
(k 6 8 0x7990b4199a295822458ea316212eb113eb584827695a7dfac152b4c224975e98e31dfe404f125d4a50c5aa5ca30a533cef1b2165abcd9aab)))
(br 149
(br 65
(br 97
(k 6 10 0x10d2668a90d93c1491bf415ecd8894549e0af312712f3f2ee32868cd88866ccd63a187eaeca62c6a925c54aecf6ff)
(br 87
(k 6 12 0x2f41f8cecd0b19d82c4fb05434fd0cfa2af4cd8585ea245e9fa82a95febb08ac158e4042c64aa2c159ed312782a2a19f054558e60817c8b4968b0b5e8485ab0b4459af3)
(k 6 11 0x13f8698eed58aec558c12f59e33d0f40d0520abd3f4559aaed5da946384c9aa1f49176aa429898a465f33ac47e9daa55dbfc1e6a96390343c87a223da2a67b1d5643cff216cf216819fa7fa9576cd)))
(br 97
(br 93
(k 5 7 0xcd2530d25e4fcf68dbb50129e97bf42becf4fe3705)
(k 6 10 0xa929418f1b34d527512f46cf358903334fd5287ea1a7527f053cc46e0a86b3d528b105435213f87b3ce6618f054359e970d379a0640d05088cce0af39f89722d017f99eab))
(br 102
(k 6 9 0x31c819e60dc81a165f988f1222f34b829a054a67aac878ab4fc9abc6160ed98aac55a1e8da95fa0beab29606bb)
(k 5 9 0x27d62d31626a84b982b127e0a76aec558bd15682bf48591b93bb576a503b434cce6252af556ff))))
(br 97
(k 4 6 0x29480abcf31ee7fa4679a2c7f9e6ab)
(k 6 11 0x27c45dfaa5079c2d4a0f149c8cb3616a35e962cf0a3818183055897b09152cd79b1c22ecf3045e99e60c6428d9a5ea2616af0af4490b40d4a15ea56698e2bd9eab)))))))))))))
(br 92
(br 125
(br 99
(br 126
(br 65
(br 130
(k 5 7 0x47c49d3a49e121fc95a7e7e971119b8478cf638f91953e2ecf0a2c64814a91ac1)
(br 94
(k 6 8 0x26b010ca4c498a4b014ad6423f094b91f91a8c4c61a4d6123b632cd0ad2632b869354962e0daad8484b99e9549632b1)
(br 88
(k 5 8 0xcf3cd2a42d3c26a9f36896a55354b898a5a954d59ead10a33cf34ac6448d319a919445e72b)
(br 118
(k 5 7 0x11a67982515257bc5c928814c52b190ad10e2759e65a293f262aab3d2b11)
(k 6 10 0x59ccd2622852a66a346789546ca427546234857b88f91f91a7e871454c48a0bb96d3c2768b192e8b39153740b3d2a4fd3112a40b3d9b11)))))
(br 77
(br 94
(k 5 8 0x33c66c8c678f728ccd91d4491a0446d1fac92a5197166cc4263599195952e6b01)
(br 82
(k 5 7 0x8fcd481c448f91f3dc8c84a333b0cacf13f4dd1f4ae2228c33a869305)
(k 6 8 0x9510a21d2ac310a1ed2acf2523dd9e33d2a66a044ac9f9f99f052464f88da46ad67bb419e3e578ad678cd246ed12b294165623e672b4f68d)))
(br 81
(k 6 9 0x4057b3f2bc4152a5254a5ea7c8095a4f84fa05820f2bd2769f4b8ed4489f06f569e6224a4c653f3b529ac1e57a44876a7c816092515a526333b12580af54a8f)
(br 97
(k 6 8 0x25420295548f34053a50a1c67a7e404bba79012ec8bbccbe9714a1e680c5d1fa7a32274a514ab114a60c16568f)
(k 6 9 0x24b0b2631122252a1c608bd4d6024d45f88a545e88d88b344f93f8589aa7f1b67c1425562468954154a1122f99e9514f798f32fa950e50c4164f094b8589c44ae0a6714a4a94d3ebb)))))
(br 118
(br 96
(k 5 6 0x24a2362261bdc469870508bc950593882a7e16a3)
(br 136
(br 81
(k 5 7 0x4fd3c9299a3a92b310a94492e0ea82a7cf73f136548a94f91ea5)
(k 6 9 0x21c46cf752891bdd9e9b12e5641d487a1bdd9e831ee318cf294a6818b11338cb3d0633d868f1034d93f4389fb0c7527e871364cd52cf4aa0a2474f4fc4db3d9a7b))
(br 86
(k 6 9 0x9187b33e521e4f798c341527ba7a4e7bc64678a5163358c87586ce4438a5262cf4d87b21a7551c6c2bc875193628d1224e81af4f640cbb2825ea8d4a40c4dbdd9f25)
(br 81
(k 6 8 0xa3a7e8f9ec892944d4ca2929fa5e0a1367b224ea26c5d8a92053b33c654b392324d91923e9b3d88fd7c5664e9f4484fc2d1926d4b25)
(k 5 6 0x29531262cd09cb3e0ac309d67893c15860c6f733498c0d3725)))))
(br 130
(br 96
(k 5 10 0x29427699a4e9f8c852c654627d0611e41c65869d1862232b09d88c65068d)
(br 121
(k 6 8 0x4cd0b09d3364e49c85cae7e97256a78972f82573f859ed3e46d2724e13a7b99c644ea372b47a944949bc84caa794f30c83958a2ccc848834ed1c2f49d13a7b99d3e32cf)
(br 136
(k 6 8 0x619ec3d8a34cdfe4f8f74cd1e12e3f8f6c328e7ea528ea287b9f8a926e5a5283da0c9592241b0d3a2ec3da6d9acf)
(k 6 9 0x9723226d3a2174996a9413b1930c9b6789d25a4ea6c8589f2028f8c880a3d36a352c9451895895cd51947b0c5491a5e99a21aa942a6d9e27242a6c8c9394da8d4b1b))))
(br 134
(br 136
(br 103
(k 6 8 0x25c9b12b4189d61a3c0cd959d536103a193c336c681cad06ad15a10661cfd0346d2a2c681a0d9a7b)
(k 6 9 0xa310e519ee1474b3dceaad22e217233aa5423c42c650624614e7e833684aca5174bac434a2e4fd0e10f3f4eb0c26c835691e1cd0320cf60fe7b23d868d))
(br 141
(k 4 6 0xcf91af4589471ad7a2357626c8d2c59f35)
(k 6 10 0x489099aa342b8d63a8c248c2ba5d464d4ff15ccf41af44d4da18c7f4b89ac0d9e25acf5d89751ac44d44fccf9aac55b39067ab5622b4a32b29683a93a8f28a6d7b25)))
(br 102
(k 6 10 0x17b2524a50d5a224ad79cd422f354b84a9ec9f93f4dcd49197613379abd193d88f28e7b4dd151a194a2a5a15b2d9a87b2c6328312a4baec20e6a929214d4478f72d3aa6d9f11)
(br 94
(br 146
(k 6 8 0x24f3511e23c63518734dd1c8c9279abcc48506618912748313f239ec49c8ea55192126b095653701)
(k 6 10 0x4cc8584bcd52326c9aa0e272d14a59d139ac245195b1b2ea56919057c9d07130ca8cc8424741568ca8ca8e02f3))
(k 6 8 0x2963de0640c7b2eca59ee899d59f11079c24bb36843aed9eb11764649ac2d462b3012be67c4536a5)))))))
(br 94
(br 87
(br 121
(k 6 10 0xba5689528e033509b84c948c8b122f599291b42d094066afd1254ad4f0f617e430b9f9192b32183899c64a5a7f2512f52d3f84a8aacc849f8a7a0e6680cd59f05)
(br 126
(k 6 11 0x58899cfc9b4894c2c53e7324e6689127e4683a8c51a0a20b19495234d59a41482c6466cad0224ea321a8bd6499a168399f0548895233052572558a0c0cf4aced2f1274ac8e5a9284b8e69528e6b01)
(br 86
(k 6 9 0x30cd48ba368393526a918c89b92bb49aa8a92893c9448cf651c6ea30d085d9426d2b234be5a4b53f4cd4b146610f651cbe6a26e4b01)
(k 5 8 0x12510192827e327126cf626dd6a31362430517490a8a4cccd829c5254189b46427c2d4707))))
(br 103
(br 75
(br 126
(k 6 9 0x9d833c8d0e414a3c2458a0a66c66664660683106808a6404ca20d033de32c31ee1e71f1012dc8e7e9b)
(k 6 8 0x2129b089cd65a40cf73ae1b4313584909041d849b9fc860af31d64650b41886bdc4bcc620c97c8cf39fc2536d5))
(k 6 9 0x1fa83a0c415aaeb09dbf507278e6106ad10639b55d6a71523cc9113a6709d33c0d1e3ad4ec312279882a453e21a84ab45490a4a60a84b55d60d52b48f4892b4050a5b11e4f9cdee9b))
(br 97
(br 126
(k 6 8 0x21c8f10e4794f1b2025393141d1f033dc3da0e4fc47a95e648ca580a8c11f478191725680c7e962cf471071f106a70ce7997e7e46496c05ee97)
(br 121
(k 4 6 0x9392e9fc248d90951c948d88fa5e7f05)
(br 131
(k 5 7 0x42a5c0ea92cfd22a314e4b90d41552eb04bd1e1a495db03)
(k 6 8 0x4351921286a32294eb23ceb4725a3ae6a1d7354841966b03bac04136755190e53828ceb312951f1b14e46c80c0d1e4644d93f8cd1c75a324dc054725))))
(br 75
(k 6 10 0x8ccfd2d26b0913fbac34588859752229f2d49c2fcfe1a11a4dd1e120a39fcd602d527e49c14c5f90cfe0a84bcc859274c53e3dc9acce3e17c4cca6871e651c2e7efd)
(k 6 10 0x3f52547a249289f8d89f7e86a95a912167f03092bdcda1e6cd09f929fb03988a95299c3f4acb553e529cc3b67e09a35c648190d93ab53e2367ba068f52a8c56841ab47ba1282b553eeb)))))
(br 79
(br 93
(br 106
(br 130
(k 6 9 0x92a5a7e92d4954193a248fa6c469fa86c6417d2e17c9b678fd2358211131d0dd72b28a99a4a286870c639d8e5b07)
(br 88
(k 6 8 0xf35d42467a568b96784cb445e222ac96c5c9aa1e32ed25646d362ea611e46d8c9190e229cb60f0d26a8b9364c6560c2952626d8ca0efd)
(br 81
(k 5 7 0x3f62e531119691742535869fa890ea3e96321ecf19)
(br 74
(k 6 8 0x50d1b14c8bbcc2990f071fa3ce024ae221e51b41e1b59041ea32d868409832d8c860cb5fa48c91cd61367)
(k 6 7 0x95c4480a23352232d2229a9438b9e725117a19254b60f0d28626e3645d0d838fd7988dbf5012370d21a81c46b287)))))
(br 126
(k 6 7 0x12519e83c1444a0a8d0ce588a71832b8287d22546a522282a1a514a5a9f2d8b8919a888a0e60c165695)
(br 118
(k 5 7 0x12521cb111752a9e3aca58ca0ea312ba58a392893a1681216752360ac1)
(k 6 9 0x4d40ea92c84a7a0ea396c4420f112d5470d24205daf93f41e232127e84a4f35468a514b1914a8925a86c1d4624e85a547f9074a9194ccd6444a3c6517143578ff99a0f2129a358305))))
(br 103
(br 130
(br 117
(k 6 9 0x7309d4662f252668ba564649b2d4a3bb4549479a9358ca74f711083236562569d8cb04969364ce324b50d46496c4656d5)
(br 132
(k 4 5 0x1113cc8cc0c8d89d889e6495fb35)
(k 6 11 0x46c851726b1b0ce45d2142d822a5aa79cac2760646e3e2744ec6e6a46de7190738d8f357c1c354fe7b88d57a6c999822a5336a9fa41c23642c13f495bcd5e0f7194846a85a93a710bea988cae074f)))
(br 118
(k 6 7 0x1aa88bac86a2e88d6483a368b9171272b0f30388d2c46e1a8c8d5494fd1d7198b92d2d51926e22f7)
(br 106
(k 6 8 0x2669709788bac46dfa88a1b591358489ac6d177e8eb1cc3ca4d0388d2c7e90346d073f92d42496c6495c344cca6fd4bac445dfa84841cac41c5e1a1071743486a6e22f7)
(br 126
(k 5 8 0x11740c4e92a52ac448d1b45c8cc0d2a206a752c4426cada58812352a12e3fab56335)
(k 6 10 0x13341cf64d54b3ae57111629a8eb3dd4b286a5c0c7b9d681ad6232515a2a292a3240ceb46e46ac8eb2870346e6aad5887ba3c7b0eb589eead0e68192e952d6230d)))))
(br 85
(br 106
(br 136
(k 6 10 0x25c81b047b92e4cc7f3de0621c3ad3d473f2661ce361d5462a4fd26def310ea19c911067f28c9709b20dee51aa503b18e2eb)
(br 118
(k 5 7 0x81a6b1b1ef172064d4b1938eb0e651cc6364e498d1def0d1622c54719)
(br 154
(k 6 8 0x14f99a7f1947c989d63f50d51c6c8c9199f9d7671318d83cc9c51cfe020ff272a228eb653c6e1b59)
(k 6 9 0x20719149545ee1fd630d0fd405ef1750423e5d8287b8f2b11370586d64465fa2328d1760a1cd03232a323693a3258c161b47))))
(k 6 9 0x2d4fd10222e889118cd7496a728ca0450cb694eb2889ff2146c148b89595b257b8859d49ca360aed))
(k 6 9 0x8bcb56b1112afd10242cfd4a83ce56831112f91929a2e106299d4b2abe13d6dac97e429346c1414c8382a4aed))))
(br 84
(br 106
(br 93
(br 130
(k 5 7 0x86bfc2c72d3f896a1b3f43c1ceb05f48895a7e9b21e22cf)
(k 6 9 0x7ea228694c8885f33e1a9329c968ce1314991b0d444fe9525a3adda0ff677e8289fc6f86a8c4fe068d92f45c2fcfe5a45d0725e8ba7f1114f9fc65da4b51b7e867a6213e0f2d1115467e97c6e1a87))
(br 103
(br 77
(k 5 6 0xc679cfc869059fbac668e64fcff1b27e43656f7)
(k 6 10 0x4b9ec899317e83ae571b82895c6ceb40c43a9e75cfe322b47b8a8c6dd72b8693928a96945818719aab425d9b2b41e22932228c88c99e723f4a4c14969554b5131148866a0a6725c86bde56ab))
(k 6 9 0x11f0ce7b9473f266818998be913ce7e1cca33ce3e97206759171230d1fa25e1b2b7ba3c7ea0a1748344866cfd367f)))
(br 130
(br 103
(br 121
(k 5 9 0x8cccc66c6c26d9b2103dccccd578cd8dcac5d8959214ad9aa7a4c7b57857b35373f)
(k 6 11 0x50cac66a4411a2ecad4290895c861a8512b4e89b4ae1a3ac75cad3f2bf03048b349d8cccc9f8cd95abcf645d0313366cad1f1104d9fc678d895a4d5e4357707044937115d88197c8893f8cb3522fd))
(br 93
(k 6 11 0x1fea33ccfd27e8d8ff438a33ccfd3782e8ff9ca8c26eda959ff113cc88bf4cea513f51bac27e870939f9fd4621b1b21b3f4296308fd8e8b1716d43cfc46abeacc84cf07)
(br 97
(k 6 9 0x14248c348da023fc96a9448bb672a312b75a7e3ad071122214f4ece447d119fcad2e52bf45291f4b91f9fbccb18a7518a3126678d8970de930839fa9dd707)
(k 5 7 0x4fd07090a373f49bcc85a66578a33f9113cd2e27f1146dd6ab))))
(br 118
(br 136
(k 6 8 0x12b4667e75aac3aca551897a9f032333f43aec9792f41e069589512b292ac879fb0c4ae5a19a75cad3f8c89fa0687256aa2ec49ab466cad6acf)
(br 126
(k 4 6 0x8d3345c6324a51950a5425aa33de723de32a5)
(k 6 10 0x1194999e5648b3c488eb2957621a8ca44bb8d8cd0f6759127521ab522ea59ca8c2ed0e30d462ee5a123512d4439474586c1c21b45839d61358dc4cf70875d91b2371349ca48d9d646e267bc659ead)))
(br 126
(br 82
(k 4 7 0x404f30fe9528c8bbdc798f780b3c564cebb)
(br 136
(k 6 10 0x21444a544a97ca5a9e91a7e4fcf74189527ef7368f7254bec3085439ee2ac650ca8c9752acf13f4984acc53f558a29959ecd)
(k 5 8 0x17621d9e7ba1495067c048dcc44495a870cf19caf80a542ae3657b351b35)))
(br 134
(br 136
(k 6 9 0x42d478c93f4d83fcfe56ab1564694e2b55e2b44a96b0743aec21d0a21d2a2ed6ac30935699a1ec569a52a428854d56a0bba6a5357a4c15ecd95a6ceacf)
(k 5 7 0x17625f0157ab42b51b1b0759c8cf5689508d24c875dad60f29))
(br 102
(br 103
(k 6 8 0x4989b464f73f1264895b0327ef311e15aaf4982be569f9d5372d024d5aaf15b3396849ab56a24c4d933579d63335)
(k 6 7 0x7b5153526af30a29d49aa5aad26af39fa4c988a39f881cc43d9e73f3ae8a237310a68ccfc8cbae6aab))
(k 5 6 0x3de0225c8f20ead6787f28c41c9e41d317fa1d7711)))))))
(br 74
(br 93
(br 67
(br 86
(k 5 7 0x83bfc4f18c579fa2c4fd2c711968478dc5c9a9da8893f3f89b9786746d9f03)
(k 6 9 0x20a66907294afa0ea7c0dfa6719a46d07868b17e8cf2369fc1e0a852128d86320e7e25c891e641a962e29ea529e4485f8c9373f33c92c1e06d5))
(br 87
(k 5 8 0x4d455cac2e99a7ebcc498a1d9d174ad1a24c95a35fac1083888ed2227549879c043ac451aad)
(br 103
(k 6 11 0x94c148d95a1fc5f6ac348191b21a9ac8c9ac5cfe45ccefd0b16a8cd888eb569014351a8c8d546d3653c2f8cf637e91420c4fd3645ce6d53065a107177ec2c20a4dc6e1a335e60a650a358321)
(br 63
(br 144
(k 4 6 0x20ab121a82882c1d2652a8c41d1ac1)
(k 6 9 0x11721a82c6c82a1b0720282841e5ab12361ad51358b88d94852d260afd0d54d8c114afd95860ca486a22609d55a5b21a7e83546abfe0f0d3a8c141e0a2b4c13550718283bf62f0b))
(k 6 10 0x12183b0c2c43ca34c60fcb63350d13675a0e60c16432f1116689b18daa26e0a45dfb1f1862360a5588d3543550da899b1118646c1cc6ff182798d53cd36304c6305fa5f)))))
(br 103
(br 129
(br 126
(k 5 6 0x1128caac559054e96283157011635588753d26ad)
(k 6 10 0x9589d3dc448f10d4465680b542c61a554792d6222d47935602ad2a2434ed8d8b11ec8f888896aa0e24d5a7f058c360e609aa4055a8d1264392e2b56213b110b14eab466b566b19))
(br 149
(br 75
(k 6 9 0x2a2eb58c34ed30480a0a136f73ae1a8c87ba0e16d512182bcc99a423565a4b53321aeba8875c359b11)
(k 6 9 0x3355626c829da42b0cff1b23255876ab536f721a13b1919a8d24a8d841a76227f498852b4d54dbac20c9b82841c158256879c459aaf))
(br 139
(k 5 7 0xd53b4398d5a4c1455bf4355ee52cf72bdfb011351fab14b841bdc88bad1b55857c6c88bad26ad)
(k 6 10 0x10120a66bcc669ee355d61ee9fc44d515e7bbf5074187b808af09ef7088a4c9f1b09bd0d1b279113dbad5b0d))))
(br 97
(br 126
(k 6 8 0x8cc9c58a450141c479358088ca5de717107479110fe47cd6030308f3989d3f82c62e949e682a752f2b)
(br 118
(k 5 7 0x103256246071112b758938ff2b8d8445d72b41e068f0fe818f712f3f40d22a3)
(k 6 11 0x10125a819e7110858d8478ff2b4064a1ee75a0e2225de628ceb25e0e083938978ca744ba35830520223e4a20a914ae36214b14160e13f4d9ee972564d9fc8da0e4650775a3e230d)))
(br 85
(k 6 10 0x9295a7ecd4929194c5faed0f740c7b478be206672be7e4cc99cc42b52b2994679cfd2e75c4481899a0642cf39f97c5193f79c7d2e28c3ce16973ad1ed5)
(k 5 8 0xed4444d5fa88a34445fa06f95bf60a1e6fd0f31e66f418f345cae9457985f1d6972b49c151ac1)))))
(br 64
(br 134
(br 106
(k 6 9 0x7f29c4652b41a5c3f92b7592b7b92b4ba6c3348310e8297d2e25c2ce7f7fa25464bd4f21241d2396bfc1be0b3f27e4fe56cf4d897c2443cfd4ebb)
(br 66
(k 6 8 0x6d25ceb09741d224ad6ac309726e02127033ac51dd71b13649bde56cf094c252e445d626c8dcad9e369650f3112125aca48d8939fc160ebb)
(br 90
(k 5 6 0x12ebb20e7b093679251d7115587f25d868f112839358088941d76a3)
(br 102
(k 6 10 0xa31d467837aec75494ad8559f9d7395185599e557ecd424d5e11e4b94d5641d4619e55146754dc444d95e12ecf2bd1e10b41abcbb838af41d4705)
(k 5 10 0x19e5dcd483c14515762bcf62263cbac3cc0c1d4ff1b256f72bd1e20ebb1d613745839d546ed)))))
(br 129
(br 103
(k 6 8 0x1114d40bec146c14464fa425194151ad51353545dc960a2ae22cd23630507948b6aaa7f888509fe4a494d59abb410643aed4a335561cd0120d4efd)
(br 93
(k 6 10 0x1053b4cd09b4389b21d4f2f1aa8289b66825ce28726ccd415da10f2f7e97c137116689b76866a2491a6daa48dfa334a2a521374592bb492bf60e7f)
(k 6 10 0x20a92bb4fd22275b342473507f17e7e91a0e85202a57e907083d1652fd107a2867aac4426d079c87f95c95dac3)))
(br 126
(br 93
(k 6 10 0x30546d50fe51582578d52946a94aa396d9c4d50a232224c125e9ea36ad44a2a0a2966aa119e33d0a28c8752c949c935a4a4acd)
(k 6 10 0x41458bdc931429a8a13dc7ba5d0a1fc973dd4ac320279823d22809fe4e336361071f1fc9db3cb1a3deeab0f74d433d07054689326af366abc3558248d0729672354a579a02a3))
(br 118
(k 6 10 0x111304d514e49860a0c4152560a4d5e3dc415257bb05561228f1fc8599aaf51ce47b91b3dceb498f71257bb05572b28a25ca76a9056089abac75c643ad453fc1c37d3d46bb)
(k 6 9 0x4d45da564acbb96c4441853946eb1472d40576d50eb33e6a2ee4acd060aacaf28e5a20e9305f49906af08360aad1a08db3e56ab28d9a35441d466acb4609428d09783b357705)))))
(br 103
(br 126
(k 5 8 0x4d412f4f61cbc495da889aa52a1c4454e4d556cd15a5386ac654f41d06b1)
(k 6 9 0x11116319089c44b15684794f11668910cd55c4455c05ab350852b56215a8f25c9aa76221ee46562976ac34aa943889113561a2acbb143519292b143253566aed))
(br 97
(k 6 8 0x9b2028f046cd51e2c60e2d6230d20e6090d4951307919e4a9b4d51eed12e3f91e26a8d22ea5978a7cd49fa9f1106732bb50e21562fd)
(br 93
(k 6 7 0x8d4bc2c65e971214694a4acad41c9b589fca789b1aa790ad98c6e5e33449622d51622162226a916ac3483bb67e87)
(k 6 9 0x870877e95aa71aa5f2567e95a26c92a1a88a12eb15a1ef2546d373f6a9fc3b626434ed7b85a91a3ac444dbb488bad9a8f))))))))))
(br 131
(br 134
(br 93
(br 106
(br 83
(k 3 4 0x12133469c149d9a687)
(br 90
(k 6 8 0x871051292fa1d529310517d021ec8d20a933ba5c525114c521a185f24671a8a7c17c771b50e2427921d3e9b)
(br 118
(k 5 6 0x2344d93d4f9e4236c685a544be0687091d2495d44f2254a89b632b1)
(br 132
(k 6 11 0x2bc4ed214b506970af3a99e25caf3190e9b262948b19684b4ea9b908b2a4694965544c7215786118d2e43a5424c975892f4a48733c454d9dca1a06063a8a6e469f)
(k 5 7 0x22234e430309524e164d9a725286919a62a4af162972c69f2984460a255632d15158bf50717)))))
(br 130
(br 66
(k 5 8 0x514acd0e427916a8b9175892545d2656d5961cfcb5a7229e32236b31b28ad3)
(k 6 10 0x9529c2a53e13e9fc2d2644686b52568da3227caca1e8613e95ce52585bb4111a2d8c8dd6c47d1b5954b0c5ab4c859621dcea4959a204499dd6a30d2a255253b424a5385ad53ea3))
(br 118
(k 6 8 0x7928c49ab43ca3448d0e26e5e27d46750ea2b53627e172509b468714f9261dcad25297a46714383a9dc424ee8127d46b514b426ea52e22928971fc92a7d46212831e42c6ea8d12643ad55a95)
(br 88
(k 6 9 0xad0a1518831e55b250971fc6197d022528ba5c7925669a8461a34ee8512933d1721da6107174255a95)
(br 136
(k 6 8 0x1030eb1729c4990f250754953ecd21633e0642e4a8b88d61a545190e1e52d0be1eceb45a1866d8d45859a614638bac8b90e8d1264d93e519d6a2b5)
(k 6 9 0x19a8522e50e129288528d869519a928873890b544d34287f51ad4494a1c252a0eea3484875a887619d4424ad4a8852b4439c56a8d09f6683ba4c9f07727cf28d10a334e251a056b1d))))))
(br 105
(br 149
(br 97
(k 6 9 0x1112f45e96b210a12b2f142ac49497a47a549f88fa993d13a24d524b96e42cfeb23c5591524790a932de8b05)
(k 6 9 0xeb24c5657aaf1265897a9b0bd25442c14d54b82c6b30b106cf15a9357c5c889022151a589aa4844096e49bac24d0a484eb5bd160aa71364751135488c1526b5))
(br 117
(k 6 7 0x8ba972d22f3f22e445055a89745c4dc957b391aa5ea22146bd2c4938bab44967e2722c65290cfe0b0f)
(br 77
(k 6 10 0x87c8c354b10de92af55a9ca1f532722f51156a3a476373f2124e60a889058e91d8d85e962ad4750f919dc8e9625e8bd25ed54761243cb125586355115a842a1d4f03)
(br 133
(k 6 7 0xf148482ce42f6732520a568a38ead4415594189cc1496b552e20a8ea0559518b14749694f9cc152717)
(k 6 8 0x18684a3a56a1f23222415094952248cd54455a485252d497c263b4b15e87a2e2b3398289319ea74163b1b)))))
(br 97
(br 117
(k 6 10 0xea8884e6521de8e75768915ea8c2f50ab110a1526f518914ad0f4b88d47a542526f9fa5a50d1b0489bd464988553cfe7214e8d10ab715f5667ea9958972549f95353aa61f05)
(br 141
(k 5 7 0x4748e8952c5da254afaa6acaa60a7317a76a0a2f492bb40df39acc15221bc4da3e3aa3)
(k 6 9 0x2f4b517a949fa9505d5090a2a4e25bc1404e8e6a92560b5995c3c88a3a4265e2633f5145bd64214755889723d2b519589528d3703)))
(br 117
(br 91
(k 6 11 0x42946bd12651c144990539b548282be0a931cd03136cd6a848a8ea35ec9451896a52b1485ab0920a24a915194b2c5aaed)
(k 5 8 0x1ec54a86496168328620e16a309b3192114e84a5c90aa50612da5a427541454ca526d5))
(br 81
(k 6 7 0x14f3b26cb2a3a14eb782909494ed136b75ec6c415254f92545ced5e9052f414d7b2511b78bb56f0b)
(k 5 7 0x499db1b33c3096a7688741526af07976929848ed29d36243111da84cbc8ec6c2d4ed3fcad9f03))))))
(br 94
(br 105
(br 77
(br 146
(k 6 9 0x4151d4ac4387f13a5937c0448d015196223e0b3921259d3f54e6212a7710538cfc82d4ca0a0b218f98480a0a959019fa1447858984ff03)
(k 6 8 0x3548fbc46a8898fc14959e28e8a31238fa55fa11ecf15242c7e0ac32828ea46908fd12ed51ab21b381637d98a52fda9a0709))
(br 71
(k 6 9 0x404f11e2879bd33494404f14eb0c57946274a361c6c4ae0a519254aca70b0c37e84b9227d12e6f30e0a30de24951d30e067b)
(br 81
(k 6 9 0x789f461c7c3ea3f3f23f4b2628fc6c3f505494c22267b3e91720a7d15f254187ebfca70b0c345de258d5b52e125052145e0a414a9c064aeb)
(br 75
(k 6 8 0x47e666305f8f92cb3a3ec313147e2e16f053ec2c2b48fb565a1f60aeb23e5b92d21261bf490a3e47d132cc16ce7b)
(k 5 9 0x7b13a28a2460aa92949d3d8a929506b712520dd6244f63ac8589575a0c489ecfaaf)))))
(br 97
(br 117
(k 4 5 0x29c4152e4154f4309710fa1a9e0aa9)
(br 81
(k 5 6 0x11f4fc4e51e7e8772328f3ac6c9fa3647cde54d1b40d1e9b)
(k 6 9 0x1059c9e29d47c6c3c48547a1e9b1525388dc6495bf51e4dc0c8e90f829520ce3c9149d7e863234a911a05d95c15530f3d8f312a82c3c988b147c0d3697)))
(br 81
(br 91
(br 146
(k 5 8 0x1ed0b09f859e74b4fc8fa631b12279a024fe724fd3eeb0ff03)
(br 130
(k 5 9 0x1332bc7f9c9334fd0c8dc7c99a8646ceb3ec8426676c2ceba190b3ce3f3f)
(k 6 8 0x2131d040e83098e9097ea149993f808eb84881c263a7e898a7c8dce5daa525a2628fa0ca77e8eb40e122448da527d2373147ddb45)))
(k 5 9 0x8d91b47c64fd0769fca78d8a74248da5a94bb5d7431052a725145414fa8b92d76d0d063b51f0b))
(br 77
(k 6 9 0x10524a76b3444d0376a12971da8db3c84913768eb928d527290c14a292a6a99b090eb3193e2b466a0b39a9bb68606389bb51eaf)
(br 117
(k 6 9 0x29e0a859f46a87d29e0a415db4320a49517486164b52907d29e0a6ac86868320a25c91298b0abe7d1394055f6789901424ed13b25819011224f8fa53c1425e5b0913a48bb686b7)
(k 5 10 0x97099c14f19593385abc08d84d152514e48495a42a9464a3c2cfa4cd2b47c155e7b))))))
(br 129
(br 118
(br 93
(br 67
(k 6 10 0x28b294949495213bb0983294e4837e9f48492f888a9102652544a93654b544267ab594d0c978529646d256a214a591b495a181654a4ac8dfb31)
(br 56
(k 6 11 0x794688a2c93e23494a12a1409534511a0f28d27d36b50fa162930fe9b11d9ea7e86d50651e53613efd26d4325)
(k 6 8 0x294d51234bcb22c4dafd2a444509a287e97c4fa6e7a4451d277252a43ebf6f2450935494e1aa7f26cf23556227a2d6629f07f4db559a4f51128650ca427ccf7ecc52b63)))
(br 103
(k 6 7 0x49509153110a9888a98ed2c5454b8e8284bb5189cac44e5244ca98ec6c9293d44e360b31d2a656c3)
(br 97
(k 6 10 0x16e54c742049e9b49547c6c2552e25c3a8a1afa4cee4a54e57c6d2042d6262d4f25924ab12551f2b2521b64aeb0be878a52d4811b51e9b)
(k 6 9 0x9489f2a4eb4509f51a94146c11c49da48db2511d9592f44cea2a652039cf65711143291424fc95d62447925d36d5))))
(br 126
(br 106
(k 4 6 0x2c6334f5d9f42534320d7717)
(br 142
(k 5 10 0x45c4690267a9cc3066a348133d4e2062e61a1436903251865d8d330ccf3c946a5)
(k 6 9 0x13329cc398c8d1711f2522e1b495988799281f6771927725b2ac412acf5d81636321e8abb8b89b142bb2542857681928a1136950bb4ad0a23d2ab10b1a28bb4aa358729)))
(br 142
(br 132
(k 6 11 0xcf9088f6998651c6c69986678a15382854a5acbccd4793b418d5a19ec4bccda48a111a1fd4b43908509dca71427f409434faec3f8d54f91e51853add9a9b)
(br 128
(k 6 9 0x5446ab4c2a4b56185296aa95d8d32ecf3630cf2ecba26cb5354f2451869d0cf428b76085d3056a142d326dab21)
(k 6 9 0x6aa4ccf34c699ec529216aaec14352cf2a57999ea730c4998650d7657c9f1b4a94d840a4ca74c44da3da6b5)))
(br 146
(k 6 9 0x2951105d9366d88b4c5b8bb34d4a136d32ed6226c4db4c699764d9b49588ab428c53a6cbb58879ade22cd1261293e95a9326d6e15a36adc56a6da619a9b14a2834f4993e14a87699f576d5)
(br 106
(br 158
(k 5 8 0x3ad6e6984fb34a1bac8c91b4f5d9f46987d5dad45b85acac9b699172d44a94f90921439f57701)
(k 6 8 0xb51d60f28cd0d767d15a34c90aecfb0112f5d96e202a517647a6c9f2551a0d32ed634916425f435da555b09))
(k 5 8 0x5bca48499e5388d5d8cf4a829c9b46aed6b1109b908eb26c539193e81ecf3435aaee2345))))))
(br 84
(br 130
(br 139
(k 6 8 0xc311f1f616d327234d2b27e8a27d2bb689ca0c9f9ebac508c30fa8714a7f0fa9f51829c838fa049ec45aa4744468aa091b90db443cf50abb)
(br 149
(br 97
(k 6 10 0x5b488cf4769fa9688799cb6a7b3f12653c6c39a74b3431064cd2e2143dc3c69add4e7d23a7691d7e88d9741ed3a2dd1b393f4859ea8441936175761752e2668da5b592a60ba97b1d14e71f)
(br 105
(k 6 10 0x90a4d6b6d4f41bd2e5b873538b54dc7c75a1e5292a4e93d0eb9e9be664748d2754e24d6a8f111478bb6794a1cd6e7d)
(k 6 11 0x9b0a2b355ef327a4cd9a7695eeb14a4f4fd13e7d99848686d55387f27c0952e97c2eac653a1a667b13d4b4b250a4d6a236446c6859eddabb)))
(br 144
(k 6 9 0x1f45da153919aa2a83190d327c46aecf3ba8799d6cd9c8699772d334859a71d6ad24799a634d3630e361873f27f1b52c4fc799756a61d0c2345dacccd760a761d0ccd292a09f5d76d)
(br 97
(k 5 8 0x10687ccc88a3af326c47ec647d0ebb0875da72504a18ec6c50ca19489ca8632eb)
(br 105
(k 5 7 0x2172d09ec44f61eca32ed4a5b9f416e7ba785b9ecbe295371f)
(k 6 11 0x1470b1294755ef327a3b429ccc46a4ca35bbac4f41ed1a4f90e429f6665384ce3f6307f1de930b23e3ccfa875a87d28475d0c50a8ddabb))))))
(br 118
(k 6 9 0xa32322dca394bac2728ea8e3628dd6c31264a485cb52a16b432328ea8546106516872d43aec445d621f1325288a5586142930a19e93b33e5a955dcac23a96ad4498834389f51d1425487a1b557717)
(k 6 10 0x12b26d8628c8f26da62568bcc577111d6cd1769685dc5c34d6a2ee2f3d75b5479a569089fad41756b2180c7451850c5d7621495618c311751a163a0534762ebb19e8bb0d4a096d853d8baedaafd)))
(br 79
(br 93
(br 144
(k 6 9 0x11726d0911a4dbcc92a220be4dbce3ab504dad49e917a2a3622cd0969c6862d5364b53d4692d3348d1f632d514e254b69f48ead48ba6692b36161aab54da3229ca1c5cb6ccd1b05)
(br 139
(br 41
(k 6 8 0x3ed654afd0a1529464abb44468a92b343887eac47ea32cdb1b544ad4b50d337e8fd466c628c60d8c469ce1705)
(k 6 11 0xfd222cd0a3528a1a676d4ae8a4aca192bb451ad458d8250d47052863f64623b0979b5421dda49499cf5aa2359a3060aa7))
(k 6 8 0x2228ead49ea5a80b542d52588b348e9aafd24a1e48d6a87ea23634a88eb34ea67bb447d362d4ed116862c73d515390eda1a3e58d43497e8b54cced1da29b061705)))
(br 117
(k 6 8 0x414ed22e25e42d50cd8889298dda266631da9319a3e8e25253a73829250c6d52669294e266cd3ec1642b7)
(k 6 10 0x4843355e23a76c5c3b4b52555f0549825a5aa4b11668b0a4acd82c85470b0888cd8290578abe564743355e51c2c6a99a7b19a216cd57a6e42f3)))
(br 74
(br 139
(br 93
(br 65
(k 6 10 0x1a71f21290a4a47e5a4067ad507f4fcaf34cfa4691f96c1442e7e4c65a84bb42c59e2c55e1aaaf2c82c652cf1194f5aa94a0aafa18af508a7a76b1ac40fce6a530c52a1e3efd)
(br 41
(k 6 9 0x28ca10fd34c8997a9e971facf25a76a0a285fa20b4390846a5b0514394bf4ed859fc1fc735887f0fa509cd1a3f526af)
(k 6 8 0x334d53b476a0b430c14994642c829fb633f87ed8c93679f461892a94e62b4c651c7c829057e9daa1)))
(k 6 9 0x20a42de612ed520a9375abca3048bf63675b0c9291f0ad85a57297e842d2b399f4a121675a5daa12f2b3ac8089724e567d1462955995c7e0ad3))
(br 149
(br 97
(k 5 9 0x48496c44c14b9361f426eb31f0974ea3da70512e5dbb425cbb9489723e4baee0afd)
(br 93
(k 6 9 0x19a10bb69f60a253057eccc6795e34cfa3f5432519e2868d24e0ab527a4d9fa23648dfa7f136cfb1a16ed)
(k 5 8 0xeb26c6a943829fa930ed4db3c4f5aa789297e89726c1cd5e4b9f4999371f0af8593a5aa3e0ad3)))
(br 130
(k 6 8 0x3cccf13616a92a6e3e42ca2baca325cfad31368d89325dd6c3286698c32d51a4ccb0a4a7d26661c7c61d0e5abb)
(k 6 9 0x1771104db3c3cd1abb88b34126eb19a9b578af0e69b20297698234d34667a7d4944cd230ead30c74396c2576d5))))
(br 93
(br 80
(k 6 9 0x4296b1d334039d0cfe5329d0b050fe051d86134538a4aed19a14ca7428858e9da5291b2be4a2c2a4d8e0afd)
(br 143
(k 5 6 0xe6a5186a305d6a8c128c698877e99d4a831214f5aa828a527ad5415faa7)
(k 6 9 0x1467f0b54b94a519dc3555e8327a668b58e85294653d15da1628d334a523a9eb55fa0ed3f507450fe4194e57c743f8a366a765982d0c5287e9dd464b9255399e35418c876aa9d5e7d)))
(br 117
(k 5 6 0x3b4d530c27aa727a96a5daa12e20d5e519f60ad3)
(k 6 9 0x415da5a99e9316a66a8c23b1b7eb0c12651c756a216976a93d11f4b87149cb51b11f1aa7d4b8b0a727d51c2e0a42c5294e28e171f14a4ae0a216976a9f45293d6aa85fad3)))))))))
(br 137
(br 99
(br 77
(br 97
(k 6 8 0x404cf1293a8b746c3421e96d3c276b7395291b139436368f67c1420b2547820672972021e28f3aa9546bd)
(k 6 9 0x44488b3cbd295030ad52bc45e8338fe87ce4a646c96a3d9f050cf21ea58284054a4ba8cb75e882d1c5bc3d9a33c9aa346792ebd12530a955b09))
(br 97
(br 94
(k 5 7 0xf309ac159e2248db3d3a1a66b46d4a8f0699ac47c6d4aa3)
(br 130
(br 96
(k 5 8 0x4aa3aa511e35935465428d04792d064d49a9947f90649d35478ff2b11e4cd27adc64d69d)
(k 6 9 0x1e65b8e220d3b2b16e8d8b6232255a6a32dcd60b796cac95b4c96a37371359595b8ca751ea508d2749720de61a649c81a668c92d3b2b1a68cc6d1ecf))
(k 5 7 0x95b04f111f172024051ecf11b47bcc51888a2447cad3b0d)))
(br 81
(br 82
(br 142
(k 5 7 0x13b42c215e282b4c448611f4809be9eb711b5496e859dc1f47ba366f54905698304a637c5e168f)
(k 6 8 0xd342c2750980842de2ad0b7378fb0196a4abd040ce4ca2de9e4063242cb729e8fc94ee49cd30ef0b1e680c651f05))
(k 6 9 0x2244bab48e92e475115b896a129758b344259a0771c48f8c96e9d60c1416c4e5a62156e6b078ce63e7fc2d2ebd))
(br 105
(br 71
(k 6 9 0xcf2342b51167c348583abc63aa52024750d3ea124264abd16e0b0c94de88a759e60892cad4f256a79259c9ad4b05)
(k 6 10 0x10d029a960ac119e0bd4044d62f0d9c8a533e22979ad2ead13b2f44bc150612ead2944b8f152af40fa9d4b81bcb29752c14d6b7))
(br 73
(k 6 10 0x11733c42e4af31e61ad6e2b68f14984bcd4a46c24e9d92a12f36788ea948d275830516e4499f0d046cd51d7992e46d1112792a2284bcd9ecd)
(k 5 8 0x33c43cf75b91b1d0ad49612bd23a8885ecd612cd1824259f05))))))
(br 94
(br 117
(br 91
(k 6 9 0x2b495a9c3c53a4b86ac24ed27295861a39474e482986cf254dabc1fc51936918283aa6cad84a032f042c34ee15a912743f8f24690a4953aa73d8a71bc869dd370f)
(br 87
(k 6 9 0x20c26e4a9140426d23392124ae0a26ca1c164af321678892a461214335cd60211a8dcd5171e2ed4961aad1e64e50643c959372548848d8448ab49b8492545c4dc261ad5)
(br 83
(k 5 9 0x20c97084d0c2b2aa9de373542c3c21280cd525569aa7f1094055a425aa4d50125692c15e6cf)
(br 85
(k 6 8 0x404c228cad28ed5848ad76834c86cd50b093b61e7710592841a8c8da4aad136244c2d584884a3692ab5da7f)
(k 6 11 0x1090779abcc67b4c9283bab4d584848c1408d86cd55a25ca2a15e6215ab093b59e9b25e0f19cc5d09494ee4148bbc43a8ae9855b09404fe41509404dea3)))))
(br 103
(k 6 9 0x245016aabc8f09d698a70d38287f81a3e36c30d5578ed8786ac15a60fe8ea1e10a9cc9523058d84ae4a8f1daad08f84b55ee9b0b391e9b7b8f7414829019ac252e2129b12b93a0d5ef3)
(br 145
(br 105
(k 5 8 0x4babc80a1292a6c8482be6b019ca4aa312535adc578578de8bc04775190142536d5)
(k 6 11 0xa73dabc7b9253cc9aa4aaaa864b4f186ab433612d557a6cc304dbc67292893c04f14244dbdd6e1018b9ac9b2124d8f1539ed5ea3))
(br 152
(br 105
(k 5 8 0x10311d10a45d4b39519175696ef1047aac9b28dab01)
(br 81
(k 6 9 0x1093b480a1276c7c809da8f1daff13610af311d4294b39a89013cd0d11d8d8ff96ce4ea3ce4ac308578a028194a272a510d84a152eb7)
(k 6 11 0x2129b11e424ee1e280a154e0b65ba9c5bbfc2154e8f81901424ed052bc54e84c3c3b6a22dcad84c0c53a122b5db1b3f884d0c84adc84bcd2eab09b8183fa6c87a9c3c5373fa3e3625de6c3)))
(br 173
(br 82
(k 6 10 0xed4ba6c47853c3c849528f2d9392dc84bcd2e2b4849e2a73faac46d1e79b0c7b9412b4f3848b723a9cd060a15b2d4151d78893a72c31354b64f5345e02a305bd9c1ad6e5051f2b829054ade2d3)
(br 68
(br 105
(k 5 7 0xff4244189b24a8f136d515255add2305135568478feab26dab01)
(k 6 12 0x49492adcf357a6c2dd0f404ed9689710f6a9fe1216e1da9116d1e434ff2511e404fed57b8ed24ab73cd5e1fd090b657bb476c3636ab084a0a7f8d9e6c3))
(k 6 8 0x4750110596905405a6475ef391091ef39559a6ad13378a02769671a72b82adc87842c75ee4d612f3)))
(br 91
(k 5 8 0x4ae034142c78c7434cf19c8d395a07051093dd03a092d78bb4484fe47d4725)
(k 6 8 0x5b3dca921679a5c8d9093c4a1c055a7f11b1daff3b91b203093b51e3b4fea30ee4151b4784d91f01519e6c30ad23de223e36d3)))))))
(br 129
(br 103
(br 71
(br 105
(k 5 8 0x15b1124a529115ac741d5252b66a2d6230d24a2351d2758227623052124043ac456ad5)
(br 97
(k 5 6 0x52c749a92b050ff0d1562463620a5a9c656ed2563d83fcad2a9d)
(br 85
(k 5 8 0xa91aa53875355da5a9c45694a123096a94e0c182cac912b5da405110c18095b3520256c9d6a5b)
(k 6 8 0xb5889da7b2360b55496c569fcf64944e9f44ead4b3935222a9a794915351afbb65611b2daa54e93))))
(br 83
(k 6 10 0x2d49d0aba1952698910d63d9271d8da142963a20d1d2760a4d5dac121a1d6ed1d711a1925476321012daac3d91aeb9a87b04bc44e2ab3692f46da60cd88911769ed52ad)
(br 65
(k 6 7 0x3043e9db110446beed95833b5488a744aab4f693109232676a8ad0fe4d4ced5308228e2671fddaab)
(br 59
(br 85
(k 6 9 0x41452c744a8c30eab542c441a71d5a91d23a8d8284992f35235dac116a4d5da16b0d26aa1bb4e2ad129469098c88d6992b4045a9da84d548dc348b9daa19a84f1fe86d5)
(k 6 11 0xad15a88b4c25e221da9760b0c5493a16a46919234b54ec144ec744251d46816455aaa766aed6082a56b1113b1d1114e88d194e2ed5687d091a192954a6aed4243f92154ad5aa93))
(k 5 10 0x2b5a69705aa5c9125622609aa25c9556aac15a7699d2a93)))))
(br 117
(br 91
(k 6 10 0x425aa4a5da28c849fe0a4dcbc24c9b928414ab9285464a9d949ddda3b5290ee3dc154f0f1aa3360a13a933e94e0931ecb32f21b0f2a4244753d9366d2565698dda8f)
(k 5 7 0x444ad212d50769ddaa1daa760c3c3b64a8883cbb492c25aa3549ead4ad087cd5125abb5828f))
(br 96
(br 118
(br 91
(k 4 7 0x23c8308ec6d26274673d94643d5677)
(k 6 9 0x1051430eb053b94f3514e4d4593bc3c4756a468ad9388d0da8921e3a95ab59aa3c1b44acb3270559b69e4496b354785592295c9c29ea13a8a1126755acd4eec3))
(k 6 8 0x528ab88ab4558c32dc47b4d4a1dc8f07147aac47b4d6b1d0a35b84051d3686d4756a8f55b54499a643c5ac748496a8d5588f11a8e9dd860b70f16b1d2754f05))
(br 152
(br 105
(k 5 8 0x5b94e47a942ac9b29e22234a547ad429e6a889622c4a59289729c8f2dc8d2963aad)
(k 6 10 0xba76a2216b11286ed3da3c92c3c768a928c9b97a1eb709ca6c7f2dcee54846e3b355a91b4449aa22b58687fa5e4aa8c9591b4966a13725a8a3c1fcea36adddac3))
(k 6 11 0x1392dcad0b726e3a16e0a8d88dc16721fcb70eda8a3e4a2b454c745b84967b413c51f05699250b156c243f96f016a90507f92bb42de0ad307f55b56eea5)))))
(br 84
(br 106
(k 6 11 0x3dc15634c9b53a2f3116a8bbac2d48f559264db3def0d0a396a36698ab26c4890d88b4d9e0a195a1f3d334a48d32be7288c35d7050a32be162532b22225687ca5d667c35eeed)
(br 118
(k 5 7 0x678ab95a1b1b0a53ae56b7136ad07f33c8f958f733e1b11)
(br 130
(br 103
(k 5 7 0x122cd16aa121a8513a6691b95bcc4e8619f6568b9011d61a4359b11)
(k 6 10 0x5b92d5190d8db0c11f2b436364356e4ad0d88b4c5b88896f2d1e65ba75862dd1169a5c969e625c7f5b8f18d84ea5cb71067f88847ce45b91f413c495c45a6a512b5b91128cb723c88c35a6eb))
(br 134
(k 6 8 0x15b0121e7bca445cc33a897b4c7b99f1b5ac742ae2e2354e48ccf24e51a367ba55863ac809eec31464050e5391ed308f7bb3d6b11)
(k 6 10 0xff01a68f95b3e230114e5b90167880a8d113ccd333d6a2dd2b45c5bc047bbcc698f3618cf90899a36cf34e571152c742d5e6cd)))))
(br 74
(br 134
(br 103
(k 6 10 0x95b0cab43c1434dbb55a2ac9b888ab26daaf7222828af76c6c8d9012372b2568f16a7b888ab1da9b2bdaa44488bb55aeb15a2bdaad3)
(k 6 11 0x95936eb21e3fc6ac3e624452e1dd0f2bc9e90b56a3dd6ab04ac3da569d93a5cf788a361124b8974da4488c0546c31058d8b19287592eb15689b1367b1361fd46890de28cfe4251e57badaad3))
(br 139
(k 6 11 0x7695eeb28c3ae12355117baac6a9e2d30d52adee7882d51eeb182c32ac6a89360abcd382cac33e2228cd3608a314633d56d36ac047b9863ad5ef3)
(br 149
(br 105
(k 4 6 0x15e67b5414b2547857b3daa23d8305)
(k 6 10 0x111079ad42356a35c1526c11822bb0575b541db113cc79abdd64047595e444c14ec14ed499053dc7bbb536cf1056a882b3e4a26311222cf5a8355eecf25ddaab1da46cc18290520ac13cd2ec3))
(k 5 8 0x888cf79b342ad0f15d57956eb84875abde6182af33e02d5))))
(br 134
(br 59
(br 105
(br 106
(k 6 8 0x91284758613f90a2033511f115aaac48a121b5391d63da156a9b14f8788567a363ad6ea714b20a80d6d12919392b5d6a3)
(k 6 9 0x75ad4b720294867bdcf18e8cf58ab43c63a33d623c60b250eb33e0b1b0a316e7d19e5ba9d3a3c48f99ea715625d9f17568ad1ff3148c47bac47b3d6b11))
(br 103
(k 6 11 0x3b4d50619fe0b1b09d3a96a46d114284951146ea285aac889da95a6d5a216ab26daaf7256214ed0a142c1636214b50f69d888a8bb4a1a8f11568a1aac84a9c42a6daaeb)
(k 6 12 0x4243dc9d1b6aa8c13b0587bac8083564e8d9fcf73fd0f988ad14e5ac452e1392b5ab1f20a49d434d5ab0f75aac4b52e1013d9feb55181d546ed4163628deec3)))
(br 106
(k 5 7 0x1175189b69c8c3b4f74d880a9c9b69b3c20ca3448cf4e536136cf2dc69a9ca59359cabe56eb)
(k 6 9 0x444b753b4ca8a4a88946ed14e12b69a9d0a236ab256eb2364bb0c1d622d3478ff101449d6d351ad4444eb55875a3c1ed2b92a6d9e41482bad6ecd)))
(k 6 11 0xf71d64947b88f95b05561830b51bb423d8208f9985aa3d5ec155847556c1518c12bc6788f608d52355f3975852a8c8fb043ad4e51b55a705067b4dab0111d5a9aa2ad9af3)))))))
(br 134
(br 83
(br 117
(br 106
(br 149
(k 6 7 0x9ca433b2f4419262be938d88324d5e27e771799ca428169c14276814192620a735b93b45c90c15a6f7)
(k 6 9 0x94c3c51c5c4e60a699471b10519b194861e2b53f19e879dc245368ca7e362430991d0c204559b5363b851af47b9dd5a48d1741cdc13f43399093dd06232815189dbdda71f))
(br 136
(br 149
(k 6 9 0x162ad334788f32519a8b8f167a14678f266ad42f88d548cf34d021a68127d1e041a7606cf30c5493ecd3d869d7d6f05)
(k 6 9 0x9abc44fc145d95b1709d67a0a2ad05928bb15683948ad27e3608142b3e47430429dd064f8ab1eca34d9452163216334d567727d5b1f))
(br 146
(k 5 9 0x1467bbb440834d4387adcee21536102b795c14568853f8a34d891a7c416870f0e63ccad6ebd)
(br 141
(k 6 9 0x589e33526a45c4d61f0926af142af43c66a5abb4214c321ed328e722449fa1a6e26e186edafce41a739afadc4e6be30c9378a165705)
(k 6 8 0x3b443e4295c148290f4ad7a8520284962769352157aad1da5e88528694a3230cf734e57055b88baf434d633526a5abb55b39)))))
(br 129
(br 103
(k 5 8 0xab15b3b0b521466962ad55d0c414974788d2a482b4d0a1a65f4ed2f222cd2c55b2b)
(br 145
(k 5 7 0x46c6b10a569462f56e9b1365d846962fd9d97b4f13e5ea5e234c32f4f60b12db4d6f2b)
(br 152
(k 6 9 0xed1fa668d312f469555b350b16683cc44ed2c55b250d2222872ad29468439862b5566d58a1456911097cd55a15a5f88b4d1a235dab525e9a8ad2247992895b0ca7883aca0225c89a1aad0abd)
(br 159
(br 149
(k 6 9 0x27617b518e8cd88a53251294455ab516e588931ecc3949590db292365bc742ddfe66c455616278a02ab30d7a8519a2b3114296f05)
(k 6 9 0x5696f2949488a0b1b20a888f728d118e8fd34c8ea0a5466a88a6e4b4f1364a443c157626a94a227b2dc9a8ff8e89b94a22851019a92588888aa2793363a444b194ab55743))
(k 3 4 0x4142f5fb2b17b2f)))))
(br 105
(br 106
(br 123
(k 5 8 0x12f1368925e6d08d2591f5b9033b1125aca923a814b8971625b9569dcfc5bcc4db2b)
(k 6 10 0x47c909472313b48e432b2360838ccfc20e32cf9d89b53d3d4664609758cee564ac98c6c51c8ceefd21e4b99f05))
(br 130
(k 4 5 0x14f2433b12b88a5c0f195a1636cf)
(k 6 11 0x11123a23622246b156bc44a51d1032f4291d5aa4a2b622f70ba4288ba152912352d0a19e858dcd51a23645e5645c879199e855889a92280897c7d174ec38cad2e26c8bcac588d6439b64667a1502fd)))
(br 97
(k 6 10 0x5ea8c51a1e10e8d5d97afd27e4fdfa5d8bd2c50587cac9a93a14655495da147255e84390258a2295bf47b9e2bd4284ad527f28cbb23a8933e0b1b)
(br 93
(k 6 11 0x7b0f146ab458d1afd19a8293158c5593ecd7e8a1cfe42d52a61e28d4751135443bb4429216ac168651c6c7e878c44978f18d88754ab49d8ba2150efd46850e428d2128da426b3342433b40a8dab23)
(k 5 8 0x448fe414ed1fe864985e9ab0f1aa9f10acf3989b224912b5471b))))))
(br 77
(br 97
(br 141
(k 6 9 0x63a3c2ecbf3f0f763c3c3b98e5db3c10af717a67c163a0fe952c4f741523371059f8852ed9f1f1fa0db3133d621594296f3f11e0d35942b3e0b2b)
(br 145
(k 6 9 0x289d4855e96f2f129206bd51c944050e67c44234f625cbb27443a14959499e1e32f21425d2a7b12e3c4de24b1f80a8d7afd)
(k 6 9 0x97bfc7ea22639119fc7c12e638954167eff88825e0ac75b89d234bd0ab88a525ea54699764bac5fb2b27e1ef3197898c45259b89892e850957e9ec2c6628f2de5703)))
(br 118
(br 106
(k 5 8 0x28cb1286287232531f75c2447d2b75bdc5189f47d563ad5e2a59e5dc6c9185dcadd703)
(br 86
(k 6 12 0x1030f7858a7c952f07f1e58e2a2951e4f72fd0e0657e3731078a543c4c23aa8d8e2c57723256246f15ebac3adeecf)
(k 6 8 0x7529f030758db3c31ccf8d8829ef2b75a068f07ba0ac78583a87992cc60613982a45d6b71313a9764c5233ad7aa3)))
(br 90
(br 106
(k 6 9 0x11b23eeb11b256a79ed019fc0c75abc48e027593f13f2b1234fd3e0627dfebb10e1ec6f176875492b1058d8f73f0f72315a95baceed3)
(k 5 8 0x8da0a236819d67588aac2b49f3a8ad46aec24a8daae3a2071b46a0a2a47fa568f9de22d3))
(br 132
(br 106
(k 6 9 0x276ff0de67c7ca18678df531dda72323e4f9771b057d1e4610648a166e4a63eeb12f50dfe4dd4f4f93f3ac75cdc4fd3c6f03)
(br 94
(k 6 8 0x28c6c48e4a8d830ab442c3c28e47017eb4c9281460325a78b718687032462b4855b8858d90f51e4aeb)
(k 6 10 0x246d37ea54cd1039785dc8dfa2ed033ae368d0cf5d92a668a1ab447d2343da6fd46892a87033aceb290b742867a151a46ca1c0ceb1d1465ba4a48cd3255fa40c1dda650e0675cd55ab1)))
(br 55
(k 6 8 0x5195e1aa7367c2c8297a47d2b6abac569aabb0cf8296233cb1568b14a83d2ec80a56956a828e03231ee58a4223c75a8e031f1ee82cad7ad3)
(br 41
(k 6 10 0x256d317a7b9e20bf3f23acf82c6c7b98e27cc73de6220b1b256f767c2c87869af5fa78c8c3dd9e43c4159f2b668af102569aa3d8d59b8578fe8395b3d2a2dc3f90542b3c82abd7aeb)
(k 5 8 0x8582962cd0f7404f18e8bb34ccf58ab41eed340ceb12a58c8d5a40d233ad46bd)))))))
(br 71
(br 117
(br 149
(k 6 9 0x24c94a0a3dddab70abbb606355253b506355110fe2766b25111829eeed11178c5d26cf1aa82892a528891182a4d6ad320a25282c940d2974ec452a13a8da5562c3)
(br 161
(k 6 9 0xd520a2bdaa7d16e42d56530f75b90f47d57090569ed9e4a50513e568eb11222d555ad47b90f5790b5588dc147913a9f67bb45a876a8c938918dc14ee4a888c653ac3)
(k 6 8 0x4a4ed41430d223b55b1b091404ee56c94579466990606d55a25221db1907785a072545d5ad5097418d51396abb5560ed48b554646d250755ac445aa12d5699353b49a9db2546ca5c45871f)))
(br 103
(br 105
(k 6 9 0x80a5463bde4a5ac2c30e3a56c6c78a0282c7c12aab0de9d9289ec9c4ac0c88c146abdd6a1e32f206951114ec15872b)
(br 97
(k 5 7 0x1624eb1c446a2545114ec0c414b150c8292a3c5632b3f8b12858f1b)
(k 6 10 0x9291d5a8a976cac4ad43769055a9fe36ab13a8d8ed216b5558f713a7d2223ca36355ee274afa9e414d54464e5b49ad4258c7a78495e288c164e2d49524f050b2f755bb65703)))
(br 152
(br 97
(k 5 6 0x1030713f8914766f1b0bd4296a21562162558b15ebf52b2b)
(k 6 9 0xf740c76a16c72763b63685a8c939ee14d1726b092d4ed8d888ad606ab095354bd0535597aad928bd156d584911156d55a8d52226aad656d3))
(br 75
(k 5 8 0x156a312b55c0c2de0a42c95c05aa84b4c82a862550514b34e22274d30b12f53a957ed6e56c3)
(k 6 8 0x3b636ab0ed6383c5dac785a8c416362454663b0c88855b5522444f156925808d51ab2542455ad482b0e3e414829aa5ec94889aa7ba0ab530e56d3)))))
(br 143
(br 65
(br 117
(k 6 7 0x4e91ac3186769ec92a223b686ad0f1768bd3b6728887727c56af64aa31095d8a1c2454aba9cbb55621276aac84b4d46d5)
(k 6 11 0x7e96ec307b5196ed31462b43ec44d55d9113f58630c3562e3f5250893f902d59da8c92986b769cfc618ad12a2c5fa6a95b4315a7b5d93b69b3c7e946495111020f69546962fd1177e8a384b557723))
(br 53
(br 81
(k 6 10 0x5452d29ed318e8d86ad3da661a24768b53b61653da6618d34b8bb34cc344cfc618c31fa9f1aa619ecff5d85e95a53e02fd3c5a723222589aa12256b5492af5a624a6f2529a9da3b672889dd86eb)
(br 97
(k 3 5 0x678f6ab0cf55bf4b7)
(k 6 10 0x1da5a9fc738daac1564253e8933e36445050b58895b3f0b58db3c0f7115aa12eba185abc446962ad1024251a58bf425c9f84b5646bb1422c48d5691b5590910a6a90956cbd2e24a9d25d6ed3)))
(br 117
(k 6 12 0x4d4618d330d5616abb34cc33dc445d911559a6ad1435d8d355b540eb259482044485713d0a7555ad48c8bb5ab0e220ea917689ac6c619db3915980c957a3b44895ad32edaaa3)
(br 105
(k 6 8 0x296adaac564c355c6c48e4a8490561adc564f685a3649480d3cc321261a5c88a26b64442f4c3adbf646a3)
(br 97
(k 5 7 0x7b0f6a306d7eaec3d8ab25a9fa5dfa5bcac76a0a444ed293059f882aed9f1b)
(k 6 9 0x1ed6a8483560a78ad6562131b3983c51a58ab4d529e35612fd91aec5aa9e768ed24e9729e93a26b62d5093b48283da447576cfe361aa3daee46a3))))))
(br 149
(br 65
(br 91
(k 4 6 0x7ba0ad31a725206ed097829a6c3)
(br 106
(k 6 9 0xed75a5c81aac0f767c5d2ed31da3b67e1d7173b61e24c69a559e2c4a937876ac52ebb20a5d9396987bc2cd33ae4a34c6792ebb3ae2eaf)
(br 86
(k 6 9 0xd30b1a288d176fd3ae6b171517b9e29492740c67baccd8897a34c2fc8c69a06cf58c947598e5593522233e869524a4aac576ed)
(k 6 8 0x3fd62bb13acf2ac788eb24ecf4fe0ac30af3e8cf31dda152bb31c97275867b0b16988d0d342ac57645d560bb3da544bac586fd))))
(br 91
(k 5 7 0x206559236990575c9481956415d6ed105548ed41542c3)
(br 85
(br 106
(k 5 8 0x127319594d5a69524c988d3679114d52f170f74692e1764b94d26b51112c4cf818cf4c5eeed)
(k 6 8 0xb51da40d6a61aec6196a970f26993f43c58e2e2b30561b3e36850858b986fd078b4d2a498bb50d1b2364b91b67b4e2e2868dc747fa03352364fd1b819a7115a8931774346c67c0ddaad))
(br 93
(br 106
(k 5 8 0x13f3dca5053ac54b3c8b9da5887b2349798d6a970b13a84d56b033b59e8b927495174760a9f)
(k 6 7 0x1da9f12e4153eb522258867c6c9782a142362e88a5212e8558bf44b92753c889daeb468950b53ab352622e9733d62ad))
(k 6 9 0x1113b5351da970f625cb516aad12ed50b51daa96abad9e930b14d5113f4508cf8bb552ed31fa1ec428d34abf52ec3)))))
(k 6 11 0x11216f3133da73b06ac24ed81aac15e33dee81c94ed55876abd6e2dda64948ba25470b069af64a0bd2ae86ed0a35ec955a143278fe45d9eab0fe1fda6a308cce5da466128babdaaeb))))))
(br 94
(br 83
(br 117
(k 5 7 0x242f328c10fa1adcf390c1427546214a34d80e72b7ba143fa1e81a756f25)
(k 6 10 0x1352dc424fe23def2522efd55947030fe274873ddfa26a2764b2351b0c3588493a6b4152e57823d564da948fc8dee15f2325d46f3))
(br 77
(br 97
(k 6 9 0x43c52c0c47c9aa3f239c92329f0392a8c4ada67ba06f321e1ac51d0e46274959590f0a5a5646c734cf72a69aa8e3efd)
(br 132
(k 6 10 0x12f26a81c8c85a068f24679a1649607312060cf42cd5e64d5fa1a68540daa26a7bc8c9891f0392cdc52c929ab21858af3dde62b45195b3516e2be4685a6b257591d16f2581d0c4bd5a8e9fa6aa4b1f)
(br 146
(k 6 10 0x90a0a4858e579470b1394848fcfdeef306f47a1e0db3f19e390a39f9be3e1ad311463dca337c7e46d32164fc7b93f579868616e6b95842b3c79b4c4fcdea38fbaca7a7e7b83590f3148da703)
(k 4 6 0xb70d57bbcc28e3e27f1f20b2b799aad3))))
(br 71
(br 97
(k 6 8 0xa3089ada744b8fe81825eb71f40d3a7b08fbf546798adc7da61a72581aac4b8fd1fa7f5284bd6c144fe7ea953b2b)
(k 6 9 0x25c24a25d2784b1d4aa340c5798e7b857a55053dca33e895b1cdef324a3e8359be3e20a7d0f72d867c15524b84aa0a974e9be56d3))
(br 143
(br 97
(k 5 7 0xc7328d33bcd52b05d4bbcc3f98e2944a94aab135ada467b12d9abaceea3)
(br 85
(k 6 8 0x3548bbf505494297094fd4649c20d473f3dde628c4c5e6951e651882a256e6b6993508351c95d661)
(br 81
(k 6 10 0x1ac9f92524b0924a849ad8f0b06aa729292593d6cf613b988d59f9ed0642d3f48c4247d85a5cd6d326a26a919de4aeb)
(k 5 8 0x4badceb1fa6a8eb20a8315b3acde4fd414d55a6b7984e92f051aa4e9ad6ed3))))
(br 149
(br 65
(k 6 8 0x1a6ad2072535469c5c79852ade4a25dab210d39293315f257986995e61cd5fa2bc57b4daa951aa274d318e75a873f0c23eabde705)
(k 5 7 0x24ec73ac7e9aa33de65bb4c7eb0c3dcd3358672173fa186b2544ab4e62ab))
(k 5 8 0xd340c18e9f79a066b13f42606ab07fa954633d3f2be0b0b057c9546eb))))))
(br 106
(br 129
(br 77
(k 5 9 0x1230bb4f91f4f11d9fd0c90a4648d3e1d49f8e89fc951d484f725ebb34cdab5)
(br 149
(k 6 10 0x16e55a1e2dd3e484f767a0c304d3679ac305566999e8f1064996e2dc976987733c9f5d9f418ca1b3d760f29091b43559a6304f7216cf11d67b4d1eb5)
(k 5 6 0x496122d582ab0fa45d1d42d6acf07f2821b4b560a3d5737)))
(br 79
(br 121
(k 6 8 0xbb49c99a4e255763f5471f09aaad2e7b8f726d5f2b0a5a821ccd5560c143a9d771723e5393d47656256af2ed3721)
(k 6 8 0x242a1846c86464d818ca3448a3415218ccce3e26c35cf49e9fa9524e4d90f4cd1b050fa1b53646c8656bb))
(br 74
(k 6 9 0x1565d9a71f12384a6c3f457922a0bcd565747ea45415d85192155c7da717041936f35788ba5c67abd5615a5798c2bcfa8d26c57bf5764d52510f9a8a192a0b5d22f3d0ab8bbf5a72b)
(k 6 10 0x6b42ca311f4b94621d3714f90a7aa147c6b20a48def2b53b4c25d5e106a502abf506a38f9432953f27a51c8d4ebb))))
(br 130
(br 99
(br 78
(k 6 8 0x60a4c929828fa8c16f2b60b4c106a11ac8f16e529f656f306b60835d2c2333360d6e3e4d88f16e970754e51e1753941b0656c3)
(k 5 8 0x256f324a888d330d832d12523ac18583063a23cc12de5b2b619450b711f4595c75e6a5))
(br 84
(br 136
(k 5 9 0x2dca3adc7c8faec8fb4c93a7ef30ff3d94a698b756d8667cac14e59083aea7a7d23e56eb)
(k 6 9 0x29c53b0ceb22f39043d1f529d6c395adc4cccf8f88e88326e831f9f867cdc9f99f1f90867ce4a289716eeb33eba7d0973aeba9d10a3dcd32ec7656f3))
(br 79
(k 6 9 0x12b232a3029cff2b5293346b0422e8f47c235565dcad830b0a7486861f48f16a4e91ac10e6b795bac9393f11b3349e3e27e679831f29e4213a75a9c2bcfa0f23e98c8d5ab3e56f3)
(br 74
(br 149
(k 6 10 0x9d75b0c6199ed30b1a7e57d752d5d89d0979693a8f61c444e92e25d9e57861a5c47bac90a7acf69bcc7588d579a625aa5235764cca111e3f92e9d21f3d11e8fcb586c1)
(k 5 6 0x50dd72526e33e3ef30d32ec3bb0e3ec111e60976859a717))
(k 2 3 0x51aecd3)))))
(br 126
(br 82
(br 129
(k 6 11 0x289575960a3c9b11f3319e9b8bb959f433cab47c5c4bca7a6c3592a8f95b0c508da4fc36b049d358c333cf233c60aed0ea7)
(br 99
(k 5 7 0x2129b4ac9aa126789328e2f0b04d49547c5e56c310b8b8c312a7ba3e56f3)
(k 6 9 0x6181de3e53aed3f350955d89561cac0a38faac25c7f4acad86041a866a951acb68a2a5656424d612b5941c7c43a9d7717)))
(br 136
(k 6 10 0x4ad0313d95831de6235774f9a8ab19e60aee8b1726a9585dd162e0f2551944fd561a63cd2cab67a143c8d643a3606a709b4ae063dd5226ac72a53a2069b0cf3062e9ac7c2acf62751e60cad2ac3)
(br 142
(k 5 8 0x13f3518e4f96e9d0bb1865daa46194f03979ee8d1a654853b3e0611f172058e85)
(br 70
(k 6 12 0xbb0f243a3ea72470921e47d5281b0c5d8a71868f3c8d330c47aac8faed0e07f2bcd32eecea1a0c6197669c7c61a3d2a10e84aeca7a7ed30a769b3cd717)
(k 5 6 0x3cb3c47d1234d1f9f850aecc39191718669c7d9e95)))))
(br 142
(br 82
(br 99
(k 5 8 0x30c619265bbcc6191751c7c1258bc2d464ade64ad868f18640c7bb3e4a9b)
(br 129
(k 6 8 0xf322217c9f7991e9b0f327e97a42a75d8a767d0c25ead30576444b70be47bccc1618a92d4a7182c34959f2b)
(k 5 8 0x5dbcc92a8c1094b9eecf79890b04a312153936f35da7c45d4625647975e627ea33de22a9)))
(br 90
(k 6 9 0xa75da4aa327e4bbcc484a3858a35d8bb4ad0b1768d26de69f1e61564dbcdee25e889367551aa43dd526984f91e754d93f304cfa18c3182ab1fc9f0d353b3c988d32ad8234cf767a3e5703)
(k 6 12 0x1153526c5d9565ba5e4792567cac22982126469145d1e59f4305d11ef7559b43dca308b039290328e6a9f0751eed34793628c9b4f8d33cd6ec71e65d94626deea9)))
(br 90
(br 146
(k 6 9 0xcf3ac538eb479b45da4e1471f75833cba959592734e2e19e8f1a6a71a66793e1568f26cda751d68181c44619765184ad866d29c28cfe770da9b81851aed3ea5)
(k 5 8 0x1398f92f5692b12b859d69f60cd426e167589b54875b3cab2eca9186558eb67a565711))
(k 6 9 0x859e675b3c95aec9f1273dde62dda65db1c3e93327c679566d53c0c9891e2eccfa18ab2ec9b3693e1033fb3c95a3ebb4a87991f85a8cbb24681a6d8ea5)))))))))))
(br 125
(br 86
(br 99
(br 102
(br 136
(br 146
(k 6 7 0x11f2bc4393f558af26d326d0fe479332655e7b0a31ed5e2bd133f88faad5f0c236a6536a51564d51915e1c50f43419432971348d36cf)
(br 140
(k 6 10 0x1ec4baac418c94ab3c9f8f64cd2e254a1a0d1367cd436843ccd2e23cf625c9b23c7b2be8704eccd3f9aa8a1e65a8367b54489453092d26e26a5)
(br 152
(br 137
(k 4 7 0x12d14a136c93a8a2dbd328f47ca390652d36cf)
(k 6 10 0x9143aac4cd0ea30da455329b1454d63e21c91a069b3f88725c9b679c42947999e7b2ac962ac7ba791f33d362665329ef343a540791450f5d8f8874787526cfe2443f6c64b1fa87246a1a6d9e83))
(br 134
(k 5 7 0x26c9bc8d3927e7c88344d9f3508329f134b8834d5f22bd4f9189544c9a963a1a0d9f2d)
(k 6 9 0xa99bc546783daa66644c67cde47450d2488973893f25ca533cb20cf89b56ba0f69933d532d12e679061e6a533e6e25c559e6a510648b3e2735)))))
(br 124
(k 6 8 0xa52375519220c41c8e5a19f2d8da730d1e62447119ea99cc5418c7faac4db3e36798679ff1b15667c4e8735)
(br 126
(br 100
(k 6 8 0x9192579a2c8a8716783f94c6723e67c96469b23e4588fa1e461c4f64954a2849ad449ad0512a31199f9196789ac250d466465062a83)
(k 6 10 0x1bc98a4b2327e4352e679415662a1413aa4a8aa0e4621c8b246a1a5c8f28c27f23a1a0e6ab11359883c85d9468948e82accc52a2baa9963590da225234ad064aa5))
(br 134
(br 106
(k 6 11 0x1171564387b21d9f353fc9a9fe631160eacf4dc8c918cf9ac0c3f847cd5162629cb3d37130de7fa8c4e551464ba1fd9223c3db3c9f8b1cac7b67d0e6a2872d7f87b50e4683)
(br 100
(k 5 9 0x9ac6422c8f1eccf9ac6d250a39f99e07545942a38ace48ca6a1e49c9067f4d91b458891ed4731)
(k 6 8 0x8dc8e8619e3fc8ea220d1b08367c9433ce2418cf92d0eb219f2519e47c6c244da4fd2e20c8767d0e6ab1)))
(br 138
(br 106
(k 6 8 0x13113357e6228d3344e73711193266210719a09b41ed4621c7b0c9989d47f4d92d0de3fcfd06a911320e621eca7a7e872accfb0822e261ec8b38d847f35)
(k 6 9 0x11349495106a924a4a8a989b4663695a084dc6cf39aa9422c45c951b282f33684391f1b9aac451a7e2855e4588723c9522c21ce23a8f69b8d854d3fb2a829592845cc5e6c9))
(k 6 8 0x588999e6919ece2d514a33c58d65ab2516233d598d8cf1eca57981ee6250a9421d4a48d2eb1a182ae826112e25c8da2cda67ac44b9fe679313d9c5ab35))))))
(br 137
(br 134
(br 103
(k 5 8 0x4e5032bd5150cab25a1aa88cb4ca51454cb57a8a8a8c4418c8d9a9159cd1e369b)
(k 6 9 0x272a31164d9fc5491a8589a91585a45160879ac544964ef9418a3af4c91f28aa648ad3d368f27210b51d2c2c4bd4ba974396bfc9189ace51b8a925277394d5f2af))
(br 138
(br 77
(k 6 9 0x4c4509321fd9f6108f33d23a3c94a3a9e294649328f3fd161aa529b46aaa535968993255f391534d63e4e68e282f94d66f1b)
(br 65
(k 5 9 0x21d1a9695ea909146cd45ea4f250448da8725a84916919a88710e48cb552d51274d69ef3)
(br 69
(k 4 5 0x1fc46e6eaf2728dbfc4de6a2736f4de168f)
(k 6 10 0x1393cc7c8875492d46e6b1f0d5969824d636ff232354bd3255221260c9df2276a52668fa1e6a424c14d6168f08d9a93585abc2948dbfcd63f89ac7c8dbfd0eab))))
(br 146
(k 6 10 0x23e2449b2968f5d26b2740c2648930451936a5478ab1ee91a1ca526e3e57851d4348aac7ba6d9f1111b8fa8628f3940d36304af0c68f95ea32ae4ef9)
(br 106
(k 6 10 0xab2727ba6c8b25a8948c3fd16a512210691558a5cb51b4db3c4d5125752723303529350919aaac9b67c2440d274a848a6d9e48c4890e891394d916a510e559394db3e6b01)
(k 5 8 0x3cc919fe79c049894b4cc4b99f2d08b2951e6788357bce0335)))))
(br 81
(br 87
(br 138
(k 6 8 0x19c93a0c49c9e33a1c9394b8092a234e25717a3d9253f6766b0f9aa925938c92f6322cf191e7019accc232aacee7e43495ac937496970b)
(br 82
(k 4 6 0x96c05190958cbb493a02fd13b9ca4f25)
(k 6 12 0x4451917b014944d8fd4251146438c346497b014967e7b05664f3524e3dc959223284cd51146a2449d256492576893bf493cb484a4f255eb0493a6a0aaacc9e4af9)))
(br 127
(k 6 9 0x554555f28cbb49c9352724e63ef9b6c54a1c344fe2a24693c3686435192669fc55aa4553388a0c84a2a8c898d0e1a234ab21a8a94a435367588a54444c986891cb5355e89cc345d4c65ecd5ab01)
(br 82
(br 128
(k 5 9 0x50443943a7cd44266b0b09ac7d0e11747e6b7515e9efd0bd4d4f98fa6c929f327)
(br 146
(k 5 8 0x11f23efd23f0909f8aa121ac6f23e321628f7ecec6090b504f95663f270c21863e9b)
(k 6 8 0x26b311319ac247697a4b4bd9d8912c53b9ac644b6124d6222770b49c9b8a9fb37091306128891124e4d8f385c5437a3e47caefd988559e74f26d27282488fd60cee3295)))
(br 132
(br 77
(k 3 3 0x1aa9712e8f)
(k 6 10 0x3e492ac453e2a8d21aa2a6a8a87b92af44ee164695993b549390d3e51a49449e2af9588c1455255e83ce8e91a77192770b10d496b3276a9f449d158f8f93548a90392c45121fb4f1fa6ac7d2e87))
(k 6 8 0x24a9ab548d86f9f8bd60c5424ab1354df0d22a23660d664af92321070da89157c91f0f960d664aed125889924e5233deba3de6a7c87cc945ec051e9b)))))
(br 123
(br 65
(k 6 8 0x10d445aa6d1638f9ec3b6868ca22cf232286cf868a1b3e22af21a9289abf4889632511a4db56ba35448ea2a1c960709)
(k 6 10 0x80a1214d5f230d54943fa9606ab099222769ee624449a925889db316791b0f725109a1c040d528a7ccf988bd8494e46444ed48c809234ed1192a96069b))
(br 88
(br 127
(k 4 6 0x4584890f435594c54e324650d0976ac268683)
(br 82
(k 5 6 0x21e1253119929fa8abcc10ecf123989fd2a49c79a1e4abb)
(br 132
(k 6 9 0x4aa5cab1378aa2c23e4a11e67cd5aa45525798d51f335496868309dc9515458fd45450e32d515d455039d8c193c95067d1563cd060ca6a88b4a94c49d334fa3e834b92526ad53f479aed9e87)
(k 4 5 0x4943faac50d25868f33062a83))))
(br 74
(br 172
(br 121
(k 5 7 0x10b8aa2280a94af1aa8aa6a49d15808912964b09)
(k 6 11 0x859faa52bcbb0cf8da6c24b33456167e91b237234d8a59395e2369b1768da4693a4b431aa80a4b338494c45536112872f48ab3d5e2448aa4b11304a19fa2f4c992c061283))
(k 6 10 0x12260c6450c99bce3233d33888831192366641bce2aaf2228abfc29892c8c92ccd033d85eabc4ba065749791a6c52aee8627c9f9414fa1caf79c2409f989fe9ba187f8188aa0222e22a52bde74b))
(br 67
(br 172
(br 65
(k 6 8 0x11f0d667a6633c4451a54cce2aaf0f992925808bb86879a66af8ac9c47d2e5d9351437cc964e2228d4d479c9e2b09)
(k 6 10 0x24a80a6c1378db3d1f4d88aa6c22636a1aee126323e8487f26e4624a52cc44fc54b3e631b49d09a190b24eab9994c32511295fa4c44d69e718a9353f44ce6a93c560249e4af3))
(k 5 8 0x13747d27286ff27ea7a3e7f9165340c2c2714c452c962a28b258893149e02f3))
(k 5 9 0x57c941ff33889fa8d901494af79a2c929271e701529febb0f94c91b3191146c52c96069b))))))))
(br 93
(br 127
(br 124
(k 6 9 0x14646cc71522a14646ea72d23715b6a6c18d2a1bd462972d43451a228dc550ea92564bcc7270404c71f5186728e2224c80a2263978669c41c6aa9529e3735)
(br 94
(k 6 10 0x13f54c43a6a85a2e63150a34bd0798c3496a1a217316aa6b090a3589231473f8389faa73d8d831c8c9fa8e5f1927a2a72d0af3886343cd65f01)
(br 134
(k 5 8 0xb128c1d4eb1d6cd95c44b5946d509b49887266472f09327e878c849a5496a72a29299fa0e1707)
(k 6 10 0x4650119b1120223614ea383ca431a7b11048a35464451b43cd62a45443c65da135988a720e828713f43c6422c98a5e22e7b3f43c45aaa9))))
(br 134
(br 87
(k 5 6 0x8d12a9912ebd12f4c97b23030a551a10f435ea0c438f96690128a75c452a93)
(br 117
(k 6 9 0x38aac5e848a0d564ca9c81923a192351820ed71183a1c918a2d462e1627993888c0c8b94c48d33430ca53a8c21e228bc1e7e7f07f45ca64d41c4c72b0879f93f41c8e86cf)
(br 102
(br 103
(k 6 7 0x126a1be4319267713643c94a39119f89b21e8626e0e830717c91b237316a89325a3c9d49921e2295)
(k 6 9 0x10e6d9faac439369912f4588b4b8da10f3f4192721e4ab110e236879a9270e31b4bcde25f352c684d0c4a907273fbe44388bcfcde1332345c5393643cfc4ac9cfe2c4990da83a1e5ed5))
(br 132
(k 6 8 0x3fd0c9fcd45e9622250f2327e2c6470720e24e7fa184c9fd3641d0ef904baf493a65221015ea5cf94d84ca250143cbc46c92ac42f6032f4d9070e280cbd0ecf)
(k 6 9 0x589d49953c439074c92546cdf3f0b12645897a4c99606132a78dcbc4fe4a4be0245483cb53f46d2acf24a3e5063e4fe3e65f27)))))
(br 106
(br 132
(k 6 9 0x10113f50d2faec9466a5f350973ac872784391275c94fe9514e43891a6ceb21e5e56444d4c4dc8e3e1372312243a24de2169aa1c4892558a6d9ebd)
(br 117
(k 6 9 0x5554c645494133d7b1524a9ea8a1fccf9693f0e2cf9584fe4acd4bc678cd9f8929b65e7727e494fe19c7967a560625e871263a8a727a8cd447543cfd5311)
(k 6 8 0x85a544555227f155ea6c10e9524abd8089552c9c81896b3c53a461fc8746d2b1720e4bd0e58cfe24a8710e9567c0e22cd)))
(br 85
(br 102
(k 6 8 0x4449a9fa1fc4399e9588c5c1fe821fc8c962cf9a836a1c369d67f15138ac6a7b3e2303088a373538888cd63e14346ce3356792b2631747ca1c9cfef9)
(k 6 8 0x93c95f22243fa3ef943c244b8ce254a33b90e2130324ef93f89567a9433d277c915111222879fc960607ca8e4a7f15392b3e2e1062991151be63eeb))
(br 141
(br 102
(k 5 7 0x10e1b436cd4de67c0c88a5426c554de579c65a0e24a94e8733e6af9)
(br 132
(k 5 7 0x12514a67cd424aa53fa54aa87f26c679c4489628792be433ec624acf2250ebd)
(k 6 9 0x3f53522e9519ea9246bd0953f89ecfd2f8197a1fdf233c4caa49fa5f0308e91af433dda47ccf92be537310de3e4fe1f24a9fd4a40c1bd1f92be50e1269509392be55f27)))
(k 6 9 0x2f4958f3153079fc5497c0c7cc9c839e6246fd1268bc552a548c15e8bd2564eaf24a45443c95f225491bf515287354957b09))))))
(br 103
(br 117
(br 134
(br 88
(k 6 8 0x18c7f1359c935466220e29724695931969fe86832364e49c99b4319a3fc6e6a46d2b8892d46e469b)
(k 6 10 0xee4d4c628ef909544e8eed12b54c44334e280a0651e27353d8889138daa44793f3d8af8dcd526b5097a38a725caf9a842d0d061524bd1c11398c6d0a4b91354cd4a1c8d36bd))
(br 124
(br 141
(k 5 8 0xee9b1564d94c454ed4d4cd558cd1254d50a668dd366325a92a2a4bca3c4e6a4d59a93)
(k 6 10 0x84a2a9b24c7689cc4e6a92a2a24b1345517a987f9ba3c44d119aa5a26e4a9d09aad62658889cd54325a9ac459aab))
(br 94
(k 4 5 0x1011370913584a2b1b04ba6e12d5)
(br 84
(k 5 7 0x9ac6d010b54d48d93b456691324dab110cd45c66cd63715)
(br 129
(k 5 8 0x66c44ed03fc95358884a99b118ca747692533622ab092d0c66cd6224d52584a32d5)
(k 6 7 0x1ab151ab1122235633170c64989d46d920f28323709455633509ac6e2a3b63232464cd6023548ac6c668976acac24e6a545458cc5e2295))))))
(br 87
(br 65
(k 4 7 0x7ea12bd0f74553e4a8655ec344f99a9d)
(k 6 12 0xa92f48dbe4115649f21fc7b88b35523e5114a93e1ee4ac8cf344d7a9b26a4e91145488b352a44c8a871137b0a328ba566588b355213566a75f23dc32466be4e212acd88c6e1a93))
(br 129
(br 85
(k 5 8 0x22a6a9da1fe6b13294226779a8ce4c488a2a8b8d5446273526a88c94fecd)
(k 6 9 0x3544ec87929ab091432749e2f52f1309ecd097d3c25f3564a1e1253c236c99a9f2236c988a1d9a222cd0fe54a1c9d22a76b043695213b192349e1949d33b262693))
(br 123
(k 6 8 0x11b86c4c1aaa53352a4fa0c84845e22950c986a22a9668cd45d0d89a4c4f89520ca1a3713868356132344d7a9b)
(br 75
(k 6 9 0x21abd294869f21aa835ec2412b41ac61a20cab0c6499070d7cb3484a2644de644d274b0fd2ad2a5e8870f33f506bd3e61226af9898a90e254be59b33)
(k 6 9 0x2261f30944c44513548898e3357cb352615227cf9589153252a9b21a09343c949bc55f3090184ee9b8689322a9b7cc4cff1b))))))
(br 87
(br 94
(br 81
(k 6 8 0xfd1831920241cf93ae1b4b2124949abfe021eceb86984808f645c7ed049b9ff015286b42d1760879cf50d495f3271077f89f9c49f91d4f2021ed230d2b87545d1f15)
(br 65
(k 6 8 0x20e49ceba1c34939fa24a618489ad0d251239abfe021fa970acc0686eb41e1a6522a2a43cd612e8c140561a7c56664f48bc4e4e8f)
(k 6 10 0x10d0a78dbcc3587b539193f4404caf722a49484cbe3226f152a63733298eb22b251194d62a54c6e26515151152b94f1b79a2c7592a7b91b4544bcbc85a5432bde467984563679a2e269b)))
(br 102
(br 124
(k 5 7 0x11546c8a88db266a4d49ac6c46e4649c36a27109ea1a994d92d25447c55520e2873ce6b11)
(br 84
(k 6 9 0xa0a3286879943418ab244190e27f45455353ccf60c23a8e28b26d320e33513a145fe25d17144f332cfc23c79a5665b0c552711)
(k 6 8 0x13511ba0bf5192362651f110713a84da17134c83da851164c3452826c9395a1a992323f9193cc832329395a962295)))
(br 100
(br 84
(k 5 6 0x83ca5191eefd093439ee236f989c344588f419261171b3ce2715)
(br 79
(k 5 6 0x1351277cc94ff1237e9019a89320c8b8a2a392a7426c835094588851c9c7ec56030d)
(k 6 9 0x26b0d119769397e9354a4f346c8f8a92511e4f5ff157c88d9854b2269f9f33905d155468981feb2a2a7efd80c561a8b)))
(k 6 9 0x11a1d4f352a544688ac2d193f54a234456220b2fd46682a54a93f170ed05751c551a45449c964ef9))))
(br 102
(br 124
(k 6 8 0x934d49a9c4758f34b93551c7c3ad034d89aac64e8f089d0c50ce31146e6a286b15854193bfc4b493c36867988f106898e2a39c881c456a7f)
(br 134
(k 5 8 0x1fce2d50712066d9f92e23cff75c443fc93a2a50e7e7f368a724f134b87f26a4fe328da2dd6b1)
(k 6 7 0x4bc449a92a7e88f1fc9588c5c9a9256a94a7e941354478ff358a8eb21c8f16a2c92527f31369fe2303)))
(br 94
(br 127
(k 5 7 0x4cc424f99990d93a8ceb22a1173d0e2a322b139a9f31b)
(br 117
(k 5 8 0xf942453c3441a363392e2033551c7c5aca38a851a6a7126e4a28e3624b0923693c36869f)
(k 6 10 0xa325c44e6a25c898084fd1f29a5d63090f7438a31e6978f93546d03206f72b27bc9c3188b85c4d1e912067b9033dd2e9b0f34b8608c27751842e268b22697206f71f249c80bde2e81a8d1ea5)))
(k 6 8 0x10b3f4799fd4b171d628cf752c0c2beaaa8e2a24f1507f93c95224b43f83f93f5993c95d64953d23449d46899fd4af9)))))))
(br 80
(br 99
(br 126
(br 82
(br 97
(k 5 7 0xa4a3482a3c4d63e5790126b1f479014dd8c29292b351ec9)
(br 121
(k 5 7 0x27266a2a7f24a98c2c669475260aab27298a6abb)
(k 6 12 0x4faec8d9365dc8c989359b895c2c5dc652a22a8ba3ecd22b05a490911f45ede5315e8299c859368f48c66a4ea59ef439294b11f55bde027306699d7703)))
(br 102
(br 100
(k 5 7 0x27656e6a5da240caaf92c8c28e7e57a825063222ebb1412eabe9315)
(k 6 12 0x25679c949524a4569ebb24a4549546cd42476592a2a21b2b263152b692aee6ab1106495e64b89c8619068d26441a065679977498ac14799363dd063cc98a3283589351e60bb3f41c5556d5))
(br 132
(k 5 7 0x9aa3430592f72c42ecf33b85da08b125e6a9512e51d8305)
(br 97
(k 6 11 0x1233042828aac4c9416564151594db449592455233265222b4fa0a0a7d092d1c3de4b239484ea5e6a3dd15305921828fcacbb82d14255620713a8a3254f746d1d23948f71ee8d2c66b31)
(k 5 10 0x23448deed527e46525414c96087d9183cd2a551e6519f62a4164e1ef2311a64b068aaf)))))
(br 106
(br 134
(k 6 7 0x33c7d116ff03ea2d92454f741b343a9923dd061928711b3de62754daa48d91327ecd8a9134488dc4c41b359eab)
(k 6 9 0x9b23220ca90baab9cb359e234ff60c1422d6221c2250e48a8c4d88b46e2652aac28e92c14688590b95883326328b10e28e7e26e36a91061cc33a0e5630e674fd1b9c87f79aad9b15))
(br 102
(br 121
(br 130
(k 5 6 0x14d9f1b19f210cf54899d3e6b1510b0e67f5290b1fd9f25)
(k 6 10 0x14708f58992652833513f15f25858b0a4b2742d6213b90a575908fafa7e2a69f312569395349648832a50ba09391c446cc42a91a52d866b15))
(br 146
(k 6 9 0x2ec9922a8c820d9e8f9582fa644cb3d76b10bb4c89b47a9409b5da644da3d4a26c58a3d9f05049cfe42536bb0e645936af4c91533ca54788aabc4649b57a2546c9)
(k 6 10 0x192679f93542d1957c548ac1464844a34b1112c916233d1764a3c4da662a45442cd49914645445b3d1ec98689930c9597611f199cc548c936a50c347b3e0b1b)))
(br 134
(k 6 9 0x2743b8c92eca6479462bcc3958b10a3c9df264a8d3b251322c499324da11ec3679092449aac448be461946c94e8bb22661be426c8f61b3e0b1b)
(br 130
(k 6 9 0xc114af31192963633d1519f1922a67d74574fea5799f41f2a305d98263a3c663644d092424cd2b8adb433e9ea3c65e68d0a3928cf8d92525c49e4a49ec2a7be461b3de60ba7faac8cb0d829d)
(k 5 9 0x9b23c1ad1ac108f3051b1b02576dacc2cfa0ba4798298a5653d478cdb51af3))))))
(br 93
(br 134
(br 81
(br 127
(k 5 7 0x4fc848a79fcbc4143f94e4aca67e1c49529cc707)
(k 6 11 0x82b3424c8d2abac4ba734f2524892766882b35361dc9711b4960a6f619054942048d1de523fc1dd73f08d324994d9052659a29c204c93b652829dc829bd1b618f90c34bca4b694e27a66132f))
(br 76
(br 131
(k 6 9 0x56475bb40feeb4252b2928a66c147599a26d6a514eb4860a30c90a52eb0e6af4ad0c42652272cd64bf4579fe15e731169fa0d9b0b)
(br 151
(k 5 7 0xaca8aaf12e7cc243f95e18d2f27192fd212579fa3e6da9b)
(k 6 9 0xaf33466bac9b19a57c2c4f95f2718627c7f75a121cc7f5793f4dd0c648c342448d2aaf94bf4669861cd5e4d92727f2319b472f8cd30d4f1b)))
(br 66
(k 6 9 0x25f292c4978c38b9561b461be60a26a4d536cd30d9f1b1da3acf93b62e106cd30cf93b59e1fc7fac4cf30e523fc8db0e0b07)
(k 6 9 0x18657909212af94a545891564b341634724258c8d2f3a857b0c58b3476bae2e4548d18630e124fc258c74375a5484986b59488d95ec34240c69b22a8364b359f07))))
(br 126
(br 129
(k 5 6 0x13258a6c8da9420498c6e5ec32468a9561be36cd)
(br 139
(k 6 7 0x4bd052546091b5285892b4f57c9c608b19dcc18f852a049557b0c11657a068a15ea555883d2636cd)
(k 6 9 0xc32bc8da453120a425024255625484cf45262b058da7c5296249e0a0672bd8683c1552334c32bc2ae6a42e0b4513548d5f2920a27e6a05897e633515f2938c6d2b2b)))
(br 118
(br 141
(br 146
(k 5 8 0x9f19ecd19ec324e7f0949573f12acf6185f12661b3d9a71039be49fafa8e9b)
(br 140
(k 4 5 0x28c95a4291882bfd3e85)
(k 6 11 0x8192ac326aff24e295fea2c149f84cc8ca57fc844a86793e3b8be859a8538994abfca53f89513251a9d1a4d87cd942664230c9b7cd1493937150771b43993f5f42cd4e331)))
(br 131
(k 5 6 0x95a63150f94d91785c948195e24b03618b1c5c92c0dd7290b0ca62aff)
(k 6 11 0x4a5051d71712e255d7191054a62e5844dc0d0590a6457813e6395d0dd62049f2ae4e294af858f925f2140d36129117a2a065e204ab9fbad472525290a0a10ba2c8505a187f22e55c9c4fc2e4ac1)))
(br 102
(k 6 11 0x5050349433e3679cd41419f95f2128e4a13693a663645e0e4fc8dc5de715132495e63fe0e133490638dc962e157250893784da64be67c6e0705)
(br 130
(br 70
(k 6 11 0x3ad0911984bcc4ad43a2a32c124213e97c85196088a9f2994663619e7cc6d1979db47f94a3e61203b8df598db0ceb2363e5e7090a78da0eff228c13ccad92b1b12946e567fc1ec73d)
(k 6 10 0x9292b4a4a533d218d9e63ceba7d1321e69f0fa49caa549748a1d6731d6810a71325f8d8a983bfd6a27c6d26c4668679a0e27c4a9dc9b8dd8d4b3d))
(k 6 10 0x2944d67b093e44d67a09f4d8ff85ac4fa06b4693d3fd3e4ab042551a4d5179ec6c4667b072424a8f927b178dbcd4b15))))))
(br 97
(br 84
(br 126
(br 87
(k 4 4 0x33491bdc324959ee8aa7)
(k 6 11 0x499354163e3254ea32062ae7e0cb3f4999c4d4ed09fcae8b054ba7424ca73984a53527ac69127ef314553b25463342ed6c4fcbe9333c6c4d50593a4646494c344d61ac9273059f886a363acd662f7))
(br 121
(k 5 7 0x23623ec966c5493a7e579274e88d05d4499ecd4663705)
(br 131
(k 6 10 0x872544aa8cea7c9930d0cd64c5446e7a8c92b2561c4a3216530328b1b8693f4ae2aed21a15f3f27b1b0f649bae5621b5907b2748d2154eff11a4ea4e7305)
(k 6 10 0x4ae7b0519e6492b0cf3f122a78cbb429c9f0d05d52e75949da4643dcf70d649058090d20a76a4429dda4559ac98d8a720a1d61ab511564893236a782b3672a3))))
(br 74
(br 126
(k 6 11 0x8f3a89395c0c489e629e5621c8f9385389347cac9140606405ee7310560a8c76a0a5890e212b14ea5c7989ac5e0229c939ae56af)
(br 70
(k 4 6 0x82b041e707538c147a8c4be02415e6af)
(br 56
(k 6 10 0x2320c193c04f39e90124a29e372b26af341d3b05334404c95185195f0132457cae4a232c92b2399057595f2b8d897236415d72b24481b260f0d0a3928c90f9398a775cae362631b40e0eed)
(br 49
(k 6 8 0x3b91f1b22a82bcc82b0428cee192a31cd1f252061cc64a163625de621a771e664cf5473507325d1e79879ac50a414ed325460ff4ec158319)
(k 6 9 0x608f9454a32bde73d08f95a022bde64e99b2511e518834cc34798799467d0ba4286f20d829d8299a3261b19)))))
(br 124
(br 77
(k 4 5 0x3b5031e69721a20b034e9daa3)
(k 6 8 0xeb25ca341451636ed13f27f030634ece546275e60a319cc69d073192a319cc6ed8dcd44795e23d6a14731a3c4788f3889aa3cc7054e8af2124ae368f06347a761a21a38c6c192a313a8f31c95db27))
(br 129
(br 126
(k 6 8 0xc992947389dc368a33ba026f0aba39265f09d9c86b24e5614b4926a71a3860a96028f1224be024bd92a7)
(br 118
(k 6 10 0x9493586b24c108f33ca79a84d6632b4f4e213598a7a6d468a34dc6c8a95186c1c23ce24d86326d9325)
(k 6 8 0xcd04ba6d4a41cc1469074959b15023d36b59484ba3c9789d9ca02a39a8a364c34494c114e19d9f1b9588d09b928679e8a73accf869b67305)))
(br 134
(br 59
(k 6 10 0x28e851071da4f428715abac4296a7592f246367b9cc93909839fa970933fd6a10915652b50f738bb68e3b522808424ca2ab3592a3)
(k 6 9 0x23c839fa9712e8309d0aa57ad65246c579eefd28e6b390a77587ea752e11b0726466bf55f2b0af7e91551c0429d462348a91766bf55ec9))
(k 6 9 0x19a24acd938335e6af28d1b1510725c95a03413268a28caf192cd8a84bd1492b366a19aaf3dd4afd))))))
(br 103
(br 87
(k 6 8 0x4150d3347b082c359a8319a325da2469f3261a9908d8a852cf42aca641a360a235dac111b8a8811164dc6c9d8284550545c6d9af3)
(br 96
(k 6 10 0x2071304660713829da911154993e0ed415568d8191520b214642362a82c2d16a509d0ab27e8652cf42967a8d09d4994b19829213e446c0ddaeb)
(br 90
(k 6 8 0xfb09334868768873361ad554bac528ce3560223683c24eb4f88ac248ab35e68b1e63559a424cd13240daa79c4cfe3cc3b50d6abac2370579b355293)
(k 6 9 0x8b479e63cc8d9e7093ae0a13a9b10aeb868a508b25e1a9b1194e4fa8a8419fc45c644ba6e1aeb6a826c6aa0dee75c34355570312547935465aa355074199279a2d9ab1))))
(br 87
(br 102
(br 121
(k 5 7 0x8b0ab8bbf44ad178d91722f412569fa9f3555c542ad5305)
(br 100
(k 6 8 0xd7151323f5074187b51c341562a4650d979154649ac363628c85c3451c5e4a4ec7d2c69188951c5dfa8b09da0e0e05da485da0c55faa9)
(k 5 7 0x22a55c5c7ea0aa916282c345894a4c95614afd398a50b182c1c5894a8289ac54a555bf5072b)))
(br 100
(k 6 9 0x23679a2c5144dc95470d106518a2a8e2e183454543dce6a54583dce6a54f8a2cbcf754bf4183210f70da291b3f66a465073f62a0ea7f26e4aed)
(k 6 10 0xf929442d4a3e4419e69546c5427c951274186d3fa967a514ff1171912a256732ad3e24f337ccf51b0508d4a80df2ba0a54504e69f52bf4287214953eed)))
(k 6 12 0x81a6228e2a75a0c8288b8abcc244eb3fc27dd628679a329f48a360a425fa08f27e06eb6a84950524aa1c853eeb22e8192b3e64a91768369fd0311a3ccfe7ea2d4ac1))))))
(br 93
(br 102
(br 106
(k 6 9 0x58c4663646d177e89faac8dc5e2284a544fc9fcbd0e55864cc5330d09f897c66128da26823f491a648a897cd6122c63f8c91f05d31cbdfa8998848e62fd13598c548da7e4fec67fc64e2bd)
(br 76
(k 6 10 0x1131b3e4989253883f4e71b44af43f49b3687fa5e715ec345786b0be2ba6c9191263192738d9117f8a19cd563250722264a6e1a95)
(br 81
(k 5 7 0x637cc6c434ff44b248d11a950712132f868950de850fa388de8d8d838c65febd)
(k 6 11 0x3b48b9568d3242631b44af43b52a1f27fa1a5aa1c27f0d3fd0e95649173b4a2be431bfd1a18c0f26397c34ff5ec1c21d2a4694a50c7fc6d564347fc1c12c871bd86137211fe7139c6d7a85))))
(br 127
(br 106
(k 6 10 0x87414414465058d98e569504498c9fa1e7a4f62a4f60a1471b06d20d0e8286351cfe32a909a947318a8c126b318491f4251580897c24458e651c6e32bd12328e7e4be130d)
(br 81
(k 5 8 0x3e427b3f54c1441d1b4abb40c6b5254a99fc3425cf93050746cc620321435191f31b41e7ebd)
(br 96
(k 2 2 0x2f4ed)
(br 76
(k 5 9 0xf906383af425e8da0e9554921237514057b0520e24218e62958dbb418c2567ec348e0e2a65f0d)
(k 6 9 0x735ac345a9154abb4297218685498e2abd09eaa60a8688cbb44d4f9989538caf4415525eb0e36187211f2ed25690c1461c344142bc85060d73f61af60e85)))))
(br 117
(br 81
(k 6 7 0x99234b508ca067eed06f1528d0de999fc3441d0d129434e3259faf43062e45cbd8f8331325ec8e7ed5)
(k 6 9 0x13f8184696b3f86c44c10f2416123b50d9f892c14ed04ac8e7f0d4c9192f4ed6093f6ad0c5a919829257697a18681bb4829da92af6521cdaa20d032869fb0e1b07))
(br 132
(br 94
(br 151
(k 6 9 0x35512871073052a204852661a2351243602c3101305faaf11a3e8974089191286a023f4290d224869126f2bd320b6974fdaa9b)
(k 6 10 0x1aa798304c62551939d7e363560e9f1e63063683abc246d5a1851b244d9822158651c86365043551b2983cfc1469b46636838876a9fb1f))
(k 6 9 0x1f2f30f341d1a4d67ab527a484855293260c14d514afd12a08797a8c7c993075a85190f3f2470710e4ccbdab0d))
(br 152
(br 82
(k 6 10 0x45cbd2645ebccc112a5ebf43ce42ab13552d3d1e61fe2e952f62a13321465da13f3540dfb1b13e1db1b3f52ad5)
(br 97
(k 5 6 0x3244da64265931b11a60bf451982ed22a1470d9f9193f58227f2512a42be636bd)
(br 106
(k 5 7 0x2c68aaf48b1473f1928697a4fcf3438bd234c94a9471b)
(k 6 9 0x46d0d88ad4ed1468d0b52361a2d4957690d3b546c925e9f9fa76a64454fd94883cfc1c4991f2a39fcbe1a21c950e68506f3264a7ca647ca8e36bd))))
(br 97
(br 162
(k 6 10 0x54bb454a3448502a50e21c4c18c9214bcaf86af42660a13683a33211c57a41c2fa5f1b2be1a29452c6c41e2e95abdfa4144fe32bd0398fe658b85ea0a6595bf58295)
(k 6 9 0x41492a42ed0f260907579079fc542f4525829594bf45460a4142fbf43b67e18305a8cf52a25490a942bce2bd92c6c264bd2265e2a48d1218da222648583a548d8714860ebd9f8bd12fa5a655f0d))
(k 6 6 0x152992343f50d4ca54798c1408730e6f31e6fd4aa943f4e63884abf491c65820ba204e28b0718c9cde6bd)))))))
(br 97
(br 128
(br 94
(k 5 7 0x1033dc50e428ab0457bcc7589d518c126ea1a8dee57c944352e4be065792f48deefd)
(k 6 8 0x3e479a544c91e60c0c548255832b759452a5ef0504c5ef111467bb252a40c7ca0a992068f1d67ca8d3b0d2564ad0d0c12752f17a5852c5dee16f47c5c3c9824ecbe06fd))
(br 134
(br 100
(br 74
(k 6 7 0x4fd072641fcf64648b9fd1e2a47f4cc6c9f8894cbdc4965227e9b4c9f22627f3fd120de27cfe0ea3)
(k 6 9 0x8f11b3f9ee246fd41d15579468d2422a6224794b425322249abe5469d1030db1b3dd2241c7b0aaa35488aaa532cd))
(br 72
(k 6 9 0x23c8d2148c91941d1e9511a41c37a8d2a40c4467eeb1f31b0eb9cbdd0aa90da44a0e4d49520f03758a3415f29d1623dc651fe3ac979fc662211f1b7c8759473f20e7583893e7f1b13275bde0acd)
(br 65
(k 6 8 0x1628290566c1cfd08d2f438aa60e2f49fac5faaf13a20aa927ecd0cd9fa76222f5192344396266827cfd2b82aa60eeb03bac50a4c8f6f7)
(k 6 9 0x1525ebac22285758fe0e3074bcfc3ad6212a42d455211e7366c6c4160e7ea068d888a3c5491b0775a745899a3f57aaf))))
(br 74
(br 100
(k 6 10 0x11b8b9fc0879ac6c9ac24e292890c25324644cc0c3da8cf788b348a9f23e50383898c6c92ca546ed)
(br 121
(k 6 7 0x17b0922f1525625e2efd1fa4150945696af22e24b2b3e60a3e4496327311939abd7a0fe39cac9ec5dfb1b)
(br 72
(k 6 9 0x81a763206975cae4b0509ac6df214b1988b348da0e8892b4fe32146a3c6d3f14647c0c1fe36414cf75cae4aed083cbc67c8e064d5198b866c6c82d1656fd)
(k 6 8 0x76a2a82c1c4847175c9427eeb8288299eeb7688d9ec8d236ab66c4482b0420b032be8a174294f24c4c1329ce36fd))))
(br 140
(br 94
(k 4 6 0x11b1fa972bc7e87e9833f57a0c25e732be36f3)
(k 6 9 0x64bdc20ea3a459e19a9113a66b267f03038883429e69d8291b13f82d15fa0e29d27e4fe2a7d082cfdd67ba15da515354148287fa0e222bd927b0c98da8d9aa9))
(br 146
(k 6 11 0xfd066a6c1ef05669db350c12765e1da829f67efd488cd14597a7efd64c0c1f4fe424eb4e8831d681a444eb25daf90eb2be563f4a32bde6bd)
(k 6 9 0x4fd534513f8dbe41231b548f35ec544fc4894b1b7c97aed08da4606fd079af62a3e5430bd8dcd5da081c1df2cd11b908a988bb446cf35e91b66c54444c175907418f979c167a89))))))
(br 103
(br 87
(br 121
(k 5 7 0x16a4ac542568a11b5f8d93b053f484919a284d52fa2a2e36bd)
(k 6 12 0x19a4cd155ea0c2f59243466af50649bf49585ec9444c88a6acd5497b1912f44d0290854b36230d64a027b1231ce021135ea6d9299082a545152941af63214a8b25441af5fac1))
(br 117
(br 96
(k 4 6 0x202bd354ed10639c141b52a4e9ab19)
(k 6 10 0xcd4351b1054a92b2a48da6e1a0a1c34e69f20e32d51aa4550543428e7382c941439e9cce31107338846e7a7324e1ad54f854a1b1180ad44da3604f6370d42499c14e69f08b86a2a84a0daabd))
(br 129
(k 6 10 0x4ed83192028c91b2ae62fd106265923b41069d8297a52c6583130489931b4466a41c5ea0ac18cc243f5071fabd419222331b435071ec7ea6592cd)
(br 75
(k 6 8 0x913cc6089b44c97c257b0107ec24cd448f34a8fd334d530419afd4190979af633330fd106d56685ebf458b55373f)
(br 69
(br 102
(k 5 7 0x9107eaf60e9fa0c8d8f6096732128aa228cccd1ec9)
(br 132
(k 6 11 0x20b213e44f91979992bd09e1f4b52362a4985897b19399222d43e8fd4d49b44af5e617b19435931b08726c91182c98d86a97b013265f3f)
(k 5 7 0x2425ea7f1927efd1fa6a8649e71b5e89b2373511e609ab191015ebf54b31)))
(k 4 7 0x17a9b0b59a9f23261a3cd7b0915345d92cd))))))
(br 87
(br 94
(br 121
(k 5 7 0x4251524284a742bea59928b84c6c609164d8fd9296726691a2d2b45e3345)
(br 128
(k 5 8 0x919f2a30ff8cb0420c9fa2aa33ace228d37250a38ca1a28e2a48e12fd)
(br 100
(k 6 10 0x1150cd1f53619afd454e3251093f6c212341cf98d9fb61388a31530790c344951e3ddfa3f515388669ed1551925224a54558319)
(k 5 9 0x21a2e8a2c3505454e26090548c5159b2b2570d7e88ca0f331024ecfc3f62a66cae4a83))))
(br 102
(k 6 8 0x1058694a7c8f93b50510d58bf48cc45528321a0718bc95191630d458650e3151264551e0b238a1cf64cc3552c9)
(br 100
(k 6 10 0x8cbb44d51551a8afd04d91b155a9197688d0739da95fa8b22a76be4455457e9daa9132087455fa8324c1ed3f9d9158b91545a8d1a26444a8d3a23c439ec4ed123888945a8d6b0d)
(k 5 6 0x80ad44654a404f34ac14ed03ce8a8b528f314a49cad2afd))))
(br 96
(k 6 13 0x3ac8d9d607ca06eb3fd3b0535409f92c150175af44850375bb4e3433f41d67fc153a3adaa2428b40d4a1e680a957b19)
(k 6 10 0x3e44788f81c647f90350e7e8d88b47c348d9aab50ff04f5d67139a7e3627c849ef017e91b44c1cd3e3de030933443515115389cd3eeb6a90910939c6de6bd))))))))
(br 128
(br 83
(br 94
(br 117
(br 146
(br 91
(k 5 8 0x28d0341c7b8486567340d3a9f20a7b9473f20b0f)
(br 77
(k 5 11 0x3dc350727ea5c7c4f4f791a06799473726e16a829473f424af3de1a4e91f43d5743)
(k 6 9 0x12a4e95a799471f20a86cac2be6e3dc25656af86843b05564ac771cc8540d3b4323e3d91f7991f5186550440cad519e73721b2ba884495a32cdc42c349d0ad43aae867f)))
(br 131
(k 6 9 0x2bca09f51f282f12a6ff078c3c78c56563c49f8af9ba66a19ac459f643051052d66e50cc328dff1d)
(br 121
(k 6 10 0x48c12178d1d1713045535af9ac950be51d170578cac48505474fe4259f371ee4cc234ca449373c4ee3c53f2109b9dd56f79aa2b1f)
(br 161
(k 6 12 0xad1234ad6ab7206918f74fe3e10f4292b5521e8f9948fad42890f47d2b329fd8223eab2468fbfc84c355b350ff304ad3587f9dd3f40cad51c74878ff8e90d3fc7fb065705)
(k 5 8 0x23ab70ab3fe2a2267bc7e6a23f3560867c4c8a8774fe6b1f5187f91345c5489c156f39)))))
(br 97
(br 149
(k 6 9 0x1251fa3f52e3fa942a3033f8fd41d765507f81891c94fd41e1e2944cc14839fa954ba741c4990e28f8284094a8f264d6265073ccfd4aabc13b25256d2274958c94b1ff3343e0ac1)
(br 93
(k 6 8 0x40c929fb2347c4ca2a28c86bf646839547ea0e79abc8a9237ea4a838ab1330da1c2423f35449fec1)
(br 85
(k 5 7 0x12e819eefd11747d2e53e067bbcc20c7f4e840ce250cc7351e6a19fd12c1)
(br 77
(k 6 8 0x25c7e91f79bdc8693a274e21154966e7f4cc0c89a46055424ef23a59237b89d53c8a89d92cbe06a3)
(br 165
(k 6 10 0x11f1029ac4c3c5464b9dc30627031255189d6082649d91c35fa9b8468faa3899251fea33f40ff174e9fec1a196c19f4324667d441e93b2551838a8c9d7e89b9fc9d7983f50332a5481a75826b)
(k 4 6 0x135a78553dcc12765f03))))))
(br 93
(br 127
(k 6 8 0xa323a8acbc849831f12182a2b072424e5464d48b23a9ac7e5e4760f2321e86a6a4d4d514a41dab214ccd6435354a89fb55073060b2b)
(br 132
(br 106
(k 6 7 0x8bd0c909153f50f1f1fb0722e45d3597a42f30d62327d23e9fa6d4658c4d96d2a1f44acd4a1c364323)
(k 6 8 0x11550c818b791c9445d0fa18fd8faac29e9b978b74bc4bc95a7bf4518fd4a84ca6caf9789b2bc8756d0e470d))
(br 87
(k 5 7 0x15b233cc494ad3f6470d0959a93f4548a9fb0740921107318d29591822d2b919ae3ad5)
(br 142
(k 5 10 0x4c86156bc415b2f8185696f230ad97c0cf378890bcc45c8daa9b04dcfe86998d53c5e70527ea3)
(k 6 8 0x1231fb354547e92f28e0648e864bc9595c3479886bf52191b545b8c123eb73f5563ccb73f47ebc662a5)))))
(br 121
(br 87
(k 6 10 0x44d174ad1502098cf64da569d10748d1311348ecf3b3d9361f434a551644c91982f725656d51214152345626f1)
(k 6 9 0x9b9aa3553707bcdcfeab39c241ae063d89bbf47891e8194f7badd1625d033dc40cba4dd4b7b9fd56a506aa2d09678a38189bc75131f54347dee9b))
(br 129
(k 6 9 0x3ec4c9a8cf9dc240f79dadd4a2962620e92ade128b1821823f8e74384818686ad24ab712afd52aac2968621f31475fa21af70812347d97a8d6e9b)
(br 137
(br 85
(k 5 8 0x14ac111e3052f3308b9c85ba948720b4360898a2dab0f0699a8ad529aaf7)
(k 6 8 0x4550d5bc3c789153892b4c84aa2b0d56890c1d1533daaaf1aaf707fa2cfa3dd360fac14259e2728acec9ad2c1aa9c96e77172727c9828383e8ab198aa2d5ea3))
(k 0 0 0x0)))))))
(br 93
(br 106
(br 134
(k 5 8 0x12b17105256771f23a2555e7fcac212b52b44265e99358144554da6546132af09b4cc252b23)
(br 74
(k 6 10 0x8fcc4ff4244ee6aa2a7a7e8a2d0c69d3d5e4d43cd4a9a94191bf6131728a26cff30523ae8a527691abcff9ec848f93d182fd5293b48c9aa462068a63578992ba2be7a63415ff2b)
(br 79
(k 6 7 0x2347d2948f8a1a6b098ba1c4d8fa7fc144756a528da424a54691941c8ecfc79a870916a4cb4cfb21)
(k 6 10 0x8ead4a510913643cc5921ff3348cf352a349190e47463416561e6a520a79ad60e7d1211ac8752843a948d5783f63e4744bbf68622b2f41d433ec2410748cfb3d4cabc8495e1e6fd43a950317))))
(br 134
(br 86
(k 6 10 0x55be40ff459c4d6286633c94626c91abd2a22297c8c75c7c758eb426474343a34368875494340c4d95e84c8d2a99)
(k 6 9 0xb79592b758a32a5112466995e84b25fa8d11a64857cbc7c90964d0d3211aeb889117ea5440d2b2871f75844a1c8fa6ceb14347d36c951884c8ceb1f28893b8e9e49da8c75c156eb5))
(br 126
(k 6 9 0x2541e7174ad2aa508b34caf8a895a0651c760e21d4a8111f4391f4aaac6190e5195a4a845c0c81a1c40e829aa554af1)
(br 130
(k 6 11 0x11d20e12a54a64b7958eb14a4cc1e427d046932afa28f312b90c1e3a1219fc1d2b75a048b8c33ae1e30d1d8faac20e992368a41c4ccadd647d174ae3af1099c860e0fb111530727eb730656ff)
(br 86
(k 5 9 0x11da1a9f0345ca1c3c4952b1f22a4554a25f032a63af108d222991471d5488fc55f2ff)
(br 90
(k 6 10 0x19252cf47f890add4a7d0f3559e2445077fa3426a5bbad021f5923cc55cf54b251fe40d56103759a6813fe0e1fe632ad6e27c41d1f75a04a7a3eab3c5e63acf13fd471d)
(k 6 9 0x11108583845c856e2acf179a34214f326435add023ccb7558b741dff3d1fe45c810feab3fc798f38bd2cf2204ff3c65e09b4cc1c559e2f3156c10614c9e655ade431d)))))))
(br 97
(br 74
(br 126
(k 5 7 0x2750d14a2d94355c5c4d8274d74b1329ba7c0c528af34d1a28a55a968225caf436232b)
(br 134
(k 5 7 0x81b3cc9414424f764a64455f28293234d93251313adee2748d3260711)
(k 6 9 0x7f2343acd32e8d33ad32608f90e6479571715e609a72b9e91148455c5c20e8f579a72b468a2a6ac120e257073ae4a3ae2269156242c1a5925485d64cc79a0ed318283c3c839fe87a22eb959753b05)))
(br 82
(k 6 9 0x35bf48f0f350d5675905959363dcf3455055bbe43cc9b3682ebcc4ea3c9930479ade3a0f655936132f12ae56790fe608594e9adfb03)
(br 78
(k 6 8 0x41c9aa56a912b9191d83c0c24a999189ac9495c45d64d5257cc3423d07a98974e65626687cacc63cc1fe5679be44754595c1c8389920e799751195bad5305)
(k 5 7 0x14595b2495c343c50d64c0c7baa40f74b4ac3de6e95bad5305))))
(br 96
(br 129
(k 5 9 0xad2943e4fa2dd4a14a8f14aab56c5469834d4334ab4b5295571d04dd1636aad4afd)
(br 117
(k 6 10 0x95c4490a6aa523ef90ab3fcb52947ba75214f8b70d395ad4ad7cc741cc1273795a3cab3fcda4845290af98e89521e89a56f90e683847b4c478b27395a7d3b05)
(br 105
(k 5 8 0x20a9d13ed509564822cfb210874592a3ec5dab0909d82890a1c43a55ab13)
(k 6 10 0xd51aa9522af9105879ee11f3320a6ac3d16ab14a3e4fa08b3ea963a255fa28c7ea2e6e4e84fccc1fe3a4fbdd56256af1ee9f1330daaf9a84a8faaf8c9177ea2daaf3))))
(br 100
(br 105
(br 77
(k 5 9 0x274519e6b52064e923475e21154f92a51cec51a26cf86ab42564244e1ad5)
(k 6 10 0x206869158390d1455a9f48b6ac4c48ccf22f071179ebcc398fad52b69607d2564a455aab52b6770912341daa3f4d59d8869e420ed5409ae56af))
(k 6 9 0x2224c90d5688b6aabc5488b26d6a8a845abe1a52cf1117156aa8c3d886a1d46569090b53c9469b5bc0c2b5468189b5b8f92b42a55b153f422a8d1f4a7a271745b555ef3))
(br 91
(br 106
(k 5 6 0x1ee274a522b0d45c4c27642277092728ac4e1ad3)
(k 6 10 0x1f2f720f0511186a0a3e47c9ac868f982a2cfb1315a4756b0915a47489a4a8ebe56a2b455be5118691303e8e655d1eb5a2811e731ade7454e89d2beb586cae0aeb))
(br 105
(br 106
(k 6 9 0xfa8ec54cf0a14390912b508d6af25611707a29f5031723a48c4690e14d033b84845a1c359168189c343dc8784923455369f)
(br 136
(k 5 7 0x95a34ab2bc4dc7423d0d40d1a55c4c9588fd15527c92b47e1aeb)
(k 6 8 0x19f137ca0aa312b19ea37cc9415f1722e8d33e3a4ac95c4c95c74eb82c1c4251a3adf214595bae0a4dc759374da7c4ea34578a2cadd6811f275aae3af3)))
(k 6 10 0xa951c4c849461aa78cad5ef3046a26878494b0310d5193d7984795640cd50d889131e72b828a19f28eab4818af22a8ea2e56f3468f94148e9f2ad09b9763af311fa294586c4552eb))))))))
(br 137
(br 99
(br 77
(br 132
(k 4 5 0x2873519250e6b0d15b9ac5448c9ac362ad5)
(br 76
(k 6 7 0x4c4cf1377bc744e54a889394bd1167cb4308d367c544b6467c923454c23e62243d2d1ab394559f0d)
(k 6 7 0xb73e4c925a5062abd0f78e85ed065aa519e21d418ab542bb311930d3a8c92624d62ad54350e273314357a8b)))
(br 85
(k 6 11 0x28a8aa648ca865b99e355092648b3f8229173525515116d52f8355a661424d69110d0bf354248b3888b3fa1c4266a968429ac8b5b8a0a12771acfea5)
(br 69
(k 6 8 0x7521c11f1785a9418d8230438c5632294c185af49895d12f099a8a5bc63a262f196864d1d4f464b78abcc4c878b557a16ed51aa8aaf4fad3)
(br 105
(k 5 7 0x2dc88b248aa642831508f57923359caf41ad5e11248906cf518379ac4c96c67c2d1ed5)
(k 6 8 0x15e2659f2b0cf3e857b2437a948aa4e3186f38af4d6474c92668ba944494a4259ed50fa3fcee0ea7d47af616a3)))))
(br 94
(br 85
(k 6 8 0x50c4badc2dd4a77182434d54d5221fd4b1709786a3e3551f25a9ad0c6ac34fe34c8aa8c85a5d1f092724e61a05d3f95336a451e8b)
(br 105
(k 6 9 0x3fe2a22f0d1168f9ace4b29157f82bd2b41455e24741f48b9bc551f071034352227278a06912728691e8b4d9234548bb3d4628c4d6ce6b22a8f2128bc355ed5)
(br 87
(k 6 10 0x52cb4a1cd445936ff095a94d63ea3a29e7d8abc4519153e8458f649d9e22e2aa335b543dcf64d8319f5464f4324ea45535324c6a345a3c454fa519394551633c30c548aa6c1866aeb84a2f0d)
(k 6 8 0x1094348790d7589aa3cd513995c35ee9b24e7ba064d49aa3d0d122d58488f434d58ba8c4b9363c50d758f11d63c54b2d1fe47c5447936d520675c3516b7))))
(br 91
(k 6 11 0x699171d0fe23d16d5048b55116991121278a0626e2ac90af035a6eae713262ad545c3486a2af91167591515e47a071d435a6a9)
(br 103
(k 6 9 0x1172a4f90a93e517648a93e451a0687206549f2eb5aa3c23a9abe56aab3545190e28cd35787cd0c24cbe152991d51e264ef117589b152a309ba2b4d930d)
(br 105
(k 6 9 0x1528f08f2be230d15e990eb88aac22e1a81b5416b1155b0445d038891740e0e40daa45c4553657b561ac9)
(k 6 7 0x23d1a52a5422e2a7fbe411f1d818b508f45c55f2ab115318d508f8abe48a93685c351611f1543552c9))))))
(br 77
(br 99
(br 129
(k 6 9 0x3dcbd24a8a9f26492f455255e9f43f55121a79979ee991ee9792fa18f74be9f1d11d48ca7c565f09)
(br 105
(k 6 9 0x649aa474ff4453219f1d92c7c17a559324959f1d7bcac4c492c7d2a33c8faf46a8aec7e4a997b8cf07d1a47b33e9e425258faf54723)
(k 6 9 0x294434f2991254259e0faa35e850d7a7d14b094392523e4268687255332321224b11a582f8ee9907b92c7c88a4a7fa12870a5c966284a56463247fa1ca51164c64a84af484b3d470b)))
(br 94
(br 123
(k 6 10 0x9189ac8c84a6b437f9564aca386bac4dc7d23e3a19f3784a3ef303ec8e6e3c4d543486bae5623ad54d5258fb4c48e124355d53e3b03)
(br 81
(br 132
(k 5 8 0x33c85a068f0d3a791d4553591bfc8593591a2a8186915522d5069037d64ca610c2c991a070d)
(k 6 8 0x41d0348c69c7c8e92323e2a6a869d4c6acfd03a79f441e16435d60de3fc8d0769a2c678cf698cf75a0642cd340d1e40daa1a657c8d0b40c4de468fbae1b25))
(br 74
(br 134
(k 5 8 0xbb04cc8d76819a74f206698a1c8d5e2ecaf34d5975c94266866987b81891d0dd709)
(k 6 8 0xff3ad090bb96855bae4a1771914a2add7251772384d0c928eb6784cc8cd5246ff5d8ff4950f1e27f9ab2369cc43fd7641c9aa2a92d65a71f))
(br 67
(k 5 6 0xeb40c2470d75b3c4d48abc497c364641c86cbe06bb)
(k 6 9 0xf18e9fe356132324aa98ff3c646eb176f314f37c0c50dd650c92a869bbae463ade61259faa70723b2b24a4b60f2369909246d31571174f37aee073d)))))
(br 93
(br 134
(k 6 10 0xb733ca1a1c1e52f254578def99d90f20622e474f2131f4399e8d20618c8733e12d50a7a2e468192f1b485a2cf255d2f0eb88d0d0e286f9103989d67fc452a99)
(k 5 7 0x549234aa6447606a509954875c75157cbfc9293223a84cbc979f49e90997d0e06d5))
(br 100
(k 6 9 0x1157cbad030f13e5d622c9f3c946af0a97587cbad1e86b3c07586a2c3566a27b3b33e1a9f3c92322c83aa5464ac83a4a6acc51f08fcee4a67c352ad3)
(k 6 11 0x9512aab0f37ba7c8195247cf74fc443de3a23e799e66a4a91d8188fc461a8d23a1531d95911476069923e7b9158690720f3d23a919ac42646f781b5411d45bde06b7)))))
(br 131
(br 93
(br 106
(k 5 9 0xa521caf12f8ea130315e84a7a4ac52c5c294878bc7e8a9504b91b092bd3d3592a3fd0ebd)
(k 6 8 0x3ac40c8ac5d2aa511f4c428cc24ccb54a3ae2abd08aa5711475527c88328c18e3e951a651c7499c557aff))
(br 105
(k 6 8 0x23cd584c0c64aa46a992951d62569923d5e3ac5265a9ebfc7f91eaf4a90911e78abc78bacb29098e9538abfd46bd)
(k 6 8 0x1e69511f173e43c5d67c952c9035bfcf17588f3fcf151af47984edaa8b818a913d35af5d6b70d58185497b0b40d46cf)))
(br 143
(br 117
(br 93
(k 6 8 0x3fcab0997f956631f244484a349986a54a921a1c497a8687788a32ad06bd17a2128d24abd86892a6abd4355677)
(k 6 9 0x5e9533f1dc54851ad5f28f12e212bd51c343cd7a0775aaa48490d92af546146ff20c11b35257115a92564a3d3ed31a62d45abe5823dc8ea1b091ee51c957aab))
(br 93
(br 67
(k 6 8 0xff4244d5ff231f2f315228ece4344ca12951aa78af41fb2384b1eb2831aa4954a29492a1abd3561277)
(br 82
(k 5 9 0xa33fc3b9fe1dd46bd0789ff233ccfe494ab355061fa92aacd53ba549792a2de6691946c7)
(k 6 8 0x9711aa36aaf44c97ac711a4c8bd788955588eaac9392f84af4996388487751af497946c724a4969684a55aa9103db552a272bd5189914699af65eff)))
(br 105
(k 6 9 0x1aa64c34518a36aaf485b1c4e57a1327b26a4aaac51a126b6385ea8c7b17a3558e6b3ebfc061495571124a990cf3d89a98556d56388f12e6b11eab0d54b9569510b4ee6a475aa2832792a8d7a91)
(k 6 8 0x22ebd11e9f8592547492c9cff12e93c258ea313e4a97a21d8e0ff9ab047f94abd0bd354a584b1d461f2c11ee28c53cc2f752af5e6ab))))
(br 71
(br 149
(br 117
(k 6 9 0x1269522a54b24549e6b7057cd479c75115a8f75b8f725592d309f3e4953264a4353521a2a66f1d21b1115269b256acf)
(k 6 9 0xa533cc72bc16ef7558c133c7badcc752c0c5b92f3dc3dc9d8e2067bb3c7badc53d16c752864a2cc70da548f932516f711663a555ef311d5b833e3af75e88aa555ed3))
(br 161
(k 6 9 0x2544baf4930aba7d9e33c7d5e9092bd8ea310b638a521d0b67860a9460c2557030f740d9e2f55e11da5a167b63bcc818b57c9922067c9932510b869111471d81ad59eeb)
(br 117
(k 4 7 0x24a999e68abe45191d69c3503)
(br 105
(k 5 6 0x49c4c9275ea44af084b24889aab58689aa3ac14557aff)
(k 6 10 0x17a21c8b8911a57aa56389f25443b1ca5a4ebd6082f53e63c9c6397b0967a8c5b893a8c4fbdd9e1ac52a130b20c474b752a2d8ef30a56096e216a520d8f03)))))
(br 149
(br 65
(br 123
(k 4 6 0xab15ec91aab714f7999e579fec7)
(k 6 8 0xf357b24cf2dc6a93252aec6a95633dd60e2bb7f8a51febd3acd3579ac3c57a354ab0d59aaed4a2edfe24a5e932bb12586b3dd6494d50ebabd9c5d8d57986963d0c5e88d24d76a1c355e95))
(k 6 10 0x116c72dc354f24aaec5b817d16f3638cf1fa8ebc467b557607f7987f4f6067918e42d0f5d99e953dd56a53fc79824d6b0d678bd13af34bd6e19e5ec3576eb))
(br 123
(k 4 5 0x1033ac4faac3fda675b2445956c7)
(k 6 11 0x75b3cc71d6af10e758bd7f85ebad5e42c5ebad9ea313b6989aa2e92c2469c7431d57277983255e2bda71715f0d858bd24b0d75d6449de62de063fc9dabda62acaf0bd92b3dd73d)))))))))
(br 93
(br 134
(br 67
(br 129
(k 4 6 0x4bd2919a84c8c92a4694a5eed1d65459b11)
(br 145
(k 5 7 0x1173fc7c92258c24489623fcbe4254e4f15e2bdfa49517968ed878bd262a19dc955161283)
(k 6 9 0xfe57c5cac94627e99495173b5070b21621292d64ff24aed9d876a8c938b892c7d1710676a2e92cfe22eb)))
(br 133
(k 6 11 0x8b1dc5e8eea3092a6cfe3b841a6c7722cbeb11469283fd328b41b341d493264fe67811731444ae9b1da5f7f892a2e7f17c8b97a77758996689320d5e95)
(br 56
(br 102
(k 6 8 0x44484be42471950cf6d508b889036a9f2b71364b90945cee1ff2340d16b1063a183fd6e8b25646474d52a3112de0699)
(br 117
(k 5 8 0x12b495db470f22f5471d04ad2cea286954cc442c506818ed3fd473b07f5192717)
(br 87
(k 5 8 0xd5115354c6699e433cbd2647c9ab09919a72f28a8ba126992695)
(br 77
(k 6 11 0x58a5c24a7758c3c48cd3589264fd035b97c5e8ea4c9fc2342fa64f251c742c4ee16e7518d2f0912d09731c264669bfc4ca4a76a12cf)
(k 5 8 0x2dcb1286699aa9794628a8d2649792ad584a447e92d1aa3ec26464751105f4596a84c8da6ff)))))
(br 177
(br 83
(k 5 7 0xf24a9463fcaf31a344d9d62bceb78af43c8636692a99)
(br 65
(k 6 8 0x2645ea8c91a2e4c8914c5da1845ea4612950919fc4db3e1221276a2e7f758d37fac46a909588849fd32cd)
(k 6 8 0xc2589fc33562770993c8458c6996689922ced5897c3184c8eb093b4fe2644cad4579fe75bb4be22eeb16248c24ee95)))
(br 34
(br 188
(k 6 7 0x23457a06992061ff1169cbc2f522a316e40d32cd1234d8d32f87fcac84c8c22e32a8ced063346995132a6e4ab1)
(k 5 7 0x15e6b1dca78b17697c2be2e3acaf76a0c979462659aa7099669fe4b5d62bc489de1295))
(k 5 8 0x276eb04c994d54895f2334c53e5e35441ac67703))))))
(br 106
(br 129
(k 6 9 0x4551913626e5f1d22a12b3d889338c88ccfc35d464aeb1253f949495620713b88735d265f0905aa1292a6cb23688aa32b124494bc692252f14452acd)
(br 139
(k 6 8 0x21c69a628b19a4398c14b0979909699dc4395ea19092be46294eb14a877988ea44a52bda66b0ed84a7a2943fbad6283)
(br 94
(k 6 9 0x9b11fa4bac98869ac692ff2620d643a44699234d90eb1a4c24a294f8a8af1a691a66ff45945538af3ac8cbfe7e175233fe56f1)
(k 5 8 0x1253fc2665a92bc4ed26215f2d444ed4a8933fd15267110ff3acb2ed4388b22276a5656a9))))
(br 120
(br 94
(br 138
(k 5 8 0x27d3c1e666ed29c79a668b1e615e716988385cfc34cba76cac57a6317)
(br 118
(k 5 7 0x2bcaaca44fdff19085d55652a9557e8b1c8e8b31)
(k 6 13 0x579d65b8d34cca37fd5421e3e8c9593891947d061ff33a4a5691d143fc4dcc5163fc43cc532952921e6794588f8d32de4685d24c24ca945791934c8352c5c1ad5e267497f85192a9b1fe8729662fd)))
(br 124
(k 6 8 0xed49492a947ea4a10e7f7683f936ed11644932fd52cc47693346c9ec8dfaff2aa948999884d96e8b2665a2667acd)
(br 129
(k 5 7 0x23499087978994abb476a942951112aed92bac264872de5212b450954ccf622cd)
(k 6 9 0x4448d2c4929314d8935791166a648aa4aa5131529fe18dd6ed08d222878a88d1314aa665652c455d72b76aa42b276cc52a1531549498952ed7592524ab112d494fe51a959a19b233cca92555f17))))
(br 127
(br 124
(k 6 10 0x55636ed2371d1312675545898a5499a47554c9315acb4998898d84a8a152cf47693211a7112a38a6c4397c834596f53d5646fd)
(k 6 10 0x94bf49e91d505118a949464a17684abb656a9051c2ca7989da848d38c853a6731252ed9593328c51899698830fa6322e67152468ec2428d338aa3291bb692bd))
(br 141
(br 124
(k 6 11 0xfd4b440d372511a14efd23e24e7eaf99f2516218d9eed4dcc49196a2ab237e94927f555664b090e21fc4db3d471d16e2dce22de5a195facd)
(k 6 8 0x4250e579533f1db2b14a9188714a7f12acf0d6af76c5c42484bb50e21ced2f8a53f498bb426e7b1d24a495624a5419ec24fe3b51d42443b359f03))
(br 50
(k 6 9 0x3b46688d5788733435abd2b170af7eaa498848e8b0976af47e9da26e3a16492af42aaed43a56122dd9b031fa1daa30e29b8e849d54b192338a6c929264f499a875576a1e122dd9af9)
(k 5 6 0x12b3e43e5e628d371d22e4f491d54aac95f3090958b9232ddf2cd)))))))
(br 105
(br 94
(br 77
(br 88
(k 6 8 0x12524a6ac2492a2621a7f33e124b21a89840e5f0d849bc20725206d50fe514df0d84c8c3c515a792354d0d4de12ff)
(k 6 10 0x43509095246a9a066ba7871252c9246fd07137a4664c364a1293552b63113b8a533732613312366a8529ac579b828d138d985934104c8459bce2649ae9e0eb232948aa6289b2682f1))
(br 87
(k 5 7 0x354425ab0d075a0c4c9adaa47d043586b1f68227a6b4c8a5945379ae2ef1)
(br 81
(k 6 9 0x11b23dfa22d5345de2a525247a3686c241bd4a454fa8bc4c3f515998c92931b8487ea2b3311da5c2516ff1fe23f1b3fe120fe8ac5de23fe1aeb)
(br 91
(k 6 9 0xeb14a8483c6b641a2dfe759e4504a9bc54a2e28ed2cf17f9413c5d66b08b4ad0398a1211e8b40de313)
(k 6 9 0x17c2fcad0b78a950903d9f50b78c4c4cd091fa86d2c849e2212c1a5b250b358c12173118278a127d45bfc989fe84917455e245e1aeb)))))
(br 134
(k 6 13 0x2969b22c6b28d1a07775a8d271d11a679fe27aa5a35d7111d62069b3cb543a8eb88884bfceb6aa52b7048a2dfe7589b67ac429e964b8b5425fe578790eaa314b84ac4a907584a5536c9)
(br 129
(k 6 9 0x1418d91f153f4978d522d4b1d23647835ac435cbdab09192222529926b22d4e0fa63109a39ec3e94e8b5bc4c474d5848369ad138888ea4a7913192ac4a9262253318aa55929b)
(k 6 7 0x4a4fd13675bc4468eb5894a3ad6a354fd1d71522a929d6f14ac5c4b4b711789c45aa2d52b8e8ff3ac6aa6c89adc579d612b2b4db262aa9))))
(br 103
(br 81
(br 129
(k 5 8 0x10e1fa87478954e90986cec4a8950ec7b0cd649ae7624acd07709439254244a97a54bb6271b)
(br 124
(k 6 8 0x4cd092671325a8e90926e4a494b59c892c2492c4c262ed31a6d0a1da9b548651bc8494ec92d59b1b)
(k 6 8 0x42c84cdd2946c8da1211326e631b76d4c254bd04b52a3c5e9ae1617a6b17a4a952ed8dc5c19ab115e4dbb6370d)))
(k 6 8 0x1f28d8495f31357a6c22b2b3e55ef30fe3d89589119cd71d10f091aa4e8f92a2a1952ed8dc4d2703))
(br 91
(br 117
(br 94
(k 5 8 0x141137311fe6aa826b0ff988459964aed292488ff35663092070d131117493588b96a1af1)
(br 134
(k 5 7 0x22e067909340d16b10b535492c449b0718e92588a2e06cd)
(k 6 8 0xf32523624c45cc5ab151fe18dab111da24e2a4ac8b0ed31c4daa2664cd171166aa44953a495e213b1111192bc59a4ad33277251621fd0989a4c9b0329fd3347a2dab03)))
(br 129
(k 6 10 0x46e1246c9d2361fe12d589a4c5884be12d5488a73554a0ed4251e7d10f1fcfa1229d47b56268b0a73c9629b08f2d5092aa86b55332261e288ad51e26e8f3c4651099db55067f05d94a9d16cd)
(k 6 7 0x11b19b0f12e1ad5ebd19a54845ac457916cd86878abd7b0b044516cd549251361fd16cd7c9094dc44d162268b96bc57af3)))
(br 94
(br 120
(k 6 9 0x96a2a4551976c4ca19178c96d3f517232ed8d896a1a8b3b435c5e16a322a44d434648b9fc89c2e5af30a1a174145e5a3b61aeb)
(k 6 10 0x11942cd6a32265192a9b1e62371942d468f21a26e12d50ed898a1a327ec6d0b518d579909109a1c6ca1b55d74114b1fa650fda4a324654eff0c68d8ed85a3d46c1))
(k 6 9 0x22a78a2eeb12578a1aa31134d9e6f9115798ed1ab1d455d64daa4454fd4a88b46c4aa3e2e46cf37cb046a99244d327c89f254889930d1faf9519113e48890b4a885a2e2e7cbc5e6cd)))))))))))))

end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [] [89, 107, 95] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
