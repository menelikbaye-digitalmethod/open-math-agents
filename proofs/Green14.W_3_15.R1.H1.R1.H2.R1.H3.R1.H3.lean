import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H3`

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

def rootR115 : Nat := 0x2000000000000000000000000081000800000000000000000000000
def rootB115 : Nat := 0x7e800020000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([95] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val ∈ ([89, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 117
(br 131
(br 94
(br 134
(br 81
(k 7 12 0x121243050538ff159887f96a4a11b595c63f3b0571bc8d2a4b748ca44f63e204d13c65a929259889b234a91d45b95291948a1a0c929d64347125488852d52598861d1ca7909a31d0b920da22ab5351d2992892cc5db0b)
(k 7 10 0x23b3f489ec10a9b3a892d1d3e4955a10b09252ed1da57a6e866323a0a79fc7453ced17030a7428a76288722ca3a3a7b54b0c3fd3222b09568a2a12ff4283fa64a3a1536276852b4486d69914742b0c95a52ed548af2a4278fe9923a76a12ad242619a24a5da4a51d84a16862872128eaab44a3c94928b1a8f1598bb61683))
(br 120
(k 7 12 0x27c4a9a3290c34858b3d1554a9a2ed266948b93163640499a7e430513a5789d2b4993f967518ed265362e445ab56e2b4952649f26c89a2c59d492e93e830b393e9568a8e1662cb43262651898c04175161f54976ab5520d699a2c1ad16ad5b89f0ed98a549888b4cceda4ab42454628c834fb46161225055a8b30d8b15)
(br 138
(k 7 10 0xa9a16929f4a4a16953444db143ed1628d3e14757cf71318ac3958a3162688ad16e7da0926a71b0a328ec31164fcce4242c85a0cc32628090b4fa8e9221733404809924fc841aca742d1731a9bfc4f5014d901549011227d5b9251061074152546d185845d4c5315e6340c53b0d8a81)
(br 130
(k 6 10 0xb9494c517292d4c5499b2b15242e4a628a916d4967e95a157341122236b95492566d249292599a5b010cd338b94188b28c23a14a98084aa74ff15251ae53f21)
(k 7 9 0x1ec6344c3263e90a8c68c7490a061f5310fb035bc9428e5a214b510a28d6a62cdc42a96ff8e885a8c315025c9849985bcfd462dd0b316a68512fa996e2758b0392c0481a3e136388b598a54b910ad194898a8303103a093f98adc5169226345a9c2e4aed)))))
(br 134
(br 76
(br 65
(k 7 10 0x2b4d114688a54445093b52b430309fc8b4a91166a6c22aad4588b28c84aed2a215a28d076ca488c7450d3f88c86aa474186932182895c15111a288c768a27694bb62aa92c6969519b9454b676a191147442b448ebb67f0b)
(k 7 12 0x1ec62a44254f6bb28e51d3e5689b2b4a4a7c4f91156a54252eda4890c452925309252ed4aaee866324a95a528e84ad5a10c5f489fc9d9ad162533f0c7430d73b5dc0c3d9161ec6b0d68b48b0c4587d5489b0a9949bd2a4dd258e8a934522334b5494a714ea90ae3d89dca490d0cc6955d8769f5252553ea3))
(br 130
(k 6 11 0x9f9ec3daec4850a5d92b76a4a6314527b1b428b12ec95ad4ed29c7d9da9fa19cc0b142cfdda8326e2850a4fd7644521548ed49492c74915b8889f72d485254fa8c4fd220a754cfe3a07b54a9e56c3)
(br 148
(k 7 10 0x8acac455528310616abb2a6867b2223aa2a4a84aaed6aa31a276a420ea41a2e2a14641b44ed9f8634ec31d0e12850ea1fd094a96a106d1176fb4250ab108b4fd425783ac845acfd5250d374783aaa43aa3546286a3a750909d468b53b55229d8b3f42b0c1869d9fa4240c50cfd218e8c31034ebb440d3b253a8409162767f2542522b7)
(br 136
(k 6 10 0xb53b448546275068d0a74293d5453147d6a9f15a4e8ca27c8b4fc3b6569d428ad1fcbb13aed30d2a9298c3d84192b215465651485cfe6213eb596a4a751314b6862d48510692ab67e87)
(br 118
(k 7 9 0x22a8308d2c5068509ba3516ad0a8cad25a38ad17150a15258e98c95a4a13e459428510b4f90b45ab6627509fa0e168709545506514bb4288ca2d5a1d4832ec4192b5dd843a9763450685151419311525dd44c6ad46895a3aa90ea56a2d6f3b)
(k 7 11 0x4ac3f96e177194288b56cec42d2a2ec8342d0a56d64318852d5254f9251469290a9d29228ea2b50c618d86c540861a1428d4e45ab42d66228d03344b5a893715a8384cec619a2634695114681cc4d10ba5554542b0c2de62a8c94eb1d))))))
(br 104
(k 7 11 0x22a2c65a46ad48a8ea469014cb141472ea662a25a8d2644ccac2e65a27ea95c68a9f88b3413aa71d58a146b53353e14588b34c54c881b148189f399032036751ad51b1d0f622aa945896a2a7d09fc451a49515445324556355418318834c9fc556228d2221e28b8aaa65619a81a74a90ea0c6a32a473a2a344590651a663a25aa2c445c66719075a2c74292a2a83335492d4ce171513385c953eed)
(br 129
(br 118
(k 7 11 0x28a284952d6aa28d9329095aa85c9e33d9585dae6521649598c4450423c648e27394a86aa4ec264b750ca69225663151424a8811b4a12b4954c89f14131b253627c6d5bc94286924fe4a15247ab41cd6e4f51a4f925408814ca868a13a549f44f439d551a4f55226ca918d6e12c63a1a86531d)
(k 7 11 0x252262205f699aec4ad3e408b527c5caed1b3d88b342dd5a20652176cd2b622222cd2b593251374ed92192ada0843cf4a288d9eb34ad8885f58a8d186264a13c8812dc9945b36531518630cc63a89298a634c81fd167530c29d3a9f12184a3454854c053a9919a4056a2658a81a28b5316531d))
(br 144
(k 7 12 0x9e9763a91a4c89eaa5921868b8eb142662a14315495928e8649864f98c4fa1c27d332513eb988b341ce02186712dc92a3280a142de02f14e82c8cea16688a84e94e716694739a34996293330c668b94051a186712153a730999d58654488d551a8954899cacbb0995dcb428c8561a7428618c7399aeeda8d4a8a9cac419253ed473f1f7430ff0e6b94693a172b726492a328566ccd3f05)
(br 149
(br 84
(k 7 13 0x1014444c4c50ba31532cd948999c4af88c54a08735a901445871d0f6174b7a283d8e6619c5413345b8734fcf6363150116f3d292cd8a861a84c528b018e84ecf623050a2a84a2ae65216a82cf6225163a2aa284f1a4a2e2aed)
(k 7 11 0x10113d66a4b11474a993616a735bc541e25c9ed533a8a2c74789731111e78c54a9c94c6ed039d4d3652488ae686266735bc1492a0256446850a349966ca46193662b262a1863a9321f66198e7a92b344dc562224a7da6c88d0c4c91561b160a09f398f711099a89fc0e671889318aa34928631ec78a665a1c48344c638aa6dda95))
(k 7 9 0x2e53e4655a27cc99eb3421e7a21478d563232485514b594bb4276029484e99b495553d8d8b72025d19a769c4515724ec445c902768c313e6320d3a858cc14318894188893780ad494bb54620a892d5871d)))))))
(br 146
(br 94
(br 91
(k 7 13 0x21482a74aba44274a36495a54d0348d0c1d4c932822d12915597256cc4458c92453617291519f4275362b556c50ea569038e94720a28a7e424750212b899ec7322c5f1dc134d22f86940cde9b1f4899ee8594d230d10d93a1642ea61024dce64e9726b4c49ba5a42a2b0d09b408e625a734eb164617239895ace734e9ac558734eb1666062a748b4266f7308b86cac9fa1a2173762a6e0701)
(br 86
(k 7 10 0xf921249df25c9f47cb14454f93898afb13228e3e49d0326651c7cfb3155628c8f9fc3d92d51c2d73010c505142a16a314785a2c84a8e7f9888321485a2c4c8c2264a67f26a93a16a3809355442ac8a42d0c4b602a8a070b315230d)
(br 81
(br 128
(k 6 11 0x1231234e9cc97c0c4dc7dcbe06504ad98e3e2a67326f0391a6c59d3726f0926f0d9192f7d92110b3f8f93f3ec3587f86cde073523a4dc9bcc51f43507270692e50db394127e3e4c46b43435c0e6f0b)
(k 7 12 0x7d1ee7c9d47ca0a911157c82e53eed8589184b44245364550538bec4c8d248d0b4d84292a3ed0d0b4f898aa27f12d98a6cea20a9b48c3440c275a30b7690313f81d0df2093aa31338a169182821506d108f9039ba7e6f4da461b5521640ce224481a173186899204911e42d64ef909d5ac25a31d1f284909858f93889b13f4d95c8a9c5f6c9))
(k 6 10 0x10d0ab4893f051228e9930910380903244838687ca0a819c68613a50e1a9f9389f21a8b20e1646c7d21681b45011928d902fb10a2d4854f8a8c8d03809230d4d89d0fe4ec058a99))))
(br 134
(br 91
(br 86
(k 5 5 0x3b53b27644d034ca2c1fcc6214899fcee2230344d16ab)
(br 79
(k 5 6 0x3c53b3b13a818b5274c61f5469909d2e450bb686217434ee0705)
(br 128
(k 6 8 0x75414518a33192b3b90345a64488429dc42a054240ca998c772068b4cb1448cea5cd2b2ac40cee3a7c90b4ae0a9d)
(k 7 10 0x22478a742269598d3aa109b628f1444828818ea8d6a4c4f121711262a392195b153228f0526e40e171d0851fceeed508a1117113c4788aba047750c7441642889724a5432b4e9d426e0620b03399034084c8ea34a8cee1059fc0cf14584ccacf744420451cecab32c741f4b9408a8cdc51cfd473b889d1d4945c159a1163bc748998681c158a91))))
(br 76
(br 98
(k 6 8 0x16a50cac81aec41a564c55a54d238095348d76f92024fd7619a5da6c899be8f0528aa8850a2c52ea281b4841c0cd19394329642b0d0329681c8cef1d)
(br 133
(k 6 9 0x14b8994649e0281c744066e20d130ba37a8e8f0510314c8fa8e961eca3a389f40e8711206a39064f89f22a8b56976518519064f14642a7cbb40e86ed)
(br 77
(k 6 8 0x8ea8e8fa6ea305ba3c4c9b92a2ed6a4acf7445050a122c759b5106d2549f5a91114740c144085b4f8da31c759a475034acbb27ddb43)
(k 7 10 0x2845da5451a7448d1f5d91348d2b8eb3444e8e918f17694b47e22ad13a2868e95877254d141866b45220a140b3481a3e955d87726278be4a8877255e2ed12b1156d0c2ed0e3d9562b49d418831bd461ac4ea0ca34f85da84819f276a22ad0ea8ea025da8cfe51c13b01ac8b5242cd1469da3c149584ed46871d14628ead898bb958b52b42aeca9da1c4455951568ab42976485462aca34ebb4c727))))
(br 86
(k 7 10 0x4ea0ca32227691f9a98c34a225448776c2c27e222ec9d28df227c4e98dda0a23098e6a0c2ed202f909da38a39f88727687111277ca84fe0f6770d29f44616cf0a240491348348f2c549c48cd5f24d54349c969ee299170b8887918414277a19fc3f879274c7272a25154b544ee50d3e45c2ddaab)
(br 81
(k 7 10 0x404910a1318fe751da405023a89b98c405030b5a8509d4459a31d4e81fc9ba39d415502bb26a1a617014ab3c42d7223aa12459a2ed2717659ca70b4a83aa8422e3a41d5c914eaac50d2a1a53a4849d9388320a76d0e169f)
(k 7 13 0x122cd0551767928685a7c9b5ca544fad43c63a13ef18293f286a71221ee3ca5572ab14342d6a9f13515727ab855a0c9fa1a7622850754e91d508252c59ba84296638f88ea0a76a6a6d0d23aa5480a3a9598e4e9d6184aa4466885a858b1d15362c055647ca1a6c6682a9cd6a1e2688e49120d3b2709d41c2d3e8f)))))
(br 104
(k 7 11 0xea10b40a8e0228c8b0733aa3e3a4244ebe48593b11047c9e022761228e171d4fad47ca022071d405560a78193af913a55c0532c523a0a19763af14c91d3de22cd1434a839d0d3a1069d93a2a254990eaa124e9d899134adee1332b1421d5320554c87f55d0c55c9c9b4ec760651c51a6f1d0609d68e40e3aab1564184a99aab51a7e16ed)
(br 124
(br 98
(k 6 9 0x9d08122e3aab1134eb244eb042ae3a6489d80adc4c4c117681a4f018e90320c20e4e81c053a991165b86322d0e2068b4c9132dc81cd556ad)
(br 86
(k 6 11 0x46c55a37090997887f18d571309d46d3e11f034388f2751b6789152cbb2267dc0d573508f28cf64388f274c61b44793a636791b274f14f87b20c479e24e98d3244c9abed572722644d56b7)
(k 7 10 0x10949cc10b74c893c544ca3a648a32ac368af31a6ceb135091317727146c94abb4818a32af0316ef110727899033c480cd430d1e4c901475472724e1872780ade0a9d13e4a8894053a20230e3a8f23a4ea8c398c6275469f25a4ea3a2751d2aa664e23c36a3a994d822e3a9d09d4cc056eb5)))
(br 129
(br 128
(k 6 10 0x1464796f1d3a88f27667a8cb740840c7532b5192264ab1365393a16b454c956818eb1423d3e5b95633c7daae222465b92736c75114c84c95d4d5169d3c592ad)
(br 125
(k 6 10 0x31428c9982a7482b3414693c153a305da9f1053b53e334ed4ccac6093f28c995a98a222ab0a8c450540a659a28ca8a4e99305dabb1115453576ab411660a841cd4294a8dda28d3a28d5ac9)
(k 7 11 0x284c107d29e8627c53ade561579482dd0edeb714614f435ba063a9d0b9256220baab1461a51e9f1565c93ab78289d64b3455895c1426d031d5b992c501067d4e91ecf286ab8889da2d92ad15a192cf51888ab556314c92a6b72a69b19267a8e5e22c4191613a51c74ad31a6482a227695a2063aab0ad28d2a284a340b26af13)))
(br 79
(k 7 11 0x10b42446d27a195395c1423ca193a161e228e4e6b23d3a1731141478c74304ea23e0a40cd56a2e4f128464a3c28e3e5c9274792747d573556c0424f0539911414c614624e428e27328d3b050e651bb6420e651a7480a2228e0ab53b444509319194251b51ab66afb)
(k 7 10 0x3eca13244156e1d47dc04832167dbb50a78a74418fb64b348293264b14829111e2ed4168e4144455644532fb5d89693b0580884a0222e1676a84669daa364894a2a1db2988bec6488f88c0426cbb3190616a5d98d322152761c165695)))))))
(br 136
(br 134
(br 86
(br 90
(k 6 9 0x1727528e359438f98c898631d516b714631972308b944e168d113216a33db3c448d215323538abc8d038088b89a1c48cf63184fd513d9172340e0223e6322e2699)
(br 125
(k 6 7 0x1333f20631cac8d95f9f843cfd2b31226234b10c74b4acb457d0e968a751e47451468194b46c45d1e2735)
(k 7 11 0x42c3a90f232072b28f1325644e5a2c6624fd4344eaa1fcaf27432aa48b24e808a922e276ba291319b431633115e45885cc429c9ed7454aa6454a4640e5627e8dcc52b2369fd550a133234aca1cc52a44d1f48e8a50c45c4c9fc0e6aa727a14f3f98829cb991cfc4593b2b49eaa23e95cf49fcc52a22d1f0a98590b45c8c54a3ea184c9de261ec755cc9e8aed)))
(br 74
(br 76
(k 7 10 0x2869b1162a4cd4d947471165492750c4595251cfeaa28c3dcfe45ac4989214c4bea9a3a0c5a86351a7c152518ff27a2885a6c93a174b98c0423ea3a592323ea3a388fa575149d0b9f87b0be2ba0c958798196c5567e5310eae93149dda2573f7d98e86bb)
(br 81
(k 6 8 0x12747c3193149dda7da7c4f8832169f3489f2ed1a3b49fbeceb5513a85c0461893bb4fb4f8c324eed3ed5646d2344d9f47)
(k 7 11 0x27cf7226a7176ed1562ac799f883405ee20d16530a76193e5583b4c69f2acf20e69f165575da834e831a7def431862ad221cd3f1b13e5387f0f2ed122c35c84050e90bec5d878c868e33e56ed12280906c3548c32ec91a7d6a7b2864191b47c2d4c3a88eb27aa92747e021867f47c4eb3e568f)))
(br 90
(k 7 9 0x2eca18f64156e9f1350f628cee45d1c33cf72b3ac4c4794623576256732467b0751ad02a34fae45393640d3e49c61a072b47885a04752354649c4694c15e8d89d14f657d0527e98a8a755b840e7f1d1039f92742e973122698a3e0ee7b1466593d153301)
(br 78
(br 66
(k 7 10 0x44c44c3bd0d56a711a29d8629cc33b461c156f2b1453ec8b899a2136d15c9d416e4ad1da19cd4e9f1239e868c9e8a3ecd19ac04a28a2a4ea355e8e5acd121691a8e7e0fa2f927b5a642fb0cb2a8aed252a2a6a17275aab468683)
(k 7 11 0x44d011861d51624f5741d1c41a373f13e8092724f5741d141dd561523ad5468d14938ed95c15074313e419434c8754041e6868368916202d122d868f2022654e4750109fa2d1a20c8b1dd3355328ed296fb3a913226244b920e872782947202c334446a9e6aa30ab2663a2648b4892d49e0220265a2889a2c93a2695bb4ea50ca3c4c769031cd4e61cae0ab7))
(br 102
(k 6 8 0xfb30c5ba9c44c834ae0a3eceaa913e26cab7d9a2b90a39689f4293f2434782853a7cbba28a393e851d5a299)
(k 7 12 0x29cbb4044ad4e41c845bac429d0a57861cfc2bcf642d0e42b924e95a6413e8da289f4288b2bcea0f659414266468fa4e107274ae0a7d1274feaa0832c9ee8a750be27cbb20d4e51c41cfd1649d1d7ba15521f4650a922e8e4f89f5da156228a8f20a9f07b85a0a8d2aa28c93a467ba29d572ed))))))
(br 104
(br 102
(k 6 10 0x1ff3d4d43dd06559454c8a2a2a998f8992629aaadf74709f4e889a067fd7c754688f2755628b1f4cc7441936548831ed4e29c3a9c56a2a586023e66639abfd3e455332b)
(k 7 10 0x9f9e821ccf7da7c33d73019687328c809fe4e98c479d4538631d6029f1164e91ecf8ead41f44c68a8f899aadf675a38b91559fc2ca284ca8e16255157cc7c8ca462da254f68adc666fb4f9452268ca763a264a919e4ca744a9f23a933530266aa7554ca4207553aae656ed))
(br 128
(k 7 11 0x2ac55a2e6a2a447c0e8a2829914e4c855cd5f6951569f2a491a5623e063fcab9aa2e2aad12a4f9234acafa6b334592b579331fe33c678ea9f5ccacf9968264caf92ab0311e4fd5244df2556074513e1274cb0df230e56ff8ead44cdf60b522d1e7dccc9987d91e87468fb23d3aa99a82e65a9517238a344cce69393d54a765705)
(br 140
(br 129
(k 6 10 0x85514468b74ad133a9568b156a712a2e4ad1722b453a74b2852a43ed9295a287d9175f55d3f9ab344e8fb4a67e30e4e998cd053d7686ab9299fa765705)
(k 7 10 0x9d64d15f6cd0fa7d92a3eeaaed2665d841c9eaa4cdf70513e4584fa344cd3e9d8291d08f7bb2423c55ab6669f66cd40e661a6630d2a4fcd59a2a48515399a7e95768ed24f5319a5753a3349d9accc4fdda1c59a27e999f53aa904eccd3faea560b2b))
(br 125
(br 86
(k 6 9 0xb94a98c91a629e88b255da8ac0c25e98c0dda96a2af9192438872668a274b97691b8aaa4679762666340ca38a87b33c872ad9b35)
(k 7 11 0x4cd2b4ec14ed2d4287033e5da16af92a59b310bb968bb4ac51b259a2569fd7c4a65743768cd414670cf5a9da2573382a7c76a0a5599a6087f98c9f2ad46bb0a928d9ac99ea5433d354f828cc7432ab0308daaaa496a669f2da276ba27cbb96cae0a1ed031051d53e4a9532b76867956950a39a87b95aa59ab9))
(k 7 12 0x4ad5305206b519a0b17696a6333c11eb145c165664a541f2a98e9033e495992956684496a4ac0c5896a55be5db3108d3b6063b42d51e3ec1656b919e9592f4cd31157354f49e81127f45cbeaa22e62ed1554e899789571d81867957351314caba5ac745a8ab25ef1aabb5f2ad))))))
(br 141
(br 134
(br 86
(k 6 10 0x42547123352ac848b97d88acdc4a8872f4999bc24fb45c8c8e8bd2366a1dd564744266f4717a4688d58cd517131222350929e3a27c9aaac4554e22e6e8d7c891a6afb08d8ac257aa3)
(br 76
(k 6 10 0xa8a9290a5705046a2c46a8c8a99a9ba3be43c4aac85319b8a9336924ae271d13a474f9688a3bc5094b49faa73122a3360b493e89b30cb729d8a9116a5392a1527d255469f)
(br 66
(k 6 11 0x24439a7c48923216954faf45e8f13a8ab1e2c3078a8d7ad13ed0948884a541f7532134339a9d3f35186484ea0c39ac6522146fb4fc1478851a26f15a92b4c41fe6ef16182ca049108d9ba86131d)
(k 7 9 0xa782adc469625e8b782a4420aa75b9469f1054fa3a3c44a8957c840bee0a9f475464147516a53a7c898a74f8eb1d5b924618d119e7ca0ac3958c38e9134244ae0ac35b87dd447ca0a9a88bb1a443ed3a415723ed2a9f0f14e848a9cd166c75465d))))
(br 125
(k 7 11 0x852621562ad46cd0cf2ad9aad9a856b365af909f9398a57cad282c5a98cd4a44593e316a6bd6886890b470a35eb24399469f17a4f8b0d1d16ad9a871264a10bd4893ed13149a913a0ab5f215f2f50b532bea3b0e571519a26c7328df20719ab341c499a4af41c692f94885cd4c42982b1172bd14ec39595f0966092142d0c4650a60d4c8c89a9c4a9a49355ca8d3f05)
(br 137
(k 7 10 0xad4d4d18ac242665bae44cb151d5e8992d42c4b718a9919a2ca0aae2545c9f438a84c5a39ee570505ba2c9b95992304ad0c9519562ad5acd9a8a1025a2c266827b95b160a2f4a1314334c54cb449a89ba6a8ba0ab62a4c4336624d55a22d8aa71793d8a33b8f145ad45e96a608c54cb463af9)
(k 6 9 0x2f50b454618c38abe4969fe7ca12038a8df29f8a9350cd9abe461c743149961c5656d119a212ad3452b8a819a84cd5464848494f3526653b36869f19a0b766a9c4699b3339895274cd61cae0b19))))
(br 151
(br 128
(br 94
(k 7 12 0x4144d917152bc4550e3d9162a6ff4dad43d931459090e6aa91d62a2d3a2466b3153228284a142156a591acc54dadc5c88abfc62a2a8ebc516ad1e29388d26475214428b749d324fd0338ad63a242fb828b749e2a30d09226b391cad837c0e263a884c8ece5922abca120e64250a54d595062b23b3ab66b1638a8f196aa31f1222744ea15727fbee6aa3)
(k 7 12 0x26a849320c945932a913547c0c5b932f98aab41cdf215b3508d4c95956be62a0d16095a8d13b146459d5527cadc28c8f3a88f46b3c28c9b7c861a3c9b81a663ab526a3463a0204c69d26e3b0316af95b9352a48abe55a3e48d4b429303458a961845aa56a3fe471d4cb141cd42628733ed3a242c12652a4748d27e4851a2268b30d3ab7265523ec5a87d96b45469274ec4df305))
(br 137
(br 81
(k 6 11 0x41482a12bd3444c5da9aa0a8a8aac1515488509a3158e88b33c8aaf592424479e31556be4648d18e8235da689325ec74fe1fcb599c4092c8e98d9f03)
(k 7 12 0x3c55abd34424ea2a858247532454f156be44c8af8a8af82cac09d3199df210d095e848a3af91458aa0b2b40d329b109a4a6a819e21a3091558298a5499a2648f8abe5032626293256bc4864149d314c118a314ea48a645062a09947c55f24561223a5062af978ab4fe8b))
(k 6 8 0x18a9907f76a3b030ed81c5415a51c55fe84c7c4862a4ac51c85da688d1848a94ae0b190c92edda12ac90e25c92aad8c86493556af61219e264a35dc8428d7695c660afb)))
(br 161
(br 86
(br 134
(br 118
(k 7 11 0x5a97a0f2834f8792d52a2d45ea8c1073f3dcee8528847aac9907f15d46bd08ccd48ca168541a7c3ca7e7b8bd84a54c33113148c3f93b274dcbe26e4393a6389a8449d064d4bd0c2953f88310643a557627c98a126342ac48c93f8f8154ff514fc9d938a3a0e560a73baac3ba663af1)
(k 7 12 0x3fcea62be442caf50aa29887778c743b9763d85e9277ca3a5d262ff41dac7b8c57c855a44f18e87ca6b1f12240de31db5a9c207313c63a44cbb1fea307b89a84f17cad428e6258858a55137c851a9ca3ae5139abec91842a8aacc8d7a11b1f09e5dc8df22463a0c2bd3e45ea44468fe24689dbd4731ac66b09))
(k 6 8 0x11310389c743145abb5351da5aa071d89be49a9454d49abe50389c24213038e89f9a85c93a212ab42cd4428b94fe6aa91312c66a95a55db19))
(br 96
(k 7 11 0x1130734fc25a31d11f44e3ac524e18b1d8191304fae51a13e8d31503217d8519424ec2428d02fb055c74ba40a9c7fa067d89aa56730a240c0d4e2429ac247fbed1a9f12214f354f83ed1a815d87fd7656958cc141ecab3b8c63244d50547512838187cc4c82c85f61c5272348ec4c8ec0c8ec2da2ed)
(br 134
(k 7 12 0x49c8530c1f49b318ee9924293bb426c7376986274ed5c90330c4485d4e9cc285da8553cac538ea1daa91da62a846188153a74ba1e44eb0c4e9527889d50bb4205213c53a40e7ea705e96aa74094309428a1136274ef214c4559462193751226f14cc742e8f74291d84884a158626c519dd3291131485da146993b44cad69225693bb57217a13b2b10b21829cd4e9f)
(k 6 10 0x82a12bd031bb5928ebe4949928ec0c1ee4fa15da6287d13348c243982e9cd22a70f729e5627ecd488f742aa4399da0e67d29d9a3b4519f4a74e82754e999db2b11b215ca7e0b19))))
(k 7 11 0x95a74ff15a629271cd6af908d39847a7e4e62b449ec0e3b010ed688ed18b1d2568ec160616eb51038e85ba865293bb48ea5693c148294b40e3ac57cc4c84a064758a4cc4d6672b0de1233744d164ad4e2769bc243897250ccd1a22ca762895ccca74ac0e0b19)))))))
(br 93
(br 102
(br 131
(br 79
(br 129
(k 6 9 0xa13e4c919288c344edde0be8b19d8a4da0418b33888c99dbc419c8776ae4a18be43a7648c92ced36d5)
(k 7 11 0x4750523aef23a82c84f945c6491d4156a8b9314751576cac40972425171aac922e84a06361dab91dad5318ed1db2d4847ca0a3e56a474f98493d8bc6ce743095234e69d9fe255921db4319e16a3095314a2a7afd8b8952e445d42fd7684f84c8c455fe4b525788ff3c4b9769254647f85cbf4b3494860a18af112162bfcb9888950c639ae48bbf41cd721cd2a90c65ab33))
(br 76
(br 64
(k 6 9 0x1f66321617c876288b77ccc8598a4d94326cc531c8c142ef0bec54590e4dc0c83018e073ba183fc3517858ff7788695d36a3)
(k 7 10 0xff24af113b64c348690d3fd8af921a919337787f21c15dda9b819b48189b21e4612977ccdfe125a2a770321677a433378848dd32110b91c35aa8b08799911326064249b9184c5f32332636212185f32307b50b249095181c461a3f43f4c30d262ed6a91f4348689b51b249291798bb5e242cef112435219198c778f6a320dfe95))
(br 70
(k 7 12 0x7c8b53b5de354849117d8671c5dab981a6c6aa42236c57c88da43434cdde1728581a9c4c5dea30710e28b8b88b26ca72e60655494bf40e73394c5442929a290315f331ce2aed77a840ef94c24ed50884a32a11927ccc44a6127c9db615190925a0e6fb45c8bc8e8af91de95bb4e21da712468b90342e52a17e87328c7b888ed22eaf12131a9daa95)
(k 7 11 0x8788a543bdda252ef22a92a52829fd02a11111d4ed4a8819fd0b10994bbd02a30712128528d029b11653881a1c25afb145495f676c0d72814d89b088bed093b536810f14450d4854e7b26686a2e81a1d2ad513309b92a05422066a92b3bcf6a70c68b9173b59e29ced3d91543486beced3aa8d2ac9))))
(br 116
(br 129
(k 7 13 0x24a9f21a9926a465256aa24558b5444ea7692552521236949da6d4ccc426cc54445a972ed276d54f87dc84117212068aaabb446e4288cf4fd29f0d10243a17254cc8c07119ca350cd5021e455a448188820556a176838ad47da4a916a90b2a636a4242cef40bb492a62aa94729102a7c453315)
(br 119
(k 6 9 0x45431c742862aed2623b62a7510b8aca48aa3a76a7c4f94642cfb425421470b9491b43445c2d098e884a85dacf129506362051b7d91505d8ec6e127fa1a2530d33d3114b94c561699)
(k 7 11 0xff42daab51fe496163ed0b3fddaa11f67f8989c4834961699076cadfa0754ec879a91931643237f9351572524224c5328e6ab985a7c42d328a91b1330b6784cc26470d099848224ea4c5331b1411b50d4cc8dfa2671d4d42e53e3f4c54cc8dfe22aab1fe84a2228d118a890a92a391a65f6c7)))
(br 119
(br 126
(k 7 12 0x2343163a99232c90a1768ed4f92918e81c75092531b4690d0de2ea528ec6d33311da4f83b6623b4fb4ccc68ba52a14692914f63a1a8dcc46389eccdfe24c44d4c37d8e37414cc54126c58b8951418ba4cc9234a08c598a6636f92127d9293c606474f91314f9368d1e29932636cf)
(br 141
(k 7 11 0x28489142cf23b0d0789d4cf22b291354894338be526ad27e2366223a94a04508e24c63a94a362a2550d2b5f221286a0485a132947486a12224815abe59ea312509b3692b31819fe4f4988c967c961232521192cf0551d436a55933186862943494c5290ff278499b435a26a7418a886a8c256aa9898a86a4df299)
(k 7 11 0x475091294cc34f908945612819f6207153e51a0ed424cf03678f933d5a0c57cc5c4c6071d27a31e630913d18f3181c5498a42325310becf456070d4ccbc768894099212981a16812b59e296456064c4a184ca442e2a1ee12c723af1121859434ed3f81c353325)))
(br 125
(br 124
(k 6 10 0x86a5419e42c51fe86cbc4b5314a89b8684dc0d2324d8b1b0389271b4490d1311c4ea558674cc6d114aa8c88922538914452a444ff4552d14355cd4e2ad)
(br 103
(k 6 9 0x4145c92a4dc440719aa5556fd08da7e81868911fa868399c6229555b5449517408849fb49496062048b1169b868fd4550d21a55c452a9904990e9588824c8788a55aaad)
(br 68
(k 7 12 0x14251b1dfa8d092a05470508bc6c8da4b0d519034344d54151b1dfac908726c9511726cc58a8c582a06367f851a3715095a0bf58e48d274bc97c8485a873114f0586a6418c7f8684c65e8dc34c740d3621a990718da4d5a45c4cc354e09986a549893146932c711782a1a525258aa0546d5)
(br 54
(k 6 9 0x1278aa0a18eed9291b4be1a992b4415355063646450b2486a66462ac81ae455bb463a1a9998bf48ca1a4650d9f848d2456d062a4651723663bf463c542a91621cc98dc3662d5)
(k 7 9 0x31c31d5a19d8b1126a868716387140c6c519fa2e622648a326ca76a8814850d4cc8c40d0d142c90ed4aaadfa086b1d569114e42d1927f1143556956a8fd4451522a91c848a911559aa45637031da88a2a91b1c256622544f91c35325f)))))
(br 134
(br 106
(k 7 11 0x2322426d4dc6c419730b16acf08ccec9991bfc4291219f11237314a93211b45c548bc8d22fd1274d50b466c2266a21335136814502a306b9da7c28ea299918812462a0fa9f146b52b4929169512742d0290a659f03)
(br 76
(k 7 11 0x10324681c4433c43cfd0981d0c918494d62fd0e3648d1146c318c9446634381a6c8291b2228323688a55f220c9489faa25f88a542a31167c9607271fe2632f44417c87a194f1b7c92344444d0cb1a432f0be35c6e06c523620c3d94327ef167a562229e9da870392c2c12b113c59e42d1198911554f128a98c6df212b110a33112a64a8646fd)
(k 7 10 0x102b94fad492956911fe9509125622245f228592fd23a2a303172931424db3e0a7e93148c4ab3e228512233e0a12b172d4ea42d03455231259a9e224f2582b3d0205526e36957c832c9492a84425178da2292a5592a31e23f6524c429f0398aac4ab3e221e2890a755a45f2ad)))
(br 140
(br 129
(k 6 10 0x444369171d09f4491a4452a32542670fd44662192fd446468504ac459e444933aab491882a4c8d3251219288a6a9567a8c28650cfa9f5c83e8cfa1a4d5a26a892cf232229ab3d2ad5)
(k 7 11 0x1237e8f1569ab1722253d176a81ee7e91b55da8488d9ab237f86ac8c444ea46893262ab768539573148dab2b7ea544142460b25518f1414ff8888a96391cadfa11748dfa48dfe95121829fa7fae5aa9f1fa35428daaed4245c92250c167e1aaed3f66246cad3f4d58a8a30a36abfc4f946568c9508874abf646c7))
(k 5 8 0x998aa3688bfc7fa368ac1448d3e2469963bf41fa88a0d2346d32f9)))))))
(br 92
(br 106
(br 129
(br 131
(k 6 8 0x1061daad43a5418c8758a4c3390e0f29521a892344693ba19f4c69f21a1fb457d96a0da7119dda9b)
(k 7 10 0xc3431027d4048493556bec4be02a88b588c3446525476021f4fb2d61a23a9f769b43ec834a88d1d4814d8fb43486a327d936515191d4653b1f7174fc8c869f610e9523284a369356893404849db0d3ed561847d0c3432ab01035d5e9e4ed359591154521a1c3499a4a46ca799e6afb4fb3c0c3434f8499f54628c9f80893a8c8ca8292a7df6c1))
(br 79
(br 125
(k 7 10 0x11b055748cbb42accf18e2250d2782cb44c62291bf44665a4b5fa3b52393c5c4251b98917236a1b3cb1c1d239689b2a3199f93148e4f0d0be19c31a8d1224f3148c29cfc7ec6cda122fd4253312651d5f39c6d9f35)
(k 7 11 0x4ad213e91b05246ff09512b3148e56fd1fee91fa3f63655cfd3b6470d1fa9392645c44c746d22efd2428d99935424fd1fa4511b2191c043f47ebb6561fb2b49890a2e7324c4b5213f4ed399113b4c72ba191725b0d484679183192139a341c4e690c648bbf66707))
(br 74
(k 7 12 0x10b109468fb05246ff266769238bbf44ce0a848fd0674dbb656286919fc57a0c76a1e2f0711a266633f6564f491cd4fd1471f11b318bc0433cc12167ec1d1b4991b4fc674d8a30a325ab1b19fc44a1e2efb0a30f69199e79246af939237e917093ac4fe27e534d9074994654d0efb969170e62f90efb8d831c1c224c63dc8e130d)
(k 6 10 0x40483923809f6a7216809277da8c33cfd8d8911da3b67e93262a3858a391884a0c2be0e67a4c9d818e7723849238da9c9d890cac9098e0e4259e1f6539fa6c3ed124ec546c71791a8d030d))))
(br 118
(br 131
(k 7 12 0x50982425471713628c932349b40c0c514a72069b4684ce2e11459204ca1cc47434eb45102b549bbc07ba2c44a146aa48b8879283d8cf2b4ce0a4151a0be38a048d246875a91d21a92cc40fb2bb1a66266812f93348d0e19d37453aa7c1ee122567b2623c4b186ab48bbf6c620ca32767b858ad1ed0e95)
(k 7 12 0x8ca1b0b216a310d1358cd0e16ad13ee9099a7e1642d46434c710386888a4b0b3da555a4d4235f6c740c46bbc19cbe3da55fa0ea9331d0316a3aa7dd3310b15690d3ee222568ba544f90e46bedfa033c0cea9f74c8c11177a4c0f30388a555a2068bbec4692aef7e8a943484bbdd2cf092a4c9f819031254091146a7df610384a1688a35dec1))
(br 90
(k 7 12 0x88bbc20a88c3488bbd46434ef56cfc8e851bbc2ea56233120a4348ea1b0b4091d77c1c4164a10248e1a7b888439f475415d210e266ff3acb50d10e205524dc1444552779264d90926ce31d83a7c8291d153058387b1333da7e2221c3be229356b3c23b0156899a3a8925648e1a7b8883aa1b112463992681c7480a2290c160e8d)
(br 86
(k 7 10 0x10a77aac77a4c438ef0ba9555925434ef24a3ecd29549c448687d8fb92c452a40c3c5df1d1e245cfb88c3526751112134341e061458faa602405117786731c497e81073591a0e910a2c765f012067da46838fb3ac461a8d0fb4a83b9de9124ca7884a0c8791a55fa1dc81a628388306d22a1e469124c96867cb429c6e2e21df684a561ab1)
(br 126
(k 7 11 0x4993155a226919f0506d50ac48b898a24cf7d9091f443becf12e84459e60bec49a2f078285f0ce43a2f232528b90e82c1c4d6c68d9033bccecf58a543ee6a0cf354f84dbed8e444b13052a4c4809014c50b1d095989093ec8745e4622e9560c448389f23e515f69560c149210b1d11b7d917919090a677c5d83350b2329094a8854d4e241e1729099d251783c15428d)
(k 7 11 0x67ac44296307084c1e52a30f667a4a8b91b28df7111563ed0d51909236859f4f6236856791b4fc8b90b95d15211178da673d1472d24b0d8385d28627e3e27df72d608cf1333dc4490a2e0c649d15f625690a22a91454f5528599c1c50ca1c84a1c0e124651f2ba9ea862e15e950a1c84ce484e69f7db051b05))))))
(br 127
(br 131
(br 119
(k 6 7 0x769332d4ec27ac528b1db1cac2d4266c741498b551c6c48529628b115556ca62a504c914646993297e82b6aa5095798c55db33)
(br 124
(k 6 9 0x3ec91c24ad12a56a022349b8e8871370986ad442646ed11f436c614f31126ad212a0a52958d9452b44c5da750add1612a0a5646fd13d7d91b3ed264844cbf646c5)
(br 134
(k 5 7 0x14b09996a969dc2c544fd0e657c86c72b0d53f54e28a994b5f67687ed2e1323)
(br 144
(k 6 11 0x12b3ed331f699a34858949c5113a50196a0a1467129c82933018ead426d6a3a5324f84ce632d2673d4ab544c87da461336d4c6672d25699a473d4a96348cb68a0db5053eccd3ec5)
(k 7 10 0xd53b50520a8e90196b14264e2538769d4d516350c1692fd23a20345829fa768a5bf64628afd414ed418c5252fd3b428263adc1666a91116a8c93c4544544c6c599c465a1524f52d62d8e0a769310ea48d33413b424e8247e930523699ca5fa95)))))
(br 96
(br 119
(k 6 9 0x8b2c4ab11a4465a0917d8fa8d2662ac511a234995187395935116912827d8193111a4ac244c9624a53146c5666fd13384a160734695a55cfb490993ecc62aed)
(k 7 12 0x4cced202d51058c9058089311b057d896c4480b545151a2bcc62bd270508d1aa94a0a93126b18cbf6569511a235196a9da1f72d4758a46c8dc6429d8ae918a4edab019a84b622c518a8c91d80b5449dd2ed0a72658a4a8e93149533bf423439b160a18a4a9cdfb1b95a7c2b446b15f623ac580be49d93ba78fd4146a9f6563f50510a95bb5d303))
(br 124
(k 7 12 0x77a8486a5416131a561a809deb50af5bd36438fb1094ac35da0fb96a3b0110f0d5a91540d8a99077a3a999898b1b12d25495c050d5a895a3681a658b11146455225796224e62c8d034c90349893c04fb40d0e4b493a5b2b40e2225a24e6afb1412134949bbe36ad1234c91d15a42450ab6922a6959898b1b778539ec4c94e0f7094ac8e1afd)
(br 145
(br 106
(k 6 9 0x464988a3a4c342b44852aed8c8ed26b09485d22549f808ed25441a8c4a846a2d075786cec7d91d13d3e95328d3d4dc85d223ac712f8ec86022547692aa3263570d631cde4594931cbe1a99)
(k 7 10 0x131404ed43962ad23a769154758a47493bb61a9915a7dc6c86a16549624050d5a91d1218ea658a23a969d43aa84b51164d90eb121a40d0d9390d47552526169976ba42c4469635b16276a54a2cac2c4c9a78a725683038c8c508742933505353aac48186d63895d0552997485392b291514aa64b13261afd))
(br 138
(k 7 12 0x26a90c04ef15a4c8a0a65df0305a98a9f22cc78090377851c7c31d47337dc4419d013ed3e15b01146fb6390b8691981b5408d1f4ce4595eef99886cbe06fd0b0ac6734f98e27cc740e321466a98a9f18a51b1df611d98a3417d26b115a15a8b1093da851a58ca458a661f449bed5a0e3315a9d44264eabaac9894154e7a2b4c5a4a65df1b)
(br 152
(br 106
(k 6 8 0x80ad4b120299041cb6a70d20219d1b95851cb50986a5495a7648666485358da7c3166620c93588870c599a0d5a4043da5546c7)
(k 7 11 0x11d1deed2a70d126ad28c768ad1de9986c0c0998ebbd6a62c6c1f6a396a0640c22e170d5692d4d5032362665aef24e81c356a0ef40d1d54a6b1b25677cb58b11111484ef5a85aa4c8ea7c4465a153338ea658a31cb1077a6642b576ba49384d58ea31335315338bbe363a445c36163a48da3aef9993353c86d4433a664450d97a2c4f89944c6e06fd))
(k 6 9 0x1d2889f72742484a0a16a6295b35889111ab013bc77ba63b331de292a0aa31d44493c6656fd1353ec82a6b191357e9498ebbd271b)))))))
(br 132
(br 106
(br 129
(k 7 10 0xa1c344f9274cba42c53e11ac15192b1920e33d5a4a8c15193b50d3e183274cc9456a4a12aad838ad7486b26a8d19e83ab60224f3f4d54320f3b86a444be9e4650d2889aa2aad44901609014348d8ad97bed9e1da86ac49f2b60e8721a8089924a5acfd1224a28e1b3f27697d3e2a15fa4cbc46a3a86cfc4ad0c86881255da46cee0e9b)
(br 134
(k 6 10 0x98bf4678a1c1e52126318e643c1c80b3e5efb1025393e4d891569012459226d62194939f4af0d6378c69b4c873286a598c18d32890e6489ed2b23)
(k 7 11 0x19efb202838ed2148d20e7d4f901305074ac844f95a4a88d099a86b14f9f4ad11260a46958c88a95a47e3a12a8fb05fa234fd83ccc7ec8e03170e91027ec05320933eac480a6491ab62a4041f64e80a6442d2380ab4f624701246fb216918877dab512c7)))
(br 90
(k 7 11 0x41c4ee0eef21c77a4a889173e4ef8389aa7cef749cc818ad7c8710fe21c7346a5481a6e0f2911d496bea191d7c9052349093f49e073d2b5f61624cc0c9ea7dd21329b11a731f325112568813e89950c75df1b1464696208d3be0e850633bccf408952251aa33a4e620e853a4ad2650e20e8d0c6a33a424e364ee064049591a65370d)
(br 86
(br 99
(k 6 9 0x454b12647c92f4462a3e562216999ec38c5488a8692be55649485c553291097c0d238a93310d40533233d8f94d492c451287)
(k 7 11 0x9520f031554964610f257dbe4aaa4a2c9432aa929952212b432649357bbc2c48aa349921e0612afd4d51524e5790f257c8889498ea349907d2be2a264b1929748977c6c80a067c892c2d1b24b0350dde183033e50eab0a14693220e67bbd620ab3dcd52926483ac4498419de655893255be522236a189591a34995783b92a81a0d0f0d))
(br 74
(k 7 10 0x11ac11f2126af1437c9cd82fb07b7783bce6a183bb47791246c8dc5e0e13243839926a10e74377c6df23e48b9f28d22eb11274cddf291f28b8991cddf1b60bf418d620c645c637cb2546276632bc31a6c892464d90ef94c850e0ec926464c6cf70d)
(k 7 12 0x10d0ef748fd246e963891ba61ab11d28383a50345778a326448e2ae986a84559018b839ccc748b29ac6dde246b18681cd42ef46442e42819de55ba450c35da851824a439cbd428c899868919173bce6a11432914591c360e091d163280c5c304a14a66622c4c66aa18dbbc4664698b1c5541cccb3177be4838f919f358d828592a7406470d7e831cf9264fda4a8410b1b3f54260c660a8d)))))
(br 87
(br 106
(k 7 11 0x62c1c62c04829238088d4760e2470126651647078ba2c3f582918c122e4cc8e0248ced039bc65b2b0c60c3054952691849cad4348e4218c831cd238bd160e9508b3b6162c4ed404da8a84892a49d330191818d3281244489323b52ab11214c89348c760f0d)
(br 86
(k 7 12 0xef3ec76c1d1b10191880c8cc62446141c347d9f283907918f948e3650de250c9294e4aa032386a648d9e2405071358dbed2a3ec8ac2c99c1c3f515a0a6a8e91588c6c8ebc5de46df2217013c4fb3b51523b07099809228ebe61a93)
(br 98
(k 7 11 0x14f0d286ef046a9c49c95f224d3377a1a1e2c93e4889f23e51b4511a2371749c74e30721a44844c452a236897c8a123a89256f955891116a10ea4388b3daa592fd02ad12937788e97552e90fb408485f67ec45054a8fb7c8459454abec839457dbe441e528091746df288bbd1a1117da2c2368d7dbe43e51146bbd56c1)
(br 74
(k 7 10 0x127559451f2ab508436467c8734360f4558bf47d8630c649d160e41c7da03237e9077688398c308da3ea4ca2936514c72386a6426641ce68d508a2c66862c5f63ec498fb1f4e71b12b45cef3ecba9189aa34b139d15fac1)
(k 7 12 0x50c1c83a0286a64266a13ee02c120e8ca021430724719405527c92922a80a328bd141ce4efb2533313550c6dde454f91f2244a13dd161afd04cc5c3daa460bbcfa1fa60bec7ebbc8e8f9266efa2c1d421e288aa4a128697a164560e29d2591a661a2a50d10d4cbbdd2ed)))))
(br 142
(br 77
(br 106
(k 5 8 0x10748d031fa2232581a253ec51234f9016390720b1b869254350181a64435018193eb5)
(k 7 12 0x94881a469963849932e9496362528d98ea146bf4839070aa32c35324344360e9199ee9548fd48c92c2c216ef8ac1c869294360f0350bb4449921162064a27d4f0342891a0e639058da7dd241c94a1a63c2c868fd63c8c3e64649c6c12531d5e2297a364460218c64c960f034cb1477846e0671468988a117e1b1b23686c1d3e207070a177c6c4490b50a02f124678892a233f243078185f494ef8dc3532b5))
(br 106
(k 5 8 0x4143153f0718ee913348c51c2d8e246713153e1326b316070120a4064e15a8b266070d)
(br 98
(k 6 9 0x3bd07099808a727e0e266068110777a072913e29ca98384cc0c50a4c9f1cddf1b09f9290346d0a5691b40d330d222749035691520323246859438197d32c7)
(k 7 12 0x4cc351920e60c0455895ba464942ef8d8a294e15681a668b117a4c6ddea10ef3995719095a668b55c051afd1f23e43e5df1b3c50d4983e4caef116525df1b2062068b9da2f0d1153e5dec7468f940c7489377c6c3e622f110b788cb0d24681923459254454341b1d3211b49bbc9ac0c4ce027ca0685b1c436364461681a2d56ad))))
(br 77
(br 106
(k 7 9 0x42d0712f7da168d8b12029991c3448e02838589234cbf485a0eed958fd0b17dcb47dc6e1a9514144488bb60e25b2b2873f7d888a6afb4349abf636243074044cbf6469f1fa1fb2380a1646c7ea2a86a65f6c7)
(br 118
(k 6 8 0x22afd22297bec7ea1b231434c9467898f0b22a779f2257159492b78821677a66c71586c1c7e8c7434c9519d2324b53c442c360e2a3232d4f131c2c72f77841d8e86a8c353303)
(br 126
(k 6 10 0x31462be43e59e50911629d448d5222d11868318be2bc8d2a48c819f31b10a2a8ca444eb0d061918951d622c762a6448e3639a1ab111b7c8713be5225473435628d)
(k 7 12 0x7d9d592a3126236b13e6462172d46e2242c81c4417e072f0632a88197c633cc1c2fc6d9299216818fa0819de7d74ac49920e88903222ef8da362a2227cc6e5a2347ca22a32067790394891c6df23be229986ad411b11326067490140cf91f241c97a0e8db24318eb1181c3532c5))))
(br 106
(k 6 10 0x10524a81ba427c22e9f60a55fa146c711b2fa4a9f8a860c960afb1f610549946fb40e4a495171463266291bed2b0d15627d1a12a4fb05fa2661a4d4770a69527e28d23a8b1d5b01)
(br 126
(k 6 10 0x99099418f9569472d12a77b04438435f2ad4987751c6c6294648cfb54962192ef25648d3e77bed1719258c963611721d6295105508fb4a98a9f609cc818ef2f9521c450a153e3e52d11739c6d2aab)
(k 7 9 0x8c8c180a3413f057498213ec146841a46991f6808e93060a9f96b148aa02495f23bc4d49507f7d9164af955888c94808a37dc547d8ab21c41a664af963ab40b18da1445cfb64a8d2a41422e9f88a1499628ab1de8d24a7d91577ac45595214391a0d8e9924a286ef255257d9254cbe55b0d))))))))))
(br 97
(br 149
(br 87
(br 131
(k 7 12 0x5ebc4689055e92acd0e966a344a9058da661f2671d494a2259668435f282b448b93d94a0449a2c48af5e211f170f64799246ca44ac14bd8ab144a8952f4c98a8bd78878a64a12559afd0e91124a9c4e60c538d6c5e91166a2a0de711760a3fdfb3345829d432928a53c14a29323a8a194a0acd14574890a9e1abd0ea4895b44b14f6a9)
(br 126
(k 6 9 0x3892a0c5649ed531b25288c345e92a2f6ba264bd2559a4fca2a5280d5c86a027b54c8c8d8bd1d2a925486a029922895253232024a94335b18c521a8094262932a964c54274c947850d1636f9)
(br 116
(k 4 5 0x3163aff0bd2a60b3f1525a91120a8b6299b15)
(k 7 12 0x7d85d82c5421a953f8cd414e24352962be45e8c98a84ec6c3991b7885d2f62ac51054dd6a62882974691d4634e82c471399757b277cc94314cd8a89d24e952d48ab15f208b469221f48924552c52d4f7111257c84464ef907f24e4f056892544505093abe7b24e37157d87c9e34b1f3274448acbc4588ec84c93da2a7cc6e1a454918f916a5ec564f2524e8ac460299))))
(br 129
(br 51
(br 103
(k 6 8 0x7688166a845e8a8aaf25444c69d0cd3b5421db07548a11dad14653a8b20a4659a13550932cd2764a0e2cd27622ab)
(k 7 11 0x88aac2f5224469e4451d2f5129b08897a76a6d62474cd1d3053f4ed50838bf4e9445563e4476a3074e9ac45507509294453a0c5888bd749faa91da41d8a7ea849d45823446bb5d27ea231555ccc1d2bd588749a2b14c88098a194f174a2c7e9d29b549253f48aba5115592324a68a027d90562be53a7f))
(br 69
(k 7 12 0x12f23c3f49a93194ba42662b11ab9154796e1da7eaef2983ccc107948f9829c54220a71588fd4c89f9dc27465838829f5f24f5ba4c22a82aa4ab0bd415522f556717488aa44c94c8aba6ef926f1547828912a90e244a64919017ca756e7f10d8d8ea236888cd8c9c49a9118ca751e4053211d4ebb50d0e237aa60ecf)
(br 63
(k 7 12 0x315512744cc44fd3a4918348ea9b1549d42838a6dd2244c9275332f07174882a4c1927521a6c2f66267a2aab428f91d4c94cc6c8d92fa8880d8c8dcde2a2d44a9a2b17c82561b1b1058d951889c59e20a5461b1b1514a4972526b1126a8e9012c64a7e93755e22f94ea3c949328285aca50527ea9125404c57ca7496b7)
(br 57
(k 7 10 0x1075093b331fa245d28daac2dcea2dc719491b3e60a1450558842c743f63a7518a7e8c5428c53896f2918a7e8e25bbe53a931f21fa4753d62ca60e4bc2f6ae23262d5d378ac6c62c1d0a1073e53b294156ea7)
(k 6 9 0x839ad0a2227ea0e6b48a9c1da88a3b07122f938a3c64825adc62a652220ea72c50a11d62c1cb75aa4c0852660e6b538991f2b721a62886d7d6e7ec1d2621a76ca5110d149c74444d649be51e9d)))))
(br 69
(br 141
(br 103
(k 5 8 0x23a7516494a3b0705986be411aa12d62a789196685d44486a143395946ba55305)
(br 63
(k 6 8 0x749644493f7885e98ad10a92c51ae98ac14589524c61afd16a4e97a1c459628bd275a23243c53a4a9661af9)
(br 73
(k 5 8 0x3144360e7ca74b51d23e4c97e83e4e2910f1389660a4ca848288d86871255fab1)
(br 153
(k 6 10 0x344e90c5789298ac1c66952464689d2a9314b79f85d1d26f314b7838a9314515d3352dd118ac1425271325528e895222719887d254c98a90512ab11fe3a4de504baa92de0efd)
(k 7 11 0x22aa93fd0722a83a1afd09d2d6522a4ea4357a4cbe4235423a552152fd1e29d0fa478e2bd09d1c49ecd315221529ac146898af91d22ebf40e29d27bfcea18af9162508853a552232712153b05082975420be5d54bf4b23f5935b)))))
(k 7 12 0x1110c92761afd21a2a5e22153a3889d1453a8b2f1ad85093acd454acbc4d61fb1518af149c1c4042a63aff74823e2b013fe227e8ed44441542c5059828733c51558bf4335324eadc18abd788bd80862cb6222b3118a9fa3fc3e86f629a42e9fe5bd160a415292b294c542c9d31176aa60f33))
(br 63
(br 141
(k 7 10 0xc92d44759e9d2a2bd135262c94461a1322656288a54c98abec2dd527890d13b271a2f12223a90d5baa67e49c5e9a2f110d429d2a9678c53a4bd2545bb462b05172629d2262e95e888c543acc52a4451526a88cc61afd1135a88e8fab52f64a414bd3f52a2748a932bd6885a8bd1b53a4aa3c2760ab70953aa661a23c54bf44153ab715233a658af9)
(k 6 9 0xf92a2ab086ac5f29d09d80962414f955a641a2cd8289d808b12ac7b265f3111054356254ba44a9521ee1a435f2fd0a97ea0a10131a0a9d265f2b7))
(br 57
(br 141
(br 124
(k 6 10 0x5aa845a87e9d4bd4e8bd4a8958fa3c5a98a7e96220a712dd3a93152314fd2f44892acd3884eca5055ba9c254f6ab)
(k 7 11 0x54956c515653af466bec539e30d053a448d548754a83892aab29d7afd17a12aab1629329df61d242aaca72f43351e5592653b448890a9582817d5653aa45e8918285f58a22957ec544352653853b141230553b349d68864a3a2460aa75490d252fd1fa8f87fab25d538c53f47549c152b07))
(k 5 8 0x3a45ebf5111422a4a17ea2292896aa56f151174e8ab88882a756e0b786a75faf9))
(k 7 11 0xd11073e4cf5ea74829f23e4fd11242c15527b0bd8a99e19a62a3df22445c97a68a34669faa13daac2d5e266882bc5151f2cd6883a56af10e95ab349aa6f155e8ff44483a2a7e9f3470ff218bd314b53d8829f27fa22433e90a20a7caf47544d6d529b))))))
(br 100
(br 134
(br 141
(k 7 10 0x123491464c8b7266464760e4951721c479d5f29d0265469b132b7408b70995bc4d1622d171224d87cc4d167521c9954b344e942548a12a4ea274812a48b438af8b8539fc3f8f6a92268b4cb143a83fbe51e4c51548d07152f91f61fca97ca0f17519114c48b0f6a324288aa53295)
(k 7 10 0x3f67e8b08b4c96e4444e89b4ac954628c8b7ed2c4444e92b25a58889ed5e2128a9e34712711458458f7117bc4c1529b22e5e8389b25e9b9259fa2d6e27e1432545b3445a749ba7f0713f4d92545a2547031ee0eb3f5787f274af478278ff03222f70fe1ed52af4c8a927e44a0e8d0319ed424c93f49512cd11292a0e49df29d27e24f0924298cfe4a1123dcfe2204f3d8df3f83a5546fb))
(br 98
(k 7 12 0x3dc8b0fd7b87ea2d4220e8f57c5c3ee3626af73ec7ba02455f69927e7b8888d9172303d8ea93c6e322743dc6df73f7e8731f63dabe0ea90af10ea9276225ba0e7e88bc74fd8dbe446d072850a10a40516a1116a97e883c748ec5480a0efd4c883a271b22c45a6d6f03)
(br 126
(k 6 10 0x9d404526360e68dd262a838116854e83e88538d16373f8c89d80aa4928a74563226a9d80949136a983c0cf9)
(k 7 12 0x1177b91b3c44c4a18d8b792c560622446d46957c88893145637038c8254a912a998a9317cc6c8ba07251f25483da8d2b117d851a5427efb8aaa425aa34abe4519f65249fa6f1506b40c95370383b34485f63ee0644d035b822caf89be42dd1626c9d4a5f7039289fbe44551d4a5310cf254dc0e0eed))))
(br 128
(br 129
(br 94
(k 6 11 0x33c436462062a991373f9374d93a4c84dc9d4dc8cf9296cf51c9422e6a2b32f4cca7cd62a4746721a99a2e622e44d9f6a5a7646fd22e06722cda8d156899a88b26ca391ba492a5e918a0ccd1707)
(k 7 11 0x19f111329d049c4dadd3b257c893a7493c36221f222d9ea311ae99a883cbd3311e19f3551d2c468b7495073a9329b8ead41568d749154342664a83a762208b29e6e9aa75f21f291898d2e224565e992dd078eb1433e220ab45cc51d6285c93355c740ceb9918a18a88b2e59f35468871d445a648ec1d3afd))
(br 153
(k 7 12 0x1051462d4c5359571714622218a46d6dd27ecd4f63a4fd55aa42ac51a0e8d82827622af62b445490782888c55073f52a48c82c1d3a415170e98acd49aa0a889118eaa56a4544e9332322282c1d8a8b24618a8b8a83591f15518939c4c592845c54458a35cc8dfa22eaf23aa91173108b5488b51c8dd20f6a30c5204ff8a9e23153154a2e0ebd)
(br 125
(k 6 11 0x1352230d3f488a6b1516a4ebe48a9f2bd1f28ac5c8babc869354c63e21aa38b8bd3f646f717a2f505435320af3693b1743445546bd16a579174ebe64a20aa9146bd7489ac5c8baf5fb27)
(k 7 11 0xaf08ba04b95a849cd68112ab95e93aa315e3d811a815a88ba053a1fa9d5e9ad474b26c2a57a2f62a17a7128c993f55e2f499495110815eba4fda588eb142a5d2bd3f5ee8b0a35ea2e93812d3aaf536a31528aa2e0e13186d2c8b896aa54b86845be4459ed8af720a628a318a4eaac7b86c9e2313))))
(br 142
(br 141
(br 131
(k 7 11 0x7b24c4845e9a2549c4f63447eaf44daa4dea30cd2a5461125aaf4a94d99c498a1a4c8139c5c22a9310d4db3e8a102c52f4f90c566b443288d2c8e93a8e93459ea9ada2c4f5312a4c5262fd0bd204ae539269bab88b0e2930674e8b538a6e7f03)
(br 137
(k 6 9 0xd13c5051ee67c34548a95a90d3459af926a15186bc6624d4d18a862a9737131a58a1a394762ca45a91162965f28b132456be3e44ccc4cf071b6a4b5fa58f90991c57a296991c48562cc6af03)
(br 116
(k 6 9 0x13f50aa50d0a967a7ed113f1239fd0d52fd0f73f62e868ff688754c4adbdcff54b3422b05688fd3fd0554b14829171237ea0b3fa18cd20aa90757fcd4829e244cfc44c5eb6bd)
(k 7 9 0x2864d90362be409b2deb689668893e58b050859099e24288a628b7b84c9fc4ccc42e97a554ea4cb3de226ca90fe4d98a8f0bab712253a65f22df2133c274fe1d49917a7f988a30754e9fd9ef10bd152b52743aa64fe0896693aa751be6870d))))
(br 129
(k 7 11 0x1c4c519e91bf4175126789b52d6e26d4b428a74c855cfc9fa474b88c349fa6605bc34c54ecfc9990d314719faaed61465cd6f3f48c5185ea8d365b8f962b4697252665bccf18a4ebe69652c2ac99a5be4a5b3e2226e5f131523a9325e8265269d9f93707)
(br 137
(k 6 8 0x22ea31a28a90790a2c869f213af9928495e2f988d2c45525445173314b8685bd2cf17c8a90f6559dc9084c87b55b15f24dd3186a2e22f7)
(k 7 11 0xf70c5889fa3dcfd5ea2f190c52062e1fe7b9ec7f8837baac7b9fe8b5483c6b6f7262ff5eba40b751c7e0a22dfed10997c8a3688f72bc3da8d7a2f4f9092a8df27fb443dd4e3f4ff51ba424a35a655e1325e9ad470da587e9ef3f4d9191ee7eba507232425d283cdc3f63283a747ea0e2a499146bd74bfca5c351723))))
(br 72
(br 170
(br 129
(k 7 12 0x10711b159489d88b144652546cfb3e91533d1a2267db3d3b051294d4e992891ca63224a205d3291d26898a998a89a9c513253077c81c5f633e271b0da67c960acd20a8a823d9efb1f28ac4e368384551eab22a7c88d9c59e91a8e4abd2324650713afb39826d7b19237070a78d972172bd2553afb91bf449436c6e0a9aa222525ea8cb70fe538d69991897ca62a4bd114a60f0d)
(br 134
(k 7 10 0x92c4df23a492a22f94245ebf6474b0fb91c9c888992f5fa0a74cabc495f282a6a88a8df73f04c97b477d8bd8a8bd4160e2f43dcd44e92b1109347e4e47eb3059f8fd24abd087888ab2f4877ea55f31b)
(k 7 11 0x22266bec3a666336363ed1b9fc148d87dcd646fd1fe4b4cd83a120997f9f6cd8a91f41c9fa4efb11a20e7166c6e0ad12363153f9291b7f88dc550778845c4cfb2264fe4f2508b99c1c3ba7e27e713459a113134589f9bc67cd64b1b8288d867c6df6732367f9194e973237eaf42472d08b3fd0538c6c8dc957a27f071073ed354c4e31b66854c8b8dc8dfaf9)))
(br 177
(br 134
(k 6 11 0x3a422d36fd04ccbd074dc0c57a0648c1ee7e2be2a8389591ca42e4f7357ebec83845a66468a88ac5c7dc8d7a1745cbf42f4ee3ee068ba15231f7159a849cde0a2544b4534aa86fd28653a65f31b)
(br 126
(k 7 11 0x45cbd10524622f430b946cc6373554a06e91360a9254e7178d89b8191740c5052dadc6c62a632345c1c55a468b9238193f4548da0611e8b2ec1c5c98b235ec649f871254b9146775e8bd1724a9743a59f350e7238b839ca425683310b967cd439c8e06fb)
(k 7 11 0x464fb1e3072128ccd420f292f43ed0374cd6321357dc6c46e5b077cb348390726ae98cb14818ff10b0347e361464ca63177d88d09981b3422d038c98abd83846a2cfb40c688817da06cd74c5419e7c9de361a281adc2a466b448faf4958ac6e3245c4ac54f926acf7d88b9a262a328b3ec284c54587324e2f1b838c50832e4fb46d1aa92361573319f1b46b448ac0dd305)))
(br 94
(k 7 10 0x116ff146fb0fb8492d7c851bed378a87da6f153e61b1b0559371b3dc86a2aa37d89b0e3277cc941e27b57896a2a86a4b1b12d49515435f73f5188c98b2d4949891e62c550d45c1c26c8b17262c6e0e1170722a33ea69fc6c4e973238c89b1f23e53b1b868389255c8e71b3dc4a8e20ae951c67e3ba8df6fd)
(k 7 11 0xfb8a9073ec5599f3588b3433e3619f1b7d88da471947d0707155972fb9fbf44b60e41d9a2647f9f6cd8ab4446dfa3f489a0f3120ed166be44a9724d8fd459111117cc9c889257cbde263f43e5110de9d9fa8c7ea22f77d84cc8d1541c455573544492895494fd3a83f9169d4cbe6370d))))
(br 65
(k 6 10 0x8b0b745bdc4d87badcfd41d172317a0ed6898b113f4688ed548a93f57b0745868c447bba48cbf5573311141d5e0fd9fa2e461d283abc749237e8cd274235625bb447eaf43a502414e6a983a2e6755)
(br 134
(k 6 8 0x9b1fa8b1e2274af9383b917257bc4c7e9ee4fc9894325246fd41d46fb19e516463ec5cbc493a8b231f67edc57a1e3150857b9fa78b3e6a49454db48993534851a052acd102588996887350d15f31b)
(br 124
(k 6 10 0x1ee5791649cf1136ed24e78a74938e2bd51c4c45451b35f617b1522a9ab362613a0e2a35ec4e4b1b3f4579163152d49492bf63707)
(k 7 10 0x24aed1d223268c6e2aff0bd0a35eb36323dc49c54cfd47197681daa39f9a2e90a35ec6e2afb0d16689f916a90a968b362a26c4865aa308b96bc4519524dc557a2668b2323dabc57b442a5f645cfddb072368fa0e2db1b146fb3dd238ca62236e99a8fb4944691e4dba51513f8d839c6cf727ea37d89d91c642a71b4fd461ed5e2627145c1d7afd)))))))))
(br 129
(br 77
(br 131
(br 63
(br 73
(k 4 6 0x254d511d76840c75aaa11aa76ae480a3ab5)
(k 7 11 0x2e5012448e9727521c434fd0929c4a2ed95ac48e91d869024742ba0dda24501a982bbf4ed4343b506cd12a7699b091ab1d91a6442541213258089112280892c06a66f2aa84a824bac8959318e89d80c94475fb41426463c5310e2338ae0e34525caddabd099869154957a215517683549986bec989318abb44ed025ec959a0e2429aa810a3a0af4998e84e90a6aa049510a92af612c9))
(br 73
(k 6 8 0x1d495ca450488ad4ed3a8b51d44298a9132653311922d4ed28843686c994c2438925425aa2e50a0e25cd5d3a1214294442a424e9d56b1d)
(br 83
(k 7 9 0x872449f10e5e97c669da27d7a102bd2756e631624f90a334c50c9318c9a9ca42050a628b13246f3b5b9cc4c97a234994884c97a5718e3a264204ae378c691af602132435315e95c8aa4a4e91a4a88d3349d4498d92a3)
(br 53
(k 7 10 0x133232c464b144453eb52a24f992ed122459232470110ac951af42f64a2d65644488c9492bb53e3b44097a146812f6772564b342f439ad4d54f915434146814e97b25648d52f6030908526446a75420ed13b2540b2440a1a9912392af54621a50bbd014849d11636a024c93e5e9c56b1d)
(k 7 12 0x1aa2dcb12628eb264a4756a1ab0113b6aa446ab26122f501324849325ac75462c444af48ec448e99a255ab2311d91b24ce1da64a24508cd48884ca53a54c8c4c54149509488b54260221276d2c504eb238e91d19a76cc44dd4331c25927313224a915e899262bd8087695992b349299a5e9db3164925264a5a464ebb4b58ea8ede57)))))
(br 124
(k 7 14 0x4744fc9fa9e3ab720a8a8712663b1b23a76a2b110c52d45aaf451a763b2511d324b71554881fe893398c938ea665e22c6723a8f1928ea8c849a271067669221276f57e3a998d868b344c63a54656ed11e0cf1d4cb16222f45b91f2b145508996296a2dd3a28cb75ec74c992c4c38a2257e4a1da5e8bd92b2546236cd19a6727c66a4532fb11a4757a2d4bd5b91d4c82658a2756b1d8885e89962c764b01)
(br 138
(br 141
(br 142
(k 5 7 0x98ad4afd042d56317a5ad5e62424b526542ef0bd38a2248d32d1)
(k 7 11 0xfb66c141f59a99234898ef689f626e89ade4abd21a504356130d3466e354bd265090b75e90d4ccc5de7dd8c92884cd4446af31779f64943e9428cd05110992f6825066a88cc45e9aa77a1b099ba7c21a93af8468ea4c97b2f9891129c3465e3ecd1266be9366cac7e828313aac644c8e3315e8a1125afbeca989514e89ab8d51c6bf196692524ab724a84b5498a661ac9))
(br 132
(k 6 8 0x992c491af42859a5eb247d9a3110cd9a9053b676434cd3b646e9192122c9869d29290d1b48d26a4ee4abd80b542661a8e836932d50895baf6024045b88d6a9314cc35932f)
(br 159
(k 6 9 0xb75e8c4b508d265fa650ce2f56eab1323254624ac95bc343a5321fdaa354c997831a9c3a4d537c2d6e3446516e88aac245d227cc950b54ce21a355f6c951b3494a223f5de2ae0228462c05ab1d)
(br 69
(k 7 12 0x326563f451b351d919011625e9da33593252323264a80b5480ba6766b1fa748bd0c6c95193b17a512348117a4ad374f840af4c56498d6ea712f205323254647897c4c4ee031d6a9fc3f4d524a8f10d64a3aa3a78ed324fd4466f0b)
(br 60
(k 7 12 0x354494b68f0a742e56b71259da166713586a526aa022559226480b563b2f19a43486bb4d54c44c90286a526ab36563560221b134c4cd648409aa77a846ac04d18edd480901202489930d4c8b110d4996e993b480c74649da43532cd7e866ca498bb5d22845ac048ca1a3b5d27db35ab63)
(k 7 10 0x1231db2b26280adc8f12b76ba42859a3fb545494e203413b46497aa7398d13fcbcaba562033d5065e50433593252327db54e99d895a02404d18e992572563a5259d9ac549470ba78b73bd011418c899809f6fd1da1454a656ed66ba4808a1464fb122e966b56c667))))))
(br 145
(br 81
(k 7 11 0x11d35419b25649aa811d26aa34469aa8e992631da808fb3b5928e9d474a1a8090d64a3a991da7e9aa27ee93f485c957a334fd1fa8491b22d0986b5486a32bd4887ea347e881274d192af41aca727492c2e1a918e888a3446932fd11a4cad48e89984b545d551988d53a49ac344293b258492f8eaf6024947e97b1911d6a835a627dc957b011326693a494ed3a8993f432a63255ec359251)
(br 91
(k 7 12 0x9d2d47ea4abd314c6a7094b34d51331d37c2c32484c06ae2123264a813444091d68a241d63a6db78b13242063a58992630c98698a6694431506334c5488c564ca41b931434959098090964c943a4a34509d5cc76aebd539cc369aa3459a3446db79010d19bb3494b543a67e9baf616672324067a4063a1aa3157a4ec064af7)
(br 106
(k 7 10 0x4ec8485727e765106b4f8debd21a80a645a8bd22cd62e4bd218fc86a3a10c7f4c86b1fd7b2f21a426aa2de7b9cd3e435922deef8ec6c3a5da0e28d7d88d27c219ee6323a75508ed464e9588a14c8fb0d6859631923284a4ae94057a67)
(br 76
(k 7 11 0x404bdaa30d1112028e9930d62c944959a7685e99b5186ba480895cc61afd04a465aa851a2bb5d21a2cd2f64a194c73fdfa670fe2f4ce19cc618ee912264c346391d4261b0121cbc8692524afd4352224acd24afd435923be3b1b)
(br 116
(k 6 9 0x2c446962fd1099ab34ab9624193eed13e4950680af462a1a7e8fb2d5099a9da4f839a7ca7a6284c04835ea145889aa359a2e4b118e5ca7dda0874528aef2e495c9485a0c5cc057a67)
(k 7 10 0x474bd13e8e89f4757b0d1723b50d316522d4c6648c54f8669da8690d0f1117a1d4bda79da1728e88b46e62bd929f646c7686d7da347fa3a54b244760229e1a97898a3b253ee36bd428b9284a791bb7cc45e892ac4c92b87d23b25b7c64469924c57b0102bae51a6489fa9eb95ebeccefd))))))
(br 152
(br 54
(br 126
(k 6 8 0x5052912b9488f9ac344064b0b10a77893234258debd266031d1322142dddebd13295a0885af51d9293524caacbdf71b)
(k 7 11 0x16b1d0933a9230d3b44ae1a1da8527eb58e890bb44c97a265da5ac74122998ec365eb721a1d63a3883fd3e9aaf50d16b1d4285ac742d63b0d4cc6c76823cea5b932b52f45c90b4cbb63a10b47af60325011eb52e66a8d24a99668a74a58a14ec5242109b7a7e3611eb585cd48da1680c957a495dae9))
(br 68
(br 94
(k 6 10 0x424ff32484837c04ed92a3c649fe76a6410a9f4ad019a9dae92368e8259df1d2df1b42e6a475fe76bf48da1206531a9d0b4584650b6f42cceb7)
(k 7 12 0x3a4fd125669fa9918a0ea4796e4ccac5ac061a23475264c57ec4466862a2ca3085b15169986b242d56e3885a8d2b73250a16a753264a22cd109fa96b73aad62224cab7e8345e21d61acd21a3f916c51113fd16b54cc744953e2dce93f51195911049cbf06754ecab16a7b916998e89910ab749592ed))
(br 91
(k 6 9 0x34427cd1469e44ecd16283ab459a3f5255ea44334fd0434fc3532285da3350d21aed688a727e33c2d7a8508da7e7549886a7deeb5)
(k 7 11 0x1d439a3485af45e8ed3ed568599c4459a769350679ab34ed31476ad51a4648d11a675eba48891b3f51d1a246d6a754989aba47dbf42e5f6688d15ac451a16a50a7dda6490b0ff8c8ed85ba57a851d2889112230d7e8ed494fd13f55c44ce23b2522292ba43264a88c368624cb51228089364c365e0d188b3468c74fd4363699))))
(br 68
(k 7 10 0x6ac6419e57112229dc9482a1a3550521ac9928749466acd46ab2632cd09f8d819d6f054d4d58c8409ab3513b1126b0192c245b8fd5e95628c929a2b75c833bf45aa641029d92adde2127253be3619285a2c4996e2ae228525e8d96e64a229928e1a2166728c5aa4a4886f2650ba88b588c3492a7a85bbc1569d326e62c8a38684c99ca350c05ab1d)
(k 7 10 0x236e94347496f253f45ab54748fd41636929290992de532b8683a66a67354949aa82a82b78cb3435632434429aa7d8b974a1a9f8d9051ab3512f6ac064b091012030d21b1b127254c919143017e86896aef20a7ec642d5a2508bd388a14ec94859254ec356e4650d21b0116e1fd025aae5ab1d)))))))
(br 85
(br 102
(br 103
(k 7 12 0x20a8f46cd5444244da23d7226b2550c74275da9aa9e24e998d9096ad54849437c8a5cc54388ab43f63a3f60a494a32b66a23a932427888b9e48b50cd5aa22c9d2a49aab44d6569588c6449e0a8e9fa29e2222d1e4754612b45a544ad16a16a8d514f1156856ca51d12b114cc3441433cd5aa53e2224b0524a7e9ab354452229f110ee23c95244ce444f93fcd55afb)
(br 124
(k 6 9 0x478e2235274cc6c9ea2b1123a554d1316360a7344479174f8eb162226aa71274f26a62bdd5b132220a78dcd55afb)
(br 138
(k 7 12 0x95c447d92550b54a7a6e4fd4f95ba45684cc35fa435aa4dc4d507635552b2aab1a565f74d5c3fdfa2c7374ac868f29e1648e9c49aa0d164dc831c67e20e12a308b56906435092c6910daad9b925898929c48d0ce9f8f36123a346234b95adc5395a4c941aa857d1114f3521ba49ac36e629c56a3a93898ad4fdf657c4a48ed7da29329e571b)
(br 152
(k 7 10 0x4750d3148eab44ca1a0a74fa14ad9a9138ec6c5697a7688596e998ec9494a3a4d5f61d53586bf488a3a338aa98a19e6a8d22291748fd1d286ca49298a49c7492bb43a94b27d8a42d2b114c846d26990911c51610b3cc3485a5533115685690d3a84341a6488a3a8d0d13a8bd92a456e5f)
(k 6 7 0x21afd1254cab4a1a1a7db54354fd8c843bee4a6712b8c8ad122d52661a21df71b09192955123433163226445a461ab7)))))
(br 92
(br 96
(k 7 12 0x35916aa8993574c2499bec4ace64ad334f4a1c74ced11f6fd24a114a78eab419e0a4747319e6a55494c144c6ab1126a2dca7a4e8f95c943888f235a31d3a87522677cd49ac955aed0216331d236124053d26afd308fd7d92b1b4fb3bddad5)
(br 103
(k 6 10 0x11142c1492bb45388da2f357d9da1da7d99d2a24f013ed0afd23a236869fa8d0858687dcc5277eac66a3eca7889daad11a404c221a80c24fb428ef24b0121282a227ebed22d5)
(br 152
(k 7 12 0x111095888929f62354f351f692ca51186842a9e3aad088a3a9aa344d51b36a154e11b9fcd5117dbf43f47ec96b2475fe494e93ec7e9d2519841068942a9e6a3440e68942a9c5551d505124742297c6d42523255baf4444fd3a51a21ab73a4ea2255a24aad24a889d546ed)
(k 7 10 0x354ad1269da1444505476861aa7f2161ab71054461a7e95a434fb6a927495da1de86914ed3463aa3092bb56e4951d1f642686436373512292a1ab7569173eced26a1750b1d7e90d3ec7f21a7da45aa6d))))
(br 72
(br 142
(k 7 13 0x3450d8d8d14658246450c05fa8d0b792a220ce5bc650116e897e9f26782055582c65012aaa187550c95829d1a22aad18d844c65017e847a24d12629a9c47c84c48a6908a5717d12b792af486a4a809de0da93109a1a4a832868ba4a7f22833d266d5388f24c8a8fec74c8f951446931236227ccd44adde89c54436227cc9516ad1324584555a33d428b77845264285559999e8a82cd54a19fa2e0242e1ad5)
(br 126
(k 6 8 0x7cc963617a58c967e6120286a649a87f24e7e1ac9360bec12b1198a2a4a53174895a9e322568b4561aff)
(br 134
(k 6 9 0x51becd12648c8569aa6d9aa53091654d5295684295b358d894ab4bd9284a91942d16ad88cc46a90b92811aad84cd63715)
(br 106
(k 6 8 0x1b5f7251173ee4a88c044a836d564a455d21d33549d1521633e6b2580c241c46d92a02425114059e2825ba6aad4062b13)
(k 7 10 0xcf1b40fb7bcd612b111622433906cf4ac44938711fcb789be408956c263606742663011091ef135bbe64abd0a0c4e361b4f95b91b11ae99a889c6dfe3fe221f61fe271b5ec5434434583193a51a554fb093b3eaa424306ab277dc946795d4955560c6460ba53a2dc50d6ed116e7cc957b05)))))
(br 67
(k 7 12 0x9d1aa11274c24d14693ac121a17a76cc5d22152544444ba4d50e9828a1ba5da6ab06129f21a225da3b62a4d4ed7c898bb58221a33bb48aa628b7f8419e4711154950d588fb455aa6d24af90ed4458e444fe891de2328999e2a3e64ac184ab4116c16a8bd08d8a88d60b561301)
(k 7 11 0x1d28d2543b5829d0a12562a7c886a759e1d246c1445dd2ed355829f06ab063277a1b1d17a2762366ac16ac04428fd3b47ea36bdaa90d1d2bd3b47694efd9591b444fd8e8fd46e2a7c9193a4c516d8288b29dfa76cac29d8a14f2b8cc758214ee913588b14568ad88c342b6529a8b3aaa952b682fd053bf57a5698b1d00cf1d4c95ac589be4538c53a60a314e97e83458b138eb04d2ff)))))
(br 69
(br 102
(br 86
(br 106
(k 7 10 0x1091925b9269ac646495185c347d9d227c938c891869b42de99c64ef4f8ef4c886ced6f2313e3ed0e49830d044f90ea114238a4e3210c7f26a948fba0a4dde50448d250d5b874cd54510e4cd86171517199933779513f89da527f4cd6f07)
(k 7 13 0x22a9321c988ef22731788ff44c4c4a2454c278ade5245507889d4628515b894ade0e7dbe49888596a2d4a3312865221c8597d07888548f96296f3b0b74466f134787cd053a474e94343a6167e9135bcc488c1c2de26f9788e9434f9129505df157fa648a93a3c5237789abe450c56261d4872227ca75f624af125253c8ca174588c8c10ea79a91b0cb2585cc4496169a93550c561ac9))
(br 100
(k 7 13 0x264d51158d877c8c7dc55aa11b8abedfaa12264c9135b8ef8da233116e2166746ccf508f1456261326a9faa128df725051c563604e9f4fba2a4a4ac8ccf888a733c19d43153fdfa274a32465042e8e3498aa85ab192522366aa167ea85322843286f4d543151fa8593b18c759aa249db3d460fa275253294f23454264ea8a9aa4c51316153a173b92a256f0d)
(br 79
(br 149
(k 6 12 0x264b718a509fe78bf444942d50858d96e475057ea22224919358a99ea16ac644750533d0a4c885a64b7929fa4c4cf888933dc8cb3dab0d0a12a4ef67c1c45526465ee4fd1527616e9)
(k 7 12 0x1073bcf720e77b3c8e9d2a72629f8e949507a589bba61773146478a16a82f5fa92a8c992769bb561a17ca7135355154698b3724a234c59bd55d2264d50a14698a731aaaaa1c474d58c91d62cee0e1fea31fe456824cd3b8ea64474ff8d89d919079db55de6b2324ea6626e9fba49d85867c35190d54498b2512591a2ae92328aa4a8ec1e7683))
(br 142
(br 80
(k 5 8 0x9151a4c44c858d8712160e465fa8d29244cce44d0b2591533d26d506f77a2699)
(k 7 12 0xbd20e9d22641a644c97a9116e6a9de2f481264d5839515051b146d53c64a24cb714ebd2642dd32f198a243fcf1539074e911548f1355131911e2770720e92af493518890b24ec46c1522a720e17512a95b88abbd0b11ea91123c4e29891eb74cb442456e078c9512b74e8bd41ccf20e9110b5b91349a25461a2b7445521d45b906894cc345392623446a447ca756e2763e48989adc8da0e88ad532c5))
(br 149
(k 7 11 0x88c1d1a5e85942a9c33daa0c682b546a892cd4cecf4089aa524660afd1159aba4164678aa0e4551967b551aa113574838c1c8ca1afd0ea10d3541ba57a0e3074459ea919e414c5488953a843418e943482a22c55a9429914b164a2454f93b505448c53a441c347ba3c7cbfd3224b0d21a8ca0a8941c62be53a214194c594a0a910852d47cb1652829654eb7)
(br 72
(k 7 13 0x10b284e91f28297a7123c7c8389fa929ad0b5e8f94991917b2567a8c494469333aba6527c919435255e9258287149626b7105455a2455d262a1a991fa82843a8489ade4a28ca186b54749aa29e368588a9d26acec5bc2d063e4bd264749fa6ac8c7e9d26acd5f763)
(k 6 10 0x83a347e89923291af5d2a906ad3c8abfe162a48d4648c89d59e468aba45e9332519ed59da8c16c549327f11aa79d84edd2a911574a4a86a6616b7)))))))
(br 127
(br 149
(k 7 10 0xd52167bba48594efd0758895a5e9354461a264e97693324c5ea9c588a75e96c469624c899ba57a7129e74c2dfb3117a769a2f90b53563a262ef0ead13a5da0933ac64245554d4eae97e84ac6468c74691d212b5d8ca460ac1)
(br 137
(k 5 9 0x978b5aba971d434ed0938dc544463a29ea5c75154d55af90ed6491556a3ac1)
(k 7 11 0x6088aa7cc922aad42dab3b0515930b6a9fb3709f42441c65aa42dda465fa24284bb48cc15822b42b48385bf44c93e56bb662e911d3265e4dcfd0fd64cbe2a29c147194d5d24d451c65aa7e9ac4ddd24a53153dfb0b91c344756a324e97691d7e886b5413321435aa28c6776ba4fd9190b13d8e95b1b8a856c542b612485094569255cc998bb42629f324d699bf582ef)))
(br 132
(br 72
(br 106
(k 6 8 0xad087568e958cd486935808a8c1d5a8d15a48d25474ad80c2c5555a29315495d24ee1a1073b8090108f8aaaaad43626b7)
(k 7 9 0xfb4649bba486a54405255193220e92c64b724b0b47af47c9074348ba5243c551a3bd0b4c88691942e2ab123237af45ba169947ab42c4992f64a404aac1c83c64a78e659e77258e8ad264b72243a6324956f2305ec94998e81feff3b94c1e1a24afb3a45b9d267892c755560c660a9d))
(br 67
(k 6 10 0x11911ae943411ae941d6a6ad5457e0efb0e941d7a1334d4d69f275ab011323b582435aac923613536c55076a886ac52327a888db073e49a8c992b053aad)
(br 57
(k 7 11 0xb75a97a183194341656f074e88d50c742dd6a4e91a48d076a85ba757b01222415d241582405aa2748397a275ab1913b5a93aef1d26a8a160a34d63049d2f50623257e4a99a3d1b41df69f1822f48ac356e24a80a7c9d4548cb05aac9)
(k 7 13 0x2745a93a354bd274a13389d284962f49d41c745883bcb792a048f4356a49485a3d7a2d48ec948cc153a2dc113415e963196aa7c769aa3b4d5498f928288b556e27694c948ca171521650632d5588f94a460994d5468465aab15eab4768f916ebd928b7869192332316e8cb05aac9))))
(br 137
(br 72
(k 7 9 0x1e31d08f88b1478af42b4993291f0d0ad8889d2b44ec464a2f4a2b145089949b541fc9649a763b0724a4957a345551a31b16f2582be44758a224c526b016a91d18a50a346289326b33aaa760ac10996289490e8d2655a182c5408628b75697b3316e589fd1e0c59dccc7f146589422648756a4dab15)
(br 62
(br 100
(k 5 6 0xb71e286ab43c64a4956ef91aa13a6abbc4eadddac1)
(br 86
(k 6 9 0x18af9162435453551b110653551a22ad5435deed0e2435153b4a74ce6e50529444f94eadc8c91162982252d50d5b8c44226e24ae92ed8391d50432a1b290b194a82d58a83293a78b15f293)
(k 7 11 0x2f4b70c14697a4442062a1fddb0735476b05620c6590ed43512a91827ca756e504f93b4d509d7698a6ac447690a5b9ab2916f05125609d5272b0a35e883a22a33051a2f4c1112a90c12ca9c3f9f260a756e1aaa11829d0b52756e62d2c3558241cc14e964608c14e9d5271d)))
(k 5 9 0x4bcc141d42d51aa86b247ca2a304f90556aa37155091b236f97da1a194f143662ad)))
(br 106
(k 6 8 0xc52468889aa859f250a18ad245694307222a8a160ff511330b91a0f0d2469f94b97828e174f99849a469928225af4cf9588118b234d44eade7701)
(br 78
(k 6 9 0x9199eef0c133e4a18291cadfa33e23191e249511b79827c850c9555316470116e569322772528cad2a29991c3446a4649895a4ce611a7f21a3a92594a4ccf2585b9fc4696ea733e7707)
(k 7 10 0x46d192628ca024c6362a449a0aa139bf50d20e4053211f19405fa21a9f28e4abd07ca4c48d0786a34498d624e1a99328bd20283a651ead182838fd41cc139880c541cce307a292b15a4cbbca5c1e3623cad2661ac5)))))))
(br 81
(br 125
(br 100
(k 6 8 0x182d513a83c347caf42557a7e86a9443aa768986a449d8912770724b2312242cc4a2236957c9251fac722b1b24a8c88dd262ad513f9187f9d9159ac3512cd)
(br 128
(k 5 8 0x234d5246bd09d469324d4fd494f95e84ec8c8924e9db05aa91093888c16a97ab9)
(k 7 11 0x1fa3e51548d9a41d2386a64388e61827135a34839f21cc6b91af4469aa46d9a20ac14ea4c26a9d355fa4960a2261a414d5274bd4346aa2a7d1113e56a2760a305ab5584876c1c4c5dac120a1d5da6aa241ad220c67eb5493bb512414fd3b583555ca7c304494eda0a25720c7130d691469132e437a457a2e43b5827cc9c8a9827cc4d26ad)))
(br 133
(br 96
(k 5 6 0x8e9f46aa0a405fa4646ac063a911fa7689f56a020eb0115a6ac663ab9)
(br 103
(k 5 7 0x494ef1252231d8c9250d5a7c75de3f484b5602912860de9d3569e1074f8686ad3ddecd)
(br 68
(k 7 11 0x1154349a9928e9aa3a84fc251d82c65011724363a3249998a76475fe193310b9989231d25d0c1db3126b0d5c93f213151d50522a9966a0c4c81fe998ebbcfa3252210d474ed3aa0a9315a7ea0a76a7d72354689330d0e2e911d4153e648c94cc948ebbd9a6b)
(k 6 9 0x1d2ff53c929aa3a5255e92c24abda7891091aaba47e9ab01938fd11a4c97ae97f9ac8d89f20e1226e19281929de6b1113a67e53e12836685ec252315))))
(br 141
(br 142
(k 7 10 0x19f2712625d0c50d12152cd67c342a4fda5925af84ba18cf17fa8abe3b064c24e26b9dc1c3a8931a31548ca21d4334d67fa65120d1274bdab9cc788e6cd24a494d139a459eef0fe678b5345264eccf1de932d867c945e893a09f43785e9f4feb5093afb449713)
(br 100
(k 6 9 0x12b0d3fc494679098c8cf92a557a7e86b86a44a188aa4a738384ca12cf127679bc67a4e261bc539ce1a4950d1094690a44c64d6cd)
(br 86
(k 6 10 0xd51225caf41f33735a34354f93591a3e57a3551124ac13e526212ef67c9c464d6ff1092587ca0e6f5e84b0966f6786796d2713)
(k 7 11 0x9d33502226715e89d849a2cf24a415a284a269322619a86a654e44d261256697b136796c41c86a653a20a7ca4c68a659a19eef6a86a89d86c2482b451a12738c94454e2d15e9ac0891f59acfa18932d9194344e97a3e8d586c2477bfc4d43e9134177b34414d544982b90bd928d51aa82a743e4fab5848e93bdfe1231541ccf22a67bbd9a1f4b55cd54d69f))))
(br 157
(br 53
(k 7 12 0x914749189f32420e128d448cd67c34678ad20acd2f4c917acf92864a6aad068a451b056083e91a20513092131533c3eb05ab1913e5e9092f4334b59a9aa8aa7ee2454910ad27e12669228909146b06aae90cf27daa33d7a2b4d522a929aabd4884f982d52f5730119223b430c9869454363a8aa342457b198488ca2a8d232bd2b49f2321a28d4653a3b4e31d23a86a2a92b259b07)
(br 45
(k 6 9 0x53a02b71095bc942649166ba474a8633532455aa3359289226a19434245e8fb1392be489a86748e20fad58c8832447d5bb04356024d64a334bd356321ab192a626cf)
(k 7 10 0x9291260c748aa0e4e844b5483af572274ad1f2276262f60f1d1da92a1ac9669012dc56a028d15a80af4c9849fc3a5063268632492be48e9da23c7d6ab0626f713a5e86ac648ec4cfa20e13a7192af4d54884e99250ce2326330717a4088120c6f64c4d9acf)))
(k 7 13 0x101399fe3b21298a3a245f224b093fd1d60d0c4ca2a0ada1a4df20ad5c8ad3b4e2936088911ead24a911f59f1309d83a1a2f48d3f60221a4e9aa9f2b43550d469de9112520f0d8ea0227467ad53e4359247467c057a738487e93e6aa247e9da6aa3ac15c8b93bcad2520bd92a0e9d91d543f64a86b248689d344a71fb2583c759a4547ec8c91ba4183154fbbdfe6b)))))
(br 73
(br 125
(br 102
(k 5 8 0x25e508f94e8a7286369113235542c922a1096acd511678a0b54da1fc9d46df2ad)
(k 7 13 0x1c482b04d5060a74d592ac42764a869aa7cab43049d6487f10d4651167a2a6088ac6c92a75f27d5689d3541aa6d3e4b6ad48c4c5c4cf414e64892f25ed58081f64a86b55920f992c4541125a19de93ca46793a6aa44368aa9b5073fa1d5b091fa42842922ad44880a568f08d2152280bf44448dcd53ed52529a89e44cfead678d52b48ca4e46c1493bb48292afd60925434ed252fd1fc3b4fd959ce0eb9))
(br 141
(br 137
(k 7 12 0x86ae4869f2829f4868b56683eb55053350d4e9d4629054e8a718a9966a1a2349d14e115929f4c54cb350daaa44304b62d4750d53e92c609aa38a454224a68be468b3d3a3345b0b6914cc744e87d18a998e8d52661a132a72859ac91253688526e910c133c3ebe64a849329d278439b484a3b07212a0c544453584b3c8e824d0e4af93f915132951f24d6327789938929629b4b6ad)
(br 149
(k 7 12 0x1de4cbf50d1f32509d92c1477860a4ea12b64a2b5321cd4e0a760932c5275a31d0b58e89ac3468c74ea3f6528282b4fe77a4eb5494d167ae43450a57cb61ee5b05b5a9a24bb19253456b133313e45aa4acf9387514e5a9a3153e4e6cd0d1609f2ff)
(br 161
(k 7 12 0x414d51058ba74305d286ad48ba0b093fc7c9174959ecd074c25aa2760a45d25264a724ab97e909868d14944ccc4cf3e59a9124a222cf21b3122ea0c9d7245c3a9333126a88b3cf9669fe0f943cd486dc612ad1fa86892ab50d8490919f194359ac908b9325397c424d13894e731fab98392529e1a08598a0f291d42da6425b3ddf1d)
(k 7 10 0xb56a99e4cd244ccc49e9315cc1c4e8ef2d8b93fab484931213191330d66b244c4c15c8ad2644c91964cc439c54f96689f10ead32612214d52644c4ea67a7c84b246a8a7428914cc75de13e649cc42498a7b4b39c760e6b))))
(br 133
(k 7 11 0x21a88a528cb35090ad36c747e8b1749322648756cc4829da24ab98e884c148ba0b1d8c894bfc495da27e0ab974b044296a3fc56a1cda8a8ad202871d28cbfc4148174a0268ae5828f22a4445cbb6620d59f9832b26260d0e3a474fd0e93f52536cc44899a84c543a4da68b065205f8ca1b3f183278288e9313064e91131939154c4becd16a48a2a60bfd32b7)
(br 149
(br 102
(k 7 12 0x46482c34356321a2539331d41468ca61a6d0e976a2216aad3a8e92dc2d4ea64ab6523b541227290f131e5e7ec7486c4533311da2dc7f9f894ba4d526453cbc8f2dcf31516e569112dda2f91294452f4c94313b114bd5a02d4edbb92c9f434bdaa24a88c9c4ec642d9114ec4d1ecf)
(br 92
(br 103
(k 6 9 0x2145a911222b524a88bb425b453a8f23a4748d2760a2529aa75dac115529c44d274ead6222229d23a94a227f76ab416cfa76894a229093c7796d6ad5)
(k 7 12 0x1dab716a318ea82a244756a5044ec451d31888bb421a3b4ec74ea1fcb510c7e9da5a9e47696a3b50d68a7653071257688ea356a444fd1015ac743e96ad50d52d63a2b64aed3191135418d6b1d18305b5bd05310d14ed463a2de22ed3a84d53a2356aed1aa4abf652464e93460ac1))
(k 7 11 0x509e46a98ec10c52b4b77c9294f51d3b582252c583a7467982305f22765e5b0d53f62224a4cc461a494a121ab7828d52c43e56e609a29d1293eab45b89860b1420ac760875414cf6aa84539a2344ea3049d82932b70f7788cf6a92933c3ba653aad8ea442b4ea2c45b96a793de521625ba14b524532222d17c91912f90bb44a632fd2da314d21d26898b5d48c14888a78c888b14b568c7582ff)))
(k 7 10 0x14f56cbcb7094c24489731d15a64a3b31869094c5d3431f232427a7d5a9731d608c13e55a4043f98aad47c4c628c58e864a3b3125f15869174dc60d0c8a92960d55d211b090d546917475fab9808404e68d038a849d39c760e6b)))))
(k 0 0 0x0))))))
(br 125
(br 81
(br 100
(br 102
(br 124
(k 5 7 0x13d4d515102489122a6230d1153a863cd4e2ad20e1c4bd21b178d8751ee2295)
(br 68
(k 6 9 0x237251fa2062a12b158dc5c49d219288148449d194d4f71b8a9254d5fac722a4bdfa24c318f67f938a72563222d3f0639fc9c2a9371b9883a92a992160ab659dc96430d)
(k 7 12 0x1214349095a1171b35438b1e621d49d24c9117a858c921102c70e2bd928509224ca9c5089126663258694424f1b9f842a4aa12369590915464232712567f1b5e93510aad23688a54264bd388574ac958e1255ea04992442e93f32a844583fd2d2784a3617a4c8ea9dcc521245119fa561a7b)))
(br 87
(k 7 11 0x3e4891074961a455458bbb4235da454f94355a8b292495da24a894e83aa2c8928a9a9118aa34494714491a7b56b1c80a4a4962a4560e2b471495f209f99525409230d2b449e5e63c044064a404918a9c4f6bd)
(br 77
(k 6 9 0xbd4351524286c1cf91f210b86c94fd8a8a3c8e368b054a2a958691b4357a12b0d1258a82ba550142af6133f12546e1a435096a9da24b237e8953b4bd444fd28eafc6e2ac7)
(k 7 11 0x90bb493c34455da4552786863bf441cf94e849e4a633e424a63a5c1d2b0d0fd49602494f94aaf61273109235aa24b1507b929f2465270f71b41e2a955e8389422f64b277e8839f2448f993a74bd0f644b5424b1549caa54a561a91))))
(br 128
(br 106
(k 7 12 0x172fd1733315d5ec24858914ec9c9194b8487e93b9ac8dee1225caf4c73be660bd8fa169b9f8fd27e8698f630bd9f823a458f0b939ec3bcfd4890d3f5721724dbf41a66291c350a4cd093f48ba74e63fc3bc9f9a9fa86ae44e9fa5261a9193a24938fd6392777b046097a2f6123bcc72f53623445bf50d2f52315)
(br 94
(k 7 11 0xff2e486cbc49e1a5cbf484c942bdfb150c74a8f74fc4aa62c74d8fd21293c95224d49292797a049792563c8d5e43493cd5213bc90cfc4250a82a5ae92464cd3f49c99a7e93c7e6afd06399a4e9fc95727b24e26c57c9e4af9)
(k 7 10 0x13a4956a3a4849364555efd46cd40ea4ccb56a52c893dc57cfe1a13e55ae5fa2bc8fbfe2b1107fcb56a2bcff1324ea4b27869274462af924e3fd321225cc9e4a225153062226c4c902af13eb95a89927cf924ec14e8c127e9b22a7c8d160a443a5119f8c14452a45abd1b05)))
(br 86
(br 94
(k 6 12 0xf9226217139887cbfce27d0c2454f938abc23c8583848cc2853dae41be1a1de92c54a27c8359192bc34185726ac8c49e5a92aba9a9de7c9272a4ef868d5494ef8a974f691)
(br 124
(k 6 9 0x12d46d27236899258488d44c8dbfe2a45525939f4939354551a49d1555a44a5a4e25b4b49c9fa231546abc4552746cea8b846e6aa19c556cd)
(br 106
(k 7 11 0xfa48a3412acd2458e24f191ff1177913227093dd1b48c5c99b3f131afc9e1a7b1338992d46dfe436121de912e496bfc63a1b093084d58f090b9246bf0d939354242773f0a3313dc359a8921a7790d31c50bbd9a42c85b1c266593dbbd2315)
(k 7 9 0xb91157790786a4c4fd078693f455de2e43abfd3e1fe89a4442ae43db355711060c9d157f8ef24e4aaac46511998893064e9f5c90d2555eed262889823bc4a51177bfc455de63a1b133e883c3477a1a54a23150f62a455a2cc78acd52243488982950754a4f6ef1126087142e2a4550d0e3353db1d5e8d))))
(br 79
(br 92
(k 7 11 0x3eb5492af4434ed5a89149daa246fd4957a44492af4ed354fa266444fd919cc6aa4a7ec9d2a7b133829da1febd26296a4aeda58bd2d553071fa1fa952ba8ba429d829aa27488a5a92a05dac10ff889fa4b55d3f43fd3593a760a53cff24b27769193f48c90d779fa6121a19c2a96c7fa8263b1c9daa89)
(br 127
(k 6 9 0x6a97ae917a911da829aa7d1498292341cc176852e43073e57a710d5456360c13553b4922a6aa8e999390945666ef1f26a8f98888d4650b838d54158295)
(k 7 12 0x1f30d3f48a9157c8957ea4abd1193a4f9388fd4aa4b050957ea0a8a8ef2561ad517a42d2a6a90d2f4d5a590a354bd8a87ea1a950f982a744aa4abd3564e224f91118ad3c8aa1a22b05748f9929ab3b1255e87125525829256a905495f3273e8bd24e7e87eaf4d5999ee49a5411a6b24e8a6a893868f948d7a4950724af94e944355054e8d11c51a3549d9ee49a67054ab04e709)))
(br 72
(br 177
(k 7 9 0x4349d1f2cd20afd1fa4159a0eea786a644544d5a2f9669357e88aa2c4598e7b18e689c60a8d10d3d8ef8a8951c5f20574a9727b7e83aa3c9f99c8c92a45d726f15c7b83af42e57a2e60a2e5177ea2a2e491a9e1a48d17434338de55c55ded5)
(br 170
(k 7 10 0x255564cbf441e1a82a744553209938c6df2344f931c6895649cfe0acd066bbc3060ac78c8c719aef74846d9a93c15a20df0b3449d86a349292a3f460c45de49c49e173f86b54869152467fc6df23f4859f4379fab92890d24b151fa779aa2369f95c6b869bc42e1a3bd1946e2a27eb97ec8cf6bd)
(br 94
(k 6 10 0x4c50d15c2bc942bc1c6a86f3e8494df235c9447789b6890545489c34d51de31e33253e8fd494751fa8595d2a3bcc74fd721fa1ce4a4f1f28a95ce27b)
(k 7 10 0x10711a49d32f94ec34468ab26445a361a2ac84a34991332777bf4116894a8f94e8c13e468a1b3f1a286a2c7c8651c582c746c148a88aa366a17292b1c2e65b0d0b963a1a5188883b450d1a286cfcc782868a340b67d86a65f2cd1424481ecfa44c2c334ae9b92855a2282c2d2a07596c441128b166624b4cd929d315779232244fd27779721d4574a9ee1ad5))))
(br 102
(k 7 10 0x4342a49b8dc5486a2a2f48acd63361076a0b3f8c92341e1b5120a48d3f8ca2b4127e3bd357e8bd3bc639dee941c225ded58a8b8af4b88a2d586cc42e58e48d0786c441c6369884ca053123689c461af9)
(k 7 12 0xef1258dbe42a5ee8dc345e9aa31d828dc544554244982989073e463b05314a911455de25a60bbcf926283a4f0d348262d58ab1c93a0e8ac3438be43e4c196a2aef3ebfc222c746e2a1aa8dc56263b454a2b0d1fa31e2a8d10d4558e4b51577b54779156390d9faf6629b1aa12a55bbcc7768890ef6a9ed07868869bc869ec86c1d7ab9)))))))
(br 73
(br 87
(br 86
(k 6 9 0x11b1018ac344c888c6d1246e2a21741297118388aca494a231760a544f5358d894a1a7b24e66c6e7e2527b252a0a231b8abbc4359a42515a593526a9fc5496a6acd8d886c6c8691e4ec964ef9)
(k 7 13 0xd118a455faef1330d28a869fa0957e8b93449582b06ba3e4182958891b7cb143a87512af9478954cc36963f40ead12560ac13e64e23d1b09526636839d21f48d609fb458a88a8997cc6cfd0d1389724ac459b2b0999293f1a3331f34b45622748c51174a9f22560a8d609157ec040712264eef7e88f2424861a991253eb05da23c22a819288986a659a1d5294347e9c58ac9))
(br 123
(k 7 12 0x1ab2b34447a1a8d8afc6daa9f1fa0714fc95013460a494d586c9c569aa768b5116ad3249b1aa9133e1b131aa909a208b6ac4e1b091fa429aa1ab1b4485322e16e568f1aa2452b82c6d9e1011274ecae0a4adfa56a541fa76a0b2b27a4e24e46c14fd1314962eed39a7c4450576b4582b91354c61a2d46aae6563f5052226ac34d148807b98c2e1ad52262559f115687ec5c29cad98c3592cd)
(br 69
(k 7 11 0x568f606d56a1e5ecd1aa668e9445fe182ff20264c2464b365e244ad0ed45616ff83ccc489922b4c9438d521a7cb147cab4869aa569848515a21a91a3c562611177b5427632122c146c1448c54779f23be2aad7f8b50e2355423547c9c54e910f66a8d526542c91aa64a2235443b254e315357cab59b1b)
(br 63
(k 7 11 0x28464ac4609f2ad1098a85cc5cd16090915acd7ca3c434735095a7b16a3f450a4f055c8b544c829113561ab93a8b91aa7e8a18abbcf920ad10be4c85f428f70d4890d49c4a9df09648ef1de6d1720db09455de869f327088b3e1a10e48c35157cc4d5b1b)
(k 7 11 0xea953bc3550dafa7c489354f91920a8d12afd608fd4360e3550d13efd98ae43e58a6a89f3be2a3047512160a7c60b460aff21a7c9de0f9a3c153e3bd93091f2988d133c68c54f94889528592cd0b17e89f3bc64c35aa46ce921a84b556a12584a3c4f8509c52264c6e2a7c8ff1fe951722e52b0522a8293f211438291576b4476a0a62be47ea0a10549656ed5cc5d8327)))))
(br 69
(br 137
(br 141
(k 6 10 0x26c455624e9527d1f28ab3460a2a2f4cd7c9124be1a3e51522b0da3a448a87fc55de4c4388539450ea3c566a51e1a4bd3521a9290d4899b477cab4b795a5e87b6687b53935435eec9)
(k 7 11 0x51e2a1225697a6682f6168f8ad1e4a19b4788b1c8c97a123159a9157793517a9ad1e4a0d53d91e891a290b0622404429a2c197ccc1d61a2170d568a4a6b0914b85a8e64c35016a8a9a8f23132434a947a249094b869ee22f7))
(br 57
(br 153
(k 7 14 0x4697b011113f62a60b2476a0213d2434954c1e0a27a80c14d58890119280c44548d52f53d9a9df1b1db078abfc6a93a5e83891b052f5074444d632d51defd0e22747daac953e1fabd26a495155eb56021defd2f59309156274ef222953a867a6283bf5190e99a97a29cab6ac546a9157ea0e92c1495c45220a98ac6c8ab5454942fd0a73d8a967c4592cd)
(k 7 11 0x4bd92a731c27c4c64a334bd38b26a62ac414bd7fa129f0ab388c53f58227ca9a1c98aadaa910876a8fd6090d3f4cd2f4f6c95389f32427b63a3c244d47cd1c4d4f998d8d2226a9ea62a964b359f1b0e26499e2bc51dfa888fd64b347ec2646f7))
(br 145
(br 102
(k 7 12 0x638cf6acfcf709d3dd1a4fcf76a96422ae9444fd3567e7b8889fa8daa68e751326a881284a6911fe444f94e84ac449fa8f1b6389a8e33b1de86a65aaad03dc267e99909267256a8671aa869ee224fcd531dfa565090af29cce5e3dc4cb3cb7a7e6b1254c6b6b1a5e494efb794e36c9)
(k 7 11 0xf7064a148697a7eaa6a71b21a8aa0e17a9121a264bd3298ead0bd3b488a1aad30886c441eccafd5491b8ab268aaf18e405159989aaf4d53e49ec5636ff24a7e9aa21aad26abd21a63bf457522d5309250c94057a56cd426d7afd15a80c350a444e91224db5428ebd8cc6e2b09))
(k 7 12 0x20283cfcff22e15b2f15b079f92b7bb34889114555a4551180888c559217a569fa6113e2b4c943a142468e64a164451b9a8ad77c56122f442c85353bc3b60f0b1aa4055a09f245a227e930785856b55df157f8a92ac4453221cef6aab48a8fd444a167b259a10a8aa1c226228abfc888ea4455a64b34c733))))
(br 85
(br 57
(br 153
(k 6 10 0x6397b1525680ba42060a76a6b2526afd14f958ff4c60311076cc4c18c8d5242c184898cae23430bd34522222a39159ac246097aff4f8ff0254bd9aa229166c547fcc6571b)
(br 141
(k 7 13 0x4d4f721a7ca821de9ab5692910a4a464e5c88aa1b5910d3f4bd4888fbf573359888fcd5153e59a3e5ff2b1154344262b354fd1c29d3e336560b32b1de9120a6a98a9f60862b05f221a3bc9f7eae4cd67d0c679110d586935445fab9988d5123153e448b3d9b53)
(k 6 10 0x3b460cb50909166a12d509ac7e62fdb192d48509a1b1c3062e354fd30656f71099aa2aa19091094352363455aa3bca0a92fd0b982905356123fd0d8327)))
(k 7 11 0x7ea1b632429388499b0bb1b1c9f93e3fc9b1aa5ea1a910d6cd6395f1b1fe2f4a90a94fae4cd7b8d12f501578af15a87222cd1aa4555a355255e882a227b66a458f3319a2e4f70ad66b1ec62f4a9334c79998c7b90124ead6384d55a2b686c79988ab34bd0ff0d22ac70f9434fe22b47639de911f2778cd22a7c9fc8763ab63713))
(br 99
(k 7 10 0x889ab0b1223b4bd4f993313e44563ea198c2f47bb54fd44515958ed11afd354bd25b153e63e73099a39921327cd1e3651ccd3e6221478dc55ab130cd3b6221eebd748bd6a87f202f71fa7b9cc405d22e45cc05fb633d96f3dc889fa354bd84a4264909445ee73a180be9966d1e3723)
(br 123
(k 6 9 0x12b3a495b551b27e1da6acc53e4650d1da7395d0c80c4c3b5a24887eaf439b560211966ba4548428e7455ebf4d5958b93547e9da5e8bd6a9cd3f23)
(k 7 11 0x4fcef23e9f44c262ef918f9454ef899fc9885ecc4f910264c1ea612ad532498af4f615f6a97a67a44a9abec97788fcc46aa2a4c61b5f163a3aa70509ac7e627ca46bd21205ea16bf354452398b3d3e7307ec8dde1333f8088a9faa94fc3363628b237ebbd921ec3da9e56af)))))))
(br 133
(br 81
(br 102
(br 131
(br 159
(k 6 8 0x11d276324b0992bd57ccc40882a7eb264c5c4a62a58e0a2b6aac15158eb448ea5a22268cb53a27d72ed)
(k 7 10 0x43521344a38bda1bbd171257e925117318a90d3bcacc5e5a27d1d326434b11d27e42869de2630d484ef929152c227eaabd0298d73b4fc14459df1d688b1ab68b2a2326b6ac9ae2f1b1060ff4f94c0e940d549e37a0d16155418956493f210ff2beaa1d457af68eef3d87fa7c779a215e8327d7b551255eb24d733))
(br 103
(k 6 9 0x13e78c642863a419e2444f11e2c97ec345493e1957a26a86a2cbd27de2e90812f4ad9288da6656ca424a9140cd5d21e28aa444aab5aa434ae9328486f99ba52546e3aef)
(br 68
(k 7 11 0x6abc4929d26a874a4ad131e3a31d92ed1191ab0d3a516262ef23a4c5ab0d3a56a4646acc4e9769d4469da1ac77a4a9f2367e9d246e4a938e8a8a05aa26292bb4fd64c5c4958e23ad5495de24a8ebbc8ec85d245492bb446e2b1d68898b2478c761a990b946cd58c9256891b3561b05)
(br 61
(k 7 12 0x5c93163bb44d5290d18ea42ed9f93f1523c57a7107d5eae662484d12f64ae913e48e423c54f6887d3c5053fd8e31cb912ad50b9a18a16ac167f19092c54354f145cc6421e34768c4c495fa8a8c746ca7bf6620d1486866aae4a78954cbf67f0d125a3a860f126662d53a45e93325a583562b133fc51c3a4ad285ab4f8aabe668d91d23b1b2525e932e91154769e76876cc4e90eb0d4cb567eef)
(k 7 11 0x17a4d5414f93745ba4346222a4d1106bd74a4aed0652e57a1174f1325ec961afd24a3a6424752543636ef0a16a826506fd8690d1daa93449f748d12f64a434c72f52589874a34435318d8a91aa91749d46aa4abd778505558ca62ef444fd0e2419319b84991a65132d526e8177ba44c84ca2e1a688489f57a122ef40c94a315)))))
(br 92
(br 96
(k 6 8 0x12d3f44953eed15a13eb58e9fa11d3aa043aa7dda1daef6ad2c4a90523a76a0ae94f882c058e23b053b5a327)
(br 131
(k 6 9 0x101434ed1018ba548e9daef1da82b442a5dab70b58e9da1e33b82a7c4cc54cfd0645d2523ad10f13a95aed3f90510513f4530ccd251e242b444fbb4f6bd)
(br 68
(k 6 10 0x55c444f9fa2acc727ca956892c5d6b1d22e688fd9fc142a4b74183c52aab568a93c52521a77c44ea0eb1112a8ba0a1df334b4eb434953eed061215273b9022062e4b5ded5)
(k 7 11 0x10d6aadc93a7c74893a0c7f7e8772026192af45a9aa76877b56521534f49d7a2d44d53e63ab463bf47798e1e2939d53eed2969392a77b542147eccd25308a7bbcfa3c5a23c52776af6621d2bd3548897a2d5ab0111915242c36862f45ac35aa4343eaf5d3052662f612fd0ea27cc250d5293bb67e7b))))
(br 77
(br 99
(k 6 8 0x19c3445ec6525918929da7586c54649aa3b4ea19d32890d1435014c8ed6483249186a02996a876c650d4048a90930c957a7b)
(br 119
(k 6 9 0xea67a748e91b3a5114692d43454c7532b507fcb532ed19e4c91b4284ccc48eb3de23b48dc74b512247502998ab548a90124a7b2027fa58e99f90d1559fac6adc7636bd)
(k 7 11 0x49467a2a33d1586a54a920ad11324041bd330d4a880ad48688374a0285212614557a2030d1d2bd10b051d3156883a56abd54cfc3a5255e90a3b4fd548811e2549d4769a23247586a651223a82c84245330d08e8690a549e2bd838fd3543c592bd17b0914f78c759e2648e8e94691376c8444e6292867236718caf4769255eb4490a6241892af4d54892564c362a8b)))
(br 87
(br 138
(k 7 12 0x2b4818b92a4957a475a30718e6891b41d255ec646a8ad47521459a2e926e4a8ad24ac9358c93547ea4abd41c344354221a8b568d18384850db7a2e4b1321a354bd3e8bd41874a1ad50fa2275592af5222d4bd1aaa114f6aba63a0f61ed168d12a1d4b2932f55aef)
(br 96
(k 5 9 0x3a48ca02234b574a428b232234991fad580a5482a322b4d580b1c5a9dad116a6a8752b5daef)
(br 131
(k 6 8 0x1051a2ed28b0d074a1a7ba2af44064a8e91d3261a1924a9a32d769451d31d0e9a2925869ed7b4b25276a0a484d143532649294843dcb451c863dd157af1)
(k 7 12 0x82c64768d141c343a57a5a8bd6aa1b0115a3a57a1844f6abbc3bc779edaa648c707b6abbd0d3a9010ed3dbbcd10ca358fb0d4c8fd0fa424d7252328087d9294f869ed7b2321a18f25768869fa76a0b4713a4956b1d3249e2d50d41464bb4c24950d254829dad121a92b1e4e3b46898e77c75e289))))
(br 72
(br 137
(k 7 9 0x2468ac34235a28b8d14364e63c14116ab8888baa48b31d1aad2466787bc8ccf4564a11677d9422e2b4b83af49892a3c55a8090922482a02c114256a4b15638f126693c062e262f1455de1ef274561ad5)
(br 127
(k 6 8 0x404569aae922a132d580b1c8a8a4c550183af45e9113c5aa3544188d9f4d6bd8abbc7ba2a354fd1fb2341c7e9ab154592341c6ac55330d)
(br 147
(k 6 10 0xbd82c944f8fd4155268ba419e4caa49aa4b177e925829255e84c86b4e95ac70ce3d8ee35af5ab010d5a78c93551210725988994064646c92bf62b0d)
(br 132
(k 6 10 0x13ae9829fa6acfc7e9016a925414d5639849a8bd17ad5809df4b1121ad9e344bd9da1411663a3492af5df15)
(k 7 12 0x1252967bc5c5eb447e8e93f5528a868c1d191168b9a2e9ad8bd23224d3574c5c2f5e22f60ad13882062ee91e2d143506266e91235ea2efd41e022b48da1467bc48d9d245d316ac55df630bd344a9808d5778bd202a97e874aa5ee1d27e9ab311a277b3de21756aa22ef8ad3c928f127f05355d24560e496033b)))))
(br 62
(br 137
(k 7 12 0x1aaef2f44ca0a22d275e8d522aed1daef1aa82b1c98a2b0d1da41de24c62a7baf4eb471a2494a7b55de3562e2f4356623c5a23c61a5ea2c78c5e9622ad53058e445257bc7422a8b8691733d522528d0c14699e6accdde63892c550733c7b20e3dbc57aad)
(k 7 10 0x224cf4560a494854557a455ab1908d2062e689232b49199f1d5e85ea3c67a753ee90ed308ed42888cdc56ca498c6cc78abbc13eed74894a3ab5838d5639151498eba42d4998ce9f8a9154b5db075e875354769ab1511196a4e7bcdc3aa0e9513e7ba0e1a22b111e22b62b1d266a5a2aed0c198b5422a8d56ca44c5da47515237316aa647884553e6b98af5deff))
(k 7 10 0x10d2a4b51da9513e63ab476884b1d5a31cef11d77a1a996a83b9170d3bd6a890b5326e22b6523a50123b0d4c8835c43a5171d1063a517355ec8c98919a2a423b5de3b61b071010b538a03354f901638ed355dec1)))))))
(br 73
(br 99
(k 7 10 0x10d3f48ca0286b543b5321330d8d899405fa202992442461ab16acc4669da494ed868ed4153e465013150d579ec6299a15e997687b172ed316221df0d132cd8d84cc44c9405fa26424636ab6aa24768ed3be22284869ec2655e8f6a9fa4348ebbe37151da8288ec148ebb64a18a6abfc8ec1632454f74162623a88b142863a4eb5493bf602c1)
(br 87
(br 131
(k 7 11 0x10525aed28b0d23a4764221c96a4a99868809d286c762f4b18a4746295b174592b45d2a1222c7178eb146296a4cb540eb412cab5de3fc5558a4456b1d6894586c54909de68a263148b22e9515aef22e76c368af1)
(k 7 11 0x49511117848d193ba4fd1a226f1d77c6c1da7e9b61a689de3bd0d8d8d119a4458a53d29265aaef1fa2d60a525013bd330d3dcfc1fb292661a3a5a27791725474a4ad14793723ad116278c346a82448d74933378e97358d5b54d5aef8dc54829da628c53b5d2314e94587e88f82cac8bc052a23c809438ead449e0a4163ac53b5a2c1))
(br 123
(k 7 12 0x15a88c646aa3a4a5113544192b43668d55cc344ac912b5d28982e5dae90cd2e5d3174f92525645b551111166c652a33456932911323fc89b34b956ad4768ad8ba7c2ad172650a4a44da65173f856c5c995aa542a65bd3d9a7f8a3ade268b868445253aad4889113a8b74cb343a932ed68cc4929d21da2e62ee94f9253f4b94a85cbb5a2c1)
(k 7 11 0x1820f660ae602950f63f4368b93da56628ac3445622455d20fa5cbb582d122e475d22451d689154c417de283c743448ec5e0eb9868b90b1ab62b0915ab19371d77c6c789aa355823346ac4cff3d8ef1a277a4490925689decd1d277a02ff16b98c4d6e404912b42b5322b652ff838ef1df152226abc435603091422b4a177a1a888957eb367e41d0d3bc8c9de2b50f0921a988ad43b3468a0e77bfe368b))))
(br 77
(br 65
(k 7 12 0x434673f4d50cee91d286a8307062b550d428c51d2d54362a314bd788d1464c5075789aae94359ab71aa748fd3a4bd25aed83880a1afd07da7a1286b54212bd44a1ae99fabc74a1a21ae9688334ed3f5527b1622a466b44ed74932255ab431a2b79584296d3e354e91e23450d66add16f7)
(br 137
(k 6 9 0x8f3549924a889aa7b0849328918a66d2e22484f14243ea1292c55aac717a6aa2221ad54463a2643350d475331121a84866c963ad56390d19a78b5656f7)
(br 145
(k 7 13 0x101202d523a80a12e920286bf477852ceaef2f521838a922c45af5fa3bd2922a1c48166af5aa10d83d8c22e1a6890d32af0ed88901494ed425aa4942f4c992c344c53284c05fac71099288ec46322563fda25484297d3e430e2a492b92a2dd2f721a23a27d9a5eba68213e5eba6122a6bd31c2f68f0d92935494ff688bd43468a4acd19a4b4bd334ce9f32468a821a35b5be6e9fc75df1b)
(k 6 10 0x848b53463b3f0fd988852d60e9f066b46521354445a972ed3a876c35333133d3ef71a2336122226ac64889da3b52a3264a494ed5cc3662c7))))
(br 137
(k 7 10 0x4ccc5e284982c717a2f4c1578ed2f50d7b98e3dc609473b66333458c7a1b5428f274ce0a0ea4195a60c9c8a8779d51d60abdda2b460a62ed28e67c35ef251161a28b24e44b1c8698ef79899e12556b1c4cd4b62a2d8311)
(br 65
(k 6 9 0xbd24ad124a5bc345b8fd3a4b7668989d23fd1e91262cd99a2c24a9124ab924acd868a92e4cd112ff74bdc334c53f4628efa1a1ad5076a128d3dba67e3a492b44b1c362a22cef34582af)
(k 7 10 0x3fc3fd3ecd0f13b4be848ed09976cc59a2369521486a44629dac17fb1c17b4f3a4d1404d6088cfd5e7f9ec3b5724555e8f958749520f6e9305a2af0ed8ca4ac7a187695a45488c75225c93753cc73dd9b190bd2a4917b8ad11d4695a4dd9a9145ba4495119898263c04a733))))))
(br 137
(br 81
(br 100
(br 102
(k 6 7 0xd52a68bc1c8d8bd45e0ef118e22a83a864286bfc8a90944444c6d2a46c93c5d098689aa2b4145c38c255af9)
(br 77
(k 7 10 0x455aa425db2113150c4a93b2576be4838f9929231da84a4b07131a9c56ae3e636bd1e23545e92b258a88ab55111e3251523c6624962b573188dc54788d58aa9d170d0f144880a1ad524abd8a892af5f2c7)
(k 7 9 0x119255aa76c843dddaf90ed54c3411a7b8689d2b5f22b58e1428d10d46886c5542d522e4566a7c93586ab516494f911f1b22a8b07ca361a7b5eabc6a878a2a7ca557a1167b48d1522e888bd92be61a91)))
(br 128
(k 7 11 0x7c9a263c143c63a15af98a95749e1a4b460ccd2708d9a88d7cc560a4b53349c45935578566f6a9d5d37155ecbc2428b45e3a4b5338292d455331534b5ec1c5a89d4b4679823dc9e0a33c67bdc558993dc9e1b1119e49c55cd44499e818b91515f27868cf15e7b5e98e304609214d62aaf10d5ba451622c90a1222e2b0d0f66790922e2abd17a4cb1d36d5)
(br 142
(br 123
(k 5 7 0x2f517262c7116318f667c34434c79894526e98ad5257cbc42d4cf868b57c8ad26286ad622a9)
(br 141
(k 7 11 0x13126a63c545a97af11a263c142a28b78c342f5220f6a93e849ad4d16685eb45254542d56ea8bc48695aa915a68a1acd458cd2a58ef91e25e96a0f7578aa0e5142d49ab459b437c8a1d7c265253dd5cf933e1aef)
(k 7 10 0x2f52d112609f321454689de7f8d182898a246697a5abe5e21ab313050727a98be6422b52110545b44c7182f93be2b5722e31c88c844598f157f8cd4c45aa85157c9214345693a5aa222b4b509ba1a764af978d2c1ab31908ab639de30492982d119e60c5e0b33)))
(br 86
(br 124
(k 6 10 0x7b9e293bb4849e22ae4e2d49aa4f098dc3419eef0cf2aeab09a58ab78848b3cbd2ae4f250718490d939358d92746d9e55b342347b22e5e3bc508fa7192838a3535494558915ed063715)
(k 7 10 0x1aa78854bdc45c25db171157f91ac711a6a8d5788949ed27455da116929f62222a8d08b3e94255bb612ef0c624eed5591a22cf6918ed3562a67c34839ee4c4cf8690733e121c4af1de918a845a3686c548ba2a76c1de2bd))
(br 163
(br 72
(k 7 11 0x3e430542c73451a3e53b051154d8a1469ded50ff8a9e220ed131e0a22a49d1b82b45f2cd135496121a292c6d3333e0a23693c95f21171924aef262929538c9de7d1ded111b4d4ef999a2929c62abd212788d57ba4624a2bc8b6abbe2a46c3ac442dd3a5ec946887796c7b3ea65f30d)
(br 58
(k 7 11 0x63c1433c92c55f23bdaa31e0a7d0679f5f26a8f982a7426c939f5f246caf083c6525578f98d9f62abd11941e2a41de231e0a4c5f2cd08ac1cf75e8c11423ea62f79088b09b92d2d271273c64af77c84d973311564d972a124220e81354ff8a9f5deed0f2578f94e8d53b52333e420ef6689d3ebe5e219a354fa8b0ef6aa4aaf8a8b5116ed33c92be5ee136668775a89b92be6370d)
(k 6 9 0x19a6aa1aef1ee4247cc8533b5a2c42515ab9ee9b1f24561a909251aa8941cc1999ee19a992f444982d563cec454c15790d12aed2f57233d9aab)))
(k 7 10 0x48482a0ebd17a22d9af91f28aa4e99bbc3060a5e877b044da25aac724e55df28a99f0d19a1aa8abfc60c158e33488b55de7c88cbfcf122a4959f05077abd1b92be57a17b1503d9267d8da2292be61a91))))))
(br 85
(br 141
(br 86
(k 6 8 0x78a2a8b1128ab1d093dc3bcf192a130d0f18e9273c493bde4a22c4d6123c43fc9e4a918688b11286a462a31ca742462a2d9af9)
(k 7 10 0x19b153dc6893a3459b051ee8ac343460a4153a6697a2f43060ac717aef19af9aa84cbe61a911317b8d133c629a2c11a224d5e24516898289d2f42658a68b35f24143f91647935444f644446a4532f986cac639de1f2869dcef5387ca1b2b3bc8687ca6d8ac74c82a512c5454316563058f050bd22ac544be47cc35a217a68a1a3e4a9628f9354b2af17a6aa1a911ee8a8d17cb35171d))
(br 123
(k 7 11 0x57b143e5da13556be59a1da45d2c7b13a8093556be42659acf8688918ec11358088b8ebe58b111da6397a1dcc722ccf868ed0cd76a84c514b7cc36562e486a74639f2c51f2bd19ecd8e8c72f493be4459277cc3486ae48890d67b355b251166384d922950c27899a8b18a9ab1e6260876a559ed5)
(br 99
(k 7 10 0x23b0d414f907fcc5e2849f23c50926a49d22f992ab44b58a6695a2b51224ec512593a12ad7cc44117014266220a84d5e2ad50ff22af95691124e96c042b64e55e2af96288e89d9ac05aa11d1f22a9389d23666a124e99b160ac1)
(k 7 13 0x4048097434602848ad7cd942b5722b4d51f282a12bd48a24768ad7c8789f325344ed264f20c52b62282c94d12665a2b4b74e8d584c340b723523016a8316033188887245828b0ed8a8ed18a8f7c849e1a52d2762be62218abd3bc245de80c35aa3e48e8d13bc50be4eaed1ded51339a82363af911b01a5b1582af))))
(br 99
(k 7 12 0x1d4c91f2bd20a425257c8934151542c6c315f3112121f2cd234c53bc80dee2a2f464b348e992a192886cc4829ff1519a488938ebe63621a1ef0d33662335f2a988a64669194050d3162a1173120b1b202f73c421a77a655e8d84c90e7f45c5542d5)
(br 123
(k 7 10 0x52c86c445e90da5c7462a1a4344d50abd6ac048691e3e4bd8e8266631d21a2dc998ebe63621b3148c5b876cc498a6f0d31532f98883c6632119b0d6aa2c8ea1a4d51d435f248ccf1e2f99285ec050d0bd80a1a8521acd3c5ab2b)
(br 141
(br 69
(k 6 8 0x2d50d04b47af45a98a5ea1a991de475e2d512264a9c4688ea34b22f48d1a262a1a99489571fc8a9f286d1cea4545bbe59243)
(k 7 12 0x11543468a1b0516a68a4a3890d15ecd4cbe4335f286a445497a869257cb24988c947475264d50ea4cc34bd7889919c4a953071a2cf16a284c568c560a414990fa5a8f63885aa3c7b5e91d435327f132677ccac454f94c57a16e649326766850a62f16a8d519a2f4ff311aaa1448f91f31d5a8f93244cabeabc761aef))
(k 7 11 0x10910940484c35326ac8c959de3be122528297b2b788a9334f190c1c5e9251255e96a718387890d80a4a83cac8692264a2cef4c8464c595af48ca0262a4286a2cef6ac548a9e28490d24464a3df21f290876bbd927b0c96696a710c9485253d880ad52538af4769222f59280a660e0637ca3c3bd1a152cd649ec669da86a6622435014243c57a1d4bd908f177c1c404c55e9018690d77c55ab4b))))))
(br 85
(br 81
(br 142
(k 6 10 0xf9414829fe4fc9294949c5c494a6848af45cd498bfdfae919e3e47f1f2b7929730d1d250a4a494d17ca1a5c91514268be55e1cc928ad50c9d15849154c5feef)
(k 7 12 0xff2e4cd1fee94344693a4a8e93bdfe4650d3f449d12d52f57212b1512acf12af966a7c24abd335f23345e99b1f8283fe0a8d3344d53e54bf5d22124ec14fd05498f3322ad182b342135b8aaf632212495f2bd163989d222d42355353e4bd35bf5de1ec4d6c7311fa9aa3e9b9df1505e93a6b7792af986a4477a2a1df091f3259390d42572222fd3e59a4d4f93bdfead))
(br 73
(br 86
(k 5 7 0x434f917224ecf3e51584bbc22a7ca1e12434f96688abbdfe8b)
(br 142
(k 6 10 0xc145462860a2b497e8c590a2c3064ac70ff0e6f966839be58a13292b344ace6c582b44429e23c662274cd6781169d92adc997cc3422a8b508e9284429330d4e8a1435aa3e468bfd8aef)
(k 7 11 0x34466c346891721a99344829fa6090d7cd155e12a6a90b0d3f5720d160c144cbf5fe22ae94348a8997cb459b2b0c1464e92760a3bdaa0a145bbdfa1fa63ba44560a7cb459a335090ef6acc46ac543459a4cbe61a91)))
(br 57
(br 149
(k 7 11 0x45def0d3fc4a9334580ba8896ed548d7d4efd1fe18a9f1fe8b0b946b460a13346a7c7fa2dfac11170912559b337e862b351729c93a3a66b460b1524a47462bfc4ab354e0915e88fa349166adc4751a4eb05a2f9)
(br 142
(k 6 11 0x1fa68a13371317fd0d3e2429acdd16415353f4416b3438bba47b846ba488a14d5679f30d11a93a6e9e99e314b77c89126e623f4ff0b97eb3c539a22f49d84be686ef)
(br 79
(k 7 13 0x9a9ab0d1de26ea1a9d1f9abf4ff0bf11066a1274cd511868869d258cd5117e8fd424589730d6a84a91ab9424cd82b3c92a12538cd255a219afd9b9de3447ecc44d5facd3fee715074a748d8282e5aaef172509d3357e9353bc46b458ac10d18f8cd1424a92562bf462b0686f9)
(k 6 9 0x8b109869a2454c13e474a1b7345915262d51a23f5055490540ba62e3f4ff0f97ec2421a98be5fa16f093e468c557a4c50d6ad8dde91))))
(k 7 13 0x34466c253133c335a2f92122128726dfa24e5ea44cd7c8ef424d17fb1c1a27b8e8d160abc74a125c8c73dd9a11f2ab3f66c1474c250e19b4313e08dadc558f1f19a2a48b749a32b7f8232bd48972305155789f6682eba63b0526a2f45d23e9f438e957bf45c99a57bdc0918a9829f22ac78fbfca733))))
(br 100
(k 7 11 0x92af445de27cb34929525ebf433515212bd7f8494e2bd7ec6466844abc7eb344555e2a59b372562e3547883c5f29598a6c4562eaf22e449163db354e334509e27eabc255f278a6e4a3e5451fb35355151432511545a9c57e4e4da56130d)
(br 142
(br 119
(br 103
(k 6 9 0x50c9c3549650c50c24d14964e91116489122847ca1af193b347c96a5e8e91c45aa259a11766ba45ec94d1489cc91a1a2f450b36122f64a2f5a29b)
(br 124
(k 6 8 0x454689ec9f1a292ca48a8d1a2898d6d3e5254549c5c929112b49f15e66a4d6a75262a18b5336aa2d5151a2cda4a64929e249662514b5494aac55a2bd)
(br 131
(k 6 9 0xea9d2d43993d2df417f93685136a9109346b627e6f1ed4e2aaacdbd5757d5b35b342455a205d2127375089b3fc3a9325ed8e622f5a315)
(k 7 10 0x58c92c342f499a0a4afd04c89938b36123a4a10bb4949499a86adcc5fa1d498af499869ec2d4fd3fe62ad827c8d669fb5b8b85a8fda08ffabcc45a9fb492935b3a8ff2bc4c61a56e127fb3466a6d32891d24ce6245c50d06921492eb4468942cd2b4bd8484495a50d25ff15))))
(br 131
(k 7 11 0x85334f915e2149296acd45536bd17a5aa2a2359ad1136a90d18a9214350a1329b1f2fd21a58da2b7668a726cff54a2c33d9a33c8a99a6b9d82899f09494b50a267a0ad1398f9485fe9f1fa1155e9154692eb21fc454968d2a50221448c54469fa731a22b4b5236968aabd2717)
(k 7 11 0x4d97af90a15a84dcfd9b0513126b437f91522a11ad1939533f0a99b89ec9eb620493a1c5e0a0cd2e66a9f08bb3cea4c51a4caa454899988995088d60b1c919e21ccff98af5fae9092d4521448852a43f96e4dbc6629182a4cd1323abc5169b6789915e2dd9a26537371a23f8bd5b9372516e5493f4d8a93349ba1a9df30d)))
(br 86
(k 7 11 0x20eef11786915778cd45c669d4ff4f8ef67c443fe0e0a327292a1bfcaab35de1deff26e4aa0e77b353e0ef8ac244a9521c60e77b359ef912743477848bbdf31584888a52ef08ad25def97f83a9113e62f0d21a444a1222757790d7cc555e8d063c65fe49e1a19f2722aff77b548ba4a1844552593a46122127b277075c884a1a7b4544568278c1c77a1a92be55e1fa84c1c77a13153e5febd)
(br 79
(br 127
(k 6 8 0x75414829155ec24a48bd98982e913382899cc435a13490d7215e9f3071156696a45666131455aa6b4c86b4cd7aef)
(br 102
(br 177
(k 6 10 0x26a8b9cd9eef0bd2662a67c2422e7d25c1c99a2e4c4f19a83e92b31a0bf467868c662a0fa44b448fa66b983c143e8891533704b3ebbe1a1123e96e46cdc8abbda21de46d8486a6478bf52af9)
(k 7 9 0x1231377ea0b1524a34667070ef3e846cdcef6892af91d24dd253bcfa3f4f94ab3c2760e47d152928cc1e0a4349bb4468a55f33b1234c877b3de2849152834919ef11124aa65fa435190f14499f25828d126e778554ac35f327))
(br 92
(k 6 7 0x8b9fa0f70d5ac4449d121cd27608a91e254cee0f0520a3be1a4353345dfad52127e892bf5051de7ea54f61e254cee0ebd)
(k 7 11 0x8aa4af917a74a322764b0509998a32265d227450ce2bd92bf477a4a6886a8f94e9ad330d1aa0ef7cc34d53f4fa4ed0a234bd04b778ef298afa326b9d9f62a274bd1d29292afd17a6a8f94ac34af8f9356922f4b53d90545482d54d67d939071054a97a7b0fa3447d5e93a4abe43f52a355054e8d13a49546b041f5fa1ac7d46905274b53893577b3ce709))))
(br 72
(br 177
(k 7 12 0x19b051a24c4336aa14efd98be48aa0ad14587cb3515414fd8bc1c669fa18e45a360a6aba441d9a7e866b460a48d1541d7b190d17c826662f9669aa3a45ea830914274cd5190cf7c87533daa4c9094cd7b317e88d2644c8d17cb3474a62d51a21ce62bd8abbc3bd1a82877c548b917075e91508b7e89377cc5aa254ef17afd06553a65f30d)
(br 170
(k 7 11 0x11a4ec14445ded5262939f21cc499aa75212cf26274a65defd1157f86abbdfa31c8a87183b460a1324abbc41532d17cb3426333505fa7c89583839c15418c89a9312e646fd20f0526238be64a24a8abe449c8e33ce70568af45e868af4994d91141466be68a20b073e6760d63d87b77a664e234d53e6130d)
(k 7 10 0x1f3151435e99a2f47cb363f05066c15a2345257c8fd212b920a8ab45255ec1c7e84251ac719ad18290727693c14fd3fd095ec644158e415a2e91f28385e917072987cc9509a18b920e7ccec6a97a4cb348ac25370d)))
(k 6 8 0x19aa91fabd105336421fb257c8b9505255ec1c7e8fd668ff3f4cd639073fd7ae904db34b95a8485373b49e4b0d))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [95] [89, 107] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
