import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H3.R1.H1`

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
lemma closed_to (p : Nat) (hp : p < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → 108 < x.val ∧ x.val < p)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩
    dsimp only at hlo hhi
    simp only [c, show x < 217 by omega, dite_true]
    exact hmid ⟨x, by omega⟩ hlo hhi

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR121 : Nat := 0x2000000000000000000000002001000000000000000000000000000
def rootB121 : Nat := 0x1ffe000000000000000000000000000

lemma r_bits121 : ∀ x : Fin 218, Bit rootR121 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits121 : ∀ x : Fin 218, Bit rootB121 x.val → 108 < x.val ∧ x.val < 121 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed121 : ClosedState 218 (rootR121, rootB121) :=
(br 107
(br 130
(br 99
(br 140
(br 82
(k 9 16 0x3f48da142e53749ade534bd80ce49593e978a11726b46c54898672be5793e7fa4e5644c8599c898c1658c1485729397947484f79bd744ae428d94f163479c90b11e4f9ac27caf90a4e96163479384786d49c74fd3091d14b51d5f0b1ee90cbc50a7d1653c7b9271d2421274b7bcbc405ee4055149ade9f23a314b94e9034869b0b37c94a5a563054d9396f9d895bfc95a3cb1a3a16fb13752d1e4557249e0227c50a032f85852e032f11642cddeec31425754d0c619cd68d15665a5ca5860d754d23aa6a849793f259590348676933c852e02cb14c5bd0165a3c4e63a58a5e2ad1a6740855a026f18659956671722ca4c8d92f52d3bb789ddbd72476026b42895ce5371fe8d2731d11a1848d318972f142468f29f4594753c52dfea7c8c5355f52d477fa9f2b0c11029d0deaf9cc9ca58974594b92cbc4ea42105ea0c28d1e58a2a3034d52132cecf6a710349d2228453b4d0a4dd2726ef72961ed0b819ee1272f93d34da4ec30503278e84ad26c10ce4dd830314ea389f8586b29e9b1b2a24ad37ae845cbd3706d49cae9af746b44468f65882862b4f090bfcaf3da161ec9323d6347958496968acac95a1622cf7142a7496975d2ba5b55da595d29d25a6c8457696545fa8dd265e495211fb49242b690a929fb510f795a175d10b3deba40d27a8d366e1faa8a0449966a110a9394d81a2ab114d81b4445692a88af27e9b219d829cd230ca230c84536430113e4996625c8b61a8411aff23d16494fb5186991b4f3ec45ae5010df250de4b91aa73da0429e9aae9422bdf6468a32748569ac6727d)
(k 9 16 0xb30c359a844194f59ac42cd420fab35881b53ea7608b32e5fa8507d1153e93b7ea0d0234d2222a5d08328902499b5422131555b1493a461c5662127148d5e48c977f893126712468310638aac6287b20e46a706f1028353b0448d352892325cd2b94f828ce537121978b995bfc33a02388b334cd5862ac24e7d3dabc1ed4ec1648972bc8f10314b51cf72192851eab214295430c91927255c885247253eb4c5c92153c59a475d3e93b11f477d9861064991e4bd1ca8a9b37849c5629d22a3dc93578f70d649c5468c1c358711a26b49a5d721aca126a9d1a24b841a862aa76189192e7108b4262ac507f97e2aa1558ab41c97017d4e3e92f689ee9a14eaf4262b4708318c5f0be7b53c8c25d73110f74554e848f76891541d1e2771541d5e9324683a2aff5893528ca12c49a85f20dee4d4688689466ab935a7c458a1848b91c48368a4d828d14e5ca021061ed22af2ac5593ef715e7d8ff53d563dc9cc9c92cbc1c53a46d3cf6a79189724c4ba9c5052f539728b0a74096222ce28d0e253845a9d72850fb9d8c52e47145a441fe8b538d346c8b4ed3e24c5d25e9d9c539579f62a28227c93a5c860e2bc9f08b3292f4ed514d56d38a9d82bd))
(br 122
(k 9 14 0x5893952cdd2f04fb349fa766a295a62547ca74335667ca841f4e666ac49b9479c87ca932fa5a949b8ab0f6b12ce8f0940e17251823150b5084ba2c50b0c23c8b1fe964bb454a42d621f2a12c4528bad146837a948d182c534c7fcae071d2762747fac5f64dca53347d89f1f6c338a766a186c125e9f98655a744b86930e9613fadb0cfa0fb2f53a95a7210a73449cd3d562455e5889f2c67e292ff0a7628a71a32569d3c175fe4fa9f0313f9288f29c7da4a4280a1453cfe8594f558d311b4d29e9bc754e18446a16a161ce54a4fc1bd0b4f4d40df4997c2d660db39069b0e729aa748598a29da71d2732d60c6c7c838922c51024193f38a74952855e21268cd48124c2163a34c834ea9d82212244a192acc494f6495f233542af29a3ea9d9210b485829b996fb1464b51d49966d109d9a939a68af276420d3286734f4dd2b8ea9c1febe1027b3781ecff4b3ec42c7b48a42d357c954a18c9f19a6494a511213894142941a68830f641d1c7c966544f6c9242a8a964a7d1f668a4a0f67d648418f725a3cb483a9e29a60cde1220c959c5a223460c754e4ac9596c4fc9fd44fa6693a57d2c7ccdc52cfe6693a8392a4d6213a4aacc8ea94f914a127257cabc4d69a4d453a02817ca7d5727)
(br 104
(k 9 15 0x2262ccf992b0c0df2f4ad2559a64b9083609a620ca11075194ed36190b34d275589f10769ac4fa24e85aac34eba24d11a6ac4da20ed324649d3e13f279faac495a6b19684fae47f85d27e7eab256282c389b05fa9513e424d328491123939373e5fa995391b24e84a5b230db3f0da7ca8449d2d919f29955b14a0a52a4850582938e87b24d4e25a859ec8ea1296a5d621472fcfc49bfd564a5231465893e42c6c3e523306522e66b2713e53c4bcfd5646d0948d1158cb5f622cb11824252d4bcbcff16226a8ea5a5f55cfe2648c5c8b98ec9c445632d83a341ae4e7e9078591a5992742c49cfd8e93e8591d27d0b2ea844f9fe12b96d1c38bfc9f9fa6425b471ae7e4f849cadfe8d55849c4cfb20e4bcff24e2648ebe8d11e599471ad464f94727d561672527f2b49c9c5592624d3f0b58b344a51a314d32a27f42e3a4d50b34c8d42835a3446b150b668336572908591169d74da216b366c95ee2173718a859a72b81842e6ec14a469c944acd388d34808ab92b344fd5580925a8c764e49c7f0de4f8ff0b20ed30fe0fe42a7e1629a9fc1c4593f2b699f41172b69893a7c69974ff1d1422147f59b36422cc8d2ac23cda95b4c699221dc8d23cda13ec32ccfe31451b4c89a3430d1a7f27d2c2d9a63b8774884acde9323cda4dd2544d2b30cb33fc9c459224fcb146865142b33fb349387da572344c9ba271112ac14687b13f89a56c33f84ac1d2b69a5e5aa5)
(br 128
(k 9 16 0xe2ab2e4538a7409225c90b2bcfabd26a93892cbd2785a941c66a4dd2f8593f6986193ea7504264c3102a738d542949f9f9f27d09f9f87d7cc964e9d13f8d8ff13e2749955cfe4622a6f9789aa82a5a7e9f13537a944fd3aab93b142658a2a2a58fb9fcb54a4852d12f85a36294ab9187f42e27392429709930d821ecab9fa464e55d7cc9d3a46c3e6729ac8c2951eafcdc9ca964bcbc2647d294b99c8ab309413ed2f3f13248d3a2acaf276b23e4af3e83da74975c8ab06d929f67b30d4b275e81063dc9d3abd18aab18aa56691346c9ca6b230ff37186a0cbc45862d0491d753218a871ac7f7dcfc1ed5e17a48d3aa72ac4c8f660abcde2943da9cc33fc9ee6652264b42ae4af711d559f6ff918a0a72ff8d9253ed1307b15b9c99aab628ab17a8ea65a71b9f8a599b250a585b0e5e0992ac4c9bd5e3ee7f61085a829d216bd475322acbd295f661d546156625e5ecf7619f94b7cc964e770a4d2c378a59ac565e1fc7318acd26a69c56460793d95613eaba4b1496a729fb4e364b51514b538bd578de4751148d3ec1052cb44f95ebd8a865a9e473511e16c3e9ac509a65594d3f3f03054a57a4c3054a6ba589f2bdf6246335029f0d6539bd56f993d3c4e64652c0df4b30e430b979250a145b142bd7ad39f9411a637c94929fc24abd296966b32c92a72274bda0c2e4f07)
(br 146
(br 131
(k 7 12 0x2162f68234d62a8d2c2a271216a1126b13e858b4d0b17ac548869ac43fa854b3924662a16cd12f2846f858a52844e5f26f628bd27ea5126b169bdc13e49992528df4b8593f1624e97a52d2da72113e1bc9f544fe1bcd32572d3143f95e4f8af6992137a747ca5690af44869665d452608f1fe7ea0beede0812953efb09d5c966579bc272a54792157b4e1727)
(k 9 15 0x1231a68987b8da17471475787b51ebf272424d4fd34e72545479392717a528f655c6d9b3f11b14a59c2c47a26f948e8e1f28f14a9f9b89d314b31863da16a394b4fa944c94a3e94152c2ccde498713dd1d3af9938295a76348c9bd2e5e4d4fd13e3d89f55c9cd31723eaf451da634d7249cfd50a942749f5e893b4d4a13f2755b14589233d8af2c49f418b127d420f6c555b367e07bafc8c4e64685859a46af8dd1c5787b15f0b5295f59850d6493282a39f5f3272ba66a4e2cc96b1527a5cbc8987d3f449af4c21fb139c855a4cb5d1e4e0fb2ae4eb11067b66cfcee57d2f1fa26a2eb0c992c53a3243fac59ab324e34d27589276188f24ea3abe1649c34eb72197a9449cfa52d277e855a84711a651e4eb14e824d627d5ebe46983d9f258cec9a9fb139c87d3f45795649af4c20f6b78bd3ed1c5897a529fc1b5627c94b3da4e4e1724e94a7b07d98cab1ec3d9569393ac59b3f32d844252d629fa3e5a63f6961fa62aca7b9a73b8184faac29a9a7b0cb2ae22a507b578de52cfeb316f55be64e1fc5050e4fd6c5286f59c0c13e5296c6f7e89f1ec4faad8a1ec2547d58a95a7498d8658f69a9fc5e91b4b55640d4ec525a1ed228185e9c6a24b44fd6c4a8fa7f29d62d391d3c578909bd72325625587b1ee9f0f64f956c515e29d62558912c5114fb4e462174714793850a826f7ed3c192af939fb5f1fb2f59858d1c6193e30c9f5084fb4d6288d3c49e8f5f4bd4a1fc2853e930b1498f655d1c6193e2ce822946494ab324cab30c9f50bf424d5e5294255b144f891444b13691d0fec32c49f52b4e7f2b))
(br 98
(k 8 14 0x889829fcb425f27539115453251d3f84cd425ea5306f3390836092f7cd0427e4e20cb95267e3fc5590f3f1399f939918a0a728d93d544fe4614a60a349993893be53f9bd84ca1498dbfc9ca473f15652c9cee2f4468c1444f67ca941791b35aac48c3d8a6a53f88ac9d1b35a7e9efb13b2858222aa70f69193b22e2aaf5e9111ec34cb6398f72309117211a8b53a06c21264594e8d8882ea2c289cd431514e1fa9322d7222da62127106f498d639916b9468930ba8b2aa7e9cd42c14f89f14ecb1327d94e7b11d42d32305112854e9321621739308a16687b4748d4fc46a3b5f4bc2d91a50a7c252c15869e6f8aa2d4a4e541212a0d1ca391d504de4553f4f0f64b54aff07166884a83475786b1ed3f3f55cac96a7e0d69f24ef9a785797222d422e4de9f093379a645516bda091528c8597aaf06b9393f96a7df707)
(k 9 15 0x8db4cfd27e1627f91a164bd0b3f6267710b5590b598699f4fd1a685a4469c854a1ec84a4296a5c85a42a527ea7c557a2130b115a792d1f48aa4e7e14e6752b4d632b058a5a3ed7b211863ed6295c55a648497cb617071fa66825e168dcbc91bfc4b51d7ecfcee1fa4b54785a9448dfe51c7f9f9dc46d1a7e8ff4f7d92d33452c2c27e97acc9faac5995685b0cee7dbf4498ab918498a34f4fe2a2ac8aa168b24d4a8d958459f6cd22a4b51da8a344569a8e92f96c2e0e2133506f3064f411f21167f9fa4f391359fa4e9193f9c9dc52865c9cfa27f274e8a5424939dd1a235fa4bd2748ca0cfd3566d84848c34e99a456162cd3f18461956777e8b10c32acde39a9c7f42c8484cac51d27e7e14b1d60a4e4e11552a2c52b0c9f9fe52aac212b18a94a60a4d1b2b03f926cb93897b0e1707aaa844fe723066a3f50b187353b90b3f6922f48d30c4195f2724e9795f0b26afdb087e9a73f49c52d1d0b09abfc43cfcafaa9271152f66aff0f6af0be57cfec265129272d38da461bc6b93d3df63348aaf43051117a66d8437d36be27cbd24d5e126cd22abd38c9c17a66c265f0b0de444f60deb315f53df67b14742cf637a2d4a0fa971bc2886f52a85862851113a409447d4f84b95e284c1379154453e8b0de45942a71165099b0949bf43e83ea5c85abca73d8974547f885ce4dea50e260a7d161166b0f6a742d8614a8a9f44a5117ea72222fd9f8af27e2a8b1115292e8aa9c8a9490ba4fcfd2e255830949a345389758837a5c88a3c93115484de8b52828e738aaf49357b4e5622cf705ed05272728208d2f62b619f8c324e42093528935ec8692d3242257154852fa4c2e0eb9)))))))
(br 129
(br 143
(br 141
(k 7 11 0xa714e9b28c628619dd662c4a519d3616a60a6d0e30ca4a8226eb2b54f848495a6a82b51365bb46e65b039b054e454c14d94116a52d2586099a0d3c4ca1747599bc304871d8c318668a941ad32c15189fa24a8ab2b1a94b1941acb0536465415b4504d1acdcc6193f6359cdc264a53e91230c55cdeb51253eac53612b2b0fa29471496b29b4f89ed34a0d3c589825bd1d4ed3)
(k 9 15 0x3047c8f97b8812826560d742f4c108d1bda2f931502304c53e4cb5128227c9934439adcbd2ccc3a894160c2c2dcb17c8a76094118a60a6c3e6c73d0a55ac65020a17cadc4f5f2b112a66acc6194ec10c3608c34ba94cacb03da9c2567eb3958b716ab3859233dd360b77c9667f3049718a2547d2867a8cad5961865896e5983dd5d5d53cac20d6e59c2c30525918c37ba6c66858be4b33f8b3255822952ecb328b72c4628cd588c50f54cb348d5bbe4234955896acf142688a7216b7629591876d4ab04e7290b330c7c8d62845f3d86b1ee52a7958b530c5aa0c94a829518659a82a1c945992761cde162c21bd8238ad45646f4aa6ec3182649865e8675b83b18a4f7ca9ca189bc8ea29093db1a7f254d88ea9c4746d4bb0c94b149399f2516e679274754e4dd87190b750962a68976785397d8214e6193ec133eae12a62942c148eba14e891f4618fa4cacc53897619b462932535233ea06a33d65a7427ca70fac31494b94e5bc86564d57b0d15a97a58868ad4a09a2b13a96e2dd835d182a693a5e9475054d3ec8417a9918aa70b19eb46461a337146a760d45361864f5624856a9b13d5a9321873d36adc908b7ae93748ea2a714130951465414686290b511e4d31629d9ea7d96ff0b31a6a70b69f0c32f87b50a5e562dc9a9829f2cc5a98697858b710e274b541acc5a9869728230d3a4ba7d96b9))
(br 122
(k 9 15 0x464858b52c5972713f928598b392c2c6087d67b2e4e2644cb2c4fa9c9e9e434cb733e4b3f918a894f1d48453a1613e8313ec133d97270f933e4e1865b96c58a0cd39fc96de9d0529f32747865c9d9e13d4ad6a2ccb12dccf68c8c2cc238b61750669adda26192b50d495ac74518cd4d833592679fd666196a08ba1d2d232d69da0d6e2dda7259fca44f9f227e46123849a28d1162949d65a7c3454b0b121a588b24e5623c9f29c425327f6586693b2913b2585be56e192529a48c881346468d2469f42d6a1a2971215464a68a944d8d114ecb3f925478cd4fbe56227a852746d48453c644f91e4a4fe2951b0b61885c9c90919308a70e69f939b43e4b127e473d121465461accb42e4e9d60cdc28cc3529662c4619475aa951e29d250c59194a42583374f8919ec3f94e2953eb50f6b10d15454ac30950d6a74fb0429cde0dea78c8b4a726f858d13face9e1674716a59962304b54f9ac13ec534d6a5992516669b456e52c5b34d867f9fc6c588b59c869b46520c39eca453d4f392465b8a56192358d263609d1b516c12c4b78ce205625358a274339b582a7097a386d5bc975393967ad429ccf958a79bb0e3251c5895d5ac8c4eb0495b3e4229f3948c418b72c6933f08b2c693430b52f8b72c69208b4eb3d9622c33d9d4f53cae3aff)
(br 140
(k 9 14 0xbda091a618b723ab31eec34e853b045eacc61a945a97a508b330d4a30cbd53c6c91881528a530ca7608bd30d669da79bc588b95e9473dc5885d68ae4a78b12dc6ca3a9f0b5291d1025091b68ad468ac42c49bc2d4ab70a78da4e9bb0e9a2d4b117253af4588a75ed3e2a8f03ecae2a18a9324e919f4494a732e4f6f4e95714f2753c539237b85354b0b0bd379a691a9e9e7d8d9434ec24e829ed7ca1a776927b232969590b22e864f646f7083177b796d4a27a814d5820bd9da948111b358aa474f5c8408ae9e4a50fab55c8a53f53ab316a4ed4e848b92a2c5288a742526c12125888b5293a2944e94a7d6184ea4509295820914788b4088b182831826f4ea958b4d1ee5954e0e61cdee9b27a628735e9acfb239ba7c09f959f56a0b638cad0b5e8c3304b128e93a94a1a8e93ad6522123e87319edf4f25611e4bad4c329d97274e8b34ad4312b84d1c22e6a0fa5b958cb91d3c25e56274b565c9d7255c959674709d344bd208a70e2b33684f4fab525691a36934f8db3c9c853cd6de14e7b18aa3b982f6125a98735ab89ba38b9162539725e9f69e1154faf4c11825cd045e886b50b15292ed102f62a52a0d162f483338b14ba9e761ee53ad46598624c65bdcb6a516e32d363dd3e2844e93eb94981cdef4b1bd4ec111e538528b94e94f4b14a6f45860a94bd27526cf2922d4e22c4324bd45ddd4e22c45d0c45d7d475ca5e562dc3ead4a8947ae868a349f2a27b9a2c3a6a943592611a9b22c22cd14696293af849a7c3dd36345268d36868a4c49a7d8ac19b85ecd426def372d44b8a4a7af74db444f89f5e9620f69f28c5a97a9b7b8a3679f44dd6753ca228ca5bdc973e9372569dd9c6088d5897b4f33a9e46ff)
(br 146
(k 9 14 0x20e86cf09f9d8d1a1dbc48d735f11e2c4b54f91b2e54a27c5cd7d662f40e258b4d5fb0a75f212baf9073d50d9f271627c92b67826b0b1059f511667cd0416c831bd662c5f24ad9e2f47991d853a13d53c8c68aa2a510b17a649a27fa5a46204a89c430d4e85a845e94a4cb44deb310b9cb3e3642c859e42dbf4a548c274e2859113456a42d06cf5cd3c669622dcd320d7a5bc959367d5a85ae9f515042575f2d90633c6716634d6233d6e7d91d853a2864d89d69ac4648b10fea126d9a335a24ad9eb32566888f4dad46891624e564d8689fccf0d158b34ca20c26d6a5b34d1e12ba596c599372334d3ab79485b9a6b150434e465bd84698a32956ed10419ac9321cb75985b20d9f6b0b7328b768cec498cf2dcd394cad7214159bf4c508b5bcac21c9f358b730cb33f8b09a2b52859e5b137230a54d96e4fb4e373f088ad449a22bd4f88326c959369f5b911618a30bda8a9c0508ca6d65d4432cdab73fac43149d2e59617a7318a811516297a514da7e4629c478d13fac45b9370b0a1478fe37b0c316a2545119e95f2ef5924e564da7d4a0fe3793e8105896a37c9cfa1bce29d2e44c8cd2f50257d3a48a6c21d6230cbe294b124cb70b719b61589b4348cb589875f3f90b264619b55f3799424cbe04758a04509625299458a0c32d7cfe30c5094a4cc2cded1598a50feb103fac4b73e9fa4eb245894a07f93cac9b24f0b4eb0c5393e4d91e1375f27c4d9bd2a4ac9b3883fc84b132af4539464e90213695adc4f59695a9d42c512a528b72958a0ca7f1095ba3c6f5eb45f337)
(k 9 14 0x27eb510965a742f94f1b1864fa824fe133709d5b9095e9414456aff24e46eae8484fb0c4fa667e22ab527484cdebe2752918645c6d9e222bd2824fe22b513646d0946ac5fe242a50cf40acc649864f91b0fa8167ad49491e8d91b67897235feb1a4a547f84eb3d4e42ca76191b2748d90b4eb3d662949d19ea709d659e56e11547a374f23647cfc4fe528db3c474cd58986ffa49572af0926f5f1873f24661bfc49d4e1ed1d5a88d23727618aba4ea724e949fecb84b3e7aa10c132c88b0d4a0de9b11161a3d6a22250b0c1f3614452a4466ebd1420e27b48d15b0937255824de22b54f849cdc4266f5f1161c53730cfe2228a9c438ca53749cfc49bfd6e2233722a4ea364466f4f222529116087391bfd4ec514e33d3f88805b3fade7b3f33e362c4c31c4b30e2b72164a85ba2c9723d6a4751acf9483f9275f0b12ccc32dcfe0b15bc45273f9b87124c52b0c255495296a2d438a5d629b19e11ac133c8ecfd26b712e5363a918499171da5a3690a9dfed10388937eacc618fd9ba5c49ade7e0b116cd3a7c54275873f478c32dc29516a70c15ba4c458f661a5dfe07322d1ac114a598f71ac731fa46a168b022cd70946a4d833748c2233fae91d4451542e9e50c4569e4467e454c1afa4e125650b3dd6a5b0ba499ee32c5d4689d0d6b538a5d3e05f46a2d2307b598cb4784eadd1653d092b2b54f8b709f849a28d4996c49cbd474c64749d38885a2c94a931d46a5d9eb9)))))
(br 104
(br 141
(br 102
(k 7 11 0x2343fd1aa512b7b8b9294b7cfd169f0f623c6f2469f5e88fa253f5b93f48d624950111e9f99c4fa7e8b52a6c17c8f18a9f5a8a4a95234fd6211a9f4fd6ea312d4ae9e2029f9188b035c74b10712034d35a34da3d99e7e11e3ba8c85a2d4aab0a326d620fd4a5b8de27e8b559351034928d3eb3)
(br 66
(k 9 14 0x2dc2d6da7aa029f16e69a9c16e3ed3e5f404b9a69f42e66a67a7e2c4c32dca716e53ae69a8d11319f259a89f9faf42d53e599860a72556a9f6996e30cb12ccb73e8458e6b734c4d966678d3618c12d4b34fcd67a2cdfa5a559137211661666f539595bd3f3516e4d9a7755e904304b3a085996f3d2f6b213e46b042553e53af437ace6a2f4338fe4fb0c1fe6e7aadc5b8b727dfab39f82ccb737af642991119e8b72c434d4e4dd4a3ec469aac852a3c5e9865aa6c4dacc34d8658ade7e5b426ca75ed445ed54539365bd36426d11a29d9e0ff6f0bb3d14a8d0ba529f53e11a69946a55c869a7c468d33ea8d621634d4fc46b3c23cce4650b1fcde1b47d6985391f6f1451aa5618cf0a58589fa6ea5618a34f8a313ed358d341f452b4d6248c5187d69a953e295873d11267bf4534a6cf54a6793d91a356e27cb718627d6a69a942d5365b8a51ed3f3f14e29cf74fc8c22d4e1cd3e4db3d7a0fa5cbf453af49e89f2ddfaa12165e87b42d9e4fad44bcb9338a13f9bd6749)
(k 9 15 0x2ac294cfa4a8c478d35385251ea530416e929bb3d4663149b498217a46d244b51d5297a46cdd9e8b2762335733c9ed6e6a4b535092b4eb6a526e9ab3e929f11e28416da68f22d6e2dc8d3f47e9a71d16ec55182248d5197c6722c5aa3d561f67b0c59ea8c4698a8b03b292533fb4d3f3f2562ac9f8f89ba7e464654747c58d3f3714e5b8acd5d3f2b609372542c4b79b8b99aa359e116ab15753d6a9f16e2dcc645a245396e1a6ad8c59bcd53ec1146081a4a6b374fb3ede7314a24ad35b9562952f5180bb35b487fa9eab2349ea514e618b790b049a8a52f45c96e8d2d6927db3d1625a42e5e9ba9429e9f2317a1fd6a1751a7eb3c464d3978b79bc846098a5a97a28d73468b5929f6294c1116234e6cf9bcd53e27c27d6aa314a2953e489fc244995e84bcde8b1fd4a4f598a514a7f182529666f2b63fadc1ec8b53cbc538faff1fe29e7f9fcd3ad8ff565ee9f0fe0fb1911ab745b3e5624a314912d602ab07bada7c4f88d11a2358a9f2dcd6254a513ec53b88d3f469c74c547a8c5b8ab628cf468cf7e88d314c32ac6191ab711a629fa9f30a2c5288ea94b130d4629566234a10e2235ead3256890a369ad56e3045e8fa529249e9f6294c52d64a80a053e7f9fd2c539564bc8d30c3bb15462d4bd0f54dd82990a352a4660b153e59861a3ca723e52aacb32b2a6ad29f09159b3e5602dadc9f3fb0c3f93eb30b73586d808ceab061cf455bf58a2aaac97f5cea3018ea8e7f27)))
(br 123
(k 9 16 0x2032714f2b06f04f52b4d7a424a50814fb356b251164bd0b33c20d4a9f5a88c9f48d3356216caea7eb1a6c67a2d7a12625d665192c4f926519191fa93cad665b0de14c634b84299b514fc5897a62d74b62cd469b067ad466acc67af64a17b098ca2d0224cc328c618a75ea2c10f0b4c9275289325645a5d7a07f49ac4a566accca25625450b148d4fb04958d26192b7c837926f9136c133d234faf4858cf4d89f95ac4e73714e468698da41cf440a354a29626616a561896a5c4b52e51a9467a356249d660a32ccfb5d14e4189749d9f3d20e41d0b5299e8f5a88f93f92ac44092e0cb2520d4ab366ca429c4697a9ea7c5a839a7d7a214b59ea6e462d40935b4d89f9daf6421491ac629ed3e2d4bd45d2c4d88513e67ad4bd45cdc0fa7b13d5aa0d3e4dc8e321ac3154e2d53e7b08508dbd8ee97a8a4216a7d1a6304b6a5aea6e3e2f4b11494dcfc24c2f4fa62a7c49a9e334b17a67c8656ff0d390a7e2cc4692e69a4e5624e90a7c1c4fd92841a94528714988d41a7c4b8751c53eb38cd2c33d261fa4699a934fcacb648c9fc7c34e4a27c4fc8c12eb3a4cbe334b14627b273f53f3b14a599193f48d34d260fb194fcacd61fb2525617a46a5c7fa7c4ad2f42a9697190c35293e50cd35ec8516294b314b8c8bd3364a1f4bd90a7e16b9)
(br 147
(k 9 15 0x519a627d6a2dc944192e2c54669cec3992e2d8a6a9da72b3ec398b7295a70b13e0a7a8656b71426796260a7d263ec5394a65618a127695a16a506d8592b474b681598c32cc5898613e815996cfb4b8408ca8eb3c5983ca053f3b126fb5184fb3c2d4bd17af90bd41b053f0b0f921649b053efb16e29c24d7a9f09f49addf229c4a82eb149549a7d832b39cdc5a9827d8a71625aa5c679cece30cb12dcee23f3b0b151986fb9f8248ba51a94b51264b922cd59ca44ad4e1f70710b67ad47e85d5a92b2829ac2cfb46b053e083679273f22649a5709232898c14651f9d82488b61959ac3053efb4b86196e14b254053e6b23a4fd625b89e9ad3f3b27e5286314a5aa7e9a7e99afb518b71265192eb12f45754d4f6ce1acfb9f89325e56a569ae44494a599f2294f94ada6294b3a56971121e69ef94781ccd395d345b89737be63e0f24756a8f08314a772791e19a99474a09f28e91ac52fa8c24ce24c8b119a99a3a5e7e3e45ab4c4458a918817ca8c474e24ca5d3eab)
(br 105
(k 8 14 0x5a96f0727f110a55a9f616b4916a2c52f3f838b714a58a5c9b8fca40b510d4b4fd3d3f91a5624a952349114a9f9136f14a5857a978faac2dd4a5a825e573f0a54fd2a448a52f52f1f5583ea5421c8b24e5e8f845cbc3ea3b3fa584ee3e7d4ba944fd16585114baf572162950b7306763ee9647cc10fab94ba94295365591f4fad422c4595b7da5e5e40449bee7e11faea7c60a5e76bd7fc84558ab27cff91892a52305734f95858ca427d6a58bfc1128d5392b4bae65f090bd47dfe11205f96af52e5bc979fc7d564bc4bcac55c7c8fcfd72fd)
(k 9 14 0x5a97aff1fe853049b9fe7f09f2e4ab5a99a7109f2ce6e2c47323cab468b32ace32d22695858a5458b3427d727d99eb538860bfd230b967c4d1a08b97ae49793e2d59f37172538855e92b5abfe33090b97f84fcbc5599e4fcdc5c9824ad375ebfe3233cff89bf448eba1ec9b4b90744d1f668e69b91f55855a332344e124dc5b9169dae44b4cd8faae4244c89ca48f13e89aac8c99e89a6e234c51731997c249ba0e07d8cae65f210c12cc8cae65e89bf696a307ecae221fe5c95694cae3a2dcb32ae2608d5ba6494a42a526e235217f9215ca7c89aae9611ac3090a7dfebd090bfd3e52adc52ae417d262dd479589389aacc2495212e4898b790bfd0a1fe9f0ff4fad4b313747852c75feb71fab90ff4982fd1e560be9389aad9a474668956096efd1161867f24df66511f3eeba48cfba583f936b10cab766ca48e8cd7da0e8f0cd5b841c951d47dfab908fc748ead56e48c27c4d1f4691d2343494a11127c4c52c7ede06b27c4e972d62862c4c2e52a1ec8962c7dfa0e225a712fc4d1f66aad463047dcdc8123a8f095af4b590bfc25ab14a83dac45952358a6aab6687fa7c8eb3c36a3aab5a9c42d51e12a38cad1f558bd2d45896a202695ec85fe9b09322e6e19b114791f44d1d558afcac7f97255c8c156ff38c7455c4e128d17a2acb995852572ff8e8b32e45eaae2613eb913eab8fbf52f3f)))))
(br 124
(br 85
(k 9 14 0x4a51548d0b1019692d0234e36162c5656d309f51cdc49480a7e46334c524a28495316aeaf24a628bd272c537d3e56f7053e4a53e02d34792b44c49bec9918a1c57b2557829dea92a028f1ea8088192abd6e044af4c52567a12a50cf4f51de4a95abc2bc9bcad8a275412864a29cc90714eb14cd7a85eb4c578b5a75a67780d3cde13a6f202494134e30137af4265eacd2462744ec04de3027ea74929f6af40b153f271863ed925e913424fb21222df6c925689b0d2a44d093ec7bb0d4249d230e27b9161c55f2b12b45c4d8a1eea124250a944e88b34d2ac92dcbd0e2409273dd42c59285b9ad1307daf4cd93a476123a18a8b2f93f3780cfc18a991fac35186284acb4cd4cd5c309333f578c32529915eb728295838a252e12b2b399bc15ec5408cd2f4c537a7e4e16d96a544d91a7e9273f52a324cb50cf427c6f4e94a6589f9c57b250c32f4cd4d91a93a7f012829589ea82774feba93899669414fede142275035927f014fb15ef1f)
(br 148
(k 8 12 0x2c4c32dc6196e589c4a50fd408cf5984b5a6af24e3ec7d40b3d6208f37a95861fa9392784d85829509759896a648d1faa557840ac449d3ab36788d1cc469274eb3c4d916a56089d0ee9594a4eabd275b88f33c6f10e3796e9d1164b91ea561a8452c53c9d3a27493a05622dea5ac59628c4e996af49c29d224093ad35b89f9a6a50b79f9a69d618216cb4cabc24e6f116834cadc2dc634cac59af50fb97a7e8f869915458fb51b054a2564251597b4c69c9d4e0811c51b2b10748e7ea3217275b88322c8f0decb14e29e4f3e9ec45b0447a8412b849168d388831366f22d021bd0950add5ec5)
(br 155
(k 9 14 0x7dc84137093ed6226d7a3ec8fa6d863ecc313ebd0cf24b3d95add173f1094f91625e67b04b72cc9fa58f52254b22c91a6c619234858262bee7ea30b12f460a953e0c528656b718a254c54ea7d26092a76cabcac32b21695862912a57d84316cf29f6191d25616d0144a74586962863aaf86f4ac589828ed2e7a6559849af450b041957ab31f6c30a727d7a6189d59c044189f24d62f54b83199eb106f95a9c13b2585a56b72565b962404859f6f5608fb0f22566f4a8e3254057a3f47aa02408e29d3058a9f399612dc59b3c9f0c13153f3b0c13153efb51c9c4a893af442542c117a2f4c14d8b365c7e7a02fa7542cf1062753665ac4588ca1bd4a0cb0b26d3ac3242a08e224eb327ec222c389229b37af64a0caa51865389f4db045385b4f91622c9f4daf46684f8a67f26d3ab3808459bc61a944acca4ad3a26d2b39916a71164fa8d8af7)
(k 9 16 0x2bd2f17a25e573f04258a53d6eaf18ad31623ecc3508bd314b615ec538cfe57150c52f4fda58bd0bd89bf67e14ac51a6bd7bc944054a19285a95862956e15d928fb16e7a7d588b7256a728c9da1629e56af6290166857c9492ac420cfe4b87b16d0b3ed5f015ec9c8991f14661893bee7e59917139e85b1bcd30c350d0450cf4458b322cde15f277d82cd04b169c1e4a4846196e2dda72527f1f14e598954961612a53b04c57dc9dea20ed308b83c7451c7c8e88d8fbdc459467dc845395e0fb3dabca32de7e34c34e9f0b3ed3e0f54f4b66f25d6727808305fa974bc29e7a84c8c5047ecf5ef1f04fc7d061f50930d2a4ad4e1666096f410b34c9f653cd5ea1f4c3424fb21261a545b87b62869906c5608b30fa84cad42a70b14a82ec247d50c4e7a13261c2c6098657bec6296f410a7608af29d8a598b327d87352d61fd861867d17a61a95f73d80c9c618c34194e30cf23ec8fb0e7e24ea724ec33ee03212723f4204712856e1c58aafa586196e650e258a0c5ba845b8f47e8816296e4f9f8b10debd30c204619c4de0ee712050650b15ee1fa712c495a5e9fc85a62cc49adcc312639b2459986a118630cb7368a11927d578812858a5b08124ca7628715e96e4ad4b6185092b388715eabd666f15e5e89f07157a4ca36288f27d86fb09f629014257a5ac3793f4b6194b67a0c17aaf2dc9f808bd2dce216e4f9f562d393c96c29d))))
(br 94
(br 141
(br 164
(k 9 14 0x23aab10142a7c23d56202854f92415635d3da6b73342dcd33e89c99a9b808ab1229f6285795747156c93d869adc4788d5ba6c4584b698f6af08b34d6e34cfb7fa7caca024e55e45aad133f034c894c9ed5e1dd3f559253ec7fa5ea79dc5798c2acd3358ff3f4d92f538abd6c53e4a7f080d5ce6a724af74fc8c2bca7978814dd21133018e87722e1622c85a42d34f847c2ca7242d31228094e7f22d86a508f5583fd3d3f4d87f47d4f4f853da69f23e4fc9f80a6e7611eab27c9b668389129f256ab1194069e9fa3e9b5b842d1238abc809f6ff07146cfc3f5f68c8c5466034f45c544f925538a726a52a7d862e4952949a91a9f1f62d47e9e48d9ba9d1610b511028b09eb71f6cd2163db243351a224718e9866f4db3c0f6af0e29f5a890a244d933011c4de216c926a8c8cf85ad48fa5e6f408918712ea7c4a99c8b5584a94e851569109537abc5b95637a2d72b3)
(k 9 14 0x84abd1f3ec619564255e2228945a3e7db14a881ecab57917098995118a8b7dcf41a6b19c869a127d19ec220448d6226d027d28e919c6a2a0c941ad1f4d83d91ab55582756ab316a9b3f85aacc9b3ecab5783199e4fa6c4fa3ab722ac509f475365bb04578fe27cb73585bc759e8d4588f0b547aac92abc264d6b722aa087d26d6a929f69f69c043ed099b89f2cd3b22d4e2ccaf0fe8b8993b0cf7da2d2a4fd1544c538734f95efb22a89a2d8a1564f8fb57b347da2d7258430c37a7c4db34e3511674192853ceca3c94598891c4a76095752d9e55d618aa2e3335112619f65849bb0c34e7efb809770eeb31164ab3c5b9a73f28e19b1fad93751d9e1a76507d66d855b9fa6e4a2cc9b1163990a9f0854e536538773ed3e22429d255b6969ba2d9e6d08919e8ba5a72af8cc84ad8b9264fb16634d3e4e55e7daa87f51c2ccfa4a97341b092734cb913ec5ac91527253a6c4566a9522a7eae429ce63dc7d4294f8ac649c94a4445c8e253d862ac545896c44314b9aca7d1d045ae67e608b959d056e28246a7c2d9f6af166ab669614843f95b4f95eb31210fb41a3cfc3f9162da6e2c3274dd47379477db3e4b2b))
(br 92
(k 9 17 0x29c9f2571513acf125475214e8cf30c90a02b75287112b5b92b495fa792228d4f83fe8f2b55a2c4ee424588b84897a6b0912f83c86164ac8b25e91a6a5848595c251a4ac48c65fa504b08c72120f631f616c2d8f64961a748c8499ec264e4acc3121b0bec1129f7d91647d8735116525f644586586128d095c551fb0a22fd9fa5c33eae06f67cad2316195a46204b192d2e1248d1f0553d91e27c2a9ed0b489124a87dd8c8b46889a2cfb1168d38cd48883396e450bf0b15671b088c98a5b96523c791bd13564e361a5cae2a15622741494f66f166a722afb139b8939588b3a0a2242d070c62f94f2dc54b3046a4cb61bcf6cfb0cae4e02a8c67b53c8c49696859f625c8b16f4b0df2795b3c8c8710de4ba9e567dc54a596e4583cd2e4a1274b7dc1e424248325697a2c7da4c224f2454e24968e4863eab0a5c94b621292d2cf641d134592544d1f55925485f76f9fabc4967e4fd079d9371bc8c9fa971fe9f892c659e5b95a162449f212296af92a4ca7042c66124ad4e97598a705ba5a169f21697619192832b21227e976192495b344f94b255591d0971bc59a065e9bc648599e83a7f250fd8ea164890b12f19b09074fe832b23285c8516f713f23d3a22d4a22ca55b861c444bdf64651f4ad872118649d2b485f6b12828085d90a752e4948ac9ca7c8c92cfc3b8acb0e7f1f23e4542fcfc37c7ec32b5588ca5e85a3f1548c90c1cfb20e8aa3e85907163154992341c2f96f15b0cac1ee4a7dcfd5ed3)
(br 127
(k 8 12 0xb0c544fc44888aba4a544fa260e29f4be2a9094b16f6b2ae3b01109186469097ed252a27c45a36021dc425121acfa9f4ac468a79087d48602225828b8c8fb42422e2226cfda4a544d88b2ac9b5a88d19e9b7dc067e9711f4448fa22959e8a8a229b2ad8a0b55753723052aac9b9ac7c459364dd562ac16c97a89169b9fc749d91655818ebb5b4ed372180861a7c183354f9ac53cac33cc1aea7225d21a8a6c9ba5640646ab2564ad4a4ad9e8b8cbdc8fa221218393b8fd252a47c8abed8a52d391f73b10735186244714f87158d263215629e9b4fc8c0fb150c27dc853f3b06b26e46908998ecfe02d3)
(br 155
(k 8 13 0x90a550103ec242e9828b67c64546121367ed252a52cab16a9b242fb8091d19e444679114fc267b2b09f67bed173f09fb0cb34489d8b14ed0b92accca19e930562dace56424c12825855184982890ab4f9662acfb9fc049d95695c652e13eab16e4ad4e1f7012553ec11194fa16cf39c9c29d3e4ae7e2569f6783991956cb685a7d8627a8c9e48ca7a9707f80a4a8c96c0892556a3ea5cb681126494fe1fc2fc652e6559834a5c8d1bc37994338de465014bd8c3f99e378cf3286f40892b3d3f4796c3799e3053e734d87f0c54fcfc1c46f928b6a9e8923c718ca02cf458316568913eb313f2308f3698a49445b15014fcfd56f7)
(k 9 14 0x11512d83a5f4b20e4565ed3025d35575172f8c90b92bdc495018584fc05f72705b8a92e52c970e3156986f34c67c65ee1fcaf12a9722a7322a4959e5b24ad393cac699f69289b3ecd38084252b2b0fb93c051312227c94b6202af2569383eabe4a7b1372f649270fb57c4c4584dc056a2bdf7151626783344f579ecc327cdb2538cfc69897c8c66c7dee19f2521659a4701939091194bd2c96b4c8c862d2c1eccf389bcd392bdc44839c64c5538a730d094a8499a7070b637acc2db3e4b27958849947d8a730cfb938fb32c04528e3252564211661a12952468fb14849fa4d8931eda619c8162891334e32512144d239c88334cb53ee4e2d4fb4b88b3ed9b019f833cb393c9493c4c4f89759ab71f11384c641c60e42cfb49c93c1e021c452d9e44c2420c8b32912a58cc844248d899094a91324efb628d314fa8a8220ec2c520e53ea2909c64a0836992c6996e25d3e6b1a634e4a25d6a7b09f2de3a89a2cfb80cfede9d1254ada64652544c84c8c84a421c484a562b2b579150958acad2324612a38c5656d3a792524a4053f232b24955ea7cadee44c59c945993f0124a27e33210da6295f2b939233f52125715057a262b2729214ea4a24c51c452c06a2668b348c9aa835b92bdc224a55a8ac8c59aa835b61a4ad38f893d443dc444467a9524a22e2611a4a93a7b20e3ec51161f665938b58fc040be6b3ee022bc8b898af25e3e89123a88c388891d252a2051162923314445227192df47d88b41a262bc8b30d090c22f9163f6268fd252a34c09358b3430c9f88a44da919c64a24ad307112a6192abc8aa2d8a244d323e91abc448825299ab513657bec8b80d867eab)))))
(br 89
(br 141
(k 9 15 0xb9404f50b54fabc4f956619015bc74899ea808cd9285d202a524a7aa02b78e9645a90a215154d8994756e16a9f2651d9388e93ea0c95fa24b1d2bd9a8116a4242de133d508b120426d6a669c46799aa19285f495ea496026d07f15ecf20218c7f9e9ea9f93892a7c6193ea12adfa951425c8a12de3a3249f5785bd2c4e9724114a4fca0d3d6f1d2c8b719a2dd9e9393916f099ea842f94ef50ab4896233ccd50c947e8a1294aba68cf4ec64da2dc5bce4589594f9415663b2716b152aa4669aa08b9aca147ea4e7a89f3f4b75c8cf2be4acd408679590b637d34fa27e5b27172fd4acac648a7608a12e5fa19e6722c60909649866d2bc4452d6484393ea11bd82994a89793ea712227d432513d19c67a2d4246522c3528a146442ae46091213e619b5422bd733d5a8992e4388de1ed42cf0b6558dec34e85a9562d52b4fae43894142c3695e9f50c9492bd59b3504fc954a4a867c9467c653a1fc7a4651d0b71bd724959e9d9c89585c9f63280a4a494db4d0c32dc6f5c92b4959e9d1ea80c750a2e4f51370110b57c959b210ee0ce850e2b5295561865390b30cdea50a58a87d14a84a050aa10854650b508e22143fa7cb6c2d02b5678b11361f5633d3f453e5a27e857e94f10ac32c67aab6484f88b2154b192dc5a9592325b99d0a27ca542c42adcfb4d033a850a296322c56f3d08522d6f1d14a20419cbaa142bf57214aa12c42bd42378a12d54627cb167a042c4eeab1564f8ab1029f7e89f5bae59b49)
(br 92
(k 8 12 0x23e9ac548f89d3359f210a5979092d53e25683a7c84a1627632465fb2f4b89326a90c2c334f6334e226a71848254bab523285a7485b3642cf57d2c5595e33d1613e61a7422caf92b366a1ad0919e8b5b85b4ac57c948989f2be570912f4999e8b19e4ac2ec7d2ec37ecfc5395647c6f6182e9fa950e29d0e27d0fa40ad53e2d43dac49fadc90a125aa7d460eb0913a669bc42e42959f485ad4494e29599629f351be16224aea6a496429d16a37b34f6cf57c9c4944f9acab939257e885a84498a74bac41f50949916cf16a424b54b9092d4b69f23e4faae5608727cba40c648ea730b04f9f4a725e8fb0cba2569f42d02fda489f27449956071aca7e57270c3528fa24ca54ec649789da388ba1c2e42f7)
(br 85
(k 6 10 0x8fb0d2a8087e96f1345cfc16a4cd1e3e378cb3353f2702c59a719284299c8725ca89325ab24ad87725ec6c310e5ab363e1254650193975113353ef7)
(k 9 16 0x27d2f232a30cd25d36458fd95cfc3f8c14f89fa58a09fd961fe1627c475099e9fe572709516b19608b142d9229492a1427e56b56789393701136142cf95c959af719249cfd0b1969fb2527e4266a7e8b10fec393cf52a30d1d23a19f19a5a8c30e4a57632f718619f0b30cfe51c9d4a23b3f24e28467bde5623aa12564dac67f25669944a85a8fb198a864a541c50b64ad52e3dc7e94b49eaa2573f19ef792a8448d2f42e969f94132e4ef566893cfd21121216afa58f549450b0e7e14227c95197b8a7264c393a9493a4a4fc14b25d873fa1a6af727f279e867986f59688fb0d257ea5458851ac5ea485273d4a58fd19ef79fc9542cd32ca444ca7c2d2f4de960e230d43254045294fa5a13197b827c5293ecb33cc3449433d0cf30ce242cc350c9432d3e27cfe1be16f514b42d3e1ec9f65832ebe7f61c064e464fd067c94e28cabc33d367e8a133452d42cf928cb272cf8cbdc5b99e1fd4214242ce2af378b128461c652e27cb12d816a5baf9fc609bc42512254719287d8ca7c16cfecf9bc9e5612ecb3342bcee41d2f5190746442e4aaf67d2c9590b41867a6e6e26e0233e32f719e589861865b94aa70f252cdc27ccf2de1252b2e3230c25d96a7808cf182679fc53adc50c4f963613fb2dea19a6f20c33d5e3fd2c9d8de41dbc9da968ca573792c9e422c4c328416b39679865bbd420c58b3cb71c49e66c945b889a0d239c844d25679867f226fd2de9620c3d5014fad40fe65928f695b3c3fb0e4e247252842c4fe38a0d9a27c258bac34bd8447c67987132d85793e7127a92bf44f9867f4189f30d2f6f18667899116cf24e5bb0c6793e2856f099e88b035b0cfe459949b0b76787f93cae4a80cde7e9d))))
(br 79
(br 144
(k 9 15 0xb72d48eb0426d623d4519f4895bb346684aac48cad59e3d495609cc5b8536324492a50a9586255824747d1424d8fa5351d3c9cd6a09b57a8450936b566c6c14ea55b83f935445164647f4b94b3ed460fb193d5a6a56187d94e808fb50a947a93669a55821a67d2365467e56da6f51ee46d3bab919a5a7e52c3eced3f69c056a1eab51eab766bfc30d2a26c9514e4fd2ad35a8f513f57a859aab0de294fe0e6359e46f5b93f295a632d0733cd34a869cfd07083d2d3f41b3ce21866096b2716a2258629ca5609fc7d8b529d8249d867124eb7246a59239ca7648e4e9fb4e0220e679c45b826d34aacd53724f4338c2444a949194a49d6e295867d8c8c1196678a360c9c57a360fb41b04545f6c33367e33c959517db0458b2e4e7f1826195e8d8cf3064e116b516ac130e7e712dc9d825df75b97a3e1f6c19389749cadbee7ed37aa7428caa25d4a24f2b41c49edf1905b7b8e61352f435a8c322c83ad63a0cb3ed5e5542c8c906284834592ea524e1164fd2e719587bc9c52c2e0e2947f94a3de475d14e7b88b25dfe408a352d3632b53e88b0f652a0e609bc85a0c50507270f241c5d2c5062bc8b3793f1867dd545d1f6b14b9c437add3a0ab9fc9444a0ea323e958cf92a0f0b1265192e9a98c51907579074588b37add9ab9)
(br 154
(k 9 14 0xf53ed094492a808fb424e29d067c6c4cc7c8dc95422751b7ab343992727ef711a8b558679ea8c9c44ba4f014e895a4e85b4c48a220de8b50c6c255194888b25d42147158090188bfc80a754ac30a3216d3478a37f9254053a1cc3f8e645bdcd308b369a622d1b1b07b7b8d38d8a52032393a754e12737c9493bed0921234e4a7dc6d5e0e29d2841f69d93a0446e969c8fb93a2449eab230cd2691f1524a13301698809847122546579173f55b144259e13acf9288109fb4d0246e233d19f254a87bbfc52c6c3dd1e0ba8b1ee36cf23e33e360f6cf49c4dc6e4acd50840a226924e8da56cd15b8d9093364a2741c4f6ab46ccd8fcfc8d91bac927848a166c8c4684a9a622584e22365d508af14ed31f69ecfc8f33503156296d24616191a753d93a2b591fe4ea9602b5232465ee224f53164e255fa217273f4e602ed04adc267aa126e53ab6234b58fb144dc7146c64618509b612f58d8fd11b1914a5a8da46c0434ca78dbd446d09368d3968b54251ac57f9090a78da12890b534e4e2367349e3ec511f69869a9e4e29c49d4ed38dbd44f5ee8f83d9972342e4f010a57b8a78dc653ac1046c646691b153f43ee468fcfd2e33491ab649c248fbf54608d176af0b11f27f614699b1525692a3efd5791f11a7e93a84cad3d11a4ec04174fd236124f495bf495a35822454140495b053a7323e7da8cb086f4999e27ab58f89ead6023349d2d4a5a56cf9291511a7ec2df6af938af1cc39ad45a839ad4bb3d12afd0e237a74304cf399155bd168d15b958910cfb0a568192b3636b9)
(k 9 16 0x14a5b5abdc6198a18a204459c54f155ab4c30d2a1231035969a556a3dc565120db5940abc9fa2d8a3dd27246889274fcf740b159aab0f749d4e1a62dc9d96212ac9272734d2a4e509197276293f18af727e102619be0e5299f2734e4a297093dc528a5a19263ec9e329d212389fa1f4b529efd2929ec246789305b499e62b4b5782da4cab038a34cd08146b3e2a8b13a12709469fa979f86f1ecab0b65749537a4c4252613a66d647d2823361293b0a5c3e91a8ea1247c46907454fa4aa4d5e24c7dc1c974e8b74444ed644a93a3ed1a93609ce4e204a518aab0a5304de4252e19b092da4deeb90fd13d8e93d88a2e7e24c812ac13a71ac8fa424cd49ae4618954987924d027f09d5c885a8495172508a1629094aa4d8273938a133c67ad4282938cb048c8b6abb193f6922345d1c4c13f63ab91129198252b15ef3723223ab97e8c32e4fd222474fd5ca2e7e0a7a5b04459fa5053912645d7632b90a4c8cc1848559ecc1a0b15eeff2ca27e7fd96965969e0c56094ad3ad82069b1929a9ec44314b940d04a699e52a2b4929218216eb94e94a3d56a66ce69a2e4c53345c8cd62d3622172b50b75ca745096ec53368385288ff294284b1a6d248f9ff4118b119682256e16acf8894b370c54595e470c5446ca4fd4f8a91167bec8a94a3f9726f0c58896e4454ad33e84ac54cd07192836902b5335423052a1c573270a72e51622c7f61adc505112067e255820daa50da1b59a8111639975421c439a851129e9f9123688b3362a8155b14454a53069e30c17d2ab59f8f5314958fb4eb31b)))
(br 74
(br 144
(k 8 12 0xc32bcff0d32d4c39f8459a6c352aac25caf378cf7d96a28c9713faca02d361ae44d9861a680b0dfe494c924ab524e959fe26cd39fb0d565246092b26d6261cdc2c5a6ff24e14b1f7b90b5791f23f2b69aaeba6d034dfeb16589b07f1cd36b1649274dc52c6c405ee8d92f4fda6ff618af1162952e57c2c25caf958529fec325e9fdb60ed35c9f4609622d4c30af34e0e2c5eb29398c126ca58e6c319eaf8d84fdeac31ee2d4a4ac52e9b0a4b0d4a47d6a25d62d37f8f51e442d25648ff61a9425d8669cfd572d24a6590b14e5ac0483c9592136579a72513f92c2483a7e7aad434e7e305eaaabed620fb85ae45787b49d6a58bd42c5362be1642d2b938b59fc959e19e7a9438393c4965ea1a6e67a0e8b159698cf93cac20ed35c9359294315951b4d357acfd869d)
(k 9 14 0x12d19f430f63fd62619fc304b1968c184a34fd0b967937618fd31556212b119eb52e45caac7f9361fd1fa18a52e5fac34bcfca593a4254b29647e7e2128d42e2ac5558cf304c512e60c2460bf40e2ab62cfc9a8a562d2e5242c284849f6b112645aaf113051b153f572af18625d6233cc35a88ab2d5e29c85b3cb10de2852ec34e8c312ec9314a398aaf5593f14e49b044bb3e6e30cab0c38f8c367a5c67817d1ab14994d3f47d96a8d55abd732714a2ad6a295622c4b56789ea0485aac53a16b16489342582182a714ec929484a82508ceab6289722c85a4cab5cbdc30d4a578c35a893b0c61ac53a51c9194a116c52c62b4f0b58acfd1f55848982c321248a82ab15eb15c84b983090b11c4c146c54629865c94a126b960bf652d30b1294fe2d4a569916116c10deb507f19da6b14d8b13247e9273f54245b041bdfa3fb0c92b4c4586750b154e23f493245a9628fb4c2951ec50fd5c91f3fd8a67558b10d32ad4ac52e45291a58b043051a4db3d5f1b))
(k 8 15 0x16ec10d37fa1646c51e16ab32d5e07b7fc64ae8f68ebd501608a74050b5b867cdc8d867d2e6e95bfcab61a949795e6783f95e67853beccf97a166d2022ddeb1d1925b9f5024acfb27ecf0cf9bc040bb6d1369a3ec65fe256ff4fd56b50a340a367f851a2442d02a16793f33d071424cbd41f6a167c6d5e4750b5b885a8556cd1f68392b41ebe12569a9451b0c808a57ab065e13760a0ef52aa8398230d4b1912faaa6f017f861bd46184f5bc947dc067e14795a6e4ad3784c6427e715a96f250b530cb7a58c304b9c686b52de7ef567a7420ed35293f2bcff16e52d1b3dd0b0c209f6140b4e5e30cb713b8ca0ed37fa94fa4fc69bfc95a0e6f182b713f4bcff6989785a944fcf71d68611b9ca6e698c82952f438596ecf4e93f42c14225efb4bd0ce285b3c8399e85add9ab9)))))))))
(br 122
(br 99
(br 100
(br 102
(k 8 13 0x296419f6b10953f9ec2b4953d859cac57946fb12e7c95eab93c2495892a833f2bcc24b499abcde2ac55c9c8d848ab2b495bf51622c51ac493aaca914210327a0abdf71515a57846abd1615e8b4244fe9a9abed463fd560df272a4fd59c6c479f211ef95886d3e47d1c48957846a84a09f2ad4591b0f9549626b22c9a9354c4aefb51849abc2245da59fc1fb4ba09bd661fb410712a62a59ac4f955c5c49d662c4ad0a9254deb3978174718aa2c8d0fa44a4d5f0b)
(br 88
(k 8 11 0x109454aea523eca78aa132746446cfb9391b5464a40c7dc9e1246d0940e3211e57c2c1ee4b0916620c5f60c66ba7d20e85a3645c54c6e624c48da074d8c87b12a973e6125544194e9fd04a4a536d0a10f69520d861747153d362a8d23624f5d8b92720693c6d0b94893c1c47c2e4a40d1b8c84792e6111e4abec4a91aa78a84bcbc599fc8f84ab44fd2a28c8d8b82ec944792ead2988f08f85a54a592e5492a508e28d6190b10b2ed2c49907272a460a0e45d0b7c9ccfb2d)
(k 9 15 0x850719694e8d0fd94860c5c44c2d01968d33f64aa5046c5d0b9688d45d0b9483da3e4aad133a7a7e2b48d7f856becff8c94f234fb30e362aca51f2ad12d7caa454a362e1f71514a568c354c6c528f95688a8711f65af954c5eb28715a0a561c5c9bc6c56becfe3ec46ce2c3548998c395a7e1b4ad7dc540fec31ee9e30e7f1b698fb15a8f858b32027fc6c1667fa084b3ed2d6191b171411eca3b0da614e5055ad32a5f65942ae5a56d064e2a4ad46c54968ad47c2e960f6d324f0b1663055b091a629c56a9a6f9383da9cab2b5f646c56ce95030d2b1546da68c88b11b69b0c458d323c8961a965a20261a95fa4241fa54bee7e93c5493a6f1929e15e7f1b27699a364ee32ff25a988fd21c2faae827cc5d5a1f63eca79d87f9ac8b15e54bee6629c54bee4f1520649df67fc6419ca99f853d25ff1b2364b6b67d896be4a507e27a242254e5fa5c5d1aa30a793a3214653a55a649c8accd174248ba128aa335d36885a0e80aa41be16b320e8b939858baa885d508956090b24aa980a965a304969830b11960b4c60a9a69a4ea723285892c2d0969abc1be4e85acc49e4a9c88f21e5aa93e8a710e51a8480aa452422e32a760846c8da968b8cd248bcd602a57e828c309ae6628e2e28d86a90fa2687c89645ccc369f30914627adb1738abc3f6323e62e849173e62aa746860c2423662a7263251a68ba1234d4e1a6952129760934232c17ea3625c6d84cdc4252e4587b5390b234d646d174250e41c4594f170e30951d455b2f)))
(br 88
(k 9 16 0xff25f0b0963d8e2d124e23c9f2932f85c24a188bd2ccd146619071546892b44a5a0e4e4bc9f2cc25d1ec38588dc0d0908f2e8e64f88f61c2e6ea122e15f2723612505592be164cd1746c14961a365b157faac40e3a20cfa4e8974551a4749d212424f64ba3441966284838a9827d498419f4b2a744bab44252e46d092be2a8da38c329ccb27c524cb4795e4fc2d4a20c52c5c41b0c25e569da428aa36a77fc6484a36549378583e51f2d09724ef94797b46c733fc245688f3e99a8595223d4f4251b4fd1b1511f190fe07346c548aa367b22e8488d8abe51e39a391522e0e64bca6122549723c4795e8d2969f9fe2b43050d6141c55f2456821065729e5218220e7f1508366c268f27025d4b968a5cb62ac31ed1e4544deb32d4f8731ed5f0b11525d1f192e91b1f283c943360f21046ca4e25058211a284fa66c9e9a3e64b090fa4b94d60c6415463508a30f6af3048c8af28d434d3e88f15e832859a13fb0ca4579619fd045187b57a8652e2f4d46c55020ff2111a4b55293c5c3f9521fca4c6caf46c5407f619972d479154b53e1ed5f0b11b2751e4f87b57c654a2531b0cb4e99a4b553211293f93f4692954c548aa5a8dc65fefb)
(br 82
(k 9 14 0x1fa9092b8e893cd51d4e616c111d80842c6d398590b15d3cc75fa8b12f85b0c23b013f50b37aac4391b97a4e42c952024acbe2a2350b4543ba4e932163facc4591ec3a584551a242cb5492f85ccc2a60ed113356d2b8e8a98a8954be16c34b92153c50a0290abc8b91b45d1da5a42ff55cb453d1a30d1d20294d3c85abc94a0245d964752953bfcf2103491fb37186971feab5188b30c3f62e61cdc8bb2c205faa71159291b22c795393580a8426b0132e6622ccb5389ac04a761a5e5e90c645663642e525363230c57c2cf9928568fb490ff3707f50c94a78e91524b1b0bfc966f0b438c31fe14e61d2dfb1b04dcc359928d14e531938c3344af94c2c60942204a19487e94261081d3cda50da6b3154a893c542931547666ff22a92a4e99c1d4656ccb09f0d6a3a48a77ec6c65895d754949430a9dfb190d61aeb66594b4cca49f32d92c1c25b494666622c9f0d68f6188dcc5290671126b1b6932d688fd1f32d0f996c9e4b0b24a1424b236564c6ba14ec1495f315978498fe32d274fc0c3463a1ac9311624c8b65cce5f071a26191d99bfe42d32368b8cb29e32ac88b32c539ecc39492d7c91b1ff1945c7b22ef942c8aa2e85d650e4d44558685cc48da17391a62862a8ba1606750c550bb3ca41ecc32a6360fec38b860bf460942d38a89b982fd18234cc150c545098268cb617594a88c8968ca46cfd278a93f3fe3611a5f23c9f8b9ac8d89f1028d3e62a8cccd4604ce6a9f5698c32d3a224cb96aa449d5e9f93b4cdfed313e2b52d3d9177c917619fe42fb)
(k 9 13 0x242d346412b3f5793f54bec28ccd5786f0958abfd5a12f2f3366a8d0a1968a14c4973063217465bfda60baa11823fd5ad39089dc649da36adb4d471d12145a162a48aa16ad11685a865a25f15243030a997c2da622aad03ec9e1249e2a2062ea30a93e837c5d354e8a197493cd55b217dbe412a8ca5c34d1d3e50a4aa9ca36087ca3ad311a4ad0326b1b699353e5f6a71fa85a32b34e94b4dcd33ec85acc7d92f59a0420efb69a16f91468d5085188725c4ba8e527509747485276321471d6989d4d5f68108728e5a42da625a9fc548bc85f6f91354392a4d47dbfd468d54b0c84a2a14315578ad95266c6c549fa69c55fe11b1ff214e99a45dfb5b2aa50a334d02559b1557866c55ff29408a7ab444b144cda662bfc34dff2124e2262e29f337fa8e3a45c3ee2b6752c3461684a2e22f418ab344ce3a504cd8a833653494d63602f89efda0a2b4b3362eff46890cdd0b146274ad9089bc2c56c259b27054cb6b20a7c9cf26f146afa584fa74ad908852cc9b8912365a710a09e471244dead66c5df2ab))))
(br 141
(br 100
(k 8 12 0x53a12d3095336167e858a5f15162a5958cd0da989315262aff0a322d9b0115e4d8a551986fd9faa43355e9792f7e885abc16c4c9026f7ed3c7ecbe9219aaf0cd85c7d2f9a9252542de7a48d9b0108b1867fa5bf67eb30fb538b13f462cf4cd5593d524c1046cf6028951893a16ab11a6694993a8d2a1f68725a7e88f66aaca6a922548f52a8d5216c6f216ab1868594d978853f67a2dd9b370a7a886b9798620315202a5468c1456174b0af2b94e314ab29cd229caf46bed1617c6f058adc809a6967f0de85abd6717169618d34ddfa3f4872dc3f43da369e22dfea70fd9f8feb3a5927464c530c9189529ca9a5a34a7a7e0f67fa5ab43fc92cfe963066efd518ad1234dcfe8fd35623fc35a3ea30898fa6c246579fa3e37acd9b03)
(br 88
(k 7 10 0x2969bc0c548b768c8ca58a59b828d6ed191a848c84ab0c818a99fa8cafa58a4a430312a4fa06c19b9211531740c49d3ed191ad44a95259848d03172a4b36683d9670b3fda2ab0c14aa4249e2e294cd5487b0be52a8c98a52a69fda2fb)
(br 82
(k 8 13 0x51a2e52ca3819a2c50f251b0c29cd126c9ba2d8a2bc9b13e8ca6e8b609664dc9788f9b99c9ca2a48632495012569640d0b9ba2d86a104dd033d2034b8b89528d21618c55351d42cff68aac405033ca4240c52e2f012b6449372151890a2c4da7c5b919539374f5214dc0d8249d0b0a949e3a81a166b25e52ca949e3a1fe06a368ad45183fa6ca32bc4665e3f6b29f6082928d8aa2ca927c51b458a11734546304d14a935909fd86fb04b4ff2b619594bc539f610261254a7608c1284950ea3f902a361cd5214f8b527e8727ea32540fa4492ac37fc855212a9f13e11d9fadcd626c9f9092aff688a711d27d4ec109f608a76889f90ad427e42b71365382ed5d479089f23c7f4ab0e06d3)
(k 9 13 0x19aa10a760b4c62aac195a62a5f62763256d3f2cd42c30a96299a2cc628ff669ec59c2d0234c688a35a9a66919b0b5b8a915259a747d9a69510e4a9462ce322549d6985acfdf68161ca4304c52e92134462a6e815a8a32422425d28d02b50a72d502c1698a30c12e860a0546b5053a064234546d35b8a30ba51cdc1fc8f2e9469bad43054654850974539e460a8d02d36187fb4431502274699feb568cf4454892062e68a8c30cb57fc85571d2061233fd5651c75a21233ee6aaf66866a043fe9645d461ff3566b44518a31cc8b05f5594f3d05f55b366a9f62868cf44a48968a8c146d12fb356e40ca9103539e4a31f62a5a695052cff68aacb53c91740c4096ed151c742850e4a87b22e81a254654cd5868d01fd52c37d8c30d6b71035a9eda61523fd865bb4e6234428d1b1718a5bc0e4613da7916ab2d566484a30af1bcb759d2c22c796188b609473727e599494dc90c0582b522e9087fcc5a259aac549a2152d17f93f0a762d3e07230adbfe421015a96f3d486064fc3db14b768853c0c2027f53946d160b4e3a1822556630c3f546c19b84ab0451b14cd91a8428d8628d8a48d9aab2b69f89f3458a2a586fb14e6895228d422a4a76287ea5427e06285faa760b4e6a99))))
(br 127
(br 129
(k 8 14 0x2531718660c8466829e42589429b60846a9ca327d8a234835b87f1626765c8c484a35b853a8d8a28c8123aa5608cb4dca7484a5a6ea3618cb1f44750254a9c4e92b4dd1a4ad2ec358c644f4cd1168da08418b753997418e8a92ae9f88aa2e96b719a51b144d8a54556e678cf4bd0e522c4a52a44a66e13acb22c83a58c1a0ade4223429d027926e19f299da8d210c1a0ac632b5061ca452987194769647cb72528ead67a14ac1196b713e4f53252ad4c390b4c98852d1665c5e521ec45a349d8a730ea2205820b641ced3745a8c15b29ba8a71f6a2296bab18c861a869715a8b2a445a9c5051a952760c261d25319f9825b51914994bf48345a8ca095ab127e4588b5bb362ac9)
(k 9 13 0x22e909219b952475154855647517484fb6092b27a66c5c52953215a85593d61c5d9252c8ecdca590654a6ec31295062e4a5418a9371525b99f4b8ead4129a5b0e2ec90a98abee7e8b1822828ecce5647c2acc12d41c656b199c75a218216a4f25a95619629b19a0993bcb586a912b1dcfe29632132c354d2e42152c32d454bec30d53150992428b345824b4a92c58619f210f634536b15ac767e970c348c94ad49c8c3a4a62c9252fb8a84d942c32d63a0ab619831d187199a826d869716252d86a1054ccd86ab2829484dccc54d2e3ab518660bee421926291566aac669312a4c58a95190bec2d88a85d9691a7eb25062468d186ab1297e9298a8a8aa49596b24d6294c145460c85f74b8ba8c16a5b98729272a4a023ee62c98a81ae96a38e8989471d4644cd8a4751961aa66a47c525569e854b0cc12d65f1d688c10d15b98729182116b52dc4eb0c5a88b56d060e99115344a95a93d4b58630e6aa51566585b9562dd26d115d9ba2e965044fad4c314a608992956e27d6ad1ad8a926ea513e45ad44dd16c199c7642d3))
(br 148
(br 129
(k 8 12 0x2dca516e9b8c32cc68a9696b505194966ace829b88bace96c90a59ba0ed318a5b90b61861ac63229458845a4b4b8bc55075a93749d0769a3c146c508326d1ab79185bd0495c8c5b841ade874b5a88d3f4518b11ed665bb343d8b52dd1a618b726c4959a5a9fd62810be0feb116622d6ecd9587eacc66adc598d6a3a595d922dc2554a54b0c081479e49521d865bad5a73f15116b4320f574d858b0c4bad49515146a7aa79589bac459b36171f21628c5696acd2174b6485196665c9ca5a5665ade4616a619e4a30a730d1a5695128cfa5a8814eac632cf)
(br 105
(k 7 12 0xa592f090ab5a9871521214aad11652ad4b712ac383c8430e2a2629512b2b8589512f6496e5a98630df73f0995796e294b75a92d3ed872183aa45a897a95865b847ad437895484a352b0c90ade0e2dcb584b444552152865aa453d5657c2c46c24a78a152c558a41c85a2b4f4fd8621ca30cb96a162862aa52756ef9)
(k 9 16 0x54b2c549a27c8c98ba9c344f958a42b70ee1f2958baac45d4e1a27c858a0e2f4b19b0b5b87dc859652c52ad4a596252e16c9599fc25656688c3335f210b6487ea9586950f955b351e18665c5d213e4908c57cbee5e46490ad59e26ec322a2dd9a20e0eb52822ce1216e0d6fd61d2e2ec91155abee7e8b21648d0b2132b67884cac84be52197885be54741c18665c1c65bee427ccbc2c5f2425192173795b3e6619667c8467be45ab442ae3e344cb3265eb39383ed09679a2b114a6490967ad46890742592b31f6648a52547dc1e7212b0912a468e23ed53075ab0e7e970314c37dcfd212467dbe62a49c64cfc11acf91866ac4b31625ab3e4ed10c32de7e6792d2ccfb3165ef92465a9f697850cdd232d59f218493f20c68986970a99fa422dda2b5166c918a93c8c61a427c8c3315a2fb8393f054ad67f5b16614a59b25fa285f34b0f947aac7c85f23c7f528c91f2c59388a9fac91a27c952c507f5283faa56ac39fbee2ea32128a99e3ee0e42d072669fac44ae163260ecd548a5334216815a9090cd9ac2d42cf12f4d52b8492b8394b33616c959822a81559e48aa8c4fd15458a54547e94b85acc4f5153f58a46a04f2518fb41c3eaa562c914a408a52cc4f64ea5a04f211aa54a852c9c919234a9533358b2c4c8b15a8b31166f22a495674b64892a8556234b191b362e10b45d02cd10b52c9d508ab2c59a45d972d0ab28d8a1175593281136b166c8c42515409074bd17658a562bedf241c67c2467a8445d9aab132588b74ae0eb510745d32254a95894a2870767bee42af)))
(br 155
(k 9 16 0x24e314c34fd5227d3f0ab2d4f234d2d3f49d9572751c75a226693a7d3f04d9a6c1316661ac60a8cab93c75f20d361cd450956f91a6618a134d822669f22c4f9572713ed35ac7643011f21a2325f28b9988f27cfd4ac5b91260897cb54ad11865bbe5a634469be4cf4ac6096a0e6d125af95884ea5d9a9f93c2c9a8c3324b118664962c10b53053261963214a825cc1938939a69748cc12de434124e518fb2ad2b4bac461866c9d8a2848160cd53e30cc10a3679234b9232167d95727a6ac5a21925ba2c5ba8c5bb4c2dd4255861cd5f6305a7210c5998add75a723051b255a27c7da8d8228ccf14d7da169f5890b5b89f55c9df30918630d925a8c17d852b2cb78cb2799a9f19b3f998fd08164d6c9a8c17e8a990bec2956a6489f458d11f24f23c9f55ccc0fec39aa3a3f592242fb15264bf54a1fa9f97c7d9924f1fd824fc4b5924f23c485f67f7cd2d47170c1618b530c5199ab714b61cd51a1a25092169adc1972734e46b52425193a4867a7eb044b850b358a618a160cd532234c332c9ac7c4969616a69c7c698795ac96b30b297191825a8c116a1a6a7609969d4f987215289b146c52dccb0a3628a5242b72429ea7d8223e90a6c90cac4ac2d86a10a5ade4a1824ea7e42d37c83f99a10b92a3d86a10c148e12294c190ad42754a60c656210e4a99a6f0989b6127f0f9538c3528b13e8b1468c17e8b7669944a88da5889304f951925588b766a059303)
(br 85
(k 9 15 0x235a6f91a6d1848d38ac8c4f91d6890b4745789e4f917157cccc85866c2c2059a59c266a474af0b14759666a7e420796489e9e58a5999a6f2126299a3249eb15a68f09526acd19b493893292abc2830b4249966a7df3270d319b333f5a2909150c54f89f80ccc64880b3683277cc7c16a13ccd45a3c449f2669469f112528c9282c57cc7e6612a255f2c911e3153ea3938a511540b14c918af909f0e2f962a8c3f682951327c94b2122a23c90a54999c5f2cd57c5c3e62a2663e5a68c819afb99be62b4f858af0f9848f98ad3e4619b353452115e908af27e7a282af27d9a0813cb14525f6a0b362a2bc952c4cd85be64e504808d3325fb3526b2112780866d062af98f814a7ca2a5aa8d1e2467c93d3e3e47caa5158fccc3793e23c3e58a9f51c9c2c62a42d4a24299a4f3d505f2af8bd84058c55f33316668d1e16484d11a64555e5050919b0b27be49a9093469a8a85199ac57ca7cb3938314cd4f9673548419a93c043c95f15a0861a7cb396be63e13d64c5464be48b11627b1d4d43458a5bd0447b251227aa5a668f52823e7b271925058b337ca8c648fda08c9a691d528fb1632d32448912468c523516142cd11e66b15022352b418a94b0cda6a7b33071669972d0796289923d9b417cabe2f6f)
(k 9 15 0x4f4ad335f6f90a9344f99792a58c2c49cfb12a50b4df214b7cb2449df2fb14a1b47d7cb4e1629a40e82b51f2c91f2fb0a568a062ddf2d383c945a9f658899ac60619a65ccd271865bb4df315067cb65e2343d94d4ed4749d9e4bac607191864594b858b111665a963232c9920e65ac4a55a93f3e420d5f0b1f293b2c465254b54a25aaf16aa38389ec25257cd2d924b4af11561cfc3e47cabc7ca8d9265c9df71724245e5a5a8d11a254c85a624b3f42d1945c5a89b32e4648d197dc844852591867a3e33035890927e2cc951fa81a58c12ce4f1716a47d25698814692558c0c405175a98634ca72cd3224f0742d0358b4682304c348cd3033df72f9987da9643190c37dc5c6684bb04cf99866bee4e4bda70b0a723499918c130da7039a88d212cd31428d8a5992558b4490a4a10692c9e1629d232472149612187218bbec928b7496162dcc340e42d37c8b322e8d1665b986f9166b118630e3e8491d2828ec8430d3645be60e27cb33e61697216207254b481c8562080a8d4a58b4483c842c4cf6885bc1e42486074b8e858b442de0f212166291a52d3f5ba4f171861fd0b4c9623053f5b91b03a0ad45990b678b1296422cc58946c18b84f89f52962c10b18ea6acf81c6424d3b90860a322c4c383c84908d1234814484f8feb160c5e82425250c133c61d060f210c130e5a334c390c5df2fb06298660c2e6a41c52c2c85a0f1d6892546441c53b067b1d8188590b5bc948383ccf6071d7cb4ede9d)))))))
(br 126
(br 125
(br 99
(k 9 15 0x993242e63242e62bd0de42cfe49435c653ea5088a7e6e13e52d662e27c8aab48aaa44f8f6a5a784d57252c5c4f95a549014c54b1b172344c554854c6d1115664c555a52d667e87112a793e4d44d4ca95b0c98af44066aa694f94a962a11a4c9b4a0a2494b044f8809fd86a58b868a7e162529ac9c5064f0b26a5597a404a7ca54b15446ce202688bd60c9c5be7f111565786560c54a3a6e27ca5a785b1e4458f661994ab9fc6c96843a24c1a08a4a02893453e194d161c5c3453e224c14c93745c3c95e60c9d4b0baca54888c929aa3a944fa96294c96095f1525227d599a993099384694b4719252d3c27e4e27e6f35186468892944697e8e2b8d73f8d8a7994ad142891864fb041868f27cd6a58ba8c4954a45c2b4898dd1c859114692d14b3961dbd1e57888a64c92f488899202a53249aa5abdb29a4608af22d7a225920bf5b55d043262a2b4895e8a114655a2432512ad156d1a0a3498895284ee1f452a84b9b096512b114d5a2c39fc4c4a9421414acfe22262a13451a3448d13f8d9ed0b12e44d1746d259f91b42e6341263114c8ab1724a93544abd7a2b4569ec80846abcab5095b151154055e4d55a8964895a2a98a3498a024063629f1b889ec29b2757c2d4acd)
(br 94
(k 8 12 0x95a2ea71728da7c2e4569a252c6d3e8b1254dd3ed32322e62a9722e8c8d39b893cd434e6b17424678a7314a5a6c657213369a7c39a9c4c67e9aa6c3d8e6af09f29d0a29480b3d528b8dcbc84a2e2128b915b3c9c8a897b7cfd56263274251720315267115c8304974fc9c6092f091a71727e4bc466e1a69f22c98a824c66b2f1563043cb3ce627da626c978a0d269e73578ab29caf0cacf0f31545d6636950939f89bb3d2713a4a972275133f4b9270f61ecae224836785c96d273f57c4c4b89ba2d3f46d3624e22e368f0ae4b8d120268975173f558584e3251259f9275592f45c4d88d224f645cfe370124a9a93588ae55ecd)
(k 9 14 0x4a457c2c4fe53150af608cd558ab29c7f61898d354f52c6c57a7e0afa7b36371109ba36c1a09370c5255831b1154bae54a4dc4fe369588852956254a18db0c21c9728d4a4451525f1b46ae66a9f05ca54cd93a224dc4e95f27898a7c9c08d99d3d728b0cd93abe2a3244694a4dd2f4fae4c309f9ba5ecf8d852c6c5c91b61a544455e2be36cd9593108d5c8a161cd461d0424d5e67b243155608db0cd57250592324c394c5408b9aa341948d45a9572157296286733c329fd8629292ca541405931b18646c27eb2ab629552268d5c9411728d66c467ea90cd25ec56488d558b94f87f34d863340cd579a68d9aae4274cd27eab2b66ac9057aad922ac9f88b15123144091ab910b4091acd1115ca7c27d725085cc6c7f34d2a12b1b548549026551b0c5795a4fd5631466abc62aad0228ccd54b262a27ca3088a8d3ec525227a9f8891129e9eca5329560855972a31468f27a66abc649825c8a3254cd57a3417267305a617301305462029357cbc254cd57c2c6985f0c635a3d4618a8114f8da54fec303fc6d8620480a758a2049d6093f28d729f52c5c4fd568d91b608c11379fc4c60c5c3d98a60c6d3222693aad1b12a6684b99f130cd5593f1b46ae66a46ca90c133e6e27e36ad12a0cd518cd45cfd8aab26633c9f8d8cf0974ab0c4aa7c8999a8d9fae622d1)))
(br 105
(br 74
(k 8 14 0xc39a897a16c713facc0d4a29f0b4bcff5ec5430e6a3fc7fb1d3f40c28583354c861b1c618a730eb3035297b1b0939789f2944fd2c3ecbe360a709e9ce6a9f84b049c8a5d3e52a526e4f5562be52f98b8a13044c6e2bd14f60942285724be633529e97a972929e55a52f98acac2645593e506b2bd8d8a0af49f8b98a88d60cd62f0110b30c2b58e7b4c87b28e8ba5ea0c557a25e8d92f2074f85cc48598625e57c2c8bb0e52a15280bb372753e57885a854a4243466f0b2b31755b148b88f5291755b0c3893a1a29f9b91755af5f325081608b9558c11a5312e4aa8b950a05869484a662c326294b05322052b19618522508cb1972960c5c988c3a6a52acc0d4a4e53126af70f626e5e0c2ab46d3e2e48aaad1b61d657b1f)
(br 123
(k 7 14 0xa51012b66ac113752b148ea2280812daca6aad85a649a95aa592829549a5cbe3209f60c24096a74941726d5c4df4f52c6656c710b4c8c12b4b913f2655ac588b44628c595829616c3216c592be45ca0252468c4427d3f30d57018f85ca5cc1256c526e5ca9632474a50e268be64abd)
(br 81
(k 7 12 0x13a892b42e42964b3f2f8fe295fe2969d46cab4f8c1203150838c8a5a5f195ca95031709ac5456c94324174d6a5a58a5a9693199796b26eab0a535d2e2e20292a2e20492b24a5a4a6b4b2028c8c92964b158db1c12f3f8e8c3236c12368ba3e9d2b66a9288d2645cc450a1174fc5d8d8c18ea643062e9f89f264ab8fc458ad122a2ad4b3462ef9)
(k 9 16 0x4f98ea10fac1236639a260917116948a563929305032b132d111695be58aa71256385293ea12058aaf12b8c931449a246495a3244d044dd3f3162af44658e29da2294932bc975eae440986225154682333940b0d4a11aa51723fc45ae54ac381862a048da645b853956b99aa35a24ac5396e55c5df226ac1037be53264b143e58a608629133118ac163a9423292b258ead08153898a4a1b4818cb1d4ab911211731628ff46c9711e4bb1d5a24a8c95a52a3c932668491968a5d72bd979ac4a62a84893172389659bd2462b463a0d19bc76020c55e8c72f49f52c6c2e93e27ce21f2850de49b1463972a5a7a6e172629a2937fc7409f56a345c9fea58191b3fcb95ec56620d15b97a4a51d52d3c9b97a52a7c988bd9d868d966eff8c8ad0932de7f1d0989a2b736a6463b244c53a11eb75688f4fd561dd3ebd1722acb9458b95e83fa848ea17316393ea51a22854a2849d5b84793f3713f1755be64a26f111126088d8a817c7f45b0c88ab29f52c5c2b4b9468c530532494569728d02dc6cff5b9829f1fe4a64a46d4e25c8b5cb0d4b0313212eb988b4488a2a13aacc962ef99e8c117214ec514e52ae5020ad52b053f170a58e8c50c52b63aa59888114fa48539272b12635d2ebaa58c898a964ac708ba64af18e9ba958af918a4c4294ff4f9374b9855a14b19494499094bcc572bd09d46d866291d2655a5c842aaa92a7d7ad1979e488a6a40c55b1e2a26b1b4e8f9344b9428d13e58a14f5cc0cc73e54a2071b22a2acb99ac5e02264c922e45d8a2849d5b956f92168193e25eb96385598ea17ca964a18b1118ec914f8181ad72c7978c14fa963287))))
(br 100
(br 128
(k 8 12 0x28cf732a945591f44ec244e6e26432a2cab14a9b8dcfc1ef1f4fd5629492a833f8dacc2ce369f8b32e90926a9f94144abc8d8894267e8b8989b966425573f222898ab8fcd5ee08b8dc552566af422d4a1533f49c459474b4e89fa2c2251ea30f25199aaf5588b1665592f53c8945a8e6e504a0866d06924be9f1529f2514a8a915408a559cf637170b32964a46c46cdd0e47ca5c6c274c5ac94b375184dc953766c0c29632042cfe83650f25199b5514614244d059b15938a59694142ca0c5c336833f9291722ea33dc49d5e5067e7b89fd0513139a8cd4549a8a0a262a6f0a58ba36505358ad3c29ea5a4c665ec7)
(br 140
(k 7 10 0x7fa2c595171b15e45c4c4898af71ee939022447d2963647d56b3212578a98d8972be26314a514aa928297acdef2b1821f47bacd0a2b64a11a95954698a92f26f4f12b7b845b065ea749429e5e899ee28692c352b1c28d8a28caf18e8559982296a331c57860d2d8e8d08f5198ec329a176523058f2f52c5c15253a35fe3fd9e2969c862a9e769bbfc2754e2744cd068d45b3d4703)
(k 9 15 0x141445152ac538cda0c6c8a8b3428b352c5cb088514ab39b88529556f922a4251b7b852a2aaf10910a8ad258e8d84597c2b9fe6eb32128a8f685aad9a3e52f0f99ea8cf722e55966cd8f895a1496a944294a66cd446e57151f2518823e61226a8ab1c95a12b366d549a94a1095063685236a55988526ea57ccf626a11fe31d1b9784a52fa48b33e67aa5424f22531b425ee4a43e67aaaa835b22e1ee2b4911746e6a11655d3f9ed953588cdd9a0977caac586b252cb4659ee2accb3de6b3725eac9f288d563e52431d4e45cd49aa2af908b31e5a24f619ac5c444c10b3a8a85559ac243e6ca49eaa2c21bcaf7cc9d1b112b0cfe6a8ad0626ad17a2bca38b92946d372a6061467baac7b947377c85594f1b45509117425377ccf48d95f2f212f79588b14a8aaa4558505573f458a0aad1b57af44fd2b49d5629c8b116a39bbe626c511b216c7a4a1219a528669fd669784899a8495c3d9fe7f4b9489da5e85b1c4250e42547377c884b1cbd08198ecd50a9440c2ba8e6e13f819474b9491f4fd3726e28e974f8d85194f10a3fcad9aa110b50ab58eb321642e528d866c6d7a2b606cfa88bd0a92f522186c750a944a67e44d1b3d98633422c7fa7d2e16b3226859132929ac6c48c2d66216cd5e8a92f49d2b606cf0b7a58a5a758a28c45af46395652ce6ad3886395f13212a350be6c244c5e8cd508a9156bd56c5445d371531b488a94084c8fa6b1e4a30c72ae92cd56885974a305d548859a9352162b95e5d40b3542b307d548af15ec54085d22ea310e899f5422747d48be68325)))
(br 140
(br 94
(k 8 12 0xa726267ae5370ff95c6c14e9f33e367fa2c9b94e27c4b33c1a33bb29334c63ab941c0c629829894ac717229c68ae64e27c68d966e1732b4ddfe972366394931dfe1725388b68d55153c84de975d172638ea2e6aa52d2414eff212b9a58813058f2b4bcbc7f8cf454832ad5e0ad45c5460a0c4c5feab638d109d538ff459a26b1654568284a24618cfb28c35062a5d4bc4c67982274a6ae4ff0ca1664dcdcff689d45c94ea54b82258b4d23eb31255351d95a9556f7)
(k 9 14 0x18655b145698a18aa35b84baa586750cf5498e6890249d0328cf733e4a3fcb733c68aac408c354a2e818b31fec333da29d3a8598a97fb0c2a27bacd02b91562cd02c7428a12ac40942892061feab639a33113e40b058b1d0d13a83ab45562e45ca5c45d7263aad0a45c1829f51c0c68aad8b110af8984ba1c8da8da247489c458e2e4872228ea8e06304f745c1494ddfe2b4834fb0547031ee6199ea915627d825bb44ea2ac63ae42e60651d8e20cb968cc46191d2b58e31cd15ca5d0a1fe33c1174b5b986ff94c0c21d8621d2f44e82c78aa34578a35ca36558538b9172978ea7c578c32a6372f15f1316629aab628a8a9a9f08b4b88b49556a95c982f79592f0949fe6b30420440a9a9f5c98283a591d152c511ec355a8c4599647556af8b937045a3597292369b8b7ae63a94894c5c32d825b9728b12ea725698b0dfe791162e52e14e8325cf6116b72e43297240b051a31440b04458b63049b9fe8b4192f114f89d2668b25245d1f7f9e4949fe9761cf40fb37205824058613eb9172c34b82a602409827d13e67a2d06a3818ff06b46c5c12653ca69e24c6b4f893126b932c4766294a9dfe7927630d4f3fc35c5e96a314745c57a9d1a618a1a9717165a5bfe3b131021f582304a712b53b0d2e5743c9832b12653acc53b0c0c28ba4b495752653a2d432f28e9b85391650d2e5e29c408c28b08ecdc9337849696a7c74b6a11feab95bdd8ea5))
(br 85
(br 155
(k 9 14 0x89a2f410bd31def1d0f71ee8b5e9a22133395851a36a58ba3c8d9ee314a58bc7c4451d5c97a66852c5d46474476672b1a247696bd4b88ecac8eaf5eeff0956389abdd7a6288ea22c711ba08cd28e3a18b3388b440a2cd8d94612a1b59b0b638897bcd6622b44455abd4ac568e2d121684a2295132459ee6887b95a531c45c95a6b84cd52e264d119b0923b4b17a88891142cd9abdd669f22224b1b5e94d4a488d94d20ea40acc56895284ad66b1c254812a512c509566893899eebda08594f745ae42cab92b495459eebd31d1a4046382fa4d171318ea30a19593656b349298a599015e98ef78e862d04a09febd0998d9593362e26cad4f4cd3de133519aa0a6280c742557a255724cd090be991ee8b62c453e29ab2af43363659627412ca18e894691f4fcd46299a314cdb2851b144ba54594ea3cb353e2cb1328c4b98e5ca549aacacd46c444b9265644bd94c5898598da2ca5f49a668b0ea97668a151c75a33f1ee8ba2624abd0b74454608345c45eec522627b258b97e7e21268af4a3296445339fa2c42d1d4458af747862c9d2519a629a252c568c768d664b0b24b1712a31ccd568cd255a262c453e19a68a5c45cd127d8aa317a21c9f62bde3ef9)
(br 150
(k 9 14 0x22684cd452a227fcac2955f170955791f7bbe41525994b358083dcdef91528d0f745a95422628d26259a651116f93a168ba3e88be44588f20247d3f52552775190b405114ba952ac30a58ba3a7b85067ead11d9f94aa18989f4fca3bfc4ca2295186a59889393f89cd44fe8288a5461a96022b4a511749d5af992b1c5689f1c64a24a712b4203358493f42d16898984fccb010e3257b91b424f714948c7c88a831309799a122269731d8622688bfd17312832522646d1347e9222c89c267f014aaf4226898e889a25325287fd2d133dd7a1fe7ba26bd0ff7bc751129a44cf78e91388a965644454c754d0c72554288a962e23a88a7c4ca2252a5424aa5226999c9112949993b1ca591131c8b8988b7baf48891d227114488ec054aa99fb144764e31e2e8991b12f2745d1e5653d45d3e1f3271471d4451712eb7862a8c4ca2246b1c972fc4e7e2f48d27a7307b8e9f2a3044c4e6a2f4f94aa5e3ed1)
(k 9 16 0x426c22cd2f27226f72124962e42656c71464ba3622b0146c688f962a8e2e1f24c4f968a8c84a5e4e18a42e4a80af5ee8f2561ee4d6128a9358d83451baca54cd3de23310817ca2b2519a3b8c7449a301938c722b01063a05f3258ba7c31c8ab354231c8bb3446d27495ee0ca8166af6024ac89a569718e4f62f15256f94a88912763a2f1522695be58aaf0f7445159385e9a2225535b1666897cada662cc8954a5636334f722295958256689749fa599b1b92831ee6b0859c75a3270d1226b65654bb0c5c4a8a96297a2a5276884da1cb366c6e022244c9022e9125f142628bd24ec54495b24d5a12f5b68df414268a3468a04bd4e8812f5676118a56895344b32e8c710145af4d11a2a944c6e273f0d18ea2a0894aaa63618ec50c58dcf48da544bb341531d62bde5625462aa44d462c75128a8499528998b1c2a636152896393f4bb4626ff)))
(k 9 15 0xd11865796668a7431e26ad15e59863c0552186a92cda21f2cf568ad09d89b449ac057a6517a186a92ccc726a2ea267baf60230498c2d11424639095ec4d5a75109609a2638d1678c72cc31e16898ff88aa5864c5094451f18e17459bdc859ee8b8498668c4d7a9515a2167fa544dd5abd32c11d7b9957b0199889a229513a42c97c4d8f0161a9428d5230d8e30e521d41a2c161cd44258295468608c10deb3a5c6c60bfc9c91393837ace964bb1d3230d2516e61ca445c97a970b92b1df23dd1319661c5d2916630cb3938c32ce971b07bc753e1868b8bbfc7ba2644e4e32c8b0feb311ec3a5897c2d134bb1d4a3045c8953dd821a284acc59b346692ab940cd48d8813c8c57b842a045d3159b1d1ee2b596608f763845974f762be451925316523448144c599a2a38e90309fc96063fd2cb2c4ca37cadc929133dccd9a88911653be58a3443fbe47ca8d6e1164d5a2a30a39aa549387322cc725612254c794895c25f222cc7136f9146d18eb15821bc519173512e0df1b42c989eef911b98cd50ad1085a1485a54dec759a645993944d1b6390319645c5c8bb1d1a0cd45c6c31c8b9ca7b171258d88b12ac72a2cd8bcd53e1f481a2c9cc5c8b8cd818ad24b2b63ca45988b27d8222d7224cb324a98a268b63cd61622c3c9ee66a7c22d7246d9a2e5eeb3182405168d95d1664ad274b3c93f262ad8989309337b2ca796caea2dee0de8b0deb366b1e3a27b033dc8ba267b916c513645b0485a2e42e5e7b93511653cc626c77ca966ea1))))))
(br 138
(br 94
(br 92
(k 9 15 0x47c22e3657b1457adc579139f892abd0b2171ba794c46d0a88a022be3e2bc8b89a248da3e4b91b42d1345ab44f8c7538539ed5e11a6b4ac848a7469ed2e2031b152970952c62e95abd572310b5788b4b89706f48a829aabc52e6a8b13e558851f46910a814b83ea5d5f212791b40cc72264d65e8b1034cd1345a0cab097bfd163fd2f84a5cd652d2f16192a4531484186972be434d0b327e3641d0ba5a2610b4295a972be4225c49a7e07413c8a724c4ad26af0c78494b4ed0b57a0c8d95eab18684a5d631911e4fa1223c9f3c833aaca727e3618646a3c9f14e4fa0d8e49c90a5623666939e433ece66c2449a6a48c49c9c80ac33546833b35533f4b8cf41c9abfc27ce24a8ff9099b3328e53e568b88d9ac6c7f8d62352a66b1c288c513ea9a08f22b49f46cfd164cc11f4d1c56288cac5859b3503ca4e669587990c1c335219591e4ac8938866962909c50629c2c521a6a828148c8999b353d8712b49f162908b10e2cdb0cad272712724e8323479a1a6a24c24c7393a4a8f2b68317038ccca61c45733d160f27131488a6a91a34f61c4cf41819d9a49cc53cd352108d6685b588c53c9c5273f57bec3fd3f1fea52ad163ec9ed04548fb194b8930c7479261442065f1945a944592647aa4a0a2280a42ab0f64048f9ff1146a824ccfb465419093342485d065e97359114c4378379337fa2d6ea514148445e7b1149abc3fe625049fa568fc467a90aac2b6822b66247e22159b0925112b2ad90a5cf226242ec2971164bab442cff98a3e95a02ab2024be423ed07a09014792156abd2a47c2fcac57a547f8be4ac7b20e8c8a7e2e567157a4c95a122565f61856cfcff7da5d62d3)
(br 99
(k 9 15 0x56a0216242e62951123e92a5286b54c044aa26ad96a5c33496c94e22225886f22ce32d4a895628628851c66280a549f9ff13448b110b4b52a58cc4459232544d5aab25620e0e20e833e8a91534f809015542ace2858af54c4c54b35121572b0af41c1c25a89559c415e8955c2d2a1c50b2168b08925496a448b38a16ab5688b14e459062828955a558a1623889f608c198a544452ac526223d6289ab51afb071988719287d202892b64227c4192b0ff07499f44c5494953e4bab56214a9886110230b0cfbac9212c4839f698dc42c52f838b17dd64535513115efb448fb568ad2be0f41202564e22627da7ca5608fb213254c5632d03ed250995909838c12c47198a352ad3047b3447c1e0229c1754e34d56528a566c051224c8b07d9167134d12ab0c10fe8b44a56a74a93114e4b9172108d45c4c4b9561cd4e2247145a555ac924a8094e1a7254044251aa73584f8fb539c445ab49386995f273fdf68909f418ff3052e2bc9f3fda67d90820df6ff2128da3c5588d41abc2176fa3837d04fb2355e3ec8d7fa5e8b898a711ead04f91efb06d2153e47ced0615e47cec5f469f56319)
(br 127
(k 8 12 0x4aa02297015a8ad25501648aa9532111b357d91312a52e02b512a8989b80b244d84aa6cd2254ad469490d7014fbee7e8b13612a9b319432967dcd480907194f880b2490bec2b5524852f26b138cd2d161f63ecc998a243f91a3ed314da544d956459217dab435916234a97d95611a954dc067e970fba484d91256aad6e3ecab628ab2d44a99a45bee6a27a89a2c22d4e89cd6331b02067a52d3b90962a72629e88b90962838cc0c8c838a4e622b71120498a9227d06799e8719789d9f67d0359889f9e8c327699a7df68909724d564d931465160e29f7dab64213e7d0ab2f89f1f69326ce2ad5888913e7d1526b809615250126b3120e2d6025c6626116780884d953598a3430c9f808c3409633d0c12c6922669f80933908ad27cb198bed2ad3)
(br 141
(k 9 14 0x29d2f12b5793e52d4e791494795e53ac445c4c4f9035384fd36cd80c8c53a262833522685d252a1c44a9234dac442d2b4192913136cd14e4f8578fe8959c9c4dade0229c40d4e29d82506033d4bd1313e47936b18cad444d5a2248f15a448cd44ce28b5792b40c978cfa5a2d4e05744a9c9127aa4a4e85a556640495a032f0b522ee6918de9506f4aa4a2de02cd4db24538254c5a4d3d174f8b13344fa574f4fd3649c62cfc9b57827e934f1354fc5c578794fcfd16fb12a8f8ad162712568ba6a954f8c51011c67e9b22e18b2b18b17a78c54067e8f2564fd36953384489a3899a42d2b4f12a80a262249526a711123892ac57dcfd1623c49562669c422e26891129557aac1c531479194c525262714f81ccfa44a7c9283e96d6e8f14a405564fd366b9e87197838a7c1f64a40c92cfce29b5883fa7e9b0de4fd2b47aac84a3e16ab192a6216df61bd23566029f20252abd2ad3)
(k 9 15 0x2232b44d0725f0b09b9f91701095d2d5e44d4b40d0615b0b4bcb144d2f1914e8983fc1d2b4a8832564d92b5f52e4a1172f2c632116978084d92b25464b5896cfd33ad9362a697012d816e967d296cd38ad49e8b5588cd4fd164ad3341c95c9c56a033f4b8334b193cac9295a29acd808cd494e33f0e2859631757bec1c44f91156cf4f249d0b29a38a170710b408b538cad2a2047c96a7197b4c6998a13471808af234d349c9f91f5791f69a542349530895888611e66240b167a34c579a71f1113ed314aa4b3f4d91f44c9fa4e8f88b89cf42233f4b889cfd1669cc44b95e29f1747da613ed32be4f014485793e8fc863215e45c4c38bec8fa6c93a3e89913a4ab449c44ccdf689b142be828882bf114691162ccc56c9df622e273d0e2282c59e93f34d362441c67e8b28288b4d5b2509124e8fd067a4256249e4222c9aabe27191128982267e9734cd610969a2434e3e9b4a85bcf49fa6d9b01b789512b4f2571f18a3892a56a7c8c9f62543c99a71af838b369e11a954ac628cd38bec2dd12568e3139fa2c4fe2626d9a49c89cfc9f9525d448cd4c4205239fc250b26d2a22653c9d1f084a551346cfd5a9713f4d88b1f65acfc3492223d9a335372516222e27193885bcf52127e45c4d121c58a45c9b0b58893f91cac859745aa3c335599689b919c52aaf081484b1a483c962ad9289fc84b13886b8091749c38cac98c2cacc044ad1f094ab4ec2ab)))))
(br 102
(br 125
(k 8 13 0x8d3163624c8f57aac2356a5897257a8c33d727f80e2c527eb946a16ab8ba2c33d5e2b5fe2357215a4dcfc8591a56c5c222af8dcad56951726285ca833f42c24e7e85b3e222c2b915f4113f5cc451a24a4fe02af216c55293f142af3fc404d246c6d9213f4788f5789fa6e372558aa45680c538ccd5f4f12a2bd8a56c9c57854936af8088b0f63c90214ce2af6289722d5b3f55be41c522216654a9422232b2845868295b151a4fcf956844a3c3e48d47a8c9588d21c8b62942ab10b4a8809ed124e445c2d42af2424c5213d8917ca16ad5288da7ea314f4ad2a15d0b50aac25683a350b50abc4490e2a47b47916ad6488f11e519f44fd2eb911e1cc972bc8fa188393a1632cfea110e4b8f947ab562c7)
(br 100
(k 8 14 0x4fd168bcc429f277c854d062f010f98f9174864a29ea926e036f2622a49b42e4a41c81a57552068bcc44d95245d0385c9542131525253f92eb3216a924a8992585a2c42c93a166f20a555b290952024aa8c85a2e2e25492a84ad16a559364594f8bc05524c422d5a5092f1bd2b091124dc04ada9e45a4b0b5985492585acc56adc24b0b37a3e9b81c6c404ad5b8ad0a0ad546559170154bfc839164ac85c1d421fd0b2ac37aa441d1a9ca84890ab8b916849c6621163dabcab1572720e46c37aae9ea980828d6221c8323d5271083a0e4e41d5222e16a106f93a1655893a0e6f54a564a505090df4921237cc44792b2526a2bd2f85a2d5ac7)
(k 9 16 0x83b1c9aa524f98eaf1165791b598b311a8b262236929a9bd8ea51fe599710fb4963ac42c552949fe1f4989f288ab456a9456ac58e971525683eaa572588b9406662e45cac61233c2ce367f98ea504fabcc7a1a4eb15084ad5ea14f42049f5bb144b95e4fae427ca95b9fe40d730146c8c5498e314ad7c89f29ec707126d5ef98093d087244957c857cf51b018b89fc464a0b9388714aabc9fc4c9fc9501848202af9fa56a9111959119aa7c80be480b1c31d271533f88c94254a112ead4f9662b4a125495a358f0918e8f85492b119289546c5891ac798c5c4462e18a7122295958a7a2e9fc464a8991d4fcf980a2e5a0f94ab1423ec57c8af22e2e8d08113f3aaa48ba357242ca90738ba354211731d428113e4fd168d6294c4955224aa95989288d80a0498a4a23e02a911a958ba421166398b017c99427d3f5789face369b0a325d3e598916387fa7f1345ab682ab095a048d4a9358189686b9f916495018da8d5212b112e45192a50ca497a1681598818ff90a2c80a063e912811114591e2228b5684788da35134180aa56e1370123695cd43fd5a505215ca031d2c211b34903614a895d858a9282da5a56e471b8091749c93a7e40c9446d5b1f23695c8d73114f921092ca4ff3f93685a8445d032ce367fc054a27c4f88327f4b46d528f13e2471b54a6c49d0b26d3ea1589210c52c29522e9fae683110959088b56c4c52825481a0cfe2258c9458502909621524acb6232b11d10f41136b39fa42282658bc0556b5)))
(br 86
(br 99
(k 9 15 0x8b25422307223319685ccfcf97da3297043bedf2a125624aa388b4c4d51623298cd4f9978fb16c39b4d2a41c9ac644a93538bed468d085a2e262167ca2d0e11a4be168b4b92591851ccca7252b8a6a8b12145a5c4587d22d0ea18c89111b8892260a5493a7e57c844f87b57b2c858a14390b4a8f990a2c358c63d93e49cc57c9132551aa37d88cb053120e88835a2e624d5f6a31f63fd2f16d0b98a5428d124b92545c9fbeca13f91d45c85a6a511e538464f6a791843acc8ca8d42232a722691a33094b89389f23e1629d1b8532c23c9f93a32a37d83fa9c42e6252d4f14b4d8c90b3fe924aa7c8494e3fc38cfdf69769ac4286a5dac4b48d4a89521563274f93547442646b13e44b6627da4a45c444a9be9e4948b24a15c469adf69f9f845a34234b138a42d3242589354698afb1352c6371913f7d921a0917137faac25d1a479190e3315251310e47c94a624228cd31ee93072131944c518d347c94c21c52511234d2f2121d13085acc4bb4e622ccab3892b4c4b360a54de16269a3c448ff4fd0e1bd2aab1212a4957f95e1cc871a684a7e6347a8df60237313fced253da541627f3d9a68f1f6558953da242bcf68d539213ec7d9a685c94698ff3d8ff46a173121646c4c1fe8d42e623e50b9289adbcff89dad16c9)
(br 127
(k 8 12 0x4c5a71d29232465b4e624c45c997357da345c8d35b8cb41d193ed4a45d19196fb44d93210b59f9169a8c92c47da8293698518fb45a340fc932ad1a58b4e2e951425a9567d838cc498beda61168712ad311ba08a3968a316a9569c7c4592e6988b2d5471908b16aa35c8a362bee6a2d4fb4648c93f4ed337db4e429f2221a45ac759e5b8c5242cb116b7698cf32cd346890db49f9a645cc592a90975389b378a5a351652c2c4e290984649bc469928b69865c8c90b2450536d38f822cf64d5214fa94a08a39a935459528d14650642c90b932e829d8a736ac63303)
(k 9 16 0xa53e48c96a7db3c8894a5bb4c4a93e109b7a7c27f1f7c90959b252e26a889f29f5191714a88cfcf90f9999139fb25164fd212545893d0798f8b54967f6188a7da6ab16a22d562dda642c909d44f916ab15624e54ad45a9d53f230a9679331529acfd3efb34e22445034d4a0a2222c879aa7c43a26a928222e22954687da7c4fa8c4bc0c81a427da2c44488c0d21459314852ad352884a5c27efb4252e9f12f0312ad358ae45a839a4d922c53f6985bc8cab18a6589fa5caf67bedf219e44d1b23172ab15e2bd9622e9f9fcaf608970e6af67bec49d0b3495646ad4a4a62525313f92b4b917519094fca1a16cf81b24958b90de539f6c1529311c495a9298b059225e9714ba7a7e8b9fd62d34a896a7e2855e8d2966595e69adc46845d5e69c2eb24fcd398b25521627f28caf10eb514b988589fe06296919fc875189357b24972ad6646457a7efb09529d826593f4bd215cb4c31495b4e9e3ecd30e2c59faac5a95645d2169adc3ee7e4fd1340cf612b2b27f0313f98c5d13468af53e164ad174865ec945ca42943fac4cf7d83fac5a626c29d62d3648b112f69c74559f669c448c8b9558875090929c425462352ac16991947d6a11b3f7dcd53e3ed1133cb72b222d2b4fe62c9548a52c44459eb52ac8585bcfcada264acd612c95984fad4ab324324b14a9114fb4c5055628c42e9e8b6494f69cc4a584ab24b1a0c941524ab26822a457a551a34d6218a5c963414453efb8b827d4a2a51a58c6416f414451a23696b514e92a3249549254a75892b49415341a7cc696c913e2229f9e8c94a8b729c9f58b4e071b)))
(br 98
(br 124
(k 7 10 0xa1142a54042e9865291b2b12b468a511b2b6982268b60902a57dca429501698a3146a57db1c28426e4aa51a64ae96255f74d022a9a79508d388cf4da31caf34c95a268b08b9f9111c55efb23e7d94280845cf622a527a2233d7da2709468c7212a334e3aab)
(br 99
(k 8 13 0x10e2ec642ebec4ada71d0a369c44172fb4ad074a891cad0726b19979071831909560a6a88bed468d1124a88c9f64ad350222444c4e3a4c4889f644656951fe8c9097da8ca3a7e7fc4d1aab0f6898a722c99916c18c86d4b43790ecb2264386d2365a8b508809ec8ca6288a351d42d564bd6111a8ed3c46a250b18288a1c97cac97c645190b5352b0706d50a23256988b0d62255620e8d4592d225073da54888f6859594fa1c1fe6b3d93e3051146a8df6a5)
(br 129
(k 7 10 0x23a5b90161a044fa0e80a343fd825394626ca35b8608b988cf4a127a51a353f2329a11a9f23628f1b45982a59e853e367fa35471908122cc1528a7186538a72e4ff9ea94f230c5397294a3446eb2949594a6625348dd652960a952ad308d5384db0c53e36469fea74a8c320e53e367fa3546c9)
(k 9 15 0xb534c22d1a27e57a365222c22d1aaf88aac2bd562367f2bdf611f0b0ce47ae51b1f63051b2969a94978fe9f92f235a62ac8fa5ea78db244a86b2569a1733f16a958894d4744ac463634cb50fb34ece2acd3236fb9ec4450897a2caf8c9014ad191ff3d5a88b2bc9fc6df64051910e6d4f51d69a04518ff5091b7d87dc6cff69a944c5a6399161fc9f92f8da2cd646c558fb8da2c98a02d3438c11fc5a982d30fb8d972af4a8558ff7da24358ff4190980c65468d9aa7c528c90d350b0cc61f6af12f36b4ece06d69a1c4bda65d1566996a7da8d3e222a525e89c745d459294751109569a9497a36c99583fda65ac7451c4434e2252cfb34d02c30c35052d889138eaac61931445a630c9f7da944c5fe1768222e5e1b4439165d61b267ea913d2a45067a955594b3ec4069611a4094a957dc6cfe13d559e452911102a0a233d2228955a555e2344945d25e9ea048da081b4c35ca7a8120283a3696b52229e93da0901a5aac98a56404a59744fe233d5594b58d598db245c89ecfd562bcacaac53e7aaca7e36fb4589791a8da9c438875487da054ec30ff0fea114ec14a8fb182b945830e7afb30502a50952d852d64c62553d7fa7c4051611b014950e4c46491b2b4a845cc4a1444819eaada632414a6580a0f4b25214ad35ca2c69a4a32454996031b2025489f2552d4744aa3488c7d12ab11227b416493d5287f1123fa55862c33f26a96d3c256373d25aa54f91b26aff1568b20e9546bed4717))))
(br 90
(br 92
(k 8 13 0x43916a92ac42cb32a69a558a6b4d862028744d3d9a87b4bca6c2c8ca1622ca354b0cfa811a65752a25cab30c4fce29f9089515228da6c312bb392b41e429f3e8d39ec442856654854a8c22d5244d2e2a4d351a05862427112b45b4c2248f51aa5564053d4ac85838a04ffa5c1d3f1d14d978a34d53e5989728c4ad3efb1663053e81c64c624213f213e9078ea2e1619d1b0878d9014851648501445467d2031d548ab10ea318685a5e8e9119e85360f2f4fc99bfe428b14e47c0c88833a2ca321e42a969a94a089f608a9117358088b40ca0a7cf22944fe02a908bb0a7e5e2ac5388755a2c3591e439111ad2e53c0c2053520c9a9ad829f9e88b89881a568392bb3d845866b012566193ec111740d239ec452a8d)
(k 9 14 0xcf30c27d4630d2a256d31864f9a65d9ec448ba0688881446128d0812a496a56b245c92a33033eac469858a5f2525f015487db0e2ea51a634d1659a4a48426a2735242a54263214996a7e579a6b111a32493a7f11929a445a4b094a827e6a2362f0918646a942ce4e9f93d485a71d80aac58852d1a589f6562c48183885b3cc3206b120f1d2942cd03838a52c4cf95d55422a4a120e9515e52e0628412c5d4aac5a66d14b95a2e2cca930cb79f8a5cfe067d9292b0c3146cf3eacc8399f038cca45391632566296061a634cba34d632b10227d4a34c45da69f58bed135085ba04a55041f69fb0cfa52a848592b4f89ea56b726c27cfad3818a7a564d9f552b192897a265993d4fcd427d632b05b34ca925233c9f23e9a7d5888d29414f713eac67b038c91d23a475673f1395b51a53e3a324b714e508a11f53ed39ec5c4ed3f8e85bc742249b8ea348ca967b0380884cf47d27b1108f2229f22e128d069cf469c962e29e9fa3ed381826cfe57bec3f95e4fb4e56b124a7da5a2cca31fd3534e7a22f3d84b252b1b23a818c33249b2dcd31563ed4628d171740c30e6a5b91d6984589f69c854a106d32429f40d62a10c92c5365051142503468619a5099a8c92c5a6959e94147413655a96a38e889a968b528a59a68728c9516169cf53f3514a6493f8ec84213414d51a28e3a1fc518c945a3440adc23a3ea05464a8951f53ed39ec5e0229420d3d6988351a7c5186494b4b458a514d529f5a7211421e5212c4da304712c51a23450a94b19e8a13052150451ca453906b13ec0e32ff))
(br 140
(k 9 12 0x42d9e12e69d365eb927630e5eff1961168d5c8a31d42e65e89a2d861f4928b90faff61d364223c2bcfb2946c4869ab995aa42c63612e51d345c982519a6ff908519831b14669a3660bfc46a7a3052e51ae66a9f0b95195e8dacc588816091e14e92ac54b1626094f4d5873d8d87d09f30e7a21d1b354a57211ac10da46ae47d1726089758a9c9a94b4f636c37fc0c266876989728efb53e522aea7cd4438af22cc16494951c959834f948a72e43395e8910ea13066b6d46897d3c44d2f50a2caf142c125e2bc97a2e2624ad3589b47d9476988b2bca59f685b06527dae83e9435d058a86534911244cca28497a270126cd65a186469f689080a9e5e3ed0e19c6d58a841acb136ae40de5d1b54325101978891ad4629c89909343edfe14260d765e40430e92ae86b7db054625c3fd8257becd39085b2bc6715ea113e27e9ed3589f69ac7)
(br 125
(k 9 14 0x23c8baad5ecb0d34a8a98d9fe2a4a32bc8b55b248092a9489593f2709f509293fd2b3f4b82a495204ff1713f27152448479ac7f4acfd461fc11e51c5cfe9512a51a7c224953faa63625a548f99ea247c93ea1092a3e7e2627f8d890cfc3fc5dfe9569b0c12346d25314a829e9392da3d24fe57a54518a7255a7178d87d1073f93169a549f9a7217fb041533f4b84f99f0b4596153d2b08f95d35a609f45c2c45946a922e2c6564fc99a76ff90b4cfa27e4fe56970973052ad325621e9689a2d1ab922234d7209f1fd62d3508890c349cd364a54698d319c6f2be16a103fa8562285074a9b69a4043fa165484a9f2c12569ca4ab1485a755085db555908b14864a809948582156243d252526692a9e2c6576d69a84fa53c2d8fe809f4548a5a27353e6028908f21c7f58a8416c589ad522843d93ec110eb16987b2c42db0cfe4ac8905898250d66930785a565a21c1fd62a10c1224858b1a6c1e921ec7f4e51113332a0ec198a54305114a9114388725c8f58ae51ac7)
(br 105
(k 9 13 0x18258bfc908c75891b31d832b046a5ac37f8a6a352d63c1c5894d0fb393052a11e60a569211da4a42ff8f92140c197177fd240968b4a8c3126b1a4b1e0ea118640e3622c4abe55611727d42b708b90a22485422425d4ab0dff3d08d5b8519531b2ac9ebfd8621d2d63861bfc304c38d91730dfe9f252558c130dfe8b11a9c9964288d43b1d422367fac4b0a5a1628d9cb1c5665a4ad17236722ad1b11764bfcbac323641c83cb58e20e8d7fb052b311feb0912a790345d6122463a2e4d6074f4688b2074f8e845c5c9fa9e22cc37fc0e7a0c388a42a922265c5c4bc0e3e24c8b29c35a3c5a51e97c2c45a3e47c46561272b28e95a2c8e92199890d351d8bd2e0eb9061a56362064b53d7ca851e15e4f46d7ca85561852105d3f90e3dac43a8ba1294a87f58db4daa11420877cd3d2b12707589f58e2c4aa907afc8454c444588f5488f21d8e53d3d819b57325)
(k 8 14 0x11ecb1fec10f947901136957fb0c2232b10b61c1d2a30e02c70b710b45b0d1e45cb38d845c5dfe44c899627f1614ad0725c2d2712a8986f6592b41d1345889a2d868d63a84549174a9664586522445a84859464ad2e9561888a029511a4a88d43a8428d1198a028963aac6598e2358247c63c4d422acff9e90344c2352f2b5c90331c3fd82146a91470312e51a7d722ad8f331f259a0663a9c4f9f215eab28d1b17808b931c2555e63aae4b2305d2071122ec198a4a2cc8b139494ff03508a11174b662a4a4a9ea55018d880aa427e954ba6c57c2d560a32028b46c5c2366303162146c398a02a97f8899b489a3446a5642e0e1832b1821ed87074ad242234f339161ed392bf1141c32a0ec109545a8489468b1111a78c31be0e952265b3120e2561be0e9596c948391223c9541c1fd868996c058ec9)))))))))
(br 142
(br 90
(br 128
(br 141
(k 8 12 0x4f8cf459ac4789b31916f709b38b34938bd264ab1328144936b3051aa48b2cd125253b4dd362dcd39ec843069e4dc69b0452e4eb39e9131727652d579e9411a73da7c0c5191622c9f10281952a30f64dd16cda78294feb324e29552a313745adcab4482ccfe85334598559ad7b270bd9badc8197a1f4a14fb4e7a2f44bd7a8524669c0c51aa42956ecd4dcfc9b937598a72dca513a4593d52d1a9f6092f3fc55ee29f9189b2cc558a0a35471726e698e61cc7fa595266a7eb62968b14a1c50346a8d9e2e3495653708b558a33f8ab4794954462d653f4b24abad04528a54d93e5b956698f226c8b668b744449d3e5ba04a551d567ed1)
(k 9 15 0x146d12f4579463facc458d14f860cce2e730f75e9a23053e28d664fda7271664f8c15e837b04a50e29f68a5c4ed469e8469365bcfe8241d3f698d320e8d11e4f8fe62a8e970315e2be9e6988fb451799891a7cb37b9170c591a7cb39388b27c52c5c7ba4eb3b78712ccc5111358716688f7baf41c52e1c546d111e3d8bed39faac8b8975488f8188b25d6608359952751a281a359e45cb34fd5652c2a547331a2344b32a54727242f70be47c2e8d6cf4b8469534b47c0d4a4d53f14641c7b28d0240cf728d4b2524e7b8793de069fc4422cda12181a2cea1ad1ac124e819ee40d214fe460819eda49edc5211a359a5885c0c9d4253f27ef7a09753eb9135968cf27e4214b1913e1959f3525a84a5e9613f2169860d752145e6618c4f66a908ab33cc168a7c2e4d6668a5a74fe51ace4e2f44d59e8b0a19a94b8c9369f055c9e7a52e324dacdee27cb30caa312e26a9f2a5466989f204a925c652f4d3a59ac2b99e4f89f2a4cdb5a2c669ee9b1366884588b6897cca4448b3dd7a1b45f69aae7f3713327cba33c41a7d4656c8b09bada7dee19b336889ecce2e1ee51c8d334dc56e673d08b548fe27da74b9089f28c9ea0e689ec26ecdb589e9a29f33e968b2b628ccd9988323c71225eeab04dd0a9f12ebd2a5ee51a6e7eff))
(k 9 17 0x40c27eff41d379091b8988dc4d8a44c2a49f99e8b25c389529f95c85735526a19b1b59a0626e9f1fe9ba6445aae424d503629371564d636b30f79ba36bd40d124d4b348469c0d733d12b9992b93854a467117a5498a4d4b32a55a28ccd3dce33708b23d5249ccd1eea94fae67e11ea533c9f81c94999ee49d339584fa8cf73fe0719069c7e6627e4e44c89df67e1566788b4fccd0315660c9c22d3e55cfc11f3f55b4d7234c85a5655c9c45a4223c9f33e573316619b2b4593628d21147254f5573f9b88b34c3351669ccd037f95b4f44feb2adc4e36d11fe265113066e26e99204b116240b3434d623fd961766f3d16660a7e8599e7b8b314ec116ecf8dd254227e60a2c67956b31a67f8b325ccf2aa9eb066e9f5683d87bcdd829f6284b96e4f927162973355616627d174b25d9e710949ff5b33e9691a9c3046996f3d33e96938b14b85b93ead66cdda211e752344591e4bb0c598cd19a8d34da2ab2468b87fd2c2ea5d233ea7d7227a68a0c34c95d5542629a32922e4fc2de9669cf6425e8d368bfc28da62359e1a32308b4698b4b4fae60e4d4d120c4be96a722eab2064d5661d4a09753e235a24bc8baac388a33dc972e8c1b7a7d02b912d95a2e182d352ca5bde6a4d46099f3d535a3370cf959466992b7b87bcae06ff8c88dd245ca043da462851167cd44ca2234d23589191862e53e5bcfd232970740c0c9a8995089faae2230c66a7c4faad02b31373eaf44788f4fd464fd234d8a726d7a1373f41d6e49c8f11f3f5585c9474b26e8db3459c9d3e052ecf274fd0341ac452cbaa367b464b09))
(br 105
(k 9 16 0x58c65071a29089713ec195858b1e0f552b61969f3464660cd427cb7132c75090331d6209f24e5e7b41da3252629b9319fa7a18e68a8c5758e4fda2b10c783a6f21aa86098ef79a92b4fcab1a281a7eb91374ed3f7bb1e4b111a28c8559526b8088384bbfd3f80a5e6b1e412ed188ac42064de43113c82dd330127b113593709ba5da33f3e56265aa8589ef1916284ab4589ee24c8f25e12b91372756e5589f1564bae49fa6c8f1044d93f559adef0142856884a5d722744cc86026b15a56c9188b2667e60a6e02f79a84d956850f99ba64809a29d4bc689f24fe227909d0ee8ca7c47aac4fe6e9b8089323c9b27e47aac7c89fab55627ead63a7e22f71362129f9189ba7e2227c9f90345d3f8393f5547d7cdbc345f33749ac64abd206638fa11e9f40c3c9379088f3fcab7baf422d96538f74866e27ef792b1d5a4652b11f251464fcff4b8a347b0c63a9c9f9fe8b5c93f23e46d379fa8c8d97227d8e7f8ff31cb94de7eb105cd567e83c85a231d11256818c783a84978adc1d464dc9d24ac758b45f2a517a68a0e2050309955b1c6093f55b460218ea52bc4de1224b2780aadf227f034244e89d5388127556f90ab0d184cdc81a75f2799e87c8f95088b6888ca7a9f60c265e18309182889351dd1980a7c8394aa92222660256e0ec715b4f67e0fe4788d4fd2e022848d84b448b8a18489f08d68c9e0283be54626e5beb7110c18c937014ac4fd4aa91727fc0c26e92cfe221363da7c3daae02bd18227f254c537889072f49f2ae02c704fcfe0227e98c4453e669fc05562034f07b22e7f076389f3044fd3711137019bbe5eec5)
(br 140
(k 9 15 0x49cf71ee7fc0c58b1c49d03aaa6a970c73464e969eeab19e638e232cc75081eeff26ab94f98e8d6084b9ac7928da225c5592eb324b0331c638754b8cf24e4ad158c242ae4e215354b84692e4293ab93fe0631c998a5cd61297979274cc5c9ff034bc3464b4b3c856982c78987fa155515e638c72bd572558845ae44b93755c04809d491c944d99e609492034b4b8b32032355cd5eebd2262e537998d128e4e18668c4c58c9c58ccd8e27a8325c4bb1cff8194f266a79ff0326ea7956c77b8618a368d2c4b845b4696c714612e639ac63a8e6a0c7429834b5462f3315e0f34b6389693a55b454727055accc730696f717a5b86f27d8213e67a967928c9ebdd7228cf763c0e02a5116818a56395e1a3272bc6093a3cc0e7a1828b2bc60942c797a262a4819a240511344c14f9033454a83084cdc84bfd3e27606638c72121cd833705160a75a28d13e8b93344d8e11b23295a2ab5185791e8b40cc714a81b0c8898240e021165d5090b0c12691e52d2d069f103216022bc8b88af429552203232957a03ca0ebe7fc8ca563aadeec5)
(br 85
(br 128
(k 8 13 0x1fea92cc4b946d131c54966485162cc46a2c3ddfea96189722ca3688a963cdc22cb31fea9618a96388fa7f1313f5ba8da32d12e63a3623c939cc999093467e97152c73584ecb44fd2e27f4142a6c2226596a82a9045cfdfe29e464fd239aa35eebd17a11668cfce227e2a5211378da66d1a68bd29e8b1164bb44e3553a85557a710ff23d7a8d166b726d0a08dd05031731ca91524eb44275a28b8b7116919c4a99faf64a42c639fe2dc9b5eccc23c65548bd5bc951708d9fa362ccc79187b96b454acd1f21334f6381dd32c76888b31d1b89859e669f8b9bfe967707b4f9521eca563d3c48d32246994e89f24ef91ed1a4b54ad151852c5c9f849916a5a7b1c99be43e53a28cf91ed1a4cc3dcb54ad16692752c9b27ea910a4fd233d94abd16791a7ea7b1c6393e9f89b0de659bbe5eec5)
(k 9 15 0x11b0f7116b742cf49fa46227419a93f187270b7539171baaae489889a6e754bb4491a4e4dd237bc945050a9a8f749c28c8b2e66f3f9289fcdc166989d68296cd491a4f2568b345e8ff638bd9e8a92428b48d722aa3351b3f0be47c6d2313766a272d68a944964e47d134967e4fcd14844299b358d8336568b49cf726b1b1662358e1ef251ee8b5e86d0f2cd68cfc4f82dd16d19fc866e24292a7c8d9ee4baf43dd1ac727e8db464618e9919a4fe268b0cd9b8b789b465aad14a9888d89963916cd958f725aa33341ee9f9bb1c8988b7baf4113379892392aa67e1473f22644d2313e47cdd9b1b19a89cb5a2c50b74293d3dc42ac44f50ab75c9a248cb32462cd6e554e2b90e2d1668ff11619a5ccfc66bfd2e42c8d63d5418ea17b8ff66cd55a27a7ba24639ef236284598e4fb345ebdc3793eb323663a6e315ee15f4b15e33b34f79fc8e4b091338ba568f84c9a2cd11f4fd4644d5e44deec50f792a26c7918c331ca1146d12aa9a91152b345b8b7888c74ce623de4a25d2768af44fe221a2a54692b4fc27e22f74d8c7222f79a827cfd6e49428c7992c464ead14688a4e116639e4a3116cd8488f1bc37c244783990a512353f117bb166ef9))
(k 9 14 0x4f90353ae4146c54c8ad3154ec71728d98ed126614e4db15ee29c6594ead26653b14ad93e53b458ef9058b1eaa55572334a36889799a26e9b7bcad8b092062dcaf28e6640d4e40ca36887ca06b72e428d6ed1668f728c4dbe48dc0c4cd2713f1b51b458a18242a6c40d4e4f8f74d9ac4f91b4db357b0119619622848b15c87b15b3d9969f0a73dac58e50dfe404992aa11b2b5ca03091321fe7558b459a1ed09137371013db1c358d11ef014dbfd7a1fe1113fcf6a74cd8ead04daf5fe63c041ee0614665c0666b90ff60883548c71ed1a4db454a07554c04d109acdda213a7f98e751523dccd8886b4c99602bd0c78892118eb18490926f116884cb1cff0c78885998eb126e63c8613553a91f44c89b466aad05ecdc8f3fc88b1d5a1829b09b4e8f932b0c85a66c78089f861c465645cdc83a028f2029d13744e221ec6b80b1da2a596a5c264f22e95558851963550c7aab2e0e2dc9923449c97599a263ac431c60a7def359b868b3c4c962b31a28d98f239287fc8c6590b0724e858b92ce6b3719e12795ac5660feb118e990f69f91c959a22422e6e7bb0428d8e688cd4fc8d076293716eff26e859035bae48d9169393785b1c47897304b77f8f740c81a5d7249c96c2d8e5d206638b71ee9f31d372e8c318e9951b14167379288b2bc91a058a67849566c752b36024a432e0ec720e404a1a4f0763a9414a62974b165c8c8b8cf04f99f357b92e2ce4f2b8493f4cd27196618c180bdc3dcfe46a4ec75285d1162de12939e423e2e93a12a31364588b4054a22d864053ef762cddf2a1)))))
(br 146
(br 124
(br 94
(k 9 14 0x2128f13a84a9c42cf29f15226ca93150942e6e314714e89d9fa2c1c4c54eabc106a93142c51347c9ec21c50b106a93160e42d2721662a2d5ac7296998af939521033592b014e8a71667f21299a2c4994b4851610b214d89b4ec0e6e23c38abca7126a9116ad63b24388b78592a4454a42cf7548328e2a90654dce52713e404d252c2c20e4f170f2988d3030ca14a9f68857a562e06b479414d9660f6f4e87f2228f09fa1281ac4fe47a6c2f8fe47adc2152a16c5342442c45ee1a30910b113c8f71e471254834e84792b2d25a831a23ed2a3d1623165610a7d3167a48536212f76894442e4e20e12388fa4a9e4e69f9b87bb1485a127d1162a51e6510b579dc2c6134f0499f4835792f47c1d8ed323e254de0713ca8296c453e42c1e6174f1214f62e89cfd162263c962710f2c518a47c84cfd3648d2d38a555e11142d629093f899c4c511345922ad6393f49c6892b090d1a6a82a5a6e212952c69f0b18a484346df2d27ab799c854ac5da648d411a691c24316831327e919279682b93c4890a9f24e8f9b84da46831109bc469aa0c2deeab)
(k 9 14 0x166cf32c2de53231ee8186f1fe4e0e7035b8f728d0b6783793e0b732ac4ff030fe40c7f9e90b67bdd973711623d6d5890b32c8b529274fb1c2a4af65885a4e7928422c939ee4222c7ba5a643d89f858a39ee4eb110a93a958efb27e51a4e42d96425132265be234310a1bd232722e9ba4f0b63aac8594b848af1f6a393845a8440d0e49d4612651c9c5babe91c0d63614e909117425173f10b45ccc39947270fe2dd214594b5195f3993b039b93f28d2755851a1440d099a9528715242cf68f10a85a2d8ec91465793a32d8e079938ad7bc2d170a74a856a7cc3295ee51c0c2de5627acb24f2b53c266e0a156c2428613290f2146821e49b809429d20e1e4a156b1df615b0b41caec9c52d5b091524593f40d3653656143099e823d170956cdc508a114731406662dc95a9c2e8f2af28e4e52c50a8e069d6484f53f091273dd3ea913252ca412f4cd9695c254e285113246d132649f552284d141c9ec454a8f087a79a229d321f54ac70514f94a578c324c87186649bcaf2960e14e9929457a4c9f8b879202c9286069d6982bc296ba4eb4e9f0b0a356a7b1105693b4f858a13443b9a29d4a946345419e89d2b62727282506261369589f4e95b3712728903418593d246ad88bdc44c4dcdef7508f71ee8b31ca35689b2c27129e57a84d14ec2556c5))
(br 136
(br 90
(k 9 15 0x15b4f9ec5893ecf0f6a50d145e4e1fc3e9849dc9c3694aa90bd5893e3da82cd9f93f81a0c998cd2a67efb1275292b838548f75e9f468a967ed31ee2669f8182f4c327cff630fe4fc9c4d9326193ef7598819ee7d1033e96368a3c9692b999217ba4e1fc8f819954a25690a2c4d5213992d51c9c4584fc9e6a19642f76793d2b4691f645936a7a4e7d0bd256813e893b0cca68a9432a565ea4e81c2427d663ed4619e5b9a49f4589f15d36cd9fcdc699ee33c2951e67b4467cae661842b54648cd37baa4599464593691b367e20e8f1eecf24669cfe0729095a2f59485096989f15230d7a68a9666294b316652c85ee18a56a7c9511e68a94b3938c5254d12b46289b4f52a49da2344953dcd3569a41eda2a518a388a317af793c244d97a58d5249d634f89f2555e294689ed4618a690d1629ed4127d16cd9faac90a4e25646598952a449d2a459a42a59b4124e7b9f9032a45390b54a3c858f695678a90fb27f372ea5483a8d8613f54bdd2711640cd33d8d311f1961d74999ee818c369cf54a4fc95cccf724295c9c9ec0c9393d818a77b9b4998a34864e156a97b9332563dc0e7a3ed19ae9749f8a39389fcf6067bab459a7e2a646204a0a565d9bb353eb9)
(br 102
(k 8 14 0xcf0b94586551cfc1c4a99f972af0834c8af25a9f9ed4a11e6558b1c95a121a29f9389f7b87b9a4b1146459ee3dcda9f9f834836d95633f328f749c5893f3f3c8348f658cfdf64fc2a4af9f98e4fccc9fbde460a93167ef70f2264533d89f59c9e821ee8f07b1e58e1ecb3939ee9f2461ed4aaf05f1c6ca2e97a18aa5116b3348b358869146771e53e1c49b1a2c53dcfe5aab095ccd274fd521ed7a27f0394881a6c2649b5e916b70694a8a527ecf54a8cafa4e1fc8b116839f8a7c0d3f2bace6e295270575047b45cfc52abd560ab4a8ab5689125566570fe24ca938ac457cab939030afafc9c419f691cfce212a5994356d7c4ac8c4fd5afb3f9ec57c2d8ec9)
(k 9 13 0x1533f24649c9ec0d4b190a74a87d4b552c913e528f714b3d9a863a95a24b493a5aa318623d4a3448f31d3ef754b4c2564e06d54cfdee3dd334fe7a14ad11278ba56952563dc61a967ea996aac908cf99854ae67e42559484908da3da644fcf6b1242a5638a91239f891aa66648e07290a322ca99f839946952ce4e12a296427f1ce073708b2b8b3859621f691a17092be7dc84f6c7648b71a2b116e7327c7b937818f72c67f2909ba069aa7e9f7ba3c9088b528a324d62b904868e9f9ed4a4c9624c498cfc3dd0a3ca953ec76989f3448b13e4cd2d68a42d315d425334853ec724263bdc4d96e6988b31c9f18e4d96e2953169d74c234cf731c519ee63a7d0b3f0ee3d8d12ce3e24431e7e952f851b451e1a66d26a4c9ecb34fc9d56ad24e2a33d8183ca7c4fcfc9f8485533f5cabc54a668495e5bd094cd214f871314a99fb1df64fd2727a90cdc89a42859213db1d921629b2629f052a7e9f7ba3c0f68f27e3895a9f7b89327cad58b1c4991e484b157ae5a634c2c51363cb457c8453d1f619621a3234fccc588914f8b131c4fa2cd3ae862b0c9f31cd3428b154cfc2bd2a4ac47cc53f2cd624c4b325434e6259d65214fc9c93a3e51d0b30d4a59a462949112a26d224593c58a828f0e25c896b16129f9fbdd56bd)))
(br 128
(k 9 16 0x8cbec5ca847baac27d7227e68a7cc324e81b3e7a24ec3345234fd3ab509d8b8ab9f89faac698f755c8e6a40c33cb35b49bc267a13f232cd3b355aa648b853a54a31469d818cf13655cfc67a2d1719ea91070f73f4ec0c8d956b35a91b20e8daa43d99e4a95246d6721237171362749b5b967030858f69d5789559952c766b2412f64d367e5362e1f6648f78ca766a274a1326062cd032a418685c6d278b90b26d3d8189d68d64205ee9389fae606344b3147390ff2718685937034ecd56a31cfb16e628f62be16ab085c6e2e26eb581863a844dad6435912f54885aae4246e2e8183f95f0b12a7b63b259aa51a66388b6190714e59b24d33f8ab34e3e5967e0a78da2d9e4b4a6c644fe6aacad53e20e9fa2cc7978fb20f3327f1b0e627cff270c327c9b5ac0c9f84ec1e823d986d31166998e49d07324d33f8732d43fb244db4e3e46d9e274c73ecab107458fe93ad53e4d48dd945aa7e7f2116a41c649f73f45854a958f2f3588d9dc6515e9fa369b18a3991b4fd164fc52d3d8e2955eab2822cc8db3eb2265594d612b527e19f0b8d8599fc73938a799ea72cc52a6e061ed072958ec911b23693c245591f4fc8cf62e60ed34a90352c8196c389369d166186a52cccf459232cc4fa95373728e5052381c6c535355296609b3dabd1f27e462831f9faaca08f66188f4d93f5591f4fc4e98e55c8d3ed37b8c714154abc14a8b2be7e9b1ee3d93e31caf8587b27eb227f1b48c57c2eca45c579522bd6f3fa0aac42e6e5594740d3f8d8559367b2369fac89b4fcb3a0ad4848832dc9fa069b4e8af4fd5622c4dc0e6e0a96795e8b1f68ba3c57a061ee7e9b8d8ab2a4a563b259abd)
(br 94
(k 8 13 0x12727a33e425352358c0c42e2690962af31c27c3dc9ccf39898a0e9fa7c27d72cf458a1a6a9fae4246659fa6cc55789f99a589b449e9b0714d4d64ea3a7e7b63bec52d2da6866cde6a16f4d4d67e23285a4f4d24e8ccd53f3d88b3dd6631c7bcfc4aabc26d5eb10f74d98a9f91aac678fa4a8598c33fa16954088f1367d2556216622d9e91a9c8d893b3ce69f27e93aac3d966216469b68ad46397227c8f93857d1c40da34f8d8d12c4c715eb997893a6f5f2174f12a9f13eb113631d272f988ab26caf1372f0952e55eb10f75598e1a23e9466e9f9184a9a34d0b157ae4122ad2c69ac783b4c254ab5999e0fe57c8c8d8b39f8a781d3427e9b4e8cf2ce3655d94d21314aa432748ca7cd412795d855e6992b48636254cd63d1c638fe40d1b4d84793aaf2ad8b3f3d857acc9bb3e1622cb0abcd30ad69b1e5ec9)
(k 9 14 0x1a2276167b05d274f65984fe42b93689d2369f9ee7b2cda29f15f4bd3f3d966c312740d4209f50cf63627c4853e5d5c88da6e5d6888dade551fc9b16681a9e959c4a5a4e8d84192f38d2eded14eb3c2e4d127d0b5589f09f5989bacd9f2b1ed420f695a84d1216ab12b5094f4ad721eda29f5ab3418e59d752b4fd5634c47a7eab5693528450c0c81956d15a8ab2562164fd6e42d9f4b0a35bb35a230ca5b3e06b540ca45a99a284b5598558859b5421ed2f69ab4cd6392310b50ad4d3819232ac1ed8e0f64fb1d564c5a632ccf2ccc750ab46386393f3107b6393f23558cf15e4f99f2b1ed42cd0e21ed2333cb3508cd2cccf90ad66a99196678a3a7e7b639032364ad4d9b867c0e52b32360ff2b9ba52d10da59b1d4227cd12cc0f7234fb1d5631c819a2639fc31c7ba6a7da614b94cac46ca14ad9e9f09ed2e524848387b41d4233cfa81142538d34f9366d24695a6c0c4d92f46ca1c0c81cfcf64a60e28c9d1469f918a72369f236a314629693d9d3f40d069d67b456a31c5aa06cf26e55acc59a066389f68c8c638b35596a7d83fb1d1b91d940f79faccc7345561ed4240c55b456b4d1239f923639232d6060fea111e4dad5a32966ac48389fab4cf07f93a5e5bd1b2ae7e83a564213148c4ac6e9e7b253070815a95a136b5102b7668810b54da55633f0a35889d5a95acf818a3a5e9f93fb7858a764e819ec8384aaacb127e1c69a9aab4f6cd6384ad84810fb2114681891cfd4b1630394890c2c4aac636558aea2c97a16991629563ab41c5361fc9b28d620ab31e9a712c5214d55a116639bc1ed4642d16cf12b639fc408f6af508939bc3d9fd0b1461bd8f2f4ab3566c9)))))
(br 150
(br 124
(k 8 12 0x1212c5a7119b92342d1163d5418f3126f114488b92785a0e7db1c7ba2e27a7ba5e2337568d3222ab4dc9bbdda225cc709d4b956639ac6491155bde02a51094b9a67d91f68a0249d0b1a67dc5c4ba4f1f22e93a3e1ee93c46036f5591145c7bc2c3de128894b85c9c27e163462ed39ba543ed2a6887daf4c91f6a58082955a25da30794880c2c2b6664ada31126a4ac2411f33888ad256128bb2458888a6d7afb9b848ceb55294c913f90bec3a90b52847932fb32488a2e85a955b3116220e9722e88a16fb52b44648973ed7a34485bed4b01639214c47115293c5d0b08f27e631113f909621bce229426cb752cc6222de2e4c51f85ab438a4e2962e26ea524e308e2958891f85b4422cd14a8d115f4f529278586f14ad18fc0556cd)
(br 128
(br 94
(k 9 15 0x13f27ea91925a8b54ea360e33f55abc4991620d5e5588354b1c678ff23cc731845a655223cab31e16971521966a20c4b9f56a2ac3fd2c3eaa43ea5d4a2cc9fa2c4fd56c70a963a7e42cc35289f9f56a2cc8927e1fe7733e96659aa5e261cc8b166c927e13f4798e7d5288914a659aa5c479664fcb312e548a99f9f516b597974296921166992f119f8730b5296368b11e7fa5c52b1c1952e63cd53f97859ad48b09d3fcab9fa5c18b3f558ab25c8f54b1e26274192a54596a610cf4598e4f9a27312f48d4daaa6a5a87f22cc752aa41f654d94ea4266a4247d5a89d2acc752a5e426b0972a4ab9f8d325cab0893ac246999e598b31c46395b2133f55a24eb6d09f9a5094b844d173f559966a2bcc907b48d3ed310946916ab628449361568923e4f092361373f7f888cfd1e7d5a89b08945936ff27454a3c4798ec91860ce4ca2e6e4e88b4fcd147a5c2258631516ab52bdc24556598995782f91345aac8fb4e7246c34d3eff1ee4fda65787fcc489a233f45aacc247c69ac67fa628f8ab1a29f91d243de3e91a13352622d4c668c84e60609cd3e59cdc9a8fb2d67e9d13e59c6c85a5e89b1c24659c2492ab9385a9171342c26e1234a7426e3e117358991385a23371314251a6992747e16ab0ab468672233f4d861a95091a66a27da6ff09f14b2f85b1d2e95054bee4218e7d1967e08fcfd21999f74d0d13ee7e46c46c8d0bb8996aa11e9722238bec9f2cc185a21ed368589fbec85a2cd138aad2a1365ba173324e4da2285bec42d56d1528b32469782ce3689a0d2422cb338c8488a6e1d491a228d116715584fa2cab7fcfd6acd)
(k 8 12 0x13f0fad1059c7c59c4d32304d10b34b8b393a66133509f4dc4fbfe7f110cf2123ea5d161fe55cfd522ad66c927e1fea9908309eda234454a2c68a3c6893e49d669d116ab08d30d524fbfe6aa50af9791146460c2546425ee24e9d3fd4a11e22d3a3edfe22d56a513264828dfefb2ad4b3f5485a96e55a345496e55a649f91e0c332cd53a8d81ecb79fa8c9fa268b55a95a22a4ab15223689a23310e63cc8d5699085a64d1558a952d137da958ec50ab236b7688c70ff90a2c42d8efb18e55b454a2167da544b9f63ee6e16a8b3edfe11aa55596618aab18a3154afb63cfc4684b93f3daad2a03da367eab11a9f5a846994639ed4ad1888ab156ff16a4a87b16eff45c845069212b412823dad556b307d5490b2cc37aa52a52b1d92cd))
(br 132
(k 9 16 0x11314b89c642433744d5a2743de6e4fe268b68cd47b95e1a29b49d0b4b8d169839b046115e42d2f13141309590fb44d574148962226c760d244853f4dca5bfd2e42d2763cc4ea15ec12cc445f61566189dbc598d31ecb355d2c3fd366989b236228988f2be169745a542f68234c2e8ff4c8e260a2d2a2349a9a65bc846491ac15687117a64b044fac63234cb10ab5ea2c2c51eb768827d828399e4bd0757c8432d8234e0f171821bcff2bccf9088b45c57cad2a12a992568cac456a33354f858983192557a2dc4faf44f99e5bac5a34b39888af4a4a56324713051145a544f8c959895b2516ad1354c962a113e598b1226c15ec64558cf2ad1a26a8c91a8b5e87128562d14b92b2842233795a7c3a89507b5792ead2853264acc306325252abd09f23d7a23d625088f112ab5bb464eb515e09e39a4ec9445562bc44512ab0c94795616ec127a2e2e1fec10ab146ff8ba644c983350f793c453e2dc608ab2de522de228d6883051a4c4c14cd744fc9fc4d57276388326e419e4f71164c8922ae2295088abc9fa2d5663c4d7ac5038b45621925894d4a642ad3a84452e558c750992ad17ad19a83fd32648715599f2119e889429f156b32f48884fa5cb39b8b194827e714ba3556d15a84b92b4c4689a55711091b44639a3113fc389a29755a34262c75595e2227fcac7fa25075aa6428c34a1695a5c4c4713db1d5a42c4fcff959ed5627eab2161ecfe41ce2c759b24908559ee222ac85cdcc79883da7c4baada2bd4a8b09a238a3422e2e4d53e0713daad8e9909520e9f3456a27e46a6a4a846cfda27b55c458acd)
(br 98
(k 8 15 0x3fc89aad7a2948f226ab68cfc41eb2106d10a54593e6b21c5a956959ea27171cc8b9372ae7e14a5593f170ab69b44c743895aac55c6c55abc22d56c74a841d327db1c2b7074de7ed12d655a3614b4f13d4a9a3597dc5d462bc28c8b55852becab63cfe261573f7bce426f2b07595aad2a256ab2f4d1156c7898d17bc9c55ab641a3229e7fa95f656e0e0fb9fa56ab0a57da0e41d379fa8c699563ec83a62ada6ed31f6ab9fa1eb23fc55abc55b1c6387522d573f8988ca949d9374d9164c5573f7baa46888d9fe21c8d63a95f609b95a54a908d68adc83a7d6a27c5293f4cb1c528c79f8a58ba569510b52aa408b46cfcbe2273f3d88d1ed0b52b4556cd)
(k 9 13 0x1ac3ed5a68c84568fa12b9ba5da21364792efb3aac431d3f7d846a168b27efb30ccb1309189cd44b88334c974f825e6e8b0fe6997d860bead12ed19084cd378c97dee2ac4795663c2c2ad1222c9768b0e26a50c726cb3648af216b7b1df63dcaf30cd118646a168b558fb14a8b07b4d91b3d18e14761a668d9fcc42c49f9b956d14ba5446cff959373fd599089512e55acca9898698b745d3f89854b3e5759b091726e9f12eb316e69a4246cab5987d186a55ea247f91a1fe7da1a567a29ef71ef1308b19e7fa5e272b09f3e9474cd4b178c85f12ecf2dc9f19e24e954fc6c22d3e49cbe89aac9f93f5b8691ecb167a6e1fccf272548e693a7e36234b12373d3dd1e7d21627da625cd349d1b16e2553e25d6337958cf146b716eab89d644590b12eb14183ea8cb3216832267ba168b9b8cf1fc9f8d85f558b725683b4c7b962831ef3747a95a2b51662f56a5593f2372b4d90716a5595f2b14b174691b2cc2367e4faac1fca9a08a92ad1a266ca85855a653ec79887dcc4898a97d8c798cfc5988b2658e18e9754cac22c9789c846792e42c611a41c50b63a65561365598e990ae3da168b64a544788b6392e1ed0b558c77da9439a2644d2e2168b11713558ab12e42d4ac77dcd44dd3e26d2a15245967130f65999e267372553f2bb0ad55a2648d01e51b3f08d3c87b34a7d5612eab5ea5446c478fec77d9371628f0fe3db1d2e1ec3598e8d42d56a526e5652744d5616e9391346aacbe41c59cdcfe1ec3dcac5896f074791b41d374fad5a2cd)))))
(br 154
(br 102
(k 9 16 0xae8593e9945c27e4e8db445c88b6291b68a344fd5a6297218e9922c62bdd1b989272633f051468f659c6da341089d855a6293f2cd72226971568dacda246ca7a2f3f0184ea4c8d29fb0ab493a369f93e27d9eb93147ba7e8db466eb51ee5063611b55a648da2e6231c46d3f44ec298d044fd1b2b8f746c8b8586926273a0cdd5ac90a0ab4d14f67e53caf33d3f27e5048d45bfe662b6ff2822b5925a93d4c51b3f0f6cf8dbec10b0b27d6633d1a22c9f11639b1d322642e66268af427caf4ca845789f5ca36462cc5c9662b67f1309f93a2e264a12b58e4fe373103dd3656a7e622e44fab4d14b89f59cdc89aaa1ec9f9887f9ec9f235a323558ab27cff15e4452f5b0b94facc5797a5593e1c51a5c8f768c8ccf09522502478953457a4ac46ae4c511ead34556142b367c4d6a2cc1367b42c71559673112b5050b1ed5610b314ad66a10af59a4667838d562618e750e32f0fe1674f3799f0b98ab5921fea1192ad2e45a95e6490b1ec970f73f55a542373f3d89fa352ed10ab25caf4a83d92eab6884ad3f3451aab11aaf5caf425ca15681c4f6ad64846ae57a4c4a127ec51554fcf6ad13f3d891bfd1ad155b1df7091a2132ad848af468ad24ec53449391f7b9a337093d055a24f41629a30b1419389f9189f2be57092821ee8b4ad8a212a0c9d3f3dd5a49c4598f3f68c4d5649cad15a62abc222af99862c4e7e93aac424585572762846c9da24fc6f294ab56b1df6089a2c9fa4efb11f0955a5444d1649c93c4d117d8b79319b9647184ab592f9)
(br 94
(br 128
(k 9 14 0x972bc24660abe969fb1c4fd2e5789763c246496a48d5642d2e324fb2ad8f271230cb4b559212434b4cc4ec9df6195a627efb04ba764e9fc4e8212f2f25e4f863a969a14a9767c863230c68a7c55acca727e25e4f130b34b9172f5a9748b869c5e6648c5c89f23e6f19818b31f69d34c7d9570993822e329731c4652f330737dc9e5e12f3f31c52d6a2ad4b4b98f27898ff1ed2f27c4b98eab12f27d3f4b88963bec156aa42ccad31fe978974f8c734e9a1729767c642ac9fa6ca7328fb44b2427e7e27e6e4fd56b5909ac5589fa5c9fb1caf7d9a61ec9fa46ab18e9fa129989727ec72be4efb18685b4cca1ec9b2469989fb1c972be4efb246848c593aac8f93f8b8d191b4e8225c91955310ce6991657ae43d92e4dd830946849d09559bc398fe21259266694b87b63a9c40e2e1fd2f4fccf90a2d920f73f33c7fc8c8ba264848ba3f0349d23b08d349c618bf039bd6434c979b9fe1ff3f45c256a9523e1172f64a962cd1144c6993f55c7e822ccab44455c4c4bcc327d6b210a727cb33593f55852ad48d4dc7e6e16c6b18e7b28234cb52128d9b89f2d484a35fe9b28227f094faae4613e61937598f613f3713eff31cd74b11a12e42c25213aa6c47e9a91aac13e46c252fa681c6973767a2e32f7)
(k 9 15 0xb969a147311a4fa5c3d91a1cd3f1b1a64ed1b8cc0c8fa629b96a2373d6491b7da5414ad35689bb4da234d7215e7fd6ccf13d529555ccfdf72114116ac39f8c72d457aae4e2ac5a9567d9ec5596ac3182555619fab68d8dc4c345a62ae8216a4b95741898b51864696a892b434d2252b142956ad19b9330b6559c48da9c58e373744e32f70c526ead344b969867c6cff11e7f93e67cdc69a372f35868bfc68cddee0ce88a5c64acc31c8c8d9fec116a305a634cf791b452a32426d2e649a72f29627e6894556699932109f69860a34ab324ea34c52e36c945a566218a569734111731116d1073113379393f8d8a4a632713e22d4f1b979ac328a74de7a4dd5a4fca1a7e655c84294425d12b568c846995e638ea50498a372f52d3f4589fb1ca3a5e9fc6cf627f373fc9bd647f99d2e957d82792a68ad429c8f5a9924fd56f71f664956c70ab27efbae8fb48e4e254ad246c515646ae696af1274fc678d12b5ee9fcdcc75bcb611b372ac46ae6969714b9886295ac9126fb1923f8af46d2e7e8b89859d2d374cc27ccf9bc6c0cf45dbc678d98e26da613442a9cb94b8af14eb5172d309a53972972ecbc5687f982a6a0c4593631a9d12215721164b9d48d9334ba15a3212ba8d867a5c60abe97130911664bb4459936c115a4d9b8449023450a469244089768a2d4e0c12b59f4b89bde3309))
(k 9 16 0x19327232464c35a95a49c14a68aae3e8c9198da077546a8c23e9fce56f468c70c755ab64f131315599213e68c7da62acc92d430ca753e6249cb568a34559925aab66e262ad2069cd3632f72327d937465ee3ecc90a74fb4c4f916ab1a67d8c19b9cc29b374f8b95a9920d25ca7c8b5589f69dbe362e4a714b3713e83172b514e116a529d864fb4e073d10350a321235aa329f30c29c9faad2a7bb247d9a650992818c9465ef4d368a595ea5172c114657c8c4a89528d3e68c9c26f1f2bb234da32295a2f709b7bc0d1a304a51471f4644aa5e34546578ab63851c7c9dc653f230ab4fa26272a58cbdc558f631e6234d821a31391c9c4dd1f4644c91a4fc8d4626c52c65ef034ec0434696116a72b427cad46932a10b946851a7d5ad30a59ee8b478c77f88da4f3d52c4de4ef74faac11681a9cab36b2662202b52967ba0222cc734626ab24e56e3649d122229f36bec55a06c99f824eab638b54f8c727d5a9913a56b2414ec74c8aeb1cd15592740c26e026d05abfcab7b94626280a337d344ba514fa36461468d27469b1c2756a050976373d2b5a6254f72d4adb4d192568d8d64d8689ac9b80c8d1a9f60c249b9922bc68a8c4f9419fbdd5614e61bdca30f753947231ee51b260610efb19269c0c34c7dabc7d9861c5a29d4ac9c699569bbde1624ea34f49e93f15b279b937649a6f78887d8fb4ea8caf31c518ce27e5f1bcc74e95eab18e11622d4a61cdd422b49d6492b4fc6395f4b2568b55bde262971313f270c74f89f50d1b231465798e09ea7d0a4c92b46a9e6ed324e1472756a5263bec4688b28d5a15aa14eb245764628cf715a26f3f23d0a68cf64e2dea5bdd2708b2795f3f89aae12f9)))
(br 98
(k 9 15 0x2333346caf9fe9b8a3aacc934ca3bed378dcac5791669857a34234b55c9569f1a6c39c88b1562ad3ed3428fb11657aad9a2d4c926e91aacd30be5392a29e9f9c8a32aca729e28eb69f4299afb8dc5c7d8b517ac934c2fa26234c92d52afb8d9ee5bcff1a6b91862e51a4fcdc91bdc2ae6e918bd345a617c55a55f71b428b92567dcdc11737558953456a254bd649a63441ed6a2ad922951a957dc6e7245cd109f1eda2b51a246d6a55c8c468b54a8ab68bed9b3f146538b94f822d3e51ae453916cb14a60cdc2951e7f8a33dd3e838c85b20c9f983370fe5b8b94fc8d6a1ec8d1375294ec326e9f69c0c2852a14260a551a13ac108b255828d8b89930460c5c5a88d69c0c9f93f3d982d1948cd11b55d3f3356a4fd569506d5589f69c5c69c0c4693e5589ba7c45a35a613e11acd55cfdf6d1888a72aca126283c5d923ecd308b8884595f117d8ab2227b64cfc56845e8288a2d5649c732acff27e8bc6d922e5a7311927d9a7075ec2440ca14e893c5d9269848e4e13e53c9d3f69c5d5603fa8c34d4aaf7dc5c28cb729e4669c0e5227e7b9f63dd9269cdc4de724fc9ba3d0a4fc8b2827dabd9a09f9ba831f14f237baae220b72714b8b89593b2450853c9df69d24e265a72914b8992b93846a9c444e69f6984fd4b8ba4ea1257116493f4445393f277dcdc95857cac7710a9f93927948a32bc4494b4a91a4c90ad38b91719b2b88aae12f9)
(k 9 14 0x2643f936b1234aa82b49595a5cb3a0aac5796212e57a557afb0ad59890ab44dd66a1428bd2ac3facd2ac916e28420513414c8813451a27c810f611f47204ff4bb45625045654140a5426c977db457a16626c7f90a5592b50b78d92381a2e4cc55b4468ad4fb055ade9b175285791b4da348da4e2364624e9521682ab13346d275589b2355efb22e1ec9f9083da3cab9388f27c8d1a23eeda9b13644ade36b55e89fc4c215062bcf655c9c5b89b2bc5ba2e7f1b0b78dacc15efb2d4f61fe8da16cb211273f91a2d56f1764c045b91a4846887b25d1a95a09333444c9a25baac5c8af4a93f3dd1b68a364617b01116ad22e56a9446855cfd1b4da55922c4bd1a2a515657a55f64fcf7257030f79ba03510fb48cab2461573f95a0f5f4a91727d7212b4f847ccd575f68a34599034c9374f8918f683a652a40e022ac479575f68a6c4097a46e0627d5a106a527e8dc8da2b75ac4449e82999a21a2b109b32e06b712aaf46847af428e7e998a593ac44064e4aabdf616f131015292a9d14a9391a15199c45094d845a156f37649174447ba6c44d16b7222d10f791a422de2e2164f012128b87b95f114253648d1110945d02808fb48e22af46a5556f9))))))))))
(br 101
(br 99
(br 122
(br 85
(k 9 16 0x14f44c90a26a711a42eaa98b443e64a89a42fb08ca4303af9052330344e9e42d131126094a0fead335f3217d9bc668fb43a7c8a82c4cdbdbec5899a335a28d968731413361252ccd8194b969f74f37846b346697c4d51a7da1d3e14146b14057336f72da7bed5f171474cca62343368e99a75f623a9d2628d688504d54e91b134154e2c4912263060a90bec90a262760aa71622351d166b14e842d1a58cc442d224e89358acd9ad13f8cd2832120a414cda6a044c64210268d34c182cd53e1224a94b092aa6294c9a90248482c2d4afb57c9c2c632ac857d0c629e6829089512646ac4cd14a5891a1c59a79988a522691162529224a9cc1de861de6e9720a90c9c588b34ab361224481242a524266d543c8fd2952a122d566cc493893a7acc99935a78cd8bb14a615269c94528ad3c99b55226a58a9a7acc25a699fad54a854922d566cc444852c14cd44d26c5378469e43f48d6aa547e91ab124e204b17eacca088149e0a24c8d89b154e4d4772244e890a254a4e51a590f22352a235622359b3114a42d1d2c53ab3689351aa46ce446d04409a35944c7c94a2b74146c842a4917c81c52a4ecc4916a9411aa9acc52126a7cb451acd0f9468acccd0651d333d868a34e6b17dc3c609134ad8a27c628c140d0490c7460a62b10c594a4222682486628d8b92722e5050529367939ac9092a2548d58cc45285f4688d89860c9e0ac5539171fa9cc752126b0f11d52983270952c61f3168851e5a90c5c2c65a98a6b0f2424559a28f1982c9df6ff)
(br 88
(k 9 15 0x334499fe7d46416e5e27e6f0b19a2cd3a127073ec9c126f996866a4e6214e910f69f16698a3c525664860e988d260a4e4e2bc7b23c3da7c7ca923e43b89e60d24fa93858485ab2d1225255d45ab49d8c89bc65254b4565a3317ec3c126c110922d1eb38b9317f8c124299c1cff15524a7d83842b441267f929f56660c9e0a4c496acc4a923092322163a25491569251274f9270966931304aec25fa610ff8c96e575157ea2c4f92a4c4ada8eb34eb448aa5a24d6e49552495317e90512b25939f61e8302dd1ea58b91512198a2aff458ff5548aa3d315392f51c49d4e4852d6884795e2fd2ca8cde66a52662dcaf3fc5794b4594f2f90c1c9089bc7666f98288ca3a96d2450497d463a25e7d9684996f4190c1c968851a32da49178c8a790a944cc999f4a722e922bc8b0c253a3e831514d52429cd197d463a546422e27d3465af91261c48323e2e14a8f2dc1e4e27ea4cfa6885b94a7325e4abfc5f4587b05f3dbfc338d145cc6a512c38a4d4f3187a34578f94788f3c8713f5062bc96be457c551a23c951073e64a2ba79909338aa5a9f09587a6e4bac849e268a9fc9889d22f2d5992d7ca2a8f0fd2351625ab30c6a4cc5153e51e0be3da354f0fa39092329295d96c3c14e8f1fe4e4652113b251532d87acc23652928cd2828d908af27e5b071178ca4222caf27e5ac119a969214b51af94089d10e45d5e47cb42bc35a7e1627caf43e327e9e4878732751e4b494a9b3357a354a45430632988c18ac9c18327a087b1cc8322e772122a8991546852d2652504235164190f4b8ba762328ba3cb5fefb)
(br 82
(br 105
(k 8 15 0x1ff192168c9fe93a1c3fe3249c989a3254543fdfa46ca6ce25b0724a988c13465b0faca5423283ccc8ea32a725b0940837d3ca741cf92136729a7ca3c41e6653835ab612c548925116ad08cc24a5c5527234d643d273ca9e6222a8b087378d7330ca8c87d3165b09119474c243d15258a587e6b93a9d8224e23e5b0b4250f093c1cd71d68cbc14f8ea4e7d23293a9c51ca793dc493d85024b42bac597c6453c758249d2921f2d0da25e7c9b51f250d63e894c9d1f1d68c145691a474892b4a7aa89512e45ab4468f2a7988398a79390f2f3fcd643c29c972f21e83b5415f5d97be44be0e7cc141ff5b6892f49d3753a671d3e829e1f3b49c56d3f3712757905afccdf721)
(k 9 15 0x2fc5c45e429f21689a3c45d1a11f17226d154cbc7fa5e1bd1589a660f2ff4bc8ac4c5e4d698c854e54496927a8c4c539160d65f4891d53481a8d2c9ac862e44d0b21733425271354f91347c5c5462e53916536132f4bc64608ad2dca9908b729c7ca5f093462608ba1a9b19182fd2a52a544d10fa544d1a1c8445e4268a551a464629665394326ab31aac548d4418b4d8c92796b0445c8598b5d978692369652c4e9825694f2f9a9f20730b3f6b3311aa5692715b35318a8c5d1b213cc3c22ca710997c643d87d4fc9cc643c611f61612760a4c84a1c87a2d8a0c184c2c42cfa68aa41f612475a2b74b91921ec521287c2c4be321528f2ce4a12a4798a9f2325498b2f10997a1f0ba69b49096e62901346167d0809a290aa4306bac5978b72a4c54f840adc494ca3eaa5f226e2bcc597d85010e61f552d1306172d068c3e164b490cdc4b6b70f5b8772cc6b0da8f0ee7d5489ca044984de675d45b058b1d37845a665456153a04308fa5b52d378ff2bd4f211339485d8e885908524d6a996b451b050d53e62e4c61e2bc9ac3c9aa9a6aa063245c354f98b91711a6abfe334b4387f9ecd50d1262d596aa443e6260bf41e44f95ec1346b30b1a28d4a8a3b550b3e4236521772d425296a9f29121296b44c1898689832d13e8587b27d8268c9e0a0f67c93e6309f9689f4eaa48ba4e8794b7f879274a7af93322f5b57a3642fb))
(k 9 15 0x242fb172971525c99b4d24e5cb0469854a5c3e95ad390c748a90f4b4879ff19454344bb1d2b698cd65e2e4ad15a970fb5c893974ff56c1d15087a6f07454bb1d0ad21c5f98cd642131688b912d486b6afa0c3d9a8d0fb8b82bd8a54b4c5690e57a365e092cb4faa92342865d21f357d8879f65d46ab64215a548bb2bd1b0f66be418483a4e955d87da74955786991aa724e90becd113338abc68b347c91a23d02243077f9f55208193b344a93a3ec90b451a9712e46933379217d98b075c8fb2549d2bc4a8fb4eae5830502465acd878336172d0811761e43e271d10745d9a4dd1756a1ef94b85691d4ec85a615b153e41855a50e2e68c8445cff909ac4b91744d21a09f28709f2be8f8b8d125a56d5e4ed061ecd4684f92e46ae4468cd1f64a25c8d68aa45988b1f52e9d82adc2361e6286990546b154e0fd87896a05f6950798788790f3e9e5260fe970fefb0be4192f0f40a756641cf9244951a659a755e48448a4249d3e25466a7d070f2124251738a1627c43cbe324d44d4f6379c61e9724e7f89512ecd87893bfd0e21d3efb12a25e4212e98cbd214fb4c15e7fc644ac3e96103a490f9aa5c94a630721ef997a264b47fcc487be44f95f34cde7fc1e428d56823d9b1725e898b390c648989691b3111b214a9394844191a2172d37cc59b0f0236666f11aa7a8892a670711af92ce430520a9084b12aaf37898a4c9f12637a3e4a12d2149c23643070f982a430f53b4c468d248a2625a93d460a12d87a5c2062e8f66bed52d5))))
(br 130
(br 104
(k 9 14 0xb1246ff2e455923588c11627d8986d3f416321839f5fe3f43e9fa9f5ca544b4127073e5621fd0f5b9f6260ab2a4d22ecfb231f695b0428b274ac2eca93ecbe43077f90709383ac4219764b893c6493bed824cc2fc860e9f5ca348e8aa91a3ec8c9711a3ec1d3e24e7fc1c4f91a43c7f59aad4225c8987f9ae0e8d1274991a4baac10e464b835a34969f60e9f54827c7f83a84509277daac1f6461bc4b4fa9f83aa44ce0e44c9094996c1cfa47add3248c53d274991eb30832864612f32a4c1267f93a8567250937c897a4d671311e23d23939fefb07da2cb720d321fe7f50849ea296a0c49dfea14fc1d62cd13349d3e24e9f8588b14269a165e24e7f9552ce5f191ee8790b276d32a65e42485b4e4f251370978ccbe124ad2f7f8b10d392cbd0b93d34da2a50b0fb9d9fe83c8469a1649df649d0989d7424f0724e7fcae434d3e86d0d336d2c34d6211f3b859cc8396e97099598ee4952b478fb44cfaa908f858499b5624fc9e5a25d3340c12f2dada66b721f0b25e11f2f92a5625e0ed30ee2667d1ad2e34c7f9dcb3498a8a5a4652b69cbd0f47aa40fad34988ca56d3479014652b4bc9e3a11e27d0a4bc9c599564fc2c3fd0e4588b599014ad1eb712e2cd261bd1ea96691d2172925a93a671112f27e769387b982a17fc844791d4865e214c1535037f81457935942c193895bfdef1925a87c4c4ceaaa48cd476a23351d9088899b333dcafa5f21a287d07360a865a49ca4cb497a4e4bdff21a6c1c1ae769ba5a998d393bed1aa5)
(br 140
(k 9 15 0xa11629511a7e8c14e82c4da48dfa952464b9829d84a1c3051a22ca71953a4a846ac408746a2d629507749e1253a76aa254589828d275f624c27e76951f684a7429e3a8d628b135449df68d08b4262a60a1d42ff1521031d5081b6128ea858a0d2b122aa29234ee134d1234ad626abf52a4750929c41d3e58bed3a2dc8f314a118a509bc629428b11e508a16aa9c93bed1aaf1620f65989bdbd3efd4a83c902a112a1831d3f5029f62884c2c22dfe4512e4798a3fdf69f05f41d422475d7d92f59ac53a304a116e6090750ccc7f8c11ff1541d424558a8b20e21c7b7f92724eff4fbed1ab918a5093b0ca8f314a14686b31480a3ca18e83069e284184d650b06da8d29eaf8a1978a13066f1d3792f1fb4f15e4f95d34e5f272423dcd33689f7e8a18e984369fa28480a063a6f9293726f1d44ca5a56ff23b2505098b5da3853542ff49837cadee1b4fd06f50a362b4f09ba844de9f5d4693a4ad378eccd16121979fe652669508d4849d3289da4f4d4a92127693d349d2cd548f07ea04b13292f2c52ab311e45847c9cff3d893d349d9786f4f87e93a818e8474ce3fd0349e9a814451ac512753493bf5624bd394ec3cc9d3e18442903278e87e99c9b9b4579bc338d68546a854e4749512b4edff5506d2765eb3093bf50258a3c60b1427e6e24e5e24e6da68b17e88b2063aa1849332674f4ec468afce6464d5219dbfc4f9629288d5089f2354d90c9df6a5)
(br 128
(k 8 12 0x12b7fa7c579fe8ea841f53eb912d3ea3a25e95a4f1d23a2a4fb2d7fa643fc858ff69a4eaf3e853bfcaf8e8939f51d50b5425691a0e7d8988f12183907304790fa9793a7d724bc3e98b2b2cd2315290c1c6a83bd55610a72666b4f9184f96e4cc860f275792f25a9cc8c264fb60a0f2718a49cfb2b7fa74968af9594f998a7c748ecadee1534f25b1329e524a8a56a49bd8b1d978a7c7427e6b2318aa7cbc62cadfe14e7dc84539f73525e2bd572529e4950b27e572d14f516571d93a9425c95a0e7d24e794f853e465056727166858972cd6e5049f2ad8b2b0d63e92f599f7214e92b24f4f25624f3383a7c10e40abe4ed5509273fc4993b4f11e4badc4ce0e4cd2723e9e9f548b70a18385b98a6fa7a573325e4be57253ed4acd)
(br 146
(k 9 16 0x2ccaf16ecd0b7908af40a7420ecd485323353ea90548fb859bd024dc69cbc97cec9793f2790a94274fe578335134994b0b28295adc81a567cbf449a0e52c9cf2184fb0499fd6683c9d06424af276a79f640e4ea569ac43e834e46b108758ace122c47d86f3ec1cb35784bd2796c2c8593efd1279793e1bd0f27caf85c844fc4453c32cec41cfb2769ac54a951521f4cd4c8f93083ec4c3552a25556af13e3d8fd4b47949ec2a5049c827b5069e1ecee2ae5683b350219a529ec5299a9f88b143366e14f09282cd97a4e295231eef949e9e21caf3349390e3555e3ec4990f2766acc2dd6223caf85a9453c85cbd4af9328b312197a943f95e2bd4b27959272b23e94b4e63a13b2193abc4ae5a8ea4ea50fe27e56cd83a84509414853a0879e4655986548d0750b346987b7ea54818fd34d2a166b734eba2cd0790a756231440b349d48c90976334f3074f94f43c28f2187c2d1d11e116d387ac442cd35890949ec220e7d1a69d90cbca7a0e1bca195a7d4ab9)
(k 9 16 0x216a525a2951ab11fe978669fcaf9387ebe53549e9e48d414551d4d497a3af93293942485c55279590943c25f09859fa6108b48cf90a7cb5ff1532a3692a11093b8af4d69e474af958972c44d4fd45a12a52bec21fa7d1fa8b19a7ec2692b924e979395453511b49919491fe97d062a22c9910e46aad8211649c3ca09832f7c91d2cd234548aa844752f49d669192346d442350e4988d55b048aa5e22d232831546cd4204992863a285aa4551b490813054a0f27d335323f542183153351af9a787f22d1524e558deb3222a50fe45b0656c5085a942cd233fb3484b143f53eb9b082bcee5cd5427d722bc9f13f3562d864e062d2e5b130bba49154b58b232829a8a527d73277f8c54543165b13212509724252d4558a99c8c21c9f5c89d14aab2bc6aa6a7f22a48d159a94a9f62c9e9efb034d62549f5fe242d50fa485234b5f6b15783fe428d34c7dc2d4a13a46abc93a267f9f4a5137506431d08589f93cce42cd089a355e03f9768d969f5fe4b50b2354a2bc85a94242557f8a8a9d4a2dd2f42d5e8d8e8fb07f5787f27d762eebe8d13ea966d254249d3324e0b12ecfa8d3ed33b6c848e88593369a94fa2844a9428b22a3dd15a794f2436d999f490bed1a27c2c49f99add9b495c89ca9d332663fcaf93d048988d4a59a5554d5449bbdd398ebe58b07)))))
(br 126
(br 137
(k 8 13 0x1aafb2923466a7ccdc14a295f337508b1354a38d54762ea58c8b32c48b96f9b84e96c8ba3a95f68f1a22e41bd1ea58c88b24687137529f28f0d5304f99ba467f11d528b36a9091f4a57c9bd42142b30feb10bb4391e37a95f74f0de1aa6f8c92714e2d9168d9194f14b277d8314a19396d56af0a72f88b2d898a94de2ec4a95a68a2c458c6a791852a2ab13551d08722cb637cb44594f235086896c8b9313142293aa55393126ac168d2d56ff02ea84a5aae3a2bc7d3342e99a68c74335a33546898a342b519ae8a150e4a2869f1d529250a14596610b5198919528a0c64af8ad756250428672a0b15190ab44abb316a88d28445b149ab4462837d3d4268c744991a688b1314d53e94b51d5152cc5f30f)
(k 9 16 0xb10d358ae49189f55b34588694a99a334b191bfc2855e8e84fa8423ac5578950d18ea859aab408873ddf22524f82b4f75985cc457844cc61eab14f2167bc3e62d321e3dccd8592b29e43e9653e6ef78e88bbddf2a1528b92b4d140ca0a54688a7819e421ccd68aac256121f49552852a555e45c4ac3caf5cb4c878958ba061295069f172988a8a569d755a0669fd6652d3caf9588e923a0b35a211740e9ea52bdf2a158c9445d4a29f2329727438a121257c9c4f9aaa7909142af93c8d9a1a71d1a7177bc0423445e229f5c853b144e98a4ac451d15a5c95d143173450e3448b29d2a8d14ed57f90f4ac8792b50dff5d256a4862bfeba49c3c98245bfd2aa7494a6a2249cff4697757d4d4f8ff6aa3b175285cc0c52c9c29aa3a2e2a22d2a5789584834d2a50a9d094954a3442854ea581c3c14a4ad0e6293898a14a5256460955591a29542a78188b1640ee2fd2d165395641cc42f94aa195bfc7f95e2e4be5098213a4aae5660be3fcd647a34d320626f1dc18ff0db1da5a854b175891122e20656256ff2bd571d060c5c50cadfe8d09896695878b38b847ae4af09598942ff95ac48e94ea394d4968618b4d4766e2528d14394ac40df4fa5c762e34c2d9a626250c74df4f0deaf0592d8a3b155616d42ff95a95ef1910b8791749d5e15e22a8d5ccd445d375cc453e255aa22e9f2624c54f0f1274f95e24e6b2ee9e87216888358a69f2be4e53c60c9e2e27ca72630b87a554a1258492502352ab9888ad4647752cc61e294c11594a94b0924a8cabe4f5d22a4964f175887f4950b444294b192c3c0ad4c4f6ab14a8f8791542d5e3543da96132721e2c51e14a8722e9e50d4f57c5d9afb))
(br 102
(br 125
(k 8 14 0x93c2c15692a764ed51a218a509124c47b42d5b354c862a6a7b0689ee1f0b52885a94859373fc95624b5250b30e2ab4e94a4a89521c9756c9c294b12ae4f490599c52a21eb34487156cd5ab090d1909319a84c96252ab50107f569522630f12346d3d565883daa447a350b52b442354a8bb165a23caf14a4c839ab5570f92c444868a2430f9a868c442a69e57c1ca795a68c5c42d4a135aaa64a512e48aad5a0992466a4d51aab216a568c3e5af908f528ff53d5649c939278bdbc2b53223c449ed4a23d6255c3c1627fa5956ff1522ed3223c4698a8752949589170e63fded3355d3e5a0ff2724e9abfe120a562a6b4f26aff4589526688a34929355690b50a643e6660874a913210e6a185a9449d0b50ac55f15)
(k 9 14 0xbb12a5c98a8b262628bb4cc7d15ec57cc1c5b94a4f89f88b442132f898d126268c4493a3b09838a922ab72943f88eab64ed58096f0a556cbc2aaf9485115685f49c84d7e630714a0d6a57c89f29622d11524cd275b909152d152c065a9713592891cd491c948ec1d3224e13e552567f9ba47255884965f0b0f237b152724e21d8b2321662cdd4a45d2726a979357fc4c2358a85a4f070a7a64fe3164b238a843a4e49c95c2e5aa50af204fe93b5602a1059d3e5a27c4d4ff4f3fe124c4c5056d05ff151ee62be43166e57838a543fa843fb169f092227c92d424f9a79fed1899270d513a256b1509327f0da9f9bc245b98a18a9926259b44fe2555e1ac4a879569a3270db374fc464a3e4d53fc84a3b2713a44d555481fd3b131aa79568d5508549424e90a1672740c74f96292524659c9da34107fa9612294f9378a568cb602ab296aaa92525552b68224c316826fa7862d0452ac4d51314c92f529ab35848890ee4bab44790949b142ae6ad17c8267555b8990b796cce6225ab76898af90f6295555b98b092524c8af99c560e264a50993b902ab26a4c9ab6d1626a94a24ca1a96166516fa1a663466a50e167b0731634996852932a12c4449332157c541a2814f9622dc68aa4c54c82058b4f0c5418553dab43da462566259b455609f1ecab2714a2549f24e6259c2c81aba265a2b73cc464b0f))
(br 106
(k 9 14 0x10f10f53d4a14e8d7fc6453e26fb21e3fc21f3556c4cb17d844d4290962a515aff8ca2c8c893bec7dbfd0e2b47f916a111246942a51525095a55a46260529235d7dab47f94aa158cb41ad3121c8cc84569271270713efb3eac54a24c90ab48c9490fa56cc5f6b17fb4c6283790ec514e93d2542292a18381327d90962d310f89a4ea19288f10ead2943fd0ea111697a4243a3632af1f64b60e4bc96c5d0f1ee96c1e6242d1724296c1d5e1f6509f43dcaf508f72bd8a8d0489bc8b878ab2828d90846abe2aad89be489a62628c518a9a87b909e64a2b424297d253156c9d2e12735a4493ac416652ab64f212621858af7087d0cb713558ab2bc308c52252290a940c2a5908f74bd22ad073263279689113ea5568919dc8aa63273eac44892a25aa6a555e2922948b24e627d03da6a5a95588979cc48932528dea72425552aaf25e9756c1da609f56c9c2b6ba83a1e29a96d264e506ce950ad0dec5a785dcd4c587c4ca78fa12b0f1964a49d0f3fd5a10753e5a9522a5364e7da4ac5f60ab57a7412a7b25caf12a4b9a459a1e42ad0ad3085d93b1340840cb49d08ba6ab642a50da4e89323cca07952a2c87568832acaa840cdb4d52b4d2ab18cc243ca2649c57c4d8a15644cff49d425d2122864e7991849c9744e3aa514a49d5e9d08b52828516a5358ff116a53c9134bcff49d0ead8c84392747522ab09f90935475ee48c9f7fab49391749d0eaf69852c9c939277fa1c22dfe23c9d93c4df701)
(br 98
(k 9 14 0x4bc97c3eba0ab89d7489c9cbb968899567da74489427da26ad9aa641432fae89112b2b6baa1ac891284c10fb489829d1f61ada66092f27d42ad9a869a444bcfbae92f5d9594be4ea12ba4be4ec196a9449e463fd135587b8fb89cb43c8f716687849237f8fb89cd5323ec4bd4244cf78c9277dcd43dd139acb54b01057a7d2a7b9a60a92053a5352aaf2955613e52bec295eed30af29696495197b8f7283270ad34d2e26ab08b3ed2a7b8ab49e268d9a82951a55c4c55a272b15e3ed0e55846696874f83fe32873dc2bc2fa44a5a7c4d1b1796c442947ba3487ab6261e481b4c69bdc34e5e7babd130fa4455a53cad50c264af90f9ac8d38085cd3df64044c94afb15669852aacd3808a57dd664e2651912d4693252bedfe1077fa64465824455642c4fb05a642d42a514ab388b142af306322960e8d4a89906f174e63590148d1943a944c87c9cc6d11683b053152b4cae8ff9aa0e8d9784bd16ad0919acb4978ab3ee16a50a51f61ef92626083eccea12452d142af10f459f6c19494f5248c88756d768222caf15ac17ca36271508ca6ea526e5c95e2bc5da2a8b21e9b9cd4a5d50852942f90499f27350c951908b8ca0e6b6980dea52662aa12ac3e94b2834f37850a2c37a9df30f898b344d070de7fa844786320e7c9cd4ed30a5acd073e61e41cf950adc8c88f11e539cc87a329ba2d421bc7314f8ca2c8ca3da6a514f4493144c4691934cadfe2342864a89a255e13a8115e39884c64ee37a248d52aadef1d)
(br 138
(br 86
(k 9 14 0x1211217d92e69c447dbe43ed2f5788c9f6ff358379f6af4a822dfefb43a3410f4f8490f89890bec8e91b137faac469f208d7fb4c5091946abe42216a1474f90fa579168d89adc92a0234c50555285a67dabe423ec485f6ff1557dabd2a25b010af938b3cd5217fbed0e1567d9427f097a5c8d244fe3fd2f2350f2d10e8b21e2347f21d4221c6f7dabe26990a15b87d469074051313e405f285a1c97a5c5b9feab2268d968235171387860a5485c4c304a115f29ae88b14f45a866b2f08d578a18ff28a3517218c893abcff11a15e8d42e6a7cc4c8c89f2be16444c146a544f89da8699a351610f1910f0b0f6254e643a355f217d835a8531097a2d82951124bc7da34e63d90f3fd162bd2f27d07276fb3ec85a6a50ff458979274f90716f133f9ff2d509133fd563048996e8b8790940e3214f8498290c9c424a593a7c4898245c3c938609175d38a42ff7d89f53d2f2e45390f45885276a7a2d3ea52327d8a5a8e8b90bfda6b1)
(k 9 13 0xb926a5ba4ea14945ba4e24e5d8ec0425497c052e12789a24955591312597a0f0b2dc83a34899632750cb4a49122e45091b49a7849e4288a2458d3e4a2dc93a8425692256628d83c3c2c4af142484fa4aa7e4e878991b41f642af0a757ab6b3d8458a432b9789792f7ca845c86d5094d3eac69e08b5c89322d42b10a1469551272be5e7fd2cfb2112946a5a21e57ac457a869a9583b4c5552524258d261e1ec46a1dfe1624f95f271a6484872c4caffb090b242d324e7f92a89cb4446aa9892da495e8d4485789596aa43052a58b4c445722c6924c51144a369e34c8d42c29c8b6991ab114d93c860efb12f509255887da2427e42588af97a8484a1e7fa0e938677da543edfe2865e285626da684d53efb44c508c1286bb2f10e458ca1b542b19684aca46f087ac435b052a12937d3d428b21e7f887ac516254b14855ea711621d5e608a7a8f5d21f35898176770f49e4258bed1b19))
(k 9 15 0xaf15649df6a50950551b479989277d897a456621d43354c8d31437b94390c3c4dcde49d5f0b061aca7c4888b27c87508a72bc93a7da72f528ab43cd33ec7d8c25dc8c97a1eb31420e6a722c9f69a94a78d39795d87ca48c83ea7c91698915590f27c1ad3ea53c83994ad350d35630912744cb155858b4c438b148aacfe2c4991320e62cd063dc9d62910d34596eb90ab399160475994e7912a90aacd33da961e1a645df6991f6698fb34e16a5578419a641df6af2667da320f70f3ecf2b910b3d94e7d9a6a54fc4489a120fe5bc26d244c1227f9bc25560b79fe6f092bdf6f9125509f28083ea85010fad11fe6b4f8ff0329a48d5b8ff5153307065285a62665b01908ff12f2d11a37c3c2bd4225e5a87adc87aae2615ea1262d31a64961e23632b710144d2b4c5fe207352149b87fa7a1f2548aadee424ff15b5b90f46849cff09509551430969c1c55c4c3290b1903ec254221e3fa45562445087b1426d3ec25a72558893a5e7fc84445a6b125a4261e978a706b3dd5af90d629d0f58b451a2c4f715584ab4b905d9088b0fa935892f35b45a62dc498be57b4c358b13dc6b698932c46b93c25430724e3593714f0f589354ddee1430f558d12b67ca84346c6ad9f26b15a3e8a224cca0f997a2d42b1172569113294f3e542f769c9412ead3465a11aad11a5ba84d187c4c4be5a49c93cb45ba4e6b508ff152f755c041cd42292a18084b96356da7093595d45cd143e2623c8b2baa71277fa1ed114e3fcd6d312540a85623fd4f4c4b306f5b9528929e9891ed326e23e9e8d29e17696a17bc654b1d))))))))
(br 129
(br 127
(br 122
(k 9 14 0x16a68aac4a62e2c63245cd6a510f34d4a264c3559191473dc3d63310a94c90f588ce43e2f1525e53e46182999390f060b0c8b82c6498931294c1aea83219b84851b230b12b9770f4662e9f26e98846d04b53262e0b12ed4a60c5c304a59ba2c47ad632324649a72f8a860ac45896a3e9fc1a6d1559ac59c8d1f6929891911b354c69ebb91a1c28248e52cd1168aac4ae475311324f5375a84e9a67e9f68323454fe11e43b4cb19a659d3145c8d76b72962c56a16b1d0679b8dea524e4658ac18283598a52e63190a997c559208e2fc9c93a428a9fc8ca9e4c4c159e4e46460c165629490b066e67559214f54f0a7dbcc518a7e9f4f22dd3a7f14a5896a0b1a79fd6f469190d6fd64a2ca4a7a9b8b14169e095275566491b27162fdb399e46264588b52a2a5a6a2a8f1829c927162fda0aa22353d4de427d1353c95182b145449d22d1a648c94a86732445a356230c288619469aa515d9aa64c913e459a2b13ccc61ea72426492b0b74e94f1d828a714f278c8a7a1c4e96745adc358c923516a79189e8b198898ac686b71393e94798a9e1ecf)
(br 140
(k 9 15 0x29c348a75293752d86f71514c6233d067c9d1729d4a13e5b8a153a9422d4eb5588b531493a3e95a95ef1d14d909625350e4799ed516e3248d538919418fd5c2354f479084790e5b88b53a342868b5b88b53ab56230ca7504ab90e53a9aa52122dca756ac445b567b1522e0f3474788f678cf5b9374383154a79142648ad46a2d4e30ccf26267c445c8b92b4a13450e5445c95a8b284d64aa345ba6e27e2e2ac4890288a34244f2c50aa94a854e1ac65314a125586a50c322d725db567a27c870a120d3e47a94c114220ca14f96e28f154794f50d9e8b1154788d67b0c21e462749567b445299206b98a2d1a558950cea550a9d62fd16a559860d130ea2a38b530e9b2729af752a2a47c91867529828fcdc5d8c161c9d3e13a68916b922a47e46b11fa22d3a4688d2c435a3ea536b043451faba8ebb1433551e14a8d2c4d58f8b135542b54388722c2c5a25a8b17b8c30b6b593a3d9e11a8ead4c34241728d68a132323f1511a2d48b4eb3c204a127cb18491d2856a47c9eac433937459ee8d6891f61a956e25691d3c238a52748d55d0c5092a30c50bf54a2a4509545d93745a951b4924e95848e9e9ba95422aca8d3d378f860a9b09156a5a19b411a71344a12a69e29a60aae871d0a588852a3c8d5092315d5453aa54088160b154f05)
(k 8 14 0xb7162a75ac74588c188bf4a69ee29af75b8c348c4cb04a1a954e1ee8f14245a9c2c54a22d1ab767c144852f648a196e7911ac116e56b4e821578b94f354e4ab96e69d064628443858a1c9f8b852a848d2c54e68c8c8b9a2d3325fa29cc322ab1294cf0c14c846d451d539354dd86454c1a08c329c8a9846194e29cce7ba34cfa4a844494a91a2a3065213e5ba64a6b0c5298291a9ea2c52424549f30e92a0ae45593e589425b9ee2dda616eb113acf948a14568229cc314f53c8c6194ecfa8cf4538b72aca493da89a6a5a6817654a36a2a708d43ade465351d3f47e9295051a87608938ce8f11a58a1ca767b460b1f)))
(br 103
(br 106
(k 7 11 0xf7186848f78ec05070972d602202fd5ca127a81e5094f92f01035d9d2ef593c8c5684bb0e7a83a4a544b11434ca4a61c85eb0f0b52a44ba858623c9f21c67186975c884a1c509625c952f713a10e9d1fd43279292708d4fae4b17ac1449d4a1e4b523a20c59c8e9e8b5c8971bc5c96658a2dea13ea91212a4952868e8b28e479518f9429711a5a92e50a758649e1319)
(br 92
(k 8 13 0x29452c74fd16ef505ba963aa11153f4a7bd51623af568a3426a94a962a1a261a4f1108b41ac5fa2c5ea0d14e916b108b25c479b4a952bde3b1924a46445c1c4bab62a14b31059a04a53c8d1232c34b91a951a22563292ac5fa294344ba50c8d58c7461cd5eb0f22a14a21d3a22d2ef59490910e4bc066a20e9394352def258888322c8f0a5234d62a4ba9708f8cbde3ab516e49d1e2352e22c3ea8449d0e2a5eeb5058c9d0624e6721cb750a764a53c42447d3d3a53d1a2a63af710e479064b8fd4a84b91ed14688f25d6a12a54a3c3d906b34ec9e321824ea7c3e9a26711a234fd3c8fd235824ea1c689524eadcac8c15a8a9618fd23452c75a2978f861cd45ac9cb70a54bc746196a116a525da28d08d9aa325b96a61a75eb05)
(k 9 14 0x3d44be12465eab504bad64e4be1216b277ac140c33d5628d1114bab48e8f71628b418fd4752ea58c8ad3f45b96212ab32c502f564841d167bc74808f78cb0c4bce64790b3ec2422a8ca3c7d588b77c92711a3ea0592f55a852986152c32a2339514ba963ed11860c2589a34347c8110b4b9528f52c6424ea75a88d1f562f582d142b5198e820e8750c948ea7a3eb4449592ad8489512b1908fbf4379f52a4d51b050a91eea1928a98cad58648d0521e8ec1c0ce4291d4b9831f82b449787314258adc39a9e1e8388ec15ef251664792e2b461bf662234fd938aba4f053de3b195288d163190955886198cb718668a354b050951f4fd5995a4248b29d62c912e50d19a3a0e27b0993ad5eb29087a4ec35a8a1324535358ca46535352de96b5848929a2b51ef198e90f32452843a344aa5d87197e84bb0c544fa53a3a29c59bdc598b12cd072724eb78481ecce5390ea161c948e9278487b90e5b0a98fa5d87198291d16e2c4b75a8b52c51b232421865ad1d631914390a3229e6b0f16e5a9862d45ba8eb147820616b72a25bac4fa29c53c9cb759c15ea9d)))
(br 123
(k 9 15 0x11d0c50b366a3e6e29e30e6e7f05c932b32969e8f5a88f69c94334a6b543e9aa2e4c517262b55a71d838599fc6aa3c528a594847a966aa11350ff5959a0e444b13469a314b727a889fe96b50de589565b98a16f075a81cd4f2f23a2d65e8f5288f6ab4e4b091378f89ec7d096a9355048fad59a8e8ad354a530c2126d6295aab2224388f056d8d367f15a88a1e6e52c444ff376188f8ead48e88f136ab629372ac97a6e8f529aad392be43f91e3e63e47daa4d49ac443e51e30cff250fe47c74515865c99a53c83c7c8f8e84dc1c66be5ab415a88fb0c0fe978492112f1f61b55921571d0b923e3ab508f9fd5647b1423e975696a23d72d569c042e4b14795a0df4f29a8f528c90dea523ec32dc4681226942e13350f68591b4d52a3d8a0de295574f1455b94552c7c5b96a58d1f0ab8b94537d3d4a8f8ec64296126688f5c847b543169eab16e2a5aa23d56891370c39b9574f3f8819785b90f091565bae42dd62cd47acc18a5a9426f29e167639b9fc509628f84894a863af9137378b92cc9b93aa79787ccdca88d1a6c9c3e44ec2d0e37d3c346d2a8cbd1ea5928a50c1142a5a79bc2dcb1848b35c846da4234b193d34a7c754a8f8c9194f4d11519294d8c8c19e9ec29e32535a28d29ab10c1378c1408f95b93d4a54552c742dc872d87c9fe6e294a908d60994d53783f12a6f0a9449fc4f4da875583692b3d153190a539b452ec30a5112b39296109955d458a166872dc599f28f68b344392e564a0ab28760ae63f05)
(br 91
(br 143
(k 8 13 0x45498a4a2941b51ec32e62a30d4d4a448e62f97e9e4504c3282b98a8f91a22e64664d65fa871450f25099269c942b53d8793750a3220da6a57e8919a6b98aac4928b19e8b18c88d58ca6b4da213d94a848cac43992e23da6d11a23393a9b8e894cf432cdc2a4e63f8a52352f510fa529290195f33db1cdeb23468a7914a5993d4652e9d61892a9425cca505127d0f25053a4bb0c2352e12f6334d4ad15cc14194d12d9064cd410ced14d8629a2f911a2649b3463a544a88fe33cf4d17cc8c599f28ad05560a23c91b314a44ca825057315157989a24f498b0c9eb46c6f98788a9e56a26ea0a24a8b148a92591ae47ca3aa2937166919f329b18469cc46d04651321951aaba8b460acd)
(k 9 14 0x474f533433492ad4afbd6823e4212f95a92ef59b8f54744695f61a3b3d0a6bd51d52ac6328f19a465869f13d8088894d84cde4a166ab6682828e9629d91c84559095ab35ea09d59c9429ea2266122cd3af582884a328ecf43d56a8cac4a096acd21625d86295a25892510934d4b190da549a2f5b4822452b46df2518629d4b1921658bd69b054785c94a505eb210d3929eab13341f4d34e97211e4ea94b98c88f14e9d212b97ac153f2724a316128e8977a87ccdd9a4749b87d5a98a324c52424de7aa5ad53b090ba4dc9d4384ead4c958bd4cd3f91912e9d0c533666b918a7a99b374fc1c14a2953b27928b98a86193156c9483856ae6631524e222b91f33798bf4f2053a673152bf45ca322e6631524e4c54b948a512950662fd9b89d262ad296545599bbf5732558829d3a5366e8ea944ea4e2ccaca966ec326e59a46b982898d2c415734314d8891116729506c64ecdc9b8fe14d52e4b11454f24ec1d9a4f54128650e0a50d3166aac6688b235624f52582ae49283e95ac923662668a6c960a2aaf928f3190cddeb0f))
(br 131
(k 9 13 0x9d64c243e5a693a9469884b4d62222d35292725f0964ab449c2752b096487ccbd4a43d86424848d37ca942866e87b0e7ac50a5698d315a469870f94c542c6462c56a0dead102c523e204d197a9497a3eb16990f25e5892f52b4e531d13a6296a4bc494fe3155197cdd9221c7f18a569bc13d27cdd2997a9494a5ec969890856b249d9898b3787bd40ded3a296a47d861172a4d32ecbc6b5288ca944a89534c61aa65f29119152acc3d4ab98a93713a649fc2d5272a4d34c835a34a914e35b4d4a2a269a132964cbc9bc3dea4749ba4f091217aa120d73d8e9bc49e028aa3a08b3e8871a66f35ab4b37a83fab4b92ec5255a6b2ce132f02368261c85eb0f115465869392f8ec7daa9711a50a322228ea358a18b0f7a850cdd9a3d47a8a58ca0c7aa5c2326b3358a8d4e87aac41e4a1aca943ca2a628792668d66c448f8a119a8d5dc7572093c85ea234c519a9b2829ec9e0284c8c2a32524e9b9279ec85ea3162b0f04b8f26122d7214b3d6189784c65aa9f)
(br 135
(k 9 15 0x12546493bd49393647d8624f1f66893a649384c59b0b8bd3deaab2327a9052228ec64888cd2756652c94f5938830f28b4644d4f24690645bd62eb911223a7d9e90593927929272e4c38c85469f1727a296861ee9f277ab54669fa1868926e0a0b9aca6aa50b90eecd5985099c7752c144158a568d35285a5667966c464a17252bf63220413b0b9a91a58cc490be44da9e8b8b14166661b044166624e6196e16a57acdc1e67a8e8b93562a30c34468a74c161a55fa1512744492ac19eb0ca093616a61b067ab911a5287ed658619cc18eb460a252a51724c5864c54a294c34abf51d356322674926642ecf310e2468ff3d16a68d0c4750230e0a414951865d4696718268d0c8f52ae42746494ac14a85595b31187193c9515060a186c115a60986f990cdc1e505a883ea6e7f15a5ca36828c8569f430cfeb390b55ea9703cbe58a15a46ca62a1f2ab23425556b17e9252531512a23d62fd52825556156954f92558bf4254478e6b17e92582a964e1a292c14b11054c96209d82c951952ca63a0799eb15151f29a9629e8214a5314f2086609bc574acf652fd0fd346b25356ba89824ec1420b2726d4a2229b1433d6293d345297e890943050f3114ec948a8796285892b297ec658630c990c6a523414f9aa663167a6f23c9e4f525485273f86291a3b338e62634b08d6188ca058b332cf270fe4cc69cf5272351e4f5354158a14b3d1a28d2c4469a69598d3efaab14d162a53e51e544c10d390be4fa464c13e58a1a60e6ad2766a991864a8c32ea34484ce30ce61e48d31a943c9a6c914a559922951ab198cddeaa7)
(k 9 15 0x61bf4d52864c69ecd09d19aa9a7c946a8b95688d4f4ad66c7cafa66a184c535669e48da7bd47e8f93f47ea864a282c37acdc2e62a7e862a748a98ab924e84b54a4a623f531a789d13aa7b567acd8084f4fd50ae47e8f22e4d550b364a152629fa1c4fd3caac3358a8d7ac8c5287921e0229ea58fb4c495724744aae4c37e91124498966c32558a069c467ac515f34e8aa6bf42e5631d5288d2949194ab17a8a6a6a7aa1c9e9663f53d91ae425cb39ab0c12e6b4390124e61a067a5153d5364222cd328562a56ac644dd8a7ea3a2acc961a4e474978f9a7a4ea5698a593ac948c2753ed3043b4e9eab808a7a944453e27d4a040a754b3d61b1453d86fd14a58c763223d2325c52ad419c976191a938a0a33574dd3e162a0c9c58c6458a3430c8d3e4f2c5a7aac315561ac733794b4a53797b25ea18aab11569a64568fd69ac4254b17e89562a3462b2418af904393c677c93afd919298c84f9f25891afd9ba94234b1142a514b19325fa0aa6285f3491aab11a9734e0b2715a52a5e09b55c8cd35892918a60aac9d127598c53053aa582c744f66e454fd6482533d5592efd8c8ab49d45564a51564b86291aabb5d440e7594a93752b0429ea2cd4c92949294d3067b595593d4652e9d82b0e3ea7)))))))
(br 124
(br 123
(br 106
(k 8 11 0x13127a98c3c2a44f54d4b952ad98c84a0895a5e5a33429e7ac30c35395e63878a0b1431b0ccd82866d042a6632d8bc7c549a64b4b534e0e2d450cb48b91ed3858c5284908cf50b0e0a256ab34cb584c9469857c16420c74118666c163e046abe8ac934e2f012561fd1616c4dd5f2dd0457d2d5620252d5b350cfa5c956a1fb310af319212bcee2bcad45cf61e2345795b3518afd07eaad0a2b5164e54b57cf59313)
(br 85
(k 8 11 0x22f5f0ee2a62282856c2656314a52b61625aa58bd3c9696a3f52a45d4241454caca0c5d8aaf22223caf8e91d958c51a71d062a3e82cd8bc049b84e58a18b4166d3c5a8ad669097e8872cd8b372d82955a4056b1d1319a931476022dc7f56b343f9318791efd027b176696d1e3f9254ad5ec5a5c4c8288bcf58a7e89b8a987b1430e1efd9889c95d4f66ec53f6263146294a5aacc4054b2d2929ec143995d4d8c359cde3a3f4a0cf52d16a1bcb587a5aad20b012629b838cd60a5ed174acb3a0b159b1f)
(k 9 16 0x66a0b3d19a83a26d10af9682ca863eade9725105528a566857c744b9f44ad6ecd5ac0466866a64afa5913649a6c516e404d152892ac4a525652b15a66482bd4a16ea58ec060a731524248d58868a4ab17e99a23b312851f1a650c948fb454a125848a11be3a618d3256a152992a7628c91dc87a2c12637a84c984cad5a2c43c9a29332416a8792a943163a30d2f0f0a53192e43c7c5288ea4aa533586345255a92d227351431d4955a23e89a3aa7629bc2b466b4456c9562105315671f495867f11d10f255682a587251531d5ab3cca33489ad426ac3528a5334fd59cf4588a58284b94b2d5a8b50feb366b44109438fe67ac60a21ca519e3fb0d6b250b5618b34392530d13142529871d53b15033709ec1441586fd0b32be1e2056acd4a8a5adcd309b8ead461a3a18652c7e7b0514a41586fd508549fa5acdd2d23e47626304a19e8cd1ce630f5680fac3838c38fc142b4b12cc9eade1e2568fadc41cfe8fac60a2941be9e87a3eb75ab35a215a6f1fc54b3c508c316257c252a4bd1f1bc52cfa50abd4b0523a3291d4087d1431d30884d2d9eb516e5a8a152b4e4b2921e509a6050c4d923456285057a8562950a1898a198885b4e4aa57e880a4aaf0d12847eac64b0914292a031d8291312d84b45012224b4506174552d5e0fb4b8991133c8584c944d89ba849bc464a53c9b80c756a4242d4a99bc74a5a0a87adc87830a851f4060a69a9457a123f53d2974589b258a0d152adc9898a68c3c1631f68a030526a2658a13382a5b1f6892d80ad59a8f)))
(br 135
(br 106
(k 8 12 0x5042be272114a61a0e1f4af89a845790561a120a545a9c22d422b682af89b1425521539374853e41d5e13f330955392f633ed07618568c32b5669720e9f28283abd9a33c28522a7115142a52454e8b242505214a98a41cb320e8b50abe273d0a530cba13d3f54e4f83daecad4ba942a49ea0e9796b0d2a1fa62a9d090a113dababa8d53a2e2611a9f0fa2cce22a4b34482a5f72d56a5d9b31044d5f2f18b23a085755f4105f25c48a9cafa0c8e6a2bccd07da5cb32be5e82d442f95656850d86569fd6653cb357d065a2b46491a2eca91529796a542b4b308f96aa52e4d4a92353ecd988b311aaf0a75d8699c47d57966990af6991aa50713b8554e2971e59e5051aad1164f95b5555e2b48d53aa642f5)
(br 148
(k 8 12 0xb3829bd4ea50a52de7a05999d4aa77ecc48298a53d3d7eb0c9e860a9cb7629a216a52a9c59add631d061cf4af4a8b7628504de97166b756859adda2cd1a253cad8a8142732967b0930c2aca52067aaf62beca49a2174b12dc908b758a94509a2b58e8216125295e5b9873d628a11627d3145098a68a945bb0c29eb76289768c760a2a462abc4c4915698a1dcb368add9b070a116ed18e88ea844d8fad15a93d08b468faa48b79ea84528a5468fad18286794e1f4932952f51126a9116b711a4b88b538b35bc555a12e4f55e9515e2cc775bab42cd6ed16681427161956af071378c60df1d10b3d59916a716611a7145add8b13)
(k 9 15 0xb712d4aa5c2b44b6b2d14b85665ad15bb348499afb03367ab34bc4c27cb34b93327b235392d4856e18b3329f2d16e62cf62ef507eb44adac84cd2e9531662314ad344b18e85692d68a5c08d32cb5a2b7668c522e22f434bb35f60fd2b468b352e5bacc52893669de2611a9f19a2548d3355e7713191846a7b679983c98367a1a5c2cc3cb164620ac599a9c16b439092d0ee46cc59ab728642cc51a28d3c931484af1532d4a93d11f3329f2d4844291a2dd233166c5deb7d097848956185d2c5131a647cba14ed35888b89a94589135691368ad63a47458a7aa51519a867cd5a22aca598a3b137e8c34751341c83846a2e2644d2b490b74cd4a618b1b0e3e424c114e5b91e8b89cf430c7e9831d8f842a9c7f14a6195659a5c8b89b460a4bca530d090c182c7418cb35391e186b33f818d4aa72dd17136285a837a943ba2eab5687e8fed12629e9a2c359a5c8b852a24ad1222154ad114ac559adc88a5a4f49ea229ab46c63160e9f6684db04a9117308a91fdf646ad448ab41bcfb3b88d8baac34d1dad8e689869aa4314871330c3ea7a56a3a73b39131a65498a73272548a94092f3998c57458a8aa4c58ba9c8491d0a71fe3b0544c2c88d3e9366193d234e721458c31864c4e6b125acd8badc39858a6ca725ece2dc39986b508d2dce6b145b3c62962344a76085898a5b2a53633479618c5234cd0c5334de40a6c4a99ac355a7c575161635119a9ec262e2d4b134e3a2acb72a4b516e4fb34458a92453eb196a3deb37)))
(br 87
(k 9 15 0x10545454a2ad51ab1303ec14fb1134091ac97a896bd5010c6409f56a1eab50f540c147abee522d42027d5a943056acbc18a7eb24fb99827b5782bf49e95b2d948b5254c527afd44d1d0b799823c7143ccd8a0e2b1cf497141b0a7b574ab355615a62c5427721808ad2462a27b5789b247e8abc4ccd8ac8c2b59b2d12a22aa7a7a8725ec64ac8a8a17ecf6ae13f3b33667056ac7c9294b3ee2a7e92f27b337a8950b169a022d4c97a9f4698d3a5bec9ea4a0facd808c92d490a35ea1fa46b24d3628cd11af51eb2d7da0418b4b5a8a5202b5296c50ba3e9154b51af56494b7da3e8a4b52344c69c945a95a62bec18a8d918478fab73156a48462d2df6f59491312d1a73d44942a512544ad43891ecd0d3928d38a890cf59a25b1f7ea54294cd99846ccd1e7dbd444e824f5a6404f54269627acd47466c04438469e67a2359af599b15564b4a29a7250b513321d2146b246293d21cfad3a299b0108fcf64248dfb1308d316466481851a8f96bd5ab1705ba1701234485a685a560a0fa5bc943ec056a20a415064b9a67d25a3ead4589528d7a8a38b38bbd4469eb232664cdeb050b7808b77aad454a16fb668b5234cd628aab34f5041c84fb0502c9132d242cd19a96a56aa217331bc85a5d4b3ead42556a2d4a53eb4c44521669177aa4afb1257d9a6c539850cb5051433305296e3bd551f96852a54a182a5c3d44cdeaad314de2a54afb12a295ea5098ad30a114996a560a25a69a548ea856a6687d12f4bcb41067d99c15230b2d30d323496aa666fb7a8cd62a065234c91c1466ca42858a69c94a898a69c243d60a334ad3d6a228a66c16162353d69c8448466c7c54accd34a8b342490b355a11a265a72108154acdea42cd350cb5ab07)
(k 9 14 0x8981ae5a8f7a8cd2acd54fc5c5b85aa34529217aaa65e4f8b51eaa90b325b5f7aade8a0b5669eb21425ab0711d44410e39cd4fd5696f099b91d455099782b6122b5fb3789b3c334d53d62e48cfb2dc7a88d6299a2a446a0ac56aa7e0e16b251055896af51093d56a82c1c2d446ac5eafb6786691d3360242c3553e8d186a97ac5c1527eb566220a6a8d17ed658641482cde3a2b445e6e34556b766c7c30e0a15b0b252a927dea2b446a16b513ea92dd9a1164fab4989eaa942dab070ad7d81530561b563e0fac12d442daaad7ab3d2f3325e8f832666f58b889843ad65ecf11314b4f192919f6a7378fb4f8668a7cb5eab51334b5eac93ed1f1719a1ea52994cd7d91d4846698b233ed1a202a51667db352e4bc7f1eacf5ac1e8a3f4296467dc5c5a9424b51e4b63eb708d23e58cfeb7918a57d842d4b2f47d2f07107569ea3d56a424f5829093d5f6cf9484ac8d3144c3f626485ea8487ac8cfb4fc5c8496a469097d8334f590a127f24222e59b365b1f4b8970cd9184ab34f5968cd3d6428d4fc1c82856c256a3d45a848cbd5b097db3daabb052c750916a53d4ab714a425aa9f8b81ce9a1fc68942739683e8e66486f52cf58b0914a0fab531428642a55383e942b52956f1d10912f52c854e07d4c9fd094856ef512129b0953b560ed3))))
(br 104
(br 130
(br 123
(k 9 14 0x10746b0c4595230d2ea50b7549622dd4a2843f92ea959b34588c1528b1668a71dc52a2c1fd9ab361cdc8485ba345494e95618b123e94add9a42c67ac43e8774b94ec312b37a1e12ec3679078fca4958de41d9e18c58cae3f45529cc2d45999eb1848971ec2573d6092759cbca6a5ab142c88a5229e4e16f1fa2a354a2cc2ccfeb108d8f846c1e52b766a0459c8b4ac2c4c63b96695c9d4a16a4196736a3242d2f95a9429656b1848959ec95cbcb70978d2b3c952b52ac44bd4a24e95a0d62b366a3c5a94a23497a947d9085ab3cc12869ea9a2848b9b8a90ee47a14a1a2cae9b65ea58c8b12945b8a72dcc35298e3e1ec8d0daa70fa47b3c4d8a553b0467ac4588a6a951ab795bfc12b66acd6211aa915307152b35b8b51361bd529514390a320dea995a359e0b669cbc95c2cc3242ae9114869a7d1664792b2568522cd3979873d10e478ee4651626c8b2dc8ca3e568d528959a48fadc2573d97a944a8fa2b27d52b0c83883a5f4549cee33d1f95a352eb9)
(br 135
(k 8 13 0x45b3c4f88b67ac44d93552b046694952adc2148b5289f66acc598c353854966c34b861d4466acc52a2d6e6509f22d4a10a548b645a944b63ecd59a3c116b729d4a116b78387ad45090c34754f670692c8fa8b679cc226b73e8972dccf4d8a712e5396e8d6190726cb310a3987d2cd16b7081458e6a716e142236cf3789a3e970b38fa3d4a18659a5c8388f5292e59add9b2903facd9a18259ad4a553811a85aa4eea52cd6e30c52c744f966cd2ce33567130e21672d4c91d4b582f54baac1031d2543f502cd2343e91ac323e3ea3a46a952e25c44885529dc1f4854bacc8b5b88b16623516a52545b8ee22d1a9b11a526263063e97678a925c939fa951f45555d9084b9165da3f57a48c1a0a345d8ce2831f0a0975132541cf22228d4bb353eb91825296e2a3296793547491a3b49504aa8b73ec85eaff)
(k 9 14 0x22611b2125b2b084ae4b7139b88710e84ae452b0e5ecf0e64bc6689346a7d72234a913eb796c1c0cd5ca7e0e41c54bec8e9ea41a467dca44f87d3f5622344d91ab17aa3a61cdc255fa2dca93e921464fb46ae59e14a2ad865b823486b94fc7c465025ca3e16d4699ab94fc1c528b5849ea234a923ea5619591dc7e91b4711d235ea8ccbcac8871f5cb3d2f3311d09f25d9ab78f8409fb1342444d2358bd490aae21c9799846a1c22d1a9797846cccfda3ae59e0813ec4c94bd425d6e4fb342359e2353e08b46b3c9f90ae60e534c12327dcbca699e60c7c404fb4650e539195bc8c918a913e8d97c1c8cc24466462c491a7e3efd7faec24248423c9796c756ea511a4cd4a4bae63e12f4516ef525e999335bae60e465013ec52c1c9da5e8fa7c2027d9da3eb7276979f7090b78fbf5fed301cd2ac1618c11564fa42d35291d0a530e3e97a5c528bb668cd234505454699a975ca7e0e17252b4c5592e4ae0e3d4328ab54b35667f156698ab2e42e59ab34bc7c4ada60f32b4b92b25c85b4d4a2c49759a3c25d9a528d347835a34a55ca7d6e21c509fc52a5c549425992f371764bd2b0a560a7d2e8103fac30995a3c294a7318651264f0b15aa3aa7b39cc4788d498b327d764f4529574fa57672dd2eb9678b72ac50b3c5aa9a1629f66c1c5096a23556c11095595142484cf461d344792653c754a2a23cadca783850d6a6311d5ad9d9e06da69fa8ea9c8e91aab609cc28450adc8729cc61014cc8c4751ac112146850d459b074faec5594a16ab3a951e2a4b12648d2956e152a523ac14fb4dff27)))
(br 122
(k 9 14 0x11e97c5c2354a5bc1c4de26cf11e2a433502ab11ab94f89f22e4f85ca7d5297838fb25d9f3308f1729f8b8fb1f64b8fb67ca44a5f6b9838fd045c8ccf4684dc8d62b522efb7faec5399e4f52133466ae53e162ff20e7fa7df62828ebfc669fe7f5588391eff14aa723a41d1a127075890952adc2172d2765223ca758860a949d162ff8eb3d6a4bca69357d9513365a24c81a0a7c9794a2e53f071094793eb71292961225b2989b3d2f27212859271232956f217f82e52e53a949391d13252bfe42b783b4c20c975991a2cd3244c4b94e4fc854a0579194a9f24a49d5990b3d624853d4b459ac44852e60897918fd1fcb759d044b98229c9759cd454859c5d9a4cd4b1cd4e294cd5b83f51b411825289d3353246cd489c752f7d5589d13b21242b10b727d1b4114a4681fa7991b34a52468d4f8a52359f350814b8cf27490a949e1769f23cba11a9d58c75722dc2dd0790a344b8a713a9f6088d2e59f3509d19eb527846adcb9274c12d4bb1d0a74591d25e29ccf8e93f2127845adc46a9c8f1729f2e92d25b354aa944f88b5b842916b713a42a7ca75289f1fc539cc4b4fdaca3a8b67ac66e48c4eb3d310991a61f56f23306421765bcf42ecf24aa347eac6634114e3f42ed1a29d3a999894a608c31725da359f3508b5a89d2945bad4cf2789d2a2650a74ed042dca7a5a4e5da345391eb52e845c8c418993f51b3111a4e916cf58c75ff0f)
(br 126
(k 9 14 0x19b0f3fc4e8ff30447d2eb94a847d2f171725bd370cf1f59c3d9a9f21e43d3e85b3c4e91f49cff559277d8b916f4e973130f725d3a66acc8fb047f8955cb3e1ec32267b83dd8625cf78999b458b8c344c55b361e44c25460a1d767bc65fe0975c9863dd9a34dff1726227d4b5c8ff09f8fa62b94a9ee1573166c3c7fa1e7b87fab4bb2e59f139aa345d8cf13aab14e8d87847d56b73fc14246aac46ae4ce84c3d9b1d0d3183173dd1a10e3ed9e21e7925d8655a746992e33556ad0978b9fe2e61e25d9a7ba366a16e5159e9719e9d0ff4384bae5ee8d0f74bb34ca3fc870975b852d3a9767c4c4655a28aad5bbdc2ad6e5149f07f4f9094baad5acd3a80f6795cc3c7faec5ca5c878f747c5cc3d2ec30f2232b9419130d2b921ec34bb3c27e1e27d1f17261c3d2eab4ac447b829e4e5d9a71f172889375396f0f0be4191e508b98789d16eb969bdc282f78c87f5585f4f695879a6ff9885cadc34e3e8b866aacb987a7c4588ba1ca15d88ea7c8769bfe4618607f55a7c55a3d9a13a9f5cc3c2e4215731941942f75988513a7d8ff8ca0c91a62514b98c843d3745bfe3a43d3121f1db3a359eb1)
(br 102
(k 8 13 0x13f071f63fd6a41e5abb04bc7d6e12d4ba7e0f3312b2cd565a87927420f6195cb52f270a513247c956e20e9d0953389d92aac8d26a16737929e53e2745acf498cd455a6e83cb52f0f0a54b53511e598b73cc961e25c0f68f52967251664bc7d075abdc24e9f8389aa3a2cd8652a5c2e41e6228ea6b3792a7e1e24e2966afb7f90f2844ae4a9a89796a1e23d6aa50fe23d6a8783fa848f11ea52d65ab17b89f2942aa96a048f52a5c52aac878a525e5243d5614b2b479feb55bc240a596a5e0e22e83ad425b1f23b174bccc11f2d4b84b6228ea5ca555c9d6e7f825e8252ad5ef01)
(k 9 14 0xab1ee55a947b929274a516e4fae61e558f72e4a569c445b90f0b9879a69f88869c1c50bdc4f94e2e49b2856e59c3d6214269bdc2e4ab5b94f0f5284d93e59c3c58a52a167c2416e1f59f118988d2dc7ba3c47c3c1668723e16cf12e939ef015284e91ecf12f42d9e810977b847c9c979786791f2785a943f8a54788f5b85da848f67ac6121eea509d938b37b93621e938549a50b7bb3d7234c69c9d0f23e24c8b2cd9e24e9d1ed0b47bdd4b1108f2cc9d52a0e25e2754e13cb14bc8525f2747a95ee0d31112785a9447ac56e13a7514e4ea04539a4534d22cc8f85a945092b47ac59f0992ad44cc5cc9d090ab34e4eff358ff1fe08d5bb4e8b071a634dff0190896aed0f899271164ec3c47d3749dfed31258795641da62dc3f976cf50c256233c41962509572720e25f0922e13a9f93c044ec1cd633e269712e11639c84ba89826d9e46a746794246a2d630f0a78389f29cb72e8b745d073fcd63fc3fd0645adca758b4d4a1134bc3c53bfc939272270f11e88b4d4e24f0743d2ea522e41c9bc3c1760e80bfe4289adc117075285dc2483a03212e8bb09323c975cc9cd689b3c24e4e43c8b34c7f8839ce9693c254e093849277fc1c8792743d1e43cd322dfea55b88f073849fe8b67ac56b1d)))))
(br 139
(br 79
(br 105
(k 7 10 0x4a85092b1952bf452a3ac514256888a1d8aab093c458a8e8b127a97475fa9d02854b3d2c43c93d2b5f74b8a8a5a7aa547dfa52c44aec47e2a8ca558aff0fd28a43c055e10f0184857c6456c0458c7c98a7a4053122b3d3e92a21d12bb7f843cc5210959f54222d5ab127a2844aac632fd4254ad5)
(br 135
(k 8 12 0x1ff3d04a9634f2b5722249acf42368288b1445ab5fe6ac54a782952b494f64efd15e668792c57229ea949daa14a95142a0b34b17e8b92743353a5c9e462aae23251622e47fa955a07fcf622956284467aa513d5282967aff88a545982fae4ff52ac5fa3f459abc40b0c25512ff0f22844cdfa814a95b9093d4754d58a95ab190b618281102a56193d08da7cd43c92e19ab746d044b98252cdd3a234951274c8951e51b2126623d3223d1acd10291ac5561fa952823cb351d12a9088ca42a891cf2a51413c92a5059a544ad90a344890648ca53cac572505352329a88da0a54506b72126a53d4356e8290b3441923a0ac5fe4d458c645899a2954d9989d4b48d9ecc448d5b9ec845d9431774f9195d9988d316b74112e1b497cd459a04f217654cc55b908a558d45aaf5)
(k 9 15 0x2e50e61bd480a84528d5315727a8d53d4c52850e314d50d648506508f53ca9587190d5528ab7a8b72ad9a3d47e9eb231aa7ac65723d44453a6aab48a9aa47d377e923505ea35632b9438669ab013f440bd47acdc529fa0faa57acb4409fa528793f535295ab19618a50a57ea2ab9202cd08d8aa327e99a3f51984a1c8a9fa3f4a53560221252b5632c3a5856bf4cd22b233ec52c646085d204cd559233ed1d11a5bd053a3351d079a09f68d1f6a55cbd4809f68c9230cd4f646f51863f57252c6666d593a5c669aa22a8d7a895224f5285fa11246c5499bf58a2ac4453a6a9430713d7ec7c2cd3a6a8cd55bd65a115336034b08d808f5ab90c29efd1277e9aa791aacd8088d5bdea570c522a6a9e45298a6ab36021fa4e9aa7d19ac57accc354ff8a866a3405b20ebf3da2ccdfb1f918a514a29562fd090cd4a599966f5099cf42acff88d2d0e4452ac50431fe84d2eb63f63e2851f23f2312a47d063f542a528b0799b56323149a9ff15217277dabc8f8f56a831696ff508fd11f3d5fa454fd509014549e93d80bf480a42f546ae44f5fa31602243350cdabab7417a9153f542ff1ea3d5fa27afd4044a9314059a90bd51ad59182551afd12ac51ea8f043a358a7a887254b17eae4628b17e8fd315211fa4b58b4b46bfc22d720d7510d68b52835a349512aa54bb563215e0b69521d4afd23c24ea524e8d8a846c9dea254b17eae44b58a7abfc5c9ea455fe3d52d22a7993b55f6bb)))
(br 87
(br 74
(k 9 18 0x8c9ea971fa11f3ee16a0bf52e811fa1fb230d31562c44336827d8a17e8812532109740d05ea22ab522ac527acd88a34508a15992e60833566608b325e52f51062d8f51ea8cca52e4650f3ed82fd4087dcd5293fcfd1073fe823fe420b69740bd51a232fd10246a4acd11e225025591541d1ac51f6a185991327929614548941d8a5855b8cad622c3083b34559275ac96224b52334c69c1c46a4e698cda4bec69a5249e23258a9232ccc14a443cab858479851b417aa648c9567f861a16ab186ff5088591af521661bf502464ff6083fdf71518646bd6423ed192047da32469428f0fb30d0b509fa30e327aa1290aac4691f43cfb46586ffa6885a844b5fa42c85bf5f64bc90c2da7451216183ee2aa148616abac810785d25f692c54509259194f7d850a36322350b69bf48592d3f51a42d2223642f5948fb1279287925dfb1908a99b2343c7f9153094e44bee7a3ed07628c58ca34879f63f632c388a9460a0e41e4a1427da32465a6a50833ee32c17e8b516a7fb0423e327d87dca51aa57a92334c4a4ff2e5a7072929ebec505fa194a152c945590b5a9233fca546894a95f6f58aac49e93d9685cd853d918a0c8e260b15295749d673d16691c4e320a69f4c569c1c7ea9a2951e6294113a7ea0567198490723287a94505fa8790f465412328147a5c8c9195052187acdead5)
(br 89
(k 8 13 0x3dccd51c48943353aca420d8a4e96b1112e275ea1ea971ea9d12594a859a3dd0f296fb62894a5c66a3d6a8103ee4243c549d5690f3ec7d92e9d7a91d27422a87569eb291154760242dea8f5aa648e885bf5f6474cd5a87bc64a599afb1868ea16b5478792d43dc465ef4b61a0d3a1e442d5a186fd4458a52deafb1eab51ea8e95a30dfb1924e85a3242cc37ea8652a50a59532d25e85c9dea49c42d2254b15fa2028cad452cc654bd4939093d6963dc61d2e8ac547861bf4b514a44d521fa791868748b148588b23e972bab425a7ea06ae4f52f93a96f594b244091e284f544c459eb212e887a64a5a3c8a9768b119809fa4064e0ad64c044e95b19849ea973c8b52844044b552f540a5d9a3144192e50cb45dc6441cc584862a4ec97a86326a62a4ec98085d94e30a94a10bb52942ad8cd2d0ed5)
(br 84
(k 8 13 0xc992d0423a6493241c7dd14ff46ab62a41d256a87d3edeb211457e9ea19255964fb1567da24559f68f5284bcb60e314fd23496a4222dfad591c4c0a0d3622c5558d54b911157250c59ac0461a3e478ab216274ff61a3a8362c654af712d3254a8c8a6a3429c8f46c54649f707094a34fb3b891a1e8cd0cfb4190f3ed1ea57aac4809237a88a9aab94044091a4c9aaf54b88d102d5508c52841de021ddea8d23d564b48acd51f0b639c2df6cd)
(br 64
(k 9 15 0x3ec0af4b7dc644787d2e4c62247b9f56e0faa593c945cb345588cbdd1a44c465eea541d8611aa5186ab66b144f59a6a8a116a6ab4e0e1424751eb512e4e91ed58cc2414af72172712f1d5a891c9ca6a3af76281dc83d151a20c629dd3a1a67fc8509a68a19e9e429507a59921b45098a9d8c90769a1c3191a4b992f76a8b708f5aa46ab2467da944b89791b559b011ee3ec9ecd5254e8ab6299a2748c9f6b9172324d33ed3d4e99b350d380a32d54b892d042245be4f3d44e82c53344d6262850166a3492ac49e8cd808b18cb5646464b93158249422986c527a89a843c91a19b016a963232530f21e42ca793bec4694d619aa3562613aa6a351d13aa6a3e20d8a50b0dee58c642c67ad352bf42ae668793314b0fae841cce4e10911b213bd6c6094b33a5846d143ca42d54b88d29691a74939218788da5a945a93a22c7946a5c1168d91b343352e21efd5293a25c274573b9e4b113591b351b672c86aa1e9692d3896e9716e588b742d4ab525252d271fa978989729d0e16e31a4562c9192295075899a8d3e8b112f4650f11b4b528794b89766d351e0d59ed2cfd20f33232878a5969849194a558874f507273358a0e246d2cb795c13a4a4e273a5a9c93c2df6f5)
(k 8 14 0x3f6027ab251915a5a919529642356a494f5649f42354afb0b75a8c92c69a2d4c53347aac62a18b2f2c45a8b18c9f6314fd64d154a8f14a7e8fd50846a948eadc2354a591925291aa13ed5a2b4b507b965faa58c88d1fa46a94325237e96e7d12e4bc8cac54a8f11529696fb7a846c55073047e8455694230e224bd822851ea562ca42656a529153f5422dd1d22a8d568a587955e871514acd808b508f1ef437e8a150e3aa58c8b7986c921e479f69916a8794b43d86a50e2668fd3e8fd52ac4a188ad14fa41d437da35eaff11a22aa122a7aa3562b90917aa025c9155084559291c0450d2ef538883a2a4cd2125ca1c5592336470124296a1ef54688792e334b191bd43364701226a17e88aa348a86122b0152b248aa858a25c58a422c4b2a514a8f11a1e46152b14838909854a4ba8632d5)))))
(br 75
(k 9 15 0xf519a7e8b7235eb4114a3dccd3992d3f4f789c744c4e6d507aa04212c37aa54cd9991330c7e8d58cc24389fa5491a1cd86f52267aade96264812a484a5420602294b58c8cd7aade4e47464bf46491d5a9ab0111a5a91d52c65ee8f02054b198e871668255922b4955288f40c65aa2e51916a52b34528c3425929a966334c93ec8cc750949cf740b56023544b5522e5a7078a896a045294d40c644c8ad6a8b52b5927114a192ad2d4a5998792548b53a3483a2a6187330e6693aa5eb2f11e14afd474cd4097221daa47480b34405195289d5c9864b59aa92227ea566622a6aae51d698698a58cc74d544430e5a14b1d8cbf5ef1f19a2a46acc42952b273362a4f44a8952344aa94d59ec9ccd7e852c2430c60a952a186a584bf4295ef1d047a04409e4a6c8430e6aa0a9a9584b5632235190e2468c310254c74a523642282812359a5050b24238902c326290a828d4aaac1fac30b560c75025451a1864092ac111d30e872152ae47e91a548b71fa811e4cd14a64a54e611e813344269a60a54469e587371439aa323f44aa36822cc598b3409e6a224e398a561a544696654b3662102619c42e5024aa34a990b55eb0f)
(br 91
(k 9 14 0x3344756a66bdcbb0f55a892c3cd34ed347a85a98aa7285763f5a6226fd334f5468cd3f4f558c8c4251d69c1c7e901669ea34c7911996a9af7336223d469a1f591a6909ee3159b4d858f708f8c9eb0f6183ec94cd1722ec8cd3542fd14d87bd5623fc8caec23c7e90b5b23e6294b47d3632f70a7bde322c5eb0f0a18cb4e3aa513a3c89d3d5626684654ab130c4eb344ebd4b618a529724ec6455c7c53d4a6294f92c3c6294a668a50a7c7556cd2da3deeb31193d5621bc7aa3c7aa5aff5d82756266c94668b308f9bcb49d58bd61e22a8ea948abfc7fac5a614b1d0535064751f1952bf42ad11449662e44c63aab16a2c51d8ca3d4b257baa44c85cc54f51eea5468f71cc4a576098c6572a57bd3e3a2323251961ccc52992314b147416b4f8ea9632f74784e95a22b4f58ae51d14a494c55c93123aa539c642351558bd48a84757249652a58c88aac5eac38786991a34d4a465015ac744056acd047c654afd0568ad294fad3a5a03151924693d162c90fa8da593113150e2a262a1dc646b187bd5fe8b)
(br 83
(k 9 14 0xc1a5ad460a96c91013d47aa55feab1312953a25ef560bec8b0f57d919232b53ec236467dca45a88b46a3aff52852c5493a12c511afd0692351ef524e24ef53f449cdac5a08fd49d1aff64887116a51ea49c35bfea245c8c14a59d447fa2e0211d40c051984ad43fd1624eff3f4a5bd6a214afd296379f4a6a5612c90599eb27a8916fb6aaec49cc30c14a94345bfe2a49dfa3551d18a93a3aa5052bf4e6c392858bf51d23a649626ac2424efd5882569b096a8b18ea942967a7ea3a6a91d58bfc5884aa94e6c38c88b1864c91d30d4a6a91b210fd116c564a5e46881619e4232c9a0898bfd1a6189d1410e34d64c25aa9512a54966294e635491a62ff45ac5eb0f0b37e8b33058a354ab24a848a580d2d6a4c51f424a5c04d524e57e6a8f8ab1be02fd648c50ff62a3aa512f5287e98a8ea951e2851d315ff4b062a3462c754a6f0479431d5298a224a54a966ab8c8c30a58e8a51ce1261852bf498b15ff1987bdc21e4a4ab4ac54fd528fd13a6a8fd3dd0f398315ef1940a963a4bc5a91952c74fd156c510229a8745919254de87b5612d3)
(k 8 13 0xfd4044093a5c94b1934c31501559aa6f19a6a8b5326032f099aad8a808c3968c5186fd8cc7c2ac7dac5262c4b511f7e8893048d62aadee0958a9fab107e9a58a58a02ab698388fab11aa3ea94469197dab458869b554a8116214a8b14a295632d232c1468d524eb1648c5234b15a8a535453d078a9fab169a5576ff0f58a84552ab1296455f6bb93819452cf52b150a54a8968937ea3aa558c642a4a0c54a54a99a26296a3aa51414a9531558bd61e1aaab2a42056a548469aaa955a24889fa8ea4a1356a91a54ad602142b124ab5156c596885962fd8788d14241ac422ca95cc744bd0b1571d54b145888d29b1d40952b58ca945c88b528fd17252c661e17252bf48e952c5040b1682cd5590112242c2452bf59242480cbd0b05cd2e031d5aacdee8f))))))
(br 144
(br 79
(br 106
(k 8 12 0x1ea84c64928af25deb0512e82cdc8c9566983cc2467a4719246d380859a048cc8c27632494a77ab3e0b2724e24eaf69866a4e810d32025cc9e562e4cf4dd660b1f23e48ca147e32415195d861c04b93d491a3448d5ea19384a95b0924e5d95b012462ee62f547da6ff135b1a765682bcef0914d3e8ee4555b27928c329c12e3ba565a4e83ca94af56c263225c98a4b2711aa72629793d91d9c61aa230d9f3719e17c16cf247938af3b8388be8b264389f467b0d2f4315e7f9a627667ab89dc25414b8ff9b88d0bed353d6deb0f1360a12468d57b342bcad2e51a9721e4b8f546aeea20c3335425cc1487891ab30599bd55215e61a74505ea2552f1fe4a30e7b0f1417a933918f52e60a8d105999863d50f84a5c4b87f9f492b34fe2670557a864e2bd311255c8615789761c9c47d5e23576ff1662bd062e4ad4bc263307)
(br 127
(k 8 14 0x49d4aa1246142a5939a7010af20e8b8ca1e698af34c5da9d0726a17660a54a12e69b277d83e8348fa793064efb1f68b23241c3d907277dabc58e3e47d6ed356c542860e49ca580b343eda649c5dbec8f8fb5d8c33364f075085864efb0fb5dc1d72276b1c7cd32ec424fba6a94296a724efb5d87daec9dc7d5e8d11f579a69d8c89d3048f8fa619f6af09b3e91a2468dae94b49df6bb1f64eb4e03050ad5395641cc18288a9833b7d882cbd271163e8cd234669f683233ed5e5050520b2716749eba46c8c9a93d2364efb5d8c156d23116619645262a1e48dad9f453a3a9acc422a8da0a6afb878ad1575da94988fa9911556983410c19bbeda6f5)
(k 9 14 0x4042bd2a46449df70112e8789793cdd4b0505994b0f92897234a14160e80b3419b059392783905153071832734c668a752962544cf618a560c3e6ef521e4455e25d018e84460e80a5c92c3d9a1870f20eaf07d3f8955785ba2429512b30ff073cc9c47c7d93b4c34e3e2be0e4ed4b3043ec7d5794f230f22bd064bc1e4f0115e47d8615e4bb3e12166af202a593c660a15e4bcbc16e97849f614f2313391abccf82c9c48cfb57941107053ee4e4cc82a83274bc1c16e4e49c972f88d53846cc47d1525894afb0a73ecd23e94b2711a67b0e6f0f7aa7448d3a4552a20b016684c99b237a82349557c148ab363e09b92c1488ab49e93792888cdd1f56b344b8ee59ca7918a793846a3b311f6c19bbd61eab046c152e23482aec7d88d82abc8a88d7a81ad168d82a5e5e334296327dc542349d2668ab355e55c46a5d77058f8cd3d466c141eb33528fb1ea66cce0a9708ca5c4da854a4159a334f5415413ed1abb22a669ea5055752d3382abe0e294cd19a468fb52c54849f6f511a528f52e84eb0d09679635044ebeca6cce0f050fb8a9ea2360a66aec7a8f591a3211af57d9194947da742048992b348d2028f841d364a4960e7d82abe4e1271e6232511192b346696222ccd469192347927693dbd4b1513ba09362947d2741bd12cd929414960f0523a20c795889d829194144d9e54a14367b0cfb46bd61eb9)))
(br 89
(br 87
(k 8 12 0x4760aa51193085394a7d4764e23b134bad44452a5a9052d54acd13d4753223b2742d4a10b83a959a45452b34a4c152a22ac923a41cfb8aa64849277da955a1530714a3ecb54cc9deb290814152ab90b5888a982885ad5021ea5d097829a45083fc9c8ca5d6a41dea8161893ad4a90f5829dc8290f7aa5d321e43c96a7b11d30e4e406162027ab0d5230e328352a7422d4e4385aa33014168e233012c7058f8254b94960a0df057aaa4abc2ca395715b47a28b2cbe13198390726b3d19a8a92f84c944589d256131913a1bd2a4c8a3a0d520a740aa52ef58783da843fad4950ad5a82bab59250905324ee9923282856ad4c941696872321e53230c809ea8c92d0223e7143a5e4ed5)
(k 9 16 0x10520ad525c6aaec438c9294d55d882a1cf5212c923ec30a0a131942d0e6194b10243c7c49909439fe4ed54bc1caf861c144950956855b3455bd4669867ac153a7f93adc2849d84986474d52744eb0c4ebd56a14a3ed5a3edeb290a55ab54829077d8691265d216a514a49b5483c756ab95db3c3d53223ab50849a67a1a55acd1528ebd55613a55cf4b94644f50288b345cc55051565cbd58621261c1c61c64424c33f8c354bd5aa2d49d13ac309d93a32a518613a7f55bd49881fe4e7d928c31c47d9e8a58c854a5c3faadead553846516a50c34a95b2923220f056185899ca77aa749ea4a84a3222d3d46586186832124c986797ab5420d424745aa12d54992a162529aa6d4751614a8e962671dd3ab96785c9872511d4eab4186835c9564e93b44cc345a944952630d094b883c24c34953acd186475562c445a9572f55bc3c8e90f32455a1e1221f1d52867c4c549114bb0c84854a6e87b0c275865cb3e224c893a0c97a9c97a1d4b2518652a2680c756a0b74ea33092328e92f33e4ea50cf19e224ff2724f0119f194eb0c21d6a25d8623e872dcfa4ae3a46449e4a49e32cf12eb74eae60af7))
(br 69
(br 127
(k 9 15 0xc9a5a4627a46a9c56ade1f1511550856d54a59235d9f4a15a8b6a3448d76a12e60a4145db54554a52d66eb769c1c2859e2b42dca756b24438ad5b94e4be0e8d089d5d0e5b94b43d4e83a962a2d4b920ebb33c41d42af142a76a895d548393a2bca746a860b1919225e50c651d5291d2462cf35a5c556a33d1548d07232876a88d2847d828a56686f4bcb38c93548d53a0f4b2de5b8a5414d509e9fe96b5838d52d4ad2a4608a734a3434adece4748c93656d76af235d92d46459e57057b89d2b491ad443b55a70110797a564545ac1e9620f6326b67233579185060f4b135b388cad48c8b7a0a36af235d858c5523137679235b9643b94e4ed235b9f45896e3c96730c29e3b6b46cc61e1725da94988a0d9e462d73783891a76bb52adda6f519e33c97aec8ab4d0e2972f83a6e43c649620faad4691952d2c20f19a5c1446497a924d6968d528ad58bd54efb)
(br 103
(k 8 11 0xa14047d8fb948fb23283c3d73152024f47dd155e40507619110fb41d1b155c9375342dca5c3ce69d07330d1250cb612284b920e5cc063ab51077d90761925466124063a0b728613250a13ee13194e8fb0d64dd077da34978a183c75730520a262b92624563aa18390717257c8c8e9425cc160217252c3d454c45293b098cb54919aa2d65e3552f8485912e21c972ccbc3584b90f332ccde0a16eb516e35c160e186b5294b114a58a742c53a46a3ab90b930e86d516a30d4a5884d5868d5c8b92dc5b986a52c53a2949d6a9661e2e4b52949aa0a52a742e93ab126e8393587a35f6f5)
(k 9 15 0x9b9731d173050b969b552e4a491b54d33f8b52848e9ea8d3ec8e83093d4a3d461235aad30ad262b91f6a5468b9066ae5aa2d54a73548f52e4829ea4e9055cb0c54a32d59988d1aa9b5d87aa3a5d9374a55a20a8eaec82a3a935ca94294991ea8d568569f4a15cb55a6979794b3ec5a91a1959a11ab5334b22948d414b53e9f68116a4cd1a4a933568ad14a5a91af52c8f52d47ac8c7ac14fa508162a97accdf72908ca548e9ea8d33562b90a18290114a46bd491ab4236467d2b28ea86a20ad99c244f68ea18cb555f0721214ab9829098c88ca941cd4a4e92f5cc142e60ad58091d202d5988a52c51113752c7425e124de3ab5202425a6d528a25f012e63b0583bdc44d194b883ade4a20f25828a9294c329c83addea3d42354a464f561a5c23a5891ab711d5296246a9deb3105656309222a530e4a2d47ba963a828a52c44da26b730deb079b8a113750c749ec2411aa11325894a4696ead8ac4c4ee2afb949154144091af51ea3d65e454f561889bde3aa51eaaf0a58aa0a2c4a57aadd7213d53c5484a6229e2b2522a34e130705691e1228509578a54254f19147a1952838a5262839528d538710adbc9868d12aa94bbd5ab0f)))
(br 84
(br 87
(k 9 17 0x125464f53ec82c7c929ea1254e99b1f2aa2e64a7d8285553b053d4cd7dc1c234a18a84dc14cd8084151a4e9aac38c887b0dea43d2f1aaf722b279286ac5482c042748d829ab1913a6ac94f553a3e354ad2748d11acd2542660a4164b1f0a0a756e6684cb4c5cc14c9929f4254cd829416aa860e6319a0c93dab64a1123dd2c256525c9aa11b293555b0f0ada0a1f1f0fa998d5a0c1c2e59a132649ec8d56bec7d972559ab258a8b92aa5ca2444bec12fa28469cc630426f20dfe95a488d2dcd55cc1c2e4ab4489d678d5274419726ab360f25828ad11246831c1d3b05052a250782b36022ac2960e6ab4d0f06f1ed3252962fb266539f63fcfa19afb1625d9f60f05094bec7b1be0e29cc68d7ad9c89a5e0f5405332393925878a0a34569eb293560e4950114a46bd4b20cf82c945364f1920a66c049389987bd68649466c047fa46929453fd554960f0510f3fe4634d051628d83bd4fa20ecd24e11b453fc92a74cd83c1459cff91897acf2983bd5f67719a2ae2a08a99f5782c7c9194b82892ac44e91ab7295a7071193262a41c4cc5453b3e0b27a291508ec1ccf50c144ce0ef59488d11f5c91d50c1419b5583bd5aa3d448d072960a7d093d360b1f06194f4b82a85ff2b)
(k 9 14 0xab1aa535075aa6c98b0c35536274d30ded57a94a47d2f4743386f69b557212d2755a9916ad56684ecbc14582a752d95c7d86354465861aa61c7c4be3a9d9bd73057b8d54b47720a3ecc37aa7420eb982bde1e9722a2d51541487c74d54d897b4cb111a4b9a6d51624e846cc5ab0f7a887bd48392e879ea9d20e7b8f587b558618c4e9a4c31925356a3554220eb5a88c94e9cc8c89d162677ac3c5a9ea6a90511ad533aec5360af77fa9c7b8334f53390520af54ec9cf73f92512ecd1a7152165899a4ac9d618975cc163e494f54c494892c14f54e98c1a7377a9de1e0b5296031d3345c87bcac44a0e3ba568d30e022e4a51eec38cc1423e89464ce1f5a7151a6224a53e846aecd3b382c51b1d98bd5feb716a6a8c3828a7136136ad1dd5139c3caa11ab91197f91d25d72b511a2d63a1868eae52ea50c32e60ad5338bb12ea515a6aa6c2d4953552ec396849e3292c153a4947f972b53547f8b51bc9b25d7261c15eecf))
(br 87
(k 9 16 0x12b0ab8892726488ac60e3ec9592731ad59e52c946192341d32528878c38fa5c9691aa514a6191b0788b348c8d3838b50baab10749df61a7073ee5226a41c8769d05fe55a646990f34e5ea52864f64e21da6b121e34d0f8f839b3df65147d99c871be0e21f1f41cc68db38d3464b924eab4a6571514a5886f28267468a0c9c5cc3e861632341c5296a69bfc306830f3e90725e87a0e1829920e8d2c4a5939dc58897a8299294b1939a628b07145839dd1b677dbd49199e878fa277430c37f846c9cff95a86322944ae4e5cb3e4a2cef508d34eceff1253d6ce465253bc9df633c9d8b5a362a49e9a14ad30cf33a35123049711acf4dd9ca6837a967649c93bfd432b8f88d24a18727274378c68db3a571f292556962aa9d92892d34d3b3bec093451a6ffa4a4a5c9f47f8ff282a698e4ea183c145ca127a8a2c7d0f8c893b4cf529b195287f94387bd43b9fe50c6646464a1c3c25e56938a18c9ea49e4b05678c3285253344f61e5089d24b4d82c9c3e972929254f5677a95529b6784b4c61a3e50c660ed5)
(k 9 15 0x937da74cd3043050749ad47f13284899425921f51f5a884c9df6bb0a0c1cfb8a85dbeca096a2cf2f7dc1e0a177076a84caecb57ab4c24a4f5a9aa14b2541c6094a30cc71f828b10c392a12b519256b5449587053fbdc5a9725099a47c669f684cbd4a172454cd93cbc8284ec152d95c7d861a6b94cc0deadb399b0914ac36a81871f5cc1484b55ee33440a6c42536c9216a513a558f55cb0c3d586d510b3ed4a5588cc25aa7787a5c355ee1920fb2734d6226d2734ca16ac1cfe0a592c1434dea0fe5dbec163453993a6ab4e4a414d550c1e5e30ca51a655c54609ee2c5a6234b19386087f25d3b270c6f761c163e19258c24c3294898a530d57150c38392730e4b050fb5589923460a94b130e6ef51072869a8c9a6c9450e9b198488d1a67d7ab561e13aa6c643ecc71516a162fb60bd4d5060b24c37da0a304b17a9aa7f07f24e6744d198a9aa1e49d1aa7f162677ac3c8c9aaf70f5468c119d0507d3c94a19d1af531884b25aabb7fa9c5c8fb32449d862ed72b592883c64fb10f899f72914e618a7878b53ed76ff232878fb5d8a52352eb98a9194947d9251764bad64eb910f53846c1df6ff21e538fe7b8fb4652b4bb0e0a1055a8b553c9c9392f7d84ed9e0a9715a50d6a25c8d5c84ea9d86588a730dab0f24a43d322c56a7daedeacf))))))
(br 149
(br 123
(k 9 15 0x25c52c944b54a29ca564b145594acd08f282c55599223da6d5282424a79fe5785ca2e9b1911e57c2d4a23ed311e57c656215eab47daafd12752833cfb274a48f8cf8cd1449e0ed55785594a514df1f14a8f093a8b076aabca7a4ecf5c89715e508af58a9457b06121572715d5299e294cf3385ab3d27197fc144d64e16b414d62623eab23a52c644c88cc754ab53268a4d52914a29423d9252abc9ab3e5ab514a10b96a3d92c512e558ab6285cb3d6a33ca12d4ab528992955f1d137589375289a8b192d3d56cd8484b9431d0cd2e542b1142a52128faac529455783ed06262be12c97e8b119e42480a151e232b12869e33c476028f93a945094a53d6e47c92d3d56cd0ab116b147855d3d6e24aaea1283272464b7a5d3c41c9d9eb9101478a2c053a19b01529456489d67abe0ab32262965a9299a464324996296a324b552cb4508995594b5ac75fe284a0a4aab14189b24528910b74298b1d2e41be9ea547a3e29529578c522c64a9ca57fc65fa2832514b1924e0dea15cb3c14a8f9671919ea18e8a1668b3294cf5cca48e99a2bd8a2848fd05722bccf92b5424e33ca5a5c7602224a5116cf8cbfe0aa9)
(br 147
(br 74
(k 8 12 0x508d352c1428a6a94a283615cc152e13764a9cfe14a5cc153f070b5888c97a89d30e0a3d511111618c15cc152ecf0a584919282ab7e86196267ad452a2aab8884bb0cb11064bb3c4f89767ae461966264c32c62a8f216143158faae0a282fd26b15227191020faf5a093b8cc168a3f442da709227192825087340a0e0c6815999f056aabc27c4ea9caf225073060a142a72bc3054e33d5f058c83acb455bf45792d62973053362233464cf612ff)
(k 9 15 0x1a711454fd22a294ff8cb548a8a584cf4508f52bd5629515355a6b115e1f56e22299569aa4dd4222aaf55b34284c59b8c33d4c51067d4e8b1142c17f95630c6694a0a67d4eadcab09d618fa2847d84ae52e2647d04192e7d316c29d0b74448a4266a1850220c973eae4314a19aa221849940aac40b54839675763eff5781f53aa51ea52d14d569c1415a62c4556187115a9925899a314419562da7424ab14e9f41569d5bb360a2d480b247a84f9869d80c168a15a6299b1126a15ac93c8ad4956266c24142b724ab14e98666c166e3f4f5212d52bf1301fd1f4eadd867a84ea12b75cc144f84eb0d095bb352e264a53248a8b588d2c5694a5a9931313e52b344e93227d0229492a029930d1f052321ea80a64a55a90111e4bc4d924044b94e4c96a8182d145096a4f864a9679103054c84f532c92962dad51e16acd1324f903054bb555eb307ea22b73f89aa226acb59e2329722aa11fa3f51533e8ac91ea7ea2aab0a18ab555e494f513233ca57fc0416f072cccf3e98620eb73983ea7c5cc7ccf4ba747aa026ab4ca087d809416a880915feaf82820e7f33caf6496a2bda7251a620aa54555f1922a41cfe475fe22ac94149988d53c655ef5589050ab9693ab720eff13a4f91e4cc7f8390520a296032d8fa5c40515514d54b8a545556404d5202ff82abd9aa9))
(k 9 14 0x1050b52560ab92022a60ad58a89784b3c0974ad14d528b01828cd1524ac162a48d05095335054bb0c4a9622a60aa77ec7c40454a3f05a28c53d5aa0a12560b292e4d58a864b1613070a944d098382d65aa94249b9478aa12c36786a8972dc5716eb93562a2ce12cf0c58488aa0aa93168a3d515425ab0720e4468e41c83a5612ff57d2c80a220895bd160a2545060288b344063a1c42dd7280aa495a2c152e4442a55eb10974de229526e172a91829b26ec34b9292321749550962d557c159e4143d60acf20a444a2c163e9728294a225147ab565a64850aa4f50fa20ca166ca442cfa8fd160aaf83ccc162fd455051fa294af82d1458a0282b5458894901a2abc8a96eb982aa425a8aabe0a14a7d25c465054a54a4a5626aa9dfa958f85cc7cb112f2f0d52034582962af22a1ab317a86a92f2f84858c546abd49494a589ab0957a560ed3)))
(br 154
(br 79
(br 135
(k 9 14 0x26ea10a156bed150d530cff539639bc6411aa7429312628d938b92952ef505cd2e22305111f6ff1721f6a77fab62a14a892844694ab91fe5c94aad7e8fd425196a9372a21669d2e683272832313b313045c94e2b4c1429513053193859b543dae52f2f7a9e45297214a4da9c4db0dfa2949b2bcc32e49bcf622355110a59b9aa2b448c9d72fd1727fc55f62842854140bf44e95e558a73cc464a3145c9ff15102d58c92d4643ca32b8a449188159d047f93a30c916acc44e9fe46572c17aa5413aa7528ab0e262a75860894bb0d72143272121131193a744454a4458737176549fa4453ab9928629c414e9d5994d48d8a5ca049ba7a2acff3693796869c9c974eb05eb0522a488509aa5cc5682988c512e4eab4b9888b34c42b622445726ac9ca09099887f1dc8314a599e62337929372132748c91127598ff354b991d0442c8d9b86f2650930cbb6acc5eacd)
(k 9 13 0x1571548c1dcad143156a9e4275870520a55469cf42ce0b4f20a69d9e12f509d355a62ccab166b982c9453dfa7aa5e2e61229eab14f85a029d09d3da82b98289531452d0546ae62afb22a508af2ee32212bb2bc2755e5da1ca7829f6464295723d5196ac25154b884c666e1091e5aa96c0484bd4618b92864a09d609730929deb0593b3c618fb465055c91923c809f6d512eb95d82e62afb053226662ae2b0506ac56c61f7110f3014644e889558469bd730599a5c18687808c37e89d26691a2aab2e60b5757882a6c8aa94274d54babda61f7154447d87e95afb8092d1aafb8ad647dcf44b62acd10218252b153a1067d9a69d15eaba78509824eabca59e846982ab0a64ca7416e66c31f66194ea533512454c35cc164f1f1f60a129bee3e24682c0418a50d6e131947eae20b232121eb2322a9946a1c7ea027aa3282a9c2028d8a91f52d4efb5d87ac8d1f2028ea328f83bc661357213376993d13b62a7a44c1448e7a4c51517669d9e9631523304529824ea9cc382c044060a1770553bd411256b561252c34cafb3ac73d8a85cd5462d844258a5290950cf4f52470182bee4eff))
(br 89
(br 123
(k 8 13 0x4749eb0c29d41558c5648cd4756a156878879bb1587111324bd4a6685593ac507f21c97b1a873d61c1414ec55588f2ad924f49b8cd55b156a09ea3d9252d56c514b53d56cd8489728456b2414aa730e96ab7ec4c1fc56b3e1214337067b0ccd9bc456a4246299a2b4cd3f9418fc45563346295a912045799a67a844890230ca550bf4314a52bcc3a58c3548ab66c461e093a758666c445290b8499a81212274ab9399aa182c945a8c94144b51d44ad51e0c34b8a0b0ca593ad4528a2c7d2761c153a14a8f0c52d58652d1f1303fa25871f55c046289799f09438ad09d5ab3d5e43c222b5899ec15e9d84cbd0b0a133c8f9b9571d5282a4812ae3aa50812a59e4752eb510255b1420d5e4152e2168367a758719)
(k 9 15 0xa5354406b29e8d54f49d1aafd898bb294c382c9c8288ea9c56b24d52aec37e84ca5cfb2e480942d58a909142a72164bd0b4094280bec27602b51157d91f2232510f015a894cf429e029d8294140485bec977aa642862680888a2b132232513b015a8a12bf1f1432513b01829151134ec0480d1450ca5f6c3061b14b5478c53d4ad94b24928ad2d4a189881325ea16a266467912ea5a1e02d593abc8a8d54554e1aa8aa9e5e1ab15a3880cbc8ac7eae08784cbd571156ad1d7612956c245690929dfa1070b7ab2428450c96124945cc4e22224ad4f602b516a4e8f54065e143092d6161c494a850161c164ecf1193da1642d924c84459b4761972274991c4849477aa32811273fa3e92a32a16a90b12ac315a5285a9fd873707b244a53d489a0ac333889cdcee9d24e226c3339093bae48c8f5a88959887950b559e2d5093d4569ea991095689523ab55c8694750b7a88ecf488ab4a0a16f566aac0f2fd335f6849098c866cc41fe82817ab544542e60b1f20b13448d51fb132c6a1c7e7a1749d35632354a3a045cb05eac34b8c50fe19d8ac311d45a947e85292afd61ca45285128281244c17aa3a3d4a5254c561aac0d2f5559323d4c5528414feab284929fa629ea7913d82a327aa5d869d07ad04325133113a4595ea1898a50e240c2464902f54ab554f0f))
(k 9 15 0xc93546a9929b1134164e4bb0c4d84eb2491899313244ab55ea4a4d524a8c88d98a75862b5193d4770a8bd4fd89a0a3d59a671723f6628c9ea464f52e4ee9d12f8c9057a82bb0c4e9fa52ae6268b4bc3c4144064682bf4a08b9829f715b381ddaa1ab152ec4c5c8b9898b9929eb051aa50a8288a5447cfb8a9253d4c6505113bb361e2ce7a8fb8a8ab1572588a547a9157db34449557da02545017a8a592c14496227a9053f44cbd52e1ea80a643d86aa84c6a79187b18e2b1393abc20a4ac55a64c5153ec29517191164cbd61e3d4b51053362afb938d51dc8c94a8b11f56a027aa648fa027aa32c308fc564efb5784c8fb284319168d57c5488a5e3d60b2707722c459fa5d899153d52a314f582c3d4eff0bb49c9397602117194c4879317dbf4618a530d2e648c32e56b114a92d2748aabcbb0b588a0214ec97ec9c988914c5fb0f8989b25e85a9497a1646abc7e93a15e45a850146ae42962213aaf25c8ca2d4249e02c382b3c988c311252b160a14a44b1531889310c398bf6260eeab2846183bb155669852a24cf5ac44225864454a67c164a33c8f0ff5a8cf6198c3158677111528ff4759e8b8c8a527493a26ab062b0e9a988c32d54a116b567bfe02f7)))
(br 123
(k 7 10 0xc533466ac446447aae4e978b53166f1d12744e82226c96299a2d493a3eab8ec042444bb0d5643cab30e5243c61c6433556172a117266aae4a2ad8b1d40885c9d1318ac364bf425e92a1e122a50b33c8fb255e25462cdc12f638faad860cf9ba5f1914243e8258c942c68b1f5c8408b758a5f2516f071562ad8658c7d9b05)
(k 9 15 0x3351d4097221dab070a56a87da94c91f6d57e83f63e8755c82a2b4767905334f519a33deb2919a25dead519e14a9f1f6cf5c8fb25dab1511d48daa23a97a94ad09797b56330983aec415293542d5ab09979133344392f0514a64972232a114156a33016ac543552e8c8a78290b30c9eb5592294c94a5f6fd8f91d1528ca17052c658d2a2a5ea2336355e2b2919eb912f8c850c662a0a97a9194aa044252a7105d5499a8aa865ad583abc55a5216af53345a99b1d408cd3d56219e85a0ef56484f8fb4399b07056c05095ab3daa1ea66bec52992324b56aa9c5c82651ef5648a13d44751e6ac045c87d2b5ab095ab3d762dcf53f430e5e30d0966c7445509569ea991fa7ab2413f151f6f525f0983b552e1fb291fa3363a81040bedea3d51d1eb295aa648e885bec80ad51e187190877ebee52a51fa3151522685bd49ea26fd478ad097a16994f54d2e95af50877dbf652c910147843ab5014c8b521c4f60299648a5a1c4399b01186fd5090721285bd45a98684c645699a43c052ed557c9c62832a963a16eb166865204cd226c92168ea95fa16e3b99e58c4c474b189a949e862cf4cf32b0c8fb360a0c55788e962655297444cca839f489962ad1625bb348e84a98a5d579860b78ec94314ca3bc4d073e8c566c144a8c95787914e955285b94ea541453a558666bf6522b462897828a1314957eb0c7ea3a5ba941fd4e5b92e28e972de5a4f5132c64e29691a9c0ce9189adc2dca991a5c4b96e2965d4754f27bebd47a8f54b856d056ecd55885986fd0ea3d4ba2bd0966c743d5154743cbf59e1e53e44d6ea52165b8cf116b78a89f2dd9a4651d334b77aac42dc9fa7a1219c972dc5bc1d4231444d2566ade82116b758c15730f))))))))))
(br 104
(br 103
(br 130
(br 94
(k 9 15 0x92c0c40e4a95c249597620e172704292e9b2ce5625df629e4e166bb163278991d2571917681c7c29e565dc9d1e49cfb13625e665da0693c7ce7450a39fa1e1f4fb2cc305ee4bcb14b90a9b848b328c8d2c50b938a314645a5e8ea16a51165192b22cfb4bb0cca186a30519ef2584a1425a16294b64750b51c9c3ee1216e4e4d961445869747824e84cd53f0b11e8b21e496129b12efb39cdc8993613761a9c9baa8619272dcac23b2751845b0d0a4d54939cdd1e14ec30a54794f278f89108540e9ea526c5292229cb742977130a742b0c89986227512dc42c954a48842a954f275989b117377dc6c216835292640c5bc6d4e46cf74d8aca7c1ce1e7ba6d2246446e028cd3c43d0743037a156646c8547cdc7b85bc6c4dbdd0a2dca781cac24345a594542c1c83bed1623cfb1ee9b08f3ecc67e936491133d9370f0c32667ba6e56445194847ea33097da2c35a3ab74bae44b86b22d4e10b3d4644fe03214d88f10a4b8214c12eecb235ba6c4b86b45a9d1a182a523625cd623c6b45a9c399763f4a1b052e9b8e89708b26cde43c8b418fb26d2ea50e64ba9d8622c33aec1a45123516a7045b0d1a1fc9bbf4d29708d459764ba6d62ff)
(br 70
(br 92
(k 8 14 0x4ac4fa0c41c2c4fc9ac25334bbec287214fd332429fa66537d90747d1ebb27e5d8977ba6c1f6678d8a7818a526a9f29d8e24c95a7c42a6dee5f08510a935487dc848ea6a514f8f72ed367522650d0747e4241d1f949070bb3ec4c26e271fa4c3c8d9133594e0d642a94a74188521e7306b9f8f795a5d36b70d64053648490c051929e86202591f66e29c2074f3fd4e21536591f49fa3629e0620dee6b958a72425928a7d839290c1a7c6431d4b4ce3309042a950e21e7e183619ba0e27e99d35ff2146c46e128cbf5f68b)
(br 99
(k 8 12 0x22ce34b46c186a98dd6cf51161871b4790622d0b7acdc618424d6c322d4e0fa48adc3eac5072b042a965dbd4ff90849d4b21a685092752b0c939275dbd65a4aca4cb5271493e4a8c9d21a697450b063b0714e418a32ec833e893a5f4510946e5f4912db2d2c476364d52da5d3c8ecfcd64a4549766090b3521e20e7e6086197485a8cc1122bb84d7460c745d9832d50c4c3fd13508950be27d42c35287aa0425ce242bfc42a95623fc21cba42c4d52fb)
(k 9 13 0x20e28626a314ab111b5390626ea58e8931aca31471b8992740c51917377aadc9390e59c770ef1b89aec5392d9b8c13de524dcba28c9baa44ad1f4de36a79a8a314e9b9744b906c152b0c5896e42c8b16243d1b5ba6e6e30c4747d45cdc35891ccd162dd235dd160e2ec8d8b75d9dc4b8bba2a366b097295626096e9b8f8c116a60ccca2a8e83aec30e6f1b7d9cc182835288da9c42c8b418c14dcdc182f725d372b0975a9625dbee1228c9706b93a9c5185f49d4e4dac493a5a4251f0d727a290949d0394addea1f2a31465392eb51464dac48d9065191b4dadc838ee48936bb89a045385f9588d9763a2cf373ec52cae1225c516572712e53c0dea137091368108c9669a42a95620f79592b81a0c4ba6d6e42483a0249c2ec7d2af55d8a71425d24e46d4f3504fa7f3741d464b92946d0aa561a3c4592e23c479a69a26e83a2cba1ccf74291b40c97538fb22ca7548c32267d93744d421852a93087458e64ad017b95143d2e9b608830b63de568da3c8dbec9991e970f620687d0d16a75a903043a6ca74589b3ed2b22c4dcfd2e7111661a148489722e32fd58848cac89c6c0b70314a48bde56831494188ca06591ad4e8b042cac9593dee21e3f13ca1a15163dd0f3988b1ef2b11f3f4ba6d6e21c9709581a3c80a6c9fc4c4cd0e4cd2efb14999c1d76ff)))
(br 90
(k 9 15 0xfb1265bc4c448fb499163dd2759a944ad0b4192b29d6643cb6cb424f2f42d6651a942dd7646d275192e7d898a72cd2d06b8994e5988ca536d7da1c49d375989749e567d8a316ebb25e267d8488328ca1a168b07cadd273ed1442d464ba0693ca5ea8113e2dd1625e3e1171d14a499464593ef58392d26f2112e25e6f097d8f506bb3c244dd168dc754e73216538b19590b46c4de6681a376d1038da9c81a4e2dd278dcae3a2065da1c9b9cc97a4e538971624f9ce6f190f6fb10325e3a4764e2150325c9ec9cfb2b8488e9fc9591f81adc5b90e28c739bc2c5d94e95c9dea8f14a21ea73d8791c53e16613f2553c6c41895c9ca959bdc54aec5290311f1b5388d9ccbb23695977274fcf4ba20d272a44992e45c644652e21c97549ec4ae225482abdd4f426322ed2b93a7ca6c2cfa116a524e54a4c83841926ac9764e9f08f24cf24495245a9c388a91c4fa978eae413f7da0d2e2868b53847aa49f90647a5c4ce9a46d0f233039ea9cf61f683116a7116545455d9f425df64790312b36a2d4e4fca7256b741cf56222c49e0e9325c509264ad2e8310325cf62074345a9c5b92e2c4e21d69a4f5512134d2ea3e3aff)
(br 82
(br 142
(k 8 15 0xfe45b1c41cb7a29139f9bc5ca269720e4cd434fd2b5ba0c49e367f8959ad8e236818a793a3cb326eb7116b920e9ba56c7379370e68192b93a3cff2e5064dc958e68f11e26d6eff256c70fab94bd344fd4616e73949331472740d1e5c8b716e8f24eb30b781a863622c36a3c24c8b36a858f2508f6196623c93638b3458b92dc49d0b47b0c5184ae9e93a3d523facc52e0e256b74789baa5668b3793723c4588b7fb0c3989fc0d27122739489122dfeb72e5065d14e4fc734d83f93745bfc49c7f49916c75086b0e645a9c9b4b90728649ecf372163aae506c1)
(k 9 14 0x3ea5c4b896a5d36c112ec708540ca5c9d06b322628c4ba6d821163ea5d722a44b58ea159cbc8d91b9388ca4e831067346d822858e5ca7c7b84dd2b44d07295b8459ef3721e81a4e7bca56622693acd8e049cf741acc89adebb293e89b98e31d0918f13a59520ff374fc1fec34b93acc20e899bc832488f284832e8a5a6e3e9bc39a0eb2b71364dc7349d06c19688dacc49d66c7036cdd3646c84a4f375b9275989bc2527639726f24e60893cdd6e5ca0e9b0b12e20d46106b74288b28c4d96e97039a6d2e1cd27445063d9688326cb33ec41c9c24eb33f9374ba3663c4c959f64acfb458974d9112167aff36845859b1d0aa1206939165190b2529ea9b272dd0a833eac412bafbfe4224e8f11e45b1e4a2a47ba6d2711f0b94846e5e9ba6625ea2a2c64baa223dd0b2906722c9bbde324fc8b2567d99cf794d74fa46cf749c49d07110399be361f66912f117f98e24e831bc9392f11479b44791649d0b4658e47d274ac47d533f1098d8b34ae4f373787fbdc3992b3fc9d065da688b21481a3cab90f538851ce6e7b8479b64e6f266879ee1cc8f4ae4e830fb398b9428853e88f36a5e7a1bc4dcfe5193741d163ed2e6520e8f9f67314639a0e244a120d2b9391f49d2e8f08b23cde508fb4bb1e5ac3))
(k 8 13 0x25ac74a626bb05d7fa524b529858c77cadca6839a6c48d2741a8ce2b11021ed722cc832dd43588b9176638bb93a164f50b5ba84ba0fe2ee164d98642d6ea1368525299196e7fac4fa1bc898fb849feb11364b91b898c725df614e4bc4c4bbee120c38da9c25e5e85a0692b97ea141f67b7f8f53fc9b09789bf426e262851f7aa8d8212f1f41c23cc73c92e4a4c750bd4408778d8a163c4c50bfd761764b52e20d8f130833e8c72ec9796bd4418fa06926e7e979e919232837ebfd624b45d10727cf24b8752367f98e5d50aec1f6875089b3ed2e1f46d3f47f8839acfb63974dea9063975821a41ce3e479bca18da9c11f3f4b83f8fd63cfcf722d061f44b8d33d3f5feb16189f21e7b8de47cf743d2e9b0c3549742374d8ca1628aa6a5d527d08f9f69f3c89b378359371f232fb44d2e26f1944cfb41bf57295)))))
(br 122
(br 125
(k 7 11 0xb511ab92c459c2c42d6a4a44d51b215c8fd41d0b58ccc11b215c9513f5620c649cdcff1356196a4d5724b5633f89a5c479212c57244c12b3f43c2c4b5324b5622c52146c1e5208d94a6b217faec4a81ecba8d588a526a8d05da3653079085893546c84529632d89b1c60873195865c98e1feacc8463cb56228f2d25a1832d5acdc2c65ac77c8ff31cbb2cc46ae66b0f)
(br 135
(k 8 13 0x18258a6ca714eb309f2d90b5a84f96c564e70b5885b1630b5b8a70974194eb50a78e90eb713b1cd0653ac5161394ea94b70e6b14d88b42c9b11685936b129d873716e9285ac954a12afd13a85a9489a3ea1a366a09bacac46092e45a94b5286aa8fd1e4b114e5d976a23f692294b714e5d9ca363ab90713f4b758896ac458be45bc760e16250a0cbb89850a2c2c5fa469ed4e12d474faa10ba9c9134087926b137c8831ed629d21645a9566c709d908bb0a189b0e6a22c45a9c29cf207739d0d629b0974d87d5dc4e3aff)
(k 9 15 0x1212c45198e485170727e5191d2358e93c4c4a51d5898213a3ea8e4f0b10b3e56e31c93be58214645a152524a93d35630902c66f0b41d1626f0b44c5896e59c1d46162b72cc44d6e58966a3938c12dd131670b16e95851c1cb38593503fd2d6661a948d89ce44ae0e85a2727639072272909583a26c75d9371825b9771f16295c249f89ba95825d9624a56e304b763c4d2f2d0ff23a7fa6d4a1fa8111d4da957226d760faa50ff52c756e40c8e93a96c4d093f56226cb31febb0a32ee4eb10849f52d58826d2e5dbfe3ab7509030ff90a068b23a4250394a8c2033f4253650c84a066b45ae4819093f5361fb0941d0345845c1d1310653c0d46b104ac1d139489b5c90726dfebb46c8c8996e41c9193793c269a4b451cde1649d03039ab33785a272d13a81a0e29c837fc8411e3eade8a11639add0b05b93d366f0958851ccc91aed2712d4b92d5da4f13256a593f2574b2ed6e1acb3296a72ee4f0928614eb791c0c2cd0e5b8a39b88323c52ace5b0b94811e874ec9485a2729092a8e1644c51c2e4e44d0b49e133709bc9e12256a597727838b311e21d672911624e8351cde172d7c91341d0b093a0e0e8985bc2d13a5ca452897116a714f2346ae45189da8e4e28c8b83a261628b27e2951ea385cdc29e428995158bfe3ab5)))
(br 126
(k 9 15 0x28e6f1d47c9b85e9357ba6d3a63c4c2f6128e80f2758ea6e3e18e830ad2e4bd2c5065b1726b23a5897a2c5ee9b0eebb8984de6b0912f5cc7423ab93fd771f06397c6b518a317a9abdd361dd771346c8c28c9d8e8812757a1373de26770b12f5ee9b17a58a3cea2e42ed3b4088b5885da6ceb1117223d1f618bb22dfe1ae264ccf74daf52a0f27bd94750ea9d12761a54899464ec743fc495ee93a069d3a9030ea97276c71fe9ba2c93d352ab1146a5a267f8a31665b1464dd2f4b938b912a58bfe06bd41945172952465b83ac8c45cddff650b9a68b93feaa1864d97295a29452e5134dc58a2649d377bbfecabd045a6eb17f8a298e9ba8cca13a5dc4c5b92740dfeb13ac751b1916e588b12c8fa0f792ae48ebfc4a8b192cdd3625458c954e172b10b19dc64795981ceb28ea6c3c9871b135438aca6d2a25d62b98f863a9c4b897539ec5c88d2c58e1f2588b69d2c8b13ea0c2e4eebb26a17a5b4e8bd474164bb16d1b355c89aa3636233652871d28698cd5fe9b09da658e4ec3fa334b4e89d0c75693b35061a649b9aa14f2b389c3c30d09594898b99891b84a1489a3246d1a4ba556217633d1c4d84fc3ce62e50945cdc4c61e8484aae5458c84b67f2389a5d7a09b2e5173f1730f0ea4288cae496b0d2ac7085598872368558846d0a4a93d7230d7a2b4852558e791625e8999e572163090b19fc4cea18f1323e43d33b387b9fae487b0d2a970b3898932ca975c8954b586658890f46c2355a4dd2f5ec2446d665d90b1768d63c4c5da1e8d84eacc89aa58ec313a4a821e973ca55022228fa1e89a5d7a43d1b1760af3f4b98f1346ae66afb)
(br 90
(k 9 16 0x4789f538977dc2429c8f2ce12405094f927226f71467ba273785a9446506464a99b88f20d6220e834de1612b418a359cde4e20ea33dd1b4448390b41885af51e95888a05672780840a94359f60b7a19f6835292716f3f12f2b3e8a915285a94858f68759c46261064ec1c1f4fb418ad59cdc4188f95887c65f64fe26970a5cdcb0cad062c32b479614a43e50b51cdd67272524051ebb11e20c6b23e0e25cbb43df67384cb44093a275f21ac94a6e53a845190a819768f2522b5f2b31671ae0e3e4b10d76753851af44dc8951be4a4907819074dd27b3ac51e73848a72cc5b91e53ac49fa667b92b93a7c948f7167279bc2c40d275991b3dc5ec9d3e49e1701107358b10e60b250cdd2b93a7c59e6f0b418359cc8c96e8b5384ae4e9f256b10b13dca39bc2d1e11b4fcd481c6446cd22751b4fc9c4386728e4e4ddef0b59c254a2129f4a4348438e63dd065d4fa16a50ea15a93152b3116a7349074650f3d8711eead1075d9ee939753e22c59bdcad0f63894b59a7617115cc94a789f20367116a72ce5889f59d468f9b8b3ced3728a9bd2e0e49c5b92e93cac518b128d061472759cdc5b9762073b49d37519239788c96f4511737a5c1c8793a2de37133e81751620cb351cdc45a3e20cb113741a8e0e12152e0e9ba2d4e731121470741844a8d6620c2ea2d4e9d10325e93a0f4b3592740c9ba0e8b58880c9c81a970712780a1285cdd468f049e02a39b851c9d664ac458e701538a789c6d4a26e8f206a71064788ca027353d2c29e5683c844588c9c5374792b4187b2328b53ac44b977137f888acd0711e24cd223ca7469e440d4e4649fcad1f4b8a52364e6b10b43d06206835390323d6646c8cc0d2623d765d10f4bc4d731d)
(br 94
(k 9 15 0x29495186255373726f0923e136a32566f0112b26e6e4ec4c26e5cadc9b8e93544e121724fcd4328329adfe1ad731d808489fe49d733509ac85fe5c9471d18296828e0e899f68a09d4d973139ac251b2328a4a95520e9bd163a46c84a8c4daec8991e4dbde6a4dd0723c899458390b4751307327c24496133325a9ad5e6ea313e475451679bced472723aa2822e97071631d5c92b7fc0d0626f0944d1128a516224bc7fac5133a8b93fc4266ea344d4b1d25a4749bb0d138885ccbca5cde12485fe30cff09b61c4def354bc6459a3609f22d864da5488a966e0b93fcf21064bc456355226a58e84dd069514e599e44bc7c569661729729c98a6c3dace27099a858acc26d3a45a133710b0e69b4e916162b384ae64b0f21e295164dce641d760d60739bc452a9b28b194b91128e9bc2419e129bc6c4f9861361e4734fcde130f089c268ebb13e43d8617321809474bc9fa1e97ae4ff09f278f33784a5e6afb)
(k 8 13 0x4dcc4b31364b66242d6709206252b37b8b32c53a40c4886552acd4613ab92445cac58f190911fcc75284a537428ca870fe5da6d6246cc707f938b710a8726e13377ca842444ba6e124244ac519373747e0231e26979689b06b264b132889a0c7fa6cea970b99a9074ae128d918972ecc712f330d63c946888bb7fc9c234753c94625d63030bb31e6a28e8a3a8c73fcd21f4b726eff58c263225c4d52ea71073c92558a26831134e87b48acc4891a4baec58a260ea7944e6a92a6e1e1acb128c8191651c1c22d6e1fe5c9ad8246d47010a380a264dc23d630944c4791363c065a9718245845cdd8e41cd641c49cfe4592f3758a842c50609d41ac426f4b45c1e130f059cee0643c3588b1ad1ac725e5e8988d21e81a0c3590f40d0650a2c88a5d6218e6b23c9b11e4da5ca593b8193b13ab3938b730493ace6e8351c654b1d))))))
(br 99
(br 130
(br 102
(br 89
(k 8 12 0x23a9712e9124a958758ea16a9097548458fb4397542c311d1a69e11385974699f8714b90b08ebf4a942e7e87975421f693d3c4756e4ac96c06162267d975273fcfc92c3d22ab093a1c9fa0d462464198c338be8124e91a1c7f5093749c91cbcaaa92a0a5b0f1fa5486b5bcfd2e25a972223eaa51e4bc93d3c12c479f93f9393fa7cac4192f53cda21c47a5e4b32c9453e4e11e7e4dc9797c4d26b12164781fcb5213f885a144293c42df68992f30d0b929948393f8083fa064a7b3787b2161fcd29310b23a85a048592b44d8a699fa2c49e9e1fe7e87a455610b2705d4bd1621d221bd0b0b0f7429fd42a5)
(k 9 15 0x1f2ad96c29458be526295871b1f24954a8b10f48cf99d916404554c52867e6d3e55683162a7884c9cf74f8a925c7bc8dfe08d368f66725c54942096b12dd2e7f1562656e5f0be4b8a93da7e7e0fd589527b111588458d73f5ba5ca692e0768d2663fb0c8b9b9273dcb6a547cac559164185494b3f358a914723162f905b30d524fd6e973e846932a32a436841a65f2ab1fe9fa958a24c85aac619629712d2173f4592630c2ea350b55a945dc8d431306b4693f1594fa86160fb0b5c89723c23c7f8ea833da64405253586b0ea7b41a7c3789291a6b4f92e41b0d5248423d2f52a461edfe4849f911969acf7afa34479112a2ff41aa425c7fa0c9f35c9c285162853f0b58823d2e48cff50ac452557242ff50a641ae4e4b91a5252550a7d761ac8f06f85896a7e8d35a8c4c93f44d1a17c6b2028f4baec27ca525cd6298488cb2d4cd2b47a2c25a7f4ccf79587fcccf71fd1611a36aa4d6835bc1c5191e1fd0620e1be7ea15d82367ea110b10e6b1fe7ea96192d12390a5b3f24e90947969fc8d92d88a3c49d324b952ff5892149c0de997c85f132f993d3c1b64e908a124689a4e90a16993792d11a912aa90906992ee48d2d25b1146b1449e8296a42a12fcfc0d71b11a4cc84f64b82fa8499a0e46ff559354b446c55c9e9e49c88a172d2b699a17219f92108d90ccd277f9dc1219fc2d5625d86a113395a3693a3d4afb))
(br 70
(br 125
(k 8 13 0x1732311342556f92126193320d72c1222576121fe361fe424d4c542e5aa51625c8ab27e460feb1132ab7c85d2148485f69d354a0dea30feab06b52a7d83270a5479114fa4234e4e294f510b9ba4ec396c1c2ee262843faa586444619727a97c889fd6221c4b491898976197d5651d0b12d485292e9ac486b628e8e3049714643a16664a5218597c2ac8e0d68b2e9fc93a3688a3d4a2428dcd45dc8c2fa125cc4442d46458914acd6a54fcfc09727d833b08530454974fe11c559742a4ba9f359773f90885304549773f8d845c6c27e0e5298212e54cfd5721998485a64cd1649d3b84a9493cfc1c6665dc8c26721458c522290ccd3e3153355b06ba266304d624e4867f075da7c358f62e51661a9493927b792b46d3f27f3333aae9aff)
(k 9 14 0x458f655c8c46d3ba6a942433b5298630dee25c55977234ec6288550c6dff5b23a46ca69f31da7bd40ba42a954211633abaa56289f16e9a8de4f90962b050656c8da16ad9093dc84c2ca8c6e9aa54788e9f33b1335454a2c4a37cc6c2a284d340eea285528b128c737cc2c2154a46d1d7c8315f31ba6a9c2dc42ac4ab7ca0deb37030d5258838bfd566d9f93f3dc3f454d35eeff91861a129faac48986a11865ca7d822e469a12458c39790922dfe972125c87b0ce8b7fc8c1747fa151624e7bd34d63d88507b9ac677f8f737d3526a5538c313f589527b1a63984b2dd869712952493d84ba525194291d2367bc669a4dd3f88a951f2b05d956499b51d3b852a2d4e3e455cfd061f34f0c1292a89754b2f1352e9827ebfc938a97ea3b3f3582fa8cbb1329709958be45752d2ea94fa244f50bb1d4b44fd2d2fc8c0d6612e90aa50ba4c90a7ebe49686d1feba57441cd51d3090ac1508ab14f231564cbe44889f97d462ba96a1d56c10a5cb62224e3fe966b60a958b1305bb0e3228b19445ee1169d977298785dcfd2f4ac3eae4174b21cc71174d6f50a73d94b4ad165d860d2d2b1524289f2accc5493f3f35bfe420c595c44619195cbdc4a9722e5119f919a8888cada72725e9587d5c869a94b9938418faa92e44585d35a9422d4aa17fc869a2567ca334d1a64c983451075114e2a25d5dc3c4beb62a4672de56294a925ea12e82fadc458f65dbfd3228583218e849cd649d422842b689de6964b9ad82a50993e942222a547ac48e9ea1ad2e4ae4e284c51464595b524d6a544c4985d3fa161cca4d3cd6f5a5adc524f5478a4d351135aa43d4c3ad85bb0e922846b89aee5b07))
(br 82
(br 142
(k 8 14 0x18a0ee935489fa5c6b1de5a87c4ca2893116973b893116971162fb4cfa24c85a2d421526f34c60a5c1ccfa3b8a12ec8460a4b2735c1c97a764dc7fa6f0940e321fc990de1547f558973585507324c7f9ba566d50b064e24c8b3049905d979ada6534a8a9a2ae6ec103faac739ba64459758aa72b68791b9385b24e54c6c185865190939c2c3092e8b9b84bc053729685d250f0d38584fe4ad335c9e0e34c4b9533f05d69ae469c9e568f04f3792755855a44488f44fcee939b64a0da42cee4f08dc950144ceea9216a320292a57274c849946489163fd2d030b949956a906f0de6d4992b479223fc9cbab3)
(k 9 14 0x1863787ba36939bcd395a3c61895a4ec33795624e9f30c62cbda6a709fcee164dc92a573f6186910aa1978c593acca5aa28c8b390a4e48527508c510b93a3da707099b4cd234d3e1fd864861612b214664efb10b216628b32ac8b878c193c4c85a6634cc193bee5249cff14e479672f8c85598a49d431324e629eaa70f6858d349c9bc2d868f12f8183dd1c3dd6d0b879ee4264eb392847a5f0b25e859a73b0b325855aa4eec314e2dd0b59c24958c33795669c9c2ce5e46d039d92b14f2f7f829d672f2c64f191163d96224f374ad3361c469a6d21e85845a5e0e46e2646df61ef2f2073b17469a063fd378d89ba57457ba16322cc25d8634dff0720e1865d1869da7e7e4edfefb9088592f59c643dd278c8849bd672b1198489da66ff908d393bec22e1e216491761313ae81be563fd277d84b9a6c311669bfc69c9e0f210f749c37ace5e25eb39d84f986859be6e22d1b34cf795c669a7d0c55189745839c2d861ef0b44461c9e5642c7ca161bc51b4deb4b0c34ee16494d61ac8f69aa48795b61a761cd1135a5c95893256730c1499bcd3858a8c94d7278382ecbc4ad3c8598630d2e7d06d2acfe30d2ea125e09937cfe16c58989328c7f29eab1321dd11369223f8629b4911fc7b4b24a5583fc4c3fc94ca1fe5648c9c4c8fa928ca3d98624e1f6265d85893c2cc355aa56629e37a8c8f2769f137619664f9fc3f98a85a0e73061c1da69704fc4676a929e1466f21c8f0fa39a7e1653cd6284f93fc9df72d))
(k 9 15 0x175772d83a6e1279f95b96c1d370bb2b4185dcb626b70714b96e25d074faa490a4e47527a6849c1c41c7b96a0ce2b110b27e4e16ea18d8a91414a542b7368a92c4fa264a1132b31524c89348d627d0a92c4a7958b189bfc59a4e7d93f4bca7cd6264fc0d74129d424cab2b3928b302eacd0ba0a233f95b0c3ecf6106b15991948d2eb97ea14508c1419a612b3edfe7b5592b3ec9594249df6c11522a5a7076187d87dbfcf685aac3edfe2569b9cc873ee12b127e6093f858fb6987dcfd52c324e3edfe588fb49c2ec9454c45874d368a91b442d0a548dafb44c97037b0c69bfe430713e3ec2a6172b44e7e27c419a6b191d74aea162332741d761f62a60f211077fc65860f6fb1a70758d34fa23c30d5247cac142b17a86f23c93a8587070a93e858c9c839830b2a54313017e173f559272ac93aed3e4fc559765f10785a85864ed0b34d2758bee5a142ff30d251625ccdc588349ac7d7f8ff42d8627c4ba3d732b1424b850b0d82142b191c4c5594158860a7c96ac6122c57242c60c9d86fb7ea5420f0b20e20d831d1ea2828789be5422cc49d668707321d820daf521df2a106d9f87b8482574d369a47d9edfe95558a73ecc10c1959f683bfc438810fb7e9d47a8a79b8c1959f683974e6a10539f6ff3da0ea914e50824f25839831d1f4de914f82ccfb2d04d489fa2dca32ec7e92f49eba9490f4bc5d9be5ab33ec4c2832b7ebfc5989f9bd4614f2313753b0443e8225727acaa30712f53e9613d279ba468792743d06b34892b44d077fc7532c5))))
(br 122
(br 125
(k 9 14 0x2e9fe5cc8493ab212abb2e6433508d30546f90977e843d1766a269d5992d27e2ee0e2edff210bb2a4a3448f643d2f35468a10de7f9029d10e5089741c37cfcff549468d94826acd44d669d7cb0c56d2a8988ba1e3fa16b36689529e7fa76524847fcd52926a7fcc4b39173fd9b4d46893a2ea31294e5354e91b1309a9c64e8b9391c4910e28d87b35f2ab09ccfd278592d8792d8b893a374d4242869a1751b29129858d30e643e72609530baccb52a26e1be7e5352d93c2d1b0baa365242e6a0e65f0be7c9ae5b17518469273f9ff2911a1ac7f619590a322eb33f85cb6262b627e6630e529d2529acb49989985d4e4d63fcfc3390a2ebfe528d90a9445d1b3348ba376121e8ba3685109939278dd3487a36fd9887d2ca2a527a78ba9d2362125d3f91b4251e5d67e8d236ff948cd20e599745951aa502ea365220e7f23682ff9084792a713f42569a1fa4b1c47ba78fd534e7470952369a25d070f64bd34f9388977ea044f90b49cbe41d0f3d8a31fc42d863da3c9f7c87f1f4858fe9d59974083a3c9f859cd272e839c2d27a6a965ab1)
(br 105
(k 7 11 0x2dc8788b848958d8a321c469254a4da1cca996a5616a521e21f1d236428311d908b712f85a12a547cac80921186294d72f81849d2fa6a942ae4e8d8491d09598a34f912a1cc8b90a961ea71524bd2b538474d75b25b0b5181ad428d085ab71d3e85f46a8d6e07b5ca3ca712d476924754e929ac4e5092869a4a65a9524a1ad5b8e92549c4fcd647cb616a325a4b6521425d8ec854b07)
(br 135
(k 8 13 0x31556c10a750841c4d3a66885b3556b3055c4ca71765bc1e4244e5a44ca77e88f04abf662a744e6a8d0ab4e89d46853a342cd3a56d0746c84ba14e8d047a357260a7c3058a46aacf214e9d2a48d1424badc54845b04896282f9751aab89c744e842c4d0b5082351ecd29d3e11d50c4ccd5b8469668708d9a88d8ec4c4e49159b3556f910e2352a1ee0e174c510a2e92a8d5392115b42ca996a1d6629c53acc5b91d6291a8b08d8ea8e53aae26a512e458972ecab3b88b1ee0e1fa973e48ea5a7cc4c3d88b5bc1d0642c8b0fd4b9f2831313d87b5291d7cd0c458f64b51d5dc1d1e2628ea3421662fd5385d29e90a14282a1668a0c2d3b2507d9d95992a5a9887729e4b21620c97ada04b7a0bf566b1)
(k 9 13 0x274a50832ccbb4ae4f090b195c5c4688d3356e2548d2dc4693e399c56228c47ac4548fe9515228d6e939ad4b0714a58858ace7e4ec8b97c4c4be16424928be2946697c589fe9f1742d662dc8d294334978b88393ac65608d5ba8cbb1f2146b74688d24e5d58a0c5285da350b29b2758a54274cd588a5c2d2752c960e42c6f2dc5d9075ba349fa5e37a4e1b48b1fe964ba944b8b73f883d3c11ab7a0ab33f2fac62611aa705d28d1a20e8d54a16c30f942d0e0f9419fe2603e90b0b37be442cbe8d51adc41c3fc4d0b608c541d0b0f90bb1d60c4d162168f11aa74844b88d53c4c27c4b4e68f85a5586a511d8988dd7c8d896a961733236296167ec751e29a42a34fd5386696e42917475fa9720693be5060ff5109395c9c96adc17d4639c2ca181759b2d85a2e0eb19ba8453e06908b30cd59c952b7e8182a1182c5a7c4c3f848b369eb3968b311a0b12eacd9b510b11bc589fcba9d23a90a26c119a588859f2cd13ab1598306834f89cb64e4752108d2c63a90a9c225fa18b1d60c4dfe20ca7121334b1419212c54e182a11827cb16267f11719b09418b1538c1053c76727c87ca3a5f60b16274f2128b858c9c8d53a7e6eab))))
(br 126
(br 125
(k 8 12 0x44c42d2acd1729f047c5d0f4b866a849d59b0c87a7e3e8a322e87a544c67f13618a921eab6693f17644d57092e487b34878f643d2ec39aa3443a264fca916f42e7e951064aa359a0f24e91a42d2ab94f88799a8d28a2273f43e6a9d13187895a62b99fa1460931878c11b4aad1d6f9fa5587111662ce7e2ec5dcd61e28c2ba16b32ecfa21c2fa8c9f8ea42c4c17e6260a544fe8a44d1a2cd0a0ff3f4ac4443cf62b31743d134b88559cd5864fc8981d5565dd561e85cc423d3f8b93f23e3685885cc61f352624ac7b9fc459a99095b362249d1744c45b367220d379890f46ca3c6428f3f5cc444ae2249e336542885a8f31147a7a1e91851e62a097c7f9f9b48da12879ec45d0f2633f6191128f195c89fd355984a5d2ab1)
(k 9 15 0x2765b95658c244688b4f827e9a952632558ae48e9411424cc74b192b3484986186992c61e30c879064bac632163090b150b3425d6212695469a6b99ba3c12e955886292a8118a4a9a41ad2a8d10a25d2ab17f88d11a1ec69a5d0a10a7992ac57221e589f32503d92eb14287b25d114a8979ec9746c6586a703c9ee9d61853a167bb0d3256466d04a70cdada0d621164190ac3017e474158b354213f43d62c32820939fd0562cd558438a966aae021871124a12345e9e93a768322e93a1e97b0d0ab18cacc1fc4e9acb329d86475112e44288b1ac5f4691d62a9dfe2e44c91142423682536226955bfc2328ba168da08d39a89727eab88b0d2a3fcb90a7469a6c397829e32ff2e5ee2552714e479cc47857d0ab3418a3a552e1069f9184ba9c5f69ae4509064bd2d4b93f559a6c312a12a978c82fd156529e46ff588b124ab327e9b93f59aac4f9fe2ad672366cac8e89d2544abfd621417bbfc4ab041f4a7518ff0955897ca7458459f53f116ff41c8d1a3fc9a8b14acb42c5662ee5e22cbb7fc8d2e194214ad4c93146d044d4c59bbe42168224685b2ac426497a7e91ac4f9b29f449562cd12d135a592f3f2f91d3e4dec316222cbb91bfd4229c8b14ebb0ee3e4963785dd0498a6af943acc22d06474adbe566b70a11f516419664a88329e4ab11420854e9428b41845a6af7598f92ed4ec38784698b1716623a9aacd9b372ca9a8b14465a91892a626b284b3a09652cf4128291be58a2725f2349526250892975662851a4ad058614217d8b65131284c5858b1285674148d9b3f095236821428d9a8c5177357c89ad1c8d255860ee992548d25d9b0f0893358a8c8cd476723050f9a889988a726b31284c591bfd5713))
(br 102
(br 128
(k 7 10 0x2dca5056c756e4a8ad1dc4442455b1d839ac2b493cae3a88a3d4b2d091cdcc527e9192362c448e91d62be5060c5a0be45694a62c746288e87f62cfd4b2d8993749c2224b63a7f9b87f93d7c628aa9d4246814eb163a5543d8d248cb54b3f59aac18b3f9691b49d2d7c893a5af96191b4851101ed8b3f889f214d558df3f85cb54afb)
(k 9 15 0xbe4f98a83286989665bca50bb61a5430d2b2b04a8cb659fc4e5a972629189488ba472da3d3c0a5b29fe4e91cfd663fc49e4a49cff62cfc2ca9d938c54967e4b525a7ace5612f2d2462749359d3c316822ce5a12db2c9ca0cd496c2ca091a0fe46d965ac52fcfcff89aac558bb1ed1e10b4eaad661ec494f225e5abb83c3c9f87f27e8db7a362a421c7b9fb140bf370bec52a5439fa36661ec56a5c9f89fa5cd24fc98a9f0f3d93f85820e1f310c5254be7f8f73f46aac2a4f64b966c326627e99a54c546a966a2643faa49f9673510b1fcf65497612ea96184bc3c8597d569515223d1a0e63d93743c3e164dc85cfd073fa9421c8d5294f43c5969e89cfd56c596bec19447b0c42d1d3facd4a09f2a8accacff2558892a0c2c45bc769eb35587f9254fa0c9fa5eb39184681547f9588f1fccb2558845c1d13137478ad2ccff2b52a841c5629a8c34a88b1ac4dd1f2b06b9fc4d4a970b15989391d2967eb39582c56652d3c88a6b3f89aae5a0a5469ec4a8c58eaec11aab9ac4c1e53e5589f2dcb3166ab4088f11e7b588ab52c961e11aab314b111e444fe29a7f93a164458aa5040a54f625c389ed1a25c892cd861fd2b11a879ec2aeb6a4986ff52cd5f7090a1c45625d96e1ad4a2dcbb236462ec5694b2d8788325c3168291a3a53c9898b3f9aaac628b3176ab9ac3e26274992ac8ba944cd8b11046cfe36294858feab07155a364e2ccad11aa52166291a38aae1f3505691aab21e91a16b13288594f5561ead30c88a7e132552347187aae6a49c47a3488a2e7f0fe1567f1326f9b89fd6c9c93337554bf0b52cb5f6f9))
(br 98
(k 8 14 0x12d4d42ae6b131f655bfc7fa264b5f6a5156468fb2ac3069e2ae7e8d9684fbec43a26ab7f889cb43d91343e16ab021e168f9b9079294ed314e959f620e28e6e4ad2cf7968fb1579f84596e6b07f559165fa7cb6268d52c44147277d8a134e4a3ec599770f13a2b49d87aac0ca9d559421565f1aca746a952589be421d5a888559a6877c8ad2b289aac53850d655ad352855a1c226f94387321d3ead256539f655a344e84dd4e5988b89dbd27569234dc538f74bd0b9bc6450c949b92afb1421aca746c4ebaa59a85698244e5244c7388a347b9251ef2b2ccfb44eba3ed252772f10e378ab3f8fb2acd71393a965b0914e5996e1324eaadfe03051b1935a7c1bcd626e8b1ad4223ca720e539ada6a597842c41c9c7384cdc9194215b35a95a7075187faac2ae232d08b52c3e271d)
(k 9 15 0x2cd56f913f55893aadf3131562ac29d0739a7e220bb48adcaca26ab7c86d1ec4195650acc29e1e20e6b4f92b41d422843dc3d1e7358c24232834f88f0a7459113d87b41c3c5194ed358ae44dd0f859627c887c2cb1116428fef959887c2c89be5561624fa9c97897a166149eb28f0fe538a347c45a6a52028890197a42405fe24696a5c46c3e2625d070a134cea4688d519cc1e48d5388d49d1983bfc3a91ab94f92b41cb33e495884d54458d65dd160e59c8450a1e25b3f43d2f135b88329c809469112b90bfc4b50f48c4d563fd232acd311148e124ad077f9093fe8a651238485151b231770f212d383a26751424650f47973255881ee328f21e1ec8b8ca9c619660a78c98516a114e465072baa8cad1ed320224e16cada566f4692f098c95b4ad07699ac212d35389734c699ac509a65d839074ac598d6ab80c8421635a2c938385b52c84a173743d1e1ec979fe8b48c45c3d4e29d2b21f2512539a4f3708b83be429d2b4793718517195084b5193d8538d68d465170715a29e232b4b885a2c9315a24c97ad8972fa4a6b0a5c1caaa232b3f93741d0f45a9da6b1084d6d0b8c9a61bc5f2762fa3d2309dab72d35a5c27f5b35b4e0e59a8c4fcca469423fe468c835a5c4fd564fd2f11968b71568d87c4d4b1d))))))
(br 91
(br 130
(br 127
(k 9 17 0x3dc91c6c8dd3c156a793845937237b8c181d0c14eab93860a9e0737046ca6464dd0326f278e8459574f8d83348daa8fa26cab305433790bd426e7a04d9f46bada7c2f52e2f5821165da3c5da6e7f1d9989faac418c123b3f55d0e4e14a91a7f4f8d8aa8fb3790c0425c48c975d9a71d09b3c9a65292ec33181cc23aa2c04e68d60c9c24e669528d55c6c0e654a3556d33b86096d371ef2325cd34f8d32ec23ca78e8c114f23102176834d46aac46a528ea9a11b519193350d4160a6e071f1235da7e22c9fa8226c8b2eea31d1365d98245ca61e8dc4c2ac1fd5645c74c34788b0b549c0cf74d9110b1b299d3322c549427f3dd0613e469442ce6753c0c3685a90a512c4a2862946ba485454fe9a8d4d8629443eac452e7a07da49445faea8aa6a3506f79181cd0655c9c4853626c839f8ab26ca784c0c26cce3987355c6c818b59993324c419ae7e8b10651441d351a0e68d20e82f74483f8a720cce29e13030e62d8991754d222334a9a6a35571b090949469ae7e23ca7818a6d26668b0b6418835882ea0d1a2428ca369af752824f1d235566b09f474e6618bd2d5160735364f1d55a9c1e48d998809ce365154d504a6847316ba8d7b8fd30c9fa871d0ce7b89e8d81a6d82182fd11e35c2427a6b849832723f0318226c6b22cc12d30944860c757b332425054d28648ddd06478b12363ef7101239ee1ee4741841a947d358931ac36a3a1acfa7ea84be0d7110fe35c751f3f4bcac1cc60a7e9734cd64fd7634ca4aec8b9984ac50cfd2e4fc5293f46d2da66b0b59ae7e126539645e99a29d1a6b0fe2c4b9499f696505510c146d56668b27e4cc1acfb3f8088ea649f12e4c93f4f9f4a12f94b53aee4307)
(br 143
(br 85
(k 9 15 0x112f526c939eac5122bd1362e52e24566cd1324493612e812068926d6a0e2911664d972815e89105da3e7e6d0ea4797217281264e249cb995a5c25c7f48acd9a06d3f8a34492c47922449bc2533f5261e2cc48d9d3f4ae4e2e4a8a7f498188f699d4ac893d9d034fea243d0349692811a644949489754b1d11226d6a1515c63a17682915e89b122b366951524a8a9281174938815e99a96d1c206939d46f12247891be9763a9693f66ca49293f485256690349c40d27304ea40d2728cc1378bb3f8e8d396d6440d273a869a3c89244ba24487243271c892c0d2740d354b0b08789a3a224997a8890a1c0dea815a97a2f4818c11b52993cf493cb427f032a2306b32737891224971d52849d1e81102a52449f93f4cea2968811b65211e6da0a659af905299a5c9ac6692d4052e9b23a34d4a2ec97668975ca3e7e30469c74f50fe2e583271eabb1ea5c82ed8d4952aa43f9761fd4a0e2737cb34ee23673172a92660d6b926e3a7aa5c99a36cd1724794e4b4aec04bf27958f51f252b343e59a7a85d52a3c19d9a9b0979fa4660ae44d8be43a9e068d)
(br 92
(k 7 12 0x53a140771ad829f39a34234e6a509f3382459a9f2dacc39844a459a141879417b89fd0606cd3c90f246f71eecd12327dee13ef7609cc919830346a6ca489f5e91d30c7721693acc669229f081668fa30d0b42cfcdea32562f4b116d660fa9f2ccd623aa523abd089a29457b943267019fa068d4da5c42ca9528c32c4a50d68d53852a24359273b8771ae7e85518959ad2ed3)
(k 9 14 0x3d4a5335665b09fa76a5276cd519a66b10e29c9f4889f1dc4fa259abb08d2066f518c15d8cd7b8469632d304f74ba6c34d769592334cee246699dc4bcac4cd573de461452e9f3585d9bc5a94ad35386f1eea50dec125a999518188d27def2305265b333dd9a11b2b80a5d367305b43d661cc1cc7cc9d034fceea3052942329fe4e49e062069399546b38581be7ea319a96982970cd878b1b3606734dcdc132bb96899132916283f9469121c97528f725c53b4c35a06a314ebb468a512246a8c2c56697668f749d0333466a5cd30cd358d385a8c4889766aec3061e182972ee5a335ee9b4083b4ac6b21e699dc528d39e8918ea9c2ee5a4747c95191b34c181a1e7ba6ce7290b63d42db352e4ad0343c879fc9fa5d864fc39c3c1f25b66bdc9682c68acd7ba5d3621e770f993a1e9f24a539517cc0c2f8c3474cd3d64a25e033f5d90b2c69da5685bd41ad1ac314913f3b2d88ecacd606b9fca616a569a3c9f8a7609f22845b598245464dcfcb30fa21522f9898f90b6b3136489322075924542c527e60a35861b44fa9a60966264b57ccb42658658cf49f93f4069a7ca35ea4f45eced271470b25af909b4acb6b11374ad2d4f4e65253d0851fd4e1dca748d34dec30e61cd362069b51a345891a13f81c95494784693f4d53b4d4a1ac4fcd63ba8c5289f5da3c27e6f29a8d4489f2166f20695a354a4a54126f037ca6c4f8a337acd9b1b)))
(br 135
(k 8 15 0xcd30c61a3c9b91e55a6c489724382ae3a6d4dc8c336b61365599ab9a18419864dcfe6e8905c95666a6e9e22c85aae862ad5b4850323b3f9ba942ad090813c8ab5ec7522206c561881c2cb10de8f1298e994938891763aab528a512242af5724dc5cc2d1b0b93ca6c529522caa790d0b1fd22ab66acc4b5255992549c9699ab3a788f24296a3a3364ab3a188f06f42a3a4959ab308685d0d7229c9e92d0fa42cf5674f8d84956b4595640e168315185a6c12e9b90d6c4955b25b0b419373f2828da5a0fe998ebe42b2f94863a96b066ef51299f96625af508db7c746193f4ee3b2917a5be3ab94592519b495dc1c1fd2d458bb0bb62a2c0cb4b45ace5222c1dd769b19a214a9458a5284852a4feb38d8b326c53a2d720c5458772ee7f1d041cde7e8d1239ea52f90916695b8e8a50a537af4cd7cacd5713)
(br 131
(k 9 14 0xcd518cd7b8a5699ac5293f66a26335ee99a2c4f90e27cfa12e4fcb52748d9abb04f9ad4a1a693a963a13f4313e6b468bb25721223333dd9a1bc2ee42959fc9392322e665d9ee9f3e9cc42d660cd59c2cca4b899a4e4b456ccb1d9fc2d462161263fcb496b0657273994f48439ccc8993342c6f1fccb3f45cdc938398fe60c9c93b4c5991620d9af7a78628379a641c2d4b2d14a42d864b5ea8d24e0de3f85d35a955222c6b4b85f5dc7420d1622d52518b34bb34529ea2ed278e8bb28cb320d9a819fca48886b11d42d4a6184b30d9a8b9f885cfd2b698928991763b4923a92cfd7612e5db0c5d895a2cbb88b366624acd7b8f70734192e699ac9989bcfcfe1272d399ee515a72b0834dce627e833f89fa95a70b101b39614967ebb93a3c9f8f734e5630490a7ea329633506234519f4cd37bdc20c939f8a547b4e164fc91d142988d3353e2f4cd47ccc669863787d4fc8516b9)
(br 123
(k 8 12 0x14f3351b2e45294f8d8a55ca9c2c481c2d4a287097ca3c668668c3294cd32d3e3646ca5424cd4784faf45893ecd1fa66a0d72b3123286a5a29435ca362369f2668dd3d3614f99a4e4a616a54792351494a374f047a9e5b5ca372759c648ca4e49d1e27c8f49c19a9b2cd3f235ca370105f9f89f84a3219a52a0c52a9d4f3990b0e70910b4194f59b36528d90b10b2fa941625b0b68da7b345982d527257ca16a28f942e5309478d325c529824b9275982368a5b0e68325efe9f0358fa5fb388d3344692e25d9b434d84192e9f1064b97d6642d1f3f1a6419822c4a2a9a8d5288359d3d732b)
(k 9 17 0x49a7c7f4ec0a15299b3f3faac3fa0630439be53e0a362bd67f0b01ad4a60dfd3e13e85b069e9f9331a66b42d3f1bc609a64ba7d020a53e98a7f2044f81eb4d4b4c560a7e16424c13f9ce6e19a52cfc1ea8597d827305f6694a4b4c14269e7f55860d3c5292f3f08d6092e9f5ccac3591b3f97624c42d4a60a8c2ad820eeab7c9fe9e42c85976812e42f8d71b176a18d65098aab9fc4c5ca3646e6e3e6564dd2b286ab3f8c146c1a6a5468515831d11ad3b3834cee5f0b52964a7a93df2ab29a2ac47556c129a46a3ad32fcae9e21491062cde36f916a6297ac1122a516a315221271b1adea34d4a812e53ea7032cdcb9498b94b8870bd49a44975589719aab02d8cd55a4480a6e2acb995a5d271d12eb10672029155c2c42d474f2f88594e670ca5c9028e9f285a8c2e4d697378a1294a7a264ad138d91b4ac2a4a36694b0b9b9943e50b14a5ba7a0408b1d1757a0baa92459a112a78baa6c2cf952aacfe07d7a92228d4a49492a444bcad9a810cd4886b42d460d6bd4bae53eb3066a4cb6294f90a5335562adeab3a788320235a5c174b127d66a596c2d92ebb2327a8a512e3facc2ee033f8e83cc04a0c95f2aba19030f94983f9624face765b07aa4df259c6c7c82946da6c960630c81a0cb33fc2c5a85abe4b619ab323a4fc5d85a941c896f93f87a9667f207334baae6e0f9668e72d112599f31b16626e737cc2439972d312e0a518a0c5299aab3f853d4a5b25c7a94a73968731567f8d85cccc5a94aa742da65f11a61869d86162acd3448c31ac46aad2e12c5b598619232519b010bd0fb3d8499b617c9e6568f))))))
(br 122
(br 135
(k 8 14 0x1951b2acb90fa10653d6d071729b94e8393d1b410adcdd36598a52354e1433fa94c10fe399a660d6d0713750a9c55accbb1d25a46d862acff1161163ec852d27a36822ac8d9567f2ec59a5c294ca1a56a8b15646cab3f87fa94ab18aa7458ab5d9742cc45b155626d6a2ecab1769b14e8b4693e3a0b322e3aab0adce63b1b7cc4c9689b1fac51a67d27aff27a4dd137ea5a09b29ca1adbfcab2e6428da089b2620a160cb6b30b0a596852cf52d3687146aadf28712e23d562e53626c8325d3f3fc4191eab4c8266168325a9b1371b11a167394889b23c8311f2d4caadf2cd032a76196b65b25a8e9f30b4183f4fa8329ca0a3a9692e4756a8f4587ea5d363348d23a975c84da944de3a23c9b96be4b38d845c4c52c741fd5b4188b53cc5feb1)
(br 105
(k 7 10 0x42c8f1293e6128ea9c8ea1290cac17642ff282358a0a3b010ef0b51c7c91a4e504f910b52d665a27f2922c2533f96c2d4625aa506b7fa3e132509cc0ed32ff2e6828d0fe9497222c2867e6b7fc764307)
(br 90
(k 9 13 0x206536121f2b11f2cd85cdc8d8b185a128f0f9294c18ea064a49bd3612a70812ae82156cd7c8a53e653130949ad465d8c512e2248d5da4e6b558f94a428e9642e073707c9fc5f93a06ab41855c9c2c67a4de3aa111d7cb154e10e5059a8d13e8ea16a52064bac48197629b2949493a6f1d24e4b9772d5892b2373726f2d66be51f1701ae2f2d1373f51844d1a589f32d5d85067e7caecab938334a396be63650455976a727a4691b518f9669629b81c7c9288bac65a1472d4848483ed365ab111a66851d2ccd96be68a40ca592e81a0c216b14864e4ae0673216a319a8991d90a2e6e27e971070327685a8c47a7e8b038ac51e23d2e91aee530711341c29c8317645c1d1b41908438a52e99a692262ac41a94ba49d3f40d0e27e8da3c8366a3448cae40d062ee0eb1948bb22c9ba6c117073e9425d1165da371315138ac63aff)
(k 9 15 0x5d90327b1751be459c8dc5d4629d774f1465da369f1773f0969cd7681c7c8d835a9c9b5d9074748ebf51b25653c0d16ff11d60a1241d3e17242652b39f87eb047ecfe3e182459ac35916830a527e8d9087ecfd629b7f89bc251306b8988159c5c3e4fa0d6734689fa2e6e2ed3f94c1c3593f405365dc7c2562ee2e8d5891766a3e5a9724e81a1240e7e27b5b29ea78d8671cc9714e89aedfe41d1711f8b8bb20e0e2ec5dc7e272907f4ae2e92a271b96893a967f23b1b0e6506065d27e42e4e4ec9b1070b81a1c8d88f20e061f42da1681a0cfe29b2d214fd4bac47c87cc6e9a505fa0ba32c748d91b2ebe58a46d0b26c8311d8d822a64b18597cfa1373f2968dc5c46cbf0346a8e6ea113744e3a4b4c5335f255d0919b1b2ee9e4746299af91f23369a8d04b9771d899672d089629661771396a4281d04fe08d5da1c40e822349953df2cd47866d051d22666be44c94d4752d528b36693d28c59b3451977132fd3c3e69e5051d3e453a3496a967a908f98993153423506f9122b3669fc1fc5d92e8d2967a5044c91b4251af966a3e4e0c13bc9c7cc6c3361619b4d4688d28c4891acd7cc0c81c8c2ccf93064e28c2e51a4cb36074110e90a261ac775188ba34991174cbe59b2d8f82068da967a48d9b2909099b032068dc8e528d091a659a44d2712f2124266c0d1b4112b4dc2372b3592b4dcba8d90845d2d1b89c75feab))))
(br 126
(br 98
(k 7 10 0x147273dca0a3a4f8bd51cdcff08f26e46e26995988b5391d226f94d9132964388b8999b3741c3c7f8ff8993728d138e91b10e4dcddf2a110e4d91107f1ce5741475fe2244490f7ca1c9b898598d31d3e48ea829193f43d2b2ab1f7ca659aab)
(k 9 16 0x1671d34c8f8918991f69af47f8ff1fe6b89889c763e4ac1ccbb88a3b1f698f727a26def1f0ff458ff5dc4e468d1f23fe3a5e90e2f51f518f92568faf4958ab8f847aacb39bc759a44c439ee25e271109789c748f88111f59c7489be556cd0d27ba262241ae3e975c8ab66af423a53a8ccd9b8ff33656222f7246cd8f89684bbfe321767bbfe47791464592e3fe827ca1c8d87f47d564591f51cde268da29947b8adc3d273dd66055c8d9a7bace022cd6521c5992e3fecab115523d56cd9b89130c2b506ff22e9b8a148c9ba5dfeb108ca6d09a28a0a9b197fbdc7b9fe048d95673f2aa8ba3c25d1eff55b36560444f29fac536558f746c8c4b9ef1934c1fe9734d3758855d348784dc8d571d66d563e22c1374fe3ab387aac4767e4ad374b86b284459764b9f646ff12e1165da341ac9b7fa5e460ff4fd13410ff5d9aca0a3ab347d5745899d44de463fe263fe561171311e1eeb159ae49b8bd0fa50ac646ff8c90f10f34d8666c7c2ce3225c469632309758b4e3e2cc2cd631f87ae4518439471116695ac5728490f66cdc9185ec8d4e58825d63199589734e3effaa8f729e7ba7e7fc4c8884dc451b1f23641858cadee1365f1467b87bbfd6283918b15991123ea5a26bd0d63fd065991eb123e2c656f74bc6448e2e3fe6e29cb11f26b0f984bde5611ab930c7f8975cac63ed3a2a145090f59859c9c55c4d5a0d647aad9a26c6691e5cacc2e5662ce1e83085a0a849198623e855cb4d622cc87c4c4d972b11065993148c24e8799522b355b363a34c4d8b96994155cfca09a644c8ea82cd87cc487a6e1598eaae3f230cd8789144c48b3556b35e884cdc8da12d30b19b8939e48723e9fc4d56ad089a3e9155af5f325))
(br 102
(br 124
(k 8 13 0x13d20683d5426d1b8eb143de2622c9f83d149494a1963a44d07a281c511a2c1c83a3e4ac9b9ba965a972b683a2618a9b9ba370f21e11f1f5688ba2691a2846a3a1fe8aaacdc8eaab1f27aaa8419667f89c3c17c8f1fe565241952b4092339122ad2663f2d52889c9c3f8a31fe4f372062363b1f2261c441967139ec3d8aab046e6f11809273dc3fa37378983590647c452983855c7d0721f1323701095b150624e39cac3caad1b22d1e4dcde3a23d3726e4d816def1b4dd1f2b1465688b3e91112f293588b223454a5064ac8b2ed1f0706b5189ba375b4d89b1338ba028f55c7e5ab5)
(br 128
(k 8 13 0x18a9f28c3fd06a526c5c9fe5284da94b925645976ff8e9074dd1f0ad8ea228f23e3289b4088ecfd2b47a965a972aa47e4a2358a4b44b49bcfd1f1d1274fe3a754b8a09d49688da4e75a082ed047548c74488eabd5994d5948da7a47d1ba6a3493c2c9faaa4448dd351b1d11a08b41bfd1f8ec8c444fe9592e4ac85cfd1d8fcb54aab2162349f2368f13f23137b2c9483a162ac83a3ecb2d5e845a7e8da349f11f3d4949ec8c958833148f9f88123c47cae0f2d8884f97c8326c23e8ba3d0297095a2f3946a26821473726f5b25a0e2ab3fc55937379fa5c11f114966ea504baae3e7fc8c959fe22ca39bc1e3ab5)
(k 9 15 0x1131464d97c2e60e9f1457bc7c8392b9f826def458f88f08f3588f45c1c20c9b9b88b4ad1ea596a5cae8c52967a4b60e1670b26c59932479032e5367992c3c8985f0659fa5c458eab327e46a4612e3fcfd1b099a5ca39fa3665a0c7e8a08b8e9d491a640be519891f91a358a44d0b1171d23e3148da7f1f9b81fe6f3f46e268d24e29e314b3b29fe272d52859aa4bd2825ea04a08a09b66291a6487a3a13659c3e1621f0b96a964aab10f4d8939ee87845994619ba951e26e2949747c9c4fe7a27b3f41bfe561ef2311d04097e7f4155a3cad8a592851cfe6e9b8f845aad371464dc8c7b9fe4da940e2ab4de7e2ae3e7fa5e2614b359764dd1745095a0e86117375e44b8734fd84fa26e9f6293756cb0cad1f2d14a5193e29440a7d1f2583ad4519074f9363fd2d4b846b145e9672513d4b5559b88f9283fcb626a555826ca54692f2914a5dc1c5e8f211ea555c961e0895e94a9b11227cb152a3c12e52cf5fe4d836cdc96a3a97137a4a951f2b05967f1155a531310645895a0e5220dfe4dc5ea56831c458c949596f459771d47c1d6b09)))
(br 98
(k 8 15 0x4a48994252be43e696519ef4d2264c8a12ad4a2d434a26ab88884a26b52129392789aadf2ad21e44d56bd1ee8791b14e89a3620c9b7fbdc7b94a89c8c43c3d1a3fc899ff4110e2edfe89a3556046c4e7eff5a887af4879864dd0f46ca48789ba266911ac15ac461244d0924e3de272324e8991784aac4c55608d45ca445aae270f7ccf4295ee2ac55d06260f707383a8d1a55a9446b0c468a326d6a08d519771710b52cfd57138891316a558f728d2b44d1b1126e83a563dd1e21c45c4ca355a944786b1e4a355af6132d026e8f95be455acc1cd4f078489ba1ef922e7f9ae7a11b0747d2946c20ca726d1a4254226d6b3714a2263eab518a32ed1b0fe5d8a7136bb45c3e271d)
(br 94
(k 8 12 0x83a222349b8990744e134514304ba0e6e7d23e12157134dad495a0e9ba2653455d960211e834dc93c0444c453e44d091ee89c46162ac83a3ea33ddf2a508f16651a26ab7c9134d8b50a355c9c28d4d558734fc441ee8f6991355be54a2cc5aa168104fa0e6e4de1e731a65a8f22d4d37ba3c988ee538d6245664788f216b387aae124cd03147270a727cf30f1134591f51aac42d1e0f28f55845c2d4a41c42c7d46d35cc940fabb7f87fc8c93a3ed323e8b9ff1920245e12b520e1764bc044c94ad37fc84d6494a296a21eb31ce4b09092c3cd325e22b91824854532888a0e47d2cea2969ea9d6aff3c87f849a3f379fa5cbb46c5a9168dc3e26232b3042d731959a271721249e028594e4da2659cdc2968b2970b9b884c64d35cc1c4b9a61670b16a9b9b9562acd35cc7d471d)
(br 90
(k 9 15 0x2acf926c4fcda83853936479b441cd2ad8886d06d39c1d6214b839cc9b0e634ab5f3092161a7277c823ca79389f83c269a1574347c26f4d84a229f10f23e12b19ea9441d012021ae0e34d1e2173714b359ee85c1c4456223def2b41c9d4a23609b3494b3fa194f1033f3ec46262ac9b9564b87ca7d170b193cace68311612e8b24e6b0d6bb408a11629f14b45a568325652d3e6b39c1c2ad3787a6c4fcf9a18f92c66e3dc8886b0fa71175624ddf34b8387314b271629795a3e132d0a322e95a866e0b19bbe51e12b93a6ec13e54e59ca2a6f2128c9bd2e0e0a3609f24bcdc58a3c0ba7390937588734dd2951c1c25d76948a39ba1e8dc4cfa14e95a2f0940453834cd67383c8422e0e4a494c1c9c9279290b0e67d19623374188d21e8321e8b53839c1c3f92e84cac83a2d1eb110b2b64fe526b8386b156898fa8c1f497a593723eab9fa1e8dc4d4a20294aeca340c90839a94973e56289c3d3620f1126e53c64919133d0529748190327a6c284baa7958b3aaa8b27eadaee0f2125683895aca22c9bbba9424d5baacfc1f5165dc1e22b11165da1e4ad3f8dc4dff1d)
(k 9 14 0x49c9709793c6495a3ed31fe1fd0b172538ba8b1a66b83812b359cc8b25dff234b603210ff4fd2e8d91b09e59aae1f130a910b8ca2e1e10647aa441d13222a787a2d1a4dc59c3d4243c26e6f395348f9195c8832568f26e6e465ff114b83586b4b8ff1ad17070a1929279586b12b399fe7f42e0e8311f46916a769ac424e4fe168326cb39b81ae468d2b685c644a4d65cb4e0e1369709fcb51212d44d5ceeab34e3ea30b983a1e485137f8286ff2e4ea792127f8730bb56da6ff83c8434c977f85992f2b2527fc1e123fccab1aa82068b29691aed1a26f6f56c459555d8ff1ccd721116b169c1c55acc399362c483a57217f923898ff203212c49fc4cca97a2845c6495a3ed30d325c5c9fe8b83a03211092cd1b9ba1e1071da35a646483b4c1845d7fa35164dc8b8479fe6e7fcac458d70747d2eb121e2ad0f45847e6f3f43d2f1352849d56a514241c3cace3a21e83284508b983b4d621a447a443f922a126e53a0e5c91ed310f85a3aab52c2481a4e2e5ee116a50e69b1ee45ae44d828a2c9b5c9e61e1263dd1eb9107458f747a95a616621d1e4d9d49913245a9557112520b1858e7272964da4e84c0e6e226bb1ef03137589ee899fe3644c21d763f88fa1ce72755be64aad))))))))
(br 105
(br 83
(k 9 15 0xf914d84ac45885d2753e27c22e0f4d849f2a50d24f93224c87a0e8b2156225e58a154aad0f727a235eea514a83b0e2211743e7aa521e28495a7449d3b173de4a45d0f9eb0df20399865d9ebe483a343dd5a2b64a1ef6321c3f92f3e4da0baf939cde7aa584b148395626cab6091f12e92ac57210f4dd0750ac48fa6c8fae56a1074ca4487a6c274a37cb0d8a47c3f91613a6096af935cbc1760f2108dcddf24de1e4ac8b83a3eb152c742951e29572809452e48f3163207352b048f31423d4ab99588ec8cada961e256c311ab91725a9215298b1d8389f23446846aad1b2373ba6a9412f2ed354a1565f08d9565fa6c9d4f0c73b46ae43693d23655d34ba6284291b3692b46cab2ed354a534a2c445445fa6a951ac305597323469271570352c763f050f91632384a2230cb18c85c9866b09acad86a1186c58b85cc8c40c642c5728d84cb14b92c5599bcc61e304c51114c91a1024cb163a58a6c4151a2342592e8558ae4274b12066dac858a54733dd2e20446d3240a5582c38fbf42244cb066a246176828d4748e91ac323a629869191d60a6490a4a4c4c39e861c969a4bc2e98a8d10ac394a3aa5818a0a64a6a351d8082e4c52d5564cd1b61d352327a8e93e2158610244ad556c12369390318281c6ea290a960a27447656c523abb12b3589bc75824ad8a4ad1f5ca9447d7628a9ccbd0511b2195b0e0e26c8b11d5298a6096b61cdc5d88fa6c8b52ae43e58a6094a618236431d0c53066f3527b0525e82be53f1b24648cf91f2954147610361cc4296428eb04aca7a8ebe66e0c32366a2548da0a3b3112a82c8e3e18a46a43413e4a0a7b050c52353f1dadaae1ef5)
(br 131
(k 8 12 0x18a163055d85cc15868721649df21be3a22d0b62882c2d1d5c8f920ab913952c75090a5859f7275e862c747fc144165a8e8ff46bd456af5763d47aa842228ece48b24f0b3ed7aa308b292929adea122bd24e7ccb496bd52a27f5b1eafb0d70b51842cfc53d0b332564fe172782a95868f2124bc4e91ef9528a32c44ea544ea9586172b11217f86b17c8b3e68a1fead2c4eabd0ff419725188fae5623fc4eb04d6a58e91d17aa50a5948a547b0c5291d5894906b22d4b215ebfc1874d0f64ac8b61d151d5288f1f68b1167d97d1a50422dee93d14514ff7dc857ab98284e89d3fe3aa51212430546a3ab92ec274b93789d5289d7f84eca54d4147d97695cb63e1e44bd2b4fd4b0528cbb8eb0dea97)
(br 123
(k 8 13 0x81ad497af51e5c8b987c94829622e462bfd035284bd72a547c6412552a7d6a7e8c3116296169f6289f04f9f3093fd7a27d1952a2c4257a5c820c349cd1962a7d4b0b47847a6227cc362c443f8a54788917af90e6a54fc2462c04075479fe975e862a1c8f52884b1462cc4c10889cd8aa54fc65373708b85658a7384a0aa54f8bd0f925d7b0920a26ebd31612a52e51e4641bc8f5cc142c4fe2b67caf51e51460839b154a7ccdd3f094dcac52882bfc5c882ae4294c6ff5e9ad2e4153e07b7fa7cb52f482ae43d8adad4bd2e60aa5478ff119505379ab146193f2513e618b93fd7b011825c98624ab91238cbfd7a25c9549562fd28a949861dc9ec0c27ab52f50a16b231334ee02c10fa4aa96ba54a7dfe294bd23428a975e9bcc35cc15371f)
(k 9 14 0x738490952c2c3998652cac5590b2227eaad871f04acb5354057a4d4c56193123e43d142f65af95284ab05fafb11b23a2ecc17a9dd278f83f5871b7d8ad2c4bd4446282166b09187115ea245a97a04be5afb2ead5eaf91f60f311205362ad3516a817ab049d8b1858872551e1fc4aa231f4d885cd496be49687f9ec449790a2d4ba60bd5f6a59bc3c2f4b1247053b891a07053f50e23a8dc160214a9f232588a5908bd2c52e8b17a2328eaf4475eac3458629fb192971d55a3c8e88ec2503628bd2c5fa48602474234a55c96a47583217aa6e6e1fa7acc52f061cc5ea7ea547aa94099aa4ee81a4eaba694b051019083aac63a2e4c34bc952068bac5fa4f455977030bb2e51a4c94b217a8fd242bd18c4d87517c950d280af556770d64dc0e0a970954164e17a628b1255fa7a82f52f3310160c9e0aab0f5909621534d3060b1b3b888ad46092120c1452ac44cd218294d7ea543144aaf4b120ac1ab9dc90cdd369f8f8a54450110a5287988a029f12f8495b22e27c8d11a6980ab49990a5c4a89ec450ec50c327e3616a61a345da64a590bd414d5d97a53442885a6a0d4a12b4d2f583274f852c645a8995dc842ed3e52c9d0e3044aaec46ae41dd3f46ac427e3e93897d6c9fab69912a52b0642bd4bc15f6ff))))
(br 97
(br 123
(k 9 13 0xc50cd84c947c91f46dfa11352c2452c040fb3f89854cfe0e59c448387d899668faf42cc1673f2fa762626a9b8fbf52f2d04dcd507668a720d8a42c1fd3b4b0fe4f966cd0b3669e64a29c9b07f92acc4192513b3510e41c2d66253254db3492859cd446c466e7fb161227a2ce6acd11b9ab15f229c8d972b317214f357f8b326aa78dc4c4d826d3e59cd6371f7ec3c538c141d1a1162153647e8a26dff354b8539ed0709d41acc4d94241824f4d41a754ea56289f0f6a71628323e970954b8b35e898c3c59a0c8fa5e22b946c3d98244d1f4bbfdfb1904dd4a669bd3627c52a85662cc85c1d1f14a598b385883222b345cdc0df5b4dd4e1fd671b3290b22c4f8d71f21e4b93f072963d8a18da9ce611f4baf45393e5d11a47d2e254879168d4384baf480a3e83a353f1114e1f48b83854a6e3e6f136419451174d46846a154e1f445a1f4310b1f4ba957222c6095b13745d0d2e9b0c15098aa1a9c458a925d36297194851b53c043d93e4b85b1fc974dc7dff05)
(br 127
(k 9 15 0x5d2850f1034790f40d4e222b14bc64878a3c3cbb25df60ce5d94a4bbee123ee0221ea513653b0423ca7a5a423061e978c8889e44bac50f14a609130eab14bc663abd13e40d4e5d9061769544d567d8fb87a021f6892951d2324442ea95f73d84b142552e24e9fa9447a5e6e8793513f9aa5df623d071275283fa966a4ad2725651d5b2eccf354bbee122944cd2747a5c5292149d2efb80b3433a2e2552e2069d538978983e97c2f48d98a9e1e19ca70ee40cbb12b0f539ec8f92a2554ec11725397a899134ad1f23c4aeca85588a5cad1356d1f4aa5e32fd04bc851626e0644c8fa26bb0a78e846a5e2f330a795a3f03090c766645c4683f8ce8d53c8607375589acfc4fe522368252d3f9aa5c0b194a3e2f1b7d92108d908fb98d044d9f6478fb44d2e1fac14c54f351364dc9fc4d2e157374782968d3c9633153c761ef513343c88a9a2334d52c0e6e2248fa569b884a027f7da964e177278387711687cdc2ee3e535f7272663b93343e6e4aca6bee4ea52663ee6e3ee4e1f7273bb047d91608d9f94d93bed77074f828656294c155c9c338e61567f2f885028d363e959cd431b1830f0fe4dcce0f6a13149512b4dcce8d12b4dccea5a6826e6e6760c0c89a3e11b545131fa68951458faf58283aed4e20e95a8493beca188b9ba0e7d93340e567320e7da7c4d6863ed0f40e6e50d073ee4e3f5270a153c0e5649c60c0e3f8d20629d2740e564acfbbd88f29ce624efb4f9bc23ac146860a352a2a59a8926e9093741cfb4acce4dd131764dc7cfba89434acfb84847cad1341d1641d2b13626e8aa8c7c93bec2ac8b3b93653d0d82bd136a1850a6c5f2222ad128f9593308f469527b2ee0e8983e99b211072708f46936bb7dcfd2f05)
(br 131
(k 8 13 0x1771906f939770508d5dc3c829f631451a9449e567d852c9e170521ecd9b85091ac521ef53350243c7abed3a21f1d05da35f6f50a3859f64588d5dc15729f0c524e62cb6124de3a2ec85cddea2ed038c84657a7a98a8b1eabb8784aaec84a22cd21e12b2d25a94a3576f57d8a30fb51b3442e7ebb088984853351642d1941ccc859f613f52bed465dc9c235770f82a3c5d884a229546888d16322ec88a34a2c643d916a58e846888a3443e22a93d888ccd1608d1c50288a55772d1278484fd4a5dd0d4588bed9a11623d625d8bb8790f2edf68d23a4b4fb52aa5ea21e2367f1112a2f9334fdeaa524e6f117370fb93899a2e1e730a54451a8c8fb222bb93a3c27e45a94fa5e822e9aa528b1146ae60a97)
(br 135
(k 9 15 0xab2ec53cb943a6c46c889eaab3f8274cd55a366785acc26a8284acd5f288aac9a9ea82ae50f1f24e9a8f96283c90eb312ac17e8528b32966b177abec1ce1655879415161fc82a2c458f9304feab18252888af4a5929ea828a53e59b0b41820512609f2f52230507f4aaf44aa94205122f5f252b353620a66c2c4e8bd24a88b35567f59888cd48891184b140fe5d52873095ac9fdf2a0bd5f7370f5558f55c852ae4255565cbd51e1565cbd5662f41fc8d5591722d0612a66db460d0536f59b8668957a912ab0e27aaec9a85ba1acc6087cb34fd47421c955cbd6723342e682f51730544a6e3e09d3fd2c8b0829eab1295165d9565f28e8fa7e1ea5745af620ab95da6c4593617b35414a3bd556b3898a5222951374293788cd496a6a11752cb42ce6f357c8954dc9bcb49bcd622cd2124d4a3a7e95558bd4444097a47d1b355cbf43f49e96d96a96b27c8589029b0de40a34fda084292d4ccde6af57da5c44df211b3ccc42cd0a205823043dace27091f244d319a91352c7446c3faad661e43cc2663255e8bd08d4ac44424fe4ea9455acc2acbb9e91b2ee26f96281fd568dacc2ac7946df22f51d60c7c8d8a53045298ab3558a5304b35cc4e0a4947ca6c4968623a256b2f94c63e3e4c1296b389aac5998222258a148ea229aa3662b913e609137c8a914237a15671b7e84969e2729aace2627a0e69d9abe63e44ca792c47d3a0ba9d62cf498a36faab09ac7d8259ae4274fe4687322e7f6289f40d373726a1fd8214a4dd1b1d4d66255d4753c52962829fd663149d7cc6deaa7)
(k 9 13 0xb38d862be48dbd66ea10cd3160247dfa265ea404f909d335f2c512559a5612b598fbf43e59a4bbd50216666cb49bc24a0c042f4cd59bf66a23e950571752abd0f925d2acd0fe5187f2ec8fa8e8296b1622ab0bd9a8951764baf4c5888a325d4b1904ba365dc466a237113e58a12e5ed6447e7e0b93ca74bd59cd46092f117e8972ec7c94a2ed5b9ac6deafb051be58a0a9234cf1b7a85e83ca35ea97236316067f127404f992881a35ea2cc4a9ea8f24a7a92a9f7e87f0817caed8b415589717612e8f55af45db144bbf63246d27404f926681bd48d88dbe576c51271f23149a93ef58d9fc7aa5c234c57ac0d57372364450362897405038e91d176ab23aa2a5dfb191760c555aec88a5e662841bd56f99385eaac7317655976064cd2740c3e4de4baec14a73939334b82ea35760f64c8baa581aaea212e37a529b9cc25d4ab920652aad822342e942174a19e8735e91b3717639895c04fe444399753eab14a469253e57a26af92cdfa0baa906d3487ed65272ea542acfea52369a6f8dc163ea7)))))
(br 127
(k 9 16 0x48d0f21c3053e43cb1246fd43c645a98a7ea0a11b051028291ac54f89527a1b51a6b13e12e6946d6d7a2d447646bd1824251d91b16021fa4d67a8793da093d8ea6422c8193d8d9ac679184a91743cc61e48d1b28291c5c1e63b0fada3446d3246d0f4fc15eaa718a5aa020cd62825e2f334850346982ab7a91d33414e992c606f522e26a4da350e162b93052e2aca12a28d53bf64610e4fb14bd12f5e88710f2325d62fd8c87ea1ca704394f034488da66a71272d842a9cde10e8d31556894fd34999032a2fd4380cf3340d1b5153c8c2f4c611b2149cfd4fa06971034b8ab2f54e14d4ed728d1fa3f666950de4690e9b23a7e97aa74fb060b1f0b1235ea3147d828458c14da3445cd6ab7e85ac749fb345891af50fa2c47d7ac3c1c4f545bf52e414f53f491a62bd11a8e97a48dfb1753c4c29c9f18a53c8ca12324657a66a5c2c52e2ab212ab274fad63a4a51d2428eac44753258890a7ca746c8dea246a9314504a08cda2c05514f880a7c975567f2708b3351a3344aa3562116bd5393f17a5a94229c3e94c4746d2c8c9524cd1b234f8334aaaf4c72746422c534a94e5ca352f2182c1c45d3e12b01244a3a6d2e27f114241133584a229f62897055a352f350975ec0447d174bc459a06d2250e0a7174b821683214fa3412e8d26e4224f3d10e8392e8d9488ba7c4492e8d3366a99097a0a6224f0711a8725e52b17a93f0db2741c14d4acfcda18a5d448894693226693c1c36cfd6287182908bd3190920f21458b126c5c9568391e8d9fa5c235122422a2479183ed463e8d4652e17a9e97ca29019ea24585329717ac111a213333152b4d9392716d3e97a05d264767d0769508ba6ae51b2183a7e0afb)
(br 131
(k 9 15 0x25a6284b96b2d5ec242d64a038af56b2d88b343364aa08991272e8939756a4692eb19692d7dbd44684762a164fd1f7a91116a5e93f66c944889f26497808f54acb64f0517a254cd2053e46423c9d1e0bd84a3c9f088b34f547c14414cd09582895669cd3f234680e32d4961247d2749438cb5ea668cd5ea3c11ecd8890233484a0a908c5669ce469f5a8f5334466124459abd20a3e4c52f6123e491c1439a468d7aa7df623293af4669324657a3d51a4b08d49d9b1123a0b548d1a8cc257a44c4890f27828888e21c447c451b2d20282a232766a052f4520a91a1e11af57d90525a82b3448e4ef54b8a1038cb5ea66ad449d9b0519b0f07d03897c5d4acb4968e24aa35eafb11d235ea43c5f66a5d632919a235ea3348d828cd03b91f3f46c1447c9348d1af54b890a344844852691a234546c142ea221534d2222ea360a1d447a34444f25360a17d467d222919c482a96918a9879763ab511a11b115a92709fc86228d82b353eb9)
(k 9 16 0xb54b52316b01464f515623c2ea424f4fd918b1234a1494953e65aab7a839c8c12af9968fd91aad9a246cd246f5232fd5cc7c629ea6697233542203093d492a024051e24b4f8db34336224663ab95aacc628972cc4ab05fa5c89712e5cd0490a5a918ab23d1b9aa645465ab109ea349596be5eafb19a7a9053f45aa6c89b34f55897a23a1c59a255eb1f212444fd4259a3f48d4d5eafb0713f48b2f8cd3bc4d562271d41482bf43d505899f63d51e8d0957ea0a1fb237aac572087bebd41f288b350e12af5334ef1f0712561212a46d04f912b357abec53dea3ee2f1b13507992c459a1f68d11a957e92726c5aacc2d5663d8ada7e772ccba235831f8288ead424e5d82b349192e8d7aae53f0f0b980a267a8b944c46bd47c91d2e6023e5213f6261fcfd3148d7aaae823e48d18a7e88d7aa64bd1fa928f91f28d7aa7e46314fd4748d1fa9f2f63247446bd4bd0f95697a8e98a1fc4cb14544ba8d7aaac11ab9808c5888f58188d2e44a88d438c189aadfb231fa2ae3a5ec64235223f51b89a3a4f51d235ea11a8107993a3c1bdeb1b1021bd2346ae53e5e91d10f132e49388dcd551468a12648d62bd557058f88fa2705136848bd89c6c82a3a2b6a19cc5691a62a1e1222c8298a8789aac27c4693e2349f91c756a1139aa35fa13eb524689a360ab91f28291a235724748d4c87ea547c94223a794cb145450e3e69e1412ea1eb622e268d55bd61ea7))))))))
(br 122
(br 99
(br 83
(br 125
(br 88
(k 8 11 0x4ac9c87a2e2564f191524cd478c8b314792c243dabc51b064e21f190838c8fe2a88151c9e9a7d2369089092a7b09f3fce651cfeab24251e1260a0e4e0e68ba5499a8f5d283218cab42be4e84a2a46d314ac8cccc20ca3a6c9c8491715bd91b49d152a4879318da128ad241c4ad7fc86ca2bea8a4f212123fd1790db449e3284d34a4a824ac8495f27a6c54ba8d09dcc61e4966e4653115f419394d505370831cebf4795839ca5372ba51d2a454c140d062efd)
(k 9 17 0x1fa4eb0c949179aa3498917948369034d4d632a51123f54a22f355691746b24998d54a460d04509023054a649ab4d938a4a9b278488d3fca0a9b278a849e6f4d232a6a93350d3649aa46d061e30c45d868d10f9887d5bd178c9179a91794a943fe322356f2a62a1c48d0f6a9878c3504c18bb248b92733cff8c85091698bfe364c49ac661ed5a591743c64aa48a861c560e24a7326e5292e1ed326e262a53561e8bbf6b295046cd62e4266e109464df2724f17232ff6a893a544a8ff3dab48aa0e9b85f3e64e22a44d2e2e8d64a8c22e6a4d5fe8ba7614a6a9f32516d2eca43546ac961e2ccf93fe3735a389ac6d299b88d0ad37be40deab51df260b545461e57b24a3a964f13119998c10c39cbe49c9490ba42cd5395293960bfe360f6558afa8ef96a8f94fa746a8d55989f528a506d28a7cd5609257cd74255920ba42a347b5285d18a529447d5bd3e2844a9b48d6ad364f050f94f81ff33829ec69be4414d257c7f7caac7c93782917089348bb379ab0c1e5417c854a6b37183273fe0a9f4e83fa6a6926a49c732ea7ccf5694b0f2ad1555683dd2d3b2727645e6b1913a56b4d4a43c839f29f26e9db3c7c9376199e26e67ca461d06fa6f19e13761c1e8241e0a284a97ca046199e2bf0733e0a20ea12b682ff26e2262e27cc39889f7c93b4cc146970f4dd9f3526e26aad214b697696092428bb29a4a951b21))
(br 130
(br 142
(k 8 12 0x6f44c90d6c89bfd0711ba49337c885908b92867241c8f10248a941f34f42ac4a1a8a3412e509835b4deba81c645889f4e8478f651ce51a3fc23542c32363d9769f428b310f599944ea85aaa90f960a561f46bad9512669dbe4c156e1e4ae0ed3276a5a0e27657556c146e6e1ec1bcd37cc6c4faae9e4954d304aac85010d54e8a160d065727040956551023e881528a12ed769a28422c7b2aeba1753a819c8b341daa14a4ebe413e4d176ba5ca0582c5)
(k 9 17 0x61ae48ca846996623d1949d9249d1950a543f92569895cd4a8c964e23cb3284958ca942335d52b1434ca92a2a19289bc0e32294a923cb30c33ba846994255b163629434cabb387b27d4a27d526b15252a3c4aacca7a32c525e2ed1b4f9f2a11418ccae4e34c81a84304c54de06304cf99c644654a6a92f62c4c152a192c3c5488f1ed4a0f6a53c95e698c50a192a94d58491944c2fa7627d432b60c9eba6d2261377caa47c92b52b4e4221e7caa452b4e4a3fc1ac7b22c33a1269d6e5ea52cc958adc265ecf8c857a12b32563db3c213379dbe64e1522a4a569c941bcc95498a69c6c3da764dc7fcae064dc95bfe37192329ba9e53e061099bcec9bc6df25041ed5e69c665727a69f41ac8b97842a94cf4247f99f038ca1e4d45d26aa4a149bbe63656ccf3e471085528f933e6e2a28dd6dfe839ac2a85d33d0aa19089ba9e84c9c95a9e4dc4088517543395289cd3c5098b377cc6c4ad378183feb69ba9ea58d94f15f2b93c669a8d252a28c19aa4a46d274650926e508d559c843e68f25b28854252724a2ae4ef90c133e3292c0c43d0a9290f60cd69e40d2711b9aa3c3066ac54f860cd5212be242a5978a52435b0fec17fa0f7910195a6a2768d9c5f28f1aa468f95588d61a842ae4e4d4c621ec354acc2065643cab27e6a26ea7c6df2c59c80df4f5284d50293d3d56f9127679250f25d1034f529ec3d93552897a6f2129f352eb0c24e4ed665097642d512199a369d87b1f2ab93a7efa1a72144d0f06f59c9c939ec465161c4f6cf27290853d2735b4c8b978d322df218a81304f6a526e56e5e43cf617d2528656c318a315fe878999664e4c1629a437a9ef90b3a3b564eab172678419a72b18aab93a7eba9d))
(br 100
(k 9 15 0x25e9592fb38b130ca5509295991b479179392f14247b0da6950a59791743c8aa1e53c4b8daa443cee67c648d8a18a93187b4c95a5e45509b3c9d2a11546487a328ab4d4b2f10949e2e87838b4e2a11e691172f1ee3295ae9b424e69a0469d2469be44baa65e1a47b0ee67c648da1ed314b43c6f599763dc9d2a23687aa487a071910f599063dc9d622572724f1726234e4b0f0c1424d39597634e964cd5b11660d2c849ff2b5890f2b695c265f19ae9f44651546d464556257ccf3fc548fe69cbc52a2c348f242515b3a54d61ac7b1b41ccf67122e790f21cce28b15652879378793d87911b43cf2d334a542ac7b9382acd2d34a946899887b2242c63269a2cfa464f90289ae5ed31aa7c9bc0d72b69a366910997a1e49ca9839ec93a32b147ab49891511e711a645cc430cda2a9a645a842ee0684845bfd278a88b87d9d2a2067fc651b23693a0f151079994f98907a5c5d461152eb0c26ef98da8c989f28ca1283a2a56e1e7b2368ba1e95a2a8b2124254b61a323e6362a4d33e62a6b9791741c22f378da1f31117a692a49d457cc248488d9163dd355b878cf81c645688f1ac579c48b9f295a869b155890f1294d54a7cc6c94a82a29f23e4cf9ac244e5262bcad54c56268d1fe2948d8b9418782369f1707bb3c9c6a91b37518398ae8b1025d2768da568f0a93e94ab32364695d09645a04baa10379f5425688ca2ac12854a544a1469ae5e15d97d6c20ccf3e94b2522e49d0687d3ca0917af91741cdc388fa11719ae88308325e32d522a8d4088d54cad624ec35a72ff4bc2848d368d5235034128a4dd2f49e8292c5c568896a8d530d4a117394554146d24509125695b33d1a2846b52cd626fd)
(br 105
(k 9 14 0x11b0cf8ec045291a6199f031038ec1c8da1e9485655b3112784a2a8da7c4266e4ae0e87b0d4a20f150d68aa1f674691b2ce93c24a5a4f070a1928234691bd2798aaecf0f6aa5423684b564e234f983a8c87a1242515ae9f24251541c838a52062b4b21e848f98aced161aa30412e9f3115e61d6d4b4910930eb73506312d4af98d867a8412dfad50489028f1f63212d42a522a8d0849cd4a459e43054a5048b47849b058a24c8b067529fa4b0c327c4b529cd425d95881234306368388124e8d84b548a909456b622a8123656c3292819038a94983834902a4bf5091f315ad8b91424092d032a30918250c565628481a927cd3d278da94d72f0adcd53a304305022ea74ad8e8619569d7c87d49d0345467ab70f0d64bc2ecad8707468cf4ac56c24275f267982adc3c468fa508734582ec744091b2f11acf35c1daa0d72f23a1ab5d84cac0c23c8d2ad0fb5d84cdc5589dd7516adc3c2e8a5cbd162972f35c1d4b21)
(br 135
(k 9 16 0xf75b167191f23e63627cae9f2a545a844ec8b30e6e3e462d247bada348d9762b48ca4e9d5591b2acbb2775b468ad29493a32b31377c9aa529378ea84476b65695b50a34bb211aa5291a24e362829a86f90a3576274892444091ac555881176c31421f2938d976d51161f46095d8c98b1d2a29abf542a506abf54222d8aab208bb22c305aa45a0c7c8245271b1f240a2daa24218b1d9c90b1b2ec25f255663a315f28b52a848d84b5d9168d14147460cd5422731d5053562aacbb1318290921678c55591d3f459a748eb15020ab38a7467956ad17655c9cc57c8ad9ec8b0adc76a24d66256e834b283130ab56c851a4bc60c4cac862b069256d072769ad3d2f29e9da5f13a8c74a89fb2526e4de9a9aa5e4ed3589c64236b61cd5d459350c5aea6a14ca31d0637ed66973111d17645ab4c62b48987bad91c7d46c854a790fd59850d3427e6230c9f50bf54a0f7312b7191fa59aac2ad3a0af314e455d05faa16a89a93522e72a1484569fa0ed5ba69655355b6acc450d051a950569e4833d88e955561068b14a4a8a1296833ed3425e9dacc2cc7d3dd6d031d12e41956ad8c87d548ad3e48ca621c4ad90d94a0931a795e45c5422d0a3fd5a07b42a04a92bef9a790756cadd45492ec7424ca7a6e831535b8e94953e2a4bd378c965206939534f98d351a2bb1923a8ccec8ca3b3715b97a4e9ba4b410ab22eba1567327d2a54cc5fab1)
(br 140
(k 9 15 0x15acf1fe89aac146a13e93a558a6a549d678853146d1fe6193e2cd9e9d9a8a581adfe97bf6b6c318a89aae3a8108aa852a5182beb73590825dfa2862ac3979158991b22c90aec8312a9091589aac35a622251550b0dfe3fd134ad031ff1d2268192f44e133567a348ea9a33e064ad2746dfe2566d20495a6f1d4a5fa3fd2726e94bf45d916408af22c7fa6e6750a341874d7f9fa204a146d2d2a1849126240b0c1f5027b081a89499d9acb9a2c7e846a6b1b454fdb68959175d203359ca849d84d5826b0fa7bad840bf65697978472748d9092f22f27454979864851b3526e4de9615681286731d89a944588b4b8fd4d54219e814d4184a12054a67a34ad90995a5cd653428636ff13b4b897a5ecf0915b14a7fcad2e2cd5606717ebe3fcae57d34a5c5d42fd4a8c118281103174d4ff5184ba0214a6b18267a849720dfe9d0ff9894a20d9ead90833cde9d14a4e502fd045a85215299e8d1666093913b4b67a0c5294260aae26d523a7e84bbf52a3f5aa2cccf0f65998224f4d67a0cfa25c97c547e903a6b3d1a47425d0a4abf449caf419f44262a4b8a94551e57a35261429514d33d067d22a454831ed1e19f03a6a343e83da5c8347ab4508479752e5584b9253da3ccf41bf68e5351d26efd22a085358f6792bc8ba5a6e8d06b1ee5e1eee69752845ab48d2369388d12e5f22d6795a5e1aaad3f6766b09db3d067d0a8cad3b22d2e2b51d235562433b41cc433d1519e8346a3a294977ea85feb1)
(k 8 15 0x48424f5d58c2449e3a908a52c5fa818c3234b1848d523433e265d2c49d11a3f5630925cac27e2e41c9ac4e4e0d5216c660c7483a34235869d908c322e90a7e06294c145c60c4dfa18a5d2043e9fab118aa68b17ea949393b81a36126b135236422c48d8491d2971714b137ea2c44cfd6a9621e46d26afd0c59c90a7ea2d4a40c851f2a92268d61c6c58a4289892d2d2b44dfa6292b53d13468809fa84caca590958d3c3155b139381822fb163a4ac35c5d1546d2c7ea3a8aac44764e4ad1b211fa17c6b4688d62c4dfe485132065887790935286267f0a514a9d90921808528a54ec86124a5413e6268ec9c4860613f218488e942a53e6268d1132c5422c6be4fbf48e88d49d3924ec1236f989b166eab)))))))
(br 89
(br 125
(br 103
(k 6 9 0x10b135899138cd1c14a50b0cd59a9fa194912924aca42c4ca4c54229298a55931585cfc5288b6493b96a4a1626ad1d3b8c9314fd3b7e8c32970b3e42053a4a9252971350b566b0f)
(br 135
(k 8 12 0x324d50834e92eb11aa58a76a91316a88358bf4898c9668a52c46a9564e274a50ad8992ac9226d5106a4ac632334a510e4a9254e59ac919a4d53989be44aa261433924b3166b5492ac5521394d54189b558b470cd11e951f2876481d4874acc5aa1527e92c1752e6325a1527ecc52da7a1d62bb1499aa629286295af914298a9498a4ad54394b59c56662a514b98b54ba9313687da4b252a192a0c941bc7b6a87b64cc59a2b72d12b314949692d2ed25630b)
(br 159
(k 9 14 0x2a4a11527ea54438fd4a8a38a93fc4d0b9aa04548a9304fe4b6170528e94aca1fcf62a4fd12a98a427f61851a272d414651e432a441bd464387e9946f4acc444cee438de3fa8616a515a6685292a691ec508cd4892a572ee4e14256a1c954148b92584a2acd3f9310fe7b19ac3548570a92859a7f7e9050bea306f93c4c5085f48b344c51e1ecfe3053937a5616c90cd3f82759a20a7f4ac9e120255034196a4b4b141968284ff4192a62cd8b88299b2730c872543353a4a8fd5097c2850e2860a142854a9fe3621c9897c4098349142608651ee6295859354952d25ac12849692d2a6c2509826528e1029d284c525afdadd0626d5097a39762a8bb478bb548577e8a494c4725a0ab2da4974948a51765a9888a9742acb6925f8591515a4ec94a68fa4e8a1569faa509556915153256688aa0c548fb257eb246a94f4e9134959a7ea04a48953f5495464a455270be4192afd949474a4fd42e5a90974feb1)
(k 8 13 0x57c42d1e42d5e4b53513a52941588a532523253f9154b68e57c6494aaf9597444cfe578870d596c4d1e89152949293e4b13162a28258ca4545aa52e83357e8cd11e12a813fb0c619f2a51761429521d52142409fd9ad51513f4feb196d3c9683fcb69e9590b9dc1c7c8956a88158891255922945092a1ed3a55a389114a875d84ab24a524a4ab5420eb7a55aa0aa95649050952a5926ab368e324a55dd3cde1ec82be50b15a548a95d84ac2616c912a289093090b40b54858258b65525aa92924198e8eb14784494248a16c9579211137cb34a7c1490921b294b8583c8bb4b28ea7c4d497ca943c87d4a87d8284a9e4af12b0966b244394a92a0a274a15259a53c4259b3119b494a94f89b5429263a39254ec92d1c3e99a5452d2ed26de5249520a8d891a88a54ec96be20c3f68294a62a4a5513a7ac4ff27))))
(br 135
(br 167
(k 8 14 0x1dc6a9bc877e86692a6f24a96a628754896a949d5b843ac4a518aab09d37adc875b05892c7b22a8b9d905152d52c496da437c9c459dd561532d0c57cce6374703c9847d262609bc309624d5258b8b723a989253f683273e8de5ba583099b090c52dc967d9d842a2b1311d42a2b3b0fa4e8791be3a354771bdfb4b45842a4e6698a79294284de45c4d56524a8c952d10e524a95892a66cc44163a476927cce6369323a62942505aa2849507b4a87d43aa59224c4990e3dc6450bf43eaa562bb)
(k 9 15 0x2eca93f50b061a94b15c927534aea9b47135618b9a0d2d2b1921649cb124ec9a0893c2e1212b4b0fa8ec2d87491475597615f192a46a99258aec274f646516cf0d5368792764e324d557a4e9653430cdb510a52c4f264d24184b9439874710e0de4394c379ecf20ba8730d1617c6f2826d4ed2e172508b24ebb1524599e5dc96962dcc52ed099dc1c232b1a492a35490a1e7225a872552f12d2fac5212e864841a3c9358d245da169515e2725f254b943a2e822ecaf17c4795e1730b2ed0e898b84192b271f22554a6aa26122743d9e48b21c64abccf0d52c50e2faac2f858b250ebb091204b11e4a1438c957c2e4a0f6cf10e478a11e452992952c45899d170b61d0c59d77498455fa6296c6f9d849d2d5621c7e98a931bd76474a0aded546c529926a91958941284debb2ae4a5ec526de5b2aca3c6c568a5255aabb8484eb3d1b152ab61827225c85a8a2b7b9fa865767623b252cebbd06969323a6a8c9354b17e98abb15a5a5aa4956e1566ad058b4745c4c25d021dd2659441975624b59221c9720c775b81751321d424eadc5092ac9232d53792f1fa5ba3223cb5311214c50e898b8cd19b3119b2d29233662356436514a6a848aec979695a6691c2ed4a25ccd6aa261213a205425d1e4274912429fa856f05024c85509225d1e63a17caf296aca0a8785881484f6a50a9978f642c7b988a119a9125682c90a51e616242cd0f68754b541ec8321cae952a49dcfa504c212a41984439067db2ac64b5b))
(br 100
(br 139
(k 8 14 0x53442e5e2fa4ead12b49ebecd15b9794995889c2ca4bf481a4e17ca17ed065228ea8cac589f2858589f3273f82d9fcbb42d1e83d2c819512be4e285fb41929294ad2f40c95c9e32969745052d89843cbd1910f2515a7e99b353088f2bd4623d2f29695b3415b5137c4e4e89093106a125e953785dcb45dc25038c91310e41b5496be495a361f5768f19aaf548a31467c9bc669628f5b8b124a94d2c4b529b6b34948b15064a9a98466a97273f892a5b6d2a22dc93a098623d625b2a26082ba8682226a16a9bc2858628daa11e7d08b509465f58a0dfb4f)
(k 9 18 0xb184cac84c4c20d9a212cd212b11fac38a90929e2a59b05162668ad8ff25a5bf63614156cac82a832527656c6ba0cb496a4aa914196cd46aa6a12e379ac37a96930af4192e37d6e82fd8994111ec3096c4e82848668fa4a90c2c450b34959594111f2d8992d8697095949412bc4b9124ab0eb641656425410a1a0cb6266f85cfc8d8cf8a9094544b55d2e8da4255a4259e478c85798647046e6a9fa849566aba96857a84ee52466c4caf519bc2590989986978591322a96c944390a3d8eec3548a48bb2515d19f498ca2b4f09a30e02574a92150918657c564a5bccf24c49aa6265b09a2864a26aa114341898a12a45d226026f2024243b90a3ed0626977ecbc33485a56ad8090b4a81773f50b34ad29ea592bb5cb626544c12bc8092b0b27e57c4c4192a1fb2f52c82a56362568389d3cfa2b482b341ed5e5b12fa490557d2cab0a5a95fa226835690127e57d059a612a2858a5d249588f8dd7c1ed1e49942af2d90544d067d13f1e52a12a81a49153350544d06202a525685a855e6f9282b6aaa6a0c808cd1f6262c43e942cd41860943a69b46ab352b65095368832555a20c4bab4a10de956691c4a87f558a0cac3faad074f84c9c2dca92ee5a4b49392d85ab496842e965dcb6267da092b09796c2d862dc1bd2a2ed2e2b4a6b3507278485652f5292730d2b2d2b43f8c33db345699a61d7c9587f9da0c49ca99d8a995a166f25e57854ab4a4b34c242c48d45390fe833e85094a7f2a50b37d2e4b07))
(br 130
(k 9 15 0x4251323a1bc37b0e3616f410af1bd532519b091213786b5b86f85b0e5610b4588b5b8df4110654a6aa88d5504df2506f5496e25c6f858c19ab0c3786f6692f0989cfc8991919a3eac682174465625287f509525b15e4591c509521754a6f929190da2c419526a16691c6f1196aa5e124fd5b11c5c974286724044eb04d22e44ab0456e82a12ecd456d0137942a561cbc808d50b1285019fade562de2623b010a12756e6acac5093a558a16ac4cde25a6acac609ab1384850b343d8473686d126afa5956532ca284ba2c4a528295a84b633cb2ac5067d14b5043553a5494b2b8085ba74a9294a22941ed4a4a87b4ece5024fcf916f410d5aeacb2b509be4b2724e5886f03fa849d939f56e254b10fea50fea10a6aa32722d4a0ff4b22d42470b73fa0c2173933502509529089d2849cb3c4e95250542d507ba8a964e6f92885cfd87070b7182c510741aa63a4d4b71826ab14618a137aa62625626aa131455ade26cd8481bea31d466062c4a530c5ca4c8c9526f18a5487f5b8b72a2a937cfe3646ca8d2cab06d142cd55c2421c931fd422c44996ea12d8a107f50adc2de563dac5067d0274a53dbe54112ad5408559943e557411ab2b5089d2e495609be4f4f)
(k 9 17 0x2be19afd486fe7f1133fa2a81d3c8b840612cd44cfe2424a99b5f04ac259a2b47c9aa40a76274f37c9c3f99e92986458b130cb74bc85abccf2e889cfd079c858bf4a91aa679fe9e05b9fe9f170fe2fc5450e5e938b195849cfeb12de9f0924e30ca597c04578812c4a53f92767c4cb641d0b2172f093294ff170ea4096e588bb49d4b091023356242d4a8b0a997916c32391345c2ec9c8991393a2eb728e45daaaf1620fab15b9fc475358983eade0e1630993b3d0633cc329e61ca42530b6796e8125e49d4b83893d2d2fa7be410eb78a9135da9449d0720f0b6692b41ca5a7f130fd8da274f54b54de2274129256e7f0b0d244cfa458a327f138bc7449e0ef9097c4c5f2ea123f434add16b120e2261217d074ae2ed52262dd16025ac56e549fb3f9583bcbc306263559a588ee30489a84a90bab125cfe16c34b8899fc92a2637c9c668284b1204fecd848a90f34b24eb10be152f937b362e1aacd2a437c9e274f55cb46a962424c3818275874b8988e9628311e57855a044aa0289b54df4114a33c959bc1e4a9274deab6a84988630a3ccf58c94589ab099384ad624ae9689a3c529276aabc6a9350b79494a1bdaafda582dd02529ab4b24eab8989385ba0dfa5f58d3e2e12d2766acf07d4987ea54939fb0144d02d52963b88e67ac419e772d893a42849867715e8b23a9459c4590a475287ea55016a9bc10e2549d61c05aa24c4292a4ea0442d865d58a5e5f19)))))
(br 125
(br 98
(k 8 11 0x1171378da2ef926a45493cd5f2a320eb0a72a6881608813fc9fa6f358d840b0633050e240889cd54d205122362a0d240a758245c4e466cd637372268299a1c489a866a44c9ca8246b3503277caac43905548a927d762268912737853d43139abe422e26c15589a913465fe8906f50be449cde7fb0546d50fd3550e24f611723dce60a898a34144a54642c8d82ce451d3451a26d5226ad4885ca2c5cada4de728708d26e8b2ec144d5395592927e7cce5171350849e9b19149519164fcb43e5162168b26e9f8293f4dc6aa9a9151ce582a5)
(br 92
(k 9 13 0x27428c8ca569a0979aa84cf255fa66a046190b4653e484a0bfc5492f3520e9f9fe9aa16c326a4d642cf4e99b0505d13356d2f3590a0a26a4f9c44fa048aa0ea10972e91513f3f35977216182970f8ccd44e89d116af4890221c9550ca45793e4dca8a87072a2ff9493f43d3750e6b2167a341ad1a23c4591e4f9aca399e35dc5fa34c23da66d0de4391e23d864fbf447836a3c8cd353511644ccf3935a3542033d2a35cae9b1920b396088b1ecc326a9f23225da6ad2123c93e458be284d68d90a945685d5248192a52909214943fe52a0ab4839214ba2acd1092e94b4d9384092aa4c946793a04b9fa5ccf1ecbb2919b1585897214a519e52a744b9fe5295d4859ead8c92724f0929249e831529246ee221c972beb61752b290e625cbb2129a5288fa39217f94d8bc651a2b325127a6a764ae8f190af8b8859ed159fca5fab1)
(br 86
(br 88
(k 8 14 0x9f11a9723c484e627c63938cf46a0c4a9154b91612d8ba6e734ec4bc4cfe44c4792b5052a738590b0fd67cdc90834a561622a837ecfc975914185a2a1ce2e5052989844d2e7f226cf23c9f91967a0ee24251546496889a2a7fa08cf23e325dae8c127e878849cc8d47a5c8cb3d2a1254b4533faec8b19e45d13454fe830509fe4a898318ba7f235068f7cd1c33c8723c9f13e6791e1627c23c3ccf8c9594a5fa425210eb2d2847c95f909e4fe4dd1329a9546a945191543d160ff2544d5d1169524a4962af947b2449e2a15d87a2b4349e621171549e52296a3a7641cb496a555d8c88cd0642ff)
(k 9 16 0x53c90bfc4a8a106bb597434eb6ff9091912f219a9472273522690bfd5644c951ff2110f466964dc4ac3cff90857a0e273567a34508d22888aa0c724b525454ba2b249e6a7124ec15187f2a225c3d9e48b1cc7fa197493a1f3590844c9f939210e2cd44e1f350cd4951393843e672711b5064266a267f22666c2e6e13548b34a09279ac4e9e6f5592519b0f28e66c544ee861bd1a0a70f9ac84948a121e9fc84919a929123355dc4d9ef91353e51a494f610685cfccf06f98a3220e830f232ff13f85a3625a989c4a187d650e11a690d342e5b5950425c839eccf948ff21c6f98a82914a8424f937a6b2724e85cfc7cc5cff5189b917a8a832d0ab8ba3621c38aae1e0ab93c3c93c5c9ac6cdf311563d836c5d07a8a83250c215641d1c1ee4e6f2a33538c259a5044fe82891279489fa466a15727a0be424576cf89b5443c7f458af928928f948db50e20e9392769a7f254dc53e52234d342d19a69174650b9a9f291305464a43da171910b9f9292bb0b08d34cd2d5a587e8cf4fd0f859e42669fc2d1b43cf2d3accc49890b33e324b6b2c14a9294d49abe47c94f94893d866a913062607b9a98c4fd2741cf65653e4b4a11e5f27f2760ff43949092bd339aa34968954de5243d3f4deb2d390a94929370f72547871115b6a2c8c8af8aa0c878f98b8fd2a62b59438851153e49a9f2cf47a0c5290a8aa2e260daab22a8b2126a86f7c9253da3d9a0f61cda63355620d17313052a49ca913b34b4d0b1843fd1241cff2173f3d9c423caf7c8f91a73544a848aa32938838bb0546c9))
(br 65
(k 8 14 0x1bc46921335863e49fc153e103291a666cd49f1a6f913fa6890a330f15b545619fa9f139a8a7a5412b159f976528d67abc235f21fecd19b471ad863e49fc153e1d441e5a8d0ff43a7487a26fd21ecd6aaa44851a6490f6a9594851344905355820da7e99ac90ff53e528d8a8a1a9e9d2268d7caac2748519e7d8c85d15e9d1153fd3e7d10995a2a90b34e23547fa74cd1924b515485fe7d3f8ff0962bc1cb6a2af9146428490f4ba5f0af2e90acf4682e8a0a533f40a5c5794f12b254c44a903299fc55fab1)
(br 47
(k 9 14 0x48446c14398d336a3c69a5c4fdaa3f59229aaca42d31a69f232485a620a7c939accb46d859fa8b52b049092a13f66b249f0fea5089a7e572ea35162729aa354614ad323c20e8bca4ea52a542548ab34e681286a58cd2567e2829aa533f1294d4e717ad99e8d61abc2148d3990e1e4852bc41d3785a8e734784e85d969c41767efd4b93312b152347f07327c5d9685b5619f9762b0b28294a622062afd0a58b8aecce8e2752d7fc651611b5b4644c59a46b248cbfd46b1025eb63f52a756189f85d93c153e3f47d2629ab343f91b4a9d5923f4aea427d2ba90b342564a9489596a425d5889f12d1b66a8c98c369fcfd52aec6a94a4a541182d529442e5252d34ba254da26ad528ea6a8235672957e905354f91432274f7cc9d3a2c4648fd6acc59a43d2120a8995b909f3392627c8a34169b273349495ba08ff49e9a44cb7a669cca69ea3c551aab)
(k 9 15 0x27c3f47f58a2c678cf4393ec3105484cd3793eab0cf45858aecfe1cc8b1fd5e26e939359fc144094ab14f91759d3f0c334e7ef9186275568915ea51a6cf43c942ae0a3c857be4cf4387c99e7d2756230d0517661b24d512eb1669c415ecf438a54b8b12945894a975d82ee9e91272a7a147ea2487558573fc529627f14aaf45c4c3a87f6487f8feb14b98227c5793efd15e2674d4fb4c9c9076989f5d9fd4a216a52c4c30b14594f3faec6195ed367a5483a8e2acb199a16242ab878afaacfe1628b242c3678b14a47ca6b1b26b191624d51b211562ae1e2acfe30d9f372363e65a33e52162cf8c8f919a50cbacf90db4e22ac7f0bb61852aecb13fcfc5d962224a555c3c3e64e30e7e1be0e52abc34d5e618b130d76cf928b111a21ebb649b464b045d8af8584b3fa9485a32908a52c51643ca7c65215db3d2a0bb3fcfc15d56324b13e4a55dc3c42c579fabc354a59aa42ff13f57896a429acfd475db3e2677066c9d37558c129451b0e7e2ec8ab0c2a53a66aae9e14a2151a53d62bb090cdebe4251b1c513a7aacfe5b4589076a81b66a7ecfd0752c941f283a36428296230490b0d4b3718227ec352a553e2428ab0cb120ebb679212373525a94a6a90abe45521998db6d26290a3219e60c8515b3917464b6a2f15a79314a5394860e9513f968a0a36421b66b137f9ac548f95886a9874b28c8c8c33693b052327e93ab11aa58b364a19abb2bc2bd16b10e6258d641ee28cb0ce22ec53c9aabb478cb0c235761acbb619b445986af8980de3b46b0c234d361b2430d62971a61b47314752ce70b0da6b61a945d9071b49f9a71561b3d2a8f))))))
(br 131
(br 80
(k 9 15 0x324b733c9315f468b1939052c5035ba0c324d52344692d1f64eb123a33cba1748d8289f99e7d58add06125589fc8f23acf498b734d872b24a1bca59a7254cc495173f91e4b49825b5b9f84feb689cb5926f4cc96c944b59247c5d4612a4bda682d34cd1a715095334734f94625e9f9bc5f1dd2e08125496974549b9cd1f2d61c2c3e91a24f414cc54c960a244732a4971be5a42d1d12e4eac4b72a66e424afa4e33e16b108d5491719a969be16c904291b172f88d378a0c4d2527f0b4ec9f86f33e5b5b3eadd4613e3e5214688d64ab450d27309430ff510711753f273eac466a0a4852d6a92d3548d64aa42972d8ba1249c939cc25a5f9fa76a307f9f8ff33c469fe5a60d2cfab7418f92b43eb541f5521f55ac91334266e4aa4aa503f9ff4190adda620a96aa454a8c90a5a12d37a8e7eb709f468d55496f2b028e5b3f3789f13f51cb66f0b12f4789f99f5b51b4d866b21292a0a4fc3fc244fa82909f4c39692719b2541445d213e9872daf9214cc6783fa94b79fc9492b249f87f23e2e24c234a52c55a2c4e27f3ecb6960fb274842562e9399ac90e2898b7848c922e90adc93a7cfa2dc7f9c5872d4b81f4ba9f0fa848b7a09dc92a3a61a3c66a9a174499e63a5387aec296a514b3eac5761027fac59a33435cbd1a44c834dc6a92d589c44de5e07e2eb0d2a8da18cd414d525e8291d4b626a5628cd2570545466a2aa0a2625c6f618b11866b0a54bc4e2e12f1333559958ac853a5c95f32d8588d1252e65e17cb9908accb54d4aa95a68b)
(k 9 14 0xff2945dadca189611a6b528bb5bc249891e0d252a7cd613e6b23cf66f11a1ed0b7c91d3e4bb5b880aed4a7d16252a1625e511c47fac51a2c56e8b0f933c8d24a90ab6d53794a0b747a34469095296e975d88d45c3c1f52e4a86f184b14783f9fe972549988d67a3e560fa30a5c424c28f234d61bc56e2e1bd526b0a4c95413088a9ad17202a8c944691e4aa034137c2d4625a94a2b33216808fa30d041526f5187f2a51f2507349d2e1fd1f093db245b8a52dce616f4128e1608f4a93352e42d511ea509523c7da087d99a1228c8f92b24f623449d2f379fe47b540be6f8aa4ac9115486662572f8486112296a8e4aa52dcd62964851ad51334ad212f848a428d35a9516d3066ac62a928b1a687b2dc8a88b2ee428da0858a2ca9079458bb61a363a2164b94c27616294f66f11a1ed2ec316e8b04e91b0b9986698427656274f66f93a3e0a0b7a0ca44ec14529863d92941541494c38591d414a545a3da6b90795d83e54a7945845a9416f413e93343d168d0f6459299983b8beaf2e45c4f951ade826f82849cf695abca92b6458a94552b3e66684a95a6c5))
(br 137
(br 98
(k 7 11 0x1471d0818ea848e896cfc22e1f15a0a34509830506f4ea1e02ed764f4150be41168d5795a548a0ab4a92851215305282a17c849a0c41a8d82d502e88b9c9be0a1ac81146459775146927424bb14b5766a4d4f9576721bd0f5d91943e2a8b50a948a853d3b277c93749c468a152844915832d8b93711a2948937d3c4e91a51a0e121f28a97c8e842be66a1765fa0c3d16ab)
(br 80
(br 65
(k 8 12 0x1211fb4b0d554cb411b4190bfc46c3c22eb130d1e8791730c8b7fa5c1f63a64896c5c7ec256261835c74a0a3417c8f35b0cda28261a3461b2454b55133f16e61a0a30d921fc57c849ac3c9a94ba0bf5aac10accfd92495214ed594a56249c46c84939fb3fa089fbfcae82ed0e430f8ec549b9354154b11a8b4ee7e1627f0fe57aae4e1264ec8ba3ab7211271d87be48e8d5476ba7c927958243194d4b74b4ec93cae4a22b3b0cd2ba7d5893546cae1223225a6a8d6ff9ad2cbdcad86cf)
(br 71
(k 7 12 0x3f49d19ecd4746d0da8e984454f9549bc498af8599e33cdea314b3e51d3a91d588f92c48d21f1d3086d47456be48d37aec2b4af64857a3b153e56223b1942c3686d8a9fcae92e23b5142a724e51d8abf54a8b03267e9a9f31b23226a9ca9440c55fa8ba394b3580db2d35d2d9e4b49bce5150de4bcfc9685865b3f8ad2e164b4b727e6f12a7527e9aa3576c3)
(k 9 15 0x4151d2ec8b0de3a91ac30cd49986c90ab7fa1e1465dc74c3152d508b30e6a92b267e891165da124652d4756211d37cfcff61a5c5888d11a7ea4c57c2c184ada59fd161270f3fd5608d3786f8ecfc8ec3d760df3f3fc42cab9ca96af61a9450495c74a0c25265581fe3aa53247eb5516156a5abc2bbfd86c124e2ed5b9fa5e2131b282a7d2cbb1628b2acfe41493d054b282ab578ab2ec8b87be492a1213f2dabc9702e9832d2d8974b6184765b3f43d76cf0c1456ce2bac19b8a525d1515af911d5292f5051d8a8b74d5277cd3c28c8b25d92544fdba88591a7ea94b78ecfcde07ecdcc28aa9453d4abb26e45c6fa7aacfe3048ecfd3514f4fe5b171354fc52a2a60d2d164b5394d556c32424b8fd4d52160a2a4d46096e58986fd9fd05fe2ec2de3aa310593a7e4be5b2527e1b66f0914b4fd3751b0d9e6b2165b88e9d48d308b113f8e8af85adccf3e857b244feb67cadc47535a7b3cde14a589fc58897528975b9f467885648b74b9bd7645456be4505f24d61f250f993c5d563e4c127e8a9f25d8f957982c90fd5d9373f87f3f5aa1fdf22bc96a2f3f8587f2bd1aa526e8792e4767e7c8ff1418cc3e2ab11827ca2aab4591b29f2d12f3f156458ab9ac3ca087d274975b9417e8ab46dd48597614a95272c14587126afd235566d08da58cf9b8bb297190d6c1458bb20489235561770f1414e5fa10b0b2ed6f3f4bc74a5885cfd465593f11a613351545abd865f)))
(k 9 15 0x22f1d33cb111e3ea8c2dccf3e88f33d3f84858a3e2ebb05ba3c2fbfd623fc8f52a2c23d090d6215165dd3d4a22d095062a28d096784599e8d08f45a947fa128bac52e234d5115479feb125692a12cf41c64478fa1bc469f4294b184a5c7c9416a9628f5d8f90bb8e9f2a53544788f4b87d41ac45469ea0a35170f0deaa8ee1846f3590b2c445616679851e17c92896a5c854568250c4fe172d3b9644292e7d0de9792d4d51511a5ba17419f8977f9ac456162c54131892be56e8f4588b1154b5fe117439f9ac4b9f4849419f8b127f418a9157c9254259e8f41b2441a121dc3c9152e91a5f4587f10f49e82aa9bc8b1417c98211b41879fe772c93707f228df4f3fcd6ab08b4683fd174341845884a952f2f0b12951661bfc5694acf3582b56246c544551646a9484986cf47858aec2354a8b0b130cb622ab145a0c8e9625285891b418aa3e1e3348d08d4754a6099e5918267a0c4754a6099e6b1862354a13a669770967a3e0ab9)))
(br 71
(br 149
(k 9 14 0x14b33445ac44a99a19e8b0cf4090b4ab0d624050b45c2952a6f27e8d98458c245290b3f5628b16e2bb3340e16c39ba84678af0cf50a34d501ae96c350a952a0c350a04d521261a348495146861972809747eaba9550a965e30c2dd16294b761a5c5b82ea5d314568e2dd9e8312614a933088a99e5d0ba7ea951619e5d0968d2dc9ba9586a158c64574af2e86f11ac34a88d116174a51d48d61cb44a62a52bf56211aaf2c446b0d9a09f92d2f0911a58c54cf0fd589334553f85a2c4956212eb1858612c6124bc2a69e6b809ed5ac917233d5a202ad08d167939bd5ad527c28572c306f9883993f35b0d42a50da2b30b405721ab0156b3d2a06f64885a1261529094690967ab45090967ae48a94a49abc1ac2e9aa9552835a8572c397b4c235275c8c31095b986b94b8a91869716e1ed5e35552c510645986a19f88b244b10c542d164cc9fc2d86a10c599a4a16f4f4593952d87015288b2dc2354ac310b464d39989d336124644ec950993ae59f05)
(k 9 14 0x4bc978a17cc5497c24a588b22ac39793f0e661cbd2f0b24e2dca514b17a58425772714a42d2f175886130ca594b3094b618a5a2aa520516a114a2c4a54585cc2d869797c642bb2f7e8579843098645cbe2a30cad0f65dc9e120e619e8a9cd5a4555e61cbd3f858bb12a6d23422e96fd08d5db3422b4b45ab62ec905c8af308fb4b49871254b90952e4e6c38583e87930ccc3e879292b130c2c0f256ac4a530986b93d8a10c9568815c9e452a542d28ac66921ed2a26341455424951d23b155cac51615256a1c1ec8d6a8c364a5456942cd05d2de929292a25d155cac5770f11d1f258a0e4a096be542938b91d1aa588d38ec94c3142294893793f308a1618a14b5f3173590310fa09bc81a1e7d1f233d462c4cf3e50612e7cd042e46a94aad30b4cb613e7cc9c94984d7099d8fd15d7ec64b7c243259a14a58bf697170f22e60a30c69a952a4cd630f458c9266b11054f8ad649866d23a266611f50930d1a2b59289105998a12c5263f4854588d28586184819f50930da6a51a63255a1a6611a65322c69b0d42f98d8a90f930ac41bc614254ab90fa3788094248ab4b91425ae3619246ab6126135a8c5b93e5290e2b6124745695908735d2d4a6d17215952d755b090d62950f333082e946ad3eb4c588b92c49646c85505091428ea1f5d9d864ab48292aa51924b8a53e542b139a2c4e88d07396a54234e62eac6661ac4a9a6a5368aec14a32c63a13a36a8442a34468e48ea9a9fd044686b52a3ad35cb0e1737))
(br 65
(k 9 15 0x589873f1fc609bc2e99a3091a9f33cc50a1324d3ac99a2dc39a7ccf90ab458a0ab90a19283fa862e19ea16191913f3056e16e5898292a859f0540c3e69e1f2a19fc5cd74b0c182941485258187c8a12c4ada09f61e16e589fc4169a609f29f33c5896e37860dbd3f03090a7d7219a90b54f9568a116d630f84cec588355426f1fe9612a2360ab911aad10a398b73f68248ac61e8b13e87893c250faa84fc25170df0319b0f9890322e8195f49df27e9bc8494b8b9fc4680e63c976830993a7c7c8713c8cd7ec3d4220b1d1f2282c18299b0f22c3060a66c245188da5c5d8aab1565c8c320467b55423fccf19e7fb54c9568cf11633d42ff2027e92e35583170ad64c548a854b262f594a8ff4fc2354233d5b290d32accf2dd5a1e42dccf9b975420f22ea85ff1d2027f857b3cff56b564208b186a164c549a937949aa27e9733c67a8593096688b97c5596e45517649fc4656e9f19232612cf23a4c62e33e32ff1473fdfa33c7ebfeaab912752dfe45c84a2e9f4fc4765a30e32ff4b8969fc9f1faaf25b3f8a9032b294c259ea1588ff11a2c4c14e90966d54035c75093eadc4256e6d9f82ea7d3f49d824d484adc9096584c9ca6a522748daac659ea10af2ac9fa7cf62acaf27e2064e9f60b160b2b)
(k 8 13 0x8b19e7f8b1294ff33e3297212578fd15f0b12f0945b24848956499e5bb4c2424c52b273784a99a52c0509a791d255212668b7faac618cf458cf3fd2e24c46a1654a5c378a5458a55b92e6b82867c850519e6b69ae497860adc305265b90130516a5829a64048b14a275830533556c515e5b84bc24849cc928b1849fc2964e6f2122071d4269ecf12a2c4b9a0858c1666ff498334af67a348590b23aff9683995f2f3fe323150912a12e5efd42e6e2350b82a94232859fb375292f1fa8cbfd2e25d3767ac5161bc2f88ea94df4f182af2824748533516ff55867a34b126ea505d45854cbccf25a5c3784ba589569abc528de0b18ca434715f90ccc6b7faad86a1))))))))
(br 103
(br 89
(br 106
(k 8 13 0x1134ae96af40c10290abe96424a71fe7621e164589aae4b101fe6b1356c4eeb71984987213cc3c24e6f29c3e91641d273794e814e853abc8b14f01485721f451e9241c2448e9241a2ca758c1418653a74cd82829e969d8c90b2aea319a8982567357858cd52e0eaf9690b4648cc4c990f6465463e43ea17053fc949195ea793837c9d231164ec660624e5b13546696af1fc92925578ff0b16785a2e1ea109b21e1221e1641d472128988785cfd762161fc8b7ea1c4c616f90ee143674388b53cd61efb)
(br 92
(k 8 10 0x2dcaf2ec8b15e47576276071910b40cba2bd0b66a3a42c21d772752ad47ea161fa3366a81578a52c576fb10e8596e3348e99b21579215d90b1024853a102b51bd9a7b0a137a125aaee4e09d5396b2710e93c2c45ade07050ce1e4a14283d8cf093ed9a2056f22a92d64a89433526b215282dd192ea8429cb5898f35116f218e8b522d0b2129126a29e72a109d335365bc860a2127daec5b96c9d99c908fd91a2d630f)
(k 9 14 0x10328c40cfb051f6cd2928087f14ea34a89199c81a2c30a4eaf3e8fb0ca8b1f4b10fe51a559ac92aea3a0e416324b481a7e871f30785881a16c903eabe9696be43d8af4a93e518af53c164eb5103589f621612b80cb64ef95a84fd030f685c9d02b510349d06b18289fa8c8faec5aa164ec5ac2d462d49909923a5577276490719a8acfc85a8e4fe3e1932d3e60ebb20a42d0921253a8c589324aaed920f6c941482909a5be56b2716a2d493ac60b03b0a3c81a4e58893c856a2bc97be5f60a7818a793a04b10833b94b8396e9394f21829234fc85882c84f95790b4167f3916e2c453a0e5bc164216f217cd2c859623e5f62434b0ce5bcfe0acd1257c8539ec418df0b82c9c91a3229d272dc5ba4f0b82c0ec2163094745bc1459e1e20a87c2e4e53cd44d64614f1d4961e42e0a41492ac633032168396a41d1320f0b49e0a7d95b2dd0729c33c4e1ef90fb33a4e4956e26cfb838fb22d4f21b7a74a5a4e8190727f0b1f34f10b57b0c93a270912530e071910924b0358c8d42102908a74963a2461661a946194e24a7b24ea740925424a748a74a494e40d2741ac44e90a242af1073f669760f989c24a5a9e4e16f2530c93a9e06a1829072c49fa4ea5c2c89a0e1ecbb93a2a7e8524fb27292fd85d3c5da969fc9485a4a42eb619aaf9590b9ac2458a162dd2f47d07928939f4ad08350b3613036492140c89d44a8c1c4b482cfd4b40d021073f40d4b50c2c8a94781c6413323226a1d2e422972f113a5be48c87fa59eca4c2d020f989d2c832265b50c9d6a2128aa6cfd09543c2c9f885a332fa5abc2c50b9f8b13e68e26d0b83aedf729)))
(br 124
(br 83
(k 7 11 0x1014244dccc5aa5727046c5513a29279bb24908c12748d0fa304d58fa6e661872b8186acae4f050af12957a353599bec459f61829b0c37d9367316e8b9b893b05ab0f04cd6a60c1c87cdd1621e9d3244766ec14d88e9f445ad67612a8f5550509d618a15aca48e8a14064249e13373565616b0909ca760f2116a60c543066e6ac3df6d3)
(k 9 15 0x699f49d11e948d36aaec47cde335f6649a68791f324d343e8e0fac123e26a717da74d54b8c943cd313afb83abc8fa6e42533266730cd25e7e1cca68e2cd25e66818287d4dc4a49d9f894c5667470af092608e2979f879234af2169799a05f60e64c983378788aa274526687cdd92b121241d1f4dc12f2b44e133f82895a6f09648849173787adc69869c556a0d392ad4da2ed1a0fe215162150b49d461752eb10fe4252e0fa81519094748d1027d69adc49916117331173912f2d8589592e2da4c408c6a393897102a35b81b51f2505d21e1e93cb52110147c75a6b59b87d0af2e83ed5e8d1467d40ac42e9f669857bec1ddf713469071870534c45513a38d383bed2abb132849a6206772261fe6f09469094144b9472d3eadc2968344d379383e9bcaa8c32bc83a6a06161747d1b42574ba6a056e08785cdc4b50efb25a23c81a6c1da6b59492b3ec95c2c83b4c8988b9bb04b288ba78af12d85b0cbab105b4ac83a2651cc67b93881c942ece6164dc7da1c81a730769ad421da651936b74e9131059590543e3e83a26af6aa84939278489b8784da130f3ed2223e50cb450ad4212734b95e47d4741d76fb949091764252f2d24a9993784b2496a6e4dd2d80ad44fd0912b1544d2e2273f5dbed1e42c4b89728e6ea11064dc3c44cc64b582113a592b9bc9cb790ad44d50b14b90c4d2e5794754454527214c53587bed3a023643138788792544e127124a4aa26917daedaaad))
(br 129
(k 9 14 0x5dac47d07fa5d628b1065b972285763e84bae4b745c14116972de2a22cb78e84b96f1d8287fc14b18cad4106975a9052c56e23c4aa5d8630c45ac5aa2c4b512ec32ddfe23269a3c23d2e4848334d6f291194bb544846b4b96eff5686728e939fe9721245adc4b9422849734cc248c7fa5cd32851634d867710922cc34b85ba2cc382882a5d6a16e8b2d4a3b0da68f5ccac13ed328daa0b6d525ca35890b5b820d2e519a7293fd6a34c23e5697618773fc58895829a68f5d9290b141a745dbfc5a9a68f2468c91934d76d55685da84d30973d8975dccc4393e1ec3d90585a0c1760a4694a6b4bad44150f43869cac8597612e568f4bb0d731f13a16e5db4e5243cd36a82de462ecc369ca4608d361b55421172316a6188ea35170f126618f623d7623c9ea3aa145b4d73071068ca1e41e960d383d2c918c92c63283cecd632482858cee328311a0fb4b8c8b113158a341f562c97ec8c5cb4c43d6e475a707459050beb50fa46b2493ac4829a6c30c312f2782846cd435a431d11d234d70569ae48c9a634cbe0d6d361ca4414508fb191ac64a2d2e11d58c6445942619625b94d51d830533bfe56a7)
(br 144
(br 74
(k 9 13 0x21e9b20ed326e16b139184dbfe1e14e45976ff13b138c8b541c4dc3eb2b112d186d38f91f2968fb0dfe08d61ae42d69b61cdc4d9771f8788d13f4b9762f69b2ee1ec389cd425ac31762ee4eb5898a14dd230bb1ad1a8f8b52ecc350b4e0f2914645907969079195d14e4948b5c98624696ccc99c7d7707698ad11f4ad86ff177138c88faec3d9769922c34e0ec30a1234f645a9e1ed520e8f91a30c8b0c345a4e30d2e12e93a0d5f2b15e1ec3db0d2e519771f1274e8bb96c1d421266a8bb0c297a1a3f3313b25202969724b5aa25d3ac34d8ff3548d0f64d8c1354c350a754f051a66197227415e8d1dbfd595888d2ec9b9fec315a408ad46ae66a1832d26e7f9728d0afa589b9f94569a760a1628b1364696a5654358838cfd869726a4d94530d1aaf046d9dfe8f86196346d0e0ebb23e4fe2a17695a5f451334983b4e52fb)
(k 9 14 0xc12c46998223632c328e2bcee09741abc57c05aa2c469b0e6e7fcac5899a468af97a1e4e88d2c48291a58d45fe304b19bbec2c59a4e9aa1aaaf30cbb46a86304c3252bb69c1c4e9434b94223269a5cb708d2de0a8c9a62351934d42779588d13ad310614b3943d2346849a34a55ad0c30c8da19a6a18388294a58a7425e0a9ab344fc9f9fe6b4ba6e25eb2c1424ea2a1ca60e8d7dae430c1e48d3a986b9878ff2132346455e461aab127eabae52e125b3cfd6f0510512ed55cb4e564e4971054e8a110e4b9654ac120234cd643e862354228450ccc9cb4ccd6aae425dfe398ff42646b11fe84a0a87ade6e4dc16466a86670548c588b14e943285730f27229582285721ab335db4e0e07fcfd1abb3045293a4159a4153546ae44b91a6693ab17da6c355825885291ad3358c114a4ec645289d6ab4c4ad728d50882ad4b10c14da3269a9482a7413c67415355c9628d7da9c838b19b8b1294b553853cec9b136d31a6fb2469ad155a16c8b34cc3116b1182579629b16a469a6a74090941c9abec7d8fb69a9d3a0fe3d916b125683abc41d166989734e56c321e4ae1283ab49b9378492383833646b18293769a6c9388b8783693a50b05a6a76a884a5c538d526f358488b16abb83c8c424ad6aa6b191164d63e1514f5aa710d545a360e22d4e1631d1423c91b354dc3c2d4e22953626b1f4e89b6688f8c34ce0ebb13383a2c57a4e4bcaca746c14589432da8d8289d2b45792e5da1e8d9abed729f))
(k 9 12 0x9b30c4de161723ee531520e414de7d9299bc2c2c4d52e5f69bc66668b0c33fe32898b94a62a47d131ab0b056962fb94c567e304648b982ad64e253150d5a3a0b190c39ba4f0b99a5c918812c632828b3a05077d87dc5499c1e5244c969f70729699a4f05465fe27293c1499a4f196a85a9371f1626a91a45a8452e0efb5cabc6095e305015a8405928f5691916b019b850c2c2bcc32354256c565242d072531512260c15015c8af29c80ae442d075294ec16ab4c465235888f1625a849d82d353a060a1628ea324bccd2712d46509529018eb4e6e12f3f115a6a3a334af25e0b3323220c9782c9d7242482a333325c8c883ccca120e9b82abc4ba0b2725e808ad84893b060ad36a8c11a67db5434d83370bb478619f70f6aa84ad23e426567d81ce6efb8792743c84a1e82b4d82a721219b09919338c897c65097d9375c4c123e275833324a4ae1253c9e0a0a145a1c414cd858a74584f1cccd4dcdc26d8653c7c7e9594aa5efb87ae66a9f)))))
(br 91
(br 124
(br 135
(k 8 12 0x9b1375b27aa714e0a559d3c2956649d2d47d0c9ec7e0a29c5384d2b5674f14e2ce2f5b1664191f434388f26c1bd094290248acd9a06f19d6645d045992145cf626ab18a28432b150624289a9cc545856a96588c58289f2b59a83262ac96249d2d82a3e162844cb1466a0c8290e89a9c898d34390966a3d5647513484ad896a42c12da0642d16872062d49d1f582b10733b8734fa06cd4dcdc3b8619c536139a789166d25660544fb1d1834da7c14aba9e90963315382a2c58296266a3c9896218b4d4760a30e42a70c39083bb060a2ad9a9b9b84da6f212da668a5a842ce9f511675b8ece6271b)
(br 143
(k 8 13 0x2ec5db245057628292cfe070510b26d4626c4fd46a11664da5e5a27e9b40e46484519373f1672740e0a9d142938cd8189b9184db34bb0a75dc9c50ec2aa8cd27682176a7a8c0e0a2cc9b10626d2e28c9750b0c3895a2b43f91e5f50aee5b2914206b20e7ea30b63983bb1547270c141c0e1650482ad685a8c858a33264a13aa32a29fb3683034dcdc628c5579212829088f96c5c4b6ae775d9394f54d504c520aa74ac929054b466d05324154e77282b393853d449eb0429ea24e89d60a1c13a9962a8c4dc4ed04de505325ab3606ab242928c110e58946c31474dd36b519aab96829e9b314552513659cb5920cd4dcfc26e7f2929b254b60b1b)
(k 9 16 0x26e55a0c5a992589154259a8f16a6487f55847ad4a0aad77130486ca9eb066e698a5558206561cc8185cdc19c7f95aad0610b69a1c84976b14151e46cab0abae8ab9eb044a51b2f86d47925504eebb89a84a5a0a33485a36818ff051053353d84aac84860c14cd85a0e6e10655b344dc38a028f4987f41c16564a51b236932ecaea56ab16a419568189b1421684b365a2754212d418df4f10b4acde8112b37a748f29f1b82889a743fb1484b355629f1b22666aac96a12416368f64acc82853565829ce6e4850569895a6e2cc514fa35b4e9f058d859d2b699ac529a7210ff130d3478629cc7f11ed3a7c15562466b143135da9c44c8f559412268f5d91b226ab15e2273f458cd2c6368f6491b2069490255a0c5d8af4388dcdd628f252908ab93857aac8f5dc4d421772752c15eab66cac8da07370a19492993c4d8a2ec89a0644d76ab0a35a94258a422ae07371161573d50844d567f22c8da8d8a27b4f44d77231235da062ecab938a303ed366eb18db254e4b4a109e9fd41628204913fc8c48d3d9aab22625a8744c48b35562567f19b4f8d92d10b52ccd3fc9ca7c6d1ec959c5c9184ed7c9718aafa588326c35a161ad5a2d54142536971298598a28292d6d0b4da8c2156a23a96b052e2d5056695a62a2e7e284c52cca2cac649415354228d8a25d670b93861ac4cd08f5aa2c5a99228ccd27e469b818a723425e4e96a3c23d6a50838cfcad0fea10e28f4b831a854f2be47295d88d2747d24e6b24e8f0bb5793f4394612b52e4e8f1fc4e902204fe4951f3f35a85a707)))
(br 89
(k 9 15 0x105574668cd32496226c9309734111342e5a82b0ca0894a5d234143368294b267ea31564ad924fd212a4cd82c6c2ae462c632236a32528dac42ae82cd64890a8299494a70b94bb0e0b03060b0d0b379210a0a166f829933f5189d23cb90a0c4d3a6688344c476270b61885b0e0a4b52964cfd2e07d5899ac981c1ca5a06216a346d422c489891c4c5f5892d8ea7466a3c9198729246b94b88999b2d20741475562268f10b9f95642c89d2d1e9719a858a5b342059b0b94a8c30d0b94848b35570302f9492dd3d6223d871b64c5c52d46475422e48e9629d081848a4a068285891c2562cd4b9295051d22e20612cd5584bae48586f8eaac25d323794e9d10b37a5629e06c50975c8a32ac84a5c808a340d026f85837a74911068112137ae53e0ce84a0d62cd82847c95490cda08a496d633b2a258892ac4b72b12e5193f66828e9e53e2e81a0c8b8a3a7d265220a58a5d1f0b0a4d3eca336161532529ca794f4958c6c89a0a202a4a5ca922e9166aad932724224a24693051928ec4d2108ba4592cd559210c1a48c113c55976431d066c951da491d30e430510a4e89766ac57223b132e49ca62c34242a5932524a9e90b2c4cd98c5c55853a26c3093a794e47ac5934920a8ec86370f)
(br 129
(k 9 16 0x87ac449d8b0520a4c61ecd20a1631d1565cc852587a6c116b52ad9a16a849568d2130b30e0a25d62105478ec3046491b31878c97fa2c46a422360aab53890b4cc113f0912187a2c294c91ff2934917468c158d2c2362e538ff4586294a669fc8f84982ab146588c5232c18299b0b418538c1588a782c65212430f4dcdc588832acc9668ab156c52e48308949a3ca782858a6c5ca2c45986478b1335067f0c1a0883162c15aa4c294339165d3060a0cec158a9dff2b1826982ae4b052c576224c151885cdcd34fd2b618cd56882b3461a8d8a184c35c92b14166aac589250a09b64b3f82aecd3478ff19a58ab4b918a1bea2264b560aac519624c53f66951534a0cfca0b060b0b41830e0ad326e649378294628f0569c6c438a508ac11418e91a812826d82aaca08c915236a350e4f54151e0a48d46bb538a0b044ba0492882b06822d505619b4648c96094a0fac140a8c5292e1f4b560ac432662324a6a7f059286d5a8c94158622a9f912812a29f9b682cd4dc7c30c8ea52d30e661ac464b365618ab534c5398a475730f4592334c879a68f5d821ca313eb1a0ad45199a2c45db353e8fc8c94858a34cd40b2413b594850e27562495314849d66c3d3707)
(br 139
(k 8 13 0x8d07fa360f2108f4bac44b8974795713055d053222d62cd0cd8588d2270b08f4bac516c9216588b11aca34690f10739a2aaf28c9761848dfe47aec5dc847f91eb14f8518a33a91ac30bb359471d146858a361b2552a10cd47847ad60e305074fe2646c47aec5a906a3047d051acd4f91b22c35845559164a61643c9d285868725a8e827d2d5e1070b21630682ab93c4c9490f2bc8b4a51a11f1555b3502c51468d83346b46a2e46097a5bf52149e325352908b94a349bc74518cd5788f45d05562c44589722e6e8f87ae44588aa047fa2e9614d306828eaae4e2ac2c480a431d9ba848e98ab5116205466188aa46812a562c98d8a52aca094ab51298c88f22caba09291174191a3461898aa51ac95d88b30c23517411319bc843067a9893145ac61ea7)
(k 9 13 0x2d4970c13992e29cc55ac9d1b08dad54eb127e24eb12e52e41d37202ff46d6acd1452e4ff9f9a61827351453bfc4692e57ae4418b64b8a760a4c60b4e4e284509a6891a6a518a1ad424d86f34d4ec18dc145a9a647d0742d9229e9292545b26264a44588322e16c966851c750510692b240d707519293fd1b8292d4147fc7626c3509054946991387a0ac35c8a10ad5792ec91276989d14e61a3572236c350c14b12525a88d9ff6542d925cb3656a905d93ca0ad50516a69ab4234cd50e0ab99f8bb2b48291ab95788dc4c89907a1ae4608c15893746e8e5da6c9b860cdcfa14a46c74b198a9e1e4a441da71d0d320e0e89d0446a5641a0e44c4bcacd6b914630562358588b15a859e7f4146c4d769b20a2d63a23576a77f88786b7f84bbfc5dc1e521ff3f41e0ac31a62356a09f9fe6b83b4e3aad24a0a17fa1f1d0d68d61ae48da1e4748d88b7fa357641d1f11b82c3da6a75491943c419425a94f2308fc6d372e61f59106305725388fae4459373787850cdc9d2ecb98388d1a6ad2564d8d65da84b908d5da9dff4126e5384dcdc305319ba9e1e26c87b0cb98382ee0e30e56a121e5da6c8d846c8d7656e1ea77fc747f91f8d84fd4183bfd7620ebb43c47d5e87a051b176ff4d87321e5dbfc4ad378e8a546c6c69a754e12e9d21e9fa828d24acd5cc153f21)))))
(br 105
(br 131
(br 124
(k 8 14 0x2666f294a112d1379693b214754a4b51d3549d50b046a942bb23a1848ea044aa858625424cc34aa857640430a029b18652a856a8f16a6a99230c8124a80885b0cbb4aa3c21e7e9584b14e8e9d12d48586d55088ed6c47586425aa714058aaf11d40881829474e45d908959f73d4747d9233ed144acd67da743ee7a8e87d3ed3aa51279e893cf642d5609454745053b051f6959373d2528e8612843193ac1272819ea9445a128792b93b558a1257da573721e4f52b93b559221e9b3ec4784e9ab2157cad8624e8f28e9198652ca449e0a49d0f9e88d90b5576a7)
(k 9 15 0x859f66aae47da16c920abb101829469b1365c9050a18aa5586971514058a5c892b54c34aabc2e65e14e164c84d9f72f6485c98a50ca5864a44d943256aa1c30cc529cb94060a1aa42484a9572212d564a5c47daa5a89ec252525f2935592a72524cd095cabc2e62a2e63e12ea514280ae51e4554e0a950ca4d557b0d2b2b0a94d89b5789b29d8223e2555f291364592aff5d89b05d97a9c4bcff2552e4754ec112a5388b046c15659988d7da55febb1f613645cbd0915997bed2e3ed4eb95281ff055491f2742549e45bfd4a2044aa9425a95276528ebfd4210545952a51f68fa357297095948957fabc4e91a142812752aa76184aa5c52d0f45a9c5092a5788f942975389b29d52c309b1528d5789729c54a6e3e47542b91725689b21d5207d9f9417fa3e9727a468fa51d418fabd2a27a7d27aa0c7ca922d4ebb6ac842956a2544ab557611a40ad42e902b90d64aa95863546ab0411f90ab5aabb212b912b2823bc7d725d8572ec4ac7d36c34b833894cacde2ecba8d050ca51d95a044ea3a62840a6d8651d295da642d4c530e6e495212431d5c8a12e4c523ebb0f24a8d6c394a949592f94b254f03))
(br 127
(k 8 11 0x609873709951927829764149ba0a19c774aa6d821827725d871f127628955dbec4d88b5c882c7c43a0a996283b92f1f6183390ea525d317d88ecdc21e3610f298abee7ea913e5c8b9618b514a6ab046a8d5609869703cc74a55a9829f4d88aa6c77182355721564d9dd869704cb0425d42c39a856d6cc1a0a7e3e21c4baecc109b2ec46ae50e1524dd16b94ba9423e954bb0c6084aaee6a82a7df72105a98630e97191aa2658213252a6d6a61c866e1f4992d4c326e3b9064da7c5d9724c83c92a9b61a5e3f03)
(br 135
(k 9 14 0x2e4c3354fb10e294d54a84ab54c326afb90aa4f904d54162c143ba546ac863e46c2ee6a304c57cb55f63e49b2a47d9364aa948e890a854a48493897cb5217da85f2b50f943b144f521419f624ca508752a0536c19ba7c828bb6a836b543246ab0cda95988d59192f4144dcab3ed423ed4a2acfb26f1b98b0c3ee363ec956aaec415566a84da55058f84d8771b12a97a7a8549e6ec14f848f161b481414958faac25f1d4091546a0a52ae537818ab08b2ea944f95b55aec4691b2ad4a46cfb4ea2ac32362951d1572740e6ec11154687da2d4ab91860a54a8a54fd6d7622d272ed82d59084f90e8b0c19183898323438a14c52a0c11c64e91b160aab20a5d8bb91b549893313e3bce60b1b1394c6364c413e9521e62bb6a84388791cf49c9239eb146a98a64cc5575b1310c1a4a632f486364c53d6abec3ed31368fa4e94d2ac60c6d2a2ad1d9e8fb2d47db065e1741f4fb20b04c390cddf2a7)
(k 9 15 0x187051762ec50b05fa0d5236cebb8088da4ec524e13d2e93b518db060a9f1358d9011fac51fac16a91b2d4c13c85f46c4d4a560c9e0a4155240447957151015590164ad45051b4c9395290546d3e3f5aac120a809fa23294bf51b45542c34acac27d4a30cc117660b56020389aa6f175869713ea51aa24e9f4eb060b2117252992514abace52ca586294c922a6092952992c335899294c913e730c10dab55288d649acab8e6454c123499121254e6a532460c1476c38d813c9540b0460a64408e24c89926a8ea0582c320a4ab2460972618c109ec34093e3052aa54d88e8c69923aa529ea0a349f172a7a8ec35d89f14a91a826d28291a2a8108d294da0de8ab0d026b0c33066a9488da0c84324c5a692517e4614d9aa7b512825f60c142f94a5048d5a836d0592264c9295869555c0c2edf218af94841aaa2b25f25c829daaf962c143557295959152946493f82aa44d50562a7c5092a27ca529d6a5148da859214ea10a72ea0482881649c58af97d83ec9ba8c1430e025442661661c060a11b2e9326aa544bb0c8090182b153f350f21aac5829522646aae425c8da3294a951550b0d2b2b0c3186a3a7ed58085ccfe0a8ac863eaf))))
(br 97
(br 127
(br 83
(k 8 15 0xfb4648dc1498c3c99a363ee1e9f0a0c151d998fb41450a544149550aa6372b1f625e0a879053ec4ea866a25c51a763225caf2ec5d95ed54691920f0511d4089d6aa844d632829072ed495444b95f4b7da1e8d548bb43d3f2107dc8576304970174e6274c6fb4b94a60c8515a585db242552eab99894a4298bee3613e4aaacbb26a90a62fb87c5c3d9373394f0b133cad4b257375082a537a891b2569b99d434d2de4dccec18288aa344565e4a8c1829bc35a574b23337648358e76f27a4de42589212c44de966b8b9fc58a0a4851918305959190a152983219b99d562329b0955d9474dc7c19279263212c6a211d432b4b83148d1daac3052abb26e1f03)
(k 9 16 0x8b1fc41a1e454cd5590f2ad195087dc6c7f1428b1567da8d0246c7f07ea85165d9f73f115a0a3298c3d2b1723e4650fa3a2e13155c5d0f4666f0314a60a0e0c2669dd07908448fb9f9dc829f7075490702dc4e9622556234cd2a5f677226809074aa3c455569593f7d85291277a5a0e2e20c8f44c47b343351233506a962abc3d916959f65d85da1f1713a1dc8f21257038c82ed172111612d94a6a19b2da6a05f65dc5c95c0ce222cbb40c4acadfa3547520a4a92b66a0c3aa6a829aafb5488f9f68c91b2110f4cd1e5d915485f64ad131134345c5c8f8a123e570311f8ca0a22c9d4189d7daa5721aa9f8b11c4d5968fb4e87dcb46a9f5821633f51c4b5058396d9bccc50626bb45c8408b5449d828a396c8666878b123a8799331284fb9faa4415190c1a3c8656274146d51f5024ab063f034da5c23b518293346e5623e8ccde064fd551f751232236a2d50bb83a6f1d20e1768d8cd06424b53d0d71d1194a99b4d0bb4692b7ed062e22e4bcac16e065d8835792f1f2073715e5d8bb4bbee6a23a81a2a90a342a53590cdc4dd2b81a37190bb47c3c27e4bcd642fb0ce40cee3ed2e83c15722ec8d8d67dcbc5a95646d157da8c456829ab343b90f40e6e83c158a55c486668788c9830548607372665dc1d369f))
(br 131
(k 9 18 0xf9090d04f95a85cc860a9f0b5628d55097242c4a99b370f92058a4e51585ad420c6f85c151f3f09b42e6e266f927d6a0859be66f914f218283e6168f649f6a3090c154a6a850992f94788f4b4f948412d49536f947cfdf6bb11f4da164252d08f96be411ab98fc857645d2b2e42e6568d1728f916a90952c5067ca570b12d505058f94120a11a9d3565b2f908a0c7df29b9983ed026481bc8132a572d8590b41440bed727108fa0921829217da349b8b12d6523ed726a89d09d5891ab9142d51726a9bc414fb5c9aaa525a7da06421d4b120a225aa6f08f96a04256526ab256616a854e4d50fa6a902c10c15196225b39528589832d5a9241bca532889409aa4509d588609bcc95a8fb4dc26cb54a317ca6c8e850966b594850cb505252fb4e9055c92d3edaa2528ea848f89e28d13509672d0cd8a9292f614e17593565afb4092d4dc13e5a81274d51f6b9528419664b5372935592a99fa5c2ce16204f9628d519a4bc2cc50838591d3e53a3e441a2cbb0ada0e2e7cc2e524cc7b15266cac95a7e7cc2daaa19681032d85c5cf904399aa15490b59ca41070b31421717409527ca865ad5648bb2561bc58542839fc2c252a99590b315f33311a54c860a45c4a52d8b89492b4390d8c4695223c47c55298589d2058b3f7dabc27d25958314d64dcdc1bd374d98a8f1521bca54da5d6a4dc4da5d930311d505365388ea829b818a712d50d33279434cd2e9b22df2314484f94b91681a6c39bee6e11d54cfc92a822c52f8ec0c4f90517653c75364755214f1d1165385d9753f4146c857211a629528b1314b5f229e42bb12d7cbedab0f)
(br 135
(br 83
(k 8 13 0x296ab25e294a6b2672326631b0a15451ba687da969d46e621fcbb08daed42a50fb6a8fb9b9378dcc4558d55db053e44ca3bec559722ac4ebedab4b2be4f68e8f819d0250d1d4b7dc6d67351564d67a3e93a2ad1a06350cf48d6a87d91a9d455524d4fb11a60cdd3e3ec354fb3faac8f9f71b59c8426b4ba7a6e54454cc4254fe54cde361824c636955d91b29a8ac953106ad064a0c64193a89095a694a739ad2c46e9a98cbcb7a96b18ce4b8e7377dc5c2622633d9aa324158a4c51b4f11b1f5588e94b15102c112e338f6b35c860a6e6f031f61fc4d5414c5394eb144e5314d5133f9134f49aa7298a758b4f13662ccd562263f91362aac485334f63e89aec98bedaa29f390a9a7cc48293a7da27358d87f20a89b143193e486069b46cb18ce46d633f96b39bee6ef9)
(k 9 13 0x4fcfb1ab21083439352366ab16267dbe46a85091e4ac6df717054c4ccda3a2e42c3e69f4747d0e2274742c52c953369f170612a5161f34747e3685a1daab310b2e56623cfb216b30fb6a850d564cd373d23eb3bedf2810fb558b33edaa224b3305721f2ab1729b1aa23f3d55972b3abcd50e26abb11b2e616b309fc6cb90b33f976d59a89aa5f0b1fd022ed0b4554afb8b8ab19a183055cc2c1ce1655862cf4b945a3c369f2608234cecd3e4c13783c92a66d34c13e50252a6c858d5274b9216a92d862be4e6294c53fbee6e9f226152f97d895081a56171f152fb6a88311e41a2c5892a41c2c216818b93e4d4c654bee6e058a558321095a1a3e89be4909f281aac9f9822673f548b52823298df2195210c132be5164ce07374d93d102909f34347c51e4252e6b1313a52d43a48fd4a94789aac50e1628f2d4d5197d90b296fb4188b152ab23e8ca630b2628ca3efb4ab55661772112a40a3c4591d45e1640d1e485034dcdc4d5364689aa3a9b235164d5531309f9a89fa6e424541b460a06b254a6e071f09f9a935909194847e93b358bbec42e0a1b48fbf485c75021756251d1f0fd1b66b0b6aacd7297))
(br 139
(br 83
(k 8 12 0x4cd030e6215032a4cf1b103339032062551e8d4b862c6c29a6b5289e9ad8b033f823e814688f7ea5c2665d4f8fd4aaec4e9fa47d1b03a0aac95884cbcaf14a6ba591f162408974694f52c0d562343552a4fa9577191092be962be66296a3079a7c0cd625c314ff0355933095479aa970da4aaac54d2d762548d3f41667f7e894cf69e1fe574b0a93387d4c49eb14ff378db249a9154848ad1d7613a971824a5352953a7f0c53c983150c13f84e9832f4bbf4948234991766a52a7642afa581e4c93993c908468f217542852a65e67073162633284093a633c9312621748590962a5468b0cbd5f5bd927f25295a5e9aabe36fb)
(k 9 15 0x8f2751b2e495a3e59aad2d18b37236fb12155a5a3166f1d08f236b326ec55a862c6df6f904de068dcc5561834112f195c92b17741083608e54204f4cda7d05570325d660bb508b990cfc3c91a50c6df7351065991e2163047923e3f0323e28d1f335589716ac51f24b866c2e7ea19b84592ea112eb39693340e324549ac84a30ae2ccff1b7da04355422d56620699ae481976d58c899a070b46c8dcae6e25d151215caec5dc6df6a50712552e6aa360953891b4b2a4cd5589690b4bb54465fa9085499b6396aae3e1568b25c25b4b6a9214b456e5a90d2d5677898f944c44d1622ce29712d7c88d8aaad1e23e1528ac7e66ab0d599cac95a128a91f9692d455624fc9fcb6270b216425153565642e274b418fd08d40c5453e5a908a0d8e2aab13f9a9f29d0a54a8971cd02548a51029a9c4a99093f7e895234a93f62b29052ca5fa325522ed5b9ac6df622c5094b6492d1133319b2b559dc6490144d4210140c549e83c99b2ba5a82f955a3c7c9021de960f99eccd0b52d0e2a46acfca53e6268311a6494a4a5f219a5f44c7ea2a5d1f27127a89a968340bed8a3f50b2a47ea1654a84204d54b890976971911b2e93242d1b18a264c23167b4b4091952d4ab50974a4d5958cd8589923c5a933290bad5a594b8db241fc4093b5b2d84b52540b344ea5321b185d29416a2e92e163fa0447a5315152274ff21a58cd314a914a6489d254b67f8dbed66af))
(k 9 13 0x2645d52982774fc46cee27e99b552f2b14d3ba421aa97958949ab2d07b4392f053ee7ea926a8ca82829067d9214d5564644bc0495c15aa9f0fb4392e4a4d546cee25a7721c97318874b46ac14fb54820e7e959471ab573bcb616f920a66901414fb9a83ee7e8754846e0a772360ab80cce8215641cce0a7da1df2c523658cb1bed1b3b88dbed0e42c54bed2eb30fb579764043053f05998b30c11835182a7e360d54ac65051928c854a5e0b330b18c8a1545f614d54a860b1b9591b405414645da36fb1566a8fa2951a46c4fccd3b05908fb135ab93b05454648c58a862aac2a6a2d512e51a760b33192535f65342a4da2850a4ecd60b1b7c84ed4460cd4a8a34136971215298a589fd57371465d8a30debb4684693d5624258cacbb4bc647c850d34a58c98a3e4286334d8d8f94e8a13149d2342869a275f26f0bb25cb35097455899aac973d88d428a12ea96a214b190da1bc974ecd5830518a25e82cd551314da544fa25dfa0f68aa051b46b2606a7)))))
(br 127
(br 129
(k 7 10 0x3248a93d2c6628ec3c27ac53f6632313146923519631909f3096a23c9b3888725c4b984b55c86745c9b07d2d63282a3c48d1a2d63660a1c1847d3587d2d536974a8528954851b19093aaca14c9672855146d042352ac9242a88c1a3c154f1f)
(k 9 16 0x1928c9ad0711914b352354248dfb130b9262a746858cb63217252d4e8d1315694ed59abec1ad7250858a5d360d28e91aa53554e14252d2353a3411b3382a8291a6e0e13f20f4b46ab4294a8ac67e9b16225d0746ae42954b46a9df72108d2d50e16246a2d2e0d52c48d4d8c6978f8a5abe91a34a12d4a0a5e0e29452a34b111b07019ece892951a56d4b4fd628708d5293f58a5df61428287d87d5098e82990c63da9428323338691f4af294c63ed168d20a8c88296791a1e6322d1ad553896a5c9f91f4bc4d07156282892951a6a8ad58844a355e2949aa62a0a3498a32d515d4b632b14bbec1a447d428d354da2c40fe3e8d4b92d83a3c29493b24d21a4b0a954d24250ca450a0298b243094211669b195f41468971278cb245160298a428d6aa9e2e950b18c9415c98a4650f47a0e21e91d043f6462a35b87cf54e18b3d264b118a5889546d04a8a624b632d57d848e7a0c1a086d2345d214c180cccad92d80a660b1f21e2372343e7a4cd5b82a9c46e7a4fc5c9432782bee6a4144b983410c1a0ae41726fa090e9b282415414ba47071414167649cada355656e462e53d2361ea727a28b19828c110ab12645ca3682053a36b6a111ab99abee429f0b94f84fc6450c8d2d8b84699250a2c2865b17898c92860e090a35729f12d3892d6a88d5c8d556a1df620a9f19223f215a9477da1c919217dc1d36414fb20e4b626163154151341df73f2628aa0e2a2d52c5f64fe27174788d29a0a28da484690b21adc144d51d3ed0f46846c860a991317d9352968bcc483a472146b546a9154a53146b254ea9))
(br 131
(br 106
(k 8 12 0x6d25448d3299d244c8c52555e267234fbe43f97248d37212a22a325819414b5f222cb92cc9527e430f0da4a885cb527a4a2e2b4a51234da7df20b14aacca90f99ea9ccafb13329df229e4240c98844d053153be45c89ed1c5cd054f2187820b2753be5177d8b92069b4844dabc8482be4f3d7c89f43caf90a9e468d06d5c884a832d1f65d4a92d49c27e4f23a485990b4acb62e43e0612652c9c254cd98c3c8fa4f0515a0fead26e921f649ab4e230489174a54acb413eb39389529d1a4dc8df22e45694e7f20a504b929ca0ace47270535c8af53a344583ed1e0a52a469b90a5c4b532929f64b50112e951532519a2665b495982968f25d672d8b84a92d54a3c5498a4dabc438a8c3e7a46a9df24a606c9)
(k 9 15 0x5889f29e0b2108d5788d11afb4fbe47d83ee16952a44151d59d24a09f71721f0315a4699a414fb16a829f7452ebe5321f6b329281a54f92068a87cc14b5a2d1c818b3a4903057a5e5a7dc5d2a7c9756212a46a3a2a495589f2b50b52a67e7cc150f12a548b3a4858cb62e45d257cbed2616b2d2262a64a42c5ac9d2a19b252825892585cb692b324a234539b4b53364ef924a848c5234a92565b1764a3c7c8ae2cd258296a648b527e7cc1419b4959b251e2848d18aa5206c916228642285f245c26d1b2132abe462431f095468a7ace877c846a862e2cc46c8485895469631732abc1630b4a88d5488599258ace9212b0b3248d12a1c49596ac62e11b0508d4993349cbab17ca3df629c952cc4d96625a579752ab113645d4e414fb4b52aa51174a895325662b4710ba95093acc9b4ab267e5711659822f2d1477ca2efb2ea55622551764a3d2f2912a918ba90890c3d238e82d4bb3f07d9751b218286691b210acc960622e430f046c5d5e242cd4fc8c66a2e3348d90bed62206c52348b846c3e06971218e94d4f51d48646535f611b2182a7d4ab9))
(br 135
(k 9 15 0xc512e3e4ef130f93b8469dc958b8f94b93efb206334b1254fb8b8953ed4344df28f0a22b34f8188d90860c74ad1350a331569c4c5235f23e49f2349512b5b23c3e50ec53ee2e2423148da09e50910ec120690a2c908fda0845c84a146a5456e46414c560a7c909421b5822b4953886d44c36cf58a1e48b21d1af9b7a9c438872c67e1634747cfb9091321c899f6777c84e52d7ca1d6653ca8a42589f2fb8b8a79f6f955c2634f7dc5d3e32452c749f11d598fb4fcd44c80fa7b59d954a2663a2a48b4693d4fc842a33d4c5214694f8ec5c9895a23f354a91f82939045a368f358993b4c4264ab989f6ad276a3a3642f953c6c1f68d90a2e3ed2e40d174790529e45a354e05da087ecf4cd9a8a73ec7190a344a99a24e9319b352351e2558226a90c7c3796ab311aa72ec153e44c60a429b116fb07d975422cc5d9089b3ed829f08bc749f2354227d8247642a752845d2a24685175664852345a5c484ba1fa5d4a8fd1754a9f58ae42429f5c92a3e837a7e4a0a0a355a3e42ae3f214a9de262544abe44d5729f7d84a8a8a7eb94fcd44bc0c989122552e7dc5c388914aa26f94785687921d324ad044ab04254993cc842e64e4d490a6b191624a8555cc9cf29f22e9087ea64be0c3314844f8611f50ec110e4c52d464d2b14a9193f57297598fb23423662a90ca2a4992259260acc305671311b989829526a5064a5467a4d6620898495e60d042367b314ac5c49cc5236821831f255139a8c10852e91b519e93d2346491a9598be413e4ac7d561831f56d2e0af7cc7cbea7b5b46c854ed5)
(br 139
(k 9 15 0x5d468ee21d8aab3549f9828c8fd9188188d8a9fb2335ae499a5a8c893a6aab16319a1a3c918d5465720a591ae54225a4ca3cb95aacc2c51e12a7349c9390ec555850ac450cd492a624694f96be636294870719eb15aa45458c95412367ecd446c8572fb09594890a55aa2028d2847ca55564647ec8d7224664b54ab11a55ae45c846c8c8955a862622ca927c469f2ad0ab14246ca5f24fb1455a36234f925c58a96529504bcd51a58ae448527315563248d2c42ea94c52b65214a8d050d3e5a92be452ac636777d858a8446a5c8a9f2ab28689b2412b414c9922824ba551a25d622b42e926957cbed1e2e48ea36a511b508859f450a547cc6c8f7da648fa323f646d524a898cd85a3626489c2cf9478996ab2566af03fc748d5288d13e0c19ac24a5c9c93a6a1751b03a7927898f92351540c46cce3eaba08ab090a273555a34224955588925d1ad513e5591d94860a552144daaa58c89e9429f1423f4c555d044f6522e53ea513e3154a44c89a7ac555be44393e18b454f5f25783e98a8726250a54a31427c9ae9e0fd94dd53d8f8af424b923eab89a3415efd8f94f12b1f12a45c4d562bc5188b3e4d74f1fb1f15e849171346b56462ac8f06d256522c6a5acc954789555d04a791357a3e27b4f8d84ba551e8d131368c59e844cafafa3d1af915e2127f296afad89ebe49ec6c7c92b0916637a46fda789ebf63e26b0927a9a916fd89b559252c60aa228295b18c94d52935696fd1325292950457d8d1aa5c84254874689ea627f6a9317c93e27a8d57c6c6a9214f5f22349e89eaaebef927ad53f88d354f94789ebe55e4843e4a5355833d4fc9df6a7)
(k 9 15 0x4147ca9c1dca7918829933f548c5284a70951b60a64a3c509ddf31308da0a528289092a8d2c5522acc516282ae53e4a4ab0958d8c92a49547cfc64941559dc62a7df2fb0669412ec15723ec7da0b1b5284aa36a10f98d856c4c9594bec484ca47c15325240f713a4a6a7cc6c2a67e1f4a762a3ccd6490942d190794a9523043e8db013e4368fb214cc1454844e92c10db014cb25aab30a52652314a4c9be0a2652321c6a9bd924b843c2c9f7d923226c924b052b22c652fb54846a54829f6871f60df0b505920ca874c899132976aacc7e8a125eb29e99a2e5f60c12645d50aaca08f6608bab982a7e6a504559721bcc125d36132d559c14135adabe52a551a2829fa556205d46aac46ae53efb9081be0a64c6c648974ca3c4b8b311a9b648c52560ad511e1bceeab23621d1e2827710ec555bedf23ed0511ac919244df6d52362e51b529920897eb244c636fb6aaccac9fa7d9513044ce9a2ad8327182284c1a8c6e0a9f1297d88da089f2360a4646091b056ac848297218247c153246c30646b95288d20b1b648c523aa52428d132468c182a7c11b419ea42304a69832718a6097e0a6d23282927a0901294a146a55570320a7d84ee4f053ed3e1b4af4cd923ed0540c7da0aa59486491b0504d60b4d4fbee364d5233245295a2d53e1219aa82ad2d49ca6a3067aa5369fc89a0a0fba6a14ad43b1443a4657d4a8d55923226c9236fb2825444292ac19ea36909415353d23667056abe54f1f))))))))))
(br 98
(br 99
(br 125
(br 102
(k 8 14 0x7c9bc83a2a7c9fc3e4dea322a8381462a84d05122b5f2bb08d48942194b092ba6a36924e5fa15f0b244a112246d260a848a322ca68378cb3f829ec4b67f0b808809ed0b514858a7cfcf72d0ee4aa362246c2fc5446c444cd27a28878ac05f2a5272a09410a550cd6124947fa2e85d36021027b42c17c952994280d3450ac33516144d494694f2b533418a83fa66af4dc8da465048d93d3c4e85d509325450113a4cd04d208793d852b8580b28780a94548e25dd029d0ee388be993d9395052d1dd2b46cfc2029d2a2993d9495451a234406367b1424cc5682ff8290f4dc8ad3c568bba791b171ff2b09d2648d418a097e6e4ac650f7051524ad045485340cb6022c67b92cfe22132458a543cfc9392717c93a2b619fa1e6505f9fa1e52501939dc4fd0f9aab44ce225060a2a2b0c9e6a22c5695538a648d8ad3df2ab)
(br 130
(k 9 17 0x11aa5a7860cad3eb9156438de2ac52accff1329e39859d3ede5bc733f92b4fc244190b9597a16635cac889954a48c4fcac3d86f5e91b26635c553f4f5c8244a592d7425a87b084fabe5613e3788894d0f330874f9ac5990e7fa7c543baee122ac5d871969bc4e55626576870599fd0e14180cb4df4f89cfc9988aa2c539ed7a13e85cfcf95293f5cc1c172216b3529ec14b61858995da1c5cc4391b6152aac12299295664cd0e295574f2f848a8c48a64d524aa50b929452b06c2216a53b8a5838a53544c94b0b599551ac5852b85a955613355495615dcfc5057a528c16a89929566295574f3787b2ec5d966d510eab1823d880d85257ca94fe4654f13a46d5429cf629d1a58539495f21ecc185a9455946398713e5064950b29cf6bd5789f9fb4f41ca6cac7ca0f250991f6125c919488951f44aabc60ae4608a683a46b26f12da7a0e8cc8c398f64187b1acbb4881569a7e9ec41b0572811721fc29a4509266b9a791595cd42444ec04d33d88ca454614e731ec96a9a6b60a953f2725a1426d305560eea30bb96a6496a6aa8af429a953694a1029d60aacd224453a748726aa489d53a6420295a68a7a549996880c9ca7aa2a94eaacf62ec5085190ebb29ec228d825554d88a945391941d46bd0be1ad8244471222a89ecc1848a6a849fa8ea6b049fa9b1152aad1a464c105f51aec93a6695a9daa48d2709a81b45da4a869b338a8299067f0a7339193f8dd3d0711b9ac644a90680873538a6c9d1b3581ce9b1199cad3eff)
(br 137
(k 9 14 0x48dfea322c5185f3e57621288cb41f682fd59d3c21d66166875da2422d121bd6622a877cab42233f969418a8454fda0a16810969a50b9fc4488887a7f418aa34449354555a87915a7be50e13b4127f0b2222cea7d062a8d092a7512f957aac2acad4593f2127e9a48d9186920c4467e8b4490b2349fa1e1bd5f418a837a8c92abdf2bd2522228b9689f9fc96a6a4b51701b289fa4eaf8588c95a2b65315035a8c8b2ee5b114684590e879121fcc14055a404b32ac8b20287a7c55f2a50f9449015688b28cab22a25b415992d5da1c5d96640480a95567f02954659c9e125065a6fa78a5494a094a28672fd0a5599565d89137c24208a4994891426f518a52a491292aca854143c542eca628ca11397ea94ca51443cd55b019f8b32ac48a0c488f94e5294654a8b08a9f3415594159919245415da1e1e5254120c3069225a87a0a8c9ac05fed5)
(br 81
(k 9 14 0x2f49ab5427e6f5e8d560c548c93f20ec18a89f8887ea322562ac10caa788aa6a92b54f93793f0193a947e84ac542766b0113f115292727f11232fd080a229f5069f155eae44dc5e8f93e883af4f9ac8c124a916ac9c505351358092ad593d3c5d8fd1824ab564e2943e89156b54bd8a8264957ea5b2715a83a9f15accfcde48cbb0711ac83a7c54918e73711b071aa7c8833f6822b66a0de7d1ac83acc9d3f0921684885d5525888a7ace294bdaccccaac2e2a464a71674f8b84ac55113e446a7c96a2abd8385ad292c3358aa34a4a4af908d2462a4566a11a48c54f9a589522a92a46b2bd22a808a4b04acc0616a593abc9aa5a4b4528b3a9e47358488c91aa51525d8c14fd07a5cb6224cd470be83cfc9fa928ccec889aa2366a234bba0885111998c19da34d648d3b4cd074f129998bd354d6838bd3554e1353065a9913e34a9460a348caf4bf4b13b9489aa34d52f46ad364e2eca791d9e2aff)
(k 9 16 0x1352e4af3fcd504ec9e4a9a90b96a944d457c954af90732cca752bf44f935356021279abe5115784e91b115c88aa228ccec80c9c3562a4d5157c9358085ca36234f528d52949f88d4b54b110286033525b1117241d053e2edab157f84255b37115424fd4488356c9c27c92be4a593abc7ea222ee124b488a92fd4494d1152ee132d1521e49c9954afdb09154443892245506b6c24247158488393c055b3f11b7e8a529241a03272e62a88896aec2cd32528b36a9f3271424c94a355353e55b1584d3eb28709f5e8bb6a911222bd5787e91b111014453ebd5c883a9ea13049c86aa8652fd13e6a9225086f29caf27d831929e4d64f011823dc454a46c52c649681ed4b2d46c445e93526b0125b115049ac653e445071831946c55fe49d19276a29ff110de34d3e234304de508c146a94bd5c89f13ea52028893b53e82bd21e4ce9e83a355e294a08e2af14ad314ac19395d1560c13dc654b4d080d3632bd222838c18ca35ff151415ea22222bd5c8355433940450ca5110c193c654afd26a23622123a0a22fd4c94a0f639a9c3790eb32edaa405110af448a727cf7415ec26ce284ab2644b58242d42a50afa0af4a081e65296a9582fd0a7a94bd5c81e54afd14a8aaf64f0115e55c442ad124f8af25a305fa8925a5ecae4e2aca12ec7ea5a8924e294bd57cae7e1415ec5493bf4508a560a232da784fcb4bd83c26b295)))))
(br 131
(k 9 18 0x12a5eaec2ec5e94e8b8ebe43365a9992d16e11d262bcff3d8e74193893a4d0b14a6b24a7b11d458f66111622d4a4cb3443d32264b72a2a592aee7e03dc9d3aaf1018ea4aa5132cd7c9412662bcb9a0a4c2de82b30ff5496e3fc915e9334954a6b25217c4a9733ba0a6614a5956d3b929ec2f5728ea2644d1d308a7a94af44cb98a8b724aa52659a8b1279294b96a9a948b949d139c9133fc245525389d5c8a7578b9609253d9662bd2d39c9e832b049aa4103253da755e49d2915980c9460899306a29cc754a12740a3a9f27245a949966be4df0517666a5a17aa78e8cd8892f262f744ccd2123dd3153c75f2095888899ef1d7ca2a8b11e53aee1e29d090a33591644d77178c837a4c5283ed0533519ac5c9ec2554a8a9378e9722e51166a268b0a54a97289aec1be2a9c8a7888b724e45a9c37a96af0f639916b9a0cac506263063a1c59af982a342645c9be161aa9123a968a782a94d6217050d71d0b235a34f9265460cd40c745c99b052644555ed51399689ccb63a4b496a351d829094159a2351943c2369a85c162aa508ea7d5e4754af9458cd052a56132d0b93351a4c8a5d354a87c545293244ccd409531d23a27284a1f1d52be44c91d3364a7cc1576a120a28ca929e3a29e127f884a2c8e9fea920a4ae12a721627f053dabdaa49d090f6b909d5ca4c3dd055ca2c93a122b73f5c9fea311544488c9497be4f6af5e88f20a41496a725e4aa0a9315e1f26f519270b0f94464a3e6b63e4a2c96167b29e52c82a3b3923a5f30884cace6414a3216958aa2c8a9f23e666216a38b89508f8ecde120a33112782a44a127f113e64a45c4e6be1ce5f2b2b6f9539ad4ad3)
(br 137
(br 85
(k 9 16 0x246ad22292a128921245cbe3f47ec5d250619bc25122028ab54494be48cdef924b1156cfc8c8d59287e91b1911aada0a130f13527f2d889110da4e983053491130406960cd62282a741833588ab68222d05454878d7094682862b4120a23612c122b016a882a6a92a7445a128d7cd3c8b92d4dd5a2127cd4511449110820ba4732a9c8494e8b9ac24ef9a891d3e542474474f24ea9e026f1397c91196a2a234d517635be64e5fa79174247ea1288a2420af9236126b2162b5f28e931405666f15a414969170125b11a7891bf488cb62e414f94464a5f9f9510ca425133124a20a61454bb4597c17c67458dea787a9420288c8cf95683793b4122ea097c4c8b345cac117018e9f213b411237ca22266828b2f822e031d4444cd0417e46a0be4fead9f84c942838788d5049aa830911d23471a89422ce83051418285697e3b010a52ccfe26496a2c8d2fc4446838c252605fa5a0d3217d1624f514044295a20d334137be69ecd1234559a224d23f4ad2f846cd51d4b44b63aa0bf62e22a44512690448893f9a6822ec449fe3a1fd1a5f4c88aa228d1ee505317ea365d860cd62a6953bfc2326f4a91a3f87e9f26f4492d45438d3d192728aa251648cc12743045da0a240679ac251a4ec646a8f98b91d3544e94244be64b4b09d454c18c90944a8c408f923a7ca248a234f938a2d06af)
(br 80
(k 7 16 0x5062a8d2ba469031d2462175d609194262a465770515aa795ef910b5b95a4548917617d2345516ad66a648c88bbf51220d8221ef91171556860c145691b1548895a0c235827c8878aa2d5ed50de4794e2568d42d013e49bbf47eabb19042d5b5d9aa028c9f22de8d8294b5763a42cd53e5fa612ba6a9f24acad46a161bd239788f29e1f1515acd45843d0b2fa2c2d9fc37a1e8ca9d76a5)
(k 9 15 0x5195e7f8a37bc743fe621166f2bcff91a2abd2024990253d0e57898bf5157fb5421d19258992d8b310929ef91ab195996c1e9f23e50a66c6d260ad59a64bd294d514a8ebe5761aab3304f92ba969f2bb0d550452d75fa4748ed543ecc5f261458d550515424538cd54be51915a2a4ad0f949abd7a2ccad4c96c569f24c9153e57a204910deaf6aa2d070f08aab51610937aec84a2a8b538f919b0945484a2a8b21288d3c8914e57cac2bdf253d6f2be12ad418bb1824488b2ed5b3511210ebb22d5a224ad8ebe424cb65d8a72b5171587852a9c55e5b17048a966a2ec2966a616a86aa0d8309045b069e4d4d5848ff2b4498b685916afa086aa6aa0de54f158ca344d67e182a59ba5e275151524ebe457b06820f95e982a327447a961228c8b10f7c98283152529768f4c88b08d87a5e4b0f93588d115766f11b22e2a4bca57ca4d4e06f17c8f518a09bd661a4c14192c21d4626566099a0c54a53045494af913237acd265b12716e7fd2ccd498a3468b741892cfc2a6a33b1662031d5289d7cd2cde6b0f9222a525ac146835a94f9378a5c8cf913246b04b7a02a53084cadca092f809bc35499a097960a362a24c3f8a6b766a2e9e2a45390137c5480a94c122a60885cfc80cbd4a8b0d55796e2de468a8af60a0ca585b9399a24e9fa64b74182664e579734127e8a8993564f0137ace5629c5390ebb1466a96e831aa8b08b20d7a15f412451b15093a05aab311ac11517ea4e544a8c750b37845aa222d835d46a963305)))
(br 128
(k 9 16 0x12725f1519b1d42c22d4a41c6424f0b528a5195191326a9f23354aad5085ca126d3e5a627d171f26a81bd46bd2663a4fd2c5e9828497266a2c474bd21e123e42fc743e64e91d059aab41cdc5b92533466a2d4a24e7faa4b71fe93a9445abcde06fa795e66a941fe939bc84a4e8e99b3752a4d422bda608e9417ba0a990da9534bfc3552aaf1aa265334963a1aaaf3fd2a0f6af23aff7b896d3d2711d4cbfe0aa50f62131d20aaf3fd4acd5589935453d2747632425270bb1d3366ea5049d726f3d91d3346f8a8cd23a939bd4b051094fa2ad3478ff1aaaf2122329f5c8bd3555e4652d7fa5453c738489f5c827cf660c74d557815eab3dc74d57fbdc5b8b7938b723c3064e9f5c91d49d5e1b4264ea7b7fc1496a8213e579feab8e8ff2dc91a2a4dc9d9fa7e0acd41cac7b8b93e4991fed529a52e3a3f51d2ee462626abf4358bb1d9ba9542246f709b93b4f8e85ed3d2a1fc8e91d3fd3deea509d8e88cc552a1239a9a4a57bbfd561571d07ec25aa9528c55860c741ce12d595bdda62744ea948aaf4999159789198252d4af795830657331531b9bc7414a9d3da365591b2ae6e23ac113a8ea96572722a4544e9ec8eaae664563649c8ea9aa195bfe0aa70af6a93f153374649695f2b1374bcee95b34274cd378a09e492a826f11e3f8a0c2cdf373ba322dc993348314a6f95c9e0a09593882c9cfe24a8bc75092ce82c9e7ea522e9391749d2b3f80ada0d9cdf2712a103414e95a5f9fb3556b3)
(k 9 17 0x2543052645c1441445a554a20a935cd3c4246f528fd14b0949cbc4245c9bd2642556ff109978ab4a82964b274cd0b828494f6a512a60aadeeaf0c1829ee3dc3060a7bae53e25460c14102fd8e8c182bdd5e05e9aafda5a55051422bb09b3873112a691a69559051b4a6a256ef77f882c743f54682837a8d7a41488a0a7b982fd4fae4829aa879233dd051aa82b053f099ba0c4ac82c964e173054469e2bcb923a354bd84d6d12444b7056cd6128d3545c92f84af66224e2f4d5a7abc8291a28d2f4157ab9069af65f098a92723a84a9b37222408f728cc28d12a2548ebdd0545516a111d8288ed3dee1728b22b254265e4cc8e9f4444e68b11d7b91d4d55d97c266ed352a3c4551a2e4ba2352a424ff7b9371824de761ec40b069eb913a9bc249189d3d8b9245832712320cba1074d274f620582ff828475022060a13a46bdc4ec14416baa69057ea229534bfd5644420a7b2e4ff408b988c8c20aaf3fd03150519a4797f973315e84a984c11fa8a9824a9461154094260cae0aaf12a234835193b24f2b82bfdaa0aeb052645c747b10221e4550f7fcd6ba5e893c569a1ec9f355fa1ff5d08b2bcab88a1e7fd344f8ab34daafda5a543feba9aa9a1765766e4ecd4509831d848576622548b6091d40b4cae89522c6aa0672a17ecbc11f1d29a9acbcd63f51107395c75163d89abfd56f71162ac60a4c8b9592f4ec9a95d95a76ff49c4ed2b8aa4e8da463789113ec1698ff49d574fa6837a048b29e93b4c205feab4e8a8d6d1b237274ec8eb0460a129d95d3063a8b23aab9bc154aa70f78e85ca74918284990f091523098241502af6a9312048ea449395e5465e49cdf055289390520a5fa791753d2529c9510ef787a9556b3)))))
(br 91
(br 124
(br 137
(k 8 14 0x47c8fcfc27f25a093d4e53f9186695f1d0a33114f4395f25a5bdc22e4629653e72b322e3a296b322e630f0ad98a2a4e60a2ec5e8afa0a245dab64a45c52d9ab39ec9c2ed0215ef74583c94ebb2bd410fe578afa0c9c9f95e27444af48da0bdd5624a27646f71561fcafa5977275a8a32ecaf14e5188313a46a055f2708b4e8af55bdd93452964f5059389b18c19d56b313d4098213b052ae1f6973d234e28b87ca49e9fa2973f51859aac82cac59a8e4e19c9b03898305948c18ea2e1f370be284f74784959282c7c8e14588942fd474608ff059b85aa4a9323c9b29e929ac12cfe57cac338a53facc2bccda0a2d560cd948cd9cc14234a19c88d98c761f1b)
(k 9 16 0xc34551d26ea312b5583fa3d2b474b59ba46cd1664dd4624645682ab10211b4766e8147ad59a1574304f8ff1b27f0b3bcdc1dd574f17a66860cde3b2b82c9c10259aac2bd5725a0895c7646474040aad1ecd95c6e0af708f5d90343d364c50f13181a6e29e1ea523aaf5589b9572746cfd4545590f14a53aad773d4389ecdc9b87755c9c26e9b5089d46c4eb0d922f5573127a9b81154a7755c754624687a6c26e6292c6c21ea0a6c4294ab3988af26c59c3e3aab7b91526e13f33505378d92b27b034ed642ae4a2ad062649d11b13e36a3d424ed65862830b46cfa4a455cf480ac32552c9c15e815d85d95157607294d859a64610a33b9666f1fa52551274a8ddc39a922ed271cea36b4ca4a8126c4ad02af55c760a22a81a6c2cc9b23494a0e62a0c3c40a5213329a888d2760227c9ba2424eb3206029d0ee93a66830511b2525b1025853ebb4788091b476235b40d36b509b23c95a34c21be821473722b418b91114f4ac6547a056a19c7324e8f0e69b2ae87a0a0c305a09dd32ab66c7c4dd9a1ee9b2bc2f8e2cda288b14f454de3a2753d474938fe30c4dc251d51cdd424044e840d1488c26962969d1014ed15ef2519a7b937a5c756a49c1fe6f0916a0e7099b94b1034fd36a34ec959222d371361c576adca43884e9cc8b2ed4ea59ee26d9b1d8789bccd0f3349f9294de1f1d0399bc39cde56202929bc9f8c139cde165dc9e0b07))
(br 94
(k 9 15 0x3fc64c1c8d88f5d91d505560bb64a1f0983909177170ff5390221245a0d23031668391741c5fa78b920f094791741d5e2945ca6e8f14aa741c275225051d42d72b387841c2517176a77fd2e32790a5558ff6488b9fea71fe4f8be1fe4fa0d4b3713e2e62eb38c89b09b5390b41c645788acc5367fb24234a541aae3e2129d06b8bbfc26c4dc253a7fb260ea310959884c1c83c6427f1d91c051a3f4579ff194242ce5b016491d11aa0c442951e4ad362148b2954e26cb959c644d91927f1d2572d5287f22c45ae49b59c0556f70b93fd465782ce365d9372828eae516798792d08b96c0415f8bd1647110ff918ff87c551a28cbb14657977171065197727166f71473722a9589b1ae7f1b0a745d462233f45d76ff648af3dc3facc4754a4555f2b1fa8091192829a3c83146529ac9b84cfc1ac8f14a7f7b888d2d5e17ca5518af2957717115445123f48921eb3283155c9011ef1d42d4a8b55c4c59a06959232832b8492b8e8b3172528b34895f2b9390929dfe12b529671d26e2ad662cca595c9c4ae5a2663a5284dd262aff808b32bc5591a85cfc1e692a889bcfd1a12245acc9bcfe830f13221f231333f2031546bfe2628c5d936912e413b3b2e4de41a7c5264b0b122388bb294b3456023fc4950238aaea31d1272ee7e8a91b17248c9d67418f8358a34d880c75174f4cc8ec945bd3a22c9b9b89b22d734115e4e51545cae0f05)
(br 129
(k 8 14 0x11d2528ec3c4790653bfc8a845ae63b072324251a2531961907464818ecf43fc7ec066e246fd4647f986c91564d94d274b3266c18cc763e04dc8d4b8e9660ea302360f1109b838b34ac4fd338fa6e031d9199213e45d72619fe92c4426e0e52cab59880d14ff95c7632f71014191f4053620440a65152564ad664466f0155822c9b9bc4440a3b015a929041a94997ecc45ac461ecd2568e861a3c8da565da7e4e2d455a9c7b8a6a9439b054f2b1823054f377f8a6c6529123a4923306524ce9aff3347fa365d892b35369f0cd2d6525364b0b099a494d4a426e7f495093f464559769593749409332875d1032960853a0419a399fe812cd322954eab122609029ba8c744d88dd453f14216d37a8a94ee4fc478ed2b05baca6cda16c9159b0e3f05)
(br 89
(k 9 14 0x14b9391d24eb98ba8c5285b12252a2d1e444a5a9227e571d5cbdc22e264451d7b99a45446dfa84d0492a2a26d1b52d8685ca49b91e4e8695c925173154082dd2c5cbde2e1ef192528dc4c8f2e43de3222c9b89a06931d3cc3c89913335178d8cd09d6691d529fe4e2e44ea951d111424d28ecf4a0b341325297266d263b138788091985a954124a2e4cda0a2f1114a26d324088b8892d4463e12b45ae6325048fcaca0cfe031d7baac24532929862ae825062a19ca31fca0aad9a28c8b2ac22d5685cdca8a8255c6e26173410cd40c94504c1518cd172c1459be0e44c8ec54859572703fa064a45b36021bd1b05b4dc244a52dc6cab3fc9c2ad9a8d88f27d72f79588aae466c6c6682ad127f11d40a2c5744cd04c332a46270f1862451f5c8ab66bde930501a61e7d4594611e439eead8488b0899fa8d3609fc2489bf4af6508f8488d91b7ba1f137ed04829ee23efd51c2d2221e7ba44879ee3dd0f45a6586c9)
(k 9 14 0x22244612b51114048093788c1d6acd08ebfe0212d809fb41475424056a14549cff41a94608835c8837fc7632f705b20e6094a73939ee4cc3793357c1c4fd1530506304e72711a4588b2bcc141bdd7207e906c139c9e6e3dd1f8d83f95e66a4c9b26e9191b1d9cc24e4e49d4b39a843052657536b50fe1cdee14b2752c44ccd3f57a0dff052222be4698911528a7608c12463de32a580909156f72965792d46c8c46a3a57b048588d3253a5c90b558b53251f3f898af4050915f1923a4e91eb5838bb177190ff2d60ea320214d41bfc41ae48f8cbdc80880a3d6acd4f8af1fe4b49d89ad4ab27c296322273f535075ab0c156459762ecd72d8987fa9d1f44dee8d1562d45152d46aae262d60ecd1764f98622c52982bba58ab22c579ff2b7b8c31ee66aacbb8f8af284858c18eaac9f8bb2be46c989bf419aaf558cd5d92d32457d2e0f151860bb91bf6261137ec8dee20eb511691847c5682ab66c050317)))))
(br 105
(br 131
(k 9 15 0x24b1117226dab0522aff127928c98084db2485a9443b562a2e44552d80bfe0a26cd529e92a963a8f1254794128492c45014392a3547d9c4b9404949721ec9b6ac960aaf111405361c492a446190b5cd04494b99884dae6831511d2e48ec95362b70528d87111722edfe3fd1d0dea33dd3701478c34944e9255c9ab411722c292a3cd509b1ee4ab9a0c54389724764b1109b3fd46283154952b0157af427f0520a425eebd13a4154a4050914a14b4d50c552ac347893c1482b0c11e6ac9e0a30e2a35612955386ac1449cb93560a173093caf499a72127613564e14aa18a893af493b56021c44b4e2d584a555f2b04a9ad760d5296815283569e875c88161c5421daa4ac254e0bf150fb43aa43ed46bd02fa062a8482ee5b096aa555f1717a6a84ac24b92222763a2f6129b088cdcd62f65e455014ab0d1e212c9212296a7a362aa51021eea5a054b1d0a7a5e6b5d8469b49520536c353c0c4e89fc9586294bd354918a53564a874d851c24a505ecce4a4f45ec96122d649cde3a9b080943254a8bb13735a967a14b2782894ccd2751b0d1e3549ca8a40e7a93a945164a21c9b031becbb4acba730bb47b243049e4952949cafcace647a967b090871bc95a3e4a4ad278286f2568f2070f9eb0c18ce64d93718240d1460a754a2147ba04959028f61c754e1474be4b090bd928bb1ee7b2724a203394f452d41534d2ac94b2593a3a9d1024f51d27aa152ca42548887940cf58644488a3d7b4526627a46aeca9a293d04b1bd2a498bb42d0f25938469c52584b555ef9)
(br 125
(k 9 16 0x24e3561226a9ec9df2951f214af96aa1c2049d35450be54a2233f102205ab151154f5025153d88be451a9587170c32e63e4550f49d4a27705254c102862a82a32734aa9656296958a2a067ac3304102fd12b1561a4ea58b84fcf44f53ec31110c152c9c398a130653099ec3df2a728a0e6a5538bd3e61e236a509fa1e2a4ac92cfe0aa9017503159a90952840cfd3527e52a760a9f0b0a4b3f8291b0714aa044992a51ae62abd2363b8a2a049d14d1c4e640d2482c069e2028da55059582050e51c549493a2ec9329d0305b085097b1b0933894280a764a14329274819ebe64e13d88cfc4085e90f4588a9416795a9e951c4538be5d408a35cc5495a9e94852eb31b2baa6a829d929299e895a043e97a4ec953da2be62eaf20a454889413562b3f4391512780a93052128a9119b852d250515b094064f354f8a54553f112772028889fc9e0a9f5e851cb42953f4fcf460c042252a234d54389ad3c0bf35a4d2c4088750a8252e233d4fc562eff)
(br 143
(k 9 15 0xa5354a31332f14b0526659d86bd13261a2a30d1582c0c5589286182892cfe2280af48e95182c0d3614a295524953f1ec2a5038281ed5281d36026f5ea6c2f48eaa5363551d14da09bcb55c83daa54aab47bdc82a2a455866a8fd4154a0a59592b938611126f0f6c93549fb0cef055489da564dc5452851bf515b38a5456566718641a7e1868f95c9c4052a4441ed37235186aa36a92ec618df271369591d355525dc8e0a775e82f4d57ea544552a3f616838babc1679abfd171369ea2e0ff8bb548c917acaf4eefd24e1fe612352715e7f9decf014a848e02889dc5591520c779abfc7fa17175184ce6a81bfc6a854a366acfd86152b3cd5037f9dc9fa2a529354acb09aa8dcfcc13b85794a9d3fd0727828912952b0bd4788352882a335b40dfe7b1fa4795b61aac18254b54294c19aa06ff8286aa6f2330531266ff30c4c55623a98a77359b9024d5fe610b52f8da60a36022a44954130cb520cd6229b7ba7c91899324c38a826e02950a540536f708db0cb0c9e9a49d3b054f880bdc49e770511582aa4061a6c654a6a8c1809274ee0a30c304a1a6a94c98aa565612aa509552abc7ea2ac30f72554a61aac232fd4aaee2e2941cd4a8ab0c29515415871b20a5c86f2c663528a54550561aec4688d20a7bc754a3dc9520aa51479ea0b1561aac619357b89925e618673052aa5325fa4d54d3262a15197a04f78e8c182a6e06a7)
(k 9 13 0x5e83ba54874f87781bfc5ea06f722e14af70939ad861f452a2deebd186216a57bc0d1e21c52a54558954dbfc85c5c4d66252852c26b629535419032b6294c184cd536f74fcdc1aa9514a8ac144a8ef17578ab25ea50c1849059392724e8f528529831d2466094b094da7def2b087255374f84266e9f7b9051054f99226f2f27d4af795861a5429f1d5298614b2b4fbde063546493e6ac8c8e93e425aac11565d8fd4589f0a6bf65e4fd2e6e1fb2f25e4fbde56a58ba9c7c82f62a4d4bd7ca546a9613562a29c47af51d7cc165621d2b0ee354774aabc61a964f84fb0c3552aaf9587cabcb90c33591623a5f559e41f26b4387ca04ab3552abb0d52e62a60bf69ea78b84d53e152879fc149aa121ae97377f89f08b2acda7ca3c23aa93e666475198193f27ebd23af911f032468c88517cc113f91902f98e8f90b57ca064188a7e6e9b0c148e068b88eb0c4766e9b7ca9c2acbd4d8c13e4609f26f5391e24660c24849aa3689bc75f24249bc748eb55829b4fcadef01))))
(br 97
(br 131
(k 9 15 0x22d5f2b1924e60af913e64c0c6a9021f2bb40d1f5f01e52a8f0b52860a9f9587ca848299ab50a12d67a2d59a82a7c508cd5a82171166ad4a14fcfd1642c2f51e4fa17171274fd1e4fbe546045c456a9f0812853ef97b89f0b5478cd2d5094453f2b81cdc5a9928482a6b685a8caf1ee2a51d456d685a2e0a1054aa3c4f59282a9c8a96a42d3382a2c2556a649274a493b54ff82abe562530912a4f94e7bc644bd3a8ab2606534276133d14622def1d11328c4ebde4a3de3ab504ae4e81d348194657a764a3dca32be7ac913f92a3a0e680c952999829ce72b272a099aa6c2e4f057c9bc4795259a0620a9eca51d7c88f26ef70a794be419d4e4a87ca228f66c0d3607953866c451f030714790e2634d1933d6abe5770f05052b094153e4151f14a9f7c89ebe61e105222b51fe8d4fcfc93be5462229f035a7c878ac5cf95d88ac5c408954943dc45094e9ff3f13d4964e14240cf652a2be55efb)
(br 123
(k 9 15 0x9f0a54f97a296069b20627e6a2f5033d8bd157170679bc0d4aa70c9978a7bf61e1570f53885049d3733a2f113f50aab22240ad53e42d270f69d1929ac6d5eb315227d4a27d1d7c8559933108d9573781a941fc8ecdd562ad378dbe54e2624653752cd423292a966f031378e9051033f93f378dbe53646c8d9374dad48db249b9274dd3eab0474ba40ad53e57c656701101446822ce5a06f54b54ff828ff2f4b38c83b88296d3f3540c14a50c14eef90f94d61e0c94a94a4e9fc9f2dace36444a51ec8ba073120b3f11220b3f548892957a223414b5198bd6c0cdad96e6e0852649b1119b01a086f1fa66a1c37a7e0af926245d035285313c4e6b67f27a10e6e22f254f682857ca9c415f227c27c5c5794143d0527be6668313e41511153353e4549013e511414e24290d0e111328831c67a9d14a828b1cfca588a24feb355836aacb52944169a9894a0b19fe1f1126e5c9ab059faa49f91a55af44456a21c829254d622809fd56b326a8c86f2855182c0c27eab88888a067f26a8e8cd47622b5206a19b87f2229a8a78e91b98a161e27480aac9ac6c54b560af94dc7c55a028c87f1564390f4dbf67e1fc2bd121fd4b4b42c57a2c1fd120d67f29d4aab8b88d14a2249b9faad7a102af2822063a2766b0f08fcd53f1024e9fc4eabe22b50af969374267a46dfac90fd6493f22e2243d192754e081a0bf50112da7a2e5f67f113faad660de22c88accfe26d1f29c6f1362f5129e9fcafa0aac13b11928872be6a1568dcd417d44c9d3b25a081966a8e9fe6eb50899a8a7ce5fa2ac4ea9c2ae4eaf9eb2451e629e8ab46c559ab319a9371313fc6c59916ab8ec3df313)
(br 127
(k 9 14 0x14b271fc1fd56226ab5d823e7755a8cbb4ac5c49d378294d2e419d5628d4b3720452a2a958cc0c51976203270a539a0737828bb44e1e414519771922f13115519770155af4808a5d6c52a5425493c14cd52c06560222834ad364f2b15644512334a6c155223282912ab5e9dc44a2b178f844a56a92f517898a90e641af4255094064e770a525a8988a2b177dabc8a94628c2966f033597646eb641499a6e93cd49bc5c284cd24f0552cae0211719b2755c451522e49e028acb537046d4a8aabcbb40d2a2ad471911b2ecab25683939031368da94ef058f89ac9c9a9aa2b73544893cd54b0909f94a5dcb62f1102c3099fa24a6a964f051614f66a224a314228cbf3d8bc55f69f095c1493c655210595a97198182ed2a5ea06ab15281b249389552c5f81c6489c3e6222284bec5dc64338fe5d9114ec143ed4b5790515e2bd429593cac43cfe5790f3ed195dc5c8c888c25f61023cc661e24f010839ac460abd151828bb26e4de0a678cc0d4a28487af443cfb21f1914f33c166a9f2968f88dcf5f7171198fc0e2aa7)
(br 87
(br 139
(k 8 13 0xab2ee7a51bf4559f213347aae2b410ab7ecb42ad1e4494a599aa2ac5288b16d66c97e94b15ba5b241132dadaae2244492a22b51fa52cab9eb25f31311e2044e92b117c82acb0a574b40a3cf92cd6a2822349da59e411f15a7a1ca364c044b509ad825656ab0d54aa0c5192a8f29c54c4d4a42c45a162e9ab4b59c648d93524f254e54a204c905ec9ca9335021e48764acc9c883508a3488cd40a95fa2ec2ee5b5b12a6687751a94b18951769666acc1064ad643097666d6e7a28ec33f8888129e87102cd1422544ac4441a855617ca72968340974a38a84a91255844a565d40c54439273b94509540c549d2f51252e5725095295564e90f24a4194f271c45d40cf5f2fb)
(k 9 15 0xa72cc4452a22a59a9e0b2b1f214a7cc149511e20c8f7c94acd95843b25054646a92a668d582cad670114a8d9aa4553f5497a14c6495650cf4890c953cadf24a41c6528d9ab0505b409113e53ab514b4788f14b2b9ed22c959c4c4148da12415128acd4455019aa953e21682cfc9299b1554839a248310141576859dc52a9d7a42d01465150fe53c6c292fd4892b2920a858ae2033553a75664d44ea0a66ce44551b95a934d2160ba8728e2a2759a13b0182d84284bd8d850d3444af556112870fa9544d022972b282894ec94559020e29d4a6121429d2828189cf5f2fb2ce5390b29d664553f0d58aaf44594729e36b325226b1b49d124a4d59ebe6264fc2169194acc94be42ce532729df70f20a3ee22445124648da4f053ed4a23ccd8a888975053346aa226691b3560b271453ed0544a2a15711237053b911029c6e0a8920aa51071593cd53e1f666c442ad1b82d351511b22aa71ab278299b2b10e105444a6877d8fb1927dc4417551445295584aaae36175ab053bcfd5227a8308f93851c05113baac4aa270f27e4554e4564efb22a02a6a27144556779fc157a10687c2d2b0b1a1e1f1b05b93866c46c610e9ca4495948a74e84e9ec7729c82a22a4a6a878dbed6646c0a7254e99b27167478cd3b84ed65132273d3364eab23651889898d52745093a52aae7ac914220e668d91508355ccd1b4384ecac95ccd1b538acd049a8d5a0c044a4d52ad433d14e5986f20d3f6193c1494a366a91b44843aae7b0f10f2533f46d0e5385869b15159a693a66cd44489fc14a3b0c942f4cd3896f5853a1c6533d93bedf31f))
(k 9 15 0x27b270bb93c141565abe6222764ecd1417c93d0a797682a8c1466a4e2ee7af99a8558864c6364ecd44f4cd55be6228713621e3e05f9acc4a59b967190224ae4f4ff091154d53d7cc9d2a2051111259a2a0feb384cd4889274266af943bec3f41dd7651c455640e6e9684592a19c8f6694647d774117619b1b40e6ea112b7c91b59ad6022ac2ec45a0ca6ab6ab88a2481acc5d916518bb5088b41a963225467095404f93f5022d53d566222354a7f24a2ae7a0d74f4f62a2045c95955c45125648da5440cf5f22e4d552aec9a8f922a46a262252a8df71720651903226bb05994a79a5a267f5587caec8d946115408da8f5d8ab2365dd7c8dcdc5992b2374f8ad2cff01648ab28cbb8c87ecbca3093a373d4653ebb29a88911204c909f8da95fa46e2a2b31b49df27f7d8086b34ac82be55613af97d88297a505057caac8c87ca760b2b22a41656275f2fb39c9c3d9f23e5f6a313e8a9053ed7a3251922afb8b905077938ab999e5f2bb20a3ecc9415661f655c44143594fc166a3ec82a865609da0a26ab0fe51b24495154d52baca26fb26e93a9e598276827f958a14fc15f31b08aa54a31f3376484055695192a38c8f92445da363e53aa10bb37a6e0accf53a469c5575182c0e3e1fa952f40f2bd7ea226d232829110f3315ea2e2ec9b81a947d9133ecce45ca7c0cf31507f6489e9fc19c33cd67b1313b19558648d58aa2284cf448c65f6b31764d94f26e0a27440c733c8b19fc299cd3aab2ee7a0fa52a133d7d82f67f9ebec9b1371b0f2bb89be61ea7)))))
(br 131
(k 8 15 0x17a4fc144b47d5497ac92d423cb910ed53fd3317a50c960a2a458622125a5a0b115c9057fa7d6a23cd524a94915415fe6aaa492a127faf5924708d4f8a99493123a89c146497b096ac3c2a47faf55e2e4d5222ff4fbec4aa265096a44d924f884cf51d0ff4a88723e272d04fcb5fea10b93fd3eb51aa4b5fec9a58af2029f4b43fcd596c264619a4abfc27c8d5c99a2832d4a5ff157dc5c4453e6491d425290f2b913d16b1d5c9aa9f91879222953361f0312712a92c2592828389ccaf29c27e3a27d9ab52121e64afba28fb43c8f1f65692346a1ccd08d91a1e7d89ea9d42a5948af43cfb01c6129f0e2afa2931879f682a34294af9eb25aaf9)
(br 127
(k 8 13 0x9f0b54fa1c43e6a43c529ae2e192a30ab35cf60620a9f2f49e9fa87c5eb6a708c90991cd491c5d4f012ce828874d905538ab1565aa1c82c9c918958c88d9828724e26e674d82a9d3e23c469569f22a8c92f64a0aa75e882a3c192fd9183da54a38c8a8b248cd360aa781896a243368296c549ea828c93d91a9e2f1f0b54394e23ca08c980855cb6221326aa6e0a879f8c9464a75e88f053d0646fd8bc4c4251140536455238c884a228d4494912b3d4144f513094064e4249b0cf195384d91256a1ca723296a7c1416ac54a49130543cfd5220a84a3280a7c4ce0a48e122349f8a869424a59aa9d7a087a354a44cd4254a787cf42950e52d3d4fcb50109522488a34d5438a0cf54e0a74f095a0ac2a4a242954252d5ba0a233d4fc562efb)
(br 83
(k 9 14 0x1f6772f44699282a26212829ddf6f917a378bd7d854a3c9164acc648c92ae02295f63260a1aa355fac941493bed6644c649f655c44608bd2cc60a7e2a324fb93c049989f8d8b31829f93c166a26c379568ec6455a3a2aca5235732313653437b064f0581905325233ecab0fb415aa64a6c6a8d564abc44c87558ab2ce0a0a13067b277d8ab0c2d564a95f31f1fa82a128e91d5287ea332f6493e16652a631b5e8d54442cc9f93c149d91b3066284884a62bd3c88d9ab311ab094ac642ce12fb0648e2bd4589e97a8e9aa6517a6ac6567139a84763f292e6061825794a21d562bdab3d14a93a3b050a59e93d84bec55cd559d0e27a871bd664a4ab14a98b5517137cc3c3e6821fab928aaf918a52bc3795741286193153069f4b2868f86ad2c52a125c9ae9f238085ca12579ab2317a6a8af424d564accc113e29e798e8b9978a595687a1c46956956aa9632464488955e92f3e54a46abc92832acc258d6a512ac17e8ad4f62a1033d24a3067aa57cc9df64d51114a57be464a32294ad2f66a1f2c914a7caae7b091aa294d532942204a53e452a467c916d5648c110e3f9172355bf62717)
(k 9 15 0x21c9b16ab32ce2e47326d3b8299a93888b34b93549a99aab1115cad50f1f087848b993bec5096a53c9e9464ac9c2e62252a1e3209521d7319598a52e49192d4797255b344652d0eecd55a1e3e2048a85130602d506b25502455016aa94454fd44846c54fda7843bf5278cae5f717136212875993f2f43561245be4b3037b55668789846cb9598ad7ca1df615701202bd0fd6486a9bc43b2602b31259f86a95647cfd7a143252128f7c8d5414529bc5494a23c7b48912c959c4c82a2a295154167e41421e021762a82cd53e1154094932a941c48149922c9599150ce39901254ef1b12a44880a54eeab5e91511ac91424a9123baac24a389ccab4491a4aaf44a88d456922f64a10eab9ea7df2fb938a119aab11b3b92593c144542e9730593bec255135583ba1d9224a6d1760a21c9f7d855a54324d53790f13089558a0c94559ab1d3b93610e4f975f7059faa41be0a25e2e8968727df61aa9b23c3ba44479aa8764acc379567d895414ee16755a549f9670544e4ebd19221d1d33602879494f60a294a107b1a48747b244f893c14ee43aae4a0cd3baac4d91ad537819a7155a1c1dd564389521d3f277dbe63e325190d58c9922e6464f42968a953355632444a2a7caad1f1f11111e6ac650164acc2d8de4465222c956a972284449667cb2444446a3b5b44844d05f2ab47c4c326365052d4647912648b250225ea0bf4ca5c8a5079202cd1014451a95a7c6c285163351a44d120f94569e674aaac4f91ab9298950ab92be5010e216652a1dfa7ca021828d222529f2ab4ad1427a9cbe556cd3bbee2eaf))))))))
(br 125
(br 99
(br 86
(br 126
(k 9 13 0x101379234f8752029912780af6b217a64a6b27518888b79fe46950f667c9562730da4a858a552e444c91194aa4ab1ae96756493c066a8719e495014c901649294d5414444053233d7b594a82bcfc4d5595e91926b012aa92d65932751abc3c8872559e4d511469312629aa8b11159808879ee229506927d3f4b8f6a35e8a78e6466cb4722a5384567e8367c8c9f99e5552a8ac4562b912e5988d1ed4e4f88593f6d4390b10b94b0459e6b0110f98a76516cf1109f079aea7f0b9883c9a603594a89d91a85a3c57cd69f216af518b0ada6d4b494895acc9425234eb30fae8566169f9fcc562a514a57a9e53caf33e464b53122ab124a8ab244c6762268e4c52dac8cf91af496a62294af5ec4424b514395f419f94524f1917a52cb4a0c962e1769fa9e2ee1e9911ac91328591acf05742d7a46ae449d124062a5999eaf0758091a2b33127f6185a966b1321e34898a6a756788bd4487cc448d3f9a9234fe4a08387cd441cfe6341217114c81455985cc49ba6a98c454a13788d14406cb2507b92ac3352c2456023d88f285664d513416488ad048a94b3149562cd)
(br 138
(br 103
(k 8 12 0x8cac42557a5891ab92bc5892a90bfc4b4aacfd2e13f64aa53547b34a3935a791314246d3e7e42426a6b89cfd2e26b4f4fd0e2128da274710e4d6273f47aec4a858a445299a57a54fe3349a9359fc4d1e237471554d4ca6490b2a5433f1429aa334f43acc988af90866a267fcfcc113e46abe86244b9192cd12266cb453e2666c247c8a14f91aaf9a93511a64a542366b130a6a6a8d57c8451e127fac632830ff808a598853a944ed2eb93fd6212eb927e9dabc235064bbfe42d3)
(br 38
(k 9 16 0x85a3e7f311065c93580c9c6abfc2e6526a9f20af22ef301117719ad3c4c50145d0f9a8f927cd554898c3caaa633f858f924531172809a44c9927ca0e4f5915643931648bd202c91226097a64c64649fc64b4cf64b4d329a9ac653e1167f972b3c44529725352957b051a304849731127e10f32a94c9accc6169509f608c92b2bd578a7ccd232633b7f892d14234d5a7cc62e294c92f4d52628d14a5c95ed31114f9aaa9111aa89f98c2e7e11e9f9fe2353f312771908d4f8a1405ab4f9aa8c9fa7611ac134e4e2f49fa3446a7d7227e83132649ec3f8aa2469dc6516609a68d22252d5b9a8a1234d328a9dc669a9f7f88314a4c9ec529930b232295429f135534ba1173f17252c9cffb0a34f957c849493b51c91a9e90ca443e3298ac3354688f2bc9a8a5326b33f85822c50a027f9aa94ac85d22480d3e6a876a847d1d4326b4f2bd0f2aa1fc8f1423f91e872bec33f7cc4c64911242c92c3353d850a22992229aa942bcfec98584fe43557c853c54cfee20e2c923645a866b31405aacd)
(br 181
(k 8 14 0x10f23d4f10f85a764064ea511ea7a1f1304cc9c8bdbd1e20e1e3e535a7b34aebfca783e4cd0b6b147d7c599f34f939317fc6c0fe7f93ea79aca7acc808f9668a389a3c3e48d2c51e7f89528cb14f8cd24ab13fa0e4f0905ca7caba1a16122a72cc2f4c953a8c8393b042554a588652859a1fe6b4b85cac4cd478b123d0e29e6b55893d3cafa168f5181fd62910de3fa943f8decd10193a168759813ea9928a94d6633b0bd2c48d5c96c489fe669fd073f0f9235922427f4f87f0df0b10b43a64334fe49d0ec95989fcd453c9c93a7f0b51abc29d922628f2be164c51a16c5794a534f8b90bd35bfc41abc318ff53cd6a5518972943f94e27d06af10635bfe421fe971fe41a7c9da9d62d3)
(k 9 15 0x2ac8727c294da4886d2d8e68f16252a2641d9a52dfe7f13b4d5fe27c4f96cbb14f16eba585f29a9fca3a764066aa393c2451d4b13e3fd3e2e11f477ca6b1b06b11a833785e96271538ff2e4a54f929295133fb042a56651935234a911a27d535b4186f15246a3c3895228d1a9f358389f26a91a6f0875488746a3d76159478de4fcc44c93e44d1f61858b3203592b29516641ac4418a652c84265765986b55c4c0fd6628576cd3fcfc27e9da7dfe5c88f121a2a76a752b4c7f8ff53e6a495559d89f19a7ba184fa0d0b12a90a262cc83669fe7eaf132495624b51b4389a84a90f432034facc9c4d50b4389a92a80a1eb33f849472129a9f28f1665846ac050f4f10b5e9316a87f58846b2498a02d52b264a46b14388d0fed52cd233f242116d598962234fa4c454d653548c3e261d488a34505112d91185af4469a6b15c8f90a94d50b37888943433f9114d4f947a6496a7e8583e65b270a190cfcfeb108b85847cfd520aa29e5545cfcfec902b8ff352a67e0c99fcc626262b0a833f92a02d56684a973413e46991b112022033f909114052a6688b89a64234d351a2644616bd1254050e1ec8942c8d519254059a2173f89b255e234cd0b13564e2551a3555229f3119a35627610a16ac066a87123a0a5210653a8ca59cc8798b242bd324fd62325522ab272235f46898ac28d9a96156d5569c85ff85))))
(br 146
(k 9 15 0x10b4cc43c3d3f1a685d2c3f87f588cf8596f4cc96a7ed34fcec478794f84a9631934c65678b18783ca7ccf90ae4a093e85a0e1533f45e8aaf22e15cb19fc4c4c8ab264ae153070c9678792acc93fcfc998af67c3cf627e4feba266427f5883dabc9bb3c14aab2cd0e2bcf70f85b3419f0b5291145d5e26b3745c5290f3f14b219882be16a513f3da16c93559a1aa8f27c6a9933f1aab32964f0109928cc22870f39853642c95664e24e9aa949aa64a1a4e9ab259a5bccd49cac83dd0e4214a4c9927b66c3c9bb3e160f6679cc19ed3acaf44066a286b2a50af308a50d390b3c9b87b296870f41ce7114f8cd49c19f518890743c9f276cfac84fc9e9b2107316f42eb29f3682953f4d93885cdc52d0d4787858cfe69cdc69d1d9f5d0a6b34fe5364f3f58821e1e93cd43d9665288767d742c4919da4e27d0f33ce60cf38a175d21e4d67ebb49d0f6721e939359fc4c42c309627f1c6ba0e3519ab35ab0909ba7e164b49fc84fe1fd0742e7641d5e50c9ac6c214cf2ee6a3f88f2bc4c9fccf54cfe26216484fe8387f33e8e730879faee1214a48a7e6f10e9f04ca44a521e9612241d65625bc4c992af2964252d432df47899fe4ef9)
(k 9 14 0x1fe9789c042be23550909cdfe44d5e2de9f83599e739bc851384d144890b5792734d0b466122bcb2bfe029512a90a268584aa270b889f249c51e168b24ef980a944cd2a2bcff216b9a58af22e5867e67ae4ff9089fa3459c2965b619fc2e26484a1cc448c66123fd2d424b3c9c8493148e4ea326e9fa1227e4e578a5a7e9f7fc846788f176359062ed1f3f3fc41abcd24fcaf33e171380cd453562121acc2d4a2624c593410a1cc67e4c61e4dd9f0b9a87f19f0b2a44ca54588af33c9b9fe16a519e33cf62cb3f484fe0f6c91313db3d524fcaf27e9bb3e174503d9371231385cfc3252d3da16cfb096542e63358887f042cd29596b3c8d8571fd0b9387f27f0b90b2490a4e33caf4845367e90cb616a58087f10f445069921eab33c67c045890f42d233ad548590b1227f9b90b80a942168dd55315b67e21731938559fc710ff1142ccf9b867d0e260af1cd3252c843c99242c2ba9e399c5573187cd5f2cd0b6c3d1b28e621473193838c9d1b038cc61f3510b1fc22455a44df3721e831233fa1e41d0f42cde7198cb59a1173113fb0c9c9faab1b898b0c9d234a421e93b256266cc5192364a9462173f89d142659a27e7f86f98b34e2565134893119b2b1fe9192342e635d58cb42fe7b4aca738a3224eaec4c2548f20cc226445b24e2cd98cd612233092364ae3244c64b351993d141637fc65138490b087b3c244ea7f1393cd602d5))))
(br 92
(br 126
(k 9 15 0x9d2169510a6685d4a9ec5867e85892a9f3f3dc142bd2a8114f508a7a852a226a10ca5094f33e02959a89727ea327e9592b53c659aa7453d2baa8cf8c92b2e94f4652b40a562226aa13042225d4a89ca6b614453b3f82b0c23295888c1257112568ca560a9f26a4a911247198293f22282c64539139a93f829958646d132544aa0a6520b1967a342f99e2632719e854783dc45014b83da3d5221695579194c498c4451d9e19f192250645c4c9bc154e4953544488c1446441a262280a553e48c4b94f98a46651312064f1951af44648953d2a4383790f0b33c4b9164f90e449ae7e1ec871428f26b0f33c879114067f75208b30d69f22298a32a71662326b2ed3e4651e950ca8ca8c494ca959278cc16be0ca8ca1c1773126b01a790b13e6b9589f8ca544594e14d1947c4cda43c82d1d1310e27d0b5190b8988d27c9fc2e0b6110fa3a1622627311764154e1a68f85887a9c89a0a8f6191952c9bc153ea11165193e22c9f3591353b0692a526e938a58b8bd274a59f85292b2922a9c8a520a50a5652445159894e9e23c9ca229f09f85cfc42d4b2745c12e41cfcbe2be7322a8347d1e5644c94a8f0f14351e1257c9ca3cac4e54a92c5e32b1)
(br 130
(k 9 15 0x51d37115242975e8974e99b3f02f693219fc2ca38a52767ed3052a3caf27d3a3fd9b2708da47357f8bd0de3daa490b4c2beaaa4a367e0f629ebe57d55259389da469abfc42d3567cdc5e8bd275a62f44b95e9d8588b2bc459764bc845dc8d1b3f02fa8c839f85ea5c8d7f87b2f55f27b09944f98648d354691115e4ce7f15129b68a5234bd336931b5485348758ccc456662c4a5234bda4c6da6294b122a52982404f73311e30ca53790e1053e6b93d3ca7abe234a942d3e4cc6b1063d84e99a7b99897294c327cd6a9035a354a58986d30c34b8a5458c33791e5793f0b9f8810de4b89729caf3daf42be5d478dec308d3d89729cde57d3347a941757a25c46c566a52a7e4e29a7b1865e9c4998d653a344186b29cf6a97f80ceff908ff9ca6a8d0af9fc2c4786b6182bd9b3f2234f3fcf6a927ea7b4d9f2b14d4a9335e93a23699a74f62f49d5891b27260ccc84a0d1a48c359774d123589234fa74a6a8e2bc9f91a34478afd74b7d353ea50b0a05478a8c327d4a51646bd938a522aaea7230e9a67890cec9dabf3913b4f98658d254a7d11622d9e5d88b14b4ee42a69ed4e46d271173b2362848b9594d9dd24d648c57c9d4b0afa5b3d068d28e13f1b29b272433b3585364e2845fa5b0c9f5391b4d430c7b20cdf3967a7446c428e3159a92145676bd7fc6469846db616216cd9288d0e2bd8c88d14d234bd336933311a5e8cf66cae2a09f2986694ca337881294f62357692cfe4e4650b34c4ba941bd862ed0b4f88b34c93a1669d354a7d1864f99e7f8539bcb129441a7e4e9d28a5bd3f464459a68cbfc20c731eec327a69371773f2669fbfeda8d0a32669fa0c8ba4a8249eb220c4b8f633d06698a742d465f22e8abd2163fd620f6a967b364307)
(k 9 13 0xa91631910ed30a14a8d3465634d16221d21548286b28b3061621d212568596153d0e4fd0f90d65a62a43065319060d3eb2d3ae845a12609430b0c14a8c151a4258c6446582439464fd0f3fe4243c43b3d62d3a69f4b098227e6713ec1909214450e4e54d0f647c4417d2e458d6c14a89729c872327b0e68f58a3421e97ba890c669a1132111a9546443e173111e51890d852e13e6b28d533f12a3d8b0aab3f14b8cc3e1629c3ca7c972a586cf88889c2411e57c4cd24ac9c5850b32a3321808a54dccf0a9b7cfc85c1c1533f328f28cccc2c6630f0d38d9374fe422564f01065858879cca3921a6c9e3228c5192ab169c264a0834f91aaf14e4fd3e6b067abd0614f1942c6b45c4c41a161229f2be326991146a5427d5e939473fd092be32161555170b08121517194b8950af418f645c1c9191e428e31946833cff42a5da6b12c2548e2505a615e84c9d0b08f99a7ea7b4e0e1c54d48507276204851c66aff8ca8e2abd11a8489d4d44a93a4bc2c1eccaa9888236228f2228310b2362284a2c8a91547aa43491a6791628b112a488a34f6af21288a2a494ca4550b83a8d7a5351106321d4293843a842047b9fa5e1623d5b46c5562cd)))
(br 80
(br 102
(k 9 16 0xa5186468c928295a66633510b6490b30e6a0feacac43fa16c9328678fec92946791e3fac657252c29a90b52832a1c7f23446a173911a716488f2b2649c5621c47f11e6d15983a545967f210895d957354c88324e85dc41c62e1566f1fc839faa41c69e13513356a893b24324a50c699938c954b0c579865582fce54132847aecc315e834483395ec983a343288b8385f23c32a568399e7114d9f94d839fe8615e3fa0e4eb10b327eab388ab46a4e25c8714f96a36225339f9bc968a39fa3c4790ecf548ab2cc44a9e83a2cfed5a482bc7f53616a52822a58607f2255f5950616c90878593f49d073fac493a164fcfe1fc40a3d1b07fa0cfd52d592c545051a6494a6a9412372b9a893a56c924ec325693a348da7e93b562a27f151873510b30e6a992c485a94afa9e46c3fc544cc2e7e574a3a173587b566230c2252ba0a64a50ab9f93561a1622485ab63face82c914795a82b192bf418c4b3ea5a44d2126e3f4cfa7c6d2b618cf3f4919fdaa48c2ae368aa466d15b8da269593b57ccaa503f124fecf15f8a87f90c1d1a23c599fc6187f59c9c478ee1c4fd2a5561ad3326abb2989ca46b1354ff3f05996261cdc61cfcee4fcca95b3c85a4e5653b485273fc1e4b0510b55885cdc8ac9d8649c4967efd24e8a915495fb410899292b49e2ac30af33e4b0b64847bf415f25ac92ba6c2d4a24e0ff15448cf95acc4c67e8aa160ee95cfdfa0ef273faadab01)
(br 126
(k 8 14 0x4fd622cdab6d11a5893926a896acc4a7a0a41525649614c487c65624e5494c5aa7d21628294a0a589f62a8789ac5c324fb3f898b12928d09fa4a9a950954c99258a0a7d93abc9a8a4acc5352ac1939172734724b3f1152c505958d54165a94d3eda2528cc3c6ac5c21d4794c544fe4b1312e2bc495498594e6f5984fc6caf8a8d525583273e84aa349fb544c8954693f589136ad1c85a363561e89cd662c324a11b139a8972360a30c8123460a4659a529aa644651a6193f0512398a32b14ac249392780a4a49e3213e952333b12a4f887ca616166956acc44f94e43d2726a94d3d2ac3a59350af9ac2c2be724fd6153e6ac314f9aa324fe620b33fcfc358b33fd3e92d589913464a388aa573fa4c2c9f094c2c4f9ae7ec38294351d3f5849395d84cac93a1ea7a7e1aa9595cc453a1e49d138bc6562a5)
(br 130
(k 9 15 0x186a51864554a84c2c30d09858c313f41e2b0b529b4549134244c8bb0785884a26154ba9ba8e0ba951ce0f0b528679070bb3f85b0cff6acb42365d0a67554890a5b614ad4711396a133709fa565a9dc1e167d0fe529864fc8d9379699626096cfd767722b4f22b2b848a533c99c542bf3995d3417cca2ac67aa4ef2d7f88a95196bfe0e8d04aca996b0c294e7099b8295f24f8852ed873509d1b626a99f84de5ac3838c31562ad3af915e2c4d53facc5652a2b2956188f1bca6b241fe5a9f48c1c13f212e8da1feba4acf996a964f252361529acfc9a9534f8992d48c30e6a549dc54d3c54cadfe15e7d04fd7656a794b2d1aa5592b53d869d93c048493b83884922bea748488d4889f0d69529d4b4d0b114ec34e90948cc14689f15e8d52d764e4ac4f9862ec95a4ec3529ab4d1aa4e46092ea6c9d869d2122569ac6c95a7721456da18c678ab358672154ea50cebba6a35ff19)
(k 9 14 0x58525464253614ae164cd271632b4c525699298c9f44961634d861fe93a7c69b0cd62330b438c340461a4f2b21692c1c61a17194a85d1f495a0f250fb1958d34929011f325a58d306b23da6c320e27f2b24a4ed3f98c1eb30b4a80d69ad867f0b8984590e3fc951923d632d1f244d865892144cf92c4fe3e4a7a5690b0c4ee56a78bab16993b45c23e634728e09990cc43ea5a2e83f9b45d9167d174a7139fd844c4b10fb219fcae162433b2274753cff13b7fa7c3fe96a7a8ec31feb18cdb4a49195388ca9d493590e58860a9265053e6b2d9cc66262761ae9e93cac0fc4ba6c1c0e68f9584b83a7260cc42767fd3673194a847ce45d304a78952c6632b0b11751621c5391e9514e47c4e1e4a5210ba33cd5ff19b6a34518aba4a4a10f4fe16a5cb54a4c53524f2521ea7a0f2d6193110e9d24f258982464e262c39aa7461851c6dff4d8082691946aa498a4ea7acc4fe166990f4fd8693d6453c42cbf3f61823692c114929d1a3ec65fea314a2328b2621fc85a4b4c4fe92ff3eac450e1e7f94905f23ccb612267e0baa926b19a7891116a52724fec2aecc421e6252a24a496d33d0e1174952c651a11953e927cdb449d3fb0a9f5d3ec4e2ad5))))
(br 89
(br 102
(k 8 13 0x13535430d4a237272a47164c54529416abf44e875548a967891bf5155887eac5aa648651d454b3c1edf21bcfd0651d4def954b54c92164d5aa42cd58a849cca8f1fc3d9bdf27ea95120fe1fd8620f1185a9484821c7b548fe49216718ab249aa1646c9fc2dfad54acc4489866a99207722a82a3d535b13a7f5888f0ab888c342d92910ab0bac38884fcf6cf2229ab0e0a425aa9d065518a3a4705153114eac4e2212c93551109f9ed924854a51d0b40cac0df0b529aa49d0b64c1d2a30c4d6127e909618af1be16a51514089fa62a0aa62ad515e2be167eb25132509d2a5566a90b52847a949d2464e9b8a9082a82a98d92d19252c86173f09167cdc648d54e92242ca4d1d4b273b86494b0b1528f04ab24a5939867f14aaf14a54b3e56454cf10b49cf63f4f2a51fa2549d23c7f93b544795e3fa16525fa27f0b4ab251301)
(k 9 15 0x49c95ac30b149163553252a80d3454a162172108f3fac421ca385854a3d6331329f4588a910e51c2cb19892528d1344888aa483a9243d2b22507446630b152524feb14a92780cb490a0221695368fa53c899696319093c2e4249ca91fd6249c908cf589f6324dc85cfc95ac32780844d62a928f0b0b13fc9c33cab4890b33d5e1952b41d86710a5186a79399f19226244af2ac51df285a941febec393c053a2933f16290c9c0cf9fb0d522f680cfe16324a751d0b14a2944c9bd5f0193cac6192d58d3c5790b618831ec7f2426f93c1c2ec57cde57a9e4e67893b0ccf4ec652b051054665a2244ec9d193e8890fe951372633f4ac8985a3220e8ca542634f4ad743c88cc14de9d939f61208996a644648996aa480901466264650182a7442c7f849354ad1911e3fc9e0295618329463c893c2563250bb8584aac64e8a9f3312264a84ea5b132550243c3cb3d631922a85a321fe4f0152b54274956a86f29e9541532649314656214fa0a64c913a4a9314cb548cac626232b114f4c86f2a51280a32d5141425aa8c898b54b1a7a550e2a50127ecf0328df0b4ca555e0b14c4fa80a64414b1928a7c44818ca029d27e4c64e08153c9e3257d3f958204fec119f1919f31a7a55861610ff2b255632518644c956aa2258c6421c85a8c859e4fa3541e61e44c32d667f0b44885ced2a58cc49592b9b95f0fa4ad243cd2e4e0fe67b54988f644a570b9fc054afd))
(br 126
(k 8 13 0x26292c4c5290944d9f37109296024055f271621f4b12964a505254c52b0f1152964ea098217a52d854192852cdc4c97a6a94b27226187391cd2b0f9892326a41c4c84a273722717095274c16187f23d4a18299324bd2955f27809949384c6be952970152820a58a964b2761880c9d5f2b10124e87cc52a49d5e0496035993a5612116af296268904a8b13ec244b982c3095414b1af88130692a5039a55134157a2349558846a8d13415921ec7352abe4e141849476194a950a598a12b1192589aa9da83138786095e304b152c9c57c4e2f19)
(k 9 14 0x22608987cc52b091217f830e229587c64296ff9088cbfd3784889212579949548e4f011f245c3e4f3372028cc6d0f1457cc9d8620e878f9939c4618f689962a9579195281ed2a732940811e54b212c6326384c944ad928c889112324d38392715460962d31626d8ca569a194608952c69b27242484b1a6c648c88cd35622334d2333b90b4cfa08b2be4219563191629088941d39446622045791721116b18ca551a235172122555f27121234fa324712352b0709e3044d52757a0c9aa2e264aa2442451abe4e12a51c9d357f860b0c324a593abc9abfe9616787d053b08b38d1c38cd62643ca587d9dbfc3e94a91b044492a1c51aaf90c657b1510f8987d23669c962a2bab121f1310f49e261f4246ba6558c9495a0e46dfe9391343e62194c992a561217a22582ff29a7fac41c4c94688b5ec4c49e9a536826089dbfd4643e2622b472f493d3563098c92709d9389d8cbfc34e362ce92c9e1249c4269aff8ca548ca6a93c4e02d50c34266e48499a367708d45cadfe48461b4e0e09caa31b61a133741c528f9294c31ed3a55890a9429643074ac9e4a23689cdc91a6695bfc34d2a60895c6c90b049aa82af5e8a50c390b041875f32be49a8ab28e73234ec9e0224b2b1cd13242296770717a6a86493a7b30586214c152873324a517a4e99234d4b5d47848a0448c8c2435fa2a76a6a953e29425ac48d13a4698252b0c294c94e91a7b57c9c9aa8e4d5478d89c9cd6f46c6a962354b146a6b5f91813a7b8d97c4e6be46e8e486968b9586d294c110a60a96534c1aed442f6a22f58228d3a5f9394d23490a749396130642bd9dbfe3305))))))
(br 103
(br 89
(br 93
(k 8 12 0x2033f27e7e8fd56ca44fe12d51fa3f63ea79093f45a9096a95a66be466a0b21978cd0ca80b54242b985c167e2173f4bc8c92a4656a7e88ac4c48cca5ac255b2913516b3f8aa0a4d59a4d5fab909ac261e24b0917280c567ed5b3a1c41626669722b4cd136bd2365ccd4233490cf358985cd26130597856ca48990e336931b19ab9588b93348c9722e4cd38919589192929a9966315092d4496c669215a5c9e4873366b096a90f11556a371317a46cd556c2446d2a46d5acd7cd1c329aa5c99a51d4b8a8cd2f4d5848bd3352909b66ae6422bc495ab0915a4ab35f307)
(k 9 15 0x3c963090d584a2a88b348aa124548ab559a672223f47e936bd0f258b56124dcd513b2124a80c459a7720a8a852995fa4dd9a10b5ac550522a5260a19622cd0a532bf572172fd40509455aa8726e4549fbf54a17c41692a694f7ea1d7221d1926e9b27efd8487e9521bca54d882c94a14068e770534d827d25522cb49065256ef3f7ea1d9a42484ad44d6127cb54a4a6a7c8544da8584939214a961c144d90e89887294919a8c929692fd13d82a2a2a30592858c14d5a48d59a892ab5f23e5154058620a6a8d556d44569ab3584d1cfe0cd3f5533f226464a9292fd97a9c4e90944e6a414c320b0913d5a9aa1aa9d9ac4e323e5153543e627054b5522e495212a11114a9427114982a225252b809f2a966d1ccf1b1093f9095e9352127f669257e93130cf907f5ac247c93d49622cd13598a22fd3282e995074644662684843a847f61ad422b3144d093fab44a85d32bf6522c49ea2684ad484986215368caf4214a9438a79a84fcde92fd0b13e4ee1f295284a93f4cecd8d8f910a2f4b527c2444e6e425134c66afd26a19e224d49acf5f2cd4e88c9114666abd13588b342d4bd4591933c545389aa228914b1933bf57221c85c249ea62fd1138ca620ca1945144cc5fa232791128c95a87028a2662cd84cd4116194a13f952870fec31471950754b3662f96ac3c5e99a3348fa5f454e84ec1497bf6524bc97ddc42d4a1953d21f195a8a94555b291524fc9292afd66c6c8aa6a42c859527d8285d7e842e7e97c1497cd59ab9439150f6fd46c928b98a9fb0f1195e884d2ca9829fb2f538b5216bd24a4ab34464a95296a56ca419b3d495f206f66d2e429d17a4459a2f62a2434b82ae60eaf))
(br 92
(br 94
(k 9 15 0x335524cd0f11f1b4ea4c1093f49e9b0f239a7e1e4252143d1145884a3c222b1485365769cdc4141e62a13eb10ce9182d2482a9b2143d162332501e55941d2e43050799994390a571557849693051629889512a82d16571515252e0a4cd4b8ac85a70725e4844fcd4e622b21119909623c9ce1e234888ff90c147ea3246ac48a911455fa28a9d9c63279242514ff8289b3fd1a26a8c9ccff3cc6c589153cc3d164d4485059988d9a8930f27397d9c829628d87920e972b1113c9151ff0538a2d5ea704fe468cc25aa52cd34fc4f8556433f43e1661c444fe26668d325f190ca8d4984be969f9ac5d8092f335ab099a9192924466a25f4b4ce330922226d0a1a72b464ba52c95a5ed31123d89aa1669a24a634c8d3590b34d064dcfec32182899a5f1925e8f95144445cc61f35101113318986aa263e2270142458c46473f7e84d8b18cccc414952c5a72b0c645bfc4649b999674eda71f2424d890a2e330f0d342d233c901204b1468a91aad319ab3c2e5626290a355556848523a4881246c305202988ad58642526468d2629094dbd869184909b485b2a47554dcfe2a97)
(k 9 14 0x26a52ad45a90e53a1e14c9b465fe8389fa5c95936a74dc49c1c21ece5bd4e5866f0912b4cd37ae88712b99a9d07a6bfe0a8d22225d3f2c33741c42d194b94e9bc246994b8cbfe0a9d0ff11b3f298b3cfd3609bb3c151109fd849b82cbcff4b888897829c488a0a9b9b850e0aaf15982a6e0ecd20e4cc46c6cce454a699da64555e1367fc1414a58d35a659d1a66a17154b9110af88ab488b34568cd2726092ba6a34528d3589355351aad4b85d9a657ab4cd25219e9a8d83c544655e21669abe0e464d33fd2e15e8712f4ac8b57a5d0720e4392e41cceff4691941cff4ec1642951096a89512eb18a93f26e33c6caf2129782820f0b88ad42326741d1a25c9dac44bc455b150974a919177075a90b4653a1744b97645a952326f0946c1642234fd1fa6a88d8acfc4555a15b15469faaf1aa35515469fabb43c47e364bc22dab1987a9c84a3244456c567e2b47eb563e2948d2b48fa7e4e92b4650946c144a8a656bf421e2a15b2f84b56ce970569ce364443cbf61e2130515afd4bcde6a9f0af34c99a1e2ecd356ad6220ca26a975ac459a6a92944443b4ca535488887529f49086b23287202959a9136aa342545aa1e22405214a51a27e876aab44686512eb58888b116585319fa5daacd8a86a90f4b94422d2e116d55399419b614088b43c9bc6e6280a34529aa22d1a1128d194ce10146cd44c51b292c298b5432aab114bcfdfa4049d222fd222cd08b27414d1aaf1114bb366620345698a7336372b0bb338af11529a2cd315e69a2469a6d0e4a47e99b49445014bcfc95a0e7f8ff4e89b20eaf12f5789b1767e9766c860aa9))
(br 86
(k 9 14 0x99a2a97058c5536d320246e22af0bb222af9292912631843aec46abcd3b38979fbfe2a216a516b1107346d36c966c8430490b4d4a237113540e7111a6b192c8440453c3d3739cd6124d4496229d46d5e9f06a993318a8af8088abfc7f95e9524b13888af95859d0e4051a4c5aaff0d51aa875dc4c0e67fa1ece4bd4eaf9a864a6c8a915a2abc1a7454fe2aff9090b3f4439614b90713a7fa5d5f1121e26a878d83da1d0757b24d566aa416221643374d8a70fd4266e3fd0953cd43f49ac6cd5989fe84c3ce625e6ac24909aaff0739b94a9f1093fcee40511425219b92183a6da6212a29098d89fc25aa775d884cac88a2a84a273f22a4fe128888fc850939d146993689852a272d8093144dfa42cfd12169d141e50139cd61337098a032f2c612d512a8983aa6e223562a3553d1196aac6122a4a5c64a6a76d309b46cd642ff4b88fc8495c6c12b010e64d907213490122a29d679ac851aff57af46aa66355768789b9cc97992a92ee3643c4a62a970a3c565226a878d8771314567e8da1daabb8986a8a3c95158d9fc494a3a5f358d8d5879cc5a9219a9334fe2a6aa5c0ef25949254d636244439134bcee716aaee12227251099293f8aca453c6d5e27f1512a96a6a9d133111b296a9acfd2e24c13ce69b87cdc21e89cd438a03154b576d50e65789bcb5369ac6d9af9)
(k 9 15 0x1fe20240633094fad48792f4dda611b05354579258d89587bf552c322a578849fe8b1feaf9980c3a3a56522bcc3a29ab1526f096990930c2a5fe20aa96199c7fa2c514ff4aabe372b14557a26135389ccd30da4e84e9c4ba8b8481a4b14a91aaf0ca41d294aa942bd2a2c48d2028cad516ff8a88d27446cd34a8954eb0c4ea4a2766f0912a232b52c49d2028d45bfe0b2108495e425a7255a90916a4253a46c6c61a12d38281833d8791b27b0f69b0daaf92268c897c66128a80e70544a32c318684cbc54a32ff909113f5152328ab546aa5c7e88b27e3298a944646aa25362327d10a2c5aa9b458fd26c485353565f1939c24415364151545bfe6625ec32a29291949642255194966a26df2730c94d89b9b87d2327326ea3a6e1220b2b525357fa2e3645430e2284a2b3d1357e90926afd8d8c3117157f8953e5ab3111b4d986898fd26e13251138d819c7161cd5fe4c5ab19879114652124a5be330910599890c14fd4265e414f942495c544be972183d1495a1e3f53597c6c95a6622e2a23439b0e6aff57af42742ed1aff8285390e58bfc9b8b17fc154a2945790e4ec2446562ff5a91b10558cdc8291a9abfd9a19b1b12e19caf232977fc146998657a37151070a741d1a186a5a6bfe2a29252e32ff828c94559b214a93529a96843a5b379ac2452a37152364dc53c6e1305058c554a25cd34d586d54f83e9871533427e876184bd244bb0d9ad50bb2be7e234d57f86acfc4eabcbb14f1b6189712ec31feaf66c155213a11a4ec6e262ec5392e9d84c142bc8aa4a7d8996d15e4b9a67d069a1e3634e6f596185dc950b09bb0caf0c68792b4e12b516a2a50f13f8aa1e9720e8a843d66364f61ed361b55f2a1))))
(br 105
(br 83
(k 8 14 0x24f050c38f89587c548f8d5938a55a893c14fd454225196ac3d869f0495869582852982588a530d2afd0c1a284ad34404e6528a54ab064f050a56096261952324c346d2b158f84a562649ab09454a2a4f0583cac58864a2507568b121e8b0ad3993a9f5288115f0718627d4b1f0ad87ca4b98a8578c127d4a2b695275865cc7c12ac3a29730782c844f52b8a84ec944e92b3d8290949c4964f0512528a5dcf64ed58389509530e6212b2730493b0e7ad587be45c96a27cf9528c14c44fc9c0a3174a560cf64e28d3d61be5aa51c878bb304ad3553f270a4a7a815a95a4a52a25495be68aaf2929e93e0ff1b1cd2a28b3d408206bf3d52daac30c32c54a52daab98a8c925e232816aae40cb294a84aa5c40865205194aa944093d4652ac1a2b0dfb17)
(br 92
(k 8 14 0x46a9417649c1d1623553051158bb548aa0a20288a329ba4f3512751c55055e90522a82cac92898a829fa8e2a4cd2b1418aa2292cfe0abd83a3c129b6a9a8fc84a691b173542c52145ab445d3f51885cc52a4c51f5896129aa0c7e42bd8a8b6cac116a53e845953454688b4ec844bd2ba2897d1642121a2d864ebd829174651125e8cc246191b212328b93584b5452e2e0a641e728d1174d162ad90888a634b2c42348b99a7e9dc857b1523e31a7e27516465495494913b352224ed3fb093f2ec857b057fa5c25d2a4fc4988f28c95a7e93b0c544d5fa1be0a4853b8a93f7f90913fb0c140e64997ec31593a5c536124cd410b128ec33f145a6ab32b8a94510649d2c97871496674902ea4e8b2b121b0915a4a4b3f82c1c4993f9a93f25dfa0f258a5c9528ca2a9e938ac5d7aaf)
(k 9 14 0xaf95a6a24f2d1ff4d14b354fc24619174f92757a022130713a8da2e83abe4af90b12547ca2e810814d64e8ba7d5e30c4266a9f2c5fe182589869712a8babc0bf178da7c30d2e4584bac42552ec38b84b90e49d6733d3417425ca6955d98735095a7820c952ecf69b174fbfd4b1513e14a8127e2efd093a7d6a11752a7d8227a609629f2a5017f88a9fe971153e4ae1e4958fa7d86d506abfd5249d094444567f0109b3fe623fe2295c1d7a26c4a52aa535426d114251e6aaf460921589aa4249e9631128e9f9354548cb56964dd3f45e7b012ca4192a80856ce64da366a24f454fc8b4ee2b215ebfd2e1ab0924e22a5e9ccd58ba945351150642203351159aa23211214f62b175a838cc420d2e5362f2109356cadc866b090834b94b8b8adcd66f1122a9a812f15a6a6a69518974ac057aff4f91520e8b94a952024fad43fe2ac91111214452e4864e44492c562e73a289fc9501111404ef178d8ad88d12e8ba7c578ac8420d3f1113d53434a5d2b017faf55ead)))
(br 97
(br 83
(br 126
(k 8 14 0x80a4a29632bd24a50a022f44a45d50a9692b3105a2a372b15e17636237314bd7a0ca4c4ee598a54fc9e6a28505142a8c6e571f1326492f52897c657a2f495296b30976a93e4acf44a93e9b9ac3c6094212752c9552d151b2968da4ed58089395e8da964a295413049ca8452d2e51ac2b9139529825643fd2e2b011026489517566095acc054b253284a9632795864962b329425d3a2ccc16a864a4b2746d4b010b330412d5ea593a8425d3a4a452d155e4a432b558251ca556c3c8cb598da567a255453541034b4b95eb3025d0295a2893a05aac109f938678794557a963317)
(k 9 15 0x24b271ff0f24f2b24ef911f8d9353e64e3fe1e9f10f27b273f907464a68bb2757acc4b93d5d95e194892968dcf4fe4956153460a373d938672bc3f86b5da7c57a551b1710790850cac54a329b8af2a65721a584f9533526e56e8b2109d9bbe52b152254ada7e42152a195bfe36182529cc274a92555f2515e1cd3e54860cf49d0974d25caf4aa84808a54f95215ea50671fc7192942176029d59cd44f9092bcc1039d9d557f9574d4a8a113eab2e51a1cc2ce33511074a966a1166529515360f254ec840e7596088dc969a52848a2428e3e630ba18c4b13c7d379c434a860de71a6c94176822bc9e9cebf014ebe64f051198d88aa12971fe4e11b8f846a24a14f64e4f61f151192e92a4644653ab387c266a0a182884a54929430539c9c829524a8cf1b95859d449eb044b9354953d3fa749288da69519ec6c46cc1a58c19ec562e04e9fca926d2b8fc6c3e8a12928498295a6882a25074e88fb043f8a8c163e1c60e9d9ec9c9888984a942631c64e9d3067b0f7cb541194ae0a977f88ba0f4515b9abfd5e47c8faac4be0aff5d92513590857a574b8cbfe121174bbfc8fa2ebb12b8fa2e7fabe2a454113214d60b5149454be4222894566a20a89306a2ff0f9549014551b178d84497298cd46093a4c66b01172809218cc545993d6085998301466a305082c7ce64550751889295075d8892cc338e6a51c4a957c9445d1f9ea2a0b139946511948d93a54d041bce2792be4a5041746fa0c941ccaf38cf60af9939094649e89b989722a290cf419cd531cc512262890a59ce62958885d102853544a8318e6ffa5c4633351353ca32558bb26c90c6613251352433d26b190f260cc5fe6a8795cc561ebd))
(br 92
(k 8 12 0x12a22aa35e8952cc51af60e8f095a685992a549f490a3417e4293af62a15210bb0c857a0315e8b32a4bb21b6cfc4a952505595ec9e0a4244fc46c5d2a54c5495953051210af099aa0a49c2fcfe2abd7f84ac444d566d514a6a852aa4fa293174688c9e57b1517a8b85d5989d4da32fd87a5c5290f8890f20327222256129703cc461e51c957a23487a2e83c4449c6b0d65db064241d46a510751af62a46c49c8ca5e6a4661e2ee0f090bb1ae4e4d50e51c55aa25c859460549f48d9fc857628c732b25294639c2c23642bb93c1e0a24f4d565114bc4dcd49791b9591123ea58cc5dfa9f)
(br 80
(k 9 15 0x8aa0b0793893b3411acd5d8cd518bb28d2b153f62e105939cc93a8cbb7ca3c66812b1f968719ec9daa1493356633552d58a80d50ba9596c2e7e1ab3f8fd6447d194ac9e0a3e459b342554a98a33150a925652fd166549fa8c8a925438cf5f2d587866c546aa0a414d58c880a436356e6a414e29519a335aa82aa5fe9720a5a94a12d7cc7daa3545363f057f9178d8f94548dbf44d49ebe63ed5878f94250520aff20282a2a8c84a9199ea0b278f89fc7dfad54b849e420a7179abfc45e364d5feb50a58bbf449c27f4990c1dff055da7c1672741c83a4f2d12e2ce4f3584892c2df224e49c3391f1712a90c1e1627c4ac5d1aa58a84f9521822e9dd2b2712b072562764a4a49d83c2c456c63e63642ca99f89d05d234ffa6aba9509d92cd53f09d59859a75f20c2770f9a6abaac94c7c96c4b4acf64f1f8292511b1509ac553241d1a52a541bd35829278dacc3262a0ab9fc7e0aa96689f90e4bc7c4fd5211b4acd4a54f89a95d2926a9d59c9c92a2a08166c559211a913366a12aab14d3bc6d2952c5dfaaf)
(k 9 15 0x4456a52880cd4a56a9fd0709bc2c5296a4e87ca247ca55aa7f4fc3c5a9195e94b7e9193f480cd5aa23e9522a82aa45660a8a86a99b1598c2c3562a3e5151f2d541512414e28c8a4c2d1f4ac9e0e3f49d1fad51155a87944d7a13d42d359bbe59a24ef919a8a9f3316aa248893542d7a0969c6124ebe49bc459a4a62a52dfa49d3126b0927afd6aa540fab53f6526ac661e971278a9277e8a5c648c96352e03275a96352c1c64a8ca03275e9276683e9192ead492a32232974aaf4528196c717233274abf44b87f4ab344543f59b638b8829f28ca034b93a3e8a464222978cad483a0a264815a82b90f4f7ea56523343f9522a4cd7ec5c4a9134f5051fa43a544ab363e0f9294a6953fc9e3645c7f1f2829050e2f94ac9c40bf49a9417ea0a2253d7c8a0bf43f953118b90b2a60f2521625d278fc643f4cd8b9051053368a9ebe4335034128b3593c053aaf))))
(br 127
(k 9 15 0x49cb91679ea96a717229e322971580ad44b92724e4ba35722949b4642e92a59d1a8953c14848958c9198088fc051511b195cb546a846ae446a542968946a9c29cb3916876aab4294d5031c1d0e8d5c88d02891b3143b555b3f8a84d913010a746c6480cfc4394e83d260aa920e29c5ca7c998a72e6968b083a35733f093d353e2c445a5c9a90718327a6a7d722968b0c62bf3352d168d060c9e9a9aa7d4ea514e6088d5784c9625a91a879f95212e8394b53a344bac516ad8a85347d4fc1c4653e9704392e45c648ca7ca93e860a7cb391644a1c9708b4b90e5353f0746ae4979521829531897a9516182a51125d12752851429322a4ba7d4f8939ac670a55098c50a7c4da324cd4b83a2d1aa782883ae4ad0672bd014264e9566c84b0a322e446c059a4f4539674a95a668a8a9e7b276a829b2152d13010634688d83a546a88b43d1b46a4f3d0b106b2553e2554e8d528b11412551e8d66a844f89f2c54a2249f4c5352a5aa18c8b1e41836141d4b212c40a76d83a551a3559ab91016a9622625927a98c84485728094f354684cd04b118990a02a6a5288844a1e828d4a88d35552ad8ac5c4062e49d0708d88a031747890a6b0926b1111690a2f19117014b88dcf44669b09116349aa22280cf452d173146845cc5528c88bcf48b8c13193d112c14fc864f1525e546664cc0ca44d460229651306332f90c14569274ce024bc889e51242440c651108d99c069a13193c042aa621749534c54e20c6459a44d88945c6322cd28d15280cbc4649b3892a26d129f90cd54ebd)
(br 83
(k 9 14 0x14b1520e97c144c9921025c8cb2f52bf48a8649f4a50cab97ea1283843ae4a54050917252bf64ed525e236455076aa6e6246d0f8991513ea5039a55fa2ce2aaf93825e9b6ac1c92c3e12bd0775e8a52f566454b38894f8bd57ccc4c53e59c6c0bf1b6a8225aab38089f5360a043a25aab310e3ca7e2b278f8234ad5cc5414a46a2d1b988529671b89bf4528fd598449671b5ec2408da25fa879888aa2e2621c9510eb384b561f3502e60e9f8892f64883a655a20e93a7c84cbd4a173071730f152318a559860a953f278a94543d0715e55c9d7a17307212234bd5789f5cc9e0b2104dc6daa46e26355451256ac260e1318493d22e26d58793d234b511a07357983059ea942569a4c50146852b067ad514a24b4557af4354ee354c6ad93be427d7249d4a24ef9079889277ca647ca955a24a8d854be68aaf5e91326292a7b270ad4d452c948d8c960cf64f016a88da7c87916d523687a34529aa21d1ab917a46abc4495a2b53d8d8f91fc6ac3c9ea7d8223439912bd17a7cab55f278a8a53548d0a09948d4a91b97abc2ccd52e4a52a852a853d17a6496652c963621c284965057a25e4b52a555e1aaa314a9560c9c2f4a53248da2852dbd5629572232c16ac4dfb17)
(br 87
(k 8 13 0x1964ec13f47ea6422e93a249526502233610a5a7f4585c84caa522e07938c950193897c1c8aa32255fb170e212a4b48c9c97925464d212e9585a068a3f427cce3785719d27278daf409b8d812e4f0147a2449e36955e8fd46d4acd04c8775583bc6d3f2741d2a09f4acd44f51353d2b177e8469f24f967270f945c9f13eb393c540ee29a55138bbf54a2acb314a7ea2a23446c0445541a7bf6371766a8488a2a4555221e93ace6a4549749c94c1e42237010a2a1d664abf4a28a7c2d6623d21549454ac562e454aaa4b2912593a2f1b7c87722c4ac5c898909952b2924e2034f8bc6d4a49d1724e838fd8ba22242444c14ac5ce74504b9f9257c8792da8092a8d8bc6d7aad12741c4f8a926a29a7e4e28b2183a360a21e12a9f93cd42551a58c5dfa11b171158bac59ab9)
(k 9 13 0x47af4a1101939fa22a80c9cfd8d9276a942a5014ec2a52362a2bb27112a7c55aa2228aa6b4f1492891a891276ac65fab921210f096a91111a60c549aa2a8cb549a90e53e2efd5c92744c7ec2488a2a3e65a3ca12cd2122849b46445d2a93a26ad8a9fb290f93f438a133166898be438919554874ac255ad51356a86acc5131664f9aa791aa89a2c27d4a6ab062a4d5177eae52f0f19a16a814f95a21252a84426427cab493a124554a95948bd0f9568f95ec9c2064a56a922b5f246492a6d7b0912552562525275ea2e2b5f2cd47864871589f33129449d318a949262957cb3426c9f92895495f254497c6427caca5e8f3e99b27a4c245e9528b892af6120873349b989c449d0992a3df2ad6a86691752c54234cd90c148a915a4a2ed5093c2466c55aa20a2062a41552d59f8d58ba3c88845c93c869aa51314a91190a362a14d2367e8bc55aa24f3f16d2c3273e91b2182a7d7307))))))))
(br 128
(br 89
(br 99
(br 130
(k 8 13 0x1f49d10b4bc37d2e0e09d3568f1942ca995abc5c841e7e41e6e454a995dac958a99fc954a125a5c1d2b57c74978a59692f2162a4b7a0cfe564be32474a0cb60f131323555e4890b3546a9e48590b4adaaaf3e8a0c1c9592b92a965a037c1caccad324ae4aa58e87d12224c7b1bdaa1fc959bd4a245572510b23d2257a6457812e46af14b919f5321ec1763a7c859929bd4a55a9d3b2720e46c3b9fc4ba3c4e52a4e54a0de9554b3e6e274953249ca2a54a95359783e8da9906f47a946095e2bf2b41e5a9526e8ca0e0ff5f95a764ec326e9583ec9c4dc1bd6f3f8da5e1aaa10a16a9f64e7709fa16b73ecae821232725e4be1642c5597685d9e4e771273d8529927b9fc1c2f95e19e5393cae4a08da44ef370a1244ef270c9296432f10b9ba5f0726e978af142cf93cad86cd)
(br 100
(k 9 13 0x93a2641e5f2d14b40d0949d4a2a5090f7275794142489a4ea511622d0e44d190f637c9d46af8aab42827d10f091465155244d2f8aabd5a49c848a3939454d52d4ae270b1358ba4a84cbc9388ca565d979eec352bf4254256134d3682ea364bc7f81b0d1323291c2495c9cfa4548ba4b27061a288ba834593a2b132f691c2442445933213088728e2a2968f21e4eaf56852c9c4665ec314b0926a4d541959172932f8c8a51f513137eb54909417e88d88d95ead93a574108f24e89529274ad2ac31274c52f504a0cdd5a95c5e8a42c3a91349c37c2d2b411272cb0b4a92742d4b091424bc7f23d2a2548f24e8952b0e5a25ec329a8b9870725e93891a1e2e506122274145d2f45ab43f62697a4e2bd278b92761a262a4bd3724e978af859dc1ee7e9b885954d5409151ee4249d2a892169792f3562a256824bd274fcf6ad11e33d3f2f92f6187f23c3db3e4e1ec931213d8f2a557cac2ee7e58d270f6afa5c1e4acd)
(k 9 13 0x30dfb110b756c744799e2b49557b54096cfe271d04be272d8aa655a1731d1418990e991194ab0dfa2828acb442df288b0d9a0bb93b3421e1225e9d61c65aa97049d0ef90918eadc4388757a655a102c32268e90e6195e997e99a25a8cc5492a4ecd22e8492353a9afd26ea59372274b7e99b0b1fa29b3766b0c93a2a49e5af919a30ebe44d07a5837cbc0df172ed2e32335250c622cbaa72de461845bc9c6794e8516e6b08ba590a1be4e5d3366f1d52895bf48712756a3a47495c4dfaa525e0f31d67b0c30eae49cfd46e8224ecf95b347e83cc748dc9d5e49cfd5292741d2b0fea566c8c3f4fa3f54a15b1506fa086fa492757bf6264bc67c0c95c9e3b196aa848e83da2b2529e4e232d514a232d54ac9d8611d46e833715b2766843ab424e9d61b5444d1d2b66e9384dd8693c849bbdebea512714ac39586aa83172832712224ed5a0cdd5acd3f8fd089c451d48ab43f682d510942dfa12afd6a83de4b2b48e3a4252596a9485917496224ac3c94296ab63a1fa3fc8daa354950fe1d56e1fa95889aaada0b367eab)))
(br 103
(br 90
(k 9 15 0x4b442d9288883c2d2744df20ce2dc9e0a7d12f24f0b6492b41d0b0fa4ac9df252e2220e27e567d82b342f61227d0b5285ebdd860f99390785a8c45a56f766cdc0b69f9387b9ecf9899191925ec9e126194717681c1c92a5af724a325119692b8287caec5ba5c9d9a2168e8f77cc4c4fd2740e165da1c2a63a49e16a5206c328e40e0e7b915176a59ec16e972b93b368a4253f0b62f45eced0b51c9c4657a4584f8a98ea94cd95bde6e8f28e215ee30e6e1f256a5b1312b96b0c7b87ca252b3396d43b351d5495715b378593d12d97d24f90f996a0b1f17a4f4ad8ea7e47451b35f33724a16e960fa669ec66be65a09566cb6222be8f8e8cd12aaf1f25653e810cd2da3e0b2b93856abca522711109579862054abd12f4ae2693c16331b12b05d93c653d12b54b362246440d27294da2ecf66a4fc95d742ecaf93cf44ad3e5661622d52cd8288c88b549d44250a29d2b92a9481976464a97b9763ab914b22ca5a4721579768195751d3722a246bb90a07073f89fc4d2f48d379a86692f56a1c25eafa5c1c8dcde162950922a0c243d1d07a5abc4bd3789a1244d2f28b059593d90c6c8390ebb13b83883ced0f038c92b2329ea56670614993227a408fab929691b353e1029f21d4abb27a448cd21d5a246499f48aa960e7f15a187a5a1349474fa5288966a8c1ed9a4c9050fa79335261bc56a0b4b43abe4ed5)
(k 8 13 0x146ad08b478c33dd72a508ea2684a0693a8d1e2bd72bd21242495a0f4b5790981b54668b9538cd618cd18630d4a22d9a8f27ed51864fca7578f745ae5061465d8bb93a3c8e93f6694e4dd871b1192369fa6c6189557c9d7ad513f459763345392ad557ae4df0514d12795c159a1f32529452b3495a3a49d4e6193f24f2b30d9b058d89f177192067b97645c74cd1161755d22cc34a82ea7e49e572566c1572474a315aaf13629e4607d89abe33151379298644d4f1b20e5ca3a61c0c5191d23a574fb0548d5f27095c9d234de4a49d3761b35aaa11fa4257a15f49d0b4ac947b9095192545cdd9a424cd24a5389bcfe12a319abb2121a50b528bb4ad0966c9c2f452b3612f74785e94aa717a2f55e5289bc843dcfc93cad9b2517a2f5fa48d3766c2636c9))
(br 91
(k 8 15 0x25d8629c7b92b93b0e0a9d2267b92792a2aad095c9e0aa51463f52d21445c5447e3a8c91f213198aae52e49c5c92752c8493a37131414289b2e64a1fd194b54af755825e2651a6d922831326e55c7445ae51b12ef712e1f26f2ad4a4884b9466f5cc9e0abd08497b554e91d1175ec5572283452748498645a3d159688e8ad4ae8b17424b2a2219c939fc8b5e91b8ec944562e476125951d92c8c14b0917b257bcb45e89d122bd22891116a93a8812450a08f2071f11ef740a14819ee459d41d52247d3f42af5721a445a0693a92753e55b4155885a24b91f4a34948b141379571b0fe2d8338be358b72b4b906584893785b20c298fe6f2ae4a12b3f92e9d61c9c95a364593f20c95aae4a46d86f78294124b0b24a4ae8aa927e8fc6c26d0a1167554884a5c8b56aac458ab05b958ad55a5e4e8d9057ba3d92cd)
(br 97
(k 9 14 0x334818cd17a669aa7f1aa669424abf682ab2060c6970b6559fe968d91b95ad4a5a071906ab2440e3e24a6aa0a9d2964eab3f9271aa4a8958faad2ea711d13acd3550585937354b532447d369781c1c1c4c9668872543d90738b356a217271924f5155a8cd5864f4b479192169712eb541495a0e82b345ad2c4ad2e12abd8c90b2c34b5a90b2961be8b2b82c9d3a227393248c82bd2e56b52c71f41c25e564161628414ea1254df0532447ad697276a8b519ac920af907ba5cac64c5c938ee4652b20b2737c7e36af02a49b3f9114fcdd6a284c915e17b1926d3eb52485ea5c2bd4a66a84c90953f95e4f92e49c4fc669622c970d6459fc9f9b88946493cf636b5408af05b4f87b578a5c9cfe52d070507b57a840bda5c9cb60f7350f7275788bc953526f030ba2257a3dc9cfeb513d9aa327e91647d36974e8fd2f44453e1369f8ead48fa5f055c8cd08ec966ebd2364f6269bad44b6261125d9ba9416b358b89a97a38d2e4e274a0ad4496b288a6abd136cd9ba7c334fd438cd3f4b60fd2dd6d2e26f6b11d9b93582d8c5e96a5299b5b3fc7d56f7)
(k 8 13 0x9937a94cd0bd4b8cd64a3c508cd64c6c4159ab909956895506320974855d5c9f43ea649582891cf443a9592d524617b1b2e4d5378a512ab9508cd3559223cb9056c9e82d54b8b523c5a92782c6c4151952ae493820b2737a248ec656a2648948d92254b94bb554f1f1722e44aabccd6a88e95e4fa94bd10e0bd40a469557b5632172a51725290e49d139e87d294878cb5448e4e1ab278ca7d6a2940df133e87f113449bd4ad5047a259a6aabd93170474fa66ad52e096a4f055ea5c264934d90e66ad44257a4256a1f23dad59ac9479253348ea0ab5082a8433ad53ea55c92515e27e3a9913ea584f64e4da7e46b51093f91e5799ac923a3249b4662a2471790818d5f41938c92762b4bd97c648e97a2f59b2384a5dab07)))))
(br 83
(br 99
(br 130
(k 8 14 0x1192322a636c32331d0c16789f55a372725e4d64634c3d91d60a2a4754b4b1feab998cf2945e94ac115e295824e9ec4e92252aae4e474bd294698c3548508d69d0f6359f64ef98dd3c998d38aa468e9277c84e8aaa7493a94d62754249c4fae4af0be50916ff3ed2e43072322f66a25e9bb3c97a6ef98d87d15e4bcc39a85794a3ece5417caf41fd569d93c4c4a8c32e5135e88b30cb94e8bd5351d49c7f528c3186d3093b0cf252c94529a68b3e8d311b618d32a63a33c6493aa593c9457e3269a2d1e3fcc314d4a8c310a554e8ff44d7a22abd4754522b4d23a4949519e7da691d4b1923a5e91d14abd608c11c53b2717a1ed3aa90da33cfa49d3ad3b3852bfc0bb4d6194a6d22654a4e7d0609764e49d4b1d1562a52761a75432b)
(br 106
(k 8 13 0x1134ac679862b49d5788b2b49d7fd2c3fcf633cff459435d8619ff4b1867faec3e91e3f52a294d72b8ca5c3f51623a9123a2268b7ea948e93a49e568db0e6e27461bf418cfd619fe102fd899f41ae9a255137ea94a584d5834b35861d2d471d8ca844dd861fa95938c32271911b49e265fa789112ac34f82b54b370a59bbdc3f66e93935a7c4cfeab12b496128a86b0bb213dc8a9ee2b643433f8f744c4ba747b95e4ae1289ab66a0fa4eb0c2ee5e5185dd352b0925e95bfc8ac4e322544a87f55946ad0fe31946254f655a764e30c6b18657a8c4ae12f715e4d5824d54a4be2b137eb24276364a883a56f78e8ab24f1b4ae122555e304cf22e9387f9baac678a3a7c6c23cfd4acad86d3)
(k 9 13 0xf909f15f4169a643fa943d8a3578f952b241fef734d3e2ec909eed34c87b8f250e267f262d35588b2ec2e9431757649e6ea124e50e42899ee48490c9e6eab24a45d4f81937276662865e8992b52ca590aab7bc654b1d156508509763a04092f2f358ff25cab4ad363217434a5592295192828caac4cb4c4a86b12aab1ec8b7f95e12a7b22d4ac956c5435a5624e8e9ff4b5193511715898a3153150ff0ca56cbd163d977352264ae124ad1328e3a2948b4262b194b834bfc4ab0c428da8ea9434898cd586710d61ae267b9fd56256992b4951ee89abc938f73d88b1ecbb2266b97a9412a7b4be132512a4bc4a916697f8a35786b0f634a554b1564af434d376795627c6992ac312aab888951869d4087d2ac8d8953de56d310930c8aa47414aa853219e8a91713045cbca35c90919f138ca5c2749561aad7a19e8b2ec49e9689884d354997c6450c8ecdcfeab2921024acbe9a0ba7bc745da7e464d49f1564d549204d6524bb1d9ba854a067cd55a3ec24458f74bd138d9133de56af24a1834f3de6ac326e516561ae6a3dcf644cf761892af5490f244cd73597a9592fd)))
(br 105
(k 9 13 0x6793e20ebb33d322bd922829915e5ca344a91f4d95ec98a8cf1571f23e4c99e6d22c4859ea911f60a7e3aad09f889416487d20e8bc243590e90ae51a28aaf7c88f91f8aa0e2bc90ae59e8d23e2571747e2a2ed2b83a044dbe63ab51ee30e3e18264972f795a0632460993091831d0818e91ab912b4f62a3053a454c14ab0e2efd2563e40fa9d4f8f957864c54f94788f23ab967cae4e3e48e9732b7b89d2e493be433c61a74b93e84ab0cb947cae0e14d95b0c2e6768d8cf46c46ae45ba3e56a9136275869f8fc1430c9b8f84dc7dee18660c9c23e9b60bdc4258247c9e83798c8f4ec9cfd61a56560c33053ef71864f91622c61a5656cf1865d89b16a5cb3d170715e18d865353b5d8bb13a5db0d3f1f9092b24e1053eb0e36cf3dc7b8af30cbb9093d2ee4f077c82bd02b916a1f5825c90930cfe10ec130d3e578f78f98c4ac2968150c558629e57a3e815c88b1f48ea851f60bf45787c9bc1bcd68707f61a1257a569e2c7218faee2ed5)
(br 103
(k 9 16 0x22c898fd609160d71944e12bd11617aff3588e9aa8b2e4c3a18bd89c843062620b797f8d5455056184d4d58caf6132b2461febda589b0c92d55244d095ed2cc652d230bd849fb3745a8c7e828e4664a0a9b4ec9787d91a2cb387d45a134b5e9f227719414355172323a568474d546a2e0e89d2e420fb052e42f49582b542f47d8288d3c88cb552b4b95abc35582578ad2d4af549f22d4c92bc236325a992a35e83c98257882d44af5487d1cc60a12972bd7b4b319051e448c5ecde761e45eb0509a5ad53e2f44a8ff3557ac10ba35c243c86ac652a1f4ff17ab90934ab560aaf95c9c254a39188b4de0a27c8b5a898a2d921aa82c7c5182e51ad52f51d45cde423244f8de23a7322e6f057c8d52f42f4b917a9330ebf050bd8c992234bd0f67d12aa182abc8299229b054766e8b95c6c11ab99a854ae63a2f4b53f43588d2f4fd45ae6461728d16b1104b9ac8ba294d8da94424c38d9215caf45a8795cc76320fd8da959303)
(br 93
(k 9 16 0x14a5e88ea94f95a99282a461dd0314abd55848dab2120a25d2abd0bd64a0af957c9c2971546484a2b234f8454fa8d2468ac64c91158c85a9568b12a9f91cd42362b135e94b90bfc22aa6a360a6484551a6a88d7ec8c4ac648ea2ab5133a691546c153e4651d12f8cbf448d4689c542373b8ac1446a3215f232d4ab38993355e8b524abd077afb5413ea532449dfebd8a915535ab1915ea6846a9aff354972ad2a15f153057a2e4a69826f24e99aad3f05908b541449e4a8aa3a82aac24e9f82c6c43956456461b44d94a57a359217a9b2344fa86a8a832782b55f246cab0b95a8bd64d049aa3b1905293f1d5cc8e071f12325cc9415fe48c4da12b50af424c642516976a83fd1b05324828c94152f6a8bd232d517b05318bd1724cdff0520ad545a5c27ca5a66ff828c927a4fad44aaa22e5094f9094c5168d6ac8e4224227b2748646d57c88f2e413631a963b2381c1c22c7fa555a12ac35e88acd5aa1f4ff2e47c956870b90d52f613438a85ca360e1fe5e9074f97444c6bb389fa1b554b4b5a9152f4b5112d51aa4aaac7e87d6aa5c3fe7a14d4abfd1a2956a1fe6b1fe9544d7a14a6b14b137e8909439e88b899744c8c344d1a6b27a20f0946a55ab5f27a4687d2356a3fd354957a30d1325ea57e88925c57a13072268b1fe9394d84a55ab4b6488d2d43252e60bf44b956297357faf449e4a25f4d7e90747d435351327a97a2683a9a6b8ea94898a6a95072d446b2696294c1378c155899c7c2bd2b434bb56323fc5cc9449c56cd4d611aff8fa8715142a1a1211f43a35725bd1f2e626fd0b3bfd4f4a884a56862373149c83a9f0910747d674684ad353d64bfcd615f271093591735192fd89b564717)
(k 9 15 0x7c8a124e7ba0645aae3aa5050a7d4afd1f224216516a513a46d279bbe63ab50529749d4853e29493a75f30522a08d7fc5516045ab62aff54a06455057cb24325fe3f8ff8d852ad4294fe274e6ab938b946cff1feb532452aad151fe2d452aae4e47e366b90829636ab22a8b8991f3fc3fc9b91826dff238aa3422b1f4d9fec90fa4d91d7fad546137233240ff4dc8e3ab5232a096a48cf99294d29a8ec654aab7b85c88ea2dff3314a5c891d252b7fc6c4fa36958b92567ca95572711d5283194b237f8959bd72172529ff2b17252d3d56f782af449e364ac339471b6a88992a47deebd07f8d87f8b9132d71f7bb543f8f749df224e81cd44ec949524a9abdd7a24e7f25c3f92e3e5354fbddab375584092a25d1546bf44b956a58ab7e8a68ab8bbf52a47490c6c9abdd3e3f483a3e53d1f7bc7606a52964b84e9cd3e28c30656af2968ba56974ab543dd3a578a5c5546304af4187ba755644c6aa6e7fd2c8a915354ba59d2b2b4baf6323e446cfe4ba544555253d2f47e06fd12e45497a5a3624ea322e7f0ab8b927959cc31a2e4852742656974a88f95f3346c8ba36f7057cacab9e82be56634ec9df2d5648ff4542ae4e2949b182ab7ba7c8d97241d3a50c8dc7c6a93b0715727296535421ccafb3bfd2a3dcab52c1ce3f1b4fc8447c9b92f33060cccde4bbdd363dc8a982ffa59330b3a2583272ce8fbdd5623f218daf426d07998a1a6f2147455c7dee2ae4e09da0c7c49d3f378dbe41aaa2c7cff998950738389f47c8fa5c7f7ca748e8f96a89f4e92a3e57ac19383e64e9d5145e88ca4e6f4ab54ff57847943270a925542ff282a2837aa69b1f8dcae0ac3)))))
(br 92
(br 99
(k 9 14 0x4ad1319e22d6e28d135e90952c75152564bccf89bf430d09528b722e23e6628e12a58e91314a8f7e88ac1c28e3a146a5256128f13a4d6123fc8f45c4d7a27d1509561bf427cb756c745791624e84a3c93bf6ce518ff9089bc7445cd445c5626bd41c649ba2661a3a16e2de6e4bd133de331d23a6192b4651e0df1d23e26fd52a840f747c744ad3711ef78eadd5a11e61cadfa1accf1199a8c392a3a8f13f1866f33caf4a9ee12ecf35833ecf195048ebdd1f2b146116f710b47a54a3928a5ab6a38ac1d7ad31278da1614a778ea3233c8c9ac8b418971165496ea519e4b94a7d12e4e893a4cb725d4a1eccf57d9c49ccd42c52c752661a842f55227d3a1bc61a745496e9f3589f34c4b9864faa44755e4fd3eb73e8a92dd42831454550b49caa0de4baf4cf295524744eb0d6e0b685af49d69a3e5625c5790617b15a08b78ea167d04bd418aaf6325ba168b17a4eb0e2649d254cc69a2cbb42c4597685a3c49d7685a8466a9a24c4fa0c5ba2d3a42c1ed2e41aa49c8839f86f20e8ab727e6795ed33e90b15f45adc494dea917a30d3ad347893a730b50cac275862049bd64a6ccc27c85cbe8a4ce9ac33e885d344fe175950c860f05)
(br 103
(br 129
(k 7 12 0x10711d2860e8b0fa16f2b848b741d16830f78e91684841d4ad5475356183dd171d10745b554230d094b87d2427ba0f0920e8b41c6423af70c69712f1f419154752b10e7bc651e464a928a20e7ad5121469531d83ad43396e4252e0c350b54ee1e442daa951aa8ebdd1e25c6aa563e2f42867aa5c744991e50b560ed3)
(k 9 13 0x234a134c3de4a22d9a47c9ba3e3ab523e53d253b866c954f14fb8c751e33537051865091a6984bc4c698d393a3d6a2360a4bc5ac7c4252f37047ad505399058fc9d3f3519a22daa2bc6a8d566a2c2a63a2129b6abde463dc970978a854bde3aa515e4252ed58c91b49c9711a4464ecd1aa49c479068d8ebdc25e2225d1a9511d4b9eea95a847aa412ac19392761a5c20cfa5a95210b419f52aaf0835a8af11a8326d2a0df2526d52f70508b73eabeae26e7e08d3baa4b78d85b9527d119a2a34cd1531d7ba2e0a2d41ac8f46c1416a2be4e2be9e8d12ec38288b15f2530daa9569cac27c5d9748fa356a3052527ab552815a8d06b45a96132334c4b9074592b2b41754b074fad63a19a46a2c4d89b29a5355540a3613232122ec9761895a6e6b285171912e9b8a18393747c91c1d3eb515e0da9b6189b0ab9ad36475432b1430745b4daa0bb34c974ab0c9b8ff9584fa0d075a845a0c34e9b0761a342953e5a82f8ee30ecf2b41c429524d96f3745c7420d3e20e9f5a84b96f2b0d54d96f3715950c1d16cd82c843553622666a0c6b2629b8484dc2441c9b6694f4a85ba6cd68b4682bd16953dc1169557a0c3ddfe22cf76189a9ae12978c84fd06af1ee26c93a0d5f250f74bb0c52d3f4189fa0cfa27e7bcac9f9437ba6cd63dd1b47a2e0a25683a4c8f06b3de569724a30cd611647c95ee47d0727e2174f95a3e0aa90959aa85c952aaf1379093f22cc34a88b11f2b4fe0a2568f7ba6da6bd))
(br 91
(k 9 15 0x3dd21458f754ab434dee40c618d34551b1788bf48e881bf481c749ea3a90a7e460c37e8a33de3b1723b0348632a512b45e2a1071acd28b8e8a927c9b22a8b468549169711622c4baa63b2311523e47c0d0225d534155b342251a19442d068925d9a23a8b8388b186972ba1cc8b25d868d0e60e6c3938c1ae92e9d11a2d83eabd0641d1622d2ecd19a1868d08b41b35121ac9d13f42d413eb352e52aa65647483c2d2523e535fec30af8393f3052b41dfe8b0a6b0cba564fa4cc7ba4ec34693a11fa6ccd2566a7e430510a5553127dfa22c45899a12ff47d36852963a44c4dc7e2a22b3d44c44cd6f715e1ef1341d1655536cd4691b22d153dc4595e5551f41c84a951551a0c23d554288bc754a1aca38aa5e32495651337f89b7b89fd563f1d05f47d9a8d2ca484a33348baa8cd14a2fa8e4b3722644ca3266f78e847bde4a8ac648994623dee13647a15556690311ef719a7bcfe4a44d1f8ad055611f2b11f35c8442e7e55491c948cc563e42e0ea324a4752547a0ef76989b9ff330832ad5e1f51f1ac8f69c9c8fc6c2831f4d91f3583792e2dc751ef722a1ff2b26d1f41e6641e4b2122a3de3a10b1d08b4f8858ea167da784fcf42ac6f448973e84dd553d0ab8fd650b1d99895c9d3711e3ec1c3e937379571fa091d1069f92cfe0abd)
(br 105
(k 8 13 0x90a2ed509b6abfc41450b56561369faf40bda0a2f31102a19fb560e3f5050fa2825f37a06156952062ed50d5415ee06b26daaf799a2ebd22a6a92b8289b7bb0e3e1218fc148f94d83850c1d162ee2ed51865563a27e9b6a88b8386330d178faf5fe9708d4fe0a49c30e3e974553f5e92b23b0304bc7606d50d523a9795882c7c9286f8fc767ebd7b8829ab2b12a2049527b47475ab03051a0b254d9162541bd3b0595a06bd83a3c10b47cac46c7d2a21ca3117959230de9715690c5e3e5143993d93a132b0bba2a7b1783a55aa47c23d179592b1dd3f18c7d15a6a9bd178f90926d0b83a5424f3f48c8bc563e27e7b22f0b83a8d7aaf)
(k 9 13 0x11a66c153e485ab1f20a11eb508cb55052d63e9f9a90544e42ff19a254cd4f9195292312157c65aa25c5a8d53f4cd918fd07fc86a2d58ca7cd60ab6aabe2633442d0246ad44bc648cb551f17066c4481a431d5a8a6a344696b218288aa4647523508518bb1d5a88d24b2182a7c45e3a5654d2d60a97528af23ca5a7d232d41024392b098ca5c4a9364f8af28a9f415234684da7d6a26c516131941417d02b54bc841418f91f194bc0dab0712a8a9aa26abd11ad59b91d3051511f3d1163392f2b5a8d512a5a9aa97222c10bb8f8b54792e22d06a58c893a06d523a1771708d26d1f03a0ad425e661334bb55762f45d9454f54d4bb56424551d0d5475764da7c5e92a8f81c644b89f142979388fd148fd34a69bc2f63f5908ed5d275293317727aca7e43058382edab1711651af428ca520e60ad63a2d5198a84597651ad49388d5dc65aa13741d17332ed1b12b52a0e5751d60c9e0a9f2565362e9085d28c60c856a2948d45c23633218a84266a22e2b195e91f12a5dc5ca5cac26e6e4ac95c7e33216a91313f1f05493aa122e672b14d83a560ee4da574d8fc860a977f84f92ed509b6ac751914a4b9821374d8f88b83852a7e87050468a2bf632ab8fc5c6aa3a8391d11d50a3ed54dc0deec3)))))
(br 99
(br 71
(k 8 12 0x97c74a509926abd2965f0911d3e56e52b345e93222d6e52c4c5b9f22bc874c885c4ccd528f910e9922666a949aa1693b566ea10b733e2244c4549584a5d7a44c308d21cd2f096a8a344d1742489a2c89a854b1914b4b6160d29528e4e21ca312f458f6858f795d155e1f26aa0c7e92f8aa2e261fa9a8a38a9a44adfa4be4a4be2a3dd2b9a9ec3f52d4ba6f0b1133191549cfe4de16d5848a922a6a9f295a0c6a9f28b24e282fd22a92aa65645525839ed9ac917a42daa41d27354cf20ea31163dbde3a13749eb25e9aa49d927328c8192b39bde122163dc1d5ed3)
(k 9 15 0x7f8cf3259a970ff29e7f99aa550852abcff22285b35928b16e2dc6f33e122555ed3093cfd4f2427b9fd4a24214b197bc75fe53c4b909529fca08a52de3aff66aac5e84c96ef78e99e1ef4f1414c97a649fc3993593a7c16f1d4d4d57bb3e1227ccf324d525464bdd5e4d4908b7465ef1d2428cb55fe0feab2dc3fd571119ed516e4fc34d3cfe1ed5e7f8b767b259a3e4518ab7bc74348cf2f53e3dc938e66f0f728ce69f256cf8e94f33c876ac245052b4f84964e7eb3c7eaacb78e9f2515256487f6ab366e8307d12196a65761338ca94cd4587b6486aa447b87faf5467d698a3097528794caec4c90b4654a8b5082565abd23a50c5dc265aa5091aee12d525a9292d4959a57946c912b8e87928e4a6a83da172547422d2ad598b4c07f3dd0b45a963a6a852a2cbb92a84ee2dccf19f093fcaf192cd1fe668991fe57c26863dca3334fa7b1ee8491957899232bd242d57f99a8b419112dc7faf45ba12a52122f4d57f8a2a9b0952c646796e7c9aa4754d1218ecdc0fd172d52a845b892a4496a3aff5e899bfdaad304b9ce124b452d2e464d351c55fe2132d4959ac935c1c1ac8a9f57a6a84caec8b0ffa0884b3e47311fa15d91bf63a8a86796f1d5065a7d16e4549ac257a5290917b41969ad2e212770a0a14de6b2625952d28345354fa4241be7e7fd04d68319a2943196ecda18fd4b4fa4b497bf4859fa42e5acd454d68b6488ea6a22e5b3f3fc9a91d4d66ea082fa665a7f1659ba5a16e3fa26825045bc75ff3129e3f4f78b87f849ad561331d10964933351324bd4164923505f3150de455354752d3f91d4d52d5d88ba9f1d3e44d5fa96c2d16a5242ae90b668559174b2bb21157279a88306b9aa328b8ab554313))
(br 103
(k 9 13 0x1926ac0c27ebb469a68884dd14fd64aa46a992f90a58c8f7699924fcbb2965a3fc8dc64d38a919127519eed36aaf426e7fa5e5a0d54baf4254a157a6c475fe6aaee462a483a541aa9abfcd623ad57b8af4aaf5a625444e8a2bc9b8aaa42966e26e367faf592990d5578819f31b355422651d354479aabd09fa433741cf75ea6c4aabda617aa312b2f4a93e63669a6c1cca34a93727e8f13647c6d52cd2bd93250c9354ee8393714269c6c8f3553e13695bfd371a68cb5414725137359b8a37f851b4dab310d39284f9ce6a34c5bb263612e69c7426d1b357f89aa345192f1925628c979bb4daa6b226958a31aa44a5c2952e918c9370d2a309f9b89acdc4bb5656f7698699134b9ee519a5928f5ec244751e335aa10f132bccd115356264b59a637c8ff1f2af14342d92cd4a821e36444f932496a1d1f1326a8ebfc25c93889377c88d9ad921ec96be492a5ac947b35524d51141d3746c8484dd5311152f966a3c2567d26a8f84907579270ff371072366b553eb5)
(k 9 14 0x9b1562acb56ac4c246d589c5c8d91b5297a12b1948daa55c7c2f45ea5d17898972a4bd233178fbfc478a50978ec849516aa9045cb5194baf5fe23c5791d2320622e662f6128b90945cf927b032124d95e7fc86469707fa5c8f45ad5ab072420ff83a27171fe23a48d1aff83c85161234696b1354889c6c89aadf224a8abe4899ee7fa2a7ca2c455fe7b8579171589aa59206b34a7c3aaa445aac478614f91f2366b54ad4819172d53e22d2b45c1ff3f4bad5531107fa1647a2d56a526e29447a2d5647422c9ba7cf244cb56af913f8591b1ddf242c47a2af9459073e420e8a23c9fd156a3fe2a9754b259a1164bcdc45e12ab2569bc6c55a363f8c9458ab5d896ccd1710b094bbfc2ad4a595157f8324e72546c84aac25d4a2352d8ea2aff35c843249796847a2e6e1772d11a64c55fe25a9faec52a2d5632445aae37132461364ae322965aff4b8ff23d92097529371f11d45a5a8f55bdd7ab708f5e8559aa494d51ab1d47af5ee17af75b8508fb2b0d69b91eb70fe4ad3e40c25e56bd47bdc12a733f83fa5daa1ab031aabd47c1e121925eb545ea3c40ca98e9aa3553e27d8226e7f1aa7d1ab1f1aa25c9f9b895a5d0784a3d7af74d91747d0708f1274563ed55ea8c354bd8385aa64bd06345d76d58fa555e23e9f121838993252a48447b24b75493f1520e41e4220e7badd525ac8f2ac9b1ef1f4fc7441e4225c8baed2a26d3ed51ee06b11ef745c7425cd6474994251f3504251e9735936d59b8a32548e93311b3f45e2a22e976a9ae0e13e8ba8c9aa5af722a9a89b2edab218faf5fed3))))))
(br 131
(br 92
(br 130
(br 144
(br 89
(k 7 10 0x4baecb693a8e97a8b1bc5796e2be3a93a9c4f8cd474a5a8a5869b2767ad46397616e8b26cbbb1833e967b2970b14e1754219d6a66aee4f2508326dee0de951069d6389b0418ef3f2e84337c2d2e07521c691be7f0b0699fa5ef726e37b3d16c3)
(k 9 15 0x49454b0c67976b50cf5a84bc9d86116ff17654b0eda8d18642e4a9d19e63941136458534ba5f4961c744596e1ec8b6389b5db344590f1234751a8b5384ad5e9504ea3a793da7ca696d8e99a8b5a8cd29c05946db4658e84fdb59a8b5b8cd11a8b1aa15e4fd150f46a9c1a5165399e2351d3353eb55d8f710b4f9cc5a90f4690642cf723a2c27d0f46aec1dd165d8952f4be2f4951dc5f1768b97a1e14b0b11abb4fa5d874316a5386f12795a168357866abd362bc51c2c5ea6d6e1aaaf2669713a29d1aa906fa0a4abd698a91464b9a69512e1cc974f9528d04b9070b4f88326d2a9d1a65189b1ed2ebd618b534c1dd8653a34cd5dc7c5790b6397613eb50552a67e95618bb17645bfd1a0539ec9b54916cf21645b1c31c8b12e95acb0d3a3548d046a2d4e61a14b58e8af26692a2c4faec92b1d9aa10a5a0d5e3982f55e831cca089fa7d06a3858ff266cd45893a7cb724e5ba4c2351949849c9e4a4652799925539ec17cff5396e8ca2c458af27c8e0be9f4b8a31429337c2d8e13a2a67e97050a9cb76388d2a4b74bcac31ca33781cd3ef74182e9cc9786f294b72867e5320c2356d9f98e5e92d2f0b034a7cff999437b8970b79fa0e168b618b729c318d5378d54996eaf14e17cb74b92c4bc61c7c5297a5f4b91f5b98e1cc8357c2c126bd5793f1dd2e495331275b27f0b639ec21cbe23aa797a1e4cdfe8b69866a84918af27c8f1909f2387727c4f94d2f0b14e19c8b4f8a727d42a905d8e8c3a299a3fcaf2f225e66a0a7ca622d4e8d08b4b95e53b4d767d))
(br 149
(k 8 13 0x2a44daf66697133669524944dccd7aaf2824959a25d66548971bd7af71457b8579114fb34ff99a2c2f93626d9a535fe12ab516a6f52c204955a94b92c9c458de11fa4d14ff4a507335788ea4eb524f257bb3c2dc6f858971bd162dc5b93e17b5967a0c6f3fc5b89527cbdac9fe979984f5822a4954ea7c2f6c29793b0c1bc831ed5224a45bdc9299a11e29a2edb335b87322c47ccc99a5c3062a0fb6d999be16274bd30c468fa049a54df0b4e97b4107b1bd3b2593b1c4f64e14e2c62b452831d24a9ec9cfa4e51d10b93d8493c44a290b2174193a3b694794130c61a82bd09bb6aa63ed3)
(k 9 14 0x26c99a8c11b334da16af07118c6f4dbdc87a6611a4f9ff330a70f3e90b47a2c2a49b1070b5789b7b8999333c85ba1733419f4379ee8f45b3c25c3e91e8b99867a2e1e1366f7bb0c3d9362bc2c59e8b25f0b3e88aa6e3e136459c499c2d1ed30bd699764ce1612a8d3351642c34e468e90b34e4ab121e999338ad044cec6698d338915276f716e334e33345887a35764ce17673e84699a7b14a3356e69a2c43d3346aec8a85399c2d1e42d1943d154748aa3a8d33542c723e58d1d3365217630d1d45aa445adc4a6f62f4cdb1a6e1e5148edac5e99a2de3b4b17a2d59a9b0fa5ea3b0b7bacc5d91f6185d9ef1d47e824743ea3e47e3ad309f21d6abb0fa16e8fa44a1469412863ac3a487d274cd1766196f410c334e9b11928519330613ed05070b11f99a4a9b0a61ee85ce5418ea4a8b10b93a4a26c8ea4a99a2c8e88ba0c2d1e0de9b8fb4c8590ba1a3e42d3e34c8b22a8fa6d0b47b0d7a28242e9333176c313a6690b8ea2c335165dc94948999153d9c42f8c337c2e92217292165dc9ec21a68b2ee4a7d099a2d6e699154761645430e165dc9ec2137a0c743889734c8d85ca6da22c7b0f6d32ee4a8f0bb938cd22b1d23b0ba4854aee4aa16390b0651bd6e2dd0b94a2c54a1609728d7b0b5b88e97b0b2dd162dd0b37d04439274fad423e2de3af74d8f745845a0c49d1d2ea5c6f85b0c505115484594d6e08ebb93c95673f)))
(br 138
(br 105
(k 9 15 0x2228b2860654b3c4856e22c794689707fcc52e4c54e8b1464c52e53cff45b1d62ad2624ad4ba489597685a5c97a56a5a9c874089b17cb733c4c696a709b4b8509376353ac446a1e0624c7b262235193e87d50a2c46692a363845e228d28d5251d4b15953a2e8108d4652e20c8d5b88d43aa44766221c8c88753cbc4bd4f0f2968cbfcfa29aff5651d50a2c2c4fa8e94d8c89722ca74688b50b1e42a515e17ca14b94e10e58a5c43a9c0a64dcbd5f3fd2e2949b2859e1f450ac487a1d4f21458a124c978c35063e9723e0613645926ad2344c4a146a1d52d513128541468c725d621f4ad08f56ca410ea13e91f23d5b590c79096222e978f91e25cc723d434d52a5429aaca555e0faaf17d264b87d0fa9312e5799e8385851b1c27e7d49abc973d897abe5f3fc42d2a51b1cb733c3c946254a36392f3fd2e2c59e7d45899a43312831f2429fa56af24295b3d361ed3f4ac3d916ad0a0c2d029511685a8d1ebd)
(k 9 14 0x6a93d8e91a9f11a9704fc85034d84bcfc8ea2d524fc5dc5d0346b0c45d2e45ca95041fe8b4bc85aa15246d04b09528bc441e64e7fc853e15f2b11a54a3b03059abc7fa2daa8ec844fa1654c459f4b14d4a54a0f2589f5aa0a312eb1a6a958e0de45abcc7067ccd166394d2270b27685a9ab121659d055e83282639868f92759a5d7a11631c45b0cfa25d66bd0bd2cecad52861872f7f85792ebb93d34468238ff27cb34baedaa25c45adcc716e59abd7b419088d2b42c676bd12e6199e9db545d8b74684baedaa12eb35ed04045ac6768367ca607190b733d16504459765a99b295985b91b1d17a46a545789da271945ac4cd63844d16a917a9b0b54d88754aec2f5362f516b70b13356e25499b3552254cd46b1e7e0da5eadc5aacc29cf2639867b0b5464a92628d678bd4742df418ecf4872c44f5255ed656e8b23a6a9293563221d5214e712228746aec2954e5a96317b59618ad2f45ed64cd5ba6e062d4adb1cc316a8c8b333d5231c67b0d1a4c4b32821948db5d0d6e8b24a3054e50d1622d9e2847929298a86b6a34b508c99d2ebd61a6ca08d58c8cd5087126cf24753f5a84fad4c32263c95ea746aee430f))
(k 9 14 0x22f4513317717a2a350f1179188d9e8a927d034f59eb5176699455e9191370f13f23d7ad345867c0c81a425ea154e34d0f233456188b21e8c887b1d1a69a9c95a428c881a6cbb5ae1ec3528f744c958389369f30c1b632cf34e0613ebb15e67838aed3f4334c4f8a54dace433d5ac74116cf17ab38192115a4857a8b2069b116618cd5d92130d36206bd26d6e79878638f718e5399eb1819521f48b90ab422d6e4859e0fb4b49d5e3dd1ebd69823d52d313d81a2e52d0f90a7c26d668188121693a551e5047bcdc5dc3d3ec324e15269d2c8c95269d16060a9a5ace42cf5ac948796a524c748418e7987942116c769ac48796e15b0369ca42c5a633c5d9369f30cd35ac444d841a3c58acd03087d1d2f59c863231cb728c3dabc9b26288a3da6bd928419d431d0631d2eb12064668a8d11a31d6211b0347b4c22e59a5ccf2dd0a2864acd11a8794115a429031e64ab18c89325ca3081a6dee8f69af4a482358e22d9e284a2a3577499195109b2de433d11a116a75bd261e2765db1c4598e5d946b345c509661673b6789747c0e3222c24cde67cac8198ea112f52e0695a3da6a517619f21458a71868f11934d16cf8189b14a47b3c9083e8732ec84e2bb4f88129488a466199e7114a9b59ad63a25c4852e81a6c4ba07191170f0cd4590349d6a87893acc45967210b39dc0e32cf29a81823d364240c5793e53c84254cd90d3646535032864dc844facc90891c5d034868a2c52f8ec652e079a68574c51b218787112338a7c14e4b93f2338acc47a0633566810a738846a9d020e27d4f87159c856abb05dd345366209e87a9cfa8b9085152e23aa6a954e8b15ebb8b8cf24a3dd2f8ea3e0626c1372f3fe62970faaf116495368f5eb4dab09)))
(br 86
(br 138
(k 9 14 0x2de3b2122e2be43110a95bd042c4cf81857aee4207b5052258c0d7b190b15396e264b1182a54a8af33cb7549314451ed308bcb5194b82c692b311f034861e2ec26e1ecd21e6690f90a2c25d9287acc90a2643d9aa95b8cd4ac57aa45195eb319a39c0c58cb45d95e81c64548bb819670f6789b1034854a2c5214da2c9587329c95b3c8f5284ad93314d8aac855e9519e14139c855ea969ca432552242b54584db257a324a5c859e14e50517212844fc8b90a2eb51168b890c657a975d858adc0d68d608a5a66835bc842d5268ba5498a2e192af33c35ade42a922ea493fad88f0b74c8fa6b5d899cfd362927d2669b45af5a6ff20629e424856a40c11a8b53c861e119818ff43c7fc66428b05a9749338acc8ca9253af52e085acd5f21057a856695cb448576083a2c855e81c642ee430f679090a740c7f94f215da2c25e4219f214d92157aa4588464fabb22dfe19f210fe4bac53609293c5d3ec855ebd69b541cd1e5196614a5b93e7d35846d7d0b45889c2c45acca3378589aa6b11346a2c6d2a5060719fc245987fac4d538889cfe173116f898335aa717fd252e4fc9fa42cd2bd1111aa507b9f8973e94ebb0954696e8b878bd041cee12b113b5e9aa5894190bfc5096259a161833b818af22e42a58c88d2cc5799a830af132cd41cac296cd37892a826f51c2c3794e2632d3054a20c859bd9a1fc8d0a346d3c73849ac37932539334944ccb54a2626f2659a4855e2c439a54cd849ed9229eb14bcad945959cc4b90b5193353d162169547858a428b5389f8c12c6924a85bd3d172d35a94309493e933ad87d17cf607d294d74b262aaccd16ff0e628e16107213dabda6c7)
(br 124
(k 9 14 0x19226e1ecf16a296cf64c949287f25a972268b5e896a944b4fa4ca1245d54b566884b242dc791bc4ab259a3356b2d29e849555ac745188316ab327685a8c7393859ad5ef2567cdc2965a163558796a2d4254b516a6512a8f96a5c2d65a2de4b2319a2d48496a93294adade3b0f5d9254b466850ace5ab513baa837a6d9a2ed6b0f67ca466848cea64b36aa32428c6b2fa5c1fd0b23c4597c9ba926b4b86f64b354a21e851164248b1e4524d72d4b8b717635d25425251aa50cd96a1e4b45dc3e9e43d4e48c5d9460c6a51cd628d2de13558e8359772742c25a4ea5176b707384837c2c939ed5e0f637c2d4ac992b1c3361e4859226293a9493c245243fcc52e1ec42e626f64b365a49c484f6c9928c715f2d15e21266d5642b527a426630f678a72bc9085794a18c7166a651712a4c4e30996a5c0e246c2642505219e92722653a36630f12590ad576d5)
(br 132
(br 106
(k 8 14 0x1ad6b2124213695919a5c855eb315ebd0b18cc0c9592b5989dc644792ec93593b3342533124266d54e215f2146c8c236430f093ac493b3521aaa4ac90975889790c64f61fe9706b4ba343992f1945b1c2564240c89b1c1cd3130a54bd0af33c8e53555878af28aa791c851a09598a2e49e920bb4390cb4254a71fe719087fc866218c6b26c599372f0e231966af3fe93230ff48d6248e43194b84b94f21242b35aaec25caf14e4aaee2e2ce92a446792eb117622d2f315e87b0e68b24f2b638aaa5e9731ccf1228f818cf31c49c73978bb22c1c51a399adfe9712b638529cd762c47329516a70773d976af0bd4b8bd22d761be0625caf4684b52ec92ecee67a6e42d3)
(k 9 15 0x16ed311e90aec5da549f19e64acc4b99e1a64b89734d7745478a3242b716e23c9745936d308f4aaedfe20d13254a549c4692ebb63af4529115a894c861e2cd92254ff166cf0b3588b54fadc6494952899294c9041ade42b1aab1e5acd090d552e4dc711373fe43555256a12eff5e89b4ac28b2b52c4dcde424649b16a8fa4acc87a32bd233036785a92e7fd2426dfe53c85032cc8c923465febd5d8732969ebfc4bce62ddff2116e9491f030936792e25d364f458d25fe26e9147af5a61ff432dc4b9432cd77231225891ed31ee58c64106754f92b2ec695b832a5a9728495ab6d34c8578e63d9764f09f399ad1a1a6cf25a8d51820ca7939767d06d16e8f1ae922928d284d32a86d24e69c84ca7358875264b1106b766d544851a69845c8469cae6e4854e8c887a5a8ca5c287234dc398f61846b258c75558a344597635a84958b12849135b4e92a563c7427d6a6497a28488ad4545ee93a925649b2229d90acc64af44a5424456a64c0d9e4a576064cbe6f2116e25ea72de6e33d2f9492f47c0c4ad9e47af5a61cc7b0b35296ebb0b18ca0c16f595288e9172b4c85ba4f2b58a84589513db2439873458f649c979627395b4d8f25))
(k 8 15 0x26caf295214ad1711695a2e8f13625d16678975d8b169bfc4c68aaa95e1330b52b1c2cc951214f92a59d155e33e26242b727c9588f5da54a97fad422c9b2bca532a8a7f890bfd76206836790f4645551a117134b90699206256af90a620f65dc861e52ca58ca9d8e40ca2af455506c7256818579fe63d56434112b52e060579ceab4531e42a7698cf2cd032a44593e5989f19e9d4dc45bfeab215ac7431c99045966b758c5e5a1f49ea661e132c74f59223c40d2b4a9664fb3c45847cdcff4fadd6acd17619abb63823d1657af427606cf21e5799ac74182a56e47aec89859abe8a668cd818af95b3d6a08f59952cd2bc334af93a4227606cf10b25a7b5290b1ed9ac7648588b729c8f529370313657aa433d362074547af49f8b19383fa8a8b29c9f88bd2d2b4fcfe6b2163da3d4a42c7b57b1da725))))
(br 140
(k 8 14 0x8184793b0367976177492858e2bcbb33c819928f10b6790f5d8af61a072925a14e4ad3542c78aa9420586888f723c45616af25290a06cf0a794aed4a4251525247cb5922947bb0ccf8ead44f68a9493b638c37b87d27463b0c2958e30d3b2790c143788b242a32ed036791d45c3da16618bba094182c855e1bccf10f4b96e22c26e42a3679966e51493a8b150a3254f722b614089720d2258c245dc5c58e7a30e2a7b92584c0d1e25ca5c950545c4d8928e3458ec0d3abd063c4cc324a9d98224b134ece21747d50abc579863e93b52c9e2a24ea5abcc72ec4a96225a3ed2e5e97848918872552ebb8b88b25c2d6963e92a4f6269394b84abc5794a85b1c9883eabe4e8989716b0f12f2d0fa24e974aaf612bb908c311e4f84e9633b67c2606d5)
(br 80
(k 9 13 0x96be42058652c7458822e4295b3d02cd1254ad9a25ac324ea524a33d86cd32c145d91343d373282de932d43e2a4b42058652c5449e7b090af618a567c756a14ac31ee9f96e29ef993cf42eccb1d82861d242bd8692b2493c3c496465299225681d5495c9503090879eec3a48f74fe4b0566ca44b99e33c4859eb166885b3df21ee9391307b57923277c892abc588f6cd90b3c5395e4b8ba5b90f4fc95c9cdec382a749ba4e5b892c9cb77c88591649cff2d8a8f906f93a16950cf2de4a9121664932af06b939161be16c31628e96e30c9c8cf1be9725858a74744bcee498de3fc964ea58284ae4ab124ac929422c831fd0f5894a4bcb130c1bd4b92c2d93150c90fea52c46494a678df0b9284592e37c2d870566b1c9390f13a57c9e9a187279e84964eaf12e2a52715f0bacb0c93a965a0cf96c4c31c9796a1ec315e0bac34ba1e2a49b12f4baaac390c743e90b1ed5e18e4bcad0b61c9c94a421341bd86650c761c86922bd0f0fec707f90c9e4acd828579864d8a5abc95b0e4f3d02eb0e92226c3988c75254b2d09b30e62116638859752ec321667885a0c9722cbaafa4c74a592733cc782a1e7d041b1c8b9892d18f4b43e4a33c63d7c1fc8b67d0c2d69727a4b362ad5)
(br 146
(k 9 16 0xd517a668cd639ab4b05eadd163353614ac724ed55d9e46387bc75132bcd50954890b578b742d4ac7a59131aa9b2430b5d84eb0c5eaec5787d5db541267d4e8c34a89552b1e4e49c16f611c62217659a8cfc6a98e2c5ee87d259a2f4cd35433d3a5e8c7588bd4895e116cf528b11aa9f16e8b669fc2569d9398e31c63aa47bc2d8695418c724e54b54bd127678217274e92a549f485a958e5259a8107d2a5aa0af7cb3c42d5ec727e7cb0d3a5e9515259a7121e6386794a42d869d13a6aaf64e12f27c45b0ec69d13ad51aab584e94b4b85b1d9b2137c144f89b5445e9c4810fa66c451e19a3ea052109f849c5aa3e51120487a068f10f3dd3685a7c49e16af6186aa234b2ec5da97214ac29a8184a0a13a3ed35f24aea24144e9ab4d909214ac4ae6e7188c9c6a8f9444fa2568b6195148511529052571166aa41ab4b909372434b88c2d9eb509fc1576176cd17695c14f9938cd1f2bb848c312252c9c84ad42464e84af4519216792b47b366e2169515184a0a7d15242d2acd949031363e85a9f4f98499a2950953aeca899a3eabdaa25ac315257b542564e088c55524dd4b1be169596a942c32d25b5148527829f45283d8fa91548889ec1fd152cb113d91537c9c37a970b4ab358ec9)
(k 9 14 0x212a510996a2a052a2d6e4dcde1ebd21e43e1230c8512161a130f7cb348ab245051e09b8ea644ea944daf4a0a3a81848c30af679454dd4a7f26e9b88ad421e7ba6cc3187275e867976a52d5023244fd0f3dd363dc8b5b8a75849bd064ebd0f68e92b61ad51e2d6c32967b94193cac1bd9e43c95c9d86f94ec145a9928789ba0843c9c9b21e93b0e0a18666cb5f2d5044d1e44cfa16f132129b30ccb2d4557a1457ca2230d110ff093a8c78acb59a093b0d9b2d10e66c5424f2366c247d6a8bb31c45a3abd065445862c4aaa74a584b343c94f6698f15106848cd1167d7cb561e1472d26ebd096be5094551e1f27d2951563b34968b18493d3362ad564cc430d2e09b4bb0df22bc18288db52e9b49e122bcc326c93be45d8bb93c256a1933d22e9093798cb4878a5204719680f637d94e2c70e33d64c2430c61a5e5a30c8b986c7648b532430d6a649c44b96a4dd929b9ec459a12761cb4618c398c3c43d279e885b0e5ac912312d2e648c94d817a66c8d76973244ba932d93c25aa186bd4a4c719a63c3c0e2bd4451e33652b50c35259a10b1fc6f98cb484986cd63b262a2bd1330c5d8f725d869b2560a2b054ebb256c37cc9c51442d02cf0bd90b5485b1d5e18f0f29e5aa832d898971ee4ba6c6a98ea904b4b82ea5c6f639ef0b61d260a95))))))
(br 99
(br 130
(k 9 14 0x9fce48324e33cc19aa9c52861cd59e1168d608fd49ca09873518684893a1697306833fc29dc8da525ed6e46e4e445fa33c46b066b4f11b9a88d2f467ded6e0de59abc5b8de4459e8393939859111062cd5f397ecac5e8fd5885067f5b282619634f0adcfd6e23d632b5991152824d3a6690b379072b2ba3f506b14459f2525e0d68d9a93f859fa127270b74baf46788b599094bb348596261bf48242cc133c97a16b3578cd23446cd49f99e454c10b75e99a46b3e57270cf3051a08b9fce5255893561bf5076123a19ea74691d2f58610f5999e4bb3433e6e1bc8b59c74c31063598645a356e19e8ab0c25d9ecd0e266a366a23b3f0975ec2616234424a722d1a496168111a1448d6191d4bd0f3fc8f0938e91a14e6f23d874f52a85fb4911b2bab312b41c9d1e2cd5e2f52313a4593517b4984a5cc108f4594958822cbbaed85421aca760a943f52a2bab14e8a152ace5e25e4bd2452ce51b06b468459ad7a30c4bd4145d74fb157f8af46c57a36b315e8312746d42a724e5249249d42c3137a282ed1a5ecbe922366b0923693c959f19)
(k 8 12 0x2372f42e6a0de98a963afd23a9289ab36120bd45a9c2ed9f090b166a842bccf8494e8d8a845cbc1628b53bfc84976cf05d9171d528af58a842ec2f4b17fa9d16424a71fe8b41a35fb231165d858aed9a18735928599834f0bd2b506599865b2ec2b56e46a2e2a08b3bcc461897cc52530d4a4c515495635929e5766218315116a5a48b12864b1d09322d7a1e422cbb24e3aa1528bb1265da9c8b4694f61cd5fb0f0cf5894a12f090cf41c957a2963a29f352121b48d4588d60d746794a25c8358ab42bd09498712546b45853bfd0f217094b955574ff282af42506bd8a8929b43fd065788b494db5d24619e8312333d064bac6cabd0ffae87f90646d754e295458b89719e8361c4461a9ea288b17a8907fd95164ea5c4090f58acd0a2c64a151516574f12b50c94adaa3171161167723cb69b837a85675d52c75fb19))
(br 103
(k 8 12 0x93abc1f60a8aa5cf708d18685c456b211fa15b192963a21efd618a726afd46866b55421ee66847bde3b115a86199b1b18688a742354eaf0af938cd8dcac12ec3a48cd4464b3f82aa41dd362129b7b89aa2a92a130f212538833ec648489b5b91b4247d3b8879ec9b53c155e13b194143dd2c4dc3c4e8fda8a4e7b9272233f8287ba7e9b87b0c4d61e4d6321fb490d6930f6859f60b094baf48a9fa9b8fd939ee4d48cc554229c6ac649b07b5391926d86fd26a7e9355e889465ab0987818735465425b1426f27a4d47e99b498d8ad99c7726cb70f24e43d1b256284df279286742c5e99a7b136d5848509ed4eaf0de19b3519a7ed2612bb8295f4649ea330f0f642d0e4bc418df0b1ec48526d59391d21c889274d60a126327b53abc8c8cd1ec355266f23e4e4653d43aec336228ebdd6ab3)
(k 9 15 0x2bc456825a94e0ad43c54fd45bfc22a84d9c8b4794e3bc3c0609ddab05578a096b15415ff3f1412d45ab54977f8cd10946936d55788ead43fe3aa505755f8aa34ff45b554f211aa49d5e414fd474b1090ad54ed587acc6684688d9a846c8d5ed5848a723c52a5ca10afa2a3a11eff29e6a6aa3423d1a494a58e8ab6ac65fb170bd2ce0a3f4a31fabb8b826d171520a22dfaa91369f89b11c456327ea3d16bd0b12f62a829fab322a5e84d5fb1b59a9e1e46d0f20a5197687a9c22e3a8293f2f445c862a22c95a2e9d12b45e964ad3f82a1e5d7ea5dfe444bd3544bc7487bf5eec31192b429cfa56c3e2a66824b1155b34469564b92345a4a28c8b52bf62e45452a1efd06b42d1f9fc1447490d062a49622217414952b82b35522324761ea513f43d3b0514987a225883067e9d8290f52bf44742833f45c455622ab124b1d87895c9c84925a0837d04b1a4c3e0acd5988ad051d01ae2aff3dd168d098a2dfa849653f445a34495ef1d9181666545d151d13f7bc950945682ab14628e4e4551b7f9234555e11eab48c9711ea52cdef1908d7e859834acc3ea332145d062a141234a0a42798aa2e3b0f0de5784b95f3f8f88b8791b1170f0455166122aad9666f87d063a1bc9710f91a2a8b4682be832785c157ab7)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H3_R1.H1 :=
  fun r h108 hp hmid h3 h15 =>
    OMA.W315FirstRed.closed_to 121 (by decide) OMA.W315FirstRed.r_bits121 OMA.W315FirstRed.b_bits121
      OMA.W315FirstRed.closed121 r h108 hp hmid h3 h15
