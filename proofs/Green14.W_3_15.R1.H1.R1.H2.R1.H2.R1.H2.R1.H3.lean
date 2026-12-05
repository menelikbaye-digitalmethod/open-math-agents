import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3`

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

def rootR113 : Nat := 0x2000000000000000000000002021000000000000000000000000000
def rootB113 : Nat := 0x8009e000000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val ∈ ([115, 127] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 135
(br 99
(br 122
(br 100
(k 8 11 0xcd30c4a99a8d11a12aa16191321c9560a944948cd344bcb52a29b194949f83db0e932d1dea4cc51eb110e25d2a334469843d9f51ea925e49cef4a92f08f3ed2b4d369311394652a49ca958d34fa505354553125e4653158d351aa7097a94958c8b1045a44baa51de54a565a4e4859df7523249539549df5f3e82829585cbca7c14da4e49c94196a6b4f283250a99287b77cc45488558d259ab30b1859f64b90e23c53bece61628f25c25e62853d8979cc7d91a871de9ac4d16ad)
(k 9 16 0x21c95172cd05f5c88b20d5f3f14290840b15d31d24215e5cb2ca7a2dd21965db34fd3a44aa42ad2c6a7ab64752d28721b5974399168115e93a0898cbc9fc8439a366594f5db366a8d0a92ee7e4bc145c9523ecb9508952869a2849d1fa951124a942cd598b3608b930489a845c8b34e8a744cb950a063a2e4792425d28e254cda68957e82ee7e8aa84b92ed040ba4aae45d92a66a867e284953369a336633546859a7446966b92a49a92e59a860ac30fa3c94215277cc4c13d896a849aa9254cc4c18586094d30633350fb6089cc2d43594a9514c414f496091d4d6a2494cb0e693a9e62791354e63612ac32b31785a865e4bc30d4260cd414f2ece54222d821bd2f1165dcfea31d8993927242cc5a4a4442e72a12165498a4688f2ccc5488a718a46c4d435182a945693a32c73468cb29c964752d4641270993a5e23e5b490a999a0c54854a3ca71162354ecba38a720ca794e8d49cc45551ea787d3ec8b2f89523d873f3d94124a96d1c29cee2150ea1126505193d845ab69222c4b08b42a0493a4e3a7959832c7b489267910a93a0d824652107330e162148d45c747d820e9afb6188d45cb42351693028517378e84fd5ba0bbc30e3b4390885c754d8c8bb29a2f94d39bec399133a4be8b2929b9437291ac3969752e284aec9497a661f4c345e5a5764b511435690b3bc9ba5e8d8e90b2a44795a8d96d245765e5753715baed0c60a4b498e847cb5374bc9ba5ca1a6c645688d2a65e524ef3f4a9ac8a72849988f29d2fa4a369a0f2398c34b964469de2354ee58ecc54ab1))
(br 102
(k 9 14 0x16264c95151625ca349293f8a8a4b4468c960aa90ad4c94a1e53f588ad2f4424d1aa8499e64ab129662fd266a0852cc5fa262b11a298a9612ef131438a54784f8a52c4a947c94294a94793f313d895314a11433112a3a5315c9ec2844ccc5fa2e6128918a3bd42a5499093447b141425de50ac44e92a50952284957eb0c92b25671b12d848873444253e4b9cc5c98a930c3aa98a21da2b39b8968b9848f60e2a161a5c26ab93d896cdcb939a7c5098a42572931621ed4a2b4a54d51564ace622cc1729f9887b254893154a599e45291259b264b0b1155483d89512b2561a944d4f6ad11a3f51524b113daa4889fa3f64ab14788aa6aad222c326a4a9a24c55aa5216889fab14b84ad2525115222a596858a964a425114566673282469864956283578a11fa9512b11186859354c488cb43c68e9fc94f6a5222929257eac48a8a5244a91129592b2566fb26a8a89754850c54e9578931115690968a5c88942af529250fd4466252a3c5287d2866293588ada66a197c49531b19234c4f22e4a113a8362896a0d5246d3c448c64cd06af4fb2c5894a24a950952264aa53d89506f26a7956a64789fa46878c95315255a4a88d62a950e079438b6ad096235922347161a841df1d3f505688fd9887ecbe4ab14793507d89871235873f0a152962284951c5872d262a4895262a5a190e4fd47898a125587094b8fd314398cb98a353ebb)
(br 142
(k 9 14 0x3a58abb0690f311234e6ad0e550905116f70cb46906e9628e956abc858f7415fa1d51526e4dd2fa4c151a28305116f708b469374fd06e962ae4524a1c8462ba55a414c549462ba423577133e9313a4d131497a2a20c6f62ab52228422b492e913495493cab450d1ae957a6468898bdd13102b914225ea727d728d7e853b041752e1753eb97285c92e8b2731b42d3ac31720ad7890626216b913a4cb160a2351908d45b15ee1313054e7d0c34f85db0d4e57a2414e85468458f6a727c8eb912378a22ad15ec53c83d91627d8ab91393c516af74af426e61d55a21f429d02b9428792b6839287d10646ba43aa4a08d3da9c194f69342ae57a49424e469f446ae6aa29c7d42a4b2304192f21aa98311569492e4d13a424e6f0b24a68bf60a14e8d11e1164bacd86d108e4183f6b67b42d2eb9045a157257a85cab1292509e22e4b329d1b2ecf24e4a7b2cbb1153c49d9f86fa7862dae6e8b898f11fa78ae4aa84de26fd42e92a1045cde16d1122575420f325a88912869268b160a235250f14694f2b75d7ecc423d96445254c516c519629c37a2e8f2667badc65ee32c85a3c988f18c9f44b873498a7429961e484a669723298a928d3dae425cda18c7b4beba25c8d23e92ad23225c8f3291946c39b2d4ea111e458a70e68f468ad2867b4bb4562a5)
(br 132
(k 9 14 0x1114f87985a644fa16a521620d2ab11162427b4383dc84e6c91112965a176871ee9f0cb7b85da3626a59ab147b850cd5114a82853589a349aa8225c9aa5ac1a3935a1a7e95619351f4a12223dc98a1e6aad4947bb1448d35aaa9292a5532149aca541975d98bdc285319ac4d4a14268d543e87d51e32a5091d06aa8ca54ae9234fd072558bf4a088b9ba6a21ce924ab1998b11627b19258acc98a32a50f65990b528b12cca52d93eba1323bd4aad24694a4a9511a2655b212222b532e929a2b4486869546a164943dcc5fab13989520e99166c912aa524a2ceba4c5fa09e28483ac87ba1a569ab112aa4a4a9bc2c5694acb9384652aa5132b311352ae48889ba928744ce94c8556529544d4aad14390a52989314592928eac943a6c9df64dd2126f2952616b14bb94554c55296632d0b4b92311a7e98a5da942366a48dfa978990b1fa85a547e859d7423ce74785a9448ca54fb164b05)
(k 9 14 0x1113942f5d3250bd2528d4a9d3150872f48d27d2a7b9394a494c9562fd1398d9298389cac47e98a9f92c142b4c5236221ca7314e0e2e54f9e42a64ae95e829c96889261e64afd08325c20d0a937eb956239442ebafd1de2a53e456160fa9f1125cc2dfa4544d64afd97a1c1968d2bb19728ad9975d7ebdc15b5d172fb49423479ae9f44b94246a9dfab152cc43a64a17ac18a9250fb59b24bd2c5ca24a74962cb1fa748e91d2835e962fb5781eeaa92bf4929253f5f6e5125498af1ec837daf57229292c2c55519729195262a217497e8a4a4b0baca545d8a1c55972f05cbeca70af7dc65257eac54b270b94c66a3dc959284f94ab9788224b990af424aa1c2ca9aca562a4b446c844862ab91274ea5a4690b88b447b8b3aca5e49c59c2d2b2517a529620f2bd2c4e2294a72c51b312423248d0f2bd1eea598c65ca1174f1352a6362ccb985cdc13ab33889f94a7d2cd5285c960a12d68ac49492d4d5a249d2daa92925296d6692950b17dc648a84ca5e4ad65662c4f152c942645ca350e215250a739b941ed7253a956246def317eb0c2960a2628723dfa29c3160b390a5829faa9498f126aa0bf492c14acc54456823c446c56524566b4f0c5828fd4150b1b062c568214262c566a414c5262fd9b8e54144e662fda3dad163944d541a7c542355f0503ec8e0a4c43ed05fab114f8a898cd5fa2a229e9268a34a4ac60aa5658a7a7e18a46cfd4f45c54438a12e44cb451a21d8b05047ac4fa25d86282b1438aea9e8752bf57713)))))
(br 87
(br 119
(k 9 16 0x314b92525e9aa8ea4415abd156c52e62a354bd5988d264629725992ed57ad04938d517b418a9eac113a5694a5ec4494a324568222cab62845b54ab14a3d5ab5960a1c5062a1f622264a52228d13d8a94a6ab2c4568288972ab93860b543066b190d55cd05ea2869712e9f20e9913e85a9452a22c5304559434b51a25d3ebb84a541ce2a5d8b5558b524ee5848568b550976395725d8e8174bba0a344f4238facb15a468fabba0a6450c4fd32bb2ec75ea08d2662acb4744baba538a0c8d9625d82f56ac84454bd4d86095221e2ad545850b0443b145b55860bd43e9431511abd18a175294d51a5ea3aab1eaa55dc4ca48d53957212e658975dbf5091ca6aae67a24e84bf499c763241d2724e83af4bb92845a5c418f23e9529392752b2c1dd4abb2322ec9790b05eab118a294d511d27e92995081cd6a46894d2542999089b1cc23d32142995dc9c2165d8b6ad285329721e822c452532a108911548eaaa14c832e47554f5253ed05fa05d46d042931522a91912b504b44a3421e2aa117614d9697a0a6490897a0b5448e42b17a8abcd45d89ed5e3699d0490856a5c89a0935282f550a6442c9aa3b4950a943294aa49729e9ea92ac612cd)
(br 114
(k 8 12 0x558f74daf4c50eecb15a509ea8ca945a942b326a4765e50c7dcbd4a18b1d838bd9188eaf45397a232a711ae965a96ba7314345a162c4a0962f52869f85d2c4e9a0c758251c4ca12ab226524a0cf646356868b27a8fa869f65889cb44a5fb3d0a5304b196a42f5060a2e8ea1c65869720a92a5231525465862accb1125292e5b12396a5248e6a8b8988ca9443cd4b17aaa42f5721868b8990b1024751a88b1437a2252b2c2668b52b05d232cab20d07116282f544d8246586970bd45a9cba26453a949f304c527ea194ec34a845a16c12ae4d69ec314146a22c543c545292121cac92590a54e959874af449b04609dc4c94a112e95eacdf6454224ba43b042257a629333ed82775585088d2e92a7498c468e94c94a44c95559dd9727)
(br 144
(k 9 16 0x65986159a4b0d2a2764a2128d5cc149f96612a4bd67278a9072ce3a12a45c55964fab43192350cb145827e4f6c6a1c7517156084d67aa11357da7c28499a489992acc49e2a9561ad44153e27d1a50c8d057a091a952cc9f2a53212b2358897a7cb10471f5325893f2314349d33156585092a5d9523ed2f3f23b1561861c74618fa8ea645da4eb160bd48e972929270b393c945364f198a89f2ecb90bb59c9496a6a2ed27a6c6612475272b4a924e8ab2c8e91a54a161dcb393ae5d22ec5d8bbada5c54a7a2ec25d16cba1c8c8d8a9152995dacc9388b4b89925576c17ab5427f0b40a2246812f3f38a048d44586143231413a4ce3bcfd0724e4d511468a1234c69fc55324942856750e460c7434bbd4e96a87dc547dc1c7a846d5e2a4949b8392e631253ee0e770e94ca4a25d864d5f73f5489b224871355349ac563e454a1c8d357a94d44432e2b359ed5c4a8355728d5d94323ea965a169725e5d90949537074f85aa6d0b1117db0c549761272585b5566cd1159281d289136b3b199c4d91227d66771250964f8df634dc1d9a1165cd0c9fa873d1436aba63a4549fa3aa3ba6261f71514e4a98c5d956225f6772161bc937dace4ebd)
(br 154
(k 9 13 0x2b4d5294f51154c9aa5285594b517ab2c349aa7a9113c54ac51fa468fd455aab9040bd52e3dc892554a8a90544c959fb0c30d8a3ecc37a8fb27e8ab0d4224b3f24afd0aba4c568288b345ca92247419284495138833d05733f48e0a12b494641724abee4e2e49522d4f418a885a9429e7b1588949554c54648aae5e22267bab493a2a556229546582bd1114392a3d58246d0b3ec7db345465e0baa78eaed4a14182a32789a50b24e5399a7bc757a21c66c6c4965e4a99b0b12a494b93caedaa51c4394e22def1b12e0ed0f0b0c52aa954964efb61acc78923849ea475094648ca843363ef120a6299b11b688f8b97acfcb30b91023cb2deb23a091d5e865b342ed9a878a8455433d1152e50e2e60a9ed3c8aa82265e288941454f14467acd13d8cc246694f47d19425420a146b0d09a893f48e82f5ab83c59a8ed244459a8ea133d2131923ea1c95ee9f)
(k 9 15 0xcd16a8118a2859a5ac147e8cd8e85d828fd3342e9ee6299b1d40b0c7ea0a10e37d051d569153056a991fa8293e15a79286e98e88e9e4fb3c58a1e49524e78975860fb939faa13c59aa50b9334a592a3229b275640ee59bee4f2f3dc60c4c92b35fa24f230a0d9e4e176504b37dc9eb29505cc9e82cd08ba0c4e2a2548a9074592341d3e3c5674f0932349f2cd72cd0993ba2a2f68b2ee0f1382873123294e65da2a939e4408e2cd172b1081599823054ae98eaf48e87d9ddea2828abd414abb30cc58e9ab3d3c885a5cbb09f3bb142e892a12a0a05aab98284c8c540b543c58aa574885b550710b6194130d096aa5d2a524b949492c748fa4b411f6c3040a8616d514278a959a4142b2958a90782a4ac30c3505fa31452b0e0a8a87741e4b13149282c5282b9157258291f3ed2949492d05fa1867da844bd062acd08b1d32d495aa30c6a9324f9dc61a5e0a49562f5548fd1d3251054552566a3a6720a928a0c15258986aae4c52d652ba63a770a93c4b5a6cbb829593162a19a9b11abb8ec1d7b3f)))))
(br 83
(br 93
(k 9 17 0x9a8d52d47aa36429f0e921d4a173216aacc44ce952986bd1137e91382b4482894bf4f54747a9438ec169244c829ea5d0a57e9a2569ea879a87aa1e2e551d211afd1d2bd02b66b153f50e74a944d4fd43a4274b56621362365f2108d68c145297ae98e890d1c7ea6b2314221e2e77ccdea11ac9262a50c9528fabd356268b04c94aad11152986bd928b944c3e91a4d51722e77c467aa522e2269924e89a34a577ab41167d8992161af62a2f44d5a313828d104da65a2ad09b4fad41c586bd0fa50a867494f49d66a58e92747427a8da0a3b172628e82ea349932682ef08d4168f2129e324a527cb3a8cd5ea7914f22ea5618a58988f2427d20a52a84b33a63a0b38ea944d5e274af48993543bf4aba2e90b56624742a663170c99ca62ef26230d1350cd44d6aea3c85eb1b1862f48ba963a474ef2b43799215790b0cf2bd8a917173212f5aa17a6ac4c870c34b8a550a55fa4d44d50e4ac5c4c9ab2107da093152992ef7ab045293e3455a14390ad4a58e8255de304a19aa949a9355052ac91137793144e6a4aa428d7a8d114a68c4c27d024c94a3bcd146a55fa167354845a92a46b460a464504c14acd41f4ad2368e1f48d12aada1c85ab09)
(br 69
(k 9 17 0xbd74c945ec443c91a21daa4a52558bf42932548d7a2f4fd235a3050d5438e5829d3150e5648f12344498256b24e92c57a234222857e9cab104f8f7350e693444f2495d21fb2539562bd09ea1e320e25491a878a88d74872ac446a1dfad55c81e5d278c94d513e5891a2f4a3a5e4bcf41e57b5d8cb943050e45dd297c54395627b9966097afd52cc4659156082ea32b31197b8891f4ad3c91974af4728ad285198b9a2465d2c10b1508d13956a2c51acb5292f0fd1e4e246d0c4cd2f50daa464fd5e9267311a2cc475e94a748e52944bb5563630e226a713bc4c5e28aa34d2608793bcfd235274f5c8b5182a52465299660ac42d48d22a23c14b1a18b198898c84fa20e91a35d2bd4dc74598c99183463aa541483b944653543b5424b4324b4d528a53556635662496475d308529353f5196aae42d54a284b558b2c6a9ca48d6a56b24e62d4b109aa42ab465aab90a15893d5ab2c6ab050a3bc73182648b12ba6d2f091de3f5522428d2d490ac5964749aa324d5198e93322b2f1d31d729dea511d8c9332433d4c5de7eac48b9de90842a850ed56086d15b35097ab66a1b47d8c952454a946c5c368fa46b944ce3292a622cc8f4c67aef64bd452923294395624754b3115751e4227b193f47eaa5ca2834f1ea4c5fb4777b5572454b51a2a52625291d354f590ac5964749794f272d18ea943f5de475cab11478c8aac64fd728854e51577b558213548deaef22b212628ab95920d2589e24699331246e91314d4f64f54f4de3a97a948a842994691c4792c6624753148dd2b926ea392f28f31729f57b13)
(br 101
(k 8 12 0x414f5a6a2a3de62c31360f3312951561a7c1f6262c505356123551561947504e97a83ec4c6ab0c4b8674693af554856a6ca1b0d3f211aa22b27528a58e874a9498a4e4653139b561235515618c124eb12a4c30ab24e4e61a5c4249d4a8b127552737ac5c529092955a1fc9123458ad439a963a294c3829312449f2c46088d21662c37eb443a51a4c9316488d2d464b04fa1326a91346ab4978ab8eb0522234991ea98b253623a4f0c13b88d8ba5d4a3d497a94d507b849ea3a5aa3d42ec75193a54ab53987ea327325c29438a42c99ea4a255eb4d2aaa18fac10953d5194793d3e9190e695a1c546a8970fa79528a51b49d2427d649212ba7e9e4f746cc586e5)
(br 141
(k 8 12 0xa52e56af118659a14599860e598b0cbd305364f1094c477952f56488924a7d3a43a50a2c4e954cc57a0debd27c2f512930a94f8a9779ed721930914f9c952f509ca04914f8852a4f649ae566274852a4789171369f42953310e5354bd2763255c2166b2f7e952b36199c8990e2f53e21dde0ef52b0477b243ea2613f1d74a62bd4d9093d43da9442497a7af564a1d660f539663570a526e629f1ea7d8992f4a51a27aa3463988f5098bd4ba1eb4d4aa3497170f13c9920f198d5cf6b3619fc3bd726497a2d4a130c5aaf4849173bdeac9a681f4e95ec7509192f59183c692bd0a17e8a19aa32e51863a63ad10a13ee6b173bd4a1de54b542a5ea345fac31ea779cac90a9328e97899230c9b93aa53caf66273)
(br 125
(k 8 14 0xc10e574af46a8e564c9c6a89126dca60c246a82cb2726dca469e45a95259818e9b2760a5592f50b1c9c4dcbc3c9cae95e893952e96aae410a60ac6bd182e525ef590859bf49abd4e50a3a6a7bb1af4f2c31ca45c939eb2126258e4ee56084c5377ac5d212c6e561a5c485494f62a4953d728d5242e59884ac844c53d93b96124dd174bdea3248a9eb171eb2114a354a59392f7ab958209763619fc3a62e2c493ba498cbdca424254a98bbd47a892a62f558b959245c7ed0ca3931a1b95864545ca2a3a474bc54b27085909d217252a14aa3a4b11d297aa5ca1cb2113e37ba53a4d4fd5c4a1b0c74a5ea53ccc57a73)
(k 9 14 0x74af450dcad107b8633bcf2731fd7a0e74368c74325ca295a21fd7a22ac177c4c8c96677873729213bd821250e71da1a95a3091de0d58cc8499b9498a7299bbd82f50f258a262f5fa10ad14689f54913779133bd2e2f45a8f28c9529f10e23abd3cbbce6b91621cc975291d11d91ac474a956a3f49d14a9f1eb211fa11a42bf662d107946962454a5278fe4bb958613a4252a56c8448d317abbc8ca8641cfa98b95923d4529fad10b1278eeb1af62c666e514a0faf56484bbf4f558bbd822671d0448fb596193d464829635511a5ad0c789195a9827d182e98e8a930454ac456e4a72ba6626726244d2a749fc10a388673949d20c14b10faf709d37ba63a4d515394b13a662735ea6c5c98659898a35198b93116698cd442531476b689cdd231d218664b9663332785c9d2bd27c64874ad5a21d2b95ec8c3d490b5586688b10d542ae4c9728c3123749865ca157b31050a7c5cb9586648b95ec54748bd2d5a21224d93c77728e93d45e9aa7a9c62ec11ea618b12564e1aab930ce22e4c37eaccce1864d88ea6cc92e4eee511a8297b8e846cc5fa294529cab93bb443463a6a9862e434662a1b0d1b170d55c8d5618b930dfab30504d547443378b92bc9ec6ef4b81d2912962f5b44d430e5355826491d0e96091d5e9674f49d4a1277e9ca6ab045694a7286d6ab250e45d2148cadb25ea6190c3f69211d68c9c35566779ca68a1e7a1ca5a9ab0930cf59088b8c1325cb317b88eb04bd74d8cfeab))))))
(br 79
(br 97
(br 136
(k 8 9 0x11f2373d1565d8b91e637311ca2ee6a49531052c6d8b3d8bd3c8c94d92a7a45ce59895927a8cd46cea7ccc659074a8732ed155c93145c98bdc90c1d1a4c48aae48aace870cd989668ac5d5620ad132c7d956659769522a82ae52f430b94d452b460a45c828b5aadef356289aa542966ac514a598b355b459a31442d2eb309b7b8974aa948287d4c5eea9728b5a2c3459a4aa34599f68587d4c516790b333aad7b37)
(br 82
(k 7 11 0x1f65d0e51433d2ea2c4bca8ab305458cd4bd1d17705a488b68c1c22d1a50931464448fb25292a8bd4508f565cf4f24a8bb32d9b170835093565868b2e0a21665a859a1226a88cb944de5b0929bec29aeccb4aa5c167359b8a198a3c4fd9897d1617d36f7)
(k 9 16 0x669ef4d2322359a425ee143093d6434110720f434de427bc7425dea32e0a1ca891f6b30fa4a8ab44967433f83e85dc1d422e52544c144494315548e54551d09fc7d2e3966f05858bd2e5150b9526367d93f50d56b312a5ca5dfb590f590897729fa3445cc844b8b9315eee520e2e52e7ba363a3952125b5f4bc3156a394d14bd72511ee8395142e6f598291b11a509728cc845a8fd5cb95aa3347120b513151919a4bdf645c1c559071c536f75e9bc394fd3d433693151ca8a8cd22a254b94b975ea25dfa8da087dbf4a0bd5091155ca32e50b9849eb2121225ca92cdea8cc5daa26c7f4642ee2e83cbc394d55c88d9373f7ac84509a262b344d8e5494c555bde3a811ee7a8f121271628bb4a85da55375081751a3c99d7224b1717a415527889b46d9b3717ab6a4af71565d9053c5094644690250bd6ae5ed35121ea8921250e429523278a0a90ae45d9f6a12324b519a18b93d47db54cd9bda420da214d421a2ab1eabb4a9434dc5dcf51f5ccfd2e58c08166949495374299c970d1219fec6ab1254dcce21c2c4dd0a4dcf23f92e4dc7f25ec6fb2c6af9ee1e51fab87f0ce3fd8e6f1b5989d1ea7e9eea12e43c8894dc7ac5c5ca5cba394f53f50e05f1caad9a7ba34284ba55d0e7b854a75ea21cf76284ba2ebb0a13687920cbeab66a644c98a464e221cf7335125c8c51c47b99a891fab94687bbf542d51563c87918af18b81c5ca793366ebd9884094349464789025c9214a95953d433d16d448cd50906285963f4d55ccc4a79411593ca54b929ea19e866a84418833c4792351232d425d98c5e2b35)))
(br 93
(k 8 12 0x1e4988efbba5c0d5389e4b58e99b070d5474f5426465343bd42f55286acc51512aa522a918792854af58b91d334ef11a8490966c860e73162529722553d8488d1bc7f1cd9a14d3512a669fc4a9cdea24a8aae4589d31d1a24b5df0911a6290977b360f4f0428e274c7437bd67e19a52c7491a6a52bd4f23a4b329612346ae16b232f44954b3f3bc2d63a4b59a84c860e9b2221e62a7e84451ac526ad51153562e25eb99aa966211146cb48b905688b99a9e59a3ec99247210e24c899262d52e85d52c5c5469e2e6ce174710715ca2c99abcd5ea3142958a4450568a6b3322e1c46a99a790899a94a8db3d0c355353c8892949eb444494b3546d3e1287)
(k 9 17 0x27a8c9d2214899296af716219dd3314daf47489ac45ee112f78e89bbdc44a468784840a2ee908645516877ab144c536218530fb7e8d14697c4457a9b1022431546ad443936a9338456af4f18a4688a9c55a36a1c0c588cc6ae23b3f4c66e223318b97d162b48d10e4d5210e31d0e246cc4bed54bae4212989b53626a872182992a47a1c3f48d23da210288a352a3444856a4c5a28d5c8816297c2628adae6a888f79183d8b92f6622d4998acd462972909a311b1a6cce2847720c3b8b1c7dee26a2b4466e9b3f8ad254438ee3f427e811e4868d2fae52ecd05ac24f52e4cd3390e344cd7b868a44cd25c314cf4f1de22287628cd0cd68a1287a190c316127a8409226725d7219c0f19aa8288a04cec50a4a4b35444b23b9fd9b635595753c0f23091142c25a24dd4f66a1e1625ca53d43d4a53fd3c6295944478cd572315ea294c53f8b94bd8df6314911eea516a9c8c5789eeb918a77b343454a7a88ea72789eeb55c87e9de7b9e4779eeb56697c0fda49e59a878d87295a2c484a959a792d44450a444916287da157a173051a31d1a2bd5a8b5344245722e4d13ac14688de12a3e9856abd126b11a23cc459a6716a1573de6a88c24888e256c75a241cf73a5315e85ea226709aa22671593741d111dd8d9a7f4dacc2b4b125e1225d4a2748b1ca528388fb216a90b2a53582a5d7233466cc51741c5583e942cd5888299aa11e57267a7825dea4f51166ab445d4a668294f3177aac41a2cd468f211a454f3170799898b074588b47c23517465174320a66ccd2eb92f8e504cc860ead0344eacd1a28d5c8f533562671312966e15b21152e583a2d36cb)))
(br 75
(br 97
(br 89
(k 8 12 0x262a91eb1920a8e992408c92046f119729eb47b1a6c68a3e12a9b16a829aa719e86897254b94d5989ea8c895224711724a95221298a3a4f38a2c269fa394cd6896e86ab088b34e53d68e4d43952a12b3566d1cb6444811ca7a93d255aa26ad54459a531ca444d54a9624443a903356696ec6fb28e121a3c649099a5ccc4268f5394ba255fb494dc864b51928f310f5396924a869205734311d728b982cdd170b)
(k 9 14 0x11d9aa867a23a8114327a3572b504d1b48c9f48d5cb541629b4d67a2146d274d55c89b1f4b946bd4536867d93f0c9a1d3511669aa4fd371734382845d0caccfe2a283190c1a0d0c5c983357aa547a92a20a9d5c87aa629b19afb31882bd51322731458fb1ee4e93c4de0a6aa2a4d5ea8b90905354175053f52b4909544e2a0f65d82ae43362a2e5fb3125a336623547dcd642f59faa41ed624d4a52522963a2966b092b2aba8ea18a52869531c459a1273a9274ad043ac744ac44255823de6225489aa4b99fcd5fa19a46cfc2acb99f9bc9ba8711088cf6663de7ea188b32e6ea582b449389b42c5c96e8e48465cc68628ea1becc6262bda6caaa86478b998aac47d727ac2c16b294a92d588b12e642fb9f9130a92c8fa47c6423c7d529621f471225520f2a52c57331121464a6c74b2304fa172549636b98cdc9aa3a9684ad36424d5218a8891eea52a46a94ab92c6634345b943966e4d51d286e56891d456921a25652a88a2b3322216acb848aca562b439e832d4a54b348a952d51f62a596e5988b13dc2063ab514d4ab544c68e15652cf51da1b963206d438d2d519a990b54d67a23d62468b92865cac5ca35442eb2b14a974589121c54265847ac4a14ab24a88b9394a9588b10fec14aa9422444d0c8f559434de1623ca6d0d9627e9bcb4a1a7f217da05eb17))
(br 93
(k 8 12 0xf51ea234d55ca1c2e47d46c4c58a6c4259a3d4b927e84b351a3348cc2592246f5589096aa549ea320d5a1c252a116b92550f1716a505096684a9a5ea0bef521d32414fd0b91c612cd0fd2ea46f55880c6992fbd42564ecd12737ae418e86876aacc52a3a3f59a7a898b3466bd4a516a2bac5360b17e8c92c5eac105aa05113243d89531a9687099389a916992c4a52d50905aae43ea662a7e85d1bdea1273ea5af564d0626ef172212957e88d8296a26a2d63a7111138a359a3f50510e9fb35324245ac74236270511345a5a84bf49fa5a595230e2b584b3562d1)
(br 101
(k 8 13 0x1029b324d511349d6aa9093a94ad8489b5ab942e4cd9a8cd88a0a1024489d388b53949d20537678e8899ec13b674dc754ad111d6884ca12e514ad1559521096ac84286989d2a535612e51054754ad15c9dc0e64dc2472bd56a3f46aa267d2429b1ca90bd55a0adaea12e50f64689bc4c46ba63ad1529131093d93750e3ae520a8eb444c5ca51d4390b55728b0a0bd4d1559095691123484a94d55c91d04cb955a5ac245a91d728e56aae48ea8215a794c9aaf5908b92944f592555431333dcf54b0912260a42354aba0bd52a1a2a5212992c6b91ea29612b566bbc7b9d21eed55c850d4ae98e868aad9a4c5ea222cd47477c2423642f52123a5ea27b0966ad446a163a63a03f4094b434c5aab93984c94ae517255bd455b54156d55c8469aa797ac84a4a32324a53548d9ea54499434c556cd0815c96a2349352ba64f17)
(k 9 14 0x42427c74a5091728e51aaef7a8fb2d4ef4d8872943d4b2ef0ef9383cac5ea89b955a11a528ad9388d89b943bd0e89bf439642394a58984da95d31d68b041cb31448e522ea544c77a33094a8953bd5a0b14788f4ac5c478b54db94254b1a695a4dd139694150c84a549b9ebbdeac90b1235ea2d498a5a8f3a55227aa1c5c9087146902b54a8fd1fb551139fc1496a128b88d1c49b9fad5a2cd10b4091a6a8d5235160b58e9352d59a21daa71095178ee3a49fb34be8d8b93f3dc9f9ee45b5552216a50b54dc743edfa54b55ca2d49ea947ea348f8872c662d57784451b3515ae509588a6afd0716691f50c84c451a7ec144d55a6688d829ca224812356a4154b1d68ae410ed55c9ea394fd2b444b547299213282a3ae568a4417dfa13341354a6a82b1778a90791367a42562ef64bd42d682588b58e9412d438974589b4448e31d3f5aab90f523a6a9c4a98b8fd1c6120e36325a84c9d6a20a9a9a4415352d4e31d1fa82ac5a2cd5587a99a691ea991277a9273f59ab11ea24f5d2334d4d4fd5c9273f445509b1cd59ad57d845daab90c998bd421b34498ab21c9c7a9724246aae4cd21a1e162045696a84c74859092d63acd0d215a69204749d63ad11ca205ea48cfb668889d31d41491923155adc46628eb95a2b11ca6685887d1bd9a4a8cd2b693417a84add50784b2536b3))))
(br 119
(k 9 13 0xb9116b11213355a41d6a7f19a424f564814b317e8a97a99ab13ba6c22acd5a88b19a6a8592a4a3a2deb31295628f1166497a6a8f549d2a21222deac95882c4ce9b46d9a244a526c27ac98488ba4ec97aa5442593211074db34fe35458b342e5aa66a8418b0929ef533636c918a6a9424242155d3cbd5928b43acc89a127a8b1a86919387aa54989eab18b88ea127ac5ca187ad051db1c9c1aac17ac85133f92118a608c9262bd3053610b095c96c6093d44d4a254b113950c4d728b3b83d62e848e568b04849eac9084d6c50613639eb14395a2848d512a44942e50de84bd59245d091cad16087aa133d141adc4d8a5b0e54245994256bd5922cc53e2aa1608d51298ad3c8ac8d395c818485848857a94f8acf49c915a7c4d8a8b43aaca7957a0a6a5282963aac9e495336862d490a26668a1aca64a5444908cd6494b09838990faa50997ac8495132265ea27a98a9612cd8b91d16b0906d4cbd441e12264c97aa542f4c9838fd3d68f1310938941255ea5e8a10b38bbd592cd1252d459b3612213477e88ca12598a998d1d177aac51e19a22666a85eac90957e88d7aaac26d9a26260a34a17e822747459ec4ab05eab126688862d1d438483f542b13369a6489524a84c4c8ca6292a3ab17aa94eebb)
(k 9 14 0x8a9e2466928b1f61e2bd3150545b4426cc34584967ea4d8df6b323a2b4cd589921329130c61a2c2d536255872d5e8c92cc32626a99f92541438c75a2bb0a115220d3d23b258bb154a11d72b146292514192a7f1d74af53614162aa424b3f74af59a0e289af45ea6c4963a22c536626aaa58a44d92a51255e9254c43164aa58bb351e4243baa426692cc4eee50a55097262a2c3557214b314258a2a452b159b174389b0f145ab48989366aa4ab066ad4a9448335a2b1192a99893116ad13942c662262d5849193163b1752a3d963c4344fa989393c58aa50a53e8a562911106e53f662a913f4c552494c54c4d1528a545a6c4493f45d8aab1a254898b944daa4c68b890c1c689aa2a58a2e4a972cc51687618b12943c52f52b1472b242b7195293609699294ab62c745594a2c5a231593091fa4bd3616264d24a3cd6364c52556d56cd097b1478b454a314aea94559253a54a16aab4daf63a314a5326123245e9269b09fc9517adac6ab668b1a6c4dd8a2a438b364aab15253de31b619fc345fa344c9728a5324ab62852962e53f57213655b14a48a12566afd1114d99255b958622c2ad8a6120a4d58a345fa85848a49259a9ec588fea4a6a9b1fa49517095a084361cd6c6ab66a1d66f7)))))))
(br 123
(br 130
(br 149
(k 9 13 0xf159af45eadcc50b15b93e8f8a127ea7c05193163aa50854793f9d8b30b168a9468a169e13eb129e25d3eb739c241bc37a4d4a24d661431ce4637cbd4e1571f4b84bcec5f0df4f046b452f1f5b891c64fd12eb747429cd1a2a124b8b7529cc14a73b3ced3eb90a94792e23c314ff4f5582c52e5f1562acff4f598b911e50ac4a914262a9424e9eb3639231fab32ad3ecd15d3368e3e4b3498a6c64aea72c55287d28462be56e2945b98af93785499a4758aa5054add9662be50631446a3aa516e8f8cb5098af95591f11f37837c7d5611a8eb9450be56ecb3352e116bd145285014c83ed151d45d743c57a5c98a404c566ad52518a5259b0991abc578a70e6af27e46324d12e52e23684a5438c946489f66a8425d234f84ba7d665eb466a31c4cb4468af425d3e5594ab97e93925e8fd744f957578c87c92552abc3594a19a78ad46b918de9f0da52a7228481668b54948b78aad8ad7)
(br 141
(k 8 13 0x31ca71625b16a6f0bd29cb730cc630cee17a5c9866f4f854b0c619af21172e51725b84fa34539bd86d1a6a241e2c392822daed118e8d1a262a7c5393ec39b89bb4468cf51972a945089f5b862c74cd6386698b4911d4d58b2557892abc4d56a9293b68a7daf23149978c33351919a8e9869ac96be53c6b8566935f61a14a7bc46199249a6acd2d8b519a6bb448e95f9ac964621c1a32f2c50a4d5e2d710ecd18b1d08b26cbe292346b2a93c4fec317a475e2668d1335422f48ebc4cd5aa7e6eb318e40423d1f5e98b255792508f2cd7b013163a2a53909cacc6fa7c94a4a9f1f11f0d14295214ad178accfe284de1f49526a791bca14f8b321c9f62cdd86f9)
(br 143
(k 8 14 0x4b0b6635791d23a5898d6e2f4b72e43e97a27eb5629ed3f3b0f96a816a719198c388f1839f26f5e92306f5e9c466a653e1f2c51232953e27ecd58b44525326896a1a2274e2f91a2cd37af5ae11d5e9a27c98c9f5b84bccc4fccd3781bc564f0b9346b2634bdad8648c30d2f6b59a6c3353e24a26caf99c8d7a13361a54b9908d719a5ca7c4492a26cd730d8a5caf45058a1c64a18a7f1dd865caa67e35ccd18a669ae19d72b526418b5912e314fea9b1b0d662a2c524a648613c58ad7042a867a2b2852a64a184a962b0df2ab15230cb9728a5688af30c9e98a68a95f20d19dc1c7293b68a942a2af9dbe4c6cb)
(k 9 17 0x13d18666c0426c9f8483eb0caf80c8431ce52f4de4f98a0b750b945b8a162be67a14af9102bd13f5e83990abd7ca6c2ac895e8bd4f54f7cade031d1a26393e0c54fcd521448d11863153f355287e94f5b98b1d09f42c25f230cb718aab9fc942ad3e30d213452e4d4e513ed126b092be9b9cb1d52c64599862cd724ec6197a9b6b89f9f33d1fa2f4b3a8c945e8bd2ce92908bd7cc049f859a0692285f2c58e8ada931d8ccbc11ecd2ccd717a549396285b98b33619aef90c52cd9a1be7626c836bcfe4a29272d16320df490e53e59613ee518628596f94d98b3717a284b9728b12bcc72f4c57ccec30d1a1425eb0cb5acd3612e9b5b84ecdf393358b3f8e84d88ba1ae49f84725e8626caf4dd431733facb0c12e9b9fa6f1d2861bcbd4db5e43070d7538c7424cd3145a84a9fc715e98ad74f86b96d6629cc52cc87142788d55c8464fb455e9255259a4750962abd1627c688b524a2d5a2cd3153e13e6f5eb5c4f5195e99a50cb35c85e99ab368d1413d99a7ece116bdaf42160262be45cb96be0fa4f501495495b9aebd2cc99a7eb61af259fc7468a7e4955e0b342b4468b144fe4acd4fc253624a6bcfc9f8616293f8497240462c959a19b35464c56ba7c55dae3e58aaf5583443daf6bea70fe9fadc1ed4ec709b928b907d4daf44957a7cb14c663abc4958e2f49ead5ae35d8a16a68cf49fc944f4fa5098b330b211abd3e942629cd36157688a52e57ab735a7e7723))))
(br 120
(k 9 15 0xc72de7e31e27290d75364289ac4459664fa2e14a7b2c49f63c449392744d6e41d110b79fc4d8e4c51144d96f90d730d0222e4f89f59b0d3230d622268ba6ac329ad1528af44c4e89f1fd273eb0df2b51d22b4d11f283abc599a2c31a21a29b1f55b13a28ab44c44566839f2af4a89391789c64a7987010899fd861fd6ed1528af1d2c309bb0dd2a5093acd87019aaf414a7f27d8606b9bc4dadc4f89f09b5b95e9d37b0c37a964af9838549a248d7a45d92146bd16e48d7ae9a0cb52509b5b9562bc4d93ab7272a28ad2767eab272a28a91f6baa592be62605cd04c355c9453e3e2acc3998505572714b4592be44955e27c3e66645aadae1fcaf26e9f6188b4951726ec352cd622c512a639a29e8ab324b12f48b9a2a59682be82992c4a592861966d10b12f4c3a49a32d0b1252a59fc960e45c18717a6a942b58e45d66c90b38da2620e59a54a596af6024942ce4a186a518655acd8a25ca524eb374cd42ccab629d230cb30fe4faae4b1788b34528c3928f926ec73343a5864658e7ca9413759cd5d28caf62208b61c5c5689fcc4b561be413b41add5a1fc3f96cb74654ac729e5c92313a5ba95d251632bd8989fad42d42f94f3fa95871709aa95862bd1766a7c49ca56189b14b2766acc2dd5a29f2b4fca2c64b71234fd673552b1c1d2214b547aae7e1d29b0b53e9d2a79184c90b351279ea6e9fad56653d515342ccfe4d86b23c7f5bcfc4fdd33552af6031d)
(br 140
(k 9 14 0xb34acad98214d40d7d5b65c5ca2942c714d5893525e1ecb14794d4fb454a5151349ca6846cd493d352f099691f29c8f25c8b052c5d869f256609352944fa0586b38ead49a94a2ae3a12357982284d115ec152cd45998e14b2b2bb232bb374fc74c98485799223b3341854ccd57350b32dd924698620d3e30c8f27d571788b149392796a8a2a299a1545222c58e891abc60b0c91b5e6a2822be6b1312526691cd5ae28252c964e2a2858ec056a0a547c4c5296657d4ed76492323c60abc5793e8fa262e4c38bc4422c856b93e35d5e44d1d14b2747c0556bd18623ec58e860d95450b393a3eab5e91d2f484a3422e475d6384fadc6188325d3f1124610b3148d1a418c3214954bac444d27b2923a2af5a2015e59a06bac54fc7457972305561a3452156e8d21227d7212e60a555eb10ca4a891abe8a23cb935c22d52af55af48e841a9e9a2ac8d2c68e534a6aa31d4f92914f4d0972f68b1d57a3e35d1d97a9656fd025e229f1824bc7d860c360ca41f6474141c20cab9987d32e3e22c7d91c455e1868d252a5324294b716e4bb0e3e2dcc7314c34fc46620af6082ad8259b0e5215e59b0d4a282ab5ebf414acb2ad1e23461aad5f1193857e469b32c4fdac9ba5f5b25e314bd294c19989192e911274ad5e8fb068a244a1186c1a48285833349c0fb5b57c8e82fd13a4cebe11e4fcceb618252ccc4fc8c3e98665c7e8a49c528c12951a10ac555ccea3118e8cb3249ab0c8ea9cad85e992aba3a3c223452534728f354692b8e8659174761abe26e5)
(br 100
(k 8 14 0xfa25587130ab6a827aab6a8539975f72a5b3152829e9a2baa6d7dcb3107f6a98b3d2632d619212433d1ae619972d83931314504c32728b62cf410eab29cc36a95a35c4590ec362cd626f926a0fea526ad79e859a5459898cd58ead66846a9c3fa3ec314e30d6e4b55d599f5ca29447c4c96b0c6b9864e46152be40feab528ab6b82a50f1f0b39b9fd87351668985bc7c9b9fd86e562c445682b4b39acc412b17558710e24a9fd673d6688b9f27107156893916ad7ccc5aa0c32dcab368ab30d4b170c313aab9a92b45c55c9e7af9087569379e95d49e5ab362c24598a92cd4a2cd860a53f91ea924eb36b89387b4be6aa515614f139ab5d7a14ab524e4ac65c5e1227b173e49ba473552a9c12752c5cfeab2369084b97c539567f8bb0daa0d58b9fca912e3fb0c2227f56952c725e0b593cb51e48d1128b173facd9b01)
(br 145
(k 9 17 0x80972a50ad7c966212b309b42adda2fd15e222b768b942132b578849a2b159b3412b5cc24458f93ec055ed51a25e91d22280af43462226e12c54f8fd116d511623a8b4daf54e1ae7b27c1faa598874a92ad314294b142ae63a848858984fae59a8b63831cbd5698a5c9065b062ae53e8d91318b09959ac7ca7e1a262a14629a2734fa6d6e1aaf90b96ac245ea224acf97ecf4888a8cd52b1ab4984b14255821af3524e955e99a2e489af4cd6ac055e8d14a1ae9f14aaf9a84f95f0915f3d7c859a944f96657cd445d4b016682e4cd4d602af6a9132628ba26f972872d047298e2bd17130b76399a18f335289f6ac0427d9a26b01528c726e9f62c263a029e6b2f2829f98c6c2ccc780c745b98e1329b2729ea828b57c4c31cb73f86299b2b5787cb149ab453f097ea84938b322e3a26c8b8985bc4dd2495490d192a943e96f1309298b45475364585b8c69b18a8b89abdf2294af12d5295f270d557c4c5293e26cb327d7ad702949b3faccaf1669f5e9aacd0b72bdf2116a713f6ba6d7a26ccd0f64db5d3e15e334febd2364da7d671d8084dadc5b9bc5996e669fc25dae136d766a7c2cd3645a4e4d4459672b66abe12b5062cc54a2bd1718a578315f2afad96c7e97a142fd6687cabd8a8b8992524a62be5171414958a10ec510ecd8bc7c26d8a5c99a315ae9f0c59ea4aaf8891d3e46ac5c89cfc608a544d1d5e89facd9a7f1726b86ba34a926cfd66a7c8e8d5335426babe0213f5989facdfac109f5cb543f8d72bd2a26cd74f87f27d66cd0de09b4febaf93f866cad5e256fd4fb1612ab)
(br 150
(k 9 15 0x3542bc32d6e2dd8b078eb948e91d5994a9885b9873f1ab3129626fd0c33363a4fc61cd54b01059c9dfa49d4a2348ba3a93a958a234b118e4792b45d3e4ad5e2b4fea566c240c7a7c054a30cd124f097e89ccc48bb2dca15ec36abe429626226e924a68be45b91e578b79f88f5991b4fc042ce02146d72dca589d74c20b14a852adccb68c2411ea55ec045298646d2b57be4425015285e95f51d4b018dace4e0619fc8f2de26e9186f90b7899866b91b44d4b015486890720d374f8a559c241671b44d7a2ce3b0166ad44c54a295862f45ac9c52b36021ae8e94a988d71cb315499b3319a14acd928c3314cd98c5e22062a96575d18b2714a3152b0ff2759b36124e4a91ca4051d95862c25118ba94396bf3107f6287f66852b15461aebd10272b14b6476573f89aac294b31ca44c89a6d6a4249da87114054ab768816ab38ec041c49f102955592b5793524e812c5670908b749a22ae2f1166845a2f5f1f31f19a4d895c054ab51f247e5647452be62eb70d590909959077292b47df2af6593324f09444355f2908748e96ac8474c767f072b698c5c6589b0d54d996f9839fb1f196ad874a2e6e4d4e53f45a9cae99fc4d8697)
(br 155
(k 9 15 0xe503fb057a2e446ba4c572c74305319a9318ea82fd0c32f52a22d5a1167f62be47ea6a2f4608e95e9667f27e3b010a961a4249443b15f218a8b1353947c8a99ab1586b33f84d9aebd26a72b0c9a8d7067a08a2c37cb14cd4fc44335ae628d590830dab3135c474de49cfec57c87f598cd3153f092124254a24ef9629010c51fe26f96a86184394a7f62be5010fe2ae4e234c327d9b099a8182a59ac4c89c85ca0c57c8cb2ce6b091f2037be556c53568231c3546aa94fec19ac4ca09f21aec11833118ea53366b1b7e8c329d1f132558c54082cd9b353552614ee5314b327eaea72c7529fc10152b040a731b067a80b0c55986c57c852b2cab7286194b3504069e8b29d4afd14ac5639bc728cd4da6a14ac72e5fa41c9aa0e7c94b0962a7e3aa11ca25e3a3946898b3518b1d7c849dcb211277cc949398a26d27315f31d8389f23690a4f3d1ae52cd47ca0f2508d7c8ab14e61be446cab3face4e2cca513ec335e6b1d80858b5c4a9a27c9bc30e7e5992e4acb39382963ab3669fc294a326acd928cd142c58ea7e12b5)
(k 8 12 0x1270b94b8cb93c743562616f3f92ba424f2583830cbd93c9626f90b36689fc4e6a2f430df217b1b59c9c35d7aa922ecd9293f1169727c9faf457c5d15e9993ace3b010b39e8cb2ce3a404e912ba48b327cb99e8c327cb380c752e45c95a7cb366c243357a938af1facd959211672709d255fa49daa16727628951fab366cae124c498847ace4b2719a2ccf962c7e2209524f015ea442a64a5a9aa7291d4458ab90978f91124aa91024ce22c54f8d51132529f01262809d35b11192ab6c53fb0c1aa8d5c92a62862cc459c962223c2d51e8d14258d1e7f80b362e45c3163a92a433f17a9f8bd3162ea318a4fd2a4fd7a2b6afa7ed527efd1fa92af437a2e9f8af95b15f25b0f92e49a9facd0d79f9f2c595a2e26ab))))))))
(br 99
(br 125
(br 159
(br 130
(k 8 14 0x2ecb115242c8597d62f50d15482027b47aa5925e854c946897d62cd0be2428a9bd46272fd58ae4246d14047e98b773d915424628a9689eb29468a9146c57c8a924afd588a105f3d8b937ca616a50f64688f5e962d714a2c4a522abd13250b344a9728d458fd0d2a90e28d15291ac50611a8b11aa50a129516b11f8fd2748d334468524e31562af485a94deaf12e378f59c8913a4b914f3791ea18aa4a3244a93a469bd39097859525d9084a9bc4692aaf09d59846aa52a7f11a335157ea6a8f8db0c314a18a90b2a64218a5cc55254842bd425c97a2bd8b5937854bd441abc41962d7115629157e92146ae50206dadb0cd712a5c97b211ea5cc95159a935102808f32518a5c942808952e4a185c554a05d14d06af05f4585d418a4a4b3b22a54d3cf6b917a3db5e469f)
(br 102
(k 8 13 0x274a91d2485ea8aa84578af9aa349292346d0b7e9494950b8a885bf45b542568e94955f090c5468af30d43159aa640fec38ba167e8628af85cb468cd52584949046d252a1ed8a8110b44cc46186f85a862a53459a9a7b28a57a9b0b80a94908af788af42dfa14a4a8cb651534142e020e2a31728d1015194130c8d57a0e2abd0a54961246ca0c95fa24a57c250b0972fc5deab10b141e4a2b46196325848519670b0b328ca9a08a93dc960228248cc50b0479ed5a25567097a848895244feb31661fd5a5d9411ed528f14a5095a8b10b234be2ca2ac9c50a3498aab0b37a8e2ac9)
(k 9 16 0x52986fd3d6530b0fd918832ba7a9faa6a6a6f93c242b8b3116a52bcde1ec52a6a6b20d3f150bd96a022b452b161225b172530b7a850902c32643c4a13e8f156860d544f8a961850974c185d265aa518635d5ac91063888362af62a15e6190152c9c528c13c6530b1531b0ca3d6822f480a92a578c55fb591358487e9eb0b9489f0f512aa517ab99d95e1725114a7d4064e6f8a87e9eb0b0d77ec6c11ac924a98a52a57ac5c6b9ea276af11af5378d79a837cb460a0298994a494960a628d5288d4ec5491af535d9315ba9010a596c24e509f8b92985bd44c89f5284054b27848bd2a636fd0ad7c93219456d543d8ad254c537cb54a1c4c52e427d5e5ca0d7a2f4529aead64c56b2a31e292852ab457a84938adacc25ca4a5251532d061d240ba3f4b97c9f2be5b0b425ea1727aca4939531b13e554af9392f097eac435d32589276484cabcd78a8bb3249f09f58ae45884c91b1551abc4f9325352d4a89745d0b4e8d146b0dca2b4bb15156952f91ae57cd44e9524689d2366ac309f8bac5ea12a9f1354fb5c518f111b154fae4939527888b24e9a91aa38aabd7b211ca7a84551ab92be6a2e49aa84a922a5c9528d11ae56184d612e502366aaf56c553208d84b9451e4e24e9691a5f8bbd56224292a8c9aa7c4d53ec32bd7ae9)))
(br 147
(k 9 16 0x22ab3099598cd529628712d4046494af58b86494b1b14ac18aa8c84a2a80ab22f4fd398305fb59618a530d6626422586bd748648809ed4ab3668a52f466b247e99a5e8cd64d048ca12295093062a8d24a7abe546132454a0c252ab31fa7ca2a2ccad6493252a1c3d4fd8d9353244d4f646a96120992f4a517a52a548da4c6c2952b0911a2f4c9a0b062aa3a79bc539524e99a0ad72c8456ba4cd4c859a54ad22a254a172c84425665db359220268a5480a2a2850134612cd529fc0958ca95fa3f5ca14996c5d0b28ea4896d269b197a90914f4acb42c6122c5f2212c92962aad12a508955296229449612b156b9422a954c909589254054952bf44c5257c91b80896a562abdac898a4b1713158bd4a0a62fd14a4962f0114a06119246aa491a2d7e37151424d5320f6ad2cd924c4a1345015287aa0d49495630966850b34455ca4559a990576820a333a6c25ca25b471028ca134d7aac47296241d9abd74a3c16660a55fa1d22352ac172859a2b356685564274c544950e2b52a455d2e506f21e2a18295acbf4cd4c83ba548f16c454f937a8c8a825ac137a56b27484a91b151324ac8e42732424059a7498622a90a34f91825199afd37a0d7a334fd0e641b941cdca7c84b52a731ea8360a04255fa284b972c8d6208aa34e66190142c9284d4f232bf602c3aca5439ac42128ab0e9292a02cd119454e616d0e2550137a8d4aaf)
(k 9 16 0x20a66c25190a52b4495ea2de5b1ea7396ac41cd63058585e8b166c451999854a96368f10913efd05b4aa472d18a3e66b338881cd3f2b0c92948d27d2a27c4453e8d5188d66cce2a414b91fa95046b162a335fa0a152bf44fb160b498dd3c28c878d8b1294c321e22484315f22436f469870919a3351a335fb1b42cde414224f925d5b09334849ca46dea828b366b2466896a36f982a9433612888a9908e9414b3294a98db0cfe13518b5d528ad315f30910952c145ca660495fab118ae9416de7384c8c174e5a08e52b5f29a9230bd809ea50be60b2124a1354bc260a7e8f996856be643111ea6b9869c8631aca154c6d3f3705354a88dbe5a09f458cd39abe42495219b89c8cd84c942bdf32d9d9395149cd7c4859a15ee5336136f918b9294629bc8ca9e8f22a15a737298a39459e77055c8a920ac552925455ae41482c442e60b15a7a7c394a517a335623351a8b1f87cb148a99a8d37939106a914682a43154fabe6707046d3d465888ad3c9098a4864a4649ac85ca56445d3e2a9f5c8c129f2d09aba53e2c4e947af450d2a58a4229cb174b95864842f6432514a23c39a7ca95e84fd658b2d045d3d5a2369f324bd0b645a952a9089f51c55ae11a54cc4a7ca474cd4a190e519d3150e9548e920456952f94f823c9f54860d261662d654a054a0c3197473a3a9e8f1374b94952a7d632d13f217a8a318a2951a87115469bc8a8bb2cd922a488992b36192d4554a7f27296a6a14a50cd586589110b17acb48da5b1546a3d9b17)))
(br 130
(br 159
(br 145
(k 7 12 0x494234912e450abd6e4fcac0852027f5285b98b1d4c8b75896e5610a549de36b3066aa4950a992b145898ad704ed3d5224492a758ab94f8c921268a0212a5f1fc6f92a94294de99599ec3f8d1314cd1fa62ae4be0a17e98acd062a94b97ecae9e14ab92c62625680a84b30715e93ec557a2c12b3b928c532626bb)
(br 75
(k 7 11 0x2e4d711ac30bb619af210d12e51a1a2bb5bc748091d7a91d4ed095c921292a105d8e82ec84a4c760eb92928ebd5870b1662953e0d11f68ab93d56e0b6a13d43e85b84ae40b6b78eb4676084a7d72fd6b87a9425c90c549ec1bd2a5c8a5468a57ea2d872b1625c8a57e9521ad6e1415cc2c30d425c8fa68ade3a1766f14268ade5b13)
(k 9 15 0x505210c59dc94316772f1162dd77131422a4c53e852973255e92f27d9a1c484bd51b1b10995868c1c6886b509ea59cae3a15f2b1a257c063618a2659a5e8b3529e4849666bb264b5f0fa4e9522dd4230d663450125689a854a2771322a6296e3d5531b162629525b892adcc52a50152cad1e24b3b2ab0b1265bcad5e49435e024e4a97ac6c5064a96a6a1628fa38a0a3d3512a5c941509a2fd97c4ee611f25202186852a64b1b0929a2a522ab78e91584caebe5b0cd2bcc353e368585bc6d0b8085b93b62c542e51a1425c9a33b5b98b1d15e2e5870b838215eab30d1285099da944f926598a52de9eb913e4e8d15288b23452bf429add42c322a74972234a50e24552ac35083b92aa507145c558a2949959abe562dc688b73e92a5cd545e96ee91324752f5283fb4438a749561acc1ed9a2ee3a84b164a2dc4cb4457a545bae457891184cd51976c511623a45d5616619725b8c523576a123aaa8b7478f52730b5082dced2b2ec9cc2d8aa502e4a12da4c27266a2a6b62a8e764588f3a4a09f246a86362949aa5aa15ddce266f08bb591d4967624a618e917ac5284de8b16e504de12ab192cee26172fd314a90b1285fa6289f2856e549b45c8fd3155e30c9f54909244af2e4c35bc56568313a30d32418b32c46291aa54590b0fc8da16b751862986a5226a910b52868a9586b30b34890914f50bd5133e885acd4a2cd86b73f8c52e450946b71f22e4a1256c58e939858a12dd86a50429e31d5289d29572668a127485a5586b33785b835c754b2b1430b0cd3c8a9468318a9294a6c350c6d3f37)))
(br 151
(k 9 15 0x7b0c546676a3162528809ea89d5e168b24a8c8d11f4b92cc83a864363059c664211a66a4cc91a2a5a49413466b1b2322ccf9272969193d666a58e92b8a84e5ea8ecac7c866b0d662034f08f26602c33454b498dd7c858cb90868ac47aaa465a36a70a17a90b6ba7df219aa10e56191b66b25662162268ea85cb3918a5763292bf4494d19d8c334468a8e1665cb43f8619a28d10aa14f8af8a7b9d26731b52cdc24cf1588a9648af186a9186b909aabd3261a862a1f5010909f562f5162d11ae579eaa17c8cd35c9930c4959a46d86c95988ca4afd14992cb48c91361ce5151018ea4a187398cd8c23499a48599434961854d3da31b5296c2754e26a7e98a9f5c885a674919685c860e264af202bd17aa70c335d7a57a548d9135d9194d55ea10d75e95d4cd5ec5029976814f97a46d2653e6ab98a8234995091562abc2bd8abd7c880a428da7458d1b42a844058630cf5216cd50b245791b6ba6566119496a2fd2265264b2d0bb26ac326a859fa62d762657633391134ee3280c54314f5345018ea4a3f63363125629491f5018cccca8935524f95087d292cd6888cd24f980c6d4a6f236292a12cd9a3f499cd5721fab90b366b44e9a285091b513f42cf5199c6449549a89a2c58e81924b53aec8ca6a1f4a129ea222b19314fdaba2e2723)
(k 9 15 0x2132325685a368f0b1050974df0b52837c2df23148d91abc848a52d8de3145296c4698a5c9be2a0a10fea5236925b1fa6f8d87b46e474f0b15c94a51846d1a8b5398a59853a35862345c8a52e566fd14ac54392b1471b5b899c8c4e5f210ab361c6c5096e629864689c99b1b5986296f1d1168d9193b32d1b7cd3cde06ba9d7a143094756f2313a62899274bd538f531552226859398dadd42f91a24a9012168db44fa2549ca36c36b8849ad422644251a7cadd8aa521630ca514a61a14a98daccfe4cc2e63b0b0d10bb098e8799291108d2dcc535cce560c25cb5c3e99a791528d10aa18da941fa5491a7d344c50c342952a18dbe4424e68d8a71f4a13147e98a8dae5160e53ec2445a66a518acd08645a66b965c8d3f371159486f9c837d265a052557399ae9f6888ba7cb5399182171d72ce445a4a3a513335a242d872d09f66987219b8475cb3945468cb67653c48e9e9f07d115466cf3b15262d3d3eb90bb4fa9ec31a20fa5c83ea5c83689429f5498acd1f23151622c4698a6f16e8365abe6707)))
(br 100
(br 122
(k 9 14 0x237370589474d8dd7c8da4f2515223d4612723692a7a3d622a65f2d127518c111a56d065f1524e28d2f8c85199b172572f8a828d6e7795b590a3548a9968a93bd2756cbc569de23d52cd8dc045291b568ad27e8d92b30e2e9b9fcef15d1774d93d9d2a24e5d24ead22e8d5189fa36235198ba4e8f2365364eef5889528477893bbd2ab31251c51e25ddeb11419a84fcf72b3f8b111e7b938b325c25e4e7b77ab59b0912d608975489fa4e6f5994156884c9c1be5a4dc4dcba6f56cfd4623696c5d2714194a121869796cfc8d83ed749784bbd6211ea52c4ad1166195223d625188b0f68f5696c11ec35287d1015292a51cb5660e72d5055a6f236272a525aad4594737978972c48aa7e1bd464bab4979de0bf3f3bd2e12b2f3bc2b6633f37acd9b0b1294647c94a23d2f0927e97a83154688d2943be9e950c1529527d22a2c4a99fa3c1774f1773f3794f05d9b5873f4794177a865a1128d0dea108f96ac44b91ea96689fa3c4267e970613591e49ca0cfd4f37a8c4561646d3f9a84bc252d77a2c9f8fa509153e495a773f47a0d5b13)
(br 102
(k 8 13 0x950f6ad17693c9413f45cb55b0b13b24a4c5875f9f8c34c65a264ad056a5e7f3125f2585c540f68f1461fd4a5492359a564a1167124a4c895d3d37459fc2c6622567b92a3d5b1118646a16478fe16667265de0719aa86622c438a5458a94a0a171521644d0b98cd55a0811c52ab32429a87f9f92177a16ad1deb192c245095a23c2f8afc5459cfcde14231d7d1f1b1462249552942bb9392148c2764b1744445c8bb0d4a1ed2b5988725e839ed5a22ea5285774315a529665dc9cfe4dc2cc95a964b2f097141569be5b3f8593748c2ce4a42e2e2cd867f236237154b4d24551b3da3d522b493a9e84a5499a12a525ea08b385d1411ebd5288f54846cf68f568b9a46af9ec46d2b4159c95df01)
(k 9 14 0x236f91f27d12758a228092778a943da2221c9d23c8b11f0b7cb5c2c50b48eba1ecf941c90bbce63e44aa427b93c24929250a9929f6264442564f011463c50197847c5c8b89cb489897c9e022032f44df325528a9202a512a133529ac53a5603351218090b44c53c85f3256baf447a5e0439365eb312f2692f96a3e0225e899472d23512087176032f036a3d861bd1b135083051120e9fc04f64065e1fca9465874d083d64f625c6f858c1445863c49ac065f2d1e288919525828d4a893a329508d9351e405134483f96c8ca4e6f4aa9447845a554a4bd132554ed75e824f5f53d4611f2753d0f09034c9c8d42d2a29298a350b51837c2e2644cc124e8592792bc5311273fc065ea5089a3c9728cc212a89a3e1212a51a5e7b5391b0f646cad134bd0b458b7c9d5f236399172f12797d3cded756c54928b39792a588969498aa842862e8aa233114697c654a0b198c5c4ac448c8a527e4ba6eb34ac2d8642c618fb3116230d3a5e8fb251175184bd4747b0d4a30d4f1912d528faa18982ccfb25113478a577c64598ef5888f166ef8ca543990e21c77c84fa584711634d9881cca546a3c9a89521e82ef8ca8612e5)))
(br 120
(br 126
(k 8 10 0x455112c431622cd12a5899a1425e94acd9fc8c4c59a0becd30d2e47417e7ecd9bc2c494d1478de465599691518668c2e7e16266caccb42d5f270a59aa7e95891ac461af4476baa58c87b2ec8b1259dab6959bc5792530e7e5b8a898a026f4de172f15e2467cabe4e08b5288b7cd3e6e22437c54ae917230792bc8bae959a4a9416e76264d1858a55d916f99792b2766b08f24c979d96c24e826889761c2c48c71bd852cdc5754a6f1625754a9785a2e7f13)
(br 102
(k 7 11 0x1172f4123459a33f529170b33454a5ecfea22964f1d24e49e421fc68a3468b16521174aaf4619a208d45b162ea5968b124e45d8aa592c1c2bc9aa7d7209f4acb483a4f45167357491726e9f62883a649a98a9f04f9fd2a62a964b110a515a4b54a8b9b8a32b4b10ad3f8c54c50137a965e41c8e91196cdd3e2952741d5e40452c4c5691a4c94b311864993e0bf1d44c50b0d173715a5c8a161a5e7f0b)
(k 9 13 0xfb592670712a8989546d3d2f1012e90b8990b2352b3f142224a7226a1222954694d1f3253eabc41d2a5184ac652526b019789fc2e272d0b780a4e4de161731122e509730b589251024ac918b6bb9a9a3019792f0b64696f4f4dc5b95d346173f89c7449df22dc90a64b125ea5838af8895149cb12943591eb78990b3e45792b6bc4474a263a4b99f95eb71d21f48b8992f10b45cfc74c9d5e9924e4f9279791a24f2f44df222697d7410f49256b31785a962a242484f274a644ee26a51013c9d211f115894b2722a8988aba6228d2028b8359773f4de26b71019382952f139f82951658cfc9f9bc2e3aad21653c96a7e91899724955e12b1513546c2c455aef917225645a35af114f91505ccbc6f8a89f9f32f92c1c4dd1622d2d8ba4b112620df2f22a96d662e25f2d68c2c2473f53d1615d21cde51d274fcb6f99293711b110a36893f45c2e5b1352b149395e25e4fc5d7261a2212797a9497cc5378590b1bd1715a4a88b628a911ead28cfb1302dc2cfa3e4a7c1d16af0c58b8c5465019788bc1d1142d2a15a62cbc45c2e26a513e5891352b0e5a42c97a2653c644dd3f8990b98ab491a16b93a4528ad294d64c499a9e9ba954649cb715e5ccd5d3018e87129c2945b2b4d7012e424c9f2bc8b5cc845295a24c4ca0c2da3e7e11e4c96d5e0a562cfd171305698a6f24ea7a267d96862d3d164bd2757a8c49ca7a2693a77073789fae445abd062e4a7a94a0a9eaf2da562abd)))
(br 140
(k 9 13 0x4fb1462986254e94fc446289527586254579529d3153e811de3bd0a212ef183274a83be4e7b09d1f5dec17aac49392730d2a4ac93bf5622be4230caf1cb07748a3abc29e76ef89af47e861c55ea3d47ab0e6a3bcaf1ca61cbd1310772ba63a1de4f9b4b30ae4f9669512777bd56222b4d186fd0de619394de3b1329a24e5d2668da15ea3bdfab12ba18715a6861a7245e9af52bb1596907267018e95d14937b0dfb2f52a8424e8bc75ea1d31d7289527474d7d863d420ee574c75114f889b44c30b9425de9523a22dfa3f4779752a27cef4ebd56228cc31731d1478992d24f1d3f5628f079358fa424fd4a884bd4fd58a7c4cd3b3da164cd4642d1d89884c744ee12fd58bbd4a971a230c51b464e9988923c24f4d7797547ac612061cb6aaa284fb0e6b115e8af0e999a2e68c44304e99a8c115d5b95ee98ec258a20e9f2126093314d77c25468994d97a942be422e4af35cc39786f22c57b0ca789af62a0c168a9460a82af12f5295ec312257893a8aafa08e949e3b0714a3a53e29c68a95de1872757c44508ba2bdd230caf9a828682e98e94b097284bc8f54c5c4565ec312e49d2d52a2b130e94c515a08989c4e99a8a33a45792777ac69b097a93718630d4b2713b93a8c4195e55d1b182538a551e1268c9c93a8b2377ac41b483a38a3a832757868cec22e22b2d1c3e90e7ad05df131ae5d85e94a6f24e8ec8d4e11648d4eaf35c7d3d6822bca50af6094a6f6187b3052368cbdfa8d)
(br 145
(br 70
(k 8 14 0x90c74314e907b58976d18eb9424258cb43456290c760e8a85d916e50bb22d5a2bc8722d8b1589be489a2a514a535c35d631d25b13aa91b236a73344a99b155c8cd988d72942551352b942553ecd68822e5b130bb4f95ecd6288b0cb5b94e7f236658b945a7dd3112922bc4faa9622de734d5d205d9173f56c4ca4a6ae98a8a127e4f95ead03faec8b56c4c50ac456a9268a543f93e20d6e58ba5ca4d445852a2c2669e9f9fd771316e22c734fba58a294b10e6458955da7c22e92af66c2449e2a848514a788ae56206a508fb4f4259a1f49aa82a18984452aaf14f29e22b93345c9413e8cd3e43e90e66d0543131626688b2ee2709aa8a2c451d42488a12cd142474fb1368877c4c978ae94e68ae47d77ac44d5425494a4fb3662fd)
(k 9 16 0x3351320e89d543f5325299b0111d176cd176e54cba48e8939af1d11d4455acd4c82127f56b354a58d7c5d8d70d756c4c728ad8eba43f55acd4c880b3513528fd58cfc1f473849ae528ad8a90117309153116691141c989313e87374c25ca197377ea7c44ccd4c8cd11634622e5172fd588a72033325ad110e89a2c45666cb52bbc8a9fa3947795e5d1771307356909205cae98e8395968744df219afd1cb090ba07d84b95d266c747e887629caf94f909074c245790f1356c543e62610e44df23a4879aab612e502a95f2790a260e66d155d22be2a0b73eba5ca62c748491d978872be26fd09f26e1bc9f62c761249e2a27d15314d12bcbb7eb35321273be2a9ac044d60298bf4394cd8489a96f018a94f4c5097ea7c7e88b2ee02293012e8bb1fa8b8990126f090de425013f53e424fe6149d9b1d22a3f52d1764ce031d22a5263a5d21e5e1fc8726ae510f15474b0a62fd89be54a1df1d08b8e8af7c8b724eaf84b941cb3784832c8baac4d5e505310959ca2d1b77bf562a1))
(br 150
(br 75
(k 8 14 0xcd45c4459a7aaa4848909a3099a88bbd4d77c87322ef51353ab349bb5e3a0e939c24216691e66ecd26ed788ab43e9a24e839c842ee3ae913f5dc4d5a72851c2c1f67f13085a865249df309216525377c93f89c5deab71137e885a26a12a489a748d7a9ca28445a16b321688aa59ac30b708f27e127556911669134a91d44c42d1347b0dca49c4242eb0e7f0b047b0e7f1321642d3e217494ad1347c5deab11093467685823e17318b9314dcef10b3bd5a68a8c52461c1e2a3be1242dfa88a56b2073a4c5c3e4f58ba1239472a3e167ea848582fcc423c9f85bd62e4dc93d2612ad03dc760e8493788b4484a22425fa95588a1216ad10b49cef50893ac55a4d465c9cef68c244dc468ff2b68c4415b0930c56b463b0166856d3b2d97647dbc55e1268bbc3d47a92a569430bac8a1404d19a83f542c345cd18ecfe26a5)
(k 9 16 0x3d4629eb0b1ca1de732be421f6263d4e574c74909d23a5ca9f059ca5eac30899d20e65da2aef519f428d12838a38aabe3a3d4e54f84aa6a23d278ab34ad90944d0b9f96612e2af561a042a4bb4c62603a66ac31774189bd489bf49399a335135dc251218b0921327608cd3a4e5838418decd3a4898831bc8f66b0c27ea79be264a5d2b78aa347ea2a2bdca2029bcbc9093751adcc37abe423cb73999a255fa7288ba1641a6ef97aac44059a455019787f1170b116f58988bbe5151870122e84ac432e1247602cdaf90b10957ac415f2b84a02cd0c380cbc22a871827f23e9e2bc11b15609fc8f9fc4cb61498abe427f0b8aa544560e24e53d771d26b1580cbca7a7e53e4e4ed3f23a619174f8a82b4ff4f5dc4c2447f1cc8b8391d2c298a93158490b14f8ebbe02cd3790b2c48bcbc45e5e22c5b9fe273907f89c9c4f8fe80b366ea5))
(k 8 14 0x11315a2b54a4fc242164fa648d256a584b342671749c528df137c8f9043ab53210ead5887346927aed0493d347c88d4394a3a53f3584b94535f223690be62e11b7c9bc4a539529fe2645cb727cc32828bb161630c8d11aa522690be47c94a7f2425654a2b45d53562ef29a3366a8da429f84bd4959f2588334df278593509f98ac4a089f9ab36360fa52a62f90629eab73f93f18af937d0422c97a9d4b3589bf48d8d17e846d398999aa51ea898f5395d2b73f8669ca7aac458899c043fc259aa50f5394963987a9f4a558884b94f51ce42b7778c51f42368b5698ad7334245823d64246e26424f5395d2b716e8599ac31014e6362573f46e26424a4bf49166a94de0ba9cc6c399ae10b017a9cb211ea728e585873272a57eac47a8cb46d0772ba49a9093f54a14b0962b353f1d))))))))
(br 87
(br 119
(k 9 15 0x42c9ca4e44c4fa8e2a49d9b1b32c89a368b21217a66c6e2a89d7c85a2684846d6701197153e64e4050914690c556e5b0b785a028490b4ce2a4848acce0e4eccb93a0c284cb2e84494309102f5669aa14309102f55890b4f880a2685b35263d4cb5ba5c8e8b9494e59085c9432195820deb158f9211ea948d590d5e260ee9532cbd3145092a0f24ac5596285829912a7a8b97293d4758b0922a31612254a380ad64eab0cd83866c1c3360e8b6a91320284b3484a260bb0966a0d4a146899f4314a560c256e20c5652133617470938d9962d880af5072719a485264f90b19b3b41c1c8087cd7642898734550b22a5b17a304f94545ecfe168351add6a1ea47eb29aa22cb26a8eb344590166976254cd24e8765a9441d9641d163356ad523e47d119e8e53d4b590a26b74b884a55210c5848b54267e56521a3c2c4556b1f27e2d48babc4c80a2213a52b2cc123ac58486298309405135ac9d572d0d59985ac7c458b63552b3317655c9ece1278e93349deb09055c9d8247d274cd2efd5893325c84c6d1f14a8a8cb5a8cb41852aeccb4b957279e8305ca7a897305159aa34b124e85a0ed5908396223d6825d97a20d412d5ab57141abc6c55e823068f2789c645e8d52f536558f5458b78a895336021425e98a5a9cc809322f56a5b16a44532cb16aab93862a3480a4266a8480a0e830fa12ad52f4cd8096c3360283a2c2344bb54f210141d82d52021f60ebd4a8c12dd075890766a6c25af9838a08976a9e4a0b36022dc43c9c116992b9594f96e1f34f3d450d650f678ab2e662dca73342dd27aa86097b3da799a7d31449c9533602b51fa254cd80a863723)
(br 147
(br 125
(k 9 15 0x30c4566a8d182990fd618fd60ac4535fa0832b2738aa334d609355350b62878cd48ad3480c2d9aa5060a64c38a8bb305ea1153a69a8d0ab234519be7e9966c842acb1295763a44ba2a52bf5864d4a56289fc54b1202a51417e846ba446d262b3566aa44a89562982254e90954ba2a1029560ca444a2b35619154fc8ab0c3f52ac14c8e908ca45d2c3046c55194a915465d2c1528a53042ecb990c1c9f94a12a775dc2562e512a1fa950954056a6294949447a559b35408a0a6aad25efd1ca282957eb04728957eb0d3223280cbc21d2278b14849d2509e280b34464532025b3b8fe37b0d4ab3162142952c5ca115509754a49480cd41c5664acf480a955a0a4a7aa54ac544b53d4ab94589564fd2652bd5822029292d405254aad42c64a564accb4acc948acf52ae5619592133d27a0a1acd353d4ab0c9e93d95a2aa562be4928a0a54a0b352fa4856496498df2504b3b8b328cde41927218394912f789d335494729262ab3f9ac86164bd2527f3d13f27ecd96a4a1d33f9ac2e0224ac51f2711e28094d7ca8216c8da4c48cb683202608676286929ef938cac16d2616cdeb3ac838aac46a827ca4c534ce2da0c629f273b3a548086f5985cd85550f92352a2358b491f246a6aa0c06ce26a8d0e659d0439be67aa3186234e2166952244192651ae68228c95a7e671c602cd03ca5489234de2552b3985588d37d9c51cfd0650c4a8fa5c9e4a29ae4a9473f49c862a234a08a0bf69a952c448d22529cb3d2822969ae90a3454c12cc83a2a93a091511a5552a6f24e9a274950ee8d91c8424dca0e5609128148ca53b86f141534b69359cbe32bd)
(br 85
(k 8 12 0x1111fa88af4448896b982426472124a7a888af52a4953d62be42d4cd8a88ac855218b4130d110ce4189537c057a445130c37e89588c65ca3d491cf44a8b51fb41629eb131125092b017cd9c89a1212a66aa4f924a5aaf60244c4b5424b63e62d2555142aac06173f24a88a0266923898fd4067e1e2cd356422470910991c4c505099191360c65ca20333113485132511e4a889c450144b0d7a525014f45ec9492bc5231aa7a97a62a43417c9dc8a9094567a1f28a8c5888c584cb6b24645652a40c251158888d564240511454bd106956687cc2462c448892a90c66662646ac84b133490962e52026297248512bd0c5222bd44866c244093546ad52e0c53361288d554a4d5118aa542557a5043c64a7962be4b72b)
(k 9 18 0x27f0b1ea3061280cac4fd2541dd2146254b642d073f80af49592e25c3992b4fd06c185a0ee51014942b4a131c4e3616e5ec953f8582dc4d2195be45190917b012d8cd0d52dc265642416d02498df018d89325c6f85acc6a852cace512b5bbe4fa21695976f9848c12951512b8aaa485a56b31594aa024ae7af9618bb32c2959659885977494f5f30901aa7e9072ed65134ad2501859764ac74b9596c34b84051a9704bb0612b110b4a9d20b685cfc2959a74cae02bd1132c61683b948482da3abd8083a4cd5e94b01958bd296361bc9785acc0c12c52a509670b1632ba485e92ab1928bd80be56b2d2029e8e6598668cd5e8cd59c04b62f4f910153daa6696ab38d82dd5af905692b495561225682e5101568cd2544a98daab3292809721f5674a8f91aa5ec854e1114a8fd3d626809f46292b0917aa73ba34729133049ea265d7c84f4c64abe4e52cd322032144d6e3e43bb9562a15d84a8589aa95318d53bc845a9062d4c63bb95972311b2edaa30c8d9766f2028dad57a1eab1176bd16684895166975d89748d96d5909674545092cb30a724695468d52952ebb242748c16189748daa1433d0eee952b2dca1fabd354a6a945e987112c5212828e830d4a831ca9788ba4305aa51e2257e831395c646291541c8e8a38ac057a14ab30a0a3ab380af4f95a8a914ab33e64a26ac324652af46693214980d057a61acc254c3a488ac4d8a92be63631447566cd22a7e966c30cd7e8b580874c7474b0d4a53cb5106c38aaf4928b54554225a8aa7a955e888a2a9ea54619271362be6562f42aa935ed042559a99074a0d7a25c6f59ad417a7cc4d8a2cc41af5d22ce02c38588aa642662a7eaa596f1)))
(br 131
(br 159
(k 9 13 0x8b16e2dd258294116f2578aec316728a99a23b39217151394545eb353685cb56a12522b6b62a2c8a892a42bd66a6c3a5865c98a1732166c2e0a15990a4a94921496d68b789bc2f56e20a17af1416d6a9459214544e5153356b2d101504b59d838c5521b5a67051215ebc5364542f4cd80852b04c3335432d282b0a02748c3aac14749214b57a2c4c32f59af185a0c8496a2d46f6a96e1aa2e60b21474335528e866cb466bc45cc16436b4589f204f11029b20a174813947e2e53e8d1cab75d90512119b2d47516b51f27885d2860a74b0c45450c14e961d0616971f22955912e669be0a1f2c5153059482b5e274af4264b1235762ed7ae51862ed7a50854af573050a2ba57a2e60acd9089f30c12abd18721a6a53430de282bd468bd1d34d41482d053e61b1412ac3ac99a948bd17acd90c2e2a0b1669413e57a9b0c332aa44094a4988139478be4bd37b164afb)
(k 9 14 0x4c986b52b448cfb5da94618bb0df053c5233ed4acd1054662a22d0b2ee5ad520a2468b42cbb232b1bee5a4ec831bca1bee2a495154148286b9c4df19233231432a60a8aa32fb99af427a62ca51f48e0a0fac55164a84884c8c4060a929395a88292f5ace45ebc4de4ed1f4b9f76316a548c385d5e5a3552527a918b792c1441450cf646494a5222bd7db1666f920a294116815a906bd8c897037a8e322d4971be0b638e8a0ced4347d2f0971bd579dc642f676fb8a825eaf238488b226a125cfb1421856a22c52ce5153788ead52e7dd8ca09164e4975ad5e5a4b4196b78ac148288aced7a6ac64968cb44465c560a2f54142432d3e6acee32830c52c45e973054d919314a94588b14b3920aa96590528b1942482a12a15dc8c7c97614246aed3258905495192b3155e91952bee66e528e1164e4c7434b8a0a0a88d0d2f7d82368abd355410bda2bec7288d6ac26460a3a2d1ac30cd78c941272f51d16b50cd16a829e29b4645a98613f0566c2e5e6f030d414faec354cd4393e8ba19050e961cb44653d45d068e970c319a871867297a669dc669625ea2caca229fa1beec647c4b5174705568b2d85851616b530e3e832b2a08cb1864b50566976505969f8f8f14650516a35485b358684cb68e9704fd156a46682354cd84c8eae17a4ac145696a0614556a9b22a54bed7ad7222918aaa84bb09f13e8354b2c97a6e0a2c45484b4d91a37af5f6cd12525d6a2dc235f6bb729234b496c65aa26c8d48c5891afb66c266721))
(br 107
(br 159
(k 9 13 0x95c245b9155ec0484a2a48626ab08d2f4b76085e94ab580866c74f92c6122c4a922cab156bd89cb417a6293655be62a22a79115236b52ad7a95156cd8089b18aab0994d956cd84c8c4a87d9e855c96264f4b946c7cc4dfa33602f126a2129f7e96e27c38a2d1a11a5b1e246a82ab09b91a3622cab95a7c959234d82dcad16102275e32512b38c2556f9628972ac91a7648e3612e8b2ae569f14ab36681c5172b2831b0b54dc8c8da46a082362b2b46d169288aa2c919018aa6d6a5b0a0c4d252d85aa4b234d9168322a90a26404e9202715a8cd4ad1348e4aab5ec14116cd5e85288b5eb35fa0e28099abd13e116cd5ec6c25e9906d22536bd66c860a07158bd4fd09f82ae44f9257cb14264b190b36122341c5f2c50a9a091acd182549f2a50a39aa0a20c7128c284832e87cd844092691d24e30562a7c0e34911a38c05411827e85d628b5404e3594a8fd1744b523a49c60a1c438c05416684fd653590af62afb)
(k 9 16 0x66c14990fd8da944748d8b597a272d8085994f91c6e0a4641bd670510514b2f8dbedfa3ed0b1054fc7e2abd089a5ea56288a91388cb5233ed9a1e25aa95662d4469233ed5b151f6fd0fd2362a2171548eae55e37052124451b7da0a237053ed4a416461f638a54858ab3eec68d8e3051567da8e2ac524624b0b97888d3523283158fb353e22c80ad4fb1f6fd13d465015a92fb1c5491956455f7332461bd2382891c156a7dc6d7b3508b2d62a84896a0a7325a82a2d2e2344b57b05163099188494d9685d09f829c62a8b5583a4cd3143f52a62d0557114646099a2543351ab988bee6611512ac122a6094a8ba7bee372b08ea7d6a0972ea7c951234f9669d8284c962f5162b5609230a991a64b1115559624447a97292c153f1f1015a9e2454b382a46246997dcbd9a2468aaac2b68aa472f80ad416b579183c90655d5e2b053ed7b211155290b47d2e3d6460de953d5f64b5151334a84ad3e4aab12f96a428abec405259786f2ae3e4553d090a0e1701abc157a47c97c5442e0a7888ac151684d5c26cab9181bc4f19d2b157dccd8af9))
(br 143
(br 91
(k 8 11 0x454b13a4454e625c836193365c141773f4545d9965ca5e0b211fa7a88d256cb22a4b88325e569fb0e0aa92464955644dfa20cab85899c8c958891c4830deb94fc544d9769189b42d061e31d0bb4cd12225734155cfe0abd041cfd2d46616466224541369720e7e8aba447596a1115998fab982b94295425a88927e9ea9ea10c238942c582878c54b128cb1a5a9585da84c54967e196a13152599c163a415154f431c6c8d97655a173f8991322b230b185cb4959769093f8dc15eaf9)
(br 75
(k 8 13 0x858d54d8d546cfc5d9056589fc15aa7d09560996465fa888a927c6f1427c97214c634aaec4fb34438de061548e2830e24694d3ecb82ccc6685098c3f5429f1113c4e27eacd761d2a9056953413c62a0e25382a7d96992262349da04cd09555b2e0a2c4f927ee5132b327e16b513e27dea1f26f1665760911294b310ea966bec88874b961612a525f27281c5f3570b73f7ac2e5a1fa9aa173f7d859d8c4482ea54895d9358581c66a9f6587395d5c0c6955d854a2495558952a49f65ccc394a9242952e8fd42d352953e28485a547137cfe0a4ac72c2c5da16f5242255ca22b354f967634ce32c3)
(k 9 15 0x1729f20c4a9361f4509ea9912a5c9057aa7d762c49f65c8c2847e91548d9a954c8254b991c144a8b94fc54f95aaac8587ccb56a304b38c85ebe5e227e9b9193f27ea927ebd5583e4b3829bcb507abe4de5aa345a8e591982494b57cac4919061663567e495f30537af48585b176f92cc7c9666f828f92cde244492bf64699036c167eab33d1c3c41565d974d5379322ed8618a16d86a912abb335f7059f86094af50e58ebf460a4648d567dc4437a6a30c74aeccd4485d2554952a463f462c74f57cc166625a78c2c176bd18ad5378cd4ca4b0510b8c85d9bc52912ab82d8c415667cc6e8e0bb4f88366957051722ee467d1e226e46335569901c69a3ca260a3e5420ba39c150b4187ea221528982d3427c2925d54a260b3f1ea8284abd65af955b0eae772322ac88b0e0a2ac46bee2a2ecfb55e4646455c14fb10612a50861444a6c3558c57dc548a8cbabc8d3e0b91f6955d89f66c14559f68c87db347d91abb5484159aab3ed3f15232c19085dc1482c8c27cc3b1bed6622a999871911144d7627d9723099c8d1565891a54891326f5dc148a94a62915b1bedca1870b32c44d76454c513efd65c8c85a3642d864cc5098b156588f11a890fd4491ec5255770512a569962958af1096d8d863f4c518a8abd666ab0998794ce2b6762bedf287)))
(k 0 0 0x0))))))
(br 119
(br 93
(k 9 15 0x5bc543f8de4b96211a3ecfd6ef50b749c90c5c3796f137abe45c84cccd277a91b10223d12bd66c048ba0e4b84096cb31fc9f0f9224b38b8f919a892ce4e6f226938892859a974c840a5d6222a8ea7b331121f52f215bc2458d217aa1222af58f892a2aad22a950b123481848c588ae49aa8ef5939153f4b9242424c193bd626ab0848c53963a7aa8d135b899c050944c8b9274059a899bd4a1f31741c80af41754241e02a509b908f94244690244c75461eb411eb1d89add6a3d4b1a76cd0b5848ad2d51f4d9ea15729ab48ead626b7212536669da3e4746f2d64e8b8952843da3af589a952e0f54f4fe294f556521b1c5c4a8ad31495528ad2f4f52967b27088ab52e26a8d475ea0c5849148ebd54b1355cb445d2f8e91d4091d4244abd66a8884cd138ea8499ad428dfa3961212f338e9ea1eb5789a356e1eb1f1ca469fb1314746a228ec9d5625c5b8b746927559274bbf429a7d848ab7e8975bbd56216a9b0396228d16c6f3e937135e8b116e4f962b513e53a344cd4745d462671d3f65e8983ca9ca3939bc8996329e4eab1099d8b123b3d999652c49ec754d93a5d4b19090a22e54d84b62ef924a96c048da4f115291b4b4c517a62be4112a507b5392e7d88b96264f4589f438890a5cfa25d2b2d052a567a12b19468a111b312635f276a3c648ca622667b413eb9455837a94ab9ea26c58493d29e9ecb427b278ba370114f1ce2e1a64e1564bc5ca6a7b274a83b94d4bc9d63091292529ac251a2c4496135f5067a1428d182174c12852f4196c4dea06fa0cfc2d65a971422ccb61debe294a1379171419fc4c3d89528683274bc244b54245cb649d17378a0c9d174bc059ac9)
(br 81
(k 8 15 0x93b349919abd2369f22623b334d86f8da9c2367d8a868a6e3a849eab71177a9178484bbd42f56f158984551d5cc2d139f8355838b0bd2e62a3f6124c8b98e85cc450962d8e4eab1ca668b93351d6a884a3ae5182f55b8f51eaf91274ce3a8582f56f1d8dc044292e938a566c256a42d091725ea22304c584c9d573704059abd0cd80a9466a7d6a216d54b88f909476664fe269b0f5468b34563a7c87abe56b1b1ca629093d45e9a29b2af135a8b53d52f0b5b8f51f28ec7c084b46928e91562a94f5b190f0b27f13050be4d56097a3463a445096285a9a2c12f45290ec589c9d572d27a4ccfa8e84bccdfa3942351d7288db954ab7093c76128384292f0949d4ab56889749c8d11525288b951ab7049cfb410fb4d7aac425b0b46d335ba943e9fa98a2629d1b4cdea282ab93b55820fd99cc51d2371308f55c9d7b19)
(br 141
(k 8 12 0x8b045a1daac126e2c4d522d0ecd0fe14a7f8b88ea7ad52f4ce17a529fe4e080cdd3e6766ad44899a3d480b362e14a84cdc8493d7ac5c1eb01979099ec9cfe1ea22d9b0144493845ab48e66c250ec91162c48b9184dc8d7a0e6458fd2c646b91236a92352b0542354bd22639a945e8fe294f9399bc7a8d52f4a580c8d6a0f67f0a94e5ea8b57c2464e203273f8939eb0124e0f73da7abf09399bc888a5808a6a7b017ac8d92a71128a89b918c55088e9f25ea6d6a3951318b09226588859ebd59230462be47cb2423a7adbc4057a6898b4f918f513752c75095a8f51830964cf4183095a923305ca7ac84e6b7)
(k 9 17 0x8ea12294d519b1d8393785ad484b2442d15529721de121de26ab1ea5889b42daa40509648d11418aae45aa8268c744dc24a08e54259268c4d564750905b5a9ca7a872b4472d0572172e53d48ead43961709202d14dc84859fa4ac7aa3b0b26e12b144d6e970d5286460836a96319608d52c4a523a7ac8d6a232f510709648a52c4c916245d6a8f1421e4b18ca7c21515336461fab9335095090964a1d9608cb54b15c8f5649ec1ea8e9fb1958919425929b13b84909475153f4d64748cbf5154dadc8a8c98484554b313d45690f09474202a55b845e3280a9480b5572475095696a6f9e8405aab9474324995ac243e55a2d5322e5aaf590852bd5070a0a1dea2d63b013f45bd6791a5b1516e08752cb4c95696b09ac884a6480b5484a02a51013d5159184d8f3236aae43560284ad59acb4bccc0d550b04b5324e61213992ec9958354978cb043944ee12f54b8f5424e6c93d8b5324588b1334d5b1884b24cd2da5d662b48aad45296a7304253252c556a8f08cccd093d87939422e68a13199e923aca957248cd507b918d145e5aa53255a3344059ad53243d50990868c259a935aa5d9614a6a8d156d2484b140b1d055a9118aa50f960bd62a324c1196608d15ea448ea2ea521e0218a64dec629925b08764a9a8e8b52b443b16836384cf4325ca305eb2117a62c4c90864c242c58264bd47ea2284ae4ae29c7ac5cd1426921ca84ae63a2d45668709344849097ab247294384ae4b615b150f5a0a3b01119345ca8ec441ad826486916a56d0490c759709b1a5d5727))))
(br 107
(br 141
(br 125
(k 8 15 0xc92c464962a9162d11154148ba78fd415214d65e19a82a3c2d62a679faf43f4a52c58220b2f64882cbd7aa7066b265e3267e304a51254548193a6ac92c48a9012c59a455828d19252b162e2243251e314fea55487eb04b10ee3fa7e20b3f3da95a2a314e68897a9d7a4bc87548a722a688b52c57a8f399172d44ad3f45d2aa5242a93fb0ca49052f64258cf12a66a2e4b50e6bd11651b162e10531482cd4e75b11252dbe5e1057eae482b14222a562c5c4458a7ea0ad120a8a8fd4147ec54e6bda7882b144566a82ad44d4a122a8d26aacc158a26b055c91526a52c157a8b0a93f5724548d62a8e7e9f)
(br 145
(k 7 10 0x99234d658826602bd2a67eb703baf5054853597858b44a92f45497a7f9fa6c2f4c9119a4a6b059785ba6c82a027b9f880a429e94f82b244a96a888b553e0abd3facc5491a8894f8282d66b0562884d449acbd1710590a6b5722e405112a30568d3ce69f)
(br 155
(k 9 13 0x1172a42a482af482b44feb71053f92f1095a8c97ac5ce6a705ea24ce4d482a24809fa829fe7e9b0b5415a2404fd5485f16a64911629fe2ea31826494a19a7ea0a6f5e8c1182c908d438873fa9546414414fd97ae4c120a41482cbe6ac90febd53882942b90f19f93960ad4a910a78a7e3f8f1214dea561a2c668a57e852bf5e227a80af428c8b2b9114d50e424decd64892a5a8ec048e93233593095a9494fc4bcce278b52f8a72e48b37837af4c9222c33f830cfe3f146b79fa14438decd1412c63e9f88b378a53245293ac33fbc60ab317a628a52dcbd2ccb917a528e60e6bd4299a790a3448518c545b454a8d829110a59591d9f846ae66afd0b94493511a45946d1528d128d67057882160ab3314669627318a10b05314b952a2d421ac8ea0a9aa2c9a8f126b3d829190ff3551acc74892d651d8088517b393c4669e226c8d42a2c2f8d6a382a956a9f)
(k 9 13 0x5ea6c64acc9fadc264a527ec9599524149920aa568a8c105528f5415934948429e0b35978bd20aa50c52ccbec99fa2c5a9175297a27e8b0812a5471710153caeb3649fc508cd31466c05e250452d3d3f0b95254a59a7ed18285c8a5454a0cfe028126a7b1358a92f45d35529019fa2c344a54fe0a27ea5809fd6a9f20a26c6487782ace3e14f4fd865296eb50b314a50cfd6f0513f84a024964253d3f82b24fe1a2b52c482af4c920ab74785a9a32f53c52901425933f22e2d4f10b597a7f0568882b456216aa92031764a8c828b55e85f20a7f5285a97ca08f629e952b9fd92b323e20ab3a7847d3e2e3247ebc43e8b55057a214f168c167eb7b996c5b89ca2a8b3354a424335670109f9a8b78b92745d7b150a3a5e93af6032d5a8fd3d468a344fad468a8ea50fd97af63233453936951868b22ebd1ea6694f3361227b270cd33cbe02b3648cd4845bc5c4d53e30cb76889e99b4f59bf5e21925c9865bc8429e8b5ca7c5c9865b846d3c2dcc3a79fd4ad114a47c525fb4f8aaf427a7f8f8264cf355265e3f4454f11ea85b48852567a14afd19d7349a7ace0a6f))))
(br 147
(k 9 14 0x2c48a97ab502c592f94786099296a0d3785adc344bd3e52121295378fd1fac30ad7c952212f518247c552ac90c17aac47ca3212ac123e2abd7da9c52830de22bf154444552b0964cac7e88abe54a12b3da548ac859261bed4e17a68ba480a2b210ad454b5909d30b0de3e4a52dcad6e3a4a512a10b80a5480a757a404cd3a54ab50cd52bc42b6423e4404de7b0b72b42d2a40484cac88a02849ed0b66b25667f0c161842572212969c592ab0fb14a88cb55f8a941445fac39584a8fd5c91f2028f66aac4ad3f8a84b4ba957eb0d5227aad15658bd47db041f73d8a913255fac37c8fb21252840a544692ab97e89511b352c59a405095aaada22825896c424b12dcad0b22a849113f50b8f8fd19a7137aad669702d62a80cfd52314c97c85b93c14ab580cfda22c45aa94b70b516cf6c95988f27e22b418ba54314b5479019faa44e95a22e5f2128f62be4a68cd3f44451ac59891d529099f847b15f2d15582033f6682acfe2ac922aa923219ab184b44849ea8a85694b156090927f1562be44b54a336021928918aa5305ea182c9182548c140a362a1eac124ac57cc5df6a3)
(br 153
(k 8 15 0x3456a60a943362a4be4245488a2aad7cb2419afb478debd29c20d520e97897c8f1f26f529075ab0c8b9f2a7888d3c09eb14d3153e52a2f5d250480c759b1747866c24315f3174567eab055c5496c44a0a6a88c66ae9f062aa452b445c98a9f8c8b708ec5cd1528a54548b4fae445cd15293e45d152dc9f7cb15e21165f2c4405a2a5109475a2b714d5060e20e2a9f5a9071118fc851708b4555a45dea21cb762be59218af91f25f066aa592405195a846c449ebe58a8f19a4458a9f11711252b46220c2c90f15062223a618ab15f31f5593f4848ca22d11ea8a98262be44544554a88bf5724647ca6b1526a7cc458a9f7da8c7c91941d1e474609722e55664987159f9113f430dfa88aa433622d107a95b1564986f98f91d16a55b0c5296a234a514a9aab62a1f7357eae42e51a45511548f17eb353e97)
(k 9 15 0x113135346320f99bc16424d4f98acbc20ad12cd36484f912d82b45571f0d15a9052d491c24d158854ad491c259212b84915212cda0b2484ac566212b30954056a84b244748d829f647612b92121629ac259a405098e91d44dfa0f6b50b16687b2051d5a9c45a9728d172fd82b455625626afb4ae428fc14598e9549073ec21cad2b1525655c4d86264839ea80ad480a0ad12e4415a2425055ccac4049520a8e8e2d14d56a4d447e0afd5c9ec8fa46ab0f5173059087d2848325482ae62afb4f88aa94f124292c142e53e55c5c508414ff153c54a3f5522849aad4a920a78a9452952c94190514afd4bc4c454a96192d16b1d4953e4752e19a4b56a78a7c6299a476022f4c57caae2f6b08ea82ab7e92d14a2acc37c992f18a84fcdcb50b94fa5c46913335fa1f33d44ccd62aac46827aad8ac98483f54a97115af95f186973888ea94977eacc2348ab156a4dd7a08138a5d729f17727ce2294cd24abd23ad113eb97e8669e28aa3caca7d8aab82cac2f6428a882953214549e8b52f6424051566c5d562128ba2a2d51582b14909210409c6571582ae44049ac164240495c1449a6b218aaf53efb4585894ad1068a34f92c65aa10b78a896cd422b354f96f1d8089716f1522e345624fb3612b50a56886688f57d1ad15889f23a26d624ed3ed15a8fd5c89da7d8a0c24850ad15bc1444c7a98b177c91303dad59b2180921828a945c25ca0d7d662830154ad44062e236d68b8a87cd6d1307f234c545c5e12c916b3460a19b41062a3c9f8ac246494162be62e24295192f925aa924296a0ad189aac18af9848b13e62e0cd64a6c32484a7d6a4159b352a6423347cb144688d549f2a518a4690218a46c5d2a7c880a82cd23552c91fa9a9414d58a9f8abed473f))))
(br 91
(br 147
(br 63
(k 8 15 0xc53f462c5c629fad11fa2ecab62be45698a3e542e50b316ad18486291d3e50b68cb468bc54aa314214a8f286021ea5698b1d2947ab2566474b52946294a5ac24fd6888e96a51c057a474fd1868e8ad2d432d02a1a08989f48764c25ca22a3d62f231922b4a1969173143ca84a791aec8b89ba84e6324bb2b7ccf4629153f4f554852ad4949e288b144ad1a6290b9fa22fd6881f602b524a8a94aab15652bc57a42d252164acd65dbd45e90e7aaac7e8c57acdd230a3559258dbc5f3130f93c4c94551d56892c24c35a8b55e827ac93e9a22aa993e48d5686b1cc9ba1d430930dca0bb7cc8c558a18f972ab4a15d997417ac847a9ca295153d415985cde3ae5509090a172aeccb9182961629612e514ad12f56a344cb14a8ac2de2e9)
(k 9 14 0x96956d13e4789069185296a3c58ad155c5c39cac648c951acc42cc90bd5c98aab518294d6d11a2618609d4b132612b31e2b94b85aa4cbb1ea14ad15a82948d62af462b4556a31662cc74972e5a08e55aa2e14b1d394fd68a5cbf3f02d5a26b4b8d1404f91f26b5d8689412357a1ddf2bb89872aedd21eb41474b328246a3a8baf48488d505fa304b314b0941e3ad118a29c775d8a144e36f951889aecbd1095da16e50d128e165593c1ce7a2f4d151868a8c8abc61614ad12f5564b489d0444d1b2310e89be577174ac1e264c2d46b3a7889922bb0f52b435976a17c8a12e5ca1ca5a94aab2ec5c94a6b6885b30cb93d566971f25e94114b2d14ab5688a132566a39f9bc0a17c9bc394778592d1631995a0ce6324689414b5f2ab5d8bd344f90ab5e8a0bd478956c57c86297a52bc452aada2772769b87cc6d0b37acd463f465986a0c54f515a284ad8a96a226b5227417abe45a90ba095a5c996e523a4b5fa445cad122a42dca7aacd2f1f0f1689ca324f17c8a12d4c910152b44bd192f99e8f53945ab4457d9278be56211a6d29442da25e9bc4665683748e522717192f91152c62e7c96c4542f4f243be67a2f43d682f989aad7632cb53d42c5eaa92cc5296a0ad2ed092d65ab144deaf90e984874a9458ad63a7eb445d9962125b2ed0b5890b232cb74b952e8f))
(br 143
(k 9 14 0x8988bac50544dea3d4e51eab360872d05722271d394fd14a8986b2ad722cd37056888e8b17a9fa234b9828b911d82ba5cb0b6187cc7432d3e5491d7cc54475f268bf432d865c8cb4f89ec75f2196c30e265c744fa7eb968c166697105455ca415a2599173444562645deaf9558e53d43e441c5deb2d8596b0d152868c1572ab0f5456822822a49768d160b3b068bf66e23ae512ef5a08bd4a52150455b460a1a31d44c4bbd65b0b9f88e972ab99a8c4d8e620ae54fcf957d46444fd0fd78992619eaf91ea618d12cd73052d90b0d18c8bd78bf4619ea324f189be459a2a7c8e6338a114ad12ccff053787ac2cfd4443954a26c5650a54a8c619fe7e24a68ae4c359c140c9519a47f98905898a3495eaf99bc6c11a58bf5a22357a23468ac5ca24a697c82d53ebd13e58c5c82905a489f414e965b9478856c5e5af9528f9142e51e28a9e47c9ca5e9a2a30a52b4b57c9a2285cab11cae91335093f4cd8a10248d25255e852962e914a65a85ca13f92a45a3058e9191f2c51f2b518a23274a5e22e53f47283465b5f1124f9a272a5e9292c158620aa9394234ad11256c965a25a919c490c962a2649122490a369fc960af97a81f305689dc7ac5d1b11d78915a0915919612acc98289748ca97acfe26bb)
(k 9 13 0x8f3a61216274a948ca7a7ca02b58e88f27e2a26e17dd2ab1ac4b5ea454f5395d2c310b8e9eb139fa5c39484b14f52f4394d1849ea8d1099fc743167ef9559294b498a267a88eb966e96cfe16a31094c4f53989e9f2c507f84b9515039a7c485f27f9bbd5421cca3060cf4e68ac2428d8af511ec35a87cb1462b944f5ca4f62b0908f7c92d235461665f23d629ebd59230c62a4a8acc40b952a8e62928a7a8e031d78c6c4453e58843cb5f23c452c063a27a80d7c72a5d860a132e5a8ca948c8974567ab512d465463e67ac52822c54148e6229632e5849195052325a91a7c243234fc041b53d2366221d21a0856d3c56cc4a123e5a1fc589cc2369e8791be5ea08f928adbc63a6288f7acfe26bb01730565a7d2e04559224b1d829bc4757a475cb5b4d88499282c942d462943059cc7484a4a172bd41c567623ae5454106bd3463b050fa8b8c55a889aa5a32d85a8c898d152854c4cb923a3a62a20c5c94e0ac3858f923a5aa12e54da5e7e0b144e2e8f2669f0c94491a2f850a953e44d1e4b48496b1d0bd64c95373f1093f8a79caa54253f2313e2948ead450a03057c93f2d427e5a44e7f05689311424dc74a1a7691c2452921475373f72a5d7707)))
(br 131
(br 93
(k 9 14 0x3e4e52f450c146299a47d154b57af10f192925968bd3963216a2c5e32511a3357a465251c56261cb6bf4711746c444059a44d5249c1f67f131259fa2ecd5e90524e9fc946a96b2d18b097c838a4b0944dcac914278882a3622196a122e72c649692d8f92d496764967e99c147c9638b9174967ef152a7c49c99a4ef923b21978a52f51703cc764e84be4828b5235ab213f90517266c84e51ca528b518ad118b1766cb41caa1172b51216a9ca82a3446b36a24f4bd8c90934484be446b958b334fc8c3e5aa52492cfd7a2c49fb25ca3e64e3446abe48c8959389fb24b192b96123242064ab122a6a9634924a11b15a4af482a22d11257888d8ac5d9a2f42f64ef91f29292a2f5364692538cfc4ac5d864243e6bf2724e8f1275ea2e7c9ca396432f5388aa5a90d0c8aa231f14a29ae55c8e52d4c51237c92372a428d84ccc3148d6188ab0c92c25021f31720a234a1a6c552552cfd3efb084a1e86938d11aa52be4262c9295363d927424c6e5af8878b89b49c61b448ea4ef90c923ab14da2693b944648d61c5d1e26c6321c5c8b35446acb59a4b5872111166a3a10e8d30e0ad112110e61cb5aa82861cb63af90cd4391961c5c5a8c63a4951ec63528a52c57222ea52e52743b963e12196ac4669ca968b982a3418d3249d621ca7d2e51a1aa7112a8d61974668e52d482b35624ec7d96b2710996a424247d8ea6daa3c4d512d474e2b561a0496a3a22a93bedca12ac38ba9416acd598d57c87d19ab522a82b0d2a142a50f67d72b267e4551148c6acb4528d16690e7f088b35a248c66c44a5438504d541642b93443192d29a55868d07292d6ac2472c7502888d5474e552c653e97)
(k 9 16 0xf91960c14bd3d6abe46092f64b95f6a703e54a4f5aa4844f5aaf92422ce7ae564beccb539fc7c90608928482ae6427c9bc9099a82a32830b96695a7c9ca2b4b9468a119a4460ac3548b1142b98c8e51e282be58acb4f8b13041629f4daf50925e20d233ed3eb95390514a66bc466bec5299a8a90921662c556a4951542e0a2f489b150b20de2c324220d9a74925485177884958a6f828a0c844dd9b1d2831522af1b590523a8a9bc8e8cd3a62a82a0e169f9fa2c7896a082cfc973b42c9d936bd378f94fc8aa0292a129b42d927d8cd16ac54642956aabc2c5c8a54258afb4f872b04569178aa0a425cac9059c64fb5c8fb1bd36bd53a8c8f93e1aa689f22e4cd8b866ab27ca6c82854cb5198bb2d871f0d5415721728d22a66a0aa946482a3205dacc14cd54b2d869f9987db0c6a8ee3351d6887772b2c66866ad4c3858e53341bec6d57dace4e16a7dc9c344c948972324425926b162fb66cec8ea122056212d8ac25929b1a2415155488ea0a2d4a54a8f1415728d0e996913828f141474a636b8aaa516355154746aa2a8ea0a8922a3246f90a3ab51535b074cb4f190878ca44ab262a8e8648fc909be0b7b4d849d2a84b5490a12cd136294b92551a254e933553150a0aa62a1be43057d890bc4d51421494ab55f32d4745494a44ccd50827cb32a4a641bedd211ae93c5415c85aa048d25aa53252b151922953e29429a84e90d590ae4df0585b0e7e97))
(br 83
(k 9 16 0x15630d961093d5928f0a1658a55ea7d17331013d666202c33d62a0a546cd5318488d0fec919221d13469bc354e561a5c9aa2247884cf52144cfeaba092518629663152024e6271d788f52671d4451314a46898a35aa8e852a3446b551d99c26321aab913e8aa42f508d7ac242625092cff13918c33d4396728aa43637daec729aa0fec130dea177090e63f9727a87f1ce13375a86f1ea9acdc61a122ec7312a519fdeb5f6485c987151d228ea27cc75e21fc22a8d80ae474a2b0908d9a8bb32552f59195f25e57d2fa2ae4318e61cb2f33874b543a6bee53fb0c6498657d7622ac930cbb4683265e670ad6493d5227a97b2457cc6135534ba8d25b0cfef57dc6c254b11febe4b8b910937822b01979627324a7aa8ebec916a3a57a3244063a8aaf4def10e63a53d3fc8e3625d962b23267a3d56289a3c10f4148e7a90a267f559013d52508f7ca133d09ea4af937c4c44cfe212809eac9378729eac94b88f1fd5741044aac729aa97479631ab0914b1337c643e5ea6a91512ad527af53fc8d76182950bd3ca8c51aeca48c31aa3562a7c8bb305ea72cf461ba6be7f05295b1507d2b5f2e514abdac95f9e8d514ae52f5d28f0f5608405aa729eb318d8e50c16a899295ca73a1cbdf727)
(k 9 14 0x4559a5caac1155c8c57aa8df61636a8b118a5aa2ae94590911585d042f6428abed46b91318a85c9474f8495948e02cd558454f54a8f56685a9ca7ad048ebc5d30b1ea8a8959e87aa047284f7acd6423542e4a97acd4a574bec0b99a94af113574cde168b61cfc2d48098af114b19458b91115c8c57a9113159a5f0a9668f919b112227ca2d8a870f940a6a2f4e5334c58885a9aab92552ec355861a844f4b152c647a99a2350e24688a35195c852cb51961a5d9733040ad5727a99a14f78b361619b373ed8a21662bc4b55185e98a91294873f878a2c2f66a334e95298a2cca55a93514a7322d433722208dadcfe6a3f88144535294e6fb61c6c59a6a3785092ac34b90107a90f354686f1758b091ca2e44ba559a30c9eae4cd62c45562846f12a4f58a6685092ac37c871254c5849eaab1ea988f58fa5e5a4c525186c51723364b1117a0bb154951d529252359b01788a5474f5011ab91f5aa970d54ba966709263118c90909ea34cef508d88a0231480a35eacd16a668b507d66a357219a7aa12b519a8485d264717aa352a42490b342e8e24c8cef5509cc2e50972888a128d6284ccd5192ac62a02315f28d7a8a5224954d480a228d0adc451ac566a1e4610e89284629aa485ca152629f48d8aae45e8b5315f21ca27af962d650217250cc44862a5ea24979a844a549eb16222c66b1e49f8534ba554ac32629083e912224c52c6924a8b138d3e5a2634f8d935294629433d254315f2133219a94ac39fbd5f6bb))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [121] [115, 127] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
