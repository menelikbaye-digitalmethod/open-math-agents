import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1`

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

def rootR113 : Nat := 0x20000000000000000000000000a1000000000000000000000000000
def rootB113 : Nat := 0x1e000000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 130
(br 131
(br 93
(k 9 18 0x8da5e9dc344958a46d42f906ba64a53f862b34b917252ced3f1711947d36267014488b1dc9f0ee4fc7d2a2bc9ea92ff0ce3c4bec31721dd871f0b727cfa4ccc346c641d28318695969e20be33a544ab143e9af018a817d8b4116e4dc063a30cfb1124fcce32bd9f9433ec7ea8461b144fc1767a7761c7c2858b1d7c8314d7409feb525afb25e9fb0e1a23e770b91f9869717a0a68112d1a3353210a4b529fc5098a4a8cd474d55ca7e2f63172619197f874a03592031d232ff11d6285f8c919419194a91947603630e953880a648d245365144fa452a2031d0ba3d96e9144d257a4fcfb19a2be8a3ecc3496b28ec6c8e8b53eca7668509dca725587430955a94e92cee1a5141431facb0c8fa4ad71128098a50c75f20ee4ed1d53cbc28cee30d2f1f0c5668996b9fc5c88ca84b93159a9f8b9144ce021e481295d21752a2944ca0501245121874321e9ca8b2f24b3b86862c951f20492a95f22555927225488a368a96ae44c946d710d4654e17481448815c98acd07d172852583ea1462a6676a58ba1cb5ac6a392d2bcb598b1d35e7e45c53abc4c96a8bb5c96a7e87c768607ec7e9286a64b510e3153f17096314ba18a9f2bc5c99d0216a92a7c7b52cfe76b325e2bccd2e45bb0e7e11a4089b2a48d316b23149b2a44298c525336b7fcfdf6565450d75ed044c96ea2a3a55561137492e6b33f19a8e8d74a8cd5389f5ca4b478d8c52f42e63e8d062af6aaff09962b366629c4a97afb25a5648bc451ab916e14ea94697a15f114a89523457af6b2c312a9689b0ba5aa557ad7089102a1a4844943595384ceb29f5cb3462861a6ca1a4857a854e5bd3f80826daa812b29f5cc768721)
(br 105
(k 8 13 0x99b45215c92d4cd3f5b9663fcbd08aa7ed16bad427e7d27ed768ae45c9ae35df28687fccda23fc68ae44eb5e7eb7ad9ec5e88ea94ff096d75a84f1bd668b25e7ca1a152b508ea04ff3b92d47541494fe1ec71454f137af67e25525080bfe42b51396b915273217faf41bd664957a2f642b9a98f1455393e6269b1210e6d1a3a7e485395c8aaaf4a3a72f989862be439b443455e2d438af5373f8e9572420e6af68d1c2e54626d5e2d43daf43db456f3f6bc6c45e369086baf51d12a5cd16521ae908d768d1e5a21ab52e4bd23caf17a598b92ccbd8bd3e722cc68a945a8a4a5cbd2ccd18e82fa5c689666fa7ae416a952ce8a2cc49932d18eabe7f0b)
(br 87
(br 141
(k 8 12 0x1ae731ac4953619d45474d7908a3a7725868bd315f223c9328e9d9bc5e99ab16898c344a13145098b378e95718b473a847af45e9a2f9435225053d21a688710e24b1bd7b476ba2c1ad2a4486f2dd474d86ba3ab9282a3a3ac51e254af45666692b36423ec9dc961a51c892548eb15f24b54525aa299b4718a5e99b5928637c744b5e2668815891937ceda29f116618d13368a3346b9d86697a6896a6b0c5236b28b6b88eb44a2af414e4a8e291ac889344a18eb0c285162853e1330b68b34de0d73b07d54d15621aa5bb149c9156b9594563aa2af4389aa4c9f61123eaf48192b35373f)
(k 9 15 0x99b44688d199d24f94343f44cce3195e8669c5a22f5151a2cd51837bf5673f0c57c9258692d6893940462be4d1998cd314334c56897a7118ab39f9ac106a13459a4450f45479cb441a0279c8552203374cd3f11a3cca95e99b218c8b33e4cd1d26baf5fa2268e9d468a7e910e2d71259fbcd8a4e52d51c062a7c7566c86a737066b44752465208386aa45e99b190d738b164235c6bb364a2a48ea4ac579cfc7c8a11f5526888cce474aa57a284d1668752447cbcd8b33bda2c18e26a1929496a64ee1a9088c9538aaf4f925b0d05eaced721b185493ecd25e44e8e19b254bea6a1af61e0b9598e3292c2b6c8466c95430a7ca5211e266c96a77b24a90a3a16ec522abd1194957a4cb35124945ec745ea3a2f59b215adac2f47117ab38a8a78c84e8e2bd22ab38e8bd31440b3438966f192cee7e9b24a12d5aa4a4dc96d1d16bda48a4cec6bcb5a24b61a1174519a20d7a96d8c506c7439091d21a5e8b3284951525e9f462a2e5227d1d4045b9ab552024aa646698a8b90d3c2e8de4586b0d64d9067d23a8b5ed049485ca03459090131438c363ab5242968836685562a669be3ad19fc2c1494dd7b159489da86d12770d96839bcc9f1062b2c54fcde422a539465251e630c6bb152e3167227c833cd5218651a0cd72b2f366c847e99a5e9a227c5d0b326ec6670d645926716282eca633159f88aa7c6288c98a9f0c58aa457a6f1522a5a220d9ab10a966851632835ebce66fb))
(br 141
(k 8 14 0x68a1e22d3e43c39a769f58b3466913878cd294a0a429b8eaf45e9a2345223461e26c688cd909cd3eb910d5a89fa2d7a204d11a2b507f68ae54628c494fa5094750c46a8c8b14a7f6888b0e645a058ab50abd2438cfd16bd159788346b35751ce63f546b94fb5c68a7e898378febd23e9fa429f1224fb4572434f9172294d62e546bd1155187f57c9f39b463a4fd0d2f427d43399461aca39fb45aeb711d434f945d1e484a914ed1878bd3445e9f28ba3c15944af4de344a949cfcce10d5253d4ea3c9c8b52963a295af3f054a54d7a48d79fc3d16c3)
(k 9 15 0x25ad713e3449f5ab3490ae447af46687dc8572136b51217dae5ae1f62046f4dae5660f6912942ce825aa6c9087da0ae43fcb93d8711ae76d15b8549a35b0a56885947d53632c67c952598ff90a6c96879976421062990d254d12a4f72d05320c7b2e8a97fc86c6fb618968b38ea942356a5bb5c455664ec8ab44809a2a526e3a26cfb7faf468a767d9363461647d5214f5ec2c50dae5ebee42494fb7eae41bd623ed1d5e838a049f3446893eb113eb96bb354606f5286f4dacc5ebfc4357a242ff589f6cd11a4d89b24a484bac54f9662cc9287bb18c54e8e2464c59091a9f5eb5c294629bc7f9194852537d4ef635c59a3a526423164af3b586f23292d544654a465fe456b3390c5284d152c7417d4ad7adb0d173f1723144b54ad11a2b91f2295a26b5b9213e48f9fed161868b341bd72669febd07b5c89f93f3b68add461a29291913ed158b3423c9f6689f7faf43156a345191f2fd5893f11968a34fd1e6c552829e957993c8097c9ca02ff54b0d17330cd2f49fae54e434bd3445266696aa45e9a223e9754cfd865991335c294a9ab26f9f8bd22252b466612b493f448682c5242978c54365aa9b5b0d162a50d074c4c8545af48eacc5a9661533799ca9a2d7ad7152598bd2ccce5ad2f0de97d4d1345b0d370f)))))
(br 124
(br 126
(k 7 12 0x95a062fcbb30e3635c5dc2425d1b2ecba399eec38fa54819372562fe07498e81ce124258f371095f8af5d987498d8a4c74d713d27699d2577091333dc1bec6bb9e8f731c95a5c58d2abba4b0e3ea10d781845b5cc395a361773d176d71333dcbb9ea52c38f84b977510ee45a6661a863ac5176628c723e59aec309e2c552848c6d866b84e54af18e87129491236388bb4aac61325)
(br 121
(k 9 16 0x7da541424ac7c4d9672552cec4aa7a92c241124d966a580899cf446c05431d16e5291d44e0222aa54251d212458a98dc4d42c70b78e8fb27e7d9292b14247cce021414fd6e9aa864b3ec4766695a270116e3c4e244e022731d47d433d4e82cc771f5e32523e8d8176931d23e95cf56ea1227015291b0df3f0fe47d2e5dd0ca91213893d5091380cd52ac312d23e8aa424b6369b50d2a3dc475ee4e4852ee369b1aeb792857b5c95a5f1504d9be5e0bb488fa4795eb799c7457c4e02bd0d730c61ccc10a9b61bde3e2f4b52dcc712b5bcce3a31d098984daf4c717a4b53526d4ac3212898aacdc555e33f8eade36d118e4957613d2e8e31505d1c57b255780feab7bc7c11eaf26ea55e9254ec6d862560e32b57c55ae22d3908b8ab1c2a4a53f91e1fd6e638bd2355f1b8985d93d9c8af38d4460636999491c62a2673d9ca84638738db463ac5)
(br 91
(k 8 12 0x488613c4854dc744063a0aec051e62c764b331258ecac30ca323b3313e95bdc315866ba12bba18bb0ab8ecce4b1f24a50c509a24dcbc42a5e4bda32b09b978a1a447d26e7f258e84c94e68cac9ba7f256bc0c057d3e729b639254bd2b6986b07d699ec8f95eab9984cebf25091498699f468a44f64dcbe071321a4dda20c74ea44bb13f86d158611a4e87d294b32b08fa764a28a7d6893986a4626554bb3452584830e6e851865296a4249946d2451d43555e32504da9c78c943c4a19fb0d3a10a9ca849fa86f15ac349baa2264c350b141cc9f1fe8609138a3c234e29f2be8e545499788697d494942bc9b5e98a719f9492de92d6444933559bb463b1b)
(k 9 15 0xfb4850d4746bc5c6397b13068a02a59d8bb2fdae11aa13442ed1a5ea9c5f97a710d7a89ef018e881afc8088d68a1ac70d148a02bd898629bc5dc7c62a7a80c54177217dabc519035f92b4cd5e22c9b638d1315a713080a957a40d7e2358e1ee818f752af452b1d362cda6206206b333a6d8a136a1315015dc7431642d74ccbc818d730cbb424fe1097dcfcf70da8e8fa5ec0d3617a5d95e6b089a069b5e9f48ea12b32260debd81b5da64cc295ee89ce4bb2268e8bb6bc0d8a31cd30c531d4a8ea12f713a13ac32f4e22951369852bc58b330bd17ad3316268488baf5ae16af13463b0347863a74bd06ba757e5e8a55d9fc5d8a563881c75135ea6c31e7614b3b35e2e2aa3463b334e626d351c94235762457a11abf15e52af4c34784f97652af53222684a345551b1d15546a3ac723abb09b8eb0d42078a6d865da9434cfa8ead48e98e4251d5f9592b339475869d0a56193b44d1d4d8af27d551228f69af64a1225dc944fdf7450bf31cea31d2548c4c2357e2657634d6a24a9114ef10f1539c57b1d1459585d89529cfe850e223a9d3fa3e8624c26ca129e3a859fb0e1a052a3e3a28c95a3c9f69ad489847c753626d3e2649f136a553af424c9f2568f5a84893ea3a6c3e93247b4d7aaf11d2649b5e91d23d4a42b0da213a9f256c32569cc4c1a2af294b64e8af38c7431c5a93e495769b8ea658b1b))))
(br 138
(br 98
(br 137
(k 7 11 0x1c55ef31561235d57ba4798e935479bc656a909b2ae1e30e36132c32fcab458d569899adc2e8e2f3081a0922d557af45b8b74891b3545a8dab750c0c9c8a929eaf14f5794a8b798a7a34a9748a524448a827d5b8b71e68dd0532c710311fa4c6d6e2d4af4b53521e8ed25d2d1)
(k 9 17 0x94cfc7fccd1b03f916a516e5aa5c88a7cfa3a561479614e542294c359cac7fc643ce9e4cd3b166b0a433f8f854bc422e9e81a2f110d788b467a4cc528ff1e6cd35d02489a259cfc9d93f7fc644cd1b9a8d73c4d10d18eace7e474d78bcf6b65f2726b9e62b28e85a9f668ceedaaf17e1a293578f355b3434d5646d3e2bc5b93f3b4fedad79589fd842369f6bd663e23aaf13eff9e9c4999219f8d518ef3a793f0c72bdf668cee324ec3cd4a57986445ff331aa30dd3179e9354f45d9573318e69cec474c3749e73f8f834676a527e6893f8e8fd3ce9eaf10f55d639ea721e7599f879abc8ba7b0ca7a724e5fa2ae9fabcc779b3656831e63ed2b7e9191a32b74847d76993f4e95289fc6c4cd3f5da371f0739e8e99fcac48888a5caf9588f3f61e256af79d3d862ec4cd039ea3f112068ca3efd7f8b0cf457a822bc819ee7b1116a53d5e071ababe5619c5d1c67ef313d95bf5ae9511b4f895798b717af3112fd6b8fd12a40af4879e64ac50aec549665ebceb2c30bd79849a54a1205fa2856ed71767ebfcaa11e811bcb70bd3f6b25bb0c2f5e609395bedfa3456ed71faff488488d1266763448f6bc6c578bd26695976b24fd1b6b8fb26676f31a245c1fe2ef127ad19dba48f8bd40e662543f9167db5d3b95bf54a27c811aea52342457e205762053e99236999f68f8a51164c8c72bdf68195bf45d8af9593f43cc30717dabd5222c9914a57bed8ef36693b46c2ecc734e771f15e18e9114ad1749fa1173f79a372b8ed2458e2213f3f1ae8b1f6af27e8198e990d78198e12bb1a7e99bed5e677e8af30c578af638c72bda31d7487fabdaa1fe6bc0c8eb1c2f4c734616af5b81a3495053f3b0bd136d15bb5c556821367fa4c763737))
(br 104
(k 8 12 0x57b34b50af6b8c71531780a94226d38ea02bd2c68ea1e808a54f47f9f44aeba9e97495aaacd5492b474b30ff33af5a69909b579a68f869d9e26819031ae52b4e56b714a4c84993ecd1324fabd8e132cd2bc66aa4245324f50aa56191d294a4b5c4f612b091f4f6821ae5d2126ba3a71a4a7d6a11ec328c9591948abc8ea9c2154a9f14e3895542b5d7a282a4c74a4cb4175ae0e64dcdd3f3d2122be565263a282adcf48ed25aeb50aaced3e44d2226f558e9615553d5044791226d23496baf56f1b04ca6c3eaa5860af9e90f4d90120d52c31524ada6b32068da56b752847936a523e4d656a966c441b55e1532d61840dae87cf48593d69c743e88335e7a8eb0c41922888fa28e3a34d039eadd4a294af03ea771b57834cb6129f43c3e8ab2de5a4d4ab13669a94b79eb5d6ae9)
(br 116
(k 8 14 0x204bf202b31862bc35dfabb03e9272b7eb0d2a206b76a835d16135849af1b4f88ba1245b5e06bf05fc5d16c32124fd095b88cced3f4dc4ceda7ea3b494d55ec746a8431d326a8c74687d07d46b1e263c4ac9228092d88a54808fa5545bd25220fa2bd3f41cac91aca3586a9206598889f5523f48fa569f276a91426b93d84c0c15e993ee5697acd7611a7e846cd62e9512e46c78cfcfe1748957aa44ad5eb361a9416e2e8db3d2162dc9ca94da4a8c3549f542116a512ba29f48d1af3d788b31f689cd434d5e22c59abd872b0d36bc5e02b5)
(br 128
(k 8 11 0x23e2623c34ea67d7faf4469175d98e13389cd57a17a9fa429b0ba5e91a30cbb2da89b1cfaa94ccbc4fd524cc26e7f2f5e8d31a6bd1365eb1e26b708d619fe4cd2b45c59a568bb0cc752c44958af14f2851a8b15ea999890a6b2f5d9130a7c4e5a8ea958e18e12b5757cac15f4f9acbc3ecb357a3a6bcfd7af3050afcb54589dbfd1d4f9662324dc4c4584d9f4fb9fbfc44d367f96e8cabc15f2b899337fb4d7ad5)
(br 140
(k 8 15 0x6ad146397f1317e3ec7e9f576ff1fac30c715e849ae42576618c363c6c4597663bcd1a5142fe06d7206ff11f6392b3fd2ac37e8af1662bd3e7d15ebf6aa842544aa7c53a14c31423eb1e360a19aaecafa5e9db1de61b43ea7cb308d508fac72a56e1ae81256bb166c305dd0676c77ea942958e505524bd392a448a729f13e978a59cb1d461562826d5089f5dc0c50b1c3fd423ed03206ffa0aa5fa1414595e9f2a5aacd05ba95121aa832569d8aacfdfea725489909133fcd71a65788f4592aa527e11657a3c5d91657a9c89a8e723fc5195f136a9f5022bccd12b8993f7f8a2abde61f5aea71fa669fe6b9e6fb388bf3ec999867d8b7a0a247f97e9527e9c899a8caf8d9457986ba27415b9f522bd)
(k 9 15 0x2c235ce278852b5e5a244d7132a55e82958e8d18e61cb4296163c4810fb579c66abd798ff30c6b9fe4cd1fac8f1a28fb11b7db5cc33fd22bd1e66b91fac91f5d93b63895a4586a57e8f30bf1aebd2ee3614abd799fa810bb4c8bb0ba69b5c998d85ecd5e67ed041a6bd899aef112b45c3ed1f7faa57645c7ecac22d1b2caa587119ea5411379a365fc2cb73e8c742c5998eb78e9211766198f1b18ef31098190963a42b7468909038da72a325689bcc4dcda908c785a659a19b03236c747d2b7e8489ae15e9f2458e58457a657611663d849961854916c32122569da9f13b6b1de63fcaf244b76aa345b8c779826c735ba36362068daddab1d152638990a563a6c9c9766b93f352724faa63627c1c66ac70b53ed022acbaa97989127caf26c3cd5ea96ab3423ac7858c73346bade062dc8e9aebf23ac78d822d8ea50c72fd1aaf17ed7116538c74cb3457a36256c659b0e562eccd18e990874fd525998ec38f8c72569f976d72c69f93f8f8958db0c5d9454ed8ea51022e8bb8188d204a563b35f6fda489ac6cd507d6bbf4265358d84bd36b3798d7206ff11b81966a57eaec4d4a98d89fa6ab3799630faa927e87acdfac315e6b85db0d2b5492b28d663fc37a942d63a5da6c95a36d726f0981ade7aa1))))))
(br 89
(br 159
(br 107
(k 7 11 0x13b11d4b96e3c5fb2b0d3132bb928389369779885132d305d61a5dfb1f1d22ed47170674d9a62ee5e27485174990d14daf49c8bd4d9a68107b69a95d2294950cea1092a15d2bd12625c2e99d563c4f6b97ec3c34c9dad652a8e4a4a49d8d3b5c952b14a22ca75ec65d224c9907b53ae445919494f6bd7e83450d9dc74b5a77251a213a932d92529cd13dcad6f03)
(br 97
(k 6 9 0x62a4c62a952f091256c7256978f92547c4dd0d2b87bf4458977dba48fa56b7063c765e8787da5e3e25c7ea2e56f3)
(k 9 17 0x11f1d21a6a77ec643d8fd519a61f52d5da072505b28df63cca3858993a4fd17a80bcc749e61d5016ac2e8aaf08fb452f5b82ede31f13a2157b21799d21f71945c8bcb48b96a5ec85aa09f50922fb7e885ce44b92b8f93985adc09762a7e2e19c6f2527b87ba48190b9c88fcb65642c7b87b5412295d243ebc63e27c9319c6f1e27b87bf4928852a4f18fbce9e49490bccd55745894a48481c956e9d1e24652581af48ba4b2d07d8f84fa72fb8c9032c4f192bf676b90e93f4a331c9c9e281add3a0ee25cbb40cbe3f44b976e93cd3e8108b7e9e69310b4ba06b7628799fa4b17e1dcbe8113e1edee17c3dc96061ed46b75e82173940cee40cbe990912157a2d53e4b1aa215326892e34463976992f8bb4fa0487a0663a4c2f4c540d322f5a2b710b5188b34de23552e35487a3e995d9393f44094238b5525819bd3618b2b43c116bd748c5798931e68b6a93951c2d5e2d479b144b96a29d0aab18a7ea4c27c44a6d5e4e8f34884fa4481518a71a6519bd0abd0a74e8f740c976289f34c9c90aa30a73dc0d7ab7026d0b40abc85a8e7228c4f936b58184f936815d88916e49a427d22e538a33e96a814b8a704b8ce53a04b71bee2a1404acaab2142b55723a474a4aa31253a54387a162e50a0de4e4beb73f462c96063cc62c94e95da040bf2529e322dc40cee99629d29111942976a116e5dc043f57280869404892e64a2168b2ecd374bc416f2518e45bcc57916e97892f0b726d472581b454b1d07ba1e850950de7d4caec544d18ec0e4a4a5214745dc95e646481c9487cb51d7484f963191258192524a4ac7d769b2bc21e972ee5a4845ba862163225e16818eae5aa0915fa146391f5ca5dfb09)))
(br 135
(k 8 13 0xfd256d5062cadaa1372518b2b749fa671fa4952d74895a5a971cdab4312b4b5d22a4d36a894dc5113c5fa7b15d92bcc13725444fda985b12d8884b96c67acaae861699a98b2509aa74e22755262c445283dae622fd95b0c19ea6ada56564af1ccbba18ada6c68a4a9eb4e5e07b69a962242c69cac4ada72f0bd4f6561b49d14a13a57a6eb2bd92a5b437491f23e96832aec48af4b992d0c113495289ca8586504915e824de32529ea704e99cf6c35ccadfad715b889e67e95b928fd42e3e25c4baac908fd9aae44f52d52b449a8fa968a54d5fabba1c244e53da789ca16e92ba18148ce55d85c968e51d4954426e9213725a89a35b9782f4b9488c52e52eab1a25cc2c5e87b529aabb2a2b184bba499215ae434d14dd6e871d)
(k 9 15 0x96911908fd95bec4752158e5e1332f4445ca12d51096a92d97dbe2e48414b493ed25a8bf52d1aa10295122a57ec263ebb1179c8b91e6af4351d0b75c95e4bd2b61a76420f354b0c578b75c8b725e9ba4af361a74244b95bb1445e72345e64ae2225679d3c6296f3b92a965a1429dc64fb23b0b14557a9eb1cad1f7e89bc2d1709daedfb1f84b1c90858a4339928fd1ab211ae3f5733995857c852d3a5390af90a1325a387492b6a84b94c6710b5ca8e726f2763389da9f0b51a7c496772f8b8495116bc852d048d253292bf426576858aec945292afd9dc263ed3051abe22139a7c452550e2e4dd452129f4745157261bce3e3cd392e488a1b451490c326d435dadc765e3f415f19a294f7e91f2434f5bae442a4a29eb7315e67ec7656f72723a4fd4e6320d13c6d2d32bea7ce64a495214bc3ed174ee3213b4f928a32dcd590a7d721d33b24294d0c3553f3713ba7a6f2584819da60cf25749fa6f13724213e4b4385919484ae93a69c96761ecb795a7c51a2224a9d116bd7492b7e96ebf6b899344a742457e8626d0ba7ce44d884a7d72d508b2925cd3e56fd15f9d82f4b9859e3395469f2518aa8cbe3b03)))
(br 159
(br 82
(br 133
(k 7 10 0x2e4254c54f89921539638953449957c6c8f9425e8fb42572149a0c758afd0518fed18e880af4c557850a0268c758ef308ea5d8a4747f5e8b512eb96985e9a31b4755ee9074d045c9a3098f85ececd14263225cd340c80862bf539a08b984b1c3a6825a9014caf4a18a487facd0cba1dd034c8f174b463ab7)
(k 9 17 0x232891e2b90896191d35d371b0fb7ea8620268c765e31caf21ec38da640fec3186629a25eaac565098fa328eaec95abe86172a72bc8eaec8eb0e5e2bc6bb0e36e918e578acc6d1f6184d95f1b6b88db46122bc62aecc704ba645d61b463af311f4b8d73fcee46d5e26cdea32b63466681a3e2f4a923ad1958b93149b11d565a2d78dadc4053d282fd1fa9eba656202a31019aba62e2dcfd0b73cc5bce54268cf4504f15ea2e4acf168ba42f4d1a18bd74c063a041cadee81adc519164cc2de832b7b92b7da06fd05da7c5d9dd2a2dc7dabc7da2e314b781a7d063ed172da48a8268c0cbee98c9495642d8d14b97612a28da32da4bccb08c712aa38c87f28cc7334a93c692fd054adda627c549dd4623278a127727d760d1559764d9dc549094f91d18695689ec2e5524a9a25b26a3467a3463a5f4b8fd424fee98fd8c40d3635d8a1f6bd11d62aacd72bc495f6c77e85395661a2c8e9f6af7487b861cad163158f1d7981fdae8e972d111268b347f8fe57af4495f6c75184e502809a31d0d15198f1f15e2158f2b40d6e18eb710a63a2c63a8c4f9e631cd18ea6c6685ea2463a84c518ad18eabc1d262bcc5910a749bd161bd5e17a468faf318e3a57a68c74fec3051a7cd612a28d3eb93445b936bd12ac33f8bd0855e92c2fb0d16d78dcdc5b986638a32dc2c4815b9f63230c54a06b718616f1d1f73b5ec9512233394949ca4ab70b74f88563ac4494f62f50a4956ef15c83ed0640d2278892a44f1799ec3cd5623a7763a643dcf12657a4e58e2766bc9606b7628b513e54ae45595e40d6e489e2c515e2dd124d8a34188dce503538538b75cc75e2bd74879854c3dd25196ebd0fb5cb1e029d))
(br 68
(br 91
(k 8 13 0x2fc6c95a330b1215d82ee3e8dd655247d2b46da2c30d32ee3e2740c7595ac345aa8253af4d18d89ca831b1413ec6606d709104dbf6827d8c89c9f642ff17a9c85e9ab418f93330c2a53a5ed063213b3b9292d2743452e54a34276724287d54af642b911913b258192d495a3091215d84da5ca32ed020a35fa74489724db547b91b3f8615790b4bb14799aa4858abb4f941139356e2356822e4c50a34da7503190992d5e30d1363886aa449b4ec9606206a31864d9e674a5c1855e818e94bb1428caf26ce292ad5a226c6b9fc274f65586121536f715d3091b42e72af09d3d95624a674dc0c46e82808e952474d044c9e701b1879c052b90aed7b1d)
(br 127
(k 6 9 0xe94e4809391aa749fb4195c3c668c52f5d26a8b9314bd7ec6480946116bd21a62aedaa3149caf5d2156c52e4bd7ec749c90a66846db576334bb10d5a8a966ce54721)
(br 97
(k 7 10 0x7729c349fc539523f974388fe6f1529323a1767f22e363164a315269911b47d1d5e91a23e3c636d723e2f48d8dd6446c266a14e57b445788fd6576bd11bacaa4ba3448e976bd37ba433552344d22bc749fd7a1a2691a274a343b9593f87d9a52557af66a1dc970bd559fc1fcc55eabca78772bc7facaa4ba254d118a4e8bb4daf4def3)
(k 9 14 0x3a4a30e946cf362a7c7e9e6465d28d17e5d9a2991fa858a914f392ee3620cbb79af41469f4e88540daa5d8bb6283ccd55da7cab5e84bb144e48540d4ebd1164f862b550214e5b4857abb4d8bb0f3458f34fb14d10e93090b264f32e2e99c8e913646a6576bd57c744d95e15f5d1228523a48c0d7e2d44db5577090346871d15e8ea4c40d3a9f518bd12f1d1e2549392a57aaf12146aede60c538a7cbd14ea7a128112a5493ef17e89c9f49caf429ca326e3a8112a25b1f1c53e5e8a325c8ba12bb40d842a65a3163a2ac9b2a57b4122e27e3a1fc4da157b016aae46a8a32349f14154b55721213f9ec9b0968b5e89f24c33a5e8da6424d425e88b46c45c2d3e2334154bf40e2f71fcf642c4e96350c6516d5093458832171d409524ed1b42d3ea35f8a33cc4da32d513e4d946495e617c979029b4cc85762a4359f6bd08d42d3ea309f909a24bd1b86849c3cfb92a649088b24e561f6bd92bcd5ecd1fa2e4cd3153e11b40d6ae946857bcc57976e95e851afc3f51b51ae47e9e6ab1e6206bf2e5fa23681afdd28d14e4f951505197e8af79838db48da0646d2b4595e5dd64a09a31d74af49640c953445f89548576990f36288b1faa35f91b3ec8d9f6a326af35ca7c3f446bcd723cd8aab1019aa9222f019c8e93cc8dbf6821169f1f6ab2bc80a9e321a65da64f390af4ba19b390c534c9b9794317a9b34c4d976c58da64156d15a88d5c857c6d8a5ebcc4653a5d88b274af2ed7ae918a465722acaf232a75ebf5022fc819e67eae479b1526d7))))
(br 75
(k 9 15 0x1498ba16cd2326387faa44651f54a848f85d95a558609f1752aaf11f4659a7f8ff4ad1947d86a9628ab30c539f70315643d1f61aa41763e87b1c99a121471f7da7d72fd08f87f26ca990d259a2a58605d8f85d90b0d2a80847d9ab10dec3038c7daeb568850d0b7dc8415246db49d95e6bb364242c68a34fd8ecac175865489b2a49aa35a21fa9ab5d3f1f5cbcc212b15d8ff35c9b1365790f4adfe11b2b47daed15a8af2568ca3aff6284a91d62a048195223e8bcb52a5d13ab10952a4a63fd353d85494c7d29cba35d6a8d1358b840a82c52363a1765f1fa9ab5e3e9f5c8a19e71f0751a48d8f8559f7171431f2e91d435ff631358b84a9a26f142a89763e23b2b7f9c586e904848ea567153c3442c9b22d5ea166881a6c849fe955d8ff2167fabd8a50ca1ca52b0fa3148db194938a7c3157613f19476062ee2e811038c8d38f83ee5b638b9291f72d85a544ae1e2062e22e7da7e32174818faa40de3eb1656555618f90185a320f4bb1769fa1c8572d508eb554220c5f0beff62885b14d15792b31431656d16190930c7f86195a174f1871f23a485fe8198ec520646479c7521958c38fb44fa212314b58ec0cc70b511d5a9c63ed14d81f606639a31d0be6387d5492b42d3e68c644254f85850da28d314d595c841865d7e87d5494142c6aced3e26cf368c7d72b7)
(br 54
(br 102
(k 8 14 0x61a8450a7c5a8b54fa6c4693638a9c26e4a4e451c93538af6b88118e81a4d37253885d937494344693642eaa86c6d4224c7b22c4a52186a6c6394e57c6c538a72bcab3890f35d372568a641aebd2c4e2244b1045aac9b1aea75e952589c63220d3947d0b2373723e38863a4cab9bd245788d24d8e27d63195082328b2e902a12721fe49c6537a0aa58afd1214d819c7f2bd7a9b3892111b63cdc4f87124d8e2bcc354d25422bc8fa4a9f15661926a9628c30c5458469264c974feab68bcc29c9b3889b29ca911627d36b18c858a42bb2bc48afc2a64238a9e1ad5)
(k 9 17 0x2a5fa79bec26daa315fa7990d4656f0b15229e725d8bb929393461b1b0a71fa40daaab1037ea857e285763dc3ec0c81a9c8197624c8363a842f97ad15b9390b5689426117a50aed5e2ec5086ac35a668ad48f9d2465013442ed5e46d4ee94086ad548c8f7929f51f15e5dba68ebd1ee1855e1f4993458e47d1b4857614f1943450d7a3893b2516ad181add371d12b18f1f7e89174857cd46f7992b5b818f49469faa13443a5367e9bc7ea4c5d84ea6ea16391b68ade3ac315e618b76886198ea10e95bb443f4e9618e93f58e95354c21a2b70f722d3e48afc68b0d0a1264951b4f925354e948afc509a212d3b3e92527d36b781c248c848af4c59c89d2f45f94e579768d2ac559165da669227ca718a0929c6369f5e91b5fa2c16b1b4fb4c22e36af1d246c3f17d214caee8e0c350962550bd429014693a214e94a9a4748b561c266a1434c881a75d2bf099578fd5584cce47f4d83dc3c8b0e93f9171b0f70353af44f9e6c513274aed02206bf315260fa5dc7c9284dad49929c9c9f61a0fa1dd23255e84cbc4436a29ea15a31b0d1426323444c936b54265227471284d18e848936bd136b507d3d9369d92c0d6ed709b5e8a1344589370d618a11214dc0576142a914ebd2568cb15fa09f4daf416c8b5ea9c26d191371d5eabcc32ae9787f12a9fb1aedd21194daf426d5ec521a8ea321f642bb6a8e91d22d606d115595c8438868c0e3a206714e65690c342ed4e8484893674c0cf768c656eff))
(br 78
(k 8 12 0x206d715227dae1d2ff334d755b1423681a9d3624a86a9d9a2067121eab1a66292a38a7c8d8853361e4f606a76baf454b1c405fe0e23e9fec548838922bd31d361a69f2f4284718ea564247d92c0daeb70854a86b9c4953146ba9d7a638711f495314a154b0c5392623295941929156e35cc34a8c32dd5228cc32367d90f7487f6ba9c8d94eb75e83ecdebd272c311b37a1e93152b7638539fc3f5ae24a515bc0c4e4cd1f7036ba8c5492566b1d3eb9)
(br 133
(k 7 10 0x2fc6a9a2b71aa5b8b768af42856ec518a5a97a63a6c5f96e5ac24509a222d8a1a2a96386ac35195fb342de063ece9354bf21268adcfe11a7d2ada62dc9b1e67ea7d8e2434f122fb3447e8613457b490fa7e94f344fb5e99a830cd4f98e53d7a2d4cd68c7546b9)
(br 144
(k 8 11 0xb72ec16b1b4063a9b18a5d8549f4c55b850952b72ecc56abfc5392a508c51f486bfd3234454a54428dea17985da84344a114e419f51aa95bb0c11d1f576996292d474518c54c8855bc356a2644593339136254fe5ba144caed7ad709f5d952428a92dc5d952d5968858e8bb47442952b73ccd546831d36851364faa48d879a14a98f9f6a35eae41768d538c74d90d3ec2ed422a5a231cbb62c6c6b943879f7254c8464ff53a2c8c972bb6a8bb1525a8a995b4463976b91321fd3725798436761bd366bc6cff08326672798b52e4996bbed46cd)
(k 9 13 0x61976ff1770311a3fd523fd8a749ab2b19a6b855b5d7a1a2a9638f3142fd61854ba44d957291aa14255ca5fb2b5cc3c788bd74a02286b709b5eba5a2264669034da043a5494fa4474b458a3445e9a28d21e81a6ca32569f5c85bc0c5f98662c345bb45431d0cd2e5460cd5e952fd186b77b8d116e2ed8a5ca7c30dfaa97f8ab13ebd2e44f9416aaec849a2b781c642a4f162846932d70b762a44345ae61a846297a5a9e254a6e92152c5284d513e5e952e94183f976c30b578976d74a8bd0fd2dd46638fe9f18e68a14639094faec2d5aa25b597487d184810fea17eaa4798b5749faf15cc7c8698e2d5a22e448932c31598db5d7a30c63ae41024cb5cc386ad428d3628cfa35d322e45bb5cc348af67216e1fd36bd0b762b5c6290f29d7ac318e2457ab90b63f82363679b5d16b57885b9361253fa9c92addaebd12b7f868c753621b2916f2b4744c96f256bad42f4fe17aab17ab717a9f4896a27ca1a9ebd51ae6063f47d10f539f6bd23e9c8ac974932de567988fa1a7f87b0c629865b8d5958b930e1e8cbfd5216a54a9cbf13c8e8932665617a9b10299929fc508d7559255f89592cd753a2c4351954b1c868bf1f6bd8c85fa44f317ed792a8d9a71))))))))
(br 82
(br 173
(br 99
(k 8 13 0x1ef19045ccd1f1343c2335d8e89923e2e40445ccc4589b808d35c94262ce62644e1f2f06898b2d8985da845bae454532544bad1272c58e84fa1497abe5d0c34ece4f713e47c2632f32568787bcbe32fd10a878334bba0b14a107723d9ad12e9197b811e50b366b1911e2fcac42cdd3e3347dae47da3a135a0a3e26c506f1b59aa19cc6c4f9a65b89f4d90f0a31ec854eae48e2ec3fae5f6504bd176811e35d15d2ecf17e8f169a54aea6cfa23a9da9e7b0875da644e9764dadd8a0c24b26c314963d9368725a84a3655e7287c2c187393352218649995629d29e9ca3645d2b1e645cb33b7b8b18796d1f25)
(k 9 14 0x1772f062ce5a7131ef1907f619771b0bb8c8f79285dc245c98ad70bb5098acd8da7c3dd6e314b76997612ed309755b14c31fa87a36bb4a887b14b71132d51e16c835bb4c7faec5d87f8db0d532b2261168ecbd2b5d83a4a9316268b25e4fa3a7faee6624b0b266789671ae8b16f2b9cc4da634cfd314978a722e57197b8c310ebb35c6ba7c2eca735d1623b2f3b892c74d74fd24378d74f91e4751335c5d92278b0cff2b8d92f08523daea0845b5e03251e67e8bb4053212f45c75d223a6b9775119a5dd064b490d78d8c59286bd25417e8478feab2edd32b87af43dd8643d76186a1176b98d8858ab7b8d78daf43dd1155b144588b8db0d1e21ec50489af1b3fb0c438de46d093faed3223c27d2fb190905d1848e54ae50ebb0bb2e636d751861ccc23a6b9227f61c6c1523faad7a62c3dd31721689a2e44484ba44465ab728c4be267fa2e660e98e9ae264e92de57130a3a3e5b0b6984bd2b79c643351e62c94a2a5a4043da7e668b90197c45ee28646845c9536a7062cac62cb6224749ecadd22127f18a8b92aac17a5aa3c85928428f73d888b574b4e1e11d43c912da9c1ee56b711d1bc8f45878c742e9132b3fb0c8787f28c62a2cba2569b9fc5ba8c8b4489b28c8b5ab5cb18be4d87f42c45947376ba7e36d1))
(br 187
(br 149
(k 9 15 0x11d69ba41a31979bdc8e825d6e6390157c75e623c689e2c51ee57976b792847b4c7faec6993a9723aaf748d32bc6897292a335d054a2caf6889f23c47abd8acd0972edfe57cf623330fe31cb92ec5d98a9918e3fd767b8889f2acbb7486ba224963a9f1d288bfd6f0308f62a1606896c9d4051f3505b2751e13aa93dd0458d866bcf622055b14d34ed046bcf5d30f14245d8a21eaf18af734c57c2cfa22caf3dc40b4e7a22f634dc5b96c8795f0b5e88928479863a2cc3478a931d32c5668c7152c318e44a0243c6f62a645595e314b969ba47b9115798ef30a75e9726189f628c5639ec29caf5e98a405193148b619a6494c51870163a3c3fe3234cc78993d40e22b74ece4578be1868f92863a5c274d65da7d721562e54f032ecf724a29d7a2ed2aafa18a72ecb718a2ed729f17292b1c9e8bb30e82a2a54fa1125f186952e552fd1ae9ea8a0e69f0535d9fd720fe63a7c3c4a92651612ce64e4cd35abe6e23c5796e61a241ad5e0d639944f19288f89b141ac7b4fae42be325ca9d3a2728f2bea72beb70a91cd1e4949579abcb71b)
(k 9 14 0x23c5da1e30e367726674a722ee368b0fb496668787e9253f666bb8f8628a35c8c56692c5d98a3f49d5c9ee369f24a8f90b47c85c961e0795dc7d0f23e7da7c8b998e917274c7c9990187c946ba1e2eca3a6ed745845947370f6613c53f1b9a899bf41e3357ec7c9988b2ec42977514061f25a9af42bcd3849ee4d444d16a9a1725878e928c8f8a33baac3a63288bec18b1d74866a7e223164a8b998d721e3c4cd6ba2c22c538891cc7f5ea142255ea39ba7e36d104e6171d9b87dc666642c7dcdc9c89b87c4c7d96e2ec7b62cce4a153192b32528f134de36c709bbfc9f8c851d3f190fb424a74fd0ca1ce435cfe0e9a0a124b4fcde3635c6bd054f0cd2e4bb7e8bb2ac9f1ed8a5bccc2de122367f6bcdc3f858aa31b3ecbb4fd0e4b03099cf480973435d8539a337287251865d8a14fcf63603fa563ebb1aea1a1630c87aacbb62c945d850e4a9e9fd871b4c8879ef250c39e8c392c6d1e27abb26e254b99ec6c18e8f8ca0242ca7b4c4fd0c3fb5d73391ee46c5e9a2ab2ecfe85c95462871b23645a9c50e36a309f8d93985b4c40cbe3f91e4f61eab02466e7f8db0dd317))
(br 149
(k 9 15 0x18a31d6f3310a5bc0c23d8e5dcb4ab89923cb799abc68a221a2b7969fa444d12dc68a228f81b4c4951e5b932f71a28089f1bc7f7e84b9dc5793e730ff43d064a9b42a8b27b7485d98f010fe37ae50a22437a0c37a55321a3010fe27ce637ae4222d1368de3fcf72ca0d6e344b70cd6293311f2d6892a4b6031102890283629194a972fd2664f61ee917d8c6997625428af487b455e53d0f29c7fa1ebb12a5cb1cf620687a9c3caecc70d153c6c29e5e8db4d0a0d35ea245d98e9515269b443fd0f5d90f63b15322d43f5ee8daf443d7a3dd0f62aac29e7ba558a3ccab0fb29cd24b5e874c3cb1abf1b68abc6b892aad7a3a4d15ab4c9294f24af74a93943c88d3d25629a22a602c7478ff1723dcfa810fa629b4a91a65792f8d901314b97baf48095f53d8a5cb1c969ee8db456e5b0d729d7a618bd2a57227d8a638c3202bd31d0a17ae90ee4b8de63b153230c748a980af42c64a4e4a980b1c54a9231e2627cc792b151e29cb93147b18a6b236428a72e4e680af43eaa492a021866b1627d5c8889ad8ac75ba7423d565b87ea14991255e8d15aa3c9da72a3a9eb7698fd2067ea728f6387ed1c96a721ce4a68939162fd4793357578af17a8f047b1682fd0b96bba61f0b)
(k 9 16 0x10f0c50eee9619731b16219b3388c645c88f4458a46c6d74c4c4ce321f73343e4a0a34a9d2bb27a469fa6bae46bb16369f074becf799a3a2af2585850e6a5654fa9c961e30d0f2ec9f0f6478b942b5c6b91d0c2d74591d25ed73b86bd047ea4a749453f498daf452636264428b72147d9cae48d86b5ba224cb162628f1b227394ec9ca233311b6191399cbe322a72f4ce024cc1fc7b2658a3c4fa4a895162789f51f3b26644e5e31495146629364794677491f6478fd2757223d8b350abce62621485a3e1f5392b1c7b8898cda2c4439ba66620287a2711969013ec7bc6431cd73ce5a99c4c44d370f97899a76f71af1306b98a8b19a50d0a9b29eab43c3c668d796a1f0b92889cb435e3257e263a48793e859ea34929d214ed727d0abd0e63790f3b92f1330f2d93b85d2636d109143c69ce6265254344c2e4874fa5f3d8d862cf63a1d288cd4888b72edd3330a74785cbec8baf9ff398c82dc8f58ced2f0bb2dc4ee3a6ba3ebe8791d97a9e5b18e21e6bbf57243c8db5d7a57d0f4bd768713e2869da7dae879432645053e7b28c5ea3e9f0b92c0c80a4a1733d277258d880a73131a74f0a7ce5724958e5d9f40ff630cd448fa875dd0c9da9efb23646d3e2ec96a369cae4fed75188ca033927b1b18e46587111ee1566baf4c331cfe1aebd276c785c951e0bb9ea546ba8635da631e172521e46daed14c846daed323627a8169ae41fe764750f559036baf42867f8db0dd317))))
(br 75
(k 9 15 0x63c2c434d169874d3d8f131863a6267f93e638ff3cc8e9fee91727993f1168ccc798d39c9577e82e56eb1b1cd30b74462757968888b7446bf131d28e868a3ce913ac588bfe660c555b34b91aaff7bcac869a2628ab5c88f6189f5d83ed72c742430d1f33748cd25a99ae43165a84aedab17074b446298f398e8888b574b450d948cd19ac52e468b5cbb0b12e5d2c79685d98aff1fa88b3442ca9315aa2ecc77494f7eae4889fad795c3c1fa6ac0e324252920686a9f1d85886874a22d1a1cb5298792d1a2d343c96a724e42a5d226d6f2da78e987b1c94a3b038988cbcc62c44e922687b1c1aab98c85cb563b0310f79857c65d21e687b0cc510161a268d232cd88b4666232cd0d166843495235567da3d87110a9638d35c986e91764359a1f6815cb562e44c2c58ecd30c3159a3a499a3a8bb54b75c9ae9f2723ccd51ec8f2de5a3351d18a30dd313999131aa5bae45ab5e075f23a6b9862671d2268bcb572096c5d1d69ae5aa1731d7e8c535c62b3499b0e2213334cfb1330c7bae56f4f2723cc89ba4d51e689c465a0b985d5dfa22257dd31323af39983145b68adc86b55eeaf21a88868ba51d152748cd6896d62c46663f4d57b86a8fabb1123e8911f5a2b71fa6aae45ba22c581bfc25a46b0c29e86cd688c315ed70e2cd628a7b0ccd1ae6189966b144a69eb97e857b144b52a428fa4e91ab9748cd0c59ca7a31682b96ac3e5769)
(k 9 15 0x1a3130cd84c5c27d9a2dda22fe2e315090915fc4c2a57e5ebfc27d7a354fd4957ecd17a4e942334bd8c8993a51162952c345ccc8486ba6684a72b51a2b91398693368adc2a56e99af6267fb4c669863fd1d5e861cb466c95a20b7116c39ccbe1a0bd9cbfcb909aaf4ff3d8d53f57ecd958bd2e4458b951afc84972ab222c38bbdc618b71a2c38e85ecd54125f496b92b0c3a1c341169d618a8b0cd75ecd50a2e435d6e35d6a61c345b9364be264bdae1bc8f12baca6a7f61af67218648c3430e2e869a31d2562e4c58b92d475a226a9cad61ad778879a567f26a30cbf9589186c4d5230c27a9c539bc116bd5388b61a3c5ea7c27cf64585498a12e328b24e5628cc5495498b8459469f9aafd9b1b07f9af411a31d558d31a668a6c4d9aeab5a85593f2b13e4d8f355b457225e9c9251132e4de7fce5a69b0d1a4933a888e9fc8b1ae8ed46722267f2a44ca6e82a707ed06563546bba65a5044dc74b9928699ae7fa4469ae51d9caad7b0f1197f866a7e364bcff1ae6691da4c6c92a030f5e83351d97c6c7f9434be3b0f8685f3344765ec3045a64a797b5c6bc3c22333b1bfe56545110874451aa30c335c878da1299062a463a50486d459a84b562ebb))))))))
(br 126
(br 94
(br 97
(br 74
(k 8 14 0x1f22345dcb61a2ee0e8c8d71670f0f67caeea2711438ca5a14b491494961e86d466a454b19767b41cb3948af35cf324aa48af2ce1b0f23ea8a369690757aeeb28122a15ef9aa857c8c59ca4bf8c8599cc5991e48cf648ec32714a7caee5a9121e5d8bb8388cc9c94a330f598acc6c8d9272ee5b0d7cac4495f21ae5b5289194a49d672587927246bf8c8fb24e91a4b59122bf8a8acabca4aee0f411270babb878ac9ccf78d85d94b1b74851ce7272ed072b293c3e4a0f223693598a8a1a44489774550632c120e20f411662ed83358782f95ebb26b59918acccca7c8c9acbe2a22b590af5992b52d042bd4a2bd6614abb60cd64f01)
(k 9 16 0x9b0cd328f2a723a6bafc335164e55e5dc1c2c6d2166f711ecd258b34ae4e18259d64cda9c3c295662a5362eca9538a92959a2cca77b8bf2735352483966851fe91891afc2cd22f7949232fcf78ed1417745949274ac6697f3f8ec94e3190409e2855387ba15361f2af47883966810b39aa5e33646f108da9d0a116bf5492f2fd33313290f1672746c54d4387c8c598a9988a778cbc4c457917453a863a3687a3d0ab11353da0e43c4c90aa791b34539f215e97a450f59bdce30d0b39389b2ce4613aa526cb30dea99152b3238684da34a92766a870bb539665d9792708b57c8d7e1372329456c529465e93acdef01046e6210680c8d16bf5491b0989af1b9aa354e20cbb1666514e41a14598b32ee47254c85dbfcf747c47cff5dc1c8e9ee20d0163896dbd575dc8ca49319a86b9c67f1b4d8a727e475017b87f8da6c2032b57839b0495abe4e8da3c4591d57acd4ae913383a3e8d87120cbb9189ca829890f5b2634909d788a9989c452871244f14e9bc579762748f2e94443d6624e78a74478e291579e65e11622c718daa40e278cac38c753a4552348abd7e26c48d16a91769908b8ca3608b9f91ba0a063aa57484cd048e91d2f9594764a8116643459cfe4a9113a4c8b3489c5eec503f9eea72ad1a21e7baad221e28097e7ba9c3dacc43cc791a1d3a2c42c67f1b123979d2c712333819e333f42bdd36b9))
(br 125
(k 9 16 0x207594bc3dd1eab25e4be4609947c36b2b3282978aba38774fd03096b3aca46bf2068d9032068daee5e23681a7e6f51892c0c9ac6c27d173f58885a2d1b2328dc0c8d9358f91b91b1c48e0e40e5e8fa36bb74a6c928e98c9ee207254544fc6546495154658e0ee4790139acc3cc958c9d256859a068f80a8c8091b74a5ebb31e4e18ead09f56a8c9f91b5391b5dcbc2cce646c54cfd16518c146d76e998a94465233990d18a52c65525bca524501102465255292280a8c9fa1aa4a4a80d662a0f23aab474a324ae4a8f20c5da0e8a8a2454bb599c42fe2a15b232888ad64464eb23598acc551952a44464e62571b46576252aca562ac1a28b125659bdc2aa79c6486a6b0159cbc2829d9be3285a6a12b8ca03414d54ae92929f8c55552512a629134926a63a7f018a88906f80ace1b5993abc2bd038389f2bc9fa8a146bf98b1d278584d53e7b2949112357c9c28d7e4ad4e4d53f318d903027e7ea313ec72be77671221ccaf91afc51646f726293cbe32b911b5c857c2c958515dc6dd2123418a8554655d9e7590a548c79c552a2069fa6d13419285da049113f92a562be475186881a3d0d2069fa56a711b398911d51622d565389151afc22a6746d525194ac723e46e5e2372f5380c71b97a9d12bb98891ac4578af91dc43a962529224a863aa457a5e9fa6d13418cb34525414062a4cd0327e93c3419e0653c45a7caf99a4e22c38abe7f1513e43535578af9f90f1bac84fd4e4fca5578a55dc649fc3422e92868af9f9190af2ee83495294960853cd4a598c6e5e25f1b4fc435199faac8192f4fe36a725ebb0e28c93fa8a82af668558f646c8dd651646e6b3f09f264ad9290a40c54c6e6b312b2244892546fa093112b4115f019ac557ed7)
(br 83
(br 141
(k 8 12 0x4f976e915a5d85db068aaf24aa1935495d2b90e64d49490d9aa4b591124fdd341878b126af14f8f1286715db345f892b34bfa1866c951e3c4609e2224a5a0cd46087952d25d31d10a4c91a4750f11abb388bb1cc2ed1aa092d12073aca25720bb631cccd0f22dba54a434399125d89a9c4858788d4fb34e92c5360b93d916790a581ab44fabe1be5ebb0a0c94a5a4a1a50e6b0f43cc498a6e4d61e14a60c950d4a887a7ea09844feb29a9c59a304a52630343446cd4468a92dcfdd24c5494353f4ae5ed7)
(k 9 14 0x2ec2bc66a2e669f88b26d3b818655d93f0a39dc0e03250bb8389dc1c6693f6bc0e4a13598912cd1457c90398bfe560259ceae668b13c68aaf1fe5155e2a2713c59abb91c3483a5641cff334e95d89b19a48dd28b272669fea39f8a326274bfe661e2b906b9c67ea09832502da249aab271669391cd462ac448e28b5fcc43997f0181859e46506661476f2167f017bc741fed71ff3f4586b9fe952aa7891b2f33576554565af250d740c34438896697e4ec4495a613c8892b47146cc45054a8e89aa82956bc060620440d04f108197a7621b579196395da49d90d9199a5f92c48d2b8691d80a355e4c49fa6619a4da033f9dc1c4d93f66c0c56a1a4ee62ff51c54246cd35c6abfe7e287231d24b12a11acd6a9d29b23a7f9e691a2c5897e166b9978919c59b2b5783be6626d3b9fc1c9dbfd4648cff28c788ff48ce2cd3a4668c1518d7474cd4c51b2f5d9312565d9af295041c59a5fc74668cd469723fd473b81891d1495bfc9f97e216031d7bc6492a6a948e924683ac497a529a94a91bc59a4acacca49593350ca1a1eb266cd49a951506562e6da4950d406b32f6b9293a491c343065e94c65fe2e48b33456d668cbdca489b21686e98e92f0ca3c9cc4fd0a59cef19b3f3fd6ca08f2589410f33566cac0879ad0cf2135a196d0a10ae90e2cd3faac14a2aba4cd3f840d0d21cbc9fba49fb350a9b1434bd0e7488926a8760aec0ee651e48d9789b0a53fe7e85748ff58a2e630f))
(br 76
(br 146
(k 8 15 0xd715e6b99a7121e81a7e8dcc4c10d21366695f231d2b72d8c11629899c2166258d6501378951ae57afccd262e911b9889560d647b5515e1368dd656e428b33a46bafd8a087ba4b128eb3312bc5f9d2d713e5195ecd15a43cd774a96d25115a608314e681c7481b5c2564652b36a218a913342cd8a2cd5aa513b46d0b4f8a559893a070b5bb5e627923a6b8d76085664eaf29420707acb5c4d95e6bc76022ccbb0a5116d7598875d85d9ad372f16654d76e908b6bafc4da8e626515a6295318a6f146b7176519944fc91acdee51c75361847badc2b5a67b91d87acc1cd1e8095ac710e979d2bb12aa35288922b530f34052aa3578af2942ed4ae924652a559a42c958de54d3f4dc3c3367e95c6c26c6fa98cd3a4bf30c0dae0af2ce1f2b11259982bb1465796e1ed7f1b42e4f41)
(k 9 14 0x47cd71aeb30a560a83150bf8ea2a47452a2a911278ad0692ad0a5474f7a487917f1525f3917f294890f4a40e72b3bc76a24748eb5c4aef24bcf7a4c9e82c50b72ee4635d0f59945838aa98b3f5242247348c91d14ca628a4c9d4b412462b54af18eba49388f2ccaf05dacc6ba0c9e2a4fd515245793f5bd5459a8c48d5e6bafc5291e59bdc26e7e4293f49d4ae98ec049189b282b3979152cd4635d7e1234daec4197616e7f9cd23aa994aa89b2ccca850a3166bb32a95d21bcb70d75f99a851367f99b1517e66b54a0959504a232a951210f2313634cbb7fd144397e5b8bf7fc545d98e1fc8b2ec599e4598655d98e879792774a955a46c5d869cdc38aec5dadc2ed3648accd618e8790f5d9bc43d1654d7665438b711643ce6b33ccbc5b98e12346d367f985275dba420dfe42d1b6bafd8b3114928e769792f25f396b92f4adfe35ccd19a7fc544d9af1b98893d24336ae93ca539256236521768d91d4449c57c8e8a9cbc493a2a91c04878b73989b638555d837a6d4642c5fbfd2345cc69f0d))
(br 69
(br 127
(k 7 11 0x115246858bf8a91e4bcbf6bab487a3ae92523e6562ecbf91c34589ae4f8589bc9f0e256a1d765188aa3b035fcc41630b22a8e9af375690f475d226e2a7378a887878a32fe16ad23a2961ee99893f29495a4697a6e8914652a626099458a56335d22a273550bf8ad255a28cbf98898c3c98c75d333)
(k 9 16 0x2fe4a0d2911e4789c58b2312a4798a305d2295152ee4b1b091afd5a62a4a295d30b149568bb928489bc796292974c1c3dd079491b14b2ba0a47192462475992c341e4655691946c85a36ad5185da24acb1443d1bacab42eca32cca232c065e43cb32edd243ca7a8c184bb40d5ab120e87a168da46e92360fc87918ad10e651d25195a51528ad2cc5692538aecdf2f4dcc4599ee495012b5462368192c5693f2304b3898a5188ac8d5a6f5f91b27f235ac62966f71199f96b978819be9ea314997a9e18480a1459bc67ee94d85f9c4379828910746cde55646ad216a30f14043aab489a39254066a405028f17e404817b90b51acc3dcbf48859bdd02c5112176893790718a4b2ed0246c9fc2e6ae95788909ba4a511e6d2524accc4b330ab43cb1499c0411e5192a3280bdc7b879244610751951e59c944fa9f315686119602a305d94662247391ccbba09822b641cfd4f4dde280ba54b1d0918a857a24952fe4a474a548e322368a8e32514a474e319478495365f9c43aa6a5291b42d3e8998897d6448afc958bf858af0e33f91d3e1a474506330309f988af27d122ed4b1b15e4dd7e9fc2c4cd770706122499aa57f2374b348789f8d92d40483860a0283cce1e2ec49582af8dd652a46455925579c44d8514fa1a8ca249aa5219e8295669374fd071363792552c3caba6e27c9b9fc6c928c11bd2b2913f8dc744dd39137414094152c2c55d038584f9448d4dc4fcfe37357480973fb588eacc54cc5159ac0c4c66a505359ba8e1ec4ea824b9fc6d7e1373f07157ccc399018a9524ac574df535988526335101529bd7618d534dc3c4ac4d8953789b52d242a66335a0c6c2be56232af8dbce5ed7))
(br 146
(br 55
(k 8 15 0x4bc4f9473317e1d27ba949d5b86bb4d6651d6c528a50c740d1e5ca756e1af0331cd33dd3e14b0316297b4d6616266c8cf726707578af334a510ead14a8f20eb9101529075cacd473b093bdd6e40ca0c9d7e1ee87a7c87acd723dc9f1d2b7206879a6b35289f29ebf6b8f70e9528f743d3a29f0f4a9cc5fc5420258a749136c9d5f2b14a10e6bab49d5f8a517e9d5b8cd14a669733b1cc9d8739ba8ed74f84486bb052a7324e6b57893a6a2b4b99dd5457a4e66d1c47a62f30915f87147c75471b18a4bcb15682be5eb32362bcd33052d4065e87528cd4f860a5a91294b351aec2c4cd919461d266abe1e7b91f41d2f56c8fcec1852a9795b7b92f41d63236993b1473135c35e6ea39cc3bd47153363646c19cd32769e4dc4e9474fb7cee0619c2ce9f2346c8da5b1f1626691b74c3c10244acede54e1e81cbd769b)
(k 9 14 0xb711b3dcf6bf25a5899a5f87c9acb37baac5d87334cbb598792ec6734cf755a544742ae1e819ee40e37595c844cc40d5124ad059a159504f303095a087bacc6c8db4dae9f069accbf4899a23e85acc4f90f075ca8c698f75b8f7558b71ee77598ad2e423f273b8fe95518518d651112a09e53e1ef392822ceb30f0bb9790f40cd346eb2d71ef0143a9418e5dc8d0616f0343cca19d031fc66b1ca39f83fd64a320e4c61ebb968d72dc3be823beb26519a748a32c6b2518d92f254b1027d0a872c46ba56b24b10e97946a56984fceccd059cd4adcfe831d7ba6c34c98982ad6b99a404c1156892c55e1eebf2ecb719a5d9a64edeeab10f41c59bdcb19c8bf236a9d662a5dabd222b2a392c0d27395c8cac9232c8b3798c19a87358cec41d5e59ae44fcf755b352a074c751258abc34d0ad71121cd2ab90a25892a44b34ac94715387d655623a5cbdccd2883e4e71b5fa453e13e4b204b720e45636af20eb915983b35461a70b2631b47c57a3e28cd32ee0e21e1e27ca31ae878dd6431c47b4d6e27695b4d6651835a4495c055e35caf15eb35dcbc428e63f91b5195e5dba443ed28c8891d2952368fa0b354a53))
(k 9 16 0x1523150152a1c54afc418b920d522254ab71fe1febf8aa3e0a54a9dca1a628787aac47cef10ea541d724557ea323628e2a1a6d7568ff236d74758a4d539475721ef1d35e02224b9236c5172a3172b1172cd1fe8fa468dafe629f03da455a4e87ba44629ae3a5729d1de5ca0225673749017ba956e17f1d2e4cd17e2031d7bcac7bcec5299a5c9af1b4f91941c938c1398bf8acac748609cdaf1b11583a36456566b5788095a4a8955299a5c9ecb3aaa989018aa3e254b98ccec568cd4a8a51d3074c5731b5184c5013a54a4fa244fb1448880cbd1b43946ad5d90743caa8af27daf1b23614b2717f1da489bc5448c9c5fc76aa2fc8dcdc43c1daead21e34c9dabe0ec504aabca515e4f947378da1e47481b5caf83ba446d4a184791364fa458a17669a6c3f8f29f5685fa4446d9a9f16e43d8e4550f69a3634d1b5da941a633c560623c67878e9336369b44cc474a2a2458a49d2a1024e94a831824e84da8d026504dba457b36aa15ecd8a8669d23b20d4a891764d8bb2bdd24dd5b7bb143ce76668af2ce4e95b789b12aaf335aa15e8925449d2a62a457f19095146a58c8b3883a5e8959abe2a43c2ee1ea5988892545da44958e95da964e206a524449d034ad22bf3a44d94af78e90749d0f09d9dc0cbb6bc06826f)))))))
(br 124
(br 98
(k 9 16 0x142b71ae23af77faac5b89521d761fe8fa1c953dd56a51ae2369328278a2443956236f179a555e504f11e655966439e54a27c40cf75596e9b0f721cb626c873c8893dd56a530c946b9364acf35792317657cccf315e4a9ef3b4f84dca4f35b90e25e7b8eb3b0ad2ee5e4792583a1c2ee66f3529bc5f96627a979414bde72b2831b5786ba74af07f8bb159da368715e953dc8dafd3e15a95bfc4fb5c4f93a4d98c4992e4dca426deef35b92f3dc31cb32be5e49531505ee7513b2991e304f627e36871ee4c4f246de2f3529f4799561c5525091b41c78a22f35284387bd06228da96621e6a53dcbf8e92f4449e97f0325243c1dae8b0639a62cc875dcbc8d95b1534188bdc598b73c8a7c45ef1d4d88f95a445e61bc939fc98a4eef47d773d1a62b4f3638509fc6f0de32a1d772f09ea726550622f752849d039589b9792b7badc4a8a8a931d7baac5492b81afca89a6978630e29f438a15052a20c8fa469f24e91a3e875faedfe12786a3e88cf46988b222875dcbc5d92b44606bf6ba6448d1b47d524ac83a2c5590745ccc3fd57271e695abc1c5421fc8b4c90ebb9e891a043ccf27112383a37412aa1e72ba0c442967aa14a8af0af1ce57271424a45095275266562863b1b5f9271062fb1f79c44294a198c748e8a0c953179c6deec3)
(br 97
(k 8 13 0x8f29c7b97e12b3cd1f1b4256278a742375558896a36f35282fe369d1eea511628a9fbcc93cae36b1929f48d9ee5892346d2b12265091328632ac515627538cb40eabf8dbc53b0d2367b895a47450ea55cd61a4d67a2128dcc44593f959768dc3458cbb8692747e128acf48d91f9e91b86bdd0a23a8fa36f71ae5d95679cf54aa1236266461771f176399ef1b23f15a4823f1154a2a93a0c99a4ed711f889278abcc83a561ff09938439cc509327990e5d8f87b15e1fe3e50a6646bb9e88b1e71b48c2be66939474acf38d9cc47d236091f2bd62bb23646de6f79287112796a4426622a90af58d7622e7e4d636156bb23e5ab123e91a4e49e56515358d8973fcaf5da861a95)
(br 95
(k 8 12 0x1553e95558cc422dde5387558c343fc878681cccb491031cec69bd563a4748ea9c40caf959763fc8745d3e2a46d2323691d1491a373584a8429e3a84a7a49c95a4eff35c4d637098692b1478dabd0918278c74d792a746b84c90ebb40dfe47d1b48e1225aa4c351d11b8e88ec0dae2ec45a3b037fd54ea1037f9036ba2c8ea9c5d8631aeab21e4f099a87d12299091abd1b9b891a4c74282995d9232ae81cdd16ff0fa45b5e2a1269921ca0aac95acc8da4f1d08da1d7646e4f090758d9413c532af0b72649f81b5e4aad045516265772321b2724a4968a43858d15331b5783dcbb257039ec44459564f51f5dc543dd27959561ef2b458a7265770d7f895aec5dc7c4ae2b036b81cd0f1b0998d8d755c9c133439388fa1e3650c8721a9991aee1295)
(br 96
(k 8 13 0x10947493a06d70798ea56147036ba9423ef784a3a24f099e88b4bc47e12f7073519354550f5522a6ba133d46847e128acf54aa1079a9c9291f49676bb5285dc95110733de9249cbb92c6c8d92511b55918516565064e0fa8d296473d79c555e043a663ebb7f85dc7c52c5412ef38894123429d33505e73d8a9742be561bc9e9f51a47d32736b91b2cc458af2ce768d9cc9da5c9aa4a35e7b2711f3d88fcf4ba46d270fe4c89dd550f1f39857c9646bb84a54499560eaa52ad4624aa535c92c9cff11f4f64e47d7709438ff24f09588952bcc715e4aa4c4bcea2bcc72ede6a514e116a563976b11039d9164950747d7687a7822d4aa71554551624a6b52abc2554a55452cf525439093fd62bb9185091b09212972565590959c9deead)
(k 9 15 0x21a474d792a74a50ff35cca8a8ad956ff22ad74294aa101ff4538ac61a26d090e2455452ecbcb1a363be12a3136579452c75584ac54213245c34b10ef29e5e0ef3346c3b96677c254658a850a2cca32da32a1c1bd661567727cb35183d91f51d6441d6681cbd0f2514e23eb3a496248d1f4567aa15286f22c3f95e59916991425588b468ff424af4c8992854b3d2125594aa312f4448abfca1966a54c8af46d4e3fd2346c435fe14486a368d98cbd162228d2368b2ce128712222d2552886a2dfe18c6f3fc3a8e2ef84ac55a494156714594e46c9ec8d0d24a86a7b2710d91a23454cabc5395644532d727a2c4ab21a874594e143154449ea92a8c7c2a68b0d4cbfc456923cc999e94347c93acca09e2d792a942ac869de7f8878fa34e248893cf52525b1f5288f891a4e8dabc8786a3486a3f2d0ff91a3626c7321e3f55588948a59ec7d1b0a59ec9d2350c252abb02dcfaa12a43bd467ba648e91648d11222f74cab53646c4566ead045c8e9f0d24e25f413c55b25578a0c9d490ad88856977418dcc44fa3a46de61d49f2ecf34481755bd5d2da247997bc48dac55b25528247452468fd5542b124a9d02dd3e79cdc46de6ef988b192a9446d2751887295627bab612c7)))))
(br 106
(br 134
(k 8 11 0xa73142c60e27e362a4b12665ebb03bafd3225ebb12abf7dc9c0955dc9eba2ec5da644c8fb3ba7abc29d6e29c98a6491a2d7e0b143a2ca72a298a6576ff2522be464a5315d859a46bf262276a1acce249d2326ab325296c1d2abb58c2450845a0e43c8b3692f1912ea1538a72a24092388a54990e241cfa4654eb111548e9e27d2ea15789913ea11299f8a71dea198a457e46c55a2c3e8e2b1262448e29909590993a5eb64a60e27c9991a5576cd)
(br 119
(k 9 16 0x14ac10d63d946b90a17f93b5289728d72b70875091b4f87b46d46bf0a35c96e2849f0f6a35f84a962236913348750afc2c53652adc4dace826f0ff25d8228d72294c12c4465028091960891c65625b1238c9ad5e0b67915e6b252a32624ee32b15b83dc644f91b51cc57e17298ac4cd17e9d92c34c88abe566b17234c93a8d6628d6e5f9ec28d6e9ba781368da8d42b72fc4ec8752b142dd4a4f55e464f346d46c11273363246cd328e62b111b5f8589197996c9b57a56827d091a5c50c555e232af7f859bcc8da1e874745063688a3aaf62850c54489292acaf50c74456664651581bfd7e1631912b8aa3a50636505238ca8457d2921d42bf66a2c40446d4659cc58212b3fe622be03151168d8ff51949508af80c757e2628eaac7fafd8a991462c487a36871318d8738ccec91a36959199dabc48bfd8246c8aabc99bfd7e0d395c44578a369c74978d39593b21e671943c21e6210f33398a2c442c95536cc50a28c5651198a1d531b5c8455232c6668b08b38cfc48c2ccae322863aaf15f0f07da08992c4518e6b9988a2c6454a6b3115f410e65c95f4950c6d9aa7)
(k 9 15 0x1275f8a75dbfc558ab5da948887d18c799bcc54b8a52fc799413e932c1938b113255a942367331b05235dabc12eb15d9114a453de66f5784bbed56b90a72ad7e48ca55d885a2297232a5222a0c8d5ecd09ba855e2368f880bce46955d9092368711546d42cd5f9230bb1fe36a71238091b98c248fa36fb5c82ecea4c956bf0f75f96e2c4c525576ff13b142b13dd6e5da944a9152229523af762abc578319e655cccfb4b855a5446a46bf1f6b15dae45d8b153a324487ba36bf08a9ae6eaf5091b4645d95f114a8446633317639a9d72cd95a7c4444ad4f191199192b3ce2a8388321d4ea1578892847ba9d6e08798a243ed4a2bca595a557621e7ba944aaec43abd8a1572b10643d573f04fcc636236cd236f79591b143199fa9c5da5a4ae367b919232a79fbed72a904c962bb34c51cfc265471d4d880c9ca312b0f08fced3e8ea1ed32024bcb1256564bc264df271024cc7e92bb528bb06b4092b2b136858bf06f3ce8295959f4809761e471798ea8ea2c3cd0f4390221c955da9c4f5495092b48d1d49e0299579292232b2324760e91855ac48787a9c4f96209f9dc654625f019392b4bd275dbed724c42fe462be4f0115e25d7242d1f49d461e687ae5625fcfc4fd078e85ca5cd305ca04a525676bb8f82bd76951324aafe4f4984acc31460c062a2025d8b6cfe827d3ee3230443cbb8c8a0adcbb1767dace02a5938a4b1408b28a94995dc040fb3b2ecc180a8c26602bf8e84557ea122b3d23a4ce22c516e25576255155fc65fe12abb14226aa4a862abf6691d27e5f93f192765f97610f110f69dc769e7d2522fe322ccc188bed7303)))
(br 82
(br 154
(br 121
(k 8 14 0x78a54ad1dea111635d4e142af0b298942a777b04539661674929cef25e4cd47010ca78c951211243acd5a1ac425decd5091b47cfb23ea1304f14446094309109918b393c052abb16622d42284c14448ac052ac31f6212ad2127da56923ec7ba8424f09a48a322e6ead9892324efb1424ab0c9389591c2602204511e46521ef192b1c88a1e848639e4f1ac87321e84a5c8faee7a166bb24ac7978f1166639de31cb33799546b9)
(k 9 15 0x1010ad23d8e59c9419ac727e3649c74c6d770909f424af0ee4fc6d762b4a323d8efb0e92855e638e9285825d881c750f59817d8e599e4419b480a3a8a89f81a366b56a2c3bd310c26099b495688a8cd8da1e2ecfb30e3f494a891b1c87b0ca3084c8d8e61bde0220645b043f93e254b6bb08fd8c5b4ab0c91acdd230433636c72ec28d8223ca1639660b392a5576610a12b49549501638ad2552513e3fba576fb15a4dc9540481ba5820d6ad2548f639764750f59a2c598b33de0274897d248dba44ae1f014ab0ebe750795688928495142ad5790343c1fca34fc6c3bcb3878b36bb4d72236a715a80bbd821724aa7c2e66250c3da24b992c3c848b128251928aca5b1f7dab44593149e4a8492349df7016387f9f640e03152627d9018acbc84c9c599ae98859c2531a1c3c9ea022cd434c61e50e13231d225489195ae224a798c6c5ca4a2bf1b4b5f71f5da1c46e929ea021ef010c174a622ee03150ef27d72608875dc6d4e11598b1df623693d253d13e27e37314061218e5dcc47b9d2c12c47bc0431cbb988ef31c959766ba55822b56231cb317263ac447b04a369095668b374bc64b3b15a47d764fcff3bd1f5c8b911f5d90f61a56ce494609de59c04ad125879033bd46b91862870f47d7695ac881b04c311f3d94643aec5d830aed2a47c8f9ae59c3d7245459c3d1f509767a187154751f748ad2568fa559a30cc12cdeeab))
(br 99
(br 142
(k 8 12 0x23c95c9449847974968b11ec3125405024c525ae92530e927526292ceca8a9e2a32540847b0c40c96922bcc11267922ebaf3022ceea1a49250ee5683b50d24a4c04f299079cc6ba262892b6924643e8993cd13317790311f1b4ec78bce4a217495c4598fa9924e97bce0246c848c13c5313ecec4be4af35ca8c92a0246491c050a24b5b4ee72216563cc56e623ce325f2764ade6b926260c96baf704c577491e25dc9512232ef13279d25422bb370c23cd43491313c5e64c88b28c955a13779a2c79c944588926c2897ca15da658acd)
(k 9 16 0x1394bd0e1f6b928a7d7989cbee77191e62b4b323c8c9f677252025688b5d9011535754987c9427298dc55a5d8aea4b31879093ee03232625255a4961e80c2d0e0fb3126325262bb15d2174998ab4928958aa160fa8125647014c8c50892e5f7314944563e46e6292a12bb2ba4952a49509a4ab6762932d1493bcb9879498dcc4a4a631505119487931859e6ba206932579d642ec66cae3219b3749d2f8a858a3e1e2842ed468913e8f116ad8d897c64508fa62a4a4aa7c9288cc252abb1091be9212b2326292a6f151f8929f48928ab6764dc95a8695236c522b49236334f72f9479b91b43ddf312569194640d0f9790f7bc044aa5e7b8a32552f3de77253a89891b48e3292a7c92946bb1278590b3ec8b3062a2e2ef24f498dab449e325243dbbe622870354c45d264b0f2128ca4a9ba5e918fb93c050e22b492563355a3bd763dcef87cc4979ee4bc95286a494336b355a5d844a0466d2493a561f252161ef3149497c9e1e3dc959188728c958ac0533412560754cb14438daad9b90f3ccbb28ea2c64ad1e697b15de4ac96c24a09454b5f65052d9592ec51e7194a82eebb310a7cc49ba3f4525b394392b79becc35c8a7cc49384799662990f798a8afb12a79b0e0311))
(br 119
(k 8 15 0x43c88ab451c74505119592b20c10f1b3992c3c92a1fd0e7b0652850e8b5383ce367325d6e1632b236959cc2866e2b2a09f4a143a2c2b323809ad5e1ec8aa068b15a79c6d4649d1f28c5097556c122a4b62224e4fc544fc6c4391655c3ca78a9256ffa0c467a23ad322c39ade5e10e9da4445ab446d0e46e769f47449e222be36f3acb144f6228e9334ad27a0869a665e3cc26622a0a54505119ea8c79ac428dfe84a3a283274753249d1f55893c451d79de48a1dca09fc8b2368a9098f88fa3296cf62246d191d4ab266829513e42455d04ee24e8fc25413f91f102a09f45937a8ca092747d115067a8c8799f662b1b19254751f0a337c9c565414752737cbc4751f4f94e47d2737ced66bb092d641e64cd25431d25628c738d9231431b4591d35d055e5050915a5058a45131ac8a1464c54c63a06f4ca84c5a0d8d76cd)
(br 129
(k 8 13 0x9dc94538fb0b2a711e4f9f67719216112d727e361833d52497c043153e0f33b5985f20d53318a843aec5a5ae878b93050e2870f55c2c4c4c16ba033b92d649ea362767d8ca4a66931276264a1a1e1f2513e83c6469a661424acf5251170197c544948a57d2f43c6d7607d988811ae599ec5422dae4ed4e51d2b39c6449e56878816bc949d895ceda60bf3b3fd760df256ba5583411f65158a46c334da2c92a62c567a24e97aecc18089eb5c4fd15271824dd1653bfe3218a36cdd015c429d8225e7d20c3692f2ca9c5661e97c0576236a73ed728714e3fd16ab0ee549459b86d2cd4e80a6663110bb18a810a2b39d8b708b62acc92a92bb3a8c1166c524aa4aed322025924a80aec28956b9518a715a50d252509922d7655b159b1d)
(k 9 17 0x11b5c820e2a79abc8db5d8a265233cd87591d2464e923295618ab1567b262559ae9962d048f92587869c548aa13279d92743c87b4e161a65dc1d0b202629772724a9790b2ee4f0fa092d2bcd349c496b70f06f5d8b969a8c27d3b85a4e4bc84d0e1ee98e849676a314e378f343c92a6256e331d7b95e1e72f1ee74c752345b0c13e87d051d7b95e22aad2630f22af30489de728a8c31d45b1448d0f08b264a798c56b213b8cc8d0727298c2d0fa089dc649295b4ee32266627d8eb4e7eb321e1fe619d4f30b392cee3212a7dabd3334c629824e55e6992e6689d18a61a2caf54cfc6695d74c9c5b862aa556f7057982e93364e69c2c0b161a3d66334a91862ecd32da16950de4a9ee589d2b33a9012a46190c315666f4c84355c3c668bb3344498aa90c13355e5d986953a9331ba0869acc5698a27d72d73fc35e1e4c5a630cbb2bd532f15a2e5e6b115a1528362b34968c5166bb264aba091f26496bce7a95888a887daeb143e94115e51629722e576e911624af3578a75db349f8d34fd27748ab24ac57bace3b2b)))))
(br 88
(br 74
(k 9 13 0x15ec70deb9126c33fc848af638e949587410c3848ab27d733518624b514f4ab8c7338c779d765249d092ecc3212c7a08af3fd3b0f143ae45f8e90ce8763c266a3fc39a4eaf0ff9a8af86aec4c88b79b1c5d8ef176c74387db1de6b91763a8c74ad0d4cb0cbf23092ca4ff4250324a2be52ef5d88ca528b15e878b1ca5770d61c1c8ca124b47fb4c41d237fa2c93bec4cca7c9d1f24f437792715e43c8c9d90e94c1e1b095d83cce649d1f0a72343c258e2333f1f687a3e1d27591b1c21f354a67e4a60e43c911d6470d25286a32244b988cad86970875f89abdd27087cd48b25d0e39b1c94a8247d2788a4648d11504ea9aaee1221425c6f42909494ce4524a5d10f789f627cbb84cd5724fc63a4f2b222f313654d4355a570f61acc598875f91b12e4ad77192324b846a168ccace64ad774524a7d8bb779454d51195c9d5e176e92062bca795977197f90f0f38cb1c9a9414a61e888514eb414a6332b61848a5c87cd44d64a08791a4f412373574a32c7093d3c5d9767a9285d8cbbe12c1)
(br 66
(k 9 14 0x56b345c8b983c0c2471f56869c8c4a60e2fcd391dc4fa1465dc1c84a5d72ef0be4bb1c465255f8ef84879a1e43e567d3a5862323ee235f11947e7694a47715cacc929d219a975083be321de7fc6656aaa5d075c90923274879a567192b0c888bb4ae3257eaa2771941e4ab959a04568c714eef5c8f192894ae44ad4212eef40d733d0fa2e5e32507d7fa1214e84bbc97acd7319b29b4167456191146d551fe2cd87193e8ff236c374aa44fc7bacd7e4ec22e46bf10759a5220d554954591aee122fc21d1641e12bb7f8459255593148c9763ab4177234a6caa1094cfcda4ad2e46c8b8388b91a9d9a24688d152524e43d6621f299f89fca60e1168dd149fca6476561c342469f2cce65d90948c22d5a50a12bb7f8a70ef4b9564f85194445a5d8e25c6d53ab43fc9f5594e918848dc874ba859a14f0d26220ca70ea3190e978690914f0f59a8429e3684ba5860ab509b4425de3ee06972564acab878a15dacd7335)
(k 9 13 0xb344491a621767186841cc5097489729c4b976ef31d72434849f661ae53a29c9ea621448791a8425c9f3c85da073d4688d2aae59a33417231d9a97388b9334da832466084c6121b5f7694b4e2870c7438975ca342cd1e4684a4ab98a46cd458c719a9f48cb30ef2ee12c1439555b35083a073b23323b282e93e87acc9dd961a2bcc342491966b99a84f936b9173370f29a9c4504da86855c3e6b311654d53e3bd3622c9953c8c778579e61b07668938cd83d949dab2949144a4da3ed7448c5dc1c49cfab3aca530d0cd45906116712826d43866a6c66a1cf33556c949a8c71de639527d988a2c0c60a46ef8c9357482ee0eaa9f49fa8612e7196aaa0e29748e6b0911e424712664624697aee0f450c39acc61a424608ff5f8a2aa5871949484ba44258e48d7e10938cb5454d5870d4e854aab191193889741d1f0d6690d0aadc443d758e495de868b324e4bb1c6396677aee6b091310fa4397f0d4593e21288d545dc35deff10d459de4f93148c45a129763b355a75)))
(br 76
(br 142
(k 9 14 0x454bb1762dd22c53dc35d167b8ff5dafc2bd122fc55509233fd115687b92eab1ee45afcbb62b345f98612e939e3013a53a24ebf568459362dcbf3a5235d1d2816293f17693afc699274eba4a8a8aa0bde563a4650f7398c193c94123275fab43b8e93dcbf938f74d986c5a4acc598629ccb316c9b5b89b5d81f4dec15193115a628ee4f949256b759925404da91262808c11b64a5552531692d75f85da24a12923693ead08b2857e4c55652576c566c0c3e828cfa9d808a32fc8550881a469b0c2f708b57afd5a1234dab49d748bb49420d7657ba442a843d949378834dd2591a22ad668b316e48d66f73a4285761bd234455acd62b1c5245d5d8bb2cd8a166bb31d460b63d884d746d5d9f45688b27cb362a4448eaa2cd2392a2aaf5f8af1413c64a8929242a842862a1d6aa92ab422d4224e8dd04a15f89f2c6a15db159aef)
(br 136
(k 8 12 0x12f10963a545990949e4644afc424d7598ff3362a334c319a61c54b318640dae84b052b3d1de40cef19a3bd035f8c32fe367baa4fa2fccd0435f91566c0c4bcf74d99ac756cc493a620af5f8af5dc9dde1832735e062bc545414ab0e57011316692f08dcc552bf152cd0d7aaa565635cff4bc2a5fe4c5aebf262cd0ffaaa56062fc98a7aa0bfddec511f4ac5799a7bc9d2e47c2ee8b2f0c59c90156e8b2759838a9ecd49c5784aabc82334c730c6695ebb38d16461165dafccd19a9b19ac717e59a144595b3be367bb16630d)
(k 9 15 0xa2ace4e91c044fc93d256663a072520659881a1c81966e95d891a1c48e12e96392709f2a4c798c6c5764693c24599de48d5e4dcef7fc557ead05d9527d11b18f2398ab48198e548ad84ba4ea5244fd063e8ef27cbb44a042ecbf31cfa52523569164a4c43bcbb40a92890ef31e924c552ad13e5d9496386d4c54977a862acd1ae1770f46d9a43c87c9c5261ec35985dc6d0f10f46d7617c6f48d5acd638b305fa5ebb8abfc8d97e26693c551b5db35de42c4fc8b3de630f06b9767e959df1b0cd3fdde1747fbbe62176931554b1417660abc59b0c59b5c91b364a3344068a669d44953d799fe31d865d8a8ef18254d672705db1dd280c8e12951523bca4b1d4274898c561a17e3c4fb311864087fa12bb10ec386a850a43431d7645553312a2454bb818af63ba44350a4c426d250d8aa859a0de7faecbf24acd043aec92a2abf86a2c4257e49486c559aef1312632321a3fe63155faa425f0d1d3235d886b5c85a1aaf4257eb30cd0f798a93453a87ba6c78abc9890d91b364a1d2af3362ac7568e91c466bc435d7e45523434c761976a10cda894917663ba68217663ba5e25f1522157e21aff48d763c58e7b109a08af35de243cf32ecc34248fa12d750acc1862365d6bcad0350a4a1667dbcc8aa1ec730cff1032e91f39b5e92c14a87d33486967511161dd6e548748e93cc9d66910bb2ac81afc5b9de1a7790d2dd8e2ec7997648e1e9b21ec35989fd3d2346c48d7e6527e8d94553311667f9aec108da7f3122a8dd255230d2718693c3d663fc5db35de24643d0b46d52cd63d0431c2ee630d978d730d2a35d7e2acbb0bb428babf66a858b29)))
(br 70
(br 154
(k 9 15 0x123a7cc4fb4d891a5c448869c52e8784ab4869427488aa851622484ba44a9d3157dabc2bd4e4c5124a89b31c5498ea31fe6b8895790d20288a252384a5445a124f62229e91a2e622a48b80a1d5a4244d8d72bcbb2f2546ba12a350aec10ea14442862a55e628b1eea77f91d2033f14247603232228091d50c555e4fd15050c762a2a481a168da86628b27e8a8a4a02a998bedae07f2ed5643a2448e029d077c9d1b48ca215ebb35e52a184afc1f653cc5d222cfb156a71034fd1b48d1648cc73be1253d5453a7e9187d94ea922c9994e9f8acf5421291ae7b50a22bf0389428b222fb8aa46bb088a5d234567a43d1b1427dc569246d1574abd2acd1de4f898c3c98c6c5d9d32314288a022fe62ef0bf9892374b1e120af85a2227eaf0f6bf8daa42fe3674a7c97897a7ebf8dc0c5867e46e4688850936cd13ebf98893c244fc6dd2c77d880a62ef263031de25f0398c442ae7e3348798c3c6b8ba4f9032a49f9883f97654cc5131b12e7890f6693e1771b54c8d4eb91ae5797235cb9818b97785095a74bfcaf08eab4a381b5d1649d55147312468dba421e1e40447cf64e15b3d8dbbe12c118248d9a304975c8952628a982a12b23ce5e46dd2b963866887bdc29c438da1e62a111b98ba4a292748d0f3de6301131888951313da1e1e3c53148e36b9548ab1314057e4a4875392aa910f4385f9ef312468dc24da4c445977093da861ac3)
(br 136
(k 8 13 0x8d976bf33448c85cc498c557e66aa46b889578ff1159eb5d760faaf608c1618fb30d722335d4553d66a5430e324c457bec98937aac255a42461c652a28b31252968c1a28aed1662fb10e60a62c35cb1c18ead18e669575554f2257ea91522fd2f7d8a7a154eb998853d7ed725e2667dd1443d3d7e35e7aad0959eb362a10c9531d830314657982262753cd762b4bb0ad8e9377fa62bf15ec14583fd2abb15ebf1234c50aa2ae54e27ab912a2b45195e959eb041b4bf5ccc612ef0fb638a321c951164c5464a8a723697a2d0ead5d8a2abc4395b315f88525491a75870d)
(k 9 14 0x14918254c6463ba450c34435522455a186913342fe1b09508fb11b53a12ef186c71867daa5728508ca9d9a5c8bf29cad23229e62b9284466ba2e4ad22b05de182a11eea4ab58e464f110b918c383a843fd7e668bf618799742fdf66199c91c6d733154d14608c331cb72fd5217ec119a5153b3eaa63231dd2186c717e2fdde2fd5291186cd1de3a502549f542152bf3a55a122bf11617e8b48857aa457b1c98a2e9e31cbf7dab428d761f58e4fd7e61a861b1500f6bb86c24e222a83abc838f61e63396d0b4bae502292d731c57b35e230c6199a848c35c9b4848fa5f88b6187f2ed727b5085cafc84aec6b972ad1fe6ba8c619f622b3b3ea8a4ccfb5c909779272175d1f71563abd829507311685172bb4557e11550a2ca7668809bc147015d9825c97e7d19a1aea360850d251927ea79152b693310ea6bc057e8b17210ab96687faad7ea781817542292a151aec5d8bb53ae45ca620e64297655ae6025544595f712c63e8a71f67e458a722d5e84d749fa2a53a134950afc4c498a13550ca8ad2445abcaa88499692bf5090915542a9d72cd778e91468acc460897cc4af5693f48cc11299bc55428b1021d33f17f235083ad24e960c243dc8ab34aaba460a2b49508e9142855cb0d8f1d)))
(br 136
(k 9 16 0x62afc62b3462901186b91f6c54e822bed5ac714e4cd6e4553e2fcb726266a7c5697260a2a872c82e50a87334db0314e4f491d153a246bf21c22d15155689317e9f15e8b62bbc66aaa30cc728c8dafcf718723428ad3362a15efb19a7b8a24c57e9f1167daac48d7ec362aa44e87dd155a334c342854b0d8b0d24643586558a32bd15133a2a1220d0e79a2a2e4bb4ba7c948af869293ce56c322a546397e3ed722b5822b4bb15abf2e48ab353e262bf1f6b912a8ab344eb055610d7b9829d22a9561cd429cc72a4b35c854ae59a2cd3a166b9166578d74392b79b052a15e8b3ed8a3147dacc6299b1522a3ed8a5117e6693a2e52a236ef4358a870955c99a3bd8af34f85caa459a545c8bb4052ac70955493b0d05ca566a23296a829595bcd8622b034345caa4619829d10d4e8bf30d52186b35ca1477a1a1ae66a2c6bbec95b0d52c518a4ad722e4c5448d724ec3598a0b162a95559747f9ae61826d8e77c8c1e54e0ab438f30f3dd86b35c880b0c59986854e8b966818e5f2bd662acf34bb0c5d895a5d5e86b34778c3918fb26b0912ec359ae41f55e848fb5c8c71e72b61b052a25457976ef40c4ade643a2c4bccd256563fddf410ab4a99a2ae07330ab6689f435036bbec668ab4a87bc9d232ce1ac362a04638a2a557e31c49caf59afd3a2ec578f784b1c1767d22a43a2dfe454b357881c5445acc1c517316bafd5a20655ab42bcfa84a558240c2cc9f4a8958189525e4ad3dde7d23a2fc95435036ba2c40daefb629031570d0fb86899bec8b48c45cc58aa912386a5495a0622e1a25486a2d562831521b2308b288f3314fab59a75)
(br 142
(k 9 15 0xb90a231afc2bd9a4c45698a895fbbc6093a24e81a57715cb1c368808c5a09f509638ad274c577adc4e916214cd36844afddeab0c72e455afd3a26ab91412893580b1c1fe5198a0281afd5a1253a682ad17e91668336663be837162a7c5054f1f453d468b5f84e822e828956942bf77860abd8e3142bcfa2bd16c10913161e63ba460bdc5790345afd662cc6098a66a2d5628c3eafc699ee35c9b0be1f57e919f92581909a4acc51862a457eef0a157874ab49d304a13e8e9274c128612c75b84053aa105fd75496293f4ad35509250e250d244ae4f014eacd8618e3a4711f57e9d1313a4a36384591b51b5d7ead1220c250d742bd1250923497b94974b140e94c54930d0477a6ef1568bf31522cd4f9d45d84bdaea75b874acd86156a73bc28586c71a64ed3f519094fdd24fdeeb35c87d037c9e4a1cc9774a06c10b74d92549d5ec7139215275988ca024fe4ab37bb0d3a1495d89ba2d5661a847490a32885aa89f92ae59a1e49b2bc4d88b49986b3186a113e5c8c357956cd2a225e922dd8e2baa8a83191874959bdcb8a8249457d04c35989b2bcb963ba58a81)
(k 9 14 0x13aaf13b09091c252abb0ab74886c25421668da47094a8952850110e55c344aa1a2cd2380d640f6a186855c3d67094eb0c29c873cc439e6c30f361c252ac12123050e425e62849721c14d0950bcd3e2cc87182f361851a24b324e8fa5d5630c8f8daab24e8fa5c4961e8facc84c8d0ab90c3868af30dd206f448c34babc1864adf70d4b8c38aaad2a2822a92aaf156bb086d6d0a2ac878a8974ab0d423ed251464fd5423f3f48d3e27d56791f684a8572cd176618ff424596da84b0d4224461cac8da12bb0a19e8bb74cd440d3f2a30f3dd67255c82ecf64acbb4b966c30ab3d903839093dcc34b8af2ac3998e2152ec359ae43ed723cdae84895abc7da56b361b052a12eb9172af084ae67e254a18aaac47850e1aab4a91521d4228552c3668639de4592b435f6af21e3ee4eb30a12bc9b378973eadc33516206b91e6af35df6ab0cd54855c9d0f24eb1aec97a0e4796eaf8689725679abc489e72743d66c3628116d71e2af56afc6b8d7518d75990928b4925719578b33dd5ac1063b055e26caf599d24347da84b311b60abd7ec515e548513c55acd1154a8950af35df6a12b57e6086ba2c6bbed8a1fe818958a8e94c6162173f86a2d0966aac18ee93dc6bafd5a1367497e6f1f58ab70af43d6660871256c121aab24e525193a582b34a8871c45790e2ec5da5ce29512ac726aad897256734aacd423dc8692362afc8686762b3424c1ee7eff2c32341ce29554b0ceb29))))))))))
(br 134
(br 106
(br 102
(k 9 14 0x1621ec9b648fb519210e290ac494a2ec909f7faf5173f0779ff3f424f70f03253998cbc5688b64cfdf6146bd10a4491649ad441d2345ac5df1b0da26c8b9f92b4b823a713d9173f5e89aa767b21e9709bb191d38cfc4d4f60db354f8de49cc56a27e50898ad5124acd427efb22c95a767b46e62a964bdc23d2e3f84895a9722c3fa8e7e1ec9fc560643c8f16238cfc14e3fd8c43e6a719f9ec43ce2977baac3be4e22c4f992ef8d9271fdee46e460ef51c9c15a48d25df1b1099d8a19ac0e2a42c832ac3dbdc859f63d8a1245567f056942c99a8a7254a18c91b778a8ac298ab4ab132a185a2c42d1212aad244465314493b3db25f646d0b77a8e7ebf2762b4b529e868c871484814453625449d2258d8c48962c91324d9c48c8819ac544a9322553e2533f4bd3b4dc1e0648d2712737d3c9189593afca8a32938c90fe71918812c45892a38aacbd9acfc9aa3246d3f4da4f2f7d890cfc4a94f3b1099d8a75ecd42254e27e714a963190ad21c7b4c92e5190928d2b277faec42d1b9088b7f8992868dbbe464ec9cad50913f85a36ef8a8548e32b14e47bfc919279da16ef4b93b0d642d162429f1d536b5152485368592d07585c85df4f121a3a77250712c4819dc260eaf)
(br 132
(k 9 16 0x50c4f93148e0248a345787748c9c9fa4659ac44d4c28a935818b393ab44ba068d8b32068320691246839664ba069f9d8b11224d9c48d84bac4719da7c4bacd5ab717e4384baac4ba6caf20e874a838a1d6612b3f0af06316d2a48dd251a6e7e54c3f9fea313e8d9dd4428d662bc874ac9c4f9661d29f0e61fd3657a56460b32fe4f1d2b683cec27c7f7497e1fe432340d0d3216b50d2a23f434da5c464d34a8774dc1c27707438d33e91f4dacd62bb15a5f94e0b393d1c166a3938bb5bcfc46d6e204a71029722e9f5dd0c14e47a8c974092734d662dc1ec63acb4d3f3b3e8510bf44a04b11464f88159c941d2b34f9c41324faee862fc47accb7a06aba7e77012468d8bba185f976811f69f9da9ce641c80c54972cd5e2b490c7421503908e9206f73890358a7c4fe0689a47011017487f40c9f9e4999083bc1c9758aed36b50ad2c66a27c4bac41f49b4b93ead9d843a2ca325c7bad44fd4346cda34e0e4bac54e13f81a6c12e51a6d023dcb128c808e28d0e2914fced6e276f746d2748c29c9548cfc48c557e28c8722a3fd1f4b9210ee1f53eb183a6c29d1a48932bf27e4fd434ee0e24431a6c874ba557628c21e02ad0379467321e4e23ea34da649393b81ac44fd435d8a3a76a19cce26991f4da5566c9)
(br 127
(k 8 13 0x4fc4b97af72067bafc27d6e10a39a6d7ad316e25f394c44fd2b2169aec9ea629c9364c5235884192aa79d483a1d763dd2325f155f88728c9f10ebb22a85afd7a8b0f749d031464595f155f897c542564e7d2729127e45cc44d98a93c75769905ecee2a277234c44d65f155d832676a316e2647d5d88b0fabb5ec867e1628b0e623d2f2636b45af4749194d65ebb878c925c5b89d9ec8b64cc41ec8b6497b3f7ba9ca889b9c93924f512736d2a9395444da772134893a2b011d24554658ce43a89b5e89f4fd239dc84fa2850127f2107a4f977518e845bdc939eeb713685a76a324e7bafc6495a1ed0b4ed464ed3e2024faf53b4db4c4ed4622d625faee62b50a39389fa62545232d13f97c9d76fb)
(k 9 15 0x28e7e69bbc4b60e978a39fbec6492f5d8bd2dc54b25df1b18a5ba36f716e5d880aec77afd3224c87262b110e58aec58adc3b8bb2fc8aaf602819dea31ee21d0b5faae4a2023993b3250b51afcab2ee2e23c1fc5897eb217e5ebb1495664a8087f48d2abf7dc9c2ecb727ebf808b728c93afdde10b2dcef9fa8c22c998088b266a2bf81893afc559a6bd17ec50bd2ae4a53addee34d0b1a6ef17707090a65762dc5193f90ad451af5df1b2769788b27f251669902de5f3f80a42b53c897acc5e942488992f6033f51c0c508ab2dd8a5e92f46c9727f035abdd371d1162dc455168baf44ed464dad5a64c51515651c9c9c88b55c3c5b848a1e64cc51553c6c5a93b2369cb254e43c96a4e9ca455629f152728ead42d552c94db4dde122bf2dd1b22c53d36d381832672a711e87aac429529cadc10f54a9d926296e2457f317bc4c276b50c25daf44b9769991a1e0634cc8c5aa5c858858f2999289321637a3a995aace4e44c4ac8b89cbcabcec9aa4e9dc8e2a2433f454476432343c8790f15985ce62b1313f36a2b1b0bd4c9152ce4a4ecab5ac9dde256b77b91b1424c96b212368acee0eaf))))
(br 94
(br 131
(k 9 15 0x5bb5c496768d89db5d1b5b825e9dc0d9a7b539251d2669214aad491a3a98a068da9d367f0b13895a246858e8a3a469f669fe43d1d5987f19a38a3cff1bc4c49d1c5219fa7c85acdae2a44d9527f9dc418ea489bd0f28e9fc6d868b1193bcde3bd6e46d3f23c7f6481df258d89fa8ea79bc7f81a6e3a2a49fcec428df1d13a264959f88f8db259a3edfea3143948ef9d851932c92de5e4b51b43e462b4a3236519d22aaa753cb590a6e3a2633b08b91c84779160e29b5a9f72d7f845c9dad4fe95091d14e2a708553c64245212050a18c358c7434c897a1c979dc97a465f0c997a76919fce29b1464a52f4ed3626cee45c4b4ff3b4f96332426662713c54eef668c50c24585a9c4ee3fa6c20d62748b13888b9090ea916a46d214caddae22c27e714d85d3a552771528723623474aa4859fa9d86bb0ad16ac9978b54964628c909469b8e8bb0de9b075244ad3790e8b17654c90c8d36b5345fe2a49d2cc21d521633d252accfd2abb0de5aa4a9b6bb4c94ab22b3294be2a48d3b139929f7598d91b454334e32d18a5ace448c7da4b3b418469c4b75d93b8d83ee52336173f4be2b614087dcb496a728aa8c6193b9292d7dd647dcbd2248c7d95992c6c0619296a9b254e22d5d218c8c95285a2d1f2d58885a32cd454ad9631ae768594756637396889b2ec68c2c50d365da36344b585ba4564a94f93f6b894a5e50e46715dbee4214790a5b0b2324d9772f25aac8acab43e4e24caee8b231235a86b28c3a6328368cede2af)
(br 116
(k 8 12 0x4043fbc45d8d17b868aac4cafc9aaec9aa9de2cd04a932bb81b5c53853c75eec32722ee4e4e412c9f92d642099a544d157cd445c75ee43c6197657c9d2d808d73fc359363fd16cd08b66a0216c8ea6a8b7f94c4d51d7f8ff2ab1d80aee7e8924e29c97a869b878b5136539332f16ab75d8c72ec5dcb47f9af0f1324ec9e0244c08b5d98f4f8ea6c2d5761370f23b1b0459c69ebb53b3427e97aed36132bb53b0de32313f2870f3dd3625ef761839c9c91c3c9da5222e6a4a52b49eb3036b8f124e4652712a4fcd656f713578c2d5eb3)
(br 141
(k 9 15 0x9b29cad17e538d74fa646193609f42b354ef1136ef0cd5667eaf91329e5e09b56c4c4091ecd09b5d93f31245de3bd27277130a747b0de2135abcc498a463366afb11748847a449aa6e62ef13b8988f61bc4a3150d1979252549b334a72b2d79f8494a79ad5c6b94f3f22653cbe627b91d0e242cc498a64192cdb08cd29c42a6c8ea8c64a66632577898afc8999a1373f8ea9c53838c75360c94d8e2a72fd9ab5136668b7898918859ab354ed113a5488519a5f92c592ed4ec3788a3afc669866b8d714ec998cbc618c96693f6b84f9466697f5f4fc4d95a35d4f2f98cd5f67b12a89889cc56a136b768866a7c43a3c3990ebf9293519a98cbd1d538d145c4d95e61868a3d9b352a31d7b8578c94e62649464976b566d84aca2e9113e44ccd11e5bad53626ccd5383f8e6c92ed333177866cd44793557c9ca1a7e0d7908bb22cafa4cfe4609b6486f5d92349979150d72eeb7519ad642ec9fad84fcd52f2669226b3f4bd4f317da245f976255461c4957d8a36885f9765b87151d664a16ef708f389dea312792afe3a565554e42cd142a5165153951d1c53b2464a1c5b97e2fc77a8cb79283d946b768a46262c45dac664cbc778de649553265ea3c4c51d2f898f17b831d1f5f1773f14e68cbcef51c75361e4378f29124649e8eb128afb12f5ba464b55527325a3853a8c928968f2b6b2d15789d2543fa6c57cfe9fa9c2fe46990bf8e91325448936b112a4b56271a3a3d86f9)
(br 146
(k 9 15 0x17634e2b2313190c2c97839a2b5913699619234bdaf0f0d3274af43a422ee5e5f8aca44af51c9c485156389b3344d95aaf22c48532bb0bb4da8e7e13a8f13a13a8f599ccbb1322b2b347abc2ccaf38a8e4efb25248d15ac842d9a4b4c72169cabcd389c549dc9ec25885652257c9e020bb938ab2ee1e7913642d472d27651b4e62ef2b2345015463a4edae4bc565a73b8a9691ae8e855d0e1e7913597a2c2768fa789126e5ed39885fc7432662588b74d4c9475469b0b75fb5c8ea526491d32546cd9fc0c5a63a4d986668406d2a8c74272af30ccd27249d5a87ac89c99b698ed6d12122c3095cd55e09655a3d2f51d232729222e93d6d2ba893f16b5180c7566f71164ec89a4757578bf28e7e1a3136986bcbc51b444d9a6b14c65a23a95d152d256899135bce5ee25ea9a8e4b6b29112f37a6415eb52cb2da389d3dcaf1ef430af9d9f673ac89d64a3c50eb24b4efa389164a8c6b9013455e2d32b2acbb48ade4ef9)
(br 151
(k 9 15 0xbb136c93fc5dbbc7f9de93c047f99a48848d65353fc3c4e2c926b014d9442767d95c87489033bc819ef1d4d8fb57acc19ad616a7da6c539f6876485d9012bad4fb7f823ad1388914ab4c4fd3626d76ef2765d9f72737be421cbf0ef489766f3e8bf334379929b5a89fa071d09527592cd44d4e22701245a23345fc9df67b0d33dcf6122f9578af3dd36454b35187b2ecd70d7358f69d28c51976819017ba6d6a1fe4dc0c4d8d73caec40536f753848a8c16d5e2269122b0151a6da2b703dd6e913d88096d1e20277d64b30ef379ed463dd133bc8ac05363fc2362b011a6f1202f726303458459768195f152c48793581cc4429239a8a32ec5d9469b22caf8ac044590e578f9455234dbc54e04890ea39d96c699466b0de6b90ebb1ae8b8b840cf69105b34d22b329c3586b47abc113699be763da8c698f74066a8b0388f6723fcf7428f926b018a87badd2378931456069b688af202bb3dd031761ed4657c9df6ad05dd264e345019c85ace4d123b010b64d9160defb5dc844d90f2ed866b8cd26cde0f1669af6b136fb649ee7e17639c9c8ea4ef740c93bbc6490a24f594756b015995f0f180d0c81adcef1273bcba404ef3784d9af3f5bd942edf74521e649ae22c2f9de9b2cd76b51762edde3be06c5989450c55dc847f98b0f0af7d857c0577279193116f39177451fe8e8853c68af71315d96a12abba2c9df244c56d3b94bfc68be416ead43cc9af83dd6e4ef113f1868b2bebe2ed3f2be4f0113f48a021fc669bd3f262795dbbe2a99)
(k 8 14 0xbb48527202f710190a4e405ee4fd033ded69929c47ca340cf74d95eb515e2bca3938798187cbfdeed1028c6b8b9f75907b598875196ef71de51c75221628ec3c8ec0cf74d8f728dfe40421e46f11e280b4496bed5ead15e10a717f9173fc8b9171f2af93d650e14e16d570f40c96936c709aa9c9aaae1e3e58e8b11e4db4c8a9f2af898911a6852264b5fe8b58862a24788d162be42463a4ad5eb37b92b2166b95e2a7152aa897fc84454f95798e276060af47ad4d169c4c689e2256f9a287cb458af75b90349ccd206898ef85cc444c9fc2d177793f81823d6a53ced3f2ae9f8d34d4a34f7fc548588f3be4e3dcef0c9389de918e82d68e9ac2d5eb323e4751f8991f49c3ec4d6a15e8fc4da21df1d277138bbe54739))))))
(br 86
(br 100
(k 9 15 0x1092fc1fc7ba5cf6a713e84b4c3ecea405319da8c5889746e8a5a834d0345ac64a40c515eea72fc9797e8b12e4f916d37f881a2c5151646d5246ddea71034badc20c3be766322d4e4bb4c4c51e4b94712f451df3945b1e267d103458f740ca31df1b07d549de40e6a8b53851ced1b22d8e1ee4c606a728cfb25e8b7f881a0e8dbbc9da372707b1b637350954b931237354a6074384a1c28df67ca06146752644c96aad97c1e53e458d351c944b94634d1713206699074b8a934d4634d0b23735459441a6a725c8b89854a2a8b978549fcff26a9f519c66249d1b272a3c0e2234ca325d6225ca322c9d9168daa4b721e8192e236bf45b1425d662d4478ff1751c9c4f52f476be3a847947259d89f13e3fa8c9ca7e8b8bb4de2d7092cd60627f030e3270971f68738aa546207113c43c5614252a712360a243a2dee06321cdb3181cd40f7af9c438cd66246e22a90f13d9162465b27e91a2e36ef539133bd1107b3f90b45bc44f8fe518550aa891b47524b0b45841c0cf754cc57e4d43daa44953e51a2b031114192a22498a227b92bec494f65187b9388b85bc424af13d897c8c9fc6d16ef63b348a966152a72ce1e21c4ee06cd2068da544f92ad73f8cd50c47453cc67694c1c18d29539670f16289c0d2e21689a475710e43dae40d672f0cd1627d1de793192f439af1b4591b2033f1293d8df0314ea9135979f28b10e47880cfcdeb35182f9674525446e464bd664e49cbc5f26524645881cc53233481cc64a84d5c4c9f640c6184892bc4fb669ec424c219a979fd3246d2f45c558e4951f44c3ec6c31cf72f26a9192389a5e7512a459de81a132916251878c4c3cac4a392898c0cf197931246ef13ef18dceda69b)
(br 88
(k 8 14 0x48a9c6ba7cb302dbdc1adfe6bb4d0a2069b4b814681a1d07849036b9c493a064d843c0daf2559b4484a362dd22244d79f86b21d0935d664c4f92cdee46d03237093fd16bf06ba7a2e2163590eb3236f9929257d84b1ad0b0f185a2c1de5bce5f27d24649d1b7ca1e2620c951f32512924ef9929f4949257ca461b503286979aa1e12c724a7d9257c89712e7c9bdde26a750b332c953622c4a9de91116779f47da4e877f891214389b469a6ab30599bd3643c944b90e956b877d0c26cde439d2a1acc93887a18878dbe426cef2b8ef3196e12b4343c1e12bb2a242e5227c9b24c7fa2ca79a82ae4f652cb2518e4f94f3517e620e32742cef4a429cd17f9de7dcd42f94e3fce22eddf431ee78c452e21e8d916a70ef45b1c4d516bb91845a6d0b1368d9165dbbe0ecd)
(br 124
(k 9 13 0x1464ed297ba6cab1353a93eaf15e7b8af1ee992ae4eb315644d2e0b72b579138d89b25729265eeb71ee116f72cd0e46c59bdd3622c4bc9dae2348a88d8d98c3c48dc4d26751f69da368757b14495ae44c849256bcfd463c51122b2f578af2a457bc5ee24a7d0b72ae4a911321232595956404a1c95f67f099958acc95f6af0fb46848a5556a39391316e4551a4ca443a88b4cabc57916878dafc0eb1b57828c6d3646d271398998cadca56e2124dd0c454e27797e4c53b7bc6c578d14dcbc4565e3453b8dc4d1a26c22a7b22d2257afc4da369dbdc245164e5154dc4d3226b114e426eb72f2469393584d0c89a131b0ba3151546a463ecd19aced0ec7109aa93b4be2a29c71154916b831a9c4fe5e6f4d86f17e7514e8498d5e053a465f295b90949cff27e8f9fe5fb5d5623a50e133d2369389b98925455232f1254464e5791b24f2545522bf4c89caae4d65f151ae7fa632d1434bd332724e98c6c93a0e8d91fa1c250ebb)
(br 136
(k 9 14 0x3c55ec52fc6b92d3c55eb312b46d9a6b91f48d1b438f746c7935e2e9f24e49cf7628ff2fcc5988d759aac206d12bd8a5f8f712768abd6631cd7334689f681a36632467ba068da1d174f92529c98955938f78d89726e5a46c4ba6e8ad15b8778ef8b9a32713e49d66f71f6539a303559a4a1a6a50c65286799895526221d6725131335571715e2bd6625d6e55b464e4c63653c5d9f43fd7e8989b7bcc41368b3ee8ea18fb9ab365a16f2f09b21d8af7068a1d8b130fb62b367246c8b1944d90e7918e45cb42fe065d98e3dd3e5f1134591f15727689f61e2cd8ba5c7496f2316f071364bcf757ace8a7504d6272b41ca79a262a6a50ebb31818bb23b23287318d8ef2ec9ac5c9192b2ad2ed19392331c9b2aa7d18a9118e3dd8b3196863a449b18e68a1c316062368b7b97c4c6268f8d1939138ba5c5394f779f63bcf18bc8c2bd8a21d175dc1e8a8d24a1672b4bc3dd8b31819292a257d5459c946292a3bc95aa857ace4b431253c9ef319393d4c6362368999a7b89731c59bdccac59c84bbdd1b20e4bb344592e3dd6ec511691afc2aa365783c95f074a8ff45aec7b8bb9392757acc9392f49d66404bf3dccd44e621364595ef191b1e8a99)
(br 142
(k 9 17 0x31afc5fa02ef097a87035facc25caf5998a5ab4424b3140466b44f22fccd314a211b7bcc4d15aa7c25e7a4064e4c50124ed11f9251c459a4493b465229c3cc2498ad48189793b44c6b71035f98a5a9030bf26e4af75989743d2727e334a3a1c0da2ab0f76999a3358a40481a37315f88b2bce93dcbf5982fccdb5a8e272f73a6b63a646958bf8dda426e4a8d9d24c59a611fe50e024e53178a8d3e49c9b1363459b3921268ba4689363459b435583c96b0316af720693c0440cf749d6a84a844d96af120689939748e993b456e7504da5da25d8c75181ed22ef5f93f18a5f8bb2fcf691a2c988acbbde2c724e146b57893181b465e2fcc77485118c40e6278ad50926278b4444c5e3631415e714bd16bb12e81b460e8d1a23c523638d1404a19d2f1599131e29397663ba493a0678afc5981e52eb724eaf68874a5cb348d8f4532897a870f1a28094378cfd1b2862bcbb2ccc797c9c5f9a278d54639a28085799a9748de3453a8bb3346697ef11133dd8e3c59a610bf369a21ed8e1e2bf59c9e4a25e9b05ba4ef16b8f157afc26d0b4589b50d0b4f9de7fb356a21eff0794d89b97931898d72457e544b4cc50766c0c26d3e1ed8e59bdd8a99)
(k 8 13 0x13657d14639775113657a8426caf5dc046b8d331e461fee94bb44819ee18e43cf740d1668a1e5e0a768a6cd78dcc48b8bf9190112ed174821d8e71284d18dc242fe6234d422127baccd32267ba1266abda217e24b03a1cc4a11d240d9ad15585ac0d093dc7b9c43dcfa84a84899d212e712cdeed15b845dde2bdf7271f668c0c639a2f717663975818ef31c5aaea53b452f091fe6b922688fb16a63bdc22d8b03988a7bfe2b2f0ff5f98e48c7fa5da2e908b628a1152911173112b095d90f4250368c1d1a18b2717709454b504aaee135117e3dd039293b4e4aa92f46d862a2a47db1cb32268b62a444d8b357877aecc73e90784843a168b31cef66a845d9435f8bf5b8bb40cf7548bb3dd664bc66977074592f4958f3115e3fe1e15e97bee4e49cd744cff33433513638b73f9548b81913335257bb453329))))))
(br 102
(br 76
(k 9 15 0xa185a1491ad492a0e0eb3141e5e0eafb236ef91d943be2a2450f2ec35e7f0310f4dbde4a2c2509a36318a77c8418a911d462aee0629def311762edfe142bb77c565e24f2314285aca929215acfd157484dad4a730c6b8d13aabca1850a05234d98a4252177aee0f291311e42264268d542be5e556362474574bc4ea0a32114ef11315f8a73bd7629de28917e1fe53c1d4349c98a429cbbd76a142857976711ee3ccc481b441c67e988af91bc64a2d23fc4e60e8dbbd42bb2ad8a48c2853f071e240cf797a372b1ae17d7644d424c4f76286f0bb37dbc6bd642ed0343389ec3be5e1debb83bfd6b1d2064c5392bcab7b8c508b98c0c49d2f62bdca23dc92a162ee0f0309757977273c92b49d0b1c45784ad0d770709550d762869557c8de3110889fd2a09f8ef8db1d36752371510788a55524947d9de116958da4b3f1168dc8c51a5e8dc557e12a4fc1c20678a264a3a9230d6318f12fcfd074ad0c4a89550c9c14f070fa7b0aa899293f2429ec1d2aef5d83b92345a6c3dd1b2372726d862372712f431feef5da24177273bc839c6c217651cfc5dc1e4226cbb78a556ac9)
(k 9 16 0x2fcbb15e4b8af8aa3c5a97627cff9f8bf2ecab3d92e46c508ef5ace62aa31713c576424f15783ab0d52156c3186bb50ba45595e2fcb525c9cc554613f8aaac5d95e95176a174a0e153070955589326cd15aba4eb29044a8d7e5783bd123aa8d6a17e5a877aec2f9deb529d0b1b12244a8c1dea15d95e21477a047545d6b0724a428eae94f874aec47abc47a0eb5107579075a9d586494859fe4bba5571d1522bd2e236314a35f0bb83a3e8d8f191a1c57883458af689d45f977174f8a710e25d074aabc749394a4f6a9618fb3c489bdc2558668c9c45de245dee12a47b0cd193d6c22c45aa6067bcc5571109f7b8f1918a74b85da84930ef50a7c22ddea78d845c6cc73bc4f98ef70d7428ea974792d26a779297fcfc96c454640c29e771b0c67796a928ef3aabc43d4e4950f12db29d55e27e7516a9b6b8a110e3be7691a229b5d9c461845bbd4e23277a8576851de85885206762ecd78b835c9f9290b593fca212e650e285438a91c412e8e37a229b3aa8e0eb10755a9863ec87a069b0e71b53821d2b430fe4a8753ba6c588973abbd7613e9b13654a9c2533f4bb0c25632254a112aa777aec0839e361a19369aa554e0cabf29c5f98e9554c44f631c938a77bc445a8328eab12a4459524fad66257d178ac6c3be370747875244a10955d85a97f3524b3b7d9ff3f2767da36929033fc9fbed764fd033c4ff5aa244fdfe84a5c4c4fb8d831e7efb9ca4b150ea928a9204892556a0b53f87b4a93f4312b195dc1d46c9))
(br 98
(br 76
(k 8 15 0x9731c41d237f8d73fdf6bb18e30c27f2997bfd771512b2ed862dcab2edae5642cce65dcbdf617691779110ef5dcbdff270bb7fc3c2dcbb97a2212f92aec16e5dcc4b39791d929e49516f134d8b72cd1322a59afd224fc2aebf98c9498c444ac1daf030acb5ec2247599089f2fcef98851daefb122ef88890a5e89adcbb2fc44d6e5fbbe3a30c9f2edf31b16616645cbd863fc8327df24c53924e9ca0c9f11b2de624c52759a4430e625b822e8ac359b262246c13e5188aac6393eb7131929219795b88acc48a228dafe3af7)
(k 9 16 0x26c2fd3ed715250abec318627d6b1d13e5d8951767f21d86f909f236d72ec439313e5ae8b10346daefb0f74fb448d9eec35489f0917bb0d6621c9b1a6d70ff938837bb0d561a217650d5b1174f64a1d86a91223dd3610ef761acc438fb3453634c8b6b87fc9c93a9ea3bdd86ab3dc443244b8954753ed75a84a52a9746d8640c4db4d664944a9aeb51424ab0d7616ad72cc8e8ef46aec8d89721d76c342810efb5dbfc54976d71164850f4b8870955aa5d76c308ec852f3a92546d1d236760de3aa547da4c618bb7da3652186bb4e50f286a2a73112768dbe50eaf38c1c22cf72bd6615703949030b5ada7655bde3a64889b4caf15e2bcd355c9c20556f77c813e4a97e8d5ab5caf10ec3046ad6631d0acb5cc35ab241d55e12ab50eaaf61be63611d325aeb530c8e986b323aaf8389b2bcab15e5594c489af170d755a2c2be5e4389f7bb4455a3649d1b57b0e228f13a40c81c4cbf3dd221366bc0c2ace22fcf710a38c84ea1c4d2206d71eeaf40c74578632ae3a236f74f976f91ae40c81c8489bc536c95a90309f7bc449391b4fc38a4a7981c746b895bdd1b31a5255be5a2257270f995abc4f496cbdfe7caec7cc6c25f5b46cc63abdd86b7))
(br 90
(br 100
(k 9 13 0x1313c52f14e494eb211ae58612909e295069976794d822b313ca6e5e27c970e64ba6d625243eca4586529ec252a710e65987b26c78a2e1e4c501698d383844cfaa713e9b25e27de2d7162162f94ab0e368f11b848f946c89b4c9dbdcfa46d863fcc31ee974481631b39c247b976ff538408ee9d1a6a72064eda69f6b8abbbc9713e77a5e1f5622769f1079dbbcf2bb1210ef2f3c963034dadc4a94e45d0349c4ac6c7da1641e76ff3991b0e3394944b8fe49507379521bd673b12a38ca489a029c8779288b2cce2754d8ad9f7394941c65e4966a750939edf7292b67d95b8dc5c3d853ce51234d1e1fc38a3d521ac710d6811a47b4a9660d6951c53f3b6ba8c4a8b3166958486b25e59bdc4783dec32f46cfe956191b16e892cc46d09399169513112a55b0a3e84a8dae20e979134be060febb22e7e1ae8b27e366b06bc3ce68a8b781877cc497c057679084c860e51490a0278d665e3c636950953f8b33792f212405ff3f3ba8d3699)
(br 142
(k 9 14 0x1dda6499869b0d746a9c699ae7b8d75fa7c49da67b8d330d132fcf73a8c324eaf4081867146cc424c9f6997e61be6368f0714688d5d8ef35849c0e5e1868518630cea7190c1c698d34e4d224abf0fad32887cbbcd33a8d11a634dde7d1767f8d36b8ea714f889136851a23d87b8d868d1cff839c51a2bcd71af2555a8c27c5d8e64f1acf7388ef136788e29f09b81b44d24fd2723483a8c28e7e49646838fd021c4a111ad11f28392e6b976819493921495a7650d254e46195f1b2c9ae25d7681098c0c4fced7e495a269318d1204349033914693a065dd0d564053117e5551230d4285236a48519ec9741e8a71103899463c57e4c5ef250ef90a2651ce4eab7095c9cd649d2f46dee284839598da864065e4056e9b0b7618b36b90746c5bcfd4316f2f4d9ac449666b936a35d893a065dcbc9f9ee81895bc50193c94578f16bc6d7e99)
(k 9 14 0x24c7b9868f264b716e74a5c4f9d23bd3b5b84bb5c6b936bb4cc8c2c54e5f8d14d8bf23434d3eb16b8b1618c30713c62a346628d2c4619632547827e2b1b3fc5d9629b092aac8d1a67544966af22e929158d925559621122073b3dc6d1ad75186bbc42a8891c6130109f8489fbc5096bb443de568b8bb9392745c849b67e1770991ac5d3350819eeb77f9863a4b75784dba44595e4dac474aac838af74b4cc38787fa6d091fe57afc7b8af8389b748ff34d092bc1c656f75bb445b9257d8af43e0e74931494b73a5eec33a851ac4992dc9287326cb783c24978972de0ec317e255461f49b29d6e22c22ce29b11aa71611c51a4ca560e1f5d2ff5d84bd02819397fa8c40e4a3fe5e990bb28eae28e7e4c438cfe06b709728c8f5889507b4aa168f0fa6892aa3097588bb4a94671468a326d6e16e3892abb4cc1c11a7d9f8235a33f818991364a9a426d62469f60ee96bca4578af8d857a4b011fe9f51893cad1b5b897a3680abd3211a4d966851ee2c4929d55e8f15e4fa8c7f845578f709b7b98cab8093eb768844d6eaf0f744d1e3fd13519d4495465bc0448e4a8da7da646cb70b1939ee838f709b47ac451d32bf8d9d45f9ee5bc058628cb712a9910a254b1235465b9253bc50cfe954cc2446837a35465b9233fc7fcbd329b16e4d83dc1c994ab0d76f9)))
(br 74
(br 100
(k 8 14 0x31c94b0ca7186bb1ee6b87d30e4eb32066981cd025092548c25761299fa5cbb61884a5c8193f6989784acc4bb0c46d860efa38ef9fa8729286b0cb4b0cf612bb38c1c3dcd30e62a57e22c7f61c6df214e54c6e2a25c8db0e0e071969a72530d0959a3c8a93f3e636838b341df641e123e448936bb2126b936b39289741c41e126bace5244c7fcbd1b0b36bc946b9294951148bec49d1f41d67093a823c6f93a4424b3f7c89f59b5e2ea320e4ee2a879ee0a990b0cd79f89b08b59b5c4be4280a0e8db0eb2186a71ee48636a91ee63acc939febb3e89b1118daa4405867faec5d890a027bcbd1b445867b0f761ace8a24e77aec77a4e90a02b32471b09da7aef27e9ea43435dc1e1299)
(k 9 13 0x54a3459c440af91c45529915e3a445a66464b88f1d30959ac4468fb7c845bfc7c9f6af40493b5d322cc404f151be44595e3e51eb1928d70af35d3291ac44fa2e3a90e27d4627d32f98d92746c991ec2464e40daeb31e244dee8d89993be622bf25288891c251b222ab7c8f92127cc1c3dc451a1f683abc83b5c74a0eff4247f81e2a991abcffa294346e12f91215467a7fa4e0f191a4eafa2c45322467cc6c4256649cf13fd0991857a3745425f2990996ba0648dfe48cb384ba491a4a9d87d932a90717d9335124a8bb4dae08b389f72d7f89f13238abc32a1c18d5e4d90e464d721d0a74a5e130758aec8d84b91aa1748ff3dd2524e7bba4549168788b3ed5e50c46932a95dc1e5249cff3dc2ce4e7bc9491c6c4d5299f8972cdeee91297d891458b1a2cfb57a1e265178d84bcfc564e2af252e913f94bfd7707589011ee12b39a3e4eb125a949165788fd0c50ca938cb577070aaac45495ea13a849e8e8f14285488b1285771b7c907202c711a0e30758aec11abb83c843d9325787b4e89d7f89d2bd2d7cc9c3d855d1d224b52f49e02f706ba66467b8bb7cc6e22c3))
(k 9 15 0x3a81d46f93d1532af0e94956241df30924a83893c95f245cb19ab5c1c60e4bd1e1d5d24ed0b5190b25e51c9d331d23a7c9214e49cc74ea1f4b344435d66b122628956f992831956f935c46ebe48cb39d9571d53adc4c8e944425e74c9d229959840491284ea145f27d1234edd2929f30923a48a656e46cfb1321ae4a7dacc0759c9f4917cc4c3e6367492740e4b0958891966495f2632467ca1c919662731b2127da8df27511e4491124c6f59a655ec72ca1aea39a855a8c809e2990ab489aeb78e91b22258ba44588b8da6439ade463a525040ecb3b92c2449606d74d42665e1274c9130124e81bc64a3dc8596e4ed0b4cc9dd31d0358b69993893a655f115994549c50e4f2524f2f28b1b08b888266562c5f72792913496368f11b13327a293b2ae6a22e4c9572723649d56ef92a8c55a3649d1b2ae4ab77cafc4bd257b88583859cbc8dc8c87a3707b2878902588eb1b9a878c6c25cc72cceab741c6891625f278091b7b8b70b759a15e2998e87bd0c1f6b193a3c9292b31932b704d95e45ac67f0722626b5f3dcbf8e92715f2bd43392865664e2bcb12debe50d4724f4978c952228f1313628b4747ac422d1ebf3ac6df24ac485f67cb1c26abf7c87bad84ba147b55c9c25f0124a915984dd0df245d270b32d9172fadbdc7b89191935515f31b88b0c61887538424c315258d1636f941c0c38dbe507589d446c7787d93b1d0758c951e11b91afc2a586a74c8d326d0708d4d4929258d9257dc9df2bf51881a229ca9cc314663a64236a74247c828be636c3af891a9e764cd1441e4288a720d67d4c883cbc63c8d8620f3b849d44260e9193f2068dc1c588d346d273e91331be6be1133f48c2247d81c1e7614707186894cc956ec9))))))))
(br 138
(br 102
(br 121
(k 9 16 0x12508f52942c30971fd42071509fd8abb08f2ec93aaeadac69f9fd8aab038ab438a866a8584c94abb2669faad8a142bb0e94c885a651227f0b50abe428b2224453f0e288a5d561d3354a411b33a7c455e2d44c89752b0c41d1f3faec11b119e846cd52921662d0462c469e5aaae2e116c309923492b267ebb23e1d240a5e7eab11a4c945506229aabe42951362d45da2413576a1142b08bb889d295222ad9a84453f95abe1622ea4c74205565dd044c5565da173526629eaf9584aaee2f1162a7c22cb55190b4453e2c699838c5e1e1fe7ec55590f21e253072829abee7e972c687a7e7f6191315574c84859417dcfc4d5f618a74d3e232b050cd5417dd255ea913f4d89b4c4fa27cc314a4d93ebb216af44848ee3270e335192939619aa17411354f8bb28e7e4585a9c4992172557c852abd0bd2964a234a9748a097aaf2164d50b98a9414b31525f6a94484c8c938bec5794a4ee1725052488d3d1b3557952e94a88588d26b497dabc9391a3894f7daec7d8fb4a51a3ed92a9508a7c448889fa2e1654a64143353f898cfe16a50fe54898cfd094b8fb1bd464c50b45b255a2b41f74f8894114532a9222444fb40888bed1aaf1f6a4a625144aa4b4f88a958ac71325e9490b645d04a55687d0bda0a24a094192a5446d0ba0ab42d438a2d020ce2ea0682c527e9ca821329b22e92a15794f2433f2635b24e4f8a157ccc8e8992f6b218b1d4a50252c1c40a8298883cfc5291b332932750c2576ef)
(br 129
(br 141
(k 8 12 0x22eb7cec5ce8a3be822c6efaacbc9da82264bdb08a72fec60a5568ef4cd06ab37092ced3e0ad438ad498734f946370a39b88d9d93d7e4ec325521d47d21c7b519194944986b43cdd2212230c953f4563d7c4dd8e1d33553856a6c33a8c5ea9dde2f435d7aa715ac747898cec928a39b9df4127b1115a988b5748bb2d4a75098b354f839cec4ed414d53e4792c4f88b08b8ba7c96265354997d7f571422b2714d89292a50b253e24c4652551ced7e17a71232c9538318f6a726c5291964a8c4d66e64a7daf3f)
(k 9 15 0x2568f1925fcbc284d55f9cc5694e3ed2f5f8e9355567f1d2889aa3e9328b92b2832f3faec4aeae4bea60c9a9ab36f26249683579d8889925697ac727685afc7798a4d9314451a50aec98a4a234a19aaae9e2f4a09327dafc95a9e9b9aa45cd174aac266568b8952849b97aeec66716a56864ab53626c56864a6e0e4d5d2b524a83af54e19297a229913b4f942d514242d3ee913e444c94d506ad5f847c3c4ac4456942d508194a2227e6ae95592f2a63be9e6710e27e0e2b4e9314d53dccc1ed2f4aec25253d2c8674bd375725e2633bac83da0f3320f3ba492fa98ef4d49ba789791195d849da6c3a54f35abdd49884fc1e7626ae9446560a12556a7f16a9b26aa797d8d767913d17f3124a98a6b4f8b8294c9928d732622a341c6a8bf74a0f639b84957aa72fc4faaa8eaac444ad3a4d5ab8ff3bcf63be0ebb9992913e29e6726b575fb541024c91abf948ab27cabafe6ae909faf9314d69f11958ad324afada9aafc265de24299628e92866a15a6adb4988792d4c992d4d36bb97a2c95864a6aa709b4cbbe622829929451af48cb264a0c99da7c3892564a6c26d195e89b64a9c29cad1de99b18e246492a6d92bb839191767d038cd5765fbec4bc5599c409dea35fa85aa3150b0ab40ca45d8815fb545291a4087da06c20f244a946ba36633574cfc4d44c94a49592c7568ad27c92a3c3a53e56992a70e94689b42d3ed75a8e913e56b55115f8839d292cec9aa3277ccc29542408e2465926a9d292cfd7709))
(br 125
(k 9 14 0x284bf1d2ab0d75a91b5fa8c41d4211ba0a658abb11a64a223153242ca085faee22c50bf8d8ad354e99fcd62e8b14152851c859226a18cc5a0c5e36242c9839170a7aed0290cd5d213747d57632c6af1771723ea9935a7cae22950ff0c935d2b88afd163a64e32429d92a31930726ae90ad3254ed59f81634fcce819aba49aa660e92b532315576395c455e033916c9a0cfc2fcaf17e57d7ca3351165191e4d57f178daa4518995784cabe36102a327e49d864e414656a557ba41d55f1b9a84cd1b9aace27333a9a56af88b445d8bb5791e45d3f5188ca4e324a39fd04a0ab31712a688a338cd6361315dd7c9dc644fd5f0b8385594f2b09891238cfd4ebb6aaf41433f6495e2949f916c9568af08b488bb2b682a515e51af44a91e45c9dcfd4656b264a4dc64ab33f0a4b26be28c326929ca3eb31708f489763149b5697a2a45dc9c5d97ec54c8a34649b15a4aaa593410a1648bb292c9518c956cd6362a45da8450a35d226e8d93757d145289b17e875695e4ad3347d4c2edd22a5a24d55a2647b62d3e22c7)
(k 8 12 0x30c4ed5ed523a15e81948c32ec42d1aaf88c841528b61c5c8e94a22c57b150b88b442845a94ad115e9f1494694a4f5414caec3a8a14c8a152ab6360ceaf11d9ba631b132639412964a283378dab4344995783eb457a2ab1d15e5ec65318d8a5095aaa64aaaf64aa31252b4a157b5616025c5d1d45b5451af4284d1ad8a12aad18d88da844ca06524dc5a932265a33f85abc12cbd8b8a12631b8e9211428194aee0eef0c9548af23ebb77823c8edad1654e16af688b527c64aa4bd10b578995d97aef51921344909a2779ec77a328b232908ad265debb97845a9c3167e45b0ca311d4a5164853f27ed185abc9092f4cddebb8389f23e9eab461b1427caf62c84558a92ad8611e97cf43e98b3757b4622090aed4ea0c6426a8b548a0a2ddead09aced3e42dde5c4a4bbc266872cc84af8ad4cd0f3545a85aaff))))
(br 94
(br 128
(br 81
(k 8 12 0x1fc8f20f2d2325b93e3fcfc5bb042925c67f1983abc27eb327e40d3f97a6dde4bc79a5e9b9acc47985d87dad9414dcfd3727f3b838345373529e3993f4dbbe5f1d153ab8979f58e07d8ca3d8246497cd5164d48b31d5e26a57cdd3b11f4f69c4c998ab9aa5e55cd31a69f2caaea924e52faacfe7627e9b0671f4c19989fa9cb51f65ebb26a8c8d53050769a2ea6ff17623e762cc5a9f68f18257941b09f5aa27f1750457cee4a1233f1fc246b2ef2c68f0a7cd5f69dabde64fc8b9673b15a59aee5f27)
(k 9 15 0x47936c734c23cb64dabc4d55a464d3608a9a6cd3838c779a2c4c54e116a723269a7cfa265861353cd16a7135459a69f6b80ff3b53893a073b4796c1fd4a2b4b34890324e63cb51e7b1274883eab4fe1f48953aec9a9fe2a47d2cc8f618a96ba2e5e15693a067f31c2ad1ed31520719aa3d5616b351413ec654e2b58e69a2e265d0d723d564c8bb116d74f9032ec609fc8b528d31e683cfd3615a9f0fa355029b0e28f2562de4649e76995785b895b4d2757a645d88b6b8b757a7cab8af34e6e55e762dcf341e7e9b9088b15a4db1c5593753d36d312b6988b16e6199919aba4eaf898b7166478c72ed6ea508f639350ff275d846aed6ead15a49d2249d3247abc9a9535d98e263535acacaab3b9f8c7276bb81a6e5e6b28296869cec5291f274842bdde2cc8f69d664a45d2324f3b25a296333926a296322cca76491b5760857c9c29d166995f1309f9d84f51a8caeea6ff6a834e6634e27411a71717657cee0e15e6b10353966639ec468a78c8ad9aa2c2cea64d516818c963a6c325194d67a3251915b35a98a52648baa6ad132b39390314e569129a9a42647d56d4d1abb97a1c3f98e0fea55d9234d55e35ca5648b330caf5a8aca6aaf4682bda73b2822be43270d748cc99e927a08bb24eaf15ed39dd664a4b48b2a69f91a778b32ee4e9908d5d91e59ab424ebb7c95323527b28a59a8c92d48dacb048c9214fe4e5048d3066aaf9789b13f2365e96aec8b11624a60ced5f193bc7fb4e0e26a235869fa2c61aec89b1c77a325654f4ed139aabc598529fd76558b326b2b0e6fb2ecab2767da0d5f2779a543f8ce6391649d5e40cc722c3d9169126aaf568735b8c316ed724e77ab2af92845a1c2ae4e5ba44469270d6ef4c8ef48abdaabf))
(br 104
(k 8 13 0x13b57c1c35e0614aa2a3af93fe7228a52be64a35c4f93557bee373d05795653bfd8213e4dbfd6e264a71169f037a54997dabe0f21056b4d362953910ec15583be06c11fe3fdae8b1af1b53857e367f0fe4cb4d6e0ef4b672ad1530fb577f9f2c12724c9224dadc62c6c858ef54cd645c1d5f13116294911032da3c40d223e503529ed6e34c52c0d6611707116ff047b4cb644d2b35916f95785b1ec3fdae8b53844d19579a6ff0b757a3635da6f90ad6996f034dcbc7d9073ec4660e4e5198188db4df27da96763bc2456f033ec83a067d89127ddea5988f93ee4e4c4a52443bd067d0f94a5412ea72ad8988dbbc7788faaa912367d5b91b4e47d52be426e7a8991b4e5df031de57841a456e0deef52c1e3aa3)
(br 98
(k 9 14 0xfb4db549eab29cc1c525594a88b0e29cabe26f30af7d88d9aa79bee4e2b2f36b897aedfe07d93be5073ec5f8f9979071564fbeeb2d715641d2f5d9f6ff38d8451473948fb3fc89bce9232454d5f139c92541c354f3a4beeb21337f9f74914f94ab30705791713a4bcc2be2739b88818d57dafd2f1492fdf7590bb97bfec2910c789835abcbb838579e49915e4dcbc6187f2adae5649fc94309755e950ef3f9166385b42d5f137989f13615e5d4a932f31134d932b70af26c26d5e7d56879c4d32517c90715e8fc6c8d91b459275d841ab55f3d09f07d204baaf79a54569aa30cd78dafdf7410d32ee0e0a55d88b599372f11663c4de60b331c8f2dd4a4dcbc6bafc5b9564953625ebf45c4e062fcd32ed070875d8d34dcbdff310c72bcbb26c8b1770f56826cc329692f98d8af30c57cbc49d4a0bb412574f57a546385d1c55e4bc63d3d171379877a76a544c2e8359f48ba7abc43d165d95ec383bc47c8f93fe5e0ff42d5e9f2645d92557a6d6e1364fbfdaa2a4af1fe22dae5555923a8d1bd5e9f07f99da657897d664a2be26515594aa6e0f21)
(br 86
(k 9 16 0x1de1f5f249df6af25a8f8f93ec4c235f2819597db5c354f246a5aff0b79489fd75f23beb24a44951b294ffaf9135b8ff44ddef9aa90b24a49c46c4e36f924e22c6f5188d4b626f313244cd52170745bfe92226ef2270324efb1169c855ccc45d3cfb94bfec291146107419e48b1172f1257d9dea3528f91df0742c92bed5e224791f63ee6e85a2dae49d1b15ef324a8dc0c5791681cdc45c2e2626c57a270b1ae2270b57889a2caf28d36f313d5289b1f62644c4d9173d6bc0c22dae42d2757becc244c7d8bf6b90389aa446c37c95f224b597dc9c89a4628d1352c2c40d7e89adc0dea38e8bb2931b938ab2365b42e26ef48d043e451beeb228e3a292a34f469cec1f5f211ea37dc9d4a2174920e85bbc4f4979be4ef9028cdf5993bed5e22c7c9f6bb1167c9f6af206a76b88f91eef1842955e174a5519f469a168b03d8b67d77a9e264e4898bb9794f25b3951d845194e28d1345d25fec10a75d92726c63917138784fa8e1644c5fc2c25f418984f4bfabc6c529534dcbd4f358188dc9c9391b9acf442d4a4d536a324abf7d89faeca9a7ea32269f913a9a2c97c9c54d3b51a2697b4c22cfb51c2c22e5f357fcc44f63a22e269391349e1e23a89d5489d250b8d9274f493c3c51c2ca0a9e53ce226d9231ca7abe1713798a9a1ca329242c97b4e62a5276af06f29c85a2e925050b77c4e0ef1)
(br 74
(k 9 14 0x2ed4112787bc4819e31b26a7782cd5f27909e21c4ef1465285d264a79c55f277cbcca08f1505a6505df071a69a90349cd30af89bbe8214ed712f56523939deaf2c23f8bb77843aeda6a57cb042ee4e2bca32edfe18249d1e8fbe41c49115ec193bee36564185323fce29b0ff57c2c14b4f4cdfed38392d4ac8fa373b1827da27350b3306b26b93548d450e26b92b598c11c5f7595791f06f60bed134887f52c9c4894b0b79d2414193bee364a448d041755f3b14e5195f1313b1765190b3f7dbfe0e0e2af15f3b1f72714623d1657c4de630c61acc4ed4a899fea31861f6267fa9c539352ce598811bd233ed05e643c6194e3eaedfe4ed1b282f37dabd83192b23e64e4a457d65de44e323cc89a4e6bbe6c249c9b063939a6f908b34d0f8988f6bc0c49d13aaa1eef0bb5995e2bcfe8c833a44f94fd3685846d4657c4ddef3a0879abc4fde6276f357c9d0b0a37ca0ed3908295a6d71410e35993bec6b96a2cd92294d769be49390f15f2b89bbd8325)
(br 68
(k 8 13 0x56497869be4fb57cec15e915f85dbe65e2be43272065252179921245f249c8dadcd33bc4dc0c878ef5798e2be4ef3a0c4c29dfe4955324a53d543fd4e7d908d73fc7d9fe915f88b1e6af0f3a08f34d8d712d4e7d15e45845c0e82a515350606639534594149c7f88b83d4d5e9189c644d9138d976858a7152539ae4dc848798e55d17137991324a83a5e46c48cbc8d9834177d644f94e21d134bd36c91de34e262ec5dbbe5ea514e60cd48997e2ec9b97ade06354afc6c1373f79c844d636bf7d92114ec11a65fb5469c1c132d34d8d34589b264ef27ea75dcbdff31)
(k 9 14 0x4597e912bc79b5c40d4643c9b899135155e3cdae2345da8c1173f98cf5fea729254d495149a46d073ce7afb1462b2812564f97679a42995793928c47a3f131de34cefac8f35b8fb40d93314d961085c0d3f3250b311021a693d3d3b42d65ae3bc9d8ef49eb2a315e2bd6628d372f0ab28d1e4dc4c7d99240daebf48c9427d0f2ee0e44de646c9b295f628cbb0a751cfdfe2270311641c4fb5536ff698fb3fe4e083529fea3236bf1a7138584dc1d39354c10a7899745394621d1323683a8d366f17e51819e16a34d84e4f685a8e26b70d33cd1b4bd0a20cbb4c982a509fa8c839136a96b19e5ed34d90728c4fd4f2f5dbfdde5050b12f98b4c42e629b15f5b9a71313e698a0a7d6e282874db5c22d0e51a4e1472785bec28e4e5b92150616f3226227291775960927236858abce46995f0f3cc57a453713a08bb1463ce5e89a6ca9c2e62ef14a28ca5939132bd410af95b05de227394ac90a7cd76989b123270d3aa9e628c9b48c4c48936d75bbe64a41cf30a548df685abc28d365b81e583414bd4b310839219289160bed5e20741204f13054b3b14a2bca514aa37dc9ca09213067646d07305f615f2179b5c4d8a3859077885194f3b11e5b94a22d4e43d364e54741818c711e4f54145936af28de7132722ed6e1a7531473f0bb53c860e28c6b8a35da9d824fca317687a7ea76abfe327d)))))))
(br 86
(br 100
(k 9 13 0x504f9113aa8a398c0c7c88b29e061bc990f380a2d8e40dfe40cf9262c716624b5963c9c4f88b46cbf2cc9f9e84fb54f380cd6128712e3ed3145898a2c2068da7e624f5f67f9a820679cbc8762a2c2548f0f19da7e16a3598459f6870f65193144d168d12a979661ec3791f1b3ed472708f1e29f518f389c2d8e08b29e5e29e270369a943ed3f34d5212f37a2c2026f9fa8c83b4c97a3b0f5988b28c8ea1289c6df22622733f53eeaa31fe87a9f1311628c87549014acbe063ec7dc6c84a54095acbee3ea31f280cbc8494f43d2f459331363a6c889e6788fb1598dcd53e146b51e6a71e68b2369585fcc67efb54851c1c45946f359899a7e8b116a321e28cd383bc413e5fcfd1627c952a546fb8b888a4abf0a79ea26970a65393349d257da8c898fb45cf39f8a94d48bb149ebce668b7c9074444da6a0ce45a373154a8c45845cde22555578d8932168b2564abf2760de5fceeaa29cb51feafa2e922dca9a0c4e06d7)
(br 82
(br 99
(k 8 12 0x24a8d9e7491de4c5f680cd4929de4052523749939259dbe47983ee5b098883dc7d0b3c5012364ee4afb08f3ecb3938fb859def3aca54a09019a8d342d359891f53e3a255494967640d1f42c3ee733b3cece1bc77a033524a809def906f8b86f79a56b2a31e6505318181ac7b16cbb93c9426e77377c8872dcef10e4ca6c5dc9e032f1a64d93242676315e61aca303ab44993fa6c809f28b9b89dbce163bd0b1093466a62a166b1a24ca6c4bde24d60246c77cbdf24bd4f79a2d0f13)
(k 9 16 0x89aac438f6a320645e922acaf7c88b9e47c9943f8a13a55657a366a28c51c0e160ca87226ab0ea7990eaf779370e955c0c9794674c5da68b1173f9413bd4e49c80a1642de72b3bd5e207414eca0c5da6951fe969423ec6b24c7c9f6a3146ab938af28e1621c44c8745abc43a8c8986951aadde22c9728c3faada6d11a24589710e8b4f84b9b4175133a4fed110f4389a9e5d240e268b55911097c753525f1181a2cef0991d2ab3f91641d2ed127da621ce910e21d16ef0fb46c8b4387da4c898873ca2de6f906b22674a0e7642cfb16c4f9ac8b43b455ec50af778d3272a4a82d5818f93a53e2acff4041fcaf35cbc578fe34e17131e21fcaf88ba5a2b722297848a826f5192545c50c048b942286033d09b3c8a726e5e26280943357482027997a369b43c0c8887b1fc9b97bbcda35d353a4a49496289b8193d4bdf2305019aa1d161fc8fbbd0304b3fc5c418f62b903264be4048fc5cff631e63ee56424f33ee5a264e93ee021e67f8b96c8d89e45a0649e2e874aaec10b031d240e5e85a2c43a16af1362831785a8da203c5e73f2830f3790e8b11e1e5e63446f1e27943abd8a1bc4895380a1c0be794390f4bcde9b1e25789120e7943b14202f34bcdeef5d8d13bc22c8516e799e89aa84d1445d22833b97c0c45dd283bc5a6b3))
(br 106
(k 7 12 0x17f091136293d424ff1fe875d913424ff143355f8c52ec4da2674adc2dd22bf36c0c5192374a0626b3d7f8af6296e20643c24ff5fa7c44d3628280a6dfe207132bd6e0f6ff157130938987d4388745abd8a1428722640d0136961524b29107d45bfc22e16af5fbbc5f90e12f3c90174b4c43aeca34d8f3216ef27695a469ac055eb31763ed362de2625e899d2f35785bc4c29d76a30fb22d035da1dfea9)
(br 70
(k 9 15 0x41cf340dae40e267fa2c5793637916c71ae2fcff8188dafdde3a58e591036b874b1de21034fe12d716a849f6af60a545190e3ed8e3ed7e59cd77881ed7e9121c5f9f54241c9317eb717eff98aa42ecbf4893d17e37d3d591e7496b93f46d2f818c5236bf4f8a4aec24692c5042692918dafdde4bc89bcce9206749e74963c74579765f93e1fe57cf5de17e4fc5c5d884cdd7f03176213371fe57cf57eef0fb22e6ec72c86b8ff35d4640d0ebb15ec71fe42c45cddae3fcfb42d5ebf548af0ef11f77bfc77abc8bb5e7abb1163bd5e40dae40e12bf13784b1d2b1125e7fa022bc6b95e8b08b43845a6caf74a7d8a4bc23e797792a9b1524452ad71114052aaf08da5e8b9885487fa1f4f45cf6222a497a2e02875d87f152bb1117f881d5d1b84a2c445167d91755c98ba51181b5c117013ed5277abd7e15e6f0a7abde68b2630913657bed8e2bc27b096b90957a541d2af84b1c99a9e7f86b284e9848f317e2f9494dd4f43c0dae4750957a2d83352225b89725e8b6b87d2d4fb12f38a2d5e445011558fa92a329e237595263e80a1c6b9618f94f286032f14278a0226c9791d91abde61328fa66ff1161e46953b5c8f8d721caf99c26233d5d88b1465d95e1f51d45a844dd169115f0115e116872bd424ec45d25231b14f5566e1ae8ea13032aeaf9ec457e46ca49e688a8c4fd374ed424dd2215545cde22bf26f2f11b3e932284918493726b2f45c4d8e10ebb2065dafc46e125aabc1bdae1f67157a5444cfa7db1c4f47fcdd7e424aaa92ff2ab134893726a91c4ca4bfd0e4bc44e9ea4899c4d2f48e7a18e6f6f5543febe9a9455e1e63cd2f2d90f3d26695d24aaaae97cdc5797e4ce5f4f6ba2d82f9)
(br 76
(k 9 14 0x31cbf4f4598b379d74978ef8983bd5f3d5d9136390b3bc81add7e6d1764585d3fcc50bac74384db1e263fd1b5faa41deaf5f9233fd762bc9395e5d109599f72363a541767a202af49cff9784db4c34e16b7202c789b44749763a58e16e912bcff4257e3fc919fe6292363a1c629413c58f132fd521c431dd2f14a8b32bc89c8c49dd2b712f6996eff68ca42dd3d24a9ecbe4e16f3d16ebf84893a36bf09b22e46c727a9bade260fe579161df1f405772f7fbe497897c0da23a58e1f277aecbf31e4e1f24a9debb1d2c70f99389ebe50ebf8485493e69b1481a3e1e50311f3cbbe5ebb1764bd3345afdfe12f48e7a959debb1277c92746ddebf1d248d2759b4416d2a9788b5f9d2c757c444bd765f8c52ec849fe88afd164f83c94278ba4bf598e9639134bc81adc778ef578ef40d3640cef4065e26dd2bb05bd75552034974b1c3fd01978b78dafcda5551307f22d5e4bd3662cf4aaa7a5563688afdf20f29b2228dabc5b966638b731d5e1e5372f18e136d3236b79ec4c85857d251183ba5a31d)
(k 9 13 0x62bbc40d3560acc59aaca0903988c774adc74a7c24e06216a3839314a4988aac0e52939789faddd2d11522474550440dae24c8757d3da23cd0327a51bbcaf8af28c63498e928caf9e53e1e4e928d56d18e857b1412abb3067a2cdd2ab27a74a7e6a1666892ac112b3bca0b455ec50b33be4e3be362168dd0606bf057a1c6bbc58a12b79abd8e2a445d16d707945a1d7e9f1de609275f85dc250e26f0323eef345fe12abb314d16baacbb11272749e63bcd11de68ce5fe15e3a566d126a5992a2ccd734caf68b047f88b28d036b8ff3ecef57afd2621231e62788af425426d0b51f6265faa47f88da4c35a6c5593685a862626dd2d15b874cd4ff0c77491b5fa7c1672f3a5a2146d72bc74acc2be5e74b45822072f46d7e931424f9de598e96390341cafc6c40d372f20ee968ade3a4d4b33bc57b1c4258e9504db456f2f26e5d89b6384db456ee91037f8ff266fb29f036b8b3236ef57afe22750979d55e49d6627e81b5c89a568dabc46cacbed5f27608505e6438448db35289414a444d2fa0bccbaaf628609164acfb57b145195eef0af959f7270912bd35288af3a9414dd3543c6d7e146b3146c71334ed5e46cd73fd0ec50a32563fcd79ba2e228dafd3e116d71465d9a245954629371d1763bd7e9118235d7e7506bcd4ef3fd76444d16289aa1cff609a5564a5134f494a263467b1d11e4d97e25e262bc4f9e67a46c26d5e8dc4eca511fe4bd5e1ac7b6b9130bb48cbd1b3192b46cbf12548cbe52799756ef9))))))
(br 106
(br 142
(k 8 12 0x7f85f84993ed33ead5df311fe146b72fdde13eff0ab5b937039e8ef1a707116ff08bafd2216f3d52851ad53703a4a845f8a526c5ab4d1612f4daecbf25e9f87d9dade0628d213244daec819461f4a190adcbf4f86b1f49b41c31956b72fdde49cbf16ea526e4f4a39fa5e9b1424bd2b1a6355aabd67010994f97e41d6e2bc83a469b2847996ea559ba48b8ab27c57acde67f9132b2294a1a7cf427aa5459134f4bf4cd260612eb72ccab1e622cbf488839e68b50abddec5)
(br 158
(k 8 13 0x3bd4ec131480afc2de0629dde7d20e7d8264b583ace022d5de40e269b1924066a6998a18abb4084daecb73153e3ed52284c11019d9522853eb7202bb09f9db16061560fa8753b044fa02b7156c5778fb176f33bc9f93f9ac0440576406060fa9f69cec10ebb7d8bb2de032759a949d9de4d42dd429f11e3ebbc247272573b3eace0227c3e98aef0c59d8bb93acde6af14a3ec64976a75489f09b5abbe024049f2ec1a69f5da6477ad4fa26c9f13b4fadc40d3ebf325423bca907d9d87d3ed0e0e2bb4ca7d8aff)
(k 9 17 0x16a64cc42bc7f122ef5fc04549032dd4a2bca55aba42a6621e7315054a2067faec81adc77abd22c52724fc69977539893b2027da067f90b40e27394085da643ce42b51f68195e5db045f9762dd3e2ecf3598bf2c69fadc79b05df310bf2ec89ade06e91fe8b89f9d8a9b4d272d5761fe59b4c57bbd822429f2cd6f0115e7f8b37d913818af79b16ba7d09da26748bb30602a5113809d3099a9210bf2c92f4842fc9b35459354853f01232c5a2864a9cbf0ffa9c845f9a6628ff90874ad4bb2fcc59aa7c449227faa487a022ad8228cab5b8ab629015fbbe6218aaf202b515ebf20618aef17f2b859fe8b821caf5fc04e91135595ec518a156876095e3257ea19aa2c3ed03406767f8c9284c53a47fafe6a9f12f26a97afe022dc57afdd2207494c58a6d20289919405fe404e984889cd46326af314e5aced17a4a041765acc512509d2a9b689f3bc2dcbf4f8b72fdde7d1de7d913818bf43cf33ee62a10874251222cb72fd42116c1242bb2dc77a063fd3545a22bf329131825d96f213ec041f602213035b9095fba4458ff4f848c4e06122bf2dc52aac45abddec5aea345a860966a51f6a98c83ed76a5304222a559860c4ddf251663fd171e6b31e6ef5185bbbe263bc9f5fcc51213731117839f6a9748ef089a95561315d916a559877c4d5ef30a92ce4efb13e77bfd8b2d)))
(br 98
(br 142
(k 8 14 0x2420af50b0626f92270316e1a3131225dbbd320bb77a4268a65fe4a4116d711aaf5094ac10d14d8ef5da65f32f15e4c89f45c2fe929915f5bb46062bd372fc6198257da24cc4df31b2667f933818f91a27ca665e10a30d1aab266958ff9b9de9990845a7c3e586ab10348986995fc441c45a96f13818590af8986345c999ea05de40cd322caf1865b95f13689375644fd335522e1ec8b26cbb4cd3e43070bb9fa3622c5261eb315eef0af60be4f231c98accef049abd82f99788d916af18657be452853d165d57b1e26f32422ce2e122b3089aaabca568845aac5d92b57a7c57b1c45cc72ecafad8992bce2264a5a4acde6e9)
(br 70
(k 9 12 0x9f2dc4092b0712b859f64c606c108b7da064893ee90c15f8c325c9b5a86d3bc4cb1d6e20687ba48b9def35585b582f30fb748bb83c84798e91d2f37db1c304f345bbd5f290585aeb5819f61065d8a56bc0cff6081a5f6af1f681a94818486c6af7da7dd22ec619ae89aac3a49ed84f1304d2af045cc5612e89522cc7608af74a95e735206263038d91724298c0e0e0a55dc5de6c90bb4c87dabc5288b57a0c438d25791752aec5791752b5d8229460abd138d8af4bc305ae5d8b0974584fa7112a7d9164ecfac157cf463845b055f1379be47d98613f311867dd566e18eb708b98aacaf15e486663ecaf25e5fa2c57b0e6b6d0fb3ce562acbb8b98e254bf77cb69e2fc950f95f838abe420f338abd2b6da288fbfc999864cadc3ec34ccdfe22dae3cc951e68b61aac778bb8d917699822ac4acfe4f9def345a947d9073fcfb908f3959231e73313379bedf277abe7b11)
(br 150
(k 8 13 0xfb0c379d6461a4e7d9f4598fb3055e3a5865ba4461a267f857986f3accd44d49b9787db4535748e94895311e79c5c9387b3ce9e7fbbd35548af30c5d95e832ad2a1de79a447d94f4ad3579b0cff40c44599527f84aacc368e24a8c389aa5e6c91a243830cfe1f5165d98f5925e899e3357989ebcc53dde878890721e63ac2f322f390efa08f3acc94204d19e8ef45c579f4d1438ff29ef34ac451e3bc40bcd411a3115b85b8f3579565d916ef1f6d111379b1c6386388357bbd0e8b888abcc779a5582a5)
(k 9 13 0x4d4913e435c9179b244c45d495e63c5d2a50960e99fb0df63a4b70af7dbceba3ec819fe79d74939f77d12f7f91379d053215f4f15e4f9524a89cc5c81b5d0222ec33fd337d0af32945789762227c5bb5c9782eabe26f327e2d6720d792cfc4f98227d33371af2f22739be8af23688b0c9f35c89a5e9da7ef31525ace4bb6d7c8f12548110e5b9327993b35c7dbcd82f912a515d235e5f111ae5da4a17687d04f997860c0dd224e9fcc489be5e75d529f4749e61ae7fa62870ff5595e958888f2dcf31a5f208323d524452a6914254cc59241cb7262f31f339283252363cc873d8ff12baab5cf3116c947c4498a22e9528f327c77aec4a91727c78a1d521e6c31764fbfd33110c334e22598f35784da656ef9262608ef17699306821065da65171f68b9de871def388843a3cb71a69915e45c876bb0460bcdf2a53e8e915e61bcc1deff5da1e11659b0de6990995d90f558ab25687976a9618ab1e22ad1ea96b877a1cab1e24ade69557c44186a92be2260831a856e20c9f22261aed322ec7889f22c97db542af79be441c34d53117f89f28422d1ea96b822d66951163cd66991164a932a917645a8586c90bb778bb41c2ada277c45fe1d2af1d260aec7b22f071765793f1b7d837a847488b60cd5118185db0460c5c870c128576997c84f9664ad653515e60be51179a94bb3d))))
(br 90
(br 142
(k 8 14 0x8d9fe8396641c5d97f1b17eb7306064bca32fdde3fd0721627d6e29d1369c0c8da0e2de72ef3ecc444e062944da65de44c7ca06a30d73e4ef5f9033be271b2164d849932ef518ef89c1c77a2630546f3a48819f2b72062fdde7cc6c2de43073cc5191b5fa640fad37cb06aa0d38d9825b89b4cc0c5b89945da7071162949b4f89b29c7159bce7aa10811ae8b8b87518d6e26a8b2cd8249c40d02b73bcb327e81a6d322ed1744c26e5f0316626cb781cee0e24e59a6459a420faef2cc9f5183fa84a726cb397aec2351659b05e7012b65292926d6e27ab729238a8e3650447d24718382bcd3498d352c1c908d340e269eadc819f2a39c8d311b93a16af0a33ea7646d2f318a125ceab72ac49916899039e889a027d51a9582d1)
(k 9 15 0x1aed14c4295f32514af314ae90d13a89b2a586204a910326d2113713206e93ab456e24b01186f32722769f519822a69798d295b8c379db5f222e74aa460a2e304a33a9e6f91ae344c1979e6928f327ca974d754a7d0fb0d768c2636608c11421fd2ac37989b2cca12548494230e025d4c869c0cc11670122e34e0659a840d340953039d8812a4b38b8c1205e67d18277a2e40d4223692b5cff688d11de68ade03412021f6d18d901608bb0a7989830308bdb4db01748a11830179cd54a0609e68b6b94a0a96b98652c5d1e20e9f4d842932529346b94a5d59c0446c978accfde68d98284c9c6bb4cba9564cf4798f3809a23465225e3ec04d10971a65ba8cfa2bcf330d2ac17c84f95235d664dc044d94689202166d730d8295648f908f2dca354cc47794644ca392a24478599df2f44c59975e63e56e2ccc951983010d7978b78981525927cb39dc04d751b454b2d09abbd121e31b193073cc30de678a64424f98da0e27b0930de761079b0c879e6af1f684b5e92c14a88b1ae3ea129aa543e49a183454a8b73054a15ef93ecbc9d9318bc1c389f22950964bce0227ca906b9e6c14a869982d781ca45f8d36b89b1aebf4585fb5cc35484d404405aebf4f9094acd5d28d))
(br 158
(br 100
(k 7 10 0x1e6b30a723c9b4589b4f9521524dc3c8b05942932bb1574fd272ca8d67011e69293222ebb1355d9fc4ca6c35cff45a36a98886b9743ed763ca3443a2ed360a543cd1641c9907f45bcd762ec8b34d661a6731fc46a2d82a1)
(k 9 15 0xf926440da7111f6e91f627f0345c3791f2780a8c1259d9327d3a455a86062adf225711057c96028ecec3fda64fcaf80a647fa0228cf6404fe2bca341aada2b7087c442bdf6e95588f11b7d88f1fe02e98b80fe556895245a0c5487f15f2b2ce4f014c90144425c8b4688120288a54ff171114a9278088b2bd42f911657acde6c30a9474810ef5196e4cd042dcd32a60622e4c9e77958cb377c44fa41cfb14f9dc0c9ad8426aa74f95259cc41e60711748f31418ba4aa32829908d3bc43aa4f63cd17518ef4cc452a10ea92770345c8b9f44588d2623ccfaef2dcf24d50e74a9c4fd464ec3e9172f20687428f940cef4ca6c8885d799461e7270faef4ca5457893a8c26e7e93bcc939de99379191329b24e4c93f49de6ef3cace0241cb71a65ba645bbcc4fba4539e63ce2e20e853a4990bab7818f37c92b790e93cd3e1d2ab0fe37a660612a2ebcdf3631d249cd34c92726de6b350aec29c53c5dd21a7033e4fa194a10fa45c35c7457be49b90f3550a3519043956a710f43a848f81847a85f2d345823cb30108721e5dd04b210f19409f27d77877965011264590ed707321477a047a8f06b2067da8d024287da8c692648526885264ba8310a3e4baa11413e4fe1ae41c0d015b94122e43be5a62dc8dabdde7d688578af28c37b4dae5dbe42edf22ecaf80cac2ed1a25cbb69c0c959f2699010fa8faedde991866b9019aa4e2edde2ec7cb5da71715e878af808d36b88ba3ef912f6991b035da1c9592b8885d95e4b2c643c9df21fc2bd428f8c36ba366a116af23ebb77bcd2ac1))
(br 142
(k 8 13 0x116132d35998e166bb31ddf3110a4c9822056e1175da14993044cadcd62cc59aec77b1cb72ec0477a0215e45d3cbad10993cc8963877a06b711a7cb0442d3224c8b1ade6c7508c78083a9564cadcc168c4c3cd8e2ccc718e5dbbcfa0fa4f83ccdf3f49d66bb22e4ca222cde6c7306020fa990834041e9f532282894e556b722e25e93c0532b32aa4784cadcd342cfac168a8c4794e28c8d4587f0971fd1a8b6184066abb4f92724ebb34d660a39fc2c5b966d33c5a2e9)
(br 150
(k 9 15 0xc1166888bb25ec70b32a5865d91163975e624ac70ef3e64b2f0f363c4d1e3bcf918f135b89f32477aec9ca22c71097997664c642ccef5d9923eca4bcd8e4edf32551a243cd8e608a92ccc717688982ef51a268c8ef3cc88d7435d82f9929f447a7e1e64daedf277847c9d8e2b7270f35dced6630cb713579982c7898a93bc9f32477b0493a76b324e89889a9f2f79b1d47011ae8b90e3e676202b73062627d0110b22685a0d569dadc9790b8b9391f3259dacc2733b44c4d0ef48975064047cb5cfac151b44599014942ed0e55d3e223c45d95963c95110bb325e25854980a225d79869b24525e65053b92a22c715e459660819abccc93f91146b0d1e20288b248893e64a023c501445e6c70f380a2227c7f92aed462bc6394910ed14acc71f7173ce4e3cd0147c799a280b5e6a7f10e7988da1cf3578971fd76ef0fb9da023cc83c5e928d2127f9257cb4d8295)
(k 8 14 0x445131e6505114a9195090f3e4a0c45a32f1761765bd3e22e924a4a832cc4f15489ca8abb304c304dcbe723a52fa292faab462218279cac306032f2021832f2771368ce45b93b0d769a1d83257c9033e45dbbc5d83be628caee827ccbca085dbec6996f031825dbbe63112169d9823bd4588860c4c60b5df32511192a324fcbb31cc144662f32766189dc0d7645d03608bb0bb81d1622e9ae9f4838c310e5252ac72ede631c8c9e298aed461e4a35b9011922ed471b18664c1c809f2b726212ac9a4895202bb142c73e6c2f32e830cc7898a722e6b2dcc397a850a186a931c2a4ef5d9f408b5da1d1797c062222e8b23c7d1f226aaf898af4387ccbc35c4d8ea11358089d86b47de7358c863a1d170f29a9f2f3a4a558240c1073545857ced17203354ab0495901080a548954bce6a2db4914979a03358bb0dd28d))))))))))
(br 142
(br 124
(br 98
(k 9 13 0xf34e4ff0bb799ff1111e9c951a18afaacbb798ab7fc9c9c94360933888718396992838c1d253cc0c1fe995d8b72ecaf9984d95ed12645dc5e361163c96e4958e13349113255da942d4d12f8d392868ab4990b768c94f29b81cbc11eab45852a2d8e495114e55e4c43d9573d25657d4f55c452e0bd4d94ac71de26c8f638feb72aa306922d4a19cabe36136d314a29ead4db1c31a3613a632f4f64bd36b729e9c93353e22ab81c4c97a4a8881f48b5688b608ff4ccbc4592f50d134ad3311049916ad17699275af25818c38dafc4d90344d6e3fd136084d95f138d82beaa7511661aaca789b468699766b176bfaaa662234c8b0d39ba269b1366195f1b13e5a85f4c93677aee0f212621c463a8457956c1156b78993b8b89b0994dbfc59c5e5e1871717e5786322d87138d847aac458a53fb0c186ba5450a08b559944594a6195ea19cc4de61034d877529e44dad452b064a3cc55a2c3cd6e578a52bd573315608b5597e47d2f599374fcf6d61363dacc4db1c8ba7a6415e9d295e6145562b6632cc8b4cb0c26451a2c9622f7)
(br 86
(k 9 16 0x182789773f1096095e3cd43495772716e25c8520c8d22d7657ccc22c855e98226c1fe86a55dc0c222bb848d73c46496e9708b42a4a52aee6629452d0c5797725938116bb4696e29d7a4fa142ddae4dc9450cb659a96067905284f46ccd1b07f3d91632537035384dc0d6646c319325e9252d537035b91b20292c9cf157840e4a7b22c40d662026b47916a52bc26501496069b6385388d45b5c9aabc4cd2792a444c88d53879a351626479a9d2508925a4f173fa944ca4a4056a29c9949459ad4f29b5dcbc234ab27a32622972bc358ef45b1c3d956b7998a54d460aac64a6c4bd36c728e1372fa8ade0613646a2c5e9fcef0ce57cfeb714278abcada8e9bb1e371324e4f8af26d6a26a8b08b3fa94ab0d7818a52d5a28d609764949b1e21bde6ef27c4450627c6f9b868c45de4cd1b89a358e35c9b4ec9287f1bd4b1764815f33a39fe750a74d9397fa14579034d99325101344fe4d86f404d13c5dea55ea8c1fd5624f2b2ad6645d9213680a1440d2780a949396f255e852d448da928d0fa5283da4511132f192adc9789f45a122953240cf192a6d8ef71764bd43818914263646d4317678a3650e07553a8d7206a70c624f1155c266a49c3ec0d4315f1b5a8f717678cfc244d7a185ba444f9269a96ed79fc0c5d9e31b0bd57899126c13c5ae157590932accb5d48c9e4abf)
(br 90
(k 9 14 0x30c28e5e2ed038385ea6c89b0e36850c38d8ab2f56e32547390bf30cce28cbf5da648d8b70611265169a8e727d23640d3634cc226cb7236ef22ed3518c32fde21665f9472725223d7ab70a5226c953966d36085fc6d031865bbdc64a8c519ee5fa26f144c945b9139c92f30cbf226d34c88b23681a276d608a530c286635b9868518623cb7699473904fb4d362dd869998897b4c89b0c77a5e34e2634d465fa648194e1ac8b46e6e48626c1aaa8440d3660855bfd4632442af414640d36855eadc599365fa642dd4249cb73eb0450859a654a16e8526536bb978a3069a653626d7721145528a2a4285242994dc0e0e24e51959545ee8509b5ba64116af509272dcfac11ee93b0c538a13f94661936bb798af28c5b89fa8d3703176578af5197f270b726d0a26e0615e8f08fada8eb393bde4b010f31a6b32dd4a16f034d91b24ec10d64dadd5e3cc6995ec12365254757e06b789894a2e9d9e65d14e7789b2bc7d89ce423d4a44d5e405133eb04113371129d24eb35288923cb3578bd4dc9546d1)
(k 9 14 0x61a6493bcc3dd13638f761bc49396e2651769b046983cdee8da6d861ee8dbcd6f3105bbdd8645c99226f3638991df1710677a8d762ec7f3bcb71763245bb1e267b8bb32547312063264e2de67112068d8bb978aeb1dee2de26f192a2431cbb4c877a92bb8b8f346cb77b85591b79adc9bb04c98989caac5b9435da645d8ee458d38b93755b049389cbdd33257276092742576f39ea846096e3cd7630423ed3251822cd76f3938b72645bb060615ec1099598ba35936c70b30f285304509665d7989b4cd274caee5e16f0389881c94324bb3064f1711e3051a7796f33518b7142c11822dc9b4c957111822ad6f2513349d8627ea160bcdef010c1558a14c93349de606b6395e29da6c1047932d38193b93accb79788d9e6c70ab46b044da3679956b7898c1236328b778a6446889c6d6e49d66f3089cdd124692d11e8d60aad46d1051a644796e51932a5089ade668185bc4e3631d0316e44c7953c6c26e5ed32aa555e2a33ea16621165197628e662de06990717989d28d827520614703aa80d651d56661f65ab749d82a518e69899adc81c1c93a66f314a167034ceab2f358ff2430724ef315539cbd46167511514fd3646bcdee85808f32942cca7116af26e8a2ccb72bd4b2f2668d89b0feb781c4c4dd133ea7aaa8ca46d031329c99420c7d60a732d1de4e47d89bc54aa368826d1b77a8c79236818f2890428faa38d8a381cc43f8b328da644c8d9e4c95b893acc9d14e8538b04518a193f4da8cbf8184e91e5f95b1f54769938598fa4ed4f47da5ef01103aa91b40e261954649d033cb464abd))))
(br 116
(br 94
(k 9 16 0x26259a7e9b08b2ec9fa6ed66f04498aaf1769b9f9820bb2beb697a869b59a044f94e2ec5db15372318a4d893a669222cab2ec50d76b39898228693d5450d3a45c65a2a509b4c93a26cea26c26e7ea72ac4dacd0a2acaf28ea1a7f1949c3b85b47c29e87659fa6d4af11364f893accc15188b57887acc93a7eaf40860c9d6e1570f0fac124ed152822d565bcfd23172b31161166540abc878fe43cab4588bc9d463cc23da33557a95e30b066aba4b2ba61a0813eba66d04f152a460eea728c3ea3c8d608a394b19166204a555b149f93f48ca5a08b294b3f78a429b87bdc4d88d428af14f9188b85a6c45976579173fa95e20f74fd5d9aa34b293f48e6af122631c4daee4685d56420e6789d49191348d1626d87359684491e38cd4918a728caf9aa34579e24ace6294895dade6613f2cd5e991666b86f57a7460a8c5b895adce61557623d4607d47cad5e5a41bd6e5d9474145cc33fa964f0116e4e88b538bb22d3e42d3649c68ce49ca42688aaa14bb80cfd1227ca714e8b15b7ba6c4f94ebb9185dcfc16b42a2d4e50c8522d565ad770f0a75d91651cce624fc16f5b50e7f3924f491365597645a67310c393c042ac9b2328b878af93b454a2dc52abcbb08d6890f4cd1eab11647a8c50cfe458a35da9d82ff05559a9b908aac2c3099a9b12d50536a32d61bc3099a9bada168b9f89fa9c27ea73f95e9b13f42852d6e728b87838a6c4681e93f214da9c45b0c4e682315a2af8d84c8e240a6c3ca324c89b2dcc5a79863148c9669ba0cfc4c94e2656e10a10b55a1944a19953662c857707)
(br 82
(k 8 12 0x176752033b18a40491c2576f31ee8dcac4b95634d0b518d72350b4f8a708f7baac8c91a43c8f28e1669a2d8208187847a05eeab628558b69707f55bdd1b0fe4fd1a62a2d871710b9f8bb34c41d773f84879c2c5dc2458d1e5186f5d95f0193857b0d3f4ad177b83bd74315e6bb10ab908b0912058abb79d24ada171787acc9f89ca2e1e30cc518662ce462b3636116c30d623d16af266878b7939d430caf93a6427aaf18a46a5e662725150e1eab7f8cd25c458b784ccc61c6c2ce122aa30451cfeb2b72ce17271391164e4fec555893a749ca2d670f7983fcfc05f3ba2e7e93acc4c956af10b26d2759c3de2d1)
(k 9 14 0xbf05bbdd7e9f13528a4066b0945cd24249b3a92734c849498790193aed32b30b9202849e29b3a87ba02849a480949849d56e574a4a22f31595750a26e6af722260a6b0946879a135522225e122cd2780d1532c71322358e41cff5b8971ff271e293a668a1828d9a84ddae46c84cfd375518f454e52720e849fe973c4ead11fe2be1642cc317e55a062e42c7b976851ee26d7645d727505ccfc5cc6e1611a3aae6121d4ab7f8ad7bcd53e46c12eff9faac26512132ff9fa0eaf688689329b2ec0ea88ab66a2aa92a664e22484ae51af324a46a322b66af763b34040abe4eb323699b1c8da4ed1888cd1165db1c33556d111626cbb4f95650d3f1774927e9b4cace1e2ac2bd568b09b5695e335321329b4456ec71725795688a7c26d325592188acdee176752ac2dcbb90a644cc25d33275b84fd9b331824bc3d561334fd568912655b055ed17f869a371711630d661765c9d5174f8bb4cc845984fced5ed183b145d97e628bf0a728d725fa062e246b943c5c96e4458af705dc8e422ddef01286ad8ea4cbfc2e4bb2dc5cb1643074f89089325d730f15e22e97132af93c045ca1e2ec379329b1424e932af90c1c4da1669a4e0f3015693a15e9fa6c9f10b36a5c855cc2566d5)))
(br 128
(br 106
(k 9 15 0x9facd1713f8bafc459668383da8c8b1362164dacd46850fa579362acf345d72979f8b916a5ccd42655e27d73432dc9f9fe50d3f8393f22cb397a6d764c47f9ccbb10b4b9770769c84699725f8bf5d91328d2f2fc509a721458af1cc8516e972ec8ba8c12244ae57639afc2bd422dd73214f85d95e6b2fc23d82a35e8d32bc3da8c5f94648d5e7317e1ed46850b93d9e69777ccc5f8c90e6bf4593526c5ab4c4ee56b74f8d3112b7167919cc9f89b5aa157af70a35f97606b5cabc294b55caac55942bf778ab2bc2ad1ef711ebf1723e982a35e8af1e5171324991f251de50d5f211e68591e0fb0b579dea317b2f08f24c5aa469957afd67270ef07727d4626e5ebb05955add4a2ec5ca5e7915617a7d2856ef713b5b9765c8ad5ea8c25f55116a148afe7e176558b51f56e5f1bc2f56e559468f0a15c8b748afd820a19e5360b240974409e676b72420d69b97aee0e27ea32fc3bcb79790b2644f91f3b51a94778ef2dd3eb90929e52128e7628e7e17b2597a6d6703)
(br 94
(k 9 16 0x10334c22c9b97b1c1af3f09b9fd0c4dc1e061665ba742754a8f0a55b95639976f30b34c8b34e91f43938d723c5b93e5597657d0c45976f399a26264852d4c118226e7e31cbb4fbcc50e0615e214b54dd0d770790848d16428af78cfc6396e57ccc5bc9d03044a14c15285796e81a665564e8924eb34c8f12352d56883c84264b75acfd034daee5e6b14e29c8b568c74cc9fbc5030f7274c8ef1672729e16e9135e7e16e9159c0e4abf12581a5e214489370349d2f2072521693bce7e1a2308fa42a5aad2069f93240d271772d56cbc3be66264ad93bcc4fcaf2764e27607255290349c9fa4f2512d9f88f2766f2d64ef325a9f93b26e0622e732d64f2f59881c943e903478af23e9e23ce6750d1184bb9687d22e8f9388f81a941c55e0df0311f273ead58253c4dad45aaec5a90b429772127626e430383a8c1034ad6e4dd64fa0c7b4b0442d6d1e14e61cd48524e40d36b55992324e5a67e1464dd1d3b4feba7d1196092b4cca8a9f032b616e55caed32752a3c10a5f26e7e23c5f95e47cae4e08b2f9373f81ace4a2144f85ba955a5c9366b27aa7a822de7e7d0265e35129f2752a3c2be562165e26e7e93acde6f7)
(br 82
(k 9 14 0xb383a2ebb05dbce2e1e6bb77ccc779253cd67271430b39dc1d762dd830322e9f879b0c689deaf0d15ba5c77aee6623cef1de4ada34312b689de598ef2cd76f39382b67eb32e4888ada193b83aecc1819ac3c67e1de8b99a4e22c771fc998c99fa4eef09993acd7616e4c95af10f73303fbcd172657727638993044cacc59936c71829d8ad8b932bb2de060c7789175dcfc3bc8b932b35dc9c5798e3bd171e68bcd577330ad3058e2b4c10fe995dc0cd622e4d5873349c9d8ef598d15bc0c26a1fea2f149eb6c70a2c0c59c9e9222ca71163f9831707f6392d77966f39aaecbb2f0f12bc976892d4cd8e0feb91164db24c131cafa5eb781c4c10a5dcfd2759849d66c9304378fe5993ebb8b9270fa2acf33bd8cb37787f0979bc9da7d66c90b63b93e49c37cfd66bb0b2c18192742c88dc44d8af3bc9b24eb340a640de47d6e3213f4385c5c9ba5e9f8b73be6653d0b93bcd8e226ab3cc8b9e7332667327e99a5c45d2d638f33be66f12769792f4ee8a3be662ad3b9fc0c50437cbe763ce163bc7f0fe779dd572768a8c59a56818818b8c115a60c5e6a09b4c847d6c479fe2ec7928b331cc118e752ac3a89b4c95703888b328a4fc95a7f513f92b5bb1de6f7)
(k 9 14 0x2ccc71e6f72fca3927a2a862cc7bb1de626259afc34d3e2dc9b6389b59bde4b5d24e81840c40d1abb97a2c9f31c3aace8b491321ee5fb250a132bb2cd2f26681849ace4ebf0bf306066392754566f7929b440d7e608bf598bf17eef22cb35582469b7bb1c81afd3e2fc8b27d1a25f0364cd459893a06b3929233049fa0693accd649c5ba46f10b34dc0e5e31c99abc30507a29f62627c8d51b44999769393f306064fd3349d03359034fc4da4e5dc8c132b357b064240cef27c93a7ed12cc68b0546204459a22cd9240d8251146344c1498b36196e751de6890227e60b44815b8b364cec46966176b956881a2d83170c38ba067792759859c845bc0d369997815e265772f2fde33f1df331de28da22648f4bc49932bf28d6727143136459a74f4ce622fcc9265821372f2fc6b936a39fc0c4f89b819355756626d3230cb340bde4a3bcd125c4eddebb27e2edde8b85dcfd174ed470913242e7e698619361664ddbe46995dc84468fe5b9a634d1611ab935d7616e994d851cfc68d1677038389f15e2bc57a6566c112e41d163dd2759b0c3f9214583ec5c20e9b9fc853e24e974fc5b89e9f4b940c1dde26566bb1ae4b840a5d4616e97060b5d1aa3998ab1ae60966a393b45e6b5))))
(br 120
(br 136
(k 6 10 0x464b910397903898aeb1dee177030995dbbcfa116c72ec5d9d4ab08f2258ef38c8752ac63bcd72a51660f73cc50e4659a66bb256381b6261b64aa527a50e4ab38193d1465fd5493a8aaec95dead)
(k 9 15 0x69a964a79c5c4955a34d192dd250fe5ba32f352b1c7989cc654abd052b1cbd988a5689133dc68a2e156ef898c77ba945a95e52956176ef1c455b4532cd9289f15ed109957bbc908cd13e53cc62e176cd779a2b50bb30cb94962e335de1decd265a2a5143539a22ec9f26c1de7d42a9e62bd8d85dc5cb31ee89b1c89b445d97244da2b514a4d43ea96324d4558a74da14a55c85a94b131327968af431cbb448c7508bd31d7230c4d66226c719f89d52aada2cd798f712f46a863364b1711a4bd36c722650c9ec6c1775d4c94b2566bbc3be264c54abd25e3be26264ab66826cb7133354ad156c3c5a8a36883db1cbf1173458ea35680a568a62ad63c4c26275295a2cd07d5e8b31858f94f8ba95a21a250e2ea58c91747cef14f23ea7c5d4ad398a8e7222eb93443bcbdaa8aab35a337015a754f932cd172b515a4caf57f318d913226ad13151a26bd0a35e9135a893a9ea352b442157231d5a15a4fd72c79883fa941d53e27c3fa955ac768b35e70b0a7215723bd4a27f315a859a62bf14a2e662cd0bd42cf55a2cd312d489a949893a2cd7a4653152a8c42e624edee4ed4714b4f4c62609b42af67aad9c85eab4958bb2e468a6e7b3f1322dca35e8992dd6a3bcb70bb539de99528b926c5c89b53a944993653d0c3dc794dadc428a752b4d5b319794317e2b59b5506b9ed6b3d0cd44d5a44d7244da2a5058dde9ad545e8a568d465e13653af4b517abf17e5c87153b367f318d94f1325bcfc275467bacc4f8bf4989b35d6e2ecbf31c5facc598bb6b936b71315b966d14c859b5c9b64ab41c53229cbb0b2ad6485194356b2662cd276a783589b3bcd33eda42d993319784dae4c92dc9db1e2617689344778da68ab59a276a7b1cb37ba964b03))
(br 132
(br 102
(k 8 13 0x99132a50a54cd25de31c8b93e52cf44c94aa4bbde645ca496b030b54c84cabc26642bbaabbe0ea1088879a967b354fa060ea4c94af31323cd4b496388908fa1a943cd4a23679a9692a177ab40939fbbe3625cc715a9f11a5255540bbde6889033bc9f839031433f91f4da7daab90a5509036ac642e58e41c38cfe0614ac740e2325077a5cea1567f1d54a2922b67e0eaad52bbe3609351a2428956a5928a5888ad1461d53e55ae425c7b4f825e861c5af3f55ad422d8e61a95e611a52a9c4ed4aaf30e0ed1)
(k 9 16 0x1b4446067793e970b92ee070717664accc111ad11de3cda23455631cd14f879b1c639a2c146992a30428db1b494891114964eb377836d0c3be86b330448891598c960c9606bf1e640cc7246266b64fe06b392bdc156d18184bb4468ab5de2fc35d8268cfc2657e1334944bbe363044fae422cbb5089f5c92145d2e608f72ec2ee7ea1c3c389732759cf417321a48b39ebbc1df27519279eb45e645cef099509830322e778a4cee0640da2a301a699a49c45da9cef5083aa6c0bb43468a19753ebb5c88b2071b68c860e176f3081a48f39aacc0ab9fa8c5991ef71024cafe06c124e81844967271570351b464ab50ada08b94085da36ef40e2223683c0c8b8bb59bcd422cd173bc41e9e50d1b14240c1d762ad83031fe81a3649de6d1358bb40cc10bb839e6929831909f3beea2ce4a3cc79c958e89117648ef22252522f3638a4b1d82ad08da0e61a090240c46e7aef8885bc0cc760ae48da2e0bb0b25d275585145c3f91e77aae0627f5d25c2ce6e9284f9ec9de6d15188b8c730632f313559844cd479a775d6393f4ee07257ba944662e49d661fe4fae444c96061662e4a1a767d608b913a55b0633035f9030b9b5d244ed3f30607257b89f2cc25c9b40c1e42d5))
(k 9 17 0x13318aab15b2fc62b36672b4846093d87a4e4bc6996f135293349c5795721629353141d49923d5ea541d9ad1066c955a4cc99c958a2952759859b1642465252e453d169283d937254cab4929162cd32c563bdc459a287a362e4c52b4c617e7d2e45d972a51465f91692ab446e265f90725c9f90b145291356b44ea3146294ad155927236a52363fe42c54cbbc2cd8a0f6499363dd3f255685997e9317e9f166519364f8b33db544093e59b1469966315364bca35da94fa2cc59a9489a7a23c7b17e9327e4aad458ad2345993628d8ea56883354f430a7468d55b93f3313e41d3a49483a2cd156d7cc616ea531444cf792ab4518ad275662cc5da947ba429f21860a5c60a8c8ca74b22eca7b15367d182668c152889b04a290ba79aebf3355a1664f97f4f62a2c5b89b1265bc4ccd5686396f133354ad13a844a94cd059d7c60d3e4aad266c50bf568c152931669133358a8b1824d47b8ba6d989352359a23c36cc43dd8266964b352a9c6299a19a519654a19b314db45561925d86492f5dc951226c3ab1da2a50daae895a4ea1afeaa53d331b64a22697d746d3353649492a2731638792cc8999ac768ab44e69e44e6620e654082ec9b83d56421664d9aca38c7a7a8b13335a2c54cc0c778b71168d1ee996391b43c9744c99a4ea36887bacd2b11347853dee89cd51229f1356972c714f519274f576ef23646e264cc77c9d46d15285da7d1b1de63c4c528af4f93749d66f76284c457a372b629729f07f528999897213e4ccc492a958ac70c7a7ab629452b155622c7f0c55153252b1d5a2ac3c8c73a91a9f5cb459af3))))))
(br 146
(br 102
(br 136
(k 8 13 0xf71ef1722e2e453de6adaea6ac706d58932136b1265eed115a4f8a1a9f0f5589f5886d1aed14c845ab5930313214326d0b56a64f3ae9a29585dbc50f14e22d3ef78bc8c25abb8b8a728c4cabc64aee4226c64a9c99a9ebb81c1c21dee4cde627cfb15e93bce56116ad0fb5695362a1c6489b1fcae9ed5a62a6426b433f83de867f4a93562bcd8e15a18e3dc3d0e4cbdc3f895d3c7bd0ed218f2b96bcda20fe62cb43f9565dc9ca7976275e30f15a5398618af355bde2e15ac72ac43aec1ed8e55884d0c45ab4e95d9fc35d0f438bb4c9569b17655b1606a5)
(k 9 14 0xf340cef13e87869568c779b44276ef8384fa1e569e6d1528ef1a26393e77cec68c8ecab11e68387b29452bcd8e2628394b3b81858a95dec913b9fa0e2945fb250b81b545692a137071933f818b52c5a232468ac5df2913e12a4c55ad51aa56ac4da28c2ed2af32d4d5448ab1e65586bbcd3eb91564fad44c53ed50e2908ad98b24f623cf310eb111331087778b579b454b350d11f67ba07419a868c3c8796af70d72ed0f98c0c27eab2ee1e49d1b7d85595f2b15679c5c579570f7b8b52ee07414c84faecab2469fa6c98c2c9189b15e4fd36d187bdc2ade68ca16fb2825066a42c87d641450a6bcd663035e93f27f0f24226a9f84aec87abc4f97a8bbdc4acf32ed7afb13e55977036a8f73cc84a169f1f608162aacc37bc5c21f417b9f646d0f85af443d7a244a0c3d5629c9b216a0ad5ae505770303fb0e121fe1e1370f2d479b0c87a56af7b90f2562761eab1365ab5e06d152ba479a5648e525894a157351a22edde49c90a6c57976efa0a6491ac46183dbbd4e3bcc74d8995db2426d8e7784db1c31cab26e86d113243bbc4a95a748ab47c5e8222e55a3c98bce6aa58785dcfc6bac43453f49ca458cd45d8f628cbb132b52864da4ead98b245a477cc67618e7f18e5dbbc35e363a48f50e1e9ba08c5176e99aa96063bc4ee062eddec90af9b8814384dc0cef64ca60ef1))
(br 94
(br 124
(k 9 15 0x11b778f7628993049da8da646cbb2365d9fc7b8a55db1586242d36b85dd4c1fd3a274ab4789d23dae2ccb12b47797ea316656946215564b17656d466f48d6459946c90fe5987b9fd561772f46d0e21c59cbc4e9833d3dd1e1bc7f176ef51a964f170d34d84dbcd5e2bcd36b830d8a779a7332b24d9871b4284cd8a8b28c9dabc48d36d31464c536565474ed5e61c6e72136b1186648c543d642bda64c58a3243cabddf3315e6996e5892f15a38a548728c568e2b14dcb418a79579866bc8577070ab2ed1bac96e28d925bc4fea66f2dc2150e51b253626cd3314438fe5191e8dc9c4789b51851b250197cc54a1766718a8f27699a7f0717e4f907379925bc85af030919988990835cc9555a73346d211a67b86296f5599d74c218e2acc7629de4acc935c28cfb5569ccc1f45ba3c68b168af72762b2b0a3e8f1b42863d1c63a367b88f1f55eb70ab7b8a563830d055ec50a38d95eef11e77955326de1367d23c57b169ed39c9553245f93655b14325364f51ed3141516be192959ec9b97ade060c334d1e11ed35b847d055f2b05196547d1e831b11e798d72456e4c4c12d54152aae4f13)
(br 128
(k 9 14 0x91ba50720f032dc51aaad32070b0bb4d8f71ee4388f39907305770facb0c4bd075d8ef9985bb053f819ee1219fa8c83a7f033dc59b4d721df2d4cd3f4855f3b0bf858698d321546b92169b908ef9985dcbc2ec858ba6a26b439081dd773597a1c52a164fd36e98793f25f512dcef10f74c2c4fd513fa1642d6e69ae49090f4fdd24fd4655d4f22d3f2a75197a6e07311079f8af14f85b4c8ba0ebb90869977079985dcbc34eb211699304c23992f1564dd645393655cd50a30450d414bea6995da1c4da4248d43266d315d91a6c60cd6b2951233f93f0a5a9a7f2f1769fc8d3650d4185ba61e2ccc141c4294a598d326b0f60a0e8716e5993560a7e4ee0f3d085a666209aa1e870f60a0f2122e2dc9ba086722cc14fe6a116a52ccc185ba4459322de7e4ed66bf81b5c45d0e2ee5e23cfb5f9d2157177b92b4d55e2bc2bcb74e946b92467e4bcbf2ac5d90b5ba64a3988979bcc91464886f2dcc997a176513a51a63350c32bc57aecab878bb28c6190eab8bd6582274910ee43c3c39afc69830d2b2b3ece68f03ead4bb1cd2a5185b2ecfb3dd594895c3dd222e4914e9b40e6699edae5545f9ef4148a6448ab211e51c650b40834a3e6a28cdeaf598a31865d847cf4f7559467f0ab43a5e74c3c23cda4e90a54d3f9792b2ddef1942d4b27)
(k 8 14 0x2b69f2bc5995f272a2a0885a944853f429161c5215da6e622bcab15e45a6e2693c3c47851b04a59c8af959514e468a9523798ab26c2468b5395e2955648d371387bdc6198a3dc42cfcaf2953b8ca165d859932c3081aaabe85abc599462172b3cd5e5da964efb21e0ab87a1cb760846e6a97a9e9fa7287cc5365454113943d361e53f312568793eb35c85d887a9ca210ba7a7f3943d3627f3925eafa7f2b5bd0428a725d897a6d0b87cc42ccb727e839c8b7958b329e1ed108f5bb054a4d4a0a6a7b10a26a85a153e26a854d92742cb74ccc42748b85845cd5593884eced3f4d96eb313a10a4acd4b753b04344fe5050b5b885cc41fe16d108b5a93b414da95af03)))
(br 86
(br 124
(k 9 14 0x62c1c3bc7b976c58b8a325abb838bb28e3631c9b1a260b1606a50f7638875d8ab2ed6e4bcf762841d772d20f3f3dc51c6c9f851cfe37034dcc420e8baee5a3c4bb0bf62c5e7e22c4590ebb08b62c1e6645c4d96eb126e8ba7e296760a24c8f2c5a7cf44f656ae95d8bafe06d7052b155e1de8b2bd8e136c72dc2ade2c57b8325ae6395e631165798eef0a56395ec51293d956b7999414e4325de57d6e22d7e51c856392c4d95f77a8e36324c72fca535c9b25e35ebeb71266396e22cb76b8b731d4a57d5353d36c581c4c578c931cfe7796e26cd71df3328c9fc6c59982f742894afcf74f4304c9438c96bcd42949f638b164a6c35e52b78183f956a3133889833d14748d114cafc206bf18288c7e868706f489ae1bd3647d0eb15dc2458864a3c3da643fa12935f8995988f236f31413f98e995b8c724d4631c62982ab1826397e254995d851b1cb364c250e146533444510e21da2b311b3ed62c712f5650e564debb0bb4383db1c3dacd3240cb34989344556bf07b8d9762fd56b74885fa4c8f0b724c995f9fc5592a1fd32bb16264956a36b87b8fec113255adc3c9eeb30b36487f2ad82a311e4392f598f623c6f3bd46c712f5b8a3378953f86f5986f47cc50da47d2f639fd0ebb52891304d10a521c995da571102da4e57130c589c6d5f27)
(br 120
(k 8 13 0x579ae95344938d16bcf4bf17e4c58e68c4c46e0e8188b9de9fc1d0f0875d98f039785b1a28198a43d8e8789a948390729483cee0631c50c8f12ad752967030b73bd7635da707a0ac48195e40dae24cb789843d036ba266d083acd5e6ba546b90757a26d14c8c720634d66d758ca4638fa28c63897cc607134d8b30d359c1c1f566116bf98c0dae277032068ba8c878a34a90f63cbc28d2a34c9b63c4d4ac918e818c71deafa291727b036b86392aa51037bace4e45cef09b52b1c7ba829989b83c0e2711)
(k 9 15 0x226ef57477aec9598e4acd131de733058cc5e70f0688bb7798ea518e5d94642d2b57acde72711634caf28a9b598b734c9894a4ca6d8e18f1349e6a50ca19a6b90bf3151713157278bbdc30507a7845a9e439372f3de6223c59982bf0a54c4b61e8f32f3de4e1dea72dc8f20e60d5434535b4aaa64b153189859982bf1a2a7a0f3d2564588b2ec4daf030615c8f75f8a5648d51ef29524938bb798c17bcd56616252aed3f1595296221c9b64d746488758cd494a6a14b5d4d6262c5350b1598b752d76b2f326a304b129ea388726e8711aebdd8e18e59c443690f49d66b1048b1cb3ac830b1e6aa507b3041375d3aace222cd624d54af768830a4e5daccc10bb5884aced8249c85985a2a518230487a4eb358cd4838b159823ac582304b35dca418e45a94b35888760b248fa2641c55b048f857accc185a275d3089ec3cd342a4e47d270af8795d93d0d77117782c6bb3b12258a16d52662aea63dd134f4a1a7ac141ebf1126214a59a1c5faae22192a511e5590eb3588aaa1c5569e7ba9443ac443b25833513b17f37598f72d4c96083692a6891f5f2aaef8385bcec9b3246496ad79fca6070913115eb39385dbbc81ae48ba6a27c9b81cc431e622ad822646892b4cabd6727888598b377aec939eec710349d8e08781a2f433ecb35da541854110981a4e7963822cc73ca1c24e87a1cf2b35dcd442a0631e4e2542ae4e31e06873dc3f8f6a32724292b45e4e819ae86146612150310e51c9d66d1528af17e5da2c0fe9aae4af308b981a7c206b97b9274257e6d02264efb5f852c0d27424af24e84bed7695085abe4e20657afe12b36a903133428a381a942ceba26c294874f966859a93b4d6070918e598a54ac9d9301)))
(br 106
(k 9 13 0x2bc41d5e69cb50f49c99bec90a2ef714a176a53e8599f53a16e55845aad4b2b08b1f53ac98986d14a24d665193e7d5cc0c4c5174861e4851143c13aa56297e29c9da7ca32ad73177b8a50fa96ae42e567277d83e8dab904f9b572b313e5591127d0f5989b2ac58ced6e1a6870d343c9d3b5da9606e91362455e49c4f9fc4ab4c9b5c8f72ec9f95e8104f9fc81adc59b4d7248c445dec1242b357d74fa1de5984cb052a1027d5aabc4cc60c0e76204579769514639a7e2dcf257ace4ea514a27d024a851a0495599032cc484c239a065da7c3f9a6953eae67a0815b967030ef2cce6af1565b9175f95e17eaf59c9d3b010734e8589324fcc50712d574bb4ab064213279abcd317e42cf3909f416290aede72d0e60e657c04f393a756627cb72fc5b97ec118259c0485a524dd434fc2fd6616ebf60a7f3bae9f44851327ee95b8c15f841e76b7276bf8084ecfabf64a760709)
(br 98
(k 9 15 0x2e47d89fa629b81ca47b9f681a648790f45dee24f41305f6554bb26260cd606a5156939ae35e06166579f42ce1e35e073d9492b1172751f0f41c7b8f313b47bdd3b355284db0ca52ecb340c40dae8991335d2a2749b90c1d92f11ee20495878f199826d4a59a56062bc4cb042bca264c1e422ed0313e7d21457a0e2bd6660992950f72ed866ba6479a56879ee5da06a59e88110f438ea799564f9214da2415ef3959de8b92b3bd1740a444f844a0e60a1c609d495bcd5e22e79c9d662cd569505798f0b2acbb7789544e5618e2adee8f8ba965a07da7ae4879177bb0c7b8ef485e214b2b32607132061d2b379859bce16ad8d130d57274ec44819393ce2626e6245c35d39609e713528f746c45e427b8a52be273911b3dd6a3cd11578515e6f752bc42dd362dcc152c0c4c8979eea58b8b7182a518279abe275d3e81eec3599563c479c4c27cf378c1d5e950d75d8f740cb33ea6489a2e13960c4d1199857b44c145e4e1e606a59e88ba06788599571793a943ce0eaf0af9992b938f383879c9c4794a5fc6c13d4179bde2ec30ab2bc5b95e47caf5599e72236c3294af958344f19cbdc55c9ca094778c6de608f45b0cbf2dd93131a60f19dabe0e1173316e3cd5e55c9e2681b5d3af9)
(k 9 15 0x12714a68c3c2be5614ad1798989a29b2bcb916668a961ef7058b0ca58bbec2ecd74c89b262d708f6bb05624f5310a769ac4478b7958d342e1e22daec12822ccab9590b8790b11f3b11f176bb454b031e69589b2e44c96e3da6232566d70d73253aa58193126a7118630d3252acc30cd79aa7430cd74e88ba3c59bccfac98789e89b2dd3b411663eca44e89dbbcfac983bc44fd596b8f3618bb2bca35c8951b5321b4878d7818b723e4e2de5e519eeaca047b9461ee51a76b2d120693a1e1ee8f304a34ecd54a2432d26aa51760e68f93845936b30b3aca561ec326a12f45c3c51c9e2e819310b7539074d93e7d90b5d93011034093b43d013cda2136d13bc799764849d4fced2318213e79b454b59588408b33052aef277031072cde6304b39dc85922ecd10fa255924fc9fcf5af03948c335cc91d2799b464acc58b04809a24042cd3ed19d956166d179a9430676798a51864ed4655b047b1e6b3938d73246bb06069d9ac248985bc0c80b0e6252879c6c588af908d389ce43cd8664bc413e8f6991326d6f03051b4cc38b8609a6753ce275d3e81a65da6cea798bb9dc1c939a661c5c7da7679868bce4e1e658a557709968819ee519a62dc69ace4ea520eaf1333de0211f1793b0c798c326ca54789b8f85898218d6f2b1a65f9d4539a65bb2493bccfb13236688ea9382558258d7d92484b124258c9cd179c253af9))))))
(br 150
(br 106
(k 8 12 0x45c9f8224955eaedfe2fcbb66bec2e5137b923153317f8458a95aa6c2f4f3a2abc8d8b54dae44db342a466a55162e56abb83c847b8bb2632b7f8cd19a89a62f722698bbc569d260a0e3be62ff458bb1722fcab8985f972ab98bde2e0a7aed3e5fae45d97ecd3fc1774f5c99b3505dd154f5c85697258d4f4aaed9b177dc442767dac63287a461769b16ae90da98a46286bb83ae447ce94b8e991879abc8faed8219aaf26674a32222e9a1aee0e959093125c9f112bf1d2989e6ab0ad98aee2e25d2727e8ca6a93aec2c5218c8a32c55a1235da4f49243194abcc91a2e9d93b5d9277d8ad15e9579ba56709)
(br 98
(k 9 17 0x19b197d9197fcd4167197d9fe3443a9772183ca4247137b893c65f6177317f8a90a990abc26c9590aee0ebd0b73a457bcd7a4e495a2ef308d9e75968ab54a2b4b764844da2b714a5f868a9457af62666ab42554a2be262acaf66bce161521873d578af2b4a93a8779a2ad1deaf46ca423ead3cda211b4f977612b5de1e68b226346b2ad8ba9444cd71525db0e4244dde30cd32ee2ec909fb0d1669877a94c35d9213bcb944c1acfa45d3cc309f35916d157af60ef12628990e559a23bd2b2ade215a8b0c35d9922bca7aed1a05993f4f5d9367d22ceb2111613e715dc5c44da622d5e53d175dbbe0e2ec4a93f2b2569aaac26c4faee0e18c1ed5225576759590b256bb779f42567b54b0dfe2472114a53c52c4d1621eab61cd45b8f62dc57a7cc627c59ab50ed12622cc52aad1e18e55c4d5b177b87499a75166ab13e11a3aabc27d1abb83967210ad7b88d2b5771715e6688d295aed10af66845d3eb913ea52be8a29457976b925655b344b8f652b5e9e256af13e60a56bb7f9641ee429b0a7cccf74b9663dccd1ee7b52cd42bc9f2474f5c99ac77d8e9334afab631e9f1318e1672731d1e03db1e9ecd35d3e49ccd44c89a4e1cc8b16d33a7a555f2b066a2ca7a3d4a2958629447b0d6621ccd29e955d859a624c51ac335ccd087878fe1fc8b47a9556156cd116d74fc5c2bd0e49d2a08ba7abcc789bbde711)
(br 90
(k 9 15 0x3fcf31364b8899729720ecd46ca47b9f626c6bc4dfe136cd2a44a8ff2dd36bb83af4779a22ccef0f74a52ed1568d73247d8ab2b4c977a5c2fc6b15aab77c9d823bd1724268a2e276c977a5c77b342e49525271908c977aee0e0e23349a9debb409175042ec859225d622bd2711a589929760a542bc599de9760ab41cc9b35d133bd2e1568d2c447966a5938b10714b94aab66b45e630449c976bb4425d278b92349c4f9e66ba5da2b174c24898b32ecba44d460bad15b844e5ead0972ee12f33a41d2738487325d72c10c379a041aed18991379851a26d160a966a09b699215dc8c41cf33064293c2c4a895608d715622576ff15e1bdaf4174c3c518af28d1e1c53626cc216ea52ac52abca39385596e892fc52a3c519d29b54c4d7a4844dab4518e63bc87acd2e93b0489cbc4d8ef398754ed2e34ca314a619ec51a6d522f53b5dc1c6b835cb34b977213be122a457e569789bcd93011e630e0e3ce1230c57c258208b9de7d51ce6623cc57c1c8b92779c25a2486022bc8fbfc608692352768c255af9)
(br 102
(k 9 12 0xc91a33518e779a2a511268864d84d11c52a2544d586d15284c58ec916231da2a556bcc5c95a5889564857b454b0715a2f4c7345e6345310bd68bcc295de2c4c92958e8b89168ab61625464bbc254ad5dc5c52b4445838a55762e4c3272d157af60ef107fcfd2312a8b9a30794815e2acf62ad2f094aa04465f67f8f348cd184a366a43c22632fb3fc1652ca9b90abca3328bb28cea176f12cb214ac1d7ae915a2b4e93a92b29efb226a1bdd2a14f99bec79cac5c8c327d2b170c37b9177db46b61e6c713e28aad638f317efb549d6622e4ad152e91d28b8e9638c72bda345095a7d5a1f679a573d13ed13d89f74a564603e9d53eb91861e674a349f5793d3a45793f435da545dc5c21ea96184fa555ed1838c70f38b8c71f6a318663a3e329512a0fef31ee79cd5174f8f73ccfb1363fcc58ead18e20cad57857a3cad7b83f89b1fd2747b0c1ad2a2551ec779b454b11)
(k 9 16 0x1e6d711b122f3a4a7b274a89ca8c68bcc77931146d193ab41ae95a4927688a32edde69b054b170a5688af28cc14a857ab53115e519a6a50d352b46722b5522941634938820b5cc30d391d2582950872bdf64c516ad5dc1c28cf368877a4ea5568ad23c2448b26d5a2bde723899132e48d9e7310f32b6628b16628cf3282ad52c5c51a7e93877a96623ce26d185868ce444cfaad0fa568c35c9d4147313e8af6884db4caf099add471f4eaa35c91309b69ae494a8248da2af56d1444c8b9dea3464fa2bc41b4c3787d4f9e641a8da234c4193ea35c8699772f0ef34e2ea31a71356a94518b3097a9e6f51c4da65d83bec25d0dead0fa45d3c50ec2d157a560ef10a39c89d28d8214707146c13e44f9365195a49c4d95251c4c548e74f3e8d73fc5492b54e7313458c12a5277d890a26f330587653a8a1ab49392389bcc59889a9f23579464ec5195f13788ff30d770715e3e522c14a845abcbb42c28c3ed47272e87ba4ed19c8c71fe732ec97c9d83191392ec2ee5f27568951165dcbd830f1e63dcc75b90751863bcca314663adcba15e7b98eb716768a8e72256af2164da2c458fac75692760c4d4a2cc1a33989a943dd2f8788f89ab428cf757986485ae15f2389863a4f1352bcc484a324e30e73133485d8ff51d9c5dcbc9c8c393c4d4ac19ac04919fe1f6a94497294913ac86b85dc1dfe2a586202d7246608bb83bfc54c4cfa26d0722687c048cbec99a1e5dbfe6244d075cd94ea24660bfc0ad4da2ca30f23eabde230c26e4341548418e2a4a429b5dc1e8a226f71278cbec21eaf2ed82ff1fe9392389c041a2af789191454dd247f8af30c9ba2c8577074a8fb0c360bfc1a55e136c7918ab28caf60c066ae9)))))
(br 154
(br 102
(br 136
(k 9 12 0x1ef130fb628d73ecf3689d32b068bfe1e51c53d0def19095bccfb1d29588f6bbfe669393349c55c5def5b1330af79c6cf7ad8c32bc57a7c2bcab47bde3240c7f0f74f98f615691722c55a2e459868f116438f7559ec8da664ad17788c324f2bb4bcd8a2ec79abcc30f361c5c0fefb29e8b29ea75dc0c8da1253a2e9f1ee57846bcd86a97489f0ea9d4243aabc3dbdc848ad579ee5115e22caf558af46df61edef4118e20d5e1d6361edfe23c41955ef1910f559f60f70f27dee2561feb6c379a35a2a50a2d7e3655d27152478792353f1b0e21a24faad730f798bb2af1b1d2568bf5cbec27d7226e41a7d5b0908d6292f2fc45e6e9f53d5a8b1d21e46d2144294f3da35721e4830a53c94f649b55aa7818b11f6a90bf54ba411ac7548a723d62d1152c50c73887d94e6d22ca22acbf14ac71369f3c88b27cc708b388daa764ab5ef31)
(k 9 14 0x15f3f04a9164baae7e2f48d578f38bbecff0892888b2256a17e830a728a7d1b0327e58d3f0832ee7e1a2a557ccc3a8af5292b112bb5ec6df6028aa49f988c729da28d0af289420eac32bda2a50e214e57a95a2bd7b84dca75fa345f82266e8b4f84fa154ebd06ba3429d1a9f5f97626c8322442912a7504715ecfc14e9f0bb53cfe6250a9607190a0a2f318d85c96a2e54e8d1174f96a27cbb53af42f6333f14e5da95d21a31913e4c5471b1a24fcab98bcc8184f96a972328b9f8bd27e9f5f868c655ee98593108f6193153a14345562167a2ae62f387bc4988ef1566d224504a13f9a277a962e27c7b95ed1918a513f3114a27cc998a3c5288d449193441628d6bcc51e5d1121768d262c93d9c41728ccfc27cbfabcc6062fcadaaabb77a1429c77a7d6248d3127a989ed9214f0316268942ef52ab63634450c8c2e51a52cc4509315c85aa95a25d09f3bd4212e815c88d2e43f8f6c368a142e4a23456a12f6d1ed4213f68db41a2c39fcf53146992710ab6881d44b9c662c7648a13454aad7985da0427d62ad1e6819f6b913b4fa071915a3dd3f316a87b1569713e918854bae449d174b91b45c7995661c867e2fcbb91a84345562428ccfd3148d0640d191124bc5c98c6d234f82e66303345ae08925da2b513e63ae490abde68d176568bb4a84592e44c5c9fa631b1e7234fb5414ebb8191b2ecaf4f8c324ebb4088daed1722e9f5089f3cc46491a4e8dd54ea1bc8f22e7f79b0c8da32af68a95d309))
(br 94
(k 9 16 0x3cc26c9f98c2c5c8b949c2a67eaf85bec6b8d76084fae42ee5ea7a6c4f8855389b27d6ad798c0c16a53c0cbb28e62918a329d82ff15e1e6af7b82a4bb9f852d6c9fa9e37310bb2a586578d152d15f627ca91f64fd4ebb2bca313e539396184d916a568bddfe4fc98a945193f4d8a0944813054a6f27e9ba2630495cc4a57f8a92629f28260a95ae8b1fe50531176c15291b2a6aba2c52b042d9163dcfdaea781c648c85ccc63653c8da9c59ae453a95d246c09f5ccc642f327e3454a5c879204a557ba616030cf243a9d0b3105c9367114e2ac9b5ca1662f387bc48992149d6644cf608f8988f8b86f22cd18ca948b8af93ace720a58ba8cf711f130f79193f3dcb98bd0c28d7214e4d91621d77318792748d3189cbd5a4fc35e2e91ccc5994623ca5254a31669d9ea5f271868cbdc9f8519ae4dcfe6321093a72a57bc4de644c28635d664659abc464fb9f8999f66991bfc4d8ff26d1a22687878a393cc45594e29cfe2ac9b6988ccfc4a90ab35184a91b232cd5eb96a82a89799df65a917311034fc9fa2c9fabe422bcb593c2c5595218f232cc638fe51cfd7214e4fa7e59c0c2d48d9fa2dae28c819fc618a7818fe519548b0fe459473f07f61bdd4b1714629e0626d8e14b3340d162ac9b48c6194e4cd275aa95ee4cd2757c4dd21a24591eab11ea308f7ba1e4be06a71461a269558ab22c1a65e51aed4eff06f22c43d6a955990311999a0610f6b87a2c10e97995124aaed4ed70bb468f75387349cbb21f594a8691cc2ce5655c9d3ac3032d64329a5121ccbb16b275652a15a4a954619a51aaf14621d767785d957273f83fc9e261ec30a2cab12abb878c72bca38593d35d0f40cf708323cb3398ca958301)
(br 106
(k 9 14 0xff40c8184fafcbb7f9035cc8404a98aa560c4cb9818c11922268b45d8aa50ab8b8c945cc5ee2b452cf4274ad5f9768b18243e564ad76a77f85d97f1b18aff14a5192e2ce064c636b97dc445f85fa2c43d16a760881c4d361462754ec10c148e667ba4ebf12a4faedfe25d2321e93acc3bc8b46b055e3dc93acc4cd2777845a855621eef53b049789540c4ac3d279e9271670f12a599163cc5d5abb5284091774a5c9b2429f0f29508599a2e2156a0ab87a9c2ae1eb527e34c5c25d022ac4ba852a4fccc8b869a549f99a1e45e06832ecf413e975589f5d85dc5cde49d037d843c3cd31d297242bb53913484ab57c4c4e942e2f6d5aa3477887a47330e9559465d9a71711793a06fb4a91740d0f4fab5730105595ec1809d221eb32030315e3fa7d724650125426d6d80ad42fe3212abb2fe02c92022bce220303448a52bd2ac114e40457b052a13f80aacbb2fe062fc4bc8439a064bba53eb94682cd8240d7f1904aa9cb3608598b33592345d5d7f014e8bf2ec8097625d0e8b1a624ee95d97f0308925d72529038d931405173ce469f1f69892310f277481e48974c9c7497f2380acd5b09)
(k 9 15 0xfb5ca0440d564f90327d728d1311fe4c6073d52881cc4af0c1345ee81a951b1914a35c5cb0d0a24e216630f798b9294172ab2bd1b0b74bc48d93340c2bcab508ab68ce42945693aab9cb043253a21cb53455b1b15e558ab116c3256a0916af7b85aabcc38dbce26f90609a34521e938c37bcc5565155e3ecc35c8b929481a66296367b95efb087b5d56204c15287157a2c22cf75587bc5d4a57b0c43d56d1b6898972a92547f8ab6b8a92cd861e2c35ca1415657966952a4d20f761aa6621e2c35c9b421eab9889f25cc35ca343fe1e8c8af1cc99a1e970f38d87b99aed034691722f030c3479e70f0d78b8bb79c6c1d8c12328f6bcccdaa59e82cd727fbec2acf352a2ca284f90679bdc31de71352b447f9ee3e50e3ecf10cef7256f9558f78b847a94b327a899ee504f157be5e6c34e9394cc68bfc30493a06f96b8fb4cdfe45c42b46266922e21e1e938d726e3608d68a6def310f712768bfd0e3dd362355f451f625e2e15efb12ed122c61a2898a268b3ec7ba831736a955b11))))
(br 158
(br 106
(k 9 14 0x10f0a919abd7dcfc9399b1714a2959a7fc0c26293ae5e6818bd2bc27e365053613f2350576b913e8795e51d235db360e1772313e5dc1dff2119a22c731ec1724ad7d2e630bb31c3dfe09b2ed7266c1c69976ff908fb18a29ca32a59260855b1469b254a13e56afd9a27ca31acab5cbde2e3fd1b43dde254b90fab302369ebb3ea2629e952669f66c1e07111fe89850657135e89722caf039abe7719778c12ec9b8a313e46aecd343ae42acbf459a7138b81f5a60d655a1d721568d52c5dee15e8b2ac5ca262f5ff2b0592f6622f5febb878af0815d8d389c5c34e272317277966988b92be473b0d31327b2de4626cbb83bfe42183192321215dd3d3b3e96a2ac69d3c599021fd4b3b8bae45b8bf34cb760a0f13819234ac6084aaec40add4b031332657e4ed5e55bbc3d8b7176af918af60af4102bb2ad720a09fd2abb52c5c43d6a14395c3e827d84b946811de21c8f2a93aa58bace4f01)
(br 98
(br 136
(k 9 14 0x43c579ae8dbec4f85994ac33361ef3057a0c9f3193230de611a8b15e61beea6f714a0e75f4b89713255a961e46df61ae9f2bc35d3e57ccde64ccc378cac30c5293ed77d89f46c2ad726199b0f043a7d7246d2abb7984f93155b3455ae45f8c1294ad3cd5713152558834c94a29e8b262ab8784ba947d88545aa592295e6c37bc5c09564bdd865c855ae4af3ed82226f729efb918d31866b9664f8952048d57a2c459864ca6c0a246a7cd757bec175524c88d3885d3243ed5e8d4a861bc44fa3572bb83c84172bb3fe424c61e17657bce36ef1454592b618959f69d1f47da344ca8abb0ff4cb4e4226caf2463ccc98fb0c3d93655bfc3d9363ccad5585595f3917ec93ccad45c4dee35ca50569e68b6ba7c4b88b54b0cb71135284bc7c8f6183691a8b34dae1ae977faac4391f3fd0614ad70ceff4aaec2ae8218c7da1cab28abb469e6af99be42dcab29626295ae59853cfabb1365bc4c4fb34998b727c9990b5e0e2dcbf2ac9b0fa6892b11abb4cbfc4f933319214ca2ed77c88baa468a2ead2dc8ba7c1b45d5490aab1a245a2ea50ab9989f2ecd78b8b714a66936ab68a341fe8577a666303)
(k 8 13 0x3ecff41c40d7240d07469073fd33292067f90f2829f2ee0ebd02ada28d9490f45d4a45c7b9fed10ff4fcdc15ed17f8a581a0d7b190e92dc4f9762e45dba683071a2618e93cd07b8c657a283076492f15e1528561c6c30d66f3040b35565784daf49359ba45a8d708d2b536ab2ccb768c0c9085993f3bd76136bd579f414556abd7a8ba792116f035a88d2cc324e2a92f5870794bc43fd6e1565dab445976f31eec31765698279b5e2e15e6bc842b6072f052aacaf568ab6083593655abcf74cd035bce42be4e7bbce26176ef1a71307d22e9e61a07290a3b5d1621d4130c42af44fa65362bcd77d891d15315dc860ef9))
(k 9 14 0x83ca4988ff919550a9539234dad60ebd091aa468a15455e8428d2d110f7f9ee81d054b19057ca5a25e879a37234648d88cc6c2d5362154ee95e8992b453a144d956b568853c6ddf29878568b574a3729068ca53246ca388ca36a737ba57b31818c9232bd05d95e9b5e84c992ad778a18c94daf56a0bb4daf5872983bc474877ad5321de4fc6cf3588ef6488dbccc90af2ade68dca67e0ef79ca4798ad77b24f64a4c93a49390f4fe522533f9085dc9d2977864a54a094356e526491ab58bbcd2e11b77a436505da060650e422e4ad1029577ca44a52a8b89516a4aaeddec98389f2b48daec2ed414a8b156bbc565e6d114234468ab4e9ac8ef0bb77ab4e9a0c5d4b0916246a4281883c0d52484324fe8c8f73a4b946c5c8c853ae51a2e44c8b94693ebb83c0c1aea74696225ca761b450a4cc3de67174ac46df645dee2bde7231861f68d5784db2453df627e868d5d84251abb8b817cf24f8351ed1abb81c1d2a15e74aa50f236fb236f31d21e6c32ed2a56c5c5689b2b48ca55770308320669549361e6c3468ff40cc311eaf8cb454b11)))
(br 102
(k 9 14 0xfb1325e9aaff2166acc485c8c2bcbb4c8852546515248d36b51234d9457a13685abc28891a6d6abb6ac1c345e648dd211797cc4e9818ad18e4abcc5eba6160a1254d1469de4515e5da1d0b83898bcc4c9235eba474c0c14e8b9f8629df2f4a494cfd76216bd1d32957c1e42f110a1ee7b0a77dc8c5e851548691d5a2a51563fda20a742b457b297494112157977070515ebec5dc0dab191f62ec9f7487d89f7498aaf1d262aee0e1e6a50955dc1c459767d88f27c957bc642a5e631462a7def318b88c9d262a623149552bdc48dd21eead2e45c98b1798bcc255371e6b9918ad136b9988c52554afb638e913f1917e4f856b1c9f2fc8a29c9f2acad15a5c9ec3ed36a52c91725e5fbec4f97e8b46d533112f12b4f27d7707818a514e45d3e2bc4698a9f9184c58ead3d8a1abd2e20c62a7c32ab54af70ab5683fab54b030752958e15e7518e41a96721ec970af62a955afb2668195f0709799a4e12a972a44bac447dee8da4ea56192309f2c4b92a4ea2a49f2e51b311134dd1aa563bcda311)
(k 9 13 0x5fd06069d0af839f67f8ff81af440c5ba46ff41d3a42d0317691bfc8da062a55e3fcaf5dc1d7b210b3818ef3a4819f6b9ae853bbc2e5333e91625f077dc0c5f9768c92a2aca56287ba7c7daed73174682ce0695103485173e8ab45b14e94e8989314592af73bc27d333ec8b45d4a598e944e0f0356c4459a2649c93bbe222949d13340d1b4907dc9d3a958c8bf20e60c4c27c95378a327cad2662c92a8d88ae47788d2b6922ec9d2c8ad4aa962e42c57acc2eca73f9de265fe57b048b85d90b57a558250d2f15e5dc1c4a916c1bea347f95e838bf12a45bfd8259a76430120229c91afd3a29cbb2bcbf3e84bae49d13b264f391a0e7d4f897057c2cd360d752a17f011765f9f42ed4a4bab43e8bf8095d25cbb1764ba35721a69756a7c2b4b92ed2e2329d23582234d32ed4a958b898869c5e035d08522c979f95e9d22e8f84daecd391ab566242971192de66a515a4ec9b2b56e23494ab5770724294ace0709)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [115] [] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
