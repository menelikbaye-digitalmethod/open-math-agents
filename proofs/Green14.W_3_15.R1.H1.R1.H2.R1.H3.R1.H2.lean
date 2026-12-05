import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H2`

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

def rootR115 : Nat := 0x2000000000000000000000000081800000000000000000000000000
def rootB115 : Nat := 0x7e000020000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val ∈ ([89] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

/- The tree is partitioned into blocks of at most 64 terminal colourings.
The kernel checks each bit-parallel contradiction in a separate auxiliary lemma. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 134
(br 81
(br 117
(br 136
(br 159
(br 90
(k 6 10 0x234a72e4318ef5b1529a91f69d8c2dc9e5799e18c7b1ad3e19e8b12a4c9dc9b9481aeb64f4683db3d4e7109e329a61948393cd33889b34e4a4d4d3808d357d4e87)
(k 6 9 0x85548a7588aaa3e755cbb453a4a494499d572ad08d33cab13246aa57658d215ca545c85b99519428b929e6a26b2d4a82dce3694b64a4948329c710e2992c4adae60acd))
(br 163
(br 144
(k 2 3 0x92b3495)
(br 56
(k 5 8 0x3cc9d1b2075f0ef1f26a938752b48fad5729f2bc33505589392373549d6acf)
(k 6 10 0xf2b52fc688815acd41d572669fc12ab54c9629b0a76696ab715b8d8b54d63f632729684c92acd26c8da88adc6d135b88299f1b9a92d16e5f96b1315b251513356a951054fae64e45)))
(k 6 10 0x11f15b5ac9c1a6b53464f5316a8d8b51a689d5457e5a264b5a89a634427da6b538d6e4e11356d5418c77adad63f3914e69a5a09567d5e3691a3f3d)))
(br 131
(br 118
(k 6 8 0x13d13f5d96a414b55cce48e93f8bcc45b88ea32bb22abf47d1b3b0995f8715a97205c96a4f9f9c56f29)
(k 6 10 0x812d4acb448ac5c2fe0611558b4525668b9234994a8469a6812dd6b291a22764a20440adc2969dd45022653b5b9c56b1d1720e29927e9da756e162cd2e5f60febb2e62e2048ea529da4a38add6b05))
(br 141
(br 130
(k 6 8 0x4fc7887348afc67ac4a8a4e116a727ed39c8b724e9ab3de2b52724d4b72c69216e274b59aa7de2b91620ee44cd49b5a8551029b5f89f13b4fd3735afd6ecd)
(br 118
(k 5 8 0x329120d2959ebc59eb52dc5895e1d5352c49dc7de2b9)
(k 6 10 0x272aaa151511e4d9a2b51f69dd94668bf2bd09095679521a359334e2f15a8af11268bc484afd1a2e4d113668ad478b3563350bf17ecd2b427eae1c513a38cf9bad5e31d)))
(br 146
(br 91
(k 4 7 0x5a93a4c9f49f9dc9b1724dd6a49d2344d3abf)
(br 105
(k 3 3 0x1050ea49e0ab5)
(br 147
(k 5 8 0x105679a28116a8289d76ae4204992b59ebb12a4e8ad2549d5593e1549d408813b532bf)
(k 6 9 0xcd2545fa7476ab481a3e2d440b3e469b082a049f97e91668228ab9bafd2a2fd3a19e651455a13e691367526e438d138a056b35))))
(br 90
(k 6 12 0x94a34b141427cd2588ad224710e6358aa8eb451b3524eb713f81894abccf898524e25c94e89cd4d38b8cf0f73f34e4e154d38fa042a4815397227c8f33ce293a3eed)
(k 6 7 0x6796e7d17658972ed053aedf2455da14ebb2e66aad1f23e50a23e8bbe62a226d145c9fbee6a11713162fb45e0acd))))))
(br 141
(br 103
(br 118
(k 6 9 0x2541d5363e92aa90d12548b4e853a34a89168526a7525552c31122555a54b2453951388714f838a9d16544105e3354a841eda710d29526a9ea9d5224298cfc56ce434932408a945cf5deb5)
(br 100
(k 6 9 0x13b464928b54952b2708911aad5a919224ad53cd4668a926d2a1947125466a24448654ac9c22d4e4aaa56af114e8493a6695afd)
(br 88
(k 6 10 0x8c952494a7918b534453c8eb22d6222d4a72b66b030655a94e33536152b5444faf109b669112928ca4e813ec14668b5ac9258b85aa4b5991898a729ead6220ca4129c9d2b4214b54787143b366aef)
(br 136
(k 5 7 0x22c4cb342fd326199a9514e68ab493a6a2a5274d5e20e351828a713d34d5ddeb5)
(br 130
(k 5 6 0x17e255869d24e19a713466a5641c59b3512578c9d02b5)
(k 6 10 0x2d4ad849c429dfa5a95a3f4af31344619595abc42fd3a3c59a1c4acd8419b49b0bbcac87166bc56a811323bc5fbc49ab453a3455a51c68d5c544a79188d1a2719abc41d66a91bbd6b1d))))))
(br 131
(br 130
(k 5 10 0x18646d646997412a38ad446afea28c9a6810b99cbb4484713463aac838cfe76b7)
(br 142
(k 5 6 0x2653b1d430ce25ca144c9724e5314ece2b522e9d9513453325)
(k 6 8 0x16e9f4ec288ad8a871494ca2a4b734d0a46d643aa4a2a62e2d47ec96764ab24266729289f4c6462ecb92349eaa62e47caf23c4aa3676ed)))
(br 138
(br 100
(k 6 8 0x13b45c564e2b52546692a911194793656ac4564ae45e933115a26ab543935525313a8acad67615956d262ef1)
(k 6 9 0xcd272388cdb09a278ad45f845afd5a2fd610af313c56a8d13d26cadac84dad4d13366a26a8bbbc86b12625b9174fcef5d83c4c645d1d3f619a2ed))
(br 68
(br 173
(br 130
(k 5 10 0x889e26883c66a699de3e444813f88d2051eb51e266ae43b9164f8f1475a2b7)
(br 118
(k 4 6 0x13116a64cf48b0a93c66a751e2b7)
(k 6 12 0x334778cd78ad43c6a22ecf13aa34558ea1f5324d62e334989e2b577c745c8bb5688bae4c34a8a94d418c772a63a5c8fa8bbc4458ea5bbbd6b110cd9a9fa1d49945de2c9)))
(br 145
(k 5 9 0x133093449f13635afc4f91757bc44a94e2aa755cbb4a4a6e5667e2a299a3bec6696eef)
(br 159
(k 6 9 0x9d334b515e8d0ea4c9df1d0b9569172652a3eca9ac247eb2ef5ac445a9fa45df6c91723bd1a214a93ed4eed12a334e22dc5b98671206a23eced23ac39085a99b51485a249e2305)
(k 6 9 0x55d6aef15a12abf206789deb546cd42fcb5266a63beaf1115a5a89f2fd2ac90ea4a90a1167f23c4cbbd6aed))))
(br 61
(br 159
(br 130
(k 5 8 0x1593b936b50b73e94e2bce2cd232b912abf1724756a1c532d1)
(k 6 10 0x5797eab17e57a345a95a689df1d10e3ed571113a5696a0ee68a7495232752d572ed14e5f888a1c988e275568bf4ab24778fd3be227699299))
(k 6 10 0x12aad0ad93ad455e6ab913eaf2fc3a9332f296ef22227cbf9a8bf4c899324f13b4444c93b55a9f2fc3b572efab85c95a4a93cbf3be5f31))
(k 6 9 0x6b5ccfb1f67f027beced438b74ccbc5b96a274b55c835bc4fb56a7c3f8d64448d324997dafc5c853ac59a2656eef))))))
(br 129
(br 103
(k 6 11 0x12516b1113f5acd4495199aa2c255322d4f2848ad2d44c8b540963250ef5a8714ac467ebb24a6885f9251c5a283a056a246b52163a1029cad66a4942a54ead0899ca0eb56495113b391354ec95633b)
(br 131
(k 6 8 0x1d492a66971d1095d8712e4957dca44f97f232328a8b7928b53463a13ad123c5b8d13ecff3f16ebf9484f9255f9ac929297d9fd933b)
(br 75
(k 5 7 0x192ad26a9483aaecfb88ad4255721059fc457679058ab458ad66b09)
(br 68
(k 6 8 0x3349d2d45f9868d08b8a88b9a9fac916b1d1d3050ea4585a8ea79918b92d464a2c9b20a4caec91bee7f11)
(br 61
(br 159
(k 6 11 0x4eb0c4152938a62808713ee2268ad44963a1d4b594843bee224445bb460ab915a234815a932bb09d5b8772229b5a884ca5314455ac9)
(k 5 7 0x14b0f284c9c4f9fe64cec15b4b1a33b9484d55b3b64c54779d23be2323))
(k 6 8 0x192ad0ad2d65226aad64a2d090ad648ad2d66a2d443ab4d194cfc2d65219b099a8fb0bfa88b59fa6e2216e3fcec779acfb1de274b53fa6e4b23))))))
(br 125
(br 147
(br 146
(k 4 5 0x1da2fcad649ec5f8bb26258b255af9)
(br 126
(k 4 5 0x4542fcea66cd438a0244848abe2ac9)
(k 6 10 0xea2bdda829324fc951dd92890f2848cd2d532970bf2be0af916a5f972388bf4a8c62d464afcee779ec7689f2be0a32464a466a19b354152e19b3f192771929f3bcf6274cd0af66c15f339)))
(br 159
(br 126
(k 4 6 0x9d2fcb917261cd45c99b1122e8087533622c9)
(br 131
(k 6 10 0x7fc8458986094a557e571fd929b2223b62a4464210e21cc93fad652a92527695f82c641fe635d89561929848619615fca4b110998b262a8d)
(br 136
(k 4 6 0x5cab49aa549aad43f9268ca6acd0bb29e4721)
(k 6 10 0x1054d49dc846184595f353b56a2c4f9668b52b593150c338a02415356885c8e2973e56216b29848ed4145899229d5277d942d52f2990cbc26cad136bf7c8c94d4ef13584c8cf725))))
(br 165
(k 6 11 0xf91922a49f3be5a15ac9458cd22ec957c5477a2a3bdf3251099892e3bd097ccbc8a91a17f1525e5245592fd16264a4a4865e1272d3f62f07)
(k 5 9 0x973e65b2f0334c957c562e2472d88845d93157e84a6121febb2a65b234ee0f63))))
(br 137
(br 165
(k 6 10 0x970b13248ebfcef5acc41928b7f9df1518668be49a8ef4b92d3fcef918ed3be2ae91de47caf2fcef3d8ed0ad58bbe2a0ee9d2544eb4493ab45bafdf325)
(br 147
(k 6 10 0xb11868d24c334b53b882a22b54488d4e5a37915a4e5a2710b77c8c32dd129d0f99e8ee77909274efad9ec33e0a415f245482b3c5693af99282beb68925c9abe477b3e22ab)
(br 105
(k 6 8 0xf92f71597a2cab1053c65e4be1219243cbe2a2523e48b82cbe735b1f21627f96a4215ac92d62b3b)
(k 6 10 0x3e4d158cec5f9a27b1a28d1233e45ac55022468acecab19a4156a7b68adc4b556a925a16aff426627c85bbe4ed0b284b262a8b0ed3d88b1f24c9ed9aef))))
(br 145
(br 93
(br 74
(k 5 8 0x8ba04751da3c4ed49d3540b3c4260e49e228d1591e21c65acd426a217f113a64e99)
(k 6 9 0x53b348b87176a4a53ab445d25424438fa42bb4425d2b5589dc21cfa5c899495173c432c259a1730749492cd444603272a284a7eb75aa04172751553f76896d6c3a9624ca6d6aa9))
(br 105
(br 77
(k 5 7 0x952744e884a4a77569254ab2425b1f4fcff3b8b121ddeb5)
(k 6 9 0x5a972750b141c58c962e2043bdd2929dc61a54ea6b0b52b4958a8537885c9ec5374cec2b496a12789deb922a1dc9f84ad4f609e7795e7515e77ca4d75b))
(k 5 7 0x33c7ca6c4c8992a494bb49493295749352dc9fa6e4b4b)))
(br 105
(br 157
(k 5 9 0x3241fa7f64c54f91394f8b52dcc91d305192fd9f8928ad7eb262b1f0c9458b77689cc556aff)
(k 6 9 0x35ad4949fa15c30e52829ae5eff18664912193294bcf64a5059fa2b1f1da6481addab50d6b109535b262a325f31725e4bd927c8758e925344b916eb58284ab262f07))
(k 0 0 0x0))))))))
(br 105
(br 91
(br 130
(br 78
(br 92
(k 2 2 0xfa77)
(br 62
(k 6 9 0x3a539489147513fac8839c483c96922be9f9ca7a511263ad3e41cf93bac438881cf5d224c6b29e7281)
(k 5 8 0xb5104ac88b2d4c38e9c4ada167698645a44489f227f1b1232b75a9ca8a029083b9ec3ba2d2289)))
(k 6 8 0x29cd112224e9c9f5d60fa68a4c7c9d6a746ac48597624489558f93ac68a72894faf447836883594487d24e95a16eb4f835916d12428921e8d88195bad4eb5))
(br 90
(br 88
(k 2 2 0x9d0fa9f)
(br 116
(k 4 6 0xa741da28d08d9fc44ed)
(k 6 11 0x9f2742757a42dda88a24879daa71117fa5e2b6859d642d568f22c8313080a3d56404eb539014e9ac889a2051406628a90b75a3d5613c3b9cc3dc0d3a13f8ea2222e53035389ec453e79)))
(br 94
(k 6 8 0x1212432f3450909d3592f245da1ada35504fcf6124c5da27da2851161e5a211668a3d5622ced548794fc5405142cc55a4f92b4bc7595a3e5571348883ae53b25)
(br 78
(k 6 8 0x2a4771daab139978ed9d8ed55a1458883c75164bcb1475296192f3a4eb769d441e060eef18e92341d921e2eb769292adf24a5230ef073e56325)
(br 86
(br 88
(k 4 6 0x9107d368fe18d0a9315f4ed0a9f)
(br 118
(k 5 7 0x11b4ec488f13c91342cc44f43c6631342a24494f242e26eb089a2e62788e94bda315)
(k 6 8 0xe9689d410a8d38893234839d5a21d2979d5e31d085538afa149f9d5a292c4425e8b4966229d25888a722de2c9)))
(k 5 9 0x14ec91e24952213d89a14116891f65e74c555249515234222ebaf8a79da1562ed))))))
(br 86
(br 88
(br 131
(k 5 7 0x2128ba548ba4c97a522e5a297091a5e94a5612252772f64a9b)
(k 6 10 0x12545cd129c1364f9270336cc43b5174a8912554e46d3e24a514dc8c13e4ed371b3f8950fe9b24d771513eeb27611b150a6854d43a95685ba511b59353a468c46ae4a53b0debd1d65e97))
(br 94
(br 104
(k 3 6 0x27e4a9e9e52f12f13)
(br 72
(k 5 8 0xc50c53c8ff3b4d72f1d64b92555c4c494fd0f2edaca2e7584baae5a95)
(k 6 9 0x1134bc4aa2a45dfb591db51083c54c513f253c838a6c5ca5e5e1da8f22c97898ab0de851fa9712f0b12e6b061a4a0e7f11617d0730aed2b31)))
(br 100
(br 120
(k 5 7 0x27c256468e98c979d425e978f925254ff3b09522a8d538954f92717)
(k 6 9 0x1034d8959f9ec891094aa5c44d1227cf213e3d9fc934a83da6c4aa7c6292a973889725e8b0c54b93e7928cc44588bc6e7a25e2711))
(br 70
(br 98
(k 5 9 0x10348d1b2fb448b1078e9e453976459a32f14e1c4914bd114589ca5da313)
(k 6 10 0x1e288a14849112a54e68cd49525241ea223a76c6d2f41e62474ff3ad07689031ad2f2065595f130ab40e7e83ba622b50ed41d113c87b25ca906f13ce28b9787112fa4a0f313c52abb))
(k 6 8 0xd10f1979d31d18a979d3111e27492aed2223a5da62a7c689131e2e98e8e914e4b8976296b13888911fe77a5c8d91b78a543891b988eb88ad5daab)))))
(br 116
(br 90
(br 118
(k 4 6 0x13e224a63dc8429e7f111099189526e2ab1)
(br 88
(k 5 9 0x44481d641f438a6c951368dac89b0da959ac5446c534f829bbd372312a246889c53707)
(k 6 12 0x23446c1c1235c89b2acaf1ec8f44c04d146cd4478de14c959c47b20268cd67e83c143be36938a726c9ea7e4683834a6cab0d21d4fa9f11b13703aca367f11)))
(k 6 10 0x415da2564dcbc36c6c21e7f074aac44ec8aa0a7d0fa7688791857c9e2a4252e27ec34260e9558aec5794e162956184aaacf629e4625295a543b93a4ad2b054b85793b0512d82a560eb9))
(br 71
(br 94
(k 6 11 0x244792149f26c89a4ef924e26e62809a315212768ed3460a24a5abbced98852d59409a3354ed2f8ac6c14c6f92897c6e1246d2f61bf4273058d94b4f6564e435d2e5f07)
(br 90
(k 6 10 0xd122a75a0475c7421d3b98b244bec21c6a2276713245198bb46890254427d0f9ca05d7051353a993250818e88182993072265663626a82aae4e13ec90ab26cd64bea646e7a8d98a0e20b1b49dd711)
(br 92
(k 5 9 0x3ad4e688a730dfa8d20f2901d5a29d83c74236a730d8b1114e4b9d62760f05)
(k 6 10 0x8da744a88aa349d13a4bdda7557b2468882b455e2228db0c46e22d112725559053244adf264bf481c440db3546a226493b3262a75c6d4ec5))))
(br 66
(br 131
(k 6 9 0x2548761aa488a0ab910544536b50875d92e1ac9524a4c4e2874daf415945cfe43a557627e97a1d174152612b2b4243ae622b2bd9cb452eb1)
(br 141
(br 79
(k 6 9 0x8e9db3d21c5453176a5455dd62547d2093d36ac41c5113691175c1438884bad2a254a89519ebb50523f5920a3abd22e5a9115392ac5)
(br 85
(k 5 7 0x18676d6c43a9c2b33f3acef1f15b4395356cef0f0ee2c54e23aed54a2eef)
(k 6 9 0x2b6a910e54aec234829de875a895262408e277a1d7a9b0d15a8eb1b52b20ad15c835c5c8762840a224fdda874158627a779e31712a8741562a7)))
(k 6 9 0x4e45d9d73f76ac475ae4978ab8990ec509b0a7959363da7e061054fce41ed3f3f75ad429c495175593b53be58a12b53a35115c83dcd4988f992a2e26c959ad2c4ee1e8fa2f594bd7afd)))
(br 61
(br 136
(k 5 8 0x2e42ad8668b148fa7e1dc56e7e9e9f53e11a43cfc7723e4fcf29f40d36b5)
(k 6 9 0xbd41586b913a3458a123254244893ad15eabc4e84aca50525e91af43b92ac94dad44a8ab3e58a64830d1b355c88d84ac96775911f5589ac6d1f42d3f4b4bd7afd))
(br 131
(br 87
(k 6 8 0x16a951225ab2412b1720e1645d768d2724884b4a9060962735337c9536bd109346524bc953a8a5b14a8a562e0dec53460a93)
(br 88
(k 6 8 0x12c874aaec4153a0bebb4aa4c2d67e424c31feb53b89d1e4de2b291af5090ffa9a4688ad4fe9b1232972f1365db0d2a97)
(k 6 9 0x41526b908b26c8aa1d7a30c9724c5d91687628f930c49936c94aaa45d8752347f03ae52955ea0a6f123949928293f88a1d36b5)))
(k 5 6 0xf92e44be224bdf2c50976295ec913e26c9f43959224f94aa5ebd))))))))
(br 97
(br 141
(br 69
(br 103
(k 5 8 0x26ab526a4a89512ae9388bf4dc9512a9b07d2549f5b4291147532a9)
(k 6 9 0xbf3f1325eafc22aa997838aa49d16a21c995497e7f5b21e13c5497e7e5713226c78a656a2245bc55527f0be87897a7eb71c53648417d0a8725444a0e715484dc3c7f1056297d32bb))
(br 63
(br 77
(k 5 9 0x10509954afc5e8651d4b574a0a20a6d33d627109d2a4bd9f962a70da6790a3d86495d3295)
(br 76
(k 6 8 0x18a4acc52333c4a8635a931222cf48d6218c8953bec2567a4c4cf958730815a98d12bb0955a97e7b)
(k 6 10 0x82c5cbf3a412d9e8f1624a8c52550e1a24acfe0a1457a314bd06d32912958ba9c12abb27a263175fa1d0a2448d16276a55d25baa42fc3ecf19e912a74286897a58b3d1e5b92b10e82cfcf69d)))
(br 93
(br 77
(k 5 7 0xb71624ab3c679dc54e1e2f5119f86120a6d4c90f26a88a0b3f42a1c0dab15b9d26f)
(k 6 9 0x3891a1724aab685548953f4a920ac54ca1c4a99e254f643845c7ed1d3f67a54eeab042a1d5241487628a8a1e895e8891952aa7))
(br 57
(k 6 9 0x18ab54c93a47c9b8bd1d335a9b3d52871324e849d32b51f69d67a3c51d7e8f83ba3410abf2568efb67aac878c516264a5447af62a21e97a143291295a56623f47ea744c832bed0a132654aaa59ea7)
(k 6 8 0x63264a713f53a4433cf69d042a7474aa50e5589d244a5a7e11143cfe0685538b713f8797e67a15365b)))))
(br 129
(br 131
(k 5 9 0x1764dc8c2e67a1625f99f6757ea227551a3cac8e849a5c549112dc715aa2c314b538aee533f)
(br 91
(k 6 8 0xbf4d932c50e94dc244ca2a8b1324d8b57489926d622644acdaa71769b82cfc9496214e26e4a6d82a469d)
(br 71
(k 5 7 0x256a72d44ad4e58d44939159b93574c2474a228b256939fa9d)
(k 6 9 0x4ebf40c53f54f3f35a648a8bb1ae7ee914e3149b5a8314959fa9c4589926c9aa567eb58884ad2aa726a9499e9d7e82f67ea70bb1fd2e4dad5d27b))))
(br 93
(br 125
(k 6 9 0x33c968999fc4467bf47e92713f4392f2d12e27c25332f04bbfc4db3ec621c21d5262a6421d524d962908b5849c67f07)
(br 149
(br 91
(k 4 6 0xb506d4dac438aa42fa4a38a64a7)
(k 6 8 0x415331112afd20a7f897938b91e2719fba48884465a957e84cad5d27b04bd8c4cc3d163a462a667f2f0e21fa952e67a2c495a89595461e3149b0714585ea52713baa67f07))
(k 5 9 0x9b5498b2f0f71112e2f54e4c9524253f4d8b53dba43165a26e1253e1f0725231532b7)))
(br 135
(k 6 9 0x4950708b9288b97c4c315f282878a0a99978cf3c64a1515895293272a88952e6b249a5c2a59e8b8382365223d077ca55fb2b)
(br 147
(k 6 10 0x7ccac13a8f929fafb0a9264a63d874c2433c96be6567dac4959fa9d4787b48c3e53b2b5b9fc44d2b888957e83f9ec52e5a84c4ca8cadd297)
(br 159
(k 6 9 0xeb2f2a22a4be2c4e22d4a94a87e97c94d45730722217a9b74c8c6287b486227e89383bec978b509e9d2a56e274a3ad4214be2652a38aa60e8b)
(k 5 8 0x275f6a93142f4ff4165a459234be12e90954be56fd)))))))
(br 129
(br 93
(br 76
(br 141
(k 5 8 0x13b8394925662bf3bc3e87d5652a22488a551643b3c29ce918a5ad649b2c4e24450f3f)
(br 131
(k 5 6 0x62ca47eaaa8323a9496b492b2919214c62227efb4265295256475299fa7725)
(br 91
(k 5 6 0x3fc4acfe4dbac334e290cc44244459a58c94e33f)
(br 61
(k 4 5 0x3f4891fb2b11144ad43a4caad)
(k 6 10 0x49c43cfc0cab193a0c928fd24b51988bf758bf2229510ead6788ea9e92d467e0d6419c4870a29b24a3167e430634d9112a5065515a4c52a48dd24c45f936eb929e47f57)))))
(br 91
(k 6 10 0x27e7d1622c526ad2a466a0a4fe4a4fe1213b98bbc1dce33f5aa6c9da22236520959373138b34e91124dc857a4fe0aa7)
(br 86
(k 6 10 0x9321c25622116a8a7f11212a9ca52675028c6d1d4a421d17119e888ae4955fa34a8a529e9d2bd09fc4507095a8c6df65449dbc4799291b41e12b1)
(br 61
(k 4 6 0x254874162219afd3a57aa7)
(br 66
(k 6 9 0x8d14ebd21c4aac45e9628308b5e891af4b17487d2d4a719e8b88d5c7797a2f44459e5ebed5227ebd53821d9e9558c6c548cf888a95e91151c41ced6307)
(k 5 7 0x4252ab112a66825d6ab1112bd748932341fd36bd08d4252a2229b5aac60e71))))))
(br 69
(br 91
(br 130
(k 5 8 0xa71327f2244992b23511539c4369129b8e24f54e92a7453848a9d8a8893709b388774ecfe4aeb)
(br 94
(k 6 10 0x27c89a3c449062649d479365707d202891c56a689294de121947d19a4ec743895a4eca64a7f21e9f84196b314751227aaa93daccecb491b298a8a9c95d6a711ba9aa2a584dd2d578a9d70b)
(br 148
(k 6 12 0x29c9d05fab49d928bf6296a6d27e0933aa7685ab64a1d48d12238ab49962937324899c50b5acc4496561c6770715214e81136755a885925a59a2389d55a5750946c5413a4cc959a4958aeb)
(br 136
(k 5 7 0xad2d52515a6295f5a98c9b8cd9f9d40e2cd36877c6d0b98a0e4fdd699)
(k 6 8 0x2d429d8a8123451d3d95898ad4819d98c4967e1074e92c8d9d9d4688e29f912257257592b83a648ea4a42d2509944ad4224bf9d932c59885a95a46cee2ac9)))))
(br 94
(br 131
(k 5 7 0x9f20498a4a7f33c988c5acc749dab32919a9092b47)
(br 141
(k 6 9 0x23c9f2fc0519aa9d1e3153e5fc540d6714f97e2247b53cfc2fd3223ce24a90551c4c4ca448e3350e268c754ecf)
(k 6 11 0x56a7ca7071539093455b1533c1f4892b53e3a495bf54e7b25685885c94539477da16fd98862a172515998a0285a4a5393751df6fd8a92b0cd9dbf59e8f)))
(br 90
(br 103
(k 5 9 0x1d44ae6a8126485a6aa38899fc441d49aa051e55c7d2fca714788a3aa9429331b11d4455307)
(k 6 9 0x1318da0f1d23674c149a87562a8e2627585c4456a2a344f6414d12fe364460e8d13e4c4539ec7793f1b56b24223074d9075f84fe371d445de0f675c9498c6d0720e77c458a3ac8d8bf88cc61699))
(br 86
(k 6 8 0x27c7527a89a349911b41d1a41c78c753255d1346d3f4de22bf1194d6621352890ea73d83191143a9c66a7c46446cd50b98afe36c9)
(k 5 7 0x19a9f324991921ee521ec8f31a0aa704a98a993f91b8593f3f49dc1c4ac6d9ebf)))))
(br 77
(br 91
(br 57
(k 6 10 0x6697aa70989559a99262d11623ad321decd3154e4c5a25253d4dc4f9df475a9e44c6de2d4cd779375fc6c828de23b0717b235a8bd53a7415394c966f09)
(k 6 10 0x2143d8c679032a443b9e5325387b1dd6a431d24fe224fe4a2d45ab24409225aca44292266af62a3fd0f21246d63150ea5aa52336222d5633114e6896b3f3682fd059fc95d65b))
(br 131
(k 6 9 0x3244949564ab44a8ad648568e31513f4ecff2566ac44b891a729da7f253faf451e52484718e8990ff250b194a5410958ca51d3f9c5924c53d4fc9fc9622b5)
(br 141
(br 159
(k 5 8 0xbd18a5f9093ecd129d7a852b4414996297e20ad15885a9ec99648512b2d10e93ac257a7f)
(k 6 8 0x7f2635751c3991e2c4c92f4fe19ab115ac90e64951e3faf62b6f1924ed355544cd6498d5d7aef04697a852666ebf))
(br 71
(k 5 8 0x24aad132bf0eb66ac47484c963594d64a1e622b512598a2abd)
(br 61
(k 6 9 0x13f3f466c443354e9284aa5d92ad042cde64a664a345d21e43fcfe22b513f1cc9d2129f9fe4a4a55921ccd7e8a7a1f234fdd2bd)
(k 6 9 0x4957a09f3cad62285111234b15a841c8c975eba4446621fc5a8289fd7ae90fe5fc4646216b517f1175a645e9922c499369d62552ead))))))
(br 73
(br 91
(k 6 9 0x2743ae22276521d69d82cfc4fc9fcaceb9493f82a9c989259fa1613a3ccadd69905f8b13fcacf21294166e38cac8296e7ed111d27f29a59d709)
(br 131
(k 4 6 0x5fcfc1929556925588fb345732b)
(k 6 9 0x5fcad3f16256c545cb3c4c8cf56bac29d72256a76297e2c62a24ac5222b97584943cc4656b967a3c4c8999f91d4447dc143165282a9c344fd67a757247425d9f1112f293144eb255a7b)))
(br 117
(br 91
(k 5 7 0x12b92a7498a729ba5699256a713e4a495a7f05112bd5389fc953a7b)
(k 6 10 0x4d415b350288f2d14cb154e20ab92f42764e85932bf2b53f2508325ca723d9e1474fdf69f19e11a7ba38469ee7ea75c84f4f29f4fd6a5453f5fc44445725e84a5329da0d7f07))
(k 5 6 0x33d62445075c9075ea7c27ecd27ec58883dcfc5e9128ccedfaa7))))))
(br 117
(br 131
(br 73
(k 6 8 0x8789512aad22e255daa99f8ad22e95a555ebb1da5889fc45174a52a4649cc2cb782ae49ea8e132bb2a67e1a34b4863a132b70e27d95392abe0ac5)
(br 65
(k 6 10 0x2653985d1d3f1762be721768da8cec2657e1daa95d9051da82a7d724e45d8e242cfc8290512d5da553242d1c7d8bb8b9a276ced6227c4fe523b505a3a6c4a521389314850aa92764852da3c2d7b63)
(k 6 7 0x9990afc62952bd24a908cd38adc496728d85b97b259f8bfa3a6c2656a588b510538ae53e27a855f8ed44487ca56e73)))
(br 136
(br 159
(k 6 9 0x11b2dc10b17b1a0c2c4b91625cb34589354959aad298f619b25162ed5ba4c4d89b5685f97666d45274c8b911ab524e993d96f23)
(br 163
(br 91
(k 4 6 0xbf0bf9398c85a4c9296b2308b5f95f13)
(br 61
(k 6 9 0x2657ecd17e89ab42b52e4a857c4d564987d8ed78a54cd4153e2aca72fcaf46ae427c93afe4612ecf2be26b5)
(k 6 9 0x7922c4f89f2fd164d85a9f6cd22d571b0e62d4cf24689abcbfab8bf17eb5298cd2d4bf8da6418eae2fc45c4ca6226ab22e36ad)))
(br 158
(k 5 8 0x11e3d96f5f48c24d5347c5d1f23e21c5ac16af1b)
(k 6 9 0x12a568939ed6a23d9b130cd4785aa3e4e16b058dd4c44c3d89344d5acd9a88b46d0a09f2bd1a42ae427d7245d624cb360a14e958c64ac539cd1e57d4c559168f99e57c4d6b39))))
(br 141
(br 137
(k 5 7 0x8b0bf4c9565bc742fc57af51651d5b54d5735292a38af28eb7458a733d5705)
(br 145
(k 6 10 0xa967a9caba8e9f1a253a64b714e132f1578568bf5ac74992f4ed28efb4f9ec21349aba8e9b84caa4cd1624cbc67e9b)
(br 57
(k 6 11 0x9e93d5abb45c96b05053ad6729a8b525692b10ed14e5a97a29d73059c8ed4167a13ebd12a5c9f6cf24abf9aa142c53d76adc5e858ce5da13e53af453b160a99)
(k 6 10 0x26cbd16a16a874697a2d4ad2e4bd9e96219efb66cd45c97a1e2959e89b58a42ed17233ccd5889389b669c56a19eab26d0a136bd3153305))))
(br 146
(br 91
(k 6 7 0x13f51e0b2b0ed17ef9938ed85d4c7c9325e99a27c9917a9d26d7f2312d22caf9c891274ab2563ba4e961f4ad2e445afe8f13)
(br 71
(k 6 8 0x45c5693b274ac8ba1e9384153eb920a4cad4e61da82ae429caf82b15275310b0cf40cd56a4ac78ab57210b4c9564ec9d7e1f2ad2fd8b13)
(br 86
(k 6 9 0x5fbe4ed09f18c5e9da67a1d364d462a6462aa2bd3dc8c2655e51c9945845b150b1094893a45cd5571312a6690f33c62abe2693)
(k 6 9 0xbd2fca98bd336469b16a5d9135fc9c0a291a7c4dabd7a26d6a20c7b14d7f0b1761dd5648c9b4acd15382149d22d571348d7ec5))))
(br 91
(k 5 7 0xcd2144cb14b53b43e59a29c9962862a6422e56a7829da931325a8b59690f458c52d55f13)
(k 6 8 0x4298af94d458bb445d0e21e93878b162ef96688545447cd562931269aa5a15646932c52f5163e51d4d55f13))))))
(br 93
(br 145
(br 91
(k 6 10 0xe641a4a84a445e8cd2b4b12f64a2b480a4abd848b106f1dce2bd5aa6c7c88127e8da12892357aa724a6698a20d25202288f2c52d50254880a14a7b14809014dad480c957a99)
(br 76
(br 98
(k 5 7 0x4b490a5b1111d90a7e2f65b2f0a92f65b072b31b)
(br 84
(k 5 7 0x1212fca8a7e96ba45392d48536254b543cbc87a421f6952d65b070953f90e5389f98d371b)
(br 133
(k 4 6 0xe916b0749c8894752e0e5ecb51b)
(k 6 9 0x495112b25657a29f3f88898a3af192d5c21d36388ad334c62d5022fc84c5c9889b66cb52b070fb5e85fa5b5345c84ab33f4ac6c46ce95e8aa98d5a2f56a4bc7f11b4467e7b20d2b27))))
(br 86
(br 94
(k 5 7 0x1224266225c426929b58cbc42cc596a1307095245da27e9b25e9fa1df71b)
(k 6 8 0x1d42a53621d2aed0958d8fb3b50983876a227ca1ccf97a343188d9dd0e213074b8ed0ee7119f254d88b9f72d22e545f676c6c83c252ab1))
(br 116
(k 5 8 0x2a426d6a4b45ac6d094aac44b4fa849092d52e548929da46d075a9c53626c42c654ebd)
(k 6 11 0x1da9516a8d03bad536bd0b54b88dbed093b45ec945e8eeb54d91b2bd094aac42d6225e9ec2a4b1938a8c3c4dc260e23433d2ab113653af45393629c9b54bb63685)))))
(br 73
(br 125
(k 6 10 0xb127e54d5b2527f113f45790a3b4cd0ae2fa54c54c897097388ff43cfc84cc448a1293be4cf56cbc4865e3b4870af95a6517416962232115a5452a1c58b294167f07)
(br 133
(k 5 7 0x3a4fd24a49e22265fa49d6f3122e2dcad949623a4ad76c5426505a39579592545e9707)
(k 6 11 0x6695a991272a4b756bb42ddfe334c54c88791557cbd078b83cac5da7103a4ad879dc5f0378babe5e0a8d6697172a2ed83a543f5078b8ad41ddab904a98aaf83a4e4a4ed4161e1e2719f8a5be6a725)))
(br 65
(k 6 8 0x15749c264fd25a93ade6217afd67d4c4c5321db15748a7a2c67c5c997e8993b51783d8c45d3f8891749dfa09996d1c5e90a4ccfe0efb)
(br 169
(br 49
(br 141
(br 103
(k 5 7 0xbd3b5363b52ae90b14a8fb3b5523b536850fb5e8951f7355888d255daad)
(k 6 9 0x1364cc844584c91a574d9c458a2282a1c7e83fbee221fd62255da254991329b77cc410eacab51a1deb50c546c5cfb0e24a9de53a662226b091594c65efb5e8ad92a53a660a89))
(k 5 9 0xf90fdb1878962ad2647cabe1f2f1f2b71fa0974ccb44cc241c488a1d5a29c97152874ccfe5efb))
(br 103
(k 5 8 0x3f44ccbc96895335fa74c2c254a92c45492abd42858a6c957483ece24a9debd0e24abb5331b)
(k 6 7 0x8d2221b6368512f8d85897a9b85adc388979df1b4a8950515baf51299037af4ab7e9253ec549f72f4c8969c56ef9)))
(br 141
(k 6 10 0x444ed2f4b114e2d52a469da14e4aa14779f6769c57a255631509b20a9558c1c0e28b548589c5362d49a936ed3ed2acf0ed57876a22ef1da77cbe622551727a97bbd9e99)
(k 6 9 0x4c59afd3a42a495469175888b45d330728e45c4a933277e94783bec2aca7254f62548d19a4aaf5fa74831495888a997be5322544d8af4aac4314e21fb3d4aa660f2b))))))
(br 125
(br 141
(br 57
(br 145
(k 4 6 0x6697f475ea14255523bd9a99)
(k 6 10 0x1fc8ba9c4f97f4715626c7725a9c905a88b12fe6a9f0a912a66cd56a5e97e8ba3b3c5594e4c8a7369058389ca7b1710b05085548c9262bd2c5372f0716693197cd59f53))
(k 6 10 0x314ef51caccfcff232ac47882b14b52f53e558c933464a3d4e15242ad44287154af59e0a798cbc8ad1e268b))
(br 87
(br 131
(k 5 7 0x48491a56a59cc416729192d33e769fa0c2169918b1707162c169693)
(k 6 8 0x24f252b4fd22648c91ab64a08166c9dfa4fe227b12649c24e971592a220835e90124593157ea3c3981a2ad265f34b1fa33d5a33493952c94ccfd272f))
(k 6 10 0x5a9730744c930bd97a0e918fd41d0617262cbd074986797e53cbc5e97f0720c5f82164abf3255a9345cfc07b56c945fbf526156fd3992f27)))
(br 85
(br 141
(br 137
(k 4 6 0x8ed6c4d4ed8a99eaf1313bd4e8b)
(br 57
(br 103
(k 6 9 0x615f902215633512a669354f4ef5ac44688855ac144151227b594a8e95cbb417e58a144a91a58ba66a2549d13d8b97e85829394f53112a992e5db53)
(k 5 5 0x3b49ac3cbf18a5e9594f6a6ef17a3f4ef9a9db15))
(k 4 5 0x13f2bc1c6b653a2408b9a9c55ecf)))
(br 137
(k 6 8 0x2223fcef1fe77ba696970ad8b53d96e2242c6698a456168bab88934423cb77cc94af9de2f5128aba696af29629d161a25b159539268b5688b454cf928274afa59173922a67cedd30f)
(k 5 9 0x7ea2a9f2dccf2ae3bd26970cf455d24c92b3d96e1facf1fab1c550625c3451e5bc5526af)))
(br 133
(br 73
(k 6 9 0x5b83b55abf2dd153f92f270cd4ca2e3a4ad2643a932829ed2e1df2916268c5e2a1328b88124a8bb160b3952e0eaf)
(k 6 12 0x2f4969d32319e1332124b39838fd41ec60e95e99a3d9155bd5d0655cabc44b741e46af1da77857a2c76a7c4de6291857b34b5389314aa644c5dabd4144dd7a58b3c4c498a656a334e95ebbce71b))
(k 0 0 0x0))))))))))
(br 130
(br 104
(br 141
(br 81
(br 102
(k 6 10 0x8f2e41ed1abf2dd3f13e4795b4fcd61aca49de3ea511957844c4d40cd5190fa48912b7102589c693151622963223cb122638afd1a28e94d253b4fd6f07)
(br 70
(k 6 10 0x26a5093b27ea15f93b5aa243f88f5aa945896a7888b96a770714a5f88e9c56a588b10f6c3508bf2d516cf20e565518eb0452839cb60e8194920e714de7eb7)
(br 118
(k 4 6 0x83b0c20e859fadc83ae42d84fc9642a5)
(br 82
(br 142
(k 4 6 0x2266b13e4951f5b33d2116e4d88f26cff37)
(k 6 10 0x50cff21042d05153fcdca487d149308ba7f0fe679b85b9f467abcb73d16e23e4f2bc69a7cf63b94323f4b23ea1986f10f1524c23c4d22e8cb373f89b2929db4ca4adcfb2d))
(k 6 10 0x33c2b6bf30d1227cc38a899608579759f3d17e30e2a30e0e265822bc2466a939759f2d1623488aa7cb724ecf2e85bd2c7349d1512a5d96883a7ccf22a83adcfa40c5bc1c2a29f60a0e67c963ab5)))))
(br 105
(br 79
(k 6 9 0x2f43090ab512b5ea2424b213d93f2829fa7a5be935b2da94958a4c7ca3caec24aeaa4b41fe5b2b1d33dadc54214959e93d4953215b2dcf58a4ae3ac1)
(br 83
(k 5 8 0x44ad49516e58932852942568f5a93223d4b1d10a4854aed14a4f5128d)
(br 77
(k 5 6 0x2f4a517a7312b5e95e8907b2167e17b6127f5b8a9494954ab5)
(k 6 8 0x6b448893d92b47847a7e6b20e734cadc41d7a06b83af52a20ebd4c93f16c8f27e7b52abc4c8f68a94a17c9691f9f9dcaf448b54ad1eab))))
(br 97
(br 57
(k 4 6 0x33d1eb1284ab26e6784c943a8af582a7)
(br 68
(k 5 9 0x10aa70854d99c2a2bd2554e0b6772554a7f07d2feae17e7e0ff43e5689a6ea53f93526d9e8b)
(k 6 11 0x15653a44489323c515539fc2843ea95e22949518a9aa862a8b14e19e9b2aca74891622695a6ea53f91c23c8b5088f11e7f1254ad134dcfe67a2d4a23c67a2d562143fd4a8a9fd4e5d)))
(br 85
(k 6 9 0x7b15ea508f5ab3c14347ad59e630910cf4aad4ce578713fd171302f52211cad8d65d6688d2556a679fbcca492a3a59e73)
(br 77
(k 6 8 0x13f33c63042af59e731e26685abc433b354a2dcb516af10cecd9f855d4739af59ef31fe4dcbf3fe2a17e5ba243fad67f03)
(br 69
(br 129
(k 5 7 0x13246a846084fceeb52254ab71374789eaf4b77f8b79f99ea7)
(k 6 9 0x10a26ecf39a7c39abc55c4d66ebd6781fede67cdd822d4bd137b7b167e13ec108d5a871232566a3375eb3d4e5bc4fb044954a4fcfd6ef3))
(k 4 5 0x56d3b233574fca38cfab895b04fea7)))))))
(br 129
(br 146
(br 103
(k 4 6 0xa542c42d4b1d0a321d2a2e54b3d08b5394abd)
(br 82
(k 5 8 0x43bc4459373711e21d724fe6f3d0fe116c534e9e16e8b34cba22cd35adbc2d5370b)
(k 6 9 0x30c9b102a71629308b26d0214e8b26de2b717a5a9e229d727b08f28d7e11e4ca9c47532b7628a7136b75ebe45a8b52dc9ba7e2d49b9cc45a067aa7368b58e85ba9d7ac1)))
(br 116
(k 6 9 0x11ac121645a949ec9c7f9e224e6e4dd195e88acde7b2b17a16e8b16e9b28c95a867b5a8b58a88d2f446ad58329)
(br 136
(k 5 8 0x4dc9b860cdc5196b3f94bec5292946852bfd2927eb9ae9152959a4dc2ddfe5ccfe7b2b)
(k 6 10 0x9395cfc1ec3fd16b594829d1651ced0b8c84f527372e45b869d654e2548d49ca6562424a52b9e8a58e91a9314a8e91946a8e86c113f3c44fd2eb98e85cb3e420baa53041474f582a55cb3e32f3))))
(br 105
(br 120
(k 6 9 0x20e89a56a511347d1a083a26969dc854ab70af83855c7de6c508fa8c855282e94642a964a49d2b14a9fc7de611a898a595cb60eb9)
(br 92
(k 6 10 0x3cd111e647cf33dcfc47c9fa432b79a5c10e93c4d462d490a4ea30b75ea164a7991310a4bcae22a5035c9c90c744b92b2d5289746b040a52f52f2b17b4b9090b12b4987759d3f3dd2e5b07)
(br 127
(k 4 5 0x226b723e89b05110b12de4307)
(br 85
(k 6 9 0x9da1e7b3e43d90e9088f87a4ea513f4698a5a8b723d4a89c4444d1f23e952d65a2961e27aa52d62ae92562573f9384bd6caea4e4bcfe3ef3)
(br 148
(k 6 10 0x21639a656e425628d1134ad4e44c2ec7ca760a54609e641d5ec51075789da16995baf44d895a9d0241d1eb5)
(k 6 9 0x14f2b4bd091d260947270a5cae0e2bca585a1229285cae2a16e5794b0b9385294f0f14a8392d60c2ea68f))))))
(br 121
(br 147
(k 6 10 0x3e4c15b962931623c54ac3099256f95b8f909ea6a8d5cb053e730b57885f4eccd5ca5c44c5cc94d64fc4f572c19d8b52e49691ac17da8c1c52e12f1f27df2334892948893216acd38a5e7eab)
(k 6 9 0x3fc4c1172f89c25212268485c9c64247430cb57899f1320f2151d2c588a35b81fdf6a39b90219a7116ea35c92b19a2d48d19a714bc7d562ac4f99eb52dc5c91d071559371f5aa5de33f))
(br 125
(br 147
(k 5 8 0x2525ca8c5298627a47abc7325ab9498b5294b08f984a3546c1)
(br 159
(k 6 9 0x1272115e618b90fe8315e93a1b04294ab2e5861ec8319a935791711106618af22d27070933362212661a548d2d652234cd5587f46490a228cb3572a3)
(k 6 9 0x85c1c3d99f11051ae49699a7383c8419f3788c54485464bc2869531526af25a46a8d820a35cc860f4b)))
(br 133
(k 6 9 0x4f89f39b04ab1298a89399f253a55623d1514a2aea1cb52ac11298a84aae65b0749abc0e7254a5d204c99ea667c94294cfa1ba5570f)
(br 137
(br 81
(br 147
(k 5 6 0x2bc5ca7a1e2e918267c96966b17e3e4a55799eab)
(k 6 10 0xaf0f6bf1167f08d21516558f966c243d9560ff37458a54a4ab8cc5483846b04b78f860a0eb93f99e116b78a9292e43f8c14696f1f11acf16a66abe1212d5c8a56188b5a9fc3d8e25babde34b))
(k 5 8 0x893a45894a2e52f270f12e54b3d8a71fe5645c3c49e2222d6e22a67abc9692d4688b5bc3dd2ab))
(k 6 8 0x30455972789fe3c4ff45cfc2dcfe4bc9c55860a5d723c4b92ad9e294b72e4fe3e5152223fcfc5eb054f0f))))))))
(br 94
(br 92
(br 117
(br 91
(k 5 8 0x12b226959ec4953f48aac428fea525640cf61bce69d2064952b39a7c79a068991340c879ce56a7)
(k 6 8 0x39a9c1db435793e22e50e430b418929ec9769c1c42d5e4d53e4d61212b4893aaf1352e907858e29f9292524239cad4ef3))
(br 105
(k 6 7 0xaf12292aac57884d6d56890c34e8832967b57c1c215560fe4293b415ba942431f61a1247dfa48490d049091f95b0e0e97)
(br 97
(k 6 10 0x48912ab081b3d0aa707b9f87dbf481bcc4294e05139c951f1b67847c6e0e9d1014790a3f4e946cfea52567d89aa35e640d27749fa97)
(br 85
(k 4 5 0xfb15ef30e63cd5e8921ea510b749274fde697)
(k 6 12 0x25e7e93842c6606fd13f57c1c4d521858cf938fb9f867c2e064d4a524e9a9cc81a9c3191a9710b8391b2872124a85a2693a37351258dcad9e24b471253ed9f6f9fabcf6f3)))))
(br 116
(br 129
(k 6 10 0x1274ac2837740a941c5360e28b2ec38a6c922944bac4ca136b14e81051953a2c3fa6c4192a9294ebb40cfc528859128b232834f8a5618a5255762368916f3d1534597623d3f41c654ec1)
(br 121
(k 6 11 0x1130cf89abc57c249b91f55cfc44d3795a7f2709b1028b6789f2944f844c25255792f4dd16cf15e4dd16c19a860d052522e562bc8b2ac9ca6e7f1b)
(br 97
(k 5 8 0x25cbb49c14a4ba3e4f1308f1fd4a22cc245c55cfccf3889b41c9ab3d621174786d44a9d831b)
(br 93
(k 6 8 0x1293fc204b13061f532562963e579091372567840a6c990c139a565221ea555c2c19e3bd245650f3f12b2ba189b29c890b14db3ca512a53b06a71b)
(k 5 8 0x2135752c25692bb4a5a9c3c4d4e71b15e22480a961e2bd0f8988e95e8929636ab)))))
(br 128
(br 121
(k 6 11 0x25f1513e7cc9c9f8773ee422dc9a9f29f4fe4e25a90a2c1f65b1d66b93a7c27caf3d916418b727cd73fb7a744868e89a3e0ba9f9385a92f1f9faac0cf304e69f9388b26cab29dd737)
(br 131
(k 5 6 0x1a68f083759864852d2173969a7409b5acfda6ff)
(br 96
(k 6 10 0x2bcc315e53bac42cb721ea77582548985a7cb76992743d869d07dc9d0f6190f42da68f10f619764ec4cce5a6ff)
(k 6 10 0x52d4cfb30cd30bb4fd277d927618f9698d31365fd4dd63ecbb15393b0c26d0222d3a39bae5e9908352a263fd1342c7cc95a60ab87a4f4334c2728b9bc4dd6b7))))
(br 98
(br 72
(br 91
(k 5 7 0x1cc4589fa2e36f30e67faec8989b9293a50d2b39bac89a3217e4dbae4b03)
(k 6 10 0x4caec237393dabc733fc7998627ce234ceb40c8b0895793efb30cf64ca7422de66990334d3e10345bcc45829a7e4ad311346c83dbd5b4e91b9bb0d4a8f))
(br 144
(k 6 8 0x34cbb3e453bac619a62764a0fe9b2ec338eec38da94494972ec38abda6275870709b22e1624a9b286a725683a657624a4c94f437593729c7594a4ec9606b7)
(br 64
(br 91
(k 6 8 0x1170b10f45517130a726686bb09929d25a189ca2e26eb1377591f8d92723f1b3ae561372525692a2e7ef326e4c92b27f195393f13a4dbae4b03)
(br 121
(k 6 9 0x929fc459158191b4add6a7115b08a722a75a2c539f64bd174914f2b4fe36af1a65788da2695c54eb4fd16ab)
(k 6 9 0x1030fa40d1653c6c40d363ad4e56d3f3ac296a72546d76990af75936139a0a2eaf69977070e6116ab2be1614e8b25c938e6af7d84cd0c52d4d762567da32a78188bc1d1f117a0cada6fd)))
(br 56
(k 6 9 0x22ceb11b45a7c75a9c45d0b1131b45aac85a2e3cd4e928d3839f6af09cc1f021d71b494619a71f41eb29d1a69c8c334e4e3fc81ade7e3ccb77c892addd751)
(k 6 10 0x731331b0af798a5618a9a95a68f053a367b2dc3e64e8f92854cded33ecc37e8d31ec41c9c8faa6971d6734ca744c8eb398a526429dd6738d8a5112f32dd5661)))))
(br 140
(br 56
(br 105
(k 5 7 0x13eed1f4117394e9370712545d3ec11364ea2e26cfb3f)
(br 129
(k 6 7 0x92a2e7d8609ac46e6acf45a7c8d8ff53d1660841a1441a748d96e8b9f8731069d27e46e8e9aa2d9ea7)
(k 6 11 0x14efb1f655c9c26aa499e734d93f5584fd357d9e69f2ac4fd494d5f6798f33ea9d1629d871b22a5591324e832869a9cdf64e455c552707d5394767c6de6af)))
(br 68
(br 96
(k 4 6 0x8b27c5dabc2ec97bed1b848bb40e3aa7)
(br 72
(k 6 8 0xab2729b34c89a148dc1c4dd1e4e8fb49d56f31564dc834d88369bf4769163fd37274a22168f27493aae82b7)
(br 64
(k 6 8 0xaf41c49d155794ef31164eadc57845a2ed3838579f467a2c81a36a77988b176a75bce49b96f2ee822ac69a94be3ec45c0d063cc8ec0d4efd)
(k 6 10 0x40cd320f5315e2de07372924e86f19c8b1a645a3d4a22d3e4dd135794f1b14e30cd346cff8389d2aca5798ab4dc55a0c8da9d6f21))))
(br 62
(br 88
(k 3 4 0x8191557a3c34d3e85)
(k 6 10 0x42c6c4f94e10b1b16eff52c8434ca713669abd1e116a711533e36af79822a9ca94d653a2c4d94ebb5ba040e71b11e5bc0cf334d3e1395dadcf323693a2a1a679a374709e2e8f70b9ca3d5e91))
(br 96
(k 6 9 0x84a0c30e129d1861f69749d0317422cc3358af859773941a9430e7e1e68b8d88b13f7da0e0615350e128129576a7)
(k 6 10 0x27445a942dcf35290742c844785b9773923d4a25d3f558972ec854d903206cf1f65da073f53a042068da3d9e4e60eb1)))))
(br 146
(br 56
(br 85
(k 5 8 0xa1c6c45b0cd33cc799a67b1a634d6ef90f327cafb08909a6a9c3d362157eeb)
(br 77
(k 6 9 0x3cc859e6af1870f1e63ccaf3d89cb0e0e0c679a7c79aa67367c6c7c8b52b33983b4c5a86510a57a06722fccf4bc5bc3ce6eb0812dea27c90f4fdd703)
(br 78
(k 6 9 0x17ecf45c0c29cbf818a72fce641bac2e8de20d5e5b9033ad4ef310b46ceb3b9479584b1bd5e3e5075bb4c33d07479275f92b2570f40d4ec3)
(br 79
(k 5 6 0xd31e63060617ecf17eeb8d9cc83a4e46de6256c1819a68f)
(k 6 9 0x2fc1f30345907699d6b70e64c97e47ac4488f334c679cd2a1ccf320ed347abc8d91b7984ad831b6195111626a5ba2e532b0b63d93f33d1665818730834299a6510239cadd6a7)))))
(br 74
(br 96
(k 6 7 0x2bd030734f88318d5eeb0c63f4478192b15f5339aec0c6599a8fd1fcde52b0c528a55d88f13295c6d3ed3)
(br 131
(k 5 7 0xf31e70b10661bf426caf8d8854e91e242acc6d76d3)
(br 117
(k 5 6 0x69c6e421fd0b26d029913627e9b488a72ac579a72b28e9fa6e42f3)
(k 6 10 0xab156912044d89f2bcbb2ae4e24442ac479c85a6245faf909b8d82bd5721798d347830d1e55a44798ab69985faa5081a0439a45fa46c45c0d1e49d0346c22e564dc85e6cf))))
(br 71
(k 4 6 0x5b4dd0b11633e068126e85a448591b40d36b1)
(br 64
(k 5 6 0x2650b0af4c8af79a6c26dd68993f3ade64fe06b7)
(k 6 11 0xb7529323ac9fc0d373709b2de066999e13e91265d67307b3ac215d6d34f87696e614d8b74c91340cc334d4a34c5ba6c30cd3b0a945293e1ccd34c9532c3474dbac2649b69c1e421329b589231b)))))
(br 74
(br 164
(br 126
(k 6 9 0x1ccab0a779986699c455846ce6af7d90920c735d91b7991f4ada6811a6619170e6c38f8bb06745da65d98753958972bcbb07322d9e5dc6df691)
(br 121
(k 5 7 0x95c55372264fe5634e3eab08b448a5224cfa58eb398488e28b4ee2b1b)
(k 6 9 0xc32ec39bac89a3ed319e42cd38a884a24185a6a50e6eb4cc6c3ecbb3189923d062ed862048f0b54d86b1bc4b18d5e7103fd3661a58ff5da65a707)))
(br 96
(k 6 10 0x43c75c4c57c6c94a364251b41dd67988aa1f2b46d867f15e618af5d85dabeb22ec9f176af84a343cd3e578972958646d77272c29484bcbc8f89a3e27c998d84ea36c32ee0ed3)
(k 6 8 0xc3186bb14a9f9f2d309b0f6d34295e2248198669a95331b236175564091542442932f958bcc30cbba1846d7699236854d843e828113242ac5a707)))
(br 96
(k 6 11 0x6d8da9c46d099aa561069f256a775976236a72568da75867f0c32eea25463a3acbb13ac3aca128d13ed323629d134e853bae6eb7)
(br 64
(br 76
(k 5 6 0x49c8d93f9396f0921e81a4e27637410fb34e5e49d037991329e3751)
(k 6 9 0xab29caf41c2acaf29e2a2aca75a93af315e5da063cceb40e6e40d3ab70af69a0e226b529de62268b23a2ac9d89ad495a9d6f39))
(k 6 9 0x20693cdde62760e2ac3cdd681cdd6e0baf31a68f20626e6195adc898b74754e850d3378bb30c9b34d4a40c819e6699772b5ba663741))))))))))
(br 124
(br 98
(br 91
(br 129
(k 5 7 0x2728b1372758643d3f53cac4dd02788772fcb094e2fd272b26d3b25)
(k 6 8 0x66a4b292529b93ac313a5590f45c4c4565644d2b57824e6f2b132ab93bcc93a4a505259585593c4dc92a75272b1326325e1c67215f399ba2e26eb))
(br 96
(k 6 11 0x7d9cd27033ac3ece6bb1fa177173ed1aaf12a4091d4ca9c22cfb3ce6e9f1a65d8459966e117370939bbacd347a9440d2620669a7d4a3ac8993995b4c0b33d52c0d4e9d)
(br 121
(k 6 10 0x26e8f274495163fbc4459399584ecae0622a78cada6a708aa7ed395a2623c9f93a3eab24e7d85852624df67125278a9e564ae3a1e33f09d78d2d279289d2ac2ac93958c64bd4711b4b45bc626af)
(br 126
(k 6 11 0x11f3fa046fb1a64a50af4aa4c23a93508ab29d3a23c9d3c54ac31e23c4a0c3e562960ed30a56183d93b47c551d538a13c64b03)
(k 6 9 0x57a72eb1d669c9c4e94a22cd32754f030d35391f3ec8e99a815d85fbac75a068b14e55b4cbb0eb40d4e27d1f5597e9d92a64126af7d8a5618a5a56af69892bc57707)))))
(br 128
(k 6 10 0x3eceb5f9768d08d7d9d62dca708b18d1aa3328455f68d47b0451893beceb478ab5d8ab26e8f61a943ae4e89853bcc93bec3b93e5b90f53bac5b90f53b4d820a37dc9d7e52cd343c5588f8bc9d869d)
(br 146
(br 78
(br 91
(k 6 8 0xeb11d95b4c9cc4c586565fc9c52612aca3b031d61bca78184dc0d86a11d616195a4e0640c8b618a5c1c58d85a67d)
(br 97
(k 6 9 0x52d2aa303297f3f4adfa4dd3f4dc0c338fe5591e1c48f5f847926b12aca34ac9c3c54a5886d3891740d1349d2ad3)
(k 6 11 0xab28c9b0a7818a77583acfb389427719e2594a6541d4629da6c101c6c2a393855947278982047727d47277589326c3048f49a841c53e22d9e49a8e06bf)))
(br 82
(k 5 8 0x93bad0334d1ec12064dd1e558a31fcd31fa53d3f69a2ca178b0c558fd285e2bb)
(k 6 9 0x55cfd092ec9fa069390349d865d8c32edfa40cbb24eaf424848fad31e66197669cb56249d09137939a72d2064fbf58295)))
(br 80
(br 158
(k 6 9 0x136f32123ea8c3ed4683afc26c67c9de683b0c7d94683aec4de7e57a125284ae72c34eadc4251a22e6e49c3eceb9ba34e613793a94759f68d4792723453986b74eb045f9635d84ecac4ec7d86fd)
(br 170
(k 6 8 0x17e6196e7d186485375b9831d11595884afc47b06262ee3e0e21cd8329183378ea342ecc3958b1aee3efd)
(k 6 8 0x3cca327e75a0ebf087a73074eb0c41d1abb0bb46903206c34eadc1164ecad8604c9871fb1cad76fd)))
(br 74
(k 6 9 0xbf13d4caec539f64b53d61bcc5f90f34d86132f15dc1c25691295862ac8fbc576fd1327d986106b223ca5a2a819fa24ca330e4f375284e89d29caf2ec4ca1a5e2753793bee12c1)
(k 5 9 0x265073f4475e2c3027a5645a0713409e2b71274ad021fa815d986a5))))))
(br 129
(br 96
(br 78
(br 140
(br 69
(k 6 8 0x2dc41a8c40a9c9e95746e6a08e4fc967e57449a373d9bc2492939898b727c8153c742c90214f4f4e4ca2058aa5)
(k 6 10 0x9328c3d8cf1ad461423bc95270914651d3e678591b45c91526fb0f6698a1315260c552a7d066f30c0fc6f5290e0bacf3d8830e605bb7cecfb419573d9453e3ec6b1467b19e9fbad02a7))
(br 146
(br 95
(k 5 8 0x24e9f2dc8319ea3071314d667a165ba2c9587328df62dd1693)
(br 59
(k 5 7 0x3f5466b33c4fa1e3799e43d2b49dd62648b4267e93)
(k 6 11 0xf6c314a2599e8b13e9313e4a8c327cb114e22d8aa52dc5ba4cda214314f6438a1499b4952045f3d16e30cb14a8a7294b7459944596e3accf42d3e2e4fb26acf538c5254a12e5272b)))
(br 116
(k 5 7 0x10baec9d2b23695ce44596a53ca445869c6d4f3d)
(k 6 9 0x29c5398623517132564f824d872b4a8a730c9092afbaaae49b97253939899217db141ec9f30d724fd0f4754e14f1b7d89312a7b10e3b8cf3d9171b21e67ce45a94e29c8babbae273d))))
(br 70
(br 140
(k 6 9 0x1172913eb91173714221683217174f8a13148345cd408b49afcbb5093e20d37529b45b8bb28e2e294a37d8c520d1681)
(br 116
(k 5 10 0x1fe8ba173914623689dbd153592b4989f2fe1735049cad865aca49b972418834dcdb3d)
(k 6 8 0x1291271326e898bb7db148ea567dae45092941851a24a189884c6c89943294a8629126b1466291250a4e6e12eb530d733d)))
(br 126
(br 74
(k 5 7 0x9393d94bec26491296822da9329e532b10229f4152867a8c37902a739851a0447902a52e53f25)
(k 6 8 0x3ec8b2dc5ba6423225e569340932a708192889244538fb5ca06329f1724dd2b2369bcf5d214e20682a8d3c958ee9f9289b9749f1b44197253a0632a5))
(br 142
(k 5 7 0x13d0815cc9429cd34848cc2d72a514a4c91b459194953e116a523292a7c8c92195a9d02c5)
(br 158
(br 54
(k 6 7 0x47c644aca45392a29c53d1c4fcfcb655c4acfd0f1b1274a893628459954a18a5ba9c939f85ba9dd737)
(k 6 9 0x509744790227d735f2648d8594789ba0c41ba5022dc9f20572a52361735f958932ec44d25af8bc5193e49cde4e204a5175a69517220c952e6c629481252952d845a9c0d71b45a7e6ec5))
(k 6 8 0x85a529b85f98cb750c949590b9c885cde4a94ba45391e7f8b79bc644654e5b890a33373fd3e13f1923c8c92b2a71945927373fd4ac5))))))
(br 103
(br 92
(k 6 10 0x109135388ee49d0b4aa748ea7a255871b04d56a7b2167a26a464f69f66c445a87b539860719f93b431264ad3f2742e4a2128d1354fa7632f31022941ec934887b78a764a4951746df6fd)
(br 146
(br 88
(k 4 6 0x5d9068509d61a3c46c813e99a46d3aa3)
(br 90
(k 6 9 0x93bc4810d228d3f275029514628ca9a869598e6a28c7b9388b85a84538811cd3e14f35459435183b9ec4266a8b28d3a71)
(k 5 8 0x26a9d1e24ea941d69522c50cfa814e8205168f236a350afc3c54a28d42bb)))
(k 6 9 0x1134ac5abccfd05fa2d1312761cae36116b530de6a114a1476110af14456a2d4f126a52c4423e2279ac52a10a51c6c27586f350cf446d4a146a11fa9d5f8a528d7613a711868f13a8da8d6319)))
(br 117
(br 91
(br 146
(k 6 9 0x28d72a513d3c8489b6a21264da067e4dc78cfd16c5040a665222c819b89d9c5e227d72cd06d22ca19fede4ad3e0e67f42d7e50d2b878459fc2f8f6a716595a4e7e9d)
(k 6 11 0x4ea84715a871b087f24e6e53b14275264fd0f53ae43f878b1484ae49d3d93949917131722e59a4e93f4dd164de124ec45cdc2fcfd4f19))
(br 121
(k 4 5 0x24ab53148c94e27f250a74ec653eb9)
(br 136
(k 6 9 0x495190b592bc45aafc5f96a8cb3409f3fd76868c8b124a9f2d4a59e89313f50e329f6687d94f2b13e53c64b1cf51ab9)
(k 6 9 0x2e44fd3627a4989b4ca9d8a14681132f15d84651e9fa8c1fd46a519a55d274e81453b194f5469f5c81c53b5728c9b8c542cba24e62aed0b40a657f25))))
(br 138
(br 98
(k 6 10 0x29cc3236958a7a9d1f111864f8446565097438a6e815393752bf427d6a4ed2b53bcca3a7e486769ba262269bb0c4fad40e2819fa9e56b7)
(br 116
(k 6 9 0x8da9c4a484c6c84cdd1abf2ec4fc88cdd86a50fa14e4ab0c36afd1ab117e51d2b4dce608b5fcdc69cac34e3630c8b9bcf51eb5)
(br 140
(k 5 7 0xbb17e3fd1b5da34b109c9faff5d91b4dd86a50915b96214693282b72edfacd)
(k 6 10 0x2dc28c95add024de22b508f959e6176589b4234e24094a58d26364acbb7ea547992b1768d4745d936cd08d5bd54619761b56f3d8d845a52bf252c317e5dbedfaa1))))
(br 159
(br 146
(br 82
(k 5 7 0x9d14e3153f4f0b7314b94fc643153e18a61bc69e30c4db153b5123622cbb409722c53b3d)
(br 54
(k 6 10 0x2c45b8cd58994136b70935096ebf668a15a83da7c539424dadd8a811265397631462a856e2ec5d936cd5884f94e5ba2cbb16e9b5abc42c4a761899132935f8458f67f29c3b8bfb5a569326d6e9d)
(k 5 6 0xc510278ad4509024a96f4fae42056a24c9f5c8711dc95a7c4da056e9d)))
(br 140
(br 92
(k 5 8 0x49ce53516f2b14661c6c88946bb2220f6a77e96e0fa7da95468116e3d93b1474ebed469f)
(k 6 9 0xbf2ecb10655b962cd0a75b8ff05f29d02895d853bfd3761a947e8c326ea75bb14628935f852bf51b618931163da9d6e9d))
(br 116
(k 6 8 0xb91729d9772717e5d9864456b2917e5d8bf9b8bb2e44f9162ecd336ad4c39ec6c5a97e34d721fd864f5772b)
(br 125
(k 5 8 0xfd1294a929629295cc4428d7e12a50a9d8621d762641949d539ed8a28d731b)
(k 6 9 0x2e5291865b972fd0c509353986b97e8b979c742e68226c62a2c3156e7f2ed6a1724a9fd8618c5c8e27b53c6c5557216a9529c3152a1ed6a2dc7b53ae67b11)))))
(br 82
(br 187
(k 6 10 0x18a8dc4c7fa37190a346e2645dd230cb98ccd42ede24e94342d728c90f4d8c33149b42e9f250c510b8cadd160feb9518449fd8619d37372361767b7fa172b)
(br 92
(k 6 8 0x1194ac5a90a7e8a745dd33d12bb69258e842c6c69c943e902e99ed0446833ba4859eac444d253ba56f1)
(k 6 9 0x177251d28c88742e4a8f0ee448c54f874ad4c30b6c547c6c8d87ea3688cad8a272bb14eb711153b1495a6ac38c89e9871b4add2ff12b629274add21dc9b21e4af1)))
(k 4 5 0x25474ad4c51e64f45acadd234dfab9)))))))
(br 79
(br 105
(br 98
(k 6 9 0x8da3c4fd158f8a749636f313b8f9198588ca9d258db048884ec2cff60892a6492b063721237171822c2c1478c114e38c54528a78abc5e645c6094a7518252c96372b)
(br 96
(k 6 9 0x93a7449436a9e36e911b53a24808f346e3e46e4a9513a21693a76028cc849e8834e88112b258dc5c1538ca7aa70b579a553a1d28cac30b478a70da4ca56372b)
(k 6 10 0xfa80a743ad3a13b251f4898dcac22a75cade61c495a743ec6c2c5218da94186928892a28e88cace2eb9288fbccff1e7153ae0247c4aa4a9ec6c0a54fd4f3d8dc5c23cacc6e2a46c8f52cadd2b5)))
(br 117
(br 149
(br 92
(k 6 8 0x2d4cd3b4336229ebcc51d82182af9fcafa9e8629de67303ca3e222748d60a0e19b4127f2579853a4acd13f88bb56e93)
(k 6 9 0x334b72fc49de6b5304304b74991979a7417f11479252fe0e11e9312a7360d4c6099a51ca130428495a3afce655c92cfde71b07319ef35a97ef1))
(br 139
(k 6 8 0x236c12e45c87360953478b951c944e57227353608cd3046693a76a7ab951c642750b4f51960839c2d7307)
(br 144
(k 6 11 0x10b17e4d866a6c1cedebfa19438582059a4eae4c1085a1afe4f2509d334ed8d8b913b25286ed93c6460a36fb1822dd9a275253ed7307)
(k 6 8 0xa19e7250b5306022fcc192c9c2fd2a5c89d17e60a542459a5f89d9eae64a13abf304cd0e666ae451cfe331b))))
(br 121
(br 144
(k 6 8 0x2745092ab502d64e7dc053ac1107578b52dd071165890733d5ea192b3441d6a20ea320e95a5cfa2bc9aa8c496b23ed25499c4b74e91f16a2be4acf41d9ab9)
(br 154
(br 96
(k 5 8 0x1271cc8fa329d09ead50993ae42ae7322d4e2db2b18a5092a5ccf56a11b3d466131b)
(k 6 8 0x19f2510125446d16a167ad422aa70f64f495b362ab58d8f146d3f1e28dc555ec5146256cf57a7e3ed254248fcfc4f56a84b3e4e33c9e9ccada8e36b9))
(k 6 8 0x17207162c55e2af18a5c9254ea6e2e48a838c5516c578cfc678c14a925788c11ce6e4f4fb5043d926af0fd4753d609cd7327050d263a16f3f30682173272dc3066eaba3e9fb16b31b)))
(br 125
(br 81
(k 6 8 0x46c83a744a89d2552614b432329d90b04498fd4b5126083fd054a23292cfc92c9d1b9a849d0c1fd4a839f44494a4658283a7642b9)
(br 141
(k 5 6 0x1074fd8a7f062b05166318a838a7608a1c5c2fd2a5ccd59e73)
(k 6 9 0x28683c847e921608b983862c1d173f0275273f08324e7eb97e89d14b49b142434b49ae60e20c9b9cc23526b960abc3144087b9fae5fa1fc4ec8414d72242b94b846ae55e23d4339a4d8327)))
(br 133
(k 6 10 0x22a67866c6d15162cf4d9ccaba0e93a0c5c825d72e92dc629d28087392b064e16e2435383b1422ec525502c11172548d6093922f2d0ba4e8fab1a972183ae55e93)
(br 81
(br 144
(k 5 8 0x2fc83ae43e8b9294c13ba0e5fc944e884a24b9669db19)
(k 6 8 0x950feb9046d6d7e2548129582225072fc609633d67ba40fe35ae54a2558217e7d1da7117e9567c942259e27a956085ab3d15334f15f86091452d257335))
(k 5 8 0x892b276b3c12a6367d0c4a99a6285ac947696a92a547eae44f6869aba59e73)))))))
(br 74
(br 149
(br 105
(br 96
(k 5 7 0x52a3c5290f41d729308b52a5c498b946d4abb1297e91b23620ca67aa7)
(br 92
(k 5 8 0x121494559262ae4a5d0a533bf49694a574fd1872d4bba425d5641d2685096a1e78a4e0e7594a8f)
(br 90
(k 5 7 0x11b0998da24478ab585e62c5d31513258bac505214c82649d4d9bd624f46b2ed0307)
(br 93
(k 5 8 0x1e2a0a948511283855a3741237213c54a9911b7691b3c54ae9)
(k 6 9 0x1e6ab12290a944c8ab46dd2b11e6454eb4793222a29ce3613c4799fa5060e78a4d5e1128abcc44bf5561fa79aac456c28f46c19dfa47bc54ac5)))))
(br 97
(br 93
(k 6 9 0x2647b169284f71b14a46a367fb045096246d2d4fe226091431860cb4fd19f1b3b8e93f51146cfe1498dcd4525414a542fd2fd8c4458a3b50a4fd074c98321)
(br 75
(k 6 11 0x71484558e9444fd485727fcfc8b121839fa9d11a49e7a294b97eb04678b14e91f33d567f8ad99f113a4ad99e8fb05732d)
(k 6 10 0x237150fd53a4ec10a54793a1ed721fe5cc44c18788aac4265828aad4a524a87a9c4c90a8aa6e367f08a9fc9ab3d6a2931b5589ba434b060b3e3647c554a8b)))
(br 121
(k 6 8 0x2d41fb1b538733f51b57b045393f558f11e2a52ac93a2a45652225e29357b144b84bcfd562ac9fa423064e7ea4d5eb9)
(br 73
(br 93
(k 6 8 0x3b5111728510a4bc22abcff33bf42bcfa2bdfa2c65a4550733cff76ba441cfe1ec78c1c8e3fcce49cfd42cbe9915e2bb590ab6d9492d3f5fe45c7ebed72c1)
(k 6 9 0x2947dae5832718a5c9830f0f1838fd0e678c1d8a679075c890a2b4b49cb08de49e4a749730b60abc2bd8a274af41d115c8ae8e72927457ae582eb))
(br 137
(k 4 5 0xc517e539ec67a2243dd233c8ab1636ab)
(br 57
(k 6 10 0x6297260bec53bac508f6172af6088515ec15896d11b4b4fe3f55f631fa2831bb6ab2c125aeb4caec17e57aee2aab)
(k 6 10 0xc5172578a499caf5ab3e36ab0b54c9622e4b12d4c167bac7e876b3dd23ad324bd570af96c6d21608852647b14ec11726099e4c874b3d565d14e4ca2455972429d2564eb4cad686bb)))))))
(br 139
(br 131
(k 6 11 0x15e731728305c98b4b060ae65b0b57a4c49bacc312d8987eae5f6758529fc9ea86cf8da8c24a9e96a5c9fd4616a6b24c96c2d5ed30a0b04a39692d909e234ca34fd434ee36bb)
(br 141
(br 146
(k 6 8 0x7eb0454ce6cf0c15d9a63054629450eb2cf619dc3057633ce6294c133d4633cc1295862c4c169cf42867328d9ebf)
(k 6 8 0x33cc51535d953399465455961cf45a986162cf39889295464c8bf1cc897ed24225466189ab3c6099ea330e86e9))
(br 117
(k 6 8 0x293130af4090960cf444c46d4e7b110a35d9822ecab1568f0d35c9821fd76a33b85c98a8f304a334e7b25)
(br 105
(k 5 6 0x1130a352c9428d4a3c4a592bf430d12e90a728d3a2ed72c1)
(br 125
(k 6 10 0x14aa30c32ec8f28d4a67c94a1a029e85dcb424d3b2792b0490a2a30c810ce51aacb99fc4449d56618ab6289bcf525608ab5d844d2572fd)
(k 6 8 0x33c11ae996b054614a6099ea30a367aae4f1319e1cdfa21ecf748bf1254dd4357b052619e60c9424c7360d0d770b))))))
(br 131
(br 150
(k 6 11 0x3ec2e68f0b0d330e924968f1b126519e653c789732569d2c584fa528973ac3ecc32d49939aed1b3c6da2d4fb30d7343)
(k 6 7 0x1250e6bf236c3186b513238b142ec5dc7da685ae441936698fb678d33ad0b10a39bed263eca1c6d869d))
(br 146
(br 117
(k 5 7 0x274bb30428d8228d7228d767726c39873a184cc6c4ec9d46bf)
(k 6 9 0x3ec5a8d35cbcc76c6c698bf7da36799b4136bb30d32798c323646d36bb51a9428e36274772369b79b3c146b92b252c6e5a24ca330c58b4d3ac1))
(br 128
(k 4 6 0xeb3ec3fcb99687db0d3ac11825c8d349d86f3)
(k 6 10 0x34c6194628cc3274ed9f8a3678c360c6c5a98227eab46d8630d72f309362949554eb2aa75a642da9362b065e316222e5e60e233cbb4dd243993f61b1636fb))))))
(br 139
(br 64
(br 105
(k 6 9 0xa509ca4f13518a341e02b523220dd213b1913ae953b04126af2aca77e8eb1d6ab25644a0ebb4c84f6a68da9d82c5083abd26558c15386090a43aec428ceab52843a9546b9)
(br 81
(br 117
(k 5 7 0x3342358250cf449d42304e325125769496693d93ae4275823b57254d9f19)
(k 6 8 0x2e4c133c529822bd9f271825f949678b913ac10ca5257ecf928a14947119f433f60f1b0b98391b16abb334769fa66ae5121fa3fae4bb529192e582fb))
(br 93
(br 76
(k 5 7 0x891f63f6a61d7539288d9fcfd9ea8485c0433a36294c125692baea6c5)
(k 6 9 0x33d26b911541ec6a11272736341a9427e679fc8da866320e73508cf0631cd4249c1d7285112106a52a6a762841a34a729572c1))
(br 85
(k 6 9 0x19eaf21e4594c27e8abf58a1134ad5ee96799c2171557a3c272c5226b5478b988bac678a12e447b145245ac953da9b3cc617213da1a349d74b3ce71b)
(k 6 10 0x2e48ab158218a5cce54b83abc498a71268dafd16305130fd6788d60a0c6693267a2a52e0e2e4c560a4d5efb0b909347a36c523220c9362b054e44c62a0e3149ba35828308d5c90762a4d5eeb)))))
(br 98
(k 6 9 0x274af1e24e986558c352bf48d8a524d3ac108394ac38d8c34e8eb46d569913214aa726a4054b0b5588aa0e52c6d868f)
(br 96
(k 6 7 0x1468d14661a947314223452b0dd22d4a592c6c4c90b52a3c34d1b618928d374a324f51869a954e9d)
(br 90
(k 5 7 0x52a8cc31d28d2262fc55a254644c749431b61cd483a270b07f51956d3)
(k 6 8 0x11e892262accf51a8485a7e11aa38dafc26b1b24d1a22507236cf4e83fc4c2f8a33fb4c3a4fd678893a4ff1b52b0c0cf55a154a1258da154210b52a0ea127a80a2532bb)))))
(br 98
(k 6 8 0xc14945bcac405255b82754b5360c2c7587b888a560875a4e5efb0c13989d0fea561c6c528993892d33461a764a42e0307)
(br 128
(k 5 7 0x1072dcc130c41da6798a33cdf62ae16b51863ad7e3ac87b4c5fc2c52bed829d)
(br 146
(br 80
(k 5 7 0x1e6a51867d18261a74ed21633c998d84cabe0e06326d9f1b518a333c8394a67abde6cd)
(k 6 9 0x1767699aa52742bcb71d6ab66879a0e67b356a2fc5656f0717eeb186c125646461cd63685b3d3a7120e20e75add3a1a6bb30d4a7d))
(k 6 9 0x186993cd0b0cd79bec2741c4a526536cda4c1c1571b6689bb0446d76619f4256ff5bbb45ba0e8db354a33c83afc5390920e75b34e2b72168d8a752b053b19)))))))))))
(br 126
(br 129
(br 95
(br 154
(br 103
(k 5 7 0xa5a3ca38bc042e53e1c4b94e8bb56c948a8b92a29d8b9434fe36fb)
(br 94
(k 4 7 0x8b3ed1b0c38d846e6e7fa2e173126223e0315)
(k 6 11 0x11d46c8ba249490e2a4a113ead3a8c32368b46cc42a44fab4a13a89b99d3f26e7f8ff339468b1871b469931511a5093a56849c5d1b5185cab4519428d5d89d27c8095ac909d339468da3516c124af9)))
(br 146
(br 124
(k 5 8 0xbd25424d164d85d26576a11461ac78a4d6b2532b458f15dab45867e4d91d9592b45c78c76969d)
(br 94
(k 5 9 0x46c8092238a3d3e2831d2453156899c1ccf4ea2c8593f42d6e9b)
(k 6 9 0x1cd4256946932dc4986d4f84fab436a84608da9d3ac748d93a3052a2625d948cf3048398267a2c459467893a9f1764d9265b93a6d8ea64488ad67982314a12b41f58267a7692c9)))
(br 138
(k 6 9 0x8b5e8fb88ccd2b3fca0c6c98a82142519767e15222c9350974235521d48d509ce932922e146912845194b55d173345e5208b5b926753e4c92f68337)
(br 98
(k 6 8 0x4643e67a22cc32369998c441834995a661069946e631d13a5493217a4c5325ba2c50a4cba4cc83b0c60bece729)
(br 74
(k 6 11 0x8ba365ed04f910733e362929ebec6797651c6d0b2eca44f89321c5d1d44da34994492b7c9824f48dcc59f11)
(br 66
(k 5 9 0x41e831915267c447897283878cfe3280c74142549d4cf2663a0fb9f8998daa6222dc8ebfd7b31)
(k 6 10 0x46c3e53146c447ca0e152cf1164daf49998a031d2524769274a020fa9d11da4ab499c1ccf8c8f9237410c12f683191314dd5b11049986711ff499584c97c83266a79c66280c76aa75)))))))
(br 102
(br 93
(br 141
(k 4 6 0x5d23a9a915a0a248abfc2254a25546cf)
(k 6 11 0x5ec647fc55172525cc9c9d8f94c69e1e2cf8b88c90733e4b3b29f2baba2a1f4fb2529926b17b199c2e59e19ef12568cbfe9e1ff1d44d44928509765220f174cde24647ccadfe8b))
(br 91
(br 69
(k 6 10 0x7f96cc911d46676858ff99a0c3fe5646cff9d97a23295c5652a70a58c9318e899a97298abbc88a324cc3e89b1d4bd4495b418acdc409924c97a565413c54b25)
(k 6 10 0xa584ccc6160f29f9f41ce52a72627c9129995a4c4fe9629c4fa0c899d8a78da8c8e93742e6227e8a94b4913f3714a8abbe821df1b18b2953907324992f4aca82a54fe4a9b))
(br 92
(k 5 7 0x92c7535444a712953a7e52cfb67a4c27e7e44a0ea3)
(br 94
(k 6 9 0x890428f66126e232cf8d9fe7145a9c3988aa3c22aefa0c6d1246d297486f324a0a96323249f0c240a964a9b)
(k 6 8 0x1264dd1628e9e65146ff25241ca4a9483a7e4af10f92a532223374954a1fc8b08146c8f45aa53e444f92224ad177ca4c3d9f29910645a2e4ca954ec5)))))
(br 116
(br 94
(k 6 10 0x1254d4a52367f9fc98c2c8c92b20e4ab72368ca9c4c507948a73be3622ca78c88dcc442d168d8a9d053aa592a6c8c84ac1e5221f31465fe1df4149636bb14a26c52cae3629e324a60ec3)
(br 82
(br 154
(k 5 8 0x69947171a64551b4594e24ca322e2ec122a224ff8daec46e2ec3)
(k 6 8 0x24ab922a1964ac123678aec5d9363050e2ed330b0655193d0cb256091b61c5c92840c645193f2560885c94f1232ff1df1b5d91746d8741))
(k 6 8 0xc324a8daec285864fd722e5820c38da2eb91378aa3627c47a8e2ec146cd44953a2b5766188d5c88ca04539745ba4a1d52a296a3469cd8329)))
(br 81
(br 96
(br 74
(k 6 10 0xcb25236f309bc551713f1b52d0433c9f92be47fa6e8d9018bcd46787f99f1b39ca48d9312292946cb63ee6f11)
(br 82
(k 6 9 0x594e87d9165947c04445418c877195412b2a0d3e4a7d08f9288f27e6e4d5dead11d45e9679a6a40919778613ec929ad3eb9)
(k 6 10 0x155111aa994409f315113350c98c9018e9290ee2cc74c9027c1d193ea044799e4fbe64a0ee324cb259aa747c88f3fd263ec21dfe8b468a733cff6483a9f645a3c8e9929d2e53ead)))
(br 92
(k 6 9 0x8dcd4a89264e883a050b1d1f68da7f11078cd6360fb3b1864c666f38e8fb8887dcfc9ea3a92a6a511e43f9962ea5)
(br 93
(k 5 7 0x14f50c8acec67a527fccc9d8892962e2b48ba559e7fd442554a4c5127f9de494ad0ca952259f1b)
(k 6 9 0x22e2951653c644ebec3f99e4e84fbe44fa95e3250a78c91d456020fea192adc4051a548a723cff509254650733c92be53a081282f13ec9447c054a3fd292741fd4a4f59e83c6d2ac3))))
(br 74
(br 94
(br 172
(k 5 7 0x8bc05154a48a88926c4fc1e3731176176a519ea7328bb27e0e41c8d9ec8da953725)
(k 6 8 0x4941743054e6f0de4da964b4112b53853cac9b39ca42964a0af3109b468cb019a88dcc4304a5538a54dc968229c4c54e4d9ce534b))
(br 93
(br 68
(k 5 7 0xf91fe4c88abfd1b52d048d8ff46cf12367b110c643a2e46d9e2e446c6eb335)
(k 6 10 0x505110f67f99f35043a2e45d9f3519f115c89ac9517445e210e3acc52b7fd3c92925a0859948850f146d4a2a48da94cb35ac8cf1f288a52591f285152509173fd1b52cd67a5d))
(br 97
(k 6 9 0x45c7dca43fe532b07d9cc5d9ea571b1294593a2571513f2fcc507222cf8daa4609021828d94a22b90b609788ae495bfe9e222b93fcaca22a0c6cbaa5)
(k 6 8 0x2644c8978888ba7c997ca9c8d9e24c4f17c8f188a943a91a1fe9712645da69f528f912669a041ac9e99116799fe34c8b8da954ec1125798fb45e6a94a22b9))))
(br 67
(br 158
(k 6 9 0x1f29d09aa850aa908b24d5a46445d4c27cd645cdc45c6d4ac1085548f13fd5a0ba44c6d4abb08ba366a19467a628588829e37350d65dc5c8dc454ab9)
(br 172
(k 6 8 0x3043ee36bd26a2ed4a8ac0429e7d0ca8daed4a136710fb33d4e655ec942345e8c34e9966a09f83af64a26246d9e4bcd5114289c8659ac5c5d8d32ee9e83c954ab9)
(k 6 11 0x4552913e1e2a5454f945c940659ac0531107459a7255289322d5ac126a9490240552c32369287fa2d5a065539372580af430c53e0317069a969e56c966a49652b9)))
(br 60
(br 158
(k 6 11 0x274c11177c898be532c511a62ab456892be53a174959254dbe58ab70a762a22b908dbcd4e46c7993f376081e6a79b9fe8b20c9b5b83f8815399f1b3fc9d618f311b79c4572a5)
(br 146
(k 6 10 0x1163ba6c78a7c324a52654ec513252847ab53ec11024ac651dc4ca6d4ac310227d4ab912924e3a0c98a9f25296c734dadc11ead2e53e1f6c315a2b4c27da2d4ebd)
(k 6 10 0x56b247fa954107f973499589dae6031d12b4dc8abbc3b9727dd258b290ad15abd8a8f115a5b9865ebfc4f9131b23630e3ab9528f911b79a948ea362dcee9918630c8b53af58b31)))
(k 6 8 0x30419532c52ec26622265763e49ba3582ad08d9a84091aa727e22b908ca2e222029d6191b5d89ac5c9bc4572222b927537083368ee4dd1b459744653a27679cdd1b45a7d82a5))))))))
(br 124
(br 121
(br 139
(br 146
(k 5 7 0x55a2c55b4c939419eabc4ad5ec908155891284f152b0c2ae82071a5a56c2bd)
(k 6 8 0x45422ca356878956ad5282bf1593cad2b491861592e94a9560cf4958f15783c55e4f54f2b6994b2972b45852dded32bd56c5))
(br 136
(k 5 7 0x131136315e2315571f18a9b9e24a84b8f157916ad08b9b8af78b159b2b)
(k 6 9 0xef4969612abd33557270ab93864bc42bde255c9e4a051ab59262bc63e1c5351690baa1628c34a93366ca42e94a61852b14ad64bc65715)))
(br 105
(br 149
(k 6 9 0x10745c3e98a45d4a9888a9f44ca2e55a9487a2ec53ccf42ecb72f5122dcfa252b72ed421e2a52ec8babc948f18ba9d8b2f0ce1765d838bb0ba2ec9339ca61e0af5d95153cbc206da52cf62e95)
(br 131
(k 5 7 0x304f122e6097a5ba2c314a19790e3fd2abb1422658a8b8bd0a15ba745bbc64b4b)
(k 6 6 0x5245dcf488a3ac529652d8a88cc454d299e844aac5d98b3b98c3c4bd8a2ecc125ec59e8f1147614f4298c151d2e4b17)))
(br 97
(br 149
(k 6 8 0x2da38b15251422948bc9443cf2a762cf42a4a12764ebf0bd4b9762745053d87a22ff2e8bb182a7116a910a389113daac8b93d87a74e695)
(k 6 9 0x43b14952dc3b8774aa8c4294a21d8a1754f4acc41dd472524a2ecab2dc5092aa38fcf4252952929e99f1729e679e325458c52557707))
(br 149
(br 74
(k 6 9 0x204f13fc45c99789567fa2426478c5c1554257ca4ba2ac33c5d12930673a90f948a18b8ed45d1a5e88ba1e8fca46690f98bc488bfd32116969ec222998f99d5673)
(br 102
(k 5 6 0x3fcf116e3c5321fe8b5587121e9945d26ad078c5d2614eab22ef15287120440ca488bfd32c5)
(k 6 9 0x18a568ab52ccc224b18e2a1117496a61336d1fea7b18ef4945095e7149b14bb2f050bb4c64c88918a73558a114222d32c520e7fab526bf)))
(br 131
(k 4 6 0x254c515a50c944f52d8f8cf92bc4ff)
(br 146
(k 3 4 0x109559e31f)
(k 6 11 0xa196f0f1494c652044a9693177891d7fbbc9e8a308762943390186b29e99d2a730a65b88493d46895585255a6314643850c246741d4c6686351a7aef7f96321c5295a6293d4552a674b5e31f)))))))
(br 94
(br 105
(br 151
(br 92
(k 4 5 0x16e579194bd442956e4252f31)
(br 86
(k 5 6 0x2732915e4dc6c324d64d8c14c516ff23641d224ac8dd4e6222d828f)
(k 6 9 0x15e54d4b1926241d152a3254c4e29b115579515054a1365da96628903fcd6972ec4950e9b5286f45d5357b145247fa373152917494a0c1d5e95)))
(br 74
(br 172
(k 6 10 0x2ee622248f41e670f13b3d9354951579a0f1f0ab3388faade62ee0f1704da24a5305158f8ab26cbb2669f98830a944fb064a2a69fd0435c5e0f1b)
(br 165
(k 6 10 0x92c2d1f13f1b41c8f88f27c73988c19291b183250f71f41c776f11f858a54c42653e61b063683cb48fc048a941528bb60a0f17)
(k 5 8 0x41c3fe6283860a7e4b0b1414a6570f252a088f1e683a563b98a03152825060f17)))
(br 67
(k 6 9 0x92c2c2e4899889f3bd3f92c6c858c5a0c1c85c04294b992a0283c5c80972315298388ac0460c95078b852a2427e4a27ddec524a61ae63759)
(k 6 9 0x11522a13f15a4827ce29bc5662ad0a598ae441d1f42d2e11e4bca54111f3155b1423c4eae56e23d5613155ab53f25))))
(br 97
(br 116
(k 6 8 0x47c52c5c45977070ff2ec975594949495528975ccac4652b496ca29c29c8fa0a94ba29ccf304e71b)
(br 74
(k 6 9 0x4ad01177251154b9293fd774f1019288dd6662202659a88da2c529fc87a3e97156bb9689d22e87aac92a568397f1ba097423e8d8cf8b99460a632b5388fa1e46d7f314555673)
(br 95
(k 5 7 0x3147126273266314718da2c4291541c45a373162a02a91354fd2254847c6d3ab9)
(br 151
(k 6 7 0x26260a9c46531539c483936a9c0421d522ec97538ff46c4b9169d52b144e91e1cd4e3ec4ecad2eb9)
(k 6 8 0x274a592ae422f61929f61fd1529497958b912eab256a798b143b5414d636454c18b8b947d1741cfb13141d8a4c5075cc6eb287)))))
(br 121
(br 102
(k 5 7 0x27eab26e2dc9f8da242bc9f8d9254c5569504d637315592e4955eb9)
(br 74
(k 6 9 0x25c9ac2d090ab4054a22d831711612280a633524f4107da264e8fd65571513107322e934b9a8a727ca4a6289306824dd1f11545a3f491173114a67c96b31b)
(k 6 9 0x4548ad24b9055d262ac50ab8aa373113139855cfd1725095c6c2628c93e368b539192e4526331b1498ca2d5e11239c6d372f)))
(br 93
(br 57
(k 6 8 0x2a4af26ca71125591b53a1c4c4e214f3144b3453885a368933d36194cf4cba46091b1358db04ca202cf16d5663646e12c15792b23e5f1fe894555695)
(br 65
(k 6 8 0x45c9ac7d193ec8fa4b0b19a3052a4650742dd32912a4659a2630b7488fa16e944aac4c5d226283ba666ff)
(br 153
(k 6 9 0x11541c234e244b342052e4c4c129c7145853c6cff262ab44ba412e812328d5387fa1c42ba55a11f4ba2aab4a843840a346553c6c1952d74bfc8d8ff74aad1263)
(k 6 8 0x3a4cd141449830f3ec56982254ba2629ac2477d05131b1291131b2add2204a70a78da259a04a975f7291094499a74aac2252a2259a1748974c6cc743))))
(br 125
(br 57
(k 6 10 0x1358ba324dd2b8aabc60892b3e163352f8c817e712249545a3e2b3315e4550955c9c29295b18ab29e6229caf6088c9c4892544bd35668acd25314aa6d9f1b)
(k 6 10 0xaf25c4048aab57e4bccd578bf23d3e3349fa2abf55ccc5592e19a5fa5e27e0f3309567a7e9786788f44a9d9b1b4598c24e9711260a168ba2a83abd2a49455c542e676a0c659a83))
(br 133
(br 85
(k 6 10 0x43c988c3431d32b1671e42154ae93361e1fe5fcc5164d4524b998852cc5d280ccd2e5313174874a951557874d5c8accc225d30f45a0c4962a08b9a8953a5da9f266ff26a95c3e6273)
(k 5 8 0x9f0671fdd266c3c971d23344a6a6e987a0c237316684266acf21e8dcc5d273))
(br 57
(k 5 9 0x504ff2832b1daa0bbca0d4c12a44c24edb78ed8f94f3514e24abf388bf448a0a252b15)
(k 6 7 0x1ed31294578af74a241c51511e4fcc59a214897498c5f99a2fc4fb366223c6b19a7494d4a17ead2546697e718a81c50a54ba51333))))))))
(br 119
(br 105
(br 96
(br 93
(k 4 5 0x8ba529518a4aa6445d727fa36a5)
(k 6 9 0xad2224ad3b8ca9446d113581967a9d64888ae51b52a9c8ba2a23210ea58aa2e661ff1547d17a593324aa5089a5a6636a3117a59199d8953a65603b14c5bb798473266294c5a5c56369f))
(br 92
(k 6 7 0x2569314e424a755c444b862a9e7e8111d4292a25d171124bc24a793b4b912a79aa344ee3a464a32ee664d51d10f1153853de3354462ea5)
(br 98
(k 6 9 0x44c6c8a881559332914240c74559329790f1115e25d4ec904c6771b45eb24c63a4550f45c408449ac7b2ad2b1ba084b97645cf622a5)
(k 6 11 0x224a513d528a592ab423662252a0c5446933314a855bb44ba65d24a5413c43b5564cba55a156891123c4bb2f08aa2e8dcf525a0a629512b55822c7de28dba54abb))))
(br 121
(br 100
(k 6 12 0x16e67894c467e8b25c5299aaf0e63355e13d2e91227a9c679cc852a45b99ecd458732a46794a44b35371b)
(br 92
(k 6 9 0x5b53d234c5142428a166866c251719b1b46cd44252e4999a1948551c7446e7a1f4fb4a8b751c44465114b899add46a5)
(br 96
(k 6 9 0x4d44456f3714b538955796f290a11cd4e578950893156e53d2c978b729696296b31545c6c8888b9a8a12b43a8ba408e6959488bcd53a4f44ad642866b550ea52d24284954cd2e36a3)
(k 6 8 0x2966715095409432914226b3f2250252c6c4c444d0636b7039ade3616f1b16e4ad57159488d96e57b363a46c87083578af27e8b55a562245455a631b19b1d25a9ec454ac5))))
(br 125
(br 81
(k 6 8 0x14b4145c4b84bc9d561568907f19956a58daec3366a465da26a894c53f889194454ab9084a548d2065208a40a3446e12958888c93726637412371145d4ac1)
(br 93
(k 6 8 0xc5264a518231652234a524d722945d8dcbc8b9115c884d0d561824996c22b4f989c65254c46a24a5935b1aa6738da5445d724d498a64cf29636cd)
(k 6 8 0x22c9f94aaf1298a894aae361573f46e22c50e61114bcbd26b911946d15998a51114255e9541b044588b8d98a5c91710250cd42963646d1540d055ecd)))
(br 93
(br 141
(br 57
(k 6 10 0x4d542548ed4aa345498a444ed4aaac369526287b2245f4aa644688d3b6962344c5da25682abb1c5428c8ba551a27ac525532c104ab35465589ebb552cf)
(br 68
(k 6 8 0x469325289aa82a533686530a0a55563348494e88a551a12a88cf53152532632228e917a088e9d44ca2ea0a969210252d24408cacf2ae6aa3)
(k 6 10 0xb93143a9324cd4ae913352b34678671fc7752a8c234990f150666a5298ab29c9913152499669d2a113d469320ef4355a54c62626514a774f5465d)))
(br 153
(br 103
(k 4 6 0x425191524a95b2910949ae458d4af1)
(br 82
(k 4 6 0x45cf123aff0a34d62e8c851bc62b63)
(k 6 9 0xa32129315a3fd8a9908ba128d9a8f18ea242163a768a92856e28c9546851c75094ccc47499a9e867519295b9494c445bc450a3256ca51b1509528c4a9472946932c1)))
(k 6 8 0x1e2990e95c9e2a52ac4b912608c1a19353b44ac4515b198c1c53212b11b1a2a12a8d2658273052c4515b182dc4494c552a14b192530f1e294c55d22531914b172530f4559a93)))
(br 81
(k 6 9 0x9f9ec8b932890d6a51153e89944adc255da4494ab908194a224f50908915b099ad241cd159accd1a21d251595062b3324a458971752889284aaa4a9ea5532c1)
(k 5 7 0x9ac5d093b4e6b915e264aca54c61528ad04e6c5))))))
(br 139
(br 82
(br 79
(k 6 8 0x2e42e52649d06fb15e5649eb04cd45bcc5c8c10d6b97d8409ac56b244ab04928f2b98da8c28d5a628a73149527429c6d82d3)
(br 74
(br 68
(k 5 7 0x156c5146b922a9691b202f12ae8228e220f133b4c7da8e6abb)
(br 167
(k 5 8 0x578c185a4c3c55ef31727da8c23d46c308328d7278aec40843aed7207e43aede2d3)
(br 46
(k 6 10 0x3c43cca330cbbb0c05490a4a7b1b2e5822aca330c5caee0234c8fa0ebb78d64a1a5a172f311b3f916c32ee7b11041a2caf559a6608d325683bc4ab5d8ab46d8741)
(k 6 9 0x25f255dd44929019ed6424c8da8cc33ce7b110b9498b9798835d8651d45da0c77518bb698a323d87351265d8c12ed4623c9ec6d2b61837cada741))))
(br 84
(k 6 9 0x156519865dc6461ba428d770108b6197623c41aed0e24c47aad9ac50e961956106875d88dced46b9)
(br 64
(br 68
(k 5 6 0x1e6af34c57aac0fed35ca8c80843a0cce19c80a1ccf1fd46bb)
(br 156
(k 6 8 0x579a633556c50852ada63ec558d63fb4d46b908b0be3fb4dd21f725404b951b0c494c5668d34387d2e546bb)
(k 6 9 0x20c11f4162aac62972d3106bb1423388b74b0c80972a3045a9da62e54611e5ca8d861a68728d774f)))
(br 97
(k 6 10 0x4ce93190328eef123e9625e47d2d0f9585d8dc943f90f25e87a3e670112b22aa0a3a9accde217636e9)
(k 6 9 0x10b46ca4a4af30f16991b23cf15188f12566c6c4950179bc55ec91a6478d31252791ea3a58519a73746e2ac10af7d9e61e7373c5a621f4b21c79b3556c5099b348778a36bb))))))
(br 138
(br 79
(k 6 8 0x558c926ec151bec3c58a60bcc798bf222c55593d4944d57e235822b5934951c6c5698a28d1d46d82d3)
(br 84
(br 97
(k 5 7 0xab3ec468ab509066717e9ea0e7985f256568b2561f495a483e92a8b2867b1b)
(k 6 9 0x20c2bd92f318a3347494166c2cfb57a4c29246c6d7ea327a2b29ec44cd4758a28cad94652ce71b5faac83a5612a8da48a3558672932b7893d11d46d2636bb))
(br 74
(k 6 10 0x142c1142c32ac958a32bcbba78c12e848b066a810a3608d22ad9a1072fe92731d241d2bb0d3e528d2821748d9ec442ad7e1424cd2b78d2576ed)
(br 64
(k 6 9 0x4055ec91d251b044bccd498c33254e55b144f54955851b35922bc66a3aab62846ce621d568522c5391d2351ea3618b1a8c38b3576a1)
(br 86
(k 5 7 0x1115faac2ad7eed1825fa728d0ea9c8fb28cd39b95b525598d9e2c9)
(k 6 9 0x3c43159291234608f162879b15923251aa719260a8cab156a49493b4609866697f3526a335072fe932946866c9428df669cdca4c6d92a1))))))
(br 96
(br 74
(br 136
(k 3 5 0x11b7d88d5dcf501)
(br 154
(k 5 7 0x958af28cbba08bb28cca810bb95a0234c8dba61215ef334cc306395aed728d)
(k 6 9 0x495090bb28d0214628cb74b49c2ba12bb498fb22cd31f6799a6931f6a309347e929eaecba212932b29ea4a991264f4e9579465ca349e925a08b93c8a346a04e729)))
(k 6 10 0x4ec7499146568d3aeb247307351a043ed46698d356a7c7494234d3e404698898dba54614ef314ed3172c32fc69a36a34e8d313746d2cbb14669a7d5b350bb4093ec5))
(br 103
(br 74
(k 6 11 0x6f0b92acbb30ce6810e68d1725d9745192d0cb255d8bb1cd2d2a3257dbb44f5f7110584f174d0ce65182e68673858b1abc39c6df62865d1d4815d846ae58735)
(k 6 10 0xc34e87dbb451b253e2e49d172ed32503251921869d9285197e8d146c9808235865dcbc236363f976bf08d55b35725693308d244e74315aa30af46c2c2368d54b0dd335))
(br 131
(br 98
(k 5 7 0x7da4c0be5faa516c3142205322bcbf49aec2657627a4aa4d5ed3)
(k 6 12 0x2fc5fa4ca334c39952c312b4cd43498a140963a78932eaee52078abd2651ae4bf29296a7abb76a5457852ddab932427d931b518a5a4d7617e9fc6d8630c99325a725))
(br 68
(k 6 10 0x768bb2e6229509328c51a36ab5f8a36484a99a932ac13d56a35c8a312b5ca4ca1906498f146d468d5d8c92fc798a3559a67dae67f351a620c3255e937d89eab3115591d0995d88d9e73d55c46b6c5)
(k 6 10 0x9f1060cd21516bf0596293566abd26fb088b1556314c9116cd57bcc4444fb258a0baab5cb4c7d88147535928a12a5d2c3)))))))
(br 84
(br 149
(br 97
(k 6 9 0x46c19e1e930f12e67e43d194ea5c508f146d8a8b0e63f9152670745afc14b1ba08719482fa6417ca54cd8c4b9c6229522a1c4f1156b98e89b22a52aac98a924a93538a2e36e9)
(br 93
(k 6 10 0xaf22c508579c58a5ca4c3b5113182fcc5322244ca223b62a7355888cc476c5419caf94c1d262654a951723fc3b60eb9319314c88b1117d9163b62a7355afc8e9322e5157683ed24952e54ae9)
(br 121
(k 6 9 0x9357b14b914a5ca542ae7e45488cfd164a515173115788f27c57a6c989cc112b79f91e15d5e4fa2e36cd)
(br 85
(k 6 8 0x4a498c44a51da74ae487a7e4588aa164fe22fb5786322c5793f45ccc8a9ce36cd0222718aa2e6611199becaba8e51df676c54e6bf)
(k 5 7 0x43c4a46292a9966a4c266af6697e15e8db34bf4d8af3145ca544551157b3526fb)))))
(br 159
(br 125
(br 141
(k 5 7 0x9b17e33d9aab18a4d956630cf45867a2d9af319e2625d3fb0c538fe2ad7e64972a3)
(k 6 8 0x9d14a42bb42fd3a55d052928230cbf17ea394866bcc5fa8d571517e4a98a3366e25e66b15022fc3ce66c55592f3347f15649abc66a8d7311))
(br 121
(k 5 7 0x30d1113222ca3999871b0ab30d2a30c52ae54626c4caad9b1f25f01)
(br 97
(k 5 9 0x8cc3d1f0ed5052983a2c8c8a5b289aa82e941c509e288cf45b683194c4bb1b)
(k 6 9 0x294955cbb421e7a3b97e448b918e8614238afcc526eb929ccc3e91233c4aaad4112a995f8ad2aa52c659214b3312a52bb572a3))))
(br 141
(br 152
(k 4 5 0x2eca712f5d92f67bec4a867ae51ac3)
(k 6 10 0x2e4bb115a4972a31465da9c51bb42e59ec30bf55821cab66cf466d262a2e54a173494459efb0bb558bf2ee2a2ed4a17281266235da2e46540d84f167847d56a5081b093d78b3d86e9))
(k 6 9 0x11533ca533c7c80a3ec30a344515808b930e3ef31e6406660ab57ba5da3a45fc05170b19e988bf3364e0bf809733388805147afe668b09ea9e8f99abe2afb))))
(br 79
(br 154
(br 95
(k 5 7 0x4cd164451551bec0958a8b967aace62628aaac0e2c992b3d471b)
(br 92
(k 6 8 0x66b3c67abc788895585295b2528a8c3b4cf2bc84a669755c2c3052a254cd8d91f4ac3364f094b892b355e46c66a370951bcc49e1688a3646d46fb)
(br 96
(k 6 9 0x3a41c6929bab49515b2542c254e9858957f8ad075a5ab295212928a553ba636d312a254e624f014e8a12b44695a50cf450a96aca5636f3)
(k 5 8 0x4942add292c2c449431b0fb51851bec22d0e669a651c6d5ac9))))
(br 105
(k 4 7 0x1831d08a9f4a588cf49511585982e9)
(br 121
(k 5 7 0x314b988cf415e55b14b988a5414952cdcb98e8ad314952e622cd)
(k 6 11 0x66a4c8d95e444956293d03aa4d4a4ad0511609721da889cd7efb1114a9113b48ea22af6691d0af12e734a99b116284462b331da8a9cd7eab))))
(br 136
(k 6 10 0x9b15e2bd7e7da4c4c81ce625ca34c61323d05d608ff3c4ea5b1823aa3526bb262488fb5c8bb2fd122bcbb4986297246c2fccd7f3139aac2bd562bd8266972f3032975825c8f3528731c556c3)
(br 118
(k 6 8 0x1cc8aa1655afc988a58792f2963610b58d42738382851b2921ef18aaec4c51539972176a11fe47a94ea45420e715093a739490f45556c3)
(br 148
(br 46
(k 5 7 0x2fcf30c157a4c57972d30a12e4c6498c14caec87a3e8a897629724557eab)
(k 6 10 0x126bb12661c3c2ecaf30cea334c146c548aa0e2bd8230532049db582af06299e628aaacea07b47e62bb20ebf11541d7657b341557657b0430cfb8390b60ae51a73))
(br 154
(k 6 9 0xc1172ab0f360a2ac30a7989315f845cc5862ac5387355aec8aabd9a30d72186b960a342ec60b4c8db0cea2ec33972d330d5642c98c6de6a5)
(k 5 8 0x78860b0dff0f10715ec139855bfd12304bb1b262838f360c2c858ff5d95642d0f46da646d86a5))))))))))))
(br 118
(br 131
(br 104
(br 97
(k 6 8 0x11f2b2262c4a9959f6971334fcd64a5f6a30549c50f9595b21c710858ca76668b0b147874a9433dd2a94588f11b3f33d471b)
(br 117
(k 6 8 0x1c63296a2aa308327e16bd28646a16232a352919b287b216930f266a7ca392ae48ca528e8a325278a565a09f99c2e4a0f14faa62abf)
(br 81
(k 6 8 0x10e5bc948c93b2de4b331162e4f19d8b915e1ed7ef1a5cb45b8b794c54948b9216322c4bf11952ae65a4a62afb1255888cc94a55c84752938cfd6f1b)
(k 5 9 0x22eaf222216328d8af1625c90b57a369511e8d972a5968bd043aa666bf15e8324e2afb))))
(br 124
(br 93
(k 6 9 0x10921e84ab45456d87850eab2384a552501c65b5191bfc24cb2aab3348d5a4b4aaa5a7125aa905d4987139cac21e7a5253196c8d2a2de4af1)
(k 5 7 0x4246496f3317e5e95e16257a34a999bec548fb9f85ba2e660859ea8454a561ec3))
(br 139
(br 93
(k 6 10 0x1252a2a190e29ea4c56c69524a5a896d253f545434a9c438a4a2a2a198c57943679cc294fe50d9ea34ac6c4a84ce92a98a8254fe8715a509c64af114a92843ad5524952ab9)
(br 81
(k 6 11 0xb52fc1c6365ca7c1925abc492ae5d611a38ad517491d250a4a6492524acd589155f8a15a9192d5255ca043ad1b92a5aa192d4551a951f625a9ea54b98d8255933d455d6a9)
(k 5 8 0x15e5fa2c4588ac2d5e930955a9152b4b56497a49572106812a4bd2e55eeb)))
(br 94
(br 97
(k 4 6 0x5289722d3b190b187838cad769b1558ca2aa9)
(br 93
(k 5 7 0x4a91938cfc7489156895a6d2a2a45aa64952569b38ca4233499193b48d334fd06ff)
(k 6 10 0x46454e669fabc45616089a495a428e3338ca2c858464e24a52a92d4e369b13a2b49549431a7c92a26b7125a9a6e3642d4320d722bca92a69b0e25cade52eb)))
(br 149
(br 84
(k 6 10 0x54c9ebc475976b915a2b4b95a91b17661a662ecc38dd552b29186898f14a9d224cbb5ccb45c9d644cc38dc748d949788a117649ab65315)
(br 74
(k 6 10 0xb9398632be3aa52735fbac2168b5f972932367592e5f9621cd6a9b21e4592d4552ec315a4d8994a4949e3110cf4dc56c63fc495326791149bc44991b49515508c35aca4e23fe16bb)
(k 5 8 0x1624557e5cbec3c55a5a9622d4b7668f15f89318d72eb)))
(k 6 11 0x324b92328aa5212aa30e243a528b8db0c12d5cc451916b291497f9e3159984a5467122a94a1e36bb222294858c8c3504a4bfc142a32fec3298abec5c87893b558ca522763aeb))))))
(br 124
(br 146
(br 137
(br 147
(k 5 6 0x2dc78a8cab16e55b4c0c67b78956af16e5185fa8c8e504b7d64ba264bd146cf2aeca9d)
(k 6 9 0xf15f8ef8aa8c558bf4ea2a1fc6897eb7788ef2dd5f4b16e30ccf3bc55add463bc55add5f3317a52c9d5fa6a15f4b253153c56eeb11e28cb0a153a558ab90850a3cab8a85191ec30ee68adde2d3))
(k 6 11 0x3ac759762b55661875bc5472717a5dbbc75adc93a46d312726493ab4b77593349d86127559e2951e2ad5d8a52c5a711032547277d93f3bc55c9d7628dd6078a5490a85769928da717))
(br 136
(br 104
(k 5 7 0xb145c8997e9905fcadd64cdf68f0a5619a7370ea8a9334552d49d2a1a6c32dd4aab)
(k 6 10 0x15634d86a50ab3ed9a1f6af226a30ab669e2eb5f851aa5860671ee56ab3c576950c32ec938bb336123bd2796aad2b31093c4cfb15644de2eb5f8fb2629eccc554e32b2aa8abc576ad))
(br 151
(br 86
(k 6 9 0x2a49aa2d933349c89bec499154589ac4d092271547867cd53a2271d0b7aac55e2eb22a26b0f2631d455fe26317455e2bb)
(k 6 8 0x89bec26d7a5fbac2bd2a44d4aaab4c4854aaa90f4252abb2128b8bf8f850aedde7d8a126a89344509a2b126a93a2abf89a8c84a1e22cd327a850894597aa5898633462ab7))
(br 156
(k 5 7 0x21eb722f3123e8b9155bb445da1e8b84ddd63fd76b11f68fa8e2aad)
(k 6 8 0x121509a30f068912a35585fa843b9563d8c68975c4c12993855afe1313518789462444ea2557130ab2789f2f50b097588ea5278c5c77c2576ad)))))
(br 125
(br 136
(br 104
(br 141
(k 4 6 0x2a49b15651936b10a3aaae43f946c3)
(k 6 8 0x1375047b19f214545c87b579162ac4a99ab951cfc11ea94590b11547aa55e2fcb951ccc23cab5888528f1525a50e669fa557e2828f4e4498a9335473f0cda1cb572eb))
(br 119
(k 5 8 0xaf51a36b90a1946952b5565c84c532631327328e36bb)
(br 144
(k 4 7 0x136b516227e67c6d5246d369516226d4b25)
(k 6 9 0x53cf51910e49852d8546b905cbad7e19a5fc64ad0eb5f99ab9548a191f332524b53f5cbac5c976678a8b3d871b4acac579465d854cfe2a2a65cce48ca4a495733f758668955dcf63717))))
(br 141
(br 81
(k 6 9 0x5c94f1925255889998b94fcd4a5a5e4c4a8c667f21262112a79e8eb2964b170bb14ab12bc48e4a996683d94b195cbbcaa8c39a88bc854a30e2ad1)
(br 97
(k 5 7 0x33ce6bd0e68ab4467a4217653c65524c453c6438937255e9a285)
(br 93
(k 6 10 0x4fc4acc49f9de2859f2515229d7a77c644f49b4a89512350cef26d2b3190838bbd4348e4a9922a2f4ef52843af49512f31bbd9ead)
(br 85
(k 6 11 0x15c66b3c68a4a9b8b1334e25cccc5e99a4553f0955e97266bfccf338b9334cf7598c15b45bfccf2be6a3fe4277c4c9292a7f9de6699e3353273)
(k 6 9 0x27c9fabc5a97a5c8cf26a54af54e7324a8a8ad5a838cd5195e8988c689ad4898c6548ad21632bd538ef19e7344d5e8b1154d5213bd92132af6699e1d66315f2313138a4a3350a4c9cd7a9b)))))
(br 146
(br 81
(k 5 8 0x4aabc9f1d6bf55c845dbbc2e54a102bb15ac91024fae5d717)
(k 6 9 0x2bc90aeceb157270ef579d693c4c579770b07127d7a33d7e22aef579159384e5731775a3c2ed4a678bb1ee4e2529508f57af62a4d49a9514ac5c8aaf5d6ad))
(br 151
(k 6 9 0x1273ac4fd162b576758eb51c5c588a9176ef344b9528d13bd3f4285c9ff3f172eb9a868ae45195f271725e851ae5a228cbb77ccd5b19)
(k 6 11 0x45c16221c759d66ab999a4f190345d6b18c8a93443fdde68ac62a3aca52466888bd8490bfc8bae54a1ff21344ef429234fceb3fe6b1913e27f1954919266ad1fecd77838aacc368c554739)))))
(br 133
(br 116
(br 138
(k 6 9 0xd315e11e9f07568adda7371771b1de12acd688d12a44fad44d55ecd2fcc22dc8bb34bf469334dc9989f69d1e22ab)
(br 145
(k 5 7 0x5e884a4abd8784f9debd8da6c2655246c9aa6295bfd7abb)
(br 152
(k 6 10 0x8f5e85ea3c7fadc55afd17331732716a1cd7a1ff3313e2e5de7355c6c5a82d642ff4a899a36ff5e93346ddebb125295a25d847a7d6ad3)
(br 82
(k 6 10 0x45c57b4444976bd3be66102bd106d145e731913377a2e156b768c7487a2e1568daedde10689d057a24c4ea364593957aac4e51e55b4da3250995b8835e92546cff5d83395f251164b8ef5d9dd5721)
(k 4 7 0x17aaf34e6b09055cd55f1d1765c9194857a97)))))
(br 146
(br 117
(k 6 11 0x5caac5d8995f81367334d329f5bc84579765c8d356c5c22e9f11eab5c847aac9b865a9a657ed113e2fc5f936af27d32584b915390a6c559721c53abf5b855b4c2ec9f2acf2579a74b116bf44d5abd)
(br 82
(k 6 9 0x90c6d7a9b0b9242bd0d15bb361e43d1645cbd066a0d6ed157aac46c8f2ada215a9f0ca4eadcab23d7ad311b2ae4214246d2a9912aad8b8792431b15aab5e91b2addebb)
(br 138
(k 5 10 0x9508d9a6d15ba848d91eb11174a847b4da2ad11ebd016e8bb3b45214ae662fcaf898ad255a6ab)
(k 6 8 0x2ac55c9c998ef344e616254d7a734dc6c4aa2e5e85092aab77aec4a9a245d5a11eab10a36a7d7ad32366997723))))
(br 136
(k 6 9 0x952645dae4569724c5154aaad2111b558b911b4acc576ef16e5f9722e50e14ab71d6bf4c8b11d44c5d69508f20d6e3351612744c4c41b355ea50d3958b198c5556d1)
(br 141
(k 6 10 0x1211925c99a4d57a688399a69f8b8a113e71069aacbb595329590cc42e66a1564fcd59a09b2ac9f429c6431904cad454d9abd989314de4604ad4c5ad0e6273559194c576ef)
(k 6 9 0x2ed0f232eb0f65d8bd75c242ecd33ac688ab5e89f69c55633912d1572152a62485d63bd15256455de08355a951568b342ac55a0d4a8a9156885296aab98c8672b7)))))
(br 127
(br 141
(br 119
(k 6 11 0x2f4e6ab0ad5a9194c53d5e89e83692a9998ad49893b9eaf5364c4ad0dabd55b4c9e895286624642267ab52c59a0ea55a247b29572a3090a967a4fe32254256af2126626da6519c662bb)
(br 149
(k 6 8 0x19a2326d5e8a912218d2a5499d72ab053af433a5a959894abb11d4642f6a721528d122c8ca1445ba67e294a126a5290ad110a1b4e2bd25662c3)
(br 144
(br 152
(k 6 9 0x30c2ca9aa6d7a711865594614a4ca246196aa145c4c42a9618c224a5458c342af499a9a9c2ed325453630cf19a85da65a695)
(k 5 7 0x14a2a67ea72a71f0ab0ab5484ca256e8b9ec4c53851a9e7e44c5da9d4b19))
(br 104
(k 5 7 0x2863a444c4e6aab1564f96ed313d10ab18c8859889aa16264745395654cd5d2c3)
(k 6 9 0x1312622ecdb1928630d4312ad398845a9c42a2aa98ccfc45626748b9246bb0ab44b0e3233428698aad46b94f889889a2d4f19085456628f1a64c576ad09b36845b0cab44ba57b35)))))
(br 116
(br 93
(k 5 9 0x9091d77ccc908ef2e6668c8a587cac24296a129b4d5195e852c655323)
(k 6 9 0x4d490aa42956e8b9992b4861e1df2d48547130bd1135191345c845ec26961172b9f8474e290cac468d138952ab0ab54a8c2b695a6ea98e92189a2e66c3))
(br 151
(br 105
(k 6 11 0x2544ec91a6cbb8caa421e4ee2a8f042a2aa1296767b2268b5bb449888ca268923298a2a8f5b8972ec456268b26d5abd15a5a97a2328aab576ef)
(k 5 8 0x3bc46515459464ae525eb0c4a97a17b238c9de2624cc848cc3e56bb))
(k 6 8 0x1870f1dea30a52a458b44a36188abbd2b0a32f64695c65761153ec842964258b4477a32a31464ec5e9df1558ab5a739))))
(br 132
(br 119
(br 141
(br 138
(k 5 7 0x89aac99aec449199a8e9465024aa8c224952b4a1a08e910e5da845eab696d3)
(k 6 9 0x26d6a50b4c2acd3368bd4c866a8e7e7b13515e39ae5562dc9ea6a9f89998b35464c53d27a98af5a689039ad556137310ad4c9373d5d8a115a98833502899ead546cf))
(k 6 9 0x17274a5c465425c95a74b3c2dcb57499e52ca5a5c7b5c8e9093a25464d5114bae4cf55c4c5e96a25d1556a220a5aad124dcab8aad5d2d3))
(br 94
(br 116
(k 5 8 0x286465122266a25e26ab135918a9a7e9aa9c958daec5391348d2e07f89a5c894a936c3)
(k 6 9 0x226eb1234d5d6ad1a67589512b314c85cbac47b4d5b2f17227e89136cf15a42bae7a16e89254851654aa649aab6624544289156cd6331b))
(br 139
(k 6 11 0x19e5d9a60959ea325ca8c2ecd34aab5d72f19e559767589ead5a71122a214ad9a8ab2eca306da8b4d2b1b19e2e4cf8d84d59f1b55898a7b1b1498aaada6e9)
(k 6 11 0x2559a50d72699d64c41edd2cd0a32b4e93368675ae556172e967c6c8889acc42ac9f42c663609ac6d9e91a849d2368991b4fad5d24440a161cd49998c6c2ac55b4d6a236b523eab6191b5dba52b21))))
(br 104
(k 5 7 0x2331b0e32555ae49291589adc14e858d9250a545c4d6ec3)
(br 84
(k 5 7 0x4555a898ad8ccbc4d6aa2b4859e8854d6331b0b99585a8bb4acae7a2c63311)
(k 6 8 0x49519232b70eb2ee4b1727a5693d4d44cc86361565c8a1d544c8f73d5dcae220cf2ad72eb09b4c8eb1d71756aee4a95)))))))))
(br 138
(br 94
(br 141
(br 129
(br 172
(k 5 7 0x60a9cef2543354e7792b311de4a93b38c94b08c311677a9e62c5)
(br 170
(k 6 10 0x2629ea1c94a82950a7458a723d87131131415ba9d124a8a09f64a1de4dd1e9b68853c64e2cd038a7c7fab485add1612a851f6929a2712dd36bf)
(br 171
(k 6 9 0x50525276a0845986bf3366b3104a94e4dcfe529a9253bcbf44d07a0d8412a53cc5619a84da7c4dafc8ebbe833d)
(k 6 7 0x227194f43aa7a254d10e3196688f16f53a2e27611419e93726f6998889ce489ca489d04a0cc6c34b))))
(br 125
(br 119
(k 4 4 0xaf0e6ab15e39a6c58ce6bb)
(br 154
(k 6 10 0x22c8994e892548ca6244ec216248d25314a858cc69568a3c344e6898cd799c4464d13a8a744c7113e5fb14953451685226a589fcf453bcca3c4d16ad)
(k 6 9 0x10b412b45f873578734f8f330d1f2725227c45c5caccfe82c50a726c8f27c668a789a2d2ba38cd5567f19)))
(br 127
(k 6 10 0x113297314644f8b0c4d173d18626da698a333f13315a688e313559335d88f27c5692b09136254794fb45a630587491335d89f2d4a5c2452d3e292714db45a6ef)
(br 121
(k 6 9 0x26a1d4b777d249a84db34b777cf45396e11735569353252b3149450535778b1a4c6445e4a52ddf0b)
(k 6 10 0x26c2566a688895b891a830b13ed345c11b1345cd55a09bb1aec89aac22495344a0ab6b62249526c3ea3cada5b4ddf090bf2be2626da707)))))
(br 127
(br 131
(k 6 9 0x45bec45b0c7d98620c54a2e66bb0a3c2c55517331174b908999a30b266bb26c4a6668ba489b27a46a2c5d88545cce7ed3)
(br 96
(k 5 8 0x44d193ec34435a548b9aa32c313e56856a2c5895a9797b4c53843916ad469f6bb)
(k 6 11 0xb181a6c22e26ab162bb2266889b25d62d317616222da29b69cbc8991326e06112cd5d8711f44184f6668b898d689226ad0459ad4a4fb45a6266bb0d15295a47b4e5eb7)))
(br 85
(br 121
(br 176
(br 56
(k 4 7 0x3ecb54b6b31715e6992b4fd17472428999b35)
(k 6 9 0x1131de698309170b9592b42d369508b4a8813cb1445922528af22d0215e45c4c79478899df0b5b840cd43cd643bd2e5791345923412ea2416d0b4b889a4516ad))
(br 190
(k 5 9 0x9e9748095940b144da544267a4250246642488854e6624e45d80a2477a9e262a7d662e3366a71)
(k 6 9 0x1c49b282c50d32129722e92ad16224eef47e8290cf41c56226e4247d2742e8325081a090b588af90a271909fa5cd335811da647dde8926d2b01)))
(k 6 9 0x11713629a2f9227011137cab47da162168b899a61f662a168b07189abc49e02d3478f91171334d6f25))
(br 148
(br 131
(k 5 7 0x2a49512516a7181a6c419523152e42cd34a8b71c5368109b9d8a3c0df68f)
(k 6 9 0x4cd5efb119538b54dc0cd31d654846aec45bad4e42c3e82ba44815fc0d36b714e1f7193e8419a6ef3ec5a94f2b4a8a768b047d9a62730334d1ead))
(br 155
(k 6 9 0x103459a629d86c114142c66a6e062031340c9b136737583ea7da6b710b7d8f93ed8613989be50b6982dd359ea2c22d0b60ce48588c9f28b34e76304d3a0c96068f)
(br 133
(k 5 9 0x24afb11692c0c1254c4f28ba58af22e261f4298fb4158bcc4c525a5a26d3)
(br 129
(k 5 7 0x1167dccca7cd40e28b3ee660d3989c65747135a7a9717)
(k 6 11 0x1f283b0c808929a32b0e280c4df283b4c405a614b57c4d2f45cf922e26caf97a27012d853a2c4d9279587ba5abc97b4ce2f312b57857bce4e25caf0a97993538a2e66fb))))))))
(br 102
(br 85
(br 121
(br 79
(k 5 6 0x24295c2cf908b629d256cd45a92a2555a2bc95a2d8b11)
(br 124
(k 4 5 0x1112c271116ad2568b838abdf64ac7dccd16c5)
(k 6 9 0x24a57a844fcce4795ec511e4d48b95795c2d421c58a14ac542d5a8b0e6458fb45c18438a2e232b5784f51b1111195a056a952262d63e0e24ac465611157b15f6a9)))
(br 124
(k 5 6 0x16ed10b74888b38ab4568d175a5628cad136d1315f711)
(k 6 9 0x15a68a224648caa426a8b89b4636ff0a90819ab454628cb19282a56317047ac5a3412265685faa49527ed151cd63622ca90a7cd51e4d546951334784ce9e7117ea951b4622fb)))
(br 127
(br 81
(k 6 10 0x909f3390b0cd63683a229526a32552a112a4f91b3ed52ad0bb162fb9c9295548ea8258cf450d2636ef11b27efb548fb2931b7796155e0719)
(k 5 9 0x68adc1a3294f56e465134f55a88c0c88a0e8dbec83845a9440e324cddea75b85296249bbd5abb))
(br 141
(br 129
(br 93
(k 5 7 0x9da2f6351c4a53d1474177845946b567d5c28cb72228d2c4e24650f3f)
(br 81
(k 6 9 0x2dc529628f0b5464d69f10245d1a11240b2438a34d6bf13e5894eef296898324b138cc45ac4d524f53f7793f51c9ad5e32cf)
(k 6 11 0x2227d2856a2d51e2951156862c448d18aa53254e1ac1c552cf42d7e1124794a5742c9f9dea75ba2ca385aa34a52c6de0b52c4e75726292a6f6f4f85bcdd575f8b716e58d5dde1c45f99e7e9b)))
(br 121
(br 119
(k 5 9 0xa54d8b0cd51d50546b5102129b0a04949619aa851a52abca0adc5095a4f54152536b1)
(k 6 7 0x12511b49102a31462228d2955e951132dd1627f313ed464ac378cf9fbed36a911f9a93d5252556e2e256569f))
(br 125
(k 6 9 0xacc4429ccf459234daa458b44a0bbd1727e6885797f4908f31d6c40881102959a953598b8bb2bc43ac4a0a2e43a95dea3)
(k 5 8 0x117758d145d47071635d8752dc2ed428d11d5aa04a4a6a688a134502b151891a6e16ef))))
(br 148
(br 121
(br 86
(k 5 8 0xaf0fe4b95e930779d4c957a069b12a5488777a8c0ef3aaa4f95b8a14d4a7c2d928b)
(k 6 9 0x1464dad424b03136ef50ac41df391df615088144450a228d62895162ef92853d2a8122e53dde8d74abc26cb57487ca6d8ab7))
(br 129
(k 6 10 0x26d628f102a3068a6ca340adc2b5761252d5933b519254d83e9a28b2b4a324a9b5bc1cac895b148496b3116ed1a3c44568a12d51a29cd108b68ab445ad56ee9)
(k 6 10 0x296ef15a2dda2f91de256ad7caec5d82c6729308d57ba41625495b33499234dadddf0b0548a95bcacd145e0eeb)))
(br 155
(k 6 8 0x42c45cbf6889322d5a5bbac26c338af47a4d5a21c2c5df171df2515e15b5f9f83fa95a31151bec23ca3276b7a08931164da3c3aadc4d9094fdf6a388845884a8d02bf2164d50b45c45d303)
(k 6 9 0xf91f2eb25626735445a2495de445f2fb0fb16e8b27b2b8885acace99ac0c2a45796a9588941778eb22c51d4f88cae0622c7dabc1c62222caf40ad66a14b779f727095578af3e9f62dc7145cadf2f3))))))
(br 86
(br 85
(br 124
(k 5 10 0xeb176fb08b445255d87d916871e58a5bccc929d63bcbf7da8c18a8b9cc4c44d16f3)
(br 104
(k 5 9 0x1d2b50eb1d10e4b916499a61defb51c445ba94b1)
(k 6 10 0x21ebb11a1e67952b14bf1f6798931f6a334cf38ba547d9fe13545afc45b16223fcfb5191179828ce988ad5a69f11b518f30a545c4d8a2dca35d8790f68daeca086d88ad5a6ef)))
(br 120
(br 124
(k 6 10 0x3248b89e8b7a0c4d166893d888c914ac52de4aeb1172464f667118f827a632954e8bc46564cd2392aec7591357838cac97a9713458579bc57a9c5653d9592f89a2d92f3)
(k 6 11 0x9310e8d08b64bcc46992d304aaed1a529622ecd33ce2234c4d9a654bcd932b15e222c5458c57582a60ec9519073148390746aa57608b5d9930769c5c2361c666ff5dbbc34d6e2dd4ad1))
(br 127
(br 129
(br 137
(k 5 7 0x22c24d821eda611ac12dc5b8a754b25173908732516325471b)
(k 6 8 0xc51928ece4b593385c44344a79f8a3a5868a6cbbabc6c5d91622d4632468ac6724f50934451a7aa78dc64146c12dcf645831a8c37ac53d5d88daecb72c536ef))
(br 105
(k 6 9 0x254b14ec5a89b16e64a2e7ea91114f89322c44ceb1d4456e10a45add4a58b44318aaa6aa4a831b444ea2345dac652ef)
(br 93
(k 6 8 0x1128728c7da4c3ed2644431a1d1b3f0c67dbe419c7b18e36858752c419a8c28cb1288ea9314951a7a5b8714698e66ef)
(k 6 10 0xc92fc326371326c344ef8589722df6931f627c17331cc5f6c9548c11828b19260bedf2021e827518d29a4c6cafa5299beddea3))))
(br 141
(br 129
(br 71
(k 5 8 0x52c2968245d4b9aa23370c1468c15296e5899f472225b94a34536222cf21d4757)
(br 50
(k 6 8 0x27a2c6c27f146cf1463bd3617e8d294c945d2c3a91a146a92559225451b454b550b529d76254a914ad1518ef4d8c910e64cfc52bbc9aafd1757)
(k 6 10 0x5ba2ca326cea0a9a3db54912b5546ca426c95588956484aa7cef52d044d97628e8db08234875aaec5aa8c3151a64a2eaf35038db6629e89b27ca52369242cc9a09132fc77a8eab1d)))
(br 119
(k 6 10 0x4fd574596f3d16e444ba27cb73a911051a2d8252577354684d53ea313ed32ed63091164d9770b15e295164d85894ac151831a8d76fb)
(br 121
(k 6 8 0xa494ac510bacb246099e6481fd92a314ed38ba54292c13162e31445b066a9f18a6796e14645cc592a9)
(k 6 11 0xd145c28cd38b8d328da307129444c945a46325464a5479584689b28ceaa927c5f93f51d928b9a95b09f9a952a38b8a52c5a2fb))))
(br 148
(br 71
(k 6 10 0x60be43bd270b22618268abd263448bb2546fb1163bc97192af28c64a2cba2a56af3152689ded309322d7e1a254b4ca4a82a5a2d6e11ac12dc608519f5a2b19c8459d460a356b03)
(br 43
(br 119
(k 4 7 0x6096e8b10b5ba4c9b34c959a624e664ce16bb)
(k 6 10 0x525e68d1494c52579b2412651c1d257d8cf116c979a5457936519a625698a26c945aa46989328df6d125e9294b898af2eca318b257d8c115ec52dde6f9))
(br 129
(br 165
(k 5 7 0x26c2fd1693192499ec539de67bcc9a9dea306d499363247523516b7)
(br 171
(k 5 8 0x5f93560992a306795a4c24d7e26ebf5b91328c95afd928b09564a6c3e88d4594e5aa4abb)
(k 6 9 0xf3162499925bc944696ee90c92debf4112b7996d8389333cc95189724c6f1a27f58a26345d34717e74845adcc95a90958e462367355)))
(br 124
(k 5 8 0x2fc9ca46c10bf51bec226a322d8222d8a5bbcc468a37da4abb)
(br 119
(k 5 7 0x44c6098a5bbcc459266096228d76fb0b7459363152615749ccd770b)
(k 6 8 0x4d546fb13149592f31077d88b2bcd3798fb14b69bce2e950fe4d9a6518b725689b25161465da3445b2451a4df6a91a628df6d1))))))
(br 155
(br 71
(k 6 9 0x42c8491624ca344dd6f92262bd26125445f22be2ec91f22951177b0546fb0b730428d82a5a088b08b5f8a322d82e99a846b05f217f0930460a8cd31629b16a2896e528b73aa2e2303)
(k 6 8 0x3bc498952a44a8c6ef34546fb0937590933cbf08b60a73130fe1fcef60bed46f90bf498c54d8ce222a0a4c9b0bf88a828b5b857cfec912646afc458c643b054703))
(k 6 9 0x9377c2c33e6a28e2e305de68bec4456e6798af318216e24d83414d56245ca3a7b2b21245cce23030c19290344c7592581c5c60b3cf32d89ac0c97bad0ef9)))))))
(br 98
(br 70
(br 124
(br 121
(k 5 7 0x25656af089a2d4e4ad1357ca422cd35391357bc43c89ec5da627b174cd5e4cd2b44d16ab)
(k 6 9 0x45ca489aac91a6629c8b45e0629d1721da67d93326643b4c21c7b9fa66fb55c445b97e698ff5d889ce5f6c1))
(br 119
(br 136
(k 5 7 0x1030a78d956f31a72f08b558b527aa769a1c2ae5a3ed120f6fb40c5588b8dbce7a95)
(k 6 7 0x1a63ee26ab15629c8b94adc13ed32ee6a1f6af94b04578a78d8af10e89a2d568e8a70fb89abc7d91345aae52f3))
(br 129
(k 6 9 0x3cc41a6e3cd4f1113ec1236839e64767a7907fa9e3660c4c5a9864a60e263354a5e617652cd52960853db446de73d88a5483a223ecc345e36bf)
(br 139
(k 6 8 0xfb20246df71112946df6c10875d8bb15eeb498af69987070aba58ab9e93d4f855cf44a5f683a034b45880a633514f83ca42ad1b9ec452af3)
(k 6 9 0x57ca4ab46df7112530705a871579836d9488b88bcc46df612b11798fb1fec104f56ad37f9f71b15e3ed01a591b236fb9ebce6a9f)))))
(br 142
(br 121
(k 5 7 0x2ea26a12a4838af89a045b8a92228b5283ead53f1b0f99e8a93bc77a2e26ab)
(k 6 10 0x18d291292adf281ce43bdfe18645c4d3116e52b46071b22e484d17f8a12a65307081bfd1b318ff48442d16bf55c445082ea85261a6d122d175290334d3ec1))
(br 150
(br 82
(k 6 8 0x839079c8ef3464a8f0ab68adc4c63655917495e2f313e779a20f6ab11e22d56f34a8689ec999e63bda68f43c4413ef38d9fec1)
(k 5 7 0x3443ea7c4f88f54a1c5d95e5a87b3cd56950d34f8d3080cd5a68f10e4abcd52c9))
(br 158
(br 82
(k 6 12 0x11b2568daac2ad16579a68891783877c6dfe46d1181a3c40e7655adc4ed1711745c0cfb9b845d17038db0445888abc7ca228b5581b6b2a122f3115945b0445c4636f3)
(br 100
(k 6 8 0x11b11e4f92a8bc1c549a627ca72bdf71108bc6d4ef30af2ddd63e4a945d86152ff153076988ba9de65d)
(br 124
(k 6 9 0xf62ecfb4388f2b32b3ed5711156b72222dca778bcc29cf63acd330d1e608a15b8af15ef1799743d8a92bd1e608175e2af7984d9d6633cd6e7d)
(br 136
(k 6 9 0x11ea91565a8ab3cde29508f43a046892a29ca92ed0e1865b98d1711e8712af3409f469a067d8a96191b1175ac0cd34f8a71e22049512a7d5aa7de60ef8dbfc8d91b3dbec448af4abcd565d)
(k 5 7 0x3c469917618fb55974c109f0a18da9caf2acbaf3)))))
(br 62
(k 6 9 0xb716a4b1e6fb16e608a92bde75d054cce9ea389527240e6e81be8a72a49f2ec44578f3548f34f84d9d6634a4f35bbe45b9823c5e646c79bc6b22ab374e62226e7fb0478bcebaa5)
(k 5 7 0x3e4a50f992adc46531529f224af9789251315097652f3))))))
(br 90
(br 142
(br 104
(k 6 9 0x5394ab70f642d1140d1eeb1035ba6c4791146d3e14e8b27a8f5bb4c9e889ce56e4f40f28f9eb4e22ab11b4f956236ef40d073487134cef2364067694adcab408ef26c77a24789f54aa3)
(br 128
(k 5 9 0x45a7ea945cef41c3893f78bcc34dfe4fb043cc79cfd5227af377a0711)
(k 6 10 0x1fe85846afca35485f8a989c6e0628dde1363cd6e8b14e4d96e7fc0c5ba36838632ae22a916e46d46ef9ea248d8755b9e63c4ff3cd070efa0a631b4285d20f1328c818d37fcf6723fc69a7d82a1)))
(br 70
(br 116
(br 148
(k 4 5 0x2fd0725683a5447a0e11ed34d97f03)
(k 6 10 0x11ec1404f115211e5fc6e06156d377ac447a365591728eef9689f18669aa48dc0c36bbe7b1121681860c0cf330c81a1625703b0b4d1e34c959124d89b28c8b5fc0c60bce3621222602d3559e335))
(br 128
(k 6 9 0xb73048bb24679618b8a59c89560889425e735044aa5465f8ab4a877aaeb2102895287da07373fcfb11)
(br 74
(br 136
(k 5 8 0x2667322e77a8cc30ef9f917a7abb030fb40ebe3bd034388f26e8da8e2e5588dc25e73d)
(k 6 9 0x78c6cf341c3fd038d909799312be69ca60f610fb18640cf341e527da493526b3d849030bf81c6c5fbfc69c1e62c1))
(k 6 9 0x14e5193114620e7da8e63115489a98211ed34de233d81811b9ea8d833514646cbb14679956d39ec45de89))))
(br 150
(br 104
(k 6 8 0x7b236a31f61f6364ccd347a7cb70d284aac34e0e2668f11b4e5113ea8df6b114626e363ed0b1f6a334d1e34d1328d56a5)
(br 119
(k 5 7 0x28c2567d69a7c26d76519e6b71e6225a6ab136505013e869c4512a5)
(k 6 9 0x2aca52022c5d211e7fac48da6e8bc44fa9f0ff8883ed465fc46624d42ae7f113260248d070faf320eb174aa48ba569a9351e72b2e8e93042232b8d956f321655843e567f61a3d624a51b3fd9295)))
(br 158
(br 82
(br 127
(k 5 6 0x20669c4422da234d0342cec4d9460faa95d91b41c68c45a687036b4da2ab)
(br 85
(k 4 6 0x26711549df01051c45f6d1)
(k 6 9 0x14661b3d173cc619d630c928d188a8df650426c8bb1c460737077b3c564fa61c5df627c88bbde627c9aa2ca9344509a25d16256542689b47498258e2234cefa09f6071b)))
(br 100
(k 5 9 0xa33ccd31528ba3c9b2241d65198679c44c19a8f31e6c328c51aa47fa0e79b4cba95)
(br 88
(br 62
(k 5 7 0x4d89f69c0cd108733d464dbbc2bc69a9cf34a877a8c7fb4d3e1a2a330d1e5d)
(k 6 9 0x78ba4345364ac4474cd410ad15386893e85212815083ee6a5ba8484845e370951956d1478bb11b3f83fc6d1ec31178da0ed32ac849de69bcd2a5d))
(br 136
(br 46
(k 6 10 0x34468a0443a12424fe95087478d21034597651b3c45b0cfaa92067997646d460fb03236a33cd3e28cf355bbc34636558812a455b451e11b205e6afa7cfad3)
(k 6 10 0xa907d4593e5484dc0da2b711b40ca33cd3e5b956ef08b0a3459deab44822c7b619b52b350b7448f32025393ed31a6798af51bbcfa81))
(k 4 8 0x1010a1047aae12d12ec6c254a12ebccc1)))))
(br 62
(br 174
(k 6 7 0x51b05a34118274a4ab11e6345822dc589830b92860c0dd3290d377879cad2974a0242c77d1c78cfe4b11)
(k 6 9 0x26d0b508ef60c6cf112b8da5e04dc6e93039d9397f8819de24af395c6cf1acac44e4f312a89c2d0212abb146a92563a6063a5a29b588a90e9459370313651b456f29))
(k 5 7 0x344f3078bcd622de5325055a5662566021a6ff1a6ab68c441a5e67893710ef158879bc54ae9))))))
(br 96
(br 127
(k 5 8 0x77c0421d1aa123228319819f22034f087a0c65de7d10342c51bbcd3a7a0e950aac45a61d63ad1)
(br 141
(k 6 8 0x8b1429f2324788b508a316e8b3ec0c509115654112baca83493ebbc96896bce563ed039ea0e9520622c7f6188f27da625a95206779f546d1)
(br 155
(k 6 12 0x45b0c6898613d92a54a11132d916d169be50b08b9948127cef3449357889a3d1649cd11119eac268bbd46fb08b5b84c5466526b19469414d48745cabcee7b03)
(k 4 6 0x2571744c7cb4c7ca2efb22e499a70b))))
(br 91
(br 104
(k 5 8 0x88c0cf13fc3e85d444e98e9d422e063a51b3c49ebfda640d473b0af14e8b8988f22da622546ab)
(k 6 9 0x3c488bfc4f8831fe74b4d5246cff81cec2a4ef968ff50469c44fa1de90a85013a63a751de7c9033be3623b213e5e2f3069a9d257c9de194484f99ea2516ab))
(br 97
(br 121
(k 6 8 0x1173e48b12a23d463e5a645aac22d521124452a7f8b93d4649fcae071b11e3f869c95f20fe8926c83549012251d1435d0be4799e51d3f3f9f43ea3516f1)
(br 116
(k 5 6 0x8f45c5c7884591f178dc1c3f916518d347a3703)
(br 81
(k 6 8 0x3a99f0324a80c5c3fc8b9fd1219e671fcfaa90fe6789ac051e22e8f1fd1240c3f9d480c5c81b3cfa8b25a5599e2367f20e8da3e2e9508f2367f8b8f146d9e23d56d1)
(k 6 9 0x68a06d3242ab1fe7891b2ac8c8ff2ae7a8b44833e071b508ff3c49ec6da28508d9fcd11a6f99587da367f8b8d326f1b8189b27a81c643a91155b4d168f))))
(br 93
(br 116
(k 3 4 0x4f6071b1113ea3af1)
(br 81
(k 6 8 0xef10245d530124a9b23678a02778ff236ef7da2441e360ff1b7da542a62e77821e7ea940c88bbdfe45c8cc0c8ca9292bbe367d)
(k 5 7 0x10308b439571111227a8926701099a2e43077f87d45cef0b1284899ec0e3685)))
(k 5 7 0x3cc79a6c3bd033e9a2a311b23d2a1527ca3c28df62a5e71b3c55ec9))))))))))
(br 142
(br 98
(br 124
(br 127
(k 6 8 0x30c61a46bb2226091320e97d2d32d317669a270f1a624266c455627b112032f5dccc4ac9ba1853cac95c4e2303)
(br 155
(k 6 8 0x2261e4cd7995f3312b27cab7998727182157138893379b4c50e66112569a2af9c8b726c3cb4492afe0215e69ce49fa7253bce2eeb)
(br 148
(br 91
(k 5 8 0x15b031333ae5e5f845ce43f91703899c441d134ad32175432110f4cceb8992b496069d)
(br 73
(k 5 10 0xa72fc9d818eb34d1397a641c49d81ab44acbf81a26c12264ac9d81c1c359033ca263459af3)
(k 6 10 0x29cbf2ec75a7497982839e68d30c1a65dcbd321370334cc32ee0e1034ea9caf19a89aade660a04999d63ae7281a0f47)))
(br 85
(k 6 9 0x21f4324e8bc943366711266404f266bcc999114484595e4ea346993a57a867313117758a5c5c3c99b27799172628090179a4a791118fb366611144ccc34c9d2bc8b9989d34c68abc8ba5ce6277d)
(k 6 9 0xc311792a5e3462683b4c9291725e8b89bac1cc9326e86839131e45ea76bf92c0c3ac8b1ae7a81a0e1372f80a26f3)))))
(br 128
(br 95
(k 5 7 0x48d3f18727183332ec2ada241c995ebac60a0f03)
(k 6 9 0x5cc0c2ade62ad323fd82d12662668b2bde63bca917aff5d89bb45d72f09d2ada216e60b466610747ae607131d62acbb3ac75cbd6e26e8b1fe7726e7fb458240cc32e426da65dbfe0f21))
(br 121
(k 6 9 0x9f29cb714a8b77c6c4f93f8dc0c4acd13be371326e5c8a59a93346d528189fa2c9faacadc6da2cd)
(k 6 10 0x46cd32668d8c32ec55c6e569fa42a90c30e6ab8d92f44d2169b448d855c6da61572185bbc5389f5a99a242c119b3f133517f83354e4f5de89a663703))))
(br 90
(br 128
(br 81
(br 104
(k 6 10 0xab03d9f47124e6b7996e12f3349d3f24eeb55a049d9e6175567887f1827d9b9254ea94839072aaa4aa2f3388891c447cdd822ae228d)
(br 129
(k 5 6 0xeb17e4fb05071522a4ef5285b1de6b2753eb929633e9e33de648c5fbad3af1)
(k 6 9 0x798bb52a0e3c517170717587d6985c8fb3d41de69f25e48ccf798f34cd278b8f31ff07908f39f93f75aa446932529a6918b922cab26de6ef)))
(br 95
(k 5 6 0x132bb0bd9b9e2eb266c31d660a0e5c8992dde303)
(br 60
(k 6 10 0x4dbccd31e644e0e8b099a7e8b79976182f341da71717669891b4de6ef1a67589f1e6ab938f31e683982d33ace6d10f39f9d683846a9c8f27d7303)
(br 53
(br 151
(k 4 5 0x136f330c3bd325caec9b879bc5a2eb)
(k 6 9 0x1de8bccc9fa232341c4dcf19fa6625c75a7cab93bcc799e230426dd69fbcd074ec0c4e9724fca59573d13e4b956d127e9b79a0f2120e8b9075e89d25cab3c5a241e0713))
(k 6 9 0x1a6ab0de304b73f883c84d17f90740d1e304eb53a2c4591711799a2d86758ef2a57645c558f145b4469917038987fa2c2ad6f431165dcbc559162ac8b9e89fa2da2f31165dc1e425d)))))
(br 120
(br 129
(br 146
(k 6 7 0x3459e64d5c1ed324f8cd0e2bf4dcfc295a24fc67d2c67d3ce22b5928b1d6898eb33d7e26d2317eeb33d469d)
(k 6 9 0xe2cf0e2f32b43355a33de6a72228d83db3c9f79ae45b99a5193f146cf9ebbc46d464589ca2dd71307b26e8608b6697f3f0fe3bc714d86d2a5761ac689fcad51d5e3731))
(k 6 12 0x66caca9484929a21868dcc6421d6d1236ef6685ba2cef156d189c3c46e6246d3e14346e469fcf42ee5e0bfb6cad35484a38dcc55228cab262264a399aedde19a89aada2ff))
(br 132
(br 119
(k 6 11 0x40c5588db3536f302667aa38d93d8184467a9b2ade6286bb0d129240aeccd8da8c28d9af3ada2485943818ab79a5c27a68a8e3627a28e7f1b818a4a7a68c6c5091b68a2de6cf)
(br 146
(k 6 9 0x19af32f434d1e22c9b23ca339897bac45b3c3a8eb49d034909f75d9c28cfe459373f79b4442d324a50227e220eea3116bf60875a3c9fa2ca326da303)
(k 5 9 0x28d2f445d6d115a40d4909f759e669946d13883fa8c81b0cbb34d7307)))
(br 104
(k 6 10 0x13669bfc2628b23446a6e066316e7589f699034d9d422e06cf13327ad312f137faac518a30cf99a7e8b26e6e4f440ccd9ed5d5b27a51d56364cd1b23eeb11644a4238cfd56f3)
(br 92
(k 6 10 0x30c632ac69986519573127c5181ad463dcfc8dcac9ec853ef31762ec95b0c9f318bb28c9f3a8972ed9e25c8f24a9ea7de70314a286975d83a9e6a55191328c9fbcd56ef)
(k 6 10 0x8daa4ef40c799fe549de81889bcc18cab7faa503206ef44cf411b518a334d5aa97f95714e22cd389bfe0640ddf3101c5573f7992777a0725))))))
(br 82
(br 120
(br 104
(br 91
(k 5 8 0x28c22e0622d8640da6751a64d8774590351a64519a689aac266a38087f24acd28e06f3)
(k 6 9 0x44c5584bab5a6798f31e70351ae44e83f9a74b26d32485137987989d92c049293179937035189746c46a2dd2c3))
(br 116
(k 6 11 0x1869b34c89a02b7045cfd01799a69f0519f5721465cbfc48e7f015d8cf27e7f4044cd4b459354ae360ef6d20cb94de7eff61aa422d87170a35c9a626695c8576ef)
(br 92
(k 6 8 0x44ca31465bc84276d3898b7909b4698ad5d93346d46ef097798f324b1b51a7c47a225b895c851379842b0c799f546a9)
(br 128
(k 5 7 0x2a532bb22ec317640d861873551c9422e421fe2e52e06f31433ce42b7)
(br 86
(k 5 7 0x1de22e061e7317cb3424acd8183bb34a3779313bd257caec494ef2266d819f2c9)
(k 6 10 0x61c6cb713b5bc4c8d9e6cd08b1e651aa58615679be5035b87796e4cc85760f346a2c45b4cbb2067c85d9de42b750cc4137031a6f96197630cb74dd4325081a8d761e651aa586040c967679c0d6f19))))))
(br 116
(br 127
(k 6 9 0xab09b22e96c329691a8c4fcbd91aec34626346170f0235528b6189fb0cbd12ed11526192b484d15ba2d5616ebd27e4f516a927a51bbd77331762a54344d562a4ef5184daf45193645aa5871b)
(br 128
(k 5 7 0x9d2acb9296c32ec30e2e2dd7a30cbb27eb9548bb77ccc1829d2e5e65d98727)
(br 131
(k 5 7 0x217211a630ca32ecd390ae45d8a945cd1519176984db3d871b)
(k 6 10 0x5caec558bb5cc3d331771b0d31573f9b93349d3f1ded35c8cd27aacab73f13f61d56362acb924a7787799e8b9b973330c19b973270ab9b8c1a4c6e16f3))))
(br 128
(br 81
(k 6 9 0xb713e1eda2c124e1fe06c308f618d15baac0caf35b899a2c3cd172d618d160cdc3fa060c3034f8799f490a06c345d5240cf377860ceca8a7e6093af31deab68ae4908992ec5baae66ff)
(br 46
(k 6 8 0x344a73fc7588b79adc7987b19e52de69381ae42a52e1357fccd161fc8f0f3a5ae606c3054ccd276196eab1de3bca95c891c844851677ccdfebb)
(br 60
(k 5 7 0x30499a4e2e577170c39b9fe55be479976ef0853ccc12dd7303)
(k 6 12 0x304b745ccc5b956eb1730312e1e661b069641cc13ce421825bbccc32bc79a5e6630c5b9864bbce4e44cf318249445bcd7b377583bdff330bd7fc8d7627c92b0cc12227988d60ae6066b))))
(br 124
(br 127
(k 6 9 0xd32ec60b0c698d35b845a2426da6a1226d1618812b497a42a15da6430cbb9889b2ed5a30c35b4da2bd04f667115d94256834e7313335a2ab)
(k 6 10 0x18660b4479a220a766a271156921508a33345ba7287c4da2ab0ea5593f4b4d314668b0cc11a2cd798f33ac284d17994b92b4e2e304d11122dd43211125095a68cce2737))
(br 127
(k 6 8 0x1a2d32062a666bb2162b5822b47d5d8bb23681a8d7226c89b4da275045b0cbb44903568d32aa26cd3a0adcada3e4db0da299061c6451ae552242bb7792111669a3713335a2ab)
(br 121
(k 6 9 0xef27ed10ef34546256909a3334593d485a7372623355a27b5706b9e93751d55a31b12114e79819334b8d13bd21699033bcc318269a7e8db4546b9)
(k 5 7 0xef17667864d5e624f513568a0d5d55688750fe3c9865db3d7303)))))))
(br 94
(br 146
(br 78
(k 6 8 0xc111e40e321ec8f3c891bcdd2206a5a6e797cb443ad0a9384fdbe0624ec3136eb97923748c33ac7cc0d7f01)
(br 76
(k 5 7 0x1f2819c45bc2cc90f342dd31b21230ceb34ce92fe0337)
(k 6 9 0x5ba37032369bbcc46de63347c9e606116f334d5a0855bbe5568f0859a679a068b56874c6c848bf809f2ab42a7c2fccd246e9408d32133746d0a9b)))
(br 154
(br 116
(br 127
(k 5 7 0x1a31b044c4d164baac2a63611b44aa51625f4b4cd214bb0c29e46112a725e662a4a726d86bb)
(k 6 8 0x975c88b5263627cab9bbcc9989b8d857ae44baac4d9171b79c2c44d0b4cd2e9f8972bcab12ec35c8af22e6f01))
(k 5 8 0x224d111942bccc117ead0711033ad4e55a14d61d6a73fc40c4f5e69f35a758301))
(br 66
(br 116
(k 6 10 0xab039a06168998624f591568179dbc45cdc4dd0b798c383c6c98a7222c99a269755853c8c25ddf335d91b11b989833f48586ff)
(k 6 11 0x26e77a24a8a4225e82b94644dcff9087fb055a27e2b5d669cdc3c8bb22d5aff98be422dd6698b78189d41c1169d26d6e4dd4e55bcc759772f358eb1d681c1d7f01))
(br 58
(br 170
(k 6 8 0x6b7989b3ae5f0120e1accd799c43453ac117e89ab4808977f8975d90b0ff68c6d3649d073fd862033f49c55a173346de6e9)
(k 6 9 0x55c043453ac10d122e26ad2364cc4cdfed14255613723266b77987faac22c677faa586156970c37fa6d76e9))
(k 6 9 0x1562ada2710b7989a2991374c8e268ab41ade6206895b840e0ebf3884dde630ceb2ee5e6b1d681afd330108b25dfe25c7fa65760ef87a370b237234d8ff6189085bc1e7f6f1173746de6e9)))))
(br 102
(br 146
(br 129
(k 6 8 0x2fc5fbc4246f15bb4424da25ba7442e5233e3613649a65e21e2995da849489933e361a21ec5ba2c8a99246574f675b25e2ad0a35b845345262753e27d02b9)
(k 6 10 0x284ad222b9798ad78a7c5190b2bd422ac0ff3f799d69356883afd3a445073c532d11424c87490b68a656e33cf156878a6576ef))
(br 154
(br 86
(k 6 9 0x3e4849d475a060f6b979a7c42ceb3ce6e42d03212f35c8bb1032eebe51222689d5fe931fe798459c4d17caac9ba36c9)
(k 6 8 0x3e4ff1ff391fe29cb9818cf84c6c688d114f035cc4450846c45095cbcc2bd1b2ae167f855bfd52156ff42c11af34f90b12ef377c2572e9))
(br 66
(br 170
(k 6 8 0x78a120f384ae502ef0c9788b940c0c5d878a656e264c9508ef205720ff77aecb974c8408b9bbc56e3c55af9)
(k 6 10 0x3c4a71e317232568a75cc0c5d95a2eca324d415c8da40bbc0e33114ef156be42e60615b0378829de2ad7c8649425cc8456973030995b8f156be487a066497656972ef9e885c84518ff5dbbdd365))
(br 58
(br 170
(k 6 8 0x892e45cb44848ab2dda27116e206b72bda2990ef0db03788a1bc5f208b79adc79aac819e69368ab413b075b90942d3e41d5224ca314687adc42d32bb778425e6b72ada2e9)
(k 5 7 0xa91565bb442e5de1e731549a2e909bbe6622649ba2e2240cef7885599475936559e498bc5a2ad))
(k 6 9 0x3e4d11027c8f384840d46b73ccab689c4117036484b8f349916717cab45b8f354845a7454a128d10b45a1281778f32ada2e9)))))
(br 146
(br 124
(k 6 9 0x24c9f75b0451b440bfa1a4c2ed4268ade072911775cdc49d7e285115daac3ac52d27035f88b05fc0d1738a4c995d8499361fc9b51c0d92f1)
(k 6 9 0x344ef0cf479264fc0c79851b3dde28cbf4442fd3222ca364a844a592c1818690b724e5e7568c243bc5bb461e2fc9f9765fa4c44cbf3aadc459365d8bb116eb5fa6427e962fca3aeb2606f1))
(br 154
(br 116
(k 5 5 0x19f1b1770b11a4f8751828d5cbcc46d465d8bf2ed56ff)
(k 6 10 0x22622cd14993e2fd56ff19e29c8b89c0c9ea26f31e63cd3e4f4bf818799d72f28da20ea3fcab1131b5d99ea377c24346263ce6e2fcbb7f845afd56f9))
(br 66
(br 124
(k 5 6 0xbb0a38b91345b243fd76609171e2eb64cf438982898ff13784b254755)
(k 6 10 0x41cff3c42ad1a4f86d4999278c5c2e67a32546262712e57e24cb73245b99267ce6270308b46c64bc6262ed463c467956bb74bbc325462068b5f8c92fde2284f1235d2a9))
(br 58
(br 178
(k 6 10 0x1334fc5dba5fe78aa442d76889e2ef17e17333898bf2e4ef2631378c0c48ceb44c226f14cc0d7ef925e24c20645cc5e2b789855bfc2dda70f3c5d2d1)
(br 116
(k 5 7 0x34d0b0b97990f78aa47896e3fc8da670942d76ef1a61fc79a2c9f9e283b4d6ed1)
(k 6 9 0x1235dbe4819f313094c24bb05b4fae60677838bfd371fe77aedf2a31e2246bb3adf250d3f52c991bc444f93893389a2e06bf)))
(k 6 10 0x42d071e683cfc5c8b933cc951836a4c7591198a0e8b5fa270305bba67e1471167a46ef0d3116f374946d1084a8d920e253a8d762ec84bac4ad434990745c0d7ef9))))))))))
(br 146
(br 94
(br 124
(br 85
(k 5 7 0x38a548517645ab48f0f334e2e89a948483447157ce626b7)
(br 78
(br 129
(k 5 8 0x9140452b44ac9c464b144793ed30b132a8264a6c698a73d871195165f936b7)
(k 6 9 0x57a4efb26626d5e2be4ef30898a58ba3e4ec3109538e24d98a22e9f939135bbac2bc9eade9f798af2de262dc9b2145b95e4dce60ed3))
(br 71
(k 6 10 0x1134cc578af79909295872724e15357d2d3983893a94af89b4c3f827ce2c14264e22d8a4253613745afc1c537459e56e295a703)
(k 6 9 0xb730cd322c2161281a6c7584fb4e2e34cc12de061f69513ef3264759a2b716e9b849cc5794e568bb34c699bc629de69c8d32163090df034d875c4c2fd324dc0d6f29))))
(br 128
(br 85
(k 6 12 0x26aa0bcc1ed2a0b785c3c8b16ebb12ad3a793622d7f3117619caf2ee8642e66619e6a517e27c85a55e6eb)
(br 92
(k 5 8 0x13a9f8189557bcc0c63f9ed3e13a6b2fd6eeb0fe20ec51fd3ac31215b847a555ed3)
(br 78
(br 172
(k 6 9 0x12724ec322e91a0ed3065117171a73b6089b918b734c9da6e0f030ee13ef30e28334d0a4bc4fc7d0f3989f938b71370f27c8389b5bafe06eb)
(k 6 9 0xf334c69c9c759cc8ba770304dcfd230514f94e4dbade61a21c54eeb34cc360cd441da63a4c334e1e9388514e4dd2d272fdd63ad075b4911d25b8e94da960741))
(br 155
(k 6 10 0x47a0d5e4dbec3f916f330c4264626e7e19c53a2d4a26a8596e8b60c0c136993689f2f84792a9f60b4c4c84ca555e1cc8b53881906995f90b27f23217031034fd2af31035fadd36eb)
(br 71
(k 6 8 0x187270a57da173321683b4cac842d173b6793b83c0c42df61f6c320e9b26a136e919ebf85a2e06216c141da753)
(k 5 7 0x7db0c53bac538e92dc4199d4abb097aee7e214b784a6c17eeb5b936538873a54a8b))))))
(br 132
(br 154
(br 96
(k 5 7 0xbb0459954e1952a2ed5b030c99e88da7ca76884a9955aeb)
(br 117
(k 5 7 0x2e4539364fb4426c9f1369d6889ba6c5ab452af315632992ad)
(br 103
(k 5 7 0x2068f3a42154e2453e19b1b4d83f9164db453af30f34d976ad)
(k 6 8 0x3a481ab456936f3079a7c2c6369b7495b3115a7489f2369b79c8c818ab2b71b7992919455972510ab34ad456b26622af1b13eb9276467b))))
(br 148
(k 6 10 0x2ed9e2ee7e9b0d30ca9b0955794ec12dea626c5a972b79fbac559a63d8bb6784aaed82ef13a4c8bb568ad50c5dbbd4e274ad5b8eb41c6496b3f48d3703)
(br 172
(k 6 8 0x24e8db3c569a2eb09b3bd9e838699e6569a29b75cbca8875b449bd4536136d113232536812756e13e4dcdda723)
(br 178
(br 145
(k 6 8 0xc33ac8596ebb132428e95ba6c2549ba9a062dc2899232a6e7f1b2868c8952fc57a0e165b8771d35319a42cfd034da748ca166989f2756eb9)
(k 6 9 0x7d20e9f9d69d1d6ab2e475a7f1b1865d936758fb192f334d1e30cf33ad3a34ceb5ccbc4f89f26ca26493221ce910264a55822044ccfac96794351dd70b))
(k 4 5 0xc109b7989b75875a6da72f)))))
(br 129
(br 77
(k 5 8 0x4d48110f9489a9b637311575453f94a365653b23116338d12053a0677790cb2cfe36a5)
(k 6 10 0x9d8c88cdbcf69f29c183191fc2fe6260c2d3e14b19539312964f8a74eb04538fa5050b47a956e8b13223d2b3454a1fd1953b0c3bcb752899948992548ca9e36bb))
(k 5 9 0x9b2ad3313148d371b0af9989f19eaf93833d5b9a94a9f14aab2b6a3a6e36f3)))))
(br 102
(br 136
(br 129
(br 159
(k 6 9 0x22c9b12a4c9625a84a9629b32ca4759762ec9b588715b937146715aa043d9163cd361c57616a50d5a8715a5bb24a89c5d6f114e595263ad463ad3eb9)
(br 168
(k 6 8 0xbf10b4fd3c115e22fe67070b74797e2b4b94f84f91ead4cbac4a9765895a27c42a9d72cf08b1e64ca6e6e48c4d98b4f27de2a5)
(k 6 10 0x14155c9ea6b530a526576519374f17e286eb42d3e1e29929576286eb102bb5b95714b3d2164dd3eea792ae45ea69b90b41c7891ea5216cfa7a2c27ea62669e53e468399f09)))
(br 104
(k 5 7 0x16ea54585ba8e7e28e4e27eab24e9fa7c4fae5d6f3)
(br 79
(k 6 8 0x33e6a314af9592b4c42be56cf9388b13345bc43d946b918aab9fbcc5c8ab2825aae5e654d33282a88b99fbcde2eb)
(br 74
(k 6 9 0x25645e4689bc42569ab3e66204b9212ab9fbec559462049fa64939279fb3d5ef319e79878ab4b54c8f129cb92ae4249e2e156f12d45ab266aeb1334fdf62ade60a323bad1348c57bcde2a5)
(k 5 6 0x13f43c2ade7270a35cbac9f9d62642acf162a96428b)))))
(br 120
(br 129
(br 154
(k 6 8 0x3ac22d42cf0cf51aec3ad3e51ad46783ba8c9b5ab2428d9eb1146958bb3b8bb3163221d3b3cd36a5)
(br 148
(k 5 8 0x2ecb517e5d9de48d3699246b1062a053ab707b0f68b568ad2fd2ac9)
(k 6 8 0x2b49b0a3568cf5f85f9ac7f4db245b86b1fca74d83fa6d632304fd5ac93d851bbe462b4d1325d62dc3baec4da543c84daed2aad0995bb454b41)))
(k 5 8 0xa5a08b794a6aab0994a899295debb1354a89aaada2eb0c91465dc5c5bb465307))
(br 116
(k 6 8 0x67abe6af30b791c0c2ee167988d91f3123723085ade622ec5aa6cbf91ca606991768d9272bd1b7988b28c9b1024dda22644da0682b713fa08ef8daee06a5)
(br 154
(k 6 8 0xf304d956f3509626d25213eb92d5e6559291315695ef3649ec215423885d946ef14703588b1146b52e4518a35a903ab88b28c9e1725abcd033da8502cf)
(k 6 11 0x2070720677b3c9789b346476520e679e61e6cf778cf081256cb2381b24b3a7e1b44d9266496f3f0992dd7f2313f4d96f07216cf818818c98d9ed3116256b3ddf29)))))
(br 86
(br 124
(br 129
(br 120
(k 5 9 0x1fd261fd3651916c90f289b142dd164ac5ba2d26bf2bea797e2fca1a1e7ebb)
(br 78
(k 6 10 0x2dc33ea62fcc52de5219f099a8bf2de829318a5ba2c4993e22e935f9274d59e1dc7b1fd92a31929b)
(k 6 9 0x9b15f3fa8cc12dc51916bf17633cbf2ee6a4d96f291291264fa8c8b5f88b5b87922d8a4dc4993751c9c4f8bf49b15828f)))
(br 93
(k 6 8 0x3bcb7999432de470912b9392d998ef49ca350e2e47c99aa72784aac99a464bc75a4ca348d438b9234ce0ef1)
(br 117
(k 6 9 0x19f0905bcbe1249e26324c58ba3c28e4e12633d4727898b71826796e8584a746291144d7eab24e147275f8a33162e2fc5292655b145593245ade26f1)
(br 81
(k 5 7 0x93884c9d92f321277a4e49d7e4249b89d8bc9d92fb0efa58c91c4ef999e23c46499e9d2ae4f13)
(k 6 9 0x11713e5bbcc3166620eb71116296ef11e26283cc456f3379a268b062ccc8989d8bc9df607b4ea534b13b27089a2e969388b64bc5e6af)))))
(br 120
(br 136
(k 6 9 0x3ae7af31e65d84da64f375a5479976699d7173bc4aa7a54666918b12fd3d9f95d136146c92dd17671a645c4d4a4f48b17227d925fd445fcfdd703)
(br 129
(br 100
(k 6 7 0x1eceb1d6951d6a082ca6e527d14652d3626d3e28cbf21f13458932267b3ad2b3107928c3ca2e922c48b28c27cfe539e52aa5)
(k 6 8 0x41c69976a50875dc8c6884d9a65dc1d6212ab904da1d2abb3454b41262127132fd6e2fc989a2b74c8b716f0748d6329))
(k 6 8 0x16eab2ec4a9de68a647792a1571368a945dac4c90d394869a5592314d31a65dca469b262e295a307)))
(br 136
(br 129
(k 6 9 0x257571173319e60d0d3f192136b15b9825fcdc146bf2d59e50e521368742ea61464acfb49b066e8f13e698955d87f2449f13f424fe950fed1498bf2c4a527d46b9)
(br 119
(k 5 8 0x23c519a6ab2ec28cd32ed822ed9f091a65d9570f15727)
(br 104
(k 6 9 0x2ac42ae42ded396842b4ca30b72951e4fa2e662bb291d645946ab14669ae67e0ca7f34cab28e4ef3)
(k 6 9 0x1565caee6675bec9f9d693bcc79946699d693851bcd275c87da8cd33ad569f09fbadf634ceb49de717))))
(br 154
(k 6 7 0xb52ecc12066982eccb0360851976ef1770367ac4274eb13acf8194f08567a7e623bc8da524ec0d82c9)
(k 6 10 0xcf0bb67bbc6798281b2434eba9f8c91b4345465db3c2c576c1778932dcc90c93d83d916b7368bb42d9e5d06d3456e64ad44d9765b99e5fc8e0729)))))
(br 98
(br 124
(br 78
(br 129
(k 5 6 0x3c479242898f32667aa724257e26b7186499292656ebf)
(k 6 10 0x17eeb15e156f330e4e3cca72add613d93bcda71724234d8215f2115f3949cf19588b93255c9d7e1395595478a95a3130fb07ba5bcd5e284af9983cd263dabda707))
(br 158
(k 6 9 0x79abc9920620f3322f2740eb2a112a4849bd65426d0f350883a273322f27143034791155a9440d324cceb11ed30f303538f327d5e0f3579828f529033ccd32bde27d)
(k 6 7 0x27c9b9135591744cbf98a8423e2ea511744dd61e6af295e226c78a96064045397ec111379bc6ba7d)))
(br 136
(k 6 9 0x78ccc3052b031e2608d34ce0f21055ccdf64acd17988113e7d1765593f79a55e216a8125478c85234fe073d1e629556344ef3982ad2af39381ed2aab5d89522e79a95e32d)
(br 120
(k 6 10 0x1233ac75c3c3cd3b031d6274d15b89317e9e8bf48c5fbad3ab78193d0eb5796e9d83ca481897a06f34e90f1a234e4307a0a948b8c316eeb878a72947996e9d81845d3a8127c1e69b5aa560ec9)
(k 6 8 0x24675a74778759569d68a6490855b465a484a0a6b4b24268c9cacc0d3aa52423aeba9683bbbc83c84eb14a75c9c7594a839075fc0d3ac9))))
(br 136
(br 150
(k 6 9 0x1f5173bcb90f38b84ada68f1769b779b45cc84589de798ab30885c3d333ace63ac679d6f3938759f695a1677aad76951464d9563cc79b3cb11e675a4eab4a94ad1)
(br 158
(br 62
(k 5 7 0x2ec296069b13748445a0606b713e14a6d81a42d30d3183039b9e2ef)
(k 6 8 0x4ac2468a9475903ac8d127e9bc0e1240c951d69f5c881a3cab26681cdc40da6b9529b4679d643d3f27f033f881b3d3f7788494a42a9c345d68f11e428d152ae5a65d))
(k 6 9 0x295d28f055c2e9e4a4ab1a6569521e90894cfe069b1360879fbcd56d10d14793e3f88f69ae4859273bc79c868e146c11e64dabe8634d4f49e7e7d)))
(br 120
(br 78
(k 6 8 0x3cd233ac44d56759870f16e192954dc1c1373b595921fc648d152a6cb7a089b2de521d68f1d667a8e6b03)
(k 6 7 0xd126d0f0f26a9fc0c3bc815282c53703948f330c83a069b649f483a0641c83a66823444d96f039499211f0f13f3ac23caacf40c0e6b3d))
(br 116
(br 82
(k 6 9 0x5d8b9345e70b13e77c048ba1634e6e5c88f9a822d8359137413e847cdc69ae44ed27a08c1346b31b9e834c8b609a35907f3b9166993668d053b03)
(k 5 6 0x3053b031de81898c0e52991091770b7793f2364ec8c4f98651b0606b1))
(br 128
(br 100
(k 6 8 0x10f49c2566b0911ea511e1cd2b2d2421d69f4089f26c8123d2a7d0d328d2a778ef45c919d735398699467714695938a31164a9947741c51a6e069d)
(k 6 9 0xeb22d3f19e75c241d68f9e8eb5f9b43ada23ad469d12a9924e49dde1369d206062069d90903246519e626e069d688ef13b031461469d81b468210f0f18303182619e6518a3938c326ca381a766aa5))
(br 154
(k 6 10 0x2543459e8532428429de6d1679d627c819e6a136a0430d825193d19e758f6d1798345e67db3cc108168bace63ce4e3ac28d4258b3c22ebe1dd9e28c8b5fb06069d)
(k 6 10 0x1e655b44c120677b3c8d92740d3a176ef9790391d9479883bcd2a34ccf7780f6f34aa7606c913a13f79cf6961373f085b04eb9ba86345619fa742e96e176509a2b740cf60729))))))))))
(br 150
(br 98
(br 136
(br 121
(br 102
(k 5 7 0x4fd562955e9503da553795a7c2ac8ba3d4aa911b4f91b4fd6e4fd5627e8b1fd4ad1)
(k 6 9 0x8ba7e9f344ef116689de14a8b2a4d13beb287116788ab11b3f8832ad5e3c516a5aca543be3615652845dbc9eef156a912655a555f13))
(br 119
(k 5 7 0x931ed5efb1f650d538d8a525caba2e26ab10e89b4c6983ea64a1a964210bb0a652abb)
(br 125
(k 6 10 0x12a66bfcb92ac55a2c2e44c9cd3e1fe9fa5d573317224e2e2a48d94956af14a61936295571b15611a52b044da652a24cad12a438ab5fa6552bb)
(k 6 9 0x1234cd772117669a6661cac11a715dc5c44e6a42cd344cab68c04619561333315624c7f26d332b5d8ab34d3e2ac5d9f45d956b530c2ee0e34cbb9f8c326c4baac2952abb95a6552ff))))
(br 128
(k 6 11 0x344b720e9797e4bdde41c1169d61a94b72ada29912f44d4a15e4fa444fae45d91668a9583351d65b84cc860e3bde6c91867597644cbf5b89d1a73f1fe5cc860e44de6bd)
(k 6 9 0x2b42ecab999871b0d1468256832b4849d9e6d10c34786d3455a1a2ada0c5d4a16f2118669c5d9307)))
(br 90
(br 128
(br 136
(k 6 8 0x91aec3fd46fb10ed33cc28d5223c528eaa31d69f5ccd4519fe85a46699e6ef08f4f91a27c4aaac55a35723ad1328cf314689aad4ad1)
(br 94
(k 6 10 0xada46c32ec5f936eb25e358d33ae265fadc7584aa7da6116ff14b3561b0425d3a34c9faedff0707d2e89b1369d23c4baacd613fa0917094abcc2bc975589d4dcab7991f26b3349d8609b91bfd76e9)
(k 6 9 0x2ad46ef09d9571351b44558bb77a64849e61fe971cc619a6b9608b9425d203bb46273911ef30a368b054b350737989b10b7fa5d2a4f826e0eff548699234dbcddec9)))
(br 132
(br 119
(k 6 12 0x156e91e69733c799a6c11567f92e60a642add2176e9988ab0ab2dd126792ef31e6e968982bd1e669b2469889aae4e2acf33ed0b4b90b34c55d0d7711)
(br 104
(k 6 9 0x25efb3cc4bc1c7d9d3350eb3896e839e674ac42465bd85e612a9f25d8212e93bcdd2bd1f64d48d4ba4e156fb20e3d8714bbcd9b11)
(br 94
(k 5 7 0x1612644bb0626890d3838cd2c5e615eeb34c49ccac360a542ee4620e954dde611ec32ae26e9)
(k 6 10 0xe92229891174869ba4b94f907304748d3839174b16264a5c74834dfe9983aec225074cb352b2120e5d833516ad11666a55e6116f330cab34dd317))))
(br 136
(br 119
(k 6 9 0x14655c6cd3256bb039c6d564d857ae455b45461fe991fea35dbec2ada22ec9b98a270b22625c458da890cf3992e959e8679cc8f16e4f54b1b0939a5124b86d52aada216e55a252325dd2f3)
(br 104
(br 121
(k 6 9 0xb722c4f53f1b0eb4fa7eab1a61a5161a56f5916222d9e24f1b4dd3e11f5b27f3744d6e7d0be89869a3c9b22e6ea513708d4a84bccce2ab9f8fe07b4aaad374f8eb41d1ecd)
(k 6 10 0xd307ba1a164a5a6eb136559335183da8c5ca2623d62ab26c55b3686858679d72b057b36c6899ee6afb))
(br 74
(k 6 10 0x8bca42a5865d9d6b9067956b99582ae569b9e92b42e62fb11b3ed464d931558611cc971d28387f98aa586858fb2669fc1d311071ed3255cad76ff27a25d074fdd213646cf43d92e83ba59af3)
(br 84
(k 6 8 0x14aff0ca3351379889d85fead2567fcc4112ab898ff8389b9f483b35e6e917630c5190ebb262ab7f8bb1618393599a8df6b9)
(k 5 8 0x74bcc25e262270774c8445d351f6ab26aff5684dd9af37489abec9abad729f)))))
(k 5 8 0x254ef44c4dca532246bb12ac344d7aff16d8d9fe30c4aa6c9992abb948c31e69b09b7faed7b07))))
(br 94
(br 128
(br 82
(k 6 8 0xc32ec5da6c759762ed87071763acbb35a26b7116758955d986c111649c45c4d1e2969392e6b44d3a42d3908b9a97556f3)
(br 74
(k 6 9 0x212eb34d3e4dd5ec129630cd34b977070e65781065d688de9f4e94708b75cd556f308b558af2ade62ad862ad76e9)
(k 6 10 0x1d29b1d2ab2a4a3a464dd6e99060adde68390e5fdc45d93654956f9069d2c972a60e1566b1565d79847abc9f60844d2e87d95d275089276422ae2627c9d6085dc7d2315e55c4dd335)))
(br 124
(br 74
(k 6 8 0x2acbb1d6698ff5d8bb56cbc2ecd3978c32ee86c126e13f3714aab8bbcc4d9e661923136ff5d929031aec9b91bfda707)
(k 6 8 0x1a212356aecd37f87fa2455b441febb918bb58ab61f55055bcc2ecd37fc1d124cd233cd5a3cc79b4c4e9570f41da2a5))
(br 132
(br 74
(br 96
(k 5 6 0x3fcb120ec31e61cdd63fda69f1e64a5d6af2c22932f41dfebb)
(k 6 10 0x48d7625c7b48da67584baac226d19abacbba1ab44e85d116ad2b36155a6ef3094bacbba1929246ff4d8b93fda7070af25d5625d862ad3779891bfd76e9))
(k 6 8 0xab2c260c64619d6698eb5bae4919e6778ab89ba417665345821f6b94dcef0aba1875aade71356855bcdd335))
(k 5 7 0x275e62a45ca5d864a5770713355923153335d85d89b25643654d586ff))))
(br 82
(br 136
(k 6 10 0x1f6a915e5d9360feaf7983ed56bb98a545d92655936798ff3cd3e13545c647f8b8ff2ac55cc5f2ad1e626ef347a362bd56d1)
(k 6 7 0x464ad0ad4f9174a8b768c1c4c95a6887f28c5d8d151cbc5195e55bce2e12a569febb08bab4d178bce0ef9))
(br 74
(br 136
(br 154
(k 4 6 0xff0cf7dae43ed2e759f2d10f34b99ee9)
(br 178
(k 6 9 0xfb1d2649332109333cab136997d8af2ade72b1762ad36549371d67d9e6ab98be42e51a2fc3acf32aaad32d1)
(br 186
(k 5 8 0x95a0eeb44cf311b68879abcab95a6c839f679aa43ada30b)
(k 6 10 0x7999ea326c4d9d61eccf51afc26e7a74aec7993e1cc79bc532af0f39587dafcbb1f679a16ab988fb4257220e26e56bb749d42ecab959a20fb7ca8c4acf9459f6ab15651c5cb22bcab4d89eabde68d))))
(k 6 8 0x5da641a29915ac983bc441d322b593090713461228c7da46ad97813323789febb838f124278abde6f9))
(br 154
(k 6 9 0x444225f6a314642ceb2a4fb88ae4519e60eb589728d88b442a4ea3fd0946ba43461208a711523acf34f9d6221a30f445f2ad)
(k 6 11 0x68ac40e2b168868c3d5af90ef9482b4b988a7c4acfb3fd5a5c9d2a910974bbeca21e3cc91c1d0faaab5f275)))))))
(br 154
(br 102
(br 136
(br 121
(br 92
(k 6 8 0x10915625ca38f9f73f11b558751453e46c81a128da7d1b3108fb45562d48d88d47e7ed14fbac1ed6acf)
(br 98
(k 5 6 0x11b27e4dd1656e369f13f8d93f45aac389f646e26af)
(k 6 8 0x236a09e2af27e6791375ad4418e222c8352845cad2a26c4ba556ae90e23ad1e24e9fa5c8da7eeb4ab44678cf8d8a7b2454ad51e0e2973ad56ad)))
(br 129
(br 103
(k 5 7 0xa92c4262a35f96a952325aab449a12465f62a4912154e2ed6ab9)
(k 6 10 0x13646d3ee90f64fc644988b4f89b126a72365ca7c4f96a26d1a8f3691b0ad2556b2913eb93dcc4628ff56be4988a72d5d26288f56a9416a8f1e25f96b3d4a8b556851a7e5fbeca712b4fad572eb))
(br 125
(br 141
(k 5 9 0x26c8caacda3d9473f15e344ada5546a50ab28ca79f94721ca3aad7eeb1725692acf)
(k 6 7 0x4845c93d908ab3fcb951cfc5c8b9908b99fbac7f97255849ae4ab5691915aff1199fae5462bc54ab4b91d64b95ed14651f33))
(k 5 7 0x254bb11b5195b4fd5625576ff0ad958ad34431666ab89be4156ad17e44d1f55b45f2eb))))
(br 116
(br 132
(k 6 9 0xbb12325e82b915e5f9765593744d9ea10ab5c88da2e81a86a211b2aca2b50ab28ae66209f8dbccab2fda28d089538256365ca7de616a9529d7614e33d314fdde4ac6d3621689a5d56bd)
(k 6 8 0x4845a8cf5dc6cf310b2ed234fe42232a50ef5297abb14aa38dbfc136bd11b5acc45393629c8b5d91b5aa96421168d045bfc45bc54abb14e2a447a247145af63303))
(br 132
(br 121
(k 6 9 0x714aabc204714a83db3d4225c2ae267b68ad44c50a525314a91b2369f12eab68af444cee9e8976891326267c6d23baae47c877a848dcc592ad)
(br 141
(k 6 12 0x13655cc481b3c6884add42bcbf4690e559c4f60ef8ba35122247108150bbd9ea30819ee7e4664622f5b55e621138195577a859e8504fb3d6233c779ed92ad)
(k 5 9 0x1ecfb07b81a167da4c9b2ec7d9f2ab0b15c9fe899f61263d90e67bed5b2f)))
(k 6 11 0x3454e5597628dfe2fca726cbb2462fc35ad4bb29e622fcef4659ea381c6cf3095272d18982eca1aad4e2ada30f1464599e1269da184eb3e720d122ce33955c4d5a12757c4de6f9))))
(br 94
(br 116
(br 132
(br 69
(k 5 8 0x3cc8b8a78cc0ca5a071318614ec126e53b3de626ef344e965d853a2453cfc53b06071b)
(k 6 11 0x2e53f0b08d4b95e2bc9f8d9ec2d52e25d0310b1b53b0c296ff9187fc8e061d4af1867795f4b28633a14779cca187598c0e369b08539844efa89579134baac4b94e4d9564bdfe19e44a6c3aa5636bb))
(br 128
(k 6 9 0x226af0b585aec5c85494a8b619174fc22d52a555852c7c7fc8d773313e5797608b9fd1ea561c9c9188b9b917478a730d7303)
(br 129
(k 6 9 0x1124d8ca5ca94539729bc8c2a54e46d862888b32826dfe26d3e5fc6d6b3109b236528aabb53847a94a76182148f4f9522347f91e8553cc490a8229ca24fd0260a951719)
(k 5 10 0x11b08b8d88dcc642f30a7618ab30cbb133559760a989a2ca72549b61c6e42ff))))
(br 128
(br 121
(br 74
(k 6 9 0x2ac8b8ba3f330c18b93791c2429c8b8bc0c1a69d4b88d2b284ad53e182835786896aeb55c9c4fd562bc22e6ea72acca6489b9573f33d6b21)
(k 6 10 0x45bac57c9c33d162748cae52e16a9d2e53e40c90a2ceb5389fc85565d090a6c9f08b75a9e6e25e1f73f90a6c9191f75a9c8ba3216a7190a7d3a13aa709d758e69f13a528d342a5d7227e9734d566b))
(k 6 10 0xaf15775a9c0d70316b13619a68f023e7368d0c20c8f9ce86a7758226424aa7da656c0d75781a2f4b22d869d1214f835d2c89a2d8612397a9d76ff))
(br 86
(br 121
(k 5 6 0x8b1565ca6e6b2363ad5646c55bad171304bb44c13a91346d1695)
(br 141
(k 6 9 0x8b25ea588b5f8ab89a44650f6758ab34cbb87916951765245dcc6962bc43aee5e2ae26750539565fd05194485d93653cc519918bacc5192a245cf53e85)
(k 5 7 0x778ff4fb4ceb24648d3644d0f3ad564a577431235d8ff6984bae5d72f)))
(br 96
(br 104
(k 5 7 0x4ac6d3ed313746c9ba36954f91b53bcc46d4eeb)
(k 6 9 0x176b127422e365da9c2ec45c6ceb53875c4c9d1e64bdd737077994b553c6e7a27c22e365da9e328912f4588daedde3ae9218646d76b11a675a7c3ae1e45a9e6295))
(br 121
(k 6 11 0x3ac9512ab91d6d111b4a875aada227c48e82af25d725d14e5591313e5593653c867a48c55823a2d4e898c89ba7c89a6e19e8b8da9da211e77aac4b9d6a75c844ede973ac98a2d2a85)
(k 6 10 0x39a07310e681b3c75875d0475c8512226ab27c4da9c64a5662186a707543e6275aad721a69f29c255f677a6da24fc7b48c4f4bfaba263285))))))
(br 136
(br 86
(k 6 10 0x3ecf9559ff330bb558a57d822d0e8579c6c2949329f17538a59bc0c6991b7dcbc7da06bf08b558f32ae361a29312eab9389317e47a2e0713)
(br 158
(br 54
(k 6 13 0xc304c636ab2ec4fb4d6a998a961bfc6997634cbb30d0e44c47ccd56f90ab9987b29636fb0b94f861ae67e7c92945e6245d4b031724c53f13f4589fa8dbe363e5e2116a529e06f3)
(br 70
(k 5 7 0xff3cc7cc3c215567d8c14fc52dbde71b0f32d572f108da9e620f6a75c9173cd4b03)
(k 6 11 0xf34f8f12ec9722d5689254a9061a06975c92ab508745c8bb0d521f6872068dbcd4e40cd315b8dbcd3e4c446dfe799f73f55a1487a32a5)))
(k 5 8 0x959f7331a67d8d330e2f2f1a6579163ccab8d8ab9388d916a781c4c2ed823fe3693a06bf)))
(br 124
(k 6 8 0xeb2ee8697c3c4a5264cc94ce51607168ce5571317629c4eb4c4394abb87921818af12953a4c3a89cb4d0ea589b0429dd62ac57c9e26f3)
(k 6 11 0x262876195685186ff16a61a2f03053c667af3206759762ec951772f44cbf46923465133242465298317a588ba2caf97a268d2464fd233066647dd648ceb246c94a8af3ae5e89a75e701)))))
(br 98
(br 136
(br 129
(br 121
(k 5 7 0x2b5162e56a9f15798a9e9ba9c46c45a354a22d4e2367b26c8b5aa5422d6e4ad1b22c83ad53ecd)
(br 77
(k 5 7 0x7f4ca9c919f241afc7c94a3ed06539374cb342d4f62d53295)
(br 66
(k 5 7 0x4acfb2ec2355a548fb4f98c538a7468ad29d2646c4654e8b4fc5c3364222cfb46e6e99)
(k 6 10 0xfb07b228bb22cd248d0246abe6313e5691f1714e9ba643d96e24cb716a8ba7cad348a709f3d96e66ad50230cf113eb52e8ad4a517468bf2ec5b94e65116b1a6e8d26e4c52377ad53361))))
(br 121
(k 6 10 0x3e45a98645cfc358f9558832555e13f43aac959827c8cd9fcdc7cbc5173319a14acd4a866cfda227e5f26e5392a8b156cd544428af66d6e2e27eab1565f2dcab9599fa2ddf1b)
(br 125
(k 6 9 0x12653cfc9f89583aec334b54c90a9b8932569f8877caedfe4848555ccc17663778ef91889a2c57b354a26477a42bb6085313626576632ac5d9522ed2a214a953b0e7f1b)
(br 124
(k 6 9 0x78847a2e664ae1ec308f99a26ab1562836343dfe30de258d173c64623eab0aa33bfc56bc666bb2da7f8ff908813fc45a568f998a707d5494e63176877892b44d56d3)
(k 6 10 0x9f97661a4634c8992b2b18669a272183bc443c25e573f619074fd0f24225657335d826656549debb0bb34452aa532c32567793330e7eab8d91b13321055ad4998dbbc998ab8db45a6ff)))))
(br 124
(br 144
(k 6 10 0x24c50d4e7d26e2af414ea944e54e2ee467583fe56a7818c32728b3ac57916ab89adc50df626c26536d3132a0a668baec4cb0c4ea527fbed2a30c95a4c7b13a948b778a2e2707)
(br 148
(k 6 9 0xad15e55c9c5098211acd15e7d68ce4156f39388d344c1286731741c4e626305073ce2f030d130444d3ab79c8d344e5e2ed4f30e0f0f)
(k 6 9 0x1770f22e818eb1570f22f03538eb12f78a2c9caae26ad1234be1e1ff033acab22e26b724e818699d717559e2f3022d525dbc52a1a66188745bc62707)))
(k 6 11 0xfa2d51a16b0709d4596a68adc81bccba2dc5bc0c10389b0d03079c8d156ca43ac54b0e1e2264ac860ec9)))
(br 136
(br 82
(k 6 8 0x45c5bc0c7f91b798b5136a781ba48b89b08b55addf20cb3746c5bbfe06ad2468f9e62ac57bcd1a54881c6d369511a4d96e3ecf340d1e16af3559037f8af3fd033ce36d1)
(br 90
(br 70
(k 6 10 0x206e909b1f6630f6ab95a2e7983da6cf381a545d839c1dd645c9f798bb81ae4147331571b7d84a9733f79829cf73f48e062ac8f14647c0c4ad1fafbcdd6d1)
(k 6 11 0x40c814844da543cd6ed113240d5a68895aecfb40cf34a840a8c8b54826516ad3456e344954d9144a90351976254d14d858932fb1330354822e06ad3a479b456f65))
(br 74
(br 70
(k 5 9 0xfb3acab1561fe78be5075da644ad567b05dccd237c92e345033da8c27d724ad5ef3)
(k 6 9 0xbf5197657a043ed035f8f15da642b5d6c90a32ecaf40879c6d032468da5681bc5323ac75c6cbf64a6c4c8fb3ad92a9))
(k 6 8 0x7d3a4236eb14e8d5884c533033cd6ed114e40ceb11af368ae42e656172d1468d12b5360a72268b7cab4b904ccae0679b456f65))))
(br 124
(br 74
(k 5 7 0x4cbc4898bb878fb84cbc8484dafe06485f620490bfc4cbc57707084a7cab5e840c24f14855ef3)
(k 6 12 0x51890af56e89152ad0459e60df411444d91345bc532b70fe779074d89b9ff215baf5123cc79af479adda2324ab226f109f589a30956a142dc2edff073ce422ad5a2ada2a5))
(br 132
(br 90
(k 6 9 0x12e58bbcbd1fe2f4cf28ddf1b44c8d8d113134636bd97bec2f68216f3133c5bc1e530313f282ef8d8ef33c64cfe4e46d41908ab8ba52f3)
(br 74
(k 5 8 0x77a267dcbc40c2ed32ef3d9131b11a6489b1567b24e975ebcc5d903468a32b59226d7b07)
(k 6 10 0x46c0c64962ef2063a4892ddde5041e68dae5de3cda36558856bbd923242e5e63cd2f89855bce4e2ac5ba9cb9282ef8dd957a85)))
(br 120
(k 6 9 0x5ca16cab10b74296a3cd2ac946429cd12b41df1b87a0683a652a1328d0a14c9d32110f44d1ad116e4695a29dd2286954cc0d6b29)
(k 6 8 0x5dbbe36176bd236a58cbfc16a79af6430711b5284dc8d075e8459a2538bb26d4abd8c88b2d65303)))))))))))))))

end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [107] [89] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
