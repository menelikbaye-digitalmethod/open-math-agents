import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H3.R1.H3`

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
    (hk : reject3 218 g 4 3 3 6 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR123 : Nat := 0x2000000000000000000000008001000000000000000000000000000
def rootB123 : Nat := 0x7ffe000000000000000000000000000

lemma r_bits123 : ∀ x : Fin 218, Bit rootR123 x.val → x.val = 108 ∨ x.val = 123 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits123 : ∀ x : Fin 218, Bit rootB123 x.val → 108 < x.val ∧ x.val < 123 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed123 : ClosedState 218 (rootR123, rootB123) :=
(br 101
(br 130
(br 128
(br 82
(k 9 16 0x7327446a3a97adc25d3a4cd721cd398db0c4091d30ce62351d5cb3c234c39ca7695bfc6796e2e4c5348b73163a1cc9d2e4a9a56a1bfd1a194c512e679649cc844693a4e5ff35618274cd39adc286635798a691568c8976284291f55ccd6f1d27a1ff3d8891d4f50a11239906b711253aac22d0651bfe9a8d40c5c55a4e49c9d618b515ec37f8c32ac4ed3330e9ab927653e3a22c7761c6c8f8de2e46567d4c9ca76ff908a314111f535599e29f3b50c3ecf5fe69121b6a7a46d3b16e57bfe9a8d153a6851d6c37d3d3d8d8ab4643795e1bc8547cf6671d0974e8cf559394f44199e4bd35722729ad0dfec38b84bce6b733c67a4cb1aac2ad1e49c6367d4c46aa61bcab3988f49817c59a0a2f4d1538bce506ff95aa45149ca8acd4f423d9a15f1b9ed064e4945b9533d8e92714d29e5e9cc6c978f62e49394e9d61d0e420a74eb0ca288925b614f64efb9a84762e8f0a947aac3da3a97adc938a91528f152ab8eb3e56b31ae23f53668af47e3a23a475672b25e3d99a29e6f10242aae3b335b862953530c52dd32a98a149cadfec712b266336574531cf618cb3978959cc2168a83468a2cad2728a93cbc5152d2573d25e95d35728d6794128a23e82cd12fa1cf4930e627b2b499bc49a865353d36a341734d90a4e4f5612434d95a0dfe2349322c998972363e9386f0ee8d8d9cc4d686ff13d5491622d6e25aa6a347d4bae586d122e6196e2dcde4ad5e14f532cca991f9da1c3790f1726695add020879dc7c18b539796f1d1254f6764e59a315458ec5d1e0c63162f3b2a72b5585b854d3cde55c74a7a3ecd63843cec5bd148d28a21e772d16e2dca937861d3d2b578c92cd1f1d08b24c37a1c439668f2e84d4750a30c6f9cb3636f9)
(br 97
(k 8 13 0x2e4a6982990af1cd8250d2e8d0d52e52e8792f50c734e63620ed508d37ae6662bc4eadcad8d52e4f297142cf8b89714350b3e1a8b08b5091d16e996299a29666c6c99aac26e66d55abe441cf99988fa24f91f637a9c46b3c99afc41e4e436667721e2fe668bb5808da6a241a51acf7fd0c50d1a7c86f8389d3348d44c6cc6a91273ba36558972a572156996291b142732ad9a46c629115796f174d42be4e4854528b1f27b0f49e867b16b93a361fea6a5a8646d4549cf2a74eacc399824b56d5350d29aff54888897bfe9aa95c88d20e6f43497bfd9ad1)
(k 9 16 0xee95b1435cff3353ac713b5792b34dfe66aa42bd1a15f1d11ab954a2416aaf2e4cd959533b8af1722e51e818b8534ba46ae4cd54a5c578b9938af8e9fe18a99c758ec108f2828ead57243dae24e8f43c8cc7c24eb547cad9ab309dad44ac639db155e4edae14d22f3946b1499a3e9d88f24e2e29f334e4dea966be412f0d0c6810f63e4c68f1f2ab21a4ed0e23af98b84ae76f955b144ba2e29a7b54a755e049df67722d3a5ac34f92cdae2743e8a5b1656a906924f1d8ba24a293ac17fb2422c99b1d3a3fc63a56cd54839a74cd0b94e89d66a2c2351d0c6699f5fe2357211b4d1ff2b66aa4256ff2e51a22d2b282a911746d359ad14493319a20d1f1711d99a56a90b9436662bd2f12f8ba3e8628aaf21acd11eb995a2c579335c92f08d99c5c97a9ab095986cad9ad14b91d11ab9256a912b66b445ca3a2759ac78388d28a8d88b0e6c718a46abe671d12624e5606347902b52a68608540916b521a63863d3d1ea999b35f21274ea5e13a42cae3ab91564bc4be2e7ca2454b468627468ae43e9a36349e56cd59adc578b94b899ae60e2dc9399a3356a5c8399a69d5ba045b8de2e45ba3d02978b850d3357a642de5623e2e2b73b0b797c751649cee97868ff09b9987d316569d16f076385bcac46c6c3151a45902204c931cec99a5e2871b0de408c71fa0b35f2d512710d46cff45ce55e15f17345820af1a62e3e9a2ff54854bec50e424e48595a2c549060c74357c5c96a7aa69434ad36d15c8ff1174094345abc409212dc9b2434345ae5aa256a1a964ae4e50d2eaf27a1527d9583b9a231abc68a56969f686ff0a3868812ad66d72324f55293824d022ac8ea4d6727059d2e3a2ce7aa99582a4c649cbc90b5443a428da1ae56acf)))
(br 107
(br 103
(k 8 13 0x46586a51024ead4b91497d88de048d98c51916a592890a92b54945ca4e569510ba488110b90ae44eac49aa8653e16a192830d538da2ca5a86b513785a869d8c88b116a5116137b5a52a192824d43251036184a742ae420ff27215021fc7b50ad656b301bd6242d4242d569592be4a48a52867a53c32c9c529622556a4f54227573439294308b50a344f48d1b6369386d1168da1a9453e361947b93845ae6869d8c86f2e4524fab10b1294a12d8deb514a1ec8b4eacc4a56a2948d5ca5e570318258858a22b924c23693a567f10685589f52a1572523681b0c85a6afb4e859c2c28d0a93c6c255672b24e23c9795c0d6b0d)
(br 97
(k 7 11 0x4b5135309e525123bbec6094b2516d9785ccbe168dc1c41c7f91937a96368b097c2d2e0de49a22b91264be929cac60e0ee9560c344f52a32832c9452c653a1a48c974a5233495c93d4650d07355d4c8ccbe3625e9ac951929e1cc972765f4909797c3616b3039ace3e85be414a6fa7892d7e4e224afaccf9182529be6e14a8b4ddfe16226d824f54a6d0c532be44d4e226a9d3face3f03)
(k 9 16 0x2cc40e3e50b046991f4392185b14304af31e7631463b4e5e11ec131caf85c9434d8e3153d81849ae4c595846d2b4594ec71162844693740b154e11a3d95d31d0d6b038cbfc1cea64ac92be686698a1132d35990d3e4c70f2b30c7928c78c84dd2e1ad30c6699f21466334e1a28cd363ced0e40cb311e9512a1a6b34e903478d363c945791f19039bed1e2a68357a5f0d29e26e295a6b3978f91f6c740d1e871f223d8e08f3ecad534a85791f0d24af9419a614a4aa3e066f85854df70718283cac24b0b87895ae453e17253facc21e84cad2a11e7d92be41be5e23b499d9070de69ae65627651d2f95b4c878de4bda70b9283365f2b11e37c2e32c707785a4e8e92a4ad9a25f2b5388398f3b1a70b1a72b928378ff077dc352614e29d8f1913a8e8da63869a06b524e1ac17fac4819f25990b2567ca0eb125e85acd2a09560be497ace7a022d4ea57fc0c4bca7528815aace3229c5387b45c850312b8594ef96285896653a5440cf657849c1d6210ea760a746988b2ccd320f3b4389723e1640cc17fad61ac90a59695313ba7bec49d0b52c969a0b94b909969cc5c94a25ca596b4c3794a939587734c5192669a5e1a25495a3ec50a78f86f95885b4e4a1f6a334c938ca958e42ca99471f23e5782bce75311ed3bb8499a6952941cea643da6c537cadf20ef2514e264b538a4e16a678c8817e895264b52a2a769c7d66ab)))
(br 100
(br 134
(k 8 13 0x16e2852e1525364f331273dbee0e3ec7d6790719e59d148cab31d13247c9c99a8659a5c4e92e7d5a93b16a54942970a999c1c50be5aa2428fa567b1030709ca7b1750be41527ba687b21e0e59c9c50c758aaf0952a4a2abb4313a4ac0d4e18b214453212a3ecad11287195a8b145c8ba544a9524ae0644561252b1a1ad59e127818811a686a72d42fd435390e9560bfc444584ee83c853220c8725c8b508a91598391b7ca85aa1d4991114c92e711214452e7d5a820e0e4baa44ba2d3a16a60a1c9710f1f1fca6afc60bfc3f97e3fc909fc7cafed63e47fa2ec131d152ac3)
(k 9 13 0x679aaaf3fc355f2599f62a4b383b0c3e8a921c449f2599fc7cafc2a64238a5c1fd66fb04eca5530761a545798652982294c334df62bcc3295667c83560ea911f61861bf54ab323a10e61c24d50c6a58fbe542305271f27dc24ff08725e2e0fe65598ab355f283847d4e5fc5df6c34acf45791d4b844bfc4bb0c30d2ea54a8ab45cff12ec3242a55480da9744b0ca58180e3619692f10e55d4e7b094743288725d56c359841a04a927a6326a9ea94578892aea31d2ba8e855a54b0a867b0926e9a84ab567ac37c8af2248483fa5586b312f0a99aabe221175d1576d53642a57d843a949091d7cabc8e81f6a9db66e733549d90b0e0ec509519e9d15660c5c479fab312a4ec0c1fa97304cf4e94d2cc97a16c14a9ce120534e6bf4a8cf54cac2c469a186995c5c8e85252a62a9cf629c3693a8760836a549d67c0dfe11e4ba044bacc2acff23e2e23d668908ea0566c519e475529d5788facc44ad45091d44b144dce6558559ff179ea546094e4b97e41c975485fa249745a75860c68f274ff1fe3153b211437f99e62862a75162844bb14db031fa8ea6a908475166515e53a84dab31162c51e1869723a8b23d8aa90c38898230ca13067a23ca708f60c243790353916ff36a554b19))
(br 135
(k 9 15 0xb9334ff2160af9ed0dfea502ce82cd8d866be4b394850e8250e7aa57fadc2966e5c9fecf12ba6895d35523158e27a6f7c85ccac628c6f90c6d114a4cdf268b1c3457266acd6e0a531aa462a7af93442e6be3f890ae686b361c7c5284cda66aae526284909f2c51335096653e420a9b1cee56b909da357223e59d259ad15b99e3545c88b94b447c852541599cc8b68c6d87070a51fab33552629452aa51722e85acd562a511484d141c34521588a934616a516f8b8fd275621ce16b35b8142a599a16166b72ae92c729e29eab598195674f5061669c5e3a4acd12ccd52566885354a73638851cd6631dab0b18e53d66ab0a56392f68943256730b9a7c2d66b70a16892b59b3e120b12952f2de568baa48394ac7222204a15589314f49ae4a158acc8596623d432cd6ed1668cf29e3194346ca198d5219f1b45c845098a12b4f8585ca94c11125c98359a1c5c4845396f17a79370ff4f8588d8b7444a54e972891595ca922c4c12866a65a1acc08b32b3e6e254a5336360de3fa5572d161c94379aa3048bbe5561c4b141d6e3545bc1cc15c859aaccf19e99966b734c9d8ab33cb799abc2d49d49860a67475587cccd6e252a8ccd9e9b8e8a19668b89dbe526b11f259aac5c93b589a2b76694900deab549175199818c8b3796e9b22f3da5c74509a248446b4687596192112b34d5661b044869a5448b98739a1b3dff0d)
(br 142
(br 134
(k 8 14 0x304a38b38bb34a8ab23362f1f182bf1522a58a04da6a052e285f218a46c5d82af11760bfc2d51e15f173190b2ac962bc3e97e7b22e5faad021f4479569b0a929abf85a2e8d1362a60ecd378af92541c46be65e9b335267fac45f871578b57f85592637c845c85c9bd1e812852e1364b88357c2c5f890ad5729383b54274a9388a916502588a12568134c4dc0d2e1432b24cd383849cacd315e24d37337c89d10258b3566b70a12c656292a88fa36ac4a1136609629d928af2730b2332b8b88d274a10ee4588f1bc9354a6c51c3b8df5794ae66612c549bc54a4e932569392eaf12b81bfd6acf0499de6e0ff9ca7b271369ecbe0611a7725e8b26e9e9340b148553373796e638d8972fc214ee285162a3295488b2a52f47cbfb59bc9797e4a59e9312e7cade66c3)
(br 140
(k 8 13 0x29a3fe828925cb114d7fadc629623fd1f1fec5a0a9449542cf186588a113a479fe59528b113a4686d52a859e11ecf12e6794aab19ea0ae418b4d95bfd520c523d722bd2e06147ae582ab15e10a62a5d72b717231885cccd35b93329b2714247d3ca6c7c35abd56062a0e9b2b7fa9503170b95b8a9ce54719f378589323c49ca58faac669455292f5cadc4953a2854acf95acc40966235821fe9d1728d166cd58820572b35b84bd265b9573326f0b0a12ae675321656e67171265588b23da63786f0ab399666724d432b52b1c7f82d68e2a466c5e9e8f29b1f182bf1124e582ff5586f11f3151260bfd860814498a3fd1f4d2cd6e040952ab31cdf4f28e1526f8596e18e2a4306fa8155d3e2e8f16e6094531e9b1f028455a3e9f179c8813169aff528a10b14788b30d429d08b30d428d0b14796611e8b1fe6d50a959f03)
(k 9 14 0x15661aa4c70c37ebe47eacc5b9a6204c1819030ab1566ac0e9b5128552599512dca57ccf4698977ea06044aacc32de9a52d05522dd8e16a8baacc310995add66b90ab4b8c1526063fc7b141448a8dacfd4baacc32955216e9b294c16394d11f1730cb759899adcc3256284c15467a9daadf2c5126859aa678a9106c72cd6e11657d671b618a119e61acc5094af99e847d6f410cf282b730e92b3085d252614ba4d056ec71aa1be16166b56788b29e7d2cd6e0faa92cd87215c859adc7cb0d8b070c52958e14b1b3562e2a4ab2dca58185bc1cb3062a04b355823ec669aa4b35bcac618b76a8ab59855c6d4b1716e5994f23d1f52c0e820cf948d359cac679666ac5c59a0e34d4ac711b274c716e85a3d4a13a47a959f030e6293032d9662958e1367e9bcbf8d8fd30ccf9bbe4679411a6c728303529395054959ae56240c409032cd0a30d3a0cf47c0cc752ae440cf911e57c5d56c56081fd6e5599f1b16e6792f2acb70852a652cf59cac52982126a967867aac2ad9e57c6d671716e6085b9573324d4a41d2b59b1c5b98e2ac97add660daa530d822dc458daa567c0c52863a952646cc75b95618a5ba967a2369bb0d4667be54325)))
(br 149
(br 127
(k 9 15 0x3d962152895bafc53606ab14e2a56e2dccf5f8b72ae3e11acf2944599ab1478cf2949d14afd14acd50c6411b4d5b84591e4a4faa9284936787d2354d1bc57493a09194869a2de7a6d52b440de8f29d4a5b8a69830355b1411acf0de3f4cd50a96323048b96acf86826d1acf08b2322da3d9a3e91a1f48d37a95a22c48d424679a4cd1563795d5360628526a529a66a7216b4d1f6430d16e52852d364216d24d1aa5a0b44da16e8933e9229c40d4ea5066d3606ab1124854d5054ab762964b094162855a26922d45299e8b2a6536071f0cd29509238b72d8a52dccf1b4af5a8b133d7f430a57ea845596ec58c85356a9cb3e1a2dcae99a1bd19a6a941734d8c87da4b3da27521a1a503335565b9a223e62d34a08b9314d1a6adc2a56ed544854ae4c5152b72c2a6abc5356a458c523454bf54d37c64579635b8af2dec209547c6521a6b454a0b1458b95ad0c4ea844857254d622a7398b94d4a5215ac34284a59e8fa86919a185ca42a5a6b459e83)
(br 103
(k 8 12 0x12641c9423cda41a9b191265351e4bb443e85318d424cc589435d34527868a134566166a1c64aea2e5ac344a94a3ea1ad1052a847d4a89d295660fa9d162b524295868a568c9d06af0b522ca113ab38c88d4ccb52731713345e72758687d12f0d0a52f9368d6892908d2c967211215496ea189ba7617250973388d275061529d508a59629d59c669e16ab323c2d8a697232869392c8ce83a4c5856a0fb4d51c34a4ca54a8529f442e42b55988d295a28393ae45097224ed13e8b16a9294948ca4a6d24b2d4f54a40c81a841c6c2b30939615b9f60615ea1292b159c953b09)
(br 91
(k 9 13 0xd34be4a5092f31d8a20c47a3ed36891b4648db451f0811b4a98c91b0da41d85a28f93a941630d31483a8485b44e62d4509543f9f4235f221a68c1cf95888b3e447b456b45252464a6b468aa541abc4e88f6888118a50b1c4b53d4798ed152850a74c50974e9f4504b13451e97a9566282fd4f54527a4f4fb29355f3091aa408d55488d6888d11a6aaa44698a20d0d6aa041651ad14b88b23e97b1c2864aa0aa40b28fa1aa946b460e1a641b449998a1f48f69842cfad141d3c3451a20d631f0a9398978187d23da72f52852b44939631f0d3284ea528970c53e93a7384cbc16283529250ba3a8d358d253a2ac9762d3d66b910dac9327c90d16649e1a18527629072cc975cd850222447d52598a92cd13191668d8b363b14548a92052e20566b9a08594650d166b929e8c97251d3b86a0d6222c7c9668f2bc3091a4bc8d2cd2c23d1a235364c88f5296c1ce8a2357247cb394a1a970c6499724a55243532bf052a3cb38c8a196729858b142cf986a0da2cd)
(k 9 15 0x4bcbd1f0a147d824dd8a6f060cee4a628b6b34c12cd0b68a3c11e831be2e1cc8f314d185abc19a814797e204869f28357849d068f15341abd4a2bc57a12bf0af849194359a0b2cd232a5a5cbcf62850d0e67d039c35f283d14348fa2847cc5e8a831421f4a125a549a6d19da944d885a3d4ab914a2965a5b4a53e868be4a57ec24de0a1378c79792746420e4ed147a94379172fd070908f1bd8e10ba7a0d661bcd310a93afe0eb9085d3d06cd49ac423cbf2bd0213666afc1534741abcf61f2a120e4bae49297262c24de21acd20eb949b5412b1f03e502fd8f97ea115912a6f8fb141b4fd37a6e1229a96b140c5309b682509823f492d347ec26328f1422a5178c85052d1f33da9c24b0ced8b1f528b542412a40952a53051e294c162847c952d59d3c52917609662ccfe1bc590de1bda73b4bc7c254a98f982bf5c83e61a294b31522c56719a7a3c3154a282c57c8a116ab945d671f2fd9a3e4c12325ca1a254813058a304426a6f9509cc435473d8de142f9304a6434c51827ca84b939ccc2d61a3358a31512434c76091718aa9528b5424cd1843f542628b55161a6f08dac94b177ca0d5eab))))
(br 156
(br 65
(k 8 14 0x1732124e30c2953a46ae429586c59082ac6f52d3c2cc47a94cf5cd84618cf5cd253d8bbec2dcb11565b9ab3b5792140c5888f33e17170af7c8b11a4c12747caae2f3b5286aa4cab24281adc90a070b1626084e94f7eac54b1733d7215f90ccc90c9c7e87ed3d670b09d2955e14a9d5659f1761853e16b331d9b2509d2347da962e4ccfb45c5290345c8f469177ed3d7216eaf33d030b133d7252c5e4e2bca922c578a567c5c2bccf52a74162af14acf8bbf5862ccc76680fd27586a58bd0c6794b037fc6430445ecef916f0716e67963270b73e8b133c2c59e9d18267a362f455795716ed3117abb3d721f29d8af85ac457aac22e66b76688babc5666e8ba4e630f64deb233e4f296188bb3dff0d)
(k 9 16 0x10b40c4e9a71722ec519a16667ae458b362f490c3a4c1c1faab7c828d1e28d5f170ca69942c7529170650af33d4f85aacd38ba06a59383eac4c10de45cb35789d67a85865041a6b333e2eae9f4166b750841c3facd62b769a75732519a7f8529fac3186cd5986991ab914d1f669a75724ccd33ed4b2714a33d8650d5f450c32ad2e2c54a194ab59b34ff8b8cf16e2359eb913ac322e50a86ff81c642cd071667b09b7c87d2de0f3b24e16e7d999f62cc4e942cf8bd155e34c698de5bc1cabb3d721332cd2eb70f957aac5587dc1cdeb1668b31dc126a167d1413a46abccf388cf50d649784e956712c42cd5e67a864e7b61861a2ecf7fc342426f5c86f528909bd8609d50b0d9e166b901bd2f175cb549ea94cf06f33d425c87f1bd8ac37d840c55c5d1e67834d63170c5378c555be447834d8b4f41cdec79da9431e7634e2e6a956294b35b99eb90909f2819bebe3f4a52ac45a066fa78ab1354ea859ec30ab5990b63a2ecd929170b18ba3ccf18e5986f2ce2e22e8f558639674f5b854cb17ea549d2359eb90549164ea94fda788d9565ca349d67b0c2dcc31bc8f8b8b729458a3d662a71b42d8ecd2426398614a469628f19e52a860640d17a1bfe3267))
(k 9 14 0x24a6f0549f3258ba3c8c867c45078688b9671985858b04f904aac582355f30d1f286c1e76af121869371fa86cce324a51725234d0b90c1c9089d3f667190d110ab13566685c969e4a52531c88a530d4843061a2c4d592c5e76b908f528b10b35591740cb35b99eb922e5994d8188f7d94d68a96320fb558d10d358a1717216b3b0a9418cb39084eac62eb9928cf2c47b86c9c346224a60e16f071ec588f7271f283ca61a16f0d141858b923d0d5bb44c70ab938af85ace4a4cc2951f0342c52966ab18e53cde2943464eb3478a541d5eb18cb34127a1b4416327a1c5c88a9b0352858c9c93b4450d6b036789392768858c9e2e34606cf86bfc49da2166d16691712743accd525a81966ab33d72334f92362dc5bb3652d1839113e42bc8f31d29588af23df2a50b7639a24b62eb90b0acd4a6884eac4d534c52d062f27929172cc68a6681903ae91719f03a2ae4688c12cc4eb3d725047e88f31ac5033454b270a1b3ca6a95a214b434d62e304b109d5351ea52869ab3e06ff18a49d338b847a960613647ac47f9f62dcb147a95a225ed116aab10e47ac566cd8c88b8cf3e49741e663e6762cca19a2cf1ee4eaf10e6a96e2acb15991949d9eb92162a4b5152d13d9562d4a9152f9267076a8af23c9b11eb315e4cd6f0758b3445d0367bfe1a75))))))))
(br 124
(br 134
(br 135
(br 106
(k 7 10 0xab0b29ab3c51d9e9d8cf2dcfa51cafaac94add231305795a71a882dd2eb50ab4c95a7398849ab4a5aac5455ab748c242a49dab454a6ab549898cd53b558b522e915bb34b99092d6861a73b11e2fcc7438b95d8988bd2c5494e5ad342d5535195bfc08ba6cce0e26b4b1324d543435f88bd0c45c4e7ac3)
(k 9 15 0x931324baacb5850aa66668b3c4ed5618cb361b34539a24ad430e6ff1ae3fc46ced4e84932931ae8989d9cd135391335e660ef4b25e12ab0a8c74d7998978489b0ea578e69768b3d5a4c4c3075968d13cac59b350b12ad9a2ac4b936cf568ab2dcb115624c9b6796ead05599ead8e8cd186fd94d94558d167cd4ca2c45599e44cff5bab4f216631884a2efd559873d16e1ed2b4db3d4245d1309929d5622cd15ba6c8b8b768bfc24d5ad746a146b91335c9dc252625250a5b097f8912be2e35c49cec6994eff1a634dff1764852d5153656ff1a62fcc60cd49a9c34eaea8c26573b0914edfa69c5d5635d13152578a92bc7d898932a5af3345d9e28f1b08b4da0f331364a5314d57e3f67b4b0cf29e7a25d3622d175fd0d86950c614331a9dfe46c31cde3bccc638d733466a9cabaa30995cec95bfc2cd9a57c5d5614d3ca6c8b0851cdfe1e5360f33166a6422e639ea848e9fe89a356e4c51729a9b22c4192e28689a5cca99192951394c4c2475179ea8586c514750c61d2d3217e80a64a5b066a4ec509a32915f1a73bab8b7324ffa1cc6ba16f130c244d2eaf04f4995618d6e9b0995f93683b0c2ac9330877185328090226d62cda482acb76693661a1445d6e558af67ab6b22bcff0a1a559ec31567f9863fcaf116c367cdc33d86b3a88cf059498458c7315b8278ef3334d569b055a0c639dabc4092b50cd36089da4c8bd0cd398bfc99b0e9ab5))
(br 150
(k 9 15 0x16e1d5622bd9345262565316b9fe266d73fc68c266a28ccf212bf0cf6baae4aad0ad6792b1f4915155e2b428a48ac5fa549a7177f8ab3249989dc95a6b16b82fd5a6bac4a18ab2c5a6c9848af25c9890648afc679ff3935c5fb258695142071a8c5d33488cf2fe62264578af1cd425687319283549463f4a92dd2269c5dfe106a9106a117e3fd42910ab4892a42cff4c542c96184ab242ac9748ab612d513b42d7eaf864a1c4392b4da5e124acc90faac90b52e8a6122268a5d5e286ad324859066493b50e0295984808ad3eaa5fe2624b952752370132586b512b38843a1679568912bca961856b556e10b4cab454b0c245aab75f84ad36751aa126713aaa4354de8b986910d74acea991860934cafcff959ae950711bd22264fe1fc8ba46524241cd1f999bc998ee4aa64f2ad558d52224c8a9165aa751326acac1e62268ab46191155c056acd)
(br 105
(k 7 11 0x12f12f2ad6b1d0d59785b936b58e858a4cab2de564ad170ea8b8b59d8c5354e64f50f2f64c24324ab2dd1e2dd7e2acb716a3796e4cdab012621967615654cf56199b26bf1312a6282726537cbd6212b3323d56d71a25a9568ea52344b516b299d8c916b290bf5ac766e34464ad65e0952d6534b4ee2eff)
(br 155
(k 9 15 0x2b49514537c2c5151aff10b256ff4c8ff08d48a4d5ad511a4a895589523fc4992f0956b3c4c866a45aa1944a4ca914ab0c21cff3a8ff21caf4a8b2bfc849fe875688d2bc264de4990f13272ff6a87d3fcaf13357b544392b4d9253555e7f93584ab59e4d4ff23692d1d3915ec5043a2c634887f98e72d561a84142c31aa4a5256199a65252ff3a84d99a933fc7f95ecf9582ba5997a6cff152cf17eb6925444ca7fb0e3a1421e62289a1c889429311398bfc16687429134ad2e54b3d5ab50de21c6f8f8d55797e7f8af1231315f4895f53932cd06562832a44a16ab0cff9c8a94d457cff4dad44788d5791f378a725c7f2666f22759142a9af9fec58e8cd12554a54205119e931267114db15ae226d51aa8d891899bc44c9e425136a85ad4cc716ab3ac84a9fb5337c7c398992459abf0652264f4d909495aecf2263bbfd5a2b2354b537abc92a124259abf2123555e2b5aecf1395396a2d33584bfe56ab098ccc5590e2ac8733e1335568c315333213352122fd87454a82ae67133fd0911b44c634888b5093154b0daa0989bd57331567fa9c21d430911641d2a15e6322d42c36282368a25e6ac10ffa6a8b112268388744cff56cc56ac9)
(k 9 15 0x257133fc559524cb34235fe4d52644c48bf48d5596ead212425fe8b87fcad5651d8695061aad2224501202ab4c913226ab11f4adfe89a3489add5a16e122ab2dc4cff122c350b541aaaf99a2e7f8873fc669fe89b545f9313081fccb133fceec33a86a9265596ecd09397a6c18e2e45d5618c835babc6aa9a26c932dcab35455d34b208d94a6b430c26890b4d41bfe562bc9b0414daac3fd365fb0c8babe41d2b8f8c35f9fe831362bcff24c9b5585fa6d860b1a6d4c58a356e598e84d50eff3349aabc3ba6c26d1f6691347d0e4ac9b21dfe1dcaca6b2b57aac44cff9891f2be660ef139ab0e021ec89a1c98a6aff0cd21e5e7fa4c1fe26227118f9feab2267f91a50913888a6bfc8d68add5ab5031bfe2e4e49eb0d098f862a731f0c71d9d816b314bd16264c53b2d5172629cb0e3635d454e4329136a8af0e657a846193137aa58a22eab226a94acf4244952a586558a277212899aead998b72fcd73fc2bc97c266aad0a96b8ff8b9173fd358485fcd47f262a961a5499a2e0bf55a44a9048cf5398babe2615a2856e54c5dfe0e2ad8489515e8f9355fa848da628faa586d5055b5c4388eaa556af99823d524ad534f54210c831425318d1aaf8b8439c455a545b90e5855ea18496f22e8fa5c44d1747e7aa11fe8fa5586c508f2de2623f1343855d1447cc5fe266776188f11a9757ad696c9)))))
(br 146
(k 9 15 0x2be8e6bb0c95a3663a94678a363ab45b8cf958b78b8af30e16d52063f67641d3b15a83cbd260499851ea521c2cd4a4acde43abc1bc6152b5e16103af9bc62abd864ac498875999457986d567cdcaf86d6a842dae959b49d8a1afc758a4ad1d257090cf6bc2dfa40d1121281a166f23a4acb340e127f122285366bb3d5a256809b4c510b44e72314a9959136bbf682216d71aea521610b50abe56d509da166f52a123f50b6bab65aab02bd1350aae560509d636c3a390b04f40cfe549032a522424e6cf10b48aac84a26b75692b40427a96a468e95a02a122681a1622d6ead6aafc2269bd74da41d1742c42d13b6aba3169630ccf549d4fa216a5106af186a996894adcd54dc8bd2c44e96cf53454cb6562bcc32062a636152a50fec333e967d0ab4d8c354cb60210e4de1252d5ecf0b726e968193154b54898444ff0313c774daad5a0c288adc284cf4456e8f1520b2b12b42da856f29077619315b8a12bca915eb767c6c1febe16ea52229b8f99e224c557aac0a13291f2f4d95f5599e214a961cde3ab515f45d474389555857cfea1156955892b474b723c57e028eaad6a4ad0103fa6ebf1d113af91ed76281956f2916e21e2ec713135e524ec3e98b17638c5475564a48bb1c9ca3a6baaebe6f2560a1a29cc94ade3a6b824d431d63cbc1116ba1e7644e8e51ca092b35ed34f8592b35c889431d97a3d4a4449ca56a517e5b9520915b9f6722fe5713425aad3)
(br 98
(br 135
(k 8 12 0x25663c2c29454a0d1e1d4994d92b20cd30af2d93713378af13122f3d5488f5792b2273d53b249aa5680a6223ca72be7aa531bfc22f334ac29c9b3c8a228e6350cc5fa13131c4e3a44cff9eadc0c64cc4e3a2cc9b22c7e9fe3613680cd435c4298d37314f5fe202838a798d349ca62fd0638f87f22e273d6ab0c4c5861871f44c80a632b2268094a44e628d1fe4054a4ad336b87f1be26ad23e958a91c4319668994662cd9a91f2732b14d3c93b50a83317e863ccc31e771f0c65986f63c4e3a4ecafa771f0fd7fcac9595f59c4e7aab)
(k 9 15 0x11111155c05352624cd1147d011ff316191f4ac446267fcc42bcff88c05571d202405863348fa964d69f1313d89809f11a98c73d8fb5c3fe6aa69093fe7a44d1f28b173fd9a3fdfb2b226a68af2944ae273546895c5c6390259c4c5791f1b66c0557412362b626859037f889a1c4acad89bfdaa031b5e3f3d0216275f3795e7fc749a8578ff133fe3ab5618c313b529034459a1673d849037fab4446121be671d06766a7a1bca77e8cd4f4fd958a72573514e59cf55a0fec32a66f0c659d7cff8ec4c13d99c7e222573d0de444958c66f848c74ad4efd898c315f5f15f899bcff8eb5d573711d978fd858c78b91d13d89b5dfe12b2bf018ba9daa3f52b2267fc040de7fbf53d89a56d706f45e9e4043fc4ebe4ddff1d55b4c538af12b57c4d1a20e4c63ec3242ffa682ac22556c381c7c2adae2069bc7d874d2164051343a3442445c4d0e06f2cd0f1323ed755ab66a3fd070c33560f110ab529ae61a0e52dfe23c4392a29495214c6ff12a5295aab84c7c2bc9728e762a484a5e862128f262d514aab9990930c7fd0ebe4ecff42697170d5af8d51ab5f6191f2048f09e52ca715ec3318af45b550e2968f2964c442c86bed58b94b21447aa5fe2a484a1444c45391094ad174b966ad55c4e7a23d1b15e8b94184cac25d1230d5f4de7235441946ff26684aac4251e35cc34252f4b0a7425567fcde7b1f7e8538a947bfc4ccff46ebe9bb0c28a9ba375f6193d4dd2b7f98d3b1454b91f6194b22695d4d5e2bca2c4d0147a3611f2b7fc5c2045792e892be7fa142962e5a94e8f898970c350a149da66818978ba242bc7f5091e204714bd2c56a7b378f840a5c294b5a5a3c8580aae3ac9))
(br 106
(br 128
(k 8 13 0x22eb752c5795f5bb2410e5bc4cff5ab4c4c44d95e5b54343d2d6a227314857e45c5b97f1329629ebeff2bd9210e5f9565bc4da68d1315f86f09b2dcabafc4c5bc5c3c903115ab341fe8d5f8af879a62ad9a648c91437f99b0f56d348b8a5c4c52ccd8bcad215f911051bfcaf4696f170afa590b136485596f136985b95e2dd4b1722669a867716e579fe2762bcad4cbfcb7898a5285868b113143435b95e50d866387cf415ab5888c31fe6185fbfd1b418f9032061b49ca3557410a52bcab9e91a56d2e262ac95abc215395599f130a144d5e2356a2867731c8b2867356bfc31b0e1f35)
(k 9 14 0x64a9c44d1f1fe85cad7eaf19248891186c98faac30e5a11730dff2d1fe61bf63e4d4958d34de72fd89a8448440e6e879ff350b784891425ff2d8f8a10aec866f6189ab46495a187213e921508ad1225699287abc21ea918d6e43d1140c888e2ad55b34818ad5f88ba0c5b95e5398ca364bfc22e81aacbf2852218e1e2a450946632869564b0e3e272a117e6988b40d174ac9bce542912821f64244857a946199c95916504c69150c3c2868fd2d215fa1e1ff3743c9baa542ad242156912be9621cab0b74895e69c5e7214a7eaac50add0a24461a54ad54b26273d18e4249dad4c6050ade5b2b26e96ab484909244b516e852a4c6c9a98569531709b4793d52aac63856cb62eb715250bf6662b431b2546285390c70f0c6c96185b95a5a869953531dd934d1425a95a0ada6c3d6f291522a4c92856e6316a698b732487b4e7a2dcc34ed0b96a9443d4a43d5212287adc87b0d42fd838234a95bb4c33656156cd48afc9e9fa4de7234cbf95a8466852d7ecd95ad4ae96a5766ead14b5751a6695d568851fc5b95624542631dc50aa45b98656a2e7a2944aaa455d5f4aaac4996e55986a17ec3c5685fa368a2449ca2cafaa45596e859eb262731))
(br 102
(k 9 14 0x42c85acca92dc4c55a8088badda2a509b24d5a1364791b35688d12cc5389759a1429c4bacda3351294b86345d4e4f48fa2ed15791b0fe8159a55861a24adff3d5b8b323ec32b435dfe892366388f12ec34a88596e7956cc44b91a26c41adc8d9e90b28641adcc32ce5ad10b396c054b0f0654888bc3d2a23e955788fa543a92d4acc5015496ebf02ce56879af3506ba04919abf62617efd25a4ad0f5fcd63e23cb32724b4849ff419591187c7c4cc88d4cb38f9412ce26d79e835e8296c7c8b9870f25687afe624d488848a95fa8e87ea7b13b28d7236818d789a9c3cc266b3703ccd562888851fa9a9e6630f25685863a2f3354e3f2d568a92b4a0a1432a5a5fd148b847c6d2b2233da08c396a9602ab12b0ab9ac3d024744996f0f23a8794d4750f5ba3c2b91e7d11b87956959884441fe3b1398aad5a2563fe1f352572d13552d2d95a1eb112945e5629b2b2b65ab7689170635bc6cab11a0c6b72629b52cf24bd03111862b5571d0c69d96611e7fc444d96f1b438ad1671155cb602b5)
(br 126
(k 9 15 0x4e6274511f109b7a2f135591d47d2b0faa2c4d6e4d44a61f0747d86851292368992d43e3ea16185fc4c6b95f2b55a5414313a28c90a2c4d6e47c9ac4d5647d86a1428b74ec87193170b335e2625a812446494f118faac958ab89894b0cff0c253827d4e1261966ab8f8c906364c7e2ea15285097e87b0c8f89128626ab0959aeab8991730cff157378f8c345c89aae1ea54acf414b84bfd56294d747494c260e14a64bfcb71ae8e81933b4749f33538ff8b89506d2ce7aa584aae3e2ac7f956c9055a9e6f350c92ae3a0c132a1c84b3c35c9153a12ab9ad2445dfe0c92ce3f0914b1755cf626ad10a34d62147439fe1bcff5590f6196e855088799e44c50c2557355691321d0b0ea43bfc2c61e5fb3c8d97e2a50b0cf5f9431b15250bfe1ec3096b5e661af5f3fd4e2c4a18492d14b87afd86ab4a88f23618f3b42c56bfe6ea10e644d8e479fed30b730e3616e49ab47d16630d2a30daea1948c315d458a161b5dfe16f5f4ec4591aad0f25751a7d16e57526a163c3c37a124ed5f538a71ae26e1ec34a92d25b091fe13c5b87a9d5a2566d18c87acc44e7a35cc247ea64f14ec750aad4b311175b84e52ba2c4c9892ba2bfd6243cc31fe3fda64d61eb1428438737fcd52d1fe5b8ff67c3d5a17e699430944c87abc4d48bce542ff09a9d57e45cff87b0c44d7e44d3187b3d2ad1)
(k 9 13 0x46d0b83b0c4bc24548a55592b7f8ff47cc4294978791733c97958cf56b445588d87d88d155e12f450a98dcec4ee22ab529452ac4d9531b6183e94a5d13150e362a6a198e3e9926226c77a1c4426e8618e3618e3e2b59215b3b90aa5ff0116e468a922e53a355618d921568d18655a6cb71fe19d563fe2e3fcab6b8b783b4d422345496e29d1aab0c655b24468c73fda6649f446855b0cc74d883c3d6e2ad173fc63c1da6a1988b31329714f3fe22ab047b04a98b8a955b260233c4db0c8994b2149995adc2dd4a44d5616e55a6d1e40d137f8a51368f236aba96ff5084dd3424c6c5b9a6a689b88a3c44626ff3ecc444c636194a26ac3296a5a98d314b53478a7a3e6555826e5aa919e4789b3285b2cedb4b8d854cb4d312f2d9920b69b3284d96cc93ed2dff015a82fc46d3754a8626cf2ac11aab33c33cab89ade1e2ac22d6eff64a1446d261265fa65137f9374044dd33136790135c1fc914c8971fc9115d9b9926d2154f1355cd446cff31e2e558ff18e1dcc7af8c77faad3643c96aad6ea50b78d898a34a92de5252c9485bd5c2debb4b89cc5fe23e9b55ad55b1d)))))))
(br 106
(br 134
(br 103
(k 9 14 0x16b113fc889433915e1169b4ed724a586849fe8317221445afd622e499a6cc3548116716188b23d72a95a8931d499a2d431d08525cab5c9522ad622bcab24c5ca5c5caa56a2e5214e44bcff9c9d4579fe8350cac2acaf2d484a5cee172b554ab42e6229893122f3b276ff4180c2c398a548b8eaa122e42c9b3aae67214220eb284abc51d531d4837f88f26c8325e16b99589290b8bae416ab989a62849dc5789b89a625caa55b2d17215250b0cb99c83b9425ab0cb941826b0325d86b52e602254a942440cfe54c4d5afb0ab0eeaf4c8af5083fd5a5c96a77498ff0933fae455b0c398ff9cabd2a0b958a5457a644e55e4cc3297f4361a85162d4ad266a1a761073b95ae499a86af286c34b85aa4c4852e4686322d42af0a6234e610237ccd160b5909645aa1499a268e9fe6f49ae4a88950ca5a9c43da867a2668b83b0d530f)
(br 131
(k 8 13 0x3ec8b32422df63ecb532493afca89730f9da4c69a5a2673b87adc5448b8784ba54a97d94712ec981b0ca593132666a38fb116b516e25ab7a3afcc99d85fd1cc961c442d4c91365464ebf43e76206b5122c943ca5b4d6e0c9319175f40d871d2da34d223ec93c0d5a2c5092bd92212c921f3310964c0c22d7249d2243b4d6e3ec5cc3cb532496992879f75f2968e9532574b84b4c34c775687764c9d261930310f5390f4bbed872f07da4c3b992c334e5e4cca8b0c9987761cb55e2764f097499a72b2a649ccd95a5449b1d7f0b)
(br 75
(k 9 16 0xc9474579866523b3d24e8fbf41f701324ad34c43cc934e76b730e5e30e3a8b0c91d65e4be16772164753b5b9572b07eb0e9649df65461e222a89519da4488ae4cd1fa32481b0c265b1708b1dcb99490b4bc97a172b0779490b95d8d9a42c569922547748ca440e52858c934e5e4acc934e2e430951de52889014a65f4b16b29c97becc31871748cd64e15f30cee30d2a710b9618ee9126a1165bb249194cbca5935958c9252b7a1c5e122a2a92645b9868ba845b9328b888aa5568f03bae5221dca8aa4e24cd0b4bd1740d2b1a68b50ca63b6925e244b53265243c9594b2dc80a062eb99d85cab430eb2c91861ddf640c619dc7d9925fc5d4615afb85a464e2b50f0714ab24879921e55b2f0ad69a1e1c4d364c5e120b940afd0f21637b4c1866f2dce20fa5ca051eb513343e4280b263b4d19221ec321f175490f45851234b5186c93b87f1f63ecc34ae972f27656a570f17e8790f46837b0d420de5fb0d92950bf3a92f568c3648c387a2c4bd1756972559373ed862b4b9122c34692726cc35a839c2485a96c3649de5213361a16bf1525ba664cd870f7e85f96a5cc2c519a6ab16a4ec9b45add1f31)
(k 9 15 0xd313348b24fb0b55699287c247d90323f4b3ed9287b0c7dc2c2b57e698256af26ce34b2770f5a82463f4b2675f2770f64c748095a4752b5a94b6484ee12ad15ab56985396b2b87bfc7d9a62b4b121449a448d14656a657e07d3154e9113248a8d9230c53947174bc51e26ff5a85397e631f66999287226698bf256a1ad4c63250f2fc21d62d39dbfc34d726496a15d3fc3cd3569130e642cecff5fa4c5a8992857ec34595f0feff07f7f8ff44cc3afb2424ebe479fe2b52b5bb4ca398664bec4792b0c6a77f85ccec5ccbc5abfd2629d870f54843d5a2357f171a626d7f0b22e69adc1628b29e1e2b5a6ff63844d563ee8e9d8fb85a3c938c90ef1d1224d8a91a68b569fe275f08b9489b4b65651c959392918e76214950b73355a648d38ea2e2615a9112d3ed2242a5456b1e16bf2668982dd1713a3a762fd864cca3c4cc315b3b8ec3c44cc38788531c8b5f88b14e61aa5926984c9a6612144752b4d91356aa49da560d35f266268b5abfcf6116ad1371d0ab2d55a34c568934dad63a7f0539370110eada5822e96a76489b69bfc499162acee2dca77fc3c3e8b9468a72ad22216ad16a649f52629cad4587d2e5361ff2d234c94aafc2a4a734dfe122ab3fd7efd1a6648935a887b4d13558b734c538ff54b24ab19ab595855b4c95a3a80ad536064a452aab5fa3cdb31))))
(br 128
(k 9 16 0x44c2b69a98cbc9da26ff266899137fb4c9d94da19861359899f3d18669d35ff0f0d3438de10a66afcc6618a72b4da30c2d4c9538b5324d34eadd1234c2be66699bc2be824261e69adc9a899a4345425353c9fac34b8b725ccd52c4d4fd3990a30d2e29ac518735a5b244ccde29a50e42831cd6e14e5b89dcf55f433189761c3c378a723cc6fb528a1ad40bf3b26affa18329134361c3cfb67866a845f8bf43d6e9d11e5fa8c34d3a34c8d1fe61b254e34cbf51d3434c9a62a6a284b99e8b9a6841add1e0d343ae4af212879a6b713357a3e8791f7db0dfa9704796e4e0b71d27421912cd5b9354f51a15e2766a6326a9ea36964ec7321253676632127f93d5367683212485254d69ec38793d515351fab912ec530df6a5046cd4319073d5a93b30c57897528e64f5357fd0e1e2e430e6a7ea95f6cf40c5c2043b9033d8b92f8e888a3a92a7a9a89ea6a8d25e9b0b20bf734ac37cf502b7a0ad49ab2492a7a9abed4a16e61b245296e4d4b75f99a2fcd384c5c8f96e2acb75f8ab2dda6295931da68bf11fa088b1a66498ebeb70fe5fc4430d932f83850cd444c8730e6ab524a2e4ad9791744e6afb67c0c988899fc5b9371f4483169f1722e95abc4498a4d9039ac7d4a1fa888a19a89b3f51198aad1726aff5f845d9ab71438b8c550dff4d3f42b489aaca198839a84ab52cd61e2624d54b177d853c2449bafc7d562856f1d0b72ac8798c5c284ad9a91398bfda6c7)
(br 126
(k 8 13 0x21ec326267c4c21f3133d86fb1564cc55c26162950f07598a9abf7f85c8a0a631d50adc37aad0b192ff54cac2249eaa592324a519297a58a9152a50a59595215e849732b4f44ad455ca136140a5e5a22c488c5a0aac4f50e5392a2e4c545b4c62b244797ecf898cd222b910f52440a84c56192d1532914f47d6140ce572972529c887d053962843d2ac321e88a72c59ea94245496194f4b4b688948ce572cf7dc5c899f68391d0b78ec1d4215689055d063a2ac69c5e7243df64e63e2acd395a950762885cdc89d048faac898589f43ea863a47e56d3216285febf09dd75fe0a5aea24a091aae9f4a15b91355c3c43d562fd0f85bee62c7)
(k 9 15 0x33c3891267cf4898c37db1422cb5478ee2ad122acb567c9433d86296ad5a8ad69992216a1c961e1dc71186892b5f73110f92856a1f2567856a1f251a664b160f2119215a9eb254a047a2e7ac925acf8985c9869717252c3b92f454b58a2a443d869511669ab4438c34bb167aa515256972cf7d862953331565f9476989eaa593130afa551a2ba66a566a21da61073d11f2d54bee622fcc31f6a528a23e5b311f6cf023ebb4398c3e4b171a67d91328a96bed8a3ecd314f87aae4a3160e2a4b73ec275122958a116a5116b71167b56b4c4a95abf09ab35f63144d522ad23a4d53a276ba892889d152cd1131da0854bee5aab0a55486694b0f4a8a7628fb22f2d4d4296d389d755a8d98b1c2d59e18aa54f49eb3df623d1d16a7db3e4a27a92adc6497ec31f6cf83c0c879075f931558d3978d343cc912e98cb6167f95d4b41e5a642cab0f652b4c9796ab49890b92c3ca6a0e294ff42e62c9029a56d0e5e67c3e4a25ead4760e8b908d312d62864a9c2b54a29aab64a5da69518a34d5a34c56afcc99899f138b91f4ac959078eae41934d8f9114bd4d19f1d839294d5f6ad11d83b145596e6785bb4cbf0daab488cf958cf222b514ad38ec96064ac2dcab818d395858b4e3a25e44adc2ad4a44c2e1f250d316e5299b2d9582c4b73e8d352d741f56225ad32247d529cc5f9565bb361f310b78789d4b4529130f0a0a254b1d55b1418a8fa95561435ba172526b3187827725529944491f16e85a5f25528b7839e5a62ac5fc2df6137312948f9f6838712228929531ae9cc41e2258a62cd96ab58f09))))
(br 103
(br 126
(k 9 14 0x43d8713404878b15fc9461a6235d318d848c9439cc616202a51873188bec8ca1e7d892986ab8e842c75920d7162ad9bc24c310b52e1261c3cc90ad889378793130e362034b53e2615e438e6ad53e16fb9aacc4e56215ab196898ab44d672b17d99243d0925a43d099aac4c97f8419ae9d18643d823fd729510a4a93b4cc852561e26cb30b9379fe9556ac410f989ec569ae65998d71ae657da346b89d84b26523ec7d9d43e9137db24514ee2266b9dcb37dab496a322fd1635d19618750af3a962ad35df69588c3413b25879197f87da6221298a75670f16208d4dc4e1eff9a88321e4c5f6163458c9d47da1f350750ea970973abee8a1f6759aab45f93343e3230c61cd430cb941ac5f69588b449aa3a928a9808ad13552c05922944aaac55966ad47456b25251622c4589d48d9c84a91ab156846ab47d64c365a50d1d0a561a77010ff468ff5889ad0d870d879112c4c9474688b159ab43591e86a352521e2bcc33fd1a15652d0687b0e2211ebf2ac2734561a4e7fa0d629511d23a64c4d1e5990f2a6515273fd6229ab8d2c4aac47f965868311ea985961a5e86a58c90108b419254d4e62350111b390a54590259b268aaf2529d92d5284590259ca68a92ae42e4ad52a4a23480a9455a466b130b12325ca965a9288523453d06950caa510a9294a53d2a919488d28a9506580a94809a21cd2a919ab0df717)
(br 134
(br 90
(k 9 14 0x10f30c6bc2c9592b87bfc5655e0ef596b88c986832332b1870f8b9feb10819d4ad405fe4acad08395cdc89a5d5e20cac9ff0f2264686344d0301618fb4b5190a330d5281bfdaf3515e8c8b924ec324e9da06ff15e7fa332b41859a1c49d66af12b1dd5e4ad7220677345fe8d5685c95e58dff2b11a41cec5c95f3344cb1a260e24f22ca999b0e1e49c3bc2c4aeb25666a712624d4e2a90ab9bcff9887760a343088f8187d4a83f8fa8f54ac42a65625c45aa61e254711f42a6c2657d8a98ca05af290f64d58646431c9d035892f16225d5e6515e7b1272a50358bfcea126691ec85a1c4b89525cd244c93acd32af156498eab911340cf626e7785bfd5a4c4a2cbd3522697893a04a961cb60223347075548a99ba32432669d8a97d9338cd841d663351523b946464a91dd1e535514aac5af1112647877585114b96116311439270ca38a1e122169911742e8b5d0c6519294189959c9c1f6522167789a5d5e11e5198450cc6584a1d3495419615349551c9c45946a928ea2a87037f881cd5191033dc9c1c4819791a28d62a90a32434d54bfc1ecb14d68e12ab1a6c444c535a98712b47da4c2daec9276998c61dc7d46e2612f35226619670b14327056cce624ce22524389336d57642a99b88b1531b4cc2a637138788b23c970ea468d2bf266931334991a284b11c511458b947aa6331d)
(br 74
(k 8 14 0x49d7eff1aefb1ff0f2324662e7fac41f68babc9cb0d4223287b0c87c5d8215e61a84c14c91730c4c895a32af8b8af7d8bf4648361d15024b519127968c31cc8b8cd1562182c31f687a641ce1e2fdf68cac6633526692a3249450d3b7f9732d0b999a2e61c645ca76fb41896ccd1749457972fb56858cb45c88d5692d58832ac5529abedae28eb1b0cd71362cdae7fcac1bc934d86f6183492b46963516bccc24e567d91699ceca894792c4e1f2911925a45e3347558b97d8549a4b10e6b95f849d629ccb483bec5c9865888b3ecc3a3c650645c970b996a2eab172bf13b0999ad155e13c3fac572fb568216992a2a3b0d572d2169a8ab19552fb6bc442a4973e8559cc58a2c28cd221f4339c5dfe2a42aa5a0e33154a647d22c5695624c8b54bedaec9)
(k 9 16 0x25ab121e30d094ce331d0fb1a3191ff2da3c4444cff4ce521168d2863a53461ca5f623aa11fe2e461966528ea349892b44c399173b4ce5244e3b6587a143fc969178c9d56226cb109b969f62ac7dd1c58b463275888589948d2843b917198ed1488929444ca4ac32c757e29b2913660c748e9961e444657d86b8b742ceb5924e26ceb119687559441a1f2905d24e6f1d50c949298684868a6c32b0d7e34525425422c45fc4430e22d1075619a3391a284cac84b5e5a1173ab45312861073968bfc9c8eac34248ba122347561c7445b5e3230c1d45522f4557919345873912d58b5df615961a84227398e88584ac44bb0435cc3285664b8d726c38942c354cc42648d30d31a389b2beae1629b2bcc3acb461f351421de627f9312634724f4d88a120eeaf1198b916b123309a281de2e2a5f6af1317db5ca686560c266ac90fb4e8fb4c92e1fc4d985032229715945cff5888d4663a24c3aa5c85a6455ac44b6669b888a1a1767097899d593451623ed1a8512f475262c496a66161334ae5285aad372528a24e3a92a2e15f4512f1d4c53212e0e671a2abc24e62d77d8731e4649c438b043990e4dac613353b96b1924c63a24cbf25e233311388bec7da145463a8b90f324bf4c849b5df7351134c9265f94325548425624c9270f1aeab2528e9094395ea122e2073584b249a87f21e262749aa655efb59892ca4598754d95f350af25d3221c9b5893546cb4446627f8588973ac468a4c439bfd099ac647f8b71fe8d1365bc96522bc7fa6e6b0f0fe4992e12f1142d0e848935c84668b1109cd15333557beda2ad)))
(k 9 15 0x285030652aca1ac8ab4de6ab3042e6aa159858a85a32912f52c0409d4dcc5a2598b140cd12ce3245d030f649aa442ce64e90944ccab37d8a95f848acd0355c44688206331712b52b452e19295accd1938909215288f2b47d64aa60208954c6501109448a956885a5ca95cc842a5f698887b0e3317162294af87893568b92947b80b4622103353450326a4ada24ae07290c39ac04274b35790f5284f5c8af1d4ad4050fb384eabca510929480b0e9693acc22d316b86d52aa66a166ad43c56854a5556254a95cb5e4220c93b0d012630f8b8b914b61c04a19f6d781c464ab511a368ab1b5921ae971221af354b9b6322231321480a2735143255484dd2984a848b93221612c913a215ae4242de332548aad6625c98a4aab0a998b248192b40e4b09061aad5240c23e4eb322ea964c0425d1e30d4245d2b549132271724a15641c961245cad661568f25c2ad22b31723fe5680a2e8b059a446f418b94b861051609bd1e1aeb9459b423d564baa6071952880c8480925444294ab9ac06962c4a12fc2a6a547973018cc0c4ae4e14aa1a5919818448e3352330388826b4b2a71952a3c0db1952ae423d724ad4aab80acc40e629294b3fc7fc0e3213264b5c4be96a52ac6498652dae0ca95cb48ba5645d2d4b1b1162a72b4981cd1c90a4d1a24c8f25c854954a88ae4a5a562572d297314f636ff80aa56b1d)))
(br 100
(br 134
(br 98
(k 8 13 0x9dabc9db5c95a323b92f4585d155531d1439394b34e5e9da56ff2be23e221de161167340cd330e5e13a489dc52d4ea97f83f922a722e8f22e2a5868b2163fd4e2a586772f91715650d0353bfc296ff5391643c4c4654e5aa1625652ea6a72d5fe21c912a62e8f36cc4579222adae4f5191dd864ec40adc578af548b535d02ab29a534ee89b0e3a1ae61cbc5596a1dd86af8585496e9111d99a86235534769a89abc3b881245fa89b0e2e9715e1dd3b4396e54d4d618a72bca92dcafa36c38e83ee76af85c1c2dd225784ba3e9909997a3e91618992acb70634891f43d32c38e88f02da3e4e4752eb723e28ca5c265e871524752212ead2729384b97a450eaf1524a832aa5163f5134b84bc7d0f10e1dcea1ad02af48b0e2e30c8f186204918babe16b3)
(br 90
(k 8 13 0x8fa1c3b966af13b43898d4d56d728a47ca2cbc9e2544a92e2b9567120e7d3d87d4f5351674532b0c29ad34995f5350725d6e0a94c92e47aadae202ab13344d2eb75793d4641c52e8dc1d871d24e4b8599828f898c125c6996634c97c9d824bc250e2cc5f13d1f2dc97618772640fab124e8cc74c68f234479193088f29e4eb3226618815b8b306fa995713226c338a5d5f17222608971fd8613b4bcbc1de6260a3dae20e95a32c1083959113ba5c222754b88f25c7b4cacd5f0b094a5e93c243ea06c29095f15b4b88834aa5438c87d05ba19a6770956993ca198669c9c8cc0c61aa4278771f543818b7296a729687898a929a7d21d1e6d0c33b81453a4cd2d438188d106a311a3ea2c8f5497e6221c29c8f9588f8ca044c8990fa8f8e8d314661d0e9a296af469dc29cfa618a5cc53b43a5582ff)
(k 9 13 0x25d0712e1dd834502c90b38c5cbf0ee5fb0d2e60cd4508af30e0e1865998861a13317f8839f5133fc2c4fb31888ff30c12b5b95e55a69ec34d022061622e2245d4297073538fa0bf2ac5c45d0932bfceec1a285598630d7f310a730cb250a5c2ae1221d4e619421098b9dccac19aa746ba269884992e59b5c59abe164c5fe17e4bc5caf3fc7f93250d1334e2e5f0f64b9d415f1d10350cd3a6bfcf62bc57c5d2e8b21223f174391742d5eb3a293b4bc609664bc5c2872f84a1c4382aacc4391ac18b8b330616af0c14c5265588725e932ae22264fb85b5e6aad14e21e262768711e3ecfe9323eab6b8772972921d1f2627f20ebf1299797e8b618c12cc349628f2fc4797e2a4692352e5987d21d831308723d662448725e589cd8210e559c434a5ed34bc2460859982a147d0f538b0c4d2e5fb0e2e0b33e8a9304975fc4c2acb34c88f2adf6d71294b8fe1613aa5d7ec385842cde31afc58a16ab30c6192b2b51981843e86a72acbf14e61aa69a7b045ce6b1478399eca5b0c630f661c9c8194361943514a139c654e45c990e66f286c351b05fe95)))
(br 126
(k 8 14 0x80a94c509723cab62c2c22c23c83a0b154aff15a0caa51571d80cd456894a14c5236c308fcae1261aae3a30c849f6ad25655b1616b30af16e28c732029d57a048c8ad216021428540a5cc110e284be47843abd5ab3a29132bc8995e182652fd1f3ed8644c8d30d099ea842bd66ad0b35693a2cd0e097a2a355e27587019a857bec57acc7f8af7d88f2bd4130d6654cf415aff36929286ff2662be574518658e14b222c8921c61abc44a3d6623a8f54c648e8975798615e732aca5a4e4ad358ea3d6623655abc8f54c054a116b72ac24f5b40abc4e95614142d06af44c4895f1d20224632c340a5c479861fe9122c972021be32465018ea3d52a5047522a722661a5c22d52465454babd0243d5644c2a54a5742c409571d47acd8b17)
(k 9 15 0x45c45d67271538c93116140c662e971079ea6226259c5e331116614aa97fc0440519459090f6af5988bbfc2ae0659c250a304b315246e2e59abc4c53255b5e6a2cc8da07310a94c622ad152818c1102b38bc6430c973062e8188f5986f22e8f35c1fd328bb0ea62a4b715e6322e8f8d8d72bd5645c8991b8ba56a97fc056a2cca90ff81cc45595223eab08b1b54e54bfe0611e8b2cc3fd16a18bc647f856a347f91f198b8579cc8f08547aad6645c4eb0cab8188ba3c5791f1b25623e2eff23e7f95e4ad1747aad530152c741572b1573514a29cab29656ff4a83caac9aa3c55a5c968ab9e91327516a58b917476062b42651e55cb443a1e16136cf498ac32d47c5c55c7566166af0634e956a515625d3ac326252bfca692f46c4b94b174591714e4bb0cafadc52aae062944cb0d1b186478f652a36ab0f623c9952bfd524bc811871b16e52d198ba3c47aad671d80898c2c25dae1dcfb52aac4e9322366d2769a1fc9755b0c4052d438998587da167346d8643c7d9868942d56b313d7d8972a455986fba68112c39ebec9babe55c4d6630c9d83c844ed134795e23c25d169d439561129d618c30db3125c31986a509128d4a2ad2e950975594b2971347acc8995e2bd56295fe29c9761aa67a294af30cff1fe53c89075296ef532351f1396c5c61a5e26ec33f861d3c80a632f2acff8ec0e22c5)))
(br 127
(br 82
(k 9 13 0x46c87a5a69b1c69c0c5a9a71f0b917298c0cc78e90318e8bd052d62898c749eb5d6a22ec527a4d91611f4b8198f1d69c4c4748935d6a10655b5d8623a1573566a9d8e21e8d042d5e47cd68683688ab30c478c5488d14195a6bb34116d329eab89a4f1d81847a7256a1ecd27a9aa5ac58bc649a895b342ae572d2071d8f92b0c1256a1b1c56c0e6ac509595aa11424ad06d19ab349598e45c4f64f4d81c7633091354855221e44c73a5b1c8caa4958c35594b2a58f2d6284265ac70b52ae229e8aba6c5ca2a9a879114f56ad166824f1b24e9ad2d6a20633172568b92b45d215a92145c315322669b2b55aa44c449caca7a971355b1e3b010c398889d04a6a524f43990631b16830f0af29e9a22caf126a794c6484a82ab23255aa6564b469c7c55a1f2b28211395d055610baea4c47541aec4e1e47d1369cc4a19318986ba2d09a98930a149ca424d4e50612ab95c658e11d18b4155862a8c8b2728769c4c4769e8f84891e50ce6262725b43ca09624e58683a185096ca99cc878de6311a3794293226ab1538e8c5a0a9a8395c662efd)
(br 96
(k 8 12 0x226ad424a5a27010b5314618c555c660611a21632ab23289a6295b158f1d18a1139aab495b158e08d56b1c5f9a64ac69927178ca556210f4ac64d161bf488a3a207090778ec5e6a47484a2f3556834ca5c4e6b174689922e8d428994041dd1a1de3b1762887a048095a8d10244d034acef1d5a89d284879ae8d2021fe1e26daeb56188c91aad119489ae878c70878ba13355699431c559dd5a8521e2450f5f9a69529645e3a11a3bd461e137290ee4aa1ca8944586527d6bad5630d)
(br 152
(k 9 15 0x1ae99444a0a0215246c5ca5a26c718e1b55b0388b142b66a5aa1616a8baaf354681dd6a8d16b0b888992d43a95a54a330306ba356ad33dc3446a122a45088d4a98ac7a0bf44350314e4cb1d3a40c8b91a4c8ea42b1d5a40c44b1c44d32a96295d55c809274b1366b8b91ed1e44aa4a5aae8b88f54c0d6b1d116429110d188a345f85fa2c87b455a7514b069b451aad43e5245e3a8586856b1cd11a2857e8a914b15245ab50f948711a45f24ea59b50188c344490a44cd3126a99a62b626695494b81c756a04e912ab8891a4cb1d8ab706d5f82f9a28d4285f464d10d11b69abf3a8a12ac89afc6d4a85f8eaa128688817d7f4735d0f46c34469115f9110eb3587b45fa1dc445ae950fd5091135d56a962888c3c8190388b5c54c042231354a071d22221e6ba651d2966bc462617e7512fa5c750f0512a696d794c356ac32222d63a4650f1b41cda236ab44662e2fd8608347c64bf0e661c3da21467725ac717e8b21ed1569d443da23b887c5c20e3269a1ed12f87721e69a328b424a1a1e698db170a724e3229cb78789369b455a85039a361e22254c4e5a8c8c32848d36a5417e6a88881a2c7710ab0a22d13a81a44c97e973595869a27572a2abcd61e2a75d4448185f89d5e3a12da39134bd61a59dc952a5aeb58681650d6384ad7e7568d143695a25687c24c38683aafc56b4c214a23ac3da3351134ad7e8c87530d13879093448fa1ec76988d2ad410618e70f469433536a55fab1)
(k 7 11 0x10d3449d20268b34689064361e21a8b5f90d69ab4c506294356c0e32688a5a17114ac819a71d43e1ab523280919688bf2d50f86835e1a8cad606c318e21f3b868c518b011325ac365661862b1c5ac35a62968c8b554c3606ab19a7e8fd88854c4469bf4c39a8c52568bad45488cbf4c563aacc38e869c05192d48cb1462887a3a2a5036bc656ac323247d195a88f9ae957e88b90345e231962aae9a89))))
(br 97
(br 142
(k 9 15 0x4c501202b515f89a1ec52b63151915355c054a2269d2ac5097f1b9882658a2ad1346d4b0190aa42fc5fc7c60c95fa1fa629255351b52abc46d5eb50ea669315aafe0225c5c92e57a944b94aa911f4b96a12e57a843f6b71f528ada949762a06331706592a322e40ca758cb340ca9915f8ca0626c54b92515e4b90f5b9d48cc5d3513587a1424aaf40b341cd4e2456e4051957a95424948dc043152e3344e912c53fc7c10244b14fe4bc3d5647c55c448793757c2c52e031b5aacca78b312ea58f85587f80d3c9ea031f11192a624954f4bc97cc6034b5a90729a47d2783a62b55f90712e37d3c5592e41d4d548a6b14a540c7c448b912e815aafe330315e0839d566af5095f1b4a6a5d075f96320f5f0b322e8f1329b331365f8ca2ccc1509313051b4b879172fc31cd42054e2052e5fa14166a15b95e4b89741d7e758c8972cc1c50298a0e599072cccb0f26283afc5492258c642152e41d5e133075fa859a1dcb32848fa5e8b91120e4ba0553191134ba0e59c3d8a46d134f42667aaf27b1f12918d372f29a2bf1398afc5f9071c9112cd0732cdc17cb3116b7102975492f498509d4815fc6417f4d99c3d6b0d)
(br 136
(k 9 15 0x13117e57c648c91998c3c5c9524d566d74041fe1e6ba020feab5485faa454c3c559272a572d79090f24e54c062e16f2f25e7f2fcd781c940c655c3e6213a55aa60215148bed0f21e21e8fa5cbf7dae46093a2e4b33050f4a88347c9cabd0f52c640ca9d9a91f2324d5397dabd0f52c062e1f65f92e43cf232cd48b8fe8f9015fa1e8d1f645e1e9568bf42d5662fd1f1f65597e9124a8c8639891959c3d2a1257da325fa4498a3250e4b0f09d2a64a2cc975a825c8d579dd4b018b8978fe5fc060625cfb05293aaf8c9377d93141d7e8313a107193ed4b0108da174f9491b3196625e2f0f68b344b96a26e832d4c62d48fa26974c84054aaf43d5625c2044b50e6548a02fb2d4319330f23e51e1eab59857a3e7da0c549565356a2965ad720e18c8b29f1ba6c3e421567d9fc405f72f818fb2bc8c852aa6af23e2969f4d7dce44953526b4b5a94d4bd2528b357d841a748d13a2734fa68af23e977ea06330108da94fda7c3e2ec50465029d25483a3441e5a8cd1d5e4663e13a5a8f73113a45d2a5aa5d075f857cb44b8598b366a1cb725e3e3155f1919a3350e4b8cd3f89510e8bb156357bec4e907669074aafd2212e9d26a8d12e8f92f3f95e4c57eb525e5fcb426b17579315f8cd12ec5132b52628d97bee0225a7da544b92f7d91955b144663e3ec42d3354e529797ad5af0d)
(k 9 13 0xd71356bacd0320659b1468b344aa4a3ecbf43e6213557cb4a7beca7c3d662fcfb43da2fd12e81850abc4bcbd662cc3ba0e0ff35599968e077345199aa52af2fd0625a8c8770e6b37dcbc25cee1f68ccd566af232a3afd2205ca5cb53b8b559cbdaf0d02a6529aa5df64b425582284949654b19252252b396a330d57935534949a20e4ea25d2331119434eafd5f83aa6a55acc44e6a970af9ac643452e252811673557bec47c8c9f6af409193ed1f588869f72909186846beda3354b855c951f23e2872531439a855efb15e2069b1952bf67218ab9102588b917250d3d4a60a322e4d10735782a49552ca52f4f7dbf42d46092eb4cd68625d1b4cc9ad0e6225d1b52c4b966106b325da343acc361e31466854c956a2058b410972342fd1b0d4e840a7425df62ccc1a5c356a232b30f23b91a44d029762cd4143a0c9d5e2329d0fb43d194ecd43ba334d628205599cd142be365590f3ecabacc9446e1e1dcd1205f655d359a47c3b8a929a818c8732a451682a6a6a817dabc9295999a6b0f7ea960317)))
(br 91
(k 9 16 0x87a963221ea595cb42b2a54a65614da1b1ca4a86a7ace1f250bf8198e53d662ce4b1d055a950f9292b0ab52cc494855a962f255484952b47cb44962e95b4c28317a7c3d661572d11ed343d8e08f5064ab168bf42d63a1a6668c725eb356c94599d4b54a65a514b510a5aca42bd6a2be2f1d8cc348999a345fa2fc5f91934e5e8b17e4c68e2fd198eccc8c9a6d18689708b4bafc8bc6422e662a6b38bb4c638b968859c5c2ce2f0d4ebf42352e81a421a65fc1c4655e5fa5e1a21ad36388d12e57c645cb4da246484922d359ab4869a22cd564048140c4b5170d132d15f8aec0c44d2e59c5c8b96222ceb0d16215e4bab4ea41c9746b4632cda2883afc1963ad315e2cc3db1c5cc8517878c7122b35590d08b5caa57e31cd12cc276267d12f8191d86a443452645ae5a6ad206132c745e1e0cab355903434d15fb364a47d250fd8ba07010816890155cb44595651d1d818914b545404ad08f89bf5258b83991e54d2e2a6af2a681a3d06cd68c642868b8c8ab92925689259088cbf5258bc3c2ad666887b639164651f45dfa25f0308d22d5a8cb1e3ad35291345c4bc8d8bc345998e404b3202899014763ec7a0aac45a1a22ca7818a515e2053aab0ea4bd029718ea6ab68d8bc64294ab92857a0c972362f0f62844d16ad315250cd8c8b192a1e56840b344094b2580c5c464ad28b0166840c064a2be97c951917e97cc63b0311e56847a950f14b012b65a2b50f14a6546c528809f51f4ba043aa1e45c40a96028f66b4425d5e2268399444d16466067b3a82655e89a2c42d9aa9034a5d9a4d82b8d29757b455a22d134c6022269741c89cc481c64d38ec356b11)
(k 9 13 0x638d108739956b30ab39b1d0392ab446531548d78187543da2b50fb59a0643c92aac9a88792bed8e21cb50af31e6afb18f0f68b343446bc0ca6a5668a0607387aacbf638559fc6b8e70f59ab64a087a958e43d67251661271752c663a23255c0c15a50cd66252b1c24e622bd4ad113524aab3ecfe1cca10a6c95356ba4e1eb366c247d92b0fb52c5d722ac5597e7daa48790f7dacc4a8fa848ad43df6c798887acc508d39d8d32fc59a865255cac5f9a634e1e2847d942ad9a8bf2ae56c70a1478d34390f498ad2558223ca7c3d671792824c7b21e6283a54335663ecd32fd0f21e63351a68790f10e59b4eb24c4cda0c95a2fd17e41cb3508af28a37afe6668897b4c8386f60afc37863d660e59a864a2fc8ec1c95a3a1bdaec15a85aa3c51e22bf15e699475f869b5d6b070d397ace5a12ac117f072628e99b1719ad123a4755e66866abc8f6bad6322e4cd1726684ac1cc157ce429a9d3364a4c4b39a883cb5194aa4459866accfe2e57ead07b3051e41cc157b5df70d)))))))))
(br 107
(br 130
(br 97
(br 141
(k 9 15 0x9d9cc644e60e3ed07628854e48b12b513167a5053d50ca198b392862acbf59c9e0231632bd23250e52a08a3294b33ec2956693c065a2e4538a74c98a739eb443990a2545664a856787324a8c9193ca16464e44f93a5ca160e0ee4da33230de9cc1d8e12f7e9842653e27ccf48d467314e3f4c72e6b229cde7f93d91a15a242c50bf5194e44e90b4c8992749525ea17e9cc2ad2242cfd50897bf5a2850734c96342c8c42d2a3f47ecf50ac959d2463885598fb166c0afd2a27cb321e7d8915fa54304fd4fa867a29452a7d8a0fd2f467b08cf4e43f4bdaca15367112727b0f5999e4fa8433d3e524b124e7115942a4ea159afe4a31cbd22ca33043fe865fa1632166304de31cf63f9174b0a35f98a24460a54995e860a7d1a730a31fc734cc9c508aca7caca9cde1599199f49468598b333d3e73166655fa15a3350950a596b15460df07458c12643466a85a5485a7444a0ec51354a883a7c8b2cd3b813989f254a52f46292a948c52247d52a76724745f9073ea5429686b903f8a54dbee9a2db3717f355eb444e883db57a26f6d534fb1910bac8acb3e6a2f5355654d52c950b211164dec6a584693b59ad8c19789126a9d1828d20e95a98a5cbc4897f35088a5491274f64bd0733d462c50a12a46cf5838126860d3c6084f4ad4c4c9362fd462b68933d56771514d53960b1c2aeb64da2c2d82da5592214cf5584de22855faced61590919cd36d73729b2f27a28c839129f7d8cf55d6c5994e37842c7ccf558993044fa15f7533189114e4da1499122c526e96a7a0bea329e6a8d68c3413e9923f4b119a597f4f05b4f87f27e17375991f24a8fd5c564de7fd3c17f6391cdd364dc6099e52d3df703)
(br 125
(k 9 16 0x30573431724ecbc97a7e4d8ee5fa8c4fc4f4953a0c6a35cc1c3f444a8d3a494fd28d562ac12b436094151ae414b43608d351a0e9d90a7c57e464f45cc658227eb94de22295234dcb90953d85f27d469d92c0c4043db153a485233981eca56297e9d928b928623292aacb99fc8c399732f09f3992f2e44dc950b378884e9732f233277e89514e4dcdc4bd4e730a78c842a9c37a6e4a9d6089724227e4e9d121242439273f42ae60ebd20e25d32295822554614a31547119b8a110748d2aa313e60cdce62469793f83a1488982a520e242a0a548d60a7c1fc5f4a8699f4851fd4aa35cb449f892a645a94e929ec4b90b378884fcdc68abf3f51848a4228e4b3706fb587b28ebf276084e9bc9ea7c159184852fa8ebe10a20c712556d2e52f21a9cfe0e27c9b2449d13631926971cc274915896a7b12688a145a93a4889d3e8b52c4a752d2e2c4e6990c94453e5389b49e0227cb949b044a8c62d4c53b96d4fa8e5f0d04dc958210b1124ac1272429394fc1e7e13592a0e564a59cd7c68a9292a3251cfe46c7)
(k 9 18 0x4940f6c7345fa60c7c639a2172bd31cd19286897ac18c9291ec9386cbc5993e2ccca0b3b0c950127ac113ea31273153f074e8c17f8c128d72304a4a7ab9688952f49eacc305a2ff052ce6021de4a8393525a83a35a2c73d9010773465234d8f2527a26b5950e4a1fe34573438c8ff2f4f90a58cb1c5e94a2e51ad180b0696494bd24ab304ca15673718213d2a0388cf199fb057a58c3db05669d1461435ec646893f0160bfc55e4a88946495016083ec642f6a29fc950a24b3f24aa556e72404b48ef2515992a3280b0696c74d86793f0127a80a331113518af913669b1c4d9a662a7d3219cbf4289f51c9557232d647c3d9395463a55c7b8f86b55c539ee334b1397f89d3fe7e17a46bfe6e868a355e3e9b608ff2e52349c4dcdcc524e9bc362206f0de9d9390d274b934c5cafe7f6b077194d135869ad66b6083067a9d232b33dd2c1eca38f86099ca39b8bd4dc51a748fb1e469b92c0c4a52e13f370e6948bf4ed0c2866a499a32f0bf50d3ef918e4bec25f9574bcee68c8c0eec797a964a0e2489425854f5cd244892750cd45cb44245665c97a68b3c18ea19aa945f95627686f97e89f1666517281841994b959d3c819034e92f63a6c31d4a5eb4433d362e5a213a5ccbd6624d8e2af374bd434fc6449a725456b9b929534a6a4e5f0d6085993f3904fc953a27ca0c857286c9c9092d12e39917215c8cf94d0c5c98e29292a74c713e1bca54b9161bcb1a5cd349ae6421274d86cbe0f0b)))
(br 85
(k 9 14 0x12310d93a321925c98a9f91bec1467b294cf7d847cac4789523c9b3d9215283791ec57cceda634c5f98af918a6383398e9569a944f8855facc498f969a3e162544b61242cd34e8809ed4ac70da4e90abf07163b344f85f9ed8e2fdf2c519e6297e2fca5638c57ca8e47250bd9284951e47cf6bd80862c948f98aa7093a3d12b58693d31427d4e07ba9af56b0109eaf56b19031cda5ea143d8c54fb367f259185ca5ca522451b14cf24a80a3248451cfd8b237dc4417e4fa85322e4c943c9f848426a6314b9496771f18a5c8e229925324c52e51e24abd314b947ccf2b698b32129510f69b14b91a6678af33cbf24c62b4df233d274ac1de1e67d2d6725858c54950b17b2713f49cadf6fd21a8092a6284fb1418b3945af4b52025c9015ea15124ac6292b3d173190855e98f015293926a853346693542ad59e24a7da7c4f97e3154e324bf4ad4c4c84ab247e91f4cb14bf0e21bd0abda9a247d8959085fa161acf398c518a3ed2abf1f69092786a243158ea509f5a916cf518b518e1575fa7e6b251594fa4efb918a7a4e66a9c4359ab528e52646524a4a759e28ebf216cf45826ccf0f33c38a029f5a84fc652353a140e250cd54992bf44f90d40442c7d8e10d85936255fa855fa65671b)
(br 105
(br 94
(k 9 13 0x4993e951663fc52b1d371f0ada5e42fb12f42d661dc4f926bf13eb34e89588b2467b5f93f0e2404c3234da7c3e87b0c32f4da958e28e9d871345269f27624e16f912268a951f2504d8a547cec4dc8c172977dcbd0e2c4a54992f08f4d96218f2552cec4d98f233d92f1250fa44d6cf73b1019dbfc4893242a0249492cfce2c710d24f0112252c96768f4fc44978d12e656314b913ed18f85c9497dcbc1c53f2b8c814cd185a56f912a4d91e5ca942e616b392bf44f8fb868b321a9f6887dc344fa243fc8f4fb44be4344fb44e20b397a4649cf50d4a885a3c638c797923379234bd0e4ed2f49a6c4aa1a4bd234eacc888852566a21495498954e8956392b256275f72f2233b42c564e268a4d1e9f928ff2cc18e7b1fe9b91844a7492a3a8f9d9f69f80b047da560c25cc941736d4bbec4d9666384a916977d9ec4d9252e6562e5f6939786b07f27566639ec0de9d31e4a9b9184aa5c5facc2734f59a1c51d7e5287f2742fa148f5ca4e1707)
(k 9 12 0x9189d23cfd53b1431c4a8772fd2b38a764a1254eced238084bd4f3b42e1ac10c5345820dec53460e10b4793ac118a41c9b6084ed1f0b4b5a2c79284db14b913e12ac14db4441973197fa94809f6424fb4a94a10d97a468711e9f086a1c86a029f4e8f9435014ab054e18ea513d4365e2660e95598c113b86a8c9788742e1ab3232435016088f88a7d6ac9049cad8e1f5291f69d12f48cf649b1e0e20e519fe639f4519821f4e29d8c87da8c28285859f7075c9193ec9912f3e81f4f73b8fc44172937d9233d849d2abf18e9385c1da207d26d6a7b0fb498d13ecf6214979ec42a4e170716a4bda213f2f7da8c42c4acec4acbdf629c9b254bf5ab061a294609cd1d1364453e3052b0d0b342946b90bf60a0e4393e0dac1217074990d10348e126d123839f4fb3d81ed2a6d13b3ed467d52b1c5992328d8e26cde304a331d0e3ecb0cad350fa609bc5187db0c8ca54f895256859dd0309560a7c41e56c749a764ab1))
(br 125
(br 103
(k 8 15 0x1cc8517a4e57239c1c4657a2bda2fd20e336361424ba049d23c4091e635a84791baca7ca55e8aca227117a8f22227642855c8a1194b917a4a9cd5f431355b438af4b9286a7afe37031825888b46d7a08f5ea2d1b3183047b27e86bd1394d63623e6e2f49534686b1398bd17a8508d6890124b595eb06469b086c1d6a2863d90347c4486c1d62243073f572172952744f646908a523652d108f9bc348c919a1c0d828308192a68a958223c41d598693a24b032147347a7d7a17a68bf45e94b38c1c5e92a4dda22da9586b055e4443890b21234a591e2728d60c649291968bf57293)
(k 9 14 0x21652a3c18e7b91891b453f1104ea7e3213f0b86b041be1a6898e344b931c3ea5b0d4fc1c8188f4f87b4a9234359a10d3dc4491c6da24648d93a9517f0d60a6c8688c95f23639074bd232464365e7b6890d1f44654ab921a3e84d1f54ad14fa8c9283f90a51a95724450d13f88b459a12a0a69d4fae42548d21572d183925254488e24692b0d60a4c57857c8d8e15f2f42d1631c22e1b2f16a435624365e8751890a55030b18889551851a560e60c352631c9d4851b3f423d1b319fb3d0c190a3693c042048f5a89aa3cc7528268fd3e9553b1920e608c12a860a4ca34a90320e8323241d194f64ea35ac3422d3246c811cc9d3d848c6c2fd2a449230d1494e5229d51b153ec902e47397a7e2244497c65fa296368389fa3284a3caf21d0b08ca3684a151e5c838a7442a3cb9298e69fa1823e228da7e0621c9f0aecbd1e8d98c27d827324a27f2546d3f0307b638e69787b18e9f8890146427e8697cf437c95822932183839a7c1cd3f598dc8d3649497c44fd0214b68f928cd06d2da149723292c0e224452516d97aa7197ecfc37816d1e4ad5339cbd4e27492a3c254d1a18a9a1b69979cd3e1a28c87192a1b2b1193892b5357b044655e52c5ca5c8545c1d26bd))
(br 129
(k 9 14 0xbf18e5e9eca51366297e63be406f5eca4c74dc8c2c4bd2cd3e2cc4fbe57f0b09d26d62529f229427d7e5ebe6168f1724ad434594385b3c24a172ff8ca7d4a232b51424d53e50d3542afd9e17f25246b113e85a467fa95362467b246246bd325329f16a0f6a12964a68b3d671b08d11eb14d9233d89b14a1ec419365fc95633b4989b1ec4583da9537197f91b24629cb58d87fc6d1719047a6cbf9dc953e22c5896a7b67c44688318e26897f3b17f0b92829d1e1fe6b9ba874b14a5ec2e320a11be4a9f162bf0e24a973470b15fc2c2e4a78cbfc68a4a4349d2351d5cb3e5609ec7cf7231238d94346ce29f05ac650d296a1c953f0b59853b1411e6d06736cdcc72764aa506f2fd3746d2a2d43b9bd3a13b258c88d2fc4aa4e1ab110e24a7b8f849d1d0b4791943447ad53e55d1b093a7867afa472537af4234bd6885ea7cb12345e9c45ea9e320e28f1ee1aff4db048f8434d19dac4c94393b498608bf92cec5a9925fc6d3e09b60c344e5924d9168dc65fe4944957e8b1164a96a688bf92c6d9ea3)
(br 133
(k 9 15 0x1072fc13e8392a944f839a64f91330d66839a5441c35820e6cd68ac44393e27ce641d0931484c648db444e89f5fc9646bd0e24957e0e691c944f9a28f588929a3430d142c8d7a14395886a0d3f252864350626a9ba7ce6d160b3c0c77cac61a334c718ea517e23cbf5ebe64a17ad12e40e22bda25faf5f3257e8c902db413792b68a552563ac42652507f9390ad158afc8693e21525638a52347118e8568ae4578d11a2b949696215275f8b94baf60e17b194344a98e0e25ca7484a5437a953e2557b25092b1d4a5eb45829318e688d1608bd324b9345fa3245ab3c63929a7a5467921388cf4596ab90e6429293890624c5a99a9f29572d18394f2fc9f2526897217a7d2d44fb44e30707117d7ac18c8cf2d417f354dd3ed10cf12e4ab24fa192715a8a5a7da30708dafd6251d4b13e5fc6c25ed6a7cbd7a254a7c85922fda29917a4a96a68b061a274508c768a94428990f285638856898213f07669270f649a157eb121e3f8715787753d0f2950e065a5abc329730f4992f4dd234f90d21c9f2043069693a756a13f270d1256364f926855faf4a7a961495fa74a5a845257f6b142a517e419365088352b450a1168120e9113a48afcd17eb3e4ab3)
(k 9 14 0x16ac111946b1cd116a4a90d4588563b24529014e58eff24a232a526b275a8b568a7c17f252d64222c42a4eb58689bad4b111abf0b1469cc4689f5f962850b157c9da2cf26a4d562464d15290d465923261e2fc4a97ac141c949729a93624abd8c8688d15caf4538bec97ecbd26286c141ca1927838b9344c97ed4c2e5251a33538936274b98c8d14dcb97ecbd3e49d2524ed167887af486a028ca1ec923219ab55e85a94f19232fd64a1c5089b5f8792fe4a1ec635a839afda229250d04528c6b50813c9422db465e284c90fe38ad45a942d11fa68afea69f0e61498ca1a71668fd4288c9fb4907b8889b58c34fa4d5290953d9636b058dae92908cd9aa864a040afd4b4d4f7270f6cd17226b6b389354f5374acc6855a89f09f93ad4a5075204a59789b348a3589534f9353f4f68568b3e36324bd46c335625ea6c68853c644658e5f91166c9426d9ad158868a029917e952321947392ca4305075a9192c27192a7452c85335a217f474d64b1b5e85396b3d18f0106531c733354f19649ec959114d880a4a7f16a689c466a6d024f45387f1c56b010e31903cd84e3254e97217ab50e258a6b2519a2e4735eb46369f23695835d2d6a245a226c929a307058cd64a1255ea7c9b68c6d0a1a29b1a31b51b3e46b3)))))))
(br 124
(br 146
(br 105
(k 9 14 0xc325ab10bf58b046085f9bc932164ed46794b56255899c1cafa66a361a742649d8597e255824cc2fd3b1342d861c463926a155bf41a29d4a4ab61832ca49793f4767685a3c9d6094f26cafc1ca793624e0ea13458ea513b42e8218e9912b5397e9d2162148f4daa4a22168f0bf8eb1d4226428d530d13e4387f27c45afd329d6189bcbd3b42c609a29d20e688874db1d4a48c12384a2699af9bc264852891d3f5429f14a8895d85a3d56c512610a37a2d525293a24d8e296c31bc83a4d7e10e274c73dcec99b0c1ecfe5f883a74df2325a294ca31cf64a50d37cbd362fc294fe15d7f0b05f3d90b4a50d43cbd6642c8594c85a232f0531dcbf07a52b46169d10b3d87942885255830d0715f888cbd36c74f87b1bc2825342838c8cf69f55838a4d0b22244488a4e8e18e9bc465e85a9484a221a35b2229b4ae5e434388f24b4f7119d8c10a74115d1ccba4985b52b449ba5aa0c46169f20214e222831185aad1ebd)
(k 9 14 0xcf30c296a52b616c719e618c530e0627c49b1cb3166ad0a526536c530c59b3e173709f13eb331d5a294a30874eb0d8b2314b8984dd692b57b039d9374344e8ad3158e116c52b48f15aa39bc0d3e27c1ed36bd918ad41d0d0f7130a1a4d5b036784ad2d2d126ad21a132b34e8a92068b628b32068b56a7c14b7eacd3a4dc3fd2d5acf26e445030f7234d8a5ca41ee970d13238a75661f4968ad23e6f090e29149af6164348e94628e1ac5122588715494b8687f22e6ebd08b2970b7e8419264fc2c85a068b4c90351a7586bf0912155a19c96a8d861fa62a64ad15a7e98a7b18a67a3c31c3a92abf7e8bf62d062644c22e268f0ca5686797efd2f44f97e67ab4a6338a6ab2c52f49347cdc285fa4457a2cd5a52cb42998629693a557e5e8bf2f43d9025797efd23d8b41858c71368590b5fab42162254a16bd17e5688f97ead2022757e99299110e6bf404f617f1d51b1646ab))
(br 98
(k 9 14 0x4466e9f09991a5648e6e4adfa86823a8f4fafc83c8e069b0fd43418d4eff648c98191313a7fcf51d91a8c8394621a2a6227ea1d4e4ac63a23131829792383847a1e227fcf4838f67fc7489a568ebf54a27a86c4423e7a86c1c889118e9faa55e8c12621a25fa366f112233d1338889bc46024be571d3f49d868c450b938bd14e512a65e95c353ed323a44c89b261a53419e7a26e3a4f4a72f50a0cb3d475473709b1ee7a1ec26e8599a6e3aff0a369c362244c9192a22e269d1234ec750d83854e3e08789b4d0f98a74226d343c41c2e62ff1a6266a964c35fac324632464c848fa1e22cde710dea18984cda70d2824795f135186713e7fa8c1c48d2be858e8a31fe8f86a0240443d0a47a9e76d321b0b20213f399887b1064aa8e7b2319a56842b0cff132539175f8e8d310e3fcaf2fd4629d1f3786861a8284d4c57e6657e133f276b5a8219abfafa2e7b138890d47c4cdfed313e5fa1b0b266a086769cac4e53d4ac324ff38c76a22da52ce42fe931d509374e42148964cf6223fcacabe7fb4c538a51bcffae88f4495a13245d757f371fe030994a133a96770f9893d0a5478de2a5fe144a944a7a444ff29693aae6f5fcc4a99ff2ba0c4dfaab)
(br 126
(k 9 15 0x10d64cbc8797eab0ff33d922fcc95984d52a56b344455abd109438dec719a2550d5e93163c3ca49094a8ae9465ae969926eafa97099aafc529420eea122d5a15b358689d08b38ab456a954e84b242fe6a5282acd4a521452dfec726abf5089894b9aafd2b4155c4c21abd96931878835f8c131cbf0ad15b0d3ab245f894a2d09568bf869a2bd498a11a231ccf98c3c6887b15d0d4a90d4f888a54329313453b3567afca493586b2566095a0a134926a506931319e44d8e14b89ab449d4b84a557f3110a12d7faf42b4a647b26670d55c2c445568790f12aab8f84dc3e0e3261a4a45090a20d4a3fc4cca5074acc41c49596c36161a27b12a689428b051cc451cd50d4a850e9645cd53abf27a86b244d53a4285fcd49ea144f4cea5509412629aafd2aab89b0c899353a91312b559871d4290f41d134a92b445139e85f986a114261a1444d86950a744d424a4ab22619e16a161a96624445ec4da21560e251ca52d61a74c1060a766ac90e24292d4aaf61ad3)
(k 9 13 0x10744c63956678a32cc59b3cab64a14264ab918c981855c46273504da842651ed3608c144494c1d861115594240cab56b1c2ae2283b0e622ac55b243fd5648e0ec313726d86c180a9456883b4da216685ab5110d1698a4c2c85b4e53074a8c334e0229459a062ae26ad0ab166c913e88a0ed3428c325aab0ab88982c952c063abd2621571313517f2312d2fcf70b55cc48193731d6614f2355c0485966d188885a6c19295849a2b38384facc4ad36424d159c3c858b367afc25b0b4988b31d66c90718783266a7189a164f496c2c116c99ac4e22ab56b345684fafc9ab258217e64a560e324cf1351fe67a5592a30c99a8a71519acde22ab8984aaac27d1f4ab2487993071562559288c4d8644411f2788a96bf1394a845ab4c19ab2461899ab6221a31126668ab66a08f88a0f3330d2b2d85830cd19ace461c1c3ea3a29cc3186d19ab0423b750e3074450abd11361889b0d2f6490b30e0e1263eccca705ecae5f0913e24e52c360a55a70d))))
(br 136
(br 94
(br 146
(k 9 16 0x59c2c23d3e48c9ba47034d84dc8c868d126e6f0b599234342550e4f90b2a5034588540d373761ad40e72333e06137235982649f2a6d68b26f5b15242a0691a6d8626c24e8f0704cd0d161c48507599a3d36cf143499ec264859bace16bf25e4bcf61530714b4340d3e50c7344e1611e38a7d0b17f431434fc0d9e1ecc133c4f99e631299794a858c72ba8f4f8458a92c4c66567ccc0b19626347ccd43679cc9b84f4081ccf6bf63c8c2de8f48d3f034d845cfd070912153ecf216389e40f65b42916548af2a54a2be0e22d3f1ed9e654989b13f329510cb3f8688ca9d7226c9f63a145c8b93398ea907b19e7f031265494e4f9cd86fb18e13b63a6c1c49e63a3e5e2774110d0fe654dac411e63d74638e2852a5372f439072942e54a4bd32b307b4cafc52851d8ead294f68f85863a64548b952a2c818659487b8698e9b6185fa5e2fe166b10a54a0631c47cfe769b21e4fcbe5f93f47bed2630523091608733dc345f8919f67b27e52a2d5a2946d0da39b04504c251d3f14a48cecb27b1c536c723a819f69d84365efb4ec569a30b608fb1d47d5292f2ba97a4f0b25a93a073b3da3d3ed31626988f898fb618c328e122ad23c9b9db4c478cd4587148c4cf61ec568f647b4c4b4f71315e22d1f0b30d4a4fc4887145afc1e53e56d475fc2d6655c7b03b90ec32c43147129a7c6199d0a34c4763262a148c8e2cd3dcfe46ab)
(br 154
(k 9 14 0x4bab69b9378c89bc342f8e2899a31949c2c1170d405924049b13e67a2d7e17e8b16a9b9b8b511b4f9fe4de161c59e8b8cc0c22d7e17e5a9ed9e324b533e06264a70712559ab504f9636b67afe362fcd12266896b191325a92e4dd4f5fc3616b318229c3d9829b878952030f1662553e12a8545937375a92d14f1943cada8689a2c42a069b0858cc2d2e2b681a86204ff89a2c338e281a6c45a322328586c2c0e69f67845a65671b0be4584aace367b5fb0c388ce187370b530e6f19859194dc283538f8ad9bacc1872d86d6e3612245afc58632576a659ca0d851f3f062a027b23e820895797e7b16a45a3c45ab65b5b89aac2af338ca3e3445bc972a65e938b5346be96c36b616a10a8961c64305870d2b69f93247b14ad14a85b466e0ffada2c56dfe9b11eab26f031124747b4d92d4751f3b8096b21a4fd567b1fe56e1655a3e26d3061b1c8f2ad034899a50cbf53d032030f0bfa3c6c4652f4293d08f48c660631c5a94f0d226ab66cfcf615b4de5f3d13e39a0618e47b4d524fc732a556914486292a43d2f27ce64789555a444692f30d2a2b72f448732ad8a4dda30921a24da2cd4b8c325e346161dc9761a6446d3d4491b68a1449a169793ead14e578d125d0394913559194058e4be367b12f1169f089c66a6ab31a062a526226ad4644bb45a68f5288934471254808a568d0c4fc0c2fc959989ba5c9ea3280996869b26e2db33869032bcf616d99c35374fa4c428a93296a435374bb0d9efb)
(br 98
(k 8 12 0x9798e8711396c2ca9a1a5c98e2129739a7c325194fc0c868fd0739bcb439c35f64642468d4fcf51d81a6c272a5458a95f92f25eff10f0b1ed2e26e86a1c40e6e80bfd363ec6395b47c044d88b26d8e15afb48ce626c8b47cdc6887b4bdf70d4fb4c54842a7c9188ec8d0aa746833cdc4360e8b122458e646d0a9f5f92d4342e50d83a2ca526e9b1fe86a7da629c8b3ec9690b373fc7d90ab91f63ed0a3dc352ec30fb0bf3dc4d239e91396880a267b23c44e464069a85139506b630cfba6bf414a8b30e0212e7b7da272d07b3194a8988fb0c42bee9a2267b91cf6a6464186970e2a97da272d246898d348e031d1861ee462bf332bf09898b5a147b7dcf67e22c42becc3089a2d867d9ec4594e6187b7da5e1aab)
(k 9 14 0x69c1c64923a0c0446a1e2cc9b5f99212346ae501559f60aba9ccc59956b969cf44be6627a26d0b32c852f7dc342ad1a2ad3630c859870708dafc97598459ed5713061ae463d451a33d073461612333ce6d14dbee5a11b61c042ccab1569796c4c6792d8092d68bedfa0b32ae2625d872d08da8a5a9ebee1a9513632497936fb80855a9cfb8c9a23245495aab34c4b95610742a2c8f69ae41ec8f559930129a1ec4294eab11e1733942a2ea60ab5c94e671567b136559a68faec663a1f6b90c3558a0aad927dc048994e0f242ae46561897d75f7197e8c308ca031b59b243fcb961a5c44d161ed86ab1720c72f8975ccce322b47b23e26d31fa559362548f26d9a464fd08f8c98c61a6d2e1266198e5591f012e5524dcc723c4bae5a6fb96a94166cd388899a68f3fc66aac5299b538084aa268d9ec26df649da68f688ff54d371a681861956a92b6d3a9c063a4248520e3da868cc0c478f64fa4627c8d8f7233fe069b2468c9234d9038dacc2a49726cca10e409ff134dd1240c9b809094ab0c30c9b3290226dfe26c6891d80a7d1ed308f8994e27e8f216024a88e9ec8f44aae7a14f1908d91f3781a6c9992d4fe26ab19a2ac9f93a2633e0610b3785acc9684b936c129aaca166ec32b2b08cd5650a10b47a5c7b558319f4cd40d36184a926e97a141ecfa9761bec215164788f5595b11e3dc0499a5e9d9c53649d2f0613e88ecfd3b389ecc14fb4e1ab5))))
(br 97
(br 98
(k 9 14 0x5cc4c83ccc89937372869b92d839039fdac4365a4cc859bd6c9f92d9bbec1a2895184aa8ca73d83ed4653c0cd14687fa8d4a137859f70d1925a97f1b1214fdf6b94f85f9fe1729f45842bfd37332329bc0c21ea7649372a5035ac6c434b99fa6e27d0f8dbecc626ca728c5191b3ed4e0f6813fd370311a5394ad109785a361070d3fc814daa48f846c6cfb51886c2c9bbec91a6e7dc6d0a9f28d342d5022045aa5ab9909a232468a6a7e9cc7ea049ea5a12e8b3ee7eb9548699f6a707b4b95942ad45a9924fd2f6984e65f074fdf6a986a1c5a8f62d5162265396b3d3f5f64f51d1944b94a4fcd4459f7211239ec0c92a9a9e88b1ce5ad19b845afc878a57d82fa7d7f351616496b211f7038d897227212164daa46992ed140dfe22685a5c8dafc5f86b2d51242d2f372262fc898da6e139518e70725e5e25a97d64919fbee1a992463ec358ef231b67a48cfb968851c63a464a0a33133edfa23a971b43b87751a94232851f6a3448fb4ba7e6a21f254747fa3689a473d4b44fca548e7a25ca596bee421f68509f4287727cbf3fd46892267d8a6226ff51a5c5fa267d9ee1aab)
(k 9 16 0x6567aa43f91b428ab46c9b51afc9ab2442d6651907548a31ed2e20c9b1fc54a2c4da36a32367b5f845c6c67a8c899ed572d08733d524be163252d29e9f99ea99a841d534726b3f2f9471533f9288d994519624ccb49f97e96a0e306368da8bec6989fa06ff117538c9254650146c40e3280bfcb908d34d72234c944b1e9a26a63cc5250c764c053221e8cbfd1b12eb9678b30b942946a926a5487b152858ca02c755a94969f62ae0205399662996887dc347d8bf43c67bed52d11667dae50a2ac549720d24caa4b95f8adc6d1355cb442cabc6e628093129cb968c3c5597213246cc58e46c3291b2f8685ccc52f46da205f43e62a99abed2a113559f69508354c6489a1e152ab8c9f6b921e4c5f62ae03350658090f34c4f8fefb5c843e62ab10f98bed2ac752bf42e642226ab2e42ad329749d660fa1f4e31909b7f8893ed57310cb0105d294459567dcfd46b954889acd032a49aa0654cc49b9037f8a955c6426f5b2accf32a0701042a2c9eaad52908cf81ae63a17255a15270ca7d832a6c69946fb9488b3ed72214711725311d389726728d56a924e5484a8e2a99489f0ca4a86d474e2a955cd45352d255562167dd347db3c85946ab5cc84136712547d9488722c919f69f1f6a35cc0e4a2fc9b21617f699a91ba89949aa1628ea2ff21608720c9e4b9514d497c2d16653fd322a489bfd4624f133dcb44b90b4183ea8ca8a9a859b8c128ca6956855cc644583b90f5b10e42a2d461f4713053e29b334d87fa247b55b4c4c69e253514b51ba38cf27e6e09ea9a1c972b2771a69f9785c9332f41ca8a3212ea39a9949aa327b14d21d364f946d39fbee1ab5))
(br 103
(k 9 15 0x2364fa16588b122c2a5629996aac2cc8b8d94f546160b154c6d0b96afc17f355196655a163e90342d16c9049a6d5e42cc9548855c87320e8325a9b58bec2ad52194b946d6632606a51362ad3e46d664660640c5193627c9555ccc2cc59c4c955f8ab42c954d592993444dea20a989a4cea40ca89cca8a4d2a207319abee1a434a924c25442a7df651886a6f0b59afc44d231ecb142d2a4f90b59aae4aad13355966216bf236b3056c2567134066a13e26566bf08599aac2ad331313353d7e64c2e1a43c8d90b4aafda223cab12655b241951649ae427d5b3526a428c12e52b0d15e56972d17dbf4558ab11649ae4b17d92544d6644c12b254661689aac8ca268dacc4a95afb9a84c8b94590a4b52b330a94592ab32325f8830a6a7853abccd561928cd3d670b12527e2172d3ba6557130c942d2a132955797244c39926955696509332c94649361926549cbc4d9170b5489723c830e241a4a9b58bee1a12643566c911945afc5c962fb81b3411958a163dc352e0f70d4f86888586c2c9ba4a43572a911e6325a909a23366b4326a3450d858854d6868307b2c29aa3e321734346c8f27c25e329a9edf7034584a9a27b1199a89f2a5a249c4766e4f916a986c6c4761a9191b8cc0d46495133ec44c56c2e4b2102a5f7254666623aa989cd427e4e13ea354823d63337d82151655cee4794c9b88f96a0e1642c85a54a926a7789c35562e4ab067559192acf7130f70320626ea90f7274661a43d37227193466b1b15d48503928a1c95192628c9a21fc8756cde6a1325450b3786c2d66b5)
(br 100
(k 9 15 0x23646dfea908f4fb4c1c49554aac2a6362630f2629f226ad55acc59a6645889a2d5611e63cec40d1b57662991a689aae6a2168b2cc859a68f1015189959c6c81bfc598ad4593b53885a268b8c88b80b1c22d66117015488b29c44d1653c649a9530163aad4a09f69a3c4f9528189959c6c22d5281bfc4f838a26ad4056640552ab5ac7411efb15a217314aaae6a26280a3222695226ad9aaac8c8ab1ed5afb6382328b9f8bf2b66aab11955c8c0f65fa54ad9ac6c4a91918e9493155ab66b0b599194045fa324c4b331d5b3581b34505567d9662952d2268d8a57dc6446cfb52c058e3ecb3156899f644c4fbee7aad04c91631d4ea5559a67dc066afd1a67d9314753d23b2344cfb558fb42c0ee993ed4a2d4fb36aac9b9f62768f6995b4c50b1124dd0129cdad33ed569f9a91b09f7fb4c9ebec2b62613ead14b3d7daae42045cdcfb8da7c7fc7606c50b10bf23e62ab2cd9a28e9f90ba7a667d9c46995653d31459667dcdc25e66217317dc4d5a44d0b34cfb0ab4c881cdc55a1669d6c99c4d161524c53f499c49fc4df61f6932ad4ead0b12a4e22ad3224c3894e89aac24cf6fb2cd5acd9a85f9fea30f64594eab0a955c6c4de7657d3545c0c2ccab4c8a7accab45c2c5f93e1566d41d5224cab85839a0666a4c2acdaa90f6bf9abed2a1329f0f64589f8d84ca7e06a308727d524ec9da7d4ed30ada7d122fc5fa54a92b516538974caac2a50e29caf3d8914e5350e61cd234d4f9392a556fb62825e7b53898a0d3efb08d9f6a9438a940dfe46cfb4fa8c4f89927e16b314e1172f3fd461f75f1f74d036cd51f3b4fb4c858992543da7c98a3e4e49cc542d2e4fc8da164fe267b10b1c62697216b36689727ca30da8f54aad6b0d)
(k 9 13 0x69a7c698bf32acc5f825a7b4ca7da6c70bf1233da7d8eab92ab48c823d37032ae4a34c47a6da2b504f966ab9285ac960618e55c6427d56ad9a8b30b39aa4a9b252a69f69368b3444d7e2acd318e34d3efb1672d9284953eab12e3da0efb6685fcb43990713ec1418bf30526fb4a868a7c3b8c14fa069b2ac1ecc14fb4d6b0d18e207193456a6682d5370316b0b09f1133da8c56cf69b5ab4e1a18a8c96b130c73451949c2c1373d3344da171d8cc0c226ad6384298e7ea2d724f481c64b95a826e9b54ccc26d5263a658a2a53d68b4d4a23ab53146698a5ac4c56901224ad5a9196693326e80b4c8991b42d134c8d344d6aa962cd45696a5051362c8480a3242e621195699a62cfc568ad2665a8c8cd3f4c5a0a9626c70bf334c54b66614c47a5a835a8892a29719a31cc54c8b9335163356b2d8988b31498a024fd01ae8a323d52b569c3556ff)))))
(br 127
(k 9 13 0x4d40d18caf66b0b17a2d4c51361169756af5a60bd62a65872f087a6c699434d94f195e84d54d8189326a9b29d7b198eb044752e8786296a9b9194612f1ac91a1e9b6186891e9b69af46984db0cd3638b526c2d536d35ec7582051b15922a54a63822d7ec35ecb45a97e3169226cc56389b16a528bf2ad32a918a16aa354c8e431d8dc044d60625e1664845a4d13558b125468cd5a64644d626ab16225586d325ac95189321e85b0c2c6760d6254f6254b545b2426c8b0b935916d14baf55ad39784d6571942c27d6a2fcabad6069b19289a8c46a1e648899ed0b14697a6d6ac314626d6a15b3512f2d9362528d3da545186140d2f4dad5624047d14d4f946b56484b87314d3e49c2c499ac80a6a4a83bd3415c6fa5cbd6a9b5eb4d830d17e4cd350c5a088d4b42a58b4199cad5631ccf0a563a1ac911a6487b2628d11ac72f66a5245c89962cc42e4c5a8af44491952852d7662c78e84c52abf112528894652b54b14ad899628950cb19146c552b1e82ab89841a9486af45f8ad2e52e31cb952a4c2f42268298b1e264c4a6a633328f0911362d06564a45966e96cce1aab85885a3a86a328f89950626c715a6298ec90a0c3d0b47c5cc6445919a0c4d8ea5049b065254c632969da6c84aae3e2ac9922cd18988b25e62b4632bd699330d199c3c3a93e4a8b914394a558e68c2c2ad0f4a941688286870f15b6895b4aafe6b1b131639a29ac7c6892f5e860d26371925e2632d99a170d08d8c82854a4acc58e4c5a2232c74359215731157190ab8cb1e3a21e8cce52d5e82acd3b09419e9315fa54b0a7aa110f46d5225cc11ed42d19ac4d86fd)
(br 133
(br 126
(k 9 16 0x558995fc9415725a0a1494a547d9562cd7e183251562fe37314a8fb0428eabf0eb0f598ab52c9450e5251d561664fafe373150cd48ea529a9074a9721329510f5489950cd45c8994aa966214b0f13252becd32ae4ac720e6091b304b39a841cc4b331c49459cd57f1b4cb447d8fb4b44b9828d9a8a5afc5c96660cbe530d1324085f88d9f650e1ec3548ab2fd673109d161544ca95558c37d8599529d13130532955fc944b4bf59ab66a1514cacc94a6aab4b40de40a5652102cd9abee1a4b4fb098a75667d88b0654b53ab32357f3568b3c309824b4618ab7dcd52225689d04598814b9833584894a6b374b41c652fb0c141d2622c99183099ad255a1f72923a852957212b8ed241872d69ce434d13449271a655cad132052e34e0e34d1352d058a1a7391a641d2662cb42cc4ec4d7e6988933df73568861a44ab1294dd2d489a2bf14f459864e5a2d30c30ee9393aa24d652fb868c130ca09a2b314a136c15454132bec24e9230c93a084d9873567848ca432cd54159afc328ee5791e50428a7c48afd66ab0ad49823da256a7d8223a48cd5663054152b4e4abd0b3428c12ce6a44c4de532b0cf7dcd444e6b4956889d05491a65254155cad8a41cb3524598fb1c6c2488c360cd4488aca04919cb161ac9)
(br 134
(br 100
(k 7 11 0x3ecb119a98a542ae62c50b56189514b98ad5660fb2d662d31314c96ab356cbc29e23d9f335598617a4a9315aa65671b07149966568699667d16699132c30a998a4233e72fb4a8c36286194b59cc46998659d256b071a641932618c3262932fc52e52599f52a34c4fb0c4facd6ac1)
(k 9 15 0x11b374646994f254b594c1c4a91a2344392e8127d6ac118a0ca4bcbd077d9562cc59c6d075f85ad3e5fc9422d7f1b23a94c1caca532f5aa649483052a5aca51d37855c952d3ec4dc6f4cad6b20fb4a9073056b29408b52cc23455906815aa3c5f91b5a8cd25eb57d8d196a642acbf59ab4c19ab3c262bf8e849ab32b7d82e65697d363225e5fca4182979395449383a3652fb20f2d4a830d5619ec32cd7f1b25a99859b4da233d2f7dab430da630e32c19a8b315a47b3c2cc59ab4f218e7b15a3daccc141cca2bb3115b519bafc4993e305073284fab4f20f29f13e49b066ed318e69856a0e60d2cca2b4cd3cbec5999e33d566999a2acb334d5b2d928c31034b4fb34cf60de47aacc367c94263034d9871b00fb4d40bed0620c4d92e77618a9a9abf69c1c17e9f6988310e3ea55861069f23647c0d36c15aac45a9217d8d32960f74b5facc4b57e11f517db3e4a16a9b17ec311eab2067b16a30d7ecf0813456a133375face3626ad31262ac935f897a2d25345a67d8fb346334d119a78a5a5abf34e4a27da2b31f6cf5687d97e2fd029b14b5a94b5facc25cbfa48fba78fb2fe8ec312e23285255255f94b25ca590a8b7da4c96a525344588f99d244ace5022929ca1458a54a4a9aa7939a5c9526d38385f1a33508f8189f6183591ba8cdc40a5e948af27c7f9ad2d66b50e625e9727d8627c9549526fb25e1fd6653c40a6b2f4b8814782b489256d6479a3354f8255257d9a29f49b4d82bd))
(k 8 12 0xcd17ac514d5e9316496a2f58a09f699673717ac70b327d42127312cd9226efb167130c758c64d15ed0e6a8eab444c27c9b5a9a6d10d689c657a5245ea9b198eb044845fc0d6a26c94afd6627d821a655a7cd113647c0c4d8c7558ab31cf627cc7608a113ed313294afc1ed7eab59ab42866a27e062ad8e6884faad66cd58823e6a9f29650accd11294c91f0314281b3426aab4fa064d4731629d1425aca4ab59ab59e2ac4dd0c31d7e9340c4a8ab31d5a68b4c2fc9f5583d936c74a45fd85332304fb4cbf0f3290a6488c2ab56acc2ccad23d7e5ab3c07f4eacc9b5a825652b30fa56a4c9f1268f69b057b25)))
(br 103
(k 9 15 0x96a6ab514b1432b598fb8199a4d4408a358c0d6a1fc9b0654dbecb55ec9415299304a34d812abf324b554a649ba32ad9590f14695496262c460a0f3b257198181dca95684e952655ec9430d521964a2a24be6293568379635125697a6d820b1b6a6c5695e1cc7f58d4446992a983a5461861aa64a30e5e40ca983ad5f70d21e2ae1a2f632292b30bf92cd6364c5190c348a6230e373515a274a92b66a1873120499936c14ac3415271868b9528a4c6d0d4a89330c48afca18e645926305866592af5f6fd16a26f2f9a84caccab21451c0c26ab34c868a6cab58ab426aab4f84d956b159b345989f994bf4daf64a157351332d092acd0acd0fb46d326089924b1b5991b4daf603231829282b5562ad665ec964605aa755a2e60e2c491a864ab39592b2570717247a57258185997255c8d1316a41d730324a193035285586551aa493952b324f035a892afcc9166b55ec6e0208b5196661a4a9ac6c2a454a15358d88d9629d2b64aab125898c30de9b089a655630d1b358dc3c60a0695c641470360a36c92362a51b20695c668e236ab0a98db0cde4bc59854a8cc32ce6f1b9a91340d1b64ad61a24b1b05caae26232712e58680aa4404b961af44e972558a5325358dacdfb1d)
(k 9 16 0x464b916260c948c972206b94658240e0e3044caccbd1730392ad4928b983b149185a8f64d98f234c831d33230bf34d234cc0e4a2a50324681b1455a945095613f4b26d6a136b5206c55fa66362f49b31c5f98f131164dc0c264bd9189931445af57f1b8389b13a4cacc235728da7c2e49d8189b63a94469a61369d5aaf5830123641ca5c6d7e07b60c4c329313051326d1b1b8787b41c46b05a60eb0707b26ca29ab06322fc5fc6c26da7071a6c15e8bf4bc235a6a321e4c57f1b1a7076284d9441ed2e519367d0b3b58f62069b60947250c199cbc9fc1c989666085fc4e9622e1f1b5ac34a998e2f65e2628089d26cab8caa41a65597f5380a32bd99841d169d2e49f92e1dd4aab05fd4d3a5c91913abf55acc80919316a61533db1501166715582fea2855caf452cab8cb1e264d4ab24a98c3c42845966a4c057a285319aafe36fd0872527b2ad5a16669956ad156c596859a1427cb360cd431e0e2aca316ab38dcb602099869fa265013f636b321a63966d316634d7a132b38d852c058f2305fb14b58084c6031b0ad314b5868c52d602a38187e96a812565ac342f64e2d61a405fb1b5989bab4c516b01062cbc16a5f1c6633b56880a76b560c34116bd8c89b94ac595bf5a69f0ad698ad43606276c19c84ad5ad397856c4d017e88cbf481967014292b2070152a4c13e59c8cc78086b86862ce546232c72d41f52f5ac35822a4c743463a1a7b8391314b19404c5226c77e8c51325a90362c045a8a5a658b0d8db0c07198cd427e62c521a5988f29459a155222c9f62c063622695a1429e6aad0a152c642a7135e8a9d445fd0656c51124e9374ec4cd414497e69cd50a4fc448cb355288992e52af58b017eaae3ac9)))))))
(br 95
(br 106
(br 128
(br 129
(k 9 13 0x1410d655c9450455cd5231333449e7a10337083a75428fd064a44c54d571f9ab0c2d4c3938838fb67ae4cd20e67b0e4b1109b4492e609272be9b838459cd270d3b4aae26e0f3b4f8c926aa0a3c5c9368909b48b05564ec45d7c5591f4d89dd9d164b88b2769b83d056e2674d24f076185a93245cec285a608b48a3e6b4b67c746693561855a3c8d31535a583e556a30f955a3d1b0a1b9a3e89ade822769aa2d6b116b76993d19a9da4f2514661cd5f71706b2acfb9e89b0b749d5650cf5721f73d135468fb5e8bd5345ecd47dcf49a4d4998a39ad34509f73d3cd658615641d4246df73d1565091f4d96f256686b23e9b3ec5198a959f73505115679628bd18c9da6a793589fa8df62f451c7c1fc6d5eb144e8895e946fb4dc961246c4ed46619ac9582253ab7b38d35089126ac362a2cb3a3e9aa4e22d6e30d8aab13a929579589d102b75092b628a0ae4a38fa6e3b23)
(br 125
(k 8 13 0x12b19a61c7c8698666c6c5e93f1873d86c9c63a1a4c4bd18e48aaccf8992508b27e630d5c8bd262ab2365eb3d9a11b98c345e99f3561c44669513f6121fab942457d5d84cd53e3f5130ad3f456d34e7090a0aaca17e87b4db358e424fd08b84cd44247eae446b35560a237b3492c25365452709b353f5866712761856e6afd4942366a7ed361227f5149ca0bf59a7b19a93c6c84925629fa9389fc4cad8971469a92c266aa35ec8ca58919822753ea312339946ab9387e941939cc7ea2ca3146d35c88da34fd11b23cda67aad9a24e9f25c3f836c9cfd39c6c48c46cc6ba1924ea264e2c7354ba8d8717)
(br 105
(k 9 15 0x2f4952469da9c8b8799184ac5c49a2c9f9dab44251645c509ec8ba585bc5c24690d9ca614321ada2e762628b116254bd1ec48d0a8b9da8c6384cb1cf6ad34bfc2de7e8b8734f90716e49c9c5ba5e563e4bd16f1708fd14e64293f33cf993a7c33ed6478f95bcacb645c5097a8bb3c23e96ff3584f9bc4fa649da470918e4264631d0d8fbfc8697a56d3f272663e5323bc4cf60ff86886bfd179e8ff9ac4c516769583da0e67c7491bfe967345a4445e561ac45e7e4b92b67c350245d2a16c3fd1e6b276a35e85ec8c286bb1721a90bfc2862e1bc932de5628642730b73fccf868a32862e8521a8b90990a5d16b9226414a124ef9091b151f51af449d7a6bad935226486b72324698ccc732b61a49ad6e4697458bd3e414317aba2c435427ba5b0c99a761ee466787323a23e7693142cf95891b0c26247cad0d5c942cf458ff6391f2772b48c266c11ed11212cf8e9118f91f91a153e9b)
(br 97
(k 9 13 0x24e4bd6c8e883a9a9512e8b82c8412e9b318ab4f888cc5170d11f2831da686b0f71f1114752ec5ad893c160ebd15622c45adc988e64b88fa260aa3adc5c5e88d559364d4b7131286a25bb35165254d1273157b1d49493899234d650cf4285164d91d558459576747ca1c0cd49a5347fcf4264ab9ebe4a0a4a1ad279ec5c4f88b12a9f4c8a1678a32128b8b839c954d55cd4f247c47e6a9ec5c18b5ba084693a6b47e6abd7ec8c21a36be4f606f51a5556434a0a3a9aaf452e624f50d9392752e6af93187e99a48cf9938afa59ec4aa963f52751aacee0449dd46ab8b89ea1b2121a7ecc44c55651943350f945e62cd45c4ca9891d258a4f44f6468fa62629ce4252c93cdc67c441373767c161a1dc9b90d989844958a989cc2de62cd0c5a2a1a3350d3b8cd4343368a92d6d3f277c94b49d3102dc9cfd3b8b7234fd3998a98d6e2f1b)
(k 9 16 0x1fec53f42dcc53f53e1fa598b9cc7e8cf31d365c9237fa141f2ff3b8f94353e52467d3d5b4c62f270c78e9f218aaf308fd17a1173b036a2d1a5bd3e1a8bae431d269b4289f45c8babc4961a8bae64e20b2113e4c5170d24ea5a0b2b12593be43e54216f1d49e1a98c5ce64c4869318bb3c95a6243526f966836a548b0c248af45ba2e10ab75e94d90ae4234c67e8c718c4f9415758efd4dcc45e85eae44ad7a63a6d0a2445050a44922bd1fa5393592b1c285fa62a2ce71d02e49d234c7311465bc7e9a4ac4d52b39b1c8f98abd9293517b1f25663cc41ce82c57ec2411abd2555e282bd485722f47e8e29f27a7ec5d23271f25351a495091427b46ea22f49f27b1718e4e4c4f91332ca3ebd5b85c9429f31c8faf4282c798a55facd91aac26a91abc7eae6ba1fe67cdc2e517234291b9388d31c6295d52e6a28b1793be493c8c9a9fa2dc46a973521a4a97afd308bd31d0a2f4f90fe23cb71793a4486a2e458bd5b9172f50d9390d45dfab90f922f3d22223e2f0d938bd2464c5f28b5b87b2233133c98943237eb35564349aaf4c70c75596e67847e7ebd22cc7888bd12a5ecacc70b798a2dfe0c618d8abd31c8b91a14868a0af4c78e8a3abf314f50d7c93d11f286bafd91b353713)))))
(br 134
(br 97
(k 9 15 0x12e45a6d4b2ac7ec2c458b52de971312716b2527f2d4090b0957dca4fd10a459465ac4e623fc4c6167fcb64244d3f1463d8af214a6559dc83898b15463ed2e95509d43d916558a5a6f294d92d4fc20cb941e5afd858fd8d89883d96ea17cd2e260e6ab0893ba7e2552ea312e4aa85f645d07236f90f93ba076b1f28bbf4858fb2ae2f3f17a1f74706f1ed43354a853bec51c2cee81ca6c6912061114299b3340d36223035588fd353145c5c513113e69624a98c4527112091a8a54b94b88898e63177d93749c46cc44d5318b9f36312d137377cdac4d52d7ca62fd8da7c52d2e1050a18a512363f9562acbd2d697114489f93783c1499a168da97314c87b41c8399425d4e5184ba64ca2e47b6920e52d0b9fa26b5409130f73f29644e362de7e839948d8a72e56e1cc9740da60774b99b0b46e6e0f503336276926640d0b9fc15220f74b19f0b21614e6e2ac7b9fdac8988b67c6c4de3685c1d431d2865b94229c44d0249535227294852aa114e4a8914c6263e49550d2cf61073350c1ed4313458244a19ac4d56215174748ec848bcc42866a98be63625c1fe6b310a748943297dc3c44d315182c9fe85c841f52e44c4451cc51a14f6111629d2e3ec843f94645cc53225c7f11145aac88a4298a8d2a27c7722c1dd4655c4c52d5e55a0c5591727e3641c897da9c558fe1313aa8d8a954890b1164aca44590b4b87dca4ab3dcfc3ee528ea17070f6518953980b7433bc2d2e2174346d17310779393196845d2c2d9563dc9e264d5318dbe542c9)
(br 105
(k 9 15 0x10b2172b43c4c54650c748e893a569f19e60c76764c52b16f3b8b82b62f4b1352de2f2b12a494832553e4c4cf5694f3b39c243d9461499294e8483e9432517ca78eced3e28c5183e54db5a7f3b52ca69f8b89f13e53cac13e539da267b25645d0913f2529e765b13b44e068b5b85f0a32dd7a3bc949514b2c33f56c4c414fa5a5134dd4640d5a1267722d431d85a441ecc18e89fa621e46d60c753e10b2b67a6c4b912474956084592e814ac29ed6519be2e2f451a04569466f1124b9824752783a4e160da304b73b14256c2c569425387d4bcac222ad44852e56738392e8b5b849916a126c9713650c7422d430f111479262c458dad114bab59eb907b8fa2e24447e969d9ec8b2669da6d3e535310b9a59ac4a877899ec22e9bdc51398a2d5a1ec4c66689a2e1e22e9733ca5a27350974190b26c8b5ca27332164d8cf45cdc4de164dd13a5cc63aff)
(br 125
(k 8 15 0x8a2dcad0f1133f9fa1cc4f4d89892e609fc5cbf460a6cb64950926c2f92e60a0ab9a6d1c538c129e1229693a76918999ac924e4c6229f00db274897329b18cd648950db092e69a1928f1224d9ec4fa8e64c466213e9b1138189f93a444fae582ab07d164ad8499a0938795b29445724452b2229f4db3ca38fd398c618d9a19ac98982636339ae467b3464c4d5609292a9f2ae4e9107e9bd2256837c9d3eb951c5c495260ef252554608b508c75197c49946954d8ab2b4c9064cc52a92a4d9a2ac8b12d4088917d1641cea20e8b569273345e9029795a4c9395a24c811bd22a35c84d91649d4622cf73109b2ac66a2ca398a4422ca30a33b828b35167b98ab42aca34882ad173166b26270b)
(br 129
(k 8 13 0x1096090944d273b1135b9fe8b182ab084972c15592b21289b256e3262208f4db04426a30727c245114489b31582ab083ced06444c1898973044b87d2d5825b0f25ad3536b78e92533420c183255ba6ece0b936b069f1d858970899731d4db05ff4b1115584fb0492927079d846c9537aaca32e4cd858489464db04a8a134d7fcdc25725499255588596e4fa5cc1256cf5c864adccf669214adfe1365bcfd3d29b2110b26d3f92885ccc4da173f4ed07510ab4ed0b2169b9fd263b05)
(br 133
(k 9 17 0x2443d88525ccd1ff2b3a83da545b8deb948925167a5ae5378eccc117313a96b574304a65b8f74b8e83db3496d765713090d8c4cc767e0f65bd743d96e40b36560deb745a0c2564e1bc8b5c99a1ed5e4d845ae43252a2b4c945b342dcc9988953d982912989b0b7a5ae460abc3d96ecd418b2ccd5d15da9866d767f2d091449f26088b5b8994948b3dd2e26ab23a1a47d4c494a62cd4a83b917311832917a45a661dd6b1d5c92916b31262b5c76262e622e0e89d1c45ab40489959a8b162489b662839831d9281dcf3252622673125d427516a8895d214975898225d431d133578a166b245765249d07a8cac958b9568b1445698eaf41176b1171ba78305078ed2d2719b51928b4ca46698f3124f511273c8ad46d3666912565363aff9b87526427a569b20e7cabc898979991392a4422d122f49da2e0e2d52eb927e44e622d456a65f2cd968652544a9925654d5452548c9c4a5224a656b905ca44a194b342c491a69278398217c8310aaca92b99fc760a9310a2d5112863a648af26cca2b51d5e91d0ef277f93f0951f27737c9c852669748898d1c7fd745c9251f31748c9c4d917489175ca5e5a122b913748c9c29a914292e5655d9bc760aa3)
(k 8 16 0x116b926c26e62cd125938953055e4752b14e854d911304cf5c845b3cf966a4c13e369faa7938a12555e27d3612af94c59a4c44fb048ba3aa7b3d727309f23a98c5ce633c8e93f3142877192324a1d35231705c9826296f2545d229f93a8c8d90aae844a4c7b33c67c9d5a8e8ff49d92574ff33c0eb1192a5216e8b31e634b14b609f25b99e2635d1f34b7fcac8d9fe6783dc4463cc414293638c6c1a5c753616e7eae495a3a9b0c133d364889187a141ed22888a3b1c458dab90a1234b73f516638da919884d922c7608c926c5ae6aaf96e7e992917cd2c4acad5c93712ac948c9c8888b12232899244a2245926d98888a543fa859e2542de2e917cb355713))))))
(br 125
(k 9 15 0xc310743d7ab904fcc66a17266cae0e89c8c246922f5721274aa466a30c4ad0f5eae6522149b334d31362ad9ac798c2c4a8955189189825d23493144a89f4ba858615625d434966825d224fd24156bd22d23295cc5ca091722ea70d34f8f655a567a40d172a2bd92892af437a469508927f598f88bcf64e5664a54492a46469f08949e7ac9618c74acc9103156c727ebd48c959a2aca322c9f866c6d2349563a48b1d262e81a445752a25d7a24caba091742c69936cf2169312267aae932b25a469367e88da3431a4b27a0a7d7305051af49b0c54957a9120622d7a25b3f31d4b40d22ad18e81b262643c55946c940c4a92d4d58a41cc5928cf135389a646c5e629f24a25507071a2b1483c953e87af58621f2519242cc921ecf55a5409567cd55649ab59a25d0728a968d31c64b3f262228ab2048b0e64ba7698a7ce31712556c0d731104ac8e6226cc30a22b59e7392807336d758325156215362ace723092c15265589313ed39d8a1cc4c134e161634dd74cd286a89052adfa7391a565612d89c2c4f95a21f29b690b1572395ae493a4696923959119ab1485a462465cac53e246b921625e469548d242c5114f93542e1e22ca32e4735684ada685d2d2748c957a44c56a4b232ac928a38589f28e462469f4dd744164a31531496764ed334ad560ad538fd4acc429e56c526a95c9411a3ca54c54fd26467307b56891864c8cf6950f6ad55b358e2b491a6ac524619f2b2869f82ae425426a71339b5564fd43137234f9072bac133c4dc8e562ac55947231a6cf56c960709)
(br 137
(br 124
(k 9 14 0x8494b50cac9599230c9b50861a84c94a88b9169126d1a52d2b324fa16b2b14e1647155b259b31242b6a6240e5623418c81a2d861e483225569d64b14648c966819d1b4ecac46b25422449b21e33cabb6a4e9d5745381c592ab4ab366211a3dcec4da644cb0c4e8c38788b64aad8a0f667a8c3893267a4c4c59aab56cd4122a19a893d04a0c458a28c4d986a114e508a14c891335572b1326788b6193548d570f98bf44858a3e862abe966684db35270fa98d2c1268ba5a4ea14889145c55c9ca0c0c3ea62cd9587d0a1ae83d916a1a5b0c2a6a5b0dfa66aae1e2967d28c2de068b09e81a4e47d3166aad5a49c12a7b19a8b3188b8bb0c27493a55862552224e9566aad933d0fa1f49da58a118aaf26ca089d24c9b5a8a31ec9326d427d3a8bd09334ca393a745064ea59f40b71ec93a5db4fa26c9349d3aa14894110b499034d9a67d18226e82c51224e89334c9b3ea865652d5b25)
(k 9 15 0x4c45758ec507d2f57298891a2cb762cac62b24458cf48eba4ac67c5e9633e06ad0c70952b4c99898b211a662cae4622d3f2f4c73249fa4e66cae1616eab0245565bdc51267ab4c98bcb4a18aea2ccd2b6621ec45b0ca09836b62cd448c3157a63c2d5a34d0b23cc5958ab4a455cd61f2524a2e67a27645cf5253e88b628a30895b89161a2c4aaae2e45cc54d49f8ab8bcf48ba7f250fa6295d929d57a23ccd4c45e93549556c5638d350cc51315b8b9335571719e8fa2e9527e23da6245560f72333d4628a48eba7d23c1c489a5b1516bd1a631556c708b24e0e34d9f03568c513f4d4a9a7e48a14cd9ea4a54d3f22c2dcc32ae828562af42ae622ad8ac711626c9db4cfa30d8b038e866cc4568b744cf442b1444cd41ed8b2140c56b1c2ac66c5e620ea3da8cab628ab3367a9564c444c9317fa1628298c8d56142ab4ac628b72ad120b72acc988cf488b16468b8b8c109b24c26d82ab8ea847f94144556c51260a32863a9985851936997f9473355731638a0a4496a92b911d48e824749188b157afd))
(k 9 14 0x9f0f2a49f2958849118ec8d360a34e91a4252b2357aac5590524b1d12591c25370322e4f89f444f645c3dc8e124444ae120bd929ee3b234d84f8ad639ec9b7fb4c55a36878ab8b842a6c1ceae51a46ab26b1b4f90511b82ae29f11248d36425113dc7455c3d7a11d4dc16062848dc15712370f13d3f50355a36c97cb0c82a3a44521494a4c757a6391d16a973365626297335f224e8ed247ccc44ad164457ab9256296af49df325499251731147449676494d7090ad24acd888c5246ad53495a7725848a12921cd3b9290950572b713b84b163a8b092cec6285ecae4b23848628b92d52588cec5a8bd928b931613238ea6e0644453be49298e81c74888cf48df233e3a9b12333d3648d05207111369093f81c75164948b2f616b90bd9585c87356a2c25562569ec4ad0337a6e462f4f940c9497b2b5b895a6c1ad7aad67c25a642498a130f14262c746789b828ada2c9b91a369f0cf88a0a950915c98a0cda4a448dd060a48e123149298a87a3b059091d27ca1cfc22d8b5342e22bd066a7c27d9a9b27a335323157a286524c5fa87a2e463352724ea131493c94326a62453e45cc63626292d1c82b2616f911635894c8c9b9254f646f94451d4dc0d8707)))))
(br 130
(br 97
(br 128
(k 8 14 0xc513e2e5a31f434535569ba1b2508d2763e2dc5196f1fad92e2f4d1434f71104e9aea6909a30708d275525e9663fc5b9cccd459374d8a3558b311146a7c7b27a4866e9a8cd8e9fe8b1fe4f9669b12788aac9a16eb968c8c4d44eace4e47d2388bec9e8a2a548d20e7c8b759a74e60994ad153d938b766893a5437aa467862d34bd2a64233e1a7c9dc2a5f24849bbe58a1333786a2c4a93a6296e549376687b264b793aced6116c51168d18a5b8459669d1164fa34a2a57027313d8ba1a515f21fc4a9227b12a2dd227359c9c2dd121c44fadd22cd268c523427cb36291a3ecc54a9cc282c5488bd4c8a9cb53d4a8a346c9c96837a4f2d4a8fb46aa413659add2252496d354154b35a31b)
(br 131
(k 8 13 0x10b37cfc145919cdf61ce36b324e998853f41bd0ad18d8508d14ac6c1c51a4abece612e5ed64858731c5f7275c9231a27326c8ca4a9097286c2c928738f90d2e64e51646fb10a3f4d1378851f2fd344ce2447cbf44949621682d139c6ec69f04fc6e929481726942a2c91a6c1ee3e3353616749173214342dcf645b450b1bacc3c9e895948fb398733e5218d8833e4acc853a048c6c4abee9b2713f85a375986b240e65253d4ebe521ad92721b370ca62a321bc1be427d15245a8572174992146f86cfe164844f9f2a1242c508b9bc3454e92928a499c739bace371d)
(k 9 15 0x33e86b922e5098a1cd66214315224a8b3429cd3f1b10b9b972284c50854deb2a7ace370f0a31729f0d17f9eeb61727fccc7f9a32340d364753348c2863aa344499bf55605b4fb444fa062e42da7da34d0ba5b85b9cd3e13e711fc7b8787b64acc648cd2a70f27da2f98dc7c48e7e8b8d140cb38d91b34452636b35b93f17a68c8c5b87391acdfa2acff09d5c9237fadc26cab91bf493c6c284b310a59b463627e5cc2c2cda31b5b9237ed8d3e4a4ff1169d0fa1ec48d032eaad2a2aca9669231161ae06894ec44a689d336461f44d4e2cd59c6c2b68b9193f5491b59bf59248c40d425bc94274ab9f99e4fe46fd8ec643d87b55a0685885a4440d431d5189fc2c1a34fa6ccc64890a52c985d0d6e4cc9988928d560ffb5a54f6c988827cb342cdc43cc9538b726d2231464a54f64b5351224ccddf26784aa6e5ba449b92ac959dac3254e26c852dd223247722cf624e9922248a14a1add6621e4fa159e4d4a1addf24d1f25c88513242d8d3e10b5987b46370d11793a5219e859a94924f3d9190314717149918ba19d32b315651cfe4a17255cfc91c5c4e95624e5d48c4aa4b3539acdfa2469d26a24646a32869fc44938959184286748d8ca3558711259a89191d8c488e3274e893a474352572fd15f49dfa123355045190ad119e91949285252566afdb1c6d3e21a4e99b351668bcf459ca4668994a848a133f62c445250a2533f5489127aa4a84c559bf592fb)))
(br 125
(k 9 15 0x24e822e5a2fd21649c1c6994626ca391862acc519113f5667324a38b1c91a8e7e859cac63d1e4b0b3d90728e85c947107183ae52691246498af334f624c48d9a7b888b348e3701049a750d839018d8b0a74599a68f928951234a91ed109539c4451d124e8368f69163c961213711025e8a8b91bf449549145224ba8c8892e93c1d729f172093a4e0eb99591b23d073042f4c792a1a4a9ec8693b51c65929075ca4d2225447c6469c3447ae42ce4a1cd8e5cc253eb12126691e336362329106791c2446522cd7e8fd494254889fac54f89548c2480abc38925958710c738c95222471b44602cd3d91b1418cbf4af0bd488a34fc248d8bd47946445fab94489911e4cc942563292bf4629fa13a9f27e93a8e9192c243891931622245fa28423e8e91928939b40cf474da4f1b44602cd5987110336c650109d36c949291b0d2326284ed3ea3a764b0912280abc07eccce69f46ae582ab13a13e8b5e84e9ccde4ad01428bd17a8f0b39cc9746b0448a02854d903046a4e568520258c444d90224d2ac1116fda7892af4d140c48dfa8893326b3f0e74792a7c4dcae121c50d222b91724ce321676392a448da0f2b27e8892b8dc059acf07b1565498a9f9ea1a05ed45469f24c5154d7eaae322ac930fd3d96683af43db155e2544a8c72f5fb190fd55b16123f488c3414efd4595629c6791b23d263f467c6d5671a9a161569120ea13dc642a51e3d8a988c059ac9)
(br 105
(k 9 15 0x1575bc0d3a3f5255ec64166b74e97b011fa83b14838a4cee4a2670b01f4bf3fa684bab8972a69f2b29a60ced6f0d2320f6b1868d114f0d5b88695b5ec062233c7b19f2b21b0b8389da16bd27627cb12de5685a741ed6242d3e4ed6f0d92c9c3f525638bd379264948cbf53e4ad014950d67a6c28d8e1369da7c5b93b31d3f2513e608a2af463ac5fa046bf68a735bcada23041625bcadfa7319e4ad6e8f091cadfa5eb1e330903d9114da7da21fb238c93b44426e669db061a56ccf3042f49d9d88b48ade02ff2462029388891256d17e89b24d0b8388ca3efd13649893a4c49a16170758885a568f18247c0426d830d256459370767901202bd3443fe661ff5b91a2c4748d8094d3061b3b17a494c141c25d521bd7b1d4e886a2c41d1610b4d68a9c1ad0da6aa51a21a8b12ed158cac276322a445af4d18394f2574d86c2d6eb9)
(br 129
(k 9 13 0x7fc6c519fe3fd1d5ba6c23ac17f8ff1831d4d92566aac5b8509662f485b3536b79292342cff049bfe3660b3c668b9334ff49885b3446ae4ff4594510b5e91b29216cd246609235e99ab9090a369aff4dade56d10ab649238d8b32c442d669f11259aac53c5ca4f2595a3acf47846dfe84b251d5189b1721b522ab0cf8497215d49d0c48d35ff2b1fe84b241fe939592524a46a44b9558abaad371d60841c2c9194385a6c41aac859438da7c50e127f90b66b2419a48d352555a162173324aa6c8ca6c7d371d2c2a189d3fccd1671da4909334b93fe8246e8a1a29320cab47448889a09a2cd09b22d12ffa6cad6f190cf8d8cd475111671b4c844966ab11259a7cff24e4965646e3acf478ff1564fa16224cf7fb24678cf92c75464cc948cd2e6b23fe9b2b08b7f99ac9014ec54da04b126691a693b52426e675192c756e42c54616b72ac2acaba6d3e648ab26d22ff1565b93d4fae45349b419321069b2e56a18aab23695a76b716e9b5395192c75830d)
(br 133
(k 9 13 0x4a453526b92ba2e69ac109ac251e63972fd17a12659a464e10a9b18a42a4410a9b2451ebd848cf19e49946bd5c89f24cb310226d7259add9b2508d255822a42a63699a446096e8304ea7cbd5bd157223c38a744d9234d123a6ae42beba27c91a6b0413a5b8932cd1f2bae8b91565ea445e93e9b42c961245cc72cc2e656b7137aeaa299c963a2ac68a7cc913a27cbd2a5722a5562448d9c56668add9b192669385f20d334d8949a2836685d21495a4e99933909a34d5c93723293a443155664abc08537c869ab96089132448c9ca4a6f1d1f2cd19e60ae6361ec47906f9304a319e60ae44188f958c128d725655148c9c67b34a8c764b0d0c5a08a8aa64a16649b445466668c34435264dd67259389324a86adccf16e9717a67aa5361228ea4c2cca4c8d470e29348af4c957899b3cb71524593e6889f5ea8c308e24289f22cd15b8650a2a44fa3f98442a4e715ea4d722a32525619f5186ccc9289f68acd9b07)
(br 89
(k 9 14 0x853352724ec141c8ea120e7093344251e86c9e4a83927344345facda9a7c3344cc9e4a7eaac3351e157272bc9e93b096089f13e49a74c72ac3352664a3dfb17042b461224f0166868c9c49e4acd83b3c9ea322029d2ae82107194045eb468a4961a46493c3486a0e7ed14839fa2164a9b8e89d18a73073a4bf494c96120e3194349fa821b471206c3251170121a244a99484fa0e7520438af68ad166adc648d1202ab938fd41c63839a6d57258e85b8734f8b73f656d1156214bd68c945b868a56739289f1ec9fa6eab7ec661224a7b07b2ae32929a2fd41c42632808408e248aae4a26c1948148d15a2b766c8c264b50e33d314a39f21375fa4c9433e6f0d16e4957a4958a2dc67a6d0a19e5ba3d53018e864a4c9585ba832b8ca1a435014c92b33d5f19e1348f3d92626557479282568a13f5b5ae7b018b85eb3cb717a62a7da29193880992931254d98a54c62c5d1e495fa244938e64daf5a29f29e928854062eab08523e1a13eb58c90f0f691474409429f928a3c9449d1eb580b3ca091624f018b91d22f279292768add9b1b)
(k 9 14 0x2e48c8bd80bfc4362e314ff0bd5bae53e73121137014363a32523405fe8513e494b926c33d1f010cf47c363a15367c6447c05fea920268a1a3e4ee0917cc346295e4f54f56e3b018b90124a4362e2e286c1c5bb15a29121a5eae53f270c90e72b7f99a314cd049cae4e7fa243fd3ec11fe66b3e321728d3344d922608b926d9e47448c9df266a847f85caa4cda68c760927335f31f0e6549f21cd8266b14172a933493958b92a460c9ccd8b848c9ccd7ca3e0216e852a4304cf429529b2bc2159e60ae492a2e304538a760a4a4cbe5225cc9c5b91e26d0a7cb361a3fc92c7492a7e27f25aec24cd14218317578b922e91938609faa708d609fb177f8c118a27d3a5ec949f94751656fd84863b04848c72f54e2a4a8af4d65098afd17a508c162c963a2227ea4a2448d8f9c4c50fd494f6a166c642e4ff4698a22c5c99aa95b88d11d99a2e66a84c58d8cd22f27888b91515e8a962c745b8c5284f6cd92c0646ab)))))))
(br 126
(br 97
(br 98
(k 9 15 0x131282b324a98a36d14343ed25404ab46d6615725406462cc9747d014369b1710da6bfc4582168dd253a48d56995987b2cd1b3fc41e822ad1b3fe6280a65531d09898d172ad2a12e9f0e24aaad523450d1a22762f231a22461a256027b34898956a909f7d94180c5c4fa1e22c3dc6e02d11313ec41cb53e4c52d80c353311222233234451d5591b1494caad66122429161f49156553231167fa5c1169955ace2e28459a44ff13f48c2c51532535231186b2480897a3892d044265a41e83478589292280a74ab46e3a2027113f2710a39a5c8e9274ce027b88887a3b331232d7f883a3e256321c4d192a7c92c3c92a22494e31d08cd4ce61cd3a910a32a47fada2e5587f12e8b4ec0646bd1411933d8984e993131930d9382849d2ad933d8f8d1285410731069da087550d1d1d92826d427513a41d1ba09429f04e9574b8983daae4652e371d0ff4d9168589f22e362af2355c3e62f9)
(br 74
(k 9 14 0x13f45cb324a8cac4929f68ca82bd10da5907a090791be42353519e3dc44f98987b8c9431ee1a216f98388bc650d3ec435178cac48b92d67be48c83dc66860f6f941d198687b0e6977daf5221431b1494962efb0fba4941142f992a63130ab4a4a38b9ff1913110b98943257cc1c23519a68cd525319aa520a385cb5f2216f983c34eb4708ba467fa66821430d0ab4cbee6a3ec4365a92c2cff24a3ed718cc8c1a248d25097dcd448df683d057a1572321a83c2c1ce0e8fc6df24342f53655a37190e633c8b95667974bd2b932fb88a7ca6867957317c9194c62241e521f3133ec949f30d4c84c63628f3189a46f9444ff3d896af43ed1f4657b2913127ea99edf71125a1567b9e88994b8db3cab98be70a45c45d2691ca64a2371f067c6c1ee96a9aadf2285317fc4c1cc7b559094c65233d318dbec5091b988a142858922509a6f915389bfcf70d9ac3c9a8bd2474109dab8fb51cd62e3ec9d166ab46c2a59e59a643ed2e48d9ea31a2868915e9ee2301)
(br 66
(k 8 12 0x4a489c75663ee2e15694c2ca4c5c4c552192ab59c4e6aa122e5eae40e22dd2350c7566055c7566a19a91d0ea33c39acd222853efb8b9231f7292e57b2504e92355c75661f69f2a49713a55ace2e23a92c8c91a22b3122b95ec645149acc5424650617250bec88c647fa2e59d8d221314ca844194e7da33114f9330b1a866b17262ff87c34465fe167358b8496367dc5c929314953a86c2c91bfc8fa33114f9314944d5f71713189a32ff24a9a88dc96830b1f64c50d4650711a389ec8c1671b8b8b985c948490b988fb8684cacccf15767cc63643489a17317fcd61ed1)
(k 9 16 0x1072271d3443fd7a3fda3194045264e3fc41be65a42d0f20e530d08b8ca0232464bfc64c2d118687dc5ca3bfd1168897465012029f09745c34b1889c663a80acc51e168d87550825d17318982874b85a372d1932786be44983aac499918b1265fe236459f747406220eb1346c0ea9f8dc9c3ac8df2d14e880894a3b49599f2869a23447ca3a64accca911a299086acd92a166893a44a3a3a7512348ae441c2e646fb1fe88c7d3e07591bee8ed11132e5230d5ed14526160cd59d262e262a933454875598752adf29d8985ebec47d136688d398bd32c6c5e91a43e6250a3eff13e8789117c48a1687a22849c5f624ef933c9712e3fc3e269d6888d154469d4a10ee14268a63133a85995343419944f92264a8c8990644d22234a1878cd649ee1a43428d52ab099678b355af4888674b96654c2a6b7572ae6728e469d80cd42ce2e0ea86c2d1758827cbe9945c4055323132b333e6a14b87acc3a83acc61ea99489f04c8ca911c449a86929aacc22cca23271284eaa98e8599cc389a29f0a5a44b13e93138931435a21264d9d543471623894b46e6252d431d7c855a1a68a659a0fba39354a61e08ca7562b38e9c44f83fa761ed1045a76470126a0f948cd6599cda21dc6b5c894bec7ccb450cfb2ce531938a457b25))))
(br 133
(br 146
(k 8 12 0x22f1d166868cd68a640ab66cd5320e2065a5d2522b38eb3c2b49933e2627d365794b226a909d4f9326794b505572748be45c8f9345361f26893e932ce4e2bc95a6d5221b594d43b93e245672756857a84578a989848accab93d052a50425556912e50ab112395a8e2bc42ae4cda88474e29b2e56223a5ca2693891d459a794b522244b9166cd0af2451e2453a5cc25a251c62c7454abc16e8f2ae2693a443ee46254d159b3682bd)
(k 9 16 0xc57ccc4126ff588cd3fc66acd7b3518a4c454ca42e652bd9983e48525537310f998a4e0be4d916bd8eb16821733168c1c31cbd88a6a22ec914384af65a47484a97351663e89a9669926abd48cb4474f95588ed14459233564a847c941171968aba0a457a95a491d256286ad9692d47692bd5c85e99f35688254d14dac43e95a31d2a1532b567455ba64488753347ca45425c8ae99af9569112bb410f62ccceb13e52aab1f2425668eb3e620ea123534caccd108b4cbe414948a828f59b244b61225a8e8f691a4a2223c8b0ea9b1ee82bd23a96833cacc91665e9531da0a2219a831d5111531d3e662ab62c4c254b9948a92e44acc45cb462234484a26913366a252688c72449b25267956b998a54989a33558819e59cd51e4e9569114557ab484a22c5048c9c9ac253ad10959692320e939494588ae57a2bccd0cd9ac4c4d64e89d24c564bec1572d7f99a2632d4d8689f731898ab10a4dd1ab10951d5632d4188324c98c4c5e957371275ebec1d495589563fd7b2d22e24d7a55894af5f7634888520c9517a4452ab91379aa62cd3fc41926598912e65a9b8952e5f7274f8cd3fc949565897ab926a98c4c4c956679515e8bd2caaebfe533719a4a5724c626fb22e57888a4ebd5c8acac4a896188af626584cf265ff2d568265224299abd19b3526b31172668c17fca45148f9b8a9c9cff96be65618a9abec5994655cdc9a8ca62a0c9b98a3ed379a8832227ccde8aaf26ea4a5a94bfc62a66222c59682ce4f113e68a444f93049f9827ca466b1311320d37a29379ab35930d))
(br 127
(k 8 14 0x11d27af912a6289512a62a9ca2c245098a11a7b4ad06561429523e50d1464b162f190f928e3e1272b17aa38cc6c2a485458851f2a98d8d13e44c53568916b111168895588c57ca6443e1a7c93568b3c8ca22918d19a8c58eaf5364c4a126a91af42a4bd62842d042544c8cec5a0aa6632b1412c33550895d058a0cf4129652eba0da9506728ebac5a09a662c7182446630d0c5a0a3a9a862d0646679831728243446a868a2835b1428695b4b9a8a745c47943414a863cc52b45c64a574162be557131a2344cf091a2e2e48d3168ac49688b3466e91af63222c9b15a47d374fd2e1a0997c9a27b26c3e53a4d44a8ea97262855890d5ea2e26d3)
(br 103
(k 8 13 0x24a68a4466a3a8b202275a29b22e5988e99aa91224dcc42dd22b380aac222b93361a4043453e4062f2723a9b51880917928f968c9c9b21a8ba4acd59c6c9182de2e80a0f4b1f22f63280a6e3a4050d8488b4348384dc8e0286af572d30cd2451e13268848a64d1495f24963ab38d88daccd1434265671d0cd24a47a4566f93d93512a66be49a8958b8cd7ca3c3259b0d24a445350ada5be6128b88f2a49522e9166acd562f4688d180c4421268cd61ef90635e95210a9959c753713058926958785997b2584856c348d89356a1ebd5c91322684a0335162d119a848cd5989127c8dc0536bd91855a4458856d1652b920292a6acd8b9011629526a5e9a30921a9a899a367b4ab3434456a54d2588bd262954fae4649666897a15d335665e9a3453a89b4cd31428599ecb14a85ec044795658a441ed5acd9ac4e22fb)
(br 124
(k 8 13 0x21a62a4ab70af1a2cd4999218b091a262b356f1724a9893109962c24a287313e9ba5c960e2dc125a5c253a9f6891d19a4dcc557230b745c9295f4aa7c4993e22f255bacc92a2eab938b324a86a4c86aad5e51c9884fcc51d92c8d3622e9f2dc45e1aab66c6c87a0e9189196f258e86289b17a7392c8c68a1a4f8735e9255bcae12d317a3d88694192af5261268f03ea829347cac95a4a8b8b8bd0fa28e4e9d08b4ad1d324fa668992f536650489955a34d1b22c9b4ec94264fa518bd2369927536c55b8a914262c750f1274254162b2452e469b037c9ca2a354254c84d7d178694b29709568a0af4ad9292329c47d050f4aa441314c91648cd55a4c53526a91cad0f4a8a989922e47314445ba1f4162b355713)
(k 9 15 0xcd80accd1166688b386c6c8ba1a2e5a2d311e6292d2a6a3cc61a548b91d5016888e98a42a641373f13741808ab8e9d567132028690d44901434d15991d425a62a62767e4b566b708f1ee7e42566ab8989fae5132129f19a84a2651d092a6a3c4d1233566ab7d81227b89a542b5f627da2344458b9a3bee334524e1ee2626e9f8489995b2ae830114f198eb164646c48d7266a26244b91729f25d4612da9880abd1a89122669729749bec3148f898fb16e26a9147c4d1240495a031f0cd29946fb31646ab12a2748e9cd2225c8b0b795a4a6b3ed72d309f4aa02157232832b0ae55c4c237415b92b11efb46d3e2dc8f55c9c0b6398beb7958ab89a371d48892a031b25d5e51487922506028ea4c4892aab0d150656345018da7d9ab38baf44c95610b013156e4644298b1d17a4066a4284fa458b092bc1c68a86a02cd8b90d45c4062eaf062c5e031d080d0480c5d66cd8d8629371528322c66c5c63c26322650933602b302b57b450718499a8515ec58c8853145e98aaf33602ab9185e88b8684caccbd8eadd23048a3c51962638cd4796d6616eb345c5c6288b91759c6454a850d4891d1ed2321223e2eb366aae2618b090b355b344cd3555c4c5984fa8cb39a98a1667316727578a2c9c43523358989a93549a244ad41a2a6ab366c5c17b6f3989aa464e10b1917ac526b018487b122ab89851566639ec2867a8ca02ab66c8df6c9))))))
(br 134
(br 136
(br 100
(k 9 15 0x2bc22d0622e06ff1167d88b3e8599167d56c4c8da06133135593310689a2c22cc798a66162a5f6cd15e6685bb34ff818998ad23ca3a7cdc578b766a0e167d88f18c40ccd45adc2b516245468d898c114e44d1628df62dd86890a744d6e7d0f61ecfabd0a30f28322e0642cfb578c70a33a9dc8b89ab4aa30c28cab30d3a5e8c32b43daf4ab271063ee2617a559bc2c669338187b22e26a5adc4cca322e16819134c5f661a34cb45126305562ad125e8a30fb44cf659af43ed262cab0c4e16ad578891f2a361842d1642d061a485952750aa7b898ab53ab59b350a7558a91670b08f558fb15cab3da4626156a90a345c0c3e4a1a9ecf45c2dfe29c49a2c5987f24d9efb08b558b333df68f20e10645c2d9e990ab2a6261569915659a268b8589f99e9dcd5f67b66859a2c2ad29859f642cfb3f8fb39a8c53966519560ab4d2267d98c5195299152abb59ed8695206858892549d2a47355845c2c44aacfb57822c7b8989f1ee3626e9922e16a31134ca2eb33ed2222c34a548d244534ab9b8771cd2a89a244588b469134487348adc3ee9a255567b089358fb3f90350c9fc2c22e874b3ecee2ac549174b242fb3da6586c5)
(br 128
(k 8 14 0x24d3319e33e6ea30cf9ba622464eb30b33e5262cd2d3d84ba6cb35b85e9a29b678479354589d254c513a8d4cbe4458913fd3253cdca993f3d8995999f2d55c4c55893cdd3e5b99f030b59d84fced1708b4b9f2ff5e82e64a5aced6e2d59ed3033e9ea9c4ca7c6e5a5ac5acfe3bc6c4d8ab22e26818f933e36a39b8b30eef92631b29e2f54f2ce4e8d846cce3e314952acbd899ee96c319a5351a4f8cd44cf613669ae4349133db359e0ef4f4c451c5c53d9e98c6d86fb)
(br 142
(k 9 15 0xb320e4953e2cd5623dfe1373309bb389b41e77255bc0c3e4b35e8bd7f84d84b9126545a7492acd6e099afbe45b932609129d0cd45acd571318a4d57a2663fc9b5ad9d4f4184c5174f2d5722b483994b509f22e6622c2d4ea9f4982f9376781966b7166bd9285997b6d17a2acee16f3f459674f16e55cc6270b29a8d9132ccf911a5aa251b4c91b0b57ca623148559c4cf62343296a630b5318f91073132a656ec317a7f99e29c4295226d8a66a6556166bd17a59a7c0cdafa64a77caac22d524d96acf8d92511b452d43fd32ab1661664794769a28998799296a9328c2face9abd16a2d6b25a69ecf858b5c4ca5ab25a90746c2c5999f1b2d62266624a7d31435ad43585f3ba343b916658585a98a77116658da644d854aae265ae3627e6b18a5a9dc3b99616a361cdc1f48b2b44dad56214c7b1515a6172504b27cfab55e9332669287d5ad2cb987b22c45d7e273b5b89bc2c45ced330fa9b8b99dad59e4cc56616b5aa654d473716e3dd2d86d316e618b733c2ad465b8ab2f4f667b0e6649c26d6e136a32dd8667cce06033d6b5d9fcc4678b94d85ca8cb761867a0c5e99eb9a7ccca2916516662f4a7b3d6a29a8561cde1719)
(br 163
(k 9 16 0x15691938f966a545581329b4fb3cf966cdcb924a0f6cd146ff26cea3fc59a6d3249452e4a9b16605f4c88b3acb50641cb392b34494d222cd13aae56e464b312d49cec254f6599d44896625536995881ec5f3a8a73315a4d8ad57937495220d196be59a25ca2c1d7293127579364dd2548972a314b3c891939192d4d14959ab35e89126ccd15e7fa2c2bccd4a8af3fe6e990c12ccf32555c2c1a54345956232852dd362328513217d7a7d16a14c2dc650a2f546778581cd7b378d85ec94b90929ed7a4c90b9f83da6e52454884dc1c4b9568ca967b09125d368ca96b715616e83cb43f8d232b45330b41b0c4d89b2b4f226d1a1d56a26c4895ab35e8928c645a6c9887992acd6e24ac124b315588511ab70989ed1a916187ca4c7caf460966ab1564db3c14d0a18a9923522c39bc4c4a84b90a932ad72496261670b0b34aa4a7b12d10b334b88b10a9328e0eb909159c4d7a2544dc4c24c735689b4fae412ab33d8b32264a9ed5acd67851a5451cb53105b428e651c940f6cd4a9293362692a4586fb)
(k 9 14 0x1a6a72169993729d6a4aa6c15653b14b59b81a56a83098cb532951326896b37858d11a2bd3144dad5a6ff06b448a39a931263194289ba157a5a89688925df74326283ccca18b34c50a11b6d29d6f4b091b58b34c507428449226b51cdd8a11b8ca142d7370ef4385a367da8d2ac321629e06215861070b10ac36893126e345070b098d2d374c91942b0d8a41c619313e5371b1315aa323d8b5106794cc2d2acd1866797a4cd17344fb3a8fb30d2a5aae45b8ff818ff0b733cf71369859b3e362e4cd19a4ddff0324e33d9a19a991f28b9bc4d561ff4d27f5919e33d9a93a27512ba19b5da79ff190264ab1568b66cfeba49ea215659c4ea618a5acfeb32d8581a7455c8ab11a93151859ee26bd07b1cd2a34d721a68f1667f24c29eb3669ee26cf7d8b712753c9bd1616af13e27d562dd162ac8b13e45a0c4f8992d5265585f45cde1633d3769bfc09985be5562cca75b826616832164d5f69567b34859f622cfb8390b3055627c3aa2d6e2d4fb67ae47c8f9558668ca8b2cd6e22e1dd327db34b967c4ee2ad)))))
(br 124
(k 9 15 0x2a52723a33e1225a9f45ccf93a3c33d9a848cd2452a19ea3c9e4aad09b4f8cd67c1c4253e558ab29a92c9cc58bb048097a66901628b2ab32752e4ab730c879274c48b64864a8d5a1ec62adca326c62aad8224e50e2e51d36930c58e92756aac3d9318eb0ca3860943698eade4b131274f92b678678914fced4683812250c963b4b29a5e848a764a5356b2b5b82d56e4fd2c3d8952d59e475254fcec6787d494b55bcad82d32964a52d7f864d2d2d669290835acb418a5aa0e974d5b85692329122a587d2bc4aa466f2760894abc2ce5a94b344996a20da32706f20e4ec38382bcc33715e345872d15e61849abc5ec4cc3a3d2c596961572b2b55e20c9f6189f30cab1824789b9bd465ba74a4af45b956ad48c9e4b0b16e2dd66234b7398a35489d0ee345252553e8ba8c4984e92a554f85ec956eb312a5393206d56a4ca323a4cabeb392aae4e1eca324e244ad32616930954c8958b8a392aad5e1230b2ac55a166795f5bcc459851a9c6798a5ec94e62cca354c753626e92a4ebd4ec494929f5664c5254dadc518a94db3c26c56a45324764aab89851d322553785a4c27d1733d1e22e9f16acf569455bacc29c8b2455a21f134caad9a4b4628c53989f2d4bd1013249f2a8fe9512ac59391354a8c53662928d124b438badc27e861224fd0ca79b89f4065a11668cb5310a9c4e965499b3587a65871b)
(br 127
(k 8 13 0x2c5170312667853d5d45ac4c998c2c40e76678cf5e85a4b72b948bd11695ca616465294c48993185a8c628c598b0d923250108340516ad2f4698b9405162e58668845a0d01a29d42f498c752ba5a1e40d0b1455ecae32850a7346062049932586c523a26e561a499344814188153ad69ab70b14753631556257431aca31624f9132674d8ea6c2b6528e846ab69a9a82653f4d4758aab81867cd4c915a64ca499a06499464dc62a65574d858b51368095a8eb3c4dac5a6c1)
(br 133
(k 9 16 0x16e9b2bc279a24184f4f922c30c19588da64ad66937464a3131a5ad2123378da6587350b933433632b7958488b5245256684c5073aa2d72b756ca45c82dd729b861d1c5bcae334da289f244c19a8b3136559076189b59d1c3288f96a0c9f15993a06919294d19e59a3ca6c6c20d5e22f1948b0461a568c92b94c1d2a0eb2530420cf620e0e22e8360abc3a8c1226b7959254fa6c5356e83b0d6a0a5acccfacc949a92a29a7709945cabacace4a4d4acc96269104bd35074991b5585b99f2512645c1da6b956ac426cc31ec93ace369282c68b194860e2530713666972b7959135344296e3d92759c6c49cf616f5151d672524e8c92594c1d2246d51484839465bd15252424de3683b0c68925a8b344de368387b256cf41e4b274f9251460c33549d6624526af13f488cf92c4c498a590a9310a97a699e1f69322e0eb956af426d6a67818683186b9b3d2c9888326cb995c656e0b998d3c2d5662648561899b3cc398cde364dc2c5065cad48c837d3493a7ea2a649f9735ae8a859bb0e0e53c4eb3cc32f40bd2de92912c45ba856683859a645ca04b1608899dcb930c2ac4e96a509527508b2ceee99b489f28572b798d2c284c1a595d266cf252c398cde4b1d0b322e963158651441a264ccc59a13a4592f45242af0498f6950ca830ca3dc4e62cd568af609274c4c1166af30c568cf4c532515833704ccc59a61a563615e66ccc5255e66bec25652314954cb0e0ec9)
(k 9 15 0x22626e85494954d925214c12dd7266cac26df661947898b52a4cd15266a6408da3a6df6618c369a160e2ac89a6c25536d3609135bc3cc924a20669a0d1309d285625b9a725848b32ad9a2ac126fb4a96a92b4d72ad16e16727166b78d89dc0d1b9a90320707146599571b6284ad6b030b5256b76993b81d34212d395c1c0ca44d6a50b4e7695c9428d525c847aa4a14059a2a4cd2153319b254dc6d9e4cc5c94e628835ad2c5349b44d03b58b3131899ec265294ea9a244b12856698ade97252324dc1c8796633c92acc9a8392716aa9054aced6990a1678cf908779883b922a11226559a166e26a9ba648513243c59d7d0acf062a66a608b1de96990ee4586559a16bf3189c6d871d12611f1b226b75581ad2ba6adda60b944d26fb1a6b74b85698a2b46695aab899f669c944063a2ac9f4064e66c6ca9a1246d9a05f958738da45018ea26b7598d33ec305a689c2446c58c95f630492adda6b912b46d667db359e18ab709f4ab0460c4c899271468d25582fb127599276092731495988b33044698b0157825556cf16eb366c6d9213e3f8489314f96c4c61e489fe86fb09f245017da8c494475a74da5adc7d96e1225661efb428a8d0c42bec4296eb310a80b3c9a33c2648592acc9acc50168c6d8717)))))
(br 136
(br 98
(br 97
(br 85
(k 8 13 0x8d9fc648b38ec4c20d6701112a327a464c9a697a9186759a1452d358093f192f9899ec49d313363240c7cbfc918b38ca7e3a48c59c661e12a5493a2a49d8f8f989cf4226a94c8a927d0b1d648339069d1f27f28c7b80e5c27d238e87f24659a161e1ed921924fa3a5ea2464a1e247578eacc3251d44a8c7b8c84cbe42cd0a3db2626116b30654ebe4255f2a30957ca6a7b80df49e887992855991b192a344935324f6fb)
(k 9 15 0xa39b919112a34e99b351533fe328791f4c447d3ab71927ba5cf499881838c989cb49991354e6e13e54cceb61fe7b2de971d0a9c7e7a9a88196bec3d87b598732753e47cfb236421a48d26ec93ee063ec9d038a751b0168907494fb10247d25448b32369f4ebe48e992809f7031f64de322464a3ec54c6420d024fc953b3f019d0a9b3ec2159b714fa02d12887b26a908b8a7d0168ccc9bc0c47e8afb31d3464a020f94e902b7a584fadc216b6515358088554e269d4589f13e9d13e81a8df628d018dc5c4d5664b49fc75522971d7c822d532d688a2944b51073ed13a3a1f3d1f628afb41d3e8784bd16032d1074fa1ecd14e40e0241e6e0f71f1171329701a9c750226a68bec2cc8b649033e43dace3b131377ca5b018d91d27a9a8a96493140cf98ec4c344f64b825e971d7cc05fe13f432dc838a90ff4b809ac167134b8851a3254f8a92cc92b45070b0d13fc6c43d1d8389110a9ac74c98992d2374b4d6028b0d14052e5992134444cd438c253efb4ea6496a4a545257d838c1c3990b19071968711ce4afb0e2123197f8fb39dc53e3ec92a142166f093fe1e4dc519663dcd448cb60256d1f49481c0496c4c919699294f56c9aa076b217678cd141aca92169752d322cead8972ced71944c4d917074291348d0b51cdc52c45a748b5323e8989b44c2d90b5b4b9f2ff07b2ceb6819f22ccf989c6e3abd))
(k 9 15 0x13b21681a749d9cc69bfc2d4fa34d0346a6c4060627440ad566cd091226ad40492aa663a3654e271d3d85791d44d2548acc3ed1349522a321e44e3a9b11357919494a2c4d224645791f2544d5a465252a7138e9ee1607181a748f1cc35b1c928994e91f270c74891f16691bece709206639233991b23c69a06c78ea6d3e3e440d2e4f5f29b1364f89b4b9f2d37faf43d8226914cacc44d32a30af22d1e7b8588ea8c4ca2eb33ec40e0e26a737dc253e4851740c89be5fec923a346323e64a27ebd34452e3af9898ff1ff0b2425e9f268c6d4646d0b2123e59a54d1b89a2c8092524699c663a9b8192708b4eb34a2a6c48d37032322748f92c2c13a69458bd29699859011331d4d88ea964899a8ba9c4c68868b360257c244cd4597a4cd4e271b59adc8b9f21831722ef98991981864bec909f281bfce6464fb1fe17ac78987b7dd1c5b98259a470f08d2f66a96c042dd3a1f3233988986391af44cacc4c94ec7429522648c8b791a9e071d4d8fb44c5490144d7a7b0f61535e9ee27233044764648e0247626f957840acc9190348e0211b0114e0fe5118e45a35331d89be59aab))
(br 102
(br 125
(k 8 13 0xab3da542acf7251356889741d2311b2acf683cb45587125567358c9d44652a12a9312aab9e87b0e3193466a42e4b0f25a23e4a2a7231565acb5253dc049a883ace4a214559ed2a13538c648da32266629526a1ed2ad14961e80b0c0719aaa489a36b33d895237356192513b55a36952e61e126952a42ac9323c7b9f8479ec8991e399d66ab356892c0c2cd5a4897a30c899ed2b1926c96a4aa980b3c5e87b1573f237174a8cf0cf56c0c55901246ad3db1cb308538af431cf667823c7b9fc650b59a568a1ccc712242aac2156667a3c061cfe3298aacf6216ab6786324cab22631e7e98a367b0d253cae8f59a541c52623c85aac9367889a36b3232c73dab66ac9)
(k 9 14 0x1f2930e24953a405a27cadc9f91d5e9f2cf13189a4a0f631ce23eaf63213ebd2dda23e42547127e7d5ec64263254fb45270b0d15b8ad11e5bc05f215ac916b014659e192495315bc8c47898c7459e3b3b5bc1c5ba0e27cb780be42e63a4749f8c847a62a980b3d161074faf441d250ea5ec663a80add370315d45cbd42a4a1069292b0b12b233d89aa7ca926a92c0c91a0685a559e26223d26f90bd4291f4c52a2f64b230a74c50a92945255f211e98a2d9f0380863cc44d6625e9ec24b319aa2e47606cf26a9e898cd55a11f4580be626ab0b5255368584ac055626aa911345891a175d13f17a291712655c4e6aad1264f91342556226ab46e2e2ad071171985a55921931311d89a1643c859571d38c940ae919289f23c2b9ed2a2467b1571d1570b38c649184d9ee269aa1e136854fb444a8815a855c8e4b015e9030e256a6a2747d13aad9288f5a91b083568f70b4ac6424f45818b58dc049ea2e2b612156ad4764a11b3da543da3d6b1367913404d111b8c91b809652f6262625ec4d098e9a28510b4749122645ce2bd8c881a1622e275d45d5a23717809a34511d4e961549a258471207013450227c9b2ac8ec4c8ec0d0b5ec956eb30f61c47b6482053238a6c919ee0e3e43e68a2a593130a92147b6490b83a566213a9489555acc4e9571d41e4a0c94953a5ad7492aa446c9142a1ebd0ab326061ccab2d49d598ab2d5355490724a5a855acd0b1d1263dc3d7a7108ba7cab21eb306341d3ebd0e655b250a2cc55af50f324f6958c8630f7291454956e9914541d255e9254c89aa1507b8a7c2363dcf52a2cc7b47e6a4dc59ca64b0f6884093a8b13781a6c255f22a5a27b09d929175aade02c3))
(br 94
(br 146
(k 8 15 0xd342c2ad67132125789327e7b89bec69a168989328c93936d31f24d8fa5c92256c4d1e3e49b25aa884db1ebb0b09d2e53ec3a1861a132324e84c2c3e8af5689ad2c55d04558af1948c4d66574569f4a88b18b8b115c7b9fa4439839a7d370922e0e25190a9b34ca99fae41c4851ce8a28c4f10a5b19c7348b0df74707b2cc559f75961891a86c32b6d32bb0b09f1567b4d89b6781950a9b34d8650d4752e16fb84c3c1a691938fb20f032069f5c91f0e626e075914b359672761c041ae3256c59a3f4b4eda63e455cfe465761627e7caba8f13648d3f3e556514f71f2ce260c719f19b394531e0e6b2768594b67a3c89ace071d)
(k 9 15 0x61ae45cab415351d0ca9a3c32acd5b1314b25d7242ca592f1319e4bae55afb0fb59cc92b69645cd130e4e2b47d2a6fb1f7173ac6427d0f6185ca4f0b2164ba4ec3838c3808a323c48accc9406262e468c245cab44884f19e732164da5d7284d1c0e6b99d89b42e130f173017da543fcfa24e7fc644db453e212fb3447fc661e80ad4172d32962e67648d37039e82cd2e81854b0c911032ca6c33cb2b923e59ab50a1ecb730c9b5acf62609b9189b2e4429f6168988561cfc1f61656da60913d9c48561a2644d67532d61168f2ce9e19f33b3c0c4d84eb0c9b3890354d132268f3fcfab58c826e832322626cca64ccc13703206719e88fb0c9fa069b32ad6031d0c32c89548891648b311a1672db0a455a42484922950b0c4d222347b42d5ead7d8fb1f69f0c3425f70f6887b2ccfb42c2ccfb4f88587b0c7d9662cd5e5699207b2f87b24cab33ceafb30c4490359a2d231316a459226194b56c61c2d2e1a245c2cc367bfc13471479371c5662ce265a94e0631ecb2850f62759e2a685599c5871d8c83d9371309f69bfcc30c367954939fe1ad1f2ccfb6187d95cc3234478b3559ee26911362acd330eb6226ff6791359c760335))
(k 9 16 0x1231f31b40d0713381c6440cf94795d9883ea1567130b744d6641e062cd038096731cb38cd141568b8c8ff33c22cb348aae27350909f22cd033e5225cc2d622cc89be5562ccf90f6a91f23ed3e3e47359c243ec55c4d662cdf21ec7daad2a2cc7b54a44558fb4a8fb4f952b96790348481a26f91035ca7c89913216b969aa48489d1527ca3c7ca44ab89acd6f250f9988b92bda234cb733c54966c38c9f630c4c52afb117619ff19136d11f68399eb94f8d330c4c5867fc646788491b98a54b961bee1e1a689adc11ea9899fe27d72cf56868adccf1667cb0e0204ea6e160f94e9f5a67d8af87ac42b62640cf934536b71f245cf9166549f2ad89849becd342c7da7d72cf1213e5173e94b42d6627467a2eb926a69bed3e0a1cdcb9429528b26d4b42c52e5227d72fb878a2a04b926a52cfb8ba7602c3928d330c67c0c081afc0d6e2cd9f130b9549f219eb316e6195d67aa4568faf989cc454a6a2dccf26c44d3ac3045aa59eb981903296d3136a2c4df3250b7172cf0cf5cb0d5211ecf5987f9f49b0fa18d36b730c479fe23d72cf81c6440d6e1a654c0d9e4c4b3226cf0c61dc98a2ccf2966332be434e964da370361c063ab5))))
(br 124
(br 146
(k 9 15 0xcf2dcd3162678ea33cb79584eade3b132bc8992342e5613b238e881a3d3e44c80a3b035ba6c49e822744a66307a38a5a373113a9b90394a36a18e9230a34ec0c5b8b3939531b80b0c6189b30d3e26caf95881a6cc3152939a67d8e842d66698b781a4e7918e4788f4acb46186b23e4f414885991b31cfaa323c47cac549a71d12740cf22cd272a447cae829189823f1b61a7c4253657cac8191f29693acc85a06939a699206a34e92726c84adce642c49e16d340d1e91688b734c8189d23da68d8b755c9c3296a9b0b38da46af14b505378189bc76462831f8db0e02bd13642d2395a3a23b2380828ca29d31c34d427311e3e83e944992f61246d0128440b063a9b4f891a74459468dc4c7307d22691c74bda29014e91d8da6d6e2562064eb04a18e81e49d8ec8e029b23a28d2380abd56041cd5232053a9913ab72168da8c89a163990744d0b4ea6e3445e8e6758dd1c9b9568d937246ab46e631d14b4de06919311325ecdc4e95239d06370161b14918730b759aa636296b78190326f0b0cf2dd662029d195271b0b38da06ab938399572313e6788f1cd6e55c0d0b84849a46b342d5e04792c7b0963da459e22c94a456eb3117122cf599295ba169307114d4293a164c56eab16e55c8e26ad)
(k 9 13 0x2128eadc9aa3b2316e9581a69aff106cd5588eadd370330c335567f9871b16a27aa6cc58a1fe8fcd5822dc6199b351275a8b72659b2d8db4416ed116e57d93318d843c51916c91feada1b167a0cf66ab4264ad559862d42ae5630cab87a64ad66c6e6a2d455b140cd55cd4b5568c30b3678996194b57d6eb5988b70cd4caac297314cb0d8b1b8ec4c19b2b628ab10355d8a5ac758245cafadc49d2a0a94ca6c5b8a94cb0d6a11e8b1a22f4cf5aaccc366cb466a8a3345b932c311e609329b5a8b326ea3091a2d9aab14e609034ca6c9888b2666ec362c7637010d185941123013464e2561212e93a5449d2ad14058649cd30750c254a6662266029b12791a16af12e9390b46e6224f1b80b0d6a404ad09b4c9823055a16e9b236c3988264ca9b28ea9a8a8da6ec380ad63a33cb712a16f314056a9b13e6888588f4da7c40b3d6ab325a26496c056a2647b2372d4a838cf48d89f85cc45bb4501a2b0d9a30c0f645937135b93e226b784864c4c4cc8d873d17a26d014c839a3691acc18e47034f8a32cca69329b5b95b0f645d4c56e47450994d89945cdc22e6e266631b61c758b07))
(br 128
(k 9 15 0x838fb8d8a32cc9b0e65ca7c68a6ac392af484883a3684cb58a41c2556696c6d9ac91450a0adc8d6482cd0abd1162b52a24eb342b267b1b66a6a11b2829d0fb4ea36b54cb0c2cd1e559418d9415789f16e47d05721f659c6d9a48d4b3ec7dc6ca361af64b170c3668c3629821462655653586c515633cc364b3433e5abd8dbfc7f9860bd55c8c91a770317a2cd0366d4c69ae422e5669bfd0a2cd0312b59ab68a2cc99b0c61c0d8a18aab20634d6acf20659b258205aa3e6e2ae461cc8f2e4b509347972bd698cd12266aac5b94b47ae606cf13a48d8a4cc55c8d7a8b89896691a74a32de06c3928c51665160617b03928b95ab3c26ec59092154d7a2cc5e8a990a2e2681b0e0e24eab20645d5259b3c5988b42b2416e8b10aab2cd9245d256790307559add86cd1414291792893936a0c9566bd0b35e8930a959b359e2264dc0d31132b361ad42ad176485497aa30c195a2eab7f891a0f5311654c851740c3896e0ef4b26d32b361b16371d)
(k 9 13 0x3fcf64fa1642e6a4d58ac911944e2e7f8fb44c44c45c65233585af42f47fa3acd428d144c949fecd09b81c756a28b171325e8bda2c2c40d925ebfd8ab7156a28cf9a89b0fab133d6a2071d2dd8ac119a1275a8c564cb6464ad03314284ad95856acc5caf5a615134e8a5ccad3b81b3c26ec590a06c38ec1c2656618b235e92341e0640c40cd422639acd5ab109b58851a45862e4d14faf44d586668d326ab1568a12d41426d26ab358ab606688b92b44ac9159b457b292562332b163235992b4ec95c66061a68cac57b1d6788793ecf3351d09f0ceb319acf7da649593e6891d8192b0f68b27c698fb3d956c719f0313267a5233caba7a4e4d52989acd5ab11360ceb18e842bec47ac426d6f218785cc845cac53e48463972b15694b49c8ca15352c293cac4996e518cf47c0d222441ad72b713e1eccf0d2b340d228f68af61725))))))))
(br 105
(br 125
(br 106
(br 92
(k 8 14 0x20a9733c21ccf988cf21e4a4accf2360aa91128388941d1e42c47d23052570940417cad4067f114b84dc2505404495364950147c459ebd0cf92a0215b2f1862b59f258888fa5ccf82c0c54931058ce69e95c14162459034f9c94553e56fd1fa56c052e514535030110144a570514a4bd2b40bf54e25c7f21c5e86f2069e6091305097968a7912b0a0672fd1022069a2f54f43c0547170895385ac6b28e9e8096b569bd2e102139a7c5d2b15236916ad37a5e1611748a029726c4bd4e4d9468941d0e25e9b2564bd5a97136c10a7978ad47a2495a1e4ae170749841a029727e97a6c82a228b94697a2414f2987c1d8625ea1256808b11bd5a9711223d2f9592b8392f4455a9309fab6524fe22979052732f95a6d9f0d)
(k 9 14 0x60c3409b9f9130d5aa1c30612548c10c141e12c986cbc848449833b88911092b06570909b5a893a449b60c365e9f06d8693d40451c35824049fb24c1899251833d3f54b1722225f3d4950554887a23314958e49454e5f3d049d133d64c14fd8b9178081133f64a8c60a1e1833d06d98a25932f1298792f49d930786b0c31d1760894b1c52c5d8630429946c38089f095a7e5e9b0c7324c18b8c98599f1313f4399e1270f0f64fe0e60b265213f64a8e2e1594394f0f10220ea943b2433eb21ccc998a7e5ec386a8425ecf4d847c2c4e536cf89838a7cc718ecf0106738b9359da7d9214f3119e8b83ca7c1b51ecf9dc958ea50f617a1d58e9b67c4e2233c89c5e02206435925ea4c5e87328c988aec94f68f63c2c4492e4c54a495311d4bd88a7c819114f84966a95a0691202975e84ee0639a3c38a229b63b3e12ad22e29c2249b43aa50324ac7106539369f888a322ea727c5183d8a73f4f89fc5c9f53c144353e3062f01938305471722263c2e2618f0b08f94d7a222772b52e26b115289b295829f8488ba5c97c1c245014b8299113ba5c8295b88a253ebd27e28e2e12f3997837a442467f393260a13e13f2d9fd6622a92728489f1471788a9586c5))
(br 130
(k 8 14 0xc124a7b28d3a1372563b146088388b448689509560c6460c3486acc2754683b1592232b33442fc1c28e979469d25e85a3d67255e892a168f27c25582a713ec520ed152c9c18efd6884a93610f2f599026389290e85acd1e911a24bd2a639113451e9f5e8c112f59c64c564895c959f0909ea1b2f5643989f4ea1b279c860a0e9518293a759224e4eb0602245011014b9075393f270913260e13f2713e44522274952249164cfd470d6288fc1c8698e9f1830168b0c598938387ea5cb31270742859a7459a2e63906a551819dfa971268f097a1d6622e85bf5114b89342e0e91223015e9274946089fa8c9fc1d52294a798283cfd8f3918301619334bc4bd222cccefd02969e954b92f4db048692f8c9479292f88a3c2f68e31d2125f0d9c8b324c9b95c1d9eb9)
(br 136
(k 9 14 0x10d14ad10b33f98e2953ead1fa2b61ab904f8a744d8ea55688bc4d6621c85a3e1a2a444d0eb312f43a9c486129f62b244b9374f82b93f370ae4fc951e25c43a6c63a6e9f09f31cf65197d8a27c2fa3da227c8f047a4c528e69f5689321e8727da221e870e69f62cdc2ce1e63856cbc1667356c2d1e166c50f2ad136c7089ae93b81a3d3f258481eca3629a28711943452ab6168f8984bc2c41d1e9312547859a3d2223e024961e875caf423c97bf54a17b3d1034397b258486717a8693a7b10b9f8bda3a3e2643458cd44f896ac56663c9492847a7c4d90347af40db2547b1e76a526a479664957a496064dca3a772563c24338913d8bd4b8c717a4ea1a7b4d8b30ea52c2caea4a869a4434ee0ea92cfd66819ed1f135685e98ead15223d7a18e9b10a3988f54a4d5b2512e4788559898a14a563a2efd08f08f4bcea9b24d5b0d5cb3c3265e8391731c97c35fa25aa924a4296b0d21a214a563bf44294626d9e1472521e854392ebd5c93f4049f08543d62234855cbf42949b8e215cbf454faf5a228ca516a5185ccfd52871035290d83a9c4fd1f4191f48a029703baf52e13abd28d1252a7d8ac3)
(k 9 14 0xa592a84b92f45e858accc72f64aad10910ac32a29c8e22b249c3d3942ae60e0b540926b96092518e5e89558a6c58883a54de2552f4b91e2f526b956c345890f52a122ccc710f59a945e8c92956626c92a958f0956856c644d89b6392f54d670f0958786f24d5b0d5cbf4172bd9285ca5cc905ea4d72cf1865891330d7a09f4aa4453b0d92c115a8093e12a62859b167260a459205f3ace50127c9c89560b2586a38686297ca710143821d67356499f1309c99d2f5284bd6687126cf06728b299594556a02975eae45c85ca95254d4ce314d116252a1eb927a8ca9e5e172a521a409729751b0dfb17056a6abd26e5cb165e2ccc506f0e69f6395d4d431d6252a6a9f2cd9ead21e2b59e182b32b4c74f9353051ebd92856ae428c67ab626214a318e4b99ead5cac44b93e2053547a2649449c1c4799ead5caf410ab19c82e4c53ace45e9a29f5185ea449f60b0c18b3941c4ab052228cc161b261a0b3678d12b58eb108f48af4c90c7569920929cd5ac73456249494a4aad122c511ed15ec246098e10f67cc5662f4cf094a3d8258b1c9288f31e2623ccf94d8413547b1c39acd9f3156817e82bd62a945995a12947b1d1752849a9a950bea52b325588cf21e8725656a5c4094a49a3d7ab921a6393e13ebd6292925228c5340c5cc721ebd5c93526b3168b0dfb0b))))
(br 104
(br 130
(k 8 16 0x4bd0d4049d8bd5c8a32e4c761c948690d87a02a717a294b92456e49d3e42c247474bd4a26c915e852c2d1e28ea563c2421d7a21ea52f56eb992a1a80acc2cc9b1ed7a28c9b618599ed6e07359873478868fb5b7f9ec29a1252cec1cc8f31e1231d86267113f5fe9b4f89b0a52e56e7ecee1e136ff05353eff2e676b70d6a589f31d36c380c7c5e96e2de162f446a5e80a9eb728f0b5c90121a29441aa58e7b21e8b42d870713612e49bf5722cc06d2ca8e8f1732f49a6d7a11f2512693c1c85a2e23d26c15281275ea3d82a517a5998e204c76085ebe4a52cc5eb051f094f88397b4516646c3431cfa166bd39c2492a7a3ea5a20ca6a9c418be732328fa28859528f9480da96cee4a8f2cd8ea50b35897a20e20c6ba6aa483a9d1a20e47c83a6a343eac44192d5351f0b0a91f51f2f52ae56f2b)
(br 124
(k 8 13 0x14b071668093e4d92923c41d0b47a5623cb34fa754b2510b4ad0930e0e27c4fa6c16f093f90b4253eb312b858a396e167394ad4b0b93824e6f0b26c4996e49d3f2b84a3e4abd0a59589d30c61c462629452b041fcff88c4e7a13e42536bd10b4f89f42cce304a331e2ea514e27d3ac392b1411f470bd9ba7e1248d0f10f91b0e0e18a599622156e13eb326c5ba3d7b099586393a87a9c21498a5d3a1422850e3ece50f639394d41f50633cc5feb1043ce50f2453a7faf495887a158e0d641a15feb789bf44e9824ed2b05197a6cff6292530460bfc21f374ae5e9b5a828cfa7f9369d10f1f6267fa1451ad5624ac959fe89a1443e26b55b88ba84539135193943e0e9d3158616e84893a7dfe8f16e8490f61c1c4f9255ba12b30b74b90151c4c4993e61a5e7fa6d7b0d)
(k 9 15 0xfd2dc172b73585b16e6b898ad2dd6605ca5ca55b9ac173454b9094face56bd04bd668fa157210f450b123572858992544c83a2611e1ad2f1f41e8a22e4ab956811b0186c4d6a44c478852768f27689a2d5b255291f41cb309f9b843acc2b6a597a3c2b6a51cd1e9f92c240d6b78f856d160e1168714b52add66b912611f2f47e1223c87a1c92a031f9d847cdc4963e246739bc253e9b0529ed2e25c9b1674713b518ff014383dab56f135e93f09aa363f0127c4fe2652c4ca6e3efd21e4faf421e875491325d4a23f0143d4e21a9b4fb1587110c3172b3928ad0b956c960e15b2d25a7f8984dc9f59860c651ebd1135b92b44d7b2d094acc508c74a566b1568294913f843a961e4facc2953e304a595887444b725a28a95668f5ec96122e40e72559843b1e2649572b108f95a6e41c8f2cd7207f5cace26bd05f9c85897b254e60ec37e82523ac1d5ab944c2cd0e1464996ead5cac44b51e8385bcb56641cb35c8a32de26bd05196e60c4c62c1e724fb0e1b0b22615a4fa029b8f826e6e85c648fc051e10b4193626e3e294bd136ad8985697a9b30c8fa7e7b116284b8f6b12f425d7b011062f5363d91e9f12e4d88b11e97a6d7aad09f0d29788f4693523e8ca153e10142a7d6a9b5eb042d4f62b4d64a425d5b1189ade1a017d2691c65362469b58cdc2c4f612ebd1322f55ab7358569234faf5371f17a1234c516c726a9b067458f6975884697a162a1b2ce4ad5bc4dfaff)))
(br 98
(br 106
(br 131
(k 7 10 0x54cc922c9b0a52e452c252e265052566b538819fc5e9527c95f2a642819bd372315a529134751e4747ca94b94bc2c5c89b1f31342d521038e86f80a2c869f29fc2c3e6464049fc76069b4b890b24869f29fa6d4ec3)
(k 9 14 0x30d3b1338ebfc61cbc3fd463fd0b2ac7f93e55c245ca2d1e4bc4fbfd3609f97a6d873713e08b97d6d0e618b930d564bd3613e61c75271831713e649313069e5691d4dcbe961724daac878f926e6e43cc9a7a1c2467a5692f4da7e76a711e0de910deb94b90f10f489bd4e4d8b926c2166f5ca3d564bc47882b054e910a71d46d1be5e9b4fcac5685caacff4793b48c4583e5173b8b9861827cdac8f55d3d4e23a476067fd3c8889f8e84fc75ff370a39bc8d360a78b9bc10aa75c93647aac4b9233988ea4ea74891d1833b2af234da7e57010b9a44b92954e14ca520d3e2e4a50a541a7c7e91d3f54aa79584894a9f036a444d62284a96767fa3c4fa8cb62228294a20e133b2132313e518a9478a5276ad41bfc56ceec33d91148cb911d4249fc444abf50191b0c4292a55d865c89552a9c8ea768894a8f5593529511081295051094793f4154120c453f3b0fd60a624450952cbc4760a153258883f58f3118e2827b1bd7a2153f1d808c713f2b0f70384c8ca588ea02bd91837cbd3e1ed2f81b0c618fd9ea2242511568772a4bd2469f09d534f6c72a284c0e3a17a9f26691b1e02ff4dc7c45d035283daf44e5868b518819725eb0c27a06ff4d8bd3e45e8f981a6d560f68887b1433943c9eb25f2a917a27e6497d5245a8cab1019f89da7f39405f2405fe9b4383794aad1fe9b21642d4f4390b53cde42c6b26dfea307f4daad8e1373f1394db1c0899ca1d8f0b0c613d034dbfc5290d426162a42b54a8b888a5325f2ab47854cfc55c7f23e0223d9287be431e221375f7caac2a63a10aab26df2c325651c8c4feba2b52bab8a0a9455b04abbe69e22c4590aabafc5d4f13))
(br 97
(k 8 13 0x14e2268727ca74e8f91369f1f2a755c948086f869fe9190143486be54e23a82d6c17b233ba6e3e1531d1178684e95686cfdf33989a8c2f50d1f29928d365acab52c28d2f86d6d4e0ee7b09fc8ca63d94627d4eab27e3b8ab2f4994fa6e3e0a96497c4d8be97146a71174bc7c8b8832467e7f0bd4d87b0f63397a9b4bbfe27112027ca1a1f30d5388b87b0a627c954057b233baac4bc5cc8d7a9b8f8c914f231569714ea504ba06230d10e202a32f89727f113fd36bd01ecff4193697529563244ca6c33aad4ef989bf421e9faa487af50d8884dae50d828274de6b20287a2c80a1e9b7c822d230d10d549233f858a94344fd0d5494c5c842c75012fa2c979f24be1a14e7f0b23a47642869237c91d81a6d2e4848e89d64be50d242868774fdf281a6d4f07)
(br 100
(k 8 15 0x46413b8b8b385a45470d11e86c4c23d66538849667b8f8a72ccad86cbc4d53e8685ad6ca74050d5992717a55c745abfc132a92f4ab7fc044888f156b57fc366e27c4796c478ff1069d0bd436962d42996aa0aa6768f4f909599ec4785e9528f29d4aab8f8a32acff15615a6b1ecab7fa5c43956a70a908b528fabd0f6b38585e9527ca95564f50d2f4f97fa3e2711059c5cab0ab598915ea2f194063a047a953f2b08f80af44666e80a2e27c39aae56b33e47cc36122130d08f55c7dfe246b30a528d7a14aab7c94159a3c23df2244ff1465f1228f5e90b2ad669705992e812ae2e21c52aadf2a789bf4425234391d2950944ca321a47accf617a829f49921a6f14a898bd8ea3e1707)
(br 94
(k 9 14 0x2ac0e6fd84a7c22d3e559f2405fe3fc48c250d8588494a9f3e44254b0b95a3c519237ea22425fe28cf944487a3a84bfe1a222f915a28e6e7ec8cff80a6c5c88f92847c96121732f0875cc5dfa45d2524b1d10392a2eb98891d05693711978b94761725173174261a2229f23c45cfe4792b2469b4fc750980acc27d6615b4eca54f8a5426228f038a02994963a44612b33d851ae4475faff11184acc92a227fa3d5626491c9497a76fd10199a4a849254255648d3b4253f1113388888a7d1d7ebfd371f15621b3b2ad4685871505017c8f992855ce44bc7428d8e55d042f896a454147c2c8c91da8bfc31c8fa0be5fa22c9b12222ea3809fe872828b87b8f8532a2a37fa5c5993d51865225561fea321a425567b4d8ab569fc9f8ad5587d15b8ca44528faad858997fa3e231311122309459114d95b2cc31e230909b88c74f626c9712542536c712e519366f09d7ca1e4622c4894a5ca5c5c8a513f51ae6722228ccfc496230d48a1c1d50241445c652223aa5a0892c9d13075a0a4b1d88a3e1707)
(k 9 13 0x236227f84dd1f2526f118ea6c52c4794f3b25f2b848b57f92b2221bc516088f3066e1528f306572f4dc347e9821827ea1e6e28c4d94ec14e8609254c485ce5fa67136a3638c70b324a37b1e7295c2d1e1d482c74870ea49492899539be3a87c8c4798e4c5fa82c2e0e2128f18e91a069b0833d8c707b63c742ba9a985829f4dc7c1373d12e4d98e4cc74ad88835843a6536c77ec4dfea505cce4c1a793e20429d02c18e888982b986892a6c59982b98082cd7252a3c33bf4405365286710286a3d72c195923444c112afd13b47895a3a6723d4ea51825184a9533b47ae43f4c18e85493e8f9da6e3e10f4ad17609fb090f627d1e9b11107f1bc8f92a231d4dc0423e1a7e93d3f4ce446023f61e4ac3f96619d4f1d065339830f13d33a5687a3a8f5292307f23e3b2510119cfe47c4495a3a2548131d2387bf537137c93711d4da2f0d132414f92344753e63a653701082a1a8f4f87708d2653e8f808269dc8f10345cee47d363b1f23b13152818b58695b25a8eaa50d3e60216b0d0f94cc05362e42d61b4b23a4fa029b15226c80972b586a3e3e11e26d8f1d18e4788f31d370109b63ab6271101dcd2445369f4763e23a0ce9ba0b1c47a3af989bf5feab)))))
(br 128
(br 89
(k 8 13 0x4748eae48791e43482c7448d114dad53ef910d3f62e22ead08591839a162efd84888a0eb512389bf50ec92224949b8ea124448891f4dd4713648a7c8f92c755642424b1d424feab1131fb0940909559728709d2ae3a84a7e460c13f527426569f13e4747ec24b933aae2ebd22248d1d11342c45fa1fb170ab42c7489c455a1418ea147ca2e849195063b255e84fcac2f6571d1272f424a5d1d53b1d95ae60ab704dcfb1d64841e4f054a8489373513584b249391789c444da2e26efd28b0784820e7ba5a5655a449188f95a6e4b1d5692521a26f2547c75132e44750a9291926efd9ac257a41c1ed1f11105838869ee22870ab41e3a1568f88ae56acf)
(br 92
(k 9 14 0x16e2d58631c3b98e54854a4c86a6c8f92ab492a0eb567c7423b0d5a8c724aa918efd046a147589c356e3f4b56188bab45588f54ad59f1114625d1e6091f41c26d2a09b9ca758ec161825656c12568f41d9e2832b31c83a2c29b1f41c23c8e9ae9a83cad5241d168d5bc14838889fa83c750a3f5074a89f987110ab8fc5c28e3e4d88b26e0e10a9b678cf47c764a23ea32dc9292e67a3c459370782af46789b29b231370512336a0e12339a6ca16791d415074ba2e4247ca74ac2de566b23eab029d6f0f33e562246d89a2e2e2ac8b04ba2dfe9b1fe136ff47d2c2ac8b47816e53a7a2d4e22d373b0b730e2222c43a6dfe4f5318b84e4eeab26d9f1316e678535394ed1eab2dc4db3e0a29c97116b78bcae1a1264790745adc8391e9712ea306d2262611a44adc778f88906f8ea5d1eab067c351619e8b0db2524b0d47e7e20acf95a6d7a116b710767a848b8d623d1697095b3d1f3b91316b95a271d47aac47e4647a6e06d5)
(k 9 14 0xb523ac10ab60830536ab5abe444e1a5a893cac42c4c8ead5f210d95a7449d3b1d82adc8892a0fa46c4460a0f1d5aa0a7eb247c94b8892a10d60a0e9509b91a969d8291118f2345dfac311d44d224d8876489589b919bc93030a97138ba1c11f137c88ea269126d8eab014e4e915582850593a4656415369f6084acdf1727c0857ccecb59471789a1c439265593e9b5a91320444845d0593a46569f08589a2d6e44c89dac4fa2631c9f91a6c8b8c1b5d2d86d51522a4c78992523e9b44c4251d8686b122ab8f8c711aab89c5d7a137352128baf44d8b589c448393b4792b18f072568f11e63c4cfa13747af43d956c74889f1253e91e44e1abd09989892d1e5649646c74dc759e19f1148c2de1a63c5c8b883ad63a1832b48c3049f9594e47a0f1d39c259245ccf10345adc4b895ade0e4ec3ccad9e22c9f44e462771f4ad138b88b23e47af495a46c709795a0ec939c248687b33c3d916b714e48c6b89aad8e47d0706f33e3a8f19e2dd1b135ea448398e28e9dda57a2f49f8884fc0c8f91f558792853ec70de3e9132363ebd91891c251307d91b1d9e9b6a81567727d821a49f31ccf2dc4dad6222aca6c7c12f4588c4d930d13e27c4db1cb7a685aaa45a864c4d170d31e231d13e8e91d8988f9a4534d28f559094751f23a9ac4cd619e60c3444e1a8f9092648b47cd536bd13e52d8e898952f4c73585b92363c4d1626690a269189f8faf48f8cf89a46c74db55fead)))
(br 92
(br 134
(br 106
(k 9 15 0x4452f3fc51837a3d571f25e9da2ea71fe5593b11eab8f83bb062622c77538b708b55a3c0eeab23e26cf3a8ff0b74b9134b1fe89a2c53a3e33cb722e9f3b29e61851a24cf89c2d0739097358b74191e28c9729c8f13f47aac5b99e8b29855a5d130855489733d168306b9996a559168f10245a9e7a06fb5c5c25ccf85cdc55c7c558ab6099f133bc7414c5b9268ba254e0da4996ea744d160ee29a9c8f0ee1de3b1355c3c55848a6288aad1e23c4191e42c6d45c4d6e0d645adc888daab538ab08f55a9c2dcd62dd1155c7d2e23c255564451f1367ab49da5e1273b4bcff226cf56860a0a88b0ccf1173b0a36192144d16ff14f45cbe7230447aac2046f1d65ec318289a061bc934789f8dec34bbfc4fc9ba2e6689b3e3a9b25e127298793f1055bd2e3a40cc32b51d4d833e6e116b72d44bb0e7f1d16e49916ad85c1c3788125e6f4b8a79be1629c6f2a29894f4151d42cde8f5590721642d828f1824b8b4c75072430553cbd26129416d67723c418b59dc96970754592f4085ae9f0537a6c5acee06154da4b547a0e2e2aca843c88f5ada63a20e4dc860a23c9b97a4d9e17c549424b9ac22d5a33d2e5086f45d52830ad262a9378fa8484c4a2ad45a3c978979b4a18784bca28b06d94a2ea9b48c182a9d6f2b)
(k 9 15 0x48bf4ad0ad5ab044ac8549616b718283860a56723050787b0c2d45aa36562d45aa361e45cc1254b556b3c3a840a3d6a30525142838a1599d43aab56e305070b7839d4b5618509828d4945b9d43051a929213aab46087547a0eb567c740cfac9670b28c1170b83896a2d66b73a84656eb303bc2d0687a56fd19e09330e334d4a4cf85c1d0a41d2a16e5f0ee4aa5c25cc73796f071165588b2552e12e954dbfc2552e2555625536cf56ac45696e7f8ad2dc3aa4a8f85848bf48bab40eead5891722f1948a152e3f43eadd250854894623a915bc5d663f42a65659adc4b9264792524b1d266ff4bd36ad6792b4749089314e662434f458b14864a2451d61c2e0ebd16245c83c957a20e41e32854958623445d0630cab1867726d0746a146791633e2e759c883a32b70c618e32c3232cf19e1dc9b41d1961a4abd8e83aadcab33c24d175e88b5591731c83a2d6e45d9f451561e489cb56e2272d67c955a474c31564991e56b3d6b1112547459ce54630cb34e62247c4bd1da589cd3e16b30b348859a7453a36420fa45a9eb358cad6e1271d22e8d04da044e96a9395b3c1756646adc4bd362de3ec36085c63ab721f331261bd8667a6c26d9e2d6a5ab24b5bcac28cde2152611e2fa4d7a49ca2ccc2cc8b9cd3d6e08b5ba745991d45aa59e13994d3c22e3a3b91d244a62dd073f61c2e0f05))
(k 9 15 0x19ead9497b2525648ccf5e90333d5a43ccf2f52b19e2dccf56c5e5a4ad0309b67af64ad50a52d55a0fe6791ebd0bd5593f47c8f5b89b23d9ead929252f441cf44fcbd40d1711e8b9ece47f8819fc81a3d562a47fa7e47a2d6e2ac9b23d9ead6a8ff33c5b99e29c8f528a347c5055d8ca4a8f5e8ff30cab0a727adccf0637f96e2d59e55a3d521718cadc575165d55d92af4b559cfc3f9fe67c846193f5b8b74782d557317f88f67c0e3b11040ce62e42cff45d6214acf18626c92a3d9ec71026096667a4a1671952c5e3a47419e8514b98a76a5aeb1c6199e2cc59916832b54b178889e91da48891160fe8b4194ea533e73176a84964688a6c4dc7c214d521725488ff45d1124b0b569194963a6b12b858b74963a15d2b4762eb3109496164963a15a8b88a3d7afd11f8494e5b893678cf2dd1f0b59cd4e4b99eb3828bd40c23d7a16647a963a2971d7eb3c23d7a25e4248d2511f1d819fad5087b0cad92875226a530ccf8e93f47456a3a87c948f14b9783aa3b4b5b99eb35e9134744b91ebd1524bc845688f8ec0dab11242123a4a43452434f9c94f8793f5048f48467ace3a24c878e6b70becf95c15162cc4988711e9382af48e97a90a56426061532b21303979210bd2a63f2b91b546aa0a4151f5e9059082f6471d23f056391d81b0c425aa2f4d58e88f296b382905304ad3564223a6ac2656cf4d89f99f1d152d511656a8a6a8c38e8ad92af430d8e2c4a55988f2cd7afd121a3a5628248af44fe728eb1c67cac27ec3354b73aa3a41c84fa11d95aa467b1c48af51e3f4429f4bd0e649c733e9279289d2729fa428b13947692909f69eb729ecf59c161707))
(br 89
(k 9 15 0x91b1d4af91234d94b8990347af491b24969fa8294b414fd648a58a5c962264c2484a4b235ea1c475fa15a2b51952c742b44eaf6972588884a4a28a7d89a142464abd1137e889bf47d2867a22c8ed2d2b92a95f20a75242587d63c963b4b24b2b82adc82812288a3d7b2517a4c90e324fafd8985ab243e88f92af456a4a264bd414fab78e88e94f7ecc44751f1914f3f830be51f2552c2c0989f4a58e91d89bf43ec169e21ca55a9132269b05ba471da489b17a9113a0f625a74b53e9431d7cd2c2b2f99ca3b0b1224b53682cae4a095c963aa52227c92b5294b96850a963ab52322526523e4abd0738e847a234b3d825c765652d2b293234dab612cf13e6785ea1623c5f82adc5588f27e164ad1141456a564f9052f51f0b5bc945596ea7082ade169593f1793860aac414fa52c53e970553852d2795c162e29685c1c49e974f129a5cae4ab71174956ead16e2ac9f42c3eade4a28c55ab41cce242cbeb78baf42228f5e87cad53e5592567a6e3a182f919256c4421d7a10e55b04ad28d93170871fd620a38ba4440a227d5e9930b09d538bd14f8595645a462e2f43a97b0b1626487f7c892d2d5f8ec5ca5845ab6bf113eadc8791d445368b96a1930b22e7e92b92be414f50ade4b1d09d15a8f26e7e9bc44facf898439514fa551317a11d4dcbc60cad3e11348af56ef916e1ec8797827d5a0734aa7d825bcac569352d4956096f4b8bb2426d7a28d6a11f1d25e7326a9b56b3e130d)
(k 8 12 0x14544c435364785165e9b63c9447832a6c4da3e4a932b631cd613a6391f1345adc434bd31c73848bd31d4ac909b12e53898a92c70debd4dc264620654a6c84b2442536bd49845c74898d62949fc4d171118e25e91d3486ca5165ec256ed517a18e22e1ab721a63b546a85f0be5bc9e1a44445add1ebd48892b1c47af54b0b0fd489031253591ebd146494d6c75281ab2b4991f0311111ea5244d6bd0f6c784835612908d595af4476570d12b8e94a4264688b1d36cf)))))))
(br 97
(br 125
(br 130
(br 100
(k 9 13 0x9f31c464c14491963a121531943460c064e9d24e31e0246c5491241d232786b546a9824f49e9b46aa8a892325167ac141ea22023891760cf44fd4660c64be9515263a0226493b546aa250786b348da0e4d527236838931fca988982959e89523641d8e7d22283b345289f428cd1f43354e6548bf63224e991454ab060226429ec74c87f60854a1c9f31e0e95097a460ecd86acc6689d5189e99b2327aa504fa167a66ace3608dc5d2b3d119a2c3418e4e4658e9d60831e92cd09d54cf4939274e893a5f3966c360e18249cc73d40cc70a727e4f0d21a48d079eaa5aa4e51908fb54ab9fd249fa7a236cda4acc8d956525aa9f27241c94cfe92c77ea848693a1574d1573d152398893f9230d13e9d4c89f2548bcf44fa744be7e5649144c35462743994d4ec84939275664229c5194e6f9cc360e272a4aa452522b37e87b2241232786a9c4452748c1ee7f079eaa5aac5)
(br 128
(k 8 15 0x15348c5166b1f0d129cb3a9cbc55a1a10d2755e4facc57a964e494a5852d3e6b1748ca88d1a2c7e222bca28c668a5ca2897869944b93e538b0c9d669d18a45d4a21b27599ce5e224a513a39acc296426892759c7c3f9529b8d88fa36a548d8e990952a49f345120e65c95b86cbc2b7353461a55973174b92f47d270bdaca9a5365f211456894353d395349d62c5d4a2f46289bb157a9f31c2be2e2f53f2791a8c4942f6b3219b9219794b46e7a23e90cdc68a42234a186cbe8a2e4c7434af9178ca9e9d21a8d0958b8a712a9b90a96722cc9ea8a9511a29d3b2113d59af49eb443f89f3452646d6b1432f37c364ec118a27b279183366e9e83f99e7727e731b0a13bcbc182a73f84b9dcde29d3f278689b3145398b275e891a6d8ed5)
(br 156
(k 9 16 0x304ca0fa48a743284f33d22cd388939ed0741c641c4ea2f883a0c25c4f1fce29166c343896248848b3444a96b219a09332d7d3a529fcaf13a52a7e4f250fe5793e107419f4a5a78713068a4443f632869d43f93e57c9522950fd1662bc55b3d2b194368a20e6ac36b2528ac89b3e892b559aa909366849cbd3a67acc67a3292b1cce22ec72bc6ab3c2be1a63c1c6395e2acc78cd048689d93859a74d5919ed061aa83a4b595053e3f426d9e59a0f1b48c6a91b598712551b818958bcf4b89529a89d31d062aca53f45790e37a752b1910345c4ecd64e4d42ad9ecdacc945193f25daa1bc936083990b63d660f0d48a84598713486f3e8107111bd52599f69e14238aa44e89d38acd9a1b4af132b310d388ce3f4d541aa483a829fac89b906651324dc9527d47411252564259a067b5290d3f4a52cc0de711464ccdd5226566650af27d669d0830f66f9f86f4ba46d548b144bd368c84fd0eb22329730507938c7a784bc5d0329ec73287f25c9f94a4ba0ea90974e89d60acc20e32c7232628a922e976a88d6092183a7e82166fd1fa5492b1916b8da47490fe3793eacc944f8d54b9661fc6f608318e69f2b26f83c3522b919a062aae072346d179e8b3246c740c31d4b171fa9f9291741c92a2e8da0e911aa8d87383a7e1a3f4469074e92345d9a7ed242bf238bcf419b5f8da2e4d65e83c346391b48c294529cebf074f8b331d1757c668a2423567ea90fe57a5eb32468da87170ce97c0c0ca9906f4b912d528c498d537b050748c342253a4be1a50c52c65fa2750d6090d6a863296360e7210e70d83a7e4ea7)
(k 9 17 0x3f1072844f5aac52e47e971525160e585454f5fa2146289959c946883f14d66fd9a9073f52515241cfd59a848ca4ab9344ba254598d554b1492ae622871032a51213786a7ea98384a972d50d54a973074b91b30507146d1182b9639bc19b118687ed247e9835f9283f5aaa911b7eacd8a295a2344a90bab3182751126091117567255c9fc183174a9526381dd47176283bbf4c76891b494972a47e93b2759abc1422a426d428568cd63620e6ad242863683cf6462e4838af29582d12929ea0e40d8227b236aa8652156cd2e446d0a45d3f7ea0eb392b3c12eb931c73ac90d29ab912273938d13142374941e5a4664eb9049a7b1747ca5c6d079691747c67c6e6a18b6150d194f6464664e717e9071099bc445e85f5291b31d2ad11121d60e224d63f49f97b592fae5464454111b9b89ba1c850711b9b8399734193b444864f0d0ab2a250d1646157598f895344a193cf5821078da2f2d21217262cb53dac93d88c7c628acb167a2461b276a868a228dcd488a3683c84305074188da952a29ac1355075cc9cac91b274c72e4a152c944a94a4e9073f49d27ad5628c12cca520ec7688a527a86b0486c1c48d56fd23e5064e52646d5508a0c9d1128b235c89d2ac519aac5246aca22a0ae43f451378fd2e9236a94aa192a4448d8226d19889fa113251fa4d934951234467a19e6a718d833c9c978391b12e25d47113f44ec1c47d25aca224f646d562842c6c9b9fa48d1f4de2225636736891141d4909783c854124288a83255caf6c69f))))
(br 136
(br 98
(k 9 15 0x117192b3048acc8d9ca022cd932f17255827a74264d527aa5061525993d22156952cc6a84f2461aa964cfc548b32a5222ce022cc274d59ea6aa964c7c4d9122a60e46c9b9025c9566726a344fda99cd670f117339222a49d0d54893a4f6489aa2e914044e94654b263e51445cce8d28a46c04254b3a2b265e1079e8671ce5f0987a9c969614648c97e7e19a529733f47c354b98b9199f95122e5f2a69aa2ecd9799e721722f5ab1f1668b92f86b352245ca8a8a2a2a2c5ca2c35352fcbc7e852946d1a2a6b1f8091f11942cd44f63e2166a26d35969534dcab2e6424b5358bd3c3566a54e5a2f4ab9ec261e9721e21e3ecf59244d1b2d32f1933f8689124297295231139e8c9438b0a750d4c88343cc955cfd5212e9929a20d32a56894d24b3f202435932f8191f48c4395633cfd2f032c3d0e21e67559928515648a02649ed6629cab10264acc40a5ca504ea1a975494a1dd4e14f1b55a642ad6626469235062a440acd2211b59d3e1e2ccab64a145492325d4e5594b4d56152b5425c92a96021525152aa564a8e2e7f1225e9a259897a052e43487af4d1838ab2cc97c34d1202bd3d84a87b2957a68c04c91562243ba962f3951abc2729fc8d2f47dfa4e5210be5a91b2f8693f4bc3894e2fc6c8d8a39fc7e7a4dd3f0992f8d19bd2c4dd326aa6e5a2d4485039ba8eab928bd29d253449ea4b0322e8197a6897c9ca962d532232ab2d47eb250ab313a6a9462ad0a4897a8908d51848947176aa942c7378196b07089166824897a07746db43e8eebd248529075cdb4a6932204b9354a38bd043b8d53e93d46491b44e6bd2fa5e8a26e83cb44e9726aa1c598b341c894ea642ce6e8fa464967eab10a448952244b52a774b92d4d4558e73d46af6129f)
(br 104
(k 8 12 0x4d43f99e8508d9ac0423485b6a7c1728d4668a2342fa5e6a14b2d0afa592f358084ba944252f3587af420cca404608652fae51a5e8790f62aa0c599943d92e8d2f66a2a4b90992f4be9f12345cbe45cfe4f91748d9e830bd4d89a97a71599065cc3d0a25caf15f6718e5c8afa297c59d9e172532f52e47d312fa7c4b8af608b12ceb96793f2f8cf3da0c9689b20e9e46cc72e6630f4abf41946397d4a42c31d3212aa943cfc2965a7f10eaf418b31061374ba15673513641a944c8971fd4a57a561e2545ea9602cd)
(br 92
(k 8 12 0x2a4a304aa7d46bd22e548952baa5acca9878a940e023053e21e851074fa8d7b2511a9288314d45d3e8d28d2a27e832350a50d074049f5ac342ccca8689f0be27d82c74697a0cf41d1c868ca8cce50f42845e32a710abd18e808674189ca6267879954a25c63a2e599fc5f0f21e48d298971ac5f2ccca14d074f11a4fd0d2f50a51a6c2f8baa5c87879221e48fa8d3e19f4341c652afd0419966217c8326d075865a20c6d928a1d74a913e46d145854f54cb41069728e9efd8b96d13f25818cf43d011362a49783a7d7a2634f4fd0729c978be9713620c91a79fc25a9b41b3c33d0728f314da7e1ad5)
(k 9 17 0x4e98e55c9444a4b0f40420ec915345e1e45d933d4a863c3e4a26aa921e1ed92952f443d0a3db1e3231d2f80b342ad3e8789f31e624fc3052a528832be8b178c897cd414b35a1a5f1780bf43358e31dfa26c8788d4fa266a10658e0ea92f43291a2353e87889082956488941c5e7a45c28a7c2f48baa4cb0f9289a89ad4d56c726abd2862966a4bdfb1780b5483a2e0669aa65235191f94683cfc46abc1959b2f488304a9cc4ca2651b2f808d504d62e8342c644c83b93731368d5448c783a353e5148c87b2266a9d06d1ee6acd0ca669124fe3283a544be6233436a6b319f93544a0ed564c342653e42485cc51987a0226acf27cac83faa6c6a5c3c5160701928712264aa6c274ab4f90b0ca55a6e1f2524a0e3074fa1f1926b015e854d0e9527f2514a4aa4a27f25a88792d48da6292a566a063a4467a764a5a9c47d28a929945398e2f59e958c9ec4d8fe649359889118f0f92897d1c20eba9a92b39324a9a3663c3e3285668a91539fc1c5e883c952a12f2f117429fd9a9108552d354653a214715e8bd5aa7c9a92d4a92f2f47b5ac04548fe2a47f2f849932af1fc3faa56a0f69566b261a0a794a945e90a4fc29c83339954b19192324ca27d0b0d097c5c66a1f5352c044346795f1922f634893d25f194f95346c9fa9f3127ea7aa7198791b4bc9b28b1980a55fab3))))
(br 126
(br 139
(k 9 16 0x6521f3d12a5e94a60a822950f3c88112323122a521ec132c94468d5648c93290f4b86504f692916ab25830d1aa3552e60897b553510255c954a13b3525460b544a902a59e89ea872327a06b4098f594c93d18f43514cea51922f6b2c132c043268a5152e17b4516240a55825149f2142c98e5e83ed35634099d4b190bd96a529a93526a653261a1fc4893f6192a022c265404ce0ca86c3cc921a4ea8b01978329930d0913b94132a1f2524a324a59ec0636b32462acc72c41f56666a064a1238ca368a12a930b3a2a0446446cf68b239488c8be6088559d159233466945334bf2319a9713a4289c99285a28c9488813259ab39a8a727a9f040d3d529712a6393ec16a8a725c418d62043f39abc9a9026393d6aa7c27d0140cbc538be494a0c04ef1b0815389fa9d8e4653e6752a8448891304a34a86528b19469192b32558887ca5450b33c8cb255e929092c06b207fb099e52650a34f85ed34ce41c654a4a52d14a40a5a949945189ca5d0225c8352d3daab90fe4f89ea052e2045b25d6621a40a5c21e80a052eb3a68acacc8c89fa0a032325a87a02975e816c5c94c5cd3c80d1502970a725c2fa8e7280c8daa20cab29c9ea3229d024f5532310d46d22b36486aa4425daaa14043f9aa1dd461f44b93e81035a049faa4fe4fd844b964cf411020b6812f54d4b93e245471952b14b68c548945040a5d66c5236822556218aa2c6448e8b414b57a4042f68a2f61a97132235525889f0ee975eb3c41a8a1cd2226427e36a2d04408a18da450a2459a244a4c3d015eace6ad1)
(k 9 15 0x28487aa480af426d724e44fcc54212e60cf50753c349c9350ca852f49513f98a961e1665ea444a8c7529255ec3d7213d87a5448a1e20e91305930d029e7f0f9889141ca3cbc4b94f0f20e60b261a46d0f41d8ea10418a731878910a9a7c3e1a09b4b99e915eae5ab2920250846d92a140464862b26333f5484066a912324066ac95985053ec54945cc64629662cc9b9ac057a20e8ca7d391455094ec91314e5aa29ca126e6b01638b111b48cd44668a4066abd68c8c649312633f94820d2f3f12f496a89aaad3e1aa41c97a39924f097a3906489927726264a7e1a21c9f10e650c99f9dc9186752a6c9fc1d8e4a49c8919489120e62d51274a69e8393f53d07094a5e9e83b55230d14987af44957a9f1364fb1d721ab2d097a4af4123274ba7264c358a20f2727e21aa4cbc94d3ce64fd4f4be973912552696a7c3c4bd2986b256624698b1c9893163a1a992c443e5abd24631c32c356631d0d67cd5a30b))
(br 134
(k 9 15 0xa189ca3626c128f0725e284d113f4ded697a6d8254c39d1e0f0f29a3457a16ab329c2f9125987767a8450b466a21c9f31439a841b4cf50880942a744d0c9a94d628a1345318787f16c2d66a6326a2368ad1808a2a6a5153544a9c16d6ab3315932f26a4c47f648891354faccc61c43a93e5f405a31b4c8b52026529cc9101244a79a8a764a249ca5d46244a728646a1e48ca493a52bd14e5a89f232a74ab2583171355356b4f9396786294294935315a339166c9978652f4314cb3927c4ba444498ac951925234b524a4a96a48ab2b11274fa8ebd0959cca418f214c89594b260e344b109548ca449d3ebd16625f174a52ac960c2c519014b891325521228728c971014c4a21beb21ce0e9f27280a6d72224878e707027aa4b5989829f0634ca5c2a471ac8b64bb3d421373114d9f8a14fc9c84857d5931a250798c3c4f8eeb58aca9a8924ec125cc70118214266c9d1283b254e4fc4084f50aa24fe62750ee63ce43b98e898b9156a19fa44c9858a307f51c4c1474f5c8975089f4051353a04448914b827cc6970634bb3d4213f3f11a4fcca6d0b0a467e97122469428953cd443906449826284e53d93b045493f3293f0fea33bcc450e623366a28c7319a7f93a254ec98b89792e60a0e9125e83c3c488651de6249c91255821cca983b244c5525e82592637a5d2212e914d88726ca712287a5e0eb90f68392e28f3f1bc6392ecf06f54c1d0609e9310740c5353d2f4b87731d826f488c719e4b8f618f5983aa61e27ea90a99f9ec39827a1ca754c1c2358ec164a8652d5)
(k 8 12 0xbd17b2520e2f64a64c8c5e89526ac54c98226a9f04fa7532b331c3053e3061ebd92c2c639234d5494a832cd50f9292349426d2287941137234faf57224a9ac0c4fa1e10f37cbca293f230894f92f3548af58ad50c549532608d113ac526a5349d6297b2517a25c4ea4aa562a8c5eb062e4f55329a9ea4b0327a1fcaea6d8e13662c953d81c8c879398fa0649d7a29c4fa646393eab33c25d1362af64735112928cf24e9f9e8552748d9a88d0ff2505ea251b4d5c849d4398b2498cd457e6b1327aa184bebf3d9396350d4b9aa954e26a1de9aa50bd2966a9762c5dab01)))))
(br 104
(br 130
(k 9 15 0x10d5ca6c2be36b30f62be364bcb71ec3fc6d66296af28cd6234b711a3796eb94dc7c3d8af1be360a32e4de7731e170718e14b4d335fe3fe221ff237ea364443054e4da17432862366f1b869330ff2e5fa21a7f97343608a7091ae51a6b5bd2c7e98218e8d18e855ba6c444ff4a97a2549ea95423051a1f26094c5b98254a6cdf1b8f8516468b0b94364f0b24e21a66a848d9ba465053737c6e0e16e839fe5cc8c4be3f4b1235c848c8d8e9b21a1ccc74360f0b0ada154a2848d124b9609f21419390a6692c5f246504de538395f09966a1b371225ec7d36334918e65caf49294a24a9bd059aa159c6ec69f1431ec48e871b5383f4bda1ae433542c74d84dae49b98e5cc2caca6e0feb7a7c6d661ec92a0c53d6e9b14f4d9671b86859adc59d0c639667b037add7224b2363a6c0c742be6b21f2c74d94f09127d7a669435959c6e3e069aca2c2ce9e50c5388d4f94c66942b3acc6e0f0f0f62bccd07fb053e5ba34d64185eb04869fe639ed4e19ac7838970a523582b91825299ac70975b921608c1574a91729788bfd3616e4d94b93ae42a49b66b1ca6a7a26d6e1ec6b26a9b60bfe4614f4347c4a8b34cb1448b342449519a939527d838cd4354e2a4cd4d9bc28cb705339a7e0e41c7f96e8794d66d0d4e4da363701)
(br 135
(k 8 14 0x1671141c2863db04a1a3f1146d4e0cf7f9114bd0d1f4d96735494849f222c9b9fe9b09ac6d4e275368d1fe5b9163fd3685a0e22c50b71667b889114d9118d888a6d0b13e599371b9684cc6c3d8a51ed364189720d668fc466a14e5993618e7b2469b26e59c2d071192b3417ac11f27b538c12dd074185eb04b74d92513560bfc9a8c55bbe62626ab30cf9a93162be6370d23648c285f27fc4cbe3e5131414d5fe7cd2d0b4180c5a1a6662ff0ffa1c8c638997f9ec8884acd5f23149aa848d4c846a7d7a1f3438bc6d4e09ac4d1f1733d4c52591d2c53d599295919b1f44e6a4d5431b26aac8c72e6ce2e69f0b5993144c31d326797b0b13146e32315358fc4448d358f8792858e4d49ac7e364b450cd61af913148c4c4ea31533410ea4c99e5e9433589bfd36fd)
(k 9 15 0x47c20e230710718a9b88c0454c3dd2c6299c59aa62f59f0188c4c96851c95f20a392be45ba0e8327c7f8c1315f209f4cd1c33eb29498b3985cde1a1662c49983c2c41d2af97ea846299a92883b349ea6a2764ac57c84bb3462883b341174583b151a9f15e4f9454f4af4958a838883066a8d20e22e59a5aa6a956e92b3451a5a46b16020f9a59369114e1728d254d62e4a14da7c4e531458d64c6164e52d2b60eb5b5793f457cc1c274b99e89ba282d9175b13a5ca3e67840932831d5ff4b19e0eb6520c9aa65fe8d28a1d5174e875638858b67526a85a65fea19cc4c0d68dc5d354c96213b1326c46d3e8bd8c9898e45e8b397cc941594c97a9d62a6a25447d3b3546c05fb2324a166b721707868ff41c7fa6dfa0a783b349bb1466842cdd5b62a5c25e227f8b123453966bd17a9b91bf45ea6a117a2c8c89936ff7e9d67212ebd1829497b0d1fe136975ebf5220a33066a8d19aa51fa679828392ebd053c5c60af66610aa76290d8388b4bc453e15e16ea527cafa289f9b87b4e9ff111fe1ecb744d0b25221d3a63cfc3d94aaf0629450ba68c75ba7c94a16ff88b349483da749f93e850f6c588907304b785c342c62e246b17f84db053f33c5784dd0d3e67c8c21e7e579fe67c4e22fd41862a347f8b766a9447d1a20c9733d1f4a83da544194d3da959a2bcff29a3f5029704bd156e51a358b112ca3066a628fd14a628819ac44ff4baf60319)))
(br 98
(br 131
(k 9 16 0x192325f228e0b370afb25f31309e5195e4f84f2bc52a7e422bc2854a9f7cc8c2071d192f9414de1212f50dadc44f91aa2461b051f31340d2e1d4409014e8af6ac8421d5ef9919ec166974844baf5038e90f09f9ba1eb52e287901ada061331d4b45f89a5e224f5254351d24a8ead489c3df227248602879be0a445011524b8b9354f2476272126e1ab0f9e850a7e8af913e2e4d53b82fa7c82c049795e14a9f3585914a9f2fc764216a50a7df35b91a2c2d486a5d0f8890f0b75c9ab2127287c360a4dd0543df22431d3e62617a829016a9bd0f1aa9f1466aa3e878d54fbe64624af94451913e4949d2e63a475016ac8e069b12d90a067e827e6f2140c1929f9b87322c9b87c363a4e50f2b25b8a1245930d12a4590f474c9398c9548a523a52a842f92a53b267321829010af23a9f9b89f91a842f95e4fad45194e4395e20a86a3b374fb24a08a19c91d536630f7cc6c4153e3785ea62b0cb45865b1123b0529a5ea0b194b84765a972d4c90aca7cc94753a27e37c74378b0a5c6faca7d726ac16424953909d508df051fa508a6c956a46c0e26fb0a760a9f13982b25f24749c89f9dc911329faca8425d2225cbd4fcb425d3e29b3f8e842a5d7b1908ea72975b89fc749112e9fac88e9234d23b3f27f3937c141dd5e4f8af27cde2636d12a914bb261b0b)
(br 137
(br 136
(k 8 14 0x2bc54a1c5b9fe57c5c22e2e5e8408af45c5c3f94e1ed5ebd91a3426dfa0f6bd8e89115259916992f5179e8bd0be4ddbc43a1a8b97ab9152265665ec744dc065a4dc811534e8675c8bf3f0f6af2068b97aff8ca5c16f4b8b84ecf42f8ff0d12eff4c8f90be8f9fe971027f9fe3a4349ac5c22c8ebe69e47c7f3fd369980ad43f8549ed5e1f2a71fc3e4f6af25a3f5358c9414b4fe679c89b47cff23e25c4099dfea716616536a387c9647c99ca94b5fe7f052aa48b3e506af8e8973fc3e69e4d9fcaf80aac5992e5b82dd3a6b2ad4e0972dd128ca7a9d10ed54345388b4b88b8b89d2548daa425c4754a2cb343d3cbe21a9721d1b12e5b8f927aa92cd0e7b0952a4b34392eab8f88304c9ed52a7216264f655a5dfe2250d0d62fc5c6a845a1cab3daa4116a92767a1568b44be43dacd5ec9)
(k 9 14 0x10b9690b64c3448c6f13aaf508af55855cf50d64be485a2e80885a5e1a09d3fd933d21f0d7c827f1727ea7c2d930d0a13267a15ec9a2850b261af99cadc8585bc3e3a21a2763ab5282263238eaadf32504ca2ca70fe5ba6c64956b38e90d494285171d1425591d4359254d1d4d61e891014756a4755623a9921a26250d95518ea161e9b7cc6c2ae2e7f90b25a405562dc2052e9d3fc5187f3fcceaba0c5d4a2ad0b3fc4da33235e8a52324652e810a54649b5587b2ac9b4648cc5d2ea921e25d362e45792e812ae32b3166458a726d56246a0a32a72cc518f69b4baf63a2ac1ac8b5b95e2ad4e29d2e8110b4bc3446441a9417e7b238b9191ac50a825f08ca82ff3da9e7ea910d8b845957179e92345e32b36482750613aa11362bd06ab9c850a6e3b2317a439062996621a6545a362a65319d56246a3cc47fa3741156a14dc3c05bd2e2e52d0f39a78a598ca5c5c4ea1c8b23e53aae7ac97cbf44da1e648a1136ab32491af4539561433919255d054a27b4191c5dfa4dc8eaac98c3c5385ba2ca998912c98688b0ab8ba06a513723808af24657ce501242a086f2bd424d50d80aac8d8a75585796e8345c3c13aa710d4d5528713aaf22e9e1470d448a907b5398c53c5c3795e2a6968715e43a2c5794eab9eb25f2d5))
(br 143
(k 9 16 0x29c5394a993f4d58b8fd28a9959899294b37cd0c6a8974450286a061ab4127aff132657c8831230510d48b24282811c53a43522415729759adc8091d8c8a93e465153196485ebf5113e432505a6905146c97c91d0918cc45051467e94b88b26b70d0f98ea02444adc34f964bfcee1faf9223414b444c141530d88c6432505a687e96f0d354ff19280d4df34b4186a9dd3f0585fa9d3fc82b55063fc82b54eef91114044692ed53baf43f502585194e880a0482a029da5ace4616f4b819ec7e897888808f964bf4808a964c44f63f42253f11518d51927b5384f9f254a2f111f2fd112d52222a4f9579ed0627efd2220534f92d64d85197e9ab570af4188ea02d517a325f2fd3b91119280bf5667b2728e9924042da945ebf6b6a3918a71dc8091d3e5239ca8c8e91d23a54521a6b260a7ca46d581aac25c87888a74c9aa13c7ca0a2acff889056aa5cf629c6a9fe9721a29452c75115c9fe775191d3e56e1f2b50ded51fe4648d2d4ab889f28505b7fadd3e1468286ac14acc44299113d9471d9faa4328913d9322adfa245053f42353f11405aa25d46bd07b7e9325bacc559254749923a7b889462ccff5b83daac8ebfdfa27d016abe646157231570520b2f092c8e3a80a8c48d198e9f22460ab71f224a9a8798ec064616e9182b56069b2023f50d6481372d90c05fe43480ad456c9b449535990d80aac9ac3c5493e4d4449230d59b26220ee4fa074d07727e6a1dc9b90a06a50b787893a64b780855a1c32887559ed92b382826a9b5a8772cca094c5050a9b55a7c0f34d505565a87f0b34e9375929459ade0b0114f5989f1319aa14b74dc3ca78fd59b25f31b)
(br 128
(k 8 12 0xf90ab3bc8c2ae46d512312e52a4699246d5246819ee96494d52074f558649313e4a74f131869fe2960a0652da962e45e46193617cd0e36a716a52d92559351e464bf646246fd16a15697236b54fa64ee3f48dade32b321e50cb71aa88a5dfe1bc86cbc88bfcee28cd54bc5196e415aa6f16f0f4582a4b57ca64d51f2b74f8b31378ea2282c342a5378e8a52a60b2129e9b89f509374748eaa4cd5a87f27e0a21a9987be636286971ec4bd1b3f8bd086a97fa644d521979fea317a5185a9fd325ba2c549fa5b9aa9f1325bace462651922211b114c8f917a4d613236acde069b)
(k 9 17 0x20608199d72975ec450a4445ec7482a4685a066f1115ea06ff51905475233fcbd7e96e9b20a4742ad4b177e87b4d45590f153adc752ebd04f96eb655c5e223244153eb722e9fc446487f9acab8bbf646146474913269f118182f66a81c445287b64c1636a713f2bc2f51797853c6e1e18d1722eab2f53e11d4ba049d0d24091d5eae428f03339928791719d3eab9fa16221569f1ed1b7e8834748b87d3f5720912169740cfd071109f2c63aa45730514ec95bacc4c9aa3f47ecbc4748e92305379057fa8c8e9feb7097b54244dea32de0a12ea32de330b27f031f28292216f058ec6c7c905262f98dc3c1fe4bb542653e2f52f11968ff12e4193f118c82de7f3927cff829053e61f4316a9791d4445a942f98d85ac442d6632f09f7cc6d321fc9f3fc4bcbc2853f1b6a83e6726f3fc223334bc749151cdd362dc3e60a8c8f9649ac0ef5b8e8446b71d8c825e7f431522bc88a3aa93b9118cd6d927b0f6ab09f2225bc76321231d828992de1e9b20a0d72f2971164a6f0311950d4f6490f10345cfe3d91736b26621369f2848ec150f29ec97cc6d4e41453d93110a1a7e3227e244c997a5c5a99250c2fcbd2e9f4c91113253d22c97e81c49182a5c4b88348b256f0b14f10a7f29e1e10b374f84cc3c9f5a81c522fd2dc8796e4f87b2454e9964c6d670d)))))
(br 92
(br 134
(k 9 15 0x1fe948851d63aa120e4aa52888b3136975ecb420e2247454c2ca320e59adcea2ccbd20e59859936975ea4485a5223e6345cab42e22830a7469063a84bc444ba17075ec750a2168309751af48385ea5d4620d832912e25cab4f8c133d0742d07114ac6411346c6e3a44c9b7f8ff4a9294764b0f10f6089b10b38c1c7fa8c3fcee41d3e20e9f3fd02c18e8831fccf14b8e8c14f93c52cee4d90626d3eff88ad4418d63fe2644d432631b28e8ea032f28697bfd3624426d231d0ef0b2224451226d290db1142d225108da7e228d12227d4e2ac42b3d52215361bccf94845ada48a6e5e24497272cf8584fb0431a5c4d916cf7fa846791d4f89f23685c76da27d0b22c3aa9a9b7fad66e2849f99e7fa0f471fe1374341e8e831114488b83836a6d2e9112f3fd3683a7e5a15614c45d1a898da9c225162254f132370787b5433d060dea7222cf21e48ace36222ab09510abd4da5d4650d6b1370107f2ad3e41c4481a86858910c7014da5c27280d0c4595242c6d36cf6a8a713e8d20c970ea1cd224bacd6e42c6393e418a11fe9f28cab13f1b3bc7c3b8a5a7c37c6d3aa711110b3fa4cb74e87325c834aacc4e92a21437a55aa1dc87a3a4f0de3ba449c8b799a86ff46a6d8212f4a6729b0cf8e95f4f9598789329c9f2728c96e4b09cd7cee8b23a57e729b37c6c0decf0279c4589dd2e31ca922cdf3f8e84bcbc27329a7845c75399f9bd222dc58e7e6f11b594fc2e0f05)
(br 128
(k 8 15 0x8bb0426e07110819531f55820e59d36472140d175b891c844db1d03609030ab8faa49b0755988d26e06c15ac7414a9b4baf48ea225e895236599250ab53cf64622cab8ca962efd17a153232ac54c6e3e14d99a46a1c85361164bc8f9bd37218389d2348d9369545c4aacc4a93a27536c7609231168dc5c26e66a1a36137331671b1164dd0d4a2364da7c8b46c856f050a74692e44c48e831f5591d1137fc3c8d88d5591341d162845ea5d372320e5ba4e4d883a2c4ba6e87059092352cab156a716a458fd55c4e2e41c67c4c67a3e6b24648d1d5085063b238fa6e06d5)
(k 9 14 0x19f11222bd03f99eab4891725aa941855af50f84b5415281966a5355560a3354feab23247d46975e825c9354ad51967c745e8bd3b8c7418bd0ff33d07118c90b1071112e294d555c5c29420d2eff15641b3e23191aa2acb1156a55998e354ab8b97b239c897152a5142d518e5ec8c529022955233d8e5e8cf59c663a3546abfc5598e26d7a23298a95671d87bf443cbd888b548d0f0834fa1f116a8a52f51340e3a4a48ca1e5ec745ec8dfa17a7ece441c3c9ca1e2425ece68a525218ec8e0a35413f2d5492d6a97b1106f43d7a43d8e90c148886f43ccf8ec4c21e4f8ceb30752358f5b828d519e5ec7487a3b0590c8c12f190ea5ec8e3b034d859c3c87c752321e54a7222d0f5e89f43d1f1628f8fd09b42c7542c70a93890f4290f27cba19c43c3c9f919235bace922345e9bc5495f2848d9ca7c26d42598b3b6c74294b7598508dea94e5365b6870f90c163611d4baf4d50cf8e93eb513e354b32f52e91bf40de4197b2112e418df3f9c82a4bd2cd2e065465423eaa4df3f11659a42cf8e82a63b192e29cab2504a18ed2456d434b96193a3a2cc8d14660a96b3214fc161707)))
(br 89
(br 134
(k 9 14 0x1254be3a88ad42f4b52dc4bc1e3a27e231902fb056a0659bad483a5622c92328f8cf24a55cfc325831f3d8b5ce460c744c982c99796f050c18e8ab202b53262228414b5eb0602b543c5a917445357e85ad2d82c9a18808fd87992f910f92c7467896c056a296b52bd93113d84963b0f3256f131374b41961f357c88533c6697a9f0bd448cb0f8e88fa448c9194aa7e2219f6b1228793f350878f91f8093f118287ea1f3509f428cf4e89b4d4b73361f1d12708587b3d3a12287d3d074abe424e915643a9236b2e92643d275bc154210af90859bc74a58bd6091f26ecf24eaf4cc0426b134387b184cd57840a14ff0f23a264c1151889c57a9f5a83a92287142af29c284899a89ca9307829ec2468a82adc4c8af3dad47ca22515273e5113d907305222a5174458e1833524497a1e730f6a9538398b6c12453e272a5a4ec13fa55931b17a46d56264852dd4220f192ac4649e57a84428af4cad68e4b51941482c1c8ca0ab751d061f2a115641d2f2d1828396e25e5e57c644c9270fe57d3d825660e5bc1522132608e337039a166ea116a82a2241519609194156e5ae0e7ea5c5ba0e8325a9b95b8daad3e53d1b09f8d867c1d4213e85264c15acdc27d821073f8394f5bc6453d378d8936084fcfc4fcde0e12e41cfd6f058e9354bc4bc1c4b9521070548adc222af27d3227c971fd82b513e4c841a7c38a5c94a9e7f60a55930b)
(k 9 15 0x7c90f4663a466062bccf0974e98e31d5e3f51967c744944ec15527ec3e468b21e818cf40c8e892a932931e1e07182a859e4fdee469b23a9192d4c4669fac9262b51318e9317ea847e92719ea95ac95f2247192461369f9bbe49ca4b211424aa6e152932debe23b5f08c99d0a19d9a5485793e66a84e76391866a8519255934982c6c66810e954b906cd26f1d8ca4a1455a8cf98cb5257c93f25c4fc8cc97e84aa6e41cfc13a83a7a43252725659209d4bcfc67cde3b4982c2c52c93a444a9ed3a0f69d5a9072dd9a08960aad7a49455af43358e182bd335562f43f9ecb712fa5c9d3b050f624e714c91155ad49a132839275ba7430ad44da0e14924f4382a756ecd3c81127fa990563c44324b52ad524da646689b4e8a163add4a10650a943f92e9502964f3d8b93d26e6a9d10622c9b50845a9592c727a19f5b9a9412f6a63daadfa157111822bc55b3e22b503d8fe4ba756a0b59ab0556bd03dabccf838a55bb348b90f33ea628445936974e883284c96385e9d41fa949555bf62631c63b24ab0c155af48396ecd23a33e4a33c679ee2283982b5818a50f945d4acd0cd1327e96e4da963aa112a2559a1f28ec945393e955e88799e9952aac4c9fa107224f6a5083a1ca738a559ac902256e735288c96e731077cc9d3a2945ba759a1cc9ec9c2dce6a50ba4992f49d6e9d292cd5087349c4ca943e5493db359233d370ee88aa693c7d570523a4750f15f2311d7ca07113d893be493c144dc758252c5793e2bccf3d91d5ec9c67a7a8eaa488a0a40d3e9b4cad63701))
(k 9 16 0x475353e6275f0bd8e9ff19414a1a328393589c3c2f4c7918829fa5ea1b2f22e63931869235ed0c2f4fd91903529ad3224b1d143350fd9ab2463c147ea22648869ae0a95119a1a2e8189aa331d26afd63a9426a82d0d2ebd6081129f8697a3fd8e25c8291364b04a58b84ac5c1dd1abd112c791d0c4d5828284cd2f4d62ea518e31d3589b059203252aa5a1c5cbd919adaa3f46a8c14746692b1109aa3ac189b55921de0b0d24611b236a8d582af453e0a11311648c930632464fd1934391b1c1931189c0cf74b17a2f63a7f886be486bfe1e3f4cd14a7e89d3fd1abd12ed5918868c17f9dc6aa7c334f2c71fe3553e2971f63c8e0a9b10348d3a48d0352848e0a9d254a5086bfe26294bd8f9ee224d48c93691c149198e26ca18ea94928349966a247254151252af582445170c78ea2f1348dfa27d4f0f64dc7c8fc8c3398e0a0c9df36b3fc4daaab0b73e592435177e864be59a21b1d3e4cd26e8faf64a1113e4f6cd1f24dd1715293be5930d22efd4a845cf95bb341f29b5599250c740b723a1bf54a4850d45c5ea2f231f2a78f989888cde1a14d9ba82f98faac7fa3a9191d8689d435f23f58e247438ba8418e1a5350d3345350d4498df23f5434f87e9120b69f2067b438b8cd63b25aa1f231cf9a789f31e0e31c49ed7378688d334a9465278f94c9093753df23e63e57ca2c7c63d3e1a9b28a7f84ac5c66be4f23e521096318e6304b71752d0e0b1b))))))
(br 103
(br 125
(br 92
(br 130
(k 9 15 0x1491435889b24622356032518e59a57391fa5491a25686c1e1625cab27295aa446d2b8697a9b6ad64449a224e0e11e6aa2c4f9aa8311e3452b45d2645d074b080a1d2685a184aa1a833549c89f4192b59c1e162669c96195a3c20d2a8689f24d3a24c41abc7346b06321a2831a28c88125a9cc5cd12f6c220d8e9f2325e919217612156668a45fa344bd0c7435214697a4ad9b072362372b17a91a190d4e48dcad2611b1b80a1419a914ad026897a27d0117b1186a3c4e84f1cc4360ea1a0c9112a68c051ac11014a97ad54dd144b6224ce3246432ca47ecb5069c91b4bcbd05ea4e368512a3451ac122ed58083565b17117498fd59a071b0855891740dab11236979459990311ac70fab32a4810de2ce9a7ea567319488cd292a950c4985499a6759c642436d548b324d36850ab2989d4346892a8d4990b1024e52a8d41b0485886a4d5246d0d4db56574f0a3cae3285a220834fa748d60824536bd6a8d116668a444ce3292a7dfb09)
(k 9 14 0x1198b9198189b1a50b6390b5ec44254b51624fa02bd8884bd36bd1435ec0417a68c645aaa52618e68c6468c2d0631cbd4dc455b2d0ad5897a18ead2f6522b44daf60208f8cb342a67e1d58e26c7f2f49faa526206952069f162c741885a543fa7d56ad15a4588b8ba0611f1942d6619a8b2ac9323cad548c12b53eb588c9449495925acab61628aad4950b5e85a9432b0b59597a3884d966235270f20d0b071364985a92a136952d6568d41b0426c8324d1a2148d1bc46a4d7aad948b124a9f0f27511e42b34838f223e32950b12ac9328a92841a55629b27ab456824d5a6912f549d50b42ad43caf6230d0854894511654a451a0a3a0c9194a549fa1a8bc95622b4409662758e2b5a265068d94ca851363c95642d063281948322d144fa174d408ab25e85994ba2ac8ca0d629588832acc4793659b1c24cb316283b68b312e33a0ccb1752852a4a9f0a70f2224ec8591c0424439ab6522146588810a539fab6469b0911c55a54e1e4a62e15b4527e22931599789f43cf2b35ebf45a88b24c9b96856cb5255e854aac1c4ada1a0e2e16b610b556c960611a92c0c5b525247492472b4daf6120ad92c0ca2a3495a6e0206388a269b21e531114f9114984a6929140536bd13e405499da9e27248d2513558a7ca489a9f2d41c5dfa2c4814ac41e229f14323c964ad0651c58d651712d5460f114fa2c41a024488d42d5a252a942e56ab2728084696a69988fd8493140485ac8469532b2b65227cad2a479152b588a4c998851e466952a149841cae1622d072b437943418a949cae524c5395444b8972868b41cb44f95a7988a6e1ad5))
(br 89
(br 102
(k 9 15 0x41c26ab156935296172511e26ab15681ce6aad20ec985c3446d258b8a2b265f0112a4888c8cb5345d2f15998c2d4a245015e9254351924645e6aad5888ca7b232328694580cbc5855b3564bf434841d450248a02588589232503e9525d24cc938963192324dc04508b13889140536858d858c8c95c344be9295c949cc660e2c69125e9cc65fb052ba548388a942cca9113f38c3e4a1067b11349483a3a3c2a53a1525e90658d1cc9479f44949fcd68e4d58e2beadcd6364d4bda29c63221f2f1a48d9ec2c71b9ab24b1a1f2511e3a92f1ed0b64cc44bd1e1934515b9ac6c96992c73dc652a22c9504d944f642a0f4712a5887b2c68e830e2498388caa94793515f53ca99a9ed074ab261a27e4f60626e1b2f20626d19a38fd262a90f29b4667e1370d979ee0228f2d48c97c0c495625165f1725e96a4a5ad2f27896a8a5464a652ac834892f4b426d5663c94f73f24a5165e2c458d1d3f4bc9e26c6927f0b10a4dcbcb13293f2024acbc9fc94f70d2361d4a524e5e1564e91f1322638c6c3892a92cbcf623d2d58864aa43d92239cb49fa9e6785cd55b11)
(k 9 14 0x10d16a4ec14a5af48290d49622415115a84bce3115e9ec68a4a80864c2d3986a6409539af44bebaa5c96222f4c94d497c461aad19217a6886514622ad4044049aa7d5a4054ac93981c55ac99cbf44d4afcfe220954955b2909f4a8809d4b1c955b118689d2b49512f56a162548588a46992c5fa44426a9b42d5a26aad80c94406a643c97c450b9f83ca44859966afd52cc44d50b28f2546e1a0ca2dd1c4955a3261623caf25a7d3dad42bc919a96285af41d4c91524dab63642c26ca942d5a64994bd4780aeaf0fa5b569934f0fa4dd1cf70d888bd24a2466ab12a7231323a9394e94a4fca2d2d1b3d85b1562dce448b25631105299e62a5a72435930b7ec4c86880cd50d56848c149aac443ad48ca16a52f44da169926a544b514aa107f26d42b194890a6a7352e16ad9284955a2b53729839253443466a85ad412f87a6d0b9289b42da2bd26a0911c5273525a4d4a8ac4ca9b0e6a5c2e4aad888a512594a444d95e21c9b25eaf568ad52d744890106548a028f528652527f56888c3d3b4b092ac494d4c4d55b0b9b94520298d4d07918a50879e66aad40480a1ac9979cc294a2a6a753c82c66f290ce83c8ec60cb290992f4cb2f87a024d50164a15fb09))
(br 86
(k 9 14 0xd5088b361a77222588fd5299a951354461a2c5fad10fa48a120d258c659ac71fa6a90713592c2c7ec441ce6ad584a7c4e92926b114a9a203ba74f64fc444fb261a4a47eb2450c913d93b494a1bf53f1163abc1aa64cd53e3560613542daa4d5fa99091cd5fa4c5aa8d638859624044d607096ab1d2240c8583fc45016a8329cdfac7528399353f6271142c1ab3588847c64889116acd4db030852166acd6229522242458895245ab119a84ac463244c0f7114a9227385883255fac766aac848469f44aa4a89abc868af5ebf4398d54960668889a357b0994851592cd0d144d5e1528ca6ac966c344055e898c966bf62e17afd28a4be2e2753eaf1fb091213450d40eca1dd033dc4c4bd254d46d818b53247b04f52e327e9a52a2cac92d45a9131c5933554b3419aa95ab56229321a1aac71aa1964a89af40cb254657a20d8efd26a6a8508a16ab1c32af64a0e649cc52a06163d8c4c52a63c1c1dcc798d0d06234b11ec23686bd13963952d589c365226a5e87363c94d518e68898ca52517a63c4e6afd2661bce650cacc1c6ab350611e5b89c361618e214c71cd7b2518e5eb544bc7346cc75e9ab010b16882366a65638585194067e652127311ac75ebf64613f3548427c41a4a4f87f25c734aac66213c16c97589de26032c4d627766c3413a399e4833d8b12783d89f1386b444295e399139f8b13549e44d2ebd26225a752659a354cd28f2519a439253351e650d5669e66635501494539189da667b1323a90d3483fc952d3d994354d23a9434ccf679398d52ca6ac6c6a8d24ca3c4ca1610b453487f1e5aa5389834d0c1d61b070cda18cd496667b0e62ba4f1ccae92586a6acd3887b4893543496b34f2d541b1e229b)
(k 8 13 0x9aa9440e4b09085962c792a0e494c980b3445c5acd54a8999ad50b1324fa2d612304b14d83050729227353255e106b113285b259a2a4c112eb10fa4dc4c55880a4d6a43c8358b35ab0d106254c74358240c578c74db0612106b1136324b147c6c0f657a0e1a20d8f0710d418911532ba4855906c79c8b580b559b05041a2621683579ee2208093e3dcd55e43d014dc4444d0b26e23095e844536b104d5453da0e22af1134d87107338a4c9b57af44988384880c4488911419c425d0249b055eb5868bd083408915e9ec2457ac116a5e82f48d9ba6c46a0d830982826c8f9ba02bd07d43c9f07d3aa0a42a0e1211a5ecd50508d9ee62954dac488a6a1ccb112e37a6c9320d2a1369721e48d2d4d602735eabdfad1))))
(br 89
(br 137
(k 8 13 0x25a8ec1d1b2122363d9373568bf4839294764a7e81ee228eab4346228ebf413ab192a12cd8ca0c16323949f245d252963a01ed032983c259a1322c55b3515b29085d0d5a2b51d8dcdca196e8d8adc764b0f86a842956e888a5245fa1fa529354a5114759a26d5a619287cab5111f25890152bf6122b49122e8ea9532ab23a7e8b1444958684d4ad578a93ec344461a80bf532222cd2230d216a5956fd8b852e5b070a5969173e67aa2a6afd84b2426a64c2e1a21f0d7c87b42d1d3e64a2576542d293e42a69685c760e0938799280c7443c42cde1a9289baa63a43caf15acd9abe636434f91a2336327b13a8d90d7ca1608f92d2cf655ab40fa66cb4f70119a9695b153610f67cd7e1ac921a52d3a4dc3ed2d1e55849a148f5cc7622b5)
(br 104
(k 8 11 0x7ec242b4fd84cd491a560e7094661616e9aa332b42e1a172b11730b7ea0cac9235884dac65231d1b217377c83aabc42d362173557ab61aa1048abc41cfd4fae57a0c792adc5196e8190913e58c9d0729ab79592541e168352c1440d2b93a162330324b0b4390726f1120e95c148d847c265685c9451a361255ec6d1f015292b46c445018d881274e256d2c858e256c242f53e27d0151885c442749f24e56f956c9d5e24a86ca49584fcac9593f1b42d1e4ad0b83c1481a3685c4572b5)
(br 128
(k 9 15 0x64c243f6128116eb925ea190983d2c5b9fa3f6623344d49acdd92fd848990fd2dd2552b1c7e96eb98ea2c47505335429b0ad48866a3a915baac0cd2860b0d3e64a3346694a3351d48aaca114a4f59a475275eb248e99a5153d9392733687058b88b9f298a3b4b0ab296b98ea148eaa42d631abca55ec9c7c85153d8bb251147447be6ae05b93a3d7a47450e1aa4c1454be4f6cd5ac6c4f622173113e64a9aa3a2371d23aab236b591852c7445d0da1a0ecd64888ad4a52f492a46095a2c9e22cd24a83c7633031f2648c90ab92be46384cb1d422bd922332512542a6d571d568a12ac3260e15b198b8a10b791836a3cb78caae4b1d5288511ea51274cabd7a14d55c5cbd0c75091b0ad8c8a94654b2555c74f92122144a94aa2ab4b78bb259a1521fc9f2ac8f938cd29a6392742c756f170a9528af11d42ae447a964e2e4a5127aca8493aad9b2582847c7424f1d558a94c9052362a60e2245992c751ea512782852c94a911b41e4e24ca554a163ab9081828a5a6f1d24f0511d3e53728b0593a163649e0e054a3e3ac925af956b34388c95687ca3b274cabd6b2b)
(k 9 16 0x14223a4c4957cc6d0b6491d24448a841228ea8466b26927c9f45c9394188ed24fb0b82d3c3252d6689bb263a818296331d29296b34fd91c2424f059583e66ea7a97058592940c334b79582c692cd4dc8c42e6ef90afc74cd484f98d8cd4761649e570550c944251d45838a7b11464a5a4725476062bc829c4a926e474b5c95f282c9e564648e87166d252b153211275799af98d866be45ca5664c145ca231d85ad466a2e4f8b9262cd87856a6e87be44961f1d22e3e8cd45d3f05509251054452ab90ad43ca7c162e4750592b355605ea7c3dab64eaf09f4751e4150f42ae44991e87840a3c854f8548e31156b356a17a2f62e223275aabc88a0a4a816339829c4954588f20a712562e0a988a3c2a622ad1194dd1e715ab35922dc850b592c9c7ca3a13524e3aad9b892c75564261e142854960a9b12750a125a893a844de4eb524e5ab253243c8e93593ad48ca527c9379aa8450b255aaf16a2d458c151e2d50f0ea8ea0e41c150a43c8e963055bae42c55a5b8b541cb7162ad7c86496a8f1425aa144d49b58ab66e4a51d8c9352d52516af91355696f17879172d49f1254092558a3d0710226c41a2d62b782b365613588a52cd16a19a8b172b58892b8ec6446d2b088d3d165aa3c45add7244495864c469e8b2d495c959b058188ec94b90ad92b343a91d5190a2b2b13e51d4a64a4c857a6421e532556a84215359589aa22cd568a7c463ab51064a99a2bccd568b915acd5592b19aad5acb40b741d3d7220d9a16e888fb4f45e3a19a4de3b115ac64558b93365619ab52ad3e1598396eb91025bb3506274b52849ca7ea7ade3b05050c5c995687128c995a8a126e50a2c3895a9566b26170d))))
(br 104
(k 8 12 0x5088885cc46027ca32935a817dff2b2b4b920e1a02da94b94987f97252add072b82c0c568a59c90b2171941412556c2617374782d5f31b21a7e893ad65a8cc2c2a56a2ce81ad4a1928bd7ec8c2a70127c4fc2e4f058382451a232c12c4c741bf425cc7969118ca46ad26a1ae464baf43d95a0549f65a7b236f980ad626a320250a0a46484a322c4f950c94fd24a1fead9b898907358cc341822f4b942cae1305858589f2a10758c9119691b13580d0d1abd18250d1b5682366aad968469599a8a192ca42b66a2f4b742be61f0d05eac42b448a8e6a8d9184baf412f655ec8c515313a87525507118c8bd08caf6ca28691163319abfc31caf2c66af987bf6269b)
(k 9 14 0x27cc709b5bcac19b2b4794623a7cc95371b2324751923291aae57032366a835c748ec35924d51d8c826b191ab234686b23d0964af48c9925aa548ea2e6491d5aaa54614a489ac8f14a669dc950fd1ad4a6686b48b1d563548e90d88cb5190ab1236aa858e994253713109445aa868831ae3a2d4a5435924451d8c8bd232c71fa86ccc50c94326070910b4f91b81ad5462462670d8cc2c405095e87ea3b0f7c83a9328323291a346aa3a92a858f134dc1c41c6a8958d6a98ec049488313eb58885ea3d0708392cae3b192570509d42e320d52dd070516f199591147420e228ec646a96f2383a2e0623a4e51d9092595c146a895cce5a20c94a228ecce320de5655741c94a293920e9e53d2b4756e37cce0b0d087a32bd7e8d54b50f8690d21ea19290d22246af4d584c4d3646d0324a11e5b8b754c941528f5ac6e3a23a8f3045491ab782891a349b2ddab2b20a8d8939fe13e534dccc3f4c124aadab91e33445ce5aa831054451d99842c14d520b254dc6e6e22ead1825b95b292368cc744cd254788311eb56096f052168790b96890aa50b49c20d16b782b56570d24a20711669190b588aa63a25a5aaa5aa23d2511947c5dfa2b52916e8da4a5ac745ac445652d43c9e42e56d586c4d56b9))))
(br 125
(br 106
(k 9 15 0x41d3f230ad3f63f010ad85c3409f5f5593e2167b10685a1c28a7c2787b39aad5b110a70955193521f2d29ce7310ab8593725569354942ad532d62832943390cb111562ac95c8d4f317e81cd5b353f602a51560839f91226d4a8709ccfe6a85aad5a21ca7a8e438ad52aad8a4fcab19262912568fa23cab0891b4c59ca2c3267ea348c5c23d5a558c9244ad5189ccfd370b869171829194a48e62a1055a2523156a59cb15fa1fc2ac2255a8715656a966b1710a9c855ce5fb2380c4c10d64a2d6221e80a95563f50540517082c950d12b013689193701529233daad4e2ad0b15626e4701092a7f233d847a7e834381fd4a3dcc5231061b4a648cf73f55c455acd136399012544ed2b66844c7d2b399ed5627c9f99b2b3247e83ed34bd286fd3999b019187b294989611372511a64cc4f61854aab13f9281c5075d988a508d989cc3ca6d3e03db364b3f0a344e6b3155c4413f353d87b3f95d46824b033f9ec0e2809ecf29f4dc8c89956518496de8f13351d564d55d98c3ce607121f253daac9b66c2d5a156c1145918ab928a32469f21ca5ae98488a162867f1571f0a5aea7e46730a5558a2c1ca391c0d8b09)
(br 100
(k 8 13 0x8cc44808af216a588ab43d8ad808ab2024650b4aacc59956464f68588727e52966ab10b8c9ee6aad88b3457859aad9a18259d1454859c4454a7257ab66b13058a3d66cd8b8a323c44d5a59abc2268b5690759b36170d2260ca80c8e1248d9a13f45c8c4d62e33647015288ca1ccd113918b18b83367ea0a6b2345e02a55986096685a47450b32be6a859654d54591c4d090854d56685a46cd11391891cd602a550848e2648d9b65023e767353891a9c8cc4e72a513f558a54f8c12cc80a962e859111563d8834f91488af45ec66474524629d4a0b159a1c9ca96260f653c8d9a33444c4c85ace1a45d2380cd55afd08c9ed5e3f6122ac406467b6684fc8f58885a461a80b3566424599fa83b354305)
(k 9 13 0x27c43d0e652acae8aca9b215bc5984723cf636d74e709059ab64a21eb31664d556ad88b344a8a32cd722cc9115660966ad898ad41cab1359facd9b0d05f21252a3ce6334a68980e709334a6ad558b93444f91ead5189fcac47ab50f59bf437827e0ea134468a947e891ce47ea0e0e3f546b99d91113ea394795c9468923418b9464d14fbf6121ed0748c23cea48acc34458cdf0791a0d9a48c20d8ac10c13f5424e47e90360cad8a80a9450895bf63240ca516247cf64fa564a14a4eb0426d3f110c148d3e95bf58b092329fa020837ecfd426288da844ad32c55289292b7e94788a02c53d9012021ee7ea7c4450bf566cd55c145288d6289b1463da3d5a11f2be830111aad092abd5a809ee46212ad10351ae44da120e681a469b5ca353e27c9288726e2652ab40e6898495e147411ed4ac555828c51ae52280c8c62aac8484ca227ec258a146a541d729f8282b4fd529cc66c8c26afd8095b1315a4f840626c513e80ae4be2b58227c4fb14ad52a8c4ad0166851abca5628a556aae2e48487c443d946af44c519fa1ce230920e47829bf50723d3624483a7d46b911e28c7ea22735783dabcfd21e5791e07bb7abd47119da2649452a224b5fa4666a23c9f14aa6c3e4a7384ab616bd)))
(br 89
(k 9 16 0x11341c21d3256cc61ec5066c6e0b011014ca0e216875690b7ea844d4fd68913868a524689bf5420cd3f456c350ea18583364b2323b0b10b5c849cad1b42d9b0d085c3c49cad9ad182ac43f626404d1668cd15a66c2e4a494b91fa26d9b015291d06198be58a15a62887b459b4b3e5060d191a1efd1624ca3b0d043e26857e95a1371d52be542106244a5328a350c9440d230d04cd252247d192f8c12923992b81a464a4ad06c52470120620e5668c244591d4d8d126e063451d20e869a34f8d858a4cc511e4d90f53d269d116a50fa4d94f49a84839591d43c83a8616b91414da3243c42e4a918688ea1f258390f23e92a45a213f4dc8e0226c9313a58a1a2941464a916293f4bca6c3e0268da497a3e2c51e315013461e4b075478d10be814d94f43d26b99592304b345532b41b360ab71232568199a3063b0513666a06424cd1394da1226e4b1d91be63e33426e3a1f30f66c6d0342e1a47c5ba4a8d92548c4da3f1b66c146294a14a4dc7e3a48c8fc6d9af980892d9c86a3b4f2831f42c283396295a15ac53f45bc8c66d063e2a6fd87be626ab11952909668cd295fa217193360a2ac42adc4c86326646265268b956a5054cae3b0511789a3a247358488bc4d0a2572f11da087d166132313589941476571752bf429e2210a932dcab8e8a5212959188da9e0a1237ea248ea8aad047a4dfa5bcae2ecd80885abc2648b5ba1610e47d2e2f1322e89a07090a59531742e269522223c872125392a29e0a7b979562268b4256e11e5bd2c5bcac9a95a5b89318d1f1b8b89516e2555b1785b361ac9)
(br 85
(k 9 15 0x48c2ddaa1ddff2b1fe3545bc7466be606334ff2127f9de471f1fe3e6063fca116f1f91a6c3f62e7f84c9fcff888fd2dc7fa6e3a4d5f22dc3f9234dcd5ab130ff1fe4dc7cf619af9446061ff113f41f252dae6a7eb562624481a3244dfaa511daf885415fe9b24645d237e9234db3636a71f23e59a2124055ea3919191ff0140c9188ca4b033390b3e5231f333202998dcdd36334ff1f23060a7fc0c8e8ad46dfe80c8d4e1254dc2c13e9b202cd2bcf64054a20284a6ca5106af60c1427d365288ea0d5ed5106405828d8837ebfe563e4af3344cbfc4d50d888a53360a21e829352540426a02cd7ca6c5299a7fa9c7f9f226ca53e4528a77f936c182c0c11d92a8c28ce6995295e3f5fe095405fa928736ad746ac0e121faa29258eabc7ebfc829f22656ecd07b3e64a16ecd888736a8731aa4c5f35d335fb09418ad264d5222531054443fc05323f4d5444954061218511929ec998994250629aa0986024464ab74d89b1367f9ed4f238f8892bca50a33055f0b13f19a2355e8315e9b5bc444763625a29e631d21e9589b29c44a0e3b417e84ccb44189929e3a80d0622ff1114498212b4191ac157888a249aa2247682c148d3623a56a027f2026f07f4ca6c474a5c04fea752b548f81064b41a7851d043f50d34a0d1214cb707ec9682674d89b4de3a53c91a6e021098f9fe8329d251353f90e20ca337cdd5a3346696e19ca9addfa8316e0cf1d4d636277494e491a7731505fa9b87be626c5)
(k 9 14 0x1fea109b809a22e51d83c14c92323e48692380b55421370131413f192dd7262c1e0a64ce45c9a24694264aa41f3392b51d20e8b629a23fcbd8c84d4fd31646f916e7fa6e91a02d55082a50e464a97fab5920fd87926314bd91be4d509320e3218a7cb44629f26aabc7e9aa2227eb451b1f918d126248dfa8eb161eb713243e1a0a14292346b45fa3f511246f910f48d331d6293515af9444265431d06321ca162bf54a222c55e9aaff4dc4c918a5246b750925518a14142dd094d8fd2c47ea9543131263f449ac542246b7042ac49c9258ea94dea32564fa3a11c8b4691d1d49127d424ed1d37a4e0b075c88ccdc26e91ab5422f63313246475424e51d82c1c08f2bce691cad0f5b88e99b0543421287213055b88b4257b1911d88a122dcbd8cc4d1a247251f282932a513243b54828f94ed0592a120ea33c4d32b750a6d8a09992adc6682fc4d461f266a9444d8a7ea1ab74da347e99a15ab15182964a869fab709f92a26f94da8424e124d82361248c91a359a9b9585c94b2b3360f0568c2c23aa5335922165e9ff194157216e52c650d0c12965705688d548c85c6456b244dd1f629a305518d513e475098fb14d114d628c51a262a356e246c55ec6492a1a7f827cb792ab420e9f24ab791b15f23150d405aaa10630ff8f9ec3547fb063e9f1fe4bc97c248ec947ca46334b6c769b338fadd8a1259782d8cf2f47c46d1aa6bfe56b768c153703))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H3_R1.H3 :=
  fun r h108 hp hmid h3 h15 =>
    OMA.W315FirstRed.closed_to 123 (by decide) OMA.W315FirstRed.r_bits123 OMA.W315FirstRed.b_bits123
      OMA.W315FirstRed.closed123 r h108 hp hmid h3 h15
