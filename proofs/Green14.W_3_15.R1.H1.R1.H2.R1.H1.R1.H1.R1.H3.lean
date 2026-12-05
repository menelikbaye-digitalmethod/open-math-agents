import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3`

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

def rootR109 : Nat := 0x2000000000000000000000020003000000000000000000000000000
def rootB109 : Nat := 0x800800000000000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([125] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([131, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 123
(br 136
(br 128
(k 9 15 0x4fa64751ce4f9442bf254c8ea7b246cf5681cca2ad6ab1c19ead2561a7e90d469aac112f2361a7e8c182847d052f5e88d0d13d92e59a7444982224b3196974e8c14abf43051a45c67a6e4a33c328f6730a22b8b6977eab68aaf0cf4d9a654867a83255e85ea6d191966fcb58a136699e45999f2d18232c69a3e628d869394b44fc23da75d4e51227d833b23234d3a47d0a0b69ccd38fb051b458288d34c2368a92cfc37d5626d3ec148c435366988b1fc4a9cca58e70d46cc5aab925e08d57c5d2f9a92f9289ac5c4ccbd2a25f4525e4be6a9d24628a9997a55fa53ca7a4b3748c2349aa768b1f8292312f4891f4be8ab324613986a6aa2a665e87a5d8a10e4fae4139a1a96633f6624ba9daa47c4bcbc2250e5792f25ed14bd3d7ac30a967815f2347d3ac3073599561bea74eb2442ae60a2540cb354e897b8d2ac31665142cc7397cd55ac97e84b96623c53d4ce33d8a725cb39786561cd45395e47c957a13f51a4a96c8c27f354b53a7b15613aa72b4ab28e7e9725ea5a724fca2cbd2e6facd8ae107f5587f4bd4e57831e62a92bc429aa1aa8d98a9cbe26c3faaca1a5ea72bc31c8f5483550ec75687eb548d539412347eb55573115a31c5c9367f24adf23d5624d2f0ad559a462a342b64a7eb554f3f368c3262c700a6879fa9a8f63ab418f3f9987f9185152ae12f65ea7246af3d84365ec308162aa4ab2f497ab44ecbd969459787b2b646af4b8ab2a49b24a1c2a1cb523b2864a4e5e4bcf6ad6789fc5c37c8f92cdc4967e3dc8c4fe0a09b4090f4113ac354e8b1f24a4c52a2058a4287e8851d536709e4c9a2cbd66cd)
(br 135
(k 9 14 0xed3544b6760cb4bcb69e156cb1567098737304a79fa96acedac512ab29fa0bd4b96a62d3e5a4dc42447b35674f9ab444296a3b52a629961672d5c8a5aa69fcd49988f1ee5a2cc7b18e4bb2c255668f9ad3d9a29ab52e45a98b2d0ab6283d91220d2f5356cd5c3191962da4a9ed2f0acad52e57b2d861829509aacd2abd12a68996b5112608674b9667195665b16121ec3555a4bd8a254ad3148324cc365a5c9fa3e65821d179a9a51e3da5eb313756b3d9b3d0f62e5960859d45ca365a951565cad458d562b58e71cd59a2ba65ab4658836398608fa5a9f294dd66957e8478ee5596a668a961b2c2ae6aad27e2b4d347ae5ab310a99b89ba58a6a9669a6cb90a59a75d5cb545493f18f4b4dab66210b330aeaf53662cfc4d97a2f57227dab4b8484dad4479c64fd36bd13e55b1434d123d849abd824dc4d926b90e6ab67ab5c22b68f15acf16359d041ee674d063ab66226c49ab59e4dcf110e5ea2e8f59d2c24d5a0c3639b4cf1ed360f6871fc8f59cfd9b25)
(br 100
(k 9 14 0x414a2bf429d3a1a6a76ab0c5e93582b843f93a3987f2a5c629daa8491f1bea711f59b8c598f6bd7085598637e463da9c47a460d28f8f8931ee5eb366a54598771573d11eb34a861b2c13ca9618a19533d4d59aa76acc45384aacc44a9dc20a2c7c9f4ab0c2ac47b8d2ae1828bd30dfa0e2498912a48fa5e85478cf23e97a3d2ab304ab1cf60f659a551ea766c649a89c8cb39bf68a23d2f15e479ec9a83993f32cd67afd708af28aa711e23d8e5781573f9acc54e6d25e63923579ec2544ad142a63e97a2f3547acc5593a2ad2a26f2f4984652b450f73547b3d9aad0be5399609344a9c2358267b2c9b8a59d65eb3a28a7c5c57cdc5162e4c6532f6186a91e3fa6a37d2f8ca9c1ec933890631d2acf0ad23e6a9b8912565eb366c343f93912a48acca9438a327c518a3274f6a7071a14734c92a43522b3a286d14e55cf47ec8c9eace1214e4391f4f8f74d23e27cab4489d2ae7e2b56735156518ab3f8719ecb34fd3e2754e11f48d3aa76fcf5c2c5)
(br 156
(k 9 16 0x234468caad19e2b58e7518e768c186a541b43a9ed5a60b544aa3232c2452ac18694507e994eaed1da95689350c1328d13a94e0cf63bf52a464fd1fa8d65d155aaf23286883152a2bb5a21fa828af86b2c7ea1ad146871c34a2b453a04c552a79ea1a896a868db43f95e4a50d3552e71a447e92f86a3268d144f8ed434d52fcc52a14f47d068727c48a5c409aa86897a2a9c2152225b371fae325f0dac86729f17a2acd8ac30769fac33052a3055a2b4a28651032d9b84fa5dc647d174b53ab313d23502235054ea9c47cce47d3f4faad8ae112e5395e4b4f1598ab0eab3988972ac514cab326ab10caa9067b1d5233d5638cfd23d5e07b48b8496849bc5da2ae6a47d17a29a47559a56322bc65ac448819522d598a9c0a32f48ace1a254b11194ba46af10a1c632aa4b13aacda22468326e71a5c91848995861951f46506a727e4baac3493a5489b47d020ca872052227e8fa5e6742acd8a21ca70931ed4e4ecb31cd2f2f0ab29c87369671f0f64b85d232692c47559a3c196972cd0e2cd264cc59cbd233dabc3995646506cf56b340eb4f59810b989d56667a5459b1415653b7e4642c4890b195991967d159a0aea6d1b3110b34e632d6a89199e8c94f232cfb686598a54146651a28d98d1442c56a3421c8928651aea6e62d57694f19e28c8591c660a2cc9329eab1aaad09b9ba761834337c59a3e9e8312a3551a214c5232953550634497acc8cb3ceb6d0d5448d5569318ca9c2543f93646b56624648ba5e8d6082c69f174bd66910a79792f478ad67b4e1ab9)
(br 86
(k 9 15 0x31c679d4a295d9fc948c8a732c39996d1235da4661a0b397a46971cdfa26691a6e4aaf1517695d19f518690d4953f116869aa50e4b5d9889f2bc2beba9b0c7469a68911a4d9a623d0a34ce6c10734d9a6cfa2ae49ba5e9f94d2baa8cd69e33c439253551e5359f332862ba519a9fb3f988cf39c919ec2bca2598694bd9efd14e4b87b1671f43b1473a5e3d8919ed3225c7b6aa6e8acd0d24bcf6228b24652a1294fe62a6ad490d942f6c222e6345768304cd98d15fa12f11e7b8caf42896a8cb344b94e29c59a1e7e4fd3ec59a94315d2d4f1a6ccc5c9e35111e47cf61163dabca723e5e5753f4509f22c4993c47b4d361ec932cd0f3f92b841aa9f5a85752d6a9b4718ea7b6384fa0c956093b0e6756792d4d44f91ab513e5e8ea46923858bd22f0d3452a0553daf54e1d50b235974557886a5a950cf98898a7ccf86841b3e5ab506991b0d44873435821ccd30f23a8e69b67d1447c8fa1c289a68f14328a7e62d55c87ea54609724b43dc7d7b450e35ecd43d9821ed9e1064c66e5cb3e5ab514e29e3e47ca1cd49ba7f2d4fb15c22cc97087349aaa71c6499660e3333d8a1a1c96a7aa29ee46af0ea6aa7e4b89fcccf61a47545d668f133594d212b333d87326eb31368385b3d9b7113f92894a6a92af5c207598c34d50d39fc95723553f25c7b135163258bacd9a2d4144ce3db1cc10c10cea792ae426f25608718e72562b853e20d3b1d439c94548d38689b34cb592ae427e8ab28657e8831ed6a34c4295265156b592b84918ab26c8f92b359e133a6a529ea549ea1ab52662366e91d145999e909338c8738bcd418267994d28593e19b3328b233dc955f63)
(k 9 12 0x2e4578b947c343b5055c857b0cb986ca437d8a2f4d517a6199a950a76fb167b2314345d2a23460986957e81d5665cd15da2e5350ea95668cb18666a9c2368ab96acc49a851abc166cd9aa628f8ba4628c8f2bc5e8b96299adf998c50a323e0ab914e5c98e2e5be2e4b347b367f191376889bb45da11a69937378693f10d5c9c3376293f26241572315c3338c85ccec3858a1e48f5cccc5989b385822e59e98cdc355865a966424e1628b5355415ccfe4a4649892afd29c4ddfa76b44c509b6a8d531491519beb99184e945769aa8915e4dd870d1c248c6ac7d8686a324dd1f29e62950c14693a2bd2a4256ad104ce329509bb7d36b58684a96b3111a5a91f3ad15da46490923a2cdca6a8b3311f2d82838c9fa869b96cc5aab92468f8d528e6e48c51c7e8a21b451bf2d5c9353f52d47e1229b334dc4ecd499a6e1ee3e17d3729e7f3d0df9b9372e67f2d70b16e29f))))))
(br 126
(br 135
(k 9 14 0xa911e930a64799673272304c50a194b2e7a20c9b1825ea3ccb80a9465966808a5ace4a688cb4b42cd2a294532d63e8d54894a7b50850cf42952f1965ca69ec313d167499a8a1192b322e1a28f9dce4a6c045798e688ab628af7195338d67419595926e113634fdc74192895495174be32cd0c7628c53465a9294f047c054a524d14341cea70159cac58943259a886a6c579dc5897a54d5e8f08123c3267a8c9cea62969908fa5af54d86ace5e32c29582951662cd062ccc14a9970d04dcfd626093f1834b50c96530918212ec3508c325aad057cd57a61b8e022a2ac95633e52ad052abd7a61982e392b843051e1a661b1cd585859b346688f5293655b1c9f8b130cb32b697259a8b10a54da9638cb34bb044d856b4ce352b1c9fa9ec314f5894b4ec4bd3d4a61b2e521c669b041cc9b4c8733349292a9b5884eb3d4ab3142274e34d89912f2959b0e5f31)
(br 139
(k 9 17 0x970c97a8c97099a27a7a9b586a70a505751acd0e272b3129205863555259b2c2f4b186860b9652314f56aa8d2e14aa3638b310aa70a325d6606572b0c8c851b0cb17ab254f2918631546525014f4f553b54518a3508cd3d54ec79f97c639565384ab04f5182e151897335966f18630d661cc3558a5f1c2d318a728c52860239450c04eec319a4058619a70ce5012facd2e28c70b4c4347aa04beb32e60ce40acca5649254f4a8bd51972a02c353cbc6398215258b0da230c86939405aaa3146ab62852b24c719a7a8d352b14518f53692e4e53d494f5272a5a5f0152b0d4e10e58e4e6714aa30f5435930b1ea3d4cd86ac4649290659ca74cec30e61630d9ca022047aca466c35932f599fc24c97acd9a24c9296228a7397acdc209926a97a4566c916625d064992f13c9139ab5eacf1826895a498e75985394a60b0c4e56b4acb628b2b324a2c04e6b3978294d6c324c869394e94c35845a84a6c7a18e5246c9304d10eead14564acc15cee434be0ae39b055a2b4b30bea764c9c1dc6498e6897c6498ea79194a325673951825ca561d152d182598e54e58729141399661cb5b61c9c504e73b12751d0d96af15a26ac9304bd80897415354b452ce4528736092e07373d8d67455788332c448a31cd4ac715acf0a744829e7f294654a678a5ca5354bc4894a42d0494a6a39ac566c97a820ca352ab4296f585a5eb312556966bd27a9292556b04324650e70b2c566cf708af33c8090d5898c5055e405255299e731125299e9312b4968a5165e2730d58acd9a8f)
(br 140
(k 9 14 0x53b24bd31464b34558cd5ecac5297a558a52f5c727053d1ecd958cb93bb43259a27c32ea6c9848c9344c127e1674153d1e57b343053fa0c26562cc59abc28586599cc59982324cd3169aab93c1467852ab4e5988cf325ea29ea512e6fabc4fd92f5958bd14acb15ec119660ab4539665297a658af60b944193f5084397caf598a565848cfca553b264f2909b6794d12b4116f4ad155e0c155d054d2825061298d4d454f8ab29c3d54556b3c609929f33863a9c4392e17d8e28a8138ca2b1d4f3f27c9498e494a7a2abcf6080a5e1293abc31d3e2f4b1679095155e8b12e30d4e314b1186c74f9092df451c7275796e8631ca715663a7c57e8a14268a83459c8952ad4593abc2ae4e27e12324817acfd4632456a56bd1921664aabc64a9d7a811932917a648a12559a324234cecd53aadbf230de202b3848cf7a85299239accaf0b139b3cbd4787ad34bd17a678c5a6b261a20272d0446d34bd718cf1eb2b16629d4a49d7a60b942cca7938b329aa77ab26532f)
(br 134
(k 8 12 0x49d3119e3366e3d4cd17a59d3c59b7c3269a29ebd32566af958b117a29ca164a245ac9f619969709f61cc4618af9fc9f588df5e8b12444f8fe57a4d92b393cd49a97a166f5166cd4c6561822f8fe6fa8c60a7c6894d65abc4c89f588af1fc996497ab393c2c689864058a6084e50168accc39a8c16a8958a6b964f311ab395892b14b92a5b015e884b04a6a0284acc449820ee3fd6c5f559535225ed25662cd4f2764cbc6197a2f432cf2b13269a07b56b1c72b0e621424096327095488b172858b965ec315abd12f7a8af0fa7f93b25662b456a5448992d52622acb30de97192af93b95823241c55e0f6b17aab59f29)
(k 9 15 0x3854e294af38542c9142c11c60a33795e9114e57b249f50b0c123272b238c53d8522c31becd9cb14b1b444e5861524094339669c32520a4d52f8093f4d49f93f60ca494cbe5629c539561ec67599fc559350cf414a566df1822c305629a2559aa9f053d04d582a6b2b14a274ab2060a2966a4f58a314cb29c94acdeac9938cf37c2958a354afafe830ee9518ea7988c75164a9f13e5786aa9d8ac92869f8bfcfd06574770d157d9d2a26c9f18f431c34519a5ed464a1bf3b2bc339bf6353caca0a6a689416292f5993f4c4559aa71cd433566629c741bf8c327ca31a222c5b14dc6af1414e94171acece2bca1d7ca08d598dbc4e9ab2f3b8b7d74aecad3518e132c36acc45e90a2f59b2553c06470926e19f35669454b5c23350962857b3509688d50c34e9ab430ad192af9ccddea13e1cce167a552f4de62186a12b4a4b1457b2c7a939a4a047a8710f6519be830a543b2ec21664fb04c31becb988bd1a265abc4c97a0caaf1fc9f70ace929d1826295e13e67599960a562ce4629eac951cdc61821cb8a92919ca8d8a65b564e182af28a93acc32b8435582a112a30d422ce573115e32423d92c133dc219e9b38467996a598ab459853c9a92b5139ac55a14aa10879f94a67ab58e4fc4fc8350d3c52566e56192315ea519ead10a11f4f418549f467a1692b36488f2869babc988ad4b8af17d4a59d3c5893756b3d96f59494520ac709f52b7c18e9b56b3ca0a8b270bd385ca396532f070b065e304e14f943070994a172d6d5e0caad67cde4b0b)))))
(br 146
(br 128
(k 9 14 0xf691b1d5a5053b57a12274e516691b15869912148d3633632102cd0a79793f3b62866a6c90b16b246465aa445d96519bec5a0840d8e9dab66aa518240d4607354d052f6688f2bccf14e5785a6b29b32cbc57b9c38e7f419d89f93f4d98b230ac9953662cbc479328ccd612bd23e9198226ac730456b154a09d9194ac512f4db04bd8494111271d0c95b14a08869cc8697b0314d86b7e5e574ad2f6469b0894394ed35c91f0a73fc5c539398f93f231725154a40cf14f8f153cbd8625e6fa9c4bd4e558a75c9fc6197a172559fe469b66b548f8c518a529b67248d372971f398c117a27d8aa513e1fc9f6a828c8f6ab4d1227d4a27c9d60ae6761673f1ec71972599a44ee2e8fb2c9ba1adf07f539562f4b94db559b05045d9ead5c8e5618599be8127e4f9beb915a4fd46ab628a527e8bacc5094a6292f59b7c1ee468b8a597ab59a10aab172559c6a71c6af25e9fa8c8f93f8ca768b92d52c428e354cfe8238cb397a3d7ae1)
(br 114
(k 8 15 0x3b4d52526a95f40ddac12865694622e85a668a38c90ab48ca4eb35e94d2cd964e49b0731432f858bd8cd149b956284952685eacdcf2760abc588a323d7a4c444ab4102512267254a06a311259b2c2bc752b526558ad216754fb05da07f5588328d4f1743d0b05aa249b9889f60c35aab90f6264a8b5512598991126a9325118a464f62d4d53b51281a28810894cc84b1ac8951273f8e357a4c768ed5ca8c3b5729f2b29b6084a93651ac486bb4136b586b5662c310258853c5d0b4c8812c58e2169965bd44dd32225722e4b32322ccca55ab4a68a39f9668f5e82f632b921eab6294b0b92b55e3b4ad4f9454e51f0b15e51c5c498814a93e45d2f47c6582e1)
(br 135
(k 8 11 0x9b4dd2f0a160bb45266a1ab41159478c36aa85da059a3e2e294ce6acd5e2cd1a68b856b4c97a6e520b1669874b9a80feb56193566a644d51e56a9466986d578cc4296bd5361a30daa2f54d133a6a96d585866b1ca6aa20bd47ace970d1622c6669fb8c58b566a09b99d34599aa5a97b510bd42cfc2bd865c87f6590b598b530460af5374b94c24335e2628c5335c638cc52f4ed60825ee357b346993f71af51e4bc3051eab1829f09325e9b5c87355b3c3989b9e29494c7b23d2671abd5ae1)
(br 149
(k 9 14 0x4d4e147b34ad354334e1b18b397859cbd9eed14e1628f5998e578f15449aaa2b115ee167bd41c28f59860ae460b853e27caf14134d4ac716654529568b32c51ecf7ac2c938b13b59a0cd5cbb45c98ea519eb118e31dda14ac733e5233cc758ab458a52df7a9234bc9f8d3a6a7ccf0b9448cf53526af13655824dc6bd126ad578b92b53ec1173a6a524fec2b293513729b38c14fc4a93f4d48ec6df19e5dd655b561978cd504608bd42ca67e8f70c640f651566bd1be56b3ca6a52c1578d52cc588589daa13c51e6fb3c769aac15c8ac9519ab3d9b0d0fe2f4c5538cd63862b853e5789f6a86399e13ac54fa942ce4eaf27e13a9f93ae44f8c555972e1608164952057250bd44fe8250b342cd9a10acf5c8ed60b851f05082a5270b055e2bc4d5293da6d9e304cf2cdbe35482b04af166df93871b84544c526ecb231c2304bd09ed537d37299f84dc8c30460abe969315e2d847a6c5ea5270abe96b30cd2f43ed2d66730c133d3611ec111ecf9d87d434bda5b4e5f09)
(k 9 15 0xf53b4918b976c6431ce3162d59a8c518a9d14e4d98ad591c24212c72d450d32c32a22ce12c518a5a986d59ac3443542424e1628df5c862c343d682b993c2ca1a769b8e14ee7e0e35a93f60c24e10d562c9cf64dc6a8d55cc9e82434c73548f69c141434dcc5277694d2535126b217a8a723ca29cc09e9320e7e1a4d54494b2728aa18e7146d59fa1e2e5444f95f270af23c9491e419a639b3ea2f58594d18f431da9489b58cfca18498df51a1c48d29aea9a9b9fb8413eb99785ccbe9b27117708e794d163242cd3514af162545aacd19a2f5be4f8bd57c9e1a33c669c29f9451633f9493d514708b141cfe471919e16667b3426e6e93cc66a0df4dcdc67cee530d1466795e3851e28ccf07370a3d624c43c54f3f27e8f6ac5c1cd9e3d4e14f8af8b839abc5ca7e4f0bb1ab4246b9246c32b5ea15aa518ef530c918a9a0ae5da2b466986d519624e6aa24655c8b92bce156bb62e49c2b64e8bbb6160ad7acd448d3f7aa4eed26a8593f304cf8b8ed33452a7ead91b863213e4799ead22e9db542be2e304cf9dbb46199a49d663359f35056b3e772986852c5c60cdc294db2326e48d0648d374fc4fe8267b1b34334c3304c59b852b15c63b572e10619ab5f918a548ccf9b86aae44e9aa2e4a728546c39fbd409f50b564639c9f52828d4ac50e151ae67e314d32826a93e9b385833b1865c86aa9c355865394655b14b99f8cb156c513eb9528a12829d21a5053b3509d519be5927e4fa15661567f37c7094a5ca7caf60c9e0b39)))))
(br 111
(k 9 16 0x2e55b2d35411a62ce46587367972ad90bd4384156579674570b34d50a313a59b858b358fc044acc94a895689722e50104ab865664cf4509a3356684c9c25eacc0a764c9c70a832b9ea5a287239aa74b96289aa4ec94049193e809232368a96ae42c29f29e469a89f96b15aa4d5230d12e4c591a7c3559a3558a4a491b55732b7ac242b44a92229e12122b30ab918954b966ad70cd57a17b0913e59902e10b370ae58a12b234b4559734d059833a5442a9d572370d145696610b614784fd5a256822b562e155cd59a028d3646b905cd3646b10b9978b962b84568cd478cb162cd558b132de3350cf56ca5eb190ab2ce4e0bd314d5b0cf6462f4af2cc66aae3226e6ab14d11826293768a132313762c8455c653e12750b04f51962358266c6428cb327a7aa9c29d3ab089f9ba96461c226d4b3790a32c59c8a10a33daa66ac7c2acd5939c22bca538543230bd578bd849c2156a766c646a94e4f94a8484ea9dc2c5648304c59da943068b190a3628a5324c12cd5e166c5708a6abcb366c7e0305202316562cd7a6a8a714f090992f54ecd067a368a29aa732d6aaf64868abc5155ec935428aad5799a5caf61631456b3c25cb348af467a62c919a6a97a3d69a98856b349b2bd9e1ead11eac519a84af5672b14e2b4b5988ad122c50834fb441dd22bd59c9e6a1822459a7accc7ac846598a2aca318b4d449821cf3918a9f59c9e0a3542b566608c12cc53b5523271925e9ab0910a5a8ad305aab9097ab5965c83a95b2f5985ccacad67bd6530d)
(br 106
(br 134
(k 8 12 0xa7ccc61c3d2b0a31fd4e3153f270a8b366a29c538c92fa8c5c9922ad227f14669a7e4e2a2f52a21a68f5ccac51848ae53e214a3172649fc28d929153c9e9a890a329d8a2b5962f4c58485595ac57a8a8a03171c72713556da59a45c4894280cbc2d4e229d2250ca5869706495a4fc9e6a53c8f858871fc61b2c3fa9ea30b929cff4329ea199a50d728f8b89b2d4b91463d8a3a79bc32cb9394c9939fc52c569cd925ca3d0f948cd32c1a69164831a9c9b66ac472a72c313e5193626c9f2889b508a727c8b1fd1ab905c93e4dcae9634e1e3249f3964eb597cc45583197d464f8959cb294d893a52a161828d2b29848a32ac9b13655a3c0e73995a7d72c1)
(k 9 16 0xb90a124e2b5a73152843a8c52a9c54a4eab5cc5c2a5730f1869e88ba8433616ad968c32d43791ead0c353863a94cd56c5c61c3e62f1172568ad6489fce52b06f23d5b3125a27e4ea84c9618c7192cb5886d5c8639bc26295639728f56ca6164ac5ca5629cc732d5a29c2a4a353c8c9e8539fe9aa564ca4638c795841946a1b1ccb568ad30c47aac4695aa311ecb13f9a861bc4cda88ae9b551548a393a9d93318bbd462862cee6a4c42e4cd4d98a698c52e4c33351a272ae853b0ccda8a34a087346a6cd398d34a0861cc4c197d1432cc70a39cb154a14d9ca9453af587358f9310c534c5594e8d5c9862359a50c29cfe2e461a9d1b510a35cb4e634d12e23495b154a6094314647d86a1a34d398d14608ab668a525ea761cf414e7f55996638a728d8a29c3f92e53a9587358bc042e67225a5cbd6521728f0f54bcb429d2222572505ea1469532c61a9e7b278b828d726998a9e8c53681b4e553b0cf638c4f54e72b0c7a9ca80a8ed73f1279e9ea809565a8f549cab628d349d734d18613f4d5cb063e0564959ca9d873d13d12e4f88d53ce5863259aa11615194e1233961b142467219b39539394fae42858614f396289ca9c9ca7d72f5186186a72e59b0191c14a6a464fa5616a89123187274fa560da4f26acd49d92a709ac9d924d61ecb98829e9b2707fa6c8c2264e91a7c559454bd4e575274fcac96c3d7213f2b013ec1aecacc92f6474524e91cd427e56294a0a5e1f2d628b91965c94f2748c8f8b9316469f18a27d732b0da32d6229a939b4ae93566c8d4e11fa0a635d12753d354ac97a8294c1978a726e9b1f09f5c871a354353846cc536314bd9ac8e0309))
(br 101
(br 151
(k 9 13 0x26b190b98cbb429632f516234465285664a4d157c348c84c6a69ac65da153a6a6b197a858d348cbb52912e56d673586a4408d52c845cc65da12e25ce7171e225ccf94c65ea2648d3d4cd13b7a99aa7172cf0cf2cd3246abe1aad0cd3161216a669729326a62acc52d5e5352ec386c3c29c2cd2a5a98b09145568b35aabc26898935328b84da683fa543fad652c386894c24478a8b3e5317039ab6522343995e59d351f190a728881986a7988994c4b10be52d393aa45662ccaf67c35eac915a235929a85162e54a32a5668b314aa70991034d61890d153552a5d8b01064ace1a21a47a52466a6732322327360a8c2461a4cacd5e21a8cbb4815c82769ac52e42751a28a9d4cc05190b33054d1d5da2ccc14c5930d2322e69a43519608869d48cbb6632961898c842b51b0109ecc6531952852c648ba3286d6c9481c52f298b8812529186d341cc9d23e2e8c853966c986cc5eae5)
(br 166
(k 8 13 0x272cf7a8af61cdc2c4a54e42c59ead7a8b7a9ef572c2c12eaf728828bf4f99a772115b1917242d2e193091222e5cb0b068b0c689eab1868869eac984d7cfe0b35388d488794a4f70d4242b65282c644890d3d5ca0eb0d56c2d5f2720290a622bd4e23298bd50d4894f1cb43858ad24f0d1314a592f5589190b394bd50118a5c8a54b5317ab968228cb92529714e48893c347a9cb29388732029d4351aaf61c5c24ead0b9294c39cc65da18a9d30e0a30d0327a44973057288d0ad46b945295a13ac362cd42355e15699a3572274b9618c30a744a359b0580c7c4049ac659a628c32e5017282c66b092329bb0c56cee1b0f)
(k 9 13 0x10913593c351921633c5790b4659ef59a82ce4eaf0a5579192670b67bd65209399c6490a3257c2ddaad093cf51918652b160a2172715b1925215f275288f9893567c5dea4ed170fa264913055f2786b2413b4b54a6199b058f861cd62f0106195e2be0b278693529f2915e82c9e3215280a9529052cc632ed1662cd725289d2e4a561c163e3048ca9494a3e4d44baa55ec38b852cd5334dc3f8c1294c321a94a0ab357c9e16e50b952872ca52e46472c5d8e485273f8e50c97a97260c3496a522c4c1a7c644c69f17478415350e32972a5c3d592465ca80a9476a0a24f0545e1a21a4ab9652c111915b275292760a8d5e232ed414af049ab61a76a0ab90b12bd9226a1c6528324d5af567d0c23e87a966a1631942d016693115b0b14a4d5418bc0428a8da08a7a966b197288bb24305cb290afc9d664ed9f358682cc64b3e530d14b1929e6787f2be4e13aa52cc4e95acf94c2dea1eb210c3948af93c344c51b1707f25aaf9394f8bc2c9a843d3e1649d318bc65da18623573210ff271864650b30d5e97047d3e2e21a7f2d6af93acc5c88d63885c6517479014655ea50fe5287f23d723b48ca943aa548ba328d57b047ab3e0b39)))
(br 96
(br 130
(k 9 13 0x1091cb2711f70a4e84a542048f4ac649b84aabc9193c350123e938a52368a24493a32a523309408c32bc46a461a2bc8ca951ed110d4f95620291a429f13f275292b039d063e90a329f70b144ae022569f084a4e9f33c7c9388f95c5e8247ce540424ca633c9f13f2733cae422033f49c33caf27ca62c693a7cce47cae32b915e0f294abe1a4e9094789b0834f91947a94c309f9b89127d2a43602af688294e1409093844894b274ea7d8a23ccf10d404e549880a4d1aaf099d04338bf278c8584bf271124dc0e429f5cd0c869012555e2548c92a651013f93e9d6191970852a3430d1a4ec044a9236184e91a9107b39956a593cf40a65191e8d579456186193e46c9d230d5090d21aa313e27e4ea509d4f956e16286f1fc95a7c1fc8f8b87f33c9f9186f33ca79fc9f9084ee872376d84698d309595a362e91c042bc9f4a94a13e5794c4f99c8f46c64578af28c57a4e161fd8619e5794d1a4f89f29f0b2568d47c357339)
(k 9 14 0x25f3927c97c244b897978c50a341cf4b98b8c50a5a6ae6162468b8e397b24578559c73d52857c5cab4689b2cd7b410939f5664f52a2955a5cca4918b98b84fae48ba3e862b4b32e65ee18c826e7a11e71a369aa509b9daf602e514909328cb397ae62e0a161cf61e16b311ca30cafa1a842344fa0d4a4dd5e4dcab22f3d70ab443d86a289b97c3d94627d03a1a0d4ad190bb45797249ccf2f49584cad6621fc345225ca7c3c9a2af93d3616534b911a61cc4162913f93950d5f278b83ca54e53144261e72ad4213194a96a30c917284ac3cad396cab121212b098795a80af4728a697ab38483facd86202ad2d459b955ec90be5997256942428ad256b95a859abcc3262b972bb65e424b9186579721e943264b1418b1488912c55a30d92950c38785ca5f0f324fe678ad3255eb51361325692b2757893a542be4e9b8992444b8fe9597acd8630c57936815cb96530d))
(br 86
(br 151
(k 8 13 0x2bc4f94ec52e42cc70b3c67ae62e4f61e1c2714dca790bb40a55ec85da96bc4669929485cb3e4219f310a8a559f2985823d2ab32bc8194606d64cc5c6a7126244e6cf8bbd46682c4e6cf29dea2f464cd4e529c39a55c224e70bb4e50956484b8e69567bd6521c2bd335e20a35287329e9326d9eed14ee50534da8f52839a4c9b12a36a3d9ef55cc644b8736799a57829ac97aa7c7a99a970f11ecb36497aaf03d9273566894ccc69c85397ab3ce22c4f11921cc9b6799b314a864abc64bd44ed2764cc44c5620f73164b354e2244993669b3d730d0c5528c925a86af55e0cf96af5723148c952c96693d087a5d7b2d0974e88ca7ce6146819668f38d7b3509f398b915e399668f5eb95c301)
(k 9 13 0x1170bd78973191ea26d298693517211a8763cc44b94b298b9014fc538a55cca44a9065cc2c12e7e31e9e146a543c5e328f10b90864bd4b9868f523c7ab1c52e9a70a46b98ca7c948712e642515354a45c8892958f218b9270f195a4e3b6428919a5ea5e1a25c938c73366a29d2e3350b49cf74d11e808cd538c751a947a8f12e4a3938952e4a7a2c8e32af22e2e420e530b11e41927177a91780870a6acd26215eb970bb44783892a5320d8e26c835cbd6322bc5ca029b26a94ccc932429498e832530386b3c2ae6a20ca724623e8ca7e6b017082955f0b14545ca2c2c2c55654d1f3570c6445dc3016688c91747e02e12028cb1dca45d0f19e2bc53a958f2119e14e1852aa53958e11e1954645a94cf5cc65da09da34b967c8447d563351e23c4a94ea54fd8e334c94fc5ca9647190cf52a7e334c92e64e27ccf2948f14a33d1f4f19278887638e15ccfe3214ac70734795ec919220d42cf94c2dea42c33d7266ac433459abccf85a2ec907b6397267bb49392723d12162cd4b866c5d27598d13d4cd67cd44b8f5598858a11c4f6f567ca61b39))
(br 81
(k 9 14 0x11909d84b1429452cc62e84a3245c8ba33490b38ba542062f3d0e38cd74ba1452fc5d091c2a6c651af50f55398a1863d69aa73d853b0c5354eaf44839c24578c548c9d670d1865c8c3648952950d2124dce370cd57a4dc296069d12f2d1454252f0d62c0470871c5c9eca5ea8c8b32be1a4057a2429932439b858a08590a021674f8caf5721318bbd48fc05214648cc34484e64ea1ac514a448a929470a5489214beb961b9442d92325425c8a522e8f972c3808a530c529c229c53b1d1ac98c9190e152cf450a742864652b1c6393a1239b91963a3457a7542c3232254698caa5968b31a632a943793e30d4e30ccb234eae60a30cb9484294b34e89f14ec391c145c8c32e6462e4172a5a1cb4529669d94c2c31d4a2957221697a965a30c9fa0a85b1d1b197a85494af514a4151953b0c42d19529ea42d1961b4424e9fcb616514e58b8b0c8e0a1bc83224b30be750ab20e8232a9632b9768893d531135112a757b24689424c537193270a1adcbd4ec310544ae44a66e162b93265e09f4eb44c993ace1a38449d3785bd44695f2ac97b8cb970c644688d2752d5289d1731970c049ea5a468b931d4a38c0d32d43ae49691ac79f8c72e49f9ec7a9c248a5cde48c2e65a14152c5d234ed848bb8cfe4ed374644ec9c275ea709733f2462e64e48d219ba953f0525e448994152e13f271932f59c358b39)
(k 8 13 0x1661cce327cb329d86c5087b457a66bc44c5662d4cd1c266c3ce5508b34ac66c3da2ed0b54f94e29e4251429d86e51865154e598a7152b394b262e32472cb4648e561833a54729925f59ca616f5064a557a324a76684f9664d54e9d62838b3c4eb14cd12a23c69a054ec97ac245a87a99a39936b12d59e16a7f27c43d42976186490f32586a117ae311230d2ed1064d0d4268b3d5e18662a442c586e50f55783fa243d4ff3161b254e26268d2d390be1ca97619214e468d2d5e0e594b0c52d92f539c2c4296a52d5e39a6c538ee0e543c9131b0d2e2132139b146898a2c4c5728a727c1ca71b0a42af64c9d670d059cd495618a6a9c4e95270acdca1c6e529411b35579354bb0d095e848dc284a1aa724652839cd5094352ec313a0ef45424e14b90939acd8b01))))))))))
(br 99
(br 147
(br 81
(br 86
(k 9 16 0x14aed14aa29ab231ab29246234f9578bd235be1d4d34fc3413e839f9a66087357c548c8f93061a8a89f1f28ab7c50d2d7ca2aff41857a63151830d1226694b194a8f51eb191630d287155c81a4977a915435223259a831438a8c111ae919a57d46323045e9aa46d461a9514a22ab12f506b922a2828d5788d295fecbb795c252f513e5752157bb5258c8226424895471234799d2a6a4ad30469cd5e4f8dec18a82c4b92be9b230d5146a335048d366e92be49c9aa7f87b579bf2986ccc183152724192a92c34de121244aa38a1c398388ed0e8d1f30d57b8c12eb11fe454f94895e8d2b8c63544e5a6970af86be4de5447927491a333f0d213ad55359aff07e46abcf6a715e0a56f88d2955e736589f125245f2609bc968fd4e67e224f94ea1ca64e49f0e6af37c8e14b5549465bfc449f252b7cef0b135535ea64878c95196a892c2ca6c65da26a94bd4ed2529aba44a94ed50d57a9db4d29a85c94f61a64e65af525af11969ca9b19528ed60853b54629eb4d1ea96ce4a6a07257c9415654d5549f29aa0cb4494cb438f6af13ed30f9398473db062b1f)
(k 9 16 0x82a1a304776195ea119a529fe74b2c66b1442e0a3b50d4169e3b512b90b982857a34d53e61a8f8a11a6a914ab985bd47e99a2565a4e9823d4fd4355ee31ea668bd5c8b9ad9250ed44a2acb3063e3fc46962f51195eae4264aa1453a84b354e1fb4121a84cd529718f53f482b342a5ea284c538d9a2c5732d0f94159a5ca742a5ea435055cb4cc19ca0c968e97686f2625f14ed57a86abd61619653b54a782247b2ad35bef584874bb4294c594cb46286f1ed5f7ad36320eee93d474a9b1982862b042547aa9cde32ca77fb54356623e5619a853b54f9a6b7e1a3b4c521ae316116217d1b4d7a885d35dacb0a782a2a2761a11af53150d84b7c84a1a6290d53b546a8a746860c153a465dae9aa898be4ed0549d457d345555b968a11bd3b2985bd414a5353b4ad54f576c6442ca7b08af7a8c156c2bd1aa78cc147c871be53a2c4629726f3fda63e55e3b505254d5315830d9ca443042253a52a1c2c5ea83658893d47e87196aa44894ac1628b11eaa5232274a57ac1486a0a1830d4551222515295ea535058cbb5729f017c6f8aa1ac14a905334494ae85bf4848894e9a65788d60c346988d435f22bd12f5508f94946a91a7c84e994f70d13f66b8c254f7191fa668ff6aa241ed9a468f92247b6abd54ec917a334fd3d5090b10be8d7a8f56ac6542454f9122bd11948b058a3348aaf48a8958cbb572304bd2bc66a324660aa112584844b062a23448af632c50fa254897699a1a7150915e8af76c64beb999884d8448a13190d53d9f2f50a6d444697a798c9352c7414ee12df20a20a798c905112d58493b8abfc379253d5193dabd4e49437bd46497a6088d2f4a557c64304de3f55f09182235554967e2827ccec15d2a8d57c55c6f3))
(br 121
(br 83
(k 8 13 0x7c8bef50f5354ed274ad378fe910ca34a9412e72c6448c547c9fe4fc26662b4f50bab087f27cdf7ac243552e52c66c6699ac0be8d7a9723e4d5488d522b452128a9a47aa0a6ac65fe4243488d8c9e484a75be1627d294a585d426c6f53f98c123194492e27e2a0697aa7da6832427aa56929330957fd2c4491aaf8a95511a5494d42d447a972529e45053ee502fc151aaf8c84a8fe50d414e8fd4d4d3630af5e895a6cce127b)
(k 9 15 0x2128aae55e7b1ca7e99a7a88ca55135688762aac1fe7aac4ad4b87aac4ad2e53e831ca7a9094545891b194a8f60e262a2495292659154a9cd561495095a3052a45572734f827d5acb4b83d4ad58a5c5c9ea3f456c548abd56215b152e5da9f41dbc5091544d5a162a113b8ca2aad7f90511a3898a65c247f8977a8e53d5054894b191ea096c6509aaa93637f8a16f9cd56182b90a5659422958a29af54d5055cc241aa52da67611a569fac1a083cae4b3860dbe76730955895a1e573632c614363c19390b7434eedea5a6c642b49f9cab915a96aa4b618a5c95b3b39c553e6b23226e63568a11553062aad7f93149460c544aa4b190e57ca4a3d632336124960aa11ea3e59a3e4ee43905544829e4e53050939b142127387b2d5614c8aa2476c641e56254bd4729ea0c1aec660aa113a29a8abd55622a8cb054ac5109465ca7a860a362a1223cd3439a349d11ac18287b3048d07b8c9e5dab914148e322345c8e6c134e2aad4f8448bbb2cee1da89294f94394c5c899568e5294ad508a54488cc8ca51631520a8ab052a42491c6450919659730511958596465615555b15469cc528f23d476a0b194688aa32cb4955a2129d0de3ca442b9192fa35727b57ccc2bd524251514d4bbd5621aa893d491a2a11546ba582af0af8aaa43552584a2a15f157aac59625ad5395253f44954d588ab6abd412db7af73fb09437a8fd3d69f132822c59a2ac74a4ab17287c9c5eb0918244dea3e64b055089694b151ea448f96686b5290624aa4a830939aad8a7f08acfd0f548955890f5687e95a991ca7aa84294c1848bd4a5410f546d3632504a08be8d8aa555ee3))
(br 101
(k 9 15 0x12e9d30476a1a11a7b7aabc0f5a0c0c60ce43d4fe505be7fd8d568319a2962a4a485a273526681d35ea2648d29a60ac61a1c44ed34e930491abdda2752d1570d14e55c25aa0b1295ea29cab0e6bf6ac24949297a9db191da858ed1be5797f354685fd34c1588ab2fdab0db1876a1a8c8ff7aaac7aa1a9d304869eaaf9ca44266735587e94a73578a92aca54bc3c96a3e1b476a253a3fc48d44354da122d54494a790a53692239cb43b5129d1dac1558a88f24e98c5f9fe7b538358f64386939afd2e1322950e1da52933333d94c3051a4c94a2344c91aed999cd5ead10d4266a534a18585cb04a582826ac2529faaa8fd415199c94e461223daa2242f5294f23d53a1aaf52fd4f84cd4869da7ec8c0f6c15c94a295eb058184495aff162434c52b66a76a0ab9054c0e6a76a0af541a7c568872857e2fc489fd5620a50616c110ba0a955e0913faac415729f418bf0fe4fa0e864a44fc150b02b489a6c3c46afd56304a1264306aa8d03dce51aa5579ce66183050a56aca498a2b3542e262ac7f14f4657256a7c284fe99afc119999ec6656d670f76f1fd39142fd29abe46e5)
(br 111
(k 8 14 0x39b24224e6a1274092d04d5989f29d318e6ad12310d41582435054eccca6182a13147a94ab92c648e5a3c88d60ab4e63d43e61a8a83ca2af97aab49aae5069f0122d58699a6093b332990d21ac10fe414d76348ce6254fd23305119b1a46cd1f2f5418f5246424c139a457e0913783ca24f92750f3318c7c848c550d6084a4f9869aec618315436467312986a2a3fc9150d157c9354a5232c6a1be4ae8fa0d5aab2263550d2349d0aa3c93a890f24eab482a2a8c88d3561a58dea4647cc351556a44c60bd11acd8c90d4544cb355b231563489d2333f0ffa1c251a0a3354153e6d21a7aa2a0aecd91a245c99a315253d498c3464a524a57b19b19ec668914555a7abe506a7)
(br 61
(k 9 13 0xa92c5fa6089aa0a788ed0ea3fc1522a921e4a5fe464a6bd53eb174a543f55212d275aa275d27eaa53ec503892a6912a91069b54fd3e8d5494fd4aa7d6217a768714960ae93f5523a474a4474a4a9957afc1253abb496a1a7693b054f8af2749a9157692382a7dd2b90e59989171a3e42c87b8c43dc61c72910d9ccd440cd63d50d71d36fe7121e7fa0c435fe6693320d03878bf71a552e494495a64713a3e5060d586a4b353e6066b1353e67232479a6a4a4d4ff69892be6071f125998e61ea52ce52569c2d3e29a2a572264f938a4b330e25ca4a73232389722e5d242d352169992b4d5ead06695f0d4266a212e57ca0a107190e3848e32fe1b3519323058c351972ca5057e8ff13a7a9da82a7c4566a94a0ae5748554249d395231923a52522a894351972b0daa10da1bfc869255c99a335fe832527ca4672929334bf86b8c4fc0d5aa7)
(k 9 15 0xc52fc30dcaa7131818c62953114b033990d0ee53a8586fd053a5cc61ad0b40ce62953969ab42c4c613f3112f0339897264ad14e4bac439a7da61dca717a76a2586e9206318ab1869f3589f1fa869caa1314b913e3bab44fab68fafce6c110b314bfb387295f1517ed3ad8769f29d1127c94ae534c69a7c324ed4494a7cabc559064d4f9504e34cd0e14ad34fc955a13ead18a4ec14246530d09f56bb456eb22b4eda0c941c67330d5e28448ab4c555876ae42e462a449a52cccd34fd35822fcad08690d5697e91112489cc62a1e66ab015a829ce9a9ad6da61cc9120a9a934a599a7daa3550b1430515a4c4a550cd441d044fb0c4d5295790ee37e860848ac5d22955aaf1aa7e95aab1625489f30460bf4d51aae950972c30a92950e14aad112e957856d353515c56c2d3ed3b594c1d2952e4fe3a4e30990fed553b24718e34b8970a58b8894c9fd4ee51722654e9f2d830666538295fa285ab033f8cc2b45f87ca755a879994d56142971caa7091324e550972324508fae51cae922a84a1a6491772b554e7f1ea72a1a5c95a21a4351964915435cad52328aa1aad53bfc3f4d55389d43834a5dca25c494a09aa7cc4cb94ea1d5abf3185f95e7515630d4e2255e2854ae527c25cea4548aca457bb522234bd22a5392eb1729413b53ee90ff2fcea1fc53bfcbf4884550d7fa9dca504f9142c30bf3e69a22495a094d3ed504aa456252876a1a91578c5558b9244c32824ce9a534fb047f8635384eafd0e5793e2948729caf27c7e0a557a1ca0a7ca6ad3585094efd1fee93044f8b93f94d0743))))))
(br 143
(br 111
(k 9 15 0x830cd5094a730ad2f6625290560a2b1373866a845e99a163357aae40e6b19aa163d5f2ad67a3c0f2638189998e7610215b35588cf469ac1e49d9a8cfa8a7e6309aa359e8389a9c29f033f8334f5a7c0d0614256b343e51af515a2848aab59a0f3037acd44692a7a8a11aa46a559b1939aac2f57225b394059a334f5172669eb2d1ea79424e63d51917a52b142f8b93d90152cd44065a9aa0ae7a7839a44c922aad9da8c0893e4e6bf5090b5285097e531ea414c53d57e632322f4d5989f27aa0d520d58cc248c91950b34f55584659acb11a3d552a11064b67280b142f4a9315064b49d9c8c529602b9518295aaf114a27ed5858cf18a31a966b012765053b629532333b0a64cd233190651cfd2d9ac546794a33ca59abd4858a922a9a9c5016689cdb5157abe55a8704cb149cb54829539aa947aa0a858c16a9f42a73552ab44c8d58a91252b347e0ada09ab310ad9ac547a9154955af929a356624149ac054a405f34f0a39f8a39693f217312947abe53b3909d629aa85841bd5f289438a312d6a99b3115af915b15738468f57cccc7aa0a85c4c19aa910ead298f941535418b90f2455821d65aad39d4d9e9b)
(br 101
(k 8 15 0x2a44e99a711527d2722bdcaa1133849fec5123455722458a45411aaf5cbb460be6721fe84a5ac52949d14acd80857b05ca6515e3b57266901162d5202cd3b439972e53f9393951a1d2d54155248cc13945348d33556f962d3c42484be58a3fca527462c25aa2350b3542355f353e5ca15257be59a444455733528b0b76a24828ff217096a9da173350e689a35cabf18a424a56a854e5aa5082b052322a39ced5e8d7280cf3939676a513e2be7272ae5da2bc48aac488672be7287a3448d1541ac49ca959b19096b566249646355198a81e677191464f8792750eb912388a2a8584690f3b8cabdda27c1cd321cd1aaf2160a38ccec455473146a9443c4dca42c3162b3b11539abc21491315565790342cc543b344cd0343c4c4e5358a95396bfdf2ad)
(br 81
(br 156
(k 9 16 0xc50a1255fe9889a9d5720eaa92543a9fe0e6439947598a85aa0754790e45502b95298b2d1310ff7ca85193a5aa284e918652c65ca62a3426e027498a26a3d94b213e4a6a8230cb99a9f252c05ca9d0859edaa494e57c8f92b2a6c2c494958a8958cced4a4944693e43c542428d72a2b455783dac44648e4d9a6a55c94d13a96be452a02405f2e507c94f5f5566630446b943db4e97157fab4578e5618488eac3748d33049d8d392869cc52aa510b29d25a2abd5a224789c410e65a098673a6c96aa45693626ccb0b26a8a9ca2047b4a86752c6572ed1e288a028c8889db312f857bc419e32ed44842d5af14054a1c491276a92b22a5350e319316773f092a593f33cb446abe2a1062c31538852cb602ad315f2cd1da3b62a19c19e9a85b245693f46cd485b542bca934e2a5054d1ab3b8ca16ed44876d050b10b9fcd46a87fab51a64d35293d85493b69c5433a6a394ed9dc645054d4a94d5cbfc1950e4c49abc4eb0b52856a6ca911a72b142b6be21cc34ec0c284ea52d3f43c2df2f5)
(k 9 16 0x18a71c544851556bb45095a40536404ff8588d2e58ae51e281a122028904fcfc46b9662ad3162a31445d0b98ab65a0e532632325ea8091940512a71caa12aa80b144fdea44878cdd4a7c8ff8a8ff80ab6c246472a243fe0272a84c52327c9198a843b341e666ff80ab42c6aa112cd6489ac0c3dcb55af5a6b54295e281834e7f418a876a0ab90a0c552328b344e99b0918a315c69f0ed3e60648cf98aab6aa45426d3b56a94af30c2be2a78b3433537090d31ec895699af5649313d4ad9eb0b1a65c941989eb150bd3994d8ac25ca0adadd04b9d344fe6a8593f4ddac42e9b45424ad8f9a5a675980c945c98a4d41eec2989e3452631556866c94951fe5788766ab59217ab92b4c513b56bc462c242e5da2e57a13752d1aaf4fcd35698b15aa8cd19a56c56031109d829aa465da213314553f7a89d2358a4c44468aed222226422e607352424fcf6f51ea2768d57c5413b3fe32d50f54ee32ed449822b2a6cee2b7f568c522a514ff3165a4ec144e8ff56b54a698291952629234c66abd8082357a588b99197c4d53e4d456d34e6919ec84a6a6aa24a6919a09199488d82b04a6a0a9ac55cae9))
(br 71
(br 116
(k 8 14 0x4a9019281731199a06ad26681c066abd15e4cd035c90361bb49a986849114d50930e7ea68b1136ad089438d34daa662d513e1734d3d8b94259e34c96c045ca129f60c1489a628c91328b19948b9203451019fc4d319a9134242e69a849ec4b54561a26c182b945493e2e4a927d1a4153572889aa5aa13626d1ab92bc609a6c376888a6a4dcc446a32235a73b26b1356c541399dc666a2b65282846962e58b87b09f20a8ba34daa1081c64f6ad206b1a68464d36a91aad2a4849ca2fac66253469bb62a27c9aa3446ab49aac59ef5)
(k 9 17 0xf9050a96021019ac4df2e51a67c869cee3234e62ed10e969924d53b8c8202877c994c94d8ed202f9549310e64da2657984b1469a71513e1134d8a109539ceda6a5a09354691385883143131522bd1aa77cbd41a6ad2e5da4fd334b482a03454c5ca22e7cab4a0a524c4b9a6b941ccaf4693669972ed9cb04649627a94172a0a1ea2c4bd899e33f2270f101546a7031f23d8f53987ad7cc7339a93f21f5f26615ae340c7a9cea67b105a5b0c56a0a76a7ce70e5509394e8a13254a405030ae945599cc4d5af94d8ed26b313d476a0a9f1da7aac49882eab62614339325eaf9548e30f93d65a849cc61c3c7a872bd5874b8584555e990ad43ebea513252c2c57972848ad325ea7b2a63b4f5afb0c52a12618a094278cd4c93b5057aa7da7250c934d522267aac57e3d48334c9a9a69c9127ac4c194f54667e396962333942464c55a6c35392d26acd0cd8c8a97aa240fe39bd65a699caa53043d51a21cc34e8f596be5421ccd30e669c044ee66818954052d12a80b94e612a929cc39ceda6a511540d017cb349993b5350b698613e606f50f14067e26b01448f1394d3529414d62a092aa67e8a8318b73f394a0a7672877cc4d5ad515e8484e97ac9406261828aa62bd1522be2acd718406726515e61a25195388aaf4cd1066193133cc118e66ed5c84feaa4ce8aed226d50d39fa1e2bc69ae4a9af6514c1afa6e67251357c99ecd19a4d89b608e3578af69c555b11))
(br 61
(k 9 16 0x728e54550157d1434ddb311ca395a6ff0c93e6667189f54475699293e606f504057a9b9891540e122469b42c85abc0e70b2a50e1da918793995181d4d6b0f14552a7cd7d37310649f29b81a16f556c943fc829dab94f8b912246ab55e2550131498a02ad1ca82899db5dab922a4a5ca2e5db390eda28bd216ed98a13254db04099b8d3ab982898a6ca729e829058c89b4aa8ab95e93110f4e69e98a8a26c82c6666b9769251a715085d15da4cc2a50e4cd37459284db04d38aae424669ae5014968aaf26669bfd5a11a9b29c4ed3c99bfd0962c447a83e606f5135999a6ff568314e669a7d7e096be49693b3f7aaa420e96398954950199951495a622a75266f97f93334c929257cc0deaad4d8a58f9424f599a6c41a66ff13f848a8a6a8ccfc455ff4b72b0d4ed50a908d5cab50e26a82bd441bfc40e6a3b482a75524158ab94f823666ff09aa35cac35382f49d80a7220b4b4cdcaa727e969a67f89693ad524a9aaf662415eaa929a729ea101a7a47054e8f50e70546887a736d769314fc80d3c98a9a7312d809cb235eae44ccd340e6a3b4bda28ed26b153944a94e80b56624cdfe23481b5469bb5eaad4d82f4e25ca6c2460a328ad3c91b3330c728e5468f54e84cd14f556b4d5ee9)
(br 51
(br 116
(k 8 14 0x80972ad1cea9069a04874a93234c4393273a9872a0a8a9fe84935505397a9cd1aaf11a1ca9ca35a62353b3fd06a71ce4fce7348739aaa913948ca2ad438ed27ebd2468aab4569ab4d4c8454edaea46a0a9b6f2829aa9b670da44983531a75f46a6c11a9b7181e537538183c86b26d1b53398afcc50926a82bd5a69f1a60693ca5482a6a3ca34e633cc51ea60ab5561fead1065589da0c7fce51af50c6895393917a40d3936cc439d3227eb927ea6ab51b151521073f5ea245e90546b053611aad26c235059f89da7e8d8ab8c82c0c1eaad3cb4d3f7f)
(k 9 17 0x19aa92bc418c6549a627d36a710e578bd4dafc4494a425f2c50bd315fe6684551a9b29d722f453b345ec045ea245e9da66a548a909335f2c54cc44a095f59e462f43c53666a64da2650b27d9e103a0a1cbd15e43b2457a651231427e0639a469b0f1505364d5414ed3ed3528a54c490a8285bd49fc4c535417aa27037c84d891a629b4391267bb4728838a9013c4da678af44a6466a2a11238d0343a7deac90acbb47ad062a1dab92bc1cd5e43bd5120612466af567a34898e62771926cc51e28d99a0611a9b0f142a7da6a51921c51a1c681bd4ff4f863538489c48d10ec5558ff2ac87418899c77b13b919cc92cccafc0d36f99c83fdf2c528acd2aa1728933e8aed2428792344e7e2e47cabc369f29b99c9420d362a49b2355e0d29b27c579728d69c5622ad09512a2e4ad469cd5e15e7fab4234e6b94f846ab47f94ac5558314ad7caac991f2a51f23fe2a828ff4c5ca4c4b94145cbb6223144cb945cbb6728d15a0f226505469cdca76a7d36c114a245f226696a72f94fd523e480a949f09ca6e26276127aaad8a206ab5f873083438f52024aa94e6ab27640dea14a7c9cdfe9f141ae89f1cea6a69139193329a21e83154fd23369414b441ce53f26e92a0289ccc89c0df20f2f10f30152a6d5a20c2b4e58aa729fc4c224c7331334e66226e2a52b4d4ed5))
(k 9 13 0x794fc62863136e3109395c67314e4db0e4a991564da067189b318f54b452a22791363d53171b94e6ad20671872a9cc625a84a06ab1ca7aa129f3989f29c9f89f96aa58622a98b8c729da5eb0c4b509679c6734dba4394ed6195638c529da5eb0c968e54b51598a12719cd36c10ab6287cb1420ea63354262869cfd3310939d4d37254c8535caa1156c560839aac9f21221c7355b140e709456a69f8ab2a4bd27f355344f88943d4e669b6a83c9827309515299a9abc6a93320e824452520ea61a68520e724cc5299e295835339a6c08ad4d069b988529cdea34d337fa7cad889c3ea61397ca222dc4e7e273415342887fbe6026acd49f851a98d53cc466687568af2fc3a4c172a0a6aa842fca14c889986a16a8951eaa1748af21c3e59a7a9cc6356cd4264c10e6ad4fc2c8884f90eaf5684fbd4f92b5aa4548ac4d3120af574aa40f528309a99cd561828acb5091aaf54fb142a4a1618cf30460d048ab542b4ea4cbe6f61ea2249f98a0c609d2c3a583d496cc55a314ad8891515a5ecc4cf74896a121462a9f6a92d22b31425835339a6ed653)))))))
(br 135
(br 113
(k 8 12 0x79cd4e51154a9015290d45539495822f6221119690d94d3dfac311585a6a2c4a522a78a6430cb18ba3e4a29292cd5fa15a97456224442be67153f5e6cd09b9f8748a14c897569cc830d20fd829bb58295fb3f1725294f56ca40a54f9133f7ecd4998fda7c44f624aad1259faf43f5ca5eb0c4966a4cc80d3e22cd27229a7d2249fa17017e894a6b3f92a951e0f646aa4b124a8aa327ea94468e54fae5e7311823a4f3728f3304a56282c4e69712e50485d24e6a514a202a54bcfdfa26afd173113cd9b09)
(br 103
(k 8 11 0xce733cc5344c8cbfc7689f94c7b5ea6c6f84d906df3cd9aa10953989d3d87321a76a24276bd3b5e66fc65163b53e1da7b3044957a76ba48684ccf71166b7d36b90e61cd4a1cc9abcd9a1ed3e1cd5e14a6698c73099bcce6af14a66aacee29442b34a99cc264f6af27c44666872989dcd42e4919ac4c435158c8df3ce6a69bfc4c5f28c9facd4187327e3e6661cea653133435fe34d33989ec4369a85899949215443cd64a94b489c066a335317cb7d36ad)
(br 133
(k 7 13 0x8b26284a1c222b92b516ff2628a8c19c915335be31501465318890992a6c92a62295310954055a9889b2bd9a1ecdf23d734d958466227ea4a6fa6c0395370156d3656ff0df354fd52c26a6554aad345522237d3679196af058e9b015555aff4246697a285aa495153e55b31999cc7f93384b4c21c39a3daa7e84db0476a224dd4b92a3d72c3)
(br 153
(k 8 16 0x1353e44c5199d93118b55a0c544c6a253c5cd466b0d12d434f94a5ca7683d8d3314a6ff8a8bf07b14dfe66ab4c56a886a3412aff2e61a202ad2e4c18aa6c504c18a8318a54dbfe02c56f9092e4cd22a8d19ac565d34465aa29b354a42b4c594be61a2e49db146088b202af18ac17cab62a06343a1a8ca3c60ae5db3925a15ae518a3153644c78a1d5b159484ac65152e5dae909b98a1242466cfca59ac94769828a8cd808d5172ed455d24542e5bf2d628b907b9fb36320e666a544a95ad515219a5ea6c8daf9a7159889b42412a735590e37d362b4b1478f6cd92c4450909628d53b442556c5152508a97498b2da7862cecff1da66d24549a73119b254487fd552d07121e767fc544465a2a445b4e2b3111166c955a0ad8a9cc23cc632d3517a76d24e6a54c45062a505ca2966a1173b76ae49ac2632f3)
(k 9 14 0x4c5e6e535474a726a8e9768ad354e91125053156bce2a282cd44e4aa911623cc65354114a6aca4748cb14a8f6acec6ad4ce63b456af476a3465ac4548cd56942d5418d539498d2c394d525aa539cede719065a949dd4ce641a262bccd29452a249896219b316aa84948cda0ab5e6fd0bf439064ed3149456ce5162b4b91d24551a528a56a9f28747b4c19b4db198619735196464fd79cc69605f45856b7d2e6334c65a0e76404659e7310d55091319a8356be44d6064b531798ad2e43cea33141a3432cf39884b52abd33466986d5a694b1920622ca63e5e61295cb04f941b146198232c535288330e62fda7822cc19c84a626cb37cf396a634f18a3fc1ed36b99489b29b1909b94bf6634b1514a44694b21569363e49b3f443652294c196b169e3145f93729a485593e4dc541225c97d162e5064db046f8ad79a5c65a9632354609d29b29a106d52268d295962f4d56fc6441936fd09f1aaad294ced398ceede57)))))
(br 139
(br 159
(br 121
(k 7 11 0x46ab4b115a7a912a92ac8325a4e489a48ab18a8b20e9e5711598a5a2b4a918a66aac66972bda088f11e89152f50de4b53147ab51a17c9717266a267aa3d626b029a555e2a44bac5ea494a0bf47ea02cd1013f6267f90166b546a962f55087f99aab629fc589150bea35c88b40515669412828d2c5eae3)
(k 9 16 0x29cad38c34d0e34ce30fd2b5e31345857b4ed653053559067198a2bc52a2d722ac71a2c898ae719fe67a0d5a444fd1113a4ad89a461eae971d048a9194c62226a7aa2aad4e471b95d27ea343fd06d5066c94225e2d53f59245492a325d1aa897286524a8aa25199cb0d4e6710e14d563fc619ea9717e5095a870fe30c394fed553d8cc629c53bf4809cae90652fd0ead072ba4fd61d8cd61425f90b56a1c0e972b0c56bd5c6972263249c892b551544b9586a72d87f33c22586395157fa9d0617e44b545c95e7a99a2bccd7e87fac4d542de28aab45f857a9d0b569c60b142a84d51fe8aab5eac91fa2267fa9dab010fd455623f6162267fa9dab3945d0c2c4d667a1642e72809ca3b453b34b93d4873182c6322355b630d52c6c6f5418348f54693558a16fd11a538fd35616f126a78b2414ab1355fa416a23f617391fb012165891a234b1354c64182c54f5142cb6e58984062ac149458872ac5d2235434955af524acd7186aba46abc42964a1aaa77a8e33d62a05d53bd5fac91fa232a76a8d53f5d22949d335c7390d58c8894564a495c614e58c957217a46a9c9a9fa46ac5d2e561a3c1fa5692a629726f1727fa0e9e3d47a8f57ea8439632b91ca7ab14be1ca8a8ed9cae472a731917298a244395ead05ca251e394bef5858908d580a62928b99cb944e4e52f8e54bc64579fead0b1235ca162e54bbd43b4d5408c34c833b945f3fc454e54e4ceaf46a254e334669bc72a022f572162e5325ea32485963396697dc6a3))
(br 165
(k 8 14 0x15e7f19a7e9ea2e4cd256f5469aa23d86a742c3cc569eafd9a86a986f1928af32ce9187251ea3491af390d6c478f353d9a394f316256d3c569cabf7a94314ea314ef37fa5c2a4b929cfe2b4f51ea8b1eae547872bd57e0d339546b92b4bf12972a9dfe0e947b0cd328ca0847bd5623d51af357c545190b196519e68da28731caa30f34595e47a357205cb94bea30fd74a3d860e59484bb15199695c799fdfec105c98aa32b86a85f519965711632c6abccc6a77f8c13ccad07379b2ca757856c5461bf46183d5626aa2c9d232e531a9c3d4e63d5870b47829cc653ca74320a8a9fa92972809257aa3c7a87ea84f558bccfea50e614e5698c83a1839ae449562cd07ea0c735885c5627356bd51ecf)
(br 129
(k 7 11 0x2948cae6725355156856a3d7e11eb1678504cea728c8a9ea8fb7cec14a35552893d453531a887ea9531b1ab4a8931294f5b1a9d1f370a70ad4059a7ab8d1e0b935ab4c95f8a12e4ad3d59f430d6419314e5016583c9825f0c12fb8d462022c59f3515a809114059a768ad7acc51f4f)
(br 177
(k 9 15 0x98a3423d87250895397256c4446bcc0fca32f91e3fc2a51252a168f56844a3cff5397ed512556846ae5da14e630c32354e7199e8f668ad1fea76a846a3285b344788d34d4ed52325c95aed52852a9c29632f3123304de234a7578a77fa8c3a58629485b05721fd19236628f72ce414f39518ad23ce633ca914e48d1267bc45191e5f889304cf569ce8a2b56f0c52f823541579cc318e6ad478af53d154a15ea113919d4aa70a152a3d8626a8d057d0542c915653b54a507356b3dea2bc5495a8f28ca7141928f18ca0218a5f15a8f29e72a518a23244a8d4f230c656b3d9afd0c12b56233e6e2947ab3c76b0430c634c8e574863568fe8613a52ae452b14889d2a715e2359ead338c5172e3272609bc4486691a8953abc3069e53bfd4614eaf3fc2e5127193556b344494af579c844ad372b4bf3992b4dcce0ff418155aa46a84b919ac52f85c8c12958a5f71d3d462bd370da6084a9fd4a2bcf538c729aa669eaa1314bf4f798589ab5b0f5354c1296323d4d5988e9152295faad3d66f6f232548d515acd0e958b0d2e3c4f52a435c6430d42fd5287e9cc399867f1cae360d3c789ea2e4f51d2ad39b3d1f2d)
(k 9 15 0xfe67cec07f29e63390f353d16be28ae318689a3c294c10e5405fa8918291ab68a7aabc4495a7ab3e6e354f30294c38087ab94ad1ea668f357a26a35b33e6a1eb4594bf414ae57199f390b9314a57199e5347198651996971c739728b10a97a9b4254c59cb04718f53fa95e72da7dec14f45988465e745ad8a2bf41eafda2ca53102969b19988a6b96832105717d461c4d5464fd478d50e68d6582b49557b043d4c52f88d478c53fa95e72d1aa729a6334c32269a14256abc7e9a66297c8c9fa8f0c57e9fd4a15e489727f464d314a5cb158223d9e1ca6ad451934e6339a783d6434f11990a9c29ab119e8d90dfc44e5a8f2427eb2453451cb515749aa0be17e5a57a34d5659191472d7eb948a87195b2d1ab31a88cd11651ae4a5629fa1725f4c5a62acaf29c15e8d2c4a5458e6cb29e2c4a538cbe53a8c469aa52a3e33399d89691a62a8c28c62bcd9a1e68b17a58a8d720e52fa8cf37a9bc298a769b3c6988a872a2a7aa34fd44a9d46247392161bc7346b9596af2722267aab65a1aa9c9e72d5482b65a14cad9cc4c6aa72c3859137ea3e6f6f)))))
(br 127
(br 153
(k 9 16 0x39450d5af50a64d55f6f8f91f242cd33d8e51ec9733c53be686ad0992c5cac104eaad4253972628cf30453be55adf94c3482a1a1ea86ca54f568676a89a99dd235541101bbcd47282c5cb0d608f91624c8eb0d1823d44d9164bc35f34f56ca68617a46ab498a9c5398c6a9ea828b9262ad3061a9b6fc4c4c542538a55c8a09f2f51f219ca3528f6e55685184c51aa12b4c539880a6ca5136b942b9420233a6dcb39608c53d43db95d23a4cd13580b1425c9b56bd433cc1948bd17260a343c972c5a6c344054230460c058b056f8e53347a89f1ea8d5092b5cc15e7210ab0f9236c2a32c280b5480b7c225463d48955bcd8a2c4cd0cac108d4d85551b7c3291a2f457a35122828d7abcd7213e64a0211a6333b7c31880b150d4d86344b5453435469234c6bd448c5235eaf35394307298d4ed55f9551132827cb94a6a830129aa0dfec2d519254d4d46a821a653aa94e28c4591c729163248d51a9ebf392fe5393114e80d841886353d567e968ab25c6491a9b60b7c9aa822a45fd5f45b4e62116d3316aaf3262788395ab01a6a820992c4c957d163ac365258438ac4bbd05019a891304609c5010e25054d8091c3195619cd2a77cd0d5b151aa354bd152cd2fe021bea7868255534f4ac80af426e56d5748679133514d3d99ecd0754d91b0d07ba786691a7b95c15155c826d2e950734b91267cd44a8a9a28968f3619ab350d09544e5ad508bb088b1824b4d2f98087514ebfa2e63155684ba1a40446bce2a27d6f0bf3f96d0c4b53e4b513568df28ca69ee024a5e74f0ab298c139cad8b11)
(br 149
(k 7 13 0x5b88cfc88d2c444df3f856d8e167321a1ac9fa9c53c35aa0d62b4bd67c65d21ec67d8c3d92da1cfe2221a2b4ab2f4b1a9e334d4c453cfc4459a7a846d8e1acf6fa0c60835a1a85a8484a969fa9daa136bd1ac7f74b0c3950546952172cd41496b162212e6b33ca712e6788353d2e32f3)
(br 137
(k 8 14 0x45c54869ca5962a045ab5ea182e586ce4304b62f464c34ad45c565220c629295097e970bd19642d5aa5b2a222b4a530456aca58c56528b96dbc4a6724e62a968116ad6f9e62b4e515adf1062b51615a8b34d36d598c5472a1a4355a3e5ea98a33390c93ccb61cb510f38a9eb1945c8450d161424d97e7222b437281eab12fa2de72db7cec1427aa1a2e4ad72ca6724e4cb0a545b7e4215adf2866a9962b5016f9e6a509b22c7f9c92e0bd2ba2dbec11e66fb3e5b4f0e92b6420995395ad5989153941fdaa2b4d5b28d52e4c52b6232d116394b735a1883121468c623506a72f69b16250858b349abd4bd5c84692264ced0526a64af54e283151eb211aaa0aca85cb47a9398aa033556a2dbe4545095a62cb4a8c845587f45cd5e73f)
(k 9 15 0x5ea722f613631224f95a22c79b3d2c9c85bd16ad8acc44553e809ca29aa3b1829ab4e505f14d363dc0412a659dc2f6325f51d8eee1744cc353916c5f9422da7c50972554792955a8b30c15b71889325957a2e50115a5d27c568eecba6a8edf2d0ad15a72ae5362849c9cab925a5be2a9cab5166189cbd51515a5cb94388f925e5a8ac347a9924b515569cb6751ca40b988cb472ca53622a608cd88ae4354a521cbd8ca2a94ab51617211647569eda6354b90c12fa6d8611109556c565a94d9c225392b9294b4ce9b17239652314e5908e52e62a314bd8c85cce5297a97d473f25a658cf30456be67217e6590d4c52a255723cd8a25498b54c556dbc4a8ad9aa1b298885cd0c9fd54628c1869435f8cb37cf37a845bd50d06d1c5a75556ca43ce9614ea308d354aeab5162b50611a7135547430b92b672d3b788334c4e54ea311256bce7f318a8338716f8ad659cc568f51528922aad65a0c9a8e54d860d3d8a22b490c934cc54ea3146d322a448a911ab17a91598bce421226492d26b3956a2c295164b94f6319256a72b19be1525594a58a441ab39adab5967305497ae93548aa5a90a7e226c6ad338f52b456b54669aa89455968315a6ab4cb3862a7c456e2294bd53642ad11a588ad6a8f552ce6de1399fa129722464a731553a8c355e2848294d653c1433ca5468b12955af59084595acf0b929aad90dbc425465bd16a78a96f96bce333b))))
(br 155
(br 103
(k 8 14 0x111172c13f43f6264a50b4466627da6ad11509b8684d93eb92b623633984b98c2b55e6b172569cc348734f89f88a6da61827ac5426aad7ec4c888f94d8f54fb4ca76b19a33572226418a69b4c9137e88aae5824551374889ba5ea1ac830b13e50d456627a9298998c4d92942c3cc450e5356d0c5c8568e669c95ea3043d653393f45c99b25869251d42a65a3b5e2b91f258b36220d34dcc44d95aa2a762b5a6b93343f5623e47ccb55a2b5a6f58a818d5b292522b5f3394444d62a828b17aba42d9a6fd89a3c929ea3e4829f2cd1423e55af511ab986839ab44595acd26ab912998a769b14a588ad7cbd62a106cd1624fae6222529aab45491a588b926aad31a3c1e49d5447e9eab126a8d31a9c3485b46a0c414d246a6e26df046c857210ea93f476962414ed4fae6222a5352229abf626f3)
(br 133
(k 8 13 0x253394548acc44a6728abd44da2634c4e9625c95a531cdeb331fa264752e4c30bd989055295960c4e5a1cab9050ceb3189ab4568b12b69af58a85c91556c4c648fd0e71556cc430cdef594dbc28586186a12e4ad438c5284b92b5162e4fd354c14d8c317266a6205c942871d673297a97d4644c438e5454298872daf626ad2528a915608ed416722f4ed88ae415b4d8a8a334cc394bd51f3f1da8890e22b3fa6a0a172c1445250ed88a4b596181d5dab91155c98689266529327e9829b38c4392338c7345536ad98810ead32ee22c4ada6c5482c95ea9f1420ad51997234959a24aa332d431828a8b915588a2aad222a187765c36476f056c55827e8519a6ad88cfe8a246fd136c132c4ca2a9497a69ab62634c948e592a8c0ea43ce62a9287ca1ca594ab41926d1a6a594bf4272a54554639b2deaaf)
(br 113
(k 7 11 0x4d41434fab5eaf9304929e611a28a8b1cd3eb991c14394c15184594e415465f1fa609469b0a97489b60b0e7e172a320ae91ea9dab47abf53e3a42b4e95489aa82897e8a1ab51b453d55f151e617ab93354625aad30c369128298a28c8d8aae53e1728d27460a2abd3f4cd0a1a2c734c8794f9153f4a9438fd28b1546ab55f11)
(br 83
(k 8 14 0x4ec799d26fd14929da32dea2e4a533427df2f56f8c30f59ca8ccb1eaf30c54059a3348d295eadf82c8448cf9518d3099262d54d95b4332d3e4e4fd1f3250fd7aca51e1fb35196515fb2324af95792917ab90d5919f2cd252f56fc34354fd4f9be3f469925235f228c28d1aad91d155e5153f24220479a34df1be9fa2c8c37d7a46cc5722bc8f20a9f61822c459e646af14641cfc9592b91b7d9b1122294923579114d45ea3e7e3f42a299869fb3126a7ac85bf1315a7aa6a7e841cecf54f856c8d313d4a9a6d3b0ad5ea0b136f9331372315a448df28d37311f294bd4929d22229aa249b988e97ab0c4d5056fc4e7e13630e6b3127f13065be58af57287aa8c26cc33d47acecce9f14a4edea2948d5c8894ac94bd5868f698c310246a8c339461ad1ed3186235961ea8d519bd5f15)
(br 53
(k 9 14 0xe93043e53ecb0f966856be5eadf0a97a94a27d723144699aa16f813ef55498af9658a12e4c560c144066a3f479cfc9c9bec18289fbcc9fcd450d5a659e6f9908f30d52b5f27ea3c6a8fd5eb7e6212ef5305311427a98a23caf56be653131fa1869fb58ad2be860f958982a1182b91fa405314b5039a897306524b5337cab51e2bc5895ef513e57ab5960ad6a9cf291ea334f556be5bf0d15e2f44fb0c44abdd22ac55b358a24a8f20699a7d1308747b344fd12609257cabd5a0c5969da9285ec94ed44cfc0ea9b17a892b51e6f86fc34ed4fcc44d9862b51a20a8d0df3ce9ec54fb0573111522a4a52bd96628a90d347a949f5c89530cc513eb995869aa4a51114ed3eb91d265abd1237c23e226088d6fae5362a53513f113349aa6669abc819a61a475234df27ce627ca1cfd0e14a438e73a91a8f26a9f252df4dcc4b794d2e35d81cec3e5354a51e21d5e1173512f296fc4d5a3a434e82ad32c9f8fd2b4cb578a515a529a4c31fab1479bf291be2c4a92bd9623ccb13e9fd0c1234d4ed1adf56be5eb15)
(k 9 14 0x2a5ea1e6f5508c15cc84569ea9a8a19bf21469254e5a632cad246cd3d5fb0d0b161857a25964d45e94ad35c8b12a4b97a8579cc2bdfb2313f4395f4327657b4d5b150ad7685055af97a8f332cc52e42953e18af99c854a84b979bd44dc8e0a4c4272b960a9b0507c9aa9b98856b54b11225888f1bc62a869ca1d5af97aca4928c5658b96fc8e1a26c56a2c4e4dfa0a0ab919632ca0ab51a4d9a6af1a6a186aa6e53310d3568df31462b2c3168223702ad7c8d313669adaaf0af9c9ca648f956a1e52f58a8928ea7ca3c7c8ea9f03ac54c111a8956abc17d4617c46b7d3622c73578ed2f4b11daa2a0a2b62a8d479151b4405365197ca29458aa250e0ad0ce3abb536790be3391623c7997ce68d4fae45488b21c3a90e23cdf46a6d7208f3a8f94c90e9b0e61449743aa55a1465f146df62b36220ad7a8cb37cad8aa0b410c132d5e3d4e91a73950d1e6fca4435055c98a4b54556c462733))))))
(br 159
(br 137
(br 121
(k 6 12 0x2b4ab5ec0dead23cd60fd4852d4d48356a5c549117e8529728d9aa3d9e2c4c50ca3f5127aa84fe5b15a7a888cb58a284a52c4469f288a829aab4d62c4c508d3f4c2788b166a84fe8b)
(br 111
(k 8 13 0xa120a6497a46aa448ac433e6aad15a276ad46848ab57a9709158939232c90a267ab51aa709ab3c504d58095b33478c502eccc47b3e6aad4b8910799aab49288d2463256912c926b015398c5399e8580ea4690e319aab49a9356aa0b010ad31b26669b20a444ae11a5eae42457a46ab4122ad9aac4d61558ac8c14aad15ac9bbcd446922454fd26a8d2c55a464fd64cec31a6a495194453564af480a73055384159241602a122a6697ab9029a94d543932141aa871236c31514afd5eab6168b0ad1d4994145395abd458a919e33e6aad17a2f48d67a9cb683)
(k 9 13 0x3947ca0ac118a5e99b110a1989393964ad526afd08322cae2acde294d533c6ac2d110cf9c8a9d6d3333e4af943ab47284db958233622314bf2469da9daa1f46aa0a7a9059c8a72bdca8d1aa88a0a9d748cf264ab22c6794c835687ca0ac10a96299b110ab6297ed51255f98afd15e26d7230c8d354cf54ba4355163588ab5666889110ae57ce421cde57c95f20a6878599eadbf99c2b4d621cb622456d95362c4c910ed52645955abd4582fd8ac10bf98b5498a4a4951567ab5f221cab1aa3f99e9b0b13e4d53f8ab15abd538ad21c56a64bd85a2c22c87858fd355153a4fe20256af54e5b918a72f4ad334fd15a17b0174cb45456556c962226c7e9d2569ac18d2e225362b50f33056afd0e0a62bab55e24501324ad1fa2c404fe22a80af4995386aa1c992f4ad8596e6b432623d49d39450552ad9289c9fb2d27264c960a15a80cb46495b25888e92e45897a6b274c91d2319a6871fc2f51223472af6324e8ad46489649eaa71d21f2873d55a64aef330ad7487e9d2f5588ad7cb3e6a0b64b53529ab47a92d5088acc478cb55ad515b1115a2b662fd0fd98a325c9ea2642db3c21cb6530ead356ce6168f)))
(br 133
(k 9 15 0xad17e8b1013da6c2b51622cbe2fc3b53e4e8bd335156fae422e86294f9668d54444f912294d545673439887687b9a93994a2b437aab50e2033115af514a334c1445725e89f56a2c2e50166a13232ca4f9824ace52b5016a8b940622334668876acc5bf334d94c22a9f4d8f51171557894bd67212ee50ad4d95f15608af3d45ecc480c8c988b1295eb297eb8c7e95a5c847ab4b99883dabc2b652fd15ad57ab4c948c58483791c8f5c8f5284528e233602ad15a37d4a44ae45684496d728f4393919c22d724a4bd5691c21d2d4a4b68f578672727b2023db7c404b929a3d3617a76a0272ae45c88aa42b9aa92180888a72911aa5297b0132632cd0cd3f5c62f49cbb57331043ce62a324fd4e652f52fa8c14b153947abf51e0be7e92b6abd53608d4b62a8c929525fae34a8c10be47b549488f95bf5423b476c44455da26c9ca2aa372b0572c3)
(br 145
(k 9 13 0xa749462d24508f337d8b0505f51c64799252728ac64495192b62aa7518951114655aa70a93c6322fca72b62b25a2abc22a82aa4fe508fd22a82ba48ac95c64947e97ae91aa325fa5ec64415d35953b0c729da608ed519be2a44ce4abd0a913e99b7e5ac5051ccd520a979c95e2ed888c13a43fa22214a9749eca319e2bc54a7dc6f38287291ae928c27c8d4d4c57985398dbe29265465473b0ed74a2210688a35be5de5631442a35e7458aae479879d24a762890bcd725464a31433d5a79a56b918a3254e33d5b2588853ab495ae4418a1be54e1bea762851bcc46b7d73551aa11ab910ec579d24b3abe4468b258a8a91e6c53f482871d0c7995ac58a9117ed644b4fd88d3e0222c679c658d4e6729a2b666718bd354ed5154e7b1114966653a8c588b9324ad9999e267634ed4edf8cb341ab19a69017e91914e3f451a6e532517a6ac06ba22c5396c7197e4054e7b28c509c6f34b852b8c609d29b09b235d215e8d798bd51ae4519361fd0ec513626c88a4aaf3d8e322e86bf2226a8aaa35d251a9e2a3245c98b113f4d519253a8c5898a2bccf5c84c8e2af71bcd9a334c524a27d72cf24a1c444a34fd316aa20e5658d3b8ca9dbf09)
(br 149
(k 8 12 0x62972c13cc41a821e666c9492cce0a25c79b7e53092664cdda4ce0a9d8719875f1a63a45794afd71cee53190b17a99a34c1edea8d578f31d2c30e94669b451d279c260a1cee334c355a69b1929cb0e520f52e506f311ee30f33f8cf4787f4d906d39dc5434e2a7e874a4a56b4d5e1aa5eba4c58484793e4dccc4e91a2a4c52353e47bcc33de6414edb1a0c47b4d7233d3311e23d7262bcc596c68366882aa4bd2e498a9d8711)
(k 9 15 0x4059a7ab7c7a972f31927999a142f37ac944d8f34698a3a4f34b8468e2a111ab90e326d924d4c579c959b0909f5c9c656856be4f37a8235e6b933479bd4be5549a98adf15a112a372ba47a8f54a912112a327d8a22c32912a311a9f5c8a09b423eb6bfcc55af313e18d1e194c951879a2ca36998b259d8404f366909335127ab14378ca3cdea3cca344ae43a552bf1462fc8f19a7a97434a24c619b353143c5414c4a2a929ab50e4252920274cd4a18ad26ae5748b92b4f579a34929012b5d21ede6a915a395012b5d2276611b64ad3578e9404989ca2b5932921228692ab5eaf91d2a4c146f851b94ad748e53264b3b4dc54749be3a5da192a0b34425cae90d56493e192f5336a725828e720345334589212c4f6f5064962ad7a99b25037b259ad52122b5eae917a2349f19ead7a8b8d3c5d1aaad29ec966b7e6a1ea76ba4829eadf10e989353b4d5a78a52c45890e3dd3c4a90e5d7aab41aaad7ab242b6ba8a90ae594831a3c27c9a538bea30454cd58b249f47873b248922a9f51c947688aabc58bd55a72ba4378be112ad08966b24c6df9dc6423480a75aa28296c057a495155687995ae946456c044547695aa9a2c955e1e6e949492b161224a8cb244da33010872ae022ade6c50a71c6628c9158086d08e2e9ee4aad669610cda2cc482c64629469f29e33515b0843d16324566234d6392ab410f2d6283dd3e0a1957a21d9b0126220a7134cf228c57a2c389a662a1cca22b6113f3146bcd7311)))))
(k 9 15 0x1ea2b4e25cc844c61a1730d42652424cd2e62215d11798569728c8f594a22831722c5ea88bcd9f2b19a15a797a8f5829350ad315ea1ecbd5cca61a19a1cccd3c87967cd4284a92c467ab5ea5cca6323548098acd09f3c84d9e53a46846a3ca35e833d3679668c162ae6233310d3143f61aad15acb668669faa11e6c519a7e98a832de2c462a94fe951fa62b2e124644ad8a1e59b1104fcb58a4d59b09062a7e225e88b15a7320d1b0d5cc8c999351172d13664ccc4e106a908d4a4d6ad225232950e0d53f562234fd56a2c4352d45b04234bd56a5c3f480cd462ca516a52b896aa494ab49aa5a4bac44a53556a0c414d246a6d9f131f214b196090914ac18a892be5153f860c95157181bf0d98a2a7f38e5615a62c5427292ced1f191398c9199282b54a64c668aaf03b5473914b2520ac137e3249476cc622b920a8c8af8a895314b912547ab622cd13a4551a1d28f2fd7a66c266603795afd51c8c3f511958f925296b045e852b1516df8985c95a7b15e15f017ea8c5097e6295a21aa35cb7e4657262304df90a562523065a8f12e4b50560b7e266b18211f1195896c444b602fd91b8c748c13a482b7e423e5291aa74a3c80a0adf89857c05290295463dcd55b391ca82b048493b17c8f5299ad50ed4891356ba46a99a82b7e323a489202bf0c1829da66a5466ab466b144c59a12a8711a549d5da18a4693a7b28e0ab988cce9ee7))))))))
(br 115
(br 111
(br 100
(k 8 14 0xfd43452b143562a529157fab46691521a42e2aff1238689ba768b8a90d7cb348083aa2c798aa955aa324a24a91c2448e8b197e89a84c97e8b233e61a24afd4043fd129198319272919f30d24a22c94a4d824ec86cd6031556abc7e85ec8e3248e1a2f48d2b62a4051914652c56762b4458795ac348688b8ab548aa96620d598c44152369173f6ac644ad1f127374793f22dab150999ba46264bd97c359a334c5355012430d11657c562613d62c449fc64569315a9aa90c348093b4fd364cd8a1473b8cc55fe24a9d24a8ab34a519a7e925465aab111a7e85187d458da8125632bd84a9c465fa8aa1a3553643448937158980e74591bf45e9290eb4556c542f47b454f9a289393c355e0a1c8d3b0d13a24a9d91bf49283e92a8b2754ebd09d9292a44d2353b5612bf)
(br 128
(k 8 12 0x4d489ab4a508cd144d9132631f3fd74233359fa349a946ad1312ce7284c35aab909d868f956859abd097e88ac4e0a27e97bf4276668ac4c979254ec24988639fae5aabf024d5aa58a83451aff25a0a639ccc5fa4d1aaf12147d1a85a960a23255ae45cafcb36ab0439873598a2b0422e2aa7242294913049d9ca5ab38993b2944e8da52896c453b60a7c289113aa2635676b35c82e4c188cb482c844ed5b1513b15b338aa9dfec5)
(br 86
(k 8 12 0x4a44a5455792d7faf4f91622bd7a2f6522bcc52f4cd85bf45f9515c92e51449c53946b991d4455966519514b52e45cc57a1673919a48e4f5125e85848d464e42e5b316a87922c3f69e2bca393c8c44d7a97139898af2464eb39485ac9cbf071968af93b35f30d17a6890b235821195eca45ecdc608d562a9676988a70c147ccd1f15f3789830556a51467ca4426493948d186abe4e08f2ae82a5022cdb4114e9bcd556b116155a1a47d362ae4ef91359888b272ac9b43ccd5621b682d56681ac9b29e2629d473b26a62cdc499472727a988c5aa87533460be6c29cccdff15)
(br 149
(k 8 11 0x17efd04aa4a16695a2abd7a4a4d53145155ebd1aacd7ec640d5558d598cb5720b99693253b15fe13f46962630ff62a64264952e4e6af096a673568972ab66c442acbd6686aae44c89b4b5aab514ebd9884f94eb91325eabe4614ecd2fdf22e49115ea759c344d5662be9fad5363049d8b393b4429e76c55284a966c11362ad2a52b442ce4e2cca7254d1a2af55e2a6f944420ea7350e6af06ad8cc641a9d9b15)
(k 9 18 0x152a50454aecd2ada259845c4c8abfc8aa1a47d2324644cfe32cd53af44d9234fcfa5293f7f8a52659a29566c51053561255893b454ac117a1418f91f9f8a329e46d58483e91a28e5ad588853c8c9aace1ab9262314b9948d117a49d235cb549197afd8484d5a274c9e0a2e4c588885af42e68acd1455e98afd0ab99c163209b53b14628c52bb442c2bd94895314bd336824cd23a2c645f99a2acb32fd7b318a8a2a6b232528acdc2e5565797e59c9e1a444bd33448d7213548d1ab984b5440d8a8f83055657b44c5156bf1268face4e1fec518a60a341573f2ccc1a78e62ad12bd336330509929ca56299a464bf0ab2fe4e85b4415d66c55ec541ab3148c559ab275f859c9d8afd1239a9159ba5e2e4bf126b393c36aa9114a24f0d0ff389374dc556a42c88c3493a464cc91cb62248e1ad55c86884a906d152c5493a4a8aa2225ab98cb542355e849197f8a51cc9ea84558e69ea5ad1126b393c15820e66ac548ca1a26e6ac544ec154b2721a2671926c90a6696d3e22b905ccfcc188829cb988a0b3f20ac1909274ee324cc82cdd3b8abfd8a9f1354894a44496c549ba4e26c9d2bceb0d5a84693b0d098a6e5a11248cc444936b386b557214a7cc9452c545794a2bc9ea954259c145cb55820ce58899444f9145888f98689b8a9d55ed11aa4643a9233148e22b966849e0aa522286ae45c84dac683668465228b27626a7082a7482bf50d4891513b05529111230d5cacd8b39)))))
(br 129
(br 95
(k 8 13 0x49c55b04465115c8495ab351256aca489848e9192991221ac9321d72ad988ad7c82e4d69f24d834313248912246627c8f93052626ce619272c25164347e9326ac047e9aac9394ff2f1da1d5353f5255e90d3b4fd494da45d2f7293b24b1345e2a49472cbdf21ab091da4690535632b960a3c2b492ae47f9d8911570921223292a7d72c19980ed2830560ae4d69f1fa7c846ae4829fa9160aae4e17a9b1da7e9caa92b65e17a9b1fa74a22c30c12f488a4a9d55c2443876a0a6b4f8d54dae67e67)
(k 9 14 0x17ae93545cb044b8629725f33cfc08ad7d8a679d8fd3564e334c52e68619ac5129495aab99f9fc24aa521a92a2ea7cc47ea4a8ba6f155e87296f338ff315c9193f48ca948c8e53b49eb960a3c648aabf5056083961a56b244fdc6bd4d8e31fc39662276fd465828f528689c680b0426c8f80af443542c98488ab8cb5111455c6c90ee3791e4947c9bc8f49915445c6ad668891195291960a3c3b49d9ca02729fd72a31469f9170cf374781f29d27897a6ea533a3cd61bc2e4ce51cfc608d13152e304df2f076ae4ce19e0272a3d261299fa6c4bd4a8f1ca17c4467e2765e9b548fd3a54ac513f9c876a1b394065ed11019292f98a46495053b4e59fae4fec31d27e889a228adbc66987174783f62a88cc5190c93fc94648ad5c9194459a84d0c213254e8bd335c65c9092e464b0e527b21217b09649721f2ad222274e392b259a4e4669fac91319c88992b9586a39f8fd434cd22286b14275fa21a9962852cec5192e45cc51324a26e6b095ec0498a764c4f989ab4424a55e8ad5c8a521a84a253f0bd519fb3161b947e8cd17a9b30d464ec4ec4d5a13b25394fd435094cb265ea70a57e93b6a96a1aaa5568e92b48cb5452c9d8a11e35542569050d73b62a9450c2582246e92321c725147199f8a34ee46d50c5274ad929da49446c851982b05729f))
(br 147
(br 81
(k 8 14 0x1d2bd23e378fe74ae47ea0a1fd4a3b572c10575990d1d31571860bfcee20ac117a232fd45582e30e37e8fd41582b310d978ed74b44748e36aae6aa911191dcb894e0a274d55990522a16681829da4eba5a23b4e91db2520a2261a43632d55ca7c598fd15f0d27413a9182b04cd508304ee4a4e230506ed15e2cd230d6882253a0fe57a259b0520a688891d4d529632ed16644c35733922a8692524ac14a8a5354bd0578cbf41c4448e2b557c35661aa3567a928af49616356324d612fd0f94e95f0d50b2415e65274e37e8608c192bb4296c29ea4afd8b84aabcab3fc92ae45cb56324dc4dd82669c6fd12960ba44f895669821f2e357c962a1dc7cbfc989a22726f27ec627ea2551fe1bd7279192335f29d19210ebd325663d9257cabe1aad)
(br 87
(k 9 15 0x109394167554899272c344359224ce52f45861ac95984eb257e1d5c72517a504914a9252544e9c41ed023887b48af43890d48b25664ac91334398529cca614a7b59b254213a710e24aac41edca1ec7364a8422515a4a3286a457efd09528425471359093fb4446ae45084cce6498a68d5cce60a4648c8934aafc466ba4167aa11262460ab9728a125e9cb44b9768b32827c97a9528459cdcab1dab938e4a12a730e2ab2325e9054a52ab31ca64a6e55a52a11638c90b50656e37eb04295665c84a94a9abf51513338e3249616bd0939bac25cc165618238d86fd12961972ed0c32ccca2fcb34093a304b35cc15220e64aa94ed0934a97259c148aa0a76966d14fba499866a6486af4d621a5c852c650da1a266b24a7c8ed4a6323f5258accca64544c97b0d718971bc71857434e329a1c4c9224e8bd869ed660e3291da92a2b4124af92827cb34434e2c9097ace1a8a90d455f2d122a3aa2e2545c9d43ad854b94b0526ad)
(k 9 14 0x60cbc2e5826f1d2871fa6a8ff60aac212fd1ecde3949cb0410eb972b563e38e5eb313a84895525221fa82a45d22acb36a87ea44649053da4c3f5225ca4aab60afc22a2761282afc45592828672754ac57e8b313a76a0abf0ce4eb1482ae5d21d27e88ca2b493892a92afc91a2ac50b348e1286a0ab96a86292b1512b05053629a23553b8ca163160aa53fc829aa284957ea4b092826a9da47d7f10b269da4e9ee0ab960a7c2a4a514afd628c1688b11fe455c6a91c6a5748a530572354828d550b047f93a4149d3fd82d11aa3560a86b1450e0a7484350529a25aab94f852b142958afd0a5628e35cb5420a76ae4ce0d10c6b982a1363a1b05562e41622c50550c25fa274a110d50ae5aae5212c9182415d22ac89a870545448e863dc35aa284ab7ea457e7f1063f47fba5861d26a9fab31fae30fd5997c24d8224d8a59a7c6a8c374bfcce284ad0ee41b1438ca17e852b8dd2c33d85299ac52b41dcfe7f8fd71b0c609054358a9fa18e51132b89149ace5e97)))
(br 153
(br 81
(k 8 13 0x254af88a7cad1a2233157287f9dc8f22ae3344465aa579fea78090b4648aabcff56af45063285847c66761fa974549f17a6ac06123a4a12168890b8aab5fe46434616284e37e8bd396327311a4152585a326114a4692a3f5c66888ca1646d14ff56c555ec117a4252a44811b118abfc274bd809128cabd4e23284b945163230612fd5080b2a98893934c547ea3211f3b3fe2aa5222516320ca47d14ff8aabd5ac90bd488952251922a8cb8c84a85924648f8d59f9397f8713455f1510e1dca77f95e23e873fc3a9254d4e2af2893f25aff4bc455acd0f623d1f3fd1211260c147687b66c44e241429cf63b513115484e5826f20a9f1393053f37889102c1579054f91c4a5828f8589117a668ad20a6aa7c8e17aad539ec9a855395da414d566a2410ed54f833d0439af51ea50d54151f4e5ca56b0632b9)
(k 9 17 0x6895aff0fd528fd608fd445392b59a8f0c97f8ad125728a53fd5abd0fd849159d95f899fec947894a76c915a64b343fe0272af65ea7052c948cb54fd22a7fab59246476a22d111ead6098a9f11e92844a44b7c06221529110ac1978e94445393e4fcced53f43f525398e9444fda7a3c72cbe12217153a43e90b4d55a4559215a46c5603114bdfebf1094f8c1314f6478e314f091fa6a91156b367e40515105a1b042b4c553b5489a42e9031ab59a2b58250c7b0e62f99aab15a48a9d8b117f81f24eb14bd89ab4899fe5ec065e97038d7e4a2fc5a9dad12e4ad8884151ac12f439afdd21dab922aad1724a4e32517e4152960972232ad4057ae919a2d4ed5f8cd275a215c66a74538a6ff5684e9547120a8d2a456b3573110c9192cd13aad19aa7142bfa2bf4f6071438cee30fd2950e530e92b45515a5e9c4fd3351215a613354a19ae34b9ac5f9a27e9d244d1912e44c455a9320a8885e8ad669c4a74e8bf34489ab6521358c9d220aa9336233f5c88299b117f9ec344ad1da82ae5263d8929ca7690982a4c15b192a8e2469ecc23f4e34bb068620a72b044e582305d31325257e6a3267274866992a57e84a4e6fd252e5415831907c9c45290560c66bf251da9292e15acd7c846c149291aed09539bf583110324cd5490146c444148d60ba525182648c9a28ad66bf6be056b362274aa418293569a30b0e65e99266bf66f154784d57b01182688a94d55af90fd809cb091a25c8fd8092524aad64c4439572395822b59a2c490bb67608160b96523f48997238ab5010e6e55e87e9ca6697a60a3d2964c665eaf))
(br 159
(br 81
(k 9 16 0x13b38ca5414ed10545471a23094f95ab520225271a5c8fc14d54552220c9b9aa1fdc6952b54a1caa12b48ab8dfe4a43fa848a895829dad111a949fead08185acc7e89c95b0b8ab8d5ec12163562a47d4a29ce315a538c34524b155790b125136d580c7c356321154d89745632d580a9e124544555b0b22ae32428aa9dfebd1ca272e311a56b562a3544edaaad0fee3529150e55095a29c9b05932ab62b4557885939719114e54f157f8bd3f4d50bd354c28aa9c48d297ea84929aae384b242760a24b015e9052bad508cc9602bd8494342c6a95a42d19446aa4f08cb56c656905216bd809848594f4153a56905444815a901415195281fe229b42c40c65ab3920a7694a3a57a4642cceb116aaa65a14f2f494466528290b76b049aa2e47e0a23e85849234b5298581bd02ed1032d03aa1e3e1d4933788153aa4858cb55cab91125c8a11dab99c87f729151fc9c99272c7d363b4fd3247ea724564a4a49cae6324c484cbc84c9512e553b0c84884a32b938e4a7e91145491a628cbf52215e8929ca12328889b1c69d9c4838ab443d8969ee2220c751ee0ab99c88aa546ac643562a890d57ea844e5258ab8d921ec973e4559c6fd06f4d95e3e50e559fe7190b113350512450ea96ac555acd)
(k 9 15 0xc184a7c354e384afc419c624c6498ae34f871c257e671093355b1aa7eafdc63542f4fd354e35f8bd53c26467b12338d4f2f08aa16d55e883182e3528e3126354c17197c444e9908835ea9dfe166e903ebf566c1091c054e246fd4bd66bd848e32b438dfa17a836a83fcd538c555aa7668455d27ea234522274a56344969fac59c92f1197eb15cb291fa88a742fbfc19b3d46448b16221cb2922284a75fa1029174a9c3149a8b594c5446657057488ca13237eb8d86971da3456a3453a324d16690507554bb4cd5c9011cb0913e64a023b43ab35a311109334fe2f4cd4dc953217b010935c83da4d9b112162e632e5091a4b45334ca7f8cd17b2571c555a424255270510930a2a7f1861da4860ab9499c68d0b32b92330cd628253e52e54152671c64254ad1ca2e5da2e60b434988499c7b599c70b6087fa8b11485090ae5388499c7b85acc5ea0a14ad13062ae32561c70512a8abb522c374829e46a920256c5429e4610280a5c40c5566232a90ada2c55c6bd1664990971848d2b4668a2047524e52b324694b8d2e38c11a5eab4957185ea04409bd67458ab04808991ed4e454a722aad4252622a888931ee526520566c91262457e24465539423952a4ac49acca1256918711ee52a7408952853a12e54a731912b1571b0c325425692b22aad71b35faaf))
(k 9 15 0x3049b882a44ad8bba42a566344952b5820e2914047188f48a55862a5722e471ab59b1110d16a66b449198266ae62274c844f6562b46893556d1438ca356b366e22f3b18261cddd31521a2e5da0eaad26aa5146b58a850a32e509ba2ea7519670d2b59216a729da7f17251a3471c64414eda7c2d824150d4552321a8295222aa746cdc3947f4794f17618a70f626f1547b44b9119345378aa46a307b889f226ea326ee38aab59b39059b0ca92225290b609ce5630c23c52b2672b31422556612a50d1582738b93730ca90a58092a3fa1673918e310d9d92b2fc91ab68b17282a4a02a2894b8d82146a764cde2a15b17040a22e38acac4dd364354f2366bf449a1630c0a11ce9efd61a3e2e105a1a4ca710129e22c37f90924cb31fa19a918883aa761a84911434305fb172f60221aa772b0e5e42cad2424de2ae91663e47ccb5159bc449bc947b0b3868c18b849ab62a4145295b1574842d661d5f2828f966cb41fe93568ad66c5622066a4d3685cdc599871792a3c4264a30d2e4954a11e344fec307fc465a2e64284a4d83431ca20256cb6223e61a84cbd5e48415b3953c54272929fab324af986866be47eb06223f49f2bc53bfe2b3714e5c95b29e4a494bd808849ca971168487eca5cb311fab33e61a2e4fd21a5c9a3392b4928b38695ac9406232f13e5785cc869e18329485157fc2c324fe1a222ac9539fc305fa404c98a88972a3d86404529832d08f60b9572294649a256c559a3052118259cb4444e99aa171557c5c668f23e53a142c33fcb9608e9414f917b01968c3172b315a85b04305fef91f2a0cc5ca414d55546a8cd92b24304bd6ac042cdaae5848ad25a849ca9b1aa7f9caa98ac7d474b))))))
(br 147
(br 111
(br 83
(br 132
(k 8 12 0x2e4529293fd322e4ff468ff70b143d5625f9722948d6283ba8c636a8b9132c51263fd8a8d1ea7eac444923629235fb56aa911fe0f555a7470c35665c86aa4c428e14ea0c70932b362a7c2e4bd41935355672b12251956468b90f72911b15132b32523fc9d9ea94489232c31546b558a18b6129a2c5418ac65310895c9aa55c94294897f9573d5ebcc6aa1a264bd24a9d3144e946d5288388fa4a98c5858a832526aa1a9336862bfca68a39ec34d52569ea74f6284a0b14929946acac284c5948837f87f55cf54ac9)
(br 134
(k 8 11 0x29b2307b70a721aa7f1aa9198cd415ac9b2864a45ab29042a0cf64151227d291233559848d8c214912dd0e47510a3a68f91f329a1a9648c3269af9056a16ca7cca427d31a58e12e47ca444897283a6cd6c617a831f29127c146467cab6a27915a5545fd366a20d0a18c64a0cda192a324682a0c82a46634485c99aa2af49f0fac93d8b93349120a70a7c7d5985187d31b2431afdf29d0b94887ca4d5a087449f2a315f56e26225467b10544a2a7ca4d92af)
(k 9 14 0x4942b54192bc44e6462b45c9ab399a9e627279a742bd4aad94bd4648e19c82dce6464f5e6324bd17a6497e9d1922853ad59abf47a9fa5e8c9384f506791b35562b4bd0ce58885234ad70bd57214d7ab8491af5e2057a267acd16270bd5fe0572058afd1023cdfa56bd6521fb654f44e5474d10a54d447f9ea5c99a670930c68713d91a527b5490a5189ec8cb324ccf3f6ac64329567f8c9948f50ce7d234bd232324bd44bfc6497a66aac59859c66e224491b34ced5a88ff3147f956cd19a3151a315aa910d57aa3220448b558b391aa9f2c23564a3fca518a6aa44e10fa7089f35522679e89f1fe7b1525199ad58cb267e14a5eca47991964a04649e6ff578316822fdaa9127c6698b3918a224f91563da843db867a2864ac927a4957a1447b09f4889f355eab32958af34ec143254a7f9722527d3d44d51ab913d2f51246a956a2f4811ea52973411ea52972f142931668630cab313566a0d221acb318c62a0c8c8ad949294d4bd7885ebccb320e82851724c5aa9489e9eb417f9fc6a8b9244ad328ad648cd2e45caf506a32a95553494d0c1f329a19290b958d849abc69a15a4656162a444488356a945fbd45eae47fb3683633c8ab2e4b0bfc3fd7a4fa5620c9356a142c3233381f6ee8315a4198464906569e45990667b18d52c4225925698cc512a4f9c4789aa5ca34b6b517e1ab3146592354aad05610d6354b72312659a7d8a0cf7b16620c41aaccf6366a445c97a488d52c4bd5687f9ab192b5922445eab4c93ca8e7e0ad324bd51a1c588f3788c940bf4649022f4cd09390ab4d2232c906949ab68224d6227aa5172bd334f6550a343892b253d3d8bd334c9499c43c546232c93ccf6204f13fc5e9e65749a355f15)))
(br 89
(br 73
(k 8 14 0x115305092bc4094119af9558b53d4c518afd2f48cab6526a99c409e26aaf6434c1abed59a83368281434d5828d59792f0af4f57e522b4bf1aa70a7c5ea6e4644bcbd94d5537408ad294bd78838b35aa670f9a6883244ad9481c55ead5e8b5314d515ebd335e657b58789196aa54455096ac9424456abe2b379d96c244af949aa354a6be61a355190e19ac344e9aa2461b054f9292530903c8e2e12466a2b4d54be530d0d54fc16aa2526a8a8b564b09252789aa92c65e64344359a5fa750919a4887ca6a94a74c19b9de1f4b)
(k 9 15 0x1390f63787b338bd354ee8906f82a1a8795a992ee2f4de304cd7ca0c1527b338b13e486cbcee9113a385724d4f941460b861a6aa7c89a1a1c486ae53e2b470ad4a50e166982a103065a3ed3e1226a94cb47d86a7506212a52829db842962a868a566be4274fa274a36694a4f972d544886af36322a86cac3d8a52f5073d08327e1b3713f4f4a89aa7b092531926a4f8c17cc341f69aac941b1c5522571097986a8d53c8d584a254a2d440962cd294d52128695d4220a81162b9079cb562f10eb0d09e98c75878f51833d79b552a3e4d544ca0892d8d4b53c44a9ed5799414d657091e22626294afd949f214b3d28331495ab0f066be5063ac353a4548aa1af922ab121e84a1b2f1fa3f612869638a95d222e4d51c25597225ab96ac249292520d8a65a8a3d4d1559ab05156789722e5ab15048a74b5305f226ab96a8918289aa748292ac10a296b15c30d4f9fc0f63999c798a54495b4c95b4e9deee0733857a7b0c5274225e6cd409052b4f50e6c54c8b91545cb144ab857b4126a94ac4345ea4555a2ad9af907384840b15ea274952259a3cd72d5378123291eaf389d3d4b4ec8a96215a48c566a314f5949157c88a9f289232956adacaf1f))
(br 95
(k 8 12 0x42c999ec5693a5307ebc5524e9922271f113a09aa7ca755a631127c8d543c7ca46c95084eccc4ec8d5a730649ee26234ad324a648c2828288d8ad150d4a90d4eccce6af08aab4354f9338d53e50e911aa4693a7f1151c4b9568ff233989d244630a28aa1c21a7ea2a794895e435054e846c550d415827399aac578e265a261f260a849d1dc5a93a87878f90d589cfc709f32d21689a1a7ca74a08928ec5b859f2af1c27ca2a216e186b055a414f94fc495627914255c242561a6a95ac121a435827ca747cabd9293)
(br 87
(k 9 14 0x22a5e849a7e0ac108d8288d869134650b1253b9254ec150d648438eec91092ba3ef366a841c29512585a94e610ea551915498f92647c94aa321a529f21f30d70a4d9a21a8911538a4a870f986a2a1f2555130d456b62aa86d6d25859cc869293c62a9364870a7c4550d46870c6452a8b154352a7324a15c738aa1a9360ab43892a1c478a5646204992c4ad898ada869994d5616a52a7cad1422649f3e913370f94e93e7122a3c6164642b68b159985162aad91a54e6254911f252ab54625489ab4a90cd9c915304f9569c526d11224096210d4ab848aa1a8d6083da341ed1ab16690b45484a1a1ec7128e2a910e651ab49288911e2af35eae445505358911324892a4696cee3d88710e6b0f543522435927b899230e14a632325298a8c911a4ea7e0a86ccca62550d0992355b1515a3f5254367215a509a2a59ac2c27485a34ce304a51325051b155691941456c550d64ccce626afd4145f1097a90b7e89f13ac982a24648b934494ab48943c54456668f8e928b2585a9546cb)
(br 79
(k 9 13 0x14d2161a5362a1070d7fbe41f4779b90545506a51aa5584c4f24ec3441c547ea1ae12168aa955ac914a435092441d2773fe0a6aa9542107052d4398ee05346a2a734a90545506a56891522a7322aa50831ce4a1fe93216832aab19ce1ae156b047086aa1a89455463853a2748cbfcd51aa7fc155241486a0a7b4541b47b82bd4464f6e15a93749495121425fe4ea0d4a244419fe20e1a4656ae10534a8ee4154220a9d2167341a9582c504a9129d5587b07748c8d150f68abd56221a27682e13fc51c555a0a94194649bfc58a754a24462a0a86b848a8499dc8382a9582cb08cab64a1232966b091c319628b111a5887f52c25ea3047f0c12b6821a2530ea2ba1283a69e6a52c420d4a468832355b358a8344a3230a32a8f2263354e8831cd82e18693f48c112a314cfead87348c60bccd70925e1e5319a982556470d0e65194d4d5234eca609a504f26b79c55aab9)
(k 9 16 0xff829dca904e983339ca1e64ad43f4ee1fa7a9dd2264ac44e92d274c13b860ccccead0b1658a51558a5c84490b52b2c4394ad111a4853213a7b7095252b14294e1628a568af44090b7090b1f485a754a47c68c2d7a29672b9418fd3d5152323fe0a6ab1415e3248c84a94ee20c78a1a5f68af458847cbe2bc657a3d5aa434810bebd21a8aa12d543ae52216a1e25f2957ad114a504ca949fe1dd3a48daa4a4ff35632849413562ac51ea6a8d55ea1217a794262ab979852ad4a122a41415e7f194550d4889fc644ec35c21de1241515161494ef0952b15922f515041b3592f921a196fd4361632c649aa798a8c97c84eb848aa1ac9192f924a5cb5512344790b99f8b9968bd3cc2d4a872328685ec352235486b25121a286b3486b25f2354929e478cb54a7756a8c1f2870ae435f2830d58c919434aa5f64905354a560869146e1232868838aa4423e8333a94384a5338435c269354f943b24368797c86d294708e2f9438529f28324ccecd1154887cc35257084994a234bd3e5231533b055a1fc22aa53e50629482a34499063fd2af9338569a48d12a4195af943ad4254d614d8aa0a282917ea54be19c5295c9341af486a0a8485ec5446c152207f8aa0a8352b05a2244952c6830c122aad99a4c8c9a27a87a9354894b1556a344554a64870ab44a95a44b24d22b68211252a2aad46a1c335428691521ac132915305a225282a0dea3d515415127f658cd0d228c912baf448ac44291225291c3522d522a1cc52a8e5a3844cca68d3c94128679a3479b5612870bd38452d04d54a88aaf48ab55220d591c6509155918a6c7de7154699c334d5848cd294d52c68d8a88d122d5869fd72ab))))))
(br 87
(br 121
(br 92
(k 8 16 0x244ab182334ed44a047688911b151ca829dac1999151ca829dac12ce3e9f0915190224489558ed4f91a6f0b615b412828d8a88f9c65b3681da8c8f9c65b0e11618aa36667194d12335668717a3d5054690538e460ada0962950e27495a4154d50438cd6c28d8a9053b447e0a8d609cc19b2182a1245d211db190d35e840bd51b0912146c169a0cebd334aa8bd8c8bd1552f9124846a8d33d345ec94e91612c59a11361163195e9c45e91aad8a820683050e12d9192e88ccbce2bd59870b942aa475751b0515a82a2aed60a4c234be082d3e9a2462a534385e9154651a5f498891195ea449d29a8d21e3e19a76a84569da668a5acd7a932aa92a2684a7428b19729ea8aa449a9da535ea8aa34ae3849d0ce494ca3ca248aa354e7b)
(br 101
(k 8 14 0x8d27416a1c4e17aa0489a327e9e28aa34b69721208146a24958c89da362a730e5509094e9ec385055063212ac18a890c147093d4d4b0d34e3094e853d0e3b94c234caa0a2a7355829efd7ac247487b7ac147a95556c544a8a17695b1994ccc4f542494fd0e5335c3090a1274f7054485b4250516f2da1282bd6460992867ae53b44abf474c15820829ea814aca4f11054fa75664f4891414a6c6a5bd62a7f050cf60a08766bc5191024ec1566252e53b44a94546c15821cc21cb1234e73b044a74ab82cce9a304ab0b1234e73b8ac7c5050e58c962129d4a44a6336309d84876ad4ad2948d2a6328ad2cf6a7)
(k 9 15 0xe53f422a7ed26321cc9392af44251a28e4acd13a5e8c91eacd1d2bd0b560ca466bc474850502f566a76262249909371ad41f5ca465fa3f4154a93ea05eac9054a05eacd09124de21271971af69214acd126bd0712059a9d07d5289d2959af114a28c935eb8e4ab310e4d4a52427ea7a8cb95052524f45789bd45293b25648fd3b415c899dc7f5591971b9489c15821563d8ab7ac4c849fa5a87b52d24599560f67f47de32566a849486097a9fd85558a8f1193298c8a0c54a51929d07cb25268fbc44397ae3928570c92f5e24e8f12763e7b13a78a4e26ad1128a9f23fcf1145a096278ba4454fd2b93a2325724de2b31557e92329458caeb38c82b91af10e62a91b418ab8d7a234a10a34094256819d1b0917a469031571d047ca4a0a52cc779ea4ae384b847e913aa8a09f3139e8a51674192bc59a3a43e62a27cf982a32b3014e82e982a2a0e71f24e32ff0b1749462b5262328124d67290aabf6122825351a58bf63217a4cd0414b49a6a828d11a9ebe62ae360a543e44095b294988907138d121fb414092c20566a3119a69668a9054644851256a33157f856c842969b190e256c55e271a4c4962a829235363242505242e94953a24719789ed7a28297ca45a9fa5ebc42d492a0a9d448b52f63222a7ca35ea11944a2a7ca1d5aa322a7c81c4da3ebd4ad949252b5e2931fa3e9238c87d7a9192aaf52b6523d505455fe494ad788a12b5254e9ed92a7)))
(br 101
(br 89
(k 8 12 0x42c86a32c30274b3397aa0410b74c3d6a21b0b5684f87356c2dea1cc90a1289a750d14e8f88785ca5ca991ca9b8a0ba4f54e887922fd12255616f539652a50ea42e6a216e94344aae474a753e09d5cc8432a1a3a53a5c9c44cb043d93e2166543a85cb051fa282871ce6e948a12643b90e918694121a910aa548a75aa05ea42c44932b510e4cab5e2c91412052a2554a42c4e9ecea2945c9fa7aa1a9d4f90942c4ac3486a16f548844bf5923f48fa173714a4aca4b913d82895286129d13a4a8873f5430d729190f62bc351f04b3b865438e63dc2d5ae1)
(br 97
(k 8 11 0x4349aa2a21ae11d6aafd252858d18a8f18c8c186bb486a0a3fd0d4a93a12ea112544a74c17690552a7c3c59a304a54d60a1427b13a3aa5c42e52a57e8d141453c65da2b6973061b3921a25d1578c3c8a89ea260a0f6a17e89a8651f53a5a9ecc186b24224c192a321d28912ac11d2a53988a86582cf482ba460a2b259b852ba43894a60a565225c908829c33d84a2444c953a4f5150654c8654e9ec3893a42ca74ca5c4883fa64fa4a86b1fcca3bb061ae5)
(br 81
(k 8 12 0x234910fd1daad9a9095aa0a5108d21d222359221c9f2355b151023d4fd4151a334ed3f4ea3f4ed488829da95119455dab924a8486748e0a9d4f8f127c50b847ea2a8d5691527b050b29abf41d535569154d51af564a2427e0a11a9f4a96a21a8d5689f23e3ba4446ab5dac121620442dea8ca352a1028d4487e994ea1dc85a0ae90fa415d29d1eaff4f8859dd220fd415c2896483c92243ca442deaff10ba09fe8a9cd5aa5)
(k 9 13 0x2c29c93227cc92944892ab17e88ca1a9122472a729570885bd51914e48c351a771c276a1a7e94e14e810a52c5fa42dea919c89d29499728911e3154f9ac3254e123552524ea1ac929a4650d7eb948cce6667b0b3ad7151024c91546a5cb65050b48cab204569ca992c4d6216324ad53c8d1522b333d8fd0a52c5fa29cb7a1a8ca451b23266ab14a24672295ca6b0c93954e2749497315306667b19c4c4a54160a2a0b0c551a671c2829562ac44909489d29d52929609dc4891a41471384829618aa35124d53b2765c6ef4122aa0ca54a872829aa9a829724be1a28499246527b998394ee3fdbc3f96c7eac22aaa7cd60a2727eac444d8632394cd09d729c34d3f6121561b339194c929fa2aa92d360a4a4529626b2761ea72dbe829495e3223415c7fa69ec649054a5cac1868a515a992c48d05654156a1cd2589ac5291a1d4a5234b14a95c3e87d2e51a4a9fe2a18252ab258ce48a94a588ad22a60b96c34115a6485cd351a588892b54f5a9a221a6921b593d53214268ca4ff52cd6161d48d264388fa56a74978929fb0b1c3091557299305a6a24858fd878fd2531921670c355a971ea76885b85fa2334515b293d856bb45095a8cb94f513d3d69afda090b2530f10290942e574a9476a1a4355a235922549923286a35cac10ad4b87518268a94b14a8b0b94a0ac2ad4c85f9ea56d356146c566673))))
(br 81
(k 9 14 0x4142ccd12e48933c5482a2ae90955e8b32848584499e2ae36087717a5f68bf4769ea2f6322e47b224b38684351959af4264bd59b45fa30dd24544ac34848b3254b982a2a671097e9da82895869dd835507f903056090d1fa868e94356ac1598b10f559a741f5a6a510574ad47e9053f5829568874c141d582ed5ca7c20a813e54e50843ca47aa049d435661023aad49d5c848a944150d4ea9c434fd3b82349d53c1522a16188ccb45c93d234df0512b0d3b58245ced1667cc34265667cbd43e5da951f2b51ea76a95a226a8913a4aacc76962b909d1053e56a895987aa349953917283194a9055c8ed1e28ca94f96899d9b3907b769c25c88abe4a56885056644a1c3c632869ecf90f632a959a0794aa943e4ea238ed0eae15aa4c769fa4ece33e47ca562a12ae186a358211542e6e554e292acc3ca9411cfa38a4c3b91571a441a4753385296679398b337925304ee9510d60a2a8d5eab45a99a204993c466a264a8c848af4388f94bd12b586848ca4cd43426a1a66ce43c54afd495ea1e2fd1124ec945a85e91a5a9c67a48cca4d4e13349aa74555e2b544c344696b19102448996690d45c86ce422e5f86902fd46bd54e0f9868a782a4a9d26a82a4acd0a79f9fa16644dbd9af5508f11fa3e5ea8aa1a710f53e62a2349ca86891827ca4e1b3711945443c351221acd3d9f2a713a78a1a45c86be50e1d478a24869e27149c955ac9)
(br 116
(k 9 15 0x5f89f2c582731094556289a4c538b949915294d627ce52b4e6d309495d2a508975f9153954ec317e5c9828994127d661ac5a9725769876a7c7e9da82a444de0a14a95949fee56194c112bd2945e89752b06824f83f902e52449f5889f2b4489ca56afca69ca56af482a523fd054a696c149814e4aca5fa768468694abfe0a911057fa7c8b853a12ff8287129c58a5652e561d0c295864d6aa4a5ea304b97687ecec2d4f54696234cfd4954b4d3b4994f8ed0892cce6bd2942e5dab50a52f5c72587860a4c60a345f96699182a507d22526598b9254e6bd5688d2c44853a5c88194b4c29b097f9c62c4990a6a594b0c538893594d498ada24a539966bd13b45e8214b21a68ad2cd7a244399669715a9394b05cb2f25214d41512a56888d5c8ed1ca7688292e734ea042b5c62b4b569a64a6a2a8d5f84a8a2c2c9aa36b642c6895a4accd2e34485d8d4a7314e51509449213c4d152a4d7a1c6950534aa949f17a414bd4a93e2554a2f47f973052c36317ae3469cc468a52f484a352a20a8d5c88d56a4d822745361625ee313b0b5f8ad68a643052a5a93b05085ca515415a2a526a11c55a08730e75b9784394539d6e16bd5984cb944554e4151260a342657e1e271a6566b51122cc90a3282a128972af4b38489124d1fb13495661da89102e510225c8d3b8812c90544ce54ea56199c4153a284ad9488d1424a562e512987882bfd2972ad44c9da2665253ab57e14ea51fe82cac3b50550a442943ead65220aa77fb958615aed3fd051225994256ca58212585d14f11670f1122cce60e2b34e85514e5f9c652e5073949e2ad5e8a6ac410ef54551b3521e8a90eed1db2909d2728d4893e22a7d275cb050e23953a46af5727b)
(br 96
(k 9 16 0x24c5095a5c986730b330ce312255cccde1a25995cfe494a6c344a4aead34470a0a4943e8f23ad35dab94988929a929417ea5482a1a1c7154169a7ea34e622a928b92cdca7695c284d161a2677b594c38d1a2d5662cce34488a9ca82acc2f48d8a88d27af972b8d2a155465fe9338c7c9da8c8930e29ba347ca562a735685687d2b5f315414ed688952ac7295a76a4c829da9f09382a35721a2f915a7c9418cb944a96123573050a568972ed9c91911abf0993852959a54464e624d6194ab4a4b4442c8d344ad8a8958488d8cb8dfa2647c9c2a2a54bf12a49ab42b5c276ae40eaf94a90b4cb8e4a671a258dc6284b91fc1dca7331fa849634ae2a868b172b8d5641419986ff0bd385224a84254a58b8d2e571da68889568e120aed5ca7cd615a415734121258ca42b4b929d2d27431c609972c34b91cb1330ce33590d2d4ad1923a932e52f56624af93f50d15a5cbb43fd0d5f90d569c61bd4b3b572e54993923292a1aad1fa86b24284b938e9292a2e2b4b3254b917ae38c84d4a44c9c225652ff86b94e72f0b5252e58ca4a26489a5e1a394bd4a45ac356649519415293fc5a9ca82c35423fc8a89394a1a710e5b08bd86c4c86c955a24d050ad4991ae115a29a94c550533bb5727b)
(br 86
(k 9 16 0x34ca0a162823694b2569a4c5f9a6730ae4a6268c852b347ab2682173194353e14ac946843526cd1ea86b25f2113a091abf10d70b340af231c238ccce649b25fa384224b3709a49a9a69f2764f9264382bb4c549c293b5d0444d0d4989364be64a5304c91f52cb5e2769234a54142dea32469173411925ca7c8d8c889a4cc919a5ab45f23b4e1282991c28d0e3a09e214171c5471c2ec23c632bd1e22ab0b70b344ddc21cc9378b2459a6a768a29cce35eb45fa24c7197a709b45057a648ed385413493e38e1689141384c9398c978a943493e47c5eb8c93a08a8a435b85acc28287718f164be64a670bd224a5b28991c6bd296824f8348e314e828727cb214b2925225319529295062a5b2829488ad052945cb65913ea08a5252a0c54a74b49d0c4494a2f45338cd33588695ce35983888992b2435a162430b436b6d312e1c4b914b254492346886a32e114af14aaf4e6324750bd2fe2644c5ec650d53a5c3d6827ea322ab5b4fe42868ed325e289242789a2668f164a94949c686acc87a4a86868ca626f949cbca18ff276662849d1faf15987a9294d5fac92f4e64a5210d7191ea96a1e8cce5a6232e50ff4a632f54544a672a1c3425dc2398bf22ac9335fe4e866c85e2192b586d6ce23b4f53e42bd0d3912f4a68632464be6730d09cbe59a64a742cd0b24d1f2d9a6f1898f9132cd1f2434f13859a935390b1929d1f22cd4d3e5c30d0d3978c97cbc64a22a9a9413c69a8d11aed12629e5e92af48c846d0e1a8789aa169392b85727b)
(br 126
(k 9 15 0x70afc97acc3c592325664357e7d19214f2f59815713a0d55493257ef517e368cd30d4a17ee13c5669517e4f8a764853b25c2334538a74e61a29e6ac978a2427d862cc3faac9ba4aa49cd92a12b24bcde112959a9152449fa08b30df150e397cd69233437ace72d10bf1e2d149986142c93443451227d668718630c9f59daca6246828bf346ca691268d27c19329498e571ac420a5b4b8395c65b91b0e861c30f39459b244a4e35f89761894acd92910c3728b324d92a717e5396668af65e710a090970a559a0e192a32895e88c9ca931c27189378b348c9ea1174ed1ab0a04f144b242f44087d78a9632c35389d14b191c24a8f152b3442dc612ae19292f8caf43c5122463219a814a43e94952bc5eac959871a244693a711232cc894e923558991234be32bd71a44448719ccab4ab841f5521f5325e8894e8734abc57e1ea8a871accde1c6b325448de243d1571b366a994142559aed13a4c91248c892cc8ab8d221cce34aaf5a26710d4e99a434499c4435c2895e8811eb2907d48c34528faf16485710db19ac39a5212372dbc91a16949f61a4eb2487992cd508cd4ac8c8b1869195eb944167a394a2c8d29869058c89d12370c348a84e97b2f86bc6aac9538e1285291425892519272a9dc30d0c93b4fa1230d5ebc57e7b)
(k 8 12 0xa772c24335f2848719e30f3967a9519a768c972a841d50f669f243ddad11494a57e68a2633466c4e72728a7216b329b0964bd4134cd2f51230c26a26c95092325ca5c3cc95f8648c972c2c48b8c72b856630ce5112498c344ca2a6a7ac8cf639566c9538714e50f68c343c58611532b0dca24c2751252b0c7892f869ed9229464b342d4a5399e2d31f2335e244e1ac35086999c8689378c3c4eb257e4541f592f52f47314a3e56a4550b7297b370bf338fa1f5ca242d37a8e29d0aa389c30d11f9a93e2d4ce1f592f1598a1c34bf0f98aa12671158595b97c3c9f90b5eb95c725))))))))
(br 95
(br 101
(k 8 12 0x29c4e9229f024443a7663034f8993c4788874ecc54e5b09d2455a274912468a9828d5594e534fd30c98882ae5821025c8ed4153a6a9ae47034f99c2341ba46c622448a82c11159a94d3f6837799836912912b645666455038fab48fa6639512a114172992568ad44a750e21e649e464c249d20aa6a628ab94568ad649154350572b04325624eb0d26731ea7ea1a414919830d64884a4689a06ab24c53b0dca3d50d43c3049d869eac910330d4ee59789d1128ab546195650b242e556141989b4828e991a253a226894c4749fb2350b950e7f14e0e57a9226b8186a96b0f394274e57a8d5488e570ab5263543c50d2761649a7c7e89d6ac3c4087d1d2891c5aa5485b4eb958616a6ac3c4bcf6212d54a5d235542234e12b6c354b946a90d40d33469264cc9370ab4e697)
(br 151
(k 9 15 0x2cd2ef50b33552efd0f14a49d355ea0ea5ea75fb131fb19096a5d3225ca76a8b360c34629ea3a44ebf43d4f14cb4e161fab1172ed38461839ac5ea5cb56324b44ca74c134e1a9f13a4f8893e54e3389f24ca714e4f99da618293141536326739839c5c24e627ac4c29af1768699cdea6ac64274d353c352e27c4496c3d49111260ae5263d4e14f88953b4c1fe5c8b370a7c5752169982938c870a54b9869cc12ad3858953fc998f514ee169bc4d58c8913844e9a6a78683ebc50d1e2bd4a478a1ae189a5eaaad1263d50d21a78bf43056253966d508961a74fe1ab511ab092741c295869fa6ab04e6c909d244ee0c36aa5474a74913f8b334c3d8e7334f856973514243e5aa9108e9d15b23b4c2b5122b4fd356627c9cc489727f49858cb470b05093fc9abc44c95a849830d212424d213e7324cfa61a748493324d2261b552f0f073718424ad9c277399ac398f6232869cd83334f83716a4e91c5687ba68e916ad52b47b989f20e2912e582731aa2e55ad34987a92261972b1095949c6285aa2549186858ba4d54eaccfe1291f53a15b775ed6b988bd449f25b1f23a4d53189d225863d9fc112817487d2145361286a449d6ab4d4e1c2608b1748913855a262a92c458ba4c12b6ad398e940ca47096229d5a385830d21286bfc508ce5690974a7429294c35220e2b529d864a4254a7869d34d14ebd84b552ee5)
(br 161
(k 8 11 0x7490a56922a724c3e4d69f10e4f84fba44fa6458ab6620ed56d045ca7cd5448d52b5f25b0e3438425f282a7482ae45caad3e671723a444a2ad530522304d51fa6ab0cf5648e9304d572886912d520a3d8ab7e8e3284ab6ab250e7f21a7893a2849d729c641482b0c728f58ca1282bfc2c5222c5cae3748e1126ff0e558b8d8220a86bfc16d869f10d508955890953a441a5fe0e29348838ad4a761b95aa1ac4650d7f90e29dc263048b954e89a4c454e21ed4e21c7b4ab8d5a97)
(br 61
(k 9 19 0x19c7fa5c7fa1a25dc6910b338d0d3f8ed4144ac34ad6989538d2ee118a2561a3e4ff8a8b584a3e2860a730735693eb904f95ad31fe1a3d49aad49abb434e82ad788499a6ad5c9350b69956c2d50d4c9fdc613ef94144d50ead39c944993e27c82a850e13d82a1286b24afb94fe394ad26a82a7da621aa113e728ad396b64d12248c9ec153e7295a7129d2e34c731fc871ea426628ca5c48a0a1b4792442850e730da7f0c697388671fc39a84425a621ce69f1863ea0a9726d6c4b96625d623b43cc349f9f41f5a62d4b1399353e1a63c9cb0d50d242461a8c90d4661230c58c24911a8671fcd3212738f87f30439a860a950fea70ad438734f94eb9a693542c4fb4c4f9262850e7309526472a850e4349ab96be7f928c324c1cac3538c3142b3439fc284a761a5c25cfe1424252ab38f926730d62b61625d26d3b5b5441529ae93f4ceaa38c7f2a2739a89f21c6a9ca1c7095a96297a687f1cc2b4a926a9485149ae582a84e68710f2b53234d3e671a6858ad7190f2449aa0a94b94e297ad8f543c4c92e4f9354a4d548c54588b12656a7f8e5244a6a7dab09a481fdc6991caa110539a7e4a0e33fb954e17a76a0aa921e415caa115a9329c09b0539a7d72e90e34890b38d0e12aa4b8cce2543850572a9c50a1cfe1e3130d5488fa932568790d72b0c619234a4fa4890e2b44ac3dc2e34b8919c6bb93e971524cce3568a91caa182a1ce6fd)
(br 51
(k 9 17 0x1ccad132b313a7f9453fce69f062a35c21a305394ad48aac4fae42f54e255565050b3e47ca750e3e4b32e469966e14f8709053b5729f6087a96661a741670f9a8b52b5f2f11c2ab1099a9f285b8d33252628c88ca135538869a12f512f192689727c4f9094c93ab31eaaba48ad2ac21e12b34a8d322a62a628cb0d4e1cc39a7c41522a70c1399c6ab5c8156b984d5427cb98a8469cb41304609129184d247ca162aa891f27d2aa6491a9584cc42b52e5593e34d4f19bf91927e711ea848978c9348aa328484eacdeb4915713091699094547298b0546586a71562354e4553eb91ea9aa2a22a82a9c82a7eba314f5244b915630d4e27d728d0b34b93e1f2d318d4e7da68ab29d7a212c53d53a12f1910e5c9231556dfec20fe60a543f9825aa6429d863988943a746189d304e61e5a69f928358f9172c155c0c4e92e4f94ec313e3e51953b4c25c55892be4c14fc24d68f9cc254fe12a738fa16b3b5b542e29f13ae582a6a4d4d52f69227482a7d7222a992f4819a6354b961c154e10ead2cc619669f0875a9323553e4ed244fae4818d52e5a61156aa44e561a9e9a26459a744ece69f9281728d5488aae55a24a894ea1c38cff468ad2cdaa1358ab8d86970d5234d61aa46b94c639586a70b9828d56986a9da82a9c6b619665053541482a2a60cece69fbfba47188939861a749ab8d2e1a48d1c638d1a274e3a0a1687568c31324ab550b5987098c4bb0d4e244a09a44a922d5235561230314122b35999cd3e12ec30fe85acc558d653c0cad9ced6fd)
(k 8 11 0x34c16af12d9a699103488912b4e6fd0c334d321cd22244b549ba44f861a1ca72d8ad39a243950d3c526395093982c472b0ce75b29dd2971261da869729369886ac449922ab1da9f398632823853e25562734bb043f87f34c39b04698e61667343ab64a21cd30b3439cc2849d2cd0e7f6a84e8fe274b339a1dfa13a7ca4c598e9354b3439fc3f5224aa4a2cc7c89d25566d5166e9619cc3a4d5438ff3550924b0b4fb4ed653))))))
(br 83
(br 127
(k 9 16 0x3a443592d52868308aae4c96ab8c3961a6589ec14aaa6a53663092c61133d649311f2988fb3d72c541312da245ca627b72c35aa424d514d84b942967a355130574b0c8a884b9505262f51eb15649054251562bcc3150d30dca20cbd25e27ee143515a1b355a3948305f72af482909414e372b0dd21cabd21272a4ce32724550d21b09488989d30911315435cac36a905292988319a67b0911256c54a6a0a6ac65e6971e2193317a89fb849f89fb869acd262384cd272c99f8811123db269af515a648f69893111a18c28a35122e5034d338ad3267ed58c88c9193cc7a98a669866ab26a22aa894ed343d4b930e72355933f8286486ab24f6324ad3c93b4d13b31868ad0a2c91e5f232c6297af30699ea32a4b54658bd799e417489799540d2ad325ab3f8a86a870a5d8a9118a25d7af3062bcd4312a86b54f6314d57cb2612a3)
(br 143
(k 8 13 0x1e36b17a3e58a67252315f25064a14a7c99c314cd7ca769aad1e22b572314b93d8bd33ba498a9acb083629926190320cc37496b225393944f87ac15096493d2e5cab308927a3e512c93db0daa166e51ca8a99481872c14d55989d20ad561a259622ac9315e67f0b913ea5568b52e5d2112b914ab513eb36a81be0ab94c4a689f82a941aab5528b0a35731579b4c112d5488335eb2520a84a3219b05425ead56482e5da6aa246a9a7153e55a3d4ed13af91ab199c8b91724e9aab318a4ebe49885c9ab3ba6c645cc55e6a3)
(k 9 14 0x3f4e93543a4fda091a224b36a99c5c9152ccd2314b9468916abcc589aa1729111a6ab24be4e56658c9d1927971a8c869310f533d25aa3cc79718fd1e7151156acc46aa730db7864a8c5cba4f317218ce330d223c451bd5923d5e6d5a88628fd6491a6199c6698664a8c30d2224af164b5462bcd3a1e6c518a8d2c47193179972d52b6a1b0dca7f1314953d818ad6987295a4f0d5488c51c6c3355ca56a5c264395d2e36196230ce31c6c91725f57161b95aa7fa19411e2395c6c318a1ea8cd048d649254f51961bf42e51a5e84694a62ce4e538d86e90f53f47aca515b0a4a24c6f24b413486f46ab45998630d311c69ece4e52c29e9c67ab24fed53385c8b9315aa5f2523b572245aa71ce4224873497a468b95884c4a2876a9253546aa5cdead2524e9290589fcbe44b55ea24a6a923150896abd5c6c951cfc31461946d59f86acf46ad44ce38d3a434d56987927431a244494a6717a3c49d4494a5b0c53c4d5338f24ea5c9f8f244a8c7097252b4d5a2b47e9ea671fa545ea5b1fa6a87ab55667f1ea3d4915984ecf430cfed544a8c2b5e23561ad36484b9469d34de64f5612249ea946595b312c29ea624f5124653d52b4c5c8e3619fc40cf314a93658990fa4352293628e12957a4351961a5dcb2f)))
(br 79
(br 127
(k 9 14 0x4660ac11193d5e6435aa64834ca6d5619191aa1cc39c660b4d1ca6aa0a4654b2d03569a534bce70d60a844566a4c5aa465c210d4eac67321a8a82ac35f2a31397aa1a6ab4d92242e50931ac535288d39c543994d1c49570c3582ad033a95d220ae9041a954d82bcd6a2b45696b0d1e62941cde68da6a1b0560b447c89570909435321074143470c648c870c84e32f5682fa8c8aa0b411f228dc32f086be68a4894a4142b4e61dd470d0e651c65c34d608304ad8a8c18690d4d612f96a89e90ea5264182a58cd342563284b54528d129613350c3338a0c26864f51947d4705748a0c14698f6528968d31cc3ba8e9a9560c644b5830914d8c94d4d6921f44d1829509956a0c5597e831579b14799aa1d2609196a95a933389ab14e5414f5186c108aa1b4330ca67ab54fe294435c2c120c8288cb54fa1ab191aaf5968d58697d46b921630cf33387b1aa7a8c382a2479c5482a1ac13f86a94d42dea2e60a890ce17e5a84c54849aa42dea829091eb0b70a9412a778688c99c7782b0546cb)
(k 9 13 0x6898afd0e6498b94187769ab45cba4434b9498e12ad0d2e506c110d3558a355722e5820f950972d5305863a4ad13a86b04d56994c3f5a21fa9d2acd5628d529a7ea4ae15689d24af124ad55986a849c9582ed1ab355c99c6a86aacc435c2ad648fd434d5608ed10e144879ab55727b15a598e13b8b32b61a494d130de216a60986a1314ad2764f4feadacdaa3542cdab1934424c8ead5ccbc30ca572972788c31ec3ba461a30c3facdaa1ca7ea74a6ae47ebc6162ac5095ad515ab91623f566355865cbc66a49484a322acb992b948c8c125c7b56c3421a98ac4c13b9124ed352634156bf5c2cb182688f96287cb14e60aaa7b417eb2c262ad315c21a26296c6894d4b374e85059626af962b8468a455622a70b2de22b4c124a489374954ac512216d4acb6a8892b519119ae94f4869ae50d584cd44495b253b46a88d60860d0460d363256c5572f3))
(k 9 15 0x2d4ad0e61cd960892e95ac50ad369123d4b9314cd2b682690fe8d79aac10b3e50629a7b355e6b5508e929a465094494a5062af36284c4a59c992b5658e91d26aa44868897aa0a2326734daa274829ea47e332d52ce4828f5232c5a693a23f056694d335aaf35c8832e447e321934d86a24469aa3d61624d1f8ca9494a82798f12e5aa65c549f9436290d64be55aa3060bf5a20e3a0bf484b558a2727e99c77568ad345e61f3393a4fd13b42d2aad99ad50738499a4241cdca919495b86919335ab2f0d12f4d53e8e52f5224ed4b0f94e9e26a9fce366bcd66142598b1d35c6c10f1508f16896671bf4598f962942314a125eb3388b338d2ad561855a448c9a2c310d5a98a186b52a5ca811562d4ad9aa3415a68cb4c18a93586856c5415a91a6c35ca1d2b50ab9eb9474b150d84a64999262b9564e91512a7493156bf6b23a4ad85a947ea32548e5434c55588cb949aaaafd0ae535270d56b8485a6a52874ad6124266642526819191e28cab5e61f478b35660fd72cf494c6586d56584550d71d0c6894338c736289338c4550d71d0d5ac10bd3355a334f51830568bcc799622c5424fc7099d5a10b41ab57a0d5435c69520a435aaa10eead60817daa093236325f212829dc6ac3582910ee216e941ab58aa3109415e620c8ca5479cdd5a434d121aad608d51194365e6aab58ad3077728c5518d1143869cae3608a1077b1872d36b62a4ce53486a12911524ab9686e36a84a906bd0838c8a52f612c50678ca12d515b3a8ee344b52a4a141c142c4ee2548929a773a8a6c25c6e574b0dfe97))))))
(br 139
(br 87
(br 135
(k 8 14 0x42c7e95a7499c88941234b17e8b19288d2c4fe85a3c304a6305724bc789728d568609e2534bd7e22472b05151c23857a648e1669151c34b60ab42957a3951560ba49a8e560a2ab947a4c1fa54a4c7e8fd669fe8221b3b9794f85acc2fcad2e5261d25ca34a61273733833ce6e197b4c304fd1cc931fe5e434c1444b187292b293c69efd1c325478a7c2d96c312578894a85191e32508992ae5c24d45cc551908a9c49532e96adcf5fe126b94b458ca69ef3)
(br 105
(k 8 13 0x2849517e509a292a6472ba449ab44a8e54c891172e574ac47e9d22b45cba51a2642e5cae95894c495666892d11b1528325282394cf1731546ce55a4ec5155a599a3377e8235733b7499c7e876ba429e6a33d2a3a54afd9c8515252954e50bf592234f11fb2b0a74987eb3ca539ce55a1c4bf2849289750a644b94aad0fe448c34b85692b294854ae972cbc2e55a729fa3fd452e6724d525788fd03895d4e2fb967e272d12b54a1da2b65a6108176a824dd4553e1739125a0a16f15986496aa72cc72ae45a9925ca24d11124dca746926ad8aa8c394b55087756852a2a4556b45538e512b49c5572f3)
(br 165
(k 9 15 0xe51824695c649fc58846ab515182e522a7f1d23067292c2d1e730ad2e4a6978bd334c92fcd113948a0272ba46897e5cb04a08ea3e8e22a4e125e7114a8d29ab6864acad0c952bc42355a80993150894557e64892b848d60b951e93092b8492bc51e65881294c9464a9056bc64ae113970b2e822b47490192856b04c99ca3e1640423dc32d97acc1caa71de4a4ac869eac9404e59791524414d4b010a72d8ee498739787329b95d20a63bb95824953917a74a447a9253d5664954af1139858e946c541c2bf928399c4258a6ce515399373d4a68d74b951e4e5010ee298992a49d11e8d11aa539b9596c31ca3888f468c1282b3708c93f84c941648e5618cd272c946a242b66a2b456cd51b1553874a4aa527292c54928e196b044e4e94954a770cd1cac1509a25c97e16a30388a770cf6425142268a78b864a15ae196878b3454d1490bd43f8bd53b865e0b3669fc29d7a669ca2f456b362aa9099325ea1ccc912ac172856bc59a484f15eb8682252e53d449c54669fd1911565aa44b839b2d4a60b85621da9a9ca0a34494aa7a2c84669456085765cb496a42f5066a3ca77f92b4d68a485417ac551af3)
(br 159
(k 9 17 0xa76199a68ce44d57a70c04618bf4992f59b24498a761b9449986187393256359881192b30e55e99a3d48964a4c4ea327ab0d4e67053a2433a54a11fa2cddad19c8a1187251e2a08a0a05293c5fa3c65ef564893094cbdea2c2709964ac3285ca29cbd1e2bf2ce029922a08d5cbb67264a022e4c324dcac10a1619130b9275021fd4ab3082a9d1a1fd4ac39c85eae482c4c4e94a5eace0244c358a65f846bfc8153b0dcae9078cbc85a5e8b8994122ca642cbd0ae85a1d662828591a671e25fcbc196524e8597885345d0d26ad0e59791a588c93346499a893049c8fd809ca538993915a809252b48aafc8a95ac1728bd294a2b9446b8478a2abf3d48aa4aad6496d261c3010fd70b25390e1a0a72294bd3860224af125ef56496c928a90a74085e99a8119266a94aefd0f5405fa92b868363599051d3150a578bf414a4aa4afdbd90b334b792594bf515b1ce47ea2a22b25115b1bf5eac90e2709fa306327a915928236724bdec35d8dd2e561a3c6488915a5cb05ca2b43855b2d3092514e85c145cbb461bf42f94e254a76188d11aa12b58224d72e59c8d11727506f70ab4569eac94059a14eb114e325627f1d25c9a22c4e3350c147866a24f553860a3d5a8d0b309155b44be18666ce51e334c953bf41a2652e4be2253947c2e2aa30f1479823d4c10574585f5188b29b354218266a4c298b6455922a492b859a8f56880a4ae11c2adcbc11e49ab5923c59a3857b415987a9c2571471f22a549c24851546a4d72f3)
(k 9 17 0xc1509725f95a255622e4749fad12823bab4ce1a31526a494fd4ae8a4945ea5c929faa5137495fac1456826925a3a4fd9a92d45480ab68acd4fe8d1825c89abf460ce69f0b14a608e53262ab1479cc9a88f4968a0a93865a8a8a71fc53a042f4cd408c95295dfa8fa0acc4e453c84538d715272508a78abf49c85d8aba450b06861e2a2878d0e4a25673948a59abf43a522182e972cb425ca12354fa6820542fd1ca7eba54a395821fa594d5673904ba1925859254a53928b2b7e89cba4749cd1b1547b0c15a50c95497e9c28ca869b9157f87ebc460ce69e0c1968b19cc642ce72e114a608a53065a9da462ccc119268c8ca0c566efdb787eb247494160b94495357eb34608469dac1748b15c96668ce45c8594d5127a9a3153f8b914a7722a8f0fd2966a12a478d12fa9447b06734f858ad234494f5113456492311a8966bf42355a325e2324ad66c84334ed1194959266bf647390e218666a24ad9a8cd325fa2b5394d4224ad3d5fb2346c554ea30a12e4be3b88b5388aa9e862024abf4305fb290cd7ecd4669733919a2b49560cb69ef3)))))
(br 135
(k 8 13 0xe91926698a38c7f46bcc71839a4d9624c444e6e3162529fd868f02a69e8f7188f32d264fc9fa5e7f078cbd3253dfa65a4c4e8e33989d21ab13fa3d861567f2b6719cc819a64bdc68b08f32e2a2b5124950d3951529eed60a4d723f430d1f2521a72a2215a47cfe4b311fa3f471c955238cd30e5ad9cc8b56a247188549b05c2bf1e6478a929f1942d3b658f306aa3dc6bf7f8e315af32629ea2a7eb2c79a5e223191c735348fd32e162327ea3cf35887f10d9aa32e313f98c2daab3668e30adab5e6314e53f50d49b2dc22d44c5aa7eaccd12a26a9fac51aa344e5ac8bf70cbc1c632709fa2ccfe454e516d8ca02d5202fd8589fa9ed5445c68f26e1357eb969e27a8ca944a50d72a4e96cb61a5c929157488cbb4fd2c67624a5662ae90ed979633b5c8931fab3669fe25ed3033a0d5a65a5c496a246a4dc2cf)
(br 105
(k 8 13 0x72b54bd31418a3ea4c7f2f87f6aae46898a1aaa6af4471ac935689fa6e68af5e6970ce9f864b94729929197822ad58f99cf31aa394fd9d939396272f52852ab452ad5c24ac6a9fc354ad469312951579856ac5471f24a869aa4c4a572cbc6a88c912e55192f28d5b3f5c88f84c4ca8c8d51fd12e59fa8c295fa6aa5614afd3559223286a5ca51fa6d0993293a1fa5f40cf498b55cb2f61a9c4992e1829312272a5d6222ca7a961aab93867f0122ae52985c89770ab49f8749aac33852ee597afc5992e1d22947492a917e95ab3132748917e89156a9c708e12950625470ab4e6975885c9c2b3298569733b338a70a53facc86ae52b324898b9498a50e6e14bab65ecf)
(br 129
(k 9 16 0x28258cec1fa70c0470b944d515809ca8d5e9628f14628d1333915a5c7c18a5ec045eab4c93385c8e36497d46324404e54794611e51c94e9548a5335fa70af6821d2b9324ad0be1fae15e8e94458a2b572670c9315c266a8c39472a2472b857a8f469633f1727a8f54b846ae5123154a0a526ae15e89ab858b011c2669fa3f5eac910117b3d708c57a972e52f826b3f5e98b0126a928a57e9eac90c924ab99f8479c2bd2e66217a5cd654ae589cbc234a5274c558e7e3149d051a86e73f11f63488a5a3d1f1e2226a24ecbe0213f7aa641ea8cbf67e3f4f59799ccb25e226a22253a1faf59fa8d9223c47d2cb988d4652524afd478989c37351cfc328a6c051206da6ca5317a97327e659ecbdcac3058bd5d24a5aa246f57e825cfaed1d2929aa183254c5da1aa4690f438a8e6224c111b1527ae4235418a8a0a6421e7ed536893286e34bbd55a30c97923455fa13c8b1cd5a6a8a722d96f56486a93ac322a45445cd57a22c7f6aae6021da25e52ad0ab23e7efd32c4a522c127ed512e749aa29d963a51ec325211a58b8c5a93a25d63297484bac55a45446889ca4e358a5d1e1314e94e4f11a9765bd465a5e479150dd160e3459274332c8c8e28f2794145498a2ae9354feb972afc033b2501a2d0e4a32c76d0e622ac8b076ae582135a1ae55a670e13d55a8f2629c90570951325eacb468b93f413a8f5c92929c8f7088f24c90aa2737aab47e8bf2b42d8ce45a9deac91fa70c065e2e4cd1fae10cb6484f11e94a5c4792e7356bd562cf)
(br 159
(br 75
(k 8 16 0xed3d4e93543b458bd461b15d26acb4315822fcc56a8f51c6c374c543841faa541ac59e3fc85a32a5385826283554e6899cb13146aacd9a20a6aba4a191ee320a629aa6693a1aa52ba42159a6a94b19314cea761ce4859667183857e384cd5398c7fb8c10631bfdaa0c6b1678fe86978cf17a3fd133858a4bc693559aa73385f84eb84ed6799a25acf7ac4c17b0b1eab167a0cb310b3548d8ab8d1e06ac55c653bfd46ad1fa26a4d5d27eaf4c552905354469aabd315fe2b4a3166d5668bd2fdc30111329449946e1538e3253433858210246bd450c9aa82a346bfc568ff51b858a0c52f91ee90892568647b8c4a539519297e87abfc7ea328f1219e9214a5ea8ca05d2465aa41482a247ebd4949ab19a891911e0ba5ba1ba5c6a76187a9c2631d26ab0c2c4d561b8c61a3d7ee50c12f4be718ad34556f3)
(k 9 13 0x3cc3f9c68f0c150841b0476ba5722c51ecf18a749fa2e4c56a86a962cd11e748e36aae470b167210acd354c51fa478e93f51a38d13978e36aaf6022f4b11c22c5eafd0ff335123f5ea335c6d5648bd2948d1564694ad5112455ff43126718f189cbc5e8fd4bcd5528a558a3d5aa711571853a16f11aa455c6478d536bd442d1e3d525225e23c5c6e124a7aa5a2c50b7888f10f438aae55a42d2f23c569aa38e5e38d1347bd45495a23dfa1ea92ab5e2e1648d520a8a9aab938602bf19217d8a35572315263a4729eab915a809e63041e4a1a1ae5ca9304e4d55491b15649014557a45582e34785e8671bd9ae317ab907d1ea8d204ce1fa8934b54355726687ad047ab55663d472ae43491a6ab35128719a5c8c52e5221aacd2e6021ab15384252c5234d57ebd5923245eb840fa876a8851e57ab97297c4e5ca15a62b5456ad466ce62a354205aab911a56b2512ff122464f522592272650ba9c88d7097c0fec99e8fa1fce14e898b551a8972b0d4ea3))
(k 8 14 0xd51aaa511f569723958b150c1279264563e8f172528c58a901325827f08fb1879992f5384f21ea709bd3a2c42f9c266b246aa1cfe384cd2e4324feff0f18084ebc5924e5cac3448f522444892b25ea7f0f53f87f7fa2c7a9fe618c33f9e4618a0b148d7a9397fb962aa70cb7099a13d3d5fae5618e1334f51c262880a2d9afd30c315ea3cca3708f511e4050d3847ebd5454097d86e59786aa450114e978e2479d22d439a52a9659aae504aacc931cd5a1cc4a562748a965b0c569621c44ea35969372bd425afd56a02126c1186cb28a86853b0e52fd72b857e0831cd622742c6c67356bd446672808fd0cb41cb55ae167874982912b4e520c6185f8d553b962b43058b3ce62f50614ee561a3c9c95a404ad3c8e9244ad4058211ae92b4c524c4e586a772a8c5e85f6091553bcdfe97))))))
(br 155
(br 111
(br 83
(br 138
(k 9 15 0x4d97c819ac1b98c6498a830d641a142f506a317a3fcf5628c511b355a88d2e4c92529db15221febd1eac5428c51aa46ae53617a9aacc836699c17ac5236464d4fd05ca0c7d6aa6e623249cac217339244ad2dc8ca0a7280c16260b14dca4f9040a6e52c57a8b509131906469aab90a34db246495abd24294b15fe0b328d1e15d26711f4648934051a162913e9ac3148d2c836ab66a1946d4da0c2b66a7e899628ab20c93468992345aa4d366766cfc669295692b083668a517aff2e4c6ad9a866a240c735899fead3d51a44cf52224d68258b35fa10649d4c80a343fccd569eb41628b916a4c55ac90d246963a0b144186749b3536790b9334bd448d53e5295685299b3d0c9529721aacd2e4e2ad9a8cf17a66cf49d95f2c335899fead3d51a17a4ed5aa50cf58bd45697a2b562cd7e84e53b5299b3d09aa53134ed4aad3d58a0a50e25156b245291a235aab91aa355024693ec54da2cb095a588bd2b4939a86697a4d5926919a5e8ad64d0495992b17e89920464a4d3613d3d43eab6468b0b62f8bd2ba8c6697a64a4d1aaf)
(k 9 15 0x4d97a62a94b93841568b7cb344f95af50cd7c8ad315ea172d509d529c2c51f2515c2cd80c7c3cdea70870b2606192af33464a72e10af9cbd6460c9708c92ad9b250652ad9b01052a7f617fb14799966693927d8af590c145a8fd1925a8c97e97b4557832a569aaf4c5091a34bda2b55724145e972d527ec57f83ecf42759e2d49d64c1465992fd27a4be4abd1662f48d4b89b0fb3d9f841a5cb34eb15c24f4315362d48d13f46b167b390ab599072b246988cf92b2481895709fa26d263e51b0166c444489aaf48d568c51319a8d54c6461e4c988bf59a4856318a5f7a89121451841c8d0b63256404c92f9e49492342a6a2147ecd4969d70895a3494ccca8c85fe1f26792927662c9314156d59899eb94d8a2916c92b464912334c97ca8cb30cf568e11134564a4d5f0d2523d64226294ab5010fd52a4698d142c55a798cd64a62314f552c84316523f4c591ce5164c44c902469e6648b380a074518a59862a2e464a50567ce43592918a5ed04c7334e9293f49a9fab31392d8ad325172305b9c849ab64224e66cf578cd314909e282a1a1dc315325897aad17a897ec8c4c9925888926aad5ecc46698a5e8b5334bd3b8fd334bd44acc3d5059c923415357e8fd16a46ce4b64450599b3ea22f4cd3d5053f44d9731120a31622910a1cd6427eab4384cf7e8c53f6221660b3913d316228288322dfac92223f66a82c067f13))
(br 43
(br 112
(k 8 13 0x3d4558cd2cc66abe031f1261ea41996ad4b896c049785ed55354abf5671318a4069a5684b96aad4065a5dcc158e4a32c4e94a4b9290e641cd59ead7ec3c66892ad45a92acd12a92af56613f2d14659af57212d2f53a4b92d49acc969633ba8c4992e4493d609669f62c4427cab4292248d460cf4288539aacb3246a3b1859a8c5e9434bd5a979685193eb91354b59a1d4915e98ab33c848ccf6492948d96ad2f44f99eb90bd33dfa4452f96acd3a27cab1224facc99929b1a2627c937f87fc8442ca4e6ad608c919214d9ea113e80ae47e93a6697ab312e4f891224de2248f3a9234692949ab55f0d)
(k 9 14 0xd55c95e15b297fc345c8bd4484bca4f9252bd6893b3e41d52e2bd272956c545c8ea7c913455626abd4146bd7f9ea042c557ad122a7ab2c80acc4b62687845c4ca1bfd3b58e2aad5284eacca32760bd6895b15b1aad721625a97aff3d45193a42875156bd3552227451af4d547ae42b4b12f5464351559887be496c34b1aa64b69f11455564fc55be486acc6495b1549b341668aaf52a4785ec55223348aaf526af38cd43d6423fcf948e1a2e45ca249d8d5535417f8ff7cab47c8f967bd62a3c45cc445c8e92e622b50b980a22cd0ab88b542e646535ff0d0cf898f986bd6a22e46895a971ea5461b230f53a64280a94294f56599af90e96584f957615c8a517aaf13b58d564f95eb956c542bdea3e61e4b551868b0ae4b0ab62a0af86ae602cf9aa34588b1354679150a2255353cd457a91598cb1356597b3126a1316597aad9dc5465880acd9e5ec4d4a4d529129116cb8aac5ea196b11155899267ab43ca1a26aad162d18a858b4622ab1aaa08799a8bd869352c7418a8344f2b10f232a443ca5622b366867c8c2f55a64a033517a918c92f446b3e6a94c345054a34562648a299b639a8f52b6531519a5e89543596075a2a74bd0cf9aa55a31157bf460a2a454c1569155288895acd1298aa952e435114841ce77153d44ee2aa5206398c11834d419e6b94f92127eb1c548abd4cd17ab922aa55185ea5c5ea44a517a5293a518412253eb90972750252b3566c5))
(br 75
(k 9 15 0x15a65bf4869458a9faaf11a15b0d45596f509791a58a8da24555a11a7e9cd96cd01cd7b0d5686095a7365b843fd1a41482a232d548f94a505444ff4d82d8e72d1a256ac420afd384e6af6690f0cd2bdfad115e7f9c2ad5e831a347990d1ff05454e631a6c86b85821825796ca31fa709cd9614ac11cc445233fd1a3fdaaa31463fc90b84e69f62ccc5584a62aad23455a6c27e1ae16087095ead5e8ad11356b8456aa439aac5a87356a348a9c257a7d9622290a1b2f15a8d06ac0c829cdea70a7d8a6b0549c32126a7ec544555ebd22a469c2c1568c117aaf22a4561a21b2f7e92144490a5a5b54b348699a5eb85662cc8aab4569ea0ad90a2b35669c42fa3426b2f59897b36228abf433642106cd88aa5a221e86a228ab34f51fa5491b1310d44d5a60b859643c66c44244a589915414bbc4486a032f669ea7f91421a70ab5968d1ea7fb5420b21455117f896a7e1cd832170a7d8a9311a498e613670c342bd1a2948d4d9c305608af3d48295243dc2a11054d4e24b55214a631cd1ad15a846b457a2263d52ae92842f6227e89b8a9ead15882c652f517a70a6afd0f93865a275fb0f2523fdf23044a582ff708af5ec342c6527c863a19297e88d106399e45299b2d163514e6af9ac555acf)
(br 59
(k 9 14 0x226b120a3fc3e4c17fc346494a60c4d5a0737fa347fb156a3051126a7e9c30f58a4c649625e85e98a314bee19187fad5121fec92c44d9c2b57c8f911696c844d8f562c7d4aa310f435c2435fe21ae164923628e11fac9589231ea7f9c2f910f68a956a21a9b222828c52650586bfc3fe228292f0e6ff86b85829f1f21c33360905384518e199be4204994d91a2b5c2c18696328c7c9827f8fd1fad14fcce228fa263d44ce1a7aa3432cc9828c12f4c986b84198de435054f97a2b486a26a164bf646af08995ebd334202d5415824450566a6c88a0ac50ad90a5a9c896a944893ac580b863eb31622f4469c2b510f183217fa26385351fe70c3ce6ad49811ab586bd42d8e6e14f8791c29d07fb24f907392b861a82b044c513445fa7aac53610d4ea6c435213ca5a4e8910912965e79275fb13088cbcb10ca3cbe5361e5facd0912a84065acd2d4f24450525b0d4eb85661a256bf4e11c27e8a12368627666531d26487e9c2992355a49602730cd4d9fa13e48c1456c34409230170acc808b620a9b99c4d5ecf)
(br 51
(k 9 15 0x3a4f5658f50e246bfda21fa3fd1b1556888a2a8d5caac22afd22a8d39abc22a22a88af4c97e911709cd5e1a265a541cdc27fab4709223d51546ae4455727a9fe8f5585ab4457b2c889c2b93153e27ca5234252752962a445aab91f2c91725ab147c92531455b56223e45691aff8a85591ad182b0537331523e44da6439a055e2543e5361830346c8419a8d35573110ad355fa2b4cd3d49a8734eebe7fae51a11a731924c583034dc55563d47a98a3160b210e13f59624681b55723fc8916ac162c441fe57ab59226d823d58a18b1111b352069ab5573154f9ac5494a2e4992945297266aa422626c511e4150139b85662a46a95226b0146ae481856be468a34e6cd3d4405665c8cd07366be55a7ab85560ad469cc80cbc384e6599bd5e193331cc7a87cb34c1398c1798b932470b06663d5151c2c930606ab19a31532529396a866c3ce6b34dc7c7084db456a3844494a2d62a9b6285698aff14a4555a9b24256b85821f2608a53e4c1878cd0f94d87cd0dfec18aab4336221c4fd15a5aa6e2ad1558e9046a3c651fa9a9ce2aad112294c1898bd3f4cd8889ab34fd0ab1cd6a66a6e2ad1578a91ea66ad4878c13162a30626a50fd294c189834ca4f90ff458e7358aab5963842f5455788aabc569123f4cb3b669117082a54a569fad1314829c240905384cacd19ad58996d6693)
(k 9 13 0x1c2ad2e47a95a5ca8c4351565a3c569822948aab4f56589a9c30d0ad9ac55729f06695a5e91b0d26b1545911454e6af0853049d5586488566ab4c52e5462e4ab0e6cb4780ab4694dfe8f09b469cc659724059a1828aa355a649bd5e0c14d95e6f4fccc2755618262bfc48d1562bd42d58a60b846093548e1a4fd233046aa26223fd3b8aae53e0c944ccc609f28aa667344c7a89f5c95b23579ac19a4e89d60a6c30536709cd5626c7a8b12b59af90c5669725f518c132c4d62a7ca8d1e44d0115a648ad11a70b36026f57c7c2549d7085493a6f09d4b5c2344c1469cd5616656b8488a0aa916656be4336228aac48aa351e58cb1cb45ca14828f966aa466962222cd5c90d101a6a8715569e4649115885cc350537a742b61a294ad8aa0ac14d911454799ac70936834f86f1054466620a66c04c9898274ad7c9bd669b066c04c9099ac6f98aab536324ad405c22e4953248aab501469cd5ecf))))))
(br 103
(br 105
(k 8 13 0x399dc5cc445997a58bf45cb04295fa294c1769eae90834f87d16291215362c45e90d45562834b88aa433b4954e12f1321e94a229b3fc92a1e733bab4568ad4f8fd3044ece6ad2b90b173113f50e21c3b8fd3a50eaf1621cd5a1cd822b4b94288543a6c3061a15ae1878a51d256d1476a6b3115af58a8ad26c56b86229fb594c2e6222e470ab424d5b0d908c12267ace4435113e8e6434f54bab65a44c255633916653b2489a2286ab5fa1c29f0891c2ad39abc2b4ae9b87cbc0ad70bf4f58587aba45cce4858569937b9784bab66afd898bd2e4c104bb85fa9cab61a13ab32e4bd0e61ccca42aa29da4a4e4899fe851cc973aab6224ecbd22652acc4c54a1d6267f9eaad1297a95ab98aa3c1fb313fcb987892ab4bd3fc5eae622f3)
(br 87
(k 8 15 0xdeb324c448fd4a8c12b5362b52e7321e43a224451543c7ca2221a88a4dc33311123536234e6572228a8e18788aa4a88aa4928a988b866687568ed22a8d12a469254355ae1608d10e6ad21e689231c3292671156a1dfa0e1a9a270fb594c26e260bf3352d2627c7fc042b6524e4c92c24dab6233329d0c8582b642b38881d3213855a730eeb3136499352dc4e1f2f21a2a6228a8de3b87e8ad709dcb60ad92c34648f956c449a88d21dfb15399150ad888ad4d62b63152415c2b3a58910e1297554e4ee458cc45446ce5fa7095253085875889947ea17155690b1c30d44515649ce66092cd4e13f6c6732cc3bc4e1ecb)
(k 9 14 0x2e49b32c8f2163a4c123ccb8a8b988a4486a2a889115c8cb3f5ea9f1423d68647996c913e3d51a2e4469365cbd6423344d952b988bcc5c9114d8b9438f53fc9b0d15a87aba572870cd7e9d2a7a185c99b111ea5c9fe4d8cd3fcf553c551e173210a926d731179cfc284d12f4cb306423345e96a334e156cb4fd0fd66bce2215b2d1d218d2d56d0c1ea66a0c7358a3c7ab2c94a764d9fec18a87f93683068ac5fa11341bd480af5d2284d110680a6d823fc2c4f9888753e62a6324d5b4322a4442b5ff1541863162568ad6096e268f0d126e420d15a962ff3362289bce7e1a3110fd454f558ba45086368936c10f94a43a9f31131ab47a9fe3d4ff8aa2615a9b1627ca46220e98aa22b10c18aab4e68f1133858244d2944488885bd62a7356b2c3d6422f482bfccd88bce66970ad27c3ba6c749e47495b2d398ad3a418c73569e44d90d70b052e17213a8756a4cb3070ab4e9a9966730c14d9728b2983344db855a730cd3bacc498e92b4c14bc4e5e0e6b93fc4bc4c44c897e8499cc39a5d5ae165866a4a2748b3055176a6c2b4d1888ad3364a33492ae5daa913e2f459936cd788b9768cd7ccd4568b12f456a96624d62666bf5e70f)))
(br 127
(br 135
(k 8 14 0xf30b5334454cec51c68d3e6227486698b1179aac4cc93338d543515658b91cd8622ab92f48ab04c369a3c908f325f358882dc05116a9ca23ccb4be1a4c4a53e46a856be56b3922244662529f2a99681a2536095b0b38c56a3c4986761b2e2a9f22274838e2335242e54351244416a9366ab461b2df22b4cb3a54a1c30d186e56090b34ca68ad53616c10d32984c92ad10594d4e6ad26cce2b51f11216cb8aabc2b4c54b62209b314e196b8d8274870b342b62a1c715a6b0426acd68842eaabd3355a1c6c32ad8b1118ad53a4ce1d2bd304c34789330e5e394f117a66c45e697)
(br 105
(k 7 13 0xe505ca8e722bc9756bd49c939355e20895c95a4fb54c180c7c15af59c830de2809f28f6ac4d2102bd5a60894ab52f219784b983299cc349aa1a5a9aa6892d11f3f15e8903acb53ec112d25b35514d51c242cd5a29d57a97568a324279a7c54a5d8b111a22d45295e216752950eb93044f8755792ead9c851b1425d7a5cab62213ea3282518892829b47ae46497223c5719d3e0fabd4bab5ab15)
(br 87
(k 8 12 0x4e415af93047c982e396c442b5f260c848882b66ae3a185706951a9c2b622e34683595b38d3939ab4324ad39b2d53150c1097306533986896b0e3e1721cd5ac110b24d5af91f2f1888a50cd56996f913624dc2c19088887365aa488cd50b12694d0e2b4b24214ecd8a8f91c2cd21a8ab244a61a5062b4356866a5c23ca366be4808c92f55a5c8ad68c56221cabd7491120290b944d9c23a51b05252a6a2242c4ba6c8d9cc34216f9569a22bef94d85ea6c808a68d71c5583330ad7a9ca2f4c13a6263a642334346521f2cd146c99cab42f5c6101a6b8d1a4cd432d6a1b8d360752f6c2ad34616c18a83855a4066abd41424c64a8d5b150ce28e025c9a224ca356b36233f)
(k 9 13 0x3a4ad3cc54a3c172d53062a182ad34411f4d8aae6229f11e4546a91588b243562abd339e6a715a79866c45154786aae460c84172d530444501a6ab687154f83e529a19436ac545e99a302bbc555a2a4b922abd3351f1153cfc6092685856be4c188a3e22c79172e53062a0c196c452115a62c54774f890a248f92985a9423ecb3255a13b1162be42b65ab19cb1543915538c11830d29b1f1f260c846a8c93151215acd315f22b4c523d831115a5c98a5384f95b2d10ee5278a72c6ad14d50d5abd2e46aa22c50f95693ec133c56663d47490ee50b9314ad1f260a3c7ca1e5b1113343866c454f210ad4986697aad2e4ae133a6ab464b8c419c6c54f866ab485ae458e22c5438a0a0298b546286956c445691a1a48d66ce54f159fa8c30dca30c56a172d868334f951ab419a7ca8d5b0b14656a4e220a761cbc3052653a8c4994ef390856983431435e9868f18a3c856af4c57289b2b582a38a872b0c79c4c14268c15e72114e668cd17a2f4c594d0d5a12685ab4c51366295aa19414a54d51b8d82314ad09b6095a62b8dab1519a808d508d2a4fabd7487522ac112642c9351b355a24da250c90a5aa362c467e3a4ad222f315a15b2d51856c45e6cd202689aa4351535511568a942dd279af46a94d5162220238d3f11067498c6ada190d4851525a4b53e809414a6c71151b14889aa505114860a23c5095aa3868a191e51ab42529b31546e38ab066697))))
(br 135
(br 87
(k 8 16 0x133378f949ab470b0444a2a1b4731fa46a2c3859266a4d5a385156095c68a4a2344562292aa4529f2e1568a50e192a24b37ea1c4e515608cd155569a2ed45622395157487099a68cd5154a5fa26a7ea16cd12630c1cd5b4d4494a60b864a670b9498e124c9a9fa709cdc625c992b471b053630c929facd304b919a609fad10e6498d31cd36ad338385c72508ac452554a6a17b1f10e2264a9338dc269ab470b04e90ae19aad4987330439b35c6fd29dac49896a4ae18587cb850b0b9345da668d33362b111a246a16fd12a529ca8aba470a1661c950e3348d3f4749fb130e1648c14557266a4cc30f9296722e62ad32ba3c15ad31a2c3858598b37e8a53e5a73b13d265fa9a8ad7cc4d2629a4cb347e94a60b85c72f085b34729fa86a4ae1999353f62642d6647c4951268c2d86cb)
(k 9 13 0x40462c842b4d17ca032d454968aefd0d35a88aab592608c12a46a91556cd50b1f28ab4c568753cd82fd52cc485a6a1532d8888ac2c659ab351356ac4662354629ab2f22b119d92579ae42e4c5449a29782269a5765885a3c71a64e61825724a8f4bda61a2ed2025c9c6d51db251ca4d9a2355c73133b0c7995a0d31ce4aad649865c892871d36226718639cbcf3628890ee394fd448852755a5b0fd4495a676588324c62897c352d5c8931e6835696c92a1ad309326d8a3b57240cd320669a6d5a6760b842a59615ac132dfa4bd8a22aad3f4889fa56af4468e33cd625eb0415afd5e8fd6093542c56bf596a598823cf34bdfabd12f7eb047e9d297b144992226afd52b2e2619c8f11b113cc29ae51fa96d54a6a5f0d56b044b50d608671561cd5a0b2ad71cb62297b14295fa8688192639aad8a2162ba0c49c4c969ca7356b2dc2222c50e6ad23c31622e30fd5693568bcc355c64789d97b2d97896aa471cd4fd79acc889114e8a942c56b848895570bce5acb669293b50b3844d9314061670d347198ab590b47b546892d628d52ccd1314ce47c4470894a22a9314e1305263948985b2c2a5426293185cbd8697))
(k 9 14 0xc53849b17a62a64ad16c708b6669868f19a7089f2b4618f970b94b6cb03e55acb4e52f898c54bc7c86d294f99286397ab5366709fbe55a8a9156a85f206f9728e51ca5f5e86aa1c5e97c891235ea6c8a97aad5c915325011293e53f98b95861f29d20b3f668c926a8905f62986f91e664c14648e57cc55eaa3061a3ca68e92644dab6632f8186a9034fd5b353ce0217270ab4c51e2d5186ed888b93d47a95ab7cec61a3c9da8e2ad309f35892ab4c13a4de2b4e9438ad3a4c12d89b13713182e3222222e1568e160acc6096cce26c5316c70accc3478454cd9adad230f59c99b0b518a325e548809e288d16161963951e5710b3e51e65a1dc2b30cb548e914274d1474bd61630482b2c8f70b0e960734794715404659d3052262e4ad4068b111f23e64a3b51341582405130bd304ce4788d51d16229b24a415d2889412b51129892be492c148a8cd7cc451e3e51113f0565aa45698214e2249444c1596e1998969d20eaa59cbd496c94979d3130c93849daf64b0103c512ad928d13a459ab5db1124a11f357489f15a2f54615a5ed7c5e95d1f4588c55a6af)))))
(br 83
(br 127
(br 111
(k 9 14 0x1933305518a5ec25072b06697a62a4c8081ee7e7ccf50d64a8e5e354f30d5172cd9c8c584a7e8395c44519e62029310d648cd31602a33ce5e0b6833ce56314578bd29ac53cc342f4cdaac1667212126a82f4d531d2de629b63418cd17a668976aa0b090633ce9b219d82f642316029ca4c40642326129ca8c629ea4e5096abce5e3544f95a80a86931aa831222f4cd2255a1c2829aacd316021ec829aa8964a8e7f19080cd6c6324bd459193145e95a8b49831d8c6497a8b798224c62fc654621a4067a0f26356cd45c90d19b01448d5569ea2d4911544456a670f6af9ea345c8792bc6764a6c2d491318652a831cf4ce29b01504f2c599c544c5aa5e833e536711966a1aada632f9ca422325796c9a8bd94a2c27291404c92d9214d4aac648cd9d173b8a8b5404adce48ca032f1016a8b504da2d5ac9192bd8acc45e8f533672808c50c6bd334709355ea2d5a116cd11a629371564c867e067498bd334d631ab4355723850d2b58b0122a2253d19a86d84b13d8a0aa377584c6355054550d4db266713)
(k 9 15 0x51c844d446c6547151872b10d446562f4cd97880992729ed8624267a4c7b455e60638cbcc79ddc2b50921ae54990939586465e72f4b864c644e5cb1f1218ca5e8fa241e7093965e972223d4e590cc494a3f1551d2c30dca39626404f5484628e166c6515568c31352f643137482f4c3339062f4cd56c65aa0fa41ad4415aac3202bd2028cb3480a56c50c53851966ab62222a4e52f89ab430e3248626e90bd2d8bd3352646587115785e9272f0ad0bd6aa4ce397c649e9d22032f3d4cd56c85150e9354748f16ac048aab57a242ad668909ea8aab48aa5ed564c4d16325192322b4c9404e597c846ac55473f10d21a80cbd39202e90bd97b56264bc235ca5eba42157a82bce422446a8e16697aad0384f6cd9e8e13361ac93cc19b0db087b4be7b8788864941bbd0c4883d9133d64a02192632f447e1d5b111925155a19a5cab5524fe6a2f456aa51e15ac92e4bd339415353f20256d144159269a1b545a8695c85d23452b0ead648d526a6916a8d5ebce2a2f4cd3142f4c588a726720a6a890a0ae93557a0cf113a486b558b0117e3a486b558a910f9629014859a7a8c526a7098acd8889d86838cd46aaa43db15438aab45296214d4dc557af34b872af4c93343d42a59af9899433861a2347b50e2aad09aab59a4048a8e166ab52671c4467901242e55eba43d8e53d434c16420c92e4f7058882a48d3da2e2af357870b253125cf90e5414bd334c5b88f334a5f2118a32512988425aac57cc7c15a975e87c92ead27e86a3f01668ad15a80a5c80be58a27f3d4c50d1aa8698af920a6aa25931104d952b512aa186954ab4448674a8d28d648256867123445a7ea9668b54349b1016ab8c2eab57a1cb3d3d434ab46ac3419e22b562c554733))
(br 143
(br 105
(k 8 14 0x76bc4948b99da4aad0ad315324f8b946c44409e22949ca3572e909aa233126684d351214d42abb095991326c46ae62a4e4f14245355f9aa771552b54768ed07f19d4af529a9494ae57484fa72204f164bd4ed212e54c8891da7ab3c4297278a955a29488ce489bc41675d1134d72c25ab2f0494faf5394a53543c51589ab4294b624aa559abd921eaa6b549c93a7295aa51125693920cad7aa357227e6d22474a06849199ca9464c55868f29a80a2226caf2e4c31925893926cf54697e2a12f40932af16a466724e4d57aced6615e81212d52e420b45578f1355eac91924d50572b0d12a31929c93b908631aa5a9734d4c47aa0acf26a9da0aa59985891ab9102314b9a0bd46288d5c8b90fea56acee2af3)
(br 111
(k 9 13 0x40d3d1037a9f339123319662327aacd2348509212f951cec1926ad14584af9ed664632459ca43151a58ae4438a94d626d52d88726e062c4d52765795c669aa335f28751cfc0f5424c93dd35464147aca6062bd674b08ad4cd5544a69414d62a791ab3f0a56297a324bd4097226d3b6ac247e424808f581a134d20684be65e4ec3d5022a4e14d57218d3b1326c3d87b79966af678818b9514d59998c848f13562a425f2a313a4fd456685b899c284a0c8a941192f935666f343d9c4851522a84a8e824566a48cf30bea3a28424b71328a4d54580acc0b7511e6428a8c538612831f22a47ab8433a6e821015cd44339ea26df280a766b03a99510d564c24799e3215165e0b59a98b5348c4d4bf7a9aa48ce162858c659a9122a455192e96a70919918cd40df2ad08d9aa0a314b9232cd2e905449c301109419118996116e46136ab26a4960a9d819313348cc2546c99f8a0c544fd459ac64515238a9f37123226e62546264543193711415196688ccd488c944ec15c2c90b931622828af8c9199888cae48ca0ac57a862c45c2f320a44daa44ca514aaf648a5658a8b557244d8a11b4d2ac55c159a4144eb14cd70c066777)
(k 9 15 0x3d87b89872a02385928f05eb84f711599113a48f618c91c29925e8f32c4451e1eac9394f6c3a58cb1527b0ce17a5c93a9b0ad5ca349cb84f6193053949d6591e330bd4e88aa35722e454972e12022d4c92f4b93089b1ea8d8a89d54d14f6f399abc3968a7aa1224239612426334d448f127264bd49d9eae51cb0959a624453b8a8b933509172668d5415ea396625f0af568af1ab3b336323c484b553617ab9354af394bf1508d2b48aaf55e848c97a8bd0f33957b193d45ea6cad5c9ec28a8d57972668f533422a80a228da2abd92891314246abd592628af4259af999882b3459af488d147c9d23a60a136bd314cd80935316229d192424c372ca4829da408e52b57a39562272e561ae44455a3d59233602334ad19b013262a28a22443903199dae498b0dca3d4809ca64a6c7ab14a6c6612d59fa8c7293a9fa26278ce18af52e47693a72b0d465453f394ad0f530cb95498a3f9ec3366a548bd4d98a09954d4c9f9231729fa9a6d5a671528f07caa50e282a6a534b0b55e992629f33f4d8e561a8e4a534a0d9c324e582a534b072d445499272c962654466c24449da9d1453e4fe274b6e561d4d960e5828e54c6534b0e52782958a5ea6ccf5310128294a6ae55e9091022fbd482c4d8a27c94b95873f74880b34e13d4e52620a8b855a67678649cacb20272a642786333ab5f3130993853e146f564a020e18487f80d3470cc5cac30c94c95a324fe5181c29d7cb143c49d56b2480992bd33a6e5f03)))
(br 151
(br 111
(k 9 13 0x2e4cd3d46a8bd19e64a02fd578c52f4d55c89f3249eb1464af43c57e6497afd7093d0d559cac6ab249e88d5c9ab0166c447e879a05ea18a5697ae11c3350855890248cf346bd57217ae11622b5c2f57884cd3f9dae44ac33cfe76cd26a9fa569c8c579bd5ab191334e90132426522808e1649e4be1728d324315c2535ea404c9989e46499e314c970a75364842655af519e334c94c8cf2ab234685ebc51119f017ed141ed920f644b250151966e157c3407b5eabd6623286abc13ac543537032526aa1a9309b3da8d923344ebf46485cd3632d508d3855e1734d33d370d808b114a4e962f514ac914a46ae44953a195355caf45e8ca52a46c52762e536d579c248c99a14b297a9aa384d57e88d2661a2f4a517b3f0bd78a1afd0d62d8c7331ea7ea1a43652435c3035690d1965cbd45cb344c94a46b1462b544d5ea6a8d52e59a234812652927a8c9eae16299c6799a6a8c548ca521acf468a5355123552911a52b8516ad9c86297a4943db153a4fdab1119a0f69d629456ac243864af118a22c9a9ed3a495e2265aafd07b22d3115e1ed3acfa284eb3e730d6485994a9d046c44c9a2b3464888b1470b253a325e2fd132708af4e59f0d135529660ce9b12a9a9028b9fb56021016a88b7ace4314bd102c9a28bd789aafd064a04bda2a6a1aab93144e9aa5c8cabdaec25e713)
(k 9 14 0xe53f4396135d0e5619c6a909d2f5863d6322029989bc43d5094992b232e561856bc47ec04e589a5c3c5222e4e11e3190b12f4e178c4d5a212d52a415a7eb8626f164884af484b54899c6fd80a2c385094b8972bd264048ca1ae5192809caaf61d2c226764d9013962644c8ca1a89ab48990d70c052e3f50d2328690daaab44a491c35eac91c2868e17e8e35ec04193190f68d384c254b955f331867a9c24447ec646ac3522232d54849890d70bf509958af27670c650d11218d2f1356861b54e11ab0d0aea9a86cecc36ac247e93f215ab1372b4c5e9ea21a90bd488833ab662b99d8992447e93224b095ec044cb25360ce9921a91132c917b0110d94b95863944455a395012b57a2b4c9405333f202649292f5cb31132f989c0c7e8fd4061224d2388891435392764db242e5ea84bce661ea2b53b13093888f384d2c9c8cd464444aab853b134355a3d45ec25e7334b856bd491967111253d59280c247ec4c78a2240492871235eaf384d2c7e88cbd50d9c89c9ec1ee1a935683dc4c1c61a9364894bd44a49d7a9197ec25e73357829662fd1d22e5e6325fa2e48f56bd476898a74c91c2ad7ec443d55a7e9923f67313042b853e23d921c3334e52156c3411af511642ad5e6046a055ef52d5930969864b34e13d43f4d33861a404f50d6ad908b9126cd06b5696ae188cec9c8709c48f1da7aae40ceed384f69d0f9385eb395690d2f46716e021ea2548d569ac33a4c3393a7b64c4e06cf))
(br 111
(br 137
(k 8 16 0x7117a629725aa04f14c5210894647d5e98a2f4d55cc448cc8c4e88caf48ca228d5c9ab35112708b9356469107aa3572445051eb354e81233546ae488a758a2c49d11a58ae59a232b911141922c56ace4928465ea92a2ab922af122a8cb564622a8c8ba70af49d0a519e8d7aa2ab92724e4b50da46a328b8ab566aad0c511acd232d5888d58282355ab9116438f662972d59ac04928bd315fa24b538287ec445864a8cc145e91a5292a2f4ca586323855b35479551fa88cf49acc48487b8284d9ee23254e870c9511788fd4647b23228a768b27a9298a4f4cd8c89eaab237ec444f6462a4b58c96192c14288513888315a8ca2cda144993d89d22cb543cd5aac9)
(k 9 15 0x812ac334e2334f5468f5628c515ec92d4279aacd4d8cd17a6aab45cc0466b254628ccd1f2b51e2949e45287966b2466c04669ea988c92e9129131c541fb314880f69b6687d2548970c94274d533536335c3316484db345c98a3859b2580c449e9c29883d8cd6ab250119b41a288d2f456992cd3d43c8f6e19a8ad1c2c9948c933455b84f582844d04b127c2d8ce224c6d59dc64107157c87abf49b3144d963418e159c243d97a2cd6226dab1994898a6c8497266a0c3857a6299a2e47ea32cd6aace232b06297ab913664b349493b19280a1e6a334c94d92962c264a4a482a53430f594bf494b1480a7a2f4cd15ac90ad4d8e2b598cd62a1c25153166c4417b0938415b15bbb355617b1540573354ec1c2b156993298cc0c0ad8aa0a22a88b25fb455783164b1104468b554692b62c55721613f4589c55a15b616a8b12568d5cc5505064a54c59ec459a0c59ea4b11062cf5224953d64c15c2172334bf2c5fa2058b152ab057a81fa8164d14234d5256bd17a6aab68ab9033d8d1a588ad326ee2f45862a8d276b15c8a68bf634edaacd13d46a82588c910eadbbb842b5c213f6140961135386aaa6867b0ae4f14688527cad5895f5344f95b61555aaf58c85c98a9f04a93abf928bd2acd58cb24628c50f53351a1b4cd6aae50613a6aafc7a88d6aae46ab15222544eb146ac65935507ed1529b1cae1323))
(k 8 12 0x5b0cd549c26734c84a264247b64a02af1522a4ce1ea66b25031073b45882ae5a68f2723b490be4d392824d72af34e323e4545da2a5f32546606465350cd7cd0ca1a5c5cabcd38aab44c62a38478cd505929058c87a95b652c6521199da265799e46fd1358aa0a568849ea5c99e4626aaf26ad389ba4244ad21c899c22c59a970e138880b34e142a2c24cd258abe861c28115e1c266bc4b9bb9a4709729f12257881ab59af93383493e7c97a5896c33562970cd64a068b22656972d3478b9384cd0a94657270a1c2e4cf1309d425134d8b52b5c244d9a9708781a2c2b66689abcf711)))))
(br 75
(br 135
(br 179
(k 9 15 0x1113ccdf13f6690184b5419aab38cd5a0854d7a66c44d537cf39a8798cb3c8505c6f357b362b3326a216e311966885c6612d59f84d5416694170b7c1ecdf1c2cb9aa16fd0c56f996404c5708d131471a54cb84c46672d292688c11aa346227e9eccba783b666a78bf438ad4458b550e308754afc5f986a17ed242d4c525a54e6aad889be79c641edfa4cd9618265ab4c52f5bf0d708c50bd9ab444458a32dfb3d1962fccb99c361221b390c574cce272918234501338d51aa7ea22e33d8f90d13d8ce2b5e226a629448571c443d95efd0e33d8428719aaccad33b5499a1667b7d9a2fcc53a438e6a31460c3652fd0c54c97a948e96a8d135468b34c571c44598e6df84cac3550d96849c355e1fa72ca4d520268bc50d619112b4628c51faa194d244ec04789e64b4e5399871909b318b12fcbd29aad399870d708b304acf65212b3d5253a86a6c435192db0c5e94a5a9ca2de4d97f4918a33dfb3d4e87e87162cf65218a7137c9932e1a233410b32fe334d6a9ce120e17ece49ca5a9aa7413670a743f926b376ca4f112933e721c2a13149ba4c36272f)
(k 9 14 0x1093367ed50d53fe96df1fe6a856b867f111be79862bfe2237e6a3fce321676ba4456aa9ec447f8cd71bce7f2103cdca8abfc3e69a9ac3460823e1679d35358cb56963a472a2af326a85bf424dab119fcc424cfd9a85f9ecf30ad7fb3c4c5196ac2e7f2d0e57f86698aff19af10ad6698ae388862bfdd238dfa4053d080a64ab71d0485cfc2ccad6690112671c65ff4d6a8568715fa4c88b3c418e70b17e61b8cf630c598d561c2c455d24d430e9b0b6a9357e8d533622e347cac96a028c89ed4e2a3e4e14d61a4b50b3b5d22f4cd3846593139c2c9e8cd2fcbda4cd5fa1fa7f9aa0fd4aaf4d58c8c115acd32e2b41798182ff335ab01434fd0b53a47ea54c5a48ab3fc2fdfad5988bd0ab709fec580cb42be7a568cb62a022fcad315ff15a68cd212c51d26898a5f079ab59a2b4d15a8e13b5150c639ad484b557e37d8a7105e9cc63958bd18d093367a386321625ea6ce13fcd598a5415a5ebfce15f8e357c04789aacb88ccc3f41cd7ac58489b3ccc37085e9da7c9c3498993d55456a6abd1e649986cd133318e649b14314bf49986e57f80c3a6c65c2ed262899c2fd0cb4998735789331369ea6acf2925653142696bd0cb6189330dfe466134d1136785fd2666e18682f4639e92679bfc32d267990b14d859cd67091267988cd34bd59b345ea9a264bd49b0dab2f))
(br 127
(br 187
(k 9 13 0x14b106df4c41ca5b20256a8c56a4c8895a83a590120dbf2d15a80856c566217c833943851162c046988e41ab65a14a295325eb1474b9428d8a3a57b0120211d06ad90cfc4b5be37c33e5a33e6ae920256c44f39fc4c06697aad859ce5a9088f3cc479e71118a849110ea4cc04f679a4c79a4220a753e4cd88b3e963a42fbcd190d54869b0b25a668cd9ea16334c580c467f2b1a644cd37097a465e61cad35f84855a799cad3359210c55297a79c65110c58890da69e67117e8ca122b4bf132c518a56af64218a5f9f890932c56fc0513498519a6f914a56a4295856c85ca28cc38094411df217e9328cd39a8c52b622202315ca56c869a990c5518e569b8495869a5513569ca2fd3f80af6172f054b44c52fe2a304df05f6297f15105688e31cca320a5aa5b7162c453e35462ba4354cd2d45ab14e2414bd38c634ac46560f67a9bf1504bdc3218697f37d432ff4d8a878d6c2266a454cd3169b7f889c450df22834d50e2a1cc7b11c6699e5e9c25711a5e98e22952429aa821bf4126b11b8c4d5a414609364a866d055b1515a2f4b52f868ad4e208e2fad4bd3352b117991537d112b43a60a3855a1a685ab5aabf1f215a26d4b4d8a85fc55aa0822352252d360ac115234c9b242889dc7091d5a5f8c13a55653d2109b2fc5546c509aba52f3ce4211b4d8a8e134c23caeaf0ee478bea388af60333)
(k 9 14 0x4f549948a33ccdf908c12b4569aa670c12fa8cf30bedf8cceca6862d3462c847098b29aa92118b15a48bd292c12224069ac521a13662b06424f622a32f8e93551114d4884ad355a7b5fccc619a6898bf10b5f98ae917e62c443165a82a1ac121a1c69588a26ad99889b4c69a262a623334788c8c190b4c7aa1a56895314ad406223148290196b0643335185c547190c580c84315072b25b136fd3c2429ac4dbe44de6414d5186e918b1123288a26ad139216e990a3288a8c4189c9425b89b7e9e34c16d86670e990a2224ce30d53367280c2e32a311942d46df2f8f337cad3a4f50a95e9a22755b111a27a8f556c542c59e71c651f3f2223164226cd123286a867230e563150d72909484304d1314ad86ccc909ca3961a42533b49090d3709ab199f92928c72b4df21cb21424959cb0d4669b6d38872c34519a6798f549c66925540752b66729a68d37cc34358c334e17191559f8c518ca37cc452a13f5e861b94cd15a1d48529536bd17e318e661946c5a68bf1cca37cc843858a0ad96a134d4fd7a4fdab190bf2b49fb165a5853d99c460210d99da44e4e569be44e501394be47cfe272f))
(br 111
(br 151
(k 8 16 0xe17e8ad94878ab6430b25a17e65bd456b84bd788b6bd4cd6ac64578bd13a5eb15c3112225e99a32cad15e917a8c12fcb3166bd12a24596ad70c34948bd788b3868b1384969eb291965ebc417b2d4cdc30d56c4c334d5316228c8b38684f5c3114347a9c3194a866c45191eb0d659112c458a6a993848698b291fa4a5ea2b61acf898868c570886b14d166c44668cf355ea70c648c9ea7e8c53c42cda262bf49abd50d4c89d3c5c2948cd3f4f50f63d4c69d15b0d67c4ecf39166216734acac4a8f517af1356324244e99a4a59ef513afd3c626f31114e91138502226993857e111a2abc5554540acd9a113a2a04336229d26ae162844d5e9919a56b3c569665f98ae1868445196689ac6612b32fdab01)
(k 9 15 0xcd4d4f14364220e530b1093361641911424889114d529849fd672b139888f12b5014149ca031196886b3e6a2ccc50c584a44304cf908572c65aad0c54150d608b52b59f3994c4c242e97a8c51ece98494526b094889ac242ccbd84a0c9686a9d4ab2f6129595894c345e91a709626ac650b12d17b0d2dc4d5b230e1336023150d42e522522bc956793b3858230603338c90b21688ccc66acc2ccbd33e12839582b653454b53921c2b5394065a16a4ece49cab652cf89d9c90838857cd632ad23219aaf88c066621b2115a33c9d15b0d9a852cd50580cb626212d13f484b141ab833a95620dc21094a9cc831c30335a17551968988332d13258f1434b61ab19435131fa4b626e12bab647772128ca0248d11898418f14ac8d0344cd617e2fca4344c588a429ac4d264a41e26b18d2a53d07231064d92d4e8b14d51f136790120c335064d8bea3107138592919f2b0569a2ab3559a848f14a5ea15678d542cdfa62c06771506297a8119aab1e255a349f15a3355678ac499b56771925a4e9e313106202d551a270bb39153cc90866cd632335318a91546456c2eda71246314ad85a0c2b5430d685d553d91891cf4424cd91d549aa17318a93548c4f86acd55b3342e329515e315c26689b2fcc518acd8a94121270cd63216655b36430112d80858831cd55acf4784d4e17eab4f3282828bf9ac053a78c4eef3f))
(br 103
(k 9 17 0x1134c5191133da55013446889f4057efd1da454ed6889b3857ec117a589422c5014d97e69884a16bd1eab1418ed2f441ac626e910b4652a698a53d5062bce1328334f541c2c7099b1107ca0cce445353dc4d3a222e13351355ab42ee6310b5e95a3d562831825e8f556b4e323042958258ba43e5ea66ab62a424e1336221d256a74f51d280818dfb3513b1156dde268f10614ac12f53622aad2127aad4137157aac6521fb091fb130589c4958884b5625ed96269b4e9e244c66a2a4b626b147bcc8ca1a528cb708bf32dea0e97e9ea94c4c669ea32c70a267aa3e5a789fb1917b11488c121a66ac43b9a265ad6721fae13341ccd370c3490a3286bd4336224a6323d4e11c30334e1a951c27a8e186b2c07cd866a9d2d2b0863386ab0d998f52747aca43e9c30d8184ebb4fd3d4a2a730d69c4d5a24284894ac5eb1911f13798bf434cd11e869e2bd809111eb19226809137acb509081bd4e20aa9d5c266ab62226c9a91196ab6269d2022543a99aad406234507ab4e3233622f1070ab5018192b0f53852a89ab5a70dbb8f315a79abc79a6c4ec4c4a545888f58c870ca5458686090d1cd5b19070ca4949c30d56c4eaa3d4fd1a3114647ac367279ccc2f4c14d942424f55f87ac651144c7086b18e270d56b4c434f59c8386aa7aca41cdc3110d37a87b18c7370c355a2b50d80c0ecf2f)
(k 8 14 0x4367617b19434e73340c1ce66e10f58ca1aaf0e134dfa3d6063f535252f54366713242888d58c8d38690d0b16ac65ea46469c450d70834deb2918a7a9fb1918a56c955e9ab111c2234b1265ea6297b130c1968c11aaf93f696818b12be670d48878c6469c450d5141a7193893340d96f510d998909c5a6e113a7890b27e57699294d50d99831a4e071356d544368a9093146461c2e7e3f6962534b21a42daad384cac7e98a30d096a91330c78abd095e82b65abd28afd0bd2b6670d70c042052935632384bd898949ab19166405270da587aca4e1354949c30d1d26ac242b9fb136990944e06e5)))))
(br 67
(br 179
(br 111
(k 9 15 0x4986d85cfc9d9131470b18a5e96a56a4e7f1508d2856a5e8ff4355a22caf27d72cf0c580a32146b927c5c98b0119ead8a805b5ca7d06499012b48aa3229602b951cfe1633c2b50157cfe2687cb4818693e45fb552667867b8433e6b0987c9422aff56834c548abe4349f2cf9d84e69ecf8982b4c981a4ccf045572a356c2e7e52e1f2905cca427d6a5797319679f213eb51191ab154dab44451551ae470972bf0b5508cd2328ab255a13a3d5aaa3628af28d72504d542d7e3b1a25c9051b6320d157d14b914156b362aab9f9131153e556cd080cb525528ad136b9679f2e187ccc2022e62a631423e55a732523d5f3035f8cd2e45e8798a8cd7c82b5c2a533ccc949f3030bd7083ca362a234a2a5ae1528f53346597ee17c9cd560f68d11a17a892946899af92024060a889017ca7666531f2274a5282cd809191459ac555a7319a5688d5cbcd5e3d4629ea535aa5eae456972628c5888559aacd1aab99ac548aa163162231484ae5aa890c58aa521aaad344b914535573019a90940616a52127a8d11aaad66be5471f)
(br 135
(k 8 15 0x1392b335295151873f26a9c9299f850529569faaf057ab64a24acf888bf7eb8449622295fa6ac26662bc889aaff0d31fc56abe6a1fc56972af92a2426a969ccd34f8ad3a55ea5135a9a7ecfb594c9e856b866a3a65a9c874a22b90e98f861b864af117ed5085848ad70ca441926ff9f8cf0bf42c2419ead928cf8882b59ebf7eb86666722242ce36a83a5fe42dab3f968284d13a4b93fa163859f3f0ed889fa6ad2e5219e142735fa1a1ccc35cb84889aa386533f92876ae4949722e5c32513a71839c949cbb5155cc445f8bf5cba42cc7338d7228439ae4a0c257ed58f88696a355115ca7c4d61a2b6523a5115cabc355118490d4a4fd1da719253b52d5cc45c2bf999ec33e96172cf0b94999f3f9289faac64abccf9485b0e14f9cc4d4e166abe3e0a59aa2ab9172cf0a12b652455c6505354a5155cabe66f3)
(k 9 16 0x3a4f31fa74cb44f8af7cc942b62220e461f2a115b1192a7474a723f47a9ed922bd5a15aaf79ca419b2588870afc85acdfa3d4af749e6f112d2d49d2f4cd0e12a6eeed3d88899c38632888932362aaf568af139404a68b22ad3749294d48aaa48d1258489b8885311a9b8aa2c8ab4de6b901aa6d3e5ea8499ccb33e062cc5989d2e4f711053898f159ab461ba4668b6f319a0cd2f4ad5cc566a4a488ae632a315a0f5549c325444f665865a351951d2c71834622ad3a4e61c668c444e9c60e6a93864a1c29d38e22ad26aa0ba4a62fca1222ad0ad285529d0e6b93d8d12e46897319405253a46897311519151cccd0e95862a0734566b61808f9456228d13a66911414f939b85961cca115ac928a405c2cb11a709522362ab9115469f215aa938682cd79ccd5f1f0f994a328a88a9f252cb5298591510132d5a62be63e4a42b5c638d46798f3a5c543ce2aa5c65130ad2e4cb51c7d5e1155ca2228d2d6a91579ceda6354ad2bcd328c27315519e615a72a8e172917a3557256819f6589ab55e355a64648cc54628834055a445730b51cb67eff)))
(br 135
(k 9 15 0x4d488884c442bd9a70d064a3c4aaa32b93f4d50cf8cb7c528b9356160e157a3cdf49870bc470ae44e972df67c966a19e7b42c2ccbf42de2fd4445fb5442daa928d588a3c33d72f319e16a4eafd26df98d2c569fa3c48aae6224c445c95aa3389abf498c440da70afcb725478f1355e648470cb430cd36acc616494709d24c62279ae43864298a4a5fbc59f3f06698af32e46fb56820d5a6cc42e5e7413988493b5d54479b94a695188cf4544e609f2757273172af888ab6fcd46f89a9cdab2da7833462c26233d1f32d1c21ca4ec052d545aa274af2a2e18883e59a70aadbf35a98f31aab318679abc354cf030c3708c3889e630cb922661afdaa5b9fc7c2bd5a85867afcaf7e9aa262bf1c65cabe2213e5794c9b17c2b5c2859d238c70bc5fa4c5aa3853188afcce16a5ca7caf0ad70afd0b3f476ba44d572216b95fb5405a95b2578b857e5789f2bc2d9c6699191e4d139afd73113d8ad4246a87388ae4455fa494d5858b94266a0e644a2ab988afc4945e9727384871c459aaf47870b14b511571abc76915a0870c9515a6ae5e62b49b092ad4c570a7c2f5c250468be59aab2623c50d70afc1cd7e3843394f3c93a534dae5bf33)
(br 143
(k 9 16 0x22274866a3cf10cd495e3115988f444e9618a919ae179871495012e51515a809e6cd51839b8472901669198ad84405520e70170c945ca2a0a5398bd2e5c7057294541602e90ed5c8e1044a34e654d151515270dfd5a648e1336031119a506321c6cd2e552335c2f399abc3a4d5246ad15398854c967e6d15a54a242b6a69fbe4ce09d9aab4828b92766acb67c0c4852da08c9404831cca893a9695ef313a8aa1296a8e8a4c48093a1ea80a74d52e6a3352629ec24203355c9e32126a57a4248e1223270c8d3581d14464f19a9f228e0279cb69e0cb2428aab490a2a84b26f65320c7098a4b51556870afe02731527084e99a894d89b1eae198880d44aa8cb2fe029d9ac0ea622b710cf8c8cd8acd4f92223560a7c9054453a4652557b24232709a2ab26d6a3355e629115cbcc4e8cb5698a4442754b355c8b9445053857e22a52d14cd3855f019989d1e6b90368b9919c240df263568a90f924ae15498d9214c5c9744153a56a2418d5ae180afc799019985ca0e06ab20279abc2957a20d014e8bd15acd55862a0c88c946698b01a2892a02ad315aa2b4889ab0122a31622f35ca8e7edf)
(k 9 14 0x4645f95a3cd731513a7889f5cc450b44c2b4a64b5215991179abc898f12e4f64651e11582ae5d22cc80afc5ea3c48a02b9888b979b4c226bf7e8bf2b498ae62213aad1925685caa49d33afe4b030ad406421127c94b0110d26ab95690d648c5416032120219f512be0a1727919eaf88a6b199984eccc67c84222b567cb62619256c85091f270a2279cb432d5a5fbf45f9730311657945848f396945435fa32cb9819ad0b1724650d2327e8b986dc55a4450543438996fd649052e5e733918bf2269d23c44e6a918cd113518888891a9f8aae445606ab080cd6329286aab51189a4c23cb989b3c2e4a26785cabcd6222b92d5364651112c559726b18a5c919569e62e4c58094e9e1e680ae440572ab2f9190a0c551956b2456af48c87915e8d88ae51e0da38470ae646ad111416264450570b242bc6aae6228290570c057f3306a9155eae5461a2bd2bc8aae429926bf4882257f310bf789f32d173211c26ac644c5724c4b947822dab132e57f15568334d551ae416e2635526bf80c2e7edf))))
(br 111
(k 9 14 0x20233ccb949354a4e126acd2229aa52af2524a5c2c18cccc2cccf8c8c5888bf19eaf86867abe032b1662032d25a9989d9cca59f1304dcd64a968b326e5233c67ace5626c4e9356aacd9a20c67a6c3153e7325a86a4a26b0d18a734f8c51831943467983254dccdc2267294d6270f1fa33e1a43d190af6899e3543ca7567110af7c857ab59f0d66839c94398c5495370f18a4053959c44969e3191365193357c35c22cc96a7278b3c136b52be730d7a8f3404304c54f9465f8c5465254ad01599cc679256092559a6c404f367abe1215a3fb3c9b086c04f31033967abc515021eb394053a6a833dfa81354b6b389cbc15a734d8f918af54254626d35102415113e53a4649b6ab342463289bd45e8809ce5a182739cb8441a2631466a049d355362830f4ad0139c25663c482a027324a3e59a7a8c982a6c7ca0296a7294880a368a78cd4a68bda0a5278c641e680d1539398679ce66e157c7c2bd9e44d439490f19f139691115a306032d1e709227390f34fc3e5e21a6292d4350160a7c67abe56ff)
(k 9 16 0x6087356a4e06cf246608e1112bd3982d48cbd5024ea1b391e664911569cccd3c59eaf1091eda6818b340d9e4452d22279bc4a696667ce430cd34e434e4a74a23093d8f91e3112132951d2c54e4a51622182e53b4f59c8a334ce117a9b2ac4457a39582e3309353e4e14446097aa309938582222ad679015ecbc6097af33983e53650a2280bcd9b3357c7c394c518af93063e0c196a7319051a54cb96c4408d3db0c445f24069aa38fd2d5e212968ad1ca569193d56b4d304cf9cc7da6ff06abe56a274e33556613ab348879a74e328297a6ad552899b8d0d4d8d51aa79a94a6a5eb33986a87320267629832b0e64c9e72f7f8ad0d356b24cb0f9294ce3cca539b146992f4cd0a49672c1709294bd4f1a6499c659a444bd66730e324c7395871a2c5e9f27397bfc3f9a645869d3499a5ec14288b7889aab4f939b857e3f5292750d074bf5625284dcbcf35e8cb5a9cc1cd664db344bd7e658ad4d8fd162cb26697ab4e6e1139948ab54e6a1fc14a5b408cd4eacc9b97c4c9a85699e56ff678cb3cd2f0e28c8f34d9a6254ad70ca4ff1970d38c4a5664a5e74b0f92965e4bcfd1fe97ba46497af3067a66992966a7eb2e122b456c4499bf4f30a52b57a6486567cbc43666cb709cc7ea1a25e65c35fe0e61fecf69ab412556ca666cb70ce465935495e61c6e144e5ef124a7e95a7188f9ccb338cce2cd333d89994c4c95a732cc29532e3978732cd336593525f2579b355f0f)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [125] [131, 119] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
