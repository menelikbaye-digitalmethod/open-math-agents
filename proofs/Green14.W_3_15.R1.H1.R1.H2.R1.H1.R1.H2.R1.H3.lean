import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3`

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

def rootR110 : Nat := 0x2000000000000000000000000005080000000000000000000000000
def rootB110 : Nat := 0x2082000000000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 < x.val ∧ x.val < 110) ∨ x.val ∈ ([121, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 125
(br 136
(br 105
(br 86
(k 8 12 0x12f5e98e7349424c975eae421ee9638b15ea6c5e98e25ebd1174ea7c47cf6c75785e9672912d12f219b9cc74a3cc75285565e58bbc25e5e25d62bd31d733b1de5e847a7e7a4dc9f2369bbbc1d62ac774852d741ce4abd97849c9449ad44dd264d92e750c7348f22f49f31d12a590c24236915989d2f55e272774d81a4ceb34dd1e2e4ef26e2951e5caf52e4fcaa8a513f969d6ca6903a94b3f4792f0b63c4c5881d52eb15e81d6caaac4d8eff)
(k 9 16 0x8f03a9c4990aaa26767b63abc3da621f481d1d3989acc41c77a6c4dc6cf15d88d9e49fa6e8da5e87236e927aa5a5e46cc7a38732166f0912f9e8bb4dc4c10a39cdcf14f839ca53797ced660ce8329c47c0c485e247a7c429124d90547b1d86a5091898851ec43cbd361ec3da449a87392a2a99578639e2994c47892b4dd2f4c50a51c3ccdd2f47b0c42897d1d374788963c253e13625d06c321f2f1fe7888727d660e72f4d8ff46cc744a1441c61a2522414874fa3d4abd0bd204b35283ba0e439ed3a434810ee7b212714f84ad027cc254e44c7c9de81a1c7f87faf4f961a0c20c875283bcdc3e66e8da1e121de26b34c92f1f2733fca513e358f2c328e9b9314265e30cff9fa1c4c94b1347ad45993e4b9074d88b1e298a7c98a26b3236ef7485ecc47c8835eb0c4b87f25e8e2ce7313032a5d7a3e4bd4dbfd3227c83abc7f903a3a5cb313b4cd0f4bece1de0e236f93be8e9b3dac49f89d22e97a38975d8c32c49da7f0f12e438a6338f624c588f683246c3473286729429e1a24d7a851de638ea489768f1ed1241419d265392f2f08322d3a19d2622d2ee99593f31c77d1c7121a5ea145e9475986928f2f7798e8f1667793b4cc3ad1c90c3d8e7b4d9374e4819155ed1c2f52da5aa2a6c2486bfe0eb9))
(br 77
(br 99
(br 161
(k 8 13 0x2b4c312d3aae47f90b552e2a51fe9898614ac33fcd420e627f8b96190f4feb28710626f0b988851ec1e54a996196308795b2d39bfcb1b0ece27f3105714e7ec3aca544f8f61eca7a15862b4254a539c3e772121e10f4feca9aab4bd988751575512daaa6a2ba69b2ab4bd7f95529e399ec349024d4eb65135368ea9f5c88d9b4910d28509f2ee7e8daf586e90af15affa59210c74b2ee7e1225f13923cea532ca7ca0c5c94a5698e661225db0cf910d42977658dc4c8d91517256cb60e15f658781332d39c3c90a2a2b65b0709929cfe162b48da145693f55cd5f220453a644ca9586cd)
(k 9 15 0x17a9110f4097a4c9224955a65113335321ed7a2bc3d9e572334929b479569d4096278a6ad3c91641d5e950cd8491641c95b7cf2a51be958e93364a336624d53919a9c91398d943364a11f3389d768e4c525a5856a0a52834a14a5b2ca53110e4559a82ce4b1a7e37c7b99cd69e1fe849870524a9a8ea43d1b5e91b56ba5211394fca6479be51e3713aa8ad2742ad3a5695474a269117a4ec247485da047589ae442a0a2b45515a759a8c9244ad92b36a226411e811ecaa2047b32899a3c85b7c36a667b3aae4495d2216421ee0abd125b19159f8753c83d9947557ab499a421fe7e266738490723cdf459213ca96b251055194755c97a1a53a2cc419669d0d20e70b3aae41d4bbb6a164fa95be10234889c2ceab92f4a54781e566950e9336664cccd5794f51d0f59a743a4da334aa112833289998c6d3aae4449224aaf4f619aaf2ccbd06942ceaa54c86d06d298fe750b6328da991325ea44334731fc9519a533a90727d4a7910f4ed2a1fe89a46a387385d547f95d89d947492b153a9212548da0e79529a55b2d29e25a8db0dfe4ad3709538ce452a9f2d6691b29e244cd9b8df3367f2d898791474dd0b59a468b1221a52a528794ccb45988f37e273f0d2b29867cc6e6301))
(br 111
(k 7 12 0x27c950959d52a4c89922c9f64abc4ad4abb041a04459d61a14a9721da249535266751353ca953eb9096cddf24dda20ea529e418d2e3b92b3a9764fcb425a95495f21dda27d998d189ac4544ea4f9222548292a6d214334b9a89d6b21fc9f15e75968cd809293c4204829d53a1e54a6692d58cdceeb3)
(br 87
(k 8 14 0x90c1c1d6b22c4754b8d143449cd66e6b92110675133869e25ca7c5e8b94fa4e0e7109512a688e72f3e5262cc9516668d94334739b9fe12acd8dbe49ba362f5732f3a8951e4b94fab47891324a9acbc1f57a68ac41ccfaaca54cd1621f5594aa2622d9a5719a44e5e779b897af495539293fcf11629999b0d3e60e4bc0e67d869f25eac4498bd39a544fe1a7cb35ae99266334d120e46daebd959133b878c1cd74f9667b)
(k 9 15 0x4f83361a90c1d7223c278753cc1d6217a8735c4a90e5389f6b89bcc4ff588855cd0c5c9620f25899b3759a3e7e8b1de1dcef13e6e3bcbd2c5ae2cc9ba8e48992b1458b325eb926289ac4254f948b0c869a2598b17cd1c287210733ec34ef58b5cff1b1f217a59a648dab52216666ab53a30cb9092cbe128daf4668eeb3428930ffa1ac468ae427e95ac52a4dc42ae4a56893ec30b946e8e10a569b4f19baccfe2249f10a74ae441ac4b34592109d154794abe427e4268ae40e343909434bc98a54a1b5df268ac415c9f4a9624bcee538952c5aebd066a132f3bacce70f0a1a0d16778851ec97ab43d90a52c3da2214ad23cf9052a3cad96882cce132f0655c8b9849ed7a20c9fc4c3d91f331337c9a226687cad3a11e6315a2f5ae539f88f14d17430899b4274b99fa1e2f4f97fa0c1a5063c8ea3bccd5a3fca3ccc5ca527fc3cf64fc2f55a4c453a38bd6bccd1f2d58880b44bd3e43885c9a4a5429222f5af3f1210d12f6525cd9d2b3d8952e4a52f50b0f61a5c27a98cbe1e46cb9172ad2368517a8f9f80d285a18b1172811d2a52986930d1f3f12a3a94a23e5a204a530c633ccbd2e1d2a52c44a8bd42c345e8f94350a568493bc6c27f2f10a2161b1b43ae44b53f36a268da668fa388b4348788f968f93ca9ec3058a2e427c92d4e53386b34909f309838ef2f43bcbd47ac44a8bd398bd478732f4ef8dab5aebb))))
(br 119
(k 9 15 0x2c4a1ae45e87fa2684ab51e8322616a5ccbc5abe5263e444df21aef13fcce2951eb51ae528a535d1eb14188f2122547520dfe50daeb5033a14f152acc2868519c8f12ee934a16b908f5c9feb145cfc1ed72588e92c5131727f9ae8b0d73267a749cd562b47caf43390956ad4958a7aa9139c9e2b94989114f4f5233127a978739b88527a912b50f0944d671b0ce7891b9882751b5686759a1c5e90d2756a599574715a2c61a55a5e2619c599567b24a8f16a59cbc5694f1b8493927cad276a712b45a5c9d83c65e931ec8b4391333d1d7213ebd11e46c8f45ad4908a1c8526b91314f4f2b16bc0c1d29d256a55c8ff1139fa77095683986974a26ff2269111b89856d0e16a55589542432a442441ee9e754eae42469e296c951ccaa52364b5221ce121cc7f52ab566c725263a36162d112e19c97978ad3c96231c9774d3d7253d2f1d297d1cc7848b1075569264bae42b51e63a36910fe3a4ce4b8859fc9763a96264bc5caac1732125f1b42a94b10b13f92e25e752c51e3e52f49ab5aebb)
(br 126
(k 9 15 0xaf3349ea9478a448d8fe454b93c51b57916871e26f99a16305489318a8af3352b372623b93125f090795292a42b367aa7122529ae6190525e89162ad5c848b3457a5e2e48b9fa1e3c53f8da1c4bd3f988cd9da9c0b16fc4d220ff4b3c487b7d4a5c8ad24d9b3759cd4579431aeb94593d5d9294b5262b2a7ace5e12aaf25e82ae458d5ed74f8970a639906af0bb0a683a795ab914f4f51623c8b59b344195e5dc4d624042454a4cabd0f13d52a7c9e92d21e336373d529133366a811635793d5d94f4e8d743cbb9483fd3e369561c5c1f55e2bd9a15e4e4df59c4d3a09f9989f6f9ec8916644a15722e4cd12e5d8775799a75588c30c3106afa7ac453e6acd4ac34a7858a4489ae6c235c2c69eb9998a7ae49eb34a7b0e4614f66cf4336868b85c98658d1e27358d8294ad5d967130ad5d966cd1599e8a52729da7b0c5555113b39a795ab997880d3cad21a5ca5c27ac39f8c34f4ad97a9c30d3a18695559722c4b986d1c56972d798c0c2bc2ce9ec34e8a72624d5374c4ee2be9e9566844a9c1ee0a9d27d721dc9518644a9ca5a2630d2a30e622270b21ec39a9954a172aca1c9513f85c4c596729888d9ed0b9ab355ac717612eb118ead2ed0e2b61218e7525e9d25e89a644dcc734a540fa9f298953989745d062ee26b15789722a3290a990af639474fd56950c745d3f418954f858cc61e9d6184ea144e8f632cd423c9758c545d9334fc1572d1)
(br 133
(k 9 14 0x9ba0e12a66aadae21c43ace7e8b2125c8d105b1ce6e9f6184c94a5c9e2870d1399173759c3c42483ae53e55b7ca78b3978a5106959f8c312acd8388b5454343d2f256295174f6baec2c487ae5162e4cd35d762ec2f5773f8989faed0f226a1ab52b15a2e4a5335774f197370ee5d99645b5e664ed4321e2d4b16b87c97a7727d5b333982f4b92c5af3326695bfca5c7c9da5699a870f16a529fe668df5ca6629e43ae4cd19affa18f92aa5c9625dc34294b99aaf6273f4188ad3d2f25a9088f7cd2cb38a6214993b91e13e4a9f2831dc8f1c8b0aed550a72b38cfc27cbd448532868395c3d869714a334a507939a7d722e423c973a90ead29641e8644e7ea55d89fa767fa54999550ee3fa94919fc4c8fa6e9f8a8c4c9ba7e5323e9b9cd5acd5582553e1fd4a4dd3f55a14255569926ea58bb2967e8f61878d2c9dc3c22a78a3e973708729895a948992a9107f21d5acd33856a451547cfd66c7)
(br 154
(br 56
(k 9 14 0x11b024d2a735688b58bfc399064989d2c427ce659926959d91b4cc80d2d3989abc46c87abd2a43d3ac30ab126ad2c5fe50c27e76730c74fa0c2ad2b1312a3fd5a93578b50af2ed2a47ac45593e2ed26ad6b8af2f42bd2a4fad4579762ed1eb11629d61954a3a7e8d839ab4a1ac5fe0bb8dac5ae21e8dad443d629d61cc45695e598af5e8bb2bc40d1b89ace5e226ab126af2cca19264cab5f217ad74f83c53e57af586910c3488752c53a31c8109d6889d45ac52e4bd0f4846895a3a4a64fdaf1525e6bccd3e1224b93ac3040d073b43c8b4bac456e4287a060eb4f15b5d5862a9f8b83dabc2bc6735cea9f0ea9d17a4fab526b916623d622725da3d8613f22d2eb509d22d2eb118e22c975888f255f246d86ab18e30d2aaf0bb7c92a2ecab0ff23a9e7b63ab6862ac43d4f4ad2aaf14f4ad2a4e52b43d3ab31fe8d89d2e51b9789faacff0ce578e71b7cab526cd)
(k 9 14 0x19d224ab0c25556255665c962df14e5c92a29c95879ec45d6231d868f07ccfec25c90f19e363e58ead18e8192f286b18d8750b145c6ca396297c0d7252c97a8f0343c3c9063b90f3f22ea18ad49c6d9a0a53387b1de36910ca9d0cb818918d8cb879e587310678193f3345a8895ecf5164dd2f4b80953354e8ba3c6c5888953c3cf62068dac445a3681ad452aed9646d0323673266972363e5565caed5ad71475981dd67476689fa3c5693c5c956678184e522b36f8c31224eacc48aad8e19a23d224b5aeb12d447a946b99ab914a245f231d9aad4bc4c5c88b31d4a048b358ead26266ad44cd1663ae4f61314389566ad42ad8ead7c833a3c334cea743c4893ac719a274b93d91e9761bfc748f620a74cac14dd3174f8b337d039784193759cb481d0c418e681c5d624dd0325e58c6c9790f27c8b2bb1758ae66228f031730f4fc4dc56c5d624fdf3631173993f4990631c97a56df1633f598c745e074f6690315a579ec1273756be42e6069f1064fd17818bb4b45dcfcaf46e86b16b8830cd5a8d1569722e4ad639ec274953355e4c4cd5a82469666cb51b56be450ce650d06b17f881d3d374fc5982e63747819ec23d6a569722b4af658a3c0d1b4fd66334912e45ca95772f19a31e062b4918dbe481a7e27f1b1af03a1a2e0ee59d54689668bce4bb27ed796ac6260f6951129d1124a8cd489742cd3a23ccd5a88f5ca044888f4e90f46d3f4a8972749512a23cca9196841a549112a4ea3e2eb127e2ee428d91b40d1ea50af4a88da556a3a4790d730a554a45d03359314fa65867f))
(br 63
(k 9 16 0x52c7f99a6bcac59cdc2b57611ecd5591321d673f23640cc7a5903a3822d035ca4c3368eb3959ec898b981848ab53f0732bd3b0913a9bb34b959cbc2e8e94bd213a92b2569fc8c638755cc0e12173036ba7c2569fa6ecd5589557889a744dd2acd599214ad2f12db2b34d713790a5f135687d42459b35135abe410659d54ea48c6facca3c0d9a7f9212433f40e262ed0f21b1b22641cfc46e7248d1b2374f9ea7f036bac40cab910348ac49921ea3a6e3358e9d92863a74b1828334c759a74b942866accaf07735cfa21f37acac52a166278f72127e8dc3496a6ef9176a593735e1e8dcad6ac31a225d6a31d56568c75786bad4bb2bc5c89557c3452d7257913969379fa1ed1098d1e2666898d1d075c88dad4b92b5af030ff12d34b355a2ac56aed4a274a55c883132ab1ed5ec7b29031038990366ad468ae42e55a1e29552aec9fa562ee2e68abe5e31c5755a688454e290a4c4553f7485d1d6425320a90a0e9eb9081c149fa07215cb5d3e19aab18e18f55495224b5fe32cbb6b896d959aad11b2ed0e07d4c52a43d2d137f83fe574d20e20dff2d66ad5f21158b9cc4594c839158ba068312a6890d22ad15ccc47c8ab23e0645d0745b349f93f8d97645c4ea374781c4c4191b55883a0d16ff15e81903658f925678a36955db5d622ec46d1f1716220c8f4acaca256af90ed174812656a3e5212371709d41cfd2b589215288a9331757a5445d5e5d85c94c8335e7e87a7c7c88f16252a0e7e13f3745d5e5d847c5e362649d0835895957a54a587b444c827d32af4a93a5c8892648f52b1d8743)
(k 9 14 0x989e49da269d5ca0cab0b94f82e4cd95a2e938d82749f49ae45caae066712a4e8ad498b94f8244a6a555649c5e3620e932ac55b342e53ed7819cc868cd0f966b5d5613ed75a8ab10e6b9054560e9f5c90721d628b0d7568669869d10666a2d6212b99c35031175527e688854590258c544867e27d2b34667055c85320cc3186998ab30e7e670692c5fe5c9869d1625c9214ad9a4ac4f8f7216ba2d6a9724292a2a22c7b30caaa4a8aa7d724549f5681a52a595d2ff12ac313a4c895d952a3e44b8e76556b3556c705f9595a5952f0e98aa7c4bac69e27e9520c8f2ac9724e261572520e951074a93eb56189598e255867caacb112a63ab59a4ac9092a7caac2550e4b9031f25ccfd26ad11e4bac5aebb172435215a9213d9622bb154ac24b3b4e92545456b5caaa2a5be0b4f5cc8441d721cd3a5aa670d4f8b92acc3121568694893a836388698e24a8aa0d729f10d1ccb9928b98289f8aa4c4bd2661906915e890d544bc909a4b14b93b4fad457573050937f93d0e655ac67715688ab0ab2c516532668d8b127e4235cba2c49f559cc334d22753e9317621e3621c639fe7387b0d2aaf))))))))
(br 126
(br 130
(k 8 15 0x64863a74955783aa75664a426c9f918c794d7431d066b93f355c952711ae668a533466aa58e0df4ea7cc959846dae31e12a5335761ae4fa17351075d9af29252929175d9036b89f94d23213254fd85728111f619722462be273917247d1b66d255230c5d86757855c2c8d27d7229492a7d874908f5d89d57883a7d7241c7761ce62e11ebb08fa3749528a74eb0c8aa4a9cae60647c40cbc11ea7cd53d8fa5e871868fa5ea723627dbf37109919498dbdc334c3a4861cf430d1e779cc5d66910a945e7226b5122f394a69e1be5d89728e7781d44598971de0612aaf34e2f3989ac4162bb8993f2bcbb2c5864ccb1c5c5dc6c17c8b40c557246d1f13e33c8e12d1)
(br 148
(k 8 13 0xef1ea4db1d7212ac75682555ac710956acd3213559a643dc49abd6626d8ead2a592710f722a5dbbcc75c95d136950e67bcd55a2ecad21e8da2ad75483dd3661acc26c879a89a8691852a9b63ab53231c5dbbc5d8a96bc6c598bb63c2c5249fc2cc3598951ccf763c3d4b3116612a5dabc255155db5d5217683a1e85a5420e2ee16674ad9c619774b0ef5dcbc43d66e952bc434cc761884acc2554ac3878ab295ae0f535deeab2cd9222a32aa46590e4a9d2a55d87bc5cc70ba7b8c7839370f29e23e85d3c87a6d07aca5e31cef74aec979eed75ca048b8b35284686d4baecad8a883a1e8b3bcb322a8788332441a561aaf1dea59d8ad152868ef4362a2ec54c3e6a9b21ea598852c5c4aabcd31664f52a2ce630f08f8baed864547b8af6487b9cd5a22a955dc5deab1)
(br 139
(k 9 17 0x6559aa52d1524ace4459ee27cbb12e5db0e5a811d24a869cbc3d53e34c9f639769596bc420497acd379ec0412aa51865c95f159c83dd1ea513e5dbd65a1523a94b3992ac425586579ea1239cb0cf55891b0c32ed2278cb42568a0ce47a8a95808e97885792e4594ccb23d633952d344952219a5d95e1173f3dc8955a448a94ab19c8af3344292f46d4b3d1ae23cad2359b1580b242ede20b3245454cabc5d966a5808226bb548f70e6cd17713558f52e4cd59a043d566992c243cbb788b331cbb80a961609d48b2457b5c489a278bd4b90f24a9d223c2ed8522514c780869a54e978a953e0b933997490a5156cd2e6922ad1b15a7aae5237104193f46d22b974d8420d72d119a35ccd5d87aa54e923ecd57834eb32f1eacd09f29ba572f11566b8bb528bb1ccad15478956912c6a55155f014689d344488f57885f43da2b90ab3452a4bcb0ba5720e6953c53a81066984b8ab2749e5e20655999c81a36cb15932a3c58e3625d1e774891b0a3ac69f53e92808e9788e94199c8f2068794b43d2ecb40a94669d246d22788792be0246c63acc46d2a48abda2996182e53e56847cfd1b11f6348d843b82ec9147d869e2d2b0a3deaf129e2e4cd86874d3de24fd4353c23d2223d4a23c831c57347b0ce56335)
(k 9 16 0x3343a58e40cc753b0c30da2af1ee186d14292a7aacc40cf19c8c78485398f039890931d038086fa44f1404a93bc78a6280b1c808c798c0eb2a51720cea731d8612ac75d8f52e53e808236ad4d9394055e2b59a2bd3ec72264bd452455e7aacc538cd63b0d321638dd84f112f8dcc489ce4819ee63c054a29c5395e61a445798e6f8c781a2a9f14e65857a0c9b63ab463aec7a9618a89fb1e2739176579ef0146cd48aa6a41dbe227357492522735a8881a0f3b1225d9be16def139c8a39770d1ef35988f737cbb10e37d4f0310337d0e15adf53c5427d5e819770d20686c1eb2b122653a2a2ad2213b1358841d8e4d606cd1ee2ccbb2ac9b63c4ea246c2ba7114e81a2b1c40c361215e7ba273522666c5602c918e31e461ef235984bd3787878cb4699ef319facc78a0247d0f10fae84ac3e92194d39fd6662c75284a9eb594c5151ea21f371eaf798a2ad10b94f9075dc35622cc91a2a5464ac74359234c48aec43d665dbd443d66cd30c698ad2edbe34e7e30c78aa6b387897b4c398b941b7c2e4f17ac3ece871019fa5e4fcd38f8f12e61e97059a2e7e136659cc9887366ace1e14a56acda737066d4448d3e87cc56254491dc4c943d66f708b4bd7626273879eed70ad32434e27019b91315ad30ad98c567e3d52514a30cb34ccc61e14ab330c34cb32edea61a545d8bba88a580c4c98aa2cd8fb1e6b0b))))
(br 116
(br 130
(k 8 13 0x1231662a58f1303fd62912ed2b5482c52e57cacbb5e847e9eb9107459564da3eff11b1363ccc948b331e7218e5c553395c89baccc71225da02a92f49a8a19585f2857620522b91015998e5eb0e8a24abb054d1e733f1515da6e4e433aa49787758aee8f35139a98c309b48a366ac7898256722c66b17048ce57224562a90a980af49c8a19a8a95589ca45014d846936a161b1dff1b1015489b2c480858ce67ea908d54b1e2645cb31768d8564ea46cd58ea1618810c794875a4854a3672a108b2cc9fa7ac40ea9f2ccc7a4848a342c5664f98e759a89fc8d292c73526e8386725cc734e9f2b40d8573150815d9721a6284a55dcbca88bb85cfc69cad66136812744cd3695a858e13685a057b09)
(br 118
(k 8 13 0x2f42068ac745c2cdee15d9a8bda2bdd5a5dc4c5c94a4e4ce544a1569075dc6caa8a152c3c98a1e05e953518d8b32f4a97bd1d0f17a77aee27250a913634d0eb389917113b0cd459956a15788d26cd36184f8a93bcfa15f49468eaa10550f6339d66a1f4579168d1767550865176550a73f0ea41d771b22c2c73f9a8b1cfe468b91b1de9ad8e8e6740d84598ad2349b6383ad25de18e7511a8b9acc5731510f528a522aad0d3348ad8a94b0f5155e6189b0f73d8d334acc59c3ca9aee2721)
(br 148
(k 8 14 0x2bc5988a92b0f135455068d5789734c41d1aaf09923506c761846dde15d8e9b10720e8da6d3563b0d76a1098b1d367f88aa6b2157ab44598e9a921106a115aef0fec78a863a6d07166499063dd5631d361165954f50c552f2b14e495370f085a5d561872b0c78ad3d07508a794d252173512e83994a1a42854daed02b91fe619354555e4946195f15045ae4af4195b358b91330c4d5165d8834eae5662267fa0cad0975ca26bb77ac42b49b899722e66a15ebb2b50b20e24661569769ba2887845a0d62ff176c312a419762561eaf78861a64a72bc5da1e9b92af42ce1e5d92b1673943c77aed4243c831debb588c3216b30f795a2e2f60e8309b5e90b59c3c1744594c6785a0ebb788672b4bb176c31360cebb22da6256832b419ece83aee1745045bde173b2725d8ad2ee8a3bc69cdd0faac4e42a5)
(k 9 16 0x48d8e59c24878ff96a54858cd8bc948b8ef2cc8116723848779373de570b0af2e61f179290f42d1742421eb33be1643c69bc62f251be7b8bb838cd1867f1eeef0819e9865cb4e2e0c32cde279176598e427c25ca68b5c897117075d89712e9561845c5cf713a4ede267599a46589741c87c5ca6106cd2569dacc9fb0cce8185c869aa522e26e8792b7bc2c3dd0facc5e4a2a4ef27e4ba0f0b08d45897698d36194334d5f178aac47fa2e09b7898e19c8b7fc3c7fc6c286ff878c310aff8dcf4548af2a5ff2d8088da6cef085081a2aed372312b1235c502bba2c2e12063c4eaa26ca9a288d1769ba6c8c12e5da068a3c4812e421e7721cf23c481339161e441986692052ea5a6c2e424245795277c5c103095d937458a2a6def0b92af415e1d572b130e2e3dc1633b4c5e31705299aab7bc2e4a37cf718ebb053de2a529eb94f88d2e4cd25ea556c5c294ab2e67e1a6c310230de2a512e59dbeb94f8ab2e55a2549f9be33a9433a5c19d9a5c87725c7899d4b675dc2e422ec8d9bf371bea71324acad46b1c0ce2e51669a5e9e2ec334c3b8a5e7e34e6f0b11a58829a7c5691b558d312e57d8ca68d08b9fa366995eb15c857a359a13eb918e57a84668b194d72812648d9a657ac587178a898922a930c31d367f83c4aac72ecd36187ba44ff54a042be3e8b9ee18e54c4e5a13eaf30e2a9912d1373f4b9135d91325ac3638f13fd5e7baf42969fc5de225c9faec559e2af37e427ba960335))))
(br 111
(br 133
(k 8 14 0xbb12e3dc808ad9fb1d3612d4a535b38339fa1c23c9b9fb1d771310117a7cab41dd5b774b85caac9b1729f2b4c97b8cd136204a566d0c2ad9aff47c5c8cd559135d89a9d489a0489a95373f6382e53e8b13e1533364a6c90aee0e532660ad29612bb4381ff2d5896af9434588a7a7d7256c84bd4b85cc34f913e66c860e1729f17aad21ac97b855d4c8fc8c2ad9a7fccc5c9215691f55cecac8a520eb9908ab66d0d8e7312951486c4d762e4bd2d42f54abb4386694a3fdf2b5095c366a1172152ae414b215c88125690a96122b626252f922b137faf52e21a17a4f9174590ae4cd838732b4b5102484d152ae5ee83)
(br 154
(k 9 15 0xaf05dcb4a9c3c46ce6270d0b15792117656ac5722b44b95ab91a25998e9b26eaf89c54132b39c846b1d5a31d76f5059c4dea2bc89a5eb914ecd868514919babc5390e4f8a7c851346962b90c79cac2cd8ac8c2d4b986a2a455e245452c4e022e4bd29c5c97a53b1ccb0c68b2b88a92b3361a2d6269919a89a04f63c44e6270d2c231e73154051a21ef10398ad1d5364e50f45d0da31558bfc4e552244a123f01469392469f325013881ed665898e9115e58b242358ebb03daa55e599622358f394062640480952c72f448ac5fe1ec4d83da6d52c708d45838b2552af0712867228f1b2aa9ccbd22b3242226b39cac59a15e599771f1772918e29e4739055ac53e31e725dc85eb0523615a589945995a589d45893731d5a551629d2369587886a37455785696a58c3c5692658c6dfe176b115b03056b1e071f13a2c66e7f88715b2163c3dea28e832cc58a630f15e6390f40d395990355c7c5889bd8c95bfea21d4c92b6c21dd2b126ad2a29b98c6c6495a87c859af9)
(br 84
(k 8 12 0x485254c45d8af4c5930d113808c986bfc2c5763fe1e176b93fc689366488d5dc4e1b2925e4be1a5561e049cbe1a24e0f4557831e5b0f15598859d1e5b1b16aaa9530ce45c0d07a2c8446d2b12b59d1c59cbe025144acc5930d6684acb466c346686396c6dfef90f90e329406361925d1c64248672203212b325083d4c6389159d8c48d3e3653e4291ce59a2731b13d2acc79cc8dfe2ec31e4ac9177291379ec040f6af0f69d3fece2ce6e2cc9b63ce62705)
(br 77
(k 8 12 0x8db1d0d11342489c558e86b2408b98c55a2b11922c45da948ab26a62b489a1e773dd6615387a1c7a88d8ac4c4699215a6952c858e11a52c2489bd41f4ad58c55a2132b308546ae48997222ab946aec57b261b2911b3b9ee1539cc6c5d993290da13f5140c958e27b1b454215772968815f2f808cd9cc6c89c9464ca61a15e27d6641cc75da8427d6641d76a50bb7aac42c59a84b2643050831ce124148497657cbc57966cd868f5334638a1648c924d5b0917632439bd56224d2931d5b0790831cf52125a90b1c1d58e54e127aaec789323352f3b9213358eb3099a76624b5fe26e7fcb5217aac61e3240911e52aa731d933119225ec9399475993751d27090a995b2d58bfc639013255e0eb2d1439cc1562254850e6a1927550e63ccb55a1bc9331d4759b3636f9)
(k 9 15 0x45486b244f88357af48aa1a5e845c5562ff16217256c5455bd58e3d425c8b58c55a224d7a2ecff0935eabc419565dae61b290953449f5784f9224189f49abd7a32490a7d630511b5695658824d5a22d63217a8ab2c59af918e0f54fac47aa26a5908c98690143486b24b17f829642c71ea116b18ab442ed730d948bb0f590ac60a25e8189383c850f08b90b34878932c636ff7c85db24b119258bfc2cd3a3d56a25d72648b54c890a26f558ca44bc9f5d897b3497c4d66227034856305156599555685889356c859a20eb125e81a0ead26e4ec3dea09387a36b52c5fef9a89fc8d8b0ae222cab2eda3099191348e7a2b3234162a434335f23fe0b1b4545799a58a0b239c85dab433b24556134d10a529ea8aa5e4556359073848ab6693b21caf15a737abe45d8832669b9cd5f059088b2ec0a745c8d0e2adfe630d1559925d8c73e4d1569cd1320a2947d18e7b9cc87848c77a8f75c87bccd2b57a268315e868af5e889aeda293949051f22be023fd059cc3418f3991a0b1503268aaf2e61a5662a7a85895af57c820d5ecd04f9cd5e55976f582c845d878af4b12b5fe3454a43441af55e16215e832ecad90c55722842be0eb93e428576d122a89b1deb29a185ca270d0c91165daf68b0921286bfc8d94584a1a15a7328aaf15e58b3456bd642f91091a2b9aa82b58e5e8832ecad68c24f9a285d95b2115b0918f137aca4242f599894c7d065e8f544d762ed621769527c49be448cff50c3420ce2bd57c16a28d)))))
(br 101
(br 84
(k 9 13 0x19e06879eeb31f29711747aec206021dc6726b1b7ca4490a361170343e6a4d5ee2366725e0aa51332988ba2d6643483c548aa031724a43e6af93988acdd0726a48593171078aca41925d97a4245d2af920264841d76a1177212e8c938897192a7243370d25292346c5d079cc168a4a43261a4ecbc9710d41456922f93784899255be4ef373dc4850132882ce4c94e9571789abc4b4a1aa71539a260ad4696264c55011930519258a26f98d85389ea9d62730ef1326a7ca4e1eff26a27a3bc3d0794897a423fe267bcd602116949e28d95e46c7356cd481a364588d57b242bcfe4d5220738babd1a47ac62a1ee9922a7ba341c56a328650af3dcaa774692f3dd03351ee4855ec91254e44aa63353b8b511a207474ed3347996c2246af27e0eb186847aeca1a1e81913486666722e90a2c878935dcb44b52149535398ab89abdf2d7)
(br 133
(k 7 11 0x869f2d724235df2ad04094b212556a1ae52a555a2c4c34f93759c3c1030d6b835cee735895a09e3bc3452922129a9bd4e7175590f12242b248492f7a9cd66f72264cd0f45dea53c4392f2f84890a540e69556884a0542f9435aebb)
(br 70
(k 8 13 0x1030f24ac3c9706899e3687880cd606a522e20a671fe36ab0f94890f122f7398f71ae35d871b1314d52f48dea6bc0cfe45ac41ea89a5e424f8399571b2367fc05a2090c5deaab819330e67fc3d030851cdff1b7cab48d846d5a87102911028da962644d0743c4862639c5dea1038dc14951358da94819f2ad22e7c8f220b0345e36b16baec3c62a43c830e683aec2a7159491576ab4a2882a46f55890f4054a64a2c8aa7e4220c9092917656c852a7320a5862a46c8ace47ac3e4280cd62e1947892164962772462ee5307868bb12f35162568ff4a9cc41e4241d0f3fe528ba0c9a9ea5091222e534a89125cbb3bc4df2af)
(br 63
(k 8 13 0x10d0bb25f03849fec90f532642265a22ec87a661b2907f9871b688bb35e423dd1b8693148c2b5eb2f81bb42ccaf4e86ba7d43050899596ba632321eff8685dc85133fdea0bb35e3690db490bd4346364be067d82ac412aaf4de4252c97c0e261af2925a94d1c89a0ea6cdc89cbe1e1874d4bc7fc1c588ad439222c5862c5ff478dbe42c457c548b9485dc4dda162d715e58bd60a2d4899feb186815af72ee268dca48aa268d9eeed07527d5e2bd424851b3dd63056885095635d6305818bb0ab89c0c3d56a35d6256c3c4e52589a6f1b7cd0c485159b91528e6bc4e961eb2f434166ad35dda58c4dee44c89bdc91b5e062cc731f3370ed3e55a5d95e0b3a3be523130b5244b1a3b0c2b4b17cbfc51d62d78d8d713258b0c23691898b1618ad7a8af2b4a1ac5aef90af7c98658bfe1f35)
(k 9 13 0xb11fe6b9cc6495a489ae4f1476199c4e92222ec335ce6458a745cd727844d874733c0c25440b5ca5538a5498c31fef13d53a29c8d9e2b31f2ad1e2b1488a535cb145c3c1ea78a456635d6a122d7116f558bdc43dea102a51e28d92146d02a1122b16baec326024a50f7a9398289f2c48d95e958a864962f51178abb50581876c55051ee1ee5dc4c57c56ce3de2f2968864d1499ca45a8c344cff58b461a2d4bb09d57c1413ead2edea618ad142bb6bbb42be2a35e0a2bc9d27c8b7aac64246cb124281a1e8dab449894c5dea11eb16baedf215a9720624e36bb0b32ecab1565dc6df29115a58a1eff08bc0c7fc3d5a22d622c576f509122a7ca5d5a3d56222c4108b76902589556a2b4b15db5c4044ec5c4e99e0613c5a99e362d4b187b0c4f895245f23e50f143051ee87c3487c56b22364550543eced10f658a2c90a7e8647d2f1ff0f3de022649f0ac9eb0f4cb0c4590643deab18babe6a71)))))
(br 131
(br 105
(k 8 14 0x78af4242935e962b9090bc69a43515acb0c45521619eb0b24214ac70bb38af5e20e256c843895ab10b15dc35722c4bd4842bc4e4e2bb216b30d14e638a55ebc586136bd16a2ed430d17721849153c42e4a59c97656c844857252846c855ac77aca4122bd38929484458a563ce4489392ee43455c9154842952a2958f39618c71725dc85eb051064884b24d762732922f2d2732127a828bb90d147892548542495635961857875102855da8450a42b5849212bcbb08f509024e642b57abe4788bd8484cd0656af62a2c61a09958cb5f222f39828a3a66832b652ff)
(br 133
(k 8 12 0x10526c2449f82ae482af4478ea48878a2af54fac45c9ea6b90d3c5063c5211af0d0a92b454a1656b912345af536f70a12949110539a7d721ea9f3247f99b23192245723e521569cd361229b2429f61b1c948a4881a2cac12a45d0d2bb1ca62a48cd72dec31ae6199ca7a868b0830c3294ce2e4a545ca686142cd2945c94a7919a5299e8b639092f20420e97591063e4e6ad968b1414869f2418f91f27145b342958e2c5a22c5297cbd4909f22a4b186b5e66bb)
(br 84
(k 8 13 0x1053b5234eccd0ce48bfc3b5055c87ba2eed3e5ae9f14a768d73989f91abc4153e2c4ed15ef96b8494faaf31d9235c4f9ae8b20a3e59a4cdfec7318435156b9932922a969ee3261aed133484a9c6d930513e569ae54c42c852564be4e651478c95211930d1924fc144f9928518e35de215157b5cc986a64ad91a6c1ced691890a5f291232072f43bb411e8d21d0b055c82c48d3987131a4729094c550d4690d4b65eed25286a4af96baec1c4ad0e2bb10d76933949f33b5788aca45aa4a4bd0e495eeed0919c93325648c6cbba2c15724544ccf786a2b290f74ce1a4ee4a8abb494a5a5564292be5ae20b3312976a2a7c93982c6dfe93)
(br 77
(k 9 14 0xbb0f776a0ab90bb76bc43d44c976f19485d9631b8285895f298aa542ee5210af7085a4c6e0a0b1949fe8b252af8a8bb2461211657977291ff1578af48aa4a7f866c9466c26461ea8a9c4f11ea8a9e36710648d5af79489ba671528a99ca48dce42848192d460ac707bca424a717bbb499a369cc1572284f10cd509e29915191a0a1cc82ce515949c55e4152f10550a1494909979c5760c957ccc2567239c3c1ccb6ccdaef70e2bb1764595f152668d99a38c8c50d518d8cd9982bcf7639cc14aa9393a9921d516ff58c345e9590f7a18f7acaf4c9428c92f4f55685c9fcaf17a64b1c5c9153d5622bd7a2c47aa34952f5767117243d7a648b9294bd5da142bcbb5e8c92958ead948f717a1cd3eaf133acb1c3d4cd35e865e89f5c8b96395913e91d0c93579c430e367b8bd1725458759638a1a468b1871b5da160b21242a89253d4ff5887f87366ac496a123259aad8d8286cd4ecf5398cd3d532564cd3d4e2b10b1484e6ad8788526490af432642ad6392d4852927619321a99cc931926686d588cd4c92156894a0c7324ce3515792512b61a66545263347aca466a8a7ac868671094a36514f590d0d428511ba39da4251b49ab576f9)
(k 9 14 0x17af71631b272af15e4f8f95d8f93fd1715f059cc34768af12aed4143fd16b19cc540ce9322e367b98e126ad1723e5ae6189549a857621c7b20c5e9322ec8358a2c6891b236f14557a9357ca4285762c51648cbd12b2912a4590705578bd1ee52d151cd5f051766b986f94f8bb2f41cc8b82ae4948bd2e49d82abd272107331c41642b9242d74f8a51a4b110590a2a9f578f935c5293eb92c4949da2662e7f8b126646af458af1da3b52921e90be5ea46dfeb509cc35da4e46b93f218291b94ae5260d32925a2be1a294af90cbc9f07aca4e24a55ab11214a5ea252a12b5aef95d9232e47f89f91abc919feb115e7c8b9242f9415234f9232e4f525291abd62832127a95e1eb293b4879098dbe56a25eed5ca4c94921345039787abb5054f86b9eb29415623d4af12a47ac494926ad7caeea27f082ce52b484a29059cc8c53ca5723dc5ca4303091d16524a67620ab99cb1d061febd1058da2a46e5241642b9498672530f13e76c0c4866e28a839491b27672c761897c2482c549ea8a335f22860b2108ab5c338ee47b0d425296346c68c255b295d858e2f391fe414855c89f15ebba282ee0ab922e82abe730d1767b8f79ca663dc4acce6b977058dca4ac8ff3b495a6705a48a117657916b19c85d98e2555ea108f1fc8b5d84a9755eb194c544197656915253450af4989345977055c88299d0f252c71458d8a5b1abc33a3657aed860bb45c14f9668ad48c7b98e19c835795a1fc8b116af5dca45c88b27d5e2e4a15dc1421c735dbe5eb21a19093d4c72c434442a2cc794ae4588ce878b13b6062524e60aa763b0c335057c9393c61a1f2829ccaa992cd908c92b47ace463bc652af0af2b5f21431b4860a2bc95a847c9a2ad94aeea28d)))))
(br 86
(br 141
(k 9 14 0x58c8cb2bfc3d91a07f1ce8717588638c73abfe63351a29888735d4235cff5894735cc718e6bbbe272917a3bcbd3469a236465365e34cb317a9317a779a33d1a2345df1312631d4546c842f4d1a2cbe530915e6684869b0909098e9b64b364631c6393d54b241a7539689b34e7abd7fc046b87bcd553898899ef359893126b138a877234871a6599ec9326353071344a17f9ae57cf45ca626bbdc2d4ee598a5a8af77785db5c59bdea713145548a526caf68cbe52234d326c4991aaf09b1525da1e6b13034a557654d36d790bb41cd4e4d47f242979ce6e63877ad44984dce69390d5477c96121cc43a4c39ac5fe26ea393151d2963d546389b2468f2518e51cc74d8b528e9c893908932c4499fea1c09542a4bb2e8bb5acc50e0c751cbb6926e639135116663ce52335899211314852a3250a9b3bc24e62136c925ea6a4e43551654993677cb4087a192671b089b98f13a8a424dc39a9c4c922c798cd59af9)
(br 151
(k 8 13 0x5497a81c4d311ae57871346261ae898bd5cd44d187ca434d4a2ccd343d5e0c63989d49c3daf21098c3d3e12b94bdd0f5989aace2e2a224c732666a69cc6061669d1671709d76c0e42f515e5d84b8e7338584b9269d4a6264b42ccf29695e7326a769924d4ed5986b99a7ac853149a746ba2698ca61e262a8c4c7a99a9d81be47b9264b49ac3cf7059a94c990a074539810f3589c0d1f010d124268d654a2ccd348d595e839c84bd24c478e6b3649210af1cd9215e69c854ab32621864abd11a5a94ad1948495769bd64599774724ac9038bd6a277a4df309)
(br 161
(k 9 14 0x1de578bd45cef7bc4c878a915ebd89c945d9ae0ca7f28a8d578d787a06274ab26caf10e6baee27210ff8789ac3d3e4a62e26611a837bca50f0879ce624ccf794c2d176387bc5e0615e5288358c5c6388d0af4693e2f2917645d3e43c41c5d8eed90bd425d7a639314d4638735ecb61e113638c75285dc4d7b2d0c910f298e6a563c861625ac73de461ee57b247fa6290d3418f21528f740c90abd934505dc2d4a1cc418e68d57cd62f010ff968cd35e423341cd8e1cc935dbd62e31c26ac79faec339293fc3fcce4ea4d2e19a48a0c23ca69b63cce2621cd751d25484334f5ba8f59093d92c5e0624c730c94d87ac853149a7410e39937217a817507216688326e26c70934fc9d9c866c0439ac65a29c63a6ca5a4c7398bfe1ef904fe62bd7fa463bd3f27ec70bb63c8c9fa1e2f5763347363824c8d90af55f17ac8c7162bb15e1065850139abd1a3345d906b91cd631727e8790f31e430b26218e7b42d322a4bd2bc9fa62c74689758bfe6a2a6951fe43b4481ac65667f310e635d5627ef563873030a0d1ac757c85da0f2344b12866620c932867e970d244c38b5d7a12a5e9c47a9723cc84a14687f21c7958aec7f9724d90e96b1c5088724c7b2468d4eca1908419269d9a47b68abe5315)
(k 9 13 0x1033fc0d31ed42f75984850a8d63ca43fd2a528a544c87852b1e26ff9ac047f9a63fd9213e31d454699c468b958c5c698c73d8c74689734d62ff9a868a646925a579a67b063972d312aaf90a3421e954d8899aebb2a8b3255a6b194c541ae68c3e52123352a4d11a24fcd398a562a10f69bd445cc769abc579a64fcd30c73aabe2a54cd38794c7a869b1d5e2bcf54f99c2be3e81869aa6f5879ee42ed0ff40e3e2bc31e42f535cff1529ab3463a527f99c6b8cd3d5314e8f525acd6392d4cdfe7b878b5176ef8b87b23d650974e95e4a4ff33a5463a527fd54a8bd44fd0f4e9fe19a9d2bd8e2065b61e9d10f4e9feaf3d83f954914793f2acc728f29266ff33cd626f9058d66161df132c65234c2c5ee63a1e8181cdeeb14862f351a67b90f296f75984cd4b7ba94c963c2dea1131ed8e5e8a177ca44c8ef14248b1c112c7acc854a19ac764839b1cbb2457b0b8484d61e81a1c18ef59a89f8bbdc285ee2073534e623dca91eebd40ea3130d32bc53a9873275031ea779a7174f90f4ecf7217684c57690a670b18e19caf122c799c4c5d8e64de160e6c712290aeddf0909fbd4d79ac0df325))))
(br 141
(br 76
(k 9 15 0x35c4c498b35920b14d9f4cd4c5af0d13d618c729c6498e9b66c548198e2f5ae40c59cbcf798c044d89b66c242c5866b8adcd59a26ac308d64b362a24a3de634d0b16199a30e633578898a8ac915e2558669d36031717a3366a0ea30d233529298b262a2a72d1173d04daf439aa67ac91315e8294fe39a55860d11a71739a545ea167b4d8089885a8a742d367abd84bfc31e62326265553d17a5998731256978697f8874bd86670a95a986d7788c7131324d74d92b69af42cca731d926bbbe1329115648d324c326533d7f887c342a69b5e9a259993298984a57a9b2adae254c712a6bad43891669936bd1de6993731c48bdd36b398bb45e84721d095a893202d357843c256634c9b4d45a96657a542d60248a1d862cc515665ac2480a12af978911873109b10ed3968752466aff58898a6b0f0919acdc1223391ed31627f6182d89ebd2c5360ea4893c9a99d67470ff9c891928ff43e5212554a6c69936b3a387543c59936919ab1e262bcab13555a345abbc19d6aa918e126af31cea48a6d9af9)
(br 66
(k 9 18 0x22f211ff0917659c04538d71af0912f84a63014d88b2cca7176425ae4253180a6eca4062e1654dcf498861a9e7b09455febd0b318e9b98a2a2429b84a2e11554a6c3360284aadfec90b930d76648a1176ef898ef0da5e9a3471de1272b5ea42a78482ce1ea513d5ebfc599a25eb0de3291665d97a6892f4d87bca492a53478994544c5e9933d273157f886a6290a6c9892164aac48aa22f6624be42bb6b9132731505d9af3197c3443e7e2da9595ca45da1e6bc8586ed286698ff176b9549010eebb32463bfc3b8ea64a034717ad74d8b31265d88725648a4e9e049a46a2809a2b32ee26a90753b90e7b97235d7a21cd75da6c245664097a2f6a2d397890aac31cbd436c26894390890a94bd80a6c31cbb6894f908c73fe02a90812f6c24e4bd80b4cd22cc7b98e9b0426a6a4a4566d3122a78d1a3881d1e2631dfea93d853af414e6735d020a499cd755cac9b50853d249b4889b68ae4478d15c913508c74d89b285aebb4695148431d1733a848b94e638d111aa133cac5e9a229cc7a8853a34d326e922ccc72567291046cfc9b638d38baeca18bda8b5d870505da1ca74992f1668731d924c43f937211768ba6e2469f056182ce0a2ce5f370d3508bd2ed374721e43d2634e8ea78484068aa97f8a1c95291373125f37043a6d7a24d6a2843ba6d761524d9055f15594a7292b4d674709150848d1cbb5483190e5554549502a94d89d2849128e9b5989b1929155b1e262ac8d0a724566ef0c755863a45665da6d9af9)
(k 9 16 0x1de295e280d341df31668cd808cd8ab246b9861aeb10b1b0b0e2a0b1b1b342255b66b0c979860ef6158b5de33517a5888122e6bac426daebd1392a73154b262a27abd8489688b2a67abd80bfc1cdde6b8ef344bd5d90930cb10c74db2461b5c51e6a7798f138a8bb16a3bd6261b5de3291fe618bd2ecc36b886d3c1a33986b0c9c97678cc41cd7661b5e5e324bb35c8686bc355281d444d4ef5d9af298993924a913242a61ad77bbb4a8a4a2ecc917ad79a90328669c344d8ef3513a2c54a46aa6720bb2a91330d2231c6199d9b3514789c9481c244366f011772921a639351930da2869c369e7fce6be4fc5d8b9136b19cc345daf42e5225db448999a34e9e688bb272a94db1e664d4142bb9e8bb948913366b6119a619ae40cbd84c94489ae7f848a8586136912846498ea966ce4da1fc2ce9e2cd9aa90d75d97a3dd669b212d305ec24b93368e7b8cd2e58e2f5ae7b0d15c8d75da343dc4d9534f669fe17a9b6bac4698489fe6e1225dcd62e1bd352958e19c4d5768d26c7f6bb0e930525e58894a629a9e468a5451cfe45d76b10919c8912ee8b05618c951c5d96b2f122648a15dc1612202b518639ac5fe2ec9c939489a7370b52ccb13f8b52a5a62ccce2449b5dd1c245425142468f2512335091699294e5370554b1e260b3488b52ce0222e9ba6ab3649cc2cd22808a764a2c2c4589229ba3a2ebb15628eb3548895399c538b354b1d9af9)))
(br 76
(k 9 15 0x1092128babc8bb4c45d866bc0c47d3f5786195f154258e4250b69833c7e061369eca4849eb0b87a1c17a59ca61e0fe339aef945e064fd0f35d1757852922ab2cc48e2a43d5e4a6129b10f94a6ac309b64c2ca3a7248be58e21f29166619f34745c859477cb1da7132065789b638c7618a68adbc66ac38b8d743c212c955b1e16cd1ae2f61e43d134edda35e461670d1daa92f4d21af0d2726bc4c2cd3695c3c6b852d6747898af2ce1eed3d86ba1eed2867ac5d3e17ad718e598879ae812457b093d616f722e34caf94826cff1330c43eb2af1033f90f3dce657b5c4189b6bb361a33486823d23358bcede226c2cdef0b11622c9f2cd3b357a87aa2caf22e89b4c9f89d6b9a7037cac44cc84bdd03778d75487723c7aa5466aa486a264ce12ef5a878a544a8f15e9a2710ca4aaa55e1cc80a1a1ce12f70998e70d7ba1eb10f9948cd3d5e22f6124de264dca73dccd2664cce6d707750a02c986abd364242f61242c5b86cfc20335435e284abc3990284839a5481345ea204bd1ead17889b86c3c5451a4066b036189b202a907a9ce1610a7910a770eeaf0ee734d93109d3b8cf1310e26ad189abd530f1097789d2026754c0c10a39c366210aa58e70b7a895a9239c2cef84bdd6645d0f12287c4c5789126b391370f89be43e447a7d6a2731343d66f521630e2ef1094a056621ea3ad5f20cf2b2630f5ec25a72f)
(k 8 14 0x4ecf58bac4cd4142f66ea39ae6690542cf558ccc26c89aa67e2c4cd455090ce3e67e84c4c26e1305a390d1093bc4d2f25e2862666962ef16a509625e91354cfdae226ed0f97aac42c75958c546199a58bc62ebb1527782c6a3056b86bcf45d87f58bd47a9869892fb096278cd62f0321642503ac90b0a94897af98991311781bd44cd3685c260a0f70566b1c4bcd61f2c78992f22a89cfc152a13c53e48cdc52df28a8ed3e62747438a39c47aa2617b4784a460ad308334e162f62e42c4d5664189aa7cb178c5d221622e5db0d1357a8f558c5c2f4d384c168e3b5050918ba0ab19c8a52e47787386a06b1042c35094daf5aef7))))))))))
(br 133
(br 116
(br 97
(br 94
(k 8 14 0x33acc26e73599371b08f4fb7c3954a23ca56b97e25566404a1b9459b5d36112a50896ba7cb32fe4e27dbe7f0479dc671e30758883a0c9b528b320e9b26e839aea58d86714b1d0ee8ba0c9f0b32fe3a419365288f2fd3ef19f8295072b090a0e8b076fa2c5160e117074a88f3c53e2428da8b07136f152aec3c53e5454525475414a28eaf123ae55892112b2bc4488a048ea4223e4f010474191e1a536f152a5c8384f9ca80cdd1e12f3f41d3623478a649bc0478a7d7ea3)
(k 9 15 0x2542430745840afd3e4aa8c2048b27e3c66a9f4c88bbf5014aaac939358d92ab31be699225191723c77236d74583baac9aa7c838f14f893c360a27cf19a9d411669c360e9aa057653c771ae4742ec167e8b59a844693625c3aaed421075da6c5da8502204479d45f9ae8d0a2c1d0235d1aa10ea8384392f3f0bb1d6670786a6d161fc8e9ae204759fa2d661033526a8d10791a6a75176ac9271d66b054fae45d9164b9152542fc479fa5d45cd4257598aa4a35c479fa919aa062e49c4752e518789dd773f0775dc6c509461dd2e20ebb4ab4c26cbf23c87256779f9598b8a2c766e4ce0e8b86833c6c474d78d9fc8e891bf5153c67e8b5993721a94daca28418de3aaac7314f3aa3d233512a4dc8c9388f2ce9e12f4bc4d1f3b8974dbf44d8ee08f2ea46225165225c25cee8f1ae4ba6e3aff72ac41fc8f25e9a4acd71be3f52f019a884a0c8f41cd70df3b9366b8a1a674d474699be26c831de534583c85162ec83a2c970cb4b8ff27091829fa80c5c1cd7651516518ab4d603214a89a873908cb4ae4e4860f4512b84cdc849fa22e42b90d39b8a2c860e12f3f49c25cee1e48b41b7cd395bc53e11778c748ea02475014acff271214d5658e917808856bc6d6646c599aeab23a25cee8ca3c1dce60b2970539b9cd1eb1093d866a35d272c652fd1363ba122c6522c63a2874d0ce26c97a1cd622ff0e64bd2b4d5214b92f5d9495144191f3593c05caa5))
(br 89
(br 132
(k 7 11 0x14580922ad101569222acb9509d42ecea42937569374ec4451442d25020ea910d7428e693a053a564510d743d0a5da0543050e54e839c95273a8a14063a46e229928a1a443a8c9f4450a0e723237114c90127f0f2ec9928d02bd0a124487a069a1ca9125681ac89fa0d498291b4de22285114863a5149184da06434d0ab9fa4e9bc7602a5)
(k 9 15 0x257294849fa1e7b93f032adde30f3dd4b3127e4d4a57bb34204a5878a57bb5c8a9119893f958cd1dc33a1d7672855d5c8d8a578cdc0799fbc54ab78e88e9499b8a4a9652444a598c6dae29494b34e514a296522a33752e6ad727e5b8b19a89abc48dcc52152c75ef4f0d7879519388110f48a941b66a5da1e72ac5fa1aebb14a8e92912129a951926a98923a4a6daf1b778bd2a49d28472a3a6bac41434f6ba04489525097a23c4c6928ea6c5ad45a4a4562612569899a2f452d372b906a56b84dac4a126aa58ea2def250a9478851063a9fc8b509054e87b9d49d4f89d13b0f1054e9354ac6c4089d5b86f252814d6368b6b84ac9f9aa059a4748ec1419a8b3a8732968aa4e750e63f4f13f9165d588f735d011ae8b40cd52220d4b1cc535e22564314cfe5d48ca74e70f2c2a788ed3cfe4d51d39c6c20eba4c69a9aa3af725624478a163ad313b878a7c6dae29f3f1e30f0e6a7c6c52e6af78ea2d4b172027289bb95ee395a634c92bdc8aa4aa6a224047b9a6404e6e59ac9c9289bd3dca1ee72cdcf12590114f28a739b931a5bdc32bc66a3dc78d3e463c6231d4891d28d1b0f198c3c257350cb259889190b451232de929ad2c9a96f4f8ebdd364c40d333cade3291279584dcc61f252364ade3112361ce4e8bc048d91b808a1153317b92b0774887733d3de31d5288ea4a9a93147535494e614b294453545c6c0e7297ec3c4c66a4d61a2963a435374a448d2452d4448e9222c32aa66b3192bddae99))
(br 93
(k 9 18 0x11d03bc8cd378cac94a224541764669a55630d28a48e3623aa578af48893f94833867529cca37884d94a7328e36ef11d5e91d1032952b94a189b958295e3318784a5e290a95de2950f6b8f114a2c4a55cbbc40b5c5c9aeab1aebf0d7559cc5f8b74d8a128a9b2960f2334e9e8b2528286b8bd83a0c414bd3a9629b9194d233051626697329408b12a44daf44751e20536e55b85c99a899dc5ca5d27162d79a8953962226c82a845c9aeb11ae5894a44d2782aa449d4a6bb945c4b7564ea28450ca5022e491106d75891d10242ca48ea6a206531952bbcde204f1089c154223c9b1a69558c341369fc554d475624651d5290d50d494ae0aa90a8c4e0a292a6a8a8383af42055252840c1542e51428e898add7a20c5bd145b9ae33c556246478c754aef3e85fd0c87cac5bd3c4096e2e56219c9723a94add4aef08105394a95ded70815c97a548919a682a05424356244477ca4a6c854b0745ccc8784fd464e2a4a513e2e49b869cab17e858a224851b52890a959b57040a1ab14d99a22c45c854ab716211eb1548834851b529334851b50b5ddf2505ea0c398a5419de3e0f15297293a0e562a43ba5690a95961cc55e568321c86add361e44a9525ed444094a4348f82cfe2614b330a541a47451455cc3420478a8aa541a472b83b7c2953e0814d9af052b48fa365594d25e8fd1502a572850d6450adc9d8ea44d731106728c99cbd2e112ab28a815ba95de1371b2228f0b75150620d46535491df454da057b09)
(br 81
(k 8 13 0x20211d4054a86a6d1614b1d548cd10949502a5132484f152c75de4650723aa114227490a52a540a6dcab719a03aa661acd4589f8752066acd4f8ff424ad091469324d52924502cd778913348d03eccd231d23b05032a44cd9a87d0919f9963a9954afc45a3a27e8f26c22d1e4dc75520408ea8f9aa953e20c9b1339abfc999ef131363e84dc6e4a15a590974daa6671d778ff44c22d1f4f11599c1cad0f722b0799a4a286ff53d073dd169b72ac4265de1de8323e1223c72a4a6f90184a0d0e08fa7a0f011fe3fcf1a2c74889457f94540b94fa4043e90140a3c0cb3f8990977840b963224272cce0e832b54a1cb5326643872cce0e395ee8b1258da1216e4bc7458b9666ef1ca8e901475160e2474cae54c8f725e661948128a6184cfd36bd)
(br 105
(k 7 9 0x20e9112b4fa944a9174bc4c0faa9898ad8488b2a44191e83b954ab7085558854b89712b4bc5d020834b8975bcad074584ae668bc743c63aa512b41d230554ae420a116f123e3aa948a122042c482a34754ea2c2463a2929182aa572bf)
(br 101
(k 7 10 0xf711d24f2348936a909724e89a946ba2e9d4092b25c424b240a9443dae8483e8e27393a75ca20a8e9f44cb5c1f52ea554adc48835e4af70f79591b49cf76ba761a1ee6f8ff2b157174a90f37d3e08f39c9c45e3a6bc6d0f1224f87795a2edf21a8e92b13647c764a2fc1cdae44d22ab9abdd52b1)
(br 85
(k 8 12 0x172b77797e84c8c5b9fe831724d917424e62650913284d2e269722621a8bc4d1e2a53621aff6b8830755c8b77f866bfd072b26e2e4918b895addfebf072c752b7fb5d17331de1235fa2c739b8a517266cd49a9ce2e4cc999dd170a92984dd4f29ccd728b0ef48846cd51626ea7b94a945d62736bc6c4591d5489b0a9958a98ea95de29440a6dca2041a50a3bc9f0539f91e8b3ac749090254a957208b2a63a2a5ae5311d5492184a4b230859484ca14918e8992064a9aa0d7e4a486a3b4509b35e5212b41a44d72669b8eb944cd3623c99a6c8322e54c4d22153336bcd4458d74e91320d2235ce613a9b10247b5d532558bdc3991e2dd062a495bdc4eadd36df)
(k 9 17 0xf7256971ae9d03a94b0923a40ccd2eef1ee43c40ccce64252ee521a155889d4d722250d333893340b953a4cc8ebc495a1e6ba021e28343cd7404d23c62235e523c63b2112e398409ce66e552a2c4586b8ea8b4e8839ae0d732cd5ee9954afc4088ebdc52a5dde21e81295520a995bde4a23aef8489f9ee7527c7bc3c839ee879cc1dcb716e539f8f792a1323052d0dee83a0c2154a8787bd0c95add074192241c3b91e6921e4794ceb33458418f73ad0c41cf74188ed0e429aa7c23458d4555d3f95a05064d445c74ea4d53f0d2a5beb90d791a263992b475ee3c4a91cc7fb944764635c7739c6c4791d7892243494a3ae53991d54bdd323bd0f123278a1b94e64349ac6d52f792886907729cc35ce5278e53988ebbce548886d3423daf350f647c7552f713a7b8ef2a43aa3b0d3dcc297998971ee4ba1e7327e4c543495ee8311d7b85bcfe9f231579590d48dde3bd0f474754b88ebbc779fee55b83694b1d23ae57b8914ace583ccd1612e7bc748e93f3509778a0e4cd137bcadbeb11de6b87f8e6d7878476964961f332971324aa19cc92c8dee35d0f2424ce3a2666a474b992bdd5244c6bc8cf72461e31d7b91d1fe78a373187a643be364d54314594c8d137bc942569fc8eae6b9137bc24fe3948ebdc16e619f890a3a6114def331495165698a5e41440d1667094b8f71297ba5c90a3a576624753192c3c6b92e2624c4d792d0e1e730848b798cac5bcec3fcf15b8ff6bd0e1e42477212309e2b79fa0c1d52e1e27fa0c789d4e51fe78a570f5b892c3d1d21ee57b8e52528383881129308e6b710629a95af332ae2133f43d0e0c33f3c56e425ee1cb3383c8d16bd))))))))
(br 120
(br 136
(k 9 15 0x9b13648ac44d895aad2acd0c74d91ea5206236bd4d8819deb1103aa9378eaf5460cf3b4ac33cfd3723aaac9d6645495295762c4bd17b1517aa5999f4669434adfe23a879ff431ff2b052d35598ecdc2559a52c1e662dd554ac2fd2295bfc4f9075da56cd08f4f9075daaa1ee56b904d92e8509b5b9d57213ebf28d7a4549b96e75589372dd4b1da7a2c53d07aaa1e2f4b39588fafd071662f45ed557f2b17a4ad66a59390747d0f1632b095cd5624d57e917f92b04daf452acd465884daf57f4f8e84dac4b713355a0651afd9a9907cc1d2b5897a17a28d8f1f1072b5283ac351f41c41cad72df0ef23c9592b4652177a0e8313e5ea57270aacae431d1194ac8e8e92b93acd4a2ac81b2c4d5555892a5fa0c3be3aa37f8972ac5fa2c9097e9f2cd7241c5d9dca8aba9aa0e12ebb95a0c25d7627d46bf10f2ed2a4f91d49d3751acd9ab511d5a8bb43cad8bfa5867a7a871d9a92f13e5d85fa5c4cb1e3b3f13e2fe3b278687ca1b3318f43838f905998e4b4c93552c744d99659c3c87955a7865a8c9aafc48b363a2d6b29f9b8122cb588b123a93afccd4ccd44cc5447463c367e8aaaa850fe418b33391620c7d2fd3e3346fa5e7732c4595533afd2e2c4388cebf4ead44851d5550a6fa9656c3)
(br 142
(k 9 15 0xd12f42f4d14dcdc4351634cb5548b926d7a26ca368afc19b3b3dca79a33f41a4625b3751852a8c486622fe1a9b99bbc4fd211163c933170d2d15285ecfc7ba643b97e7ac5d0ab31de9f841bbd2152c5f90d2f5362a4b1264a559cfd162f447a2c9fbbd6a136bd0994db1c5f8bd4850d4da2c22d064497eef99852a0c264a545acc66aae2e08b3aa6c2cd4a1167529537211524c8754dafc4d8832254aa368d0c2a44cb454620699aa428da281a657e16a61d5c5b8ee2de86990ea7a96b4d588b326a53666a90fab57bb2c53e7e2dd17a1842936b716e939337bd443a90a116669373f5bd547bcd61a43d3f17a86a434f0b328eea4cb4423c912657f1709aa644caa57e53d66f79885aadc4ed335bd553522e156518bf55517215bd0c5f855966a526ca33344d932bf5b85b94b4f7bcc5de2c44cafc68a8c528999ad2c52a6af79bc6c5196214a58b0c5c83cd9d4a7ba0e5608f63a8e3e263211eea916ed126a5bc344344c94ad15b875242a52658f4314a25d622c5ef2b4d8b52a426e564fac596df)
(br 154
(k 9 16 0x9b1eaef2fc2fd9ab5122529ead118e4f8c74d83aa444e96a81a057ec31de13193a44cd5f88f2fda62630f28c7a97af70bd98b1d3631c80a3c518a563a6c87a0216793a1f013d50d0ea38cc53ebf61a644dd864bcbf28da20ead12fd320d151bbd1fb189b2ce1e19b5745d771b080a1c9b25620693d85014c57e59a4458966f54c90f3dc28d3259c9cff1463dd665dbd5a2202a3202875a8a3146a10ea2cc5f9c5022cd329d097a4f0117f2b4083bcc532b52562ce1eb161b2c488a32c4b95d91980825d62c314a7ba0e5628c5da9441956b98f85190e4ad62ff1014652b408b13b93ec3658b12e452962c3098aed01a78bb1728343e86871722ab2b58a5cf72325da028792f95b1d36df22e86a3e17e3b84cafe4f310995fc7c23e9e32c93afe1a31c2657f279887aa6451b463e9fb18598869ea27e62bf1eab34c9372fcf558c9c6f8f5156cd4cc7eaa4c45f89b2fe632f058a3c58a0cbfa1c5c5c99a2e5be68c7d7650c658d159cdc0c739d0d36658995f89d254a510e5f92a9959cc46f996345671f8784cbd459a444daa44d91f5d98630d1759a9602fd)
(br 148
(k 8 12 0xa54cbbc7a822d4b3377d343464ecb37c146f95a962266ef3453226c7fa8d7a34417aa399bbc348bd22d0b2152c1c0a129516c326e0e0837f8ab2cdeaf7658a526c528a526562c36fcac95868942b79b8fd37cbd2fcb7988bf2629b6589ba6c4cafccb6182053a4cb2c98c6c8fa62fd59c3c6fa0e6684a94b077a8bd16ac33d4e230c2860e2859ab51de13141942ef5b8419372b6f8a1a0c7d106a183a942ccef5894a68bd69a2040e6957aac4a91be5260e45c838f91759a95fabb)
(br 124
(k 7 12 0x24e32cdf95b0c5da56cd0b717e5596e9966893dac508b1328eb596185260e8f8a33f499aaa446fcadff2d0515425ab7c2d69a14350d66aa2d4a1a2c1d8628c8fadc2ee8a1d451ad495aac1d9b210a94296a17659a6cc32d4d22ec65946b53a85996acd09f28d222cd325085fa574d5ab0cba2caaaafd0f2ec2d586cb186df21e5dbf4de0b320d0b0f2ec26e1e5db356e13665820e9ab55fc3dff31)
(br 94
(k 8 12 0x5545b9bf45107a2b0c15541c1d378a8b70a1aab1b48a8cdf1074192280a665aff1232ee8a58cbb13383d262a3fd3b516322767fcccd11025289151b0c83b7c52852c9e0299968bf04d932b75fc6cdf09b9194a26d6e294b74ccbe636517224285514b56182454642a8a485195ab0d0210741966c313eb9146a29454c50a9b918344d28526487ae56e146a296b19026d22a33acb5fe1371b26e2dcdf1a2a3988d180841a036745c93d260e95cb44056e25b0151c6459d272870741840adc3460295a0e854d90f53c34602b759c854b4d)
(k 9 15 0x256c319a2dcb3345eb2d0b72cdea19659c3d2b5a92b8687fafc4adfe91a6cb5549554ac751273dd665bbd5a331095345ea051b4586f5979be0c3639674909959a545daa5fa0c368a2e31cb730e93070b730e0e6fd548f8ef09541c5e0ebb0ab2ecf76fcae5a13622cb534686b71724056e5d8aaa158707022eaac325abb83829a6c41d7683106174eec395b7e420b787accef45d2b1fa49d6f490d3479662ccee46d3695aa4d11175260e1870746eaa31cb3146ef0838bc1d7680a572d25e18e599a3015190f22e28da3015bc644056631c5dbbcb35188b202d1119878d180acc9f8699988926caba0d76ef5b90f0c7a1c0459d8614cc34d9573dd2741cadbe30c4493620507431866b1761be8322d8669a860f21a6a9461a4e1972b27c91a56bba28b323e7a8d310647861a0cbabb83c5c4a8eb0d0d330d3230d9630dbf2b968a1c5c97a4f0d3bc698bb22c5d8f545bbe6693861c5e5b070d38390716661c9d9630dbf2b8a85a8b51368ba1adc0cf2b61b2c8b83a9ec99b351661c1c24648d16b930e56df90861841aed4b0705dc1cb38bbd430d9630c4da95bf2b19a2573b5292ba28b732deb190bb4ad6b0d0a337cb73a8a10ee50b0d6a0bb5bbbc4dcac4197222d430752c869ab1)))))))
(br 124
(br 97
(br 154
(k 8 14 0x6737c4da8c6f8bf5182ad1ebb24ea368a5435c49dae87accbf3891e4ac9b6f9469d0bb8d889936bb5191f26d2b6f8df28c9765a842864a888565028f2fd4623c770248ba831dd2b2b6f887a545150297256a165ad4438e54b897274ce0757ea37550a796549489eae5206d747872a3c9b5191f26c252973bcadbe1beb1a452b43c81b5d96b11be6989b32d4616b4335c689ea47a8643e36b3a586bccc6bbf47ec9e261ae19683394d77f9141dc9735f0650cf5229d4938ee1dc8f4b8b323cce13a369fdae4b0974de562cc7aa3dca12f313d61e0ee8f6b9756212e6bbf48fc0d1b1fe7e9968dc3c3c93a48a4a35d0f7ea37275f88921e7e92b6fa0c9ba1e9b2228dafd9a99)
(br 136
(k 8 13 0x23d2e63d2d37aacc40b17f87328c979bd552a7294b3fc4cb35092ab315acb4a5893ac54b9bc945a8915589d26eb5348a1a6f25408a1a6f2558896a544352ab125ab52ed6410ab32ad320bb5193768cb52a27c408d32d4953a41c7fd0caccdca1a6f2527e2650f27e6ea7cc56b651a6224711f4915e86fcad3a26443d2b59a744dd214f88f26d46bd42831d374f96251af459a75ca4348f09f26f015fa8cbb11b9ba4eb30fe2449d2ec8e4188f4bac4939ae4b8733b8ae37c689ccaba2cbb25cd2ab4a87fa6f2b257310fa47d374ad13511464e90728c9bb2d2a184792051e2aca3449556b4d)
(br 127
(k 7 10 0xa36fa373126228cba7ecb449e1a16a49d1b55a54a31461d53a2656abf988e540466aac23ea298ad425d2a51a865b4d051afc658cb348d140a54729ae3344a9a69a99558d7508334bfa6a0443c834ccc42069a4ca856a3947aa8a729c4fd1ae728832ab0f35ce522a656329)
(br 172
(k 8 12 0xa12d46f9fa9d0df5a9a44e828c8f92a858e143274fe1a41c4bb2e6e7525a49e4a2ae93c952d479259b93f11f2786ac428d07262df12298bf53a20e852566b9232550832cdf55a546fad435dfa839be9d3492b24ea7cc449d5663ccc869bf3f18e51a0e43d97373a8fd123250fd98a5a49c99d3e4a49d3f869259b9d49390751537969079083aaac99a569d4de4a86d35626f0a2a0e6fc9e1a256df41e421465d92b6f9454dd974d1a2fd968a310e5f8e551a74554bb44c9e3590e26d46a11ca4887d1be9da6832d566bccc52e6761435373aac64a810a34a9014dd6a32cdf28c6fa5c92a5a6b9ca8f5885da0237e57451be37e4f0d26296a4a8f1be83b1d425d)
(k 9 13 0x26296a4a9927e938e59ba8c2565a2fe4a9f09980892cdc2657f1b98ad4a2a6296a4a46d2569a84938cb28e6e146bf2ce36146bd2c43b92e69a861a17e912c441a844066e92a4e7f0bf929c483b4d1e2f4992858f4d11b98848ccd37928b50a2688d738a746f925215766ba8432d0738a4a514e5262a2a55fab1948b52744960a90a842760a66a435734c1a2ab4a96a2453a691215a905485425d0f24e8659c45d4a8d73e922b1a68951fa51a746592e4e946b509d31c83d16428986faee0a51a84389fa1c5250cb4abf6fa1c52528afd8284c4ea4a8fb0d107489ccab85548a3c5191f7e9be4ae0e9da6ac6d66f095846e034593c34202b5284ba37d1b24ea2c1d327ecb4a18d7a59279bc96ca43417f3f8fa0f210d151a422ad371bc83588b11cab52749e48c9449d2b8690926f4520e95c9e5a4dc93afca58de4192295ac64a29f5734d2b41e436ba68b12d4394f5588773d5075ad5c658b56fcac8397ed32265189d2d57e21ecb177074a8bb4ad9b650b56f94514542a842c51e50ad47ea55768785dc1cfd32dae2d4519fab172df65281)))))
(br 127
(k 9 15 0x94a22e52024b5cb0744d6e11126efd41d22b120ea923683822e6234a6622b55fb4c37d035890f256f75b841922f72a42d657035fb2c6f97e35ce52b5ee324ad25a5ea5456bdc6f84cd0e1e8dac4e616f3f1965b8aecb6870f25610a72adcada1bdc3dd6edf418ad2542b57a3956ef726a3f4df41e5a394d72b65235e22b1998659faf71112dcad4b8b72b58f3389a6c12b96b7d923bccb06fa0cad98a22695a8cb35d0d4dc658834b5bf2b7b91116a7a91baacc4659ae95cb42b4e520d36554e53988b11b3791b28a64df489336bcd4728df25c999cd5a6bca5621ee93c0d7e0778fab499b5c4d606bf13f889fa22d6e3dcb76fa0d9a3dc68bf488cce26ab0a2a03278689bc7e222b481a3755395019a8b532501111648b556cdc4251b17f038fa275598883ccc6f96a84ab42667ba6e6e89a3ee5948cb47cef10665bd42dcc720c97a19119ba6c4899280afca59ca80841d0d4919b55998836fc1c254a93bd6a6fab65aa3)
(br 107
(k 9 13 0xfd23cbd0948732f454afe4b437b82756e8b20c4255a4c543117375b9ce1e15a4c92525d1eb108f88af4958958cacd45ade669b0970fe4bca44b9333de6e735684189b39c3c549331dce647bdc47c0d62cb1fa1fa5896e7393865c4c65a545696ecd1114bac6664b50910a4d54d54a5b3321a9893189bf45f847aa4399068991e9158c95eeab2122764a13e4acde2224498a75fa2b4951fa56a445256e2c55a9d2965acb74456297a64e621245884ab488a6a9939cdc4a91622c989cd33290812156e2dd32293094c5fa9d8784593184bf428612cb25a408a5cc4919aa6450922274489425dac8a1274a5a6493a96919a893d25434dc245334b40c95ee2d7250bf9292598bf606b319632e6a0de5faa445a12a19290349c3c92a24b751547ab9563332670911749e62968ad0baa12fcb192d4d1e2549690232cb799a4ab10d225482388fd12b3398aa4658f510584a356ea108f8b8a14ce124944691f3337ab65249c549632d16333868bf25ab10dead12a5693566bf44154266adc4a899c255a23d3358c4556bb)
(br 102
(k 9 14 0x4cafc888df648488733bc7c9aa22a1c4d5a3f493c4449e56df03f9172b4cadd062dd090835ba2c4096e25622995faac0a6a0506b75a8bf558894f8998fd8baac8390d88ad52a31c8da445aa555abb1ee1ce3641c850e641add162044adee87a373518f11256b74c91146cbb262ad2261ccf598ade1231cb716e6d41c3dcc72de86839cc28b2b5ba0dbe20edf26446cdf4891b37d92ab06f8383790f7ebdcf6445321ef2b41dbeb110abb26e8389f25c398f6c7a188d9bc37b7e62ad1762048d6495a18e3bb24ad3d8531beab0bb4093745d1656b799a6c2dd1218edf2d55a1215b98e892b6262233f16e7a95b1f4184cd768910283212ad778c712e63a273f10d97a36ef088b24ad99cdd3612249d3e992861d47b97a222663646d2144488c0502b50aaa063e5566227e6f095f91b2ab210835ba232d25296b7caa8949cc8b9b8ad37961253432535541cce0ea31ee16f458b89f2b493a8d6a27e122574f0b729f1b98c5c0de7598c244043790f318d91b88ad6ea2d45aa8c4eadc4a93148bf45352a48955848955aab4ae0b593c447ba4efd2dd06b3)
(br 122
(k 8 14 0x21e534a4992d425cc71cd5a6983fc9d0321e73212c7206878574d5a699598c91de8993268ac44c9a6b30ad3261213f2768afc405374a4ba4b52940ad5472f25647d2f1a66393b0f1662cc5ab4e9b27988d3072a66962b65f090b372c9e521cd290734c9742744c9cd661a25d2654669cbc58851a04a15a95a2cca309e730fad34cd365ab7176253372ec5a8712455a9799a061627387b2c28d5a5da4e0d151c9c2c4a12e8a3638b794aee5b0726e26e5bb94c9a58a1698c92b58e166398d151b1cd3968122c751ab451ad451823dcb0739ac66620c8f2fd132560feb172acc5b96a2dd42d323e5f88f64a8e4e2fcb317e5999631d5a4d34416a871273990eb172a3e062b464a442ac8f9988f8288f2ac244eac751a844b4ab3a8969bc8b48ac57725)
(br 132
(k 9 15 0xbd226418834c889a85a6b71a62224451340a5d96b50b540893afd3e72a8c2d4814f84594681508e50de408e55bd241cb277ea22834e8811a71112f28dca42add32b30cb2268f2274f1972b648a35e869a3cab0ba8d9be65a26a11a2a35d893925898cb4452581aac4964e515254166ea35f8e51762fd13558bd51c955a5144fcdc811374ae8a2166217f3192b248d98e395259bc456691050c6c50c956a4a4419674d5688da5e2ee4ab5408a11a2284409a2a39293765ad4639965193759ab6b22645dab42b6631b0b356b1c51a74698a6a6566554e52b54737888a12d4285670f16abb1968f8d3142b39bb9421566ad5ba1c3964e9792fb384ca1e9e26448ab59624f1112256b24648b7688c91bd5b672aa439ef4f1323456a2649156b2e622d45a9113257aa30a35a89128d5acb0a35a8c9345223953a2f4915688115ab71255569697c4532b39b8bb2b45dcbc28d763268a324adaac6c979559bc4410ead5992f5d88926ed114b97a6ead51c95de10f16ee559a7416e9959946bd0b716e89908831dc51a25021134d26f55888a368ad49093b4bcce31d2f4deb248491122d196ab63e73131879be37d2f5d8df102bb4386497e5ecc456cac4165f134b8556224be4aef27e97c4d8e1764fc2b4c939cbd0f42cc451a9e14652ce6c9142bb97c9499a7e4bd3f5dc4c43d2e205766fcad6e16f3144c979bf2b0bd488df1cd2d52d5a37e57257b856bdc5e8c95bc144cd2e7b98f13043d02f742acc649caa316e5e8b714711569311465715951a0b33649ce6e9b)
(k 9 15 0x24b0315a68a8c24a6b51c1c24b0341d763442b6c992c1d462f45dc1da68f107519455d8df24a415bf1f55a0c3451e264672028f55833aad0611f2511b9a89f92a65a626ad113e689772551afc394bf4ae4a46cfd44495c94fa1cb2d25745494811492a34f2a2ad72a0295cd49a8aeaa3017292b92c45322572525e95a033568acc2cc5b9ce363f5111925893a242bd42add1615af731c4f0caa92367b9bc9f9378da1e63c443990f42add321772d256f70e642873569771b085639062156646d4339c3da24dcbb12197a6ec70ad3266f1b13e2dca91cd5af79290f28c648c7568f743d627316e991762b56e836f8970eeb74fc162bb3256eef0974ac3c2b4bd4a8ad0dec95188dd5439c95633715a5890f2b4de43c63ab56ef799a6c4fd46698c73dccb24aa3568a341c5a8a5c45672734e0228ccb2cd11222b50a3a58a32ce8b25728ad2a427e83a064241d2593ad4a5a4e9f92ad15d921394bb52c68cfc4955a2972572bdc548ef13d464ac10b4530b24ad4b925554c917ae563888cfc8396e889a2379e4e55dccd364fc8396f3324e2cc9728ab7698a2c95ef2b4042cd8e4c5eec9099b2e5218ea30f7a5ace4ae53e80b338af2e524f014c8fd68cd44ce222b499345fb312966981bd464d956c799895b4c59b964e4cd4b0b12f5cb457bc952313)))))))
(br 119
(br 136
(k 9 14 0x106b71155b8b7458989cc2de971384a5c4de3a989ae2e4b739c6c49531a593f19272d2e264c646c70ee2fd6e50c39697134b8286b735e42738d83990a56a944c8ff68a5434499a5c4d8eab109ae9093090a8a864cc42fe9f1d0649ca7da597f0922ad78d84894b252621cb4b89a3a9926f0963acc4b95625a975c890a5dae52c97a96791ae950b9a589555d0ce613f86a6c90a945bc249d921a1b5d0631cd75992d25a2de134b0b95aa123458e2956f3f89aec8c883688bb8d8c720c5b98ebb4d84e8b572d2c1f57616a830c725dca9916b07a5cb45a9a2395333f898297075acb49891545932912b41f43ea6652264b596b95fe26f15063b46863466f2d2869b89b4de9f1b02ca5c3e9154c94ab7a78a568cfe3a2634f25a17b314b8bb3956f4b11f2ab3141848d54e54ca3b3f2aa27c44b95320e7675663b3784a8c849fe2acee172b32862633f41a8d0e0bb5a91d45ae42fe6309256106a1a8c8b98bfd2e16699051a9556d14258e4d44792f3b12e41d0daf03)
(br 81
(k 9 14 0x2b32504b4fabb396264a507395fe083c86b2b11772966c346396e2b52f4950712e2658e83b96260911f6e2bd4d53115a72ca5fe2b2b11255d95b2966c543fccd568b72944694a58b3492a0f135d92572c64132d12048aa0640deeb192896d344ccbc2c5772598840a94102f7a6ac6324b433563330b199ab42966696aec4c9024cc8ac95622c4bb1620fb154cadda2e594bd44953e72896a0420506106449368196c8456906d1041d54bb92922123256882672541a048fa26435952820666b70d15b966e50d126d0252aec52ab6524c537514528995b961408bb396532f16e2dca56891f4652d395034d1326892239503255ec2496a424869e484529332d68868cfd3784890c344dcc6662d4d129e242bf998c72947368ade86123599214492d4d9215f9494c5a2b70a568b1cf7213378d8d101cd3252d0da32d1ee5a9a337839031ee152f79b98e514f739652163458cccc588a7a6e6294c6c346669bc264b1d)
(br 131
(k 7 10 0x494909cc1cb1348e4ac729e14a7317a3e9432344e4af71193d50d7b83a9cab729a94ac5161ea66cdc86c8d8f3311508f89c64294e689c86962549f13e4dccd135f858833ac4cd4094b450b166c34294a122e66284a596ca506bb)
(br 91
(k 9 16 0x237230a53250d35e4247492b257e3950d4556223aa6aba90cc4495930d252a6b5d9b331294195a334858e8a52748572bdc26286b366e89872d348ea428ca1a98ccc72a3ad119a98c9646c7212898c9536669711b84a2a35c64cc65e23a91b1c64a3a91c6c868c96bcce4221ac91926ba04265ae46d933121292864d54a599c859a23692cc4ad21a8da4ae57b9cc419725f9134b826d9250e3a738d8425ca8ea95136391d10d296421d48398d34396528e8ad47445a0d4b257baac528f564a3a132872621e53184899425319789b6688ea9642730a5454cd4865214b212c5ca424cd648a52fc1954b2104f4dac63a8b8d9092122148b7ab24e52628d94592c75ee2644854ae51420e7094cb251d63acc3352e0de9b14a2b59a97998ad2944d94a790c9295372112114b314db34e61315ec25290814d8a6a04ab1ae22e872952c848694a7a84a5cb336bac42c53652b3506435154244b886ccd2d4fd074306741909a5c9626bb)
(k 9 13 0xf731c4a5ea84a061cb0963acc5d835e96bb31e2631d0e072b5d77330f5ab90e6bc0d62156b52cc2a49134536bd1ca8e91d548d747606b17b85590959b1c4257a435621af4b22709559091297a92972d2d66f723a2cdae2c2b31eeab7a86ba1a8b0b36ba3af798863accab84c0d332507bac47b9cd363dd5623a8b91d494b5435196bac5762333b4c51d425664244da2a9885fa6e12bd212425cb290ab2cc6ba6cbf84b244899a7ba431d4286387bc75290a9649af31918f739a6c1aeb12fe3a84aac9887d117316b8a7bdcbf8e8a53252f2fe12b34cc6c8ca424c9a2142a5326121236b91ef707bc4d2350b1e4a3dc4958e1fdaf230c96b9ce36162f71eec72064858f430f735e4650e06254f739c6d561ec90a3a326127f2124252232443a96427316266932849214250e26b1b6bc0c2c64a1847394a3a0a548c963290891294a2b2612f70334fe43a849114b219281ceb299122a513247b2612c75990948433507292362365223d1b589bc849a250e3a34472c956359242244d15e91948490c5cd1468558a1a5d734f58cd458a52236b18c94d1578bb964218f2b2849184a9576ad)))))
(br 122
(br 104
(k 9 15 0x49c5b9cc55c9424eab5f9663dd6f3120632e4e4adee1eeb732c08340adcc71ca8e5a28cf71377bcae4a28c87adc819ee87b2c65a9632d0739cb413742bdd0395818e8559adccb87c96b2a51072dd7641ccb2de4ea8872d2c7e996839cc83aeeb28a8811ca750bb3ad44275ca1969d8787bb948f9670f39847b952b818479d57759928ab13787d2c495ee4de1e7319695c0c8b956bb0bb1ed1e45d2755d3662b11164ad63818b387842ae5ee17e91266bb43ea22dc8523e87a56a526ea184c1459813240afe4e9d4dc59b1d46177273dc17659c9cf758b947b8bf9397672a8c7ba1e167271670f4e8b372a664a09d589670f166f721e7321e9580ce8148a8d7e28ca5226979ee912641d481338fe3dce69d59c9cbb658c71ee93accb908ba3e7349d561cd728d051c9d7e1464ec9c9392343dee7359a642789bc951f399271fe49c3d8ce734ec3e62b111f23d2a58aedfb3514a22cbb28cba3888b22aa31cd321465dcb4a8c9e9a1364cc3d2739487a67310c749d1e49d6f51928a4aa32715193aad3724e2c606ff6589926e63cb42a751525472783c744ce0e41e4e11663c56561667f31c4556e83a2c29a7d5891a4b54a065938e72d117154ca8e3a1eeb118659a6421cc7a590a2c62aa30458f742a9452ca6a15ee9959821686f74d81c6869b0a599532b351adc2ce4e2dcb37bb2dca28483a346589b2856e58d270ba91ccc11e95284bb2d83ac57729)
(br 114
(k 9 16 0x812cca12a28bab44cc61568699ee51adc25d9650d4d49546b540ca441c7badd431d0978ab7bcd56616f1f11f25848b716a5856e819491f0d325d5b2d15a1cd673580a640a5907437e9972919719618519a7295b851996b511e4cd0343d9623f297eb0c2d50994adea22acc711d4ca12b3488b72b51d4254212b3fd872d0ad32e2e3f58621e81b0cb34ccd602a50f74c9421029b285461464a9c428d8ea15d89b2529508326c89a3dfa3dd969124aa155849499939ee49cf74795663a4463a8566c923e3f5074ce5a41e3a1367344c26e732766afd065244e630e068f06baaceabb9288f2b44cadc5dc1c4ce0f151322660f1d1561666bcd53a22a5d19481a74309034e95649ea67511624e7baccc237a451f25a485dc5c5aa2e45cb507359a6686b71672f08f9b8673dc45cf741a5e8612ec38f8c30ba9959bf41cc9bc55465d8b3184598f6737bc9652b1)
(br 99
(k 8 14 0x21281c04b304a5fe529929ba1847ace2e294c984ab44c54a44c5293a50ace2e2a2811935d20b490d328e3e202a5285674d84adc44cf75089d2444796ea182859a744fae495a850222434c9b2cdee85244575421672b40adcb18f78ea3c40922a3528b313659adc598cd4dab44b63e23e6ea364c948b8b9408ad94824ab387a0447d7626c9aab2b387cc4968b323c89a3ec39ac054a4048990951ab451a3c92a6c4d91e52acd92fd2a689a660e74b5d9154a4a4c9546284ad29428d5b336984d93eb91fa96a958707)
(br 129
(k 8 13 0x16622c5cb50ce13a671cd669916a2657e2fc8f6188123c3250140afd464242d51e4eab44d6c232535a2a65672f0a55c93a324a5558bf2cc4e9865f89d5987ba4531559344c49d59a95322044c99240afcb351850d73051354fafcb10f7588992c6b19aab450d42415594d562bb09aac62e9389aacdef1d176588ad2c57ed747c9435c40ac41dcd7a8b264a127aa91ea1afc92a4e275018bacc1c58630e031f1fe2fd3ad79a824e6bcd57e59a646b966a50bf23d0e2fd2e53c5593a7fc7ceeb198bf43252a12ac92aa9959849d46bf0995996a58d15022948ba5e5248ed464e26a8ca4ad7475eeb147909213272624793152bdd564d41ee992c4c94acc5fe1663bcc4a490298ac40a548e92b19294561c14234e240843b5d620ea43ce22f96643cef314ccd53acb)
(br 89
(k 9 13 0x43c1ccb58c8732d5179889994bdc22a99041ac62a8b9f9172661e4b44c99331040d162e0e6c94ad33297b8b90c2a50fe51a848b90f45ac44294939a648ca4e1a6a52665a94866a2e5681a6adc52885508879a67d4e9291ee879cc52993092d55a2d4a4c254626b311464d5ee2ab3569d8498a0227ec94d5464adee69d14a494652dee69ca5332f0abc5d7609d51c8c39aae4e0999a9ce1e1294c62e1af6193a0c244e635d4d93aac39c3deecb24e103297b9272630f13a4592298a5240bde2e14a4c98493a1e7ba044c851c9d0f5292764a444b5762e465a761e2764e2749493c949845b91d47ad627652737bac69227428d421fca34092228491265a62941ccdeb120498a653b27081589424893a43d4b4cbde6b25052cbb80ab32d149accc54a5894516196891a068b3f048c5e5a92d259222eb12ec4c902d70f74088158b26520c222d2280a945283de928b48b248bae234cf749ec21ee879cc7bb36a2296028107719d2745c3094f45bdd06b1087a4e91a48d343c5c64687bdc276aa87c9e6228c8b24e879ccd380a666afd)
(k 8 13 0x34c4d9565dab4998d3619335dc1c7b885558b530d2e5db2c5a8cb58893ac53a1772532d56162ad5c9331730f0733349d58bdc519a72714293aec7b89b1ee8f162bf35dfa8b0f7558938d77baac51898c9d969d08a3a8ba73588f725c2754669c9c55b357e990bf5193243d961327112e66a05fac39aa7c11e89bde4a102f75b8812c491162488831ee8f40b2445b5c9ac05fa2848aac4479aeb7162fd094a0d4b070bf7ea0e9f10f39a524b458a5b2983850ca19cd63297ea55762550f13a5b8954789d10298a1491122989cd56f71563249114a2b4ab64cc52a0e6ab10639adcb540a5c4a5062c51e4faed963f5071724c883a860a9f1421772d4c56295132658b17ecd4286b226696c1d1641ccb3f52aa506bbf5074590132cfd4b8cb87a058717))))))
(br 123
(br 140
(k 9 15 0x68a948128ccb1ca6bc151d0a5848a56b8848fa81a8823cb352a8c4e952b714a4ab2e62c916640d1699847a6c6ba2e0e14a84b2546414a520ac93956e0b14dcac51956c96f8a541452b2c5eb7c2f51e65b5ce506fa5662308ff26ad740b2493611452a24890d29ea998d959212247ccd0728adf8e8d719b5112345828d728c1bd622056a68b2c23d62df9a9351be4d6e2912126b94552c84968cd35e6aa2ac49ab47121528b2cd070a5649ca84a8c528b12a59272adc4889158848b954a24472a94d754b2ec25d1455e835e636512a2f4e548d15921aee51966f99272d1652334959930908ba7a12d7828a92625d6a2a2b7d078e8286b545b5ca31528b9a212ed75ab2c95a262459647536df9a9c4116b312e8310620d169b14a7fb2c4d840ae506df9589b14ab3166cb878ff0b5988b32a562b70a958a0e2a596a58e90341c40c972a56acb6bd34245662748b26d6e2ac58a6dbe87929146bd7284f8bd45a068f059a053a4884d91e8154b2dae0df28e469a859a8c9aa3d4a911361f4b3459225253547ac63b2512a1dcb390922245a2294b9334d7589171230937c59946d15e8a2984728a326d7a71095a28bd92ac450e269889b20dfed194895294398a325d4a66d15922cc830e6d1152a19be9b0a518e68a468650d4b9289b6fc4c08f32e06b12f5be15239a6da2ff122419362d566cd1365589d162919296ad79a93f16a27dbf3124a23dbeb1166838a5928bd6fa463aad)
(br 132
(k 8 13 0x4156668bf468b2c5156620c8294ad128b0313a1dd324894ab3658b92aca54b44a441a95425ed15bf2b28a344bd515be28ac97ec4c295661fa56a958e6888198e599032cd6a99069acd5a2cccb908b30b348b2da2a5a68b32eadf099485672f64cc48293243d05408a5252575455292940ace5604dd32b38781cd66990c2a556d744d8b72cd4a26cb366cad8e35c47c742cd3a50973051965155195a960621f590d72cd3a5c93352c16420b350c142b45bcad364ad964dd0f4ad66a56885f91ed30915fa8c4ad6e518913e8d1479ae9b0b9908ad688b923d2243cd740acd7b25)
(k 9 17 0x89a6ecb14659c6c9b96b0714235c558d7399529b23c4dca5622acc718f132665b94b9aa3c0da9b58ca6a3251360ab41966b732d07528cb41d2589865ad4acc95af21113729a232692334d7264d10b34c9be68c4e6a2c45299a2fc48852d3291a8acdaf35928b32b452b2426566d7156569663fd62e541c2cd5a728e5102b36bc96520b74c94ab30ad4c822c7759c3d4a1332992b1c0eb2558b445f8a9688b32fd3e1d4a509b639235c5669937c589965993748d36d15682c6869b32c4dafc2964a18e328e69b4c9a2b3878bf08b5288da44a7a7532b36bcd662fd24e688c939459996d794a3a136345732117266ca42acb3529aecb95863a5668ca451543528a1a2d726bc860e4ac2fd3e95c9c31ea2cd2931d0ab4f8855ea061494094948bf42053a29e5350b2d66d792c1441cfd37d7224b050bf4c9bf35668cb1be1be68a0d96ff08b2acb312e835b9beb90832dcdf55966cd262839be20a85334df3a86fae43fd96b112e2c516b741a6e560ea5d15250a14a4c944c42e49b4dceaa120e26d9647a6eb19284dae5bf5924a6f8df66cd4549be20e2864ad3142b35c8b3668b314fa6aaf33262509632537d36b70e265973153316fbfe3a1fa2cc8765c4c2a492854c96b25bac63a9b08e8d194a6d6eff7282632da9ab225e8acb1be65bfc37d5659b359246c09921553335e9252644c91f3358a6c898852a440a2d1e040a2d528f1ce3608522e62992e4c97eaac08b9aa04c97e92f12558d2440a6b5125e4de6a64cc532b31324d5330814e95325588b1204a6a92a8a6e995988106f958eeab0ee8f0ea4c902975ab2daf0d)))
(br 114
(br 127
(k 8 14 0x435013247eca440d562ac93a3d871113612944536b7399116988f618fd425110fd4451ec38f82665b1b15634cd15696b118088b11199b1c2d622d383d2c1f56e8084cadcc725b01a18fd11711222424c39f8b09091f4e329474619323e92b11a5a6e6e224ad8f82f523154749692d99c460ea326a41e2a8691b41c83d463a2b51b11e868a330e3efd9491d14b2908ea668f26e6e28c69a2e0e22c9795cb48f89b2869795cd622b118e31e52838ab12eb17e869cb42d54625a774b84db0cd163d2c30c4cd765a23ca7a8e3b3f05de969b63cce2313)
(k 9 15 0x45c2ae4e21b114b84cb0cef2b02c61a9928c68aa28ca3d86151a2cbe131f11b236d14963a4be1261830e233f12584cbcee10d4cb0c23e4a8fc250e25e58c9495a1b1193acc4be22344a38e851ccc3264b2f848ab2229d222b52568ca9586cb047ac64a2333b4d63614252c159621a9521ab188b5c2373747e122572f15a216ab2125e5463e34447e8ac396917344658c7598cb18eb3abc2465b0e434d5286ba0e30e5e51831d332f41e272d0d730c8f9666bc269b215e91305dc5d4a5eb5c529462569765b0e0a0a54b8a51369963c4c0e663a656631d4631c81a3c6b8c73b93752d1e31d669961cbc29576294d781a1e2d4ad073b095aa522697a664ecb9a8a326eab46c2b4ab2cd3232c68acc59cd54b2717a4c859cbd595ab5c6896a1569119647a964e1a651af4b32bac714b63976d114ab596c4c51893aad321f5595a9134bc5548f97a2699136a35e84de272d08f97847c9e2651cd54ac388c042234f599118fa0e808b123f111075d99659c0465888a0299494aca0ad159a464e1621333759a8cd325c928ab68b1c3e843ac5a2bb048b4463a648ba966b010b11a6b331d321762658f2d68c462612755c444be365658e44d569912765a262269959a741de221227726ac712e3b98f118992d1064792f44cee4dcd602a52b2514a1d661a1228725cd11454b9de3e2ec97a5c2ecee4ba4f1189ac58612280a95050995998620652accad2eea2186a580cd44ccbb30d032923697a3e9b8bb89859a655b116b84785959a951f12f89847936b72b4244615293264ace6e295053263f4504cacd3a5295a34c56967619bca41c5321669164c9612fd))
(k 8 13 0x2ed068725c61b1d170d1928a916ed19887fb449724a98b1e860836690eb925297a66b712e639934386a6c8b917589a24d60249ca916256c0c3fd62d1988952eca986b2c688d131c955691e5d90334456b1d4623c776189514aa922e81ab4d1658950ab66c345cc0d071f12d8089b9f8b9404bb152c9868bb8b84396e9b28c8689b5caeda226a648a556a8c8090d4d497a65929b14a54d4b3b91e59d36bb63c4c86a024365307))))))))
(br 129
(br 101
(br 127
(br 95
(k 8 12 0x465112923b4d1a8c7464a3b450ee28a67538a6bdd0611aa73dd172b09d23aa923ab13388ea22b510eb1418b1569111a254c748fbe5233d1f21628b23c874a91d08b29d2ac91164a88f22deeb18c888a74b1264649da889629593856be4b17e87ab24459a31d13a56bb45395629d1647546f9468c916a42c7445d2a5abe5533113a14f0f1531d1f25891aad3984eab50e146b521e9d61844498bf5628b0f7549623d51a21cf77ca643f562469f2a70814eb0d2335)
(k 9 14 0x21e7b37c939cc1e48d358f639d2c345da43df33d1da6493146a222355246c4394e84c7df2a32726b9353b5113d9357c82a662f78e87c9ae871da889f29553887294d72724d5ae571531d26a98be546b5020e0a88d1d1d93841a9452c742a5328b9196fa448bb5e6a22c4c96c45a0c3b91654c744a952d79888b16a54816caaf745c64465ee53e3652c7bc662e771f28eb467223a9a9546f9193f447e6a6d2d8e6911be0fa8d2648aa44b63e4e6a9286123354c43ecac78ce51a3c55243d237ea2d4e0b56bcf42d5af351672327ea9e468b07d8e99219c8aa9d224f53548daea951ac44e882c9ce649d134891132505348ed468ad284b52444296a771394896ad12a63a27b1f2267712aa70959ec5df247c4d5314e53b1714f271524c8a9478671dd3a691be8b8732054e915891922e89cd43b6ae2a69e8988cd3c8cd1e2f312cf271518ea6a4c4a1338b521adf54cadeeab12a20a8999d4a0ee68a33391fb3122f3549d622541aef546a324c5faa51199c9179a935464fd988b39de56b14588f07f3a9dc8e923171135088f274915899d56246a3a4e670fd466625bc679aa46d7519273f426293c3ce69d232938264a53ccf4b12da448fa4693a8c9888d3f49aa334749e7a414b19599d4ec3))
(br 122
(k 9 15 0x82c9c5696264cbc649665a88d56845b256317045c5c7ec8d2f4d54a3dd2726a8ca4ea75f91913e7f19248daea326aa1a2d621af21495274656a24ec912764a9c8ba464652a4cacc4f8f948892b25461f516b124e8cad68a810a322d4a3b44cc74f95a814f278cc1418747262d73c9ee46461cd5171709f346a27b9171d58a3c589fa14749cd78cac64613261cc4b349c9888159a9c61b5c4c8bf4f91a484711ae816187330cd758c5e6a1c438902bf07f349194bc9f127b09ed02b329230e422866bc6521388a4c3d2b35e4ab18294717f2f17e8d14790a2f4316a4c52156c9c24a38a7d7e4855a59cd5da9d20a8e94e1cca1a5eae4844a87f19d63231631d0b1258bf0523a4b8ed33c4e8e4145291e95a271d7b88d20a9d262e508ed0e66192972749198c6499a4afd11316246bdd221229f2c4b31caa3cc53b358b872cd47bb244866a6489158c8c8492390bb45394a649622c5a3050d1a89ca7b8e5123251cb43bec764eab0d7132b39a86bcd4fd0676bc6562132b52a2908999aac63af1)
(br 120
(k 8 12 0x232b13b40fa812557e535352c72558c4428d660ba37932a95f9350ce4654e93c956223292ac44293592aa5ef1d1278e890bb51d12576c9c4487995cd54214f3512f4d49597f278692792bb449e4a19cbf9ac453a4651d091918658ed1449e2249e3b251228e91d86a3222ca12ce573558880a1c9743c4c6de80d1c8ec644ae3643c754ec9d6ac304eb0cb52ee6a2670d464245532524aac8b1c952335588b3132a914651d1623deeb50999a89923e4a23d6ab18e921475251773523e8e8a722e4292aa40ab0f0ab1f9a9431ef3592ac5f21519ea87251322373d48cd43fa5453e3623b4345ad622d7)
(br 118
(k 8 13 0x19c5f8ab4892f43c4c5695613a48cac5f95b2f8489d26417ead97a1c5995691898a3a758628e7bc4e867f16a5d95a2d44aaec5b5f24eab68e2acad0f68e8ad0ad7baadf313489472cca70e2bf2424091d38ad419e8e12e33cace2a161cd41a2731467baac8d97628cf755a963a14252aec5190e24556ad8989a8bf86a0a9d0a3a389119d4ea108dcad39908a38ea95868d0bb2b50e09f5fa74a12b4a4a7a4090eb584890ab44a8aac4502689545a9765598d4a0d151c6c8e92aad21288a3aab48844d0526248a54892fd5619c31a7c92a454e9d06755835a454e2753e23ad1479214752ea523a3aad42d9053389f28cb9a9c2167a95aacc64ad0738a858727)
(br 124
(k 8 13 0xb117e588f72fcb1a2a3c41d467b94f5888b28ca75f892ac51e152bf24ab139c6c19e3e8b86f256c91be92a9f357baac1cab59a8a19292f4968a2d51e284990f751e6ab58d841c9cd1d471b16a4753958a3cfa4945f9524956251566810bf2655251d173dd628f0fd8b9391333526b257baad23132564c95b0913128b2b588ab46c8fa1e47d6fa3ac443c87c06ae5bd01a3ad66a29c4e63eab11e22d2a4c52546d22b17eb0c2a6429a8b12a64a2eca91054d62692ac51ed7)
(k 9 17 0x2c511162888978bc4c88939445012463bcc54a1174795645d074ece48ca0f4743d62c320249e1213ac3236d79a91b2ad090c3808ad0eec398bf5195288c93193c259220227b017e89ea5f01a6a94899194054a6b840c644b932b5202a561cd452a2646612c98b897b4414259ce4fa544d152c4c8c84bd4b3d93c2450846a8576d726a528ab232a568b0e0a2ad1b0ad9789f5f8ab46d4b270fa5285ad55474345a9669d2acd22b4b541c5989d56898a1d6b473d8b51669d166912729aaa2872965f1313193c241a4a39ed6a56b5c5593225c95a6455a633529f195a92f4d4ac92597a0a25cb32ae265fc9c98bf4a58694c69ea3c653a44d31296a3a9f1b52b0e222448d2645a8d7549bc244d7549746889114635b4586a511a30c5d44d323448ca454a19252a443790749d4ad139d144694e226b34c891146d7508d11a34911b315492b44d3124e4c459b45533d52c6c0e29728d6a3453241cd15094725cd754c3468a26519134887f234a361913123192265fcc62e1a250c14bf93aae3ae505355293a6aa580855966c92c4a691a23d62536a6a58c88ca942968ac9848ad2c4b316635c9151c6c5a851b5d6251c519164bb5d530d048afd52132d75a893ad448c65628f13526a929b42a90a92aa48ba4a4cb9522ab1660eeb38d86323480901a9aa422ca92d6a71947848c646323447951131a7df5253baa556a58e89592b163198ea941671952c241ed3a13b2558b5e0af7))))))
(br 141
(br 89
(br 124
(k 8 11 0x2636551453cd4205357bc94929a305262929052fe863dca89a731a7849994570ed53deeab95c749584893a4cafd05938a117e9969c243f66217f358f8a3cd52795b0c8ba4e2d4df45e86515272aaa93f69e1bf43808a6cc456cd63e25461a126f9c44d48151dbea995b341a72f63897d3d5f9395f04ca46bf357b93515293a6a6f1522666b4b08f8e94590843ad4c39ad7c4391e194773d877244874cb4e8f13)
(k 9 14 0x14349d353f414b311625d9af25a6a6af121212558bc48c96598b969e1014cb942a532f1132c31e272ac5ae29c9922a9ca327889998d94265ae29eb1b5e4a28c6ba654eb177c8c13942d3c1ecfa68c9c8cb3445b5dee284b129cd10afc652268962c31a693c25cb0513f2634f25ea7069cbe63571353f6ca25698d969ed714d50c98d3ecb271431af2ba69439c9139ad1dca139a7c6451e9e3364f2b29e5fa562d4a58ca7ad7788266273914b2d6273512fa789955d7f3112f2fe63150915393b48daf3d77c4424ca592893295be35e6a525514064e44c95a9ea5548910a56b922a30a93496253cd152a3c126b92d4909ee5faa4d25e8549dc53def2b52a14338a927a5fb4d22116a96ba65e210a4ca844cac4d113d92847ac69e49da33927a69c244d65651e271129eb9a463b94e6b92553def317288510a912fcad0f7a4927292f75f95a3c67b252924467b091113d8ab1ed421fc52956731ed2229cd73dd162fd5f4982fe9a9ec45491ee5fcc49e9ee89ce5334f77c744f612899094c4888ef84891bbcd398d94d24146993b77c24545214d68f133d8779a7312a227aef88a62b9043d3d3d2b5de2447321da70903d90ed3a3c4e5e55d1713112751959df2f0ad2154b2107d2a69e31ddea32a27788f2969ef72420f69123c479221527d2453277a894b57def138e8a527495244a3c4c2429d29495a3cac51e2695cd586ed))
(br 95
(k 9 15 0x1272b4c91354c62a32632534c984bfc22d3a5a95a539314c8ae091aaa8ca797848aacbb2624ca2d63110994588d26491518ad1fe558b549a64ee035a4532ab222a3938245328b28c90a4e0e26415a7348aac5c922568914ca4c3e99a48a8c4450a8b53c74187357f8bb4ac51b5e22152ab14e930d1489621fe6954a3c5ea8c28c38aacce0ea42aac549a2a1a8e4e8b86199c2a50a92a6a9153854a2c54a8dae998ebc42355230d3a50c7fa473158841cd745a74a938823b3145aa4235161debd49986a7152424a1a44475233164aad0a20a4c63aa923a7f84598735116ff9893188ac51e09149af492ac497963115691d09dc251a3be3a9130c2628d7f9356188d192918ea9c46864a463b07061cd5024d51ad751b944687f992829a46ba628d4755223a8f588d71fe6bc753223aad4990d4c4ad20a22e3a8f101475314890d66a655635cff1af0505ea464a23d13a7c7546f724a29cc39a8b1274a908d17522a7988c327445aa48fa62ab3881c522cd0c3728a7a4576b11629d26a22d170fa43ad6620e298a464aa94787d33498a229ab0c3e8469528b6693129d871d12b50d31a2aaa29e6a34ca924e8b9eeab15569a9e4a911454893161c05321cccd14e495311ef3537a4426a6f488b54250ebb1317ea6a2d4a745e86935694308d98a863fe3ea7143325259dc1c98a86f71023446f4890949592495438e94580c9d46f9)
(br 83
(k 9 16 0x66bbc3fc66c75de959bc19b173fc1ceee7fc76863c42fbb463bfe574b08d8e9ae35d7a14ae5588df6487fcac789fad70938e965889da4756a649113fd62ef2d876c1c58bf46483352152c750aef91a2c222ef334444b15694364bfd1d0779ad62d7a5848552ed52c76dcc2c5fe769737cc7c162e57f82447db9d4d4f8ebbc222ef152e558b5cb63bc828cd26b277c872cf4a9cc5357f84687b54d3c3e922ef8edcc66883b25226b3788ed3c58b5c469524260eed15a2c52254c399234f8e89fa9eb16bbbe46a326a7e8990f9a7bf4415357e9bc0cf4f519fb231d94b95b0c335059390119b314689abb41fe8d3f69a33482a466af98f85c922b110a72992325226b778828ef8ea94235da77ae47cb3458a0a3e59b271323b5114148d42b0c589194d59a2c4cd414ce414cd49bfe5603c6cb113e4c934a55050e6b10df8288b1fa7358a443b442c764282a94245628291d0ad8ebbe42b90ff44446c75e215afd235f2cda1aac2c5865c88ead4b929a4393ac34786b29480ad44f422bc63a82ae495b0d0a20e959f272b0c7283e4cb2539522b14c891242a52e448ac55ad3)
(br 71
(k 9 15 0x1874d4d414a58a32c31770972c149ea624be72ed19a7f8b52b612424cd5d866c9d564d586f91fa24b3b1ef394f5da495397c8b91eea514ab10ed5d9462c4a39ca3457c1ad274b9c8ed9daa43954a76c9cd38ec1c5e9622e4ff4c44c65e2467b097689ecbcb1889455253d2ac588de559ac7b95a2c60e3c4b19e9a34d27a639537b96c6696241eaa9896354d5755484a224e5093464e7bdce7a718ebbc888a58e87d078995192dad5624743be3ab1415761feb14154b61b5c5ea6a262ef8e828612e582884bbca3b96223dd0713d88838b0ea347768b117a3dcd75a9625b1621daf7559c45a98658a747e445194e476cf41f5f23e6126f91d3e56a4d5194f5874b2324651d988df1f3259c85a9be61c746bc14ed9ed4c80a221a71d444f99cd3c809f24d62244498a22ed9391d3e58e3e60f5511d7b85893ac37c8a3b0c83aecad76d44b228cbb2647cc24588b14eb0cdf11d5c95a2e454a1d76ed46c4c22ca4866be45dbb4df9a8b93fd1d1fe8ec1673470a2be5494e63b0719ac7af88e9fea31fe8b856bfdf22031731e3a93a5858bfc3b51a8e8df58d1c2d4d1172ed38c9c8e92a828b9588ad66c5d5743)
(br 107
(k 6 10 0x11114a729fa8b0a5284ad3793d4d4873c646bb088852a263ab529e4e53b3eac48eab4b630cc92c53541414ab5549cb1da59092d427b65a78ec848b295c2254a4cc74b15a9ae46a3)
(br 119
(k 8 13 0x1217682aa98a64d6a55e83b9ca2863a995a8ed1e24d539afc442a4e222c2fa950b1d5c89521c83c4c4760e470ce438f723d0ca156a4c28526528a51314854a64a850a28493568459a6a588883a8490a94a194249ab5dabb13188852c84b18e898ac5fe3b51d0a1d955588c4cb19387b2952109988a3b136392514a14ab55cc749893152972ed7baac668bd13284b1cb17f87fce484ab4bb7682b6ab2721c50d5ac72c6223452550c6f1124455a555a32727a9cc1c3e94af7122509255254f50d12284d13eb1e3aa3)
(k 9 13 0x7d28576a50a591b0cc914a276935c986ed18666be49091649866c34ad202689f4545da64ae6a1139545db4351c74809ca1daa12947c9da53ced5295a875d8bb0f98389abe51d7bad47b8b250ab52630c345f20faa9255dabb0f78e9da121afaaa89345f2b50b5345f21528776ab54630c8ea2290bb424531445da5454f335f3270915689928d12c755c4c5d876d7c2b5f276a1c555daa3105445da245f2ab938569a2f96382b66b5f07da9abea31325a8b976aadee15af91da7c93d4d5fe26a4169af99398eab1f27f89cbb4a6be64e424d1112688979397ca455aed63a8e3e0d37c93b4f5da475090b19da2c8791aec769097c83298e39aa4d38ea4c3888aa44c9549094693912792a44cd425f22d4425924ecdef9286e5037ab4a94894268bb63a1da2c48d9da94cd424728a8aa5db1d91a8e0e6b09958942152f95d8ed054d36629c8cd9abe55629ec311649c74919da24e3b3d838b129446a84379a6bb1522e4e22d4a94c8ff19af90b9a5abeed569092e4c369a4c2b4a18e8a7a0af73e59a23af71eeed5c86731c889db4761882d5484a84c70ed50bddfeab958d32c476a842b4de57c50d1da6bb147b78ed44454c74769bf35bb83fad4b9af8b92d476aa431d5299238ad23237e6ab52ecde9329e434a110da8a7a90a6aeda384c5331d3e4ed7baae2677)))))))
(br 93
(br 126
(k 7 13 0x2c46b11a19d628312f528929a35749d4f58accbf0ac9f4831ade20d64954f41bc50d589930720247cd7788cd408aca6b0113566a5ef1528ab395924643b8a529ef54189cd3d434ed664d51ef158c5c6b8b1346270510d899ae53cd7788b922cd177c44688689a7134884a91eb16188f92ac345c8b6685692545d528f14654bc5aef9)
(br 131
(k 8 13 0x424929a24ad2f4ee12c716a4861224da2b908b66a130d1225285ace53d5cc4491858d242c587511432134451a4228da2c78ebd48491d13e35d6311478c921c58b5e1ae512142525359424bc84a23270d3619eb2524e24c8d8ea4b4547868933516129115acd30d8ef917e418a548d428a8a52fca184830da2a8c947c95268c7450c248a861c5509978a992d851e23c88a544ed2723884c9c4751b3b4188391a8d8e17e2a2bfa1951549c4a88a8c4686ad1512c9a25cc93afd3e17f25455528f2269e8718ea2a25f5192a8572143091274a92750b0c9797eb986bb48ca4a698618f230ca5a8a8e46152d7335257c854c95da0b55c99a9f19aa31ae41a9622f1)
(br 136
(k 8 13 0x14f1a71316256b5c2d59b43226ab9258b8a1c4c2b6268f122bf93aaca1851a4484ab626c7125a78c72e65651e2615713294568ab2b4e2b9a1882cac518952b5565c91f1309f5cafe4e4342b6268f69bb49894717a7d898bd2c5862b492a62b16b8a555849cf6b516a34d628708f58b0c49d62d786b945c8b1669190b5254a58cd3d660ea5aae45aa2e51b357e0ee59ae44896a2cd2acd9583d92ab52c4a50f2a36bbc45a9627888b424424ed93aac92bc47693b84b1d222b4a30ad76a12c73c54a24c4bd0c44eca53d5716a45d0e3a25c2fa4e5e850797689768955849167b0b59d84bad4d1978b5898d158a3d722c45a89523c7d58c342d55a52962b9162528a35abc5aeef)
(k 9 15 0xbd2b24f96a3d5425e8bd1ca78aa4d31d1225647f13e3f9d543051a25a889a86699ac7a8f5389a65d5088735d52f91272045f8bf93a7d7244c89bd542474174692057eb92a31354bb48c9ae4d517788acb45052b31702ac6fab954ea48cd5ea2a445a44c335df230c5a8a9c5c8ed7d52d772ac46189731c5f898439e27cc7c27a44c24b57c86576c4d1e424d13943390e63bb5661e2671da84b1c8e9094894a977789121233b357e30cf5233612ac7a9dec723a91a323463ef11ea295563d58e788d11a255bd4ed2ad44345f2475da1deed2947cb0d563b61b3f11f7c8c335e3a30d560b16bc761ae59c8ed3e4ab1ea8f3c4ef0ed4bd663b4f94be263e4f18fa1c47a3a08340c4cbf7688ebd464902ed08f20e268f97ef99f8ef05ea3ea6f984c9c598f53e63e475de4741563af53b6a2122f9122ef84b1c4091d78832ac4a97cb5e4aa3058ae5ea54c8d2322e66ab11ae52b962e494b508f24d72d11a23465f090da1632545cb5559172d5724851722652c958ef58e9251358099ab53450909aa4a98ad509899253d62f61017f2548c9cde226913366aab0de475136892584b1df2424a1c751317e49626f5226870ef528ef44d22ab13197897a44a53d6864852f95909485dec71de5f92589895a275122a92b453197ae5daad))))
(br 85
(br 111
(k 8 12 0x589da82c5482c6428ef516733bfd631d1722d59a334f93d49ca3aff58c5c6394f23a9aa32ff7bcac2148d2462e1dab94b89abd50930c9ca6af94758e19ab92c42447ed65014b8fd4662ec34785a973171726721211aed4749abe5057a8fd3e59ac741c7c1ce3e7f88fbe417cff959358fbd51a4750511640ac632232ff1f31f7ea9c5c92b619434acfe2431d549052c509256c31438b93d0e3358fa56cd7c94748ca1c5c23ab14151f197a92309cac4f9a1c5c2c646828cd7cc7dfa2324663b4f23a47519a7cadeeb3)
(br 126
(k 8 15 0x91b0c3e6771727a9f9054e911415cb2719a4452361898c8dfe26a8f8b8b19ca8f19c274e553898c44cf6793afc889fe464f941423cbf4c827cf92c52252b954e2e5a311938a53fcb90913990142b347aafc3d53eb311a4f9f2232f558a3e2f4312e4168e1867ccc5fe3444c9a261c44489922b53d224c372be64e4ecb313a7287f9233933d0c338c31fe7a922b172a3e2f1311993a464c42449d162e593a62992327fa622fe4ea7172d188bbc5c99a1cca311a5899dea618122cd9abc62e0f15451a6196335272a8962c97fa0a4d505273131394893ec3262264a714e61a7c29cce739ab349c8c3334919abfdf31f)
(br 136
(k 9 14 0xb944c89c9c489275c9ec0e34349d729f172a3947a1913698bf93c74a38a3c4da64acbf93b0c19a4aa3e322e4cd4953d16a3352a52c656629c890b9335623343aac4a52d63b19a1893d54264ea42c757e254a50e258d0c20c6b2fe4e6993f17252d448ba1a144a829d731d17e35966c34299c31c5f668b3618a7555fe12a5899a9d939ee56f10ff9588bc4c8bb34988b58ebfe8630ccd0c789a56ff9a847c4da617f2517f3102b64ab12fd2266d0c4c8bf2c49526acd33861a5448ac4a6a6acd3dcac5454f9ac4e4ef9093a45622c482c6482963435383db244ab0c29d2261ac656244c318747092a45622127b82c9d664249aa3223e2ec33fc2caa6aaa694889f474c34281a55a9147c9d7e34c2d63aa50b3324c22cd329112e8b8671ec8f9383f97e8ec389b9489a4e27f3118f2b0fe4a97f273493e262992e449d32915892b49c95a4e571729f2422157f1d045a6522b1ab85fc9c2453a72c4c9f08b39522b11cb1d1fe988bf938e58993e08b52c85132fe3a8524e4f9628eab6864ecb52124c8ae25d478ec4c9508b5c92522d22b14785a98f1d116b1518116956489d22d62ff12e32492ac64e63a444c53b848b145ae4f6ef)
(br 146
(k 9 17 0x2c4cd8ec9d173dc8ea6a77048cd5f23de3a286918bc4c7b9ea256939acce23b2745e86bf1350f530d7e6699eae63866bc489bd48999a19deb438b8bf334f50c35892b8984899d7ef93b64e122b319a4d4f948afc48c4dee711132c4e53dc7691d7ba95660caf93dccd5faa43b94e06732a448ea94475eef559b4c7a94a918b117f310a57bbc4d150c589da649ee3aef0ce7b8465ea67588a19ee64848ac66af509aa4562e58b9092264c57e7789aa44a559bdc5462658913295eef58e8f744c3d93f211ee63a94b907b9a91368a45da0c7a18bf2c64ef52267b8b12fc63c4e8611347cdeb10debf93a45f2ad10963844c764e31c31dda7cc9d063e4649da1129ca45f32711d48bde26334c31f31f1da7c8d1245098ec9c47522f75f8c748c849ee63c75dea30f74894a2fd131ef3b5c891226a161893b0cf53de0a3dc2fdcb270e593bd493b0df24fc8f9431a654c7d3b33d5c8c9a62c5dea720a66872cd5621f2729a359294ed17f5fcd9431da528cf679dc9c232b3a7a4e8993534ca9162ef9dbde3a0fe45ae4f53c4459eaf91eae50f13b6c615958a3a7ca45ee3d51d565cb271ea668f5395224c4913c63a3c4e561848bd448bc5633508b7a9ca1231d26ab17bc662e8f)
(k 8 11 0xf50a94f489186d176844bfcc37c86731deb1f0917ba0a18ef57f84eb1c68a449aa4ec37cc4c2c5fe18ef5768d12c4b58ebbc296022d4a77a852c649ac4ce58b844e6b1514a64963197f91723e264b589bd444e9e68bbe3a1471523e518913bdef1d0a247cb352c85da24eb34ac9a9ea19dff1f1ea31c9934523137c82c5134c99c1228d9a962e5072cd62a8cbfc4c96a77c7444e6a45dea4d4b529c90a6264c5d9a45c8fcd44c94e5a8b568c75fef91f2254d15249fcc62a0fe53cfc59a265f946671473394e63d463a11239b1c1fd8ea590bb686ad)))))
(br 149
(br 111
(k 6 9 0x43453bfc29dfeb126a8e9197f9ee27c889e4f776ae4434b931cd62c48e87976ae52e0a13b5727745b0c15321769217c8f921289bb4769f3454e844cfe54bb42a63af75c8a73de1a2424abb58eb3)
(k 9 15 0x2e45c86b52b0c78972619ae63acc5a97235cc71fd662e45cb5d17430d6394f159c9c7898e57d720ce595023a93d52ae516ef0c74f8c34e96a14e59bc54a22ca70a561bc572d303bbb4ef1de9f5c89f0fa5c8f16ba5d6a12ec3588d716a5cbfc4a90f4e89d4bc9c5892a4e9cb1908b5cbbd4e15f93927729da9d1cb0d13ac712735cfe274e2f1599ec5388d34c9f618a914e81274b90a52a4d6c7498a72849d1ee76c34619da888cd7cbc42863a88ae51606731cd69f0c75e8c735d524441f4a1436a28789d2a4a1a5bb572931da7c830d62f916261c453a3b61a2d4c378854646345271d1154f5df1108ed0ca2925a89f57eed5ca2ce221ea7152434f15e8a9638ef1df1111387bb572930ed458ed2354ec33dc1c7c8ed2c2f94e8f73b61a1ea6bac4c33b4f90bf339a69e8b316693295ee2c4b3344a9a8c75e212347566f7638b52a49d43414ebf8ebc42a5de3bd4ec714e23ac73c4a72fd2635b4c7a89aaa269c75e2c31a64253a2a61a4748494aed63ace5e20c468f9246f169b0c44cf54265e3c5f2152c78ea4c769f24e87cc95e20a9a8c761a8b8385a9625f8bf6ba2c4349d728892fde2c318e3fd6235c93b0d6a394ed49d0d1aef131d66710f15297e5a87fac516ef0b3899866383e8a735b0de2d388a6424cb329e2225f13768f96684950959be5ae162b31212cdeaeda289729ca19ae495ee485ea14f5535e222353522a84a632f2a298c74164fe77c45da935c8f73d4418d6ed1ea14b43cf691295dab36387bc648c8bf8ed0c338e53dc45fead))
(br 69
(br 157
(k 8 15 0x88c64a3c7433a2e7ba0c5c9522c6322c63a9723a34e4a888a9465be262ff43458ae5fa12546562fd1fa971be7ec3e86a7146475be0cb4353d1910fa1a33172227ca1ce24750d0f13e62f2537d52445a64446f91988ac4f945dfab310e5388ea3e2e475ee12e8ba32162ff1cb17a19c4d388afc8c91d0a1132f18e83c686bf7c9c417f313c63a194a1afdf2a9928a53945c9434656a728b37c9c6221e2f914a88ae5fad71e235e1a19b1d2c51e48dfa13d5c97e9f052c85722e57f1d11e9e8bf4f6ae27a8c99e8eb188bbc7ea2a1cb118c85ebe4889cb193bcfd928ef1c45f9724657a9f1722e57a8d23229dfa14ecd86ac6461daa91621c4ef1daa947d14669ee5e8d15f8ef58c343b4a5468f7548bf77ae63b07)
(k 9 15 0xd72fe62908a735e4b43077ae62241414758bbe63118c818658a3dea6bc14f90bf29de27785fbc5af1192cfc30e2208f28e33116b8ff778b91eecd17ef53fc2d4b92fe22d7a18f94460f3317e6b8f52e4cd286b12fc3e57ed747878d3cd717ed3163190d73fcb94192e1f278b5cff5fd0e222c4a1acdbe3d4ff0b133ae4d70f558acc99afdfa0bd2e4b1418d75fcce0f170ff53858bfdde4647f9e31d6b9430f18eaa48bb4c4d4d3ab89d23af1a1afcef22ed7072c8dde3b51d3bd4e3e5aea31ee7c8295e2d70b3a79aef78e8b13e4f10f18ec64588d778cd62e8f9283c4fe69acca78ffab94626b1747afc22ecd78853bc572465ff432125c828e62b17fbbe22051ddeb198bfc4c62282c6525111495355f8589e325599ae3fcf12ccb91727a9feb1a184058658cd52547c5c59d315f94f598870ff58a9d47237e85c963172463b51d3fe86a70776187ac5d1da191114f231731da7acdbe12149572a51ae78af4669eab13b417ecd162f535e4292be424af166847cf5255cc445f962848b17a838a727d1daa15cc8c344715a96216a1ef452956339478508a5a1bd4284e2ed5cc760f4b))
(br 157
(br 89
(k 9 16 0x47a1a2326778d1c2fce623ccf1710e4787ca3ca893aa34182abd488bc4e55fc9c6987e9a6f52e4f13388c9117899e8e2e4f18b8909471d10e90be4545fa265a72f63d3c11ef99c8868ce7134e2223e2e23af512f495527e89969be58f130e27e8b90a94c8f97ebc4ce3e50d0f21f4cef151b5c978fd2e488bc4ce0df1d23b4749d1e11f1d09923c43ab5db2f63bbc14e78cf5de13e58c64d11f2850b13e5062c646677e8689eafd1af0d1aea18d7474f52fccef14c92713f1731d5a0b16bc3463cbc9f85fd0ea284c9d461ea8ca044fae47c8938eb1dbe6b1e27e9da35cef0f148ac62244cb11e269bd4bf1f27698ead1de5c98e265e311053b353e44ccd7c89d14e9158bf4ce2649f0a7bf58e93978d710a40aa448a4a35c918ea231918e6bbf44e8f93c6cf275182154eb91f27e932264a52a526c76f84bddb1518f251fb170c769c74888b1222f18ec648e92f6987c96252c5c52c45fa23af123af523a88c064e2c478c7633670a946458bf62e15af963c4c4bcb188879334b18ebbd1e5b21249456b1dea435ca1a725788c70d786b946393a72a124249969bbca7a7a928b58cbc622494878d192b1c13a7134e220d37ad7e4289d84908d13d64a89d1492bc5f22128731c89aa44ea12ef2267a8255eac756b4dda7b)
(br 81
(k 9 14 0x16b2731cf725c4e9ee1e31d588f74757a4b0475caa946458bf476464fd418f9394488ff72a5e86a72327e8bd47846539ba9cb1da18ed24af907d63a1b1d25e2f5f2588f51625e9c63a8f24a8ca3b4b48c763b45ec74f927ab0aaaa19c4435cb193f4109aac9dda2ab27888913450d8e9ed0611176876d5613270a97ba1272c94689525e872a94eda2919212769a28d1da7baa58e17a7d3361b1d1525e962868b178c8cd7071113b51d464475ee72aa56a07d295a24951140a0c4e51d54a3d6221d4741cff10e838ad54bb4e511d35bdd7a4447bc743797a49552f963c4c7f83d8d67d0fa888f93de4a8102dc94faa90e253b95621ea4d51d7b91d729c4205cb1911d23a6b7b91d72aa56ad72c2474edaa9aea19111e31d8c888a7d2f1ae93be43e4ed8390749cf7a1d148e8f96bbc4e219b5749c89bdc40b5d5235c2f4889f281b3c9c788e588c6435ce592aa4b64051d1ca7aa351911d3364aa91ea4764e7f8f53fdca7bd0c1f2812a64ad717a17a8f0f74264e8124af138888a3a64b96321aef91231d5490d0e58eb44ed46c1cd6bf)
(k 9 13 0x45cf72322e5fb0713a2b4b931d061eea931cbd47c4c5e91d5cb5c4952115a97978c725c9f8887331c5c99c2f4ce63a3c4c95a9711e63a0e3aef11e4c8b923c778e53de867356afc478fd2a5be4657e17a4e9528f6b88f7788d22256c644764a88bbcfd41856972670b52e4ad7797f2f37c205725696a2d57a3b4f954a3e265b1fa2e43cc760e6b9193f4d72330717aef418cd13aad2f466952b50d11e63a889dab9a18bd2d43b4ce3bcd73f5114bae6267b11d479de37e261ef1d2960e568ff294568ad37d531322292b5c46a322951d54c1c3463a4764a4748ea9c9f88bbd7a37d070f73962683aa48e92f4753247bbd6a1daa9054c4ddaad1179abf46b84fa3a9777c457201731d88bbd4e8523c475de991fe5c8971da849cd1a39632ad5f9ac639725884c91e2c48f88a0d7e09f29cce3dd1e5b23a2c45e97eed929fa4747b0ce3dac62283778830b93da5c3e51d2b58e3da3e26d3)))
(br 165
(br 61
(k 8 14 0x8ebfc7acbc2e58e4bccd232ff53d0c2f6122d5ea444ed5cc1c5cb5c5e87ba3c9d11d6fa22ff5a91d20eed5cc4c7fa3a335091faf597a863fdde4447cbd47ca2297c247294363c760e3e5051455ec243d58e78c7414eb17e89d39672ff8f888c1c5887c9da875aa742d50e16ae54bbfe261027289d3964ab11357fad5aea311d4451e7791d3b4ff8f91189b4c1f225e3a8f232415faa714e639ae3e172fd6b89a9f276a22871723f47fa8f1147a5c929fad789b0c8e87ec46623f5ae24ad731e8651cf71ee8f0495daf79aa229d1da88ae6263e5050d3639e31d8f877c443bd9a849ea9d0ef908aa9a2ed8f87ba3e3b45111345da445de475eab915a68931152d12b63e3f45cbb4f94769e335de34cef7ab1e5eb3)
(br 53
(k 9 14 0x12508f9283c64a8f8bb5c3b4f75c8789f317668c70f956afdea39453bc44bae4479bec78e9ff430c7a18c72d51e23463c75bf131f2444f99288f31e3a1cc21552c718ef54265f0715a7e8ef8889918ead1ae72bf6ae3444fc5c1eb177ca3a8522e7b91d78a6463ab6861173dc87568fd4c9cc7e88756b1c42ae65e4650911349b1c2c5224fae5beb3092a46bf3bc2c5fa3b4ff56c7eae3bc5692f1f9781725acbe22ef092a963a7fc7d134787c847b965f0914e7cbd44998e295092d51f1d83b4c47c2163f570b12963f2f7e88fd5c8fcbd3226a92c5c1353fc5e4ad71fa92c4c3964a2c4a57ec7d1e22e7fc4c439053e51d47c7dbec308ea3dae3bc8ca9cd77f8538f96ba3c2328ecfd4eff2629a8c397b1caa30c63c4cff12148dea618c78991f48dff551077a98688883c4cc37cc047f94e25f1f63863bb60f1d1fad73c92f1f297a3c8c9df453fe1227b0724ad71a25a94e2d5ae61a3c97a3e49438c7484c8e0f452121fac36b91d2731f53bfdcaa3)
(k 8 13 0x35ca70bf35e2693097899ae830ed569fa44cef88acc29c4c8992c5fabf61829cc77ea1424d3a63ab45494531dfa77a65672f1174bc83a78fd22f256b8f90f78e9f3250ad7cc447cbf6264744d62efd11d9fa2f111f247e3a4e51d8bc941eb4f9a95229cc77e9df2f59a3c7f8b5204c717c17af731e3a8f8988eae45082e67e84a5cef1361889a3c445fa2a5da465eeb90a94987ccc5353cb1d66df1fa39552464fd3c88d2a4fa11a7ec8d0607acbd8f4f5993f12f2f5f8f10faff11d9cc647c9e27f8ff72aa421d625994e829f220c5fb95fefd8f8a387ea75063e51e16b314d5fe872228483ea3c889faff72a5c3f5f23fe721e461d1cff9ab1e260e28c952ff232f1135409ca7c9e32511f7c8c37fbf5ae14ef50f158b5c395324697a0fb3958bfc92a12ed2127fc45dea3)))
(k 9 14 0xfd8fa26c324e98869c55199cac4455199c8ad98b2428e3e17aa3778549df2f59891324ad192df0b364c96263bc849871f192568c96fc4d2e31c8d0b3899feef14789cd492a1327418ad1eab324a56c4da641c496a31387bb48392735c419a70792853cf193acc7a99a61c1e4235c37e6a7eb0c848ad7a986c70b16bbc43d53d1eb3951bfe3e0d751ac43964ab525eb309797a0e2b6723dcd392a3c28d621f56a35d861ee6bcd5669d030dfb4798bfe26f90c73dd2213a5494258c9e726b82fc4c3d59272a9c8fa5e93acc939133fcf59ca0c1ea8392b5d460c77ac7c25e6a9cc4dbe2a447cee49c97418ff53ac4b91513465e06f29d3b3d4664eb37ec14778a36b8569aea38983354f4335e1e49c47d0c3c64ed711e3b4e5869317f973130ad3abbd2e33483ae4d71731307d1df0d262ff8989135d510fa9d1df0993a8d0610d31dfa31ddf2f1de7894f51c38a6b51b9c9ca38ef10e274a32b9c64e835993d0ff569625cbbc3be4eb309723cb3978972cc5c89d5a95a8fa3c4da711)))))))))
(br 137
(br 123
(br 101
(br 124
(k 9 18 0x16c264d19aa4a2ccab7ea443466a92abc5892a5a93228735569317e8a12464a7f24a2acb12dd32136ad2dcb36881b56e21c3f956751b66aa12349a8fe36a643ea555e3fd4623cab48ce4509531274b1da68d0d5a13543936a11ae3a9ca992555e2b421c3fa4d5a652047e89992a72ab4890f3943fc87a04ab3f8875bd2d6a4f142255450d7a5c95622c4b312558957310954796655ce52250c2468a4ad4cb3518508fa9b2dd5e494b75a9841a3433f56626c2853657143499360d143cdd66651317693168bfc246a24c5faab56880a1f435a8991327d2be2b6968704f56a6d6e8515613268cd4fd57821c9b50992855b890b5c9a9cb2904acc522234fd6baad5a2522b4e54066aa1a1c43add6a970d786859a663a4a435d66991263ba5733b2898933a8c344c8918bcf52a4c4aeca49ca371d728af256d7244328da579316b922999a87d5a8d7244408d755914af8d712655a4696b34864aa9)
(k 9 15 0x1faab1564c52134d4c8d15f352725f67a272989f44e92e54a9450a42af246a61219ed4c5b95f4515f0d46b243e9d2869662bc915584654a7ab249147ac437e324c5a28689895396c5c37e8b0d64886ad458c5c809015a9315689558b7c588a9c05324056a244ad2be10255a5c05bea9080a32ad498ad256b14d9531ec436728cac55ed19abfc5796a588b72c4585aeb512e64c5d023d45ac843f946ae8af2c66635d6b0d1ea25cab2bc9250c5d2a4d435d03251258799215f3bcccb5495af0d54864c352b0a5569096b91742593530ad296629085ab5c92c3d026921e6b9922a5327b22e3d4fa6f8b72a532b15988c8469fc9325cb32b07b579254d89959c3c528a346a12ad6884ccace91321f4d1528a51f53b22d4c98a42166990852b902a5689d2691335a99216a811ea7115e59b45327b06bab4ab2be56344f674a35cb2915616b2b16ad73261a097a8ca474c6432438ab4a1948a52bc918cc5c2d66235ea30d08dab51a2b4c935ea7214a8872048c89192a5298a426926aa382b4fe578d74e89d48cd6967b0d72b4fe5b83aa5451a04918c8d72466b53598b7122af122b307f25d6e0ff4b59cac8baa6b294b46e6a23553908a513a2acd4278ee59d16521952b2764aad68bb425d6a1da2466b1b26b25055a462e23caba7ce44c86548b7c76892d7d4b5ba15662443255659a842651755a94264a54792eb57291b12317264589322a2654889146b7c5455f22e6fd2eea850ee3ea660eeb36f8949fe55ce62ea511b4e6668bb94545fe839314846b94b518dad48ba568d94728f5186c95531d))
(br 85
(k 9 15 0x7aa1b29152728b728d8f1d1465bbe44193534cee598a1298ff2451e1f3452956f170b39a93545d29868ef2cdea3963a3953528c4daddf29922e1ee6a1846ba569910d39662409a477a1a7292b394a5b5d027b948549ded7123a8cac35c91599527b768a31322451f171325186547ca562166a90a5cd4ef34e72a119a3967254ac41a75b57e7ea5cc4132919a98e16f2b548b1152997281b532cd14285099598b1264e2a986d463a1d52b14258c74e518e3f8b34c4a142ab41d54251850a0d6eaf14623d5227ea3af88fa5b5c59927568f6166ad4786397e54cfd4551a45f3252622cc59ac64a84898b9464c353526a997f88140535048d651e14a8f246a6c90ff2451eb18b9350919cc5c549ca569ae58923251ae4ee6684a4b317cbf48b872953230a992c5d621174c95c7b091335328ba346b95e11f1749522b19a8851629539446b1c728b19ac5c66a646b9ca2854a4089d58c9652296a2dc454c041ec851dd522443b8eaa163ccc9a8b3a7ab2298b34796f170a99884e4eb0d394a9508e52a563258e8a907f25dde54ae42466aa98ad35c913d8a5a44a2a42852a63ab376ba48c9ca2d66a2a495ad440c944c8ef92ba44c96a92b96520eea90853bb1c959664d58e334a92161a778b1285ca9914b9a9de4d4efaf95fa8c9472935599de133011675154ad63a1faafd1447d4494a62166853963a263292368a2bccd2466a9915a214a9a78e5af95e11e4cd2d4f57d2325095578ad2cc8f66ad5f248493c344a43fc74569ae48cd69626226e42a8c750ab31ae4884f9d85cab4c935e5228a858ebbc8e8855695e1458ea6ab348be4529726482148b53235ae494f9489294843b8852d4e21c49121567518eaa5db1b)
(br 77
(br 142
(k 8 14 0x2143095214b5142c6c2f4a980962e91ca508a558ce463a522a4c7808e53bca8a6ec78388543458b96721d4808b3a8a14a50a958b9636991423bd1e518ef4856e29ea8a4c7d1327cb34a8ab6529caa929ead90da8850a645e9f6be858d872942450b1779ca25d7a5b0b97797a549ca712bf2174ccc778ef5c8126ad9ad2c85599523e60e3bca911ba3935a58912168ab374bb42f51e2f459a658e29e3946396ef9a5ab7391f254ca495935a5d65422cc4d6d22ce723e4632f4aface8a613348da52acaa5620852a61a63d6c7288f9ad2e624d4bd256a916247b94214ea4cb1cad99a16ea14284cacc14d7a589327154c36a3250755c8b90659a94ab15489ad2ca5a36244855cd7d66df)
(k 9 14 0x51a643960e518813456ea521292af48485cce4fd68a344e4fd688aca6a9d0e95e9a2b992ac44e5ca4c519688e98692d2730d4657a11a99119a1a367eb44df077435d21d2e52730d3d53246cfd6888cce48ccadbeb19abfc8da0e2a32b46499a8f0d92886ccc4a94b5d25651e1b257487aadc6f9d2b92645ba944860e6f8d14367274a3483886cae4a24b0d24aef74ac50634468af47aa64598611c57a7b24223692cc5432cda26917a265096388568a3447a86599d22cdeab1568d113268ce468c6c4c8a95ec942655a5987109751a04615eba49ca36184a99292574ac5cb290d15c8ef11b354887b1728d3a91b41c28e949ed665cba454966df12eb7958b34345990d252b342c6d0710d4292568966b70ffa8a764961a54642e987874af4a1b4423ce95e9dc8d92a3a57a284e954cac485d2ef11e8d94b121546370f9aa52495314852313b29348a5c951b50d2948caeb356bb4266a18568eb75395fb3128b210a12cc2161e3ac36731ba38a2a1b3941cfd1de434e55158f1b9d85b8a183a0cb2ab4a1a36e594831d4259a8647947390ad68bf454854b94910ea4895acd4c8309d49109ead688548a92aab5db1b9a857a745ba841f4c2b10c7ae8bd428859584cacc69ac4bd9c9d451e3651d8e912868d98e31d422a51e08568a621da278ae9d31d422d8849225897598d1ccb4b59ab451dfa52e6a5151bafb964af9))
(br 105
(k 7 9 0x97106b713241acc106c751cec133252d6e95988e95ac7478c75196c3a52e4a5452473f5b9233e492c76b641c8f22e7692b4e6524e5f24c47ca863ab7a59ac3e56e5f88eccc7fad74752cc611e7eafcee12eb121abf77892d1c92be486c74a5ca5667b)
(br 81
(k 8 12 0x8d11b2307d246622bcafa466af924b1d0b335c972fe6a4844ece45168f257c9fe2fc7295a6bbbc4297eb3948d72334717e929211fb314d525afbe51dad9ec5f8b72d4d64345f97a5b16e2447d23d7a6b9f91d15af9068ce51a7e96c2f5f2848f9689ac2b47d7ca3a474d135aa58f3b252494991de7d8e8ad345734ddf23445e9a277bb476a4aa294557939404fa4d52548be64e28eb33bc988bf9ad4c94848d1d017cc9c475de5989abe51d11a8e9f34563899346a739308e5242ed19272ca424a76ab662a2945394fa49522f90bd319666395f77c750a24a72ca437bb4989da928e53e876cd4a3c9522f907d3bc599ee9e3b4b5a994f5cc59d7cbfa8c75531b)
(k 9 14 0x3f4e9132528e9494d24d52526b3958858c94e994848bf448c95f23a4296329ac963a8f0b14787f9492911f359ca02464334910fea547cd63adf22e57df28e88eae6464d474ca415b29349f3431da2b4c9949257c850c963ab726a948652e63adfa59ac4a4f9688f94662e24458a749312931c9354a664a09994a3a2a5da677494b2744ca0c4e525a5a4d6e103350919acdc4889d8c95323091a99294766e919fc4a4ed4d6a62663a836fcac7485b13b4b92887c9448952e937c35d3137d254ed2e6a13268ce4988d19abf4af8b623c1db615be8e9da5c95f226437d25a5a3e3a1253a68e5b1be8c95387cac3444d53aed56899346722a48115a54a3ca11ae34902588ad76a74215de3b55299928990a157bb5d2475bf4b949ec5464a8c87b908872446b92353147a58552461e7b9a8395326fba42d50e3951e1a526152932549d3dc641699ad2cf62b4c90a13db5c1eedb0fa9bb65224f4509176cc5390d19c83d9235f92d1c15a72d2c72d7e4b291da5a9323b55a254932655e66856e4a991315455aed126154f6d148cd5f21dc7b15f1ee4a4d5be1edda911523bca93da6454535a5a6e8f125a38df13d87bb6a61376f8ad76a4a65af8a148551a7a4e3b1b))))))
(br 119
(br 93
(k 9 16 0x92bd50d052c26b30726a2a4a5245922b2d358bf414ad399a2e92849c54b96891749446961978d358cce1a45c58cccd10e528e6668ce499a2e68c1d257a95f071b0ccc28d7a28d1a4288d56945455422dd4b1b15a10a815088152c94518d1568aac854a1a68150c1e13290d71469b9c9394c66656c5bd3d318d91b3a6422725ac5450cb44e6e29296b1b0839cb442e56a68c860e1172d55b210d1968b931e43072672524a9996a68ce5eb1d15f5ba76262bd14681979454c5214ec2068b2f748b0a632f1432516e555616bc6c5c83e9dc4b96e9b50ba61a2dc48943257a8286527908fb0850d84e994cb45e841a9494a8aa140c245c6ca8e8aaa863468b5f94c6e0eed04514ac99692d55525938b99088bac48e962b512a1271d5a895589f4498b54bae45ba4a76a6e1a46c58c5c5cb45fa2b463a945c96a15c5ba4a4552d945c8b9569ec9e93b96857ae95f9fcbe13110f599a8a63897a2283c9c66929568244e29716e5e83cccf21a3394bd110308de58a3ca348c9426b619786bd8423d3648da64b3318f219f9110b547c1cfd69848d1415aab4296b1128afd0aaab4a1948a1a2c1c15aa16b8752b444af5361aeab11e5686f51b1d2325848932529dc1c68b1c84837902a324d6acd0ed3466aa286f42456bb6ca344ed11e49cee0e424d12b6a9a9e6f63a4636f9)
(br 105
(k 8 12 0x5495a5b1526b0b62a4f60ff4cac49d2b506bf25e3d53b258b92c4d60ff4cac49c90956a3ab93da5c2c4b531c3e57a5a9634b358f91394cc9c8ec1c979f28eb1e36102911f27d0994394f465073eac425cfa43af4f6a312f4388f2d88731d4b358889f32715a4769ec78d93b08f2e61347212266221eb397cc9cf6b309c9ec8f3b921455391468317e425115e89958b950e4cc88c24ed4b884ae4388f94893988af452cc2549211e62a4cd259cac60e11a52ca43a94b1d3e45e8bd2963a4e5f27d0ad222bd3a91d52c9456a227cc2472946212a123a88ba55a598f954a658e9b0b1212b93b9293b49cbe42e4ad47c464e222b94b84bae62e2951d3e47cc24988e92367f4d9114754a48a658eab)
(br 81
(k 9 16 0x139132d712e35ebf3f1f28eb1c264fd7a92d2d60e3fc7c9a2c79c8812528d3e4b16b9292346ba0eb1728812645ea1c8d10e94a224e49735dfeb102c4cb472b50e1f4918885fd1c912b5fa3fcc7276726bbe4b74b1226b89135d32264ed968408bf86d1e121ae990c640ac53a19a9d394bd07d33652869297fafc949fe4e99ab7998d728e6bbe51106baccb77ca229d0d74e8ad395ea2dcd744613290bf2c4fa4c9daffa59ec4b8754756e1f2bd1f2889333463a971068eade7e17a8324aad222e51ff391fa2f4b1888ff9ca5c2050617aff9cadd07a593520f2915a3acbc2b4e59489991a344cd5a4fd3341be4418d14ba471d63a6c9398e2349fc754a2227c9632723a425f2c748909109448a541cfcb11628ead5aeab07b2c62241df20915e90746562ff1331113363a0e554ce494d148be6723e50949c94a22555337cb1c2a7392fe5307568b144446a5ec741dca25eed04cd2e13291624cc45ae4e49ca6ccd0bf54a724d99af93fc6886fa7b1cd704d9c6520a1a79be7290c1e3b1b)
(k 9 15 0x11e5b056be511849eca79294ed2f849435153949df22b42ab092d6227cc9cd73fc6c7ea361ea7cd2c7cc6e4a14aad44456be6122971b16d32c70de2b6965f91d4a60e2dc2e4b788c247e95a23ab93fd6ed10ed4247d888ed748889fed19c911478fd0ed3465a84c45395bd2c42529508f99c858be5fa4a4ed474bd2c5d23f44f10d6f334b9313a472ca49ca3674c742856ef910a7496e3a44b906b7999f425b658391b39652889114ce5e46e3a2741f6971b7cc945b95a25e22192b72b5f30910a3e55a294ad23a2b4857ca856ed111b7c8b741907918509d2ad0f242acca92da658e9b0f9928569ecf9888529d4889f2911f2ad7e84795c48a64b63e4fd4442d50947cfc35d2d1a2e50b988c24f639472a64b50c988c251e4849d1da344819496588cb456993095bd2d2e15a4c94c4c89915ad1a189925ad15bd2d8e099b2963113e4426522662215a64a6c569554ca45f20fe48a2a1bc7724d0a3fd534f8eb1e36ab))))
(br 127
(br 105
(k 8 13 0x51a0f3313550a0e7eb0c4767e5ebb44d96a17a71618a10a9388ea9b5887d2641c536c3639292f4b1569471465691d4c898a6d86c78d90113345cb19cc1453d42a8c760e264bf17e26c8f52b0c9cc144ba6245cad2545793a45d2e779cac5fa23c2c4ee63a6c7d1571723a13f23a729b58a648d8770fa98a1cf623d56b5137a889b0a54ba3e7e23c3ba6e8e23c770a3358773da24bf0ee28d8e9ba5b0e22e505aa3c26e3a4c5cb33888b5a644dc478fb4b51b0c2dd071dcf623d56b50f64d8c63b8a120e51a6d8f3316f179c85f8952727758cc5fa18c5bcfc8e8a110b5594a6214254d1e6a142aad3e727726a2f410f314caa5361f43e90e4da649a90ac350b1e36f9)
(br 81
(k 8 13 0xab6bccc5bb7c136c33252e6ba5446dda404ad6f8c935cdf868c90d758ba44751e237196bbb67ea9083748ed2962de7edf3590727e4fe66e94d88727e2dea6ed8daf49ca629f98615a64a6c07d9babd3663088b5d564dcfe661da871365fadc50cad9486f9cc1e36f90839fa9cd4c4f4c8fd26c18c5b4da5cd7618279ec4b98c1ee72a95a86b98e6623c619ac6196ad71fa359af3b0c34b844b0cb56baac9988ece5110e95ea1d322f5110e94463a9761a6e7e4545a8bea92fc8716b070ab2fd862a56ad78db940a94496c2843e6727146912ab2f84c9bebd1353e51a11a914caad06046ce51250d2c9a8ad24494a3676df3587ca0c46a3a7c9f4728f91cabd418a8c76469911a52d538eb7c2f84c902e50ae752da460eabd4bb0d36c7)
(br 101
(k 7 11 0x3b474c5ca9129252ed68c54619da548b7688b5156852a4838a5ad50e1a25aaad6e7f13b52e0e5e49abb68eaf7cc6c24cb712a548b5ce4eeaf15ec30ee339515b84c92b3957ad5f21fc4e529253519b8f652d393babc9c8ae2a33751cee5ba6da30f0889fd62569194455e2d493272af8b84dceeaf8684e5513a93a56a6c23a759c825563397eabda24dc96c5c3ba0e9b24c27367544ee3dabd52df)
(br 77
(k 9 14 0x3bbf42a57ae928621c777e8b13b5d20bd4c9da4a5354e4ef471ca7c8f976c1e367f0444ae991423b4d1a1ab66e1d2346734b1d23a51199a1a9cd1c509d29cc6cee111729297cccc7cbb60e3b47abe44c9dabd0ea8a9397ab456eaf1a23e4d19c8f9272d15b94316e7d1a223d8630c2c5868f9fb96221cac301d61af998b440eb0d7cccdfa2a487877418b13ac344fd0ebd13f61b95d29715a17a85222ad728a117a852ddf24442848b1d7485497b0711b5ea145eba4474f999adcfa1cb354e48514a468851398dcd5f2ad23a948852b5f2b768907099d0dca4c5fa839431f4a18da144297a2149126a755cba5864fcaf10a790ea42c6c948a5d0d1b9a82da6b4b2a4858eba43f4e9298ab48d0f10655ccc2fd2e8616cbd2b42d8a6ab8d92383b9532c712e5695e5891d1923260a8ecfc43d63355483babc8e8774189ca22773aae45090a43cc94e9114a502b7869294451d09ace4ea56ac49493f4b9054a51d57adda220281264c941488a52691192b66a2b6528d102888811d66a1d50152b0c54572569010eab9132a974c758edf)
(k 9 14 0x1194bb7c1ca977e8418af3baf450b1dbe5b14a17ab16f9070a1b94c7a5ba4fd17a0ee273358bd2d2adf579ac4ac3f5a27c8b572d2d2e2c61e12f0d6f8fd3947ea0ed1147998d13969677579ec6f87cc1c52942c74981f25ba384cd2d8e7757c6c2561d28f8bcb4749177eb9435e5623e2e152e93f65a3a4fd35d3b33222748d7a196e0758692a54ba47ebe44458664b951f3f4b8e511707b869de66fd0775483bccd2a29683224a59ddcae90d1a58d10b57c9de66b75788d0cef9464728f9106e5a587ca0e67431f2b704fd869d3f8ad26b337cc4446a3a475326191115250c151d99ba49a864a24b61065f1317ca641ea9d41b0c72b4696fd638d11422a5d32b1d23b552689353f4a916a619fdca77256475a2344b5334af7cadc1db3f548c3152b572b5c4753228586187353f5ca082992b4556728e8ad2666a8926ad17cb1e36ab)))))
(br 111
(br 122
(k 8 14 0xcb0c32edda3b6424accb14258aee2e952324e60a8ea521224ca04b925a9f951406968f0cb5889cd2d0f3da766a2733503dce53a5850f40503052432993893caccb2a62b4b1102a126491a296c4994a23d62bb04a4fea52c5764153580a568ed2e2e4844ae52812e42532b769022532b58a756eb30cb8b9622c4b32ecb99a858a060a05bd643ad4536b98e88d11a4c9371d13659cac589422e50946aee52d12565d8bb9a88d4e42849d295672b0794d89aa6d1aad15156855425422852152aee52296b3122809514d61e2753f246729b0c32729aa3542bb8289a96e9b1461228d5d88d11ab74dab44ac3fd2d6625a7f5d89c913212a2d14da963ac7)
(k 9 14 0xbb15a5d955177455eca426e56486ab1115a2ec90a8d7a1372154c75170c39a85289aa3d5ab309a9325ba6d5ac714aa98e895236a588c042bc25e9b27eb73baec21e9b5ba761a26a9b052c055ecb0ee21c4da048f9f8a11448186aed52244b09944d54a5093a29491549dc23d22102915493b191459f887a756e9b5983291e40a0d0f1022a50e28c952245195258a3e4e8396ebb5e91d30c2a69ac6d22b31024bcc3508871029154aec9ca7e99a6a1b65e21eb74e88ea1e9325e8154a6d8f0513f5144dae45b85150aa15d9de1a0ad2bcdc11d0d9ba6d190a52b50a2963f9363dcad0f4eadd664ad2f4dc5d8ad51c9c8ac645dadd7a2dca90779b96eb311e4091148af45b97a15186a6d670f0a99ed7ac907710247cfd5223c23e7e87152772dd7a2dc87a66a2a7e77868a2a048f8baee0a15223aa94dcac52c54d15771783bb4434d110664b1d4613748a646393b9aa941dd224eac566162d143427562b365859cd464c34469925453152b1d7630c47b2cbb0b19c9962057680a94344478b974ac45c93a919c8a5b0e033511e122a92bc47ac596c98b858b2c40aec11765a7562a909d488774bc7b4095123c9ca1e9d58acc2c502d110661966325394d8d114b515db1e0a2ec5893a4d4a55c84d4ae58a4415d23019bacc2cd3a5cb4415e599d67225602649770d16661936296a55db1e22fd))
(br 131
(br 124
(k 9 14 0x50c6cc709d3d91b7eabc2f49cac6363246696e13ce250a755e4e4a1ccc9c91b4c986336125554599cdc948a8cce730f11d4c8fd92d2d8e9b0938d90954426ea329145af92ba39294e6a71b3f8549f55ecb04ebf64a27b092bea3939a9ad64220c4ea524eef64f13663999092bd4b139a99ee4e26f55514a2aab3b26e630ed8ea42928852b6521bd259cd4e364e468d2c9ca6e94925a9c6c54e6ea5a6c5697a54ced8ea30b54cd179c917928bd153171dc4851a81a28aacccaf09b4296a5688150c24408811ec87a4ece1af0f3b89395d46524e5291432b8d8bd0d1a58d141a8c68ab4a91254253650d863249348a858ebb04daa50226d8e15e95236a3274b228c9914651532245528922e9516254a6cd64dc9bc6ca393a52d8f2508127a4e429534503dabc88b0cb726d3a28cb726d8f393e851d86a3274949334e4bb3bad45da02489014758ea94785d96e8f24a30c9627b0f5ba742e845e966b5bb1c9e833d1517566425155528abb94a0542d3)
(k 9 14 0x34e6729051ccc61b4c5a986bb94c845dc5c3f84a53acb5792920b014754603fac52a46943295db441929ca76a319250c46a85069b0a195b4c13b84a0d1abb9492918669ce60a1a6a140461d4411a69a84a561c8450946d18eb1c23b1b42546236c31018e90f94a6d8e34c6984d962d382a233317b09038a6d76698888d394a555e24e69abc4168a9b63b0e5630c96aaa23457a5457af434e8aa561ca4aa82054b5561c4423442a6d8f1d9082bc6b20e96d38bba451828ce3298d85445ec6d367f11b4d8a8a531b4a897a528ed4552bb95894a32848b796aee2e294af050adcad3f92746c9d57b2c3599649c56c6ea6a307b958568875495f2915256ae6ce1eb2950aeda2ed12610e318f69d5791d46c264fa267054453aaf0e95e9338282655b6588a3ac74d847afc4e852b1cd63dabc5e9621633382a3a88a6da621252da37b2228ed9c82a3b531333460b1b0572353682a22494d18eb1d4645d050d33b8b11f4f58ba3c68a3b1b0bd3e95a23a469f5421431d44484c8d360fa9da2f4b1372352b1d76e5))
(br 107
(k 9 14 0x55b2c65c5c11ea561c145d88da958646d3228cbb236c30ab93a367b5ac445b97a59a121caa512e5daf586156af8b89d08cd1e3693accbd27293c5c275665ec2412ee5a58ab0febb1caa39f84bac45e966a512e51c34b917a8f938a32841fd7a4e5caa51462cd23358db0e0ae926a2128b88da4586b3828bb1773518627b0926a9c922c34ec1445d760eeab1571b619174249956c45cafd05dadc8dd44a8a061a3a4cb28f1b0ad489654e9471913a4294b51add66132b31d24795a5baed7a1724ec3449d962edd2888bb2be36951764fe2a3a61e2dc86d451912a4e923358dacc43cbb46d4a1ed5ebd82bb44a9421ed3a2b494a6484bf61e4344e4fd3da755e09758c44fd619391093964e286719fc4461bf425622254897e9255babd56212ad1372ad5b3312a1ec775590d2ae66af0fe25d39949555461b0f658a1bb44ec950924b39272424c398856b9427a764afd152568c64eccb2ac9f331394f54b3592525e9cca484c34132652b5669d3d844d9c7ea722be4b5355c9c47a1a262fd4e4584cb25a59333b5259d8b2a04832249cdb4206224d5317e8a99299488a720e2bf2b64a9155cfd462dccb3f450c9493a7215ae57e92584892a2f394fc828b12858692c9c494ca2c4715eccc5ec26c28f15a978ed424b089356ccd9645e72126ad266a92864b291424495a49c2dd42479285bcfc4feca9ac9e222449aa25fa30c488a1428852455b2515a7e96f179caac8b97a16f33588408e24fd1e3b8df333b52554c3576f9)
(k 7 13 0xc792a5ef50bd16eb3a8a4a56c84d5451cb75d953518dbb431d3621d661671d2a250a63351392a5365f96663d5459955204a8bb536858d84c50e3ed4450933554bc4c89d5ace56ef920a46c4ac3442a75f2fd16294a3a1527b4acc72dc54aec84acca3840aa58e9b82854adc9bacddae9)))))))
(br 105
(br 131
(br 149
(k 8 13 0xf70bd2c62ef113645a52e905889594ccdd20d612abd38c5de216e388b750a742ece30d1298ba4af17cabc7c8a522aaf7484dbe422c9350936f792c7441448be4d61d29294f05266b5c442755ef941c9c50a42828b57c921173053e666414f91e27d2527ca864af5102638f75e9210bb50bbc2f536f794863d546384dd9572e988831eaa50bbc50886a1536f713631d5a31cb950845ae54ae98e886abc4cad45b8bb40a85f30913a508a12c422d629d9c81dd2ab114540a8576107274c89d102a1428274a582b1c1c4a194a5420542f97a89d2843e54252a147c8bd3e4fa3e4a2a2abd358f950a65e24343a90ac71150bb40d165231e3aa1136578bb2bd2a28af145516b112a445091772128af145a95d2c3)
(br 141
(k 8 13 0xe53bc3be8a3be4eb11de78af42c54530c1aca172c269b1726623d864e6a68b858ab4454f15e963397782667b0913d80af48aac5caff176142ad0a528612bb7785797261b1cef15b1774ca45c93986a2e27a2f4b72c672ff72c1416b3d16aa32c5422c458a42294938baa49b8a980a421329b0ea9350b1c5094a26d62e5748e905ca4c49a6ea574a8423491539294e5254dac45293614b4f16b5b49c85df1d139488b545e02143175d9394849cc1414321127059c8b12857745619012464e1269b1290e3398297e90aa44de0290ad448936b10b59b8b530d4658a42a18e851a42b529690a86124a4728b1a78a12c4b529699aacb42aab5a58a2a855558ce5fef9)
(br 165
(k 8 14 0x425011730511f1d25a80a221f49922dfef11337f9394cd2582a3a3fc48a027ac14929d27ac7692c728a8884e973051171d7a911475d32109b5c9ea42435845ce563151092d57a58c65fe16aff25f0988bbc4d93a21290a94bd2c68a638a70fa53c9e0a0f76712f9bc262223cc71166388f28612e98e83dc7c7e88b82a0284c8c829631526616a6996c44a7847ad447a94a184c75fee50bd1e272a948d2c51d3e8b14754214a5cc245c94b1d748ef2e42bce2f15d84cbc47489bd153d72c24394a515250b1dd31d27a9c8d24151a39539588a18ebfcd7172665a8b58481425d5abd45a943099087d1cc5a8b72ed430916e5a8b70e55bb1cbb50bd64a0d6ff02568a71101a2a64d6af8b8bf132af16e5798e31cd6e5404bb9384dcdc5496a8f08f84d545a88bac4b57f8b763a863af9)
(k 9 16 0xb718e72abc3bc57ba65239622274b182857c9cf17ca0c57986554a17a8f52e4c3829093d424e72c3152908a14e92f86abdf23e62244529415ff5b1229482f50d9cac49182905a7929444f9848ef2732141490be5ea414488a59cba4242a541a2e88bc44856a21a78a0d62f96189ea0b171f272c44829622c4ea419cb157fa2c3956207a94b2150a1a74a0c5e8a1778f590ab6520b974b1d0d1eb211fee58290d3962243418672af0ea4887d1855ebd0488ea3eb0cff9c9453fde2b11caa97ca6c778c37881c51a5088b58ae4aa942a51425297af108d90bd45c96252ba652394f188886ba4f5828579370d04a68ac3409e2a1212285867aa3df2bb23a7a8ef539863964a15ee514672af61223a849ccff0a5749e2c31ea7fa123fd09468ff58874a9c5c98e7fa863a53072ad5ea7f873848a53d4fd4e4f1619ac7a8e57f83956e5abd45fbfc878593a672b9348bf3d478a72b94251a3fd6253cff1255f94e738e8e90a13bbc5875b45848a02f1091405e24a49cc7484a3b4974b1c2f6023a8f13895a29452c75d3214347aa72445223a55a4863aef0995697e10980bfd7a272ff58b95361ca394fa74a1a8b0b172921434e53bd6c7a8e916240b968a869173d450b0de26b0f123ae9908408ea51562e98690d72a6d7723))))
(br 119
(k 9 16 0x1274c64a12a858dbe40a92f4b18eccc18f1d51c8c17e78a42a90429d58e76a84b18ec6d360932fd0b1d26a5d8999d63ae95cc34a585088aa7c93a44e559d845e93e95cc532276b318e94a848e8c77691f26c931428d296532156898a64a514aa10f750c744856a2d4bb50be64a0b9a6a94214bb9d85d972a5909592645d17693256a550c744d97648491568a5c5cbb52bb5d2050a949972d342e4bf429761664da95ca11b212855b2912109b8a976a149859ba4a11772152c74284915997a5a8bd4855a2b447c9d76ed0ed599765e8bb5abe6370912226d6218e8b05f4758e9b1564dc8c4c57a4c58e21c7d588b18cd2d461625fbe50927a091769317cb1d4628d633916222f315f89b16a8f9ec745e9622c4bf8e8bd146b52fe12e5109475225092745d62ad8dbfc3d4ff5f96613291568e52b446dca9192f27e2eb30f18baed4a3c478c5c5da044c5763a50329176a55c88dc8c4ee46122a78d89a8a6f1177198ba948da662b6461165f17645d3c528679acee2eb912972a3228d2309b4bcce2a26c878d88b25cab8bbfd62fd15d9784590717588103552954e5acbc5388b8bac5720b925ea514ab153932fd0a72ee36f9988958bf17f3b4ae4af99385aae424f255896af98e851896a24ad478b92b4f72713626e8e5d92556856ca5cb2f1554751e2ae4a25e5fcc452cf62e3a4478bb4bcbc31d5a7b27e3f3b0e517247473568bf5ad566e2ece5988bb085abc767b1b17a2956a4752f5c8b52fd321e4bf2771f56863ab42e8a526ecab974cae122fc4ba7e1ee4e9cac426d624c57e424b545e7b1b17a0f6915c9092655a17e991f517588ab5ad2dff11)
(br 123
(k 9 12 0x86cbc415294be321055c9d61a1dc8690d5ca2c868e958aa486af4436724364a1530d74b1e3b331f22f6324061a16b4b1fe8b10d5caac5a98e45cee3a48c4f89963cbc639215e858c761a87c9443d0d58bf44248f5e891c2484bb484a031d63ab537370f54c51d8c8f92931d84882a3a2ddf30993893adc5ba3a2dd574f8b87aa4eab212425469b2021fa92a6e13370f587925828398c74da6b258e8e93f493a8c485494dcbe135b91acc166ad3988b2f4f9435fe435727a95b13e8ea6c398a34dc8c84d2c3e6121e258c761b3b929330b9a5c5c3fd164dc8dfa22f1d4248ea1e2a6469b0a98eae5d2bf21e18f1d3e450ca6122ce5e0c776bd5010a18e84dace5f095685990263a843b49927566f508329e8b59a94436528ea0a1630d16254c15255f89d20c47458c169e8b59ae56e0c72ae2f1d058c363a9b2949292915942c761ab916e568755c8b318ead768515020d27f24481215da4863ab352c25d32b)
(k 9 14 0xbf4ad2341482c6c30d7f1108d91b48d36a508dafd86237234dac6624444c6364189ec6d664c536a58484c65ea7098cbd4a07397a9612b310d4c54e59936b19dbf458a2e1cab12e42cd62a514a63853a95cb3194846dcb11808bb0a52e53d12258ce5072b18e45d7229cbf26d631d059cf52b5cc260ae90bf16f2b93863cec10b2b5397e10f3b1372b59cbc9b8c34dcc795c4431d3621a855390521d671b176428c75688da6eb352ba612ed16e2d4c72dd1b988fd10926e631b5991121a26d5b98c6d7e2fcb32629aa6c26cbf2cc5a92f59a167711162fd2dc2265e90966485361cca95fc6e6e2131b109979098da6457ade56f90bf2ce5e09d9089cc858eed17e1cc9b638c759cbd5a3945cacc3954e3b5665fcec2ce5e82cad6e2629d2e5faf516225c2d90d2fb1d464550d998246e558c35fa162e51f22f4b1729dc1f272cc501a5a0ac78d88e8bd3e6773d0bd3f62a8ca3a16af90a56196a5595ae588d2c2c5ca0711d5cab12464651da5af54610d72ac5fa30d33162f90c34cd62e588a6e6e2b4f50a39d8849ae96e52962ac7b4a872add622f4e529635b1d473922e4ec3d87b56d2dcb1121a6389dabc4cadca58f6ad0b745d0652ceeb172bf41dc4c6a68f5e8ad638a313d4156e1dd868f72c6e3e4349888bc75e2bd3e4348f93088e9f3313890543509408a980b944757a0ea5acdc4dd014c48b5acedf226c9884e9628b26e6e2c4569ee3f4b11722d633b72c4458a1a45df206999c442634b88ab4435314593626e6647e96b172bf4146405325bd4d7a152515315ac05f21628085aade63530c242952a38a92756e77728a9a9f318bc6d7eff))))
(br 141
(br 119
(br 81
(k 9 15 0xa5334d704cb5e1a4c5fb2f24e5299a6ba347ea4e3f50d6685499a22b49534fb0d6bac42c290a62d786a0e16ebb35e12ed02c55a5db360e125528b10de8166aec52b945293216e812d956d77e921344a10cd2958e26d6e4ce0ebb0e65697a52932e526639532d784ca43a97a529624c84ca464e4bc4e4fab16b84ccf4396629ecbe131117a17b15425ca2855a3b4b56b86bca49910956c445696eed3d93146509232396134d16eed0fd3c66676cd47895a16f31728a5395af2946821ceb151494e5318a8d74e6336516a35c913354f350a7569351493ea67156b843a9dcb2917a4e5ca9ac4562ff17a445222dd764bc34693352cb119384d52256a9c26a5f29cab98e6fb1837aee8b3306f2dd764855383ad59a52c92873336aaad16e2d59a41cb74d94931d0748aee12225070ed5e96241d6a7517a20e9b5897e912922d4eda1a3e2d4554249aa7291162cdaaab5fef909ba6e221d4b12642647d29e9e132b544b5c2657a588995f8f737854b1cd7918998887d284b10fa5fa656e76a6e1a495393e44e5f2ed18e2dd3666a8423d9a5b94a123274e646b12921be7252b442154e5a93652c860e25eafa9f330cd486ab3f107142b75dd143465f49242889a33d14a4d9ae14b554f4e64f64e444d18a93d127552859b3784894d55391122c4b73e91619d6a76a463b4b5558f14457f4317a5f8b750874d3d63491233a54e35cc72dd362dc54a9d7f310b13c64e2c60e22c58b354e1ac5f912559645f937315b888a244ca2278ad4b16bcf5ff1d)
(br 89
(k 9 14 0x222324bb768ed2ed7222ec966875214325161434f4991ecd07d22d6e7b8b13a4afbde4a484e93ddda9b8e8ab1da8eaa4272e976a74399163d89da6b6108598d3cca951113e923928951d29d2a5da9b1354bca4a627939916996bc341333145e6a2444bd23196485c895668749bd4abb14ae513a4a8338ae8107974bc54a3c422e97314cb5c12532b3502c9948489726b9ec6b86bcf62e1225b5393135d332f8887291948a9c22e329893d17731888bb396534f262176a517656b3653250c92ecad5297222d9b1758bf4262fd444a48f78e994929daad0fa929274c9458bafd223dc91324bb18e215ef1d4d8b5324bb2523254efd04296e8b24e9e5f89356c5d9af90bb2ae9ba467a74a42535454f498d4e2e132bf0d7b086ba66634b0c935ce54ccf43dc865252ca5d353d0aa9ae854567a7b27b65888a528ac91ae1cc855a565648a5265cb290d78a87fa5976ed0e5989152ee7b1197843a5e2657e91137aa8912fd2192ab5f2292e93352115624e4248cf44c922bf0a105f9cee291748428e7119e8ad05132542529268590cde3b09)
(k 9 14 0x2c4e931c5c8989da91939aef70f6294b911774bfcfe294444ed2de3a7eae48a90a3a4bf788e5324635396e63bfc17dd27eb5d1743054ba63a5c9ae16231dd33b123274c5fa29cb50c77497e8d054b1dd31d0ee538feb17f9ef2316e2e4b79091d3949111a2163ab95f853ae5d20b98bafc94a227f8b98b937173178eba4fe294848697fa3ae96388eae47ca3a9b7ba4c3253235cc91a240b956e2d4c91ae64868c756ab7848e535c849aec97e8889f2ad35c0f6a745e22869177cb252a1aeed47446a3a21a2deab1d49c242b612f99085cc35ee253493c453a2e7b93b84c75d23e43fd0994884a7622e52222aa917cab43f522262a745c98be5fe1f29d2aa9184b2442842c35095c884c44849f2915692512317548b768c757e730a535d562944714a45d726baac3b8fe2943e696a12b4ab938589d2ab6b90d04490acd1e56f094dd4cc60f95ba6c2c4a62528e962d72beb74d9bc4dafe662222fdf29112a74a3c35e5217307769078e8bf7caa47495a5b884c45177e84a9d2ed4a51d83a94294c9296ed838ed1bdae0f33d4bc52c846490d4263a7cb356e9b1a22461216f0935e421f2214ad8ba457e294d7748f9294889dad74aaace633466adc26e12c723b070e9948e98e8a1334294a18ea22e98491c869f263a2e6f109908c774aac2e4ad8b91d83afd26bb)))
(br 123
(br 89
(k 9 16 0xed090a72a4a16561fb494e5230513937e0a495f256852c14f980880a6480a334b1da8ba6a8cce5924e458a4573450fd10f9ac95623965215a72adca7842b44df97a4df276891ac4ed5c9013f5350e57eca4ed2a65896e405529ac5d4b312023f5018b8c9396524ac959ed251224f54580c5c4d522df11e4646948b460a2b5014acc90f641455d162e4c9054d5be4e495a053551e4a51d35205a2917cc9c3f66a256a1c0535093cf54580b24869fab18b9250b156992fd9492910d3dce44d96f2b29286939959f458a7280c5c284f643d2b589174d458d2523252329c9254652280b7e0a257053f47e92b2460a7d25a16f2b9ca8a152932de631720a205474d498a761a2149ca5a954154580b7c47a6a2b496c0552b57cb349284d6c72513292bf6521a47e9ec3f692948a51ee727d242244a13d89d28d63258288ccbc97c841fe7a8cd4c3dcd42849d295960a5a1c850b052729889d8caa25b5319a92f54c35dad710d3e96a51c934ad0d9290d768a56f824c999bc3c2859a6bc366a156a12949282950a5697e7f2ae2e405be910f6991562d2bf1ca6a6494a8f9384590aab11642a64256df10aed48926630ed325164c5322bd272921a2460a80a3c1da6fcdd253b931485019ea9e21656a5548459324c4ed27a5f95b2547d6c3352645cac28445cae0a2e61b4f5b872a4c3ec1443458a6349af8b14ac5b875265270da890f9ac9480a1adf26e10aa110aa986bb5371d)
(br 101
(k 9 14 0x1aeab13b529ae8b0b11ae8eaa4ee4753b45a6c12a4691d549dc325528b5785591d54cac8b4d94c7c876a0a8ba94ff136f95b8a526cd7588404c9a29fe8b162d145d5e2451d35c475017f9aeb505aaa5fe23a8f52adc529aeab08d8e91d3a8a16491734483be5226babea6631be769a214b3135c7694b1d3fcee3fd1d14a3e5fe8eadc4c8d75494a2a4a564abc3e6629d8f921f357fa3ab145814b1d98d6c1fea9294b1479054050f57d0e2e435193442a454a2c80b45febf098be4d17f921202a93443e91ee552adc988e94c54a264ed6baac2963a50d5a4359221aed6babea6731da2b5f222c2a6031722f31528829db2b1da829013f505349314051b1715a988fa529291da56cc4d226a94ab51ad10d15696a4d54216b2d808a90dfb2a6aad1e2b598be5fe2dc94ab4b52945a8a19491e11eb552aa63a930b5409332d47fbe52a15c7f14a7f9bd52245a209154ac486850abdf2ed23a7c9feb515ed13190d3e4d11fe324a53fe72b12fc850f9489ae7f838ad63af11055289b202a58e9ae7faa516a3)
(k 9 13 0x334af0f146bfc5798c19d4f6685099aad3a5fe930b92c60a0a966c363a7ca3c909ca4761a2c5f224e9e2342952949d3d8e23b0d4b48ea52a9252828a92163a7c886c764a14a94c7532475da9395a6c7491e3a5264353223a7ca4d23928e54144c5ca3a656ff23b0d998e913a4295331046dce62731d223e629110d82ae4489357893d8091d234f998b362ebf1353b899252b50b52e45a972a986bb6a625b2b15226c42898aa28b47aa63b0d252fd998a916ae591b5c688e51ca7c9a2915f84aa64b51adae23b3711d23abd9ba6c1f2ed122d1938e53b63b070a976829937255890d5ab5cc623aa53fc7293911af1578a98ec1c80a3a50dca40453dfe8d1fef92931d5e87fce44c5f2912de789531d395629b04daa63a214f10c9a1aa5febf21a42857548f123aa95a88ea148ebc44688d8eaa57ed74589191d9ba6c9489ba6e3b0705b8f9234c34511aa516f1d8387121a7d132769d48e8f93ea024a4ed1fef9a1a148e94a4151d434f93e9053e6023fc90bb4f9a1985373923a24a52c760e23280bfc7ccc491a6f1d4daa58ea3)))
(br 127
(br 97
(k 9 14 0x256589076694d4d48b5f8a711eb109b83a8c2629aa8ce24dafd7a474958812654f350cb132a79acf45ea528e8991329d9aafda2f11365e9a224c9b29e5629cd19e89592b6bca43a868b2c8f48c652a23ca726c4c536c75184e60e95a3ec70d71468f26d22bd256d182bb46b8fe6f86b9fc8b5895e5588e9faa5254a4a724ac14474ada459611d58a2d7e14b3baacbf9582ad4b5082dbc54b52a2daf358b85789aa85572b15f070851718ea0a9a9d5729b10a415355091d132469233566a9d8e0a322e0e4794e5f99c29d5e0e3535187f31d3623cbf26d170114e4d838a6cfe0b6a545b5c1ae8b1be8f5288ea6abf518d728c4c52d4d5ae7f31d36755eba4658b54793615ecb26d2a29655d0d1f25a1be73075194b32ca726d1f0ee538df4dcac459364b4df075891f147070b183a3c4a9faa7668a1a8c98945938a32c66a7121e4b5354c522fd20e9b5fbe4529623a5568f8b111d4b2ac5296251c7d1e28c47aac519314f51f3509523ca59dd4afd6b851a74749f3270e96394687a3421ea53e4b198bf54e0e28b074a3562ab10aa70e222dfa9d14e235aea35f82154a589dca7222528a53c94351a0a74b1c3a4a1ac4fe4047551842a72a545b5d36e5)
(br 81
(k 9 14 0x47cb51d2a70bf998a54756ad723e6bbb44d876d0d4e232ed6bcfc539154689b29d6247e6a20e9b11d4c47d80a9c8e922bfa985b91e262c9539194c63e0e3392731983d4dda23c2a74f43a6c4fcb6a70c64051d4593947501a9c1c469369a85729ea6bf74af40a974cd5da1da5e8ed47552e9a789c99a4151d54ba49a84d51a8ebb64743538ed15246a9c35d4e3e414489431d13982a3a4651d06b48ce5db5383b1c2ad1615d6a0b14396e0e2809d25763d3d36404475525b9fb3118f435383eaa54708d0f640aa516a708ea2d5398add7e14e2fd6f5331e3e4044a51d54a9ca114a509329b29639952b52a62d446aa516bf0b64c96ab16b90522a82a3a47542267151331d58d2416b1d50853838d14a545c1445c7563391322357a82c049d8bd3251d9ec260ee50ed568b731d365388729d962dca9a9d275f85ab2c96a4e49e62bf8093516e18d6a6393566a243354b318a763ab427afe3e4249cbb4123552ab1d76a134b11eaa899cb4999db39ba9bc4a56a84afe0ef9)
(k 9 16 0x8f97e6723a770775896a76b5c0ce8fa18b53b4a1a2daf3f27e4aa0a5897ed114e8f949132475da475bf4323246a3a80a929a91d52535a1a9c9ac7dd2c713574854a6ae95f858c8cada2c4c47ecf6b6a79cdae2fcb14043391d6389522dae2a46b8718ea2d7ee9a1c5c428f61dac74d88d35d1637ce906d3c4f6b28e98ebb4c617e37d62f109a9de2e2a5ae26d8ee99990514e2fe2ef103c51b358b8cd26d8ee949cac24c589ce620e963a6e9e116b111b010ee29a8d8b81a526918b739d6d17315f8b111d2357e5891d91cc5016b91d25447516bf0fe8b8a745ac44aa0b010736b88b538d716239a3b175f8a763ba686116530b74290554ccc6396e16f05469052fce98ea4e56e50ee4ac1dce71f22e1cd4f435884691f43046d554f2b11e31cad3b8809dce71f6685ba4c8f85396e8bd0e62735fbe46f8ab24dda23499204b11aeb51d2df0e96fcad520b72067a829314abb44d480c155211639d0d5e0bf12aaba19cd62e98b857bb4769a48d15a3b5114a4d246a5424e2e3b476ab51a4d456bb6a68ecf5050998eafcb1688b712a83a3eaf16f4316a2629b569074a85bab50e7313121d5a1dd071e44c55a80a1d6a930a9c7c68a2ea9cc4e6b112616b2d4d42a45aade86152b5a9a2f3139afdf2cb)))
(br 111
(br 124
(k 9 14 0x23e478ad1cc9383a448fa0eaf2962de5616e472630fa19432130f52e0e9b105538b111e53c1522578a710a3260ab708ecde0ac74d81934332927a7831c9d5a8f08095a95a156e4051aa714f5b886d3d8e127551273f4ac13d26c79ba6d9aab03ca54855381952b28ead41cc6b115a2a60a0faa741d629b8e8bb1262aa7921c934dab6122ac4591a48a121f68a630c99b9055151a4de6a7357b2caaa5e8289d264e61354ac9ca3a4eb123aaa901a2a6b2f1434de3a194d193c15220ea4bd233b057e3aad9093597a0a7726253c9acde5e284ad90849c760ac710a1214be62242698ea155ab74d93520295093a296a2466a5152b2f1375152b21093a78752466f055791f28f2b0f61ed2a2b51e4ad232709123ecaa2893a18771232b2b66a711264acce204774ae02568a7c1522a915253c652b5264acad4eadc1bc3b9d4919b8750eaad0ea98a02916396e9b66acc22c8f58893598ed5594f4ac4aa4258a0b3720a588a7a4d66254b165d0cfe4dc774ae6a1122860a6696141d628f13a4a91e404f62448f66a0ab3939050a1a164231d3741e0aa113a4dd2231d56cd26e4dd0f1226f83ac536c3)
(k 9 13 0x9b2aaafa96431d0b111a5da84bd29652294868a590a6e3ac31664c893126b3569520a7afc844da4e2ca42b31761bc7759aa54a166950aac9c9b59a96230123a63884c7d075d92708d57c345855357c5d96404910bb4054a1a447ac49a9ed2327119409425297b09052aa52226d631d5985dc34808ea48acc59a0e4db1c8bac4255358ba948391e59af587050c7748a726e424ad7645c50c359628474a3c52b2c8693763a6d8645c4c9224dcbc26d5a5094b2125ea39368cba5660c395a2f3d11d868af294a161ba60e142bb17a54b2459a44579762851765c9c8b98e5e89b4656709043ce24d522c75984ab1d21528bb1770d0eeb35089111ea52cd7ac382bb45d966768b38885894ab3405079d92f0a5599370f167019882a4d157b2cb3938cb1522c5213a54a26eb13a49acf4d1489374dacc26e421d34319693548b5295a210a992d49095574a9567010a72bc9b9089b2f455936b974c363a2cc59a2f010a126e422f5d30d17a8bc1d86f1))
(br 131
(br 97
(k 8 14 0x1630d34486af44869a7ec5c5e9a2294d790ca4136bb0eaa311a2ed368b5ea2e45d2b14a48646bb12a52b5e5212191858afcd72951a48c52c85368b1364c9212851ac704dc8d162729b3a92152af63a0a545c5c22c5dc8d621d4bb50c340df2750b1c8b8b1248296730145af60ae9048ce60a4e5d2414e928d7a415a204d94e919cc14272714dba656475230a1a8a730528a9c9722ed42e986bb41db394dd462548f5897e4dd1d0decd1454e4df05146bf938b112d415226f12b0f12d48afdfa0ea23d22b10cd2163a19b473b4ea0de27d1ced48a8c90a0a66b1c588712154287aed36f9)
(k 9 13 0xd72024251a58c8d054745888d123a6ac62e22e29642d70b590a2ecd94bc44356248495a433394a0a126c709b14aa991a2c485263964693c263ae90a9285d24752735c9b2128ea4e560935b939476874b8bbb42fd164a8a92b5224ed3611d76a449b16acda1a661429089b82c7490c24bf49be43f6126b99220290a94c991a0a8e835e1ab105b56b216bca5e245c57c3457a3a82b45da1cc3190139d144d95e162630912967d5897f53399052fd271d13b398ad2852624c49ab420536a19085a95a935fc25f2cb0d152866c356249d7a334d7948bd14a0deaf2957a2bc40b358f290af638d786c14869215484da2c90c257a1526f0a9489372363c75d2404d7145b28bb46c25051212c69e244a184c75ca4e4ad11d4db24125454a8c74d73b54a449c95a6485726c8f48af43f94a277194149cc7522d10c957863aecc984854c8dae0a938d4468ce63b0d7689b3f42de72a5d14928faa292524aed48c9c54a4e9286511b4768832696c776844942b71a250c9d5e214afc943887128696ed4dc749d9059b856916a910145add6a1554daa27e9be66cd15a26eb742976938ed49c8ba58852d4216422d5035566c25f2a3))
(k 8 11 0x16e851cca9222b314a4cb0c4156e5f9115990544482a22a727a445054da9586fd20a5885ec257614afd15192a2e3f45ed46130559ba44d94226c48656a18489e90d97a1c136859eba44d8a1a6d0a5b92b4d42ee572f26a4d9433695f533dc15664ac4ad21435368561bb4548f6254a5495d24349b284a95b8af2dc949218eaa44aad43b87353895ccc91c9536b1659170a526e422657e8b618992c458c5c4c5328bcd4619318b9354c64b2916a295868bc442a4a5458b130d362c454ba4bf4cc749e92a2a4a10d29d0f69529aa590bb566f1))))))
(br 101
(br 123
(br 149
(k 9 14 0x56952529ae97054a2c7b9487b86abc4d61a1ee525f85291a43cf729569294750523a6bc35629b04ac646baa4de244af3d8869ed36ab1291522a51737578ad2c4949f30f4d856a6c41642af15a5a952d74b87487b50abc84a1a9b09b1de1ad75594c2847fa74a55b83fc9cd7559090a986a2e8d22e84a4437e1a8ba545086537a2d5e14a5fa2c878f63fd16af0ff878ed3fd7e9ba198c5b917415623d4a55a8f5244a5a98ed15e3d4a51f563054e8b715a5bbd4344815ba9422d6e285435682ba2c68a75629b1d21ec68ac48d4eabe522d4b110f7cabde213250adc2856e58a6c588f91925891a4950894a348bac52a3248b935565a23eac48d4eabe1a22e912947ccc408d729f2af8ba12a10af8ba12e913a3f9274d42d4dfacd8d2957c35564d45790152d353916a3455e5b9f42956e254b0a9ad1b9cc445ec29ca8426495938f94a5054289aabcb56f8ab2742fcd23ead69a1be68abe730d1175894a2c52ae90ae9e335688af16e8b8b89515e5a96252a2c4d9225295ed18c8b12d4b70b168abe1b437fa0c0ed8cbd41a3194ea94474fe8c8a554bfd6a0a994b5c84a7487a327c952465a2ff568972744ea6c4a502103294ebd4275162d5f25490d465a2ff5b88c952ff23a3fd17425f2910a99491a435f22a63a9b0ce4bb5c45d1d7283bc7552a555a4c5ba4e4c9274e8559e31d23a324ed8ca4f094883fc9c1629d82d144e9321629d82ca4f17a90949c2448b328830ee8555c754a2449d095868a14e9d4549164250f3da64274ee27506a557892ca4266ba4d56a27449916a99289d76c342c53a509273e838a74a145890a74a176c149489d8c91d93c25aeb3)
(br 153
(k 9 15 0xd112e0d78ca1aa957919475466f16a54a4c7ea325b891939ae3e4d11a30d57a0c8ca1a2a4d12ad6239490a548ca1aa921ad1578e53e51d5b9cc35e1a424d70af35e1a9521e8c8d786aa49ca1ed121e35d3186b9652434a93442be4ee58284dc344c8ab52b963a0735bc2423a915891d4255a9b2128e8c94761aaf04366ab14d84ac355e1530d3f556d77c93c2bc5ab5e1a41c464e56bc3d090af0d2b6a62a9152b516a09539aad52b16bc3652294a92bcb18290f2bc87892a62a986b5c569fb097c858a6d514d45ab94949e223e0aa916a23446abc9723ca3a6c9354c363a770af324d7868a52a49c9af071af0f2ce988a92d5af0d0b586c26524243255e58bd60a21aaf21ad716f097c92125282b942a64a9bbe48c9365f89b19249b5d530d8ea2c5b898b24b72b4e62b4b1232ab4893d16e54cc4989d2425273251d0e6b147c654a4f5192322c4ee13a58a0da30d5784b87349ab43ea86af0812451e98aac578734595649c45b251d47ac5eb17)
(k 9 14 0x12115e326124a56a2bda30d086ad5ca24c7354c748ea1216e99868e5434b1474495faf920e2d4713f61b53419071930d1f30f0a554c75264f0a97ca42152f91af291aeff868734a45494252b94589530d8e9291294756e1f4a95aa4e1e8b16256956578a5395522b47ab251d3944c854c754b015b90d1d286cb5fa234435628eadc49562fd202868af3d422e02a55b90d21b2d7ed4d0615a8d3f448531348ed7f8d13f52f235ea8eadc3e5fe4754aa949c5c6b9ea17e57d4c68ace4e1a2a9c1435d0159cbc1cc9c9228b68bfe3228aaf0d1829db271922d4b1116c98c85aa0c13aaf2d4b141b44bf93bfe1a08b908af68bd46bbe45a90d16af91a22d4b19ac6516ff878b121e15a734b8938ad08eb739d4c8d2764164e39ac506a513a16a812752610c728b580d2d1e252834b85fd4c8d21eb145898a5254d4a4eadc264c9a9acc94ab464a1eb139bd4a597e192a92c4e62dcb143c1f33187854cc5924d522bf4582b5da949a42a4d156a34f9498ad1f2b50e622d1a7cadc4e92239916b141bfc3fe1e4b8b113246c0468846d16029743ce6415214a4344ff52a52690e6435292fa343f52918d2a0754e92a52ce5a2b141abe2f43)))
(br 127
(br 149
(k 8 12 0x3a55d2a44a96274bc43e5862325ba0e2e84919444c3345e34b0b116305444d1418d109d31adcab1052c5a28330cff2729a829622bc42b0cb14a90568895222b52fcc32c5e22dc58d514a916a70b52156e832129314e255425a89b0f14e5ae7f58b0df21054e94ab714a45d2aaf14a82aa420b1741ac5d30f1f25a8f91f2635798634456be67a23243df2ad0de4651133aac22e837cabc989197691743df288b0d2a48c26df24e4f143d16c3588a512a4d93745d16b1152465114aabdd2df)
(k 9 14 0x1170c98ba5474aa42034b2fcb1a9ac6d107ca4e2f0f1f21f2ad2c5a23e51749b7c3e48ca3ed10f968ab4c9a98ed11b1712a8bbe4a98f98bb4506af1f286874c3cc9948c922edfa983454ab743d0616e5fc3d268b22a22cdf8c84652776d4c49dda8d116b186837d37110fda5c7df2a311629d5e1628b8790f6f8af1865fc9c4754e45c3c15e4ec64bf93bb451a0a2bdd2df8691d47c2c63adf0f516a78952bf4586fab437d36b12a4b50f55897e8b96c3df21324a52aed3f48fa3af10b72acc66184398ca9ace835793d4151d0f58ed9c82d4ce7271052c62a8c9052c63adf08ccd4f917f1d31c3c2451d9b8b16f9190b70af3729d620e6a75fc761e8b6883e49d498a7274e70f02b4b58799d2647846a0c58a3c9ca4d3adf2964dd6223a7cadc52b0c9aa62bf27a8c9357aac61e8b08d202415a28914b2ae7287a54e61ea9cd2c8e9357ac3d1614ae92c4b73443191a234ce9541abe2f430d75196a28c3babd4e4051d43d16273191d31d6f88318658b7c4e52aaf192808a13243f54ac316127aa1dc5fa64ac5be1628093598bd458ba61e8b8b8a345451c9c162a3938b187ba43260a74b7e1a0b62dd064d85894e5bbd5170f0ed8a8f5232ed476963b493c767a12af53f60a4552958abc3491a8e88d4767a8288eabc8b58b7da323))
(br 131
(k 9 15 0xf11e3673948e9367e952f91763e4ed57c34689ca6f868bb47ebe4f157d4c1dad139457be68a17657be6523b44955ef978858a2c26d42bb0ed4a87324af158abe1a0d1768737c8f978abea683252869e225278be50d8791723a4d9527ebe5be931ea788a9c9c93a35da12a8c91a17e812564eed869ca47449696475296fa6c6baa44263e2b4b192bf5f2a30f1a58475629b1e2af6f9059392754c6f89b7c9ea57ca449dda9d1362555f0d08d3e458c455ef141884be4f53c46b8d7408d7868d778aed263e4f12bc768951f2b14db7d2761cac15e116b161c5c2ed0254464c24d14eb94649630d7e92d22e37cbb86c2435d465d8579767d4a9454f848d4c94d9d0d2ec59d3a86abda32776823642a3242df2ec34576b71be729a2fd1217284ea7c18d5e51d4c4f85dca5476768c9dea24ab12542c5aea90285634557858d14b5618b56b8b17ac847698609dac6a30f6b90f16ad793857a7cbba2c3449d5e2ecaf30e5224eaf76b45e3230b157986415a2869231468bb2493c15ca484fd163172a22ab2193c142c62e554d790841c9da3297a8bb2fc619ae93a548cc5c5188b5b9095d813f274ac44a15784e93e4dc245ab0d7f0d21a8c96e1cc4fa5686a0e4ed1768484d194bd44461a4a4ed68b0c4452f0a388ac61a4444d9064aac642d77888b15a13d32730e645b5c2b49939abca2945398f1435aea90d756894a227d252d743562484d712139abd1a15e2b49939c2456962d75b94528b0d10d4a61ed754d44a294586a1209524506b1618a315a956bbf5f333)
(k 9 14 0x589524ece44e95f27475090ab6195e2733549d4a54c042352757a12ed0b161841666af54be494a028a8b12b642415151625695f21388af275019a880a7a9089d82a0c5593a9f2028f9390528699ac632f50b30e6b14e9011d24f4ad58ced4a2b480a7aa5848a511e59a52b17a91f2cc489ac4353b7ca2295222255a30514ae903bcde6626e7d47e4622c732ae86b157895223051d2888e948a02a508b276724647748ac586fd1094360a263351871726a8bcdc98a2f29435fa2664cd6337434286b14da5286c744a55b090955a93726d62c37c858accd1263170a1cc5217c8f95a89b4cc539cd6245d211f2b505745ac587377a88eacc4f966459f20cab34ae4eb114358a6c5a89aacd62f51354e96a1428b07acd53ab358b0de23a4f5061c85eb05093ace56223177e88ec84e50e6498b730d17177a8b30934bab490aa4b12222c4a990a0458aa211156a55fa2a44dac43954e8bab686737ccdc9591712a295d22ce76e57e8b32633316b4aa0a9a89aa84ad2a4aa72cadf3290a92c5d212aa91369d8c395ac5f30d2228e8b5868992ec2666a4ae22b54a85a93a4aca44ac451d26a5ba6566264256994a9252eca490c755226a9b2667725214f2188899122a73d66a950e61fc929dc92a6e46a912a4c9250ef234eacd6216e854d49ea544cd2aa909ba189b1de6630e56b17cbc5af0f))))
(br 97
(br 131
(br 149
(k 9 14 0xc71da8eb7c87a66af1026392643d3e3d45ebc55ebb18e2bde23d4f9ab939247216f8f93c4ed41478afe663d478be49cbb61e8b10574915769294dde23b476a52f10f54a5e24e5da8b878a72948294e52a2aed142e9142484cd5394af16387fa52cd08366a2ae924286a2a94bc55e2729091da892145cff14550ca5e24251714b293fd1d7484aa95da8b6f8529424fae452b1c52884a0482ae542ed24676848deaa129652f15da341ea991c458aaee941a6e3c4e95f85cbb46bbc435de2991e2769f28587857d23ab90d87a147884f419453d45ebc509919294343cbc61e715d8bb47450c14a50bd2964214b2914b1166bc4878b1af49d428b938bb4205422157a2a24e515afa0c5d90b235cba58e3b44751190876d7dd2b919a748f13a6424452aa512a2be771226f43df2b16fa6c44420542f93b576222415dac7538a54151104aad5be5dbe4418b53583c9ad8e5d8f133bb53e107110de14b1d12b1109531d430541ba43d8de254ff142f10633d8e29d41be55f27)
(k 9 15 0xa763c3c6f88ab4493be55e29c4e91aaf63a0c2bcc74197f5b21a2fcd78b882a0cbf90878c352110d8aa423c62f434691111752ba484bb6323443c54a2b2f1588a3ac57f170318e28358be5fa8b1a2869f22449507ebd4e94aac43c4e994a0a435da7c8f13a5053b6a23b463be64ea1094ba4f190878bf62ea541aec389762fd4625288a2de2749111eb0525288a0a83095415da7ac3d8e24af118e5186bbfd11459115dba44145cba4bf458e95d946ed869111766ba7231e0af512a468bb5e95552a22e99092913e6b97637c5eb1d072107128cdf2ed0f58d442c64a87bf5f29b21a29da24f87112a68bf55e2bc90a1a9f6f90d1da78af4939ea24a9178b4434502868d178a7d463a490b7cab9216f93913e58ba42f68af18c9c4336ae74a129ca66485be515337888690f4e5a2ed1394854a7a891a2bc45566619b2929672e9bda3441827a9cba5064aa94998e99c9beb18b905688992c61afd458aa8ea3f53f0d1e290a1b0f1d23a52a86875122ed3c57aa310a48422d4acd0eaa378842916bd2724750ab974b1d3608d26e5226d73211292e51ad117a28da25146509f93a12a2af61aed0a2c850d14535a8d1a2f5364850d10da2af4e2f102c48141a94514d641a562e2c61afd0bd0eaa1040af68a95136a59085ca6c5ca7c45ac420c8b38936a186ba57723))
(br 127
(k 9 16 0x8b29cd701caaba1ab6a70d155a3c1edcabf938bf4d412e8f2fcd74586bbe5574338c4422eab47b7c20cd75e9ca17ee514ec73d823562bf0e21431d46b5d160d794a3a5fc35170d78b8d786a3f350bf86872cf4892fe2f4355ba445d164351755819c7355d0c8bd6d4e3450d13a22e8b58b957e1ecab0a73db963e04467b1752a2c45dd25f946ab6bbf431dd26b8a372a1e394fd37e2a2f4c7162e518edf0d74588b868d722dca1423a9cb4363ba63a21a50d8e831f29109b9dd164dd4614674d0d8ee511651b5e229b1ae394c74d88789957916d131c4d833ac4a35fb95fa29c7f0a1a9d561ca39697434db1c172c74d97e8b0d635cc75591604f72b5c204755eb1d36a3749bf230d62d45abc4e535e861e33515e952d422d62e53888b12ac74d84b9563fd0c31c6755c9c2fed618f4b12e63cccb2c3e869b4284bccc6bc3c4194e5fc9c588bf5a98ef10a74a8954153a2fd6a1369d21e939274b9c562e53d835c9e26a55c5cce0cd8c9dcd79fa2c14d2a4fd1624ea57288d2aec69b845ae43391672ac4e2970829c433a344450938a6d722648d25433a8556c707b3b92702eb1e9699d344b98e2862e2847b93d8c22d625e846cd463c15427141abdd21ec4052a8c91aaf0a138874a94fe294b12851a8b1175284757849d42f92f67a1f31715e45c3476c649a8af93c452a46449d5ef966886cd426aa163aac5eabc4d6229393949d358ba95d2830b92c4ee254e921eb14b91d4448ca3a88ae49511d1d572e963a6dbf2b)
(k 8 14 0x15b1197e9f219deb4355a3c7a85dbd45dbf63e831664e509559e27a8951dc559768324a4f91f23eab9cacdfb2326a4d54a0975c942e908d9a96a1073552c05e229652cd515425ea2cc831fc3f95625a9541c9df32b0949732b769f226d230b13dcade222e1ce6a4ac9b97bd44ac9b4096644516f14c826dcaa57e863d2c63aec2e67a1dac77a92924e66c349d7c84e94249c3fcd54a7978cac0ca1e4cd2c4954092726e33cd53af918ef51164a4f9444a51321ed3a4fcd4f222c4e9fd62f195acc9b8769f343638254f2a52c478895769f2971ea1214454a79255dac795a6dbf0f)))
(br 93
(br 119
(k 8 16 0x1aeb725a7aac23d65263ab4324a52c64e8a8d711a7cab45c99a9f102254cd78a9478a32b18bbf4146b51d237aa43c9cab16b8b13a572474c916af90f245ac59b0d27a90946668f98f8a52849b0d1478cd244a51f52e5fa3ea3129508b96892990ab65e21aa10d2d14a44d9424855a35d46f992891295290d156be5fa4bc435431d74c24648f52e43a5730976890a5acd18e4b51ef511f097c8b113bb2bb414666d5612b288b58ca4484a38494531d297a896c859af941840a1a0e29f24c9b5cbb42053622c51c251a58ca57f0716e3c62218e93126ad18e7c8a194c949498e1aeb931d27110a1638a11222dd4aab31c4766649ae5da2e622e98482e4f1b18b93b64e631295fccc55ebe2863b5d2b95fa4c285f2426522223a5daad23aa1638f526ca578a0e0f2b)
(br 131
(br 145
(k 9 13 0x5ec245295e4f9622561a294b110952b1d0d72bf449435c856207ea55631703896e8b58c842dd2758b4652042a96434328490a7c1c53ed15cbd442502146d19494527c22c9b5493f2b1454f95ad15c9454bca92949f14a9528c8e95a4254638a6d8e09fa8ccc5095e445514fc9c2d4bd519430986bb427c58bf4888a358cb61a515ca2a44dadcfd1722a49b8ec85164346bb9486a432f1ca45ac6664842849f5cc35be172c728a8ecac508a127d730d7683a902b92b43944db1cea40a8420536bd12140972a514231d7a529729f84ba42d53e768e95290d58827ca958c941cce21cdbe9511a27d62b92561625ba0e2ea59d890a1a8b12a6393e4850d45ccd1710d5891752c9422d6eb56684dc345aa2e76a5452a4a5a963235daa96b8e94ad17242749da4850d58ae44692b48517529174850d58b3454890b7d4a76828642df5888d11ab7242869c57aafa291722ea13448ba42a504192afd2de2e37cb790ac5eaf1)
(k 9 16 0x7c897ae497bc5db0f0f1a597e878f51724fc9c78abda24a47a936f96f87a8bf5cd8c5f97278a1ed709f5ca1b271e20e2b93c6965fa1e9b7698c1da444ed48b1cb9568b722e7684a5ead1424ed468c75bcec829f276c9d423a493bb474ae5293c54a434b92527ca22528df46bc55e3e48e9f3092228e8817cb7ca5a1e43ea29685c9fcc7b1bb5368324274a1a408e95c9e208f5f13683638ed1f2789d28321a6b8ed5cafeae0a91ecad272849c5dab9074c75da7ab1c3b4f61aef94446bbb4e2f1a59250284a938bc5aeed4261e930c93988d2c5ea23c8b16f2d788b94ace512166bc622394a2972e915163bd60a1727ab4449cac6bc5dda21317444849eb2514245d2747d1428476ab5ea2b59ac71214d92a5a921495aef17c88289f76b44748b92b4a512a9f26ddac71054bdda4add329129444f235cf545bc4284b1748af82850abc9dae47492ad7425db0d1ea669e24244ab361a424cd94be61e3a45c95e78c447a95f050c793bb415e952964e1e2a55b83d64274ca51141536690af68a562be1a43456936c79d868bd452bc4669725e8bd52ba65209b63ba50d396222849b17286abe0b650d73d52a1a266a42f51426b9215299af1948d1129529ae7a95e95768ed1a290bd60a8d2420fb0d74921345ea434e509b86a42f1888bd15f0d39468bd60a0a55c8b76bbc4389594a5faf58bac46b873578c74a44d96a45b34255e294b5e862442527346bd45ab34d72bc94a866ba1a9ba885799b0d0c729122244cd56942c7938952b457922b108194b35faf94185c95a548e558ba41175958a0a2c52134652f529a2c652334d721a4aa6e22f10b94fa2e2d44fae61a11ab96884f91ab911ad754bb57f33))
(k 8 11 0x12a82962f511e3e47cbd43f5f2af4190915e8d0eeb10af4a962f120a468951dd62f591c7c7a9057e8f11eb434f852972fd09578bd562b327612a7a8917ca0e4e156f91663b89541bc55f2b09abd4f963884c8c7c9421e2bd52a0e3e474f54ec7e8b17ac9d6618f3b1f23b4f941c9c426523b498be61a78aa64356e14a88bc4f51ea84bb58e9b9582132b82ba4749fa266ad2ddf329095c15d27eae449a66769fa1334daf4952a4b174c343b4b54a8a97e92511d54ccdd245ca91f254917335bbc5af0f)))
(br 89
(br 145
(k 9 14 0x3c478a756e5b109748997a8e94a50d768e9474b13b49978a6c938ab22dfa3b4f111982bd49dbf53e3d44595a4f839d14f549c9c95b3b11655d8d22fd5887e9ea3c53f3b1e27acac4c43454b1d78898ac5fa162fd0f11cd62b77aa2e1edf1113a43aa3a64adc97c9c475163a4cd4756e474c997b1c1329fc7457532d74da8e1a444339194556eb1058adca7a5a8c39a5e29c9951c9c456a64465ec77ebbc39525528a2ce562648a513252b249119a5c89155a7c6f9453d5162b32555ac62e2dc6ba627acac1fab9588fd7a8e92de3a8b0cd92ab215a5ba94749fab11e299988b72e45bbc5ea1e3258ea6e1e2f47aa64b50f17ab442959a7aa4e2ad3f17476024945c922d11da688f551492ac463c753647516a31ea26da226c8b1372b588b18eadc244d63d51d458cd3d427d9a8ecdd56df8288ea6c39a8c5e8857689b52ba44dd5a95882a4b5b10b2b2bb374dcbc95b7c4ddbe0b935d6e5f270919789b0e725518bd102a574840a7c95a449d6fc641cc8b0c78ea6ece07545a6e56b7048b26324fe4a2ba9998882d4c9f9bbf612f7)
(k 9 15 0x58caf49c8e8af9a94b0111d26a3a63aa580bc42be968aa5a4764e84bd47a99a57909388cd2bd523d4cd5b84ed2c9f0f23d52a8313d4896966aae4ef924e5b9278b8b749e4a848a1ba45093ab7153748912d486a165f09768b7205ea50c4350a4e916b716e88c2442902869354ebb5f24a4b108b3dc4422d25888b18bba5e209563c44529629abd44f962948275514f87f58c9e22f1121274b9242c77a84bd36555659dba612ed081274f19a8b74d82dd367984890c9c9b1a29d7a90d12a4dd3e4dcb74da049d66be5bf0f21a8790927228a5b4dd0b0d08586a5263c3d362630f21e579316bc3480aa31d5490d4254321a8ea2f271ea8e842b5d1d8692984a6c0fad786a3aa9928274f57681fe4a274f6d7336530f0ed4e98e4652755c5c31e3a94842a0249a6c8ec665f0956866c344d51692a131d12792929495274654a9ac5c94854ae44e90a47552d78694b21a854bc52c6612ed748a52e4ab1ec31dea529724151d0b15cc5cbe17255c5e4e8324a2c4f98b8f57692784838c25561f4ed19a3ec24f69d1293e463c750a9913a2b455a14c720a484a176a75ea0d32913a54bb4a7c1454c757210597a3a7cc5d25172414f94ec259a932127c90f426522a4a52c60a8e866c350919a2e55252c169e8b08194a0a8e87ca0b252527cc243ebb53a4154b212cd3c90d1f294c3c68a130521282909a5c750a0ae43d632921ef9109a597f1d45a6d6e10655c9c94956cd2bc2ad4a9a9f22944d94aab8ec043b5424e93e4a51d0714e9352052af96688311641d65355785cbb43366ef91524cc75370d0b92449909155d64b705955a963a0ca4ed1c810ab4293ab77c852a96b726e522448ea944eadd190fe56919978918ea529b76c25bef7))
(k 9 15 0xf13d42b51a4f8f533448ae448ab562fd1ea424f512afd2128d8fa0c34686116bf3356e31ce53450d7e8e531dd218e415a286a9dbe1ca336521a2e582adc9ba1a8fbf4729e23c50963ba43957e425ae63a8c5b98e0cd41b1d4edf1090bf72ca4425cb055b8c7344e5435fa3b472c2472a1b3321253b1dd231c20d8ea76fd951a31cad1052fda24c484932a117ed172adc3454edf13337d522ddca0df95a0ca714254a6d8ee98e872ab4729a22733521a8fe248fa87718bbf445ca745946e9116df58bfc3a5727e9fe3fd6e3f4ad09d395fa739383f5fe9511d7fba58e294f516e3b51d63bfc4c925589115ab5d46ef15a4c5fa749466f87f936ad1397f892a855e4dadc7fb7c2c48ebb4df7f822d4ab784ba65642446c5ca9202e526325101549ca98bf4808e57f84d562ff26acd8b91d10a9f84ba57e1d317778415daa349428ced10a76aa63a8088584ba5aef7)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [103] [121, 115] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
