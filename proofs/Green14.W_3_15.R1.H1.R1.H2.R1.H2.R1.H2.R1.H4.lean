import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4`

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

def rootR113 : Nat := 0x2000000000000000000000000021000000000000000000000000000
def rootB113 : Nat := 0x8209e000000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val ∈ ([115, 127, 121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 106
(br 91
(br 139
(br 117
(br 119
(k 8 13 0x1ac730a34f94572c642461a8a92f4e451c54de0677c9ea8723a245f2a39b827e8af9436462730b3d50d8ca841cd0b8c851c2e2a2b45051f2513f317c9391472d48e1ab524288842a849f2a5f227447aa4d60f93d53e852a56657c2b49d7ccf456943210508fb314f5f27abdce6c90de10b394b4ee272f90f248c367a23a854b421583398989695aa12744ea1462a364218b414b4448919c923429bc3ca7296a3deeab0e50e32d9ea4248d2d7b92d15b454f50d3c8315f286cf498a1af726f213784453a72cf4474f27293b2106b91bdd0a444f54356297)
(br 79
(k 9 17 0x4b44f5f27ab242ce7f05272214a39fc648c87d9e97a43486a7a7d5892d4f572266959ac2a4b9358e7194684893d4e5491cb19428fe6320a539cc6b5086b2b482a9c8f5a8448fa6b112488fa1f5621e47d9e98d935f0e63f931284e94b56a1f33d1ee84897d055f7ccc47cc94369764f4f74be824c53dafbd59241c909d30927a9fa67038c93f51c59d8c81812d0ab39fdcc56e5a525194f65e959334acc75f829bc958f59e9093de62243071eab1426821cc890b12cce6711d28697c514be529095c9ac399121724898c73388b93586f21a7aac4bf5f968b32b67327a7aa1b3b27a86ccc358892e4c6282a49e6bf2b82867079509723a51263071599cc99872ae60a4edea224a6ae6126b0b1598e944872c14b15c97e32971518695f9e90d3a44bae4ad28692929252e54929c7bd4d3f27a3a4a798d7cfe5bc3e55f9ea4a7d0f7afcc4524b0abf3d829492bf3d7ca868a1427a8a73e9730507da2a1aa6c2633230a798a4a1fe1a1130d23a48ba486a324e473929f49ea4a214895e84ece6812149e9f562b3828a2cf41b4fb250a34495f3e8fe32e5f31435f23dc59ba41627da2cc41c55a58c34528fa44c6612d3)
(br 71
(k 8 15 0x1be6289850b0c7d2626f9ebe509212f510374a2a1cb3149498a26ad7c8e9849153dc515311f6c22b4b224a9d27a89a84def93d5096487912581a12e91ca8ea7aa4a4af70c92b5f27aa131355d042cd5a2b56a16c3e4c22062a57ce5399bd421caf71cae944d561bc52612f70de84ba43187ad250d59902b14bcb45d8bb476061564bc742a5622a626c92edea12e8144ce98483792e1427981cf413b3d81a12e972c649f8509cc729422d4734e98ebe14254ceca2a32a4a4b634fc9ca7f7327e959330ab2b31d7cb64cd3f0634292218ce6a11334ace69d37840c744659248ccc58e82a2986212819d8712442d6ae5f31884b0c4e9ca5261263afcad2e2a4368a1729533318a548e2395424942ecf50d48cfd5705)
(br 151
(k 8 11 0x2760a0fa62a75924e4c93953750854a24b30f972a85a6871a6284c51423e91d4499c429126b23a6496a779b8c92d4a92e469992b307764b14bea30a11435f648a11524e85b50d7e0a23456a7220a7ca8d12c911564a3a4142695a3ebe672a19b89d192892e47bab44f5497ca85a67f0b3698c52cd3a47442b24b90b36489d2349182b154620a959058e94907d3fa24a4a1592b325626e7f28c738e87d454f564a04959223d47d1dc26acd92f9083cf59632ca39bb95426f)
(k 9 15 0xe91f44b93a1f522272912262447d9eb254213a55a2482a9cdaf91420c52860a748ec869d25f4b8b9518489ccbb53a042ed4e314b95188924556bd0e93e94a46448c344651a48ba54e425055c8749473720e82ae44bb2c215564dd314654639a9d42e50e91374ad394bc14ea27a8512b82a5c829eaa364acc103559a65912153a06839bc98c26821f33d212e99180bb1d9ea1a2c2892449d92cee0a1f33d0c6314b911aad284f32120e818ad47491b9612e91923a5ca918912a2c94491b544e59cc166e4f53121a9887cce67ad30f7989153dd399eb24435ee3dd0d4e67a89cb4898f93d4569430d44e5a4f593270e5988c94e6920a77cab45694ebb1022b4a17cb245cb967b230f93d67a899153d472c0c5454148dcb09748a11431d17250b9450b249182cdebe7f1561f48d224819b869a9c434e944aac4890a215a616556a309191976698315921f51d50cdc42b4d4639443626829d289082c754262a1a855593cee0474870542a849d1ca4352210b0559976a710d26e4154ee55090d3dd053a51214ef727a7ca8450c34e948aac2e50d192b33143a8f5648a772a850a394a13151a3a486b4c1f5d2b926e434eea117ac548a8cde05da245054ead7c9660ada0be58a869030ee72c25d2ab0891f5f274891122ad86b4c3e89d28d8a59b24868a9448e5468e93153a152e931523050b35693d3d43ec159240c599bc86a0a858e89ebe43ea262147d9ec14698853ba2653c367211d74cdc9c9ef3d1ef3114f0d72a84ff3f)))))
(br 122
(k 9 15 0x414bf1d28285f2fc54966b196c2c8093b8489da7c224be418a926a26c90bf20e7620e1661968831029719226274a1b2d41aa464861102972a65b0b9fa8c5084053a50acd7e648b310144d4a45089a0a4686966a75588eabea110b9789116660a3d62c9080a3e7665afce628480922bf2ac2261622556c9518c940432d92246b3206033d15a80a32a0c845492b42d66b1096c265665a16e9084a02819da1665afd2f270e64b87325e829187325e5a28c9fa84a54ac6b12ecb40883106c92fc5287f2567391852ced2e6b4f84c59232d064b88f115572d1572308325d3fa8a430554bdc48c3f8f951cdd42244a30b3588599bd3a48ca8accf9509cc5193a1bd3e09fa4ac4b959880a42b33e5428527e54542a9829492cd3d48c8e87328d222ce02246734fa143994659c9d7e10a2ccfea10fe0de890ba868813e8a6cc50d36a44e6a709139898d34b4c753d42a7c4f50a58aa43e48940889215662cd52a364c6c2cd7e2953f3050620a8f18259afc82a4a23c2e9d2838ccfcb652525125525127c93d59c1462cde3620c4b8e94193b518e939c648ca4a4ed3f8ec16162a4a509f64be493a6e976584bcdd3d12341122bf09131a26529fca2a7a2848911f36a468244d639b9bd57031122a47ca5e5a2a42a51b211222a51b132c64627c5592e51b044fa26a5242a912eb18c846922f927c7caa427d12a31829f8da54c4cb164862a241b5f229d3e62a444bac47c9213695144aa60abb)
(br 132
(k 9 15 0x1370a0c557e25e0ab909fafcfa5cc645a8bb46a9a2565aafe5a25c64d34729935d3e92d043cde0632d2e46ce6bf44d5a17e44d929d13e8d08d2b57f1507da08874693b05628c90b54491a3250260853c6ccb48afc69c4e1af925a4ad3e20425e569f5c84ae0af927d8a2b4cb4aca0a5a95a7e621024fb4c448b52b4917c8cb4bcb61af71467294d14a6b0e65293a4b9467d4350259851c34e5112a18a535a1a812ccfe4793b16623aa6ced2e56c8425cd6f74f8408974fc7425e8a2062a16521a6a348e88da667b9cc9740e9a27695a5dca9d13ead29e95a6630497af8a69cc35a5e470d0734e83cd044ba1d5ab35fc0421ab510b3fafe4e11262a34b513e83166bf20b0b2ad46246bf2469f7b88d166a3294294e693a4452a5665a7da61670515a48c54525015f9a641a6e46443cde161129d2b5562748ca95974d818b48815a6931d4352d059ae4a569d7459aac399ca274ad599194dd030b06d7288ea95024fb2d2ee9)
(br 97
(k 7 12 0x4752f0507f25c508e50feb34e92ebf9384ecbc29d9213ab3829fc48ce62d4c916a46c14793fa7c2cd3a1422cd3a5939afe3629ca508964a7d77010508959cd3abf9385fa0b0b32d2e18a9d2844292243850a44854f82cd3b01434c53fc1428449e0292a629d39afe361524fb24b541576f9052889548c9539fc9f13a1012ca74a127ce6bf8d842922bf1428713154a0c1b4815f9338fa5d96f7)
(br 92
(k 9 13 0x34c284bf8dbbc27715518395573f27f1d4b84fd528d15683a444ad020ba3eb969e9769c142fcd392a2a82832d3b9ec644ec7d4bc144f54282822cf6821569728e331d72c0c6595634d2d48dd22ac98b4c4953d55c8c98cb6220fe1ad3f3b17a09635d8c41ced3e47d5289196558cb2ae3e1146f08b414e6569782bdc204a58e83ca7c8112eb32e8892457a24ea746841a446099c17a915f9cc4693e23542235567f048aaca19ba0aa314227aae974519f4bd4891ad32c8670c15f9cc8297e24e81985567f07d41a8c4888d5393351b4c2ccba46a5ec205eaad22f70cb7b8bf41636731562adee1430508150afc4f9ac82ace367f11a46cad17aab48b4c4893e5e90222a918e8ab42d06a30cb4f8909f566174488f2ad1f5ca42ccb40a5cde2ac40d427f05f5f8b350a8c408c6972ba9e84bafcf7a6c8c50a061569da9a8e98cb34b8812f4e551c64899ee394bd20451942b39e898a8c8ea857ed30ab5388150881225464b8afa84d32c625e773f59c150b01)
(br 82
(k 8 14 0xd30a38dbbc475428c8cb44c8c8d320d633b74c0c0835493ed3475d215a62a632d0e52d8ad358e555c8c5390627d5a55996d388bdc2ed6a395a634d2d519231432d08750b4e7a1caab13965a56d30b62b4a139c8c4e90e568831cd432d7b81a691a34b52868a96cc4558b31f5a725142919a6122ad0de394fea155cf64e40c55a46f728c55a46bb0fa50b4e26f912e25e3a2340d6817bc76c62773d1022ca343dd031d2d865a0437a253a0f259c9c3f8f25990c3de4e899273b9666f0e53bdee1be065d965560a19e913819fc4756aa325e6e46c8da673b07f59c9c1673d93ba439840d367693bdd139189f10289cf44f8a340c740f29f9e89f28e3a89c0c2cc4ea067a4be3b2705091f279eb963301)
(k 9 15 0x398a151c6dde1974117f258184b947372668da06bf14625d7e74b4e0246c6092f3b0c16992c4bb2c5057a369824ba06ab7b83150d2ad124bbdc8a8d39cba441c55c557b01829253a492896cc423d5725888cb196d314625cb6559972d86bdc28c34caba6a5af72364a48fa6afe621764c45955ab455a867a284ad156bf1a6225462fd565f1925d956699c418e365591b4ada691a9e1a1bc7baac3783ea1a6f53b4c524adcc4debf92be423e7a23dee4fc659568f5f84fd4e569d26f17a21af93c8779fafda64550d0d27c8ab4ecf6470193a444048293355be5463a4f94042a6632d0a9868ab32df2c97b88f901af92560aac4eb2e0610664be4518cb2fc894e8bf50c05a617a89304469124f50d64880cce0a29ca969be5760f965bdc65c0c658e9405033e53a20442be542d327685a8c3054e51aecfa4046588ed0444cb556f70fe82996404e920a2b49d9ea4af9305570321625a54a2556a31962142faa61a4e5271052faa5037488114655af60242ccb0fe21a8937aadf2d32468287f69923325050ded3434ad7caed2313)))))))
(br 119
(br 90
(k 8 13 0x216a322a48ce6484b14b8f917b0b519237b8a33dd0389901107454f27322a44a8c58a66972022c632484a32c4839e6830321a48e02f78ea6c50a322631d8a9f228cf71ef3b12e518817bc7602a507325d138686b46c86c84f780919404b144c516465163321859212843ec048694256c4df21425895590c2c465424862b072464bc348a8f225d239094625d237bc063aaf21681a6241d034c5424bd0325f0b8c8ad4744c63b0712f989424c63a56c2e2a26289ab32d0b19fa671d13e3c93f8989b25d632386864cc497c943ea4b131422855b15435f2eb)
(br 83
(k 7 10 0x1230f539a522427391a844895221ce6c91ea2aa4bd237eae443491c050af539afc17b2f23a72d7e361069b0f597c6e32a310d4f6262463a20f1d3d444cc246ce6bf122aba08529ed13192475427326e46f71224348ec1e3244cf721a39a844295a48aae46eb)
(br 146
(k 7 13 0xfa52b045292144d5258abc8993785a8c8f9019ea26908895182b4913965a90c2c48cf99fc4dd6272910c289222a94b43ad124dc8dee47d3f4dc225d63dc872254a15b414898606ab0a389881a75ea202869cc8da16a33dc8ea7655a2a60c0d22bf13a17e9139952244435226093b13182f581840d569113b85a0e81a742e93a23c8756aa5d6c9)
(k 9 15 0x20283a5c9c848afc4bc979cd2223a8151a862b1b0978391d8089ca8e26f713928dea8389112f078abac489d64844b93f48ca5ea28426e7e970f56488fa7f6b4e556918ec0c8c88c9929b89915465d60a181c548c9195cbf4899d70d9492d1d689b25f210a8aa063990d75a845184050d5e9ed22bf13675b24a98eb202869ee9b318fd43652978e84b8e6a512eb907ecc51d405ee4e4ad4047ea0286c752e9b09786bae464650323283c54529122fd8a1231d44d42474658d72324694afc9793b918a994a8572fd0c9629313ad1350be42fd722bdf2284216769729a9da9435abe4625c3dca32ca84c98ec04c33311548546484af23aa38d848616a33dc98a3a4c5294450a28e2b1b5f8f71391363da14ce1bcbf2735f39c6d920853d93657864cf486afcb7c84e71b91890be4949558eafc2529123a7323a978691d808eb44df2c92267590d14298962fd404bd8e872bf50d94c6417b31455f24a49dc644bcc5fa25c58abc58bae1a10a970f6359ccaf0e6484aebdd0b3b15e486765e8f24f5317ba6e0323998f50c9759ef1120e2fe363dcaf3ae462371158a3e1317b9d7111d713ae9842bd011ea7cc4d420f560bacf764ce42863675880a6c7aa85ee41d1b3dd921ef115f88da4307236fd8c9cc5097e1f31b47c8ca6d462329b57883a846f75c540f78ebd5924557e0b11e6329b1eaa160889a3b1b2329b1378cbad4703119948e51d63a3dceb91890c1c90a3b032424ee0719107909017bc8d3623b038fa5e827d))))
(br 123
(br 130
(k 9 15 0x2e4f520e245d641e3abd11da691d8391b4cdd70d10d4952243592f91729d875c366652646e50b67a93675864922c321a92badf214927a6c48c345a922c327a86bac90a468fae5ca12544aac9c90a9b11f55936b911d62a1a2464aeb5e8a1156b90f6f52424f6461648f92bad533f05acf63a7a899c749175847e1a7592330deac954848bad0114e4e880a74b516a854d886ccca4a7f2548c757a3ac4ce3e8da1275b2446d87017c841c979ec749ebac25c4dac4a12463a6193375c3461c0448e7a474a09f60e3ae862849b25e3eb97298c919ea4cc57e664765f5b24a3e5494855d39850a4672404f542c8d364352521b2f1a6314892e52e3d4b94967f1f12f071ea394d6424a72d537239d861c3461be441e42728adc74f5869f26f24230ca7a4c8c919f27eafe3647490ae491a3614f235ccf42e4a750e42f51725a851df29f9f48f378a723da7252429286f8d86f34c474e290a86670d75a7c99972242a77a93375a120a14f8d34ebd4b9142af24629ca121ad39f94113f2197baeba24a53a4420cd34fbd4509224fae491abe721f4b5212f915e7a841b161247d722e5d69f1012855e285d627e7d5cb952e13d508a786a4aeb12353a4a8fae448d4ef554cac2a30d998ab151629eca8a264a2ce1634d4fd6b0d2bea096b3d02fd7e7f254d88ea4b3f5c895a7f1d47c5492b4ec9b9fc95ea47cc53d4a19127c92b2ac62cec9b9fc961303)
(br 145
(k 8 13 0x569924f09126d5b2912b98a4aab18a44d429587d4b53d6484d9573d8098c4f572749ea244833253d49494ab5f22ae7e95aa44ecad2e52526e0e1367d0fa61ba52588893a765913b509366380b9456a0223ac52253a15252525569ec80a3eab48823622eb538569ca80a34b54daf43e9425f9860e63a8bf5ec7480bd509202928e5529ea0fb2184cecf60e657c6c7ea221fe021732184cecd60fa849cc8520e21602a110ab54d85c94f3d4c5252922d64a0d6975c8b553c25d69f)
(k 9 15 0x8e9ea1eb2947613030c614f075095d88b947a98644c7d8887b2ac32d86e50cb61aa65225ce5039a9c9731a0461a7c29e760fa633d92924e636586d55a463b0d086c7c98a1b1b619d611f54cf6262273184be40fa5cc45015e853c452f16a538eb5097b1d23a9d9d69f8682a5961613ecfe7725277098192949429d5675c9c80993137c8426060a748ce47a9d62125492e6d48cae1b2912989891404979f64a4ad1313e95bad0986be480a6222675cce1a4bd3b92c445a9221d64bcad3e2448f27c9592552677092d6061f4b95ec76d2d32020e7010c52e612978e91190911549073f489a4a8f97e2e5a71109141c5aa263b015e84c4a113b50b263b07404122c9988bf80898aadd3117292520f013d444dd2849eb2907d8087d9e83ececbf2ae4b110449bd565a8895f96f2fc89d7c809925fd9cfa10234cab2d57b010c214a4eb4cab37bd51e2e44d956f58f8754ec4fd079da7c3ebd48f8ab9ea92e550c760649d0305ea4626bf0b2d30d348893a4593312362569d31a9a27d474adfa20c18d3a226915eafc2460e89b4c95aae4a89236274fd19295cf626a113e959134ad56444559471342592c51a621c3e93a6324eab2f6222849f21c5a942632f6362be3e9279e98cbd89c05f3411218384dcfc61a4f0786812ecb61c342d61abd13f3ae1ae59484ee57091723ad0774af483b963a2e4a3864aa5870d2f426ce96186392b942f55f99a5e8d93117f25426769f88898a84285869391b98c1c27e4b11050bacde3ad6a2a4911924893ea161c342349d3892b44832ea687256ab56c25f32d)))
(br 131
(br 129
(k 7 12 0x9e9b13a3997647d2f19232a69018eb248d897c4d764bd1f65b4c1ec9b25ecb8991b26ccb8e8a13a519759bc27d298c9130deeb64ccc25f1d15a4ec4c9b8deeb6487cc9d1d44c439772f69c944050d09d90a26589f4c5282aaab59223f4151d3769c245e9d27c8f94a53b1d27384901252e95282a6afc95f3132530917a2c5cb1d4d915058cee3244e831d0b18694212ebb74ca5d6b5)
(br 124
(k 8 13 0xde91c8464c9c2d61650484b252144e367f127030b2d233326e2465ac31968da4f41508aac85292f56aaf26693891ccd279e86495a18e029b2030b266cb90a5c56853a36464856a2434d1868498c53a1d92bb176494f2284a7439274a446e6292a1d4a17b011f44064ea157899a7ea9133aaa4a9107d9eb2493c045494a21d4ebb8984894b2543612d323642c80c6d422469f21699a5c2849d80922af11248a8abb6193346c8da669faee2705)
(k 9 13 0x8920ab9186a12364b8a12e5a6b31725797669af4285868492f8c9274cc58aee4669c34262d32863a4cd41142b1918a0a6657a845db4e5e13357a845391999ae60ae504bcde3a2bc972ee4625caf2ee0a48527282648b9829fc9fa5c5ca12d35988296b1b037c560a5aabc09b41cfe0a26d6abb1224e84ec8485cfd5ed35e8d314f8d8af998579acb393cf42bca6c26472105ac9ce613335a84b5578484fb232d5772f16a998d30a129cff1b1a64bcfc57ccd730572c049190d394a11cab53f84fd5230d09869ca7b212599ca9b16a2d448906c39fc2d2e26e454a941cec8a882b952e9b18624ee55ac2d5e27e2a493b96b67b1457284364ee55ac2da621a48d33728890c354c167e8321a72a5c5497a26dca4fad42d448a9d522b497295cad35dba446d2928a5cc642cc960a4b4d315a64c544754e4dd2f61a4b054244291d34dd2142c32a60b3f598e90bb27d6a3788527c37a442d63a92aee7f050891f5224455ad35e850b2453ab4829059f87f1bcd397acc2b5a6bd2326492e2666194ea12327d12e3eae52582a7e42122c32d45d9664fa5c0b15acfe3b192869686f57e3623ac32d4a92ee7e25e6705125938ad998ad10b1d9fb4e1a49404d50d04f214ea1908a70715a94ea158853a8453b4dd31d1924b93369c44908de34e6615a2cd3a4891ed39283ac65255acbc32d425c8bd196a12e4fa1a72127f375390d0bb9fc651b5a84f9bc5391ed399c15caeb)))
(br 143
(br 124
(k 9 14 0xf289abc89a12bb26621ac31124855b0996a5c48e6613665a3713a084fa5c3c922af10b57cdc8d966c161a842840f26384ab6424254615e81ab4bb4a457976bd89ad4849464bc93a12a313d51c4ebe1094d8a161c851331884c0c15b0981b2caa8a1a0ae61fca39b83d50930eb27f28ebf1b08d4d952bb43b249291b40c928faa38982764b1b7a8a327c912741cd3a4b87d51d7c2455b2913e1cd2e4e98c40d5a42d3a878487f256859969761afc8989c912f581844cdd3113da0c4e6617e9113a48912a30894884e95b41899417ac0c4f54a7aa26bb14a4e87148abe4a15b135a848976891230d0da5291a4ad3af510a81a565d992c517e21c9b90833c0cbb89ab612ab065cf4e54b83ea7c50a455e4fc48c6cfe0c64fa66971424f899a36711f522af0918d9fc4488948aeeb221651cfd3340c51b2428e7e99854d56364f52581a443168222522bb898892749106da08770e29f468714eb161230ca30e250abcbb1772118a2453a5dc248498692c6c9f92b1bd3a2829d8489d92c0deb05)
(k 9 14 0xc35dc8d0921a2a65733186848bb58d5e69857b0d53151761a630cb94bcad3b16abb4f97a24aaf2e425e565db0d533f2564ee12999094ce462bca90b14daec5063a5c83eae58620c9b2e612979f8b0ae4a18ab9482915267053e8b524b0b938d34162603ad24cb509734105c9f4b54cd465fc64869334d83ed0573058e85fab50d16232d7f1d1625341b69b1974c2c1c53a454b325c5993e5053f4b9f5722c49d244b926c2449bafc5442c9b32c71112914e8e525c4d9b5634d74c16130311b4f9662630b4755f6990d172e5918b3172e5829132e49890339460af6331d17a72c8c2458a27ce5509730505ecc51240cbd628a52a452b954240c82aa498af44fa7298b95726120a465238691d416064452f48d05729f6662e44452ebf17305105316922569734c4292f055cacc9891912e51b4c91afc48d22257571363ecfd2f055cb94968b191c36122e44bd524be1aa1089a855e4b9772324697c64394b34e8b3508e54bafc5d8a14b8b91235792ea15491b5984bae5cb0561bf42fe12858978290520ac354834e5e58bf4a0a37050b92cd2e7485ca5cb382c2656276549670590841a262c4b394c2420a97182bb9f92f143058db0e1a2046d3053713634d7713105369020be4dcfc36b05069ba266f2825f941698892cc3eb059250d410913e8db4d1524ecfe0b2514a2fcda59836cdca2aaaa6c66160da8986d4dcfd4d82c2606f5))
(br 147
(br 129
(k 8 13 0x8f4dcc925e32d1ed31223e53a51a265c996bf25e478b332d7eb12320e6a13f4f58e9299b92915a4f542f98991b4bc8dc76026f1f28ea5e44c3e8e5474df19478973057f3323a48912394fe44d1e3e50b378ad1224bcb14e9f43153a6f6487497c771629314a2250b49cbc25e74a253a4bce921aad489bc1746d5494a44d5a3e4ad1f25055a52964fa3e52f42cde8f698599f2ad15a3056293112a308f7a8f5394f93ea7444885a8cab6088f1f5f2915fc94948c57c9411f259b24fe226ab0fac99f919226295d2d3478f947451889305271b12ecb112609f2ab14d4483e96d2e608204e71d59cec5366e15ab31b6ab0b5fc24949257c87723a7cafc74a3c949018e9f27d8491928458942e91255553a9e8818ec054a0de474a13b8ad2fcfd2f0e51631d8ca3dd6b5)
(k 9 14 0x4a54e8585f8a51d28f69c944b4ab34cbf326170959869a475b147131928c929475a60fec92ec18caba4a6294a4646a7089a46470986bd495a464b956226c34ad422931d097588c35fcad660bb48e266f172a75e8a14251925646d0b2f522bf12e1dd5548977238684be82a10b1244c15393a50afc50a1b0b72bf42be46186a16492f1a65792f0b12f235a8c9216d30cb5395630d43233b85096b2f07b24e7e284eebf27e9b8a12ae470b728c934d3d4bc2761261afc5f9a6324bf618d33244eafe130b598a748c304af89aac28cfa474ded308dcbd1d37842946b953afc57ad57b011410632cebec934d0e5254f29286a9c80a1ab597898a1a14349406824fcfd4a50d53886d7e4a9121a405421fc874eb0c4954d4e9319490f095f8afa5e314a191cf4478c934e5f250559a6a7988d392c4437a4614e9169c35d616b0d4042fd2f47c9498848afe9280c8c9882857ec31ea56c26922ad2f292bf92cb46295e325015190913ac30c9989b425d5a64b157f378586b21253aec28cde57cfe42d5e2bceb91a848095a5d9012b4c62b65215f015ead43f95e212bb91862942af28c4fd5aeb15a448f54788d2258abba0aac1ecab18c8d957013f90151afc4353d518c646cafbacafaed0e0de47bad56c91ea274a33e9412d45e9bc1935f3bc949fa5f5d98a1a27b310c67d0abafc354e146915f84e98cab0f64ad569121655c043190d55b24434f5549254f4f555aed1e1ed2921cab0c9afa5e6350b4e26f9))
(br 151
(br 129
(k 8 13 0x9dae42beb982a6eeb13665bd4519925f85298da6588af8db0532537131ea3e50109150c143f9365d9475f142fd14a56b4e266f0eb2e67a898445d68ecf50d1365dc4cfa4f4eb1764dc4cde10d405367d2266f648cb5fccc7c8b92f490a75d62f4b10893e536146c575a447aa3a23b5175a74de224b330459ac418273489732b42c4eb2d7e1131d2b44d9123150d4895a3acc54e9bc3ad3e1f2911f27910e4dd5f27b053626e82bad3a7d64844ba4b31521654a2ed5a8f11244d22439bc5991d44cde4fc89be4b2589f5a7250c646d26519153045698250a02f94753628458a2ae90c68ea77015283a62705283150a4a860b1d20a1be829bc95d6b5)
(k 9 15 0x3d450bf44fc82ccd5e3d4fd519053f5762a4f5176fd69c3426d762bc5dcfc5197733808a334c379a6bb7eaf49f946324b54fd76414631775f998cb0a94790d5388744aeda6f91ca4067e16af90e60df05b1cac3e5015acfd5e1f3211f3150f559c94294af7cad5a70b23247453986e598931284e52cc9894234c1ce3aa159a9c82942142b35fb0e920b94f9ca7d1053e8bf34d721cca950a9c398de5fb0e561f4a7131508a15fb0e1a30c529cc5a99282aec82abc5351d91c843e986648c32bd6a30c82ad4ee2fd0532457ad45ab0d3f0d06b21d422da7d09f378a742afc99a8572414b522abf61b948a8b94485da2a7d29d1a1466f0895ca9d7e2bc609129b5aaf437843a84c95386494a7f14939a7586b380921434404b18289ea048964a7e1a6b32a454967059584f8a9369670590827d935713f6f0a14fa148299269aa464a0a4f4a369ce61aa71055485face924165616705908c107727d4e57a842bd4264aa61ac37a949142c516a1054f8c67d50c0450a02628bd17a3ec14fdaa8bb4e61b130e61a664a24ad5d9413e8bf3243194a43b4d4e0c6a50e65d9469b5acc49c85f993011924e5a70d1525093a86c154ef57cc6c19269ace16226bd0afd0626a110ec9050c4e6644cfa23c27d7a8922685a2a7d92b4c98a4a4962a4a4bd89ad5f24ac7ca5672cdc2c97b1313732cfa44872cdd422cc95af45b522e55c8a10c548af6266f11e4d8f9394c627a5ea6e7e121378fb194fccc275f24fc5c9123e89137d7437aed7a9089093f484b2d354c945c942284b990890a849d5989593aa124213caf95a3552274e92e5cac311e17a8ec951227f253e8a92f4e5748a93e48e8fae550ad60aeb))
(k 7 10 0xa334cf91863e4bd5187aa12f969c2c728f5123097c8b3172bd2124452398b945e93e59c04f5428488b380af461b946194d314ad84be62b1b27642c8acecfa08da45f26f2d432df27d899210fa74c95ea23665956911f425d968729a24652404ad43c2c3e9821f56657443922ad125ae9f62a55463a6cee1303))))))))
(br 139
(br 79
(br 117
(br 105
(k 8 13 0x9528402fcf4fa7dc15094aac4589123e542163311df3d494fa4953d51457e7a7d07d9ebe5094aacc3987d2f9065153d49451c55f61471f1073184ab458858c3458cc4e24653f3dc86ac4fa22c732327d295d220a7125e20546829f4e9598f70f798c3509568589d297bec86bdcf950ad48690d494fa166f93dc3ea1b054483ea1af722a22c7320e22fb568b1494918df492424f522f92a2588a348c352abd26687a7223a25f3d3eba50d8287121a989f4958485188ac7d0d3cc255acb)
(br 140
(k 9 15 0x1ea508a1142730f542aad4eb112a2c707508ef13f3792f0729303b584e9124ac0cb19a94a1e622b30fb4a8cd508b52546d2a4851eacd47882a044492aa30b155cce0e67e84a149689584a5c2850a494ef3e9124ab3566c90f58f89519a8d3385d33546222909628b2a428516cd5382e8faa30fa1e67a96a5cb5a6a1e622cd59ae4668f5206713c81b51671255922145299a8b508f521c5493a428f236a950623440d094bc7c82a8572cb266ad8b52469dab8e94d482a1a8ed2482a3b450fb43ea620f3fadaaf3d42883a545089acb572791579ea6627b579ae0474a952e23c5acbc1f593059c848d33c08a19fc14879394fdf72f20acb222529930754923324508a164a23050978895f25d930766b0c2c8fa0aa3eac4e20deb12041cd6264d6d2508d9e873589c51e3243ed46a53351214af51923795246a3c7111a66a25961623b8d68119a890f23ed053792e7d0d67a8e22054190a357221f111c44f4cd88885588a6a7a7d38b241b4cd436aeab0c697109388fb1f62229a7d408c28d4a81f51b2125440a2237c1437888c14f546b354ebb)
(br 119
(k 6 10 0x1153e45c91eab1164b9723349a972975996a1eab923d572d23625cb92c597230b988824ab366997410cb58cc5ea0b52cd9a58cc61b0f2224944295659cc5ea13da089796acc96aadf2c9)
(k 9 16 0x12d4141c4895583cc44869be0abd09ec3d2316b7dc95d24b4a57a923848ab43c8fbee22b923697b0c828950f596ae52e5584464a891f687a547aae4f2bb066c94244fa7d8918fa557656838a5492d0566c922a9690d17a5dcf5f21ea86ac32d23f458481c573451762f4bb116b93893a64cf6222e42e4cd96ba44554a2b4b9889933d1964b54a2ed0964bd68227b713e43e4f55d9bc7499a19686a1371176f92e8cb37d1c7ca363e5972307499aa75e9762ec9e9ee715cc441c4cb5db26624447d8fb8fa12b922290a0a2e4cd96ba4849211772d8fbd421f217a8c92edf23ec7490c32e462edf71f888bd2ed2382cf4879ea48cc9848c92edf3310976197a1967d224950799e9c5770da8a348489297211acd11ab974c0d092ae5191ef55593140d0913184a82f564874c2466a130d0b186bd65a3d498a5709918a0aa2f52227acf4485ea4451f2515a538ad84865a0cabaacc91968d7acc4588ad264b10f738ad48d988b10659776784a56a30d8793127a2e5d3150f74fe630d1563a52f5c842c6c64cbd864f4b15dbd45292f1d2a5618792628d5e8950aaa2a6252ab59228ce911b2f5cc45f7351f2222b9172a323d561f2a12067cab4f56488d92165be4a2a3651596f5918106e988cf44f6233108f7b9d32526a2aca19ca630d2422c45591b35196c998bd61e262bd0daa0ae498ad49e92f92be417b354951230dd256835d048d5cc442b464a867a46cb974c54544c9928bb15ac998bd446d0e2ed4630dee58c35f60bacd2dab93a4f50cb748649965d50881445733d27220523a893d88c34748ab44972444c92cc960aa9))))
(br 97
(br 123
(k 8 14 0x4c5062fd23a28b51728d172792842e44459296a0ac52fa5c830be44891a628d0e244943353147ebfada2c8f836a0c710fe89988a63a454ae4a10eec533aac286a50b94696b310c99888d2854aa78787aa628d2842d4809ea8d2f8eea51ea79918469cc6291a33485ada2c3d6467c9e57f1b12512e52b162229497808529fca90b29ac044fe6a1127f1cd930d1479a86da1c46620da4b892cfd2d40d24215124bd44294fe25aa5399354bd0427f355388d1fd4a2241b592a754cc5eafb)
(k 9 14 0x246f9135b8a727288ca6ae9b1bec232a58384f543210a1315930518abf7c95b7aa2c3c89512af53e54a41438ae4aba548955895224710e279202295ea836585fa35191158ecd425d7e66c242855214264cf50562be448c975c84d4fd52071284f247d5d5652bd517330974a89d19e62336124c509459563348b0799aa12976584b9522848d2a59a3c92f52caca1896a7ac9257354c523abaac1e54a5493348cce50c2ae86792952ecb7a9014c4f558c29f3d479153d531a189d395513d65e737dc3c749f6285236685aa0ae91ea7ca843a5059f8c6fb5483ecf554b258a2468d32466a8427e8d3d5d2fb9a87d9233c94264e04509925f8a51e5f73517e5c94a8d0fb5c826bed42a93983a5055ca3444b244d52374ad4808a57a9f2a126a429013d51a62afd164148890f48ca57a8a5456028d20259ad4828a52cc82a9dea14e7345602c91525a863468f2254b52350a56c7acf41128d98ba66afb3fc6c87a62ad8c98d931426461564bb242d4798da132314d84c3e86246879e4b51124ab266a266ab11546d09afb250512198886a6a9584c8c9ea429a95146e62536130f4693347466c2632192a71c48912e55848e867f64a5425490c8d5612b3d64a0ac57c84a94b0f1214c43352136cd4a58793119b410a32119b0191a3421e96a435719e46ab20a4a9435c895286b9316462554a9707c9c58a82880a259a1b484a5c1e61e84a37014ab25ea4b44051a3894e1ac7aa227c9c58a11a3ca9483a5d2b3d09a99289236a58091b88cbc1f5927ac15f6bb))
(br 122
(br 93
(k 8 13 0x674d42c5f655974358da2359a43d093eb24388fa484cd3f890d5cd633c8c35a94415127c825522464a8a03053eb24358faa54b84698a5d4d43189735b257e1723e99c33a02909353165a32d4384a366316f659214b6ae8d9ae473b1564b496aac40637231513cc3c7c96652bee7a2ae4209591aac9aa32c915687a468d6683e51a37d1c2a4c548b244660248c8e0a0fa99254b49f236a340ef434698a915f92c12a25632b3294f214a950fb91ae51a3e466a9c7d9f2424672031b91a548c8feb36481e6ae9516221f4325a3cd5d2b191f27111b55e464b5f28d5f9cc225563157e224f9469410f30f3ecbf9a8449f659ae4989f682889a0b14ba0a75492d57cfb46be499a1e4c5358da5a892323f98ab3135848952247d998892547196a5d922128db248ca5a9712d4c43cd0c7e8dc3c4953187a5a8dbed4a87)
(k 9 14 0x2841f70f1517dbdc669531b39884a6a2a662f70a2cd0fa3893f9194ab145b248291a295423dc39c6df6b921e4b8a791882947330e94b9530f243031127c887cc438a5cba87628f72a5030fb3a4ba970798793b7bc8d724245486d25d9a0e262a5d0f3310a548774f52e2a4971427f66c3c548569427f2a59a23e9711f3143bdc7b8914b9f30364aac5c93b3ed46334730c5428fe55d2eab0fe4b8e6fb87862935324b93faac6289d8cbee064144159a790e64b4fea10e6518fec98dacc245f226a469b45f156437b8287237bcec1354ecc61e11f317bbec1e6467c83ca6aafc8cf94687977c6ce63dc64d5c66cfc878c97b91e1ee5f09ac0dee4b9f9b47799a4fe9e26a77bdce628b3f43ca2ab6f72fc8c3167e50cc581be516244852329a9933f0c59d93f7da36b30c581be5462d65d1ee3cb24a18c628a8cd5e4646453b5a2c98a5a2d651cb5023de462870f40c18ce6f79abed2ebf2627c95b11914ac530cee5a32519848870ab325127c83c8dec952a8c19b1910264a1c6297c9a2ac4390d2fab4b93c84ad9d3d52a5e66404670de3cc14bf27a4289197ca554b26361565c86d225524b1922a5565f1520c5ae9844c51958a1446aa4be8b14a19a74a436b2327929421a6a378f2ab2fa5e1e32450cbe484c91d243c66d64d4f297037d3ea22a4c5648b18ca944151a5490562be606cb))
(br 102
(k 8 14 0x46c6c5f95632c8aaae6e878bf22cab32e33030b525c91a1e7921f095d8a12cc84c3c919933f5582064684aec2ad9303a89034cd0f21f1b12355cfc5da2b09246484aa424da4cc46cbb919567aa28a11431b4ce0b510d655898d150353c99a36874584c62222592875d91b08f3e9094aaece75f4693f0799eaa3331769f9491565da56662ecab81d141d47d9f8a31cc979989f966bf2ae073b2a2a49230bf2ac974a8c93ecee9b098cc04648b5284404be8d4587491250a2c96cec2e49aba531848e94c6221cca2a628b80a357e1115ca4a86a0221b5723e626d12a14d729755bdc23731969231432d21e64ce425cb199a1f190b3508b35a88b3dcb5c6d7e22d1b64cc61a146246bf1966f45ccc19d970f0d645bdc5a97e1ce1e56e461cc55d1639afcb364c6e02ef)
(br 92
(k 9 15 0x659413ca3a4ad4384c3c9e9118a9671b12e51923458b38da773f123414b38dc1c4d6825063a84a0a2053511d40c14b494a47e0f3d8c8529352362acb1668aaac9289ac566e82cec82846cde6b0974c0c65a36ef1164ed464ed1b3f88d9fc2fdde3be9e2950e8b232a3308ef0b38d9fc5f8bf1e61e2fe7e17f1b43d0e8b156829dea38a82ae8b5fccc849170f1422d4bf7791b1b3982951a3191618c65a351d26b3b3c92184ccc235960ba46b2cab98935536130f0b326b433a5573f4b9372761413c94335559fc90a6e8d13f41c9dace7b1981843d0436a46144798792f4f5215a91d829fc8e91d368974246f3ec645fa0a4bc950e636afd05a690f4144d6f32390898c4484cd50e8d5dc042fd058a93153c838bf8aa2282d8e5a40428e4ae923224640a76c596c14a18b0c8e0a2628b2624d676a374c567e40496c442ec732e839cd57e5888d2a5d331879152a28085691ae98acd4525615764a22a9fba66b3b1354465e82d16064b488a83152222360282d141768d80a2a8885fc566b318dbec548e641484c3c88a12a2c8d1614a1fe0288cc488d15f61119890584a2c84a0a88a5c819094c4e620a8886b84d0c459f6534ba3422e02399114bbbd7e4ec88a3a84888d5e626d23e98931888a92985d44546892d68891143a5d56f7)
(k 9 16 0x69af469aec4c465a5da60e73125d1577afc3dd035fb1434cc57b843d1b988b19cc35dec904388c9cd630f27a8ac6ca325e2d5464456274b4c1cb2f44aedf61cc8dacca3146cb12e5a935648449aca31f687a1d1abb808284b5b6c6c0e637db47d8db4c314ad649f61f5a62b65aa3133649a6315773d7c834d5a7ca02c9315ee3a48cc0c6998af703fc6d031038ca8cf7648afb25195dc063a1ccf71153e4fb51a06b3146c51d218b117b91918b111d231547157d93d2d4979ee9e946c57cb4c7ca02519a6cb0c527b2313d4ab4df22549ec8e02bb9da942fd165d846afc4bb2c5f96641546c52364ad2326e98dad160f3411d3374c596d3202bba786488969ab446d2b69ad4b30c5459a628cd38a88dcde06bf12180aec96262c90975f9768d10310335a5d9225ca35f977431765057e648bb82b14818a6c0577190b52cc762fc8aad4b3258ad2c5965db4e76254b107d46881a2da6bf202bb176c548880aec7c91980a8cb11316998af718a65ba54a20669a36b32064bab48692a56aac5590d405928c9a6cb0ad8a9f232d2e32da6bf096c460a22b412fc9ba82c921ad3415f210d7ca62ab7bb14254a0a0ac5435f211ac92953580aed0e4049da3695ba44354e3dc2549780b4d5a2b50d34c919a687c0566c92027495a4a93121f013a43dcf9568b574d0ce209726c04e92543c8c2ad4693b0ada28f92cd2b2b1d2868469c47d2b6631b6981ad2f0140e32bf17e4a86491a69a5428966bf80aece709))))))
(br 95
(br 97
(k 8 14 0x11520c4063623c7d8fb87acd3a23cf9097bee4e1f2809c636b3508fb09d7dc9c3e52938c6d4e7304eaad92192ab8084eb944ea462766b0105153966c97d85994d80c2c80a22989114293f53ca8a02989b48894f80a628913ab39abee1e32493c049910159a74468f9409f612ac92d94313246c54b8886be501b4c9d3525a9e367f0a1050b26362161eb37a84c4b34e942733349ac5602142c94551b7ca2c4587d49d3a224f950858c28da496429fc409cc39425c6cfe1034339bec488c9204e6cb5386d3e4458e53fd5c449f2cb55bdc7c846a129ac0472993431ea21f3580a3d1626a98c3c489929390187a3e16244e508144535878b52e5cb430c643ce68f7d8a12050b13520602938a13d61e4d464d0dee711015aa359697)
(br 67
(k 9 18 0x11923255196630917cc9c212608891eac53cd0c8f55c3c3e5929a91a335de1ea4559aa12b44aa0256ace0613166a24b306d6686d7abee1e2cc28636c11425691a405093ec509f6f915b11324e29115a1d309449822631b3edf29d939cc1f311569ca80992404e54d42cca6c97d828566fb0f5218b6ab87833542b381864902a11117c8f981a2aad1093e50d43d011724c53a82b944eb254e18295205421b55a731ea50ace367f1ea809824062a3d50910b80931728abbd5928515a29cad84c5480885ab62a1c480992a159b36363a4b94949a9093d566445f2ad11a85a3255ccb9ac0484b9416701848b3668f90feb37ab26060db31085cc53580c2439860a04c9428c181bd61e8b1f2888659430124e81be6262c48d996a78484588b7da9c11b2ec0582a15cb4c40d53459f68583d464be501939a73b2d68b07a9733587872cd4489ca80a064efb42ca60814d602205ca64a847a90177a4e3d50981ab59697097568415114492e2051b8aae425a8dcc61a25e222042b4899ad0c539331b8ab35f63ed0d19a7d8cd86c54458c94d4da44cc498a1ac111aab06d37a2243c3c8db419aab466ace02236a7264ad1969721a23d561f50d53b042372721ac54c87f4aacdea25422264c9d1eab0369c5223ed0d4a92146d2746a9c368b33790940a641ea98d463628248a3d1b9392d46c8dc2423cb64b56925c9e8e49d0988ab5f2bb)
(br 85
(k 8 14 0x1921fd6622c8f60c0c4291e5189929cff27131369237c836a6582bb21e1327f93853d16b3132c18197c3e57681874c251617681a2cbd115849768787abe48981d0cfe1465da0c5e9fc50d761d286871a192e1289a2d1a2128aa2c849eb0f0f564c0e1622a7ac3dde0da889928f0f72ed1e255466f14323dca50c8f5e9fe4e911226081be4e911de46a15ee244e511a21935b1a4e81d0cfe234e50ee955d93111546ba4a788e9aa2221e85919ee531122071d1b69e43e47434589113572849cde915e89ad3d17150ef48b0425a98b94ba1f7019aa228951ae4518fe4cd161fc809eea185faba2e462c629f352e33f05f9ad8df680a2e2a132479fc23e02bb077a19963d437c051f0322a55d01998b591f019f94323e068b282236021514d6ae8b98bdcda23c4e880ab51e7f2021754f81a2d66cd)
(br 55
(k 9 13 0x21aef2365da2b0140c6990a32d1b81bdc3e5a67ba065d880ccc809f2d32ecf71f30348c4c69946147157c9ee2cc47ab456a8e065d83a5a6b11f2ad1a65da9c435f234cc560a8d2234c7c8a329dd24f1318d9fc65bdce7090bb1ee5da2a8b56915508699df1b2ed4e3047d8ef42d031551ae42151622e6617c0efadabf813f9ce361465f08b29ca32fa149a91a779cdee1464dc65d055af90e650946c11163face0628c3e51aa727e995dbd47aa02455f619256bd48abec4654701458cb1ea48cef14246cfe028b99846882d3e16405de8b20ab191a405dea38d90123c202fb569014654251cfc26a8b56885a2d423a50151c545ae323f93f4dd4f85ace0629c1b5ea995d82b66a36a3c4e8c9509353bd5a8b7bb344c8858c9405f65dcbc4e92a4cc6d66064d6ce6fb0f51232939c6c868b4ac71b7d9ea2648d8c997a45f2bb538fb3dc7d9cc5986d24a80acd5abb478adac63a4f93d6be2636325c6c59a023d456a1a917caec6096628e91166bb1224cc046092266b2466fb2023e65a2b4c94044a902917dc2d4727)
(k 9 15 0x15a8307a99a953facc2cd9220cb340a5c3351a202cd2457a10b3f2442033f4ab3592074cfe3ab923a8a89796a449fb3502a30d349df2324e57b88b81859976990f74293b81a4e9d047917037cab4699434551665976a72023a5014e897568951669d196434e9a1a9d02192f708f25dca56ba562738490349c4592e0be39a2e6ab11325094e4592e811429384ba2cbe28445a465992eb139c3c4588b468995988b50c043f87340d1648c235165f07dac4ba734bab4284b342881cecfb3f8a129ce62b4a129d164ec2c5165f1cd2ec9064a9d1a2cc93a5d621fc48d2eaba7f3b12f274caedea2c472a3aa115a1cc809ea899158ea2c7daed021018aa2c7aaed1aa70fb26b011167dc455a3d5275d8819f6ad26a919f6e51ea7daed624044b5277db947daed02975c89d11e4b916ad13a1928b5088092164a2c7aaed4e8d1ee8787a9f68b568fb5d844d0956a2cbb918bb1034255a50a2d92991124e845a254223c7f13a732ed66425011d422d42c9202bb4ba059a63)))))
(br 83
(br 55
(br 105
(k 8 14 0x2943e8911f582598ef2cd72675ac2e5ef2f086b05223a498be54a4350114ae98489eba42ce9f051464690f015cc6c43486b252225c852457233aac3dc7ba463a21c3ea6274d3e1210948d74851f2a7ce626cb0b982a2629f1b438b31224394b311230d7caec7c8808a386b04bb0e98da964e2148920a7d22a811d25886393905a2b9572fb1223a448c352a11b310a346c34235cae95a8f91ee5892a245470d60828e0a7d94920b3d74a049e8fae55c91d0ce8dc3c82cad66eb)
(k 9 15 0xe53d57266bec4747dae67243d053ecc948ce71b10f43a3691891cc5f27a92f3d4cd7daec3ec7321a7cce5821f6e55c8748e99fc157a48c66bec48c1576eb0bd758bd5191333472bac7c9ee7aab59628d0533482a1e7da1c43e624161aeb1ea8088dbe662426264f472cc5d75f5da3474866c3484d0475a12334eb86c3d237b90f3dc1fd4a5caac4261ecb10f43aee024dc32e022cd7723172609965d92b46d670f0cb878ab7b8cd5d8afc3466ace36c97a897aec8092f729d2b913f8a89fd8e1acd0b3988bba8859b34bb8d866b25eef5172669762ecb93f87aaecb946badf7350eb176a57c82cd4b1b2265199abb8084899c7ba3d5643412a8f558b357d762cc31d7e37010f78d9254f5765591b20292a7abb2aebef917623d562acbb1023dccd31c6ebef5648404ceab2ec5d90d4f6031b91823d5623d2f5dc04758b319c8f55976f58788f04059a6496d1e1927f8d821572e922a58e02cd33acc3a486d7e362f44e52ac13dce9478c6aba40693731935b979cc46ce52bead9765e17a8f4bcadac6afc6d9abb0c1868914042656620582bb1eac919a8df7271462ad01074a3c8099272cbce618301182c951bee4e3345889711ecd55996f5172304737a89719cb19cd9afb8784388966a3c4fe5e44ccd479467d2c693acc21acd93bec29566f55d89fc152b0cd59851b05031d0fb1730540aec6698233874d36122b7411825dd4466d35eb0f1d282a7a4fd6320e829f75fa289eae482aeea2304b920abba9b95d71924e879ee29e3999b0f08d66ad419b5f39b26364348f0b9908245632721d1f0f09ca4e4bd051ef7558f92ac305f286c8c3961b190b929a9eb05ea46c8f86c3dd6ef))
(br 97
(k 9 14 0x64bdc6487ba05f6558fb1caeb1057daed1a3ecbb232548fb46bad06434e92ec3950a9abed2e3dc5491aeb03a66ae57da5cbf3f1428287ac6c1cd96f72ed922b63255b39c6c339013244694a9a90ae52d8e514ac939bdc9fa3693aedf72f0a13252f3a5f650480c6499c148ca0acb3ed2e3d43d4f9afb245e92a7ac650522a4bc953364efb5d83a64e3951afb414295ca2352a2149740c65d68f21a4f51e8c882a3d1a075cf50e4a91166bec23cce23ca5399770111a4c4eb54bdcb24353d1d63e94298a1af71312061a4f54d8c88ccf622fb1315484bd034d8cbd50a46c176632f2542861a88b34262529cd3a2552e30577012360e2a0a033d4a8739794110b316691b90bd450867558976584fd5331435d6263437dbde6a4146690eb32027a9ee8111e11b4d11f3580935176658e675d36324d5192361a9584c3c40417662f58793720b0f24243dee828469f50d4a92ca1aa2b1ab6404f728705af96d9223646dea8d09560a36848a97ac3c2567a4bc87334a2a1295808cd7ab2450d921f50d50e47055d82224fd5f8dcc50d46c3c2ee4705758f9414f53a480913334f798905599d2671d282a3c3361e7c8bb82d0d5620a74cfc82bac2a68282992f7282404e9468979ef0d64c9c26246e8ac9af864d168623446a044491a4a93ac993964415763e54a408a1ce48daed0f88a14274cda0886c3ce54051a1eaf71ea95222cd648651ea86a350a5ccd5f67f)
(br 85
(k 9 16 0x434e92323bbad431ee334b911aeb82891295f2531ee7c882bdcf9508eb7488ca6aeb7d99c7c852be501698892268299a2e430bac80b34e28b172668e5759de7e5f1ea14a85749ee668304bb2e4f538a2c83a787da0ab90eecd11a3b916f52f88522466a0227464a5c672edea779383893d88a6277116418592850d26b6b3b94c4650a1ee3eed691cd4e223298a7a85698b91d298af51a67758a508b388bd469a76b09a5287d9c5774343c3c4ba1e7d9ee7a99a22610f417b9b485938334ce16280acc952f4d2850f5898eb8287598501669b6320dab52f44399abb468f749ceb09fb36027a8cd848bb75c6445880b367e7b9d7050eba8a6206780b35093d68e12acd2f6223d4eb1ee84b366b0f09522c6d7a87b9b43dcf993a552225cb32668b0daf766b24e28f113192f5172f7a08f587a0a3d44fe027a9f3131d669c144888549d72f711111b355c8eb5eba41b5ee7590113ab393848dd250bdcfb3d66acd3392121a49d0f14a275933f80b347d8fb4261ee9109878c9202cd2e67f05a1893be5013d4295ca3697a3d53549d92f73a43d593051225094a9a9665eb351e7f0a5878a510d8cbac80a1ad313d43a430f172988609930f86bdca621aeb27a3ad630f06497a7f24a809ea6da0bdd1eef)
(br 67
(k 9 14 0x2027f093c04f54257611665c0542272eb1ea84aed071917244c75b9480ae51a41875c44835dc141f57222ab9468a6ae459b34295728d8d846af486906c17584c48b42452c6d1b01236f55dc3c46cf75c92746d76177273dd1e2e498aec5c9fc2955a296027291b395772717a29572f79788dacc235d6bd0f54595f3d636bb12f458a6a6b313d636b987bec3dc435222854af91df0107f80a2c7ca031b09ebe42be6554d230d7793d4361eeb60901102f73bc4f60282c6c72874b95053dc3e91b01b5a2c46e02728e59785365f3187bed724c50d3ec86a225293141c84c6e024c5f67f1317dc3d76d305b93859bd4f95187796dee3e43ea1aef2cc9796da61fcef57c424f53fcdc77863af96c52a6259c3c3e54a84b4e3619a849eb1b262f726642477b36363e42b4a3317bd7c4248499b013d63737226d320284873574a97ac3d162668b28c93abef734d961ea3fc6c4c5ea52bdc1cca3478294f99d9cc599f2a334e5f2722a3987334e4e236b36691b22deb0f7d8f54249283fa26622128f1fe02425eb5f2623fa02d32364be4efb19a33509808c126b1b7ac3d76c9)
(k 9 15 0x899eac12eccd0ff0917621ec12edea66cd427e8d982953ddea17639a544abde122ed9ac90f564864c4ccd5a84aa0b0912a82bd43f9ea203277db35763ed2b2ec404be4fe268b0cd9190169bbd728d0d32ec869eec99387cb4c21a7d69b062611e8a8e6b51eec120abb8483fc6c4b9f61cd133dd92c17a869ba4f73ec475165f16a82a6e3dd277d9073dcfb69cbc9b88dc04bb9185d2360a415133dc9dba5a63d474c9df67f2364592e48dee3dda6ef5ca0416e028ca6e49cf587872976f96993f28a7ac6c9aaba7ac3ca48bb34ec2aec9df613b49e7ac90fb7a9013ee9a1a73b1a67dc9e7ac10c925d0f809ea7daed2a0ef649019fa2c28492ad5f2d389807f2dad445976c9af8731767f919094ba1f011019fa36fb6683ecd34592eb91ca1172f11b5c9fe02b5748a124af9424e924e66c043d55f6491b91a1e4c52b69880c9df6c11019192b699113d501395f6b97ba942e60a48d0511d4599695b4c98a1ac914398c3dee25c93c3c17d163dc65c9d1e2829e9cc65c9e1ec97a83259a8b08f7ba363361e73192878a4aa2738dbd42732f4fdef3b0913992e1ca0e59eb05927347c9df60f79d96d1b1a666a2ddeb1)))))
(br 119
(br 85
(k 9 13 0xb925af5246648c929513478f54345cc04b10c9489f280cf45c8ad7ac852e1f27930480a3b191ea62a3b2d51c9c2730d4f51d4893d529631fc80a2a8e88729a2d7212f4126222c97a0ac43f89e4b88f2868798847a5e033d17259982314c1286a7a829729997217ac3c294b94b862ced0e2e4a544d4614a5ca5c938f99da1d96d30bd32512325f21474134d821419cbe47ca1ac921ac114625d9647c9c435931d4893143d235044492ecb047cc4da2151227665a1c914bb244b94647b05ea2631d21e91bd4a6a1ea094d98a47012469e95b4c65b115c862d045c91162cb43d61e43d8a12b58e630f2232d64a3c9d8794b92d51895be5a6cb52bdc8f8f93d5664b4c186887c36d64a5215ad2d5058a21ac112abd2e4869f23e52d4e5415adee90b14ee2b47c9eab32e4568f964b152e1e4509115057a20ca0ab58a8712a419bc5e886cb47ad058a5c9fc2861a88a8e4dd4741a3a435ca775191d43c43deb4110d9c90d7293d87b042c53d25b137a93d4b5f227b113e4f57bb251eeb)
(k 9 12 0x46c315f254e1aeb03ec05722e636434bd09cd1df286b15d6871222b47cb154a41c45c0572314b975a5c7585cc54f91f286bac7597319098c0572d3438435d63ad921bc7a916a50c6eb87ac493a1e3e5017b90d4059a27296992f915337c35d6b5478cd1461eee51ef0152866c3ca7bdc5199a435eeeb5a87bc74cd10f4b5eef5569bc34e0213b80b4dca0f54366a888a13154b2d25a939ea3e51175b255a874bb2c758c94b8d31a63ad929519a75a843263634cc943dd6a5066b25d68f083c7488aa70f2b47ab25d6973182e496a62f5336170f49c284955c8c952c6c434509a6f99c8c5292a13d50d8e86746c8f8789ec3c4b5394aa422567af964bacde1f28695a336031b27256bac75a5c19b418d8294a948454cf682f975b243d616334f58d8670f28f46dd70f27624a525254c53d9c8929f52d14b3d64be50d75b4d0eb3))
(br 123
(br 85
(k 9 14 0xd315a3e6723e592c51a6cb0e22e436b2da61f26728ccb62d3c468518f942b24759827c94b3962896a8339141758f933946c954c7c306fe3069e53ccf0f18234d925688fb0c34d0f868712a4d38fb252a324568a92559287629313ec6f1521dd8b0f5c8cd0e221e7143b148f99a62a54989f62a4888eec587a3e314deb9338759015ca54c55186998b4f0f225aad528cd18a874ecc34a88954c7c629870f65a5c1ca64a2586668e507726b24ad19287b154a2348795a72a9572324cd122bd080c8d11468bd2a522b92622f5d6505f260b1475872c8d7239582106eb33592a133860bd4569923b8c132506eb1016495a1dca962a942f4de22e22394a952ae5467f17a4f47ccc4f5405923d4eb334a54682552ec930460a1c254f564bac3d5011fd9260a94a08412c42550f649c52e3a54a324ad2c4712229575b366a27a954945286d66c04f516a44ccb1c4488e2956497b2d0c94886d668c97a84bb3464a9602fb93858b3466af48293d7c893a444ed113893136b361a294eb4c5eac954931304a091d8286f4d61e4c592eb0ee4290f6092d1d74143c415d6c954a1c5486d64a3a4245699298c465a254a987a958a8f)
(k 8 13 0x3ec5cbac2a4be458a57d8c12f454b15d68715a2958a60891404671f6871463eed66f5ca5c4698a4c50d2e5a60a175c3c529ea75b242a5921eac91530f5287ab250f2a5d6b1050c75011bd0f6688332454a6b0f26a6f758729d22c3278098c50cb43acc70f52ad51e4b469ae44b55a4698b1f2d272886bad6a21aeb202b912aad46901096a5698d3e1286ab5a64150f0872127ca9516ad629bd2ecb0cd5a8c9192614e464a02cd52891a0c7aa630f0e241865434f54ab2552050bae1e11144cc450906eb7d8f923e5090562bad92a94387aa62a92c2b927f5b50c4c61e8fbac4451f4d5522e49aaa4ce2a4731cb3f26b0fa1bec3154a548298a52dd4d438f9310f24254b4387b2d2ec3))
(br 75
(k 9 15 0x7db34b921c5cc0c3150e318fe478c537831a049b98a6f8e896c455a4851523e37cb462c2592eb056a026f5c890837c55d2b98584b5225685894f37cb5cab97d8b315331ae431c7c3256614ae55c9bdd6d3101085cb63ead438eb20675ad469ab4decb0b15c91f5284ce5a2c4a58cc7dd64852d1f669a0a8509564a5b090892b482a5a952e4fe2951a4b5053ed8a296331f43aec42cb1bee7e2344aa9576266854241032db18c999c7dd6c31d6858f53acb9628cd2e45c99a759c45cb14ce334711d6c5478398bef53ec56d9a07995bd50964bacc63d4808abcd5eb0b0675c99afb09cb14ce212c5abbad0e0e2f5091294f266c04244a5809ea9513d3ca12eb1d6b58714051e6f2a622d09a1a1d761dc4ad3d271ea242f59a8b95897c75871254b90d252972771165f7ad5c56886bac86b252a3ac8712a4e952cd5994756c74921504f2f5262256121e4717aa1c4aa958a4c480acc1e59afb1ea5051182b146295221509a1ba572530eb21c4061648cb538952cd598b31d28d26aa95c82ebd4848a97aa1c9a8de888a91dc9ea54bab96299c8092a3a54a1bc0df3d4ac9c6497dea4d4589d3194c412271256a73d758549344fd52711417aa129516a8692b0166a3d56254cd102424e552ba45c82e516b52b4e21d2b93342555af50e95abad1a15af53ad8a6f17253d097490533477808939dc951219aaa5eaab6590d2473d27a8518a4863298a1b0909ac349ec452a4344ac459afb1094ad414aa0a284a96693d33521105a8a6290a145992a5cc2686424a8cd498b35050a1ae5565d9972124298a573dabbd4559762ccceab8816591e3ecbb172599e4a7ac6a192b42cbbab91e9515d58e86172cb42cbbabc866a534aea9b210bb2969acd84c05870f)
(k 5 8 0x40c5a9f63ed5a2a454c948ad249564bac08352c745992ac975b0c61875aa4c3418eb30df6bb)))))))
(br 119
(br 85
(br 83
(k 8 12 0x11945490a2ad33dc7c9417b9d651c4288d1ca86a162357091609928f69c4c7ea02868b944d1617321698529367b7b84c5ef114545767f0d75c8c4063a88821e22899fc8ea22f70c188bae823ae3255c4886d6096a8f69848c3475d0c52972759ee472724e182324c148c3626042dad830d758a3c9c1634310b4798a4eb93ae221397b9bca188f89d7c488b12fc3d91f134592123da675d1e3a49c4861aeb24e75d0c93a723054a44d722e4c1759ee470f)
(br 90
(k 7 11 0x9793b2d5e75c342e64225ca5172af939ef011722b489115a1ae4b1486063dc7590325d36b14861a4844bc0c1e5720e28f57c9c5c90349d4af780c742b89b44c52abceb3b8eb2c4404e52b573214bc2c8fa4e909ee1930d2b626f9)
(br 146
(k 8 13 0x122304a53d5170f34ceb1163051eaf14a40dea28dd65783fb4d033ac5f98a2f4c532d2aaf2bcdc28d0f528d309e116b154c3dea1f260ce44c92328af94a94a611ea89aa55e222950f24a93a24288a5552c921ac521e89b05d6226a5182f52269098a60bae067712d456166991144ca3a6f0b758aed1d111d70b8794314665cde06871f20a521d8a57be480c76b23acf98990d147010c311a389e9628f1fcaf1d629829c450d7ca1e772723a53d3f8981e61e3acf5a0c4e8e34c62c0c4c63b0125b0d24e3ad524dc8eda48ed052d30c46761224d89b6097e629ee46f7)
(k 9 14 0x80a5c19697918fd4553f89b4c7cbac0917ace626f710e3f92223a919ca2a2e4a7bd4529225cc7462bad2f0f07b9137ca3a8f1fa405f28ea8ea612a4b8f5489ee4727226758cb7a84ba6c65a941eaf7b5a463b032522e52b88a2644d434ad378e90d09eae5d634e271110d24343878c52fe262e475b26071da3890bacbf075d1e3b2d2624c5ea50d0f0f1d67a8a38ecde1644ceb21a21b213058aaf23a1dcf789888a1b47759ec12ef54755e2229521ab175d0e463ac5cc744c51da1c3c40e3b2b44c7b8a93acf50f730a721de871d879313d4628c58ebf6261d6f50b975c4414a77a19731d81d1c0a957b15ee3b92e21e7bc4c4468eeb3d8af21eeba1c8e820b98791d8184ab1491a2ab95795c918d22554a12ac55790f48c56c2d72971113e6262630f85a1c95a06475113e626f7a7a2c43dfa15e48c3e1a44df22528acdc4c5eb0f85840662d320286abc89a4e911317ea2aa51ee878af34e4ef51137aa2a3061aeb918535eea50d32bd62519eecb10349d224555ebf17e7bb263a15f0f21e8e903908bf28e2b370fe57c9c868bf1b63af70a321e909e4be4895e52a5e9e44c1ead33de263ac69bd60643486cc61f292061173115f218790f9b91324234e630f1d7033b90343d2e31480b25371ea2461b0f7bc76d621e2b46d81bd47ba4ef90792fe4f011ea9392748e26fd05fab5011ca80c8e4f150978792714ac57e927808bf81829606f524f0114ac57bc768299))))
(br 133
(k 8 14 0x19caea9e4ca1c3366e334eb8392d2068d8cd8acdd0f43a848389799b374987599b372b90f478eb335293790f4cb24334ae47883ae4eb29a83b34deb50751d721334ae2c4a7ca4669d675264de4b4a1c3d0e972466492e25e1e1630f15a58b264a324669630f4c91b40c5192ea51464bae4819464992d4bb356acb22a9189324294a1e1e2462561e484c1ae91b6695c9b894a428ad3e1e874583ea1c1d66723d0e1cd15334f30f92939475153345092e6599b231ea80c3d322c52119b012ae4b84ca85192ae4bc843a97b016695d6aaf0339d49925aa32bc2e4f54595f0fa3850947150858d89322c9987a06f52e440d1b3791b2bb3424caeaf9b88b15eb50b6991ec818af5a866cfcaf4c95d2e4b5151f256885336031b0b3aa915237019bc0c8a901668b9989317ac3d0ebf)
(br 145
(br 79
(k 9 14 0x29acd2fc83b2c458f640480c545f4ed969709b33915658b3cec91334bd83abc3987f25c733d8b12fd1657c2034f4b88357ccc3d4f23d4b95f9628b65c3c1eaad2e4b33f8f50618094f7eae47eb34649422d4cd59a6cce22a66a84272cd80ad55e1628524258aa439901338bd57b360e254b12fc57d16202c90fa42ad4afa764ca84e6cd53c6c454fd5291b2027ea369b12e1f4fda2b2d5e1231b25c5fa4301119588a13157efd8e825d8b2112156966790a725d6643596951968d8fd338a394e738787b32d2ebf7ab4c7a99a3357a116b93d47ea02cd34cbe17e62c74cd3d4629014457e405115ca2d2b0a6dbd5f5fc6ce646c6b14211b4d7a911a288d2858a15a50c059a8b57853c451b41c839425a97e6b1a65f9ee7614eb92f480ad4d34dbdc167a0b2c5ca9dea8a88b494a7069c95ee53af6221dc65a5c2bf1b66a9e1aeb)
(k 9 13 0x549dd32d31014355a6089129486a22ad628fd41c1f67aa6a77015c84a89b908f54050d66ab4729163d44a922fd40666b965a5c69a4e45acc598910f5335ee8b5687ea26948ee7ba2d42244b90a1669728b133869fa21e88a1b29569f52e22693962911ee10fa399cf742a4e4cd274bbd486942cd4cafc3ad1a21e86bac43d0152887c35ea970737a9d63dd4aa16087aca487943130fd2b52eb15c8808fd435629721e22c598088d9ef015ea342c84b4590f46d6611b338b2fd43c2cc0572a166887a2c938459a50a1fa569a52e12aad39bd487867165fa49c9dcfd1b80ae44588b9f8678d898942fd143017bb357e22c93a265888ec05eea52668da6c25e1a93851878bf2c63624e9dc05137bbd426b318784b9173f1171b8691b26c4dd349fa36254597bcee02cd64a9cae8f79ca2a20ead2c48089b83ae52e3acd3107406667594f8788687980ccc40521a7c3d5a202cd43ceb5aa5d96067998285fab93d4cd9fa360cd3dc4d1b7ba2d7e49c9f90787a2c4b90769a6c7ea028384052b412d49993c6d66183270f560c3cf702dc4e1e44c737b84b1ea5c9cda72b0c1999017b9012d458ae5a69b2aa669015564e335361ee879cc9c99a9b49eb6454cd12a7b97e3dd722e4a1244a4c059a73af886a032723a80c543d9363f50d4052139b369f1b050ae44cb05ea7c8b5236bd21ec186bad4e6f))
(br 151
(k 9 15 0x504cd2364de064441cb253fc1dd6c924e8d89b9fe0675ad426e7f5091b3dceb6491b49ceb0cd80a1af75ab2c588a15c97a1173f49c0b6cd80c6cf75a92719a3789144cf92dc6c2dbdd92a72067b8eb838eb5e90313188bdca0c1d7220f151ef0d5a8bd1314d9d6b54790d14ab523288a2a83ae54ed303f59a8a8a789a2e7e699370e69fa9e3616a28d1277818405127c8f91cd4f3b2d25396a2cd690b380dcc9ad8e831b202868da448998ab2e4ebf0459cab924ec12064b47ca2a4ccdc7c8cd80d0636455d6b322a8683ad5b159b883ae632cb508eb22c7590d40d16b1080d063649c50602cd3d60640d1175acc16c8b7b866c04a68adaabe4378a9336bf0d8da9d921ea428b98a91519d9b1b111436760f9b98ad406d2b1d06364559727090a1aa16087aa2d66202a10cd65ab62b035f881acc5ca6c88b2c89a22eb2362f5d61f4b9222bd4d85c9eb035984d9d6bd1eac122ab90a31fcfa2e516b33ace43acc1899f24e51b7e86d31462c946093155572a7888a92c42772760a9e1a91050c4d7e40c98a322cd318dbf572e52065482ba7d4dc444dc356241c3de7711182459370d04db061b1b53875c1c7ac0c93c3566c969a1c5e80e6cd8d94175acc8188cc1dd6cb50840e02b91ee1370346d66cd033c560eeb5a854873598cd1bd4f1b3dc2229b59c0c41d66eb6483e54e3d50a8a93126e19c2fa2c599ceaf011418a96655e62fd66c6c6696608b66cde2b035f90d3f4f71ee7ea2a206315ef119da9462a1a81831622a57bc7417ea73de1a2ce06f50bd17af788bada69f)
(br 79
(k 8 14 0xd33ac579a6fd0d37ec7d031d70f41c3d9d6f711d9ba3e2bcd33ae5634d0f40c69bae4a3ac69cad4f1121a2bcd3809313ac69cadee3de0e34c7b99a5f9cc5fa32574854e6b68b13911669a15625f99acb14e6593908b5897a5acc6b6eb87865b24a0841ca53ad16b165c3c52b4e06435077c8b93aca3192f72fc32c58972eb879a65f9d48182e6628b87892b25d6871a6959361e4d375af6234719a46e1a05a99d9b1b80846562d38191b40cb10c98db360e14ea121a80ad4c911b80a06bf21a1ee02d37b87bc1c9b96a4dcf764937485a65fc6df234c41d9269bacf714a75c0c4b858bac8192eb3649035f91f40cf72427ba0725699f45f91b69a9e233b)
(k 9 15 0x495670341c24ab381bd414ee58cbf415f338c9275f935494a76992740c53bdc53b4d930d20e8da5a17a9cc4c566031b6991b5f82764ebf0a5599845697e41c52a4f1b599f47ba4e534afc3636a764be4578b3648609f2af2449d40d7e08f5493a2ccc552c9da612eaf166c9206bf12752898ac5363dd030af4ec9e4ad33e857deec915e1ce36bf1ee93a36d353c441a7037a893d045098a32cd311639afe630f7e87ba06c92fc4599629caf75c3e1a0b52fe1f5b0f780cad030b16996643cd3578459970f49d7e49d0711675c3d4f290d35c823deecb5a96643cd3202b55791343c9599727262f75f9d44056a29d922bccb879271630f2430740da643c65c9d7e9910f3dd7e56d03698bf2bcf740cd395881ad4d34d93143cd3435d6bd8e90f32459afcd316669992eb0af32e1e648495d68769851cc4b35f9f42e5a6324d34385cc3d5e23b0f44d7e8b24e49d7e649a61075c90e5ed6ceb87a9e2217e4392b5ec450708b24293a8d7f137c82b5d616c671fd66c934c9f9f259880acc8dbe55e3dd0358afc2c5921373fb2497599074955e49c869f31b1f2868f988bdc2ce37035f8970bd47bdc8dbe43dd4a4d8af588af26cb192c45a67d0f712eb364886c9c89a1af72027cc6c4bc0d7e1ee8dc042fe3b0369a642fe062c60e34d1986883c0c83c9c83c6c65ad64c63683bde024350744df2b52027c927222f70f67cc6d7e12f2711157cb6f7052a0e73afc6d9220eaf17e4bc9ceb0b65fc6e3246490c4423e2286c9c2fe624494a759f31b69a9e7693))))))
(br 123
(br 97
(br 79
(k 9 17 0x11d8394541e6631454ae42a47e830c588a0a3160f45919070892e65a3266e8797f1121e3166e83c742e4c54361f2fb5892c151d0bd5fc4482a3b070c582911263219bcbc83a22106e93161211a3cc45015e8c52441e4fa62af60b23ada2c8e90d20286be483c756a25e6f4460a5344056a751015aa648096abd0bd244a19c93d3d50a669530591a6c3166e5ad054463e25c8947498c444951133be6661012e4d613662749426714588a128f9094464a485ea444fd98d5e46ab1078f90d21af521e86cc47290f9aa1a739790d1565ecd6224d4e5202bd26a415ca7391bec919059789ec449ea63212230d46886be511414fb12a5c94f0f19214f214690944453c141727988af4e323a18ab21abd24686a22494f54361e95246a79a84bdeb0f434919354950d4497311286928b92865e3d53d496470554bac0df071f6eb48e0a8091d445050bd536862df4326cf32390898c0488a0b4320a9b222a9202234bf98bf5ca534284b57d993314744c5f711286978a49bc93326bf058688912a5097e2854ef510f14f5f98c344a837a9cbf98942fd262649f65f87dbad7b119a8869bcb507d98a028698ac925a57e1a7ea84629317eafdf31b)
(br 69
(k 9 13 0x2a4c91566f111435932f1564354211a9520e75a85530f13f90a221565ccfd0d8e929445014760e2133f9193515220ab92ad8a2e687211439ea0298b949a84a4e2695a9570d87a5c978e5918a58782e5caa5308bd29418b2344972ab9c9011570d668a0a471341482a46e518a88a1ac912186a624950d3d444cc4b23150d3d438913319ac3d527f1323954a12938a5d6a4141c61b0f5484192272cb4426869c9ca2128d80c8c869064890d50e024bd2372c1416509a18fa0a9a8c1e1b0f4a8ab1565ec8c54a3a48c144457a2461a2129525ca990c3d8a1074190748e032111b4a51d51dd70d20e8989cbf52280be542af21a3260a2ae22264bd2ac5ea1ac53f63a24a86dac508c24290d4bd4d43879354fc8ea221faa19acc62626a894c6360fd50984284e71b7c84c4e94052eb5236a189162abc87a024060a405f2a108793142603353f4c530850cd4fd3150a66aae46bf)
(br 59
(k 8 12 0x2bc974148314d2ae4682c0453956c9113909237a9237e841c8462b26221d6b191f64cfe0aa92722e511062bad5f05488bf2d4ab8e8829f65acbc559fc93a46bf156af80af429d293d8489525ac9d9611d3dc9d5651d2f20c88a5e9107b32d525a956c996841e8e64cfd1102da9e720b6a7648a72d6032f7d864a0f1f156474c983cfc9f9ea8ecbe0b0d11b5f91b47d25828a5284b50eb50abc489965a91b50afe8e21aab0fd89a1aa10c528647059c91348d1b23655c9e0217f5b32c8fbac91a262a67b58ceb8f82d4f72786aad92f92363ae3e12d44d96afa391f04296cf623b313e5971316a5fa0b1baf875a5c8da6cab0eb4aabe4621ab532475c1453bee5ee5)
(br 49
(k 8 13 0x18b0520b011d650e124bd357ac3c5590153b2425f0f5791b32c97c3cfb5390540450dd694a5e2866b0f1352bf2753b252b0d0fb868fb8889fd660a12146942f50fb3aea629c8797c3492886a24a1acc1475a6311878438fb5392f0d18a86c4425e3e25ca79fc1592a92224fc57bae0a0a7a9c4488c9475b143ad5e558469135953c361e0bf44aac9b1562260aa78e88295649df6a72bcbf80af4505114355626f13435428291b12789a367f0a193abc93afe0223e8715647dd69711bafa9c4e942bf64be4889f612b3f8791b47e0a4cc3a66a54cdc8791d86cfed6236fd065a9cab64c34899318dbe49ba3e32d1b989d23261b1d23a29e3646cde21aa964c16be15e5fccc2fe224b61b2725a1bd924c57f132024f54386c3c21c7cabd971fa98a9196af20a4351b7da9e5ee5)
(br 39
(k 9 14 0x7d992a72d43aa5ea10af2fcea5592341672284ab2e5090ab3891af5156c587855b159225c829294161e3053f64a9c75a0aaf0c9a68911227b25e7e49dd6ab86a54236af5096a46d7e11f434c54aaac4a98b0521a82a867212a2554e509c449d1b869fc10e4ba555652b1592f912986a223ed0e2ad5e2268dcb455c8c3d48786bec9787ac8e7f059c841a54b92ac3d8fb3ad0625452a0e6a971f655882a5288a54a175a1c21b297d99621b5f21dd6a7878c5043a273d50889a1d8af914227ea19e8871073f62c1489a0af50ab3ed0e254ab32d2e2becb2629fbed4f0d64aa4435117d8ab2555e2bc3daad7e18a5c92aab9c82e522ab29c5aa6e3a071629721c4eb4aaac3ad059ea4a286eb3061aa787af482a1aa185b899313e4eb99889ba475a269591882a6c989d286aac53bac47e0a5ad0505b53cbe1afb9f83ae0a1faf923f05a4a542fcab88ba48ea0ab907db054e25d6a25ceb54c36a6e5)
(k 8 13 0x8714e979f699064a9cfe3ac8357884a0ac943d014b88791a4bcfea72ac82abe1a951053d99649d560cb64a5e3e49d1f3f90d2843151f65a0d5e3f4c51969707b55c9d7ef908911aa79a9fa2bc29e5e7f9c8bf2bc5ca0298a1aab9385fc8c86c9c1fa959ea024a61b0f1f6415971f4bb940c93da5e3e19c758f6978790f0e2ab11f65a0d5e1f62e6523155711121978e53263f0511f4bdca47d930d1f63d8b93150d75c3cfea90f61227b1ca5e99d563f47e92261334a95382ae72f9053c3cc94c90f948649733982a5482889558ab9387da9c2caacc2e51d64d96b48d56bd21a106eb1fa86aae1e43c2aceb879932147c75c8e0aa93f8828b586b9443d233ed328109b3ee5243c64c35561ca29dacc948e0a951361c5567d8fb2ae1e43d2148d1f82aa52f3f))))))
(br 85
(br 145
(k 8 12 0x28497116bf1fa69a7c938d68f9270ee45bf5422548d12a7c952830f9899fa84a228b62abc1d30944e7e3d531284d32a61e3ac424fb9ba7e9b4f8cd44c88c9d7e424f5152b926acd19a1f28b7e9a7130f98f8fe2f454ae4cd4fa6c47d3eeb0fe5fc9efe67053cfcfe5f82f4fe334915fc064e284c519aa70cd45afe2625489a4a389fc87a9c539224459a9f7587cc7c729bc2a4bd3967e7f2022031d5e892ce4852a58a425014459a9f4d9ec485ea3ae622e4c50c590bd462c960a5151f1cb31496223ac928bf2bd16c534c1725fcc4c545bf6262bc57a548f9353f66274830abd8a3a59a9f15a62be61357)
(br 157
(k 9 15 0x65a1c9129462abcbf14a5c95e5f85f95f3521b272cb94868f95f864be63e952261970d5783fb263ea90a539453af489aa4fe2e4cd5fcfc325d61933f3ae1a2e4b5222829f73922219b3f86b255218275c34a3c14255253eca775c443d93f5351f1d5e9092d449453c357b3913d89931849272128786b25f24cd051d298a4b11182758bf3267f0d7293c2be1a8084bc35924144450d3f866c351147b255229c9a8a788c745f95e47c057a15f1315f0d47c5f95f0117e49d0d53b25f229c32e6e2e54e7f196af172bf7298c47d2e4351d3e42a52266c151e05b36b357e4252d5050508f2bbe55f2b09b869094451d23b4f5346498af9038c3652435018e84daf4b93164b3f3f91d1832542452ad47ca1288880ad4bd8ed048e8d33164b05222fb478671228f22448972c1212f95fc0c0e2c5849418f90d4266a0715698a86c259247cf93ac90d1c2e4cd9f9d65d084d363e90b260a1733f3ac3d91f471369ba5b3519a1c522c98e8c519b0d40466cc44ac7c3accd30c94989033364b0927a92a1a98a9c5ca62324b975bee229f)
(br 163
(k 8 12 0x8f284eb7a8eb74c4c4c5fb0f12a81c244393f3ae5a1bc49d9226d828f2fdf62bc4c552cd3ae1f0d0eb628770971d67762c3e1a26c50972fd728244f644afc1c466c961e89a028f5e84db147a8b58090106f60bd6828f818d32e44b2bc69bac9b4fc74435368490d668f5334871039fa6cf63d52b2132509f4dc75123ec2bc9b90b14629370d4b8a4a1a27e4b331422a61a4852562c3dd70515b3acee4f90d304eb09f72cc4334af294eb3b9313ad3f2530898a7d038490d44c475254798a506275b2662fe273126286bad1626275cd4669d70d40df711)
(br 169
(k 9 14 0x23ef50b9324eb7ac4c2e5fa74c3c1926d2e48fbd6063ec34d931f4ac247592219b3f3ae5a3adf6424eb1d6cd8780da95a6c9c1ee7e55e62cd24e212954b8a6c9e621b5828764c342fcc92bc93bae1a4c462cf498bf49f8ad406bb3526aafb2462a7a14a43b249390f014e66a7ed06261830d0fead256c5038cc55a2b49d62893a461ac984be43acf532666336563d50d21b290b9448c54bcae1e1f2c52bcb93d44dd8a86bae4233450512b91ea5c99a2a2f5335934d3e63f0526a2e5a62bd8a12b62c14958919fb4c4292e9cc3c20b3f43dd64d5276695e77868a4c9d3918b0524e404f52e4ff411019fa3ed38182bd4274cd527172fd7287498aeb202c10e9435d73518275a4c40456a44f611e914490d608e9315d66f5e8b9062ae5124b18aaf266eb4fc745f8cd3ad1e21a95106c557854a3c5ea245497ac519a62a550e4c447bad3e10e14a7ccf50d5788f75ccc294f9a7a8313458428cd9a89f69ccd1308f80856b966286c9d4e0872bc9f6293574cdd1f0c97ccc6124b53129e29531439d73347df711)
(k 8 13 0xe544d0903269b1f7a9250f564c7e130327e25d3f3acc19c9274c4972129399b3f5691349dca1d6bd142c127e3bb34cb8791349c898cb93a441dd0393845d3e668764c34262c99386f32428cde64c9e1a14d64c2449613038f935404e50a5266879ab2626f91019990f3f40df3349cf7015e87b1d65799b35314cb0a77589f1dd3632d22d307b66922c98693143422d421fcc24fd0b137287f197271969b0912949b3d996d32668fa26435494064ec981c744c61e0fb52b1592202c11d222d5aeb5e875ccc254fb75c7d3e49c758af319164c43894e66bad3f33868a7c4c4c50d53c9c4c53e18c7b538bf45ccdca0c54fccc5f9472710d4f5931f7c83064b374cc30c9e0711)))))
(br 79
(br 95
(k 8 14 0x629ec8b3ec7e9f6b923682bd48888b7eb342e4f5308416568dbf59a4b0c53f63a3ed2b4b8fb4ae627c9cc7a99a8883f59a4b8ed4c3f5727a88b6687e88b3ed2eb93d488a6a4adfacd2f8fd037c851a7eae482a029a92b7eb347da42f51f67c88d34d35a687ecae0b0939c8c86a061eda621a8d11d51b14868963e50d3db4c4b86b81a44a198a2872336925434952b4c57c8d3314f611a69ab47da1a95146c54b9ce124350526b232122661a7da5c8ea7f037a848e1288a5c39909243114ba357242511212524f54060a88a359b3b)
(k 9 15 0x3d50d21b051237ea8447446cbe1e46d25445f6276a12227e92b66a36461bc918cd75a847d0cd2a6562a6428d82ae426ceb82890a224f646eb20288b351abd10a0e30d7586120aa95c90d47480a4a1bd5986c142860a26e032366ad49d91d13b56c249abd4c221a7f9c9350fb9d9fce643488a1b3566887c3486bd552c920e7c9073e44459a2228b62a5e5a19b014344dc74f95a852c6c3161212ec58ea2c4a925485115cbae1e159a1cac21acd4d90d8d8e5436770709b9d8204fa92a133b62be421a6f4a95f2a490a223cd0d72eb829411094696a574f343212576872b2864db9482aa4fd21242501142fd95b3424a7d4d9fa2b47eae4f22b488ae43999b014696abd11d82a2223497849112770952884be41229784cadfac591abc426628693114e1cdf73b21e4c61a918404fa38d34992033b8ebd488a4625c368c2a5256989ce770913147c41bee224ae12eb5680fb9aced4b114748ea1e4bd3b86bd49190323e7325e77090fb25b258889ac450d988459f70f1167dc348fa4690c15eaa96289d9f303212a5097c366284897c349dc0e3a9b2128291d0612c4811c4bf3b86bad6a43501111435033db1424b0543481c067e494c5406469b02435d3ec960a0e23ccf4574fb25888254bf3b86bad7ad3))
(br 145
(k 8 12 0x2e4b53e44750137af49f8b12e4de9711d4056a50cfb6483e602c1066c056abd0fb9fb24fe1923ad82950b166aa4668e975af61e21249c9b80b0440582f9087ba5d6669053f4e647466c0536bd37a9c425134585c9ea66a2e363a49717a4b8f54aac47297a4a8f512939c24cd26262c4d16ad11644cfa3e4e54899aa124e7e9213e47c92b4a9ce127a88e88d25602bd66a9cf6bf0c545a56808eb4ae0a17a7c9ca9b084c84f962a2e0e48480be636af)
(k 9 17 0x334a994a9c56c7c4e48fb960aaf0b92b5963942b5f2c9538f90e565cb472c155e4f03ed7b011f6e50fec95392d065c7dcb055798c47c0c37a1e47895a5c8292a415ca7c9131625ac36be6f16a4593554c3c4ad6a8f658b91721d64bae5170f0f99590d3e51a4dad420eb9458b975921434f98d8a19d6b995c155e4343a9317eb94bd0af7297b110732145e8ad2d5cb27334d33d8b121b3f4c4da1170d0e25cb952e15e5ca5438972e560ca4a692b9fc14405258d886c6d5e3f48dc9e2644c4ca0b2b84be57e1099694f425925c841dcb5f5a9fc8f05f4b85a973033f88ec0d1ed315f17c7d8fe7e1a6952a464a1d1ea70bd39480be56a41ccd20eb982abca6a7e2028690d95b0492a0a86cfd2a2023361b3f5e90546d1327f27729114748ed3494a4a28e3b3f1ca86a22504d38eb060612d9aabc2464a8694d4952d56c25f2bf9da4c1cab98284c5728b878a9ae439a0ebd7d87714a8b6490724301434729167c890b15d70504858aeb45c3d5e4050d2063e6023acb972c1422d5a58b259610d5190d43c7ca1ac953d4c2631143672879928b13703698c12f4b92223ee1a40d367f054c956a26d7a8f25690907868839d7210a982a1ee55c8c9192699073e487bad167f5684add70f4343950d839f27f5ab2c8e9014356a19b0113ba9917112364588b2dc359227e8923b073e60a1ea58e632b14a60a631b0a939b2e1e1f286b2c86cec2e60a3d61b2b6989fa0ea921e3352780af46094a525075cb947a89f9b48966927192f560c35f6a72563a5d62e4f93ae0a1d25cb94f94047c9830d5aabd272f)))))
(br 131
(br 79
(br 145
(k 8 13 0x19b2118a2ab2154be425dca7c90986bf430d0a17ab1294b920a7eb0d52414bd21afd668b90fd41596c34b8a912ec519b010bd458cd4d8a933596fd57ccc90886c64fd618f92ccc36483ed36b320a7485093e1a7ca42c3428a52e4143558290d74b0c20af950abd523a48c84255f554696574c845a9fb0d66c6c43480c863630d161faaf48484c35970f1097486696abd415334260246cc309512a9b58c248da1e84ba44a89546bf61a0e95acc4809d2a509546abc4b8e95aae45c90d3f52a2d5d309728628bd38cf44b91a25b0964a543254561c15f209b5aba4474b95a862d5c66d469e234e91d2992f586534bd998d45c98699c1642bb)
(br 151
(k 8 12 0x4846f2ec119669866f4588ca344dad5773f1862d5191970557ccc2ed6a4552533426ebf1d64c0c4460a3953f8c992207151ca9fc656a475212bf1524a8aa43051ca2e4cd908cd9fc64deeb09b30d762ee66222b98192508d32607110a910564aee7f1975bec2a5035c90161996434a89d32140d7621b317d882a333f22a11b3d496230317250d195988540d96e512a5c931153253a6a20fa5cd054d8cc85d70f)
(k 9 14 0x9dc644dac44659a8d93790890b245a97a1073b66c6607010b11e61e6484ed66c93f8b52bec94d8c34ec424b529e76b10b19fa76cd8cbac5c94240e322071943d9afd121628cd136c3508711e4a1242c58790f1865e99a5dcfe32e9186425d60cd19a97999caeb0cd99c0e323ac96a3a66a121534717254e7b4375c8465b949293d4959a8e92575c0e1e2661f68eafa7661bad922e50f3ac758eb99c35037dc44186979693340c29e76849871b6491b40c62a62bb0678db0df60bb30e12fb2127dc7c5d9932518625cfb5dcb52a2ecc317630df725061aed922ecc37dc7e7a2ecaf18b0913627aa15485db258ac390be4998a92429711972a42bb5c826d0b1b1fabb8e8236429fc6d333f59a19a2d4fb5dcb486a7e4fd532528649553217584952127e32e67154592eb921e99b345c99a3353665abc929512a45888d5c86f669931999baea60b54fc3e8f25ab95724059b1b25c1f29fc948d32466972b5af872ae52ebb22a46d3fa091d0f99bc6d320618ca0e669287f1269b4656aaf10d9695f8da3a9285d9ca8ea0439667111ca9fb2632eb9d91b4952123687cdc418de90a1a565f33321e3e50d8d822cbbadcb67e25a9bc6c459d73f3790d1d73f4992d26f1b17675cfd935f08fbec90a2e7e12f0199a1e02359a6f90cfc14e64c64df3375d4d8705)))
(br 87
(k 9 14 0x46ccb0b18490f66c3441596e517a334b322c93af64226ccb72c044d98a65a3619659a54913950169a4ef90f9948e58aa464bd3f2cda62cc5c90d66a2c394c58a90166cfe0a12ad325a9099b059287492780acd0d29a4b53f82b9480a4e90a26829a6f95a8e52546599a7719a8b1a6b34cc2c212f996841af50d12ee58c841af42edd70d12e548c55dbe48c888cce3ee5828659d632ceb8ca0a6f22a22ccb9088a9532175cdc43576394549772175c3c18abd2a6b311565b95d618cb35db4e5e26f154841cab3699154860b4f09120d018295326ea39dc72a02b369c96168710525a90a0a971014b9530f458a98d92118a9725282aa5d620a4556a454a987a2c58e0a5a88ed6da69b20a2a61e3944962abd698e55abae5e3948311a41c142ce2a93ad475a5e7634c93a422c5219f91b1cb154860b4f121829a7251ca8690d2b5f2485d249e02b585a4c42dfa74a0a2325092a6f43c20542e9152eb0eb1164b9d6a1142e98e882c6d0b23693c8e0349598c508b19a953790691c6488837b160aeb099c6506e91155a9158293349e47015e882a545490f42e2aa11428795924c8e9be0ac520b1921612a975d837a863ae92328e91917743828b322c66a4e5daf64649e1701908a142d2f46497c3c266a240895609424bd232310b474bb8c93342d1b2ee0ae901d49138ca52e25e162ed1d8c82a68f298784ba1f434cd3f82bae1a254658c55dc8c4f652908869fb2991848a8afd087acc2d2796a844064293ad43f54246c1bd2a50c2d22808c55dc15f2c3)
(br 83
(k 9 13 0xc95d9d68f20a24ef9649277d9fc758eb0a992b943ae528ec344a5055ca12152d375c861e46c8b1f6972628eb4c27a86a4292c1552eb9f81528cac454c15d64bcfe7693072bee4e32c2863a89a2e1e1d2b926ccb27ea28f94364efb6984f0737dc9c7daec90a1b0f0484fd72ae516659277d8fd24ef91732143576d343cbc1172121a90c24414e9af874c261a7c909202b990c6ca9967273f8848a6c25d32119b0d8788daf4669964d8bd74c848e84bac4e9848919390f46d9b0d23693889c05a6f937c8c948c982887bec9fc6c82a1eeb5989f9bc7dc3c2235387bac7d9059faed7a20b0f12e5dba48285091a37d4e1eeb9084bd92fb46c46d427dc3c87a4626dd227e9143df69721e918977492f20b3f7daec9fa22037a867f1d8c8a133428490a368f298793323a4897654cfe0aeb8690524e7324248d2182a5c4fdf6828afa0b3f64aedf2c3)
(k 9 15 0x1525ea062f464aa50349cbc81840d9afb1ca4fd5310ee5928fb0de649a7254a8c939692eb978819d6b51d6c90e624aad8189fb25d6fb9d8649f7270deeb1252554a4bd3f75b4e16b3086c3c59b4c2a226cf24692e06fb0a9418b3828f964ced0ebb105324fb9fa1e415251929516a7d9934975887a2cbb5e8b316a87a2c20a958791d4156aeb132bb869050fb42d93272edf2c317225ab97d81c4b987b15d622cfb3ada643d963ac5c9d6b31f2728f940d763ed09598f93948ca0a729f2bb0fb938e575ace3e879d93322c3a55a588e55cb4c869ca18a4aa95f2bb0f91cb0f65865ab4b1136b324232dcab9699be46394b51ca1bd9a1bd362d4fb9391f2d5d6b311d1f2a524221dcab9a7886c9c5692d72ae5f6d3858e91930521619a829d28cc742862ac9759051d31d26c8291d74c2c87bee7eb319205c92ac5466a6b32a61e22ca6a0b0f8091d40445aeca3a168ecfc5dc7dd32119a828837493f1294167e83094cb5058fa44c943d523acb69d23ae9243d2a7532566205770d0954163e42e420a941a028b27a90a0a9b152cb99896b25013ee4e12aa55dbe58697))))
(br 95
(br 147
(br 124
(k 9 13 0x7d84cace3623491265760d6af1ea4c89957acc244ea9490124532a3859bc21a952661212aa712a4bab4a115a2cd76997a897285222d4a325c4c946508a325d5af51f625d5a2127dd249951a46167b109146fb15e0ee914c9be160f5a0cec4c6831b12596c2c164405467740d22fb979092132d101496374121628c598690d7a89984bee8e930a73f946496022559226491a34955d8933252307b6490929e235f20686a1640c8fa1b5342e4a4f50d7e9bd2221248d335f1424052b4c92a14267489bd5eab081aec59c6e5e111a08bb18cb392c7d030c9318388c588ab56624aad81c26760dead3244aaec505771311e9295f84c0d5624501166298b38d92580cdc4895a166ad84cb616192bb51c868ad84a0234d6681cec80a1b2f12e2cda70b7da1c325012bd562ac39a5513959253144ba842764a535254a98b0919248c34284999e97a86c05f624a8098a2574d3f5426714928f2596a3e162847e8734e8fea715f4a9322be809fd3ab314262a4a8690d80abe36c3)
(br 129
(k 8 12 0x25c46e7e0b6cd5989760d7c599822ce22872825069a16b01b4888a1a80da480ad47ea03418d872a1efd4950119a48a030d7d88d90d5db045d90d405f6b343cbc2461a424cd598911fab960860a9b5f0659b6ee24cc9afa64504897e836a464a6f8e9090c2c188aac8ea220da599bc86a0287202475357ad753209366c056a12655946c11015550eb3928b315992856ba66aa6cdc448874b8809bc8759d56130b)
(br 125
(k 8 14 0xfd0a364976488a3928a3286021927b30c9f98231cbd4e28c48d56bb0aa3c982c9246858a397a4485c9430e86326462ed1b1eac197a9c28e1697c04ee0a10de9169a134d1ea6192297848a8c1bd22d385cfc85b041ecfe122569ed2e5dc8d2b0d126559864542fc352243d1926a9fc0434d130d9784066aab1019a96cd312280a8e161ce46bd07334c9721a1b6128aced260feb95584291a4a91b48a9d8643444982b91128710d21e869b54ec39785daaca68b561a5e46e5084d867621a38a647ea1a8da84849fa8da558612a7b132618e54049d2549937c6e4623c7b0952646f7a90ed319a4a475264dea3858569926f0b6930de16d26cd17669a1c1fcb62849d39b0e5eb3)
(k 9 14 0xb32ac13b5f59b0c29d261ca5798472a1aa7558e513a57af4b361c441535dc3d1b8693b2e4af24aa091b32cbb53a1c275968db0dca27f1b5e82650e1cd0d61c6d672f0ab19a61956c98687b30cab728c31ec3395eab5e84c9570909526636c359c8c4266a9284ccfc61a544c8af5a9de1a15e990913393a57b0c6192357ad57a19ab504ca1c6f57c9443c243f92e5793a8d9515243b91e3f89aa74cf555eb0d670b156425118585792280c2ca7057c05324054229c9192eaf48b0c32e470925e8884bb0e1615e55c2e4695868ab091a631ba09bc5250b62a1a98891abe02992568d9569787b2ae46a7038972809fc27602675593f4ac80c6c9d5391112362a1a914055ec35e887247410a15050157a643d9561bd325252b13243c06170913213524e3b4950888cace24ad2a4251b1e457a849a87395a7486a469980b0d661cc972bc4446f9994e84aac8d9772f0b33d90955c8c2460216691c6491967014e8a725d72c372bf41ecab9189942d1332c4fe3646d92a708db065e8583d956a791a542ae464c61604b92ab15d95723849de1a46c12b0943cec87aad2f09d0de55a56121767b0df1b4cc8c4d495524a4a6248cd380d753225501526125a4569934992c2d66f5))))
(br 135
(br 97
(k 8 12 0x495667299c86839a7e628a851d2a7359a1c8ca522f6228493f06d978cd2168f314566aa705cb965210962ace22972464ad2e43612166cd455118c92b858559fc91899286628b15791d74a690e4c453c8d7a7326e4aeaf1512b32d0ba6a5e6b012624044ccc4da4b8cd25c45cc422d3250d5723908872a28c87b50a62a714e50a5e1a2849926a214cd85a1c85a5d66f51ca244af5e93e4445ccd45cb944d6022acb998af4465313889980acc405315e848c049d2e5cb473384fa1a2e5cb311354fc5449a224066ab34393f48c3e90a2166a4d52b39a7c8ca02868992745c8e28598af49f85ca1662e5538a0c8d3544482c24888a19aa7c38a021d52ab31424c891286530d13138a021f69f5cb952efd)
(k 9 14 0xf5172669eb3726a2257227e6d2cd9a579dc89a9c7d9fa224b318b158285ec5459b3622872229a9fa3f59a2cc7b7a90308b5cbf429d165dbd63a9f26a125599d490a1a997a853916bd131949318eb95fa1ca0dae543613297d8894fc868fd72a5cb3828cd1f70910da682ed8a5f4c845a36bd7ec743f63a8499a1669fc85eb054f83ed7a50e423d66a712222434382a342cdeac526244c7db3466cc57a3361a1844753189a15cafd55d1c334af46ccb3ecae40ccd32cfb0b18991381a2c36912733b8cd1722f59afd3d43d4fd45c4c669828aabd4e40cfd1031fb154588297d760bd7ecc4e6b920214e730e71b2edfacd16608598a2cbe4c4e6f54f87eaecfb135808bb81c4c1665d917351170d7e8a3cd50d7dcc445a4286903608aeaa2fb59bd50f2f1723961217a55ae44c957090bd11aab5ccd4285728493ed3808b321a59a643b966a10b939a5c3361a5ea9c41445af5722627d264a6a9d9a1322e60a414e69584a7c12acd2bd32131aeae51621b478491353aadfa14245a644b8fd53c344a932b30d314e8b12abb25898c344ccd482c84be4853539a7c29e62131ab9dd439082beae7713ea79aaadeb2305799b0109a97dea1ed9a57acc5785599c80abd9abda386722d2524c8195c40d9a7a9032bd3c2cd9a8aabe6e2e4cd5dc571662b97caf4b880c2480a4aa7bd4988b366af44d4599173180c841f499669257ac0d0f0b))
(br 143
(k 9 17 0x7ca7c425f219b3f7ea8c729663d53ed30734a966334737e8737cabc48d564143ebf4265facd19655c247ca46f54f82cda6244cd51820e7ef91eab33355f0b1a64fc91519767b27e5e966ab1f22e4485763e636f53360a46c449f2bb08eae57628d1b6691b39c6420a7d5d8737cb144ca0a25676488b339b4e120fabb17646d9a4b12a919f2737ea7e8e671462e53e157030c525482a4482ae53e254b955aec2ed3e2ed0b44966cd258fd3ec92acc46deaf9177233990b17681aae26246599637c99b0b246608bb7caad5e27c3089566a465991b7cabd867709f30dca1a69f7a885956bd39426248d8d4632da69f7e89f22a8989da7deaa31563149fc2cc230cab8aabdf232c89aac1d299669ea326130b81cdc1f245484986f939a7c66838a846698a95398a13face36454b3236399638abe55e1fa305eb0d12ae5089828fd446623f62a9f09919a84a55fa7aacc236c5929f63f51546d324ed4784be576177150b1993158286f3d5097caaca09321cb153e5962ccf97d88a966cd2e5772f15a09184be6ab0b81a1c849ea3957239884be50e32c9533488a0a3f5967d19a371cc2e4f5425767da1c84921425ea1229fc25f33b4f82067e818b35795c4260687858f92d47293f58df24fc9aa23337ecac14c5b9fc2c27ce57e8fd7cb2c4893e2d4b972bed8697)
(br 155
(k 9 15 0x142af11955a8c9fa2a4d6624cd1550a2cd30aba2cd391bd42bd26558b598a8b18aab5e851a664cd42ab72bf48a8a17e92b22d8a518c34acab9f93b32da6f913f7285693f217a84651669b95218084fb95fa0f5a3a4c4596687084a34d3315ea9f26a27d8ac37c872c8cb309f61cfc8e891c153ef508b2f4b34993e17a8b27cb343c04598b34985f21d3e91bf50a2cce515e21d161caa1212b38c89f69c044d5235e93efd10e24d5e2b4c584850b1586f98a822e469f895a7e8baf82928b6193b4f92643ace33012629190548d354fbd42629348d7a24d6622a59cad3f4d53efd66c6c848f98998615d5e4b80c28abe4b337abc8499a3e5861317ca44cd30cde8b338992026f1fa80af489a2af951843acc20298a65fabd04cabc488811dcb34cc24ae4550ef96991d3f50114f7e88580af41bd86284b3438ad8abe6370b1961ea898c584ca444c8784c444559a3e5ea284c589d4d5622a7d2e445926cd1ea334f51357cc4d2624c7ea2c3e515405424557266d043e6aa8099a7aa650f1b02e5cb150f556be50ecb978832445194259c0484a5c242f533532132469225999e12ab066c262a24451bd5f226a66a648a9f27d22a315f21f56709338b918a8c97248c252e9f156589662143f92c5696cfa3d446e6af94553205b56c6c670d6970fe69ace12879d8b524a8ad3c49519449015994f8ab3492bd4828f9455329491114d264ab33c951ba785995e7611a88ab42ce370143c261703)
(k 9 17 0x22e7e43519abc5430d17333d45d89a9a6a717669a1e2af906729c42a2a8745843516875dbf43f572669011494d4e6459355dbf44660226a5999dfacd29290a6a7c8eef54f84f96672bf43999b0117a729ea26259af535166e57e850a2c8c9fa9f066a757a4cace0267618bb176404fd98a2a9f202435357e90160a2a8b10d4d4e57e8990cda4b0e02b308ac4cf54d516f9438af04f9672182839b145093f1986bd448d9a27cbd428f5166cd8cc04618c33157a30c7d12643a85ca48c61cfd3e27c771828786bf42ee267abe68e4344fcbb26291a144fd764549f21d175f4693f19aa18cc0411934d3f05908c324c7722c399a69f86bd4455311493d54298cd53e2241cd3e95cc57a30c7d284428e64f98643cc5ca26444af42ec734f9168786bf422d0e55446c050d578737abe54f1b1462cc59b355e2cc5999aa31ea264bd6184c9873f66a2cce16a42896bd6ba3f499202b5668fd1faaf61cfc4290d66c6cee454f9166214cd45c6c8a966d343c2c21cf54b5a6051b950a5dc650b23229e1a42bd4bb94e51976cd30e7e464a722214f0d7aa7c879989f21c21d0a4d50d13ef939bd4428e6c321a9aa7e21d3559b341cd265e8734f89f7a895a7e936690d3e50e1fc959cd86a78dbec4169e9d892cd48aa22fd66882c6dea89860ae44351d4489f59b34f50509628b7ec4cee4d4d30a145976fd45456942f91354f94240582b924a2e464a84ad4062a11749495013ed66cd15a64a02404c9608a1404c9121aa88da09f6ad7cbd50f03)))))
(br 135
(br 83
(br 151
(k 9 14 0x69c4c46887176bd378cb21a5eaee6a13f5daf4b199621c46af5774317b1966837986439fc5c976668cd2ed8643a34659765c9865e8b92ed0f359885ea1b3d5044f5ca17645c557b19087458875dcd6262a69aaf50d32e4f011315e89f26a875c898aa49886f59b342867a2e45ca342cd0e61a8663350c398c363603699d868d0bd5c88d6688d61cc42c4b93042d916bd4985e9bd8713958c31bc2e67a44e02172871862250e8d98cd44042246d43cc51b0d5dbf48c9520c350a629f262b39a8a6c642cd421fcd360ce461cc61a2e4c112631acc46b0e420b3142b915269b24e69f0d34c8d382a4c2850a599522726f578254cd2a5434d13254cc4e6c3958c91930508560a1d161a654d35234c447a4630ca998cd434e472108d34e630d65bd44d458b945eae4e61475ccd50d43886a1d9a26a4c61a732625993186a1dea3d50112631966e54364e434fd22286a153549c2d9322169a2730d60bd45497a0e6bd10aa9958ae975ca1b4b59bc72982858694715d5450e214429957a5d9acc586fb)
(br 145
(k 8 14 0x3a456a5453662176992add3210c12c556156715a9354fefa56c342a4d39586193ea9286a8af67a34ca992869a872127e9ea875186884a2624aa975cfc89837d45d70d74c141cebe5795f20a2ed7a6f0bd2ad2b35619351d2bd1572120a2949aaed2ac30bb2ac8d4f8bb1775f5eb369e30ce908d5eb36621862ed5a9521ae90632ae86cd848255827b32c6690d4aaae4e1a7390f75789c041bcab26284c364e20a1826f2cca14acac98c345d956264df21699314849091b98ac552334334f75f05899a5d9827b12acbaf98c3056227d9a1a6b32852a991673d8a12cea7accce6585999eaeab9abd427acd8d95649c84c04f50ab7aac42ae62cd197139a866c0480c249c8cd15695a0bd4398be4259b31272988ab2f68313958469427b32ca8a120f665b0d0994a54b12021966250b361afd)
(k 9 14 0x394b32f47d9fa2624d5d6fb5ec44989668688749c495ca86c24889ca74a1aeb7d88cb946099b0d7eca4898e61eb6b1eb5b4591365921434b32273f8d85ea1b29484554a14365290a4aa90e59eb4dd7050a23f498beceb1d7534388d334eb5e8b13a45882ed32d390bd466bf63a1ec5ca2c455165da1c908d39285da34d395bac8d99a849217a8d33f63a48469c95d74782a7c3adf624e66c0475bee2213ef58e89bbac49492a1b21445d7431d6d382875a4efb0e593a12142b15c8bd2cc50c359afd0b9464cd44dfa1830d7ac74668cd4a84fcc5013eceb9a83a516b9334eb5e9013adcb11af9314950d1ca86bec988b972909142cd86bf4869d21822ac3469c85ea33466af4e57ec74909273360217a4b9768499a75cd5f6162e57ec449091a2cc4f5ca90bada6395fb05a3aac485ea46472c4dfa484951425497a8691b7290921260c352afb11b989ca86891304a1464a3cf52a4650d4c454966a166bf65213e4a8cd19b535e9ca2566b012562129517a237474ab366afb12a255ca09f2f662cd95bf622454eb1bc2a5ea4dc424ba49623432a5d75327e4fd7650ce56592975886a4b3f8d8eb2845c9ea4ad044551b0195d7e0ac3)))
(br 75
(br 97
(k 8 15 0x1111013897250cd42ad727a9f680acc2e5fa2ce02e50b94f8fd1f73d598b5bf4fb8687d1c489404b972a1c8ca1a14251d830d29a94c244253d9ac45f64445ca1b292228ca1b27141958874a5728c8af86c2448cfb948a0c8e4f3d23e44447cb355c8e7a86d65fa4d4558eb2b0c19c895956fda0c8dea2570b0ea4355723246958c64383dc8d573580a54285ea1e4a0abd097e91988a0212afd0fd4ac447acd53e0a157bf495a464c66af55485092b4abf488bec85bd484c05663ec28652fd4061acd0b3628ab5c9474ac86d0d374a85cd0c25462ae557237a81ed2b4ad344aaac9aa570b80c849e911222c52e288ae4a097309959ca50c22ac590cdc2e51a2e55212a6f4258b2b2870d758a91724a8c5a0cac286a30d28650e47217a853ea32342c859be0305)
(br 133
(k 8 12 0x314b916a2958a2d573030f52958a3ed72a908eba417e86fb5cb9440456ba4c55c895a6a72ae488b35f623e7d92174ae4c9316129506f398f54585caae123a484916a1c06422655208b2d509ab8932ae86b972abc53c993ecbe2d50975893c2480ad59a4242fd3c84d5d7242453d72669d63ae135703d5c95f43498af0cd3a66eeb1cc25501399ea75a3cde3ec62c243f4f5a79371ea8ca033584d5ca7856cd6134343acc908ad2a288aad21848e92d552404475325c96a84ba5ca1ea992d606cb)
(k 9 17 0x1cab918aeb2027a9f63155775acc2a6422d61a415cacb1163a490d6c7a8cd7eae5760bb38d0dd6485033f596424cd1763da1c2e5fa809d67d8b984d4c7ea023ace984d7e2210962aec90bac7599a5788eb9462c8572cb0fd22d5e4243b8a64aabd76243431724acadd75382a7c3ae064650d3153112acd2e419a9586c25fa03ca661af50cd599cafd10d2e563038e85c8b97e8b980a2c72c262219afd19b051d2448fb3a55a113092bca562cdc1216296686c250e212c55790d1fa7dacd9a2229ad0c599d24258b37759c449cc920a3ecfd88b16124247dc459a954047da12425fa19afd8e8eb424968eb9a8539bbee22234a9212fd222c582ae6a6435032125cbec4652a4c509628fb1cb315c9093361afd12115e3b9170d7a890bd6060992e5eb21242e962903395fb1d1013ad168484c572758ad2e49566cd5f71111d4b61a2e642334b9468f52e5522e5fa23aeb3d437ae450e430962c168eab062982f5459d64248b5988097208631c252a262a7c045055e22c2fa669ef53aeae9f1721d693c252a7b5d8fd117211fa7aaa4869cb270b58289a8ada19c612eb1015451a9a905242f5628b91ca86abdfa6f12a2e50912146b360231484c343369a4ccd457c85ea0ea9515e84b35fa1094aabc849ca90ae60a9f65872a42b921a9517212b0d75c14166cd868a562886c252a23e98ccc8fa63095cbf417e6284874b168217238b34b12566a4c45899a74c261a49cb32549395ecb0992fb143151650e12b990bd4669ea27c7a9125ca347a99a712569e12b0d5784a99b0d19ab393c055723)))
(br 87
(k 9 15 0x1a6b91865590ec502ae8677a3aec172e58a90b14285c750959862a4c9e89fa3a1662892c2c5c92ad31564998612b3737b16723142cd8b378a99c4852349472c2556264b51a654c95094f89ea162458b392ecde771d25058a3146998a6f929ca3142a58b2590892d1e1a8775c142eccd5296660887618cd19ab330448d964a5236685999c8749d873d5089128491a544566e9f1264453e599ca7d12a588ee4550e8b0ab27e466089327d67095c91f44c44d533f20a506262ee1293cad8a304e52ac8ea7c394fa18abd2cce537d05090cd33865b952b938b3166e543b0e32212ab0c143b0c2862a599832f08b65a4e163093bc8e1afd25e294c18589c8d3a09de46143391d7050b932e83230cb2ed4a4e4bb758b1033d5d574191cd53e1dc3bc14a548c24e5e91899859873f2a335549232462c61221d86eb15661a4697b061a28ebb24cc3176618c52e4c32725d95347828c534c698c350ce43b90ea997bac93976c113e314a94584ab4ca93384aaae4e24e6f41427d96992ae2645da2e86ab3bc8e4224c8584aa869a27c93828c14c99c264de24a812653e772a6a391b3ae5e5442e6af59336168759bd44d5561562f58259a5459b35862cd15828b3167591caa521c9330c4392b6190c21c938992b19b217a8cb9396486a4212a5ec64fd9ca2a21d764850d6690d2ce4e6f050a1e2a1dd159591565889a1d77359793912a49b3472a9493b04a3a6e4390521dea26a738489f9bc5a8de9321d9a4842b35590abb3915d554f25e95543cd64eb38586699655a7c868fd2352a8b034e431b2ac66b2d3e2743ca64955999cae95d9aa0a9092a32cab2ee261e495849dc1e450d56953bc9e4701)
(br 67
(k 8 13 0xfb08d8088b7e9154c503263357dae440e022e47d7eb344c66a7ec249295325a92a06494959ad1df684bac5d915559317e84c67b357d88928695425d6c3101668ab096a4b536490d4868ebb2a624ad3a3acdea394b3849154448ab258621b2d05eb4e8f2575c14618324a198b0d160c334e6a46e1b310bbaced359bd5f6234c309aa36022e547435f7315d93d04457a7d30e7b05186f513d40d35889358cbeca1a322f66a2cd9269c95d72f)
(k 9 15 0x1facd424f53ac5592575c146688b132b37a91916a7ab4dd72f2021334f7e880a62fd669010ab5cbf6121a64cacc9ab2c2faadea1eb350ad256127ab4dd7230cd7e8b32e44c957237a89a9e44bd1995b3602142a93f4c582b0c40e3a34c8b448589d266aac2c516cb0b1389eabb3ee6232cbb30c659767d865c0e3b4d5288b32cbb2ac156b972a1afd0cb8685da6469aae42f59184bd4390ae45c906a917671106d30bb469526988b81b2dd61970316a5588d9f67359c240e6d3599562a4b32ad8a40d3565bd462905658469534f0e540d222c5165f55ae40be8d2a42fbf5564d596cd2622431b32cab7a8ab196559e4cd8092f7db0c92a7a988c32069aae4cb468ad2d4bd1313892a92acccb69baccf471762ecfd5c9038e8d320abb8487f15259b4c92a465052582aedea4644ca12fd668ab32c2cc91849ea32cab5c865bf59a67065c75227ab4ec60fd5db343e932f51723f59a0c54caadea4c51d20a3cbd577472f82d6127ac8c264b597884d1e367dacc7da0a4745a91a7e9f7319791d3d50991aece6109a1c1438c75350bb29ab984c8c264b5829f72f0ab2544d5672f7a8e98492b1a72521217ad32a64b234be0b57079398fb2d5095d8ab2f66a16a255f625612bb468fb3d492c15523d44864b0569d1dd67717a3355619afd8e822d72cb2ce0a47441612669f6b308a966675c88a9666766aaea629417d8af520a414997ab2cb397833c445e9319799b0124222c6797bd4458b32a4c533c158737)))))
(br 87
(br 143
(br 124
(k 8 12 0x30c9392788a124e52712b097a915508a51864964f11272aba4f134258aab1ea13ec32127eb2d2a32c4e92b392129f6289f2b56a18a6595646d87131869492f2d4c39cc2c9d9564f865cf5871550cdc658f54253e19709142b58590d12b091252d46f868f51c45da5613532125ac2d563d48688f32e164350b2167155a549388f32e1a8d8571dcab21d2185a85872d097559d62ac5e9766187755a56ae44455c4c1bd8242d7a953384dd3f3313eeb2af132ae2668d2acce3ad3321a96c252e9565899bd44fbae5f23048b0e1a132cb30cfa32c43a2684aec7e91eaba3643848ab2a94bb0d2a2a451d234aaedea4ace52669f0ba4fe165ad237eb0d42204a110946d0f4706f30cab4bcac4a86146902bb0cb46eb291856642a09844551a4b9f67625f3346dea2768d11a7184a7d8b05)
(k 9 12 0x43469b944a81de470d5590b21aab27da75d16634dcb152322550d55aec12ac31d28ca7e56172b1216e97293b2b258c8e1a42e429705dd1d3e6186f4cd0d3945d884d1c6f55a1627c729bd873f4b80712e90288a5e569f2764ed3e61b962b051235483348c9a69595c8e121bc2ed1ba389761cfc95c8c34c699dc48e56974f98643ace0a25ccd3043b92ec31321073f4ad86a9142335054b89969ace1609782a7d0b1d660aac129a3bad421d68751e3282850a5240c6437c152ec325a998a19dc419295352a9784c8e1af50bd5588725e0a9786721a72b2e461cacb20b0b119415ca87111699118c89b2eccb919194460a9f3e90d1a6828b130646952462469f66a8532037c14d3598b972c2c2c63288865a5c699119dace0a9f0cd2952a86aac659721dc672ae9fa5d2a13eb909795a55661767717641858aad2a65a5e1a32cb972c8e120e33f3046292a970b36092942e7ea10abc2cab12abb3b850b341d6165d911245569532d2f2324648d119e92323a91a844a97b116688797c64177579190e0de2864688cac48a22e54bc1586fd))
(k 8 12 0xd35dcbc284b580b0c30d0188aac1dd0111a6f5d84cc05962a486a544a9ca2550d284eefd0ee1dd2b0155c8c34d760bb6286f50d044443d65680d04b547d7c19d2b2355be497a4630c86c8ca08869666f48d86a17e8d327e59cec9fa1b2f17a86897ad566c30255326fa4859a7e6f5e8c386c8e0221a8095ab504357680a1d664248762b4c4388744d86a17cc6c5c92a256f9628b31ca7c96699166405f2c3508e92f466946b33e56a2844bc350915a50a1a92be484bd65a5545e9cb134342869262a1af913284bd410d61a6465aacbd3b861a644caf56701918a9434b30889267d928a15a9254258af91233e4ee11eb59f8bd2644c9bc8759c05a70b))
(k 0 0 0x0)))))))))
(br 124
(br 91
(br 130
(br 122
(k 9 15 0x236122858613a3ea3e4b1b21644c92a13237587f28c910ee4f9cca98d91b24b0b8190324b0b10930d4262c6d8f370d39f94e84857d1c4ed5c4ecfe4a12596a72d309d92884a4a4f9bbae1616b9fc75210bb17e69dae7f2581b5c2d41be82a4c961644ca0a8a44d23474d39ca429924325125505454e6264e56191ad5d6242a8aa430ce45f8b3698429b4a908f39a7cb3a7a641cca95f99223c909f50d2cda6a729aa884f9ce924754d4350a4054d54552184a31de72b58d9131a6a50de9d2ba9593e256c533922524cb07f3ec4da69917e6492b32da6a713e6494d5263ab50d3958b18e9932581cbc25cbb2e842d067d1065dad69a1625493ac338a4a24abb1772b90885a56af10a30c9b5352f3f12585b1c2464abb8484bebb2127e5293b41242a0ad43893da6c241774d4f6c650d3d8493a9fc96064a52d44d3728e5d96164c96371f25a4b423f2d85cfd46064a3ca196c2c2a65acb639434fc4ae7a2474346c244ae9a11258a964b2d5d895a7c4de5a4b6574d27f25121629611535164cbdd64dd2106f325d665cbc2d47d294bbb1847906bb9f8d74ec960624462a8c5098a7f1455265e9b823d63494bd37b79cca19219b8c992c0c5f87d6494f4953763aa419325a692b868278ff2b1873f29253ea32f4de3a8524a2865a4b6461cc8737aee3717)
(br 107
(k 9 13 0x929a35b47d171093b8ab9fc4c5593f8995745513959234dc932acbda0c4c8fa3f5a2316127310197a3e0fb2d4e64a95d8e16af14348e0e2c6ab9dc224a1a48d1abcae3e1432d0a5284fe37d8e2e4944952141c1c9283f8a14796caba1c5d1348e7ebb03ec9442b44bb9fa4622a9ccae2e4ad2f425154e43e8e26483ec953b3f899214e49d121a3859a094753e727d4349694f28ea7a76730124a84892a965a8ab4616d321a8089f0be3fcfd4e4fc3fb161225b4717e2727d4fd5c4c9226294a4ecfe4a27f410712767f2515e2bcd3979414967f398992d0d32fc6f4f8af3bc948084293b2192cbc9c932316122ce4b378584fe9a9ccf495851cdc6f9788f14a4f5427f28e72c5091316730d2424fd32489214fd3a5054a13a4c91f3f62c962eeb09fc7d1325685cdc4a63e29c4ec2657492564fe3a4263e272bb8bcf54247d2127e95c749ba864de731704c93b2b38a6f096293707f1bcbb26e7a42e6f1f0a1294aba363e2be7b24e7f2b6890b176a089b2ecbfa1c7c75909276173703dcacbbaf8c50831c532bd294499a634cf69db5cfe4b03)
(br 117
(k 9 14 0x9138a9a9e839c74914696a2aa1febeb5c6d2372a8411b550a94e89946a844eace370111b8e89d42592c51324896a2cc8e9f53a2569d62c948082bc9f9cc761a27e4a4cd392669cc34a397f258d859a7caf1454252ebf9589cb145094f3d07d9c89fa1c04a184febb01584fa62c9646f70de2bf2b4793e4b442a731d5293a1ca8f584ab872d7e669fd347b91d10aa52be6d1f5cb399e84e67e325393fcdc13b33a68a19ccf44e4fe47cad8a1772d1454f94d48945091add363b3325a9e89fa28d323d5fa6cac51542448fa0a3378fe4f9c4915e8959bc7f62ce61a05962cdc8f1a6adaae224b30d3b09214e4de7da3a7c4889d4496129cfa3251e1645193ac911ebb62cfe4b170cb0fa4683eb9533370851769946c4c394bb5284d09f976db1d5a8b522ec94ed2432e4689a8219272d862f3d50847a44bd0914e91d0de915e896d04f152a244e903b093f4b6821a65fa7cc9909f64a2949d122bd1522bc6f5e9f44694a2aa9b5e8bd1645ea6c5ea14fa1dcadaaa9f37ccc12b379ca7d235962757e26c226aa3e9666f2fd7a990bf4e859aaa6f2fd7b2517e4d9674492d2742cc751e2751d50961153254e4853ead60207d37839a74a52ccacb689d3eb24898991424c9548ba4a89a94de91aec574e2a69494ca721034e93271a88aeaab3790c758b2f)
(br 132
(k 9 15 0x13a51cbb2569d9085f9cc8540ce2256f70c23dce65309d42e42489fc1925fd0e3e4accb26caac2e6e3267f033ec941fa48c6d4708a9fe371d0234e643afe36e59b91d0738da1691b94bb2ac99c0e3e46c4b9772d17681a371d0fe428e54b8b1d7d76fd9583e91b5290a28c732068db1d1a18f2310b1b7ecdc23b43206e5368a0b2d033e8c7286bb2ac89873638735fc0d1a4adfb1faa8f72566597632cbb558bb15758458ce76b72b2e071f26629487559764749f2ec81976e565c5e7aa107f8f88dcdc9b906898e64389ea152317256f72565590e4da6e8984dc74bb5895544d4948c7d1a50d4d4dc495464953f1f08d8fa6c27e3eaf12b65a262156108ac6d3e8ed366e7d5a88fa7d1d27b2b13d488973dd3e23f038ed0c8ec6c2ac9ea7c55a371db790b1571f3deba2573d476072552b449987d09f63a07619b84fa64a10a18f91795d867a4ad1d156858c3046db6064f5ee73959c45d88ea7b0327abb8f92b7bb2c4e84bb2d3e8ecde8608d4fcdc399769905dd063e1c5139f92b324b7c7446c566e7f14995a7e9bc0e362161fe37373dc689294f5431f7e8c914785d7439c0c28f5d4ec8427cbb3dd1252b464ac5)
(br 137
(k 9 15 0x9cd3c7e8af9ccdc978c72be724bd175d891a3ebb31c63a3eaf8a91f106c723ebb7ed5c48e8a53e728b8276730d34468a2a7d97b4c858d1217419788e98b390d149536c7062a1b3985abc2ad0b48b4c31592bb7887d315370c35098a272b09f64a9d18620c6728d8a4ada30b7ecfc47d3f4d9561971747d2e07947c5d1f0afc5cdf2f12564cfd7614262aec92a5e9b26e4bb2d8e4bc226aa4be1a156bd2751e912943d92f659f5a60b53148d18a5ea0c509a291406d69b11a23602cb2ac97aed5f330c5494bb14a3eb2e2e54499a7a2451d68bf49fc963e1a29113a7d0d13eb4c344fa274914989113a7d3dcac9b0851fcd38e89b64b2c2250e45cde69aee5f030d3a3863d3c244bb94d7c494fa4951eafcfe0e20747103afaecc98f8fd0ff1d23a8d1fa22b1d46d546395e3f97f011428fb4451a064e4fec59b8fd0852954e5ac744dc8746d540ef1d46863a14a94e85f8bb37d557a1fcc9146bd13937b1cfb01122808a18e901474fad10872da9b3391d4997e133554e4fac51012a4bba290124448bc480aee921bcd39cc365f1b)
(br 142
(br 97
(k 7 12 0x13713f99bdc9b863a14972ee7f0717695838996974de671f24a09f3e90ac71fe6e1fb338f840686bb13e28485639771b8391b21a9289f80ccdef5f0e59b85dcfc629a3338f8398f63796f3bc6e0e18b49404296733d27f257bc8c3dd9612b4350150ad410b434e542a53157604299cc74f8d1314ff370774f8852ec2e9cd1e20278a74a526492a14ff5f0993f82ea74b139afe3717)
(k 9 16 0x1074de362347b9773d998730e61cd768d4f62e2931b31e9ea10a2cadee3dc39c5e660e21129d2848b172727d17e990ee518bb46a9e370d07323655ce5030bf38912f14e89fa367d5ec9446c8db4d3a50d3341c2ad0af704e9bd1e2657f1b5ec0495a6697a8625a9faee0e2acbb8f9174bd1f818a32ec7329253d4e1ce6ea18d9030b20e286c6d2537c5c58d7707176494fd55c7d7ad12069ca363dd966991216c133498f9398bd8c4de362b68dc5e92c718e31e9e45d2f47c8dcdce6176819ee4b98e6f18e4ba7ec6cb5084c9fa810bb31d32a1629432a225e873341c478a3379965d8b323cb1a9ea163c6c31ccb3992e4fd3d5149ed450af78091f11f41d473f13365b1c92a0ed312b2accb8f8cb9782dcfe4b0326e1fc9b9ccee46901494174be25cdd471b68a9448e02928629a25f085508f246a7e6e8188089f40cab92ccc4e50120725afc6c4fe4b237b84fa46c713ef7080a9cb5496be18f39a7c6c40525af85a93292aeed73f83838a5cb5266d12667baac5366692c0e3e4fc91aec91b1c4858a6887d8691515f4f9463389963a14a6846a6453a16aa21692bb80c6c92865ab67d8683094267629492bea8a1602f71a23467a13f319265b1be4b0397a6c49576345255599643465cf525405ee2852d4fca69973325a999497eb44629423152ef7959452ad2b10768a4abb266cb918958c7a7bdc9fa8e53e47070bd2aa7d6888ab1cd15098b37095ad58a4dda23454f868bd1555e9cd1511abb80cbe36af))
(k 9 18 0x1f58e18f378d92b7b8bb282cb83a8418e7d8586393e5a9f49d1763b9528d8dc040faa98d85dc1cafc6c80a7438af66646d2b5ac349189baf636d1089236a15a8285eec94ac5787f8da7d8a202b503797e9f19c8f8858b9fe364cc4ec6d8e325017b92c8098a6109f8fa2e4cd1f45def3d05931e2ee53e8f72022368bce61a575392368bbc64a9ea74e548813f339186f0e6618dc1c3f8cb524c21969f9e9cb1f23e404e58dbdc23ce64185b20cfe3dcc7196972168d9fcbb175285494285236579764b84bce61a25cfa2368f92347e7a5d2728dc3542c5031c6cf72161a4ac5853f1f43428c95013ead4809250518585c4fa518da7c86a4a9109cc6e1a92b248dcac998f745e730125895c7c8fa46f79e9ca9d26e8d9334b431cbb96a672512d3b8d128501244df1b83896a722464b1b24a1369f9ec8dee5843eb1c9ea14b09256390a6313db093d4288f2858e5d8b81754225da29f14268a446293d50aee3ea5ac8396373724214a4eb1cbb918af1a250a7c57c04bb8dc1c21b398d8d11a33d91bdc4e92b6882c98e7d1398da662fd3325e569d80865bdcbb9e91b4ac509122c4fab586c5e8ac3)))))))
(br 95
(br 122
(k 9 15 0x2c6619294b69b0b22e2ae2612d44e2e4cc2e7ea3086c5ca1c8ca35594126496a524ca8c849ae35c58d2eada084bab456ad65b4d1415693a51c96172716a6582d66f0913e6bc542d69a0ee59c944696b4d4cc9e16d323e5064e9b9372631f0554fb4d488a0cfd5a6bca44266e0daada096b27056d04de3e963575554c93e5acbc49e8235e6f258594307d2d5a615a8d15a91398ad264ff2f16a45d1a11a489655a27c89a44698fe99216973ecdd97032128594744c4b515a1a4b23778a92530b44d039f8495cb150993e8970e6915693a46c2449643030778494d8aa522664b0b1613e94262c4e6e44c4550344d424e9bc5693b2523a8a915a68408b2a323e52b5152495214760616a6734e2a99978c14fc8e8fad329aa71438a856a0361859612b62741080a3cc6948e50c71da6880a0532b50ad478ab488ab4753a5a456d04b54cc964eeb13a2449d609150e731568408e6478fe9d92849d3f4892747d7c1f62a2446d1f453a128d98d5421273468568fa734892737a6881ad45a90358952e516a54ab428498942a746884a8492ac4fa2aa7d2aaa756a4652284910faa920240dca9d12f57e061f566ad4385b09121d424e86b2cd5a549fc93a8c4092d4888ea5a9d2929694515b4928a449690d4687d48a7c9a0fa91394ad948a4c9c3ecc5250b19289d2b4b1a4cb51e738b91d2028ec9c698b3338ad3fc8c19ca34fa022a55a8ecdc21a7d2b5521de4fcdd2f8a8a6cdc2b56b2f81d55331b)
(br 98
(k 8 15 0xf740c49c6c5ea8cfb1308b9332709bc9cb63bcc1b1a5cafc0e5649ca326f03858a3072a35472923a27e2b1713e998d8275ca4fc6c8189d2864f2b15f8198c4de563be3729398e542c6489d72c6d0f092563f6160978b8674ccaca6c2e4e2855b7b8a6a84474fe9915f283173f90e788fd11f95d348739a7636c3117958e6112ab44c24e7755c5d4657c9915a4c93b2542e06d722a45440e3a8a98c4bca56a23aa12758614156c548191b4be2b1d4c8217419390b818c922681b5de29d23a2828f0c67f5692740dae99928a324681cfc91bdc57e3625e56ef11257cab246874e91d4b8874a4949cc94a8cab4691d4ccde12eb)
(br 114
(k 8 13 0x126b111148af440e564248bb0e3675a742349d8484ec248d99717b088ba44a923a9d1d6bd8895f474a97e9171038bb2493a068bad48daa440d278b9318e96140c4393128c6ebe9d23a6b89175af64a7d11d81875a9c8da3e7d8a89390346e631d35e2e08dcc6be57434d973d8b9c42066d0db318ba4e32e3e4de374d12721e36fd84a842ae060f62fd24a70b31eebf258d9254ac37aae2e2572711748917938a3acd0e28e8745ce71b2820c72b10e21e6ecb24eabaf8cb4de2f0384856ce7172229292984c0dae1962632753a4b111223e94f15246157239bc25d6ad17a558ab8b88713a56c5c47af6360a949e369d619ae22a92c0c88c9c2449d92c8caf90e27498a34915ec6dd701)
(br 90
(k 8 10 0x41c3434ca341c948a90392ab432e068dc74476c6898d30a34fc6e2a2b51d09f28ebf258190d4964e13781b2c8192593cac45e3a2850d4953e2855b1b39c2421b4d85898a1b4d1014e9014cc964e4948bb2dee13a508774cc7423e2e4cc0445ce69f8db0c8aa4a869252369594591c353e30499133552073127e5364f0d113258e9154942252e4798c3ca655a21a928818e98c0e6a744af423e4a4952f8ea6602eb)
(k 9 15 0x1429147481b5c86a3a89a1345048c4d1d35d4315091424959f66244d092132b475421d6a90c98995f30c9980c9c34d1b8991b619d62ac998e9961a12748c5c871444ae4e10f2707393b26375f0738d9d7232562c58634d276b8eb3190e55cb47591d8dbc46b8489af5f24e81a651d3e89f3c4439569144bf64a9d11d8d8d71331d818a721a99758912a4849cc46de23c43daa62684bdc598afa2e2cd56917b8f12be78acc6310e48994438996b8b348914fe2bf2b2568dc5ce72712b2830b2acda2ad0b5988faacb38e91f0cb8f92b2ae7f558989bd5448d7e120ff5f1270b6bc0c4787b489271f4a70b348914a3c250e245560fe4325e9bc0c4be068dbc485961535e22a66b0f2b3a0c9d32eb928992366f47c496168da3ea911b4cacc46d32265671d1223e8cb1f52e122ab25ecb81a3713037c5cfe42e06d708198e220c699235424b94126438acd230914d488fa48d274dd4e286a0c9ca6a832f086548c625d67374c885d0d2b132598c73784bae2aad07d89899133036b886a65d61d6444fb3112b324a93c62648911265d70da288bcf4a4c3423e370110346d5a45c8bc6e031d10328c2b6831b488fb130ad3e8738ba061f4a969b5c8083ecdd4e2b448c0682eb8a82367f34ca33ec4c8d89fc6e063dcd32563dd57038987bda5412ad0b28e8596355c7c8d90d95871559be4e912162a49d3993f274a0a6f0b81840d324e9bda6d70a94487f28d320cb011c4a0a253a27ead1ae712247d4889d15a6b90e99131a0aaa891327db090127c3f946992024064e2253781a742ad1228cfa9137bae4abd)))))
(br 105
(br 122
(k 8 12 0x43c2c92a125189d90c6c3ea7f1324281892d3e16d7115435039ea421ac9ca4a7d43491895c96be86a9c0fb3957a844f68e4e44e8fb25a0925afa3e27270b58d87d286061431d2462614286c6d032a235993132884354e18d6b1b1825a92b50c0c549423949f5ac2e9a11aa71254794ea52848684b54a5947842c7542b59482ce1689a06a521681a7431e2642d0344e827d22685a0725236a7438a150460ac31b0968d99643c0c3f87d11d42a84ce1d68f48c4c3fa561ca878187d27566504a34fc2d332f)
(br 114
(k 8 12 0x41c3f53a51c6c2743ca94b59798cbd23614acb8391b3ae5e872364fc7f758b52a49789e9e50ea565c5c489d6478914242665eeb5985e93b2f4844750a4eac5ae45c4ea1c8b927a0cf4858793263a57827d7a4cc2dae17b151670b45dd72f17a4e8d749d33213ec9435c4be2aeb23690c266e35c91a43098385191b58cdc8ecbc84a5a8ec1e92043a9e5f1b25f031ae4bcc632d0f070e24289321e5e0eb9b8a353dbcfe1ccbb32c58bad3f1798897c9d0922a4be3b031093d8d7295764851d65c1c4292632d0e3ae7e35c4dd0aeb1cd233f8eb4fc5e7aa11429e8928a190c1c41d43275786f23dd60fa9d272a10a92649d48e0e2ee2f3d28c2ed7a4ec85af01)
(br 90
(k 8 15 0x42d06d10f72c62f3120e80abc8b84fc5e623de02eb1075d8a129ad193c244193e95a2615f2f44da280c545e8eb32e2e0bd839f6021f426f2f3dd133193244d318ba944793e44e5eeb2aa44cc655483c0532af5082947d8bac48b90757cbc1f51b1368c741292f51741a95a23ad13484a69135ed544bdd652cc5121a32f3dd1e3dc2c53a64c4c89946193134e93e510eb4f92f3dcc74d13e8992f27dd71711347af4fb2513a6497a325398b864c9d1724f4d1ce1213a8924e7ba9c7ba3c4952b4e4b23de033f27dd61394062658c9c2863a4fcbd5f0d)
(br 82
(k 8 14 0x10646d3efd10744ebe5e87f20d328bc742c88ba068327c4793e6198842a0c42b5c5ea2e9f17a43966220bd21d1e5917a31a0c3c86b21c794292f378872cb5d82236819ae9f13f1721d632522241c85cbcf71ee29e5f1146c35cbbac8fb137e878cb444e8218c8327cbb9892f44de2fd0bb4bc5dc4e6245ca08bb3ad0e3ccbc75bdca0c4d221d6959772f28f133de22bd92a249787d8991714e4393210ed78bcbe7a4cc8994e84d7c4265a75ca47ba26ab0c7899ee0fa759fe5e9913144cf706b9ccf4fe27a4b08526f399e98d3f178e81f65e89cc45da2a89cf5faa110a554b335c760fe42accd78b93d3dc41a4a46e0e6f9689ec5c9f09bc2d2b97a261f5179eb5e2a236a3097af92d9488325c8d8bac448a524c97a2047d1fe2f2f0ab3f9174182ae727f5083f92f5f0ff373ec4e3ad1)
(k 9 15 0x43c4c37b5c13e992067d195421770912243c4da3450438fb1335d43151695547f27cfa44dae13f0944c4ac9f84b45621ef0910e11d4c9fcfb1307d89b5d428523a28448a3a7d899ae3ac8907bc04afc4cc64050e7d15643a5e2ae462acebafa9c37a3a4fc95cbd2357e264749f75c5c3e9178e880a3aa73dc57c50cfe3a14f454fc5dd629c7d2669fc5dae858695f4bc4ad4e6f25685a3c57e562248f1dc97a1caf9f5931310143956af3ac29caf1ee899627daf92746cf11e2eb8b8f755c74af95f4e43ecb53f8b95625f3343b5c398819e291898998e8872ac2062cd04a27d6bbf64a9d07d899d60de996b8891122262e2a4fb0d1134c91749c8722e8da4ea33dc868fb134891332b468a1f499a26519ef011120e2d722459913173786bccd450d744e67553ec3428e263f5aed142917099599271414cc4d1f011d66ba2645e1a890c1868eb12775b5d13809f44f444cbd5e1467d898428f29f6bb462a45d0b4bc3ea1a6f1ee42a3c46d467bc74265a2478851fc53d566f282d123d220fe9928cfb132422ee5e156912ee260bb2d296c9d230d6892f44d1eaf09f8b93f27dee32457a441f6229f9788ba7c4e9324fcbd66eb2264e8992747db092f15f13226908ca9910347a74de41d034cc23cca1ac4f9e4fa68cf449d6627cfb2f07daa899276bf1342b5e4abd)))))
(br 120
(br 98
(k 8 14 0x41d0b0de46da2fd0d18dc3490903979ef2510b0834c6b3337e92f22ef792a9483865a7cbb918b58590b2168307968ab64eaf10b51a668d851a2455eea88a368d1a2ad5d8fd23446af4348f731ad4234f25da72d125e31a7e54d2f819ee6f4d89d139869fa4697a8316a929a28dab4285a2bb578fd495171173cab48aa4a1bd0e8baed4b1322a44c77c550d99856cbc89c356a14789bbc89a072f92856cdc3ca265dc345293a2955b258bbac42d0e15f0b4189d6489709fd36429f09790a2643aee0e49490d348d9d69d0bb89c362e27c193134ecf42759246d3f0d7bb0c2be4686851aac92a2a2361abb8f95b15e51c9499a4692aee0e4f4d124251c9606146819ec2950ebb24aeb23e3467eab898a310a3cab475a744ddd65d947150ad28d76274a375c362ed7)
(br 86
(k 9 15 0x35ceb26621dfb13079539a29497a20c23c961d6ef319e5331d2266b8eb35d318b8f746d27245315387b8638d93643c4cd76891335ca724e6b8d789b45fa46ccb2acd71033dceb5ea9c3ae721d68da3663178ea14979ee3c896d248fb5c8d89929e5f3109998c4dfa4bc9bc4c4de273111b89b463aa51ee4e475cc62622f2f3dc4c83dcbdd657c4e3ab525a938d73be664dd1f9091f1d7374365e1a227c9f98d5f1f35d2724eeb9e92f043cbd76759e44dd965d85acbdd693abc8590b2ee5f3f1a23bd274fcaacbcde292b0d05559bc6e27150aaa8e8789889b44996b843a3c81a36579371f2262ce2eeb17683a2e8195751d3f89b5eda29b1b2ac45e5eeb20e8188baeceb9786f58b5c2ecab8f9ae21a40e3ecb2ecafc6cab4393a0bba4a730d0de418bb55c7c5d8de55b5c8b134891757cf74bc8b9033ae5e57c9d1d73f89d4c29b1b2ad226b92f75c9e6245d1b40c47e073d266939d632c3ca6ceb818eb8bcbc99a3645c5d8c975aae7f131362449965bde3a06f43aec890eb438bb2bcd69913621d76759e443c4c4c88745ca1a65a2f70831ae875dac54b25)
(k 9 13 0x264ab177171323de063acc38bad63a11b44d76a57e8579ee63837cbd131137ea1d76a5242899ee1d63ae26c94e92f3dc1d71764c4e3ab592a2446e2645cf7237139884ccbc476ab138a8bb2524c8cb818c38b92f47d0313313aac756a42d1d15e43c4d15274899ae4f433c4d868525e89a95faa122610b33a1c4d98620c91899ae994286bcb412555a3717518af46e271d528f744c89c545790345d464de271d5a8a5046d0a9b9888589bf493a271514a2bcf2454b512241a95461fca32ed1b2be271d5eb44345224f9135da2a13f27d329b2369110b9f89f8db0cd74288bc74d711b2be2626c9f117afc75ee46c46e3a6ba4e89a8d93254e84e9229b12227c9175c5c5d9664d9068a8bb20cca992365d8a3274850858ebdd3617665113388b24fa144f9e5d6a715e475135d91a44cf74552244d0ad15e8af25e75820e4ed157a8c1771746d276195e7591b47d2f49c274ca9917675c5e3ab10eb0b29d8e97627e9b64c4c30d3e6489b22ec38ebdd6b0d)))
(br 100
(br 94
(k 8 12 0x27f0747c909cac723ebb1239091f51a5f1b11f4fc9fcbe4b0321a2247d92c9c928f7448f73e885037a2576202b58dcbc80a062ee0f21080a4b3f8391b97937494b58fa8d371d14628d5629e3628ca922aa75d82ed56894891b4fcc723631442c067ebb25e4bd5f8e8a2d7e4b034d91b1370303064a854db1cfb13062a4b2112f859ce4e18a80c544de4289c9606d7042bbd36214b544885113150851f52d4565e44ad60256889a6c8ad042269bc853a2635f071468711850b3751c5d8a49c2758b3722e9f27a18b179092317c6f89cfc18b179e860ce626ef13622e8aa069f15381a6cde14640d3ac59b89d27c4896a574fa9b91cbe4aeb)
(br 85
(k 7 11 0x44e3a3ad279ec5d0902462f1d1b542e511322ea33de3a4cd3f3de1a21a3acd78eccca690e28daf170da42c2542c508fa254623c27f133de3a89759134dad48089b9291726f097289fa3e6ba4ea33de1a4950926cd729a4fcef92bad8a9d1094cc49d0962a1cf54b88fc4e0649c1e51f17212929255acfc9192589887214798bbbdd618a5abadeead)
(br 139
(k 9 15 0x7330e375f237232361871baf994938b128e37251ae2071311e49a06d713723a9d2c93742bae4a27b090fe81b5c84bae2aad20692897868ad0973ec3612040c35628f0f74ba258626e2c65b3109f28e620df2f47c95d6b511d8d8b6934717594e25c7baa59647446cc7618c18e88f759f64a2347d1ee91053d363665a1c48d5f3892f23d964be6eeb23a2ee121cc244da1acfa7127f370de4f91ecb75cf542e51d64f91b3acfe46cf724aeb4e9761d69d235464c475a1c1433d2eb0c888eb9e9f52e1767ba7c6184267a8775889b0d7621cfea10f73acd69d01ae7aeb44cfa2ec98bad0e16c3898c75997451d67f61a5c6b93175a8ebe21c899af0308730e367f226439869728c3f84313c359fd421fd3a5352e1bc449743ba748d51bae6e27a872ec6b9fc3acfe9d1ee1ad769f09eaed8675a5e46c50a15d89fa85d60fe4890ab310a488758b38da7c9a49ceb2bf1b479cc728e507f23ebe9ba363613e1bd1f5f4ddd66b97857cef318a947bac50952469314b51e29c3ea2a86a5a8f97c6c23552bb4389297727212eb24b038982ed3e4b974a2a7a8d103418acc6e3b3712593a061278ea1484a357627aa6cc49f93f4f92f1d7581f48f9288d98d34234e70d12f478910e6854fc76375f0830b28f2845d92e71468975688f11f1b24eeb236c73ecb56221ca6a1a47cba8908144ad41d65dcf6be27eeb13ebb26f1b8ea1442d1b06b1fc6f5098aeb9f91f0a798d7c389072d5da3546f5)
(k 9 15 0x1df1b09fb14e5908c38dc1c61a122b6423d4e5589471f18a729ae455d646deb2f125569ca7a849cfb0907d98c1d6b2d1d6394b53154615b25394f5589033ac539315ac6e5f370f7618c74d89b2a92724f2f136a344e4a4546ba2725568ad4051518684a27250fa898f76191b4dc356a0c350c343acd730d0950c5489a1230d0986cc484c444e84ea8e6325628a127b0930c88a12eb7288d8819f4b5236a72ecbc11f49e7a851d649ce6639f61249c3e9231b86ac4869093067a92c4deb5f18a1f489a74729ea5da087ba264518a729ea5db58245ee8f10790a268acfc89bbc5a87bb0cd726d8a30d09729eb1fa9831462942e5908f5435627b8c53d627651ea394f59b8f5969768e2261de9b35ceb999f446deaa703eac5ea628b156c24589eeb59184da5c4250abb3ac72893a067d5a9152126b9d693c955a35cc31d74162c841376ba4a855692740d0d5a884a85ca47d1b40deab118af7a684da5c62aeceb0fa628c54e93349ceb569e41cc9b92884a1481c955a4356a08584a85ca46c8fa4e24e7d15a858dc2423e9b13f3ea7e4b037aac44d8ef26c8f7592b26ceb4bc4c8d92d24f0d5a875a85ca4248ea3e8db0c25e26eb62bdebe6305398684d7e3626caa49c4dccc91927afc6e4a18e4bccb8190944d278d92f0fa84bbdd7250c735d273794e10aa184c555a10975c8d1f1762ee4e4950975c4c93892c4e5e495098fc0c4de8e918aca267d24a8494ead236be11aa797c6dea0a74e8eb5489d929f49389bc55d6237071971f84a848fa124bd098d92f24a3ec7e06f57291b1d68d89cc4cdf4129a9e8fa44d0d454de77ccc5195a46ceb4ec944f50d508f73ad1b4eb0c9289bc6c569424953b233f87bccd2746d1e46cbb8f9333ad1b77c258a87))))
(br 145
(br 85
(k 8 13 0x115434e531456a033323e77abc56909628de1a32d425338faec52531435258b9012b5deeb26618b253448eccd5e3d4d715e6b9ea294af35cf22633343c7d761ca809767f14a394c543ce64e125628c528511afc5c8098a4b55aef056c5e2222ac5929e5d73d1ea3d64e6b9174dd3f758c5578af18a2655aeb77c841fe7e4fd5e47ca795f2718a316433f5d89ca4b3f05ece52256bbdd71324a24b1d8082451259c948989192ab496a3a92c057a20c889097e91192ab44d95e495d71d0af92b958af7)
(br 90
(k 8 13 0x2ecf549c9b2bc27c9b8ea2aeb2364d91557880c55d65123a0ce6b0d7277a9d632d5e3d50d0f3151018ac7536992364064e5d82570135a255e4c5017587d21a476031b11d45602eb202bb4daf48e84cc755a083d55331d628cb26c4cb0c8baee622f4af30c2bc9b4c89b5ec76021368dbbc8d8c31cd77177ac8426c359975757a4e4849fbd57627e9cbbc8aa3a0ee9b4c9012029b5ecbdd71325a92898a732d12b4cc7542475a207d4db04579d6cb11abb7a88d25c4b95e8327c5088d4daee1ab120234498c04ad968c518a80a64449363eaf63a26c21536bd264215365b2764af7)
(br 80
(k 9 16 0x41c43501999a2454c53d4bb2f1457e85dc25ea72ac4a2909629caf721a4bdea8a92b32cbb7ec4c395227a8f744c98a26fd52907454fd4847a9fb133e88687d8aab477bf441e427b962e51d6c5162405eea5998f522a304f78e9faa55391322aad1138aa94579eec56889ec543e9d70d13d5692f4554a3ddcb011ea17660c75153f54aa70fe32d5e7594535d627bc24849155692746c89c554a4753d2373762b46be63075cdcad899134261a49c428ad2ed4ab13ddfa485431766bbad8a30d0946deb2910a80933424d15693d20c63c04d7127638c73ea1231caf49da2ad8a88d45423522650f748a149ea943ea12455a2ad7e8af1de1f4c357bad1b7a886d5cfd4e422ac7848f72bda2ad35d8a13a3e86f56982237317ed048f8cb3ad5e3ac63b2cdf3320e2b5967ec25ca871d684a8a35d271ae84a3456a0232cbb3ae7aa58a8ad0ad43c34658d75d86f1fdd73d62840686bb1631b7a92151498832d4b319cd74659eb2d19635d764dccb758cb52cf5cb170eb44d0922697c762a15e93cf483899c0480c565e3ae267bc754a27c5d913569949e863ab4bb89c543bc9f4d87ba7d865da145d92b2ee7aa57e89f2bc8ea7a1b493cf475c74ce6b906c114a5683fc4cda4faedea2ecf70e6569ae44d2f5d9bc399d6ef11b3acc756889a95762eceb6b9fc9793f46cbb9089b7ba7d8a454aaa2aad22b5d3f47aa931d24ea29ea8ecf5ca99)
(br 70
(k 9 16 0xc50ad2c4c5999f47a98b0929c7e89b62b44868a92c5ea15e5d96453aa444cfa1c4b184b1d5a1bcaea269e9f58a27ac568ca429d095d9d621288b1484aec869ea13675c258a6d14ea9a9826dcac50de8494ebb278eb08362996af282162f53161253aecee25ceb2bcc10f746ceb56b15de18a2ee1a6f0c54555a4c5ca7d0a4b951556915868e52ed8b09638aabf45db15a2872367589731c2b5de4fbad9615b1539443860cf54ac511327f3d529615495a20d62f55dc5c6393f46c855161a22463ab43dc359365dc4e8ad17e8891d68993e1764dc4d8ead8a884d24555d66bc05ca1631b06b2bd524faedea2ec4197617d36c71d6938ef399dc1fc97136bb359ee9f62a644ce1a13661136569cca91016ba264b4fd43aec4d94e568d768a16aa1763ecc45d8bb4d8bb53c347b89b137135db468a1ae4889b60c346b93654d173bd0f011114065e908378fa912be4e2bcbb6b848533431763c95f3d7585dcfcaf89ab62a10e3dd37011ae7588d9bd1798ab5ca44cd73ac3988dcc54543aec6ba749f2bc1ccfa4c913226bb308f768a6d8abd)
(k 8 13 0x1132ed32d11121368586a7426d82304fa3053af50cb7a8609327d1369d80b946592d4f47d1363ec551d808cb7a913475a2a514a4262a425ca44d094d8aa8f5a08f596a1c485eb1723e8b9fa6f14a23e6d31e2a1b5ea3acf572a657644c2be1299ca4849ca4258e3adde87087849ea898ef75c5c8e9ea2bd098a8eb72a659624e8489e9a5fa852948e8bb89c55a2ad20e88a1241d093c856aeceb899ee2bcbb2267ba6ceb3189b090a26513e9a2ad15a41e7aa594844d967d1965db0c1f55aeb0819e8f2a58b89e9faa50989e53ae502be4f411578fc26162133365917242a0bbdd668ab43f5120e23cc24d15686f4243cc5d4abb438f70ad89c2c4751363b2c49d0e2b51d9088131e26bb3ad32c5)))))
(br 150
(br 90
(k 8 13 0x22e224a16193654c6c4d98697216838a12b55d25e3eaf039c5dea0baa16191f41d36bb05ec06362029b5d9254064e0fe3bc63608bb1b7a9012029b28485936d120ea98c6cb09f68a02bd5787a91545e4b4124a81304a48c19ba842257b0175cbc60880901309f57a3d5251367ad35123d54d1741f4a23d4eb8bb0542273171568dc7480907271762ee4f0915649e3685abc4bd0b778bb8fa6da2a312f8d9273d43452e9394d49577098f8d113e7d1ca49d0729858bb0bb508af25c832eda329838164bb478a349cbb41bd4419d611eeb659f46588f20d76a114d398a349c9752b462eb121a20602295a2196a1345012e8659f484b469a2bc8bd74a9101448a568c9e4a25ca9212256af93b455af7)
(k 9 15 0x12b0de61c0449c839debb468439bcc324e8e9ae35d0e8d32bf46b9d68eab431d1a45e7a49c3e8de8d1ae7597468c765f1521621c6323685b1cfa087609771f49c43c2e122c51b15e4ec7d864848d88d5dc74758588da638dcdcef0b128e9a838bbd458861bf5ee1771f23637a66455a32f20eb13debe0fa379a32f083578835dac4f79490b46c858ad8dbf48da163453397c550e3ac65b1c7a906bb24e759ee3f839cdccb638835dab41bcfe46d8e5d88765a6e41ce443b062ea511f41d1b4386321c85a36c71971f1eea68afc6cc612fa4c6d0b439be8247cf7242237494065f4d2368fa2a872368ad7e6635c36bac60a94234835d87ba94873ad97310bb1b4e241bd62ee5127474c37e91d3ad5a47d3d8a827f6b2ed2b84c7c588ef1871f43c2c959762b59615ab1a6c5dea216ad23e42e5242d0e7d30c3d4910eb9c9827d50858bacf556c5dca4452741c8498668c7c2b63e83ac4509a2f70cb8f8ad3460e2b6172920e213538f91f15b0985a1c659ea688c1262a4a7a4ad0bb6ce542284d117665cf4f706f5dac55b1752a5c57a4e3d50d0bb528d156c25210ad8a8cb529e425c8a8a13454a7aabc86a122b5a2bba9a1c4e94a5e8a568a8e3e47c68c9c9fc84295a2a3859254cc5ebac528893457a17a6f3455abb0e52b52e2943cb5c5e94a35d0956d3356a1d76435391e5d73d24a729eb211ea6893a24a892726bb454a2957aa38b884ab4958878ba9445e4a24b2780af5eeab))
(br 155
(br 90
(k 8 12 0x42e3ee51064fa031522e75c74315ca4254d2ac529d71704dc6da2bd928bd156214689ce36314a175c5e3b591314a5ea34493a0e85a068b9f64a49ca129ad141c186a18d9d7178eac42b525849070895ec9515578994a48dc5d861571f46d03056db637177a91713665c1c4e5554c97a5b62f1b8ec841321fcc65e9371d0fe4569a45532318c58bbd6362c69b07328e361ce163959613d36f58182f6430742d150bd1a25ea7c638ac6d5e3951b1cb174949ca031d0816294d4754226c2ea855a224339f6031575cbc95a720633eb06022852132d5a20c5ec04484a16287d68ab62a1154e65eeb46e3b13)
(br 85
(k 8 12 0xe531617271a22bd03929eb1f12575c5c9388aabd338f829672eb8b87295a62b2c22ef5426be424f58fa1e073d17a474d7077a3e892363aa51554894abd6890942d0315e4e97b3923e272eb8bc7475b943444f8bb5d8aa30af77925454f58f8ad818f535c142c52b444af672eb8bc8412f3340e22143179c8202a53155f3318aeb8e856d5c57ce62a49d033adea0a11064aed6c557ccc62835d12c568a8c8fc0dfb13)
(k 9 15 0xd14a49945c84a2e8527a9791b898b14bc8dc4ebe41d133ae5207f8d9d7134c8c74cc30672eb25f1b8ba945b4fa2528ba14c146a3a4046b9f48d22e405331d9791f40c31b04cb2be57bac75cbc819d7179e897abc8bbac18d5f132270908b9331b9788710b57ca432cfe9989b1c4765e14626d156c5444d1d468d7474236ab133288dcbd2735c55663134743f9aea2c250a26d0b4f48ecbc3190e31c8d8fa7f15aaf4cc4e2a27a4248dd7d0e40d1b4f5336f063898c7988d732e7a7d52bf44accb3ae2613f9cbae2e22f2b3ac4fc1c1fd5a3693ecb8494d0ad68837c5dd645dae2bd876d0eb2bcc327cba46d1415ead97897bac75c5e7aa50d72b62645e7b098a92710b46e5f31216d727b090d7af87f4cc4dfa44d09236d1226c3109759a261ca43291f44e2a44e564be364bd1375a6446cfe4ba266b897618ef1bc44a727f75c5e3ac509930d0944d034d8af49c84c0e564a54d22f032260c73e932af97c544a686a6c261625f0b44c44e7e992262269990a3ac1424c31823053fa6c5dd61829929a4389f4cd3ca3a9b092265890ec308da293fa68608e61ccc318d0b598ec5e36f516246d154269a49d1f206758eb8dcbc8fa362be0f212c4c6485150a6c25971f037a1359af875d065f1b12f8a941536130b4388ec7cb1084b2e3f3d0eb8a91b8ecbc32e127593da3907a9a5e46d078ec853218e0fe6b8dd3c4259642d8e731455363657456a7aa6c25968735c438a39f8a3242c113d97b2cde1469ece4733fbae2ee5)))
(k 9 16 0x4242ee42ad23e8ba0e84b1432c7bd363e41cf74be361f49d2f41f59675d74ad1ef4d8bcc44bcf78d8c38bc0490a5e49d098f85ecbe022ed0117649c7d80af485ab6271513644cc63de521be2e3ac15e9990c4d5a1d6c514b171ee2b6275f4e8af11249cfac310b49d5e2b47d75cbc30e2e81bde9a26c7ba9452b442ee4e908832ee267ba247b95e89889759211d681cbd1320281bdd367d5ec949385da663e2ee2e17684c7c2ee3f031255dc5e4215e758cb949153ad274cc2c2b4e54add717197039784cce493a0683404bb099144da32cc6ad89bd4898a34842be432b17675c4dde405251cb151ca928f584a430324a4054618a56c96430b1397a862a742c91e629aebd13a9fab64a4242257a52953629bdfb1393889ccd2735ceb29e65c240915dab4bd27a51a964e226ad10e51a26a5818449ae9cb1421c7f1e4b2ad75c944f54a15b25758a79e53f1bdae84c5493a6209137af64a4046bc95469090935ceb212cb24f4f9eb9440c46912bb438eb49c92c0e262354623642f58b85dc24899973349c5d9ae44d0b938bd06789ab607250832ed8a0a15dcf54a3151a17648c4d7a234bd6b8d70cb3590f0944d5b152725192128d13938c10db15424abc4d7623489ab4c181bd63e11740d2280af4848a189bf449d1780b942c71792892c5caf9591772b15eeab)))))))))
(br 97
(br 131
(br 98
(k 8 13 0xa1152c909b7b91628576d711b399162544aa26a15da3c474fb908b582921414e627f051239ea0aa120ab5458919c4485f691a5490ad486a421c4859ea0a4f52ac95d8f113d54a848db244750ab57ba7c2567e25513326664848ebdc8ec4c9520ad7458672267508564a54d74d84fc1527859292da9ec85277d8753249f0c9909378ea3ef765921242509c452a3a7ec4c1f691a0a5d9e891c261a213237ea55769712725d1e1760eb4547543230971be728ec14a28971be7246d234f85ec8d76f126e9f843cf5769cbece250494bc45296a246754b86750ce44bc74508a125e0a48d1b78a7d96af)
(br 126
(k 8 13 0x7521c3a9bc5d893c251f41842d0e5d1ee7537a54658bb24f0b41a94434ea2854a22c93aed3327e93c2d2a9714a8686597685688bb1224f9768721a754a85d9964aa5cc7025597334b845d7dee639bc1d4872652aaf14a3dcbb21c994aa7d432311b13a57c9e1a48da22a435e4a9d9e86f20c20cfb0d28aa1588af2845e94b31152528af35d3b2589bc491857bc49ca669fac5063c49129431eb6b13788fa0c3c53a589bcd738848dee5d8b157a0c2963e2ec9f91a5c27cd7388a7294af4889ed5491ce5626f4a91d2268ea36932364192e9ea942ab3f8e9338f9558d9bc28a9f2ee7b23508c746cbb2668325c46e5a4951d9f9bca2c8da305)
(k 9 15 0x8d9764c8c6a132448d37509929b07d9e2af4388ea8449cea4bcb4639094b95efb085b1d1ec915ef1588973244286f0a737d7e4af17b8a915f0b22e5489f0e27526c0e309a3aee8616260cfd2785a5c968a999a4e2a50b49d432315223e4e4a5274b8970e24fcbe22e71479944795293a857642c4b8de50c9d5efb1522168f939ee26ccb42d2e26ca911f275db252b0d0a949d5e4952d0d792c858e0f32548454860995372d0835791f275d8d115e2bd0e19485589ef0d78af47d90d474bb4051e25449d3147ac49393e24289ce52757c94938972bd630d8584fa2c47aec5892a3063a3049586a5c3063a23a854fbdd36197314047bc347ba7d52b5027a9c7da3c42a7e3623c9f4592e21448d3e57c9f8d8d727c6f9fa2c4f8bd378bd295164e89f35de214a91a7d0af711e4350a5e94a29542c71338f9924054a1226491e338e33f27a86a033337a5c4f8afa469f428c947aed3625c192a731e4a20cbb3261a31e025f050a0d8e24465b252f1f0cb41942af0c922471928933252386a0250a7d5227c0e32d555424b52986a5c203214b5391394b6468fa7eae485299fabc9ca8a8fa6e21aa13467ec715e19250d653e28aa7abca7a7e464fc4f95f4f37c6e1705)))
(br 123
(k 9 16 0x5042a5ca1fca0a7d8b230a3a46bd246a0b1552bf10d405525064eb51438b8af97caf27e6642462c76470516a2d62645d1d35e0a49d430cab586bc42a493abc54a7d6a3145793e62942734e4a98284c63a869fc86abc98a1a9f788f123a86c9c4060a86aa48e8a94fb157e13eb5324929258e84e6be7f27c4f9be1af1122509a20de9f4764a1dc3f96c6f86c150b1b26a4a935215e22ac99529230ab9bb252d1925f9f449c96aa5572513748c7b5597f017288f9ecf124a24a72d0d272a4f6bf5e84f89f3393d515571ee4604d4ea7c8f9ee82ab1565491d156d712e45a369f4cafc4f5524f84fcdd5612343aa4a523e91aacf6c90ab3f93d495372f53e1fc54afcf6f162c442866e284bd0af80b964612b254348e88e9fe47015a852c04e50b593a8626aa72d4958dc3592c112a62a2219c7b0bf6baae26495318d886a84adaac4352f3315606ba54e54bdacf71f0de274952844c5ca4faa57f1b9689b125254c545afc17e8b89a844a94227272a3a531312fe3a44d31729ed8aab122589475486289d72afe631b918489a23468a2bc9f2451d92c8c2cd228ec6c4b9361ae950e2c5292a15589f396371f82bf418b050fd3163a314b586d7cde20afd21aa92824760ac55783258a7ed0417f317287f2bd8b3723a3258af18986f1fc3166eaf0a72bc7f319053c4ee1bd053c48ea02b5394c945d7c2a4ee3f45a9fa72aa516bf8d84892f3318c5a95220d5e2acb1aa4fe324e54384158a52b24a0a0a96b94a8a66396824f5333951d828fd9693d2f538f84baa44bb1420a72aa499a723968282b152f1f0b527a98a5ae554afe2ecb)
(br 107
(k 8 12 0x12723ebb18e5dc144141e4febb9fa4efb11352bc478a4ebf17e18aab898f19990b22e9fbed8e18aab44c9fbed7642ca5216b1162f12fc96aac4e94a2ecad84ec26be7358bee4e8f02ad1f2d9392d4f455c754a11eab2fdca23ebb047cb58efb2fd7a156970bf5489555c9c505567d9e2bb62c4443562528b1296161ca5287f4aaec9b42e4627a89c548fa16f55092727418e2a1fe2ea50c74da2e85bd5924550d27e50896c2d62c704dc550d0ff179faec23d0b928a58a83cc04a6a54a52c5ca08f53a5447ac61b277db045d8bb5585d2967a25d7e31c50aee0a055a3e4f2d2fd05858294ab9fc142ed1e2764e116a913a2da9442aae7ef1033aa478a7516284ab93afe26fd)
(br 99
(k 8 12 0x8550c6cc1394fd1429d1111371b7daf4608c17288dbec7dbd53a0729c437a228992a02fb5ec8464976444c125a78a3e2e2f4e50e593a3c939ea49e1ac1445f61cab329c7a8f572a3c5294e434f51c51ec90858687da6e857aa8636324bd25a25a8f64bd409796a3deae5858a148cf17eac47e84754a7ab04fd50850b045293a8f64847af41c44c4eb0b9fbf5e3131528587dcfc9fad921424fe47d1742d1e1e4a10a8a6b3f53df62ec8bce6be8f1622f4e21be1a294a921ab17a9a21f64f8df3f47c3791d4fcdd42858d8d10919f627250a54fd3550c7dfb05)
(br 95
(k 9 16 0x8bcfceb10b3ed3a314bd558fb42d5e0c924d3a58cac5e96a1ca809935f1665ed1d174ebece6275d7270f18b88ac7d5e47dd6314b524c6296b3513a5e92b475015aabc9a867a3bae4e990e68aa8e17a5a94262c5438a4a3258af18b8b128424b475e98aaf216599251ca95a6ad421c7dd344950139af68e0b24b256599cebe21a72a4a738ba764e3d4c52f50d08bad4fe27d8b1510d85a6af122a629ea3d5623166a1ea58a2e2e20a62a1a7a9de3ea91015a98a4057a868bd2d4c58ec9d331b12d9388bc6c7889547c9d3a12d93a548ba3693a75ca47c45cfe859531b22a51d579292aeb089a3e1a4aa2a25675a651d2bd2d9290172c9d7a073a38a99b88f8bc6c4ad1d4c8ab0bda0abc78a751f2762c442a4fa50a16454b512d54b963e22aa925a5a8a972c7dd61ea86a2a95394b50b53943ebd66e2528b8baa636cb0732a4ee28e734388d9dc65a3687578cb25616e173f4b813b4189cac51d1e494a3b14cf0b21a1d53143451cfa1675f38c953a4ac868a3d069250549436be914a8a12bf2b4758a141afa929509daf952c572c6e4efd)
(k 9 14 0x434254b35a9e219df72524a256f189923156f12983c5a2508f162c4ccefd1565a8fd5085099e164345e99df6c1055c4c868ab9290d1572558cb4435623f626f185915434ada1622b3d21b59afc95f68f115435425a8a1438d1285251425ac35622d4929257ea1af189c6c3c88db15422542ed0b4aa5c4251b4aa865a2551b236872ae97828b52ac9726a938ab3ee2225d237e94c2560a2556a13e4150d3f4ee43a55431b4c82566a2ad2b3ee4e0bb4acb5fa5312a5a87e9dc8750c6d8244c4458a4457aab12742d620bb4a94afd5090b0754aa16fd4b8a5494fd55cb45d85da1c977ea370512e12b1b4964efb4792d2d454cc631462c153f370fd50a0a7289f13eab272a993ea162a1c72905434e585886a54e55489513d4a9cb2d143057e93355c4fcdc4f4e52ed048e86f959330e33d4fc158a9765c7c4c4f54355214264858c34e53d5f6716093f1e24b992a92f8bd39505095294aea9a9ea4ae5648a57888508118d2a274584e2e592cf4b17dc9d1e3ed2750c559274fdf68f09d8697a72c4448c7ad055613aab10d4aaed922947ac84957db0478895485922648582c6cfe20ac523c559f69185a95f64a0a78b151ebb3ac1ca528fb5eaee86548919f6649e2bb62c447d8a114264a550a3c4fb0bd9b8bd7da1642314fb15262a129907f4a90b3c88ec94f564886aa5428582c6c548508a182aa51614ac54b87ab249ea1b0575b2d3f17))))))
(br 85
(br 139
(br 101
(k 7 9 0x21c8d2a4c51217a85fab6124ee5a18b09152504c962bd666a308f46862c24a0a0a64bd53e2445695246bd57f031de50505628e548847aa4a093b4760ac523a96bbd4af71ca21a9539427e12c543837a9c8ebbd4ad3)
(br 96
(k 8 12 0x4894a1e4872c4be378b5294b11c51f271d652a42435278990e7f0a152b4caf850a1a6f1fc8f938b3434a16988f2828724aa562bdc648c59c8ad8484b523a2c34568bd2b64f2508793947154884896a28c96a3d5b2505aa8aa396a470d17628e72c5758ad2ec15b4193c94344c52b5471511e1d693ab5472d5284e94a5698a47a5c648c949d2d47bac44d21a08a596aeca08bb96a8deaef17649c93a2aad1254064ee5488a19214b6aebb21662c0c47891d0c8f3f864a3c915d88151c9deabf)
(br 136
(k 8 11 0x1d6ef12d5d992122b15fc9c4f59228d7621293b24849ae3addebb212bf56c545191e2ecc934c2557f274883bd2abb7583254626696a3d7693a55af0d12a80846b5d5a27ca324a8f6488d28c40d1a2447f93ab57ee51463951e2fc28dde28d7e5051f13488339469f08742895272d151bbdd629c5688751bbc7ba3d4a22cbb214672b2899334b57693a3daebd10a3394647846c54568bb46cf6122b49289eab5dea31ee8f5285f8e5425153c51ebb34c4f9ca459278682167b334552746a8daec5)
(k 9 14 0xa5142295a2415370a169bbc49992d71a2a562c7449c939a6d7648d113ed35a882869bc5deeb0a925592d762c34105435a6d7648a50be57e3e4fb5d8a9d18a4048ab4493a55220ef3c50ac511f4fa55d64054abd1ca3954a0de8ea94b511e5eb964e22ac935e16047bdd7a3c52d5da44869167b8649a31f96badde1e2f7146459237bbac78a9447823e7f1321d1622c871e28f5d8851a4649c546d76290d1a264c544557649d7a24ee524e4252691c557e9109f51851bbe425d843ccc98c0d2764822e46bb40c91c9d7ef504dd7f159f92713f49b148e93f8ab254623cbf48d76d71154a8c53bd4624ed724eef9ea9686ad1a212a9f29cd70d353a95761eea517669b5d8a40cf749c2ae9d81a4ef5176d75f8a727cbf18a0c93150eef758ef2823aca578b151629c49d22bf5d94c32448bed4e6ba16116d76299c6b8f521cd72957617ef5296061fcef2fe4f435685e8a9648f162b5c89872a457f2712d3264e49d0e0e54b593277a8a927ec50e54b6b3276baec2b4bd4894141456afdea52c0c5a9591caa90a9a565aef5d8ad10585a7c2565aef649414158aeb0912957a5048728278a958af747847af423e821bd0e504f152b1415ac97a864c2cd375a7c4748ea95a229454dd652cb57624e9115a68bac5a9eea55e8a98ada091d4e66eeb28278a958aef1de396262b437af64e2b44e95a9f7aafc3244e95abf9390d549a64e52717e9312a5693ac9272a562b5d4725))))
(br 123
(br 145
(k 7 10 0x315012025f86ba751d62889bbcbf26278b155b251ca56957628ad1573f90ec59280f71d628b356c961280b04405920858ec048e8a96bc957a0f66097f01153257281fcef52c74e51df255683dc743dcf4a28adabc958b1111f2ce4a24aad27aa160850c4d2711f92942af5f8496728e9824250e5312e3f8de47c9f4d8ef47d09439ed8afd)
(br 175
(k 8 13 0x2fc4cc441ddae5fbf45f9163fab4629922fca0b1462848c9d7ead92892c250d10d64c7c92c4d8249d1f1a7137e81fd8b250c52fe4a98c4c405254357a62ccc2f4c9569666294e2457f2717a12e4fccd8a4cc7e227b23a17e49d8afd18a2b57f258489f21c64b5caf1e264c7c64a727ea4b278692518a315ae57ccc4258a2fe6286a4b2717a4a8fd2958a315331f8885688b8689942499a2d8b1108b34d41629415fbf4569ae394d75fc9626a3084c3425d371d27a3164a80a1aaf998c54950d4c45698a5296a2b4c51227f2fe071d0b5314a58e89b24a874b55a31593098f89993d034044ce1ac907ed753398992e50b5a8886afd014968a40c7799c7626cb)
(k 9 15 0x4750d26a4364e77ab44aa1a47453c9cef56af449e1a26456bc54189b1444dca4255a47602139a0c4d096291d4ac3d91f2786b04578a518a86abe3a3153715f2b12d7790562c7e123950d31626cb035cdec58e896b5e1a1429898262a649886f62d0626294ad0932954256b049384de3aaf2829bb5cde4754ac584bf4255226b95e528ad35dfa40531728af23ed7629211314753284cdc2a69e57ccc479de57c9c8488ec258a15a99788c5a0c7cae2631315f332028698b271fa1fad76287eb16131f43c445690d2b59247d412b4a0a0a996284053652a3c28d3a728d74b4779aef156afc27cad2fd463bc93101245a6939bc80a951ebd04fab4a340e6e4e5031472182913a08af102d7295e2c59292d3944fab472b24808a93bc5052d3d94661929254dd4ebd06baa68235de21e32524a9ed04c24f44fab51d848778fe5f91b375046ba7d32c5888ad1ae8fc950d16f4263a9284fc45252564fc266e42511a091d102584c254c7e0ac57e88f2848eb144451d496022fc929655a24a5aab63e5095728d8b371ca4450962d05821ca7ea44a521a3fabc3c5418f9de25b351ca62c455e3bc8f25a80abd4a571ca1e37b568c677877ab4e523efd4887ea8480a1ab51fa9528295b155e25a80c7469c4d1f529bc505053c63e3f4d32790977a1d973b)))
(br 107
(k 9 14 0x1a30d0afc9e1afb21a2bcbbcfd8a4ec4c4358b1f0bb0a39fb15f68f87dc9c68c7e1a1cb27045d043db467ec589868bae1647c5fbec5d94e176951e5a32306497f1549df63263e23e4f97eeb23e5faee470942e86ad082a26a515e19e3e86a55762a52721293c342a5d63ae4e9d5f93f22682a3e5fbac2473f2f8de425274857ebb13ed3628bd3242f4e234d93131a70b0c92c4bf86886d7e262c4bf1a2bd85c9d1e18b1342c4846491e91c4e7e0919e9ec59a1c9f8f8f149d7eeb0b11f6719a845a648f6283d91347d7e4ebb56862cdc20aa0b16a6afc4c8aa1a15b13a9864c34568c986c4ebf272be13e56afc56b24e2435524e454de30d1dc64a7d8b1f51c945f8c55785e98aaf246bb42e9e216506268f18a68abc146c55795c15a62a6462a8d7e064ab66a92a1b1347d7e4e1225193ead146c50bb2bd7a1124a91aaf6298427e4a12ead23a9ea358b0915a5f84a97ebb0ee4fa8d8a99043ab4c5212955d95e0872366ec551b463f1127e4148f578851bc8f69927047a050a84cfd8a57caf5d822e6b3f09aa123ba8ebf275f83393ed30a0b14d15797f2785821c7968a12345e227e0ac524a415a241478a0a676297eaf03449f9b9e3111e2a562a8c8486f4945197e4aa645698a4ab45e21a284d4e5a284d1037ced2d68a128982aee3efd)
(br 119
(k 9 16 0x1113f412f2d88a2aa522af512e18b11304fd1212552ecb698a75dc244a9a27e9823058a0d14262357479212128acdd5765abc5188a8fd23ca332e3a314c132e1353182479973b578529ea8487a98a4aa3d5e975d8688155a33951c54648a1a1d83091a3110c19bcedd71f014b434bab4fd8e95e444439ec7e84aa5c878a843c56decb6988aa4a43429d7a25d8a5fc5686ad21ac110e14e455a3673d83054e68d9e871175c8c424c14b9093d48751858d5c21e3e9ba8c2350d1ea5a94b2dabb2d5e2ce870ad62a5c5063e2b4a3968bd3264b571154948d568ad4e52551cddd70b276af895d7d4f2463f6776f698a2c45397587b2168f28c7591f2510d3152e53bf67e34c772aa1472578a83770889fa92bc43c54b3b5d92528264ce5d6295a65721a8a8d32ee4a34c29d4abb7e9314ae224351117669c95935fabc4c0de64c961a8882d54116b2d608d17ec5453837a8d6b0d18a53851a94af21da311b3909344bb09721ca6ad0ad314a6c11113054e4b4d3928bb324c5849ec454fda0892a1e5a8f10d5a9116891d244478eea52bc529bc5698a879291d1a2ad2ee12a3ac85d9ec649d6494fd324f55da3c5e9fa2d55a9ca8c13b3951bc6264944965b0d1a64b51e10ec5324bf18a64a5c96aed5a2d50d6088695ac13142565abb7ec244b9092bd2121ab12b85694c62c24a712d56b450f119d8adb1486c4486bf4609a22d89934443ab486b05d743075af4c91d6c1538c5304d34c9ee4727)
(br 143
(k 9 17 0xbb1325693760c0caf9023789564c9c40e6e454f507b23ebe42d533255937c964e9126e84893bd489a6e4351d2ab15822b484a56221dc28d13372772792bac609922cd5a3f4c1192ad15a84b2e0617b1118ac11f6ad758a93144258b1130484bf44d606ad5da1c4492a3457a0694ecd44e92a6f1e2a56284aafc49ca95d96a1d51d141a992c4e50e6896a8ea058a49d7a1a2bd3154a8f13e5f852c9d7a27c27d3a4a9bc8ea958aa392886a4a49da2bd05fc251a1a3390d19bc747712a4e90946a7d46c5888a513e19e124ca54849094953a2ab254252abf10509537ac64abd0ce518829c493bc64a55491897829c49394a91a8612c527691aee246910ce5191f1d24a4a8f12ee0b595e89d25482a7c5092a6720a8f13ea362b45fa2445e96b0d09b5abd4918fd52a8410e8f28d4a5ab4428c9ea3d4a0ee8306da0a3c9ca1d424acbb204849dd1ac56090d484fd09f9bc544bc74247157e884a7d8a18a7ec244684093d8b1d9b8d120a868d17ea541853e52a128eb152f330b529452bf49593ec584d5d96af)
(k 9 15 0x84d5e26a30c13f5423f58a14262bf616af044c9616314849438aab45698ac191bac24532568c12b44cbd456c26861ea9d3151122a908c592a22ad15a729ea24aeb62b04fd3382b68292bd4608ada0844b164aeb1114689f56c25462b4e5043c2d5b090338fe875691af565c0c25576688a12f4d10a644ccec57e8bd16a58c2c5d98a5ec4cfd0bd31627114792523a86a4ad116a21b394052a255592945292b1168af424a86d66164fd5389a3ac55185acb47aa1afb22627b414b54a42d135ab44485137287ec4d4aa109cc4e82918a37db1582113456827d94391b049194e48e12fd09181a2628c8f44a1a28c44cdcc985c948a8f584a1a29c62c26ae1227b103204c9489353ed5e8f26a408fb13b0964a8e4a4253548dfa2f47590d57a649898b0929e235f15a3ad8a4250b7aa1a1228f12247a24519d70d1224785e95a47435475f12216647c0515435d618a86a8c72a3e275313a628a4a8236a455b0b928672064950da9a1691a45fa6f0af8698a5e90354dca2f447c3480a4a47b94c58883acbb92d4c75acc7288f92c0d5a11ae5109368e5819033ad66ad212c56090b44c2b6172529d097ea1d7f27))))))
(br 79
(br 139
(br 107
(k 8 13 0x5ea2c5e98b031523ed055eb1c6489eb2481bed7a192bd628b124aa8a7b2f6988b0c524abd7dc0c5e96282b1e0e8518e34d7e27e5f9a7251257d92569b949ca7e81c157a142829035fa2c4864a1428b97b4d8a9917e4950531421662d753f92afe0675858b24f12170509dcfd0392afc4465a40e4afb63a3c11578b1437a6ec911a26e7da858a1f72f648a924af125ea1c557f3f459251e2c511549642c9098a6e92d0d16bf818bd25ec975896aa472d454326e7dc2c4de161bd377897e4fd3727f257d9ac286fb90937216c918af197850e7f155fa2d8ead07da34a96388a87da7f433fab41c5167da3427e7156aa5924fc56c0c4fd5b1520615b159fa349292d15a46cfdea2767dcfdcaa95f859cec59bac5897efb69820d926990322a81cfd7e8b1924fd7e5bda73b27e4e5032833f2964a1933f90bed8aa3)
(br 117
(k 8 13 0x92bbc2d4f185acc7a931236f5496162d442bd5de42c4bbbd5ac910633878cc491c3445952fb8d90b1e2ef599052550b12d4c5e2ef51af4469927d9111124a942395f72f4c8469bc5a9ca4451afb478a512e951a23ed2a8d0e244aa41a24aad65a2949578bbd46bb10d4944c50da2a2419e8a97b457a1a2509254352ab51a24aaf458a5e4960ab38d82556a5ed25310fb1f57a2233b20b474bd5759c9532139494ee4c4fa4352ab51314f4be778853b9064364a25f2d4f47dc944ec389233f9cc352abd25a4b52a2d662344959e81f57a5a92b3b86819252966ff3b0671befe778ef471392157a5296b5792acd46d321a7aa0a41423e7a98bd6be2144b5513c94a68a5d5a2947ab2410a3ebd592b11165099214a4acb52ead779212c4929ca4c5eac921b0554905435a6cb)
(br 122
(k 9 14 0x153030bf858fb54b1c77842b2552bb097a2d035f84a91eb55da642028f25a81acd9215c730c59dd5c485154b4e2c72169d885c0c9da171508d64aa4bf3f5f87d8955aaec42cbac924240d63859de1027d54afe4aa32064cc3ee5f032164ee06a364896cec1e4718a952454a94592f3f1161474185931495f7035f8508bf25ca5a0a5a50ca964ceca1a2c4565e40d7e42450c566e2fc458e72f96c2c9092d455034864afb63ab4548ef544a92c55a2b48aa9a8ea14a35990528c21d0a51b258a08b56cdc428a354937454a922c54a8d5ac918a0fac92855305152429152c425c855a2a4c551bed8e1474d47412a5ad7cef47cb412525a3c8ea1492a3a99afc142930586933231254b60a908469dce63248d43bed76234c525a954045d916399c41b55325064aa58e404a110f030e23aaa516234ef11ea939ab491957438629314692c6291a875da645d8a93982fa350b314a99da8d7f1b11610e90b157611aad18abb0c756cb52e405430c740e16b112e46aa44ec91a42875db160a18b3b054a5e7628c9743ccc23a85588ad1deb1458ad315460fab128d531b0875898b032be9189748e9e18b2318a979d8afa34c543aed9211a54cec91a4296aec4555a0813ecb552c708f5493b21d771b15a2055224b4311b3164c0d7ecb)
(k 9 16 0x50aecbf2c459881c1482c6d255fa7446c819a6cb1a7255fb947791a3790d345e2146b31de8f64838a4aa328e995f87d43482946d124a8dacda6bd196919a60d3444faa332cad968bd0274dea362bc4214fb8da061f70397962216ad31546c90b13dd1e34546b52366591b58d46d39283ec46cb55ac7142bb1424b55a54b2c65b4dca4544bd053dcd35ec94285773d2067b8929bcfb63a3c24ac73e8bb448bb2f52a22b0b6888ad241f65b3112b3d0fa574f159c95a61a7111e29c96d4f623152c29cc143460a649e32562a8c315464b462c158e18a6f48c21d1a62c1450cb5764c48aa84495627d0a3ae9159eb15a6cb27a31c3eda30b11b3f8fb3c546c58a8c718e1e6068db24f192812f0b51b2c989251cc92a8e16c796ab676105599431b28c64ab428d76142c9658649e29bb1c51b2d5a8d12d5d885292ad2c4a38d88db25eeef034a8c612859228ccb82b14989495088db44c5518929f421562a131596d38ea94688bf34dca3462a2da5da345da5410ab39bb460a4545fa6f1d0999bc158a28cd310b23868c71cac92d49194a48dca4744acb50d5aaec3249759886c8d76c58393d17ee51768a829576c91764694ad39eb162225cb516ac522a42e5a3951591b1c8e8b58693d6289ec462ac91035a89740d8a1379da5d0346dca0738da84459033c8e7118aafd5a13d3eb4cbb13b21da70d10b040afe7ad350b948593d69a945f9ca24664c54e54390b52ab425ca3648c9192875db159709))))
(br 145
(br 101
(k 8 13 0x848f577ab4829fa42482a958a2c5de8b10d116874855a1e250bf48b5887aab448ac5de3d4fd2a47a91543a2d7f1b23e314649231d0a17e9163f54ea521a19250c358a7ec260ebb04ca4a7d7a87aafc52ac5ded3042a355a2ed21628ad72862c14918e8c522a21d2ead8483e8fd50ac4509a646a1c628d1404fa42c8750c154ac702360a729faa1242ad25e9088d82b166e212bb0c53094172d5c4a98a0e243b14fd5089ec44fd4751a315571a31582cce3e434439331507ea8490a366f1b10d4a915528531f58a2727d265ead37790d314629faa12828d29f051ca2848d62846a1dfa82ccc235ca82a1643505628c51a2952c4929a3057ed5e0eaf20a8aa4a24b05456ae2948aa4a2bc974c9a2ad22a84b963e0bf54962f522aa508aabd0e1a3673388ab448b4bab5deeb)
(br 131
(k 8 14 0xbd35c4741fc718ec1592116a50fe255053389e9b5e8870b55ea6c1cac943a420c92d50a78cee0a7f25a86a3a828ad2d58a689cd671b1924757a21d1d26d66152bd0a59ea3a92b15aef71de7e90908b4b942fd12ed128a688a17ed5c4ed1ba090d496aead628b511aa91fa55e8af15eabc2aa8eaf45697ae517a8eb1642106ad3151b1927b15a5e8c557a2c3f4e5508a4ab4c546a6dee1256bc2c35e1aa91cafd5887b272a2abc7e9012853662c741c65a3ee72d782b1c428e50e546af4e2314fd4c93d4b4a9314fd17a9e9fa85528394fd3143151abda29c47e850bf68a99578c9142316421a292d7e0b1b8e91d0a1aa2712652b0d1624abf612bb)
(br 126
(k 7 11 0x414ad4f47b90563c94339de496ae26aaab4463c347bc963646cd13152518a95a7a92bdc33a36efa2abc142468f32f639ee142f70fa46d5a3c64a53b1d4b3118a4152f688d31a6b17788dcdd2563931237255f931495ef1d17622cd310539c6cbb5f92524b1f0ad314e5416168dcdd8e15b3149439afc4ad66d113b4aeae2fe8617f253db15ef09)
(k 9 16 0x6997b371a223b2f5ea9c6291d16b255ebdc5e94a2843257a9b20aa78eb1c5f9764e85f9f434ca95fc95017287b8d73dd0ec92ec80b1d4a4741933d475eea535d8a236ef31c69bdc34dde26d8f311de5398e4045f8f3257bc74b7aceaba3e1f4d129dde0a992afc92b4deeeb07f759ee494d169b5d7a11d59b24c723ebb0d36b884bdd665db14344d31a253badde24297a6cc563880a4b1d0929f5a6eb7b83cb1c72bacf71d64d84dcce4a4cd1568b4daebd42c44858d3848d79e8bd17757212c7038cfdd6d7828639a65dc249f8274f56baa4d3abbad7e0d36b869a86bd75838966574fad33163b0518b097b85db942bceb254bf8f88abadde24aeb24ad3395ae47435da7257baf45f8d36b91d345eec588850c2d0d1a67bcc47b98e69b5c7b98e0929f44696b015e98af7ad8f7959771d10b69bd45097620292c144fd52f52af155f9153bc54a2abf2024960af723a828d392b5d7aeb978f53ac1528aa2dea8ecdc4c57a23abd5386297ef51625fc766eef13a5e909868589f43ea428d10d4d8d13e98b0515ea12fe3ac718a3ad7a2fcbd3163af78da644bd8a216671d72f5e90d17aaf0ce4dd5e1931d3d54f1b03caf54eeb7785ec744f51d4957a629a31111d4958b097b8425924fd8a971f6ab846b14bd97abc62a4a688c924ac584bdc4bd1a24a7d64badae35c8b09984bdc22d520b5ab8a93bd4ef5424e71b06746dde44509495ee50d256b8ab8ce8b2d445aa445c565eeb5f9314748aa3b111625f9ef250d724b093d916426175703247984c2cfb6b8f74d8264e5236130b3ecf73991d1ef0945d0c4753685cbc3254a215154591524297b2427a2aa123a794dc6d8ead))))
(br 133
(br 107
(k 8 12 0x1fa7d892bf60ac520e4c9f6bd0bd415920ad96c443dc951f24a8288b8acbd7eeb020e4abd828bd2b59224c4966e8b22a92a3d7f0311156915043a2c9b9cd5b2d5083e95b2522a90a4abd6488487b1ce5ab1485f64848fbf5071474ddf611eb137c960a48496c94444fd494f71f25a8a932116537ecdc2f4ad92a0a969fa15a8b8acbd7ec726a9b8a0aaa3cc868e2f4a3afd1e2432539449642c517a4ccde222543454792c14a3a6ebf7e9151a27287b21d8a34531434478e2214fb255ec44929a2599155f8a0a63250f242b457afd09ba63117e8c54c52590a665ed3)
(k 9 14 0x3c4fb4149289556ad48287da1d5a107053c4fb2763f5393c6b33751b147d9119b88375af4083abc149784b2c18a2d57a146ad65cde3612e5eb25d6242ad444314b19bc6c2f68e2b2b59ba8c969e2cb57bbc4de364953f0b11925aa8e763150e5e851cdc689966f82c6d4a0fb9c90d4167f1f273250fb5e8f168cb482854c166e3c50516a78a0ad137c6c5090d789418292513f7dc858a3c4fb5ed155f070974c840cd39bc951522a979d8c51039bc960a24b05489150ad9bc0cd34391525e92b4c0cf1506756c966f0308b34d52132670ad264519e4cf3b1966991526516879bc6dea24296d0c7aa4b1f0f5455325acbc414ad24299978a925a86bc6364362216a5e9848da8aa992d1dd6bf0fb9f86f97882a843c4a197b15259b92f24a6f1a2628c582899345433718a68a1a0e6499f64ad3096a4a6b1ce0e47d074443cc9546fb1159ba3e3792d7d91522a96c15a218a6f3ec3e95ac90308df2f448b13eb4e4aa59d92f2f44955a5ecdc5ebec3f4649a7259d87dc7d2f438c924ad33ed7aa598896a0a495f60f6c55fc7c2c4bf7e9ca32cfd3452582925414bf62875294c53952517f1556cde1228d370cba0cbc1965d22a712b66f1b01ce6ead849f71f1621467dab5924bda60fb3b0fb56a1d7e0facb2fc40e5e8f82c95eac7))
(br 151
(br 125
(k 6 11 0x17a62c44698a91ce3615aa78184c95b2146c90a5a15269c957b1175afc5da0624b034fd4a266c557c1c998c50c52f516519d669c164222ca334d33868bd3144b57aeb09087d99c957a62b4e22d7)
(br 105
(k 8 12 0x3ac75c54146d716278c764a0bd4dc742c4c52d2bd92b5e1a262fd4348691d09bad89b9db5c10a7d6b966eb92af41371d35eb613d46a6c92aa676c588bdc0fb25888c51ca5e98b1198865a84c507d6384457a5a9f4c57bc963a32c2a596c77ac0c539d628e9bad4a715281a2a997a8628d1315fa314d18a9eb370fa3d5328721a2963a7aa9dde3f4d113268b141f43ea163b0d0bd3153614efd52cc46583da1aa99989b53bd58f1b)
(br 95
(k 7 13 0x8da068d050cdca78dbf4454a78dbbc4ed8e4d4c514e730ad535055a94e205354caa48089ba6487b0c563604c9acce63890cdcc751cec518b529d5a4d5331b031a9c31a1d162b58ecb81bd422b3b63b5c24a4ca7421e064cab4b59a85199656d047aa0a21e2a9926280ad51a4550522c8a92146d15415ea99202b504d6af031cb158fc95524445a93243c55deeb)
(k 9 16 0x3160eaf1927883264b3b8fb1c65c0c3d5de1eb053258f1b2364597643507658fd435156886b9ea39453a145db163aa12367588d6b8c5236c77acd43f64a29d763d47d63892a1cf5658c72ec584c2c53451a2ecc523c5da148fa3acb50a960a1254755ac72ec529d6bd0c532cfa31cbb32d3232cc72ed4e46c6b98f1d68a3432d8e1d695295763458aa11255688894aad63853c44a55e8af35d8a47788af29c8094a43501579d63163af71251015e9a31d52c1d6a3bc81c1c75b5c4d91f1ea92c0e7622c7d0f64da9e36c764d7c8d9d622b1b638c7658e53f57645492c1c7ba0f2d5a93516a56a6c7abbc6bb142b53631dea758ad315af5f20e2ec4751556d7d1a41d363dd8a3ddde2d45aa6c7bbbc6bb14a33b0c53bd4a207074d9d63ddaebd648fd2b477ad43ddaec5092c1d0d4558a35cc77ecec15e6bc366a3adde31dfa9912a20eaf629077e91d3addebd0d78a84dbdcc711b7babc315eed78687bb5e0f5f7890724ac718af7050b1e3624b0717a62bde76af08db443997701a8838bdd36494d17e9073dd8b1d18ef53ac6382435b58d367eaf43eb15ee75b5e0a6f0fd45507578cb1a290a2b3b41d8e41c31451a96760a362c85af0513b64c44509013c4b55e92b4ed92284b562c75ee13662992056b264aa53d58f3b1eacb81878bf43f60a31e2a969353f662a518a324bd314d12d5de0fd52a84c51429b63c744060a2b4fd32d4222ca16287e8f3153c45698a7ea85a2344c55aabc2858e15ac729d925abd63737))))
(br 157
(br 131
(k 8 13 0x1d4950fa689f6bd0fae518a5a9096483e946f17e95f1ee57bc61a0a5649e27d18e648cb2f5e26f0a14a94ad1176b59685a9a3371fa6f1fa968b52026f9ca960b1b2123c4fb998f7167aaa7ac93edca4244a96a62bc61a4e429547312673d7e818b7552d0499cf60b1f20617aa96398a1fa54a0c5e8a535dfa17b39629be0a166589062c4defd18e2bd96ad0ad63976a514a57b15e22a4ef07d2055ec55a88695a3fc6cc717b0317abb14a6baa43f976ef07352a1228daec564c9463a36315ee424d19696a0c584a8c779366ba06b12125abdd9211b92a6cfd31468a5c8698a92ce44064a2348168aee0b1d)
(br 143
(k 9 14 0x3dcfd0c784b2d1b0f746e6eb50cb1af2546e2a394554f5435158da34929378db161222a28deed7236a0bac3951a4f51d62c2622bf2367b86f2d428daf258a862984495d6394a0b15ee7d8888722265a5cc70c56588ab162225cc756d044b925639ef5f1467ba373784b24314961fcc551857ce5962bcbf266a33de4a2bc68bde360a36b94b258a82f5324de4a4dc9721d3d28da2af0a362b5c588d151b1dfa3142f4bf8a899cf58a7d05fc555a2f4832fd2a9913d5762a0faad0fac5909ef2588bc4628a363884b1e4a10990b1c63c542be2abd0a357b1622fb1761ed8e7b8c73dd1e2a463ccc315af210612ed8b0951833afc57cdcf707d648f51f4c53451a50892bd57ec78d83447d52b1c4a8a9528831bc976291512f3326f1b46abd9631c246929912e7bccc284955d98b0917a2f5063dcd737c94639ee6b8c72be6e378b32bc57aeccb4bb45fb05)
(k 9 17 0x48434cc5849095687918b0951c946295a31547111a66282a4cead1a6990795aa4aa37a8791468d34c338e651b16131b24a7a95f86892a1a7a952435253ea8cb16987d29c3d54e2eda30d152628fa3fc960a42454a2af55f9050f5314a182aa41f55a629ea3160b159b905454908bd21490aa60a14709147059bc94588c5908ad31547117d8848c9a189b3389d42547250a59294226ca5568a54258a28c1ad7e90ab5eb1b81b1c18a64a86ad8a93f27f0d062a8e6f15928c518a63d8c4858ad33ac478c551cce22142ad3f47ec740f3437d87951c846497e698c92fe863c490b2420a90a7b4f5e962d33d9052fc6297ad3478bf27ec951c941e57a629e224a62c8592146c51154955a793957e23c7b69c4606d7069c94fd11d4f5967ea5c4f52d929fabb84862bc45faec528bf62b4c2fd5a24a68cb57aeb8882ee4a9084ac950d58b4c399093d4cebf0e6548fd7886499c7eb4d623d4b531642152671cd7f378dbbc7e8ad90851c34fd8e86b91e51a74a50e27e8debd0d72bca337b1456851c358af12d40a325b5d3a28d4a28c5a6028f0f647b5d0d5e852c14a96296ad315a35de25485691e2b4a931546d7143829a61cca362c2606bf9285e83ec958af121a03d9f5ae47c957a2072524aa962b4c808c535cfa848e553b240a36297a56b5e4a8eafe222d47890d5e905639926f17a29d92284f1688a1324b562cdc17a5aa8c929cc86a4aa975afe36f7)))
(k 9 14 0x2626b925848d34c4b5cde3a8b20a21282c944957b1169a6c92a22eb04166f09638bd314569925f98b096b831434c7992af666d788bec494699d7116b8d32fc9097e34d0a5dc2418b096986497ead2f5d7117782a57e425a6788712a48495e6bb14d382c942fe12fd7bcac7e8f53dc629ea82b5e42222519a678a0ad78ec0c4a8ea728fb5e8d72a484b14649e282ccc548d76286496a62c2576fb9292d2bc4dd8b090f14158ad7908c52f53f3dc96a0abb40e3b070bf26ccb638972fcf50954b97f095d818a68bc5057e996af2ee560e55dc1cf501c58b3d4b51149577097d865bc43455a65cb45f8bf3ee4b0924a848929cb0964886a6525789f711758c51923ed8ead084bedca8ec1c35cbb788d782bf48ea0acb81c7c4256a64a0a48465c148e1fb594850537a6e7d83466f050b16489cc960a2d4c52f50513c62abe6f1d16a21abb21a92b15f626f1d43462c9593098387aa1239442bd4fd58884b164337136848b17ab24152b17abec495018ea127ab4c495378e8bb849371bcd315229c9b42bedeb056385098b374e443501496be16ab32845a89b50b166f1d3adee29c991fb251762ed0e49492c1456cdce709092a5a7b22d524149917c875d871153254dce6f50e67892524b1f54bad7f1b))))))
(br 100
(br 67
(br 139
(k 9 15 0x236b317a7298abb1761ea62d353d1761f54abd59a143948dbd57e22d1b5091b1d646ddef52f56615f236d386a54bd24ee511643636f55384b542c70fe779a6a75282cd2abf10d4a94352a9d76c10eb6b8eb7b8849eb1b1ea1e33792badde12752c9484846cff434bd4b152868d88b97bd58e14a732869796cfb22a1f67f7ac6c92a2a1df1b7aa2d4e454398b6545f7270fb50deb030797ac6d7ead0f553915494f55f8bf7d9052cdee0e2494f577836bd552732cc4a97a46836bd552bf8d819dea62bbdd64951b1cafb1c4434f59da3646df68d24a52892c6deaa9638c52c44a8f53951aa71ca4352a62842c95eaa95da3c599428698a2eea60c59bb5c6b9d65d8d729c975f3f89898aeb294c705298ad39d9f634cc575b5c92a2a829ca7aa9e5e1fc8d2a4c51153d5ae62bacfb18abb8f87d90abd0bb988bb24efb6397a8d08d7a88556aa45db151ea315a2b5ea394819762ec975fbd51a12a72a9c82ac42867a98a4aa569825deaad02c4c127bac977aa95de08b1ea75a12ef4bab58acb)
(br 151
(k 9 14 0x1155fbac4c62286bdd0303390d3face368190740cef23683acda63d50d1037aab482a1a2943dab423cf6a97ac6d8e4450d236f535c22b1b26b035f8ad63c4d174f0ad3162215aeb31cd78a85fb14bd1ea18abf8aab62618f1b2027a98aa332c4552a7ab0418f158d8f581ab4de31488a0ee53d4fb410bb698cb7b90d15acb7788b1a645a6dae44cad15a4157b0117a4e85e9847d4d95b0d0a521ab1236ad37886a26a969bd58f331a6246eb20e45966d36b8bb24e4e8b322d5a13a8f116ad54bac658a188b3ebaccb56c0d7e2a4bb17a3ea6c529365dc0c939524d93b0fa5ea6da7136386598f331665f90d69c9c2f6222fe26eb77c943964e40c46c92c0d5aeb21a2cd0356c9d7e17b111114349e51ccdaefb1034587789b45ab61a20693c957a10389c9434e261a7255164f0d4a8819171335e2a2f49d34c699eed7828fb0d33ea4b1372888b9493a072524b054554a4549d9f72719703206404aaabf0d77c6deaa7)
(k 9 15 0x1133eccb18f1b2370724e1a6c78da3c49e36bf22683bbc28e4a899f61f4af9be361f6ad3d45995b251f70d0c19290d7da3e4e4cd2145453e4b0311f136b88dd7c888c78d84f65d3c86882a9cc620b0d63a3dee27b2711b72a5b413ec49e1a96c2440c93a9cff2512581881a9cb38d8a75dd3c5394649d1b599095da3e0e12593acc43612bb15af716618546d721a14257ce3155690d182f5060a6d7b253091107f92ab492a72a37d87aa1ac146c2b489b053647c94fac78f88a8679292560c0c849095d892c544555a4692562c25d71f1524e91543462c24849d619e07255685e87d2070956c94c5436220eb92ab4e5212f5435832706b1cd2756862862a3cad93c9462c25665044e953254258f1b5f886b1ccb226609968da0e6f09b8891162846d8f338691329f1b7a9f41bce614a62c9e36758ad65886c9d7e44da60529f5831363c9412e955890759863a4ec132d1b7a886acd8a18b27236b30858d9ee47d2ecb26a49d1b7a893b064ac756c247b941939272f41cc95afc3413ebe93bd636a777cec2b58e304ad15b2735c4154e84bdc929f62954e4b50d84c1cfe21b0920e4450975b5cf724a8698226cfb56b1e3e49ce514e54af4c511584a4e25b2524efb07325cc70922dd6494f52a47a95584c55278dab456a4e5d8a124ead7591521b278db042b5d6cb5f90732c4d94a1a71141ccb62a1a46dea7d1ea4cd1b86a2c2ccbf8d8bd236b3698bf7591363c9449d1b8691b3dd275691b7aa9ddf23)))
(br 73
(br 139
(k 9 14 0x15a60bee4e5481f582a569a9c50b1c658305a6a50fa2b54a49deab15387da8c51bac5194ad31822a456964852c5473f6b97c658f518251c9c3054ad353859a14a320292a1a7ab058e1a6c141c3058e12ac169cbdae6f0d37b93713f5698a698c514a1667ead7da8dae142c1639fc414d731cb6196f70fac73ad060f54154f1b20a8d9662a596f71ea529aea3105435ae494fa0fb25529253050b14e3ec6deac71aeebb983d6361cca32c4a593a9c255821ea8ac9d46d77da3c4dc8f8d83ea3c4bab5d63dc929eb1b539a63dcd31621ef312c56a4855aeb65bbc7b84ec958e8d8e606b90939c9d2b0d142e512a284da42c85a367dc9cfaf5608731caf76588d0a14e97a46a444a98a24f0d1cc39c6ccb46bd44e8f54551a24e594258ad75188ac2462a2a4960624a7f28e4ed708b8a92e8d88b25c7f11c738188f42d1b0dafb93bd55abf)
(k 9 15 0x7f10d53d8234d1ed711e3dd1360b1c46e6e31dae7bafc49cc7928bf56996ef0d72f9de46d1f072363ecf543447947251ea86a4b1b93913272294a18a9519b90d4964f1b63893c9493890d3e06c16b91d43489a1b39226cb24ea7c6dee08f93c94cb26e3de4f1b7788d9033dd058ed4481b1431e7f2712e7b98e3dce62c51321af78dbbe0e6f09d2d5822764a2fd5a314b52745fab66a31c63c6c6b98f2525a92c1cde23c478c19fb1c478b341cded70eb5998eef24a488a312ead7a8ad6bafcea12589b1c0fa953f91ed71222b5aebf5e88da4ac735c92a266bc1e0b0b2066992e226cb7b9033dc93a067bb05076b92724f1b638549034d91d69a9c41486bed46d718229e36c79f91b11b8ea12d30bd415a6d7105928b14163602a67f052f64a5b46e26c70cb34cfa2956a84bdd1e0b57bb2ca72128891d83b4c2f622c777884bdcfb12563c2c2b4c132d1649547130e623e225691342cfb608ad314bd51c9c399e210d489ea752f64f1b5fd1c6b97e3958e2fcd713ac7928659a6ef5a8e5136b52b54e18e46d1f4f0c7818d734e0f250fa3d55aa71deb50e53d57e24f0d6bbee9a21af711b3dd9624f1b3acf759bbc6095a59b5c728a97a87d4954ac71ca898569472731dea31c49df6a36bafcea1d6f71037aafc4d87d899014954a40c53c6deac70d3838d331546d782847536d31a6f72367b9d669bbc4da9cbf1224d8e52069ba5a82a2b0124e304fa44c954ac70fb939ee7586f2fd8e69b5d7b2f))
(br 133
(k 9 13 0x59b5c4e95ac70fb56afc5f9ae63cbc699de47c8f6b8568fb47ac58e25cc735d7e3bc4b8be47b5c7a856c24fb9db1c6b8d7568d76292546deabfa38d71eaa0b1c3d58e49daebf17e6b823e4a7d63cee5e75125639ae4957e2fc7ab1cd797c1477927146eb5f84965ea51f69b6388f26c69accbf6baf444da62d52e1d6b37784bd46f50a396a9489a1225cfb7aab58e26c4a84ac9d5ab36b851b146bab4969f692bd57e0ad6399697097255820fb529fc97568973ad1eb32262b58ea31ae6295a23ccb0fe4bab43a95a1ad1aa37aafe2e34cef14644cfb4db1c255664bd36d70eb568eb51afd7a570f5639962fcc78d92d83812eeb59bbc598cb305424e87f56886a4493bd546bf1365f881ab50759b5c2c4a54782c51ea55990d14a8691af551897c5423e5e8dbd42c42cb051f2556b1e7607aa3d620e68f1ae4bdea8b56b1c1eb2d4352a23d4a2068dbd44bd8ea535d5ab314a43430692f52cca1115529417aab58ea310d142f5609961fc8b56849d2b0d09fa4e95869415688acbccb46bd546bf8b859b5c46c84c951e20e97a4aa559b1c276366589d51afe0a6f)
(br 139
(k 9 17 0xad45b1c2ee0e971271434597d820be8b56a9c177072b52f1f0a125c955d852cf505254f7598bb0f54b92ab310935cf54a89f8fb93cf4f752a9d821d6d731c4f54aa7569fc5086295aeb4a93d2b54a2843fa957615aeb18ad30f560aed2e048a561a4cd2746deac124e8dab54eef2ae25c7a9ae8ba190d24a729f4d712e50903177274abd5821eb03152f765afc4ba8214a8baf9f625c8da4efb4a87dc6e0a7b9273dc2b50d476be82c6c2e95a57cfa8b1253964efb588fb2c458a0b1b0a58dbdc589eeeb598a91caf70a53d553051253e8d645a363d492c9df6b1639052c458bac2627d2956a2a4a562bdd9625aa949c73054c958e7b9252b64e7d092ab58e93b5d7e8f077a857612aef598a71ae52ace0e25cbb142bf10d3acf524e69b5d2ab31ea395253d4255f6671f65dcbc1fd2a494f5435231b938f577843612435ae95295a6a760846a2c1eb1b45afc1df2f528d74a8d7295164bacc7d88d8f5a89fc8dbbce6a7568bb2cc29a58bed824f4b1928953de3663860a556624a735f98c4bc72c1c52c6d8e5da34939ee3de3616d1b3ad66236f55dbbc5db151e29429e5e29e36f515a31cbf11e538735fc6dea0bb5094b1d09539c2486a0f1305392e36f53aebe8d10125f3d8a85ea2a1c52a91868eb3ec9ea5a7590d7dcbc57d7f1b7a84a922a712a25522bf92c9c5390d294eb4ab4c939d652b1546474e53d429dee3ac75d4d2f5f0569f4b0a72a54bb141ca9109cc4d6a7d262a553b4c295160954f4b1759eea54783adeeb51eaad11d99a5aa54bbbd966f)
(k 9 15 0x83bbcf70cebf166d71ca7ab1ca720e7b97e6b89d2b58e26d4f1d18e778a71eac714ed7b984dbbcc718a26e4ad729cde11f073dcd71eac7698c5116ad5f8d32fca718a1472786b5df74d1a6779ee0ef275f826d5af5638c513a22d5b2512786bedae2d4e535c5a98e9b0fe1371b63bd54f5f12d3964e5d9a62ccd37b89b1ee93acc86aedde21afb26c7b9a6b36b8a5125529aead23e8188b136479f636f5638952b4899ae8b1d622e2622e1a7d1d66b851c364efb5f9d423a9b6997631452acdee14abb1ee93acdde2a44a922a35f8a928c459254051e3bd5aa50d3929de9b6387ba0e22495938f7495dea51468198e77a6d4e2fc69acc698fb75a6c7ba9daebd1a6294a32cdee13707538899d67729d7e12526e02a509b29e36f56382cda70714e13a62c85f6a36bc145d84ac24fe212b37b8849fc528a55ea0af7538698c10febd1f684ab5d69b1a6b30f73fa9dae39480a9414f1d14ad783c144d8529fd4ebd20e8085f589ee24e6b936bd97ab58e2f431622971d64cceb4bb2cb3058c954ac709b4a8494fb1311b4dc755a20e88a371d5290d49c58c6dea26ca55ea9dde284a90c150b94c511524e6bc352a6586ba12958898c7a88aa36f59692732d1b869d475c1422c915494ebd1094a8f51cd4e424f53ad163aca70f5348e70918a434ea7d4bab57f23)))))
(br 94
(br 73
(br 95
(k 8 11 0x63916b118e992367b916ad04cb1c598e95a72a8c458ad8da1c1f56212734d627d4c8fb40493a2624f3131e4a710ef929312c8e543525639f54640d2745445d413ee4ee556a447d9ee77a4e3dd2788892c7429cb237ab493c0636223271e2938c549e4a7ec4c3f4c5399e25052593c6e8e28ec74dc929468dc9e161e2c50f145bf456a02868c762c6c69bec9b90e21a914058f0b1018d8ad406167dc9e5eaf10349d621f6af0d392ac6222bcd33dc2bad392c9c1a6b192c0d3240c22e2685abdfa1f685abcf70e63f87dcbd5f2712245c0d5ad7)
(k 9 15 0x4dbdc7b9d6ef125938a37794a3bdd64d841d37250f74dc766ea722a1eeef928a33dc5892524a37c054660c9c8590b9c92f1be4f079690b45477a17250fa49c3ec2d82d104aa17276087d51c066eaf1ee28d0346c8dc1c26e3af73ad4e21a435232f06f8087148c6c314a99da3620e17075787d1070d4048eb158e106378f70de8ba170347c946389cc2d5f071ee2bd8a1c491928af68bf5af0511d7b88bc6cf72228dbadde10d75bbc7591e3addf1711b2947ba6e3a1371d2955b2f53853a2f0d13652b158e3bc88bdc86c9c7b8f777a6f1b05ac364e1be370710d9391d49cc518b1124efd8988b839378dd1c938d11a28383868c166f0b1fa9e8b58688aa3a9e8b586c9cfd688d16285b22646e4e6f56cbd5ef10e546ca53ac52c9d4e22e97c9ceb1052871522e93a7f2547c0dae1074be7ed70a392a0e85886a4ad739486a4b0197c9d5efb059529361d64d9fc495018ea3dee10f1b115978489f49523a3c4d19cb162eeb11d83a369b7789b0c1928e54951262a958e04752581ced17609fa839bc7f01ee82a6e4b033ee7685a3c1627d928e22b69da172547837c1cfb4dcbdae24a88c9c2c5de4958f1b24e838256027d0d19290580a3c68b163747145838b16b9250d7929f58f0b04cb5c23c6b9f64ac785a3635df611dada6c63c2c49daefb83cbd5ed3))
(br 67
(br 145
(k 8 15 0x10127280bbc7b91f09f2f75827cbda6d70ad8d8f17b85293940536ef09560a0e4bd394cb5da6b30eb97899828ad4544550d97a0f3346890a5a99c1da6bb089315525286f22678a648fbec89a2d5a4c44191a699ed4346c35da6262ad46cbd36c70829fe3646c56a2c97879234febb839017b8eb20af76b91b15a21aad78baddea71a63962211355553115444453975bbd5a6087bcedfa3bcad3048fa4e49ceb77c4468bf4ce11a69c2cfb0fb93aec6095aeb97892a1a22a8d416029930445549435e2454a4c355546ab6361f72711631576791fa85a6693a0c859f618b45458a2c9c5161afd315768d2162cd1b358d1166995db4e0eaf152539271473964aaf7e8eb24434e2a939154952f7583bdd7558dc04d74c822e2ac70fb39c9c93c6c7d94e4591b5492d3964e1f653d64318f27d149555329126e8b8abad5abf)
(br 82
(k 8 12 0x62aec839fad72445791b13247a6cdf0120e419aed11ae18a444cb1f23d8e15ac512d83a5f2722a93c2d5efb1073f52a2ed8a41da21bc8ba4e85933525de7909bbbe1646d438b86f1e65f151322bca73cbf55af10c16b8c13f428dee77c962611ed711ef73be223be3635c4951ec724e12c831ae0eaf858609273ae232522ad107da3d124b50568a44e5112bb25a85898bf53d1a32d0549f65b2588a268ab5e5e1665da644bd76c113962a8e2ed3)
(br 136
(k 8 14 0x9dabcbb09cc4d2daa8eb23e9babe2aad09da36af4cca70a775c5ebe2bd3329d172d85d9d71741c342ee261067d57b14639d61d72f26681a3dae22b1f25a99c1c8fc2d2f57bec28e2e3acc70714db5e5e4bc89c1cf70fb1f65ed74791325e26566eb23624a689d65e9b779271259391b77cec314d13ece23945db16261d75313248accc792cbd5ed322e4953249d0331c494e554b4c549e28190d8da2e26282a2c6c90892d1e8a3150d28f254064f0b0d397a3e2648f9384cace373b578ad1f696aa454b4c4793785869a648f9dc0dae21a92c9c4aa4b1f11f145aaa5b4792c2c1ca8b3ed2556840e825d24aaaa03154ccbdd6bf)
(br 163
(k 8 13 0x2eceb1663f54ed7176af08f5d90d639d66b84cc6d073f55e8d13340d1e35e3e47d0757a0c5d946838af8d8d74d83ddd72f1473941d8a44cd77e9bc2161faa3628fd56b1c2b4c563aee26146ef7590d11f9dc1c75c4ca7c6c56a6e2d890a5b0724ed141c2d5ef114e49492c9d8e2ed3340daefb18e41d0b44dae31c83b5cde3dd07216d71367b9ae4958f134784943164aa375c5c51832c9537137785d9d71318a80a4b1b2024c9a2584c728a4b92c2d5ed31d6938a92bc85a26d34b490bac4890ba0896c2cfb47c9e4a4b4af242eb1ca50447cb64b2756869a4f0b7e8435171321a9292d4955aeb25a808738694192c9e36bf)
(k 9 14 0x11b5da9c7dab4a308f41d1b538bf569131ca9cbad464b1d62ccbb338fb478344c51f672eb51a0f531365d9d6226eb2eda62b444d8abb788eb176d7177277d86b9d73344cafc6c45527809763acf76bd6cc635c9b1ae789a6bb3ec928d73de0a8a9823dd46eba9cbc40dae46dee2ecd78f8bb838639f43f63e2be0ed1788af236ef6992523e93a36ad5f847c95077d883aece535c63a0e8fa0c2b4fa23eaf68bc45994646d5ed312724e72c6d5abf057c9d1f928af83becba0fd57c7c4163e671ee8f85fab64e8f0af93882ace3e40deea31de7b9494052593c6c2be7218aaf789277dc1cde12256abcbb0bb3955e6bbec7d8d77e9151cb1b56afc339222cdae41d13728a92bd76d311b5690721a7523686a44e535cbb698a3236671a22bd2a91035abc89b1e763be36ad2ede215abf41c5192756abcd77d9be5e23c479def134c46d5abf0d32fd1634d767d92f3bdd75318a418bb788a728df6304a369863ab57f3b0bb47946146eb146bb9c8f13ee5e838b327441976a71f649d1b5f976ad1f63c57675a8e766f1824e85da3d521e27da3cc15388f0919ca5a8abc48dafd5a15a5d8429c4c59cc351527275c14759ded35192e2f59)))))
(br 133
(k 8 11 0x14ad33bc05f97b4d66d71464d8fb34c5692569cbd0552882a3c69cbdaec724e28e2662251e4b274892715a2a5164c8995a8ad28c48aa64b477584cb4c93ac46387f93ab5aebf0a544da6779ae116ad0a551bec97946d36394749c52cdc568b64be6ef11119092797bec1af2544d2f4c892c9d2f47848a032751b4d5e34c96a4aaf3acd70d36b9d623d5e2bc92bad47471a615251d1dd61f44968e4566e9957854b4c4cbad036bc457e57)
(k 9 17 0x51afc7d9a66383c4fa7dc9d7e91049d22a35fbac49df624ead5f8b3275a6d70bf15aef518bb15ac71466388aa4aa393afd223bcf71058095a3bccea74d851afdd63dceb24ebf3ec58966d36b9bc6388ea6d4e35df63dc4da3c4db1c0859293d36d76991b34d272ae63886a652593a4493b5c549621cd46eb5fc446b98e53880a9c62b1c7eb5cde1a280bdc80a0ea75a8a70991e55ac7788d77d8ef23af713a4289e5d966d71493bd8a0fb1d244d792b1da6a50a526d27598afa8e772cdde26434525278fe13c7f759a69b1a6b36b86b8be9915a1ee5f52a2c525011af257ba0a9b6387b9ae22a8d569fb3f0d77bcbc7b95f758b53c54a0f788a35ae7f22a3e8a521aeb78bbd4e22c5495a1f64cc9d669115218af719d3249c92bdd5a2b477c9457cfe54c454eeb15a49d32d75f880b046b9de35da63dcef338f71eed31ae7bb14598eb5fbbcf72508eab2af338bf31c2fe26f73dbf463976598f71d67b8c169b5d362567da94d726c6baed4e35c86a028d0eb2ee0a4151d80d44d31772709546aa293b044fe26a88fb93ab48298aaa8bb9285dd661afd57cbc778979627bbbd4e10553a958e3ad7e1257ecdc69b1cf711d0b34a8b35fc56025155986c9d5f1b0c5529660b3274b53c5de57daed34d8638fea51ee9b53826536d324a629a24e54578bf48d9495651b3586b0e256a0df72757c1cdf2314e0f16293969ced46116ad12f46d5abf1133bd5abb11b5f87db1c8da4abf93893afda646cbb77a8d2209cbc41a339a9a8ed351bbc519e2236f13f931469233c5dea77583c54e7f0f163b147896651976ef14663b4d4a14e49493cbd76fb11e83c1440d2756afc5f8a55d84ab042033982890a2e4a9959b4daf17))))
(br 88
(br 139
(br 67
(k 8 12 0x24ec73c416c7325abb93afc3ec6bb4d8e0ca9923d7e48c939f63bde325568489aed31a6cb0ad939a6bf08f7d9e26988d34d7ebb4ac342b456cb44788d9bca556bed8e65847a36fb5d8c132c4e91a2a4eb1b206d707393a06ad2868d8c132c93ab65a46e46bb5fbd4093a728f7dab446d1a4e54d5688f1ea52ab65aa16384a95b231275688d47bed766985d9f68f0fb93ab57ee504bdae990de52a8c5488dc3492ce6168f638d12543d50d46a3d7621a92c6c489ae5da657e1a6a53d53914a69aed9705)
(k 9 17 0x9122d8e2b4a51a65f4b87da44a50d360b5c3ecd760cfc0e53d4a593bed8216a52b05a634d965f53829576971822d4a569a9dde0b53d4a593b047d9a2b30a5788a582872a94829cad723625a6592bd5f6c707ad1ca582b2d1e2b430516658f749e56304cb8e95a7d0a963a062b64e25c9fa2cbe1ca5db045db2c93ab4e6f503ee4e7347b5d7e63035e0ad10fb72ab482c348dbd58e20a7a8e71b5f8d75d91d434f51ea31ca78e87a9cca55dc159618e53946244a55dcbc5f94f1b0e520b1d35d8f07063a963a899d629c96b1deacbaf81ca4f5ea86a9df6c111ebb21a7aa4a919e2394f50a53951f257db1c978a78d87d24a732451ebf938294d71ea979692524ae524af57d9e24e4e51ea91272d782b1c35c916387a95a9145afe1649478c3429ca33ead492a9432e46f57789ea54146a58e842a94d782b444889d6b8a728d4b25182658e61964aa9c31d06a33e8c132c4b58265a55226bc35a66f14e6b827a2964a494419cb3d7aa1b2753846a8daefb6092d0eb47c15963d4489ae49d4a7288f7acb4f121a6b8f5548e52449c91ed785c158e0eb1f56a7281f64ac132d4aa720a7287d2854ac73bc608bed7698494c132d068e95a7d20a729273955a910cb63a36182569ce063051b07356bee4ef5143609254785b0e68f818e53d47ac2d8e69b5d7e93))
(br 133
(br 67
(k 7 12 0xd7046abe4669b0428484a4a95344929a2fd434f5578f177b2c6b8d7929a228469c94698ead17e8d311eaf244d786835e4b053edea3d44c9faa172899109a492f2d25e77c8c4963efb3c55ac72366586bc0e4a18247a748d9d62464e9535e1a28422ceb0d49489a4e49e4a84a55fa46c305d63064e2a637471d681b5dea3d4eb3c425d663d52563c9c78c0d5abf)
(k 9 15 0x60817e5eb369b5c49d5a7288f6b847c9c4b51ed73a8fb34cf11a60ad929ea8f7dcec25e3e778fb479d46ba643d4d78f92547c168e1ea6bc14f11aed397b1c4b98e3acea31e5e2d5051a71315a82a445abac8d9d66392e29a511f6752664ef5a38d331c7ac9c8282b68f0949dea976bafc6b95e778fd24e7a9aead5f8d71eaaf3bc2b64a7aafe9a31cef2bc31e4abf1ae778f557925236f55fd368e3bc7ab1c68abc69b5c3d522569aebf978c735c6bafc698d749d7f4d15e244d75f9145a8bf35df678974778d35789124ef51a6d75fd1c7d9a63d4ad35d7f2f4c8af26ebf10d17f25489cac717e8389cb1e5ed782a4c77892a1ac132d5e21a92b05ae3d497ab4e5638d709193ab57e3d45f95eb53947a9965f892a458e40c4bb1daead20e639ae41c96b5c34d0a48b1eb215b252d43ed8ef515ae52e8bf15ac724ad79acec7e85fc942fe4ad7568fb32cc70af3eafdea15a7a942c7728af3956b4d2883c596ef12d3ed824dc494d17ea1b0765abc3d582d715e5192e1f68f25cca3d5221af0d69b1c32e1a56892abdfa1168f32deabf3a84a9a2659a6af18269b5c3ecf1868d37e87dab4579aea172b1c56863bc4759ae5792327868912bdfa46d03167277aafd32041a730765abc3d448c6cd33ac4c996afa3875a068da64cb9bafc928d128545578fd394488fb39898d149612494cb7ab1c11ec792896a72c783b5e0a6f))
(br 145
(br 67
(k 8 14 0xd31d65994e0e546a555e12f6bc35a6c11a646ceb34dde3bc779a66110d3f52af1069a54a17ece55ecb1098f8d11f630499868cb212fd8f88d414688b2fd0d3234e24cc360e9557909212d1046c1c994ab94f50958393397c348392f7588d08d96b46aead6baec8da4a1a28d658a172872909aaa84508a13a90623576d17e8fd32c8324446aecaba5ed78684962646d1f84b944251a93c3492845a4b578985dc7e12fd24e89bbd5ac70ca1958246d2711ba791b9292784b045db2c5da652a46c698955db2e0a2baeb2ec4350975976c1176cb08d489771b7a8c1728d322ccb46c459258db94495094aaedfa212eb26e59c6c7d8fb425d6971ea3ee5a8d9fa1faa1c7e12bb1099a90946dea72c9d5abf)
(k 9 16 0x68a9c0d34d9094b93d8213f27c242fa6456b4576d71662b52e2b46895aa516653b5cbec712e3054e2958eef1421ca97568f749d2a1cd27117133e8ad254569274aacd22414b512ae510d396ba7d8e54d612ad75834e1a95394938fb14372c252ead6b835d2e5dcfc25612658ef60a5eeb28e53c6c5689721a8ea65828dc9deabf23619ccb2631b7e868a944ac34638c72bd96fd18ee58391b32c435a7072aa2574568883d161a31cbf98bf4ea14e639af0d048b054e29caf63c6c609a622cfb35d8f0715e538af4258ecb21a182af15abf15ec78d845936d38389babc57b1d967509b928bf31dfa14e6b98f0d9788b10d3d58256a4453a16362bca731d962cca725c5aa6e0e51af92521ac10c15794e63bf47788d63b2c3f50d5798e24f0d11afd53c6c53853966c14b8fd182635788d23a86bbc418f653bf58f079d85fc94c11de63b2c93c6c49e1a12abf24af784bf415f2d5a877cccd349e1a2b457b2cc77ec1e5232c7acbc7b9a72517e6389b34e4b091a624ec72d63a31cd372c1c5f98e6b92f46c6395f07468d74d863ccd1b3adde2ed1b12e6395f0793c34698a15d8af0f67d639272ed7efd4c9093d4d726cd31d67a8c72ed1a4d8eb69cbc5f88563c6c1af0d1aed16389b44caf35da7070bb5f89526c8d07d4760ed35783ea958ecb15e5f82730757b2cbf31d4218e7d17e95928a731caf68bf60a6f))
(br 73
(k 9 14 0x539ae63cfc6b9e235df68f086b4d8e6896aaf1e23f486ad5a6ef10d7b8f18985a95af18d8f581afc8d9253f49cc6c8dcdd8e1214969f036b8bf0fb92c24305f70d10d5fc6e4e1fb37212254d786cb41f4ad43463b5e4af121a2550335e4b057b863bc47ea1ad37788dabccb10589a364163b5110d7d9a23958f2725a788d182bf4ef839bc818cb34dee6b91b6390731cd74795e18ef134dde35ce507393ab57e871fa77868abcef5a849d8f1b18e65bdc65c1e5a24a86b1de220693b5df60fd81a36839bc24a7d8da0eaf1078e9faef699271258492d86bdc1a725031b04e70d93bec72a4a7e8779fb551faf145c4c21ce6788f14b469bee4f1b5f8d3196f735c1532524afd32e2627e6f0fa529ea8f2be36c71fa7d845bf6261ccf18dafe0b4710765907638cb1eac79b8ef23af729c929ea869a2af5a8f71fa86b1de23dcaf35c475eecb206688d79a952494d17eb1e0a49c3964e68abc869d64364ed77d83f4e54154a2d4a58ea9caf0a521a19725829f4a18e9cac70958690782b5da61a693bec3f5e293c4c234d314efd39886c75e22d4fb93c6c489053d63a415ca21c9114e43a2c7356c0d7f2f)
(k 9 15 0xd731c6b8f729d9624a6b92552ab58ef108eb2dee0929f63af73454e6b87e9a2a50ded710335d1e37bd58f0510d6bbec12b0d41d6609dc94d152acd8ed316a27ef1459a61a71324a3edcb2748851ce554c6c82b1d277a87899c89c9dd6494fb265aebf0c132cde304bb478478ad27b2dee1055da3dae3c5053dc82b5e3e1f669a5414268c1e5a32de269bf44e52a4e54a25577051073052a50b955e125519964dc59c14d38d9bc44de2829277da3c7e9a29290511e659d61aaf0fd789f635e0b1f6388dbf44358ef12366583dc4d1b7eb4dde264c124e8da54436361768da069592c1463a064b57649d1340d8265846aee36f53948fa367784ac364e3acbb46c1cdea928ef86c9c4950993a3639a392740d1b3791349c84c6c46e6f039aab493a0630493ab48da4e958688494ead72c457e21ac732c1fb1b63997370a5568af2b59612b0d0dead5dbc46b8f72bd9635d0d345764ed1b32c469fa234a986a4a35dea6896c6b89d436267a90d21b13469fa6f63c142bcd75dbec35e4a6891146c63a725dc4dfa25450b1dca2bc598af4aa44bb096b052ad786b4c44e4e8185dc4498c6c2b4955dc4dfa0d7a7996951af258284c62289ab481a374f207253edca44c2a69e7dc6c7dc0dea3f52d0ad7dc9c5489395295488955d95b1b86afe5e87)))))
(br 139
(k 9 14 0x20a8f28c284d141d4ed30f1414fb4790535e161e216e0a7da3ca30f778942ad3f837a646ba8da6b308f07b9e5e2ad59837bc48eb4c789f6699391a71543b5d46c511a438951dec50872f8fed7095cf51d62a5da646c8dc8c49472cf65e4bbec26e635a8f5237159186f7d9fc2371591bbc3e89592f6bcf62a2863ad353b0428d6a1dead4387a9467bad51e3acf72b44c4a18e9ca1431d60b4d4e0c12767bab5de6991d246ad629bc34d2d77a4c6991a34e7a96826eeb8aa5aef56a1d2ecb041e46215f66992a2660a7f6b860b4c7aa123ec8ea847dbd5821aef13ed5a7f538831ea9718a5392a3167ad37792f4141cafb97c9c4bd5a48d0565a34d315a60862b04ad97b5c518c569892ab5e24bcc132ca396bbcde31415af13ecfe22a789f6ad2151a4f5a6a70fe3c52d414969fe0e519053ec27b4e5ed743aec6591556865c54658cb216a356cb52e236f54551d197131ca116ad2bac18acbcaea2b2311b3dca4a6f2f568a4cbd8242d972d50849546d7146c524b1d0afcbd438ea2a13b97c9c3788b21cf2c592ab5e20c59ca868dab41cca9969ca8f046a3d0e20256c2c8d24ac537a8df635c226c132d420dea368c74e51ae2ce3b25051c95ae127378eb15a61517ac6c69c94598fa50a641bd66a332c8590154a3c8e9ae5d86f518bb658d747b160ac7)
(br 133
(k 9 16 0x82b44cb12d3f5053951ed305a9471b65bbc28582658c132e2634cad116c132e5e2d4d3518c5125969077db0441cdecb0fb3c4ae304d13164e1be0ea30ae83c4c34d6649cde2d44964e5724e6f3acbe7641c315466598212e7895d2756c4c489ca1f669a3c50b04cb3a8fb56cbe520ae37c4c8a845a8582659a72f4c8698f11e268a0d46344a13c52f56b141f51a9692f41c97cdc8da0e97cb542c12463be5a4b5a6cb43883b4483841bc4d151b14142fd4b60e1f43bd04a13448fa0c50b950143b2e0aaf1a68283448b56abd8a4bd032768988b97abc629ead360b5c504d197856cfc7da8c25aad7887d69cbcae3c4849a292b4c3952d4968e4b5252bbec2f99634e4a6f0d32b92537c4c454de9688a8de68ab5e20ea7d2baaaa5ad108f6bc95a72f9d8913947d8ef78ab46b9ca284f156c4c7ea5a0de68ab5e2314a1345a72f9484952637d0435dfa8aa84f11ca7ea461f5a6789e47293a7ea8c5681166f56c5456b94fd508fd7887f1bda7134c82b4a73725a3c444c96c967272b4c92bee4e8f24a898286b2cb04f16cfaa39babc15b2d4b860bd4e5246fd4b542788a34442b6b3257dc7c8d9378a8a125e5a78bbc569a20c5395824e55b413447e9ca9910172889ab62a7ec8c5268268cb542113aea5a3462aad78931314f50fa3f4d76283eb2deb4122ad11af2569cbd0e226c506f40bd4a10cb7a88dd04fd629e232d4268d1c4951e5092568a443f53265b9492a0e314a17eb5c3d6361af2596c060ac7)
(br 145
(k 9 14 0x2cc59bbc47d767b8c1202839a62b5d6cb77a5c3acf71a69760966113414953fa6576d70f75a97623a2562ad720e97aecfe1ea7e8fd50b05dea70a7468f21e4ea4053229c56859cc63aef11d35d662771178c95017b835d0278b1459b448ec060ac715e568af7e8a718a939faaf60847d82d731cf71ae29dee4158f251ee63bf4f617663ab48ab042ecc7569827518e31d7629c2ee26c78a8c71aebb80a64638d731d3305978c11014ccbc10197b054e59bbc1331d8081f50a7ea84d14060ac70a76090163bde36304d3069c74fd60a9c22d8a22d3b2766311d1f73d9389ea85fa1ad8b3760abc3ece629cf6284c51ee89ab516c707ec158e0e582c6da6b3838970fd3152e314fd579a707083ab50134ceb4bbbc539155788a9fb6f898a13160ac7659bc579a635c3dd661253cbc4d125e83a3675a855ead6288513a991cafd2863dcef3d91322a9b9788d1159ba0277a8636ad6384bd5aaf09962878cbd5ac71323c51307997c455ad7101202e53167a96895315fa49488a02e512278bf55b075d8f73ac77a2a7ea9c4d87d344c54689b46d42c70284d7079d825dfb074592f75856a02a18dabc6b90124afd1fa92ab47e91ac583aec8398e41d156b89177b4d822ec7eccceb0c54b8fd579052348291ac51313152e46bf5762ec298c6af69c1c6287ea8456b143960a7d578314d38ac4e5e2b42b58a46ccc4255abb8fb1c699d63f51514f8ac055e20e8accd1b0af28688a5e2aeb56bbd9687)
(br 151
(k 9 16 0x69acc5a91d3160a2d505599111663ac8f62c75a6f717678891474bb69bbc319e27d8b332cbb82a9c6988aa26d3608d31e244da67da8d8a16c44de2829bc89b4d76d724a7794e4551d2b48e41d1537892aec49cfd92ab4b6404f50b368a027a91c7a9a28096c7aa026f8286290368a374932c8ebbc2cc7d8e8f76bc95a6c704758e53b066e31de229caf304cb5a9f62d4cb3048a9258eb1da632cc718e7bcdcb518ef13ec6390a658c735d82d3948cb11b6083e91d68b066ec71ee7795eb518a16d3763bc4579aefb1de7b8c16b85aa3d5e23ac53d48aa3ad123a40e772563b4cea29cd71018a9153dd1b8eb1c65ad463bc46bbec35d825a95e1fb111cb1b4546898a50c758ed34c868966f71a262abc62b5c18a379a71d83a0623ad13d5018d87d2a468b1626c782a4c22a40636ad6388fa0eaf1018db1d82455961d6ad2363953244c2be771525a9ca2a456831b56b1c15f1546d5ac51033ae261039db1e2a115a7a72c729e36c12264d5ca31caf8ab2e6e20246b2c7e9aec508a9fb3b32e3e314f5153018d8cb2a626c711a31ca735cb61d6c5404debb8288aab451b5c56896a44d71137e8f71e49396c6f92a2aad9db1c0b637bf64a26492bf52a1bd8a16c8d8fd899bd5abb78835e0a35d2756aec569aec57d8f53f489c14578f50fb1363ce4598f563a4450865c4d8ee518213d495ee7db16228a88a9d6c131e26d712525a893160e41d136baeda687)
(k 9 13 0x25d963c5055dc1c456062ee2631482a5abb838eb22a7e8fd82aee3ed709e13e5a32c65bf4d36091f11f6b98d8af72228d882b2cc57b905284bb2363c51e1e2b351b14c122a7e892b1450a3450bf60acb8f896b9454c148294260976fd07dcf478c955ac583abc65a0e3f63696856b15e249d134451b69bbc2b43dd5a72bf63696892c451524a24aa37ec4de23dc23e4b03091396b31b0c5548e53f423daf253ec4da622b3908f35d2d2b6b32522a968ad92c45f632c62bf4629431b0479f5e2689225d9af2582b1c7b8ef888af31cf78da261f669a3c6998eef20e89a36af1a67a9fa15e63c6e5b713a92549d131f631da71b438a3107699f73d11d5a9e2475a6f70cb5a9e3134c8779257bc24495ef1b0fb1fad3928d31a6a33de3b0716a315e313948d32ccc53dcd720e344c58dabc32e2623caf8db1e0a25a7db04c52cccb25a34ccb5a92511d50cdc8e9032828f92b4d82f70a334d8a146fb08f888a340e2ad360b5c1ee51ad4d368868ad483946fb60828df72720a78c1d8aaf0f16287ba5d9646da6ef0fd475823de5a40c51c6cf76990723b131ee89c95e21fb130a13463b07142475a31b0af23de240da6314df2582b1e7693))))))))))))
(br 100
(br 130
(br 91
(br 122
(k 9 17 0x4ccbc205329f30c4be367b9521872347c264c39f89930e931b598265671b13e61bdc46e92eb8bcf44f6369590b4be7e81895a7ca6c0e1227e9f4bc12d3f4d21235e362a31b2a2f797cf62e27e8bbc445e3684a524ae72a1619b48d81872fa4c6ca4986f70a494280cbc80b5d32285873f598c36384b93b7b848acca175cfc5450222448ace931b8b852676978a8a92919fc5c9981c7423696bc427cc3968bb8ed462e1ef0d40c5d92e176c336c5d421b4598b0cb6165363a236710db4d4fc5d222729f122b323b031398d9397bc3532c51620bf3f40823e7e6d5488323c6d0eb47a1436aa47ba3616d1b35e7e35cc50be8f75a062e05f9fa04789031d2728e817e7e813c69a6d8191b4fc1633f479320bef74b9c49ca24699ee8d83b86d9e97e7e8186ad43f8f746c75c95014292e3ac699295451940513495d72f2371f0eb91a3ef7548699771b13997bac91a3284a02f70fe75884a45a64b8b129d017bacc1a73d8da3e404b17baa65647c9723e7bacc5993654885a36899b5422a492acd633f6384baec639770911d40676406562a596f723a2ce5a2126d0a12649139952b39ec6ca6a8a27e122849725e4bd572467a92a7ca9a8bae2e272c714258aecd312f31e731b28a4ae7e9488da84919cbde1a45c9794392acc125a8cbcce49612eb2728c9512c64a4a485a5f39869392b2aea84b124b518ecfc8f91b1099bc651f26f1713fa8c953e103518e92b4dc59c956224b5197d36067d)
(br 117
(k 9 14 0x8927aa111e30d1724278c951222f191ee90c048b890cbd3f45ebb253ea7c1957e4789eb0d422271925623e7f01494faa9212a483ec5e322244093f4dc409532fa89174be42889f64b0320234dee1f5ae2028f1012c67e7d5488e91d92a3c8912e548d72a3254f9f62e24a8924a7d81ad44be6e4860e1b49d266922b2852366f1f5091398e8cb4e9512442be7f3999709368b08df2f13b4bec284a7cfb179e8508849c48ba15233d151195222a291215431d11e32c8550a744e899a453e509362d4912f84dad442aa4a891741e7a91388a125c9b9b9f632e5035a072f2fc27d034fd224fd36d704f98d22b312120a3a2cd2222e9f4be2289088a153240c97cfd3627e7110397a2f5120711177214f9f64a4bc26e66551334953f591362256a1aea8cfe4a0fe5465e6b2cc908859fb5d331d12f4fd324d8f7267212ba26e662ec852a64b3f4f9f602bd13a4989fa72778588f1644c9221f52e4e9be3a24b3f42c2067e4e5258bc748e91da4899276421cc9926c90a750236cbe06474c349440a42991098b84ccfe164dd3f6184cd244d86db0d765e915989b272858a397c5c25e9b489034ec943f97e49507378bf858bf2429b090a065f9ba4640d7f6113f52489d44666f97a657ac5)
(k 9 13 0x48c342467f190b31363ecfe3309081c7481a764a1a69130c29da68da06d70b22669fda48bce5131d2462748ba463abd1121773f46d861373f2b31b6bad61a17a9b0a35ea069122e16a48c6d3e16a7b81b5c4cc9d13346e1a914f89159b0d8af101ed07a8b967a4ad33157178c94941d4d514a6ccca4c6c8da765ece61a52481d4481a9286a2f39628959971912b4f92b59b16121ca63ccc31e6616663c765e31e475b0e59e92d51539868a122472ace92166e553c6c8689772b2d86f709f2cc2ed129f966bd8d9211773f83841d2f4caf58e45cc725ebd09faed7a27e97a658e9b0a969895cbd171524bd7b3f5d8a94b92f639f6260faa90f23ea7c8d87d225ee2567d4b84b9f55263a758623b1722e1cc9fa2ab54f9660893fc544c9364fa1453d3e23e2e735ec6c2cc9f8d8b3485159d89d968b516a4e8bd42c742d47d216369f9fb4daf01)))
(br 131
(br 97
(k 8 12 0x7b5acfcbb14e628975abdc445534b94e2eceb25e2e23cbb3de1a9510b316365d8142859fc65d607d4d98ab507d2153662aee4211e25ce2b5132bb86a7c404978784fb149ba870118b3d3ec6698a678d88da7f1907da453e4bb15ee2432f21e9704aa7f19428e29f04ad0e92314669c4959fa3dd6b30952dac5908879ec97bee1a3dc9fa26aca74879eecd538afcfc4ac7c9f8e29b21b0b21e8fa2ecb242eb4b843636528679fd3c3e94232c7162d64eb4faa45092a15f9fa44952761a3349519a9d808a14947d8833ed9a3ed2b0d26627e5a1ee5f015489693a4ad247dcfe16474951064b922429333ed1ecd1ee7da7632c7)
(k 9 15 0x58aec315769f07d5daa413f178d84b602a39facc7b93f5184fe029f5daf4e5078c952a509331433f8cb1c47893538bb8b83da2ebb13f45d76a75e9ca1a66f2369342d8f131a62d6322cc9f6284dad414e7f8d8a4c6c5dcfcf7599374b53f25b4963a943dca331cbb5291b18e69c54bb4daf6031d0869139f9ed520a9465ee3f9ec4bcfe9b11b43a8d7a1ee7b07354c6c3e9329b4f88710ebd0c7171254d8891259dcfd2145e029f5d87129c0fa9f4dc949d851a7e3687892a6c1bd1e1466f539174bcee7f0108f8dbec7dbdd662cc3fa9c7da3c6f07f5394f43d362a44794f1912380a6e5e7b08f80880aa5193e8a92ed4213b929f44292354cfb014da7c4d84b9426f59c2d8ecd13e6397a0d378a556631c9f1a6255e280acd323342759a11b4fcfd0abd09569891a6cd359bc64a13d3facc8da8c85b1c42d66d38b83c61a34d7a0fe87a7f01599ec25e7e1e27f8d93b1c519242c57ba7d6a3dc8693ea334c8691b3dd3eb51a6bd09f9ca7e13f3f5eb1df6d71ca474b53ed2504767e8f59ced2612643aa4214b56baf4e52424e5217d8a8d25219288f16a671fd26b39789293f292b5494deb385857d3f3f95f4bcdeb323a588c53fa5c2a4b15d92d2334911d9fc945465e1be7e96a55668f8b94923a96c05192333322a2db2f9089789ea167eb32ee32fb21666837c2d2a9e848aaf394cc5a9665dcfe33171175d93f0fb4aa45661c47d549214fca92430b5ec953eeb))
(br 101
(k 9 15 0xc3296021192a6668da3dea11b47602a51162952ec30a5968a528c14b0161a5e66214a98d8a58190112f3b1328c98a875dbd49ea4a10ab17a8a1142bb08ea3d0a4eac6321f5a6284929f552eb4fc5c295862244295222d622724d9dd772308b2156280a95ea07d528794aa12771763d562698a124a7d54c5dd627c4faec498f63d616b523a8494a2a2b52945462e5f2129b7aaac348a54f8a1485114a9ca1d4868f5629ca7128450a4288a549693a729f552c34b886a6c8a94a1f43ec3647134240faa94e92a72b0c5352a5290345cfa1525a92af12c61af553c3c1f62684845aa4f115297254e56182329aac5161170f13f1b549772312a2068b9f552977a83e87d4f986a9162395424ea1c1f5524d4a94f895a869761c3c2c50e284a961cddd6bf11922e8c98a97848b10f186a06b5232a9047c5d6a45d568912b21d562a51d8ba5dea0bf54ccc45cbc54c854a9531f16a4a98a29e2e465ca8921a548a950e1e09f53394a98f9331e62e976185898630cb14ac5ca6a3a7a98b033943d91f619012562c62ef547aa54a1632116a61b9411d8ca3d6a2328f58c5c879268b88da427f266bf61aa5d6f7)
(br 136
(br 97
(k 8 12 0x8db5c56e371709787a2eeb2863ad522a4719abdc6382a53a66c3de210f0f1579ac5dd72508f4cc47c6e2e6b98e53c4a99b351674314f8d8972a63e3ee5e7b7bc3445c4b9774321e9b22e3ae1e2cc977bcd52a21e7b98ea74e847c5cc726c6b9ee878f718f0f3d9170951b4ff0f47cd54a31c9a98f0f2669190d4d65ef713a3e94a9954c0445cc799a3613347c5dd612f1f19a4a8c729d3a31d4b2f13e27e5e224bf999170ebaba7d1f41a15ef1921e5f88da95ae2a5214d50d152599edeec5)
(k 9 16 0x5994e3357e991665f83dd664058ea5479a435cb35f8954b8a5276b33ad1eb11521e236a55662a43ae2eb34791f19a4e98b17518c71765f84d92aa563c4c2029b6391917b014354e5f90d1ef1914a54c0566cd04daf54a46d0f07134d16f759b5c12b1917b015984961e495a6b36b84cacc2f4e24a8faa95fbae5e4246ba1eeb45c0faf1335672519a40dae35dee3dc47c5dd71916647c356287092c3c8f598b35f8d73dc59c5c31ceb8ba3c80a12295ae20292acdd70f10f3dd6633444b5d46bfa98f711e5fa1e75d1c4f61e5f91912566acceb47c5d620bd6b854c058ea50f7669aeb30d73360315119598b32f5aeeb97a4c6b8e57b90987847b5c35dee75afc84c3e8e254438fef709587b5c75afc8f8d73ad7ea310187875ccd1f7b8d7334464c57ba948cbae2e8fa990935c11ef78c88f86b3419b178cbad62ab0954258e3ac75c94639d701878c512380b342cd8b091195593d4657eeb7b85e87f5391f598c74347da55633b10fa98955894e2030f46cd33dd672323e2f50d9191f9d87bafd1fa3aadae2cc202a96683ba8c2f4e24a88b3e951394eea975afc465014359aa7053c352521a495530166b1c868c54a8a5638c718ea75e90f0cd389a6f759b5e5e7b1011768923c4a8fb62a8e2e1f6c57b9191ef0d08f26e1e14f3b7b89d23c852a62f01668f74944b53d7bb16121224cc350110d3891b3f91b4da544a8f734d66a50a8c5cfb8d919456062335d27a9abedeebd1154a912488f75591b34cf75eb15ae2f480aa5191358da029285ebee5ed72020478774cd4e87571764c9665445e95269c84fb4792c3c9a93326735808fb17e72cce32f70fe19a5ecd4a90bd448fad3928fb1f4d72cc4aa8c4e8e25149d4a84720cfa8f8cc5dd69f))
(br 81
(k 9 14 0x9f89f59d1c974899a46c75aac1133b8da7c4ca1221296aa2eb92c2e6ebf23e0f652c6d2624afb47c3891e4ac6d3e42419afb9fce52585b1c6391f59892c4c5fc0d2647d560b53ee328e89fcee4b0347c2d4e212a7b6998a2fcd3314992068a94a47ad6771b4fb5c7aa423d4eb8c9191165e93ec58e863cec1c4c56b9d6294b59da7e36f713380a7a628de3d50d34c6998a938e8d31c56223c669eabf85847966f511e34d67011667114a6697e5da242cc93224e23aca535cfe27aeb35da69514a438f54751235d0938b153e315132324758aa50a786a32cd0c59ea32eb1190ee2ad2ac534869aae3a464a11c562d71ae274a53350d4489ebac86a7a4f5a6d74a91d35d8a9f9c8bf1ea66a7c12a9f6b95127a8ec6cf12172d7a863a142326558a1c449229f66acc34cde4a8b142d1e474b16b84a98a912c50112a549a64ed8af14fa949f91d4784852afb12269acc8c9a6d723223ab5388cd54a3d3eeb92c5c3c52a62880a963a2259a23262a45ea1a6b32b6fb75859bd42068dacd0e37b354e0f7130a79f93f59bd429c9dbee7e22c81a7e932329f449178a90b494fb0a137c5d66cd0a166866a2c929f6773d9253ed3eeb5f8c511d62a02a502a61ab553912528fb29c7da7c4590d7da1d66f522e4c8bd7d93e3d43162f3d12a4796621d8b1969badee10b80a1acd17e5392af50cd80c54474957a9491632529c85c059ab30a926c2a522b37a86f3c52a42c9b23c37ace02a563875ac44054a46ceb66acc335f61ee8dd344056a589017d8c55fcfe1a17e69c6c56da6f7598a734cbf639ec3dcfb86858cfceb8b8a563a4c8b96a225f617e7da548d9d67dad4e22cc4792a434e2b5698f722f1b242fb62a7daf2f)
(br 76
(br 151
(k 9 15 0x4743c501618674e50159bd421c778087792bac292f522515618c33d566292f51e2908fba88b369c95d7171d612aa520221d8aa918a54a7d862a47b152628d3405ea404a9242c534dd6870916287dbd4eb69a7d66f705b818e646d520fa869f6c33f8fb2a5761f4b36987f34c92a1a9b1019a937131520fa9f2a53669bd61e202a51e2cd1eab30fb3f9520b37ac6c7a99afb9ab0deea7033aa5030c543a2c62aee2619c4ec0454bc5863c478c3490a859a26b1b48c53842d25533f1524061e1234981acdea284b30e29f10b66866a2cc3548c3598a94f9dc8197a3f8951f4855492162818b51405532327e6a8775afc10ab305ec2c9b3153e3d5667317e315f68b8d87b17a9b10b42acc53880aa279599cc1cc4da160278a2e1e2f4b313ec57b8438ce22cdebd0e24d8399c480a4a9b5ea7c4593ebf10f3993615187a435d2f616b37583d4eb4fad40fa7dbdceb4faf42aa4a9e9614e5eab369b5c6b94a508a592807d3354e713d967614844d54e54bc61a26c7d28a4eb0c246bd4da16d7474255860c2bd4d847c4d5285a9602c7)
(k 9 17 0x7d7a99af10b31f5eb010ee4fd2b47bac0f17a99abb4487340cbb34d663ec7d2cc54a3dd71713aab8cd9089f474c39f91d698a8c745d9f69f8183e91d44d3a27d9af114a4e9eb0187a9c3362e9987aaa4b30f5334ce9f243175d885b347aace061ea668b361bc61e27ca1a1c5993e438a91f4c52ccef4718631556212a8c2d673775afc809e23c6ae23e87b0c9f90f38b34f618701528475e280a9566c722e16652bc58e166f16986193f48cf629617011663d89522d5631c8b61bc61e2d4a503db4e7685ace0621ebd2fc43e1643c85a3e2eab0ce5f8d38e90f85acc4861695a2e45c5a97b239fa7dd6d717e63859b5cc79d8871ea84a9c5997ef714e5f84d9a73d59b5c92a1a80b1e460d359b5c26e02c71ee63a4c478d353853b4cde31d27178e9170a4a1a6f59b5c35e02c7858394fe4ad7c2566a5487d3947da1a953fc5c628955494e294a922ea73fbdc2156622c8ba1d52bf1213f90a3990f2fc17c7f8ba951619c8b1cc4dcf566d712a334bb4861a3ed421453fa1ea980b1d860bd859526299c3d4cf1f0eb2fc9ea6eb330cce21af53ac4d50d7aa132330d0e1fc84d1c435368490d9ac8d4f0f04aa1ac37d8c380b1c2cdea2a59a758911526389d3366aa761bdc8698a8481527d0fe894e87da1a7f4aa9c91203152029ed5d864950d668a71165d8c54893553c8c8921662acdea0bd59d2434d672575c5c45895274fb0e7235385f2466312a62cac808e24352a48d8a7b11d3892ad35a88524626e7a730da2d4858e88bc067ad3598730ab3918a910c5494e3511d67dc8448ce61f50b015eb5d3f1b))
(br 71
(br 146
(k 8 13 0x58952c746c12ac7a8c3d1713e2554e1f5522eca910f63b35633f21e2a30f1871b8b869c6ca8c3dae23285952b163a9445e36214a9878a96391f0a7a4c3c85b1c21f0b13f1ba8a3317488c718e42ca98bc6c1f6a210a4d336930f58acc2958e13f63b0c2968ed70f54f96254587178d8d7266a38c39fb1e12fb18e31e6627ed711d30cfe85953178d8a52ecd716a164810fe69a55662154a0f64f9f552f51668690a27ebd186c727d3618f6954b361f0115234dae2a58e1a69f8d8b313b9fb1e3e0bb4f8f5294cd55d1c1fc9b2a4f631d4b2f16626c4da958ec387861aaca727c3e9868e8711fd9ab313e6191d5587f314a98d87f186c52a61e1fc3eaa58ea58bbc416a26b013c4ee9f0bba7d2f9aa1e1e0405a6b59fa7dae216b52441764e9233f8ca1616a7112a54a46a2274a978a7e2eeb)
(k 9 13 0xa3d25010fa84986870f53ad094f98610959a1e8ebf1394d53e1519e8b3a4bd65e1fc335eb3561a9c4eceb4f8f526a54b34a54ed4e19ab519afb0cd538a93356a3d4eb7dcbd66f714331586186b51628c9a661a9e1a294a75e90d4d45e98abf139a389b97856dd72f51e6afb0fb5e830d85514056ad34fb5c86a3235c54a94435199fb0df62c43eaa454a545d87d54824ce2b10faa966861a8427d4e7daa4db3f1f6618c3538fb4aacc476923ec50b0e7254a95ea3344faa48c87d29d532f42c4365ec380b1c75838952cd7d8c314a589d661bed2a08575ac4a11fc3ad86712a67a0e230d4e890fb66acc6b98629d1230ccd59bc61a2d4b113e63a9463aa458952710b3868b32eca93c65a214711fcbb2a67a950a53366a0fa27cdb4d54a9dea1533d2ecbf2126b838d25ea9f0a5586924ab0d8a2cc35e2a9f30c24e3a4f5867f0cd2965e454f52953ea942e0317))
(k 9 14 0x1ca34d359eaccc3212728b361cdc495095989161a1c5d8eb30cbb4a85488ebb5088eda4fb0eb3d66b3d2031512a2564a42dea1eb519ea449e8cd47602bd0eb9e8eb92a02d359c5c2a49f5083ee9a3edd654a1c9f4a8afbec9345c9eb0c8b85ecbc52632cd0b1a4bd5f6524e529278cf586871d68b9863ac0c65fa4bd5f69f59bdc42e8e8b9ee4bd0e10e916188c8879ea55623ad3a42cc328e7b9ec819158b8cd59a1d4213d7ad1cf70eb3d51640cfa7da2e8726e4f5ee394b345d0ec354937176873dc3d68e471225e8c39b88b8bc2c618c35993522d473ddd617a8b9f9c44e9d64fcbb7aaa53ebf1520a93dbd53e494f517a1eca53e9f7014d81f74d58b0c2c4fa8f8da7dbd52a187231160bb25bd4cd4f9866d080aec9b4f831a7c9b61a95421f6f503fa55f6729eac31362849b7db341224dd25ea80c7566c70438f6a15f858a5452a2d86284475ea808bd4ada458a023c4619fc439493db4d2a4647f50cf5660fa1e2955a8a7c8d2f5e9ec4bd7a8709ebc566c34d91d122cd24a8eda426af192a121227f34e2f3d2321ec8b85afc3e9424a895318e227a9569ac43e9018b89fc064abd1a61353d808e24d86d202bd13f1e603213e84f66a6326c369fc5893f80b4d2ab50955a8710fa3698c4ab4d621f4951c4895ebeca481c4da8ea85ea0a19e93b4926a6d7d93578b0d3ed7))))))))
(br 136
(br 119
(br 98
(k 8 13 0xbf2ec1a72f3dc86afcf6b3176598b3132b77b8bd24e995fc741ee7b10e4583d9f52ead5f976116f734d5640cbb5bc4c2772d9e9271664fc0c4f90ed313ebb978d32ee2613b3da7c3d88745acccb1354753245aadeea50e53dd032ed6e5589ec5d3b1264fab44edee81adc5ba448596e731965b84f4e2ad55a1d2e10ecb1eeb71214faee0e21c475cabf3dc1ce3a394fa9927a0f7272ee5a9509f5f9ee42ce621e7ba152725d0ead59834d2e5dc4c56a3a2ae5af709f3981b55a1b6c6ab4b9635dcf54b09)
(br 114
(k 8 12 0x55bdc55c5c0f6f7afa1ea713717a43b4e062aaa789897a1c9f2dc4f91a4ec257e29c44acc2a48575addee7d0bf5496242859a44eb44cbf5e927166eb48475afc40d571344896c4c83967090ab9693aeb4a869bac16f5575c843047b53c4c276eb4f8eb5b8b384afcfb2524e759273ae5e4749d96eeb5f883aa493aad170528fa7b81a9e2627c8e9d6b32dc4756655a2c898cb52847aacb775c5c9c91d49e8246e8aa77bc642656646d4e1ed623dd651ec3dac5564c455d163a0f6bf2ec3d91e4caac40d82514a29269dc6d223042c9ecfaa78988dac5211824c87b53c4d370d)
(k 9 17 0x8f32c931262c4f74f98c8d88f1127b7b869916930da9f58d3427cfa27d7627c8f212c75982c64e81a367b9ed4f3b12f202f759a6423c9740e2629c53c6453c05eeab12f81869cbe4e14a3ec0e2643d2740c9ea26a518e1655631e16c11034d9969dc1c1cd3254d472073b83ace1232c24e0e8bacc8baac599568f242978573c49528e8b558b2a83474f52f59a1c78a0e97884d1d0745e429f02168f559088754adc26442a7ca93e8f126566bf7584969a4c9ec8dadc2fe4a166bfaaced0b101a295d486aa929f49789d22c9758a2610ab31575590a6ca29092666a1fc9712e8b17e90a649085b93e8525d624ad7f09aa91307daeafe4aeb25e29dee4986989775a1e81a36b144cc61b49ebde9a1fc699ee9f25cc7206939ee8da9e761b55d4c9133dd56a58eab45493e4a898b4cbb52875cf53144c5dd3d360b375a545855aa58b856bac3acbb978f74fa944c53617f3175856b4c26c7b97a16c72ed4a9920612f81cc53625f0343c5590f3dbdd4aa79a842a4c5ba6c42a7c69976a52628085b98f1b49eaa17e7bbae6a2ecc73dd4a9913615a791564f4f6f752a9e3a2fc26cfab712f44d7622697aedd72d107758eb5fc3c1ecbb17eeb97c9c13f572ddd61669126c9b9a6a517eeb1d64d8a53acf22dd8226da67d9793116e7d516270392af465887539564957a2772529d1714eab4a8266068dadc93aac49e4abd8e8a72a4929164c8d340d1b53a746392e2474545ab48198e4b90345a5414e4796f3114e5ba253a22c5dc5ca74aa443049325c25d5a8b12e7b5f86091e8da2c7b95f48d164b9ed4e25d6e25ab75d9f62640c53c6c8fa46979239082dc9758cec69cbe0631c3c962a78dc74458c74c92140cafc6d4e4b4f12ecabb4c55d830392c4d370d)))
(br 123
(br 98
(k 9 14 0x28cb30cb72a1ab704cacc5fc349bab6bd4f83188f18d32e514f38863adaf56f1d047c5c8b55851af56e1ec484e53d9f57f132622acb72764390739a7e42196ab48c27d0e48a5e2e8184f9573722e9a9c49559c2415287518991327dcec9a86b26e8b99935849357dab48d8389073350676459f6a9236359413d91627b0d4d5f6bd4f8fb22c214898ec8427ca326e89a2d122129f4ba63350ee4f9524592f0d55b5c598fb5583db5c3ecec8b152fb4f8b3146659668708b5e89922cfb54aac20d168493b1ecad7da7e6a2629baac465f69f8189f13ea307dcbd0e4facc4b54147aac4b5524b90ecb8ba94659324f8b6a149721a9126eb589ba14973189aa149726a644f93d1ecfe215275f92e9559846ccb9885fa2ccb89c5c8bcb498cd4658fb3d9330d098a7e360c7314588325cbf3d83da5d974d5489732c9907765c5d4a22c972ae7f098c3cfb4653721e4c66ee5a684aa5d232ce7a4849ba46e58ea14152955f8a94363e7b0a93fb2d56c3)
(br 114
(k 8 12 0x2ac55a2c4394a46a9c46c7b32d4a10f9ab2d4e55b0c4698630d271835f5387f1c5661ecb332c65b0c61d75521524e93f5b29c5495f47d22cb10a57eb62a596eb5b9f429cfa29cab4b455856e5f5d53a964e16e6329417c714594ebd14e52aae3a22eab22e478fabf8989f11eab17e55a2c5b9f45188f5583ea3d6f177585294e3ad3e8d12a4c4539573513e5fd15129d14e5993e4b55d948eb8b9f44e89f2fd0b1d61c644c53346456d6e2bf1b5388badc53545afa9d9612abf22e8f29d5727488ab17e55d7c4baa6262fc54b2cb71525994e4f865cc57e4e5458fc65870d)
(br 134
(k 8 13 0xa7c4ca3a5ed707dace5e55b34304418c753a2438af5222f40f6bfafa34d315b5eade261944f96e89618ad2fca72ac9706547847a44e21c55ab366d1496abe234a90aa7da6422d5b44c2aa9ebe968932a4a77dab5ae2fc8ca9c896185395629d2e2a5667115b2cc2aa9ebe2cdf6ad66cd455855a5c5fb06264cd2d12655aa5270ab5392f4591b7dcd5ae27c8ba3e4faac8b9f62ac34c5d2f27d1e4bcf6b341d9a097334f7352268f97e47d561332f7ddad8695)
(k 9 13 0xb331c9f22cab16680d142cd321d66ba2cb34984f516eb1d64ddae991ae47dd73b4f8d755cd44998623d56404ad15a8494f3b4f95d237354649ac058e25ed315f9ac051981a9444ceb116d71aec74a919404c70a934e7a8cc5d4a15f99c0475a33451278084f91e8b11ea78ca963a11ec10fb264a714ec12a89ea32a714e9327c4489bd6d0aab8eb5c2fe26155f62567a2acbf23a9f80bac44ebe27e6e7d82fa7c7f0e643cfe959e844d1e4492a8b07347839cbcf6a78c87db1c318feb31f64ecf6a70f62a51e3faac7da7e02a59aaf42ac38acc45d1ea508f29e2e2cc8329c71ae8a70e2b35ed163211b450bd539662f45e8ab2ca8b1747a945e9172f566858084f9fc5993f4509f2ce8b03096a943ecf7453fb1ca9569192028cb1d17206808598ab13f233daf633450919ed4e1eceb4f95610e711d63d9fd664ec4656623d56eb047aad2e2add62141a61275a3d6607f599568f52dcc2954e5587f59af62f3d4a825d665391747ac45f91ea90ab4b88f1ed4a45d0f17e55bedd647d1b2a4478f67f25e618f69b92faf9c56630c9714e6191ea50e2b316655986eb8ca541571faf88b29e6e31cb37d83daa435cfe9f1173f8afa4c872ad1738ace7a29c5994e8717e1b55259a4c97ab68994f1711659aac84a2e1b54e9f98ab66acd))))
(br 128
(br 102
(k 9 14 0x9dc953f0313e2c7150cf255384ab0c42a7ca79583ec942ad2f92a9e070f09f75a1e9384fab443d273d9274551ea91273d92747a5487a4e8595854c5421e5e93bac22d5a4292ab38188da66a924a2ce8b2786afc27dd610b254b61e49d1b2364964e95868a72cc51afc5185ec950a9f81b5c46ca32ec7f5397e49d0f2ec54c6d1e13ea326657e3614b252bf15938bd2549f87a3c862ec2ce5e3f97e2553ea311b43e7aa28255670f9291b49d0f529272944fa348d916a98aa3cb211b43d66d72464b966bf21e8d95143e4a2cd3346e8a9f42c5c4953e24abd05e9ee4aa74e8878feb30f6428bd26687a14a3a9a6c8a88bb0cb245d7a8f528979d45294524c87a5e9b329ec4b90f49861c6cfb439c446d3e12b92af65e4948dc562e8f5483a8a714e715e9ec5293749d2f43d66931f68714e9f10f23d0ec31278a91549e4aa68a916671a2c5d2a22d0b09b87a1657e5e7b23646d164c5237da1c21a794da168ba7d5ac7)
(k 9 14 0x1279a84fb5e0644c4ccbd8e3052d1ae639074f88d8ba8c1866bcd61e21e4793e8d26a4a9fc4f9ae27e36a98bcf441d3e539ae22c3f9533d8b8994b58f2f8aa9443d2740c93b1d4a41cb7206878b393afdd616608b53cd62e4d53e4bd8ea517e4d4b797897a7ca9afe1e83bae2a17eb317f0325e4db1e3aad135819861671b40d6e08dd7d235693a9b30d8e236c38b8255872f0a714e63d3cbe31c9547c4c4d53a5152a27586bf939131533346d0325a9ac9daf0d24e7587d0fea56b88da7c75c1c9a8a50fa9575c3c08569a7e667583ed1e2153f178d885085a9a949587b5e7a14b4f22e8f117529d69f51818f3581883d4e2a0c72deab038ea6c45c9ac3d3e2ec81a6c81887879fc5dc9d4e4d5152365dc9c1fc8da069b35c758ea5115085a9c944acd61e04dd4e47255bbac8585bc5e364d44dd4e1e27c5993f357591b0fb4fbaca9a6b0f45843aa48aa369f26a26ea6a563b5e5e31c8da4e6b886c0d6e21d8f2f0c79aa369692d4d64e8f8988b0fe2ad5146d0a4c5522a44c61eab1358a88544a7d16d710a5492d4552b10f0310e455334b53f359789adb4858999acc61e1669993bad7ebd))
(br 125
(k 9 15 0x8195d8798ea509514a9f2ce1e83843c858f091472430726a548a2cbd2169c5d3e43d2f51d7eeb13e6389a94a9f14b2f998bf1562962e951d6a931e1e81907126c122e9792f45d3eeb90b5c4be1e14f0f12ac752852ab49543c51d5a10e4fcbd2abf758eb0bf8792f8dcc481a362561ea56b8c712f4fc0c4be06574bf87cc420e34d4a9f998a914a55a144bcf67387883a7cbf81b5c2bb2fa38a90a3a29530bf6b97b4e2e2a60e2432f25e90a7dae1aea39c46baa57eeb92af435c895e885af4838c313eeb8b860c5c48af5af3d4a813d8bb4d3e21f3d5398ea517e63c240a569cf62e8397eeb13e27e4234d232ac548fe29d1a69c5c45dd68d91769a7e7a247095b50b43d175fb5d5b151a658d0727b0f13d8bc6d8624a28ea9a1e7ab30bb4964307848b326a56e2f1b22a28f0f59c257e21ebd10ea911b54b0c14a8b87aac22f3d486362b445af60648452cbda69f2368181ed16ab2a445ab62abf13346d3e27d2f9092113f1546e2e29a8aa7e06a36bb14838314958bc6cc76192125e5f9561e462a2cd34fccc41e76a3c0c97a8e122c5a7c6daf0d21a3ae2e58d032631b22e4be6615192cbe07071860734ab0cab9288f19c738c839a5459c9612455030c34791a58c5c58e8e56cd6630f5391b40cb313517a54c949543bac75a4a3ad2b1f0eb29d7a548912a4ad598b318697935a3bad2b0f09d988b34560656d0d4c637175f8878fe952c44992f43aa447a1ebd2368191787a9c9d9214365e2c62ea31d63ad2a08b75a1d5251afc45e1e43dd6ab6b842e6a46c54c5d150b18bcd50b98ab421ca51ed2aa2c644591e858650a38b95c47ac50e21e710714ca558641ca6aa65768f0f3dc948b94f83c358ecd)
(br 120
(k 9 14 0x166559322cd235389f4860ecd20642d8e31e5a18e484a783c545f98e49d2f81c76aa334137218e84da559b0f9eab413e63cbd351f495529135742adaf2b10724e699f5ae529d7171ae2fcb723e8ba8a3ea7dd7211665292f25eb70872de5ebf758bf21c2968258c5c5fadc1f4d390a7daf0356881a9c9f2cc157034d90331c6b98e9bae90f13eeb41c42ace42ad2062b58e2b566711ae35dd645d6629418cab27cf2b31565f93eeb878b321d171369f83a559b2520e41cb712a5497abf9385eadc4bafe261572b1162a49f3ec8422d5683c5c2964b036b859952bf0b38797f3509f8392532e1f21135b68549f49d92a0f1761b1444d1d28ac791862a44c3216c7092a5566bf93892b34264d3a2c8e3e11eb1162bf4bc96a7248c4a98a22cd346a5e8b1305dadd8ac328a9384aace6acd8b95507d59c942ce4a9ab344b91746d6649d1b91a5428e2e2a58646d0353d2f45d1622ea32dd22c56b8b1063cee4a53cbcaaa4a1533b26d2a4b58a69b5c25c4faed8ac312d4a92792b360f0d)
(k 9 14 0x13734e5f3146498a129f1173fa5e1633b4bd3f0721258865c9453c3498c765eb714e8e8cb0f643a9cb198c3c659260e67d31453c34cb5b931559274be3a25e8bcc4868933eb06262cc316773712e62c5e12bf12a1672512148e4a9f1154853f1f0cb9a895166bf14790a7e4b0f15f2dca08831c495afa7e7b1756887c95ca35cb712f5fc4c4bd6e19a9f6b8cd39432dca459332f5f897afc2fdca7d1cacb87cc42fd9a0fa87afdcb1923215b2f5b9ae07d9da1c5e81cd3a7d72adc17a56d550e3944f94639af56f2f5f92f45cabafcd787c960609f92b348a88724cb79292a495664543e933254fab4529328484ca12ad8a89da7e4b031a608fc652a15aa5256bf3d4959a15f9ea545496e54da6ad8ac5c99a4a08769c9566113150a9cbda7255b89e9f42662a96ab48ba5487c953ebd13e44cfa4cd178c8b31761f57a9f059cbda6b792b960eeb))))))
(br 133
(br 122
(br 91
(k 9 14 0x25aeb07d54875c5d4243532e52823ae764fc63c54eb94878c6d3f13763c549bbae2e434d33ad328d1176393b10d3eca447c5d4218e759a68f4fc46d034fc39bacde40e6f174f96d18272a4e819239f8b3395a75d0ff0d4c9749f9de2ac972a45a9827893f27e60ce50a5492eef7589fa1aa96989b2729734d8f1314245d8a2256a2d48f927599ca9909fd0d1b42c5e3a16148b1499112b5868ba89b94ad4639cb0912f4fa6422a9897d3e26eeb5088fa7cc744c5d1aa32628489747ca1cfe5a2932f262968a392d64639464bd07062d5254251b4b48d9664b88ebbdd75544c938609bd8e4b88ebbdd68f0de4192f3f9d8429bc549f4b52066390d54cc48dc8c5692342acc979deeb1de979491b1072708537acc31cfa51b044993e1bd1eeb25a23c39ab686978bac44ca2e619174248ea1a99518868a3598b321aa38bcbc59c964e09954cfc53cf6ef21a2a62e5250d45d667f1664752d8ba1aa38d84b65e4964e30c7d23a999facc2ba7b4892525309429094bbbdd60db3b07f25c9a234ad4767f172824251a4a5415698427d0a4688d1566d489bc4fcfe1b4b33ac8ea1b3f304ca4de2a47522a0a64598ef4dd2530526419f606bf)
(br 99
(k 9 14 0x1631d166cd0952c5861534943e2e254a90a93e91d59ac48993b21f1d0e654cb562a592a3c6688f93e1ed7ecd849257d9394942ce4b2f3787dce48fc942cd2a92cbe524e5250599be8292cbcea0dea52844b94247aa44bcdeb308d17e2a5992ebf8ba8c8f88fbec9fb35139ca3623e87d0c66ce4a0cbc879152733fa0a127d95c5241851e518e7419790f4bca0cfe726fc1824ebf2932fa0c941fc2493a7efb11d9b9319291b495371b6124e5257da7c519378d84a8db15978b111547d0497cc64a6f9d91f3bca0cbca09f73f12f8a92e8d27e77a5ea524a4fd1f3bcbf2932fa089ccfdf67b139939de4e67e08f3692da4d065e6f9485fa8c87a2c518e697146479158d839a3c545416b8e68b28e5e6f2369792e4bc978a91b9f85f22ad7458a517c9751897cc497c54e69f8bab49ca629282bc246f1134b8e67d30e5a12e5756852a2c5894ac30d71cd16ada48379872d284a511e1cd16ad3684b97e495267d05897f5d3e89723d5a36c2493a7efb12a49a3617f274fcef478a511f419792f2733f519be76162c30b161a5c255621ae399bd5a2c5130e72f52a2c5f8975884b95c49e5ea99bd2ab312a2fd4225439a1a8e9f56228489a3c9552a4c3a94a86a3a1255251e6f56a8e2ec1)
(br 107
(k 8 12 0x1350cd4f97f0308b1cd3f17045c3cd3529d613e4557f178da3c1f57e1530f40c54bad9a20659a1abf3363621b1b49c549670f97a6443cd349d663acd34f896aa2794a52a43503116ab12e2f9273f850c6cde87acc45dd645e369f6685987f22e2f0f13e4bd2559bac24e870313e599154589aacd0d3dc6d7e25c475494292eb312e9f58ab445d16588a111745ab57e3ec7da4c95a066f2067521a9921e24c8b5fc5d2a12e4c8338e64b49d2a4d0932366f9d88794137a562e4750d4c9e566c1)
(k 9 14 0x4d966568c34ab043e88f5588f50e2ecb1626683cb34fb569962b45d0fe398ee2b4ab27292a5eb333a5449556cd4c866c0d0f10321eeb5995a4b4fb51cbc8a915146b381847b0c4c87347ace1e16656cbc2ae5a56a8c98a82cd75c94668de19a918793725442b35871b2368192e2951546c4bd3d46cb8ba7c4ec97a6487d5cce1bc668df1b25a23a5699d6225a9aa82ad66c3e2e3052e11775a3c23c7f7592ead1d68192ec1559032465298240d2e9509b23c678789f81ac596ef0978b9371832781878c5c4ca2ec115a3ec8b30d5647477cc46199b354c85f3042db2e2f0f2524c6825062a22e97659170fa5760c0c3d91647c96bbd2e9b877a066715d82eba188b0eea30525674193cec81859d0451bee4f2903bcfd1575a1e22b5d1d67781828e1a77127030ceb393a64498a909336966ad304fe4c5153043c5414c95a5b53f3f1864fc3d165455d2cd1530496a2b3f22a599832751c5e5e0671dcf247aac669664c4c12cdde9910a5488f8a88f11e8b59856a1583170ad2656607d87a65deeb0a0a2d5a548a0ab62a116ad28d66116ad1f58226422a9933ab4609f66f031d628d02183174a952254a30fa990fa8f59c9e4a1524ec995999c28d321154fcec4f8cd51a64cf37206494931bc33a6567270a95189113d3e2b4a909e9f26a5495b3f3687f28c4f8ae915989322ca3608b8d6c2651a42da4214952b5e3598ac5e36bf))))
(br 128
(k 9 14 0x304cb4bc25d67072dcd73bc839ae3addf3b21e6baac14b174f90327c75aa56e1cc87a069b294eb779034bc4ecfb216b85bc0cc718e31d8212b0f3bcbf59c24779174f89963a944bcb35b855c3d074f88f08b4cacd7e2dc4aaccbf77bad5b250bf599074f8bf4c877a4f255587d8b84093f1722e90c1c3f90746d3e89b5c46d36ef5a845d3e23c9963a8d4b1d1a6638206b725e424abbc44c954cb1d3645c2757f2724e97893a652ac76184c93a40c60c9d2b2518f2f0991329f4bd6a4ed2b1b6bc344c58e2ddd61fd0f16e4d53242a7dae31c819039da4e63a944956eeb18e75852cb4bad797893a94eb05993f253e94ad74a897adc8eb1c4f92d49d1d63a945bbad461d6b735c9791ec78984f89f2aa652d23b1b1662166210b474dd27aac9487a4e86a5a1330d09f42c763627498aa423cd246d278ea164ad75faf455dde5ea2e21e37acc5ea7dae2f58e2845ea7d7e204a2a14892552521a9d97a8b9372132728b178d93712a549665ec9c59c5e4abf25e5145994b258b8bf5eb1d4624a2371d25e8dd1487c962e9f09b99e7646e2e4bbbc3ec75d16768b8459d428c8ba2c5e3626e93aac59c5e4abf10925e2b8df41969413ee8a2942cca5929bc39a7e2ec7569171365193ebd13e779872d1de3ac5ec6d3e63c960ecd)
(br 120
(k 8 13 0x63a0e294eb8bcb42f60f1511d52877c756a22ea311b5fa659a4b42157e65c74fb3113f3ac94d0d7e25e8b4fc77a63296381d58ecd1deeb0ef0eac76685eb1d4b411d66683ad66ef1a69f20ec752c5e5a41d0f226c713e227074bd8ea525e8797e484b583847c1c97cc62eeb8a88fa6ec70c7668bf242ab75bbc4dddf1b17e334a317f4346e2e334a30be9bd0d8f318eab44f8c35f85eafd46658b709f5ba3446ceb5f96ebd21e16e47c5dd627d4aad8a9072dc518ef89ce4778ef1d6bf3eab444c56badde8b0ad28cb78984fa8d4a25cef12e51addd71709f8384bc5d6e12eb75fb0e5ac518e22c31e0efb11b47889a54c55181bd1351b156f1717e9948846d6ab7147071327db1d3646cef143568a38dafc22d46265171df4327f3956b1c2d52e5547da558f076683362f0709d5b89783c9c4bcb15b97f1b31d870d)
(k 9 14 0x1098ba7c8e8b184adc4957e13f258b85064aad878bf0ad92a6eb79785baf4a4a42b30add065e47c5c5e92f909418ba7e0e11792a7c92adc16ec5a0a2e5062a282c58e8b512d5bc5e322cc9f0c51f65eb792c1dca16e2b4c55f903484956bd0c8ea2a72c6c5b82b68f2140d7e26f0314756c85af2584bac1872786898a4ea38a88ac1c28e2ad31ca8a84cc264b0f4f9094543362b0f091518cd43459c264b275f9150bf1cd830d04a890d0d3945ab42555a5eb062b0f22ad36b8e54345189b334d756c541473f669ca45c47c9c6188b28d9b3f86ce44e447c9c2558612b2166cfe1a26c6ba761fc86a3e4e9513f988a593a8c0dea39fb362b070a32b28f938116bf6bab45faf62a2ccc372849e7648532ad84851c5cbd22a296129966c958efb18e898ab2aa2758a92adc90a5e305562cca10fb215bc65d60ab4c85256eeb62c84b18e8b11255b9565e85bc6d6a46c56881a36b54cc863a9b060c958f1312e40d1b5f892ab44fe4291a658ecd868e52060e72175b14968a13ac4b8e6264ab75c842add6b18e8bf31d9aad30425d8a1ce8639606cb17e464c57289bab4c58e8bf15ac766c6c5b99a0aeafd2239b1490962ad335662c456932c752881adc5f98ead6092122690aacbf0ad5fa42b775c9612ef))))
(br 139
(br 122
(br 101
(br 79
(k 8 14 0x4c4568916294b09454528a56188929546424792942b4f215a71316120791b66aad80a1c3c94ac34bccc9193d0fb3b06d46a6a8ca1e021354ba1e5a11a52c062a1444292a18b333ea5cb0a9aa584aec215152950e618852a515338a5455460fb2306791abe4b26a6297e406be875dc6c2660f277adcf57625c295628b0a625aee9e12ebf0ad10a54a9516b12f852a2c528f29761c3c978564be43cd52e12280a34a93154a283433162a2fc37897358ce25d3ca1a9e5f0ad2366a8ca1e6303232988588989c67a8529458a545896e7d262ad84856cbc5da5423d0a4a95a4c44250a339533d3eac61eeb)
(k 9 17 0x18aab282468ab234a961a5456962156569a48d0c186ac4de2c4ad2965e2b45a95a8d3144b586a92be468569575f629bc628c32ac9a234a93154a14ac3a1c3d2e232a512e49932408972051a3e8728db192354ab5095528468858ca049391a8ca55d64750d60ac45054d938b58c8a562aac3ad4d8c94d163313ae1ea947bdc1ca369c445a34a9a789bc0e5e0ad9aa2c5a87952b9458aa43798658a361e25c4b9775f43c978b187c9c98aa4fa46c46cf707393b06bf2f25e2558648cc158c3e1a06d60a54a51024a87b92a58ad487b04c727039ad4da1b54a21ac14ac648a9464b8955da342347d1b6628aaa51ea71ee46d03112f73ac29ef7409ca973791b22abb25c58bac5052e759ca54bdd1e23c98a2b1b047aa662f7036952245ca73988878ac0c3953223d52eb97adc4b881244c108f87d052a1092552eb516ea911d1a43cc3d2eab2821de624cd1b8084aa5d530e6459761827d254c54bd0612a59e854c6d273ae5e09ea2c4f4787360a94ad11ea90734c8eb54adc4498221aaca29012451a8e89d926b5212b72ae82977b823e1e5f063219165da941f50d47976c10935b94d4f495c3d1eeb58bbc2448d2b4e69390f42850d1663548851f445ab424686a7a36062aca72b45d91ea9368a72b42275743d86a910ebb918ad1cb272dc2b48d98a02a98a88ca54319f48191d42aac23d0d4aa8c3bcfa10977863939f50d4aac44352a21e633bd16ad608a31dead11a871ca505ee4dd3181adc4696e43d3354b0d2ebf))
(br 96
(br 91
(k 7 10 0x12740d4e4c9033dd426d0eb3dcb1478eb40c2066d8ea1af71d640a8d12b51ee4bcc32c69a4bcb116650b0e7a2c42ae068dafc54607131228cbde3a850e6818a0bdc9fc0cb649c23d2f534b6f79592d30c7b97f1d10d49ac63644c89a64b1759132c5767d)
(br 119
(k 7 11 0x55e76f704aa3e7649c9dbde5e7346c5890f43a2c8d831ac516bf12f3991625b2f116b18d89512a7b9628f11b87a1dd6b31414a8995f850afcde4f47d43562bb24e5d821a9127c9c759ee8514e5faec49d5a9729875a1c5d9d7130d253682f70972152756ac51eab)
(k 9 16 0x42bdd1b30c1bd4f2f25f0f29a4acf746e7b0110a30d2a528a53e90f56c945dcb48d8972ee1f1d061c3d2e6b8b12b58e18eb128cbb162ab4782b4ab42cc44f5630912f56c542ae1f1d5f89f98f1518e5dc2461a3a30e7a5fc6c558ab4b8872557621c5d956bf2a661a550b0f17e95a367d986f73fd0c528c31766198d2a2cc5fa84ab0f747a963a25cbb86845926bf12ab308f63a9455deeab0f761941176c3ab887b0cbf3de361cd0397a9cda146951465fa5e2fd628b10ec71d608b46d7e93308bf258eb23675a2d46559fca092a898d729c4347345b1d6223a1cd628b40d7e6356cd41498e9631b3ed4e2fd061d67f598b34351b3ac9e95a2561a43676fb518a32c423cfa42afd761672f2fc599471b3ac1b495538692c57ebb43839afc478c792a872b0a3538869635f6390d4b4b12a22146db4c757f1b3ac504988a31ce1b2f2c54e14639cbcb115a36d057efb4984a8eb588759f67f1f68f7bacc57d0f9587b84ee9a7358a3df63dc4f5f6b18da9c4a8e52949553aec3982c51e737d9571322c52b435dafcc60be38ac452a2623cad58a9c3f8fb47bdc1fca3568479a51d42afd57271417b97e97861bdcbf4bc5fa5e2fcc7413e8c72fc89b0cb11d72f9682cc9da9cbb30e92951773586814e5f408faf72fc5fa545394610ebb5f8eb2adee570ab294a77bb0c28dae49d0343d4e13429d2a5d12a539f6ea1767da557e214539f4759f6957bac48789314efb7b9d60e651beceb93cbe9a23c5387d21e8547ac4a312755a56f710325c499628b2ecfa284ab42afc2fd165994e518a76193f43d273dceb49cbe3b19)))
(br 91
(k 9 19 0x12f44d8e26f2f44c398febf8185f906134e7310de41a25ee40d3f10626a7f1527e8910ab3518b117e899152a67ea31ca84a26c712f9f8abbc5419884f5052e91bdcd617e97c0c968da31a46f70b15998e1b40d2efa6a5dee8f02147d598da72c757e0db1d7b848a5c3eacd6228cb1929152cc4669aa09b65f3f2dcec2cc9758896a12b144d8e20d2325c449064ba46731662134129277ac52ea6a5e5b7bcac2254617f4d8186323dee227273dc1eeb5a695b03a081fc851ca915fc0c5a95a42922f78eaac9f90e1314fa254658889a264a152c322b3d1524f92e27d12a30a14bac69abb13127f490ee2354337519375893d09ecfd433708158bbe12262ef7b8a311f13928928b3146c52b6924a66f030a9498812a5471397bac548a939454a35861528d07d91a6e9f1524dd4f61a1e7a17ceb2242f8fe1d6a12ccdf1d0852f9664dcc5215129f5191d4a427cc3a694f8ecc477cb496a524743fb0c9f98d7d237b93115240c546d08aa348551842951425224d22a8f39a7c428469fc429cd52c3115468993f8731466f488b34550b1d5f91d4dc9bcc5151222a4a489123e9aa29ccacc566252437d35e30d0854f9522931d449664f4a98ac065e08f2349139d7c538732ed3f233ac10286a44a93e91d42acd631b)
(br 141
(br 81
(k 7 11 0xcd16654ab435ca73f853aa51e8d0a1a9efb47ac43143aca57daa5ae4dd8e2a489454b353cbc152b138935235126388d394955fa4c528bf29e6a1628a94ac72ce4e31c63abf1509563a94eb469bc5698a758ad3154a24b5f166bfab885234eb2245498aa52788d2a43590a38b152225b4904f38cc456aa41c66280d0c1c6620e34978b162a9f)
(br 86
(k 8 12 0x35cef0de0c68f21d66454cd45b1c3bd1618e398da598b145d5ca6ab246c550e23a6d2cc8ec5526bf12a548952a50e8e9622c429562874583692ab506d9a8a577a2c34836d865ea949a9c544fe2a2a5334a92bf15638671fceb49842cd5150c27d9fd6614ef7334bf26a639154fd7e5f0f21e4a2369351b54a870bf3366aa8b5ceb45846952263351d7516b93cafa87151de2c4a50da258791a9f7319aa9ce69f)
(k 9 15 0x8aaa47f2ec3ed3d2fa1e24c6930c349873d474fe3dc48a1ddeb314a2628aaa50e1bc4f5528759b5c5296254901254c34bcb106f93b351d59b1c22c87508488da9188d8aa1d5212a4f5628710e3fb0c58a4d66bf115508a12cc59a54296628acbcb10b398bdc2688b9f8735d845cfcbb8aafe9a262ef16650cd59a254a13141c58a4a942c31421b52abb116454e655d155dafcab8da3f848d25de62ace7a2cc79166f72c459a2abf8ea7c9791a2550122aa95f9763353d1524a9de80cbd1d598599bc5a8fa3694a9309eacd2a528a9669a42d4f22d5ef1d0875da354e22c235f6a931c458a4a14a963a947b8e642839a1f3d3352d0fb0d54845c35deb31deeb5886f2fc3157ef109318ca96397639d7c5985f45825a1d7614e6d1dea52cce63bdd70f2628a83e8db0d54853cc51a4346d1768d9abed3e08d80cbc5089f29d1acd16259afc668954286d224eb388a53f8a70cd539766d0cd53a243f8e642a94eb4694962c3c338fe10b2914f3114d216bf15468bb0dacd09fa8f699e99a859abed868f09f23ca512aa96188a99a9f5d86291a9f5f8ef24a7d18a77cf44a9df0d5983dd6661a3c5488f2a5865990f3ec225decd5da7c2ecf22a5ee1de57d3ebb66a9c4f966126a72cca92d8b309a9b4969f5d82f9ae9f152c345afc6a13ec3049df7317b8f78eacdd699)))
(br 146
(k 9 16 0x66bec5f92b598b12fcb37d8cd55c9c5295225aa5898bf24eb11665493f58b35f6c711227c93bed66bb22a4b54a1e4549cc4a99a5896d6616a52974952fc5296661ac5162a4214a959ac4bf1514050a549018a94b3d0672a47f59b355610e4facd765447888b58a2a256a25467a5d282788b3a89f44493f1536359b35f70f0955989dcf4a0aa713335564f4549f49ea5e3c52a3bca966c3d3eeb05ad061e4fd7627cbf14e5fc9c2acbb12ab387bbcba2ec5fc0c5fc3c2ce5e5fc9e3a0eb77acc599d6a912a729de30d522a4e54faecfa2ac9f49cef4d43eaa4878bb2ae4e43dde9ad046189f5d8eb5593553bc59a9922a2a2fb939034fd152069f852c0cf1a89fd1925f270fe3ee4f3d2ea5a11227d665a94b031665a94b278e8a927cb11324092a54c545da242549dac4de232bb4f9f6b31662adaeeb66a8c3ed4e50cb33ed7e27dae3ecbf2ac5597e7d8bf3ece6b3938732c49f2cc5497e1cd3e1cd66fb08f3c87127c58accce2cc9f3faaca089f4389f978a715659bbd621849a9de789528a94455acd7e8b878b11352c5162c52f7da9c5ad15458731fc8b59afc9a9525585f224a54589acc541545f69f8188b27c8909fcec4faac6b93efb819fc7d9672710e4f966a951858a2c7da6a4bc8f28e4e6f0b19d9412c5f645a1c28d152f88b10efb448979fd4a9f63878acc24c878788b23d56282fb51b5c5061e9f952779414bd0f1e2fba8a7dd6ad)
(k 9 13 0xfb045c3dae77858a2d2b7bacc4791625c8f22d9a3ec2361e8b43b1c2628a8f30309510e6da0c24f79d871255f61ccd71625f2529fa4c58a1d16bf063c24f7283039d839b1d0f3de5622b371ee58c3c4c515389de40d152fafcd74587bcc4a0c55f69f0858789f339030f30f16266c9d2e21d2740cfe2661e6068aa7d4617f3340c439630f45aac22e7e538539525b22a5493e8b5f8bf14e399172b07f14e5b9fbeceb618eb207411d67b8a99f8a73de4efb101549315058b0f598eb0f72d8ce4dd2b1317b86da8bece626b0f26afb45a9c1b4fe40d271279dc54e609f36cfd1545afc22a9f9589f35953115a99fc2554378a2a8d45b1c4b58e7ba062a52b8784393f0f7582dd04eb9389f255f6b3568bf18e4393e9b8de4557f5b072afe064c5015062a31d120b62b48e37b1d4a4652d59cec16ba8a9e6222415b515150eb37b85491259d4444966f79388ccec4f97c44b5e7efb13e13f3f6bbad472f))))))
(br 128
(br 102
(k 9 17 0x142bf093939deb328a145afaecabacdde9f04fd6a6d17577952388715a90ab315242a967a57cc3abeb50de216bea58e83588d4f89542d7c5296654bee8a234a9152fb11a31d535f8a8bd2a449d2a10ca0b1d53150778e23faf54e890fa27d0a13ebd24e8dc756a1867327c8da4ebd21e8dd352a53552b307f5e92a27cc754a964a8f1664648caecfbba837aec3797efba2a2a1c42d4b24494a27d278aa342cca59e8a5a2863d062a28b37a6aa63611d78a3c4faa27f1e28ec9c63aa49f8ae2263b1992a8c27c6f5189728c5296a8aa4a9f35837a9c9f23c46952a38d8c34751510a92d7c8493f235dc1c254a98d9f62549f11e4aa96123bc1cddf1b12afb3787328c8b08b779531b054cc445c34be3bd13255f9571f68dd052b1454f4d29793e2064ae4e8d9ee9327e3a8507f23c9fa1a4e46ddf0913b8192546e4e0e645c6dde6f59859c9c12a52c254e40d3f4355892a2d2b3ec22cfb3f88a94a8b1cd3e1cc8731d0c518c72707d4f88ac6cfb43aa58ead)
(br 142
(k 8 12 0xb3a29039a86d8aab48390735a4227d46b50da9097a21a1a73790ab68a928972ccc1243070d3838bb5bc4d6a7d1ee4ba4e788972dc83a3c46d1e9f5ab0c9285b91b4f9566b16e40e4a8dafd7a2dc3591b6188b34d669916e6091623e36a7206699592dd5107d2ccf2d38da7cab10223d5641cb31c48f4fa8d6ad707793eada1a0e14eef8d9330fe77c6cd6264c12b42edde6b8ad4f98e6b2a22375fa49765e25cbb31c97c0e260d64588cb1cb330cb72f25e25ddecb0a71febe9386f77c6dee27c8ca4f491ae1bd8e207252b53f3511e2b4653faf546a5)
(k 9 14 0xc13dc6088744c89a4e9397a9443d1660b5c2a56e11f0f1664ac6d3e25e619034fa745996e2548f6191b2b30334d3e7d13e558fb2fc60c3d1bb592f16ebf152818952fd0a9f9f8c146d2747af5ae13e9d09f54a1e93cf4a324e40c5398f274aab44f9527788710a54b5e1e13b979467f8185dcbca393af54b250a72dc1768246a3c83a7e7a2544a9fc31cb7a0a3c46afc1a73d2fcda9f24e5b91a31cab3f8b72357e47836d0d354fa1d5a2544252a9f05d9e89546a3cb76185183f96e812a51e2153e30460c252b3d0a384a344fa0e3ecab22c2fd531b478a76089f13e6f13e855baf5ae13ead0c7568a34bd7b270991752a27c5091e51acc4c982959e88f224955e8c71a463cbc424ba9aa7d5a7f14635c8f97826a3d7a35c479966ba2c47c6e7aa90a922d9627d46428956089526a9f56a354b1528a45976515963c65e254197353696632d2ead182658bb2d56e2b460a550f531354555a146735a8599cc9722b1b4aa7c456364556e2dcbf60a361221e9389d2557e51c942dca346851b4d3f1b0bd2d5165188b28d1a29c4cacca3938b30b598a2a8f28d525bcbdae236b712ecb304fb23687a4f2511e608f743d97351271f7454565e13e53aee360731fd5f8ac6d1e4d447c9cbb24e3fa9d8295047cccd627c8aa3cc14a8c12dccb7bad5870d)))
(br 120
(br 134
(k 8 15 0xb318ac311b53b348988b2ed8a4a8a72fcc34e8890e298ad29aacd9a2cd1d1315384fad49512b3559b345493e2c54ed719a5f962c38d8c718ac30bb77b360e8f2264c54d5f85fb5c7b97ec39a9155e88dbdcd75a89ab5d2a16a892542554e7124aa2c9c495394c576ef0ab2464ba9ce22ec618b495576a744cd59a9904be4e952a62fe5e4fb152234c59a0e8aa548dad4a692f27e621594fc6d2f8a8fb46e0ec56b93522c37c6caba4e7f66a8c5f98e698a322d0e0b55384fb15a634e9b310b341da646d6a1a65f41d8a41c9f0e65198e6993f45cbe2b590b392c75ae1fd2f2c45f94e63c744bd6a495458ec9c565498d9394cca4c6d16ef66ab49298a559762f42cc9f51a365db152249c31666a30ab56b4c568a35a8a362c6dae18a5ac6c62aed86b7)
(k 9 16 0x83cb43acd783c5423651c754a2265185bb0def1d5a94514a5ac7428c27d4e998dcd59a11b5296b1d3ecc44be520fe97d0e6219a52c1e5a48475af446a8669a942de06b58e8a511655a5ed73ac29e8235e86fb262698a331d1b3ecd36b834e833175c1e2aad09f6191e35d462dca30a39d84fb5cc38d91313ec35d8bb13ab72ccc311e8fa5e37a8dd70796827c6b986bf8dbec28c71ac9210a327dae61d66da1524fdb663078ab146b97e35c7d484bf25532314a518a52cbc2fd8a7d16252c745f88b619d69d4789f14e31cbf29c4faed124a8fa0e2ab6ba642d45393ebb4484aaad5b4ad1b59895528ef75a3d9a2944a97e4f98e46d660feb355b34499661526294b2f4586724e952428b55b5c33526438cd55877acd3eeb568a30a727ca36b8eb5bad435d4635ceb5bb145f88931cd72fc55a9d3227c950bba69c546cd1135488b9788b286a38e8a34f887335120fa28e3a5893ed710e499564fb356628ca731c4bda662a7d4a28c97adc979525ba7dd6ad81829546c50b14798a7d14628d8a9d097a8c4bda69f75829c9f69a554aad17e5398e29a75d44fe28d635449088940d364e18c30d8e30c8f28d4e8925e619c66acd7d89503ad3ea93bcfab50eb13ebb28e5a1d65daa435c7d4f94721a6b145b8c31d6b728d8a9d2768986b46cfb126d36b87791eb32dc7da7dd6ad1d65d8a6acc4fbacbb77b360f25))
(br 132
(k 9 14 0x29ab732c32d7e7d0a565a0f1916e83b141b4b33890d4a90d5390d09786ad4c55b84650f958b555c3582186974745a839cd4ad2d421c735898695608ad1a661a5461ad52f0d11e2dc9121cc34b861a5d4ac565bdc41ccb8c931196534b732d761f44f503078ec656a2562a15f13f195dc1c478214958caed3ecb04fb2cfa4c4b10738e93f3d27a4f4fe27aa39fcdc4f53ecb50addca13e710b723c975990732d3f1d0a1a087f23c9aa7e631556887a5c8f11eb702b27f9bb956f1b2820bbb0a565a4863a1c44dd5f5bb9430d2e47a567b0762bac32e3230450597311d660896bac96aee0e65c656a4c4598975dc1d9a08ca85d6b70a53ae322845f9f662cb26225cb12dc4aaee7b07728c10b339d8434c3ea5ceb16a42ace431d0b152a0e46d66cd56839adc5a9cacb16e2b44890e5fb945595a950e6b565a5c4a9325b91b56acc4b9a60fa58b9427e5a955dc1c4e91a1768d9a858a2c58b2c46962bb4a8735ab061a2ec5050e43c93d056652ab44344993e27d2227d4143cf5662ccbb528b775c6c5589f4c49115a874b8953dc98cf54a25b532c256d051d16e5289756cf5d6cb11d4f63610ab72cdd610eb369821e66cb0ad2dcb39ebad2e09f294999ed0427ce32d5dc1d8aef)
(br 134
(k 9 16 0x1824b2bf1b27260aac4ab2c46d465b996c50c153897963613054d5b9565854d30596e516e659823297a2dd27465ca1965bd3459ce58b1d05faa454ed297305962b51d4b6731305a98a9cacc8797e53cc636131afc6d6e14e29c953f87f87c6d8229c72c3c2a5cabf26a50cb52565289a5c4a9ca4b90f53b0596c3135599714c5322c450d6a46d0f9acc55acd1665d9564c86997e59c6c2c52abb1caab608a90d2ab12ab16584c53b2511b98b947b87bce63632e1ec58e89912ead176b711622c972ada65db062622c9893187a471b23656afc22d5a162ad26257d6245a3e36b3087a7d1e4caed9aef29a928bf608c1468b314e598e5609469317625460b954e519be5e28cc10a731d82e5588c710e398bf43c0b6a797cfc53c6cfe26a9f5d85396c730c71b7b8f763a6443cc74e87f2ecc7728bb0e2469cc4a9fe368f04cb94b124e955388f63850d2772a9c29dca5a92a7f7bb058623c69cbc44a8c58897cc53225f3156c3c4955a83898a7d471505e96a71ac96223ca3488ac9a662a7c47b0c83ac67215227d464ccd44f94ebd0b147946b51469282c4db5b5353f53ab6631b0a728da618651ad64e28e2ac16b91b4e446e0e4ca4a31e729123659a0e46e8a8a92f9aa847b8591bc46d465685f94e514ccd65e0a763a644ea368f61cc44792711f1b9286394ead1668f9aac59afb)
(br 138
(k 9 14 0x56cc42b53e8d9caa91124dd3d5095ab71462b52e224ad2856ed315325f4d9b89ece531af8af8a357cdeb715f37a3e970de92a3e82c5050a96621ae335214d53ead13556cc4282ad4fc94c524a4845694228d8b2f9baddd70318211a61c6ca1c1d9a1222457a66c6c28dae618bd4899b0708d528bd235ae23586c14a8488d749e831b236759a7071ae0fea761b0423d070dec1529070c34797f1b66a867a20e60a348d88d34e0ebd09930c8d8da0ecd11b9e852cf48d7283797e234a947c6c176518fea746c1d9aa198860922952947598630d6a5297449e622fd5235c255d66ba7da6bd030d129990854a3ca314e4787f51a2682cd9286bb049289f6b99b2110746c696b99a49d1b14e4fb4d4a182d724e69a944a952cd92d0423ca36b8d3a9828da70718e5f8d31a54f1b18e2fd0f53d0e8229c6397e53d0c53c1d1a31c7f4f4d328c495a6eb045cfcacc6d524fe6a31d3fa1838a8da6d74fcc55a1a6a30ce83a36c314646d86bf20e2fc8d91b459a69f5684a95341056986821ae429f51b5d8afb)
(k 8 13 0x975d816682c525a9ea856eeb1d632e6289bdc3153229d8212a69a7dd6fb0e6698a55d82ecb712fafa7e627d262891762c52f32cef5b89b996b79ea84519764fd514e49ccbc4293937a8c5b66f215bb15d625e1de858da7331122618c328cab2ddd6c57b8cb29c5f96e608cb529d6a120e6094334d965b9f42dca7182bf3ec94488b775b16071d1d65b95d47461a3aab16eeb6092f50d1d286c30a523ac1478c35fc4c3054a25d6a5496eeb658a53ac989d6b715d475223dc9f529d6cb1273aeba3dcbf8eb060625eeb04e52a9f75a8c4f54e55897a9d4a7582967aa761b05f61773d4ec2eddf1315129ca8a8e071d097659464f8a0a1c96a3a1423ed5e7aa0a7d764b451c7425eb610e35a14629426f23ea73d5bbae0f19)))))))
(br 145
(br 91
(k 8 14 0x13f8db5c6985aa7e372f24b1f04ca463a4cd2e44c8da4a4ca6d8eef04db958e4b477c949391b34dae31d1b2ed870d78c1c0fa9d29aa172c2444d8a475ca2b49d966c584bdc4d9ae61a12264c3424ea9287d4244dc345995263c547798e86953255681de9797f1d4c8eb5509f2fe6635d2f3dcbf4ca146b88db5c9b5389b25eeb4cc548e93f6b93f3bc9fcbc4cafdd7255e83fb5c3bcbc26586759aea91d64fd2f6b92f4daf446cd33adae13235d7b1b136bb08e9f57aeb978eb7ba7c4f43cc76364b45585ecbd371d75bbd6b010f725e1ec92bad7e7baa4215eeb30549373f759ee13e4d8e6b517e7b89f2667a8514e9689921e7aa98dbbe0224b3f02b683390fb2575bbe263dc46d7e7bacc0a1368eb46d357ee5848b144cef49c4f4b144e3ebb0b597b4c53d3f9e9622cd3f1cd7e30c3e90ea713eb52665e77c6e1af5)
(br 131
(k 9 15 0x69bc61a5e88d9a725434878ff013dd66d719a548b5869ca97092a559a15259b3642236cd3c48ebdd7a08dd7d9af186a9c8485e95a52c063a12a54ab4bd524878fe57e92cd9287f24a4a92d66bc61a72b1c6999617ad315a21b331532566b1d36294cd1a69b15a4754a265ca4348dc959ac75988e90f46e1a9b23692a9487a4e8d84ac36662630f13a39ccc809e2638cf1b92b354eef1253ed9a176a92cd0914e5d966cd9081fd4e59977015e83ebc4b331453b3429459b363669c95de26493a9c6b99b250fe5dbec29e4e236a766bbe1a132929f684accbb72a1c9692e8e99a26c8ea5c53b344bb16421e207e7b80b358e2ecc714e4b98e31576f186b0c17677b165a3342a69b66b1c0cf1b66bbe4a176b5052c6d0f77c94878ef8d8bd9993330cb59690f236ef92b36024861205dad6431b19aef0ef5a8ef5298af78e83155216b31425771b0e6998cd8dbbc878cd8d90f19b1b778d7186bb62bc61a07d2d636999ee2edf731236284c52d5ef1d10d5dc25ca9f)
(br 101
(k 8 12 0x10d8084dc35e2394952a5ea3151d4350110d4abd5561ea869cb1310d315e280c84435ea95618a94344a89b30e1af101e4e33d08b58cc44d9874986bd54e1093ad5a4d54b010eb56a1a62bc4538ad264ab3c8699ca7d13578c352a1173558bd53f0f09bcd55a13e43a85ca49c26a9f24aa975ab60223675cbd270c34584ca34ad2153f0f048c3d5654b9443a663f861cd61e25c53aee4f0d7aafc2b63a2fc34ceeab1163acee2c4ce9f0f2977a91d294b51562b4a94f92e438a92b57ef580826e1e7726669a1c6989b21e6697048a64b54bc9e1aef)
(br 96
(k 9 15 0xbf04ac550d0a52c5ca0fe952c61ac36383f97a63c54638ff0d6b915095939af0d21a559d6e55fbec539660c3236a786a54bd2ccfe30c9b17a5692a97895295864550e7f6382f54a2f536a714a4db1c8a92e2f54e25566d712eab095538b32552e274a563b0c8a89b0bb9aa9c5989b29e2ad75e8974544aaee1a8787846e128735c9d109439d6ad5fc045990d2b4b316a9b558729c4136924aa1a55d4372a6d8626ab32de4c4fb0d5382d4954d8b14b88c9f54f0d04f1fe3616d1b0956190e9b07f4a90ed387acdae0bb87cd48dc643ee922660221d2b271195395a21c7f286630c7194ac341f7274652a2556222c7d3ed1322687508fb26e8b55b957ef50a55385594a8da5f018e84d443b4e1e27e7d2b54d8491b4ac4a95b354fe02b37a84ab0d132271d1565fbd45fc65caf7042afca70a75292d3c8a0afca756a1c3d897a1a7292aac5684baae5b137a85994e55853ccd2d43af4528bf75c94569666994e13346c7350afcb309b87a36a73d90f49d56f58091b4bc2fc993d9572744c49d7e4b8989f54e236bf24e8da9d0e55bd61aef)
(br 86
(br 79
(k 8 12 0x77c748e87d3bd9a75c94589430c325a08a1cac9294f3514e8d988a747446ddf2578bd4788c727e8db5df7151ae07934ca798c3c43d4e6bc6dea3346b89b63cbd1b11b495aed37882ac8ba1c3cd346ddf0d18e7785fbd41f536cd3ae1e136255ea4acab0c253a6d9a17dd70f19a7a9d6f7a19330f64587a99aa74dc3c1ce3af7136c70e6459353bcceeb978d321a7a99aa710a54afc90bdc19b1d3d66e0f2cd2954e334f5475eeef23a26d9ac78dc049a873184cd8083db1df626ad72aebf75827f157db1c21c9b14e7380c3c21e5a22c629ce6af717e22a95495aeeba1890a6a29c9aa1e1b0f31c9aa1a8a90d4d5ea75b5e3709)
(k 9 14 0x7384bdc97078c34bd4d91b0ff0f34c2549987bc425612f759b5c12ecd3ee1a4944a92e3dc7bbbd16cd8087d92a4cacc77a5c4fd5243e6a202eb7792e405137ba2dea12e7ba4e1c5ae950d73dd274a932b384afc848cd808a97a8f12f5ae4d44352b0917a9b19a5890d2a4bd4dbc454bd61e25444deaa9202bd7b844e4b0f1ee4961ef523a669253ec0426e7e26e1e938f524e5c4a29d932cd8dc35dea704fc954db364a3ee2a24e8d96250d1b90b346bbec979256b892bbd9af1868bf13f6697f4323e2657f253de121fcbf24e49e5e7ba944a91d97a6c928fb0be77c6d253187dd9484a4f2d25ea1c54ea2829297d4f0e2288c29ba6b3602c71ea3c61a849f623646c89a2de27ac3c5497a3d516f71ea46e0243c7ac6e1aef5388dc342a61e8dc042660284bac2a4bd75a4efb10d7a89ac050975a2c46e1a80bbd7e3ec3d5170f212f724e49e027a886bc5ae7b893c350177c6d6649d1b3dc0fa45c961e1329b22e1af119a848899f5094d95319a89cbd162a509335278dc0446e9e8f91b5fbed8e871ea1ea8eacc6690e4dc35e213684ace0219b0d50c4a97a86bc4f5539013d48497aeb5f859a1af102dc3cd359a1af517afb6b9ee475130a789bd4758a720278a1e1f2523a21c977a8f521ceb8084ba4ef586d0ddeab))
(br 76
(k 9 15 0x176425d6bf1a6425d6d7109434bf22a1ee12cd7d909454bf80b1c5f8d34d4e53349acc5ea0eb35d7a86a1c29cc73e853bd509598c3868a96ba542ee6a3d552bf8084ab5c86c4c4a93e26d8ecd78c3c4ce0218f33868eb27c5997e53878b358e7b0a53b94eab87bbc3349586a0226ab37a8c528495404a72cdee17a5487f9fa6c9fa9c1ee7b1357aa1a8787acdae45490c34cd3dc3de3a86c058e3ec5ea1b013d484833552c7869ee8089faa49aacdea759ec20286aa5160c57aa2d66c35f853bc44394ef5063a963a10abf7ac041cd4e3358f0d7784261a2f602c7125435e22130d8089ea1c86a545db34bf21a9aa9deb0f0bd3d60286b5c7a853bd60286bbc4c4c58e9494d5ea1def580bdd3f1b11d7b84d61f31066b1c4db5e1f2578892a9e2a08b35d8608769b5d665f898aa4b3538e546c53cac5fbac9fa6c598cd53cd53f0f08b5f94f137a8bb49cd703cc3c53c6e62f508eb1e6631e4e0e6a715266b1e36ef1ae2a58e5d88d9fc730f63cb1c9aaed4ef18685e966d70f75e976a71d63adeabf1ae4551d52b1c3ac87c4c75c9475c557a46c952761a236b37aa1c4a8f55491b3dd66116bf35e1a4750d63b0c4558646dae2f45ec55d60d775af44dad63a0f30f266f746c2f9ae4d9d73f7aa7e032f)
(k 8 13 0x5e8f724af54047a99b0959b5c6b9ee5887aacc84b94ef508eb07da6bd552bf1f614b1d1664db3602c71ea3dc338a17a8f57bacd7e2547883fd35eab36b8fb63b0c5e895285ca3d5013ed6630c525ea80a12b36b8fb3d5010e593935525ea80acd7e0a18abed01638a7bc45997ef51ea92c05de8701f662628cd92bc40b3a4935abd34ce167497b87d30c9aa932543bd61e1eaf735c6bc54bd7d91514d77bd4599ae638ef5f9ef1d24a35e424958e3dcb377b34779ae7b8d78aa4a31c44b5cbf3de3abd808f52030f13f9ab5e129f)))))))
(br 91
(br 94
(k 8 11 0x7398c6c3296af10ad18a992d41214dcc4fa5058ae575c1c989e24c5257590d90898bc4eb8988fc6459c344952275b154624a18a99495de9135c4be6292bad7f0310d282c5489d6f710a242215151deb597c6c63c4c2773f1be0e40c59a066f97a8d3609f10b3f4be366b0998dafdae1465fa6426cad469122fcafaab2f4cc54448fa13e4cafe668525e518409129d2157f2513f4bcf7448a344ca995f9fa072f4dad5d701)
(br 114
(k 8 10 0x4e449d39afc6c8dbbc2569715f3d9671b24a4f636eb77c244ed2e4ec90a658e2769b5d884a84c50b131d7c5993d3e8a3628b127b0950cec4bd2162a4a9975c1c9993b32e5e305318d84eb0c509827d9ca3232c3e94f3b196991424ecfa3156a4cbae0ef71314965e494609323dcab98a8447cef5893f49d1f5f92b47deef5a08eb26442542a8b1442542424b5589830d23e3e8a4bdc97a3ea34c8b15abd428cb1838b1598b51f58325af892afc55bde3303)
(k 9 16 0x20e48507809097b89ba0e7bc248d921759ef01598af89b4cc058e1252428575c0492901484909a4ab42c25de485015242656675a623ae026524289a628083be435584a143ac49acd7e898f197c9497a431581ab441c75bde0213e9fa5eeb13f47d2f3de6235ceb92bc44edaeaf86ba067e3dd3e2044da665f018189790790c041ccbb83880c852f092622c6122ac205332f10a4bbde02eb77ad4849ee1329d8e62ac9975c85de077bad7e7ba430981b14639ee779391033c6ea9ccecab1e2993290318e81bbc818ab3d9134bd12f19292124e39c04f1166aa9e2652020fe3c966d778c955a27f031472701dd3703afcbc8191340e7e13ed78dbc4af89f61bdc818a75d92e3988384f44c0c974dbbd6a266266068da446189dce54d26522f762c3412e42bdc4bd32099428fb3f8d82c9f4857bacc7bb1c1332f7b87bad4a4932858dbbe022ecf713f3395f5dc6c968f18d8992ae72eb06f12e7d9db1e2616a89cfc466563c65e23e89a767d9cbdc9c8b323278d344ecfb397bc9c5a4f1539862c4f15aa7607b98e62939e29ca9c638e63fb0c3bde2b5af839cc4519223fbc5331b869273bd1f23ea324e9dafd1310644942f74e4448da9c97e89ab4778cb5f93b32dee899f48997e518b3588892155a44c48afc60ac4fb25256a389b9f8f72fe4e2045f9b652558b1182bf07da0bde762352997a9c4ee7e47c3b9033f5191b3045387d4dcfd6229ca326c2c5265193f4dca65e4c498ca51b0c618cbe14e633ed35eeb507faf91b47d2f28292cfe2649d1f102ae9e2306bf2f5181d6c1aecbc94a9232e83271252da361dc42a8dd73f5f91f4acaecc4246bf49032cfa6d37a3f417ba6606f5)))
(br 97
(k 8 14 0x1253149718abf046e6a9f2ccc798866acc2ed9ac79285a93a24acd2d5322d5970f0bf3354e6bc6e1af118235e3631e26182971962cce560a9c59b5c8da5e60b1c339ae6394e5f8b3394c758d34728a1b94a7608e565aac53878c951b1ae53cbcf28984ba7cb35fa661ef504ca3459c9e3621b1b6b84bd4a66c6d8f011d62bf5b8684f9675b3ae021ca3155f59c3c2fd162fd66484e5434a4a6286cd53e4358e998d90114ef508dc3deab308da9cab9a8b329dea2367f25d6b0d0975994e46e262cca72ae1ae5608c516a628c5989823d4c52d52f0d12e529561310fac1afc354ee565bdc5a98a46cf716a6698aeb5986688da4f4952c058e4644bb161b07)
(br 85
(k 8 12 0x434e529deb0f02b48581c9deabf1094296a728e5435037a9033954af70f187858c3cbf8184894b031037aa4e62b95ee40d2724e5f26c20731405eea577b2c3c5098f829e4ebf818ad40c4850d56bc42d5621aead10a995fbd61e43c52c0c93901528f140c93c044bc25d6ad77d0c4855a47c136ad5ac3e1a0c134c9787c4dea0569c49b31626971eaa78190f1d6589970312f13778ad294c516677bd411f19315ca77c4c528ad244a7a3e3fa95eb0315a3d4c56b99a2f4f548c35ef3902b5eab115acd09d2b4a515a38b35e22cdeaa787893c350124e2cce587bd43064f030713161e9b878d4d0317b0193bad7e2cc4361ef140480a12eb6b8eb27e75c4c5891347875a157e29478bacef0f0b187cdc818ad23e1e29626a72023ac915f89158c9ddf25)
(br 79
(br 157
(k 8 12 0x11b1ae34e36f13bc56a4a32c5dc9433839ab485335671b77c2457c3f82f50a66accceef1463f90d485a6d78dc044bd4777853bd49294ed363862afc86a4234c7b928bfa1ab42c5a61ad7f1b1199f8bf20e9e4e525afa8daf031ea131314f75f34ca3869494c44fd31af87b69c341cd5a5ac065e4345f9de216bf014de36f725e589090853f9765899b1b0975899b03778519255db343bd9b1b2be10b690bd4295b5f66c0e0219b190b58cd248c901afc0c2c612ef0a333602bd13d3e91250962e5758ad14a5a9cb512beef315ef07)
(br 151
(k 9 15 0x32d0719a528eb729ea434f55ace440d07a7903406663d46bc056a850f187a0640e0f25063c3d037a9394c61a40c699370d7887bbbc40d8e9b80ab47a9de80853b1e0640ceb839ee198f746e6e405035f8639ae7bc34568ad5391b32cfb03698f13d4eb1762b47175ad49e8f186ccc26de275c961e1e2494a731c75996e57ac3c69865c3d1b7a91b77869ab4c51aeb57bc34639ee394a51de69936ad53c0c6597675c1c6693a5288d9d67bbbc1f58e9b56c04a34d20e434599d6e5818eb21f0d7b875c3c9f9d7030f787ce417ea7818a71165f14e7326ceb87cc5ea2423d66b0f16a929314955a29deb031365a97e2d4892fe6a2ecbf3dddf0d7885dbbc6b9ef731d66bafd371038398e6b8eb5f8ad1aeb57bd7e0299092bae0e545211de53cc6063150d7b829d3d87a06ad0d33bcf70d7891b09b819d707103061afc6d36c71d68db5c1dead5293346dae75bdc779ae2652575afe02bd)
(k 9 17 0x75c3c75c0c3bcf78187b10d789ea9b3ae1f3923e31c518f675b5e061365dbbc26d624cbd433532f13ae1f251de425038fb2c0ef669eeaf8913353240cf75e92c9f8c57bb5cf66582f59ac7243034d9214e4388b580a4b3f75c1c40e7243e4a1cc9b212eb8d9094960e40487a0651ce487c947bc6ccb09b2b59a7bc1ed61d628e073909b87c9487b2c879ef1b2362d5d70749880ab42b4b53d61e3de0739078ac4cd87c947bc6c9296a628eb72c1cf62b675c3d030f58790975a074323e3342ed62f52b6f187c9426ceb87b2c4d9d66698e7bc6c81a1a14eb172c1cc6212f71014289b56b3465a36bf206a31968396a41d4e41c5d9d70f92856bad1b848cc789de15aeb84a027b865a5c831ee6bb4e0631486a4a8f1a634dd64dab43d57e3d4a558b2e1e196b112eb31362b53175ad48496abb206a783dac1ea9b3ac58b2e1e4aca3818eb83895cdd0f2fcd38da4c8da3e7b857d62669eead28e061ef5f23262a5e0e2945f8659f562f5212e50e2b50f15899b25879ec77a123ac5fc6e027b8f53c47b9e25250d395eb1b0f77aab42c5eacb87866a427bab43d562cb23262a8e06494818bb77a9426e1ab53143adde62b960e51078a2c9b878f531c4050ad73de3646d094047a86975c3c29cd75899b035683d61e3ae06b12fd9616635d035690d3957709206a78398e9a236f13bc57e36f71ee495d7091ee2fc5ab5e370119a46dee335e246c8dbdc5dafdea4c45fc945997ef575c3c77a1e315462b59a7bc0c5684dc056a3dd8a1eccb2ec9b3adcb074c856bc478c3451a37030d73dcbf8dc047ba068d93643d762cc894944959b0175c1d7b47)))
(br 73
(br 151
(k 9 14 0x3dd034044298256a2c7790f6b8668fab11e280a958f250cb7b88f77ad46694a5a8ef3dd079c90719678c3e4a10f236f77287d63bd5822367bbbd5aa71de7b8ef14af7a7865bdc4099669bbd6a41cf70cd2960286c6c26eab03539071ca789d70f14e63c0e4a3dcef20680d3c838f53c61e31e07250d37b8d321acb77ad4ae95d869ca6688b116ef5689b5a8779b4e552a9ca34d1ee03fad5eecb101939033ae0eb37797e6b872bdc4693669c0c72a36818ad7b8ad69bbd4e43460bd47a931819e3251ca1133eb05eaa763cec818ad7b883bbcf7a790f07d63c0e4a07f4656665bdd6a24e83bbc608ef1b55b0310d465caf70ef89a1a0daad81bd54f291ee15a879a703394b353851c34b36b901166f50b329f1b93c0d7e34ca72cc938a781afdde39472c350163a641d7072630d7785a94f0d7b853ab45a87b53c35e214a75bdcd719a518cd295eea704ca3c89528ef5389929d36c714e6bafe02bd)
(k 9 13 0xbf7ac3c40656f70a36b92b7ba1f030ef81866a9c45afc7ab061f430f73ae263dc53bc4f53ae1e44cf714e2266f6bab46b9d6a381ce4424849d727778eb89872afc5f962c7093d6d6663bc4458b144d36ef3ae1f250bf39422e1af18790d16a5fb95ee0735fc3cf777b2c4343c962f55386088558bd47a97a5288f66c058e434f119b011ca6392759bd57f1b11b32dee29c69c6e0618ae535dd60b169a6ccb3addf071012ce3615580a4b1b819130a350d5a0f5589bc7aafd82334b12fca392c0dae139538c189bd451982264a31273eb057f036390344c81d0c938d340d4e4250344d8f2524ecb0b1334b1afe4e4fc5899b2757d4e3d4afc358f1b7792720286b4c425decb0a37aa6289a1b3915f8686093598afe064358e2d4c72fcafa9ddf1b7b851af45e9caeb0b14b8a731ca32c4de35cc7afc0c8697a4358e29dcaf723693a262d4c729dee1ca6725c529cac758bbe0f3b))
(k 9 15 0xf724ebf11640566d713a0f547b4cef26d5ac70ad31ce587a0e31e02334b5395ee394b315ac77a82273f78ab5dea70a314ab37b88dacc52aedde2027bacdae3bd0109b86a033313a5290d56c958e1dea10c545a8d7e20677d551920277a0e7bd7cbf538e53d4629ea3bcf545d3c7797e3d50163ccc59903518ef136c756c9423dee1370d6bad45a9ca15590a249d668811b477a2c43d1636a3dea31cef4da9ca34d176598b35f88f838a37b8a30a380acdae1f448486bc55aef13177a0e304f14c60725638c71670118ef70df031256694a729ea2b602ef53cec28cb37b89b2ec92acdde4349b1eeb36b8ef3d57e1f451bd49288f1e29b77ab58e232f714a72bbc928c73bcaac0d5af11278695581bd54f290b37b8bb1eeb37790d21e699ea3de02b36b82cebef717666bbc7a8cd3d606729670f5381de4e59bd49fa4e1773f46d27868eb80bbd7e0fa9284dc0c92c3d5af11de13677ab5e30d0ad3dcbfafc058e9910711b98c35de10f4cacca315f86a32a77b86389b53ab45f98e3349b53c35e235c23d4a569464db1c7b84e91246b36aa3de32a70a77791b6bdcc7b9ae0cd47a94ad26d8e1272363683b345a99a4d54af753d7c2654653afe02bd)))))))))))
(br 97
(br 130
(br 91
(br 114
(k 8 14 0x11e68abc97a6ec715213f4bac5724fd2325da214a8aabc91a2ac71639592b6389b0f72b0a52c5365cc2e7e970b12a499296922a491a64a541aedd31f0b94b842d3252b443e9d2b96389925ca55dc5c529522cc42a3eb15c89f96c6f48da22fc5facc1f62a27c7f23d4b1708f528a959cbc5a8b34e9374e4bb529234cb5e031b1413e89d5988d27474a5e4613a7114a549f4528fa14a4e9bd1e2a57e2a5670104cb2e46e905d13e7d4894948c42c65214eae65e29c7d12e8f14e25d1e9fc344f93353858ad49747ba457ec2429d257d2eb98bbac50d9632e5e8f8274a99f9ec5c91f20da280a96662fcb31a24763280a6e4606f3ea94a1c8c4e93d428a95face3613abf286a72cc5f93f539f429c48afe670d25e5f899a9d3e59c0448e7a25eb310a379f6324849121497a1ae5d6f7)
(br 99
(k 9 15 0x176598378b73f4ba84b11624bc9fcada24ac95a0c9793f95d2513508a12c57212eb116611b9ca526d9fa85ea850bb4b9524fc971364792b2ee462ee0e4ba6448d2b4dd133e90748d2b41aa5a223a832267a8e98ed6c89cbcaa8739597644d09137ad94997c74db2312b47d137e95b29a9f8af9bcadd31501bc73add648ad153e26d2242c854563a44c835dc1d4247d5514245497bc5364bc744d891cfd2f11d78cde168da7c1fa73918a91d2a18a8e94bcad728d2024d923203075090b16c47cbe9b23e7b1363dc1d722143a926a10b99c90a6f5992b216f525699c052e9d16223c910f7309627d8c86121689bc446c8dcad1eb17a80af9c88d2153f0b25b2b46deb370bb06d9fce5eb13216918bb8b9392ee2644dfb495089d29212eb1504b31d11a4bcac1cc959ad1a3ea7d7223c4ea5ca92368e847a865a4ed260242c85a7c85a2692c7426d3ef723a968de4bc05a2a5)
(br 104
(k 8 14 0x8b84fb2d2b8f91f26d2b9fa5c13241d3e730674f8fea94687f25e35e7e5b12f429bd237e891a6e9f10d21a8d4f88d80a3b1711a62cbc48d3742b5c14b014765e2ccc59b82254a1649f46cddae7f78c6c3c51b4fa56106fd5092242c8fcac8ea36f12ce9591b83c054aaf04bccd2b8f89f48e5e089404de4fe2691cbc8992325e031747c8fa5e4cc398d72325d3e20e7f074689f1d29723425dfa45d1b44d1a912264bdfaa111f7ea658abb1668b848d0a9b1234694ab1c6d3e1648da7c9188d9fc978ba9602f7)
(br 89
(k 8 15 0x2f60fa9f5cc2c53d5f4be92284a97a897d250d62854c5c2ca024f89f13d23495288fa6e53e4697d2483a3e2850197c351722e22491a4a42b94453a4842fd0b4909d5fcdc2149d6bcfc5493a4fc5c2a656216922a6022e4524a15ca14a97acbcce2a4c51ea5252f45e024fd37788f1406222926f27e8bbc5729d0911aef10df01a4a94ff1b09f8b7234d827491214b72f12f2dc8eb64354908527692b929e3c44e90a48ae6be5b24257e932313d8ea02bf8dbdc7b84ba7d370df3f838a54e4b1a72910a124af18e891214a19ccfc4b896a72971febf2b8b915214a115d5254a2153a6f18a4eafe5eeb)
(br 84
(k 8 15 0x11b04e91a3ec0491bd636176536028d75cbc4b846c055e4bcaf5d85d93e8d75c1c318eb4fbdd1f091913018d897aeceb838bb8f9331d69f405ef0d236758a158cbb172448895a857a25425fc6c4853a2d43fafc5789ea18dbae5e3a44b506bb10622a52a0d5e4bd8c20d5e4bccd1b8fcac23f2b11f4485b5f91f4187120c7d5cc2d2e1071f077509070b578f10b6a71e2b908d3b8cea1256bf8d87b7b8a12461657f2b17e49846abcbf3b83a5728d3fa441c6328d8a19186b18d7e9f75846c8c8fa26a129c3a63e835dcfc2c69cc2ccb4b963085b8a56f514b018d91b0a580b2dee4ac911724489d2d4a527e8d2c8a142a7dd609f1fe028d2841fd2346a9c8fa0d7717)
(k 9 17 0x509225a8993fc6c4fd225a836cfd622372f11d369d27acfd42bb0bb8f9393c448d42bb9f8bb83abc57a7e4fe2eeb15e35c528a13d4db2f8d85a8a14293b4914288d75d61fc9187ed8d334fd23ae858dd2a18aabc25ae9446c699a5c2845298ae9a4aee3e2ec46ceb97a14b911b22a419e2af216972ed121964192e5d975424cb14808997a88d9767a9747b9237a9b54223a99629072ec971d42ee02513ead4839d63acc5888893ac62a5d729d26641e361732f7584b9ee4bdd6b93c842c6c3160ef10854dbdc50972eb9f862a032f5da36421773f4cc5d85dcbe4626471284f19f95f83c6c4ba662735f9fbac12333ad844d7e361220e69ca46bf3375bde1a0388e93e94c314e9b1a0e1665a5c216b618af19f842a84c58aa461f50d3143d4fa6b98b3748cfe1ae295433714e5c9432322abf39c6c2fe36f71234cd5b86a4a296021428911a4c91250c8c50a5deabb09ea744353a1cc7f5ca3438ad41f56a3c9223588d3987342a86be27a9d13d5ca34b521a57e7a1ac738ca8646224748fab90e64ccc6a14bbae2e9f))))))
(br 131
(br 55
(br 99
(k 7 11 0x23a8ad6ca288b96c8cfb1294291574c6c4350a66891c35e21af237d8d774d448092f4fc296028bad83a522122cd80d7e361214e529b1cfdf71912d2f73945a3611739919492c645d6e5e24b535ac1d2b12948ea85175b46c56672fb9fbf45be6e1cc80a2c90d8e5e13a52871509594a8715cce434495529595ca7e7f0b)
(k 9 15 0x3f448d370f15e3f50ba78fd22ebf1b11d4666e97bac5790b3ed2e5acaf8d95943c389425c8a574c751610b390a738b350b19a78b15d73f0d75a91d27457b3457a354211aa135d7226caf2164da5c29c2bceb97c0542cd0eb8c8d785a7566232852348c91238a745b4e2b513a2169746ae53e25c4052e9b15e7b9268093f13f2f75c644b9015793f75c2d2a35c45ae41d52aaf1d6b312e459969f62c8431448bf5363349fc64fd8d8851226689127cd742c6410afb5c92afd314159a4a44e21af494fcce9b7b8fd13e48bed5e35ce91666b887c051e4fdd29b1ee454a4b3603191ee878e99992f46c4893f33a48b323c9c93ee99fbf48a8339ee9121e7b9c67211e38a467e9082bce2912429f78b151604e4e35357b15d6bd1ae598e94fa1e53d332724fcfc8da1e24cbd4f9aef14589b22d0b10b96becb6a470f24674ccd2e42c8dac6fb32c8da16e95786bad44d91ab129c2454e498a72b2a146a145a94226c8d58b2c2149f916978e92d6b88b498cd274c513662af6b2717b84fccc5aa7227c4f93a48a9d9a46838abe16122af62cfdd70d12d122f13892f7e9371f64fd8c8cc0421452a2e5ed77b9413f44298a505fa8b1facb8784f95e9513e8d253450fd42e9e90d0410a7311a671428b4f90b57cde36236a727cf70fd1c5f61064892ae91227185abc316c627d6b18b637da5c1d29f468528ceacd4c8edac4fd6d8a2bcb32849f7e8489c48f2e29f85a2e7ed1))
(br 82
(k 9 12 0x8321e43d63af93274a5c8da3e42a7c16a8f7588f4590f0eefb57857d3f1b2370f0b54793eeb09f24501b0a3eafa4acc75842a7d165848abeceb57887a3c74a7c4fbac5393ebb23eafa4841ba48f184911d2f19faf44ccf64056326679275367d89f23d0123423e031912f4e57292bf51642ca09e23ec97b0ae457e72a88f3250d727d2e35d3927df7199f88f1f635de2b922a969fa95057cef1b4b5f64e52f10b4acb5faa109ca6e1e4e51942d1e42d3301a4b1c23c10a8d8d9ee9f3987b9cc852a447c2c4f8f63ed1e8d6390f10f46b1c41a3c9b9962151942d062151a9f458fb23a6292d4fe16a12324fe1683578f757c8ea1e4fd0faf93e8b22a96beccb4bb44538fb2169963823a8b74cfc5dc7d2e22ceb1171b2ae4b915464a925dd6cb1d63461629246e7aa13451a20d52854f84b52f0b18efb46c4fa3a53a4a1f64bc66920859fc6506244974abad1f17)
(br 145
(k 8 14 0x202c7090a9d7617a90c75ee1428b139406669b242bb63cbc177334b81ed772d4cd8e7bc7c524bd4d8a7acc5486759a6c8b2ed0e12a86a6d532cd4e196a9196d12cca78fdac8d1434d28b4b94907b5daa4fd125a9a9e234bd9ec99a4a6d8f0f10f474abc0443a44258abc3d1d4049145c6ca798e48501abc2cfb3887d976176a145a347d976a91a2fd10190c2d32117014344592ad165abc9091b4cc26e932d484f246c236a3330b94698a54cb5a27e83cc6c1e63655cb963c2c2859a5ea6c68aa45791639976554d12ed2ec52429991b17a792368790abb9e93d52474b44bb96a34fdac8a48bd9e9d2790cb46b44fd4e42f48d8d9d27ed5457e36789fa435d2bba2868c3c5e9fa74c6c26e924057a90bde3a9f)
(br 136
(k 8 13 0x43ca1cb48093f3313e6b976879335485e8bd4d89f46db46b93e27d1a2ed2f435c90f25c8793e8d0bb7daa5a21769f2bc87a5d8b21027dd657976fb25e8608f27c5d99675abeee83998f73ee5f0d13e27d2e13e8b23e4fa6cfb6388332c4e6c6fb5788326e7dcbc6bc7c459214bcb1c7df69f7b92f7586392ea911a2342c962429f45792e955488d62a2c2f57262833af6029b286eb87d4c4b84b539b1bed8e25cb1bed7626697a7dd717)
(br 73
(k 8 14 0xc732c4bc2c8784fc2d2e4bd5b12f0b6393f31d5f631f613efb7ba1e25d0b639cc9798e7b846b1c7ba7caf9b83de6e9f05c942629a2fd8e93e6bcfd2e25cd71fac732e1e8b042a7ce66383c8e29f31c8e18eaf08d688235d27890a671ccf29f9b88bce4236e239873afa7df631d3f27e8698f5f87c6c2728f8b862d4c48566a9abe6e3145497b490fb2551f1708d578794fc865e16b3909f41c2c4790a4f50d78a3457b142795e4faa67eeb)
(k 9 17 0x2cc87a2cbb1421393a67e878858fae5363ed0b59b1c4a9a28697a13a4ab1d0f3ad668f10f42895106bd4d8d120dfa3ad0f2668da3a87b1c87aed1aa723e34441a55fa27495858869a44a9d58a31480a54a18fb9fc34a99332870d54d21bbaf4509d2c746abc66885c853a3f52a3ecfd5e885b34c55084cb34952169d0851c5167eaf5060718da16868bb8b95b42e7f2d0c78b868bc468a16373722aa9a2f3315e334bb4c8c53885db44a142c851a9f11b2ed1e2cc2a60287202a70c78eabe6e2bc8f25e29c869a28f9faec46d1ed77d8eb27ebb12daf9fac723e63abd062434d17a22c8729d5218aaf10ea968892bf58f4118e0a73daa6a61524754ed114f0d46d44254d131d1a344b92544398ea17e8a71124a88b3ad428754d261e10b3ae3ab3266afb1c99a5b0d0eb87a3a43d0f214b84bcfc85a4a13762a173f9088918aa126e8d8da7c8da4a27e9cc2cc590abc11e14246cb5394fc6c4f91f3faf82a5d685abc2a4c58d9964fe169f9b8d11498d8b95e92a68bf61e42ca943462a17210b9859965dc5d2e4313f5993e345fa13ea12e521434d146843c3c50a7d52851a2748bb2363a63b37af92d495fa284972450f0a18d835a35f69f13ebb5484f85ca7d2f3f15e236a14fcde16c721e16654a1c526be7da7dee1f6b313f58df69f63865c3c8302a67f634fbed5e21ea942ccb2c6fb4b8e91a2fd5dc7eb25d))))))
(br 123
(br 101
(k 8 13 0x46d2f1253d4c5a694a1174375c3c4457e52a1e97c0422e9e5fa5e43d1f20287cbe9a4dca1c3c5790f54cbdd72123a8fa5e50e1e2870f47d2e17e27280a2ebf3313545c3dd70d063214cd2a57e75888ccd351e52e09ad0e1e8fa5d4b170af286975283f92ea912ecd1174ba9602d110d998a997a3e4045fd0c68c7c8ba3a25e7f2fe86404fb5b4484d687170a9344b9a9c7d2e2e425e3f190a9c7d2ed123287a368ba5f015293d2370146425d6a46511549722028cabd4b431335a93354c35d6e5)
(br 126
(k 8 12 0x4a9ec5ae4b4304b8e537cfc5e9caa58c8b1344a592ccc6ba3a8783dc3c92a94b3b591dad852b5df72f09524566394d11ca954b84bdad360f652af4acaa4548a55e9675355805348ace7a9a848a7e7f63097b5a6a52b95f71f0d153872afd5212a5cb954a0a996d7d2f25e931a2a0949214f25fb944a843c9f4299a79688d750cd5671b27a4f67212268cf4489a319728bd15272cf42f672c526b2527a14e42cf525879cad1ac868d0d191354fcd192c3e1215b63833ac45f8ce915e89172c649fc963b23)
(br 76
(k 9 16 0x484032da5176b116eba1c3c4fdf71f0d14489f75871224eb2e843cbfbb853c3d01af9ec5e99a909e26890d80a24eb9a8c752ccc4feb60cf3f7d84e67e52bee87172b63167e4d426d66545f626daf3f33843d0135e6a35d0f4e6935f03fb5eee474d7afcfcf64e51f13610b7b1ce6ad70ee4f8bd489a2c5ab89f1175b13efb3ae8723125167219b880abcbf09b3e98b0f1a24b9d69f99862aacfb18a6890d488c72cdae25dcb6b8f814abd39603511a2c5202909a2728809e4d14fd0e4654d5b48c928b38089abeda256d4f6299c3155675d5c404bf12e9f7dd0e2f1110fa18689533d49480cd52110a5489f66d26464dc4fe864d862942a545c3ed622e2963b5f26a2ce4235ce54e4b69eb2147517372221fd4a5b07990892a03513163b23ad8b32bc729fc9f2725b28a2b691cd67213f232ce42737d8b53ec39454c0435a7e86234fa4049f7da547aa024950138952b31668095e4fa8416735878fec575cbc254d12a4a74696a5f87722c5398c3b8bf285176b10a7899ad1448c52a44d952930f14d95262c443c5394f93d34478bd61e72878cdcbf6bcd566152a198b213945498b490bf99c3427df6494f559a1a10e3fc3d8b357582ccc5344a1879ca22c7f6bcd41a242d0cc53ecff175285166e3d480a2c9fa1c8492a860fe859ec5c35c9f7a8a1c3cd792959394d79ecd4ad8a9336ae564f5514cd18b1dafd26471b)
(k 9 17 0x7f2fc9f13e5d13e6f152162c7538910deb14a86f688b92d4a9345134d2929ea869b87f2feb62849ba5eafc64489e2689fc9c8a118eb268aa4ba34526b30599fca7878538ded114ea14f868d349bd65436b8d1728689fc143789a27f92c3cfb8ba94508a1c3d4e29cb33f8599425d1ca6f5f8bd14a91287210de52a853eeb1a22721a3596bcd64a1ca394d79ad6e7a1af57145475675fa48d70d7ab828d24e5346be9f8c829268d7eb30f3943957e8b07aa94ff1714e1c57a04f9aa854a68a7e872313510e4fcf6369791ba1820d3f1917220da33d28725528fb015295b6d4d579ac7d371367dd0ca193613f1f43557330a72e51a5fc6e9a07d50d0d4fccc7d97f1b1334f9cb1727235e6e7dcbeb61a33d5449ea4a43c9f68d0d199193526b252670d12307dabccd1b4f89f97c644bdca878632945e9e53f437591f0c780c3c878559534d8fd4c4f468d0e1e3963f230fe395454f4548b121aa972ccd7e15259cf499c961e294a914a6317eb38fddc72872bae464d475c953d8782a6a659c04d77dcbcf711))))
(br 135
(br 126
(k 9 17 0xa139462af42232b4d62a91b448aa7e918c55e9cabf0509732b8a8b90fb2591a7c5c9ca162952e4a117262af45cb94458a797d3ed1918b919a5ca84bd0afa7a26d18a91b29ea9c9446e6b1f2468fd9d66870e214c4d4a59eb2d420b24e6ef112230911a52cd5723343c5114eae42e44eb2c8b95a26c554895d244ace2a4b149592b2c45da1ae56650d330b3acc8c24692a8a22526b284c7c3d997131725295e14b394a54258a822e622284b114b49506265a49ea835d223555dc58a235784cad2a2c42ca944b52b2e88f1854b4913d2e90958ae5ca2e4cd5645de57091971314950496c26566f14f27aa7dde57112a2658a8cd6269584a8852557265c268644c1eccb3e92b599ec8da29725697859d66462947116652a4692226a92cc4f94114b494a8a989a132b5082367e44d2b4eaa4a487fa1af4e52cd720f14f854bc657231622a5e22f4a927ce33f2ce4a06da1a560f74323ce33f11195c5495acc9fa5650cb39291b32d13167599ec8da2a709c93584cac49a2a4e647131132132b4b9138a8849272b59896a5497c4d4b495083c66a9cd542ccba4694a4bde3495c8a7cd4478f73f2469791b9fc4c9a8b3a088aa848acd6932b6885c94af1132d11413e90b4ad66162b32951f2f07b2122825aea27ba79bd6268a564ac705c9bd220994e541a69ec2ea5c2ea7294c55422e6221764bd2539244b1a17411731152892a944ba2a23d4aa111a4e89f97515509250de3dd254ab9638c52e4629731529223d8a5ca957a0c218692a512eb972852a4499123490932952250d53244e2295e3251099a84e65753a482ecd4a59ea84498216925d2954212f2b8891b1264d53a52cade2b959838cac9a8ab2ecfc97a56172952866b1517a10a39cd5114cacda2d7)
(br 101
(k 9 15 0x1fc7592b52a0cd13947594a8b14a9f04d51a895488aa46bbaa57e4ac4d55995c549abac549551e53a14380aab35066d55eb494684066aa4a35432325672a2b374f99c4551e1eaa50b946942234855599c4f51a28552eb4fc5c2a4e5958669fc951eaa9395123954a15301152e58a8d12b2899eaa913a19aacc04f54681e53a433fa7e4648d3750c286bf2b45c958a5a1b940ff5f918468ff5f9587fa1a7c2532baf93e8baa5d6a7090a3e91a269d2bc675481be4701728968f54eaa4d1286e52781bd8a90bad110529cc835795f969230b2931725d29480c453aa914a78b448885c94b4d26b570eb2cd0e02e5958bf11a629525d16a2d4b94d8b93450d4684e9647d28691c355269085a19234869a31452bd67288a5516127430de234c552cac18b1599878a02aba73351063e91a62a94389551755262c465777093a1852d342e4d22e92652d5e563c478ae4e59bc2ca1834a2c5752dacd35112b3392737795a2a272968692e4a514a8d9ac0405346c066a90bd6af234f8404ba52d35112226889aa9b014451a344a5549414458b2b1428694927a7d4351a16486cd5523d58b23256ab823dcb352732b80c2c5284e9a4a59a817d5679202a57ad0e2e97)
(br 136
(k 8 12 0x117598a745cc735d4a0e2b366c9450d2e548aac54a55e9666388d6b895aa453af4b335cc73dae45ea2e24a89166719ab1421d5259cb34bd4e257774b94f638b913659af497a95ae46c8a94a27d3743072a7d367d2cc979178da46d74c93350c998d12f6a64cdca9b13a45c45b5c9752cd51f010975493508f55e6b2b808a922e11c8fabcd64a1534ac5c9590aa91722e49529c95a5f672c966274a52551f359e8449729f13592847cd6028725a84a465ca02970a9af4b3438994fa9e86eb)
(br 76
(k 9 13 0x4dd134f49b9239e86bcf626d114e89c3452a4626b23136639539ac56270111648cceb583c5019aa7c167354f99c0cea148e6aa70a545b5e5606735e573950616f52924d58a2828713e5999dea4d49aa1e02eb0a914e6bacd622a6b39081ceb32b153531ae63a944e94b4d0fa438bf8b855977350fa86a6d4e53d8e1ccbb6bc8e0229c8b31c4fa246b98e31d26334f51a2d79acfc252710e2d7274f59aacc689664f8d12cd4e638d16bc8c35d6626d8e31d5235d1d286cd68a95e22cc9f2ae9ba1c4d51f1713e42466cd4e22873554a9dd72526a8693d5352a256721ae59d256235c54a9cb314f23908a10ba8d2cc63a94a7abe29cd74d98f238084966a9f1125997e4d53f37246112509676d9a87f5fc5c91966870a94994a50d0d9190d0a14f966f59aa9c27b35599a2d778823ca14f99c18a50d5e92a188d3966e870952cd0d9a886af49527cfe4049ac351a3c4b121b3554a9dd71b)
(k 9 14 0x2947118e42d66b119a216733356635cc745c859cccd52c04638c50ab6296a71162f52767e0699acad662ccd135c95c5c4db1d4af11534389f2554e3c62eeb18e14e5da7ce5448b52eca88c79ca8463ac48b85e9c49d538d16bbc67e334ac99b0114e4d62ef1598c729a92a73170e631e72f5166688f5525014962e6bbc54a3948709aa72953949cc36bea709d284b5294b1a4a7a2d4f192c5dd62a4b329435e6a35cc79c8378ba29c7b46cfc6394ea5a8a845992a45d3514e6bc36a22cc951661bd2ad7a4ac4236a2598a791c8449925434a14f89aa7a24757a4957928b39ba7cce48c9e972b34390d0de21b599194ad107b24e7e45c86d64f591aa424e7e9194a9f16f8b8a90b67fafacd4e284a4a94296861a4a54d93d9aacc52b45aef111e5083c6ae50a7cce2548f0baabafc9ea850e57d5750c78a867f13e50e1a8d2be4fed6a953bad0b1b)))))
(br 139
(br 101
(k 7 11 0x1eaa51ca2a602bf14a8e9594e51d7489f222529642a4b91728d2953e1168d29a88a757f3580a5c33915142404e946c8c46952234a152a2d3e3024551a54a2c8aa3d7f1b08d23246ae413a4292f3d4688325ca18ca9427506508833186b1f4e952aa53eeb)
(br 116
(k 9 16 0x4741328ed0cb6b1b943a91a2127158cba9f23a7294a0772e48d2ea7ce59ac2c4b6c605d9ad66721625c94a5316c3466b5972bec8e85d0ba5e8712851a5ccd42128aa353db8c8c50d2e47a953e1574308d2e5e211e5d235433508f78a95ae8b15255a8697844cd511478588b23aa02a18c547a2cab4bccc39552214bd2a48a91291a34ce294729e48a8b6cd5ca2963a8d3f88713f4c9424fc4f52a2c8f17a2e9321e49aa468d538585355262a788b342cdca7c8d4a7f6b82948e4b22c5e952599095244b45ccf51b111a2234f2938a83f9165d0f25097a19c8b46cd67e0fa14c3691d1a3c4f27f52cdc13f54cd5ea2a4b511a85ac8a914a8d398acc5446a24b31354694f9ea94fefb1665498a19c8b389420967f3c9354b41b6e27a93f0e6d1296b33d46c8d3e3142cd23455163f9345993d143498aa3c3954e548d745cfd7f1b11e0fea59fa3a46c469523fcfc9ea328f7292b48c2ae4a4664646478cd657572320e246d7e568f1410ff49afc6c4987917335172a5239397dcbc4b4ba1527124af19a88d27a712a64623c4f5eb230fefb52cfd3eeb1235e82861a851625989f4b825cbab93fa5429c9f91af66a166a12c4bd8c93f1354553e4bae445636a712b23d2e22c6746e46b146833a5b2b13f96bec5092b27e9f46c6d52c7)
(k 9 16 0x172869154e5f6c72deb1aec434a290d1067d99c653eeb10e3ecb33f808d9b97d4a8b21c0d12dacd4a7f6b8af8e51e5f6931ca5daa41766e7d8eb86a468d17a6890e528789a4ca35cb934491c351a7f5382fd643b974931ae6893529542112a1295eb3717a3f95221ad1086bc4f5b88736ba851b230e21c56a2a42ed64564bb35295423d4d12b252a851afb4f90b1fc468871d49f23516274b33f93424cff3f5fc6c7894a25aab5d829452aad16f13ecbb9f8954fc20d3a1592e9c4515a94a9f7588d31ca718a4687f5398e5d14e1a47a9d65d4fcd475a4c236023c5eaa5286174a72848a8da932951a454729af5b0b30fea5bfd8cadcfc728bb4f98f5f9abec468b342c3ab1535458b33fafe362fc971637db1c55880a34c58a8953148d2c52ebb202224a7acca529e6d7dc6ca8a4a4cd35868394674289f669064bcce32eb88a3c908f163822576fb08f0e2d7458d727c8f5dbc67e1533f2729193f9aa7dd611d35de2bf17f330a52ce023c515958b329616c722a35ca7449f629d4abb1f6eb97825e6b010a9959157db1c8f8d70e5426dea73f87d29c951014251a62a253e4548aa34c547aec26a8f86bae221f6671ca1ca68aa4ce5f1f68f0a93ea8648e1a7d9fc14e7f24a9ca6a8f7db1c1e33f2cc62a951643878a24b5294fe2243fa95f614e7f91b5c809f6285127587722a5991c59cdc3f98efb2e892a1af11e250bd468942484793c4a17acdc4a8c522471344ba344f21c56a0cebb1ea6d2cc4aa8a6291b1550bee6a404c53447926a454eb46bee223141dcfe9528429cfe7914e6b9ca80880c549129cba8d91a7c928d77aa0221a809ae7abc51523a80a9ca93fafe3699)))
(br 107
(k 9 15 0x711a272a355b4ac1749538852b44e546aac52a6c388b713072a949f2565d8f82e4e2e534626fd0ab4d4a5748a12eeab295fa8b1f6919d208d43c8d6f4fc2967efb97872a4639612394d18a87725c9b16a529fe7ee91ca2ac97688a18a92d2f4e552bf63ebb0fb1e299928fb8888acbc2ee6b3f16b4b97691a122569f9fa2b1f7490b0972967f1322a528970e2295432d4be9a2ae974566a9fc7dfac71391164fcdd124ae2a0bb13e3ba15f7779f8a121ca72323facc978a79fbeca6a7e3f4f10a1a4a1566bf23e3ee7e6288facd3f7e89bace17592e847aec478ff6b4bc59a2a235e216a7f22c73166f14c8b526ca71668716a3c5667f16a1cd429f42cdc22d322253a22d42274564f52ea8478a65664542862a8b4fafe6a2fc22d3e8912f5388d2fd3f150f19b8995face220bba6bf419ec642ca4bf419d7f35adcbc12b498a8a1255661ca68d344d54253c548e9e2b342cdc2cea222d1510d74ace16454b37ed3cde29e6f1e24f8de2449ac549abc4fe22c7f4c81f65e5f05f45a7c28489459bc3c5661f53e7f42cdca785ddde7e97bed4a1fc7304b2642247d52a14fe2f4990fee92b35739a7c243013144d566f5adcbc0e246a9cf619c234bd4293d364f8e9265770b542951749e29f3fcfc908c70fe9fa8885ba62a09d294feb318a9f78d3e471b)
(br 99
(br 143
(k 7 13 0x58c4fcfdf7251662154a05d59885529355162b5f7dc6c84a2a8dc44728a195a6a0a550d242eb44509a212f571ed73350b72f26a528978ca232ba68516569ac6e2a0971f9747d92e9f9f8bb1767b1ca106b995872d15775791bf42356220d5205dad6b92a4bb2d4245cb952e1525d27e7e254b911a68a22a91fa4688dac88da7cbb9aa862a12eb90d196aa4fb1ca9b04bd669a43a5e3daee46e9)
(k 9 16 0x212fb068a02992a28a966677dc4426c8711a2cd0eaf22a529fc8aa7df626c1a35f7d9fc122a77d853a9542599bc295f6295429f42c6c458b5abe2a4449cc8c4a95219d1b157d8a129c9f2a4b31522e45793ea146c5636e906f4788f7d8b934493294509a25c9bd230712c83f12e533e942246d113ab92467d284ce142971c50b47c4c94858942a59584652538962689ee46fb7e8971ca23c975dcd4284ce2c51e6f11619d365dc8c5ae2a02eaa62b6b958bd0b67b91bedd21423fd7c295429f0fa598b327d426f14213e66a725dd7cde8f0e54ac9faf850c54cd3788ec9646fd08d13546a7e6e08d4fcd42a4662d976be13eb90fab11fa4551aa13781f52a6f13ea123446aa646e909f2aaa99a9295282eacc9f294cd2ed151765788d4faa6b22447d09f54cd4598913dd642e850a153e9ca96be22afd0ee0968d3faa42362ae50fe47aec7a88f50ce44e66a2ed1a7e9bed609f2450a4c953551770926eaaa935913f4f91bee373f0fd3789aba4fd8a87aa3c99176394bb2dbf54a58d3f294454b306695567494353f4989c93ef59a82850af54054b5f14a599d3372022cca54284a90ab326b157492b4645dd25fa6f8d9152027aacc26ea14f91e1a2f1395014ca961625692a1a22b131371d80a6415150c4eaa06750ce51d8c95192bf4285162a4a129d765452d4d91d8dba6472f))
(br 143
(k 8 15 0x22a2ce6f1b13e26b33958b12e49f728a927c5893ee574a22256a927d96971a272844c6c45636e911a52b2d3e1637d82a5f69f8da644f88f5292b59895873859775791bf4869a2728e617552152629757613f352366f09f2e8de1448d175521bd76899f8e511b4f9ca731ca8daa497aae9faee1354aa84babb52ba4ee244345d2bb1d2176e99aa229f39412abb4c8e565c8c345fa09568aece57499646c559f68d974508a14aa6417511b1b2d3f150fd298918dacd0e13e6883793f3f09f959cb57388bb0e6e557d1efd25643437cad221750d3457617618a9a974a54465685d5c1ce16254a55dd0d3e107572d6532168f72ba48e86f9588ad8dca04698b118ad8c688e234666fd4fb2d2eaf)
(k 9 14 0x22c4d6564ad7a7289acad0115522a44ba552e545890c447acd53f1b12b555019a89f5e89d72bac7aa3a7da6657890cd44748ec8533230bd3360272c45d615f2b15ee513f4d521aaa021273f5365672c6c888e527e6a1cc8514972a02aaaa646ebab9dc729632468a967013955e27d214d44f952e58d8bd242888909e288d566a9f22246523a48999088aa649d13274aa66b0116244452646468ba3eba552e575a1c579353942f63a3f4e972cfca688ca825d24e7e8acac8c9fa9a8fd39a7e36a719625c5e8de22d3e678581de43230a991c948ea7e9a9525e9514fc9f901a8af44688d11ab14b93354b9646e9084cad2a2432b54874ad49d2a5cacb7583ad532b044aa4ce9f152e50913b93e2c4fa0ce8b27d420a93bbad8a990ee45a561f4a13d53e7292b1dc8b0b23eb95d68526a9f92b2564fcfd5213f3f13f230ee5494eeb5e93f27c91a2a0ba8775a7ea972ba419c919e8ee19c9127de22a5ca4045498a8899c78952774c93d13254b1419d321cd3ebd152e574ace3737)))))))))
(br 136
(br 120
(br 98
(k 9 15 0x9715621459a6a7d9b0f10f49d6624eb32ad021fa8a9741a45d1ee4f4d54afc4bc4492ebf54b5c5f9ae13e59a1c4f9525b53abf0851c566cd87887acc999459b91a25c8325efb19aa2cdd0e319335594a9f7bcd48795e558f721e57acd3a43c55b5d5222a4f60e871ee4ce0e53e1f4d1ee87aad3e4b44f94d579f42fc9f35caa10c9b3eaa43dd074f8c648d0743a747b84bb2e1eab4082ee0eaf1ee83907319075da7d1b21097166bf10646ccb48abe4e2a4ab6b84fa5c2c68748abc2bd1abb83913152d70b34bcfe5f86357a442ae6697a7def0d242121879769f838e944c43c3c51487d4d0d38c1d5e21e93a6f15091939351f49187acd7e43c5797e1c61a9126e5c91b48ca2c1ce29f7baf45592e13e5fa2e6627c4f97f0d8d88317e910832dc7186a4a9f7b866cd51528635e4a669ee2ac8b46d7f4d08b92a3e1e25e9f2dc55a3d7717)
(k 9 13 0x42aa417e6bc6d0b0d21e215ae2fe564f53e10f0f5990f4bc8a90fa6a358eb910f2e6aa13e59c3e6a17f27166f70bf938bf8b85fc9cf78e9645f88f8b8af8387b41dee8307bccc599565fc9e4a910eb839254d62e23699a15357ba7e1a9d11744cf7448f72ccc721e6b98efd8c9350f7a6b1d175c8489ae4fc5d1d74a940c727599278b91712323cfb2bd32c721e48acce22fd0f27c43cbf1d69f42858c95452951f1721e4793e5894ac7167358c892c5c5994ec722e3ecbb2bd8e495354fa643dd3e8ba95d210a92acc32deea722e7baac2fcaf4089159855a15354fa74428ca5589aa3e2eb11254f8831eeab2bc85a6a9f2edd229cbb2bce29986b343287ba7c32abc59afe8a09f7b86696d7bd8c7b9961eb39a88f528bf26c3dcf659246758af839c475cd45f9ee11ea72c857c1d066511e3ad7e8390722d8e41c4facdee85868bf31d071073de7a31cf78ea14758c741d065d89920e83328f717e831d60f3237ba7d0b4505fc9c9b9374fbdd6622ea72fdd73514e7b9355793ea57484acf64d515339190b33ccf45992b8a9d75542c3ca294af721e91a0e8a90f52b1c26a95a161e1273da445594e858a89175afc4bdfa74a7d72bd))
(br 125
(br 98
(k 8 11 0x9f8aba49689f23643071214b62e21aaf11f90a2e978394f4bdaebb0fe5d95e2cd175f89f11522552bf6bc6c21cbf33a9a25ea225cbba9854d52870fe4ba544d52d4f54d4bb36c61664f60e711214b833c853621d0725e3e22a2fd666699e6a9927a908832353e2cd7e2752e85a7883a7c52b443366e336a6a3ace130f1665592e1fd1f2bd0623697c342fc7f5994b1748917153599a3091526889e4b53559a2f4f8784baaca510e5593748d2ea96b822552428b339afc5e9d222e8fa6e8559a46ab0e642a348ba3ea3a869b9454b446a5b214346bcd4e6283214348494b35b1a5d3ef7)
(br 94
(k 9 15 0x4dc8f26afd454a1a428ac1c16390a7e2e08d57c860e25a8aa3d2f6baec0f6b98f89b12a1e5d29f18283abc838b1254a58ba3e5a45d1f48cc109fb197707908cd2562ac70894546d468bb23c46a7d4e57857cdc8a89f9ac7d8e26a6726a4f16252a3c39a7dae0cf472031713e54b5d7f1b101439354f95e4ad4726aaf8f825f35469529f8b85792d4fd0e0eeb23e578954957e0e6b1c94928552966aeb1fa2beba1fa4c9e48d398839e4869a28d42d153e4dd2f4b4a5495358088391b42a7cbf24a9acbdaef70b341ceb4a8a723d4a11eb131c23d22578e65d89f4d8c141d8e9508f63a965a25697d549596660a544ae02a510a52cc5fa13132dad5951c9b8eba1c8416398d0ce251c98d0d53172b275819d3e710e27314e47b34a9b1cac33632564852eccd4d8b1c1ceb54d4e4a1fb531fb4f4dc0e6d731e56566a68b8344954f9376390d0e2a2948a94a2cc579ee51ce6953459b6322a528a568a020d74296c35cf67317e675cd3c4a95e10a952e53e19b250f7012e57e2876708d4ad1d4eeb29e3c8a7d753a8d94708f39ac4cdb1cc66b0f)
(k 9 14 0x9693146b1c43e87170d741d2a43cd79a90f35da20fe4fc6c8f8bcf49ba0e08d4fc6e2ee90538855fc5e3613f077588f4858e25aa1c5c2be022353f1b2024fcbdee22e25a9715e96a360ebb08f8b90790b1c13f4383bac4c82ed1a54d1c54d3dae2a49a8fe5499460a362f1b03291b4f8d94f2fc9f8b8d71ae8d97bdd2b0d21a9a868abe3e13597c6dae2554f1a214ab15c96f2a5594ac7d8e274a512f4fae45ca0295232809724a94e0ab5ca55af2b052ae56212e59a2a872652ac711a2628aae441a650a29f2d4acc14552ad18784c572852025ca9480a544291f21c9923f4d4ab442cca2a365f0d09968901152d146838906d14053a4a897c054b357bbf49597651ca3bad7e25eeb21a68aee0e132bf26aa71259084ca9ca989da69569795a54a9a8e10a4aa5e9a54d475589543acc22a59a1c995793712a9bd0c26e5a9aaef4f13255d4c9a8a54d65b474bb461e3a4929d2b32548d89197c342661e4bcfe2a4b3438951064aa1c9957b45ee254b312a215667f21e43d66215074aa5c2b71b3de5e2161ea71327b8b32a636bf1d62c66892b1929e256c73587a3e2e50c4d61f4713a52925389157489d295a2176691768d4ad345996221e8fa0d522555e8712e3f8b32952a4647f538a70d29d23492ac446a951f17079928a72edd243cbb28a8aa1e8368846aec834aa658ecd)))
(br 126
(br 135
(k 9 14 0x3dd2a315666089f35cf752c64559067b83fa55ae4557f01143988295724ad4e32334a524e264bda9a5602c71664a466a1e9e849ae2c4bf10e295154f9662368d6bcf4428bf328aaaf4f21aebd31c43a5e9f46cc57208745a343050e5ea2b4f49c5f8654e8bf3dc5faf48b25e7ba7d1a52cc6033508d214c57b88d66943305154a91527b2313b3110a4e9e491a3298931b58608f695215769704acf6466089aae6628d4388aa551f182254c5918971e62b3d1062148d9954f314c8cd46458cc427c42a9e628d0a7989e57a19466c544e8e266b148a84bc7e469555b44688a52ccc18c9331532f26697d642965a2fe474f19655c9e0207154afc63a9c2f57e418529cc972a6028b16219c99a8e7b50dee9b17e1e4bf2a6024bd4f1b1ae53a8e91a86ab0974e94f51deecb98b945dd2e539ae18e5385ca94a76b9e65e17a4251a55a9c4c97a2e51a41b1c5e94a0fe2fae51a55b5c2e51a528b949cd73493d9483993f09318a6c9d0955a5d2a06717d723c906c70bd3c91a55a9c689554a89512b292ad7297588c50cf2727c478b32352a11e9f41b1c13f635593d13f31262712ccf207d98915b187da6a7d1aa70c51a262d3d5e344c584a5d9a48cb34542a50638a0213aa95c842a2ab93157b310f659c9c2f43da56468a9152144eaa45893ae508d2149d2caf662a70991c495548a95cb5c628694a8b945485394c511a588d7348c695a68b93145891a95948c54ca5d7f2b)
(k 9 14 0xf72bc57c7c3055e7b8f71ee72cc4579eea513a3dd2a7298e2bd7ac18fa0c5e855ca29f7b8c73de3e0e512b0d57c9c17632d0e9557c7c5785392a4ad72bd978d12562127b5da549592921d76b98fb1c47447573316382f68a4aa7da227c954c5011314fb45caf746c8c16663c8c8f0cb9190143616af938639cabb25634489b95775719733176095a6caccb9388799c663e32c5793f3310f130e56593e1eccb8fc6472c8dee9711312d5561a246953450d31626af938aba54438ee2ed2ad10973052357c663e4648698a4fccc3155f2718a4b5194c50172c8c2a6a691c7deeab08ccae3e0978cc7e662f45e96eb345498c3498cd459a331f1154f89912295599152cd52d78d818e9a97454aaa62276020e68ca5a9745656a911b3d885996af2569d4bc345792b8a895c6cf6bd0b109562aa4f608354b2d2ee51193892b0bae535d2a80ace4e18a80acc2458a809ec19731a39ae4c493ace5b0d05ec065b350c59890d17b0105d2355258cc65a24e8fa5cb324ebd8c828a715ec6455cc42457b0191b95eebf))
(br 123
(br 95
(k 9 15 0xeb4649a8635b8cb23a858ca748c89f4068a21e4fa64a992897232b34a84ac661a152599c42a48d4fba44f8eb87a566acd10a232855588ca16364948ecd6b622f1b04fc750aab0e9a891d8c945a1a2e4627c93a648791d9b91d8ca156623b194b454c48ccd565390154d34a292a92c8c4c8669c47f49d2ab33d8e912b3d4050d21e86c941e5d29693e809254061f3575af41315498c4fc5c27d0abd090a5d235490f59a651622c28932116895ea7c4f88b4c96b5eacd178d843522b32a4f61164852d1524650b35aba2426e91a153e87acc48c8b6b923a39ed56c50a69a52a25a714a4fa4c474cdc35d4f4c60224699935d34d4692343446cc455c64988939525120286a349398e9a4c55625e2ecb2028c8eb91add3a0a93ddad5b0814b4c625c8da7c8da74a2236b746d3445a365bc5c55cb32272342893a548d3daad8a0953dc950d131505234dd1ae9588b33aca1c8c9284face6e91b1455a464756719119495015594e1c43ec9501315527b0a289f96a6f5b449662a44750a9f918a923e9f75ba57ae5)
(br 85
(k 8 11 0x203534b43948b96c4c5e8c57291659cdc394c533a5b170fe2f4a992f0d488bd4363a17a62d0454c65236bc7c5e8c126ee9728e520272ba52a12ee5628c54850d046b14a596a3212ec59bb9596af1ca4c58a968973ae324b4988cd75c66661d7198f8bd14d4c467a991d4b5214d6d6c510ae59b89508ec650abd03cc9519428a974b94c591a7c405190d78c8a580cd435d0a35d53255e9174d49aa3e952460f719a9acd9a48cd71af011666bc6499a4731729572336b0714b9173fa644b826cdd666732d8b0f)
(k 9 15 0x10a9b17245d4a2960e8b0e591bac19a86c1d1648dd621b471824494b5365abc54d962bc9f14ae575c7c62a3a728e52d85ecd66e1ae72a1c6b9ca9b153659d6838f8c523ae514acd2f441d1645dd6834f84fcd494c34bd0c1659d6e55784768abd09f8c8a574a024052a28a9f68b345e89f8b842a7da2c50bd978eb8f8d1314748858ba94226628088fd35d2535a2a91d262af53e404c557b96468d04fb459a3458a22c9b1d298a02eb728c54347592965b94529ca5148545d8a4cd2345dd69f11765827d2b0d334e575c7e32135436728ea0272a2cb30cb72c5c32ea659a2e7f1ca395d6434c52a689b9596af1d24253545dd69f96a5c4da322666a23b19085459d72514a5992575cd43ad1d9aa357a202eb24a8d8950f6a1c6536c7119759971705ebad2a14e3d9968d0f665a0d4a10665a965a26c8392b444b9d62a6621e56629ceb2cc3ad4e8d2a69720da21063d8a765a949723e27e86eb2cd2b356691f075a366a96d0c758eb5493517a75d0cf3252863ae6a234659d735399354b52e4b414b414b4fa831ae8d54c048d897a183ca94b14d89b32cb129d1a196830f665a35533117a2147b5283caf63a50e6254d4375c65ca26483919b5a5c4c8b942a351b11a5e88d4ca6c484e514b174bb2d8b0f)))
(k 9 16 0x1272945d95e93a5abd12a3454acd10d99a4e31e468d068c749f2ed8a47c9f27a93c64549772d668654652d1162bcbb49e3226c58aee5a9586a5c48d3e728a522e68c8cbf15e5fb963e2862fe8e2c66250da2e58792145c2c52b0d08fa5c47d2ed16684f93357a0c2159a47c9f4aa5e1b1917a8e82e62a2352b43908495a2cd13d46af6a70f83bac39423d4acd24ebd57866a7c4d57a72cbc1831372abc5b8a717653af65e1cab735cfe3347499a8ba94e522f154f90d24e4ab955f2346872c2cd70e54c8994795f2722a29a91a5ad166c1c869ca3a4cd8a8e58cc5d2e3345e92372a1b1335c11a8ca3e6617a66a328f93c5d564d459a2e7918e49e568b86bcf66a95026cbba9a2e55c942b35346c5422a609d68d2a8eb32cd50e1ec7d0f6d70a59aa168f2ac9a9434bd598aa352abd08aa6a993c89d0afaaa628d11e5e8973e8579f48f4698e3049d234bd4dd650e11f5523425cab2e93246d752d1525592b4b95946d352ae508d4784a97a7d2cc254a58ca3c8611ea524e2a48ba3687152562bd7a2bd56345173cc94b223c4b93e47966d14d85283cd0d2a599ec4e92a5e94a8f63b361e23646e2e15318dd659d564e9d0ba8690f24eeb2bc9b87b43a9b334693316e45d531b12e98895a5d1f0f133988ab9196621cab75c9d3ae51564e8b34555223d2a49e1a1970f4cd1b8bb3422a4566b179990b4d5d621a66a551513154b9636454e5125394e666a2a4313172964a7a624add73587896a1b550f62bd665052d275d72523657c54488835493a57b9498a2a598a9275d73593af57f01)))))
(br 142
(br 123
(br 94
(k 8 12 0x5998b0f1d70d1660e2b386bc44961e788b54bc449671b3ac8dbc61a246b5236bf04fa6e36f180a64928ab8c83f936b516a55c661a0af93ad602c10853151a49d192029b5ac1c35cb3878adc8d7e23491aac5987b91afc2cce229cb3409963210a92c3d231662ccce35cb342c657226693aac9aafe0206b9ec6740aac4c87b2cd22bf62bf4538cd2153619a27f594f54942a9c80a7e4605389d0489a032d11a4588b9c99a3050b1914e25b5f404fe4053f23558b108558bf47ea4e49e6b015f82154e7b48c136812468da666a42acc49d3580a95e2e9)
(br 114
(k 8 12 0x40a74b54bccb3a45a91ac1057c64558af8cce58215e52c642c516465234da5cb5840b165a29457b06321fe46ab74874a5caf97f312728cb05968dc4c59a622ac3d54a1ea815c962979687a8972add31315725058afcea55cc64625cb31474fd2eb91274888b1eccb2aca22474140a742ccea2bcab46b0447d96498a720ccb7a86ba3e972ad7257d293ea9632fd1514290d31462bae5e35c73166c509b314f2434c546a163626c5994e29d5646d368525d8229ca7a326b94db5a2c51cf69b020e47317a898a15722058aab097ace9257d4f98c6dfa1d6296635d17e45d4e8525d970f)
(br 134
(k 8 14 0x85236a10a14d89b2850ac10cb304812c4a1af846d2f98a64c1182a19aa74288b13294223665a866acd23646c59b04cb9a88b1329f4dad40a129e6275a163621426ce2b583897a2d96112b560a34459664f8759c60e2ac5a97e8b27c4bacd3212e8165b144b94e1c5162c458946b64fdd631c4d54e8114d23e99dad2f42bd458902b56093f2c44e50ac1335d209f99dac8ba4e99bac398b64cd2775a2f5b5b860a344690ab114258a2c609352a6634e897628bf24c975aa0597192bea78a7ad8a7a690f13e3fd7d6626687dac3f97e7b0448f64e5375fadcbc5794e4f89f43d665fc6d3220d1317f3f2c45994217eaccfd32cd7492f2745fad45397f3124e89a5d9646cb1063a6a7e4f91b59a742fcf626d1b4fad56ef1)
(k 9 14 0x11306ba85331b162cb3a48d94d6580e26f4ba6e0eb512f4c90f6589983889aadd2c50c10c533ba5567587f43cbf8d8a71198fa1e9712ebf658558669fd6a508a15f98a9919a628789fd4ae921e2b7352a6adc657ecb45c5c5b91b2dd075a84c9d307628a12025293150bf47e98a2032f46d4ae912f18a50c6dea848b53a52f809014c498a85fa999a86294ae92dc5fc6e2e9f12f212c59b8c58795f20e5bcfc9acbe320973160e315d243dfa8b18243d198393725cbf74bac7491f7eaaea63a4fd17e7b202b716a4d4fd8ccbc608c5295d25bc5eb61d2839fa511fa4c525524749fa5bded362dce942428602fdad9d4314fd458a12d4f14da64628f5608cd1013fa94c5749357eaae46132f5314a118a284997eafc80ad45a98b2116a5fa1f1728e30531494a1af8997895f2844cafdfb358dacc8c88ca153a162e910ab94684c994919d441cb3879194c6468550878a347e96e9d0f6498fd4eac4236932743ca6e1ec113f74887acdfa46d6e60a85ea1fa58c650111948dfaa108d539661673550ba59a4643e972fd10a4c9829b1722b6fd8c853cc4b73f5ea8d1822032f7e89b8396e26e21663358da844d60226e4a137015bbc54ac7))))
(br 126
(br 135
(k 9 14 0xa71428b1ae286931b1a2bb14e31cd7458599a2994d8a70d7b7d26367920e2ac328ea9d1564cb152e13aab6b898a354e27e18e62a70995394a4fd56d714a3d4d19aa7e1974798a5dca15f071269891ea709f9c49fb46ca9cb5d7a08f52847aed427509b5caf478a621f5a24bd1b50a658f130a531425e9253a856629d195e8236a74694a8c91329c89a0499aa852c6e92a163883a3c4f89faad2e53a44aaa9255a844f897558cb48d3553a34237634951e5098a9968b344957a688e508b9187583b455e10ab91417ab94898ab72b452e286ab172bd24ad10559e4d19886096679929317ab954e177192bb2505dc4d1e4194ef511e53875494e54cb443d4aa9eb418994ea1053ca50a535291ea8d3d846a9d7ab963ac45c8a725d4214222d32d75992735cb5c6435d3a5587348d4e1c53eb9246c55e8ab3149892246ce2bd12221662b904bcc57229c977aac5cabf)
(k 9 15 0x464f148c4bce95092e2c5a2728b3166f148c1424cb459a17b2b74c2d5f27142344a118220cc123d4b1948cee08323d4a65c664e0e268ac472ba465c8c7499a65c652e2562c4e94bcfd330af2ed423a468ac52f2d1623445292ee574c656f1f02952f1942c1bde31b74897cb4689ca4592f331e31b116464d14b9573f89b5c37a464fd2e2724fa0caf2ed235e86531462a5c09f66a2c45a5e7e939771912e25eaf93a372368c1c1d35f3291b44dea4bc8da0ee944cea2032f44d4a41c5cc7ce90a5304b127ea7a84eb134b9272f6adcfd2f0a50e69720e571f13f4bd7b138c92f0757acfc3d4a12e52e4064f0b788a52845089717c8358a744690150842a859a748b958d34748b1275a24bd0127f133a542750b19892f8087911ab123e25caf3ec4c53b35a220ca715f1325f015083454ecd13f46da246d4e8d395d2990cd80846d1aa774853ac44f936e95caf646c726a22e7e1b5153c53535e364fc265af1b18a465014e949405423a5255890b46d3327598af25c8d92e93a74b90e94c5278dac5ca47c48d5e405238dd1c13e91cc49fba636a7266282808e29f8db5c8590b46e9e1671b3990191c9d7abf))
(br 120
(k 9 13 0x1d31716e4545bcfcb92c5d2c703a57abf93863ba6263a493afc5b8b56bc863618ea50c72ee5e990a55dadc5e92752ba44689f4088f3a54a2fd6e334bf17ae92dcb31b8bc040af9d45897e998dadcc7978b72745a8b11d53a1fcbf4cc6dae2c44eb5c66966af0ee9f95f59afc4e94d49492cfcafc6c1fe3692a757eeb938b5274b116229c8f6697e2ee5e990a76696210a4c9fd7f1b18e458ab15b9aa2ceb9f853d7cbf8dba42c6363ad1b5a85887f5fc6ceb4eade2f0d0bd7485eba5d6133352f63643468b2c43636bf21ab70bd5f8a52f55ee99383d6b6264febf0979fa362648f25d270bd3d6b63fc6d7ee9226284b3588a574a4e2c452ba5d62fe36b78b8b107544e7e44e2ea563c2c638c735d1617a869a2a735c3450d66b1d36086a633566a9d764ddd612745d02b51d69d166b10d131d17668c745d6289a943ad7e668b12fd662eceb8b913176cd63875afcb114e38b361a2945d891a9c8f5589aa9dd629cc74db35a2999289f1214d4e2bf23c2f53e344b32fc284b39aa7d33371379a8b326ea14287f0fe995f92547c5c5e8b1868b18b8b1163170e2bd9a8cd26cb11a2989625f838c353166cd53221b1727cb313f45cb35c865164669c61abd42a9c5996245c9d2c4b37a88f17e2ea9a176628b2cd6a45cd152b5e360eb5fa74cd17e4b85553d50b34f54fc845794e2bc9d4b91619b474fc345384ea5c1d7354ca9caf66b45970f)
(br 122
(k 9 13 0x10d5090d5ac6c90bac9fa1642dd6434918ce8529c214ea4cadc4f9cb378dafc435d6272990bf72ba45989972b055e226e521a2173f3adcae94b8858232e985b952f3f2ed6f1f1199f8c199a16203474bc7293f371ca285660f2853a53e2cc9f4cc8c5a8854e9420ff0d4cafe36d722642d13609d242c2dce99fa5f1308dade2627e58adcc185cdd422c50b44e32c71436099692933748e9484eb21675cfd339b8295d2972ec9788574bac979d3338c84badc6392e8f2fd2f3a65a1ae4f89f50cdc428992862abf8dc5c98875c5d6a528b32165db1c55b956220498a746ba2eb529427b3553a26a12de5dac44f89f33879284bf8b8b9226a5226a11662351eb16384d8e2a12c43c962a56b8899635f0fe294eb18e3693f3146c5d4e858d9132fc59ac44f89f9b8bf8b8bf26c8d1fd4e1423cc84bf2c5af1b1352e88b2cd6235cb314e9f988b522aaf2fcd7136a790cbd320b52748b4b89d53c342e57e22a91aac5392e9990a7c1564cc853e2954e44d2e2d44f92eb95fb945389f29e422651525d7e58c5d961568ca9cd722658a325aa5c1e54e42ccb4bc5c5da2a484484b1a1c5d2e4bd216ba2c6b94e35ca725e421364cb5c973c89758acc0f28ca154e2d429d4a4c9367910b42ac5ae2929bc2c32c9b9089b1c563434bb94449428ca161e4a54db1d830f)
(k 9 15 0x5da4ebd24ea5022da2cd9fa4e0cd4fc6c9399ac791a34539764dd2326c8d4658e2351911685cdd5e22caf45c42e4e27d3f45845cdd5ed152a8426d272365a136bb49e468c88145c2e4af2ee5b210995db458a3454a97099628c52d5662c4cb2dcc511a58ba5ca1a26295f72ba432e1a12ecb162e972afe3e072a9c90a5e86cb17e538bf9bc6c5fc961e21a8cadc9b93d4de1f1b0976284f88f27a9f4bc654ae98b8c53a43362a748294cd599a26f0d15288ac858aaf9ba8442cb73162e5ea1ab510d5a88692e4354f53938d10a758c351a1a2cd1672121a68a3c908f2af62c3ca48b70834792e4fa944f56a4e497315d2818b813f41ce52727293a8a9774a9427e8b52b35a212e9388f25c8b5aac4e9045ac4decd86c660eeb12e939072331729a49da28b9274ad3518248d322eb1d1750cbc4549763c4c8d91b49d6625e2ee952831d82839ac2ed56e95e87925e3ad3eb71764de3612e8aa045da7d6f1712f9992f9392f2f50d04f9e66f1726e5dc8636d713297a2e49c8dc4d7a2ec9727c2cd824c97aaf90c1d6a3a47491947c5c8c92d11593a85d2c7236465d62d6422943a94a9708f25d4a2eceb53a35a28b89d11ea522a52a858e15e8d13e57ad57b07669270eb9391749d321d626567279285ba2f1522e59c9e36b524e46e2e237176591742c509672774b34938599d7279291749c998d885b34539352cd5f2774af57f01)))))
(br 133
(br 94
(k 9 15 0x2d6422bd2386ba40ce7291f253061e49c21a72c9e4a9912f93b04486c70724225624c8f72c964ee957847b048ac1d8efb0b511e8b3ae0e23c749fc435d21ca86ba56b1b6b866cb4505d241d23294ee484e93356614a59cbcc1056d1efb52ba66b275798e13139a4f2f0af22c9f2551a35d6a26b2f728b516b2192a646390e24a9ac9d2ac1878eb1530f0eb2ce6b27131879d650467939354c4b347c9447c6c555d68d85a95257cd64ee95fc044f9a231c75afe022fcaf31e1a43c8691eaf0e2808c52e49f4550d429014cafe361068b1063363620dd69f1362e53e294fb47b1c44c629c65a8a88f28e7da467120e1aaf83841a3675cd427e8b3ad3f0726a13f358d8b39389927dd6bf10786852c9e6aaf74bc43ec5589494a2966ae92032f7d9151d2a52cde327068a1a74a0de213f637dc1d5e3edae254b909f5cbc44f88f588af27e9b66bed8e29280a94938b3cc50e173316388d14a796bcbc688b963ac44a966106d12553e2558ecd87822e8f3f46c59e620b998d9e6a48c314cf31a3c3c4d56626aa9454b387b5c578ce09d809d25ccd4da1dc7f202679188d9fc6759c9d7efd)
(br 148
(k 9 15 0xb5235193350d22e748b73a58a20e8b2cd178a99a50d3f868b772bac9289f98e57c1c25c52c3cd72bcc74ab062a05296a58c3dae49d5e0ea4c91a52a54b163b05ca41c6089783c9c3064e4e5632c73f83abc49d6241d5e182959fb1e1a22a72c9c49d8a49e2a11b2772abdd2fb0c7509a231e2625cb72bdd22424ca84bf3a56a41cbf122b70e9529f487a345b9075797f2d62863c1c2fcc7509a29932c5f95ee966bc425dca25d1e16a4bb95325f8b345c75c352b0b59788d2d42d4b99fa5dd225a9758b956e23c78886a572f44d4258add8e2465fc6daef517e24e83abe1a0fb86abc334e94b8cd3a4969f6938fb83a555e3a56f3f9c897abe560e993a5c3ee3e25e4ab14979630d0956094a59ba64eaf72860c344bdf6e52cc2cd7f1b6b8d71ca6ba5c47e5672c8c49d1f1cb3f4a8af4fc23e7f2b27ee558bec5092f7abc58e0a55ccac1aec597862acd7e1029111ab9095b2d2e1cd8e23daea54ad24598e5ab8a529eb36b89799a7963c94509624c92e6b8871169717e97b5d521f4a1162b963cc61efd)
(br 88
(k 9 14 0x31d1978b349193f12a3acb5d61828f0a6cfe0e9724e09fce4914ad660eaf15e51c9aab3272b33f47b1df6093d660e5b9d441a1465cd465b343ad7e23d3920d6e27e8383ad5e30d1d208f63c944a8af31e1ac1212e97db945992d728f13963675874a5c59c6c4368eeb5f8cb16e74cfc1d68f0d02a56f2d8fcac1f625e5a8f8fb955e097479832d3c45b847bed832b18208f96b05f6e563896b04598b33998f1b6b8a4a6a8726a968abd269a18ea5149428e6b392a3c2a6622a4e50ceb392a644b863a1497a684098e598714a9432861e471abd25ca9796b04cb87bd43ee1a4c52d09593c352e3c4869cb1b2568692d72a5d6e075152679fa2c2d90d2564e975f8e94fc7da5a2564683b4413c78ba64e4889741c3ee0f393ac3458e3e12a971e23c5d34d1a24ad064f2b04bcb4fb8f8e9156d125a5552b496829593b955e1a22cd7e67166689ca87055d4396a564ae82f54a92b4d496b957297878f1123509e26724e4c6720b6a14352e3449515e4aa26a19191f4fc5791f2b0531cd1f477d8a1789d48f8979191f4fc96a6aa0ab28f7db9408f84d5425c739692ba0bd52a1434b9b4f10e2875c84792b4192c3d8efd)
(br 82
(br 139
(k 8 15 0x182f50e5809e243c28582c77acbc18247b1deb1333484897425ea92ba48990f404f11163ed1ed710f3ecf1429969f978f1668119409427894d2e8d8f175a7dd3351ea04fcdd4235d6a196525012551e8d11ea187bd487bec4f8fb43d01478911ea9f4056ef19789932d9a22a72a5d2711e464f14fbadd34d04b91e23cc13358efb8a89bba61209f8dcdc31e2afb16e658c7394d760cb44798e32c854f8cb264c14ac3dea39465b348dcdcfb13e31c9f2e92a66c3e022647da1e80a268f22a96adc13f468fa9f8aba5e359)
(k 9 16 0x3049588f93bf4959a2182f508f93a7efd63c4c5762a1e260b1dea3edca41cd72dca49e287b1dfb2f1facd1fae924a4e99a31c63bc44ac3dfa1826596f2b0c17a8957eb1c7e8c143deae596d647e850bf5013064e3049f0fd3052a978791b304e909587bf5ae21e4b602c108f8092a1494052a89a3d42fd63cd416eaf12d7a9fac75096a41cc718eb7788af20e5b8f563bc4599a23d58ea11e2b52e87741cd70f1578e575adc3d4fd5090123de2c715e8785bbd4579f6fd598f1549a23d47abc58e08da0bd50172974a220e830c77ea84505fa9715e3d52ecb24e1cb0f4b87f25dae25ca163b052a34478b1c8792b80b2d9a41c72a0eeb1ae2ccd13956f271ca938e57588b1173f839ae4acd13948cc1c689cb1f125598fb3c5a2212fb72c9d5e5174d343f52a304899d28f1a272866c3d2795b2d5e21efd3a5aeab24a31e2a3d4e54e8d131d9a1ca2029563bec638d731d2b0f18ef17e872a7449d0f18f2f8ad7463b34989d243d6635d0f959ca20225e267d226a1149495f650a558efda08fd454394d77aad46898ef11563f51550a54142af959a23c58ecd084c9d3f3956e6b893b955ee9a681f650bf4e50b37ec064e25468b361eaf087a85fa21efd808cd78b1c43e023ec1fd2b0f7eb5e6a99))
(br 76
(br 154
(k 8 13 0x1374bba51b1e2eb050d5cfb7e90d334f11426892a59bf42d5d2e5091c34fd3b84bbf486ad5670193abc23497a2680a85fa12a2bd9afd7d843512cd78b1c39497ad4fb3f64e8db5c62909455f6788908b52ce5ee58089d2542853e21d5f2f7a8b30d147831e627a9e56650cbc36a2a60966957e84a85f68942fd3c42555e3c5312853ef566c3c878454cd74cfc74c9c59a2b0f7d827dd2cd10665c35e213b2712593a1e75ad60204ba7dd33f23e97a123a67eeb22e978cd92c3c2ce1e1428b19d3e2cca96b9e31b7a8a391b6b97c404d7868775493e6d1274fd524fd3e9712a8f9274eacdfabf)
(k 9 17 0x24b6d7d92325eeb80b947592f4961e9f88acbd0f47c87cac4f9d687c5c87b96baf524a8a90f45deacd24e43da209f5f96f319f8d749e567291b08d3950e4a99a6bc3d3624625e570f1ca255672784889a4a809f4788599e4cd879f6d12845088aa848d8792318259c9df69563bf47d89f1e2af6689babdd23ac4850d3babc809ea7e92178a2d7e1fa0a17aa7cc766c3c8798e12a8d1a2cd57bec578af7499af10fe548eb3b91b3ad3e3d4fd21af145509458af3ac4fe1a7ea2d66bfac8f54247ec3c8798efb1fa2161a435eaf12128093f7a8fd16a2853e2852a599caf58787f25caf1ea20e9f31e2aa116672ad5f6435151668ba1af578d648397e47d2112583abc50b1df62430778872c6d254566e19a4055235d2b2b24ac73948a90172c861f6b2e886a2a31d0f49e4afb1ea808af7d8d743d564550d404f55fd544b8f55fd047d90f7e8eb3f42555efb8a91721f2b7aa84435157d9394245fa5f15505eab50b586a2a22f2f0cd87cadeaf140866a5cfb21ea10cd3d55ef121e3a484a2484a555eb50975a8955793f3f5162bc7a92f7ea2d66bf4983964266c3c4043950e4a99af512afd87a7c3d61ed71ea8a9ca3f52b4552a09550bf5154365e396424ac78b459aaf22a8690d22b3f7a90d7eafc2865e3950e1faa14a850bf4f166b1e463d44561a689ca63880c35151fa2bdeaa197a4249ceb74c8c395ea12f3f49c47badd2b5101344e97e921038a1d232f3a61a27f177abc47a8fd938f13f43fbd6364553f4850d75afd6f4d))
(k 9 18 0x2fc5aa3c4bb2c152cd5fba412a50c3d6627474aa4a14bbf47e93a3d52ec11e22fdea43c7aafd96609d221e12e9557c2444d8e6ba1ef518e87b35fb7110632cc14b897508b5306423c46b98e3f55ea11e2b597878b2cfd669d23d48f2027ab2c9fba57f4d080cdcfb3c50f5797e3f62a24ee924efd4b85faa5d624ee9057a548b87bf56625c4e8b97ec3d82059a157ef53c43d57ecb12d43deac10f124ebf66ba412e953355e3ed238f9ae3454916660bd50110ab987bf6e22bc32ce93055e830954b5fa74a5c8a9d2bf04f9755e4e952f11e2658b3455fa1274aabdd2a1a6a1c8797e13ebf78880ad51e25d961065085c99b3f4ba7c628a92859abf748b560c5c49dd6608c543457b35d217e78c9c788cd7ac3d963ec256b22859b2713a5c85ca5d2a2859b0f09587b5dfaab1ca83868a2ecd3948abc43951787bd5961e2c51d7153948b875cbdca22b2f44d8ef55b82555ee56080b74ba7e2f3f2422dc93abc28ad612e5748638e972abc729234aaa4689ea809d25fadc3943052ac75785fa1e83b2c27e0e579ae4fd7e6714268b1d5218e68c4ce913f54afd6e7508ad25424a9a249d2372a1c48d314ae1e284e5254d193aadfa05493ebf42bd421d3745d3ef114d12e669c61e15f2729b0f8083353f0f78b2c35c72abe02c10b918a5cbc52e3c636172f175854c9c509531b1015493eeb5f9ae1cb272ac7293e8757ba44b90f6b897ae58e0f174c9c4ab1d5e49cd725d7e0675f8bf43dae2849563878b2d2ea904a97e97808cd389132fd4260abcea24ebf172c707112ac15cc3c3894260abd0e15557c9cd72026889f5c880aa57e668d70e280a5d2b0f55bf66a8d))))))
(br 154
(br 116
(k 9 14 0x6bdb41af5b9f9d635e37591d6bd0eb46d3ecd0e56391b18227d4258cb423e667584f1fe361d68da7c45b5e7ef186bd425cab3f8a114a8325cab47850c6c1b542c725d3e46cb325d7e232e50b946919528715aa7dd7090be2ac9325c835f8c52f4102971fd56cd296720bfada2c91aac91bad1b4f88b0feab32dcaf704592e54afcab235ca25d0d5b49392e7ba356a23d2715615246a7e4678bdd4a27c4f9eeb52fcab156478f752bc57b012720ce29d8cac8815cb14a52fea1bd53e0a62c4a72dd0c8f728cd0a5478a53fb9495a0229c9772afe4e4b417254a353f3f0a733b345494e478549e33f4faf45e94e23d62e5638224b3a795b0fe4fd8e7e672032f0a97a8972620814b91aa9285ea9f9fa73437b8234b54fcbc27eb54f8a772a3dd62fc8f08f66ce41fd7f2b17e478792da7aa354ee51ca629315a87f528f59684fd52f513f7abc44fde298c551a2a47594af15ea7e36fb)
(br 101
(k 7 13 0x52b152f0f12e9f12b4ba3612e9f758ab234669e44c4f2205212c4a93351aa70da91afc4f6561322051a8f2969a1c4810f321304a5a1a5e1ef5159919155f81e5ea52a7c8696a46afd2e13a4bafe4e1529f25c7293e2352e790995a8974cd234e891d5d4d46afe1f0120296a3211a3c9a23455252d0c7aa1a4366612e46c345291ae5a1a9e1e1434b854d0e630f13a5ac0440850ce2975a88954b957ef7)
(br 96
(k 7 11 0x8d9d70f868ab465caf70792d48d919392ec14b335ea3e320974a8973ccac2f4ce14a46a5e8647aac4694a5eaee1f0110a5d847847a161eb111ea52ed060a723cc6a55088f43c1632ec3e8627b0fabcac4b54abb4b8bb11e5d89ed5c44973434bc3cabbdd56f5)
(br 76
(k 9 16 0x2ac479961e5ac340cd408e258a3e4e19b312c61e0b598d0dee9088972bec335f63ee42194669f61529d32cc5410eb2ccf32187bd4939ee31c47c9c1e53ef77d8fb2ecab12a7b994529e61e2467dbdc5e93b275f92117f2712a6b88b5fc3c919f6f75ac047b8f722d7e059cacfb87afcad9f6f75a94a1f6f721e9084fbedee9d7a88793e5da242ae1e5d9c45d847c3d56d166bc48783c94275c3dea1767ba6eb52fca6a629c95255d638a8b5295770f808528f2285ee5fc04868f529423603314561f2b17a66895cc61ebb3ade229c6b8d72ee1a2b69d809cb2713f869ea2b2b5131294e69d39602a8c3c789ca808538e6e5adbdc789eaeb7dcbc4696a166758a798c35ee29c2ed4e9f2845991e53854a9c4a94f2111eb1468852ec53b35430f08b4f9ae1fca93361ebf7a8d13148914e3153d27a954f97f1517e167593ac21c7f2fca742cc61e1cdae1fc8f5d88d12ab517639a853f0d0734e976668a92ecca4c42b73f53c8475ac51a1cc673344faed42f57d87d9eebd334669ee87cc47b97e66c945f89f468b321ea7162d727c98966bf4e89f66bd42ed0e14f0f27dee588a76687f5fc35e31b)
(k 9 14 0x16a29d1a50c3cbf053cc45a94246c361ef70a54f8d714e9f13ea1918a52c41630d0a927e9236cc54e8d10e4f88d2954ea18784f8e545c8c469426d1630ff5787acd7ef510e3f97e2354e2353e13d50a7c6b9ca4fa6250afe2a0b35e962651514c53eb513e53962a11425f94e8d868b12945899427d3a669e43689f5994aa11d62842fccd9fa9cda52a35eafb21e1669d166a53f92b1ea6694a5e8cd3d50d468873fc3d4e14a53cbc46a1c7a8a786ac5ae11a91c342854e314a19bc3c508a74694a3157afb4f8bd1121fd662cc3c549424e9d45093ad718a5ea7d7ef10b52861e5f829d1a52875a35622046d29452a547150c3dea2fc628cd988bf334b17a8bd10e8d2c61b0f78835ce527eb72d19a9e9a2294cd508812833d13f9ea84d14ac541fd6a1c57a284b517e78a751a2cceb58c34225422cceb1d6599cd62214f152bd5f617a4e85da056a58c3414a58c6df60ba1cc8b4e99ab187bd42944e94afb938988b559af4a587c042fd6a4e8b5668cd528a558bc64a8f)))))
(br 94
(k 9 14 0xa72e4d13151946c43cc72ecebac87122aa72fe363ac4fad5d30d10f868f111b3ae1f0d4c91921f0d608bf4e49f395d2f70bb8685b1cc9d0738793ef718b1518ae50bb394e28f928f10e2628a74688711a9f176a7acc3412b594f8a95fc5421b0f4390d43d4e43d7e0e70d0671ceb3154fa64868e212b1546a3e3629c46c547ba5e478a723ce231c8f46c34638a1a5ee55391f19608638c74fcb45f839c9d1e95842bdcc73ad3f2511e5f8a78d88727c8ca9dee27dd611a8ca7c8ca9d8ee574bec788b52361e19a8aa35f6395155f8fb43c46d7e2fe1e7f24f19928b53941f5e25a97e2d48d2fe37151f6282a95f8989fc939763fd656b254c8bf17e3fc9c7888f27d6a395255fc6c7d9250feb559925918789fd4af731dd22ad1923413a529ee7f558d75a91a3ed8f5960c04749e222a9f7d8436369f232d71155ac0447bc5161171909f29516f10d74793efb638b511e27e5a204a93162afb14e22a7d1c4c54f88d28b193151ef15d886bc48a8f154a7dd707)
(br 148
(k 9 14 0x234c518a86adc4e4d745a3616e47d2f2d0cd3a52e434e95bad45dc65d70719a25465ad49798265c3e1a464558b7758eb2869711a87b05970d72bdc9289f91f96a5d8a08d60a5460c8418a998dafc5291a62ba62a23c9ea4a9913da193d9391a1d48d29632c108d2652e3dceb55962534b9264b12354e29d4ae9728879625f9ee2ece51caf797a645893f5d98e11f3f75c1c29dca0975989753a048d4a847ad44c51e8d58b061afb1d23a4748931628f3ec956a0bf92c3c4b88547c1d8a43c3acbb4b94e0ea46d1c812951f0766bc42848d2947f31c5491aa77d820552e55f8639d6a5046a84b118e3fa95f71b478f71ca6bcbc3f9e20fed7058a3552a77d83fb5d7f1b4c8639eefb3ac5f98e3ed2e7511550cac5586397e8d5894e132b513f4b51ab14b87da32a71199fa5d4ae535dd23dc2367b92ea972afd964ac72b2c5fc6c958b511e9772bac28489aa51a2a53244d4a25c8f58aed6ef5)
(br 160
(k 9 17 0x879ee74bc4939524ec040a72ec9f4498e68c95e284b349287bcf612c51e226284cf60241c2ed1b4f97efb62863a36fb66c54928688bb62c846889f62c55f6848aca4e84c8c4a8fb1580b945d884a5c4fb3466a2b2f10f27d2ecb6282d612eb2422d5cabb5bbd49299a0bf54a42fb425ca2ec43cd725cba1f5d251cbb35d835d3344b8e575976b77aac412ae984901264cb1015aba59a0974fbed070b0adc3ecf74fba65af108da5a9f74c258a132608eb14f2174bec74c245856e585964c9d23a48d9ee4b976b7a6c05ca18b0704fc1d8af113283982fb16a22ce565932424e55bc062a4acfb22d153ac75858d3576b717e0b240c052e759017b88f0ce45a7ca6a5c25e9a592c61ecb072bac90a5af714e4f8e54bcfdf62567306d2253ecd256970b525d3e29dcaeb84ba5ea8d1f627a9789fbad2774bec4f8aea7ac12dccb72bde324f4928e546c8da6443d274ab067a31c8da3d9afb8a831cd1669d21630f478f75bc946ba1f1578919314658c53956e60cf450d96f715d16f3d72ba61221f2f3a44c9965bbdc16b2f4c90f12f3d10f53bdd961764bcf465bdd6e12e4cd521fe4f3d74b942dca111e5ba365e46d2715293b2c3fa64358813ca12b79ec542ad0f31e4a23c7bc95d223c9f65b36021e2879fc62a6443cf7a1858a26978e57bd7632c10246eb4f9cc7292b3ac534fa5e12e910f538494f30f4f8f743c4fa1e8d21ec54bb2c4ad8e32dee13e72a5709759092c5135daddeaa5)
(br 166
(k 9 15 0x3d42d48da348daddeb091ea72c0443472ba6127b82ed1b1511ae5808bf2564f9aeb521280a348a850a36133f053a34b512aa14f88acf56ebb7ac8c868628e52354f0d7b91508f46b9602454c1404628b55492b29d1b31425eb0f053b961a3a62a22acd176f50d14293ae5288852ecc722acd3d54205fc9e1b2b24293ba4304ff155a874b948dbd47b97e1a28531cba14f1b91c344f8e9638c73052a4fce530480c6e471546874c847b897958b32fd230d05a9fc972b290aed3e5fc558afb075a9d0e7b97e3de4a5b49797e7b9d3251ee4ad7e565d30d5a84f97687c959a1d297c3443cd75a8d742977431ee0971b5f8f74fdd2a90873dcbf8d976b77abc4609964796e12b09748e992892bc59a232f723292becf11f63191a3ae329512e25c75a3d0223d2611eeb3dc7588f5dbc56eb5868b73dc4b64e4351afb728bf25ca111e3a52eb51ca459d64b84bba4cba3902498a73a4cb91a3432d1b91849a64cb87aa4759ee9f89524c972ed823dd0f658e932c459d64ad2e811d69347c647b8bf3c636395d625c4ba3d76b77aac4749ee03f91a8f11ac14a88f669d315465f64b48790743d9a4fdd21330f7bc94759768789fbedd315788254e98a85892a8f3a51a628c13de32fb073214cb468fe24b514652a4c4a70a798a64c12329894ecb7b88532ca918265c65630f7a89521f3d46466bdc254f721ecb8c8f71ca5d906b15bbd44f8fe454e59189733632e98490f2126b0a92361e8ca54468cb87a3278bdc5b9d2182f73a4b72890f2546596ef73a51ae5035d828d4a90f11e5bbc65e25dd31504bc3d962351947b3602a5)
(k 9 17 0x7bc94cd1d2485f684b9424a5a9ca9912a5a9ca8f7d9e23ac87bdc4a89723d6afb388749972d12eb53c5522d4f15b865c3c39636fb3c474c8c9712d7488721ea723e36eb1e296c1d1b0d10f4b502918813a892a635d21ecd4f443d4278c352d2e892a6486a5ae932c4b97e1972d409d55210f538e547833a9e4629c8f75c6c48ceb87b2c27f238686bc8ceb1ca9796ba51a32c5fa46246d778c6c72bac4b91ebb5bbd43a4850ab0ba5890b0f3eca23c88f2dcb15ab94c59e872a1f3d849434bc1fdf6e95b47ba362ddca25e8da9ccb87891c6d0f8091b43e133d7a83e99afb0a98d842d4458aa61ef516a23cc766c064a0b74f88dcf4ff0113260996235eb0f2ba117011f5d2f111e2850a6092a27c4fd3d27b2750d4e7f095609ca977499afb8a9093ec3160ef124af509f7ab2c849eac104fa84c5849ee1eec5788f77aade5aa5))))))))))
(br 94
(br 133
(br 91
(br 90
(k 8 13 0x7790730602a30a311e8ebc5056888f24e6b44c3f91f0528e0211f41c0c23f4192c9dd2a50d17892727e93cbca310d474d71306b0d66183c16023c4224a541c9dd2af242939053a52d4841ae5e0e69f2960a5fc6c4b53982a4210b1b5fb4c57a5e495d25f92f2fd0b27808479cc34d3e7b09f295d28381b5c4f9053a482cbc80926af3bd1213f35a7c92878bbe1a7491d4b52780a8d7eeb242899632033f8293f3c5d226f572033f11d9b83ea63150c32d41bbd464bca34144fa628ebc451bbe3641d3727d3f038b5d0127e0a25b019fcbc4065e1e31d89bbdd61a292c144166e41a8c978838fba6069b)
(br 104
(k 8 12 0x4fcef242779d2af1df0308551a0691a343a55e47c52c048ea2aef5184897252a8ce981aac8a83cc74ab23a5b9f83fc7427d1ad78d92341d3f095b5e9315578d781c14126b92444be5aa53f92123a1fd73058d8b913f82c745c92331296061de9b0fd24f2d62a0a1de838aa448a88342ae424477a0e5aa551848b15051463590541c1c0f2b95693b49d1348a3b1508f8e8b61d491558e941a955ef124e146b913ed713f93abe4289896b5d0710b3f829052bc47e0a244ad97ae4215464c92313049cacb327e5e23a96a2b4911a4c91248d060ad77e85962682a44489554160e13ead8aabc5184bd1fa0a5b0548ae45692f44e5a47d138e90713f1f82a95e2d3)
(br 76
(k 8 14 0x18e8dab66286bf48da4e72c04869ca455deeb1d6e91012b4897e8913bc48c04598b37eb5e3603bb15fa91518315fa86a3a9109bcc50659b5e06494ef21406781a4f254552221a80d550ab3033c550d778329de024068224b019ba8dd6bf059c94892b5d60856bcc4988d65fa26ad7e8bf21442bf45fc9490b9602d31068a8ca0cb311d698c345197f1d8091d4c444c9b98966435d626ceb2bccb452028ea9497a1a25f3744ec22fc5fcdd1398c555a474578ad2fdd74515a0fe41cfe3aa574bc41aed30d790a06bf758bf3c61a18f410919797eeb628f117e2a4f19fbac495d703748a52731307f2fe371d1396986b2fc59b4c738db5c838af9ba7e9792f25f3f5fbae0305)
(k 9 15 0x45477a8c4fdca909d303107206c172889bbe2a3bc89c04e991a344752744ce580b4c77afc3149b758eb0c254cfc9b31e024fc26e7eeb27e75c0dd30524e3be364c51121a8ac6d7e21442c74e569834e428da7f0182d3c57a06151aebf486a42eb1d70315e81a0e0a15789baca784dbad2757874a0b038f913779855651d1f11f185fb1329e938af8398e8fc844c4910a518eada0985fa29472ae6072f172809072432f75c15a635cef49c35cc210ad749e02d31122ab315c89f6b8a32ccfb0310349d224e897a7ca4a06a39159ba4e91b08a325e9f07b4f9f50aeb5fc94242394295cad774a0e061dea30b974c0c44ddeeb5590123b035f89fa5eeb0bf929cb01698a688352ae4839667591f31d4aad059a4441a95462949f28d8e0ef43a44a375b14314e975c3428d227589f5c8d33ac93b1d5b151667590d2e4eba2a2a2e45cc4ce952c75e240469c4c145adac241a8ca2a9ed3839618a9032c2a7b4d66b91a681b5c40dd280841ae441a72c578a949c8d7928b93a66e314e91230d1d24e6d7379f872cdc92b4e5e0891f64ad34fbae0b17))))
(br 95
(br 117
(k 8 14 0x93911a393ea304fd56228aab44fa3a82ba440537518a940cf14555a20a9acbcd71625151d9acddd20f197ab497c449f89f35e5e4766ee9aea2c8a8ef4044068e4166f6b8d85693f1518b05093d066b01978628a31ec9fa3a471d4348ea5291c140ee9f4065e19e8e40dae27f019388328c80a1e6f35748899df551358fba44d51577cc449e6b010f1a3c36229912d0f651cd6021e3314349393242c06364d448e8e4d5296ba6f0524f0d74ad4244ad26b01103aac465e1314851142d0d1f087599351ed164fcbdae4b515214aa8a321602ef2030321e8d901a8cd66e111aa8a0a6602879382a4aaa168a96c44a0a5a5049a2a4e912a3aa8c90891ae95221e4e9915d8788793a4285aac0490921b084cc843499b0f9a9492930f10e408cf2142c168f25)
(br 126
(k 9 15 0x19b0f172d304fcc57227d9ac71a66387134d3e8a8d359b5c40d1b146d31464fb1d724dc2ac9f33947b1c3c5193ec71265053e27d0f1b6691b0b343d064e0ba911a69318e4c5a69f6b9842e4cd44caf1e26699e8e2361d280a82ab27e7ecd2be6e2e45193ecd6393134d0323689a626d2cc4c515b1a3681cbc4d54f98c3d0e115214f72b10f4326a499152cc2e9b50e4548dcc53f37098cd6822630faecbc8dd1c66a1e2cd31819038d905262a0cd48d89f81c462b4f6ba2c699012b49bb149fc4c3888724d5a5554162c9d223c49b9254358f1516631d2727579414c478c342a90ae9668a0842c7622891264591b20c87a2d5231c4498ad34fcc42228b429358d93522285699371174326288d3e0693acdae9918e28c13545cc61e8709f9f845a7c8798b1d7228f3f0b1aacce57c3c51b1d9a26aab1265b0b93db1c49abc174f649a8e4e262c725e8ab4c9a9354492b8a91111642a4c97a9f3598c3ca38f649c9daefb)
(k 9 16 0x9ab1d722630f6b88bca48ed05df151174984fd271d4557257bc47887b13f3dc1449cf624e5f49c3515489151e2cd4f893cd4b324e7b808a0c549687d86d45ae4af9ac040f73f2630d454ba49bc55a3ed0322658d5598c55052624553186bc498a9a24eaf02a6628b87a4ed79a887b5e0b014ccbc6998e90a2a878911ecb34c449c564e0c728d9a28d5f1577866b1c34cc75c99a34daf2116b9899a2635d214a914f98a3daf0f053ed65191f1731d37988b323daf031f621d1e26416ad736a3e6223d672780c944c54f47498a3ac70489fe3b178a820b1742a4e911524964eaf12542849a1662b924e244950b2815993f4c4b3037a8ad427e4a5ad550acd15224a45aa4b31169f429311ec81a4e4155542acca7a4e54c8d32d7808b34c49ac748ad3c3d8a7b351d59d1ca7a1a4c849b356b271359888ea44b98a893a4427d46cd59c5de31b18e8193110ad787a4e31d1b1376bc0c9894f6bc3d1621b1b15d4d5af0f125a093125eb3aac9d3228a43d378e99a4364eb326e15f4f6294f5cc55e221e912bc27e3a81a3624ca3579f4818af87a36997786bb4c8a99a22445c55ae18ecd286a7b5e630f7dc443c422d0e8bc6c9292382c3c45c438db2598c0c4e9261ed47275c84fbc44f9174fe031b04990659a764b0f1321fd261e27d9ed472726e2164a27e6a1379aa7cda21c4de6a9f24d12274a322e9f59c0d9a21e93a2426b1b9ba1e1328793acd5e09f4292386a4a13e8582c6c42842acca4aa32382c3c2bd27270b526e8b28624cdb2598845a649f1169359c0daee9)))
(br 99
(k 9 14 0x66bbc4c65e668950e6ad315324c516fd06ba54b9039a9682c57ec1418256c543361e9977898a1b2343c4c61e15b3143646997ea349183c91557cdd46137230f2a556889a5428e6289b1451ae49b92f989378ea26ad12f27e6e88866a5498b15fa47491c4c9792f52cc55b5d458a34348e92f8990547c0444e029513748e8a5152a262872562a2547921d4aad4c823e02a514aa314636a2a28c8727d4aad13e2941c53eb949c1e2ef10a327c35d4a51898a94d74f98412d56cc41e662c5528e543d7215a52cbc222714c65e9f6ba2c1cd5e98892abc92a95134798a31489ab452a55ae997e9154c49cc1c4fab456a3a2b62628cad5ca2c2bca556a640954fa954624e0e28c9f56c5de224327057ae48f5190782c742bc9f90a0ad708f3050f1380b4c27f2121e3f67ecd4d9154fc44ab493b0433932cd5781e27ed8e7693c7c4895e45572455015299b3f518a53349b0b9334ba52a8c39642828912947294d4c68eb951c7c6b87e94792b35370f1ae82a3cf649caf056cc5fb1f093a63213364a33531889274c4cd7ec3d0e1fb3f2430707320ef13cae49a91541e2228c889e27952cec3c8f15c96241e433122283907415fa8a90790b5d3efb)
(br 107
(k 9 15 0x116b512f5abac82874a948f5ac0c45854a64c1074c8c54c450e4999c40ceb279ed06254e9206b146874a03232944a99a24ae95295d6b0f10e4de064bdd63a44bcbe3fbf40eb929c495338fe931262b445bf421516e9529251d305262fd4ca1e1e10133a4e75cbc749fc19c4e92a529fe030f5a823f0529233cbdfa12b0f809ec6092f839fa214fd529053f44c5fa5050580c3d328769acc22d1a14b2f254cd26a52ba56a132fd69819dfacd11639a4f2f7d845a030f22a20e0e3a49975c14224d195b4c87a4efb49abc485320fa41d06b5485d220dfa243077d93748c74935828404e699346468d26e91852cdc98a3b2380ad6360e59bba422dd28326e4691541c1414a1fd67372628374ad6063a419b2d839d2831d228f0741c1446957202990e59cba56b2375905042a469aa664aeb25e8892f90a2afb08f13942c6e0b010a5095488e268d3468c544985d1e6df31978c54948ab460afd69a7c8295a3ad270d166c3c334af10a8b87bee2248445a3e1173757a42eb0e52745a9524450a672bc8b92861286296a28ea928523a45dd69194b3982c3dd204f2a4cd456ae7d91568abc47e4a11f4747da2d304094ae99c9014c5412e8a09772164b051314750ae94586720298b35f622b414e51119b3568c3dfaab)
(br 87
(br 131
(k 8 13 0x41477a02b51324596a2265968bc42360a20a97d042cb45e24bd053c482c04e95acdc9f9de75a0c4952982a4225e592c67ed30e59fa4efb0d12648b145528ad59cdc45c8c4991608ba2ab566797885152d4466e44d4591a2d1a0f1a99de7d1e2758e93b88ac1452bc6a6455ded14183591f49d0645d8df651c830d67724e4852575d4c4064e3ecf1a284894b2528e97b4497a65d6b369a1c4bd2d504a2a5b3748de211fb1d14415219fc55f61053a52688cdc45c8c8ca42b1bed1a0cd80915789d3373eca2c8d6a1f7252aa86cb4788f1869d34725a9c92d78c7c16282c967616af1a292527296b459a47ca2c85d357202414ad789214651d74882cb424e8b217dcfc50525828a3c851f78bad069f)
(k 9 14 0x919827599c518eb748d17e9dc28cee1d6d133d1c24b23345fa099a2c8de2344e94353575875a8c48dfa1d24d52aeb48de267a38748b3295e23edfb45222345fa74c766e9f0cd4b5a2345a67d9213342b4a39b83ed1513aba947489513ee912aa36896a4dd32eb7895c11b23156d17e8a2a46b3789f613551b45d68710e3ecf156878acdd219c4f87d99d2ad11f63c5a2990875045ad3468a94b392ba59a22ad11a2b109968b34335a28cbc49ca4a20511294a4aba939bba63a25ed1167251053e967010f121e42ad3044a60a09378cde3a1f5392a64ae975c3c3ac30cb5155588e8d196d1de218275c450d1d6f1588eb3c557898b53c4869e29966bbc14a59ba61e2cc8316289aada21328d226d30a323da2ab11305759cbd3216497cd58224ca54d5d2b5808aaac280a8c8aab4e911e2cd0f4f1d22952a25e74a955a404e959a642ce0226ab374ad444cb0aab2f8a849ba56644d2f3a54ad1789253f42032551c84a2a9a24ca5948a52c74192849a2443926b31663c50152a3c40566a39aba428c80accb29a896d252527f015289a8ca69acd0e292e5404b349cbdf727))
(k 9 15 0x93bc493bec266228e83ea1e261f6fd2929fbc4e552b4c3350e334669471723c8da1e43cf2877888f5a88eac443c0c55cd13b85068f2515a60b450eeb060c4c9cbae2e226a525a8885539672eb3b88ab4443478b16723164a14378cb49bc55a2eb43a8d56ef0ef78917819d60e71b40c8ea060ec6b53c871de738dbc66e918a57d87b12588b34334ef888857493559dfb3107f19a67a7888a4a74d1c4ccdc74c5ce71d15a415354ca2274842d1c74d5e4aeb879053a4ef40c74a3b0f1078294646d032370743dd2a5068bc50133a0e5188dcdd0743dd2cd0772641de4ae987bad6a3a48aa8c6682ce6acd74c0cef162748b13a422e2222dd34f5c8e90d1589d3118e84a84a99da2fd23a2747992ba59b0f24a19b2534622475257491111568a8dde21a4164aa3125a0a0a1c90514633bc66ae98bbad5614717087889fa8e8106d10fa41b149578a8c4551d78ab62ea5056cd4950858dc16022b44bd5b311058dc34598933e94b258bbada69f))))))
(br 130
(br 91
(br 117
(br 151
(k 9 16 0x50d7e1cca8a06915982fe7e916b8bb14390a7c5da941bcbf40c744ea661be06a19669144813ed7a8c5c2eea22ee833f282888489bcbfa8c0c6b9762fcd34fc84fb252429f87d15eb51211773faa9ae6f448999bc4490ab524a4c89f3ec842643ead6be2d6461775537cfd3607344d048a90a39a65660731ad3f334944fad427e5535966995fc044c93e1fc4f11a8ba3a8897c5a91c81cdc9fc8c1771345e824ae026f4484e9bd662644f9caa92468ea757e1771310323226276473f40d36e914a45c991ae45cb337133233c84d9f49ba469946848a657e2745463a6735c4953648532bb0ee1772544c519c67e49606207255065628e2e9137b143d91a498bf4f92b4552127f133789d15e37a44244de9b13d9197e554de9f9992b2524a481b0a8280cfc809ae4fc845fc0e4a1e48d1664989f35872cdd2b39d7c5192b35d26d30b31cd3e27c91519be2eb9)
(k 9 15 0x2365cc044e9d2e507d2646f8da4a911335ca022458a74a34214998d8a0cfe4a74c7481a72112499371d2355e0e69d2657e0b9406822fe4b1b1395a8184853188d39c06ba1849d03098eba7192c8d3e273130995f95f1b04c912af9c842a749b1ca998dc7481a366e4756b10191ad6a709c9c61a48dd22731b10b2380ad44e6364dc9d89d0434e7213ed32fd0a1ee26818409331d27e47259fb5c8e8c623b259f9010d39ca230d1a61ac7d5fc953e18cb327c4f966bf8d84453eb91439f86b1f5434fc044767e4fc96460c53dc94494fed32bc1f4731ae4669a7c4c8a73984fc950a1fd52bf95bdc475213966e166a75044063a0898aa5b49a09bebe1dd6709b5a9a651d3b37c74b38ee8d57886a8e6f2724e6362d65b5f4f92d4a5211a7252522ee428d2669086f92a7c21a1be02852eed61bd0192c743e89b9b862bc4de152890de3eae5a609cacd7262c6c9cc76bf419fc1c489263a5252f829cf269957610c548964fe1ae5da2462a445193a3a4c54c851b152233378e90d75c95113341629d27f0d72458a869d33f468ab28c931d224c59a04b24297c2344eea2a0abe812c8f1429fc5461a27341928c52266e112b31e30d15192a72c51e2e99f90727a246933904b78ba6be6f8e81bc4890ad35991248cb50a3a7f6158daed3242a8889246826f3ec943c54e5986f0d711448358a739d7c1e4e7231263f89cd7d3b39b4c5655f9c9e26f38c340ff2bafa462074756c9cd7c59cfcdee90f14ccb0caebe1ce460e33d4689fd6492ade9fabf4137ae53f17))
(br 142
(k 9 16 0x2bc97b4c9c9d297b1c8a93718491345fa2bcc728d39748d331de23a5773f123999595067e27ed15d8629234fe4b51123398d38a976d17e8b31419fae44fe864fdfad10af2ee7ee978c7c286a5998b18bb2ae7f438a9432cca1a950d2b250d4ad113fa1a72b97893f31dd3171225c9394567640536101b1c54b5ac69b57891d6d3b22a2644e6c63a67e6141a6d8e27f5b69881404d11226892d80914749a217d2d80d8ca1c8577071335c98a41c598b69bb5da21ec892944f93252912d705fd1d376b8711669997837acca58b9cc4d8a33e9120aa6f11e1bd364d15e890de7d4c88bae33d1af490d78bd64e31510244a4a57d2334c6f4caec28d725396626d3e41d1747839c5cb95f84ee7f0716652c5cfe2945994a3916a8114a59a665e53c4ccfd2f23c34d1e264de27ed34f9044cafdae858085565f3f16652c5c8bae42cca58bb444d9670d78c6c8b85cd0d258f9434e468d4492da65e24b1f45c909a32f59a2a1ae4d8fa9289b38d445ca4b4124444b442942d4e29b6891f5cbc67f030fa099d64bf389ed8a13a7b2ad07478b19bcbf06f3da749c90392aad1207b699035fc9425c5c8da6492aad6648c895780de2dd6cbec5156a088948c942cde24f42cd450b01528ada92c510738c642f87d2d4e241d4f0d0c219d0d4fcde4fd562bf3f81c944be468392541e7e59c053629c9f14e92a6c25837a749ca7cd62726f4d89155a244dc1c9c881a0a0278a949091b788a36987f55acd72f7)
(br 107
(k 8 13 0xa0cfc4fc542ae7e4ac55cfe2b132c658d370722e8f8a5247572568bd8e5e4bc8ca4a8bd8d2111fb1ba67ebb27e27e2e2ee0e2e4266261673b8fb45fad30b9538a7316822e52b4fe4a16c2cd3ed312f27d6737688bf26f490664788f3797f172728a9773f17e2fe7e7b0bb16667378995f8632946f57cbc978998b8bb0d62d8e3159fa343786b1bd5e0f66116685455a64dd4f0deb329f1539a7e031b0bb8f8a0c7cf620d3e47c7b25634c38a426f9da7d6647c4f937378a831c6c9b08326e321226d94a345aa4a4944d91b29689ec5c9a21ec9b2edd292d067f03)
(br 137
(k 8 12 0x3dae4a504e5d33f519074fc95a355e4545789b9fa358e2e4992943dbc5a627695cfe06830d323d1f9291f5c9a22bc9fa8c5453997c0d8a48c8f87baaae42fc9c9be668bb14579a61de36d178a448aa6e1acbf9fa0e0f697cfd464fc8d2363590d11b3f4dcbd5e25a2be661ee7f07698a545437cbd8f0122e8f88d2649b0a74c936a59788d06f4491a9b1174bc3fcfe027d0893f8ee1372f37a448a57cd12471f10746c5c44a462071548cde69cbd0ebb)
(br 92
(k 9 14 0x4e5ef2b46c8d8f73a6567d097a149127de247ce9a091f23e74d048fbc4de3a48f985111ee913eccc4be361caa346e0e27c8da5ee512f59cadeea725646e0e1fa911123c91a78a7e3e0de91a7c5293e57cadeed111f55a36958ab4ad1a4ae5e0e72b0b339c6d3f17091a2aaf31d361233f558733f51595899b1cd306f5798e9b83869cac69aae2e25e468de9b08d8baac35956529672b7b8449bc449668724c1bd8e29656598892ce2e3327e9589fa45e24fe027b0fa4565645e028d2928b9150dea5959672f17e378d1445fa13659a448d78a7e374f0933e91f2cc27f3937c1d222bc1bd22f74489f8fe4e4e563c1c78891688e5a0c7cf613a0de9d33cac90a562fc6f8b8bf0b26f9fc04408b32950e10e3dd053a2cd1541d26e507b16cf2206b3699150f73f5f8a311f4e9ecb38f79fa6cde919790740c45e468a8f783a44819237bcac41d158b8e99fc051a40cada2a83cdc31cf635c8c3587ec55079b8344a2731ee6b91a34469153e8f63dd12bf1466387d3a60e0fac72bcb1a7e7f8f93f81a0c688e92bb252367bce602245e23a51f18e99c1d1b0fa4958a8fbdeb23a51f2c699c1c78c6c52912f7a09bd3f3b)
(k 8 12 0x4ae4a80bdc31e92728b5494809bc839fc1c379064fe4a688bb396831f16a3c90e1ac9b9b82ce367bc0444606e920248b44b63448969872ad4496067b96c7292246cf7809bc448fa68b4cf72f13a1f66e29c9ba24f2345a628cd340d063c47bb445d92f8d9397bc04839074de363463f590c23c92234d033dcbb44d04de9f13f9781f48920d3e3a51b3f09f68c563e257014941ac9b4fc8dee2447d20c489ca5dcbc224f2379069f09b20de220d768d8387d0f12ee0f0d08383ba44fc41977077489f7ba242ee0e23695a4444aee5e14a2ed131f246f7177074fb468aaf))))))
(br 79
(br 117
(k 9 15 0x1012021de434792c3c5a8a4c8d4e5fbdc7d8f1869a60a5a4b4d67170d38b84dd25f61c5219294327ed380b5c879ee1e4d38b8f72be1e4bb9a9a61e637178691b236f714f0f1f72f808d335d172862fcd399bdc1a67d9e867a3879a1c3e4a4f50107da3aaf2511692887173217dd545c9413e895a6b012473d5392f26b470db431a67d92c3c7d93626a8b3ed25389a61e492b4e5ed71563c8ab8085fcce1a1a72f09b559a634ca91c57f4717f3b92bdcf71122e45df60deb148490bee5e3dd1705994e797b8fb6b93f4d4a72ce2f1b8684d54195c3c1bcbf7b89cd1c91cfdaf1b16648dae1773526cd74682a90fb6cd57e3dc8da42d737cbe02166770f237a9c598fe54c5c1fc9a9c4f229c97a6cdef71216694325f033887d54afc4a8833f8a38bf20eae97a7f353892f1ee97a7f234db5c7ba2e25ef707134923175980df473bc3c918a922285a3bdc3790b173e8254711f6475712a3e8e31b0fa38cbdaed392a6440488bee8e11a54afc698d34a9732f7b895272889733d16613951d3f59cd4e25484890ab369c94445a61cce224a9c9c4913c446c452b0d8ba8c44442cd4e24451a1723ec4552494494728e2b59cc8c2fe8e97c6dae48c91a3488a469b03ead5362234346d1c5492d152a9c952b48eae444a495392d465e1f43ca64b5a19dc9792d22252cbe822acbf92a1c10e38953479293d4948ed0e46a7878819e25c9e4a8cfc444f152a7e0fb1113d348fa713c6a27f26a95871173119ea3445838ae556a98bba4379268893307192d1c7d8df2f25a8d8934465f5f4d9334849314eb524a99a0d52173411c4909214ce228d14ab522a4cd2d8892f90bee8707)
(br 107
(k 9 15 0x54d070724a7e9214560efb1324fd156884ad3baecfdd222afd7d891a6c2d4839ca2b3b3ee0eaf27e7e89fba62e4853948d5b1fb3b8388ac448abf48ac1df6c709fcbdf64949fa2ad112f9fa2afb7eb4c7d8ba37901918fb0e2bf0fa3db4c69acc1a637a6cfba88808e23eb4e73231f6698d352a3e4a2b6469f61a21f64a86d6da72f1f650d394f4f64953d42901495431ee772388837b1519494fb256b30fb8c8a3cacfb4ee4a10b1968cfdfa48c9c9bc50e42fb83bdc3d9662444e8e33f4791f14152a772509fbed2251ce3197e9371ec8324ad30f234cf6b322f158883cc448bacc4967695cfdd3030de3981bd168941c379a6a52583cacca520e529666f1125994ad31122154afb318b51078c9071c5fa6f1669fafc7e9037d93921602d33d899344fb1a65f9ec7d8fb318bf9a96d6997434caf59a2a6f1a634d668ac44504de7d9a6a59788d34ca50de3a48f9aa223313f3f935398e9234c520e9f9c5166992e2e444524858acdc598c73dafc20642da5663f60e3f62a6f0c6404f6528855994910b018ab4e7614f889ec9a8d39c99a990e6e9136444fe1c49b0f246c44e63451713a388833f53da63ec564e29ac94d17ba16471b)
(br 142
(k 9 16 0x3f61e31e3e7b826e1f5b83d4c3dcb3928852ed158d9d22ee0f170e93f47b9fa2bd3707a99253a45da2a59c6d078b9bc7b8ab26cbb04dc0636929417e9d26d24a74901495a624af7629fa24af74d9ec136f79289b1013eb4e3621e9b465d2071929a28f3a468c7dfa4b9f87bc94e924a7489b8d9bd662b70f3dc3cc6c4dab62bcf79d8fd8d9bcbb83d1c22ac78d8e916697c6e1e0d39dc948dacdee28c3162a448c559c6ce98b8638c74dd6c2bcc7b19397bcec8a922578b54dc6e0e930c73de021360fa59a6da662bdc68a022a32515ba8c04c57bcbc638b3315ef1b4c819cf79994f1907bce5622245797e539ee71a8c944492529e1ed17e878822ce2a74dc3c78936c7748315162d536f72862d536629fa68c6c4696abb83c8c8081bdef251eed347919314d35187ba0e8dc050a504b90de20e9b9bd2234cc2c57e85dc1d1b1770f4048db444de1e8bbc5d2a5)
(br 102
(k 8 11 0xfa7f0fa9b2e49189b2363683b442694e0fb45838bf88859c6d1111937c1e1a0bf549231bd367d0de5fa264a5c81e48da190f1be1a47a9c429114ad1b3cacda2f70ab7ba1e454b351846ccc274f647c3c55bde22136851bc4288f54afc4790a8d8d88b46c528de88a6c1bd3646d6448d114690615f1937cee0f010bf1670fa085fa46322473731cf741c234b259a9c8394733246839661e563255c8992248aa462448524695a367959c3c29e4659bdc46c8d20c6fa486f2aa8d8cc1da2fd)
(k 9 13 0x1a62ce364784a966d31254e4dec55190346dd31724a28cfd1e451b4d2a3ec7d1467e9bd8ac718a34501538629a3111a21123ec44f62554626a81c451f2569bdc0e953c6cfe12268a033f5183f8f29527278b158e166b55dc1c48df60f191a651b246455237dc4426488bed2a4dc89166525124d089918878aa55a2fd083a391b28f3f52ba63e1f6b31a225478b4533237b85dbed471361638f87199c55f7532327ec8e0e24b3f0fd4451b8acdc919111a2fd8aa1c2731b3ee7e46451b162a46e46c71252868da6646f7095378e21a271418a91a2fd3144a2d6861fa80a231512a3e98af12ed1b079dabc31e3e3dd1f2b655c5c5fc6c38952978b345622fb5184dbc454bee0e2363dd66a7236919ee8fa0f3322a2aa6791839c8dee83b4441d2241cf76892388bedfa41c8385fa0f477dc6c4fd077dc7d237491f15229de30f0f2c726e3ee3e46cfb639390f311294b38ba8c1e43cc5d6645d0f528a921e4fd8ef191ba422a91a1e3e46c3c6466729e1e47ca545478c8d8efd1fa418fb3f62a24c7e9f6835487488d62a2c91c6c379237e94a9b78c1e9e31c33858c94fb6389cc8deefd0b38b9178195e48d8ee918e529175983ee233723e7db1c78a7240623178aa8c445063f5014462a4647bb1492bf474a0e72237414cd171fad178c1e76b9)))))
(br 85
(k 9 17 0x46462c5d4a75bdc17262a3aa507f8bbadee43c2cd9a52c5c87b5c489ae1c59a2768eb34474e2d73684d9231d4488151c9b2324647d9c68ecd599172027b2026ba7741232629224ac8cc5e031d52bdd1f250eb7ba2e47c9dbdc6bc5d1e02e69e44a1ca7879ae35e2f1519a5c9af231337ba1e43e2eeb468335ee6bacc87bad6219a759ae3aca89a6d791c3c8f91f9d89ec3d1f91bdc8099a7590f3ad7e24a2fe02cd17eeb7b8eb3ddaf473dc4419c871463393f0cf23928671538aa46877d91509133c8da2af8f8b92828eb145c99a2a4cd29458c8d5f2522a91b4451e3a89a9e1e1117da3eb912b8fcec3d9661c4918c972cd08f91e6f29e32089a3a3d1f1519face4a0ce811858b1d7b845cfc11ea5698d110a3d91e8b1a2d39fc4c08c9c4b96690b3f95bdc7b89fa2ad32eda31f1295c8c5a087116652d064a2cc8968c3daefd23a296662960623a8d1fdd62474314a91c4c28efd5284ed1d371d27e13654ce32548ea251d2310a9cc7686eb878bb1768ea944754a4a5250819299c4d8de77037b149b2a64b4775c3d5e2bc1528b91ae4495339192d48c50d0b2523a3f91aa787bad7e14a8fabc9f8fd8faec4485ace492a3a8522d6608f45bf54a2362e11da1a14bb91c3c9f93f91a2e0a72d6474387badaee9)
(br 73
(br 151
(k 9 14 0x40d0f1728e9113f59af705928c2464a99059539edee2e487b151912287c950163a941171387866c6c8ea270f5f84663687c058f5b04dc751e3ec7da6d664747bcec7ba6c16e1f13538e50a38ba2691146b910151b357e33487a6c1c5016689b1f4c5899b478a021e25b89a958e2370f19c789228090136b1d5f3f1ca46e0244e1e2272b57857a1c80c5c2c9ca46e02a75f87ed54c546489c058f1509b7b844e1e8b538b95189120289a76a514f44d16b911a9b6385898e18a9137d8c468de8b04ca443799ec69b3ed5e3ec7dd144dc75a7071f65f87ecfd073ed5e05b9fa2b1316337c1d8e234fd18f6b20e8a88d0de4450afdada2c18b11505fb2b06713a731d25bada6e1e0b67b24a992cc879161a2fd2d85b7dcfc9d9367d917077b8b94950712b52a0ef720e2167efb69b5c598a3264519014ca444e4f17484a972d324a7db160e675787d8e9264de9b0d34c93974abdaeeb)
(k 9 16 0x40c59c6c8a837bf4629cb1b9fb1c9f8d33adf650c6723a1fc6759868bf62b4f11e7ecfe06d72363d90129eafc963a25680a3a6bc967e27ea723651abdd6f711e1d6835788f1e2af4688f2bcc78e878abc57ac50e14eeb28c2647d3f91ec7af8f11fb151e2c73dc4358aeb18e2bd6686c6c3f4c50af80c6672464c52445195ed14062a2bcc778cfcdf070a787881b5c4958f0f1ae7b9253f4e987c754a0ded70bf8dbdc09b3d9631b6684dba51b8ec3d66069b5def2504d94a5b4798a7b913878495412dc4dae7dbf48988f3148ec058f1b9f88e91a58ba459a1a2a64a46d014962240c216528d2a5d2a710d28d5ef722274b5dd623a69a3c5c93f5188ea270f458878719fa3487aa5d6a71a6d713634dd61fa6f26e82236315d73926e3a2a437bc51a26c8b0fd879a71b3ad62af83d1c9fa0e11651a9c83b1cbf5c9152cd9a2cd076b91135ca7758c71013953941d46b921e808d14c946cd20ed7146eb1726b9d631d32244eb5191682202cd444e91726bc1c2150744487ba54eeb4689ca0e529d6a31d6e91d6146eb9288d34e363ae0e1aeeb749bc6b90f4fc819ef1920e75a354e3a448c6d7e8522a4e5018394ac78e8d717223d9a6bacc395462e58e699af0713920e9ccfc869d30f538e96bbad6317))
(br 67
(br 151
(k 9 14 0x6f34c1eca4bf57e578d359a448d97e5798f01146549fa41da6e511b3ed22729231f61f69569c1d7634c8d8b37da4491a0ee55cd14ad8bf31caf8a8a30d6af2ee0e20eaf31c7b95f0114e41cde69b943158e83aed4b3b23208954966bf4885f9ec9b8788d8f79da9c7dabcc71f6454b38dafe02345251a2a70a5328de46c0576cd1075798e1ed7e0fe5f9ec5fa2c2a54e63a6e1e28d1b22a8b11545afc45abc4d62a26d4ac780852b1c43cf63a516a707d458f6bf728638f6ada945386f63c543a54e63c8c0f246c3cd3a4a2f075dc4c22d4e5f84589b264ce6f132bf598adacc5997e7b115538fd59a2c2d8a545a6e1e22c21516a708545acdee2958e2943447d52a6c266b6173257eacda607ea64de245a6b30fb8d91387a9c3c901378fb69a9576d7048a8d8a0919298a790fba4a7a2464ad3598851d226c4cb154abb09b37842c95a6b36b8fb2a6a4b4ca9125a9a92910a4a458aa30bb4a8d359a64a49ca132bb87ba55e16755602a91015492a85027aa49c5163eb9552e9125598a962903525d2488a4a4285335ae2a444a473580a657eeb)
(br 139
(k 8 13 0x53966e90bf5483890f3ca2cbb5389559c445d8bb5397e3ad669916675a8c2ed15176b33ae6a0cd51c545dc1c669aeb321eebb58bb177070eb53ba4539662af395153d1af435da66461b45da25071a65dacc5994e434e931546eba99a45f96643d1b0feeb21e8d9d653538bb2fc5d91b2868daecfea713b69acd322ccbb314a9478b90bb89c1c4899ab32947498aeb51d042a49908f44c44e95f9763ac43cd7428e543cd774a2c8da0e43d071af1b4c91ebb5385d99b0718aeb51a345391b5f9762ee0e146cd35cd3599071aee921a74c3dd6b1)
(k 9 15 0x1150eb3a4e58184cace36bf0bf166a799c7b22a8f81826566bf206294a78a87f34d674f8db5c8d854c8d5798e6bc44639aefd8ac7c2028f206a32028d90392a3e7b528af75bdc758a9c04e55386b9ca791ae869ca6f0feeb598a49cb5f23e835d8831ca6f163598fb1fa831becf410f11bd22465ca455392a48fbf507531fa334bb0df398cac4222b1beceb419768d57c1c3ada63ad7e1f6bf2bdfa43c43d76d717eeb7485798e5dc4ccd176d70a78795e43d7eeb4c845a9c69acc515f6af838eb1b46bacc6b89aa86eb878d77b857bdd0f29ed78da645f90f5386b3ed5efd143758eb5f98e46ceb2edaee908b136d35988b538a75d89922c4caec5dbed5f07348b921e6ba9c639ee879ae991524d875c3c87aed4e29cbf202af31c368bb449d7534cc44226bf1f6af8c9a2fd1d621eeb5f98e6bba422c45c3d4e1328b106fb57853a1457a6577074687f0b380bdc53a9ed718e5dc7c6b97635d6624a86b34d7638b322c4da6a2ce9ecd0854e6a2a1a6ad71763a5171312588879235d2eb53c3c1d65ca2d4e19a8992575c3d52bf3d9071774523e2be0e2fcaf2ccc79d9070e9459670f26a699fac7a7ae4639ee87b3417f0f3d8af83c4c2fd0f31cbb74b5c7da228683990f42952bf74bad6323)))
(br 61
(k 9 16 0x8ec949296ab30b55290f27f214c8eb34c20268c3d3f1f99c5a93c75907203390d3a993b253a61e41c3bc95ee6f061929015a9fd3607f26dd30f27ea7c6c41d1b5abdc0de994961e7bb4d66d714f29427280ba67e878e93369e9d5c8d75d83ed72710fb5cc84a7a3e9d4db1c759ae444fd598cd35c3ddd63adaeb11aeb34c8c7092badee8b54afc19a8ec06367e9d223674cfdae31cbb101476365d9fe0e1fb2b1394943fced9a4fdd70124a7ec7488a7ed77b844d7266aa4898732a5d29b0f22d536468e949552eb24a475a274bf45756213a8dd3d9a6b8fd3a6263a5d6495071a2fd0b1429769c93f4f53978ba63b5f29e2a27f26e4a8385c9ae75a3475d45d22cce97e9be1ea708e9229b698cd2cd762069b136528fb4047f66acdee146b913251b348893251bac1228b28e26122a91015498aa3759dd7e43c7b9bc8d9ef231ee789a22a2f780880bde76a527e4ed4f8d93f8388b1fa7326e1eb912b22a9fc06362ee0e2472b4743793f52a4688c05ee3f486a6e1ecd27e404e55f8e546d0314a5450172a2c56e8e9a8b91f6464054a5b0fabb87c4d4e2469b23262a0224a7d1769531676a529e4e94a47d075193b538d329d36b90fa8c8a92fca726e1a5c8a926e02cd63834d4a8f1d669962bf1621bd4abb176466368791910152932b57b85f2fc5d9bdfa46448c94d113dadbdda6b30f73ac734689199d0f0d14054a91bdc91880a94eeeb5a8346468899c5aa3da619c598e70f34cf72c6276a6eb37a6c638fb9f8a7c8c7ea56639bcfb8d8fd4446f05b9fbed237b82da9490a829ed6c4094a9acfc9194b1d1fb1387a9daf2f)
(k 9 18 0x10758862c1d1e0d262a3d4a264e95f820262a94eb6ba657622cbf0215d6d3839191fdd2202d34cb5d661aeb30e958bac599ae838bb4f5011d70d236d74c85ca3a6bc6c8ea82eb749fc8390374c643ec87a66505359faa2eb7491b5da354e314cd272b911d404bb66acc18b399d8c7488c53eca75c91966c1c629ee3ecbb1f6d323a5db158ea504fd5f9ca3a729fc475d28d53bad462ecbf09d255aeb322e43c97b5d6635d76a715e699015446bb4cb11ee69c74ce31c7babca3a9ed70d74d9a7651ae3dcd74d9a71d14e4347bc055e4ddae8d09b538fb4355e4dd4756d4f6bac6361d6bf0a8a44ee1d67d9675134cce404917babc62b1c406367d8674d9135da9c4063626dee0ee496a69b75b5e5e990912ee5e8d866a6cbb4dcce19c33abd7e1ca48abdee19a5c99ca7accfb538fb3158efd1d60718d8ce9b3ae1e13a53bad7e638eb1370f166465355394f4dc6daee9066a7572529660ff1b538b0a8a9cc64d32369d9f6fd57878bf41fd4e3ddae2a6cd2a6fd578a9abcd73c5a6711ee578d7202af3c5a6994dc1e466f)))))))
(br 139
(br 120
(br 142
(k 8 13 0xa54345fc043ad3ed122a4054a7583fcc519232f716629cef75c3672a317e81849a157211f0f68823d4611e915fc545a8669723ea4d0ab30ef518a33dd3229d0aa58088524410acd28d4eeb86c6c378d3499663bdd6069a7e1aeba294308b46cd35195946d7f018a880a8c9cc4c80bdd4aad1667589fae4b309f8ab5f53bae6a1fc8cc3c9f14e55bdd4ae90da20643636519ee85598b3236bf8a84890b155c8688835ca8d1311e89859c6d4649dd30112f536022add2f752853a2674c35d6b7)
(k 9 15 0x28c2ccbf23c9f8cc444594e518915988d465760d65d8919f517194fc1c2ac5cade465989c93ea32dcad5281a6a53ad3e2551f1b0a58c84fa958b1117234dd6314d352ab4599d631ceb62ba5f60a3b150e37bac3addeb32ec529395185ca2d5a4e526c70eb568bb2e425e37a4546eb628b9314ad15a5dcbd4ab711628d2a628956688da76a32ec2b4f2c75285292aef15ab775a7e0f2d16613eb351883404bf1f62a602c70f2116fb4067e9f748a316695146b909f59b4455a721eeab9582e66259c0d3ee966880a8c4054ee9202479392ed0151880a9dd34110e43d01499772f088a36fb27301519033ddd29f52843e368893974a9c5c897beda2095344ce9fbedd29f75cd42de4616f5312ab159863843d16225bc8e261472f13e3a51153c8c5dc1c9a8e90ff11a996213946d2aef1d21fd2b354facd9a1220f28756accbb2629a953968b19ca8c98a724e52a41c87ba4a35a9074468a21f1b28ce99aa9c98868b4e7228ce95a851b4d070b21e55a28ce311a288d11b9cbbcd32720f2efa2c452a2545987153837acc994ac6c0e269ce51b4aa8c59834cfd1b538794aba66a9f07f3bd0e488d22ec98913a2ab51a3a53eb775c3423ca35598e46c51cbd7e0be47a5e8dc056e0fb013147793ead1018da223160e950c55d95a4c53e46e02a306b569768787d2b53b2372780cbd4a2fc87c445393f0713e2b2a6c6c53485a7b4e02a31562434123445cbd4e11687639115f88b27ea93bd3ead069aad1b0933a91a5350a6b80add7221c86a8c434fe435de87a9c514b98881e4e24ed2b59868a926297bbe0e9f0bb6295a2b49f86addd715))
(br 125
(br 79
(k 9 13 0xa912f8892f5683ec5546d318e15a51c45a73b1598198e4548aa348a91546b1c485061cc9fa2d7ea9568f7207351532d4048394ae50889455223692d051162c554618b2d103629314fca554c949fa362cca54fe073574ae4909078a901444acc553526a54a2a2d4a9234da738d91120e88a0c50e4a2b5ca50e2a732422b47123e4a2b315406364860e1e450e4a1e67a854d6228b81892c0c47a0e106a91ce232d0d71b11a4391b26aaca228f5fc54a1a228d87983c858e2b496a4214e2b114bc8ac6da6d71768a8428953c839a156b1b8691b4fd511cb21748a320ca39314368a17d2a2ecaa798889fcd4e526283c5451aa283c340be852ee8a0f33d8a90d1d297cc41e55a68954b99ac451a0ab74c9483a371520e2d6370d20e519565149ec541cd5a749733546c4552049cfe370d03cab4953389551a37150a2a15a2515153889da8d060bfa168a67145a3a8c216a617c3e885569ced72f92c45a6eb)
(k 9 15 0x75856bacce51aac2b44299b0f3285197c7599b0f3c92f69acc0a9a0c9556464ab5292f2c5271ef192ec5060288935295d2ab66a3c3a61e2ece940456873608479cdd34109ac04e72f9390f49c87ba451c6449aa4569461073f74cd415b0f90947150b14bd5a40c8b839312a449c9dd20f29f97d46e55c9273dc3892f86a22bb12f98a2a48498a83257488f24c5da1c499ce230f14a9f93f5185acbc8d4288521cab1a48aa351e50428e4b19234df0166895c342c4ad0debb868938e946c85cb3f11a2a449a36370f75a9c2c51e18315519072b44aba439a9c839418aa8d7222d013dc4ee82a352886a031b41c80ba59a1628f28c568cd479b42351e890ad23c9da8e82a543b1c4988721a8aa4d3224c1b4b38da1d5a224b31bcab479155191526aa29128ac4415d1208b9fcd6021b5ca15c8d8aab45487324c9fa2e6a22dcae928e809ca1bc938aa8d72237111ee63cac28e2a3de229106d3995621453e233549c3c23622495d224a93acc5491b154791551c059abf242668cd1073061ab14788f5f847ab4a55d897a327323649e5ebb53897c6c399170f07322e1ebf1325686d22423553154791b23d4ac704c95b4314b1b8788d25a9aa251e4444494b1b26a75869cd51252c3e5ebb43860c9c2b5521e511234b142919608793988545c3ca98679f85896c7347c0c444ceeb0d35886d40c939cc8b34d5abf49838a2cbb045d0e2aad14114f8a9128d2c61e75c4556d7))
(br 128
(br 85
(k 8 15 0x74a8677b950d1a6a1c543352750cfe77c94668699bca528d34749825191f351ee51c643a54398832b946b99ab59e90f86891ade2a1ae77b4c669ae35d1f0f9287bae4d710f92b34272e545572668d36b9444959b19a686b982528cd8ac3c43e4a72c662353119518e928ca94659a34dae9f05f74a1a1d221e2331535ca16e6b99b4d1ae22cd35c99b118a8d71d2b99aa34338ef1fe8633435ccea90cd339fdd20f792a445d8e9494e50d31554b5c245ee458f75491324af73a4fea522a1fca992b351e3943bd7266c542a527479dea55189fae45db5c7b90311f3349e7aa527e2e5ee4fd318193d3de4f2503fa1ca3172bf2183f9a65da1c48afca337c556f4107ba945f947155b8b733477a8e8623c3bd4aa311ecd2fc2328f6688f2dd7f030672dd664651e5c81a4e3196688195b58e328f52bde4a16f333ddd31d)
(k 9 18 0x3a45cb1cd709ab050ebb16e5d9464fa4e4d62644c60a0e9f9de4fa8e3a13e8b10e548b752aedaf19060b5e6a35dca0e71b116a71ae1ae6b8aadc538e55b8de4faee4623645a9c255ae66aee1e8d10d20f1d5385dc756e14e7f25eef2dc9f1d24788f3bcbb1d2a70a947a7c4fa8c819ee93ade4a2dc7796ea38ad0414e93978a33a53f3504be365dadcd62ccb77b85dc942dd03192373751c754a10f4785d9418da3ddeb311d428e941ca8a7ea31de46c6c5051ebb37a9c9b9669f668879278dacc4791b4bd32bb1d23991d11f1b3592314e52933415dadc3a4549ac5651d9ba46738d8990ba749c5169f6bad44bcb723c2dc8fa09fc23cb7a08e92dc8f398a91528ca3c6b8918eadcb70311e1ce46f71417293f3962a232cd59a8e764cc5bc9c2b4e95c99b0f0cd4782353ecd749232cd6ef7958638decd0a35c8b527daf350b54faa481a1e4d67e8a9354562248d3f74a3435c81c764a44e2319459151ae5aa7c728d78aa345992735dca2e4cd166d792866acc44b5c6b8a966a3e2b410fe398b37796e3bcb71aeb51274786f5bc56831d8dafc72859d064a1462cd7e304b37bc963a17651a1cb7898bf2cc46d26ad23a9d91d8da8c35a822ce3a505ca11aa928e2ab75c8839829d1669917e599768724c3f87f4384c9fc878d8394fe995d94d1332511d4e9331b5fadc9d88b888bf5b8bf2542896ab38da7daed3))
(br 123
(k 8 13 0x3ac5f956b910f928b75c98b1d14e5f891559465b847aad831924a5f8529d666c9462c755607f75aae5a1412c64aab918cd14e5b82054a6f0e54754a8f55c4e3222cab23255b34295571d18a8e862aae4aeb87ba413e24c42a7d673d7583956e3ad3f231d70f4684fa44b90733353f2319ab35f9130a5519254993f3b22627cb913ead9e8b70b7b1cbc10a793e9669f92bada61ca89304598c189a4427e462c49f59ae4a0a942fc9f8c91947892c3c9f74b343bc74c3c3b96674a7e7a13574a7e4a48d418fbad57110b7236b35f9a623d562dc5b956c10b38d88f55c3c5b983198e8ab34cc1898bf068a7d6a27d7e444e955acd9a15a27e72ab15a4cca8962495a20bf4588ab53e1de58ce51d1694b6729f5192b2b51d1391cce288a7d6ed308726a8da7d66237352d474a354e3a494a72c155c3dd70d)
(k 9 14 0x1271b11b5f9a6b328cbb0b147946ab0bb46e1e69c7451976305a713059c3c47662bf8d82ce370f5db340871dea64fa8cb7558ab15a4fade462b44996259c6c5d956c1878872ac8883cd65112c55a9f2ae2b51d0ee3150f39a9a8da6eb066ad63628c8ea4c8769852d0444d071934d7622c4b4e59d8e535ccd638cd09f41b5d171909f6688b6bad5d227c74a9ca90a78aa1aef0898aa1a74adc454a3aa6a0b150d43886a2a87599114340ad23cbec62b47d1aea71549851c34434b9519bc8a9214367e5152113d72ce456c56a67f14613c456625f49cbd6ed375c1c2b53e22b415b8b75a84968298ab415753ac52f9a95335c3ca7e7a35c9f92c461e29d252acbf0bf5bae44ca0e262bf2e56ed31312aceb9283ace2a760c3c758b75c862ade6e3ac6091eab8785cadc5b91b4fb5da615a2b48fadd7341135568b951969505598d85cd056f315fc549b8d73acab8784fb5da60a92b49f6bcc57f1123a28c52a62b741c53843a9daec19e8a703051a875d9568f89898adcab88f44c457f197287599c929ca66a7c929cab724a3adca33492bad3e2e4a53ac75b956f4109f6b8e50a9a099a75a7c529d6b714159854d053e5bb5e4ab524a4959a4c5ca2373539436967256bafc6b9d617266aaceb9e8b935c314a91fc675c99aab1272a54e4fbae4b0f19a4944fd3f356b8831ae35ca541a3c7296a334d73793539472a6aa541a7c4d4e56bafe760e55ba9423e1e2cd3ecd55c65d303)))))
(br 85
(br 125
(k 7 12 0x11548ceb22b3757c7c45859cd515339155f95e1764d6074798858cf24ea9c52abd9a1354954f4309b92925113355f8b91772d1364f66b254fd1dd70f08accd375792d11f4f5d8bf4b5d63342bc8b478f7411d6b11354484295c7b5292d75d4e1ed709f405455794d294b30cf235c91f2952326691a1e7b6692d4d47b2943dc8dae2fc9f17f4757c92c8c92c3c12b5f9ac7dd6f7)
(br 104
(k 7 10 0xd749d4aac88f35d2a07f52a2a8f66c3c2c55e6b91328cd71828a8b11594aa7e46af8f86ba545987598ac448d2acd87bf42949ea4aeb4548ed1e1f031238a8eb8788f11a8ea8e4e34c44da69b1a651ae4225822de4649d1d8aabdfa23c3d9365c94aa70f2b72625550143e4a8aa1e06ef)
(k 9 17 0x1d6579ae3353f0f15e8a9232471f7588787bbc1d7331d6a0c4e8e4b5411414b51e633bc44a7e760d74299a9f2baef91bdc7889b8095e47d6e10172a4451b34af048b96028fbad7e43c5f95e23433d4e1e4fc05ae0c5a9a068712a7709b5b84f43889254ef1f1124a8d64d8eeaf19a758869ed22bf13762935314959e8eb868cd3ad1d80a7dee48d2d25b27115778bf3be4e35d41091a6dae7b19a9f87c044dd275f92724e87778a0a6eef5bc0c87947968892469b2769a89d9ecb74dda4449e63a3044d922b35889b4d4599d72108926c913d9465bbbc0f69b3f97f03a0844ccd471133b276eb18a3addf234fbde4a610a3bc41fa81afd7240d0f310af2fdfa78c7455e863c45fc068eeb879333f4466a650412a74d34eb2bd4e030f6b91d3aca9a073702153e8eb5d122bc80a3d4a3a50d75ccc26a96c75414492d505d71311324aeb7491362c8dee8b0cd818eb6b880aec09d216aabf80bac3ad7f03938872ec6093b4d93145572474f107b5d8873fd054b031413c626183413c64e43646eb7788ca7a8e9d2a52e4cd13d4c41e53f2507192ba686eb1727299a2e4cd8e8a1cf442a6a3a5cb3175d1c74842d1d2748c274852368e2ee87317585d90b536b89b1fc953a54a2fce926a8aa2c466a646a15722759b0124648dd62869ec555a0f3152942c9152ce9e91a15724763214b1d74bc410ab958879668b94052719a8f0b95f842ae56266cc68e40452cc646fd8789b87b9387b3ac215cae935c7593f0d99d7c788a53acd74050d1af1999901434a29cb19938e51ae5299b359bd4c4f9013a477c96833b0671ee7a7e8850ef3da963a92c8deea7)))
(br 91
(k 9 15 0x40cef01e676ef81cf43f55e40ddf1324e3455e1f4e52949f81ba43de8a628e93ddca314749eee59988511d7bd147bb954e27ca33dc89903779ef451eec56884763675bbc74843bbe363465a15e979de873a5ca17275bbc4c9372f2a60faeb77a1e2b011de8f8af1a2b917635a6e5e31c3450ebb89bf414f193468a3458a314aea6dcaf791a342073d9793e8f9d22958a3ac65099c35072cceba294a21c2ee3e779d6b09e62aad057994eba294ae94c8f72062471d7ba6c454a5568ef5ca1b1b22a52aec46d2377bad4ef120639602295ee8f889122418a53acd74fab418d5e44caf28c9f8090d47c52a3c75a7dee7d9981af137ecc440ceb3ca267bab4aa9278a9cb014c9532a72f10e51c049da5f0308ec3481a3d1f9d9d6f79288728d1304fb5c8aabcb997bf45c93b52bdda2d31332e527091214fb137b814d3da44b9448489ee46f72ae49512555378a8911f49959c0e760997eb4c19c7334d122e4d78a8a0c9cd759c0e5635c474e57b842d3dde7d0b3488b36ba641fb5520745257155ca9e362669f24a42a644348ea83250e6e5819332aaa708eceeaaa0a6603271322649f28c3e9ce072f22a46ce525691c55455381f5cb03a0848cf3454b410a7daac0e4aef2664368a266e9405ca474779cb412469f92bddd6bf)
(br 79
(br 95
(k 9 14 0x3c487a36ef40c3d8314e67bada361a6629ee76f71ee2a499a367e9de26af11cca9879ee9a26b0f46c45bf48793346d0f63bec3ec8ea2e5f0398863becf73bc4abf4a28f792aa646237011468dbbc43d16fd21efb8aae45990d0753da330f80895c3c456025c87b2cd2b1b7e845c54b38193b24b232cdeecd11622dca34c3d8a0a9f314565f1b7e95325e4bd4739c6c91a2a12339ccd1ba3b1c8da5ed37d84183893cd659cec394d31e6768dcde061f71b4ec7d9354cd374586b1ee76892cc6287d72a4a214737dc8deed70e58d886a6b1b7d826a95b3945a3bee3e2a5351559a89289ac05254cd550f030a91aed39295528a2a973671252e66678d1e6afb9787b1f74348c72925549a6a18b3bec2627143a2c9295155602999acbc4950a9a82aa625ccd5f61733578d1e1e25434c8d9ea1b451d24b602e51235493b69c94406664cd2528a2abee8e4b4fb9dcd5ee28c418f721e7ba14fb2521a46e6a0cf03928918a0d5e5e678aa6428a851e4673d8852467939a9ddeeb)
(br 105
(k 8 12 0xfd3bcfb1153c468bf63e46dde1f6c70d143bbc3ed5a1f4fb6292d688ef23c79103b4d8e4af752cec4be067d8fd09aa1e5efb28e28efb9790358a6e1e1f4d121e91a3619e5e1ec9919d629b77cc4345fa12f9bbf61e4bca31361f4d1a3ac5de3f456bc50163892acc3bc81c948cd6cf6c518a214a31e4faa52669d9034bd6652901314aec96469b7bc7424b4724b2f0473ee8f0187901494990fa51b45de13b77b44468f205f97a15a33d404216670d0778791f9d87d91826d5afb1f4576b6b397c95eeeb0d146e5e46e024ed1b203478185346c92a7a3ad634703cccc9ac6d4a4d6624d44855a484fb2575cbdf60eb2a90d465018ecd49ea324dd2d68a941ee7625f0dad8fb388a9214428e6fb26c8b9bb14998528f75b0ad9a87d90bae5e16981abaa50faeb9d87991c95eed7)
(br 70
(k 8 12 0x3dc4dcef81cc47ba664ce070704554545ae4464b9a2b3499cee0e3bc97a670775bc48383ca2e2a176793dc83ba63a254bb4559a33443a2cbb116202875d88dbf5012bb034dcbe620f2ad1d28b20274976993449aa564c40cf3d4c6064acd68ea775c3c4592f5d896ba58e4d5150e998a0e116872562ac75c87eae4979ef450f12ee8b070e233a8a1471f41e77155788da5e8b25e8d91541e064f22aaf2b2c73ddae35cbb121838a2a15ef0d15383c544be1e6b868955ef3575bec22ab90857bb351646cf721e515ee8b4d82167af73bdd61fa710fb338eb43a0e7bab43c9ee448cd4d866a6d2a995787dc6c39532429f6eb18a2ba9b72bddae41c7ecad1b1ee3dc86bf53246d4e9b0cd7e9d2315ee8b095578fd455723ddaefb6389531c254cd80c3c72c1d7723)
(k 9 17 0x7594eef3dd0720e29dde470f746d4e8aa0e41cf740c9dc6d673717274a1a14f458c9fa46ceb77c8c4d5e246c7b778b37e89a935a3c0c3d976ef0b18e68191695a372f5392b46cd122a8b5cbf66207340c7f52a9caf1e21ccaf77d6c3fa327e8e28b1fa779e31b1debb8e84f54a92c64599ef350989ecb368bf59a20f2513268a4a45525539153952538d0c51cf7929a251d4f350a7aaa62688a3bde4a12a54d6725125a3a46164713da9cd19ebbdd70f1155c88acec8f98f455788ac1c86a4af7758639ee75a0725455ae167454c47b8f65192a4bcf7569d2a521e63ae44bc4a9736705538d1ca787885294557bbae6a47c57c1c57878c1d8e81cec53973311039292542b5e32262c714a0d639c8d2a3462aaf18e3dd665554591881b1e628aae498a2ad77ebec31d338380f33b9bb5c53917078184558e75c7c75bbc818cd6388b579d707788a304d93e064cd2175852aa55f07091d15075791522aa326291a2b1f22b075cb1c09e7922e0641dd648c81a5b474dc8aa5b076395ed77d8fd1d23c97239537311164dc7495936cd14774a3a152262fb3f53a3c9ed075c8549fb2b1329b66b1c474fb569d222cfb83abc4944c6073520eafa3bae1e83))))
(br 73
(k 9 17 0x2070724e7ea0eaf0d15798e2068353bbc7795e31c1ee93c75d24a95aaf4cbc4819ae2a6af7bbec639ae7b82648fa0a1c3d9d6b13ddded3053a251526e6bace067d9270f659c6c2b51259c0dde7bafc23681a0ea710363a0c2958e53bc4839eed30cd7b9036bbed1e3f5073dc7b88cbdd4a75a0ef11d683b4d5e206a718e57a0c435324ac86bad4ef10a3494fa49c62937034c92b1ec9b20eeb68b4dde23c98a1c475e23ac66a3cef3cacc1629b9893522c792b67da36855c845982b13a4236b32250a528a5399e63a10398ab6671e4fb46d9a4d419d0a40d254d582831359ebc48d0fb9a93d4942f779e5d6a719a0f258c75164d636404568ef5292a9acf454c95d6af1314c9161d2cd24a629d31d0a781cc6d63f5018db1e1e43c968ef93877d6cfb8791b14f4299a488b1232a739c3c56962f7a69ec8d8fb699ee3ed0a3dd161f70f1fb1b53853916fd3dca0c6d5e891271f68db34d77b8f72831b57acd7f4715e53895a9e062a62e656d715b8c88b56d1b9893110ad795a9dfa22d1b7b9d60a763bf4ef10d93c1cf707ba2d5e2e58e2bcf753c3d1a43c6292b56a95071d283bac20eb945b1c338a54555aa77886687975bdc7b89588bae9695766b3187a9c0ca46d15017b8a527a9abae1eaf10a18257cacb626b3139857a2dee0ef3554c9a87154abdd6d77d89b1d63f91d1c52547bdcd70d17e828a8ac96a6eb8390712d529d6d77dabc389723de4ac712b529d6568eb4d8eb26c8f1ca873e889314ad4c91b15aeb1ee9b68bbda60b70f0e71b34c6ba2c22dfa7dabc49e0234d1b1ca8da9c1cd5d87a2dfa43df614e8b27434c8b56a2607310fb878cd8d91b3f4fb5788781acc46dfa46e0246dde31c871ca4594f55636a781c557f2f)
(br 67
(br 151
(k 9 15 0x50dfa7ba06a71fb1b1fa8198e14af722afd6ba2cbb09aa9438a656657bac3ac42ab50f7b866c042748540d5d98c3d4e1ee75d74cd4050f5788b116a76b843dd6f721ea707356a1eaf0cd5395ebb153879ee5db5cf2fb0953147dab54a26a95758ad21ec548d156388394a46e2aad538c729c539e576f115f395fa778c17b92d3960e2ec2bd5a5dc54eb788eb116c72367ba026ba9c2b5013951675abc31c57c35fa54e02bb91845b1c75abc335313f916262fd4d445c5536a71e2759534d602bb8787ba1ea708b53935314893ad76d70bb4493575abdf68d031532c70c52e54ad77e9077890756d3b0928a545d6d660d1adcd50d04fada77254db5dee26299236a32763e8e519d32b30d19ca6dde21ef72bc225525293129536d77d9310ef2a6d74d835d32f7127a9c1d67250b32bcea24ab32be1e20eb36bb45d6d31f622c265170398a2a1038d96c266366b1a643ce681bed123c42b4a945855626ad35d323954efd23643cc721e8ba9c048d9a64c61efb3d88d916fd15e4ca3645c0445c0cfb59892845932adaa92572c0caa92a2bcd315ea9928ad24a4ac3c54b5e6afb1ca28325085b3cf44cd560624aad24aa9266a6131a0aaaa9112999ac05d6bf)
(k 9 16 0x1031035d95f0715e63bbc579de6890341cef53a34434c563841c0cf70f2ef20e0ef41c1e82af3e85dba431cafa294a8aab532f1103839ae7b93340c455471f23e295ee8f63859a2a75c7cf72a65890d46c1d5efb1ae24a8f7b89b20693c948098a40e4a991034db45ded31f67788ad0606237010c7479a6fb101456821af153951b03448fb24eef3d91b3ec569321a6d758c0d6624a8687b099aad0603271f71f10d93bbdd6bf1765994e26292c3d8e0f269acc75a9dde40469bbcfb1de538e555552eb5f88797e8b0d787898bbda69b21e7e90f78aec3bde2698994ccef5fbac3dd075797efb1ee698bb8f83cb344f52569b5d270929e54eeb87878bac494d14db4dde3f45454e548a7265deeb3ed7e7ba98bf15e5493a6710643cef69b048fa0e26ceb8787d9d6a95f91b3addead29e8f8f120ed3578d32ed1b24aeb8788dbf57e2bc5b26cd33ac6997f1b77a647e893c3cfd3bd074191f18a7eabdf62c29eab487ba5e2176638eb4c5370f080b4532af0c74c8c126536ef69854ab4993ec8d9f6fd5f9143f872bde3e1ee793c4fd0a55998e3ad314db4e1e0f2b31063ca9c4c936d3778939dead29ca90eb8aa64fb19afd5f9ee8235c3dd0f459f6c708b22a998088da648b7e86bb1df6bf1f63f4fb63aec19a8b20e87aed2a49c87bf6aa1ee77ab4bba2875a030f23675bbe2aa7202728a0bbc99c36363dc66a8b0745886bf50141d7611577c050d7589997675c7cf741df6af468599763ed8f1f1257b9e27ec3c38869b4475a55321fa9560abc436367dafc3598e7b89b8787b272879ca9b69a3675bbd6323))
(k 9 17 0x1e269acc2a4991ef25344ee59bbc1fd4a34d6634c7ba030f1fd36d706697cef1fd32334b9172669ee7f0951e2e95cc3d164949292a3c5d266a648fbed36c70bb839ee236d741c66bdc7bbc4fe11b011258ebdc57ceb4a9d2f1256fd87839c9c588399e54a4dc3c4a9631b07952bdc21495515154690d78baddea70f7928fa459f60cd7ba2c3dd16b119a6bacd2a31ceb092bac62c4dee8b548a91ee669d68b1ee939aeb34c87e91b77ae48790154deecd24e4f5257b91b3dddeeb53afc3dc7eb5d660e28f639033dc39bf43f4f740cbe3f4e71d2067ec9c28f317eae47bb341c6864ad43345fad7538d731c77a0e35deea71ee5d89b639013bcf753c8c809ee5d8952e58e26c3349b7ec8c6bbdd4f0f468ef0a54a9de5cb1c435459183cae62a2565b1e43caed4aa7788405ee14a9a9cc9b13139b361ea70ce1ce1e54c8b7b9254d5d622c670e70f0e6a9916f753b5df62cc83a6c52892c753675bdc93859a44a526e0e2b6a50998ea6dee8f09293d362645f0d14344d9223453325adbdd66d7125478c52b525529ae5c8455df250f792a6536c769846d0fa3aae6391b34d57898b33c4a9c04ef93a4431d275687353d13548fb518fd13587a4e8dcc439a363f517231fa46e031553ae42e50d7e81ce8f1b43df646d2722cc72a4a9a8c4692aa780b345054f4355a4c899809f6d70f135d5a4055251bad7f2f)))))))))
(br 91
(br 130
(br 139
(br 117
(br 79
(k 8 12 0x1194f457cde51a94399e22427337a74358e68d24a7a87aa951243519035d8c214359fc9b4d52d254227a8c9eb5f21a434a139c8d4ebb15248ce519d0a0fa81a74f219c48cd6bb468b12baa10fa1f56208550d34f552aecde12d4f6be515199d8a5999ad2ecb06ba745153a8902d6729fb5ce229b3b4cd574fd4e7d8c899144b5222a510a7894ab30e65a84cd855d58cfad79294932c9d91d1f67229e7f19196538a559cf4475637896a52c95d22c4919459581e4e6a7224a89f676998a91aef19fa749f87353ad61ad3)
(k 9 15 0x14e48942e52cc6598a1ccbb53946314b331a042249d18a975981ecb52b0a13145f2cd2e63408e907965a8448ae5cb410cb2ecd7408e9284b97292b4e566b1062c950b2341032552939508911254e4de8162c76761ae9c91a272818eb166e3944469b2b0b9224a14251b4e6574109129a8d91546e6e9ca058b1daf9fc3952e4cc48acc25cde8162862a0533b791b1d33327b39af8369033b4e61623b3b10251437c65ca435195dccc3793b4b8748934095341afcad1a16c852a4549cabb58a3c3e96a4e8910d7244ee81628b51264c922c5212284de7d122728f16ba748a091c354ebb35ce52c289a3235e6f41468891f46ba94a493d9ca0ea110d3a54e1e24f4fea559b4c31926494e94855620671245661fc8f2ac559263f9643f93a4894d495766f40b163a16640c744dd47390a324e6e37a44598e55cb4e1611a6b17c599bc244e537a9c434d72e5a69323d633f142659492cc3192b18b1d244d74987f198cb2da0446e565daa450847a8447ba5965cb96be28c4e8b316546c509328d02549ca4f141545129c9fe6e3145098abb0265473962acc3a89d2458a6b8890cb9ea844cb1576810cb509d25cb94de1ca274e94f4e56b9f435d4a4ac9154a245292b245524ad19122498734ecf5cab90fe0e67f4eacda72f))
(br 122
(k 9 15 0x25c5365aa505b9d91d4b6162ba4b902599533b13e1842ccbe972a65b0b51cfc314fe5185889ee053f232cca53982c64652a0465a7c2c4915facd0a122b31221fd3ec510228d3e59b5de229440566bf54c6c1014769b3b4b8b127e461631b599414bc2ac835285caad2f1d0918e9e2b32568d8a33c4979da7d8a2744bd1d42a94536824ee3a9711e97962a965bdc157254bc6b9415a63b3b59885a5c6b91d9db142a32f8eb2e9a494a4a4b1d1af1b2c68ec2e7f0311a4e90b549422132b27e8487d17248b165b4d1524eb2d2e284215422153a6f0509731d24676959d2975989f23c2358a50cdc95865a4a8f8ea025b2121230b4ac7d96840cb596970b1cb53f979034246596385cbc40cf78ecec2866e47563a08a148cb52ba687d25a81a7e8f206b39291d1674940e366f52b1c284b5264fa448a1264da5284b69a10a5d25ca09b67ea12642be6f8d8c71426d9fa963a224a527e534a0cfe066d0cb2854ac7065cb69a47e469faa51a25c8fa7ea5588226932d494404914494d4954a284891f43e9ae462250132d2f3b0a1919cd3ebb)
(br 107
(k 8 14 0x41874c557e3a4b73b13a224a58e91aab09d11aa523a4eaccfe10b1d4bc8d22a9f22abf5184fcdc1bdca4f8991154fad48d68d3d2f16a4eafce613a5293f53d3746862cdd3e7f0b94eacc3451a13eb94e9cc11ad13f852b465e1a3374f848acd7ea378c6c0b32de9f42cec42d3e3614f4ec2c5aa7e7211a4fad62a2369d10b1d23418e369f9f8235625a8b14ecb491c245a907224b34e83fa054b3916a27695a1681292d152c55d2344b903face7609fa7c049da7e24559a493f53c344fc96369d05993f3b7489f4748da35a2a578b4c46a4a11d44ad61a4bc4894a8d628910898ead45367e5365a8d6883ea844fe3a97ad423e7e8d11a4fe3a72a9602bb13a2849d294998e91a5fd3f1a76f4f88f2fd3f2d8b9494225154697e4553f3726e92cfe361431074d8ea4b3f5d93b50c52c94529668acde1703)
(br 92
(k 9 15 0x9f0b174cb474a0f1d27a0a14f672978ea1474873288a728c31d029f10b5189ca0d5f4f9462a1fca313ec719629ea385b4e0e32c65a7c345971d25a8ec2d2e7d07d122b3518b31ee814b89ca8e5e122a325e1628c3a502978e94f10650cec9108941a8c408812e93f3ea5d3ec5202728e59683ea0c42a5ae5588d13942a48169939788164df1b809cb4d4b61611b4ac95a4b3b7bcb4344a944974276a3378a34186b32c35cec849ca96c2d2e7d4f8790e61fc74a8e766f0fe51a0c68946890e5344fa1ef3925642e7e32e66e940a5c2c901408a12c5ca858ea9453d6629eb32e839c6ccb22480a5672a5c9da561be36b322854a2495a02a511ba7a76b314ae5978c722472a5c4fd0334e763de5610a3fb4c789be361bc9db4ceab32963a1264bb1c8dacc8d8d6e55884bb1c1cc3fced4f69acc7889717ed380aa43a63a31cd33a60ee585818b3bae9e2399bc40ca344afc628fa3dd33958931ac738581aca27d1e596974fa740fe48b4c6593f55a5c14b4d95852d363af70a5428d38a93f4bc050227e8f92d4fdd347266295ef2b27aa294a89a7f01548931ee2233b4b9ac7312ecb4f835a94858d620c6b37bc421269c5656454d645596e9638548549fca2a7ce71b0a92949647ca525d962a48089dd353e9735bdc5865a8e86b27e4fcff43a6bc5a28d)
(br 82
(k 9 16 0x6b18e731a25b18f371d244966d32729597613a813460213d69ba4428daa1729bc7b8c507f20ec6d148a565d8bb196a92669f87f8d8a290b4d7bb4602085b68a1a6c044be2296883a6b44455a681ba5ca8d08f1be0618a5352d68a4468a0de21a31b8089cba4266da9692d41b448198ea172c2c2c9068c8e5508e56885994e41b4dd2b1017ca720e7ad1106c51a66898b257b89b8b392b444466e92b15e24fd331463fc6c20e9af70d6cb0892847da6aee0240c78a06135251f6725253d8ab4dd29f23227ab1235a2256a732dee2452b394698d395996b126e95c2c819a64de16959969f74c243594669869a1d7620c69cacbb0972ee6701468cb2ed6228c80b1c74b4e17132325351947da20419973d40b1495939559971906d48883106cb58841b2cc540c95ee2046389f1fca38da268f86b0df1b09651d464ad1788f70852369f9bd02bb12e59839a7c7f5084b8b6810e64292e5947b1c8a8c79981be2aa331c979f8599fc244de730739b8b637a8e36d1808a4b4468a5c688d14bccc40858cec9eccd4e27c911227f5994908d78cfd332931568b4dd31d)
(k 8 13 0xf734c20602bb1154fdd2c71d2b122a789d2d123247da22666992e63d65d2e50e969886bc492c0c735fa0e4484052578c6c39bdd0331c58cee2073d3f92b2d33b39b4d669d266638b37bb1499a0634c63b167218e2accb4ba5e46cce0240497a5ad13157634d1d18e5491d4bccc6389d69ce42360e4bc05033e89748d0723a99a064ae5ae9044b4e7278a069d25618ea385976c548c4c1b51d27e2a25e3206da6c548ea5da2344c512262aac344fa344e72b32dee31d2314669a2444c0c72a16344a18e8a358c69a073b4fc54506c6858d36588d42e269708d55a162469772a1c69aba8a88d8186291a979595640c9745616910b35891a4fa3a455ca3444551ac716ad395895b4e1647442d2ee5659cdd309))))))
(br 151
(br 104
(k 9 18 0x72b4e173f0fa5089f2458a27d015ac549fa6e2449fc54df070bb8387520e8a9f4895ad14699034d95e2a5033e93346d0334d2226c48850545545fb6740d3f3e914628fd46a06875d84fd323d9267d1151ee065d9a6919581773f86a6c519f48d97626c7d9fa36031313f51881d453246ca894d2ce9303078c6d033d889a847729d768d18e51a368187ea2a969bd76c5488a3246c709991aec9fc0c4558e5188948d7681b143c63681ad53641c3786f4491550b1478ad55f1d0a71a6939591d087519261bd3e7d20e1bcd33d9035985f2ce9e85728f71013da0e850c74d87f4fbc4225231fe3648d07639ee69aa50346ae4292855993210ab35393f4d82034942a2a16a46a7de31b5184dc6f8a89178b1422546203154dad55e4fc5b2366f48d7611b59a4a88a644c88ca1572e523617c8f9fa344fad5a6d71155798e998af31ca316e7e2341fc429be9a598b73f0b33f95e474b72b8d89984fb2e2aaf065a273354881224578fe7d2a62ad374869a168dd34898d344e175d03bd86c623e9bd8d254f967808af28daf2d2ce9fc75e227c9db949dcfc20285a2cadee02eb4e7689cac3dcb64953d698de89a449db942d8fa11f2dd0e92a8c7606a5)
(br 114
(k 9 13 0xb33a432dd22ee027d1ee2034d16d7663a84859762944cc2c9fa0e8acecbb508a11423ec1c3786f8091550a9483842cfae92854b4565abc4cd22053d2562918695123219703a4a945d996af508a12c5d31d1412d636294282a53e9321f56a53ba5a62943ea64a70de91a8576d709d809d208d244e7374043691a52b2d424f447a949d12b8093a20695b2d426f3e854afc6f09f6597f0107d0fa65a355232d4a4eba44890a234aa242853e880d5465cf4214913693b4937a86660da3ea92cb0716986f65ba422a909bcfa4e8cb46c05322c28111a4751e7117e2951b478fb0123291ba44048ea3d7e24c8d93d8ea3c0da8ecad1e6f65a856aeb16652869c56c280a4227c9112d1750ea50f79da161ce3675a74758d31bd1fb68b6c6d1faf95e3ad214fe0e7da083da4448a7c4f84e9ec63a7e7e50501485467d1079d8a127c9d2963631c63a849f6589d27dd66f9984f5498ec0c35cf6528d359c6d4eb9)
(br 129
(k 9 14 0xa10a769ba4c50b6378889f5a7251333e94e24a7d4fc538fb159dae4b087da08e21231b1272b0fa7b1029b4e85867e69ba62a34c3a8d35d9f44696a23da6a952c4ca890d2cc2354ea12929d06f92932c54883e932a1274b509099cdec54d8b35c850a872918a9e8b10de8192d4492bc54952c742fcd34c8aed25410df519294e11b518c737141544fa6f0fa1f5965b07d9ca92a0b4d4a34c1f469a96365463aa72568ea72b50a91a637a96a3255069a1bc2f936b50b649566bf099494a748951584fa5c8b92fcb32591b14e5ac752b2f92b1527b89b4e7ef51422d5d2224b5928b506f5289f27abb46d442849f9e9e43a93e1fe3a9d6593d454545031d1325acdc295e2b09223393aa889d12536a4448aa31da49294e492d8436a3a4ed2492d45024ad37909bd8a1f48d2229d58c5a9114853b2b12b4f6223d6421223e946318e69d92a7c2a240a764a3d478aa3250b34e98b494c9495ac757eeb)
(br 134
(k 7 11 0xd34fc37c1c80907224fa2025da353227d6b451a61772d9185797631cd32ed22f113a5ac067f1304e8bb5ac6e021a693162509964e5a67d405ee2645f9a69d15eb578c749f95e4b53f5d9a613aa72d636d72c29ca421e31b196f74c827d7e2345114681122a969c6c4aca969bdd4e34c8d8d312e7f1d1ee3c4bf8d9a69f1a6214b0ce4f18db5d6af5)
(br 99
(k 8 14 0x8aa0ea2a84484a983a74284918aa0ec509597648a8448ba51a2bc9b272914e83aabc4ca6c5d9e291629150db3f1a626e463162b5d3ec4c23dd23e8b13a5011d280a427d4e91340426d1a990b3aea427d508bb2baa4a44a14858b1d0c51529d92850922c50f68d0a290aba9d379154fc46a56a90b37bd7480c84fab92268e9134ac8ca275d0997ea5b495092b26e8fa4a8e92d89d74509133791378d258a152612baa4881969bd72464546bb252329288ec96ba2e4a0c9656f73e9695452344ca92268e9532b12d89a3b4980a948593f8993f2cc1bd49968f79fa964a4e489919495ef5d484898d392cfcfaf5)
(k 9 15 0x3144c98a5ac54bb03ea95fad328217ed72e4a5a491d80869ce5eb1b0de225a6f716227519378749eb5d4c8a5214bb92818c7347b4c1f67e42a2a5151b39afd6aeb1015d98a1251f5969d2d446a848eb155e2bca334dae1bc44a747ba357205f4cd54b90853ea75d634caa9ee69c8c316373f0d34cbadeb2111a3e8d313e8d5c88093e9d2025d8d34f9f5d634d230bf4c8faeb7a89dc6c8dbd43d50151c4c518a348891cf43e96b194953e4f49d16a4ca3602eb1123e87d5c853d547d3a41326d1f5ea8f489252bc8dbd44951e1625f4f5253ebad3ed315e8991316d2375aee7e58c89aec3f62610a39a9d722d5eb1b3dc5c9d213a468893ec85ead31a6469624c8bf4864a13e7d11a3ed049ec044788f3eac56aeb95aa4858d71ae5ccac0deb96bd2452c04051a157f49147214c94ef58d9ee31458afc4853a6f0c53797f25149484de24233a7e855fa65d608153ae449692ae84adef5d0de53d25215c94927ee96b87d2645452da4911aea432575a7429e323ae4a264409ee7d17292baca9958892e4e906f92932eba4a94575222e5020be915493914a1f4eb4ed06562444e9bc16b28a1428cb94293a818da9c273618da6692081519729d90bd5a6b3))))))
(br 143
(br 114
(k 9 16 0x32d4b5f19632c912c5a3230d374c2c3a4749f59620c30a2ac720e91a2acb5094524432d3e859f5a2232a10835d8d32bd96e90f765b454b3b266a88b512b7e8a581a66922075186848e66a10fd3ea94b58c81423b8a852d756b9fa52994cc25c4d94a3eaee7e0cb5da9667417489b3a44550b74cdc4fd324d897455224554a1368d076997e8fd12f4381d24102af5093225c4bc0d4acb68c74535427482074174a94a0a84fa106a1041aee7e81ba5324fc2947b505434d0a0aee7e282a54fe06e95a93f40c7e91a26481a7e8d8e92334c26a352209baf9a70352d248da073768b5c295fa388a54554d1668dafc8ea2a085a666d276823d9cc87a6b2c1eca25892b6388ca8b235d92b2667b65bf5422849b12efd0fd5094d588ec5091b14b0b3e8915990b162fd4dcdc4b897589c420440e9a515088525d4acb6890317663cec81ccc1cc9b81a16971421da6e2669daed0634c4faec95a5c0daa12069b0365a94818835d8912d6859f4af26d2f3f0e655d3f4b9511974d23b495dc8c0da3ea7c29b8140c74b0a928d50850d34508cb68cf44f9f54b1574c248e91d284b14294152919484969668a92d528ba4ed04de48494a434f13d2e89740ec24cd070f68590b4bcfdd3413e88aba54d09b28cf65993f40d2e8505d9ea3a13e58cf5faa526642a064fd034ba74aaaba8a8c71473f454f6599415293b58c3dd5d032763dcfcaba7f0b4b9f6122149b27c4289f7b9bc42c7b48b4ca68b1428fd3ea5da2b9)
(br 104
(k 9 14 0x910510ed13256cb3d8a30fa9f25d630909748a1658ae44d942858d34fb5c246162853e28ca124448c2c2ed125087d4ba7e121464bcfd0327e3daee26244a142c9f14127d22f16b91956492d4426cf64c8a3489371766f15eab4486128d2f4915e3a84dc55321135dd651250426a4484a667527e994bba63ac507d5d897216589f49b136454974dcfa9f8481f52e9f57a3a08144a8c9f07d74a6daeb50973f6922ae6e246c740c7e9d33f4d89b0919cc9b4bba44d84b9cc5592e9b2469a12ee991d2448881a24732add337848d31094b536c70bb4753613b749c50b48cfe261fad320f1b067226569bc0c69a46898a338a6f3f6b8a92244fbdc3d93e4d8d31fd573f12d4f8f14d8ab699ef23017d224f9cd530714f2f85f2c8fd8e8ab26d221ac91b2d3e975ca344ba561962fa5e3a2bd33292d30cb8e93d4f91d4f4cb95a5e124acd70d39d8af34e7a9f27a658d328e931d8a85348d42d23090fe519a6d78189135c6ba3446d254f82cc7748d048da7daf2d17234caccfdd25055192c75e22769f29a5ccadeea5)
(br 129
(k 8 15 0xb51d2a1c2450e3b332a2a4c945c9963d5324764a4ac3baedd34124ab31224d85dc9495d05ea24abb2baa0cadae1231b32c92a66bb84d3499895a7c4f6568d84a83150d73d5628e834deb4d4fd6a3d4aba7ee9a084f91a58d34aea7ea6ba61347028c973ead49ea9aa51229d02ed974d528b94ed04958970c6a51966d74ac4a68638e72b74a36124a492d0d3d1512c67b4d0bf3f25617d77417a89fafc59cac3793f2c44fd4b4141aec2f9413f90651d3d504de7b6b92b4cd431fa92acc3de56196731225f99d35150598dabf25848b14b92f8bf6bcfe3b6b16a1de129287aa65094956635ca094192bd4554a59bc269a2e4a0bd41b4964dc267f0b)
(k 9 16 0xf535d624ce3a6315e6b8d33dd1b7acac5891a8989112e837a848a0e92bdcacbc63a16a4cbc5af3f1761a68d8b15dad5ea27eb51ae8ec9533789dc62a228c9335c8b912f3f09fa5d7323848a096384ae43986342d2e57e2aaf16a314a532e12bb13a35d6a45425d970952b4dd20e99fd051b0975cc25ea425237b90935c4e91ab924a49676f5908f70cb4e96a62abc46de2d71214c93b46d2312e388bf3f5abd61a9f1d234cf79592b27c95a944c8cb3ea3425685ba4fb45578a390b489773f8982349f2430b1d3419f9194448cbdc3fa8a4fe82e9959f572176b50d38dcad21074a0c2fa7c898bebb5a929485324855192cfdeaa92127a87d42572474b118a5cc2c92bd5462e427e9295c24f51495c9ea265e2d78d89f47431471849732b7b92542424af14eb5c92bd40f19dcfe4aa50f14e9492961209795bf4fab969acc509725351d628c5464e94682e67ea52464e94a539281ccbb91a2aa122a4bae45d9064b92345491bf5423a5234551ac50455ca74488c225c7e9857209795bf54212536d35eaa5848475e30d08722a83d151a2931d52a8432d1ae91418e89f2128d12b7ea2b1d3fb15324ec9da472b0b94669a92c742e45cc6502464aaa328d2129f2130b50884ae5252569dc6562fd12e27c4092f1d6291d1432d23a8cccc3d92b4bc248c8a6ccc9ba473fb8c551ae902ec9784ba5259f895a0c8dcdd25a6bd4fac7))))
(br 123
(br 145
(k 8 13 0x57c928d1849ea75cfc3d55272afc95899c05ca2764dcfda213684c652b63a34495ea598af2e5096389b6885c9ea5f3acbf2be563acb9345cab127e5f9192d5ca2949914ab913248b14a12bc9b63c7418b2512562a950914e34cc52fbd484850c7da6b4468b154a315eb3b3d949344578bf1a36739cac5c98a2e5a33b3588ca844958e4fe42c51ca8088d1f453cf68a49612d14d8b5284929f450919494fa7308d1f5524e840d25254056a6b13d4650127f253eb4dd69f)
(k 9 14 0x3153aa50978ea6c2a5a6eb1d7430e568a5221a4e58b3f928a2aa218ea39cc34a49724e61ae58ecec14a5c8f76b8e90907bb5c764a2924f42fecf0da6c748e94a21a62c767f259dc0c80a4a31cd121a928b6acf0d83ced5e1cb190cb639a272ac4819a263a3426e3248462c96769f5c852a7e4bb45030a540e4a9f84862a444057e18e1a1a6910bf3dc067ea9042c35195fb944364218d118c90d929210c70d69a7dd629a8c840b164b03034cfaa592b1c9ca32e50899284f98f011025a87b589f69a4fce524a69a7dd70d8eccc6388196668dbc59d3cb62076f51c4e58f4f37883b1c68acc31d1a3452280a723453e1e3334e63b0d0c62858e6886320ec70fa50a7cb35cb948e91d92c0ebe1ea9f40c1292fa65eab304cebf0d23d3e51d66eb5fc6c69897579095f891294b90a769859c24b95f92c68966166a5166b98e886966d37a97e7e2ac5c9a655d2469ce469956a91ea868e58e85d2c48d4757297a788e8d190d345c9d6bf0435d6d34f909212eb5fd5c31ca97a8a944890d35694b91d52d3c6287d2e4a131642404c53f5258e8f53ae1b3f9d8d310a4bafc5992ec524a1fa974885fa4ab339c2425cd34f847aa4b3a78d39fbd45493e2fc5f53d2e27d66b921234c5f8e88f20c5f9f8d320d3e18e72c769ea50ae9197296cab20d4a11a0fa5c942e58eb2d2eaf18a6986325c31a527313e509527b5fbae8f2b))
(br 131
(br 159
(k 9 13 0x2a4970d16bb4c9b0d15783db45af1b041b45ae89a3abb0de1be4a1bd25394a969bac688d346cbb11b4958e395769b8e8bb0978e976d1898d105f68b4c1632d475a2bb6b91d2328d88c95b74c75ca54d05d75f1ca2ecb16881fcf7630d33d8d146c043db9572059a091a58b4dae1e2b3394a92ec2c566729412c552d3758d72bc4050a15e6f20e2ac710142b4c4da5c72a42bb10a5dbae3b6b1a23598e172a9518b5495d61ac112a95a891689ec358911f4f6455d91d11d729f439576b51e325115518d75db46be27c3962a244a52e67278b1c31caf28e2a294b92bde2d13782a5463c51527d1d2c55ed10f14691572b1c638a55488d6890134519475cabb419010d189a1b2d4a480c64629a211a52b46031d4bcec47521698b929427572e5202405425cb1c519132e58e75b140595cb94a9698c525b01639f6822848ec04639d64bb148e9d2d34c89f0eb548eb72b4d6a294b914a5ca269bb1c17289a0d52a31153c4a941abc899158eb4da30b)
(k 8 13 0x529414e9d66f14f8da46d32364049d0e95c8e930a36663f64a1771b23b0122a99ba532c7266294b935e362d4404c752c563a13ed712e3798e35c9f42de2a59693323a6bc6c8e9d209ed32edaf2d468d71726b86bc6c972ecc78ea35fa246fd2771513b6386bc8da6475135dcb42e53e32cbb57cceced1054a34b5809a21a34f13a9f11b015c8d12d5378e878c6cbb34dae20246abc99a7dd7211ae9984ec68d3e36d77894314e27d6a92cec5793f3375c344b6162d5194748ea5a8ab46764753b48d760d18ec2ca7c8c3e932455a33b63874c752d29f23699010fed11a31d0639f412c733e9666fa789da9e7f0fa9f68ae434c6fb78d3a7b5e360c750a7c8ca4620e76af15e18e7d4fae666475214b42d45acb6be2d52f4312e23b5f37ced370de2e48f69ccdd6e5))
(br 107
(br 129
(k 9 14 0x4ec75ca4a6cac1ec3693a69cee3a2c6560b6344f6d352a3c1a73b8e8d3534eb90875d7cd395a7c57c8da2a455d68d1662964b0b3f85ac544e962b316623546eb1670b5f8a50e63facc5a90b84c553f3705b16a504992c4fad34de3634c9913e2855f3dad48a84fa44a19ec244995f3db4457e7ab109d8984eba44ebf68f419581f572508a73454a1ea1f4e28f5a9ec36847906b53e8b586ac4539328491b688408daf53448aba56a0b6d186a36524e469c6d2b1435d93975826612a10b6b13445aa8268d3468bf6575f149a6a724644e563495a96f29b67a08fd0b74d68cec2f93d1c4f541909292992d57e2c47aa94990f69d69dae3a1263f94123aa52c4b616cf72b0993694abb0814e8f13463a16c5291e8334cf61223089d2c8e23eb4c12cda42afd3e13e7d274b30faa51b5633b14a1653a26414649a057e24da69d106a58e88334cf6166bf58dae4b3f)
(k 9 15 0x4b4589321dd6a2d4990ee9d92cfc4e43d9373f5a8509d3494dc4eae612e5042ad4c62149d2d4f6272e5484e61324056b5d4241c56a4ec967e9f09cad4628f14e963259f8af1e28a9769b846ba4e33f68c4c39a42869ca2940e72babc55a2256fd4845cc54295ca4852b4f89d394b959ce4485663f5a225b0172d1da64e45cc950d3942764b214ddd70b1ca48c80a4222418c73599d76fa484293e56d34f90d24652b455e181759cd210a31cd6b0d04add6a11d6b98496ae5125428e5509323c46f212929cd3ab35f885a8253d24bf166162b35fb9429566256892955ed121295923908b9728429e27f28c8aa467368a7e6e0a52768d78b448acac2e4de5f8d16985f9a67b1a26b44878b4435b954a06f9db44e58a9150731ada2f191a7c27aa106f42ae69272885a76856890b0b1296928529252ce5ea13e9d294b113a528855c9bc4ec844ec3452b45e2b3a78b129c28d7e99162468f6518852ec3dbc4b13bad49b86b0d6af3ae462d46b10a8aa8d7e0b13e8f55a9ec2156a6369a7c4e87f1e29d13e3da154e13a58b4d150bf3d93e58a14fa146850853bb4d32b314a5aa1a1ecbb5082d9a6a70b10a15f9ed0b095c9411a646a9c5dad4429769980b944c94a22a9f22a5dc756a214bb468850b669c55fa3f45094a7b0fe69a7c5093e4d94b1d26e4de9a8d78b467f1b))
(k 9 16 0x424c534468a7684c650d494379a627d098ca4ab907d29e9d5c8599422d859c54bb378d14954f91a963b011a609d479bc4753a549627d92a12f504dba51a1d28d3886f34d230d64da5d3a4741f6734112f0914752c95eb130a580852ce4b37a901508f544d8a06b468972ed34528ba4ece5721a67ec4c9cc04fa1237ec4cc543446e3b014c9234547ea5e1223af117248e26fd68c2c246127a8a95c83ecfe2628c909cc215724fdeaa92125cb944c87384ace3609d1323b8d68d80cfc1ad1a29c7d4ecac2a4f1a08996288da6509042c75323e9233f85acc4893a8e9010e6a1469621d29d244a12025090974a341cd4225dd2b191b95d60daa689f8ac24899ea84c6ccb109a6846c2446972e58acec7a88a9673b21e130b02e6be454e962469154653311a4ed0439c244263292cec84a4b0b48874a343e9d23a51b1972bae061966f1fd230e946c544d88d8aabc4dcfc36880a6cb9344a113e7d5291d598b30a14fa9452bd6721a28d548a514a4fae42831d27dfa72a843e83ea7d1d50a362b1b092bd452a2b09af862942494faa513b84c553f0324a2e4a1344848a1345ca738e8b31fc629a25f2123e92651c4c315a29b9f81f4d6a521268c541f5721fb413448ca2b0950909629cc358e60faa53c87ec24993451a9b4f84d89d2357268d5491a2a529f43683ebf4e58a8729ac426921d49fae9a2729cd4aa1122789a242632c557c2d8f37)))))))
(br 136
(br 114
(br 95
(k 8 13 0x7d29c2469d2b4164f28d8bc0497856b2d2e5987d60c0c1c4a732c53d4c9e819194b44ed0496a1aa6a34b18b966f71198187ba068f9f4ea3dd0355c7446a366091b7e899a82ad166609f51781b5c206cb3bc81c94e94e840d669d0979b91b40dde8d628ef19659c0c5992b4bac43bcf64ed2e8d56c244051a4c50311a47c055a27442ab64a14165a5e15b4177c0c4ea662164af73e8b12345551b01256ef24e99bdd4e2b456bbe12eb)
(k 9 17 0x1eec1075749eea90ef45cfa3bda2748d132deea51de8fa665391f3bda24eceb8b8af18252a2f2735cef0a5304fa539a2fd22e304faeb979271174fc0dd20cb29c8352c9d1d23614e911a2a56588da675f4dcc43e94e14a54b2e2eeb7b8f71ef191fa77c340bb2a50e7d2665e7bc04e915e758f73bc84ba58e40576ad127749eec509f3be36136fd136ef639015d87b1ac8323e0faef98a6deed191a347583e9fcaf809de3be4223e759dead345622165d9a24355580c9d093add21368bb142b47d2baa59d901515314db45ee3dc3a60e77893a76cb7b9644c491d3dde9b09dc1dde49c589364056d3bd4b3b7bb4418b3b08d52b2dee2b447ac5d717968e93dc32d4a1d2cb75c5c2063bdee9b469523dd4ad18ca5c16701314d14864e50474a34519d3034262e26f033ac3455e75c8426e3b8d6a568a8dde1533345c1dea58089b62d04294eb0c2af998a53ae2f190c5578c577c8deeab24a51d274cc27499929174c44cc94fa45d5b2f838d726268cbc688d151820e12ad15ed158c7dfa2627d34456a6243887262ad3454b2f125435314fac60627422ed74f95ea380898c5c504a0c2caf93a2f011315351e4c51719727529278488f2769f6bc0c999a249c0e74193b461612ead14ea526681a657649d2f11f3375c1dd2d3))
(br 98
(k 8 13 0x1032068b9a21a28bd6d3ef710345cd17b847636ef22e63917779a2f791a348b9a2818346a685a1c8fa8c4258e0eaaf2af1f68c4dfa0a568a2e4ec90a270b2c72b090d8e2e89aee132d7791345c8ea2eef272a289f3bdfad11a28b840c5d971905c677097793b14a77b2e2e08d5693f3b08d56a6da32d7ba5c28c57c4c2252389c7da28185c94b1740c91a2e8facdee22a3f4a568a12af11744e5abb40c9291712f099691d4e497a0bdddeab21a2cc9f7b884c6c89a12f777886a668ba44d72164f91a10b4ecfa4ece6efaac2606bf206226ef40c3695a4ec84578bf44d226bc364a3dcad24e52a75150912e4b209f7ba94d7b08a52ed8f2d0bf46c5dc4d2213ea32ed1b6bc362ef1)
(br 82
(k 8 14 0xef40cf70c713f17277037bb4c3de2e778d78192f1664ed8ef7aebc44cc9193b69bdcf16384e96213b3cc1d3e2adef192324be4af10494fb3b7ba5ed3819033dc8d13284a5cf1109819eeab77869c9c898ab51c04469564b52eef68c748ba465584fcf5076981524fa362f2322eab8092b2130b213171d7230d12eceb40e7a2e48eb4546ab7783be5ead22eb978884c8cf1085d55a227e2e277170872f1094fcde06d374c5447c3ecbda620c9712f3e962d34f85d95f13106b15490109f6997222697226d356c258e2332713d4fcdc141aecc5a72f8188305d96682971e299176a72562e4ad55c25defd)
(br 86
(k 9 16 0x869fabf34c2adde3bdfa3f4eb3bcf127a99a5ed386a9c7e9ee3f5a6d11de7e82c65abf34e1a1d32334cf13f493a369991d78c353234c919a71d069a731347646fd689d44b5a234e4241cb3759e2246af3ad2d17f0917f1b778d33c41d75d77afe061de40d7e2442cccb1d78a6411b77bad7e69a9c93a5a81b461a2a5033bc4f9de4b859952869df1b5fd3c1ae93afd6626313638b118f130b36bafcea9921a819dea717e598b144d8e77c248d8abc252d4b8bb5582e5631f0856b9732f69b45fb5520e7b878cf5558190940cd359878ba501638bf0eb5fa9c5f8ab9ec25de40c4b52e69c1da25746992f090bf98967032462831b5f94e84bbc47d5647cf74bc8fa5cb3698872cc2e4cb8fd4c8d91f7bbbe46d17e93348c899debf0f74fb4c11363bf6463ac99d4463bdc4f98eaf78a6427cef919271e4f7789a6a71e23dcef3c62648cf113ed375c5c4b91a15efd9189711f4ba0eaf69b461b45206485132ec96badde7b85493e2c71797bac8b93b8194711e3dced8e56ceb5987b22eeb4fbdda6167273bc658f64f966f715227ca94483390e990998e9af5f59c0c4c91d20699598aaa1499779231033dc869954bad7e45c839d703176578bf75bbc4db1c34ceb908d37b8eb5fa7c8190d27c7bbbe462ecd3122c7838819ee9159ac444cf791a0e35d1d5990345cef4852f20677afdd69978c949797e11740e5ed30eb4bafd3e20675a6497932d3598ef18e265a72f1e231d0369ba4da1a7171e269cbc7792e31de2871e24cc4fc5da6e924e206779f4a745c998d86bc0da6bf5483acd747606bf48c25f5575a06d311729d1a3ac5493e63abd32f1909094b48f9de81a4274aac2665e11ed72170774b4da315)
(k 9 15 0x3bd015145f9a678a14226ef5f9d41ee789d6ca40cf74068b3323a8995e1223ac9d3375893c04ef3ae46474aaa4475afde2990ef1de80c4ceba2c5c8da0640e3a40491938ef758ab0ef3dd0348a3a4749f75afc4749f758eb46b4e8a08e9649f75afc24f011031d27dd6d342a9c2168ec9c93c0cf7103aaa5aab9ee1d442c752d93bad7e3dc1d64f010bf93a2e27659214eaeb69811493ac6762fdd649c44d7eeba3a442fdd69f13b6997e1535fc9dd71d78c9435d528091353c91ac4998694d1af41689033bca9152a71de8695263a6447d4643b443beba11b5f9de819f5522661a136b1689d6aa0fa5c8bf1a72f98c0c9da5e918af5491348e9e53a12ef0ef918a927e66539234cc344ec87226758c91f558f74bc399731f6992f0c78e9135dc7c9f1964da367bbbe46d1a287d0bf54c042fd3e236bf54897c0cef53ae62a2024ca347795212bb2c35033bc819de8d5393118f010bf48c35326521a40cef44cf721ad31de54a3286afcfa754e8589f481966779022fe1a2fd5234d62a70a95f9a644835d7ea98081dc63899aebf86a64236bf77c24588d33be1225e5fc0c7b87b8dbbd4eb90b98da1227dee4244dbdd2e0fab10f28d9eeb98c83ea648fc248fa5ed723e28e5eb969b450afd)))))
(br 142
(br 95
(k 9 15 0x49c3a64ef50f54c96af1092c9d6a49cf14cbac1d3277a8b5789274fdd61828d91549d462e5274bbd62e810234bf177a83a5eb175c8244818abd4fd51878a8e363d442a2ad76988575a7c017e6e914cbf48b8fa50532f55187a9d317264265ea2b4c53d5d2265fa9290c62848a65fa504aaa8299495eaa3939250996bd2426ed742c044cbc49293f28d321fe2ef58d8f11e2ad13f489aefd13a928fa24f3f4cbd5a60975698b3726e80880d053292c9dd6b30ea4c8849f4b9a69092d4991eb4d5189d10af508a9e34f3d9329127e9b84516a818a89d2d5e2a38d85686962c243a946b51e29f833a162a1435584a64848a35a8a34cc6c8494126f154c89727ea35ad345150b2575bbc9d862c2498ad218b09aa8f5a0a643e9d6b59f8b90f54c92c41966d78f81965ad05eb4d1013d682fd101206aaa0c964e2869f9434ed3f8cbd4535437abc62f03)
(br 116
(k 8 14 0x1ca629a25589cb9632464ab3c55e0fa3a96618a5f2e47d72d0509264728245cb1962c5d2f3f039cec1f682849d499728ad454a5106534e6e568868a849701fd424bb968225ce5849a27512e3fa66461152bd5a47caf52b45e32704dcde273378ba85ca2cc8cb958aeb09717c5c9066f1fd4a45e1a22a90b5c3c54b174f823e4f2524e9945c23c9184893a3d32ad08f93a4a8488f4c89f2127f8ba95660af9f8733c4ea555371e4692662aad0752664e14f3fc5de2a56885095f37052d75238fbf4099a4c9d22265421bc938991f67f1fa0bd423d3a688529723ed0452b44ea12f3f1424e8a152ce62e1074115f374cc1dcad3)
(br 88
(k 7 12 0xd12e48fb4c4356a21ae569bac528d172868b9499918a58c90313957a3629606d15abbc12ec75697214a44eaac7395422845993e2958ead2e463a0725395a61a6751a6e568bf48184feea4fceb8bc0d2346839a2e59b1d422347518efd0b31023ab1e5aa1c5c994b8a0c0d1711ee5206cb5abd45c8c77a863c34f54c869972ad09f0a19cb4e32a516623e9af58b96af1)
(k 9 17 0x1e303434e51cb0745cef0f5172a51ca52c652e22ea578b1c232e546881a0c2872d77aac8f86f20e2ef1528f14048b956ef5ab44928f186892c7dea4fe021648127ec7395722d420e2ea568b4c638265d7373c44a4e675cb5de27e62bac93a6e2cd826392d09f96b14b53887545d72f5404f1131505d625a97282424e6a13c58e2d42ac6f20e7e96a95a2efa68eb464808c5779ca5aa2e20da32d8384265a55cfd0326ee512e2866e78b1c2666e78956d17ed9c1d6c53462e204e524a9cbbc7294ad155846dea812cc46e12ef1ea7eb1c272ef1deeb50b94529fa729015ab466e3f4f513f46deb171177ab1c45e0e7ab945096a5353962bbc729fad19685cc5cb50ab45c9912d9b92d77d354ad17888b91f4fcef0d27cc739445d8e72ae47a9ca24b4d26478c5d3a22eb952acc7296a20c7d52b45a759057b1456b4dd61332318e68a5aad13b13e81d0dae34e0eb5808d12b47595ec50af629a2b513f3ad8a728af5a85a8eb84d0d3f4bcb4469a25a8c52d42855ed13a868abceb5586898eaf3ad33237788b8af24c9b235a215e4dbbca1936c74cab41a2ef57ad5e32122e41dde16a52bc441c1c62bf4315faa36883d67206f3acfc9b8ead1265faa11ea77875265fa970972655a47d3f14717528ad34426e7e997ebc58e01f4eb3f4958ef515a7a89fb454af10ad2849faba7d3a9322648d68bf5a627f1712d1573f9cbbdd713))))
(br 148
(k 9 18 0xef1de2b5398b8910c72bd5aa568bc4778bf1d6265aeb574c942e5060f17497f4d1f5226b94d4c903256ef256c7468eb142d71ae811aea909b74b456a4ac3a5565988bd246d12774b4542910e968a061a2a377a0c69a06d75286bcdc819a6b315e295a6d122e5989145c99639132623a522578ec4d9d49b9d289a95a2f1152484bf3457284a26ef56c5469a0635d035a8ad7789135dd70d0c72cc5a9644acd74c899628d75aa0440d6225ca112ebf2d5022c66bafd527d26e7896a2e4a1142992d5a61a6b340dd2103b1a442d606d75f9b69a17e74c0c4258e2c72f2fc9906d5fc2606778f12fe2e9118e848b13a6072b049afe06d74689c8973eb1cef1df092d425d7e6bc5e5a45c9916217e812c506204b16bad61a2fd0325caf12e69a1a44c78ac4b2c71e225d7e42525265a6b326e22ec77896a698c734e2624ed30b569c0dd246cd3236ef0c249caad8ca0cfd33035f9b4788996990e31c4cb4e2658c19d325aa2f270cf030fa5a9331b16a20d32d35faa55af51a62626bcdc5f8ad264a569c9434e5e3d4d75fd060612e51cfc4954ad30b9295a72b12e7884ca13275f909295a6ad1035f843a9456a65a6d75984c97249456a65ea283036bafd52314f54942be469b8d397cac4dcd33c65e4950d097529b562ad63bf416274cfc588d746452b4dd31f0b969cbe061a74f1099f8c58b896a5cd38fa8c8b852b2d6a2e4ad4941c4812951eb5265a72f141265174b95649c40922c5468a52b456a65a626446984715aba4b17a858825e9f2774c8c749623a4b1569095cb4dfa1d6304d18ca347a9d63d51796a32970af18aeb90846b14d151aaddee5)
(br 88
(k 9 15 0x74c941df5590a4a96b943be4618ead2262b5d7172d5e30d11f45d1b9b9e2918f148e1a40ca495286c6e622d64a31cb5494a49063ade24bc5e5af521a4342a50d40d7e69cc53225af53a6120ad63a1a276b972b4e4a12542842c95ca3ab4da2fd03aa764a17277c845c8d35688fb4dd3097293f15a4dccb20c779071faec0c97c9c5767e27f6d0de20cfb5d81c648fa4e9196d12e3ad7f5da18ae92e9f2cc438ea14b5d8ba04e574c242d607250f125d66728f125d8e08f60ad4bf20cf125e2f2d7a811363d5542226c756903749d43e8b340c9d90ec75692b74a9525125818973c58ef524ad10d3569d249da27aa4ae57ed04036a0c8f6bba64a1de75c8d1922ef10f1579ae35cef75ad61a1aed30b969868c8ddf210eb91c3418ea13a4d19ba460e9a0c7da709728e52e469ba42cda62e58e4de07311233c5330d0a12e58e2e49bba5cb0905ca12d372b45fa24a84c8c5092747c5258f0908f4fe93174bcb44185ca5c831174bcb54a206833e9034246ba9241c5d1b191ae7792d7291b40caf65ad48c856c5e5af10fd48a7e1edde4b459c9d2e24c43a4e9715a6bace0643484bbc779ec428fab375afdeb4d)
(br 82
(br 172
(k 8 13 0x45cab22ea6cdd230eb9b9de569a248e0274c2425f23728aec7d238488bb1cd31414deba5762f0316a35d531b98bd4938ef7589d818ef27c80a04a93456a1a2e9206214615998e54bd5a7251560a96b8e94f9ca8d152729f45998e72ab5a61ca4ace597bd48d9d6ef91812ec58ba7c63ab5e31524a20672c9e8215a80b1c809d2e591881125172819c9496bacca0a4a4f95ac7395a60ea4050ec7265e2fd06f8b89fcc5de24a3058a28da2ef848c549463d24a9395fa1cab524b3b0699d58e54c4c25d8e418814f9caa30d76995d524ad638832b5de72a1c52481395d6639462a451a04e54bc5dea3bc6295ac715a27cad7a8ad4e49f13e9ca058b170736395e29a9151b45e32d)
(k 9 17 0x127699e27ecc447d3f7ac6468a2e345019f884a76d11d7174f8f58f89f395012128377cb44c5e223e8bbd632212ef202425ded11de789eb1796dd46884b5eb178c8f53f5151317ea2b2322f2d1d668c65420e560bd56a1017a98b17146938ad8ab45e215af13f41429f3956a14496d252b40e4a10f032cce54cbd5a72f22e8aa4a22e8492768c554240cc122a92b456a109729a3273ae4620684bd484bf445c991f66e97a5622f614254245d8213793c1da31515235c9111ec1819a32569813f418af56c9da315789171258ba7e305092d63f03069b5e2ad18cba48fa4e2131f72877a0ca6a7ce58a88fbc4f5106a3bbc7ab9501969fa4b5250d3639ca3950f070ab8aa4a12e752ae5aef0f5988f118aef13e41bd65a4064b171e272881ce469b95eb1fba9151a3231a2639de1cb158ca1c18f017283998e75bbe2a24e819b477c552d18e818c777d7457821cfa8bb1cd6e57a88d931638f54c6073705d1e4ea43933017ea8432c997a92524a969d492c5c9980ad43aa2e06d56c5498a9280bf4358ea439018bbd58e57457ab49dcb5a2f122a1a2ad7887f1cc728e5a69bc729ac49440c5472cb4de31ce53e9d428d6672a649694963896acc5c8fac772872c55251f606877a8568fb310ea439373e932f5207257eb4e5e1a231cd19cbc50149468835ab58e2b5df150cb4b9467584895aeb7789c936a1136f113635a5c4e52ea31094952d1f4ead363bd426c5690e25cea6b202a30892847d3a95ad363bf62611f81c648f865d364f091ca06db6c7e0649ca48d3306ba23ed336c0e6215d8fc0c284ab13e97aec5c8f81448169d364ee584bd49384ead4b7a5e35e3ed381c9434e46928a9196e593bf5d341))
(br 76
(k 9 14 0x1018da06d7127868ef8abac46e628abd493a7e908f5456064951577c247e8d13a62a7a8b51d297b964a242b521275c544bd2110936c95d280b9434662fd11f20659c9e628abd6aad301d2d169b9440dd2b592834cbf2891a4c56a4d2133f7a868cbc2b612bf1ea3d4e5b0a1268ba62a206345a72f4246898e819038d8bf93cc4689d3157ecdc688d13b91b25cd359880bf58e779011424c56a2cce54fda6f51a24c50150872bd5a6fd978425cb013be421ae59c6c86898acc9f92f0d425eb270b37ab4c778ee424d3454d6eb5f8345fa7aa13272123953f7ab4c3b93e9fbadd3230d198863ab4758a3579d43452275a1457ad61a0c713735a7e5e4fcd131c869a2919393775ab62a25f033bc81b4c3bd271de4fcde2a1de8bc6e62bf7abc440d2756881ad5d21d6c518e68a261a689b44c79885faa44bd375facc5fa7dd644d0977ab62a24e15b25758eb77c84315d7150d348cb36b9d7011de568971deeb628a3808972cd2326eeb74c25ca29a75c25152033f04bba5a63ae2e2fe7e9f074c9d2e24a4052593afdd61154067e93afd4649c8aa033f69acc4253f5182fcce57c545fc25d6ef125698d3439460da37a3ed323f09495d21639fcc4a1a5f150de598da0fb5d1b4599022b4db4d84c9c56c946b8c141a4b1f5fc0c28480ad48ab4e5e4551f4954624e9f897419970974b95ea075598ad54afc49da2af1a65fb5c1821b57ef535e0640c30946d30e651c9c495a6d7599130da5991b2715669b5cc5689274bc41da725729bc689463c6364be069b11b0f55fc9d6649dcb0915e939274954610150abe5e2469b28cd389b1dfb41)
(k 8 13 0x689df010c177851a7c4fd3434522ad78b1431c4893eef629491d6bf48437889a128777b1c2198ea956c547795a25eef6284bd82eb8c8315deeb908a6a84c50ef90ab61228c56cbe024849fa4675c25d2e50a3206bfa18e527e75a2b17978899d48709796a2aef11597c0c4565ee50e58a8e596c5ec212f2d0975fa7c97b948991597b1d5a28422a96cfd8e779cac50a18b85d45d024fc63a4f2da488f1431572cbc5192e25c8a92eeb7786d2b4419aeb581afe9a213170da8c89fa06130309fc7d2349e12e574bd46993f5483686bcde2a6f8187d1319786f0a334eaa7d89a841ae264c50ead14221d5af5639013d50972825e872ae4f55395a2fd))))))))
(br 130
(br 85
(br 139
(k 9 15 0x23c5c91d5288f75b1434c8eae4c52c4be3347106975b151ed70c56b99a25c0bb4162cfc33503155c8cd2e5d69f0cd3ad8a1a2cd53825576eb18acd4f827de2d33aca18cd314cf0f6b843cf759bd45db5c459ee91b357e09fb15729f172bf11d6293f6ba9417dae2e53eeb51862b5c628e2cd18a8910f3ddea1524d4a958c3c4fc0c4094154919489190b33558bdd9ab310343cf76689da3af762a942a95214b3f4648c93fa89a49f6690b4745493f3dd034162bad1f250a1b354e8f8b92ccd73161e152bb1a23dd66cd3151e3147bacd7e3344e99abf19a6bb148f8953146293a895fa8c529013459a35ccd19af762a3e8243c669d68f0d343daec514335e1eb90b9448c52e62abf468434d16690f5ca5c1197ba1e8f66acc05dcce32cd47bad6235c4abac1758ab9054a3dd615246a3c59a16026897262b353f110234ceeb5382fa3452a8dae23a7f08d28c46b4daeb56884294a4ccba2963a43d1d46a9c50d1a42c295168d87946235d62344b52a3ad1a670bea369b5d7211a0be81a0bd443c244448146ae43aca50ceb9409a31d22a4b87890291c3c2fc0dea1350328c468599fc8b0ce53ca62ea5d033f5ca7d8a1124748aae446b5e7e8b11a858455168d5ca1215242acdea21646a2daf0f059a748d4888d5c9eb031726b846b5d12a35fba46689f7a8b9698f50a34f8a921deeb94484fae4cd8a8d307aa028d152c547bdd4a08d2a61e24227b4f40c3d8a5f13e87046c3dea809a22830f10ef762b34809a26288eb161ea518a8f8c51d27297e1e3148d4fae52ecb)
(br 123
(k 9 15 0x26e75a7e8c9038eb142c44fb366a2247b3ac4051ecd54840e8280a3c3d9d69f2e5a61ae409533f1525f8952a51f2b08f3da3b030669ee9a0d3352067e9f628759ae57886bad52bf15238b343ac2a4f6cd5f8cd4fb141dd3f27d8aa314a6b8a95f9094cd2b628c54342eaa4958719f9b4a0a9495acd9a8fa38d70b19a8eb3d552bf0d74f952c505f9c55262b36472515e6b92510b0d2471910124b4799aa5d640d722cc59c948cc0c17eeb99a3f0d6688fb3487c24d70cd426664261f4723e92a42334d786a0625c8f9ed3f3b48d8b112122a55e27e59a85ae2cc162715987154c648ca6e9195235d2359a859a0d74b94b2b035d0a1ae85334cf09a9acc8ca46e55c849682cd23a334878fa46b323a848a1204a0aa59a22497212a0a54816bcad8afd13b4d90d40c87aa5ea40d9a0c557cac5048d5c8af23deaa923ae51eb0344887a769b21c86b3440d2b256c5a7a1e8fae454d3b869ca0ea34cd4811bc298fd2dd3656af4b91f43d0115e23e57d050154cac4763287b944ad1e8fc0d4acb)
(br 107
(k 9 18 0xd372a7f130bf1a2cd5793f3157647da640417666d366a379ec335a2a51a6b30d1529670b1e286966335a3238790d19b214dc86c3c669360bf45b34e26992162cfdd63ac3147189cfc868a568c3d1e27f1347d472521a2eceb7d8eb89a3e19ab3394d1166729a32387c444257e13f254267e34c4e4eba3abc868b1728d35d8e54d57216ad312e78a35a33f898af2ecd316a5794669a7c5a97e246b596c340f72d69896a5496a2469a356ad18f868c545a88d84a2ad31724557eeb858d116a9b1722952368a3447a3e11ea5958e52ec2347b80962b5176d191b4c2469d13b2b598b97288d68c2e1ee927e34c729a357084ae5ca08d44ae484b15a33f898426567291568d5c5cb4e164242655e519a69f1a6b312e668b925a9512da9a56895d96612b6f13f638a83c4f646ae45192ec5146cd9fb463e25c9c8dea50ee378f68913a4950a669095cacc5cb944b848b356647d2b1772d44b4414b416297228450b34b9599ca2cd1568c2e1efd)
(br 135
(k 9 15 0x7a99a75afc3d57eb33143ad9a5784e98aeb15286abc75b357e7719a3361a59a9c758eb3b86299b53438bb3449ab354e1ea66a1b4d07166cfc42da2a50d37a85b66ace8e8f10a3451a62a12166b931454859d1c8f68c059a28e91ae50113e53a4613e5913eb3a3c95d7111662fd423957225c4bc0d8a1728d15ec568847a54a11234a912244894552350afc50ae44b942d10d134a2a4391d504d14bb16262249188759a54578e543a844aaec4b84ba553e72966b913e27d2e59b14629661ed76234953148f96662c8d2ed1848b32569c8b3848a92cc59a12a3a7e92a1125549251ed3e29d66b915224a81102a112e994fb145254127cce53843d25418a89b9e454cce9129d6627d2e14f2591b459afd1a2629723ad5e2bc4698aeb08175c2c7aa1275c8c21566425cb475f85dbd4b9176eb1232f9720bb3748c990b942c950975afc1bd0d7a8c58e8bb848a3c34e5758d152abcee152bb3142cc86c8dea4a52313a62c95d684afc1844b52abb84b450e08b4252afd1723acf54242e5031d598a510b50502534ba2d438a2d1ab9958f50b546ae606c525a469fa6283f52a46cb612314a58eb452e2349b23ad31a244c46bae521a6e53463b4705aaecd3868b568c8d4ee91474fa2a13a469674ad2a4ad42af08d5c8d1669ea84a7e4650d4712b1cb1d4255e891527290b68a943d5a65f90d212c557c8cee1a6f5206cd2947a8f53361a1a6b5335a211acd4fc8d4e19a3a55e9920672ad450656908e972c24548cd2be1a2e5ca6894321b333b83891a62d3c539a2848c5a796e56212b92ce34462c26aeaf4fc8c668a923ae55c8952a4e5578d143448e42f544c579ca3f5a31d3b8c53d468b349982fa35a2b94f8f5294689cab981d1d2ecb)
(k 8 14 0x4fd527298afd0af849132bd41425fb0b0425cb2374bac7e99a4490911a7eae4cd8a96608d4891972ba5d7030206fd9fc4cee40c7e9966d2cc3f67e81c4cce0cd8a967031123f509919098aaed0e4fcbb444cb1d27e9e23a5761fb231d27ec54ce08948e12fd10962976e9109408d2469093ab2d2f2b05dba4ee32d2f0d091468671dc872429fd1e4a11e3390efd176e97d8bb2423a5fb474caa448ca522acb7891525abb2d4225765663ac50778ea95d212f0910e54d2e7524443833c8d09bbaec2548934a160754ba263ac511e3b90e264cb4bb35fad1112346221329512ab91325cb348ea1233b14424ce25e8621c8ea5c67629151329766b45fa27ec51a27ea122e4224712e868c7502c59fa5c62a7715748c527715518345fa97068a1297698d199c8c99a124c843a55a31565a7d5f1f)))))
(br 79
(br 82
(k 8 13 0x18eb91a6d1176216b92558e2a5a30706992ec74a94207d154de4bb1d72fd0c723692b4ca93e89aa92cd19a6398c31e330718efd5087b91b699f422d2b46e32cd68a141f5ee29c37906d16692542c7da0e8dc644aa4afd1faa163a3c4958e15d6bc95a631dea3ac5512e4e5f70b09dbed8efd5c9091532d10645c8db5cfad31a6f768a8c22f091531b43da22130f0b572c1d7614f0f14e59c5c46d0a22e40e3e830fa9ea156ad769ba41f463a06fd5c91942c31c5d0f7a83bc3d0726687a062a5d7174188cc5d0726a8590a28cbb0fa858b91942d8ef501b632eb8ba1ee90e987a0e2e58efd379032ecaf43c2146d10acd8bbac8388fa6e91c658efd5091747c116429f43aeba43d03a687d276839e9b49cc744ed069d8bba5a6cb)
(br 145
(k 9 18 0x31ca29726ba3ad117231dae43468bdd9a3445f8714ba549d21a495a2cd889ec3d576232389525dbd4436ae539eeeb5f98e2cca70f7bfa6e53a859a344b31cc7118dae21aeb35da6344d710d5fbaccd888d71a285b360e852128e8d74e8fa1f61a2ec5dad5423acc7136bb10992a7ad34a8d7475a22130b13a3ea42a90fa45e36bb7a9250a95386bd2536f513635cc785a84d166a644b8d7688fb22c13a8b54a170f11639845cfd531b1ae539f635e12eb5f8b942484c64a9638f542447613192a49b5d91b4b491302969e29c9f443d171393eb5ca75abac929cb1d0fa8e85da565b0969ba42558e1f5a231c2ed2ad1a284ae32bf31ce53463a2543a53a3a4a142833cacfa1f639977254652abf1423e8859cc971764b925399ed2ac70974a90f3dd0ad18481666f2fc97212bb3385fb1cbb25cf6951093ed2e08b388953da5d8e9d5c842a9c95c944acc79b94e4dc63a9e32a120e6385153963a567d33ae43a8fa43c92bdca8c1cf61f5114c883166a742b459afd0fa2768a1e29d5c84cd5e69a763a17669c7c9a88568c3c47d37494fac710a5dba61242cb94944dc3443e5624a7d232a16390f41da2fd668bb0a98d977170389e6868584292a6710a4e9dc66a9e6b0f7a8848cd2554f0f1729e9522543ca74cd8c89569c5dd6cb)
(br 136
(k 7 12 0x19ac743c66bdc66b5cd303f4e65da5492a16126bafc5c9033dc3f5a30f668711eed75f9a6b3119668d72e40a97bcee1a68b3507070fd4a842b441ccaf3891f7ea56120d138a55ae2569d9f63dbf47e8e29d5c843d1f7eb44b966a5c4a9070e9464954187d69c5d963dd0f07dba53a4646bbed2a464d73ecbd7e25c9aa329d5c89b133839ee8bc3483941545458b92e41c659aeb)
(br 73
(k 7 13 0x7aa062fe36c7206d70cd1ea66c6d1e335a2257197ebdc748f53a6aa42463bd4cd478e94f5fb0f14e34e1e2fccd7b90f42c335eb1b639ae33463863c64a166bf4db3f0d71b46b90b5ca75d24ec7bc745cc3dfa970fd87a063f5ee4bacc28ce969853c6d9a11d53d1c3a50a6689d33632549a71765bac4fd3a2bc495fab935d8e1fab93ad960faaf35da307)
(br 154
(k 8 14 0x10346c819f6c70d363c7d0f3dc92a3687c246388dafd0af51ee494b910af587b345f99a5186f3ee0647d1b2068d9bc42afd8e3344299ad1236bf7b88d9d2950953990ad169b5c05f42afc4a93ac77a89d5c869841b4c7151ad486a145c9a69d6b826c8f35c8392bdc2ee4b0f668c7424639a68d90974b5c3f542cd36cfc4ad0b1727ac7c7a973177485cc7dfa9708568895274749fa855f89d5c9170994e91b42afdea08ba131b5f91b69a14a36b87710f46cde8f06f8ba8c68a4afd66acc2e62e3d4952e65e0d74ab4c6b837bd54e5cb34388b54a90d4c87a9c43ece63da550abf8d853c3c4f52a19a6f7a9721be1b1765834cbf8db5c215965cc5dd2eb)
(br 64
(k 9 18 0x4258e6bba47b896ba4fd878929fac726cd70fd34c9b849ea6bd363e7b10f47dd2475fa970fd87a3e8dacc87bac669436b9337589b1a2fd8ec1c31dd2669ae1f6d71965dc744d9facd8391b2ecfb34d661fa699371d10f46d7e63bd4549facd1f68d868c6c8da42fb69b5cf64747a87b7dc8435e7a74b4c7dc65d72f13f63925485ae31c4fe4ad7818eb21ca74dc698e91ea7b9fb1c2fce24d868d353f3ada6d78d834d664bd3424a7e9ed8e3a5af3f8f82fe4aa934c92bf5ee19a9b24aa923a92bf4999f668c660f3b0971a6b33ae764961e25a31c979dd363e1dc971fac79f8e91d297068c75d2b39b83d58e34dae7b1aeb33ae5e344b935ceb16a68c7468b360f0b136669ae3ee0e4acfb28cd32ed661bcfb34c699f71975863ba4cd35c81a1e7bacc8e99b0715235c6f2fe32464e969bac961c463a126bba484a3a6b9fa970fd7b8d30cefd87acc8e8fd66c1c879214665e19b2183baea606b20d8ee923e9723e46daeb31193391b6b9eeeb1253a552494a8c75fa176eb1a2fd8cc1e7631c2e5fa9712e24b1d4261e6bacc6bbac92a5a5c9ae758978e8d14959b0785e3c2edd23d45dc7c3d57e334f5378f541b1c394b58e99a3a61231deb0f12584852636bf7a88366bdc7b8e981838936fb0e6bf8d8e969b5c2e49b8e89b13725136e918efd8483eaa4274419f552c77a87eb1d9a0b53e97f1923674b4daf3f3d84acf65d9f685ba431cd18499a5cbf52e3dcbb17666871429a71b28c6b91b2ed7e35da6e9598d112a3e8e57eae4658fd5dc743dd1b68b5c92a16548d17eb360e34ca305190b0d22eb9669770721e83a2ecb10b2a57e21e8da2f3d1ae8bcada65dba5d747)
(k 9 18 0x3361ea1095bf58e21f2532cfd66a0c40d1b6bad43c6165d87ad0c7ac2e1e1c4a97b8712a636395fabf0e98e87da54819f4e9848d14944a9a31b2068dba5aed30bf34cfb9790f1526b97e69bdc2a58e69bee4a0a97ac3c6bbec38952bf07d255aed38d8d731c549765a93abf11b6bb4dd22fc50b35fa334d717e509a69917e14ea166bf431e3a848d36bba4db3f0fb7b866a6d0b878f72ed7e4946bba5a6b310a788b51ee85688255e2af6593b4757603ea6def0d04dd4241c65fad166c1c6ba1e4bd1b5f874afd522fe164f495ba5a6eb11b9ba3e35ceb26675b360e3a4cb19b074d90f1d265c7d1b698f743c5992f1f136255723459b077e89b3347b9fa699363d4cd11b69b5e9a7b1ea669aeb3086b3537072426987bc8632eb97840e5e1eb1b9fb1c53c69d34eb8db5c46dae4bc7c3d8534f725699257ebdc668d12e4cd7e84a90a3eb1cd11a2cd8cc1e764e43f58e29e68b360f3f0fd46d256388f236e96b8cd31cb53ed253460f3b0ce74a36519963a60f370f51b58e34cc72cceb6b93f3ae0f2f858bb1d6cb1ee435d683b3431df67b946136668cd7a87a99a6b9549ba69ec6bace36658c72ec6bc0d1b748d132ccd83c646b92513a716392f0c73dc6ce99f92e344cd59866cfd1b8390d19b0775c2c1a2d797835cf659a56362126b9ecb39299609b72c744b88ba1567091033da36d77489ec6ccb1179e8d745e56e975b4c31e1225572345036690931c5f98eb91ee92a3ecd9f8952e52e08dc659ad183bf68e6f)))))))
(br 73
(br 139
(k 7 11 0x4886747b3412d7dc1ce94bb4c23a5920c43e1a8cbad1ecb0e975874a3572172e56887ba1ea511d478f54f50d87bad962728f1c49912e599197599c54a459aa70b3818e9222cd758eb5184fcbea369b5c4c9ae44487ba52e46c6ba644a93ae91ea66a3d661aed11aeb91f46ba8c37a1ecb0cb7aa3292a3d4a2e4a51d29139496a371d216d783b1c489ae35d322e48e90b84ba52e474f52448188563b5d66bf)
(k 9 16 0x599253f48e9ca9cc6e7ec72263a452a3cbf4fe06d71a27a9039292e18f1b1a24751e5fc0c3d9967ecae9a4dd0d4add61a62fe066bc967ef71a257c2733f395fa6f63c1c092ce5fb3f40c599394367f1b638eb0cd75c4c3d8a547c0dae08f2fd669f8a53ad9617e57c65fb2b11e5f92b11ec72bd4a0cd7da3cbf599d71b7b90d2a4d30e669afcc72227ea2c9b17e639a688869b1dd217ee524ac77ed6c63863c4cf54367e12547b1d4a14ecd59c6c7a90d31e3a1257ab1d4acb1a643596eb878e504aae642242b972b4c86b2c5ca268e9ae57b460f472061258ea122cdeabf87884a4a49452b2deb0f0d12e537273137ecfd8e1ca86cfc8f11d395a2af11d3955ec7838a52cc758bf818a6cae1ee91a663c1daf0b03ecd147b34d308f1e87a94b4d41ceb2cb2dee3347a88c95286a459b2b394529671d14a66886a6e3a89c3c1ca86c75a707538952e472b443454acd5783d442917132bd4f3f2cd7e21ecd07d7ec4c272fd5c8869bd0f66853a4b3b7a887ae43eb344a99a3c5193e9412068dd3d1af5a69ec23a853a49da3a1be9efd5c88da14e97a90f236f7272284d18ea1efd66acc92853c641bcb3257e8b9344929a6689f50a2e5463f41654e929a31d39492c3d1e15d7b9a71d1eb0f65a9453d722e45ca44e59d8379fb393944e5fb0f8988d1d25c9ca68bf41f6b665b4e3b076383459afb066bee7eaf0e642d7266c3c5999a214b18b6cd68bdc1ee1e1bcd183887cae6a8ca16c712a729255558e68a7e31c215eed1528d10789beb685b1e0ed316666badaf2f))
(br 67
(br 145
(k 8 14 0xfd84c3c849aed314e14f72c1cf714e425670f6983984a9cc3ea15a6b325dae57ae435c68c3d4e35c9c9aef721614e4dae6370f5990d2a487b455ecd0d1a2a2612a7b87868a5447d074aa655e25425a95689ec45ce55292a851d21f5666884191a69c3d2a996baec3364a4252a5c8fb29f1b42909284d10fa4ec94a2c3450b35322324be4ad32168d8af4591f5dd5c425a229ecd4264a43d727b7e887a2c4aa5ebb10f699257eae45da36d712d87c25d2c70e57588ba4486aab0f12a59b5c54aedea2ed0935c86bae222ec4aa1aeb090cbe1e5d845a14a92ee36f54c88792f1712e25dea75c349a9a646dae26a8d84b1c8da1e75aa4bb1ae7588d84b95d2424a2a262ee12c70a1898e984b95fabf08b5f8eb21a68d1d395787e9e23f59b4715f3963845d2abf12a52b1d76cb)
(k 9 17 0x14665a947da36b3072c6dd6bf22614a75a3c3a511599d6bf81834d674f09b34e9f4d3ae36d71ae729a2658af3188f81892a3c35e4aa563bdc849fa25c4babcd73dcb32224b94a236b325c7a9ece99a952197098c9197eb1e9b1f11b668af092a555ebb1363ad6615e8354b361a0954caedca1fa72abc6bbdc20c977eaeda30718e5f8c7668bf31dea394d131dae17e8b31d0354c9653c87b345fa1ef50bf17ec74c94e689f6d79a80de69a55fac71faf7036cd50d8d9eed718e6b91b87bd40fd8d9bd8e236f587887a6ca13edeecd59843cd742952d132c3441bd36488fb1be726bc35ee87b34bb121344e55ca262cdaed383869a1e7bacc495ef0312a34d72e51ca6ba1e32cd343ce5146d77bb444951e65a3228c7b9ca87a3ccb468d154887c95fa1971369b1d4a0f77dacc7490f3ed2abb32c5da1e1f685264cb9084c9f69559874aec74c3e063eca12367dba5cabf75cbc254a921e8b5f85fcbc7ac3c424fb43d1a6997f4763847d72fd1355fba52e206f523e3d65ec704acd4e9848cd7ac3c4c9d2d75984363640d0d74afdd6236909fa96b94cb1f61f6af86b341facd3955e69b460e43c3acd359b5c8d89135d0f92887c95fa464fb4967265b1d4b0b1725f886afc6997651ae6222127ab1c728817a845dad0b84afdd234ce94245db5c8d90b878c76b91b5dbd453887a5e224bc859f65f1766f518bb47b35660459f6e569976b904465a8d34d76d71ae3ed76cd83825c918394647acc87a9c4bd663e92a2a49547aec5db2dd6097a7b4c3dc85c3c9e8fad359869ae4929eb1b638469a6b91f57685172345ee2cc699767d6381f672d36ba8c1ef193459a2765b2730b23646672fb63a3c6990618ed320e725db2d4b17))
(br 61
(br 151
(k 9 14 0x75aec6692b47422e3a6f1ea3d4eb95c3d96f70cd9f82bf0d3ec74d12562cd0d8eb35ee234fd20668a6c39916549352a59af51522a5163a4fd2a5a266c4e1ea707d898fd2557246ca97a8428d378a55d6236f55984aae48791b05fa3ac68ecfc789772924b54c3d16f502aaa97acfd165dc4cee2571b394729ea1eaa93f6270f53afc1ee9b0fb9fa8d9a5d97e0df2129cbf16abb4a8bf2edca3dc7bb340b6cd7ba9c1ddee0714859afb9fa8cbb6889188ca6a4d99cde2657f1b1eb0f0de4c9a2d314e136cd689a6f759b5c748698699f6772503ebde3b193454a1a71d10b34d2a7d1d29d14e8d0a7428379f54a29d1a4e85397f2ba28d120e6f29e761644e92a67a7bf5720de51b4451ae437acc9d88d37a9c548a968a1a0def78ca3d9a4d49aa8e5b08f3e93512a8d4594f0f085a374743d2a53afc3de32434cb29a738584794e4b10f9ad351a6f0f1858fa4692554a95ea0e937a7437a543a5a69911a13da6a30f746d2d379495453542e1e5fa3c0f566c6d0f46a9daec7)
(k 9 14 0xe537c1d0f068bf4eb87aec378d17b842a54a90a9899d67aa2c3f61289a3ad11ea68966cd87a9c68827a54cd12e3dd9ad14d8879eed1538e52544ab457619b0f1a2f7232bb09e2f84eba4ded359b5c2cca7a78598fa4252b3b12a59d3cd7278d13a51f2e48c9fa8f83e9a24cacca7afcec4e6b63a4aabf67e1726894efda385c88d3ea2c92932b31fa16d1aa7afc74528fd668f14d474b4c29d1a4e8f14a906fd5cd3cbe1d28c8b92cda63a519232d12729fc95fb1d1fa748e7090b314a66a9e7f3b05cba51a172e9698a53341647892e59a561e41ae5fb4f1d283a1e46e9ed737b1c4b84d5ea77151748b97ea5c84854a9dd648496a42a97a8e57ed1e1e0fa3f52b0911a25c84a55fab9638256320fd48a564b093ac5995292bd5ee25434d662158e255769912a13f72c25d2976bafc47c729bc8f8381d3092e44592d54bd61e75d1c975f8206771f0fb25d727a91b3f6ee23b0712b5cbf48e99a5cce4df3f1a25064a11e37c95eb0f0d124b3b528fd49612434d143d9a28ccb1f68797e8fbf57232deb476388190f66a6c19cde818e98784ea1ee969acc43d0747b1c2163674afdaf0b))
(br 55
(k 9 15 0x4eae4d70a765bac6392e539aecd0eb35c53b3532424d72fc52b1c4958e539aecd478bf31dd21ee87a3ceb6598c31d4a7b87d9d6a70bb52b1d4606bacd9aeb83881afc899ea1ce126bb1dd2066a3deea511eeb65c647594611e51a94eb8d85055187976c7232f723219d0f53bad96294eb0479cd8e9774875a9ccb23a6b94ac783a3441ca52fd1627483a54995987d966a5518659f7071aeb310a3a596a527a869462550d4fe0e10f86a559610a48ce53343c4696b3f74bad4e1f6b912d7d9d70712b848e54acfb5c89ece5d6e94bb4c41c4888ece52d72b4d2e3a4a53ac295a33725c5092a0cb3a906cd868b972873335a307578e922caf1eab30b33a66eeb5f8418d174932af09966a6c4860e9713212e8574acdae1a25092a8b07287dce67eb91f5464953924a730f587b2d1ea50b97ea5c24af5479324fd2f5193925e737eacc27239cec9c9cb375788bce4d73965e264669e247434698fb52ce67f0763c2c0fb7bbad7e35d661aeb334d4e1a235d8e5999c7b9d6598cd3455e484eb5f98e0fad326cfb53cbc0cd68a6cb36b8bb5f88b638c73354f1b4c87289912e6768abc0cf0f68a9c598952e5cabf1393452508b2ee2719978cd2ee36c77e83ae2e43da2a7136758b326e3608bd3e36a71a29b0d196a5da64bd76d71a67582931b72cdd17458d75dafc5d85ca2cbb97842a9c3f54f5ca2e36c77484bacc8d8b366a9c668fd68abc14f45ae52e5395e43425d72e54db4c2ce36859331067ed3df62e49109d234fd5cba516c7838bb13775a2c4a92b3466e21b0f3ba0eaf117699d623441d2a675785a99a4690b0d3445788575a561ea704690afd2943f50a43d1acd53850a951625420d9aa121af157b1d9723)
(k 7 11 0xa51d66717c8b21e7597669acc1d24c9965f45b1c1ae99116e91165da1ecb9189d59afc2548d2442963a4fe268b748c72fc87b353223aa52fd0f65a9c3ecbb63a7e8797e17d0f2fd3210252cfceb8384fd72d30817aa26c70e6396121cdeabf74a5c1cc916399a336220d788b1e0e087ba4e70911b63bd44ecb646df6cd5991122240b2dd633468acc7aa320e6fb16e4ac723a3a8f53ae1e41b2d4a8f)))))))
(br 99
(br 122
(k 8 15 0x23f0945c4263e37b044fcde2b49f84bf4598fd4b8a0bf4af9ba841038bb2d1a474d74bc645661225ead0dec149432ca18e95efda088b1493dc2484a5ca1060997414963a15a73a495e6fa68fd49425d169f15a7e9cd0e24a8f087458b3294e6ad11649b04cb8bc3c24596458fd32d3e3f52e11d92a3cfd14137ab56632c8b26a869412834765a1c1ac6f1c53a4a91732c23997413ea4d8243cfd21e7e8c132cfd93d048790fae95293c944f95a4a8ad3f52e35c92a9a9112aad93c24f6bf11d5691d7e8438a5978dead32c8999627e7521d294abf68212d52ab62ef121e7888f11e51a9451acc87a4e7b9293b10fa4d3443c96a333f11e4352b492be9a6f6088f28c9fc34879cc51e3e39494c367e879ec2b4e59383d9ce1e8724a47e9a9889dbc4af9fa7dfafb)
(br 126
(k 9 15 0x6992f1f4fd2f26292c3c4aafc4a92e9789787858e3ea3bec4aa4b0f479cc6584597d5a92a9487b341471f698e51cb3f7d82fa2e1e2131f43d2e5fae44dd42434b97885ccbc688faaf6991d5f8b91965ccc4288f2166711f5332587a4c668a12e4aa2e50a2bd094a8af1f6b9728cd10f98a94869a2851a255572e528884a82a13c4688af97b4c11aaf72bec285264b8a547946760e55b5f6b925e8e869cbcbf568b92142f97265a961f3119b0d25e11f535061f25948a123c519f49f87d2866243cd392a945192ecd1a24352a1975550abcea28c4a89539c241ccea255f668883d554286abc5688550b35326f17e262849b5422e52e32d0d14a6695ea110ad10a5458fab9288a519a5f2629299a25612731a24a86b50abcea0e25092a7309756942cd142af4c883cdc84a5ca0bc43d856a95252e5465bce6fb1318492552b4e769f1a634c988d39292334da23ecf10f72386d1cea23e9729443525a292584c8c2e4db314f8974dc8fc8c9393148c7b8fbec5754189a120da4c9ed4193afc91bc55a23e9710991a82a11254365ed31098f87b93bedca1424ac24b910959b449a8d12e4713c868b36822547d69c9442a6a52885295725741e541568e33592cc61e87)
(k 8 12 0x1090bf3d92e14223ccb8792f0952c74498cb4692e32d42cd15e66a3291c346ba1e908879bc871594863e1b4a52ce1e7311e43c9e1208787cd41bd5b2515e1cc7b87c459a41c2227ba393b83a42d70754d67ecd13515e959c86f2560e145350954795f5992c9e1afb0a35c827cdaa528688d555a44caf23a21e26ad86865c3451a0e65a8445e8aaa8fb0eaa332e6ab9090d868a21c9f29441e426faa85f27e6f27cef86ab59af121223a89a2c7b28a8da1e4615b555754d49492c761e09f56a0ed70975683ad360eb915e4e4c12721ee77076bc344f85148c478deb392c25f6e5)))
(br 95
(k 9 17 0x9f11187a3675875c452eef2230312225d7227dd6f10d769a4e43dde81c948d8d73bd03929197884fb5dd2b510e3c49734d1b40c789257dc9d2248c973055e2bc60b4d036b89189749de29918235dd2b575c344fd3e59952818d3898b325612578e9424b91a713152af3b8a91666714192973031565490d4aabe4e214ad434952bc4f92ab94b834c42c3e129f0af93c34929255cc0d0efd02f8f7354f87b77935524ef2a492a6aa4c9c53e92d7598558994d4f6a90873dbbc43887536123e9314951d09da08f7354cacc10a7b305de21c3e9ed525b8783bd0d42947549e28715278c5c27d131314ca6e4b338991e25492d133b8568de4f97e2f3f04fd34548ad4f9325597ca69324b338a90ba9197cee0f24993e5f8b8c15748ca623a6921ee6a852a4f143c3d1649c87a1c439252564e67236a188733b5c49c8e157273388f24dae35ca6a6a494a7cd5fb0f43b060615245a64cb0b52564e6b9dec1578e924e49c8e9be0651c832127b778ad26b1b3a53e6713574887c0cef238aebbe464bc96d1d3e51d2786a1c49e1a2930921e93a65663044dd06e981b5dd648c2e5169f24c87a1a4fdde7b0f621e86c110345d2720693ca52626f030b98fa8eeb4fd3e26aad24f0d1168d43ba44f859a1c8787b43a7e6a49e1a81bf52ef5)
(k 9 17 0x1ca395fa0fb8fa1c7ea1a6f66843c348ba5a536421d26f45e3ae5698e50e54dbd4cd0e97e88ea6a5f524957a87aab41ce12fd66ace1e970e5758b37e8f51427a9a25cbf5250d188867928a13d4b9344344cf257eaad9a10aeb3f475ad5a61354de3af10ab10974d34428ea26d573133bf42accef565828c2ac97968ab25e82ad265ea28ca12b456ae5e2cd0eb5ab4c295eacb8b8eb1e275b3451b2e0e9f0f54350e509e2394f54b833a2e8390ea111b8ba0e272a321ead26b1b43bc4849394fd095189f9be0e97668519d6e510956890badca86887a1c87a5deac15590923221e6e78878c74cd3d4cf1b09bcc4a53b878b34f53387acdca3c64f143c0c26c78a7d9a19a5a99e3a1364796c8b85aa6e9a677ac3d96ef20e435d20973add2518fd494fb83b957228c272d383bf43bc778e59bbad46748eb21a20c8b24c8f8eb9486ba60eb5688ef25686893aac9568bf41dd529391b77bd47490f7a88777a94345fb076587a87dc9d075ac347e9ea4652324efb86a547a91986bbc5585abd65a116f587827c9df6434f521ee94d90d43c41cde971eab520e41c9393bed2ae56090d28c2e53e86bc424a9f4c996f51ea5c9355095248e1a1253392543c8da2fd08791a4a5188765bbc13ef1909de688f104cd54eafb86c1d9aaf1a65aa36464b534e1a09f8dc748eb4dca01ecdb4d4fad427d6b0d12e60a6e4742d58259c961e2949707b21da2b369b96061665a8b568c7468b342acd36889723caf20e9f5ac3443c43536b560827d5a4d5d3095c83a66f0925a69c1da2e5758669cb0f086a659a21ae560abc8690772b4df61664120caf11b4a55246d3e9912e50535878974fab48da1e43dca2d50f81886a5487a5ae55792d1331d0991be1e9759b05ead7))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [] [115, 127, 121] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
