import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2`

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

def rootR113 : Nat := 0x2000000000000000000000080021000000000000000000000000000
def rootB113 : Nat := 0x9e000000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([127] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val ∈ ([115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 94
(br 125
(br 147
(k 9 14 0x19c7484055b67979495143955a6383aec454f938875c35223ad0725ea6be64256972a3115404d520286cbc52ba4e6559a64547ca0e60c343ba2f01518c921a8c9d34d29a74cac535aa79c5d768f0254e743568730e669a4c8a9f280a3daa13a732b680a3c2c4ad404e6937486ac54eb048c353d4aa924be02f951afc0b1a188aa1aad51d9c51c85823e5191f243cad2ed830d26a9f852cd4c128cef019780c146d9e92234499073f90c544d53f8ac05e624c083b0a36ce4a411a674194649d3643151265154d09548d24d61c4ad41c349694d51549868ad3967af983852cd427f355351260820eaa4696b4d83c849488356c66a569b1974abc536aa28cf39a8e92b72f18298bcd07728d541df2039c5e8679a5f3d1d279a5f3580890ba4274c1399465db56321ca60b5451a42f307328daa12a7328de61aaa360c5c6aa0e7985d89dbcce7216098e2a060a9a5551b5457857ab4c1398c90aead51d0c9f93a3e55e28c3b9cc5d98d832f0c9518635dc1e1aa7)
(br 135
(k 8 14 0x17f1512d43c042da4fecf35808898688b1cc98c342ee5a214bba6854a2c732ee6b0156cbc485ca10b21098a15634308c93645a9d0a35ca75dcbe1a29d434862ac10bb29e56968b1176872fc22e8697a9e628a843aecbf0bf989629f0bb1cc8b989828aa9e3229c60a54459a64bd768709fc654ecd26a1cc85989338aafe02d526a13f3126290a9e2af31ca2872b4be7a314f314d398bf29d0ae5909312623454b3d8c929534a91826719aeb162bf1d65499a9babc43aee5ae9062a944289f29daaeb9e8c50b16acc439936798a93351ea508f5db049789ba389ba1bae5a2142fe8e53c45d0ebb310af398aec64799e8d16693126e2b54f6997a94a985c99b2da1857d0c3bd4d4797bae6a116b9405314f4a7a6235e7b3315e27c9aabca626b3d2ab21334cf3725a254cd2d2bf27a799ad0e2b11)
(br 117
(k 8 12 0xd396b55012026a89f21c5155133a9dd24b50725ae98bc1412ba1a9d8221c28e7ea76a9311335493f5dca60f0d053b567a86a0a51c33a9e6a2629ac5c4d4d54393b147354fc7c176872bc54e8ebfa7ce24f5554acbe8a4bd2b0ab34d3e1465ccd57f4711a69c5c51d3e51ca9cbd0ebb17ecd96c4421c95a9d178889ac444f88d315cb17748aaa7cc9395014dc5795518b05406ce879784fa1499a7ebb20aa928a2ed5ec534e0f2113115f01439014c54e286a70ad46aa6539354fc5e2228c5da1ca4a2298a9daa4dca32eca1a764589bc86a6af286a727e0f15)
(br 153
(k 9 15 0x101538a709a99d4ebb7489aa9de63160f0510782c7c202a714ef38288516f72a0abb20aa914621c9f5db1441552d383c8418d4e35c53ab490a2469be65e11691a9daa05dcbc5da8d36a70bb34e5ed76089b15aa728c3188718d5221d8abb18a54abc548bb0c6a994b4e0f0d12a439354f85719cf32de1e4e621ce911305549356698d4e0a735cc6895f8b13e5563e43e5568b1f27727d4641c1e412a9bb6a3419d1ac583a7c7ca6228b5b83a1ca9843a34c655b5c9e831c1cc15461a4f551828a59aa9d7641cbf0bf4591e4db5c4285d43489548892c4a55da1cad90d26f3d7ca624146bcf54a9f6982955266cdc334bb2b9e6a728aa68a2aa49fa9c1d5f110a9c455e1f22bea7113550e0ce51b549ac449abcc1a50545d0d4e3044f5f24d4d34fc4490bcdae14e518f357d0c439214f94654d5ec508321cc609e870d6afa9b4e0f15)
(k 9 14 0x3a4529f31112ac1223370835499b072b6749e67c9822a53783c84839112a6a70df079d81829ed4e33078f84d51aa99160a633947354fc442a66b62c1e6f150389114ac5d3e4bdae1f31f14a7c9831709fa3c1ec608ca54c5968f39ac5d2b098a9c79a7e2e41e4606f4db5c416a241632a797dbe424d44667a21e6b1f8aaec3e5aa14627abba9c5c2fd12529017cd1d2f147378889525ed7608a4a9ea3aa443aee0e21c9d937ad89da6ec57cc44c118a579ae5dc1e4235c98a3e13f1713ed79d953554af0314d133d16429f02b8ce62d8d3ea39bc4480851a1c80a629f8b8a31469f9bb5443a3e28caf9bc1e2ad31d2478a9335ae4645893e7cc5d465746aaa5a63a53741d5e09f74c646a91947c5c13f631c61a30c41abc38a7e33070b13895a26d82d75d882977231526990526b015dc5dca0bea334c26c1ca714d8953495b3ea360ebb09b9789b839e66992f41d76d71822a4cd74a0e3a48c95b232809a66a415372f14953537075d8f9304334df3b24d46a71462ecad539824dca7749017990b3144189b33aec82aa479b360eaf9086089f839314853579b5c608cd6aa9c26a8f29daa314952628f7989b2328f0891f471256429f14d4a6324a4c6a783aec83b4c4858279882ca44592641936798d337c860eaf071a4a0283833a034341d5e35498a43172329888d90c1d3e1c44669a4853128701b29a48d3e498a32d553a8e2b3f)))))
(br 85
(br 116
(br 117
(k 8 13 0x1350672de4618b3d8794539446cd66f2121f11129878438ef572de470d1119888125443d168d5c8c39c89f2dd7630c9f2028d66cb4889332ec61c449bc3e524e45396eb511a29d633309fa189fabb0e464d5514e49fa5aa8a73371725450662cf458d262f051065f93e20c894e445afe6e4dd43123a1a8e9bb0c9bccc91a6ed13b862b0c458ef337b8c58b89b4d43384699cee0694299a8d459392ba9cc3cff435384e4ee9fa9c9bc5d6f1d)
(k 9 16 0x25b1726a5a9194b5173f0b14391a3f48d2a51733116475114788b117574fe32bb26613efd3966e20c68b163303216468674e92d3f4ea13ad113e8ec5d8a35d6a11a790b54698446c0c234ce47aa5cb0f0cd539391e6cd0b133aa6664c52111729cd14e85cc15165ace44a9014851acd1168b96aa98789f0ce19cc2955d82a4854d866a9a3463a6746c3c1527f23a854d842c74cd46bdcbb072ae53e3dcabccd7e14538a144688ca3a6742b354e8b28c8c8c9374fe429688b8593f2bc96bdcbb61862c84d12bc458b557c2c7ba0a8c8bb3dcaf90b0c3dd3361c468a26c45976c3087c85cb710c3728c396c466226b214c47b877394fe20c7eccd161ca30b0c5bad55f390f730921405ca850c23dcb52751a72c0c414c272aecd24e426d4e8514e7f27230cfe4dd234650af70d73093f30c479a672554c30c26942a2c4fc9b877a18d15b94eba3952134672af1ae4fce553aee3a8914345e0a8c9173f66240da24152343c82c5e02394fd4d480ad4d18593320a8c9fa53aec1125323ceeaf0f38cbdd861ee6ba2c6b9eec310f3f9165da9c28cbb9f8a32ee6608f50d16d745c1450a5da9e1f3121f110b799c041fcaf2728b87b463aa526e2672380861bdd032ecaf8c87ba672343c29d0a5dc85ca404ad2ec2153934c3e1a0ad4394f0348c98a530f2065dc65fa13343d0e57ac480a726930cbb968e53dc53a466126e23c9b2b65a14a81224758cce47b8f71370f4654e8511953aee3ac1))
(br 126
(k 9 15 0x25491ae4771434a4334a57bcae328f27e9b93f43e564dd3f27e52cae32d715a2c5723b9374394327eabc4daf311f22931f0ce43d54d756949147552931f22ad75c82263b513e48ea058a10a669dd2725aa3868439af13146bf9888d15a4757262adc8e91a3ddf2d721a3e4ee43606870a2c458a5c851afe62435492e66a66a7cc22fc774c43b9ee8f2628a9497b91566842a6a531f28f89b5c3a99a254ad4388aa34f922abf335ae25af97bc35173322a35d235245890f49e23555686722a5889199d9a19e0a8b1fc4167e4ddee4761ed75c9434fd2b163272563064f7912b7b8673dc8a9c67ed78c810a8ac3ca1c0d16bf06099e0610b0f40d16b19889319b43116bf86a9c918f760847a94c1328bf3dc8f30487962669ee71869053e51521e918f996c3452c652a095579dc23d76d710a8299c409234292af76287f0716ba2c48d151ae22e630f5f8a1c8e0a6725a8ca3ef75cb0c889198a833cdd237c83a8679acc479a86475312633533c8ca285dd56624dd558ebe5624650f4dc5797635da61bd358794c4650e34dae49d5c5dbcc1fe065d88d69ade2647519045b5c679ba331510e5386b33c8d9a1518ea247996e33a86334bb8cc8c8e93b8c89f88c560ad1)
(br 121
(k 8 13 0x1fc9b14d8bab491a1eaaae42bcef2dd725444cd0b3162c741ef23061ce5ef199a92727f13968bb13f4cd275d9ac4b67e99a4ea326623e4ecd13544927538a5359274b51e27e4de66856bbde3b011213dd122b4d16089ecc53e394c1589013147b9ae8b0b1879197ba9c2c4cd87b463a1019a89f62bdc183357bc6423d4a60927988f762cb423d4a608b198c3d87112422349b08b6b9c63a629216890f26695bdc35e42202854e63b3f44919101345119ab0c46501429199cc754a11c8c8d780ad47b976a71728098b3334647050a1a32af4a88b2bd7230d8a2d4c39388ca02b55b9ae2e49524e7f26693aec87a668b5384c55a6299a9ecb42ed3f23111a198a4451e27d2198c3e2f15)
(br 136
(k 9 16 0x35c3160695adc81a1c628776b89ecdd2d25b4d145899ee9ed7d6f1d18298ac41ddae57d374b50e2242be6ec55bbe434dae438ee254c53384299d5a26f153e5469f262489723ad0a3ac915d85517656a4469ae62a668d32ec519a65dcc4315465d9a7154f8bb11a43b4c56b04eb58869cdc988bb86cb5f24c456954cd21a4555a9121a62a1c98ac421aa3af9154f66e4365af91124a98a0ceeb56895315469f30c5ca1a5623cf92362e434ad099a251e56a7c98a5634e669bbe4a7c2ec2434c117e6b90ead10f4dc90d54795687b9c51e9f067a3a6e7b88f6bc74ab823d4b19a39ae20298c3e9f0b9a875ae4758f74790f0c623da646ccdaf1d080a62d721e1e21c2953187b5ebb0b04acddae43be46b90e35c87389129f4280eb2d86be41c51786bac25a674dc38a1d5a215355ccc5628b1765c8e52fe622674f2262a555434c482c35d60f3351fc298eb4c4ce851ee66a3d3e1ca8b21ac128698a1aeb5887bccc47c9c98a57551ee81a4e49e2b377c9273dc5691e510bf81a4f55286478bf2c6630f13587955938d77bcdc19e564d61e2964e7bc663aa722a2be662be4e2de06183038c860cd45566e3366b0b0798aa7c4d4f266c749a9d6b18783ca7c8d23a4f8c54351b210c12de3a7c91b132c5a6514a54560ad121a6ba4e465761fca527b1517f318789ba335b294f97b83957f31435d615e8926c1fe6e8ca9d8255cbb19a3157682ccc534bb8c87128f0196c9c3369a50d3d8a8b198c3d1ec3)
(k 9 15 0x45469a2e5abe4204715aa2f1926614b058b9154fa164b5f30120224e8bc35d62329b9c4d30ef34d3f178a896c5df29526210e2a66e69c56662c51d22a96a3282a7e2eb91767ba167789f69875bbc2148b6bb4ed622c42d168722e35d310e30d45a7c8b9a27fab869a171540426317344a793be4ce1a622e5a911223dd2d34cd3011f2b1216589a6d147896a6f0b24e27da7331319689f69c5d4613f1535c43cce3f93751c5c0bf98c5501338fea70fed122e9691743d2d80851a14b14063a1312aa9c9ca06878683390ea326a469f28ecf44889aa528d42c28c7662bf8aa2e86ad22a2b5154051a22a429e63a45c3ca9cd17c86129ceb5f88e9f3172d5464cc4ce031540c80bac80844ccc28e03153aca8c0ce23ad332075113375c050b1d829150b98aa1b2959451848c35a30b12128d6a112569012b50f2313d9b93196dac519ee4347bc050f5f8b91321da2f927a988a89a4810fe4191e911462e5ef5f8b87593f5da048c88586bdd4e464448893ace30d5a8b5465a31d9c846c5462be4909ee51c74585218aa021227525a8c90130a04518a38a91f5d9311467bc04c269232458e8d30c59ecdd2d7cc5c8a9f25551990875a157e4650d7ba9c8c8a30e2f786ad410e692462a23642d1a6adc8a8e59088bcc4a72aa908f749d558e88b45e5af90ef44d1e11b1722d0e53c555a2271568844a34a38c87c8d2e50877c9471518628c8f554d3350b73588d396622668ba3d4611a61cd442c75ef4d22e8aa4e45d5b438083450e5b8aaa1e772dd57898c32d5ee8910a3450e7b9213dcd15ba6c1168d0939951596a8d0ead1158b96a45c87a14b5588879dc5aa2f5789901233172d5ee8f1864388ca15ee58826c695a91942bde9a0b70fa1a9e1ac1)))))
(br 105
(br 93
(k 9 15 0x1170c70710727b330a9adcbc4a8959999d1627a4aa944467a90ab4fe26441d32830a53e95a8b13358a6cae484b1304fd056932608ec71a99172f37b5c26cce8388aa4288ab493c05074c84aab447cce93a650768abc3890da48b5778d12d488a2a999e88b27699898d50d14c65e89ab4de8f038c452198a322227d23288a42892628ea42f911f0fb21465aa465fa3e458cc62357338298ce7d224448674ab562e9f098d4d327e858a55826a88bc55111aa60c64609ab011196a96717d3e1fad158cc4ce3143e5aa60c344aa2c13715163316a90d609f44567a6287d13e456a6c598a64445054c98245460c653133882a64fad19787d27a4566280a644553ed1478908c3333442945290a7d26666265a26312a267234da2c629125288320a86a55631783a1c529054c8993e8729198aa0aa927c8ca62808714053eb51134160299479154645ac341aa8754887529154cc4c4c83ec553f2113e4bc9f8c845d3f3b09f3e9233f13f3380c151226288a02909f4235071708d8a8798e9154465e89841d564299569051fa47ab4aa9fa4f47925f6908780d562a48d1d11f2f82a643f4174fb15978899088f28aa4a428982a7da2b7)
(br 77
(br 104
(k 8 13 0x2b93e6bc548e84051ef721e1a35e2ac121e35e664566e21d05234b110a9fab93d4c51f093adaa6456d737087a9a0b333393321e99a1c8fbdc4553f0547c4428860a4eae4648cc151e1627bcdc416a71f20b331398fa3298c8ccefd07d4ec8abacae2bc8f09a90b1141515ad91175a7cce2068f0428e33d88a3286a7dee0ce8cce43e8b9339d70f0eb42a7d0e2b47eb04829c42d5826111d5296b3923288a145bd3f9d86f0de4f16a67adc55af2f)
(k 9 15 0x21c98a4280ab4202d737881c347c91b1543b042428aa7cce7b881c851543b5418251c54de4850f0720e7b9ae414b14f88a87d90a1b6b0c1908fd11b073062b5344c60c8d0e0878cd6d132623dc8735e5e9ba276b08f8789f15c88a2a8ca62872628cb5e5e4852f1629f2321f5318aa1e6f530589aa7e99cf74f90f23aea2c5255a86a2644cf7809ae2e501115356033135c32c350e0d590cc44151f014353e263114047ca2210a6586a03392028890786aa46bc545190a41c416a697c455228c8b3be2a8705713d1e2231533a7cfa304af0c158b5c10d82aa4fd3890a41d151558698af9295464c50143582870574bc675692f18a9899dfa9f3086bbf4809237ca1b071826a913415317ed7424331a389f7b886b05ae2a7551fb234160f3904595f6b25e48501306aa4850182d4e0e305af1537ccc23efd27a247394860f050ce83c552a4548ac8422b3b44c35d17332b93f1156848e9294c14a48f744ea31d4544f88acde5e83c844f89f99c458a40d0f4cc6a881d5451b163af911143d0e5196221e26fd20e20d0f27cc943c566220a83c8c5567272a0a1cdab210d541e42999057bc74254b5a1d1328e6e4dc5550523ea7334fe0f1580a64404ae3dc572665e1ef0d1ef0112a1ee1f562712561a80b5d8223a27e2b314647bc341de0a519ef016a9214546bc350107140643530adc4c86ccc86a428cd4c98a3280c8e7224277ccd3f23298a4280d4e2a6f121ada4e0eb5))
(br 117
(k 8 14 0x11d22f532ba54cf7276a9ce62e7f048b562e870912548d31886a55aa56882882ce5154ac0420f21404d6ad4c9151466ac3451c056a1064bd26ad21a4cd372ab2f8ac1da2af11622d5a15c98ad5464bc4e95b3307721e624c6029988afc455013391f131448aa8fb3d1575fcc51f5693d4c51f6899e224340fb3d47d315692a676a845532892544c47d1c622d122a25a7d5551f1a33188ab65e40456cc50d47c9882bced062f91f4352b1751a7c4fa1a2d435a66020934fc5427e2a82c0480922485174fc35124c47d23a0792366e6b8aa64a99214f4e649c5d5a22a4e60a72c5d72b7)
(k 9 15 0x1332f10e49b546a83ea665eaf1325a8d12234708ac05aa346232757a3c4de2a5f91e439112fe2ea3024d6a4ccc57e2620e32f3563280ad51e465010c1868b58ca025921a8ca02853e85194a7d5c880a6497a0aa568adc6b10e11d83d4d1e20223289ce51537a3c8aa6287b59332327c9139886755e462b62ad5113988ad918d78abf44555a22b2f08735e2a44cce2253c1f64210a58c3e635d4cd156a856b5c588abb5d5b317ed6c978de21c2b5ae43a142b5fa4cd176a9bc7e9aa56ac6621fa979bdf36b5f88ac8511222d124223e66354fd91cc444946478d591c643e9464787ba3cd79983eb564701202216622b54a48486a232f44a2a1f4888d18acf43563a7ea224de2b310e23785fb5c8742c3435cde35d1d4550b0199897c35190e241cc6076b1314490d1af155688ca2a479c497a46ad22421af730a2a4c501429627d6a8988898ca1a2151568cbc455a337105ab844c35ee9b89ada5af3388d6d3e8b10e153211559ca422b663155b9212424c62b2f2428ece53e1fa51a1c8a86722a90b5d5a43444cc5fa9f10e1fa875f8fd223194049887ecc66e6bab53f5d4584fbf515115a488ac8511aaab4519114853ec511515afd5f86b95afd089aa99256c556e444448a362bf45b92f9bc553f31242485ca4fd278e89f5566b014c8833545f8b727cfb1515e24d6e4f87d51c6441d5e474c9146835b93e13ab727daf0d0bf6a8a3cb60e28e73015a847c44ad21a8ac1c97bf42b61a1272f7e820e26a52662ab70ad2dd1190898ac52f7e85bc849b9172f8aa7da30b))))
(br 95
(br 117
(k 9 13 0x22b313144d5154155535c049889f4053223b31263015aa8c2462a4ce1a28c4de2a8b1153ca9e6222a8b7c857a6426a633390120298c550e8b97ab44f880aa4854c83ea7c80ad486a3a214b55569aa73988ed0c4566280a1a9921a4c602b551adc9ea629595510e4298e8608745aa486a7c96ab40c67d4fade6655442a6a8acc445905554d7014353223a45d0c27e7a8092b86c1419c95a868b28d1a5ba4f55538670674e9528324e95a86a726286aaa9f2624060a27c93c36aa9961c445a986162832bc41ad53a2a44160287137b586340c77ab882ad4ce834c9050e280906b525a287237b88542ccec34f8339ca7727c19d1a54a4e831432dcee819234f9cd4e21e4f89f72c444fc748e94e4f86727cc73525a8184c4e2e519ea24dc91d5c4fcbe6a434aaa1f1114f1da1a344d50e9bc2c9192144488c165ea94589bc8527242414a2c75336b12788a3e8584ccdd278ed7480ad546e9)
(br 69
(k 9 17 0x1871120221535889c43a6422d61a25a9f30e22a913781842a6b114061f0b23a8690d88bf44d53743cf7428b51ee81cd5d26a9fb191199a89790b1d8788bc051d0c654c466620a9926e82aab112324dd199aba642464abc45fb5b0d51864fb9442c744050d6a91d74a228d1d251496b9622a911214e7316baaa163a23a8989a1afd99844a9cad2c41ca86d0d1942d6250e6b6f1fa4650b50c5694efd21888d0d0b46450dcafd58897a9f2b15a5cd0e6b5d1aa7492b9a8aec463247443b56163951905f72c450da196b4cc4f97214e5f35c875689f44d75fa85162394b4bf50a50e6a1fa852233544aa61e14f0d09bb9686516329a8d721e171126e9593572ba42e51317d0e286a7c3c89d55ae29aa1a9f0f5554e9bbf6073110d8790b50d5a21b3313d90a1a436622af3580c3c50e0a80bddaa2035114f3512f80aa480a3a27d1d8cbdc5894342d0a18cb154c3dd226286ccc869d229d5798c3c515438c91974bddfb231aa42ca9969577e90d445432a486bf5ee4dd3d1fa9bcc606f908cb5498bf61e2022a663111319b9aefd999570989ae47c45529a931a19317eccc8c842cc6867ec3eb64c50f1194c61e870ad87b5e1715)
(k 9 13 0x28647ba44669b2f1195a94ed510d3960731222132af28d0397898b945195f016ac541f49988880ad5aa2a4c551be43a4246227e9d28912259d4f989f3034187e95a5ba9c4f8ad35498bf54f0f0894c54e112a75bc9ce63f433ba488893748937ed3493be55e2c4a71113f54e8cc0c1328bac497a9d270f15e3f4d5538b52650624e879eea71d27eabd268908f16ab7938b581be4b72b0f94548aa0b218193116f2313e578b751c56662dc55d3e47c0c919f2f71aa8a92d7ca8e2e3245562282a2a67246355f2f720627d018a901555f2a311580abd322dcc324e27ccf0310196a3220317918ad2dca97cbdc4c93749d86919f2af959ac4f874a2b6341849a6449b0cb60ce9f11e6aa0c9309f9b92649cb718aaa9d22de626741a643a506b58187ca2a932d40e933c9e561d29791f273bb0d5e49c555324c56b1504fc0eaa0833ecc5015abe5470b)))
(br 100
(br 83
(k 8 12 0x1275b9e625e95609cc93a1e49d0343d2f4c8f76092740cf75b8478c7111eec125e3491ab711a22a609650e234dea39d96c2b4829caf322ac1878ad0874eadc4352ac1819434c41bc43d7d830d2328688d2327198c0c8aa32a18e5456621bc8aa0e1b3f51a6c4555a6084de66638890f28c43e86ad21ec1218a32b4819cac1b088725438c5415d2a22b2f43b040d240cfe1aa34d91103e9a64705455e68b22a829152be87c467a1f447a2a811c452c448ab063241c93a671d107446662dd079fc146088ca5466d2445cf51e49c5ba5e83cfeab158088b1e4a311a57d193892f44c5460893c44faafb96621bd0f48c3c86f9fa8c82c443ca7e91c1cc3a46444fa1f67eb70979bd23a28898a897c3d234ab061abb)
(k 9 14 0x15b031234cbdc2668388842e2b3756a2c3ce423ce2a40490a7b1143490a5e79c566641422d4b1122290ab44352a90b061e4850581a6c255323ccc19686943c9792d454e5899463356a5713618317519bd1e09b3165e990fa4ab04628990fa8f27a979f2c58889983aa445d1e222f941c992231762a8d0e10d41498a1a8088762c3c4060a62c8d332f13d4c4c522e8f87c444b462cce47074faec1069f28c5d86bcfd0a455829b8089b5687ca8c4b6224dc8390a6d8a11ea91235da7c8ea224064282875c14c181860c350509f82c0486a42969ca435834f5da6cfa23c359d6ad062bdceb35a743586b758c55da7c20d7675a8e2e0adaa98a3dc7bc8c266bb359475580c74819765189b2461ccbb609968a40c5dc8d8b0d2a2888a4c8c75cde42e5060a7e9b808c14483cbad5a0a348d249bc44918eb9bc844febe9bcc58b150b640ceb9b862aec9fa6e4648462d445d9d61473f4dc063a2026310341cec7588931577234fc15322244f501939011f5768f2065da0ca31123e8bb898711d7018284b5070d27f0151a6d6ab7))
(br 90
(br 93
(k 9 14 0xf328c74a0e0e280b54f3080c8ccee92028cc1d360e933a0f234aa7c2241e4a38683895dd3313e68e3e48cbcc98a028cb562e264951018a9f2a39393f4b42b9861152bcfc675f1623363261a0e0e8f2461170187823e5aa9464534719f92390a6e0e20d0f106a51314844cd3f91cd5069925454a328f20e484ce4a891a0e98cb4e5389210df2380a6dd2d713f27e5f8c88348e0e4c45195166c34449362a30524e5d28cfa2359b0120a51889116469c59b196a9213441f4e26887d90c64a893b49eaa2427d91c05e61bd2924e94a4298c3c484d254d3f378d54150d31882a1b514d5074fc8c2d6699089398c9f3889f24e6968c65d2a727e4fe0a26e422269b23e5a11aa720a8f13f828348e33f8ca6cb6232a325b13232e9232749a211f330ff3f80c16be4fc9fa8c6a9e46aba4518611c49faa6e94dcb48aa0e4054a3551d0fb219fc150614a8927c2a6e94ca0c34531484e93c90d2028ca7a86c14a993ee9a890d0fb21534e99fa9c404d14853f82843642892267d278a9a7e96a242789f1a4ce7d74a6e46b7)
(br 77
(k 9 15 0x3ac48e730714e4fd3e90c5441cb728e422670735481adc5ba8df22dc5396f1308326e675ba8e2b3116e19d0f12ad713744d5eb78a91d21e47dee90bce0ad11d69186aabcf728cb73a8a70a751b541c55f07146b74189cbac6a96f2d20e5bc8d3e4cd033ddae1af311395783bcbd4e1ee8f55d2f6bb061f0d0b741cd5306429c84f9e671344c18a88a982b75188aa9cd70d12c4c19c8713062aaf28e8e8b1306728aa8e7e1ae8ab061e10528e7eb716e6bb06062dc5490af3305ef19116579074548a8d745cfc5387d57ccc6bc3c4fc7d4356eeb8290710f86b04839827d4a84fa7ef32dc3bb04869e6a91239a9358c8289f64257490cf499a5e35e47518ea15ee15c9f8850ce7d9b9154cc8acfd06b709fc85199c883a6f3f8a9bd4701054c1e42304eb869073dcb78990735c41e669fa071347e0a272af13e6b95e51cfca1ab689bdc20d6e6bc0e3229d33096a729fc056eeb0d78ca02f7918484fb5d0ce21ac13bce4247394a60a29b2f86a9c9ca3290886b06522033f48c54e72c1968e598b5e1ee9)
(k 9 15 0x44a4e736a89360a9c20e06b70339a439a645ba4dd23a54a7c8449374a9cc5ba1e3a49593a4d82af0e51ee20e06e924e7bb5430632a3538e926b012470512750e03150d53e60241c343be728a9159f8e9354f393c655e07d4991a1467bc050aa7105456028f24251a0a26681cc4f3295d2835b88cc0cd51e629cde29c9523cc62028cbcc7cb5452ba48cb0526af08f29e063a64e23282a3d5e3bd0124ea72067b8f9579f52614b0514ae941ade565b1061d27313739907035b823e3227e030f618770899b9013a61e404484e95bc65372da4c33512688c14a90f749cc27ce25b9aa034a250790c65d2835788ca0c80cdd470b1e67493e20d332329891580c3d1e3a460c649b923aba1e1c474c2c839831927ce43a66e30cee7321a246f33560213e80cddd242c3a47137c660ecd0fa23837c660f1557879cdc799374fdd28321a8089baa5d21e674cde7e3cc8cba5ee21a8092ac187b0dae08ac05aa40dd25b10d3a6669fa0c958f7af93f41c6427e858388ea6b0135ce560866c053110166a2a7d6a91d153213dde6207171e681c6479897d6e6b2174cdc9987b90166b5480ba4f33183e9d33f0fa74bdd3f2325e42a6a5883e9158ca625d10d98a32b16a9394c4338ae4c5234fa148ca62b174919455e70f53a2c74a0e404809d35d1d244874c1443cee83c352b391466a8ef83c555e1d298905808e99ba4d6e3448396251cc41471d5b91d8391d60c044e60e1cd6e4e5aa2de463561f0d1394a427cb79ea864d60323829394a50f1072386ba54eeb)))
(br 130
(br 117
(k 8 13 0x2352b171d28390d41d323162e871439b8455219ba86b96a9377488d2029b0de3a48daea553218c831bc1f4839be0286a64a1907869435c89b20e6f62b544451d418dee999abc6a89528662c1c46a860de9123b512929bc858ad508383a6ee95789ac051127a8688da1b541c64619e2ee941d3ec3153404a9cdc9daa70d379552aa3ea8651cf5012be2676b28d070d8889cae52b1513ecf543146a1c35aa22280a427d2528ed0c3793341c360e1cb3510640e222361f2913533a872316b9fa6627f0146a871d74a9c4fa2e45c8ea658a27c4fc5d723a4399269f5389f1222ee02485113a50130a6c3a4a8c0646991d25458a5cc5c5c89f2ee1a475d25445ae3b3f80a9d1ab7)
(br 93
(k 9 15 0x1d2a54fc6a9d32312a444f3688a774cd44787d3450e48d3e3a51153c6421d5e51b146291144a2e1f4c54c89927da225f032be434e991ccc90cfd4eb70f3809214cd0f1e66acfd1222295045e9291b0a4288b1453c6445d334fcb6354f313f35adebe444d587c062a22a969299fd7e0e40499c1c344799ab01339014860e9f35c2035144a0e345fa8722e1ab013e9210fa44c053226da2b71074c9512a25b0fb216a96e4cc464fb213f4cea791a34839ae3f48ca3a91ba499a7ed52664867f0753852b5c8788f112d53f4e999a7ea7246999194867f076188bc5444aa658c4462a3268bf419e46e90a745e2ad52660896aaa490a5a8d8bc1d0e1179d90199c550748c96a5290cfc95939998e99fc744da2e1cb330fb3f53b556e832322429f4485193ed58b858a64a32950e21e7e9d2a56b87492f3550e811e6749237eb44978a8cbe1e1326a92374a6c8d99a7f0121a51919799196ac854e6f)
(k 9 14 0x9f9118ac0c80bdc6a84662b0346adc2dcf3356468a847a9cb79fabc18ab71ca80a9e2aa324668a0627e27d3f41a8c2e50191bdd6e16e1be0f3310748a02106b71498ac1d3ed1579ac81986073354fd91c3d031232961e354fd7b8d51a2fd9f96d4e1a252c0ca48d13984c94f23294b6f75b8a73446b16e3ccb68914e688b73dcd7231fa1ee5b7981be66619ddd220d6ea557cac429e6468de418e91dc3ce3280937748e968a9450cb9345fa255aa1f47779c8d150b148c831be6622b193f5a30757887ba47486324dfad707d9186399a1ef31fa749e6838fd3a61e1f41f5e6839c479a0e853a6469f1a26a9d24ce0e1ae714845cc4479ad7018a8e91fa7499c839d29f2863e9d2f391a344f8e9266f331a0d4e294a911a41c88cdc839bd1222a8d1d2839bd7241a7c7491227ef33b9ee234489bc224e22ea0e0eaf1074193f37a1e8f13f4f88326ef707f4c91e7ec3d4ad761a2c6890f3dc5382d8cea78789eacad17bc8d074284063a8c8f33a61f3f14e3f61e3ccfd202d52ddee18a264a2f33544cadd5f23ae9294660635ca71230328c5c89f4054e6ba2c4c93f539112ba47c0666af8a8a306a9f483c34e935d162d6b751cfc28c7499d4e4fd6e2252316f151013e9d286c1d5f3322a35eb635dfa4fd3348dd22bcada2a4f64674a9de70f1fa7489d99dae4ec9dcfd6f034187ba67230ce578f33f4e9878d5146a5099355e7237b8a71aa749e6af28e7f5d1464dd075783396779c8dee08f80a94799014c8a774c8e1e41cf70fea72d6af28e7f390a741d5e3ccfd878a315f071073f48cb555e51a9e7f151fa749466bc0cde9b)))
(br 135
(br 70
(k 9 16 0x3a4ce3a516c110360ac42e5016a9011d7115688e952eb74874a030b1d68a92a8b0e9256ba8aa6d32224c10673dcc28aa6c60a2a8b99abc49898bf466b54b64549d13148c9199dd21d280c8dee854d8d13546aba4978792c6220e242a1cb17e9aa35427ed685748852a5e7311aa749fa3a4749437ea1d0a354fd3a553230fd348852b4889c65e444f24452b1545931242d525619e7a9888ba1c441ab3d1cb313391da1ba5d6a70674f8c1578334ceaf079334ce9f8584553eb9254d7458479ae4f4547ba14c14d8a91624a9eeaf2028889ec4531435aa9f28648498c45aaa775b0c2b4c51d660a54ae09579c5d3e3044a96266c9c4a96266c5d1e3f4d50ad98b0426460b46cf2f03ea63114062a34501445121a23e90c68a2e5b60a3d0e113113f4a492a8988723d62c16b8cd354fd066d36027e8cd88a3c4053e1ab013f646435112ab0127f318a866cfc404deaf1e5132f07d8a9154abcd4ebb)
(k 9 16 0x58a9c68a02224eb86abc6b95e2bc58aec579aec3ab89f177350af9aab44fa14a630c668eb58a9c85abcce1773d176cd216b147c442af23454eb578a916266c648c9628b27a98a1aeb5382331547a1c8c88cc551ea75db545d93545519689861868b26c308d7a9aee2621b2317653cc5621a2af42cbb66bf419e662652d07eccd4ad70589aaa998a3d761124451d52ccc4491d5291d75b455e2d71926cbb12733ad6eb53ba445490a5ae9549fa8c8af0e55893374a9d36f3052983273344494a7315a7487368c2ceb14a224a5186ba11c878aa2d5e13586cbc3041cd63319ac4488a529aa624c68622289304a549bf421a8e96331a18e545582214e52633545622232857492f0e598a6a588892950a4d410f6b429633181a2b437e92310aaecc51579a2c98a7a7484553e8e9c48ba1bad4e1faa71fa9f2bc9884fcc62235dfa27c8f35e2a8b11e2231957898c453f0b18a609aa4f53188bad8649c58c341354ccc67a10e68ab44c66a991322a73560a9e1b2f04fd461a8cb5452490cf54ef3052c6443b167a25498a64a521a8ea9e4ee926a11f358c9359889891f352b7199ec457679))
(br 140
(k 9 13 0x872468a982af0e99f8f38a982d70f75b9461828711ea903ea3d82a327d77171ee8183a67e609ee9b5b87e9829b085839fa9f5db446a9d2839ae9388ba0e9f5d891a7dee20e6090790a2b0b1828b24e48e0ebb57b0c404579ef2b2d8a3246f740d362024f89f7ecfcf70db031ae798b5cfe03151d23a5ef234589fc1c4a8cd6aa241be5e3bc6325f53939073567f150ce839e624238b35aa7ec8d76a712b5386b8b12951ec307d2c4cd6a8b17e96b74a9d16276a75182a60e19afd3294a41cfd3ce2a4fdaaa7053b562a3cce95289f92b93ba51227f0b137b182eac67e8b83b0c2944f937155b8cd09f9da17158384aac441cd68a98b13335fa0ca4ac1c95a95d2d15788b26c68adc19cfd0cee907942adca39d852c445899a52bf656a7818d704aac4a5839462956e28dab1720e7e89b295d2478b1a4e86a429fc1d5ec320e41c9557891a7eb74db440af22e46d59092bb18e916e74a245ba9515819074844491e3be0ecd22aa310a2dd4ae99393921b0719a51b5442a6a529aae99fa9d7683)
(k 9 15 0x4063a9b0e9115435016a9fa83ccc749fa80bdc45602435aa4750174bad3ec3042a6dee354fd3a4214a9335d33320210b1d74bdd1621ad51438eba5d6a704c9ac42d3227a74a65a273938576566891d809ac80a6dee15a545213a54d4fc5c2027f56a642b62e3e8ad314e94c9cc404e9309213dce94c88553a6dd6b7116759011624aa6c4d9d6a70fd5c88ad84c11f321569571ef431eef380a2eba434eb0809f4e64350130853a562a9b20e41e0215aa741e1a8b998c514e83c343543eb052b0161abc2b49519b013389098cc38383391519a4ac05e717121628957ec1d3e404f903ec062a86a644548aa6b01436ae40493c365ec11579892f86bf4808c549e1a4f46095b2d1824c9a3457c84ccc4d17ec1d0e2b45688ad5d2f4db042b65b076b8f92423e62e09f35cce0261151868a7a6e4226c87809f480a26455019e91d1a47d13e9b908c53c9495353d28a9ea9b5329b1743a644be3a49e1a1830d909137eb456e12a3559b01031c9e5e4860f0d25e799021f43ec36423cc9fcbe031521a98bf54ebb))))))))))
(br 106
(br 93
(br 79
(br 105
(k 8 12 0x105133217a98a67036c8532998c597a1c5a9334388ea65ea2fd05132876293b4ce028f1194c4c590a1a2fcc52f90548490cf4f54348b89990cc59645c8713b4e53f91a670516a4cc86027d13d484b13388ca1b2f4389921c8ccbd1e4bca910e9913d869172648798ac5964c445e3280ad4485ea0fb213e662995f846c84909f28bafc96a2e909153e65e87629c44c5191f70d4387d4044bcbe38b157e2324461a5f22ecb1fa4690248d244c917436670182a244869a7c87d9187cc847dc650e13b909f47b07d9093b8f94d2e1054650d1f33d31b2c489195294e2e95)
(br 95
(k 8 13 0x65a5e4144ac050dabc8c4886b1c4535c8952e4713ea5c4890947d0ef91115c90d42498c7d0e890e91f6749c4b1254e61ea6d434a98638fa34b1438e921a890c6956688bad52d1034bd121e52a630539d845d5e2e4bc6743a35733503dc26769792e4bc48e436f25f0f5394d4c495c24b1c850fa388d1f440d213e97226a6338ad6ae48c55d9a43d2d5ca243e8a651a5e2f191224c497262875884aca34d266a4c144553199a1d724f4f52a30d10d3ecc532fd1213e84c90244a1c35a46922667da24484ce992f88745c8a99c7d92346c24445f625c8984a2f2d3891723220a7d9099c48a472d2467cc252ac5)
(br 75
(k 8 14 0x4049aba49a9fa8ca02cd20a9089924448a26922247d2f843cb421e5b2112b87a4696ba4e2c523e27ae591a5a2827d9092d2233d12d3892d35c851a3a42f9e4812241e4ba879f614e5a5a9c47da064c51f1aeae798cd484a68d9a9314ac5899b231629ecb48f939444fb057e81c65b3d21296ba43e86b0719694d1b211124851a44541484fa14c5f40c158a22462a04909b4389028795743e427d0e24d59a8284099c531ac7190a3632b924625a538ba0e1ac6325a538f820b213e99c7118c3e9ac449023894d1a3cd0f23e869d32d14679bee6a41486a3e83cb484a0a86c8dfa0f64fca67121e6306118e3e47e0e184d647d0729a36324b51912d505fa7c90f4b622204618ccf48ca5ae91863e972107308e32d84c8490a46485232f8b0c860e4cd214b63e84c158a95)
(br 125
(k 8 12 0x47c7496282c6474a0aa726a8c98b1723e979522027a9b47d1ea3889b1c52a394fb3da888ba7e7d27e6d21e84a7f0d8c90d43c19e669fc550962b24748818ca021cce21d271405361f482a057210305246e953ad497a5a21d074d84490f455728712a5cc5e6a14a4acf423d6a4ac345a94a4d53f5c92b2d8c9e49686184896a32536126741ea243d3f8089521c96a7f175189921ca712a8785114e4aa967e75c5c99a7f079e90125b0d44496c665e4448aa7e2e65b1727e4551199a9c75a1c99941545199fc1e0a8d)
(k 9 16 0x484c323e90a64539860fa9fc851f82a344b43ec8676c923e25b1920f15173219dad43897226c90b15920da469d6323f4c547d21113198291927e95a6705538b91ea8092d62b241734d62c143351240d4aad8235965391f5375a7f198b9bc6598a21a7ea654e20e9b224950958bc64b73c865b1482ae4951965ca024ce7a31419d02b94060a1fa84a32b94059a1ac5399c4668261213014ad3466a0a7e84c5124ac5cb796bd43ac3c9467a3142890d2ba665e711011c536404fa0fb1729d074a838adc3ea1307628c30db1720a979e6a720b075cc851a16f0d3a43a56e3960e7112183c041f6022027d4360a4859a27e7174a9c7492f334e922e83c86a21d2a745e6a1e4cd8cae56a0b54d88d53884c04fa44adc449051f282cf52a25426c8d3e8cd4ac846692b0980d449099a4a8b529d099d8a74260a27ea7224318ce958bc642567e30c3892b1796a12c564c8c4648b8187119a89116798a6b9254464f24687127a7d234a0a7a79319472629ed6c62d3cdecb08d658e2466024aa3e2e2328f13538ae44a98a4650d47b244d5217991e8d438fd1524089fba4e2b515219b5b0db538cb244a935669334ae0a3ce4246480a3298d448b97a354f0f)))))
(br 84
(k 9 14 0x1f7071631723246992698b134cc94588ca04b15a844d318ab4c8a8e998c3d325722687a321a69911974ad64e34c9926689a7eb511369a2e0e7b09523d1a4184364707458d34c848e0e8361abc415324b436a1a2249dc1e5b1921a36c162e3d498919a0a244b632a0a5487a6487a2d1a3d496b147aa1a9922d923d47ca42c51133111e4a90544c34909217a98a9921a4a9728b21a5c931454f9267076290744c5da622a54e5a75c7c8a92f86ccc97a1b0f28257d5b31c9c9a8e54550f9888691f56a0e721076b20f470b94c4f920a893388947d4e5a93c5df6870f52b5061ea892b43d51ec91054491ed32325687ca632d7a8e999a0cc220a83618ad146829d2891192d882cad1739a3d6ab7135439d21b4fd4344353f36ba6324ac749b4a89ea48d230d8290d1214467a7aa1a3cc8798c3c5188ba3c45cc50d43c64a0a42464f5479514861b05468b90b98aa0b3d11f190a35b8b946cc451c34435213dba56a11f3d13f47c64f54c4908838c848cfe4687c35922344c88346b0c2352a21b3320f3f829d26322e9990f978e593a1df6a7)
(br 74
(br 67
(k 8 14 0x7d087a354e15e7d22ca7c252f4d11a21f0111f84c669a4265ac112d29e32eb13322d2e69c1c10745cb62641c83b4e421f69b23482bf63e4045f99311283093ee4ee5139879f682831a6b098c87da1e8d414c91f684c669a046cee13194150f3edd621245a5cd326693bee0f0d24249e8284843613272132169890a4ea764886a2c8fa1b099692f25a84c7c4bc86c1cc7277dbe4aa992485a6445214361e82893c2633030fb93a6a41c9712753b24fe29507698610f993c04c14698a21a7dc9c6497e2c52e711e68392e649fc1a429dd63ee0e52966224d53349e02389828d23296b14764253920b332025363286c9c3ed1aa08a78ccd42fc8d56cb51317)
(k 9 19 0x3ec62b24759828d0809a51a41da6ad08cb24e2b108b23e1e08fa651b2334cce21261a1e1ce468d34e4e4845050931a3486a4282831c86328328291a66d383abc458609f2675786322c991f4c53d8609f347147172bafc204fe38a32424c13187b1024650f0c1aa8fa86c9cf6635f9234844364690a6c8683f1ecfe3ed551cb3d091609ca84c34c7270da4ac9ec853f3e8458fa425f6636681ce128186c659220a8490986c8c49d3f40c644250d464e35107f528fa42503411f64ac9fc8e1244d1711633c8e6627e84aa34d8791948d2f3cd0793c049592b21a639da0a3ed0f8bc4448d9a868ad98ceb1327b3ec851aa727e458529fc84a028d0a546c662e2332b20e22eaf2324221b0996907918a7206918812c61b098ccec20f2748e124ae2228e9dcb523868c5908fb21a83c263275102588a53f82c29ea3cfb348fa5d0b0cb51e3e9f74f48d0d468a562c5c466421f7492033d4662ef32b834c840eb2d0eb193888294d1a414909d58aaf095a7f19389364085b46a9c14d078b83fa331779a9586204699a47124288a828c895a33753344364f2184886a332b53cec42546589d423f3546642f31a653862c851f51c14f622c8123ec308d9a9162061221b0761abc246123d47121b2146ab44263e7d888b1483bec7e92d7ca3288c7e7a40511465d2a52563ce6a4264e8c9217487b24214d228186a9cc697))
(br 114
(k 9 15 0x53b044b936848a726e3ab522625e89b254ea517e23a46a9d9229c53afca35a9130fa4bda67da1d4a8903ec84fb5386497e7da8c919927da6c272817da9d82113052fc4096ea30b7908b738a6c5f92182a9d6a23c828972dcea4c50e9b58927121476a30548c93bed330d17e08b3ac1491bed36137054c8fb528b742426d630d1364cc856ae908d5f9f60891f51a485234dc1445d2753becd34c88bbed4a09fc4e6aa2a6226ce290a349d8c6484a38b91748d21829f45289b3ecf44c54e20a7d4b9234d9330d5ac04939314b509263156994620483845c4d076988accdf6874d84392740afc7ec148abed4e27b234b49ec7496c8448dd24b6424c4e93ec74cb4e22aebf23ae92469696b2131cd48e82d6af5340e3e1d2812c6469b2423a49e9c50255d2114a5acf45394a5aba4c72711f3ed021023ec554a415212631d58b4c163319189ec8d2d4163efd4bae447d0d4c4989a458a94b98b84bd1a4ca4341041a6ca0a5e42b75a846adc3890927e84c05d21c562554e911b312828bc9c84a2eb790a5e460c68712e4787118d0f27202399014ed5e22d0e18e4e5045347184a2b31087aa87198c4501afa357e08718e3e91a6c8a91780cd47990e25c46a9c41d2fada1cc7277d890a34bf08da6a3c1a47d1ed7e13184a22715885cc5c7b0d23ea3642970b10fb214b91eb7113809551f4af90a65a6ad)
(br 69
(k 8 12 0x7499a9918286a2e83ac44d9a6ad12122a90d5c4c5a631c5d32bf21e132469f22361b2383abc0ca38afd321a623465b4e2eb9528cb41d033e486a6254d7e4bdf735568a39bcabb4c2e50d699f72f192699f7334da1c1c56a3f49aa32869c5620e2b508ba1ce2b15f8e92c42c61a2c4b590ccc90a0a7490d58c8d363a486a32cd4487cafc9b2425f8be10e794d9312fc80c851a21f3119b0d11743bece33522e8697e435621f642d35687d29e6b414cd06b699194b4e2b110ebf1154767a8c86341657032464c479d551a0c679d54e9247319a88d15a46d55311f5a61059f9f446963318cc8572972421d2811217992345d9a8d2b8c93a42e66abf29490887c8d2b4bd335f93f1559fc859a8d319214145aba44b90543646cd10f9190f9582369a82c3666bf3d897a66bf3ec7990d97c3d0ea7)
(k 9 16 0xd316a69a3c3a4c934d1943a942c60a698de27eb75aa6c5251e3a4f521f0d43a64465d232458c65053382f9bc5b9f43d50da4a64f221ab14145cc85a69714e21a794c8de5b898a1ad321aa9bed0e2d42354ec90b54d8c5529314cb4e2612d56cc469bd64218a1f68793ab446a9c8aa423784d52f8aa4e90d4d0e485274acf6995f853a640f2c93ee02a508752932c50e225e5a27f077dab434d5e264fb4394f2f16a26ca7468d34c8b50aa9a64696a5d5b210af468890fb4395e848fb424d2ad2d52e084ab52e2aa98c254e691274255a8723e86abd32bf31be428c83a7a213234b5058f915415f69727a414fa415f6a75c82265a9ea1c3e8835b97e3acc147a8c415124b5215c8b97d91e475054f4fa9711d27f054f51e4851d4153d3e9054f5f6a78c8cd3ec66a0a7d2644492e5fa0a25e327da8c468c94650f27f0547846d353d4fdf61926929a9ec64faa710e358a321cfa1e53f7da960211943a958a16a5285f8a59ec55f701046c54fd11b3d52b15f21093043ec550e0f73d1fa82c7d2eb914a4cb142123eade0ae90cb4386096a3ea3cb70fa875188f147439bc5bc25361727d23e47c5d09212b54bc6606304c510e1927d192c35ba6c3ee4e3ed198b8808f7271228ba357e20d6e112c93ed0ea30f21c59a5f8bf5790543cfb43a6441666416561f6b120ab5968c32bc829869b8e858a6cbf08d4dc844cba61226c415365f90680994a4b15221fa8f1f6969c45456a89668990bf84ad45fb04fa9721e424a37d85798d7e26e0a464585233f2430964828c867d0a39f8a3a89543997f095a8fb10f43946c913531a32bf60a9e1a81))))))
(br 95
(br 129
(k 8 14 0x28416f2b8fc14a4c7449d1f7488fd055b0908ba4a12a8c3413f095196a0d33aad48b50c64436124f50d909098c8359f456a64a0a3290ad6560933e8d32b4588b23a86a42992d49bc261642456c444fc648488f2dd6a4ec88a336b23cd619c2b4912e612b71dcac24c508d25c98e568b21a4264e2d6324ae3b0bb4a5c142c9212ad0c29a91984a7c50b9676465378588728c21d16a10da21d169922e07922e87179aa5e19aad21250d16b90219e55a505727d09945a866e9f65c5486a2a0d69728d922ab0d7281a4b931a5c3ea12434b95a93293958439ac8496a255329328e1621c3790f3325e9bc2c5a891509732b45b0442d3a254f5109aa992c55196a0911f66e394919ec54439553ec8542087a0cd40faa12466e22c5bb2e831525693a6a22e7b112761333b9aa7a116f5a090baac855af9)
(br 69
(br 138
(k 7 12 0x197371234b92f4dd0e51d5c54e2e2f69f126b910139542879bb4c9893134dca34d0b90898d0e2e10ead24280a651d099a1cc49086d43a2eb99ac3c18cfd53a2e242d33bcfd9b90107b53882d0d3eb928669a6a2834377ab49b8631ed4e43a2e11ae54850a227412af019a91737a86b614f0d06353b95f733)
(br 75
(k 8 15 0x74c8490cac50def1715b50deeabc8c23ae5a1a6a7ec3c8ca4295a464dc4dd2380d6d2b50c848818ba024de221f495a6ee990a34958a191bf5ee3ec50cdc4747d5090956c8da61d2809728d26afd11d8ba571987e3490a56056d5e46732e5a63ec2e50a4c52b849579aa34b5917436af191ca395424c61afd878733342b4e246ae44850d469fab5a1c4c4e94351a435fac315a15a82c8456c351a699de2850d7e9ee663b2328b89f9188ed6c398d32b24642511a19c491b4c91a1afd7b872c2423e621a60254d4355cc73522e86c644cbf61e10d5a9a484a3a80a1acd2e47e9de6686345d055ca7c2028698e6ac399a2450e5a131a3c85a64861f0b)
(k 9 15 0x4cd2b056ba63a86a24475219b8897b84fa262f311222743eac48b9eeada28af2c52b2309d698ad7bbe41731d69b041ca86c8e124c4284b198b9448eae85cd61e13188b94ef0c643c366624688bbce518221e630d3e65a44d0f109a6c8c98a4719246ef14d87c2e422447d29c25522438fab10f74ca2e2630d26711257091a685c84fa45d22ad13377884a42ad69887cc5fab921a7c86f42e46afae9844851d21d170ad406af236994326244cac699014766a426867ea57237b9354ac4365e959019aa2495846c8421da67eb96b6474568633f54e589b6873109595869c8517adc8e1e23a90ab48e90ea123a90a9c318a129cf7311ee18d4e8bc8c3f4ef5095a26a779fa829ed4e890c653921438638bb06667310f9a8a10efaac866629d0f3de564647ecd474a02879ef1d23a8690d4760243e334d4483950e33a12d314d23a993394e435214381bcdcd38bccc899219bbdc2e54e4e887589322c499368a7284993d89d0fa3da849944c3e6213f090ce8b9174147b53ccc3b9358b94f0f0e9286a2404f516b313a4a19a90169895c26864ac28662e57ebde4606f8b94d264ce539214450d43ccc29cd23e972485354350f0f60a1414f219981ed4e3a50156e2f330fd8e9358ba1af744827c7b53a2f331018b95150cfd95bde46cd)))
(br 75
(k 9 18 0x98896bde3e2629f04d4f92a12ac51dc348ebbe664cc668fa62862ccd3f210c32d5099195d4264ee5266efad9ec2428ca134d45495869f22ddca28c43502b723e2e127277784790d5bc04c924ee5318633bc14ca313140490ae5ee93ade2e18e12e50999a85cc66124d42dcfa235331f2d6436c7097b9092dc84b14ef2ab3599a7cd61f434906424a71f592488a72134d4ac344064e6987d278a72d4ad31be45396a2790931b94628c525b35999230fb2147dee15b092647d69a7c999114664eef3dcec2025cadc424fac5212fd7b87b8782d5326322e20e121cd6ab72821c612475095ba4c2653e18c72ade4e6b108632d67ea7c84adc569265bc9c19c82972b74fccc4c8c6212e54996d122d7210619d49926e631fb05338c53bcfd12b473dccc3166f0f16a61886a223969b5515a793f4f630c8ead4afc256f271dcac445354f89f13ec518e1a29b0d25a95b942c4e7172328aa622a21ce9f178886742423602e5a6cd61e12a45501618ad404c7170912b501b0a9b0d075244ada6875404adb08c6f904b6c23a69a6d213493888aa135b22a8690a84d0cc6e593893c3493be44563e93b9449d2d9dad627d471769bec8090669a4e1f680c9cee2127b24f0d21261c852a26ea3a02d308498749a68619d44cc04c92b6c3277c9df0b)
(br 105
(k 8 15 0x919f227ca31629d9884e9271d609f44c4c151ae451df2af13b1dc99a1e1a4b5de2464c52d5a9227b729234252d7c85cc7c84a0286ab68915e1f4cb4fc8c80b045195e5a9214cbe44c95a1dd461f6b50993da453f31ae98409f3dc852f09f5bc8eb648424c9f90ad45b9971715a314ad2553f099d91f0e53e68f2d25f0f21f177d9cc9d90e6590f7d880a5443d969f8b887a66a10f79d9967da7e1a10d476621ee03337786b142849ecfb72a142c4ad8490d1094990d2850ef921a405f2424b5729de7b9d90943480be61615a534775ac344c96aef45d96056a569b0d21ae51174354212a9140546f97dc9c8b899285f2087508af15a6d4cb2dde0fb47926ad07d1ee7610a877da85ca16b3b21c4dcf25093121d32cb0a38bbed3f15)
(br 81
(k 7 12 0x4249dbdc7dccc3ee1b272764edee3945ba3b0d18a316ab213be6614e3b92b0d3be4e7b24e49dde24284cecf70f67dccd3e0eb3316f3b3edcb311017d8648a748c350227685c85174a90b7787d9cdcac114e5ba2e778b73edca172b7084adcf7570cecb3ed3f1511310962cec77b2eae1facb13e27d8b3b7b865d5e2a1ec424999bc2c5388d3152a80bee4ef9)
(k 9 16 0x182950ef3952610eef12b45d6e3ed0ee548877a1d2aad1ca434ef3951245cb53edf2254ef2824756a7db94f628223ae55a9ec96a1a49bed82a10ef9d8b54247cadc405f24aa3e5645ce510147be5f6056c5d0e8965a745b8ee7784d54d32d029d1d23be32394c986a249521c9a394770e55bcac3dbbeaa7e840c2436b9453612555ca8910d9d84369a64a243da56562870d1124ad35f6c11097d9969d31a9c6585398cf626acb256335fa16b4d9a9ed3e3ec9a8a7938a7285fa7b72860ac43052629a950fa7db94f6a11823052a2569310a7b72a9cb624295063adb949a90e3953553a7c29e1a10231a9d5b8bb2c4569a14f312134d8694d4c5157289f4548925a9a94356e626d8bbec44844a3c9f8b89524c4a8569b5274d939195544a94d545126313a82bf54f2b39c3c3e51e182e55b8425fa9316a58a3ca0982274937cade561ca9d1f2a11caad1222473b3987ec8d9a9f358589424ad4e77053b064249c82a1453b36569507d5095a2b4a15a92730485105959cd4ee5080a1a61203275a85693327488634ace6f92ba488fd1fb0518a7ec8d0a2475b4ac2acece63f59a9f3d8730b598c34425113f5129511f4ad173996af965bdc1de91264d62ae9390d964ec244a123676e508726596ef8a90b4ac72849cde9524e56731263bd224c9ad8229a9ec8450cb4469de8598a27d744b5099da567310165885997533bec71509313d5750d8098e762828492661a3e5624cc385c9df2af))))))
(br 91
(br 105
(k 9 17 0x4545c95a4fc84909114855a21d722b602e5113405122267b3ad42f91d62b49d2c458ce515658143219da7c508a32c5053ad3f3386858cec9b8a9c563ecb81885146590429ec86bae6663133428a5274b2877c8ad2849f13e418f73f1159da8c4e52185d3c3d8b975a3f41729f480a0a07d4fac4a5659124ec4ed264dd314ed2e5288acdd3147d46e55c93b27621b3b7b83e8f33b32ceb90a7c0799da5e42e556c242a61a395424cc53642113484fb014c5f24752172893bdcb186a0b5b04fab6428190132434a0c7b8f2ad0b128cfa9f8690d405cb3b3d8e54348186d2a61a4350172cec20d474d8589e91d98b942b4be2b49da7ce30d758ad12f4ed2627a9ca05430d26286a02f90ada0a724365e9ba7b0365ad4408c186a0245501295ca1ef3113f0d2623245890ee54767a4847c8b510a3ece5cb3d9b8f923b0da4a84849623f8734fab45192e4895a147311464e45d3fcf5cab97582c90af92943ea029d26e102a12424c4f97b962a925a2a67a4c5eea5a987b962a99da0c20a85244c641a7d9717)
(br 130
(k 9 14 0x8f4fd2e5196c4e9466b32c1d2734e8855092e0aa488fa5ccdd46eb12e3ad4628caf05b9fa5cfa23a41bdd4e2bc9f9ee7d272eb5a851cfc24646eb3bc340c58aa7e835188487d9996a9b32d2b57890ced2b272808f64d87395c8dee4fd3307d908b92ba7d4352135cec0f3637ba6630d0907120d013e9727b9fcad2e484556725c9d24e450d25519e842a73170fb218c8b586c8c95a92868359343b5086b4ad215ca5dd69f10d9990d9f8998f52e5ef17358b93d47bc3461922233630bb395ccfcf63dd960b94ba469f1d2143179ea4427542c9435d61865ccfc61abc7a8835cbdc9ca42a2945478b50f62f8eec30b6a72e67eeb95aa43dd068a8b94b9154367e45c7d0fa9713e2bca38a8851f52eb93588fa46f72473f13f51cccf620d230daaf0a12e5ee434a12e67e979591548ca315b8e9014364228a9791cfc1f50d90a3e2d646f71234f890a167e2862b334d8474e29cad49995f25e564cc5ac8d3653ba4999234756a2c271147378b83ec84498f71d53a844291730e5a22f3d2e941484fab975b945c8c52844192eb93d8b9758a11428322acb27a9bbae2e2c49d3a44693a47522c527e4b91ab9848a120c26e6e890b64744293b2b3d91d4dcfc4f89f628e550c5424c40cecb62e4f626e45676814da5c4650d4f4e24ad96464999cb3d5c8931335098e6eeb3e872a848920c25e5612e7120d133d9f44e942cb051657193892b658939bbac9f8834dd3e4359229b0d4f63a72a6d6b03)
(br 90
(k 9 15 0xe574c25151cb010569c44bb24f625b434e4b62c4e991c34529038a9d62327d256658af4cd034dd4c9bc76424744bc348ea03417b83ae1b192321f64341748e51430d15e4648ed0607131ca868e580bdc4061a4250d72ba6be631d24b6421365b14681cde5e32c4855e7ba6c86bae4625b213a49b90d8c9094650d96d4c396128ca2a3a64341141555424d90d58841c2c9bbac2867e3bcb29b519ef1db888ea2b033bc266a33de3a74a02e51719684bac4a33de623a475a7eb19cc36be7512b20699a6dde49c4ec0d962248aa3aa12167589bc0cef484eb190ea6493f4cd0b41c35464f5311970d7b838b94548a181c6448d430d072a6ce248d4e4ac9fc2d062068365c85d34d13f5487527c8381841aa49f90921041d3633038485687d4fc85038a89ec8490bbe0248c49d4d74c24808ada6a7a96c85ca183390b19ca635f2069385b9f94d3a90325ca36493e2bca340d07191d6398a126cb61ee589c4ef4b834a5d074553141cb4539360fe4bc855a25d9225d064cceb4f901242e51d69fbe89b32c72ba69b2386cec394a723c539465092e4054a83053ac4e9939ef2b2d8f711ee9047c356229b092569ca9b19749cc4ba6ea375874bacf70e63ad033dcb68f27a2a4a57ba0d9717)
(br 100
(k 8 14 0x13d7ca8440ca988ab4888a37cb144fc041ec9b909ee3bc7b8eb43be47b91d50b949095a7aa3303a09211cb1124289a9a9ebe426d223992f0d0e64bc06667d0730b665a1cb19389b15272ced4657d230c6435ca5b21a7cb2deea708d19680a74fa26c9d629031d69f0791850680a5d5a464ad2064bc35624043b906c55184fab44fb150108332e5b0d7bc244bc53943219386284298c7550c852e1157c9cb3d18a50c85d6047d8a9d23ea131be4e50cb86aa49f7bb0c2a4a7162a11522c52e83202538a941a8c5888325def2b2d9214f420512a30839894d5a52e3d501918a91129795bdcd650d5b57c8ac0c4790644843506a97cbdd962129ba92ad09d25e4251b142355a2154213a46a9a96be4e57b8c55187d58cc4589471909d2c4fa063afc443f8f22cbe55a15f42be4398fae55084b9314e946f962cf5d717)
(br 80
(k 8 15 0x3ac27e42485de1cc7b20dca7cc8c779154852b5491d48515729f32d09b22a72a8e6e4749ec548ea2a811d2e51368fa26f923b2115e3ddf20c69b4fdca29aaac85de2433b4fc8e662328ac0cef0fd147157783393b192271d456068112e3b86092ef5779151fc974fc84536424f49fc062a4563ef9031a073d8a825dd231c749ec563ee5a09f493872ced467b91507386c8c33c65d6a72329192e75845596af25c91bae423dd0b3ac48dd69cc847a92325dfb2b5484bc9c9fbac4b9d612e7557c8c2a4973a93e57d7148cb61a2bd2144cf7226276421ef1f9698df2c3086ce50107ba0e4696b949392d7bcacb60a52da47271374b6669728c5292e7c92d91bdcd62a47cbdc7cc0d961f28ccf51d2470d22a3a61a4566e8c85693e5c5230d454e596d847ca2a8687ccf472c866e8ca1412e39a063a4b61a4352d72ac5d717)
(k 9 14 0x77a94a9086c2517ab89b42c4fcec53aa67ea322e2c4a384c0c51a0640ceb4f82a5d3270e954bad03958af1de4fa8e02405131caf7152e918a5693313e569caeb35872c9c549caeb749ef4d20203fba55ae51d27ba7e123bc3dd36e52661cdd6405ee9f3e8e93dd4f3b0e5848fa2a43a4f728a7d86750809accb9389589f809adee4ace575c5e468d13d77a427c875a7cf721ae903aa6e7e3cc84fa21a72ba4395ee27ca9395d34d618f9172568ad2e5621373f26eeb74b943de762b4b975a7e122422b5627ba566b109395722c509568ad62909748793a4b186bae2e4acef484f918a86862c446295af5436c22e441bd50d5892723ee929eb5ac2f715a5cac65613e72ae41ad5a5cac5d71721a2628887190ab5f20f7958a33de76c5071399d6ad0f73a65690ae53f091723144f9cab9908eb1ca9b7b83ad3e72ae4a974b0e5a40d2111d1623a4da8381890b1453642b94fc2443475aa5d22a49f90b0c2429f358e9958c5162751729f75c5e3297))))))
(br 97
(br 87
(k 9 16 0x9508fd8d3f28aa4ada4685ac62067ea512a4349d54bac899ee2a59a4a8484fa9f12b5298275a54f30f18a485ea4861a30515808eb22c80b2c6690d42486c8472d2441d1685c052b4d03b96c53216734aa6646294c13ac51053906a9749274a8714042468b2aacb83c845166d34454c1908c195bce328d0e9758e94789f952e91d30b10d7b9d21d642eb62834c2c378d32b1164851121a90c3c4193f197598c3ae0e479d42571945bcd2a97226748e97591919b01458e9434f965ad43cd16658fd1d297137528fd4652ecd1824b92343d27304977e90f808cd49cc119a973ae32959589720e0eb3991bf4838cd4b9d71919b155484bcac3a92a3bc2c83883a6e9f8ab2c65a0e25c918cd8ca0307a69354c8973048392f1979a2c8c88fa5f194de2aeb9094322c4cc2c24e4bcac8b31932c1087d0d2b4ccc63dd213a932eb869272421d665cf62b371964349cbf533231353190b2171f3acb5f2a109523d2e1528c9014ac850d838a7117230a1314468de95a68c550e7e3cc1c67e8f45a5e5655d1512f48c62cde4307659192722328894d2e9508d2763262c849987126453a46ba9c847cad3313e3a923434bc34265d24ab942d877318e921aa5d705)
(br 83
(k 9 13 0x4d8a94665721121649091930d959097db3448d367d9cae907499cc9549ca25490a1ae52a657052468b9352a4649e695908c9256a96689b7489b0f72b0e9435367990d95aa60b3323a8c89e94d90a5454a1acd648435214ba548c90964b365613aa113d435521fd2ac96584f6028ca121ca53612731ca4896e1a9522e29b0972ba44555286b35f7271394c61a7293f9089890550aa4468a154b348299a4aa5c4a952334a6a54f6739584244ec64e61ed2f2da5484a7e4fd52cd7d8668fe9f105a88a10e7314eaa4415214653a84a469565c3c909094364e8789fc860a4151d1f2c9918a926472a4286c15362868bc3d050f93f90d938f94c552c965bdc20d5272886bdc728e52333f54ba427f1954a1acd28887a3b314342430f86a543eca186b3490a1a2863ae94c89ea6286c3c4359a74bec19c5340952a122a3ee22868e574a3443c9f4a93f25ca974846a54a927d9b198b84bcac7293e4aa867f242959ca8d09d4f89d4ac6491921b58831ca87a567b9faa60aeb)
(br 75
(k 9 15 0x1e622ceb8b9177ca842031750b343e5423e58af71f620d164f89b72ba48c861728eb0fb8fbe423ce93ee4e8fb943f5094061e8c93788cacc64251979846a2c8790193bec4260e4651eeb8ba544dd5b4054220317484e521e9984da84396a2719fc360a40445c347ca1aa12027c90172a1a9b7b827e32a108b3ee2f011925448141a0220426b097d9d6459c51e0c68327d430d6690120c11b019aa1a404a190a2c86a429f1324253f49ce227e714d90d4253110d93c0512e574ad47aa1a283194359a10586badee39495dac828e588a324e61a6329a9aa1aa292b3ee5a4d21a27c838ccfdd23252d1c4831ea2a27152523051054667e1479fbec9fcae5ae91064350575bdd8a1d45d2748f9e7050911367a22e1a1474ae8a489eb3f96ba420a86d6d16435d6f7102274e220a3b1dcba3cccacd50834b24f30a4c8c9cc6486c867f0525a0eb219fba48f8f390a46f74d90525a7511172911649413a890a6c484eb0bab8fc25b213a92226ceb64c1c888c98ca1e4350f19319af86d1a69a292286730d14319484ea23e3b2468c90d90cfe0a7b11f82a32232e990bcd2aa911621f2b232eb4f901728e52228c98c8cbcc75c5d2a2333d47475cb44acce8793e2d5ca3952b4d1529aa3241dd7170f643d19459334dbce4214190a228e98c246e584852b963a48c408d32d90d34506428ebcc20c671e6adcfd164fdf648496c25d717748e506956cfd33a8626f2179a2c909caeb7b83ec84629fa4da540fb1945923455197d92150dd69f0ba4851a7e8f3143394642ed05219faa425b61389432433f4d9415491f7eb960ab9)
(k 9 14 0x98a02e587888a550164a9433516394854dad4758eb8284857286a630f468e94356a21a9564aa43a5ca182fb4a84a89ec5e02fb3f8831071927ec9458f922e2731741c649799a425114652ac90e59e99a7487f4abedd612ae51191d645cf52b17878728729cce20e939bee0265c9c869312630172c3c3a4cd869f24144cba5caeb13f3793311950cfd063961e8b5aa3c8390741a461e4549730517254ba40cf1950b366e2469ba84c90a12e62e79173212472f10748c54cdd42cd20206b9ba85524dd075cc16662328094a4488925ea55088ac848a9e5728b07397845ce6a54abec1378a9e51619c8b5487952b2e1e10654890a3b3750887a47433f49ba1e91aa5728b1375aa0a2d4991530591a6dee46474a334d0e99a8e933633170cd86841984818c9350c319749053a4e21ef0d21a3362f1950ad422e8d2d505ae9199c90745e2ab90e220dd219b1941482a351220ab529a82919416428d5c866c35050c63bcfc83a2c82a1af750aa5d69f))))
(br 101
(br 87
(k 8 15 0x8b1415450195957909015355186c3c4a92130952d308d0f2998688d0ee9990c9c8495249dde117672ced311a4cc9c45d5e425121e2866e28632868a72655224f0124ef3282871a691a6e997788d1632831f419a6872124c941265de22c629f49990cdd3f150ad5566e9184665e6f19a54cdec62d64e6991509bc854221c9969d04b57789dc261b070879a7094f9194b4264669d34d9b86353c3c2128098e1ef70a143d2b279585acb422c8321e6f151a64c96b2777a9446642222234c582cacef1a627ad330c848fa76959219190996c36ba4ac69c84ef0d3ae8b15ac367224286a7c91843cf5219bbbe2a22a86c3d234644693f0521a9929d52eb1167588aa46a72428f93989822eaeb1cde2b4150826642ad43491c056a2724b52226f154fcbc4b4c22567280c8c18c87418991333d4f8b580c85a6f9)
(br 90
(k 8 13 0x24f01206498eb51c343c890b4d2651898c850311398c345692d86a02f97b9fc8a893cae324d42c5d687c6429602296328122a43c4199287bae32a98b8939a7157791542495a12e914da393d4e62e3a53d93c660624ee93dc93a1e4b50f7bcc51503cc9ebe379271a7398e9094ed310de69ce4ea4ecf7418749ef4d2a2a6c9c3dcf63dcc74387bae1a40cd344c80a1a8ba8c86bddf28f21a4550d54893c3482cac409f2672b5d61030d0e633aa4455319088d15321435d2434a958a2e1e45ca9202f91432874d87c35eea7)
(k 9 14 0x1ee96a3c519a69f1ee2760a1ef0d6488f27da699121334a3509920998acdc9092f8ac1da63e43dc0c699213e66e87a2dee3e440c2429b75c566e8b1154588b8188acdd46c94389088b8a88745c88a433764c0c8b88364819ddf1791bac45921294cd9b866d34ce2749a9e490a2e2f0f242849111d721a3891c851114a4c84c8f3213ec55099b8908f34517c4e9465148acf4f27d13d3c91151a962ed34fab4458a369869a1e82bad0314226ca369bbcfe1dea322b03080a2d3622aef51b4d0e2328311542646425178c91782bac8a90945e3220d373ae0b030f23f8793e8cd8489bba48a8ae79458831d226b03464f28b8bc3d3eb90752651769864c9cf72330311720e324660a40cef64bac8c9494f48bc65d683893a727ebbe6224eeb41e1ad3438939eec91530f206508f764822e323a4f554c5e1ea508e93b41c5e3245d2b828ef152204952a63317649172328b27a952a61eeb478107178cc0c3cc17e331748c4662ea545c3c828e946454c168243d054c89b466123bc82992a90f2518334df534592d5455b27a96d5d07198bbac4392f2641f6133b9892f47c84cedd62133b26486c16464ed2302f8fa839d898a328ba9bac3ea22a58bb4d3eb109f4add63ac7328c23a66c65d64750d3f61e8b5088ca2c86aa4f710d54947276483f95222290aa51545c3c3f89523516548a1a2ca97b90d0f6a993b255aa7)))
(br 87
(br 90
(k 8 13 0x8f12e8321a80be433602ef12725d4224d72e511a4b8669334b98cf34181f52f433cd2618c1f54e5ca4cb72b1013bce61dd4613f839d50606daaa02ad097305cab949c2c8689ebbce51f2a14650d6988ccd451bbce55cbac24690a2b017c8a30a78ac4ca3aaa809e64c8f909f0749c84b17787130491a66730b160ce458a5dca0f210e43150b14148ac84ce1c53797b4d3e9b090bce324544566ea38086314299868485824f09f9f6427b8388d32174a5c28dde26eef4650b90c55720a18acd5190a1a0a321e71d2471580bbc41a6e8aa462336b27a80a33573cd2e2329f2326f83c843ba2a838630c67142d2e41ca791c359a8b)
(br 102
(k 8 13 0x4c94ea912f0d1014bbbc84a0a3bca5508632a47e9528ca7cef4b9ac235060d641bdc46a9e46234a114e83528a72126b4fc4f926828ad256121b48d1f54e2b5323b4bcac8789748e130b09f8ea421be2a4550710d3be669b874c850d9f884a1b3f958ad85a5e5a11a5920c9088325e7e27e2b4126e25c4fa0e7f098c91920e27e33214343cc4794227d733f4bcae0a14d5c94282a7c0a7014a9335095c3bde60af37436ae970f54050542656f7213071425892b2570146a9e468b)
(k 9 15 0x20c45c3cd308d2d8d64d916234b1142e5212999361e4b141430bdd169f116a928c8c25a8c92182a46a945c1c53849936d31395047d43a85ca136a134dde0f282c1ca720a395355092187a1d162844ccde9b08787ab68b4fc54879ca888a78c8395a75d8484fcf4790d37293ea31418394f218a95d09f236332111aa908aa6cd3268ba27ad33eb960aeb2564f89b728e5242ef3e83a55283054c153e6b1de4f9f419cad9093e6f999053a4ef12b82b954e26c31a0cad0c72b1027491d3f56247c49d0d2b82b944ccd64d490c65d69f848f325495a4274a34830a63a51a14cfa9f22a8092d889ee4b5d22466320e873ce42ad45a5c414f74b8974a88388d20cb98a86b4ba7e420d648dd6d377890a2ad37c825e0b2b1154d882a5e569f107908ad8abe4de3bc21da6f913635a7c18d2e27d0612e63146872d88714282a7cd634c831d27ca429721a877598441482c844b9d683c352a20cad4adf21ac8ea1a9090782a2a9b4f9be6613624e7e8394a185d61d50d4ad2e951074692169be4485054b88325cd64da7e12c509510d4aa2c7990d7291580a6c9584dbbc957989524f2184c644aa1245c3d1a1fa9512b0d11a4a98a2349511ac509baaa327d338c53ac8495a027c9ca87bdd2e4548ece50f2567588ca549ba1d16a70ef43846a6e96c843590ee51fa86a6e96be4c625a6b4a891a1f2f22a9cc4c9ba5b2145ccc2c92b3f52a079d9e3289bf479c55de44df211b2111a3ec551d72d0542c1)))
(br 83
(br 96
(k 8 13 0x3f6321961ab1155339e61ec8b878409f50d8cc844d8f621a1f5ca7b87bdc7790d4652a729273dc87a4e5649c899274a9ef23087729193f50d4ac3cf647487c35d644c9321e97a943f54a9528c3ae6e87a1d16a11e61628b8b9de1153ec05f24052107d98c75ca1eca32467288b87ac61ab521a425110e23f9370d14d8b90f86c652a4451545ce51368c8409564f0d518389370d58bec4844250d4a962fb938a198d2b7b8435023fbed463dc91a427f14629b2187c642564e61a953990d5183ea544b9470d9091d435ef2726621b2193bbcf609521cb186bbc9792a518f522f0d58cfc9092a4356221b1543c3d1613b2661aa32268aa3a2627d908398dea32429786ccd36c9)
(br 92
(k 8 17 0xb53ec2d821d053fb943f5e63f92b39482cfcb6a93dc3c3a466a0a45c18eb7217499c1215062a19e327b669433ee0a1edd33f5485887b66cfdde1f63f61eb121ee904dc75219fc15ca9721e8292139536f7020a8ccfcf6a99d8f720b3f4d84567ea9395f6a32228ca2a4648cced3e465de485ca26b2127a9aba519102a38b82468ca427b9faa40f73f548ce3fa7c90b960aeb22290a1e8e8973695a13f9ac5c9a9e721468ad13e56cf51d142fd2427ea347e9494851b057b87da4c7b518fd10a3f6731903da163a484fa1ed397ea842163a465057e8da56a5d6222a7ba84fb07d3f5422431546c3d0e2349f21c91943829f663246455f6829ec8b89f91bdc88a32535178a92182bac8085145e6e12e5099c9f0c6838c880919426568d0a28ba7c56a022d4a1a69ee464ac7b24c469069f82919455177dcfd9a8b)
(k 9 16 0x4fc464f67b9d69f1d625ceb8cbbc879f61960a243053edea25c1b67e838caa42b52e435213bcfd27220e4213f0545e7f1950a2c25cc6829265885b232eb7788d13f7d90d465d69321e15b3f8aa0a43c20d4675a1f3f8c9511073b24305869ed52074a3250d361e47480c8dee7b20a8683eac4a18cbad3e1c44d62a232593d9264fa840a11647182cfe321f422eeb9c9647186ac4469de48dee07b2ca84719fc048b941554c68284ae334d1d317083a863286c167f2145ad40979fa1e519237bd0c319214ad0d4ac9c486662764eef12710f7bcc61a8a92743cf78890d90aa4f60f9939fc254a9878a92564e7328df612e484a951cfd3626eafc4d2f14a9528c1ed5277b34468cd4f9234844859a513d89521290b34c73f22e7992b0f0514f884c8c2a4a35f3ccf6f71f64ddee435212a61e874582748d22e6225c9fa2cfb210a945c4c4347d3d90d4d916406664350187c142d9f621aa93d90d11b0107d0f65291a59226021ece33f45b343951222d1a4650d232fb40a8c153314044ee62242a949e9b0d3d880a1a8d2a480a1acd45bdd6a1224a91e41a765b072cc472c9ce651bec4fd2e25c3cd2f0f8c8953964e778cd04bb34699fc35527b12e15a8e8811c61a979fa6c528ef2a6629190d2a5ee263192a61e4344351d33633170da1f48cb34f7059fa2d62c9)))
(br 79
(k 8 13 0x80bdc3ec843ae426314a43480c84fa7d84bc86133b1ee4c47d3ac3ca6e4299242405ee519f65247bcc488cf4418bea375c5c90a228ca1a43456a1b099d888cc50d284fb08b20d5a4abae2e1093d9d67da560ab10264fa979084b677097b97124282d6c995493628c4b5155192d4ce0a19c87a1e5ea97db148a8829c6324fc75bde1a456020513ea1b210a33112339c047b9ec98a02fb0f798bad5a3e47b1163edf22c4f73d9f44ee6e8b9eea525e5890d7bbad424051522a8ca1b2f0771f28a99cf3212128ca1ab113f38a1a80c1498a1a80bdd36b5)
(k 9 16 0x132b1116b924258a26b50888ae83b255a22d7219c44e2b07206f75a9fc22dde2655262864c4cf7609194552f0f71323286a030523a80bdd6a8f26696a2a4c84c4fb2120719435621157ca0690a1ac940582394609de4cdca6f1cafb1153f6728091372a2d7287136099609ee26304b5759371dd170b9758b94584ab04458eb8bae67242bdcfe3142328141a26394f9808eb77ad44a9ee49cee40445c4df249ddec14790d21a4b68e264fb64b143e9363acee44d0d4044e51589a02a14593322c3ea029b21aeb77b041835d454fa4b480c548a9333ea2e2e22d173ed524cc456668b22699a6dde5343ee2e3f6273127a4e5314f5413ec55cab943a8c11175c5c88bbc3ec367a254a92128893f86a2dee21a98931849cc3ae2e21a35a5612691169b08d1ed167d90884a32415098f88b45c9dc261a951168489522e1aad08786a85624c443bd488a947a9d40fba4cb60a86a445290e3ae2e4cb24434a31d7217791128c86a22f71332154ab58a0ef4093b23e8c8859f6427545d2aa30fd10e48c352ab16086b45cef1024a89522e8512b2d269173ecba554fa7e89b0f7509628b8e86b1428b45c4ee7a45d3b90bbe0267096c247d22e424247d8181747d9da043dd4a63058cb5f6878ba0c0c71d445de8184f62282bac82bee2e9122247e061f51f778eb3dc1bd16b18b88b23e3ecec84916630d658c5e42ad13b8f9313f48bc75624744593b3ec5475c5e7a0fa870fb412768e881a6c24458b175c5e4213d91d547d20ea4bec7da771f82b957297)))))))))
(br 100
(br 114
(br 91
(k 9 18 0x11d4bc3d9d6f71115493abf13b2d8f73d89f21c8d5da9c8493f4e63a23ac190a6c5193a4b90913ac30e6b54785db0c58982b54d8811b488a745dabe8d538c31ee5da6461afc5d89121911304b216ca31cd62a713950e064e4c15da6cca26442ce6b507b9465bafa9c4b897132a346894ac494a5aa34156a9b388829ee7b42c97a0abb1526092ebf0f64fc7ba06c12d9055da9c305764152e9b3ec345da5e2d430e7e972ed6225b2b2adee17681ac42356aa34d86b2ac7d30d7e08da6cc497c7457e7e5564e1c481306730d1223cd2f46c554ef51222aa3a4c54102c50273244da28cbb469c44e5d7370da46a0c234bba089121e7a6111d43442cf522458b846c850510e4dc3427aa4a14e628d371d4c83da1c939ee5d93a7353839afd2117e43a8a8a875d36428d29a9d121a6cc43989a4e8958d349e764ddd67336cf45193b26cbb8383da8cbf24721a6c361243427e2ea0acb0922ef91d64cc743adf28710d43cbc819d6bf1ea4e63a4e61af713926e8523a86b04c626f392149b9de979f8699d6871d64ba64f3aa8ef13d772127a25f559082ee5f2117648d2f9fcf6a22462ec4fbae2f3d15b4bc3673053ea842ee2e3acbb4d9111c5463dc9b08ecde12a34891d12243c5c5f90e86a3a9ec25422128683dd874d8e94d5547bcc6224d0ab3ae2e23a90bad865f0eb90890bae12ef4e89b13b2f0be3889741bdc9888d38a8cb082e9468326e9b215a842ce72723af724297aec3fa064bd7620d4715146485235dc1c455090d71d9e91d1aca11f6422571d276958bf21445ee97091cbe3a3bd0723b3790bad32c5)
(br 96
(k 8 14 0x2cec314653c84468c35294f1502ed1b6d1f64217e8d8a87baacbf29e3aa107da35462267bb0d1d5594e5345da35150c68b97e26d5653c754225c899eea511d50aecbf03dd4b6d8886326e3aa73ecc45385f8a77bc5c5397f0fa68a78a889a94b122697226ab0953bece89aec939debf96844d36970f72f8bb38a268f14255afc9792f93936a78ebd4255133dd2e12a975887d10f2d12a50c9c3792eef5d8a123c3dd134b9de30d1e25d36b555822d4245d468d03f1ed4255bbd7e1ecb107b7b9fc3d45f9547d17e7bd7d0f3d956254bf1f5762ec9097e97962737dc9c4845fcbce6488bb1ecfaafbbc4852a25295a19213ea6d4f0d)
(br 121
(k 8 12 0x109484f51279e94249d0f7aac48ba2a8884dc84b1097425df3d4a84d8a9828878aa127b2c54207f9ec9d2d44c93c54a0a5a2c6630f7a87b9ec989418a93d848a33de226962aac5582562f0f1f655c9d1e1ee890e24d8a945521a4a5458a26f54b8425157dc9c9e9ea18e630f156f753b0c53888a35124844fd2e14e631c64e25c93c25df3d4a89391b1541446c244ba6c53a944b94e4f612829f54227a58ca42c5de53cc445e5b1328250543157a83bc959388d29a96a8269156c38ba3c282998aa22849418ba1d8abb)
(k 9 13 0x2d41d6b5478eb2a53ec31f6a710d4751e2428aa3a674f8c54350e21a6f3ed4ebb089254c54f8c54386731462a1d76234a91f6c55f91d23a8ad0c4c61a8aaa54e27455c74909219ea541d65a4e89b8ea848f9159e8b5968408e2b511250aae3af512947cb15491725c876988725ca9a3a58a9d370d9ca8c1136991377a2d562748d0bb469649b538a708f5294f2726c23e4e4daad8649cf729c899eea911e34e5ebb0b9d7447cb552bf3e8bb2fc5fb0c389362be8d2ca9c5f8f72b7271649b5584ca1c4bcbf93a9d768917622d7e61854bdd4e157273dcbb34d1e17f131762acbf1729d47311276189b1f54e49cf7478bb4c8a751a5e1a1461f57e27c9712e7b61aa44797e435314389da2ebf4bd3e12e9925a44d0f1751aec26242a7cf910a698b8aaa629d8489723c1fcf71ee979ba158626e4aa264ddeec34caad8b1107b9e90922e4f61295588c516b53086aa50efb42d4625a871094b90d43ac44c91d44d1eb54d83e9ed33136485157da8c4fe7a909627dc9d4e4852f4ec44d361f695348fa424b51f4993da3c899179187d132ef3d84aa94c6971de1f4a5234958b8528faef3d87d1f6950fa7dc848ec14c6a724e848fa5053212b09278a091a9929cc612b3d1630d1f251b162e87276234ef0fac54b9094151718b151361047d62c85f60715092b510e24252ac591a7d7707))))
(br 134
(br 96
(k 9 18 0x266734e45897e51c9c5397e46899c86cb03116698777b93f34c55bdc9e4cc3bbdce62fc65956ef0bf28df628d96559de4e2dc8726cbf1a62ae4eef2662666339899aacfb939dcab450a732c9b2adde425161cc9711e4bb4c53a2e43a2e8a10b6b8a343851a1d3625cd713684a1d1a8b8aab44d85fbbd135093b21d6249c49e5f190f7a6a5f312264383dd7def39538479b423c9b25e929cbbc29ca32fe9a8b9394b55628cef43a2d5af513626e5226d322ac3b9de9b0c32f9de9703bb5cb74d881a1e9b539e64214e5b937031564e51e4db4c3b9ae53a2c779365b8ababa5e261168f0ef45a9c1f48d3b8a745a6c4091a234e29758816e7d4b81f52f4d539ec1f51ecb12e61aadee06955a245b936992263ed4e65a045388d1edae8b51ad443cfb379012fc7d46899a9c9992f4ad3353a8a84c04468aabf127539f4f61763ec9c9b235863dc51b5c3ea5c3e9034da9c1a681b5d3634d2e5f91949d4e136973dc8ca9d07519be7628c65976a714e9b07326e1226cbb3ea343e8bb388a725d36b107725cd7848a7a188d5f8bf29cbb3e9ec659361a691519031eecb0e2778fe4da9cfa11651a357e6f038a5d6a1c49b25d6249c4bd0d4ec3948cb2ec2ece2b12344792e1f67323c972867f40883a5d1ac30fb539a6458d3658d33e49da35466f8b8c32fcbb17e6ba8c534f61467b3787b30cfe1cddea70a36b837cccbb40d0f53a6d3230c9b14361a5c4b8469cd42bf17e4baec57e6691a1e4853348dde27e95b0d538c90f232f7a1841ce6fb0553d42fe9b093984c9ccfa7b0e6cb0f62fd9683aee4ea73184bac445a2e1f536d3162cb196206ef23516bf09b137398791943e061fc3fb2e4ea71366991a12f5164687c9c4bea71953aed0e95)
(br 136
(k 9 14 0xd349d031f2136b73e87b932ab28c7ba4e69a0644e66b74493349c34d3e29d16891466988bb4d3e29cf72be8745cc55a2667ba0634c7b9a68b56cc4588a72de6693be4cb451965588f1f49b5b9273dd033e4975f85491697669034cc2275f9987bcc4cd1ae335569796a2cfb16e698d34b9de2fc99a1c34e6650d1342e5a9745d14819a640d1755569d42dcfa27281aac81add122252e4cc99b4e0e464538e23eaa45dc1d9b0524e7b88729d7649d333dd2e40c1ee6693a8c3daec3e9f60f72713733539869d2064155f26e668b11f5487b2aebe8cbde9a022d52abafccd2717612e459768d17671589372d7c84152f3309761c9c49cf22669796aee0e951564cd27518875d88b9872740d3a152fb13e54ccda60f6a90f91a552ab097a2c5c5f9524493d5152e98a6454956c37b96d44d0711a2ee0f171522dcab26d2e0e29f5db0e5ac5)
(br 101
(k 9 15 0x2ec7c8aba1e46b110ead1018a8c5988952b5162472140462cc53a1ea62cc5ee22abb22a98c0c988ef0f156f7b5a642a4a356890c55074a8a1c3c98c0c485614ac9cf24552340c5694d4ac3d16535052630320e1dc59a29074ac9d3a414f52429515b54d2b4edeb313e5eea720e7ca2a0f99daa62dc872fd23abcb5762c5150a12c65abb28e4e29ca1afc4550545a7c91ac61e0ab2c50e4fc8c3e4b1439154fcec4f8bb2c50f536982c458a3552f53144b52a62be5ef170b1968fe2fca712a7f4e84593e1174347c5d270954ea9e1e12aa724e8faa4235ea62cc4f97bb0c6993648d1626c939e4953f8d32af31454163171de630f12f9892a519632747839a744c92d4daec4c53b030a94789c9dd3ad35b88aa63031613c94d4ec9ca1a72a6c3d4e584348fb2114620d6e286a6a348b538535527d47cc496be5eeb516a47d2b1a723a285d94d69c7c3f94e5351e254c543c9d2b9e89520e2fe9a589cc7cbdc8a9f2a313229b2741d2a2549f62aec5a95a3dc5da1d2ad39d89517e73093a569b0f263030ad16a56d34f67cbdc314f77ca8e8709)
(br 131
(k 9 16 0x2c485adc274952d5f6a716a2d45abed4e7f1525b8b713148505348faa71622a494c659a4860a4a5214a884ca521adb0c2d4348fa9512a1c56acd5389d425872716a4a8ef2a59a2a60a3142a4ea948c69515262c15865bcccf62dc9fb0e16314b52544252a5aac521243052523be7a18a4b52ac32dc4a9dead9087130cb782ccd36970b59fa12a18a7254831be662dc2dd0653ad49516e62a329f0b71ee7e96aa676859154253b2a46288754ccc93a2e16a81254a99fa9df6a30424f6955883e9ed0b568b516a77254a916b0b51882a1215258d6d6a7b051ce56b0b5b807d82ce53a1f4714aac43e9de1bd2aad13f5353911d9f9c4ee1dc389bd2a1c48f77ad536d30a127cef6689707d1c45f4092d34d528f08d54902a71335bbbc778794d94e23c7b3e891c252d38a7d6a3ec34e9a2467a8491d426435b0a994a629689f849c4ef62894a2a93a427907d4788cc5c7d4b89b2c5f73f07d43b4c4f881478b111e51a5e72069d869e7d30cba0a3abdc494a7669a476138cb42cb61968fb9e93b2529d91e51d8499aa890a4e8ca467d9f517a6c252abb)
(br 91
(k 8 12 0xb530c872622fd4e4c56b3b13f3ea5a5f854a3da7291a634c96a66bb918c31f43d9361ec5b28c9bb0ad67f0520611f614c5152d97e2ee469914e2d9561099da5727399052b68097f2727a4060b334b88ac2455ccc55c9d3f519311624a60b3f2629d14e5897f0981851afc808e297131548628fa714052e6b09736895a5d025b7bd0c969ee6995f0f7418a7559fc8b8fa969ee9734d5a4647ca3b5f5547507d58937054e92124305136a32c482889519632d1469090226d629d13a4151e2743ba8d12d35ace42ee5e09761b1477ad642186c52d60a31429e42b55193f10151ccc3d957271323bd6a4154f034e87a8bb8f9f44860a0ee8951ad5a64ac959aca7a02618f553890944989c42f90653a056a7b14e5698a5aaadee0ea8aab42adee29c7151ad6134d)
(k 9 15 0x26ca924e459ee1ee9f54b0c879eea70cd12aa945afc6288d3150e3bd4e21c952fc2554e7911e2467da554f3f93aec439ae2a54e21d273144fe32a737845aa413f3b7b87b6bad5a61af1522c5488b46a9c3da2a98a657e1a698866952a718a54b5e7f2114552487535f23ba7f277d88fa24a11f2b10b129e7e22ca98ab347c8f64f869a7d0b1438bbe556950aa1a5a6388ab34d1e17c9b1124d92b2d4b83d956712faa6aa43da6c8a912224953db4dae274952a4711bcb108b348aa8153ad672a30954d87b92a77843549ec77a2c4aa6cb15389d24e8592d77a5c9fa5a8b9fc8b5589549d0b2be7daa5463dc4d87b51b5c7ba26549428f09da8ce24a8ab4edee12a7ba262e9f0d24d84dccd1345889a42753e8958ba5da628c48ddea71de3ed4645afc7b9ae4d93b4fb4e5e14666a4e7f24e8187151894c0d16870a3185621dec526c4052a699e8b12130166a5c22e2e4a881a2ddebf266146b57da4622c979e4872fca310f3dbde620e6fb2ac8b2667ba468790c4569a8ec2487a6e0209f9a52e9558a9e86ad))))))
(br 122
(br 124
(k 7 12 0x5bd463e2dccb8bcc44b8ab51855a6c55b4d8217e55d54306669cd7e060c67b2eca1aae4f1d06999622d465f9867524eab8582c56aab8e8518a4aac47d2abbabb040b14197e91d5d76cb8bcb42ae720bb8ba348525eb55b88b96b2d2ec97c0cd3658379f64bd16a10ab939435192f50d17015686988faecfb93a542ecd3177270ea8ba8d2b2d10b1d24e0dea33ed274a897d0d0b45ab58315)
(br 129
(k 9 15 0x4f916bf17e14a5ac7672a32829c89794925687418a93f534368bf99a2ea12c450d1614330a2e922c92a14e5f984db41948a33dcd72ea7b90b45afc27e5ed329e62ad07d45e528e83e96a8bca44f9225391a3ec64508fa978a3a1c767e4bc539322c4d33dcfb5d1628fa2ead25f1d988ad08dba97f43262a0cbe2a1ee0f731d24811ee5f9b63a2fd2f8aa6451840c660a0f65f20deeb52561f47bad6324be2aa711d5597717a6adc544a0bde3a26f513de321ef1d0a77bc64f61a67bd04948a78ea448e94394ac54a4bc8b8bf9b8bfa1a5f418a897d748b099294ee2954617f0f3887d234a910ea558dd4458a91b54e0fa46afcb18bd445bb4c5a94e574a0d362e4be3af798b2c09b3ed063e49cb78b849e831717f0fa686d568a710b4b936539f4368a73dcbf28cae28c5a94ef73dd36324648114e51a5469a164e451d052aad8a855a2e525328514e65936b51964d9f429ca1afeba17e6bab46b97e85a4a2c4da045596e24ebf0f655bdd2f539b63ac1)
(k 9 16 0x9f29cc309f35da67d92d33672a30a19c90b94a0242cf74be62ad0a730c7d3d8f7415131a72f2c6764651544d762b52d85adc8983ed4661b5cb78abcc5d93f43cee32cbb938a5304ab7b90f2adae11961b04f34b92703e9277dd3583195382c56ebb4cc29c8b2ed970f15a1cc8323e975bbdd3e1e73f2273312e5396229d9b2715a29d970f15a2d4a70974c9acab1cd6e46423c8b29e9b0f65bdd532b17e518879eebf45833c3c9522a87a2d5628c82aec5189fcf57715040ced435197e58c9c264a3a689710a51a04a6aa4d647556f75b88cd352d14355c742d8a37d893cb4a6a5b195da540b187c748e95b15a1858aa72d8ca2d8211a0ea46cc55262cb448d3e2a460ac491a7eae48e2abb1623057e11e955d8874ec60d0d47271164c54e4149889522cc1428c158d0d1e1633148c58d0c95a46bb1528c9052c6868b4fc3c8c885a1896ac4c3091a6a34479b55208595a5a4745388f55c664f4d4c512262a1c649512d2b956a952919055c669a8ec9d82f76593124e9fcf44a9335199b4d0315565b92f3d3345599aa34081465db06ce9ec9d2b4119628c87a2a8b538a35b8a72a45092729b2380a55768d09722c5d92ea1a567a27e97898ab11625556508a154a5d9ac31528c92794854a94c10ab548a92352a9796ac5e7171130a58bb2c8b94189bcc5f94189b057644c50626c132da634c22d7e44da6ad037941334b14bc5d76f30bb8b8bb89b0666039b04f6a7182bf05aac73d2c5e6609a6ab03ec657e25b17465e6bb0b18e8bb8bb2e4eef)))
(br 130
(br 129
(k 7 10 0x4ea8c90a2a7594acb09d152cd518368f74d274a5658a714e84d556ea10a54e85596a53d0e3a45c3da9e221f49da569fa9c6b93647512063a6a7cfab55b88494f4d2d44de2e438a153a944494a29b3775a7597190bb4f9462743dd362226e9f6589113e7d24288a742d4f645d6d24488a427d4fd34a8a92546862651954521a6c756ec5)
(br 139
(k 8 13 0x41d432a447546b70d34f829d86a934d96152c31869d1772d83a545b94a12f3343c28d2ef74fc4f883a7d7617699619fc30cb19c8cb18707a88b120e65b0e22a913e2eccb58b4d2b3d0a999827f3d549a6bb83808b91cf61e7baa4d36583ea7c10b6b535031d5bc046687d5b8bb838bb34d9625c34d4acb84911256b72724e54acb7b9111864fc1c4793f535114eadc4e842a7d42161a2a732b47b2dd719055a5ceb2ee9a1ac488fabb4f8a309761bac13f334b6a225642bb8388aa5a7ba1e4add68f1464ec3eaa5a624296cec3ecf5769f65821c8f5d8f753551549a45d89754b0c41e5a196a5267070b2849a7159e8519a71514655996a91569710e3f8cb368fabba6a7e22c5)
(k 9 14 0x61b3444d86519f69524618707489622dd433d25ea4a52c505bcb6262de46294cd8ac04668fb29cc3838b530c7d5bc64444cb808cb8c85dc44cb6284bc04758bb3ae02b52661cdee4252d5db156e1ae53c3ceb17ef7186539fc9f8eb4ce22970a729acb7bc64798f7658bb88b152a4e425ca7588fb29cc327461b3543491e694b142756e14f397bc643dd2d5b896c3d9679c043150120262a5e6625c22c9da6a5b013161e30c972ddd71154cac14679aa59a3343ead45aa6cd30eb4cd3a3eadc14e65186a13ed3a14f073cd9a24675b2c5da7ef31769fa9b073eaa60220e1769f5b9f43ad961eea70fb5d424ee41df62243ae6e8b51a7454a0ecd8c8c31f683aec9685dc1e029b1965194e4c8cb41c2e9dd867d861c1c53986f380aa465a0ed3053bdcbb7989d1a66d26eeb658c30d397a7efb83c652a12e5dc450732ca329a09943cbc65932c3b681ee5e9932cfaa9149549763ed4628c25e574d0be3eaed6e22499275091767d888fb1f65b666bb838a334cbb65a7d8b21)))
(br 138
(br 129
(k 8 13 0x8928432cc144c46a8e32b50a38c8cb444da1831946a5488b3426f214c5324bd962451d22e485328d1465f91990d356e5353188b148893790860a541b48d84afccd0d31ac85a2cdb2f0eb32cab5b98a69c8484982254cba08c134e431f14197836adc4ab4e7313aa85f88fa7d9b4327e44ccd339a644d16a110b34d1d9cc84254de50d4e44d16c1a48a1afc19c7b1ac734ccbc1332f3c9a72118aa19a613284adca734ea6889b4a992f6992f858ab4bc8595631afe868b12f28e7e55d5325e5fd0d0b4592f69aa662ad)
(br 124
(k 8 12 0x16796b0444c46d5582a10a926e2234d433d050d37459872d18626cf22149b45cf62247430d2b2d60c0465a5e23c9b25582b52824f5414bc2844b9428127ec6147379fd356e424bb09ba856e4250eeb22e21e6ed36591d046a8df669d345d8bb14a4acce12295a73d88b145a93d8492f10943cdd16273134f42433d6ba2c404d2144549a54e4ecab3edaea39f90144c4d8c52034355cf450d4e44c57d3654cf5ae8b1164f943469365489f62a02a3998bf0a198e7aa742c28e86fb2929eaae4e2dc1a4ce3c97efb2d44eca1aa83fd0454d0e3193e8b9335bc467b092864bd375f850d0f3765a2dd6ad)
(br 139
(k 9 14 0x13e54c041e6519968d4595222d433d09f1123054e6bc845285f2951a8ea8e02b50a941c55986f3508a941c5591624e8f54bce02cd24e5194223582046a3d86f36691111684907b88f3a088d88d7c50a1288a83431675d9562830965c9cd39e8235e6a1d1428e9a50d279ea9428c8f50d2788893aec93aade6cd80a5465946559012833d93851beceb146cb468976985f94669bec69bac5f94e51b2d52196a9146d31ae18c43d419e946aba1c7419687519215395710f31d0d7e8d458fb3ac42a2ccb1d6b70a37d9963346d1312ca125d4588b28c519fd574309512a44c8672276a994b3d88b4d3ead0f32fd424f475c745da8490a5d6e27aa1c74f35589732c4bc845da1cbf10e1fc87a094134a8d5230ca3099d067abb1565186921d76f32829690ecb061d8e9a968a325abb9ec452a1563ed47431f6504fb5dc1c55898aae1e25aab3ed464dd3d2ada647d214c52d25a4252d4acf577111465d88769b2d3ec5)
(k 9 16 0x101071518459372f282a380ad4a094280a546b94d4a5411333183817546d779b144593d7da821f6698084594f131a645cbc3edae53a8e62ad1410c379a84ada4a320f645ab49d9f655a8c50556f380b3426e022fc41e02a70c379a859a19688cf54d62853946154539f687a9d8c5b8989f67b26d4f3f0835b92ed35684489950b3441e82aa887a667daa4b71f70b338eb1d6b71f70b3c87f1566ba5ca39f91f35c6f11ab51aefb0e64da65a6ad0892654625e65c3c4bec6bb1553ec9a9bcccce2632f06b6193628cbf079f8990897d9331110ecb69b153e23a8ca2497c0440489285464c9e6cd13f4cceb9b8d7879f64dcd7405311ae4fdf654d2f9bdb55235e16137399369729a88a5ed769ab5164f55512f1f0a2919a6bcd4efb35c9e91a3ec54946555169ac52aa8f8f3535f642c7dc9e8a47c85952d70a92fc82fbb688fa5c5a9167db5da6ad17e558ab5397630ca714ea32eea62330b4f8ab0bd9ed4e7f16a2ade656a5cbb14e6b9f6a39f939264ad444f345b352b21))))
(br 142
(k 9 15 0x176a1464518a3142bb2ad0b0111181865c1c4852775c45de4cd030b781aadf2207110d390c04a487380a7c4f62217e4f96e55bac9780bbe8a0ab85888a86970c6d781a2e8b242116bf13d84aae22334bf80bbc7793181a428092184845c4455622556870955a2e9f05bccc9ec24c6131404c6b78b949554989439eaaa6926d56f942ab465897569ee4650110f34d5a43cd365a7e2e2ac7d28414f5d988da84ab45398251997198183352f80ab4699770725e58b2c539a65887d2257655c45de32cad44cf711e518a3a199683c5c5095a5183fa8e862b4539ae7bdac848f7459133dd4f5f15a4ce02690f78095a6388aadf2a50a340827e0f21568519ef4d2262acb751ce46996e40cf7659f45195614e632ad820c6b7234a398ab5f228c55b34485328bc1c35e432f80ad4206bf28d3e7784b8bb4fc860e267030992adde4ac9eccc4dd2e839552ed1299112ab4fc862241d110ad998bb32ca35a8cb61d348383dd6f338889fa67212fcf7a698c408f731a6ea18a365a0f1722e4856a3dd962fc4fa8e8613d4dd3b091124293ac388aadf2c5)
(br 102
(k 8 14 0x3bc61838a5577071dead0a0a962e779172429512eef7984aaec254f67d84b9f6955dc84242955dbbe0f3d1d625ceb959273ad03a29172a4618eb9583d94ac32564b55f3ee2ebb3f91729c75afc958fb8b839c5ebebb46818c7b2ad2e879d72b14a839d71754a567a3ac156f74b52a254a512aeba2c5c29d4a75c0e331113e938a193f0f88927798eb2ec3f91af3908bf2ecab27c4ce22798afaee0e9508d79a0eb5146429338892756a962e26675c4461c1c83ad42ad1e51a955213349cf645ab4bf14e45d1e79aedde1762ecc375a5450d2e5f93ead3cc12abb839e656c842fc8f8895a838ab30de6a90a52d45094af35dbbe5a22e90ab4549412ecc38bbcc9392752c468b01)
(k 9 14 0xef22e7783bd8297909f412e714f9de1de9790ab460a0e18283a3e4e35c4da2e77c1cc11aead4b8f31198b89723c9f77c1d76952422dc7bb2c7b8cb51a72891ee51996ad98be4978bb26e0e44de62dccb0974a8a97bbce5609760d5483cc46582ea5de62dc9f569827d20e2a48b7984aa5d82d7908bb1772f16e559a64b9772117655a55de4bc28cea9dc1df30105dc1c69976cb8ba420a58bbcc4cd7612ebb90c1d2a0da48d84228db311a62b5d641d76294ad2ae4f410b712e4faee0f2177857d374bccc6b8954bc3c5d9a6878972ec55986a90975589ba5cd65da7e662ac95196a97bc5c3e87d082848a92ecfb5b4b87daecd383c8458cfa14b638482ecfb2169bbe2249c99c4c3dceb2ed6e2ee0e152f765c5c1a651977176585da54ad4c4659a6568975b9f60f2115a47d1749c9d95f8baee0e4ec429d6519771f0d328d0a5dc5d97090fb5d87d698d314a21d1746aee122be7b0c64fceccb23e9baadee1468515a55a5c184fb518c32adee69aa445d1a4a8fb339a6bb99c45f217690c1c699465db2c2ee7e658bb177218390738a54294eb658bb7984badc4aa42bb8392156bbc5f9762ed2a13e5f9764b9f479b0d5204b9f55227d770790855a5cbb12b2ad2e32c83a55769f23232e622ee0ea98b83d956bf19632d0955b4c3ce9e296120459e97e9f2962ebb77c465ac5))))))))
(br 88
(br 130
(br 117
(k 9 14 0x20695a2e4ad176192b5fc4434e2e90c1c4e8bb96903286425454e54f2b0d33e88d47c5e7acb09f65a06728c32fcbb177072428b91781b2d1a32d360cb5dcf44767b031498e9179ea7c399495db956ea1081a2f3d50c538e32b88895a068b2bc9f65869c860e4ac9f12342a5a4eb956eb9090aee0e1f56e41d9a0aed0ca2a3d972b16e839969f388409524fadc9594523e2e556424ad3723b43818a1c25174fb2c27e7e4fe4307428cb1a634d6e7d20e5396e818d38bcf432ea681c74538a7518a723d9632c3ea3d5232d3ecd9c9032731728620c97336732b88c6429d9a26472a9d334ac4388f8baec95a2ec31524ace251d2b27d4ecd8884653e45d0ebb14317648ccd3f4689729d52c3097106a738894a4257e72a754b360e1225da0429e56a909c97d6a9f18630c9a1868f2fcbe388a1afd4ee55b94309e29d3f3b09f5b94f230f28795e50d391bdee50d395156f2b135879234ae8a2227d2eccd968969ee459c4a92dcd39cc5d970d13e4a89f0674a9ca874d83ea1d521f4e50fab55b88f4348d0e24ad1a9514ea90b94b8714791d11b175384ba3d6ee56191916ab74d495aa4548a74689d5bc34948b795833a0d2b4de330312d4ba2225c9fa19522ba96a4509141a1c751a12e6b1338890991a3a7324697a662d6567b5bb957e1098ca469f16f2b25a22d2d91a5648e1f0d10f94a3219cb795c0c4784ea7d1d4e63243d1a2d56e4e50f54c5d96e9)
(br 131
(k 9 16 0x13ecb1867d832d9b192a31d689ca33466c8c9b246cb1a24dd9a7d939334a965d8e42af2422427b668d16b96e046b44952a6b72121a434e954a6c1c55233642fb6189b0cd26642fb578fb335461f62427b53b341fa8347886cb44a94286c852ec345cfc4d87b21a9b4a82730d3da5d5245c5cc8441c35162e415e45a9d530d6684fc34cd3f4669f6af0834347993e41b355219aa7469fa8b68ccc22c46d5e5a1faaf2322e51a7ea5c689ca17c839fadc43666969fa9f2284792e8b9a272a344793ea90a18b9a223a8ba848eb45cab73f6c60a92352b3311a7eb444366648dfa3ee5ae504aa366611e9512aa90fab796c5d0e19a9727c13295438b94ba34918999984b99c999fa6c68841abd2aa911d5091d689331073f3eade42bb2423ecbb0e29b25a45e72cb868e53ec90b5c4855ecb12e48499c3457e4699c5d0ebb4a825d165dcb45d93a4ac845b8bb8f9ae0e32d7db957203ea657607b3acfc951728d4bc845b85b90e8d4357733232a0bf5a2d3)
(br 145
(k 9 15 0x2fccd21f4305b3dd4e12a72bed5e10d87afd168d0a76197e29caf27da2a926c908954384aa6daebb27a21cd768b4c7b8a96689b3dc26c8b879eea719a548cd4593d4744fce24ca34cd4baada24644da329723272854a14a8a65a2875dbcc424bb335425c8bb18719548c3155509730f19a5cbde564ccbb30c84976a10d34ccc39c88584ae5ca2bc72a3a9712e43aec5da3acd2869b85e52e2555f439aa8b091435552e515ee19d5e6988525c675dc65a2fd0469fa54b957e434bf1e68eb444353d68937152f523a95895345ae3edca7161cfd2e3442a49ebf487458a9559513f4a93dafe1e1fa972ce346ae8707292a674db5d76e90ee3453e20c79a1c9ba7d162fcb53444fc5c11a8b11b17346ae875d89f13e8b11622c41aa53f170b62a46f459dc254ce0fd4a8ee852a4b610a9c949549ed16a78783babc3e8ee27a7d8ba7c8689ec5c7eb450d5da728769b2c1435c89e9fa46bcd1d286e54db467e1fad10d14fb2d5e464f52e4469fa0fb5d51656d17b8d108bcf5ca68ae41f53ecb69850c5ca90a49853d50a7c2049fa0dd220d4950b949f87da2a7a4bc41ba5ca2429946895d153d7eb4576b7)
(br 82
(k 9 15 0x9cb2def170cd889fa5b8a765c0c26b0f10fa1c0d96f50cb40c5bb950a1969b1ae45dca45d96d3041b4c978b87d819cab79c825d1653c0ca1b95fab910f9593343e2e30c8989b8eaedca16e6baec43e5e2de56cb81ba44bd334acf321ecb429334ac40d334ad064cda67d25643d968d0a73d895a0d1e3dd0343d96cd8882de570325f0f14e619174ad6f3374b44619191fb1f4f8bb0fd8fa26a116e4e53d50dfab904fc7d2f4cd76e9728d30cb8fbdc749970f08f1ec9f888c37496f33688a31396b94e7b09f53b2c32ce63d93752447597432dade06196f70f6799d243d968d0cd32d5e7b94e2e52efd18621e773dd96a91425c9a24cd5e7bade562e428e326988f61c4461ba44adee4790f34d3ecb8bddc7499a1fa344a945dd2976196e21cd74ac6b96e44c5bc75d2e5197175d8cb2dda6344f512f68a2e32cb795c65ee1d2d1136d71a2d32ec14e5b97a6e8b8a93f656cb87d6c2eccd9c9ea1a6d75c87b92ed11a29b2a5e622f6105cd0e3a0b6d18ca148ba6e45d7227633395b84f672b91867b8d34fc65fa15e2bc358f6975bb448b9a25484dc75ca1072b578469fa9745b0c23a830b67d5baedd33f)
(k 9 16 0x38b34c32ec232fd6697669a7c21ea96186728c5488b68bf59aa70953461e5d9a619afb34c2d6322e5a739519e640ca32edd2d709d0e24acb6d181919484f55d87d2e44993ed169adc5d9a614ec32ee1a2bcbb33542484f7688a11062c942cd0776692b46466c754ed17e8bb0cd57a84d7345e62bc1527729d5ec31aebb748419360fa831066b9ec9b8195ed134c1ed4221a5b485363a506bb5b9b495847bdd398b86ba34b5818f37a8cd12b72adcf31ca8188527656fd5c913395031f60eaab61c5c619ae2dcfd27549073269fa6b9c57e3f49d235732b74889b34e93f474ccc43de6234cd88ca41c484adcda0e7092e51a43cf3668a0a7b0f7ecada2256869cb390d795a2e8c899c5c6b9f7215c86b9b4a191e23e124ad0f1f7335c9096ba34879f61c51e2528d6bb35a217666ccc90b5e1b1123a475ca908f7959aef310d474469525bcac30cb795a3b1799868a6ca907b22d7e8d87ba426f1d6889bc75ca28488a12d13a4749a30f3de56fdad8b921a54b344ac619724dc75a2434a12e672b70d750ca96189b12ac3335422a46b8cd7dc85ea4a51d485720a966c8450ce31d68bcc47942475094a57226f1d68854b0ccd1374fb4632fd13a468579c494a6c8d11d4dadda21365b96c4abd576434fd07786952b51438689b2a65a7ea5489a2e2145b936758eb948e9095a8d72528eb961a8d61ba67e97)))))
(br 122
(br 96
(k 9 15 0x394293277d84da4e5dcc49fa4f4991c3425cab919f62752787c842764221e8b1ee87a4e5d9f45da561a25cbb1565ac9dde276a72d6071908fa175d818bf779ca1ef173bc5fc0c8b895a2c5f99681256069d8c8ef26c2bde71907535d7e2fccb938f335d365ba744d88fa5ddead908e51027792b197e8a496f2145c1563ac2e9221e9b4ab965b4124e2acb52bb233ed55908ab1ae5da6cb716f1715e4ba4f0b96be47e843a2d5a26c619ae5d936951ae35c43a2ebb4ac349d01c62f575d94ead226254a7919132b49b254a787bf52e4b4850993b9369d1ca1467117d16ad558879ae5da546b9764ac3455916879ae9d0e225dde5052a1cc87a668745ab44588b3a881a2d3a4abf57f3511e0715aa3c9b27897093afd971712ef31333f4de23d865396aab408389fa4da5c25c993d8f749d0365afc1971726686b513a4cd0aab3b88ba3ca714eb50ad1d4854794eab1038ca167eafca193f3cc5f95b43388e57e93f4da5d171d)
(br 124
(k 5 8 0x3ed5a81afc81cbc579762bc10e8d2de2ebb968ad22eab2d606cb)
(br 82
(k 7 12 0x5484bcb5ca7b9334b48bc3de6474af23b3322e72a3af774889894a5e4614f3187b95fac302b50e5bc5ce53be521de9727ce58e887a330323ae52a5d21354c61e8ca1cb715e48d16728e596a5dfabb24e22ef749c4762f031033dd163dd8640c4791d74bde2e838c820d1d8bbdc8b8af77c9c9895794c0d6a282750eb3513e53c0c9a83b9168d8ec5e1ecb)
(br 75
(k 8 14 0x2170305ccfdcac311722efb2168b5f99aad04fd6b231870f9084ec86323bce50ad254b78b846c5e272d0ad4d96e77c8519a082562e17317729debb13f4693f96b0c549decd9484f916bb13f458a1c3ca1cfdcac38ebcc1ca7b23a5ae2e4a6468b1ca43e2efb12981c2d7e11b1d4344fe3af71021d5165486b9e73f4acb44dd2322691cb5ee4b50d09b96c767ee56184d93f8ca2c969369512d27f234d896c8d6e93b9576e913529c993d9194a472a071d2af234590d286a7c0e1627c953948ea824351396a3251c98d3e1e1ca86d5e468b5d891ca54114f196690f21f3f1414652b2b0bb26496a62759a88ccacbb94c344c489a1b3f969291064ad064624695d053187b9586fd)
(k 9 14 0xfb43c41a1efd53b348c8fd3ce1e45b0c8789f256324750f79aec43dca45887a9d5249c748e57ebdc4588b569d2395fb0f5f84f0fd5faa48b2929f2325fbbd761532716a4651646552f711d55a330320626a9945853cd5521dca74fc3d960fd87b9487aa48b072ab4e90ab72bf61e13e7b7b843cf7a1ab47ba1ee923a7b8e54d61efd45afc3bca9939434aca1a568b232a97b89f0b52651e7eaa495ab626517a1a2e1ecb1ca3a4fd54843d967ed1c3ea1cb74f88745aecbf310a71870b26c3f4e933aac2ad3ecb8789b7b8c314356894bdc54c3dd23dc86d5dfabf22ecb4589f1e665a1cd709927d6ab75d87db94619361523a4fd7299d5627d970f0a90c372bf5564dbdc5b9e621e9f2a596196335de72d05faaf1fa7996e3a446bf55232cb710a3ebf53ebb17e17e999787bafcbb748af30c1ca67abaec878a1b95ee436aebf7e87e95e11b5743aede61579a9fb0f65a2ca229d3f49c29d9a61845ab472ba412ae5a0bf57e27c5b1528b65c3c252e5748a0b95fa1d212abf7eb958666bdc2849e132bf5482fc8d3ea1cd74a8874593546443bf4b74faecf723)))))
(br 114
(br 134
(k 8 16 0x93bac97b4c9393197a0efb1d297846cc5830f116618953ad07a884ab050790a632d28a4bd07908c31163a58691a49434bd0798825443a76715dc1cfd3a6132317e6990f618c17d8b7304e95a87e85b92f2374b0c53dfa25d277485396ee975afc26693afc9fa5e468789b7d8ad2565a286652fc27ab51ac14881c646fd84887cbc5a92748d0f46b042bb2343d1afd98ca449dd64c426cad55b044692a12e5dc5c8b989d6bf1d608fa9a5e2e1d66525556c3969330a2ab65b1713b516aad169c445ba222de0e21234532b71332f127a4ba4698a8a6577079181c686c114960ba61f1d)
(br 142
(k 9 13 0x12f27b0713d8b8eb4cadc8388b799fa97897a0e79c8c9791783b4e7a11648d33071234ccbc4cce692bb1fabf0ab9c84c4de45ce5a625d2f1a7395b891aec22cea2ee2ed38384f92f2343de61a73917e4b90f116d39484bc3de629d3726e8555cc5fab91464b891a6c4d94e9710a4693653aad8213626ceb0f651af93222d2b3ac89a4616e7e9b96a5c4b9234288b2bc9715e4bcb45392f3748d1aab61811641b0c9b3a9561b48b50cb4132b75084ca12a79c52f235d894a34fd2bc9a96e257414c5faf708b7ec3c48d2b22dee87a5cadc9c25dfa93aec25c9f2528ba19414d425d864594f434696e30ca793bad7ee92720cb398389779897263113f44b976e955850956af16e1fa74aae7e2ae4e971d2eb9b84dd2efd0711ec994bc1c4695b4b92625d074cadda613e539270e3434bbcc98bf4e9879070e94b9ec4e56e16e5dcc5fa2ec3389fd7cf65ba5dd27512e50cce25dd2ab12e0e2975d8bb5bbcc4b8a1234835da6646d1)
(br 126
(k 8 15 0x107918d352d04aa888d5491cc5564b450509aaa625b8a08611a61355117314bc8d7648d1f12984932b7698459571108f87ac3292b6959f291c2414e714de522ec81a1e8b439233dd57315fab484a3e47c96c4c988954c613235d9413e4878a72268b43cc4919562632343c257ea1045b4d239ca1225d0f0c34b90b2347c91ce49394391c2440d7e698ab878699768704bc24da42aae47319a891c7c69897918388da972145394f5f9e61f3194ae429d2e44ca75584b8978389784c8d7612f2d0712530b4bc8d8626222e530f2622ec5da1c87976ab91c257ee90ab9b898c4c9da0f1f69895a5c558a723d873187907285090bb4395e2aea1cc5094bcd483a8a98d0646d1)
(k 9 16 0x3051b454b4778ef5d8d383cf45196e11abb8385bc1caa177074d662a116e247451869d176595414ba1f3d7982368ab6d060ed12725b845e4687cf5e6117235052d83ae45f87db06da48c4dbecbf20e3ecb3550699df555db44d220f2330422e83a5cb79695525cb791aec839175bb4cbfa28b734c97cd6624b5551764ba9f410fb3ce0f65246698eb7da5f355cab41d6bf5c9a21ec4b9562469794b443d845c5d294b8ab4d5d6bf5688d24f3d1651752eb927a989f62b646bb21e2ecb7918b521e8b2ec46a7a1cd2356a5e52d17987dc85230bb5097224243aed5b4117649d1769cf60e48c1d6b78b93d1d75d8f87311a972ee462ec9d17e8d17f5d4f64f4111a0a79ead48ba62bf938c32fc5dab6473574c244690796845c877d88769c1e7a1332f091d153d4b5770710e4c92d4f62eb7508fb122ab14a22e62849179688bb5c49e0e877daec40d2797855a0693c2686bf56be415553c3c4dc45a1e62ab22e3bd56bb23e988976b835cdc8bcc56ed30918b9f24ad1f75877927959f3091a68b2568fbaeaa23c9f0e24193f090d6558875dc5c3d8e64fa9c968ab21d1a1eda68b98afd5a25655cb47584aa5e5ac315a22e53c3cf713346a2cbb2f96b2ed2b25693d6d2e28222c73aaa34418e32d75afdd23ac93cc5372ba294ebaa8a798c3c21c970e6b74693a47d3112ed720e9ba62b756b4da311))))
(br 126
(br 74
(k 9 16 0x246ab2fc1d646d31f24ae1e4bd2b49d7f112460e984c8d2e0aa545721334bba61323559095f9331a4b9425a73512f34c21d772386884afcd30fb239e8d305d954b9558ad2ed0f2309717ebb898bf8f8bb918b987d448795593834687553a4619765f90f0d91c266a27a2ed27aaafc9ec3e222fcd312e959e643577231d286c3e528d0d348e1a9e8515a3239c8d329e68a133743c8792b4e4bba28c35c94a84c8e6a10765cdc799772321b0f94a84958a3aed118693f48c5f9825dccc48c97558e93ab0c74859d57b8c8c21d5a5db061b099a8bb08b42576872ac579a630d2e41c41cea43c2577551a621d76122bb9984b9d4939eeab6188749c5fa5c23c973a9561c50ebb84c35f32d0bf85a2624e32cbf34e46ef10f2ee46608bf4bcaeaa0875d996a541c4ae1f239e82bc9795b0c6092b87a46cb09795a0ebb7490f4fd0726a41e8b2368d042bcf72ec69977555145dca646196af2ecd38395515e5dc2457d14d328251652bf6092b48d3f182a7256c314e34495b0d2e2fc539869760c470719)
(br 82
(k 7 11 0xf32ec32e070f1033bd0e21d3ed31865d8ef69c64334b732c4baee4610ea727e1e27cef69ab4879764b853c6443b4e0615a5d90ed377ae423287b2c20e32c354841aec94b2c53c6606e919a5d875196879a9192ec21d16cb08745b4e06116cb282bb12e43b4dde48c81b2c2dccb96aec4f90e9eb4df2a1)
(br 66
(k 9 13 0xa1ae47d284e93443e54268a1ad313f749298693968c3c19aa1688d1748ef3e450b467a0f22b4d34251a1770950ca61b2317225ccb539233bd2b8490d618958839cbdcd313ebb177072569ba723cd3b2ee7a9768c648ca062b4668fb1977888c6434cbb4f917238692314e61c6491afd522470d0c313ebb9184f6469f69a85f21762ee0e1e68325e23190b727dee29d16256c34b84b8ec43a2c9f5dc8c1063b1dcad5b8975d919197234fb4da345176878a14b8cb48cbf27e53a131915a50897212811566d5cb4dde4461a42487ce4698d3838bb49d3b24f2b4bc648790f4b8b727c9769c45a20c34b8a15dc8c4387d21d4213f2368b4df35514268868be5962ed033dc779034351621d3e975f895b44619a22ad733f2125d8a7425962a5862eccb68cc61e27c4c5334250ea11134cd0977ae44f91f4bb45a632c848ab21287458cb34c98c253ead1769998625cbb1965da7e12e914e29d9a438bb13ecd9989f2eccd13e87848973e586a12e40d22faec41932c34b92b1ed4e196752653e34ccb11abb43b464735)
(k 9 14 0x5f8bf32cbb27542f924622d566993a206cb22cd30cb48d0ebb46b444ad0f98a122fd03425d214ea925c8492ebb689032ec5550f1572333a5d722fccb30c48d96d110398a462fcc34bae53a43468a1a9708d68a1b236684ca5c5cafcab097348f925a973889f2acda830cb26cda2630f0e64b97645c8c45a132d38a1c9887321e1225d728d56903196f906f2adf2bb176b93a411e875db4443996619722850f34cab68a7427cd155a1e0a755b442ad3e43a8646cd0459eeab4f8ab13e995f88d2fc33516ab5385dc8d0f1162eda2ab1764c606bf43ab4ab351394b62630ca10c177a067d8c8bb25c9faa494a33037491912e1572312e74c3c3eb4ca226f1d43d1350a333968887d3d4321f3f14f5d99650d474fd872d8692346469845afd2f0307d9888b1f632ef17e8c8bf74aa4618bf3ebe441d238c8ab1ee5d916bf25e220bb46c8d2d7cc3425e2632cab9b87b8b79f9ec4ed5e20d770721a4e87b19c8f66a5e321568b2bc2356e1168d43aec8e91d3349a1767b2dcf98689f876b72ed5a97919074650d47c4f96e4390d47d2f6f1399196e5d9f5a6d1a28c3065cc49ad11a2e922644e66335162fdd213ecb087a1d16bf988cb12343aecd325da2ad21e212f9968469dc8788d5da1c66a862fccd3da5e470d9a8cd32c2fccb569d3350cb84a322b665c266a88c345f86697719262bf34cfa24ecb34cbb508609764baad2323a88afc4bb4d5aef0cb2fe1a15ebb508cb2fc2268b43aed5af919632cab45865c8d073355e20f1921257c8d7624698a0d37262cb878b721c5d95a672465b9767d6981dd3f4aeb66713a83306ef4dccd4bb46aa75))))
(br 134
(br 90
(k 9 15 0x2347bb2c25caf46adc545556085f9f5d255d392621c5d74765c3c5b92755d0f48c939ee8bbad9627e469f5d23eccd1a4424af619a666914aaa360e830cb9888d49dd62a48d1c60e1d6cb3a57e3349b4b90925a919f43ea356ebb11e4a902136859dd322dc9b34cf63441f54647932a9136389a660a544c9defa2549912a9b228c120e26ca3609f42ee0f0946b5c1c4479365197c93a1f319795713f28cd36b87d17c715dd84688ee45d560e49d430e347658f70bb3ecfd2d555d242c8b20e41dd6af2dc979c9d4608832ee1251d2b2ee620eb95d544acbb468cb3ac8e8a41cb70eacb3065a15e5bd7c858ea32cfa32e632d04b95f27859a6fb9cbe43acd769835e5a7d9c453bad9a10f9c90f98a665e4acbb143abc3c55e1e2ee4f2312d7bbe420d0f4787b9d50fa18832eec221ea79cbad9611f1711eab0e24a9312cc3c4b94e518954db5d82264eb1b475a7c4b9d6750ab1d63291d14968eb8ca46691173048bbad3f8c83aa5c9f35cbb91c25d33510a389323ad032472712775a630f6587110f8b89b29d56596089190f98a64aaca65e2533f19694a470948460933278385093a49adcd71434fd2775811671a9bae2e32cc155c6423ca726c539366b9c58251d430ef5b65c3e731d)
(br 74
(k 9 13 0x42c8d1f32f24e4ac11a7b96d1c96a4e22c7346d55d7112461ef19049cf6ab96be411a8f4183daa522eb88894a5c46bac2533f4b92729caf28aa1a5dd71912b245094b9af237490b3ec8b11a7d94eeb246265f6af13f6ba2e232909ece92529c94f28f6596a8a713aa5e0ec30d748c5f9a67dbe65e3ac7c9d6fb0af75c643d8a2a5cab3892711f1775cb62235c9390eeb48c4da5dd2087468714da5c425174790e425174bc645092e514aaacb0946c8c4c9524251a12f093889b2a5272350efb12e06bccc9e712151743b4e0ebb24e14e5b22e1e4251769884a1d7629c4263291abc91aec84b4e0e2a48b90f19284478571bd5e4b45dc8d0e8d053c65521f445a1d1abf10e8bb4dd613e43a2e2ee13231ee578f7549772d12d25b398bb4df2cb0a72bcbb388a735d3650d0f3ec50d375517625243a46868bc6435c45d865150943aece20df070fc7b21d372d4b90b4657e0de49b5c35d26bf1ae48a0e3ec17523293da5c426aa8784dcb484d55ae4d5272123ea2f535da1da62bc970a29cd7e26d2e2fd0ead15e1f51e4ed174b8a2c24309f50ebb0e62cb494a53584b5d1ac1)
(k 9 15 0xef32c2fcd33ba445f8af34c8b90eeb48d9683093c450621d961970730460aac2fe3a993b85f982305a64f25ddf552ca0eb74a22bf08f25e2225e0ec34185ba229185f75afc759a687b2d3e0d34f8ab3bc743ed0e1f4fb3467655d95ae850fa15e5952f072dd860d61ae62525d6b712d7c8ef75c44a49d6e95f849e474524f551a284923a4893b45234b4938ef0f98d9422e68d16323ae5aaac45967522208f41c458623c3bcb2bf0e2d7608c148ceb0e634c3c939eec307787a4613ed343dd6d121e0e70fabc2597351d6919a612e5d9a6ef3684696f5512ed36885dcfc5dccc68c9c93c3c94a92d33ec34d3e32d172d025e3a8d9185da2e5b4509722d7e21e8b658ef5d8ef27c8b27288a5da7553a8eb0d14b93f27cd1758d15d8ef42c43a3517231a22ae8610e8b46c3c38bec509264b849adc97688f725d164453ed342853c8d0f1de21d16ab12ed30aba6d2e425ae1f687cc50943aec43e2e1165dc8d0e0e6235170f53b2c1cc8746865a7c48ce68b698eb425debf9aab44e5f6466221c47da9c3eca39ace48c87b879357dcbe7e4b47d8a74b4fb51ce427c9703a9c55630d068f09f42a9e3225c8ba3ca77dc442147b90e838c89cb44a929c9aa7e1ecb758a112e53a5ead17629dd629e1e1768793b2e460b29c4ea971764cd272ed2f23053bacbb2bca3418d1475554b875a7ca308f1c5a2973a8619a284a0c61a2e8487168a5d0b1912725a75b2bee0ecd)))
(br 102
(k 8 12 0x3d9f6a725c68868917239aaac2329f176ef5095a28441c6423e870f6888b27c55e6ad191b2c4744b94b3d8b93e24f290e31d68868a7ab577bcc909de969213bc9bb463b071563ec50dd6ab4593e21f3d1d72d1f61f6a727dd7355c85289f1d6a9a2c5c1168f28aa775c0c23c45a9c45d3eb975cd6324dc8c91aa50eb4689c93eeb8c841c6432e1e8d52cf47d90f8c90f4693743c35e6687bec35cfb1ec8f87c652e27aa1c3c2ed0e2ad2efb1435391e15622cf74b9c6731975cd49b9d611e8325d070a74b93b4183aa3d56eb8cd15a311)
(k 9 15 0x799c52e1c5768b0f3508972ece29f20e3cd82950cb0a32dd4265ce662f9212464b715684cd53e4d55212b2927e759272569784cd62ee9176264975b94349d7e2fd0f13d88b4e062fcd31435f9a66d77810790a6d2ebb32ca2a22d31175d8eb81855c44e93a88d157113a50abf4588188b2161ecb0b71cd031d288a5cea06975c450abf0ab88b4d3e25c4bcdc11ab75d8bb2ac754bc8c32cbbaa9119ac3c4b832a5e8a26c932dc9f15644d1f4dcea9788b4da209f42b2cc1196ad14212eeb2ee321429769893c64d377c1c13742983198b91977bcc8c8ef699e7111235685b9973734c2bd96750cb9b8b732da71750be484a1e798538eb25c47a2d86272f749d9719127235970f8bba4618eb40d9611ec313ecb87887b2c5091aa74591127293b2c4a632e92dc5b9964a441c9dd2a157911222f32b449c3abae32e90e92da6eb74b856a5c9ca2e20d5ecb12eb769b454a1a739107908f3778116d390c1c56e42f39e8b734c69a14999379fa64659de5b89f69ce4698ef1164dd3ed31a70728a99a7f434cd55f2a118219675977178384b98236c5cef79c643ae0e3ad0343d9643de60d74bbcd073893148d379cb456b1d)))))))
(br 82
(br 130
(br 104
(k 9 15 0x20e9723c9f2066990f206e93ccfe11a4263ae94baac999a611e971194db5c8783dc8c2e88ba6c65eea77989721e81b5c728f3396668794346606a774ad43f899aad1613f0935d2e1ae9769899a9c4bb4d0a25c42a2c99b4e0e1ae5391a548a742a2c35e7e42a5de6b91f620c80b36224750f4c8e543c34a7c476122ae1ec574abc22d323a61220e74abc7d9167992309b8e89b91b95d2979f90723c2a5d283abc1ec834049f8893f798f327aa6cac84c75d2979989bbcc9aa569b92b9ec461e10f35c9720d0a25c833dc4494a3e1165d21632f37bb0c4553e22d4e25687a9e066984686d9e91f1e695c669a404b63cc8cc050f53ad4c37b82ea7d012a620d3e54d8cd313e69c248ca0295bdc669a62873554c3d5ecb14326e3a474474b72b4de1208da6c8c4c86d1ac5f2f6ad96dd31d729174749ea3b090d69b8f323ae92d89b2ac8aa562e63a809ec468758ea126ba6cfe66474b18cb4fa7f1513b4ad3e8ec241066b9591f28680c75573357848c47cfb3b4fcf64fc3eb965e8e83ecec3eb2d3f154241f4b920dca8e93f336991748d1f25e5367f19123b391f29b234f84f9accb8b848e9a7b16e7f3d163252a096eba58c9796e7a50519a6cadee394cb0e574a2247e9b2b1a72f27e2232ba188fb9425ebb2b3e88325e8523ee94467a47c88cae9a7b05bbb8396529dd0d2f428914acd7395d235c9ecae224646bc7c88cae9a8d02e9fd564b8245565d32cb634e5e26cab32c525cb2ba6c7606b7)
(br 114
(k 9 15 0x4054627c87d051d0979f94181cd5d24e453a85fa283035b9073f497a3ab70fb1ee0e41d1f5bd05a6b904d9a648dfa814452a23af341c9eac2fd27283d057229c29d1a2144b4fe7ba8c1c4752e53bcc47d2e6b94efd246959418f91723aa0a0c95a5ea79e87ec249923aa7a4add4220d1d1413e9239e9294f5417e93f16f3307d4d94f418ea042661fcb726cf41fcb79e9f499a12fd8f89735cb7918b1a66fd2b653a92b78ea844ac97db4fa20d2ba6c45d235c6ba2ea31064ba2e5392f6bc4435e46e92824fcb59da5e99a2e10f3391c1c97a669581f4c64fcce2a4ce462362eb780aec3cc4889735c6bc4d1fa4bf5114a8975c9431d699c5d1f08ea52979f8af9985bc75d69109babc5da9cb799c45d226a4d895a9c97b5c973d87326a831178aaac9747c441d7239c8af99ba4959338a92b8b8b920c772669c9649b91ade02c3)
(br 129
(k 9 14 0x45b5ca714ea17e845bf4a111a9ad05d225c538959ed16d788ae435dfa748d32ae22c514e1af395187d22a89a325463e8727a4593d46682d70f6a8a9dfa1ae62cac4b8439f57227d8a0f67d538a31edaf3d12e8b9ae1ae7b53c662217c3ec7c4f8f61be5e872821f4f6d72220fa7ecbe2627e7b8ca9dd2bb12b475ee8b919232165ea74d04a15a834e9a286639a883274d39ca6f174f89f22e44cd397a3ebb438590de3d45467b2f4ae1ebb53b2c4fd4394a6625d1913b114265632c5dba45dd363e32cb516cbb1965db4e5e1714a4daa12129107d54834dea61176a136d042334d95a663f6529791544c32e9b1fa0a0497a662749ec2657113d883244a68cb2d952164c5284dabb14e8b96ad746884d3484c549ba569dc644ccc69dc5c8c8bb32e3f412569bc453e212488c25053f4912e314a74887750964488d3245ea4f48d286cb509b43f445e921f67b399f87eb166634e5e524992e4cba1a063ab7)
(br 139
(k 9 16 0x74869b5d46b911e748d751b144b94e5188583aec53b2c699725d99634cc52ec629a6cb14e5d9966317212ec574996ab1062ed2e698c6266e9233392664cd09749634cd439cdc4998977489fd254f50d519cdac42a3e849431ee591ef1f1d25cc244f4d55add031d1a651976146c517251aee22102c5748095a0a232d43aec8e976eb2228ca562063a80bdc5d91f0f6581f67711176809d255d042667bcf52db5949266849ef3d0c588cb67635c84a5b610c55d9ae4ce0218abb35c7f11212e92026b8d325d7618abb35c7f4d0b9404c588933425d2184404c26ba694d26684ba472aba08e90d630d363a815ba3428d72628465430723e1bd8a7da8d763150f1524ebacd32321ad1a29a631ad421427a98e1e3d48c98b4d3784f4fa4ad343ea328769aed964b539034d9739288bb1ac359d634d961ad767506b9c9d2511d6659765db8c8cb089d9c9d225cd320e9a57462cb53727441d362225cd320c69907952e8e90c5369523a6bb1125a4ece40d6c54b9a625ca334d074d2885d9a6531cc832469b9066b40cec32ceb1ea1429734e9abbb8869a7434d3a9bdc469d362220c1767f62a5cd3a098d6e9f1766b84b9573fcd4a9808976287bc6454ae50a12f0131445c3c8cbad1e10a8b08ca7ca942aec26f1942bae0e11e8b02c8ea8b4bccc8494e5249ea0c9ca551e41c8f4fbadd222ca727c9594e152469434d2229d4fbacf7658cb0284ba1aca34d91aec534a48a12e94928dc646eb09bd051a3f92e2ecf741aa56ec3)
(k 9 15 0x8b2221fa74d74f725d5ec506907b986ba8d57b2c2235d2868c9fb39578998e6af222eb53845c3dae27ef326675ba49f95efd4bb0c1d63e9ecfd748cb3f54e3f488cb5aebb1f68a8bb316323142325d50899c5602c30b945a127d8a14b90f53aede609b50b0c29d42bb14647d76b97e8bb47c3f57723748a09376193748e12af10929e46bb2028c8a740646eb34c1dca7409375094380c3d9621e699f64b90f3ed4ebb11e658eb8c8cb23e0274b0c4cd16518fb5d8c3147334bae48493720c976192d12f337db162230cbb2e499a1ec512e628c331666315eef304790a4bbad86465762ed0f62ba425d720a6af628a735c4ea5d865dbf41dd5e2bca77587729e1ecb0a1314cb2c699a0d5e20dee424c3575d64fd7656d0127e20c53b1b0cb91414465a99874a236384b152eb795a7c2ecf61728b3ecb54f8c5a889ca8c2270f3b9eecb3f48cba6821f6c512d7d85d0ba9761ae519266e9888f72ec11348d96af3b8e94b9433cc9932deec3808629725b9767b0b99c9775322a524e9918fb8ca7c5b9762545bc648cba58630c9962a4443e261e6c53a6462d4c38cd445d9072dd723f507629d213ea31865dba462a3cb19379c976b78cd045783eadd77019f830c7d57b2c658eb6190131479932c31d687b2d5e770e94458a13a7b13afd11199919445d65067ee93cd86971416294140480abd96f71ee0fa5aa25762225797333222eb61ade56a9)))))
(br 102
(br 136
(k 8 15 0xd743c61c648c9f6e9035e82ab99896a3283618af7db14878c38ca7c1f665c0493a1ee9578ab1f6af1f661a5d8a3ac56a5c6294f0f4f92715f371d62be4f190af999d6fb13e4f475cd4f22333557a130f17611e79b0cbb2bd062bd562ecc34b8c375cb52b2b10f3ec51c652a11f0f3ec47c646590f47c044cd567dba5863ec972ac9f5683f9768d0955da5c3f847a051a23d86ab62c5c6289eb1453ba61e2ac8b29e330312712741bdd8623c4accb93a0d5e32c50d4e4b8cb3ac9d47b0c4ad96af878eb2129715a4a88f8092b41abdf621c8f2729aa7a7f26e4dd2f090ee53a748b266878774c90147893a0c8724e7765abd56d1)
(br 128
(k 7 11 0x11714393a168b9a277ab42d51e4f893c55a2454ad22b398b9154b45d95f2777b2c43d3349e2ee911612a54c3c7bc66560af65c65a225d3748c4bd771977832d1a77a32bb1d247996c38bd34749e63a5374662e32c51996af20e6589392ea179aec2bd42ad77893b0caf3cc75a4ecb2b5a31d)
(br 126
(k 7 12 0x74c0c4252a315532b18a13232e12ef578ad15281b15573728250895b0cbb177412b4a19e84b9ef2b3bd8a1769f186a974c8c5c46bd044888f35e83494a835e064fd055a4254914d95a929f40d420a195ca43c92240d434910995d058a424a919653c0dd30f05135d763bc489033bd42bb53877a861212e50d3494a54a9618c50afa1a5503176ef0cb61aa68319)
(k 9 13 0x14f0345c22cf76190350d3481945548819b481a55434115e16a61a2e9f1770350cd4939174f9ae2ac6f8788b186f72bc75cfe520ab419a461956751563dd8657ca68a15653bac9d14e1658681a2c65865a0d86f7106afa6858d2ba2a2c22d4f3f0ea25c6f4f8eb4ac95b2d066bbde6ad12327ba1e186a10c540aac479970f8b8879d6ab13745a8a29c9799a4e1fc8b25e7ec324e32cab87abda31d09930caf4a82aec27dbcc99629192324cb1443e0677ab5221122bd2a62a8c2a5124a91762b2c4b8cb50cc58ba062bddeada094113745b2cf30c58389509f5d89761d25e62ec9f22d971715a14e4f9e48ca2d97030eb13756a2d96116ad3cc4dd27a0b2d5e06f25de74919741197195dbbd421193ed863ed5f07091a2c20c8b50c2cfb57ab4879192d5162d4ab26e8326e20e33630512a5072743d5ecb68c5462829c892994665a7dd227cfb2ac4ad0355b2cc21e665941555329523a48cfb09f45d865dd066ae9408319deaf11646576116af2eddf0722e8e8ad15e9f2ee6ae91354f8bb26ec38b8bb77bcc878af29c9f9589aa3af743cbb8b85dc64c5819032bcbb77b2d420d297284ab15a22e3b070288d2838c89f12eab22e7d897918f78cb0c8cabe6a1164dd2ec308b20e328787755abe3ae904ba366a8e90f3ed86f315e558af5a8af918a6c0cf713e107579aa3aaf8c9432873d0afaba873587b2da309))))
(br 142
(br 116
(k 9 14 0x1873f3dc7b9d627e75b0d2e5d8c51ee75b0cbb9ac64759ee0a2c32ee7f2343c5c9823acf74088d14e5c98a814b91312f439c862ccceb9b8f712ec50b1a5d3910b3f7593f197397b89793b0c23d564b853cfd16c18c84643f8ef4355b04c51825393ecb87c5c9c8a74b88b9349b28499a9d8222c7b9fc975c9763ac3f9134313f4b90ac107f3f67250d0a079a1cfd2eb92661f5330e64badc45a9cab60a866e1414cd56c1156156b927e9b4bb0c3045cab7414b8d7149848fab750aee461fcab0772828ba5d561fa1f5369749d4ec187b94272ab578a72acc30772dd56af99848b0c9cabc91a6e6594e8d26630c31a32af9ca849b8af1fc3fa9c465373bb0672ab7584fa460eeab9b811a7755cdc6196f2372cfc3b8773a93a2de6e30cc52de473315e4dc4e632af272e525691a6f0961bad2e10b3fadc1cac3305d6a709b9072b42ccb50abc1636196f19959d6979384ea5c55abc1dd5626c18a753b9ca46aad2ec1085ce52757b2e1ed1)
(br 123
(k 8 14 0xc51fa20d6f2b18a31656f302572d7aa3280a056e9c91979824e96a1e8cbd501a6a728165c5c156f56085c9eaab658b712b26d6e26d4e29d56c114e8bb2e32226c12dc5bae42d5ea3e89ea627d5bb2da70304e5a6b732d422dc5bb0c6992b96b2e6232e0225f2334d8af90f32b6b71e689988a087b98bf44daddea0c64dde69b29ca121e26d6a29c8f558ab44c2d8c6a750bd582284499564db042629726d82f3136a32dd72e5)
(br 137
(k 8 16 0x395191ca8cce44b9ae77a2f2d0c1729074e5a20d13cd5e538f355b043f5aec34586bad4ab51860b94d1217070e56098a1eae561bf4619a2f34b8f939439672f55dcfc4e55e5d92d4b9395a815e4bd05a3111cafd55ccc35c88a5c25cc699629421d45b98cfa28450ad44bae5ca28aa4a823169e88a5c25d725a9770777865abcd72dc8aa22304b79ca5da21cb398bb4c5395a26c7d609962a269a646084fd496baad72fd12e22d4ef372c3c0fe5bbd45392e5bc44fd5584192e0cb23d4f4755c441dc9735d162e4ab53bf6322324db042ed4f2f15625ea735d76fd0ee51d4f53b2e1e45ca7a224fc3dd3e7297176d72dda703)
(k 9 15 0x171508a1949ec62bac81a6cab2b430d16394ef22c7c9ca9b6992748d76314e545dd7070f9618819de7d5d8ef40d731118a49d1922f0f61887c5cef39576f3079caceb5b8af6585dc1c688d1318bb4cadc5dbcccb91857c9cbb084b2dde8b9a2eb40e323cc2b511629634fd3368a5c628d15b996af2223e4ef142e55b9e6bb197035586ba6f1141c2e455a85ca1332a7179ca85f268adc3456e425273e4d157b2da66b0cb57976759de6883ad96ef39475b44538cb57976f39185dcccc315e5d9d6779a3190ef39432d5ed1a6899976a7345e62bc5796e618f95d9e4579165d4cc8c4c9a22bcb775cdd421e6851429916e4d8e53cd4ec12028c9194c4a8c0429d16d1918d11a2eb9b9756a3cc26c31b2c98aed4f030a75c986e50c3459d623596d18788b2d465b44779ca3ada34d1ae395035aa663ac9368ca45b8c515e5ba85f216ea1728bb778af2dda29969cbc5c933394ef263172669c8b932e862dccb2e606222a1b1493b2dde286b972d045c888bbd8b3755832cfb311de45d276593732d82f520642d3e0bb6b9fc9b729414c5deb91378b8cb779f3015a8f311650d6a32e13032069389727d76ef18a35c9f5d88f27d9622c8160c5e320ab32d72810cb8ba7c304cb7a98af90b77a86ba05315cb94465315a98a5cbbda6a3))))
(br 126
(br 105
(k 8 13 0x2b44aaec43ca0c545ca831947e7a172872de5e21cd704396f2f4cc4412e6bb044c50e6baecb73ed0627030508fa4651ec1222c53a84ab0465b15224f860ca44de2a25cc589d049ea27115681ee2697227075dbbc9e896a26d70d74ca12a11ae989f56e1ae956088722621e7a6ba549ea26a15d92927c4ce2ad713d91a5e12e9921e26bb62be41431f9e9119789735c448fa87898a125ead2227d5b93147d2d22699a133516e8f9ae98ca572e5)
(br 135
(k 8 12 0x12eab304578ab53b2c9e87f1cd4e6b92ec30fabb097619762ec9755ae45d9963dd113a8cb2ee9a2e4979ee4a8a6a127acb0879889550aee6a9f09b1ee3dd32ab628af11a8b6588b2bc45b5d7625ca0a629abdc418f742b5d86a90f66289508b74aac2ca634592f4d89ac4c94ba4f6252e955a9d824bc43a644c4f6979f4539ae1f50e8b0e944dae35ce94c54f1f50e4bd4ec15d83a682c11d29f0e994956a765c0c989319aa52113509720bf4174aac4d5293d8a19792f3dce9a0a9d8244c2da9ca4a8229e62f501ee5655d067a11e6bd046bca6929526a9487998ae586e5)
(k 9 15 0x32c95959df3d10374c2c3de621965693362cf657111ae4c6ce40c93b2e7b150c18190349865976950d761976e9315531321645889a5c2dcd685c9c1cd6f0308b6bc558240c40cf94ca12b72bd8a45477c9c7cbdc304b7a094f036588aa228b226395ee29c89b95d2c10f78494ecb1f244cf71be822530b1df411467bbe53225cef3e612c555cdc579ee89844d5ec39c865c247cb0e4e2543e67a97c7d135d91327a7b862aa4bb89ccc4f55e15e95938bb6b8d789872c4deec3062bbcf93de4e5dc25564451f1de7c84a4ab4a9425dbe63e176f988cf4314b988bdc5da660f7959dec51debba0879aa45cb9587134bcb47c9e612af7958a12e4af2adca1ee973bc4ad2ef90ad4ae8225612af1de798f795aad8a2ac74a0c4a942f92e29f0e94bcac44dea25dd23d44bba52a1ee145d2975cb95862269eabd9610ea94ac74850cf4a0942e983a26e514262913988912ce8fa54c50b6a19ebe5772328235c3d9366ba5c579167ba0c6baad864bc20d86e90d7619392a55e18253586e94bcfc578c374c9c2ac8335dd293aec538c530682f7958ab11355d1d2b15ef3146cb07d1be8228c4ba56122554ebb7786bb0495aec1d23a597471965bcacd76088b12e6ba4e6f5dd045c91322674a44d7609272549da8f1324ee95da9e0719)))
(br 122
(br 124
(k 7 10 0x2ee5a4e5f669b042731569b2c65a4e0ef96b063e2347dab44dd962aca1ced832d8a865d04fb1832d8ba8c45d6e455973d09babcbb34d036585693aab1973748c3eb4e731304de72456822be5ac1509154b4cb5a9f649d291965b9832d27272c4c629966096e0fac16bc55a72f)
(br 148
(k 7 11 0x3dc65a5628d2f25f191470b9faa42dc99a7ee93dd865d8ad4bcb769b945065a4fcbb34e2a32e4e44e66ef07f5d8f7658b7053a444aa85e6bb24e7bb2d1a156b71cabb1eecba0899a5af332c99ba4f761c5c1d2ab28d8a5b99616e74aeccba08f73a445d1acb8c874aec5d9061668240b2d6a1965bd045bad5a703)
(k 9 15 0x1230cb9ec3c26f033be3e1d30349cf78b8e93dc748c130ccb7bc5c22c3bb05d30309b60986e587cc41a6c132c579a72f28e1632c7d9972f3de1e2a6a325665bde2f2d096b045b9a6a172897b4e0628c9699628d8a9109596b069216e65c8c3cd7660a541df3396a8c729df2f80c54284d3608b53bd0324e16e6586f5da7e5b175192b14669bbe5e17660cad170c18bc9c5a8bb4586d60c0dd22d4c30c15396b2b020656b5658a760c0c6092d2a646cad97177bc647b85dc3dd22b4659831918249cf765cb52a25a9390112e9f7badc8797635cbb518bb898ab7bb045d85dcf64e11a95879312c2a6c9cb0cb5eecb0c587a4e27d2b197271970f8cba62e2ec559a650cd734cb79b94ec10ab8b87729d3d17660ba61ecb1133dce95b9133dc40ba5961648116a3794e6d0d725c36aaeba6560c645d897b4d6e29c8b0b797b4d961a69514e5b8c2519f4859a6ad60c5606233270c18f8cb30633030c1176cb8b8972ee272d15a2bcbb5b90328cbb10e8b24693abc43b4d962ac44e5abb15669913a48ab34d134bcb24aab58315778bb34c749273bd823a493d353d5bc5c26d830f0b761977010bb4bd5a45c979ef1f5b82ed4226e1e9510e87cbd832d0fb285821723eadc1fdf62b556c1518a12acd39e8c130cb734e5f1572d04568fb26497ab48794657bcc7b95ee962850c4c44e5a8ca8c87a7a43e26f33a5760f250c3c8ca264c61ef31eee96192722ef740c93c8c818af1d461a0d017bc648cb4c4f913232f740853cbc54bde6244c54bde030f658aec644bce9509178c8d3ae9b444cf7559a69d156919a64cd41878ab5062ead22e2ed0f34d2a4dc9745e2697cb58335)))
(br 138
(br 158
(br 136
(k 7 11 0x2ecef0ef31577171038b8bb3ae3e22f0135e663bc99c5e5a0c57cccd039baac45dd645d7625cbb2a63cc9aa8d3eaf62bec458cb5788d1e53e14e3e9aebb31453b2e0611ec332c65a352d176659e62e1568b2bda30f032d3f171970308ba7d96ef568f945c4b9af033bc43b2c5193543a2e9f62821d97033bc32e8232ea7175c92f21c8793e6bd05a2d3)
(k 9 16 0x48cc518a5d9014ccbc27ca32bd8a27c4093f171f7015d83edae9f13f7dc5d86f321e14f0315e879a69f508d31a6ad2870f688abac70f80b2c2351930d2a48cb55c98a25446a32c548861976f321e69b2c2557626abb32cc345a1241ccb2dc9f69c5c5d96e2328b4244fb4d97031e60eb35b4d6e25576e55086998aad1365584bb9455abe461064fc24af8c8d710e7b2acb59ada6b72069393748d161f5234655e2b41f4c29f69b2da21ae852b48ca8c25cab68adc8c9f63cc72ade46bb0af91a1ecb132395173589f45ce521e8ca2cbac380d345a8e5698c320677aed3208ba1b5c43aacd30ab778af34da2c51a6819debb5682b49969aec69c5c18aad6984ce9a7b2b45aa6576ef83840c246b95ad30f2849a7031567584dad48325cab5dbbc568ad2e55612393aed422c24ca84358f24cab4a7932979f5a6e50970fe81aadca1ac394baab578b59ae6b0873d8d72f69b456e3bc8c92377a2c21cdad321e28cd34f91721d764915e93a06778a72be1e3bc8b8085b90f171a7033bd761d65da06a126e8bc3c3456e43a2ed34f97448877abe0210ed35d8af87a64438a19a68b1a69f8b850a1ca750cb734e062ac8b95ed377850abcd368ab597411463442865ebb568809a32310e8b8eb9b8bb22eeb91a84a094391aac10b179c8d768b4d6e202eb143314b77597615b374d55ea114181aac22e9f5089f68b4d96f9))
(br 137
(k 8 11 0x87b2c77bcc879de2aec1818cb304d37c8b516e4cb4c87b2c4a468d05ae72b0477bceba7d10e404bb176d35ba0e202f940d9621f35798910873eaecd707d5d93579bbce51ca1f5ae80be5828d10b8390b5b8d73cccb9a8c31729ab05ca41cf32dc7994122d76c177cb4778c1819162ecef968bb918c113560b944db461e30460b9422cab60be4698d34593955b44878b7819a6cb9b8af28cd11828b08b68b4e16ad)
(br 151
(k 8 14 0x10115b310cb29e63031724053161b940a743a7cf39a8bb7785bbbc77a1c22cc560be44d5766b9e7191355050e1cabb16eeb4fc4aabe9b01919191ae3cd4e2ed0f3112a43c061e8d116758a75d8c143e0635c608c34584893f194dd5f4d0eb2bc65a2e6ead6889badd011825d96f41728a70ad629a2af30c819413455ecb14ebb9a8c1057b047591657ab50e2dd332316e758c126445ab45bbad5f377ca8435c43e625ca033f5483054e27cbb5bcc60632cbb7789d933017c85b304af22da2b516a6096e27cc12dd5a15a8b1f46d5c89962881a77410ef4cc463e1115055aef043ae682e5839414d4ef8c8a916e2ecb943c0cef16e21d76e59888708f5bb5ca2aaa7c93713e871cab735eba7d10e5796e21cb74f9ca2e5af4d05bc2e620fe45d060e1fc9b0fe9313e8b9bab5a2d3)
(k 9 14 0x34cd71ae69ab4578d38387dabde6c511934cfb8381ee4ea711a8779aec08d49d42af9b83bd2757976a1968bb1de68abe4629e1e27cad13e212af43a8441d275795ad169b2c9681cc7f27e87a2d4e54d41579774d21e22ccb5783e9fd772d5088ca4ea724e689f2af7d8cb20e43aec65976459f6af468d723c6b9768769b048091a45cd7568c11114fb143162e47c526a7174cddebb18a459f2778a0b162eab96941207430c181cec1f6833f8c90709f99854ae4c51f2c19fb5c9f88d608a4a549f62c5df64ecb70fab91ae22f114fb14c110b988ef60ab5a60873eaecc509f1bd7660a342b5824c8953148d1724a98b2d10e45ab6823e48d1013151a29a6f21d5b412772d8baac3e8a93bcc18c89f35d720839aa35370d79a8c17ccb602b50fe49d761f29535d822a42be6a96a7e9f62bec8b9f222e7cce5062dcc54f81f50e5bae5ca4dc4c672608c52e6233b6b88ba0eef39445d969f56b4ecea3))))
(br 114
(k 9 14 0x3ccad1f669a8c23e93d04b51f649e82bb83868b0de61434114d9389f1425cd062e94b4d6f3d12757927539235b94d0731d6978ba4f4109ed044b95e14453d0cff4d93bec1064aa5e9b236185bd04505f72729b235dba422ee928d720f749e7b175b87badc1f73d939278bba5863a4174ad27ae92648783c8d175d8c32ec8b976a3176ad093c5c8d61831c9d135dba45091712e5d95f2325f0f5692f0979cc4e5ac19a857b0484adc5b9ee12f0974b0c5b9334260ebb1863dd6e2dca35d93f9b8234c16196ef716ebb919f7170a72147ba5d830fa6c0450845e7aa15b92d12a809432f142b7093c04a19e91721c809765b0711391a2e96883c8d2d3ee0224f074bd1350ab576405861767da172d2264be5aa1292aa92344e6a4be5aad1239a897c2e5b0160be42b57607b7bc04956188d1a23dd5ac11017b899a35d2c3127b39ee40c2a6664ce56c32edd34115a22d1735d761ef0111e9561cb5564c446b447bc041ec7d7b84aeaa953dda21324c4f6f780b0e1e10e7d2dc899332656ead345a711)
(k 9 16 0xbb8b8bb77a8c79996f72265b9461eecb958a37785da8c779eecb3066b01051c2e02f910f0ab56d0665bde2e81937206558aa4e9ee49d5e836894518668bdd039a87999645d82950bb60850d0756d0455a52c151bbc4a8659769f8b8ad24e83b4c56996ab7785d9231740c196d348bbc3ed0f79b46533d13e5090f2b58227ca125687b044f9de68ab68615ec109f509a33d182a31a2f77987d92e9f3045788d4bb45d3358495511730def19206226d33ee664bcf78790f1f6a30fb57ba443d8643e2ef7a6a343dd3e3dda213e3dda2d313efba290f22ed33ecdaad25e898f334d0f465ee9d17658df62c6ef345a634427da7177b92b22e95d0413ed76885da1c9f8bb4c25e56fb9989f1a67d8469dd56d102b48f46a5d566597717054aacbb7488f4a87765cae1e08d559970f09f8bb4d1981cf4618a37d82ed46fb4f9130af2ae4e5d92e95958f7156951562ad2e5d8bb156974a8559f6a332d53411465b8f734d961fc9727a875dd4c4a9eec31ee146cb6987badca34b87da8d769f8b893a8c8baec8994628c8bc4d76970b228e2e28e12d377cb62232c44d7644daec113e418fb46c44264d14266e3de464bdf6ad1f6287235b87dc24d724e84aee0e2069f2ed961ee81b5c20d42bb4c881a4e4de12a115ed1568bb0875dcccf70a3999ee81cdc5d8bb13a97146af99bec4bd178189f2ee66d388cf5f2c5))))))))
(br 97
(br 130
(br 117
(k 9 14 0x142cd14248b1425c9938883508a196f2b48e02b513a19b1921a4555e8d5089712e9d5c81d6328f20e2bd9650a030d5aa2c7b8a12bca76582be329712e53c345088f48c5dd229c971434bae6221392ee533f18b3308d4b94f1709d234c5578bb53c860e9519619674cf465a0f211970d468cd25ca71614451a274b5389234450b0da1886a02669731109d5cb2c3f8974692345d6ae99a822e86a84715aba410b3f90c1c429726693acb8c8909ccb9023e02869cd7e224b94ba74748adcad4251539576022847186ad56e9f0b580899c36222028d1324f92345d094b9c42162eb974921444318b301095a3c7174a02b513e4b93ab95bb9499a562bc9f8387b93a729cc5b1724498d6e0afa2a1f2b27d961ec4cdca73046cad5e9f9177298dd22561ee1b1141c4ae024fb2c46844cce1ab7202488b729c7772a722d4951f68a9f83babca0cfd1ae9219430e54bcac9f92e25ce3070aa1748d4592345d11728a79fba44dd2b256835f92b5389598d3ecb1123e87d72897404e50c69fcad3a2573321a80d1480c848c972505d33f46adcb2404c52868685fbdc5ca5ca73dc4480a22e925e4064658d67959213166e21e95afc95abc9f31a52cb9a90d525193a49ca3229cb794a842769213f072de322dc41c1e1b212868c887a74f79e9434ac559065fcce1a74c450aa9)
(br 93
(k 9 15 0x45557334fc749fb2318a19d122a6adb148947c5c3f47dc865e3f6462a72f4aca89fb2387866a649526c2d8729a2637990d88a34889e674aa495bf66626aa1344a911d72ba67ea709b90a463461e3148798a99888d11324fd36e5748e52568ab45fad711a3459a1ec8d5c87b2658a10147e4226c8fa35a33327a7da273f7984b6569513f5ac3499b448f93f3f93f4db95d22844b52b2b39427e665365655e46d17ea5c3144cd5b31a852e292c5080a34d611a7aa425139a864629a88a3499a7ea713d428809ac7327e7b46a8491a664cd2d8b963959393a67e83548a4cbd334ac4b93f5352229a610bb3d5089ec542a8f3334fd32c52464ad2390a1213f2325c88a9a899992112b4194f4d9fa35a2454971072309726c9974a02b514e23506a972adc29df64b50616f2d09f29d5262cce2e149508289333d28a2149948a36a225e23338693f1fa62823d0a8310d31a5d1b336892f0b9236af232b62dd061a25c92a8d3152f3316e1a26294e4aa3462ae52e2a49b12e5393e85106359524d98a997dcfe4307)
(br 123
(k 8 12 0x27e4452aa92669fa9c4badc2e4a921b331ca4692f43889fa27e4fd4308d5c953374bdade68b054cde7e13e5ba248687d428f354cfc7e88fb45e65ba5e662d487cfc5c8b97e90a4667e97a18a91527291968bf47290168ade469b0c529f0d44872c8dfa4dc4492f3327b3f79aac90a221017996f2199842952899787284f68adcfd919374ccfd13f90bcd5610d9c9ca6b8d74353311246fd45886b945bc852f1163456e395fb233dd6c54d0f97a3e0a94beb721101a1ab71726e8fb4512cb)
(br 135
(k 8 11 0x1ae8b1ae53cac6b94e9b0ab9e89b2ae6e5344f9a2345ca58e2f15a182a59a46b44c50a9808549ed7207155a5d8b4d95c442ad3e9b9155393f08bb5cdc4fd52729a3434bbcc5c8a727a07b4aa8692975486b92eb9728d725c25513a0a931512e53c8da22e49f8f6a1246d10509727b4a9a2d718a35c33917115c8a48ea950ead75094927aa49c5a29795bf44f89ba5617250cd6469f101526464566ea914254b44ce246a1a2c919169f22a8f8b886a2f431532b2871508d3f53a4a9a22dc8d4ecb)
(br 87
(k 8 11 0x9ca032b2dc25ae923eb795a5c27c8b2dc314d14fb2e6f150d19b837cbc90cdd960c590cddf70726e4ba2a91891c860e25c9bc55235591508d80c8c8384fa2e472101453ea12659ad165d5c9b8f34b89120c6f3ce0e2dc2669a3cd1697958629a29bc544e479aa4ee890f311ae9448f33a52a1c4e96291e9755ccc798f34b84f9e6970952d4cd389bc838386d0f3449dc629e618a689ddd21a27147a5d563153933479aa53729c41adc538d14794323dd27996e97958e93cc46a523153e315a2314de79c1df73f)
(k 9 15 0x20efb18a5caac2dc5252948bf4e95cb949592b538839e67ea35723a4fd55b440fd4d9f69d9c826e46e9729e63f4e93ce56a906bad41c56a5ca5435ce95cb943f54ed11e63cce995aa4f60fd3a63ad111374b943a56ad74d86bcac95a6e2a48ea56d138ba454bcd564316a5486717d6e242950b790b44968f390aa52b3d89aa3262a8483c8474846a54d183ae441cf6a97d85c88d7292a6295223a84a35a2e955d8c244d74a8ab689522ac3da86b5136a1ae450e2e50c7b91aa5ca246d1395fa56d6e1523ed6d1d44de65b08d508cd688969dc8d7484a8a166b45fa06bc86321372113e25dae7186c1c2867af3142428714bba56a2863e91a9711ad70f3468714f9af0712e3e89746ba425c9d4f84ad1d48d1a9768bf57229255a6e6741c2849e9f456e430d9c8d10baa17e9394add23a5e69754a2c8ba6e4344694241aa438ae60e41c3a62e455faab4790117280c445088948d52e93f57e2d4888f390a541da7ea921a41eb60eef65551d3ce7ed10a94c8952d4a9748677e85c880ba56a53a543f54ed125a4ea7ea93dcac7e89aa74fd0714fa357220279886d4501a19c4405d28d5a895bf451656e908d74cd412b213bbcd528b1723cd2a1d280ad4b78689d1a4809fa485e6145d2755483cd2a691d4475013cd728d68a6c9587b11f95a3572235a24d48f8085927c918686721238a7d8a1729f2864d9014451a950996689fc74a1c451f46b44346221de3ea9798b523480c3462a5a3cd0146a1a9503d8ee95314ba468913aaa4628914751ad1748c511195a547498aa92461c53ed17eaad2f33))))))
(br 124
(k 9 14 0x9d1eec50bb62c1c909ca4e92ac10629d462a66267b93d1d52afd0f754826dfaf73d53a20e41cf6a93052b2d0af6598217707918c148d3a2428993aaf2ec8985dade42c17a93709b4b95e4f577071ee1064fa3aa6cdd5ecb6283abdc17483aecc62bc8faecf73aa542ee267ba520bb4bc4cf73a8f715e4fa5533237ea84202e54e8952649d12e578677bcdd8a4847ab949d608284959bb14f7658a0a469d24e91b144465693a5a4f6469526655e47132269689ea848eb1646f77eaac07b93c354e57a2204cc9e1aaf8389d31449d2a49d8b079e845d76c51eac115e27c4aa5d770790bec43527578eb6585dcb60e26cf512a4dc04608c58ec1c62862975069b85d80adc4a932cb9087aa1a972dd072428a93521b0b2de72af1ea83aec8396f33898e5404c110196b2deeb510d4056a628c5728e57b886a02b53944ace54b92b18d3a4cb15d639423e5a72a745064e26eab7bb16222a4f50b72a5d62a5eeb56591f23f570958f8c591bdc4353a1d54225655a7495a84a9628ab11e3d8e72b4ac9dfabf)
(br 136
(br 114
(k 7 11 0x4ad5e44d76c509b7b9d2a9242405ee254759314ad2e8d74825e26892a495113448e912f134692ac59686098b2112ee9152306027488510b310ce9762bde6eab0ab608a1bae5612ea912a7baad8a156f7988a6a543ae8698bde030f12e4487118cab2ddd61d6434f70112d3e9414b4ba0e675a0c44ccd1b3114d9b8a6dae5ae95482dd2f2b1ec19d0a1edee57aad8abf)
(k 9 15 0x559273ac27d2e2449f5595341bde321ee892169712b49e322148b49eaaeb5f85fa42eb7d86097e55cb48389720e60abcab2ee4e22497305ee152972fc54a0c93aadd7190c15d8319332b45dd6fb4ac341ae98c3d721531902ad1b352161eb91565f88c9734d4b98295958f72544e92aab0c125d2a255ef1909d9892ebf86895a544ad274189555842bdc954bc64979ee4552b0f68bf411547aaca78b90110ae94f8ab0eb55a74998688fc55371d614f438ac3c57bec43c9a9454d632eb539569d688af21a68a5ceb1d28c8d14b815506e9087a9d1a15506d175cd43eda315548af0539e62a75c3c3acbb538f357bec29dd6bf0f33888cd345ddccc6858f325a7b54a5c7d935a09358c92d4648ca5e9a11f178a92d465d6ab12e5784b52f4d45423e5aeb55a048a8bb3adf64f61e22e3eca1c3da315a0a6420d7e4b88f1dc4788f5da5d561769741d5e4652b40487a327daed4e32c47aac4bbcc2be6e87a653e8d4ab342be4e24e8bd6dee3dd3113e57c561e49c4f95ef713e5d890c555f0f4689f11741d3ebb086a360eaf7d8879ee3dd3ea92bd7e15293abc90aec465139aa1af70a917e90c9d5e5d93545d0d7b86baec90a1af73dd3423c9f5d842a7cada66a97bcc493a6e6b9374f8672be421fc56d3e47aee2f155587b1ae99074a34815587baacbb4ca7c27556334f74c90f424bb4687499a7bd3499a9b445b8f62e88112a7b558a91dc2ecba3ea7d3227499aa8879f6bb1f64c9334dd569f4684f86327d770796c842ae4e7d848ca46b93eab96c349094d96855cf41327723c671ed5741095a687b55cb66619a5f9449916366aae4e152bf11e950832a440a569acd87cac19b6325a7ba7c4291f0f5590f3ed1919a4a847a54cd44d032d5dc5d2ec5))
(br 142
(br 76
(k 9 15 0xcd3d43ac9774b145093a66a2c3a59a2ec90cccf77a84253f74aecf762a7c1d67e9d5156685d92ee962b444f5a26289774b94629ea3de021ef013d425d4321458909eec51d6a11ef014f8c572ad425e7e4855e7b98a26a8aabd9a0e9486667bbd4749a2cd12e758973dd3e12ee968b146283167e971094b90aeb74b95564cceb1ae90a2c4866631445a867e7ba7c3ad8ae55acdc558f5579422856a29c669d29715ea12d441d2e8b097cfd8a5a9de1a22697c34a0a4226d2f2dcfd7bbd43dd2f5bb144b96ee9728234835dadc4d59aa70fd89862bf59a11a5bb95d29709722d9aaf6892f1d290adc0a75d9679cc856e2ee5e25cbb74cfc4856e56ca716b0197ccc65a5e669d2eb040536b59789b3ad6e4c5faf74fc8c8a89a89ab35d27ea2e6624642d2f0d938cb1356698ae93f5ee20274a7ca1927659d30d75afc9e98a7a85fa74cd31497a8455976758bf65ad61a16aa11311e6a135e42f50cb5a8ba25d7f0d4589b865cf59a7ea847e996c526a9797e7b89b32cf390bd42fccd65c353e25f0d0f2a0a42f5156c5728c5394628ab72974729137e9e44f5558ab35a30f)
(br 64
(k 9 15 0x226d116e428f73f489a42f32427ba7ee94bbd47997e3cce9558b73cc91a5a26c7da0ba52ee51ea16e42bd48692d899ee1372d74b952e394af4687bbd43ddea2361a23c851128d74b9556c105f91ee911ed155b3427e7ba5d6e12eb75d87ba34bf216971e641cfd3a52ebb4f89120e3add279a34a6a0e44dfa465d297578f711219b178abcc5d88f75890a349f7b8e506723e8268ccca4a265ccb44b537b5c852ee913efd55b146892e839e623596136759970f09b32e1e938cb7b9d719538f318a4da5d6e25ceb09ac35d6cb5f8f729c7bbf445e1e2fe4e7bb2c728c17a98af355a748a8f7429a215ecb0973aadc89bf53a22ef312342bdc429fa79a2c9ca2aaf27e7b9fa44cadc85e63dd330a73ecfdd2977a9273f49ba463cce9448e93cc8b35127798d17ec54878e95f87b48ceb55a159a4bc3ae5e3ad7e90d3475b2d0722af30a4b344bc4da2fd62a8425ceb5fa5e485139c89ea1b2124e435d6bf2b675bde9a4fc8b2ec8c976335d71719b0d838879ee75c5c2be4e879ee3ddd70d6584788b4e89ea3d561eeb92848f4bc5c23c7d1c4a12e5161eeb931556405769f0a1a5d7262b95e60e589a427bbd46590f898cb7bc34554aac4cf74bae582b5)
(k 9 17 0x122c51364bad45f9d27b92e2dd5ea11825c93a40426d73211970d5aa2c4e8bf5c8b94056a176973ad42284b54e45aa72f71ee75afc7599acb05c98b3f5a848b159b070bf488f750bf4489723d542e9b8862c84cd17e66b2c66a42f30bb62ba450bf4a2284b51eaf30eb65afc315e6f7334fd0bb4b97250ba6829f05d95e4fd2f137e82256e972add212efd32cab2e53a224af1961fa8c95593a3d22ab66b441760bf434baadd22bcbf48850d12ab608d12acbf0eb5fadd3a2fc74aad720f7308e3313cc5cb056ae515e1d6851ccaf5096a608f3304389729d1d279aac5fa84284af658b9285e62d582284cd74c843dd96749830d458eb41cfd3a42eceb838eb74c5c389424ba323dc979b9314861ef3075a861acf73acbba6c5d6e0c590c5475b35961ee284c566a434d1ea3dd21a6975e60f79aa85fa0af50bd47b8ab57b15d34119a4595e5d90d758cd10a0af62c862a66c3ceb6593f43d2f3dc80b34335425ac85e6335fa3347b95e5cbd4242ab2be7e485eec5749453e0a8a8298c3de67ebd44c4e2485e6b529a9782ae62f779b144b8973ad5e25ca6a622bc97a098556e9136558ab1370f86844aadd2c172889bf47593318b3f4bba47299a1d603b99e7ec54baadd3371fa12ee912efd9f8cd3a5d614eeb1d29793c64538c53969a19afd0a7758b2cfd2ee955c8c334e5798e56082adaf137ec3da28d)))
(br 148
(br 70
(k 8 14 0x1c490982b90255e69790ba4839a24845bb45d2c50af508a1839a214ed10975594e57c85d2cd1e61e6cd9f883982b9284c59085bb14bf1423cd8acd8bc5448d159081724aad5e6973dc255e6bb8b85dadc7bb2c8999a3ee42f354bd49189787887a842859a7bcfc4fe323349587cad52fd0e94b85ba5d5e3a5d615e771d657adc7e9d2970f73ad7e3ad07578e94bd1cea2a47f22c74bacf716e7589583abd063dc42a2abf0eb5b95ec54888b0e94bcccf76b8c12dc153235b9ad131fa13238abc97838af25d82955d853a54f712ac1045afd3235d832f0a9305ee4abf61f0d21a3adf61d6955a9213dc3d552435d6bf5b85abd489b14d179821f3186afc957e8899ef0d1ee55b444355e95608991369709b344953152eab29c60abc2664e1ee1467ef50fa4fdeb214bad5d2e5)
(k 9 15 0x3ed19176244bb7dabc5d85dc1d2ea104ba84918d78791943d2f2b4abf47b95e3cc85254931e67ea9d2e25cf70f34ba5572106f712b4badccb12e7dbcc79a1552f50d11224b4fa7d956e9608f5548bb3dc9e9ee9730455a5ae91d64b52eb721efd5cb944852e579175b9e61e6af25dea728972ecab0eb4a92eaf74838abcb71d693a1ecb8688ca1f2b176578a14ac344ba464f61ee57eb1445c3ccb7304fb218a860ae5ca1ee9fcf4729e72d1ef4d7a8b71c48316ea132d13196f729a48ceb65afc304eb658d712ebb83a561ab50d1176579d63cd2e95558b0b14f512e20d0f65c356a0677e9e6c51eacb54865aa4c521efd12e759dc23ccb578eb42d2e1fa975dc9d42cd17245d213e8b9464e996841e5a9525ae96284aae40e274a5d2aa10f7a6913484b732e5aa97a8b9254b51e6609f4628b95b98274cb5ca2fc9516e2fd96a90bb16f2144cbf6288f2bc974aa8412e712de427b94d142cb5f89b1c4a174ad61a394c112e60956950973b88f2ecaf25c5d92f2b4aa844a84aaac7a92a971eaa17b8658f6950f69113395a5c8ca1a0e26798a2d7ea97e89732c869d26885fbf4749156598c3b92ec54aaac32e1a74ad4122972fc6299dfa798af122bf65aa59a7502fd53156288ba6aa131445d422a58a2aca168c54508775597e1dd6ae9668f71ee1ef17a69b48b9527d0a18b8c590b35ea48c6bc3c918c587887cad7ea97e9270c65bbac22d0625c9fbae5629d071d2b75d93f6bc8c5f84260e60aec0cb075dabd2afb0c53f57e284d1669210a73d9d6a108f50b052b0f868f73a43e94e435530f0af2a67a2561afb21a3d4c5254e97eaac1d34d4a8c186ad5ca99))
(br 154
(br 76
(k 9 16 0x25d3f09242e5212cd0c190bd43de26fd079cfe261fa9f32e7a29c5793ea1314d166c5415e4bc2457c559a12e75c2484b347ba4e848f390b94f5455573707b99ad17e86288366aa4a77485dbd4e515ecb18a72a1a2ec90a7d9ae921a7489f4a857a5453b35a2fd5584b9aea90c519a74b452e6baac3d6026b886cbd76a70955d9ca25602af1a24548ac065e22c55bdc66badd265a7d1a3145d921579eef515e2557629c974fbf44b857b44ce4bc6725c33abd761ac731fa674fb35432324245e2a7495e08d3d4cd3952e978d13d445d2ecd79c8466c567e454524958ab344061b2f057c259ae993866ba5d6fb0f54e8d7868d7285fa4bc7a897bd5ca3cd2f62d04345fa2bc9f1a2a7978f5316428d18a27d13485eaa12e8cb23432e1ac518a80b9465bd427d42fd7b83454ee5098a9e5e60bd450bf4f21830d1426b8d284bf41ed4228582f54a8791154a84fc558a7ad0462c8429caf4a8632165599c734fa84508af4be2a23d0d7eb459b0f022d3f0f7aa2a202af8685093b0d1eef50a1849ea86b359622caf1aef73147589f8489f90b35d21d3410f754cc44a91625d3ea17eafc2fc972ec9f0972eedae51762ae79a5e7e57b35d231425d4265cf53113e20c909c5ca45ca11f6117579bc859ae98492142466a1226d3ea121e4fcc47989bcbd3ec58a8c1112919d6e9095469314267b158089509caa30f4a99a2a30f5f9eecb0f798893afcf780cbc4cd3f49c50a030991ba61ab5)
(br 64
(k 9 15 0x25c29d3a5489b2ec4bcad430f13a54897509d486a568a8f79690f44d15a085312e53d0c419ca5d9ec29d426791aac1ca975c8fb465523f46bbd45db35422e45f9193352ea91eaa13a8234bf549428b19afb066aa4b94585c8b92a5ea669cb3f7da5c53952eb8b8968b991bf43ac975cb946b95e2a5ee2e52ef508d9084bbd65ac50f73d84f8ea5da552e75b3556e91010c668c65ee09d53cae1e1ee3de1ef5212cd448f53f4cd203270a75589f22e2f0f9185fa74c521acd08f86ad5d6cb11a1ef0d3a474c248b89557bd4b94b8b91ee4ac356a21e5dc3499bd4235a27a972fd0e57ac8486bdc4b4fd72ba556c11fa19aa12e61243c57bedea464394f553c3c87cfcf6314e511357a7e87bd42bdea84b35121723a612e521e89bf48ba1e4fe421f73f465d289bd428455976959f695849fa45d0f7ab352e172e5172fd0e944d2e4851355bd5822e45cb944494213e8d5cad44fa5e89b144b94e6b93d8ba5445d4211f1762b362af3)
(k 9 15 0x21ea134448ea2989a2690712865aa08710f6a112ed18798c4c4e22a5a21ae7b97e7b509d42e4e222d420cd4bc8da2246d13483da849186789b4682ab13e3dcaf3ac93cac9f21a27e6290c3ce249d0f3dc93931879eefd09f22d1787c55421133dd2387bf5a224e879ee69087bdd52f52d51580b2c50a4268a0216ae5404d134880c4d190eb4c4e268a026921a3463221a8ca42b513ecd49cd34d3181c52e25cf73ad3eb528480a4246682a93a853c9cf7172549428b172958a39cb3f7da5c47952538b53353eeb8b83db5c6bcccaf27e2a68227ca944bdca0872b1662254d235c9f4c46289fa3c84e22d6023f4cd39484b153368a5ca393e243473884bb14cd6892172a02eb55ba45c92a1ae958a884abc55b45fa063579570112ad71174aaee1a26d011d2af101449216896d74aadcac124284854976f5242cd449193ec53c3cf6394fd242f51a2cd4b9018a85ca5c4aabd824249b9f72124e7b8f51eefd87cc4728d17e8e91fad166a5c8094290c542562a7e9cac11c845d137ad8498889bd67e5d1ee3d52e9887d9571744e7ee921e262a989bf458d3e35e5e89833a859a90c548a9fa72b06820b93a64231662809b4578af398b5938955d89f66a24748b94ce42729137e8544e2e95a84a9c4d166a5c4a89f628952e64280c54688d172b04d2f3)))
(br 160
(k 9 16 0x2e49512b20e89bce42e91d30109579909055bdd3f2112a0ab4ba7e432d74b1468a2e18a5352b097990948454a2e4acf390cb5d2cd16e79845a1e2ad3ecb176aaadcc119af39085dadc5d8955aa4213ec52550166bcc50e1ecb3062f15266878bb1eecb05d99a1e898808ab1965db162a9f25d9a4b5154abcc1e697999eee98b82ebcc4ba2e19b3f27e9779ba642f522a8b875afcf717e7bbd42fe2a90b14d1a690945468c85e60ab68c85824b48bc042db174b8b52bcab29cff21097558973ad5e4056b0974b9422715988879af158c9d24a836a844b94266bd4748a2aacf332aa4334a99fa464b84babd82959590f1274acbb2acf332893ba4cd3dcea2a4bb25d2b1968829e630f72bf44f97610697256122174518b096692318a534b74bcf36885a9cd272ec9774c844f58a4852a3acbb25c5d94d93ad5d3097290f1ee3de0317246e50bb32c4fcbd8a5bc85ea12b0b03c97f3112b0995c3c688f395c4c43d0995955254c568874c25cb237e8c505fad48797693a5432e1e204955db167a18a284959e9337abcd9b1712725cb744c9fcbd8a48d2715e93b2d2f66b4497b941273cd9b494a942689ea2ece525e65a0e9f62c862a99)
(k 9 16 0x27c8f21a95a62fd0fd7b87ba42c5749151d3214259a1217298af73361e971ca6686698a515d8e93355efb1d231472c847a9ca62bdce918a68b34a2344c518b21254e9242cdaaaac8690d454f515186a42c528862c842de424ba4f0daaafc879a24cd0f21ef77a8e580a1235ce514ebb4049392716e80aee5e6b18280a54e925e4abec9792b0f12243e6280afe1a3045fa5f018a845c550d22a3a59a2ed8a0d7013141a26b5bc34e972c8c2ecd16698a14f2f72bec2561a255ca62c3e428d0bb21e679086893e8fc5490c259a43c8ab45fa19a4ac3c8ac5dea13eeb22c971ea455274aabc25eb7359d22bca74aaec20e5391ebb24e84abd2afb25e23caf29d2b0f1d64b89512e7557916bf86a843de2e1f6cd18a17693bedd2e59081f72174b961227b170b75554227c7d99d8b218a875a4e9f976e91514264e49e4220e9f35e46305511af214261e950af4a8b741898a4f0f65afe1ab5))))))))
(br 91
(br 130
(br 104
(br 70
(k 8 13 0x13626e3a5ca1242484cac5caac9b4482d84f3d901359f43d838d0d563ccaaa872b474d6b92023f4e98e94379a6e7e9725e91a56264919cc9b25e9d9f64248e124247e8838395447cce22f512aa128999899036d3506912424069a9b0a927cba3cd327d9faec8fa4684886cee42264729178084f5daa425d72ab27e662447d2e67ed308bc051227c404d7174b8809ac465227b2329b9f8a1c046b1ec279ca2153f80a6e46121a6a0c2d945534e72318a3f471264c53e92229a6b5ca5e56f707d2e65623c959f49b2561ef2ba2a124ae3a8911d97a661f491122e50fa48bde567ba6883126466765b1062528ed0d72ab083488fabb0719482792e71536563f42e686711234d8e9ec94a328ea6e7f03)
(k 9 16 0x4ed23176aaccc4f5432b276456660fa979591991a7c4ae064adee545760fa35a65a72f09b8e91d48841a7c27c7b9fa5cfa4289e9745161a751414b9f55202449b4bcfcbb40e3b4923a7ed04476124bc40cda4bc76a223e6d07336c744b9f68281149505093687ed250a504fa5150895a3e6d1fa7d0d6699772f07f3e92e4d85d2027d5da7c26e2a26e065247d13f53a926d5d8b1a7e6b4bc7532e50af4f8bb4748ea0d362bcbb5592b06b3ea7c26ceb1d4b8f327a505fa551237ec242bc977ec754225d2f12e9f1155d92f1d4c89b149505faa12329494d3f6823a4fd8ea5c3dc8aabd063a49ebf52e8120623a835d89f4752e9948b14424849769a4a52113f4d13e978a345868849b427c9b35e128522a2a8399ee125d10a28491a7caa1cc9f84a067a24c9b0bb41136404e54b85367e97408f727e972ecd7246908e2e5278a12e9ec9f9234d899a433f3dc978a697676d33d88aa425f405769f3e90705b3ecfc23c3da7c97409c4a08559773f40d3326e25c6d1f67b0940d341eca6aed3e454a6c0d331a65592b56d012bc7d2dcfd1e40d3f499763ab5))
(br 79
(k 9 13 0x3d4eb5f9a68512221a552bd127485dc5dea8d091aec81a0d961fa729eccb3ad7e27ef540480baccb202bb699f41eccb212bb4289721242bac2027d4b94940646bb728eb1d657b2c212405494c9ae46bb46a845f89712e7b3acfa1334b9ac9b206cb13335bad1ab9040646f71723ea5d7e085ad88580b4cf62126b21a748fa292e9849cc6313243519267013eb4dd6246132635fbac4f50d47cfad365a744cc3ebdcf64f5193942a8e9404e72b2c2a8a030d7581cd3b38c350124635e7ef50a240a02434b090b3fad9f49fa0286bada634cada6c8ba1a72a84398512425d3e91e0fb234dc042a2512344fcfa8191a9d76b50d64d97e5a83d936f713f4195d90abc90a8cc2277212672b39888a42a32be2a4cc86a433b2427ba6626e38a443d8d6419f4a0a663f612b99fcad2e20c20e77092d49b96a9b32e062433f109358a4c25425ac8c11291a4823f3323f3b90a7e7d2fa5d76c5)
(br 114
(k 8 13 0x428e27d256a703dc44fa44475afd4ea92c22a2832a29ca9cb214e599084e9ec99bace2b5041d056a2069714e849235496aeb5fba4428bb14e594688d34cfa283171f53a25ceb4843e91b171363ec8d6b011038a8f63dc8ec0d2e475212428e96499a1509758b69b44cd2b47d02229f491cbc5142932b26c24e614184a0ca7404fa7b27a95881266b64f4a0a9b2b0da9953836a66931d21290896a471729b3314f218689929d09a488bd36028d5da841d71747d3a1ad070ba971022e88aeb3e83eb4c3ebae5e26c5593640c550725e3a13650a14a6a864ad3d50d0a4ec242e93aa713a759464b941699f4f6b9)
(br 84
(k 8 11 0x256eb80d14799f4538fab90e63a53d2a8fab51a6176a7202994285fcad014e92b4044351216d1e3eaed6b2f0a12754e40d2b4fc5947c853e8869cc8090186954868daf507bb2e562057616485809f56a7b27e8b87ebdceb14d7b9d6cb9592306b97c84515d72b13369897535237bc5c1f69b3f808f7798a110d44a1caf0a7509118693f45c75cae025521a45ca750a449f92da6bd44ad3f2d88cd052121b11223012c87b44c86b2e3e48d3f799f5768d)
(k 9 15 0x16d1766bcf5427a8cb1464baecfab51ee7592b4b850932551f4915db1439a724e67e839d61f52e9d196759335d8cb22aab3acbbb592d4ac99a2b0135c88aee76315011567b85975cacd70a725cfa628731f542bba0a3412ef79584bba539273712736b1ee69d3556658af9574d13d508fab50832ac48a5e9ac55d919196a13a425cb2c575c740fabb46869cbc53a349ca7e25ceb34e671d4e89fa671d07b8972ee67514863a99629334fc3ecf42434d959ae80a34808a36b87d5dcbc5366621417e9abb9fa731d5a8a34fc4e56ad309cad5a7331015a92b4051a2d4a1a66732669fa15398ebacef0d1562649d65869a74c51a6b53d88c8d38e884a74b5959ee7e2564bccb8ea749590d8ead48b890a7499958a19c4509225ad34998eb15d6314b516a4e92b2ee5e31465976b51569d8e91d35d2b0cebb4689d2d45da349989d95c752e4249d0fac507d419ae1a67d5dad4f74d13a978d715641cacbb4685f1767d26cb91360bf4d4e576898e84ec24a71726293a7d1ae0bebb3ead4f73f0d707d5da851a1767d5a88d4bca1a7f1d62c549c8c52d43ea7446c265621ab525ec55d94d27486a7ab50b5a6932c58ebad0222e4c9ee84a1414e555d90929d228d12b475969f92b4742230995b2dd69d04e9ecfa2462e11148a3612c505dcbec24f4d713b39ab9614e51d35e860fa44c7484a849ba5697d844bd3386a3321a682ccac7ac7423f4d4fdea509d2831367a8fabba0ad4db03)))))
(br 124
(br 90
(k 8 14 0x20315474818b6698e5474ad9bca48aa5a4c5a634d0323aeb9b8f515a80c551d4c8f54b4d31423ad0349cde525d1ca3065a534998e850b4c699772d3966240c8e9ca1a49b96aed5a22e7d3948ba5f1d4b60234cbb32c1ed4269976265965d7a841b9497bd4aa931ae92f8ec8c4555a5b5ca8ecdd8b210405969fc555e156af9989fab460bd51d818691239cbd5761f480a72f52730d13250c75a71304cc74e5508992ac5596602404a13d42634d4485d50cb5761568bc04404831f616405d6a16989f39429aab0b2eb8e9294752172cdd8aa312398a024061a262d38e854b2e5af70c694927a688ea1b4d0b6f723b03958ad264569064dcef20cfb4d858833dc50932d36588ad344ae1a2b62a113438e881a698c6294329080cbd4312f378ea65d6bf)
(br 98
(k 8 13 0xa69126d24e8987bc2656fd12772a749990e3c8991164289ab4396624f51534927265ea2568327aef84a349e8eb8e8eb8b89ec5c7ea1c8ea7a45848af1cc39c2c99a069b688a319687109959962130349e16730a381a6c4be3a475caeb4c872cc51d27b090a69447ea1d423f440c75124acd7222a6c74e54698440e2651a6411d4bccc95c0e26d155cdc3ad0a0e3094e87eaecf74c8394e72710928abc7ea3af723a2655a4249972bac9087f1ce5e45cd127e999eaed423947f1568489b3eabc728851fc7956bac8ebdc44eae2673d1a3458384fa665ebb469071a2988fafd0bb83c85131137ebdd2f230f73ad2724e7bc7e823dc9711aa38b895c9cf70ab9bc0c18250c7446b94ada1bae1213e95a5c4fa8c4de3a56bad32bf)
(k 9 15 0x51976a114268a1c509a2ab1a29918242491a644d8a72c99542246992465da1c89aada34521a1329b1331f50c5447d154bc9fc4da210e2ecf74cb4646455132268493d10e89d553210f2310f136892f2b665c8d1d217133ea85a685112508a2c8c4064e7b9d6bf0593ae2e28431a2e289f50ad386a748188ec0d7e27f234b576688d147484909212ab8e9fa3f5a32342884bac4ca12af196d12124bcb468821da2af2ecba0e665abcbb4c9211b45da7ad14b89f46c8c1a4995d87944d213189b8bb91cf5a2ab0488e6cb818a0a6491a6f0975afe2aad0c14b927093c75328bcdc4ed052d27296aed422ec50982569141833781976a72062ed2735946995584eaac549326091d4e95b2713a56894a66162b597035f835d0f4f127a68d727e5e49d2112f4fc56c222b0b32cfa44d1d2630b4e84bd43151431342a65a6f508491a485014cc8c4c89990aad5a22f2d10a46a1208b3d8b9014bd3d4cc8d42234f511d9192f23b219b8439f51796a85824f4f525e45e7a7d2024c445e7a90c04fa9d23a214fa48c80c851d22a0d73d8ea1532215010b21147342cf62e4842ee6693cf612a16981ae2e7a93147cfaa91d67a87b94593c5e029d11d4554e47c46d862e3ac559d74d3f612a108bcace645dee1373caae06242a72470975ab57ee5)))
(br 142
(br 76
(k 9 14 0x2ec6b9076285dbbccb50c8431506315de80a8c2edde81c4c62996f70f55a8f3628ad23ea1bd606176ad0ad22576b51d6c5778f524225e7a7bb144bba5ca08fc54fe455764fd2ead0e95d92ec52569e9d2e568aac3ad8a3adde1464b8e975b15ca2bc3c8c5395d297688ad3d49392e75b144b8977ea2a25d8ad104ccd7216092e305460e6c53a5d6e5508eb27c51bbc65c8449c973ad8ae55acdc284796296a2bceb3b874a5c4dbdccb0e92428d2858a4056abb4f897badde2ecf53a490a921d74929279292e95da84484e94b87d7b9214bce9525764bc9ba92e975b15ca1d2972ec20c5da5e7e25d5ead0795d92144ce94bb144b9491d2835db95a32312b4b90d939ee0c5428b531612ef06296a77939434cd0b0d7588aab4b53d42d4c52d8a329a98a0e1643489558ab18dd60c6eb65d5606bf1015a8eb15a7ac853e26244dfaa119644d4936ab43064e9fa5ef58189e8a4cbd3d35946a1728aa93d4bd138a9138fab49ba7a97b95a2d3)
(br 64
(k 9 15 0x538faa110ab934434e9e8b94e25c33a9d7229c81a2e5f9a67d60bd47a8972ac55afca7749a24b45192ebf29ab39ae50496a82a32fe8674aac55b4d721a65d9b4973ac9ba1a177417484dcdaab9ec249c8e9a08c628cbf176e9af8bb8b9414f5e67d0eb9ba9c979414ddd2d150b94508d32fc973e939464a11963ad7e50c243ad56a7428c14fc4b97e53da67d17e40d56a77a8a115643484ba5d6bf72a743a50329b21558948e93dde68d2fc4b5214644dd04ea94a5cfa2fc759769720e4b9d6a122a5f9133dde63ac5ca5dd20eb3dcfe4e9764bd047b87f3ac9774cb47bc669aab8b88d1274cdd29709bc4dfaa10fd40d338984bccdd2ab68b142ee7e9b89bbad0b51a264fc5d9d7179e87b3ac939d681a2a42aac3894ea312b32e4e42ccb8192975afe86176a71d6a307d3d9d6a19781aeab7aa1b211a28b90d55c4c8c9ea86a8e723d4d146462923176659a691a867a0fb2386c843894e1d6a169886a24419195387377a8576a3232868d37a825e5655a0d8a43596f721a0a786c9cf7129498c70395903858f740d963150d75afe9a49cf70f7629a2ab1eecb097286428988951aede6b5)
(br 70
(k 9 14 0x45c6117ea70a6c851238ad413a7393933578a6c8c53956bf758b5699171427d17ea724260ad606771d6578eb40d2f15f212828894d2ae4259628b55d87b19655c0c2c94e536125abad7eef18a18b5d43462c84fa3a52184838c856a202909d36b1011b50d486a6690bb8386b3accb122bba68c574d062e26ccb03ead642bb79a7c2ad7e5390d0c2f50f3485ea2ed29989c56a1e69b4342ae2e48d413eba58228cf7484bf292e91e62fe9a2fcf77e9496088b9e67349dd3415094d3cc74aac748e9949e67d0ab9097e0c2ab74c242fcf74869a2add29b8c115660ba68317131484c24c52138826e6f311c582b562b942d41cae9509ccab939112d4629e61ec9b5a8aab04ad5351155c8499c4c2b4ea7289b2ad8ae94b8e52d44fe2719818484d248aac89c641cb217992f21239936394d321a6c8d7645c7296b4d2ad3d1fb1324294cbda6d1)
(k 9 16 0x428ef3d57217e53c0c1d66345d7e69842c2442a9d570d1e62fcab8b881aad4ef54e8bf282d324224296aed5610942bad7eef117698eb40c4bc5d7e9f5689f20640ceb7793ebf061819deab62855b048b88b9e6973eae455845d2f2b2aceb5f94145da69d7283a556c50ca2065d9374b9e55624c4bc4d2f69ab5a25c4f31d65dc5c3898236c0c5c662ef0ef27cd729a7793f5556a624a4ab4bcf37ac849fa66819ee27da634ce25342fe9a55c8e420a3559367760c341c53a4844d92e712724dcc44db04fae522e1367d2269a7984dca65e89879a4c979e69b3cb456a691565f899b4d3a45d09508a322630546ab34c1d69d3eafc156f58ba126d81855ab43d576a1109535119095642542c504e964fabf7782232d212e93dd8a971960f3213dd5ad31415697225ceb4e865c7d221ac81b2e2ebf0973ae2e4fcd31ee5fccc4dce62edea62c5ee20975fab47bb1682a14f8bf156c10eb5fa7440c21556a35f89169ae48b9314e498a4274ccc8fc5ee24fcfd26ec14e498dd451a7260c848fafc9c9faf724e999e684936e9a0a85ca227554c5190a6a0e30ab5313164280a7c28e623164280bbc7b94d0bfa6c8e428093924e908bfa18a32fe9a9cdc434cbf3bca5430d1364bcbf12ec13e8a11c61a09798b058ae55a860a5e1764bd044bcddd2a1046522e94b874a5d564844fd337ec4d42c511e5d857cdd23509410d32326f131092433f91a6ee94b83595697156934bc4bc4da6ad0a0975064f9374992e4d832d264dca65e24c19d7657a6c999074e67e9789ad5a275))))
(br 136
(k 9 14 0x2ad4f192568092740cebaaafc8093e32c8d27e2ed3096a5ceb5f89f45c999331e493a6697da499913afa368a24f214beaad169ab41df210f248479a0b455609997b4459e3e27cd19b827cea4cb46ab21698698d390a7c45c9969aa57f15097266bf548a0cc454937859376582cabb5595afc4cb4c4e98253c6606282ab14f1912b81afdde2fcd317ea724e99868516268d0f37b8f742c643dd2f44d3213f1f4bd1a4c497c555ad368bf41469f1ee519768d8b9a245cd103accd094f84ad3b90c25de27d2b08127cfa44d22bb8bcb52e12177c242750246440d04409851b172648c844d32bb2be822ed03424c146b45564850d0971ed2b4fccd2713ef7213035fb14a79d26094f628ad122c58b8ad42c9089774a340f730b162f2d18a3444c91ac590846b15ee2b49d12e68a35d3415583eaa4ad20651a74359568d2026295b151463dd5a0fb4111e51ccd527b080a629d1ee81ab427cefa0a2e84b167642484c0e569708d8098a3eb04538e91f55242429dd280d053a257090f6558e634d0446ccd5aeb5f88d2745f9462350e4ea2f0d1172757f012664dd322128ba34aaa66422664cd099d9ec4267699bad7ead11a2355a4c89da6e9720e8d26e9990b45a6e5)
(br 148
(br 70
(k 8 13 0xa7132f53147a9d23058a136d738ad4264419aeb57a8c17e8579d681cac81b5e1a7707d8185cc5dea25c7d6286b8d781bd4518af25c839587d5d838a8daf0d5aa04819762072b3cc8ca5abb7e8539330311796aedea3acbb2068a9f49921a90c258aef262243490cb9b90389d8531568a72d61a232465313a8f38a9f43de629917e7ba9dfa2ed3f3dc69891c869e9917e7ba9c1e761409034ae6216642b50bb3de47177aaa493a06848f71094ad2e4fd095dc8c24eaad386b441f43ea62908d338ad44c96a48cbf3eb061a17e7d264a71467b97eb57a8526463bc9f2116a4ca42d31a61ed2e1ac7b548959acab2667b27afd5a0f555d05234245f9f49926e978eb5f90d53642b5628972d4818438fa48a5ceb8bb1426eab8b96a56d373eb05d2097aaa1b2109791ba5a2e5)
(k 9 14 0x84a84538a13ebd4749a210d5f9f5523f44247b42d564d811e7b091eed14b9b4454eb5189eafd2d4b9f572e51424b8973e874a5cab285a2c50c53442ed038997e519f62a345ca0b72f1427b92b394d75f87d4bd0b51d361a48d2f1039ed944fe7a969743957e519ef4d7aad4548ad7e9ca0977aab62e39472a1a21aa190b1477ab6120e56295a54a5c549eaa1146568b19eef5549cabf3e842e6ea12ac4994297a26d31133a52e69c34c51d2558a9435a6e5688262509b60628531549212623e9af1368c545f8e92fe4e3b84d9965b2fcd3978bf29aaac9c7497e7728e170d1d24bc68c2e1ae55a9d45f8ee2b4f521ab53685f8ad69bd486ad5521ee74c8cd37290d0d6559a6e56883458a1a32156c5462bf43b9021770336bd462921569a274b96823d4819a315072c0e6eb512b32e0675afc2a4d1569fa197037a9cad3978699a2344ef17f0336ab42828117e6d2b606f50aecde06fd12e939d649d3f91c34434a31a2e9558e95a8ad69b961699))
(br 160
(k 9 16 0x4fa0f0922e9185b4dad11069e93ac50bb9e89b47e9a3ac4190f4db6885936758635dc1d1fa2ab44b9a67d9081a74990ab42b6429ea849eb1420d2e29b235dba612e5027c5d9b62e1f442d3f37182ef1b63f03988bb03695a3eaede7172bb0390bd43950b08372c26462ec68a069b1a2f389bf4818bf7792134cbf4f823c6b26e7a4f5426d1a67d7292f1b427c811b5ea50cf56a1762ed02ef13d2ad76d11214b9465fa7c9e9563eb958a344d31a2344d7210d3548ab25cd368c4c1a5a24f8d397949909212850f4d1966985d9b5de72834aac34b4da20fad3548971d620d96d34f97477835bad3e34d52bf56c54779d20ea559e6a93be02173211e674a2e90875cf52177c258a4642646d898658cc0c8990322697aec3eb0632ef079cc43ec668aa92463ce2625cbb40c49de6958faf71ee219e6658cb45fa17679b1436c0c2bc91509722ecf36282d4c5a6a2e31556bb40462bcd02ef25e1965ccbcea34ca32fd3228cbf17e7525e5197e99146f37786b28cbf8b85797e69972ad0fa5cb16429f0fa2847d7e89945c358a29ad314c94e5a90c6592334d771f3cd5aa98a9274fcf71ee3ce4212e7b9accb242bb8ba7c4b53f519215784fe5b1313f79c8576ef23e8b89d2d6321ae818aa43037a83dc972ee2f2d17674a16fd17674a161ef4d3a62f0123e1ec97157233ad7e48c559845192e75afdd30912db387b0c551aac4c50184bad7e47c7523e872665f1502ee134d176990fac1aa895d34f3256ab5255a7a89925e839f4f54258a424bf0fac17481a69b270691f60ebb1361ac9b3485dc1cfa9768c85ca8d)
(k 8 16 0xf510b81bf50948499a061f64315121455275190b4ad2e49d2b75c3481a022071f7ea121426b28c6896b2f2fe2b371a2425011a280c85ca2071f7a91740c28c8750b9421c7d97b441ad5a3ec862ad31012fce98685fc062a8488698abb1a2e5908eb0e531642bb1ea72b4c659d6bf28a629ea4f4e921dcaa11965d936b515a7298a395a61cb213a5423ad7e32c8326d6a571a2729a64357e3a472a1b215a9a4579d677874a85ca15a6b93f809ac8aa42bb548e53f41363ec85770d68a36a64fc46ccc285d61cac55d862a84759768d35c847e9ea62bdc234b57b9d6284b55dba43f4f57b9a6455d6bf4f85dbf4688d13960290c54284b5578c5394438e5404d68d2d5770d97893c3515284b534c75afc84ba43461a424d172c861723)))))))
(br 85
(br 124
(br 101
(k 7 12 0x22a84b14b52124552d8bab413e77c566e1a2952aac525a43672b5ababc1a262a1e7604ace6ae771a262a1e46344f523ab52124863ac59b8c58bb4c29d5a286ad05692aa795bf428c913396a60bd682698345092a87f0da6750cd223522ad16a484c156bd44267ac50ad3054e2b49568bf66f030952832b7e8fd4b55a4050d5a818c779bc74a0cad8af7)
(br 96
(k 8 13 0x8d202b511a21d3aa1043cddcac504fd4396a4e9bbbcb22871745ab45a94e3954223a4ea6ca17a9152569bb944deab1d2aa25c87abbd55a4ac57bec21d5aef0fb266aaabcdd8b2118a86891a9c50b94475ea68a1ab521a29dea9d1163bd7699a0651ab67211aad10b5698ae51214e55af5436ae22ad13150d7ec4c43a462ee1a0a393c353a3f421e6a8d11749d1b01729272069d7a8eb14e3f50e45eaebb10e5388bd24a7a095710e4591a679bc0ca18f54369a3d68208f7ac5ca742693275684251aaf23a4764eeb0ee26419cd28d9bc0c478339a51a43aed8abf09bc75ca3f4e5568e5809012d61a4dd2b26e89b94046a5d36679bc758af7)
(k 9 15 0x579133bc3486a5449e1a476268f0fb4a8892556abb0404d29729c90b5c3ece268a1c7292d4a9464fce590c9c28e5aef5d83889735cf23ad0e14177964a08e29f51b1445e2a11d4dd1622d23157587785f8ba8e4e28c1c4be43a2c2362a72a4606bfa1ab47293523e9a9de909cb4108bbbe7b2d56880b9486a74759ee2442463eeb8a9214b496d5d76396061234d50c20279245cb4193ab57e4c499c4c6bcf56927a2754627a69568c2688bf10a4f4a6c77226713e27e3aa31035fd0d333712b5d8bb4849b9aea399bec9b92a569f66891d4844866f03207434cd549e92b132e54e84264289a5ca31124caed5b4110969887176691152ecd309a088b94d4f666d30674d90e7b843d55473713349cf7478f713750e1299a7d47413084a89f518a32ed7e1fc857b9a49b4c93325699aedf640c84a551324e8768a358b111a249ca7226d7508d744ca3212689168756895a27412132d0d14394e424cf234a84cc3486a7435e8284a54539270bbabc4c35caa48c56821cb271ae93aee12a124e04c99e6e93d04a1a9e0648d49247415dab57e4f5135548e93110ea15186723aa330cdc7bc8c27cce34cee13f114c5ee34c9b93191bdd3608e99dee51cdc4de3ad36ba645d9a62228ebde6e51531176bf91c24a188ec4cce44d1d698af1768725e46d12529392788851cdd3d8a8971fc6726c7b9be2617693afd3d256f784d058afd)))
(br 142
(br 104
(k 9 15 0x48d4109bc555b1124e4b8b5394c55dbcc246bb196d3569113cd8a6b1725044bc8c86ce5821378a92e5dab45566e86b044ae8225caab066ec5888939fc9d2d59649c60a5c539554baec5db940d2ad306aa6bad5e72110d5a9ca658cb12e75568ad3944cd2ec51ca62b06221827711a72942a7246449334fcd68fa5c4688d5db5c2edae2252ec57e8729ae9727ebb0e54bc3de7130d340d6a4cc5a98b0f2ec4cd0f4fd7227f4d286878d750e7e715aa5de64acb91ae46458e5640c6b8d6979fd25728d0af3b9ae23c994bb15fb0503aab427efd2452e8d0fd4b89ba462249b87a5d1ae56089735c919faad5d8c12ba7f3ac2869b9dd12af2ec3c88d2053a729234cc3a91346cfd3613a8157a5d8ae905aa9e0620aa7998749faa71165db5c14247abdfa35de66d9f874976d708d5d8fd45a9c3392765abe460ce49cfe45d0c0f34111737569374cc4422e6e9ca8228727a4bf433a069395ecb8a8754544dd0f4cb14135554c86ba0491a357262bf421e9fa6499a7e8d62ba420a710fd82a357211a8f27a715abcc8a87962915194b534887c444fe8647c9ceaad4b880d0d111334fc3c93a9762ba5d6cd)
(br 114
(k 8 13 0x1317abf47eba4a094146941424a248ceb74a841e7275784c666fd6baec79ad4142856986b90950a62857e9e62ec4fdae53890a052e8574ae42145d408bb4c898c5c42cdd4627f178984f5024c90b510f7414c5ee5445f9ef3117e7bd0509226505497ba65fa44c42bdc2266f09137519377ba2699888af1d6811ee75889579842261e48dee50d3775a14bb0b940890853a0ae62e4dcb9849329774b14234b53494129c3dd3657a643dd1b31508a150c2866e2fe876d16a3acc5723dcbf50c5fa87238685ca04992267b97e8517e17d1347942285435c9d450d724e543448994dad5ea1279592b4ba23210b55792f1322ebf1e63388b95ef3446262349a282815cbdd8a12e812d226290a734f34a141a491268be5c9d418a532862e45a35d2c1)
(br 119
(k 7 12 0xfd11f4bab451ad424296c5d27799137e844972f35a879c8423cfd3cd114bc4ca356aec424b540c4e87f5ab4c5aabe420f593a2493c5546cb22e32c29b4193bcc84c467a3f5118984cc4642c5141425d649d036592710993ab4c58884c94e84c9dfabf)
(br 79
(k 9 14 0x81bf4758f73add240dfa9d1111eed71ee759a50a28ceb8a853d0e06ad15e263034e9211179097f0334c8ba8d5acb11abb24282897749960e233a2c5da9dfa0fe4b9a417e90c55164ba3450d03459d55ab917250cd3568f7172bb79ad465a223cc86c460211e53a447e941445219aa6475a35d23cc42a0a7b1ee57977230d7469967ec54eb508910fe415557ea04b526a8c9d44d4fd29a7ecfc5a975e61d5d265a3572445012843a6823a64243d3788cd44fe6e6b92f0b0a288942fd56b3428e62a0a1226481c5c416074365845e2acd26e163a0c562ea312d95a2e525319fbdde61ef31424508c3410f73365619b2ba4a64a0949669417ba05fa4fc17266bdcfe57885cfd465d88d2646115e2f92d0a73f5ca052f4127e1464bc5e5a2bb4d7bcc4226822751740828c251a4fd2325c4b9765f26d33217489bb34adbdc96c8495a424dc9a93790d6d2e4d62b0907bcd521a09216987bcd5218787ba1e8acd5219ba6622c5)
(k 9 13 0x35c5c9aead0b95a95a34deac105cd54ada1669b5d5b111379a8aa93fa8ae466a851af311a2fcb942d5a5549fa469bcd59ae90cd5c84557e66d0d5a2e480a2acd798a1a14b9335d211aad2d450d324d54334bd58222ab90b5315397bb2c1aeb95a84ba2ab94059a05dd259b1562bcc0c27f11eeb1d643d2d0cf4166850e7e675ca5d8ae905751e14d2ee962862d05511d30f0e9316828cbdc232f759d1e79a87277ab0503170759a68f35d6a3162217ecd748a73dd23658972fc9aaaa8ca9c4b9ee51917122a793bd4c5089a3ca72cad58215a29cd73ad0abf1d288aec9c92374a22cd08f2b52e2445a9a54ec1458758eb74a74b51d688899badd2cd3143dcaf4c917247094e87bcc5235ab2c2d4468852d69aa189d226b59cc3c7a09b22e84c650234a741a62e84b14899434e53a28c51ce54340ad4b2c13bc342274134c29d9a22c318cea75fd0d5a29c44d2e538f75fab429e2ab9172868a78cb348488320532c58884cd02c51722058a9724ebf0a133a0a2859a2673122a36913435fa9dfa3dca720a5f8f5315ee89286a384ca743dd4ead1eeb536cc419aa7a1c55962d47a8ee8bc4c9fa9ea0a32f705698a5f26cb99087116ab97b8f52d469d3c62c4444bf626972824444ebf62613a5ac65eea7127569337a933628ad3162229dfa133271eb1715aa7a1afd8303)))))
(br 130
(br 70
(k 9 16 0x12a668af449018a8539333b2033375afc4ac8ac5e022bc3da1d2a0c2874486b90e891329768aec117334b93b50d3375868cec75a06831162a4d126a8b40d0e22cd14b94353cccf6b9176a6868b34b94b827b33426ae6ba6e90a7d0311e55d5b5d9ae4f48499a5cd04669734d4fc5e2ac51038c92b39503508871aea15d82075536a859a284d70ce28606a70890e29795c257235c6b92f1947d23256172898f899aae6791aeda2fd21e8184b9a6662a457a242a61f230a71173386884c8dca81bad7e25c5791675aa5035c8970b94bc5c84a7e8793f43c3091138c252e9f2230321e8188ba1d2ed162ba47b895a43012844b96a0d6974f92b4d52145ae59a116871158f833a04a1406469f04babc874a845a1c975c93353c84e50b94bcfd760bb448f72ee460bb1121cd78aa569f62848d73330a791c3c3367e11f50ce2749a4cd9984a523484fd1c6933f242449213f4719fccd729723e2249799899a1c99a9e4611e979faeda2f31ee87a564ae06345170f75c95ea922e21e6e95c0d121a23ba2e3354f0f202d3918a927c53c0c314b9338d380c5e2acb)
(br 79
(k 9 17 0x334b93a487a0669a1268b2c284c599a1212f2b27e314cda1c8da2fd19a23ebb12b4b69ac515262b35e60d38ba074d455962d475ae4a93149d74895854b367f19455fb410fd32cbb345524e9013459a22a75b357225c84a258b112422e62e1a3432a519315d212a5ca444cd09a6a46a1276958cd91b45fa454538d38b9a22be574d13d879a723658cd232b91033ad7e5d97262ba45d8a95c85c9a2a96692b4d4d162bcc4390328d9a40d723455ecb23e1230f466564667e8a8a1424cd14e91266b934646fdb88b919b1917e5a87f2a57262ba4334fe334b95492b4fd1562bcc34c6995e81a269a142cd8ab2c336560a966cfe32334c58abf68219ab913a62a246698a0c55da55722e52e152bf2ecd12e45cb15134d0956899a212952128962c545c8b966bae225d04ad1f99bf5762fccb34552266eb206e93f4cb4e8bf29cd1274a9668505e6889a2cd0cb319367ea55721c44a93d33572534cd68bcc68ba56a3f43f67e8aa544fde67eaa4a89c45da1e748952a5fad109d9988baed03448d14d4a915e958ac458a6917666866cd543465722ecb91a2cd1a22a4cd47b1622274a92ec9692ab927a4ea46276062bc9fa5cbb96b15d20bab9152bb09fae552cd095bdd0f22333a6a7e3dcbb91855cce6bcd62ac5798d30a74ea2418a43879a723658d10d14aaeccd14319da247d9ab906f9987f2ec97335a2c57ea042869d1eaa922a91bf57e214455237e9a6955d96a1544dc24a0a42f51038f9032ed129181766b115062a696281b48ad25faa10fd5db44918674de2a1dc5f4bb159a99)
(k 9 15 0x314cd19aa318a3153ae919a62bf4699ee57a06cb18a2e4cd19a2a58b1151862a5c72bac9d748c54242ecc53391ed17e8d12a5030af6888781c55967519a2a58a29ab93346697262c454633466b449587735da2c57e8c50815ca5c4e91762badd22bc5495f15659745c8b9668b9152bb15268b1412eb922ac5549a2cd79854a06bf2ecc522eeb748bf1a2cd25668b15fa4ad17344a940c849723459b15659142fdf6206e93f484b2d3a12a5d3f572206b911e869f6a9668a940d8a40c6b996811e665c856a1155a98b4d4342ede64f495659b4246a962bf42f8f332c8f368fd4bb35a222eb91aeb527454a2ecd1035f93d5c84352eb5689033458ae91762d4bb6898a1397ba7e90aa42a52ed166bcc86a563dca8c3e2e47d2b4560622457a54cd68b2c4b976548a7818b972844c7d15257191362ed2a3b8bb538953352f2368bf6ee152c518af30cd808549fabb32d2a33466bf42a4992555ecb6886b8a966a8ccb5c82551e65c5c4a9327eb458b15068b2d6a177173458a2d4c5968c57e8cb40d3a890fd4a8e93456a1e67eb459a3cce91d295335729719a172cd888e574bae82690a12a5ca464d312368bf41cafd22d0ea94a8d12647ea859a394fd3343adf61d2671faf74c8e50eb4ac3480b34e925642bf516a95f874b948c93669a543cce97284b98c395a2a934d2a5d14e4ac99c8dca54825cbb090bb8f92e4adaed14abf48187ea45a221c9754b35720e269b5c5c8b96684d9ae6d1ae5d11ecd68bcc4aca78188f8a995d35eecb0e22e6026b84b9a5a2e95a84cc445ca2a35c875d87eae52e9526a90a7e5d9333dd3f7984fd72971e6335faf795aa42e52f030bb43895a7ebb6b87ec24cd4bb458a7b)))
(br 136
(br 70
(k 9 16 0xcb116bf043aee7a16487aaf355f8b92fd3f170a1a2c2ccdd7e34c5d9335ca2e7b030c18b92d4dc5d9a71f9e9435fbbc22d7e14f8bcf57695266699559b84fa663e22cbb305f7210f71ee57a2493a067bcc429c994e8f722d5aeb5f8969d65515e534eb2aa557608745ab5830d077ab4955d91525498aa57e224ad608ef1ae4f9ee8b1de45606a75c84593253aecbf116c18684b9769506bd06662ee8b1368bf42b50d9089aa66894b5318987b3a41ee029893174a2c759129d0f6518875d87b09f154885f1ec99a1c3d9330f3438aa45164cdd6ad5f826899a2d7e4dc044362e435328926624516ad21a89b4582e51d25c9a222c5392b6baed2a22e9aae4d10a62188f12d95b5d1f266fb5d8fb578e91f6bb1f6afada552e45d3526ae9404809173ed1f5da543ed1f4ab449e90f2ec9f9aae5d622ebb32c57a7c3ee428193d32e2eb9267018ab345d95e4252e17284a5d3e13151c54cd06734aec668bb5ca5c5da4e7bc64a685ca5e7a396630f26228e2a668695d874ae52f4109aa66b94b8d725d7657bec172971733129eabc566a2264222f154a890a5c6922aaf1a6877788a9a5cb092990d22a95a8a2fcd721e62e512f031ee454d2434e59899a9f25a57a5690a1afb2562ae9bc552b4853e4dc950679ba6e06243374ad31455ca2bc8777c24146d71465da7c2eeb6a6a2a60a3c2828f2395b7b9fcd2282e52544ba9a9893123c43c6634d0f21dae2a9f43c5cc213ecd07f3b88919b154fa1a3dce97292a6926d3234c28ac143c9c4dc0c27c449831743aec4cc26ec1909cb4522f094390f21f2122690a6f034da5c26b0f275094bb35a2c5)
(br 133
(k 7 11 0x26f033bd2134468849d32eb5f8fb3447dab5830d12b40d5a4ad72868d315e9568bf411e8b8095a21da2e51725692a688908fb9aae52e2e422caf9bb462a50c99345d6cd2564b466cd5214f9558189740dde26e97455ca24219a979ac3df622a6099c182679b89daac0c4f941424e53ba8cd312b4344ad213b9034166a5d32274cd40cd3242a69828aabda2c5)
(br 79
(k 9 13 0x2151205531a15d6bf0d365ab43dd033ad7e5da5490884cde06699464b479242755c899933353bd7f150bf2142eda295a68ad17e75099a257e859885fab4b90af4ab462afd10d3a4852629d099a14d2ad5fb94a092b96a3208cd34c6954b850c5cc7e6b4110d9acb48f8b99ac65d63f44de6aad2428b9419aa3e4d4fd9bae501266a18af8f89ad0e1e2be6ed18ab344b5d24ddee4dd9a1a65d9ef351ef0d26626b419093328321a29351333d849191b57243c9ad051966a5eb64b50f13351976bf25ae925b2111f4662e4cbdc4ae8234da27d895d0495cb6667b2429995e15a505192ea1e8a3ed7226499b459a97a690d3943de8a9984293b3d4d61e2a4bb1767596c5c206691c55a4ec24d126ea087bcd61e99988991748793d7daaa3349e97468cd54d9b9443366a335323350223e98d9c9a9de21e2f3d33466c84bb4114d8b9379a8cd40cb62ac5)
(k 9 15 0x8960b9443486ccd7e9d0eb96b344a90d4e8304cb1973736c0cef5689566a9c3364212a54b365618a66cce1afb0e54e89566881a56893058b091824a83f8da893058a13d47aec329fc608da9712a479214b9e55a4f499a56fb12a2552f3766b443ecd18fa4e43496b96664244ab465212b0d40c6294eef394669ca6292ad19d866a9ea70cd878a913a2ed9a8b96ccc5555a62c2462bec23c975692ad19a8cd19b152aa96b947db147292a4e8d13ed8a1723ed2a62cb59b3540935454e522a6698afb1fa6698b191ca254cd266e575a2b2d2e88cae47da549d04c59660c0e1e7d899c545f9772d18221c999557e5c9d51634da2ad095345524b55a608a914ead5fb9426a95539a24adf64ac4a952fb12143666536568b96b34968a3a56977d89ab4d2b1f73368b16ca7b206779a22c6699debb1a6cb9e8ef5f8550bb4a9de32cc1689a4255a21aed13aae642060c4cda77ab422a8f35d76535155fa54263135686baed2ad17e8a925474ab411e5d809d24c4e94e8779ec3d9d66956afc5fa4268b05ca133689d490a569504d55ad13a8fd1ae3a9033522e3a9034d4aa5c3468a1a2ad0eab99abac485355855a204a95c8a980859e872726645ec64589557cd45d9af1f68c559a2749526a35da2890a3548612b4a94b85dbbca93451224268a258275182478c125eda14d7234447c559a811524a87daa4ef394ea409214ac89b4c2ed0e4bccda225625e42d7335327b1314c8bb1f64caa65613331304408a310e47aed2b158b92b13b3172896aa447aec1467f8b90f150f35197f277790f11e4392abb49d150678a95ecd689a58b41))))
(br 148
(br 70
(k 9 16 0x519cac521ad103bd22a38a8ef938e5172439231581afc2fc4b66f216281134dd0f351732156a2c087aaa2d5aef8a8bb2446888745ab61a286bf2869b2262273117e89a46c210d43a2e92ad26234b141a642d172b044892743e4640cf743e622d487c5cd1608f749c45e63037a9033bc81d8c5388f8bc3e2acb050927779a33d62921284c5242b90979bb459a0d2ad30430434aee42d1315ca45d33091b362f270bb91c85ea1ea7dc846088762b945c90e2d5469084ad059b1724eef8abcc39522315721830d18a60b950a1a48689172b047aae47ab152e1a4b90d15a97e60c3443d82e50e598bd6060914b9d71740c22e4622c954b8c575c8491a7e2333f18b0f4b86721eb575b459ae915a50872afe6274843afe1a1426ba547b9339a90abf1314357e4d426e8756b95d2c11d24a942cd1ae919eeb9458a3254cd22a7b8ef9193186afc86b053212abb10abf0e928606cd22a77ae54e1766097eef3945f8ad60c3612fd)
(br 133
(k 7 12 0xb51ea86b2c29ab972b0486ba486887c8d961728b345d2cd0cd3168239612fd10d5a99a3bc5f99a950d75ca2c66b455a2d466c2466b4596043a2e2aad3145cb9582394ad16b0d1165a9a2cd7489bafccd19a19703394df41425fa750c53947497ef5a68cb2fd5a1d693c8c2fca393bee1a1d29730487a4e81afdfa24e81bd4c5116ad0ce7595e6ba8425cd7458d74a90f4fceb3bba457b459a99)
(br 52
(k 8 14 0xb93f41e66d3f572e50a325dea7e9a2951f63ed364a84ad349e974cb304e93f68268b14628f77a8f736862bcccb9e8f33065a86ad48687b659151418bbd5e6505fa173353f4c574b346085a9a2cb868bf1a684bbc3392e9511e3f90d4bb455a1d293953210975687f25c7774b459a43d0d15a4ac25fa2e4c13347295a86bec62c246695ab50a1c550d568cb2b4e966b46ca314c118a7a9d32d0952a4d1658a9345e674b34a19ea26cd34a8f5455de196a1c55a2ad15a728e94652a464c554bf682750ef3955a62961485ea32cbf3061a2b487b35d2434cd68874b94242b52e8daf50d37792a485ca12b1568ab462879c85ea1239ac85d24d51568b3474854b166260bf46287b8ef0f658c539582314a918ac15fc36ee394254d15699b1518a3bc953955a22b0366bd4628e574bf68299)
(k 9 14 0x1151d2c50b9315e6609d2e516a799d265bd462bf47a9961278bbd5e61d64bb15d23d515315facd1ca8a9152073d1b43f92ead7a8ad3a484b15fa3f4629a3151278ba06f566a64629823a4f59684ba06f55680af54b2d7268c5519103a1a3262bd475ba59a1ae952b484b14e97e8cb1cac10c572a5ae90d1659d2cd10328669b445cbbe2a3bdeaad212fd199d41e62e8dab97a8799d2b9172c1728553d47a8dab95a8cb3cc4bba58a0e9429094aae4c57e87bb2c8a9eaf30d19a98ae921ea0bf59a0fb7a8fb43cb572d3435e2a7aab4345d2345970d2663de12fd15248887b5cb48ee9768b342b57e669820d78aab4cd5c8b9242c5336121cab91d2c5305f6334a91d3213956a4342e62a86ab487b35a36518a7a862bcc5cb04e9728819a221ddf150b945bd55a254a93459a0ef5692a8b1df097ed04ea1b472a2a4542d4cba0c0deaad075ba576628f7658c56087a97c915fc349194635d2a48dd26098a21a5f2457efd21a1766bc34a93442fceb868eb908c55491568dde46484ad4349a9faa13a4d1878fd12a62c2515206f5a0b35327b))))
(br 154
(br 70
(k 9 14 0x2e421ca09a62a84877c55099eb144c46ba8c50a821e6628b8a90322a8b28ceb84afc15aef3454362877aed01089a1d16ad8a9131ee4ba87012ec8b887459a2ad869494c52126268a863454334c05cac110f40cf710f7b927809315864299206a77a81fcf753c9c93a1e21def173461a29c27c8f8b8cd53c3c53a2f018ab2c2858212ec12eda21a2e527a1319fa7deec524250923629232464bc5d215c89748da2cd84a0215ecb31487a7a8995b0a734c8e42bb24622f2390b35ea08b56a1c224955a880a555a6915ecb0ad72b044b8a72668735d161e4955aae41469f338bb13151a7a698b8ef212988ad3068317439aec505790e6b986824fe4210e33abd42584a6c85415c821e829f62b362af3090a02b94b8b954869069689830986909057a8612bf09789a02c17287b93315ef7548e581afc7ba06cb7a872cc457c24395d621dee5c87b91775a1c909d660abe135d0871a5ee395d6850e5346425c8e57a8611729f0eb30b9443b46129705ccde424861245d098cc0d8a12f172826884bd54d191c241433fa085393eeb68c647589fb452e48ca3bad0609914da2973ad3e2bc4bcfde72166ba410e27d235ccc516247511765fcc54e4b523115878b960d241232aa857e48d9a48d72435835199844e622a48b2be4635e2abf2620d33d4c62a28626bb1d210e53c8c27e7b1550b3421d425691374b0682263271164395f2326250aec48d2acd123a889f98ae42b4bb86b061224669889cc495b5e1eb910e4352e25dd2c11239e92347d0e48d9a0d29735c8789aeda2fd)
(br 76
(k 9 16 0x11527a4e95b0902faec9756bd46b8d75f982fd1d2524e9849237e8a7284c53462acd14398a4232e023f5a21ca8b1dd821ca9d17ead21274b1468b34a21a2fd19a7d8bb91ba46295a68a02cb304f250c5699b151173459660c3468bf455d4398c26d22430321a808e5336434f3ec8699ad10fd5f99a90866c8dd309aa82b6631519660c241dd9660c3448d31848cd90ba56a2d4c50bf7a98a9d1965f92144cbf778e9728bb4a87f2ec9768ab41fdd2848ad314d18ab3445523153135d889cc474c8d7e60bf68269056a9e1a435213a45d98a5f982f52f8a7246f74d83a55a7eaec4eb0484b14629fa56afc8692eb53492143c7b92e69977236b8909278abec50a4268c3c6b8a735d2a548f7458a735da323668e54046b891ba5cb0914312e6b254bf56c54898c187bd4658cb4a939899ee2edd23dceb1ae8b2ed7f0d21e918f7608d7212695fbf47d8a11fad14861e21aa89ae7117e6ba044a916a11d3211764b9aed191b36ee1ea6d18a9d22a454d64a8f5898f53cccb908849ea90aedd222d7ead0953a4d26b9825fbf49192384850bd489a7ee9908ad284c514ed18ab36827b2021eaf321ae912afd5d834d5b153d59605dc8eae7ba1f0d206879eef521e8fa2a1ee5d9a646fd5f8bf11551b2c48e128abcc19c9b90a12e96292321e1fa65d46470d0978b87498647091e67a875a7f414dd2374c84509a29082bd43494861e28c7e91fab90f58e873da08c51967ea8432e7ad19bc559a9f2023a58a49c869dd96344e51ca69c4ca3608af142aad3486a2b43206e90af3ba4e6bbf57e4e42be4e3bb2ca087735d4268bf44852e75ba59b0b)
(k 8 12 0x1af0d16abb0e53d4bab913f3ae1a28496a82951f6b98ab343d5ee3d4688f75a9ee9a21a80c9c45ca77a89f86c3c869ea4fb4e46cb172315ea3d46297315668b52748ab142e62acd348b91a26b972b51eec52122e4953162acd3d8f505d5cad48ab14848c58ab353ef30b97a8bf0bab97284fa832d62848e668b9a30d09591c24134c52e495a08b915e3152e959686b9ed432166ba42e5ca1d2b96285c9ca6d4b5ea3146296b0f2ee1a06987c34538f731a26f54eb0427d721ea74b0429cf64fae428646cd99889a741a576950f2b92aa4a942cd68860cac6099b2714268a1a304bb74c8e121a32312abb3041eb2327b1550893a269748d154ab3682fd)))
(br 160
(k 9 16 0x4bc2454a161fc7b3ac3ba5d8a254c584b345d862cf45dba6123149ea12bb30642e50bf9397618a93c5cef0cb4e893afd5b039880be9f3958a9717665897749e7230d33153ac190bd412a62a8cbf4869a13ec51012556a62b2e7a2ec628d365cf42a8d27ac844bc4cbf56890ab490a1654a5493a16a10792062ec528665b459b150f531662314bb33612152bf3342a57e66c2c779cb099383a87baa58b31898cd0c568cc46292a72c264619b030f34f64eef04fb167a49d9ad18abf44a9723ce024845caa5d248414d2f2d1e618457972977492a304f377c258a12145e7a5098a5c91345e02f322e848d18c8832d468b164209784cad1718b2196ba59a152e91230af2469730b15d30905f26d8a688bb1825db45e618262a5dd321728909de28e2e4859a4c606cb22e90896a05173942058b214b93181ba425acd10199a5a4592d3692abb8b927779ca33491aee42f37a87288777b14778953bd4640c9ba2e6b93ceb45afc29290ab462a062e10ead81822e9222e42ad778bf1f64f22ca1315cac114e579524f887778a78180f29f3386947c3e2ecb101668c1315ca44c8729c58e7b27778c10d243b1419e4e51849d46c52ed0f671724cc40972204d2439e58a15a9121c4092a695dcf42058a508bb22d721ae204b54790e4bd34994ab362e2bc5395a6912757b2cc12e415f274a97250b3642f38a85d99a19552212bb12384b352b2b03399632afcf5878cb898c129e324c40ca56a44a15fcdc971168717e66a9e2b0317e2ec50afc5fb06322ecbf8a8c12ee26ef02b487310e991c257e246e960b94748cb89848de6bb8cb45fa8d)
(k 8 14 0x10921b1f1ca7ac5c66c55210f72fe1a28ccd8ada498a123f5098fa2a2fe1a434e533643551de3de2e84a2a3a61a43cc13a642b510a4e8e932cbf5692345521629154859a35c90b354228ce9425151ae3ed0f74c856a49c8aa42d322a8f90d95a4efb0bf938c12fd15182e5336420e95aaa45fbf6570fbb9ec4ac5197e42c9d1f1015f9d3238690d39612244c112a5fc062a4ad013948a99a305cafb21a628c574c3e422070f21f1721efd40472c247b92a7491f2632b15f275fc3433491a48cbb098280c5487a2a43dca31487b35d321bba34152e92fe1e80898c3dfa336120c518a42afe570f12a2ed7e2edd3238686598b0d0e95db9443dd2cd908c50ce9518aa3122bf18a4dd175093768b35218aa7c2fe06808d14c5fa84893afe1a335278a86299b3f19ad127e68a344fdd2b518a1dd9666d56430b))))))))
(br 79
(br 124
(k 9 14 0x1154aa847a868a6f154ab4c50d57758425639bc5450d5791bac1549e9f5098ac0d42ad1a61f6891ead354883b94919a60e3239ebf54211a1222aa12a17ec8cfb086c8dfad34aaec4bcf756996212fd21268ab4cb578973dc8387d424d156996af1fa25490a848d8388d65aee4625c889338aa42a31214cca3889334252183abc0d25793d84a362227b09145468a127e8d9ec860ebb7d897bec85bf42c7378a93784b2c7d9154c9374cd171469ea634127afb889150fb2165aa47e9961972345d2a22ecb9089099c888d1869f68797aeda6c517623c4db144de3aa122a956983ac4dd5f15979eed1568d12464b52a2548eb1642bb839213ec1518bbed2abb0ef4dcfa4552a22a8690d8ba5672d351ad48ea2a504fb1de9b92ab5a689bad6761eb211ea8ec0c45946315767593769c55321418abac9a98a85c0c12a48dcb092465085f3bca7a0c55d64b5ee21245617370eb42e2b4181d0d5a25a7d4049687d405ca9d10910955d2f2d099a19099dc55d67b89bc54e581ab44267622a84c2cfb698a0cedee13b849333742e061f6892829513b43a64848e64ed0e8d5db162234c4552146a5af504bd1653c55d6141a183c9f66f151219bbd606ad6588a9caa1274c503ed5e4626f034ae9a6313734c8ad04fa2747bab51675045c2e065da1c48d162a445c0e562bb37262d3858c512b1f4ad235da65fabf)
(k 9 17 0x1af1d12345850d37237ba1e2428b091a0cf64bbddaf050951ef353d88323b37458222ad2865a2860a132a10ef4cab6468b57b3411a9b22e1e11b057b882a468b5791d0fb9fcd4469fb051fa8a91d5a92b82a2c5a84856b3b829f6a323a2868b82bddaeb908327efb519351425ac7511257190336467b5ac15ee1d24fe0a56a6c4d63282a220e687cd62a83bed5ec51078c820eaf1541e0a19b090f546a0b21918669a29094e1eb2f11b2145ab450915415353c9173451a3d51541516b92462468ad5e6aaf87b2c22ac50779f642e5242455de62bd48ab3491bf4809016698a09968c85ca25a2249799a4717133217a91912a43cfb48e2ec50de2671f4bbbe2a4650f48dfa8da08b51726682eae4cd5ac8c7e98a8cc3c29d421726d5a98afb17266a5c4f62a4b87acf450bf450b36467d862c54cd3f490bd61e991018aa5a1bd158c82e62a9fc5df64ce1e4250f0b9459326888ca031533d5c8a9ea0d289284b9908f54a8f566c5c7aa9e4619a9519ab94ba366a11737a8437ad4234b553c8c5a8ada42f5314cd8bc3c172f52d447d7280b3666394f54d67e978e845df645d213361e8d1a27299a97888469422668d689014656b231723ed0f1f7150d2424d12893b4c880ccc80a64464a2d1abc8d1a8721e23284a1f5b9183969b2111990c8e765554908d2a5f75b99a9c9d9219f8d10d14695262cce460a9235ca1728d90ccc2a44a9728d90cfdf70704ca367e3f4cd448cd56c9aa33015091911f68a34fd4a85a8fb1907dabbf49aa7e8d5ca5e0abb))
(k 9 16 0x3043348b45ca951ad40f6fd1cb1d50872a6e1e7da9c255fa1fb41475ea3ec3ea6a8a9fa8ea84a0a3af5728953bc4aa0a91cac8aa0a2b4952a24a84777a86468b2aa4d67e548aac84236128ad05114abed9aaf0ad5091523d6a2d5057b88f15aa78784550745c848abbc22cef8aa3b2311554c3c4552a48d530557b2c224b628489378e51152d9157abbc66c5d1e394448d22b4a166bbd2e25c669ea68952729ec45d2a12af5549a2254d172a340d2ad3352e978953944a94ea9344538ad3451f3150f1746cd44259a27b17254c508fab50146aa62a255ea7e85f149314d143a55cb4108d19a97688a4ab69772c764626af50fa950cd3163a22dfad11318a9eaa902851623d2b153167a12b41475eb178782929546c549084aa362ef527a9791546b9466a2e45d1b1122e6684a98a3149566c5c56c862a22c284893052b177a83e95a5b51b2142456a7b1572d0462a5e25493ba4aaab721063ada02874bd5a254d112b17668d10953692e570958a8f5454e58b91545a1c1a4cd4b98d1b357d872a1c11b4954846a9c976885f10e95266a77298c12b23438fd2352e2468e91ae50a146c860e8b11e838d14bcfe0abb))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [127] [115] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
