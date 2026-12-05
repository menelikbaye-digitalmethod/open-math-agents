import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4`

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

def rootR112 : Nat := 0x2000000000000000000000000011000000000000000000000000000
def rootB112 : Nat := 0x2e820000000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val ∈ ([101, 113, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 119
(br 93
(br 86
(br 95
(br 141
(k 7 10 0xb33e45cc993d9f2ff0b3809fecf1564359e77166505092665e2824d5f2ab28c937f89291a730b52ca8c931224c926b367c9c2b8a32ccde234b30e637a8d9e50490c74868f15064a96be4cf03c6767f2387d2bacd27170993d83da2e660eeab292338f63e4de7fa3546474e52133521285cfc86b3c86a5a50e6a92be526e7)
(k 9 17 0x4cd2ecf11251aac49c99a4eff86a342ae261daab879191559087b96c4dfe0ed558f7131fe3fd6225d9f3386d5c3d8f93047b0f6b348917166e71ec8bbc53210948943290969d5461ed330d6784fccf998e784a1f291334fdf6878b33e493b3eaa4ecf942e5b0d10f44cf9a39ce3e62ef14980ef5386c9c43d095098b2b09328e4efb28e51c2c538fb27ea13bc4d57250929330d33e4e133277f887a5b177d87f9e27b1fe4c9563dd4c1fee73da4e5611d1472d9fb9c559265992551d1e163fc12f2d7f9ec4d53b4b9661f6b93c67e931fe5c8939ee1acf0539ecb245925214e53baae271112e24af14c872a1ac13e51a20c991594452e7b858f912d78c2c3951b0917278c4485c35ce12e42cf6394ed46ca47aa22b91064ccfb4b52e25d2d39c4bc9cf70d6791712d8992d25a73cfe1639c214c590a6a4edca972cc39be6132924216a4854545c752d85833cb23bc4d0b7aae44cd2d4fe26879294851d2822ccb6163d5251631d8bbc487a663ee4e4852d4cc7da5b27b89173ec99a5b0ba28cf76c352603da2d4e28f214b4ef131ce4fcef0b25a6083ae4a96d1cee4851d4942bcd54753c3c1cd1a395124190a1db49314b236860a134739cef2755d0c4b8911da4ce1a3b572973d87fa2c27ef1459669103ad661a72899c366a7687b7fa5d6222f09405111da424f9629cb2923a76ae448509305da4252d18d8a4451372bfc518488e6c57da2627e7b3047fa5ccf99c351a1ec4d65a6d18cb312e73a2c44d16434c6ff12e4b4fe435253d8ff1ec9fc4d164450d31bc5332f))
(br 102
(k 9 14 0x2524bdff0911b52c043b8de4c99f0d06984a161e709478679335bcbe1a227392272f212f37fa5c9a88522c8f5888b236929bd262bc770ee8b2366f5290d29b0b3fc42e4a84b3ca6add0616e9ac3497a5a85845a2f2d89bfd2f1916e2172512ef31f24252eb79488ba4a9323a90a5a92ade1a14b178dc3c479453fc679671b0ca474daa11197f87c9de36694991b12d7cbfd323ac4ca3c8e99f1b21225c6d8c89790bfc4b532f95bad44999e3cc42519a392d8bb3c7c87cbce4e2ccf98ba4d1e2027cbcc7cc5e3614ea513d9386397a5ccf12f5299e33ca9a5d1b49c643686d52c04588b54c9174984b9332d97a36f97f88dc5cff24a9aa5a859fe99097a189b23c990c69797a36cf22e24e96be50ba185152dacc5e369386bec81a1245d097ca1642d5b206cf067cd5f71908ed264a33e6b0926a47e5af98d896a37092aaa2a6a46d4b197f84c99f2f42c94a5e67c0c5b9269a8b724d0b9f84ccb5f228c9367c6e1ae723a1ce3e4de7fd54ea11675a28b392873c3490a1a3fdf35523ab528f254c88cc2d0f28e8e8ff3ee5b13293170f9a38778590d475ce2c62f4316a8b86d434f973c6c1d70fa38eb8b9cf254991742d1928644c8445df646dfe50c8bacc5865ea19de172d1418ba1f255291311346e7a46d13266592671f96bfc486868c94d1273f3ae4b0f25a4867e25e9692f459c49dc8626495d623b3f3e6370d08e9c67e4752f7591916b1da6c0d6ef1)
(br 88
(k 9 17 0x23a7aa3e063d5fe84c9c8490342d131b67e40d827710b40e4240e3a50e12970ed3d50d4599e434ed3d51e13f869dc8d0772dcfa9b0fa1b4de9321a8b1da379168f50903434ff19e49d8275a3d060bd47c9c85a0689889b068e4fcc1939dd5640d0b3fc9990b76cfc8bb047fa1a436663fc52a4e068b0ff4365e79c252f1911950e124d45588b479e623d6e23e6b1908f2acb7a192725cb779d551b8e8c126aab2e48ed545351e798b78dc65da27e60ca45bc6c1de7e2268f60aae4a0ee4b89760aac79897242f345ae479a2e5bc6dea46c75a4a25c77a1a36ab1d71713621525849168dade1b0f1257988cacd1e3fc72a4af30b259a3e4e3952525e8dc34cf08dace6a2ccc133e4a72a3e2e14a156a12128d995f21bcab6099f25182ed1214958252b9422d0946df245d8223c9b67c34ee0ff90bb433d0b45d35a18a6a15350ea3fd8245d565f0d1294be124be1a1bc8322e42e54bbec21755328b73a82b2973dcbcb725e8b46e1a23a42d17949172de43430de3b96e8bc6dea21e0551b4fe3bcfe2655d1c1bc7da3693598832266f24d4b171139f94a7cade4af11f650cb384859ca52f0b394d0d1b72832c242846584be48c8933283fb3cf950c6c7c90b67aacf192893b950924e4a4cf81cbc93a17252b2276a1c9448cd5f228c9b67c6e1ae7)
(br 81
(k 9 14 0x11723cff1bc2b6f937a4c7f9099388f8bb3c24c8d8b91744d337f8cf2166f47917295729711e1be36164633acf97f845e367fbe44b4fa4852d7fa5d2624e42e5a8f08f11e8da5c6c9392e25c8f20e5aff67ad407d34b3d261d48ba267711ecf5091b3fc44dfe8d9bca70eb1fecf2c97a8f468ff11749d66cf4191726a85cbc3799e8f2168b87d52ae42c8932f9422173f3a906ff4bc643181247597a5c465ca3aa4ac124a96be4de25c5c9fe489bd4a46c6342c47bcc304f93790d45d1b4ccc6ff468759f23e4eb47c5c7f8b9a38f94799c21b274cdf27710b5c9fe9749bec899ea1be3a14b1792889bfc7d8ee25f334bc2c315d61bd7a3ad261bd4b179683e4ce6f11a529262ccdf178dbc48e9438592130494c2434b942fcb626143afc4c85a273f143859294852524b2d898afa24858dd5c49469476264b475c9617473b840d09a1909508ed4961b4925aa0c7484a1a4352e2d47cc9492c26923ec84d0488cb497629642c98a968694788f17d2ebd1828487b24a50d04f9a492d2134162a3a7793aac9aa7a396325263a42e4a495f20ef0b46c3e63a1de4b275581f4fb8cb94a19571d5c90b23a92c6de24bc41c9c33e5e93c0c96a4b0b1423e51a26af93b8f937c6e1a05985a363e5f72d23688b9497c35fee7)
(br 137
(br 46
(k 9 15 0x8f0ff4ba343d51ecf045c852eab1f2b72365c9fe3cd1b3fd322cc76a3c7c9dc974984f5ff213d56e46d353b48dc752508960bd5574109ab3e1a3fc8f7a885a3c8d24c7f9723d50b47b3c47add6a3cc7ab3c459427724a5a8ab9b48b7aadd564742cdca5856b110ab5ac24a9a5e19e8b9fe3dc44679332f72c344a45597247cecabc2cb7a3eff9c8504af0b26acf252b7a188faac47d6f188ff1ec8221a3de6f54bcb4a38ee4352e3b51d26b0d2723b5828dbd45294775c95564752524b0d1564b61a3e636f55b925242a4c744756f1b23ab924b2979c3c7287cd866a22361968909242951a3fe5e8b0f33fd8af99e9294f485a3697b948d9f25656997cd61a1668f0ae5390b47a648da94a395351d0b24ea3acd1e3acf93ba4c419264b54747b3c42d4a7599eab92bec1fe97a5c458e2b708b45e92116b79ec358a166671dc8592d7fa5c8e8f64ed2eb7093294ee2ac96c2d174b92d4a51d5bd0c5bc6dea1ec3d4ee15355df31727e55df3473fa4c3baac4bc7b3d5219f9d67cade4af1)
(k 9 14 0xab50d2f156f30f9305ea126fb3c5668f07dd1cf54999e67094c3de6444f30f9929da294f5a0d7d563cc3cd25878b93c50d90a4c434fb44943508f5478b53948b46aae8e771217d875cb5e224cee0cea1a0d9e47c5c7c94a43de6304869f3593ac8f08920c8b38d0c8488b90bcd56a70ed558558f72d7f8b91eaf12a6ab16a7db3c49c5c729192532d0ea47d1f417abfe72424afaad170f596b3e862beab45c5ca1acf07b9687b728671ee42ff888968ae4cbfc86b3c3c4e27b9788ea530f25309072d0d4b1f73f55941474e55c8e54fdff210f5479213d5fe11ab5111a1c75572d79a5c379425a8892447ca2d562d48e91196b152e1124d94a6f2d4315e286a5c3151229516ab9088911d4967e494ed8d95b96a8447ad49088b9481d6832996a5c388ed8d9414a65aab7aadc3cc4ccbdf6295423cd5622de22969fbed0f3c51e24cab0b3799568f12f96b3e4e1e62e56a4bc529fef37d893789fc52c4999f2d5a92d7d8bd78a3e2e11ef53fc7f8b33acf94988f67ad47f90b5292d242ed10b47c952611f2567bec3d4a3c9437c767e759f24954af1338485fe1bde6fb2d4f10e5448bd394f5478651c516ab53845c84f51d67c88323c8ba5ad42ad2946e3a54e4a46dea24b5386c3c47906474f50cf25449254750d14af545bc56e4a490aac90bfc90bc424cb78787516eb578c7497a1e444b74bc4996e88a5e8b78c3416f418e878a8343282f39088b94878a4c78a52b7282ff9cbd455852ca4a19e7217db94558bd3d8cf3a8ab4bc55bccde3c4f52528ea17431ea55bcd26216f13d54a264f333c4358a930e2ab132849167b05ec2d1e7887b869d62207d1a475aaac3112224be1a711571163ad54a79ee2279c841d672505e6f57fcb52e41))
(br 144
(k 9 14 0x10d3fc86c3c3fd322871749bec678cf5c8b7126cf7fad4308819bd123fd3220687d1c759f3174994321b33117035bbc420687d1d2623681a1b193ed9e40c99d1dfe46c7cccc294f94999f438b8a495f1721e7d9dc5ca9de68d1f619efba18f1436664252f33c78ade061e296ccc8c9e3037f9172930f0e546bec87846c3dea72ae44bd178c9f696bfde69712b5ba362132b3ec4b844bad6f0f045a656f1ba185ba863dd34506870914e4bb045bc6e0621e8d9641ce1f433ec4b91b1f79aac8d9e62de867f87728697858f58187fbe4b31724f4adc7dfe97041b3d1a29cb74590b2e4999e6ff4bd2d6a08bace365c9fe931e64250b47d0d3b90d5baac2e62e1565cd26161e71f7f8ff42c99cbe1a979684988d141ada86938b96f1b0935a88d24deab9044c94f5a1879c9496982f58f91b40ca091b4362aaca39565bc361e14572b14a1929679567f94153e361cb41234f979cf40fea1a64a524e3649d57252162365f0d7d8b3126af037a254a3fd3251d266714a4c8f550c7cc95271715625e85a2e895290b216819d7471d717499dc5a98a4be1a7aa5c23b43878f54f5fe4752f86862d34eb81adde25d)
(k 8 15 0x2dc859e68f14a72879cd4e54790b5c9fe26b3386a5c8089784a4a42459c6cff4c88f3fd1b5b87ca345b9668b0f94691b3fd0b3cc85acd3246d6e8f2165c9fe9796823eff3f9352032d1e6a9c951e9914584a227c88f96a34495f223e12b7a5ad429a0640d1e1bcee475253fd031170d5b91d4352ef10ff868f95a90d6290929b0112f0d729254344bbb5322447c9668f206599e62b8c6975e80caf3459dc222637f8e6a71e6534c697528469fc2ce2e8f0a631a1a9767bec264a725d43319012370923eff06584a0247dfe63999094445ca7e67c741ec8b1ca97b487f1ed9f0d818424f93fc6cb97984bc3566e7)))))))
(br 121
(br 98
(k 9 15 0x9909ea9612c914a284ee14b0953bec4051552932405032531553b9c8b98e3786f5856a0df09648f92c3017391b07fa7e4e53c25f61278aa7c990a58ba22132b322ea584b243e54a49d3e4251153bec4c9f246e2a4b53f46e22e704cade361417cc5446c264eab9e9ac45e4a11ab511ae78a93f49d179688489aa64a580cb4ca24a949f42bca78aa348aa4abd20249cb784cb69e25b092631518e47957254491510f46d275594b4d24e948a798a3449e2a85a2f2d7a82cd32b513580b244264e8b8ee53bec8aa02e79791740d1d141559cf151ce08da2b9e2af908dacc97a959229494be5f646c7cc9d57099e9e45b9fe6388d11a7cbecc95292d474968b78e896a3a7f20d3c31e3a8910f8e845b1e5af550884b24234ff9ebec1bc861fc8f2991d459eb0f539354552d4748aa6a929418e8c7116b796d3c3e64e102992348b538791f28114a8b5bcf43697a4b4fe4f5252832d28296c756e4748ed0438cb58e892829aa528e8c72de5af555c4c479fe2258e1120be89639093bc6c2258f1322a89a1327212928c74ccb5560fa469673d0b33e64e96bd56a08d7ccf427e128b888bfcce89266938a18d927559ddf6a304cbfe2a18e6f8084494ac73fe120814facc265fe2351e45c3e903274f84fa056f1514b2de363296147be56a2842256e23484a84ef1b0935094ac787892a95090778dbe5f6133312922858e8908d509255293e31d331511211b1b4f9155291b4cbe5cecd)
(br 92
(k 8 12 0x13349d1711ac703cccd1aa70fa9708d1f4f258c3c29a794f8aea9b193e86d4cc90a6c4bd273592f534f3194684b881479b446d3e7d27e8d86b45a367a2269ea1f1513e73acc26d3d9f849c4d16978ead4938da539134588b468b1116529b45888ad051790a363214a6d22622d631d11d5062658837d051790a361e14a4f9b53d0975584ba147949c744f5134862a242a75291310a2e8ff38c852e8d5abd40ff9ea9ab539cfb9086d8a8529b48a90211599a8d264bd5d4f54a7d8c8930ba42a16ab0a381a271925e2d47d9e8a385b9e3ae514242c7ac4c588c189c551a44ca5a27154456a2c40fac194c4e1e45d0f0c187a3713445f60a525df72f025e9715459ca8dc4c4d62a1cb3112faec54e28885754b2fa69e4408815288f1dcea2eaa5454e53ea8c273154694d52ac632ed)
(br 80
(k 9 15 0x7d1634d2344c51b3e91ae711719c2eb1c97978b31330b89cb48592d57442d2c4bd34799787b234a5a8f0b8988d1f5631906d8a89fc9492d347c927809278c96f2d0e74d86f43c51ade9f1d8d94d12f28e024bd1328e332d7fad4495ce1e4a344e5a292929f61228d2d097d2546e78e88d46cc712d52a967925e45d3b46a3a2172d474f24bc55c2c7b47483130b726685b1cfa29cc746a8e32e505d858f64b5324b55623a8525a8ead4639fe7d25a29e328d518b516b1d11945a34ae9f56231c7d2528d09fb1d178587f9f6825051746cb443d2d5582dcfb2d16f0f63a371d89bd48590b92925a79ea236215fe9f25a7b2de3240c8cc25151197dca51b22a0da5292e798cbfe5e0f74947425892990773d67e8ddb41de7eb723626eaa555591dc9b928b716c3d9c50b8c941575357a9e49292d456c24d5253b9292527fd05ea5d0ae1de3615dfe5556114b49409151266d478a5558479eb2721e93a1272a9c94a629f9dcf61148dc756e418987b2cc8116e9b1f6559dca08549671396bd4428ea46cff318974096719519150779f9039886d93aac928ab1cafb98c6c988974c5278cbfd62ed226295558791b9295509acc5cf0324a1da778d98f0f8e91d18f2726b292529ac4c2958e0e73dcd63614b2d7fd2429463accca49c9fb9cf7258492d4948fbfc5292f42e4a8eb1e023fd6111749e3611a65405fe2628d2658f2d29e4d88953c9723d8f0f11b0e24cb1e622528192b9e2acd)
(k 9 16 0xb13244951947ad50f11958bec2c68e2028ca947fa371507aa33153e51f475a84fe263c99b4764852c951928c9fc4ccd7d99c648f519b2987876ca5f67713f7f889a3e9fa3c478fb1b378891ca7ab059249458bd452ca61eb727e2d63e2d515978cd20244af438ad65a16b1f4bc7d8bd8c88f9f6cd80a068a29476c6458992f5949332662363f3d0b73e96a5292d1bc5746c84ab85ad056e2bc4c3b54a1f5015a9014657b2f232b17fa5c296324bc92a96022c4cd949093ec5e915668e5454fb311ca14aa32c57b190fb2be7d9fc9636e70c93e8c11824648946b25ca27ae70a699d1a3fd293ec64468e79e864bfc7fcf4fa18e7d8cb9413e794be32ed5288e90f8a84bce784b95159ea247d9ce224449e5562259325192324b1a133d35947011024692e31cff9784248285898970f61f52e85063cce2a72a35462627da247d18e2268a7f9144bce63fcfb4d1824683d9f673449c4f3195e8bd1f4a53e43e8811368d1f52e52c64529f23fc8b2c652ce26b099a968184a8c4693d504fa798ac056a44c2428d52c6427cf24cd162ad2e529f2b5035d2e2e49e26c9226131529e58f0f7aa9c224815e82c4caa2af6321f4589942c64a8cb94849179690940472a4b1993812cf28925e81a286f0ce3189ea4ca337c9e36bd2124068a24d178db35f64b43cc954522e9a8a59ea4b1b2260ca918c9191f7253ebb497a3229493c6cc73e844e228f216c744b944b6169e876ca51b14196b1e26f521229602cd6480df2fa7a4ec703ea648ca958ee5232bd7386682eb9d2f4767b0114719040cf6021e632175ea4bc2e99a49cf3010f31909f3cbd6c28f27a8c9ea8b93d1192971540a7c297019e9ea27e328f93c6d6ab3))))
(br 91
(br 98
(k 9 15 0x14d4948abfc9994d9591b4ad1792be451636969293e64b09117a1a66125488eb4c94c4948a89a9c348b82255709222ff9585a94a4cb9cab8d92b45c9988b266370d0ab958c92d44fe56aba18ab8dc242648f24e36ff10d475cf033ccf43e4c939e5639c84a5c7896a43509649ce73a98e73ae861f27fad4449fe86bc4758a5c3512c91157fa02e70894f4d64551d1619ebfc96c0509434a6979984bc750d3c428499252a78e89986898c7453c34f2e781cbca29fe3fc55c26362527fa95061562ac7d0be7ca64b5adc6c4c96a424ff3ecad262247728a94cac64a1e294997385aa4c9955c6e8627af118f091ca4ac899694d9ebfc2665a78c36665255527ab9aaae72770f14af181c84429121154f666ff22a7ca971b5a917029a5c832d5ff331325a88955c6e5a113174cd031221750d44c6de2a321a29b337f8a52644b4f94c9295295e83286998eba9a5e1e40c758da7c88abe5035320281d148aa1e28c47a65f31b27a25e5aff5a84ccad0f1331b11b8abfd0d1128692b4f62b03738ff11275c3c46d2548c342264286c0de2cd089888ff434e21c54217b150893fe373d4749da220e311849ff2d5587caac7cc6c8a91196bfd6a129a9c344e6a64a61af9049be69e46d2544c761e12d4b84b8f67148896a95174f0975a8539c5233d14986a5a0bb759090d4b4e2888a31f2ab92a25e21132d091266222f6133d15694a371d1424c92f4453d4b9250aa9944c35924b43c64222e524765b431e24752da9ce4458f95ac6deb13)
(br 80
(k 8 15 0x10f44e4a31cf197d7497a264951b12e4dcbec72d1197f87d588ff4046d5750397d349791b3e92b4669a1e35d2568d91b84a1f4d9288aa32ff11f4ae9a92a36f91fea31ff1308f84a02899018d91326d197fcbe5a3c51b0f98da8c8c880a06e7a294939e3678cbc409e28dc4e3ab508524e36264b52827d8191d16a4b4fb1b5193906386d78ce63a4664b3f23b1b22e4c96a3fc8ba535318f1d18f413ecb626f508ccce1a2631d4cd1712d3ea3b1b51892c356239d192367d18e8d91b96c048aa5aff22a8ec0c2665a40dce4ce330d97b948d88dc65fe4ce1a40c7aa3286c6d4640c10a8accd2587c34ff10d8c90d4961f1b589190a6c6e330d21a25a7328e32ff193039791b4352510a5a8a4a4b0f4b5193690d3b9c421b3f4252d3aa4a42b249f9259688ecb5298dbd626ed)
(k 9 14 0x8ca1e3050f5883064b13649f44361e1830f5889919e3d5827d2424c6268564bb4869d610d3fd033eb25822370d58b948c90f808789933311d43e671b8690108ec3dd70d9288a8cb190e30d1e325589151ce87c94739e26491d9283abc4c997c3532cd2021d61a334e73264a40497c3480c244bceb649cf254090d3343b52f1939c80a264259ac94288ca1e64ccc4bd2e46dcf0919a54dce3350d64c95123043051943e6681a2697084b34a38d8cd81b9c4ad1ba98ff43666494858990d4252566b24fabd18276a4a23e98cb4bd11b40dce4c52578b351239c4bcf251cb451af45361ecd8088192f446262a7132c5071916290c3c7f92528e362629ec5606e73e889a5d0f0daf17aa943ae1240c12198c6dda96bfc81889bfe2a368ff4b847c752f3fdd6718c842cbca323a7911e21e858db36023fd0311f1313242c6dea405090cd2c61e97bad0344c809ea3d4da3d54b1b23699a42899217284c53d888a9c669a7909f13266a39692146c9cc4deaff3ead455889b24fa324898f5648496270f42b05da46480a1a1f582e710d60b25ca1d63258247a0444e1e28dce4bca322a60c4e328519210aab3262628a4250f9290f39e2a733ca257a206791ff1307d3b52594c3c40e7a3d4ed909253b4f589aac7f9255e915212809ff3322a90c0e7ae73c54a21eeb14a75c64518792067a3ae3b0111342bd44094a759112064053d99a27153d5fe7d5a821512bd1fea514a1d7254a498a4b0d3cc3c84a067f94386b9c40c86c9512c91d64c886c95124954af1045bfc75a3cf21fea2c050a3ead59aa7)))
(br 96
(br 98
(k 9 16 0x242978f55187a9ee26ff086acca53c8a5898ff51c2c9088aa42978593f0f14621b63146eb3185846f28e5a1be1a9785831a5ca713218d1aa37f84b89749d1b2f21a43444bfd1aa34fbec7f822f3331bfd464b51b21618c7d9be2f0d1333188bccd46ff4c888a344551a96a0411a778b88aa1288a352d93c6c468424e28d2043ed468996bfca490a46c1bc9921489206660e72f7dc9ed222481968911cd1b0d4fafc3ecf23d515a092521689d04fb36884d04fb9e84cc9c89a9c09729e6b5389827e8f43133535fc3c2868594a4efb868991f23fc89a2e2b4128e2fc7793c243b8a1ca51f4b851bfe4efb4685fc2c3c97e8989f3fd472721a88a127710ba1946204a514a7fa228d89a5e5aab07fa962a456ba4442bb2b40d3390a5e42d335fc551a4bc958a7c45f64cdff2115642c99bfd3e157110c6ff4cafe5a1638dc4446a5613346a062ef922a88c0e7ae7)
(k 9 14 0x29c7f90b089a5e32ff4d9f444d337fa162167d2172d4b8a75592144e1eb90fb588fb338ee0fb8687d8cbfd2e42c42d2f1912585a1227c4fc5e1ac909f4be323284b9961a45c489129f92bec27e4a244818c912e7598739131510a4492f328e70e73ecbcff8ac64649f628dce44d57250f612ec90cafb9793315555c4c26df72f4284fd2d134bd130d53af44a51b7d890a2a9b22abf7f8c92acbf09b29d0a26d7a42ccf3ebee4a0cf1ecfa46c4c25d3653d2c1367d92858c945994f2f32890a5ea742bec54e261e5334dc3c4f8ab3292f46825e5e9b0da59a64a722a46a8cfabf8689f1f444d0342d56878a344d2f07995c45f6a51369e84dbee5e19efb42c52a2aab21667a6e2644d0f4450d21b155fa3572ed1ce29ce77d897b247d9929b146bf7f91742c22ea396bfc25aff98c541163eafc40d1364a9dff114481f536c939c17aa78ba16fb928e714e479471714e54d1b4f94b2f102528cf8987d51c0ca38a34b89f13ebd59c2e3242d032fc8cbeced1f6232fb5f9b48c845d0b3c87d4bc8429c9797c65f640d0b1fe85c85cea51198192d85896c85f622685a95daab5c88d15651d1b190970f6a73e91ac909fa38b929e5e4bc97a5e1629e2e484a34bdfefb08b9fe894f87b3e889aac9f4288da6cab1f68ba247d46afe1ae51332267d216b95289f2c44b94e5ca963246c4fc3424227e867952ae61e10d3c8a589a2ced1fe87852c860629626a75590d0ae4bc2d3d025d332d1ed6653c4d921d47f8ff42e9a3fdda4853542c588ff43d194fccc8bc6e1a8522e85a364cca35351b7f9f57ef5))
(br 81
(br 141
(k 9 13 0xf51ff1911c4d90b59885ace322cde2167193d49b509bc404f94f85ac059e2d48d11aa122a4f5317287b7a9f4264f6c57fafc3787ca7d7e18a52c94ed2d55677040696b35a9011330d5f876a845e93e3bb15562d4a11728c9426f1667c98afb18a21acd26ac54fafe5e2034b1031925a8ca84849323e466a7a2ce5a8ec056abf6794d1ea50a642859a7ad24558a4a7a9f5f93d7db15ff270b3448ee235ea314b31673d1f27716623e96f55a8c50fe2ccdf4f1f27719a58d4f3fd8a8911252966f5788b90499dd8af919a56cf962a2431acdf611a6f0e635a7c38a4c7f83ba7c936291513f5b66a242856a24d8a4050d3159af903ead53eb30929c4a126292a7a7d5a8509bc7fa1b2d24af166b3d7f170cf0ce9919a7a9bc10a6f668933e8ff19e6f46c65421bc8d24a25a8ea2477a0b155642c4695f62aac285ca1323e9ed8a284c566bfd7ec70fb1f61a3ed251f28ac344550d939fe9966854a4a679f56a07d5297a3ed9b191124745497b15394cd3ecc45a97a1f54b2504c9226f6686f5ec353616b2d4750d5c83e57f1d119469255263a4be1ae510a929254489aa4b090df0d6789ac650d8ab3542e7)
(br 151
(k 9 16 0x4044c89b5ec347284dc2d4ab921a8590b44c337fb143e99a768cd22e394c54bc342252eff216c74c88f31c63a6d1aa11d685880acc3bac2a140885d1450a0262d851e42c81a169f5c8c518a538a113ec54bd3c5c9154458a89cf45390920250cb4634ba6dfeb518e284c72e60219ea111742a5e1a047ad497678f68111a52b1cff898812e42862e4bc242d4cd4bbfdd61fe2d4e54799c379dcc71da39652285fe334e50faed638e53b5724cd174b4e586a5e17192260fa5a91762a5c6f758cd3160618b0bb18bd10ba68593e489cf48b94e37c351a4351345d0b5eb14f242c92a84bd1253e972a51137f96185b165af1252638c716a66a06020df150c53b52e25e2a9f2127b22e0c6cd4bb3e1a284c5155a6c344699a12f2d11a4cd561a2828d1ee7b157f82d5025cc04969ca668b52650962bfdd621acf0674cdfe788a139496a12cd409727b8987fa84b91fe27f5511786a4b2d4090d78b3425d72455e24c4977fad425dfe78b145c83da659a1bc378f69962b1e16bf0cd2f4a53164e5388ca1b6b4b92d3962e25c25d3650966cd3145c966e5296161e21f5feb516a2d4bda2a1ab311725d6a16a977689745dcab91727889749e1a49c728f984a5dfec54f8f1434b912d938e575c5c86a121132733896a12728a1938b9284c54067f734b872a2462a1af953bfcc6fb066a86121428131cb98089ec55fe395151425cc74509670d1fe669665ccf47719a2e4ff72a246690d9f8f24f501436129b81880942810b35eca472ae45c97a27f19669caff13627e9698d3226c4bacd7a1ccff72c35f6e7)
(k 9 14 0xe746462d1c3fe9e2d449b168f132028c8cd5098a75c5c7f9f6738769f463a3633330e77f9193ee4e3e501145669dafb1f675c662e2631519a5a98b2129e7ac747a97a7699b1985d8c7d873c745ec660616a62aac5ab3c8c9eaff898b539ced0b973c74f523b1985cfc7d86696a62bee2e16acf45c6696a16a9731deaff898b91178caf41d53650b343fd363fd5745d478cad48b8eec5143a08b93fd6a76bd6172d1fe1423fe66e71cf1d23a99a8f198187dd1ccf05acb5eaff8987d92d475ce4756ab9055a5e9e2d4eec50992d65af507ac4e5a8ea841f57251d4b50c6616142ff40475bec235423ad73198bb9442d7a1cf0b5a87dbfd8a16aeb9390d18afb8b84c5cee50972ce32bd13144a325ca946791749d1d809271ff313e91d5cad41ec9fa970b5f9e2485177db149246440cff5ac9c3151d499563fcf7131ca5e8ed1f72d5289925afb62c2cbe1ce5fbfc72a24768ff33c3fe5a7d5a8b35ec645ec3447485cb56a12d85afcfb76ae425b1714f96bfe263c52d858ff42c56e5b177db14eb111ce21267afd19212e71562fccf2ae024b61aeb0f98690d73bee4e0b116a5ea7d6607d4fbc54a2f5f36308123d0d5990d7cc9c18a3cd2de213e13ef1b1d1c4fd2df6eb8b869089789425fbe43e527171625290d5f90d4b5193b54223d6acf0f53b54262aae26464408fb47d1c4652d379561f28f1f275a043e5f62f65b0d112529414b5d6aba39dc7a97ea09f63ae3223220c7750867d8d7e8116a5e98a8f96c5c1422f5674f4095622472a84e62050d4db9c0fa669be323155619a2cc932ad8b475f8b314a9b73b1e1725)))
(br 136
(k 9 16 0xb5216c714a5aa1a4cb9c3aca6a18b513ebd478469daa5276bd3da9c23d6a42ddab907d8594a13e8f5a82d6329f1ed7ab32064ec81aac62bfd4e27c8d08db15925aa662e2cc8d8f6a520640d1b4cb15ce095a067b53af4738b929c59b9cf6a51663fc7d9fe81d1c3ad3e7fa9c2329f59c5d1eb53ccf45293e4b9722d4f139cfb539363c48a94a75ad43d9d6c91320a73e98a9952b9c44853a654a75bec78852b159213653c545ca94cf5a8a7265cf63398e73ec52825d9e4fa3d6ab91f67385d18d2ec5a19014344352ec517286886a5d8af116a2d480b950d538b55c81ed16a71ca86a658ae71da2161a14ae762bee063ec1ed7a2941f61a9921a897289f1ed8ac914ae723633c2f6324da7d1eb559cbc0f144a9438ad64a08972a661a1e4f123ab55c8a712e44aac9f12e29c5593d494b2a52259231c4b9f52529de24fd2d25681a2c81a9c85c95ce7b12d869fe31e3624c86c0c63acc82434ff46e7a95886b24559fe63cb5129962c8429d7a2ad6a324fb09347ad429d7a1268f5a8ed1ed4b191021cac92d51e78c94fa0ab1ee6a2ae4abd19229632e544829c8925a9b4cb2425d661ecfb3c54ebd8682ac9752bb42172d19f1d47ad57227e7294aff16a5283894c674ba4c1fe97252869fea764892a9de27b262264a73d845a9c99528851c445a5a7b1093dcf52e4b49706996b1d12ab62c4c1ee1a5c90d11a44893a769fa970d3e8a6c3446c050aa97284ba34a1a7c8ec047d126b91e225aff46e02995a8ab11ba98732ac8ac6c8dc36869f28659a2627cfa24e9f9287fc9cc7848af21313539ec25c859ec63a190b418b549806996b1d123daae260cf2d07596c3496b1c8b98f1b59a658abf)
(br 76
(br 141
(k 9 15 0x7fc4ccd0cd5098a25e67a84c525e89ace5ab50ff3d6be3351314a9b216809eab337b245a8a166890a7a98bfdeaf10c57ca0214dfebf276679fe66a264050d9787ca7c89cb4478734fd2cc51134be5a27e96b35a89dacd13334669134bd666f22627d8a4bd674b648a0c4c9693ec5558b33fdf627ccf19e55c4c931261029f629eab35fc9c2259a22a7c94b2b296f5224c61b4cd49852a4c8f0a1325129f628f933c2d4da935f8649f6ed07d788a5cf592f509f64b14329ea11f4b3ee7ab508b24d6a0ae9362afd671725e8990d668a511d8987fc4c7996b155613b4be1ae512543566ed10943542cd648a111349b161e1135592624d66c55fb1c8ea2a206e522acd9e8b5294cd0fa939293b0de64b361a24a86a4cb55f826d9b252925f9255259b1d1318a94972c35422071d13d72c5424cbe18d0324c7344c3424e3a2049386be58ae7)
(br 151
(k 9 16 0x89a8484b24fb2128ab3411a969094552d76c4d0350a02e5067c4d035082eace02b512d80963326128590b59a06c50cd0fb8b9cec57c85a9cf2507b9689f49ca739e4aa18484b542e523a2fe5ac525a5097e4f566b58084059eb518a9689f2ce12c90cd396128bbed1f5307294a399664dc2d421db0b425016488a812e5ab3629db0b5f90922a72a5a8ec050373b1c455da14b0917f153951226a769cb091ca7ca63155084dc7c26cbf5ac547d86b50b960245473c0c3d94e12f093e45fc553e16a5fc56265313e324de7d9ce73212968bf908b525cb0a7a81b9cbf8a98d8aff0ff44d0b5091711744e4a44d038ea856a27a89262a14959af10aaa58632cc4ba4e8ad557e4cd2149c4b94f3f7d8e7055789ce7da9c2f8f63ec39cfb318e655448c739d36a11274fca712d5562b333189733d151eca789afd9a22ae73ec7388914e639ce6513dac91f52cc7a4a427d64acc22b591f673d244792f2d328c72ccfb14b3ee2e4b9ce6b44a85ca12f331cc72acc3fcc659afc225425f9134b863afc9759cb44f9665385325ab318d2efb16629c1bd16358f6b381b9d8b0d)
(k 9 15 0x2d4c54f5133347ca026698abf0b53353e5387dc04cd12d809f2c55f94c2d4e24491321619c7b84b35423ed0f44d8a7f10b0b396a73177dbb4324fb72889b258a0db4742c9f33c679fd6a19f096690b43c44d175999efb7690b216ed1ca7699ac910995a2e22ef53e626b510b45dca669dafbb0a3c85a2e42c67c4d927d88a8b390c2dce43c3d96644b24fb10b90b9c4f89f9394e43d154b62e42d2773afd8a33c9f286e71ce7b0c94b51244cf6479fc5f8a733d9242dce53668598f74b43c3696667bec9384562e93a84da45d66678f6bf76c3445e26485135286739c5fc5d6a113171ce8bc34a3a2e73c3d9af1256878f919278a1f4789886b3466a26c93c59e2032b73819d4a565cb1333429c3c296b37285299ea166b24628cd4d83cb1429b9566e70b362afc6487b07d96acd7eed85b1c529da72836b9562294394db271cac789850bb57e44c90a7a899daa553863c2d2b0fb84cf431e1686c84939f6454f9958c785afc86a4e23a7ca054e21f0d2172d63c4d8aab)))
(br 141
(k 9 17 0xb5089a4d6aa91ce22ceeab0ab8a9eaa5126638ee2d4234b57cb9d3ec519e6390d3b53e204ed294338fb3ba7c3b9741fe2e6390d739ae5e23a529ca86917769177a98c72a2a76a327d90d73c0d6231c3ba6681b9ca59f640dcecf10f3b92b224778b91952e4e434adc65ce9f66863bfccf18e3d494a629aa82ed3baae26a121e234932264059ac90cd49c3d8e40c7291a4c63a869e41f7358c87da4e4a24e1acd73a6c6788b55855d6b353253e2ae73a7c9b998ff1928ab9c739ec3d9ce678f57f992a90ff435ce9b1fe24a729ea62d351d4364e3fcc914315192cf8b9313149ac35ce9f12518b093ee4e3150d73aace622a63bfccf13586aae2619a62a7c3e9124556317162c71722e5255a99a3fd8a5142fd0d5386b9d26bf11337a1e2c47ac4d560ff8cbb449a26599eab50b54993e47059936b5284f22cd621e30316ab36687abfe266f338ed19a504f510324e32cd378f513b504dea6c65daa10f233e26212a166b243353e679fe40d131fe67a4c97accde0cd59a7e96b527a588b50daed33e26ab05899a937fbee4e1270f152c9066c259e2771333526a1638c908d5089e9ea793353e7308a99e44a859a3c4f958a4c4f56a1f6bd1eab53c886a02c914b649f73d668f158ace2e8f)
(k 8 14 0x156a749c5ac5c2ad8a4257a3ad6a22eb522ebd7d8e5324c521611749e32b34f8eb3e50b55ad411759a7df62ce16bda59e40ed5098a12d474d56a9f2f4678e575b24e624ebd1ca5e98ac92166795326d3eb559cbc16b154f90f425154982049350c259e13e1432743d2643d03011430d758b333ca3a2e937db341ea5d3b4cd41887c54f921f0b1f2fb49845c66c664efb59ac43ad9258896acc4b54b72bac54af4b1858728c96692776a84a73d80da791f68e42ceeb516a5e9daa90fa11993becf159ac40da6f6686d1d7195a9154fddaa1498fb086b9552c92d44346d7288c993093ed9a2972b25f613d440c656a1f73f4b5daa16788e9da3d50b36b9493b147698a5a8895ea9d5713)))))))))
(br 89
(br 141
(br 100
(br 102
(k 8 14 0x67a6c4f52591a1c84848e7a957684399caf1224a54b54b3c9cc2e4a7b2121524a99c7b808a14242264a9ec055e2822264b0163bcc22e89579254650d48886995524944fc648ba5e8e9254f51d5e89e9f683015a87d92532c6445d25448db015288092586d847b90d043a0c0449c24da40445d2d372b2b1917a9becae78cf49d9759787bbed9f1919e8bc1d2a8f24a4f90d06567a1b25489011073ec9552b71361d526479414386724c5053e3aa3c504ce875a88f11742cea9324e83893849f67b2823d9417da1d5e2dc9f22455d9e8f28287083b3c83c2e4a21667d5e127d9ece63dcb710e5b8ae2dd17499ef3d22e7bbed16ad)
(br 94
(k 8 13 0x7f16a8726a9c8b5939e29f15e5f8ed7bc2c1f4794f8789fd2b1710113f3d3e862a4c9b4083dcfe9323c9aa1d5a2133d10e3ec654a490b0bec7dc65099a88bc4501969354c5197688f12a4bd1721d5a7f08f8babe1a7517e4bc39cf45fa5e1ccf19e99e6e4044aad44a97e29a8f2b4c19ec264e17e931bc86a7a9f8388f17e9314b2fe16256de15a60984739ea7e2f3b2128395e4fa265f90e4dc8713e9ec5ce62264ac1e72091254fe4793f170613fc1c57901247073fa1e963ccabac6acac2932c28993b45cf3acdbc79c7c79d964f25136394426df2531522b7)
(br 86
(k 9 13 0x222ab24acf29e9bbcc96a4a9ad4c90a229a890bcd3bb29354b525a99a412a3a91687116b7868872dced7acbc9b88b24caba7837d3d25a4c742128f24c8b9e8a9a5f3d26b197687312643abc4992a45d354bd0e7f25e8b96e8b868498fe4d50f530f32bd9433d2a5fc2e4a2267ba3c499fc3de928b8e9941e2930c28f24e7899d6a24c37a3d521ee5fa4d5e06f85a3ce612b3714b4dd2a9b0ed7baacfe42c932ac548ab7589e571214f5e697949202a4cb63ab745d5c7683cd273741cb71172dd165d909072de261fc5ba2c495e2935f90342c54cdd07116398f141cff254a82dc8b84cf454a4f2d0893f9f61cc9eaa603250a97dbb50f410e6819253d55242d3b495e20ae8fabc2ba2c4064a849da7f4382b9cc7aa4aa90c5848f3254bf929fc5fabe4e3b4f513623ce7251da4ee7a1bcbf3c485d2d23929fc5fabe0e23c9311349a2d6e475351ea8ed3c9abec9a8959e9297a8af8cbb5ee7b)
(k 9 16 0x4064ac50c58882d58b11424dae50b73cc9f4beae1326d2027b9f4f6f52a64ed17ab854c0682133012470745c15c809ee96a505b8f72383a022462e7d0f33c6aeb57a867bdc123271539789f60bde32fb0738c89b1ee470716a52891294993e927276734ac25ca3d48b96a1edf71112214b889ec8f5284f8f67322d2b0916a3cc7b4a94a4c9744987f21de62fc8b3d96e1fc2fe127d9cd3e7d62cf49290142d328b9132af0b08b5b9e62a4f74f293173e860932f544541495ca42d11222910f61ef1747a9445dea45a658a0e74b227270f780842d1ef77aaa410e7ba3c43a6603415acb4478a95b844cdea94c84ca845264a206b75087b11eb7548a931d327d728ab27c7b8f72fd3e5ba44979ee5f8bf20684add16996289b2263c4a97ba3c7a98a314f532a656b1d16e608734c89b27ca113e27e4e2fd3d8394b6390e2127340d6e9116e23cb73eaa425e872787921ce64592f13b85d2d8e997283ecf647abc9e9073d91e5ba4439839a06b745a658a45c398ff6509f39cf50b27616e2e195079287f7d9168f12f42d8e42c4f45a641172f438991be16117489cd3ec1125398fe4584f19e731f6849fe4e27b3b42e0e4943e93c9da4697c9c4ca130310b48e4aa9639ed2b0d0714c8992451244cf75088744c4cc844d91383aa44f52548925509254f53220f2543552e50734c87bce5224b47b16e534f7294e552f53e89284e5ef537aa1a9111342e4a485310ae63cd61a26af77aa64578fe20e7f818253617b9ece6a111383a1a4b5454e5eaa93a8408654cbd56a21c8f10e7ba2c47a0e7f20e2447da5b1c4f8f64c8cf24a9f20e7b42d1e7329a7a863a661b030fb41e7a1ed218688f0f685a6448cf70792aa52aed))))
(br 95
(br 114
(k 8 13 0x175114a8ad549428711193ade7ba7c2249160889284956a8244ff3749c45bdd5aab1167b8a92c458a3a949bd35928a1122ad848875ab3c4d91626d7a2de1376f92c1cc724a7dbdcf620e7bc94b5116b1678a09cc7dc9cc73dc8b5590d16a7dc9c928809fc92a9b6fa0c1c86b1d0f231ee8a83556b5328263cee4e930ad458a09cc32c541ef4139894c95418a9f496901a098430a2a39c252221a56a2c459f552b7)
(br 128
(k 8 15 0xcd31449522bd0b792ab49da2226f4d4f646950c71fcde3d87f2bd0e21ac526e9ea32a0ab4a6a7a35525a0af41aa879ead4c222e56677254754517a5acf4928d59ea3b41938f52d5524646aa84b55045b8de5050e4ed37408dd9b6b15a2b4cd4887a8896ad254d15b454f6d22b424a6fa2b348b9f65664ad55082b50f4506ac5d534bd2343cf56a10eb596843dac354cdb59bc4b56a62a2a0f6559fdab2322a54839a249166ade824d1f625492af4a29aa48e4a7aab6324347aa4aad24a7db54495093d92343926cd508d523b272a515336821bc93b3c931325055a4bd116aa1d6b3f21a2831d434a6a829ea65aa2dca6a548488749d8e996284f90e7313e4389933c8791927155a8849ecb71260bb45505424f5414ab559a79)
(k 9 15 0xf52465b926c5146233150e68ac956ebd12343926455255bb347a8a36a8c124493628fb4944453549522a35e86ac5d094959a1aa6297a5a984354c52f54643522504bd5ac9c4887d5abc424a91224815190d6ab36d62d49ea1ad5146454e26a96ebd1aacd1358aab624f3b21293cd4b7b79ee49d8cf29f282585592174192a5a3d4951568b1ea78a1e5210e558f6f5436465142ccb6221cc6793e43b344f95b43c9e6a48c508f14acec938f58bd6c7c99a3990ecf28296c2cde2821fe2f2708b86b344ee2642e7e49652f1499451238ca233d242f514d9d9659ba8a48d179ec349e9ea89cb49b8f54264e3edee1ab6b8bcd6e24ecb71567b99f350cf3390e2ac86a1cfe33cde4d4f549dac7c8b713e3790e39cd6124db1ab4284a95b896aa433bc532282b74c50d4957a0de84a2451a842a49f4494148943256685193e892124245bd064a1f50988a44639564993e31e2a996284fa8c33d1649d26995a873112bd07d498f145ac43ead44c549839315261686a849390b78a65aa1fcab27c6f1ec3f95e9309937aa4379222dd162bc8b49b3484941427022de527308b1267f5889ec350b37bc55b1d)))
(br 90
(br 67
(k 9 16 0x49433ce681cd430a0666bcc96a6a25e6aa1673a5a06e50f98ba5e466161f3174bd0b3393d4949e8c18ccd41b46747a6a76ce53e25b0b27b1713d3d4ba3351e4c9ab2f808fb425030a19a8d5529db2f1251f4eda59259b9534dc52d2e5b0b72917101accbc4952dacc2c8b8cd9794b4bca5cb472cdc90a6e78a333f859bc8ba1693232ed07fa58fb1324bd5334c24e66686981cd55a2ac5359afb29a97d2c3d4612e44f9ab3da593d7dc5c212cd338ff3779db48083ea8c79a025d27a9690b48ce699132ad6289f23276bcc8c8ed83a06e514639a06ad6090b1aa9f1369e946285ab0112a4258a5093d80bcc84a322df0154942ad66d0442d728c8cd8393721707339614d483d7c7c93d8b8ed83d2c3197185cdcab4f92d25e6acf497a2e91b36023d4a5a473d19a9ea3e359572779c542469b3e92a45442d472510b51c64ea4951125447d0b12b3d88a32929c53e1f5ca3545192a8124697ab223e5a48e4a45c66cbd239e9c602bd)
(k 9 13 0x6956a749513d4aa2656a4c3795644c9dcf50749b5455b041ee9b92838a74a30e29b808f34aaf44ca3a8095a264c605745c5c254ff27798f32b48b9e63ccf33d1e3213dc6a8404c27556b3526af0ad3194b29457936bd1be16334668cd8b85793af5e6394f52b420317a08f33d20f133dc579e6255013395acd498a5a7a790ff2723a1e5ca56bdd568f2323e4ce3b60e27b17217078a87bd24459264cd3c4792691c1c499333d8e92f146cd1ee102a3968a524d9b1908fa5a3a2768b23a8f66c1c4751e20e816a93247439d4e2a24c992968babcf6022330b11e4cbdc9d8959b88fa5c1c7b87f1ef2d54a0622e9693d5c6a91d42d1e12b3d4c995ca0d24a9fc3dcb6338fb254f71f7133fa4c3ecea5484a9cd328f56b3c669ee2b4568619ea54fe24c9ec44fa3341c5463c5277b8f12e52a7f29a8a8bd9e926334de7d27a9b937495191573dab93d26ecd8aa06d6334408fa4059ad50591f502a352893bac5e8ed4099c42cde732161d49aa2a769c48167a8c2d85ba585b818bd9391d1f49ea05e2f708cab4ea3e83aeae8acf50740b351e22e839cc60c0c398431ce0757183410f54644dcde5e4b47da5888b044764e52e2e9ba0ecf9ec5483a4a126889f488a567a2770312a738caf44067a4f483c64a08819ec05aa4049b41c49a6b1947b34f29f))
(br 120
(k 8 11 0x2856ed512a2dd3ac50c54e925355420de8724c1950792a052acd0fa4d62ebd0a9285aa6697a2f4928b79eb54f533c742dd7a19449925438793dd6f636292528c8b9f641e4acf0638b8fb0cb2567a3c0f7b1c1d0d92add9a9113a528368fa4647dcf53acf6a8fb13b172ad8a1466a9e41bcfb412a6fb0a683c5d7a217412726ac5c9a9468ea0f2566a7c4389e90e9345828cfa4ab557a2dc7dcb50d117498f74f96e5b0fe3dc8745aad8a1ec1c55e9321624af791a1c3e94a9f0c22473d45adc45d26859bd9aad)
(br 80
(k 9 15 0x10723a8ca0e7d23a4760283d048c897a1e1afb23a3d65b17282112a321e2e0e52330135a8cfab72024e92f119a6a5af3528f316e799f442e5b257a89d04cbe4f5969d47a9f489a5f1d091d2e4a2467d4768301115a79159291d1f682f36a88702bcb50e99087858873e8874c93c2dc932164f3ece43e891a1c9338896a4d33272825051984826a1c93295164c92f15952cdf0b217233ec55cac713a5289f21a51a267bc75da4549b0fa459f7191f69f22a40d15a6a1b0125a91c75aa28c8ca1ad52462166f5190d5b90d23291c55aa7d12d86a64564a385a6a8ea5a42d358c8912b31591c9497a6a22aa39bc244550324707988f722c97a6aa38cbb5ca1ec19c4f7ba4c19e26135769257d9edee3eced43a44aca5e49509589ee45e5a3b6463ddf67f1252ea4626c87379daa30d58b843d14919fe4a7686aa1df6a956b3c80a4645ced0f731d26849db1910f23a982b50e3d927091234393e7d13e40de6569be4e1e6811ec6f1091ab01ad88a93748e8b0785a1d46122870de769ec48a028ea8c4f88b8e91780b548b9454664a84ab59e0876ac0415c676780e2f79ac6501065a2c350ead10943bcdf6cd)
(k 9 17 0xcf19e3ccad13ca2968935e8c11e6cda0cdc56a02728c13fa462f449b35e7270d50fe39ab59e202ad6697a2f4cda0c5c334c54399e11760a5486a7ad50b7c352544a329eaf53e28aa0a7ad53144a9aacd8090129a968879eb144f62e24b3d93af415e3390f3d496121228780b35e63cc8698a4957a8704ca1eb6918c5465e7271199785ea1e46f7729e421daa2758a66843b3492b3d223dc66a1c7b8cd43c8c3352624e9cb14cd43c5c296549fc4a99a738b87ca44cd4389ea32ed495eecf568305daf7132870c15890f23728629fc3f95f170933355e314ff2713d424f96299a87799944ecb118a79478c575879101528f22455acf3987127ac51628f13a3cd8a24490a25cac109b2264a2c5f6d50ba96a8242562ad3f8c11f61229d608f31254267a89a257a14b09089275e6fb6292d504849f6a0ac55a7f09d24a4d67abd3c92a1fd629f0a52a5aa1fd5a274ad848734cb3e4e0fefb1e68b1223b5126a84a4e72515f39bb472a2d5ac10897295a0afa6e93ab4e725488ed425013e472a03251daad3faf42241ede6a51f6ad3f93d394ad45b150e27a8c95aed12d3f91f250ad7d92d4c847b942965aad45b141f6a0b14ed4f885a3291c955a18a7aa64ed1db2572b0449492a65ca4749f132e5768fb3b44b4f64b4e63fc955acf7b8729aaa90794661276a74278bd264f2212bd3b50e282bd2644e632a0bb5ee911223de02315e63dc5296429f3d869117b995ca24b2d0e74122643b555a8b5b8869ea5292a910d518a6aa6696315ee465414ac043d52d5285494a4ac9430a2c96a65aa495414744ccb58a265094e895494f514b1976bcc448c148876a24f55287b21ad54a8ed4e8434f2951490f32d869943dcca1b65a894cb958eab))))))
(br 117
(br 91
(k 8 15 0x28484b24929cb191294752155866c759218a6ac84669ab1d78872ca5371aa66cee3303056b54a18c91d2425163a244bd3962b4110d7291d4a58b0913fa9a762449f2b41cd22e5a5c957e5046686d1cc9da2d5b25788cd3149089723e3ae50e66297a23c7372854cfc7966c95930721a21a1095fd1e2b294b4066d561a78d1d7e2f55725488cd314d59c92f25f2d17e28e8b55c955a334c5055a457a66c959218a972ac62afc1bd8a99232a715a628a1116ab6ad045f8f755c963b131155e90d6a8f76295a21ad58c9153e50d4b54219b251aa3364a9f18b3947416d1649ab5e233484b159317)
(br 133
(k 9 14 0x274bd0b0cbd32c50936689362ab456a2ed50a321a92ab40df1d96b559aa1056b1462a665a2b4c1848790ada1a8e873dc609ee23dcb3792872b0490a3a92ab682ab04a956d5156e5608871064bab4274de52a8c4bb559b191178391d4b55a41c117454b50e1f48b4994aad669072425051796ab58a51c990509332d9ca3a47452cb55b176abc44465a8e86699c72a3e4a30496a2a8eb5498c445586aa1e9630419d0f5328ce59bc95362631526e2bd11404e5a5c943366f1d8391119b1d28a24c84a1e6e1568f14672a2287a5c94498873992e27c9366cb55a3946a92d40854d4543957111bdcac1093569466ab3632b5232909113042ad2e2e8bd7b99aad968b513f5a98b07045e5a978992d4ddee66ab63a3050714b4fd074bd1e1f58319728990ab27d7ac10cd9b956ad12d394ba296e53c9072b52a8f92b248aa3a09b27e8abd3364a16a9f5192511d9b9e2b51154752d4095686b153227cb521ac5608a2a7f1d25e2d6232d09bcb61a55c955abf)
(br 139
(k 8 14 0xbd1f65acf5192329ca3a22b61475332f16a0a3a1d46897887dce45ac749f28d9a5ec944fc441474b92931435e247448bc58a0df1523ab514b1909fa289f92bc59b070aba7d2a13ebd7d8f92327cce48ca7d6ac10a37c9f63c60e41cea2d4f11274b4cefb1e307438969953d12d32896c7ca78c87d2567afb9c837c1e3a17afb10d4b8bd7d9e289066cb61b1922a8c92578c1d3ed50c535449c652e314bd3545e98a445aa970cd47939498c523286b350e657d849c64929ab0d508871263e50ec50f943926cd0f943b556a35507141a393e5054a49c9444ccd49848c950d1ab2d43b148ea5abd78ab4232cd4bc23d5a668cd08fa0ab5e3257d847ab4c184811f4592ab456af622296c515a66a420fead13ecd78c946696a2129762c760ec9)
(br 85
(k 7 12 0x394c518abf07f7b889a3f254450e49c8b25c93a3e87298971165a91347e1287a1ab424b094363e574539ef4b4e453d5e2618a72a9c72a1e062d4c5a182b443b961b2729b044487e053b964f0d3eca6d51251ef1d5a87bc45ca1ef1d56872a241a4f947626ad629191ee88a1ae51cac5162439eead6089292593c3486a22fb2528e91d8f85ac651d9dc0c29dca56c4daa8f)
(k 9 15 0x8ac059a5ead4bf0a5c94cd80a2284b246297a1ef19669cafb1f6202b532484cb5192128ca22fb40d4c334bd5a9093ecb520546192bd608fb4785a8bd7dc442fcfb294c939c255b4504c8e556c063e908e513d628ad72c7c5f8735a8b55e84c95b1f64c961219266bde322d6b523ca316a5fa662b370fb5e8fb6299a20f25314cd648c92fd1972ca4508569cb075a91315b11465f6d51114759223b0321a445e27dc9c4743e4cf2578c4d5a0ad78c4c44456c851d7896b030f933a1a44e22fb6a88ead492bc4194818eb260e0fb66a3c8c90d0ce47bee4aad23b110569cb27445197d88ebc4b525288bed1981b5423ab54968a3964e32612425253552a58c1e76930c98e8c13545a9927d9e2ad0953356a649e23c4d57d99e3e3c4bf3ec5690343511495e22f5f6204f14357ea3232040ad4995fc46022fe1a2d52517f1d83d4e4e1e26725c2f4d57da32a727a66a4218266d5e330311981a028888c8fb86b04cd47c9c4f50d14ed50a53554ecd8c8c9334a2afe3a0f21ccbd4aad4c93c439afc3c8f133b364b079d866b248c99222a7922a8166ad45aa743263a8aa4a2b5072228cbdd6a326124645ec45f7530c92fe4a15ac9848ad21212a569ce22bd7d838a1c60a0e952745fa0e810953363e335ee8f11ead5ad147d96ab923206b8c8798ac1d6a06725d7b1124f197db565e9f)))))
(br 129
(br 125
(k 8 14 0x8c99e4858aad0ab729da276a786b042eaa29ca87568ad89a4215acd13ec50c556b961219b3d047d155b1f8087529c2850ecd13ec505729d922549d67a64a38729f54ec113e13c849cc8b438174551950ec93f88767ab61b2f080a1c7b9ee5e1ec9f39c5e95b2f0f64f9ce27e5f3d62821d1667982ad13e12e5797af427ca31ecf24e9356787f1e429d4797a2d9260a543d9463265ec5868339ef2f13ec11ee478ce4fcf62b456ad65ecf76c4425f35808871ce39ccf978f7232029a93f3042846597b9693270ea21c8b569cb298690d1073d19ead0f651c8c434a3af50e4f83a916e70f245a1d9f2f8884a67ecf25c22c5593c874794644c6099f3d26acd33d1c918b14f4a39fb9ca0945b0a722b49fa6c9e32d5)
(br 85
(k 9 15 0x3dc8708b8c9133de3a8f132459da3de027b0877698a6499f4309f628652259e1cd8e10639916cf31c4ea1a9e8e78eb16861ee7f21c7390f43568a511945a54ad15a0f31d8cad4539da42d1d5aaf48491d5ab151e1199da74569ca6498a3dd8e99424ed13b728254dae5649233dca7b9d8a8b3dc442448b53919485ce6388b23e94a450e073922a727a0c7307153a2eae4344563286af49aab4f513e56b149fa7691a4ee53d91919515314b524e1b632e523e7bab51e2f4b521a44b949b93d485cec511e43ab46483cad4ada0bd686c11822470d454638f54f89756c843c59e7392e1e58f1d4c8476828f15a9721c4791967b9d164f51d05e93d72a3a7947c643c8799ec04ad5ab546293a3554a18b1d23a90a46d55691148c90b9c1eef5569ca44cf71e58b1d4c84593d474f2c52f41cd2272a754e1eaad22abd2323de3ae5112404f2224ad45b568217b1531494b94628c5909ef1d849211ec1946d3de3e89a434115aa0c75dab72469485aaba6d27498a6a4d4d59baf6321ca2d5ea6d10994ab48fa46ed4388cc9c872328a9da9724e76b1c63932445154656a31dda5f093bd4d563a8450e528c8a791a2d2a1aa91c751524e91bd4848d545c656229c2d5828705d5e86b60a5c1aa894b9ce4664e4256218aa7264b518b093c84bb050e491da4551d1ce9d394739aa795a9114545ac65825f0a0a3abd314f2b70c58aa3a504b1356468b9e85ac5456a7aed12713b551e582f5132464ad5a92345b5642f3)
(br 133
(k 8 14 0x3947915a4cd54394f53e9da15ac1314dea30cd264d58a90d3b53918e992b44551da7b5646a128a3562a8f84dc466208756d14b9356422b4b9a084bb5443a8e46424a2a4698c449c8cd329314dc566eb51da25cc78691d0e54cc36224847aca47ab1de61214ac3486bd5824852f48d3723a7aca44bc355ac910d1ef1d56890c362218a56c842c5eb1d6abc4565114a5ca0fa5ecc62a13218b3145c4494a42d58689b1ab4f18a53dab218eb9c394b55e8e5568649f45e8b52f68f1511e5a9929cbd49487d9cb9582434e521a72a2c8ead6224541f58ef513b9485aaf55d9bb95e64dc8ecfc4d93a39d464bce49ca2c4b8b2a9b3743ad5ab19)
(br 157
(k 9 18 0x5e92958c1c1be822f4b1768f52f54ef32dc354b78683b59a67c1cf32dca787b33d164cb5646a1033417a60a546b9e8ad66a7e6f278483b59f2f2029eb56223046793ead3cc5693ed590825d2691b563ab5222475215b8ed22d0956897c4476c866e3d4ed1821bc935696f411ca7a8a72dcaac1dda7b0e5314f55b92f334499166556c76523344abb4f56384c95a9313256b3c4a9324255a485829f07f8392318283a234b5390912ac1639ec539da84a221e48b6787972ade1ac924286a3a33c7b27a9f888f54360e314908ad8ebd4869217aa642b63a7ad056e22c48e7b1103ea7e7a27c9eadd5a132cf7ac84568b7282899e8cf2ddeb1d6abc414229506676a8934b85961a31e3a27dcb073ccc10cf3388324c7b6392ed53e815c7b6a97a64bcc9f1826f1ea6688b6a93d72adc638f50b73c92ed51aae53e82c5aab745a4e8217a3252b0d0b16793e324f6cd13e3db944a94a5e87b72c44275ea7283da757af307d275ea669cab704fcd57a2745b9f5ea1ec9f72b054e33c9f11d6793e8f19ead30411e2e9833d5ebcc25d2626e93a0e790f2cd4f845c1c8f67b556a324cd06725d7a63a4c2d46686f4e9c4a2ab63acf1cab713d5ebcc86b0613190c12b612629014844e93d27acf45c65aa0ad94c24609aa899453cc5b93e53b04d59ec65ca3943959ec917a29d8a4bdcab705b2a59ead14512a7295b3d8c8c92b6530712309b3cc85322dc2c50672b3d16d58691317a29d8a5a9c42d59e5d0715ebcc5e9ca29d8ab716a12fa4c35ca31d8a9909d898b567ab40f69d25e9e28ec74c89723d6a086b7132cf45b563ae7)
(br 165
(k 9 15 0x21c6ab3c8aa2290a5ee71ce39d0e8b25e4bd9e44497c55217384c97d6e20ee704bb04d543cbcd615af1056d0652c922294b3c86a4294b9c1726aad4948e54461ac943cbd16330a3c44768e5a0872d04b1356d6284f1a3ca56e444589ab351465b95a6aca59e3b50915a116cf768ad4dcb9356421aa336028720ecf8aad42b6428889723e8723eb786b265e15a868b598c448887d1ab0d97c5422d8a868b51f48b6ac84629aa568e5a08e519ead84ca5ce4b2524d46ac459e1ea6ab3de21da7a9cb29252cf2223d58e26cad3d6522b44594f113961b2f6491127264c8418e6b29e1a2f472c362b2f192425ca56ca5ce7b03e97b314f42d94535443ae516b58a8669726aad4c99084a5ca6a9ae32f32c23261a1dac71ce21d930d4c94510e73c355a31c9710d4053643516e76a835b54c729ccf0f145a1c405aa21dca4f62a3561ae7518183413b5ee870fe6f1da7293a3d5e229c993b61a395016a9ac3d5454365e43562435ce4f5aa4450d76a828b83897111a79fc2e4d54b94e439ac738355322e95d2e5386499b292e50e8b7984187348a9c568d59e83eb94d58c9eb411ee454f53543eb96829b13d629ea1e2b122a86b9d2f27a8ab56ba4548cb94f527a7a8ea7295ad5a0a2d6e222f70f36681f50e5bb25ea405aa2525ca1c8caddcb4110e638c93fd3c21a8731d92ed08b285e68090d21a669851164a9cf723)
(k 9 15 0x49ca12dc24c9512a5b1fc6096e819490744453cbcb7868b71da668c17acbd8ec91ea669aa5bbc49c9399a8629ab2109929e271da1911233351471d9f872919405ab41133111aa6284eb567b1d938c7084ab61a21a9972b3ca797b9c789291e66486aadde273c746a8d5678c91ab1d5b90d355cf199f8d51aa3546ac75e24e592b726a9c9613c50d2729ab568ee78983b51d3d4ad9484c95a8706f32ade1ac90c588a2a3949d474c52b68a13256b246488772b3e1a2dc6b27a8693d1950ecf6ab9e5e8b1413c4c9949ce3ce6e0ae7b90eb5222c939e5e3545a992c1334869aa4e96a768b766d8466a442f4de7388b17a6699c4a50d64b050e6b0c92b90715abd354de3cca32b50e7f1da5bbde4600f297ab8c139673415b88ead45a99212a58ca46a9e52f4179c7c4988a9ca76a13295b921243114a5cf371aa8a9452e4d50d54fa03375a8ed474f51091e56e3dc35924446ac750d1aa2d57b1573cbc6a8a53558e334e5112728f2d53041eeb7a6a72568f5455823cce71ecb76a9f4639aa99a086a9fc72982875a88710f551555e9d4b50ea66b2479992a176c8ef69b))))))
(br 125
(br 123
(k 9 14 0x1cb214251914511f358c8ad4058a40460c65ca42c4799e51c65db3915a39642334c532411666b267a2965aad8487530454d1e3b652ad09f60b96324b4b0c9cc51ca62a64324cd47891cd42959a5ed4ce6ad80cbc3c4ed6798a23232ad48b8e5278e6bd1019791367880d2d63058a8291b1bc62ecd47878b144092342ce6bd518a3a7cc528e0e7474faf42ae3252e16e528242ccaed60885a46a507385cdc8c8cf5094510e67d2ccb2919a2334b6791710f2f42d6a1db6114b10e5899e49d1ec31932a3c3f91639aac52d458bbc55b250ab28ef15f83fd2ca59cca967833d5a6508119e8fa5823e96cf5489f78c956a23c7b23e9f15a80cbc47897c653d4f84b9d55a12f2f80cb4a292f4fc48ce747ae90b1ec9fa5c957a0892e68a1ee969f0892e495ae9521832fa5d1c9ea324a6969094b9285ecbd3d4968aad4e5da2a71f13f1715b2f22e558559e233c7d3e0c9a9c7d233d93997cf4a596a2b5e32513227ca3c2cce1fc8b1cc31a5e5e21ca3a7d4648d2f3dcb58b11)
(br 147
(k 9 17 0x2421ee26c5276918f127a8f8bb341631766a8c868ae5546d15cc5434e64a4c933432652c519a6287b18b0964c34fe079324e70d4c90d2324b60227d012b61a23286d1c86c0692bd0a786b344a6121bc48a0256a1c9f86b15472f0654656a4bdca47ca722eaf5e89345c5062eaf668e512f72c34bf3153217e9791f4707c93e553961a27e1223cf9a3a5e18af98b9fc2b93e7388f8babd5a0f1a0c5c808bd8ba9c66919a284fb14bd8689f78d1d47251475565e4656a4258a2ac9f314147478caf427ce64651345d1e55ab64a09525c8f739564ed3e2f4b09ce5f19728478f73b163230e68b87328e8f2509551d3e1fc62d6d5551d5a1cdca1ca45d2a7364cbe1ac107b91a5e3c5464c53d15b2d13d9c95a27cad1cc4fa8e8f2503fd865a92bc62e283251e45ea745699b1f80840a3c788da72dac53cbc48cf64eca3cf51e51c4e9caa7979cc97a461bca08755ea7c87a390153a8e3224c8f14f2f0de439264f8a3a4cab4786f21c9f979233d9fc13f3b3d947478ad27c7930453b965e731ce438551e6023155a1032d1e4a3b053ea386b54968cd13ac50b6d59e8d59284f53a60be62611e1e5ab250bd4ecf4514d566c7e020af5684acf5cac9202394952bca39ea4abd043946ad948892b55625f2d09f1bd4697cd44f8a3b0a5f3d4eb143f81fd5a5716a528a54486956d851e25f614d456a9a316c33d4eb361225ab5226979462be4abd15644d4b4bd7a505234a55ee50b61634d4f6c6a582f4891f54f4951b5632f3)
(k 9 15 0x13f1123e8bce48fa7643511918a323e2e445ce45de72d1119191113f258b9ce3349d2e5e7211098884fc8539395826a8d51aae71ab174790d1aa56c6462845a1d5a2f53f1118a43582334c1222c556c84609114665b390c52f62284c048ca3e56460bb616e5978e50ad90bb40794092c3c95e5abd22e84a42cd22e1032d8cb55e6085bc50ead3047b04966e87859ce4b52519b398ba3c3b4cd18a66cb62ef357888bcc56a8e9c9297288725c7f17a6aa9de71308710e62c443150e79a03093f88710f1953cbc4949c95a79c844f9aa79cb6da4849c8ad92bc68253c5c3789f19a76a1a92a5a6f8b86f4b9093944dcb48f15a734390d17b251825e9ab2d73c2d474b25e18262c24cd7990b44c6a9924f11364bc4cd478bf4650b44c278f34959b09049c962635616f1338c51e2990b11ee468590d97ab40ea1ed5b2d859194e466952ad97b54569da4258a6a99af3439130c53dc44c1226d5539114944e622c51e656856ce632d525e31622568a92b5ab0d73829cf7232966690f0b10d9285319c7b88b9c3361625a90c2dcef35790b216c51ca919390dee58591973b0419c8f2b8c52f48f21e16315cf112023961a10ee52167399c8f8c90b39c33a1e22d5088b9eb653a172f0ab3b49eb3642246cd808ed2f6222f4cd84bcd2e1726a8c53f8bd21ac521acda390121a8cb954e870b94385c8bd334b186a1e8e53c8c184973361288bcc37ab64386f918e553b9c3d93725cde204b92522b6221d4ad39632d5438bd3950d25211256a1e5ad573c2d473f)))
(br 133
(br 123
(k 8 13 0x4e632ad1192d4c55186497e4bb14b58888ca94c545c2bb118cad43a96a2accd4654a116399134bc458b0956cb4968b5908c917e5ac46620f69fc1c4b68f1125ead13f1064ba3d2b398cbb425ac5888c5293234b6421835d09daea5a56a2c9793724e8a4465ab525e156bd326724465aed8cb945e83da844e943197298a28b193155a0739bb147692d5ac641956b31889450995084e943398cb9464b144fe6219a9b9bad60f1d14b5765e8e81f582264c176b251d988a59e25162ead948991434596a3262ead968a13247894656a2c44e5a8ea644751964bb672f5073568e513ead60839a52ad6686520467b346689972b1d42106396968f109258654d849d155d8e8992968729612d368f72cdd6a474499454098f475f86798e1fc736095b570ed08789b96967b282968a99b939272ad09ba68c544cbae5a5a3d5725)
(br 99
(k 9 16 0x12313b191ce5f89564a332118a6a94a4b8d566cb42851d6abc4558751f4c52965a788f38c8f33554315121728728a5b959321868a13c62a4c53906f51cde3a2430d1216a98b1d0474eaa109f0d6a8891434bceabf62cb486a224e63a0eb0d4051196b945552d628913961a98c56ba990f31e66d1f4609332d0bf4cc758a4e4142f38a9b51d0de52cb43ce2a192f396851a84c99c8bf325827d7a9073d46d14a509014ccb4518c54cc74325e6838a19c851c75014c88ca1ce71eac9609f5ca2333911550992f366d042559212389a967d508e52fc3961ae701e52a4c9f5ca66b264228f191ca8699422347798952829972aac4a9aa46466d5522bf0cd9c94b798a512a99578a0ab27d72a862a0dec92fc5587d648a3508898f250961739d532e51ca1e4a352c7322d422ad523cce507397961739155f9d532d50f255888a2a914057ec50a14c9463d51948a02147475bc889474b79992a51e65797e64b365b250284ab96c95198a88ea64ab11d92b9c2ba7d92b24928529f51d2769d79c65ca10f112226091379aac928a32665a8eafd8a14264bcd9b091320a37acb5199c8998e9074b51972843c65e622260a444c982e51ea4652a254a543bcd562644cc757e2a499132e52fc4cc84cd0f323c38c96728489990a5592ed)
(br 159
(k 9 16 0x874841ec874cbc4768875ab34438ad3559a485ce11143ab4d55f90c10947cdcae83907090b550d4c9edce334ad30511264ed0ada194d19b21839217991eb543d2c2c90e304d5378f5075309caad0fac1a08f510d64b949697ed50dec54c8499f4354ea5691f728f579a1d6a072a247d26e75608998392d7995c669826f182839e6877688e90eb510eed0756495637a3c1f5ea3d5da514b91db615e93140476a136166bcc2b8769d57a589265584b3948496b113b50e12ac9334dead22a5f99a909210fa474eabf2028cb356ad5218ad0de21aa4a32d543b94304d52b5ce222ad43d0d2f2321025cce4e58a8d51330d90c1c445095583c9412d5093ab249637a3c56887298ab2e4d62e47aca4d525bce96970409aa876686f19c6aa1d9e4dccf20e475159b9bc455199b84e62b193d5024554d3b52d5c92113798c55012b45095a535153ec65aa875a8838849db15334ce8104566e6f33b557e1aa409bd2e25a8ead45aa12bd0ce37a7472a3ab91ca4cc3446448ceb4972a2a232751ec6f8e9214b453cdf1d4c87d1bc8aa42875ab55cea31e26488f378954851355864cbe461aab5252c93c489c8c6aafcce15acd3543cd724b48ac65aab5222568cd455aabf1826a92d7995aab11156bc50e1198a86ac5696b50ad37bc4869556a8914762a10e37a52ad78afe0e3248f26478ab4569da86b04439194b526d52323563a80866cb5e63ccc164da4648ed6083c5eac95686f2ac8762848dea5697f5d15b4f6a9843cd016aae415ac11e284b145a98ac92b8f3404ad43c452e40479a22c516a3cd8b150bf5a95a2fd8b1d0ad254a7b16230d23a23b31404ad5a90d1465fc769e11256cb43ce6315aeb55ce8b)
(br 165
(br 87
(k 8 15 0xc90b59084b5029492d6aa0e2e25b174b92c265425a99220226592569cc304d52b62e8ba18f12d480925649e51e24ab5324466429492d103298ba5de657084af486a0652436423cd09102b515a9921a8b96860a64a511e8695ac909528d36478e6bd92b9c15a2d54660cdc7299a76ce63219a76ce64218256d0cf316a8b9cea3968c916a6498a66a048b9ce839ce4a9f2868382b51515b4d5aa1276c666e119839462d51f471aaf321a6ac84464bf5545ec0432ab66f090ed39ca12d66ee5928a335484ab473b94f39487aad43c4b562ab4928955aaf4799196a95a2d4a151b344b8b95abb6722e511078ab4aac668e4666ea30c5309323d43ac64ad5aa3c92a32232d5a3bce5a872529ca5a4e5214960e4e52921b214b42fc896295a1857a72c95ce7b)
(k 9 14 0x132a13c4b519e25ad522a96b3d4213e47c644fab496bd56a202813557e25b3978c5c37892ad51e1ccc128427d82b5102bf8a8cf2d486afe424c5392b44f9e49d78c1c394ad608732057a669171ca2b48996c95aa119495ca1765ad533542212495ca1d65a8f142808bd8c9ea811ca768c596ae4729362848a96d729f63256b556a1aa7928218b398bcb5e28705cc85ca0d56097b318a8bd242d53961a182e51cad512b0d2b484af64a354bd14a729aa891ca6a8875ea6c478f6438c1354de78ab4569aabf96b9c4c9e6568f32b5aa1e6d53c93a3cd0d3b582133553cc335e68b05aa327d232bd3b6721aa949f4ed2531379b062a2470107d62a031117b19232ed14391851d3e5243529354731aa8797c54569da8689f2ac56d042b68ab52658a21ac1265926ac85ca2aa79c542b6225e84be328f26592e51e697bb61219aad1ca394f2c1192569aa2f4e52b4d517e56ad50988d0c2d5aa1aa874c85650ee51ca56b26521ea629aa72a64f32f05a84b3ab24394b51d592c12ef11898bd4044cb947298a25e997ab24f28f0815e932378e7439192b48bc34b92053ea322e769564c5194de76252c92f4811bcab898f52b4cd4387aa04cd32447902bd22ed525bce5a97))
(k 8 12 0x84cdce727294bc4649e215ac94188cb044f926c518a56b252e18a6a984b524a86a64629aa86a2dcf2112d7981ed92529cc8c8932965a8b56856a328b6ab34968205ab395046aa2f2d5a92d7892523c47a5244e731922e474f52be72f10cfa18569ea8cd4e2f2d4186f33ccd0de1bd9ea1115336124654f3786f4dad44f92d37bc66e25e455099b899969bc5c91d9b85c8e72f8c9e21e65a9f4b9154251d0b98ece5210ad3959e06f3ed3d176a97b290bd39a42396723550d09b4795ebd8ac943551227467a94bd8c913568cf102bd4dcb5cea3)))))
(br 121
(br 147
(k 9 15 0x132c74186495d1e4548ba2a84ac4bd212c916a6aa7cfe2549d22a99212af0af64942a721244509649fcf60d52e48aa056a355ce9f0d55aa9c1f24fa044fa7480b556a7f0b92525c9f5ca2e56a3d53a669091829d2e57a4542f53b016aa5c296324b49d73b1cd74b1235045067ab58e8e512ed50d6b513d729aaa78c8c719aa10feb50f6c99285a92e6b16a629aa7924a2f63e1aaaf8ca543264a23c5792ed55ab36024745aa7e221195e98a790b68c9ce95192cd26e1025b5a9927f060c64ad0b613ac135cf57a4f4328959ed842d9c40ca9325a64dbcaaca4b6ad66a5c324e7465ca628a13259ac784cec7a8bd3167a304a5bd6262d45e98a3295b258883d4f34b23b3d808c1096c9512bd13a4b512c52261f2c543962ad8482b5195ac447a9aa2557b0115a2b57af917a2b5f3094b9193d54d1252669689cb51d23a8c9014c8c584a758eab)
(k 9 16 0x10eb5324e70cd649cf090d58a8649568723ab708762b9e232306aa1d6a64888a1cb755c4c5c85cc5525484d5a5843b144f62ad573c1c649724745a917211cf158384596acd16a669236ac56020ab1573d5855a80972b527a9897a5cbb62219b1d4a4adcbca084e93555ab65b13848514d52e56b152330906ac560216ae788c8c6a92d4546f2f9292e4d55bd0e17cb64a49d2e443b54d6425152134127a5697ae715a6697af912d7cb54971709ec5d4148ca74589d354d707117968572dccd11216e32bd4e89d24296ab4729eac927a8c9154b5124b55abd558ad1ea56b24cd948e5454ed2f57313a5a5c14ee78992f2323556a73c4d162132f12e73c4d3611d80a0e84a6c6aa849b92e8388aae50e6aad48aa222761283b9e7e08f2e4d55a9cf150e792a33091aa12ed5808e788c8c5386aad4fe1aa972d8cd19a9d2e425b54d717073af45ab3502465214e87b5cc1c29cb739d3a255192b4cd31652485155c8a12d4e76ac4e96a3045b9e7e33676514d50b56ac869625e3e39c668b976899252c9a08cd7c88ab15ce3e40bab59e99b154b5aa09f3e4e740d14908bd96a7466ca496a02d52dd2e2e0ed408996aa6c5298a669726aa2c439924b9ce80cfc15c3562e7f2d8ed314cd223291dab907e404aed545888b9d073dd2e46af043a8456d0ee78a866a84c922ae72b69dc6612315250873362b010e78a92572a3a2addb11919091cf1504c916ab62cb439e2a314a196892cb6c2652128a866c265a8909dc25ca6ac648e9922747d13b51d3b210fb158c852cd62d9f45062a8b96bd62622c8a9399d8d53b6971911d9c8cd84a2aa11214954d728957692566b260ec7))
(br 137
(br 123
(k 8 14 0x28c25e3a64adc3c54615a9c99a5193b190b6c9678ed2749cbc6467b0972fd6e2fd9e4e45b91a6c15af15f8f1495114e62e19b191eac915a4954a475ea4852522f2d62bc56e28cad0c9789ec7aa32adade468b182314cd3251e23c78a4b07438e5324812747aa4af13d9071925aa3c28672729927b67878b1452845c458b2d3b496a52f50bf28652638cd116ad78c956f4b2523d4b711d7292d629ea990c556a2e72314e515a72bb44b58a2648b729a49a9da1e33d4b58a3b48b729ec394b5315171d888244f1a3a3c23eba93860c65419cdac8e9ca184f156a2c768b75e862cf4ed418bd9c8cf0b6458ff47568b123c76867ab4bd2fe6a88a467b72d2e4aab)
(k 9 16 0x4ec648b917ed543cbc338c95385687b64c343155af143c8c4899256847d1e12ab0cd498ad6a8ad425561524959b0d64856b5455a32a3c947ac8d111eb1d78adc88a0e3051191a5e21a750ea3ebd4434f18e8f53c5926b26c4355a434c5282f5648f18ea2d6e2b5112dd560f9919cec108f8ff2d5682b66ac92232d4e62e4242b612c1445ce8f246455cf070f59c8ad324f5ad886a12c54544b682f58fade96970455aabf5b8d57393917f1d51ca3863adb9d362fc53adc848e553b9cf61ec4b8a3b557eb717ecf0b74e8e54e5726aa1b239f8a71e2b712d409074e9aacf2464b5ce3348f2759e9113a6a8e7868458bd60c943b57e73c35078a847c9529436121228b78d1c4b896bc50e8b90921b2d7392d4259ead1e292a2a3049d7c85ca1ca70fa3565a4eadc5096acf7ace44b8d567894c250d73b9696a30c14b8e751860856b9e2283a5c23d29274d5679ce5691121325a3a8e9619ead48c8690d3555a72afcf12462231921a569aabf679091ac5693a6ab3dcea33d8e51ea489ca8f24a424b547ab4869ca6088f56a5d57270f14558a2fcf16a93a668c58e8cd13a92b9497c5448e428ac760e1465554b6aafc4e91545b9c92866ade9e5f92716e5fd2c6292a2dd16f1a3a0c1832339e2a0ab2228ba3c95e23365a9109908b4cb56431d1255b88f3052ac915625422c7ea16a9234ed2d4bd3225ec911651d36e74784962b23296969478ab9d46e586864c9424b1967a8c5f88b55b048c8935f89fc75e255b542265a4752d92896a5c4e65a64d2cfa25c8a89d9ca5aab324a3a3af145addea39d19073a561a2fd8a33cb766d542dd9ac912f8c897a64a373b9612c7))
(br 123
(k 8 11 0x4e45e95b251569789b18e7b5181ee4aab5682a557250aba0a4b2d0a14d957395bc0422c9b136a3438c509d2b6bae55b88718a728e535adc3956eaba98a2bb4aeb24a59164dad65e26c515164dadc4956eab8e89eb144c51972d745f91d559e32511d3957eed3dc4421c7892566d1e8a285211165a892d7d6176856bc4b512eedbdd1536064bc49d98bd45aa833d13d8885ccf632ed28e286722fce61ca7b638cd244ad78c969707)
(br 131
(k 7 12 0x58c09594b34b7b941eedeed63ce5210d6a399e4e97233d8e1ca9d07b2b5cad51476688b2d55b45534aa94f0d10d2e5ce1cad514172b9d2e0d27ca1ce714e7b57cf64221ac7066ce64a0c953891324d6870b564b9e7a22e8eaf78d2c314c1a094e6786092e6f2c541122355ca80d2cd61cb41264579014ea9cf727)
(k 9 16 0x276d5938ad2dc92a8e9631c638c53d4c79ca8c458f54898eb70a19f58a204ab7ab044e67ad528e3f94b5788b0a352cb58f258abe4609aa18a678b1608756a95a8b9f855c444b956d59380e6990e71793cec9387363aac9fa2c63925649ca2c4f960855b95aa25c8b56d2e86264538fe63899324ad3952f4b1da22a9963a6c738aed1ced123159f8e51cac91cad509796a428aa658e8b978ad324e7192a72963254e22292cfdceaf06aabd32182c953c9c8885fd2d0624299242d58e888982956489925eed159b7c95cac73d8912b418a912f65ac925e25e88d3d154592f4cb94446961ad1f4c8456bb4711d9ea22912b45689727af16292566892b3536c945cfca5a2a6a8c54c8d509d67b3515458c53364a26c4452f1f696455174f14b4c9424dc95cac75b93f1e28ab1c4547b63875222912b64f5b04ca448ab948a9d58e4446aa235d142455cf259fa6c3b65e889159290639c739ac9796273a9c88a4b474885e8f67f56873a44979626a9cf151ec1ab4f5b84569ed5739adcb4b51c3486a32888bd5aa8231c63984a9928639ec2b52e2d546bd9c886a1c86b9c2fd5266adc738ab9f9325ba5c4c8e73dabc4e97286a8c334e5314f6a08a5156518995fb14cd92b1e5a1ced521a5845f6a84b9cea3116b717e22d9a51b55362dc8b55cfc25e972bd320e797a5caf6a917434b91125386f4b93d738e7acb55474b282ae9253561a35450c959a142d58eb1e2a06697a62d849d3794e2e45ea756a4ca72a30b6274f655ab40d6e747435aab2f4c8e70b596d2d4622aa73dc444b89ea54cd12f432832f19e0f36137a8cb615e4bd0c4bcbc671354f62e282792bc37a7696a3358790f3435585f942584f29912b413db564f01))))))))))
(br 95
(br 117
(br 81
(k 9 16 0x244488eb4712342e4a4de370103ee8ec193a7c92915968ff0f942e4acf418952e44665e4be7a446627d0f13ec948da167f8ff3e9732d4f8811fe91a5e33e6e8d1065b93e3fd3242d024451b2d808710a998a927d28483a6e9189f33e367313e5ba1692891a6e59808fa50a0485bc63ab51fe27d0b3fde209f7dc45092ba84c552a3ec9f5c8a3bec8e907a3c261a163aac548508544646a70ff97a37092364d52d25a8dcc5fe1ad02b512f88a36fb80855a44811022ad222171b3dc79429c4398b52163a4192f4893e7d2161f6aba389f5a8792aeaa9592af480a1a436264ddfe42ca0c547d93f19474142815a9f701978ff22a8ca3ab58385b93f0723a4fc348692340c049692d40c2e4a33cb724a436d69f10b929421e32586c7426f0b929312856a7dc0636cd10114e494df0d9186f3c61621631d1c9692a31c0484a4286a2a859013d8c69920e31af5fe24a8a8ff84a1a9125e27f0d91899282858dc045aa12212a11e61a4bd2346ce71d5b9473dc4293216f09266362828926485a127ba164b1d02ea645ea1491a1695929414fd27133378dc0556c50a786a1614f0d7f90d202b94bd0b212ff5e90924a84c6c96bfc3da121ed4f0d6790d17242de286d1c3ecb59690d28ef192c441f70d938f78dcd448486c9e8e85bfd3e2828ed1cf71ee216779bc244d5ee3c4a3b164efb091a2685d1cee21a7dd1c50a1acf938a17bc9556ad2364dc89bdd560b54966f1d2528e8911f4809ee85a0c6d6e3dd0d26f1b678b5121a0a4b0714222aa14094546ce7090814bbee5e0a15bc9446e8246d6a51c2158ab70d33792c04a091b5748daa47392bdc4368e46deefb9185062a90cdc1ae225062b2f48c5056e83c6dfee5)
(br 86
(br 57
(k 8 13 0x28735232849099a880a129f2ae3ac905a9f7534f91d67893d0d571111946cc59e91946e6a44521729211cb274ce1aff25614e84a832111684c7497a1f25a190d49484c7666b7212426922dd2f8c94583892a2c43ad5421170141d091e2508872b2b748c958a46ca2a6a72c6497a373d24646ea7257d94539497cd490a228ea4a3fe134310972a4aa1212649254756e485fec51237284fcbc84d0d1b9aa4afbc09349290f4456a4bdf633c97a1c84a0ec9256b721aff9992b1ca86a22fb9190f20e88a1a3c50d87a2c48e1ac112386a22e526e869ff09a198c304e59192d7f8b787933395191925bc951d838a1c9d0724a494fb29e872314e7d92199bfc48d4e25b239285399ade1a1e291d1c48d8249dcaa71ca96ad433d0748e1b25091a5f45608a395c4b922f196bee2241c559074ad1d5b92b7fd0c20f217fcce1355)
(k 9 15 0xff10a4bb3cf712f0b21a4bd0b2e9925b901107aac8509435fe4349f8f110f0db5974c92dc90a1aff29ccc494fb15f33868993ec5794eff2e49a0929f67f4396e1fcaf53c3453ae67f2313214cf1928977d87fdbccfa1886a65253ee462465bc3472a122bc9786bfe66630912156e494a708529c979a853cfe22cf42c99ade1a4cc33a5a4b8fe99cbc96c2de214e5bc35731310f5b8973dc878591b7f90d16ef125aff318f121c64a7c0ba8729c2c5c9e286adc10ae590a1aff9983fd2e43486bfd4e7b9ec555fe50c3da36248cd32cfe1a87286465fe5c82e8ea32d149994e1ab70b7869fe6391878cbd0b14342c54d1e1a42c86a4b4778a1c3e98a5c91d315e251e1ab789a2c7d8938f69108da4f0d4950e49d21494ee850a751e1e8594742d0a51d0b78a2c21a3ee232523a92c250a4598e8607bc94f6910c629c86851fc3183154e7b96f5d3084351da39ee5318d0a8b9189112186a3a424a79a8f729c7721e4a852367f147909254d4e23ecc5434c247447541a3c94539eea3cd50a4fc92d1de28b89aac4255625b117f885c752d7880b588d565a445caff23a96a4af13e8f110a50d16ab3fd8a495132162e9ff332275726624b13a390b24ecf3fed62274733cffab94c938a79193d89849d833548cff999ec859fe9189b9e30b1254868f0f222445cb27b58a921d27266970a793d841552227cab1ed0a3e94514cea49d233fd0b32d26aa08b53aac29d0a4bb3d0b89d0c9d8a5c95338589b8a3d56672126f197fc1e1a83))
(br 91
(k 9 15 0x89048e1e8e90cf63983e9cd3e14e848fb1506535884b24fb252468da130d4da1439a021cc85137338687312f39a1a9b11250ce2ab92a448a85ca023ec550d9990d40486a16129710e49492af43c4c691a271d4291b3fcfa13e8ec6425e5a8ea47011157f9f51627c25e3a205334fc641d50f47492be5364b87f9c53e7d152204714f9364bc043ea9a27cf9928f9203339683ca3684a1453a063aa139ad413f3329e2a0998ea8a8aa26624544bd1d4d8ff3ead6320e64dc3c4886b2527d4d8f14589127d5339c1e4a1165396a26e4b2312e3fc814582d4b31b20537330794b44dc6d6a29cb51532591931136429ac8c9552d5458e966667380822d522153f331124890aa713e548532a69da467348c949986b34435524890d2e52e21450a44435528b2ba8a91d2025c8cabd42a6c488ff4d94e6625c3ea8450aac4b87d29b0d54a2c21a852d69a2d6221430110a50c364a9b918851721f5825a90d2e4848fabd42a6c5aa5c4b9091f50aa13189f17a5aa6c2056b1904f9e4814b56a23687c945ac8c48ccd7b0112e4590ab912529c53ccd0a21572195530d0c14cc60a454e4452e2124350b434f93310da9c6ca3c4491aa7254d9f42670936909246a0aa697c94fa4cc91c961a236a2c1c99c343594e99c263aa139b9448dca0e6818e90d23a919e2b521a789150fb2524a91a530d24b1d39a454e2270929c3796a4343d8ba489031d539cd421f28ec353248c2271d53a844290132442a2b1d45a6556c5)
(br 96
(k 7 10 0x732bc196aab112326684995628312543c3c3190604d41e6655686a739a7c234874d8ff24e88ae53e26c952642127139a7e4ab507fa1a9157821d2287c354e13246c350942c085a3c352d4c90d46c3d56c50ab879fe266ff83897c1c4bd3e23556fb8c92507b539f622030ccd1aaf1234d837cccfb4aac451e4a24f477daac7d8ff99a7ca199e2c47b0e69f9d913889214cc554e7277fa9e1ae5)
(br 76
(k 7 10 0x22c5591b91c3c444a614e370127c888a983a0c4b48d8c71d5088d0ff97a372d26e26e371d8092342cabb3c67bc4319238d9e29b08125616679e28392ad42d4f19888d9e31d2367fc55422842d4a71b21e1432f83bc64a2843ca9c968833c9169f276859ff0746e1acd10d45881434ff3196a434ff5385768e185ee8b10f4061a8ea1442c6d56c5)
(k 9 13 0x72a123ea843fcc9aba7c7f93e678a92466f33c9f7ba2c679fe42c53603239b8afc8dee9b24a7d9270e53b9174317a62bdca6324e54d4505ef1d89aac7b90e3dc4699a86a1d423dd3624a849f6bd21e3ecff808bd47592c5212939253edeee555898a0292af47fa02cd4347da1b271018e8bd9abdd3e731015484354e4750d1f64aa97289f0fa729eea90f735a1aaf0ab92c244b9257bbec9d9150f32591a9d7a20c1ee468dc049f10d21aa712786c9552e50f64393e20c7b94d568480cf473dce69f1eeab7d8809ca871ca20d1a50e3aab101396a69d883476467b0a23c9060f273a1a7d4ebd11d8097220c635e99e24a98c3c5ec050e03e9e51b39d4c92d0d3eb542c44394cd509013956a3344756a9b16a838588b1cca6a0c5a94ec5048ccc53a0e2abd1155e8c91154daf4b19e850a1cbd26229e028da6b944854ecd7f87fb943fd6a830a2c75425c87fa233d22246555395ff4d28f1d5a9cd3e494c52f450b3439b940a681326664456a21d161bd070b14e2aa62a3440506bd8a94111a5ed5450862a354f4d7283c916234b172ccc9d94227694a0d630986bfc649fe45845d1c5ebc44257aff31888a8f0d12717b318a9ca043aacce1aff41953494a9c7447542e523229e3a54e4acd14e99a8f0d39a7d0a29d1119241866a9ce624acd0e6e50e540c36673b0a192a122f440c0466b245cb96672f18a4051543666142cd2aabd92c2c09128666af29d8a284a189f40666a766849e86a72d6534f2425210c5284f315a08b1286ab3372bfcf707))))))
(br 125
(br 81
(k 9 17 0x789726ac2c6321a21a5ec9511969ee93172869aa39ca3231aa24c86b9c9e354ed7fa244965a3549697b254364ef90ff314225ced5969dac103c6aa8da231910b39e464b9f30d0ab39c7b918717cc957a4650d1cf1b10d46e4725668445fe7b24d8a25aaa92745e7a42e4af918b11051cde55d8e4e29c9799c35aa9112d39e1648485cb62e1e24b5ab177b90d12e9298251ce76ac66661fee78d83566262be4354c57c92576c5c5e87fd8daa76c647f97a182ff62c2458c4957a7998884bfe9a3554d18b630bd3cd1df228e951fea3b15830d93a7c378f70df1b4287ba15561cd1a4650d494d51ff1b10d8dc9ca1873a29aaf714e42d237b90948cff93d341aaf78990d3164e57cfcf64d47f92d8492d4d6236107fb14d51aaf188a133d1da2ae6a25aa6965356ac649386391893d1ce79fc3491a6a4f83568f3f499234fd2755c9512246979274cdfe7b1fe9325e3dd099390b3fe669f4b87fb14ed0ff318df0d1724364e1db4112e7b3992721b337fa7c224911cd27928f749d8aab60825f0d73892cb62f4b1ce859266a9573f2c21097f9e255b148bb567a22ef19294b50d4d08d629e34786c9c39cfe50d271b7cab4335022f5724cd277f84bccc2f4992dc9e1a09f9d57a25d6a1ec9762cb62219a8127e998a5a8ef993c349f94793aae4a3fc96a7b230f6f721a92a7b178d845c3c9492ac3525b1c9c919ee28a98d8e2f1b25e739fe1ce37d8ca39ef4d9189785ccdab01126485fe495ce51cff1823d87b30666e7898a707590a5d3f1fe1cd821fee73dcce5e51c970b93550d9fa66e70f60f634c95566abde460634b9834b2421ce4a6abde2e27c932462a62ef72c624d2f3fd231533f3d8731269113cff4487360b9e36e5)
(br 73
(k 8 14 0x19aaf2ac9984aabe4e51d1787c348796a43d9af10e724ef933ca619f330a739e1a78cfc869e273c9cf60f6af1fe97109429ee1ee9390d739ed5e25af122e849cb2922f0d4b96c448ff4b84bca5ee434f187a7e8b084c9d0faa8f749e5273a1ab44b856a5ca639c56a5c73a2cf64043daf4ed13b4b99e24b139fab5ee17278aa68915a5a92d62a5c2bcf11cd7a2e5da7b87c4415a7b50c51e26f145844cf6a739c2b63297999190e64b44ccf63692ee52dc364e42c85c45ee43445cc49a90a3dcda7c8854d52e5308b29b27202f79d8f7859ee1ed51351cb29ad89a8f294880b54e5336635315a669116ab3dee314b53349ea52ad1622b5122b59e858b8d51aa66cac8699ac910d42b949e81fcda8721a66abe7e6794150ccd7cab5cf1b)
(k 9 17 0x80ccc66bc444e7e21c9799c3473a965490f428224aa4ab259a2d48bb35e32511214df2919233d83c6273f0ff4b87b129769fe97b6cce5e18c42d2e4fd0f7ca1c4850d4b90f7ca7c44e52869fe25e161fe5c9e3134350f538f17b9ee86ad0e61fe974956a43c2be53096283f94f173fc97c65ca287173fd29495da2b51715a4cd3e9713e13f339790f1fe3949564cccf6a786b04788c125acf5a885cfe1a2bdda21ac12167b102869e26313e73628a91ce3d93c8519e2b4c53dbde4642c3c50e29c5c90b78ab4f73f3de2711111a188991385ab410f4789bc67e50d0b44c5693f117b8a3a2e85d0e1e15aa3c4d0f21f0113513e5394225d5b6133891a9c5093556b9cf625d4129c6099e4bdb65f192623d99e2b49f4b8cf3fc439ff2f276919fe7b53c3666d519e56ccf3987f33e4615f3dc8c405aacf7b83fc4cb1c8c9999e7373c6c3c50d99857a1f0d92848d9a3950d42b9e3646c27dee87bb44b9ee46cf742af49192eb588897a9c970ff2e4734fad4999257ba1eed21e8d8f746e467fb958209791a273f10e5388cc052f33222f7222918a9a46679cdcf1b6aa6c3055e0a73f3dc29cf6878ad0ad3dc444b5e2d57bc4c078ab61687226a79f94729e1f434590f09160c9c49496a8b1191a1e29ad5939ec29c60c264e29d4787d0ce6042b9646732027f09f244e539b9c6a93172a229a84c6222f4ad43e6b533986ad7d2791bde36ab)))
(br 133
(br 81
(br 142
(k 8 13 0x45c542e4a0b168721132889db2d287631234de8a4dcc54c62225b374c5aa2474592bdc24681262c792844a04cf24639d027b2628aa9a9328ea78c74de9a6f6accc6790973862973413b60e212bd0ab42ab45cad463956c58885087a7b33ce71cf3303da850a8a849902a166a2cb5a644b9157399eb510a164ad2859a8a9bdab3f153989250b5316b6a9d060e2834315f5356e2e31cadb9e7e2d74d16a8ba122d4c5a0d6e6e33478a831713178bde9f1b)
(k 9 15 0x4c62a31e4a31d078690d31d1a4c51949492cb47ca7f0d18f156a9bc96a4a4646acc45ec962a4b53f24b1586b9c66933868bd928f92265a17b0721a6ab9c2be4ac78aa4c204454ce7bb54de334bd1254c666d5738f75589292d4bd2c4c8cd2f5e2464f50df0d1ce2f4953d99f25408e71fe976acceaa830b6aba8d2f5198a9193165a4fc1be93331aa88cb61a24c49af43ea042862a96b545eaae4a464379ea8cc549786f99c348c8409826ac5e1aa1cb43e98e0f3234b5aa2f55725b184ca045ebc42665a2f4998ab1c0816697b151fe4989937c3667070bd4b58b1118a31d9a1ed074b45592d2bd8f155ec944966631462943334965ad5aaa443165a869da4bc73c948ca2a608679828192ccc9bc6e9e22ac110255c9443502495da37172788e78d91b96a5e16a41d9a819292ec60e798c5483c84aa9cf2d20e4dc1e55533c1ce78accc455cf1b7fa7c4692d4953e214cd499255e89325c8586886ca5091da41e1b2146c45cb5fe13346e52f511b9ba670d089a08890f6f5a69f32d789293b44b93e5ecb43c4ed4ccf61d478a54855ec35722544a9168d05aa4b2d7c92e9312ebd129232aac867e96a4a3c49739e667b6a876a1a6a92d628f7929848d8f792a145065af155ab47aa1a4c5196a81ed2a5eb548107b8699a24c7b5eb1e4a52c9bd346388d98bd4569315ec948b95924abd9bc340953792731a2a1a2831741c40cde4acd8d819a8167c961231c4bbfc9bc6c5ac445e8c51cebd3095231c8166c965b01))
(br 73
(k 9 15 0x21e7b8669b58f311eef915e4de1e50d8f151ee19aaf639ec7c8851e22e466ca496bc4b6f70f187a7e25296bc5ee8b0e73dabc4263a10a5aae50d909339487d22cb52664596a5916123b5532c265a97a1ab49891526e9fa5ca631c5596b0f21e8b3dc6296a99045cfd2eada1863c3c56bdc1dabd3155e3dcaaa1a62a5ce756cfcf7110e71cf330f956c3c45562c71f216a589b662f727e244ad99a5ca61253c90a8712d495224c50a3e56af7061928fa1b532c715a3e9214752d4c93f25b555aa5c92897455325aabc4852e1d49147490a52ad7885763aa1142b51ee4bab65a15a870f23f87a2e862bc4c51d4852d4c9173f18f0f27e284ad4965a4c52587bdc15af143dee22a9fabd8e2b430a2aaf73cccf6d522a4ae424558e1297a9638ad044bad498a56ed1aa5a95a256ed8a90d1ea86ab5e28b9f91d232ed24a2b5ab2105abc6c651d2b50d17457b8ed4648c93c7abc42456245542c71aa76a1a4551a234ed4357217c7f97286a1494a3286bc55a8b23292921869191c47b21a99133558aabc45519b1919569928090d2f5531da5e95a6113e56a36aa9799c1c9296a869ea122b16a88b1eb434355a2b4953144c9074fd5af526222e66d51ea8ead5e239c9f1ea98c762a2d45a91d45a842561a5a925474c950a642d95e4a53f50d16ad66827e628ac5c27ead45c1c86916e712555962c71254760e3247998bdd0b1b)
(k 9 17 0xf5435fe49592465154948a9c486a15db071922147d7a8ff5a915495312e50d76b041f4b57fb54b3aaa868c99890d0f598a1b1b07697c7b9890f31e2a67c9532405252622ab15468faf50ce7b8c992af480992cd2623264a2e632ed0c94b89f45c360e3d4ed2d5822448e89780ad4809ee4bae5aa53045b1e5e3dc57a0264cce0e3dd4f4dd3f39c475258398f0143c7a97a22d9ac98d90f1726abdc435324b64a5cb1c354c14b84ccb4b9639ef4b1073b4b54347bb54d28b0f731e4a3b47bbd50d838b56088ebdcc725dab330fa8e8a90e75ab366231e1b1b298cd2f4b53dce71255e87b7691b5ac4416a76d15ee8d8bd334a6bd464bb50d99c1c7a90f325da21d6ac107bac4fa1d45c9428d458a99d48c8e798a028d5ab54872320e10ed541e7e41c9799886a64b908b265aaa1638d524a475ab3124a4952d292aec75aaa17bc4c868ed4358216b0f3de224ccaf0f6f76a94b28a49531a5bdc3b6323b466a2cafaa88d334ed0ff76a5c669daf79888b1ea76bdcfa22caf86cce0e83222575aa21e1e116d512da3c95ee4fd8e21f230f791b5418a8744d16848c712d8ca62f776c4414323878a5c4def253d876a1c44878ab4629826a8f156c3d0e8b0f6458d530506af18a324ed0f6bd316223158228e48a2c48c95aac7a184952264b1c31515a093792c8e36ab)))
(br 85
(br 141
(k 9 13 0xff10a24cff48e2ac7086c75ca21ab9245aa5698ab725a8ea6262bdc6a89510a4ab54bd9888ea148eb5480ab5422e465255431014551d42a845c9134492aa187bc7542d50e54756e50ab4234ad7c88ec4dee2de02c545d042470f091c754245663016a93d26aa111549d0c42893b5cc5ea1fc25546cf10a8aa4c6791d40546215276b868458fe51d2c4047fa7d463fc9c4f87f22cc780c544069a4061a44d0d1ee3a8562a64405ca6a8f50a35e95af9a185895244b9421e809b532d525480af66223a850f78eb944d4e58eb54808737c83f94645be626ad5091d30422d5af92470f2762dc930f2737c863a64952f2a086d2f6c28591c058a33c354957ca450f12ac918b1d1133f8909e33f3e5261cd9ead1cb152a68e9272de7626f5991c061b2509ea543d8b70e68544af41ec8972a4a0e75f8e9ceada1842a351d1355346d33c39be64a5054d0e6adcd5caad508568e5938e733d0b1d12622a855e95b350b73e4c133ce6215273b868a313f3066a0e69f0e6ad7c901282e58a88526e5b9ce3b5f0e69398e5bcec1e5293994649bfd8b09)
(k 9 15 0x1173f11139c9c53c3c117016aa4a24a7322e22f721a3d421c9b76c361e18e4fd2753c3431e7e2be4f0124e6394f0f21ef76a93f1154b60286b1c4398e21cba9cd4f0f21ef79290f21ea749c10daea4b3f80b1c4653d1ab31ae93d4c5da26d3b92bde227b21a305da4586ac3493c455e2f4d5474ff44420d1d3254ea3c358e1db5b49cb7ab6c70ed3988745d1c608e618256a1d16a787d0c6a98a4b4e52c696886a44a172c94869ca4355a0e6ad6a98a8b8783d4d5316622a48ca828580d346a8d5aec440c545c46764d862c4450c3ce7257badc8693f888d52de2a1aa62adc20e2ac73deba2028eb1449e1a4062ad54c89f9276ac04a694b49e8715a0828727569ca8ec348ec45da10b0d06ad1e1b2d14763c54f792a8c2b4d5379063b4a1314f6244495ab0f1aa88a4a4961e7bab4fe1331114e7a98ac128612d41a649129b558e33d11304728c10a760c961e7b94c2b4e592a2229c50c961e26495099888e592b14a1245ee7b0d53068e1cad5132c163d0cb618b1110d728e562b043061a969e28ab5456856992a73d80daf12161aad1224355ad515a64b156f3f28e48ca3d0d5a1da2361b47608871154c6861e31d436f3476a8ad15ad5112c55bc3c5087b3e4f16283db94394c93c4f6c58888eae4a108d2b4da3db15aaf7458bd17a469156ac348a982849eec522a2358239cfe67d547a90d6a838c957a91085354c54552dab90d9f821542d5315ef1d21296a7e4b424a7fa5c25ce4b4c112567c264e315eead22a7693f28ec739cf5928e7849257bb954713))
(br 81
(br 141
(br 114
(k 8 14 0xff1023eadce70a184b3c225250b786a0e7f9f440ad4d620e8120e8d11acf378f63d20e57e4a27b078b90726ecf849410b799a829b16e7f8ff839ceb5b7907102b708d27e0ee708d2556acfa59cc2b4c529a9aa861252491d364a23a92c1e821266b1ec5b9267fd042de467387f9cf07a0a2ede424430de5b9093d9ac56b3e968512f3d93145d077f8839353e4f511435ce0ea8b28250a143d91d4960e7d5b9074445a91a96c04204738b96e73c359ea903dccc4a91a4f4fb417f99e9b84f682ff8383dbfc936386f2349328224e9e7f08d679414991c2c66b3784091aa1678cf4f8de2e0a99ea4a7d1337fcc43fc347fa3a46a1aa173860bd47104dccd17409195050ab910ac506f4291d4b502a119e358de126464d7315050a314a1848812f4c14d9f56f15)
(k 9 15 0x92be4495f2bd232839f2cd20e609f2f50bd5b90749b140dcc74ce46738f922e9ab9d270d1fe2627d8a84f54d3ebfdaa455073e57a4f47fc647ccc59a135ea13311212e713324c6b8ac5e1a2347a93d8a9f44f5253eb34455253d62e7f8f973d0c22ae78387d334bd7ccc48a9f2454f99a9fe212c126ef9b5b1449e5e19f279a8cf24d338b9174d5cf0db1a7c12c434fe8d7390d0f5509234ce1a8d379071aaf74bc41e66ff17a9287f869aae73d93354cff109444ff62a1b6b266e74f883bfc7cc5c8393543478c95f2e7498d5494495f34323284a4aa122e738731bc258dee7ab90739cf70d67ab4839f241d0d9186f31c3cc1ca9879ad925afbdc265099390d314f563cbcf620e7cca43d62a515f279498892b50d314989f36b112314f58aa0e4d0f92627ac556a4950d1f3315e9e53e262f12844a5427d22a43542d521a1bd724b4fabd099425124c61acd19a2c873848792854142b1420e39a2a54cc4fa41c78be5155093f44d157a9152158ab55b8894549295a2859a10c935ac1c2d6625687d2f4ad92be41aaa2a875f3586ad245e91b573f87890aad142cd49c35ce4345be1aa1107425128690d42542cd08a96489aa4fa1f289cc473a274950ad442952a1909508a12361aad67c7446881265aa4756a1fe8d1359a11ad523ab524abd12fa5a82cd19e5056f3f07c9742c92a8d5a9e6624745d25e7fa2e8d1f267893152b733e3ab50cf54ab41bd17a293745e2a5693731cb7a6837964818eb54234de4bcff3d88b1bc7b2059e49b35420c73dcbc9bb3c2666eb71159bc5c29aacb562a4944dccd7a3d86aa659e3556f23868852348b24e63a642664e63cbca0a4c93a4a9b93124ef9b5a7c9688d264f649bfc1cd15335224c859434bd42add8b01))
(k 9 14 0xe71022b4e520daacf07fd2d4e1026ad2d9e33ce71aaff998f525a99bfc4be670d26656e5af124e3d666d54883066696bfcf12e456e5a33e7e7bb555a4552d4cc839726acfc788f16abde3a14e7b9cf331425c9ab5b12e35450bfd4e3fca742486c95cf4b729ec998e7242d53fd1a498e7266ff48eaa2a515728a111d8396eb911d7bbc4499cec722a3c5ee2b4853c5ead5ad90d31c988568fad550df23550d60c848e8ff9898333b58e723429dfe3e523266ff5b8d51aaad73d547f8d51ab0d738b93c43eb54739f2485ab0d5bd1c738e729dfe39c8abfdaae5a5a2c92921495aa27ad52f46ab34ed45662354cd1eeed508738bd21437b5490a2a9f9d56f4b8695752d3f19e83ccc92a0f150ff51eae1826aa62a3adc409aacfa587f9ee668319a6a94716e37a9c5bcce1a133979f48d266d57aa46aa22a96d5c6796f33172639ab3f0f16abde3a1ee7b0a7a590735666ff22a4452541e96e70a9c94fa509fe868f76ab3dca9b))
(k 9 17 0xf508d334bd2d4e22f4cd428cd3b44cd0966929769c4854a88d3b4429e2b57ac1c76c4476b045c8b17a88cc1e6663b541ab418c95d465152366ac75ea266ff222f116a7a9cb1b10e5b8fe2de36475eed59e87ca3a40c6c3260e7cbc44763607a72d2ccd3c5eed528e97952c792860a5c12f0799843927072de1f291114cd2eff22227e99a5c8b83bc43356e30666d5132608c16a92654b1eaa7d0bd17ab11aa789feb5388d51aacd1cabd1aa6697ab72a5123dc5e99b1b236ff192f131c66b552a16b2d1cabd1ca6a96b1d0b77bbb5722d44cd9a729da334e50cd53a548abb47fad4e216a3fd7b1516b1d3b50b0719a4291b5aadc5397a76c445a9152e5dac107f093639ee8553846ae4b14588b1fcf75ab54b219a729825bc3c768c172bdc32488b952eff0bd83bc44993260b1c5b90a2dd9a24cb743c4996f1d5a8b572c6c394fe2c499add16394936394716ae516a429e31d7bb54fb3118e31e5e3d48ea2acd102649fe858d8e522a4c549506371d22a4fd1b8e992cd26610b29879253d4b97bbb60e2364b9f48aa4a9691b8ead47b92eed5b87f10e73a2c4691d4c91d1f315394fac71ea729231e242adccf8ebddaaa121e45873a558e31e5e1ecc70f73f888878954bac47a9ca21d2f21e7b428c943d2aa760873a2c22b2f39542c76a93310a10b0fa38589821d572d599a2d6e1cae72de370d))))))
(br 99
(br 121
(br 80
(k 9 13 0x1f48394a39e2a9514e9587d858a92d8a98dc4c5388eb54f50db153eac43563a46d2b8a91558b342dca98991910784b94f55899a21e4b626f503e91af5969cb150b17a9ca6ac66962328ad2c3d5155496f131ea728af3962ab1212cd95a0c1f632233478a91307d9fc5445563090e516f2d8a84e9cab78cd2cd63347d2650907d448c53d5f2931157aa321dc893d5191dccc4662a3d5f253c8922b19089a7bd4fa40d15336126b8d83d515589f43d5526f26616a31aa7c8a3cb61644e3a28c4a9b44558a6a9768214689cb44ad414c51a96c545885b42e271d4c88e9e41ae2a8eb9489a754e12dac92d89b1493b9444e5a8cc5612ab06ac66962e65e41d191eb0f4252a3e47c82c61f4d8cb545594e52a1683b948d9338c9254c4a6c661ef51622c453a171355c750a162f523ad52128e90f42e32e54b828d56c5354952942f94a4890a354c529495a5496156c5519742e6262ac9904b85a952a534a6b95626d0a5589f42566216e2624696c4e568391343d2d7a92328c8da4699a56b11632f29ea092b5768f130d6588b1368a26a82e8936d52d2e328d8a9012564ac241332b3fc548aac59a8b)
(br 98
(k 8 13 0x88a2aa510745abc83a8c44e3a8aa9c46e262bd9a44c9523a52ce6429e51633466abc458f2a741c3c117131128a9f2cd11345a756e2224b4652362a8b5287b106529123c99a20d2b2510e4a90b66a2d5ee721e43dea8088da2a8490996a949d1162264b4b4396f2149929c8dc05092aa2268246c54a68af22b411e57b254a8791ec711ac85a46a0a5a7711d4b532456824b6124752d92a24f55184ecd52d1093e66a2362a1023caf64a1f2992763a1944e9048a9c65b4f16e12a6d2964a4552d22a96b04a545cac7ca125062a9294f21f4922b418e892c9caca831596a2453845a3489a0bd626ab)
(br 92
(k 8 13 0x22a195da41e767b1ca1f5da8b22a14e4ac4458c548aa2dda8d0a70d68b8a82073b3da9c35a2dea49c4ace54b1629322c5786b45c55da2664ec751504ed2d3b5388d11a6093a6b9993b4bd3345bd442e82e513a4593b52d0b72bb52f1923a2c489c75ca7a8b1768ed8d88ea328abb6161271d07d29d1b152662c48e9e54ee506f9988ea427953bd453897439114652a2731d27299a771958bb4f611b152328e91d3cb944e8792c63a46bd43e9193c91950d2a4551958bb5170f20210aa38e87b1338c8a38ec2dcae7)
(k 9 15 0x1ab193d4649ce19c859f632085db667196a8aec65ea39d192362a8b022cfaa58c83ec65ca206a0a67196a9eaa312e24a85b252607b92b9c8586a9bced2fa4b1951af41ce4cb362a0f6c99286aa7290a4aa69ec8d2623ea4ac97a88d10792b25daa908d45915117250f6459250f645cc506f587832c95ce1da831ea8aa4a76a4c3fcf5454ed1da4b4188abd4aabb51a3552e8b8cac420c4188d45bd61e12608f9da4dda11d168d0b13549645a0e32355152131917a4250b66c948a99a8b73abc80a125048ca37016a9112bb197288cd34459328d212bd8a89490f11b15a1a628b7a8f514b1916264a8221e8ad9cdb4d21e8d838abe2a0f74384af64a297251279b849c3d0b9289ba4e33671158582b9ec938cd54235278a8455231e47ba0c3c8ac2e4b4311558a164451502fc0cf29fc2e873176aac4c5013d9161db314693352ca597a7b076ac6968b1ca6a91d10aed588849ca7b5ecec2053a1827d08aa2cc13eb5442bb5621821e64b4b08558a273b5ea0c358bd3d837a9458a5c3d562830955e890bb4f5589ee76115769157aac5168d8c93112e1aab141c6460bd48c9ea0e53b69719494f53c9251db19141a591d183214c676f55889dc64791ca8c9ea8d4a9ec52a26294f22352a355154949513b76c644ecfa1e48da3bd5628b8786b1094450f4a9ec212953dc949284692ca59ac8b0d64a9ee32e510f9288ca4a4961e7b4abb4256322561e89bd59223292c450140c3b632929eb0f0a5928469aaa51aa9d8c84ec9d0f7ac8487a120f2bd356321194291b2743deab11199387fc850945476a2b2345884c9e4a464275ab3103c9ec7392d0e1e9522a1ab1972a4a275ea454f52751d45c4d56a7))))
(br 85
(br 98
(k 9 14 0x495cb0d0f27b88ebddab011ef1124a2554e43582435010f253c8453d2780a55aa404809cb0d20243ce586a5486c85334324a86880d05254390d5048ea66424444e68292c05eeb721a435ca434f78e84464e96a2b4f1ee7780a8c48c90a3b432c982a0896c04e54c8e51ec87b061212195d0c95a02265ca7b1432f8993983c90b013950e539284452596c049c9613d68284a4ae551c2c2945f53602146838a90113a608f28386817cf3213de3a3dcc1538b784c0c10a4ac054621691a54931ca21602a32990f3951d4350114f918a0c2e8649a028510151c55161270f10d4a8775191d4b5ef01069448c13b8790f34328cbee54c84062b4143e131b24a2dd2614e931bc8b6a85ba4c8b968a121491a5a28d1ba0a243e497a79ea4b8e829884a1c8ba1b0422e861129321cb5a2ca6d514250d2544916b71162a68549c6e1e354c10f24ea5a990608da2fb568e8b0794c92d45adc0be34d1d127aa8d0629c8b46c4b9354b496c951225a898da645393246b042648996a8dcb13)
(br 80
(k 8 13 0x8ec4c8ed0489a2c44d4a48c1dcdb13728932941ee6d928953de0224d1386b9636991094e878a268da2dea49492c4c92c8c9c835a362a50d0142c6dcaa313a3d4918f589c9489cb54a4e5152144351d4cc8dcab70914754628e164351d8987badc4aa8e4624628e063d6271da090f4050d22aa30711e44a8ba73496861dd470b122435153c51d1f8f145547130de328e244d2323b4142c6d1645485a272d06f678f732c7491a0643ce5898b119e7923a72c4e36225470d4c88e838a2c9da1c4d4ed5)
(k 9 14 0x2a4c10859b50d60b9444cda434899b5222367b9b552d52021b65aa507ca1b599190b23f237b8d5216a0891214a6c1182185eeb721b1b89af4089c9512bd27444a956e226bd1135ec9489c35830910b7290b3c90b7b87bc8cf64c50d19254890cc50d49a163640c48e17250f785895a3e7b1931b81bd481a3621e85236430d6089319221cf77a8871e61b035bbb4768d5808ed202d5988d50ca7291d395ab2112da5a3646c8db95ab1386a6452901202a51ee47626bd24a80a1a9910d3c9ee3dd194044ec36067b889254344657a1e5da09d64879879ecb18689109d4ed06649edeb031255e89d86c4c89a4a27490c3c64c4c4e9632386d0d8221ab111192a02f71314489d7aa1a3948bab8891170da1c4daaa717a24c7ad0d0d4586d202bd2869192680c364a0f221d934321e42d92937690d17aa717b252324647985bb4729238690353a1250c72a1a5ec8e4a43c54c8dda7b88829b25a1b941930b92bb444d0b6490b7289f8e53dc8c728a964c4e4a2a493404e50f2459033db26370d4c90d394435311cb4391bb4729ea465db3905f22c99728bd436031b2024050d91a2617b01396172551887bc442eba53c44a0c6446445d06268593187bd40f341a693a29d7b01050d17137891b43c72a1f0ba690b2468dc057b2524243e2626a9920272c96364d606404a7c3ce510a4baba8b29c87a372591c35aa95)))
(br 81
(br 133
(k 8 14 0x9518a890ed4766207d5e98333264ed86a6c3543eb9582123728d5669f57a3340d66f22d82e54ac645ca02868379dd8a18b1d3c90d6089b7681f572629374129286bb5ca4e4bd1cac1424ed0e576ae44e47ab06824766630612c5968334fabd17a951ca17b0199897b95dab98ca5c3b912354f506f3ba0e7ab16720fabd21a95315228ebc4868cd40457b96320cd44abe4a4351d1193e91999b957223a2f67341265090575679194a515ec9536e708722a41dcab92728eac4fa21c49ae46aa3a48dcab14586aaa4b144c23ad558c642728d35a4a27ea0c756223b415cbd47299a86872c768219ab192c1cde2246a90772ac532a1)
(k 9 15 0x97c6497bc425b1d5b9094b59e97212e719e1d486c4525a38f59c89aa2296b3c8ca5a41bfce712d6792d7f9cf39358ff48c86b9dcb4b12f3fe324bc20d8ab714b8a87d4e5eaff7889ca3af108aac4de3950ea1919153949573a2c7f96e3fd094b846b3c48906ff0f54752e41ade323fc334d5998bd9ca3ab77885cc74e54944694e3c64a590e5989158c8f1929f4729aa92a84a3a5e88a4b0d91845a5b1539492be496a3a72915a3c350973a6c475ea4048eae5ce3550d3d4ed51c86c0420e467387d1fea78ca74419ce29c838cb06962dc23b335bc647bbc446942354ed3c8ed29d3a232d53b4469ab0d608ed7bc8c6aa724ca12e74dc0c8688ecc472c35361ec896289519a913963210cf922418a4e8d53d4faf99c87aa2b2f809ca0f58acb63ab7115a78cd456661aa66a4e32ff0994265e9a87d1be3a4e5152a65a0fae53543eac632cf0e52dc6f86a0218a6683eaddab01a08f9435011fe3b1aa7299a9b998d510ae5475ee2031522a86ccc26d636a9632567c8d424349297219b1550ce42254233c86d6d371d2628aa122151586b95cf1b))
(br 77
(k 9 15 0x9922276af483982c925e3052e4461ea514a788a964b3c669aae7212929da26509193251924961eed4a8af41cd566d4c509397893133c5495f0715ec1648a50ee60b2478942879b8a146c64898bd5253cb061e15c808a9649ecd521e3d592c14bccc405723b55217b2515210f5c9534b3dbb622232e519272c342e4a52f5cb4117a669432511a2a592ed839256a846c34395dab91258791972992a56085086a9e4953361aaf0ca254cd64aa53323192788c91ab59142f70996ab366e2a48533464943252124c95576c461e21a991331b494d5335ce930c941cfa19a7b5390725c21a7b83b25da22acd3b50d4c9aa1dac939c498f73da1243ddb1111d2970d6487bc74ed4364649c1cd55e83da0ea70793d90787bb572172ed43453c64868953d4ed8585ec550d3d4ed43c3c979217687b2561a2548ca95eac9608cd2028e8c18a843b04f77a90d4544750d50a32d5999f44359a9917a528e766c244450d3c83ac34f564bb56f0319e64891b943ea5d0f0fa7ab254a494648fa8507d64b043960e608f16a926a75e91d3d50d0a17ba372503eb264a8f14ed519a1e264c952a1931b86a655239c8691d53c448aa3b0712e46b057221491a1e7392e750e73ea948487d8e825c838c9f62a868c1212e711b4cd0ac992af42663a8a8fa21448c5487a9632085489553a9932f2661a4748eaa62f6328313252bc491a2a52b9c83a1a4c97ac992b34609e221a8b2067d7388ab9c41c8d42d521e649063052e20ca0a3a97325160fac92baa192bd56f13)
(k 8 13 0x3c4c91aa4793223e1e788d5265ceaf0ce879252948dc55ce434d578ac4768f5435e24550d7390d494ed64aa420ef139d5ec51aa23a72c1c4559a72a644c8972951643cfad558a84879ce4b8f18391522a72a3b07a085348ad655588c3ddab913276895bc51943d4e2327acec629432b5b880a9428656859bc5b94a589f4996a8508f167cac7a887ac61a1ea8cac4f78e895325db3b838b90fa4ca843b5522dd42c919a8490d4cb9e3703)))))
(br 103
(br 81
(br 90
(k 9 15 0x2049d3fcd58c9ea464f5495cb4b11972a021ca8ec64f54051703078a468e9f67a809234e4918d52cc7447606e540632eb0ff8d9197591549491bd5198588b2ac4467a8cbac8a9ea92c2d061119e8cd8c8f9929078ac6c8a9ea20440b364b0b11742d114d632eb4f834a0f1113d8da172120e11f4d85c94839238182ea7617197288c9ea3ad1b8aa3422cab818837589941e373d1d685846903078db360295115476063fce52931d8d9150cd40c9491c76163fcd51628e88b6ac0c58841bfdaa4065e275370f23eadc4ec8e3aeb0677fa0272c6c41a3a25c8f3a9252754d4b5022044e9aae543c2e321db4b22a8b0ed728e723e3b1b1153969a4059a48e3b0b8388acbd1d273131324943e93b3912e9ccb5021033940496b950f0b7aa84479aa0fa9d25e8f23288a42d5818d51f28f07f29aac9f64e438ec8b8a98e91d4952d7c94b4dc21df2e7a18a91d48550876cbc84cd42a64a96be4309372c9531d47db41ce932868d1d8e72749aa224d5f2164a98ecdd1f5714323d1a43bfe3621c732742cb54978e70eb4b928879b837aa65a8f3fe1642c4192725ce638d0c468a1c7525429648f55872c45014252d10a3550e1f47547c94849550fb3d888ff48d358cd7c3890a3e50b3549f24cfa46c9d3548c90b96a4a9aa3ceb490734689726e933e873428499f4731d49acdd1f1d0694a9172af274fa0dd6ad)
(k 9 15 0x4ebc45292e23a86c6de29b09b3a89f87f9f49d9cc4c91a5e8ec0dea2744e9eb2d40d1b7684be32eb11d968ed8cc6c8ca2a8688da1a7d979158ec8dca1131b3ac26c8ec666626c4092325918eb8b9bc75a9c406363d4278c69b918eb40d1b396327d6aa8423e321f5e22330d6a90d729ea11939cf11ce9d1ced53a88d246e772c3478a262948d274d591bd4868cd4e44cdaa838c86ac2c92c6dce119475aa9cc2c4764b1b789f53613675089bfd0b8c90b22b074950615483a163acd07d1d53647440e3a419f445e1a758cb5444c6a9e30322a53c8e3af511d379d624b0916eacc36362168dc35ce1314ebd44dc34ff11b1591b95421ee72964eb1091f42c89e6f50c6c164e5485ea29e3a46cab928ff29e1b2302ad43258d91b236e5143258490b40c37892a1c9f1b86b9c46e121f48f81a0e3ac84c6e1a3ac29d336aa4b3f156f726623e4b1b2c88dcd4a54fc655ab11ca7a8ff56847a1aad858d50f5354e53ea6c7aa166aa1a9521aad12a56890ab5da8a825d36e509b7fab61a8d9192d3b448aaa96c95561ea0b27d5290b6aa0c4e8836aa9c4cdaa4346ace52e3d475c3455e164ce06d541a54216a525cfa3dc22cfb0b21b23468206166a9f50d22e9709b999163ae2e8d4a94ee51174a917728729f51342d2e1114d5d685a3c85c35060e64490647c9556ad8c881b9481a368589ec650b6a91b27b0324b0b72a548587d818ab8891b216ab92ab5cec1))
(br 117
(br 86
(k 9 15 0xfa4f94e478952c61ac118221b3329e468d2022763a86885b543562e53a7466bdce525f098c886ccc5bc5d0996a5c48e1a84a3242418e1286ccc4bc4c8693292c8c89a4c898978c8e54b6127b5ba848696e2865bc342553a44dcb195393b23735237374b6120e6f72141dca78988f7bb064aab039a953623d0628f13246f7558a725c9ac4c8da544d93e538a751e262352ac128621636b18692d435190978cac5aa4d44bc648dc359afb0aac264289935215ee45c85a2e7dc6501668216129b24c48c9bbed363ed271b101424cd2550a24d528f08f80a123051b10f097d9cc8992aab92b244f884a1c465114267a4b59aff4b893a3e91a1d4e20684adc7fa1c88a4a95236cd4787f99c336aad5202356228ed0ca727c668da10a514c2f73353e4aa3d061dc8323c47906f722248e3223c44c9e771ee831ce4a955591127b1b0f9236fb92a547d9113ee7e2031d4247dc4430c651ef707cc0636237018e846dfe6935481c75358cb348492d1f6d58889988f9fc95f249447ce51b8ec4d26b5)
(k 9 15 0x13284a4ae5055a849b9f639448dcb0d4ca6e3610378a548a8f73c453c8e3aa113625ca726e464cd3f46df70d09b27d3a10d509e47da752e14f230975093653ccd0345c65aab10cd4fa3a7c925404e513a3ea7d1d888f90f93ec944fd1e334ce16495a76a5a0dff196a88c849b343ed9b3d8089f19a9ec062b1b27a5754d72c442ae9a27e3607755d34cd4c857083808737da7ca6be50b47c952a0f9475261f28e90b8ca0c6686d7c9198ea4e4a8f12d2371d49a648e92d1067899b251271d3b91540c7b8ce831ee89a4e5640c4e8f23388fa5a2619d9a8319a938cb5542b51f64656a09ebde22fb1f719216888f78cb945893e11392aadcb0d4d844c9ec45f60e652d0625672fb8cb5454c7d8cb94255f611990b550672c354ec11135293a356462472509395a3a40dcb1925691c056a0918cb351d435e24248ca1b331aa5293aab21af110972b25362c51329496a3ab50f68e9ee4265e58b9444df2465fe466062271d3961ad550adc42c9f8898221480adc8d90b081a7e7b1147ad62a22260a7d01868a12d4fb12e7dc64498fb4d9d48c9155087ba4d6a7dcac9685ac660645c8bcb61a4d52f45c96c450d7da7daab9))
(br 85
(k 9 15 0xc13554e3550d5bc8c2c5215688eae458a42ad1ce16404a5d0c56ade462b472c447a8f564888a3dca2dc8f1ca96d0d5b4b89a5c2b4b53b4a73987b0425cead2d8ed2d5ea8f15a88a5e272724e1e5212c450c9e460fb5c8fb56c852615ae7898b739d163248490d76adc4056a475dab90849f64f9b842c356ead086c9486bb59215a4ccdc4f6032739d6a9539c6c2d5e2264ed2d64e434e52e45cad5ce294e514e4c89aa2c9986a541dce721485a3d2ab514a15542c756a76ae622232fb27a8ca2c869f61dce745a84b508aa344688f3ccf40ee9323cf31d5a901435f6b96a8a5232e53b43253a72c3464889a763291bd44584f4ed3cad44d4f2d54fae5820ee539cc7d9fca1a5c538ee424ed354fb3da363ee864f07b23d4e16a8f738771115aa12e73f8c91dc88a86a71f68496ae7279111ea8f50d2f13076a749764876a174346d1911ea1c45015aa543948cb054353a1250cd57dac55a394ed3545a9ca2d63a5ccf42c9922763a294a75c8f50ed4e9ecaac74d556c842d4d58c90d3d4ed64884ab52f135bc0c494d588896c96160f6ed20e0625aed0f63fc962648c52adc4951b5aa546091d6a9dab9358c114a4eadc898abad6222d4ed8d9aa951236a8c124689b556a76ae6621da4056a9342c3d5e28cc0c729ea928b525e322d45abd4c916a5b96c4d1e1ea9920648e1689b54858852de272511d4c844dcb1d226ad928c940ddb1b5088dab41cd5b2515a89a329287b888b910a3f8e6ad232c98dbb4304b916aad88b55f6f7)
(br 77
(k 8 13 0x25c42486ccd2e39e36cd2561167b92f1972896bd59212a9708f0a57a9ca7d8cbdd5ac11ee1825694a6ac644c8f725daaf1998f71164b9257bcbc7a9ca3961a0cd50c95ef071ca8aa3a8683fa864b1b91ac48691d435aa21b073044352ead08ea2d424bb5666b91092e5ce2dca74243d54e23ced88d2c04ed552d86b265e15b2d21ac960886cb56f334b86aa3a4f25c445dab90ed8396f2311e3d4cd2749ca3a975b8ad3b5723d43eb9583197bc4c6095a6a8d5163334d5318b1354cd29ab46aa2e7e172d50ee4354ec12328697223286b55821196a9ec465aa869db2f56a5e66494d5222445aab9161515593284955a5cc45da6ab05ee02b491b1a02d5918ad39cdc0ff2d435724355ae7060bb5723b491c94cd56bde36fb)
(br 125
(k 8 12 0x9984ec650d819eed50a7888f725ca76aad44b8f714d8cc0daa8690d08586c0d4ec121219a8f9687b4e4d521b4399888a42ed28625d830d356063b4d51116a87347a7deead10325443606ed232d5538929038685094f3340e32d55884664a4b4ed8d901465aaa1222609194cdaaa75a8f73044fc3440cf71ee2213e7960bb49684d6da96ccd038c8a6bde022669f86b55728b12122690c34cd8188cbb5ee21ce745c43929465eeed1173990e89c948bb36363dc3c4f740d2b1126a4c92b495014292d3b4cd265431b09ac6d42d511999919486062229d23cd57b8f721c21d526694d4d489c950a671133fcb27f11e738dab56a434959eeed095869db111134860699876959869d636232ed7bab48990d9990d8188739e367bb557293)
(k 9 14 0x13a484cd44e1a48513334539da556132923a44eaa8ca744a99a0f69789c367633476a76562128c9cecd19a899cf0d3b63646c8494e769ec66a265084293b1310956b36ab1d0fa508ad8494f193c56e15a6aa5cf123a3e94ee75c91d57c8ebc441d5a25daa474d55bc647887b96cb78c9070d52dadebe1ab1d12a355725691f1173cac5691d788568d6731424d55a5b8c88eae4a12228eab5cf1b5a9153d51943472ac46089939d2647ad48c90d73890bd50d788274f138c1c4667627e228f5a8a53347a859919652c51d8cad44659a465ca7aa1ac93c56e2d48ab94ed24264a46f509d3fdea72c643963227491a55930d60a9c7891925f154760e20e8c9ce9f8d87b99b1d465aa46c7aa2a8e8f139d2386c1c7aa1a0fa9f8cb5562a124213d4fb04d541e2a1d4358fa47a7e2213ed51aaa11821ee9f4751e10e9f6aad427d828893b4cdaa978c842c046a99c8e9824351d83a9cb79184453f0d2223d56f1d78ae51703))))))
(br 91
(br 117
(br 98
(k 9 15 0x44d4e85455032829293a23c774c9314954d12b496a741539cca091d356aa29c5340e9a22b418999a93101a08e5404d64047ca1a8094e66405ee3dc2991d7b9cc898a6938792f25e8b1fe2b6034121a80ccc475ee86c5c475123dd5a4047ba26ad97c265a97056a573344e123dca7919333dc3e696475ee97c244765e7ba647b89d3de46a7399262124cc7486a3b071092130d0de4b53251e132f9b90113228b3f53c36467751a8448dca9682059a574be4a51452e5f2515a4951b72cf44bd2f2d848459146d0ce818a89588d9cd5b2514d33657157c84bcf44792ecd081c8e8a2473d3dd13132cd8da2c3e48166a269327a41ce64ea8e3ab5097c1d3a25f25809454a44ec843996197cb49487397c944b89756897236734ecf6124e441d2f090999cc97808999ce1281cbc26526266120ee9d81c844e5264ba07132468993348d133d9414cd0939bde3ac90a38691340d079c89ec550324b0724b0d488af25a9d6492519aa70775294e4e89d89a2c3b8a65399a496269387883d1441d034594f3d4b43da467c94e8bc34869454be0e8789322e272556bc48d94721ea791845603231ca4961f4b1097290940e3b3d3c91b48c48ceee50a0a267b1d5190d20643d0d42a1240cffb99dc64909264adc6e3a892127fa073d2121cce5147a1a4677879fe29d0981ab64243c9287314e03237b821496282892cc743de3a9eb249290d496461eca39ee858eab626ab)
(br 80
(k 7 12 0x10b1328af7153252124644760e849ae5e41d197bb949690f9281be5a4b5471743d137c85a8f992cb4928e5989f62a12e39ab48aa2e24d6a2754eff16a99c0c3c96289c3c97a06e58c9191271311589c1c37947226935a91999c0c9c923429528395d4c61ef78e93f1e4e51ca58a266f1572514b4dc96d1d471710a24d225191972a9e1ad5)
(br 92
(k 7 11 0x1364650d55b948aa1a4347291387c548a9159990d8bcb52e22691a9d561e48aa4c8791786a15e2bd14d4b50d459261f4434da3ea5a9f25a4841b516b18ca1aad115466823de2ee50a095e42589267bc3d2e2b481a1f4108587a9d56d5)
(br 86
(k 9 14 0x1268b94e23c5945b3429d264752d4891e19b554b53d45b544592610e912c9134785923c47c3d9b2511729c4cd17af93d91a2d9b0d0aab348cb55258789093d14f438eb342435523a90d0d16d581899a3692b361a5b03ea955544e5a4b61a23a90a2e4650d99a748ea1a20e86cce324f50d91a2c51632f705926cea52cb59a43c3ea1b230fb410479cdef172428e9038c92d86ccdaa9711e22c938988b24dee25a92c444be228cd548f232929f50e1164991c494aac75363c47f9ab19459648d9fe2069b6aa027c9f446cf78c9013de4a4065a1ee858e91d548398a49b5371d4ca3d9ab50f7246899ee859291b10d14387a065945c84495224e881c34a0a464e521a3965171324a8788b23e26f76aaacaa884a1c24d2f131561d47d47bdd6a5552d0ffa287fa2c9b24c7f9ee8f5ac64a293311eb596c059a4cc7ba1345059458732127b9b51e1271315d52526f73ead4426aa2acada3e2641c49a67034059a12639a267d12639a3dee858e95507511b8392f84a153649964335138d9f444ccd49a3e4ac9)
(k 9 14 0x35487b347b88564af44265e2f62217a851ee8f8ead47289d6a88eccc23e3b256692d27464d3497a5672b546ac746a9ee979033de3acd5a84eb9458b54122599988f2964acd06b3de3a262673692d25ecd10b1d2c8819e4f772ad4cb1907b9932523a8aa4b315e9312668ecf48b12278c95aa3c4c9266a0c646a9333119223e1f2566a249e8a33dc99a4649484a4a85648855a9ad7a24699a5c4288592b248eaa69184de3a852c92f23a7cd4d1eb566c044959a46448a1e80b349193396af52e4f52f25e929134be631b262425119ebfc33a1e43cf99282bc45cac12621d63217b2f809f2cd1078ea228a9112970722af99286d1238193d7f96481b9632d55a88512f4290960c945263a2271b3fd7ab508da9b2317b2580b34929074267a3fe42e5649f4132ab72889c9499a5c48bc57a1e333264475e32566848ccc1e522ab6ac344957a455256684492639af4a19555664acd868e511d89a1e10b0f86b54898428f30d2621e64a898790d10a5940646bd5591d2744750a4e90f27cf2bd2428e8852944eb56320b30f92843cf24e9226521448c961acd7889d3fc43e3a8ab5441d0f5e99a3363a0f791a9687b54fb251ca23a4e9c4399fe7d6a8711f44795f45d3b3fd23459659b1911d918711e47ca3a8f246ff66c056aa7)))))
(br 121
(k 9 17 0x1f43ead49d0fae53b44556a558ab81a1ef51da3b4e59887d27d1525a242573eb963243c1ff413e92d76a5c9694e76876a1682ab11b358878f91912181a1f37162ff1622bc6cfab57aa6c282ab7a8a0aace71f5ca113459570f76ae415a852248d9f536236f53b62610a50c6cd641c8090792ad406b7f91e55a5d0f89bd4224ad90854a2ca5a5e260d69715a8b2269b15aab22bb47a8c12066092e9b3e942e5a0925021513214dbb425cfa1f67ae511b9e90f46e26f522625c4bbb52590ab4d210792ad40fb214d942e573b24304b54d844ccc72ae52e13d81aac7291547556b93c8b989873d2c5a9257389726ee710ab5809034cc81246ff16b1b3ea6c4d956475ceb951af4528e78a91d21ef91cf151f28a9f66228caf19273c243e8a6224a541ddb0f928476668ac8c4951d47e6e4fd03479233e636b5089a0b26021f2e71f2b525c1cc97849073fd0f2570957a0c426064251b23a92c3ce621e8f5792d20333267094ba6c949fe11d96c068a2aa5ac76068b56b344ad0306d8a9377cc6d6a40c34c6d923350319a89c6dce3361e2128aa96790b58aa12cd05d1e69616d9b0f23a475154259b03418f91251130935d2c5a93784cf4275413e50e89c3c8aa7a8ec0c8a90143e4a4fd1b52e1210944d0484a4a9ebe50eaf558c910739ccc73c6c53483d043ea5ae78a925535f240c1b557093e67a7915648cab04ead4ab608db4b3488ac3df28708eae48e9f28aca61e30449aae3713115369f20da52c5414b2b4f62af973b351627e8dc74f92962468b4e9fe0d63ecf48ebd44e4faf98dad42262a8493d4b43ba74bd25a89349f240cb79273d25b138eaad46c5)
(br 129
(br 77
(k 9 16 0x7fc84818c9f50d28208594c361eed21a2755621a3ec8d19ae86d1fe7da088aa43412430f76bd4464da2530f768858690f0ae11683193eb941f43eb96321b447d1b9885990bb49d0f798a423dcae5348343d627d7aad421626263215a88b20ea2883c248b444ea9d868ad07b56ca4526271d4848e9371f64331182a28eb0d76846cfb1d25e94c349fa36458fa76a1a877a84e8fb0d0fa3da1dcac911d9989d22a8eaacf12d410b318ea1ac9279332d4559728dd048a9ca5361a2d44c5825b25cfa89899a5c3ead67a6903e99e464cd2e7b1e26496b2f43901101a0aacb527af116a10aab25cb58ec65ee465010e54050b310978c8a7738e54756a7d0f19988353c3546bd1e21e23ac7473c5439cb58a9f6624841b56b090c9a4907aa90724d6b1d569454a4a2cec5ac748a9f45a8b5a28b58ac6c419928a94a1c42b8b1369f56b4d8c94d43ca2b248e93797898cf5154749e8fb238dad60211573cbc64d7448d9221e6489d1bc8baa944649f60f33107455ce64c261acd0ad4045895b0d738597883c982479434711d7aa0250bdc2c4cd488a13c8e54bc7c3695a4551d4651e8b0b13c98247d2e2028ed248ea2b5d22a8eb95421625724dce7da091d15d3ec041e4c1aac348692337907226c125cfb1923a1e4e5869194753a454aac743969294c348eada89c64faa125e2b6465353f48e3a45bc6664442787d47ce31d0899ef498ea84668cdb7852a7e729823c9644554d3694a15d827d0b272a868e41d15499235063e4f417a59a2c8c91c7667191236691d4f5ee23aa35091d4f55d27ae527a593cc056ad5)
(br 85
(k 8 12 0x32c34e53d4b507ba65ea1ee85768f772a84868ed1164bc364243445c748ea3e97898852d48ebb49ca52f57bab49e9da729191cb31485ea2270f394879929d868f521a53b942828f2567952bb572c10f24484294a72c24a08f6ed56843a7447626475ee850658690d4551d449e44351250d0e7b9cd4ebd07bc75424746d23a36d04919294752148eaa4a51d485e244d21a0ab51648c975ab543c6424acad9493b1a44187356b56462b4793263a39c459464b8bf1d21a8aa4212713484f78ed753222c9d10a295171310191a228ebdc2433b19329a193da687b2429ed363a795388ad4c4f62220e2a6922ae709d23c932f8f74bc756a4f49fb24a9cdc7bc7612c5)
(k 9 15 0x1398ea5222b290ad42c76671326e41c668f289879061eec90fad52843eae4908f2c54b858a429727a7aa33312d8cd4845698a869da7ac4cf1242354ad434f520eed89c3c3e94e84c64f73b09914244d5b091ee89890d0d134dd5aed648730a12b6865b5a8cd354e515b092644758a56ad5cf1b0d51da9d508ff1ca5f26e6a92d6a1424b15a509ed923344cc6c793949d7390f39ca13389099ab518a669eec919b0f04c94e5ab164266b9ce643c7bcfc3dccd8c8cd73a1f310c59096266c54b72b2428986ac4e3a1133323aa778847627338c8628e550919315073305ec64c12469c9ed061ec3dc65caa7a58c51eea18da8c435ea728f51cb0d878e5738e54647f8faf55a86510d32bb4b5094a1b4b3ebd4a693a21a7d60b9592089649e33119291c0420e76214a52d69b190e720cc9328e78a90b0d669452770d53451632194a4aaaa2a3e3a1950748e1ae723250d55909558e8a1cbd0748e1af111d83a46b50894ce32919234652e22755434932328eccdce4ec90aba99d0c44907aa93f41e86592269d91d7ba3de24451d2464b9c56ad523211b899f497a264fd9b4319a8992f558e88ed2489d55da1ff19474368a73dca5ea12332d544b8651d646155134522697bd61ac956894bb41b6ba27e3a86b548e8652b6529983b918e5266d58ca5cf15c82ced541ccc32825e3a658991d3cc3c3562666866a42356273332886a7a9914aa73cb9c44515b091548c97a28e54553b15a9ec448ea2ae748e36b511b4a63a1dca786844c750d3c8972368915a4ed130d9088da6295c75ee3d488c3626c90a59092915556c85aa25e57677214a5ea4452346c90a23631073b1224855b139e92f29d3386bc58a8b)))
(br 85
(br 137
(k 8 12 0x3d4628c588cb47697a628c556c94889ea96887a24ad0bd4d95a50a464ad50c54c8bd284c52b64a30464cc5db1b21e9c8f564972434a0bd484a5a869eac96284ea1296c7c9ca5af756a5c4361e2d5923dd1d27487c35aa3b496836c361e2246d8eb557208ecfe86969647892f0d08929438be46121e9f88f7bbc4b225a8986b555a23a434448e2f156888c35933f2b649c6c528a523a8912d47512972591d4b4c243444c75730f27a9293b273414444bc765a4f452cb444c741c5e2ad6abdd8a8b1723dc8d94112f2d7bc758aa3)
(k 9 14 0xb91aaad1aa56c343261a80b1480a1a5c90d4058a56862b248690d62972e521aada5a5c80a1a2f4992d4b921a8ab167a10672c55111aa314e5929330da58b5434b92228696ac590abc404e55c8436968309952e1ae52721de7f0162a8c98a4a4961a454f5434889cb251ca4062a7a95392a1a21aa7137253d88a9eb397cd650e3d429dab3112da1a9a7c8795563a15a8b29daac5132538a76ac36430f0c58e91d575ea3d46acc47a9aa282898eb169a314ad26c4d95a62984e5928e509921682c511d9fb5429c8b6ace453936116ad6293f575396ac96023145396b531255e92562c744f54e5a845ab4b18e68917a574da9b92b5622f723e35aa6354f94987b2034118a56be64621a9b021a1a794d8d72309b3c8ed14262b24739fee5359ce962e4c522c5aa1a5c98a45c8c4498a45a4c408c944881164e5434f23b572568ff0d709629ce7a3551f21f3143443516b923e24d2386ab42648b918ad0f2326129d109b78ad8f8e5324d699399311168915af949b16421da5aa3c5084cc058a929da732627ca4c62a4a18b0135872c94b54dc8dee0bd80d04ed10a48a8442932449099e9ee16a45bd43090a778088a9e4990ee8572b15471b))
(k 9 15 0x12524b292e466a4af11153e5ce878ed2d4f54c5923e59b1b13149466c6cb98794211d66c6c8893148e3ad55a89296b1d2745aaf41225916a6d5692313b318eb55e2f71da4191b3fd6a4b52923a56dcf1b24a8ea5af14359a3341c4669663219b251f315474fa3355ab521ae70590716693a529f333aaa3a2667cd548f56bc5aa434669ea8921a435ea274b5215dac164a2c6491d21a5a9eac93583d6823251d5a90eb63d5098f939129838b59c90c3d4b92d6731f878969da7aa1ac90ff9c864c34ed88d6ca08b59ca231fa58ed16b1d3d5ee4652d0ca2f5313e91d4b555569432923a8aa5af122a43dda8eae40eb2d3265f0d25a43592ff99a5c7b89716a2e52f3f0975c9e26abde3a56d3f11941ccc8a9e2968a19f8f9998c57bc74788d53d5723c58a0ee8c8f77ab5543393d84cdaae73c420e728ead4b90f778b15164cca7284628458f6ff17af13554e831aa869723c58b471e23fcf1274d58c9ea5c8f5508b519a4ea5af162ce69614a972d43dde25a97239cff3e92d3c61abd09c9453a4952d78896b9c92bc61acd0e7ada8e2867e3c42d4fa50ce547a590d3fe6648c50bc5eed54d88ca4a7d19a5ecc50d0f58e91d98a1af12023fd1d394f517a66c066217a6a9f3011f31d07360b94fab523a1413ec1dca8688ea15e2b910a448891dd229c8851f47cce42c8cd7cc04a488548df31d0c141ce6e55ab143e6721644c9de021147b2129689986a2b2f72842bdc91cbe3a4351d1f22751d8095b23333869bc8c9f272a028ead4454f53e67220486d2602434f78e83dc344dc55ca7d6aa8636a3)))))
(br 87
(br 117
(br 98
(k 8 14 0x20e9743d2318256c2c569aaa1878ab64687216192539f743107649f7337f8272fb3c55a8706b14daa971aa3c486c855aa73de467b24a24a89395826aaac1f2878ba163fc859fe7b3dc3c50d91a1623cf19c8f192a1d5a11e55be44394755c2421d1b0d6092343c12e539ee470d13d7ca1a7b8a5a3d6b43c5c56c2c45de24b61a4f62a29d6b90bfdaa8313d5a8954f64a4951b12e4951b2365978c855a4dcc943c90a5c4ae2a86a4a28e8b29e42f18390f21e83bc48790b41de28b12187a9daa9313d4362e2b54e22c9b93743c5c4265aff11653c8d4222a42d1e4ea1c1e66e935a90d21c8dbfca5a73177d84764a890e59e9128723a80a72f72468590130a727755886c8cff24a4968e4b50d052be68f25569253ee731725a869124b55b0b2528b94792c1de2a3)
(k 9 14 0x2828ba5c45cb5858a745cb57fc6453a2e4d52d11a3c9033d5ac441e4b596858a5cb52acda46c5425e4615a97998a121e8d5390f48ca38bc347b97221a92c8d4e107252d45ca1af18385aa6c2350f53c3478917868a5aba8310d43ca6ab92a549ea2245e1ab96a84362e10646c3446c0646a71f63ee364362e454f94048bc36461063c8eeab92a547dae5461254ab544392a21a9549886a9e468d23a8b90945e5a18c7b91a5c8e90d9191f4362ef10f622f0d3fcf14192b494439ef1b4991b45d2351bed5abd0809e56a485ca20ee5509250b59691b23c91a2ef192a1c1268f968831ec9323e3af756b242357224a41a1ca3568fb23292ad46aa0d2a15a5cc45090a714d071eca3728a76ac646a96a5e94e204d54a95b250f228c7b4695614ca741c369626cab157431f6139479f7175a956a30b529e324492508d729ab194a8ff5689512a8312ae511aad86c8c9e13d56c4509055af5123ecb54a8c956c94648ab27d0b10b51cb56a11a41a55aa08388f85a0d2b4b20f3d27a5695d46bddcb1924625a8c8ad26e468d2ac6a91a5689f21d2a83b38ab3ec4a95a72c8e7a21e790a356a34ab15a27c47a1d2a83a5c34c2c1))
(k 9 15 0x1155aa3d7a60887c9460ad58a494892f45e86b66a54b911d83a22336121fd1ead0ad20f1d66a842b456c5d255e8ad23aa166c35471b1252d5aa31582314c141886a42c9162bd1aa83892c1d064644cc343d8954cc9646cd4d8c91072b41c60f2145b144a892a1a956a884d0cc54355acd49841d2a202b54d861568a52b4408818a82896b4b91a6e4abd1724955ac108192925868d5434aac952a20c46932555031d5089514a3d9643dc355acd51c2c28e1a146bd282cd848c509aab632cd9c884a1aad3147c8835682b66723246f915aa551af49390d9fa46cd92856c34568b90f6ad51af4c51f2284f99c9920af2326ca31ec4d632435f29356b36364344192352c9ec6cf6c588841a371106b62cb4628955e8a356c944f62e484a38cb9582fb1078c816a9383c84a38e87b1563dc9e02354057a2bedca6a88b46c94b940b28b90b567a952e472ab58223d1b20256ad44494b1f7331194ea850ee56487dc65252e48c972b11f6247014d8d523d5a46447c7572a30a78c90115a60c266a1cd1b2ac95a3e2a42cfb2167da8c8aa6c4568e85aae4a955e91527e44c9490a2e22c5946c8f8a81f25b93d852946e1210294d548f20e52c264a951aa94a9285a0e4a47dc6df24f49aa74499932946e12ad1079295549483b563a4a41ab4b3f92b258aa859a17b2525b0125a25b61469255ec5409393c5df211e55be62b3d12549e024b6224b62a49492a5b0124a15b2596c44113259692341d1b15a588b14b8aa37110ab8abe67a8710746e4a0ab5ec960226ab528a8d4f6220b68dcf485a0c46e7a4a53d46a2c92a5646c929172b9eaae2a9520e4d422d271d7c88d895a3d6a9324a7b2361c6564ae164a60e8b8ab358af3))
(k 9 16 0x11d79c3d1b40c216978ea2239493a7e7980ad41132d5187328d134650d9391107b9fc36064450d8dbec44e1e44c426267f04b53584c4cfba1a5c21497a1c0d5a05396e1f1324efb2325ac0daa2e48690d496869516a7db542556a8f10e428fead8d847c948494f0317243d4e3e5154a9cc58892c3d4e3e5092c55a7f12747c96a2a5da09271194ac3d139aa3a977991546cd53e485c9486a363cd1b8cae45291b42df62964a424fb7cab546bd0734c96a24d162424b4ad5ad0d2e22c49439b561b277d8e50d522b252dc3c1334b728e54b55a970e54b6223e52511252b561e8b8982567e7287b4e89d395327d8ad1ca8f5a89fa56952631345c448aa3a2568ecfc95c55162530d445f6d58190b22a8894b4551144cff270e64a51511256c969616c2262a8b89c3c4f62216a45cfe3a1172b4f62b03798730f34495a529fc2790a3e49f3993d127211e67295b133fa64398a51ca79cfc56be4fefb24a9e89f3951d9889ea7caca2623c959ebce2a474ad7cad46aade858fb81895d2c4fe233d798ad859394f32b6ae7f898712b49ea42771e656a1d268b8db149f879af61e2ae79c645ec548cb960623651a7d0f0fb88b5429cfb90b957240c46e87090a5899467d8f326a88c4c7ca22a35acb429e2628df612d45903aac4e22e51435887f22e2644c93bed0b51c955a46d0b1f2143495ca7385a0626a96c4446c55e74b0f388829cbb1581cf43ee364183952f0ba1853cf6072104788f2da9e063e479c3c444f97987dcb5ca56c6cfe2b44b53d90a22e54b94b2068dd6444a7a4955b6f22ad51e688a172d45c4d8ac1))))))))
(br 95
(br 125
(br 131
(br 114
(br 73
(k 8 12 0x439ff0910d42c141cc85738859dc647c827bd5fe2669fb9d4721e9fcee3246e2f31042c6e0a4ecff8488519259a9b4b86cac314b91c45793d39b0485739452373d8b94b27b1b15aa0a9a2b6372b0a69cd8b337fc8426e8e2bc57a76a313b458e745d5e611cea3847abe2e54c51c347aae4d59d93e961538da66e711b7cd1c8d8ad28c519a64f2be9717032d9e673b3988db9d472369fc5c7ba673b42c941c63246572232971fdaa13e97868ad13c86cac9e95a86a7ce62b64aa8aa0b4c5689e730e25352a5856557d4e0e35557cac4ba7dff27)
(br 89
(k 8 12 0x5912265152609aa12ed55ea248d9aa7a8ed5348dbf4d55092349e1a4d23ea393e4c497c651e2929ec8e3649d091fb3125e918d325e8f196a9c49f8fd98a322324663e5d1ee8f8f793a7e8a2622c67b238d89da8c9713b49cf6439fc9fa37478691f4fcd307391c6c21cff276aa5448e3ea3856d1ced4f8a5a8a514e621d5293cbce747857d3651cde51d0f238d891dbc9192721e5e7f1624f90f478680f69b91c6cd312f3fc9dab25)
(k 9 16 0xa94cc27bdcaf1365784aabeaa26c95739333dd0a4cd1b0878d972fd54a2c7ba6615f25a989f4fd2128e9d9ff3315e46c9f234d87ba7cff0a98d9ef231ce7f8a127d0a1fa871ece754ccd16532767385c90b1948454c96a625ca97f94b1237b890bfdd6851d633aa4485fe91a5d3624a848ff50e42eb25e4652125f25a9c3c91bdc39c90bfe9610e569624fc344650d50b544354256bfcb94292554ccd16632424be1e3fe361431b9191943c91c6e8e10f4b1317fa471b35890d2c4fc3d4e1aa588b93554537c8dee1424aac4548a9979ec368f62a646871da9f20a2b6121ed23868ad90bfc8c905485191f6da14e58dbca99e9237eb9e6654d3b276f746c496773314750c40993538db9c1c4a7908908535f22ba5663538d9094352199bfc1415353db7a8e4f8d86a9bc5664a549ec63998d528a6a9edef234d886bfc53b9c868c98c8c990a7c21c9f9782068a86a7e76425211624393f0d7f89f119b6a3454cf5cf3321a1924cdda9f266e78c84cdda9f92864a7c53b9c4353d4a94e254a756bfe4353759cc48572296c98685be670d2e51b0a94aa922e57a6f91854cfd1b52c5151a638b8aaa933345c3e6631b25e18e9618e67217f93110b191497fc843fe6291a430d091a2e7198a428c8859292149572bd2320ba959ea4a495fa2928d27a52e4a9586b25ce49426695399da4652540d141db4b8c876d2e4a90ae4c193f24b4ba3827cee670d22ea3c6c4ce42ff4fa8c2e88f43490ae6b24650d40927214a9296428b14b9528b1623f50d5092543552634385d28a86a34810d55394b5155e6f1314950a4c68e54c2c52ed59ea1e2e20a18e131f1099e8f998c6c3d90f2714616a8d2f54d4f4e225c8b56c85fed3)))
(br 134
(br 74
(k 9 15 0x2bc73266678d322c6a9cd4e1824298cff631162a29369c2c3f91624d0a2c49360c8424cfe24d1657d34399a633c9304f1be7f0b458b116259a3c49a64fe24c49a655e3aca309928e668b12e2cc9345829af5473f2565654992c6e8e751a614e99b4d0e1523b54731a2c58952732665665ed36780c6971ce5ea712f39b3c253094b8a739d1d864a5474ed270f0976188dac4e6182eb5993f1ff6351c51e7ec3518d51cc399a66f123589667b1a659a1cfe34c0dec139ac4518e6c30e68753895aaa28c8b919bc919557f9ec458f687998a34ac91ab2a493f94bf4458d33d947331661bd472785a44618c15993318aa3a14a38a751dd693b04e6424c14b89fa4e930ffa596306f60dc64f0b216555639d9637fccc78931496974751a7c999331fc4394e8b318ff10ea7053d1d3e425feeb398538c71704b3dc2c39b3c45bfda61d47b266539bc448c208e6f3487b1bcb28d26685873a3a7d461cd314f4a58de5899492a7a1be62f10cf9ec644246f44a335559845bfcaf1464ecfe15eb33d521278c34b15e518b342cff2727aa8a36699464ec874595ef12145a66687a364cc87a37534387fc9d290d22ccc5ea909cd26ad21e9995a3c925174ad84899c8c8f126ad8d9822121b48d9655a932a63d83dcbd0b93accfe19a4bd0ba5c842a9823c4733cccc1bd3f2a9253c89f24c15692aa9bd832718691a2f1b2664ed25a58b29564e1cc7f66c2546c9)
(br 92
(k 8 13 0x1fc2153654a2c08b98a4b4b4cd1b232b4cfd7aa3054a360a246a392745429aa2a2a5c452551492a8a8f136851a645b54eb2b0ea5e88733cc328e934292f485ea21ccf34cc311623294a2e76936ac3c3992e12699af454666d54587d518730736aa2c6aa5c1d5255ea8e8e9f12e3f94739828a7557af52610abd1253e9129f518a325ca2a4cacaa2a2aa5a654d5911236d34318b237d444688f3ad143783ea9c439ff3331dec10f3f4ccc63993b266733fc9e75d1d16ad)
(br 83
(k 8 13 0x2f45ed15051422bc8b46b14c10319263dd2d16d518630ce6699268507334d0e10ad31cd9e2a44bcf6971cc39a1586253530736a98a429eb3b51d270f07334daa0e69330d8a214154dea3548c110e49b55169103db0c5ea4d5e304e6234c507946af546c9097126af0de1a50a3ea8d7a037a34aaa30c637b4d521aa8d3c4186ab190d53d92149a241f4c621466b54f624c87399645889121526438ff21d1a6b063468733d90e4999516ad1530eda9c3c889ff332427885f42a4d16314d52b4279d651e1e4152f93a14e69f)
(k 9 15 0x354851d469926911022574b3051a24d224cabc8d95e51ccf458972bc48a2e6651d8610e8569aa424d2264a8c3992e4ad1b4c485c843e90a934591b51822d0a6a9f4c599a7c16254a2e6625c7f22c5ea8e7e8d9051fef50d5949233fe663b2521462a4cd45c8e6619aa3146bd0ca7eaa4b393d548d88b28c9399d1d22264c11fa243554c9d450a1422d6251d52f5878f51da751464ca3422ca33aaf4c11334593f49d334bb54939334893346e8e854f84152254c6cc111b305667f0cd4c9825483db35665eabc999320befd7a88da429924e97bf4eaa364d244c96222c9b2255228b615644295259d4542152731667f16254a2c5097aa3a38a9073619274713622cd35487334c8b50cbe1e22cbd0f65eabc409275557aa31a651a463d94761a1643aa4aa887668a312628f1b829e29b62acc2cd8622d0e35526a1488c10c342af4a38549e34744450bb66649a2c4ce5e76952214d5508a3a66a1629cc62a8d3e2cc46d095091b549cc59850acd9a6284ccf69b24d7aaf14220489668912249f6297aa36495953443d3bac994a38931169fa6899a1e8a0fe49c5c49d1ea2f11262ccfe27ce651b243f884d355928f51b994d24f5927ea3d46fe22cca4a4369091bd121fcfb510da1bd09448d346d0f49cfb5914a844890a22cca28c9322c24d166510a116752151e24cca3b2088515e699bc91a76a393f0944d555b25))))
(br 124
(k 8 12 0xff13e3fd5b210ad90bc430d4e4f95b2713229c7525662186af2447f9e2ad9eb3448e8a3148da1ea1126ad948339a72713e56c6c6998652d270f1423352746d2b459884f89356c9e7ad5024d2aad8d856b561e15291152ad15b27948ff46d0f0938d8a5d05fead90bd41ab3d93862d0637050cf30d6a2852224428e738da7cda31469a4ed59e878d2c69946549e33f1220d5b19cd3f2714724e5612661d3522282a39cd3f1b3e82469709256a38a34ac9127cc254c6c24e57275e8126afa58a9a7657a4e7ef112678c9c09f60d1ce62474114139d1d6648d4727d460e74749c6d5b25)
(br 144
(k 8 14 0x469869526451b241ff654aab44c95b45061c3cc9668b95e845b4cb30de649cc3788964a8d5b250c93fd2a192952a4ff13eb93e91a66c1446851d8dfe879432826f48cff56bd49e90ba6a2227c31864cbce74d91b61a1464a8d7a22c999cc535e32f14669c5d0b56828d2ac95148789928d932510e216653fc994594625e85a1ccf59ab59a09f7fa5427cc999a7e1727fa7cc9a69f48c9728d192cd8285b53d409fe9f16669a465545186345d15fead7adec2cd321669924e4a24c49abc399e2b34a839b3449a2cbd538c387849a4aaf2cc4a97aa36484592f4d4f422d1a234e7450e71b12e4f546ff29a3fe7a5ebc53e22c42d1612691a2dea45d2313eff9e9c45e91148c38a4d16a713e8d851a7c9378c955ac5)
(br 139
(k 8 12 0x45cfc459464c59a76824d173f10e49abd5a69d142cc931924fa8e9613e58cb324d5a8b9f85796249ab5a7252529281bd5329a294758e960912b51628c1bd5a8b54ca4b194758d1628294d8d47259f8a49722929ed1ca2cad2a56ca47885152a733c5221ccf156c95a6fd02a67a91152c912a54ab49e95b317a8a12827a8d550a44c9149255eaf115a21c599be8a21cc37aaa5fa515410b5d15272b13e15273618549fd0f4728e087549fe83630a31cd52c913e285223f5922a55af512227c4f9b4648c3a3aa428e8e49a55fa6684f9aa24d63510fe4ad055af1928a384a93e852b251e82a97e99b251474a89127cc954cf60b1b)
(br 149
(k 9 16 0x4ac6c5095a26cd31268b5e93d4ab54354954fc39cff629ab339ec443157a568a7129398737fa548d9fecd9ec2425555878b32a68a13e61bad0f4ce22ed14917a51d52f1aa8a910a598a754a8448d4eada28589833114ebd0e2b3166a16a8a92f4d5153295c873a5ea3a1691cc430c9350893a288d515522169378ca52afd0b99987fccc3f52a29ab6a550a54c6c5cc9e823fc4ac6c58dfe1fa958daa44ac9e7a292a9292a111a54ae42a52716626553499ea568b050f142836a2276bc51622d2646c76bad863f442bb425eb53e8a176a0453471498f7a38b9769b4e616b614a51b212d51daf105d5354227c933e9276a8f176864a8482a459b4904fa9a711f56a3c58a76848a6c64a859a81598848a17ed4473ccca3c6d45266534fd3b4ad94a8a3f4a0ab3058da141267376a234b12624d8685c9c8d9aacd07328e7bacd3e2c68b236b334d9e15b29444b332526f14a91b27ab5039a7de2ad334858734f9929191b2bd86fd09b0eba98cfb1a2cc63247ba7ce619ef7599273ad86ed5489fa672946c338eb45d14a29728daa649ca5d4d4546e822a652fd0a727c4f926b33c96a64c257b25)
(br 94
(k 9 14 0x10b51c9ec2424531788ad3267a43ca3ab4b97e9db2908b62a9a9892f4c4d5aa8c32aa64cbe7b110f1628a6ad425c3895a8b78d55da0a330e8ecda2813e43d1d6617d2658d86970a3d14a3d56665988742d3b49a2c56b4dab190a98793eaf8ad3249f9d955136699870f146c997955325ce18c7b9d645accd306373a8c4f91b4d99a5482ba447551b0c26cc327a4e8f252aa9891b9e856d153343dda21f4d14e4a8d3a5a673d172489333acf74f8eb34c42a2d5b458891b43ca59ee0e355999655561eed19a24422ce248ab5e33d15a10a27cad78a2c56b4c4cd3e1a55a976a89b1114aa459b458c887ae434c8b4a856a2d73317e9292533328294c3c9994b5661f110655693e43936579a68d89b2b49f75d146189b8d88726c4fd8d0f4589b2b5a630ccd57bf64b530c91870f76848b5612514334519552a0ce5184fbc516715a96542bb4212972668b4fb563211b4fa1f310b351c499870f4aca5fa051d1e323f6aa911477b8a35c9aa8da7c3d953319a64995310a3b4cf474bd870f0955189b2cca33386557b264b49)
(k 9 13 0x879e8c90c68730e52ed25ea38952e61612a8718ca328e87992c394bf478a361930b06728d92c394bd493a3e5c8a3cf637051ea648911ec5698cd3438f53f4ed076a2ceba998ca34f8cd27c8887b76c3c278a721c9b338769d547470ed33946c961c9488a323f47eb56624c46ac64da4a51940839ea2a0c7c8dc249e873aa73d8fc44324ad7a843ab4b3942c99eca46689390ead7a9da2168712e9f7ecc43d88f829293c5da11ec33259a27c43916ad6ac652a126ad11b356966689f78d1c4f9920673eb15222459a812223dd3e47cf713b4595e935689123e6728c7f6486ad2ccd1d64990ef1a3a5419d86a99287691966cfd1b127a68f1a38f746e0a2172746dea24e7323e93a5daa1464ba55fa27f19495da9f12351e361754d0f192893949f5ea23e938cf94974937e891a8f191ee8dc159a910f749c94a4aa6c6c4a6367d7a9257e854cfd4b24af176846d2b1941478a372566b2692b3))))))))
(br 141
(br 115
(br 114
(k 9 20 0x28e855094954a2ca3a7e9b03e4c10ccff535593656d491524d5ef5352c9ea962b55242d1d17130a90eba3a7e855589f4fd36296a3a1499aa5161362fcc4f90852353ec15d94c1fe9a9c4b92553e214fd5087fd4d3617285559252a47fa6cab448be26a9f2668b3d8434fda9a847eaa49b919f20c9b7d4c27e864950da9a15d624a3fd8a4a9729f1122fa4a5caad827310a4787e9841fe7e854d825682a3a6a4d54192a15561724a9ec98a1a8554b0c5689ebfd764341c5765a50afd2827fdbca4abe4d53f2745e620b1285fa56c9c5c95a8505f4295abb9f8a49cc26a715dab5f21b48d3f42c90aab0938e73d4aac43fce2ad60a4caf8f9a3943246759f3471827c90d2f5d749b789f1873f1cc7f9864fa592529630e7e7b26a92a62892864368e1fc6b15e7eeb428919cc9b3fd760892ed2444a462e662fd2469892f48e930d3e552a3)
(k 9 16 0x1467eaf48299a62a4af9136499132a5162467c9d64f2f5470d1fa335f23f455947250f9519c57a28c4585751c8c4954623532f90ae4c93542bae1a334fd20a304cf7ea54c54649a92b0db1a44306667b8bd1ecf94d8a92f42160a86ac5d6214d526695304f95587c9d7471524a9f275c7c2a4cecf21a7c8215630d172fd4a90d3f5527f618c12421cc85334e28b1aa42a4a5cc34668d54150d3f4b29512d4956a62a1a2659af949cac548674293651d163550d04ac7e6afd3e445daa5a9724a9213e58ac113d46a1a51d6a5ebac7ca2e888b51fa959a8b52e4953e46a92542c368ecf39888b5442bf442a2c5a99e7c846ae44167a953144abf582734989ad7d273fc82cfc3f486a6ad5939fe8916a6a91a7eb045ea1af91355aa1a51d355ebad469f0a633427e6a86a14869f3135593510e3892a92c8c869f3134589f1193f656951132d90f0d22696895869279292d4d59af9498929d6bd057cfcf627d122f5d7350bd57c5c4fcf6919350af4775c342561a28f2792be546ad19a3058a24238a4c628a128e0a818b885304b919eb5222988c18c87d9286d22e9acb572d50939f839a2f2d0be234e72160b148898233e2e284b99abf53e1730515a98a9221572fd54890a4ca324a1aa6d5c8bf311252e427d72d5398992b526cf087a9ac6354e651c8e1a434b521acd049c3532c525a86849abc49a1e4aad7caec4f4ad628146858ccd4568eb51c957a147111314a851a5633451422141ed47114a89556cd44a8a35ec959a4d454cf54913e48c895ec95fa3f46698a9944c2b4bd9899e5be472509f33d1e4c95a2468951a561ac9))
(br 139
(br 73
(k 9 16 0x27a9f2c42555e30d428f0396db2512b0d58a1490a82254b52858643562992a23d6523d53d9093e10e93c968249562ad1463950d4299a16a24abb1cdca66a845e9628516a58a6449501a085924a86a16a658ab4db31086a14bb5697a30d536695372949494869fa8297219a569a64a4352b5124b011fa62a0a9288d8092b3d9f8fd414952f45195a6915e51a347298a5e95a9f10157b0eb6890a1255864f9622f44fa02b516abb176cd4788b1015aabca0962bb4c8cd0595da1caf0af92a034127c4a9ea92ac55ab30733fd5a468fd21439ab53e10ab5142cd61b3c598733fd5a2d4ad2555e2a6adab4729254abf46292b05a08c539472bf5054351a18a72aec8510a5f25aff0e25c8fd4353d4a94b569cc9692d4f60a1b5497e8a3d2482d461b274f90d25af527b0549562c118a5e99a2b5312da56ca5ea82866a0a5ad241775b38838aee92f5968c1265471825ad325f2629528a98c061a3d4c52dab5071a3a02bd073acab45a97a2bc7349d5b6112a728a35e96128f59569bc5d9ca5e9611775956ac64af9)
(k 9 15 0x264ad7ca1c7ba7c879924fb3c3253221cc939542568648d580a842150ead66891325011013259e851f2ad54c8c0fa1dcda4b0ef274f8812a47f95e8b0b92455a224829b5328791aec224c1ad8f927cd6354ad27dee2443f50aa90852d4d5b69229f678224f9439251257ca1d2246ab444a462b5f2a10de224f921491953449257cab50e67aa4428b96a8d57c87d2e47e9c59e27a7160a7d76731424c8bb3e55e1ac202929b532bb08697a85142d5808a12a5ca5dcc4a58d54cbe50e1f260d1c52d4739b3c7e8896a88792a024952d3f472901445ab3d38aed3ed315a245622641d4fe951aab1a78d5264be16295162ad39856aa45687f6aa840fe39d1cea356026483fac55a9517657a64de15a730691cd5aaf1aa2b4d5399a7471016a8f115321569fc23c38a022c64a915686a9bd32bb4383d4fd48c9c67b4c5ea8e678c13f4ad2f5eea99cc244a63541f5aab539aed3eb30f54c52d7c87aa04e5255019183951a2e50121a5eac6d528c8c5e8ad2edaab312221a956488d5694b7289923576c115a4c5617290d17b25809494345e95b25a389923576f937840be4ff0ae25a5e9fb277b97633089358731dd7627b277bdad3ea304d5e2d5264852d9662655e2bc224f9a396d0e2cccf0b35083cbe4cf0f2812b698c4467cd53ed508692acf4fa14e61aa3949142a542faa45a96225552993f8a10bd175f34712acf0f92cd627f0bd4496643d017cabd1e292388771fe4a850c9396625f0a98298a2449f405636a8c92459a2a5ca8925a21a5ed864a434bd334ae404e53fbe546c3))
(br 123
(k 9 15 0x20ad50951c4b92b50572b049a89ac4ea61ca9aa4aad58acc2ce5623c60bf5ca56c9324e39acceb9a83f5119885cc15821fb35599cc414e6eba9a7c909257285e8eb45ab445b243ad16e517a2155a4c5fa51a7c394cd255fa56ace6a1cc354e74d12572b049a851c15caeb0bd94a562b5ca254bd334990e6ad9aace8e12a73082a169e4d6264153528b4d39a244f8f53f52a5499a72cc472b049a9ca51ca64142f4cd388bd2b48cb352b3539bac314f5789522f4c513548ab44d55a7ea54e64143892a56cd59ab3a9aac3d6a664935548406a6893ad7a11a4a9124292753085558895487aaa5467772872a446aa22bd04acd5fb3120a4457a215caeb4f83269213e959a891255cafd0f59aa6566c312d82859c16560c94a91b059094b54c166c966925255fa0e69f153898e6b356d7c398fd2b562619aa11eb5354ad29292bf53f479ab3c66901101399190fd42c0556404f7535e859c947e87b5eb240e6b17eab5279a84aaf43d6bead9085752492a142b3254f5faa904590b41ad93dac8519dc4dacc37a2e9a2024a9ec4c50a255013da2ea76f13126b81399521174d42925073558a9214f625587317ed7c59c9dcb23)
(br 147
(k 9 15 0x186bd28ef91463ad224b4fd808cd3f4f52b4a395abd9a8ad149919270151e1a146ff28e80b0df21a6871f254b0c398c33faac608fe93729dc868f60a93950d5da1da632546202869fc43aec435928085e9c4f537a8e4626aa3c4ca3a8c3254723558e51ca5e9357c8569b4bd3e5a74749887149518e243a4428d7a6712a25552c910e1c52618a5c9fd563f552e561cfc3fd475594d0bb34d1225582284b12b4d37cd1c60a9a2547128f017cbfd2657c26b0d3f6be7f24c24df34761cac5092a434335933512a62b950e1fc569cb29126354ad3fcd4415358f86ac344892afd3f926c3af8671aa7f0956a9cc6a93d4b532c31826a95a334ad4357693a387f0feab048944fe7b1aa2b4bb4c856898a7aa4b55ca7f4a9bc1ce8e3f8995da1e460fe95264488ad4c8254c59ea929aa1a72b24fe7b08fa38953fb0c2b4e619c9aa1aa49ce8e3f856a44995da1e5eb325a92a9a0da9347e6a5345ea9b2543447cde6490d4fd27050ad2ed460a32161a5987136a4d1f61cd6be1a659cac4996669b94545612e5770d0a330cd3448d3435d64350559cd42b66a34cc324c7d2b439af64a4944c89328d5b0196847982731496aaec1e5263ba8e1af9a393d524f91a6e517a56cd48690d525f24d52d4f50d598eb619194d46a9ca8c9eb4969d1c809ac3f66a869f2435665250d69aee5e292304f9b19cc4c66a4c50118a5ed25f2a3282a69317c8569eb5b9a8a32147c976d515b47976e5176f5a4b4ca49497292d7c8f917a56d6e6a2e4a3adf4926a7c9cb5ba6a4dfe9f)
(br 51
(k 8 15 0x28dcaff0f19a9ca21456bc4bb69a7c27d7a72b0c2ae265184d572fd3d52513d6a9527299a26ca95ea25873f08730d7a4f54972c8c2152a6295a223354957a20282a4a85728254a39aa5abd7885590151af59aeb01ccf15a8c34b53d6a8957e95b354f84690b0524aad186cd15661839d4c9f30e6afd54b3c72a92292d52f4952b456aeca92a6095b6c666aa4b350e0a15a98abb4f8cd618525255d9e29f1e2549413559aab8f84f9864cad4254d261b3412b3d4b59a928871ce6aad0fa568873c542425014c89ebc488a6acd4ab559eb305ab3e4a10f051fef5468469255a98a7324a5a98af116a5098abba685ac94728a95ac045d952f5969014957a4d451b1496c059a0877aca433c8789cd480cb42cc7367c955af9)
(k 9 15 0x24ca30e6758619473f30523156eb86a5424ca39f87326ca375af4559462789313d82918a3758c32ac939fb9430d1e3fc394fe5a99ac34d94625a5256d9ac3d3f49be4698ff5185d8851b5a69b1a651b0e7e6087aa0292b4ca30f27318a4b5ea28c7324e1a9292d234e2bb7c8d328c27b01495ca1829524a713c9cdd69f08f278c312aab398b5304d5254a12b4f11aa56aacfe1cc9f97acc17aeb51976166bb1f215a5b75b4c75a8c3acf9b78d33ae1e734f8b31d6599cc215d61d7358989a95aeb39c3d5622486b041eab196856c4e6af94983ad3e730e5758d53350d39512a3166549fc508e5428ab122b36687aa65531f6193526a2ad7a72d34c105ec04c12b4e64593518242b9556202e526a96a534951bac699164b5464a4713d526f97f8d30d32ec739aa7c34cc32daa4117254053230d9a284996a89ac4c7356acc60880cb4a69824cc956a0734fc9501285aa66839c955af90a92659a2a412d1639ac49f4a873142cd13e58aedaa24ccd2a4bb24a4a9cd5a0ea91a2c2db0c235525895a4f9cd0b0d679dc4f97627c2b5f2cf39849be4cf458d30e6699cb5b25a668957e9aa56842db4356db3586b3c17a66c94c52b66a26a92a15ca2d28586bac949493344cc341cc8bb6ab66a0997a95abb96be61e3accf10d42aa421a8575b944c95af91f28b0a16995ab33f91324c54854db492a1aeb42b0c788953950a2ac5b50ac3549667f0cd29292a7aa99185690a7caa626244c919a3ab5466ab5661aa56bc4cd1625ea15268b0e52a41f36d9aa4aad4f50d89866a1a56be526394b533458b547aa645b4a2ad59aec9291a2db25a68952a478952a19e880a4a36a157a13ef17eb4e7e87))))))
(br 106
(br 135
(br 73
(k 8 13 0x4d4bd1ff0d3942acb12f8bd15ae53888b4a9b492a1a49e3213ebb22e62ada249690d39632970f79a93525e1acf0ad388ad368851ee6d2025ca5d7a1fc8b2143b9b4cf304809754cd72978685a95a6d156c10ad36a5dca0f54c4e32d097b5ca4a3a9aa19014c5434fc9df2530f7959ca4f8f721e7e4d443c34428e6bd395121fee50b65d94d93c358225b4725aa6a6a7a91386a03277ca3c4ac770f1a694d7fa7e4e07d869274652d5e9cab91357c8b115dca714b84d53e72cc50117a7293f257b8bd27ea9a549f276408ee972564f9cc7f8ff78a2d4e7b)
(k 9 15 0x4fa5c1852e67a1c2850e3e5178589f7b89f2859f4304359e4ba1e5e4eccf26b17a188bcec29e2e4b0f95385094f3567a1ea633c4d5e2a77f98c3e50e29dff13087509174ec9ad4c7b4b8a12629f7b94312e205127ccbc4adfe7b5390d4d4a71438b9f2b51438ba1ab1679cc67881319254d481a182b4a797a1c060a069aa731bfccf86822e262629aa1e86a719e286734389acbc43d0cc6ad7c83fe5e632aa1b6da2da53c661b33117389723e64e445353188ba6acf3e4e7434faec4590e0853c50e8ba182768b53a4f4314e405ef53318f92665d853d0c852ed173589853898cd4a6cadef3b51c9da8f3311212b35679f35314e7c87c99ea751e6a4d498af6234339aac1b4cf4387fa1cf63e53218cff224cf1ed5a1ec2159e3da2c51ce60fd98a32e519f0d42a1d42131435f287042cbd1610d439032f39b3d4e4b531495112c6a7a76a9cd44395b3fe4e49492cd5ee7b0f79d9fe1317ca6b4d44525a3a3c576625766a968611ccbb0bb8ba148ccd4448f72ece32dba8f90a793977354c9252021ce4b3526a92bdc9691798a4a9aaecdb6b0e68b93119e36c94679cc67a148690d92aed0e26b251f35b9387d2048517642a1d2710d679f27353cbd3ed30729c5011cab94b9350e64bc3434d0e4d50d4ba54338e634c734390d2db2d4bbe54219c729fca9a86a39cd560e598a6a9712e9899e7c9cc204e53f9090c6e54b8a6a04bd29a2f662e539cbc103354b8892628ca5dca4d5f26707f17a72a167e4a442cd6a67b5392d4bc9891e16b314b5f21124b8dae50e70d97d1c29c96b3e5e8125a2347d21663110a7429f2215122159e2e4408f2951fa714b83c91f4717280a4acf08992bdc1cd1f1f36cd53ec3))
(br 123
(k 8 13 0x1490db250a17ec7c6295b1120a0896090567c96125347ec2c91c14495264958222ccd147ae9ce47094acac25c888fd9ad0d3e1029713f51c96a7a80a4b6b29a7da6404ad27c4c4cf958b14895a14c7e8ada29cd3f430c633ce615a8989a3d160de4885b8095a9512280a0415b354b83e9bd11988fd60a7d471715a0f689ab65a2e5fa47d2b48c96ab496a6a244ad91b14568912b52b3d8919189126a9f11639ab513258484ba8cab0894b62e4f5358fa4a9f038946495233f3d896a44969cd1224c952e52ead8888bcf45593e45d2e2d67f3522e2d67f2523f4d12e26c4890a36aacce2ac731fa9fa5c84a268b3d92527f4d51c8e02bd042a866a4a53d8b92330c2b4b50857ea866b1311e61844903354c4449354b96d47178093d1871f03da843da8cab9ec8e0ae5)
(br 147
(br 89
(k 8 14 0x9f1422f53e60d1c0f6814f8ad478fd39d2b1f11e3d839d1d0b43823e325249aa9236c96134724a29a679dc7d3ed311e4365e2546d2127d292671094368f2f4f88724c47d0e95569094649794984a1a4250e61d1c61c7c93728c52b46707561a3c8ba1691bf4a08892129aa057a85cbe029711382a4a668a19683ca54a1868668672be793da543da86022c40f7234bd629513d8287b8983794c7b86a85ca21c47aacaf90e7b13b51e1a11f478487b85a4d5a7f10e2c4194d397a1d2e18b6b24a44d5a1b54985a3d26314388a4a1b2f3eac43891920a8bc94fab54f885a4c4f8e742d0e6710d4f86534d0f2f1023e87d45c5250129c2cde438655049649a3d32bb17627a5ea045da65ce28e85a5480976993791339c23c2c951327e86f858a4c2dcf013d90510d254f2449194250d3e8d340d1ca0aed3ea3)
(br 114
(k 8 12 0x39c7729c872134d48c899fc3051e29ce73d836a3c7b3f87b50c38a026d4ba4c404a74b87f25d72172975ab0c498e2225562054e21c868da44aac36886cc4fa9f5c8ff29c91926975a8498b94bc35620559cc63539268925cf910e4790d465266d56aec30c84bfcee49492c2497c653e2d6970b561a3c7b0971766d43cbe7e25f1922e7f88797c366208d53ad4a17c84a87b56c2424e76978ad0f2a17fc369ad3)
(br 124
(k 8 11 0x930335226753b0c85949848798090d14e9112a9f40586972be4aed6a1a464b4c12564f8a3c955b0949850a448b8958489186a7c3cc058673043a044c98d4e24491a3431a6556126c510e44d5625b0b499b450d326356847a4c46a7a264a78690d31613434faec84a1a434995d96a1ad131270d10d3c9224bc2d4210d4fcbd4ed325a5261a24c3b92a5e9be4a14e4cc352509524c6fa3d2522244f507f98d32893157625b252550b45d1324b09568952b492d8c56976f507d92c243a8fa51d1a2b56f0f347928934ac353e2b4544ab0d147292ff869258bd8c5166292c2e02a3)
(k 9 15 0xc109385b4c98896c646292a92c25823fc60925a6c1576464494da495830569822438a5d5aa48fd808891b64b099aa7c538fe27d014b860a9c60881a1a7d762027930492a5a3d5224657680a043fd124b4794b8fd3d5829f5188095aa723280a04b5a4a53919495015da7da7171565189334cb105549a8d222acb15d851a4469ab45696260aee26146910fe4247b519a6ad0da2ad12bb1462ac935db064a09761893519a61bc9360a44519a6ad2ed4e48c508a169cc42b576699473f8089712e42cf6a315624546792463f89111a3dab5464bc24c10b10f6ad0c137a8e1630c8753851c049fa9aad49b4d2a186974ad01097619a65da9c0f628d24592545392a2cb05222644492eb93057648d3f80a8d024c44994ec10c19d9fe61a5c24498a9aff2986d4794728f17a187318c25e133397839c5cff4bd82bb0f29f86b1dcff1fe7b12a5c9e42b64a4cc934ac269a1fe99112b9988912248d1fea39269560a8c4ed2f9f9173fd2f98830a54bb29c51a5e3dccc569b69a4bd251269529d82d34fc3429b2b8ca2e1e61a14e8948e1229b0d2030942c254b94f89ac2602c34b90121480a444353e48a025f094c35351017ec8ec613e3cc344f92556c269a2033f859ec969fa8589f2b632172798688599e0227cad26b0184a5d46126ad101494da435192128c99c425192dcbd1229a933da7c13f3b42cf6a30978fa9fa485269b1943486c2d2a4357221d0b80a5da6bd))))
(br 153
(k 8 13 0xff24a88b9cd314788860c45fe1435dc45ce1763f52f1f0b528651e5e6d9689756c64269fa1c48956c466a9f13e2043fd829f5192f09f45976cf10a669a611131cbd773f43851d3e8b089304a30adb79ed16ff09f982815d8bb27da627c8733d172f538bb2b5470ad5c8a391bfc254ea5da022b59e2450110e0beb931aed0214669a05114fcbd2f0d048c7397a6cab246a33386d1ec97b4d0e19c27d132f080c8dfea35391926a33c0456cbc56a024fcf6a37390115a1171180a1c51c9ac06229f47c80a128685c9e456a026388bfd2ebd1764fd463fc8ca7cab3385dcbd0e10e435832f23e03dc36628b89bfd4e13c670a76087191cbc55919a1a5ebb24630485182738c8c189a8dcee5)
(br 159
(k 9 16 0x631cb2324c979195a90d12aa1488258b74717b112b6a3c5d1f4f88ca9c2da718cad48ca3e5462eb972b0c10e9572a022769f21687338c3478811f438ab5012028f8b85b111a3a7c43ab443a13010c32f63291b965eb306295ae713e47c5eba10d48aacb7a648b99e49a7c45ce72595b42e26ad3089327c5cab52e51c488b3a3d2486a6489889c3532ad66880acc26e462b6261bc80a1d672f1012b64697b9e124bc59c2d1110b51d2a5c94e214cd25e032310a66c4c29d2229d474f93580c5dfa19e499671142c15a5ea1e8f1313e44489d1d5b1778a2c42d2e27dce22286cbd173189726e4642d260814cc5e2626c33b14b525e21a7547ac40ea4b4792623d0ead2268b8810e73a8da1ed260a22e53226196932f86a656650c89a462469b21d1397c344392629c639193515b2589be43793e438b12b44d50e996783eac4b5264ad73827cce4b89973a6c4c95aa08ca8797ace122cc59c44525670b0ad09356c95f313016329a1d8cc62645692543a3d66292b0adaaec944ccb62717788136b373c7c5984655ab343cbc27c8731c5c4dc8c43a2e10f2f53c4dcabb08725d9e26b0126b511164b89743d1c3f92e12e42b3cbb4f8729fd0f6b8b88710127ce58fa5cf644c618c3214f12b90f470c38fa5d1e10e9122e7f13e56984488714f95a9722e26d2e2e492a650ebb2564453efd0912229f2ed0e4652e4454e8bbc41866f5391730d2e14e610da852329717243562bb43b965ed310d2265ccb502227475e89190b2f90b89d1ca7379194453b4f89729c12e669dd22314755e9194fd1c5392ee5618b31223d97a2edca59c8c948b996c2dce42c2f987472ec30c6f12a574893e48e02fd186318b62ec94a0257b1b962ea3)
(k 9 15 0x10d394c13e4b30e597a9c4b61a25b1342d6644dcae725a42c7f5992524b2d7c89f2444fbf415ca727b9583170445723e6172d7f85ec651143443445c0622fd42421cc38cb965e101a4acc2b4e284be4203475992f3e586e58f89f2b4e5166619c43695a72ae49a861a8e8e4d48b808a31355cb0dcafd8ba5c8984cb9e3e1024cc244091244d332d978246a744e5f090b348e8e39c519dc5ca5c25ccab397cb61a0a4cbe1a125525672f3fe168fcb48f8991330d10d5151ac52264cab65f097c9093fc7f86348cb373c7c73831a5dfe4b5093fd3f2f728424fd91b9c28e46ff20a9a9097c9ca13e4d5cf6b23d671f24a22d5a4a4588b34ccd5fa1474f8712e52e53071495668f09a92972a396c5ec622695bfce70e759c7c19e7c9ce53d4ce639ca71f2869ca97318e53e49f518870e280a5c4d90ee759cbc569ea9a8cf3e447946b39281cd9e59a2ce5252c17e8678714f9cd130e24f8974c8990ea4cab51eb305ca0582599f2a396c5e96bb226425311111ca5ca5e7689cb5fe0286024abf52d9aa7c4d53e4c8f14b68e27d2eb328e254b91357ec052ebd28e27ca725d867fb963e27cb30bd27dfa1325ec9467ab6123e4b30b3398b312544a7d777b9699c4f8bd25ab31e2f9a3884962213254caccf9435762848ca7c8c92a50acdca871fa3f467c26564261a21b097c8f972a9c8c9fa849199a84a973472329f2b57a7c9554242ee925ccb61a434284ad96c65ca979787cc944a838a5c398fe37acd5b4509ec465e29c4bae4b5a54a11caa3948a4d2c4f97652e02b313e40532cf9abf44f89e0b333d42533f92f17c5ad42569c42f48b2355ab94b9471f259d2c56bc49751cb62ed3))))))
(br 126
(br 134
(br 147
(k 8 13 0x203232467f252a387b919cc0e5429cc35abc479fcda4042355ea70ca29dca4a9fcf61424a94f092bca394ee54bb0c3987b3f83d8db3f578a1c5d0b0b996a136b3952e45d0b60a4c424e5a692d3966215e3b9cb2f918b123446b9446a7d82bb0c339d5e555010f637abe160ad254758b91761a168f1ec569932f3f89913e73a448f122264cb2f5dacc24659b9d5a2e5093053e19a891d48d6492324c858b99aa7c9789f966e79a84292a59cd647010ad1d4eec93d8648c115526771829f2cc2acba95488609bc8090191923649ec8ba4c64b0d4e14e7b1e475126770ea3c8911e66b7112e59c24405223a8794250a515554ac8d7aa3)
(br 139
(k 8 12 0x26aa2acc2c49f2666a96b3c46b041873559abc4f9167292d4bc3fa3c9697680a5c15c6f8593ea3598ad132499f472a344f91aa312a72a5d834b2523965e9a84f962ad598a7a5ead679452344693e4ad269560b4c94a5a24cc39a9474bc9ad0d9e127511a649d25830f10e3f95e3952e0e54b89f2bc72a5cb6530fe3c4cd57a3d262c68f13580a5d661fc43d1d0b33c496a64d626932469ea162b4c994d0c319663250189cbc3190b59858d1d0b89a3d1639433d0b5689727d0a536986193e3d4c9498ec49a1661a3c4a8951d696428b33259a4052e09344d2c97252857295d473f)
(k 9 16 0x12e1dc8b0c697a1ccc2863da1c91a9d162b5a61a6ad12d4d62691c052f3f0e527e9f2f5465b43793e91182459235187b57ccc2266f33d16324af30c899874751cfcee19e17c569b4bb9ec5887b54b3cb39fa2c9f966af16648ccf99aec5d8a172b4d0e12ba2b4c3d8d3449834b0af918c96099f3303db0d5e4cd2307baac4d161ca852b5a61ca7b30c6187b2bb25473f5394739428e8e1d5cb3f18272aec5d93e72b4c888459d68e5d842a1c8d24688af6029b18640516998655d8ad69b3d2f2f10e4b8a725d861873125c98d0c1cd3e6186927d124ba3e8e1524c8875694c399174327e1524aa1c97a99ed9e14c60a3c306a6ab10e5391e29cf624c72dad5311f474bb0ca98954fed62a5333db3e52292a725287099538871a661a9cbb59044aeccf4cc22c7334d9f67438cf4b88730ccf2ce7b53cd45d9363988b25ca767884aec3692e5b54354d9e8b4386796c679cc428fe39a9c4a8b972a5d874719e22e2633ce629d86c997c3c5995e4b52b08d265472319e59a972f5d88510f230a7919ec919672f01ee467f42d5207b64c8c49cad9aaf0f65984d95d924a61615a7284f4a90a6695cb991a8e7ee7)))
(br 139
(br 92
(k 8 13 0x13e730e54b89560a4c67982d30699173f928931ca8b126bb948931829f08d7aa5e5a25c9313e8b2ec4bb4e6a234930e54bb4ed6530e54b89a9ca970977b95e72982734985693f251cb290e52b5624fcd5164a4438c139527250b142cd577430e54b90124a1b6da80cfc39c3d1611672a5c45b3cc15d8bb2b4e569cbc608fe304e657872a5d862c46099e9f45846b0496b3d768f0e772891b958620272a5d7a4fc4ab053ea3)
(k 9 16 0xc129693182d31ce2553eb324a938d31ce4faced6530cf30497a589f284ad7ba4f432024b9a62ce4f2f12625a405cb4b49d2e2344991a95608911224aa7cbd5985ec9646a30af48962548a71cab1116a97a8578e645c8c3958669a5c87b3cb327a24e92c14a89192e9512b4aacc3dcbb22e464ba154223493176870e79a8d324dcb610d32ecb333ec64995e43c9425d666992514ee55d95c7b84992ac133c58aced634c92a4eb39784bd2d27a19cd5a394511ca972cc2b5ca4ab043d4ad7297a244ad3952a5751ca452c8f9173f9e8438e2e52c7490bb89a92f5968b358caf1830f12619aaf22ea33f9284ac50c9dcb3d0439db131c5ca2ecad24e9f2a4e57acb45789733ca7acdee25cb3938711ea508a322d5b13283019fcd45497a2f49386da5ab458aa56613e6d1261b4754f962e56094b3dd9e30c27d8236967270ad284da8514659aa67f25b085e91a731763955e9328c404e561a5c7a91a568a3256934ab0454b3c6697a17a5524a650bd929d55a27d0126b2b0ba3aa452ab3a283dc7f5695e9330c1eae561a5c58892b955a24cb14ab0456b3c7a89f9ee1955f25568ad0b17bcad2ab394a3c4d44b966678b333c9f9aa569218649a5ccf15ab3093489764f8972cd5b2d0cf4590f27d2b357a8931867f16224d5a4fa2c27c9356b4c6492634e7e8914550576698a3087568533b4fabb162619fe9693849ab43b55a64a3e7eb32c624c58a2e1e58d7669b3e4af1))
(br 114
(k 8 12 0x27d5a166e727cc34787334cc35ccd43dc8c4a850d251e5c84aaacb991c14166e751e4e192b325f1f0e792c8e8a0f64496691c9d5612b3d14612a51b9e4630d2f27ee759c96530924e162c3a3a5e20a49e6ac309749cf64fd0f2f0a39fa4e26ca322def235c82167f351259f898a6a85a8c8d2755c4c4b85721e4a51cf725e6a30c0db534f83d92e8561cd44f95343887698a70659a8b196a5d872f5c8a9a8f2528e1b47ba26a735558499561ed86b912657461aa4f624d83251269781ed2ab127e95ae451e92a961cc6530f)
(br 94
(k 9 13 0xb334e1689a3cab43c559e225e1e8490f9494749c25e7f1144c6196251c6722d561ec9778c3e62951925594919329859291573187819d570f2aa48e562ad53879ec24f0baaa56b34a827e8e979ce34cb385a3c57885a46917b95387aad13252164d62208b55cd62625e91c4c2ae27351a6879133c4ab9fc46aa22c519164ba5428e7e459a711146699171315649a6b0f988ab54d3125e1ee5219c8b28d573f058a16f755c8c9f9ce4fdee2be4eb392ab442e5a92861c7e6a25a2268f0f0a99abdc85a5ea619caf22c8fa465064e9512b4cd3f88a468510fa9a7f250732a489a46857b833d4e1e1ec672bca393cd5570112f48e4a2668b34e6a3dc34ca322e6294cfc92a7c7b9a72b8593527d2b15e69c7c6992e98851a9c87146672163d8654393e97aacfcf788893842a8e7e69917314b52508b8989734e3f3580830c7b9492751c9798a544492e51d2f9893188d5422e624a67f251624f844a1c49a5ea6153459a68717759e66539ee5e214429b42154e7b10a21cf29761cd61eb9)
(k 9 19 0x7b126c107bc8ce7450932b4b1368a739d0f0e6f73d8af2c439a4d83290f7458674d87b5890b4992734d86b9216f121e1ccaf938a998c7322448ce67b7baac2e60a429114a86d24f45116ab2e485a22f19f90b43d11989252b49512a732ac1cd2ab96089f8ad93aac56c4409b55986850f6737b92e5d88f3c5a71f1ee1c4892b450ce6950f780873568734ad4d5612ead5c852542850e649a55e30f9aa7c49447957492e44ccce579537bc063e2028b3dd33888679573349c404c955bde2627c5cb0c4f9563dd873112a618a4a4b331254c5e25cd0c1964b5345a5a2adeecf8790b44461c3c9abdd2395888a2685bc4b92163dcc63de268f0b94066654c21d73333180ad3d54ef131cbc4c451cfa328a72578972cf87896a631115b29858c942c4ad01468f6b99183dae443cc93d8c3aef5585bc6268b14223c8b329110cf1f1730546829c04b924a48e0214d7243cc989bdc89a2d0a42caf1228b21e43a163099d2aab2161ee1e23443cce8515e9555828f0f929f44961ef578825ca73dc3c1eea3a161e675cb0c20285216955583ea7d72a39faa425e8a948bb34c619355da1ca5a5e3e0a32ba44ab3c4559e23c55e69a1c3c50e6193e97a5e7e42ca310ebb2569fabc194ab9fa55ce14964ca49aa164b6a64d52555c4c398254e7535592912a7b6189aa55cf1f0e6325012b55615b2515a0ae9580aae7f230e612a73559ce28a7b9182a65295496172b7b8949e30b10b788a126a9155b344a65e918f51e3555161642e5642455c4e6aad25219c8fa12735590b78a564eb3)))))
(br 136
(br 134
(k 9 14 0x7fc2e5b470e718a3aa5e5a29c53d0e432f116578a76087b28c8992ec17f9ce39c4b89f2b4bb8b9ceb309745d8ac19684aa4b1778d2c5e90e9d88997297242a797892ab456bc62ed30bb28e8e18abb19e43a2ead898bd15e2bceaad5c87718a5691e3da1c599464d99e970459ed8a2cca356b9e022141ed92569768715a9715959461d565e12691a268b3d95551a9c4f88b649762ed0a27c91966c92bcf614f26d2ac951b9e421169509f4592b69a142c2b3928d397ab4a3a2e33d0b30d2e8f12e2b445b252b539ede33f12a808ad4387b5389f30e8e13f4729d2b7f92b052cf72b90829a14919eca39fa545197626656cd022c8543c8e7ead73bac5d8a65686992ead324f6214ad1824295a9fa389715e4593e22d0a2bc8b5684fa9c9760d0c27cad0ad15a2a52a66b270e8b2bd4e4052e7b2623258213f874b8254bf310eec10ee3193e97a3a8dfe17656a02870c15d8cf13f4595e7b6494580a9c9f89f6789f6082fcfc4fb054621c893044394ecf45d1c3195a19a3aa8c18d4660a6c468ea4f95a8ba3843a476128b6980a5e5f33)
(br 94
(k 9 16 0x224998a7899660ad324f6a7a9cfc9987b9fa8c999864fcc35393f224b343abc59878cfc44d1d0ed31e225451b1475a38953c4b94f834e7ef1514c50a7399335ccd55a4d49a933a9cb6029728a78878b25011e2ad438952e45cab425b539ac052e28c5c8b94f5e29f24aa295a78a1c1cd5a2e45cbc53e57a3bac404b330e7e99843accc30c3a5a667b5784facc7b0c39aa5da60ce9f30c9acbc95a4a28b2f27ec39a9edd71f135266af09f4be6ad34492d4844c68e8087522d5b330ea4052f27e6ad34b812f2f5ca03351434fa5e5565aad25ea375bfc29c9f14e5cb0e6a12f9aa2cb92ac4d5fe559cc27ca77f9568525a2e5019a8c321e4a8f44878857a998c7889aa5a15e4b470cea7a99cc4fb4c4f90e4246753b0dd62168b18c4d5537f93e7312d4d55a931e25c91ec34b8ab1a66193f5c9e21a661ca4968e642ae6ce4d4a5ab2bbc96a6870ae8092d4d57297232aa92f11657ab3539292f27e97b0c3aecf539aa9cf70f080abd664b90112623d86970b3a99263c53e8b1864f947404aea39f84bab4a369853b0c930c347a242152661a5e1f1708515a972cd2623d5629a931d6ab4694516a5c98a3155b2d496163152524b0f405862329524aeb2cc4044acf4a3a7699c95d6ab0a392ae44a966f10d392935495668f4f89546478b145fe8a44c89cb58a9a92392ab425478956c59e93b0575591f4fd4e6ac925a13f539aa4b0f1254d556039d76333513e5596a25d8b2da9c04f6f7)
(br 102
(k 8 13 0x25caf202a30bb62892bc4ff5685f1768095a9733e2e8b1567f9e213f3d99e8b28c39d46eb648a9c961e18697116cf8b81fea7879ec24de2cf1fe7895a53bae569508f92875cac759eec9494478c955cc52a21ccf0f68f1d6ff5693345c4787b55cfe02a90af0ad8bcb68a12256c5d094785195b177892f7581166924c8730e8e2462e8f2ac5d9224ac7b4a95af19f89524ccf2a717091c067e7b0f625535498398f69555ab5eeb3)
(br 118
(k 8 11 0x2d495113255257b91f495e2ad1e2aa84bde2ad1e2959e89f2ec1ede2ad10e8992851a9caa94e24b0f439ed72a923e5d878c3e4a0b2f71e255c7c43c42bdd561ec9f4bde32556c8443d562b495788b94b430e7ef10cf33a38cf48430dd634cc378cfc5c8c378c3d4f2b1666994695869d146988724e7ef1092acc9549bdd5a08f549f478ab4b95d896c64acc961e3047ba1e8f1121a6235ee7356d14458c15d946b90a34aa5aa28b392bc53f17)
(br 98
(k 7 12 0x4d1fe25ce6ad24a3d9824cd0f3c52b2b0c9a6a7a07b3988778ab4a18c1a9c3c226649ed56f70f614ebb60b9d1628c399e2f70e74597651a241c4fa1ce8a2b5e21766756dfe9714539885559fec14fc8409378ab5124f52d0f145ab52e2049f21e9312d40aed823fcf151c5c1f4ad90851c5c3a9769a8bb40cbe5a7892915a40a5c09948cb502bb0ce3dbc67e25a812ac6489f56bc5eeb3)
(k 9 16 0x39c194875c87b789530f6f755c845c9e245ce6146f11cc8a428b92ac3dcf64bdd6f19085528c73090cccf755a166a9f15f2bd1e1cc8a1ef5d9a8752ae4213e4578acc2e4af21e75a667b95f35426ba2cc598f630a3c5791651ae6964ccf744c8707bc8556eb4290925eeb23f3319f0f126558f64fbdce64fc9f9ee7b21e97a56eb22e7bacde2950af3d899b3c8727ce62bc679d63dd66994789f15e99a1d721d659a1c27ea7979ec448554fcd375a7de2a912b4a84f8f14acac4c91740aec11ef73acbb019e86189b3acac4d87b30d2a1ed530f15227e8f59aec45d2b47851ccd4d5c843b3c95bacb30f790d35e29f3e878a7c7b87178acc264b94f88f26567350993d8f14f84cbc567211826781ce6669264f652c731eef159a54478cf3ad3e16675bc439ccd0e12c871d659bc532a95690f2ec1c4ff56856a5d7243cbb2b62e8b0999a89abac8d388ff3e897a1e8b9cc699d680bfd5a23452e56811372115b355ca7c2ece24ac9f09f2051ebb3e8991324d8089f24c691c49956acc928730b32590e7fa655a20444cd32cd328f3fe0209739cf7335caa65ab52564f895a3cff3e8999c52d808909f44093e54cb57228a9094d1464795f3d9fbac22f511573f11f8bd167af7095ae4fa153013252b9eccd2a2e42ac8f43c04968b99f8e727aa6bfe672b1722e5017bc5c39e561cec15dc851b05))))))
(br 146
(br 81
(k 9 15 0x72c2484ca4f14348690d32433af4de424eb4f8eb2322f4cd848913261a33cfd874721a5e901394949e25352386a9612a84ca484c367ec93d819b0d649cb3f61a9c5e8bd40a162f446509a4a7c24c9f5a95a4257af947890a6a9f1d6bd5c87cc4de224c66c2cad0eb4fdda4059aa918a4650b23285a15da56a7c2135f56be48ca163e612bd5587b0ad2f68ef91923d8ad7caac7c8c9af89fbac3abe68ec30ee1bd670b10109994e951de12c93d93f61cbc7c96669895609760934a95b4d224a3acc5692ac13e6129f86c9c7691942d7a2cc2cd2351e32bd4884a97aab42d5a2764fe46bd80893c6417aab93c242e6430b4f84fd0b2309faacf64fd871372bdc2169f1f2bb4056a4d49492755be55a6689192759c641f5225682ba529564c244fd565cc057a3ac4ed1260ccc9f89ba2c8c5a8fa2ad5a2527d5ec242633328eeb4289497347a5c4dca25a729662b5f34b0bd598ad7cc9c5e986334bb6484495a5e92ac9938b3326473f13b4d64e1e4539221e57a452ce8eeb86b9c579862b4e5126bb969474fdee1763053eb51f2ad1f2bd9386f0ba64b0c2cd5a76a7c729122b5827ca4c919f21ee9559af44999212aad3a857accf92e9da0eab35ea3c5a85d728857699a12ab35ea068a3945ec8c56a245d95a505ca292ed2b53ec15c857a4c5eb0c4895a17b230be54cfdcaf7948a132458c7cd2e1617af930e8f2d17617689988e71769f5984a95a9f6086330c812c293202a39bdf32786824c9f5da2419b41648bb3dd3eb309f6296a2c251e969356be5e317)
(br 71
(br 147
(k 9 14 0x3046d4faec5598c1b62e1826d4f886a7dd6731ce5590b15d8686db0c5c36abeab5dc4c13eb52d895394fe3995e27c3c62e2b61a435cb311ca1a55a5d8bb4fcfcda27c5d95f0d17657b94428e657af5122b49509f3689f7689556c5c1b4af8bb94a689564a170d6084fa02425ca434f1569cc5a88b9b55abb12a5e95aaf7ca4c16a6d1095abe4e60e57cac472aacfe0e2bd086b967e6d10d669ca45c72d3433cfd7a8917a2f60245dcaf9578f94345ab95d6c30f92f61621ae52ed0b4390d2f4e53e495c2d2613f5eabc7ca1aa161836952e51f21b5269aad4959ca9aab484a32bd217453c4509825d8769b6170d4fb4c73949a39d61f236ab4fe1f2b12a454b243e8dae505d38899268258e240a7cfab512227cda6984d3995ebd152cd2268ca2e1ec8724d5e45c7acd457be5321264653f3b0ba37a6b2f233172570b36ab6c212b5a99a1a55a5ec5c7a95a5ec2d19a29190b156c5de22a464922cd09357af4554579332d3c4aa2ec2588724c8eaf3a8a895142d47b08a4caad13b49a161ec42592c328e2c6be933fa561ab3)
(k 9 15 0x637c9ca2ed66eb1353e44b54559986e575c7c44d9e8f95e24cb35dcfc978c39f84997735a9c3c19e732324be1a858b533443932ad84acc3e50d3c4e59fc4d7616d43c65132161ccc38fcb45995a89bc47297a6085a95a9f21c39af5664d4ad678968fab513ebd7cc25a63944f9870d1a644d5626d261769317654b4d0e15c6761cfc54843a7f535e8ed54dca2ac9317639a1cc386a2410aed559262ac9386b061f472122cc284ad84b947c8a0d2dcb1f75b9c7c8b533458ab56633cb3b18931cb132cc608b1678ed59d8e5a23e2b696b33e4498932ce5624dca30cc12cec72d5781b46172a4c1b5cac328e166cf78a2c0da8706d72abd2627c259da78a1c76abd663b4648adaccf91b52676bc44386d49b9626bb9f87310e57a4c1fe7ec30bb1ccaf49986890a0abd26c187c5c959014253e167131ca0ad396971359a4c6094b514f159a123c61e9fa38ad1e266a132b6792b394a3a568facdce51cb34ae162268933ca3a7e4489f6789f1f4e53b4a597d2ef19aeab5829314b5689f2a6c22b45e9cccda289f78ace2ef7))
(br 96
(k 8 13 0x9f1ee918a39ee9f4be1232445a7c938bab44fbb47285da7d0b768539cf3311910b0573bad0f22e314e573abc4153e0faa7729dabba9a043e93643d2a43d2643d8a14e7d2c43dd0f3ea4dca7689110945ce69522e729f239a4d5b291364a88111756a54282af8b8ad73b95260815a917729b445d1622c7349ab4395173a95aed4fae40714fc85da24e42c4c215db0f7284d28609b8ca7ce5429b58a1cc575ee1b64eb3117211ee51e4e10af749e2687b9424d139f8afa464ef956aac8784faee5e09b27d772f093879d627d7677a3842cfc67a8f0f15e3244fa151619333399a627d772f5384f926bb0bb4f9ca56cb469926a8c3e2e0e64aac459a647b0c54c8ad48aac12259b15763b5a62b48514e9539a7c69848aeca651d17a190b3da4e4f0d)
(br 86
(k 9 16 0x44c4489f6791f43d17a99cc21f534499e9322e4f9d651c4fc5d9ed323e2edce4b4d31e239abe2e1dc4f9cdeeb328e1fc45cfdce48c9ad1c0da8b559273f7b83e526f143c49bdc4c9161f236c4d26bb09f9f8f15999ed38b8ab1e286a4c439ceeb126f91e24ec3f88748d1e1ab39385daac51e1e3c50d54e7e9315e24e935dbe45590eeb1530ee4393f47878939f8937b9a6cf0f18f8931e2d31e2af0fe39bde2e126629330d1518bbc64eb3b594c4f99e166bd33c9fa1e879488727d7227687a7de22264cc9ac4e7e919b490884a14a9a457a1cea9a4491a8ea9a15caeb099cd4e61d6851cd2acf1139fa4ef907f0fe39a45ee1fe4eb35599c49d0f438854f87c8f121e8b98c7354a1d762649f9e2b10789b4f98ba1c8686d5ca7d1639c5d9173f0eb42a160ee39b3d479ac3c215d65d8e7275591749c78bdc869e30f0f18bcfc54d0b45e1e7ba2449d76f90737bb3d27430bd849e22153e4cc227479fa466d09f39ea627d7227de21bce6890e644de2f9089bc50e73bad1622c22c891b61a99132488e54351275889bc5f28713243b3d7622c893ac3c51275a7c4fb3da610f0945c284c91768784ca46989921d7621d5e2ec14d0e7f93c35672f15e17278a1a91ccc78bac75c7c6790d3c65e47e473f135436669f935a986325243529649cecf0f43864a47331d71f0b9434f10c978c4d1624d5e75cfc1cd562a4734a59e44e5f0f53855ccc4fe1aaf1ca9a89f2557248e1aeb7390948c599ca548912549da4cae33ce7291237589db949da473f899334a44ae133b1ca95c8ce6ab276f17b85789f24da6758d31fc59abcca4bce70d0729a7332bd26b921a484f94365ef10ce758b348826b5f48accfe21b3523286862ace133b39aae4e7b)
(k 9 13 0x7cc247c83e576c52d69a6687bacddb0b18a5aa5a668932ec5dacddb1703d9cf05153019992f4fd0b39d175783e50e40505738873e4ed8bcb4539ce44c872be2f215d8e728f137584859e3dbd4cd0a7908cf3ac7ba8bb61f53152429273dcda7a88b49c851f2bb628eb42d131d70f09f7ba6c7ba4e1535387a55da2a43ad9212133d4e1e9566aac768ed54a427c890ad44c66aa0b34958939a94d90bb61e186458a1224cf5db342ec5dd84da34d1234d9e2bcbb59bb62ef113e22c598f6af6488b1ec559263dcfc45b3ceb8788511645d666524e8b831a7e8610e6d33cb3979f57630c9f2a44f861a9d52eb07b24cc3879fc45e1e21d1739d928b20230e1eaf4a82cd22eb21e5587b539fca584067e75a1ea142a2c7391239dd649df214c73a4e43cbd66bb6280f73f4592357b24498f64fd861fd9e16caf97a2f0f22e8589348c17d2643d0dce2bc8933c8b15e6d97aed9b0d)))))
(br 151
(br 86
(k 9 15 0x3b493bd49a9ca8bc049092372c243961215f3510ee58c91743cf942487c652a3d51943d2d0f9465ca3e64e396124d434deae596d862651444d525e9f32d0eb22727b0889bad0fa9cd421e2621ea6127399768759b96028f0f9938c51665e9f27144e5a17623546116b159b9c8ba32899bc9ea1e8ca267b23287a668991359a1dca42d1324f177a843b9421dca93c5c93c4c728cfaac3ddb291091a70f4f90f95893a5b1913596c040c6d328c8b9ac257a13187bd475a2617a4f90e8b1ee1f01123a28adc066a9e901a6c25ca0a7459294c4e67a853a2cbb9ac3c9ea6b27146b4a032d7c845a1c27ce625d7621c31a5d161ea72a5da64c54f55546711333993345831a5da615d469526622c4591a4c98d7651a9e42ff24e8784292f331a70f8c8a920290a7c1173580af65a45cbd099cd51628c99a2d2a2668b2bd7b197685b62f2117a18c8b43c041ed164b899a2ca34f9330c6bb43c65ca4a53521ee521f1712e60a472124ea334deab91139e87b13e4a93f25d7b1929a22cd398c85da45c34dff217a91722e7c97a710da5557ab917b1396bc442d1615caf51a1e28e66698a3a6687a2cd322e4fd0ebb89854d16518875dcfc3b90f332b2a6c3e0243c43aecd35c95307b89bc421c7ba9c3c449824d4ff0e6c93dccc7c9123e51a4caec3c52a428896486f1ed1aa313ed353897080d2d3f439fc438975c89953966bb1012e4a7a58f942462b064e1fca712a5c94e29d8b279fa8c4f89f8b885a5431ae52e27d4ed3b584c90e5c84b8ee4399626bb13e2552e2147353b4d9f0d)
(br 96
(k 8 15 0x43c7fa7cb9232849172cc408bb7fa7e5ac513e4ac9f1217fa36324cd213fc99839cacc9a2cf52a4b45dc8427cbb90bfd8a090aed168d256950bb46a7d73051f24f92712734e5af9a39920f97f98cd387bd41eb2d598a2ae5053d62e1a6f590bb41cd3e4648ca26eb09f29e33330f629cc70f458a720a2e6329f5d893a544aac48ca7d6625b1313e46c645d92da5c5d46e51462ecb328e8e18c9f4b81deaa650bb34d3e850a32ce4e8799242bd4166995d8488737faed3ec511a5888d176852253ee5a48bb3947a98a72acc629caa38988d3941cd1a9f5c8a3039ccd4b51a1f4721f171474f9ca18e1e9709f3256627c5549a3fb2547274a887992f5116e509f5d91649cbb399a6850635d8429cd3ec51221166334e1e7284092739b4d3e06f93a8c99a4e7364a554f0d)
(br 76
(k 9 13 0x10f4050518a7ac842ee0a226bb62889aa5ea43cc580cb4a49f2908f53b62e1da66a84951f290bd60a84847e5ab50b396b160345089aa4f92ce0243d134259a768d31768bcfceb0f99e8b380c9e0a0a4c2da7271f30f7aa3c82a02316121ead31ea638790542476c3e561d7054c47597651b14f5908919470110951b141166324e54b4e1ef5031b15762ed46cd7cbfc76921262f90a398a559a485eaf11091e54e19e8712a42a9d8602567ea929e1ec33f90f0a187a032d4244f8c548a02b34b83b8a7669014ab0c4aacd5e13e8098c6490980c8c5492eb312280993131013190b59d2c51d22648a980862a444aa26c94050e4052f3319e9988725cc621e270f458ff03367f553e98a9110993a7c99890d2ca90a73db367e166af14e124cd14e553dcfc6292b0993b240f257a13274a88552c9727e7c9672762c054649c48cf94392eb0cb453c841d47d16665a488b8989753bb428c6d18c8ba489745c6d22e2653b343fd134492d22c9f4b94949c43c25f21163cc85090973a91312e45d24cb2d59b15770d)
(k 9 14 0x10d105315f23fc9186d1c2d4cd4347fb15f24150d54aec7f8cd315057ca2e5349fa5aa929ac586c042132929a214a99f92f0d3d890a9c62a5dfe435210ffb69c5ce1f34b0ae37cfe2ee501de7e3ac368e45c3164f0d808972324fe1ac5029deb3f86aa41124bcb44bc84c68b89720aa689739d4729e1a859fae5cac3226267354fe3225a9fa669739c42895a6c9e1a31462c646193f37889cfcaf0d13f4d52d8c92d4cd270ee739132bcfe1a75a393526ab33e45854d2166ab9091ccd273ae6aff27e29b2399846abc46c264e216599d4c596c360248445e527fb150113f2ce531908525e328bae5cabd21a3fc42c345a905394fa4d57ab94b93f3acf13fc4d4e5315125985f9fd1c2f5e216b2d485fe12a5ecd572978c8ff2e482931769013e54996c2c7692d3fc42bb57b1907caf47cb15ff0918a314b9a68d3424952130142c364e43425cf94369615e7ee516a7298a2e5dabb8ba7c2f566759054252126317a288ca2e45d2aed1668bbd4465133d913465d6e5948eb0ed4152a62c8484a42e57f92145de20bb2729693cc41dc539ee6617a774264f2311a394ea668bd0308aa394bea73da349212a72b9c2054ec31bc152e54254e73989939ecbb3f1330be61cfe8e30c45a9611a619f9ed4e1664fb1453af41ec6f538fe4ecf22ce129593d361ac9))))
(br 96
(k 9 16 0x3fc95314ed17249d8a8c851632f71ff274ac1408fa4cb5ea24ec524ef58ca123144ad237ba4e9582acc3fd2e629da0e28d2543dd272ed5627cbb7fb142669f2ed1ab982c8424f0543d8a2543fe1f2d7abe448cff4a9215c893aac54d567f98c3fcb99685cd4cff908c52e6529387b94254ad4b94e4ce8e2433b48c75cac1cc8b2bcb2a8d4e2ecad18a9f4bccdfe4a45d90a770c61cab949a5c2152699a9e1e0932ac6f489624f89f42bd42cd222ec7328d3ec50b127d2227d0a1351ae51760f69372882a353eb9039a4d233d8ad31456be546a707fa7da613f0b598c90ee3993b3fe661be169f5182c9cc61296398ad6993b3e440a7c132559db25464f1467299228cb30549a564f0d1278c87f92b09629da464514b9266ffae87fa4e4e958290f39c49d0b4f9cec524e87a46f521eed0f53150218ae749d561768d5cc164220414f4590bb41624fd764e0ff7695a9f1fe95989452e642f50b92ee4211a4fa8c5caee4f058b8242bb8b9210bb46c9e0ac50da0977fc3e5a49d1743e42f57c8a99f32915628dcf2125a48496a7d7224f215584ba4f2d7fc3c4f96212658cf6522b4ed12640cf6431712349d2a4857305039902f73d8b949c93d1cae93d574ae5155d46c5d2624f3b2ba9ec5d3e042ced3f275581cc4a8e32757a4c39aac46aec2bcad498ad559642e4abaea15cf19728a708553a2cbb17656a5c5d89799d1c759333b895bac94ccd4e52d334bbfc1268525e7614d98a9dfe4c45dcb68f0f1764985dcc61f17095a4e8e14eab2563b9ea9314e5198dfe0a75d98c7c96264a4e2e2341cc9a8507b1dd4639976c5084d1d462047349a541e4734a8dab9095214e6a74fc9e1b43)
(br 137
(k 7 11 0x5ccd52339c26a4261a485ca8575aac3d45e86d7296dee212f91099a8ff96af449cf7434b92db952e930299dd9e10a7c9ca775591743890a6a3bbe449cf94862ee549aec738e73fcee48e7e1ee5718c7b92172921395f2938ba8c9da8e4b5332630f7f8f123c78a4dee1f3214fc78bde2e8b)
(k 9 15 0x129484a2a527fc2496c3c1ee7b33dea4d53e4d57a24eab1124291ee772c644793539878c85294588951c5c3e65a3e6529087fcb4395fe78cc43b53555c861e4a4ab1564d5fe9f18af90e7949277fb96122ac9a935559fe9f10a43cf79aaf424c9f39b96321124b99f213fc484bda2bc428c7ca4dca0f578cfd4b45ca62e7107ac3c7f8e57c9e317988f71ca768f72bca31ee8b7ac5e520cf3e6523d5e317908949277fb944a4ff93cf6120eb2bbfc3fcf651876a247b49bc44594615e6d33d268f1fe1ec3fe1e93a252645c94c8dee3dcff7599e7327e3fce7759412574d4d472d1e1e4fc39b964eab8c8eb1d627f175195c25ceba3875d55314a5ff331334fd162bd3f51c2c45a7e49cf628e8bc3d274fd1228c87a2df29312e1ec7375b3e1a952622ae420ed78c849a9da3e5cb298b893aac39dca7cca49a92772bfe1245c4d4e69f1fe788cf3ad563fc87a4e9faac758f6f176a547683d9127325c399fe859aaf427ce63ad56e58c88b02aa34875d8ff4598c424e54b91617a459ed5e9312755842a7dd64cd0f13f273d9cc4cc84c9dfe3adcea386a9c33dda43c22dee72c5dea4d50b0cf7ac5e424d49ac5c16b5d769217a89f9d68b28c879cd4b25e6a9f22e4ce6a45c87cd5da951da4cc3992f0f9aaf473899a4eed4d53e2249aa46855584fd0f9aa24739ed26e58c83da546d121215d639976246e745d275195439d464bcb42155625d2639c7fa5cf6e510e2252624c8d3dabc21e8e43c7a90f2d7f93f8ba2e1ab9))))))))))
(br 117
(br 131
(br 114
(br 127
(k 8 15 0x14d34ca6ccc5aa7a10f3da0c6c09a9ea845c9f6830510a56831ab69a15e34cf34b0b127ca14695a7313e97a29674ae7a2573d8dc241073b848aaa7e664cc42c265621c9f073a993ea70c1a887b27e92ed93c344045a55b0d9992f20253c9c86cce8a24ea709fa59cf3398c444049525ea1848c5434554c528603539984becf099e846d4c28e9f22ee226d3da9ccc5c94254ce254c8f1426342bb6620c6c50da21c9f3e8b12ecf44682694e8d5086d5c8a9a358b4d0478c76150972eda0c542147d5c8aa9f55a1624ad5a8315ad3063a3a8e1258ca311a2c4c52aaa0ab4e75353841abc1cea6a715e11a73608bd42a6c828a4a7a95738bd2b6aa8b08573a7e6721)
(br 115
(k 8 15 0x90cdc504eb254545cc145aa12456764660a5162245511bea3446e128c8598e651d2e4a0fb7d8a965978495426d0b94f8455b9927da0860c645bce654c6ca0a67158288b28c588a364a0a9522aa92ecf447d1b848b78c859ade4a88ab446d4584a42136489474b0a3a0a164a5049ea062abd062a168284a4a117131cca4a6292a8e362d4c5146494e6a12a68b1d121418e61214c50b5328ef210a5895b3b84851622ad0b38ea864b0d)
(br 91
(k 9 14 0x1731508f50873569731916626c85a9c9445899c34b91425ccc62a26caaa828b21a39a164b471195a92776854c0449d1b9e83a90b3776a848d9f4214fab9a083ea1a8b0e6809722a48586d1e67050ada28a1a56a7495338693125698ad4938399e47198bb486ccc7697a54499a4f614c4fa2448556c96a7111662cc29d227322c9634d4321aa73d93f10d21a734890d4592c62a4a10a9b25ca19ba1a63a383184d1c4e622c7353d0cd307f9b839a84a992aced626e7d0739b89727aa4a627338ad42a4fa3887150bb43c86b4089134cca434609f440a842bb14e6a708124696292a8a864e2444354862d04652850b25a9c7427d6a5495a508a10e6911093190959a5e6e4047d31428e4aa14088b12e630e20d63fc94eda99cc475424255ad32deb34788f1f48ca2a90a2c45ccc50c94399464651545bb5732f09721aa9458a125c869195ca2cc625c5a8911c6129f145568e25ca2c28a374590d4fa9c7b8fa56d6a0e25ca5ca176850a164a20415cfa1da441ba154f5313e20aaaaa5164352333398b51f41f5528b1195a8a1848868fb4b92a049ba3629e1a9110d9f9372e50d8aa121f525143098da15460fb091528b0733fa45673b)
(k 8 12 0xa92d4a1125649137686491558bb6a68f1093b68669884ab4a92841167176ac4e6202a140d1425d7a283154151976ae44951559818e674524a5ad4ce62a49e9daa1409131cc49552d3212769458facd1e870738d93324aed5c860a6c609434298c999cc60acc92a8e1a1666d234599f48abb4408e745143768ed4cce61213ed052522aed51ae65e304a31424a91a569cc2d44ac268650d461ac489cd671b06d2b47d3991f419194552551ae418361419331824295aa7399461832559c367651c3250a5c9f44c622b5115398939ceb618cb3282879ce8f251723184149a81324868fb1139ccc51c86a3a810fa56c44e6a70f622c7b5c91549c9392a92c348aa32b93188acbd255182e4a18acbc214718accca4a4a4a9723894f273992559bb6a69f))))
(br 134
(br 97
(k 8 13 0x5352521449c6f116b748d54768cd47862a456e424b73b50b2b256a9c3c54e4a21ea7236919b90f14e9f938548d342a9e562449f09f76d4e6705092cfd22117434fd334f82430554a34bd3349387b5499a9529a69a7e8595c444c845ccd372528caab3f48820d0b3350c5193242cfd3f0b09284342a84495373a90aa976888aa49728c1bd22855e822cca1752544aa42ea4a42a845b94e50a649ba459a1bcb71375095e2bd4e8162c742e516514916698a2248d12a9f24a910ba0a66f929d5462a4c510e4b9063c516cd4c81e29f21c8651cfc51c6c3089fb49464686f1cd430910f4fee673a2d0b47)
(br 118
(k 8 14 0xea28e7e26ca35e89593b878ada6d4c2b54e5cd0d334585091d549d49b88f1cc7f22e4aad59adc2a4c639945428a34acea4ed3149c6322c54cad0649d2b21245c655aff1165994610e7912a495274547b5487928d7b55418554f6a92ce3a2a260a0ca313f8ca2c52d3f43acd5b0b0a7a1a664944a92b49d0aa708524a5ca2c495e23ca0a7b1ac862b4c139ccea64ad2720aaaccc2ab338fa561e64f4d7f88acc4304b8afeaa9e5073310651c9c51cfe160798acc478aab3318245516264c1296a2aae853ca7f2b0609cca33ca1e20c7922ca318273aa842ccd3f828732e68b28cb378c968e9f)
(k 9 14 0x4a9ec8b24227e3a2563e63091628ad27d2ab323a1ff474de420974fd444fb064e830f619b1d45873d4c28f3149d0a242c14aa7ce615a4c52742a7d066988a93f3b15aff16e6298211660adc9f4289f56d4c1e63a54dfe4edcea334ef2a708b095554f62651145a445555226516831064655545ab6161cc555328b04cd55168304cd55169109b3c95545982106634c95515f053dcac39a56458a2cdcc60c61cd2a45c86aaad7f839a9c6690a9b22c4585ca2e8e750e63d8a745a443d916ad5b89516e4c90a44485086994a9e43fc9539b0422c794188385a22f110235906858cd2b6231914741837a0e161547922c2349539b05ff55222668915b8ff4444594521b34954c87322c889fe43428554e695073aaa1583054fccc4288531462ca56e29cad314428831827328c8cacd2a9f9d894c5428b3b2774741a148f85d21652950858eab5ce22cbd13d0e641cee3e22e529123e4ce42ad23e9d921456669f0c6399454a50b2b7fc2428c8eacc1bd673714737c1422d9b55057a550622cb348a1c8ea8e1eca3aaaf44c8b34389916687aaab6162b45690631478ab56651a64a996651c37d5546bd738a909b20aaaa2e665187d59a4424478a2ea65183ca64a3a4566c514e4d94655522bd11639848942b5c75a61cc8b2a6889099d9fd66ad5b9110e7052aa549a4859558e86982a2439966a110a22eaa514b92dc1f4c641a14a33caf45b9550e642a8af1888459461a4c1418c139d54f1a3ab48883cc4536079306229b318859e485a0ac141891216a3a22aaa0ac159815a60c46675329a59cec569554158347398a5884ceeaa1e5e282d1d0b51a553f25)))
(br 94
(k 9 13 0x11112a8094b13ef18893f4ac56c8464a563fd5b0962cf49589f92f4ae7af10f1a2ae622192878714ac4cd273dd4eaa9594bb40c34254653a158a0a742b143150a25d5b37328712b42d4c398a1428d0ac58d84296b010a621586c540c74326666194e193334a91329c53a244cd3e539c446c794f9929598857ccc4ab0c87a9d8a08b27a216aa6b99bfc4ce9a2d67a818084ce7a1e6629f43c98c05723fc950a9ccdff3110230e1e4cd92c528e27e7ab99089531457d6e619cf1b1525392a39e0230d8a811333b52a29cc362bc41e5da14e8561ae6571503e98b2b0673e98b534d88510ac55188aacc73ac6648a2d4eaaa34a88510a9b23eaa966950b745aa44a93334c5bacd534dcdcca2dcc342c488b74d8c51f54628cb34fd050f13661946e78d92b15e3cd4ca98fa6289b28d67370c55b8a761c3c4a864d4d36475015391d3249fc0546e7408e727d0143c4f9e44d9524289b27e2a22a9f3e89b8fd057325)
(br 144
(k 8 12 0x85a4a4a5c839c6cff13eb9a69f44f83e8b230e1e4fdb5728d10929d1b4f8539cc51516655b822de2399668742c88a364457227f1178a7c34c7354835bc51659ade4aad01e27d4fc953205b9873746e0b255485393f33232c31ce859863c53e166a364c952a3c422d6e22dfea74cc27e9f7888b1cca32ce5e85c955acd1fe6195e3254612ac30e28d11aa728c3a8f15194e4cadc3c56ead4593d3351d186952b4568818ea6566c5)
(br 149
(k 9 15 0x39c050aa12e4a68f14467a2e53128e88cf54d8a8810b73e8da415033d0f136d364a20461c6c51ce7538ead4a2a36514e61e26320c8896e649ce4aad22a147569cc81a2881142568a1929cea616a42c25fe22aa12b45095a2864a8515ab578888c143e9432506323d164c4f3155cbb4415154482a6858ed2439a9d4216b1d56945106b54cc534c947b0e0228f1b2a2509daf1105142ed3251e143058d8ed0e6c978d2439cc350a064acd08ea65862020e6711f64a814f84956e9b10299628938e71d1e222c735b8f14fc955a1f4ad11eb507322d2256adc4892544942c3668ad284c30b5479022d5e29f76acc509414f54d5c93d5154d80894ae488cf54d1722e69a0fab74467b05088d353e2647b175864f446d3e50d356f25202a3a2223c8b059459373991f010f639a856f1d5a81cd6eb50b529d6f45078c443e90ac94f911222855bc955a1ccff0569cd3e3fcf6116735bad48a90182ccc40992888892028b5b932c31920e681444c94f8a59cc47916b35b84361c959a13e8f11f55414a9b2454d3e61bc4828b70f145a7ec392a24556528e87b2362a2a69f2dc42b0e4aa128a3c622515371534fbc64aad13e3fc9f3d88b5b87b61ae5daa90ff30e121e31166899a129f2223351199b9c0c9a69eca6a165233622c38a8888c33fe674d0ff18288b9e663251161cf60a0c6419554bd3b11e50d4ce654d55414a3bc5669f0e215a6320d32598cd64b9ca3a224a58a2233329e0a4a51166b0e4a47c8a9115c8b31eea89cea625ea3c94389671178a7c4f612ff24e5348b8a915495116682a4539e65355414f642527222cd38887ca53742b0dda95)
(k 9 13 0x1d5010a3a6a7c788a098ca33c65e29ab71e2872a651a7e22ad08b29d0a29e8a1a6b79283dc4c22e1623c2ca2d6ed314223c813ea8c22d42c35ac749e880ad5458882b546b530e3a142aad4c2456e4f88164a8c1ec898eb0e4acd037c04b946a2229b1b4467a27aa4a84479325388f5ac063a28461a548d95347b364b0515525e4fcf62210a8f8e89ea84b9948b727c325e2aa8a1a9a267b1425693e64a8caaa3e3c4b950b0e4aed0a93c64a4048088f3c4814fc946193e49d0254c756a23d272a44bd0e3c53e23cf1296a95bc955a08192a3b4b10e5b892a3a9161c9c4952256bc58a3245bab44652540d2c8ea524a64aa912a4955a47d3ef1768206029f1525092a4453eed040a446496148aa56e23c88a544aa053f250a9929112228f4ab0d9a265090655bd14a2a3627c9dadde32508151ca3bc53e5688f27c1bd1e991ce174996193e818ead48d8f1929251031d5ac142053e414236789147899522b7095309123c505408a3c146148a7e4a41438c748c93f82c9586cd2323264aa99194766e16a30d2b3f9484ac652916e6193f25789250c3ab89932c7492a3aada2bb692b3))))))
(br 134
(br 146
(br 115
(k 8 14 0x48c0ea539191f4744396f2384a842ad0a27caf479053c50b518e50e51ccc39ba168f12380a644890b809caa350a5420ec251d13a48bb1764fa8e7d4c93f13f1b5089f2ec28d3e7d14727c8bb08a3a4a449da3a28e8ea10a39a92b88a55e2cd061abc61a84508f242927809caab47853a4430ce59ba856e091d84f2bb25651d2b459222cd77052a6618795992d91c0532c509f156915b89120d2d4755526e93a170151af49b848ace3e20c2ad22b328e4e28422ebab0cb6464b51352cbb2365665b277c95951d1b135a3c4c5e96e4c8bb43c8e122a31d226b70ee4588b5b88322c3bacd3228cb34fd1c518fe8f92d89c45e2ad)
(br 147
(k 9 16 0x2ccde146f118242c1459c768e20a20abb395023045dd466a76ddc3f8ef470f19a8c12160a7ca1ea6ab1554b6229a8539eca32229510aad146ed78842c453526695043a89466998242bb60a0c621479419669912d4196621ca739ab482b042eee6a3a388f2ccd328c41a3e5d8dc305062b5a6a79da7c6093f11ed35483d946a9669ca2a4ac95996be55a15a7328c0e68f548ab20d0a3c546692aa4ade24052b829ec56946609a6f94a83a8faa919a76a3c992b4c119a5692aa30a13060a34de2854fb3c4a92212a875491b428ab2e42160a8e9daa14788daa448b149a8912a49f82b353251ca151b0c2ca691ec96a7e765563a151549d49f334c50fe4893b3d844d463a1d46d2153ead788c529651de296ab5f22b2a89d49f1124f9321946f5649dd8522cd1325656148b160ab70cf2aa9998687b38a319e8f0ad899a687a9834d5250a1469a3c5088355a64aaa5a69ab4a33b847aac48a362558246d3231448ab51e87101549466083cb15326f5988f28c79122518a33cd55051325e95b2d17a7695ad312a56b053f0b)
(br 155
(k 8 13 0x28c3b8f951a6420d3260884957319cd5a8728614e53a9a363e63e57484d548ad4c84c745195d56be646ab0a10d3809caa947848cab4aaa4cd4c8953958223b235193548c8dc748ec24f956b3c55942122ab2bc3ba851e20a9a82ad56468daa441a1442b14cd4c8545299f87539484a44ef2351b0c0f2b34c95a3b51d1a7014786997b0151856d4c808914c98256acd0e24457952669229928c12269d663ead1a68da14ef0b1f25963a042a6cc6474e75334c54b0e1e1e4853344490abd17a752aaaeaa2aca442147384ab4618a184b9646b7)
(k 9 15 0x334872dcf1088a6a872deaa21e0b1310a2ad325690e404ad53821542e52b56f23042932415525685d9dc8b50c74c39182b5f3550955193f429830589d1c6084aaad5a30cab0952b6aa2b65a78acd3225a2cde3574f85563a9accd0b48c23c99548e64d51142a5a4d5e21ecab10a54a664757182569325085593ead13f2bd5266a66aa9689f78d1cee55511394a18854d67e1f2a926a851ceae9693578b3c4b6870b077aa87720272cfc72d9cf60ad7298c3d9dc1dd5af9abc8c4f9426094b1434a99b554b4f14c94b121a1d54669772d1f2f156d1d0e28e9f30c608872ac9f568cf1574183ca0e869f30d32152cf30cf7551675e63a264ad7c85da1c77a18569773f15242976773dc8c13e859aa3a106992b68ef153c7c2b4af214a94c89aa7f7754d564f92b50c5593e608ed568a1aac8b20d33576780851ed5256cd67e4d686cf13f2b343829512e7013c66b532861dce554cf6406ae15134d5c525519f9eeef234394327c1eea6c31139fa5641686cf0cf21cc32989515c1dece873dc8d4e50c1dd5713085255564f844d434ad4ca1a7c67b0d0e18a4a94ca993f435384fa0c4a90a41a2633485a1aacee990a7679564fb046788ec7c78c4d43558b9a0c318e7434fab68e136699873f15322c9f3989f61d1c5967e0c67f1dc9b1e28ba3c4c94a972b23a0e74748e123349b2b28582d0d6f0f))))
(br 136
(k 9 16 0x9f2a4ad264950954055256a1c76adc89a9c99986264c39191d89d1c2473f8594789890c4d4e4b53f46c2b65b1348caecad3228f1b61b9c34ce53d8cf21d5a5b8e5558852b4c120a729f53e41456c4c20cb350d3378a540f75d46d514a9451943b9672d56c05320f651a544ad553f1e44fb4c56b942ac809ed2a2ac87468429527b7285150a95ccd434fc145e95a4292a678912b56e0a8b34f33310ad34fbc54e2f472aa427e912a59a5e9caa71ca95a54215064fae4729514a97a2559b01618b92f44491aad17a569945493e5c8d344cb9aa9d41d4d3448a891e832c97260c1427d4e3c889ab5a629c9f60a141fca39f94d545552a8ad27c7942a5453552e576c9ca296b11aad246999ed4e26aa2ab5323943d91e953358628a852b48992a9909fb9c69a7d0a1a69f56873ab439d5a4fa54f6a77883ad54554f64794e11aad0f6755cd14a39274feaa95395db1f276a1a5615b0119a22d5a83127a1880aab2751a55324ac5564ea3105304e593d0d4e2b4828bd2e4ad96a7ce51454f89f72c7c20b273d9055bcae66ff)
(br 141
(k 8 13 0x10b9b8c52563eb326aa3c4c215e24396e2144abc68e8f89b216870de3baac1f5364cade6f3312b21c774c90a4ad6e12a5cd0c5b95329b5f47cae4e028e6a42a55228e9cb4310a4ccadce095ac895a54e518a91a6a3c728eea31ca1431d0a1a68a1aca44e53ba5685122478fe15e429952b14942a44ee999bb0c9199e11342c3e8e3942774942c3d6e34cb330c5b946608872dd5a73132a6c54254e5588519cab71de3a16e509dd86859b889a144fa5421542e513542ab5cf09)
(br 96
(k 9 14 0x13e5942bb49b94e234aa47c53c8ced11a235164f88b27d4eff42ab45c842ae4999da53ab5fee52663fc41a6f054c84cc1414c7340839a44eeff53b1442e6e247098f891c261e26448cf651a9e4e0e68f08b56873539eca3a6e2664ea37fa547f8ee5ba965d82dd663bb1428dfe9593893c1493bfd4e51c82882a9e4685cdc2160a53c9c91a56314e59684aa7ca793bfeba13e5bc9c2de56458aaa0b274fbfe6610f5590f4fd1c3ba6e4394f23043a2c1cd0a9f53bfc29d0e28f0f55877122a77f8892148ea456ec50a3c3d3e1f287a1e460f9439624fd54588a34fc644fa35fe9584827d5a4dd1a5511a28a8d5699490c14568b73e815c777fcdd1ae50995b887568e51dc318ee45c4c3ba0d5617c93a0d3e39487a2c87a46770f29f1130553a15db431135d84c93f330e61cd2aa73b64e4cc4f84acf64fa554f278c84a98b2712762d7417699628a2c9d2aa77c81dd5a628874acdc91c4c10a7725646254c57cc7c20c9e234da2b44fa54c53089bc752919f3542c3e1250d3309f428488db351944cc76855685da658a24eed4cdcb4905691a9f99898a52e576ae427d3248d2947e1299a544d9334887321c999dd5a4cc99a6ca372cddff57)
(k 9 15 0x14721e96bfc4852da38c591862cb5fe1699ac3c9fc7d2d49c8590e73bc420e5a45bfed6991164d5239f8e77888b394e724f6b7fa9c8595549d2d4c5ff33276073aa89aa0c7387a7c2ee1eaba396f2a2a747c3b88b53aac42976254c6458ee87918bb215130af28e6e43c8dce1627312ea383bc669a25d0e9b89aa15ce8311f4aeaa4691f8ca541f27711a8b27eaa73a9dff0913743e8e43e7615c4192a9b9dc458f6a710a45a1e4613f42aade24fc852bd3785887a2c8cabc9393798b944388d4652a1de6e1cd4f097fbb447626395fe29e1e24e9f14f2b1fee5b0822ceaa910f8aaf422c5463b05548a748b3422d1250b144dd525cb94ba22c8793e4167e458ff72a9c2e5cac321e4f9625e90f4590f9f8b1149878639ba85caed1626290f8984cd2b475caa110f3bb1443ed2bd53c250a27c519167520a13ea322d12cd2564dd278e8631dc8b87b15321671322d330e5428e5398ff45a9c2a9ca42916ed22622c732154f0956884a849fab44c8c539666618e5828ad0b15095ae584cdc0ee59a458a0c348b146189f2b5da859f8c53b4f210aad6988572c9c4cc3caaabd4f8629e48b9588524695a66c580899a148b12349d3342b4d5a0ed508a75ca14c51274ad22424ed4cd0aad72bfc395da252e5539a661842b4cc321261c8ee61e47d1dc429ca2658a4d1da61ae44887b1dd0a3c87710942a7ce645a9e861864c9fc4c87330d8aa795c3e9ab7)))))
(br 128
(br 141
(k 9 15 0x3fd2716a92acc506b692b14a0c4c474a949d6a186732828ec9d8a15a9f09147b0c2251e2256e56d059a0912158b1d4b57b4924a09f2de4aad11d4f93d43ad64e4650513eb513e5596f416685a90a2158b1d0cd2168291c957a2d44de6628e834515a428214b2b72cd375ac745b8b744d3327ab5508ab21cb759c1498a3e19aab2dd672554cfc3fd3e22c6796e7b8985a9525ebfc51dfe4cd2511eb5a9a7c8e83591eb56695a334b55497ab73985689f5ab3c2d5525eadda608f2056b5319aa9add6626466adc5ba4e628b7669e44de2a166b52564e28493a7d9a8f61cac8291d628ad2f48ab142a4915b94656b368208b2663ac52f44dd4647c4acdd1ecd618678734fd6e4ae8e7ba4e9bc74568b347d3226ca32b59b2d08d0f21651b41b094511f3151b414cc556a24e8ead44de2a93b144a8912a56ebd14648d52ad0a126f1d5a8b76289badd7a51d3747d5a7392be42cd1e122bd5b82f66ea30cf30e6e8f1375a97ab73989f2cc8b28d474dc2458a5eade2a4945593ec312d5084b63ed323ec30eab34fad64e08f2ecf45ba3ebd28a28c8fa6a355228226f312dd726289f5081ae664d04d99a12a13151b4d24a4fe82bd428912a4489cc8d1334954154a4e4324a27c39a1c8d5ac7ca08a0c8e4a8511a11a4fd1c23d22b739847e834d42c255ae5)
(br 136
(k 8 12 0x64c945688f8ead4a691e11e875351b0523e4cd255591347b34157255684ac959a27c8711d8fa056ab31339e847a1c810e747c7435a3e3fd2d47a7c584954085d1351eb35a8b511ec90ff3595b34d1e4ccd38fa7c27ce747956b356cd434cb35a8a5ad44ab35862cc43d1625aad4c98649d0f13ebb5aa3ea65348f254ad0ad4f89f30d1eb55c933266cd25ab57fcac14e59b38b5598b32630f155539872714e61a7f1f5589521410b55928d68b1353283da16aa46a9c95a3e93a5e51b0d7208b98a67154b496cac5a8a34fa5f357faf44a9860b5cc4a2cccf647a1c8fa5699d351a2968f2044792a514ff25a9fa8a8f38a356a59c87842a9cc393aac54ca311b555396a4c51f99bfd7a167270f64fc7c4b48d30966ab0a70e2b525642cce62515338fbfca99161848d5aa3d5ae5)
(br 146
(k 9 13 0xa98ead42a4e5678e51ad06ad15a549ca5eadc2dd8a47dca142b79589790991a1c678e561884c8d7aa30a9284c52b5ca4750f4257ab79b9cc59c7ca847cc7c54d378ea5ab35a8f923a96acd8a3349f95324685d9dcebd24e85acc669f272a85462ce9fad4cd08526ea6bd1f24cdcaa119ab317a4c9422f4e50e62f61f534db156e810a366893ab4b7598c523e49d66ad9a836b144fd2d8fab5f213f42c7cc524eb308562966b708598864a5493a7e8562a8d7a15b271ee09551b14a19bc8c5bc3dcaab0b77286b02d66a834fc7d5a2dc85a142de1e85cc493a5e859ad1f5eae45190f2dda60b78ec9d1f59887a3eb524ec50b327e4e54e1e1ceb38fab66a2164dc85d4e5a49e3ab51ee369278eb1449e164b63ead7c9414d50f2821cead9ac7c628a32a4ba17257b0cb33688fa1f350b34397459add5b2f7284f96ed31ceb30b75a8b334d322de1f5305d1b45ac764e66b0e568f)
(k 8 14 0x42a332b0aa98a4faf6668cbfc2f4c596856b944ca1461b16570f035a571523ac55e93310b4115b0930dcb231493e59a08b62be4e5468b95e87b1ca2865a3e59a810b366a3a9f096cddf244dca8d1027faf56a2d4c523a8aaf4e56182e91ae526a1acc57faf61223aa90ba2063af90b57cb14628549767a2844f92eb596b94205660c540ad5f21541962a8b16b3f54b342157204f9ac9ba9c5513998815a8e531462bfe12bd5b88f1fe47a34455f214691be47ca6a40ace5a0d659d4ca9a3c59cde3ab501e63a96a05662349b927b5c75f2c54c90f44c25ab38ea645e8b91ce6a47dcb331139e859a57454de3a5247fa6ef99691f2dc8fa267b2268fa1c96a35ca23c3996654a1c87a66519669f10f44d1e7fa666ab52565e859cdc5ebfe6a26b375148fa46ff72c255b2f))))
(br 137
(br 124
(k 8 12 0x2d48a9ca8e98a8d1e2bd0a18298a4d5156689b9e2b53163a9913166827e69cde3aa15a91509b22e2b0f13f22d2f4cc758ab720a72a3a43d1d396622aca323ab7135669358ea658b1b0e59e91d27a951468d0bb5763a9908b46aad8ac1045d0d2f25f0962897d752109bcbe7b097284598ab71e22ad8b5d07b235ce46d9e5bad63a4bc24e994242a50e1ed32b597a3c4fd4e45a12ab282848cf1ec875ac6e6aad0bb1067d1431d5a88d90278d1c5bcac36aeca5c758a0a173a3c5555228c955a88ea3d42cf0e7304daab7289546c4892aab0aaaad22b75e88742c2a7273de96cf060a1c9993b9cb71cf1b1239f91f4fc3fbde964fd765064eab087a387b2cc97a8e8b5bbc55b25)
(k 9 14 0x9b9119facc8892556af449d57212364864a15a495daa915abd978ed15a27e45c95daa915a62af56e2429fc7423e975ecb45ecbc8e82f6ab3f76c4616f10ab2d63a46455c75ca1cee5216679295bbb6861ca3366b190a0b157a728b366872a845aa6aad54c763616b1d0ab59bb5210b59eaf4738b3334bd55cd42a68d464ad738ad6793155b962215b21055d05da33cab8ea4285aa431454b34ad5b82658b1d232a5ab556b31668d8ad5c8c52cd56bd0284f7231431d55823e6a949ec548ab50c759e2b4a12f488a8e49d4752e6aab73b964af715a46d8a156c545488a5eed4a860932859565bb1496855a8f0b4be4a2ace79aab44de165b8bb3244d66ead97bb56625e1cec95196f3d156192ab428b31f56e325472508d956c9518ab5bb142dce78d8c518a59c9459cd556ad5e8929462355b471562ae4a88c8c8d8ad88b3c28451af64a237355689aab622e712e23d424a48ac6c8a90b375193d4dc5890e46a3d5b2f72c2446cc123d9e46c9eb05ce2829e8f1a49732f11da492b3267b1b11b4fe7b1103ea2cd3878a9a3cd39392743e360874497343087789727d0bb4389564a3c5b8ed43847b354964a867f25548c92ecc11768f14997a4b0b24eab25e4959a51d1d2bb2f62adc608993058a5ab9d66232812e4738e70f6cf5a94623b4942c6d110e74a84399eb529c45aae325cb05cb05))
(k 9 15 0x78c3d0b0ad5e9caff27a324c1156ad15a96a3a99598468ff488634bab57a30d1b0b31ee5e918b0aaa8d7fab5cb091ca2ec61b964a2d4bb2cc8ac6c5dc95322649aa3ab529c2ae3a286ff9ec249195685c955a29cad2125aa348ea6446aac85acd82f91827699a28c43e4ab73058a1db0f156f72364d65eff568314cd3b485c9592a320ac10a77f8ab3dcc9928ab14385bc48fbfddaad19e1fe61d34cd8d82bebb05334ed8882c6ba19f5d4cd1b05609090418e645d0ddaff56cad2a28c479b451bb48f88fbc61e47d1b10fa9a3dee4bc6091b47d6d1f06d60947437fad49283d861a163650d1ef7146ff4ab3423eab23d1b7b853cecb1cbd5b47c106b529d9a11f093dddb437fab4a1946608c1468b776851a559a237091e2ed1165392f76bfd5b212226695a4bdda3b54546e1216a76d4dee2dc266c1a9a042d5822d5a654dee8f16e469dab9093d34fa4688530c7366c6e0a1cc8316a399070507b94f43398ad41b3452d635768618157686735bbb5ff2b4f8c53b4ad0c962897add5b1b12b32448b366e1568da4460b1461a54b593c144456a76956618c52b5ce49d2b5bbdc4958a21c9f205115a9da18a4ab2546475823242567eed56c2d664dc9da6a91ab49a93791c94142b728c4396ead9bcbc4689b9cf354ec508735196f2f9e89bcd52328297adc42b9d5b1b1562545bae65e2dcc19b847ad4b090aa12e5110b92ae665a94ec1939371ce28e6eb70855bd048d1333e96a3689528cba1b5833d8dc1450d1ba998610ab911e24693cf48da1b042de82468713067b1b8287d0c351a34950a73eb044091e2cab0cb450d3f4095347d74fa2048f3b52ab50cf2dc9f398b754d1e11639ccc832cd56ad88bddcb19)))))
(br 105
(br 131
(br 114
(br 127
(k 8 14 0x143090a14391549ccc24d62568635490d455422847aa42ad15b01a09012c4b3ab431a8612203455045495a50cf62f4b2629e898a7b4b9092f48e12455211ea3d521568569428d80c7c9ea0214309adc8e820a09f5521f54263105435154f55249ca95a8a930d4c12b0d58b1e667b1418f9412629e87127ad64289941426461425488893ca95a9551e4fd1d4c35317ac799a6c569139895b2126b44e5e27b17504a4901a0c2646222ad22645e1286a22908c34b0f53f6625261a2b6228513626d725894111b551ab3d0da4051b4d50c544f60a8893d5062a15a5ea824698d13988a598d6b86aa6668b11f285455266608d54c04b9284ada087d2d43590e1ad27179e83e89326d6b53146c745e631b)
(k 9 13 0x13322b2b46c102b59e97a56adc4ad5a27ab582b3c0c735666bdaa8b70d5aaa82bd9288dd043088726d0a54ccc2b4a1a0c269a50421d53339ec8c354ada28d59e88accd16454389156acf454d165612673142878dc5c8d8a9284b508f5ac6d6e2d59e10e2b423e4aa12d56f4b0b94350e5ba2c242819990d47492d64a096ab7a59ee5e4c43d91621a8d4d842a844350aa943ccca2973410878dc9646f51361532f3d93d0a9459455053d3dd6c848e2929aa9b91850adc5a891126a15bc9c2847d5baa6560f58ead51713d4754d50c245092a31c50b544a0f28f2a44798ea17a8952c4a91261b56ea139c969628c4aac44d9252634d4aad449509a69494c45b927258ea8433cb745e620facf17a3ea1c3eade4aa98dbe42b4f624e36173234d9091415895a50a2c37a6c4982465ea0ab4a15bcac58942246a18484996ea1a084990ea18bc6ce62667b24699a2c29cde29ca15b9272b16e498a139a26254a143c6c928a1a09269b42810f5b84c8d2e0b750c949899e2e453a121ce4aa15bc743d823e4a86ab4b90f6a15b8a143cbc4590e2e53628450a2ca30de67a6c2e53622d4287929453550d848952b46a96e43a86832320216e49a8d722e50d5895912e234e7454f439d055a22c45a34b72c64953d38a4c9ea4a8750c5e96fd))
(br 149
(k 9 13 0x2f45e92584b5428ab7599521262168b255e84daf48b6a8bd0de679295baa56b1d18e5988549d2a1bccf2dd530519e61837a9ccf24d8210d9388f54a560a11e23cb7a6c9498854a3c93a660224c99127498e6b750c756a2dc479265bc9c20c8b5baa57a0af919bccf2dca982555f25a3a4c2bca7618b529d9e1bc37c2c5ab3d262856f276abe4679269e8679261bc9385a161a24ab10b13e91550d343e9623e542116cf4acf5aa2548b8b961c54136c342c357a4341bea258c9486c2c5888f4a8aac2e1a2bc45c2daa9356bc412ab1264a10994aabe8e8585398e462bc5895e59a54a715e59a641e295588f14cc2c4f5455052a428ad2cca7172505aa9ba5c8cde12351d428b2f438841ac4a129d0a23e2a95618b92b41ccf1a2a2aa122e85c3485b1c6abe44150a8a892be505a393d1519bc344f4e2a18b882bc42f95e535431585a5430d0a2e442a54989c562578f156af52610d44972434b95893256a2c12c489cd5ab305f42af56efd)
(br 133
(k 8 13 0x92be48a847bde4abd1f211f255ebf4909217c892be5fa1273fd0a95266a9868d5434f93f45abfd7a45cf9059b5642495f34d2668aa4abd12a929f218645cc5255ebf68e8329a469256a9291f254c95ea11b49df3255e84a9432914b7c97b257e84acfd172a2515514a9233d4f13f693330a17ec942567e10afd9283790e50bd4fd08b58942ff99d561a9104cacc98a4a5caa56a142c76a8b94957a17250b1cb30935caf5fa30c9929693a7eb30a149b1d0d7ac7429654c6c857a9aa152f54151a4fe3a4957a1424cb1c246996aacc10aa39888552e4abd7ec040766f4961a1270d09386bc62e0def5146cf10699125868f59f9ed52262aabf4a58f1a68ffa48ffaac347d4943c527175e85ea42f722e12e1afd2428b9297e9ea4ce1af11558690d90bfd164941326f93bd437bf43f4f54cbc566ad)
(br 141
(k 8 12 0x92be48aa4abd1174a9255ebf47c8a92ccf98288ba55fa3e4b37a87cc957a911318689892af91534d90abd31dfa0a161c34c73e45b87b28e9b61aa5eb0f1255e9311172a4b392a856a13191926c70c398af492942b37e892acc931524c8a95aadc7c87b0dea32a69b54b0deb1d1e27fa1a07b5bbd4ff548ff5e84abf492bc62e16e733d48bbc566ad13f5e8b748d661aa5ebfd8e08d7acc44c42a56f3f2cd6b1d142599aa5a97b257c88a8e6a10d53f5425697a549ac254e643ace2f01)
(br 165
(k 9 14 0x7cc95153d48a8f992af42f64afd1257c87ea1ab12f454c8b909f2b57f9153f5250d57f9eb2124a7ec5c7aa6226e4af9a3a0c117788af285f3256a9473e5ea45c599174a8877c97b257e8a72c2acc95171ea7ec8c12aa32848b84bfc2cc8b0952f64a7b116b797892bf64622c45c25ff5586a442dde23fe1a48cff7a87e9ea6ab3c3d52eb75988bbf48bbc486a4243521aa94584a2eff5e8ff07fc85eaa91ea7e9aa78acc789fabd0fd918b3979ff0d3d8485aa28f258b8d54365ef12421726ac850d91bd486899c364627b0d2c7258bbf48493d8b8aacce1a4bd3d24c86aab3351e42ff45ab41255c845a4a5ad4daabd1fac79188aaf5fe48c5ec95f2117334f52527b1515a4a97a46821d16a16abf62f01109494b55998e24c15ad59faa659add7a0e620299285aab306f8ba4649b1c84953928938baf5fa3544856ea916e1219199e996aacc5bc34c77a88ba8492bd48b8711f46592af492a8a142b79bad5f31d)
(k 9 15 0x132f52b456cfcc712548a3a24251612ff5684f5ff334fe02bd12280be42b43fdeaa91e2172aacbdfabd0ff4a8915095543d523fd5b0d0d53d50d7fb1e6643c7a9e27fab48e8997a878c944cbd55a15af10ad97a3af59faa425daa54c99a4a61cfdfa15a97cccc378af4404d53d5fe2f4fd91b1c475254be7e23b451fb412023f52748cf646f9ad9ec43df243e921fabd56d1721e849fa78be46a9fe78c868e30c87cbc80c5c354f197891475875b9f9255143d55b2120a7aa4a86c3c244ad86c249e90d4287cd1d2efd2127e8fd638538d53f542732a5f20f5a09d4505ea7fab6435b918ad186f522a2928c9f53d4060a244ad405fb170fa468b1285aa7ab1c0b57fd55063d47abfc4953d5346d6abc55b210ff41a023fd5a2447893d555fead1157fc04d622aff15a8abc4fabd1fe454f5878a93c52217c526d220eaaff56c36668b20a7a8f13fd47908ff6387ea22c31e32f115aa819eab1580bfd7a4a4ff1867fa44609270f8692f3fcc72ccf91fe3fcb3a3c841fa9143d1d61cfe2631c829aa12e54c75eb2127a21ef52d63af90f6379fe494d57caf41ff0948852666f587c3492933172c310b255e8379cc4aa5df226653a6e92d5499a630f86bf6469b))))))
(br 123
(k 9 16 0xf6b53b40a98eae56a13123d5259ad43fcf73556c445090a10aa11fead9a85c98e7fcc44798f354abf42b66233cf9508b52f49507b9187ba5ab5662ccf92f4599f2b733d1e3f45bab49fa46bd5c90b1424aac447946bd6389faa4b307b22cb35bab5e32523a17a90ab45bcad1d9e887a3a2547b5d3c64a0b77c97b25254b92b51e16c2f55a7b26e3e4844ad0f4cbe428d3258b1c51de24adfa950f145ab6620b645c5c31b1c3a8cf2de5687be542d510b4ad8212a5993ea17689f10b4fa5627e3ac11661027d4fc44255722cc4da4e9f47c956a2d451895a7cb742d1e2168f59c9442d668787b26c9716ab38e9251667111e894fc457a0b55bd342d5669a9355ec4421691af4d6508b727ccf42d1e4ac78c4d2342d672556c645e91709f9aab447a2e0cf9acdd5259ad44b53d5a88b45cb530e6abd888619f233c4759f2b0cf1b53e549f33b478c35cad41ed522dd664ed2b1279592b9da3d3ead22e9189f26e3e5984fcacb71419f9f33b47af64a45c4d53e117175ca145093e13e7359ab430d4231e4631cb98ba5445d233583da7c9b8f8b747966bd7e927474284b59dc7c23e9f2d8d62466b19e3992ea127689cc517171174752350b1c1433b8b93d91850cf626f904bccc26f5b51937233585ac9d1e15a4f9ec9fa6e3ebd1164d88b0c6a78b88923b313e52647ca11fb310e64752593a3d3e08f4fad44fab492a3aa1678f922c56a7c4faf56f2b6ac048f9661fe85a7c20616b323a4fb1d8231c8e8c723d3f3b48c2dd529a98f0118e91c3c474c348d5233cb75998f1311e63c2e4a47c9dc3c5c92a3053e44d5b2131daa216b30a124a9f85b1dfaf5)
(br 127
(br 134
(k 9 15 0x2449f10f76a14215721da8550b9448a1e8093b4faf425cd252d3b4ccf64ed3345ab45e825e16bd4f8c77285ea7c5493e45c3c3b47d548ed14942c254222d72e55b89b9acbb1ec176ed424bd31a5c3dadc85a7c5ca2644d6e8b56cbc22c7b4a895266b94d851bd443d270df3358a552223445ac576525372349da1628c7b2165326e66954f83da5485a7c8b92a5c88d89a2d5ac110b486262b498a8a56b962e30426a8580af49ba6a4de8aad09b9b93756b96671126231e5e1dcc79182aa9785cbc4a856976b9a7c8d134593747c4ac8e120e535d2c14e9689aee2e28c9f1dc4289b22cbbaba1c5dc5c22d0b5689f5d86122d09aaa5c569ca3d856ae51345ade66fd2468793b4f44fcc62a1ad0b2ee420ee5bc8c85cbd3b44c4545dc867633cbb91a264544bc86174f4589f16e519aca593b67a2c2b441ac4874b8534faee2e26cbb11749e6a9785724c2b69a6b9bd2c2edf224e892b69a27c9b9b8892b6023e49723e67ab4b14183dd347ca4d2b3b848ad2ec5d95a8b27caba1c40456ae516b7146298d62c4f628d36c71061bd360c697978c73d96f1f29ab5a164dcdc569421ed464d821e034b2ec5db051545c4e66d5)
(br 122
(k 8 13 0x87a64ad46c2ed828ca3e8da7c569164f8ad27d7621e0fb5b4fa644fb0427cf62dd16ad9784c95b313063611ab921e4fa543053e990f64f9310b787d6d1345ab5ab2123621e8da26a15b88b6a87d6088989f8a8a987cbc5ae5a89a422ee1ed50bb98896aa443aee9f1b4c826d3242d3f2f13796b0425a9f2ee9e898bb27e631b5abe49196a1425aadc2dd13459133dab65e0a19ac4dfa1dc9f126439314553f332464b5f216f5315aa6a7e62b58db941f636116a17e9aa0faa327d82c7)
(k 9 15 0x11b72aa411ad54c97a08d88b9552116d50c77ec3c8baec5a91154b94fb3121e8a9ca609052629eb96361cb212c5aa555310f9395161ca8b282c798ac5fa9512f4f60a6a9155e91722dfa354bd17a7eb1eaa3f47ea6ca9879172a57610e4f4f71b2428ab5445c8b4b858a2e62fd72ae47691b72872c55aa1333545c87976f9076916871ee6a07b58bb662e57ea844c5fa3f5da4de6a1ab113c488cb4fd8b828e8b98bf4468f71172898a0c98a8c971aa444d53e82dde25db56628b90ab460842c6d113044f89f5b89f60c8460c5d6a26260a7d5a0b54fadc22c9590ab5da4b46d2968dab40da9f5a89ead44f56a9f3e90f27d3d4a89714d84a541f4a79b6629187d0d63ed6d2e8b56c8413e7d5887d50b1c27c45a865a25c9f9e95a27d77176a8ad27c4b9224553e27d6e03aa5e6a6b12e369e28b56cbc8b96b1121215b8aa7d6b1b1e227e2a0da9712f2d3c44fc548ac3d164ed0f1274d5129f13544ab6122a7152a654d36715a92325e2ed55ec644cc9187b8fab5ca4248b5e8ad22a678f62b53e8bad416a99a7e6a56c8d22e458715ad4e2abd08b469172668b5e84693f3145c4b48d98a2d5a23456b3d6ae5888969318bc550515345e2abd09f235525689f31c4f95227d5a61998ad0c7a6a7aa18494529e8fcb4a9cf41c4ad4f887a9cc56a4f49ecc62ee58d88a8952d66a988af2e69a6d11722d4258450c5ce55a88bc9d1b4a88db9440ad421c8b8ba84bb3d1334c51627d764c63649ca6c6c23d6a50c55f251531116a172a3493898a2e2e4254b23e4264e7b0b791a2c4988b46aec49cee4fc6dcaad29a4cd1b9e9192135b21297137239a82ba8da688b25e7a28eab332d66211246cc42048d26d3411e8b4491b3d8aaf5ab01)))
(br 133
(br 122
(k 8 13 0x47a64ad25b134c44c49ba631d3b94d43c6c25d479784c9826aa1c6ac8c56952305253552a355326f132609aa819388f12249d3e49d2956cbc939274c90f1b12e43bf45095a15b2d2d71d4cb567eb309f6095a25e3e27c3e93e1f48b3b55a97979494c52f1826accc15a9f60bb64e126ad11d50952126775693e7d09f8d8a16ab0ced9bc3411b454dd3228e2033796837ad44f9f64e8f92851b0ca910124a9f93a6eb525a2ecb5cb64e4c66e998d8599f4879374fad5822622ce5a9925a87892a5a9993a85aaf913e8d823d3e49a841f4ed4788f4faa64a1474393e49a85fa1267d22daa10e9523aa327d82c7)
(k 9 14 0x16a23d7b2515d4c9252429fd554645542d512724ebd9284b5275564abd5181bd254fa55822bca32369392795a85ab0d11b869191030d11d86c6c5163230e1b115e87544c88c7427f338883daf49f97a2f0d5682ccf93ea649523aa11668bab4455464a895588459272b4754245d5b196abc4354438d525533375984aacc5ca8c51caead5e850bc4d5263377c8b94962e12a990fa4b8a3a7f2b4aac48ea8c4c90ea163861c7c284b32ec9f97a1c8f845d3c91a235597a5c25f254fb1c4a90a928acc96aa13e7d95cdc4389f2b4de2e44693f4f8752359eadac84ab0456c6ca349c5e1afd28e2ecad9f850bf45eab66e4442cc9550bf47ea22ad788f116a9f054cc78aaf51f2524a4296b1121e07b4acbde2ad8c89526e2a44fa864e1432751c94579464f9252aa44d4675215531104aa272f4ba2e25c4fa5ef19b89f4bc98c964ead1464f89ba7d5ac186bb4133274dd6a2561a23451e5ab582893c3411f274de5ab508f8d85aa3e4ebd929254c4612ed0f21a17a36d764b276a90d08b264639168727d42851162cd322ccc743542d513e598974dca2c5e1aad1454962e28d8e2cc32ab443a4ab93091731c87429234ba5451849ab48698e9f0ae8b98ea330863a2ea327d0a2133747d174baf5fb01))
(br 122
(k 8 11 0x3f47e90d6087b434c76adac4590d4d8c7adcbc7e9aa21a8b5b8d56783058e9b1aa63a1a8b97c4c2a5726a8b70b250ae45396f0d14e5bb551621c6a9ed762e460c3537231ca2445391685868f914e13e855bc34c716e23d0d4fd5d820a74d8a745b3c9ba7cc70a9458e51170d42ade5e22ca1116b7045b3cb7868a1265f2a729e428b78f9372aea79aa7c50b1dab3b1474985dcfc919dc48d0a4caa50e10ab92d4a102ba153643aa58647cbb20461cd497cdc4963e608b52649b9f5f3474f83e56a730c372a1447ce62771f3daa56e24c9f2842153e3daa58f1b)
(k 9 15 0x33d5b1907b33d5a15250a14ad11695c94458a92b4a19da574d5b821cb742a9c5465646a7caaab5830d132609318d898a85aa424c32dc45ca4a9d2ac1024e76bd2553e2554e4ed271174a94e7329b1550b561af913633cb78d84593222d4e1ca8522d43316a84daf426e464fd2f3d89b29d86e55c8495314aac4a16387b15e45d2f5387b1315366687509749ba569491b8ba4c4d87721e3645d2b3993354d2b8a84cd0e53cbd171428b92b53b0c4589f8d936cf428891428519ead5dcd425e858d92914f2f95adc2dd5a2b4af21d2a1ecb721d422ed4e16246a9cab98e874dc8e1afd02a4bb4cad50d16b058d8592851529b3110d5096b356a8539170d152bd0f6ad0b795850ade472526e4788f2356a13e4dcdcc723d7a2dc8d27c8f56c442de664c53516e2b6ba2850a8accd1624cc315acf15ab7958bd2b45084fa16636b28284a6a2850b5711f569424f8ad5b91f53d3676d505b9ed3e4d85ea7c5ba2ea1212ad3989333c9f1178691729a844f926ad4283dc7c29a1442a6d531b7284566661af44598656b944f895cc450c558667cd4525358691550c5c4688d4d86390e9b5e861abca74a93219e468f65bc355a236870e645b0c729ecb750c8dfb01))))))
(br 115
(br 137
(br 123
(k 9 13 0x1112d44863648622c51015a859adc99166ad18e1e28b245671162cb4212a5acd5a2f45595acd3e636404558b356b143d8ad67b3623350b35a842aad8a0c55598f35888ad14649a56484f945ad42ad8e4c4f945b16371d0b5598b528cab60851aa451ad4989f22631d42b0e3613655a3495047d2eba7d1462ad83190b596c044d8851128b55b14116b3498a72cc52d668b55ab622e52429a8bd5692d958bd15a48d7b35808316428b246bd112519234c542c78e93113142a6c4c54e2bb3145aadcad51f2598f931c78acd8a0789f6bac76a99a2cc7ca457a26c7ca3c66a847c8c13e556c50f15a97ab3958f92cc2858ed51f210aab638aeaad66c50ab63b3448cf94d8f95594659af63a256952f44ad56f90b593a965744983ead51e45d2e5224c1ee969114b4b55d30a2d5628ea5a2c7b16255d272b256a594948aade2b35685e942a30aea3cc2284bd42a6c5e4c2458952b66223c3ccc4f911ec1628ad47542ab024d5a3d84aad51f4b948b16386095a610c21ee968b55acdcb25)
(br 99
(k 8 12 0x122d51aaa1062a4b153e51e046cbe2a334336a646c5636a14c91b236728872648d45c55aa9b23620331237153e53213380cc43160a80c55aa3942ba8d829f2c560aac869ca25511628849170d22a96b15323144ac15824b51549c284998aa130122a0fa8baea5a8ebc5aab319a4b5aa59a2a35496c34459aa8d98315133989824c62ae57f8aa9ca8ea8423a996aacc4ab060a454e52f442515869424557ad58090d08d50b943ea1acd1ca92af5f2a3)
(k 9 15 0x3c4f922254932c30e5888f992aac13d142cd2f60ef1618bd314889056ab94315ab151fe1cb1180cc4415cac155a2c265f23e4ce6487cad5ca3e4a921a5e8b5828b5265f27f9592b2a4e515af91f241456be532849fd5617b0d095136508fea9958b12d442aa5cb0523a7298a6690539462c750d26ebd3fbe58625292a2b2b1478ac34968ad9aa2a4851572bfc454a995a1a1527d4344f62aa172c14525358e9ca5690da3915234bd4345e96a62c74ad152e53f866d5d1d3944cd1cad49be5171b0a972a1a43454b9512395822d4f1598869caff24a72be642414d52b47cb94829aa612147cb36124041f4c17fc848490145a4a60be4319664065a405162450184c342526ad1c5e92a3fcfb3d45850b55365594f0c1409aaa721a6ac25259db962a43464c84489931511104f3eb049ec1e42355078ab9412951e4aad84886923258a894ab4c107d285024551e55c95caf90e517a72b562a2d4e596c048ea4a324d51aabd3c8d516a4750d3a8d533522648f956c95162f492ab456b565af1a590122a4960ebd0fa989253551541de32120a80c5c5584f62aa16a87b5c8b92ac8ab560214b45c444c52145c1cc1116989421ec278ce8b3ec55fee599859a2b0d0cf86c144d50d4955af904cc36226ac064e19b0548483af48ea2a82c348a88399ea909eccd431582b94828b52f64a4949a932929d61a17b311330d142b54963a4c4454fa5ec95ca2d51d4342849e939e32556be636a3)))
(br 133
(br 131
(k 7 12 0x2a45aa4abd0950ad8ba4b0d499fc4348a95a7ea1a954991715a991e2b552d66af1fa8aa42a590d262476422b61a938d88d2b51d3f50d1fa8a891252ad78ace7e2d482a2a8d12a23542fd1faad99a2c1fa8a8b98eaa67e092c763699c142565292bf5158b88d47492b36424651d0ff4a6668bbf43253345d2a8cc548dc957a4a48acec94abc8dc961aa3)
(k 9 14 0x59b1c418c135456bc566bb19a9691b8a9334fd1b18a66c4423a8b9f8c712a8b17aa3998a38bb55e20ab31eba4a91ac12428a8b324c8ea8e7e31c9518e4aa8e66d511a31d9b1b828bd1112b65ac515acd055a1440d758305060b14bd0ab95ab6ba17c9b428932ad9b257bc642eccd96857946b3938cf1672d0bb2bca359c9c177432d67b4988b2ed664845cc75473f6a851c5c51b3e36117110bb28d8e48d1690a4e8ab55fe2cd3f28c8babc2628aa4c67a2aa38bc6c4fd161662ce7e954cc45e224e9fa8c51e5648d2b9f93129215b234ad2b3fa7a2c24e83256952466796737a28d51aa899685dc7d27a4851d1c599469f116ad20c2f88b41aee629904de8b1549896a5293b3d155181d55b453545192b45a5567171923269e555454b447d4f59d2d764554328cb314723638bb2b2c951e362bc93262a31765195eb393c95fb0d1462cea35e98e5da129984355a5ea0c63a1a9321a5ea8c62a1a5690d16a434c28f578c5638bd51ace4e0c54c8b35a8a931e671d166132c7628b35acb49fa9622cbb6289328c5698ab31262ec792bd6651a664f0d8884fcaf8692563a4c3ba2e6397aa30f216b3da65761ecbd518992d49597b2557acc8ea4b0922e494508a151c758e12598a8d7b336a8af31c9393f99aac2a6629990d31e46bb21a22cc798898b1d1e49c86cfcf6930cf8b8852558e4b531495238686ac8d7aa314b15f27928af3a9275e8af31c63c9d2a2845da4e996aacdfb01))
(br 141
(k 9 16 0x1251152995a95ccc4f8e629292a7e0a265257caec7cb0c186e57b85db54ad22acd26b097f8a3172bb14650b94142a3292bb998e561a343058a2844a8dac172cf42849163899a4a912249a926a14fb360b19066a0a7ea7c58dfaad13e549031d24a4ab262e042a7cfa8ec143e8e24aa4acd9084a5314abf5052631d1fa1f63a56c95f24f44a5fa8aa3a9ea3c9e917425fa8ed0c8e91d326828b8c999cc464a63255e890ae51911d5487d2d5094cce74922a26d5228717424b522e2e4a94f9f4e73d0fa5c8fd4a96a24625682fd99a2f311362de7d142fd39c95ca454fd1173e59a255257e9154957a9127a92a2a3e4bd1425caa44595e957e92512657a549eaa44953d3e84acf5424f58a8b82cacc9062d6d21458cd7c8af172a35e87ea7aa14c44dae5531d61c1c0854fa3a729cc569e2474cf828ad7ca4e4a24a5692af98485687b24d234cd2414daab91aa1f3574fd2b499454fe4641455a8a871fac9a1c957619e255f33711a5e9aa568f141d7215acf4a8bd244ad9b867c15079e8e5325072c6afcde2b171aa72848cd4e526af94566e2470715af94ac242a3053c63a7291d394e63c5924c5151ca4f8f14ab3d2315956be66e32456992af23a649ca9b1ca394c94a9ce0e325054c5231927293e1cc9b4ab3c56be6872551892a92fd095519434cbe45489b3f895458991ed5e0fe579724aa3cb71071ed2afd156152f1414fe45a14b32b0a12658a2f5e251466d255182c744c9fa314cd2143e4ee999b8a13c4f92a31d20e7c9432b92891a2afd24a285faf923ea3c1d2a911322bd8a20ea97e92ac910a5185190aa9678b11314aa92a9246b97eb95870d)
(br 97
(k 8 12 0x156f720a1cb117bc64445527297a055a3622e545e62147178ac045e890aa451af4f60f15ea445ea0c5ec0517070c5232e588828e1b257c9098385ea8c99a5a2de2a8b26c2f5464dcdc5e9cab91325b94b51c360228c4aabcb91ca4ac04394c922d3609548a02649caa322e970d7ec8c3e64a888b31cb0d7e9110f91ecb786bf4fe21afd054bf65286862a4b2910a888e259788254a182d152915250bc667074584c8a2a3df2828f917b1516a9980c9480c44a28b19f259a3c7b86bf4256667e90528a4aa1afd5485092a86bf533668314a1a29ec86a64a29262f495aba3e2a21ac508b4cb34bd78c1d5f2b)
(br 93
(k 9 15 0x27c56b94c113e204c74c844a7daa27d8305072c445c98a2e5cac113e50ca3182a78bb560b19062c4472b562a133153f498b5456946889fa1324f9b44f946896ad6e2e18f2f0e546c44235caad1ca4d48d4fb5472bf63f010aba4ab356856c35f235499b044fe22394a49065cd8d3f2cdaa1325594ec52e5831f8289929c2b5f2494d559c5dfa1672f2b472886a658a2e56a4355b110e5988435168d8a8ad59bf45694e205324f849d029959811ae553933631ca4fccc5a932b38fb560226443662d50b629df2fd1ca49d3398c444b632c17fcac3563229cad264848a797b561a25f150c54c92d42453cbc2665b2556c35f22b4a928c991fc4690a22d5a1d4a7a12654cd140ca87568c950897a5b594c5514cc944391746ae464884be422eae830f6af468a94ca9dfa2d47f90d62a64729724261aad096c358a10e995a896c355b2516a31d8a3161a2b48d72c449a9ca13d4d52f43ab4991ca8d868285328563bf431cb351922434435464dae4b54090d3951a2040f24698cf65190922e5f0d31c1e4558e927569fa368d25065eb34cb560323)
(k 8 14 0x5ac7e4e11e5711f01047b56035b16a2d51e2d622608f1569fa930f1a588b2668e16a92c546296a4a90d0611c68b2556bc527075791113288a4a093a54a13e9331f6ac148893228493a65ab01126126958087d2663efd638c118a4a8fa5e95a22e61156184b0a8ab547c9c5b9ce032523a31c5e92a8f8bbf5ee15f070c54c84aaf54612596abd5b0d023f2b3952ac70d6af1124c92a17b2525536a319e8b86bf45795314b92af5462d449546bd3f4e619e8b15a25532af07b2455a0af3ac957a4244ca12571258ab3d2aa3868419273584cc9cf60eb154da8c20c9b4a8ad8d27b4cabc8aa2daa28c9939425f2d4cb142652afd14224f1d24f0d262a0bf532d563c04889110e7258c828e4a8118a255fac780bde46b3))))))
(br 123
(br 137
(br 89
(br 85
(k 8 12 0x11d3d4e51355e91d629ca4d59a1eb294755a61822e3ac526af54cc6c186458c39ab3445bb52a1219ea5a9aa2d8a12ac312aed72c445e9093b4576be8b568c3142ed729ea222919db312473d0ca508f257d1735203414abf4629da2559a1199ab34bd48854bb4bd14223ced4ab3478b165609138942cd11257532c58e8931e2499427f1f29a87b0c2229fe961ec7f2da4409671a592d464c21431d233356684fe3b5f06d58d1de28b5681073556985274b43dc8c22d1e0ad48984ed2be8b3dd2dcb25)
(k 9 16 0x50c49cac33dfa3b4fd4c9829b1fa52e3a2b65b0b11d3b58208b90cf445a971d8385ac641ed6b0114b9ea6a96b1622314ed0e24cc744da17113066e810e52f48ead4cd4d8f5394cd0797cc94495f2b5a584b6223d5fa5b22ca591676d862e0eda388bcb51956c944b5daf50f63153118a7acb517535b8cd222a9cb439537370c22b4fe12afd3955225525668f91ed6b4b6782b6bb193d498bf4a58c52d66f1d1ea849fa316232d282a594ba3c96168f054bb5ea4251d3b4f5838b51da3359295232e5888ed07d49b95821ca33683510f947824e2e67a3c76ade561523b542b717a6696a8f8e8c116a67a3dcb4b9284951ea1a4c5b92533416a8f2de4b4b49cac838751956e8b0bd2b9254b5270b24a848a976909048c9e918c943253b69616a76a545ba2cca1165ad2d1e7b56ca418a998590107d60bd41f582e50957eb3526c70b71ec7aa5b0b5682b652f583856bb456a3ab53162208f958992d4cda388ed2c16c7f3e69645d1d5a9323ac3036a2d5ab792bc46695a394f5182474f956c94fa0f978ab5164943c63af54c86924af91e31d0fe2f878be4b6ad5a91d282fd33422ccd8eb148ebd415af9a38a09e36b57e3b255b8fd47449b94991354759a126f9233355689a9ec9372c944b51d4c80b2692dab52609372ca5111cb352971d3dad59e1f3254d4f54047a8cd9ab242d4f6458b11c4b73f8b5548a124c9b668f578c744a8950aeafa5aa93db95871b))
(br 85
(k 9 14 0x1fa929b4cf0957e90b929eaa908b9aa4a6a89ac249abb67ebd1199aa5a224428c2c123b1933e4a4fc88a4acf26ec176b943f52a7293d12a4dd5b356a8e5504f192be4495da3b5231fa92cfd522a72327a7e9aa928ff3f5e8495fa405aa893058e19a56cd49aa7ad5495f31f067b364a6a9237e8669eb250a5cd6463267efd54866c949288544a46fd24a4752540512d5638cf26a2163ad51da9fa46fd26a76a7e4d437c74ed678f591c95ca1223b9172510922d255692afd0ad48e4ae50e52b66a404e59e83b8f145ab64ad57ca845688db34ed06750952fd428c73b419d4254b3428c78a2df2ad928187199a93588a4acd3b42bb35878a0c3df22258e246ed2a2aead33595bf52a2b41fa8b95a5480887bf5422559a4955af925a20287d75fa182892863a2859ac76a83fe9691bf5111aa8895f7ea9c6091d6a91d7e88ea5b3b22e233310a888b9255fa225aac307ba58952968b285fa88bb4569522e4953c8ad9686d2b4ed23a7696d432572cc431d0a2dcfe17a8551878ab449656950569933d88a4a27b1149646bd09fb0c8b8892d4fd2392b94f622cc3091a365a9ab5487a56569cb253692d0ad8ccd4215171d0c74d6128eb544d47f5e83f946c37291d3958e10b1d10b3526ae545c441ab2b4a90f2b57a638919ec51b0c4794642c75cb25448b715b35116958ad9ab5452e3a728a322d5b257c88d11a20c8923420d3253a163ac724a53b9582c5)
(br 77
(k 9 15 0x1253b430dea30e4a7eaa44956ebd04acc5faf91253b61e11e7fbf476c855224b0f20e91c7448daa9ac057a3f5017c8d53fc6a98251cec222ff354f64951f4b042b5586147254dcb910ad59189baa4a16782866afd0c55ac44d57fdedca630669fb373c4d57c888a4b1d334f510b33e6e5cbf55216f1f042c75016ab157a33d371263f586b905a93e9630d0ad572cfc6a88ec1cfd356161e2a31731117278c1c6291d909f272b547288ec860e396624946acd5f31b6185ebf4215cad517a7a9ca262e57e9aa6f7f87d0e28f3143fd6a7a9aa62c844956a405aa46cd562be56e8b07e982e51e2d59ea322dc8eb3ca5b54f1928cf42c679c51916b01135428bd928f95a95d1f34b6a91933cff72de51e0f1669da72c1c7fc6c5c895394852a5fefd1ca428a5b956a3fcb745b56623c476aa4838858d84c47b76bfdfa215aae55091b354ff0856aadd8b2b05e9d64a9585098a998e89aa62fd202d50fa3f532577f841d0a23582b919a728e52447f6aa8526c7)
(k 9 15 0x24b2b1165ec74929fa3f4d511e6ac96563d5223f4a4a62d518f258eac492866b1cf9255fa31cf96aa8423292a3c7ea4b314a90735442a3c9290a4bd0d7a3e4a114b5c8fd7f8ed41de23c5ab3145ab44852a7c9073e57a6385e98d3f173174b88ec44968bd63c95522f496a3a3551298c5c8ebe47cb1de24b480d74498d531ce59899e8522e2f440b951d88a5cb486ab1e62475257cbc4b61e2f9394a91dcc78d8d53c4c91fe1eb1d1e2ad90a7ea91fe6a9e280a3af915a1ab1d3e847646d53c58abd23633c92c8d026a9231db2d7fb94f63fc929db234b45e8b96a8d56288d3555a356035d2623fc932dc7b8c84c5265bc743566a7ac047eb26821fa8eadc395aa7b91a14378f61ea8117a7aae56e1ca395fb311faf97faa45b8ed324ad24b1d23ad598a0e0a3a4d5b2516b1d7cbc5161d4bd0d598bf48c8c7a087ca457b250f11e2d5908f14a9f23f4f54952d549193f5251aa62cb57aad0bd629da4b5ea284f57eb246a9e28b9313d5255486aa4a7d3157a214bd3d450b54c563c7616a31ca3f450b55f245e8641c464c572c4464898c45cb29125769ea5e9257cbc421480a8d7a405f272b54f64449fc1c8ebf450b547693f548fd7c91d3f448b562e3f52524a62c757aa3858a91523d87e9eaa9394f9518e511d39662f949d4c5e9ca2c4a17c8e51cb311fa16af18e9caf9519de3631462c842a662e516a7298af92222dd52508bd262e5072cc55250be636650b58ca4a2d4a97a87aa4aa904754a8cfa096d4d6e996291b50a04285da2231d5a83ead4a1929077a8a32858af10850faa38e90f285ea7691d23b177e8a35e8a372ae48088e9ca851318ebc5461e2f950b5516c3))))
(br 97
(br 141
(k 8 15 0x166878b372c4459c14f9092892b34b58e8cd829fa0e7054aace921164f993051729889ba158b1d90821efd94a548eb147e8b53163b31166354bd488b38e8532544a9cd3f257cc1c668c91e2b510a4a93ec590873122c52d41927b83a6acd5990f0ada7d0a8948ca99164fc1c38acd7a2dca31235ea15cb19064bf50a3f53e21f2321e4f862cdd318ec1e421fca30fd64a2c214f3318b9234c48f851d0e4621495085234be4aaa662fd728b714222d52fd23a4f99299098b25327ea5566f51230a327e3a96d4d8a27c5a88d54cc49889b28e46c57282463ecd0c59bc749394128552284bd39c943b94d4f9432d18a5a99b317c84cbe422eb6a14c62e0f6733d41e4814c9493dad44892a4b532c51225a8b754b94105a4c1cf6292912a56ecd13d4b4f6bd1225e8a972923247414abf56701)
(k 9 18 0x136558f711102b710f5e8ab4fb549f99e415173956e314cd09f5a98a2dd9b1709fad95b26d2e2a70f3daf41468933d021468933c7b398bd31556e588c6413ef18290f6a8e51ab3519e326b7177ebd445c8b97b1122e5ebf42f6222f4e5147176aa26b623a88b149a8549ecb7a9c7e9a2d47eaa51798c049289298a8b13e809ac4668e4a6929b5e8d51164dc145ed1cc990c1c3560235686838995b88110ae51025caa4244858c88d80af546264d5152e5132b7a584aacc88a0e41c913968a11d83a327a8e580d4cb33ca7e81095729eb2909ec05f241c7ec057a28c9572b54f60e287c1c3f5ea3e60e949cc2f4e5889ea446022033d0f28ed14929eb2983a043f5ea28cb78084f5ea8ec860eb912a43df2264959091d12b0f7a89aa7a989a462a6250a5428cd69898a50d6e02d5459071523f4a34a8915991972892be4f532ca44064a17a72c650188862c84f983a048c9212f47eb9516b90908cd7cc1e8e2f63a809cad54d859bd4c5334729015ea8c23abd17ae58ca03111ea08d26af602d51ca146950959aaf4e580bf557231564f8bd51864972598c928651ae62efd12d40b55ea49c92a3abd25292be4828a3ae63a23abd6ac84465224c52119b194f8ed3f5924a5373545e952b98ecfe0f0b))
(br 133
(k 9 15 0x262f90c52b5e3210f94697a568f94459b4528210a49c63a6d2b4198bf462a4e0db432c64d9f4b316d498a3a56933eae4326dac590c14a493108b4997ab914659b168227c4dd66c509b598b954cc4518a12b4b9498a12b567495ac7431c9598a2218f311526394559d263aed0fa28f211491db5982cae663e4b1ace58e8b2b918bd214a0aa48eb1c5494193a7d46415211274f95af9282484b98286ac153793cad264dc335374712b9bc9c49e934b59c943262283815d6655a555a334598b33aab427cbd2ac64acd5a88b147fa360e2bd88ad65a2d4102715a98e091d6e8a8b2d57b11038af459cfd6b078e8b507b5ad3459d942558e4b57b11166638c79988ea4cb39fc1dda13647d7495a4228c4aa4cb39fd344299b1b066ccd8e4cd4190c1e0a3048348c4783153e85909232669f639330f7235ea6c4ad1e25466b1c48af4b1a7c9097aada19218384aad49588f4fab582931da5a98a568c727c91a0ebd42a8c23e9204b2bc9b47ad4c52f447ab6ba476962567b2b59ab392c648e9237e92d193291731d51894d0c97093a3e4a8dcc4478ad5c92a4752540b048d9e26a8d54b94111e9f2058227c78a548167a8e2e25a92a7c3053e3dccc6a88560aac286b13d864ca5254760e4645cc744acc43b50a3692a3ec95829324a465254f83d86f3b4be850be3daa63a28276c1cc164a8d8e1fa27ef15697c949fa8309fab4ed3f66222ead94a543ea2e5a92d475324c5293b42d4ba46d331d8381f4ed47cc493c758211d479e3312372d0938bca55a1271d11796ab41f65245c7d96b25fb4912d4744b6364b52747d1e9252ca90b0d1d1f278bc9566f5)
(br 89
(k 9 16 0xb71825bc5c84a2e12ab5679350aba3a6b255684756a56a7c56aac8e95b176083e99aa2c1418a66c16c294c956f1915a6293223c5691eab0c2668ad39a7c5691923ab54151ecf15a6394b5049f31c5699b4547c5c2f4cda0a0a314ad3368ab79284c9455bc7427d1e2f4952de83177ec04495e226cf12122b4cd92878a8b25769cca096a1cddb534f8a2a521532520250b94c539d04a2c156e1378ead466c242b4cd2d66e82894ad494b35e325296828a9789378ebb59f072561fa912648b0e64cc7483ac59e28439a5c9912e54a2c8ca82316122f4729fa5e9d46697a819286697a72c96529b5b9093b41230772a5725212952223b476d160e1f29fc7483cae4a80a043963219a5a92a55e4b2b83ca41da9583866a563218b1d20f2b3964a0ae8f58a9980b1cf642484b041eb4112b0980bf4256031105b8dec61ca56a84668891c57a3f55a911fa56a54e617a9118b1d3943356f014dc9557231ca829ea33c8c88ea0b497aadcfa0b73e99b190269f5ca6289327d2b07156498735bc0682404fd1458e91d80ab44760e49e02c523a82a4212aab27e6af54c9011e22b6327a87980a4c3c9019388f4d8388889ed2a2060327a9a7c4151d938ad53c95c9e321239ea3a5f2d627b6b3dc9e02cf5a92720e33502730e69b19a80a0e93202314cd4068eab23a908ad405f222c7d47529729072b505475214ac8098a56be494a3a1941ce0e7da0b96d640507a3adc6683e6d72711d27d9a465213e55a5ad47729cc27d2b6691d72a6e0e16a28f271cd5af980b3c569638ea0a2b51d9a8589cc558f65ba6dca2bf072ac26d7a5685e8fa9b72addf323928459224cc74b11624963a9324e9f13e28b0595a622971d24e39a7e7a2d4c52f4cd12afda0c062f1b)
(k 9 16 0x5aa4af92f454b948288ec84a0b950a3f50516f1d1256796ee5549e28b152c71fa17249d8b418e8b94f4505f290b160a49c35d7c39d1c1e5f272cee4a9f0ad4585a98a56cd53e639075e883a468572c64394729ee463956e4c4c123a9dc1d3e48c17c95569920bea972cc44f98e72b05fe3544fcc4a189f93b062ef51054952d7c85ea7c91c5ce62f491c5c9283169a8ba0b950a24667a631724a2f4c52d63a2b4b596be64e3e467a84395424d131a99418bbf456d3e22d1767a3d530109a5c92a31c355272b3946abe60218a51d6d3108551d3cf51f24ecff98931152a3a7c0516242f52567cc053215b21142e53e4414fd9a9f29f4ac3958267880b1ce5989f29313e8e9fa80a8e4a40489304569aa728e58099ea10e54ad4f809534488560b147f86f3989526c5315a4a9cc3d6023f52aa909b4f8e64155289a69831f18a6690172a52152e57ecc6661aa88c245f4bd3e63a87c944a8ed08d2154d495118eb142449588b358e46ca28c58ec4462c957a2ba4c51676a4b1172c64928c9284957e862c150f46e4223612b317ea2c2861f2572bd410ac55e9ca3946294d215cb418d862b1c3163abd29a45b96225454b18e10abd31d4e2766326a9ea56794fd175d29a6695d8e94d4f5ca1ac42b151f2357b33036b1ce50898eaf69a8dd0423ebda6c25aa1ec7a89f9ed9aa904a9ed8a668629b44ab35aac72ce9f85bcfe3e254aea828562af43149da7ea15dcf62a45ea1682285aae525a9f91ba5be64a4d525135123416aa4abd3945052b54842aa4a0a558e137334944dd05cb3113f84a4a5bc7c505255488525425682d5639250a236d05caa17ec0646ab)))))
(br 127
(br 99
(br 93
(k 8 12 0xed334c508166c04629721d5923948aa46a746c344687ca34df1319a808448faa31372325b138689998c8aa5b010a126e0229a7b53c348a89796c4d8a99050c05ca1421f547190a350c059a1f44b60289a642149980a26a36293114999d344c4faa37ac6c729014359a2034d4c51742428c7b46a9c4192d80898cb6264b61a9962c445251a3e891cb4428e3355088d10a72d7446d0b419883dcac9aa62968871be5f1316220d322e4a73d889d2d4f518b9132a797c8e1a2631b0a19ac4deafd11b8a896a8ca78689346c7aa028695b4690d44ccc469ea0bf3386a020de8d89a8c22a6712f91c251aa762899831a354e4552d89b150109185599a9cf60f2aa88996dc546146b5a9b33298a326ca797c35321264bbd4898852644b532651f66291c3562d5)
(k 9 15 0x853041cac1438d5235428b1fa244e56a887215527d03eb04fd49842b957a41c91bf4d546a9c8a91a8683ecc50d7e8fd435523147ea1a96b548d50a644284c8eafd355423b5725048ca0309172ed918f528eaa99295c347a9da12b5586c1e6622c6accc99898fd354c1119435012c5aa889fa7b1aa4cc76ae61a304fd7a89189d0c7a8cd80c6c454f57888d22abd12b0daa880bd44ad2afda093349d2b76c1d270b20a414fd4f992455ca314bd33466a7c2559ac98c91509f234d627ce549c5c839ca4b593337a8cd25a2049366a843d9334b5264b532c517b3180822a9566d04629aa66c244a87125592ed2924a891d24aaa46954c85553e22a9564cbdda22a354c596d74ed25a94a2b33a1c34a192f2321f65b434f8852928d25592f51ea8688a84d2561b551fb4121a5562a8cbb53e12b0d504525123890d4abb5930728296a1283c0616041a548d9ca85988eabd1155e99a50a0429d368d262192fd5083aa6c3a8f23bc2e1a45480cb58a990c94ca9623446a9c4698a9906accdca7d4d85ec044697ae50d23051ac94598c1cb159da36235311fa255ab0d285162bb1541c98a5ad5192fd859bc45a363f5824152d4550d3d496c2d1b4890b4552d46e0212a7c9aa348d53ed2d1b0c18aa2dca9389a8c628992633386a2a4b4e58991921e4f91a08b46c4dcb0d099c4d0af5086a66865190f3964611b0f11a53b9626c5608950833254f23282f526a1322148d53c3c52d4ee59884acc464a8683137e8136669f1f23966250433a658b1318a4257a4259b1911599bd47a9ca2658a4552d5e8f966c0636ab))
(k 8 13 0x21a98bf42a4f90a7a5b95fa97043667074593321a8b4bc2c31880c8c446032b1317ec4c39c361e15a809ca774ae3610d7e96f2321b332031b45aac3f483a2298c848a9faf91fb1716a41dda538a18bb94648839ab214a86495a6354a2e14e83a8e631ab1772cce2646466c1c13e6e83841a02812564f0d1ea80a0e4064ef910d99a2e1620b492b43f5154162e951099e91798b9454d527c90772c4d1925a4c48b7293108ab251a6acf62f018da8c25daa355ea0b976b044cd4649d2343d2d4cb549982e4a73348d2e8b868d528c6acac5152d5ac6c5ac4df23f42571b5ac0422dfb0d54835483abc8c43ccc999337ebd4246b56a85ac9e3701067a392f137284b946f51730d227111237aa26fd0e54788b4c856cc641c8d2e48d193d50112d485031351b544168a988cd39482a34d59ec6e2ebb))
(br 133
(k 9 14 0x2b461ae4519170141c5d864c1e3621237ab4c9938ad12a6ac067eb317228e0e22c2b51ea32ec28c8b54b264a51464c96031712e254a951893d55114f84b91651cfc30d525992e51c9e0228d5a25c8b1154695aa3648970b396a463b92f2f12d25a995993f272b2648df175dc34829aa669fa16a4ab345a88b2cd424ab563227c5190a1473720e834cb344b888cac8bb2516236c951a561af118224b077e8459768f28e1a12aa36696a237254b44965b0d5693f43d3709559c9d07166870c32cca39b8b393a0e756a8974044352d56a0c8d8569fcbb93acc1ab2780a8c49e1a6696a6ab0c4b9064150d356262b480c6c56aed662d5073f42029722d42d561925454d541c56c34939254a9170151d64ba2cc3f867809871b0c383a2c9384cc9d66354fd89aec89901939019b9013f5054345a95b2583a8cde0a32edaa5ac943344de3692ad65b0110125e4e8d846d2549d2a9f4054612d4cb55770d40be4494b524a5acb64e17687132254997e8996ac9e7e0995d83249f4ccdd4625c5da1d1661cfc439558389f15a64c1d465d8813252f3309f5ad7627c409f4409929951c9e1a25c4963ebb26f151aa83840a8cbb928bb132a3b5c9c4098630dab0f7c85090d354f14ca2c7e9aa9721e812cc4f8832ced624eb325b134788322c5693e4c92c4fb2686bb11e4b88d13f599153c52a7527eb23c48f12a246d6d53788f2649110a9f22c47915869e2956488aa3449d930d1932d40a8e2ef5)
(k 9 15 0x8dbe44091e6aa668db9412540d2df22a647d2dca33445c9f22ec94ac344f9524a8b1c5e1afd19a3f50d4aa0a15a5093780c756a4343ead45493ead92be41cc9eaa56a2b48d8b88bcdd3116a22647d2d43257c892a124f62e731928522ea97eb9636a30ed3f4e53c43b50313a5872c25131e223dca5aa132b939252a424c739da46b52462452339ab49885acc5aa72880ad63a194a13543ea3ab50b53f86512ab539ab64a334e52d4569aa495ca5351d5a9fc5699a495ca5a9ce6e15239c960af90a9cf64a24ac98686484f8f73b4ad1748c959a6a86707d47a7d6af121203fab63b4913756be432a3a91b964a2b42455a4a9ce2efd8dacc3e49b0d57c8b920c9f76cae1e10d99a6d4621a151a69aa86bc450892a536321b5154bb6570f105556422a482ae5da415fa414cd152ed19a7ec5c66c85e210aa110aa90855488578cac3f4ed54895589727509958a0c2850a3c5329f86ccd1645c92a7b0543445d42d51668b8a182b3412a7324a9e91e13eb9a19668b8b89f43e1afd1fa1ce0a285aa26227e4b4d1531d5a898c050d21e9566be636c3))))))))
(br 125
(br 103
(br 86
(br 89
(br 123
(k 8 13 0x2971144c8c94b809844451ea90b525e951174ad14589478da5f358c88bc6c4794539cbe02294b527f2d1364beba45c4dcfd2b4523646cf61465f3588b348d8a58ba264bc648a95ac6e4228a652960d3032a6c2b588813d3a39cd4b527290a6a8344c3aa5632ed12d4be22918654b5238984ace441cb53d2024ad162e25f1127b172621ce6f1b0c9b08a998c4c89a2e5591739c066afd11942cfd41d060c985ca52145c47a5f194a85591e42d232a7354ece626f514b8c8a593d422556a0fe9b26a90a1c90abc3faa4a587b54ca4ca45d352563dad44d4f6589963627e9a8fe44c4b5a98445cca5ab3424c7b1a4caa94789a984cd0ce91236b19fd564bd350a5d15a64bcb132c5ce725)
(br 141
(k 8 12 0x8687f2464ab12021c5255d8a539b349ea1a2846a963694666a1ab35434f992c4c4f5254a8953e43726a7c9cd9a4f47ca7a356333526a265f3258999c0954da26593f8931fc9099a7757848b34b124a4a9132112a4bcb1329a70d24a9abe4e7371262c4fe1fd2a0fe95122194a13fac449b346e09a8f2444dd2547922cd13247922b11a61628f32a54e643449c94cd27a9557c5c6aa4266866c35219b8284feb13364a1ec7c9fc9b0fe37abc7ea4a8c9478690d16b257c9cd2b0727e9b919a39372bca95093726f4526e75254a3c959212d9aac4f91199a9f2d50fe54a845d8fe484a3be5353392f39ad6da0e6c90ce26b2f39ad5073d8769f3472bc3f9474dc96c84f9a59cc253073fc0c7c92f578a5254e6cd26a3b67e0cc63979193e50d1f276c968ebb328f94d44659a4a64a516063f51951d2f2c66a7c9952287)
(k 9 12 0x43432a5414b119ba2e45dfacd032c466e8b8f51530d0f67cb360f210ca868654a892aa44ece64216e5e4443dc34498f69d66cfc329ce3d8730cd2d8e73739c324e632a1e5e07ba2842d2f2ec94ca4ec860f4b27e334b18b9ce45c6acfca610f2927e24d9a2da32cfd0ed53389b22e7f13f589122c5227716a21b3f32a1e5e4fc4be1a1632521a9ac4e13470b127e3f69648c4e5b1747aec8ba1a25e425ab35434339fa978831fdab17899174a84be6f0d2529aa1a1fdab0903bcd66e83894a944b4fe52ce7358bbf56213b3f04acbdda92c5c4fa722545727cb19288ba5a7f97cdc42d2f4dce67a8a986c1e42d327e8b9ce27e87226e73d91122643b5458919195ab17226e74788992b1114789bd445d3fa2b348fa2e73bf447d114652a28b192233d22e8ccd59a0a1a3ca428519a3ce49acfe26d53381f5ce0cb1333a3c26626771aa9d84793a75296267f1ce7b20219d2a730d5278fe15594994d533895404e687979295143368b0d28ad50d543562355454359a13af5436428303d89e731fe521fe1a544f53f48c8fd32d14d53383296a224de734e8f53550d69a560f03)))
(br 84
(k 9 15 0x17292abc439ce4b98c868b9908a788c0c2753f53c4c3dd2e2754e73090a1a95247013a8f635446d0f0d13a57d543a944929fa6507f21cf76a8873acb5721fc26b0d879d69d0e61fc4f43a0e73c6c246cd3fabd929b0f645d1b7c91b738929ece73283f4ca4351b46cdc4451b7390d6aa1c8d9294b42dc948214e5b1d64f25c6799c4c7ea5a92bdc4b48d86c857241d1b0d589a3646e5af910f9692d8dc0495a66226e78d93f2672d0e71b3de6e26ae73550f1110f3acf78888bbac41d0e51e271b7cc949290f41ce622e83a6e738d91b7f973215a83496532873c6e8a9ac4444c39a3652ed25244d018dbf481a1e1fe7e4cd215781d66f4509e3fa5473cd6370d094c4c738793f758755794741d178dc95929312149849ae5aa26c9326a909cc95a7e7ba3c49b5449ae40e647b252a7bc064a2347b4bd1b2372111f1104993f173991f257692546d070f646c8453c4c46cbc9792529e428990726c97a9d2ac986b4c496429783bc4e8e0b535a6414d1aaf12590a4c4c892a64d64fd2d42e268f8b9ce23c7cc6c8da1ad5103435aae71fa8690d6aa346a9fe1f276db4ff8d90347ad50ebb)
(br 74
(br 105
(k 8 13 0x11740d2f1909f42d6a22e736491b35419cafb39ef2b13b4bce7210b9aec5e332511b4991b9084f184738c91b4bc3f93a2373d39c840d24f4e8e71911742c9592ed10b43c6ac66564a42e5539c9ab1981819ea71917225dfe8d494accbc54dff0790bd417280c7d1b23e9eca6061948d8bbf41373fb58399264d91e8d9de6e11b3ba7caf8b93345c99bfc184ee9b2be0e2bc8525e7353881a66d51358bbf4ac9da3acbd2f0d)
(br 73
(k 8 14 0x9d1250b234c6d6a23d92850f75a8c13ad1b06932bdd0a2328b8f590a06694e93c3242c9391866ab51215cb04648f987a166621488b34d516a668a9a7eab2e50b25758b50695a92564a1410a695ab363610664a74c18199c9b88f8b91921a9e8c13563290c1c544ca53c5e063543e5214d56b5107b24307348e29d8788cc0c6491a328f7210ca46c5dee4646523446b049b88d328f6c91fe81a2e7c8f99aad636730a6338f6484738392b45d217b8929948d222c9758671ec8ba3c95864cee5290c1e060fd434b28d0c292ad49290386b26367f0cd8c8cd41873236cd3296a21a610d239ad53e3f48dc344450d46636cd7387ac5c7ac8439c351a494496964352599c1c92c6df2af)
(k 9 13 0x1113b5033244e86781a9c7c8ed9090f86897a76069717512f8c87fac61a88a74f74b843582650f992ad54e7321e1fc83a2e6a93e0643486b049d7586a93c737b81ee06b91357ea1a449553d4d53f5629d07eac62e328b18c8695abdc909178c9fa2c61ac14b811b398bd8c33461838f94accf3322e7c899aa66719b0790c7c45e422d652c5e864acf90b9929eb2183d2c27ce75ccd55e8310d4b8329fe360e6f5355ee4343988cc352f433acd54e87b8658d9fc13e8675a74a18691fe3dcfe1a975c886a5c11b1b39846c352f430ca0c2832361aeb608531cc2e50d308b91ce613aa0c39a355e24b1b274759fc26f1b9091b869cd929b11150e420f7110b1a1a74909f2679987729c9d088ccd133d890d0d3a971437f8f9898a73e4a1c84e6678792544487a7f1924af90349dd9b210734ec35d623c770cd7399c09f0d3e66e738d91b4645a9ea2d64b2108520ccf2b7b844d3a13b435390d4651146dce355ee4f10fa1a3650d4e404d57b9cc444f64e9ee970f526acd6499e06ab)))
(br 79
(k 9 13 0x22e9310a2ae4b1122eed1174992d8884bc652d9aae41c50620ca739896c4496cd41651a3aa4d7243d0355ad41ce6e4de1a2ae4ac905ca4e7e1ce361273f47c46d6b174bdd609790a4c4dd1741e42835785acf441d06539175cc86066b192818f911b38cd4c93991b1fd3613539c3d0311f486064861e9d1359683acd44d687215aa5c5ca167ca1a17239c7d0f4dc87d0e6aaf41a1c6a9197a855a969c9b48ca175d929197682c92536a4c0e685a191e832029293a6ab4e2e4251116aed3d6060e6156b53894341a6eed22e34e5ef523620d7255c964215671127371a7012322748f8ba0c8189d3548f499a635430a3d06b59abdc7c8f59091b26e3548597b4e1a2ac731194b5ea4244b4db19435aa3de4a8324a465aad3a38428d536a0c8d9aad3528466063dd0327a0c819ee559d68510f41883819fc3f4b94348ca1212cc2464dad541a5c50d062329d3dc92c251bb68f6539cc6a8d53f8419b4419d4e620d3a22e8dbf50d42b4e6ab1)
(br 124
(k 9 13 0x44c850ab24e42f5136559272507397a261332144d0644d560d22c933210999ac4d26b52061765e2ac939081d4963793c479749389857cbc2d5271b43aec3f855c6ce61070f25e4bdeb334ba0620c97a37130554b686f508520d4219523255dac4436aa4c5aa1c419cea6ad543395e8d9466a2bd374046aa868396811b499766a995ab341135acd59a0b196d949692d5d896aee5e2ed37177138dcd61a4d489c040cf1346e6a4fd1b86a5abb6a841cb52f286264ff20e935ac8440d215a83391f392429ad0d77137a8399360873f8e6b549c6c4851349889a4d6aeb1062d5262d4e6af25e9f844d273f4bece73896c3489c6e8e20c8f24e2ebb929b41d6cd1cd3646d4d0e7590e64dcff3555827627354b497c3427686f54b838a141567fd564225e5af52360ab23e269375c958206941a5c8999aab19a8b943909034853589889bae4a4b421d0a39c94cd8da4d6a23e971ab1722e9099b7f10e6699c10f334fe1a4b52121e1e1ce2f4309b21e1a122246b2876acbc26b0d38a02136b127e2d68e8792c6d7663)
(k 9 14 0x25e7f13a2433739b4c699434bce6af0469cc2891a8521e3d92343e8697909259784f0eb5591a851ea9789b042369b3f91b0ff5594f0f3984192f39c3c97a87334b87fa6a9b1170eb357e9374fdaa9769ac44d8ab24d1b398933f92f50d3f28697ccd2e7588357b3424cca75873279a64ac6690e58d0d061474bccab11ce930ca69a3c24d9a1a69b58a864a27e8722ecd10f2f809474bc6a91a8da5e4f0ea47a5e8d994d389aec335563dccd49839aac939a89724e4212b4a5aa559144650958909669177bcd451d6266c348b8f5334ce444f6838b1a1c850607b50e1a8311b434d5888f51830d948b539cd59aa4c8d843cbe1a478836aaec1ece735622286a3bb4a1a8ef5286a3c36521ecb113ae70fe4eb566aab8988708a97b3448ebad5087132b56acd48999a97c360244c872c4439114a6269795321f434be42ed0b14bce6f513acd27e2233f3d8c127485a18589ce0e97c354e46cab12647ad444d264651e232e755cd4949019e8b0c4cb94066afd0934a54d4288704fe334358a5e970938da7e46ea2e79ac344a5213493520e7bca4f697bd44669a12f298690d1ef012da5c8930eebb23e276909738a1212e7ba649323e8780ad424c8f898975881de8e9323d9b199ab54db03))))))
(br 89
(br 106
(br 93
(k 8 14 0x26ed73f1521e46552cbc278a510346e6a993296747d1b27a7aa32479054a6376d216949324790d8d99418e36d39f85289927ad45c90d4c9034fd4a65112445722a61a4944e53f52c66ced397a1c44d0d5488ca4b2f3354a1172f1190df0d4dc6c868e23c64a426268f5893f16a264ca69cbc434b9466da1729b29492a1a993293d69c6d0e20a7d0f282ae49e843c965a5caa49e9492e5259793d57626212525358ca259aa52269933d1c5c91e44d120f2b52c53e2263c99a890ca3c87d588891959a8b529314f5394b42c2f5968f94067a7910d4f496bd4e6b14cc5c47d2b09b829633f2993f2228bcf454c14ce051194b11e5164fc849950ea52643c887162779fa6e5ee7)
(k 9 14 0x10f2f12f8c8f112b198b8f653ce44bccd3b9ce25e4459a7739ca72c8951530509588a12cd33cac21cc266c04516320e74986854c364a0fe27c35494665a142f9495054644d632254cd8b99e7220e59083cf5e24f55251d076699e5621c9d0a19c9e206d4dcdd07278f67f22e8387913e8e734f89ca7a8b8f67f22e8b13da38a52662e730959dd1745844a949528e8ba84cecd80c6c19e7611b398fe45c365e2772948c4d4f23393b1f0ce13c9e99e46226679a8b10f2a507d33a8441d169512a58a2644d0727a765347419051ce9f89ed1e362763e2c44acf62f3520a84a2286911aacbd3e20a6708b9bccf3d0778287b4167aa12e41f4a3a551606933a553b1913f89916113464cf474ebd67223c6722c4f56a4d52f19b194f54a46c22e7b2f50db473a3e7b8089fb9c83897b9e7e8b09d3b84a9e48b2229d83886a2c8ca75ce4f20a4451b39d074a8955483ccf4a4c141e33d94a0a8897759e32954e8809195091128b194ad1d076699e570313a53a0e4b44ebc66e41d452330908f9a8a10da95276530311f2d2329282e55305232b111154a1e5a75a393745c21d4a4c94210ea5284993e8fd22e8fcf489a3ef54652a670f54e89fa6ca13d65a3d5fa759c84acf4459064c8773a93c414b13b94f3f0f28288cc0d2a679584e65e8729c2c612868b51e623370fa4163e20a8f0db2f8c8b52762226c8ca4a9e9cc8ca4a4967a878dd1c4e881cf4f24d4a5588339e4448f1299fc8c9cd2b174f80fb3d4fad427a7921e06a107ecd53d3ca648b88ca7b4745e067ea5602d3))
(br 126
(k 9 14 0x979ee992a492972236c9549133dc4be72991ee5dac5ea7d17623686b243a993015489f9ee3263646c46ccf3f32c950148b3441c58c5dea173354143de2ef54f88fa4682a5eaf1494d63e9793796b4c4d63e91888a7e5f03aa82c5139aa0ab90d38989aa47137bbd6729d1a65d857d244bd0ebb4491742d074bdea46e02236874bcf744c34c43c6e923c4c99fc9429e7a3351f44c89c6e922c67bd151b4fe4a8913f4393997883495ee1ef3989bd414f033dcd39c882a275353c448a7a1ccb2f5dae454d02559728dc04ce12221cf769a7c539a625e85b4d72226f77ace446c43b4e4a226d3226f77ab248da064d49ec5def0147a9424b073d51e5248dcf47a8f1416921e282d4e7b1f29246e7a7acd4ce22e832ac9aa7a46e62794f92344419e7eaf25e41e4620e4f28a678fc0c41c678fa26d3aa91741c671057b9ea2470383a0c7baac41c33bc63e2e49d8984093a5cc142a72583bc62ed39c89e99d1b3dcaf34c3d891a2e97b367a4d9e60295)
(br 76
(k 8 14 0x3e51b1a67ba5e2eca3936370108720f213dce241d2a22e5092a9f14b7bc04bb10643887528f725521a68f752c80ac33f46e6a4d1e246e025d9e8f7176a196c941ce364bd0746c64cfd1646d5e2bc44c329cceb1b090c1d063ac0d3b0d04a84f992959ec6e424c40cf3d5556a958885092aaf2268baec90a262562ed32264389599c9f3252b1b12f3290745de22bd42f7928af2ec194c99788b83c0c1432fa393e22caf649771b86bb47ba1612aaf162bb0e678bde2e45caf226d322ef709d90a1b03978d30eda293a86c0c4ae4af722e868a7246834ec860ef5)
(br 71
(k 9 15 0x43484a327686745c2d65e58ca5ea4ae1b030ed192cd8cbdc5d94727e54cdda6404a97b8d31773f101978a99f8a927a738bbdc30e7e30e2e9789d13ab995c0e0a34c3ac0c4fe069586905254bb054a1d139fb4c4be0a5a8b9254b30313e4c54f4be061e254d84549667ef77692f29d172ec959314345ac065f0307b9892f8c93f4dd2f80bdd9b110a98292a4bd9a5894e334b18b8b13b44fd0eb533576152ed152b50ba4bd3f43a949569836aa41e27d58bd41b66e52e5e51c488cb4b8b84f9b4f19f8612a4f195a944ac9c9e33f52952ed1194067e1a747404b1caeba4ac8cc069627de207b36c0552b5078cd432cfc78c5d2245e022325f0ca9b20a8bd8e56cd7bc943a8d340c1968e7327c3f91622d524bce6c94a86d40c5889c9b592730559ea1a0df390fe49c94daa9152399032021b67aa9199031cd3e1526524562a50699cd393a93e12b3d1113e8ca4ac65229d8284ac5c21e96f914b4a92b7bd34548c94a8959aa2f3d0bb9281ed924f9cd030fabba689cae53a0be61cac4393f51d3ed31ee3260e7b9ec147c8a4d1cf78c9051ef191ef2b5c8f928e7bcae032d5a8a913d4650d4968f130752ee269285295325256b9338a91ce6e2065497c738b8732a60f050c92955217633ae56a87172928a52d502294b52c8b9495522d66af706737892d1d393c519699251229d3295119c8ca7d6a21af121a41e4aa914786a2e41ea67364a55da2329c9d45aaec4bd4b01097bde023dd927b2325265a5d9314f44ac348bc95926504dbdc6199dda2741a48133a54a51bcac0cb119e8a527251e93050e33525ea6a8a9aa563204d55c160204d82a6a8bb248b9515260a6592a459b1b)
(k 9 14 0x8b5a93b3f19a1033ea7d6a1931b19a8186545cfd2a8709d97a0613a6699c66a2c6693aaf9fa9c4353a5a92b4345cad55e2e48ca7a9d0c94593f4ec3606e72364bd1b4653a2a5da202912743c67e956684653d4ab249fc056af719a3342a4cd95a76424f45c9217aa74ed2321e2a192b369641412b2164a732f699210f192cadee1633b4bc1d4c99785d9da5412b1195b344a878a545acbe2212a50cbd3b94bb41fe1a908c90ce61cad3b94bd6064a50d33427a9595bb44f9924949eaa4cd9584d24a1652a5cd4e73058d864c6c64c0c8193e554ea9d0737b93d4e4738d8556434b0a11be37394ec1421cf7508f74f8f746c4f91b64d2d2a4e45c87f408e64ad215253b4b82ad45a93a4a82d49d9cc1430c9ea454224a9ea627f1cd920cf29465315aa563632429325a5a8aa11429512aa4a749e84acf65298a8aa5ad5eeed2720ca5aa56424acc9a589d075aa92b0d1422328899d2a1d53b4581851e8b1904aa0657257b8950814e92a6713a4a9d40f6734ab24a2a0a3264a918db34e307)))))
(br 92
(br 106
(k 9 14 0x1392143dc6d22e9642d3426dee888f787d7482a223dd1196882ad43ea2c80a0af79c92f08b3e8db11ae90512d82b9d762021e4b6cb6221070f46c51e972d8c9b48f8790da8fbd61e8dbf66a9f24a1746d0ba7b93324a6d43cfd2b968496560bb738ab7bcae932d8293344c4fc6c29c6722ccb0f043c6d3e1314494e1f3f7eaa420aeb1fad32a54e0f54d61e80b0c3f602d30d32c5fa1fa82ce5354b502834b841a944488d47aa576139829f4809ea82a34858977acb4529624054916361106f510669d3d2e4154efd4588d20a46aec8886d9a9635d9d6630ae9f4fd234e241ca7b190f3ddea730952c61e758894acf57ba0c7b8ae9fa951eaf7a387d3f52d888792566ac34fc5c809ea267192c3393e9190a5a5c8b8cbd49cc151a22448deb391a6555120d34bc7d177a8bb2a4ab1069732cd48388ba0e832edeb297ec0c4ceba4cd1b4fd524a6062844cd1b41c83cad26a9054c6c43a2e8e9b3a84bcb44d92eeb10769858c1d162c5054bccc1629723e8e83c0d0610e8b34c21d371b40e02111319268b22e4ae7eeb0a3c141ce8f2f41d164bccc398a4c148754c6c95a5e51e6b034f9351199a85341e524ac9dc1eb2950429a687182976189aa1c9729d172f0a94995653c4c4f92e20c9729d0745ac61e11e1e53f171474d52f4f846cde895484cda72f28f1b4da1c24c875491b4ad3e25f2d25697cfd1b4db9c4b60a215622c44cd169b97a5d770d)
(br 126
(k 9 14 0x23e87a369d0ce25cf69509f9986521ce75d88739c9f8d87b29c9b067898674a9961e43c3289ef722ca723c255138086525487226a7879ec4496d2989330cca679faa44e89f43cbb275ea113698f29b0d34dc04bb08787976a910f2ed622ed010f246d1e5e8b428a3a0f3334c3c6369f27e8d9a70112f34cc11ed367a92983c3d2b0d1011eb0f4b84aa5ca29ea8d4f87b92b0f12a57c042be0a3d5ee9f4994323c19d2aaf12a254b17ac3c16d7aca457c952a1eb254fbdd0624a14f254d51225a9a9cc937ac3c495353291b0120a7a8f225aa4c14f546a7c87a964948519c8f7ba0d1614b4f22446bd4528b199d52655d85da944bc8d5393a4bd071ee6752a2c135a794d07418af33a55a71715220d3a34d4a162834a93112a52cd44392ebb09521e0221d765f1352769e8312f0f73587842cd602a73288512f48d0a8fd144bd0a5293e21d522151f4acc4808e71ed0610e73a95761ed3e4048327d4f354484f8834acc42561f2908d20d0a34d4a2da8334d2b398388fa473909729e3e2c44a8f29f8bcd441c58d1d065dca5eb03)
(br 96
(k 8 16 0x4848c91990a7c458908837b9b53e27d2b2509c99c4197d1a01372f5dc852e838834b62e8d15590a751608395a944ae7220622e56818c88197c20e56a520e41d369390a3444499c66ba90a753e4ac52d0395aaa515550f795d36329ca349c8671d64227c831d6329d4ac143dd170f7a6c6427dee8bc84da049906f74f92f4e52b190934a8671ed4341d2f4593f214e84be429f25f1796bd41e6227b85dc4483ce60a15e4ba0c52aec46a4c4e60a8b1257b841d1a41ce52582a7e2e2624beab1112f0ca81aaca4959eb0581bb409b5d89328f194fc151a20c9f4e826e1e5dcbc2061f130bb90c150a1177594741caf25e6681a0c51d074d8c31ed2f0f1031cc97a3a7d2b0d)
(k 9 16 0x11710d4ae8e0f596ad62ebb27e20b0d9b90d73858d2b2b8bbac86b4c3d62e13e8ba16b50fb05152ed95bdc2349d1ee4ad2b4d8290f157012ec4592673cac2ed0151d0e4adce9b868439ef19073bde57252924689fa681848b1ccbb4f87d2355349968a90a995a7d3b0524a27e6a818bb8b8979178299c3695241606495e2f795bb44f8d32ed0e4ae2e27d2b73c351f1b09f369178c921256564852ba6890a6a9f0daa926a3fe2e95a3e5a25cc314b2d096a0c4f94f3395939819f44beaa478f623c81d552a54881cac2373540ec27b4fa760a10a4788b4d9d482a7c46e024ad331cf034184fdd613e7920e06e7202973d89fbac8cc0d1b47a561a46d174fd0329c40e5e2a4bb40e0b2b10e448a99584bcfe1a20b2b43c5392f2f819eddb1129a11b095a6cce4aa294d9ccac5353927d1a4e4a910695a2c9f4ec860a0f74167252e4a9545c4186d2553b0310f4292f3fe7243c9f2dab2ce53b217a882c6c12a82a4e367f12a46e0a8b10649936f7022e73058dc5c5165210254d1623037687521445c6c41c0c4287f8d8f15784abc499a8a85698b2a8a8581cac999478d84ac44a29c6069f095928952e8e229c40a8e9b24c29e8e8b42c3e1b07))))
(br 83
(br 96
(k 8 12 0x648b2295fb03111485da40e0a0eb8bc15aa8916a1c44f87122517210e2814e89ec5dab1907d20aed3f62e0eb0cb0f42bb6420d3899335a9f5f32522e227394c51920a53632818184ece5257c88129481a724be1e4152f4fbb447cce34ca9a468b83861c3c9f97a7642f51f29e8ff2564ddd64ce073d1d681903286758cf338ca760a46495a42246073d21e7d28e8784fc860e2d519416729d7a9134ac889174960a4ae32eb13a3e519a6c3daa27a92b4c92c3c94c0dfa9520626681b2458a5f0f7a828e6141ac42c6667321e976a843c97c0c9e650baf51a675a664be07054e90510395a8e2c51683081cbc76c84f240d3382a7c41d439087b89876a6c7b1da8b97c3d0a10b214cc83c0c1cdd669a7c4d926458c324c8b34d0a24c8b8183db0d2f0f0d31cc8b81b252b0d)
(k 9 16 0xcd889fb3f2227ec3c8687b668cd7ec0c21b077a91724697c35fa4353a52841c1c54a1afd0934aa659aaf21a3d50d3364a4347ac0c48494a430343dea43d032349510681a1e8586842c350366a2c255ea2561a1f286a0d9aaf01ce1e8586b4e0e11634e2e819f49fa2e818f169a54788838b8f14a606f511a3e9ea20e8b4293e07b4aa6c42c1cf587c35fa1cc84a5c4f90d54bac7591725f239f919436663f49a8e70d8787ec5c10b0799842c1e1f0d41a2c2e845cbc4590b0520b173e9fa4d4972a495a0e8586b4daab104dc3e1a2069f13a86c3dea15e950ed759a6850952a5d657b364a0f142bb427c958284be069f86a74488995490307b328f2eb21e972bd2acd888cd1ea2559b211213e5ea2a6af86c3c909217ca0a10b2b12b4bd0b0f86b4c6989f4e89509e33a75da0e70f2329128a676688513e484ce9d7ac0e0e032c3e7ea92021029d7a89721eb1abcd34ac5c699291eb2f87c3486854b3602404979dc48cf413d0fa3c1d2a13e9d7ac0dfa22e8c89548cfc25d423e53a6690d548464e69d4ac3c43d0e4fc9d07b9faa60a27e87aa59a20a8ca752aeb1f21f286a15424a89f3e441e1e954e8f143c87c3552d36ab0c1f33f13f1775884a7cf9698cd04acacfa2569566c950127e13d8ba569f758a9698831da9f81a3c328959aa422668b1e241bacaf958ed4f51928b01819ee2220a929eb211ea92be4499213e506af1ea769213e5061eb2149c3c27683459da0f24e9cc9092316329485068b7ac0c9087d7c903484f97aa0ad383827506eb34c419e220a9e9f67280a1e8b1074449ec66662c61e1053ec948bc65d64144e8fb1969a7ca921e3acd392889bacd343d4280be5aab5))
(br 80
(br 106
(k 8 12 0x12f0f34c1fd5641c0c4e88321ad34ba544a9193d5254361e25241e330345c51d0781a1f0d41a2c1d65a02abc51725465053e88b34c45c0c9711ba390f40cd346e6a8586a7c40d199ca1e40e021f48127a8cc0cf94188288d91f4741e3280c0c46d07a5a0a89be5262028cc0c406067927254cb44bc8bcf6324bd179288cc0e0a116339a7257c9f53eb51d6339037b880a5c8288f0e2978c85b25e03031a649881d1d0143d0e4152ef920696849c1492be4fa9f5a93d4b52511741e7af92564ae7213c2ea449f226679e8eb3dc95b364b052064b93e9590787c3552c3)
(k 9 14 0x10111769be49e9e2cd3b46996234d5e45d0361bd481a1e192cd21ec3578851134bbb5770d1e27a9da1ee78ad4ed12f9b9e285a565615e3b5768118630cd3578ed256cd5dbc62e0bb44d0278ad5f2116b121ecd10f66abc256cd8b895cfdcebb8683e52b27295c5d6aeb0419266d4f962f70439ee9f3e4a95ab4c415135a92d768c366844cc396ad4ed1262c68161b362ebb47c948b8773e52ba688ba07014959a26c7baac26e7295b0c8baed01055be43ba6f2ba699b258289f2ec1dd175d8871dc9f0ef3f4ad872576834ca63ba7c95887879054fb0ca4a4a898e227ca79fc808e2778b83b9c45f73aee1a1e2773e52b22f3d1772d11792a12cd0bb92bb427d623355e30ce75dc3532434cd08b668ea4fac426acd33b0c698d31f2679c882be4e71a633b0e564b461b36024141ee0624cc334cdb3d1532d232ed4fad421acd38881bb4cd33849ad4ed12681b3482892945496028166b0e2ebb47c6c7a99a19b0f868f508b42895216070d4f92540c3c61e819179ea0ced09f7691b8294d45cf992a4d6a153053350f3dc76a1a7a8ed13af54352b031037aa1ad361894bd45488d3fc81276730533419b25416731709d829397abe487905495523250f66c355f07))
(k 7 11 0x1eeab11aaf1fa295aabb25a1f27d9284ec844c89d57ccc78a42f713a86c3e0e09e3dc35fa22c8ca7c41d3f4592e25a99d1c89cfd770d6aac48791925f0f3ba0e294d51aa957b827e6f052324de0b390f79193713af782d0c3b53e2761f2f0a54ec1e4220e4bcccd32bc428b1276954bd2f0f2464b8b1a3aee1a15f3721a2ee264e5434be1e7710a4a93a3ea5c57c1df2c1))))))
(br 115
(br 89
(br 106
(br 93
(k 8 15 0x1090de4f89f9fc3424e7e4b93f4ac95c9d3f0502fcfd1f4b92712f1f10d46525404b93c8971525ca6c9982cfcde27e849f53f6b0fd4b5458f9170a58b8f31923e9fa57119e851d5f95a7c1f53d958b99689992cfc5c93f4d8812253e18b2d3f5331f8299ca588cd3e4e24b099f8adbf63e494bd14b92cb53d3c892c2493c6562f310e23286ae4830568cd0e202bd4085316c538cc5c9d439533253ecfcde1354b5023e9131708924a7da097b274fa8c424495633f3781bd473f172794090143484a0a869f4a74c8529dca7448b1294a70a52897c2f838ac5054d9bd161c5270e2eb2029b0795e9325897c5443c8ba5f40ae52e2d48c87586ac429e7a86aa486a2250602ad2224f52d8c89ecfd2780a94809274fe3249caccfe1a15b6d29e23552ba544e57e8e58688926c4d94a6596ae50f2f)
(k 9 15 0x226e545d0db78872225a9d49e8f11744d0ba7a5e6f27c11f2d8b9174465e3f50940441509b5901a3b963e970be2726f2725f309524e453cacad212f32787ea5a9ea247d0fa7289f7ea544f8ea56b14414fa8689f112e5968f30da4a8fb6d29c7991f48dca657eae44bdca868951024d529434f2b97e84d52f8ca56123f48fa1c2e90f2f80af52e09b37c8c3961a8ca8e570de10f1972a9c3b8f64384d8f6b937c2d473f12f23286a3e8e416162930940484a03594f49ea5a2e5cb058f919232952124be334920a26a869e602416724650db590197b14828e525f19968e50e58593c799ca657ea1ab92129e8ad395014783f6629ea3247e929579884a1a8095e5ebd4b89f1d5410f23a8fa0fb4937af44f88ca127d2757b5b2328684a9ecde434c11e68095abd4795c3d8ea1ec7ea1b4f2b4de524bd47c2d47270519bc8709e5195c3384f83a4c41dcaa79f88cce52b23286b949c888a4e5672b051e4948c89ea96c188cac1cd4f170a386c9d3e2731324b0944456909465cb5b0e5b78e584a22579793951497cb4e525e9d25a40b04a293d9fc44a58bda49cb098fbac19cbe41c91a8cde4ad3e204890b12585ec0646979792b21b2704f259d4868bd306333b4794717c8687b41ca38c894c1c7b28e7e6f21a8c92b8891125293c349ec668e202869fb2710da3ca6de8f0b9888e58690d21ac52f6032f2b84668216c396d67b2329e99e0b2720a8683ca7c52d3d60a3e232b0ce1be0e15995d7c89d1d4b47ca52703))
(br 126
(k 9 14 0x2024be1aa9091a5cfab90e5819ee23d2e25d271cca957a548f94f26e5e23ef39f92f0939fa555e29e8fa5c8292aaf1012e66a8f9389388f19e569306f97a9e0639497a3f017ba742060a4157224af724ab1569311175694b83c9447eaa4ae4a45093a4aaa2b52b929d49590b445e65d09f09388cae7a4ae4b054a82b5499482bc8facc9e4b0b1731f1624c9732372b041cd4228e4a40c870ae53cbc91a52a3868af25e9294e859450a1a2a5f3d7b9cc57889518a2c05ee8f52897a2c93abc216754793f4d50d2ba8c22c8726eaf3283ad1480cd51ef756b248092a868b90ee4da044be4a28e2e85d743957228e0229c91c2caac7d2a979f90b29c29e1a11e4395e2e0e69f23e16a31018b85c95ae54063e97a58a31012b5472f20211f6f9290127697c961212e8f28c8095a245932f8695d1f097a5c2e4e2530d12b86a9e0645c1d66e38ab4112e596ae42bca5c5e5648dcb252829a8af91a4a8b855c9c7326a978fc05eebd20a2c4a3434b99188686752a7c82abe2e53d3d14fa2bcc5cac440a1a5c93ea34164e4f4b90ce56d14b128a07da499d73058f8872bc5e9034512556ca428caf409222bd122c49295532a1d5a2648707543ac5cb0d089438890ce8752ae65ebb)
(br 134
(k 8 13 0x58a1c5486f29d2ac9206939225543acb6021c495648755daf44e82ea9dca1cc8b0a772a5d8a27e5160693a42e56485f29c938539e487a2a5a90b15769910e14b49caea318a2ba5caf5e815e12a322caf648af2fe8713243c0576ad18a478c92b5162b48f758c904ac9d7a8f064a3e964a8c997ab55e24e7728e4fe029b057a5a4ead1ca12ae59f8ad93b25461059fb145390e21c9b62cbc21e5e09121e7e7726d7aa315e1dc8797ab577250a311622ca39fc0d922bc81a3d3a0879795ebb568970f6af1329089997aec14f3f3d88b97c0d8b11057b2424c9762897abd9321a58912b4c51473784a952e564a8c649ca4861649abc909ca979f86f23caf11e9d1458ba52a3af424d5e9fb15d624451d2f3aa7428c8493d2a4bdcac90c953827a3c6f1d437a2e8ebd12e14f2f2793e0e2791329537b160707)
(br 94
(k 8 12 0x4850909fa4f619a891d842bc4e5b010b92ed4a9a87d1c4b972c642ee32465cac11094645d92e4a994c994880a32f722680c9c7bc0d1ead0bb4842bd012ed5b099a897a4e44d5b0912f44e4f19728af27e971465792e0be972be174b11e858892b5190bb014b8b095b010af1951c9cbb96bcc1c64227e81c6445844a74b9a592f2172c1c13657b794e0a78498516202812e5461224f9094ab04ad0812e4c239a8dd623c4bd1ee5101519847288f80a56737b8a7182eb11e53a163960ea3202849095390985abc80bde962b44f9194dd2ac10b66082dc056a15c72a02f72970b5791f3dd0b39a3c3e8479f5013b8751bc7d56851e9251eba8f8ca8e4e13ea3146811224255a2133f51ca57725)
(br 98
(k 8 14 0x13b051773d08182a432d0f720abb9e845aac7304fc1502bb96c942ed030ce6493ef79e92f27af713f214e84f296970e6bb25e4fa42f7969390a5a7642af13a27e9da2bdc4bc27e0b3f4e89f9ec0cf71113d9089d8c84ccf440cb43393e26e6737a760a46449903051331f1054c92a6f0daaf12a2ee0a4f5ee9f9289d15e4ae7e8f8f73d13e25cbb9f90557cb6222747c97672cf4729772d97b049284bc860a13249c8427e43054e897121496963954eaf139484e2eb0933886f4a8e55393f039ec1c8884e9199ec9c2465225f194ecb55e464e54f443a532d5dbcc4e88fa2297a5e262ec97232af13752d5e8c8eb49df2650979fa4eab4392d4bd194943da5e2ae5a9289d12eab9ac45eead)
(k 9 13 0x49c49d1ea32ba23e960979d6ba8f758aea3e4eaf1469388f7b849a3c4a9569f75849a54f757b041950ebb089c44f92ed5a27c57cacbb5c83dcf72f23e97aee022232b1d41b5724aa7c1ee8f2bd26ad11e202872568f759017b8992542ba3c9357b0c49d1e4a9272e84251eeb3e93509a9d47d47bac2bd1f2756b242e50e21d3221c9f5195abb92ad492a0e3dcaf8885ca4c49cac92a23015a82bcf652ceb40d1f1115e75c1d3a15f2525a4068b2f16a5093f4bc92cb572a35d895ae447849aa6a2cac1ce2283a7e7a9520e4ac47e229f4488fa43555c89fa0693d5497a4e81d1caecac5886537ce6329d60c149e84ec8e022bc5a95e99929094648cabde621691a4a11943ae65ea325e21e4aad1621c55a1273ec6572f35d88caba49c47bacbb929f4264f308f3ec961212f4aa8cf38c8af3ae0f3d64846497c151241d1941422c7b20a8c9ce5e839752b3d105449055c86d1742ea46332d24a26529126b990893a0639a5448cea9712ac909fa5c6f5c8f729ea3c0d1e938c9f424d2523e2611e931eeab8cab582e5))))))
(br 93
(br 86
(k 9 16 0xf914a7c97b251163ce021567f92943418f3539147996c7c8e51b4f94c9562348b5e9c407191a2e1a1c4a712e53bfdca46d0d0c6ff7c8919fee50e54b5fef90fe5792e53c35321ab033e4809722db954a1372509b25daa7fc04579fea706f4d94e715e83cce2af1323cca67f1ca0637297ad58097240e1a9714a1c5014351a772128685e9ca869f2637fa9cbb2f2221c5d62944690d4baf65e2f4304f938a4b1b17b0d2e407d80af4e54b94ad53790d1d6a923686be44d91775b94fe3e41bce2465aa8daf41c53991a36e57fa8c7288b25e8f9fee5388d53fd061164b8e560886cbd1b7c9c4868e56aa0c86906b90839393f4dc94de40c4bd1b36c3449e4af922e938d58f90d5c83fd1b9ea1a6d3885093f4d9b4c192b94fe35425daa2f5357e91b425ca395f2869c486852c25aa8313f304a515686be64e3e51b4fd37253bac44451b2228cb56062361c4a797a2ca791b29c75c967e979de1a3fc96c6c29e5e8dc35f2cd1fa6a8fd4963625a3692f4fdd6d5172fd54925089968a39fb5452c6c46e6a6a93f92c244d5fe25c896ac045588929636fd5e92f236cd12f8893f8c89acfd2f80b549792f8dbf60627a5cc5c5cc7c4c65e224a58fc6c23ed5252f3aa92f46e7b0906d8ba3e7e91747daa2071747c7fc8e5f012361bc37d9e7e11fb5b5493a3ef346e7a2e4a797c649f91f4bdd64b49fc651325728ff11629c9f2f106970afa19468d8a318d0397a24a1a3618d03979b424b3f519232be86eb868e54950342492a3eab10997bfca186328e5f0d051388a9bfe5a8695f4fd1f92c6df287)
(br 92
(k 9 14 0x51a7ca79372d24a96a0601b4a6812343688dbfcea8996b053ec511b5484fc64890a91129f52cb5461124ad4a9f12d1fe6b4fa35830514a5194e4650581911095d760a7d1334e475cae0a8d26a29e958a74b28e220c1409132b82cb53e07fa250f2d25b0554b5429d124b4af4b8a3608a312d92a1d4a0c18bb5495a953e4d52d4c451c8c8b90595a95521469f14626e5e8299c82b043f93e10f2f414bf1b81bf44288da15fa26c96a369782f9e4879f84f03aa6e7eff5194e81149828895188913644cfd0ea91353c895d0c5328e5a1059f97e369f6ac3414679a5f1913e51c94428976ac148284bca7ccd3f37a8e335d3e8894651b1368cce444c945588c9f5460ff449d4299126d4f897c654ac10de97841d854982b565a042a5c8997a8c4fa9e7f86324c5260a24d625314ea39f82fa5e5ed58695f2074f1e74b14a42ac4af8894f917a7a8c0fa40d3d2e2951214e8943cbc47d2e5254a60c15fae5)
(br 98
(k 8 13 0x206cd4349a87f27c5f868a113e8948cf992c6c8292d729f24b5453fe4222e3ae0a7ca04729f2ab92845c843360a0e244c8444c5e5a8188892a9252c1452c84e519af98d89f0a73f25a2267f1105f9f896c152121d3f4313e1fc9f7c89f2fc6c2245f3f92e515213954f2f86a6429e5e1031711a5294f19207119e87d0ff46b9446956222ab46c8dbfd3e25e7fc654b2d0ab888ab29caf11a9fa183f8bea52bc46a7e373d9087f27c41abca70ee5793f1b3fc4951240cf9b084fa24b28faae0ac10a740c43a7c1e52ebd9e8a508d9ea7c9ec0e2240c97af60250d1b1e44fe864fe36874be1a2249927f0329c4045f4b92d46c8197d254486d235829f82b5496a7a10e66a051b4646ac062e3552f4057a72829e531746df2f3)
(k 9 16 0x28c4c8ff519830524a061c64ff979f5822342d4c13eca4ff51860c65e6e52322422065f196084292338d15e6109329132f3cc2067ea392af44c946cd0174e632956a58091f44bf47e90512f28e7b11425124145ec264a14b1708d5a94ae52668488728e7ebd808458f34bdcb3d0fac133428e7e28d2f99af632d524a4adfa0cd4c9ab3fa18ff0bd2264a1d7236acfd462f4850e55499a0fa973e57aa321248ca39fb54819ca4b9f2395129997c34829036689f1fd250da7117e1a093c251b9eb94a48e53e67a13d33512529f3490e59e97e370520a7c91746c7d7299b2527e4fdca1b491a8e5f8d842b344954929d124b95991b965f0d4c84b9d62368d7cc1497c34819091d72546e1acd11b4651a3fcfa1d7250e67fcbe1ae5518f93348c93d8db95e645c8db9497c344d62e9492f49e1a97066cd6364d50b4be1a25e57d2f47c5897e6b1b72cc44953d8ba0628c32b3497a161a4f4399364369ea313d86ac5cb2313e415ca22ecd42d0255827e4ac98da95faa1))))
(br 97
(br 98
(k 7 10 0x1f22f633351572510e3fc341570d8d9357b90d818f70c99f93f57c34978ab2e4a79fc0cf7110f6759014b9f23e44b6032f495ca3e43fbac1fdcb1b12f1155890a5c435d72510d21ae54bcbd4e990678d905053a14919fc35d625c9e864c365ea78190d12b49c6c66993210a1275f33957c1c1fdf21fcf98d93f41c8dbe55ef3)
(br 92
(k 8 12 0x202950a354cb488a0e1033ad1e3acc13fcac88c052b0507f28d3f07f95c6d2a1d641c443aa57074ec345392e51a1a1424ecbd050cf2b4060620f05065979ee20e6782a748d905339ee8554840cf70122ef304ea3ce61069d3fcad2afd23628e02202a39690108f3ac6c46e8f07868f711e798eb80a8e4a09b8d94731136539472341c14b4ecd602977eaf47585f10d3fa6c436622c482a75d68f8d91748c9fc6426cfe47c6c25e9e1ec9710a4ebae3229d132f08ccfcf644897a7f1975c954612f1979851c644fd475d11951cb58225e829fca313a1fd366d21a26c4d97e373125e4163e4d40bf3f32d8420ea22053524cbf4f8ba5c28cfa4ab042074f4b94646d034dc8dfae5)
(k 9 16 0x4dd4575cad0110154a344aa029d27e578eb2bc83a450127e84817e7f1141e06c94a864cfc91c0c03f9eca364cfe064fdd71112b75a07074ec348184ec05522bc8506554a761a305070c18bbcc91c048398258d5f2b4abf497848cfe1a207077c8196224160e7ec355244488bacaf20e92a227ea442767e8491127f07819eec94ab3421afd57883bad06147250af919234bbf60224b092bde6bd23227f1925c3261a4ea244fe7a12e44cfe1a99978f73ac3ad46bd92825e8984d2de612f86a3e7b10d25e2549d9fcf62e4fc98a034b8fa5dfa4c41e72123f054acf47e97a89c9423f452e8a9cf4fa3dc4bcfd035ec6582e51014a88723caf7c883a4a2be36954259a08da4dd72b13d8d89ca7b1b83aa48dc0c2be4a8d91b4ebe60a25c92a6aaf1e68091b20eaf95a544fcf78f8973dcaf4fca38b83da0f4920e3ba54a39925f8daa44f60e4f5074c636404a791c0dfa25c6493a40612a31464fdd725029e5648cfdd6192a2a560707083a74649074e93e0648c979ed464043aa029d4bbf41ed924ac913b88512264a8cde0e72b3249147c6c53864c1cfd4e856e4a9a95236b259a1237ec044c9fa1ae0f2b4aabe1aa1)))
(br 87
(br 98
(k 8 15 0xa712b27b3f3692109f913332f907354ea7c90a3648c4b99a939fc349097a48453a468dce49c97b257c89f0e6c946ceb125a5a4e1a46486c9453a4a24d732172899a2c2353e729cc2ab214e60a45d21272f93967a0e590d2e1a9338c1c23686c950129d1646d0d1ee9b0cd86939336368b298891f27112541dca8711b7cb352624f0d2328693388cf44ebdccd41ab4529ee096a7a81359cc1c4da9320e0a119aec1452e233d4a82e51b82a4c7ba2282a0e2e0a524cea41a2c4f55d49906951062369320c828834665a4467a839ccda0952249e9320d1a9f90809c9748d90a4e0f3d0834e51a9ec15f241c24e0e24c979690746c8420d1a5584acf42ea5a46c85271972b044651622c9eaf48dbe4f22371146445c5c93b944a5458ba36f943827aae9749eb06324d6233324a80a332713d88a331b4a8953e59af3)
(k 9 15 0x8982a4a141839764229632e50175272b4a92572bf420c933f52a12afd13e49c962e09347a37257c917252fd08f49c944989347c65caad0812a5fa2761a485251394693b191124860f0d728a322c9f0eaa913b0d1274fca58ba1227ea3929073cc09f394ea8e32494fd41c2464f9fa8e1ae55091b272fd23692a7ca908da2e46419262249a88992a7d470d56b2430486bf4e621a92c1c4ce4ac124a86bf5064351910786b248cb948ca4b015191923284d849284accd218cd15e60d653a2c9b08dbdd334586b06591bdd36530f6136958dbcc49e1a3ac32ccc86c9d2a21aeb4cc23e4b279ea0c8c91b4943d9d70da59011d70d308830ea8f93a8d5abd1254650d419251255ec645492144c359246482aa43f592519e7170519172564c3542044d0636848f312652cad2588851906a51121854a938ca5485a2e8d89ad8622a909512a9294e8b9194649d060ca6d24e8da7e8925d270d22e8d91b2372d86be55acd20a5a895a4ab502f8a69320d1b0515afd4f84ad26ad12641c1424e56fd4a84992e4be322176182cb4519ee25526ad12a82bf5ca46c28e32ad07325e333525e2431979a0ee512b8da0e48c831d6a356c34798f328e7e202a375851d2e0e26c56a549fa8e4725135419e6435174b8a39fa0e26c58a0ca391bf57ab9))
(k 9 15 0x4649fc34950f3369d6a127e3d94a4b9d64251906d98c46060ff3f24e97236eb8691f1279ac4c93c3496a1b1b7cab42070d47dfa25c45cfc80bdc86badaa26b1f7988190d495d64f23c818fd227257b886c6c8490e899ef2575a143cd1b3093f27efd3cc439627ba271b4291b81a2c46df227cff7588f1854aa3206858a19e7019382953599d0cf38c8f38fa269756af45e8d52f4e544890a069d354e5097999ee81af6322c4f740c5287b92ca57e8899ee51d1ca592af48d8a344e4af924a496364962628d133de32e556b045a890a360a20afd8183c8da52cb442ab48dbf5ca464fd27f0d0eb1d7034790d4ba5495895cb60a47c19de73f7ea1aa9085a5c4651b27a1e7e2572721a8cc0d1e49c9fc2c93a07132be9f90e26e6f1b3fb9482a3e868226370546481a4e8dc368e4fceb46c369471927e9387f8dc366a1e4892547b9b486a062627395a36229f6a91f3fc75a9c8f23689a423f5eea913e47a8c4b4e58c92d8690d13f4b4e5b3c65aa485e61e71f7ea5d7ab91054367e7c90d7591f0974fc6447e26f924e3e666335138187fc65d7432264fd164fdee47c89a1a7f75c955a42cff13d15b2589be4484f74fa0640c5f1ee9f72c6447df227f398188ca044cd032503fcd67393a07434fc158205ebde6b1f4949fa4e7584fcf60719019e7e4fc66070509f4ba067586324c4a4ff039fc35aa13f2122c224da5693a27a9f9089f45ccc1ee6613d60a7e42f7044cf5824a49ecae7f038884167f033e43e4529f2958f84a9f2677f89fc0cf93fcac43a3e7f8f93fab49ea424390d3e4fe7fb943dd0a3fc532221ee0b039f8f712d889ff2108139a425f56d4f607056089ac849ac15f29f8d88ca233313e3fc9c4d6227cc6de6c5)))))
(br 105
(br 83
(br 121
(k 8 11 0xad94b951925e2553e12a89294c1959119089f13f310956a8bb4fa95cb1f0f14a9aa255ea172ad13a5ca5297bd64212b4d3542d642f57c9210d592a33470e64650252cbc9791a4eb244be325052f90ae5cb070d54494a0e6ad2e4458c33066ef53b64214d618d55ca244656a4bd72a50d592a3290c1dca30cd50c190bd5f30f1f22ed072955a27b190c19ebe50f10e4d586f16a9254c4a5cf4a38a541e971909d14abb9ebe5ca4c48c89f4bd76a527ac17692f13d5d92f5ca94a48959eb05fb17)
(br 97
(k 9 14 0x13749c888ed609fa4148bbdc7bc3daa670f51ea306569544e1e1fa82a7c6a9fa4b9d660a5427ea3a5dfa44d056ab963e8f10d3564e13b053f4d509ece4fda395e13b3d46486a32d53f45c87d265ab259fb962ea313a54823c5d87bf52a28c5cbf5ca2722748587a543d50d4290f46aa4e56a8a921a50a446aaec0fb3d3d6a21eafd354bee54b84f9929d13112b4d87bd451c3427d1e51bb44f532e5088a329d4f92b43d2a41478c450f54898c3e1a465092330f72b551221a7a9aa9d1da43dea435aa8122e7a92b45dfa3261a4ac3f8df0f6aa55832f28a428c12142e9294bcde910c1216520c1216936b10b5997c3c2a67e878a91827397a2ec94a854a748685664f0d4889d14d4f64f0d64a560a48447e428320686b24215532752a54a1a485f30f7a8b91291eb2f40c0c95a2e244c943e5f0d21e9592b25687cbe1a2b2918ba55fa22e7c81bd2b3f4be1a910274df3d06f7cc164e49d532b10d4a90d549317cc3dab07)
(br 139
(k 9 14 0xb942c447897272a2292ab427d4a2c566fd0d2435624353ec114a13eb3769053b6221caa53ad1117627d4a75c955a13ead103051314f525a9890ab53eed6085d972a5044a94954facc5292ac17e87bc7d0f1055c84cc149559824f5fb5cf4fd609bc7e9273f60a222eb294c17ba7daa6709f5a9761729ea943267a95acc5997229576897e8a51fa76acc225fa4adda294e554e7abb4c84ec6472cf43de5687889295cab9089294e68993d93852cf454e7a8943aedaa233051ab5d24afd06592bb4aea92a2c3435672295765142060a6ace46aaec4352ac93788921a6a8f74e4c939a553f3d608bb04cb95769709f22d9223290b9576a512a4353ec156cbc46672808759f3397288107d72a1daa0fa40b546ab9421daa895c8952d424e77464ded560872a2476a1a2056ab312ac1648b1095609bc434b99f95e9356a8c2c67a0e65cc8458bc55a6a8b91933d0b53567a56c95ca4848d2928ca7472cf60a49460d1456992325cb3f8693912b2b65e82d1458c9492b9452c9595b453990d496c6c120a72b25fb07)
(k 8 14 0x43cbb12a59b244360ee5059b25ea2cdda7e8bb3261a4347ac3c2561a5cc1dcb5910d5c96613d84c1c4596d3f42ec360eb97288f2cd925d9f486a7a7a9667c8bb28d12394729ea82a1ac983aa47c89289d4f6330772844c34b310d8c8fd4360ee55c8f9435195db543e64a1473f1528f7b8f71832151c3052a7ba3e1e23c8c8a9394f992cfc58c3e0e93222788b5304d5222569fa167056a87ea548120ad560c7c3556a1fa952b48135582f733860a54889fa3052a2ec6a9fab316193a7e54e06c182c7c8fa3288884a4a2b622b513a569fac19dbdd1e23ced434fd2941cd327d14aad13d3d45287d59c651e569090fa56c4452967196aad423e0a729da7ea1a22519435aabb20a3d54a5a84ad038fa1e957e88921ef576881a4273568f521e88a336f4e8951da8586888a329d09595bf50d6ab065e9f))))
(br 87
(br 86
(k 8 13 0x394bd08a46caf1721a928bb2948d1edca25c3da3d7a4dc6f20e7b598a52a442d1237892c1c973daf4d72f17a4c8728eeff0ee4ba0ef346859a24b59e6834f8ff0ef272669fa5e7fc1cf64dd2745d07498ff17b1722e9312f25f377f8a524e2f2d0f6773590d0b944a5c44a945d9523b966991ca8d13a468bd4b9ec929e62e60e24ab95491b3cc4fe4e8bc949290ba2c1d7a932ec84394bd27e6e2cc4be1a4be4abd2167f8b31be5ee583827f254494a9f24a2e67e8394abd13e4052143616b39387741c4f926eb17aa50789fd3eb38ba8c2cceb4f87f92185a2f074988bbf50d13f93a2e45dd649485c3492a1a5d83a4d7241c971e31f20eff12e3b89b1cc4b8fbcc7f8738fa7c258671dc734fc2c3cc7f99d122350b83a4d7a95)
(k 9 15 0xff3cc3f53e7fcdc970e52552639593070e54c9177e84967e4962eed294e5799173d43f5258bbb421d1e1dd4625e92c9cf683c34979fe8b91925f251fa92c5d0e4648693a46c5d46e5648809db1725e79a0225e79cb5ea3cc3bc2d0710f1792be4519fe2c5e6163271fe97c1cf620f2708154e5f1949479a0e92c5d0ee50a63b6360db359292722eff79a7d6a41d174d440a0223d1b11f0b45d0792be49a8a30d640c1d2b0d21e4360ef510786a2e41c974abf449c93c944bcbe1aed61a841da2760b1112afd0b528e4b274f84ba65270c9396323261a242c93943950d649fe0e7b0c9394fd434fe5da1e5e2f497cdc12aa4bd50d97852cb4a34345e9924ad4a8f92c9c21ac913a86b965e4e48ca4a86b950e37c1e162d4bd080a1d7a494a15292afd14210eed2d64a8092a9913e202bd23280ad4ae21a92b25014e616a38bacc41dea41d178296a20e2730746c141ec43a360e11a8779bd552598b310d83a4ca30932428d7abcc24e0e0ce8720e938bbf52a21c2262ea312a3690522e871178c82e93e42934e88ba1ca68a6cfcba9386c1c20f254a88736825d0749c848b90749c653af321e4952f8394f1273f273078bbf5ca2031b24e51c944b90f43a2f110e597872a5e2efd21e7ea4a4951972c1c8c9259fa2e485114649ac5d2e11e4a9272583bcd7ab9))
(br 123
(k 9 15 0x12f4fc83d1c9f43c819373553ec111ea39869792f14a4667f254fad44947ac1cd50a50db359287d6aa7d6a40c04ecd61ef56aaa43d5aa9710f45daa9f61a84819175190325526192a940c3552524b3b49a16bd4787aa2e9512a42e2680af52e3f452871a2af47aa4a1da3bc844664b17a2b047aa323f5924bc81a6b115aa744b5190e3115ebc49a892bae12027c94db3f083308e2eb8889ac047593d4044dc967f115eb544460624e559a8d549484a333515240d3f4dc44da2128ccd5117587ecac84a221ce33356490f3f5094648cc95036089ec245153d4b444cd66f114644d6230113f96a33255ea3d3ead04a9031751851a0e95499031aa7ea55863f43d552d517a4950554a07071fa6a85ea0747839390bd929ea7ec3e5e9b080cfd525e841a94898ba8d0e2a50311141d2685af51e16112b19829037a9fb391fa263176ac041fa6ac5cde2f526ad4bae46484aa4aad232a99114666aa4b251e23c8c8bd8388ca4ab512d8c9194250792af51e750fa7a9fb3903ecf6222a68f1db298cb250e25e7e9827f1025c9e24c94f1932f7ea1e2e2f4f51fc226f56494a465255ea3c09525b139fab4a29ea8c8ed989053b4fda4b251e7b20e2f4ed88876a3e4a3d4fd9ca1e163b492ab488a16fd14a4947ea557a1c4951d55b45146406223b490a32f56091f45dfa8110992a2212a56893ad4a592c24989355764a4955b112922d47349e4b199793f16a9fa1ca396b9ba927324a829617ac9e16202829cd191193a8615ac46a68f20a233053d67224e4a8bf190bef5979fa2b4418bf19406229d22292bc53eb3)
(br 127
(k 9 17 0x2942648543aa4f31054f88754b5489879cfc4ca7d079091b41dca44d1b243077cad47ca1a48486a553ec1080aa4809eaf92124e6027ab9444dca9b1da3d498a032d7c91328dca8f1f220258cb4ed3d4405ca9aa2f3d8d88ccd51779845e7b01465aa9f5a8f913d84a26e51623e42033f3e4aee547c6c45dda7a90972bcd76a11925d87b2ee6a324bb8682bbac9924c7b24ebb7284451346d2f9a9d44be1296a2d0f10b89cfc898f130547370c151c9c49e1b075e8d5434a7c848ba26978b150b9412f41d16f59088b11a9586b049495384a4289a021134851263226809539b95c939d8b14044492130a55134585561b2912a97d14444b121b2f9ba024fe272d25f3528a20f458684be6f2daac84eabd4b84bbb460bd44b93f5a93760cb424e837583ec048301a4af3b41baca55e8f51eb0d6487ac850d222909ea86cdd82a324e25f31534da4251975830921464ea975e8f5435921dc1de9b0d60a549f8837589dbcd2f4b90d60ac53ead1274b5aa41dea82878a4f350a3a95472d5e8978a32a5ab2d0bb415aa97c9d07868f5414978a527ed589cdd2721a82c1dca394bd10d2f4e5279174d2a644517310a92f50d8894721b01236e56a91b4452179cfc82a1a485cb07096b562e354f554a1a12f96a957a2374d22f3120a7a8f60f497d74a9449172fcfc45e0a8693990c1dcaa30e54d8e51e6f512f8692d4351298b55523cc8b9cad552aed0e25b17083c85164852a41c96b55530527e41cf315253d0745ab642f5097a955a444f39a856cb496c4493c05aabd10535602355765554d155979194b5ab3b2664be5a90a2d5b0d113568ad968d5808d541e0a2b50725ad5869390e22e8ada3eeb19e9b0729af325a41d16ad90b952eb9)
(br 131
(k 8 13 0x499e60937c9cb4d1e73d50ad4bd05eb9449e170d51ab4438a3a1e5e828bd43479a5e85b9546b9272569ca49d921392a67e81d1d0e0de730fd9c8e59fa1c7292f7a8f9928952e525828bd21c810aec90ad0da95649be1b2785acc3e56a5353d508fd4147a9fb0312a82a1f0d146bd5cb0c3f4d520a7aa1a7ec2d6645cf508d859270d5691709fb550e72c2c94a1a90897c34ea3c4d523d0645c1a632d52170d4aab57a2a47a9fa86a85863d505252fd2428b903485ea0812568a82c5dfb3925e2f52125e37c36163f4a2c362ead22e126a09418f8a997c85eaf30a0c85e60be86c9c24c5f9fc86163f50d4142b68b218b8b6a73050bd2b68b214645886f0be5d43919485030d97b957297)
(k 9 15 0x17a52a249517a4a96a7105dc94957687127a955aa6440a1a49d3a78838af480a32b52b8a5274b53f90d20a76ce4fd49616a310d2244347348913255e9054e96a12f46e7b053f44099285c352ac109e902b5274998084e9fc51c4ec467a7913d5a9475ea1cb138905434233474394a4c9632523e3f94940525162775d91ba3cf4fa17a52a373d4bc1bd321772560c145ea1ca3448ae91b9e901465255ed1d2ad51da868e524aed4c878bb44654a7cad5e62ecb37e892a5a3cc59c067ab56aa84324c1768bd9a96a728eb0e6c1928f1355314349fc94a3cdc3053a46cfd869aa05b41a95e34f1824b42b8c141bf61a6a87e9aa92a95e33b10d41a02304a592c9c9e9ca86906354f192bad464fc6aacceb25c4dd4a25a86a367392b05624f50146452982599d725182fd09cc65da7ea748c91b3bc348c9fa868b32964af13552aad0875d8f328f1b25e8f5a879255821aa87254354fa7688f3cd1b4a91b1ea4dcdc969da8f3565eb52ec798e53f48cbb636869aab15084489b60cdc869aa43486a759224c8f274939eceb5a9253f49d22f0d60a5446d0d356623d9d62750d60ac55b0f))))))
(br 97
(br 83
(br 131
(br 129
(k 8 12 0xb93b47e89186a74bd13a4f448aab2f7e8c127448d15da4c491c35190ce4651148d159a6512243d31768b9285fa4bccd07397a8f0f19a9109e9f86a1488a1e44522648c92ab0f0971e4b298c45da22f4521f297e865234a10cd32955334de50a44469429f07313e5e28e7ec927ea98274c64f07673978326eb29a3c3e1a951114889799c8492f88a444ea7e7a10a51ca49f43c879922448519309accbe1ac50a913e5e54e4245c46c844be430f3382748527c343e53a274a3ce4e71f45c9789d3c91b214f8950cea928d92f5)
(k 9 16 0x7ac85050c590b347ea1a509f247d1966a445492919b254884ab34a964a8c3162e4bc82895949be561177ea54c548845dea62a0466acca96489d2f45192b1253dcfe7ac521a8ca4acd13f12b2b9490d918953d44ac962efd02545d37a7454a35ea234c962844c94c52559b21b1abc435227990d4e4f39796b2cc7c8c5256460e2c594a0a3cc86b265f7b21a3364a4a448c352a4652113af949494c358b635789535412b2576857c960b2b09d62c8413e9d9e84ecf5aa18a6acf49ca760af910a4e857c16563048f4bd22274c513a60a55924bc50d83054fc34e60cd7c81dd23b19be1a913cc314cd9084cb14478de9586b25472705099232a549d192cd2f6922c6354fd4152554a44464b1c94ce9f19a54b267e11a4ebd4c518a7a89d82a7c4ea0ac990bdc0f590d0549b58596921eb214a6b36b9f827a0c7aa4a67a99254c5491eb214a4495521fa76ca5191ee214f21aa8966c957a2f4cd3d642335f2670d50d597c3632292fd3b50d948634a4f590a5c2f437a5496afbd8cd232335f24a5da3e5217a9314852986a5c4392937abec6162a91ea7e854ea325444acca5da9512acd09d7a99b2119a1534ec85eaf925229aacc24af97c34e70f1525153f0cb0942887af52145d8a17b112321533f88cf488bddaa5152524a43c914ac459a51c54cac2867e9116251d2b0f0919fc5c4ae4219a911228d9fc461a10f94d242565233632254bd2a454b364b3f12a0f295888cd92cac244a92167e93895214b187c35da0c127437a461b2713b212421824ea870d93a7c23cb99f8b99088f8bce44fe4a5099a5153f76cae0aeb))
(br 135
(k 9 16 0xed13f9c83052b49948d55544a52f9faf4aa92b0309594b9662fd1ca1024250a4ab544aa5f115e9da13f898f24aa5c2149d898f24acc5fb3517a1fa66aa4bd396623944aaf5823b42152abd22ecd75c942549d3cce23353217a4fa06fd3950d42898af41028597bf43b52a5e9caf34b894a62e57c8254b97ea1a1fe4b3f25f033d84a52afd013cca855ec941f45e9948510364a565f0d10d94a621da8592b95829b09acbdfa72839cbc4e8cecd6a872a4a86cbc869255e9ca4a47f4a901335ab4d0957e82ecbdca6acc4f63347699b1122266b55d60e527686a6a727329a9ab35f21aa485cab90ed728559e57b251214c65f0d1aa7e8c986a55832b09899622669da3042e6423e662f372895394535ca4aa5ec1868c13244be1ae513e525ca5489f2a50a4abb423ce63394120c39aac45dee654284786f60cdcb9176ab3caf41e51ecd9289ac042766a8ba22335f22f49aa7489be5cb311099aa5f0d0fa174958697a2a49566c95aa8917a3c4bb4a67e758478f6cd26a06699e6a971ee7e0873dd8e9a52e62bd8884fbb4276860f33578af427662e579894a1417b2f4292912e57cbd2b0d1295e842cbe1ae56090d2f48517a72a744e9124b9832f27e1824d57a8527e9d72c4c72838a24399eca5bad3a1533d96d8203d4ecd48ba5e1ec34e54ba5411e3d8e3354e87b26a9713a33a257acd6ac64448950fae5478f653582131b5a751709d4aa26f96a8970f74089d215524a9ec60c5dfa4d4f94c445d4d9aa634b13e729317ca2e3e4c190cdde612186a6478a1a434b93dbf48692ed5095435426ad342a5e28684ccd4436eaae9753a02ed753a952baa96acc44090d4a90d27486a547210d37a54816ab065ef5)
(br 123
(k 9 14 0x24b3f1fab32230324a7ec5c3566a354fd8b9370c18bd0c495358b878c966e678888bbf44aa0a7ab044462ed5b8a7c3d4989731113f91c15520ed8f9942755e7b2be670e690a228ccbd664448cc14ed3d51f20a19d8a2d7217acbe062744c8eb51b14cd102d50b94b966fd8b8829ea992223ae2ed509d59bf4829ea76b053f390652760a47d177a8951128c93b052068b9394abd4c55189d2324ab343e91a2567a4eb16220659e93a953b4f56092345cb322ef57eb248f866d4e5e16654a749aa4ac54c8c524abd5182cd3b35167177e825e5e91af44d66291c5dab012324944ebf49f912d52bf29898c12e417a76ca582415297e90127b056a9ee3e2735313d495827e9ab3f1fa4d5aa13c5ea7caf60d0c4945c9aa5f9fa8e2e3d4a293d194d5a8c14a69fa25dab014846a95927a811029e9eb514b93d35512494f51033d60c5c94972324b927a8160c665ee5)
(br 139
(k 9 16 0x7299a7f2ec1e4e55eabc66bac047975f2e59e8e5868eb6685d90d3349d649ca8920657acc8093d05dacc35ca9797a649a8cd44a024344492f35205ca3d4e512a2753d435ca89648cd19a5eaed0118a2259ac90fe2f67e2f5d664b964a3e5050ee8cb344f4fa4e91ae59ca8c44864a8e7a4d49aaf44d61a92b3451b15e223244a7d0113a19c9d9eb149a88f9eb342767b05818a312b4ec14bd048a551ecd75c4424a7599492b252a1928f1930d2724f9929d829ea2328112f2e88128697974fb3d1464a457c9e8697c35ca51428dd61944795e8393832a05772513d5163224c3c9468192b957ac112f5e99a3067225cf1a584697abb176cd08121d124c91a232954152e2048d51b967e20a9f4fc2367ea324a9e89d3366a09d46a7c81254cd88a3dd608d3fa8c0a1b0be67a14361868732864a8f0ee3393d147613fc8c27ce54067a146a1928a3050d867a8f4be1a8107f5983965e65285124bd2f3593b543d6424e4235ca5ec85761ea7f1ca5eabcb30408ba9d7a91972a5c465ca7ab069615f251f2c504b9f33d4e982d515d4f58217b250ba1e46540cf5f2e593bcc8193f5189d12a4e9fc4c91e4f4f533c0c5e99a3cd2a9f879a54cdb1abd6612f2566b492970112a80a1a7715e9f89ac4c5cc14cb6119a6a879abd2a404f34e87d2549d72cf47997627e20697294d5caf54b905355492e49e992292a2cbc9532c34f51465d97a4ac9582fd)
(k 9 15 0x1948f1467ea744153a669255e87cbcd8a40494bcd2a4f52512afd18a4abcdcb090cd598f34957a305cb190ca8288f598cd12b05448957c8a1a5582194a325c329ec7292a254cb2912a4d545328cd2567b237e87b2ccc10f651866b250139532609dd191762cc669dd922ce0219299305ca8997c342ec5e99aeb8884cacc2e5ca977e8f53b495172e522225cbb94af5823ac6ac9c7e9fcaf1d6256fd57a0c13b276a92740dfb0113a40cfe13aa957b2417b2941482bb58220335207297e90520a4167a7f25ceb6ab94f64245350264b95210fda4a56324bb908af102a8a5dcb4b05cd45453c949514b97287ab94a8992410f65992f494e87e99a729cc7a9ca7ea044482269ae5809ea9d4c84a52afd1fae5173051921f5caf560c0e5e2cce53e4355663057a415ca13b057c9cc7e9356697a355f252c4be128093d0ba8982d446aa7ef972a5c2029d335664ac9ac057a7c9054650172abc7e9f24941e64b093f57a194c91fab91fa3eb0484a024be32bd72aec888b33e59a4249ac44f96a901465caeb1ea728a6bd5051ea82bb582176728e51caf54b983477ec0d1e0c17ea42bb0d52f4fd808ed27ad5242a2a7ae58cc9de71f)))))
(br 123
(br 89
(k 9 16 0x950c54889564a027f12280abc334ed5092a5255e244970a4b34ed5092a25522335052729fbb52e4f192af0bd928732760a27f19495da9f38c1c1ca972463e29292a031f04fd864e47ea61227f25c50a4a9f9f917a7dfca63944a92273202811cab91013952e1d4fe4fa765e2bc57c04c917a4d8952767a9f092c9cfee58d84bcfc578a14f993498391b2ac25480a863e73152489014e9014a9fc40636489014e89d50abcf62449f8b9a7aa43967e2e4e54065e971721eb392a53a7f07d5c97a24f073d53a9f33bf43c56a3947abc49e314e61ea8091f72bf48fc1c3d67213af5728c5204584be9d80cbd2e12ec50ab3c67a96ad4414e522e88a373d2260217c7346c9e9131141d8a237357aa753e274648a4cb43dcf602b512f4f992f513ae512a4e5014ebf55e990b5768958283e91f4bd3b397a82e52a4ec14fd082ce57292bb42564a6489520a9d9cbd4fe24c9917a910f59ca555e49c4f04aa4d3b0511747d1b3691b4bd1f4ebd424d174abf444572485ea92bb4244952264abd4f89bc848cca49bc943f8e71f25292a0a8c94c17cb99f8fe4653e6715e7b1324492a2649520a8ca5cca25d732f1261d5254a8c924ced4fc6dcac1)
(br 92
(k 9 13 0x2fa152b171ea2262e283390f57e9ab0f9faa441dea6a90509d3b60ef53567280c0c8c93f928891fa92c1e1e80af41366d13a5497dfa27e9b6a88914f8ba06153412f67e5f51b941eb0f1826a9fa51c5d2a28c82a02d5819234fd053d44fe0a7a9daa30929eb0f9fbf496a0a11b3f7a887cfdfad5548759829320a4c5fa9d1fa4fdaa1fb3f60a6c81881c6d17b687d1ea632a495a0a8dca7f06aaa47ec5c414f597c0e723f447e2ed58083d5aaa90d57a8a7b54f57ec5c255fa6aaf61e0fb412428b87d2825d232ed2f4bf2f0fa76b048b832cb60ad523e14cde065a7ca496c4d1747ea21064dcb61e4fc96c3d1f48c9ca5b172fbf5ca9720a3169a416da7697a1ca6d22e9726c96a3e9291747d2ef517b077e8464fd3e93f13a5ec860e4494c7a89ccfe3213b2183843a749527e4fe32839f47218a465ca7d0de9d236eda091941d7a5f518e52f4fd206f51127e9eb170e5379270509b98a0eb692d5ec45aa0fd8bc952146492a0e494b525498a35368c84ac944ece5ea4f13a3d519445053f52a4151b6d09d829212429d7a9ca76d05829f)
(k 9 14 0xc14e9570f25e9aa8e13e1e12e32ce4495e30f9faa42a673030851fe362475f4fd460fe2752eb110f4baa5fa07d3fc8d82e5078a148db555246d075a876a1455ad5829f092a36b54c9fa6a8ed1ea829daa30f587b5418e1e4f880abe464bbf44960e24a3292b2919217cce4ba744faadfa44c7ea0aa39d4829497ea4a911077ea4a7a8f54bc3c82a7dab3f5487a97c9f20a4bc5793f1b7aa641e2a92f95ea305f11b4092a51abe460754aca49d2052efd135549020829fa7a9d4be41aa52e1fa814fb562e0ed3d5472f0f644939325012f93f1b1297ac1c25dea82a02d581a844c880c452e10141d2e812752a25e0624a872029728dca13a51a229722220643074f8649238092f030d51358fa6f114b892c4488b5444a8e7e9f24627d0f8d89912a44a8e4ae55589f1ec325074f84e91b3972a8d5e4444ba02d51d63c4be2032f17d2ea30e5404f6404e551abc46525888f1445464443e8be45d113ba5c9289aa5a9788a25aa444234f188cf52583a7d7ac5)))
(br 87
(br 98
(k 8 13 0x12ebd01930d489dcf626a9f4490112b397c86b122770e5928a19cbe47288d9cbac4899272a262ea313f43894a6af98783952584cfc40440c948ca0292a1d224053a4052ab30a34494d4f5424053a28a8dd650127b6f4abe64e3c44a8a612b1144cfc1e2794885d3353a4aacc4953d40be62ef309d4a84f5424492af93995b1125090d48c94f6284892444891a44a7c4952246af449d21434e6955186f19b0b24c499054f8ac926734acac3c68a9cc5c2756619b2b43d2a0e678a340e71f409263c4de9d4fc849c9393684b8da819e895669451e73d12e37ce53af91e2bd192878468df4d12345268649ac9329a90c2e7e3250f94c34e307)
(br 80
(k 9 13 0xf924a8092f10f1b8291b7a99a9927e3e636f327e1ec1cd2a26b1b66acd0e0ea829ea3cd2b3f4bbf47c89f4c90d3e50e1eaf31eafd4bc3c414ed12a4bbf53e0ce9192e335053dbf55227b0111996bcd0520278b34828788ca870ca81669354a50b12979a368095d2afd5989d11b2730196885cae4ab57c8990ae5dc6c4a93f2cd9b250b34e92f48d35668b325d2afd86c9c7c8cd4092a3acf91397c9d695112cd9292d12a46c149ea5af511b4ac342ee1acd4c8494cd9ca0281272955188ccb478b344d53d8d823e969fa065af57987719a8f12a56e6a971020ca87669354aacc4151a24a816694646ca34ac8dfb1712a8c9da56c3b4cda2d248ba5647d0b45e92957e9174650b2c693949256371f8287ece47e8959f864d6c958dca5ea3d47ca56174819ead48b952fd152ed10b598818b87b54b364a2449fa4e66b248492ba28c94ae7e4ae4e6b12b9f838d64a993c2e1b07)
(k 9 14 0x244990bd395124a8774c8cd47cdc394bd488b1a36f34a8b52f4cd0ca5aa551e04d929ea80ad5328709d809ea7e87ea5472cbd820fd4a99a574bd1e79a5c9289516a4ea64fd978a92449d25421a7e9fc934ab043d4952b8f52d49549a66363f4f52030524a46d25325ea4f602b525680af4245018d9fa414fd9ca542d60264b351e23292919494f2bd2022664ab51321753af517a2744ec6dea0cb6346dfa9524a4ab35e71710d7e882a258243492a1a654c90d5492f39421a7140637053f53a0ae3965aa6a644993b19026cf5321e53b015a8609e7191fa60c3501079488891947149c957a49501224b52a4405e69d66880dac80a571b2361bd3a2f4cd4092546492bf4baf3093414e59e9fa86a64829197297a4a51b7e89386b04869050f979a0279202b59e884a0a86d5656414fd127251357ea4b0d3288299a92a4e328f4ac9c828bd20a9d336321d466a264a275ea03a994a68707ea05823ac8bd8d1e832364e9bc4f53927265b18fd33656734a92509537c348299a1be1a4a5ea182669bd2b3f8590d3d41e6a7251255e9c495a729520a20b3786a4a4fd374ad394abad2707)))
(br 131
(br 75
(k 9 16 0x10b47d2143c8f838ac68f030b21d4913284265ed541448b3512354938b528ecd9f99c8299a9d304fa19a6aa0a8908f488c13553f0d9b905434eb41809f0d3aa0a9d1054eb549e9da82ad48f88f1be4e28e753cc86a467ecd3892349c90a2e79cfc7590d3044649e4fb548f81d1c3f47ed250d93c2c4e8cd1e64fa74e21fa7a903a2dcd6b58d53478aabf58220c7cbcc9f8f993a7dab1f4aacc3e466c648c9f33d6a887c0d19768d506ac9e92b345ca4c0dfa1f3278288bcfc2766294a6f037a894bb4f5414792064fd039c9e63f4f587a75094a9292450f1294be1e9d10a4ac261aa123284894cfe1a1f20de715999e720e2b34892128e8fa547ca0a86c9c465028882cc9e7190893828d54a9473f4f8952d61ec5054a067a9fa8299e7245c4be7e9cc647ea1a5050d82c9c24d8a13b0537c847aa0a1e5aa3b4fd60c7d3e3b44ebd5e6354f50a9a7ebd12a6ac0e52fd18aa9a5e1625d52b29a3c361eb9)
(k 9 13 0xbd1f25e905335671b21e24e2e86882a7486c6c86c3df24ac23f0595c9d0f5c84ab343a9053b5231f1f285c9d66731622c4cd292399d44e99a67119668cda2a444459a1ccea1cc7e9e52295598950d5a6945669da4a5099ead5422843d4fd8fcbc428957e9da28f297aac573031da82a2e3b606868ed4150d29a435054ea55722d486905127255a9113b51f48a5482a1a9d2224649fc463ecd59bac6692a1daa39d491818c92461a13a86a85f21e4f35ea8c25522414d53c56a232d51ab0511e42bb50d509051c4d53057216650d241ad8a50887599c423c9d5a849a748f0f2d559a544e8f53f4ed3cae6062d4608929e57a1e53a3ad6ab313a4f5255e91b5ab1424aed3f65e24a8dad67a1531b82a8440c819e68e13975c1526b93396d3e49ec0c979255154d90a0a9ecac7e9aa82897a0a425059e9db2b5aa844aa7a3b63e1aa76a1b477585a8f3472366aa1a8fa56063550520a7e89d86c2e4eb313a4a92120b1b43ca3c0c97a0b2727811b0d3f5829514d5a8f3212bea9a3e75a4f05958f524f0509595a0682bb682b9399214bd1b17a86c9c4853a86cfc8293a7689d3f4ed24abd3c890a1b270a094e4e1f5533f37ae5469f))
(br 135
(k 9 15 0xc509d23582b9017e5e76ad47cb55424c4f319c729fa42cbb97a3c449d6d51aa729ea235fa495dac15c9e426485548f95a87e91f6aaa4969dab55089b0715da2440a6af962879a4a7ea229b0d58c8b5395373107f2edaa895ca1c51d17398b916c5c9fc5a8d55ccc4da10a6aaf47f448f509d7abccd57c8b97583fa4e8b9253d492bf50da3ae582951ca39562548a1a8ef94fc4f4e89512ab12a5fa39481255823d48c99a7683e4a927e5b377abcc4289b1944ec366a13b4f4a8f1435eafd20225aa6a06323f50d12af554b55423d50d19a12aab4e89d19d7a27e5b1108caad2a97b558a0654e921338f2bd4b45a9034fd2aed0958888fa76324d5da485ea09d2f6aa2269b213d413e8f1972bcc1370309d4daf50a03ccc52d5ed541e57a226a925e89af53b35329310ae3fcd412d1e3d9274a4a612c83328819ed369d4a9670f24a97c94a6a3292d0cb3512b2929d3c98865948589b65a9b729391518ba3f3504ecbd3e8b84dd65cb2d7abf47a8ce464f5969ca2ec86a3213e531edeb3f28e4999ca78a3cbe32e54390d464f508998a528cb952a4051111796bd44a9ca5357b193cb544856a354b54f83e93c3e9e45a975ca3d498a52fd28f0d4ab057297)
(k 9 15 0x3ead4464e244a741aa7d5a97a4bd1b3cc39a3d3a4106aa5d7a25a4b53f46e7a713d458ceb46cce479aa7d222bd5aa1c223050adcd636f54e88c83e9ce4aeb2029e9eb1b40d6a4f5111014648dbd53b356a9350d588cf44f5ab191d62d47d39c957a7904f63686b04d511f95a328f7592713d3d68f1b3987aa1a7eb043cb54fe0714e8f2d51ea5ea1a7eb052e9505dc6e0a40c4150a415771b7a92d24a494da8f0bb92a7a968f19abcc9ec6d6a25c25d2ab37e92d2544bcf4598794bcd40eb5acf4f24ad1daaa11fa2548d6091b1fa8710d3f58252d0347a54969fa92a8e8e125519e64b50d60b944b5259f90d4b582f523292a1a4be5ad512a958accfdeafd4082349db0c145dc943944bc16722d4bd92a8c2c3054e9054688d86b041829525ae5496964ae0afd498792d5251394e8975ea8c4e97af31662f4954bbf4368fd2f4f21e52ad59a8d51ab4f12d3e91a4153b1912a8287d1b48d6adb4498fe5d852e6ab5414a8b55d72b0ce819d65183cb552ebd88ae41ab274b4e508e3bc6d7626496c442ee5ad54b879c9d030ce354ff1b59819e4e81b54f317a5ac6c49a8c5ea1abb7c89aa4abd17b1b12e2257625d669907f2ed024953d88bcc14d3d4bd02234a88be9788b543543b8bf114ba8e7ec5))))))
(br 93
(br 121
(br 127
(k 8 14 0x4fc8992ead08d4bae4569eaa70a7cb52189a02334ed3d54214a9abb490bd572234d5538c50b97699a62a344f54ed540c5c6a9ea1b58a465da27a5cb5429632ed26a28e5a9eb149691b9ebd62e3b43054e23572f590a7c809aa2e4ad7691722ea32c513043a35722254f217aaa411317479014b8464d68ba7d8a28b19085988a4cbe32ed23284a2e1f6433d0d5408ad243194284fc64f244cd54ebd1135c9135689f28e8727a968a129e631709745e5b137a84488d7aa9cb90adc5d674392e2831753ab6424f425ce2ad0871c512c5056d353d93a9e12e5)
(br 139
(k 9 14 0x116b90969c56a0f2bd2d51e0f2bd1eab58d8b516b25788811f4872024490ea56a8f53f4ed1ca7e9da9e9eb1b1da7ea4af1508d53c46ac9c4686f295aa25b4f78a8c409aa4947178a1d8a314d53d446489929f47aa34928a525cb38c9eaed1127abf5729f0ed3c8ed29562525014d452c959a12e469dc0ee8d908f538837942f925ea592974369f244891528f947a1c929f2cd568f949480a4a4a51b9e9e446cf156a1c24af152b343e492af4f224c8d3c59a53628629c45e9da629eb491e22b4a5328650ca8f97c945484961665528f11414be4a65568891c452974ad62a1c4b492cf58a11f255e9e44054a568ad1f2a5286365252578b35663f423cea32bb4ad1fa629ea8d5cabc97a7a4be8a1cb139c811af5396822be7b5b4be424e44d5257ea72a31ca465da224f992846d15eb21b18af17a7a9e27288b395fa8905d21d163c95eb30204bd78abce59788b395aaa5081948f590b06964847a9e4af1aa354f53f5127ca1e1e2ccf91ca7a8ed9a8b32964ab913172a6a39452abe7b2909f60859abc3cb049292890d0ea231472a3462912bd7cd145182b66b01494f51667a9f33da893127af9728fd1473d60b564ea7)
(k 8 13 0xa09525ec9535050b35674924a66be4485721f2cd808c521d212c692294f92ce4b0b14a5e8a56694e334e550821e4ab32f443b955a1664957a791ca2b5f259a1c59b358b090b9909cb191568087a9ca7140472ae52e173212c4598ad315f2cd938e51ca7cb149f9ca405f2ad14a6299a2167cc9c96b3438d5232bd226fd0bd9784b912bd24eb36a88717a794fcd449e26f91aa97812df32789b947c95a3c5455e9ea465cb2153c7c538c51aa7e9dab943853cc42b47aae50f3f5481e2879f8874584f1e294c4d2ead09727deab91ea305daa79089731418256d0e424c5e225c896aa9d7a2846aa2622697aa94ead08727c56a9e6ac515a4854e8d8a76abd5f30f)))
(k 9 14 0x97a4617a42606ab48d4f1f0c52848885ea9daa894648494e47ab556132609ab4323d3e0d55ca7e5f0f15a354f22227d16a714345297a2f47d5ac9416a3cc94fa2943ccac3caf5120bd928bd9e9e4b138b541268f92a845aa0a2ce4a3b449692a09f489518e52948d6090550428ec64352d59c6459cadaab94f8b317a24d8a11a935cb048f1255988f4192523d26ad5789f54c88c0cb318211b050b5a2566cd6a85eb0482b553e6711a2cdaa2a646c4459c9410d334ab3f599cad5439032cd3e8f11e11b110f3253567e11b190ee8cc9423632d537a8d4f1709f5c84fc145ea8d4e08d39446a7e0ab913d8ba32a312d6695227a4f5f31772ab672434cd0a2a350ebd21a13f1782ae445d0651a9e220713197a72a5c38852e5b1741a1c8286743893a2ebd51b1428d3e28e222c493a8e1a25c93a669f82ae43348f399234190d48c4f48a3950f1751a9daa0ad4392e630876289f5c9114d89721d5b33059e02ad4392f232228c96791a8e5eff))
(br 87
(k 9 15 0x8c92b053b48c8938b9fee50ff27c934ac3412b17498b5394ed4353eb312645d3e27c8389ca4c9ca0e2e27dee8d82824e2f2d03dd1746a4e57055a893434b320e20e2e9f7694b3b50d1566d10641d2651a044353e9572ae422ca3468a73dcf611786a0d3e20f3b3fc496ba5867239525434868f992a3e971749ab44bdee4956a465ca113197689d117828a992bb4849078ca4ae5509172332112f5990724c1d65e8754887897c860ef14f8f127278acca9152930891c5e29f8bc955ac91ee879170f138a4e0e20c92a1a93608ff395015190d1253262ea307bc951224c9f4a89f2971786b056604a6767b869ca1ec9f24e4b0713683a8d7222e83052cbe12b312583a4c45e4a4d52524a9354c6c41d17419073d87ba0f1145d26b913b83a2f0d25e90a5a4ed2345e1af108b21ca614e8d5188d3e44b6869f418958a396c451b21a46e7a41eab2149bfd5abd072cbcff3d8a9a5e8759886bc553252868ff90a0a8d21a395fe7b4987f84b94e5e7b9ec7892f3fc8b9e28b298ff45d06434f111932cbd668711b7f93946c86c1e2e935689b9ee9b1fe5316b8ba0c2991741a94879fe9b9eeab1fe434ff8384f12a82ce62e936085e9cb234bc4665e395573903dc865f0714e8391b41d7a13dca2468da5e61242f13bbfc86a0e2f64a43492bc55a3c5920de29d0e49d2dca122a51e2871f2931e28d9cc5d46c5)
(k 9 15 0xed609aa9f04eb1492bb5821196699daaab0959228f92a2249476ce43b6726f6092b0de3067a66ce5aa11e7d4f5051e24a8955a8f151ab423e5e244a392892a4636ed0a3c94ee095494aea356af476a1a2f441ab42257a7917a1cd5a9592829e7a9d14e4ad72b52324961a29e7a9582b0482a5a4ae1a2329d2572d082d1d2b3d12b4ac358203cc968ef91463cc344a94649440e8f3d3cc457ad54fc5c3563e3542c4cacd1da66a0ac9478d533466b249ca5c589aaa73787f129282f192941a29ab1f2425695351c88ab488a4a82a459a354ad5e99223cd572cbd0e304d51626acec72952354ce4b9bc7f0869e5051aa4a95a72ac5823b50564a3d265351128f05434379ca0e640a556a6a895037a567b054e95a04acfe97112971729693895378a8922953ccec1e64b478692517286a4b052d5dac10f14a827a3c673e91b0a39c4594abc55a54ca3a7b1b8291b7293946c8dc6425636255e32576b240798fd149f89723e796acf6222e6422634725693cee1a0796a93d2792af53f070ad20ac13f8c144489a228d90539525609fc46e6a88c7c0912bb3622336368f5591f192414ed608b1569fc325da12b116684e5dac923292b34d2415628f8b8c52949911f2b146404e54c8909955a23280a3c1962280ab59a41ce5237012b57a2844054a1cd2a8f1ca629da4057aa31da9908b3291e48484a3280cd4e6ad64a1e5e2d483a7a95097ad51e7d2b48288f28e32e51398da4228e32ed25e8b917568478819ea544ae322567a9d829057289ec152576b04808ab9293523e97a373d1572588af53ef7)))))))
(br 98
(br 115
(br 131
(br 97
(k 9 13 0x26c278de0e26f78892bc5e60f13b8de404beb52de668b09521a9d478cd4354e19d36242b52f5170f27e8e8a2c544068b1d2b30d9784a93ab321e37a4c2749e1ae7e5561ea70a7669154352a1e48ea1a9d2785ea74ce8f958b723a164f39ead41272b9ea024f6264aacd16254792568b06b1e5661e572674dc0c28447a757222d1f2427ca1c476062829cc1466c75f28f5a847be44751f0311e8b5bc6c086a0a9547a757223c8aa3a2559249c5c8a81c67a818ec0d6a27a51e3b030cd8e93f82c356e10a4fd230d27a43c12d1b1d90a04429224b8cd4f5053c90d4153a95037c3e424b91d43d3abd538992544bcbc4e89d9f9bc274973890d4cc7c8e8da4552a4749186a3d66eb080be6661257ccccf60e235cccf34589eccd0f0f99ea0b3911248942459054792b1504ebe41c5268b9e849974ac9ae1a1ad7af1092a3d024592acd958911f2a123c47a54165f24aa4e361259ea3ab322a828f3102c99e8818ec5c29d1a4a93b2106b8ea2a78af49595982a528e871a3c35d6af)
(br 89
(k 9 14 0x9578a1de64f03567af38a892bcde26f24223e264849d936254b94050f3f85a5c476422b4a5a9de20b529d25a5c8490a0b3914e2056a4051692c5424b3f3593d4348695b254990d2f53d53bc6561199e82567f3d92bc44bd25a5a761e4951165664b4b95c55e6435254550523a92d2c92c8616af2322771912f114867a3562a2e63a1267b26c898869e49d25e9e6b4ca2e0e69d9ac7b53931445152424a5264fa773d13e4789b4b9132e49f1d5a829d1397a9e4f0954069626cd6a39266f25e89a8e2454e8f45c0c24e3a4851da09393c44990f4b92845dbc870e54868e9712a484e54c8e54b93e5e09d909453c4f2770ea408a2b950d48532971ca16a9529e7a1cb4b92a1a878f90d2573d484132e54b8e54e9834b22a16345c54978b85ec551d81899275ca2f51d23a72a76432f12a4c90509592cf4499331d5a86aa1a6123a86c0c4952b4abc51640cf14ecfcde4949cc54648bb3d272a2897a8c744e63292a0a1e664cf62a6d22a4e88abccc99ea548ca4a4f62a28a798eb948f894a76915389122c978ba4b0d4788922c204798aa3294a422063aa70818ead490a0a5862a12640a9d378e9515161a1ac4e5724aa4c8e9e6a79ec5c4bd59a2a421bc1e5aa86a4c6aa1c3ca3e962067223cd51aabd4362a256952b50d78c955eeb)
(k 9 13 0x23af94861e8b099cac49666f939516f312b16a53c842d4a78ec4d264cc5156a474f30144c6691d4f62639521335135a839cad133ca9d16116cd21e790f222d9ab54dc0c26e4a43e2614a3f9648e93b0f5393d0f23351715126126815a9212429ea054f1d819310ef2123a9083ccaef22428520a914093d54c7945a9c4fe0aa9c961a2449726653a74274d69b28278913484ca29cf28b5e91547447c948e91527f1911f259e9e49988f275164f51d23a9d3992513b3335cbc21a8ea15264d94126f1d0f30d4c8a70bb414cd3b2172bac459253990d1732121a953948292a72a42b510d82a422b4d68b4988a94ee51020e538a04d58aa2c5388ba428b394484f6bd9994c102a110264a6e4a2062e3942f4e5484be202bd2b4d68b9998c9288f8a8828c99e93d8ea04958b84551a4967a950a746a2e422568e95b1714b3c95351de3258691521a8acac86c951d10d2e5122e52a29d1a4ec85ca93758f13551d13725053c5423ca78a9e57a14b3366678c941c68a2668d9492578c552b2b075cf502494f112946c552a335254743c97a23d9a02fd2ce34546c54466661c48f3562b3d45c5c8e87314b9ebc64af911e4e91945456c950e4f4a2c44a5c95154ab95e6af)))
(br 137
(br 89
(k 9 14 0xf90ad78c9c56937609ab0310e4d91115a79cb52578bdc5589d26c8b6a8f940cf74c89b5b89d264872ac969e28a9393c5ee8b79b1c2dd2e116b713af36384753a45b56066f1825696e2027cce486c464e2dc5b2ac891153c5aa1e5329b6387b0814ba96ab08eadc999c9397985acd6222e44cb1cf192a6dee0992ae862ad0d3c50ead056be50ec1354378455372d2b53d43bcdd71f1f21329b0529326f8aa2d8e19c30502949aa870d58aa2c7c93256a5dd6252eb1ac4e8ce7b13a264c3338f29b09b2b65213256da61a1bdaa8b116a781cbc3e582888ad2df053e67215aab1059ca230b9390d09614b25354b6859bc938e53062a4065a7d0f3a7a169593699052cb4296333985a2d8e3ccad4942790142c4fae92f4b8d5495e32d182378ad354c13e905105a1c3532264c113580ab56a2832b4641d56aad92c9c4c94b7992b6a93d92c543e95d4b656304918c8a59e872a6b011ca34982f956ce5d653c6a9bc4b93a9b094a5e8b6a93560dbc959394d85b52c9b4c87293b116196a4bc78ce4a5c4426d2baeb5517471321334313339272f93ad3a1e499608e50f2368eac106d1d582ad5aa4c44506445224bd1172a9e0628f190f38ca233d101a58b524f01465e6117199c84ea9c8b24ea5ad623350f14667222f190a58bbc5e645c8ba6a72d3e232d16e4f502574349564b53d4d6df4b7989ad2d038894b1574f1224ecdcb908196a3264dbe731d24e474e52b696474b55c89b4658e0f9396967913656ad52d23a9a8ab1f48ba3c66de282f327b4714b2b14a88a8ead78c95ee8f)
(br 99
(k 8 13 0x8e932b709d5b8669e32d07cd555992aba1ae9f1552a2c608995b81f5828f52a4c0da294c28f5c91d1ef391fe7bb544ea5a7bd3c478851ef3987a2c22c7cc6cf78ea1a9699a294f93ca647b8f9228f73e643255ba6c298c14b86a85f60a350622a3cd121e54a60c3c20d1219c879b4794dc7c3cc6a9e6834a87badd366192879a9e5f458809ca45d3c79a241558209e3fc750d4b469448609f34f206892fa0c0cea50c266a065f3c8814450d4b4cd3fa6d32ab)
(br 97
(k 8 11 0xf912b7c881256067f4d9051ca8e9378ac0c1169b5a86739556f947c6c7ba064e881a6d2e08f81a6c479034da5d6a11a449fc97116728459cb3181a3d5625c4bc0c728f6f753c447b9ca26c8f25e067c9013e503102f7539033e4988e54bc455699053956e52f443d568b988bd156e58a82751622d1e43c4acff1b4dad43f87f3dd16ab09d7ba9df2f31e23c48da1e8b8689ca5e9b1173113645a37158184d99c7f136971e2f70674dc6c9ca1a272638e833ce47bbce7a9d10f4d88f4c8f34e53d4ea2df2b7)
(k 9 15 0x9b4c90f53bac8d854d2b33c3c4e62a8ea4b1b24af74d846d425693d4ecbc274a787a4c4aca998e1e1e48ec6c9d97a6dd6f904ecbdd614e9d10af71ee974daf45384f5029927a2b53d47ad4a74988129c4e8f23dcdab54dc0c354f13adee808f1798f79093d0ad38ca51b0835294e4d87156bc432a0a0def39ea744f53a8f7c880c3c3c49787a8e9ebae1a0f19c8a56ac3c87a6ca99539ca5ea71118ea7a2569ea9ce28f81a2c3ae1a1fd7a11e88bdc8d94b88bfdca0e541a9c7c896d2dca8f0bd24af9a59fc7ca1e8095a18288d2dca971258692529d7a23b25304f30938ea4a9aab5f24d47cb043fc9498a6a2d51ef372baece404404f93951e2b4ff2712578a0a15b397cc3c4d57a4e5f230496c45caf720a7c83fbe532394879ca56be56b1b1294d43cc954e29cfe4048095af913226af95aa4ae547baea614a72855d3749ad5f28f05abe4495f26716a60a4a46d39495f25b47bdc3e535115294c19296d1e1325aa3ccf0f07cb951e3cd257b82f51f2587892af43cd6a92be6961ca7ca3c72a649288f26df2b58d9fe5625c4b8fe396964287f4da640c14097d2e4445f0bead2369b3f846cc140c75012b44a5357c8ad4d6220bb798eb951eb5042b955a13b0f9c89d2b49e90f8ea043c90ae560872cc440b0622a78193944482a027cccd031e62230315b1b3ccbe15b6f539fc528fe1f2c1354819f246e6aad1f272bccbe1c492b0438aaed514a75adc759f24d5caf353c3c3cd478d8889826a95b4753e0629c4495a7f8790308e92d1252af49ca4af9395ee3cc7b92c759824d4ce799047b9e6893890d25a3ae72e585a3d16ab))))
(br 143
(br 89
(k 8 11 0x2024444cb560b2b1822c30592c2c0ada5c04f9918d51aaf11271332d6ac1616971157c87b1326a87992a6e0212d1e533010d53e9274552d4cc16561ab171364aa0b251253c9214b52582a6616c721a6a885a1e2230486ab5f235456a1c8aa5b2f8084458e86a645cb04538fa27d122c32d24e90a5b2b4cb560a1321bd36790f156a5a27f119ea1de6bb045e5af14392a90a1a4953d1e715435f2394564f30d0f24da3ca0ab44abcc5c93a136b5274974788abe52b13ae54c88f21d5b2f80bac24ac7444f6264ad16e2658e39c9492c453613b393c49c9e29b16a2d449d6b3588aade64743984d6c2f3939454b673011615b98305958a5cf48f25a2d55a145545031d16b35798992c28f122ad92c05d6f7)
(k 9 15 0x1250f96684057a729f29b7bbcceb21e4352e6386092f435a90f31e4a1dc9b2b4ada0a7c90f2b6a6531217f8a49dc6727e0a5051543456c95f29908a99e563fcf722a60c153e2742660a585398ab34ad7cad4445ee7f8b6cae0a495f3338d925101928d553af46a93250e4b0d0264eecda198243cad8d83c9ef0192be5d62228ab34336222548ab3426e7e29e6260bde6a9f101455254a93524b017baf4668a4bdccd9a8951518ebde020ff3d282cd8abe5e6ab12f1d7258691d1e260c5d0d495f22b4758b72b6672f8082456e22e9f6a983430892456e46cb927c29aad8333828559e424af95293e8722e45df2cd79843c042156e21d5a415ab4115a394f95bad422a9f31e0a1d72f21b4322a86c6df221b2f21c7cc16029920a7ca1627e75b347921e861f32f0f2b791c944f5f215af93950e22af966bcd363fc4cbe4354ad809f23fca1be67a8714a265117f84cc95f32118e13299addf2cd1321f3335b9156a8f960c150621c60c148a8ff3c646355d70d20a405051566660a7c808d57faf43ad322b4b79f899cbc91a8699adcf22b582f9086c565e4a5f24bdfee50878b97a27a8727a797c9caf353aec1d70d2f4e51cb114389716e39532bb1325ebae5e0e63fc54973ad2a1773f0b75dc6c8888f8da560a12a0f6a772c448b8a772a644daddee29cab13d40a1abb0a772a3c3dcbb1fc994d8753951f1b0f74d9294357626447a747f21abb95872a3c7b9769b8daddf23ac8aa548089b7baf426deee51354552a2ed159e8ab26a9d7b846d769b2749aa2aab66be5e6c3))
(br 128
(br 89
(k 8 13 0x1bc4d8b995a3c23aaf95bcc5792b47b5423dd62ee2e1d7254b45690d2b6b327858c722c88aecaf91a1c869190af15f5993cad1e436224642be4b2740c6397b157990d15f2b4648cc0daa9511e1bc95a3d6e057a3e4f2b8b87592b93a3c9ca4a2be56d585c144748cc951e22c2b64a9ad2c0b69d2d53e0b6ad46475d0d1e57c9de64d51d818ad26c8b15aaf9192524e5064b1d22e274b58e80968f2064eb51ce4a9f08f49492c6438c75e623d5aaf95bdc8a97a4552396a1a22cbb3cc45977033acee17a8ec8c5798e458915dbcc5249d7989d5bbae324752d11d455d635576f323a7991d91bdd034d92726a8ebad0311d4ca74d54355a15a9110d45b24275d6638869ca995d9032ec4367e639ad166f0b5818264e71d7ba3c23cad7b9059c87917a958aabe572f)
(k 9 15 0x99354f318679a16819d7591d7051863fc3e53ef355bdc2ae06206ab31de615703618f9395032bc79a4aab25e81b0dd62bcc740c579ee52c4764e7b42d8e4c48ebe606f330c728f925ee540d6e184992d55625f1961bae868f18e55927455673555e0a52749579abc79adc475e6ab7b8bb444d510d31cff5dade0a11d7590d82adc43daa79a0a3543e63af37baac97b0c4354221ab73560abb3b8f73cc475f21cdca829193e48122deeeb0b5495d617a7cbdc75a2a9579abc8187ba5aa5455e6c70958a86152d0593a1e22cb58188ebcdeeab088c3606125a5a0b2743d037c88b2dca1116ab20a445254aabe2a2544356f0523b2f75b0d1f2b1258589aa1b3f29f1591911818758bb31cad91953396172524a31e461ed2b11206d5a584cc3c968799592b31c8698f2da7c8c5d91d22abd5bbac87b0c5dbcc116a891d434f2bba7886cc45bc8c5bc5587039782ee570f086aed325bbac759ab0b8281197297a2e4ff9190f3fce72b5bbac5143990b1d95bccc322225e4fe234f8ec0dee9b07c8d58bd0c4387f8812148d6aaf50d97c8d76264b710d4c90d5bc8d8625e8eaf5173e425ef945d171522e1169bc75f2f7798f3246465fe4351910586c961f43758436229526a3ce3af707b6191653d362f51d2e4a7c35772f818919d70d394f3186818af798f375a5445586434e528a1ca99869ab155d83e68b1d26e5a48da2c548a8728f245da4f70d81cbc45576116b775c1447606464207457cc75e63cc828bd92a3ab775bde56a7))
(br 134
(k 9 15 0x20b2575adc8183dc0cf94c8f992aac45ce25c89fc14f93ae4abb07b10a3fc6d562856ec31862de062bdd615b2507f559766393e1867b57c4420b0f3fd761228aabaeb57b543fd7661a06b795a0c22c0a69350e4b1b5584baac6a96e8b8186ac5c49c944c90f92aac0e7434c93743d2b92addd622a285f2af1f30f21e45d0f15f2b92bac88c0c578559fc7cabeb62545795650b343e6969ec16563acafa1c6d868f05b9ab2342c6ac0e9e2068daac4de0650cb5cddd6b710643c9f27e879039797e864bcf940e9ebb4c878c8c9aa467c849cfcf982c6d0b1239f8ab20ab787891bc495c155eeb9285bbc492c3c2ed9a176cd7c88b1fcbb82c6c4de364fd3711f4f88c0d869b087be45e835cbdaa1434ccbc9fa1eb77c88d10e21d1aad1023c922b778c8d763e45b87b2dde323618913fc2a32b399213bc3c7fa5691ab45689b2b6462b61e3c50595c944ae1e50d2b7fb55d609f3950b3113a4850a1ca7348bac4b93a4c47fbad9aad11613a72cad862472b0994b9693dd0d772f29e5453d9582148d5dcfc4692ae522e62177434b83db0c97840916bb3dd3e471181a9c23c5d88f3564f0522256bc6562dd2f0bb9f89d578c95b845a1d5af19181cc8f939271164b9773f6ac16162b44151e85a642ecb78295e1e495c151f2527e8ba4e95b55d627d3f53c4164e4f5058ea429905f9f895cfd4e16f3f6188f29c41521a1a6417d2647a2e9f1113f4b92120cbb3c88f2323ca0a4ad3d16d529e618729925712e6b0bebb4c848adc25d92729769953cbe06b3)
(k 9 16 0xf74fbccb71031eef34faac3951775abc57b0c182b94985c917033cd6e19b030cd528b73548eb053f055d9861ee8299a9f25479a0a304f37bc94484f787a2cc35582be16356067fc845696ecd1aa5b89f0812ae1675a3aaf60c14116ad3cd5e24ac13cd563cd6ef741cac50dee79949818728938b8f745bac3de563ae2e3dd16f35783ec0c81a2a9785bcc4a57bbcd8e4ace51caf32367b9d65319a8292d7ba2d563cc8dc144e8eb9bc0d868f16e6a90f7986a95a206d53ce9ebb1e63ce9eb73e8415035b9e63dd5a6ad248299a7ba0c952062bcbb79d3d163ac8d9d705246f721e2dc4add6af7bbce4a414f32367996ef722279937479375bc0d869b2568282f656bb7f85bb0dee45d3524a8ea6af7020506d58bc14ff75845e7b3314a609d62f4e597c3c72a2e294c13ae1ef77984e89aa14912759a7bd0c2ed290bd3950b31276a51224f50272bae86b71ee4d59a3350a2956e4ad1e2ec66cac2760a7b92b4a93d2553566d3cf7111d68a88b2767a22ca548deef309d909ee82855bde3a13a9f1d69dcdc3cc81275574f9eb0606a718e5da4e48616139609396a84eadc4eb5437b064eeb23a4844ece4aecfd826ac2e0a49c2e6bab722e0e69d53b0495a3a6085ccbd2b5bbac9788b9f9271171779c444769e474c125af38b85f444a7bcd161823d95aaf27c5697a51e5a50d47ae881294ab9ca3e4b0b7b860cfc6a95a3793e1ab3b3ad1f1713f5b8f347b0c2569da75821d6306776f478444f748adc9e89f4eb067ea727a4f51e22c5c93a29c9da229545cf42e8f622d1ef77988310622cbef75689e9f48b29c8292a9f116ab608c12748b08f41972791233e88b5e8834ec843e9162925f20d3b0517a25c79a2e7a956ad3e06b3))))))
(br 117
(br 91
(br 131
(k 9 14 0xa59fc6093a6f0fec907f938594749e4959a172590f461b34de504c314a4895b257889ea3a9164cfc9ea3a1ab053c4648ad7891d4baccb2465251671509d59a5e6a98705368324f39ec6464c544f5516ac144668a57c49d2c5a94264d4e72416a31d40c5c19b19a288bcdcf12725695f79c667a3549e99a81192879b62a1aa5902d6db138794b44d9244e32818ec0c568a730c32a825c94d14f1d3ca2e1e1aa275728b25e619aa29cb6aca266ab378eace0a13b0f09745ab5e223b0324a569374cacd932123a4ac95cf586186ad94f1d8c890cac53a7e9088b9875b0dea70df25a8c760a24a912b5e223a7907726ca73ca532113661b346a8a7496a261c161f0d2a64361229c496a63b85cd051d53a4cf22453d27b2112315435e24cc2766f090b34b884a154620484a1537150de3293a2da938ba131d13651842a6d032564af48ea5e274b9a08a2d6e2e1464529651c749291d51cbc1bcf68b93da089b9733d978a9c9420696a78ec65424245cd04a10a5a9e3ab2890a76aa23aa71e725a68b913a23b53539cc2e6969314b3de3a9ba09e61e25f2528a1ad1b9e8a5cbe4b090f74bd5a27697d942fa6e54d4e5d9ec644993a23c79cfc4d91e24e7e799e90308fa99ce5e206794fd467bc756a47445e3245e421334346e3a5f262849394c63a712322a6a0cf52f8a89990823ea6732cc3796a4bc7f4ca8e3b3710f1672f3988ea64a126d024f52f25f1d47c9592e5)
(br 137
(k 8 14 0x10d141545e6f93dc55cde4b8939bc5c4ad4e8190d4f5f25e8f326482d05662d4f309d379e250b562e3e4d54b48dc75ef5f1e67c837ce60a5a905a09052ba41456bc4abb2be64a0ab5ec8c24ab3559ab1d12555be5ee2d4142f78e9f24f4b9829e33923af31724161a1f2ad78c945393a2ecad78942d58bcfc3c516849094156625a26cad27593093c57a2131523ac93c49ca922ec3893af14de7b058189ba844dd5ab51aa2733d9bc141433d5d95af17ccbc828818e9294748ea2e1a2ec4ae82a9a4c812564755a630e24e95a8b7c88cc750d2ac86a3a9307949af48c886bc4ca1f3535a8bd4750d3ca2d4e3c4929153c4b945c34829159788b8ec0c84864a2e2a868f33de3a92af4a0aa22048bb4833c54329425a8633cc76a64548da6f1d30be5370f)
(k 9 15 0x1053dc3dd3653c3c618f71fe829ee8115d829de5620a9ea3a8153c5c478b995884a669b20a30d9a8f9b93d19b1d4142468695bfd0f22c9091d82a054f0314e4ac47cdc4861ea7848a38194326c8ea9deee51724754e274a71868f2822454e61cfe0a3551d424478b99c89d6ac162e7b85292e4e9ac908916492e294b9274df5b4244bbde5eb310f1fe878ff2368ac3d3646c93c150f47be4246c9978f78794ebd10f9784dc3d197bb968619a5690525e8299a814d866a5f1d21e13b414764e27647053bbe440cc397b9454d0397af66e28472a3c48dca4549d6496a6b11d495f2275ca79097c6439c3dcaf703ba6c40a3d6acd10f21e9b23e363366e4753b05958a323213b4155b348e89d23c6f9589d7cc1423e320aba0a3e3632656f70de2f592424a0a1272c652f2f59c040a655c143e60a991427886d82b0d1e3c50515611e37c760a99038ca48f4bb0d664f49fab5232871914b5d84ae7f371439fc8cee72a84f11764c8b31dd22264916092b1dc48accf211d47acc774e8409644caeca8a326a8379dd86919fc154e30c4788f82cac4752b829e2a7037cac4969637c760a2b5e2b38b80e535a8687092a67ca648c8f2404e5a19012ec77395424acd582a9dfe264cd41461a8650c92cacf230c45a4a61d0d2b8292b1874366a3ca1a0a20a908cd484ef4319a82cdd32849212a6cd4164a9b18619a3cd4d3619a828f293ad925484cd4165608178c84cd0ef05116495093b9254c53679a1a9e1f0d)))
(br 87
(br 131
(k 9 14 0x79cf4a6cbe324860a6f0c95986491b1731884c5d0d48587370c9928935a92b6188ba0a8120ab93792f0519bdcb0b0de13d48b256611a8ec15271716611b054762e9097ac39b89317ac387ce417b4143905324b54992b618c913b86c64908d595c14de0953790eb32568ba0a90a4c5084092b174351ec324286872d6d5317a72d862ea39b8f32429324286b0e1f1510910586a4333318bd0875a847c9592e53d823e2e8d16a13a6f3fd1a4544ec65214752564b94bd5191d2129990592c348e8813264ae508d879932128e2d5ff2b14e2f84a9a50b4744aa360a2048f6484e91e952056b17498a71228ec5c3a9bc40840c9440c7526b51023951ec959d2c8c8f330e4a3ccc306aa4e4a9595828af34ac5505274ad8b843d1661a3487a74ad9093d07930eaa9ec84469223cd4e23491619412569bd862f155e849c942b337438de2a2accdd27172561be8e87b0e1af10d58aa3a1fe6305553d38d1d1693216b30f13889b9dca71c45361e956ab0e421927f9ec0ff35d4e12632cc937289313b499ff0928e56ccc4761621f29a3b0e1a0f1ad8d6630be5388d474e29310b3895a2b5aa54ca728a718eacc4f5224f5059c937465058e87164b0e2e97)
(k 9 15 0x1826abfcf714e29dfe11ac12b5ef21186494d5418a31826aa043fdaa4953513b3d205e75b538176771268f46b04ad12a97a0ad525e4a8837bbce5717049ab453bce122b4f3878ad304f326e47c2deee5182798a56a9250f3adcb51d858a323ac1102d58293718256c5c97bcc2b59252c2cc37bacc10ee59295a46cf3084cb57a72ab47995b2b7f80eea32b66ef912f8cb948e856cd440d26328dacc7f83dbfd5a1fe8d2e53916a64985e72b7bc046a8c113750d0647b561251d23928871826a91e935384151e4ad4ed5618c135443982107374adab09046ab6864dc8cd0cae9772b6aa9dfe20d0511e8d20a56861bc45466e95c151e41456bc54725082cad064656620cb330d1e4dd46d522a2b49aa3de31b8bc344961a7289ec5d061f22d65e85a1d664349bbe450992448ee3e67b256187b2cc858f67fc8452c9748cff3dbdc3b8a61e323538a75d892c347fb94f90f192c5d0621a97324b53c56687568256469b12346aec1ddf2ab095848b523c46c345291a3baadf28310b5aacd8229c4351a4b957090ff4dccc92a2e2561253884a553723212257095e8439194ac261a50495a1b330878aa172522b097c87b9193c52a6f2427b923464f14a98c508651dcad7890d4f632878ba0c45d2b29c775e8aa9dc46cac86c652a7b843cf29527a9d2563ba7aa17cb0c12b094b91742de2b36a8469bd231665e8f1053bc62b3d7c9e4405667288d27478ab43c62b3d7ca1c29c9ec5e3243c9ec667229d1743c95c662a27ab549441c5de29528a1f30f25b019cbdde71f))
(br 89
(k 9 14 0x21af109fc35aa27293a3d3f92c14609aa304f312a4eb54de4e42ee7f2514a12f0540b54f347c645a9e21f2ab60884aacf16a90140c4ed044e92a43ad49ec644f444e7a9d7cbc5e71f0c30fef37896a05d3c8798ea4c339153362e4367661c1419cd58b9862549d79bc4de42cc324c9f8a8c761a6f0ad3562e8588179840bcd864fc61cac9ea2a929024952af337bc442d0e6190b11d72a644ab0cde45cf323b0b30d0219c809b452e16e50ce2e8da9549ad44896a4149ba273d36925115929874d12f5aa2e4dc6f61cf52a49492925a0a9af31418ec2dcac94791d4ec9093781b0c6a89ba64d58ec5c9d88ab2456d051d3562e7f1aa6488123a8693749dca6f8590d45d868f03899b1d3562e48478c34a0b96160754a9ab19325871f1174097a4164221dca22b174848ba427923b09395932f4bc1c4e626808295e685a3c978c84860e20d1e87132c38288592525e52df3354b4a0a6e12e971d79a3c83b0c8f909464ca3cd0140884a333545c3cd01202e59bcbc80a2e0ad9ba97250ad9ba973579be4465e672c2d1e875a8466022433783cbc48c7c970f380a0e7f2028c91984897c662e26a97a830125f097989692d4749bd74af1985a3d92182929e7130a0bce267f1418d89fc2e322a66913579d050b3e44fe6a649031d89a3c7c9258e87f26a8e89d266830116a4d682f979c7d56f7)
(k 9 13 0x1e486a5e6ac249789087942536d52ce2b62e304d53cd36870f340cda2d51740a3e3eff06aaf478be503558bd10f431134097a7b9188a872c550e89be41be3278c0de621c6aa3248443af55aab0bd89bce1e1237cc9482b0478889a060ad51238f9192324151940a3e2615a8cc4d468723e89bce2e1570d4648cc144161a27f0d8c97ad522e7297af37fa9c4647ca071f6a8728ab7ca2e40497284ab3bc7dee1e28f354205aa2051f1913f8cbdc03dd0b3772bccd58c90d1024aa3c4ab56570f01e4ee995591727af95092346446af48ca544c92a5090f4ebe487bddaa2073705d256067bc650f79c7d4e21a20a954e90d5189ea9b0319a9e866a7b378ba0479903879154148ac5d92955aa3c2fa52474c947a0621f0345d0d5c97a9713d3dd024ad0d45d2a11a48c3479a2e9523a4f4978ba063222e79a049faf5e211e4b92b37a560a23b2108d336521be0a9511a4e86f4b8673c9eebd87a9e0ec3))))
(br 121
(br 99
(br 137
(k 9 16 0xa714e126a742a2c1bc8b53aec2f56e48d152ccde23a6aacd1e4b5fe23a9d0bd45a9e1e831162ec43d5d8aa5a8b52822cae4389cc1ca537a5e4b5fe454bd47c65461171520e3de3a7a897b955d8ac643d5154586f22d770f53a344991d518a511b154592d04596d04f921e7b94b43c99498991bd471d5b88aa8c4ea6e24c8d296966b1239ca2a2361e8b538cd4b4474be3e51d8785b1c65b4f25a8ea2422e3a96bd44588f96a3a0de8f46c6576a1053d751a5067e234a0af487d751627ed53e4978a52cd2b6a9f35d14acd9281ab175d9662352f45a94244a522e8d14a7d8c94944a8e5af1212495127a8f5113099b83349d4b53253c9c27441a349ba829aa5a898491620c894c94e7f25a49d253d52d456823dc4ec9d151ef2d6aa3a099276832704cc9d392da97377c9be9e2830913a44acc3e492a268213a45cac8ea25666f096a3a6f1fc96a2e9e2034f22682504899297e7e0d54a89d449bc5da2c225ee27444c942751299a59168311d49846c54a5306322729bc75eaa7878992224554e8d2ba809ea132cd8a899968f546d05feab)
(k 9 17 0xa525f151947748ca710b3bcdc8a85ba0ca79194b2b0f917e9e264ca1354753b274dc91bdd4e1fc4b54193852b34ef3f59859c743c9424fe82952369194f2be3af715e4f9fe1fe7b294ee59b3656ab1567f95e294af978a514a7faac22d01494f6af7b87f8ffb3a545b93e17479578ab2ddfef716e16f4b276609bd4643ca59411831d7b9bd5628cf71464a9eec14fcdd0643c8889342cbb22e1e4d4a58bd2c9a94a294bb87cbc27ca5458f6f713aa6917a58af10937a965e2bcb71e23da95ef2b22e576825b97a44846a8d4b37478a7c0c459564694a475830f3fc1e54a609163d84ec9c24f4d8a8d552c3c4ebfd56234ab1aaa53047f9ee96950831e57a247174dcff46a8c5d8bd2baa6a362a608bb528f72f046a951613ac1295562345e91a451fe978ff95d348ea6a97a462bcff95a74f6f75386f0f23789d55c9c3e906a312723b174796547503a791757d2c3c51e57bdd2f59c6495840d071729e6e2cc598b3478a7c0d4e7f9e47f96620ca79ba8c5388b29d432f8c88ea173722c7fa3aa75589d2ac5d8f297a3c98a5ea787bd429d6f1cc53a15161bc4a94f4b14b539ec1bd3772a8c8b0be1e49512b8ebdd4e2bcb925e7ba9d1623b5b29d47230539e4f722a9545c3d1a24a5c94f1d2542351d729f28588d2dcd6a322a3d53a43d394569a2472f14f4b10aa5a72f78e99a8b508f704a9eea7469195e88b1671766d142f45790b15e7145a352a2bca5a2d47151ee14a49a5e7b9b437942f9a689f14a7b66c95e307))
(br 91
(br 124
(k 8 14 0x89ab53d46c899094da744ad1b39a063f85d0de3fa7547370cd808a727b230fe4fd761fd665ed062648c9ea7e49683137b92513d3de4a45667232262f4cd8ad063eab03dd1f170cd95c6e02454f7136cd8f8f78392924b1b89823e3694c4c23e4b07a58f551426d9b1515b2519a27f017ba271d91847c6d4b11d8dc4c49d1b8eb34475ea83a8e6eb523a6687bc760e20dea2531509b9f88da6cc62631b13b2945c76270f2524cd071462cdee5d917139e91f8a8519ee13fa6a46f74d8f715b4b45c1c2867a1fc8b56c4e4af1)
(k 9 16 0x13f83ad441d6a2d47fa0e32f720ecd0ba274da2269d14e4eae4f12290f182b521e41d6a50a063a4c51541c3d5139f887a64a129e2a83a058620eb5106f70f183a8c8390778b353f1701be4b0778883bc48091384aae4e283134049eb24f123e64cad1714147557498d9170aec93c54613e22d1f4b13f2b25aa2895c0636c92324042572d80cfcd242501a088c99c266272d2565067f018eaac89822d571341e4a4952da492d13e56c962ef17bacc20e7fc6417632c39e88fc642e60f4b8e87f93e7acdc4588e9bd3707518479862e4a720d3f1911f1670191899a6cab0b3a2cae331d7b887c545ac7426d6a4a5e30723a5ac059b03095d3ca78c92d8491941d0f9290f10784a028ab24f124a28e2aab109968a344e2b230c9809038cd34808839ff038c9133dd0743e4b6534887c644f62683c243dd9255c0432444aae260f2a728e2f15a08519ee8fa0ef14f8a32267bc3c47e7a51a264b444d16b37baae3abd11b455fe22e0e11f032071f08ea6e0645c1c818a78787322e0f4b3c90f4651f1170721222e0e20cb341e966921ec34391913a8e9110691753b194949fc756a3fc88a329d64c1d461931128a929922d47d8ec1c5c91b2f84dc7e46282214811f63a9b1069f60883107035988ea4aa2a6c8b83c65eee5))
(br 97
(k 9 14 0xa12d4832cc1168f5a97681095a32b35a9e3111128a9ea8f844a2b194a893cd51124ef966c3c14715a58f13e5760f91f27f55c9c8c9921e557030798c8e564aee3e13a2ecf2bd156e50e53d69689c542f69b2ee26f987a9c256a7598254cd95be42756a64ace0229cb312a5b09d7c89d5994e9e90e167194aa0e2e3d61e1e455a2e7296643df28722a24f014555624eb3456323e61e9525a87b363eaf0215129f4d83cb943ca6c819ed4e4bc5a9569f2169393a8d9e2af5990322e81cc413f1d9bbe48d9374d87f5592d6489f2be32b38092d44459c6413e5b325671b101167115aa324d4e54fc9abe61e9b1119f89ac0566475198193529b0126b4123a9ac3df2ab8f85c956e50f192a6a4f49e9173555be49b97278956b30f10f14dbe56a3942053645be5562744453aab13a4dbc5667f1ca3c4ab598a0aac92bc5f2a789bdc47851916f14f92b57893cac92be453c6481b244597a2668b24aaf95a0615e5194d7bc95f2f137844657030b57ca06f727e40d3613ef985a8e6e23d03226f91f2254cd81a6e1f07)
(k 8 15 0x10f190878c887335e2b313666c3c0f98dc3c8ba4af166c7c232894562e4d8809018bb25663e4809dc44acc1e4cd3b8f943ccc2f478be4f2668e53e4b343c94509924f6463e5e208927d9af15991f178fabc4f90e8090345d2f22e72a1c819154fb363e2f4324992d50e4c447cb62ee589bfc729f2245663251316660c64f10d5304b38c846d159244de35f1095a9e23c54a6094f3d62b4b01e5f281a126ba78f1426263d44091a6a9e3133f87acf55f238b8bd1caf522e81881214a311a795ec65137f83fe07231ca7c97a17b033e64645c5351a788992349b91c0c78be67a791668b9ca48cf17ca1c8b97a3c56672c4e3e2f4f517b2f11a0f56aa3516234789aa8b5ec4e1ea7))))
(br 123
(br 97
(br 137
(k 8 13 0x2744d61eb519287a2c51c5c928d555be4275325c91155946e51363555617d46bd1e28388db2532b31561ca51aacf19289b0b54dbe4b38d8809cab50b39ba463965aab27af18885e93d7caadaa7f1364dcf113619233a74f12fcfc518f67f1363d9571f888c93d4408b34e86f5cc760e970f9509925c9e22acf19291d4644eb2492bc44b8feab88923324f54942f53a5c89b2066f40c760e21ebd15680a1ef96aa9c6a9e21fc8b8b93d04da063264c760625c8db244e9251372d48bc5663c478cf4286728dc75f2b7)
(k 9 14 0x27eb325ea71caaf019e0672a5c9f4d88ea1ebd40ce527d4e8517a728bd39503378bd40ce553a8c46d237289f3954e12eb913e911227293e9d59adc12e918f66ad2cab53891af48da46e524616a6133636f9091b566f034d82476126e5e99246b71323ba32264b74dc6d670108da7c5b89bc3e36e5146485ab034d8d548c4dd239796f035390b12f231924fc6c9f82e52f3f918c98dadd66f50a72cd3229daa14ee53e4205225c93ab35b85ba064652388a04598a72ce222cd6e9d20a81b54f62d472c8c5aa467b26481880c0c4bb953a2cce524682c0d72b720a2f6461015bc8d0581b553627c59c8c5e84ddad3e3d93f91c4427cf9418bd3e49f4d9354f480af6460f69b81b55562bc56d313e66e2d4b69f082be602ab17a729210855596b354f935416064950513e5acd482addf29b04fa656a558b713e43a6592b38dc7c445194752e3c48ec2c464f19e825cf3238ed4d7a4e48286b26de29f0f135b241362e5171d3244dc3cf32319226e1e2743561e95578b53253f1b272172978e992119a29e26f4fc2e421ab0524a4f4a6c953ef143c2d53e27e6e26e1f1b27216b254153f0b23a4049e925a2c750f3cc8df22428ca2d1b11d8c911788a6a7a1be3a7991a6e0707))
(k 9 14 0x41d3e42492a84f124a429827ac3e8641d371830f9982bd1ac115f079184fc14bd2e43fc95a03233d8f14fa9c464f1416664650584ade0624ab90e547c2c608f16abfc8e91d928ff25a4ee722bb2392c3d0649491cb51d5092578ade269b07ca8636919174750b20b1b7a89ca071b2463944251a9f1826f9bc2e320a15bc6c88a3a929194951d37c2c0f68d57939404e5474df238383788f1be167fa468d11a4387cce507379fe4752d5ba842965af189a8c28e465b8496464065e7b1259191b80a1c81925406462036925e4b136b995adc23e7b9192b5ba0e0a2168714a4b522b778acc1bc2be46a31033392341b066e106b711d4253692906c195966091c750a48d3ac1538419668b119476066aa9dea40c264cd215034d9671b057c6e6e09941936b795c8e022dc3343e602614d953299671b0d58e9251aa88a4a8321292c04f640424aa6986029b14233532835bc8c2dd062034d23ac14da124754e535352031d2568ec1533038f8e514133c742ce3a1668b969464d4f5119504cf1d60ce44591d4cc6c8c83fa665a47c7f1834f8ec445ac4e5065052380a1e9d112bd9a836ce65a090a0d32c1106898eb5426d199ca565bc42913414663a4b5ca4752387c9626ab))
(br 99
(br 129
(k 9 14 0x10f2ac27c4caacb787c849a8b74be3a791325b84cadd56cd0f65b93e354a726576304d52dd562369913ec1266d5266b74dc144551b558b323a79334a325e9b918cd87c04558d514e6aaac559334dade1e236932ac5d926355565b9945596e97a6e0b13053c764626e1f070c1558b74182ae1e4fb050921e8290f3ca65362571121e24d2b82b054e2dcd51772f0c1559062dc84b04d54dc163e1154dadc4550d4db04d5182a8a9305898c102b8ce9b20e76d545c3b8d5242c14d8c14a907090cd274f621a9313aab27d82a78cbfc4f87923546608558ab41b5455906c141cde3047fa8cb71770f1665bc14fa0c18ca0aa311382aec609aa1be0ab38b89313e87c1c4993e26e1e24c9f82844d0f8ea14414ce44c4fc16ae9d55b054ef520e6aa9a41cde44d07a890711f44d7659b54fa1ea898f583a8c216679c922b3041b563e89aee2e4bc26acd8c92f86c443d9264fc1d4ef1)
(k 9 13 0x44c3c6830729a8890a6a982304fa232c1356124c846b0482adc22b0f6090520c975b9f4838936088aa3433bc5aaa71050f30d2354e0f32d5ba66269b21a8c9ca80a36a794e234a1142788e5406830b839152232d11a9192e9b42c4cd2d6aa228322a7889b82d1c4da2a8d87d2665b01024cfac12652e91b9626a32121a4f94c8e548d1f20b2b29d8219b2b47d09889012428299b2b0ce4153e4cc9980c7e3625a99086a6486a9e1e25a9929dcac120a334455cb2d4cc6c539331189aac48d335b93220daa0fb235186ac8e1a4bd1b1472380882adc78a0ad52644c899889056aa0e560b74b9e22660b331aa1e5055bc8c4c896c84cd41666889056aa0e3e21b2328c11a7b95c4411b239789987b91a360a0de3dc8d46d553829a326f0fab705387a5a4b50f4da645588d3e90f2ad331b0a58b93253c443c83ea5af1236969368d528790d68d1bc4ceea2665a83518234df2f53b5626bb))
(k 0 0 0x0))))))
(br 122
(br 105
(br 89
(br 131
(k 9 15 0x2ab0326c928fa495fa86d2c818f7b59590913958ea510d4a8c792b26967b080ad497c955e080a656aaf20214a355324b95a9cde16b1b14f0f6af9e9fa86d2c2e68292a6d0f23056a3e4a408506267f24a0fb4189a3d4a2023264a89a3d320e5529011f5131cd928f24e6492792b1c9796a4bd32af3d8f94fd491cb251cc8a8a4dbca4a57579c878d067f1312f2554a4951d43593271322531325592970956494a13f89a4ea5a0b1c4b93a4a8954cabcde394495ca6d1f472bf50d43c2c4752f08aa434f14181cbed71348d1623a91a5f4911da4a269911da4a274110d3e93aa71064490e294ad3fc948f872a747ba267da08548e548c7e4a7b17292a9e2271d9f8731ca8797a2e961fc92a243e8e553a749913229d3a4892c2a313979139fa2e561ac9c9fca3c4c5291f1fd222b4a53783fa8452953053ec941bcd68fa6636b709d90931859154865e48c3ecbd1d3544769652e468b29a4c9aa274991e2d5bccad4e1153ecbc97a531322c4865e9189d2e44e94252532d58ed2c4565e14a4ed24959891d13ae53e6730ba792722c1014cc8d164743ecbcf74b14593a2a3e4a5d4e730b14a569332b5a84a8638b53251f537286ac8c325fb2f0fa489331da4a42284b57cd2c91864a3b493e4638b53251ee5a5c2c3e88f56a2a2e48f356964164e78cae4acf)
(br 123
(k 8 12 0x4eb1d6f1d95a3e1fc8eb3c3d96f1f91c0492a3e2dc7d4751f978ab27c4fa6454d3ec10c7476d697ade564bc2e50e3c59ea31da53a4ac11324bd4e92ade470512a538ab1dacf13e4ad9f2f5687b27c53aad8249c3dc8ca09db1f12948e724a4a51f69a1ce5f2b5bc0c518f615a7f24a8f5584feba92c8d291214e52b5292b4e5014e8c73ed042acf1568992728b4e8fb1d5b84ea642663afd0f62d47d8ec959f1324e2833f8983eb3e9e27ca7a3c4cb3d5a53c1d5934925a8ca52ad12da4a665e4ac64a473108f21cfb1913e478aba78fb1d609491324fcac0fa63cfe831314b94d3dfa2aca3a1c56b3ca3a7c47a8a94cac51d0e6792b52b1e4b0b)
(k 9 13 0x1769f2ac355562267d3b43ea3e7b97b1c0df1322699256a7939211219da2c1cd4f2b053ced2baa91b22c7f29e0a1aa8b1172ba0c4e5e2ac9092b52e0a296ab89d049793d4bd418289ec6e26ed8fadcb08ed14e9da284c92a94c85134bd5a15a264a74e90531cfa47ddb3910d509491553dc4d3a4c94e192a72e5172f5b913474a7c7c2558e459321e44ed54c953cbdfa0cea118e9d07b638ce952424bd479588ca547721e9e8b25ea7895a7a95526428f8a38c3552749095d3f66a8e9e626996ab3c4a867a38994b856ad44aa02993543790f251aa4956a274954cc14928f94369f2f939254e45295aa492a92cbc899dc23cfa265fa4a5aa1aa4c96a3ece423d6a4cb965e87027627395a823e5eb55682766296cbd325249521c47489cb6ba4b6d6996a8479466f294c911e89a5e51cb50592c9d9e12b7e852cadab3f1194a8fd304d589cbc14b139f889cb47d97872a2695a944ace5529932f7e8ab12ac960d0472a3e25443a84ba3548f2ae8e2a49786d93a54de2559228f1549c9592f51836b3c871bd1f2d14964a3efd52c940de43ce49c89564cbd4623e92a449d60bb58f0b)))
(br 83
(br 131
(br 69
(k 7 12 0x404e51ca86ae448b0493087a7a5e3e942478e523d724bc485aa7d6093343d2f63bcc20a97a161a242f912287cbc90c8d1d23a97a470d60872d8443d1d7ca14476064764272d2d6acf1ca5683965e90ab6620ad3965e731294bd1d549f3134791d25e91d84b090a4be9753354fa4ad2327e97d2e1ab7)
(k 9 15 0x4bd1d15a79c840a161ccd930d0cf489e6f916e79b946793311ac961890cbde6c72464bde61fb2f475823261a3cc24d5a79b0486b252a3cc79b249fadd52474a5324f30815aa3acf0b5274a98e93f13e5eb77283263acf23af363d2c54d05040d4e0acf12112a93afbce4e33c8fbcd5e1aac12e46491d505253e41f642d537bcc474d5af8afa3a4c1f51f436424360ab73984350254cbc264fa2a51a0fa6f0de2ea0d3b2108d2758e234854344c9f5530510d3788f8091f23de647c8f43592956189d47c4989d619f497a846196a1aac12d4fa44d42f923e2d4c73ea2697b945691a30cb74e8564e72f2e87d23430d825ba748582c341f45aa85e621ac1678a14352627437a1e8fa1a4bd427307350a1586952589312f5a8f9355824852f63bcc4350521af921a215f37918f25608e5254a6a056a24c91264952055ecf13a16a23d3a42c9df213b3d4bdca49c479cc408fa4297d52b7042be5321f48d10285508acb1c4fe2647d3f2be7a12e5e814e84c9f49d2143265e508be8d548af2bef31521e62ac94ab0cd72b09d618c12d5f2728c35482065ec333d8e0f3af8ad67cac7c953230852d49d2b55233d8f2fbc90f3e45a9922758667a54e51921069d61aa42358667b1e6225ea91264ead46a92f1030f8191d7cb0423a9d409f204f37a74d54a833cbd0f1bd52c3033cbd864759ec73e860c0c18281256067288d35642f3094a04a5639cacf0c13250232497a058e3544acde40a7431cf2c94a840a149954b0e3e304c918243c8c3062a24d0a2b4a2a1464a06461aa42ae487b0497ab456b2666cf10620a858784b9469564b0e1a9b))
(br 121
(k 7 13 0x40c2571d81835ab617656a18acbc9585dbe48eb1c4f62b2b8092181c9c29aaccae022e4a53045f16e730c1abb0c4a545b39acb392b358e51828127cf24aa6c30d1d4089f9084b8bec34aaac7294190aee071f03eb964a3e6461571518f251862ac4b63cc51f16a6184ecc58e21d1647c61cdd37674a95b9787d0bb6a98f31060a6cfa11d4eaae63370c14d8c32357258d5b558c16ac7e430f)
(br 123
(k 8 11 0x2d46ab0495a261aac122e1f2118647d821058fb045b983219d8ad24ab50a5a990f415aab70d5878abd4cd50d555a3e0ac195a7c9aa464963a1865bc7c95a3f23828d512b5ba245b9ab238792330c91ade26a904be1e89b54fd44889bf4d552897a56276ab2769f8fc1426285559862143ece48f9d89b97c3d1360b1c11f55b244fcbd5a4fd2f44d1f5b93b2dc8fc8cc323e4796f1d08f959538fa7c4c47d90a3a13e9b8fcbd8303)
(k 9 14 0x12aab27cb3a420ceab23e26cf12730d1e243374f91d49c47517234ed1311d63841d5e1b2b6789f242ab10523a81558bb61a3c30d3627d760f27717c8291d40a3c9aa42475026755d5e3ec113e48d13678ab33c4ac8c8992a2ed1ec38fbf44360a8984764f0524f13678a09771327aa094130e9b058fadc26d3e1332b618c309b4fb058e23e6b10d60a2c568f14ccad9e0fe12264a04a9394e61ccb72b08f1f50d89a2d6f2f10d2ac4ab3d5a44dfa10245b3c5593ebb10525656c36a872aac5c95686ab41f3599b98e5361ac1113808c72470dacbf44e521256469d89dc844a8f933e26a11356789f9dc36d6d5298ab13e4851355972ad26227c4098e4faae3e14d9591681186c73eb04638b919ec789bf49d8fd608f90fb2b82831e628fced2b908ab30c51d3b63b3e26d533830d56304ab22a1e5827cb0e561ab2b1571f2564fb06769523a8f8869f2c147e763545593b0ed9cd4d3e2753961b0657051153046abe55713478adc8c868d5434de8fc84475563561a355397c8225aabb548d53e491c351713276356469587cc4d2b478fa283032a5218f84f9ab3b86c156e31d130c14f89f4dd6e27d8e5b0b78689f63886b04b789a2c6095a13e81cde6254c6190f3731cfa2e4c919ead13110f49b78811bc89a1cfac186a6c4e8c13e5154793518685508399868526cfa214609f28aa3c4d9f42dcc342a866e3f4c1638c6881256cab6867a06f33916e61aa45b9316197267d75aa2bb3115a6ac84649722156e571aaaf86cae5f0f))))
(br 77
(br 131
(k 8 14 0x25e4951ea919e86a5486846a8dcaaf02fa3464c959e1932517d1934d3ebfd52c721a1bd3a1e68733cfa0ff33d17212470312f678c97fb1c9ea4af9528951414aa06a512a9356b045693d6aa5652c6acae3e47d234adca234874588724c35642549ca6f0d59098ecf10e67a846395967879cacaca8321394df1f0937f90f4ad9f0d99824e563cccf8fa545292643aa42959ec711d49b964ab912624e06192a91ca7c9ee0b2f982a4c7c91b44dcaff25e51bcd1e23e8d24c46926f90f6485e611b217f830c8526e55783eb24f30fa4587d54c8424283405fef924a48c54e37310fb217fb943cd1f0343ad44a83d4e825d1a1aa978fc844b89311a8147c0c2363e4bd1d408a123d26c712a829038e9512674987c35720932c8937ca3d6a40d3f1134fcfa4e879c7d1d48daa9725e28e3a43d2625e7d1134be3a8564b1d52c3)
(k 9 15 0xf6549732f15613f3705f55c7d82ed11e7e9aa6084aa0a85172fd3543c92a5cb063e47d134c5153044795919dfa60ae65ec33cc3c8ad15649a3eb54a8414958f99c2d4c14a91b1568da1ac1829dc60823e5eb516ac13c8c32d4c14acdd3e1824ccbc6095c7e886a555a13b050f71317295609dd9e2e42a5862ac3e65e8f5a8a56089a9f297b059f374387698610e7d23b2515252bb428f599ba2654e3ec342c6c2552f928951139aa5eb961bf476889b0c82bb50a51d5b4cc3da4acf24c44e3a8684993c874e88124d2ac35c8979f43eccc214da1ecfb25105484b2a4bb54ac163c3c728ed81a1a5c9191da7cc550d09f4c89f76c858225f154649c92f4c92f5684a8f29f6087d27e60a7de7215a815a9f60c845d96d255825cc0c79b946790d4b9213b890b053f332060bf032429f60bb4264ad3053e8191b3cdcab50868fac199852b05dac78f823f4181a1aad0ae7c99e20645bf52e354a943aec21c43cfc3f52e679de6611aad0ae4690efd0a543b5516b90d54583d9564b90f4112f43bb60612e438ef333b61a1f50d7cb047293911b297c921394f94bd1b2067cb050eb5152608fd05952b051610e2ba94a93eb1e26ff03dc7e0608ec7e0689b555223ad5494c312f4948b5685299f136ac8402c91f0545b559f2b11f47587035c92b047a7d5b0324225e8f54895a3d3f255a90543c7f9ab1319f2b232355394ee3e23c82d14d595a7c7f8c38f91f9793747d3e44d191139da5f1d47c0d8223acf25e76aa433e26a3052927255c867c4d86fd1521531f27e67c4d86d523a27c67aac932964a3fc1ee1ea53e8475029ac7d1361852c0d1d2570f07b27d4b1f76b058ef7))
(br 92
(br 131
(k 8 12 0x47cac47e96476162de56e504e94b0b47b1c25cf649a3e28c9721694a4e1a42c4992e7b2563d92f1f152255aa4b9463fc95c2d270d37ccc2be56126af0da3c55ab7548af24c50addca095479429321e7992f42dfaa563c94818a912546d1ee551823d272b0f62568f49b955eb52664748fc848fb1d0dad886aa49d28449b1c4760686a3e3623e5192623b3f47b1d0d85812a9d8689550a4c63a1a24d2a40481a72c70699ca553a8f95b0c3684baa4a54682fa95fa242972dd5a24a8e9dd2b12e4a51d67c0c4bb943fd2f7e91a8eb1d42204b7206729498e939474e589cbc44d8e44e07290a5639cb2514a505055b84aa75872b479291ca94c8c569cb2f21e19e47a5656c319e879ca56cce1a8b)
(k 9 13 0x40c81a850d1e67f9ac818c386c2c79a36294e5858f342ca6395035a90346c254494ea6d0baa32829d63c2d868f10367857bcd8e1ad0343d6e33c50addee3cc485e660b1c87adc4850587861b5606cf0cf49956f73b8c70a3b552f61b3c6786794b2513ac363c2c5b852a5422aa161cbd8ef3092b1e1630cb79790b82c3c378a5305561532514a8b5b8b514a4ac959ef747cac4787b4b96e25c8f528ab0a9468ad3552aaf12179a5c23d524ac943cd2e3ccd5578b772d04de12aab1035599e8f15a72abd6a07755b3cc70778191b19f0b27e9d63a3c5597620d2f206639ca8f859ee79a5c25d524eadd871f08b4b89728dee284ab25c4ba559e12f45bf452b047288b395fe4bd86a36384764aa9186c71012b5fe8b5b861bdc4bbfc61b1c25d2a8198ecf1861fa56a1aff45add060a928d862572330556f70fd28cc161b1c0b59f9ecc15188930556116fd4bbfc6190f10d91a7eff45adc4e89556a4a2ac9d7e84aaaca16a96ecf3b85bb1c6782b56f3f549ca14ab733c52c2d8f250a514aab7b8fd3044b672979faa5355fe3fc3a93f56cbc4761f470d55293b3544ed051d9fbdd6e8b18217703395fe40d9eb50851169d5b82ec7eaae8f036793f27e234758a99ea119e23a969d5829d63b0d1f13))
(br 86
(k 9 15 0x10b1ff4b2067fc844999e2d52542d3ef7016a9f8d9569587919435fe2dc97ad60640c9f1caa3182678c133d6a9585885aa45ac0dee8f0772d4338ee4364ec14a84ac3d5e40c48c8390c3d6e24e95077908869dd2b0f0b5479aa3564297c0d9e025c0d9e2d49547aac7e855b04ee22ced304938beb547a7c6a887a329f21ea947addef2b1ca206972dcd619e5b93f0f0769dc6aa0d9e20d6f030f6558bb282b735835adc549aabb41bfe4212140d6acf11e3f98211e3d9570f0ef0320690bfd6a9f2823b5929719eaf4a83dc0c2d606ab07b1ad52b71fe23d563b52f958b59da7def1f055b040f7033f5164b42367255d3dca23e8c96994c0c1172fa4c35922ac9524286a2d82977f8c12a49fa0660a5c4a847b0606ab7b84792f4b826557393bc0c354ab358ab8fa1a2d51e95077558ff23c7f91efd49576e56783bbfc3e8d5418b4d051e25e8f4591d27294b3cef0323a769234ecff4bd170d1aa9792e1fe97a2e461ee8f9ec8e9dc929164ed1d5d892ced2f23f1d3da3c8ea5e6b9faa56f1319e4349522d2610b4752e57aa503097a5caf99c359212672a3c49a568189372b3c3792624e4211f2513a7fc85caaf5a81fe260ee9d909133dd044187b479133bad50d1138d95b44c92bdcf64fc78a646aaa623e5f2524297ad4d6a90f643447c94d65045aa741f682972364194135a6642e50d656c830f1505fe6b908979cc4b7b894c0c789aa555ff2189a2d6f07)
(br 131
(k 8 15 0x49532af0da549f21b5ca28c27f1d6391d8691d7292746c89ce5f26b13f8694b4fc3b89f397c9ec7c87ea3a9ba026b7294b44c8ecad8f4127e52cd51619f8ff1b7c89eab31b7287ba271d236f94bd8f253e8474d68dbe4202929f480a4afd13d3ec74d6e54cadc23df27288111d9cb948e91d7ca4d9e33c3693a8ebe44ea3ae55791d29a8e9ec49cac8d8a0c4c833dc0c20e9a2968da8c9cc4e3af911b519014941f4a99fc74d6e55bad48d8c9948c98592579857c945f12f138e915126cf2725662aaf12a1ad6ea99591d22d1b1e68e8a323c938591328e3645cfc12a8f22e5e89cad8e2268b2271b12a4591f2b19e479526b819294e4878a38dd3481cf446d3f28f3989c75f23249e9592de5e519c44388f2bcd651cdc4ae7a830a957a1e64a561ac3)
(k 9 15 0x394c72dc0daab728e55ba6440d6eed2061f297c3e361464aa5ec785b0c8591b14b0b72887c6c24e9a4e8ff33cbb0b7c879c2d1b81ad44345bd2dfe2de067b83964a79ad616830d56788f63845586c797861b1cb7818b706d295154a88b30e5ec77988f1dc294cf6ab1c6399e42d1f670d531d865bcbe1e0cf55b1c27e4ab50be92a0243d06b77bcac728c36381415b9adca86bfc5a9865bc0e7a264ed2d416f2b81a16c307fb955e30d8e282e55b9ae5e33c678ff3b53eb519e3b92ec32163e8fd19ed523d86c74a8c724ab5156c315230d8e81addef1f0872d47e9033952ebb7f86aa06c37b8b516ae516b2f0bb478f90dae555c947c894a728527606d56783fd467d19e3f4d545aac6a93f4bd4645487be46ab3d56c36389ca5e6aa3a4756a6191d9292576cfc1073b5052f474fa4fd86c71063b8da0fb1d4c92f4744e90636a3a7b5a915475da27e979ec7713f8d8f65da3d870312f6183250faccbddb0d0854c8a089d9cc3d8626e94c749ca756a0ff1b1ec95a0c6b3ebe56f13)))))))
(br 103
(br 129
(br 89
(k 9 15 0xe540696b521ac912350872d2d6a3b476ca476b1c31d2b0d6481bd3b052526387bb1cfa22c40a9d3aa118e8e9dac90a1974ed1f6524ead47bbc672a310d4a54611d4e8ed1069d4c92f3e51d478ed474f74b5a8102ed94a1b3b2643b52a868b5949ed9248c91c843dca44584aa66770d78c1c04ccbd92ed3a9050fe9498ea10c750932c93e92f29ab15281ed4ea11da3b482a9e72ab14e264a7489398ebc53ab70912762e2269d5095621aed45c86a8d92394a591d4ca3c7baac3d85d4c89ca3313254d29d5aab4618868fa9924e63a52a5146ad64853e7653ac4919358fa2ea52aa8e917519629d2468b9174f90b9ca55e2fd13212a672dd1612a9d202a7a8c4bcee4051d33a2e4060e8b508830ce19e8e8b08b5089544d3ac311d5191d4594b0f24593b5741c5e320f69599c27656c711d97a5628e6721e9e8b12a475424753b170f222d42256c74eb0e0a2949d1165889f4ed2447d3241c91a3a7d2669e2849d4d48ea433b8ba0c18e832ac8ba389928e8b9c88b95a55e2d5)
(br 83
(k 8 13 0x23ca309341992c108f22e949fea389b9428cc789cec518c10c79ca8e329188f2723c5234e69ea34bc192e55198f07a59ac899294d63227c83325e213a5cc4c24f139ca0cc98291f26a19e5f138786088189c6489c3e7641c4b8c941c9fa0f1351a048091972a1e20e89a8d929510664b1e967b0c73fd822d442adc2d5fec19c90f83843d0a43d234ec1c434c782b05872b1214767258841ac458bc4c97e84b90719232909068ea1b051fe2561ac948d820a6c3dfec195890a3a8311741bc443572608835a8831e29158c8c3c4fa173154754225495a14b186c3e0e8b2420cf1f23e2641420a853393b135b91948c93c147f88586cac2d4a5ac905294ad33c7c48c4e95b55466424ae0a2747cab51d89ce4436561354f60b592424d4a52760a678fd5d822967911ab11e29511f3266a8ec4dfaab)
(k 9 14 0x4a519475aab12645d85d51ad407720d16b130daa2d4ed11d2ed6a76a3c2d4ed7ba0d6f2b12e26463b0daa20d6f1f176618ff5a864a8e5e47476ca52f23a23c9d5ace56e132ab18e51cce7b93ac36ac4c8983c52325a0d1628c879ed6e29af92971d23a879e27b09ca06768ea02475caa30be4a9154750680a2d6a24687a2d870714b5a848696b521ac98387b09760c6460b2417e76475293d9394a51e7fad626464c91073de524652116f133ddfeb5958a5ad42528f3fd6a4a539435931314b5a90d64c1d463fcd52c43b90643cb590c7c8f143869aa2728f27ed58cc4d763dc771071f21a8f9ee2f8ef131213de568f877898f764a643de568f84861e7789bb43b96e7ba3e2a6a39dcb7898972dc4a626909de86b555ab4415064b91d1392de3b0511d6ac65161271d2b56a2dcaa88b3b4b5a1a1ac10f72dd16d510576887bb4b55683b673051566b10655c3582284ab12350956c36a9dc20e0a788c135556769053c4a1182ab6187749cf75aa3e5627c1ad2e478ff41c5cb5097608c176aac2ac5da5d8205dd5ceeab27c976a91926a25dab0547b0e3e20a8315a12ead5d98423a9a9dd5a2ad82ed1aa2ad1ec311e23c5d9de86978474ee9323c3da5e8ea5d82b58988ebb4f123a9591d3dad443d2395b0c43521789212770d0f31d878a191a2e0eb9)))
(br 133
(br 89
(k 9 13 0x566766acb496bf4788959190d2b4d53f65e2321f4d578a46b15d896c5c4b62e6f16a83c8d47570b57295e3965e3c4e523a8aad45096a648c972c9424652ad67292abe0e28c1fb2964c541464abf652f10bb6a91e4955b1231351cb62f4b12951845bc5fa41445976f16a8a1a2c519bc949fc379163f9768f1422ede22b56a87a58b128d01254202d5459dc519fa56a1e473f045d4af105f3e8f16aa847e8fd8b85292aa314a4aa3e4ac9a58d53f47882559325a5c1c12af16acfcde55b1c828d5789925d9053c54632444ca364bf4204a29be0a78b562e28cab0a5a8852d4e73052262b48fa5a0a11ead5192ac9928af28cab0bb21aa350c8cad92af117657946c94c8a5a84952743981cd4b2d92a3c89880c1e9652e5e99113255929184a9ca4e9cc5092a4e9fc2553aafa5ab4414f1379071024b68b25a594991a8d6b270c9399430a59cc6492a73052727eb2483bc5061054b657255591d494fd1922acc9458f1324fa1cb255aa3c1572d72a3a29289cb51d64a64509562bc7f5a87322e7f64ab69613a78a4a5aa8c5596aad095d765a3c63a0ceab92a6646f7)
(k 9 14 0x254f90f747b94c70de91a1a44d8ed510512d52dcb1347aec2b31715e5752d8ba1b2f4c88310d78abcf7071788af9bb1e0e3dc37b1c4e478cacee45d2b41a0eaf6ab0c102b57c9ca8b8b131cc32028b9cab524a31d865a8ab45d0d1e435171395aa543de4a06b9bad672e511d6a8c39c92d92b1e2616a4ebe4619930d1235896ae50de5893761b1e0ea30d523dee4ce1a20c63c4c27e2e5aa3d7612d3f53e1fa9f1fa9740c5c8398225aa12729d47b1c9992e116a125c9f638d55dc3586b913e24f25728974a89789833a54479259592589b95ee2d53f25a8cc5c648f749d3f5a8c922647c662e9514a26f1764a7d4625ab125b1310f3bbe44192d589462ac8ba0c96a328f27e7789b9576ad0fd355621239fa5e97608f7306562c4af1630f21e87162305464bca357cdcf70ee439ef6b4c83bb2487be4e53dc5092e185926a9190f30f12ac960b1c3558e35450c7d8cb05ef2b0c93e52e395ee63c4c325822b47e9aab1304c71f83e52ead1ee398f94bb0432582c7298f939460b1d473720a78905579164143eb258e729f23c472c8c57b261b079993312b0f156418ab4abdc1f60a2ee5af909bc658258847bdd562ed4228d92e50fa4086d528c110aa5559051571325483a6ea364b1e4a0c743572752647c92a72ac4608609aa51cfd078685da3ca341df226ec1729bc4b98e7b841d1ac74357251a044fcbb86855b04a372c8d869b))
(k 9 14 0x10d394a18879dc8b395fab1117121568c74dcce3e18e8311e9e8c782d34829055b98f3995aec7e8fe4e4b71f276a66c126672bf52e1826aa9d8e1ca7c92e3e6727ec3c3f54ec7558297395abe49c98264a542ad8264853ce56ae52666aa724d8fd4e54ec75190f14212f2d5692d4cd177eb946a9fac75dc4c405ca5353935525958a1246063b05730fa1a6d8615a24a8ea3d6b1716a5b95b191e214b4d49497ce56f0504e94339ad9220fab15b8b72e4ab809fb235985a992950b556b949cb1c50b0c494d59586b24a5aa3ca17281073561b548ec958eab093356ce3e9190c35cc3e864948c956c116255b0dca304d511d23a7d50c9451b0d8e9b09d569460832d53aada5823e969128c52d8ea124e0f64ca447fa5aac519863d8ab52e3ab59288e9874b48c63956c97e8c313261a322dc949ee9630e46a1186ab132c99cace26f71ee0c164c943ea9d8e12119281a5c5c52d6af91426484749f4b5ab948ea0a64b1d462bc5793922e76d2d8e7bb247ba72274a9a8ab54964f050a524a7d3558e20a7b1174eb555e495eef118e8285191d63b2423c9d519eeb5a5c4c788812429d3c69612b6abc497a3b3913d78a5e8e895bc5ab4b5782bcd74b078a66968b14278a6dee474d516b3b93c8d66414f7097b1d370f105418c73e61e1422860a830f941c3d161061dac79cc1445a1a63bc42929cc158e7cc3d37330abacd162cc2ccb99090f86a2c86a8d37230ed21a6f829151422d49d5984eacc4693a86a86c6f1579152b290a730520a4bd055c88523562f16385ca7c3d94d52539829dac71154e5424aabc8293997895415062850d5c8792c5368b87cad8707)))
(br 99
(br 121
(br 89
(k 8 14 0x12a485134ea9c5092a485134e9bc162206873f406161625f8b84bd62c327e979527d2822dcfa16e60cfd2f45811e4b85cfd2f61a7626141899bd5649c4052593c543e64b1b0c34067f0b29658946958439466f1fca597c28c7fa5a0e9f1722a2946f858c380cbc8b87f24e6fa788722c5ba5c8e9bc3796e1bdaa7f9f82ea5cad9be5f1350cb41774f89a4253e062acb389693b13a79bc2547d5893a8f2be4e10b44e7293a2a81116538a757a946f2164396242d029797c6424a4ba44a99790724b0b518911fa36a85ca24452e3625a92d2e2e8705d509532f24e97a4aa089127ea111ea996c4cfa1fb1b49d071279286f12d37d2e2f0b2bea588f22c964388b14b85c94a73d9353942e9468f21c8aa2cdf2f52840e2e8a872cbd3f24b2785d748da06504c324e8ac960f4d09fa8e2a4a51b81bb52ac9)
(br 83
(k 9 13 0x20652dfb1712b9c8837ec4c1f26bb18c34e8b172c74455219385252146bfe26474a78f950c4e6eab22a13f37146588c1a5d3e0614b20e770313b90d6c4e982306064c4a5306432b7f8979fe9725e90a4ea50d63fc833eb04a0a5e3951b1589c64959ca4c481bb48d11a52bf62e2067fa552f8c8728a31ec6b22e5e8d25e93a568391a76a562a22a8d11a52bf626c908f56cf64587d2acbb1764256c8b1075063a1ed072964a2ba72d6e3214a4ecd423556e598d2c1569d988fb213c84991a8b11a3c88f8387dad9ec3553a1aaa550aad2a234a11ca1f582830792369e1db3b0f93e90a1f62b4f41a2c1ca79234a7a0e964c48ca622a63b4f9d87d12e3c8a53fd1b31ad9ec7c84abf419c7149a3662ab588a11f44e9828314a8a9f2ab2729a88ece460cd6964968e1831d9d8f923a3e91a286bb1597a2c6a8fa5283c9172146aee270f)
(k 9 14 0x3fd2f131fe9ba2627caf3fe868314a40c8b9874324f134b876a362a8f176165162667691a47449c94f27b04aa34792ca2e0e484b111a4ec4ca58f645d0d06275410c3a188b2ee271913a2549da09138ca0c83925464f64744952aed2768279282455da217374bd868d47c3c8787ca4e2e859760b98acbd1712a175630f458bb13f4b93fa59250dab907536a561f0b61846ebe8e9ac5494c81a362751d1b616c304b5570fac84b8e57cc5c475313e53a72c3e96839b87faaca517223d872f01873785cfcda4662a2bc9ba32ab52a5420dfe22d4a4662ab195894a1e9d12724e72d2e4a30e2a22a8b87d34588a37288b87c760e23d074fcbb20cab11d46d26455565dc3c938ff1528fa590647441cb48a23d771716e13a9713a469aaa9498fd47507454f9518a5283153e5563f47ca826d47423e5a3e6828d5d9bc22b2b3e56e1f2b74984b5526f27e5b97c49bfd4625aff43c96a3b3f5d9f48a88d87896a5c2e91a3ea3a43d473fd0715588f921f155583eac4ab1f2a50ff4fcd68d5da2c4b90745412a8b28e969b92d4bcfcbe22b2f1fa9b86b42c8e91abb96cfcde12d85a5ca3a7f152ed1e2829a95c7c88b8ad1c4291d2351ebb87b0e26a1)))
(br 129
(br 83
(k 8 13 0xc322a3e626ff11a235228ea022cc869ec3da35932f1174993e61897a2e8d435e24ec9b12f3d92f4db0e1e12f46a8c43d8627d0f9d887a565e7b64c1c5d92f3d812a469ee1eb10ab42946a1324aa26eab2262948d97b247fa3a8ba26f10ab898a511a7b588ab4ac3cce23e8eaac55913958ff4192f4fbc44b8b198855a3e9899d4a838a53dc3c0f73552b24f226eab0c383c3d3afd0478fa9327d0644d2b0f6c313e9792a4bc4fc1cf29b8784acde67126912564da7c4986f4ec744ea0e0a3fc93256c31ed2f07d4da9430c7b464fa27c7b2769386a559244d6b2d6ed0ceaa893c7ed74d10d4f9513e63f5712143d1f769faa509f3d83baa73933882a7d1faba7556c1)
(k 9 15 0x2ec6aa365193b1aa7eaad062dc8f16e83958177417ea951513a5b8ab6aa36f9898fd474b727693839bc13e879c60e1ee835b87fc4c4996f07518830a0bf4a37f9265bc4d767d0fd1f2d52de3e2371513a275aa8dbe62609d5bcac82a6f1b2564e626bb4792f11eb11ad1b83b0c5d90625c83a8c51a547ea94c23050708360c15da047a86371508f4bb044a61a7894111e7b87c1d86b910f3244fa54a560867354a31014dc87a3f1350913648808f989a853a7badc20c3ca961e44d1f2dd92c109f839aa1925361ea560cccfa26ec928c4bd0e295562960a64adc254a32dd930723e42c9f9b8a52865050b8fa1c909e61e1565c9072b04eae68290c7e0a47cb71f592c1769153047e87960c3c304a3a56fd87864b065f131da479462849d5b91925c90a36f96a88f1569f25f0f0fac960cdc20a9ba8454aac2569a76b250a1ecc97e8a913af96a8a11f29d5b84dd134284092d3aab325831f21a10d5ccbde21532f648b91e49587c1d869b12b4bd4220e6d20289bf54a49d071826d3f52a2272f10680c9d3a20a8f4ec1ed932f08f227079d8c997864b0616304f747c89c147ba26c95bd04fa192fd0fd355e264984609aa23afd355e23560a3f4c1649f46aa5e276c9838589fa609ab1d1fa60b247e9aabba79be2e182275ab1911d9782569b1f95c147e9aaf1089add426081ee9e1ee3e97b052ac9618c122e5252b978b7106c18fc142456e5192f245824bc8b87b1be5ea34ab25dab3))
(k 9 15 0x1ae2e99a84ab0a1aadda9b0fd0b13eade3e3f5720d5908b73560b2b4d88294ad553aec8f8a383883a4ca35c84ab042bcb9a1a2c838c943d82ed0c943d829594b83ccc788ed6492e3260ea34dc2c25a9ca6a8b92d4d682fd0833eadd7611545bf55614c8386b42d332ecbe6f1568b1124ed0b4ccbe2dd2e4b5334185f5d9f54608d295fabb1422d835a94de2ed2e21a7ec550741a8d721728511aa3304519aa548c9608fd354284c99693ab712e4b592c1a09f428c46c1c78bf57243c72a5c25a7d52b25821fa4e8833ed056e8b4d8e532446ce44999255b043251a235423ec1c305465db548aa8247d2f9ca6afd53c4c11f078299222507508529dc4c460c7dda9b558529831720e2dc6f6490778cec52982ff05298347498fd354c17f887b04f110f574faa15ba6c1531d929254d52d505fa2931d4d487a3f416a822daa7726c6aa9d4a23e505fea760aae261aaab14645a3c494a555c4c3791d44d2549c1c0de76a951e20a8f6088ec14f18390728292cdd46b9057a4e5611eb90ed1f526c1878b9468b97887293eb91f44f92652c954212b60bb5569b85889a3e8920ac111647e0a78c1c4c5560b7879e28923e4e485879e3075c86abc47e91f6aaad52095214f30f41447c47e730f4e89f43d131139ac7d0aab60a6c4051d8299243daa47c4bd370f608f13250f838d541c8795664b0626a72164946acb5358983591643d37132270b9f8d546d0b9889d3f485aa71d83a85860ed83b24608fd8ba4c54872c9480a4a419f5421f476aa592b72ac30e9624d1730ca12a5398283da924a9f43083ebf5531707b4abb45492ac364861c7d571b16e24cb74781f696b75089ca0c6096f4b6488ec5ca32dde213930d3ac155c4c3c4a118247b269655c2d66f7)))
(br 97
(br 123
(k 9 16 0x43d1685c1c4e5259192d858fd0f6b78ec4c3548da7e3e0bea33f4d589cd43f4d52dcd6224b725e271706b8385063b0789c0c2ad43284918b79f9826b8986093e2856e6b13f1b2ae3e10590a7c4de3b0b1e282a1e9184193e87c868640d428b83ae412d85a46a1247059c93e48d0b41c4bc4e3a24af110ab98788fc04214d550c4c19c977e90b0f1aa60847d56a9284c18da7e6a4bd3f4742731b60a7c0c14fd0d1f8dc3c7888f95f4fc149c9318ec3e361166f13d0f91c1c48d193c6721ab5f172789ab3f8e8ab2e48daa48da2e1f13908d525e9fce5011aa60a7c9fc4c9b9e22026f91c1cb69191826ac14ab4f9292ac5bae491b563a16a99354b780c7e0642d0f28c216631b11d8786f43cfac121e3f48e8fa4dcfec1b3c4c89a163f4b787860c2d3f4305cc8dfa2e4b5608b525d6f1f72a6c47d829088f86acfe3b051370f54a2e08560c3dca1929513f3d8fd23a87cfd36a9918559aa8099295050c7501919257893f48d35879072527b64aa47e83ec753560b962611f3d9372f136b720a558ab8e8ab4f9ca64b04203234dc1e06a70af9188995624c3da053550cb41ca9d3f92e2733f1ed43232363e91b50b25fa48c4a96b4515b59d2f859451172f41e464bd6a20253c8d0782a74ab11d8992383bc4809ca4bd1f648c95785b2ad3f1b4c89b23b0b0fa2264fd2f85a5d3b1912a1d4834ec144fa3a27c8112372a557227d3a0fee527e36b51398991b4f91d2763eab11d4650247d1355857a649f1059ea5636c960864aa4a112e26592e50c9089a074b54a86522a4a18d9f44d8fd8ea728091917280c8c4dc4d2e4749f78a756eb3)
(k 9 15 0x1f23e464b95763b48d13e9d2542547ca149d30557370ab279764bc64468e53052ac98182d9625a993031ca40cf93956a3e542bb1621ca8f5da5d6e12b3f1528acac2c65af9232a72564fe168dacd5f1f16a47d2e1771f1768f09fcdd025ba7c2869747896be51541abd422848db242d6069f04190f4b5091508340d2d6a64abc1132f96e962272d85a5d6640c81c642ecfa4c51546b254f171174ba0648425546455162e4954852f3f1da5787ca6d2f33047c04953792f0312b81cdd6a4fc54ccc29c4da5e530364c1c9ba2e297377c85892af90957cc7c3992f3747a0e0b78ebe62608b4b93e830a3c85170717625d158b93f455078191523a97a6a9772a3d723e41565cc7d0e838ed1825b1fc2d8fe792566e9f0f92563e8994340d561598fc0ce523e4fe273528e2ee862363f215c82566685cfc58a3290c0e6e9710750e4240c8d93af93950e2365cc8426ec13e93af913ae558add3618225dca2544ac0c89a3e4f4e840e3e4f5ca6c6aaec909f24c5ca3948fc0d2a11a9bc84954faad4f0f))
(k 9 16 0xb187889a7489bfc3968276a2f374b887a3f0339487be5564fc9bc0d1b1ca1622b9f642ff1375893790a270f13e21dcb1f5a81f5ca1ad3e1ad023fd0f45ad472a1e47e06ab5392123a4fc6476a2e970a772aad7202832d9fc4d3a97089a764eab59845c4c8190772966a30972563b67ea989883b94b35195c8194e599ca2cce59e8b34ad17898e529cb3519a5923e503232648b94ba97170b94388bae5630f07cadc7fa7cd640c4a4ab23e5af91fee558843d2d7c89772ac45796a558d53fd2f21568972426f2471713eb55cc7c22df21432d15b2111ea90b525d5a509154fd1ee57f8a908f5a94155be44767e46df2a15bc4c3c88d5885088521d6af910e58b956e13f2108725e670313e908992d562e508754896ad5cb137f84d4b54fae44f9fe25c5691a875cc844b5f27f9215cac45e48d1f5fe549f31387a6c3250e9085c992874863e4645c87d47ad43cabe2eb309f2cd03a7a2622c47be4b325c4687d23682c929e90a271922a89952728a52d4d559d2c44cd53f845b569e1aab357c8e2e48ca9192e54644d6962a646396b71713f2107286b1f6434b45c4dfe246a0c0cf926a0f6c97286ac8df33d26a549f272c4c5691a5c89f5588d8cc863e22e819522b5f2870d53e8d5988b911ad58fc843e845b55f222d531387a9d76f3)))))
(br 92
(br 131
(br 105
(br 134
(k 8 15 0x4292b3f2973120a4a8a723c88a0a930f29b14e5b9d68b6acf44697a4ad1426c85a3d2b511ce788bd16e4d95ed53c85b9268508550b556239d0b1fa78ab3174a830de33d085789cf4582a0cac845dd6d5a8878c152f4968a75085356071d046c548535562256c34a84a94e2de954dcc6460b78a9ab4d137595265e0a924a82a15263d892a15373f24b497385892ac32930575c3c07545ac43aa4aa32888bbfc8bbae321aa5d038a5c45a9d0ab111612e75d162e954684994953562850b7458b15384b916b128e2f451ce4bd6e22d6325216496462bc938ba55e2ad04dd2f5186f59a1c938587ec8cad84b9bc8785cbd161ec8b126549aa9b11649b1c48d2f37abc3fcf67583bbfd16b7998ac9e4a192895a67050a2cae0ae71172f539450b175cc44ad4b7e8b7355d75111b42dfa4f53f2c4b775d662ee5)
(br 114
(br 83
(k 7 10 0x42ac4739e6a513a27482a1496b708f9ea3a2856290887b167d82a4c5b89340c95a067f8b859adc7ea1e5e1f48791e27a8197c643ec841f52640c75e68b0529631f7386f43c58c7de69b09d1aa7d5b89ec6449c9424cfb21243057382963e3ec85e62748ca4a8a93d829f62eeb)
(k 9 21 0xb720a2de3a9304b1bc7ea1d464989cb9c7ea1d670b06f1fe469ca6210f5b2067f12e47c2e5e8b296919368589b9588a96f4b46c4ebad2b2ce4767e95a6e62254b725c7992b0f74b73a6e3e24e2a4951e49d9f98e1ff3f4dd2c2767eeb1ce4156f1b0ad8ca2a8ec2c4aa3a2945ba760b2b4790b13a4ac04485ce23d6eeb59915484ad21e8acc48ca2a8ea84918eb97acc9585ea7b154665e8f45875a368f24e8dc0452d275b82cab43acc2d54bc843c90e518b0adc8f0b724cf222d0ed59ec542de56095966b78d974d59ec142852652d21257055b885bcd471d3ed04508fd12144d163dc1497aa6a0c54fa285361fe770fd414b26f7388abcc2862aff0de1f5fea326c799057fa4d8e28c28c7ea4282a74fa274a67b0be17cfa930ff3da0c4552122a90cc5fe4550587a2d6e454fd1234dc7ca089b8f9855f33039a74fe2728a9fc5f4988292b1f2855e274a116e98942a3053d5f8e962b739cbe938d847e729787ea8452ce5069707e9bc7ea1cfa50a8c53d3f3ea4e1612f1f0973ca833d16e498af47e8b1916e25c9328d7a354389aaaf2de7b15024e7ab73ec15d6049d3cff9c8939e94724e6297a5c4e97a8e9fac71fa4bc7f3e9215151547662b745c5c82a42988d5415214d9054851d10b43acc9e93d9093d828938ea6dce42c7fcf42b61697c64a0a9a49d394e887236e71ec939ec1428d271d47885a1c1ecad9092b2571d47a4d5eb511e5789b0790de91d04b2a35e83f516a128c4a83d9b4fd50abc579464db9d6211e7ec2c39cfa5e8857ea8c918bd3f616af1e691a6d0e26ca1282af11d989423eb9c475ce26ceb4ade656463d2e168f4985050ea9262479163ea4c2ccea428504be931fcfaa30b1368873ea856f25))
(br 126
(k 9 14 0xd5495012162dc414fad58ed248592f42d1e1372947c1bdce54d4522d2e5bcc66621f2910b4bc7c4d891a6d0b4bcc485a3d860af4dc8c9caa70b21e9f9e64abd0938e84acc5394bcf644d234594e21f294bc8a9014acc49193f85ce58630d2f1464d90f5297a30c196727b216934ad4c30e0a2163a97a174992b1c5b88294259a54bd11e59a942cd42b70954794293928205aa39d4ab3539054544d8a4c152f53926852729d13647af424d8e24c9d47a55872b1233d8cf45849a6c2dccf8ea5e21cb127aa553e468b5388b23b1b11e4bd4f2b21e979132c63a214d523e9591a6d87030fe4989d284935b89314ab30794163e599428153882a74a10b1318de9524d5e21c92a3a9328c9ea3aa123ab38d89723a2564a7d094a72734b89525d071f1863b8972989541a8467901438578fe4bb549ca550227495a02953794ab3858b728c85a5c8a9058e852bc4a3a7e9cc164a3544b9153554e8d19e41a57059e9f480a3a1fd2f6388aa34d510ea5539fea10873f8f142cde29419cde9567acd1717)
(br 130
(k 8 13 0x12b469398ea7ae70973ebac25d1a27b333c51513d7fce4fa26c9712e29de225cb77589751dfe7d90a2c25cfa8f87d47e2e1ce26d9f3d1267d0e730d371f0b5578c34ea3e56952564852b1273d4683da1c9729c4e5014394ea30f6739011d53ab73e8952349716ea71ce85a0c2de7e7b13a9b8f88d10e8596443ceb738cf2de9a858834ecad1ea923a10f53c7c539868f468a725685a3d3a2dc5b93313b3967a2c95a3b0b0a524d4d95bc422e72ff3eb1c4a96a2945aa2e33d16951d623cb529495959767a42d153ac2a67f255353d0eba4873bae7b39073cf67f01073a3d4a1ce8f4acacfa25cb58e8e71ce6f1cea507b418eacf1211d7493a85d80add3ab3)
(br 142
(k 7 11 0x9729c8f8989723d7a1264b9f5aa0f68f14b90a4d6a2d46a9e5370309ea04c70a75a89b6ac0cbd3c91721645e2abd5186a96e53c0cc712e1f526bd58853b5422d4eb54c642f314e4985aa3c4fd2e47af447b1c5aace1612e8523c1d56eb326247ab433d5230ccf81ad45392e9883cadd1e24d42d5458a922d2509392986bd1862a526b50cf48449cfd525e8c381b5536f7)
(k 9 15 0x40d2b3cd01222256321171990ab415e47bce32bd24275830d2e45c85e62f52b80d3475875a0690a2cbd11e955691723f2108b47c0de61d63fe972140c29cb5548f745ab42bc8fa5a072b8888da4e4baf46795e93cac8dc5c1fccf5092b478b533d670380cf40faf39082ec052a3ac2550f01598f3405524846d1e645e02951ce5ba02b32a5aa294b12dc24d4e262f15bc8449a628f8b53c51e950af16a8f4999e5056e23ca98f622e5eb778aa55a2b50f21eeb21661bcc8b84793651a1439e7f75a0c04116f74290b3cc6d2164da151e4e50159c657b2515240440bcdaa3cd4a21c7f9eca54a92b18ef3079c95524ad66d5242b51e6951e64ac2dd62f352cf4da2a421de6a71024fd5290a8c0f353c85168192b59b5454a5616f2127b1775819c4bd1c8345c8414e7241c5cc77f94d2a44b94d5386acf68f2179a94799fe1e7193c54a1e6a59e8ff18e95bce9a953e8971fe28ea779cc44b897bcd4e7d1e629cf21629712f79a9d171711e22d4f031e6c70f66aa260f645bcd0ea91d69592b4d92140cc73d91e3cd829546953107174048584aacc938babc3e966b716e23d163a89b24caf23e56f111645cea42c20cfa47a2ca9ccc41c5e7245e02ff1264d8f624e8226e3e11695106a3638a35b89ec5d411fe26e5e17c9b9fcc44dc7c4a8f24fd467d4b87b22c9b40d2b47bcd7b15))))))
(br 97
(br 117
(k 8 14 0xb31464dd0f4aa3c8c9e25361e9f2f44f91e11a8f9e8851e49f162458f29721e538a34fbc57b1526e07990c561e0954852e53bcc12f4f5413c9f4418f28d908974aa7e32d508f958958c88f27de21d423d2b2b738b109d4792e9587c34495152d66e25cb54fd0d8c89f22ab111e49d3ea312e479154953f2f78847a550d08f4a9631513e7b92b2587bb4254fa4683a92ab37685093a49adc2a67ea70b527566868ed27445539afa4d2a8f958b712a8f8085b92e27437cfd4ea914d4e54947a561e4349d25690a1a8d2569084ecad0d47a7e9313d16b4d3e93a1648f4351b1113ab727e14f0f20e564cd274ae1aed07d0e247982ed276560d5a49f6421527d2843c53ab39f92b4cc4aebf3f869bd3f05)
(br 115
(k 7 10 0x4fc5497a86c3c9fa1aa312f8ec0c82895415fa86847ad414f2f4292afd0955153a2850b0d81cac4150d17a678793f518b510a4ac344bd0a4abf6069b09d8e89592b0d13a5492afd0a4c3d2a2dd530539849c1441552fd11ebd339390de10a5ac0cbd47c75471b)
(k 9 16 0x4bd2b25e9b878952574591bf44a83c897274793da561e4ade2ed0a94593653848e72c7828a4c0d1b206869068b11a22a4ad0d8e9b87886c6c3d89f95c3c91895a731b8290522a4aa0b0d87a2c3c8a693b0f4a84ce930f23739079a6a8aa484aa3e732b82b1c458a49ec9c8b5a4a2e1f037684fc2c4f8b327ccf1b2364acf64d93f0f12b76c0c338f242dfa257051e5dac720a20b1b4adda13982cacde1da81cae46242829c4908a12750d82a144ae0ac741890c550d25efd25eed12b4369a9c92f256eda4c161e8b78b3c7692740c9f22a4845d8ea5c22e7e9589781bb44852e51a07375a89749c9ec5c5a822d2ebd8a845a5dab2122a255dac7137038c827a979f89085f9fa5c25cfa47a2d7b15047ad6222629725e98a2d2b8a8a925ec792bb5e20bd929034862a454549432576a2c5a8bd929210ce45af62a40dda9b87bcc5ea060a163c3d261bd4633c875990316a87c741e46f90c153e474f31034852e91cbc354b5989426f0f14155250b3c4164287a3691a064fd211198ec0d23b990146c80c8eb64fd21a197c5092a4e91d4144fb56428323a798b54152397820d3a5a9c59eb34583b5e72f33c6aa3a82c8476a0a8e882b1cde1525e9671d4bcfc27eb58e9192333f769fa12e4651d37cfc4987d37c860a9f858f125cb50f17684e9d449a1442a360ac710f4290f4b9e2bd1e68e9254753e3cc5ec752e16b1d3f5052f4de494fd4161f3f0a913f1d5a9236a90f4e49d4760b211239e91948e3a3c48e93eb523b2376c0d36f7)))
(br 103
(k 8 11 0x91a1a414e7928f113b053f4919fa829e30d9991b3b43b656f71257eb1e269b22a8e911475da8c8833f495bb5e229cb522644e7695bb61e4f4fd4348b94e5ac75ce4740f27141bb5190873f54f231334684294a4acc4f216549435db0f10a12b3d12b0d7692343c91a0dfaf145c0c474458df3904acae4af782891bf4869fa6ac0dce23690ce445cac82a1a7e9053f62e4ae4a951259591b4ae2a11781ce5faa57884749f8d92b7ba06a12263de564ad398dc142763dc0d064f91b14b3da54f795bc5da1019ea3b032560a54fc6d2b92895c9c1ecce2953f1b82bc490a5627d2126e91a972b9288f27c95a4e3af70a5cadee0ce378f689cae3610e4f9c4476967b81bb56ab3)
(br 99
(k 8 14 0x11e869bca106f8e9053f4e57f88eadc82853ce5317ebfd37131fe4f90d396669291d20a7539446a7dda4743dd3e809cb1915e4793e37c140b26f9588f4fbc526139474aca92a0b94fa6f1ca970ed4fbc48e92613a6f24dcaa151c2c3b4e549905246e53b56eb307d29e1a2769321e978a7d1646a7237177e82551a7b0434f6954dc3c4aa628883ad161af176c0c22e1e5152528a92c8c92c3e3a43c90a164869af11168d0f6255162868b8c87d28c8327e7b11e3e92a8b78af62a1238ea8424c7b2de8b8e845cc62a1e4a112a3c9ee4b0f0974e88ba5c459139da0d7a093a5dbd5b42c1274b45bde3b197291d28a8d115494f65243cc95170f0b129449d1e59a54f7a48f713b5192a97085d9e827972c64a294d1661851e958c961534a32562a093588794f9f47b8f2a50479eec624e6e1ed669592bc5daf3)
(br 115
(k 9 12 0xf3072a4e3a1ee6653c0c729034fc7b0de9b24b1b5ea8c4867a2760a07d8dc144f68299c6453825e833d3ec85ca28cd53961a4343c946e51361e546bd92bac4a9334957a2d45a8e547a1a931ca1857aa385848526b52f492a3a1271d90b544f672999439094b1265d28e3ae5799194848ca433d099cf63290b948ba424e9173967b051aa7284aa3d5a5ec948b81e5274b3c64b0d75abc9f8b54d88bbf490b943f5823cd01395ab3f859251ca9fcec72a46474e579d2c8ea1a495ca24a8f23a92a7e9616a9f1be7f0b5183da9c6a91d4852572bcc5a89b2f64a1fa812f54e24a5acfd6313a86a3b4b49cac3562e52e4a2431d5ac2d5e232e51466ac754f45ca727a7289327e3ab58182832140de629cb588cf45063213a20c799e8973ed0642e513a4645396b2b273179ec146a9ca3562f0d2721cac1a58e5039b96de27cf339696d59ea1a2bc27e96795ec95d6b3)
(k 9 15 0xed04fcf63212752e32879e63ae515e28c8a9e5034cd1626c4c4a0c94f28b8788ad043ec744561e1674b4ccb5c85133de328b089216829b4b84d933485171578af413e87a561a7691972827e1a958288b1da8324d6a041c5d1f0522e76c351a21f110da4851b1513d4181bd3641c7e4210249cf5cb1909f22e8ab967a22a505532b45d2146c144189f107178c8938784186f49c944f9062926f72cce0b0d6a83ca0c4a61a9322a92bcc45e1a21a7b28c3c9c62af15e8435155e8b541482cadaa6f0b5478bd4b8df0b00bb3d5350252c65aa15f155ebcc4b95e282e513b0506f2760a76ad58211e5783cd05cb1914e37925868973ec14414fa23c2be56729e65d9ead5aa931ca0da57a0c790fa976a9da0d58b86ac961a4e9bc1be824b9f4a70eaed8284abb43e898c5ca73cc55e2297254144e60aed11504336c9696445199e8a39f60ad55aa7d661750d116ad22ee522a76880b95151aa72879a2c935ec945e9caed12576c34f30f23225672cdd0f86a844c4b38a88521e7986bc42756686876d05ca2949d4f84f9cb3d16622c974f84bd044bcf5ca7d22e13eb39292b27c37b96670d6ac156eeb))))))
(br 137
(br 103
(k 9 17 0x2ce4e69ad42ae4e879a6ad1274e5a6d50c163892a3c63b0454b55a625659d7c34c3e9869d888c760a0e4e14e4a952d3182c7998d587835692a908561c342929ca3a8f619254db1e37050ea24d0a0f6a730e6a0eec112e499391d51f1116557d1f1b5a86194f1108553ab61a4353d1393d88f95a744789ca7a8f61c6c4ea3a9eb060a11d4d4ee2b469c751eb50c146d1d5aa4c8b91d11d47b4d6ab36ac0c8684b94247aec285aa8305da6ca76a888a7442976a4b54ef0d13a4d91e1564dc961a1829323e2e95292929a624a8f2dcd59e91146ca4b561a46d114eaa60a39d0520a770bb20e0b1715a88a2a4460aa727a4e53d60a2a24c8c93d82a2a8f6aad606eb08d90b88a3d5218eb70bb3eb04b58a827499a3672c128e5b98f1b04da76729ea5a13aa913a3ec0cf711828c110f4b66681ab44b60a69c461a1063bad49b14254936d304f52d8ba0c8726d022d51754aedaaff15a39c54b4cb522e2d4d381c042b5532d6a84796687a56b52325a8d354ab64a136a90819528f888932ce36b511e13735a4c6987550a6c69a3d52d58ebdc525118688f4a9115482dd531b7f892c5c88a4aa916a284ab5bacdee12ec110653ab42ec8ed0d5a1dd830f097d256e60a230581bb4638bb5291529c972cc639ee9b0c74baee4611ef71770d0957bacd03558ab103a4c745998e23cb713a7b13560aae068320640d17548a4a35174958e59aee0a1db0331c12e2daa60630d8ea705384acd5da29e630314e7fc35563b576770f6989ee30d8e26aa786a6e1e26ca71364052e9515a80853cd61e5d9dc1070b1ad2e53885a95771714a4752e1ae2e23c11f47559dd8628e40aad4f0312a5293a11e5b1ad4e29c3490246b0d36c708baed4a4052a0f6834eacda6fd)
(br 99
(br 126
(k 9 13 0x9304dd1e1ea711d2ee0b17272a49317886723c98a2a25e8d60a6e1ec310b52a6e10150a4b3f47e4648c5bc74539234db0e1ef709fcd62e2954e23a20d1a6f9184f24a8e8a722e5e22c4b94a6b2ce7e6f1314a931528b0cfe2a2964a8f788a729e494b683236c314ebb17a1dcca51c6095d2f5395d8aa2e1ef31493c5463c57648d061363ba344dc3c9c9064be930512a4c47d52bc49ca6a5260a14b2b78a4625c52bc4bb96d3d1641496bc49aa5a971354b52e4d646838b8455e68b26cbb16222c9b97c3c9c897a9693051154682299d4af153bfc146ff3792f4394920c12d3b1d5b91d48c5bc3d2f0834485291a674d89cc8ceeff16e4e5351e32d7fd3d16538a728c97a1c52adc5890e52c2e4a22472a5c72a9460a0ca712a22d2b52ace2e45423d424e9b420d3ac107785a5c88a462766a10b1148d0e51d1148d1a1830f1ca8f40a6d86d3)
(k 9 15 0x46c29622f116e868a582c0c28e3a236c3868bd16e888b392c35e209d4ce5e8e92f9692d5baf42156e30e230d0d30debd9cb9602136b744447892a3da64d83b9bc0ef5b979f496939139adcb4fa4b64a8f51a9424e96d6e5e0fa9d5b92513ac324e9692b9ca4a7d47acc5291a08332a3295b0d3ac182b9c136b728d4a43e4a0b74d912851122dca391c963a10b166e792a3c5089297a8f73a8c21e73a4e3ac172bdc2960a34e1a2f6361f45d83ba9672968a54ec1473880b9c9cc153a585390ee4cca645a944492e418ee7d96b948083b936f120c4bc065a1a7011a6838a88089b53e2ad30973eb9dcabd2025d89721dca88c354609745d54699363c50145a94202d3116835ec5434cd64d89745c346991626e5a116a525d3b055b887a345553a22d1b0509b87c344b50d4b9cee560bfc3c46d2ba8d8a90f39c4b9464787b8834e94e8927e22e1e9742c7414e52a2e1e28dcf25236041d75ff1914f585fef111e53c3d17155e822e1f1910faa887d74a3a6ac38ca74739554b841c3e2a23c30c8baaabb0f8caf43de3223dce25ca730c5088153a2c22d4e5093a9387c75caf3))
(br 115
(br 89
(k 8 13 0x40410e1ad2e7d96b4c729e7272024e52d82bac1f4ae35482a3ac13587b53c0c41582a585bc04f16992547460b95ee25cc1355d71f0754960a47493c065e1274e53b055b92d49d0127293a02d325aeb6a8eb799bc3c44065a78d2d462d50539485a8e4e29c7d0fa27272dbd6b2d12b3e92b5ac9c5a8b56a8b59cc0492bc5a6354e509d0939ead47d9385d1f6721023aad4979f65b0524a6ac35d624abd0ab8ead424e3a0b5a5c764ae57b88ea0a7288ca3ac1126796a9f45ea0a475cac314a72a9c8289ec15ca1ec810f23ea4c758ead6068f)
(k 9 17 0x11b519d65484988e9dd467d81b544d9034052325c7ba0292a954624b0d75af425d5a5191d5b9053958247daa07f0da56a3d821fc8f75b9475946294eb7baf64a40c4949aa4af33c91d1d7257baf4568eb7983dc3c86bac879d67f6a842ab43dd0342c7582e5538eb1d70314ae508f8e8791fc909dc8711d40a5c8f72b056aab0ee1313ad2a770ad8697a72a3e4a12a7720a8ea022965629485badca394ad476068f5a8bd3942b5d6448e552c5c86886a02855e899a9e857284f54ae52b52a6f0fe1fea53acde17a7f0ff0b3ae2e8321a5e925294eb72a3c266ff3d8ad3942b4e596b55123fd0560872a3dd67751847c1482c0c6aa4b0d0fa519013ad3a52a4abd5b881c148e880cd672bd4341ae72e5072af672889823ad0b56c5d2e14656af45e952d510a4352a7297b25101415214ad52405057291d11ea581ad536355050d5879d678c3423b0560c0c868eb829053adaaa91aa80a06e553b4c4451b548a32571b202d3868f35e9270fe47c6d013dcf3728f34150d394809e68297a25a78c461a404f73cdcb5b4b8475ee8087f1dc8da3e06b521e46e06809e6bd25e0933aa3e36808a37b9e6e5988b721a5e84e8ea3ece5caa33c472bde461472751f0310f4ac144f44b94f1d7b8538a72d51f1d8193d82b9582c3))
(br 105
(k 9 14 0x40d5625efd618e526a2ece597bf4eb8b80ee8955b5455bac475566193b48d2f8692f295cafd87a9c29d5a5288baf453ab63a23a9d8289591e53cbc45c5c48d2f428ad2949d5e847516a781c3dfa12f598890a997a1e8b21e8f6a92f1530f4ec15d6b716e28cb72b54a5a85b97a850b3558819fc55a3e22b58e87f47c8f08f44c0422d174e4fe47cb423cda60c75aa216618ab8ead48eb548ba16255564844591ea95bab421d365988e9fd462b51d23ab35b88eadd3b1670b47af64a2468ea16b31239c8d58ea5a28cb72cc8f92af49c885cb53d528b7272a327a9c916a76a89fa8ca72568eace4b177ebdc5e95a26daa7e860ce485a366ac043db9485a0c304fd878bd436023f5caab0d53f5171fa40daa8352952bb1aa182770c13f4c33f9991112333bf42ece5528dad521ac1458c10dad51caa15aa6d0e20ad51aa8583950ea95d9f42173f3b8ad3f42ba9452b54295152baf68e3f496b55ee8b25a9e95a0db012ecad9f8c110f1535606355cab5478829ca45d7b3914a9a9551168bc05ca21645cb4e52670d97ab45da0a11aad86b0486a2e13b0545c441ee06728ad2ecbd9988f17a48c43cb5ca394bb86d3d160a54d55a729acbb8bbf52e0d6bd0ad40c8a93347e0aa93d856aa44baf4d67d0971aaa59cc5c5283e93b0527a20ca53eb540836aa962efd106bd9c91541454b54fd10a6ac361e356023f50d0e229642d556a2d6eff)
(k 9 14 0x3547ec5c559e22d5363f4ed47aa44b96ae57f811ad51aaff45c842354a2951660c5c6a92f52acce5538fd3b478889215561eeab1eef1115a08f74563b0f4591549cab1fef15191727e52bb4458ed5067f151ee45a2f1d4baf56ef31463957622efd3b56e4548a9da26dfaa909b9f84ea3d16bd08f45845d1d36e52dc26dcaa7878878b379c942cd8227a9fbcd2f1d0a33cd0f92af4928b54963a8788e8ab92cfde6ed05ec9646136bd87bf44fd034d83bcfd5615281c75126082f48b8ea026f0bd03aa6d6aa98ea027f918a787b5455894cc523378c18f89b87851c8c225472d182b5116305370f3f8c146460c3d4e27a76a3ac12424de3a8c898c649fc761ef321e2f4651667d96bf52ee57bb0c3942ad8279bb5ee1aaab45c495154f63ef30d586956798549ec2b4d586aacf3878d53ce2ebb538d5095c15aa6f0d58ba3c3c57a86879aacf1768f76a82cebe495398bb560b3f139045b567a4e9db032a425a1f6ba6f6aace0b2f10d76881aac9320a86a2daa434ed1261e516a713a4588b3b52e9b5ec3d6eeb)))))
(br 128
(br 89
(k 9 16 0x2d51712572b1ccf0d521d6e22e61c8cd3638d367c0c8f94644461c1425dca5ecbd6eeb17a6a84bd8e4be6efd355425584b95ebd15ed58c819ca5a32bb4fc5caf5abcc52a0a2bd0b0d33ba572740d6a1d70508ea0b2b9392b75a06b510b6390b698c72bc5a92ad393879255d7254788ec0c5ac8d17206466160fae591a2f3909f2bd6b1109f5a84fc2dca4b54a3ac57c2d7b25518751a675c14a524abd256979038ca468f87928e4ae55b84f52b75a3ab50af22ea39aa4abd7989ac5cc324abd04eb0e461772f8f87928e16e509aaec51c2e4a40ca5a56c70a133aec41a8e2ea50c795a4e9192b8f91f14657c2e4a257451a6959e495a862e957e8d324b0b0973e8972567f230a39194b216a3256af1425192ad313d408fa44aee2efd23a8f8bb216a31424aabe4a15e699ad0b13e4f54abb8b9054ac95c744ae2f3d5ac9c28e3a1ad0b2ec359773d8b83e8f211e798bcf46993d3cc756b036ab9c828d35a896a3ab58d825e8ead59e294bd2d5cf2b3ac0798eaac55cad6a5eb4e4a11b729a68727c4d9d6e75191f27c73af45ac75e634c8ecaca514a34e4abd25697a3e4163618e8fd04509372530e46e55b8f34b4529ca929872314b8b92552c92a6e4617a495454a86723d4b1795b9c9192b8bb4dfaf7)
(br 83
(k 9 18 0xbb0bd35444b946ac8d86f70fd2747e92351af498b9586082aa6673f16b2b4348528c43952ad27e41487869334fb542965628c236a220d0257c34a991bf413f4314b2b8b90d2b4fd8fb9576e720a10afd27a51b544ed2b08540c8dfb0d20aa90fd3562e8fb95ce3f48e91fa2a7a95b547e8876aa2c5a8b59293f4ae0aa931deed314613a1e50b118684e8b53c9471113b2f8e923445ee0b728e328b8bb97b9dca25f0f0c33c9472307921e1ecf25e3ca1e2ec3ccae222ee2e26ac313597aeca3918a38eb9c8b9571ce67a3c8bcf4f248d0ed37ec0c7e93e5e8bd246fd638699ac790bd8c931297238ebde562946395e1fa796989296a6ab4def2b1a68b14a14a4b9aca321daa294d310f237eaee2e22e8f92f47e46fd0a7a3ed317ae79892f1ef1f91c76060b54090a81a2ebb31c8bb4c102d38b92f47e06791aa5a97aa30d38b91f34e06878abcc275ce465157fa4e2b45e9cab73ce6e40d0d16ee53c85ec8d273fd4623e8cb95ee1234967ea916ee522292c341f49ea9a8d2749393a42c362239427d869d5bcae0aeb)
(br 143
(k 9 14 0x31c63b3c2d59eab24e9f9ee10aa0aad255bbcc2b55e21a95256819032555ab567bac5a9ca1334f936e76a881a4a5ab3c435062b4fd918fd2b666e711773bcd0e435170ee8b98ea118e868d53f4ad819ca8ba5c7990367ad4638877288d294eb1e69714a873b90d4db9e5e22e63bfc2669f395aae782aec394f62ac9b7e89726daa31ce54783dbf43db548bbcc6a9fa14137af486a355aaf12e739411fa92984b53baac39cde39e4a5aa6c1be821dcad9296a8f4a88b96a73c4492a3c8692a26c9772b544b84bb1ca93953ab7828829aa3557a971ce24abd4ad0379a6c5a86aa4a77799251d6b547aac4155225c92a3d7ab77bb4c256ab2eceb739354b875a06cf03c92a9b81b1c95a1a2f5e613b35136e5256274d31e469a866a957eb9cf61a6cf0894f93626d2ef76a831e16d30c78a99f033cc49cfe4b98e1cb4b1fa9ccada6e71035a92a869caeb4784d92ee515286a0a39cf772a756ec3)
(br 77
(k 9 15 0xb70b787b1c2ddd66399e4fdee21a3dd7b0f0af5e98f231ca25acf2be1b0b73c947b9763ad6e3fd8e3ad0b67a2c13e0f31d819cae75dad419f2343dce21ee57bb0c21d0587887b1e06798bb33c8291b1e71522ad55e88ab544fd533550f1b72a1ad31a6395058db1dfe43c1770d3964b0b21e0a35dcb50f3b879aec7e9aad310d37a8e7e2ec394957eb0d8f230d31aa7928e3a2232f2227ec8d87037393323a79cfc8db9439cc38ec0def4f1d62dc7fb4c5196ec7998eb21675b9c3ae7e2370b20aeb86b3c679ce7bb4c10ee769896a1a72b9e16c79289f8ff72a06d35a8f31caf7272456226ac0d87371fe4fceb40dce1d6b731c758c381b9e5e17630e06e71fe16b113f481b55cf4b1d6798b78198e86cbcf23fc495d6cf0e54950d3f61e69b1c6a8eb43e4a30dfa86b9d2a19e5bbac63bfc859114961e21b2575b9e0a4951d18e4959f430e53f61e3563b311254750a7e8d333daaa11a64150f19ed34596a232f317ad392a3def2b)
(k 9 14 0x5195e67c2d0316ec32067b8ff3dd032d8d62bccf1fea385b4c34e2e27e0613f4b0de4fbf58ef310d5799e2bcff519e6eb0c733e160fac78185eb1de6435d62a4216e75596ee50e585b1c39e1a42dca3dd7a39d0b6394c33e3639cff33cc7858e5759f4799d63cc8abfd0b4767e3fdca45606b56984bc2c8a8d70323635606f30b772bad860af24a49546c7738bb31d9f0b08ea328a9f58e1ceb567c0c5796e16b175d845dfa8eb9c3dd7a4be2b1963bcc2b61e20a9aa1b2526a81ad59eeb05dc5c8ab1de643421719879cee575b0e868f0d35b95e7f8eb678ab24c5da7c9d1e62956e34cbb6a9e5ce3cceb1d615a7ea95cebb1423ad3ec397843cd355b9c69926c71d62b61a22cd36ab3c21667b54f3699d6af4a8e71568504faedced51a62753375ade0a0f349b1caf0f349b4c23afd354f369892a3aad206d567aadee33c75976ff16e285762855e30d3ae715e2bc9f739fe3559e33c79b1e967910b3cc79bad5e30c9192575abdce1cefd1faf3638ad1a681b559e950cf758eb33c619edce176e76a8d35bc14819a67e8d36a8c72bde61a65f1aa8933ca55bbdd062ec19f032ed42c309bad59e8b9fe34ceb04ec456b03738bb1d661a84b520675b9e5e6b1e67599e1aab733da634ceb1ca6ac9c5ac0dce18f032ec5aa1e5093ac3978eb34c6ab3c3ad02728eb4fb9c7e9cac7a59e440c3f54273bcd8e40c26f255abad9e3accf142c71d6e7618eb3cd0b0fd45586c71aa7e9d6e724a73a16cf69a547f8d3738af30c4456a61a4acf12567986e7093a7586b775c146385ac759e23273b1de6415d639c4963acf5584ec143546d5596f0f2624959f1d69bdd1f2b)))))
(br 117
(k 9 15 0x48d471253b59e3b56f0f246185059988c982772dddaff2164161ee712d7f90f39e4a40c8cbfc4159f2743dda20b2743d868f156699862acd330dca3b55a33cb721f250ad67882c3ce55bbb5361dacf11e5799f2510567b047392d55d9e45dfed541cdc4f97672a4a44485c95ce2dcbb111495e282a7e2eb322e1dc4151ec33fc16705608b36a84951182b0c6aaed1f174f891c9499bfc6a8f18d8d52c48d47c5d5e3c478cf52113a5493f05088bc4d34795c1ab05ab892a22f1222aba0d1f1715a6a8d5908831ab0f21f03222f14a92510b111364289f4a9034eb04ab8bb418bb11a14d2b5d57b560a77678ad20b1115e4f8b347b544788f88b0c4a88f09b5d95ed582c95ce1e473942ff0ea428ed30c8b4e91705da6b0c88bb6be11e45926d52755e2849f2748526e67055bcac0bb6a95a977f911304919fead12e4db559e39c9f2b64a1a65d89f1624ab3caf41967570cf419668f8b856982af15a13e8f2b52acf7688f61c7c879ce13556b3c87adc4d55ae7a1895b9e22085394f2b728c304f258947431cf112468c9ce4643d883b5a36422148ca2d6250d46d57f8854942748d358bd3c94642c443590a92ab5e25344fa7495a144ae9ae50b7958cfa1a3227d3ac149493a8e1fe8d5d88d1338b841c664e9d4f839c790a2834fa7452d1e3fd0a8d95c44485fe5262e232e59389ba8721878469071146421e834297f50d1b2195b560aa7)
(br 115
(k 9 15 0xa32067e84394695bf5ca13e51c0daabb1caba90a518f156890bfd036a8256931f2632b7eb4c2ee0634d6e8889709f5d86b42cbb4b85dcfce551c0daa27d2b14669976d510e499235bb95fab3072a6d8e5790b55898c2d235189b0fa56cb491a85762b485a46e512b1f05d9be3e8784ac3cac90ee591a6c9192394cada627d2b2ec4a43e8f3598589b28c9591b95662ecd31762549b69cfc2ac42a6e3626d762569569b3c4ada64fcaf2ec95b4daab3828599a695146255a6ad78c947e831d130b5191f1272b69869bf47ea0b2b5d91112b96b5488bc431cd325eaf958a8da428d0244cb576fd59c5c2b47f93f82b557617a6abf42148d7e846bf5aabb918e51ab0f1114e92b4295af11ca3962e2b50f19e59c5e7611a43aec51ab646205312246aace56fd6984eab48885d9474f7e89d4bca3569545ba23050bb106fd4469e34c8290567c4497962fd95856aac878bebb15acfa1a140f3297eb9606a724a88887cbd2510711958e54ac8f159429769b21e2a6565d88f72a242b29b4291ecf8d826aa2a165e88a4b2309d88cac5e8bb4d85e93a8f95c6de22ece512b72adc728aca3c8595c6c27495959771181863c8ca592524697a6a85255370f15146ca7a5ed342aec4fe3e81a362cc9b91b94275ca2848d1ca9d9789d39491a6285588a123c479b4509ecb34acadfac3)
(k 9 15 0x81445592842edab2d4644cc4a94325ab8bb8aa57234142e93a4a90a30c958889527cbb7ebc42cce52b52b8b84bd3cbb12aad6791723e59a56e563861a6c6aa9c26d9e1ecc363a5456a560bb6796f1f4acee33d362dd4eb10b7959362b49b0d594cad4f2f878455fb17256c712a42a222edfacf78b4c1272b47c8f88f95b0d6e16ead0b35bb94919238f87295ab797bf54e1871109f97a463c50f21e931e29f5384d52f4dc3c9193548d427892f69cad86fd16e8d8a3246f1416222350f41582ed63853a0c53ab45d95ad309aa24ad53c3c829864296e16641a2cc3256a712b45a56221073521411683a7a55faf10ad878752543aadc4ac45e227cbb4ac9abc497a56b73042ccea9ea571182bb59f0304f9ca8b29ced4d860caca31da8311548dfa60946a708d608bd2354e305da9b819111423e8a14291afd5d8ad0854195ab12666a8ab5684bccc8b41c2c41482c44d59585690aa75581ab1941686832226acad170308d82a222c5fa12e8320a8f2669b6aaed9e0e57e9826aa1c24355569769731c1aabb3946aa5ead4b98e17672bf472b550e8b1aa0b735a16833ea2f370bb176569ed2f4b835b956e26c4dcbc2b52e639ec56ade668bc7da6ff))))))
(br 128
(br 89
(br 115
(br 106
(br 129
(k 8 12 0x2ec5da1c9513741e968591d5d8b550495959bc28e8b8989d25699638a0d1c519f495a2d7a2771d2272b27a89c9d6a8f10e4652a2949d3c9464743ccad6a5653d0f32b5da7c0a11ca9da0adc5193645af445936b52b88aa125aa6c5ba2e8e10e136a325cdebd3589b22443ab40ee974091550d0eb510e2f8dea50de2fa65772f1077e828a2c799ea120de84a8d5a4f4a327a12b2baea2d4248d1d2848e95d2c3179e9e5322727d2565260f1d135899464d50ead10223c870ba8b388a32568b3e8a11644d62ab4934ae9ca7d3ccf56acf)
(k 9 14 0x8b979472323e2bb231332551a0b0b0b5265a612b3ea658f130958f8c72bcbb95a160995d89ea652e791124ca8cae92e9591cfc4be3a4bd4b2ee562ec5da9e3e25428c794c8cf4ad7457d0646216a312aaf25e5052a0ee8151af45051252e56c727a1e4a321e964d52ad31124c9414f54abb8bbf44d53b8b897264958f852e6b170bd3091d4b8a52b4bd5dcbde60872568b1f05ecdd471d0e65d879256ba11e3795ee5a5c961652c3992e5d85d9bccf2be967903a9769b1ce5e2d4ad6795ea30733792e4bc3992f1f638a0a32bd57a564652e2709053cf491a26a38c88f1e691a5c43aed123946d27a13f9ec8d2b5d9e4574e53e8db054c8504793ebf43c9465792b256795dcf54a22626d1367a8caf08ba8c8b67b4c9183ea6c8b898af0ba8b95b1d42256cf246970cf91a26a310527a7995abc8fa462653f0de67a2c4f9e656bb23e26e4626e261024599c82a268f9589fd2c43d4c33d1647cae0ed35ac544163e13e378ad47c7e961772f1464f4f24aabc424951129ea6546cf91852cd69725435a8c23caf2829da5b1c5050e9795d3ca3ebb798af1375184aa8d5acf26e8f0871bcf61e51f1f21aaea120f257c364a0a11c50ead5ad642263a1a67d276721ecaf132d392c161627ccf2bc3795e50c7b3cd3e2d51e09f5d99f179e9e46986d28292ab2792758e0f3172323cc955e950955793a274930ab69a3d6a15e47cf647b1c1bcfabb4cc16562827911e9d11e67a8c1ee3e1ec4a932a3679090ea992ba9a956b547b4e2727))
(br 86
(k 8 12 0x1572bc89bdd271ca970de45c0c5a92b40ca912595ad5ee277032329696b0b51b3c51a8a116bd9a92a1331372883a4ea32564a1ee4aa7ca92067b92a995ab4c16b2d898969d5462d5ee2273509ac4e5ab52552e07d96ad55206151a949509551c943e8ea8e89592ad64ec90f73956e9d2122552e44d3f458e512b2511f3d91eb569892bdc38ad59eab25689821d2f72aec4595ec94c85d9a7454d434cea34c871a6a39a92afd8b89ac8c44e5a47d761d49528caf64d0c9a8c949e26326065dcbe1222c5e9922970b3ad0e4aabc33c85a46c930885b264ea30a197aee4b0d)
(br 94
(k 9 15 0x49457c5440c719e9038ea74858711dc3aa261a4095625c57cdc22c97246af449230d12e93a0640c972ea765e0974ec8c4093a55cadee156972bc4e957414abf4135206b5389ac1c56a22c891c66af70eb0df2740c979a9740ba972330316b279aa553a0b52552f1f1ee4aa7d56f31239f89d9389712d529ca9d97825f091f62a9722e2624aab1ca9d7badc4da46819d6255258692740d3a1f4849d68985aa4aeb26e6e8124a81a270d27440c84a4aeb4092540c96c4c9586834a54714e9be5e22e92c343796a9d4f8811fa9516a48d4e7113b8b88124a7ecec40a6e4624b077592585cdc7ea4b0d57a8c83907898fd41d2a41c3967226c37a2e2a41e971327211d4960e39dbe970b5184552af3040ad62b2b2970b5787ec7c22dfa2564b0b0b7a2cb59cc4da63cd134ac4b90b519f44bb0c3ce7a25656b59388728c41d2222a5d21d13411078988b41c9b5194441e264a8e522d47190f326ce2117154760eb58192f1134594e8bce45a90349e6a40cb552e3af311795bf415f6195c95ee8f)
(br 90
(k 9 15 0x25a49d1e49d3ad31239eb3c174206272d1031d64844d033d678e51034090339c5472a9226cb41de0675a563dceb9bc7495a75332f0e24f52a1ee759dc579ee5d8f76792f414f73892b2b408939a67bb3d5633c48e7a3acee8151864bac85a3ed30af93879255d6698a2956d37bcad1f25206858872547ba1a3e254a39b828c97b0a572d0af27da6455036792b5dcf49526e7d4084cb4c81a56254f6cf55895abc579461373f47cf6d34e88e8cf96bdd2742c61bac9b93d67c0c2555e30dd64f51d81cac89896c4d1f2c3277293749e06475254f51324f0595b4d1f110972765e256eb8f89d5793d256af23e95bac9ea572740d1e4ac4b95eb69d73d24e8a9612268fd24579ef2b96a3d9205f2ecf576f324a27315272a5c951e15ec334c91a06cf13f4ae2a2bceb92a04254679a67d2a66d1d6206cf459a65d8a8af34ceb92a3e7a2bcd34249fbac4c85d479033acd340d163a23aeb40c81b4d3b07)
(k 9 14 0x4da1695b1c7e93228e4b0d10d31d326d04f576992dcfd17651c961a24a97a1c933f48591f4d87995a644be56b7639f4619fa30e1a132c333c5192f25ebb0a396b3d324bd1f5bc341bd9e8f3eaa414647c9d1120e5591e41d114959f3d82853a12c919e638c70aaa322d929911549d8e1e4d322c93936a364c94578eb828959e43c9170364c461a2accf2aa26b2ba0b1c4592e5789328a49e825d25e8fcd58ea17ea548a915478e52731522b2563857cac7588b2e8da8f15e819ca4788bc552551b3c2a699414799472540aee7a22685b3c85a3e39aec4452f89888c1656c70b72649789b44d2b5b9f58f4142433c8f48cf363905959f325968a311754d46811674595e495174fd2751c2c41e2e55c0c42d468192ba2849e16a33dd1ec905d9592f21c97a2ea340aec4565e22a898b91781895282770bb3799e1ee3e57a244959e8fa6e464947d19e478a18f87b3cd2c8ba4e1664aa32629292549e82958591f28247e96950bb47ce6495361ad5f2f0af0da8f8bbde56c77ea941d5fa48d1f7292713d4fe221be732b2831f8282aa999789988c3485a2657e564ae5e12d4ccae2305049e5691ade828489cc8d2f20b272824bd3982cad32e524e84927a08af28327449094d94108f7ba5f1795bf58e206939332f12b110296819ae5f2ba289b25e3ccae6a4bd1f49d2318e446061bcaf23e4f2b4abf423f237e8af2967b9d71f8891348c890f32b24f1997b94758eb1d695c9d6e49caf12b75cbc93c7e2283c15869d)))))
(br 123
(br 105
(k 7 10 0x67c1c5588fc8c54a4e9ccad6e9d05bcae2e9a92afd11e22d0945e8a9a8a2c744259f350cf9ac8c6793f177e89596e8f26a4aaae4aad12a2ad0945e6a23c27cb723d224aaae4abd19e1f53e07ba5a069f4e87b5595311d89a06cf4788eb3e0e4ac95b3c93a5626c8791aae4ab5)
(br 103
(k 8 13 0x254a511722f2b47ab46694b05125668c345c7ca2f258d82272d4ca4ae524acd63a849a895c5e0a46c31e4645e36a57e92308fa593d8d8a2ab65717095a3d4b0966b2430c2a6572566861c1488b341b60a66c9491bf52a1fb094954a26b0911d95a472556aacab8f625b2524b079587b11da5c0c5164a8388ec1c3e68eaca5e4768b25a591d41c474cd2dc966f2b47852e267b04792ca595c955627a23d9b054b424d5a4b51d4c92d4bd2547d2c2b49924a8fa591d918e53e66f5723a96a4a33447c9d562231905b47ab48ec1e967b1324151d23b47558a925ecd9b823e3b1722ea3a3b25a5cae36b5)
(k 9 14 0x3fc9556bd096a83255594564b342660a11146d3e55847d05e625e5f2d15e4788f46d3e55c756a13e1c4819788179ad43ce6e2d636c914a72a4a46d3e07f92bce3eab5e84982dad53e49556ad14b5a91b5581025b4fad65e8f1566494129c55c960ab7145a089ba049b8a1a0aae4a504971029f1254b65e8e8929f6828f5abcd9aeb1ca918e52f5d60954954225592cd1fabd20e0fe4fcdde62bcf6b540827ca4abd9aa10cd4ab242bc9f264f247c1dd32af1329f2489bcf52d494579ec4aaf502b58d84a9ca971357ea844c84d20e793d96e4bd077589f1cab728637051354f5e62f5034f89926a1ee7a7113d41cf7275787593689bcd074bad53a08992af4e50e292ad4fd0fd17a4652a2f56b59d6af39389916a4ccde369f0b54c92533492a5a4666ab579935255fb1f55b0c25ea54dc10e399175352c8c44d2b48d1f5292aab12339935a5952c97e95d0f6a520e548ab9ca7454d3228672324ab54c6c1932f3d9562956f2b8282fa64919cc61a0cab156282fd2ac999192f0fb1b1fa1367592abb235ba85ca25448dfa0ef25295e6a124a24ab78faac3cc8f25e919ed4a4452ac909126d6e8384967e97ade5647caf1928f8dc159ac7)))
(br 117
(k 8 11 0x1a65a99a8f1a6336331116a5ebcc4b95a22ab53c8c9394b5434bd192ad4390d2f4d34aabc6995a5289eb4dca28289aacd33257a22ac311d92aac5495a618a992b259a264a51869d0a746d258e8c3afb360a2f4e52843e93a13af929261a5ca49bd9b0504591ea9669154957ac997adc4951d13e5789347cf56a09347ad48d88f1be4e9d828af21c9595a13b0572adda623c4551ea5047aa64aad11d27f3d4089f8d856c942b86d49cf497c751eb56489d25e2be968124a2756ed324a8a85ac552540b257a13f0504091f3f8289f06f9fa3d93250958c89f23d9227c9d14e8f82b0c4094e438a73788115b1b4f82ba3af311d8f87953a7c4b92ac347ad59b07)
(br 121
(k 9 13 0xcd46452e064dd118dad481a9c2d4cd11f22d2ed581c1c27b1b23c9d5a893a744f62a4f447d2e4eb56a91b13d5ab550e2968f2749ec6c4552746d7a49dab194a8a111e4ae36256a16aad48d91ec966abc29d6a17ac914113f4b2b492c662eb54783259aaf8d8ad4641c448e7a7d127a5a329f8bad5aabb1256491b0ff2725c4592727f154bc4c64a8d7a4544964eab2362ac54c6cd20eaad0faa9a0986c966adc4fd564bcc350830d4255cd44fd56954e92d3e4ab25ec90fe9b90b9f92b07f9ba970b5092725a92c2c12e572f64bf54a1e49d25412a97a5d3b190fe2543fa764e14189a74a524a17e82959faac8989d9391b5749d0a393c74505124d47995bf66e1172f206939e483a54a39192722a93cbcaf8ca85aa2ec489122262b2d07f9b8529224ac9495d067eab25a23ad54966e4fc61c54a53551227eab24c57b54979aaa59592530c85a960ea128a8aa4a4bd4130c44a0e176572550896c2444c954a257152564fe0f254ab259ac7)
(br 105
(k 9 15 0x3f4d54fc5c48d177e92345daac71aa4391514245c8b4eb5626b70997289ea3b1b5a85591f1322e955689f2b446c7b21d6aa113d3c90e4d53d0f34b23b5589a6445a2e956ab3c255fa5650547d175784abf424eaf24e96a573f47d32e522e2ac9f95e875091f1bca123a929e40a75d4764e95c1532d5638fd04794725548a114689cb532e512d8d92d88847cae4ab503ece443c0d27508494fa7ed65234cb5449c47cddca4e5aa0eb375189c82ec9e4ab545d2aad67c2c3f8c7378b527ad51aabd0994e98e6ab94fd5786a97a6f17aaf0875e913254874f5aafd8b81bd3b0535423e4abd0c705d4aa2682a3c82abd32439131aa47a1d7ae50fe3251e264c93795e4950efd85891a7e8b04e9fcd6356262760b2b13f9ea2614739a760b1b5b8929279eb548ead482a629c8509b69a0e7233e45a932d59e84c945564a392c2d5ae508ea464553d3cb55324a8c956bf59f07)
(k 9 15 0xcd0a0a75562829d50b542553a12b412833714e61c7d564dc4acad071073794e41e2e7f1871f12b2570b3783ba56839bca70eec391cbd424545062aa123e29c991f65ea564bf4396969184165691b555e0ff4b48c2d5ab3b23a3f8af5a992394af82cae4e0f272d2c4dc8c82cad8e0a6a54e55494a6f1aa8293b08b9ec649e9ab23415caa122ec903ed2e4a44c47a4b4b8e81f51f1d828ad24e548e682a473d72ad63611b92ab40f31b50b54cd2360ac974af56d2e4ab516a66824672cd93c145692b08f264baad5acb42b47319e4e2949563828e8a334a392ab44265a334a5c5e4aa564bf42ed5a8287f31d3f14a56c9d562465ae5a99237090bb3788710e3aa8cbb91c954214ad526e6ad744ad1e519332d12a4bd3f4383f8e651d155d9b89faaf5d918af1273d9cc2e8e2368e687a58288da872262ea665aad5ab9616294ad3348da54a114221ca356c648395d20e48e3646483c8dab3d1aa354e2254c20f6730e687a58d591ab5cab5029e6a8941d4a5153556b2606cf))))))
(br 83
(br 117
(k 9 15 0x22685145436570512554a1aad21e9584ea8c5693b3d13b0583b9411f257388f3cd1a16f3723e9fa0412a930bab795a3d52495f224cab22292a3ee720a4164e87addca15a950f747d4c9d1e745222255e71f4fad4828829f5423954a15272b4d5a48c40c4c72c64829033967a2ac8522e3ab71ce256e53ea3b110e54acf93e89baa63b251ca27c27ce67fb94e24444d51f1347c51537a1c7447d1e4766f2554ab56acf12721e89cfd2b88887c0c3ea7d0552873a1e8111af921e8f847ade7e7faa49983e9ce864f60679a7d6a3e426a878791f73c348790f3fd6a73aa55a2870547c4463ee7088b9d0595bfdcabb21a24b3741d2b11f39e230d4a82de6e7d2350d7288fc4441c95c455243d2741d3f0525649c4d61f2b13e95c7e22e54eb0c7c9454755a11f2b9284f9ff2b27aa2c0e220ff4350388a7d76206a311f43e571120a81c1d864344dc6523c8ea75f22761a4fd530523a7ca1a48cff44d16ab0cf458ff40d3e23a8522a8e9e5f222d52b55bb343ce3e3cdfe21a7fd548f9ff154684eb35133dc3e646ff0a0a1d5a79c7d5613d8ecfc9f24af741c839e71f1239ea6a26c2dea73d41e2aff5a8a99567b1fe559ca9292586ab454d87071ee50cb566a26b78788f88fa833547484c3686ad09b9fe6b2267d8a91da1adc3de3e44c7bcde3a8abcc13da9bfe2a27f378ec1c8791f4fc56946af9b8a38691f23ef755c95cebd)
(br 105
(k 9 15 0x9d1ce56c36a92b256c37ea542750d5b93b6aa3e2745bc343e87d5a85bd353ad595c144d46196e30c8b2ed41ab87d27672f96a85d96e61cc44a98f1521a63c8c63b3dfb1308f678c333e225b91715ac925691a2e8fb0c262c348d3a30d2ac708545626b733dfb0311711e67c4d6a44d5a1930d394b50c928e6291887a559ead928e527451a26ad12b478a9206460af95a3ca38a89e95b4b226ab15647cad9eb588895a5491a7443aec23c9e91e51c362a4e8a356b25fa22b2b08bab88151c5c8981f60b2b2731367b944ae0abb6a89fcad2328c455338f8b5276570522a869ab135bb9c639234ac95be56e24ab75688ec8c47a4623df3255a93513eb730c91b1dfa1128b042a4e8995a7c29a9ecad3af91f2c312b4fa461f5257cad44d89d55b1daaf72063564648cf913e63c564e1aa63c544393e22ab52fa2c5a8876aaee2e45c1eeab6ab1cf99b84e8409614fc54f95a9e4568c76a9fa11ab531e2a951fa6a813f378ebe56af7958ad35495bf5150c97e9aa5abde3ef31454f49ba7f1d09d7391a9511d40c0ca9111738873548d8bb956a3cccf638568829ca514eadc1135ba3ca24cc919234cde68d13a6aa1c932f872d2d9eb5458c311a3550e1f33735526b507ea546aa75863f59ec74d8d52b423a813956a534fd4ad2c72847a2c813956a28a54ab49d13ae51165490272ad46795ed53589b91e5d1ce812348ab246ab0d2b3d0fd4766e6391d455ab130b53556ef7067a8ab540833cb738ad4c94798e11a51502b56a83ea3f1739c23df2c31aa47e8ab74ec165707)
(br 121
(k 8 13 0x7ea048aaa48ba564ae2a475174ad3a45491bdc83a55aa22a8ec0c8ea3ef755af45a81fd6a4ec9c55c4c7fa8c649ce4ad56f75eadc22f1527445d038a92a4eb9c4aaadfa25c3de6e4d53ae70974a91f7baad7a1274e8bd3e5eeab15e45d3a2bca5a5d7b196ab0c648f92bea5c556a22ec913d0cafd73a94ad097a3f0327a32c5e2a7cad68a2f4e747d5613d5ac5c5596a1aca344e2abd7f848d137f89716a46c8d138f89acbd1f73af44f6464652e2949748d6a2f4a51aca311f15f4352a1dcf17089c5c8ac7e46f96aaec3e93a08a974953de56a108cc9d3a07f93a76262471d7baadaa14abb08b2ee46a109d938509fc9f9baac48e6a4bd4ac97e85793b4b44c45832c4d76226bb52e329713a4266e7f94f3fe263e49ba47677baac057458f72f9a884a54849fa93cbe4a20489a245592584916958ab257ac7)
(br 115
(k 9 15 0x5196e4550d6483dd316aa2aa312e9c82153987a2c45c55aaab5ec4c958728593967a8ec1d1641cad20e89a22e54754623b11558255470d13a4756ab76491510d45c4c8ebdc41e7616b2f4da8c23a97a196e4551d7eaad7b0312b868c98195221aa98284bd474b0ff2b086cbcf6436568d7290f256af3dc88b9457857c961e1ca99446070d24641e0622aaf95bf52a40c22e8187b95a564612b0383bf48393321f2b7cc14e54e8af41c408f7468554e3234e8959fcaf25d2afd0a791597c0d364c489c548693b23a5a8d7ac302233d28d2f8abfc2bc21c9f448811cc874f54ad58bd0c25e82b55ca394d546a3a45ce57e8973e4225aa875e8bd3e497b955b1f998b513d5baf44bd7aff11a1372f3f4a1a8d7a4d52556c3443c8b2661a0712be5e6b2c6a1a8d7ad59182662b2f16b1125efd12f729177e8b58ed0c2d4e52b62247686ab222a18429cb6948c7e933152d34397c360617b150fda29fe6ad447fcfca29aa869fe8b1aa445fe2661ae50d5579fe445233fe7e15f1522ae51ca3961b0321a7fcfe5e6b08eadd6a2dc99729e4868f6222e54c8e55b8e50c73f6ac1656bb)
(k 8 16 0x3950d14a5e83dd3d2b66c44a324648d464ac52c8d9a2660ad55d8bb445071ca33464af62aa3176d5898bd33426d2f45c4e92b26c7b4ab0e1e14a9313ac31771713e61844af4a5274f72f6492747c254cda1915294cf475586f0f214a4e936a0a9f2f649ec1e4a34e8792852ac304ad9e1e8faae46fd81b1c498bd336061fb131aa1fb1f3dc8d564646a98f5f2a663c3c5e8bd2c289a75ca8183951232a743ca558e274c723ee54c848e2e9a9ca9d246c77e843dca639ec9709ea357a1ed8f236ad2c2f5021cb034e90f07d91c158e31d236aa6c39487a46bd88898c4d237e94f47c4d5f31318f236aaad86f712b6186193955c3c728e54fdfea31863253655b1e264650f1ca66b0c2859ac70ad8698e45b2441c2973d83a228b2228ca8c26a30d2d1ead72ad47296e2b6222b52314ac97eaae06cf)))))
(br 103
(k 9 15 0x14251c2c92889b4c75be44399b033b82aceeeb0e24cb4dca20e899eed354adc47dce8b92545d0f12f86b9c86913559aa47c0cda24e739ac8744c978978990e4bc8773d3c438ab7588773c94358d389c5c4be5612f2f8f98dca25ce72128bc4c9190945e061ab2f739ac396324361e73a1c4361ecd3b87711b22eff91a850f0e545e26d3136e754aec89a161fb136988ea6a86a4c3de6aab0f73355677818a2c0c42d1b519a717434758ab81cd4334a3859a675c953e0a334e1b17127699d7254a886b4c8e89544d36759a69910723642a3d4669c5c23c9ba3e47cfc8d91f2b75c9552c91a63e451b96160c6e575857bfc4ab4cbb19226a2a63a66bae6e930857b89566aac27d9a27dee3fc33aad2a839586b12ebb1ca4f8992a5768713ecd0e69aa4a69869c9556958f89ea4a6adace71ca549ee4ab4c4952a548ff46dcaa38389325a126a926ef98e846a8c43a4dcb1b25a14238a8cbb72bfc8e8779a9f24a8a1a65caab09336855976997c84caaca309943a4dcad5899351ce9c80b74b4cc767a52cd539e6a6d0eb23b0334cc2192eb34c7ba7b0336895bdc95a3eeb1467b90f039aa7c759a6818759a72530a5426eeb28e4a1d7378e88da3eeb42e5a0db130938d93752dd67bc94a58eb9bc7446d1f75a172d4cbe4759a635a263adee4a8bb34c9321c631b54240c50d4588926eb12a44c89a1c859d6819ccdb4b11f7592f858871de272d07375cdc89b4d32e508ed8cc921c5ba587bcadce9b8969ff131ca26f573fe5b0b11324a8ec1e961f5579bc6d4644d0b22644e174b5d91313593892a1e7e4ad1f44dca7bd2c26b1347ca2c45cae71ca9a90b928938ecddd625483a8c4de3af713b4465a9aa3b1369aa51eb5)
(br 105
(k 9 15 0x1e6b745c2dc45dca25daabd9bbfc819ca324715e90316ee52f66e1565b9fc2d5d68f2be56e70e781952246e71fe54cd58b84313a6f91addca46c8f3fc479fee50af93a0649d334bb557b071fa5793e21a9f0eb39e1aaf958ff2469892586b9d3612e694793342517434a0a2e39cc33522e46bf44f95f258f8fd3fc5792ed523e0e23d1f13f1b0992355f0715e3ad3e23c8faadcf255a84f9cf25435929506a8c986c8dce3947faa49f10d739fe8bb2425e2e7386a9f50945dfebd9b847992a915246b947f8e52172547af60ea312a2ac83a3c368ee1b51ed58187fa6e8f5488f1ab2b136444ff3dc7c4d51f8884ee6f3545e4b310619a89abce56eb4f883c7447d2b4fbf59241c9d88f95a7c16a8f8ea4aa95b89b9fe494ff23a9593f91b54fa9b0972ddab070d54b93e27cff3553625c9b10a774252555c7c6a88ecad1626e8fa5c9a9aa8941e124ad4d2333f41e4a8f5ebdc558ab5e8b53250b17a86883ad5caff478e520e7ea1ac911f23d56839173250b7faf52e1fe9b1ca8f1034db544c5caab13547a0e86b2425dfe22d5650531478e58387f23c81a6ca36aaf5ce15223a7f9ad7a22e1b6511d54ad44597a86b556f13)
(k 9 14 0x22c994e4a91851923e72a1a8d28448d197f88498e6e838638f90f47e1a47a5cb524a9a91b14347d4aff5e87bcd443c9552c90d54348f5184b61235bfc96a4695a4b0d758a312747b55e60f38fa26971fc89a8c47dd63cdee51c9447dd644c47d0d1f4b88f23e47a5c899fd1218c8fcfd034890d147430ff131d71f30c247b8f34348f89a2d5628c51a84759ac54a3d0d64b9c2568b26c116d595bde06434869564b50d45af44588b81b56264950312d7baa44592e1379fa5c8b46e264b4c939c215258f88b47aadeebd2823248b8193e45cc913f4bad5522acb57cb35e625e899ef1d4950306b979ee8990725f2b92aa46489bb9c215924bcbc873dd3624ae724ac9838c92ad0d89af408547a2d5628a8549445a8b0308fa2a4aa9648c91164f91f033e43aaa56acd75adc1528744ccd8f887335171f28bc4c5e92d7cc7d6e1358ca5abd7f90943443e1aaf10d898ab2a4e5478549ca8f979254361eb704696a873363eff758969cb231ca2472f81b5421ca34be464be070d14624697c3d0e395036ad0c8693f2bc88bfc356072f35cac6a8632f47712d5e86372bfc4cd7a72b54d61071725e1968621a72cbdfe395aa6327e49686a2a5e559aa7743c7dcebb)))))
(br 89
(br 131
(br 117
(br 146
(br 115
(k 7 13 0x55d4b95aa6272813c67eb50f19fb549791e0f34b6ab946a8829cac13252a5285d27e7d1826d25664a04508f13ed24e51266193e11e5d64a556b3d2924e54b40850d15ca12fa29cc0f28960d2dab1d1ab0d28a1aa9f21c5a864a8c9530a3e962bc3069272a3e7212ac978ab43964215a9b2568a0d6af1aa9f057a24c2254f2205466f19272a1e9614a65146819c833a6c40a8c6ac7c9f0a31c5026aabe2abd)
(k 9 15 0x6a89f56b04cd0ad394fe0af9bbb42be6ed56188710e4fc659aa11522bc9f1bc8f4a81bd861bd3e0de9f86a558224ea104f9b5124f46d4ab045785b9d4de41aa5aa21c48adc3554e6f10637a3c23d2251d429f66c143ce7e7291f1bd4e24ca594b4aaf48292a8ab0c4f4bd8aa96d5578811bc728fa56a1c42cfa1d49556a4c7990252b344c895a0cf34ab0d1e15a4fd864f5aa0de8f3559b190a39be3649daa66c14669022b43c89540b351e0713caf4cd6ad2d3eb50509fd5a2a44f54254b5427e7ab56186f1aaf315a1ab3f79a1cc303c9fc1e4fe61cfd221fd5ab72560ad2c942f39fa2e9d953151a5c5d4e4ee3e07907d166227f9fd2c6f0f283a3a7d9af10a32a4de4dc72a526f978a92849bab4fe254b53349f87d46505334df1b13f5a8956687d22e28e8e95768ed08a484aa7f0e22ca555af14f8a910e3b4bd948a9484bd3966e650a5a2a715a97a8109321ca4a429f56bc55e5247d294a4952ad08d86f9fbb6ea2a6ed8aa5425e5d3894b204a5d24a93e9492a55a1bc27cce25727379f4ad0671ce5e61a165d4aad49f91b1e6de2dcfe276f152e3ecd03ed05e652d379791d25e2566eed85b951ec913d1f59223cd5728d55e821d6a5697a17a876aabe2e0e54c94a8f0e54351e6f09cabd7a2f5ca87858a5c5c5e905a49cb47142568ad52d4c569ca448e543916294de1ee50ab4a53c4fe21c509fc54a2dab3f1ca15b1d9faa68f2562328ba98d5378e51eead47cbd6ed3))
(br 134
(k 8 13 0x3fc752b29c50837a754ee52b44f95256869a6e7f508972b6122a54ed51094fa165162e1bc9f0958b88927495539db4b11e3786f53c9e0a1ab172dda6c103796f4b45494a5e2e2165b8951c53eed22a27c38ab68b177888acec9f474789aa4f62a13e7112e45ab68b1709f6a91f56c25cebd082a456e41482adcd54f84f8ad27e8b1906fa48752466e95c142b68af18bb344f55e2bc66a9c5ba449f19a274954f922972428a99a9ba4e838c89d2f4cd788419473aac5212f44c91e957384f9bc13a6f8e91b48cdc474de19a91478a72453f2709f509457390627b5f37cae0ac3)
(br 140
(k 9 14 0x13a84d554504bcbb49619921949d226304f28f49832b243dce2c334ca740ad46496b151920c99ec5c6091ec34a88724cc327ca68409ac939eb2430c9f24d1e34d031d5a890d5460c753b051e212ab59c84aad45abc67e4e44dd225acfc5696b4912f47d2e4f9171233f47a5592ed10b4392f29d6e2b42dcfaa727a5693e23d26b5608489069b9f41c67a8ec244792f4ee7a8ead45b89f8d897a6e9107597a551eed64b943789eb950e27424dca1bca712aaf798a74fcf427a81538a716a3ca3caf498894fc758212e1f53eb50939e90653a8412ef39ea544169227c8329e4212e9f09793bcd2a9d6189fa4c25f0938dbc4b8e29f137284714eb94509a625f094b93f4bd16ad1ca3953aa75bb5442d0e30c64bb56e2dc3de9290a5e5e1496186acf5458ba5c35586a78f89c9931712e5293ab70898ea9cde5241e46f53adc14f059c9390952967ec99e88fd24a72568b1713f47e9222a82a454e2448327ec94ab0d1e1bced47c619da830c923f114798614a88c7c479ab3d8b92f1068f76a5416a7d13b37a551e224956aa9d3ecd)
(k 9 15 0x84982e51418e83caf62ad51156a9cad311733446e2ebd8a9cac91da669aaf1037b0d3a5285d09fa4a742e906a96a9cb051da2f62a325ca3044c96ed319a4cbc5aa27ad51aa72c44738f761847b24c312ed5378d529681a3d263553f1d14e6191f4392645cbd1c4d5378934791b14e8db553f155a88aaf4cd3b464b948a825e8b5ec55ce78b5513311da22ecd39642394ed8483549d61c860a0de4fbc422c8bb35e2d539432438ad427e2ef15e827c8f8b986c966c54335e21c44f8fe478a354e3672c5592ed989171ca8ab9c9c838bb6124bce730c9f8a86091e9f39e22b51538a8cd6188dc562e23c71146478e31584866cfc8f91e38c25dac919a038c7d3f115a85e92b4fc45daf10e711564a7d6a7689cb0446d3ec98b91b13e37b044fb544552749a3d87059ea542d63a07f8eaddca22f0522a2663a2373d47612e511d4566e255054c6362551594bb592292710de57cdd1513d4a8af1bd3b0522a09737cdd6e0df373c50538bb5860fef322e539bc7689ec5e2a5260a8722a414e2c327d9a1873d11b45e7b05079c5c4f8835788b102af53cace59ec5452cd339d4e948c30e53fade824a46196e89d06aa0cd4bc7fb19a68dc5c2dd5227d9b3f396620fe2267f378699fc978b8a91cc7f53adc9ba5e27e6f82b0c3798609a814fb36931d6aa84a088bb55e227ab519a739a74513e76bc49e96ad588827e92b504ba567ac9097adda6e51a65aaaad58486984bd215bb4d3a243413b490c266f551ce116bd26422e65a4adda74507f5b9ce25c284fe47adda6d50f339d3211ef708347c4d261066499b494fad63aad))))
(br 105
(br 133
(k 8 14 0x47482a3b492b48aa3a15acf7ecc47e88f1314e51ee721d7a4bd39678a123a272957ecc47eab5320c94b9bca3a7272a1c4566e3f66241672e721a8ea2a4565e47478bf515989053e4294c94793ae59cb3cfb4f1fa455193e87eb9542414e510e4a53137bf52a11e5791337bf55b410952b5152569cc142559256c35e229419ea51be72950ea3794aad25664c35fb17105395f223ccf233057bad42d44ab942d4e54799e7d1ab0d14a4bc6aa1d5ebd7c87f31c21d6a569274457a52a3c5a94a4ad2156b3dee2845890e4159e9514b48c5192a6f67ab44790e57af44887d5089c94b97b9532c90bd525922be5618e47964a492a739ca95fb25)
(br 141
(k 7 10 0x24a7e90d2dea3c95f2af02b5122b4569ad2a6f0bd9c9928757c5c24a7f4890532411e489fe4aad7892b32489ab5fa26ea79f447d23092641fc3fdbdf32572adc4c9424f4959183e93945d2a324a592c14d57888ea7a98a4ae523a15392a967ac927a58a2e949498e93d64ab5fa474951fa8e9cb311ca284b58e8e512ab53e9fb25435f2cf)
(br 149
(k 8 12 0x38a4a3f4f94952aaf04abf4f125a9c7e84ea1af123e3f84a92cdefd538448fd096f14a9bd5f171451bd4b5784d9bc8f2be8e12a5aa6e3e25f131ccaf162608fd117153c4af6a92d4ee70fe0fea5448734c87f29d3a1fca714729c56bde5e7314a4e94b4fdaa56c4d1626453a742754f3f06f53cbc4c8a12650653c7c96b722a395054e853b94b5b547c9aab5a684c9ca4e9aaa18e8939e249d174ac1473ad43e921456d684b94938b5818952c491a65e2d59e85abdcd53955a1aa56c244a9aaa786823dca2a5aa2656af908f4a55a11e992956af707d5293d095b1a4e7d6abc64acf)
(br 165
(k 9 15 0xc921a6ab942647ca763a569ca1e3052f4fd1930d21ae543c8c578c92b5e21fc2558e474ad3252e6f192877ec5c142fd1fa9d2f672354285fa1f5ee9d8e9920e68693afd1253fbc55a4fd2f1064bcfb1f72adc20464a5491538259f51310d3549639c7d2e07d4b9123952a4b0d59ec4cde2444b9bd0e4f4ad4351d0e6869e26ac955ee70e21cf05529393251d5a92513210f533e64a4e62e957e84892a5b891cf5254c9ccc7728f93f51d11d1f54244891cf53229d254ab95aa1fa733555acf2be12256c951d9f8396628f4fdce4f44a8f156ce478a8f252423f4f1929fe2e51c495cb6f0912b56e2450e7f91851cad394de1d4912b4e55b9cc51d6e7b8b75392c4aa1a4889292a53b550d72a1e5e4643f5ca8ed247e9423951d8cce44743552ae591cf43563a1cc8712b2372cc43c54a5a9aa3563a22e957e8fd72c959e8b056a55fa728f1578c93945ea1a7e9932f43897081264d6af12f4741d547252ba3c475259f9494965e47486b9486b243c50d494faad23a48dcad5359bc4787923a82d247295a950c9394f32537c7dce4744e60a8e923475ca7c9f48a8d58e92f48c37c75fa9915a6ac247e87eb254a0faf9728e56a8fd56c959e9b28293a261fe4a1cb410e548c2450922a9c963e31c8992a3de4a7f24a123255b91d434e52547e899255cb2563c7c788f192abe4624b3f11d4fcde4955e6b16a4754141692192729e491928729bd2b1f738752f43aab4e52d41eebd2b423deeb58e83ec75fa10e579ac57c7dcb490fe324e549d1e3f4e563a54395f22a68f1930d07372b1dfa7bc965e1cb274944f56a4e64b0524a72c442dd3a6aa1254cf992c747296a56884b9464c7456bf6921fa992d52a2d4fd1fa90ab4325fae592cbd9e7b)
(k 8 12 0x19f2723a569ca1ca992d45096aaa9f4e2454324a13ec352b2f1ce67893a752997c4ca3a629e9294767e2b40e671569496ac748ab944895a4f545525cb0d978e71158e8fd9c9cb2f1299e86f23e8e40cfd3951597dae264949c9e27f086c25f27e9ef2f1fa5aa12cf91a2c869925a5092d4f616b2f7396f5acf92064e44e9aa56ca449515949ab2f3794747b9c3f6728aa12456d6cf898cf103424b5a2a72711ca579033f9ee67a549c83fa72f9b79ef251ce7b87e9cc8e9ca86c0e122defd3dca93c42b4bd2555f3992dee469b)))))
(br 115
(br 129
(k 9 18 0x23d5ab511e4f92b1509356894c552afd22a8c83793e6b9bb9415ab58e894ab5fa4244c93b5381be533b84a5429d092652a255462643da9d0997b961ac923a2445565e7586895bf423e8e13c8f4889764c352a3047991f3d01bd3b1350c756ac323a2544a5fa72994f1044c954592e5a8f24b28e2a0793ec551d72a3e6244c4de7630e531508f89b963208b4ee32275374492b4a95c11f3b2584a9466f0c33892a674d8949e24f12a569bc4552b419293c56f8992a8f45d1c394ad0e552d4645dbcde4f9ac2549f358f620ce545a9e7a28c7922c4592ec3129b095b0914645a9e1abd13644c7325cfa44c9fc648ea26ad45845c34a5274ad8486f2d43589b1ad2a9712a1bcd60de7144c8ca568e8b5e8379ac8ea2c4467a9511e4f847ced171960b54789aa4752922a8689d1154a9cc4fa5cbcf622a6722b170e51ca714e88f569ab0912a4751eb515a728fd2b5222556a6b13a475323949d539151931d5a8279ca9d2d486a52ad13ad5849ee7613ab510d4eb0e564a420d4b3d08ca553a276839eb544653a4667ae516a4653a464a4a85ab1d262455294abf44e92b4ed064ec9da5e9d254ea4ad3b72c3516cf)
(k 9 14 0x29c21e162f443b55e613a4acad864f12115a6ac744ac543557b257987ea56166f0e5354849ca4f4bd8aa55e60ad439927117a64905454fd1e6bd45a56164343e93a20b3d26239646fd4a891bf55ac10e5455125692a42e1abd2629191512b2179b56969711348c8f33d363248ea1a9c9e23ce2abd33c92cfe762549d13e43ab4569fa86b244751e1e26f9184ac544551f2579af456a3a7293a24a72bf646cfa591509586bc48698221b311ca6497b254793143486c953e3f51d0957e851325cb2567d2c0fa5692a6f609933f85a8c17aa71facf067a2d2a3f6c73b0f14244ac959e9b10d19256c95e34b9185e95b09052a2c959ec8490b949d94b4ee7b15045dbd7a6ac746a9e29d8478811e4956aaf6972579890b945ec54f11057e8e53563a1ac3562acf07b5a94a6aa9e7aa10789ae7aad17a0a75ec562e3c4bd61c34434bd90882a4cd53c67e2b4c10d63caf4788a16a95acfa5c941ab3d4950d908a97e84967a86b3de2276175423c5173d22f0d0939fa97258aa56560ad394c9868e592d648ca4a86c84455468290d90890af52b3f23a868e592d2e16af))
(br 103
(br 120
(k 9 16 0x3349d294858294fb258dad41ee368591b5aa5446e0a46d9aa120a06552b36321fb231f4a71fb173b52a1f212aa3b36931b9284ea7b0512a52a5282848cce3d94a8bc6e4acd3b5429104ad2c578cd3f50d939ef378594b4ee062748ba1b371318ba546a99a5293776a8424a829da712551e494a152ad6369f28e414fd27a98bb5252c4d5a5894a4e4a52145dac48e7a48e634b819253544653d4a5aa7e9da3b476a561b039d8939f4829fb391214355e3344ec364f5585a0c8d88dc959a0829f637255285243d9f637255a84ee1b0307d5a848d3b1ecce39a428bc959a495da334b2cecb0c961b1b11b86c2d2ac913d5a93d4a8a6a846192a1ec955acf60a2634d0c346cce25433c6d1629c2ea0c379069557cf5aa12b454146196a19caf0af41a2dab3d66882b3422d3246e2e9586888a1a951514ab1c66a0a26d2b1b04acf60af776812acd94833b36a2c719a3b6968b16a669da4a895296ed09ecd48895295273f88299a76d7c829bccf1b0ba52899175aa3550d4a8c31ec204834ab559aaf28e529290fb4d5a83dca523668a59077776bde4b2b)
(br 100
(k 8 13 0x4744a9470d1195aa1211b56a4c992928f8e8a4c6c4aad60a46d0b26442d1e4f636b572bdc8d8a90a34f4cd8dc5c8582a4faa58dd24918c728e164f5498db964a49d0312f3eaa4cd8688590b9ba528dd2446e930d14648d5e14ba49fe372556bf47b94b0c772a6e460958ab950924684a721ee96f7958568872569d9ed2b2903fced2a8484acedcb0d8188aa47312473d27a16b3d959058691d0e69f72cdc3967a98c4c4ed52204a98b87f95a1a5855927aac9f5cb2512649495c1486ceeca1224d95c8f19c4d9fc348ae73a99034349b1cd3e4153b1bc95a774b3da5636ed)
(k 9 16 0x6ac8c4253a4248b6acec274af31e96ed084c752524ae5226eda58e585bdc2569d93893c345195e1fe37255690b4ac86c6daa31c958ad85c9c8e8a392c6dca11d3fc6dda3b4768ed72c7442d5a2b4cd0a94dbb657257b8d514e356271d147a288db364a40e3a42d2572bdc275ee08b28e7a4f64ae58dbb6324344e92f86c242b44763695b341371d8d98ee592bdc52dee434e58d90d474c381bb646a129629e4e3954a1c63214f278688b29cc31fb174a8929db1b136459524ec745490b5293a1fb0b1db1b4ace48d91b2bd2a49d3a0c354c6ddb2b24e91a1621aa945636539234ac3dc6ddae53788b14a4e9626a84ea8cc789d2c3f64a9388c9f4c3495ef0b18e2764e334ed7bcad0606ab0d259589cc96172714527e1a92c6c15272cf495c9636ed2362729bc6d236189ec6dda46c93a72294cd3b6972b92bdd43052462b6222266aa863a48cb29ab3b2366aa473d0a11c68a4f5ab1d8c91b1ab4b008ddae974d2ecc5ca82a5472a0a44d315563aa10e5938e58da3a49c28c1652a8fa5c6cfb2515e4964e2271d496362422374d98b948da271d1465785094d4e5527f11e738dc9696ad7c891abca488b72a2695d2c4ea52212ad1424aa76970326e396264c52a2469bcf55a09539cf5398cc6dda42c4968e72c6c24b27516564ac95c963705216255258d96128b0949657231f28e8f948dca546164a466c2493c9657372329e9314652b7692b829314441ec712b68a48e7b197284c9949ea6244e929d2628ca3e3a23689be447637491025291f2b92d2deeb5)))
(k 9 13 0x1e24b9239785ad25252555e8b246284b54fa6c4c5e21da8e9c63212a414fd50ce4c99792123a7e9da1c6329292b49578732329d1da82a3a92cdcf14fc2c52448a93252547c8952ccdd5e284b5192508675acdd3f1b09d728a322c20c8ac4d7a978c9422f428e4acd0f747a52ed0fe47b95924548ca2abd2528b9da0ad2c67e8b3de4acd78925206ed3542748ab554249494bb52a3dc85a5e6eb524a4a492cdd9a3dd0376b242f49d35642938ed485ee2d49baf44ba6e4ab56071928a465da2d4bd8a84fe16971378cc0c8cabdaa2bc27d6a66bde4af161bcc8c85b8de1be46fd508a54344be1a2464550d4265e7b0979bcf6c34abb5924ecc312345d2afd22e61b3421b2345d2aed256d578847453b94838c89533495a0e4b0509120d2b76830e4a9124aa52559af10a5728a58c885987053343da161ed86ed4ab244e63a30d9a192c342c61a4b237e89323a1372392addcaa17b88b0de45458d35aa14920d63252624fd4b92a55da3b476a543554a07bb7b552b2566bc4224f61254ad35ca12ac310b4896f42d2b256681cb154acc4265ca5199a3952b2576b2429a6f528b1254a6a9490a75aa2951d12e9d7285893a1c5ca5290b4ed2b3925f15192294de2949557d2ddb1924a4a840e3278d35156a94d7285b932e50979bc7f93a068ab563a1ab1d186aac5442d5e204fe454df2566a85e6c7)))))
(br 115
(br 106
(k 8 12 0x1e52d50d3ebd44c28e40ced2e276812b49da64b15dc7c2661645d2b759491c48baa49590b15937c7d2b5da665a2ecd329e549330b9082863a4f97717143252269585461689dadca0aca7caf95c95769993c14848bb8b8af2544c54233d2a5453d4cb94224995187d5888929c58a2c22eb29997aee461464b562bb12d4cb96162645dcf431e96951a6284951f58e1f576b10b1265772f95bf4284f24b8cf4fce5518a4ac5760bea12b43a95a23d062a4b12daa4cbd765244bdca41a843e8e2b11ca9567d3d1623a95d4448e7654656832565267e9793d4bd210cb49a7aec9188b95923476a2256a1a9e65909214752f48c65a4b3d3219f2119f234745dcbc4f8ea2ecfa2eccab10fa44d12bd11e06f23d7b473a93e72a544656251a2697ab61303)
(br 86
(k 8 14 0x1031762ede22273b2271d81a6417a5197657d15e317147819920775886543c7caf5dc2445e8a4a8e50cf89a6489a2e07111095d955394359768b0a96787297d769917a5d99e514a1cd5930981cbc57a565da062dda62bc970915e9234caec4d95e22cbed30c94cc0e5e22c1244893265ad845a135b97aec23f455dc2c45c0d0e0e2bb0833688fa5ebb38b9422da622c91d6c37a0d76755890b29e1c493d6c93cde13230d33a8d39ac5d461e317146819a6cf4abf4648cf29693a16c95187ec8c51c2d5e28c48d466110b4588f51d2da623e4589f51843d2d5ebd758a30b789962d378875d6c4c923450de67a3e42448cb5f247de2b10de67a8c58a5615b9689932d6646425272b32d7ccbd7725)
(k 9 14 0xeb40c75a070514e1d612bd0a781b94679764a8912ed7a44e0a116c919e9d2aa4897626d92bd0b113a50c259e1d592e581858555488eb0314e2071d4ad870522a81af430ca781b956e0cf3ac0c959870518e818c728ccf13c8b64a541773d5841166533cbb9ed643296f1ad9222d9e224655dd2606e54ccbc28d42324af24e325e2c71928f11334d92a34a8698791d6915b8939dc9b1f49551be57b250fa1f53211303028e634f819f552264cf30c1ed86e505f494f24fd1628c4c9e44cb944d69e67a2e06c94a831cd396a4230e4f2b18e69a4f13186eb0af34ca322d9e4d489a570561bc45398e0ea728e589a6495a9c2fa9e8b6791325e5b91e9126e9f8992dc7b97b9587034ec44246a3aa93515e81b0d224d53e30c48eaa31cc395ac493a06a314595cbcea48d031223cd2c5792226d925dcbc2bd0b928859de2e48d0342e9ea313a5193634d3e22e5622d76b12962ee5e1e53a652468192b12e45da65da1e962b2a4a449294ea4b2429d5ebb97a257a0995d89963cac32450ade96978b758b4c525314465e94c0c949462574f459274ac47e972d4c8a3284b192c2c51ab229e7d30d5224a17745849d5422dc38b0d3a1d4849c5625141c465a2c2414675508cb511253e92544d65332372869c7c3d94f51c8c23e2e25caf40d86912060f647c7da69f0ac98f274a525858990ca3db0c3a8bacf91b9481916579032bc69c5d7a14c8f08f57d1f3ad2c3a929ada3f2f63cad2afd)))
(br 117
(k 8 14 0x105574394d58c888b35e21438e8d34fa7488b9488b347296b8eb560aa725a8c848b35e206f4e9ab1d09d5389548a7c1be6ee50a6d7cde41cae0ac31a62b5e20898e9764fb5427d22cd82c943b53e182ed858971aaa1618cd26511232c1232d553c7c112bd16ead6a8d5508954445892ed58c8d521c51abc60a7c4fadda6334b727cad26a15a2b57a9f4ac444a95a23cb70b744a569f13ead66c95e2254478915b8a14fb34334c32c4147b099562915b8cd18266cad3f1b0d26189d0cd3c92e9114b5b8956099b2b4fc44142b73a86f01948954cfe924ed3da8ade3a2be561bc992bd764f52d27b2b4fb560b17)
(k 9 15 0x12ac135456a22f109292b1b56982ed0ad4ad822b592fd05e95af119237bf62e2424aab49295b1776abc7e992143257289fa5ea312f3790e8f305dac709d478955184ad4291a54e5325320a969cac69aedaa246579465da84ab324d3569371cb2713748d32c712a4e837c5d5ad30a31dd2722644e921947dacb1d32668af34d1315ecd28d5ac97e87e995154147e946cd1114f9172643ec45929578b3c27e5e29c2b612065224a1ac88b3e9fdda4ac9d02e9f656e553cbc41495a972f76c7d6e29f2334c509a72b2ec61932c91fa42d114abc460921414b15b90b2c505478c919282b044396282ade3e177050915bb4c828a32aa5da64ea28d2ac997bb58e097d553a56b4ca79322655ac925e48d62464c9058a2dab0544e8e11b28e46414c91aad397d3c4c9531f438d52b469a3c4bd5a6ac2423d56c319299938b11929925e8fc256e4bc4792b5bb4d1923e95a5e88c154ee507721ca797854c444beaa3955210f2f50adc44c3f91347cbd6ead6991314e5d9161cc8763cbc9791b4aa8c90a26284892665eb710e5bab59228e63c6c5398e54c44394a9324a197ade0aed12116251cd45396f054e8414fb4f30c88a9d9a1da4c9fa4ae229f12b53e22c94abc59f03))))
(br 105
(br 134
(k 9 16 0x7f8e69b123aa9d612a9b2aa8b7f9170954bc8ceb1363ac9b4a891a675545bfd1a45d0b3ac4abfd26c11fe48d0b10ba2c5c5153791a168bbf4eb07d1be668493342517a59331334a9bd362430945dd61f61610a5f20c9545bfd2e3f43dcbd0b0ee3a89b378d526c90bae12ff0789acde4949549c5d5e0f1489ac42d0645d0935a543ac8b42cbe4f50624697c244c5d685c5d2a9713d28a9ea55378484a9848592a6c255458ba121d75592a8dcebd136538a73584b947330d61bd0951d54ea159a5a8cf1928a712553c5c8b8a597d2540d4e84b9c3a89b84a2eff4ab2456cf629d1624c971d6a7206549e24185d53a2e4227484a5c54a2c4594e84a3a7fbac91bc453845a2471a288b54c45c8d177293322eeb6acf456ca4a6f4b4b88f212977287d5494e3fd172f3581f50a45d3a1e31b4ad22770a18483fbae2e53b941cc97aa8ff3ae3248d2f78a2d62b7)
(br 114
(k 8 14 0x8bbfd0927a92a62fd2b2496de6a89ec25fe9b29c5799e505491aa2bc9b7fc84a68a744c6b28eab11468ff222e712a35a2290abd321fe4790b23e32950698ca4aa31aa555ff2149ad442562212ff5184be328488fa5eeb90b5498a2227b1729e8b90a12ff4b88b93d84bfc9089135b555e1f48ca2d2524a9ec251ebd24639de6175fe1c4f348ca9c5e3245d417e895cf5254644652512e4792550c25d6275377e9ae5e1cc6b22d3704cd41ada4c9720cf6458419942f89941d04848fa4c9175535bfc4e93222e972f94e2648b25e9735bae4225c8b13a166ce8fd044588b7f88b75d548f835bfeaa0eeff1cd430908b9ae6e495318d8269ac5f4e9317fbf562b7)
(k 9 16 0xf79087b9ce9b81952b51d6788eb9e84bbaca68719e871186aaff29a0d6719e8a69c6621c6aaf1909134846d2427b92189a2e0646ca72268b14e45c843dc449ae7b1154adc5b84bdaab77587984bb55d6b790822f2f0a7aac846ac4dd614ed57badc4794e4bc4591f135b88f4bd217992910b4ad3f4993645b541164dcae5e8f7bad55229c24d4eb511658adc29d6a1ac9b978c916b1b16aaaa745bb5626e7054a748f42a8a26c93126368b745a741bcb724e9207b5bd25528f5a81bd36b508f45addaaf781c741fd2f7885bb54a79459f94f3f86d97bc642145399aaf31e72b1d71711e4ad4ef14a8f329c95b3c2bdd629caf15f531ec378f72f78b241ab13484399aa1ad1f2f7592b256d57b86b1ee89a2c7b45c4c86f45c8423cd63d8379ac8f45cbde2b754c94498a70ff3c5622c84ecf54935adc958b8c919e505175bc4c5b94a0b34529662b11ce8b92667a5606fd0e78d8579ee9326c425179ba5cca2124268af3212f7478f111684a3c8ca3a84b9c548f748854cc47d2268f152789ad16b712b475191e321378489ae2e84abc45a6685a2e1b47d4f41d5168bd16428881ae2f450f3a2a2437916b18c890a2ef33acf78e9492334d04a9a6334584a5daa26c8e885ca6ce6b15e52d0b4b8e7212ff4dc7c4593784a3c54d2b999165063b5510b3fd2e5b851b9cb72367891f413787fde47112e47c2d17317e89b23628a9fa153907a6a8b1329093f5927f2366a9bd36e72360fe7d22cca244f76aadc0c295328911d6956aabc4ae4e16e85995197b90b216a3117537ea3e4abd)))
(br 103
(k 8 14 0x7293a5788d60c643dc3c44e3635b9c8684ea37133dc6b7e9132aa86a55dac9119485ca928f76a93d13d4753b13484f71ce39e529b9376a92e5613a394aab549f130834e9aa23288a3a92d2d1ef72628c8b24a5da92a54f639d132968c9ce5f1da44e3a92a3e36296731f273b54d6b510f7c90f728e546442a3472a85ee0e71b12a66abc39632f785a6c2d55239cb57c87fccc09eb54e8b57fd2dca49472ad45aa7c152c97ec5e161fa86b95191f245dcaa11ca495f21ae2ee70fd1db258b87e8fd39d3f2509b27a561ac9073c95f24e54b2a5ca11e952a62e4fad636232e516a8f0e55aa748c88cb956a648e72d51e16a9516ae54e8c914e84b9e1b3b24650886a8a9ec25ce12aed648ed3944a5135493e4a9ac73a328f5ac6e06a3)
(k 9 14 0x24af9394c923a92909494a786af48ba1a435f2cd12a32478af54645c495470d66c2c212d53c57a1f33d1ab1d22f2566bcc16a739e32595851c744194b4e5ce78c962e3c642222236324e51973a3cff72849c3c42441c5ca73b6964bc64f139e1a46c8494792b5420dda485270d24a8e92524b0986b9c1e6a745e424bdda23eed45e1af15e90945cb52925497aed03594749133217897a46c8f132f154c9592eb21e46d0f7c82fb546ac4c66a6c1c54e8988ca1ab11339ec4daa29238ad56f16a7f4cc0e3317893a2d46547a1aa766a2e0639c3952f373fc359364c52145bc45ea4ac913e7ca0611e4f9ff093dcaf9585abe4649e25aa13034d8a29feb512981b9c889f28b88316b3d9091792bc516cd7990d04b916658ea1ae70d69092186bc48b91612e8b40c45c5d2524a9da2f0d7894546432c752507b22d4e92c35ce21e730f345c5c3c4f6398f145c0c928479ee3aa95ab344bd17116a99288cccc3c4e7171338cc252e232869ca7d5090312599b3499c4c81a6c58a26930f13364a498729ae66474718193389a2dce3347308b23ce71725e1cc44e7e938ea22a9093a4a224cc9322e324bd1384c0c52e4a4be124f52f8cb956ad50992268ba128529281823e26931cd52b58e842aa4bd768f13352111b42af44791b3c48f49887c6ce6a992b25d6b7)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [] [101, 113, 107] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
